/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.SurfaceEmbedding.SurfaceGenus
public import Mathlib.Combinatorics.SimpleGraph.Girth

import Mathlib.Combinatorics.SimpleGraph.Walk.Operations
import Mathlib.Combinatorics.SimpleGraph.Walk.Traversal

/-!
# Closed 2-Cell Surface Embeddings of Simple Graphs

This module builds the theory of closed 2-cell surface embeddings of simple graphs
(`SimpleGraph.SurfaceEmbedding`) on top of `TauCeti.SurfaceModel` and its combinatorial genus
theory (`PaperLib.Combinatorics.SurfaceEmbedding.SurfaceGenus`):

1. **Closed 2-cell embeddings (`SimpleGraph.SurfaceEmbedding`)**:
   a bundled closed `TauCeti.SurfaceModel` whose one-skeleton is definitionally `G.toSerreGraph`,
   supporting universe-polymorphic face reindexing (`reindexFace`), face boundary vertices/edges,
   and closed face boundary walks (`faceWalk`).
2. **Strong, induced, nonseparating, and polyhedral embeddings**:
   - `Φ.IsStrong`: every face has length `≥ 3` and injective boundary vertices, proved equivalent
     to `∀ f, (Φ.faceWalk f).IsCycle` (`isStrong_iff_forall_isCycle`).
   - `Φ.IsInducedCycleFace`, `Φ.IsNonseparatingFace`, `Φ.IsPolyhedral`, `Φ.IsStrongPolyhedral`.
3. **Graph-level genus invariants (`ℕ∞`-valued)**:
   `HasOrientableEmbedding`, `HasNonorientableEmbedding`, `HasStrongEmbedding`,
   `HasOrientableStrongEmbedding` and their `ℕ∞` infima `orientableGenus`, `nonorientableGenus`,
   `strongGenus`, `orientableStrongGenus` (with `⊤` for non-existence and universe-independence
   via `reindexFace`).
4. **Handshake and girth--face-length bounds**:
   `sum_sides_eq_two_mul_edgeCard`, `mul_faceCard_le_two_mul_edgeCard`, and
   `egirth_le_sides_of_two_le_degree` (every face of a closed 2-cell embedding of a graph of
   minimum degree `≥ 2` has length at least `G.egirth`).

Concrete `[Nontrivial]` witnesses (such as the tetrahedral genus-0 embedding of $K_4$) live in
`PaperLib.Combinatorics.SurfaceEmbedding.Examples`.

## Main declarations

* `SimpleGraph.SurfaceEmbedding`, `SimpleGraph.SurfaceEmbedding.toSurfaceModel`,
  `SimpleGraph.SurfaceEmbedding.toSurfaceModel_isClosed`,
  `SimpleGraph.SurfaceEmbedding.reindexFace`.
* `SimpleGraph.SurfaceEmbedding.faceVertex`, `SimpleGraph.SurfaceEmbedding.faceVertices`,
  `SimpleGraph.SurfaceEmbedding.faceEdges`, `SimpleGraph.SurfaceEmbedding.faceWalk`.
* `SimpleGraph.SurfaceEmbedding.IsStrong`,
  `SimpleGraph.SurfaceEmbedding.isStrong_iff_forall_isCycle`,
  `SimpleGraph.SurfaceEmbedding.IsInducedCycleFace`,
  `SimpleGraph.SurfaceEmbedding.IsNonseparatingFace`,
  `SimpleGraph.SurfaceEmbedding.IsPolyhedral`,
  `SimpleGraph.SurfaceEmbedding.IsStrongPolyhedral`.
* `SimpleGraph.HasOrientableEmbedding`, `SimpleGraph.HasNonorientableEmbedding`,
  `SimpleGraph.HasStrongEmbedding`, `SimpleGraph.HasOrientableStrongEmbedding`,
  `SimpleGraph.orientableGenus`, `SimpleGraph.nonorientableGenus`,
  `SimpleGraph.strongGenus`, `SimpleGraph.orientableStrongGenus`.
* `SimpleGraph.SurfaceEmbedding.sum_sides_eq_two_mul_edgeCard`,
  `SimpleGraph.SurfaceEmbedding.mul_faceCard_le_two_mul_edgeCard`,
  `SimpleGraph.SurfaceEmbedding.egirth_le_sides_of_two_le_degree`.
* `SimpleGraph.toSerreGraph_connected_of_connected`,
  `SimpleGraph.SurfaceEmbedding.support_dropLast_eq_map_fst`.

## References

* Julien Duron, Hugo Jacob, *Planar induced paths via a decomposition into non-crossing ordered
  graphs*, arXiv:2509.17835 (2025) (source licensed under CC BY 4.0).
-/

public section

universe u w w'

namespace SimpleGraph

open TauCeti TauCeti.PolygonalComplex TauCeti.SurfaceModel

/-! ### Closed 2-Cell Surface Embeddings -/

/-- Every connected simple graph has a connected associated Serre graph `G.toSerreGraph`. -/
theorem toSerreGraph_connected_of_connected {V : Type u} {G : SimpleGraph V}
    (hconn : G.Connected) : G.toSerreGraph.Connected := by
  let Γ := G.toSerreGraph
  let _ : Quiver Γ.V := Γ.toQuiver
  obtain ⟨v₀⟩ := hconn.nonempty
  refine Γ.connected_iff.mpr ⟨⟨v₀⟩, Γ.preconnected_of_forall_nonempty_path v₀ fun v ↦ ?_⟩
  obtain ⟨p⟩ := hconn.preconnected v₀ v
  induction p with
  | nil => exact ⟨.nil⟩
  | @cons a b _ hab _ ih => exact ⟨(Γ.dart ⟨(a, b), hab⟩).toPath.comp ih.some⟩

/-- A closed 2-cell surface embedding of a simple graph `G`: a finite family of polygonal faces
attached to `G.toSerreGraph` forming a closed `TauCeti.SurfaceModel` whose one-skeleton is
definitionally `G.toSerreGraph`. -/
structure SurfaceEmbedding {V : Type u} (G : SimpleGraph V) where
  /-- The type of faces. -/
  Face : Type w
  /-- There are finitely many faces. -/
  [finite_face : Finite Face]
  /-- Number of sides of each face. -/
  sides : Face → ℕ
  /-- Every face has at least one side. -/
  sides_pos : ∀ f, 0 < sides f
  /-- The `i`-th attaching dart of face `f`. -/
  side : (f : Face) → Fin (sides f) → G.Dart
  /-- Each side ends where the cyclically next side begins. -/
  tgt_side : ∀ f i, (side f i).snd = (side f (finRotate (sides f) i)).fst
  /-- The one-skeleton `G.toSerreGraph` is nonempty and connected. -/
  connected : G.toSerreGraph.Connected
  /-- Every vertex has a surface link. -/
  hasSurfaceLink : ∀ v : V,
    ({ graph := G.toSerreGraph, Face := Face, sides := sides,
       sides_pos := sides_pos, side := side, tgt_side := tgt_side } :
      TauCeti.PolygonalComplex.{u, u, w}).HasSurfaceLink v
  /-- The resulting surface model is closed (every edge lies on two face sides). -/
  isClosed :
    ({ graph := G.toSerreGraph, Face := Face, sides := sides,
       sides_pos := sides_pos, side := side, tgt_side := tgt_side,
       finite_face := finite_face, connected := connected,
       hasSurfaceLink := hasSurfaceLink } :
      TauCeti.SurfaceModel.{u, u, w}).IsClosed

namespace SurfaceEmbedding

attribute [instance] finite_face

variable {V : Type u} {G : SimpleGraph V} (Φ : G.SurfaceEmbedding.{u, w})

/-- The underlying `TauCeti.SurfaceModel` of a 2-cell embedding, with one-skeleton definitionally
equal to `G.toSerreGraph`. -/
@[expose] def toSurfaceModel : TauCeti.SurfaceModel.{u, u, w} where
  graph := G.toSerreGraph
  Face := Φ.Face
  sides := Φ.sides
  sides_pos := Φ.sides_pos
  side := Φ.side
  tgt_side := Φ.tgt_side
  finite_face := Φ.finite_face
  connected := Φ.connected
  hasSurfaceLink := Φ.hasSurfaceLink

/-- The underlying `TauCeti.SurfaceModel` of a 2-cell embedding is closed. -/
theorem toSurfaceModel_isClosed : Φ.toSurfaceModel.IsClosed := Φ.isClosed

/-- A graph admitting a 2-cell surface embedding has finitely many vertices. -/
theorem finite_vertex (Φ : G.SurfaceEmbedding.{u, w}) : Finite V :=
  (inferInstance : Finite Φ.toSurfaceModel.graph.V)

/-- A graph admitting a 2-cell surface embedding has finitely many darts. -/
theorem finite_dart (Φ : G.SurfaceEmbedding.{u, w}) : Finite G.Dart :=
  (inferInstance : Finite Φ.toSurfaceModel.graph.E)

/-- The underlying surface embedding is orientable. -/
def IsOrientable : Prop := Φ.toSurfaceModel.IsOrientable

theorem isOrientable_def : Φ.IsOrientable = Φ.toSurfaceModel.IsOrientable := (rfl)

@[simp, grind =]
theorem isOrientable_iff : Φ.IsOrientable ↔ Φ.toSurfaceModel.IsOrientable := Iff.rfl

/-- The Euler characteristic of the surface embedding. -/
noncomputable def eulerChar : ℤ := Φ.toSurfaceModel.eulerChar

theorem eulerChar_def : Φ.eulerChar = Φ.toSurfaceModel.eulerChar := (rfl)

/-- The combinatorial genus of the surface embedding. -/
noncomputable def genus : ℕ := Φ.toSurfaceModel.genus

theorem genus_def : Φ.genus = Φ.toSurfaceModel.genus := (rfl)

/-- Every closed 2-cell embedding satisfies `Φ.eulerChar ≤ 2`. -/
theorem eulerChar_le_two : Φ.eulerChar ≤ 2 :=
  Φ.toSurfaceModel.eulerChar_le_two Φ.toSurfaceModel_isClosed

/-- Every orientable 2-cell embedding satisfies `Φ.eulerChar = 2 - 2 * Φ.genus`. -/
theorem eulerChar_eq_two_sub_two_mul_genus (ho : Φ.IsOrientable) :
    Φ.eulerChar = 2 - 2 * (Φ.genus : ℤ) :=
  TauCeti.SurfaceModel.eulerChar_eq_two_sub_two_mul_genus Φ.toSurfaceModel_isClosed ho

/-- Every nonorientable 2-cell embedding satisfies `Φ.eulerChar = 2 - Φ.genus`. -/
theorem eulerChar_eq_two_sub_genus (hno : ¬ Φ.IsOrientable) :
    Φ.eulerChar = 2 - (Φ.genus : ℤ) :=
  TauCeti.SurfaceModel.eulerChar_eq_two_sub_genus Φ.toSurfaceModel_isClosed hno

/-! #### Reindexing Faces Across Equivalences and Universes -/

private def reindexComplex {F' : Type w'} (e : F' ≃ Φ.Face) : PolygonalComplex.{u, u, w'} where
  graph := G.toSerreGraph
  Face := F'
  sides := fun f ↦ Φ.sides (e f)
  sides_pos := fun f ↦ Φ.sides_pos (e f)
  side := fun f i ↦ Φ.side (e f) i
  tgt_side := fun f i ↦ Φ.tgt_side (e f) i

private lemma reindexComplex_linkDegree {F' : Type w'} (e : F' ≃ Φ.Face) (d : G.Dart) :
    (Φ.reindexComplex e).linkDegree d = Φ.toSurfaceModel.linkDegree d := by
  let C' := Φ.reindexComplex e
  let S := Φ.toSurfaceModel.toPolygonalComplex
  have _ : Finite C'.Face := Finite.of_equiv Φ.Face e.symm
  have _ : Finite C'.Corner := inferInstance
  have hsc : ∀ x : G.Dart, C'.sideCount x = S.sideCount x := fun x ↦ by
    have h1 : C'.sideCount x = Nat.card {c : C'.Corner // C'.outgoing c = x} :=
      C'.sideCount_def x
    have h2 : S.sideCount x = Nat.card {c : S.Corner // S.outgoing c = x} :=
      S.sideCount_def x
    rw [h1, h2]
    refine Nat.card_congr (Equiv.subtypeEquiv (e.sigmaCongr fun _ ↦ Equiv.refl _) fun ⟨f, i⟩ ↦ ?_)
    rw [C'.outgoing_def, S.outgoing_def]
    exact Iff.rfl
  have hl1 : C'.linkDegree d = C'.sideCount d.symm + C'.sideCount d :=
    C'.linkDegree_eq_sideCount_rev_add_sideCount d
  have hl2 : S.linkDegree d = S.sideCount d.symm + S.sideCount d :=
    S.linkDegree_eq_sideCount_rev_add_sideCount d
  exact hl1.trans ((congrArg₂ (· + ·) (hsc d.symm) (hsc d)).trans hl2.symm)

private lemma reindexComplex_hasSurfaceLink {F' : Type w'} (e : F' ≃ Φ.Face) (v : V) :
    (Φ.reindexComplex e).HasSurfaceLink v := by
  let C' := Φ.reindexComplex e
  let S := Φ.toSurfaceModel.toPolygonalComplex
  have _ : Finite C'.Face := Finite.of_equiv Φ.Face e.symm
  have _ : Finite C'.Corner := inferInstance
  have hcastSide : ∀ {a b : Φ.Face} (hab : a = b) (j : Fin (Φ.sides b)),
      Φ.side a (j.cast (congrArg Φ.sides hab.symm)) = Φ.side b j := by
    intro a b hab j; subst hab; rfl
  have hcastPrev : ∀ {a b : Φ.Face} (hab : a = b) (j : Fin (Φ.sides b)),
      Φ.side a ((finRotate (Φ.sides a)).symm (j.cast (congrArg Φ.sides hab.symm))) =
        Φ.side b ((finRotate (Φ.sides b)).symm j) := by intro a b hab j; subst hab; rfl
  have _ : Finite (C'.vertexLink v).E :=
    inferInstanceAs (Finite ({c : C'.Corner // C'.cornerVertex c = v} × Bool))
  obtain ⟨_, hconn, hdeg⟩ := (S.hasSurfaceLink_iff v).mp (Φ.hasSurfaceLink v)
  refine (C'.hasSurfaceLink_iff v).mpr ⟨inferInstance, ?_, ?_⟩
  · let cInv : S.Corner → C'.Corner := fun ⟨f, i⟩ ↦
      ⟨e.symm f, i.cast (congrArg Φ.sides (e.apply_symm_apply f)).symm⟩
    have hcv : ∀ c : S.Corner, C'.cornerVertex (cInv c) = S.cornerVertex c := fun ⟨f, i⟩ ↦ by
      have h1 : (C'.outgoing (cInv ⟨f, i⟩)).fst = C'.cornerVertex (cInv ⟨f, i⟩) :=
        C'.src_outgoing (cInv ⟨f, i⟩)
      have h2 : (S.outgoing ⟨f, i⟩).fst = S.cornerVertex ⟨f, i⟩ := S.src_outgoing ⟨f, i⟩
      have ho : C'.outgoing (cInv ⟨f, i⟩) = S.outgoing ⟨f, i⟩ :=
        (C'.outgoing_def _).trans
          ((hcastSide (e.apply_symm_apply f) i).trans (S.outgoing_def ⟨f, i⟩).symm)
      exact h1.symm.trans ((congrArg (fun d : G.Dart ↦ d.fst) ho).trans h2)
    let hom : (S.vertexLink v).Hom (C'.vertexLink v) :=
      { mapV := id
        mapE := fun ⟨⟨c, hc⟩, b⟩ ↦ (⟨cInv c, (hcv c).trans hc⟩, b)
        map_src := fun ⟨⟨⟨f, i⟩, hc⟩, b⟩ ↦ by
          apply Subtype.ext
          cases b
          · have h1 : ((C'.vertexLink v).src (⟨cInv ⟨f, i⟩, (hcv _).trans hc⟩, false)).val =
                (C'.incoming (cInv ⟨f, i⟩)).symm := C'.vertexLink_src_false _
            have h2 : ((S.vertexLink v).src (⟨⟨f, i⟩, hc⟩, false)).val =
                (S.incoming ⟨f, i⟩).symm := S.vertexLink_src_false _
            refine h1.trans (Eq.trans ?_ h2.symm)
            exact congrArg Dart.symm ((C'.incoming_def _).trans
              ((hcastPrev (e.apply_symm_apply f) i).trans (S.incoming_def ⟨f, i⟩).symm))
          · have h1 : ((C'.vertexLink v).src (⟨cInv ⟨f, i⟩, (hcv _).trans hc⟩, true)).val =
                C'.outgoing (cInv ⟨f, i⟩) := C'.vertexLink_src_true _
            have h2 : ((S.vertexLink v).src (⟨⟨f, i⟩, hc⟩, true)).val =
                S.outgoing ⟨f, i⟩ := S.vertexLink_src_true _
            refine h1.trans (Eq.trans ?_ h2.symm)
            exact (C'.outgoing_def _).trans
              ((hcastSide (e.apply_symm_apply f) i).trans (S.outgoing_def ⟨f, i⟩).symm)
        map_rev := fun ⟨⟨_, _⟩, _⟩ ↦ rfl }
    exact hom.connected_of_surjective Function.surjective_id hconn
  · rcases hdeg with hcirc | ⟨e₁, e₂, hne, hs₁, hs₂, h₁, h₂, hrest⟩
    · exact .inl fun d hd ↦ (Φ.reindexComplex_linkDegree e d).trans (hcirc d hd)
    · exact .inr ⟨e₁, e₂, hne, hs₁, hs₂, (Φ.reindexComplex_linkDegree e e₁).trans h₁,
        (Φ.reindexComplex_linkDegree e e₂).trans h₂,
        fun d hd h1 h2 ↦ (Φ.reindexComplex_linkDegree e d).trans (hrest d hd h1 h2)⟩

/-- Reindex the face type of a surface embedding along an equivalence `e : F' ≃ Φ.Face`. -/
@[expose] def reindexFace {F' : Type w'} (e : F' ≃ Φ.Face) : G.SurfaceEmbedding.{u, w'} where
  Face := F'
  finite_face := Finite.of_equiv Φ.Face e.symm
  sides := fun f ↦ Φ.sides (e f)
  sides_pos := fun f ↦ Φ.sides_pos (e f)
  side := fun f i ↦ Φ.side (e f) i
  tgt_side := fun f i ↦ Φ.tgt_side (e f) i
  connected := Φ.connected
  hasSurfaceLink := by exact Φ.reindexComplex_hasSurfaceLink e
  isClosed := by
    exact isClosed_iff_forall_linkDegree_eq_two.mpr fun d ↦
      (Φ.reindexComplex_linkDegree e d).trans
        (isClosed_iff_forall_linkDegree_eq_two.mp Φ.toSurfaceModel_isClosed d)

@[simp, grind =]
theorem reindexFace_face {F' : Type w'} (e : F' ≃ Φ.Face) :
    (Φ.reindexFace e).Face = F' := rfl

@[simp, grind =]
theorem reindexFace_sides {F' : Type w'} (e : F' ≃ Φ.Face) (f : F') :
    (Φ.reindexFace e).sides f = Φ.sides (e f) := rfl

@[simp, grind =]
theorem reindexFace_side {F' : Type w'} (e : F' ≃ Φ.Face) (f : F')
    (i : Fin ((Φ.reindexFace e).sides f)) :
    (Φ.reindexFace e).side f i = Φ.side (e f) i := rfl

/-- Reindexing faces preserves Euler characteristic. -/
@[simp, grind =]
theorem reindexFace_eulerChar {F' : Type w'} (e : F' ≃ Φ.Face) :
    (Φ.reindexFace e).eulerChar = Φ.eulerChar := by
  rw [eulerChar_def, eulerChar_def, PolygonalComplex.eulerChar_def, PolygonalComplex.eulerChar_def]
  change (Nat.card V : ℤ) - Nat.card G.toSerreGraph.GeomEdge + Nat.card F' =
    Nat.card V - Nat.card G.toSerreGraph.GeomEdge + Nat.card Φ.Face
  rw [Nat.card_congr e]

/-- Reindexing faces preserves orientability. -/
theorem reindexFace_isOrientable_iff {F' : Type w'} (e : F' ≃ Φ.Face) :
    (Φ.reindexFace e).IsOrientable ↔ Φ.IsOrientable := by
  rw [isOrientable_iff, isOrientable_iff, PolygonalComplex.isOrientable_iff,
    PolygonalComplex.isOrientable_iff]
  have houtEq : ∀ (a : F') (j : Fin (Φ.sides (e a))),
      (Φ.reindexFace e).toSurfaceModel.outgoing ⟨a, j⟩ =
        Φ.toSurfaceModel.outgoing ⟨e a, j⟩ := fun a j ↦ by
    rw [(Φ.reindexFace e).toSurfaceModel.outgoing_def, Φ.toSurfaceModel.outgoing_def]
    rfl
  constructor
  · rintro ⟨σ, hσ⟩
    have hcast : ∀ {a b : Φ.Face} (hab : a = b) (j : Fin (Φ.sides b)),
        Φ.side a (j.cast (congrArg Φ.sides hab.symm)) = Φ.side b j := by
      intro a b hab j; subst hab; rfl
    let liftC : Φ.toSurfaceModel.Corner → (Φ.reindexFace e).toSurfaceModel.Corner := fun ⟨f, i⟩ ↦
      ⟨e.symm f, i.cast (congrArg Φ.sides (e.apply_symm_apply f)).symm⟩
    have hout : ∀ c : Φ.toSurfaceModel.Corner,
        (Φ.reindexFace e).toSurfaceModel.outgoing (liftC c) = Φ.toSurfaceModel.outgoing c := by
      rintro ⟨f, i⟩
      refine (houtEq _ _).trans ?_
      rw [Φ.toSurfaceModel.outgoing_def, Φ.toSurfaceModel.outgoing_def]
      exact hcast (e.apply_symm_apply f) i
    have hor : ∀ c : Φ.toSurfaceModel.Corner,
        (Φ.reindexFace e).toSurfaceModel.orientedSide σ (liftC c) =
          Φ.toSurfaceModel.orientedSide (fun f ↦ σ (e.symm f)) c := by
      rintro ⟨f, i⟩
      cases hs : σ (e.symm f)
      · rw [orientedSide_of_eq_false _ hs, orientedSide_of_eq_false _ hs]
        exact congrArg Dart.symm (hout ⟨f, i⟩)
      · rw [orientedSide_of_eq_true _ hs, orientedSide_of_eq_true _ hs, hout ⟨f, i⟩]
    refine ⟨fun f ↦ σ (e.symm f), fun ⟨(f₁ : Φ.Face), (i₁ : Fin (Φ.sides f₁))⟩
        ⟨(f₂ : Φ.Face), (i₂ : Fin (Φ.sides f₂))⟩ hne hgeom ↦ ?_⟩
    have hne' : liftC ⟨f₁, i₁⟩ ≠ liftC ⟨f₂, i₂⟩ := fun h ↦ by
      have hf : f₁ = f₂ := e.symm.injective (congrArg Sigma.fst h)
      subst hf
      have hcast_eq : i₁.cast (congrArg Φ.sides (e.apply_symm_apply f₁)).symm =
          i₂.cast (congrArg Φ.sides (e.apply_symm_apply f₁)).symm :=
        eq_of_heq (Sigma.mk.inj_iff.mp h).2
      exact hne (Fin.ext (by simpa using congrArg Fin.val hcast_eq) ▸ rfl)
    have hgeom' :
        G.toSerreGraph.toGeomEdge ((Φ.reindexFace e).toSurfaceModel.outgoing (liftC ⟨f₁, i₁⟩)) =
        G.toSerreGraph.toGeomEdge ((Φ.reindexFace e).toSurfaceModel.outgoing (liftC ⟨f₂, i₂⟩)) :=
      (congrArg G.toSerreGraph.toGeomEdge (hout ⟨f₁, i₁⟩)).trans
        (hgeom.trans (congrArg G.toSerreGraph.toGeomEdge (hout ⟨f₂, i₂⟩)).symm)
    have hres := hσ (liftC ⟨f₁, i₁⟩) (liftC ⟨f₂, i₂⟩) hne' hgeom'
    exact (hor ⟨f₂, i₂⟩).symm.trans (hres.trans (congrArg Dart.symm (hor ⟨f₁, i₁⟩)))
  · rintro ⟨σ, hσ⟩
    refine ⟨fun f ↦ σ (e f), fun ⟨(f₁ : F'), (i₁ : Fin (Φ.sides (e f₁)))⟩
        ⟨(f₂ : F'), (i₂ : Fin (Φ.sides (e f₂)))⟩ hne hgeom ↦ ?_⟩
    have hne' : (⟨e f₁, i₁⟩ : Φ.toSurfaceModel.Corner) ≠ ⟨e f₂, i₂⟩ := by
      intro h
      have hf : f₁ = f₂ := e.injective (congrArg Sigma.fst h)
      subst hf
      exact hne (eq_of_heq (Sigma.mk.inj_iff.mp h).2 ▸ rfl)
    have hgeom' : G.toSerreGraph.toGeomEdge (Φ.toSurfaceModel.outgoing ⟨e f₁, i₁⟩) =
        G.toSerreGraph.toGeomEdge (Φ.toSurfaceModel.outgoing ⟨e f₂, i₂⟩) := by
      rw [← houtEq, ← houtEq]; exact hgeom
    have hres : Φ.toSurfaceModel.orientedSide σ ⟨e f₂, i₂⟩ =
        (Φ.toSurfaceModel.orientedSide σ ⟨e f₁, i₁⟩).symm := hσ ⟨e f₁, i₁⟩ ⟨e f₂, i₂⟩ hne' hgeom'
    have hor (a : F') (j : Fin (Φ.sides (e a))) :
        (Φ.reindexFace e).toSurfaceModel.orientedSide (fun f ↦ σ (e f)) ⟨a, j⟩ =
          Φ.toSurfaceModel.orientedSide σ ⟨e a, j⟩ := by
      cases hs : σ (e a)
      · rw [orientedSide_of_eq_false _ hs, orientedSide_of_eq_false _ hs]
        exact congrArg Dart.symm (houtEq a j)
      · rw [orientedSide_of_eq_true _ hs, orientedSide_of_eq_true _ hs, houtEq]
    change (Φ.reindexFace e).toSurfaceModel.orientedSide (fun f ↦ σ (e f)) ⟨f₂, i₂⟩ =
      ((Φ.reindexFace e).toSurfaceModel.orientedSide (fun f ↦ σ (e f)) ⟨f₁, i₁⟩).symm
    rwa [hor, hor]

/-- Reindexing faces preserves combinatorial genus. -/
@[simp, grind =]
theorem reindexFace_genus {F' : Type w'} (e : F' ≃ Φ.Face) :
    (Φ.reindexFace e).genus = Φ.genus := by
  classical
  rw [genus_def, genus_def, SurfaceModel.genus_def, SurfaceModel.genus_def]
  have hχ : (Φ.reindexFace e).toSurfaceModel.eulerChar = Φ.toSurfaceModel.eulerChar :=
    Φ.reindexFace_eulerChar e
  have ho : (Φ.reindexFace e).toSurfaceModel.IsOrientable ↔ Φ.toSurfaceModel.IsOrientable :=
    Φ.reindexFace_isOrientable_iff e
  by_cases h : Φ.toSurfaceModel.IsOrientable
  · simp [h, ho.mpr h, hχ]
  · simp [h, mt ho.mp h, hχ]

/-- Every surface embedding can be reindexed to have faces in `Type 0` (namely
`Fin (Nat.card Φ.Face)`). -/
noncomputable def toTypeZero : G.SurfaceEmbedding.{u, 0} :=
  let _ : Fintype Φ.Face := Fintype.ofFinite Φ.Face
  Φ.reindexFace (Fintype.equivFin Φ.Face).symm

/-! #### Face Vertices, Face Edges, and Face Boundary Walks -/

/-- The `i`-th vertex along the boundary of face `f`. -/
@[expose] def faceVertex (f : Φ.Face) (i : Fin (Φ.sides f)) : V := (Φ.side f i).fst

theorem faceVertex_def (f : Φ.Face) (i : Fin (Φ.sides f)) :
    Φ.faceVertex f i = (Φ.side f i).fst := rfl

/-- The set of vertices lying on the boundary of face `f`. -/
def faceVertices (f : Φ.Face) : Set V := Set.range (Φ.faceVertex f)

theorem faceVertices_def (f : Φ.Face) : Φ.faceVertices f = Set.range (Φ.faceVertex f) := (rfl)

@[simp, grind =]
theorem mem_faceVertices_iff {f : Φ.Face} {v : V} :
    v ∈ Φ.faceVertices f ↔ ∃ i : Fin (Φ.sides f), Φ.faceVertex f i = v := Iff.rfl

/-- The set of edges lying on the boundary of face `f`. -/
def faceEdges (f : Φ.Face) : Set (Sym2 V) := Set.range fun i ↦ (Φ.side f i).edge

theorem faceEdges_def (f : Φ.Face) :
    Φ.faceEdges f = Set.range fun i ↦ (Φ.side f i).edge := (rfl)

@[simp, grind =]
theorem mem_faceEdges_iff {f : Φ.Face} {e : Sym2 V} :
    e ∈ Φ.faceEdges f ↔ ∃ i : Fin (Φ.sides f), (Φ.side f i).edge = e := Iff.rfl

private def faceDartList (f : Φ.Face) : List G.Dart := List.ofFn (Φ.side f)

private lemma faceDartList_ne_nil (f : Φ.Face) : Φ.faceDartList f ≠ [] := by
  rw [faceDartList, ne_eq, List.ofFn_eq_nil_iff]
  exact (Φ.sides_pos f).ne'

private lemma faceDartList_isChain (f : Φ.Face) : (Φ.faceDartList f).IsChain G.DartAdj := by
  rw [faceDartList, List.isChain_iff_getElem]
  intro i hi
  simp only [List.length_ofFn, List.getElem_ofFn] at hi ⊢
  have hrot : finRotate (Φ.sides f) ⟨i, by omega⟩ = ⟨i + 1, hi⟩ := by
    ext
    have _ : NeZero (Φ.sides f) := ⟨(Φ.sides_pos f).ne'⟩
    rw [finRotate_apply]
    simp [Fin.val_add, Nat.mod_eq_of_lt hi]
  have h := Φ.tgt_side f ⟨i, by omega⟩
  rwa [hrot] at h

/-- The closed boundary walk of face `f`, starting and ending at
`Φ.faceVertex f ⟨0, Φ.sides_pos f⟩`, with dart list `List.ofFn (Φ.side f)`. -/
def faceWalk (f : Φ.Face) :
    G.Walk (Φ.faceVertex f ⟨0, Φ.sides_pos f⟩) (Φ.faceVertex f ⟨0, Φ.sides_pos f⟩) :=
  (Walk.ofDarts (Φ.faceDartList f) (Φ.faceDartList_ne_nil f) (Φ.faceDartList_isChain f)).copy
    (by
      have hh : (Φ.faceDartList f).head (Φ.faceDartList_ne_nil f) =
          Φ.side f ⟨0, Φ.sides_pos f⟩ := by
        rw [List.head_eq_getElem_zero]; simp [faceDartList]
      exact (congrArg (fun d : G.Dart ↦ d.fst) hh).trans
        (Φ.faceVertex_def f ⟨0, Φ.sides_pos f⟩).symm)
    (by
      have hpos := Φ.sides_pos f
      have hlen : (Φ.faceDartList f).length = Φ.sides f := by simp [faceDartList]
      rw [List.getLast_eq_getElem]
      have hlast : (Φ.faceDartList f)[(Φ.faceDartList f).length - 1]'(by omega) =
          Φ.side f ⟨Φ.sides f - 1, by omega⟩ := by simp [faceDartList]
      rw [hlast]
      have hrot : finRotate (Φ.sides f) ⟨Φ.sides f - 1, by omega⟩ = ⟨0, hpos⟩ := by
        ext
        rcases eq_or_lt_of_le (Nat.succ_le_of_lt hpos) with h1 | hgt
        · omega
        · have _ : NeZero (Φ.sides f) := ⟨hpos.ne'⟩
          rw [finRotate_apply, Fin.val_add]
          have hv1 : ((1 : Fin (Φ.sides f)) : ℕ) = 1 := Nat.mod_eq_of_lt hgt
          rw [hv1, show Φ.sides f - 1 + 1 = Φ.sides f by omega, Nat.mod_self]
      have h := Φ.tgt_side f ⟨Φ.sides f - 1, by omega⟩
      rw [hrot] at h
      exact h.trans (Φ.faceVertex_def f ⟨0, hpos⟩).symm)

/-- The dart list of `Φ.faceWalk f` is `List.ofFn (Φ.side f)`. -/
@[simp]
theorem darts_faceWalk (f : Φ.Face) : (Φ.faceWalk f).darts = List.ofFn (Φ.side f) := by
  unfold faceWalk
  rw [Walk.darts_copy, Walk.darts_ofDarts, faceDartList]

/-- The length of `Φ.faceWalk f` equals `Φ.sides f`. -/
@[simp, grind =]
theorem length_faceWalk (f : Φ.Face) : (Φ.faceWalk f).length = Φ.sides f := by
  rw [← Walk.length_darts, darts_faceWalk, List.length_ofFn]

/-- The edge list of `Φ.faceWalk f` is `List.ofFn fun i ↦ (Φ.side f i).edge`. -/
theorem edges_faceWalk (f : Φ.Face) :
    (Φ.faceWalk f).edges = List.ofFn fun i ↦ (Φ.side f i).edge := by
  rw [Walk.edges, darts_faceWalk, List.map_ofFn]
  rfl

/-- An edge lies in `(Φ.faceWalk f).edges` if and only if it belongs to `Φ.faceEdges f`. -/
theorem mem_edges_faceWalk_iff {f : Φ.Face} {e : Sym2 V} :
    e ∈ (Φ.faceWalk f).edges ↔ e ∈ Φ.faceEdges f := by
  rw [edges_faceWalk, List.mem_ofFn, mem_faceEdges_iff]

/-- Dropping the final vertex of a walk support yields the list of dart source vertices. -/
theorem support_dropLast_eq_map_fst {a b : V} (p : G.Walk a b) :
    p.support.dropLast = p.darts.map fun d ↦ d.fst := by
  induction p with
  | nil => rfl
  | @cons _ _ _ _ q ih =>
    rw [Walk.support_cons, Walk.darts_cons, List.map_cons,
      List.dropLast_cons_of_ne_nil (Walk.support_ne_nil q), ih]

/-- The vertex support of `Φ.faceWalk f` (dropping the repeated closing vertex) is
`List.ofFn (Φ.faceVertex f)`. -/
theorem support_dropLast_faceWalk (f : Φ.Face) :
    (Φ.faceWalk f).support.dropLast = List.ofFn (Φ.faceVertex f) := by
  rw [support_dropLast_eq_map_fst, darts_faceWalk, List.map_ofFn]
  rfl

/-- A vertex lies in `(Φ.faceWalk f).support` if and only if it belongs to `Φ.faceVertices f`. -/
theorem mem_support_faceWalk_iff {f : Φ.Face} {v : V} :
    v ∈ (Φ.faceWalk f).support ↔ v ∈ Φ.faceVertices f := by
  have hsupp : (Φ.faceWalk f).support =
      (Φ.faceWalk f).support.dropLast ++ [Φ.faceVertex f ⟨0, Φ.sides_pos f⟩] := by
    have hne : (Φ.faceWalk f).support ≠ [] := Walk.support_ne_nil _
    have hlast : (Φ.faceWalk f).support.getLast hne = Φ.faceVertex f ⟨0, Φ.sides_pos f⟩ :=
      Walk.getLast_support _
    conv_lhs => rw [← List.dropLast_append_getLast hne, hlast]
  rw [hsupp, support_dropLast_faceWalk, List.mem_append, List.mem_ofFn, List.mem_singleton,
    mem_faceVertices_iff]
  exact ⟨fun h ↦ h.elim id fun h0 ↦ ⟨⟨0, Φ.sides_pos f⟩, h0.symm⟩, Or.inl⟩

/-! #### Strong, Induced, Nonseparating, and Polyhedral Embeddings -/

/-- A surface embedding is *strong* (closed 2-cell embedding with simple face boundaries) if every
face has at least `3` sides and pairwise distinct boundary vertices. -/
def IsStrong : Prop :=
  ∀ f : Φ.Face, 3 ≤ Φ.sides f ∧ Function.Injective (Φ.faceVertex f)

@[simp, grind =]
theorem isStrong_iff :
    Φ.IsStrong ↔ ∀ f : Φ.Face, 3 ≤ Φ.sides f ∧ Function.Injective (Φ.faceVertex f) := Iff.rfl

/-- A surface embedding is strong if and only if every face boundary walk is a simple cycle. -/
theorem isStrong_iff_forall_isCycle :
    Φ.IsStrong ↔ ∀ f : Φ.Face, (Φ.faceWalk f).IsCycle := by
  rw [isStrong_iff]
  refine forall_congr' fun f ↦ ?_
  rw [Walk.isCycle_iff_isPath_dropLast_and_le_length]
  have hlen : 3 ≤ (Φ.faceWalk f).length ↔ 3 ≤ Φ.sides f := by rw [length_faceWalk]
  have hne : ¬ (Φ.faceWalk f).Nil := fun h ↦
    (Φ.sides_pos f).ne' ((Φ.length_faceWalk f).symm.trans (Walk.length_eq_zero_iff.mpr h))
  have hpath : (Φ.faceWalk f).dropLast.IsPath ↔ Function.Injective (Φ.faceVertex f) := by
    rw [Walk.isPath_def, Walk.support_dropLast hne, support_dropLast_faceWalk, List.nodup_ofFn]
  rw [hlen, hpath, and_comm]

/-- Reindexing faces preserves `IsStrong`. -/
theorem reindexFace_isStrong_iff {F' : Type w'} (e : F' ≃ Φ.Face) :
    (Φ.reindexFace e).IsStrong ↔ Φ.IsStrong := by
  rw [isStrong_iff, isStrong_iff]
  exact e.forall_congr fun _ ↦ Iff.rfl

/-- A face `f` of `Φ` is an *induced cycle face* if it is a simple cycle of length `≥ 3` with no
chords in `G`. -/
def IsInducedCycleFace (f : Φ.Face) : Prop :=
  3 ≤ Φ.sides f ∧ Function.Injective (Φ.faceVertex f) ∧
    ∀ i j : Fin (Φ.sides f), G.Adj (Φ.faceVertex f i) (Φ.faceVertex f j) →
      s(Φ.faceVertex f i, Φ.faceVertex f j) ∈ Φ.faceEdges f

@[simp, grind =]
theorem isInducedCycleFace_iff (f : Φ.Face) :
    Φ.IsInducedCycleFace f ↔ 3 ≤ Φ.sides f ∧ Function.Injective (Φ.faceVertex f) ∧
      ∀ i j : Fin (Φ.sides f), G.Adj (Φ.faceVertex f i) (Φ.faceVertex f j) →
        s(Φ.faceVertex f i, Φ.faceVertex f j) ∈ Φ.faceEdges f := Iff.rfl

/-- A face `f` of `Φ` is *nonseparating* if deleting its boundary vertices leaves `G`
preconnected. -/
def IsNonseparatingFace (f : Φ.Face) : Prop :=
  (G.induce (Φ.faceVertices f)ᶜ).Preconnected

@[simp, grind =]
theorem isNonseparatingFace_iff (f : Φ.Face) :
    Φ.IsNonseparatingFace f ↔ (G.induce (Φ.faceVertices f)ᶜ).Preconnected := Iff.rfl

/-- A surface embedding is *polyhedral* (or *peripheral*) if every face is a nonseparating induced
cycle. -/
def IsPolyhedral : Prop :=
  ∀ f : Φ.Face, Φ.IsInducedCycleFace f ∧ Φ.IsNonseparatingFace f

@[simp, grind =]
theorem isPolyhedral_iff :
    Φ.IsPolyhedral ↔ ∀ f : Φ.Face, Φ.IsInducedCycleFace f ∧ Φ.IsNonseparatingFace f := Iff.rfl

/-- Every polyhedral embedding is strong. -/
theorem IsPolyhedral.isStrong {Φ : G.SurfaceEmbedding.{u, w}} (h : Φ.IsPolyhedral) : Φ.IsStrong :=
  fun f ↦ ⟨(h f).1.1, (h f).1.2.1⟩

/-- A surface embedding is *strong polyhedral* if it is polyhedral and for any two distinct faces
`f₁ ≠ f₂`, the induced subgraph on `faceVertices f₁ \ faceVertices f₂` is connected. -/
def IsStrongPolyhedral : Prop :=
  Φ.IsPolyhedral ∧ ∀ f₁ f₂ : Φ.Face, f₁ ≠ f₂ →
    (G.induce (Φ.faceVertices f₁ \ Φ.faceVertices f₂)).Connected

@[simp, grind =]
theorem isStrongPolyhedral_iff :
    Φ.IsStrongPolyhedral ↔ Φ.IsPolyhedral ∧ ∀ f₁ f₂ : Φ.Face, f₁ ≠ f₂ →
      (G.induce (Φ.faceVertices f₁ \ Φ.faceVertices f₂)).Connected := Iff.rfl

/-! #### Handshake and Girth--Face-Length Bounds -/

/-- Geometric edges of `G.toSerreGraph` are in canonical bijection with `G.edgeSet`. -/
private noncomputable def toSerreGraphGeomEdgeEquiv (G : SimpleGraph V) :
    G.toSerreGraph.GeomEdge ≃ G.edgeSet where
  toFun := SerreGraph.GeomEdge.lift G.toSerreGraph
    (fun d ↦ ⟨d.edge, d.edge_mem⟩) (fun d ↦ Subtype.ext d.edge_symm)
  invFun := fun ⟨e, he⟩ ↦
    G.toSerreGraph.toGeomEdge ⟨Quot.out e, G.mem_edgeSet.mp (by
      have hq : s((Quot.out e).1, (Quot.out e).2) = e := Quot.out_eq e
      rwa [hq])⟩
  left_inv := fun x ↦ by
    obtain ⟨d, rfl⟩ := G.toSerreGraph.toGeomEdge_surjective x
    have hlift : SerreGraph.GeomEdge.lift G.toSerreGraph
        (fun d ↦ (⟨d.edge, d.edge_mem⟩ : G.edgeSet)) (fun d ↦ Subtype.ext d.edge_symm)
        (G.toSerreGraph.toGeomEdge d) = ⟨d.edge, d.edge_mem⟩ :=
      SerreGraph.GeomEdge.lift_toGeomEdge _ _ _ d
    simp only [hlift]
    let d' : G.toSerreGraph.E := ⟨Quot.out (Dart.edge d), G.mem_edgeSet.mp (by
      have hq : s((Quot.out (Dart.edge d)).1, (Quot.out (Dart.edge d)).2) = Dart.edge d :=
        Quot.out_eq _
      rw [hq]; exact d.edge_mem)⟩
    change G.toSerreGraph.toGeomEdge d' = G.toSerreGraph.toGeomEdge d
    rw [G.toSerreGraph.toGeomEdge_eq_toGeomEdge_iff]
    have hp : s((Quot.out (Dart.edge d)).1, (Quot.out (Dart.edge d)).2) =
        s((d : G.Dart).fst, (d : G.Dart).snd) := Quot.out_eq (Dart.edge d)
    rcases Sym2.eq_iff.mp hp with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · left; exact Dart.ext _ _ (Prod.ext h1.symm h2.symm)
    · right; exact Dart.ext _ _ (Prod.ext h2.symm h1.symm)
  right_inv := fun ⟨e, he⟩ ↦ by
    let d' : G.toSerreGraph.E := ⟨Quot.out e, G.mem_edgeSet.mp (by
      have hq : s((Quot.out e).1, (Quot.out e).2) = e := Quot.out_eq e
      rwa [hq])⟩
    have hlift : SerreGraph.GeomEdge.lift G.toSerreGraph
        (fun d ↦ (⟨d.edge, d.edge_mem⟩ : G.edgeSet)) (fun d ↦ Subtype.ext d.edge_symm)
        (G.toSerreGraph.toGeomEdge d') = ⟨(d' : G.Dart).edge, (d' : G.Dart).edge_mem⟩ :=
      SerreGraph.GeomEdge.lift_toGeomEdge _ _ _ d'
    exact hlift.trans (Subtype.ext (Quot.out_eq e))

/-- The number of geometric edges of `G.toSerreGraph` equals `G.edgeSet.ncard`. -/
theorem natCard_geomEdge_eq_ncard_edgeSet (G : SimpleGraph V) :
    Nat.card G.toSerreGraph.GeomEdge = G.edgeSet.ncard := by
  rw [Nat.card_congr (toSerreGraphGeomEdgeEquiv G), Nat.card_coe_set_eq]

/-- **Face-side double counting**: the sum of face lengths in a closed 2-cell embedding equals
twice the number of edges of `G`. -/
theorem sum_sides_eq_two_mul_edgeCard :
    (∑ᶠ f : Φ.Face, Φ.sides f) = 2 * G.edgeSet.ncard := by
  change (∑ᶠ f : Φ.toSurfaceModel.Face, Φ.toSurfaceModel.sides f) = 2 * G.edgeSet.ncard
  rw [← Φ.toSurfaceModel.natCard_corner_eq_finsum_sides,
    Φ.toSurfaceModel_isClosed.natCard_corner_eq_two_mul_geomEdge]
  exact congrArg (2 * ·) (natCard_geomEdge_eq_ncard_edgeSet G)

/-- If every face has at least `k` sides, then `k * |Face| ≤ 2 * |E(G)|`. -/
theorem mul_faceCard_le_two_mul_edgeCard {k : ℕ} (hk : ∀ f : Φ.Face, k ≤ Φ.sides f) :
    k * Nat.card Φ.Face ≤ 2 * G.edgeSet.ncard := by
  cases nonempty_fintype Φ.Face
  have hsum := Φ.sum_sides_eq_two_mul_edgeCard
  rw [finsum_eq_sum_of_fintype] at hsum
  have hle : k * Nat.card Φ.Face ≤ ∑ f : Φ.Face, Φ.sides f := by
    calc k * Nat.card Φ.Face = ∑ _f : Φ.Face, k := by
          rw [Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, smul_eq_mul, mul_comm]
      _ ≤ ∑ f : Φ.Face, Φ.sides f := Finset.sum_le_sum fun f _ ↦ hk f
  omega

/-- A reduced (no consecutive dart-reversal backtracks) nonempty closed walk in a simple graph
contains a cycle of length at most the walk's length, hence bounds `G.egirth`. -/
private lemma egirth_le_length_of_closed_no_backtrack {v : V} (p : G.Walk v v)
    (hpos : 0 < p.length)
    (hnoback : ∀ (i : ℕ) (hi : i + 1 < p.darts.length),
      p.darts[i + 1] ≠ (p.darts[i]'(by omega)).symm) :
    G.egirth ≤ p.length := by
  classical
  have hlen_darts : p.darts.length = p.length := Walk.length_darts p
  have hfst : ∀ (k : ℕ) (hk : k < p.darts.length), (p.darts[k]).fst = p.getVert k :=
    fun k hk ↦ congrArg (fun d : G.Dart ↦ d.fst) (Walk.darts_getElem_eq_getVert k hk)
  have hsnd : ∀ (k : ℕ) (hk : k < p.darts.length), (p.darts[k]).snd = p.getVert (k + 1) :=
    fun k hk ↦ congrArg (fun d : G.Dart ↦ d.snd) (Walk.darts_getElem_eq_getVert k hk)
  let P : ℕ → Prop := fun d ↦ 0 < d ∧ ∃ i : ℕ, i + d ≤ p.length ∧ p.getVert i = p.getVert (i + d)
  have hP_ex : ∃ d, P d := ⟨p.length, hpos, 0, by simp, by simp⟩
  set d := Nat.find hP_ex
  obtain ⟨hd_pos, i, hid_le, heq_v⟩ : P d := Nat.find_spec hP_ex
  have hd_le_len : d ≤ p.length := Nat.find_min' hP_ex ⟨hpos, 0, by simp, by simp⟩
  have hd_min : ∀ {m : ℕ}, m < d → ¬ P m := fun hm ↦ Nat.find_min hP_ex hm
  have hd_ne_1 : d ≠ 1 := fun h1 ↦
    (Walk.adj_getVert_succ p (show i < p.length by omega)).ne (h1 ▸ heq_v)
  have hd_ne_2 : d ≠ 2 := fun h2 ↦ by
    have hi1 : i + 1 < p.darts.length := by omega
    have hi0 : i < p.darts.length := by omega
    refine hnoback i hi1 (Dart.ext _ _ (Prod.ext ?_ ?_))
    · rw [hfst (i + 1) hi1]; exact (hsnd i hi0).symm
    · rw [hsnd (i + 1) hi1]; change p.getVert (i + 2) = (p.darts[i]).fst
      rw [hfst i hi0, ← h2]; exact heq_v.symm
  have hd_ge_3 : 3 ≤ d := by omega
  let ds : List G.Dart := (p.darts.drop i).take d
  have hds_len : ds.length = d := by simp [ds, hlen_darts]; omega
  have hds_get : ∀ (k : ℕ) (hk : k < ds.length), ds[k] = p.darts[i + k]'(by omega) := by
    intro k hk; simp [ds]
  have hds_ne : ds ≠ [] := List.length_pos_iff.mp (by omega)
  have hds_chain : ds.IsChain G.DartAdj := by
    rw [List.isChain_iff_getElem]
    intro k hk
    rw [hds_get k (by omega), hds_get (k + 1) hk]
    change (p.darts[i + k]'(by omega)).snd = (p.darts[i + (k + 1)]'(by omega)).fst
    rw [hsnd (i + k) (by omega), hfst (i + (k + 1)) (by omega)]
    exact congrArg p.getVert (by omega)
  let q : G.Walk (p.getVert i) (p.getVert i) :=
    (Walk.ofDarts ds hds_ne hds_chain).copy
      (by rw [List.head_eq_getElem_zero, hds_get 0 (by omega), hfst (i + 0) (by omega)]; simp)
      (by
        rw [List.getLast_eq_getElem, hds_get (ds.length - 1) (by omega),
          hsnd (i + (ds.length - 1)) (by omega),
          show i + (ds.length - 1) + 1 = i + d by omega, ← heq_v])
  have hq_darts : q.darts = ds := by rw [Walk.darts_copy, Walk.darts_ofDarts]
  have hq_len : q.length = d := by rw [← Walk.length_darts, hq_darts, hds_len]
  have hq_ne : ¬ q.Nil := fun h ↦
    (show d ≠ 0 by omega) (hq_len.symm.trans (Walk.length_eq_zero_iff.mpr h))
  have hq_cyc : q.IsCycle := by
    rw [Walk.isCycle_iff_isPath_dropLast_and_le_length]
    refine ⟨?_, by omega⟩
    rw [Walk.isPath_def, Walk.support_dropLast hq_ne, support_dropLast_eq_map_fst, hq_darts,
      List.nodup_iff_injective_getElem]
    rintro ⟨a, ha0⟩ ⟨b, hb0⟩ hval
    have ha : a < ds.length := by simpa using ha0
    have hb : b < ds.length := by simpa using hb0
    simp only [List.getElem_map] at hval
    rw [hds_get a ha, hds_get b hb, hfst (i + a) (by omega), hfst (i + b) (by omega)] at hval
    by_contra hne
    have hab : a ≠ b := fun h ↦ hne (Fin.ext h)
    rcases Nat.lt_or_gt_of_ne hab with hlt | hgt
    · exact hd_min (show b - a < d by omega)
        ⟨by omega, i + a, by omega, by rw [show i + a + (b - a) = i + b by omega]; exact hval⟩
    · exact hd_min (show a - b < d by omega)
        ⟨by omega, i + b, by omega, by
          rw [show i + b + (a - b) = i + a by omega]; exact hval.symm⟩
  calc G.egirth ≤ q.length := hq_cyc.egirth_le_length
    _ = d := by rw [hq_len]
    _ ≤ p.length := Nat.cast_le.mpr hd_le_len

/-- **Girth lower bound on face lengths**: in a closed 2-cell surface embedding of a simple graph
of minimum degree at least `2`, every face has length at least `G.egirth`. -/
theorem egirth_le_sides_of_two_le_degree [Fintype V] [DecidableRel G.Adj]
    (hdeg : ∀ v : V, 2 ≤ G.degree v) (f : Φ.Face) :
    G.egirth ≤ Φ.sides f := by
  classical
  have hno_loop_corner : ∀ c : Φ.toSurfaceModel.Corner,
      Φ.toSurfaceModel.outgoing c ≠ (Φ.toSurfaceModel.incoming c).symm := by
    intro c hloop
    let e : Φ.toSurfaceModel.graph.E := Φ.toSurfaceModel.outgoing c
    let v : Φ.toSurfaceModel.graph.V := Φ.toSurfaceModel.graph.src e
    have hcv : Φ.toSurfaceModel.cornerVertex c = v := (Φ.toSurfaceModel.src_outgoing c).symm
    have hlink2 : Φ.toSurfaceModel.linkDegree e = 2 :=
      isClosed_iff_forall_linkDegree_eq_two.mp Φ.toSurfaceModel_isClosed e
    let d1 : (Φ.toSurfaceModel.vertexLink v).E := (⟨c, hcv⟩, true)
    let d2 : (Φ.toSurfaceModel.vertexLink v).E := (⟨c, hcv⟩, false)
    have hd1_src : ((Φ.toSurfaceModel.vertexLink v).src d1).val = e :=
      Φ.toSurfaceModel.vertexLink_src_true ⟨c, hcv⟩
    have hd2_src : ((Φ.toSurfaceModel.vertexLink v).src d2).val = e :=
      (Φ.toSurfaceModel.vertexLink_src_false ⟨c, hcv⟩).trans hloop.symm
    have hd1_ne_d2 : d1 ≠ d2 := fun h ↦ Bool.noConfusion (congrArg Prod.snd h)
    let Q := {d : (Φ.toSurfaceModel.vertexLink v).E //
      ((Φ.toSurfaceModel.vertexLink v).src d).val = e}
    have _ : Fintype Q := Fintype.ofFinite Q
    have hQcard : Fintype.card Q = 2 :=
      (Nat.card_eq_fintype_card (α := Q)).symm.trans
        ((Φ.toSurfaceModel.linkDegree_def e).symm.trans hlink2)
    have hQall : ∀ q : Q, q.val = d1 ∨ q.val = d2 := by
      intro q
      let q1 : Q := ⟨d1, hd1_src⟩
      let q2 : Q := ⟨d2, hd2_src⟩
      have hpair : ({q1, q2} : Finset Q).card = 2 :=
        Finset.card_pair fun h ↦ hd1_ne_d2 (congrArg Subtype.val h)
      have huniv : ({q1, q2} : Finset Q) = Finset.univ :=
        Finset.eq_univ_of_card _ (hpair.trans hQcard.symm)
      rcases Finset.mem_insert.mp (huniv ▸ Finset.mem_univ q) with rfl | hmem'
      · exact .inl rfl
      · exact .inr (congrArg Subtype.val (Finset.mem_singleton.mp hmem'))
    have hclosed_v : ∀ (d : (Φ.toSurfaceModel.vertexLink v).E),
        (Φ.toSurfaceModel.vertexLink v).src d = ⟨e, rfl⟩ →
        (Φ.toSurfaceModel.vertexLink v).tgt d = ⟨e, rfl⟩ := by
      intro d hd
      rcases hQall ⟨d, congrArg Subtype.val hd⟩ with rfl | rfl
      · exact Subtype.ext hd2_src
      · exact Subtype.ext hd1_src
    have hstay : ∀ (x : (Φ.toSurfaceModel.vertexLink v).V)
        (p : (Φ.toSurfaceModel.vertexLink v).Path ⟨e, rfl⟩ x), x = ⟨e, rfl⟩ := by
      intro x p
      induction p with
      | nil => rfl
      | @cons a b p d ih => subst ih; exact d.property.2.symm.trans (hclosed_v d.val d.property.1)
    let ed : G.Dart := e
    have hdeg_v : 2 ≤ (G.neighborFinset ed.fst).card := hdeg ed.fst
    have he_mem : ed.snd ∈ G.neighborFinset ed.fst :=
      (G.mem_neighborFinset ed.fst ed.snd).mpr ed.adj
    obtain ⟨w, hw⟩ := Finset.card_pos.mp
      (show 0 < ((G.neighborFinset ed.fst).erase ed.snd).card by
        rw [Finset.card_erase_of_mem he_mem]; omega)
    have hw_ne : w ≠ ed.snd := (Finset.mem_erase.mp hw).1
    let e' : G.Dart := ⟨(ed.fst, w), (G.mem_neighborFinset ed.fst w).mp (Finset.mem_erase.mp hw).2⟩
    obtain ⟨-, hconn, -⟩ := (Φ.toSurfaceModel.hasSurfaceLink_iff v).mp (Φ.hasSurfaceLink v)
    obtain ⟨-, hpre⟩ := (Φ.toSurfaceModel.vertexLink v).connected_iff.mp hconn
    obtain ⟨p⟩ := (Φ.toSurfaceModel.vertexLink v).preconnected_iff.mp hpre ⟨e, rfl⟩ ⟨e', rfl⟩
    exact hw_ne (congrArg (fun x : (Φ.toSurfaceModel.vertexLink v).V ↦ (x.val : G.Dart).snd)
      (hstay ⟨e', rfl⟩ p))
  have hlen : (Φ.faceWalk f).length = Φ.sides f := Φ.length_faceWalk f
  rw [← hlen]
  refine egirth_le_length_of_closed_no_backtrack (Φ.faceWalk f) (by rw [hlen]; exact Φ.sides_pos f)
    fun i hi ↦ ?_
  have hdarts := Φ.darts_faceWalk f
  simp only [hdarts, List.length_ofFn, List.getElem_ofFn] at hi ⊢
  have hgt1 : 1 < Φ.sides f := by omega
  have hprev : (finRotate (Φ.sides f)).symm ⟨i + 1, hi⟩ = ⟨i, by omega⟩ := by
    apply (finRotate (Φ.sides f)).injective
    rw [Equiv.apply_symm_apply]
    ext
    have _ : NeZero (Φ.sides f) := ⟨(Φ.sides_pos f).ne'⟩
    rw [finRotate_apply]
    have hv1 : ((1 : Fin (Φ.sides f)) : ℕ) = 1 := Nat.mod_eq_of_lt hgt1
    rw [Fin.val_add, hv1, Nat.mod_eq_of_lt hi]
  have hne := hno_loop_corner ⟨f, ⟨i + 1, hi⟩⟩
  rw [Φ.toSurfaceModel.outgoing_def, Φ.toSurfaceModel.incoming_def] at hne
  change Φ.side f ⟨i + 1, hi⟩ ≠ (Φ.side f ((finRotate (Φ.sides f)).symm ⟨i + 1, hi⟩)).symm at hne
  rwa [hprev] at hne

end SurfaceEmbedding

/-! ### Graph-Level Genus Invariants -/

section GenusInvariants

variable {V : Type u} (G : SimpleGraph V)

/-- `G` has a closed orientable 2-cell embedding of genus at most `g`. -/
def HasOrientableEmbedding (g : ℕ) : Prop :=
  ∃ Φ : G.SurfaceEmbedding.{u, 0}, Φ.IsOrientable ∧ Φ.genus ≤ g

@[simp, grind =]
theorem hasOrientableEmbedding_iff (g : ℕ) :
    G.HasOrientableEmbedding g ↔
      ∃ Φ : G.SurfaceEmbedding.{u, 0}, Φ.IsOrientable ∧ Φ.genus ≤ g := Iff.rfl

/-- Universe-polymorphic constructor for `HasOrientableEmbedding`. -/
theorem hasOrientableEmbedding_of_surfaceEmbedding {g : ℕ} (Φ : G.SurfaceEmbedding.{u, w})
    (ho : Φ.IsOrientable) (hg : Φ.genus ≤ g) : G.HasOrientableEmbedding g := by
  let _ : Fintype Φ.Face := Fintype.ofFinite Φ.Face
  let e := (Fintype.equivFin Φ.Face).symm
  exact ⟨Φ.reindexFace e, (Φ.reindexFace_isOrientable_iff e).mpr ho,
    (Φ.reindexFace_genus e).symm ▸ hg⟩

/-- `G` has a closed nonorientable 2-cell embedding of nonorientable genus at most `g`. -/
def HasNonorientableEmbedding (g : ℕ) : Prop :=
  ∃ Φ : G.SurfaceEmbedding.{u, 0}, ¬ Φ.IsOrientable ∧ Φ.genus ≤ g

@[simp, grind =]
theorem hasNonorientableEmbedding_iff (g : ℕ) :
    G.HasNonorientableEmbedding g ↔
      ∃ Φ : G.SurfaceEmbedding.{u, 0}, ¬ Φ.IsOrientable ∧ Φ.genus ≤ g := Iff.rfl

/-- Universe-polymorphic constructor for `HasNonorientableEmbedding`. -/
theorem hasNonorientableEmbedding_of_surfaceEmbedding {g : ℕ} (Φ : G.SurfaceEmbedding.{u, w})
    (hno : ¬ Φ.IsOrientable) (hg : Φ.genus ≤ g) : G.HasNonorientableEmbedding g := by
  let _ : Fintype Φ.Face := Fintype.ofFinite Φ.Face
  let e := (Fintype.equivFin Φ.Face).symm
  exact ⟨Φ.reindexFace e, mt (Φ.reindexFace_isOrientable_iff e).mp hno,
    (Φ.reindexFace_genus e).symm ▸ hg⟩

/-- `G` has a strong (simple-cycle-faced) closed 2-cell embedding of genus at most `g`. -/
def HasStrongEmbedding (g : ℕ) : Prop :=
  ∃ Φ : G.SurfaceEmbedding.{u, 0}, Φ.IsStrong ∧ Φ.genus ≤ g

@[simp, grind =]
theorem hasStrongEmbedding_iff (g : ℕ) :
    G.HasStrongEmbedding g ↔
      ∃ Φ : G.SurfaceEmbedding.{u, 0}, Φ.IsStrong ∧ Φ.genus ≤ g := Iff.rfl

/-- Universe-polymorphic constructor for `HasStrongEmbedding`. -/
theorem hasStrongEmbedding_of_surfaceEmbedding {g : ℕ} (Φ : G.SurfaceEmbedding.{u, w})
    (hs : Φ.IsStrong) (hg : Φ.genus ≤ g) : G.HasStrongEmbedding g := by
  let _ : Fintype Φ.Face := Fintype.ofFinite Φ.Face
  let e := (Fintype.equivFin Φ.Face).symm
  exact ⟨Φ.reindexFace e, (Φ.reindexFace_isStrong_iff e).mpr hs, (Φ.reindexFace_genus e).symm ▸ hg⟩

/-- `G` has an orientable strong closed 2-cell embedding of genus at most `g`. -/
def HasOrientableStrongEmbedding (g : ℕ) : Prop :=
  ∃ Φ : G.SurfaceEmbedding.{u, 0}, Φ.IsOrientable ∧ Φ.IsStrong ∧ Φ.genus ≤ g

@[simp, grind =]
theorem hasOrientableStrongEmbedding_iff (g : ℕ) :
    G.HasOrientableStrongEmbedding g ↔
      ∃ Φ : G.SurfaceEmbedding.{u, 0}, Φ.IsOrientable ∧ Φ.IsStrong ∧ Φ.genus ≤ g := Iff.rfl

/-- Universe-polymorphic constructor for `HasOrientableStrongEmbedding`. -/
theorem hasOrientableStrongEmbedding_of_surfaceEmbedding {g : ℕ} (Φ : G.SurfaceEmbedding.{u, w})
    (ho : Φ.IsOrientable) (hs : Φ.IsStrong) (hg : Φ.genus ≤ g) :
    G.HasOrientableStrongEmbedding g := by
  let _ : Fintype Φ.Face := Fintype.ofFinite Φ.Face
  let e := (Fintype.equivFin Φ.Face).symm
  exact ⟨Φ.reindexFace e, (Φ.reindexFace_isOrientable_iff e).mpr ho,
    (Φ.reindexFace_isStrong_iff e).mpr hs, (Φ.reindexFace_genus e).symm ▸ hg⟩

/-- The orientable genus of `G` in `ℕ∞` (`⊤` if `G` admits no orientable 2-cell embedding). -/
noncomputable def orientableGenus : ℕ∞ :=
  ⨅ (g : ℕ) (_ : G.HasOrientableEmbedding g), (g : ℕ∞)

theorem orientableGenus_def :
    G.orientableGenus = ⨅ (g : ℕ) (_ : G.HasOrientableEmbedding g), (g : ℕ∞) := (rfl)

/-- The nonorientable genus of `G` in `ℕ∞` (`⊤` if `G` admits no nonorientable 2-cell embedding). -/
noncomputable def nonorientableGenus : ℕ∞ :=
  ⨅ (g : ℕ) (_ : G.HasNonorientableEmbedding g), (g : ℕ∞)

theorem nonorientableGenus_def :
    G.nonorientableGenus = ⨅ (g : ℕ) (_ : G.HasNonorientableEmbedding g), (g : ℕ∞) := (rfl)

/-- The strong genus of `G` in `ℕ∞` (`⊤` if `G` admits no strong 2-cell embedding). -/
noncomputable def strongGenus : ℕ∞ :=
  ⨅ (g : ℕ) (_ : G.HasStrongEmbedding g), (g : ℕ∞)

theorem strongGenus_def :
    G.strongGenus = ⨅ (g : ℕ) (_ : G.HasStrongEmbedding g), (g : ℕ∞) := (rfl)

/-- The orientable strong genus of `G` in `ℕ∞`. -/
noncomputable def orientableStrongGenus : ℕ∞ :=
  ⨅ (g : ℕ) (_ : G.HasOrientableStrongEmbedding g), (g : ℕ∞)

theorem orientableStrongGenus_def :
    G.orientableStrongGenus =
      ⨅ (g : ℕ) (_ : G.HasOrientableStrongEmbedding g), (g : ℕ∞) := (rfl)

private lemma iInf_nat_le_iff {P : ℕ → Prop} (hmono : ∀ {a b}, a ≤ b → P a → P b) (g : ℕ) :
    (⨅ (n : ℕ) (_ : P n), (n : ℕ∞)) ≤ (g : ℕ∞) ↔ P g := by
  classical
  constructor
  · intro hle
    by_cases hex : ∃ n, P n
    · have hm : P (Nat.find hex) := Nat.find_spec hex
      have heq : (⨅ (k : ℕ) (_ : P k), (k : ℕ∞)) = (Nat.find hex : ℕ∞) :=
        le_antisymm (iInf₂_le (Nat.find hex) hm)
          (le_iInf₂ fun k hk ↦ Nat.cast_le.mpr (Nat.find_min' hex hk))
      rw [heq, Nat.cast_le] at hle
      exact hmono hle hm
    · push Not at hex
      have htop : (⨅ (k : ℕ) (_ : P k), (k : ℕ∞)) = ⊤ := by simp [hex]
      rw [htop] at hle
      exact (ENat.natCast_ne_top g (top_le_iff.mp hle)).elim
  · exact fun hg ↦ iInf₂_le g hg

private lemma iInf_nat_lt_top_iff {P : ℕ → Prop} :
    (⨅ (n : ℕ) (_ : P n), (n : ℕ∞)) < ⊤ ↔ ∃ g : ℕ, P g := by
  constructor
  · intro hlt
    by_contra hno
    push Not at hno
    have htop : (⨅ (k : ℕ) (_ : P k), (k : ℕ∞)) = ⊤ := by simp [hno]
    exact lt_irrefl ⊤ (htop ▸ hlt)
  · rintro ⟨g, hg⟩
    exact (iInf₂_le g hg).trans_lt (ENat.natCast_lt_top g)

theorem orientableGenus_le_iff (g : ℕ) :
    G.orientableGenus ≤ g ↔ G.HasOrientableEmbedding g :=
  iInf_nat_le_iff (fun hab ⟨Φ, ho, hg⟩ ↦ ⟨Φ, ho, hg.trans hab⟩) g

theorem orientableGenus_lt_top_iff :
    G.orientableGenus < ⊤ ↔ ∃ g : ℕ, G.HasOrientableEmbedding g :=
  iInf_nat_lt_top_iff

theorem nonorientableGenus_le_iff (g : ℕ) :
    G.nonorientableGenus ≤ g ↔ G.HasNonorientableEmbedding g :=
  iInf_nat_le_iff (fun hab ⟨Φ, hno, hg⟩ ↦ ⟨Φ, hno, hg.trans hab⟩) g

theorem nonorientableGenus_lt_top_iff :
    G.nonorientableGenus < ⊤ ↔ ∃ g : ℕ, G.HasNonorientableEmbedding g :=
  iInf_nat_lt_top_iff

theorem strongGenus_le_iff (g : ℕ) :
    G.strongGenus ≤ g ↔ G.HasStrongEmbedding g :=
  iInf_nat_le_iff (fun hab ⟨Φ, hs, hg⟩ ↦ ⟨Φ, hs, hg.trans hab⟩) g

theorem strongGenus_lt_top_iff :
    G.strongGenus < ⊤ ↔ ∃ g : ℕ, G.HasStrongEmbedding g :=
  iInf_nat_lt_top_iff

theorem orientableStrongGenus_le_iff (g : ℕ) :
    G.orientableStrongGenus ≤ g ↔ G.HasOrientableStrongEmbedding g :=
  iInf_nat_le_iff (fun hab ⟨Φ, ho, hs, hg⟩ ↦ ⟨Φ, ho, hs, hg.trans hab⟩) g

theorem orientableStrongGenus_lt_top_iff :
    G.orientableStrongGenus < ⊤ ↔ ∃ g : ℕ, G.HasOrientableStrongEmbedding g :=
  iInf_nat_lt_top_iff

end GenusInvariants

end SimpleGraph

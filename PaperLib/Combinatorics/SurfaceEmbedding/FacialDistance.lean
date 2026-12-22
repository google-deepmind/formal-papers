/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.SurfaceEmbedding.CutComponents

import Mathlib.Combinatorics.SimpleGraph.Walk.Maps
import Mathlib.Combinatorics.SimpleGraph.Walk.Operations
import Mathlib.Combinatorics.SimpleGraph.Walk.Traversal
import Mathlib.Order.Lattice.Nat

/-!
# Facial Distance in Closed Surface Embeddings

This module defines face chains, facial distance, and facial layers in a closed 2-cell surface
embedding `Φ : G.SurfaceEmbedding`, together with strong-embedding incidence and layer-face
extraction lemmas used to prove strong-embedding genus lower bounds:

1. **Face chains and facial distance (`IsFaceChain`, `facialDist`, `facialLayer`)**:
   A face chain from `x` to `y` is a nonempty list of faces `L` with
   `x ∈ Φ.faceVertices (L.head _)`, `y ∈ Φ.faceVertices (L.getLast _)`, and consecutive faces
   sharing a vertex. For `x ≠ y`, `Φ.facialDist x y` is the minimum length `r ≥ 1` of a face chain
   from `x` to `y`, and `Φ.facialLayer x v` is `0` for `v = x` and `Φ.facialDist x v` otherwise.
   We establish symmetry, the triangle inequality, the `1`-Lipschitz property across faces and
   edges, and the dual lower-bound principle from any `1`-Lipschitz potential.
2. **Strong-embedding face incidence (`exists_unique_two_faces_of_mem_edgeSet_of_isStrong`,
   `faceEdges_ne_of_ne_of_two_le_facialDist`)**:
   In any strong embedding, every edge lies on exactly two distinct faces, and when two vertices
   lie at facial distance at least `2`, distinct faces have distinct edge sets.
3. **Layer-face extraction (`exists_layer_nonfacial_faces`)**:
   Given `G.Adj x y`, a strong embedding `Φ₀` of `G - xy` with `2 ≤ Φ₀.facialDist x y`, and a
   strong embedding `Ψ` of `G`, there exists a `Ψ`-face `F_Ψ` containing `s(x, y)` such that for
   every `j < Φ₀.facialDist x y`, some `Φ₀`-face `C` lies in layers `{j, j + 1}`, shares an edge
   with `F_Ψ`, and is not a facial cycle of `Ψ`.
4. **Concrete witness**: on the tetrahedral sphere embedding of $K_4$, distinct vertices have
   facial distance `1`.

## Main declarations

* `SimpleGraph.SurfaceEmbedding.IsFaceChain`, `SimpleGraph.SurfaceEmbedding.facialDist`,
  `SimpleGraph.SurfaceEmbedding.facialLayer`.
* `SimpleGraph.SurfaceEmbedding.facialLayer_le_add_one_of_mem_faceVertices`,
  `SimpleGraph.SurfaceEmbedding.le_facialLayer_of_lipschitz`,
  `SimpleGraph.SurfaceEmbedding.le_facialDist_of_lipschitz`.
* `SimpleGraph.SurfaceEmbedding.exists_unique_two_faces_of_mem_edgeSet_of_isStrong`,
  `SimpleGraph.SurfaceEmbedding.faceEdges_ne_of_ne_of_two_le_facialDist`,
  `SimpleGraph.SurfaceEmbedding.exists_layer_nonfacial_faces`.
* `SimpleGraph.facialDist_completeGraphFin4`.
-/

public section

universe u w w₁ w₂

namespace SimpleGraph.SurfaceEmbedding

open TauCeti TauCeti.PolygonalComplex TauCeti.SurfaceModel

/-! ### Face Chains, Facial Distance, and Facial Layers -/

section FacialDistAPI

variable {V : Type u} {G : SimpleGraph V} (Φ : G.SurfaceEmbedding.{u, w})

/-- A *face chain* from `x` to `y` in `Φ` is a nonempty list of faces `L` whose first face
contains `x`, whose last face contains `y`, and in which every two consecutive faces share a
vertex. -/
def IsFaceChain (x y : V) (L : List Φ.Face) : Prop :=
  ∃ hne : L ≠ [],
    x ∈ Φ.faceVertices (L.head hne) ∧
    y ∈ Φ.faceVertices (L.getLast hne) ∧
    ∀ (i : ℕ) (hi : i + 1 < L.length),
      ((Φ.faceVertices L[i]) ∩ (Φ.faceVertices L[i + 1])).Nonempty

theorem isFaceChain_def (x y : V) (L : List Φ.Face) :
    Φ.IsFaceChain x y L =
      (∃ hne : L ≠ [],
        x ∈ Φ.faceVertices (L.head hne) ∧
        y ∈ Φ.faceVertices (L.getLast hne) ∧
        ∀ (i : ℕ) (hi : i + 1 < L.length),
          ((Φ.faceVertices L[i]) ∩ (Φ.faceVertices L[i + 1])).Nonempty) := (rfl)

@[simp, grind =]
theorem isFaceChain_iff (x y : V) (L : List Φ.Face) :
    Φ.IsFaceChain x y L ↔
      ∃ hne : L ≠ [],
        x ∈ Φ.faceVertices (L.head hne) ∧
        y ∈ Φ.faceVertices (L.getLast hne) ∧
        ∀ (i : ℕ) (hi : i + 1 < L.length),
          ((Φ.faceVertices L[i]) ∩ (Φ.faceVertices L[i + 1])).Nonempty := Iff.rfl

theorem IsFaceChain.ne_nil {Φ : G.SurfaceEmbedding.{u, w}} {x y : V} {L : List Φ.Face}
    (hL : Φ.IsFaceChain x y L) : L ≠ [] := hL.1

theorem IsFaceChain.pos_length {Φ : G.SurfaceEmbedding.{u, w}} {x y : V} {L : List Φ.Face}
    (hL : Φ.IsFaceChain x y L) : 0 < L.length := List.length_pos_of_ne_nil hL.ne_nil

theorem isFaceChain_singleton {x y : V} {f : Φ.Face}
    (hx : x ∈ Φ.faceVertices f) (hy : y ∈ Φ.faceVertices f) :
    Φ.IsFaceChain x y [f] :=
  ⟨List.cons_ne_nil _ _, hx, hy, fun i hi ↦ by simp at hi⟩

theorem IsFaceChain.reverse {Φ : G.SurfaceEmbedding.{u, w}} {x y : V} {L : List Φ.Face}
    (hL : Φ.IsFaceChain x y L) : Φ.IsFaceChain y x L.reverse := by
  obtain ⟨hne, hx, hy, hadj⟩ := hL
  have hrev_ne : L.reverse ≠ [] := by simpa using hne
  refine ⟨hrev_ne, ?_, ?_, ?_⟩
  · rwa [List.head_reverse]
  · rwa [List.getLast_reverse]
  · intro i hi
    rw [List.length_reverse] at hi
    have hj : L.length - 1 - (i + 1) + 1 < L.length := by omega
    obtain ⟨w, hw1, hw2⟩ := hadj (L.length - 1 - (i + 1)) hj
    refine ⟨w, ?_, ?_⟩
    · rw [List.getElem_reverse]
      have hidx : L.length - 1 - i = L.length - 1 - (i + 1) + 1 := by omega
      simpa [hidx] using hw2
    · rw [List.getElem_reverse]
      exact hw1

theorem IsFaceChain.append {Φ : G.SurfaceEmbedding.{u, w}} {x y z : V} {L₁ L₂ : List Φ.Face}
    (h₁ : Φ.IsFaceChain x y L₁) (h₂ : Φ.IsFaceChain y z L₂) :
    Φ.IsFaceChain x z (L₁ ++ L₂) := by
  obtain ⟨hne₁, hx₁, hy₁, hadj₁⟩ := h₁
  obtain ⟨hne₂, hy₂, hz₂, hadj₂⟩ := h₂
  have hne : L₁ ++ L₂ ≠ [] := List.append_ne_nil_of_left_ne_nil hne₁ L₂
  refine ⟨hne, ?_, ?_, ?_⟩
  · rwa [List.head_append_of_ne_nil hne₁]
  · simp [List.getLast_append_of_ne_nil, hne₂, hz₂]
  · intro i hi
    rw [List.length_append] at hi
    by_cases hlt : i + 1 < L₁.length
    · rw [List.getElem_append_left (by omega), List.getElem_append_left hlt]
      exact hadj₁ i hlt
    · by_cases heq : i + 1 = L₁.length
      · have hi1 : i = L₁.length - 1 := by omega
        rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)]
        refine ⟨y, ?_, ?_⟩
        · have hlast : L₁[i]'(by omega) = L₁.getLast hne₁ := by
            rw [List.getLast_eq_getElem]; congr 1
          rwa [hlast]
        · have hhead : L₂[i + 1 - L₁.length]'(by omega) = L₂.head hne₂ := by
            have hz : i + 1 - L₁.length = 0 := by omega
            simp [hz, List.head_eq_getElem_zero]
          rwa [hhead]
      · rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
        have hj : i - L₁.length + 1 < L₂.length := by omega
        have hidx : i + 1 - L₁.length = i - L₁.length + 1 := by omega
        simpa [hidx] using hadj₂ (i - L₁.length) hj

/-- Every edge of `G` lies on at least one face of `Φ` (containing both endpoints). -/
theorem exists_face_of_adj {u v : V} (huv : G.Adj u v) :
    ∃ f : Φ.Face, s(u, v) ∈ Φ.faceEdges f ∧ u ∈ Φ.faceVertices f ∧ v ∈ Φ.faceVertices f := by
  let S := Φ.toSurfaceModel
  let d : G.Dart := ⟨(u, v), huv⟩
  obtain ⟨⟨f, k⟩, hc | hc⟩ := S.exists_outgoing_eq d
  · have hside : Φ.side f k = d := (S.outgoing_def ⟨f, k⟩).symm.trans hc
    refine ⟨f, Φ.mem_faceEdges_iff.mpr ⟨k, by rw [hside]; rfl⟩,
      Φ.mem_faceVertices_iff.mpr ⟨k, by rw [Φ.faceVertex_def f k, hside]⟩, ?_⟩
    have htgt : Φ.faceVertex f (finRotate (Φ.sides f) k) = v := by
      have h1 := Φ.tgt_side f k
      rw [Φ.faceVertex_def f (finRotate (Φ.sides f) k), ← h1]
      exact congrArg (fun x : G.Dart ↦ x.snd) hside
    exact Φ.mem_faceVertices_iff.mpr ⟨finRotate (Φ.sides f) k, htgt⟩
  · have hside : Φ.side f k = d.symm := (S.outgoing_def ⟨f, k⟩).symm.trans hc
    refine ⟨f, Φ.mem_faceEdges_iff.mpr ⟨k, by rw [hside]; exact d.edge_symm⟩, ?_,
      Φ.mem_faceVertices_iff.mpr ⟨k, by rw [Φ.faceVertex_def f k, hside]; rfl⟩⟩
    have htgt : Φ.faceVertex f (finRotate (Φ.sides f) k) = u := by
      have h1 := Φ.tgt_side f k
      rw [Φ.faceVertex_def f (finRotate (Φ.sides f) k), ← h1]
      exact congrArg (fun x : G.Dart ↦ x.snd) hside
    exact Φ.mem_faceVertices_iff.mpr ⟨finRotate (Φ.sides f) k, htgt⟩

/-- Between any two distinct vertices `x ≠ y` in a closed connected surface embedding `Φ`, there
exists a face chain from `x` to `y`. -/
theorem exists_isFaceChain {x y : V} (hxy : x ≠ y) : ∃ L : List Φ.Face, Φ.IsFaceChain x y L := by
  obtain ⟨p⟩ := (G.toSerreGraph.preconnected_iff.mp
    ((G.toSerreGraph.connected_iff.mp Φ.connected).2)) x y
  have hpath : ∀ {a b : V} (q : G.toSerreGraph.Path a b), a ≠ b →
      ∃ L : List Φ.Face, Φ.IsFaceChain a b L := by
    intro a b q
    induction q with
    | nil => intro hne; exact (hne rfl).elim
    | @cons m n q' d ih =>
      intro hne
      have h1 : d.val.toProd.1 = m := d.property.1
      have h2 : d.val.toProd.2 = n := d.property.2
      have hadj : G.Adj m n := by have h := d.val.adj; rwa [h1, h2] at h
      obtain ⟨f, _, hm, hn⟩ := Φ.exists_face_of_adj hadj
      by_cases ham : a = m
      · subst ham; exact ⟨[f], Φ.isFaceChain_singleton hm hn⟩
      · obtain ⟨L, hL⟩ := ih ham
        exact ⟨L ++ [f], hL.append (Φ.isFaceChain_singleton hm hn)⟩
  exact hpath p hxy

/-- The *facial distance* `Φ.facialDist x y` is the minimum length of a face chain from `x` to
`y` in `Φ`. For `x ≠ y`, this is a positive integer (`0 < Φ.facialDist x y`). -/
noncomputable def facialDist (x y : V) : ℕ :=
  sInf {r : ℕ | ∃ L : List Φ.Face, L.length = r ∧ Φ.IsFaceChain x y L}

theorem facialDist_def (x y : V) :
    Φ.facialDist x y = sInf {r : ℕ | ∃ L : List Φ.Face, L.length = r ∧ Φ.IsFaceChain x y L} :=
  (rfl)

theorem facialDist_le_length {x y : V} {L : List Φ.Face} (hL : Φ.IsFaceChain x y L) :
    Φ.facialDist x y ≤ L.length :=
  Nat.sInf_le ⟨L, rfl, hL⟩

theorem exists_isFaceChain_length_eq {x y : V} (hxy : x ≠ y) :
    ∃ L : List Φ.Face, Φ.IsFaceChain x y L ∧ L.length = Φ.facialDist x y := by
  obtain ⟨L₀, hL₀⟩ := Φ.exists_isFaceChain hxy
  have hne : {r : ℕ | ∃ L : List Φ.Face, L.length = r ∧ Φ.IsFaceChain x y L}.Nonempty :=
    ⟨L₀.length, L₀, rfl, hL₀⟩
  obtain ⟨L, hlen, hL⟩ := Nat.sInf_mem hne
  exact ⟨L, hL, hlen⟩

theorem facialDist_pos {x y : V} (hxy : x ≠ y) : 0 < Φ.facialDist x y := by
  obtain ⟨L, hL, hlen⟩ := Φ.exists_isFaceChain_length_eq hxy
  rw [← hlen]
  exact hL.pos_length

theorem facialDist_symm (x y : V) : Φ.facialDist x y = Φ.facialDist y x := by
  rw [facialDist_def, facialDist_def]
  congr 1
  ext r
  constructor <;> rintro ⟨L, rfl, hL⟩
  · exact ⟨L.reverse, List.length_reverse, hL.reverse⟩
  · exact ⟨L.reverse, List.length_reverse, hL.reverse⟩

theorem facialDist_eq_one_iff {x y : V} (hxy : x ≠ y) :
    Φ.facialDist x y = 1 ↔ ∃ f : Φ.Face, x ∈ Φ.faceVertices f ∧ y ∈ Φ.faceVertices f := by
  constructor
  · intro h1
    obtain ⟨L, hL, hlen⟩ := Φ.exists_isFaceChain_length_eq hxy
    rw [h1] at hlen
    obtain ⟨f, rfl⟩ := List.length_eq_one_iff.mp hlen
    exact ⟨f, hL.2.1, hL.2.2.1⟩
  · rintro ⟨f, hx, hy⟩
    have hle : Φ.facialDist x y ≤ 1 := Φ.facialDist_le_length (Φ.isFaceChain_singleton hx hy)
    have hpos : 0 < Φ.facialDist x y := Φ.facialDist_pos hxy
    omega

theorem facialDist_triangle {x y z : V} (hxy : x ≠ y) (hyz : y ≠ z) :
    Φ.facialDist x z ≤ Φ.facialDist x y + Φ.facialDist y z := by
  obtain ⟨L₁, hL₁, hlen₁⟩ := Φ.exists_isFaceChain_length_eq hxy
  obtain ⟨L₂, hL₂, hlen₂⟩ := Φ.exists_isFaceChain_length_eq hyz
  have h := Φ.facialDist_le_length (hL₁.append hL₂)
  rwa [List.length_append, hlen₁, hlen₂] at h

/-- The facial-distance layer function rooted at `x`: `0` at `x` and `Φ.facialDist x v` for
`v ≠ x`. -/
noncomputable def facialLayer (x v : V) : ℕ := by
  classical
  exact if v = x then 0 else Φ.facialDist x v

theorem facialLayer_def [DecidableEq V] (x v : V) :
    Φ.facialLayer x v = if v = x then 0 else Φ.facialDist x v := by
  unfold facialLayer
  by_cases h : v = x <;> simp [h]

@[simp]
theorem facialLayer_self (x : V) : Φ.facialLayer x x = 0 := by
  classical
  rw [Φ.facialLayer_def]
  simp

theorem facialLayer_of_ne {x v : V} (h : v ≠ x) : Φ.facialLayer x v = Φ.facialDist x v := by
  classical
  rw [Φ.facialLayer_def]
  simp [h]

theorem facialLayer_eq_zero_iff (x v : V) : Φ.facialLayer x v = 0 ↔ v = x := by
  by_cases h : v = x
  · subst h; simp
  · rw [Φ.facialLayer_of_ne h]
    exact ⟨fun hz ↦ ((Φ.facialDist_pos (Ne.symm h)).ne' hz).elim, fun heq ↦ (h heq).elim⟩

/-- **Face-Lipschitz property**: any two vertices on a common face of `Φ` differ in `facialLayer`
by at most `1`. -/
theorem facialLayer_le_add_one_of_mem_faceVertices {x u v : V} {f : Φ.Face}
    (hu : u ∈ Φ.faceVertices f) (hv : v ∈ Φ.faceVertices f) :
    Φ.facialLayer x v ≤ Φ.facialLayer x u + 1 := by
  by_cases hvx : v = x
  · subst hvx; simp
  · rw [Φ.facialLayer_of_ne hvx]
    by_cases hux : u = x
    · subst hux
      rw [Φ.facialLayer_self, zero_add]
      exact Φ.facialDist_le_length (Φ.isFaceChain_singleton hu hv)
    · rw [Φ.facialLayer_of_ne hux]
      obtain ⟨L, hL, hlen⟩ := Φ.exists_isFaceChain_length_eq (Ne.symm hux)
      have h := Φ.facialDist_le_length (hL.append (Φ.isFaceChain_singleton hu hv))
      simpa [hlen] using h

/-- **Edge-Lipschitz property**: adjacent vertices in `G` differ in `facialLayer` by at most `1`. -/
theorem facialLayer_le_add_one_of_adj {x u v : V} (huv : G.Adj u v) :
    Φ.facialLayer x v ≤ Φ.facialLayer x u + 1 := by
  obtain ⟨f, _, hu, hv⟩ := Φ.exists_face_of_adj huv
  exact Φ.facialLayer_le_add_one_of_mem_faceVertices hu hv

/-- **Potential lower bound for `facialLayer`**: any `1`-Lipschitz potential `φ : V → ℕ` with
`φ x = 0` is bounded above by `Φ.facialLayer x`. -/
theorem le_facialLayer_of_lipschitz {x : V} {φ : V → ℕ} (hx : φ x = 0)
    (hlip : ∀ (f : Φ.Face) ⦃u v : V⦄,
      u ∈ Φ.faceVertices f → v ∈ Φ.faceVertices f → φ v ≤ φ u + 1)
    (v : V) : φ v ≤ Φ.facialLayer x v := by
  by_cases hvx : v = x
  · subst hvx; simp [hx]
  · rw [Φ.facialLayer_of_ne hvx]
    obtain ⟨L, ⟨hne, hxL, hvL, hadj⟩, hlen⟩ := Φ.exists_isFaceChain_length_eq (Ne.symm hvx)
    have hbound : ∀ (k : ℕ) (hk : k < L.length) (w : V),
        w ∈ Φ.faceVertices L[k] → φ w ≤ k + 1 := by
      intro k
      induction k with
      | zero =>
        intro hk w hw
        have h0 : L[0]'hk = L.head hne := (List.head_eq_getElem_zero hne).symm
        rw [h0] at hw
        have h := hlip (L.head hne) hxL hw
        omega
      | succ k ih =>
        intro hk w hw
        obtain ⟨z, hz1, hz2⟩ := hadj k hk
        have hz_le : φ z ≤ k + 1 := ih (by omega) z hz1
        have hw_le : φ w ≤ φ z + 1 := hlip L[k + 1] hz2 hw
        omega
    have hlast : L[L.length - 1]'(by have := List.length_pos_of_ne_nil hne; omega) =
        L.getLast hne := (List.getLast_eq_getElem hne).symm
    have hpos : 0 < L.length := List.length_pos_of_ne_nil hne
    have h := hbound (L.length - 1) (by omega) v (hlast.symm ▸ hvL)
    omega

/-- **Potential lower bound for `facialDist`**: any `1`-Lipschitz potential `φ : V → ℕ` with
`φ x = 0` satisfies `φ y ≤ Φ.facialDist x y` for `x ≠ y`. -/
theorem le_facialDist_of_lipschitz {x y : V} (hxy : x ≠ y) {φ : V → ℕ} (hx : φ x = 0)
    (hlip : ∀ (f : Φ.Face) ⦃u v : V⦄,
      u ∈ Φ.faceVertices f → v ∈ Φ.faceVertices f → φ v ≤ φ u + 1) :
    φ y ≤ Φ.facialDist x y := by
  have h := Φ.le_facialLayer_of_lipschitz hx hlip y
  rwa [Φ.facialLayer_of_ne (Ne.symm hxy)] at h

end FacialDistAPI

/-! ### Strong-Embedding Incidence and Layer-Face Extraction -/

section LayerExtraction

variable {V : Type u} {G : SimpleGraph V}

/-- In a strong closed surface embedding `Φ`, every edge `e ∈ G.edgeSet` lies on exactly two
distinct faces of `Φ`. -/
theorem exists_unique_two_faces_of_mem_edgeSet_of_isStrong
    {Φ : G.SurfaceEmbedding.{u, w}} (hstrong : Φ.IsStrong) {e : Sym2 V} (he : e ∈ G.edgeSet) :
    ∃ f₁ f₂ : Φ.Face, f₁ ≠ f₂ ∧ e ∈ Φ.faceEdges f₁ ∧ e ∈ Φ.faceEdges f₂ ∧
      ∀ f : Φ.Face, e ∈ Φ.faceEdges f → f = f₁ ∨ f = f₂ := by
  classical
  let S := Φ.toSurfaceModel
  induction e using Sym2.ind with
  | _ u v =>
    have huv : G.Adj u v := G.mem_edgeSet.mp he
    let d : G.Dart := ⟨(u, v), huv⟩
    have hcard : Nat.card {c : S.Corner // (S.outgoing c : G.Dart).edge = s(u, v)} = 2 := by
      have hsc : S.sideCount d.symm + S.sideCount d = 2 :=
        isClosed_iff_forall_sideCount_eq_two.mp Φ.toSurfaceModel_isClosed d
      rw [S.sideCount_def d.symm, S.sideCount_def d] at hsc
      let _ : Fintype S.Corner := Fintype.ofFinite S.Corner
      have heqv : {c : S.Corner // (S.outgoing c : G.Dart).edge = s(u, v)} ≃
          {c : S.Corner // S.outgoing c = d.symm} ⊕ {c : S.Corner // S.outgoing c = d} :=
        { toFun := fun ⟨c, hc⟩ ↦
            if h : S.outgoing c = d then .inr ⟨c, h⟩
            else .inl ⟨c, by
              rcases Sym2.eq_iff.mp hc with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · exact (h (Dart.ext _ _ (Prod.ext h1 h2))).elim
              · exact Dart.ext _ _ (Prod.ext h1 h2)⟩
          invFun := Sum.elim
            (fun ⟨c, hc⟩ ↦ ⟨c, by rw [hc]; exact d.edge_symm⟩)
            (fun ⟨c, hc⟩ ↦ ⟨c, by rw [hc]; rfl⟩)
          left_inv := fun ⟨c, hc⟩ ↦ by
            dsimp only
            by_cases h : S.outgoing c = d
            · rw [dite_eq_left h]; rfl
            · rw [dite_eq_right h]; rfl
          right_inv := fun x ↦ by
            rcases x with ⟨c, hc⟩ | ⟨c, hc⟩
            · have hne : S.outgoing c ≠ d := fun h ↦
                G.ne_of_adj huv (congrArg (fun z : G.Dart ↦ z.fst) (hc.symm.trans h)).symm
              change (if h : S.outgoing c = d then _ else _) = _
              rw [dite_eq_right hne]
            · change (if h : S.outgoing c = d then _ else _) = _
              rw [dite_eq_left hc] }
      rw [Nat.card_congr heqv, Nat.card_sum]
      exact hsc
    obtain ⟨x₁, x₂, hxne, hxall⟩ := Nat.card_eq_two_iff.mp hcard
    have hnodup : ∀ f : Φ.Face, Function.Injective fun i : Fin (Φ.sides f) ↦
        (Φ.side f i).edge := by
      intro f
      have hcyc := (Φ.isStrong_iff_forall_isCycle.mp hstrong) f
      have hnd : (List.ofFn fun i : Fin (Φ.sides f) ↦ (Φ.side f i).edge).Nodup := by
        rw [← Φ.edges_faceWalk f]; exact hcyc.edges_nodup
      intro i j hij
      exact (List.nodup_ofFn.mp hnd) hij
    have hfne : x₁.val.1 ≠ x₂.val.1 := by
      intro heq
      apply hxne; apply Subtype.ext
      rcases x₁ with ⟨⟨f₁, i₁⟩, h₁⟩
      rcases x₂ with ⟨⟨f₂, i₂⟩, h₂⟩
      dsimp only at heq; subst heq
      have he1 : (Φ.side f₁ i₁).edge = s(u, v) :=
        (congrArg Dart.edge (S.outgoing_def _)).symm.trans h₁
      have he2 : (Φ.side f₁ i₂).edge = s(u, v) :=
        (congrArg Dart.edge (S.outgoing_def _)).symm.trans h₂
      have hi : i₁ = i₂ := hnodup f₁ (he1.trans he2.symm)
      subst hi; rfl
    refine ⟨x₁.val.1, x₂.val.1, hfne, ?_, ?_, ?_⟩
    · exact Φ.mem_faceEdges_iff.mpr
        ⟨x₁.val.2, (congrArg Dart.edge (S.outgoing_def x₁.val)).symm.trans x₁.property⟩
    · exact Φ.mem_faceEdges_iff.mpr
        ⟨x₂.val.2, (congrArg Dart.edge (S.outgoing_def x₂.val)).symm.trans x₂.property⟩
    · intro f hf
      obtain ⟨k, hk⟩ := Φ.mem_faceEdges_iff.mp hf
      let x : {c : S.Corner // (S.outgoing c : G.Dart).edge = s(u, v)} :=
        ⟨⟨f, k⟩, (congrArg Dart.edge (S.outgoing_def ⟨f, k⟩)).trans hk⟩
      have hx_mem : x ∈ ({x₁, x₂} : Set _) := hxall.symm ▸ trivial
      rcases hx_mem with h | h
      · exact .inl (congrArg (fun z ↦ z.val.1) h)
      · exact .inr (congrArg (fun z ↦ z.val.1) h)

/-- Helper: in a connected surface embedding `Φ`, every vertex has an incident neighbor whenever
there exist two distinct vertices. -/
private lemma exists_adj_of_ne {Φ : G.SurfaceEmbedding.{u, w}} {a b : V} (hab : a ≠ b) (v : V) :
    ∃ w : V, G.Adj v w := by
  classical
  obtain ⟨u, hvu⟩ : ∃ u, v ≠ u := if h1 : v = a then ⟨b, h1 ▸ hab⟩ else ⟨a, h1⟩
  obtain ⟨p⟩ := (G.toSerreGraph.preconnected_iff.mp
    ((G.toSerreGraph.connected_iff.mp Φ.connected).2)) v u
  have aux : ∀ {s t : V} (r : G.toSerreGraph.Path s t), s ≠ t → ∃ w, G.Adj s w := by
    intro s t r
    induction r with
    | nil => intro h0; exact (h0 rfl).elim
    | @cons m n r' e' ih =>
      intro h0
      by_cases hsm : s = m
      · subst hsm
        have h1 : e'.val.toProd.1 = s := e'.property.1
        have h2 : e'.val.toProd.2 = n := e'.property.2
        exact ⟨n, by have h := e'.val.adj; rwa [h1, h2] at h⟩
      · exact ih hsm
  exact aux p hvu

/-- In a strong surface embedding `Φ` having two vertices at facial distance at least `2`,
distinct faces have distinct edge sets. -/
theorem faceEdges_ne_of_ne_of_two_le_facialDist
    {Φ : G.SurfaceEmbedding.{u, w}} (hstrong : Φ.IsStrong)
    {x y : V} (hq : 2 ≤ Φ.facialDist x y) {A B : Φ.Face} (hAB : A ≠ B) :
    Φ.faceEdges A ≠ Φ.faceEdges B := by
  intro heq
  have hsum : Φ.faceSumEdges ({A, B} : Set Φ.Face) = ∅ := by
    ext e; simp only [Set.mem_empty_iff_false, iff_false]
    rw [Φ.faceSumEdges_eq_odd_faceEdges_of_isStrong hstrong]
    rintro ⟨heG, hodd⟩
    by_cases hA : e ∈ Φ.faceEdges A
    · have hB : e ∈ Φ.faceEdges B := heq ▸ hA
      have hset : {f : Φ.Face | f ∈ ({A, B} : Set Φ.Face) ∧ e ∈ Φ.faceEdges f} = {A, B} := by
        ext f; simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff,
          and_iff_left_iff_imp]
        rintro (rfl | rfl) <;> assumption
      have hcard :
          Nat.card {f : Φ.Face // f ∈ ({A, B} : Set Φ.Face) ∧ e ∈ Φ.faceEdges f} = 2 := by
        change Nat.card
          (↑({f : Φ.Face | f ∈ ({A, B} : Set Φ.Face) ∧ e ∈ Φ.faceEdges f} : Set _)) = 2
        rw [Nat.card_coe_set_eq, hset, Set.ncard_pair hAB]
      rw [hcard] at hodd
      exact Nat.not_odd_iff_even.mpr even_two hodd
    · have hB : e ∉ Φ.faceEdges B := heq ▸ hA
      have hset : {f : Φ.Face | f ∈ ({A, B} : Set Φ.Face) ∧ e ∈ Φ.faceEdges f} = ∅ := by
        ext f; simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff,
          Set.mem_empty_iff_false, iff_false, not_and]
        rintro (rfl | rfl) <;> assumption
      have hcard :
          Nat.card {f : Φ.Face // f ∈ ({A, B} : Set Φ.Face) ∧ e ∈ Φ.faceEdges f} = 0 := by
        change Nat.card
          (↑({f : Φ.Face | f ∈ ({A, B} : Set Φ.Face) ∧ e ∈ Φ.faceEdges f} : Set _)) = 0
        rw [Nat.card_coe_set_eq, hset, Set.ncard_empty]
      rw [hcard] at hodd
      exact Nat.not_odd_zero hodd
  rcases (Φ.faceSumEdges_eq_empty_iff {A, B}).mp hsum with h | h
  · exact (Set.ext_iff.mp h A).mp (Set.mem_insert A {B})
  · have hne_pair : ∃ a b : V, a ≠ b := by
      let k : Fin (Φ.sides A) := ⟨0, Φ.sides_pos A⟩
      refine ⟨Φ.faceVertex A k, Φ.faceVertex A (finRotate (Φ.sides A) k), ?_⟩
      have hadj := (Φ.side A k).adj
      rw [Φ.faceVertex_def A k, Φ.faceVertex_def A (finRotate (Φ.sides A) k), ← Φ.tgt_side A k]
      exact G.ne_of_adj hadj
    obtain ⟨a, b, hab⟩ := hne_pair
    have hmem_A : ∀ v : V, v ∈ Φ.faceVertices A := by
      intro v
      obtain ⟨w, hvw⟩ := exists_adj_of_ne (Φ := Φ) hab v
      obtain ⟨f, _, hv_f, _⟩ := Φ.exists_face_of_adj hvw
      have hf : f ∈ ({A, B} : Set Φ.Face) := h.symm ▸ trivial
      rcases hf with hfA | hfB
      · exact hfA ▸ hv_f
      · rw [hfB] at hv_f
        obtain ⟨i, hi⟩ := Φ.mem_faceVertices_iff.mp hv_f
        have heB : (Φ.side B i).edge ∈ Φ.faceEdges A := heq ▸ Φ.mem_faceEdges_iff.mpr ⟨i, rfl⟩
        obtain ⟨j, hj⟩ := Φ.mem_faceEdges_iff.mp heB
        have hv_mem : v ∈ (Φ.side A j).edge := by
          rw [hj, ← hi, Φ.faceVertex_def]; exact Sym2.mem_mk_left _ _
        rcases Sym2.mem_iff.mp hv_mem with rfl | rfl
        · exact Φ.mem_faceVertices_iff.mpr ⟨j, rfl⟩
        · exact Φ.mem_faceVertices_iff.mpr ⟨finRotate (Φ.sides A) j, by
            rw [Φ.faceVertex_def, ← Φ.tgt_side A j]⟩
    have hle : Φ.facialDist x y ≤ 1 :=
      Φ.facialDist_le_length (Φ.isFaceChain_singleton (hmem_A x) (hmem_A y))
    omega

/-- Deleting a single edge `s(x, y)` from a facial cycle `F` of a strong embedding `Ψ` yields a
walk in `G - xy` from `x` to `y` whose edges all lie in `Ψ.faceEdges F`. -/
private lemma exists_walk_in_deleteEdge_of_mem_faceEdges
    {x y : V} {Ψ : G.SurfaceEmbedding.{u, w}} (hstrong : Ψ.IsStrong)
    {F : Ψ.Face} (hF : s(x, y) ∈ Ψ.faceEdges F) :
    ∃ P : (G.deleteEdges {s(x, y)}).Walk x y, ∀ e ∈ P.edges, e ∈ Ψ.faceEdges F := by
  let G₀ := G.deleteEdges {s(x, y)}
  obtain ⟨k₀, hk₀⟩ := Ψ.mem_faceEdges_iff.mp hF
  have hcyc : (Ψ.faceWalk F).IsCycle := (Ψ.isStrong_iff_forall_isCycle.mp hstrong) F
  have hnodup : Function.Injective fun i : Fin (Ψ.sides F) ↦ (Ψ.side F i).edge := by
    have hnd : (List.ofFn fun i : Fin (Ψ.sides F) ↦ (Ψ.side F i).edge).Nodup := by
      rw [← Ψ.edges_faceWalk F]; exact hcyc.edges_nodup
    exact fun i j hij ↦ (List.nodup_ofFn.mp hnd) hij
  have hpos : 0 < Ψ.sides F := Ψ.sides_pos F
  have hrot_pow : ∀ (m : ℕ) (i : Fin (Ψ.sides F)),
      (((finRotate (Ψ.sides F)) ^ m) i : ℕ) = (i.val + m) % Ψ.sides F := by
    intro m; induction m with
    | zero => intro i; simp [Nat.mod_eq_of_lt i.isLt]
    | succ m ih =>
      intro i; rw [pow_succ', Equiv.Perm.mul_apply]
      have _ : NeZero (Ψ.sides F) := ⟨hpos.ne'⟩
      have hf : ∀ z : Fin (Ψ.sides F), (finRotate (Ψ.sides F) z : ℕ) = (z.val + 1) % Ψ.sides F :=
        fun z ↦ by rw [finRotate_apply, Fin.val_add, Fin.val_one', Nat.add_mod_mod]
      rw [hf, ih i, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, add_assoc]
  have hwalk_arc : ∀ (m : ℕ), m < Ψ.sides F →
      ∃ P : G₀.Walk (Ψ.faceVertex F (((finRotate (Ψ.sides F)) ^ 1) k₀))
                    (Ψ.faceVertex F (((finRotate (Ψ.sides F)) ^ (m + 1)) k₀)),
        ∀ e ∈ P.edges, e ∈ Ψ.faceEdges F := by
    intro m
    induction m with
    | zero =>
      intro _; exact ⟨Walk.nil, fun _ h ↦ by simp at h⟩
    | succ m ih =>
      intro hm
      obtain ⟨P, hP⟩ := ih (by omega)
      let idx := ((finRotate (Ψ.sides F)) ^ (m + 1)) k₀
      have hidx_ne : idx ≠ k₀ := by
        intro heq
        have hval := congrArg Fin.val heq
        rw [hrot_pow] at hval
        have hmod : (k₀.val + (m + 1)) % Ψ.sides F ≠ k₀.val := by
          by_cases hlt : k₀.val + (m + 1) < Ψ.sides F
          · rw [Nat.mod_eq_of_lt hlt]; omega
          · have hsub : (k₀.val + (m + 1)) % Ψ.sides F = k₀.val + (m + 1) - Ψ.sides F := by
              have h1 := Nat.mod_eq_sub_mod (by omega : Ψ.sides F ≤ k₀.val + (m + 1))
              rw [h1, Nat.mod_eq_of_lt (by omega)]
            omega
        exact hmod hval
      have hedge_ne : (Ψ.side F idx).edge ≠ s(x, y) :=
        fun he ↦ hidx_ne (hnodup (he.trans hk₀.symm))
      have hadj : G₀.Adj (Ψ.faceVertex F idx) (Ψ.faceVertex F (finRotate (Ψ.sides F) idx)) := by
        refine deleteEdges_adj.mpr ⟨?_, ?_⟩
        · have h1 := Ψ.tgt_side F idx
          rw [Ψ.faceVertex_def, Ψ.faceVertex_def, ← h1]
          exact (Ψ.side F idx).adj
        · intro hmem
          have h1 := Ψ.tgt_side F idx
          have heq : s(Ψ.faceVertex F idx, Ψ.faceVertex F (finRotate (Ψ.sides F) idx)) =
              (Ψ.side F idx).edge := by
            rw [Ψ.faceVertex_def, Ψ.faceVertex_def, ← h1]; rfl
          exact hedge_ne (heq.symm.trans (Set.mem_singleton_iff.mp hmem))
      have hrot_succ : finRotate (Ψ.sides F) idx = ((finRotate (Ψ.sides F)) ^ (m + 2)) k₀ := by
        change finRotate (Ψ.sides F) (((finRotate (Ψ.sides F)) ^ (m + 1)) k₀) = _
        rw [← Equiv.Perm.mul_apply, ← pow_succ']
      refine ⟨P.append (Walk.cons (hrot_succ ▸ hadj) Walk.nil), fun e he ↦ ?_⟩
      rw [Walk.edges_append, List.mem_append] at he
      rcases he with he | he
      · exact hP e he
      · simp only [Walk.edges_cons, Walk.edges_nil, List.mem_singleton] at he
        subst he
        have h1 := Ψ.tgt_side F idx
        refine Ψ.mem_faceEdges_iff.mpr ⟨idx, ?_⟩
        rw [← hrot_succ, Ψ.faceVertex_def, Ψ.faceVertex_def, ← h1]; rfl
  obtain ⟨P, hP⟩ := hwalk_arc (Ψ.sides F - 1) (by omega)
  have hstart : Ψ.faceVertex F (((finRotate (Ψ.sides F)) ^ 1) k₀) = (Ψ.side F k₀).snd := by
    rw [pow_one, Ψ.faceVertex_def, ← Ψ.tgt_side F k₀]
  have hend : Ψ.faceVertex F (((finRotate (Ψ.sides F)) ^ (Ψ.sides F - 1 + 1)) k₀) =
      (Ψ.side F k₀).fst := by
    have hidx : ((finRotate (Ψ.sides F)) ^ (Ψ.sides F - 1 + 1)) k₀ = k₀ := by
      ext; rw [hrot_pow, Nat.sub_add_cancel hpos, Nat.add_mod_right, Nat.mod_eq_of_lt k₀.isLt]
    rw [hidx, Ψ.faceVertex_def]
  have hpair : s((Ψ.side F k₀).fst, (Ψ.side F k₀).snd) = s(x, y) := hk₀
  rcases Sym2.eq_iff.mp hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · refine ⟨(P.copy (hstart.trans h2) (hend.trans h1)).reverse, fun e he ↦ ?_⟩
    rw [Walk.edges_reverse, List.mem_reverse, Walk.edges_copy] at he
    exact hP e he
  · refine ⟨P.copy (hstart.trans h2) (hend.trans h1), fun e he ↦ ?_⟩
    rw [Walk.edges_copy] at he
    exact hP e he

/-- Discrete intermediate value along a walk in `G₀`: between any two vertices `a, b` with
`δ a ≤ j` and `j + 1 ≤ δ b`, the walk contains an edge crossing from layer `j` to layer `j + 1`. -/
private lemma exists_edge_crossing_layer
    {G₀ : SimpleGraph V} (Φ₀ : G₀.SurfaceEmbedding.{u, w}) (x : V) :
    ∀ {a b : V} (P : G₀.Walk a b) (j : ℕ),
      Φ₀.facialLayer x a ≤ j → j + 1 ≤ Φ₀.facialLayer x b →
      ∃ u v : V, G₀.Adj u v ∧ s(u, v) ∈ P.edges ∧
        Φ₀.facialLayer x u = j ∧ Φ₀.facialLayer x v = j + 1 := by
  intro a b P
  induction P with
  | nil => intro j ha hb; omega
  | @cons a b c hab P' ih =>
    intro j ha hb
    have hlip := Φ₀.facialLayer_le_add_one_of_adj (x := x) hab
    by_cases hstep : Φ₀.facialLayer x a = j ∧ Φ₀.facialLayer x b = j + 1
    · exact ⟨a, b, hab, List.mem_cons_self, hstep.1, hstep.2⟩
    · have hb_le : Φ₀.facialLayer x b ≤ j := by omega
      obtain ⟨u, v, huv, he, hu, hv⟩ := ih j hb_le hb
      exact ⟨u, v, huv, List.mem_cons_of_mem _ he, hu, hv⟩

/-- **Shared layer-face extraction**: under `G.Adj x y`, a strong embedding `Φ₀` of `G - xy` with
`2 ≤ Φ₀.facialDist x y`, and a strong embedding `Ψ` of `G`, there exists a `Ψ`-face `F_Ψ`
containing `s(x, y)` such that for every layer `j < Φ₀.facialDist x y`, there is a `Φ₀`-face `C`
that:
1. shares an edge with `F_Ψ`,
2. is NOT a facial cycle of `Ψ` (when lifted to `G`), and
3. lies entirely in layers `{j, j + 1}`. -/
theorem exists_layer_nonfacial_faces
    {x y : V} (hxy : G.Adj x y)
    (Φ₀ : (G.deleteEdges {s(x, y)}).SurfaceEmbedding.{u, w₁})
    (hstrong₀ : Φ₀.IsStrong) (hq : 2 ≤ Φ₀.facialDist x y)
    (Ψ : G.SurfaceEmbedding.{u, w₂}) (hstrongΨ : Ψ.IsStrong) :
    ∃ F_Ψ : Ψ.Face, s(x, y) ∈ Ψ.faceEdges F_Ψ ∧
      ∀ j : ℕ, j < Φ₀.facialDist x y →
        ∃ C : Φ₀.Face,
          (∃ e ∈ Φ₀.faceEdges C, e ∈ Ψ.faceEdges F_Ψ) ∧
          ¬ Ψ.IsFacialCycle ((Φ₀.faceWalk C).map (SimpleGraph.Hom.ofLE (deleteEdges_le _))) ∧
          ∀ w ∈ Φ₀.faceVertices C, Φ₀.facialLayer x w = j ∨ Φ₀.facialLayer x w = j + 1 := by
  classical
  let G₀ := G.deleteEdges {s(x, y)}
  obtain ⟨F_Ψ, _, _, hF_Ψ, _, _⟩ :=
    exists_unique_two_faces_of_mem_edgeSet_of_isStrong hstrongΨ (G.mem_edgeSet.mpr hxy)
  obtain ⟨P, hP⟩ := exists_walk_in_deleteEdge_of_mem_faceEdges hstrongΨ hF_Ψ
  refine ⟨F_Ψ, hF_Ψ, fun j hj ↦ ?_⟩
  have hx_ne_y : x ≠ y := G.ne_of_adj hxy
  have hly : Φ₀.facialLayer x y = Φ₀.facialDist x y := Φ₀.facialLayer_of_ne (Ne.symm hx_ne_y)
  obtain ⟨u, v, huv, heP, hlu, hlv⟩ :=
    exists_edge_crossing_layer Φ₀ x P j (by simp) (by omega)
  have heG₀ : s(u, v) ∈ G₀.edgeSet := G₀.mem_edgeSet.mpr huv
  have heG : s(u, v) ∈ G.edgeSet := deleteEdges_le _ huv
  have heF_Ψ : s(u, v) ∈ Ψ.faceEdges F_Ψ := hP s(u, v) heP
  obtain ⟨A, B, hAB, heA, heB, _⟩ :=
    exists_unique_two_faces_of_mem_edgeSet_of_isStrong hstrong₀ heG₀
  have hAB_edges : Φ₀.faceEdges A ≠ Φ₀.faceEdges B :=
    faceEdges_ne_of_ne_of_two_le_facialDist hstrong₀ hq hAB
  obtain ⟨F₁, F₂, _, _, _, hF_only⟩ :=
    exists_unique_two_faces_of_mem_edgeSet_of_isStrong hstrongΨ heG
  have hF_Ψ_eq : F_Ψ = F₁ ∨ F_Ψ = F₂ := hF_only F_Ψ heF_Ψ
  let F_other : Ψ.Face := if F_Ψ = F₁ then F₂ else F₁
  have hF_only' : ∀ F : Ψ.Face, s(u, v) ∈ Ψ.faceEdges F → F = F_Ψ ∨ F = F_other := fun F hF ↦ by
    dsimp only [F_other]
    by_cases h1 : F_Ψ = F₁
    · rw [ite_eq_left h1]
      rcases hF_only F hF with hF1 | hF2
      · exact .inl (hF1.trans h1.symm)
      · exact .inr hF2
    · rw [ite_eq_right h1]
      have h2 : F_Ψ = F₂ := hF_Ψ_eq.resolve_left h1
      rcases hF_only F hF with hF1 | hF2
      · exact .inr hF1
      · exact .inl (hF2.trans h2.symm)
  have hnot_F_Ψ : ∀ C : Φ₀.Face, Φ₀.faceEdges C ≠ Ψ.faceEdges F_Ψ := fun C heq ↦ by
    have hmem : s(x, y) ∈ Φ₀.faceEdges C := heq ▸ hF_Ψ
    obtain ⟨k, hk⟩ := Φ₀.mem_faceEdges_iff.mp hmem
    have hmemG₀ : s(x, y) ∈ G₀.edgeSet := hk ▸ (Φ₀.side C k).edge_mem
    exact (deleteEdges_adj.mp (G₀.mem_edgeSet.mp hmemG₀)).2 (Set.mem_singleton _)
  have hpick : ∃ C : Φ₀.Face, s(u, v) ∈ Φ₀.faceEdges C ∧
      Φ₀.faceEdges C ≠ Ψ.faceEdges F_other := by
    by_cases hA : Φ₀.faceEdges A = Ψ.faceEdges F_other
    · exact ⟨B, heB, fun hB ↦ hAB_edges (hA.trans hB.symm)⟩
    · exact ⟨A, heA, hA⟩
  obtain ⟨C, heC, hC_ne⟩ := hpick
  refine ⟨C, ⟨s(u, v), heC, heF_Ψ⟩, ?_, ?_⟩
  · intro hfac
    obtain ⟨F, _, hF_edges⟩ := (Ψ.isFacialCycle_iff _).mp hfac
    have hmap_edges :
        {e | e ∈ ((Φ₀.faceWalk C).map (SimpleGraph.Hom.ofLE (deleteEdges_le _))).edges} =
        Φ₀.faceEdges C := by
      ext e
      simp only [Set.mem_ofPred_eq, Walk.edges_map, List.mem_map]
      constructor
      · rintro ⟨e', he', rfl⟩
        have h1 : Sym2.map (SimpleGraph.Hom.ofLE (G.deleteEdges_le {s(x, y)})) e' = e' :=
          congrFun Sym2.map_id' e'
        rw [h1]
        exact Φ₀.mem_edges_faceWalk_iff.mp he'
      · intro he
        refine ⟨e, Φ₀.mem_edges_faceWalk_iff.mpr he, congrFun Sym2.map_id' e⟩
    rw [hmap_edges] at hF_edges
    have heF : s(u, v) ∈ Ψ.faceEdges F := hF_edges ▸ heC
    rcases hF_only' F heF with rfl | rfl
    · exact hnot_F_Ψ C hF_edges.symm
    · exact hC_ne hF_edges.symm
  · intro w hw
    obtain ⟨k, hk⟩ := Φ₀.mem_faceEdges_iff.mp heC
    have hu_C : u ∈ Φ₀.faceVertices C := by
      have hm : u ∈ (Φ₀.side C k).edge := by rw [hk]; exact Sym2.mem_mk_left _ _
      rcases Sym2.mem_iff.mp hm with rfl | rfl
      · exact Φ₀.mem_faceVertices_iff.mpr ⟨k, rfl⟩
      · exact Φ₀.mem_faceVertices_iff.mpr ⟨finRotate (Φ₀.sides C) k, by
          rw [Φ₀.faceVertex_def, ← Φ₀.tgt_side C k]⟩
    have hv_C : v ∈ Φ₀.faceVertices C := by
      have hm : v ∈ (Φ₀.side C k).edge := by rw [hk]; exact Sym2.mem_mk_right _ _
      rcases Sym2.mem_iff.mp hm with rfl | rfl
      · exact Φ₀.mem_faceVertices_iff.mpr ⟨k, rfl⟩
      · exact Φ₀.mem_faceVertices_iff.mpr ⟨finRotate (Φ₀.sides C) k, by
          rw [Φ₀.faceVertex_def, ← Φ₀.tgt_side C k]⟩
    have h1 := Φ₀.facialLayer_le_add_one_of_mem_faceVertices (x := x) hu_C hw
    have h2 := Φ₀.facialLayer_le_add_one_of_mem_faceVertices (x := x) hw hv_C
    omega

end LayerExtraction

end SimpleGraph.SurfaceEmbedding

/-! ### Concrete Non-Vacuity Witness on $K_4$ -/

namespace SimpleGraph

/-- On the tetrahedral sphere embedding of $K_4$, distinct vertices `0` and `1` lie on a common
triangular face and therefore have facial distance `1`. -/
theorem facialDist_completeGraphFin4 :
    completeGraphFin4SurfaceEmbedding.facialDist (0 : Fin 4) 1 = 1 := by
  rw [completeGraphFin4SurfaceEmbedding.facialDist_eq_one_iff (by decide : (0 : Fin 4) ≠ 1)]
  obtain ⟨f, _, h0, h1⟩ := completeGraphFin4SurfaceEmbedding.exists_face_of_adj
    (by decide : (⊤ : SimpleGraph (Fin 4)).Adj 0 1)
  exact ⟨f, h0, h1⟩

end SimpleGraph

/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.TriangleForest.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.TriangleForest.DualDefs
public import PaperLib.Combinatorics.SimpleGraph.PlanarHamiltonian.TuttePathDef

import PaperLib.Combinatorics.StructuralDecomposition.TriangleForest.ConvexFaces
import PaperLib.Combinatorics.StructuralDecomposition.ThomassenFaceCycle

/-!
# The Dual Graph of a Triangulated Convex Drawing

For a triangulated convex drawing of a `3`-connected graph, the dual graph (bounded faces plus the
outer face, adjacent when they share an edge) is cubic and every nonempty proper cut has at least
three edges. When there is no separating triangle, a cut with exactly three edges has a singleton
shore. Hence the dual is `3`-connected, and if every face of a set `S` of at least two faces has at
most one neighbour outside `S` (as on a dual cycle), then every component of the dual minus `S`
with at most three attachments on `S` is a single face.
This is the cut lemma of the dual argument in Thomassen's planar triangle-forest theorem
(C. Thomassen, *Decomposing a planar graph into degenerate graphs*, J. Combin. Theory Ser. B 65
(1995), 305--314, Theorem 4.1).
-/

public section

namespace SimpleGraph

open PaperLib.PlanarTriangleForest

namespace ConvexDrawing

variable {V : Type*} {G : SimpleGraph V}

/-! ### Single faces -/

private lemma faceDart_succ_unique (D : ConvexDrawing G) (hD : D.IsTriangulated)
    {f : D.DualVert} {u v v' : V} (h1 : D.faceDart f u v) (h2 : D.faceDart f u v') : v = v' := by
  obtain ⟨p, q, r, hpq, hqr, hpr, hiff⟩ := hD.exists_faceDart_triangle f
  rw [hiff] at h1 h2
  rcases h1 with ⟨h1, h1'⟩ | ⟨h1, h1'⟩ | ⟨h1, h1'⟩ <;>
    rcases h2 with ⟨h2, h2'⟩ | ⟨h2, h2'⟩ | ⟨h2, h2'⟩ <;> subst_vars <;> first | rfl | contradiction

private lemma faceDart_pred_unique (D : ConvexDrawing G) (hD : D.IsTriangulated)
    {f : D.DualVert} {u u' v : V} (h1 : D.faceDart f u v) (h2 : D.faceDart f u' v) : u = u' := by
  obtain ⟨p, q, r, hpq, hqr, hpr, hiff⟩ := hD.exists_faceDart_triangle f
  rw [hiff] at h1 h2
  rcases h1 with ⟨h1, h1'⟩ | ⟨h1, h1'⟩ | ⟨h1, h1'⟩ <;>
    rcases h2 with ⟨h2, h2'⟩ | ⟨h2, h2'⟩ | ⟨h2, h2'⟩ <;> subst_vars <;> first | rfl | contradiction

private lemma exists_pred_of_mem_faceVerts (D : ConvexDrawing G) (hD : D.IsTriangulated)
    {f : D.DualVert} {u : V} (hu : u ∈ D.faceVerts f) : ∃ v, D.faceDart f v u := by
  obtain ⟨p, q, r, hpq, hqr, hpr, hiff⟩ := hD.exists_faceDart_triangle f
  obtain ⟨w, hw⟩ := (D.mem_faceVerts f u).mp hu
  rw [hiff] at hw
  rcases hw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨_, (hiff _ _).mpr (Or.inr (Or.inr ⟨rfl, rfl⟩))⟩
  · exact ⟨_, (hiff _ _).mpr (Or.inl ⟨rfl, rfl⟩)⟩
  · exact ⟨_, (hiff _ _).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩

/-! ### Fans around a vertex -/

private lemma mod_succ_of_lt {i d : ℕ} (h : i % d + 1 < d) : (i + 1) % d = i % d + 1 := by
  rw [← Nat.mod_add_mod, Nat.mod_eq_of_lt h]

private lemma exists_fan [Finite V] (D : ConvexDrawing G) (h3 : G.IsVertexConnected 3) (u : V) :
    ∃ (d : ℕ) (w : ℕ → V) (φ : ℕ → D.DualVert), 3 ≤ d ∧
      (∀ i j, w i = w j → i % d = j % d) ∧ (∀ v, G.Adj u v → ∃ i, w i = v) ∧
      ∀ i, D.faceDart (φ i) u (w i) ∧ D.faceDart (φ i) (w (i + 1)) u := by
  by_cases hu : u ∈ D.outer
  · obtain ⟨F⟩ := exists_outer_vertex_fan h3 D hu
    have hd := F.hd
    refine ⟨F.d, fun i ↦ F.w ⟨i % F.d, Nat.mod_lt _ (by omega)⟩,
      fun i ↦ if h : i % F.d < F.d - 1 then some ⟨F.face ⟨i % F.d, h⟩, F.face_mem _⟩ else none,
      hd, fun i j hij ↦ congrArg Fin.val (F.w_inj hij), fun v hv ↦ ?_, fun i ↦ ?_⟩
    · obtain ⟨i, rfl⟩ := (F.adj_z_iff v).mp hv
      exact ⟨i.val, congrArg F.w (Fin.ext (Nat.mod_eq_of_lt i.isLt))⟩
    · by_cases h : i % F.d < F.d - 1
      · have hrot := F.face_rot ⟨i % F.d, h⟩
        have hmod : (i + 1) % F.d = i % F.d + 1 := mod_succ_of_lt (by omega)
        have hw1 : F.w ⟨(i + 1) % F.d, Nat.mod_lt _ (by omega)⟩ =
            F.w ⟨i % F.d + 1, by omega⟩ := congrArg F.w (Fin.ext hmod)
        simp only [h, ↓reduceDIte, faceDart_some, hw1]
        exact ⟨(hasDirEdge_rotate _ _ _).mp (by rw [hrot]; exact hasDirEdge_head_succ _ _ _ _),
          (hasDirEdge_rotate _ _ _).mp (by rw [hrot]; exact hasDirEdge_last_head _ _ _ _)⟩
      · have hlast : i % F.d = F.d - 1 := by
          have := Nat.mod_lt i (show 0 < F.d by omega); omega
        have hmod : (i + 1) % F.d = 0 := by
          rw [← Nat.mod_add_mod, hlast, Nat.sub_add_cancel (by omega), Nat.mod_self]
        have hw0 : F.w ⟨(i + 1) % F.d, Nat.mod_lt _ (by omega)⟩ = F.w ⟨0, by omega⟩ :=
          congrArg F.w (Fin.ext hmod)
        have hw1 : F.w ⟨i % F.d, Nat.mod_lt _ (by omega)⟩ = F.w ⟨F.d - 1, by omega⟩ :=
          congrArg F.w (Fin.ext hlast)
        simp only [h, ↓reduceDIte, faceDart_none, hw0, hw1]
        have hout := F.outer_eq
        exact ⟨(hasDirEdge_rotate _ _ _).mp (by rw [hout]; exact hasDirEdge_last_head _ _ _ _),
          (hasDirEdge_rotate _ _ _).mp (by rw [hout]; exact hasDirEdge_head_succ _ _ _ _)⟩
  · obtain ⟨F⟩ := exists_interior_vertex_fan h3 D hu
    have hd := F.hd
    refine ⟨F.d, fun i ↦ F.w ⟨i % F.d, Nat.mod_lt _ (by omega)⟩,
      fun i ↦ some ⟨F.face ⟨i % F.d, Nat.mod_lt _ (by omega)⟩, F.face_mem _⟩,
      hd, fun i j hij ↦ congrArg Fin.val (F.w_inj hij), fun v hv ↦ ?_, fun i ↦ ?_⟩
    · obtain ⟨i, rfl⟩ := (F.adj_z_iff v).mp hv
      exact ⟨i.val, congrArg F.w (Fin.ext (Nat.mod_eq_of_lt i.isLt))⟩
    · have hrot := F.face_rot ⟨i % F.d, Nat.mod_lt _ (by omega)⟩
      have hw1 : F.w ⟨(i + 1) % F.d, Nat.mod_lt _ (by omega)⟩ =
          F.w ⟨(i % F.d + 1) % F.d, Nat.mod_lt _ (by omega)⟩ :=
        congrArg F.w (Fin.ext (Nat.mod_add_mod i F.d 1).symm)
      simp only [faceDart_some, hw1]
      exact ⟨(hasDirEdge_rotate _ _ _).mp (by rw [hrot]; exact hasDirEdge_head_succ _ _ _ _),
        (hasDirEdge_rotate _ _ _).mp (by rw [hrot]; exact hasDirEdge_last_head _ _ _ _)⟩

/-- Two faces cannot share two consecutive edges with opposite orientations. -/
private lemma two_shared_false [Finite V] (D : ConvexDrawing G) (hD : D.IsTriangulated)
    (h3 : G.IsVertexConnected 3) {f g : D.DualVert} {a b c : V}
    (hf1 : D.faceDart f a b) (hf2 : D.faceDart f b c) (hg1 : D.faceDart g b a)
    (hg2 : D.faceDart g c b) : False := by
  obtain ⟨d, w, φ, hd, hw, hnb, hφ⟩ := exists_fan D h3 b
  obtain ⟨i, rfl⟩ := hnb c (D.adj_of_faceDart hf2)
  obtain rfl : f = φ i := D.eq_of_faceDart hf2 (hφ i).1
  obtain rfl : a = w (i + 1) := faceDart_pred_unique D hD hf1 (hφ i).2
  obtain rfl : g = φ (i + 1) := D.eq_of_faceDart hg1 (hφ (i + 1)).1
  have hc : w i = w (i + 1 + 1) := faceDart_pred_unique D hD hg2 (hφ (i + 1)).2
  have hdvd : d ∣ i + 1 + 1 - i := (Nat.modEq_iff_dvd' (by omega)).mp (hw _ _ hc)
  rw [show i + 1 + 1 - i = 2 by omega] at hdvd
  have : d ≤ 2 := Nat.le_of_dvd (by omega) hdvd
  omega

/-! ### The face on the left of a dart -/

/-- The face on the left of the dart `u → v` (the outer face when `u` and `v` are not adjacent). -/
private noncomputable def leftFace (D : ConvexDrawing G) (u v : V) : D.DualVert :=
  open Classical in if h : G.Adj u v then (D.existsUnique_faceDart h).exists.choose else none

private lemma faceDart_leftFace (D : ConvexDrawing G) {u v : V} (h : G.Adj u v) :
    D.faceDart (D.leftFace u v) u v := by
  simp only [leftFace, h, ↓reduceDIte]
  exact (D.existsUnique_faceDart h).exists.choose_spec

private lemma leftFace_eq (D : ConvexDrawing G) {f : D.DualVert} {u v : V}
    (h : D.faceDart f u v) : D.leftFace u v = f :=
  D.eq_of_faceDart (D.faceDart_leftFace (D.adj_of_faceDart h)) h

/-- Two distinct darts of a face whose reverses lie on one face are equal. -/
private lemma dart_eq_of_shared [Finite V] (D : ConvexDrawing G) (hD : D.IsTriangulated)
    (h3 : G.IsVertexConnected 3) {f g : D.DualVert} {u v u' v' : V}
    (h1 : D.faceDart f u v) (h2 : D.faceDart f u' v') (h1' : D.faceDart g v u)
    (h2' : D.faceDart g v' u') : u = u' ∧ v = v' := by
  obtain ⟨p, q, r, hpq, hqr, hpr, hiff⟩ := hD.exists_faceDart_triangle f
  have e1 := (hiff u v).mp h1
  have e2 := (hiff u' v').mp h2
  rcases e1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    rcases e2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  all_goals first
    | exact ⟨rfl, rfl⟩
    | exact (two_shared_false D hD h3 h1 h2 h1' h2').elim
    | exact (two_shared_false D hD h3 h2 h1 h2' h1').elim

private lemma faceVerts_eq_of_iff (D : ConvexDrawing G) {f : D.DualVert} {p q r : V}
    (hiff : ∀ x y, D.faceDart f x y ↔ (x = p ∧ y = q) ∨ (x = q ∧ y = r) ∨ (x = r ∧ y = p)) :
    D.faceVerts f = {p, q, r} := by
  ext x
  simp only [mem_faceVerts, hiff, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨y, ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩⟩ <;> simp [h]
  · rintro (rfl | rfl | rfl)
    · exact ⟨q, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨r, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
    · exact ⟨p, Or.inr (Or.inr ⟨rfl, rfl⟩)⟩

/-- A face whose vertices are among the vertices of another face is that face. -/
private lemma eq_of_faceVerts_subset [Finite V] (D : ConvexDrawing G) (hD : D.IsTriangulated)
    (h3 : G.IsVertexConnected 3) {f g : D.DualVert} (h : D.faceVerts g ⊆ D.faceVerts f) :
    g = f := by
  obtain ⟨p, q, r, hpq, hqr, hpr, hf⟩ := hD.exists_faceDart_triangle f
  obtain ⟨p', q', r', hpq', hqr', hpr', hg⟩ := hD.exists_faceDart_triangle g
  rw [faceVerts_eq_of_iff D hf, faceVerts_eq_of_iff D hg] at h
  have hf1 : D.faceDart f p q := (hf p q).mpr (Or.inl ⟨rfl, rfl⟩)
  have hf2 : D.faceDart f q r := (hf q r).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩))
  have hf3 : D.faceDart f r p := (hf r p).mpr (Or.inr (Or.inr ⟨rfl, rfl⟩))
  have hg1 : D.faceDart g p' q' := (hg p' q').mpr (Or.inl ⟨rfl, rfl⟩)
  have hg2 : D.faceDart g q' r' := (hg q' r').mpr (Or.inr (Or.inl ⟨rfl, rfl⟩))
  have hg3 : D.faceDart g r' p' := (hg r' p').mpr (Or.inr (Or.inr ⟨rfl, rfl⟩))
  have m1 : p' ∈ ({p, q, r} : Set V) := h (by simp)
  have m2 : q' ∈ ({p, q, r} : Set V) := h (by simp)
  have m3 : r' ∈ ({p, q, r} : Set V) := h (by simp)
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at m1 m2 m3
  clear h hf hg
  rcases m1 with rfl | rfl | rfl <;> rcases m2 with rfl | rfl | rfl <;>
    rcases m3 with rfl | rfl | rfl
  all_goals first
    | contradiction
    | exact D.eq_of_faceDart hg1 hf1
    | exact D.eq_of_faceDart hg1 hf2
    | exact D.eq_of_faceDart hg1 hf3
    | exact (two_shared_false D hD h3 hf1 hf2 hg3 hg2).elim
    | exact (two_shared_false D hD h3 hf1 hf2 hg2 hg1).elim
    | exact (two_shared_false D hD h3 hf1 hf2 hg1 hg3).elim

/-! ### Each face has three neighbours -/

/-- Every face of a triangulated convex drawing of a `3`-connected graph has exactly three
neighbours in the dual graph. -/
theorem ncard_neighborSet_dualGraph [Finite V] (D : ConvexDrawing G) (hD : D.IsTriangulated)
    (h3 : G.IsVertexConnected 3) (f : D.DualVert) :
    (D.dualGraph.neighborSet f).ncard = 3 := by
  obtain ⟨p, q, r, hpq, hqr, hpr, hiff⟩ := hD.exists_faceDart_triangle f
  have hfpq : D.faceDart f p q := (hiff p q).mpr (Or.inl ⟨rfl, rfl⟩)
  have hfqr : D.faceDart f q r := (hiff q r).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩))
  have hfrp : D.faceDart f r p := (hiff r p).mpr (Or.inr (Or.inr ⟨rfl, rfl⟩))
  have hA := D.faceDart_leftFace (D.adj_of_faceDart hfpq).symm
  have hB := D.faceDart_leftFace (D.adj_of_faceDart hfqr).symm
  have hC := D.faceDart_leftFace (D.adj_of_faceDart hfrp).symm
  have hne : ∀ {g : D.DualVert} {u v : V}, D.faceDart f u v → D.faceDart g v u → f ≠ g := by
    rintro g u v h1 h2 rfl
    exact hD.faceDart_asymm h1 h2
  have hnb : D.dualGraph.neighborSet f =
      {D.leftFace q p, D.leftFace r q, D.leftFace p r} := by
    ext g
    rw [mem_neighborSet, dualGraph_adj]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨-, u, v, h1, h2⟩
      rcases (hiff u v).mp h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl (leftFace_eq D h2).symm
      · exact Or.inr (Or.inl (leftFace_eq D h2).symm)
      · exact Or.inr (Or.inr (leftFace_eq D h2).symm)
    · rintro (rfl | rfl | rfl)
      · exact ⟨hne hfpq hA, p, q, hfpq, hA⟩
      · exact ⟨hne hfqr hB, q, r, hfqr, hB⟩
      · exact ⟨hne hfrp hC, r, p, hfrp, hC⟩
  rw [hnb]
  refine Set.ncard_eq_three.mpr ⟨_, _, _, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_, rfl⟩
  · rw [← h] at hB
    exact two_shared_false D hD h3 hfpq hfqr hA hB
  · rw [← h] at hC
    exact two_shared_false D hD h3 hfrp hfpq hC hA
  · rw [← h] at hC
    exact two_shared_false D hD h3 hfqr hfrp hB hC

/-! ### Primal edges of a dual cut -/

/-- The primal edges whose two faces lie on different sides of `W`. -/
private def cutEdges (D : ConvexDrawing G) (W : Set D.DualVert) : Set (Sym2 V) :=
  {e | ∃ u v, e = s(u, v) ∧ G.Adj u v ∧ D.leftFace u v ∈ W ∧ D.leftFace v u ∉ W}

private lemma mk_mem_cutEdges (D : ConvexDrawing G) (W : Set D.DualVert) {u v : V} :
    s(u, v) ∈ D.cutEdges W ↔ G.Adj u v ∧ (D.leftFace u v ∈ W ↔ D.leftFace v u ∉ W) := by
  constructor
  · rintro ⟨a, b, he, hab, ha, hb⟩
    rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨hab, iff_of_true ha hb⟩
    · exact ⟨hab.symm, iff_of_false hb (not_not.mpr ha)⟩
  · rintro ⟨huv, h⟩
    by_cases hu : D.leftFace u v ∈ W
    · exact ⟨u, v, rfl, huv, hu, h.mp hu⟩
    · exact ⟨v, u, Sym2.eq_swap, huv.symm, not_not.mp (mt h.mpr hu), hu⟩

/-- The dual edge crossing a primal edge. -/
private noncomputable def dualEdge (D : ConvexDrawing G) : Sym2 V → Sym2 D.DualVert :=
  Sym2.lift ⟨fun u v ↦ s(D.leftFace u v, D.leftFace v u), fun _ _ ↦ Sym2.eq_swap⟩

private lemma dualEdge_mk (D : ConvexDrawing G) (u v : V) :
    D.dualEdge s(u, v) = s(D.leftFace u v, D.leftFace v u) := by
  simp [dualEdge]

private lemma ncard_dualCut_eq [Finite V] (D : ConvexDrawing G) (hD : D.IsTriangulated)
    (h3 : G.IsVertexConnected 3) (W : Set D.DualVert) :
    (D.dualCut W).ncard = (D.cutEdges W).ncard := by
  have himage : D.dualEdge '' D.cutEdges W = D.dualCut W := by
    ext e
    constructor
    · rintro ⟨_, ⟨u, v, rfl, huv, hu, hv⟩, rfl⟩
      rw [dualEdge_mk, mem_dualCut]
      exact ⟨_, _, rfl, (D.dualGraph_adj _ _).mpr ⟨fun h ↦ hv (h ▸ hu), u, v,
        D.faceDart_leftFace huv, D.faceDart_leftFace huv.symm⟩, hu, hv⟩
    · intro he
      obtain ⟨f, g, rfl, hfg, hf, hg⟩ := (D.mem_dualCut W e).mp he
      obtain ⟨-, u, v, h1, h2⟩ := (D.dualGraph_adj f g).mp hfg
      refine ⟨s(u, v), ⟨u, v, rfl, D.adj_of_faceDart h1, ?_, ?_⟩, ?_⟩
      · rwa [leftFace_eq D h1]
      · rwa [leftFace_eq D h2]
      · rw [dualEdge_mk, leftFace_eq D h1, leftFace_eq D h2]
  have hinj : Set.InjOn D.dualEdge (D.cutEdges W) := by
    rintro _ ⟨u, v, rfl, huv, -, -⟩ _ ⟨u', v', rfl, huv', -, -⟩ heq
    rw [dualEdge_mk, dualEdge_mk] at heq
    rcases Sym2.eq_iff.mp heq with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · have h1 := D.faceDart_leftFace huv
      have h2 := D.faceDart_leftFace huv'
      have h1' := D.faceDart_leftFace huv.symm
      have h2' := D.faceDart_leftFace huv'.symm
      rw [e1] at h1
      rw [e2] at h1'
      obtain ⟨rfl, rfl⟩ := dart_eq_of_shared D hD h3 h1 h2 h1' h2'
      rfl
    · have h1 := D.faceDart_leftFace huv
      have h2 := D.faceDart_leftFace huv'.symm
      have h1' := D.faceDart_leftFace huv.symm
      have h2' := D.faceDart_leftFace huv'
      rw [e1] at h1
      rw [e2] at h1'
      obtain ⟨rfl, rfl⟩ := dart_eq_of_shared D hD h3 h1 h2 h1' h2'
      exact Sym2.eq_swap
  rw [← himage, hinj.ncard_image]

private lemma even_ncard_union_sdiff [Finite V] {A B : Set V} (h : A.ncard = B.ncard) :
    Even ((A \ B) ∪ (B \ A)).ncard := by
  rw [Set.ncard_union_eq disjoint_sdiff_sdiff]
  have h1 := Set.ncard_inter_add_ncard_sdiff_eq_ncard A B
  have h2 := Set.ncard_inter_add_ncard_sdiff_eq_ncard B A
  rw [Set.inter_comm] at h2
  exact ⟨(A \ B).ncard, by omega⟩

/-- Every vertex has even degree in the primal edges of a dual cut. -/
private lemma even_ncard_cutEdges [Finite V] (D : ConvexDrawing G) (hD : D.IsTriangulated)
    (W : Set D.DualVert) (u : V) : Even {v | s(u, v) ∈ D.cutEdges W}.ncard := by
  have hX : {v | s(u, v) ∈ D.cutEdges W} =
      ({v | G.Adj u v ∧ D.leftFace u v ∈ W} \ {v | G.Adj u v ∧ D.leftFace v u ∈ W}) ∪
      ({v | G.Adj u v ∧ D.leftFace v u ∈ W} \ {v | G.Adj u v ∧ D.leftFace u v ∈ W}) := by
    ext v
    simp only [Set.mem_ofPred_eq, mk_mem_cutEdges, Set.mem_union, Set.mem_sdiff]
    tauto
  rw [hX]
  apply even_ncard_union_sdiff
  have hA : {v | G.Adj u v ∧ D.leftFace u v ∈ W}.ncard = {f | f ∈ W ∧ u ∈ D.faceVerts f}.ncard := by
    refine Set.ncard_congr (fun v _ ↦ D.leftFace u v)
      (fun v hv ↦ ⟨hv.2, (D.mem_faceVerts _ u).mpr ⟨v, D.faceDart_leftFace hv.1⟩⟩)
      (fun a b ha hb hab ↦ ?_) (fun f hf ↦ ?_)
    · have h1 := D.faceDart_leftFace ha.1
      have h2 := D.faceDart_leftFace hb.1
      rw [hab] at h1
      exact faceDart_succ_unique D hD h1 h2
    · obtain ⟨w, hw⟩ := (D.mem_faceVerts f u).mp hf.2
      refine ⟨w, ⟨D.adj_of_faceDart hw, ?_⟩, leftFace_eq D hw⟩
      rw [leftFace_eq D hw]
      exact hf.1
  have hB : {v | G.Adj u v ∧ D.leftFace v u ∈ W}.ncard = {f | f ∈ W ∧ u ∈ D.faceVerts f}.ncard := by
    refine Set.ncard_congr (fun v _ ↦ D.leftFace v u)
      (fun v hv ↦ ⟨hv.2, D.mem_faceVerts_of_faceDart_right (D.faceDart_leftFace hv.1.symm)⟩)
      (fun a b ha hb hab ↦ ?_) (fun f hf ↦ ?_)
    · have h1 := D.faceDart_leftFace ha.1.symm
      have h2 := D.faceDart_leftFace hb.1.symm
      rw [hab] at h1
      exact faceDart_pred_unique D hD h1 h2
    · obtain ⟨w, hw⟩ := exists_pred_of_mem_faceVerts D hD hf.2
      refine ⟨w, ⟨(D.adj_of_faceDart hw).symm, ?_⟩, leftFace_eq D hw⟩
      rw [leftFace_eq D hw]
      exact hf.1
  rw [hA, hB]

/-! ### Even edge sets -/

private lemma exists_ne_mem_of_even {s : Set V} (hs : Even s.ncard) {v : V}
    (hv : v ∈ s) : ∃ w ∈ s, w ≠ v := by
  by_contra h
  push Not at h
  rw [Set.eq_singleton_iff_unique_mem.mpr ⟨hv, h⟩, Set.ncard_singleton] at hs
  exact Nat.not_even_one hs

private lemma exists_two_of_even {X : Set (Sym2 V)}
    (heven : ∀ u, Even {v | s(u, v) ∈ X}.ncard) {u v : V} (huv : s(u, v) ∈ X) :
    ∃ w x, w ≠ v ∧ x ≠ u ∧ s(u, w) ∈ X ∧ s(v, x) ∈ X := by
  obtain ⟨w, hw, hwv⟩ := exists_ne_mem_of_even (heven u) (show v ∈ {v | s(u, v) ∈ X} from huv)
  obtain ⟨x, hx, hxu⟩ := exists_ne_mem_of_even (heven v)
    (show u ∈ {x | s(v, x) ∈ X} by rw [Set.mem_ofPred_eq, Sym2.eq_swap]; exact huv)
  exact ⟨w, x, hwv, hxu, hw, hx⟩

private lemma ncard_three_edges {u v w x : V} (huv : u ≠ v) (hwv : w ≠ v) (hxu : x ≠ u) :
    ({s(u, v), s(u, w), s(v, x)} : Set (Sym2 V)).ncard = 3 := by
  refine Set.ncard_eq_three.mpr ⟨_, _, _, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_, rfl⟩ <;>
    rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact hwv h2.symm
  · exact huv h2.symm
  · exact huv h1
  · exact hxu h1.symm
  · exact huv h1
  · exact hwv h2

private lemma three_le_ncard_of_even [Finite V] {X : Set (Sym2 V)}
    (hloop : ∀ u v, s(u, v) ∈ X → u ≠ v) (heven : ∀ u, Even {v | s(u, v) ∈ X}.ncard)
    (hne : X.Nonempty) : 3 ≤ X.ncard := by
  obtain ⟨e, he⟩ := hne
  induction e using Sym2.ind with | _ u v => ?_
  obtain ⟨w, x, hwv, hxu, hw, hx⟩ := exists_two_of_even heven he
  rw [← ncard_three_edges (hloop u v he) hwv hxu]
  refine Set.ncard_le_ncard fun e he' ↦ ?_
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at he'
  rcases he' with rfl | rfl | rfl <;> assumption

private lemma triangle_of_even [Finite V] {X : Set (Sym2 V)}
    (hloop : ∀ u v, s(u, v) ∈ X → u ≠ v) (heven : ∀ u, Even {v | s(u, v) ∈ X}.ncard)
    (h3 : X.ncard = 3) : ∃ a b c, s(a, b) ∈ X ∧ s(b, c) ∈ X ∧ s(a, c) ∈ X ∧
      ∀ e ∈ X, e = s(a, b) ∨ e = s(b, c) ∨ e = s(a, c) := by
  obtain ⟨e, he⟩ : X.Nonempty := Set.nonempty_of_ncard_ne_zero (by omega)
  induction e using Sym2.ind with | _ u v => ?_
  obtain ⟨w, x, hwv, hxu, hw, hx⟩ := exists_two_of_even heven he
  have hsub : ({s(u, v), s(u, w), s(v, x)} : Set (Sym2 V)) ⊆ X := by
    intro e he'
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at he'
    rcases he' with rfl | rfl | rfl <;> assumption
  have heq : ({s(u, v), s(u, w), s(v, x)} : Set (Sym2 V)) = X :=
    Set.eq_of_subset_of_ncard_le hsub (by rw [ncard_three_edges (hloop u v he) hwv hxu, h3])
  have huw := hloop u w hw
  obtain ⟨y, hy, hyu⟩ := exists_ne_mem_of_even (heven w)
    (show u ∈ {y | s(w, y) ∈ X} by rw [Set.mem_ofPred_eq, Sym2.eq_swap]; exact hw)
  rw [Set.mem_ofPred_eq, ← heq] at hy
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Sym2.eq_iff] at hy
  have hxw : x = w := by
    rcases hy with (⟨h1, -⟩ | ⟨h1, -⟩) | (⟨h1, -⟩ | ⟨-, h2⟩) | (⟨h1, -⟩ | ⟨h1, -⟩)
    · exact absurd h1.symm huw
    · exact absurd h1 hwv
    · exact absurd h1.symm huw
    · exact absurd h2 hyu
    · exact absurd h1 hwv
    · exact h1.symm
  rw [hxw] at hx heq
  refine ⟨u, v, w, he, hx, hw, fun e he' ↦ ?_⟩
  rw [← heq] at he'
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at he'
  rcases he' with h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inr h)
  · exact Or.inr (Or.inl h)

/-! ### Sides of faces around vertices -/

/-- Around a vertex without primal cut edges, all faces lie on one side. -/
private lemma side_local [Finite V] (D : ConvexDrawing G) (h3 : G.IsVertexConnected 3)
    (W : Set D.DualVert) {x : V}
    (hx : ∀ y, G.Adj x y → (D.leftFace x y ∈ W ↔ D.leftFace y x ∈ W))
    {f g : D.DualVert} (hf : x ∈ D.faceVerts f) (hg : x ∈ D.faceVerts g) : (f ∈ W ↔ g ∈ W) := by
  obtain ⟨d, w, φ, -, -, hnb, hφ⟩ := exists_fan D h3 x
  have hface : ∀ {h : D.DualVert}, x ∈ D.faceVerts h → ∃ i, h = φ i := by
    intro h hh
    obtain ⟨y, hy⟩ := (D.mem_faceVerts h x).mp hh
    obtain ⟨i, rfl⟩ := hnb y (D.adj_of_faceDart hy)
    exact ⟨i, D.eq_of_faceDart hy (hφ i).1⟩
  have hstep : ∀ i, (φ (i + 1) ∈ W ↔ φ i ∈ W) := by
    intro i
    rw [← leftFace_eq D (hφ (i + 1)).1, ← leftFace_eq D (hφ i).2]
    exact hx _ (D.adj_of_faceDart (hφ (i + 1)).1)
  have hall : ∀ i, (φ i ∈ W ↔ φ 0 ∈ W) := by
    intro i
    induction i with
    | zero => exact Iff.rfl
    | succ n ih => exact (hstep n).trans ih
  obtain ⟨i, rfl⟩ := hface hf
  obtain ⟨j, rfl⟩ := hface hg
  exact (hall i).trans (hall j).symm

/-- Along a walk through vertices without primal cut edges, all faces lie on one side. -/
private lemma side_walk [Finite V] (D : ConvexDrawing G) (h3 : G.IsVertexConnected 3)
    (W : Set D.DualVert) {P : Set V}
    (hP : ∀ x ∈ P, ∀ y, G.Adj x y → (D.leftFace x y ∈ W ↔ D.leftFace y x ∈ W))
    {x y : V} (p : G.Walk x y) (hp : ∀ z ∈ p.support, z ∈ P) {f g : D.DualVert}
    (hf : x ∈ D.faceVerts f) (hg : y ∈ D.faceVerts g) : (f ∈ W ↔ g ∈ W) := by
  induction p generalizing f with
  | nil => exact side_local D h3 W (hP _ (hp _ (by simp))) hf hg
  | @cons a b c hab q ih =>
    have hb : b ∈ D.faceVerts (D.leftFace a b) :=
      D.mem_faceVerts_of_faceDart_right (D.faceDart_leftFace hab)
    have ha : a ∈ D.faceVerts (D.leftFace a b) :=
      (D.mem_faceVerts _ a).mpr ⟨b, D.faceDart_leftFace hab⟩
    exact (side_local D h3 W (hP a (hp a (by simp))) hf ha).trans
      (ih (fun z hz ↦ hp z (by simp [hz])) hb hg)

private lemma exists_mem_faceVerts (D : ConvexDrawing G) (hD : D.IsTriangulated)
    (f : D.DualVert) : ∃ x, x ∈ D.faceVerts f := by
  obtain ⟨p, q, r, -, -, -, hiff⟩ := hD.exists_faceDart_triangle f
  exact ⟨p, (D.mem_faceVerts f p).mpr ⟨q, (hiff p q).mpr (Or.inl ⟨rfl, rfl⟩)⟩⟩

private lemma ncard_triple_le (a b c : V) : ({a, b, c} : Set V).ncard ≤ 3 := by
  have h1 := Set.ncard_insert_le a ({b, c} : Set V)
  have h2 := Set.ncard_insert_le b ({c} : Set V)
  rw [Set.ncard_singleton] at h2
  omega

/-- **Cut lemma.** Without separating triangles, every nonempty proper set of faces has at least
three edges leaving it, and if exactly three, one of the two shores is a single face. -/
theorem three_le_ncard_dualCut [Finite V] (D : ConvexDrawing G) (hD : D.IsTriangulated)
    (h3 : G.IsVertexConnected 3) (hnosep : ∀ a b c : V, ¬ IsSeparatingTriangle G a b c)
    {W : Set D.DualVert} (hW : W.Nonempty) (hW' : Wᶜ.Nonempty) :
    3 ≤ (D.dualCut W).ncard ∧ ((D.dualCut W).ncard = 3 → W.Subsingleton ∨ Wᶜ.Subsingleton) := by
  have hloop : ∀ u v, s(u, v) ∈ D.cutEdges W → u ≠ v :=
    fun u v h ↦ ((D.mk_mem_cutEdges W).mp h).1.ne
  have heven : ∀ u, Even {v | s(u, v) ∈ D.cutEdges W}.ncard := even_ncard_cutEdges D hD W
  have hoff : ∀ x y, s(x, y) ∉ D.cutEdges W → G.Adj x y →
      (D.leftFace x y ∈ W ↔ D.leftFace y x ∈ W) := by
    intro x y hxy hadj
    rw [mk_mem_cutEdges] at hxy
    tauto
  rw [ncard_dualCut_eq D hD h3 W]
  have hne : (D.cutEdges W).Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty] at hempty
    obtain ⟨f, hf⟩ := hW
    obtain ⟨g, hg⟩ := hW'
    obtain ⟨x, hx⟩ := exists_mem_faceVerts D hD f
    obtain ⟨y, hy⟩ := exists_mem_faceVerts D hD g
    obtain ⟨p⟩ := (h3.connected (by norm_num)).preconnected x y
    exact hg ((side_walk D h3 W (P := Set.univ)
      (fun x _ y hxy ↦ hoff x y (by simp [hempty]) hxy) p (fun _ _ ↦ trivial) hx hy).mp hf)
  refine ⟨three_le_ncard_of_even hloop heven hne, fun hX ↦ ?_⟩
  obtain ⟨a, b, c, hab, hbc, hac, hall⟩ := triangle_of_even hloop heven hX
  have hconn : (G.induce ({a, b, c} : Set V)ᶜ).Preconnected := by
    by_contra hnc
    exact hnosep a b c (isSeparatingTriangle_iff.mpr ⟨((D.mk_mem_cutEdges W).mp hab).1,
      ((D.mk_mem_cutEdges W).mp hbc).1, ((D.mk_mem_cutEdges W).mp hac).1, hnc⟩)
  have hP : ∀ x ∈ ({a, b, c} : Set V)ᶜ, ∀ y, G.Adj x y →
      (D.leftFace x y ∈ W ↔ D.leftFace y x ∈ W) := by
    intro x hx y hxy
    refine hoff x y (fun hmem ↦ hx ?_) hxy
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    rcases hall _ hmem with h | h | h <;> rcases Sym2.eq_iff.mp h with ⟨h1, -⟩ | ⟨h1, -⟩ <;>
      simp [h1]
  obtain ⟨x0, hx0⟩ : ∃ x0, x0 ∉ ({a, b, c} : Set V) := by
    by_contra hin
    push Not at hin
    have hcard : 3 + 1 ≤ Nat.card V := h3.add_one_le_natCard
    have : Nat.card V ≤ 3 := by
      rw [← Set.ncard_univ]
      exact (Set.ncard_le_ncard fun x _ ↦ hin x).trans (ncard_triple_le a b c)
    omega
  obtain ⟨y0, hy0⟩ := exists_adj_of_isVertexConnected_three h3 x0
  have hf0 : x0 ∈ D.faceVerts (D.leftFace x0 y0) :=
    (D.mem_faceVerts _ _).mpr ⟨y0, D.faceDart_leftFace hy0⟩
  have hsub : ∀ f, (f ∈ W ↔ D.leftFace x0 y0 ∉ W) → D.faceVerts f ⊆ {a, b, c} := by
    intro f hf x hxf
    by_contra hx
    obtain ⟨p, hp⟩ := reachable_induce_iff.mp (hconn ⟨x, hx⟩ ⟨x0, hx0⟩)
    have := side_walk D h3 W hP p hp hxf hf0
    tauto
  have huniq : ∀ f g, D.faceVerts f ⊆ {a, b, c} → D.faceVerts g ⊆ {a, b, c} → f = g := by
    intro f g hf hg
    obtain ⟨p, q, r, hpq, hqr, hpr, hiff⟩ := hD.exists_faceDart_triangle f
    have heq : D.faceVerts f = {a, b, c} := by
      refine Set.eq_of_subset_of_ncard_le hf ?_
      rw [faceVerts_eq_of_iff D hiff, Set.ncard_eq_three.mpr ⟨p, q, r, hpq, hpr, hqr, rfl⟩]
      exact ncard_triple_le a b c
    exact (eq_of_faceVerts_subset D hD h3 (hg.trans heq.ge)).symm
  by_cases h0 : D.leftFace x0 y0 ∈ W
  · exact Or.inr fun f hf g hg ↦ huniq f g (hsub f (iff_of_false hf (not_not.mpr h0)))
      (hsub g (iff_of_false hg (not_not.mpr h0)))
  · exact Or.inl fun f hf g hg ↦ huniq f g (hsub f (iff_of_true hf h0))
      (hsub g (iff_of_true hg h0))

/-- Without separating triangles, the dual graph is `3`-connected. -/
theorem dualGraph_isVertexConnected_three [Finite V] (D : ConvexDrawing G)
    (hD : D.IsTriangulated) (h3 : G.IsVertexConnected 3)
    (hnosep : ∀ a b c : V, ¬ IsSeparatingTriangle G a b c) : D.dualGraph.IsVertexConnected 3 := by
  have hreg : ∀ f, (D.dualGraph.neighborSet f).ncard = 3 := D.ncard_neighborSet_dualGraph hD h3
  have hsmall : ∀ Z : Set D.DualVert, (D.dualCut Z).ncard ≤ 3 → 2 ≤ Z.ncard → 2 ≤ Zᶜ.ncard →
      False := by
    intro Z hZ h2 h2'
    obtain ⟨hge, hsing⟩ := D.three_le_ncard_dualCut (W := Z) hD h3 hnosep
      (Set.nonempty_of_ncard_ne_zero (by omega)) (Set.nonempty_of_ncard_ne_zero (by omega))
    rcases hsing (by omega) with h | h
    · have := Set.ncard_le_one_iff_subsingleton.mpr h
      omega
    · have := Set.ncard_le_one_iff_subsingleton.mpr h
      omega
  have h4_insert : ∀ w, (insert w (D.dualGraph.neighborSet w)).ncard = 4 := fun w ↦ by
    rw [Set.ncard_insert_of_notMem (fun h ↦ D.dualGraph.loopless.irrefl w h), hreg w]
  rw [isVertexConnected_iff]
  refine ⟨?_, fun s hs_lt ⟨u₀, hu₀⟩ ⟨v₀, hv₀⟩ ↦ ?_⟩
  · have hcard : 4 ≤ Nat.card D.DualVert := by
      rw [← Set.ncard_univ, ← h4_insert none]
      exact Set.ncard_le_ncard (Set.subset_univ _)
    rw [ENat.card_eq_coe_natCard]
    exact_mod_cast hcard
  · by_contra hnot_reach
    have hs_le : s.ncard ≤ 2 := by
      rw [← (Set.toFinite s).cast_ncard_eq] at hs_lt
      have : s.ncard < 3 := by exact_mod_cast hs_lt
      omega
    let X : Set D.DualVert :=
      {w | ∃ hw : w ∈ sᶜ, (D.dualGraph.induce sᶜ).Reachable ⟨u₀, hu₀⟩ ⟨w, hw⟩}
    let Y : Set D.DualVert := sᶜ \ X
    have hu₀X : u₀ ∈ X := ⟨hu₀, .rfl⟩
    have hv₀Y : v₀ ∈ Y := ⟨hv₀, fun ⟨_, hr⟩ ↦ hnot_reach hr⟩
    have hX_sub : X ⊆ sᶜ := fun _ ⟨hw, _⟩ ↦ hw
    have hXY_disj : Disjoint X Y := Set.disjoint_sdiff_right
    have hno_XY : ∀ ⦃x y : D.DualVert⦄, x ∈ X → y ∈ Y → ¬ D.dualGraph.Adj x y := by
      rintro x y ⟨hx, hrx⟩ ⟨hy, hny⟩ hxy
      exact hny ⟨hy, hrx.trans
        (Adj.reachable (G := D.dualGraph.induce sᶜ) (u := ⟨x, hx⟩) (v := ⟨y, hy⟩) hxy)⟩
    have hcut_sub_s : ∀ {Z : Set D.DualVert}, Z ⊆ sᶜ →
        (∀ ⦃z w : D.DualVert⦄, z ∈ Z → w ∈ sᶜ \ Z → ¬ D.dualGraph.Adj z w) →
        D.dualCut Z ⊆ {e | ∃ z ∈ Z, ∃ a ∈ s, e = s(z, a) ∧ D.dualGraph.Adj z a} := by
      intro Z _ hno e he
      obtain ⟨z, w, rfl, hzw, hz, hw⟩ := (D.mem_dualCut Z e).mp he
      refine ⟨z, hz, w, ?_, rfl, hzw⟩
      by_contra hws
      exact hno hz ⟨hws, hw⟩ hzw
    have hYX_no : ∀ ⦃y z : D.DualVert⦄, y ∈ Y → z ∈ sᶜ \ Y → ¬ D.dualGraph.Adj y z := by
      rintro y z hy ⟨hzs, hny⟩ hyz
      have hzX : z ∈ X := by
        by_contra hzX
        exact hny ⟨hzs, hzX⟩
      exact hno_XY hzX hy hyz.symm
    let Es : Set (Sym2 D.DualVert) :=
      ⋃ a ∈ s, (fun w ↦ s(a, w)) '' D.dualGraph.neighborSet a
    have hEs_card : Es.ncard ≤ 6 := by
      classical
      have _ : Fintype D.DualVert := Fintype.ofFinite _
      let Ef : Finset (Sym2 D.DualVert) := s.toFinset.biUnion fun a ↦
        (D.dualGraph.neighborFinset a).image fun w ↦ s(a, w)
      have hsub : Es ⊆ (Ef : Set (Sym2 D.DualVert)) := fun _ ht ↦ by
        obtain ⟨a, has, w, haw, rfl⟩ := Set.mem_iUnion₂.mp ht
        exact Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨a, Set.mem_toFinset.mpr has,
          Finset.mem_image.mpr ⟨w, (D.dualGraph.mem_neighborFinset a w).mpr haw, rfl⟩⟩)
      have hle1 : Es.ncard ≤ Ef.card := by
        rw [← Set.ncard_coe_finset]
        exact Set.ncard_le_ncard hsub
      have hle2 : Ef.card ≤ ∑ _a ∈ s.toFinset, 3 := Finset.card_biUnion_le.trans <|
        Finset.sum_le_sum fun a _ ↦ Finset.card_image_le.trans <| by
          rw [← Set.ncard_coe_finset, coe_neighborFinset, hreg a]
      rw [Finset.sum_const, smul_eq_mul, ← Set.ncard_eq_toFinset_card' s] at hle2
      omega
    have hdisj_cuts : Disjoint (D.dualCut X) (D.dualCut Y) := by
      refine Set.disjoint_left.mpr fun e heX heY ↦ ?_
      obtain ⟨x, hxX, a, _, rfl, _⟩ := hcut_sub_s hX_sub hno_XY heX
      obtain ⟨y, hyY, b, hbs, hsym, _⟩ := hcut_sub_s Set.sdiff_subset hYX_no heY
      rcases Sym2.eq_iff.mp hsym with ⟨rfl, _⟩ | ⟨rfl, rfl⟩
      · exact Set.disjoint_left.mp hXY_disj hxX hyY
      · exact hX_sub hxX hbs
    have hunion_sub : D.dualCut X ∪ D.dualCut Y ⊆ Es := by
      have hone : ∀ {Z : Set D.DualVert},
          {e | ∃ z ∈ Z, ∃ a ∈ s, e = s(z, a) ∧ D.dualGraph.Adj z a} ⊆ Es := by
        rintro Z e ⟨z, _, a, has, rfl, hza⟩
        exact Set.mem_biUnion has ⟨z, hza.symm, Sym2.eq_swap⟩
      exact Set.union_subset ((hcut_sub_s hX_sub hno_XY).trans hone)
        ((hcut_sub_s Set.sdiff_subset hYX_no).trans hone)
    have hsum_cuts : (D.dualCut X).ncard + (D.dualCut Y).ncard ≤ 6 := by
      rw [← Set.ncard_union_eq hdisj_cuts]
      exact (Set.ncard_le_ncard hunion_sub).trans hEs_card
    have hsub_Zs : ∀ {Z : Set D.DualVert} {z : D.DualVert}, z ∈ Z →
        (∀ ⦃a b : D.DualVert⦄, a ∈ Z → b ∈ sᶜ \ Z → ¬ D.dualGraph.Adj a b) →
        insert z (D.dualGraph.neighborSet z) ⊆ Z ∪ s := by
      intro Z z hz hno w hw
      rcases Set.mem_insert_iff.mp hw with rfl | hzw
      · exact Or.inl hz
      · by_cases hws : w ∈ s
        · exact Or.inr hws
        · refine Or.inl ?_
          by_contra hwZ
          exact hno hz ⟨hws, hwZ⟩ hzw
    have hX_ge2 : 2 ≤ X.ncard := by
      have hle := Set.ncard_le_ncard (hsub_Zs hu₀X hno_XY)
      have hun := Set.ncard_union_le X s
      rw [h4_insert u₀] at hle
      omega
    have hY_ge2 : 2 ≤ Y.ncard := by
      have hle := Set.ncard_le_ncard (hsub_Zs hv₀Y hYX_no)
      have hun := Set.ncard_union_le Y s
      rw [h4_insert v₀] at hle
      omega
    have hXc_ge2 : 2 ≤ Xᶜ.ncard := hY_ge2.trans (Set.ncard_le_ncard fun _ hy ↦ hy.2)
    have hYc_ge2 : 2 ≤ Yᶜ.ncard := hX_ge2.trans (Set.ncard_le_ncard fun _ hx hy ↦ hy.2 hx)
    rcases (by omega : (D.dualCut X).ncard ≤ 3 ∨ (D.dualCut Y).ncard ≤ 3) with hcX | hcY
    · exact hsmall X hcX hX_ge2 hXc_ge2
    · exact hsmall Y hcY hY_ge2 hYc_ge2

open PaperLib.PlanarHamiltonian in
/-- Let `S` be a set of at least two faces in which every face has at most one neighbour outside
`S`. Then every component of the dual graph minus `S` with at most three attachments on `S` is a
single face. -/
theorem compOf_subsingleton_of_attachOf [Finite V] (D : ConvexDrawing G)
    (hD : D.IsTriangulated) (h3 : G.IsVertexConnected 3)
    (hnosep : ∀ a b c : V, ¬ IsSeparatingTriangle G a b c)
    {S : Set D.DualVert} (hS : ∀ s ∈ S, {g | D.dualGraph.Adj s g ∧ g ∉ S}.Subsingleton)
    (hS2 : ∃ a b, a ∈ S ∧ b ∈ S ∧ a ≠ b) {w : D.DualVert} (hw : w ∉ S)
    (hatt : (PaperLib.PlanarHamiltonian.attachOf D.dualGraph S w).ncard ≤ 3) :
    (PaperLib.PlanarHamiltonian.compOf D.dualGraph S w).Subsingleton := by
  obtain ⟨a, b, ha, hb, hab⟩ := hS2
  have hSK : ∀ x ∈ S, x ∉ compOf D.dualGraph S w := fun x hx hxK ↦
    (notMem_of_mem_compOf hxK).2 hx
  have hend : ∀ e ∈ D.dualCut (compOf D.dualGraph S w), ∃ f g, e = s(f, g) ∧
      f ∈ compOf D.dualGraph S w ∧ g ∈ S ∧ D.dualGraph.Adj f g := by
    intro e he
    obtain ⟨f, g, rfl, hfg, hf, hg⟩ := (D.mem_dualCut _ e).mp he
    refine ⟨f, g, rfl, hf, ?_, hfg⟩
    by_contra hgS
    exact hg (mem_compOf_of_adj hf hfg hgS)
  let σ : Sym2 D.DualVert → D.DualVert := fun e ↦ Classical.epsilon fun g ↦ g ∈ S ∧ g ∈ e
  have hσ : ∀ f g, f ∈ compOf D.dualGraph S w → g ∈ S → σ s(f, g) = g := by
    intro f g hf hg
    have hspec := Classical.epsilon_spec (p := fun x ↦ x ∈ S ∧ x ∈ s(f, g))
      ⟨g, hg, Sym2.mem_mk_right f g⟩
    rcases Sym2.mem_iff.mp hspec.2 with h | h
    · exact absurd (h ▸ hspec.1) (notMem_of_mem_compOf hf).2
    · exact h
  have hle : (D.dualCut (compOf D.dualGraph S w)).ncard ≤
      (attachOf D.dualGraph S w).ncard := by
    refine Set.ncard_le_ncard_of_injOn σ (fun e he ↦ ?_) (fun e1 he1 e2 he2 heq ↦ ?_)
    · obtain ⟨f, g, rfl, hf, hg, hfg⟩ := hend e he
      rw [hσ f g hf hg]
      exact mem_attachOf_iff.mpr ⟨hg, f, hf, hfg.symm⟩
    · obtain ⟨f1, g1, rfl, hf1, hg1, hfg1⟩ := hend e1 he1
      obtain ⟨f2, g2, rfl, hf2, hg2, hfg2⟩ := hend e2 he2
      rw [hσ f1 g1 hf1 hg1, hσ f2 g2 hf2 hg2] at heq
      subst heq
      rw [hS g1 hg1 ⟨hfg1.symm, (notMem_of_mem_compOf hf1).2⟩
        ⟨hfg2.symm, (notMem_of_mem_compOf hf2).2⟩]
  obtain ⟨hge, hsing⟩ := D.three_le_ncard_dualCut (W := compOf D.dualGraph S w) hD h3 hnosep
    ⟨w, self_mem_compOf hw⟩ ⟨a, hSK a ha⟩
  rcases hsing (by omega) with h | h
  · exact h
  · exact absurd (h (hSK a ha) (hSK b hb)) hab

end ConvexDrawing

end SimpleGraph

/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.TriangleForest.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.TriangleForest.DualDefs

import PaperLib.Combinatorics.StructuralDecomposition.TriangleForest.ConvexFaces
import PaperLib.Combinatorics.StructuralDecomposition.TriangleForest.Dual
import TauCeti.Combinatorics.SimpleGraph.IncMatrix

/-!
# Colorings From a Cycle of the Dual Graph

A cycle `Z` of the dual graph of a triangulated convex drawing, off which no two faces are
adjacent, defines a 2-coloring of the vertices: an edge gets two colors exactly when its two faces
are consecutive on `Z`. Both color classes induce triangle-forests, and every monochromatic
triangle bounds a face off `Z`. This is the coloring step of the dual argument in Thomassen's
planar triangle-forest theorem (C. Thomassen, *Decomposing a planar graph into degenerate graphs*,
J. Combin. Theory Ser. B 65 (1995), 305--314, Theorem 4.1).

The proof is linear algebra over `ZMod 2`, with no Jordan curves. Every face is a directed
triangle. By Euler's formula (`|E| + 6 = 3|V|` for a maximal planar graph, and `3` darts per face)
and the connectivity of the graph and of its dual, the face boundaries span the cycle space. The
set `X` of edges whose faces are consecutive on `Z` meets every face boundary evenly, hence every
closed walk evenly, so it is a cut; that cut is the coloring. A monochromatic cycle is the boundary
of a set of faces off `Z`, which are pairwise non-adjacent, so it is a single face triangle.
-/

public section

namespace SimpleGraph

open PaperLib.PlanarTriangleForest

namespace ConvexDrawing

variable {V : Type*} {G : SimpleGraph V}

/-! ### Sides of faces -/

/-- `e` is a side of the face `f`. -/
private def IsSide (D : ConvexDrawing G) (f : D.DualVert) (e : Sym2 V) : Prop :=
  ∃ u v, e = s(u, v) ∧ D.faceDart f u v

/-- `s(u, v)` is a side of `f` when one of its two darts has `f` on its left. -/
private theorem isSide_mk {D : ConvexDrawing G} {f : D.DualVert} {u v : V} :
    D.IsSide f s(u, v) ↔ D.faceDart f u v ∨ D.faceDart f v u := by
  constructor
  · rintro ⟨u', v', he, h⟩
    rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl h
    · exact Or.inr h
  · rintro (h | h)
    · exact ⟨u, v, rfl, h⟩
    · exact ⟨v, u, Sym2.eq_swap, h⟩

/-- The sides of a triangle face. -/
private theorem isSide_iff_of_triple {D : ConvexDrawing G} {f : D.DualVert} {a b c : V}
    (hf : ∀ u v, D.faceDart f u v ↔ (u = a ∧ v = b) ∨ (u = b ∧ v = c) ∨ (u = c ∧ v = a))
    (e : Sym2 V) : D.IsSide f e ↔ e = s(a, b) ∨ e = s(b, c) ∨ e = s(c, a) := by
  induction e using Sym2.ind with
  | _ u v =>
    rw [isSide_mk, hf, hf]
    simp only [Sym2.eq_iff]
    tauto

/-- The faces having `s(u, v)` as a side are the faces of the darts `u → v` and `v → u`. -/
private theorem isSide_iff_eq_or_eq (D : ConvexDrawing G) {u v : V} {f₁ f₂ : D.DualVert}
    (h₁ : D.faceDart f₁ u v) (h₂ : D.faceDart f₂ v u) (f : D.DualVert) :
    D.IsSide f s(u, v) ↔ f = f₁ ∨ f = f₂ := by
  rw [isSide_mk]
  constructor
  · rintro (h | h)
    · exact Or.inl (D.eq_of_faceDart h h₁)
    · exact Or.inr (D.eq_of_faceDart h h₂)
  · rintro (rfl | rfl)
    · exact Or.inl h₁
    · exact Or.inr h₂

/-! ### Linear algebra over `ZMod 2` -/

section LinearAlgebra

open Matrix

/-- In `ZMod 2`, `a + b = 0` exactly when `a = b`. -/
private theorem zmod2_add_eq_zero_iff {a b : ZMod 2} : a + b = 0 ↔ a = b := by
  revert a b; decide

/-- A function that agrees on the ends of every edge of a preconnected graph is constant. -/
private theorem eq_of_forall_adj {α β : Type*} {H : SimpleGraph α} (hH : H.Preconnected)
    {y : α → β} (h : ∀ a b, H.Adj a b → y a = y b) (a b : α) : y a = y b := by
  obtain ⟨p⟩ := hH a b
  induction p with
  | nil => rfl
  | cons hadj _ ih => exact (h _ _ hadj).trans ih

/-- A matrix whose kernel consists of constant vectors has a kernel of dimension at most one. -/
private theorem finrank_ker_le_one {ι κ : Type*} [Fintype κ]
    (A : Matrix ι κ (ZMod 2)) (h : ∀ y : κ → ZMod 2, A *ᵥ y = 0 → ∀ k k', y k = y k') :
    Module.finrank (ZMod 2) (LinearMap.ker A.mulVecLin) ≤ 1 := by
  have hle : LinearMap.ker A.mulVecLin ≤ Submodule.span (ZMod 2) {fun _ ↦ (1 : ZMod 2)} := by
    intro y hy
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hy
    rcases isEmpty_or_nonempty κ with hκ | ⟨⟨k₀⟩⟩
    · rw [show y = 0 from funext fun k ↦ (IsEmpty.false k).elim]
      exact Submodule.zero_mem _
    · rw [show y = y k₀ • fun _ ↦ (1 : ZMod 2) by ext k; simp [h y hy k k₀]]
      exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
  refine (Submodule.finrank_mono hle).trans ((finrank_span_le_card _).trans ?_)
  simp

open Classical in
/-- The side matrix of a convex drawing: entry `(e, f)` is `1` when `e` is a side of `f`. -/
private noncomputable def sideMat (D : ConvexDrawing G) : Matrix G.edgeSet D.DualVert (ZMod 2) :=
  Matrix.of fun e f ↦ if D.IsSide f e.val then 1 else 0

open Classical in
/-- A row of the side matrix: the two faces of an edge. -/
private theorem sideMat_mulVec_apply (D : ConvexDrawing G) (hD : D.IsTriangulated)
    {u v : V} (huv : G.Adj u v) {f₁ f₂ : D.DualVert} (h₁ : D.faceDart f₁ u v)
    (h₂ : D.faceDart f₂ v u) (y : D.DualVert → ZMod 2) :
    (sideMat D *ᵥ y) ⟨s(u, v), G.mem_edgeSet.mpr huv⟩ = y f₁ + y f₂ := by
  have hne : f₁ ≠ f₂ := fun h ↦ hD.faceDart_asymm h₁ (h ▸ h₂)
  simp only [Matrix.mulVec, dotProduct, sideMat, of_apply, ite_mul, one_mul, zero_mul]
  rw [← Finset.sum_filter]
  have hfilt : Finset.univ.filter (fun f ↦ D.IsSide f s(u, v)) = {f₁, f₂} := by
    ext f
    simp [isSide_iff_eq_or_eq D h₁ h₂]
  rw [hfilt, Finset.sum_pair hne]

open Classical in
/-- A column of the side matrix: the three sides of a face. -/
private theorem sum_sideMat_mul [Fintype V] (D : ConvexDrawing G) {f : D.DualVert} {a b c : V}
    (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c)
    (hf : ∀ u v, D.faceDart f u v ↔ (u = a ∧ v = b) ∨ (u = b ∧ v = c) ∨ (u = c ∧ v = a))
    (g : Sym2 V → ZMod 2) :
    ∑ e : G.edgeSet, sideMat D e f * g e.val = g s(a, b) + g s(b, c) + g s(c, a) := by
  have h₁ : G.Adj a b := D.adj_of_faceDart ((hf a b).mpr (Or.inl ⟨rfl, rfl⟩))
  have h₂ : G.Adj b c := D.adj_of_faceDart ((hf b c).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
  have h₃ : G.Adj c a := D.adj_of_faceDart ((hf c a).mpr (Or.inr (Or.inr ⟨rfl, rfl⟩)))
  simp only [sideMat, of_apply, ite_mul, one_mul, zero_mul]
  rw [← Finset.sum_filter]
  have hfilt : Finset.univ.filter (fun e : G.edgeSet ↦ D.IsSide f e.val) =
      {⟨s(a, b), G.mem_edgeSet.mpr h₁⟩, ⟨s(b, c), G.mem_edgeSet.mpr h₂⟩,
        ⟨s(c, a), G.mem_edgeSet.mpr h₃⟩} := by
    ext e
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, isSide_iff_of_triple hf, Subtype.ext_iff]
  have hn₁ : (⟨s(a, b), G.mem_edgeSet.mpr h₁⟩ : G.edgeSet) ∉
      ({⟨s(b, c), G.mem_edgeSet.mpr h₂⟩, ⟨s(c, a), G.mem_edgeSet.mpr h₃⟩} : Finset _) := by
    simp [hab, hbc, hac, hab.symm]
  have hn₂ : (⟨s(b, c), G.mem_edgeSet.mpr h₂⟩ : G.edgeSet) ≠ ⟨s(c, a), G.mem_edgeSet.mpr h₃⟩ := by
    simp [hbc, hab.symm]
  rw [hfilt, Finset.sum_insert hn₁, Finset.sum_pair hn₂, add_assoc]

open Classical in
/-- A row of the transposed incidence matrix: the two ends of an edge. -/
private theorem unsignedIncMatrix_transpose_mulVec_apply [Fintype V] {u v : V}
    (huv : G.Adj u v) (K : V → ZMod 2) :
    ((G.unsignedIncMatrix (ZMod 2))ᵀ *ᵥ K) ⟨s(u, v), G.mem_edgeSet.mpr huv⟩ = K u + K v := by
  simp only [Matrix.mulVec, dotProduct, transpose_apply, unsignedIncMatrix_apply, ite_mul,
    one_mul, zero_mul]
  rw [← Finset.sum_filter]
  have hfilt : Finset.univ.filter (fun w ↦ w ∈ s(u, v)) = {u, v} := by
    ext w; simp
  rw [hfilt, Finset.sum_pair huv.ne]

open Classical in
/-- Face boundaries are even: every vertex meets `0` or `2` sides of a face. -/
private theorem unsignedIncMatrix_mul_sideMat [Fintype V] (D : ConvexDrawing G)
    (hD : D.IsTriangulated) : G.unsignedIncMatrix (ZMod 2) * sideMat D = 0 := by
  ext v f
  obtain ⟨a, b, c, hab, hbc, hac, hf⟩ := hD.exists_faceDart_triangle f
  rw [Matrix.mul_apply, Matrix.zero_apply]
  simp_rw [mul_comm (G.unsignedIncMatrix (ZMod 2) v _)]
  have key := sum_sideMat_mul D hab hbc hac hf (fun e ↦ if v ∈ e then 1 else 0)
  simp only [unsignedIncMatrix_apply] at key ⊢
  rw [key]
  simp only [Sym2.mem_iff]
  by_cases hva : v = a <;> by_cases hvb : v = b <;> by_cases hvc : v = c <;> simp_all +decide

open Classical in
/-- Euler's formula for a triangulated convex drawing of a maximal planar graph:
`#faces + |V| = |E| + 2`, the outer face included. -/
private theorem card_dualVert_add_card [Fintype V] (D : ConvexDrawing G) (hD : D.IsTriangulated)
    (hG : G.IsMaximalPlanarGraph) :
    Fintype.card D.DualVert + Fintype.card V = Fintype.card G.edgeSet + 2 := by
  have hE : Fintype.card G.edgeSet + 6 = 3 * Fintype.card V := by
    have h := (isMaximalPlanarGraph_iff.mp hG).2.2
    rwa [Set.ncard_eq_toFinset_card', Set.toFinset_card, Nat.card_eq_fintype_card] at h
  have hcount : ∑ f : D.DualVert, (Finset.univ.filter fun p : V × V ↦ D.faceDart f p.1 p.2).card
      = ∑ p : V × V, (Finset.univ.filter fun f : D.DualVert ↦ D.faceDart f p.1 p.2).card := by
    simp only [Finset.card_filter]
    exact Finset.sum_comm
  have hl : ∀ f : D.DualVert,
      (Finset.univ.filter fun p : V × V ↦ D.faceDart f p.1 p.2).card = 3 := by
    intro f
    obtain ⟨a, b, c, hab, hbc, hac, hf⟩ := hD.exists_faceDart_triangle f
    have hfilt : (Finset.univ.filter fun p : V × V ↦ D.faceDart f p.1 p.2) =
        {(a, b), (b, c), (c, a)} := by
      ext ⟨u, v⟩
      simp [hf]
    rw [hfilt, Finset.card_insert_of_notMem, Finset.card_pair]
    · simp [hbc]
    · simp [hab, hac]
  have hr : ∀ p : V × V, (Finset.univ.filter fun f : D.DualVert ↦ D.faceDart f p.1 p.2).card =
      if G.Adj p.1 p.2 then 1 else 0 := by
    rintro ⟨u, v⟩
    split_ifs with huv
    · obtain ⟨f₀, hf₀, huniq⟩ := D.existsUnique_faceDart huv
      rw [Finset.card_eq_one]
      exact ⟨f₀, Finset.ext fun f ↦ by simpa using ⟨fun h ↦ huniq f h, fun h ↦ h ▸ hf₀⟩⟩
    · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      exact fun f _ h ↦ huv (D.adj_of_faceDart h)
  have hdeg : ∑ p : V × V, (if G.Adj p.1 p.2 then 1 else 0) = 2 * Fintype.card G.edgeSet := by
    rw [← SimpleGraph.edgeFinset_card, ← SimpleGraph.sum_degrees_eq_twice_card_edges,
      Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_eq_filter,
      Finset.card_filter]
  simp only [hl, hr, Finset.sum_const, Finset.card_univ, smul_eq_mul] at hcount
  rw [hdeg] at hcount
  omega

open Classical in
/-- **The face boundaries span the cycle space** (over `ZMod 2`): an edge vector meeting every
vertex evenly is a sum of face boundaries. -/
private theorem exists_sideMat_mulVec_eq [Fintype V] (D : ConvexDrawing G)
    (hD : D.IsTriangulated) (hG : G.IsMaximalPlanarGraph) (hconn : G.Connected)
    (hdual : D.dualGraph.Connected) {x : G.edgeSet → ZMod 2}
    (hx : G.unsignedIncMatrix (ZMod 2) *ᵥ x = 0) : ∃ y, sideMat D *ᵥ y = x := by
  have hle : LinearMap.range (sideMat D).mulVecLin ≤
      LinearMap.ker (G.unsignedIncMatrix (ZMod 2)).mulVecLin := by
    rintro _ ⟨y, rfl⟩
    rw [LinearMap.mem_ker, mulVecLin_apply, mulVecLin_apply, mulVec_mulVec,
      unsignedIncMatrix_mul_sideMat D hD, zero_mulVec]
  have hkA : Module.finrank (ZMod 2) (LinearMap.ker (sideMat D).mulVecLin) ≤ 1 := by
    refine finrank_ker_le_one _ fun y hy ↦ eq_of_forall_adj hdual.preconnected fun f g hfg ↦ ?_
    obtain ⟨-, u, v, h₁, h₂⟩ := (dualGraph_adj D f g).mp hfg
    have huv := D.adj_of_faceDart h₁
    have := congrFun hy ⟨s(u, v), G.mem_edgeSet.mpr huv⟩
    rw [sideMat_mulVec_apply D hD huv h₁ h₂, Pi.zero_apply] at this
    exact zmod2_add_eq_zero_iff.mp this
  have hkB : Module.finrank (ZMod 2)
      (LinearMap.ker (G.unsignedIncMatrix (ZMod 2))ᵀ.mulVecLin) ≤ 1 := by
    refine finrank_ker_le_one _ fun K hK ↦ eq_of_forall_adj hconn.preconnected fun u v huv ↦ ?_
    have := congrFun hK ⟨s(u, v), G.mem_edgeSet.mpr huv⟩
    rw [unsignedIncMatrix_transpose_mulVec_apply huv, Pi.zero_apply] at this
    exact zmod2_add_eq_zero_iff.mp this
  have hrA := LinearMap.finrank_range_add_finrank_ker (sideMat D).mulVecLin
  have hrB := LinearMap.finrank_range_add_finrank_ker (G.unsignedIncMatrix (ZMod 2)).mulVecLin
  have hrBt := LinearMap.finrank_range_add_finrank_ker (G.unsignedIncMatrix (ZMod 2))ᵀ.mulVecLin
  rw [Module.finrank_fintype_fun_eq_card, finrank_range_mulVecLin] at hrA hrB hrBt
  have htr := rank_transpose (G.unsignedIncMatrix (ZMod 2))
  have heuler := card_dualVert_add_card D hD hG
  have heq := Submodule.eq_of_le_of_finrank_le hle (by rw [finrank_range_mulVecLin]; omega)
  have hmem : x ∈ LinearMap.ker (G.unsignedIncMatrix (ZMod 2)).mulVecLin := by
    rwa [LinearMap.mem_ker, mulVecLin_apply]
  rw [← heq] at hmem
  obtain ⟨y, hy⟩ := hmem
  exact ⟨y, by rwa [mulVecLin_apply] at hy⟩

end LinearAlgebra

/-! ### Walks and cycles -/

section Walks

open Matrix

open Classical in
/-- The indicator vector of an edge. -/
private noncomputable def edgeInd (e : Sym2 V) : G.edgeSet → ZMod 2 :=
  fun e' ↦ if e'.val = e then 1 else 0

/-- The edge vector of a walk, counted mod 2. -/
private noncomputable def walkVec {u v : V} (p : G.Walk u v) : G.edgeSet → ZMod 2 :=
  (p.edges.map edgeInd).sum

/-- The empty walk has the zero edge vector. -/
private theorem walkVec_nil {u : V} : walkVec (Walk.nil : G.Walk u u) = 0 := by
  simp [walkVec]

/-- The edge vector of a walk extended by one edge. -/
private theorem walkVec_cons {u v w : V} (h : G.Adj u v) (p : G.Walk v w) :
    walkVec (Walk.cons h p) = edgeInd s(u, v) + walkVec p := by
  simp [walkVec]

open Classical in
/-- An edge has odd degree exactly at its two ends. -/
private theorem unsignedIncMatrix_mulVec_edgeInd [Fintype V] {a b : V} (hab : G.Adj a b)
    (w : V) : (G.unsignedIncMatrix (ZMod 2) *ᵥ edgeInd s(a, b)) w =
      (if w = a then 1 else 0) + (if w = b then 1 else 0) := by
  simp only [Matrix.mulVec, dotProduct, unsignedIncMatrix_apply, edgeInd, mul_ite, mul_one,
    mul_zero]
  rw [Finset.sum_eq_single ⟨s(a, b), G.mem_edgeSet.mpr hab⟩]
  · rcases eq_or_ne w a with rfl | hwa
    · simp [hab.ne]
    · simp [hwa]
  · intro e _ he
    have he' : e.val ≠ s(a, b) := fun h ↦ he (Subtype.ext h)
    simp [he']
  · simp

open Classical in
/-- A walk from `u` to `v` has odd degree exactly at its ends (mod 2). -/
private theorem unsignedIncMatrix_mulVec_walkVec [Fintype V] {u v : V} (p : G.Walk u v)
    (w : V) : (G.unsignedIncMatrix (ZMod 2) *ᵥ walkVec p) w =
      (if w = u then 1 else 0) + (if w = v then 1 else 0) := by
  induction p with
  | nil => rw [walkVec_nil, Matrix.mulVec_zero, Pi.zero_apply, zmod2_add_eq_zero_iff.mpr rfl]
  | cons h p ih =>
    have key : ∀ x y z : ZMod 2, x + y + (y + z) = x + z := by decide
    rw [walkVec_cons, Matrix.mulVec_add, Pi.add_apply, ih, unsignedIncMatrix_mulVec_edgeInd h]
    exact key _ _ _

open Classical in
/-- Pairing an edge weighting with the edge vector of a walk sums the weights along the walk. -/
private theorem dotProduct_walkVec [Fintype V] (xs : Sym2 V → ZMod 2) {u v : V}
    (p : G.Walk u v) : (fun e : G.edgeSet ↦ xs e.val) ⬝ᵥ walkVec p = (p.edges.map xs).sum := by
  induction p with
  | nil => simp [walkVec_nil]
  | @cons a b _ h p ih =>
    rw [walkVec_cons, dotProduct_add, ih]
    have he : (fun e : G.edgeSet ↦ xs e.val) ⬝ᵥ edgeInd s(a, b) = xs s(a, b) := by
      simp only [dotProduct, edgeInd, mul_ite, mul_one, mul_zero]
      rw [Finset.sum_eq_single ⟨s(a, b), G.mem_edgeSet.mpr h⟩]
      · simp
      · intro e _ hne
        have hne' : e.val ≠ s(a, b) := fun h' ↦ hne (Subtype.ext h')
        simp [hne']
      · simp
    rw [he]
    simp

open Classical in
/-- The edge vector of a walk without repeated edges is the indicator of its edges. -/
private theorem walkVec_apply {u v : V} (p : G.Walk u v) (hp : p.edges.Nodup) (e : G.edgeSet) :
    walkVec p e = if e.val ∈ p.edges then 1 else 0 := by
  unfold walkVec
  generalize p.edges = L at hp ⊢
  induction L with
  | nil => simp
  | cons a L ih =>
    rw [List.nodup_cons] at hp
    rw [List.map_cons, List.sum_cons, Pi.add_apply, ih hp.2]
    by_cases hea : e.val = a
    · subst hea
      simp [edgeInd, hp.1]
    · simp [edgeInd, hea]

/-- A function constant on the ends of every edge of a walk is constant on its support. -/
private theorem eq_of_forall_mem_edges {α β : Type*} {H : SimpleGraph α} {y : α → β} {a b : α}
    (p : H.Walk a b) (h : ∀ g g', s(g, g') ∈ p.edges → y g = y g') :
    ∀ g ∈ p.support, y g = y a := by
  induction p with
  | nil =>
    intro g hg
    rw [Walk.support_nil, List.mem_singleton] at hg
    rw [hg]
  | cons hadj p ih =>
    intro g hg
    rw [Walk.support_cons, List.mem_cons] at hg
    rcases hg with rfl | hg
    · rfl
    · exact (ih (fun g g' he ↦ h g g' (by simp [he])) g hg).trans (h _ _ (by simp)).symm

/-- In a cycle, a vertex with two known cycle edges has no other cycle neighbour. -/
private theorem eq_or_eq_of_adj_toSubgraph {α : Type*} {H : SimpleGraph α} {u : α}
    {p : H.Walk u u} (hp : p.IsCycle) {x y₁ y₂ y : α} (hne : y₁ ≠ y₂)
    (h₁ : s(x, y₁) ∈ p.edges) (h₂ : s(x, y₂) ∈ p.edges) (h : p.toSubgraph.Adj x y) :
    y = y₁ ∨ y = y₂ := by
  have hx : x ∈ p.support := p.fst_mem_support_of_mem_edges h₁
  have hcard := hp.ncard_neighborSet_toSubgraph_eq_two hx
  have hsub : ({y₁, y₂} : Set α) ⊆ p.toSubgraph.neighborSet x := by
    intro z hz
    rcases hz with rfl | rfl
    · exact Walk.adj_toSubgraph_iff_mem_edges.mpr h₁
    · exact Walk.adj_toSubgraph_iff_mem_edges.mpr h₂
  have hfin : (p.toSubgraph.neighborSet x).Finite := Set.finite_of_ncard_ne_zero (by omega)
  have heq : ({y₁, y₂} : Set α) = p.toSubgraph.neighborSet x :=
    Set.eq_of_subset_of_ncard_le hsub (by rw [hcard, Set.ncard_pair hne]) hfin
  have hy : y ∈ p.toSubgraph.neighborSet x := h
  rw [← heq] at hy
  simpa using hy

/-- A cycle containing the three edges of a triangle is that triangle. -/
private theorem length_eq_three_of_mem_edges {α : Type*} {H : SimpleGraph α} {u : α}
    {p : H.Walk u u} (hp : p.IsCycle) {a b c : α} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c)
    (h₁ : s(a, b) ∈ p.edges) (h₂ : s(b, c) ∈ p.edges) (h₃ : s(c, a) ∈ p.edges) :
    p.length = 3 := by
  classical
  have h₁' : s(b, a) ∈ p.edges := Sym2.eq_swap ▸ h₁
  have h₂' : s(c, b) ∈ p.edges := Sym2.eq_swap ▸ h₂
  have h₃' : s(a, c) ∈ p.edges := Sym2.eq_swap ▸ h₃
  have hT : ∀ x ∈ ({a, b, c} : Finset α), ∀ y, s(x, y) ∈ p.edges →
      y ∈ ({a, b, c} : Finset α) := by
    intro x hx y hxy
    have hadj : p.toSubgraph.Adj x y := Walk.adj_toSubgraph_iff_mem_edges.mpr hxy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
    rcases hx with rfl | rfl | rfl
    · rcases eq_or_eq_of_adj_toSubgraph hp hbc h₁ h₃' hadj with rfl | rfl <;> simp
    · rcases eq_or_eq_of_adj_toSubgraph hp hac h₁' h₂ hadj with rfl | rfl <;> simp
    · rcases eq_or_eq_of_adj_toSubgraph hp hab h₃ h₂' hadj with rfl | rfl <;> simp
  have hsupp : ∀ (x y : α) (r : H.Walk x y), x ∈ ({a, b, c} : Finset α) →
      (∀ e ∈ r.edges, e ∈ p.edges) → ∀ v ∈ r.support, v ∈ ({a, b, c} : Finset α) := by
    intro x y r
    induction r with
    | nil =>
      intro hx _ v hv
      rw [Walk.support_nil, List.mem_singleton] at hv
      exact hv ▸ hx
    | cons hadj r ih =>
      intro hx hr v hv
      rw [Walk.support_cons, List.mem_cons] at hv
      rcases hv with rfl | hv
      · exact hx
      · exact ih (hT _ hx _ (hr _ (by simp))) (fun e he ↦ hr e (by simp [he])) v hv
  have ha : a ∈ p.support := p.fst_mem_support_of_mem_edges h₁
  have hq : (p.rotate a ha).IsCycle := hp.rotate ha
  have hqe : ∀ e ∈ (p.rotate a ha).edges, e ∈ p.edges :=
    fun e he ↦ (p.rotate_edges a ha).mem_iff.mp he
  have hsub : (p.rotate a ha).support.tail.toFinset ⊆ {a, b, c} := by
    intro v hv
    rw [List.mem_toFinset] at hv
    exact hsupp a a _ (by simp) hqe v (List.mem_of_mem_tail hv)
  have hlen : (p.rotate a ha).support.tail.length ≤ 3 := by
    rw [← List.toFinset_card_of_nodup hq.support_nodup]
    exact (Finset.card_le_card hsub).trans Finset.card_le_three
  have h3 : 3 ≤ p.length := hp.three_le_length
  rw [List.length_tail, Walk.length_support, Walk.length_rotate] at hlen
  omega

end Walks

/-! ### The edges crossed by a dual cycle -/

section Crossing

open Matrix

/-- The edges whose two faces are consecutive on the dual walk `Z`. -/
private def crossSet (D : ConvexDrawing G) {f : D.DualVert} (Z : D.dualGraph.Walk f f) :
    Set (Sym2 V) :=
  {e | ∃ u w g g', e = s(u, w) ∧ s(g, g') ∈ Z.edges ∧ D.faceDart g u w ∧ D.faceDart g' w u}

/-- Membership of `s(u, w)` in `crossSet`, with the edge oriented as `u → w`. -/
private theorem mk_mem_crossSet {D : ConvexDrawing G} {f : D.DualVert}
    {Z : D.dualGraph.Walk f f} {u w : V} :
    s(u, w) ∈ crossSet D Z ↔
      ∃ g g', s(g, g') ∈ Z.edges ∧ D.faceDart g u w ∧ D.faceDart g' w u := by
  constructor
  · rintro ⟨u', w', g, g', he, hZ, h₁, h₂⟩
    rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨g, g', hZ, h₁, h₂⟩
    · exact ⟨g', g, by rwa [Sym2.eq_swap], h₂, h₁⟩
  · rintro ⟨g, g', hZ, h₁, h₂⟩
    exact ⟨u, w, g, g', rfl, hZ, h₁, h₂⟩

/-- An edge is crossed by `Z` exactly when the dual edge between its two faces lies on `Z`. -/
private theorem mk_mem_crossSet_iff {D : ConvexDrawing G} {f : D.DualVert}
    {Z : D.dualGraph.Walk f f} {u w : V} {g₁ g₂ : D.DualVert} (h₁ : D.faceDart g₁ u w)
    (h₂ : D.faceDart g₂ w u) : s(u, w) ∈ crossSet D Z ↔ s(g₁, g₂) ∈ Z.edges := by
  rw [mk_mem_crossSet]
  constructor
  · rintro ⟨g, g', hZ, d, d'⟩
    rwa [D.eq_of_faceDart d h₁, D.eq_of_faceDart d' h₂] at hZ
  · exact fun hZ ↦ ⟨g₁, g₂, hZ, h₁, h₂⟩

/-- Three elements forming a set of size three are pairwise distinct. -/
private theorem ne_of_ncard_eq_three {α : Type*} {p q r : α}
    (h : ({p, q, r} : Set α).ncard = 3) : p ≠ q ∧ q ≠ r ∧ p ≠ r := by
  have hpair : ∀ x y : α, ({x, y} : Set α).ncard ≤ 2 := fun x y ↦
    (Set.ncard_insert_le x {y}).trans (by rw [Set.ncard_singleton])
  refine ⟨fun hpq ↦ ?_, fun hqr ↦ ?_, fun hpr ↦ ?_⟩
  · subst hpq
    have he : ({p, p, r} : Set α) = {p, r} := by
      ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    have := hpair p r
    rw [he] at h
    omega
  · subst hqr
    have he : ({p, q, q} : Set α) = {p, q} := by
      ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    have := hpair p q
    rw [he] at h
    omega
  · subst hpr
    have he : ({p, q, p} : Set α) = {p, q} := by
      ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    have := hpair p q
    rw [he] at h
    omega

open Classical in
/-- Every face has an even number of sides crossed by the dual cycle `Z`. -/
private theorem crossSet_parity [Finite V] (D : ConvexDrawing G) (hD : D.IsTriangulated)
    (h3 : G.IsVertexConnected 3) {f : D.DualVert}
    (Z : D.dualGraph.Walk f f) (hZ : Z.IsCycle) (g : D.DualVert) {a b c : V}
    (hg : ∀ u v, D.faceDart g u v ↔ (u = a ∧ v = b) ∨ (u = b ∧ v = c) ∨ (u = c ∧ v = a)) :
    (if s(a, b) ∈ crossSet D Z then (1 : ZMod 2) else 0) +
      (if s(b, c) ∈ crossSet D Z then 1 else 0) + (if s(c, a) ∈ crossSet D Z then 1 else 0) =
        0 := by
  have dab : D.faceDart g a b := (hg a b).mpr (Or.inl ⟨rfl, rfl⟩)
  have dbc : D.faceDart g b c := (hg b c).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩))
  have dca : D.faceDart g c a := (hg c a).mpr (Or.inr (Or.inr ⟨rfl, rfl⟩))
  obtain ⟨g₁, d₁, -⟩ := D.existsUnique_faceDart (D.adj_of_faceDart dab).symm
  obtain ⟨g₂, d₂, -⟩ := D.existsUnique_faceDart (D.adj_of_faceDart dbc).symm
  obtain ⟨g₃, d₃, -⟩ := D.existsUnique_faceDart (D.adj_of_faceDart dca).symm
  rw [mk_mem_crossSet_iff dab d₁, mk_mem_crossSet_iff dbc d₂, mk_mem_crossSet_iff dca d₃]
  have hnbr : D.dualGraph.neighborSet g = {g₁, g₂, g₃} := by
    ext h
    rw [mem_neighborSet, dualGraph_adj]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨-, u, v, huv, hvu⟩
      rw [hg] at huv
      rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl (D.eq_of_faceDart hvu d₁)
      · exact Or.inr (Or.inl (D.eq_of_faceDart hvu d₂))
      · exact Or.inr (Or.inr (D.eq_of_faceDart hvu d₃))
    · rintro (rfl | rfl | rfl)
      · exact ⟨fun he ↦ hD.faceDart_asymm dab (he ▸ d₁), a, b, dab, d₁⟩
      · exact ⟨fun he ↦ hD.faceDart_asymm dbc (he ▸ d₂), b, c, dbc, d₂⟩
      · exact ⟨fun he ↦ hD.faceDart_asymm dca (he ▸ d₃), c, a, dca, d₃⟩
  have h3n := D.ncard_neighborSet_dualGraph hD h3 g
  rw [hnbr] at h3n
  obtain ⟨h12, h23, h13⟩ := ne_of_ncard_eq_three h3n
  have hZn : (((({g₁, g₂, g₃} : Finset D.DualVert).filter fun h ↦ s(g, h) ∈ Z.edges) :
      Set D.DualVert)) = Z.toSubgraph.neighborSet g := by
    ext h
    simp only [Finset.coe_filter, Finset.mem_insert, Finset.mem_singleton, Set.mem_ofPred_eq,
      Subgraph.mem_neighborSet, Walk.adj_toSubgraph_iff_mem_edges]
    refine ⟨fun hh ↦ hh.2, fun he ↦ ⟨?_, he⟩⟩
    have hmem : h ∈ D.dualGraph.neighborSet g := Z.adj_of_mem_edges he
    rw [hnbr] at hmem
    simpa using hmem
  have hsum : (if s(g, g₁) ∈ Z.edges then (1 : ZMod 2) else 0) +
      (if s(g, g₂) ∈ Z.edges then 1 else 0) + (if s(g, g₃) ∈ Z.edges then 1 else 0) =
      ((Z.toSubgraph.neighborSet g).ncard : ZMod 2) := by
    rw [← hZn, Set.ncard_coe_finset, ← Finset.sum_boole, Finset.sum_insert (by simp [h12, h13]),
      Finset.sum_pair h23, add_assoc]
  have hN : ((Z.toSubgraph.neighborSet g).ncard : ZMod 2) = 0 := by
    by_cases hgZ : g ∈ Z.support
    · rw [hZ.ncard_neighborSet_toSubgraph_eq_two hgZ]
      exact ZMod.natCast_self 2
    · have hemp : Z.toSubgraph.neighborSet g = ∅ := by
        ext h
        simp only [Set.mem_empty_iff_false, iff_false]
        exact fun hh ↦ hgZ (Walk.mem_support_of_adj_toSubgraph hh)
      rw [hemp, Set.ncard_empty, Nat.cast_zero]
  convert hsum.trans hN

open Classical in
/-- A cycle of `G` none of whose edges is crossed by `Z` bounds a single face: it is a triangle. -/
private theorem length_eq_three_of_forall_notMem_crossSet [Finite V] (D : ConvexDrawing G)
    (hD : D.IsTriangulated) (hG : G.IsMaximalPlanarGraph) (hconn : G.Connected)
    (hdual : D.dualGraph.Connected) {f : D.DualVert} (Z : D.dualGraph.Walk f f)
    (hind : ∀ g g' : D.DualVert, g ∉ Z.support → g' ∉ Z.support → ¬ D.dualGraph.Adj g g')
    {u : V} {Y : G.Walk u u} (hY : Y.IsCycle) (hX : ∀ e ∈ Y.edges, e ∉ crossSet D Z) :
    Y.length = 3 := by
  have : Fintype V := Fintype.ofFinite V
  have zne : ∀ s t : ZMod 2, s ≠ t ↔ s + t = 1 := by decide
  have hYe : G.unsignedIncMatrix (ZMod 2) *ᵥ walkVec Y = 0 := by
    ext w
    rw [unsignedIncMatrix_mulVec_walkVec, Pi.zero_apply, zmod2_add_eq_zero_iff]
  obtain ⟨y, hy⟩ := exists_sideMat_mulVec_eq D hD hG hconn hdual hYe
  have hnd : Y.edges.Nodup := hY.edges_nodup
  have hrow : ∀ {p q : V} (hpq : G.Adj p q) {g₁ g₂ : D.DualVert}, D.faceDart g₁ p q →
      D.faceDart g₂ q p → y g₁ + y g₂ = if s(p, q) ∈ Y.edges then 1 else 0 := by
    intro p q hpq g₁ g₂ d₁ d₂
    rw [← sideMat_mulVec_apply D hD hpq d₁ d₂, hy, walkVec_apply Y hnd]
  have hZc : ∀ g ∈ Z.support, y g = y f := by
    refine eq_of_forall_mem_edges Z fun g g' he ↦ ?_
    obtain ⟨-, p, q, d₁, d₂⟩ := (dualGraph_adj D g g').mp (Z.adj_of_mem_edges he)
    have hcross : s(p, q) ∈ crossSet D Z := mk_mem_crossSet.mpr ⟨g, g', he, d₁, d₂⟩
    have hnot : s(p, q) ∉ Y.edges := fun h ↦ hX _ h hcross
    have h' := hrow (D.adj_of_faceDart d₁) d₁ d₂
    simp only [hnot, ↓reduceIte] at h'
    exact zmod2_add_eq_zero_iff.mp h'
  obtain ⟨g₀, hg₀⟩ : ∃ g, y g ≠ y f := by
    by_contra hall
    push Not at hall
    obtain ⟨e, he⟩ : ∃ e, e ∈ Y.edges := List.exists_mem_of_ne_nil _ (by
      intro hnil
      have h3 := hY.three_le_length
      rw [← Walk.length_edges, hnil, List.length_nil] at h3
      omega)
    induction e using Sym2.ind with
    | _ p q =>
      have hpq := Y.adj_of_mem_edges he
      obtain ⟨g₁, d₁, -⟩ := D.existsUnique_faceDart hpq
      obtain ⟨g₂, d₂, -⟩ := D.existsUnique_faceDart hpq.symm
      have h' := hrow hpq d₁ d₂
      rw [hall g₁, hall g₂, zmod2_add_eq_zero_iff.mpr rfl] at h'
      simp [he] at h'
  have hg₀Z : g₀ ∉ Z.support := fun h ↦ hg₀ (hZc g₀ h)
  have hside : ∀ p q, D.faceDart g₀ p q → s(p, q) ∈ Y.edges := by
    intro p q d₁
    have hpq := D.adj_of_faceDart d₁
    obtain ⟨g₂, d₂, -⟩ := D.existsUnique_faceDart hpq.symm
    have hadj : D.dualGraph.Adj g₀ g₂ :=
      (dualGraph_adj D g₀ g₂).mpr ⟨fun he ↦ hD.faceDart_asymm d₁ (he ▸ d₂), p, q, d₁, d₂⟩
    have hy₂ : y g₂ = y f := by
      by_contra hne
      exact hind g₀ g₂ hg₀Z (fun h ↦ hne (hZc g₂ h)) hadj
    have h' := hrow hpq d₁ d₂
    rw [hy₂, (zne _ _).mp hg₀] at h'
    by_contra hnot
    simp [hnot] at h'
  obtain ⟨a, b, c, hab, hbc, hac, hg⟩ := hD.exists_faceDart_triangle g₀
  exact length_eq_three_of_mem_edges hY hab hbc hac
    (hside a b ((hg a b).mpr (Or.inl ⟨rfl, rfl⟩)))
    (hside b c ((hg b c).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩))))
    (hside c a ((hg c a).mpr (Or.inr (Or.inr ⟨rfl, rfl⟩))))

end Crossing

/-! ### The coloring -/

open Matrix in
/-- **Coloring from a dual cycle.** Let `Z` be a cycle in the dual graph of a triangulated convex
drawing of a `3`-connected maximal planar graph without separating triangles, such that no two
faces off `Z` are adjacent. Then some 2-coloring of the vertices
(i) gives an edge two colors exactly when its two faces are consecutive on `Z`, (ii) is a
triangle-forest coloring, and (iii) makes every monochromatic triangle the vertex set of a face
off `Z`. -/
theorem exists_isTFColoring_of_dualCycle [Finite V] (D : ConvexDrawing G)
    (hD : D.IsTriangulated) (hG : G.IsMaximalPlanarGraph) (h3 : G.IsVertexConnected 3)
    (hnosep : ∀ a b c : V, ¬ IsSeparatingTriangle G a b c)
    {f : D.DualVert} (Z : D.dualGraph.Walk f f) (hZ : Z.IsCycle)
    (hind : ∀ g g' : D.DualVert, g ∉ Z.support → g' ∉ Z.support → ¬ D.dualGraph.Adj g g') :
    ∃ c : V → Bool,
      (∀ u w : V, G.Adj u w →
        (c u ≠ c w ↔ ∃ g g', s(g, g') ∈ Z.edges ∧ D.faceDart g u w ∧ D.faceDart g' w u)) ∧
      IsTFColoring G c ∧
      (∀ a b w : V, G.Adj a b → G.Adj b w → G.Adj a w → c a = c b → c b = c w →
        ∃ g, g ∉ Z.support ∧ D.faceVerts g = {a, b, w}) := by
  classical
  have : Fintype V := Fintype.ofFinite V
  have hconn : G.Connected := h3.connected (by norm_num)
  have hdual : D.dualGraph.Connected :=
    (D.dualGraph_isVertexConnected_three hD h3 hnosep).connected (by norm_num)
  let xs : Sym2 V → ZMod 2 := fun e ↦ if e ∈ crossSet D Z then 1 else 0
  have hface : (fun e : G.edgeSet ↦ xs e.val) ᵥ* sideMat D = 0 := by
    ext g
    obtain ⟨a, b, c, hab, hbc, hac, hg⟩ := hD.exists_faceDart_triangle g
    simp only [Pi.zero_apply, Matrix.vecMul, dotProduct]
    simp_rw [mul_comm (xs _)]
    rw [sum_sideMat_mul D hab hbc hac hg xs]
    exact crossSet_parity D hD h3 Z hZ g hg
  have hclosed : ∀ (v : V) (q : G.Walk v v), (q.edges.map xs).sum = 0 := by
    intro v q
    have hq : G.unsignedIncMatrix (ZMod 2) *ᵥ walkVec q = 0 := by
      ext w
      rw [unsignedIncMatrix_mulVec_walkVec, Pi.zero_apply, zmod2_add_eq_zero_iff]
    obtain ⟨y, hy⟩ := exists_sideMat_mulVec_eq D hD hG hconn hdual hq
    rw [← dotProduct_walkVec, ← hy, dotProduct_mulVec, hface, zero_dotProduct]
  obtain ⟨v₀⟩ := hconn.nonempty
  let K : V → ZMod 2 := fun v ↦ (((hconn.preconnected v₀ v).some).edges.map xs).sum
  have hKadj : ∀ u w, G.Adj u w → K u + K w = xs s(u, w) := by
    intro u w huw
    have h' := hclosed v₀ (((hconn.preconnected v₀ u).some).append
      (Walk.cons huw ((hconn.preconnected v₀ w).some).reverse))
    simp only [Walk.edges_append, Walk.edges_cons, Walk.edges_reverse, List.map_append,
      List.map_cons, List.map_reverse, List.sum_append, List.sum_cons, List.sum_reverse] at h'
    have key : ∀ s t r : ZMod 2, s + (t + r) = 0 → s + r = t := by decide
    exact key _ _ _ h'
  have hcol : ∀ u w, G.Adj u w →
      (decide (K u = 1) ≠ decide (K w = 1) ↔ s(u, w) ∈ crossSet D Z) := by
    intro u w huw
    have key : ∀ s t : ZMod 2, decide (s = 1) ≠ decide (t = 1) ↔ s + t = 1 := by decide
    rw [key, hKadj u w huw]
    by_cases h : s(u, w) ∈ crossSet D Z <;> simp [xs, h]
  refine ⟨fun v ↦ decide (K v = 1), fun u w huw ↦ (hcol u w huw).trans mk_mem_crossSet, ?_, ?_⟩
  · rw [isTFColoring_iff]
    intro bb
    rw [isTriangleForest_iff]
    intro u Y hY
    rw [← Walk.length_map (Embedding.induce _).toHom Y]
    refine length_eq_three_of_forall_notMem_crossSet D hD hG hconn hdual Z hind
      ((Walk.isCycle_map_iff_of_injective (Embedding.induce (G := G) _).injective).mpr hY)
      fun e he hcross ↦ ?_
    rw [Walk.edges_map, List.mem_map] at he
    obtain ⟨e₀, he₀, rfl⟩ := he
    induction e₀ using Sym2.ind with
    | _ x y =>
      have hxy : G.Adj x.val y.val := induce_adj.mp (Y.adj_of_mem_edges he₀)
      have hx := x.property
      have hy := y.property
      simp only [Set.mem_ofPred_eq] at hx hy
      have hne := (hcol x.val y.val hxy).mpr (by simpa using hcross)
      exact hne (hx.trans hy.symm)
  · intro a b w hab hbw haw hcab hcbw
    obtain ⟨g, hg⟩ := D.exists_faceVerts_eq_of_triangle hD h3 hnosep hab hbw haw
    refine ⟨g, fun hgZ ↦ ?_, hg⟩
    have h2 := hZ.ncard_neighborSet_toSubgraph_eq_two hgZ
    obtain ⟨g', hg'⟩ : (Z.toSubgraph.neighborSet g).Nonempty :=
      Set.nonempty_of_ncard_ne_zero (by omega)
    have hedge : s(g, g') ∈ Z.edges := Walk.adj_toSubgraph_iff_mem_edges.mp hg'
    obtain ⟨-, u, v, huv, hvu⟩ := (dualGraph_adj D g g').mp (Z.adj_of_mem_edges hedge)
    have hu : u ∈ D.faceVerts g := (mem_faceVerts D g u).mpr ⟨v, huv⟩
    have hv : v ∈ D.faceVerts g := D.mem_faceVerts_of_faceDart_right huv
    have hne := (hcol u v (D.adj_of_faceDart huv)).mpr
      (mk_mem_crossSet.mpr ⟨g, g', hedge, huv, hvu⟩)
    have hall : ∀ x ∈ ({a, b, w} : Set V), decide (K x = 1) = decide (K b = 1) := by
      intro x hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl
      · exact hcab
      · rfl
      · exact hcbw.symm
    rw [hg] at hu hv
    exact hne ((hall u hu).trans (hall v hv).symm)

end ConvexDrawing

end SimpleGraph

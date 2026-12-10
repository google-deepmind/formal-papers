/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Decomposition.Classes.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Decomposition.Defs
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.Components
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.PathExtraction
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.PathGlue
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.DoubleDiamond.Cube.AttachmentSides
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.DoubleDiamond.Cube.MinorOrMajor
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.LongOddPrism.OddPathCompleteEnds
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.RousselRubio.BalancedOfVertex
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.SkewPartition.FourSets
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.SkewPartition.NotLoose
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Tactic.TypeStar

/-!
# No anticomponent of the major vertices complete to `A ∪ D`

Let `(A, B, C, D)` be a maximal cube in a graph `G` in `F₅`, where `G` admits no balanced skew
partition. Let `F` be the set of minor vertices and `Y` the set of major vertices outside the cube.
This file shows that no anticomponent of `Y` is complete to `A ∪ D`. Such an anticomponent would
give a skew partition that is balanced, which the result on four sets turns into a balanced skew
partition of `G`. The case of `B ∪ C` follows by taking complements.

## Main results

* `false_of_anticomponent_complete_ad`: no such anticomponent

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*}

/-! ## Squares -/

/-- The adjacencies of the four vertices of a square `a₁-b₁-b₂-a₂-a₁`. -/
private theorem square_edges {G : SimpleGraph V} {S T : Set V} {a₁ b₁ b₂ a₂ : V}
    (h : IsSquare G S T a₁ b₁ b₂ a₂) :
    G.Adj a₁ b₁ ∧ G.Adj b₁ b₂ ∧ ¬ G.Adj a₁ b₂ ∧ ¬ G.Adj b₁ a₂ := by
  obtain ⟨hhole, -, -, -, -⟩ := h
  obtain ⟨-, -, hadj⟩ := hhole
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (hadj 0 1 (by simp) (by simp)).mpr (by simp)
  · exact (hadj 1 2 (by simp) (by simp)).mpr (by simp)
  · intro hc
    have h2 := (hadj 0 2 (by simp) (by simp)).mp hc
    simp at h2
  · intro hc
    have h2 := (hadj 1 3 (by simp) (by simp)).mp hc
    simp at h2

/-- Every vertex of `S` belongs to a square in `(S, T)` when `(S, T)` is square-connected. -/
private theorem exists_square_left {G : SimpleGraph V} {S T : Set V}
    (h : SquareConnected G S T) {a : V} (ha : a ∈ S) :
    ∃ b₁ b₂ a₂, IsSquare G S T a b₁ b₂ a₂ := by
  obtain ⟨htriv, hclause, -⟩ := h
  obtain ⟨a', ha', hne⟩ := htriv.1.exists_ne a
  obtain ⟨a₁, b₁, b₂, a₂, hsq, h1, -⟩ :=
    hclause {a} (S \ {a}) (Set.union_sdiff_cancel (Set.singleton_subset_iff.mpr ha))
      (Set.disjoint_left.mpr (fun _ hx1 hx2 => hx2.2 hx1)) ⟨a, rfl⟩ ⟨a', ha', hne⟩
  have he : a₁ = a := h1
  exact ⟨b₁, b₂, a₂, he ▸ hsq⟩

/-- Every vertex of `S` has a neighbour in `T` when `(S,T)` is square-connected. -/
private theorem exists_adj_left' {G : SimpleGraph V} {S T : Set V}
    (h : SquareConnected G S T) {a : V} (ha : a ∈ S) : ∃ b ∈ T, G.Adj a b := by
  obtain ⟨b₁, b₂, a₂, hsq⟩ := exists_square_left h ha
  obtain ⟨-, -, -, hb₁, -⟩ := id hsq
  exact ⟨b₁, hb₁, (square_edges hsq).1⟩

/-- Every vertex of `S` has a non-neighbour in `T` when `(S,T)` is square-connected. -/
private theorem exists_nonadj_left {G : SimpleGraph V} {S T : Set V}
    (h : SquareConnected G S T) {a : V} (ha : a ∈ S) : ∃ b ∈ T, ¬ G.Adj a b := by
  obtain ⟨b₁, b₂, a₂, hsq⟩ := exists_square_left h ha
  obtain ⟨-, -, -, -, hb₂⟩ := id hsq
  obtain ⟨-, -, hn02, -⟩ := square_edges hsq
  exact ⟨b₂, hb₂, hn02⟩

/-- Square-connectedness of `(S,T)` makes `T` connected: for any splitting of `T` into two
nonempty pieces there is a square crossing it, and the middle edge `b₁b₂` of that square is an
edge of `T` across the splitting. -/
private theorem connectedSet_right_of_squareConnected [Finite V] {G : SimpleGraph V}
    {S T : Set V} (h : SquareConnected G S T) (hT : T.Nonempty) : ConnectedSet G T := by
  have := Fintype.ofFinite V
  by_contra hcon
  obtain ⟨P, Q, hP, hQ, hPQ⟩ := exists_two_isComponent G hcon
  obtain ⟨q, hq⟩ := nonempty_of_isComponent G hT hQ
  obtain ⟨a₁, b₁, b₂, a₂, hsq, h1, h2⟩ :=
    h.2.2 P (T \ P) (Set.union_sdiff_cancel hP.1)
      (Set.disjoint_left.mpr (fun _ hx1 hx2 => hx2.2 hx1))
      (nonempty_of_isComponent G hT hP)
      ⟨q, hQ.1 hq, fun hqP =>
        (disjoint_of_isComponent G hQ hP (fun he => hPQ he.symm)).le_bot
          ⟨hq, hqP⟩⟩
  obtain ⟨-, -, -, -, hb₂T⟩ := id hsq
  obtain ⟨Q', hQ', hb₂⟩ := exists_isComponent_mem G T hb₂T
  have hne : P ≠ Q' := fun he => h2.2 (he ▸ hb₂)
  exact anticomplete_of_isComponent G hP hQ' hne h1 hb₂
    (square_edges hsq).2.1

/-! ## Anticonnected unions -/

/-- If `S` is anticomplete to `T` and both are nonempty and disjoint, then `S ∪ T` is
anticonnected: in `Gᶜ` every vertex of `S` is adjacent to every vertex of `T`. -/
private theorem anticonnectedSet_union {G : SimpleGraph V} {S T : Set V}
    (hdisj : Disjoint S T) (hanti : G.IsAntiCompleteBetween S T) (hS : S.Nonempty)
    (hT : T.Nonempty) :
    AnticonnectedSet G (S ∪ T) := by
  obtain ⟨s₀, hs₀⟩ := hS
  obtain ⟨t₀, ht₀⟩ := hT
  have key : ∀ (s : V) (hs : s ∈ S) (t : V) (ht : t ∈ T),
      (Gᶜ.induce (S ∪ T)).Adj ⟨s, Or.inl hs⟩ ⟨t, Or.inr ht⟩ := by
    intro s hs t ht
    have hne : s ≠ t := by
      intro hst
      have hsT : s ∈ T := by rw [hst]; exact ht
      exact Set.disjoint_left.mp hdisj hs hsT
    exact ⟨fun he => hne he, hanti hs ht⟩
  have reach : ∀ x : ↥(S ∪ T), (Gᶜ.induce (S ∪ T)).Reachable x ⟨t₀, Or.inr ht₀⟩ := by
    rintro ⟨x, hx | hx⟩
    · exact (key x hx t₀ ht₀).reachable
    · exact ((key s₀ hs₀ x hx).symm).reachable.trans (key s₀ hs₀ t₀ ht₀).reachable
  intro x y
  exact (reach x).trans (reach y).symm

/-! ## No vertex is both minor and major -/

/-- No vertex is both minor and major for the same cube. -/
private theorem not_minor_major {G : SimpleGraph V} {A B C D : Set V} (hcube : IsCube G A B C D)
    {v : V} (hmin : MinorForCube G A B C D v) (hmaj : MajorForCube G A B C D v) : False := by
  obtain ⟨⟨⟨dAB, dAC, dAD, dBC, dBD, dCD⟩, ⟨a₀, ha₀⟩, ⟨b₀, hb₀⟩, ⟨c₀, hc₀⟩, ⟨d₀, hd₀⟩⟩,
    ⟨-, -, -, -⟩, hsqAB, hsqCD⟩ := hcube
  obtain ⟨-, hminsub, hmincomp⟩ := hmin
  obtain ⟨-, hmajsup, -⟩ := hmaj
  -- the eight non-memberships used by the fourteen incomparable cases
  have naCD : a₀ ∉ C ∪ D := fun h => h.elim (Set.disjoint_left.mp dAC ha₀)
    (Set.disjoint_left.mp dAD ha₀)
  have naBD : a₀ ∉ B ∪ D := fun h => h.elim (Set.disjoint_left.mp dAB ha₀)
    (Set.disjoint_left.mp dAD ha₀)
  have nbCD : b₀ ∉ C ∪ D := fun h => h.elim (Set.disjoint_left.mp dBC hb₀)
    (Set.disjoint_left.mp dBD hb₀)
  have nbAC : b₀ ∉ A ∪ C := fun h => h.elim (fun hh => Set.disjoint_left.mp dAB hh hb₀)
    (Set.disjoint_left.mp dBC hb₀)
  have ncAB : c₀ ∉ A ∪ B := fun h => h.elim (fun hh => Set.disjoint_left.mp dAC hh hc₀)
    (fun hh => Set.disjoint_left.mp dBC hh hc₀)
  have ncBD : c₀ ∉ B ∪ D := fun h => h.elim (fun hh => Set.disjoint_left.mp dBC hh hc₀)
    (fun hh => Set.disjoint_left.mp dCD hc₀ hh)
  have ndAB : d₀ ∉ A ∪ B := fun h => h.elim (fun hh => Set.disjoint_left.mp dAD hh hd₀)
    (fun hh => Set.disjoint_left.mp dBD hh hd₀)
  have ndAC : d₀ ∉ A ∪ C := fun h => h.elim (fun hh => Set.disjoint_left.mp dAD hh hd₀)
    (fun hh => Set.disjoint_left.mp dCD hh hd₀)
  -- the two "complete" cases
  have hnotAB : ¬ G.IsCompleteBetween A B := by
    obtain ⟨b, hb, hnadj⟩ := exists_nonadj_left hsqAB ha₀
    exact fun hc => hnadj (hc ha₀ hb)
  have hnotCD : ¬ G.IsCompleteBetween C D := by
    obtain ⟨d, hd, hadj⟩ := exists_adj_left' hsqCD hc₀
    exact fun hc => hadj.2 (hc hc₀ hd)
  rcases hmajsup with hsup | hsup | hsup | hsup
  · -- `A ∪ B ⊆ N`
    rcases hminsub with hsub | hsub | hsub | hsub
    · exact hnotAB fun x hx y hy =>
        hmincomp ⟨hsup (Or.inl hx), Or.inl hx⟩ ⟨hsup (Or.inr hy), Or.inl hy⟩
    · exact nbCD (hsub (hsup (Or.inr hb₀)))
    · exact nbAC (hsub (hsup (Or.inr hb₀)))
    · exact naBD (hsub (hsup (Or.inl ha₀)))
  · -- `C ∪ D ⊆ N`
    rcases hminsub with hsub | hsub | hsub | hsub
    · exact ncAB (hsub (hsup (Or.inl hc₀)))
    · exact hnotCD fun x hx y hy =>
        hmincomp ⟨hsup (Or.inl hx), Or.inr hx⟩ ⟨hsup (Or.inr hy), Or.inr hy⟩
    · exact ndAC (hsub (hsup (Or.inr hd₀)))
    · exact ncBD (hsub (hsup (Or.inl hc₀)))
  · -- `A ∪ D ⊆ N`
    rcases hminsub with hsub | hsub | hsub | hsub
    · exact ndAB (hsub (hsup (Or.inr hd₀)))
    · exact naCD (hsub (hsup (Or.inl ha₀)))
    · exact ndAC (hsub (hsup (Or.inr hd₀)))
    · exact naBD (hsub (hsup (Or.inl ha₀)))
  · -- `B ∪ C ⊆ N`
    rcases hminsub with hsub | hsub | hsub | hsub
    · exact ncAB (hsub (hsup (Or.inr hc₀)))
    · exact nbCD (hsub (hsup (Or.inl hb₀)))
    · exact nbAC (hsub (hsup (Or.inl hb₀)))
    · exact ncBD (hsub (hsup (Or.inr hc₀)))

/-! ## Which vertex of a path an end is adjacent to -/

/-- On an induced path, the first vertex is adjacent to exactly one interior vertex, namely
the second vertex of the path. -/
private theorem adj_head_interior {H : SimpleGraph V} {r : List V} {a b x : V}
    (hr : IsPathFrom H r a b) (h3 : 3 ≤ r.length) (hx : x ∈ interior r) :
    (H.Adj a x ↔ x = r[1]'(by omega)) := by
  have hnd : r.Nodup := path_nodup hr.1
  have hpos : 0 < r.length := by omega
  have h0 : r[0]'hpos = a := getElem_zero_of_head? hr.2.1 hpos
  obtain ⟨hxr, hxa, -⟩ := (mem_interior_iff_of_pathFrom hr).mp hx
  obtain ⟨i, hi, hri⟩ := List.getElem_of_mem hxr
  constructor
  · intro hadj
    have hadj' : H.Adj (r[0]'hpos) (r[i]'hi) := by rw [h0, hri]; exact hadj
    have hd := (path_adj_iff hr.1 hpos hi).mp hadj'
    have hi1 : i = 1 := by omega
    rw [← hri]
    exact hnd.getElem_inj_iff.mpr hi1
  · intro hxe
    rw [hxe, ← h0]
    exact (path_adj_iff hr.1 hpos (by omega)).mpr (Or.inl rfl)

/-- On an induced path, the last vertex is adjacent to exactly one interior vertex, namely the
second-from-last vertex of the path. -/
private theorem adj_last_interior {H : SimpleGraph V} {r : List V} {a b x : V}
    (hr : IsPathFrom H r a b) (h3 : 3 ≤ r.length) (hx : x ∈ interior r) :
    (H.Adj b x ↔ x = r[r.length - 2]'(by omega)) := by
  have hnd : r.Nodup := path_nodup hr.1
  have hpos : 0 < r.length := by omega
  have hlt : r.length - 1 < r.length := by omega
  have h0 : r[r.length - 1]'hlt = b := getElem_last_of_getLast? hr.2.2 hpos
  obtain ⟨hxr, -, hxb⟩ := (mem_interior_iff_of_pathFrom hr).mp hx
  obtain ⟨i, hi, hri⟩ := List.getElem_of_mem hxr
  constructor
  · intro hadj
    have hadj' : H.Adj (r[r.length - 1]'hlt) (r[i]'hi) := by rw [h0, hri]; exact hadj
    have hd := (path_adj_iff hr.1 hlt hi).mp hadj'
    have hi1 : i = r.length - 2 := by omega
    rw [← hri]
    exact hnd.getElem_inj_iff.mpr hi1
  · intro hxe
    rw [hxe, ← h0]
    exact (path_adj_iff hr.1 hlt (by omega)).mpr (Or.inr (by omega))

/-! ## No anticomponent of major vertices is complete to `A ∪ D` -/

/-- A component of minor vertices that attaches to `C` has no neighbour in `B`, and if it also
attaches to `D` then it has no neighbour in `A`. -/
private theorem component_no_adj_B_and_A [Finite V] {G : SimpleGraph V} (hG : InF5 G)
    {A B C D Fs : Set V} (hcube : MaximalCube G A B C D)
    (hFs : Fs = {v : V | MinorForCube G A B C D v}) :
    (∀ P, IsComponent G Fs P → (∃ c ∈ C, ∃ f ∈ P, G.Adj c f) →
      ∀ b ∈ B, ∀ f ∈ P, ¬ G.Adj b f) ∧
    (∀ P, IsComponent G Fs P → (∃ c ∈ C, ∃ f ∈ P, G.Adj c f) →
      (∃ d ∈ D, ∃ f ∈ P, G.Adj d f) → ∀ a ∈ A, ∀ f ∈ P, ¬ G.Adj a f) := by
  have := Fintype.ofFinite V
  classical
  obtain ⟨⟨⟨dAB, dAC, dAD, dBC, dBD, dCD⟩, -⟩, -, -⟩ := hcube.1
  have hFsmin : ∀ v ∈ Fs, MinorForCube G A B C D v := by intro v hv; rw [hFs] at hv; exact hv
  have hatt : ∀ P, IsComponent G Fs P →
      (attachments G P (A ∪ B ∪ C ∪ D) ⊆ A ∪ B ∨
        attachments G P (A ∪ B ∪ C ∪ D) ⊆ C ∪ D ∨
        attachments G P (A ∪ B ∪ C ∪ D) ⊆ A ∪ C ∨
        attachments G P (A ∪ B ∪ C ∪ D) ⊆ B ∪ D) := fun P hP =>
    (attachments_two_sides_and_complete_of_minor G hG A B C D hcube P
      (fun x hx => (hFsmin x (hP.1 hx)).1) hP.2.1 (fun x hx => hFsmin x (hP.1 hx))
      (attachments G P (A ∪ B ∪ C ∪ D)) rfl).1
  refine ⟨?_, ?_⟩
  · rintro P hP ⟨c, hc, f, hf, hcf⟩ b hb g hg hbg
    have hcatt : c ∈ attachments G P (A ∪ B ∪ C ∪ D) := ⟨Or.inl (Or.inr hc), f, hf, hcf⟩
    have hbatt : b ∈ attachments G P (A ∪ B ∪ C ∪ D) := ⟨Or.inl (Or.inl (Or.inr hb)), g, hg, hbg⟩
    rcases hatt P hP with h | h | h | h
    · exact (h hcatt).elim (fun hh => Set.disjoint_left.mp dAC hh hc)
        (fun hh => Set.disjoint_left.mp dBC hh hc)
    · exact (h hbatt).elim (fun hh => Set.disjoint_left.mp dBC hb hh)
        (fun hh => Set.disjoint_left.mp dBD hb hh)
    · exact (h hbatt).elim (fun hh => Set.disjoint_left.mp dAB hh hb)
        (fun hh => Set.disjoint_left.mp dBC hb hh)
    · exact (h hcatt).elim (fun hh => Set.disjoint_left.mp dBC hh hc)
        (fun hh => Set.disjoint_left.mp dCD hc hh)
  · rintro P hP ⟨c, hc, f, hf, hcf⟩ ⟨d, hd, e, he, hde⟩ a ha g hg hag
    have hcatt : c ∈ attachments G P (A ∪ B ∪ C ∪ D) := ⟨Or.inl (Or.inr hc), f, hf, hcf⟩
    have hdatt : d ∈ attachments G P (A ∪ B ∪ C ∪ D) := ⟨Or.inr hd, e, he, hde⟩
    have haatt : a ∈ attachments G P (A ∪ B ∪ C ∪ D) := ⟨Or.inl (Or.inl (Or.inl ha)), g, hg, hag⟩
    rcases hatt P hP with h | h | h | h
    · exact (h hcatt).elim (fun hh => Set.disjoint_left.mp dAC hh hc)
        (fun hh => Set.disjoint_left.mp dBC hh hc)
    · exact (h haatt).elim (fun hh => Set.disjoint_left.mp dAC ha hh)
        (fun hh => Set.disjoint_left.mp dAD ha hh)
    · exact (h hdatt).elim (fun hh => Set.disjoint_left.mp dAD hh hd)
        (fun hh => Set.disjoint_left.mp dCD hh hd)
    · exact (h hcatt).elim (fun hh => Set.disjoint_left.mp dBC hh hc)
        (fun hh => Set.disjoint_left.mp dCD hc hh)

/-- No odd antipath with interior in `Y₁` joins adjacent vertices `u, v ∈ L` when `u` is complete
to `D`. -/
private theorem no_odd_antipath_of_complete_D [Finite V] {G : SimpleGraph V} (hBerge : IsBerge G)
    {A B C D Fs L Y₁ : Set V}
    (hL : L = C ∪ {v : V | ∃ P : Set V, IsComponent G Fs P ∧
      (∃ c ∈ C, ∃ f ∈ P, G.Adj c f) ∧ v ∈ P})
    (hFsmin : ∀ v ∈ Fs, MinorForCube G A B C D v)
    (hCnotD : ∀ c ∈ C, ∃ d ∈ D, ¬ G.Adj c d)
    (hnoA : ∀ P, IsComponent G Fs P → (∃ c ∈ C, ∃ f ∈ P, G.Adj c f) →
      (∃ d ∈ D, ∃ f ∈ P, G.Adj d f) → ∀ a ∈ A, ∀ f ∈ P, ¬ G.Adj a f)
    (hcomp : G.IsCompleteBetween Y₁ (A ∪ D))
    (hLA : ∀ x ∈ L, x ∉ A) (hY₁AD : ∀ y ∈ Y₁, y ∉ A ∪ D)
    {a₀ d₀ : V} (ha₀ : a₀ ∈ A) (hd₀ : d₀ ∈ D)
    {u v : V} {q : List V} (huL : u ∈ L) (hvL : v ∈ L) (huv : G.Adj u v)
    (hq : IsAntipathFrom G q u v) (hint : ∀ x ∈ interior q, x ∈ Y₁)
    (hDu : VertexComplete G u D) (hodd : Odd (pathLength q)) : False := by
  have := Fintype.ofFinite V
  have huC : u ∉ C := fun hcU =>
    let ⟨d, hd, hnd⟩ := hCnotD u hcU; hnd (hDu d hd)
  rcases (hL ▸ huL) with hu' | ⟨P, hP, hPatt, huP⟩
  · exact huC hu'
  have humin := hFsmin u (hP.1 huP)
  have hnoCu : ∀ c ∈ C, ¬ G.Adj u c := fun c hc hadj =>
    let ⟨d, hd, hnd⟩ := hCnotD c hc
    hnd (humin.2.2 ⟨⟨hadj, Or.inl (Or.inr hc)⟩, Or.inr hc⟩ ⟨⟨hDu d hd, Or.inr hd⟩, Or.inr hd⟩)
  have hvP : v ∈ P := by
    rcases (hL ▸ hvL) with hvC | ⟨Q, hQ, -, hvQ⟩
    · exact absurd huv (hnoCu v hvC)
    · by_cases hPQ : P = Q
      · exact hPQ ▸ hvQ
      · exact absurd huv (anticomplete_of_isComponent G hP hQ hPQ huP hvQ)
  have hnoAu := hnoA P hP hPatt ⟨d₀, hd₀, u, huP, (hDu d₀ hd₀).symm⟩
  refine (balanced_of_complete_anticomplete_vertex G hBerge ({u, v} : Set V) Y₁
    a₀ ?_ ?_ ?_).2 u v q (Or.inl rfl) (Or.inr rfl) huv hq hint hodd
  · rintro ((h | h) | h)
    · exact hLA u huL (h ▸ ha₀)
    · exact hLA v hvL (h ▸ ha₀)
    · exact hY₁AD a₀ h (Or.inl ha₀)
  · exact fun _ hy => (hcomp hy (Or.inl ha₀)).symm
  · rintro x (rfl | rfl)
    · exact hnoAu a₀ ha₀ x huP
    · exact hnoAu a₀ ha₀ x hvP

/-- No odd antipath with interior in `Y₁` joins two adjacent vertices of `L`. -/
private theorem no_odd_antipath_between_L [Finite V] {G : SimpleGraph V} (hBerge : IsBerge G)
    {A B C D Fs L Y₁ : Set V}
    (hL : L = C ∪ {v : V | ∃ P : Set V, IsComponent G Fs P ∧
      (∃ c ∈ C, ∃ f ∈ P, G.Adj c f) ∧ v ∈ P})
    (hFsmin : ∀ v ∈ Fs, MinorForCube G A B C D v)
    (hCnotD : ∀ c ∈ C, ∃ d ∈ D, ¬ G.Adj c d)
    (hnoA : ∀ P, IsComponent G Fs P → (∃ c ∈ C, ∃ f ∈ P, G.Adj c f) →
      (∃ d ∈ D, ∃ f ∈ P, G.Adj d f) → ∀ a ∈ A, ∀ f ∈ P, ¬ G.Adj a f)
    (hcomp : G.IsCompleteBetween Y₁ (A ∪ D))
    (hDanti : AnticonnectedSet G D) (hbalLD : Balanced G L D)
    (hLA : ∀ x ∈ L, x ∉ A) (hLD : ∀ x ∈ L, x ∉ D)
    (hY₁AD : ∀ y ∈ Y₁, y ∉ A ∪ D) {a₀ d₀ : V} (ha₀ : a₀ ∈ A) (hd₀ : d₀ ∈ D) :
    ∀ (u v : V) (q : List V), u ∈ L → v ∈ L → G.Adj u v →
      IsAntipathFrom G q u v → (∀ x ∈ interior q, x ∈ Y₁) → ¬ Odd (pathLength q) := by
  classical
  have hY₁D : ∀ y ∈ Y₁, y ∉ D := fun y hy hyD => hY₁AD y hy (Or.inr hyD)
  intro u v q huL hvL huv hq hint hodd
  by_cases hDu : VertexComplete G u D
  · exact no_odd_antipath_of_complete_D hBerge hL hFsmin hCnotD hnoA hcomp
      hLA hY₁AD ha₀ hd₀ huL hvL huv hq hint hDu hodd
  by_cases hDv : VertexComplete G v D
  · refine no_odd_antipath_of_complete_D hBerge hL hFsmin hCnotD hnoA hcomp
      hLA hY₁AD ha₀ hd₀ hvL huL huv.symm (isPathFrom_reverse hq) ?_ hDv ?_
    · intro x hx
      rw [interior_reverse, List.mem_reverse] at hx
      exact hint x hx
    · simpa only [pathLength, List.length_reverse] using hodd
  have hu' : ∃ d ∈ D, ¬ G.Adj u d := by simpa [VertexComplete, not_forall] using hDu
  have hv' : ∃ d ∈ D, ¬ G.Adj v d := by simpa [VertexComplete, not_forall] using hDv
  obtain ⟨q₂, hq₂, hq₂int⟩ := exists_antipath_interior_in hDanti (hLD u huL) (hLD v hvL) hu' hv'
  have hnadjc : ¬ Gᶜ.Adj u v := fun h => h.2 huv
  have hq₂pos : 0 < q₂.length := path_length_pos hq₂.1
  have hq₂len : 3 ≤ q₂.length := by
    by_contra hc
    have h2 : q₂.length = 1 ∨ q₂.length = 2 := by omega
    rcases h2 with h2 | h2
    · obtain ⟨a, ha⟩ := List.length_eq_one_iff.mp h2
      rw [ha] at hq₂
      exact huv.ne ((by simpa using hq₂.2.1 : a = u).symm.trans (by simpa using hq₂.2.2 : a = v))
    · exact hnadjc (isPathFrom_ends_adj_of_length_one hq₂ (by rw [pathLength.eq_1]; omega))
  have hqpos : 0 < q.length := path_length_pos hq.1
  have hqlen : 4 ≤ q.length := by
    obtain ⟨k, hk⟩ := hodd
    rw [pathLength.eq_1] at hk
    by_contra hc
    have h2 : q.length = 1 ∨ q.length = 2 := by omega
    rcases h2 with h2 | h2
    · omega
    · exact hnadjc (isPathFrom_ends_adj_of_length_one hq (by rw [pathLength.eq_1]; omega))
  have hRev := isPathFrom_reverse (isPathFrom_interior hq₂.1 hq₂len)
  have hhole : IsHoleList Gᶜ (q ++ (interior q₂).reverse) := by
    refine glue_hole hq hRev ?_ ?_ (by simp only [List.length_reverse]; omega)
    · intro x hxq hxr
      rw [List.mem_reverse] at hxr
      have hxD : x ∈ D := hq₂int x hxr
      by_cases hxu : x = u
      · exact hLD u huL (hxu ▸ hxD)
      by_cases hxv : x = v
      · exact hLD v hvL (hxv ▸ hxD)
      · exact hY₁D x (hint x ((mem_interior_iff_of_pathFrom hq).mpr ⟨hxq, hxu, hxv⟩)) hxD
    · intro x hxq y hyr
      rw [List.mem_reverse] at hyr
      have hyD : y ∈ D := hq₂int y hyr
      by_cases hxu : x = u
      · have hhead := adj_head_interior hq₂ hq₂len hyr
        constructor
        · intro hadj
          exact Or.inr ⟨hxu, hhead.mp (hxu ▸ hadj)⟩
        · rintro (⟨hxv, -⟩ | ⟨-, hy1⟩)
          · exact absurd (hxu.symm.trans hxv) huv.ne
          · exact hxu ▸ hhead.mpr hy1
      by_cases hxv : x = v
      · have hlast := adj_last_interior hq₂ hq₂len hyr
        constructor
        · intro hadj
          exact Or.inl ⟨hxv, hlast.mp (hxv ▸ hadj)⟩
        · rintro (⟨-, hy1⟩ | ⟨hxu', -⟩)
          · exact hxv ▸ hlast.mpr hy1
          · exact absurd (hxv.symm.trans hxu') (fun h => huv.ne h.symm)
      · have hxY : x ∈ Y₁ := hint x ((mem_interior_iff_of_pathFrom hq).mpr ⟨hxq, hxu, hxv⟩)
        constructor
        · intro hadj
          exact absurd (hcomp hxY (Or.inr hyD)) hadj.2
        · rintro (⟨h, -⟩ | ⟨h, -⟩)
          exacts [absurd h hxv, absurd h hxu]
  have heven : Even (holeLength (q ++ (interior q₂).reverse)) :=
    hBerge.even_of_isHoleList_compl hhole
  have hodd₂ : Odd (pathLength q₂) := by
    rw [Nat.even_iff] at heven
    rw [Nat.odd_iff] at hodd ⊢
    simp only [holeLength, List.length_append, List.length_reverse, length_interior] at heven
    rw [pathLength.eq_1] at hodd ⊢
    omega
  exact hbalLD.2 u v q₂ huL hvL huv hq₂ hq₂int hodd₂

/-- No odd path with interior in `L` joins two nonadjacent vertices of `Y₁`. -/
private theorem no_odd_path_between_Y1 [Finite V] {G : SimpleGraph V} (hG : InF5 G)
    {A D L Y₁ : Set V}
    (hcomp : G.IsCompleteBetween Y₁ (A ∪ D)) (hADanti : AnticonnectedSet G (A ∪ D))
    (hLA : ∀ x ∈ L, x ∉ A) (hLD : ∀ x ∈ L, x ∉ D) (hY₁AD : ∀ y ∈ Y₁, y ∉ A ∪ D)
    (hLnotAD : ∀ z ∈ L, ¬ VertexComplete G z (A ∪ D))
    (hantipath : ∀ (u v : V) (q : List V), u ∈ L → v ∈ L → G.Adj u v →
      IsAntipathFrom G q u v → (∀ x ∈ interior q, x ∈ Y₁) → ¬ Odd (pathLength q)) :
    ∀ (u v : V) (p : List V), u ∈ Y₁ → v ∈ Y₁ → ¬ G.Adj u v →
      IsPathFrom G p u v → (∀ x ∈ interior p, x ∈ L) → ¬ Odd (pathLength p) := by
  have := Fintype.ofFinite V
  classical
  intro u v p hu hv hnadj hp hint hodd
  have hplen : p.length = pathLength p + 1 := length_eq_pathLength_add_one hp.1
  have hne1 : pathLength p ≠ 1 := fun h => hnadj (isPathFrom_ends_adj_of_length_one hp h)
  have hne3 : pathLength p ≠ 3 := by
    intro h3
    obtain ⟨x0, x1, x2, x3, rfl⟩ := length_eq_four (by omega : p.length = 4)
    have hpl := hp.1
    have hnd : ([x0, x1, x2, x3] : List V).Nodup := path_nodup hpl
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, ← ne_eq,
      List.nodup_nil, not_false_eq_true, and_true] at hnd
    obtain ⟨⟨d01, d02, d03⟩, ⟨d12, d13⟩, d23⟩ := hnd
    have hu0 : x0 = u := by simpa using hp.2.1
    have hv3 : x3 = v := by simpa using hp.2.2
    have e01 : G.Adj x0 x1 :=
      (path_adj_iff hpl (i := 0) (j := 1) (by simp) (by simp)).mpr (Or.inl rfl)
    have e12 : G.Adj x1 x2 :=
      (path_adj_iff hpl (i := 1) (j := 2) (by simp) (by simp)).mpr (Or.inl rfl)
    have e23 : G.Adj x2 x3 :=
      (path_adj_iff hpl (i := 2) (j := 3) (by simp) (by simp)).mpr (Or.inl rfl)
    have n02 : ¬ G.Adj x0 x2 := fun h => by
      have := (path_adj_iff hpl (i := 0) (j := 2) (by simp) (by simp)).mp h; omega
    have n03 : ¬ G.Adj x0 x3 := fun h => by
      have := (path_adj_iff hpl (i := 0) (j := 3) (by simp) (by simp)).mp h; omega
    have n13 : ¬ G.Adj x1 x3 := fun h => by
      have := (path_adj_iff hpl (i := 1) (j := 3) (by simp) (by simp)).mp h; omega
    have hpl4 : IsPathList Gᶜ [x1, x3, x0, x2] :=
      isPathList_four (by simp [d13, d12, d02, d01.symm, d03.symm, d23.symm])
        ⟨d13, n13⟩ ⟨d03.symm, fun h => n03 h.symm⟩ ⟨d02, n02⟩
        (fun h => h.2 e01.symm) (fun h => h.2 e12) (fun h => h.2 e23.symm)
    have hintq : ∀ z ∈ interior ([x1, x3, x0, x2] : List V), z ∈ Y₁ := by
      intro z hz
      have hzz : z = x3 ∨ z = x0 := by simpa [interior] using hz
      rcases hzz with rfl | rfl
      · exact hv3 ▸ hv
      · exact hu0 ▸ hu
    have hx1L : x1 ∈ L := hint x1 (by simp [interior])
    have hx2L : x2 ∈ L := hint x2 (by simp [interior])
    exact hantipath x1 x2 [x1, x3, x0, x2] hx1L hx2L e12 ⟨hpl4, by simp, by simp⟩ hintq ⟨1, rfl⟩
  have h5 : 5 ≤ pathLength p := by obtain ⟨k, hk⟩ := hodd; omega
  have hXP : (A ∪ D) ⊆ {w : V | w ∈ p}ᶜ := by
    intro z hz hzp
    by_cases hzu : z = u
    · exact hY₁AD u hu (hzu ▸ hz)
    by_cases hzv : z = v
    · exact hY₁AD v hv (hzv ▸ hz)
    · have hzL := hint z ((mem_interior_iff_of_pathFrom hp).mpr ⟨hzp, hzu, hzv⟩)
      exact hz.elim (hLA z hzL) (hLD z hzL)
  rcases complete_edge_or_short_of_odd_path G hG p u v hp hodd (A ∪ D) hXP
    hADanti (hcomp hu) (hcomp hv) with ⟨u', hu'p, v', hv'p, hedge⟩ | ⟨h3, -⟩
  · have key : ∀ w, w ∈ p → VertexComplete G w (A ∪ D) → w = u ∨ w = v := by
      intro w hw hwc
      by_contra hc
      push Not at hc
      exact hLnotAD w (hint w ((mem_interior_iff_of_pathFrom hp).mpr ⟨hw, hc.1, hc.2⟩)) hwc
    have hadj' : G.Adj u' v' := hedge.1
    rcases key u' hu'p hedge.2.1 with rfl | rfl <;> rcases key v' hv'p hedge.2.2 with rfl | rfl
    · exact G.irrefl hadj'
    · exact hnadj hadj'
    · exact hnadj hadj'.symm
    · exact G.irrefl hadj'
  · omega

/-- No vertex of `C ∪ {minor components attaching to C}` is complete to `A ∪ D`. -/
private theorem not_vertexComplete_ad_of_mem_L {G : SimpleGraph V}
    {A B C D Fs L : Set V} (hcube : IsCube G A B C D)
    (hFsmin : ∀ v ∈ Fs, MinorForCube G A B C D v)
    (hLsub : ∀ x ∈ L, x ∈ C ∨ x ∈ Fs)
    (hCnotD : ∀ c ∈ C, ∃ d ∈ D, ¬ G.Adj c d) :
    ∀ z ∈ L, ¬ VertexComplete G z (A ∪ D) := by
  obtain ⟨⟨⟨dAB, dAC, dAD, -, dBD, dCD⟩, ⟨a₀, ha₀⟩, -, -, ⟨d₀, hd₀⟩⟩, -, -⟩ := hcube
  intro z hz hzc
  rcases hLsub z hz with hzC | hzF
  · obtain ⟨d, hd, hnd⟩ := hCnotD z hzC
    exact hnd (hzc d (Or.inr hd))
  · rcases (hFsmin z hzF).2.1 with hsub | hsub | hsub | hsub
    · exact (hsub ⟨hzc d₀ (Or.inr hd₀), Or.inr hd₀⟩).elim
        (fun h => Set.disjoint_left.mp dAD h hd₀) (fun h => Set.disjoint_left.mp dBD h hd₀)
    · exact (hsub ⟨hzc a₀ (Or.inl ha₀), Or.inl (Or.inl (Or.inl ha₀))⟩).elim
        (Set.disjoint_left.mp dAC ha₀) (Set.disjoint_left.mp dAD ha₀)
    · exact (hsub ⟨hzc d₀ (Or.inr hd₀), Or.inr hd₀⟩).elim
        (fun h => Set.disjoint_left.mp dAD h hd₀) (fun h => Set.disjoint_left.mp dCD h hd₀)
    · exact (hsub ⟨hzc a₀ (Or.inl ha₀), Or.inl (Or.inl (Or.inl ha₀))⟩).elim
        (Set.disjoint_left.mp dAB ha₀) (Set.disjoint_left.mp dAD ha₀)

/-- Disjointness and anticompleteness of the minor-component partition `(L, M)`. -/
private theorem L_M_anticomplete_and_disjoint {G : SimpleGraph V} {A B C D Fs L M : Set V}
    (hcube : IsCube G A B C D)
    (hL : L = C ∪ {v : V | ∃ P : Set V, IsComponent G Fs P ∧
      (∃ c ∈ C, ∃ f ∈ P, G.Adj c f) ∧ v ∈ P})
    (hM : M = B ∪ {v : V | ∃ P : Set V, IsComponent G Fs P ∧
      ¬ (∃ c ∈ C, ∃ f ∈ P, G.Adj c f) ∧ v ∈ P})
    (hFsK : ∀ v ∈ Fs, v ∉ A ∪ B ∪ C ∪ D)
    (hnoB : ∀ P, IsComponent G Fs P → (∃ c ∈ C, ∃ f ∈ P, G.Adj c f) →
      ∀ b ∈ B, ∀ f ∈ P, ¬ G.Adj b f) :
    (∀ x ∈ L, ∀ y ∈ M, ¬ G.Adj x y) ∧ (∀ x, x ∈ L → x ∈ M → False) := by
  obtain ⟨⟨⟨-, -, -, dBC, -, -⟩, -⟩, ⟨-, -, -, aBC⟩, -⟩ := hcube
  refine ⟨?_, ?_⟩
  · intro x hx y hy hadj
    rcases (hL ▸ hx) with hxC | ⟨P, hP, hPatt, hxP⟩ <;>
      rcases (hM ▸ hy) with hyB | ⟨Q, hQ, hQatt, hyQ⟩
    · exact aBC hyB hxC hadj.symm
    · exact hQatt ⟨x, hxC, y, hyQ, hadj⟩
    · exact hnoB P hP hPatt y hyB x hxP hadj.symm
    · exact anticomplete_of_isComponent G hP hQ (fun he => hQatt (he ▸ hPatt)) hxP hyQ hadj
  · intro x hx hy
    rcases (hL ▸ hx) with hxC | ⟨P, hP, hPatt, hxP⟩ <;>
      rcases (hM ▸ hy) with hxB | ⟨Q, hQ, hQatt, hxQ⟩
    · exact Set.disjoint_left.mp dBC hxB hxC
    · exact hFsK x (hQ.1 hxQ) (Or.inl (Or.inr hxC))
    · exact hFsK x (hP.1 hxP) (Or.inl (Or.inl (Or.inr hxB)))
    · have hPQ : P = Q := by_contra fun hne =>
        (disjoint_of_isComponent G hP hQ hne).le_bot ⟨hxP, hxQ⟩
      exact hQatt (hPQ ▸ hPatt)

/-- Let `(A, B, C, D)` be a maximal cube in a graph `G` in `F₅`, where `G` admits no balanced skew
partition. Let `F` be the set of minor vertices and `Y` the set of major vertices outside the cube.
Then no anticomponent of `Y` is complete to `A ∪ D`. -/
theorem false_of_anticomponent_complete_ad [Finite V] {G : SimpleGraph V} {A B C D Y : Set V}
    (hG : InF5 G) (hno : ¬ AdmitsBalancedSkewPartition G)
    (hcube : MaximalCube G A B C D)
    (hYdef : Y = {v : V | MajorForCube G A B C D v}) (hYne : Y.Nonempty)
    (Y₁ : Set V) (hY₁ : IsAnticomponent G Y Y₁) (hcomp : G.IsCompleteBetween Y₁ (A ∪ D)) :
    False := by
  have := Fintype.ofFinite V
  classical
  obtain ⟨⟨⟨hBerge, -⟩, -⟩, -⟩ := id hG
  obtain ⟨⟨⟨dAB, dAC, dAD, dBC, dBD, dCD⟩, ⟨a₀, ha₀⟩, ⟨b₀, hb₀⟩, ⟨c₀, hc₀⟩, ⟨d₀, hd₀⟩⟩,
    ⟨-, cBD, aAD, -⟩, -, hsqCD⟩ := hcube.1
  have hY₁Y : Y₁ ⊆ Y := hY₁.1
  have hY₁ne : Y₁.Nonempty := nonempty_of_isComponent Gᶜ hYne hY₁
  have hDanti : AnticonnectedSet G D := connectedSet_right_of_squareConnected hsqCD ⟨d₀, hd₀⟩
  have hADanti : AnticonnectedSet G (A ∪ D) := anticonnectedSet_union dAD aAD ⟨a₀, ha₀⟩ ⟨d₀, hd₀⟩
  have hCnotD : ∀ c ∈ C, ∃ d ∈ D, ¬ G.Adj c d := fun c hc =>
    let ⟨d, hd, hadj⟩ := exists_adj_left' hsqCD hc; ⟨d, hd, hadj.2⟩
  have hY₁AD : ∀ y ∈ Y₁, y ∉ A ∪ D := fun y hy hmem => G.irrefl (hcomp hy hmem)
  let Fs : Set V := {v : V | MinorForCube G A B C D v}
  let L : Set V := C ∪ {v : V | ∃ P : Set V, IsComponent G Fs P ∧
    (∃ c ∈ C, ∃ f ∈ P, G.Adj c f) ∧ v ∈ P}
  let M : Set V := B ∪ {v : V | ∃ P : Set V, IsComponent G Fs P ∧
    ¬ (∃ c ∈ C, ∃ f ∈ P, G.Adj c f) ∧ v ∈ P}
  let Xs : Set V := {v : V | VertexComplete G v Y₁} \ (L ∪ M)
  have hFsmin : ∀ v ∈ Fs, MinorForCube G A B C D v := fun _ hv => hv
  have hFsK : ∀ v ∈ Fs, v ∉ A ∪ B ∪ C ∪ D := fun _ hv => hv.1
  have hYK : ∀ v ∈ Y, v ∉ A ∪ B ∪ C ∪ D := fun v hv => by rw [hYdef] at hv; exact hv.1
  have hFsYdisj : ∀ v, v ∈ Fs → v ∈ Y → False := fun v hvF hvY =>
    not_minor_major hcube.1 hvF (by rw [hYdef] at hvY; exact hvY)
  have hLsub : ∀ x ∈ L, x ∈ C ∨ x ∈ Fs := fun _ hx =>
    hx.elim Or.inl fun ⟨_, hP, _, hxP⟩ => Or.inr (hP.1 hxP)
  have hMsub : ∀ x ∈ M, x ∈ B ∨ x ∈ Fs := fun _ hx =>
    hx.elim Or.inl fun ⟨_, hP, _, hxP⟩ => Or.inr (hP.1 hxP)
  have hcover14 : ∀ v : V, v ∈ A ∪ B ∪ C ∪ D ∨ v ∈ Fs ∨ v ∈ Y := fun v => by
    by_cases hvK : v ∈ A ∪ B ∪ C ∪ D
    · exact Or.inl hvK
    · rcases minor_or_major_of_maximalCube G hG A B C D hcube v hvK
        (G.neighborSet v ∩ (A ∪ B ∪ C ∪ D)) rfl with h | h
      · exact Or.inr (Or.inl ⟨hvK, h.1, h.2⟩)
      · exact Or.inr (Or.inr (by rw [hYdef]; exact ⟨hvK, h.1, h.2⟩))
  obtain ⟨hnoB, hnoA⟩ := component_no_adj_B_and_A hG hcube (Fs := Fs) rfl
  obtain ⟨hLM, hLMd⟩ := L_M_anticomplete_and_disjoint hcube.1 (L := L) (M := M) rfl rfl hFsK hnoB
  have hLA : ∀ x ∈ L, x ∉ A := fun x hx hxA => (hLsub x hx).elim
    (Set.disjoint_left.mp dAC hxA) (fun h => hFsK x h (Or.inl (Or.inl (Or.inl hxA))))
  have hLD : ∀ x ∈ L, x ∉ D := fun x hx hxD => (hLsub x hx).elim
    (fun h => Set.disjoint_left.mp dCD h hxD) (fun h => hFsK x h (Or.inr hxD))
  have hMA : ∀ x ∈ M, x ∉ A := fun x hx hxA => (hMsub x hx).elim
    (Set.disjoint_left.mp dAB hxA) (fun h => hFsK x h (Or.inl (Or.inl (Or.inl hxA))))
  have hMD : ∀ x ∈ M, x ∉ D := fun x hx hxD => (hMsub x hx).elim
    (fun h => Set.disjoint_left.mp dBD h hxD) (fun h => hFsK x h (Or.inr hxD))
  have hLY : ∀ x ∈ L, x ∉ Y := fun x hx hxY => (hLsub x hx).elim
    (fun h => hYK x hxY (Or.inl (Or.inr h))) (fun h => hFsYdisj x h hxY)
  have hMY : ∀ x ∈ M, x ∉ Y := fun x hx hxY => (hMsub x hx).elim
    (fun h => hYK x hxY (Or.inl (Or.inl (Or.inr h)))) (fun h => hFsYdisj x h hxY)
  have hbalLD : Balanced G L D :=
    balanced_of_complete_anticomplete_vertex G hBerge L D b₀
      (fun h => h.elim (fun hbL => hLMd b₀ hbL (Or.inl hb₀)) (Set.disjoint_left.mp dBD hb₀))
      (fun _ hd => cBD hb₀ hd) (fun x hx => (hLM x hx b₀ (Or.inl hb₀)) ∘ SimpleGraph.Adj.symm)
  have hantipath := no_odd_antipath_between_L hBerge (B := B) (Fs := Fs) (L := L) rfl
    hFsmin hCnotD hnoA hcomp hDanti hbalLD hLA hLD hY₁AD ha₀ hd₀
  have hpathhalf := no_odd_path_between_Y1 hG hcomp hADanti hLA hLD hY₁AD
    (not_vertexComplete_ad_of_mem_L hcube.1 hFsmin hLsub hCnotD) hantipath
  refine hno (balancedSkewPartition_of_four_sets G hBerge (Xs ∪ A ∪ D) Y₁ L M
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ⟨a₀, Or.inl (Or.inr ha₀)⟩ hY₁ne ⟨c₀, Or.inl hc₀⟩ ⟨b₀, Or.inl hb₀⟩
    hLM ?_ (Or.inr (Or.inr ⟨hpathhalf, hantipath⟩)))
  · refine Set.eq_univ_of_forall fun v => ?_
    rcases hcover14 v with (((hvA | hvB) | hvC) | hvD) | hvF | hvY
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hvA))))
    · exact Or.inr (Or.inl hvB)
    · exact Or.inl (Or.inr (Or.inl hvC))
    · exact Or.inl (Or.inl (Or.inl (Or.inr hvD)))
    · obtain ⟨P, hP, hvP⟩ := exists_isComponent_mem G Fs hvF
      by_cases hPatt : ∃ c ∈ C, ∃ f ∈ P, G.Adj c f
      · exact Or.inl (Or.inr (Or.inr ⟨P, hP, hPatt, hvP⟩))
      · exact Or.inr (Or.inr ⟨P, hP, hPatt, hvP⟩)
    · by_cases hvY₁ : v ∈ Y₁
      · exact Or.inl (Or.inl (Or.inr hvY₁))
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl
          ⟨vertexComplete_of_notMem_anticomponent hY₁ hvY hvY₁,
            fun hc => hc.elim (fun h => hLY v h hvY) (fun h => hMY v h hvY)⟩))))
  · exact Set.disjoint_left.mpr (by
      rintro x ((hxX | hxA) | hxD) hxY
      exacts [G.irrefl (hxX.1 x hxY), hY₁AD x hxY (Or.inl hxA), hY₁AD x hxY (Or.inr hxD)])
  · exact Set.disjoint_left.mpr (by
      rintro x ((hxX | hxA) | hxD) hxL
      exacts [hxX.2 (Or.inl hxL), hLA x hxL hxA, hLD x hxL hxD])
  · exact Set.disjoint_left.mpr (by
      rintro x ((hxX | hxA) | hxD) hxM
      exacts [hxX.2 (Or.inr hxM), hMA x hxM hxA, hMD x hxM hxD])
  · exact Set.disjoint_left.mpr fun x hxY hxL => hLY x hxL (hY₁Y hxY)
  · exact Set.disjoint_left.mpr fun x hxY hxM => hMY x hxM (hY₁Y hxY)
  · exact Set.disjoint_left.mpr hLMd
  · rintro x ((hxX | hxA) | hxD) y hy
    exacts [hxX.1 y hy, (hcomp hy (Or.inl hxA)).symm, (hcomp hy (Or.inr hxD)).symm]

end PaperLib.PerfectGraph

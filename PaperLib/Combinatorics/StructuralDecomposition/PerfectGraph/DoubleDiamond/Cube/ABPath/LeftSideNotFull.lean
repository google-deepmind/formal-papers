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
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.DoubleDiamond.Cube.ABPath.MinimalPath
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.ConnectedUnion
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.PathEndExtension
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.PathExtraction
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.DoubleDiamond.Cube.MajorNeighbourhood
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.DoubleDiamond.Cube.MinorAttachments.PathConfiguration
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.Construction
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.EvenPrism.AvoidedThirdPath
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.EvenPrism.K4AppearanceOfPath
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.Hyperprism.FromEvenPrism
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.Symmetry
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import Cslib.Tactic.Membership

/-!
# The case where the left set is not all of `A`

Let `(A, B, C, D)` be a maximal cube in a graph in `F₅`, and let `a-f₁-⋯-f_k-b` be a shortest path
through minor vertices between nonadjacent vertices `a ∈ A` and `b ∈ B`. Let `A₀` be the set of
vertices of `A` that are adjacent to `f₁` and have a nonneighbour in `B` adjacent to `f_k`. This
file shows that `A₀ = A` when no vertex of the path has a neighbour in `C ∪ D`. Otherwise the path
and a vertex of `B` form a connected set whose attachments to a prism, built from two edges of a
square and an edge from `C` to `D`, are not local. This contradicts the result on attachments to a
prism.

## Main results

* `false_of_A_side_not_full`: some vertex of `A` outside `A₀` gives a contradiction

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] [DecidableEq V] in
/-- Two attachments at diagonally opposite ends of two rungs are not local. -/
private theorem diagonal_attachments_not_local {G : SimpleGraph V}
    {a b : Fin 3 → V} {R : Fin 3 → List V} {X : Set V}
    (hprism : FormPrism G a b (R 0) (R 1) (R 2))
    (ha : a 0 ∈ X) (hb : b 1 ∈ X) :
    ¬ LocalForPrism a b (R 0) (R 1) (R 2) X := by
  obtain ⟨-, -, hab, hR0, hR1, hR2, -, -, -⟩ := id hprism
  have haR0 : a 0 ∈ R 0 := List.mem_of_mem_head? hR0.2.1
  have hbR1 : b 1 ∈ R 1 := List.mem_of_mem_getLast? hR1.2.2
  rintro (h0 | h1 | h2 | htop | hbot)
  · exact (formPrism_disjoint hprism
      (i := 0) (j := 1) (by decide) (b 1) (h0 hb)) hbR1
  · exact (formPrism_disjoint hprism
      (i := 0) (j := 1) (by decide) (a 0) haR0) (h1 ha)
  · exact (formPrism_disjoint hprism
      (i := 0) (j := 2) (by decide) (a 0) haR0) (h2 ha)
  · have hm := htop hb
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hm
    rcases hm with h | h | h
    · exact hab 0 1 h.symm
    · exact hab 1 1 h.symm
    · exact hab 2 1 h.symm
  · have hm := hbot ha
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hm
    rcases hm with h | h | h
    · exact hab 0 0 h
    · exact hab 0 1 h
    · exact hab 0 2 h

omit [DecidableEq V] [Fintype V] in
/-- A connected set outside a prism with an odd first rung, non-local attachments, and no
attachments on the third rung is nontrivial and attaches at the four ends of the first two rungs. -/
private theorem legal_jump_of_odd_first_rung [Finite V] (G : SimpleGraph V) (hG : InF5 G)
    (a b : Fin 3 → V) (R : Fin 3 → List V) (K F : Set V)
    (hprism : FormPrism G a b (R 0) (R 1) (R 2))
    (hK : K = {v : V | v ∈ R 0} ∪ {v : V | v ∈ R 1} ∪ {v : V | v ∈ R 2})
    (hFK : F ⊆ Kᶜ) (hFconn : ConnectedSet G F)
    (hodd : ¬ Even (pathLength (R 0)))
    (hFloc : ¬ LocalForPrism a b (R 0) (R 1) (R 2) (attachments G F K))
    (hR2 : ∀ v ∈ attachments G F K, v ∉ R 2) :
    F.Nontrivial ∧ attachments G F K = ({a 0, b 0, a 1, b 1} : Set V) := by
  classical
  have := Fintype.ofFinite V
  obtain ⟨⟨hF3, -⟩, -⟩ := hG
  obtain ⟨hBerge, -⟩ := id hF3
  apply attachments_eq_rung_ends_of_none_in_third G hBerge
    (noK4_of_inF3 hF3) a b R K F hprism hK hFK hFconn
  · intro heven
    exact (hodd heven.2.1).elim
  · exact hFloc
  · exact hR2

omit [DecidableEq V] [Fintype V] in
/-- Applying `legal_jump_of_odd_first_rung` after permuting the three rungs of a prism. -/
private theorem legal_jump_of_perm [Finite V] (G : SimpleGraph V) (hG : InF5 G)
    (a b : Fin 3 → V) (R : Fin 3 → List V) (K F : Set V)
    (hprism : FormPrism G a b (R 0) (R 1) (R 2))
    (hK : K = {v : V | v ∈ R 0} ∪ {v : V | v ∈ R 1} ∪ {v : V | v ∈ R 2})
    (σ : Equiv.Perm (Fin 3)) (hFK : F ⊆ Kᶜ) (hFconn : ConnectedSet G F)
    (hodd : ¬ Even (pathLength (R (σ 0))))
    (ha : a (σ 0) ∈ attachments G F K) (hb : b (σ 1) ∈ attachments G F K)
    (hnoR2 : ∀ v ∈ attachments G F K, v ∉ R (σ 2)) :
    F.Nontrivial ∧ attachments G F K = ({a (σ 0), b (σ 0), a (σ 1), b (σ 1)} : Set V) := by
  have hp' := formPrism_perm hprism σ
  have hK' : K = {v : V | v ∈ R (σ 0)} ∪ {v : V | v ∈ R (σ 1)} ∪ {v : V | v ∈ R (σ 2)} :=
    hK.trans (prismVertices_perm R σ).symm
  have hnonlocal : ¬ LocalForPrism (fun i => a (σ i)) (fun i => b (σ i))
      (R (σ 0)) (R (σ 1)) (R (σ 2)) (attachments G F K) :=
    diagonal_attachments_not_local (R := fun i => R (σ i)) hp' ha hb
  exact legal_jump_of_odd_first_rung G hG (fun i => a (σ i)) (fun i => b (σ i))
    (fun i => R (σ i)) K F hp' hK' hFK hFconn hodd hnonlocal hnoR2

omit [Fintype V] [DecidableEq V] in
/-- An even-length path extended by one vertex at each end cannot be closed into a hole by a
vertex adjacent only to its two ends in a Berge graph. -/
private theorem even_internal_path_cannot_close {G : SimpleGraph V} {f : List V}
    {u v w : V} (hG : IsBerge G) (hlen : 2 ≤ f.length) (heven : Even f.length)
    (hp : IsPathFrom G (u :: (f ++ [v])) u v)
    (hwu : G.Adj w u) (hwv : G.Adj w v) (hw : w ∉ u :: (f ++ [v]))
    (hwint : ∀ x ∈ interior (u :: (f ++ [v])), ¬ G.Adj w x) : False := by
  have hhole : IsHoleList G (w :: u :: (f ++ [v])) :=
    isHoleList_of_path_add_vertex hp (by
      simp only [pathLength, List.length_cons, List.length_append]
      omega) hwu hwv hw hwint
  have hev := hG.even_of_isHoleList hhole
  have hev' : Even (f.length + 3) := by
    simpa [holeLength, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hev
  exact (Nat.not_even_iff_odd.mpr (heven.add_odd (by decide))) hev'

omit [Fintype V] [DecidableEq V] in
/-- Convenience form of `even_internal_path_cannot_close` stated directly in terms of `f`. -/
private theorem even_extension_cannot_close {G : SimpleGraph V} {f : List V}
    {u v w : V} (hG : IsBerge G) (hlen : 2 ≤ f.length) (heven : Even f.length)
    (hp : IsPathFrom G (u :: (f ++ [v])) u v)
    (hwu : G.Adj w u) (hwv : G.Adj w v) (hwnotf : w ∉ f)
    (hwnoF : ∀ x ∈ f, ¬ G.Adj w x) : False := by
  have hwnot : w ∉ u :: (f ++ [v]) := by
    intro hm
    rcases List.mem_cons.mp hm with rfl | h
    · exact hwu.ne rfl
    · rcases List.mem_append.mp h with h | h
      · exact hwnotf h
      · exact hwv.ne (List.mem_singleton.mp h)
  have hwint : ∀ x ∈ interior (u :: (f ++ [v])), ¬ G.Adj w x := by
    intro x hx
    obtain ⟨hmem, hne_u, hne_v⟩ := (mem_interior_iff_of_pathFrom hp).mp hx
    rcases List.mem_cons.mp hmem with h | h
    · exact (hne_u h).elim
    · rcases List.mem_append.mp h with h | h
      · exact hwnoF x h
      · exact (hne_v (List.mem_singleton.mp h)).elim
  exact even_internal_path_cannot_close hG hlen heven hp hwu hwv hwnot hwint

omit [Fintype V] [DecidableEq V] in
/-- Adjacency between an `A`-`B` pair and a `C`-`D` pair in a cube. -/
private theorem cube_pair_cd_adj_iff {G : SimpleGraph V} {A B C D : Set V}
    (hcube : IsCube G A B C D) {a b c d : V}
    (haA : a ∈ A) (hbB : b ∈ B) (hcC : c ∈ C) (hdD : d ∈ D) :
    ∀ u ∈ [a, b], ∀ v ∈ [c, d], (G.Adj u v ↔ (u = a ∧ v = c) ∨ (u = b ∧ v = d)) := by
  obtain ⟨⟨⟨dAB, -, -, -, -, dCD⟩, -⟩, ⟨cAC, cBD, aAD, aBC⟩, -, -⟩ := hcube
  intro u hu v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hu hv
  rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
  · exact ⟨fun _ => Or.inl ⟨rfl, rfl⟩, fun _ => cAC haA hcC⟩
  · exact ⟨fun h => (aAD haA hdD h).elim,
      by rintro (⟨-, h⟩ | ⟨h, -⟩); exacts [(Set.disjoint_left.mp dCD hcC (h ▸ hdD)).elim,
        (Set.disjoint_left.mp dAB haA (h ▸ hbB)).elim]⟩
  · exact ⟨fun h => (aBC hbB hcC h).elim,
      by rintro (⟨h, -⟩ | ⟨-, h⟩); exacts [(Set.disjoint_left.mp dAB (h ▸ haA) hbB).elim,
        (Set.disjoint_left.mp dCD hcC (h ▸ hdD)).elim]⟩
  · exact ⟨fun _ => Or.inr ⟨rfl, rfl⟩, fun _ => cBD hbB hdD⟩

omit [Fintype V] [DecidableEq V] in
/-- Two opposite edges of a square in `(A, B)` and an edge between `C` and `D` form a prism. -/
private theorem formPrism_of_square_and_cd {G : SimpleGraph V} {A B C D : Set V}
    (hcube : IsCube G A B C D) {a₁ b₁ b₂ a₂ c d : V}
    (hsq : IsSquare G A B a₁ b₁ b₂ a₂) (hcC : c ∈ C) (hdD : d ∈ D) (hcd : G.Adj c d) :
    FormPrism G ![a₁, a₂, c] ![b₁, b₂, d] [a₁, b₁] [a₂, b₂] [c, d] := by
  obtain ⟨⟨⟨-, -, dAD, dBC, -, dCD⟩, -⟩, ⟨cAC, cBD, -, -⟩, -, -⟩ := id hcube
  obtain ⟨-, ha₁A, ha₂A, hb₁B, hb₂B⟩ := id hsq
  obtain ⟨e01, e12, e23, e30, n02, n13, ne01, ne02, -, -, ne13, ne23⟩ := square_adj hsq
  have hcross01 : ∀ u ∈ [a₁, b₁], ∀ v ∈ [a₂, b₂],
      (G.Adj u v ↔ (u = a₁ ∧ v = a₂) ∨ (u = b₁ ∧ v = b₂)) := by
    intro u hu v hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu hv
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
    · exact ⟨fun _ => Or.inl ⟨rfl, rfl⟩, fun _ => e30.symm⟩
    · exact ⟨fun h => (n02 h).elim,
        by rintro (⟨-, h⟩ | ⟨h, -⟩); exacts [(ne23 h).elim, (ne01 h).elim]⟩
    · exact ⟨fun h => (n13 h).elim,
        by rintro (⟨h, -⟩ | ⟨-, h⟩); exacts [(ne01 h.symm).elim, (ne23 h.symm).elim]⟩
    · exact ⟨fun _ => Or.inr ⟨rfl, rfl⟩, fun _ => e12⟩
  exact formPrism_of_triangles_and_paths e30.symm (cAC ha₁A hcC) (cAC ha₂A hcC) e12
    (cBD hb₁B hdD) (cBD hb₂B hdD) ne01 ne02
    (fun h => Set.disjoint_left.mp dAD ha₁A (h ▸ hdD)) ne13.symm ne23.symm
    (fun h => Set.disjoint_left.mp dAD ha₂A (h ▸ hdD))
    (fun h => Set.disjoint_left.mp dBC (h ▸ hb₁B) hcC)
    (fun h => Set.disjoint_left.mp dBC (h ▸ hb₂B) hcC)
    (fun h => Set.disjoint_left.mp dCD hcC (h ▸ hdD))
    ⟨isPathList_pair e01, rfl, rfl⟩ ⟨isPathList_pair e23.symm, rfl, rfl⟩
    ⟨isPathList_pair hcd, rfl, rfl⟩ hcross01
    (cube_pair_cd_adj_iff hcube ha₁A hb₁B hcC hdD)
    (cube_pair_cd_adj_iff hcube ha₂A hb₂B hcC hdD)

omit [DecidableEq V] [Fintype V] in
/-- The last vertex of `f` cannot be adjacent to `b₂` when `a₂` fails the `A'` property. -/
private theorem not_adj_last_b2 [Finite V] (G : SimpleGraph V) (hG : InF5 G)
    (A B C D F : Set V) {f : List V} {a₀ b₀ a₁ b₁ b₂ a₂ c d : V}
    (hcfg : ABPathConfig G A B C D F f a₀ b₀)
    (hCD : G.IsAntiCompleteBetween (C ∪ D) {z : V | z ∈ f})
    (hsq : IsSquare G A B a₁ b₁ b₂ a₂) (hcC : c ∈ C) (hdD : d ∈ D)
    (hfpos : 0 < f.length) (hlast : f.length - 1 < f.length)
    (ha₁f₁ : G.Adj a₁ (f[0]'hfpos))
    (ha₁only : ∀ (i : ℕ) (hi : i < f.length), G.Adj a₁ (f[i]'hi) → i = 0)
    (ha₂notA' : ¬ (a₂ ∈ A ∧ G.Adj a₂ (f[0]'hfpos) ∧
      ∃ y ∈ B, ¬ G.Adj a₂ y ∧ G.Adj y (f[f.length - 1]'hlast)))
    (hprism : FormPrism G ![a₁, a₂, c] ![b₁, b₂, d] [a₁, b₁] [a₂, b₂] [c, d])
    (hfK : ∀ x ∈ f, x ∈ ({v : V | v ∈ [a₁, b₁]} ∪ {v : V | v ∈ [a₂, b₂]} ∪
      {v : V | v ∈ [c, d]})ᶜ) :
    ¬ G.Adj (f[f.length - 1]'hlast) b₂ := by
  obtain ⟨⟨⟨hBerge, hNoK4Sub⟩, -⟩, -⟩ := id hG
  obtain ⟨-, ha₁A, ha₂A, hb₁B, hb₂B⟩ := id hsq
  obtain ⟨e01, -, e23, -, n02, n13, -⟩ := square_adj hsq
  have hfnd : f.Nodup := path_nodup hcfg.path
  let aa : Fin 3 → V := ![a₁, a₂, c]
  let bb : Fin 3 → V := ![b₁, b₂, d]
  let R : Fin 3 → List V := ![[a₁, b₁], [a₂, b₂], [c, d]]
  let K : Set V := {v : V | v ∈ R 0} ∪ {v : V | v ∈ R 1} ∪ {v : V | v ∈ R 2}
  let Ff : Set V := {x : V | x ∈ f}
  intro hfkb₂
  have ha₁att : a₁ ∈ attachments G Ff K :=
    ⟨by simp [K, R], f[0]'hfpos, List.getElem_mem hfpos, ha₁f₁⟩
  have hb₂att : b₂ ∈ attachments G Ff K :=
    ⟨by simp [K, R], f[f.length - 1]'hlast, List.getElem_mem hlast, hfkb₂.symm⟩
  have hnonlocal : ¬ LocalForPrism aa bb (R 0) (R 1) (R 2) (attachments G Ff K) :=
    diagonal_attachments_not_local hprism ha₁att hb₂att
  have hnoR2 : ∀ v ∈ attachments G Ff K, v ∉ R 2 := by
    rintro v ⟨-, x, hx, hvx⟩ hvR
    have hvR' : v = c ∨ v = d := by simpa [R] using hvR
    rcases hvR' with rfl | rfl
    · exact hCD (Or.inl hcC) hx hvx
    · exact hCD (Or.inr hdD) hx hvx
  have hjump := legal_jump_of_odd_first_rung G hG aa bb R K Ff hprism rfl hfK
    (connectedSet_setOf_mem_of_isPathList hcfg.path) (by simp [R, pathLength]) hnonlocal hnoR2
  have ha₂att : a₂ ∈ attachments G Ff K := by rw [hjump.2]; simp [aa, bb]
  have hb₁att : b₁ ∈ attachments G Ff K := by rw [hjump.2]; simp [aa, bb]
  obtain ⟨-, xa, hxa, ha₂xa⟩ := ha₂att
  obtain ⟨ia, hia, rfl⟩ := List.mem_iff_getElem.mp hxa
  obtain ⟨-, xb, hxb, hb₁xb⟩ := hb₁att
  obtain ⟨ib, hib, rfl⟩ := List.mem_iff_getElem.mp hxb
  have ha₂b₁ : ¬ G.Adj a₂ b₁ := fun h => n13 h.symm
  rcases attachment_indices_span hcfg ha₂A hb₁B ha₂b₁ hia hib ha₂xa hb₁xb with hor | hor
  · have ha₂f₁ : G.Adj a₂ (f[0]'hfpos) :=
      (getElem_eq_iff hfnd hia hfpos).mpr hor.1 ▸ ha₂xa
    have hb₁fk : G.Adj b₁ (f[f.length - 1]'hlast) :=
      (getElem_eq_iff hfnd hib hlast).mpr hor.2 ▸ hb₁xb
    exact ha₂notA' ⟨ha₂A, ha₂f₁, b₁, hb₁B, ha₂b₁, hb₁fk⟩
  · have hb₁f₁ : G.Adj b₁ (f[0]'hfpos) :=
      (getElem_eq_iff hfnd hib hfpos).mpr hor.1 ▸ hb₁xb
    have ha₂fk : G.Adj a₂ (f[f.length - 1]'hlast) :=
      (getElem_eq_iff hfnd hia hlast).mpr hor.2 ▸ ha₂xa
    have hb₁only : ∀ (i : ℕ) (hi : i < f.length), G.Adj b₁ (f[i]'hi) → i = 0 := by
      intro i hi hbi
      rcases attachment_indices_span hcfg ha₂A hb₁B ha₂b₁ hlast hi ha₂fk hbi with h | h
      · omega
      · exact h.1
    have ha₂only : ∀ (i : ℕ) (hi : i < f.length), G.Adj a₂ (f[i]'hi) → i = f.length - 1 := by
      intro i hi hai
      rcases attachment_indices_span hcfg ha₂A hb₁B ha₂b₁ hi hfpos hai hb₁f₁ with h | h
      · omega
      · exact h.2
    have hb₂only : ∀ (i : ℕ) (hi : i < f.length), G.Adj b₂ (f[i]'hi) → i = f.length - 1 := by
      intro i hi hbi
      rcases attachment_indices_span hcfg ha₁A hb₂B n02 hfpos hi ha₁f₁ hbi with h | h
      · exact h.2
      · omega
    have hno : ∀ x ∈ f, ∀ k ∈ K, G.Adj x k →
        (x = f[0]'hfpos ∧ (k = a₁ ∨ k = b₁)) ∨
        (x = f[f.length - 1]'hlast ∧ (k = a₂ ∨ k = b₂)) := by
      intro x hx k hk hxk
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
      rcases hk with (hk0 | hk1) | hk2
      · rcases (by simpa [R] using hk0 : k = a₁ ∨ k = b₁) with rfl | rfl
        · exact Or.inl ⟨(getElem_eq_iff hfnd hi hfpos).mpr (ha₁only i hi hxk.symm), Or.inl rfl⟩
        · exact Or.inl ⟨(getElem_eq_iff hfnd hi hfpos).mpr (hb₁only i hi hxk.symm), Or.inr rfl⟩
      · rcases (by simpa [R] using hk1 : k = a₂ ∨ k = b₂) with rfl | rfl
        · exact Or.inr ⟨(getElem_eq_iff hfnd hi hlast).mpr (ha₂only i hi hxk.symm), Or.inl rfl⟩
        · exact Or.inr ⟨(getElem_eq_iff hfnd hi hlast).mpr (hb₂only i hi hxk.symm), Or.inr rfl⟩
      · rcases (by simpa [R] using hk2 : k = c ∨ k = d) with rfl | rfl
        · exact (hCD (Or.inl hcC) (List.getElem_mem hi) hxk.symm).elim
        · exact (hCD (Or.inr hdD) (List.getElem_mem hi) hxk.symm).elim
    obtain ⟨n, H, K', hsub, ⟨φ⟩⟩ := appears_k4_of_prism_path G hBerge aa bb R K f
      (f[0]'hfpos) (f[f.length - 1]'hlast) a₁ b₁ a₂ b₂ hprism rfl
      (isPathFrom_self hcfg.path hfpos) hfK (by simp [R]) (by simp [R]) e01
      ha₁f₁.symm hb₁f₁.symm (by simp [R]) (by simp [R]) e23.symm ha₂fk.symm hfkb₂ hno
    exact (hNoK4Sub n H hsub).1 ⟨K', ⟨φ.symm⟩⟩

omit [Fintype V] [DecidableEq V] in
/-- Adjacency between the extended path `a₁ :: (f ++ [b])` and a pair `[x, y]` whose vertices have
no neighbours on `f` and only endpoint adjacencies to `a₁` and `b`. -/
private theorem adj_ext_path_pair_iff {G : SimpleGraph V} {f : List V} {a₁ b x y : V}
    (ha₁_notf : a₁ ∉ f) (hb_notf : b ∉ f) (ha₁b : a₁ ≠ b) (hxy : x ≠ y)
    (ha₁x : G.Adj a₁ x) (ha₁y : ¬ G.Adj a₁ y) (hbx : ¬ G.Adj b x) (hby : G.Adj b y)
    (hxnoF : ∀ u ∈ f, ¬ G.Adj x u) (hynoF : ∀ u ∈ f, ¬ G.Adj y u) :
    ∀ u ∈ a₁ :: (f ++ [b]), ∀ v ∈ [x, y],
      (G.Adj u v ↔ (u = a₁ ∧ v = x) ∨ (u = b ∧ v = y)) := by
  intro u hu v hv
  simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hu hv
  rcases hu with rfl | huf | rfl <;> rcases hv with rfl | rfl
  · exact ⟨fun _ => Or.inl ⟨rfl, rfl⟩, fun _ => ha₁x⟩
  · exact ⟨fun h => (ha₁y h).elim,
      by rintro (⟨-, h⟩ | ⟨h, -⟩); exacts [(hxy h.symm).elim, (ha₁b h).elim]⟩
  · exact ⟨fun h => (hxnoF u huf h.symm).elim,
      by rintro (⟨rfl, -⟩ | ⟨rfl, -⟩); exacts [(ha₁_notf huf).elim, (hb_notf huf).elim]⟩
  · exact ⟨fun h => (hynoF u huf h.symm).elim,
      by rintro (⟨rfl, -⟩ | ⟨rfl, -⟩); exacts [(ha₁_notf huf).elim, (hb_notf huf).elim]⟩
  · exact ⟨fun h => (hbx h).elim,
      by rintro (⟨h, -⟩ | ⟨-, h⟩); exacts [(ha₁b h.symm).elim, (hxy h).elim]⟩
  · exact ⟨fun _ => Or.inr ⟨rfl, rfl⟩, fun _ => hby⟩

omit [DecidableEq V] [Fintype V] in
/-- If `a₂` does not attach to `F' = V(f) ∪ {b}` while `b₂` attaches only via `b`, then
`a₁ :: (f ++ [b])`, `[a₂, b₂]`, and `[c, d]` form a long prism, contradicting `InF5 G`. -/
private theorem false_of_only_b2_attaches (G : SimpleGraph V) (hG : InF5 G)
    (A B C D F : Set V) (hcube : IsCube G A B C D)
    {f : List V} {a₀ b₀ a₁ b₁ b₂ a₂ b c d : V}
    (hcfg : ABPathConfig G A B C D F f a₀ b₀)
    (hCD : G.IsAntiCompleteBetween (C ∪ D) {z : V | z ∈ f})
    (hsq : IsSquare G A B a₁ b₁ b₂ a₂) (hbB : b ∈ B) (hcC : c ∈ C) (hdD : d ∈ D)
    (hcd : G.Adj c d) (hq : IsPathFrom G (a₁ :: (f ++ [b])) a₁ b)
    (hb₂b : G.Adj b₂ b) (hb₂noF : ∀ x ∈ f, ¬ G.Adj b₂ x)
    (ha₂noF : ∀ x ∈ f, ¬ G.Adj a₂ x) (ha₂b : ¬ G.Adj a₂ b) : False := by
  obtain ⟨⟨⟨dAB, -, dAD, dBC, -, dCD⟩, -⟩, ⟨cAC, cBD, aAD, aBC⟩, -, -⟩ := id hcube
  obtain ⟨-, ha₁A, ha₂A, -, hb₂B⟩ := id hsq
  obtain ⟨-, -, e23, e30, n02, -, -, ne02, -, -, -, ne23⟩ := square_adj hsq
  have ha₁_notf : a₁ ∉ f := fun h => hcfg.outside a₁ h (Or.inl (Or.inl (Or.inl ha₁A)))
  have hb_notf : b ∉ f := fun h => hcfg.outside b h (Or.inl (Or.inl (Or.inr hbB)))
  have ha₁ne_b : a₁ ≠ b := fun h => Set.disjoint_left.mp dAB ha₁A (h ▸ hbB)
  have hcne_d : c ≠ d := fun h => Set.disjoint_left.mp dCD hcC (h ▸ hdD)
  have hqcross2 := adj_ext_path_pair_iff ha₁_notf hb_notf ha₁ne_b ne23.symm e30.symm n02
    (fun h => ha₂b h.symm) hb₂b.symm ha₂noF hb₂noF
  have hqcross3 := adj_ext_path_pair_iff ha₁_notf hb_notf ha₁ne_b hcne_d (cAC ha₁A hcC)
    (aAD ha₁A hdD) (aBC hbB hcC) (cBD hbB hdD)
    (fun u hu => hCD (Or.inl hcC) hu) (fun u hu => hCD (Or.inr hdD) hu)
  have hlongPrism : FormPrism G ![a₁, a₂, c] ![b, b₂, d]
      (a₁ :: (f ++ [b])) [a₂, b₂] [c, d] :=
    formPrism_of_triangles_and_paths e30.symm (cAC ha₁A hcC) (cAC ha₂A hcC) hb₂b.symm
      (cBD hbB hdD) (cBD hb₂B hdD) ha₁ne_b ne02
      (fun h => Set.disjoint_left.mp dAD ha₁A (h ▸ hdD))
      (fun h => Set.disjoint_left.mp dAB ha₂A (h ▸ hbB)) ne23.symm
      (fun h => Set.disjoint_left.mp dAD ha₂A (h ▸ hdD))
      (fun h => Set.disjoint_left.mp dBC (h ▸ hbB) hcC)
      (fun h => Set.disjoint_left.mp dBC (h ▸ hb₂B) hcC) hcne_d
      hq ⟨isPathList_pair e23.symm, rfl, rfl⟩ ⟨isPathList_pair hcd, rfl, rfl⟩
      hqcross2 hqcross3 (cube_pair_cd_adj_iff hcube ha₂A hb₂B hcC hdD)
  exact hG.2.1 ⟨_, _, a₁ :: (f ++ [b]), [a₂, b₂], [c, d], hlongPrism, Or.inl (by
    simp only [pathLength, List.length_cons, List.length_append]
    have := hcfg.len
    omega)⟩

omit [Fintype V] [DecidableEq V] in
/-- Once `a₂` has a neighbour on `f` and `b₂` has none, `b₁` has no neighbour on `f`. -/
private theorem not_adj_b1_of_mem_path {G : SimpleGraph V} (hBerge : IsBerge G)
    {A B C D F : Set V} {f : List V} {a₀ b₀ a₁ b₁ b₂ a₂ : V}
    (hcfg : ABPathConfig G A B C D F f a₀ b₀)
    (hsq : IsSquare G A B a₁ b₁ b₂ a₂)
    (hfpos : 0 < f.length) (hlast : f.length - 1 < f.length) (hfeven : Even f.length)
    (ha₂F : ∃ y ∈ f, G.Adj a₂ y) (hb₂noF : ∀ z ∈ f, ¬ G.Adj b₂ z)
    (ha₂notA' : ¬ (a₂ ∈ A ∧ G.Adj a₂ (f[0]'hfpos) ∧
      ∃ y ∈ B, ¬ G.Adj a₂ y ∧ G.Adj y (f[f.length - 1]'hlast))) :
    ∀ x ∈ f, ¬ G.Adj b₁ x := by
  obtain ⟨-, -, ha₂A, hb₁B, hb₂B⟩ := id hsq
  obtain ⟨-, e12, e23, -, -, n13, -, -, -, -, ne13, -⟩ := square_adj hsq
  have hfnd : f.Nodup := path_nodup hcfg.path
  intro x hx hb₁x
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hx
  obtain ⟨y, hy, ha₂y⟩ := ha₂F
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hy
  have ha₂b₁ : ¬ G.Adj a₂ b₁ := fun h => n13 h.symm
  rcases attachment_indices_span hcfg ha₂A hb₁B ha₂b₁ hi hj ha₂y hb₁x with h | h
  · have ha₂f₁ : G.Adj a₂ (f[0]'hfpos) :=
      (getElem_eq_iff hfnd hi hfpos).mpr h.1 ▸ ha₂y
    have hb₁fk : G.Adj b₁ (f[f.length - 1]'hlast) :=
      (getElem_eq_iff hfnd hj hlast).mpr h.2 ▸ hb₁x
    exact ha₂notA' ⟨ha₂A, ha₂f₁, b₁, hb₁B, ha₂b₁, hb₁fk⟩
  · have hb₁f₁ : G.Adj b₁ (f[0]'hfpos) :=
      (getElem_eq_iff hfnd hj hfpos).mpr h.1 ▸ hb₁x
    have ha₂fk : G.Adj a₂ (f[f.length - 1]'hlast) :=
      (getElem_eq_iff hfnd hi hlast).mpr h.2 ▸ ha₂y
    have hb₁other : ∀ z ∈ f, z ≠ f[0]'hfpos → ¬ G.Adj b₁ z := by
      intro z hz hz1 hbz
      obtain ⟨t, ht, rfl⟩ := List.mem_iff_getElem.mp hz
      rcases attachment_indices_span hcfg ha₂A hb₁B ha₂b₁ hlast ht ha₂fk hbz with r | r
      · have := hcfg.len
        omega
      · exact hz1 ((getElem_eq_iff hfnd ht hfpos).mpr r.1)
    have ha₂other : ∀ z ∈ f, z ≠ f[f.length - 1]'hlast → ¬ G.Adj a₂ z := by
      intro z hz hzk haz
      obtain ⟨t, ht, rfl⟩ := List.mem_iff_getElem.mp hz
      rcases attachment_indices_span hcfg ha₂A hb₁B ha₂b₁ ht hfpos haz hb₁f₁ with r | r
      · have := hcfg.len
        omega
      · exact hzk ((getElem_eq_iff hfnd ht hlast).mpr r.2)
    have hp : IsPathFrom G (b₁ :: (f ++ [a₂])) b₁ a₂ :=
      isPathFrom_cons_concat (isPathFrom_self hcfg.path hfpos) hb₁f₁ ha₂fk n13 ne13
        (fun hm => hcfg.outside b₁ hm (Or.inl (Or.inl (Or.inr hb₁B))))
        (fun hm => hcfg.outside a₂ hm (Or.inl (Or.inl (Or.inl ha₂A))))
        hb₁other ha₂other
    exact even_extension_cannot_close hBerge hcfg.len hfeven hp e12.symm e23
      (fun hm => hcfg.outside b₂ hm (Or.inl (Or.inl (Or.inr hb₂B)))) hb₂noF

omit [DecidableEq V] [Fintype V] in
/-- Either `a₂` or `b₂` attaches to `f ∪ {b}`, since otherwise `f ∪ {b}` jumps from `a₁` to `d`
missing `[a₂, b₂]` and forces an attachment on `c`. -/
private lemma a2_or_b2_attaches_to_path_union [Finite V] {G : SimpleGraph V} {B C D : Set V}
    {f : List V} {a₁ b₁ b₂ a₂ b c d : V}
    (hG : InF5 G) (aBC : G.IsAntiCompleteBetween B C) (cBD : G.IsCompleteBetween B D)
    (hCD : G.IsAntiCompleteBetween (C ∪ D) {z : V | z ∈ f})
    (hbB : b ∈ B) (hcC : c ∈ C) (hdD : d ∈ D)
    (hfpos : 0 < f.length) (hlast : f.length - 1 < f.length)
    (hpath : IsPathList G f) (ha₁f₁ : G.Adj a₁ (f[0]'hfpos))
    (hbfk : G.Adj b (f[f.length - 1]'hlast))
    (hprism : FormPrism G ![a₁, a₂, c] ![b₁, b₂, d] [a₁, b₁] [a₂, b₂] [c, d])
    (hF'K : ({x : V | x ∈ f} ∪ {b}) ⊆
      ({v : V | v ∈ [a₁, b₁]} ∪ {v : V | v ∈ [a₂, b₂]} ∪ {v : V | v ∈ [c, d]})ᶜ) :
    a₂ ∈ attachments G ({x : V | x ∈ f} ∪ {b})
        ({v : V | v ∈ [a₁, b₁]} ∪ {v : V | v ∈ [a₂, b₂]} ∪ {v : V | v ∈ [c, d]}) ∨
      b₂ ∈ attachments G ({x : V | x ∈ f} ∪ {b})
        ({v : V | v ∈ [a₁, b₁]} ∪ {v : V | v ∈ [a₂, b₂]} ∪ {v : V | v ∈ [c, d]}) := by
  have := Fintype.ofFinite V
  let F' : Set V := {x : V | x ∈ f} ∪ {b}
  let K : Set V := {v : V | v ∈ [a₁, b₁]} ∪ {v : V | v ∈ [a₂, b₂]} ∪ {v : V | v ∈ [c, d]}
  have hF'conn : ConnectedSet G F' :=
    connectedSet_union_singleton (connectedSet_setOf_mem_of_isPathList hpath)
      ⟨f[f.length - 1]'hlast, List.getElem_mem hlast, hbfk⟩
  have ha₁attF' : a₁ ∈ attachments G F' K :=
    ⟨by simp [K], f[0]'hfpos, Or.inl (List.getElem_mem hfpos), ha₁f₁⟩
  have hdattF' : d ∈ attachments G F' K := ⟨by simp [K], b, Or.inr rfl, (cBD hbB hdD).symm⟩
  by_contra hnone
  push Not at hnone
  let σ : Equiv.Perm (Fin 3) := Equiv.swap (1 : Fin 3) 2
  have hs0 : σ 0 = 0 := by decide
  have hs1 : σ 1 = 2 := by decide
  have hs2 : σ 2 = 1 := by decide
  have hjump := legal_jump_of_perm G hG ![a₁, a₂, c] ![b₁, b₂, d]
    ![[a₁, b₁], [a₂, b₂], [c, d]] K F' hprism rfl σ hF'K hF'conn
    (by simp [hs0, pathLength]) (by simpa [hs0] using ha₁attF') (by simpa [hs1] using hdattF')
    (by
      intro v hv hvR
      rcases (by simpa [hs2] using hvR : v = a₂ ∨ v = b₂) with rfl | rfl
      exacts [hnone.1 hv, hnone.2 hv])
  have hcatt : c ∈ attachments G F' K := by rw [hjump.2]; simp [hs1]
  obtain ⟨-, x, hx | hx, hcx⟩ := hcatt
  · exact hCD (Or.inl hcC) hx hcx
  · rw [Set.mem_singleton_iff] at hx; subst x; exact aBC hbB hcC hcx.symm

omit [DecidableEq V] [Fintype V] in
/-- Deduce `a₂` has a neighbour on `f`, `b₂` has none, and `a₂` is adjacent to `b`. -/
private lemma a2_adj_b_and_f [Finite V] {G : SimpleGraph V} {A B C D F : Set V}
    {f : List V} {a₀ b₀ a₁ b₁ b₂ a₂ b c d : V}
    (hG : InF5 G) (hcube : IsCube G A B C D) (hcfg : ABPathConfig G A B C D F f a₀ b₀)
    (hCD : G.IsAntiCompleteBetween (C ∪ D) {z : V | z ∈ f}) (hsq : IsSquare G A B a₁ b₁ b₂ a₂)
    (hbB : b ∈ B) (hcC : c ∈ C) (hdD : d ∈ D) (hcd : G.Adj c d)
    (hfpos : 0 < f.length) (hlast : f.length - 1 < f.length)
    (ha₁f₁ : G.Adj a₁ (f[0]'hfpos)) (hbfk : G.Adj b (f[f.length - 1]'hlast))
    (hq : IsPathFrom G (a₁ :: (f ++ [b])) a₁ b) (hfeven : Even f.length)
    (hnotfkb₂ : ¬ G.Adj (f[f.length - 1]'hlast) b₂)
    (ha₂notA' : a₂ ∉ {x : V | x ∈ A ∧ G.Adj x (f[0]'hfpos) ∧
      ∃ y ∈ B, ¬ G.Adj x y ∧ G.Adj y (f[f.length - 1]'hlast)})
    (ha₂_or_b₂ : a₂ ∈ attachments G ({x : V | x ∈ f} ∪ {b})
        ({v : V | v ∈ [a₁, b₁]} ∪ {v : V | v ∈ [a₂, b₂]} ∪ {v : V | v ∈ [c, d]}) ∨
      b₂ ∈ attachments G ({x : V | x ∈ f} ∪ {b})
        ({v : V | v ∈ [a₁, b₁]} ∪ {v : V | v ∈ [a₂, b₂]} ∪ {v : V | v ∈ [c, d]})) :
    (∀ x ∈ f, ¬ G.Adj b₂ x) ∧ (∃ x ∈ f, G.Adj a₂ x) ∧ G.Adj a₂ b := by
  have := Fintype.ofFinite V
  obtain ⟨⟨⟨hBerge, -⟩, -⟩, -⟩ := id hG
  obtain ⟨-, ha₁A, ha₂A, -, hb₂B⟩ := id hsq
  obtain ⟨-, -, -, e30, n02, -⟩ := square_adj hsq
  have hfnd : f.Nodup := path_nodup hcfg.path
  have hb₂noF : ∀ x ∈ f, ¬ G.Adj b₂ x := by
    intro x hx hb₂x
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
    rcases attachment_indices_span hcfg ha₁A hb₂B n02 hfpos hi ha₁f₁ hb₂x with h | h
    · exact hnotfkb₂ (((getElem_eq_iff hfnd hi hlast).mpr h.2) ▸ hb₂x.symm)
    · have := hcfg.len; omega
  have ha₂attF' : a₂ ∈ attachments G ({x : V | x ∈ f} ∪ {b})
      ({v : V | v ∈ [a₁, b₁]} ∪ {v : V | v ∈ [a₂, b₂]} ∪ {v : V | v ∈ [c, d]}) := by
    rcases ha₂_or_b₂ with h | ⟨-, x, hx | hx, hb₂x⟩
    · exact h
    · exact (hb₂noF x hx hb₂x).elim
    · rw [Set.mem_singleton_iff] at hx; subst x
      by_contra ha₂att
      have ha₂noF' : ∀ u ∈ ({x : V | x ∈ f} ∪ {b} : Set V), ¬ G.Adj a₂ u :=
        fun u hu h => ha₂att ⟨by simp, u, hu, h⟩
      exact false_of_only_b2_attaches G hG A B C D F hcube hcfg hCD hsq hbB hcC hdD
        hcd hq hb₂x hb₂noF (fun u hu => ha₂noF' u (Or.inl hu)) (ha₂noF' b (Or.inr rfl))
  have ha₂F : ∃ x ∈ f, G.Adj a₂ x := by
    obtain ⟨-, x, hx | hx, ha₂x⟩ := ha₂attF'
    · exact ⟨x, hx, ha₂x⟩
    · rw [Set.mem_singleton_iff] at hx; subst x
      by_contra hnone
      exact even_extension_cannot_close hBerge hcfg.len hfeven hq e30 ha₂x
        (fun hm => hcfg.outside a₂ hm (Or.inl (Or.inl (Or.inl ha₂A))))
        (fun u hu hau => hnone ⟨u, hu, hau⟩)
  have ha₂b : G.Adj a₂ b := by
    by_contra ha₂b
    obtain ⟨x, hx, ha₂x⟩ := ha₂F
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
    rcases attachment_indices_span hcfg ha₂A hbB ha₂b hi hlast ha₂x hbfk with h | h
    · exact ha₂notA' ⟨ha₂A, ((getElem_eq_iff hfnd hi hfpos).mpr h.1) ▸ ha₂x, b, hbB, ha₂b, hbfk⟩
    · have := hcfg.len; omega
  exact ⟨hb₂noF, ha₂F, ha₂b⟩

omit [DecidableEq V] [Fintype V] in
/-- A singleton `{b}` off the prism cannot attach to `a₂` and `d` while avoiding `[a₁, b₁]`. -/
private lemma false_of_singleton_jump [Finite V] {G : SimpleGraph V}
    {a₁ b₁ b₂ a₂ b c d : V} (hG : InF5 G)
    (hprism : FormPrism G ![a₁, a₂, c] ![b₁, b₂, d] [a₁, b₁] [a₂, b₂] [c, d])
    (hbK : b ∈ ({v : V | v ∈ [a₁, b₁]} ∪ {v : V | v ∈ [a₂, b₂]} ∪ {v : V | v ∈ [c, d]})ᶜ)
    (ha₂b : G.Adj a₂ b) (hdb : G.Adj d b) (ha₁b : ¬ G.Adj a₁ b) (hb₁b : ¬ G.Adj b₁ b) : False := by
  have := Fintype.ofFinite V
  let Fb : Set V := {b}
  let K : Set V := {v : V | v ∈ [a₁, b₁]} ∪ {v : V | v ∈ [a₂, b₂]} ∪ {v : V | v ∈ [c, d]}
  have hFbconn : ConnectedSet G Fb := fun x y =>
    (Subtype.ext (x.2.trans y.2.symm)) ▸ SimpleGraph.Reachable.refl x
  have hFbK : Fb ⊆ Kᶜ := fun _ hx => (Set.mem_singleton_iff.mp hx) ▸ hbK
  let σ : Equiv.Perm (Fin 3) :=
    { toFun := ![(1 : Fin 3), (2 : Fin 3), (0 : Fin 3)]
      invFun := ![(2 : Fin 3), (0 : Fin 3), (1 : Fin 3)]
      left_inv := by intro i; fin_cases i <;> rfl
      right_inv := by intro i; fin_cases i <;> rfl }
  have hjump := legal_jump_of_perm G hG ![a₁, a₂, c] ![b₁, b₂, d]
    ![[a₁, b₁], [a₂, b₂], [c, d]] K Fb hprism rfl σ hFbK hFbconn
    (by simp [σ, pathLength]) ⟨by simp [σ, K], b, rfl, ha₂b⟩ ⟨by simp [σ, K], b, rfl, hdb⟩
    (by
      rintro v ⟨-, x, hx, hvx⟩ hvR
      rw [Set.mem_singleton_iff] at hx; subst x
      rcases (by simpa [σ] using hvR : v = a₁ ∨ v = b₁) with rfl | rfl
      exacts [ha₁b hvx, hb₁b hvx])
  obtain ⟨x, hx, y, hy, hxy⟩ := hjump.1
  exact hxy ((Set.mem_singleton_iff.mp hx).trans (Set.mem_singleton_iff.mp hy).symm)

omit [DecidableEq V] [Fintype V] in
/-- Let `(A, B, C, D)` be a maximal cube in a graph in `F₅`, let `f` be a shortest path as recorded
by `ABPathConfig`, and suppose `C ∪ D` is anticomplete to `f`. If some vertex of `A` is not adjacent
to the first vertex of `f`, or has no nonneighbour in `B` adjacent to the last vertex of `f`, then
we get a contradiction. -/
theorem false_of_A_side_not_full [Finite V] (G : SimpleGraph V) (hG : InF5 G)
    (A B C D F : Set V) (hcube : MaximalCube G A B C D)
    {f : List V} {a₀ b₀ : V} (hcfg : ABPathConfig G A B C D F f a₀ b₀)
    (hCD : G.IsAntiCompleteBetween (C ∪ D) {z : V | z ∈ f})
    (hAnonfull : ∃ x ∈ A,
      ¬ (G.Adj x (f[0]'(by have := hcfg.len; omega)) ∧
        ∃ y ∈ B, ¬ G.Adj x y ∧
          G.Adj y (f[f.length - 1]'(by have := hcfg.len; omega)))) : False := by
  have := Fintype.ofFinite V
  classical
  obtain ⟨⟨⟨hBerge, -⟩, -⟩, -⟩ := id hG
  obtain ⟨⟨⟨dAB, -, -, dBC, dBD, dCD⟩, -, -, -, nD⟩, ⟨-, cBD, -, aBC⟩, sAB, sCD⟩ := hcube.1
  have hfpos : 0 < f.length := by have := hcfg.len; omega
  have hlast : f.length - 1 < f.length := by omega
  let f₁ : V := f[0]'hfpos
  let fk : V := f[f.length - 1]'hlast
  let A' : Set V := {x : V | x ∈ A ∧ G.Adj x f₁ ∧ ∃ y ∈ B, ¬ G.Adj x y ∧ G.Adj y fk}
  obtain ⟨aout, haoutA, haout⟩ := hAnonfull
  obtain ⟨a₁, b₁, b₂, a₂, hsq, ⟨-, ha₁f₁, b, hbB, ha₁b, hbfk⟩, ha₂notA'⟩ :=
    exists_square_cross_left sAB A'
      ⟨a₀, hcfg.memA, hcfg.memA, (hcfg.adjA 0 hfpos).2 rfl, b₀, hcfg.memB, hcfg.nonadj,
        (hcfg.adjB (f.length - 1) hlast).2 rfl⟩
      ⟨aout, haoutA, fun h => haout ⟨h.2.1, h.2.2⟩⟩
  obtain ⟨-, ha₁A, ha₂A, hb₁B, hb₂B⟩ := id hsq
  obtain ⟨e01, -, -, -, -, -⟩ := square_adj hsq
  obtain ⟨d, hdD⟩ := nD
  obtain ⟨c, hcC, hcd⟩ := exists_adj_of_mem_right dCD sCD hdD
  have hq : IsPathFrom G (a₁ :: (f ++ [b])) a₁ b :=
    full_path_of_end_attachments dAB hcfg ha₁A hbB ha₁b ha₁f₁ hbfk
  have hfeven : Even f.length :=
    even_length_of_end_attachments hBerge hcube.1 hcfg ha₁A hbB ha₁b ha₁f₁ hbfk
      (fun c' hc' x hx => hCD (Or.inl hc') hx) (fun d' hd' x hx => hCD (Or.inr hd') hx)
  let K : Set V := {v : V | v ∈ [a₁, b₁]} ∪ {v : V | v ∈ [a₂, b₂]} ∪ {v : V | v ∈ [c, d]}
  have hprism : FormPrism G ![a₁, a₂, c] ![b₁, b₂, d] [a₁, b₁] [a₂, b₂] [c, d] :=
    formPrism_of_square_and_cd hcube.1 hsq hcC hdD hcd
  have hfK : ∀ x ∈ f, x ∈ Kᶜ := by
    intro x hx hxK
    have hout := hcfg.outside x hx
    rcases hxK with (hx0 | hx1) | hx2
    · rcases (by simpa using hx0 : x = a₁ ∨ x = b₁) with rfl | rfl
      · exact hout (Or.inl (Or.inl (Or.inl ha₁A)))
      · exact hout (Or.inl (Or.inl (Or.inr hb₁B)))
    · rcases (by simpa using hx1 : x = a₂ ∨ x = b₂) with rfl | rfl
      · exact hout (Or.inl (Or.inl (Or.inl ha₂A)))
      · exact hout (Or.inl (Or.inl (Or.inr hb₂B)))
    · rcases (by simpa using hx2 : x = c ∨ x = d) with rfl | rfl
      · exact hout (Or.inl (Or.inr hcC))
      · exact hout (Or.inr hdD)
  have ha₁only : ∀ (i : ℕ) (hi : i < f.length), G.Adj a₁ (f[i]'hi) → i = 0 := fun i hi hai => by
    rcases attachment_indices_span hcfg ha₁A hbB ha₁b hi hlast hai hbfk with h | h
    · exact h.1
    · omega
  have hnotfkb₂ : ¬ G.Adj fk b₂ :=
    not_adj_last_b2 G hG A B C D F hcfg hCD hsq hcC hdD hfpos hlast ha₁f₁ ha₁only
      ha₂notA' hprism hfK
  have hbK : b ∈ Kᶜ := by
    rintro ((hb0 | hb1) | hb2)
    · rcases (by simpa using hb0 : b = a₁ ∨ b = b₁) with rfl | rfl
      · exact Set.disjoint_left.mp dAB ha₁A hbB
      · exact ha₁b e01
    · rcases (by simpa using hb1 : b = a₂ ∨ b = b₂) with rfl | rfl
      · exact Set.disjoint_left.mp dAB ha₂A hbB
      · exact hnotfkb₂ hbfk.symm
    · rcases (by simpa using hb2 : b = c ∨ b = d) with rfl | rfl
      · exact Set.disjoint_left.mp dBC hbB hcC
      · exact Set.disjoint_left.mp dBD hbB hdD
  have hF'K : ({x : V | x ∈ f} ∪ {b}) ⊆ Kᶜ := fun x hx => by
    rcases hx with hx | rfl
    · exact hfK x hx
    · exact hbK
  have ha₂_or_b₂ := a2_or_b2_attaches_to_path_union hG aBC cBD hCD hbB hcC hdD hfpos hlast
    hcfg.path ha₁f₁ hbfk hprism hF'K
  obtain ⟨hb₂noF, ha₂F, ha₂b⟩ := a2_adj_b_and_f hG hcube.1 hcfg hCD hsq hbB hcC hdD hcd
    hfpos hlast ha₁f₁ hbfk hq hfeven hnotfkb₂ ha₂notA' ha₂_or_b₂
  have hb₁noF : ∀ x ∈ f, ¬ G.Adj b₁ x :=
    not_adj_b1_of_mem_path hBerge hcfg hsq hfpos hlast hfeven ha₂F hb₂noF ha₂notA'
  have hb₁b : ¬ G.Adj b₁ b := fun hb₁b =>
    even_extension_cannot_close hBerge hcfg.len hfeven hq e01.symm hb₁b
      (fun hm => hcfg.outside b₁ hm (Or.inl (Or.inl (Or.inr hb₁B)))) hb₁noF
  exact false_of_singleton_jump hG hprism hbK ha₂b (cBD hbB hdD).symm ha₁b hb₁b

end PaperLib.PerfectGraph

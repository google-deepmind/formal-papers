/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.RousselRubio.Defs
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.Defs
import Mathlib.Tactic.TypeStar

/-!
# Linking onto a triangle inside a prism

The proof for paths attached to a prism builds three paths inside the prism several times and
applies the triangle linking lemma. This file gives one constructor for all these cases. It takes
three disjoint regions, one path in each ending at a triangle vertex, and a vertex with a neighbour
on each path.

## Main results

* `canBeLinkedOntoTriangle_of_sectors`: three paths in disjoint regions give a link onto a triangle

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
* F. Roussel, P. Rubio, *About skew partitions in minimal imperfect graphs*, J. Combin. Theory Ser.
  B 83 (2001) 171–190, doi:10.1006/jctb.2001.2044
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] [DecidableEq V] in
private theorem prism_path (G : SimpleGraph V) {a b : Fin 3 → V} {R : Fin 3 → List V}
    (h : FormPrism G a b (R 0) (R 1) (R 2)) (i : Fin 3) :
    IsPathFrom G (R i) (a i) (b i) := by
  obtain ⟨_, _, _, hP0, hP1, hP2, _⟩ := h
  fin_cases i
  exacts [hP0, hP1, hP2]

omit [Fintype V] [DecidableEq V] in
private theorem path_two_le (G : SimpleGraph V) {p : List V} {x y : V}
    (hp : IsPathFrom G p x y) (hxy : x ≠ y) : 2 ≤ p.length := by
  cases p with
  | nil =>
    exact False.elim (hp.1.1 rfl)
  | cons z zs =>
    cases zs with
    | nil =>
      exfalso
      apply hxy
      have hx : z = x := Option.some.inj hp.2.1
      have hy : z = y := Option.some.inj hp.2.2
      exact hx.symm.trans hy
    | cons z' zs =>
      simp only [List.length_cons]
      omega

omit [Fintype V] [DecidableEq V] in
private theorem path_has_neighbor (G : SimpleGraph V) {p : List V}
    (hp : IsPathList G p) (h2 : 2 ≤ p.length) {u : V} (hu : u ∈ p) :
    ∃ w ∈ p, G.Adj u w := by
  obtain ⟨k, hk, hku⟩ := List.getElem_of_mem hu
  by_cases hk1 : k + 1 < p.length
  · refine ⟨p[k + 1]'hk1, List.getElem_mem _, ?_⟩
    rw [← hku]
    exact (hp.2.2 k (k + 1) hk hk1).mpr (Or.inl rfl)
  · have hk0 : 1 ≤ k := by omega
    refine ⟨p[k - 1]'(by omega), List.getElem_mem _, ?_⟩
    rw [← hku, SimpleGraph.adj_comm]
    exact (hp.2.2 (k - 1) k (by omega) hk).mpr (Or.inl (by omega))

omit [Fintype V] [DecidableEq V] in
private theorem flip_cross (G : SimpleGraph V) {P Q : List V} {a₁ a₂ b₁ b₂ : V}
    (hc : ∀ u ∈ P, ∀ w ∈ Q,
      (G.Adj u w ↔ (u = a₁ ∧ w = a₂) ∨ (u = b₁ ∧ w = b₂))) :
    ∀ u ∈ Q, ∀ w ∈ P,
      (G.Adj u w ↔ (u = a₂ ∧ w = a₁) ∨ (u = b₂ ∧ w = b₁)) := by
  intro u hu w hw
  rw [SimpleGraph.adj_comm, hc w hw u hu]
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact Or.inl ⟨h2, h1⟩
    · exact Or.inr ⟨h2, h1⟩
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact Or.inl ⟨h2, h1⟩
    · exact Or.inr ⟨h2, h1⟩

omit [DecidableEq V] [Fintype V] in
private theorem prism_cross (G : SimpleGraph V) {a b : Fin 3 → V} {R : Fin 3 → List V}
    (h : FormPrism G a b (R 0) (R 1) (R 2)) {i j : Fin 3} (hij : i ≠ j) :
    ∀ u ∈ R i, ∀ w ∈ R j,
      (G.Adj u w ↔ (u = a i ∧ w = a j) ∨ (u = b i ∧ w = b j)) := by
  obtain ⟨_, _, _, _, _, _, e01, e02, e12⟩ := h
  fin_cases i <;> fin_cases j
  · exact (hij rfl).elim
  · exact e01
  · exact e02
  · exact flip_cross G e01
  · exact (hij rfl).elim
  · exact e12
  · exact flip_cross G e02
  · exact flip_cross G e12
  · exact (hij rfl).elim

omit [DecidableEq V] [Fintype V] in
private theorem prism_disjoint (G : SimpleGraph V) {a b : Fin 3 → V}
    {R : Fin 3 → List V} (h : FormPrism G a b (R 0) (R 1) (R 2))
    {i j : Fin 3} (hij : i ≠ j) : ∀ u ∈ R i, u ∉ R j := by
  obtain ⟨hAA, hBB, hAB, _⟩ := id h
  intro u hu huj
  obtain ⟨w, hw, hadjw⟩ :=
    path_has_neighbor G (prism_path G h j).1 (path_two_le G (prism_path G h j) (hAB j j)) huj
  obtain ⟨w', hw', hadjw'⟩ :=
    path_has_neighbor G (prism_path G h i).1 (path_two_le G (prism_path G h i) (hAB i i)) hu
  have h1 := (prism_cross G h hij u hu w hw).mp hadjw
  have h2 := (prism_cross G h hij.symm u huj w' hw').mp hadjw'
  rcases h1 with ⟨e1, -⟩ | ⟨e1, -⟩ <;>
    rcases h2 with ⟨e2, -⟩ | ⟨e2, -⟩
  · exact (hAA i j hij).ne (e1.symm.trans e2)
  · exact hAB i j (e1.symm.trans e2)
  · exact hAB j i (e2.symm.trans e1)
  · exact (hBB i j hij).ne (e1.symm.trans e2)

omit [Fintype V] [DecidableEq V] in
/-- **The three paths of a linkage, presented by sectors.**

`p i` is the `i`-th path and `S i` a set of vertices containing it.  Disjointness of the paths
and the uniqueness of the cross edges are inherited from the sectors, so the caller states them
once, at the level of sets. -/
private theorem linkedOntoTriangle_of_sectors (G : SimpleGraph V) (v : V)
    (c : Fin 3 → V) (p : Fin 3 → List V) (S : Fin 3 → Set V)
    (htri : ∀ i j : Fin 3, i ≠ j → G.Adj (c i) (c j))
    (hpath : ∀ i : Fin 3, IsPathList G (p i))
    (hend : ∀ i : Fin 3, (p i).head? = some (c i) ∨ (p i).getLast? = some (c i))
    (hsub : ∀ i : Fin 3, ∀ x ∈ p i, x ∈ S i)
    (hdisj : ∀ i j : Fin 3, i ≠ j → ∀ x ∈ S i, x ∉ S j)
    (hcross : ∀ i j : Fin 3, i ≠ j → ∀ x ∈ S i, ∀ y ∈ S j, G.Adj x y → x = c i ∧ y = c j)
    (hnbr : ∀ i : Fin 3, ∃ x ∈ p i, G.Adj v x) :
    VertexLinkedOntoTriangle G v (c 0) (c 1) (c 2) (p 0) (p 1) (p 2) := by
  refine ⟨⟨hpath 0, hpath 1, hpath 2⟩, ?_, ⟨hend 0, hend 1, hend 2⟩, ?_,
    ⟨hnbr 0, hnbr 1, hnbr 2⟩⟩
  · refine ⟨?_, ?_, ?_⟩
    · intro x hx0 hx1
      exact hdisj 0 1 (by decide) x (hsub 0 x hx0) (hsub 1 x hx1)
    · intro x hx0 hx2
      exact hdisj 0 2 (by decide) x (hsub 0 x hx0) (hsub 2 x hx2)
    · intro x hx1 hx2
      exact hdisj 1 2 (by decide) x (hsub 1 x hx1) (hsub 2 x hx2)
  · refine ⟨?_, ?_, ?_⟩
    · intro x hx y hy
      constructor
      · exact hcross 0 1 (by decide) x (hsub 0 x hx) y (hsub 1 y hy)
      · rintro ⟨rfl, rfl⟩
        exact htri 0 1 (by decide)
    · intro x hx y hy
      constructor
      · exact hcross 0 2 (by decide) x (hsub 0 x hx) y (hsub 2 y hy)
      · rintro ⟨rfl, rfl⟩
        exact htri 0 2 (by decide)
    · intro x hx y hy
      constructor
      · exact hcross 1 2 (by decide) x (hsub 1 x hx) y (hsub 2 y hy)
      · rintro ⟨rfl, rfl⟩
        exact htri 1 2 (by decide)

omit [DecidableEq V] [Fintype V] in
/-- Let `c 0, c 1, c 2` form a triangle, and let `p i` be an induced path ending at `c i` inside a
set `S i`. Suppose the sets are disjoint, the only edges between them join the triangle vertices,
and `v` has a neighbour on each path. Then `v` can be linked onto the triangle. -/
theorem canBeLinkedOntoTriangle_of_sectors [Finite V] (G : SimpleGraph V) (v : V)
    (c : Fin 3 → V) (p : Fin 3 → List V) (S : Fin 3 → Set V)
    (htri : ∀ i j : Fin 3, i ≠ j → G.Adj (c i) (c j))
    (hpath : ∀ i : Fin 3, IsPathList G (p i))
    (hend : ∀ i : Fin 3, (p i).head? = some (c i) ∨ (p i).getLast? = some (c i))
    (hsub : ∀ i : Fin 3, ∀ x ∈ p i, x ∈ S i)
    (hdisj : ∀ i j : Fin 3, i ≠ j → ∀ x ∈ S i, x ∉ S j)
    (hcross : ∀ i j : Fin 3, i ≠ j → ∀ x ∈ S i, ∀ y ∈ S j, G.Adj x y → x = c i ∧ y = c j)
    (hnbr : ∀ i : Fin 3, ∃ x ∈ p i, G.Adj v x) :
    VertexCanBeLinkedOntoTriangle G v (c 0) (c 1) (c 2) := by
  classical
  have := Fintype.ofFinite V
  exact ⟨p 0, p 1, p 2,
    linkedOntoTriangle_of_sectors G v c p S htri hpath hend hsub hdisj hcross hnbr⟩

omit [DecidableEq V] [Fintype V] in
private theorem canBeLinkedOntoTriangle_of_prism_segments [Finite V] (G : SimpleGraph V)
    (a b : Fin 3 → V) (R : Fin 3 → List V) (v : V) (p : Fin 3 → List V)
    (hprism : FormPrism G a b (R 0) (R 1) (R 2))
    (hpath : ∀ i : Fin 3, IsPathList G (p i))
    (hsub : ∀ i : Fin 3, ∀ x ∈ p i, x ∈ R i)
    (hend : ∀ i : Fin 3, (p i).head? = some (a i) ∨ (p i).getLast? = some (a i))
    (hb : ∀ i : Fin 3, b i ∉ p i)
    (hnbr : ∀ i : Fin 3, ∃ x ∈ p i, G.Adj v x) :
    VertexCanBeLinkedOntoTriangle G v (a 0) (a 1) (a 2) := by
  classical
  have := Fintype.ofFinite V
  apply canBeLinkedOntoTriangle_of_sectors G v a p (fun i => {x | x ∈ p i})
  · exact hprism.1
  · exact hpath
  · exact hend
  · intro i x hx
    exact hx
  · intro i j hij x hx hxj
    exact prism_disjoint G hprism hij x (hsub i x hx) (hsub j x hxj)
  · intro i j hij x hx y hy hxy
    rcases (prism_cross G hprism hij x (hsub i x hx) y (hsub j y hy)).mp hxy with ha | hbxy
    · exact ha
    · exact False.elim (hb i (hbxy.1 ▸ hx))
  · exact hnbr

end PaperLib.PerfectGraph

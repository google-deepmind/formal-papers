/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathGlue
import Mathlib.Tactic.TypeStar

/-!
# Hyperprisms

A hyperprism is a family of nine sets `Aᵢ, Bᵢ, Cᵢ` for `i = 0, 1, 2`. Its `i`-th strip is `Sᵢ = Aᵢ ∪
Bᵢ ∪ Cᵢ`, and an `i`-rung is a path from `Aᵢ` to `Bᵢ` with interior in `Cᵢ`. Between different
strips the only edges join `Aᵢ` to `Aⱼ` or `Bᵢ` to `Bⱼ`, and these pairs are complete to each other.
This file gives the basic facts about hyperprisms used in the proof of the theorem on even prisms.
It names the vertex set and the rungs, and shows that in a Berge graph every rung is even and three
rungs, one in each strip, form an even prism.

## Main definitions

* `hyperVerts`: the vertex set of a hyperprism
* `IsRungFrom`: an `i`-rung with named ends

## Main results

* `rung_even`: every rung is even
* `rungs_isEvenPrism`: three rungs form an even prism

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*} {G : SimpleGraph V} {A B C : Fin 3 → Set V}

/-! ### Small utilities -/

private theorem dl {X Y : Set V} (h : Disjoint X Y) {x : V} (hx : x ∈ X) : x ∉ Y :=
  Set.disjoint_left.mp h hx

/-- A path whose two ends are distinct has at least two vertices. -/
theorem two_le_length_of_ends_ne {p : List V} {x y : V} (hp : IsPathFrom G p x y)
    (hxy : x ≠ y) : 2 ≤ p.length := by
  have hpos : 0 < p.length := path_length_pos hp.1
  by_cases h2 : 2 ≤ p.length
  · exact h2
  · exfalso
    obtain ⟨c, rfl⟩ := List.length_eq_one_iff.mp (by omega : p.length = 1)
    have hx : c = x := Option.some.inj hp.2.1
    have hy : c = y := Option.some.inj hp.2.2
    exact hxy (hx.symm.trans hy)

/-! ### `V(H)` -/

/-- The vertex set of a hyperprism: the union of its nine sets. -/
@[expose] def hyperVerts (A B C : Fin 3 → Set V) : Set V :=
  (A 0 ∪ B 0 ∪ C 0) ∪ (A 1 ∪ B 1 ∪ C 1) ∪ (A 2 ∪ B 2 ∪ C 2)

/-- A vertex lies in the hyperprism exactly when it lies in some strip. -/
theorem mem_hyperVerts_iff {x : V} :
    x ∈ hyperVerts A B C ↔ ∃ i : Fin 3, x ∈ A i ∪ B i ∪ C i := by
  constructor
  · rintro ((h | h) | h)
    · exact ⟨0, h⟩
    · exact ⟨1, h⟩
    · exact ⟨2, h⟩
  · rintro ⟨i, hi⟩
    rcases fin3_cases i with rfl | rfl | rfl
    · exact Or.inl (Or.inl hi)
    · exact Or.inl (Or.inr hi)
    · exact Or.inr hi

/-- Each strip lies in the vertex set of the hyperprism. -/
theorem subset_hyperVerts (i : Fin 3) : A i ∪ B i ∪ C i ⊆ hyperVerts A B C :=
  fun _ hx => mem_hyperVerts_iff.mpr ⟨i, hx⟩

/-! ### Projections of `IsHyperprism` -/

/-- In a hyperprism, `Aᵢ` is complete to `Aⱼ` for `i ≠ j`. -/
theorem complete_A (hH : IsHyperprism G A B C) {i j : Fin 3} (hij : i ≠ j) :
    G.IsCompleteBetween (A i) (A j) := by
  obtain ⟨-, -, -, -, -, -, -, hCross, -, -⟩ := hH
  rcases lt_or_gt_of_ne hij with h | h
  · exact (hCross i j h).1
  · intro x hx y hy
    exact ((hCross j i h).1 hy hx).symm

/-- In a hyperprism, `Bᵢ` is complete to `Bⱼ` for `i ≠ j`. -/
theorem complete_B (hH : IsHyperprism G A B C) {i j : Fin 3} (hij : i ≠ j) :
    G.IsCompleteBetween (B i) (B j) := by
  obtain ⟨-, -, -, -, -, -, -, hCross, -, -⟩ := hH
  rcases lt_or_gt_of_ne hij with h | h
  · exact (hCross i j h).2.1
  · intro x hx y hy
    exact ((hCross j i h).2.1 hy hx).symm

/-- In a hyperprism, an edge between the strips `Sᵢ` and `Sⱼ` with `i ≠ j` joins `Aᵢ` to `Aⱼ` or
`Bᵢ` to `Bⱼ`. -/
theorem adj_cross_of_isHyperprism (hH : IsHyperprism G A B C) {i j : Fin 3} (hij : i ≠ j) {u v : V}
    (hu : u ∈ A i ∪ B i ∪ C i) (hv : v ∈ A j ∪ B j ∪ C j) (hadj : G.Adj u v) :
    (u ∈ A i ∧ v ∈ A j) ∨ (u ∈ B i ∧ v ∈ B j) := by
  obtain ⟨-, -, -, -, -, -, -, hCross, -, -⟩ := hH
  rcases lt_or_gt_of_ne hij with h | h
  · exact (hCross i j h).2.2 u hu v hv hadj
  · rcases (hCross j i h).2.2 v hv u hu hadj.symm with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨h2, h1⟩
    · exact Or.inr ⟨h2, h1⟩

/-- Different strips of a hyperprism are disjoint. -/
theorem notMem_strip_of_isHyperprism (hH : IsHyperprism G A B C) {i j : Fin 3} (hij : i ≠ j) {u : V}
    (hu : u ∈ A i ∪ B i ∪ C i) : u ∉ A j ∪ B j ∪ C j := by
  obtain ⟨-, hAB, hAC, hBC, hAA, hBB, hCC, -, -, -⟩ := hH
  intro hj
  rcases hu with (hi | hi) | hi <;> rcases hj with (hj | hj) | hj
  · exact dl (hAA i j hij) hi hj
  · exact dl (hAB i j) hi hj
  · exact dl (hAC i j) hi hj
  · exact dl (hAB j i) hj hi
  · exact dl (hBB i j hij) hi hj
  · exact dl (hBC i j) hi hj
  · exact dl (hAC j i) hj hi
  · exact dl (hBC j i) hj hi
  · exact dl (hCC i j hij) hi hj

/-! ### Rungs with named ends -/

/-- `p` is an `i`-rung of the hyperprism from `x ∈ Aᵢ` to `y ∈ Bᵢ`. -/
@[expose] def IsRungFrom (G : SimpleGraph V) (A B C : Fin 3 → Set V) (i : Fin 3) (p : List V)
    (x y : V) : Prop :=
  x ∈ A i ∧ y ∈ B i ∧ IsPathFrom G p x y ∧ ∀ w ∈ interior p, w ∈ C i

/-- The two ends of a rung are distinct. -/
theorem rung_ends_ne (hH : IsHyperprism G A B C) {i : Fin 3} {p : List V} {x y : V}
    (hp : IsRungFrom G A B C i p x y) : x ≠ y := by
  obtain ⟨-, hAB, -, -, -, -, -, -, -, -⟩ := hH
  obtain ⟨hx, hy, -, -⟩ := hp
  intro h
  exact dl (hAB i i) hx (by rw [h]; exact hy)

/-- A rung has at least two vertices. -/
theorem rung_two_le_length (hH : IsHyperprism G A B C) {i : Fin 3} {p : List V} {x y : V}
    (hp : IsRungFrom G A B C i p x y) : 2 ≤ p.length := by
  obtain ⟨-, -, hpath, -⟩ := id hp
  exact two_le_length_of_ends_ne hpath (rung_ends_ne hH hp)

/-- A rung has length at least one. -/
theorem rung_one_le_pathLength (hH : IsHyperprism G A B C) {i : Fin 3} {p : List V}
    {x y : V} (hp : IsRungFrom G A B C i p x y) : 1 ≤ pathLength p := by
  have := rung_two_le_length hH hp
  simp only [pathLength]
  omega

/-- Every vertex of an `i`-rung lies in `Sᵢ = Aᵢ ∪ Bᵢ ∪ Cᵢ`. -/
theorem rung_mem_S {i : Fin 3} {p : List V} {x y : V}
    (hp : IsRungFrom G A B C i p x y) : ∀ v ∈ p, v ∈ A i ∪ B i ∪ C i := by
  obtain ⟨hx, hy, hpath, hint⟩ := hp
  intro v hv
  by_cases hvx : v = x
  · exact Or.inl (Or.inl (by rw [hvx]; exact hx))
  by_cases hvy : v = y
  · exact Or.inl (Or.inr (by rw [hvy]; exact hy))
  · exact Or.inr (hint v ((mem_interior_iff_of_pathFrom hpath).mpr ⟨hv, hvx, hvy⟩))

/-- Every vertex of a rung lies in the hyperprism. -/
theorem rung_subset_hyperVerts {i : Fin 3} {p : List V} {x y : V}
    (hp : IsRungFrom G A B C i p x y) : ∀ v ∈ p, v ∈ hyperVerts A B C :=
  fun v hv => subset_hyperVerts i (rung_mem_S hp v hv)

/-- A vertex of an `i`-rung that lies in `Aᵢ` is its `A`-end. -/
theorem rung_eq_A (hH : IsHyperprism G A B C) {i : Fin 3} {p : List V} {x y v : V}
    (hp : IsRungFrom G A B C i p x y) (hv : v ∈ p) (hvA : v ∈ A i) : v = x := by
  obtain ⟨-, hAB, hAC, -, -, -, -, -, -, -⟩ := hH
  obtain ⟨_, hy, hpath, hint⟩ := hp
  by_cases hvx : v = x
  · exact hvx
  exfalso
  by_cases hvy : v = y
  · have hvB : v ∈ B i := by rw [hvy]; exact hy
    exact dl (hAB i i) hvA hvB
  · have hmem : v ∈ interior p :=
      (mem_interior_iff_of_pathFrom hpath).mpr ⟨hv, hvx, hvy⟩
    exact dl (hAC i i) hvA (hint v hmem)

/-- A vertex of an `i`-rung that lies in `Bᵢ` is its `B`-end. -/
theorem rung_eq_B (hH : IsHyperprism G A B C) {i : Fin 3} {p : List V} {x y v : V}
    (hp : IsRungFrom G A B C i p x y) (hv : v ∈ p) (hvB : v ∈ B i) : v = y := by
  obtain ⟨-, hAB, -, hBC, -, -, -, -, -, -⟩ := hH
  obtain ⟨hx, _, hpath, hint⟩ := hp
  by_cases hvy : v = y
  · exact hvy
  exfalso
  by_cases hvx : v = x
  · have hvA : v ∈ A i := by rw [hvx]; exact hx
    exact dl (hAB i i) hvA hvB
  · have hmem : v ∈ interior p :=
      (mem_interior_iff_of_pathFrom hpath).mpr ⟨hv, hvx, hvy⟩
    exact dl (hBC i i) hvB (hint v hmem)

/-! ### Two rungs of different indices -/

/-- Rungs with different indices are vertex-disjoint. -/
theorem rung_disj (hH : IsHyperprism G A B C) {i j : Fin 3} (hij : i ≠ j)
    {P Q : List V} {x y z w : V}
    (hP : IsRungFrom G A B C i P x y) (hQ : IsRungFrom G A B C j Q z w) :
    ∀ u ∈ P, u ∉ Q :=
  fun u hu hcon => notMem_strip_of_isHyperprism hH hij (rung_mem_S hP u hu) (rung_mem_S hQ u hcon)

/-- Between two rungs of different indices, the only edges join their `A`-ends or their `B`-ends. -/
private theorem rung_cross (hH : IsHyperprism G A B C) {i j : Fin 3} (hij : i ≠ j)
    {P Q : List V} {x y z w : V}
    (hP : IsRungFrom G A B C i P x y) (hQ : IsRungFrom G A B C j Q z w) :
    ∀ u ∈ P, ∀ v ∈ Q, (G.Adj u v ↔ (u = x ∧ v = z) ∨ (u = y ∧ v = w)) := by
  intro u hu v hv
  constructor
  · intro hadj
    rcases adj_cross_of_isHyperprism hH hij (rung_mem_S hP u hu) (rung_mem_S hQ v hv) hadj with
      ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨rung_eq_A hH hP hu h1, rung_eq_A hH hQ hv h2⟩
    · exact Or.inr ⟨rung_eq_B hH hP hu h1, rung_eq_B hH hQ hv h2⟩
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · rw [h1, h2]; exact complete_A hH hij hP.1 hQ.1
    · rw [h1, h2]; exact complete_B hH hij hP.2.1 hQ.2.1

private theorem rung_pair_hole (hH : IsHyperprism G A B C) {i j : Fin 3} (hij : i ≠ j)
    {P Q : List V} {x y z w : V}
    (hP : IsRungFrom G A B C i P x y) (hQ : IsRungFrom G A B C j Q z w) :
    IsHoleList G (P ++ Q.reverse) := by
  have hPlen : 2 ≤ P.length := rung_two_le_length hH hP
  have hQlen : 2 ≤ Q.length := rung_two_le_length hH hQ
  obtain ⟨-, -, hPpath, -⟩ := id hP
  obtain ⟨-, -, hQpath, -⟩ := id hQ
  refine glue_hole hPpath (isPathFrom_reverse hQpath) ?_ ?_ ?_
  · intro u hu hcon
    exact rung_disj hH hij hP hQ u hu (List.mem_reverse.mp hcon)
  · intro u hu v hv
    rw [rung_cross hH hij hP hQ u hu v (List.mem_reverse.mp hv)]
    exact or_comm
  · simp only [List.length_reverse]
    omega

/-- Two rungs of different indices have lengths of the same parity. -/
private theorem even_pathLength_add (hG : IsBerge G) (hH : IsHyperprism G A B C) {i j : Fin 3}
    (hij : i ≠ j) {P Q : List V} {x y z w : V}
    (hP : IsRungFrom G A B C i P x y) (hQ : IsRungFrom G A B C j Q z w) :
    Even (pathLength P + pathLength Q) := by
  have hhole : Even ((P ++ Q.reverse).length) := hG.even_of_isHoleList (rung_pair_hole hH hij hP hQ)
  simp only [List.length_append, List.length_reverse] at hhole
  obtain ⟨-, -, hPpath, -⟩ := id hP
  obtain ⟨-, -, hQpath, -⟩ := id hQ
  have hPl : P.length = pathLength P + 1 := length_eq_pathLength_add_one hPpath.1
  have hQl : Q.length = pathLength Q + 1 := length_eq_pathLength_add_one hQpath.1
  rw [hPl, hQl] at hhole
  rw [Nat.even_iff] at hhole ⊢
  omega

/-! ### Existence of rungs -/

/-- Every vertex of the strip `Sᵢ` lies on some `i`-rung. -/
theorem exists_isRungFrom_mem (hH : IsHyperprism G A B C) (i : Fin 3) {v : V}
    (hv : v ∈ A i ∪ B i ∪ C i) :
    ∃ (p : List V) (x y : V), IsRungFrom G A B C i p x y ∧ v ∈ p := by
  obtain ⟨-, -, -, -, -, -, -, -, hCover, -⟩ := hH
  obtain ⟨p, hp, hvp⟩ := hCover i v hv
  obtain ⟨x, y, hxy⟩ := hp
  exact ⟨p, x, y, hxy, hvp⟩

/-- Every strip of a hyperprism has a rung. -/
theorem exists_isRungFrom (hH : IsHyperprism G A B C) (i : Fin 3) :
    ∃ (p : List V) (x y : V), IsRungFrom G A B C i p x y := by
  obtain ⟨hNonempty, -, -, -, -, -, -, -, -, -⟩ := id hH
  obtain ⟨v, hv⟩ := (hNonempty i).1
  obtain ⟨p, x, y, hxy, _⟩ := exists_isRungFrom_mem hH i (Or.inl (Or.inl hv))
  exact ⟨p, x, y, hxy⟩

private theorem exists_even_zero_rung (hH : IsHyperprism G A B C) :
    ∃ (p : List V) (x y : V), IsRungFrom G A B C 0 p x y ∧ Even (pathLength p) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, hEven⟩ := hH
  obtain ⟨p, hp, hev⟩ := hEven
  obtain ⟨x, y, hxy⟩ := hp
  exact ⟨p, x, y, hxy, hev⟩

/-! ### Parity of rungs -/

/-- In a Berge graph every rung of a hyperprism has even length. One rung of the first strip is even
by definition, and two rungs in different strips induce a hole, so they have the same parity. -/
theorem rung_even (hG : IsBerge G) (hH : IsHyperprism G A B C) {i : Fin 3} {p : List V}
    {x y : V} (hp : IsRungFrom G A B C i p x y) : Even (pathLength p) := by
  obtain ⟨q, u, v, hq, hqev⟩ := exists_even_zero_rung hH
  by_cases hi : i = 0
  · -- Compare `p` with a `1`-rung, which has the same parity as `q`.
    subst hi
    obtain ⟨r, s, t, hr⟩ := exists_isRungFrom hH 1
    have h1 : Even (pathLength q + pathLength r) :=
      even_pathLength_add hG hH (by decide) hq hr
    have h2 : Even (pathLength p + pathLength r) :=
      even_pathLength_add hG hH (by decide) hp hr
    rw [Nat.even_iff] at h1 h2 hqev ⊢
    omega
  · have h1 : Even (pathLength q + pathLength p) :=
      even_pathLength_add hG hH (fun h => hi h.symm) hq hp
    rw [Nat.even_iff] at h1 hqev ⊢
    omega

/-! ### Three rungs form a prism -/

/-- Three rungs, one in each strip, form a prism. -/
theorem rungs_formPrism (hH : IsHyperprism G A B C) {a b : Fin 3 → V} {R : Fin 3 → List V}
    (hR : ∀ i, IsRungFrom G A B C i (R i) (a i) (b i)) :
    FormPrism G a b (R 0) (R 1) (R 2) := by
  obtain ⟨-, hAB, -, -, -, -, -, -, -, -⟩ := id hH
  obtain ⟨-, -, hP0, -⟩ := hR 0
  obtain ⟨-, -, hP1, -⟩ := hR 1
  obtain ⟨-, -, hP2, -⟩ := hR 2
  refine ⟨?_, ?_, ?_, hP0, hP1, hP2, ?_, ?_, ?_⟩
  · intro i j hij
    exact complete_A hH hij (hR i).1 (hR j).1
  · intro i j hij
    exact complete_B hH hij (hR i).2.1 (hR j).2.1
  · intro i j hcon
    have hmem : a i ∈ B j := by rw [hcon]; exact (hR j).2.1
    exact dl (hAB i j) (hR i).1 hmem
  · exact rung_cross hH (by decide) (hR 0) (hR 1)
  · exact rung_cross hH (by decide) (hR 0) (hR 2)
  · exact rung_cross hH (by decide) (hR 1) (hR 2)

/-- In a Berge graph, three rungs of a hyperprism, one in each strip, form an even prism. -/
theorem rungs_isEvenPrism (hG : IsBerge G) (hH : IsHyperprism G A B C) {a b : Fin 3 → V}
    {R : Fin 3 → List V} (hR : ∀ i, IsRungFrom G A B C i (R i) (a i) (b i)) :
    IsEvenPrism G a b (R 0) (R 1) (R 2) :=
  ⟨rungs_formPrism hH hR, rung_even hG hH (hR 0), rung_even hG hH (hR 1),
    rung_even hG hH (hR 2)⟩

end PaperLib.PerfectGraph

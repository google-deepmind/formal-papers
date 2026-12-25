/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Decomposition.Classes.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.ClosePath
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.ConnectedSets
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.ExtremalChoice
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Hole
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Lists
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathInterior
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.OnlyTwoComplete
import Mathlib.Tactic.TypeStar

/-!
# No path beside a triangle sees all its vertices

Let `{a₁, a₂, a₃}` be a triangle in a graph in `F₇`, and let `P` be a path such that each vertex of
`P` sees at most one triangle vertex. This file shows that `P` does not contain a neighbour of each
of `a₁, a₂, a₃`. Such a path, with the triangle, would give an odd wheel.

## Main results

* `not_exists_path_through_catch_neighbours`: no such path

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

/-- Let `G` be Berge with no odd wheel, and let `abc` be a triangle. Then no path `Q` from `x` to
`y` is such that `x` is the only neighbour of `a` on `Q`, `y` is the only neighbour of `b`, and `c`
has a neighbour in the interior of `Q` but is not adjacent to `x` or `y`. Otherwise no vertex of the
triangle is on `Q`, since its neighbours on `Q` would be wrong, and `Q` with `a` and `b` is the rim
of an odd wheel with hub `{c}`. -/
private theorem false_of_three_colored_path {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : IsBerge G) (hnoOddWheel : ¬ ∃ (C : List V) (Y : Set V), IsOddWheel G C Y) {Q : List V}
    {x y a b c : V} (hQ : IsPathFrom G Q x y) (hQlen : 3 ≤ Q.length) (hab : G.Adj a b)
    (hac : G.Adj a c) (hbc : G.Adj b c) (ha : ∀ q ∈ Q, G.Adj a q ↔ q = x)
    (hb : ∀ q ∈ Q, G.Adj b q ↔ q = y) (hcx : ¬ G.Adj c x) (hcy : ¬ G.Adj c y)
    (hc : ∃ z ∈ interior Q, G.Adj c z) : False := by
  have haQ : a ∉ Q := fun h => hcy ((hb a h).mp hab.symm ▸ hac.symm)
  have hbQ : b ∉ Q := fun h => hcx ((ha b h).mp hab ▸ hbc.symm)
  have hcQ : c ∉ Q := fun h => hQ.ends_ne (by rw [pathLength]; omega)
    (((ha c h).mp hac).symm.trans ((hb c h).mp hbc))
  have hhole : IsHoleList G (b :: a :: Q) :=
    hQ.isHoleList_of_two_attachments (by rw [pathLength]; omega) hab ⟨haQ, ha⟩ ⟨hbQ, hb⟩
  have hlen : 6 ≤ (b :: a :: Q).length := by
    have heven := hG.even_of_isHoleList hhole
    rw [Nat.even_iff] at heven
    simp only [List.length_cons] at heven ⊢
    omega
  obtain ⟨z, hz, hcz⟩ := hc
  have hzQ := interior_subset hz
  -- `a` and `b` are the only neighbours of `c` on the rim, but `z` is another one
  have honly := only_two_complete hG hnoOddWheel hhole hlen
    (anticonnectedSet_singleton c)
    (by simpa [hbc.ne, hac.ne] using fun w hw => ne_of_mem_of_not_mem hw hcQ) (by simp) (by simp)
    hab.symm (vertexComplete_singleton.mpr hbc) (vertexComplete_singleton.mpr hac)
    fun w hw hadj hwc => by
      rw [vertexComplete_singleton] at hwc
      rcases List.mem_cons.mp hw with h | hw
      · exact Or.inl h
      rcases List.mem_cons.mp hw with h | hw
      · exact Or.inr h
      rcases hadj with h | h
      · exact (hcy ((hb w hw).mp h.symm ▸ hwc.symm)).elim
      · exact (hcx ((ha w hw).mp h.symm ▸ hwc.symm)).elim
  rcases honly z (by simp [hzQ]) (vertexComplete_singleton.mpr hcz.symm) with rfl | rfl
  exacts [hbQ hzQ, haQ hzQ]

/-- Let each `av i` have a neighbour on the path `P`, and let no vertex of `P` see two of them. Then
there is a path `Q` from `x` to `y` such that `x` is the only neighbour on `Q` of one of the
vertices `av i`, `y` is the only neighbour of another one, and the third one has neighbours on `Q`,
all of them in the interior. The path `Q` is a shortest piece of `P` that sees all three
vertices. -/
private theorem exists_minimal_three_colored_subpath {V : Type*} {G : SimpleGraph V} {P : List V}
    {av : Fin 3 → V} (hP : IsPathList G P)
    (hcolor : ∀ q ∈ P, ∀ i j : Fin 3, i ≠ j → ¬ (G.Adj (av i) q ∧ G.Adj (av j) q))
    (hPmeets : ∀ i : Fin 3, ∃ q ∈ P, G.Adj (av i) q) :
    ∃ (Q : List V) (x y : V) (i j k : Fin 3),
      IsPathFrom G Q x y ∧ 3 ≤ Q.length ∧ i ≠ j ∧ k ≠ i ∧ k ≠ j ∧
      (∀ q ∈ Q, G.Adj (av i) q ↔ q = x) ∧ (∀ q ∈ Q, G.Adj (av j) q ↔ q = y) ∧
      ¬ G.Adj (av k) x ∧ ¬ G.Adj (av k) y ∧ ∃ z ∈ interior Q, G.Adj (av k) z := by
  -- a shortest path in `P` that sees all three vertices
  obtain ⟨Q, ⟨hQ, hQP, hQa⟩, hmin⟩ := exists_min_nat (fun Q : List V => IsPathList G Q ∧
    (∀ q ∈ Q, q ∈ P) ∧ ∀ i : Fin 3, ∃ q ∈ Q, G.Adj (av i) q) List.length
    ⟨P, hP, fun _ h => h, hPmeets⟩
  have hne : ∀ {q r : V} {i j : Fin 3}, i ≠ j → q ∈ Q → G.Adj (av i) q → G.Adj (av j) r → q ≠ r :=
    fun hij hq hi hj h => hcolor _ (hQP _ hq) _ _ hij ⟨hi, h ▸ hj⟩
  obtain ⟨q₀, hq₀, h₀⟩ := hQa 0
  obtain ⟨q₁, hq₁, h₁⟩ := hQa 1
  have h2 : 2 ≤ Q.length := two_le_length_of_mem_ne hq₀ hq₁ (hne (by decide) hq₀ h₀ h₁)
  obtain ⟨x, y, hQxy⟩ : ∃ x y, IsPathFrom G Q x y :=
    ⟨_, _, hQ.isPathFrom⟩
  -- without `x` or without `y`, some vertex has no neighbour on the path
  obtain ⟨i, hi⟩ : ∃ i, ∀ q ∈ Q, G.Adj (av i) q → q = x := by
    by_contra! h
    have := hmin Q.tail ⟨(hQxy.tail h2).isPathList, fun q hq =>
      hQP q (List.mem_of_mem_tail hq), fun i => have ⟨q, hq, hadj, hqx⟩ := h i
      ⟨q, hQxy.mem_tail_iff.mpr ⟨hq, hqx⟩, hadj⟩⟩
    rw [List.length_tail] at this
    omega
  obtain ⟨j, hj⟩ : ∃ j, ∀ q ∈ Q, G.Adj (av j) q → q = y := by
    by_contra! h
    have := hmin Q.dropLast ⟨(hQxy.dropLast h2).isPathList, fun q hq =>
      hQP q (List.mem_of_mem_dropLast hq), fun j => have ⟨q, hq, hadj, hqy⟩ := h j
      ⟨q, hQxy.mem_dropLast_iff.mpr ⟨hq, hqy⟩, hadj⟩⟩
    rw [List.length_dropLast] at this
    omega
  have hx : G.Adj (av i) x := have ⟨q, hq, h⟩ := hQa i; hi q hq h ▸ h
  have hy : G.Adj (av j) y := have ⟨q, hq, h⟩ := hQa j; hj q hq h ▸ h
  obtain ⟨hxQ, hyQ⟩ := hQxy.ends_mem
  have hxy : x ≠ y := hQxy.ends_ne (Nat.le_sub_one_of_lt h2)
  have hij : i ≠ j := fun h => hxy (hi y hyQ (h ▸ hy)).symm
  obtain ⟨k, hki, hkj⟩ := Fin.exists_ne_and_ne_of_two_lt i j (by decide)
  obtain ⟨z, hz, hkz⟩ := hQa k
  have hzint : z ∈ interior Q := hQxy.mem_interior_iff.mpr
    ⟨hz, hne hki hz hkz hx, hne hkj hz hkz hy⟩
  have h3 : 3 ≤ Q.length := by
    have := List.length_pos_of_mem hzint
    rw [length_interior] at this
    omega
  exact ⟨Q, x, y, i, j, k, hQxy, h3, hij, hki, hkj, fun q hq => ⟨hi q hq, fun h => h ▸ hx⟩,
    fun q hq => ⟨hj q hq, fun h => h ▸ hy⟩, fun h => hne hki hxQ h hx rfl,
    fun h => hne hkj hyQ h hy rfl, z, hzint, hkz⟩

/-- Let `G` be in `F₇`, let `a 0, a 1, a 2` be pairwise adjacent vertices, and let `P` be a path
such that no vertex of `P` is adjacent to two of them. Then `P` does not contain a neighbour of each
of them. -/
theorem not_exists_path_through_catch_neighbours {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : InF7 G) {a : Fin 3 → V} (ha : ∀ i j : Fin 3, i ≠ j → G.Adj (a i) (a j)) {P : List V}
    (hP : IsPathList G P)
    (hsep : ∀ p ∈ P, ∀ i j : Fin 3, i ≠ j → ¬ (G.Adj (a i) p ∧ G.Adj (a j) p)) :
    ¬ ∀ i : Fin 3, ∃ p ∈ P, G.Adj (a i) p := by
  intro hPmeets
  obtain ⟨Q, x, y, i, j, k, hQfrom, hQlen3, hij, hik, hjk, haexact, hbexact, hcx, hcy, hcmid⟩ :=
    exists_minimal_three_colored_subpath hP hsep hPmeets
  exact false_of_three_colored_path hG.isBerge hG.not_isOddWheel hQfrom hQlen3 (ha i j hij)
    (ha i k hik.symm) (ha j k hjk.symm) haexact hbexact hcx hcy hcmid

end PaperLib.PerfectGraph

/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.OptimalWheel.KiteTail
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.ConnectedUnion
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathExtraction
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.OptimalWheel.NoWheel.FirstRimPath
import Mathlib.Tactic.TypeStar
import Cslib.Tactic.Membership

/-!
# The region that catches the triangle

In the closing step of the no-wheel argument, let `F` be the interior of `T` and `A₀` the rim
without `z` and its two neighbours. This file packages a connected set inside `F ∪ A₀` with its two
prescribed neighbours: `y` at `z`, and the next rim vertex `s` at the inactive neighbour `p` of `z`.

## Main definitions

* `IsCatchingRegion`: the connected set and its properties

## Main results

* `exists_catchingRegion`: the region exists

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*}

/-- `s` is the other rim neighbour of `p`, and `B` is a connected set that contains `y` and `s`,
and avoids `z`, `p`, `u` and `Y`. In `B`, `y` is the only neighbour of `z`, `s` is the only
neighbour of `p`, `y` and `s` are distinct and nonadjacent, every vertex of `Y` has a neighbour, and
`y` is not `Y`-complete. -/
structure IsCatchingRegion (G : SimpleGraph V) (C : List V) (Y : Set V) (z p u y s : V)
    (B : Set V) : Prop where
  /-- `s` lies on the rim. -/
  s_mem_C : s ∈ C
  /-- `z` and `s` are the rim neighbours of `p`. -/
  isRimNeighbours : IsRimNeighbours G C p z s
  /-- `B` is connected. -/
  connectedSet : ConnectedSet G B
  /-- `B` avoids `z`, `p`, `u` and `Y`. -/
  ne_of_mem : ∀ a ∈ B, a ≠ z ∧ a ≠ p ∧ a ≠ u ∧ a ∉ Y
  /-- `y` lies in `B`. -/
  y_mem : y ∈ B
  /-- `s` lies in `B`. -/
  s_mem : s ∈ B
  /-- `y` and `s` are distinct. -/
  y_ne_s : y ≠ s
  /-- `y` and `s` are not adjacent. -/
  not_adj_y_s : ¬ G.Adj y s
  /-- `z` is adjacent to `y`. -/
  adj_z_y : G.Adj z y
  /-- `y` is the only neighbour of `z` in `B`. -/
  eq_y_of_adj_z : ∀ a ∈ B, G.Adj z a → a = y
  /-- `s` is the only neighbour of `p` in `B`. -/
  eq_s_of_adj_p : ∀ a ∈ B, G.Adj p a → a = s
  /-- Every vertex of `Y` has a neighbour in `B`. -/
  exists_adj_of_mem_Y : ∀ h ∈ Y, ∃ a ∈ B, G.Adj h a
  /-- No vertex of `B` is complete to `{p, u}`. -/
  not_vertexComplete_pair : ∀ a ∈ B, ¬ VertexComplete G a ({p,u} : Set V)
  /-- `y` is not `Y`-complete. -/
  not_vertexComplete_y : ¬ VertexComplete G y Y

/-- Let `(C, Y)` be a wheel and let `z` be a rim vertex with rim neighbours `p` and `u`. Let `T =
z-y-⋯-w` be a path from `z` to another rim vertex, avoiding `p` and `u`, whose internal vertices are
not in `Y` and not `Y`-complete. If `y` has no rim neighbour outside `{z, p, u}` and `p` has no
neighbour in the interior of `T`, then a catching region exists. -/
theorem exists_catchingRegion [Finite V] {G : SimpleGraph V} {C : List V} {Y : Set V}
    (hw : IsWheel G C Y)
    {z p u y w : V} (hzC : z ∈ C) (hnb : IsRimNeighbours G C z p u)
    {T R : List V} (hTeq : T = z :: y :: R) (hT : IsPathFrom G T z w)
    (hwC : w ∈ C) (hwz : w ≠ z) (havoid : ∀ a ∈ T, a ≠ p ∧ a ≠ u)
    (hint : ∀ a ∈ interior T, a ∉ Y ∧ ¬ VertexComplete G a Y)
    (hyA : VertexAnticomplete G y ({a : V | a ∈ C} \ ({z,p,u} : Set V)))
    (hpF : VertexAnticomplete G p {a : V | a ∈ interior T}) :
    ∃ (s : V) (B : Set V), IsCatchingRegion G C Y z p u y s B := by
  classical
  have ⟨_, hpC, _, hzp, _, hzonly⟩ := hnb
  have hC := hw.isHoleList
  have hC6 : 6 ≤ C.length := hw.six_le_holeLength
  let A : Set V := {a : V | a ∈ C} \ ({z,p,u} : Set V)
  let F : Set V := {a : V | a ∈ interior T}
  let B := F ∪ A
  have hyT : y ∈ T := by rw [hTeq]; simp
  have hzT : z ∈ T := mem_of_head?_eq_some hT.2.1
  have hwT : w ∈ T := mem_of_getLast?_eq_some hT.2.2
  have hT2 : 2 ≤ T.length := by rw [hTeq]; simp
  have hfirst : T[0]'(by omega) = z := getElem_zero_of_head? hT.2.1 (by omega)
  have hsecond : T[1]'(by omega) = y := by
    have hh : T[1]? = some y := by rw [hTeq]; rfl
    exact Option.some.inj ((List.getElem?_eq_getElem (by omega)).symm.trans hh)
  have hzy : G.Adj z y := by
    have hh := path_adj_succ hT.1 (i := 0) (by omega)
    rwa [hfirst, hsecond] at hh
  have hyC : y ∉ C := by
    intro hy
    exact (hzonly y hy hzy).elim (havoid y hyT).1 (havoid y hyT).2
  have hyF : y ∈ F := (mem_interior_iff_of_pathFrom hT).mpr
    ⟨hyT, hzy.ne', fun he => hyC (he ▸ hwC)⟩
  have hwA : w ∈ A := mem_rim_minus.mpr ⟨hwC, hwz, (havoid w hwT).1, (havoid w hwT).2⟩
  have hT3 : 3 ≤ T.length := by
    have hh := length_interior T
    have hn : 0 < (interior T).length := List.length_pos_of_mem hyF
    omega
  have hFconn : ConnectedSet G F := by
    dsimp only [F]
    rw [interior_eq_drop_take]
    exact connectedSet_setOf_mem_of_isChain
      (((isChain_of_isPathList hT.1).drop 1).take (T.length - 2))
  have hconn : ConnectedSet G B := by
    obtain ⟨a, ha, hwa⟩ := exists_interior_adj_head
      (isPathFrom_reverse hT) (by simpa using hT3)
    exact connectedSet_union hFconn (connectedSet_rim_minus hC hzC hnb)
      (Or.inr ⟨a, mem_interior_reverse.mp ha, w, hwA, hwa.symm⟩)
  obtain ⟨s, hnps⟩ : ∃ s : V, IsRimNeighbours G C p z s := by
    obtain ⟨a, b, r, k, hr⟩ := exists_rim_normal_form hC hpC
    have hpre : [a, p, b] <+: C.rotate k := ⟨r, hr.symm⟩
    have ⟨_, _, _, hn⟩ := hole_triple hC ⟨k, hpre⟩
    have ⟨_, _, _, _, _, hnonly⟩ := hn
    rcases hnonly z hzC hzp.symm with he | he
    · exact ⟨b, he ▸ hn⟩
    · exact ⟨a, he ▸ isRimNeighbours_symm hn⟩
  have ⟨hzsne, _, hsC, _, hps, hponly⟩ := hnps
  have hsA : s ∈ A := by
    refine mem_rim_minus.mpr ⟨hsC, hzsne.symm, hps.ne', ?_⟩
    intro he
    exact rimNeighbours_not_adj hC hzC hnb (he ▸ hps)
  have hBavoid : ∀ a ∈ B, a ≠ z ∧ a ≠ p ∧ a ≠ u ∧ a ∉ Y := by
    intro a ha
    rcases ha with ha | ha
    · have haT := interior_subset ha
      exact ⟨((mem_interior_iff_of_pathFrom hT).mp ha).2.1,
        (havoid a haT).1, (havoid a haT).2, (hint a ha).1⟩
    · obtain ⟨haC, haz, hap, hau⟩ := mem_rim_minus.mp ha
      exact ⟨haz, hap, hau, hw.notMem a haC⟩
  refine ⟨s, B, {
    s_mem_C := hsC, isRimNeighbours := hnps, connectedSet := hconn
    ne_of_mem := hBavoid, y_mem := Or.inl hyF, s_mem := Or.inr hsA
    y_ne_s := fun he => hyC (he ▸ hsC), not_adj_y_s := hyA s hsA, adj_z_y := hzy
    eq_y_of_adj_z := ?_, eq_s_of_adj_p := ?_, exists_adj_of_mem_Y := ?_
    not_vertexComplete_pair := ?_, not_vertexComplete_y := (hint y hyF).2 }⟩
  · intro a ha hza
    rcases ha with ha | ha
    · obtain ⟨j, hj, hj1, hj2, hja⟩ := exists_getElem_of_mem_interior hT.1 ha
      have hh : G.Adj (T[0]'(by omega)) (T[j]'hj) := by rwa [hfirst, hja]
      have hjone : j = 1 := by
        have := (hT.1.adj_iff (by omega) hj).mp hh
        omega
      exact hja.symm.trans (((hT.1.nodup).getElem_inj_iff.mpr hjone).trans hsecond)
    · obtain ⟨haC, _, hap, hau⟩ := mem_rim_minus.mp ha
      exact ((hzonly a haC hza).elim hap hau).elim
  · intro a ha hpa
    rcases ha with ha | ha
    · exact (hpF a ha hpa).elim
    · obtain ⟨haC, haz, _, _⟩ := mem_rim_minus.mp ha
      exact (hponly a haC hpa).resolve_left haz
  · intro h hh
    obtain ⟨a, ha, hha⟩ := hub_exists_nbr_rim_minus (z := z) (x₀ := p) (x₁ := u) hw hh
    exact ⟨a, Or.inr ha, hha⟩
  · intro a ha hcomplete
    rcases ha with ha | ha
    · exact hpF a ha (hcomplete p (by simp)).symm
    · exact no_pair_complete_rim_minus hC (by omega) hzC hnb a ha hcomplete

end PaperLib.PerfectGraph

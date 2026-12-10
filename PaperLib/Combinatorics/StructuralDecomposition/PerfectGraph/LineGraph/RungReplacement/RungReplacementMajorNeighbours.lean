/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.Defs
public import Mathlib.Data.Fin.VecNotation
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.RungReplacement.RungReplacementHoles
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.RungReplacement.RungReplacementLinkage
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.EvenPrism.SingleVertexAttachments
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.RungParity
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.Symmetry
import Mathlib.Tactic.TypeStar
import Cslib.Tactic.Membership

/-!
# Major vertices after rung replacement

This file proves the rung replacement theorem for prisms. A major vertex of a prism with even rungs
keeps at least two neighbours in the new top triangle after the first rung is replaced.

## Main results

* `replacement_neighbors`: the two neighbours in the new triangle

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] [DecidableEq V] in
/-- Translate the neighbour count on a triangle into its three possible pairs. -/
private theorem two_neighbors_iff [Finite V] {G : SimpleGraph V} {x z w y : V}
    (hxz : x ≠ z) (hxw : x ≠ w) (hzw : z ≠ w) :
    2 ≤ (({x, z, w} : Set V) ∩ G.neighborSet y).ncard ↔
      (G.Adj y x ∧ G.Adj y z) ∨ (G.Adj y x ∧ G.Adj y w) ∨
        (G.Adj y z ∧ G.Adj y w) := by
  have := Fintype.ofFinite V
  constructor
  · intro hc
    obtain ⟨u, ⟨hu, huy⟩, v, ⟨hv, hvy⟩, huv⟩ :=
      (Set.one_lt_ncard (Set.toFinite _)).mp hc
    rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;> tauto
  · intro hh
    apply (Set.one_lt_ncard (Set.toFinite _)).mpr
    rcases hh with ⟨hyx, hyz⟩ | ⟨hyx, hyw⟩ | ⟨hyz, hyw⟩
    · exact ⟨x, ⟨by simp, hyx⟩, z, ⟨by simp, hyz⟩, hxz⟩
    · exact ⟨x, ⟨by simp, hyx⟩, w, ⟨by simp, hyw⟩, hxw⟩
    · exact ⟨z, ⟨by simp, hyz⟩, w, ⟨by simp, hyw⟩, hzw⟩

omit [DecidableEq V] [Fintype V] in
private theorem oriented_contradiction [Finite V] {G : SimpleGraph V} (hG : IsBerge G)
    {a b : Fin 3 → V} {R : Fin 3 → List V}
    (h : FormPrism G a b (R 0) (R 1) (R 2))
    (heven1 : Even (pathLength (R 1))) (heven2 : Even (pathLength (R 2)))
    (hlen1 : 2 ≤ pathLength (R 1)) (hlen2 : 2 ≤ pathLength (R 2))
    {a' : V} {P' : List V}
    (h' : FormPrism G ![a', a 1, a 2] b P' (R 1) (R 2))
    {y : V} (hya : G.Adj y (a 0)) (hy1 : G.Adj y (a 1))
    (hy2 : ¬ G.Adj y (a 2)) (hy' : ¬ G.Adj y a')
    (hyB : (G.Adj y (b 0) ∧ G.Adj y (b 1)) ∨
      (G.Adj y (b 0) ∧ G.Adj y (b 2)) ∨ (G.Adj y (b 1) ∧ G.Adj y (b 2))) :
    False := by
  classical
  have := Fintype.ofFinite V
  let R' : Fin 3 → List V := ![P', R 1, R 2]
  have hnew : FormPrism G ![a', a 1, a 2] b (R' 0) (R' 1) (R' 2) := h'
  have hlen1' : 3 ≤ (R' 1).length := by
    -- unfold the goal: the steps below need this form
    change 3 ≤ (R 1).length
    dsimp [pathLength] at hlen1
    omega
  have heven' : Even (pathLength P') :=
    (formPrism_rungs_same_parity G hG _ b P' (R 1) (R 2) h').1.mpr heven1
  have hlen' : 2 ≤ pathLength P' := by
    have hh := FormPrism.two_le_length hnew 0
    -- unfold `hh`: the steps below need this form
    change 2 ≤ P'.length at hh
    rw [Nat.even_iff] at heven'
    dsimp [pathLength] at *
    omega
  -- The first linkage excludes every neighbour before the end of the new rung.
  have hbottom : G.Adj y (b 1) ∨ G.Adj y (b 2) := by tauto
  have htrim' : ∀ x ∈ P'.dropLast, ¬ G.Adj y x := by
    apply no_neighbor_before_end hG hnew hlen1' hy' hy1 hy2
    rcases hbottom with hb1 | hb2
    · exact Or.inr hb1
    · exact Or.inl ⟨b 2, mem_of_getLast?_eq_some h'.isPathFrom₃.getLast?_eq, hb2⟩
  -- Otherwise y-a₂-a₁′-P₁′-b₁-y is an odd hole.
  have hnotb0 : ¬ G.Adj y (b 0) := by
    intro hyb0
    have ht := top_adj_rung hnew (i := 1) (j := 0) (by decide)
    exact even_rung_hole_absurd hG h'.isPathFrom₁ heven' hlen'
      ht.1 ht.2 hy1 hyb0 htrim'
  have hyb1 : G.Adj y (b 1) := by tauto
  have hyb2 : G.Adj y (b 2) := by tauto
  -- The old prism supplies y-a₁-a₃-P₃-b₃-y, so P₃ minus b₃ has a neighbour.
  have hneighbor : ∃ x ∈ (R 2).dropLast, G.Adj y x := by
    by_contra hnone
    have ht := top_adj_rung h (i := 0) (j := 2) (by decide)
    apply even_rung_hole_absurd hG h.isPathFrom₃ heven2 hlen2
      ht.1 ht.2 hya hyb2
    intro x hx hyx
    exact hnone ⟨x, hx, hyx⟩
  -- The final linkage uses a₃-P₃, the vertex a₂, and a₁′-P₁′-b₁-b₂.
  let σ : Equiv.Perm (Fin 3) := Equiv.swap 0 2
  have hswap := formPrism_perm hnew σ
  have hforbid : ∀ x ∈ (R 2).dropLast, ¬ G.Adj y x := by
    apply no_neighbor_before_end (R := fun i => R' (σ i))
      (a := fun i => (![a', a 1, a 2] : Fin 3 → V) (σ i))
      (b := fun i => b (σ i)) hG hswap hlen1' hy2 hy1 hy'
    exact Or.inr hyb1
  obtain ⟨x, hx, hyx⟩ := hneighbor
  exact hforbid x hx hyx

omit [DecidableEq V] [Fintype V] in
/-- Let a prism in a Berge graph have even second and third rungs of length at least two, and let
its first rung be replaced to give another prism. Then every major vertex of the old prism has at
least two neighbours in the new top triangle. -/
theorem replacement_neighbors [Finite V] {G : SimpleGraph V} (hG : IsBerge G)
    {a b : Fin 3 → V} {R : Fin 3 → List V}
    (h : FormPrism G a b (R 0) (R 1) (R 2))
    (heven1 : Even (pathLength (R 1))) (heven2 : Even (pathLength (R 2)))
    (hlen1 : 2 ≤ pathLength (R 1)) (hlen2 : 2 ≤ pathLength (R 2))
    {a' : V} {P' : List V}
    (h' : FormPrism G ![a', a 1, a 2] b P' (R 1) (R 2))
    {y : V} (hy : MajorForPrism G a b y) :
    2 ≤ (({a', a 1, a 2} : Set V) ∩ G.neighborSet y).ncard := by
  classical
  have := Fintype.ofFinite V
  have hA := (two_neighbors_iff (h.1 0 1 (by decide)).ne
    (h.1 0 2 (by decide)).ne (h.1 1 2 (by decide)).ne).mp hy.1
  have hB := (two_neighbors_iff (h.2.1 0 1 (by decide)).ne
    (h.2.1 0 2 (by decide)).ne (h.2.1 1 2 (by decide)).ne).mp hy.2
  apply (two_neighbors_iff (h'.1 0 1 (by decide)).ne
    (h'.1 0 2 (by decide)).ne (h'.1 1 2 (by decide)).ne).mpr
  by_contra hno
  have hya : G.Adj y (a 0) := by tauto
  have hy' : ¬ G.Adj y a' := by tauto
  by_cases hy1 : G.Adj y (a 1)
  · have hy2 : ¬ G.Adj y (a 2) := by tauto
    exact oriented_contradiction hG h heven1 heven2 hlen1 hlen2 h' hya hy1 hy2 hy' hB
  · have hy2 : G.Adj y (a 2) := by tauto
    let σ : Equiv.Perm (Fin 3) := Equiv.swap 1 2
    have hs := formPrism_perm h σ
    have hs' := formPrism_perm
      (R := ![P', R 1, R 2]) h' σ
    have heq : (fun i => (![a', a 1, a 2] : Fin 3 → V) (σ i)) =
        ![a', a (σ 1), a (σ 2)] := by
      funext i
      fin_cases i <;> rfl
    rw [heq] at hs'
    have hBs : (G.Adj y (b (σ 0)) ∧ G.Adj y (b (σ 1))) ∨
        (G.Adj y (b (σ 0)) ∧ G.Adj y (b (σ 2))) ∨
          (G.Adj y (b (σ 1)) ∧ G.Adj y (b (σ 2))) := by
      tauto
    exact oriented_contradiction (R := fun i => R (σ i))
      (a := fun i => a (σ i)) (b := fun i => b (σ i))
      hG hs heven2 heven1 hlen2 hlen1 hs'
      hya hy2 hy1 hy' hBs

end PaperLib.PerfectGraph

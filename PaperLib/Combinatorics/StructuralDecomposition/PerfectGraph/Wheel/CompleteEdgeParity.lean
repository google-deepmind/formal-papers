/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.ParityCount
public import Mathlib.Order.CompletePartialOrder
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.ExtremalChoice
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.RousselRubio.CompleteEdgeParity
import Mathlib.Tactic.TypeStar
import Cslib.Tactic.Membership

/-!
# The rim of a wheel has an even number of complete edges

In a Berge graph, the rim of a wheel `(C, Y)` has an even number of `Y`-complete edges. This follows
from the result on a hole and an anticonnected set, since a wheel has two disjoint `Y`-complete
edges and so cannot have exactly two adjacent `Y`-complete vertices. This file proves it in two
forms. It also shows that if there is an odd wheel, there is one with `Y` maximal and, subject to
that, with as few `Y`-complete edges as possible.

## Main results

* `even_ncard_yEdges_of_wheel`: even number of complete edges
* `exists_optimal_odd_wheel`: an optimal odd wheel

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [DecidableEq V] [Fintype V] in
/-- The rim of a wheel carries an even number of `Y`-complete edges. -/
theorem even_ncard_yEdges_of_wheel [Finite V] {G : SimpleGraph V} (hBerge : IsBerge G)
    {C : List V} {Y : Set V} (hw : IsWheel G C Y) :
    Even {e : Sym2 V | ∃ u ∈ C, ∃ v ∈ C, e = s(u, v) ∧ EdgeComplete G Y u v}.ncard := by
  classical
  have := Fintype.ofFinite V
  obtain ⟨hhole, -, -, hYanti, hCY, a, b, c, d, haC, hbC, hcC, hdC, hab, hcd,
    hac, had, hbc, hbd⟩ := hw
  have h23 := (completeEdge_parity G hBerge Y hYanti C
    hCY).2 hhole
  rcases h23 with h | ⟨x, y, hset, hxy, -⟩
  · exact h
  · exfalso
    have hmem : ∀ w : V, w ∈ C → VertexComplete G w Y → w = x ∨ w = y := by
      intro w hwC hwY
      have hw' : w ∈ ({x, y} : Set V) := by rw [← hset]; exact ⟨hwC, hwY⟩
      simpa using hw'
    have ha := hmem a haC hab.2.1
    have hb := hmem b hbC hab.2.2
    have hc := hmem c hcC hcd.2.1
    have hab' : a ≠ b := hab.1.ne
    have hsub : ({a, b, c} : Set V) ⊆ ({x, y} : Set V) := by
      intro z hz
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz ⊢
      rcases hz with rfl | rfl | rfl
      · exact ha
      · exact hb
      · exact hc
    have e1 : a ∉ ({b, c} : Set V) := by simp [hab', hac]
    have e2 : b ∉ ({c} : Set V) := by simp [hbc]
    have h3 : ({a, b, c} : Set V).ncard = 3 := by
      rw [Set.ncard_insert_of_notMem e1 (Set.toFinite _),
        Set.ncard_insert_of_notMem e2 (Set.toFinite _), Set.ncard_singleton]
    have h2 : ({x, y} : Set V).ncard = 2 := Set.ncard_pair hxy
    have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
    omega

omit [DecidableEq V] [Fintype V] in
/-- In a Berge graph, the running count of `Y`-complete edges around the rim of a wheel is even. -/
theorem even_cycCount_of_wheel [Finite V] {G : SimpleGraph V} (hBerge : IsBerge G)
    {C : List V} {Y : Set V} (hw : IsWheel G C Y) :
    Even (cycCount G Y C C.length) := by
  classical
  have := Fintype.ofFinite V
  rw [← ncard_yEdges_eq_cycCount hw.isHoleList]
  exact even_ncard_yEdges_of_wheel hBerge hw

omit [Fintype V] [DecidableEq V] in
/-- If `G` has an odd wheel, then it has an odd wheel `(C, Y)` such that `Y` is not strictly
contained in the hub of another odd wheel, and every odd wheel `(C', Y)` with the same hub has at
least as many `Y`-complete edges as `C`. -/
theorem exists_optimal_odd_wheel [Finite V] (G : SimpleGraph V)
    (hex : ∃ (C : List V) (Y : Set V), IsOddWheel G C Y) :
    ∃ (C : List V) (Y : Set V), IsOddWheel G C Y ∧
      (¬ ∃ (C' : List V) (Y' : Set V), IsOddWheel G C' Y' ∧ Y ⊂ Y') ∧
      (∀ C' : List V, IsOddWheel G C' Y →
        {e : Sym2 V | ∃ u ∈ C, ∃ v ∈ C, e = s(u, v) ∧ EdgeComplete G Y u v}.ncard ≤
          {e : Sym2 V | ∃ u ∈ C', ∃ v ∈ C', e = s(u, v) ∧ EdgeComplete G Y u v}.ncard) := by
  have := Fintype.ofFinite V
  classical
  obtain ⟨⟨C₁, Y₁⟩, hw₁, hmaxY⟩ :=
    exists_max_nat (fun t : List V × Set V => IsOddWheel G t.1 t.2) (fun t => t.2.ncard)
      (Nat.card V) (fun t _ => ncard_le_card t.2)
      (by obtain ⟨C, Y, h⟩ := hex; exact ⟨⟨C, Y⟩, h⟩)
  obtain ⟨C, hwC, hminC⟩ :=
    exists_min_nat (fun C' : List V => IsOddWheel G C' Y₁)
      (fun C' => {e : Sym2 V | ∃ u ∈ C', ∃ v ∈ C', e = s(u, v) ∧ EdgeComplete G Y₁ u v}.ncard)
      ⟨C₁, hw₁⟩
  refine ⟨C, Y₁, hwC, ?_, fun C' hw' => hminC C' hw'⟩
  rintro ⟨C', Y', hw', hss⟩
  have h1 := hmaxY ⟨C', Y'⟩ hw'
  have h2 : Y₁.ncard < Y'.ncard := Set.ncard_lt_ncard hss (Set.toFinite _)
  simp only at h1
  omega

end PaperLib.PerfectGraph

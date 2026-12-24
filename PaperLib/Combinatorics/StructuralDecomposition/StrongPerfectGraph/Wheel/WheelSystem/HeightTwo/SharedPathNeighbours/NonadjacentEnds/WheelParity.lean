/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.WheelSystem.HeightTwo.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathFacts
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Lists
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.WheelSystem.IndexedSets
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathEndExtension
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.CompleteEdgeParity
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.OddWheel.OppositeNeighbours
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.WheelSystem.HeightTwo.SharedPathNeighbours.PathParity
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.WheelSystem.HeightTwo.SharedPathNeighbours.PathFacts
import Mathlib.Tactic.TypeStar

/-!
# The wheel parity step

In the case where `x₂` is not `Y₀`-complete, `pᵢ` and `z` have the same wheel parity, where `pᵢ` is
the last neighbour of `x₂` on `P`. This comes from the result on rim neighbours of opposite parity.
So the stretch `pᵢ-⋯-pₙ-x₁` has an odd number of `Y₀`-complete edges. This file records the
consequence that some vertex in this stretch is `Y₀`-complete.

## Main results

* `exists_complete_after_last_neighbour`: a complete vertex after `pᵢ`

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*}

/-- The arc `pᵢ-⋯-pₙ-x₁-z` of the rim `C = z-x₀-p₁-⋯-pₙ-x₁-z`, as a list. -/
private theorem rotate_arc (z : V) (P : List V) {i : ℕ} (hi : i + 1 < P.length) :
    (z :: P).rotate (i + 1) = (P.drop i ++ [z]) ++ P.take i := by
  rw [List.rotate_eq_drop_append_take (by simp only [List.length_cons]; omega)]
  simp

/-- Shows that the last neighbour `P[i]` of `x 2` on `P` and the center `z` have the same wheel
parity on `z :: P` with respect to `Y \ {y}`. -/
private theorem same_parity [Finite V] {G : SimpleGraph V} (hG : InF7 G)
    {z : V} {A₀ : Set V} {x : ℕ → V} (hws : IsWheelSystem G z A₀ x 2)
    {Y : Set V} (hHyp : HeightTwoHypothesis G z A₀ x Y) {y : V}
    {P : List V} (hP : IsPathFrom G P (x 0) (x 1))
    (hPI : ∀ w ∈ interior P, w ∈ wheelSystemA G z A₀ x 1)
    (hP5 : 5 ≤ P.length) (hW : IsWheel G (z :: P) (Y \ {y}))
    (hx2nc : ¬ VertexComplete G (x 2) (Y \ {y}))
    {i : ℕ} (hi : 0 < i) (hin : i + 1 < P.length)
    (hxI : G.Adj (x 2) (P[i]'(by omega)))
    (hlast : ∀ k (hk : k < P.length), i ≤ k → (G.Adj (x 2) (P[k]'hk) ↔ k = i)) :
    SameWheelParity G (z :: P) (Y \ {y}) (P[i]'(by omega)) z := by
  classical
  have ⟨hF6, _⟩ := hG
  have ⟨⟨⟨⟨hBerge, _⟩, _⟩, _⟩, _⟩ := hF6
  have ⟨hYsub, _, _, _, _, _⟩ := hHyp
  have ⟨hPl, _, hPlast⟩ := hP
  have ⟨_, hPnd, _⟩ := hPl
  obtain ⟨hzP, hx2P, _, -⟩ :=
    rim_path_facts hBerge hws Set.Subset.rfl hP hPI (by omega)
  have hlastP : (P[P.length - 1]'(by omega)) = x 1 :=
    getElem_last_of_getLast? hPlast (by omega)
  have hzint : ∀ w ∈ interior P, ¬ G.Adj z w :=
    fun w hw => wheelSystemA_no_nbr (hPI w hw)
  -- the arc `Q = pᵢ-⋯-pₙ-x₁-z`
  set Q : List V := P.drop i ++ [z]
  have hQfrom : IsPathFrom G Q (P[i]'(by omega)) z := by
    refine isPathFrom_concat
      (isPathFrom_drop_getElem hPl (Nat.lt_of_succ_lt hin)) ?_ ?_ ?_
    · rw [hlastP]
      exact hws.adj 1 (by omega)
    · intro hmem
      exact hzP (List.mem_of_mem_drop hmem)
    · intro w hw hwne
      obtain ⟨k, hk, hik, hkw⟩ := mem_drop_index hw
      have hklt : k < P.length - 1 := by
        rcases Nat.lt_or_ge k (P.length - 1) with h | h
        · exact h
        · exact absurd (hkw.symm.trans (by
            rw [hPnd.getElem_inj_iff.mpr (by omega : k = P.length - 1)])) hwne
      rw [← hkw]
      exact hzint _ (getElem_mem_interior hPl hk (by omega) (by omega))
  have hQpre : Q <+: (z :: P).rotate (i + 1) := by
    rw [rotate_arc z P hin]
    exact List.prefix_append _ _
  -- the only neighbours of `x₂` on the arc are `pᵢ` and `z`
  have hQnb : ∀ w ∈ Q, G.Adj (x 2) w → w = (P[i]'(by omega)) ∨ w = z := by
    intro w hw hadj
    rcases List.mem_append.mp hw with hw | hw
    · obtain ⟨k, hk, hik, hkw⟩ := mem_drop_index hw
      left
      rw [← hkw, hPnd.getElem_inj_iff.mpr ((hlast k hk hik).mp (by rwa [hkw]))]
    · right
      simpa using hw
  by_contra hns
  have hopp : OppositeWheelParity G (z :: P) (Y \ {y}) (P[i]'(by omega)) z := by
    refine ⟨?_, ?_, by simp, hns⟩
    · intro he
      exact hzP (he ▸ List.getElem_mem (by omega : i < P.length))
    · exact List.mem_cons_of_mem _ (List.getElem_mem (by omega : i < P.length))
  have hx2C : x 2 ∉ z :: P := by
    intro hmem
    rcases List.mem_cons.mp hmem with he | he
    · exact (hws.notMem_and_ne 2 le_rfl).2 he
    · exact hx2P he
  have hx2Y : x 2 ∉ Y \ {y} := fun h => let ⟨_, _, _, hne2⟩ := hYsub _ h.1; hne2 rfl
  obtain ⟨u, huQ, v, hvQ, hE⟩ :=
    (rim_neighbours_of_opposite_parity G hF6 (z :: P) (Y \ {y}) hW (x 2) hx2C hx2Y
      hx2nc _ _ hxI (hws.adj 2 le_rfl).symm hopp).1 Q hQfrom.1
      ⟨i + 1, Or.inl hQpre⟩ (Or.inl hQfrom)
  have hux : G.Adj (x 2) u := (hE.2.1 (x 2) (Or.inr rfl)).symm
  have hvx : G.Adj (x 2) v := (hE.2.2 (x 2) (Or.inr rfl)).symm
  have hpiI : (P[i]'(by omega : i < P.length)) ∈ interior P :=
    getElem_mem_interior hPl (by omega) hi hin
  have hzpi : ¬ G.Adj z (P[i]'(by omega : i < P.length)) := hzint _ hpiI
  rcases hQnb u huQ hux with rfl | rfl <;> rcases hQnb v hvQ hvx with hv | hv
  · exact G.irrefl (hv ▸ hE.1)
  · exact hzpi (hv ▸ hE.1).symm
  · exact hzpi (hv ▸ hE.1)
  · exact G.irrefl (hv ▸ hE.1)

/-- In the setting of the height-two theorem, let `y ∈ Y`, and let `P = x₀-p₁-⋯-pₙ-x₁` be a path
with interior in `A₁` and at least five vertices. Suppose `z-P` is the rim of a wheel with hub `Y₀`,
`x₂` is not `Y₀`-complete, and `z` is `Y`-complete. Let `pᵢ` be the last neighbour of `x₂` on `P`.
Then some `pₖ` with `i ≤ k ≤ n` is `Y₀`-complete. -/
theorem exists_complete_after_last_neighbour [Finite V] {G : SimpleGraph V} (hG : InF7 G)
    {z : V} {A₀ : Set V} {x : ℕ → V} (hws : IsWheelSystem G z A₀ x 2)
    {Y : Set V} (hHyp : HeightTwoHypothesis G z A₀ x Y) {y : V}
    {P : List V} (hP : IsPathFrom G P (x 0) (x 1))
    (hPI : ∀ w ∈ interior P, w ∈ wheelSystemA G z A₀ x 1)
    (hP5 : 5 ≤ P.length) (hW : IsWheel G (z :: P) (Y \ {y}))
    (hx2nc : ¬ VertexComplete G (x 2) (Y \ {y}))
    (hzY : VertexComplete G z Y)
    {i : ℕ} (hi : 0 < i) (hin : i + 1 < P.length)
    (hxI : G.Adj (x 2) (P[i]'(by omega)))
    (hlast : ∀ k (hk : k < P.length), i ≤ k → (G.Adj (x 2) (P[k]'hk) ↔ k = i)) :
    ∃ k, ∃ hk : k + 1 < P.length, i ≤ k ∧
      VertexComplete G (P[k]'(by omega)) (Y \ {y}) := by
  classical
  have ⟨⟨⟨⟨⟨hBerge, _⟩, _⟩, _⟩, _⟩, _⟩ := hG
  have ⟨_, _, _, hYx1, _, _⟩ := hHyp
  have ⟨hPl, _, hPlast⟩ := hP
  have ⟨_, hPnd, _⟩ := hPl
  obtain ⟨_, _, hC, -⟩ :=
    rim_path_facts hBerge hws Set.Subset.rfl hP hPI (by omega)
  have hlastP : (P[P.length - 1]'(by omega)) = x 1 :=
    getElem_last_of_getLast? hPlast (by omega)
  have hClen : (z :: P).length = P.length + 1 := List.length_cons
  have heven := even_cycCount_of_wheel hBerge hW
  rw [hClen] at heven
  have hsame := same_parity hG hws hHyp hP hPI hP5 hW hx2nc hi hin hxI hlast
  have hcnt : cycCount G (Y \ {y}) (z :: P) (i + 1) % 2
      = cycCount G (Y \ {y}) (z :: P) 0 % 2 := by
    rw [← sameWheelParity_iff hC (by rw [hClen]; exact heven)
      (i := i + 1) (j := 0) (by omega) (by omega) (by omega)]
    simpa using hsame
  rw [cycCount_zero] at hcnt
  -- the rim edge `x₁z` is `Y₀`-complete
  have hxlast : (z :: P)[P.length]? = some (x 1) := by
    obtain ⟨m, hmdef⟩ : ∃ m, P.length = m + 1 := ⟨P.length - 1, by omega⟩
    rw [hmdef, List.getElem?_cons_succ,
      List.getElem?_eq_getElem (by omega : m < P.length)]
    congr 1
    rw [← hlastP]
    exact hPnd.getElem_inj_iff.mpr (by omega)
  have hcelast : CycEdge G (Y \ {y}) (z :: P) P.length := by
    refine ⟨x 1, z, ?_, ?_, (hws.adj 1 (by omega)).symm,
      fun w hw => hYx1 w hw.1, fun w hw => hzY w hw.1⟩
    · rw [hClen, Nat.mod_eq_of_lt (by omega)]
      exact hxlast
    · rw [hClen, Nat.mod_self]
      rfl
  have hsucc : cycCount G (Y \ {y}) (z :: P) (P.length + 1)
      = cycCount G (Y \ {y}) (z :: P) P.length + 1 := by
    rw [cycCount_succ, ite_eq_left hcelast]
  obtain ⟨r, hr⟩ := heven
  have hodd : cycCount G (Y \ {y}) (z :: P) P.length % 2 = 1 := by omega
  have hmono := cycCount_mono (G := G) (Y := Y \ {y}) (C := z :: P)
    (by omega : i + 1 ≤ P.length)
  obtain ⟨m, hm1, hm2, hce⟩ := exists_cycEdge_of_cycCount_lt
    (by omega : cycCount G (Y \ {y}) (z :: P) (i + 1) < cycCount G (Y \ {y}) (z :: P) P.length)
  obtain ⟨u, v, hu, hv, hE⟩ := hce
  rw [hClen, Nat.mod_eq_of_lt (by omega : m < P.length + 1)] at hu
  have hu2 : (z :: P)[m - 1 + 1]? = some u := by rwa [show m - 1 + 1 = m by omega]
  rw [List.getElem?_cons_succ,
    List.getElem?_eq_getElem (by omega : m - 1 < P.length)] at hu2
  exact ⟨m - 1, by omega, by omega, (Option.some.inj hu2) ▸ hE.2.1⟩

end PaperLib.PerfectGraph

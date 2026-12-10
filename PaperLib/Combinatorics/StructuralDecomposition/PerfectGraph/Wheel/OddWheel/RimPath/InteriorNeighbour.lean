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
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.OddWheel.RimPath.CompleteEdge
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.Hole
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.OddWheel.RimPath.FarNeighbour
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.OddWheel.RimPath.NoFarNeighbour
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.RimReverse
import Mathlib.Tactic.TypeStar

/-!
# A neighbour inside the rim path

Let `(C, Y)` be a wheel and `v` a vertex off `C ∪ Y` that is not `Y`-complete. This part of the
development proves that if a path `P` of `C` has ends adjacent to `v` of opposite wheel parity, then
`v` has a neighbour inside `P` or `P` is a single edge. This file proves it. The proof fixes the
path, picks a minimal anticonnected `Y' ⊆ Y` with an odd number of `Y'`-complete edges on it, and
splits on whether `v` has a neighbour in the far part of the rim. Both branches end in
contradictions, proved in other files. With this, the theorem on vertices with rim neighbours of
opposite parity follows.

## Main results

* `arc_has_interior_neighbour`: the main result

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*}

/-! ### Two facts about reversing the rim -/

/-- A wheel stays a wheel when the rim is read the other way round. -/
private theorem isWheel_reverse {G : SimpleGraph V} {C : List V} {Y : Set V}
    (hw : IsWheel G C Y) : IsWheel G C.reverse Y := by
  obtain ⟨hC, hlen, hne, hanti, hdisj, a, b, c, d, ha, hb, hc, hd, hab, hcd, e1, e2, e3, e4⟩ :=
    hw
  refine ⟨isHoleList_reverse hC, ?_, hne, hanti, ?_,
    a, b, c, d, List.mem_reverse.mpr ha, List.mem_reverse.mpr hb, List.mem_reverse.mpr hc,
    List.mem_reverse.mpr hd, hab, hcd, e1, e2, e3, e4⟩
  · rwa [holeLength_reverse]
  · intro w hw'
    exact hdisj w (List.mem_reverse.mp hw')

/-- The number of `Z`-complete edges on an arc does not depend on the direction in which the arc
is traversed. -/
private theorem arcCount_rev {G : SimpleGraph V} {Z : Set V} {C C₂ : List V} :
    ∀ (L k k₂ : ℕ),
      (∀ t, t < L → (CycEdge G Z C₂ (k₂ + t) ↔
        CycEdge G Z C (k + (L - 1 - t)))) →
      arcCount G Z C₂ k₂ L = arcCount G Z C k L := by
  intro L
  induction L with
  | zero => intro k k₂ _; rw [arcCount_zero, arcCount_zero]
  | succ L ih =>
      intro k k₂ h
      have e1 : arcCount G Z C₂ k₂ (L + 1)
          = arcCount G Z C₂ k₂ L + arcCount G Z C₂ (k₂ + L) 1 :=
        arcCount_split Z k₂ L 1
      have e2 : arcCount G Z C k (L + 1)
          = arcCount G Z C k 1 + arcCount G Z C (k + 1) L := by
        have h2 := arcCount_split (G := G) (C := C) Z k 1 L
        rwa [show 1 + L = L + 1 from by omega] at h2
      have hhead : arcCount G Z C₂ (k₂ + L) 1
          = arcCount G Z C k 1 := by
        have hL := h L (by omega)
        simp only [show L + 1 - 1 - L = 0 from by omega, Nat.add_zero] at hL
        by_cases hc : CycEdge G Z C₂ (k₂ + L)
        · rw [arcCount_one_pos hc, arcCount_one_pos (hL.mp hc)]
        · rw [arcCount_one_neg hc,
            arcCount_one_neg (fun hh => hc (hL.mpr hh))]
      have htail : arcCount G Z C₂ k₂ L
          = arcCount G Z C (k + 1) L := by
        refine ih (k + 1) k₂ (fun t ht => ?_)
        have h3 := h t (by omega)
        rwa [show k + (L + 1 - 1 - t) = k + 1 + (L - 1 - t) from by omega] at h3
      omega

/-! ### Contradiction once the complete edge starts at an even offset -/

/-- When the unique `Y'`-complete edge on the arc starts at an even offset `s`, splitting on
whether `v` has a far rim neighbour yields a contradiction. -/
private theorem core [Finite V] {G : SimpleGraph V} (hG : InF6 G)
    {C : List V} {Y Y' : Set V} {v : V} {D : ℕ → V} {k n L s : ℕ}
    (hw : IsWheel G C Y)
    (hC : IsHoleList G C) (hn : 0 < C.length) (hnn : C.length = n) (hn6 : 6 ≤ n)
    (hneven : Even n)
    (hD : ∀ t : ℕ, C[(k + t) % C.length]? = some (D t))
    (hvC : v ∉ C)
    (hL1 : 2 ≤ L) (hL2 : L + 2 ≤ n) (hLeven : Even L)
    (hvD : ∀ t, t ≤ L → (G.Adj v (D t) ↔ (t = 0 ∨ t = L)))
    (hY'Y : Y' ⊆ Y) (hY'anti : AnticonnectedSet G Y') (hvY' : v ∉ Y')
    (hvZ : ¬ VertexComplete G v Y') (hCY' : ∀ w ∈ C, w ∉ Y')
    (hmin : ∀ Z : Set V, Z ⊆ Y' → AnticonnectedSet G Z →
      Odd (arcCount G Z C k L) → ¬ VertexComplete G v Z → Z = Y')
    (hseven : Even s) (hsL : s + 1 ≤ L)
    (hcs : VertexComplete G (D s) Y') (hcs1 : VertexComplete G (D (s + 1)) Y')
    (honly : ∀ t, t ≤ L → VertexComplete G (D t) Y' → (t = s ∨ t = s + 1)) :
    False := by
  classical
  have := Fintype.ofFinite V
  have ⟨⟨⟨⟨hBerge, _⟩, _⟩, _⟩, _⟩ := hG
  have hsL' : s + 1 < L := by
    rw [Nat.even_iff] at hLeven hseven
    omega
  obtain ⟨hn4, hfar⟩ :=
    exists_far_complete_vertex hBerge hw hY'Y hC hn hD hnn hL1 hL2 hLeven hseven hsL honly
  by_cases hyes : ∃ t, L + 2 ≤ t ∧ t ≤ n - 2 ∧ G.Adj v (D t)
  · exact false_of_far_neighbour hG hC hn hn6 hD hnn hvC hL1 hL2 hLeven
      hn4 hvD hY'anti hvY' hvZ hCY' hseven hsL' hcs hcs1 honly hfar hyes
  · push Not at hyes
    exact false_of_no_far_neighbour hG hC hn hneven hD hnn hvC hL1 hLeven
      hn4 hvD hY'anti hvY' hvZ hCY' hmin hseven hsL' hcs hcs1 honly hfar hyes

/-- Reversing the rim reduces an odd offset `s` to the even offset `L - s - 1`. -/
private theorem core_of_odd_offset [Finite V] {G : SimpleGraph V} (hG : InF6 G)
    {C : List V} {Y Y' : Set V} {v : V} {D : ℕ → V} {k L s : ℕ}
    (hw : IsWheel G C Y)
    (hC : IsHoleList G C) (hn : 0 < C.length) (h6 : 6 ≤ C.length) (hneven : Even C.length)
    (hD : ∀ t : ℕ, C[(k + t) % C.length]? = some (D t))
    (hvC : v ∉ C)
    (hL2 : 2 ≤ L) (hLn : L + 2 ≤ C.length) (hLeven : Even L)
    (hvD : ∀ t, t ≤ L → (G.Adj v (D t) ↔ (t = 0 ∨ t = L)))
    (hY'Y : Y' ⊆ Y) (hY'anti : AnticonnectedSet G Y') (hvY' : v ∉ Y')
    (hvZ : ¬ VertexComplete G v Y') (hCY' : ∀ w ∈ C, w ∉ Y')
    (hmin : ∀ Z : Set V, Z ⊆ Y' → AnticonnectedSet G Z →
      Odd (arcCount G Z C k L) → ¬ VertexComplete G v Z → Z = Y')
    (hse : ¬ Even s) (hs1 : s + 1 ≤ L)
    (hcs : VertexComplete G (D s) Y') (hcs1 : VertexComplete G (D (s + 1)) Y')
    (honly : ∀ t, t ≤ L → VertexComplete G (D t) Y' → (t = s ∨ t = s + 1)) :
    False := by
  obtain ⟨k₂, D₂, hD₂, hrel⟩ := exists_reverse_rim (C := C) (D := D) (k := k) hn rfl hD L
  have hlen₂ : C.reverse.length = C.length := List.length_reverse
  have hn₂ : 0 < C.reverse.length := by rw [hlen₂]; exact hn
  have hD₂rel : ∀ t, t ≤ L → D₂ t = D (L - t) := fun t ht =>
    hrel t (L - t) (by rw [show t + (L - t) = L from by omega])
  have hsodd : s % 2 = 1 := Nat.not_even_iff.mp hse
  have hLe : L % 2 = 0 := Nat.even_iff.mp hLeven
  have hvD₂ : ∀ t, t ≤ L → (G.Adj v (D₂ t) ↔ (t = 0 ∨ t = L)) := by
    intro t ht
    rw [hD₂rel t ht, hvD (L - t) (by omega)]
    constructor <;> rintro (h | h)
    · exact Or.inr (by omega)
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)
    · exact Or.inl (by omega)
  have hcs₂ : VertexComplete G (D₂ (L - s - 1)) Y' := by
    rw [hD₂rel (L - s - 1) (by omega), show L - (L - s - 1) = s + 1 from by omega]; exact hcs1
  have hcs1₂ : VertexComplete G (D₂ (L - s - 1 + 1)) Y' := by
    rw [hD₂rel (L - s - 1 + 1) (by omega), show L - (L - s - 1 + 1) = s from by omega]; exact hcs
  have honly₂ : ∀ t, t ≤ L → VertexComplete G (D₂ t) Y' →
      (t = L - s - 1 ∨ t = L - s - 1 + 1) := by
    intro t ht hcomp
    rw [hD₂rel t ht] at hcomp
    rcases honly (L - t) (by omega) hcomp with h | h <;> omega
  have hmin₂ : ∀ Z : Set V, Z ⊆ Y' → AnticonnectedSet G Z →
      Odd (arcCount G Z C.reverse k₂ L) → ¬ VertexComplete G v Z → Z = Y' := by
    intro Z hZ hZa hZodd hZv
    refine hmin Z hZ hZa ?_ hZv
    have heq : arcCount G Z C.reverse k₂ L = arcCount G Z C k L := by
      refine arcCount_rev L k k₂ (fun t ht => ?_)
      have ha₂ : C.reverse[(k₂ + t) % C.reverse.length]? = some (D₂ t) := hD₂ t
      have hb₂ : C.reverse[(k₂ + t + 1) % C.reverse.length]? = some (D₂ (t + 1)) := by
        have h4 := hD₂ (t + 1)
        have hidx : k₂ + (t + 1) = k₂ + t + 1 := by omega
        rwa [hidx] at h4
      have ha : C[(k + (L - 1 - t)) % C.length]? = some (D (L - 1 - t)) := hD (L - 1 - t)
      have hb : C[(k + (L - 1 - t) + 1) % C.length]? = some (D (L - t)) := by
        have h4 := hD (L - t)
        have hidx : k + (L - t) = k + (L - 1 - t) + 1 := by omega
        rwa [hidx] at h4
      have hsub : L - (t + 1) = L - 1 - t := by omega
      rw [cycEdge_iff_edgeComplete ha₂ hb₂, cycEdge_iff_edgeComplete ha hb,
        hD₂rel t (by omega), hD₂rel (t + 1) (by omega), hsub]
      exact ⟨fun h => edgeComplete_symm h, fun h => edgeComplete_symm h⟩
    rwa [heq] at hZodd
  refine core hG (isWheel_reverse hw) (isHoleList_reverse hC) hn₂ hlen₂ h6 hneven
    hD₂ (fun h => hvC (List.mem_reverse.mp h)) hL2 hLn hLeven hvD₂ hY'Y hY'anti hvY' hvZ
    (fun w hwC h => hCY' w (List.mem_reverse.mp hwC) h) hmin₂ ?_ (by omega) hcs₂ hcs1₂ honly₂
  rw [Nat.even_iff]
  omega

/-! ### Main result -/

/-- Let `G` be in `F₆` and `(C, Y)` a wheel, and let `v` be off `C ∪ Y` and not `Y`-complete. Then
`ArcHasInteriorNeighbour G C Y v` holds: every rim path whose ends are adjacent to `v` and have
opposite wheel parity either is a single edge or has an interior vertex adjacent to `v`. -/
theorem arc_has_interior_neighbour [Finite V] {G : SimpleGraph V} (hG : InF6 G)
    {C : List V} {Y : Set V} (hw : IsWheel G C Y) {v : V}
    (hvC : v ∉ C) (hvY : v ∉ Y) (hvnc : ¬ VertexComplete G v Y) :
    ArcHasInteriorNeighbour G C Y v := by
  classical
  have := Fintype.ofFinite V
  intro k L x y hL1 hLn hx hy hvx hvy hint hopp
  by_contra hLne
  have hL2 : 2 ≤ L := by omega
  have ⟨⟨⟨⟨hBerge, _⟩, _⟩, _⟩, _⟩ := hG
  have hC : IsHoleList G C := hw.isHoleList
  have h6 : 6 ≤ C.length := hw.six_le_holeLength
  have hn : 0 < C.length := by omega
  have hneven : Even C.length := by
    have h := hBerge.even_of_isHoleList hC
    rwa [holeLength] at h
  obtain ⟨D, hD⟩ := rim_exists (C := C) hn k
  have hx0 : D 0 = x := by
    have h := hD 0
    rw [Nat.add_zero] at h
    exact (Option.some_injective _ (hx.symm.trans h)).symm
  have hyL : D L = y := (Option.some_injective _ (hy.symm.trans (hD L))).symm
  have hvD : ∀ t, t ≤ L → (G.Adj v (D t) ↔ (t = 0 ∨ t = L)) := by
    intro t ht
    constructor
    · intro hadj
      by_contra hcon
      push Not at hcon
      refine hint t (by omega) (by omega) ⟨D t, hD t, ?_⟩
      intro z hz
      rw [Set.mem_singleton_iff] at hz
      subst hz
      exact hadj.symm
    · rintro (rfl | rfl)
      · rw [hx0]; exact hvx
      · rw [hyL]; exact hvy
  have hLeven : Even L := even_of_rimArcHole hBerge hC hn hD rfl hL2 hLn hvC hvD
  have hodd : Odd (arcCount G Y C k L) := odd_arcCount hBerge hw hn hx hy hopp
  obtain ⟨Y', hY'Y, hY'anti, hY'odd, hvZ, hmin⟩ :=
    exists_minimal_odd_arcCount hw.anticonnected hvnc hodd
  have hvY' : v ∉ Y' := fun h => hvY (hY'Y h)
  have hCY' : ∀ w ∈ C, w ∉ Y' := fun w hwC h => hw.notMem w hwC (hY'Y h)
  obtain ⟨s, hs1, hcs, hcs1, honly⟩ :=
    exists_unique_complete_edge_of_minimal hBerge hC hn hD rfl hL2 hLn hvC hvY' hY'anti hCY' hvD
        hvZ hY'odd
  by_cases hse : Even s
  · exact core hG hw hC hn rfl h6 hneven hD hvC hL2 hLn hLeven hvD hY'Y hY'anti hvY' hvZ
      hCY' hmin hse hs1 hcs hcs1 honly
  · exact core_of_odd_offset hG hw hC hn h6 hneven hD hvC hL2 hLn hLeven hvD hY'Y hY'anti hvY'
      hvZ hCY' hmin hse hs1 hcs hcs1 honly

end PaperLib.PerfectGraph

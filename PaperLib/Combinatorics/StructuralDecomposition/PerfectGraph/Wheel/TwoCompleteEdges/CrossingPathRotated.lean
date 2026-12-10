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
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.OddWheel.Attachment.CyclicPositions
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.TwoCompleteEdges.CrossingPath
import Mathlib.Tactic.TypeStar

/-!
# Paths across a hole with two complete edges, at any offset

Let `G` be in `F₆`, and let `D` be a hole of length at least six with an anticonnected set `Y`
disjoint from it. Suppose the `Y`-complete vertices of `D` are exactly the ends of two disjoint
edges. The result on such holes says that a path joining the two gaps between these edges contains a
`Y`-complete vertex, if it avoids `Y` and its internal vertices have no neighbours on the hole other
than its ends. That result numbers the hole so that one of the complete edges joins its last and
first positions. This file restates it for a hole numbered from any position `b`, using the cyclic
indexing `cyc D`.

## Main results

* `clean_path_hits_yComplete`: the result at any offset

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] [DecidableEq V] in
/-- The full turn `arc D b n` of the rim is a duplicate-free list. -/
private theorem rot_nodup {G : SimpleGraph V} {D : List V} (hD : IsHoleList G D)
    (hpos : 0 < D.length)
    (b : ℕ) : (cycArc D hpos b D.length).Nodup := by
  refine List.Nodup.map_on ?_ List.nodup_range
  intro s hs t ht hst
  rw [List.mem_range] at hs ht
  have h' : s % D.length = t % D.length :=
    Nat.ModEq.add_left_cancel' b (cyc_inj hD hpos hst)
  rw [Nat.mod_eq_of_lt hs, Nat.mod_eq_of_lt ht] at h'
  exact h'

omit [DecidableEq V] [Fintype V] in
/-- Let `G` be in `F₆`, let `D` be a hole of length `n ≥ 6`, and let `Y` be anticonnected and
disjoint from `D`. Suppose that, counting from position `b`, the `Y`-complete vertices of `D` are
exactly those at positions `n - 1, 0, i - 1, i`. Let `F` be a path avoiding `Y` from the vertex at
position `h - 1` to the vertex at position `j - 1`, where `1 < h < i` and `i + 1 < j < n`, such that
its internal vertices have no neighbours in `D` other than the ends of `F`. Then some vertex of `F`
is `Y`-complete. -/
theorem clean_path_hits_yComplete [Finite V] {G : SimpleGraph V} (hG : InF6 G)
    {D : List V} (hD : IsHoleList G D) (hpos : 0 < D.length) (hn6 : 6 ≤ D.length)
    {Y : Set V} (hYD : ∀ y ∈ Y, y ∉ D) (hYanti : AnticonnectedSet G Y)
    (b : ℕ) {h i j : ℕ} (hh : 1 < h) (hhi : h < i) (hij : i + 1 < j) (hjn : j < D.length)
    (hYc : ∀ w ∈ D, (VertexComplete G w Y ↔
      (w = cyc D hpos (b + (D.length - 1)) ∨ w = cyc D hpos b ∨
        w = cyc D hpos (b + (i - 1)) ∨ w = cyc D hpos (b + i))))
    {F : List V}
    (hF : IsPathFrom G F (cyc D hpos (b + (h - 1))) (cyc D hpos (b + (j - 1))))
    (hFY : ∀ w ∈ F, w ∉ Y)
    (hFC : ∀ x ∈ interior F, ∀ w ∈ D,
      w ≠ cyc D hpos (b + (h - 1)) → w ≠ cyc D hpos (b + (j - 1)) → ¬ G.Adj x w) :
    ∃ w ∈ F, VertexComplete G w Y := by
  have := Fintype.ofFinite V
  classical
  set E : List V := cycArc D hpos b D.length with hE
  have hElen : E.length = D.length := cycArc_length hpos b D.length
  have hEget : ∀ (t : ℕ) (ht : t < E.length), E[t]'ht = cyc D hpos (b + t) := by
    intro t ht
    exact cycArc_getElem hpos ht
  have hEmem : ∀ w ∈ E, w ∈ D := by
    intro w hw
    obtain ⟨t, ht, hte⟩ := (mem_cycArc hpos).mp hw
    rw [← hte]
    exact cyc_mem hpos _
  refine crossing_path_hits_yComplete G hG E D.length h i j hElen hn6 hh hhi
      hij hjn
    (rot_nodup hD hpos b) ?_ ?_ Y ?_ hYanti ?_ F ?_ hFY ?_
  · -- the cycle edges
    intro s t hs ht hcase
    rw [hEget s hs, hEget t ht, cyc_adj hD hpos]
    rw [hElen] at hcase
    rcases hcase with hcase | hcase
    · left
      have ht' : t ≡ s + 1 [MOD D.length] := by rw [hcase]; exact Nat.mod_modEq _ _
      have hmod := Nat.ModEq.add_left b ht'
      rw [← Nat.add_assoc] at hmod
      exact hmod
    · right
      have hs' : s ≡ t + 1 [MOD D.length] := by rw [hcase]; exact Nat.mod_modEq _ _
      have hmod := Nat.ModEq.add_left b hs'
      rw [← Nat.add_assoc] at hmod
      exact hmod
  · -- no chords: `D` is an induced hole
    intro s t hs ht hadj
    rw [hElen] at hs ht
    rw [hEget s (by rw [hElen]; exact hs), hEget t (by rw [hElen]; exact ht),
      cyc_adj hD hpos] at hadj
    rw [hElen]
    left
    rcases hadj with hadj | hadj
    · left
      have h1 : (b + t) ≡ (b + (s + 1)) [MOD D.length] := by
        rw [← Nat.add_assoc]; exact hadj
      have h2 : t ≡ s + 1 [MOD D.length] := Nat.ModEq.add_left_cancel' b h1
      rw [Nat.ModEq, Nat.mod_eq_of_lt ht] at h2
      exact h2
    · right
      have h1 : (b + s) ≡ (b + (t + 1)) [MOD D.length] := by
        rw [← Nat.add_assoc]; exact hadj
      have h2 : s ≡ t + 1 [MOD D.length] := Nat.ModEq.add_left_cancel' b h1
      rw [Nat.ModEq, Nat.mod_eq_of_lt hs] at h2
      exact h2
  · -- `Y` is disjoint from the rim
    intro y hy hmem
    exact hYD y hy (hEmem y hmem)
  · -- the four `Y`-complete vertices
    intro w hw
    rw [hYc w (hEmem w hw)]
    rw [hEget _ (by rw [hElen]; omega), hEget _ (by rw [hElen]; omega),
      hEget _ (by rw [hElen]; omega), hEget _ (by rw [hElen]; omega)]
    rw [Nat.add_zero]
  · -- the ends of `F`
    rw [hEget _ (by rw [hElen]; omega), hEget _ (by rw [hElen]; omega)]
    exact hF
  · -- the interior of `F` has no rim neighbours besides its ends
    intro x hx w hw hw1 hw2
    rw [hEget _ (by rw [hElen]; omega)] at hw1
    rw [hEget _ (by rw [hElen]; omega)] at hw2
    exact hFC x hx w (hEmem w hw) hw1 hw2

end PaperLib.PerfectGraph

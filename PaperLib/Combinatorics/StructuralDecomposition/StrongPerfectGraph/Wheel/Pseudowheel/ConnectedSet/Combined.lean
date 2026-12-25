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
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.Pseudowheel.CoveringSubpath
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.Pseudowheel.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Positions
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.Pseudowheel.Basic
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.Pseudowheel.CompleteRange
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.Pseudowheel.ConnectedSet.CompleteMember
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.Pseudowheel.ConnectedSet.UncoveredPath
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.Pseudowheel.Shortcut
import Mathlib.Tactic.TypeStar

/-!
# Every attaching set has a covering subpath

Let `(X, Y, P)` be an optimal pseudowheel in the class `F₇`, where `P = p₁-⋯-pₙ`. This file shows
that every connected set outside it without `Y`-complete vertices has a covering subpath. Suppose
this fails and let `F` be a smallest counterexample. Let the `Y`-complete vertices of `P` other than
`p₁` be between the positions `i` and `j`.

If some vertex of `F` is `X`-complete, then no vertex of `F` has a neighbour strictly between `p₁`
and the vertex at position `j`. So `F` has a neighbour at `p₁` and one from position `j` on. If no
vertex of `F` is `X`-complete, then `F` has a neighbour before some `Y`-complete vertex and another
one after it. In both cases `F` is the vertex set of a path between two vertices with these
neighbours. It follows that one end of the path has all its neighbours up to position `i`, the other
one from position `j` on, and the other vertices have none. In the second case this uses that
`(X, Y, P)` is optimal. So there is a hole that contains all `Y`-complete edges of `P`, which is
impossible.

## Main results

* `OptimalPseudowheel.hasCoveringSubpath`: every attaching set has a covering subpath

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51 (statement 18.6)
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*} [Finite V] {G : SimpleGraph V} {X Y F : Set V} {P R : List V} {p₁ pₙ f g : V}
  {i j a b : ℕ}

/-- Suppose no vertex of `R` is `X`-complete, the first neighbour of `f` is at position `a`, the
last neighbour of `g` is at position `b`, and some `Y`-complete vertex is strictly between them.
Then `a < i` and `j < b`. -/
private theorem IsUncoveredPath.first_lt_and_lt_last (h : IsUncoveredPath G X Y P p₁ pₙ i j R f g)
    (hX : ∀ u ∈ R, ¬ VertexComplete G u X) (ha : IsLeast (positions P (G.Adj f)) a)
    (hb : IsGreatest (positions P (G.Adj g)) b) {s : ℕ}
    (hs : s ∈ positions P (VertexComplete G · Y)) (has : a < s) (hsb : s < b) :
    a < i ∧ j < b := by
  have hn := h.succ_lt_length
  have hi2 := h.two_le
  have hij := h.add_three_le
  have hR2 := h.two_le_length
  have hbl := lt_length_of_mem_positions hb.1
  by_cases h5 : b + 2 ≤ a + P.length
  swap
  · omega
  have key := fun {t : ℕ} (ht : t < P.length) => h.lt_and_lt_of_shortcut (t := t)
    h.toIsAttachingSet h.isPathFrom_inside (fun _ => id) hX hbl
    (fun u hu _ => adj_iff_of_isLeast ha fun huf t ht =>
      has.trans_le (h.le_of_adj_of_gt hb.1 hs hsb u hu huf t ht))
    (fun u hu _ => adj_iff_of_isGreatest hb fun hug t ht =>
      (h.le_of_adj_of_lt ha.1 hs has u hu hug t ht).trans_lt hsb)
    (by omega) hs.fst has hsb hs.snd ht
  exact ⟨(key (by omega) h.vertexComplete_left (by omega)).1,
    (key (by omega) h.vertexComplete_right (by omega)).2⟩

/-- An optimal pseudowheel in the class `F₇` has no smallest attaching set without a covering
subpath. -/
private theorem IsMinimalUncoveredSet.false (hF : IsMinimalUncoveredSet G X Y P F)
    (h : OptimalPseudowheel G X Y P p₁ pₙ) (hr : IsCompleteRange G Y P i j) (hG : InF7 G) :
    False := by
  have hi2 := hr.two_le
  have hij := hr.add_three_le
  have hn := hr.succ_lt_length
  have hi : i ∈ positions P (VertexComplete G · Y) := ⟨_, hr.vertexComplete_left⟩
  have hj : j ∈ positions P (VertexComplete G · Y) := ⟨_, hr.vertexComplete_right⟩
  obtain ⟨f, hf, c, hfc, s, hs, hcs, hcase⟩ :=
    exists_adj_of_not_hasCoveringSubpath hF.not_hasCoveringSubpath h.isPathList.ne_nil
  by_cases hX : ∃ g ∈ F, VertexComplete G g X
  · -- All neighbours of `F` other than `p₁` are from position `j` on.
    obtain ⟨g, hg, hgX⟩ := hX
    have hlate : ∀ u ∈ F, ∀ t ∈ positions P (G.Adj u), t = 0 ∨ j ≤ t := by
      intro u hu t ht
      by_contra! hno
      obtain ⟨R, -, hR⟩ := hF.exists_isUncoveredPath h hr hG hu hg fun F' huF' hgF' hcov => by
        rcases hcov.eq_zero_or_le hgF' hgX hj hn with h0 | hle
        · exact hno.1 (h0 u huF' t ht)
        · exact hno.2.not_ge (hle u huF' t ht)
      exact hR.false_of_vertexComplete hgX ht (Nat.pos_of_ne_zero hno.1) hno.2
    obtain ⟨w, hw, k, hwk, hk0⟩ : ∃ w ∈ F, ∃ k ∈ positions P (G.Adj w), 0 < k :=
      hcase.elim (fun ⟨w, hw, k, hwk, hsk⟩ => ⟨w, hw, k, hwk, Nat.zero_lt_of_lt hsk⟩) And.right
    have hjk := (hlate w hw k hwk).resolve_left hk0.ne'
    have hsj := hr.eq_zero_or_mem s hs
    obtain rfl : c = 0 := (hlate f hf c hfc).resolve_right (by omega)
    obtain ⟨R, hRF, hR⟩ := hF.exists_isUncoveredPath h hr hG hf hw fun F' hfF' hwF' hcov => by
      have := hcov.le_of_lt hi (by omega) hfF' hfc hwF' hwk
      omega
    refine hR.false_of_adj (hR.le_of_adj_of_lt hfc hi (by omega))
      (fun u hu huf t ht => (hlate u (hRF u hu) t ht).resolve_left fun he => ?_)
      ⟨_, List.getElem_mem hfc.fst, hfc.snd⟩ ⟨_, List.getElem_mem hwk.fst, hwk.snd⟩
    have := hR.le_of_adj_of_gt hwk hi (by omega) u hu huf t ht
    omega
  · obtain ⟨g, hg, k, hgk, hsk⟩ := hcase.resolve_right fun hc => hX hc.1
    obtain ⟨R, hRF, hR⟩ := hF.exists_isUncoveredPath h hr hG hf hg fun F' hfF' hgF' hcov =>
      hsk.not_ge (hcov.le_of_lt hs hcs hfF' hfc hgF' hgk)
    have hexf : ∃ x ∈ P, G.Adj f x := ⟨_, List.getElem_mem hfc.fst, hfc.snd⟩
    have hexg : ∃ x ∈ P, G.Adj g x := ⟨_, List.getElem_mem hgk.fst, hgk.snd⟩
    obtain ⟨a, ha⟩ := exists_isLeast_positions hexf
    obtain ⟨b, hb⟩ := exists_isGreatest_positions hexg
    obtain ⟨hai, hjb⟩ := hR.first_lt_and_lt_last (fun u hu huX => hX ⟨u, hRF u hu, huX⟩) ha hb
      hs ((ha.2 hfc).trans_lt hcs) (hsk.trans_le (hb.2 hgk))
    exact hR.false_of_adj (hR.le_of_adj_of_lt ha.1 hi hai) (hR.le_of_adj_of_gt hb.1 hj hjb)
      hexf hexg

/-- Let `(X, Y, P)` be an optimal pseudowheel in the class `F₇`. Then every connected set outside it
without `Y`-complete vertices has a covering subpath. This is statement 18.6 of Chudnovsky,
Robertson, Seymour and Thomas (2006). -/
theorem OptimalPseudowheel.hasCoveringSubpath (h : OptimalPseudowheel G X Y P p₁ pₙ) (hG : InF7 G)
    (hF : IsAttachingSet G X Y P F) : HasCoveringSubpath G X Y P F := by
  by_contra hne
  obtain ⟨F₀, hF₀⟩ := hF.exists_isMinimalUncoveredSet hne
  obtain ⟨i, j, hr⟩ := h.exists_isCompleteRange hG
  exact hF₀.false h hr hG

end PaperLib.PerfectGraph

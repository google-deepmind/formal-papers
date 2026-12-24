/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.OddCompleteEdges.OptimalCounterexample
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.OddCompleteEdges.MarkedIndices
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Adjacency
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathExtraction
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.OddCompleteEdges.CrossPairParity
import Mathlib.Tactic.TypeStar

/-!
# Marks for the two deleted sets

Away from the first vertex, no vertex of the path is complete to both `X \ {x₁}` and `X \ {x₂}`.
Vertices with different marks are not adjacent.

## Main results

* `marks_disjoint`: the two marks are disjoint
* `cross_nonadjacent`: differently marked vertices are not adjacent

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*}
/-- Let `c` be a counterexample in which `p₁` is the only `X`-complete vertex of the path, and let
`x₁ ≠ x₂`. If the vertex at index `i` is complete to both `X \ {x₁}` and `X \ {x₂}`, then `i = 0`.
-/
theorem marks_disjoint (G : SimpleGraph V) {z : V} (c : EvenEdgeCounterexample G z)
    (hfirst : ∀ w ∈ c.core.p, (VertexComplete G w c.X ↔ w = c.core.p₁))
    (x₁ x₂ : V) (hne : x₁ ≠ x₂) (i : ℕ)
    (hA : CompleteAtIndex G (c.X \ {x₁}) c.core.p i)
    (hB : CompleteAtIndex G (c.X \ {x₂}) c.core.p i) : i = 0 := by
  classical
  obtain ⟨hi, hiA⟩ := hA
  obtain ⟨_, hiB⟩ := hB
  have hiX : VertexComplete G (c.core.p[i]'hi) c.X := by
    intro x hx
    by_cases he : x = x₁
    · exact hiB x ⟨hx, fun he₂ => hne (he.symm.trans he₂)⟩
    · exact hiA x ⟨hx, he⟩
  have he := (hfirst _ (List.getElem_mem hi)).mp hiX
  have hpos := path_length_pos c.core.isPathFrom.isPathList
  have h0 := getElem_zero_of_head? c.core.isPathFrom.head?_eq hpos
  exact c.core.isPathFrom.nodup.getElem_inj_iff.mp (he.trans h0.symm)

/-- Let `G` be in `F₇`, and let `c` be an optimal counterexample to the odd edge count theorem, with
path `P = p₁-⋯-pₙ`, anticonnected sets `X`, `Y` and outside vertex `z`, such that `p₁` is the only
`X`-complete vertex of `P`. Let `x₁ ≠ x₂` be in `X` with both deleted sets giving odd counts of
complete edges. Then for positive indices `a` and `b`, if `p[a]` is complete to `X \ {x₁}` and
`p[b]` is complete to `X \ {x₂}`, they are not adjacent. -/
theorem cross_nonadjacent [Finite V] (G : SimpleGraph V) (hG : IsBerge G) (z : V)
    (c : EvenEdgeCounterexample G z)
    (hfirst : ∀ w ∈ c.core.p, (VertexComplete G w c.X ↔ w = c.core.p₁))
    (x₁ x₂ : V) (hx₁ : x₁ ∈ c.X) (hx₂ : x₂ ∈ c.X) (hne : x₁ ≠ x₂)
    (hodd₁ : Odd {e : Sym2 V | ∃ u ∈ c.core.p, ∃ v ∈ c.core.p,
      e = s(u, v) ∧ EdgeComplete G (c.X \ {x₁}) u v}.ncard)
    (hodd₂ : Odd {e : Sym2 V | ∃ u ∈ c.core.p, ∃ v ∈ c.core.p,
      e = s(u, v) ∧ EdgeComplete G (c.X \ {x₂}) u v}.ncard) :
    ∀ a b, 0 < a → 0 < b →
      ∀ (ha : a < c.core.p.length) (hb : b < c.core.p.length),
      CompleteAtIndex G (c.X \ {x₁}) c.core.p a →
      CompleteAtIndex G (c.X \ {x₂}) c.core.p b →
      ¬ G.Adj (c.core.p[a]'ha) (c.core.p[b]'hb) := by
  classical
  obtain ⟨Q, hQ, hQX⟩ :=
    exists_isPathFrom_of_connected c.anticonnectedSet_X hx₁ hx₂
  have hsep := marks_disjoint G c hfirst x₁ x₂ hne
  have hpos := path_length_pos c.core.isPathFrom.isPathList
  have h0 := getElem_zero_of_head? c.core.isPathFrom.head?_eq hpos
  have hnotX (i : ℕ) (hi : i < c.core.p.length) (hip : 0 < i) :
      ¬ VertexComplete G (c.core.p[i]'hi) c.X := by
    intro hc
    have he := (hfirst _ (List.getElem_mem hi)).mp hc
    have := c.core.isPathFrom.nodup.getElem_inj_iff.mp (he.trans h0.symm)
    omega
  have pair (a b : ℕ) (hap : 0 < a) (hbp : 0 < b)
      (ha : a < c.core.p.length) (hb : b < c.core.p.length)
      (haA : CompleteAtIndex G (c.X \ {x₁}) c.core.p a)
      (hbB : CompleteAtIndex G (c.X \ {x₂}) c.core.p b) :
      (¬ G.Adj (c.core.p[a]'ha) (c.core.p[b]'hb) → Odd (pathLength Q)) ∧
      (G.Adj (c.core.p[a]'ha) (c.core.p[b]'hb) → Even (pathLength Q)) := by
    have hab : a ≠ b := by
      rintro rfl
      have := hsep a haA hbB
      omega
    exact cross_pair_parity G hG c.X x₁ x₂ hne Q hQ hQX
      (c.core.p[a]'ha) (c.core.p[b]'hb) z
      (c.core.notMem_X _ (List.getElem_mem ha)) (c.core.notMem_X _ (List.getElem_mem hb))
      (fun he => hab (c.core.isPathFrom.nodup.getElem_inj_iff.mp he))
      haA.2 hbB.2
      (not_adj_of_vertexComplete_diff G c.X _ x₁ haA.2 (hnotX a ha hap))
      (not_adj_of_vertexComplete_diff G c.X _ x₂ hbB.2 (hnotX b hb hbp))
      (fun x hx => c.vertexComplete_z x (Or.inl hx))
      (c.core.vertexAnticomplete_z _ (List.getElem_mem ha))
      (c.core.vertexAnticomplete_z _ (List.getElem_mem hb))
      (fun he => c.core.z_notMem (Eq.mpr (congrArg (fun w : V => w ∈ c.core.p) he)
        (List.getElem_mem ha)))
      (fun he => c.core.z_notMem (Eq.mpr (congrArg (fun w : V => w ∈ c.core.p) he)
        (List.getElem_mem hb)))
  obtain ⟨i, hiA, hiA'⟩ :=
    exists_edge_index G (c.X \ {x₁}) c.core.p c.core.isPathFrom.isPathList hodd₁
  obtain ⟨j, hjB, hjB'⟩ :=
    exists_edge_index G (c.X \ {x₂}) c.core.p c.core.isPathFrom.isPathList hodd₂
  have hnij : ¬ G.Adj (c.core.p[i + 1]'hiA'.1) (c.core.p[j + 1]'hjB'.1) := by
    intro hadj
    rcases (c.core.isPathFrom.isPathList.adj_iff hiA'.1 hjB'.1).mp hadj with he | he
    · have hji : j = i + 1 := by omega
      have := hsep (i + 1) hiA' (hji ▸ hjB)
      omega
    · have hij : i = j + 1 := by omega
      have := hsep (j + 1) (hij ▸ hiA) hjB'
      omega
  have hQodd := (pair (i + 1) (j + 1) (by omega) (by omega) hiA'.1 hjB'.1 hiA' hjB').1 hnij
  intro a b hap hbp ha hb haA hbB hadj
  have hQeven := (pair a b hap hbp ha hb haA hbB).2 hadj
  exact (Nat.not_odd_iff_even.mpr hQeven) hQodd

end PaperLib.PerfectGraph

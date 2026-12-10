/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.Defs
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.RousselRubio.CompleteEdgeParity
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.RousselRubio.CompleteVertexNeighbour
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.Pseudowheel.OddEdgeCount.CompleteEdgesPrefix
import Mathlib.Tactic.TypeStar
import Cslib.Tactic.Membership

/-!
# Small parity facts for paths with complete ends

This file proves two parity facts that follow from the parity of complete edges and the result that
complete vertices see the interior. They are used around the uses of the odd edge count theorem in
the single vertex step.

## Main results

* `odd_complete_edges_of_complete_ends`: an odd path with complete ends
* `max_complete_index_even_of_even_edges`: the last complete position is even

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*}

/-- Let `G` be Berge and `X` anticonnected. Let `p` be an odd path off `X` whose ends are
`X`-complete. If some `X`-complete vertex `z` has no neighbour on `p`, then `p` has an odd number of
`X`-complete edges. -/
theorem odd_complete_edges_of_complete_ends [Finite V]
    (G : SimpleGraph V) (hG : IsBerge G) (X : Set V) (hX : AnticonnectedSet G X)
    (p : List V) (p₁ pₙ : V) (hp : IsPathFrom G p p₁ pₙ)
    (hodd : Odd (pathLength p)) (hpX : ∀ w ∈ p, w ∉ X)
    (hp₁X : VertexComplete G p₁ X) (hpₙX : VertexComplete G pₙ X)
    (z : V) (hzX : VertexComplete G z X)
    (hzanti : VertexAnticomplete G z {w : V | w ∈ p}) :
    Odd {e : Sym2 V | ∃ u ∈ p, ∃ v ∈ p,
      e = s(u, v) ∧ EdgeComplete G X u v}.ncard := by
  have := Fintype.ofFinite V
  classical
  set E : Set (Sym2 V) :=
    {e : Sym2 V | ∃ u ∈ p, ∃ v ∈ p,
      e = s(u, v) ∧ EdgeComplete G X u v}
  have hinfix : p <:+: p := (List.prefix_refl p).isInfix
  rcases (completeEdge_parity G hG X hX p
      hpX).1 p p₁ pₙ (Or.inl ⟨hp.1, hinfix⟩) hp hp₁X hpₙX with
      hpar | honly
  · rw [Nat.odd_iff, hpar, Nat.odd_iff.mp hodd]
  · by_cases hadj : G.Adj p₁ pₙ
    · have hset : E = {s(p₁, pₙ)} := by
        ext e
        constructor
        · rintro ⟨u, hu, v, hv, rfl, hE⟩
          have hu' := honly u hu hE.2.1
          have hv' := honly v hv hE.2.2
          rcases hu' with rfl | rfl <;> rcases hv' with rfl | rfl
          · exact False.elim (G.irrefl hE.1)
          · simp
          · simp
          · exact False.elim (G.irrefl hE.1)
        · intro he
          rw [Set.mem_singleton_iff] at he
          subst e
          exact ⟨p₁, (isPathFrom_ends_mem hp).1,
            pₙ, (isPathFrom_ends_mem hp).2,
            rfl, hadj, hp₁X, hpₙX⟩
      rw [hset]
      simp
    · have hnoedge : ¬ ∃ u ∈ p, ∃ v ∈ p, EdgeComplete G X u v := by
        rintro ⟨u, hu, v, hv, hE⟩
        have hu' := honly u hu hE.2.1
        have hv' := honly v hv hE.2.2
        rcases hu' with rfl | rfl <;> rcases hv' with rfl | rfl
        · exact G.irrefl hE.1
        · exact hadj hE.1
        · exact hadj hE.1.symm
        · exact G.irrefl hE.1
      obtain ⟨w, hw, hzw⟩ := exists_interior_adj_of_vertexComplete
        G hG X hX p p₁ pₙ hp hpX hodd hp₁X hpₙX hnoedge z hzX
      exact False.elim (hzanti w (interior_subset hw) hzw)

/-- Let `G` be Berge and `X` anticonnected. Let `p` be a path off `X` whose first vertex is
`X`-complete, and let `m` be the last position of an `X`-complete vertex. If some `X`-complete
vertex has no neighbour on `p` and `p` has an even number of `X`-complete edges, then `m` is even.
-/
theorem max_complete_index_even_of_even_edges [Finite V]
    (G : SimpleGraph V) (hG : IsBerge G) (X : Set V) (hX : AnticonnectedSet G X)
    (p : List V) (p₁ : V) (hp : IsPathList G p)
    (hhead : p.head? = some p₁) (hpX : ∀ w ∈ p, w ∉ X)
    (hp₁X : VertexComplete G p₁ X)
    (m : ℕ) (hm : m < p.length) (hmX : VertexComplete G (p[m]'hm) X)
    (hmax : ∀ (k : ℕ) (hk : k < p.length),
      VertexComplete G (p[k]'hk) X → k ≤ m)
    (z : V) (hzX : VertexComplete G z X)
    (hzanti : VertexAnticomplete G z {w : V | w ∈ p})
    (heven : Even {e : Sym2 V | ∃ u ∈ p, ∃ v ∈ p,
      e = s(u, v) ∧ EdgeComplete G X u v}.ncard) :
    Even m := by
  classical
  have := Fintype.ofFinite V
  rcases Nat.even_or_odd m with hmEven | hmOdd
  · exact hmEven
  · have hmpos : 0 < m := by
      rw [Nat.odd_iff] at hmOdd
      omega
    let q : List V := p.take (m + 1)
    have hqFrom₀ := isPathFrom_slice hp hmpos hm
    have hqFrom : IsPathFrom G q p₁ (p[m]'hm) := by
      have hpos : 0 < p.length := by omega
      have hp₀ : p[0]'hpos = p₁ := getElem_zero_of_head? hhead hpos
      simpa [q, hp₀] using hqFrom₀
    have hqlen : q.length = m + 1 := by simp only [q, List.length_take]; omega
    have hqodd : Odd (pathLength q) := by
      rw [pathLength.eq_1, hqlen]
      simpa using hmOdd
    have hqX : ∀ w ∈ q, w ∉ X :=
      fun w hw => hpX w (List.take_subset _ _ hw)
    have hzantiq : VertexAnticomplete G z {w : V | w ∈ q} := by
      intro w hw
      exact hzanti w (List.take_subset _ _ hw)
    have hqOddEdges := odd_complete_edges_of_complete_ends
      G hG X hX q p₁ (p[m]'hm) hqFrom hqodd hqX hp₁X hmX z hzX hzantiq
    have hEq := completeEdges_eq_take_of_last_complete G X p m hmax
    have hqEvenEdges : Even {e : Sym2 V | ∃ u ∈ q, ∃ v ∈ q,
        e = s(u, v) ∧ EdgeComplete G X u v}.ncard := by
      rw [← hEq]
      exact heven
    exact False.elim ((Nat.not_odd_iff_even.mpr hqEvenEdges) hqOddEdges)

end PaperLib.PerfectGraph

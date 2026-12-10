/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.RousselRubio.OddCompleteEdges.OptimalCounterexample
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.RousselRubio.CompleteVertexNeighbour
import Mathlib.Tactic.TypeStar

/-!
# Indices of complete vertices on the path

This file marks the positions of `X`-complete vertices on the path. A line is a shortest piece of
the path that meets two kinds of marks. Intervals between consecutive marks with no mark inside are
even, by the attachment parity lemma.

## Main definitions

* `CompleteAtIndex`: the vertex at index `i` is complete
* `IsMixedLine`: a shortest interval meeting both kinds of marks

## Main results

* `shorter_unique_not_odd`: a shorter counterexample is impossible
* `clean_interval_even`: intervals between marks are even
* `exists_edge_index`: an odd count gives a complete edge

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The index `i` is in range for the path `p` and `p[i]` is complete to `X`. -/
@[expose] def CompleteAtIndex (G : SimpleGraph V) (X : Set V) (p : List V) (i : ℕ) : Prop :=
  ∃ hi : i < p.length, VertexComplete G (p[i]'hi) X

/-- The interval from index `a` to index `b` is a shortest interval with an `A`-mark at one end and
a `B`-mark at the other. Indices start at zero. -/
@[expose] def IsMixedLine (A B : ℕ → Prop) (a b : ℕ) : Prop :=
  0 < a ∧ a < b ∧ ((A a ∧ B b) ∨ (B a ∧ A b)) ∧
    ∀ i, a < i → i < b → ¬ A i ∧ ¬ B i

omit [Fintype V] [DecidableEq V] in
/-- A path with just one complete vertex has no complete edge. -/
private theorem edges_empty_of_unique (G : SimpleGraph V) (X : Set V) (p : List V)
    (a : V) (h : ∀ w ∈ p, VertexComplete G w X → w = a) :
    {e : Sym2 V | ∃ u ∈ p, ∃ v ∈ p, e = s(u, v) ∧ EdgeComplete G X u v} = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  rintro e ⟨u, hu, v, hv, _, hadj, huc, hvc⟩
  rw [h u hu huc, h v hv hvc] at hadj
  exact G.irrefl hadj

omit [DecidableEq V] [Fintype V] in
/-- Let `c` be an optimal counterexample, and let `p` be a path shorter than its path. If `A` and
`B` are anticonnected with `A ∪ B` anticonnected, `a` is the only `A`-complete vertex of `p`, `b` is
the only `B`-complete vertex of `p`, and `z` is complete to `A ∪ B` with no neighbour on `p`, then
`p` does not have odd length. -/
theorem shorter_unique_not_odd [Finite V] (G : SimpleGraph V) (z : V)
    (c : EvenEdgeCounterexample G z) (hopt : IsOptimalCounterexample c)
    (A B : Set V) (hA : AnticonnectedSet G A) (hB : AnticonnectedSet G B)
    (hAB : AnticonnectedSet G (A ∪ B))
    (p : List V) (a b : V) (hp : IsPathFrom G p a b)
    (hlen : 1 < pathLength p) (hshort : p.length < c.core.p.length)
    (houtA : ∀ w ∈ p, w ∉ A) (houtB : ∀ w ∈ p, w ∉ B)
    (ha : VertexComplete G a A)
    (huniqA : ∀ w ∈ p, VertexComplete G w A → w = a)
    (huniqB : ∀ w ∈ p, VertexComplete G w B ↔ w = b)
    (hz : z ∉ A ∪ B) (hzcomp : VertexComplete G z (A ∪ B))
    (hzp : z ∉ p) (hzanti : VertexAnticomplete G z {w | w ∈ p}) :
    ¬ Odd (pathLength p) := by
  classical
  have := Fintype.ofFinite V
  intro hodd
  apply hopt.1
    { X := A, Y := B, hXa := hA, hYa := hB, hXYa := hAB, hz := hz, hzXY := hzcomp
      core := { p := p, p₁ := a, pₙ := b, hp := hp, hodd := hodd, hlong := hlen
                houtX := houtA, houtY := houtB, hp₁X := ha, hYuniq := huniqB
                hzP := hzp, hzanti := hzanti
                heven := by rw [edges_empty_of_unique G A p a huniqA]; simp } }
  exact hshort

omit [DecidableEq V] [Fintype V] in
/-- Let `G` be Berge, `X` anticonnected, and `p` a path off `X`. Let `z` be complete to `X` with no
neighbour on `p`. If `i + 1 < j`, both `p[i]` and `p[j]` are complete to `X`, and no vertex strictly
between them is, then `j - i` is even. -/
theorem clean_interval_even [Finite V] (G : SimpleGraph V) (hG : IsBerge G) (X : Set V)
    (hX : AnticonnectedSet G X) (p : List V) (hp : IsPathList G p)
    (hout : ∀ w ∈ p, w ∉ X) (z : V) (hzX : VertexComplete G z X)
    (hzanti : VertexAnticomplete G z {w | w ∈ p})
    (i j : ℕ) (hij : i + 1 < j) (hj : j < p.length)
    (hiX : CompleteAtIndex G X p i) (hjX : CompleteAtIndex G X p j)
    (hclean : ∀ k, i < k → k < j → ¬ CompleteAtIndex G X p k) :
    Even (j - i) := by
  classical
  have := Fintype.ofFinite V
  have hi : i < p.length := by omega
  let q := (p.drop i).take (j - i + 1)
  have hq := isPathFrom_slice hp (show i < j by omega) hj
  have hlen : pathLength q = j - i := by
    rw [pathLength, length_slice p (by omega) hj]
    omega
  have hmem : ∀ w ∈ q, ∃ k, ∃ hk : k < p.length, i ≤ k ∧ k ≤ j ∧ p[k]'hk = w := by
    intro w hw
    exact (mem_slice_iff p (by omega) hj).mp hw
  have hends : ∀ w ∈ q, VertexComplete G w X → w = p[i]'hi ∨ w = p[j]'hj := by
    intro w hw hc
    obtain ⟨k, hk, hki, hkj, rfl⟩ := hmem w hw
    have he : k = i ∨ k = j := by
      by_contra hn
      push Not at hn
      exact hclean k (by omega) (by omega) ⟨hk, hc⟩
    rcases he with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  have hnoedge : ¬ ∃ u ∈ q, ∃ v ∈ q, EdgeComplete G X u v := by
    rintro ⟨u, hu, v, hv, hadj, huc, hvc⟩
    rcases hends u hu huc with rfl | rfl <;>
      rcases hends v hv hvc with rfl | rfl
    · exact G.irrefl hadj
    · have := (path_adj_iff hp hi hj).mp hadj
      omega
    · have := (path_adj_iff hp hj hi).mp hadj
      omega
    · exact G.irrefl hadj
  apply Nat.not_odd_iff_even.mp
  intro hodd
  obtain ⟨w, hw, hzw⟩ := exists_interior_adj_of_vertexComplete G hG X hX q
    (p[i]'hi) (p[j]'hj) hq
    (fun w hw => hout w (List.drop_subset _ _ (List.take_subset _ _ hw)))
    (by rwa [hlen]) hiX.2 hjX.2 hnoedge z hzX
  exact hzanti w (List.drop_subset _ _ (List.take_subset _ _ (interior_subset hw))) hzw

omit [Fintype V] [DecidableEq V] in
/-- A positive complete-edge count supplies an indexed complete edge. -/
theorem exists_edge_index [Finite V] (G : SimpleGraph V) (X : Set V) (p : List V)
    (hp : IsPathList G p)
    (hodd : Odd {e : Sym2 V | ∃ u ∈ p, ∃ v ∈ p,
      e = s(u, v) ∧ EdgeComplete G X u v}.ncard) :
    ∃ i, CompleteAtIndex G X p i ∧ CompleteAtIndex G X p (i + 1) := by
  have := Fintype.ofFinite V
  have hpos : 0 < {e : Sym2 V | ∃ u ∈ p, ∃ v ∈ p,
      e = s(u, v) ∧ EdgeComplete G X u v}.ncard := by
    rw [Nat.odd_iff] at hodd
    omega
  obtain ⟨e, u, hu, v, hv, _, hadj, huc, hvc⟩ :=
    (Set.ncard_pos (Set.toFinite _)).mp hpos
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hu
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hv
  rcases (path_adj_iff hp hi hj).mp hadj with he | he
  · subst j
    exact ⟨i, ⟨hi, huc⟩, ⟨hj, hvc⟩⟩
  · subst i
    exact ⟨j, ⟨hj, hvc⟩, ⟨hi, huc⟩⟩

end PaperLib.PerfectGraph

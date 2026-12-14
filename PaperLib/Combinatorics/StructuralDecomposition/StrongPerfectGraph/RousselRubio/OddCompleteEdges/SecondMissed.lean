/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.OddCompleteEdges.CounterexampleStructure
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.AntipathParity
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathEndExtension
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathExtraction
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.OddCompleteEdges.BlockFacts
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.OddCompleteEdges.LaterComplete
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.WheelSystem.DiamondSquare.DiamondDescent.AntipathFacts
import Mathlib.Tactic.TypeStar

/-!
# The last neighbour misses `x₂`

Let `p_h` be the last neighbour of `x₁` on the path. The first vertex of `X` that `p_h` misses
closes an antihole, so its index is even. The theorem on odd paths with complete ends then shows
that this vertex is `x₂`.

## Main results

* `not_adj_second_of_last_neighbour`: `p_h` misses `x₂`

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*}

/-- The first vertex `b.qX[k]` missed by `p[last.h]` has positive index `k`, and appending
`p[last.h]` to `b.qX.take (k + 1)` gives an even-length antipath from `x₁` to `p[last.h]`. -/
private theorem exists_even_first_miss_antipath {G : SimpleGraph V} (hG : InF7 G)
    {z : V} (c : EvenEdgeCounterexample G z)
    (hfirst : ∀ w ∈ c.core.p, VertexComplete G w c.X ↔ w = c.core.p₁)
    (b : AntipathBlocks G c.X c.Y) (last : LastNeighborContext c b)
    (h5 : 0 < last.h) {j : ℕ} (hj : j < c.core.p.length) (hjh : last.h + 1 < j)
    (hjX : VertexComplete G (c.core.p[j]'hj) (c.X \ {b.x₁})) :
    ∃ k, ∃ hk : k < b.qX.length, 0 < k ∧
      ¬ G.Adj (c.core.p[last.h]'last.h_lt_length) (b.qX[k]'hk) ∧
      IsAntipathFrom G (b.qX.take (k + 1) ++ [c.core.p[last.h]'last.h_lt_length]) b.x₁
        (c.core.p[last.h]'last.h_lt_length) ∧
      Even (pathLength (b.qX.take (k + 1) ++ [c.core.p[last.h]'last.h_lt_length])) := by
  classical
  let ph := c.core.p[last.h]'last.h_lt_length
  let pj := c.core.p[j]'hj
  have hphP : ph ∈ c.core.p := List.getElem_mem _
  have hpjP : pj ∈ c.core.p := List.getElem_mem _
  have hxX : b.x₁ ∈ c.X := (b.mem_qX_iff _).mp (mem_of_head?_eq_some b.head?_qX_eq)
  have hqpath : IsPathList Gᶜ b.qX := by
    have h := isPathList_take b.isAntipathFrom.isAntipathList (k := b.qX.length)
      (by have := b.one_lt_length_qX; omega)
    simpa only [List.take_left] using h
  have hq0 : b.qX[0]'(by have := b.one_lt_length_qX; omega) = b.x₁ :=
    getElem_zero_of_head? b.head?_qX_eq _
  have hnotX : ¬ VertexComplete G ph c.X := fun hc =>
    not_vertexComplete_last_neighbour c hfirst b last h5 (fun v hv => hc v hv.1)
  have hex : ∃ k, ∃ hk : k < b.qX.length, ¬ G.Adj ph (b.qX[k]'hk) := by
    by_contra hn
    apply hnotX
    intro v hv
    obtain ⟨k, hk, he⟩ := List.getElem_of_mem ((b.mem_qX_iff v).mpr hv)
    by_contra hnv
    exact hn ⟨k, hk, he ▸ hnv⟩
  obtain ⟨k, hk, hmiss, hbefore⟩ :
      ∃ k, ∃ hk : k < b.qX.length, ¬ G.Adj ph (b.qX[k]'hk) ∧
        ∀ i (hi : i < k), G.Adj ph (b.qX[i]'(lt_trans hi hk)) := by
    refine ⟨Nat.find hex, (Nat.find_spec hex).1, (Nat.find_spec hex).2, fun i hi => ?_⟩
    by_contra hno
    have hle := Nat.find_min' hex ⟨lt_trans hi (Nat.find_spec hex).1, hno⟩
    omega
  have hkpos : 0 < k := by
    by_contra hn
    have he : k = 0 := by omega
    subst k; rw [hq0] at hmiss; exact hmiss last.adj_getElem_h.symm
  let q := b.qX.take (k + 1)
  have hqFrom : IsAntipathFrom G q b.x₁ (b.qX[k]'hk) := by
    simpa only [IsAntipathFrom, q, List.drop_zero, Nat.sub_zero, hq0] using
      isPathFrom_slice hqpath hkpos hk
  have hqsub (v : V) (hv : v ∈ q) : v ∈ c.X := (b.mem_qX_iff v).mp (List.take_subset _ _ hv)
  have hphq : ph ∉ q := fun h => c.core.notMem_X ph hphP (hqsub ph h)
  have hphlast : Gᶜ.Adj ph (b.qX[k]'hk) := (SimpleGraph.compl_adj _ _ _).mpr
    ⟨fun he => c.core.notMem_X ph hphP (he ▸ (b.mem_qX_iff _).mp (List.getElem_mem _)), hmiss⟩
  let Q := q ++ [ph]
  have hQ : IsAntipathFrom G Q b.x₁ ph := by
    apply isPathFrom_concat hqFrom hphlast hphq
    intro v hv hne hadj
    obtain ⟨i, hi, he⟩ := List.getElem_of_mem hv
    have hik : i ≤ k := by have := hi; simp only [q, List.length_take] at this; omega
    have hiq : i < b.qX.length := by omega
    have he' : b.qX[i]'hiq = v := by simpa only [q, List.getElem_take] using he
    have hine : i ≠ k := fun heq => hne (by subst i; exact he'.symm)
    exact ((SimpleGraph.compl_adj _ _ _).mp hadj).2 (he' ▸ hbefore i (by omega))
  have hQint : ∀ v ∈ interior Q, v ∈ c.X \ {b.x₁} := by
    intro v hv
    obtain ⟨hvQ, hvx, hvph⟩ := (mem_interior_iff_of_pathFrom hQ).mp hv
    rcases List.mem_append.mp hvQ with hvq | he
    · exact ⟨hqsub v hvq, hvx⟩
    · exact (hvph (List.mem_singleton.mp he)).elim
  have hpjx : ¬ G.Adj pj b.x₁ := fun ha => by have := last.le_h_of_adj j hj ha.symm; omega
  have hpjph : ¬ G.Adj pj ph :=
    path_not_adj_of_gap c.core.isPathFrom.isPathList hj last.h_lt_length (by omega) (by omega)
  have hpjnex : pj ≠ b.x₁ := fun he => c.core.notMem_X pj hpjP (he ▸ hxX)
  have hpjneph : pj ≠ ph := fun he => by
    have := c.core.isPathFrom.nodup.getElem_inj_iff.mp he; omega
  exact ⟨k, hk, hkpos, hmiss, hQ,
    even_pathLength_of_witness hG.isBerge last.adj_getElem_h hjX hpjx hpjph hpjnex hpjneph hQ hQint⟩

/-- Let `G` be in `F₇`, and let `c` be a counterexample to the odd edge count theorem, with path `P
= p₁-⋯-pₙ`, anticonnected sets `X`, `Y` and outside vertex `z`, such that `p₁` is the only
`X`-complete vertex of `P`. Let `p_h` be the last neighbour of `x₁` on `P`, with `h > 0`. If some
vertex `p_j` with `j > h + 1` is complete to `X \ {x₁}`, then `p_h` is not adjacent to `x₂`. -/
theorem not_adj_second_of_last_neighbour [Finite V] {G : SimpleGraph V} (hG : InF7 G) {z : V}
    (c : EvenEdgeCounterexample G z)
    (hfirst : ∀ w ∈ c.core.p, VertexComplete G w c.X ↔ w = c.core.p₁)
    (b : AntipathBlocks G c.X c.Y) (last : LastNeighborContext c b)
    (h5 : 0 < last.h) (j : ℕ) (hj : j < c.core.p.length)
    (hjh : last.h + 1 < j)
    (hjX : VertexComplete G (c.core.p[j]'hj) (c.X \ {b.x₁})) :
    ¬ G.Adj (c.core.p[last.h]'last.h_lt_length) (b.qX[1]'b.one_lt_length_qX) := by
  classical
  let ph := c.core.p[last.h]'last.h_lt_length
  let pj := c.core.p[j]'hj
  have hphP : ph ∈ c.core.p := List.getElem_mem _
  have hxX : b.x₁ ∈ c.X := (b.mem_qX_iff _).mp (mem_of_head?_eq_some b.head?_qX_eq)
  obtain ⟨k, hk, hkpos, hmiss, hQ, hQeven⟩ :=
    exists_even_first_miss_antipath hG c hfirst b last h5 hj hjh hjX
  let q := b.qX.take (k + 1)
  let Q := q ++ [ph]
  have hqsub (v : V) (hv : v ∈ q) : v ∈ c.X := (b.mem_qX_iff v).mp (List.take_subset _ _ hv)
  have hQmem (v : V) (hv : v ∈ Q) : v ∈ q ∨ v = ph := by
    simpa only [Q, List.mem_append, List.mem_singleton] using hv
  have hzq : z ∉ q := fun hzq => c.z_notMem_union (Or.inl (hqsub z hzq))
  have hzneph : z ≠ ph := fun he => c.core.z_notMem
    (List.mem_iff_getElem.mpr ⟨last.h, last.h_lt_length, he.symm⟩)
  have hzph : Gᶜ.Adj z ph := (SimpleGraph.compl_adj _ _ _).mpr
    ⟨hzneph, c.core.vertexAnticomplete_z ph hphP⟩
  have hzQ : z ∉ Q := fun hzQ => (hQmem z hzQ).elim hzq hzneph
  have hQz : IsAntipathFrom G (Q ++ [z]) b.x₁ z := by
    apply isPathFrom_concat hQ hzph hzQ
    intro v hv hvph ha
    rcases hQmem v hv with hvq | he
    · exact ((SimpleGraph.compl_adj _ _ _).mp ha).2 (c.vertexComplete_z v (Or.inl (hqsub v hvq)))
    · exact hvph he
  have hqlen : q.length = k + 1 := by simp only [q, List.length_take]; omega
  have hQlen : Q.length = k + 2 := by
    simp only [Q, List.length_append, List.length_singleton, hqlen]
  have hQzodd : Odd (pathLength (Q ++ [z])) := by
    simp only [pathLength, List.length_append, List.length_singleton, hQlen,
      List.length_take] at hQeven ⊢
    rw [Nat.even_iff] at hQeven
    rw [Nat.odd_iff]
    omega
  let T : Set V := {v | v ∈ c.core.p.drop (last.h + 1)}
  have hTcon : ConnectedSet G T :=
    connectedSet_setOf_mem_of_isChain ((isChain_of_isPathList c.core.isPathFrom.isPathList).drop _)
  have hTP (v : V) (hv : v ∈ T) : v ∈ c.core.p := List.drop_subset _ _ hv
  have hphT : ph ∉ T := fun hv => by
    obtain ⟨i, hi, hhi, he⟩ := (mem_drop_iff_exists_index _ _ _).mp hv
    have := c.core.isPathFrom.nodup.getElem_inj_iff.mp he; omega
  have hQT : ∀ v ∈ Q ++ [z], v ∉ T := fun v hv hvT => (List.mem_append.mp hv).elim
    (fun hvQ => (hQmem v hvQ).elim (fun hvq => c.core.notMem_X v (hTP v hvT) (hqsub v hvq))
      (fun he => hphT (he ▸ hvT)))
    (fun hvz => c.core.z_notMem (List.mem_singleton.mp hvz ▸ hTP v hvT))
  have hxT : ∀ v ∈ T, ¬ G.Adj b.x₁ v := fun v hv ha => by
    obtain ⟨i, hi, hhi, he⟩ := (mem_drop_iff_exists_index _ _ _).mp hv
    have hle := last.le_h_of_adj i hi (he ▸ ha); omega
  have hzT : ∀ v ∈ T, ¬ G.Adj z v := fun v hv => c.core.vertexAnticomplete_z v (hTP v hv)
  have hjT : pj ∈ T := (mem_drop_iff_exists_index _ _ _).mpr ⟨j, hj, by omega, rfl⟩
  have hintT : ∀ v ∈ interior (Q ++ [z]), ∃ a ∈ T, G.Adj v a := by
    intro v hv
    obtain ⟨hvQz, hvx, hvz⟩ := (mem_interior_iff_of_pathFrom hQz).mp hv
    rcases List.mem_append.mp hvQz with hvQ | hvz'
    · rcases hQmem v hvQ with hvq | he
      · exact ⟨pj, hjT, (hjX v ⟨hqsub v hvq, hvx⟩).symm⟩
      · subst v
        have hnext : last.h + 1 < c.core.p.length := by omega
        exact ⟨_, (mem_drop_iff_exists_index _ _ _).mpr ⟨last.h + 1, hnext, le_rfl, rfl⟩,
          path_adj_succ c.core.isPathFrom.isPathList hnext⟩
    · exact (hvz (List.mem_singleton.mp hvz')).elim
  have hlen := antipath_length_three_of_odd hG.1.1
    hTcon hQz hQzodd (c.vertexComplete_z b.x₁ (Or.inl hxX)).symm hQT hxT hzT hintT
  have hk1 : k = 1 := by
    simp only [pathLength, List.length_append, List.length_singleton, hQlen] at hlen; omega
  subst k
  exact hmiss

end PaperLib.PerfectGraph

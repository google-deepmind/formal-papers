/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.WheelSystem.LastTerm.AttachingPath
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.AntipathParity
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.ClosePath
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.CrossingPath
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathAdjacency
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathExtraction
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathInterior
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.SmallPaths
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.TriangleFacts
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.TriangleReflection
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.HoleAntiholeMeet
import Mathlib.Tactic.TypeStar

/-!
# A neighbour before the first complete vertex

In the situation of the last-term theorem, let `d-f-⋯-l` be an attaching path, and let `r` be an
`X`-complete vertex on it such that the path from `f` to `r` has at least three vertices. Suppose
`c` is adjacent to `d`, and `d` is not `X`-complete. This file shows that `c` is also adjacent to a
vertex between `f` and `r`.

Suppose it is not. Then some hole of length more than four contains `c`, `d` and `r`. They are also
on an antihole through `X`, so this antihole has length four. So some member of `X` is adjacent to
neither `c` nor `d`. This vertex and the connected set of `A` and the attaching path contradict the
results on triangles for the triangle of `z`, `c` and `d`.

## Main results

* `IsAttachingPath.exists_adj_prefix`: the neighbour of `c` between `f` and `r`

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*} {G : SimpleGraph V} {Y X A B : Set V} {z c d f l r : V} {p q : List V}

/-- Let the initial part `q` of an attaching path end in `r`, and suppose it has at least three
vertices and none of them is adjacent to `c`. If `c` and `d` are adjacent, then they are on a hole
of length at least five through `r`. The hole consists of `c` and a path from `d` to the first
neighbour of `c` in `A` or on the attaching path. This path runs along `q` first. -/
private theorem IsAttachingPath.exists_hole (hp : IsAttachingPath G A B d p f l)
    (h : LastTermSetup G Y X A B z c d) (hqp : q <+: p) (hq : IsPathFrom G q f r)
    (h3 : 3 ≤ q.length) (hcd : G.Adj c d) (hcq : ∀ v ∈ q, ¬ G.Adj c v) :
    ∃ C, IsHoleList G C ∧ 4 < C.length ∧ c ∈ C ∧ d ∈ C ∧ r ∈ C := by
  have hcB : c ∉ B := h.term_notMem (Or.inr rfl)
  have hDB := hp.union_subset h
  obtain ⟨a, ha, hca⟩ := h.exists_adj_term c (Or.inr rfl)
  obtain ⟨w, ⟨hwD, -, hcw⟩, T, hT, -, hTD, hTw⟩ := (hp.connectedSet h).exists_path_to_first_target
    (B := {v | v ∈ A ∪ {v | v ∈ p} ∧ G.Adj c v})
    ⟨f, Or.inr hp.first_mem, hp.adj_first⟩ ⟨a, Or.inl ha, Or.inl ha, hca⟩
    fun hd => h.last_notMem (hDB hd.1)
  have hqT : d :: q <+: T := hp.cons_isPrefix h hqp hq hT
    (ne_of_mem_of_not_mem (hDB hwD) h.last_notMem) (fun hw => (hcq w hw hcw).elim)
    fun v hv hvd => (hTD v hv hvd).imp_right Or.inl
  have hlen := hqT.length_le
  rw [List.length_cons] at hlen
  refine ⟨c :: T, hT.isHoleList_cons ?_ hcd hcw (fun hc => ?_) fun v hv hcv => ?_, ?_,
    List.mem_cons_self, List.mem_cons_of_mem c hT.ends_mem.1,
    List.mem_cons_of_mem c (hqT.subset (List.mem_cons_of_mem d hq.ends_mem.2))⟩
  · rw [pathLength]
    omega
  · exact hcB (hDB (hTD c hc hcd.ne))
  · obtain ⟨hvT, hvd, hvw⟩ := hT.mem_interior_iff.mp hv
    exact hvw ((hTw v hvT).mp ⟨hTD v hvT hvd, hcv⟩)
  · rw [List.length_cons]
    omega

/-- Let the initial part `q` of an attaching path end in an `X`-complete vertex `r`, and suppose it
has at least three vertices. If `d` is adjacent to `c` and is not `X`-complete, then `c` is adjacent
to a vertex of `q`. -/
theorem IsAttachingPath.exists_adj_prefix [Finite V] (hp : IsAttachingPath G A B d p f l)
    (h : LastTermSetup G Y X A B z c d) (hqp : q <+: p) (hq : IsPathFrom G q f r)
    (h3 : 3 ≤ q.length) (hrX : VertexComplete G r X) (hdX : ¬ VertexComplete G d X)
    (hcd : G.Adj c d) : ∃ v ∈ q, G.Adj c v := by
  by_contra! hcq
  have hrq := hq.ends_mem.2
  have hfq := hq.ends_mem.1
  have hrB := hp.mem r (hqp.subset hrq)
  have hDB := hp.union_subset h
  have hfr : f ≠ r := by
    rintro rfl
    simp [hq.eq_singleton_of_self] at h3
  have hdr : ¬ G.Adj r d := fun hrd =>
    hfr ((hp.adj_iff r (hqp.subset hrq)).mp hrd.symm).symm
  have hrc : r ≠ c := ne_of_mem_of_not_mem hrB (h.term_notMem (Or.inr rfl))
  have hrd : r ≠ d := ne_of_mem_of_not_mem hrB h.last_notMem
  -- An antihole and a hole contain `c`, `d` and `r`. So the antihole has length four.
  obtain ⟨Q, hQ, hQX⟩ := h.anticonnected.exists_antipath_interior_in h.not_vertexComplete hdX
  have hanti := isAntiholeList_of_witness hcd hrX (fun hrc => hcq r hrq hrc.symm) hdr hQ hQX
  obtain ⟨C, hC, hC4, hcC, hdC, hrC⟩ := hp.exists_hole h hqp hq h3 hcd hcq
  have h4 := length_antihole_le_four_of_three_shared h.inF7.toInF6 hC hC4 hanti hcd.ne hrc.symm
    hrd.symm ⟨hcC, List.mem_cons_of_mem r hQ.ends_mem.1⟩
    ⟨hdC, List.mem_cons_of_mem r hQ.ends_mem.2⟩ ⟨hrC, List.mem_cons_self⟩
  rw [List.length_cons] at h4
  -- So some `y ∈ X` is adjacent to neither `c` nor `d`.
  have hQ3 := hQ.three_le_length_of_adj hcd
  obtain ⟨y, rfl, hcy, hyd⟩ := hQ.isPathFrom.exists_eq_triple_of_length_two
    (by rw [pathLength]; omega)
  have hy : y ∈ X := hQX y (by simp [interior])
  have hdD : ∀ v ∈ A ∪ {v | v ∈ p}, G.Adj d v → v = f := fun v hv hdv =>
    hv.elim (fun hv => (h.not_adj_last v hv hdv).elim) fun hv => (hp.adj_iff v hv).mp hdv
  rcases cases_of_attached_neighbour h.inF7 h.adj_center h.adj_last hcd (h.adj_term y (Or.inl hy))
      (hp.connectedSet h) (fun hz => h.center_notMem (hDB hz)) (fun g hg => h.not_adj g (hDB hg))
      ⟨r, Or.inr (hqp.subset hrq), (hrX y hy).symm⟩
      ((h.exists_adj_term c (Or.inr rfl)).imp fun a ha => ⟨Or.inl ha.1, ha.2⟩)
      ⟨f, Or.inr hp.first_mem, hp.adj_first⟩ with
    hc | hc | ⟨g, hg, hcg, hdg⟩ | ⟨v, hv, w, hw, hr⟩
  · exact hcy.2 hc
  · exact hyd.2 hc.symm
  · exact hcq f hfq (hdD g hg hdg ▸ hcg)
  · -- The vertex `v` is adjacent to `c` and `f`. If it is in `A`, then `f = l`. If it is on the
    -- attaching path, then it is the second vertex of `q`.
    have hcv := hr.adj₂
    have hdw := hr.adj₃
    have hvw := hr.reflection_adj₂₃
    obtain rfl := hdD w hw hdw
    rcases hv with hv | hv
    · obtain rfl := (hp.exists_adj_iff w hp.first_mem).mp ⟨v, hv, hvw.symm⟩
      have hrw := hqp.subset hrq
      rw [hp.isPathFrom.eq_singleton_of_self, List.mem_singleton] at hrw
      exact hfr hrw.symm
    · obtain ⟨g, hg, hwg⟩ := hq.isPathList.exists_adj_mem (by omega) hfq
      exact hcq g hg (hp.isPathFrom.eq_of_adj_head hv hvw.symm (hqp.subset hg) hwg ▸ hcv)

end PaperLib.PerfectGraph

/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Hyperprism.Rungs
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Nonlocal
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.ConnectedUnion
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathExtraction
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathInterior
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Berge
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.AttachedPath.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.AttachedPath.InteriorAttachment
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Basic
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.EvenPrism.MajorVertex
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Hyperprism.NewPath
import Mathlib.Tactic.TypeStar

/-!
# Attachments in the interior of a strip

In a Berge graph with no nondegenerate appearance of `K₄` and no balanced skew partition, let `F` be
a minimal connected nonlocal set for a maximal hyperprism. This file shows that all attachments of
`F` are in `A` or in `B`.

Suppose that `F` sees a vertex `c` of the strip `S i` outside `A` and `B`. Choose a rung of `S i`
through `c`, and rungs of the other two strips, one of which has an attachment of `F`. These rungs
form an even prism, and no vertex of `F` is major for it. So `F` contains a path from a vertex `s`
that sees the first vertices of the two other rungs, say, to a vertex that sees the rung through
`c`. Since `F` is minimal, this path covers `F`. The same holds when one of the two other rungs is
replaced by any rung of its strip. So `s` sees all vertices of `A` in the two other strips, and
there are no other edges between `F` and these strips. Then the path can be added to the strip
`S i`, which contradicts the choice of the hyperprism.

## Main results

* `HyperprismSetup.mem_union_of_adj`: the attachments of `F` are in `A` or `B`

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51 (statement 10.6)
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*} [Finite V] {G : SimpleGraph V} {S : Fin 3 → Set V} {A B F : Set V}
  {a b : Fin 3 → V} {R : Fin 3 → List V} {f : List V} {s t c : V} {i : Fin 3}

/-- In three rungs of a hyperprism, let `F` see an inner vertex of `R i` and a vertex of another
rung. Then `F` contains a path that joins one of the two triangles to `R i`. -/
private theorem exists_joins (h : HyperprismSetup G S A B) (hF : IsMinimalNonlocal G S F)
    (hR : ∀ i, IsRung G (S i) A B (R i) (a i) (b i)) (hc : c ∈ interior (R i))
    (hfc : ∃ z ∈ F, G.Adj z c) (hfy : ∃ l, l ≠ i ∧ ∃ y ∈ R l, ∃ z ∈ F, G.Adj z y) :
    ∃ f s t, IsPathFrom G f s t ∧ (∀ z ∈ f, z ∈ F) ∧
      (JoinsTriangleToRung G a R i f s t ∨ JoinsTriangleToRung G b R i f s t) := by
  have hG := h.isBerge
  have hK4 := h.noNondegenerateK4Appearance
  refine exists_joinsTriangleToRung_of_interior hG hK4 (h.isPrism hR)
    (fun z hz l hl => hF.notMem hz l ((hR l).subset hl)) hF.connectedSet (fun v _ hv => ?_) hc hfc
    hfy
  exact h.not_admitsBalancedSkewPartition
    (balancedSkewPartition_of_major_evenPrism hG hK4 (h.isEvenPrism hG hR) hv)

omit [Finite V] in
/-- By minimality a path in `F` that joins the triangle `a` to `R i` covers `F`. -/
private theorem subset_of_joins (h : IsHyperprism G S A B) (hF : IsMinimalNonlocal G S F)
    (hR : ∀ i, IsRung G (S i) A B (R i) (a i) (b i)) (hf : IsPathFrom G f s t)
    (hfF : ∀ z ∈ f, z ∈ F) (hout : JoinsTriangleToRung G a R i f s t) : ∀ z ∈ F, z ∈ f := by
  obtain ⟨l, hl⟩ := exists_ne i
  obtain ⟨y, hy, hya, hty⟩ := hout.exists_adj
  obtain ⟨hs, ht⟩ := hf.ends_mem
  exact hF.subset (F' := {z | z ∈ f}) hfF hf.isPathList.connectedSet_setOf_mem
    ⟨i, l, hl.symm, y, (hR i).subset hy, a l, (hR l).left_mem,
      fun hadj => hya ((h.isPrism hR).eq_a_of_adj hl.symm hy hadj), ⟨t, ht, hty⟩,
      s, hs, hout.adj hl⟩

/-- If `F` sees an inner vertex of `R i`, then no path in `F` joins the triangle `a` to `R i`. -/
private theorem false_of_joins (h : HyperprismSetup G S A B) (hF : IsMinimalNonlocal G S F)
    (hR : ∀ i, IsRung G (S i) A B (R i) (a i) (b i)) (hc : c ∈ interior (R i))
    (hfc : ∃ z ∈ F, G.Adj z c) (hf : IsPathFrom G f s t) (hfF : ∀ z ∈ f, z ∈ F)
    (hout : JoinsTriangleToRung G a R i f s t) : False := by
  have hP := h.isPrism hR
  obtain ⟨hs, ht⟩ := hf.ends_mem
  have hFf := subset_of_joins h.toIsHyperprism hF hR hf hfF hout
  have hfS : ∀ z ∈ f, ∀ l, z ∉ S l := fun z hz => hF.notMem (hfF z hz)
  -- the edges between `f` and a rung of another strip
  have key : ∀ ⦃k p x y⦄, IsRung G (S k) A B p x y → k ≠ i → ∀ u ∈ f, ∀ v ∈ p,
      (G.Adj u v ↔ u = s ∧ v = x) := by
    intro k p x y hp hk
    obtain ⟨n, hni, hnk⟩ := Fin.exists_ne_and_ne_of_two_lt i k (by decide)
    have hR' := isRung_update hR hp
    obtain ⟨g, s', t', hg, hgF, hj⟩ := exists_joins h hF hR' (i := i)
      (by simpa [hk.symm] using hc) hfc
      ⟨n, hni, a n, by simpa [hnk] using hP.a_mem n, s, hfF s hs, hout.adj hni⟩
    have hs' : ∀ w ∈ R n, G.Adj s' w → s' = s ∧ w = a n := fun w hw hadj =>
      (hout.eq_of_adj (hFf s' (hgF s' hg.ends_mem.1)) hw
        (fun he => hP.disjoint hni hw (he ▸ hP.a_mem i)) hadj).elim (fun hc => ⟨hc.1, hc.2.2⟩)
        fun hc => absurd hc.2 hni
    rcases hj with hj | hj
    · obtain ⟨rfl, -⟩ := hs' (a n) (hP.a_mem n) (by simpa [hnk] using hj.adj hni)
      intro u hu v hv
      refine ⟨fun huv => ?_, ?_⟩
      · refine (hj.eq_of_adj (subset_of_joins h.toIsHyperprism hF hR' hg hgF hj u (hfF u hu))
          (l := k) (y := v) (by simpa using hv) (fun he => ?_) huv).elim
          (fun hc => ⟨hc.1, by simpa using hc.2.2⟩) fun hc => absurd hc.2 hk
        exact h.disjoint hk (hp.subset hv) (he ▸ by simpa [hk.symm] using (hR i).left_mem)
      · rintro ⟨rfl, rfl⟩
        simpa using hj.adj hk
    · exact absurd (hs' (b n) (hP.b_mem n) (by simpa [hnk] using hj.adj hni)).2 (hP.ne n).symm
  -- a path from `s` to `b i` through `f` and the rung `R i`
  obtain ⟨y, hy, hya, hty⟩ := hout.exists_adj
  obtain ⟨q, hq, hqS⟩ := ConnectedSet.exists_isPathFrom
    (hf.isPathList.connectedSet_setOf_mem.union
      (hP.isPathFrom i).connectedSet_sdiff_first (Or.inr ⟨t, ht, y, ⟨hy, hya⟩, hty⟩))
    (Or.inl hs) (Or.inr ⟨hP.b_mem i, (hP.ne i).symm⟩)
  refine h.false_of_path (row := fun k _ => k) (r := i) hq
    (fun he => hfS s hs i (he ▸ (hR i).right_mem)) ⟨s, hq.ends_mem.1, hfS s hs⟩
    (fun k _ => ⟨k, R k, a k, b k, hR k, rfl⟩) (fun _ _ _ _ _ _ _ _ _ hne => absurd rfl hne)
    fun k p x y hp hk u hu v hv => ?_
  rcases hqS u hu with hu | hu
  · rw [key hp hk u hu v hv, or_iff_left]
    exact fun hc => hfS u hu i (hc.1 ▸ (hR i).right_mem)
  · rw [h.joinedAtEnds hk.symm (hR i) hp u hu.1 v hv]
    exact or_congr (iff_of_false (fun hc => hu.2 hc.1)
      fun hc => hfS s hs i (hc.1 ▸ (hR i).subset hu.1)) Iff.rfl

/-- Let `F` be a minimal connected nonlocal set for a maximal hyperprism in a Berge graph with no
nondegenerate appearance of `K₄` and no balanced skew partition. Then every vertex of the hyperprism
with a neighbour in `F` is in `A` or in `B`. -/
theorem HyperprismSetup.mem_union_of_adj (h : HyperprismSetup G S A B)
    (hF : IsMinimalNonlocal G S F) (hc : c ∈ S i) (hfc : ∃ z ∈ F, G.Adj z c) : c ∈ A ∪ B := by
  by_contra hcAB
  -- rungs through `c` and through an attachment in another strip
  obtain ⟨j, hji, v, hv, hfv⟩ : ∃ j, j ≠ i ∧ ∃ v ∈ S j, ∃ z ∈ F, G.Adj z v := by
    obtain ⟨j, k, hjk, u, hu, v, hv, -, hfu, hfv⟩ := hF.isNonlocal
    by_cases hj : j = i
    exacts [⟨k, hj ▸ hjk.symm, v, hv, hfv⟩, ⟨j, hj, u, hu, hfu⟩]
  obtain ⟨p, x, y, hp, hcp⟩ := h.exists_rung hc
  obtain ⟨q, x', y', hq, hvq⟩ := h.exists_rung hv
  obtain ⟨R₀, a₀, b₀, hR₀⟩ := h.exists_rungs
  obtain ⟨R, a, b, hR, hcR, hvR⟩ : ∃ (R : Fin 3 → List V) (a b : Fin 3 → V),
      (∀ l, IsRung G (S l) A B (R l) (a l) (b l)) ∧ c ∈ R i ∧ v ∈ R j :=
    ⟨_, _, _, isRung_update (isRung_update hR₀ hq) hp, by simpa using hcp,
      by simpa [hji] using hvq⟩
  have hcint : c ∈ interior (R i) := (hR i).isPathFrom.mem_interior_iff.mpr
    ⟨hcR, fun he => hcAB (Or.inl (he ▸ (hR i).a_mem)), fun he => hcAB (Or.inr (he ▸ (hR i).b_mem))⟩
  obtain ⟨f, s, t, hf, hfF, hout | hout⟩ := exists_joins h hF hR hcint
    hfc ⟨j, hji, v, hvR, hfv⟩
  · exact false_of_joins h hF hR hcint hfc hf hfF hout
  · exact false_of_joins h.swap hF (fun l => (hR l).swap)
      (mem_interior_reverse.mpr hcint) hfc hf hfF
      (JoinsTriangleToRung.of_reverse (by simpa using hout))

end PaperLib.PerfectGraph

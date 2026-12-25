/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Decomposition.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.DoubleSplit.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Components
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Lists
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Subpaths
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.DoubleSplit.EndPatterns
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.DoubleSplit.Strips
import Mathlib.Tactic.TypeStar

/-!
# A proper 2-join from one strip

Let `(S, T)` be a striation, and consider the components of the set of vertices off it. Suppose each
nonempty component has attachments, all inside one strip, and every antistrip has an empty middle
set. The side of a strip `Sₖ` is the strip together with the components attached to it. The sides
and the antistrips cover all vertices. Two different sides are disjoint and have no edges between
them, and only the vertices of `Sₖ` in the side of `Sₖ` have neighbours in antistrips. This file
shows that the side of one strip `Sᵢ` is one side of a proper 2-join, unless it is just the two ends
of a single-edge strip. The end sets on this side are the end sets of `Sᵢ`. Each antistrip vertex is
complete to one end set of `Sᵢ` and has no other neighbours in `Sᵢ`, since the antistrip has no
middle vertices.

## Main results

* `IsStriation.admitsProper2Join_of_strip`: the proper 2-join

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*} {G : SimpleGraph V} {m n : ℕ} {S : Fin m → StripTriple V}
  {T : Fin n → StripTriple V} {i k l : Fin m} {j : Fin n} {u v w : V}

/-! ### The neighbours of an antistrip in a strip -/

/-- Let `T` be an antistrip with empty middle set that is parallel or co-parallel to the strip
`(A, C, B)`. A vertex of `T` is complete to `A` and has no other neighbours in the strip, or it is
complete to `B` and has no other neighbours in the strip. -/
private theorem complete_to_one_end {S T : StripTriple V}
    (hpar : ParallelStripAntistrip G S T ∨ CoParallel G S T) (hmid : T.middle = ∅)
    (hw : w ∈ T.vertices) :
    (VertexComplete G w S.left ∧ ∀ u ∈ S.vertices, G.Adj u w → u ∈ S.left) ∨
      (VertexComplete G w S.right ∧ ∀ u ∈ S.vertices, G.Adj u w → u ∈ S.right) := by
  have key : ∀ {T : StripTriple V}, ParallelStripAntistrip G S T → w ∈ T.left ∪ T.right →
      (VertexComplete G w S.left ∧ ∀ u ∈ S.vertices, G.Adj u w → u ∈ S.left) ∨
      (VertexComplete G w S.right ∧ ∀ u ∈ S.vertices, G.Adj u w → u ∈ S.right) := by
    rintro T h (hw | hw)
    · refine Or.inl ⟨fun a ha => (h.complete_left ha (Or.inl hw)).symm, ?_⟩
      rintro u ((hu | hu) | hu) huw
      exacts [hu, (h.anticomplete_left hw (Or.inl hu) huw.symm).elim,
        (h.anticomplete_left hw (Or.inr hu) huw.symm).elim]
    · refine Or.inr ⟨fun b hb => (h.complete_right hb (Or.inl hw)).symm, ?_⟩
      rintro u ((hu | hu) | hu) huw
      exacts [(h.anticomplete_right hw (Or.inl hu) huw.symm).elim, hu,
        (h.anticomplete_right hw (Or.inr hu) huw.symm).elim]
  have hw : w ∈ T.left ∪ T.right := hw.resolve_right fun hwZ => hmid.subset hwZ
  exact hpar.elim (fun h => key h hw) fun h => key h hw.symm

/-- Every antistrip with empty middle set has a vertex complete to the first end set of a strip, and
a vertex complete to its last end set. -/
private theorem exists_complete_to_ends (hL : IsStriation G S T) (i : Fin m)
    (hmid : (T j).middle = ∅) :
    (∃ w ∈ (T j).vertices, VertexComplete G w (S i).left) ∧
      ∃ w ∈ (T j).vertices, VertexComplete G w (S i).right := by
  have hdisj := Set.disjoint_left.mp (hL.isStrip i).disjoint_left_right
  obtain ⟨P, hP⟩ := (hL.isStrip i).exists_isSRung
  obtain ⟨Q, hQ⟩ := (hL.isAntistrip j).exists_isSRung
  obtain ⟨a, b, hab, ha, hb⟩ := hP.exists_ends
  obtain ⟨haP, hbP⟩ := hab.ends_mem
  obtain ⟨z, hz, z', hz', hzP, hzP'⟩ := exists_rung_end_private_neighbours_on_antirung
    (hL.parallel_or_coParallel i j) hP hab hQ
  have hzT := hQ.mem_vertices hz
  have hzT' := hQ.mem_vertices hz'
  have hpar := hL.parallel_or_coParallel i j
  refine ⟨⟨z, hzT, ?_⟩, z', hzT', ?_⟩
  · exact ((complete_to_one_end hpar hmid hzT).resolve_right fun h => hdisj ha
      (h.2 a (hP.mem_vertices haP) ((hzP a haP).mpr rfl).symm)).1
  · exact ((complete_to_one_end hpar hmid hzT').resolve_left fun h => hdisj
      (h.2 b (hP.mem_vertices hbP) ((hzP' b hbP).mpr rfl).symm) hb).1

/-! ### The side of a strip -/

/-- The vertices of the strip `Sₖ`, together with the components of the set of vertices off the
striation whose attachments lie in `Sₖ`. -/
private def stripSide (G : SimpleGraph V) (S : Fin m → StripTriple V)
    (T : Fin n → StripTriple V) (k : Fin m) : Set V :=
  (S k).vertices ∪ {v | ∃ F, IsComponent G (striationVertices S T)ᶜ F ∧ v ∈ F ∧
    attachments G F (striationVertices S T) ⊆ (S k).vertices}

/-- An antistrip is disjoint from the side of a strip. -/
private theorem notMem_antistrip (hL : IsStriation G S T) (hv : v ∈ stripSide G S T k) (j : Fin n) :
    v ∉ (T j).vertices := by
  intro hvT
  rcases hv with hv | ⟨F, hF, hvF, -⟩
  · exact Set.disjoint_left.mp (hL.disjoint_strip_antistrip k j) hv hvT
  · exact hF.subset hvF (antistrip_subset_striationVertices S T j hvT)

/-- In the side of a strip `Sₖ`, only the vertices of `Sₖ` have neighbours in antistrips. -/
private theorem mem_strip_of_adj_antistrip (hL : IsStriation G S T) (hu : u ∈ stripSide G S T k)
    (hw : w ∈ (T j).vertices) (huw : G.Adj u w) : u ∈ (S k).vertices := by
  rcases hu with hu | ⟨F, -, huF, hatt⟩
  · exact hu
  · exact (Set.disjoint_left.mp (hL.disjoint_strip_antistrip k j)
      (hatt ⟨antistrip_subset_striationVertices S T j hw, u, huF, huw.symm⟩) hw).elim

section Attached

variable (hatt : ∀ F, IsComponent G (striationVertices S T)ᶜ F → F.Nonempty →
  (attachments G F (striationVertices S T)).Nonempty ∧
    ∃ k, attachments G F (striationVertices S T) ⊆ (S k).vertices)
include hatt

/-- The sides of the strips and the antistrips cover all vertices. -/
private theorem mem_antistrip_or_mem_stripSide (v : V) :
    (∃ j, v ∈ (T j).vertices) ∨ ∃ k, v ∈ stripSide G S T k := by
  by_cases hv : v ∈ striationVertices S T
  · rcases hv with hv | hv
    · exact Or.inr ((Set.mem_iUnion.mp hv).imp fun _ => Or.inl)
    · exact Or.inl (Set.mem_iUnion.mp hv)
  · obtain ⟨F, hF, hvF⟩ := exists_isComponent_mem G (striationVertices S T)ᶜ hv
    obtain ⟨k, hk⟩ := (hatt F hF ⟨v, hvF⟩).2
    exact Or.inr ⟨k, Or.inr ⟨F, hF, hvF, hk⟩⟩

/-- Different strips have disjoint sides. -/
private theorem eq_of_mem_stripSide (hL : IsStriation G S T) (hv : v ∈ stripSide G S T k)
    (hv' : v ∈ stripSide G S T l) : k = l := by
  have hdisj : ∀ {w}, w ∈ (S k).vertices → w ∈ (S l).vertices → k = l := fun hk hl =>
    by_contra fun hkl => Set.disjoint_left.mp (hL.disjoint_strips hkl) hk hl
  rcases hv with hv | ⟨F, hF, hvF, hk⟩ <;> rcases hv' with hv' | ⟨F', hF', hvF', hl⟩
  · exact hdisj hv hv'
  · exact (hF'.subset hvF' (strip_subset_striationVertices S T k hv)).elim
  · exact (hF.subset hvF (strip_subset_striationVertices S T l hv')).elim
  · have hFF' : F = F' := by_contra fun hne =>
      Set.disjoint_left.mp (hF.disjoint hF' hne) hvF hvF'
    obtain ⟨w, hw⟩ := (hatt F hF ⟨v, hvF⟩).1
    exact hdisj (hk hw) (hl (by rw [← hFF']; exact hw))

/-- There are no edges between the sides of different strips. -/
private theorem eq_of_adj_stripSide (hL : IsStriation G S T) (hu : u ∈ stripSide G S T k)
    (hv : v ∈ stripSide G S T l) (huv : G.Adj u v) : k = l := by
  rcases id hu with hu' | ⟨F, hF, huF, hk⟩
  · rcases id hv with hv' | ⟨F', hF', hvF', hl⟩
    · by_contra hkl
      exact hL.anticomplete_strips hkl hu' hv' huv
    · exact eq_of_mem_stripSide hatt hL hu
        (Or.inl (hl ⟨strip_subset_striationVertices S T k hu', v, hvF', huv⟩))
  · by_cases hvL : v ∈ striationVertices S T
    · exact eq_of_mem_stripSide hatt hL (Or.inl (hk ⟨hvL, u, huF, huv.symm⟩)) hv
    · exact eq_of_mem_stripSide hatt hL (Or.inr ⟨F, hF, hF.mem_of_adj huF hvL huv, hk⟩) hv

/-- Let `Z` contain the side of `Sₖ`. Then every vertex of this side reaches both end sets of `Sₖ`
inside `Z`. -/
private theorem exists_reachableIn_ends (hL : IsStriation G S T) {Z : Set V}
    (hZ : stripSide G S T k ⊆ Z) (hv : v ∈ stripSide G S T k) :
    (∃ a ∈ (S k).left, ReachableIn G Z v a) ∧ ∃ b ∈ (S k).right, ReachableIn G Z v b := by
  -- the vertex `v` reaches a vertex `w` of the strip
  obtain ⟨w, hw, hvw⟩ : ∃ w ∈ (S k).vertices, ReachableIn G Z v w := by
    rcases id hv with hv' | ⟨F, hF, hvF, hk⟩
    · exact ⟨v, hv', .refl (hZ hv)⟩
    · obtain ⟨w, hw, f, hf, hwf⟩ := (hatt F hF ⟨v, hvF⟩).1
      have hFZ : F ⊆ Z := fun z hz => hZ (Or.inr ⟨F, hF, hz, hk⟩)
      have hwS := hk ⟨hw, f, hf, hwf⟩
      exact ⟨w, hwS, (hF.connectedSet.reachableIn hFZ hvF hf).trans
        (.of_adj (hFZ hf) (hZ (Or.inl hwS)) hwf.symm)⟩
  -- and `w` lies in a rung
  obtain ⟨P, hP, hwP⟩ := (hL.isStrip k).exists_isSRung_mem hw
  obtain ⟨a, b, hab, ha, hb⟩ := hP.exists_ends
  have hreach := fun {z} (hz : z ∈ P) => hvw.trans
    (hP.connectedSet.reachableIn (fun _ h => hZ (Or.inl (hP.mem_vertices h))) hwP hz)
  exact ⟨⟨a, ha, hreach hab.ends_mem.1⟩, b, hb, hreach hab.ends_mem.2⟩

end Attached

/-- Suppose the end sets of the strip `Sₖ` are `{a}` and `{b}`, and a path from `a` to `b` has the
side of `Sₖ` as its vertex set. Then the side is the strip, and the path has the same length as a
rung. -/
private theorem eq_strip_of_path (hL : IsStriation G S T) {a b : V} (ha : (S k).left = {a})
    (hb : (S k).right = {b}) {p : List V} (hp : IsPathFrom G p a b)
    (hpV : {v | v ∈ p} = stripSide G S T k) :
    stripSide G S T k = (S k).vertices ∧ Odd (pathLength p) := by
  obtain ⟨R, hR⟩ := (hL.isStrip k).exists_isSRung
  obtain ⟨a', b', hab, ha', hb'⟩ := hR.exists_ends
  obtain rfl : a' = a := ha.subset ha'
  obtain rfl : b' = b := hb.subset hb'
  have hRS : {v | v ∈ R} ⊆ (S k).vertices := fun _ => hR.mem_vertices
  have hRp : {v | v ∈ R} ⊆ {v | v ∈ p} := fun v hv => hpV.superset (Or.inl (hRS hv))
  have hpR : {v | v ∈ p} ⊆ {v | v ∈ R} := hp.subset_of_connectedSet hRp hR.connectedSet
    hab.ends_mem.1 hab.ends_mem.2
  refine ⟨Set.Subset.antisymm (hpV.superset.trans (hpR.trans hRS)) Set.subset_union_left, ?_⟩
  have hlen : p.length = R.length :=
    ((List.perm_ext_iff_of_nodup hp.nodup hab.nodup).mpr
      (Set.ext_iff.mp (hpR.antisymm hRp))).length_eq
  have hodd := hL.odd_of_isSRung k hR
  rwa [pathLength, ← hlen] at hodd

/-! ### The other side -/

/-- The vertices of the antistrips that are complete to `A`. -/
private def antistripEnds (G : SimpleGraph V) (T : Fin n → StripTriple V) (A : Set V) : Set V :=
  {w | (∃ j, w ∈ (T j).vertices) ∧ VertexComplete G w A}

/-- If the antistrips have empty middle sets, then each of them meets both end sets of the other
side of a strip. -/
private theorem exists_mem_antistripEnds (hL : IsStriation G S T) (i : Fin m)
    (hmid : ∀ j, (T j).middle = ∅) (j : Fin n) :
    (∃ w ∈ (T j).vertices, w ∈ antistripEnds G T (S i).left) ∧
      ∃ w ∈ (T j).vertices, w ∈ antistripEnds G T (S i).right :=
  (exists_complete_to_ends hL i (hmid j)).imp
    (fun ⟨w, hw, hwA⟩ => ⟨w, hw, ⟨j, hw⟩, hwA⟩) fun ⟨w, hw, hwB⟩ => ⟨w, hw, ⟨j, hw⟩, hwB⟩

/-- Every vertex outside the side of a strip `Sᵢ` reaches an antistrip outside this side. Then it
reaches all other antistrips, so it reaches both end sets of the other side. -/
private theorem exists_reachableIn_antistripEnds (hL : IsStriation G S T)
    (hatt : ∀ F, IsComponent G (striationVertices S T)ᶜ F → F.Nonempty →
      (attachments G F (striationVertices S T)).Nonempty ∧
        ∃ k, attachments G F (striationVertices S T) ⊆ (S k).vertices)
    (hmid : ∀ j, (T j).middle = ∅) (hv : v ∈ (stripSide G S T i)ᶜ) :
    (∃ w ∈ antistripEnds G T (S i).left, ReachableIn G (stripSide G S T i)ᶜ v w) ∧
      ∃ w ∈ antistripEnds G T (S i).right, ReachableIn G (stripSide G S T i)ᶜ v w := by
  have hTY : ∀ j, ∀ w ∈ (T j).vertices, w ∈ (stripSide G S T i)ᶜ := fun j w hw hwi =>
    notMem_antistrip hL hwi j hw
  obtain ⟨t, j, ht, hvt⟩ : ∃ t j, t ∈ (T j).vertices ∧
      ReachableIn G (stripSide G S T i)ᶜ v t := by
    rcases mem_antistrip_or_mem_stripSide hatt v with ⟨j, hj⟩ | ⟨k, hk⟩
    · exact ⟨v, j, hj, .refl hv⟩
    · obtain ⟨⟨a, ha, hva⟩, b, hb, hvb⟩ := exists_reachableIn_ends hatt hL
        (show stripSide G S T k ⊆ (stripSide G S T i)ᶜ from fun x hx hxi =>
          hv (by rwa [← eq_of_mem_stripSide hatt hL hx hxi])) hk
      obtain ⟨j, -⟩ := hL.nontrivial_antistrips
      obtain ⟨w, hw⟩ := (hL.isAntistrip j).vertices_nonempty
      have hwY := hTY j w hw
      exact (adj_or_adj_of_parallel_or_coParallel (hL.parallel_or_coParallel k j) ha hb w
        hw).elim (fun h => ⟨w, j, hw, hva.trans (.of_adj hva.mem_right hwY h)⟩)
        fun h => ⟨w, j, hw, hvb.trans (.of_adj hvb.mem_right hwY h)⟩
  obtain ⟨j', hjj'⟩ := hL.exists_ne_antistrip j
  have hreach := fun w (hw : w ∈ (T j').vertices) => hvt.trans
    (.of_adj hvt.mem_right (hTY j' w hw) (hL.complete_antistrips hjj' ht hw))
  exact (exists_mem_antistripEnds hL i hmid j').imp
    (fun ⟨w, hw, hwA⟩ => ⟨w, hwA, hreach w hw⟩) fun ⟨w, hw, hwB⟩ => ⟨w, hwB, hreach w hw⟩

/-! ### The proper 2-join -/

/-- Let `(S, T)` be a striation. Suppose every nonempty component of the set of vertices off it has
an attachment and has all its attachments in one strip, and every antistrip has an empty middle set.
If the strip `Sᵢ` has more than two vertices, or some nonempty component has its attachments in
`Sᵢ`, then `G` admits a proper 2-join. -/
theorem IsStriation.admitsProper2Join_of_strip (hL : IsStriation G S T)
    (hatt : ∀ F, IsComponent G (striationVertices S T)ᶜ F → F.Nonempty →
      (attachments G F (striationVertices S T)).Nonempty ∧
        ∃ k, attachments G F (striationVertices S T) ⊆ (S k).vertices)
    (hmid : ∀ j, (T j).middle = ∅)
    (hi : 2 < (S i).vertices.ncard ∨
      ∃ F, IsComponent G (striationVertices S T)ᶜ F ∧ F.Nonempty ∧
        attachments G F (striationVertices S T) ⊆ (S i).vertices) :
    AdmitsProper2Join G := by
  have hS := hL.isStrip i
  -- the neighbours in the strip of a vertex of an antistrip are the vertices of one end of the
  -- strip
  have hend := fun (j : Fin n) (w : V) (hw : w ∈ (T j).vertices) =>
    complete_to_one_end (hL.parallel_or_coParallel i j) (hmid j) hw
  have hdisj := Set.disjoint_left.mp hS.disjoint_left_right
  have hTY : ∀ A, antistripEnds G T A ⊆ (stripSide G S T i)ᶜ := fun A w ⟨⟨j, hw⟩, _⟩ hwi =>
    notMem_antistrip hL hwi j hw
  have hmeet := exists_mem_antistripEnds hL i hmid
  obtain ⟨j₁, j₂, hj⟩ := hL.nontrivial_antistrips
  -- one side consists of the strip `Sᵢ` and the components with attachments in it
  refine ⟨stripSide G S T i, (S i).left, (S i).right, (stripSide G S T i)ᶜ,
    antistripEnds G T (S i).left, antistripEnds G T (S i).right, isCompl_compl,
    .of_reachableIn ((S i).left_subset.trans Set.subset_union_left)
      ((S i).right_subset.trans Set.subset_union_left) hS.left_nonempty hS.right_nonempty
      hS.disjoint_left_right (fun v hv => exists_reachableIn_ends hatt hL subset_rfl hv) ?_,
    .of_reachableIn (hTY _) (hTY _) ((hmeet j₁).1.imp fun _ => And.right)
      ((hmeet j₁).2.imp fun _ => And.right) ?_
      (fun v hv => exists_reachableIn_antistripEnds hL hatt hmid hv) ?_, ?_⟩
  · -- a path with vertex set the side of `Sᵢ`
    intro a b ha hb p hp hpV
    obtain ⟨hside, hodd⟩ := eq_strip_of_path hL ha hb hp hpV
    refine ⟨hodd, ?_⟩
    rcases hi with hi | ⟨F, hF, ⟨f, hf⟩, hFi⟩
    · rw [← hside, ← hpV, ncard_setOf_mem hp.nodup,
        hp.isPathList.length_eq_pathLength_add_one] at hi
      obtain ⟨q, hq⟩ := hodd
      omega
    · exact (hF.subset hf (strip_subset_striationVertices S T i
        (hside.subset (Or.inr ⟨F, hF, hf, hFi⟩)))).elim
  · -- the end sets on the other side are disjoint
    refine Set.disjoint_left.mpr ?_
    rintro w ⟨⟨j, hw⟩, hwA⟩ ⟨-, hwB⟩
    obtain ⟨a, ha⟩ := hS.left_nonempty
    obtain ⟨b, hb⟩ := hS.right_nonempty
    rcases hend j w hw with h | h
    · exact hdisj (h.2 b ((S i).right_subset hb) (hwB b hb).symm) hb
    · exact hdisj ha (h.2 a ((S i).left_subset ha) (hwA a ha).symm)
  · -- the end sets on the other side meet two disjoint antistrips
    intro a b ha _ _ _ _
    obtain ⟨w, hw, hwA⟩ := (hmeet j₁).1
    obtain ⟨w', hw', hwA'⟩ := (hmeet j₂).1
    exact absurd ((ha.subset hwA).trans (ha.subset hwA').symm)
      ((hL.disjoint_antistrips hj).ne_of_mem hw hw')
  · -- the edges between the two sides
    refine fun u hu w hw => ⟨fun huw => ?_, fun h => h.elim (fun h => (h.2.2 u h.1).symm)
      fun h => (h.2.2 u h.1).symm⟩
    rcases mem_antistrip_or_mem_stripSide hatt w with ⟨j, hwj⟩ | ⟨k, hwk⟩
    · have huS := mem_strip_of_adj_antistrip hL hu hwj huw
      exact (hend j w hwj).imp (fun h => ⟨h.2 u huS huw, ⟨j, hwj⟩, h.1⟩)
        fun h => ⟨h.2 u huS huw, ⟨j, hwj⟩, h.1⟩
    · rw [← eq_of_adj_stripSide hatt hL hu hwk huw] at hwk
      exact (hw hwk).elim

end PaperLib.PerfectGraph

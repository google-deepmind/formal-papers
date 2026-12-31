/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.StripSystem.ConnectedSet.MinimalSet
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.StripSystem.ConnectedSet.Traversal
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathExtraction
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.VertexConnectivity
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.StripSystem.Axioms
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.StripSystem.ChoiceFormsLineGraph
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.StripSystem.Dictionary.Incidence
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.StripSystem.PathAttachment
import Mathlib.Tactic.TypeStar

/-!
# A choice of rungs with nonlocal attachments

Let `F` be a minimal connected set with nonlocal attachments to a maximal `J`-strip system `(S, N)`,
and let `R` be a choice of rungs such that the attachments of `F` on the chosen rungs are not local.
This file shows that there is an edge `ij` of `J` with one of two properties. In the first case,
some vertex of `F` is adjacent to the vertices in `N i` on all rungs at `i` other than `R i j`, and
every attachment on the rungs lies in `N i` or in `S i j`. In the second case, `F` is the vertex set
of a path and `ij` is a traversal of `R` with respect to the two ends of the path.

To see this, take the result on paths with nonlocal attachments to a choice of rungs. An enlargement
of `J` with a nondegenerate appearance is excluded. So there is an edge `ij` of `J` such that a path
in `F` attaches to the rung `R i j` and to the rungs next to it in one of four ways. In each of the
four cases, two attachments of the path do not form a local pair, so by minimality the path has
vertex set `F`. The first of the four cases gives the first property above, and the other three give
a traversal.

## Main results

* `MinimalNonlocalSet.exists_traversal_or_end`: the two outcomes

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V U : Type*} {G : SimpleGraph V} {J : SimpleGraph U} {S : U → U → Set V}
  {N : U → Set V} {F : Set V} {R : U → U → List V}

/-- Let `F` be a minimal connected set with nonlocal attachments to `(S, N)`, as in
`MinimalNonlocalSet`, and let `R` be a choice of rungs such that the attachments of `F` on the rungs
are not local. Then there is an edge `ij` of `J` such that one of two cases holds. In the first
case, some vertex of `F` is adjacent to every vertex of `N i` on a rung `R i w` with `w ≠ j`, and
every attachment of `F` on the rungs lies in `N i` or in `S i j`. In the second case, `F` is the
vertex set of a path from some `p₁` to some `p₂`, and `ij` is a traversal of `R` with respect to
`p₁` and `p₂`. -/
theorem MinimalNonlocalSet.exists_traversal_or_end [Finite V] [Finite U]
    (h : MinimalNonlocalSet G J S N F) (hR : RungChoice G J S N R)
    (hX : ¬ LocalForStripSystem J S N (attachments G F (rungUnion J R))) :
    ∃ i j : U, J.Adj i j ∧
      (((∃ p ∈ F, ∀ w : U, J.Adj i w → w ≠ j → ∀ z ∈ R i w, z ∈ N i → G.Adj z p) ∧
          ∀ z ∈ attachments G F (rungUnion J R), z ∈ N i ∨ z ∈ S i j) ∨
        ∃ (P : List V) (p₁ p₂ : V), IsPathFrom G P p₁ p₂ ∧ {z : V | z ∈ P} = F ∧
          IsTraversal G J N F p₁ p₂ R i j) := by
  have hJ := h.isVertexConnected
  have hSN := h.isJStripSystem
  have hKV : rungUnion J R ⊆ stripSystemVertices J S :=
    rungUnion_subset_stripSystemVertices hR.isUVRung
  have hFK : F ⊆ (rungUnion J R)ᶜ := h.subset_compl.trans (Set.compl_subset_compl.mpr hKV)
  -- no vertex of `F` saturates the line graph formed by the rungs
  have hmajor : ∀ y ∈ F, ¬ ∀ u, ((N u ∩ rungUnion J R) \ G.neighborSet y).Subsingleton := by
    intro y hy hsat
    obtain ⟨n, H, hForms⟩ := exists_formsLineGraph_of_rungs G h.isBerge J hJ S N hSN hR
    obtain ⟨φ⟩ := hForms.isAppearance.nonempty_iso
    exact h.not_saturates n H R φ hForms y hy
      ((saturatesLineGraph_iff_subsingleton hJ hSN hForms φ _).mpr hsat)
  -- there is an enlargement, which is excluded, or a path in `F` beside a rung `R i j`
  rcases exists_enlargement_or_path_beside_rung h.isBerge hJ hSN hR hFK h.connectedSet hX hmajor
    with ⟨m, J', henl, n, H', K', happ, hnd⟩ |
    ⟨i, j, hij, P, p₁, p₂, r₁, r₂, hP, hPF, hRij, hr₁, -, hcases⟩
  · exact absurd ⟨m, J', henl, n, H', K', happ, hnd fun n H => h.nondegenerate n H R⟩
      h.not_enlargement
  obtain ⟨hr₁L, hr₂L⟩ := hRij.ends_mem
  have hLS : ∀ z ∈ R i j, z ∈ S i j := (hR.isUVRung i j hij).mem_strip
  -- rungs of different edges are disjoint
  have hoff : ∀ a b : U, J.Adj a b → s(a, b) ≠ s(i, j) → ∀ z ∈ R a b, z ∉ R i j :=
    fun a b hab hne z hz hzL => hne
      (hSN.edge_eq_of_mem_strips hab hij ((hR.isUVRung a b hab).mem_strip z hz) (hLS z hzL))
  have hK : ∀ a b : U, J.Adj a b → ∀ z ∈ R a b, z ∈ rungUnion J R := fun a b hab z hz =>
    mem_rungUnion.mpr ⟨a, b, hab, hz⟩
  obtain ⟨hp₁, hp₂⟩ := hP.ends_mem
  have hconn := hP.isPathList.connectedSet_setOf_mem
  refine ⟨i, j, hij, ?_⟩
  rcases hcases.first_or_off_rung hP hr₁L hr₂L with
    ⟨h₁, ⟨x, ⟨hxL, hxr⟩, hxp⟩, hno⟩ | ⟨h₁, h₂, hno⟩
  · -- `p₁` sees the clique at `i`, and `p₂` sees a vertex of `R i j` other than `r₁`
    have h₁' : ∀ w : U, J.Adj i w → w ≠ j → ∀ z ∈ R i w, z ∈ N i → G.Adj z p₁ :=
      fun w hiw hwj z hz hzN => (h₁ z ⟨⟨hzN, hK i w hiw z hz⟩, fun e =>
        hoff i w hiw (fun e => hwj (Sym2.congr_right.mp e)) z hz (e ▸ hr₁L)⟩).symm
    -- the path has nonlocal attachments itself, so it is all of `F`
    have hPF' : {z : V | z ∈ P} = F := by
      obtain ⟨w, hiw, hwj, -⟩ := hJ.exists_adj_ne_ne i j j
      obtain ⟨y, hyR, hyS, hyN, -⟩ := (hR.isUVRung i w hiw).exists_head
      exact h.eq_of_not_local_pair (fun z hz => hPF z hz) hconn
        ⟨hKV (hK i j hij x hxL), p₂, hp₂, hxp.symm⟩
        ⟨hKV (hK i w hiw y hyR), p₁, hp₁, h₁' w hiw hwj y hyR hyN⟩
        (hSN.not_local_pair_at_vertex hij hiw hwj.symm (hLS x hxL)
          (fun hxN => hxr ((hr₁ x hxL).mp hxN)) hyS)
    refine Or.inl ⟨⟨p₁, hPF p₁ hp₁, h₁'⟩, ?_⟩
    rintro z ⟨hzK, f, hf, hzf⟩
    by_cases hz : z = r₁
    · rw [hz]
      exact Or.inl ((hr₁ r₁ hr₁L).mpr rfl)
    · rcases hno f (hPF'.superset hf) z hzK hz hzf.symm with ⟨-, hzN, -⟩ | ⟨-, hzL, -⟩
      · exact Or.inl hzN.1
      · exact Or.inr (hLS z hzL)
  · -- the only edges to the other rungs join `p₁` to `N i` and `p₂` to `N j`
    -- the path has nonlocal attachments itself, so it is all of `F`
    have hPF' : {z : V | z ∈ P} = F := by
      obtain ⟨w, w', hiw, hjw', -, -, hnd, hne, hne'⟩ :=
        exists_disjoint_edges_avoiding hJ hij s(i, j)
      obtain ⟨x, hxR, hxS, hxN, -⟩ := (hR.isUVRung i w hiw).exists_head
      obtain ⟨y, hyR, hyS, hyN, -⟩ := (hR.isUVRung j w' hjw').exists_head
      have hxK := hK i w hiw x hxR
      have hyK := hK j w' hjw' y hyR
      exact h.eq_of_not_local_pair (fun z hz => hPF z hz) hconn
        ⟨hKV hxK, p₁, hp₁, (h₁ x ⟨hxN, hxK⟩ (hoff i w hiw hne x hxR)).symm⟩
        ⟨hKV hyK, p₂, hp₂, (h₂ y ⟨hyN, hyK⟩ (hoff j w' hjw' hne' y hyR)).symm⟩
        (hSN.not_local_pair_of_disjoint_edges hiw hjw' hnd hxS hyS)
    refine Or.inr ⟨P, p₁, p₂, hP, hPF', hij, fun a b hab hne z hz f hf => ?_⟩
    have hzK := hK a b hab z hz
    have hzL := hoff a b hab hne z hz
    constructor
    · intro hzf
      exact (hno f (hPF'.superset hf) z hzK hzL hzf.symm).imp (fun h => ⟨h.2.1, h.1⟩)
        fun h => ⟨h.2.1, h.1⟩
    · rintro (⟨hzN, hfp⟩ | ⟨hzN, hfp⟩) <;> rw [hfp]
      · exact (h₁ z ⟨hzN, hzK⟩ hzL).symm
      · exact (h₂ z ⟨hzN, hzK⟩ hzL).symm

end PaperLib.PerfectGraph

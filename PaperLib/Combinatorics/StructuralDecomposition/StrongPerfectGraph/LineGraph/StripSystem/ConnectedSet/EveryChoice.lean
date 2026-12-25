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
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Subpaths
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.StripSystem.Axioms
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.StripSystem.ConnectedSet.NotAtOneVertex
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.StripSystem.ConnectedSet.PathOutcome
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.StripSystem.RungChoices
import Mathlib.Tactic.TypeStar

/-!
# Every choice of rungs has a traversal

Let `F` be a minimal connected set with nonlocal attachments to a maximal `J`-strip system. This
file first shows that `F` is the vertex set of a path, and that some choice of rungs has a traversal
`ij` with respect to the two ends of the path. For this, choose a rung with an attachment wherever a
strip has an attachment. Since the attachments are not all at one vertex of `J`, only the second
outcome for a choice of rungs is possible. It also follows that every strip with an attachment
belongs to an edge that contains `i` or `j`.

Then the file shows that every choice of rungs has a traversal with respect to the same two ends. We
change the choice one rung at a time. A choice with a traversal has two disjoint edges of `J` whose
rungs have neighbours in `F`, and we can take both of them different from the edge where the rung is
changed. After the change the attachments are still not local, and the first outcome for a choice of
rungs is impossible for two disjoint edges. So the new choice has a traversal.

## Main results

* `MinimalNonlocalSet.exists_traversal`: some choice of rungs has a traversal
* `MinimalNonlocalSet.exists_isTraversal`: every choice of rungs has a traversal

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V U : Type*} {G : SimpleGraph V} {J : SimpleGraph U} {S : U → U → Set V}
  {N : U → Set V} {F : Set V}

/-- Let `F` be a minimal connected set with nonlocal attachments to `(S, N)`, as in
`MinimalNonlocalSet`. Then `F` is the vertex set of a path from some `f₁` to some `fn`, and some
choice of rungs has a traversal `ij` with respect to `f₁` and `fn`, such that every edge of `J`
whose strip has a vertex with a neighbour in `F` contains `i` or `j`. -/
theorem MinimalNonlocalSet.exists_traversal [Finite V] [Finite U]
    (h : MinimalNonlocalSet G J S N F) :
    ∃ (P : List V) (f₁ fn : V) (R : U → U → List V) (i j : U), IsPathFrom G P f₁ fn ∧
      {z : V | z ∈ P} = F ∧ RungChoice G J S N R ∧ IsTraversal G J N F f₁ fn R i j ∧
      ∀ a b : U, J.Adj a b → ∀ z ∈ S a b, (∃ f ∈ F, G.Adj z f) →
        (a = i ∨ b = i) ∨ a = j ∨ b = j := by
  have hSN := h.isJStripSystem
  obtain ⟨R, hR, hmeet⟩ :=
    hSN.exists_rungChoice_meeting (attachments G F (stripSystemVertices J S))
  have hrung : ∀ a b : U, J.Adj a b → ∀ z ∈ S a b, (∃ f ∈ F, G.Adj z f) →
      ∃ y ∈ R a b, ∃ f ∈ F, G.Adj y f := by
    intro a b hab z hz hzF
    obtain ⟨y, hy, hyR⟩ := hmeet a b hab ⟨z, ⟨strip_subset_vertices hab hz, hzF⟩, hz⟩
    exact ⟨y, hyR, hy.2⟩
  -- the attachments on the rungs are not all at one vertex of `J`
  have hvertex : ∀ v : U, ¬ ∀ z ∈ attachments G F (rungUnion J R), ∀ a b : U, J.Adj a b →
      z ∈ S a b → v = a ∨ v = b := by
    intro v hv
    obtain ⟨a, b, hab, hav, hbv, z, hz, hzF⟩ := h.exists_adj_off_vertex v
    obtain ⟨y, hy, hyF⟩ := hrung a b hab z hz hzF
    exact (hv y ⟨mem_rungUnion.mpr ⟨a, b, hab, hy⟩, hyF⟩ a b hab
      ((hR.isUVRung a b hab).mem_strip y hy)).elim (fun e => hav e.symm) fun e => hbv e.symm
  have hX : ¬ LocalForStripSystem J S N (attachments G F (rungUnion J R)) := by
    rintro (⟨v, hv⟩ | ⟨u, v, huv, hS⟩)
    · exact hvertex v fun z hz a b hab hzS =>
        hSN.eq_or_eq_of_mem_strip_of_mem_N hab hzS (hv hz)
    · exact hvertex u fun z hz a b hab hzS => hSN.eq_or_eq_of_mem_strips hab huv hzS (hS hz)
  obtain ⟨i, j, hij, ⟨-, hends⟩ | ⟨P, f₁, fn, hP, hPF, hT⟩⟩ := h.exists_traversal_or_end hR hX
  · exact (hvertex i fun z hz a b hab hzS =>
      (hends z hz).elim (hSN.eq_or_eq_of_mem_strip_of_mem_N hab hzS)
        (hSN.eq_or_eq_of_mem_strips hab hij hzS)).elim
  · refine ⟨P, f₁, fn, R, i, j, hP, hPF, hR, hT, fun a b hab z hz hzF => ?_⟩
    obtain ⟨y, hy, f, hf, hyf⟩ := hrung a b hab z hz hzF
    by_cases he : s(a, b) = s(i, j)
    · exact Or.inl ((Sym2.eq_iff.mp he).imp And.left And.right)
    · have hyN : ∀ {w : U}, y ∈ N w → a = w ∨ b = w := fun hyw =>
        (hSN.eq_or_eq_of_mem_strip_of_mem_N hab ((hR.isUVRung a b hab).mem_strip y hy) hyw).imp
          Eq.symm Eq.symm
      exact ((hT.adj_iff a b hab he y hy f hf).mp hyf).imp (fun e => hyN e.1) fun e => hyN e.1

/-- Let `F` be a minimal connected set with nonlocal attachments to `(S, N)`, as in
`MinimalNonlocalSet`, and let `F` be the vertex set of a path from `f₁` to `fn`. If a choice of
rungs has rungs with neighbours in `F` for two edges of `J` with no common end, then it has a
traversal with respect to `f₁` and `fn`. -/
private theorem MinimalNonlocalSet.exists_isTraversal_of_disjoint_edges [Finite V] [Finite U]
    (h : MinimalNonlocalSet G J S N F) {P : List V} {f₁ fn : V} (hP : IsPathFrom G P f₁ fn)
    (hPF : {z : V | z ∈ P} = F) {R : U → U → List V} (hR : RungChoice G J S N R) {a b c d : U}
    (hab : J.Adj a b) (hcd : J.Adj c d) (hnd : [a, b, c, d].Nodup) {x y : V} (hx : x ∈ R a b)
    (hxF : ∃ f ∈ F, G.Adj x f) (hy : y ∈ R c d) (hyF : ∃ f ∈ F, G.Adj y f) :
    ∃ i j : U, IsTraversal G J N F f₁ fn R i j := by
  have hSN := h.isJStripSystem
  have hxS := (hR.isUVRung a b hab).mem_strip x hx
  have hyS := (hR.isUVRung c d hcd).mem_strip y hy
  have hxX : x ∈ attachments G F (rungUnion J R) := ⟨mem_rungUnion.mpr ⟨a, b, hab, hx⟩, hxF⟩
  have hyX : y ∈ attachments G F (rungUnion J R) := ⟨mem_rungUnion.mpr ⟨c, d, hcd, hy⟩, hyF⟩
  obtain ⟨i, j, hij, ⟨-, hends⟩ | ⟨P', p₁, p₂, hP', hPF', hT⟩⟩ :=
    h.exists_traversal_or_end hR fun hlocal =>
      hSN.not_local_pair_of_disjoint_edges hab hcd hnd hxS hyS
        (hlocal.mono (Set.insert_subset hxX (Set.singleton_subset_iff.mpr hyX)))
  · -- all attachments would be in strips at `i`
    exfalso
    have hi : ∀ {z : V} {u v : U}, z ∈ attachments G F (rungUnion J R) → J.Adj u v → z ∈ S u v →
        i = u ∨ i = v := fun hz huv hzS =>
      (hends _ hz).elim (hSN.eq_or_eq_of_mem_strip_of_mem_N huv hzS)
        (hSN.eq_or_eq_of_mem_strips huv hij hzS)
    rcases hi hxX hab hxS with rfl | rfl <;> rcases hi hyX hcd hyS with rfl | rfl <;>
      simp at hnd
  · rcases hP.ends_eq_of_vertex_set_eq hP' (Set.ext_iff.mp (hPF.trans hPF'.symm)) with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨i, j, hT⟩
    · exact ⟨j, i, hT.symm⟩

/-- Let `F` be a minimal connected set with nonlocal attachments to `(S, N)`, as in
`MinimalNonlocalSet`, and let `F` be the vertex set of a path from `f₁` to `fn`. If some choice of
rungs has a traversal with respect to `f₁` and `fn`, then every choice of rungs has one. -/
theorem MinimalNonlocalSet.exists_isTraversal [Finite V] [Finite U]
    (h : MinimalNonlocalSet G J S N F) {P : List V} {f₁ fn : V} (hP : IsPathFrom G P f₁ fn)
    (hPF : {z : V | z ∈ P} = F) {R₀ R : U → U → List V} (hR₀ : RungChoice G J S N R₀) {i j : U}
    (hT₀ : IsTraversal G J N F f₁ fn R₀ i j) (hR : RungChoice G J S N R) :
    ∃ i' j' : U, IsTraversal G J N F f₁ fn R i' j' := by
  by_contra hcon
  have hf₁ : f₁ ∈ F := hPF.subset hP.ends_mem.1
  have hfn : fn ∈ F := hPF.subset hP.ends_mem.2
  -- two choices that differ on one edge `ab`, such that only the first one has a traversal
  obtain ⟨a, b, R₁, R₂, -, hR₁, hR₂, ⟨i', j', hT⟩, hnot, hagree⟩ :=
    exists_adjacent_rungChoices
      (P := fun R' => ∃ i' j' : U, IsTraversal G J N F f₁ fn R' i' j')
      (fun _ _ hRR' ⟨i', j', hT⟩ => ⟨i', j', hT.congr hRR'⟩) hR₀ hR ⟨i, j, hT₀⟩ hcon
  obtain ⟨w, w', hiw, hjw', hnd, hne, hne', ⟨z, hz, hzf⟩, z', hz', hzf'⟩ :=
    hT.exists_disjoint_edges h.isVertexConnected hR₁ hf₁ hfn s(a, b)
  rw [hagree _ _ hiw hne] at hz
  rw [hagree _ _ hjw' hne'] at hz'
  exact hnot (h.exists_isTraversal_of_disjoint_edges hP hPF hR₂ hiw hjw' hnd hz ⟨f₁, hf₁, hzf⟩ hz'
    ⟨fn, hfn, hzf'⟩)

end PaperLib.PerfectGraph

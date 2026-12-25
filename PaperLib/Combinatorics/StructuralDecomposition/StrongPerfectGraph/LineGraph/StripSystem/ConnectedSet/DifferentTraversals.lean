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
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.StripSystem.Axioms
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.StripSystem.ConnectedSet.EveryChoice
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.StripSystem.EnlargeStrip
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.StripSystem.RungChoices
import Mathlib.Tactic.TypeStar

/-!
# Two choices of rungs with different traversals

Let `F` be a minimal connected set with nonlocal attachments to a maximal `J`-strip system, let `F`
be the vertex set of a path from `f₁` to `fn`, and let `ij` be a traversal of a choice of rungs
`R₀`. This file shows that some choice of rungs has a traversal on a different edge of `J`.

Suppose every traversal of every choice is `ij` or `ji`. Let `y` be a vertex in the strip of another
edge. We take a choice of rungs through `y` and through a vertex `z ∈ N i` of `R₀` that is adjacent
to `f₁`. If its traversal is `ij`, then `y` is adjacent to `f₁` exactly when it is in `N i`, to `fn`
exactly when it is in `N j`, and to no other vertex of `F`. If its traversal is `ji`, then the
adjacency of `z` and `f₁` gives `f₁ = fn`, and the same holds. So `F` can be added to the strip of
`ij`, with `f₁` added to `N i` and `fn` added to `N j`. The path is a rung of the larger strip. This
contradicts maximality.

## Main results

* `MinimalNonlocalSet.exists_different_traversal`: a traversal on a different edge

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V U : Type*} {G : SimpleGraph V} {J : SimpleGraph U} {S : U → U → Set V}
  {N : U → Set V} {F : Set V}

/-- Let `F` be a minimal connected set with nonlocal attachments to `(S, N)`, as in
`MinimalNonlocalSet`, let `F` be the vertex set of a path from `f₁` to `fn`, and let `ij` be a
traversal of a choice of rungs with respect to `f₁` and `fn`. Then some choice of rungs has a
traversal with respect to `f₁` and `fn` that is a different edge of `J`. -/
theorem MinimalNonlocalSet.exists_different_traversal [Finite V] [Finite U]
    (h : MinimalNonlocalSet G J S N F) {P : List V} {f₁ fn : V} (hP : IsPathFrom G P f₁ fn)
    (hPF : {z : V | z ∈ P} = F) {R₀ : U → U → List V} (hR₀ : RungChoice G J S N R₀) {i j : U}
    (hT₀ : IsTraversal G J N F f₁ fn R₀ i j) :
    ∃ (R : U → U → List V) (i' j' : U), RungChoice G J S N R ∧
      IsTraversal G J N F f₁ fn R i' j' ∧ s(i', j') ≠ s(i, j) := by
  have hSN := h.isJStripSystem
  have hij := hT₀.adj
  have hPF' : ∀ x ∈ P, x ∈ F := fun x hx => hPF.subset hx
  have hf₁ := hPF' f₁ hP.ends_mem.1
  have hfn := hPF' fn hP.ends_mem.2
  by_contra hcon
  have hadj : ∀ a b : U, J.Adj a b → s(a, b) ≠ s(i, j) → ∀ y ∈ S a b, ∀ f ∈ F,
      (G.Adj y f ↔ (y ∈ N i ∧ f = f₁) ∨ (y ∈ N j ∧ f = fn)) := by
    intro a b hab hne y hyS f hf
    -- a choice of rungs through `y` and an end `z ∈ N i` of a rung of `R₀` for another edge
    obtain ⟨w, hiw, hwj, hwe⟩ := exists_adj_avoiding h.isVertexConnected i j s(a, b)
    obtain ⟨z, hz, hzN, hzf⟩ := hT₀.exists_adj_first hR₀ hf₁ hiw hwj
    have hzS := (hR₀.isUVRung i w hiw).mem_strip z hz
    obtain ⟨R, hR, hyR, hzR⟩ := hSN.exists_rungChoice_through_pair hab hiw hwe.symm hyS hzS
    obtain ⟨i', j', hT⟩ := h.exists_isTraversal hP hPF hR₀ hT₀ hR
    have he : s(i', j') = s(i, j) := by
      by_contra hne'
      exact hcon ⟨R, i', j', hR, hT, hne'⟩
    rcases Sym2.eq_iff.mp he with ⟨hi, hj⟩ | ⟨hi, hj⟩ <;> rw [hi, hj] at hT
    · exact hT.adj_iff a b hab hne y hyR f hf
    · have hiw' : s(i, w) ≠ s(j, i) := fun e => hwj (Sym2.congr_right.mp (e.trans Sym2.eq_swap))
      have hzj : z ∉ N j := hSN.notMem_N_of_mem_strip hiw hij.ne' hwj.symm hzS
      have hends : f₁ = fn :=
        (((hT.adj_iff i w hiw hiw' z hzR f₁ hf₁).mp hzf).resolve_left fun e => hzj e.1).2
      have hy := hT.symm.adj_iff a b hab hne y hyR f hf
      rw [← hends] at hy ⊢
      exact hy
  have hPN : ∀ x ∈ P, ∀ w : U, x ∉ N w := fun x hx w hxN =>
    h.subset_compl (hPF' x hx) (hSN.N_subset_vertices w hxN)
  -- add `F` to the strip of `ij`, add `f₁` to `N i`, and add `fn` to `N j`
  refine hSN.false_of_enlarge_strip
    (A := fun w => {x : V | (w = i ∧ x = f₁) ∨ (w = j ∧ x = fn)}) h.maximal hij h.nonempty
    h.subset_compl ?_ ?_ fun p hp =>
      ⟨P, f₁, fn, hP, fun x hx => Or.inr (hPF' x hx), ?_, ?_, hPF.superset hp⟩
  · rintro w x (⟨hw, hx⟩ | ⟨hw, hx⟩) <;> rw [hx]
    · exact ⟨hf₁, Or.inl hw⟩
    · exact ⟨hfn, Or.inr hw⟩
  · intro p hp a b hab hne y hyS
    rw [G.adj_comm, hadj a b hab hne y hyS p hp]
    constructor
    · rintro (⟨hyN, e⟩ | ⟨hyN, e⟩)
      · exact ⟨i, Or.inl ⟨rfl, e⟩, hyN⟩
      · exact ⟨j, Or.inr ⟨rfl, e⟩, hyN⟩
    · rintro ⟨w, ⟨hw, e⟩ | ⟨hw, e⟩, hyN⟩ <;> rw [hw] at hyN
      · exact Or.inl ⟨hyN, e⟩
      · exact Or.inr ⟨hyN, e⟩
  · intro x hx
    constructor
    · rintro (hxN | ⟨-, e⟩ | ⟨e, -⟩)
      · exact absurd hxN (hPN x hx i)
      · exact e
      · exact absurd e hij.ne
    · exact fun e => Or.inr (Or.inl ⟨rfl, e⟩)
  · intro x hx
    constructor
    · rintro (hxN | ⟨e, -⟩ | ⟨-, e⟩)
      · exact absurd hxN (hPN x hx j)
      · exact absurd e hij.ne'
      · exact e
    · exact fun e => Or.inr (Or.inr ⟨rfl, e⟩)

end PaperLib.PerfectGraph

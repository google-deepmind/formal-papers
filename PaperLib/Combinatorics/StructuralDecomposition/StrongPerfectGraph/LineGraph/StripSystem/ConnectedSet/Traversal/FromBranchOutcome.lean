/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.StripSystem.ConnectedSet.Traversal.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.StripSystem.Axioms
import Mathlib.Tactic.TypeStar

/-!
# The conditions of a traversal from the branch outcome

In the step on unique traversals, three subcases of the branch outcome of the result on paths with
nonlocal attachments remain. Once the branch is read as an edge `ij` of `J`, all three say the same
thing about the edges leaving `F`. This file shows that this common content gives a traversal. Let
`F` be the vertex set of a path `Q` with vertices `p₁` and `p₂`, and let `Nc₁ ⊆ N i` and `Nc₂ ⊆ N j`
contain the first ends of the chosen rungs at `i` and at `j`. Suppose `p₁` is complete to `Nc₁` off
`R i j`, `p₂` is complete to `Nc₂` off `R i j`, and every edge from `Q` to the rungs outside `R i j`
goes from `p₁` to `Nc₁` or from `p₂` to `Nc₂`. Then `ij` is a traversal with ends `p₁` and `p₂`.

## Main results

* `isTraversal_of_branch_conditions`: the traversal

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V U : Type*}

/-- A `uv`-rung has at most one vertex in `N u`. -/
theorem eq_of_mem_rung_inter_N {G : SimpleGraph V} {J : SimpleGraph U} {S : U → U → Set V}
    {N : U → Set V} {u v : U} {Q : List V} (hQ : IsUVRung G J S N u v Q)
    {x y : V} (hx : x ∈ Q) (hxN : x ∈ N u) (hy : y ∈ Q) (hyN : y ∈ N u) : x = y := by
  obtain ⟨s, -, -, -, huniq⟩ := exists_rung_head hQ
  rw [huniq x hx hxN, huniq y hy hyN]

/-- Let `(S, N)` be a `J`-strip system, let `R` be a choice of `uv`-rungs, and let `F` be the vertex
set of a list `Q` containing `p₁` and `p₂`. Let `ij` be an edge of `J`, and let `Nc1 ⊆ N i` and `Nc2
⊆ N j` be sets such that every rung at `i` has its first end in `Nc1` and every rung at `j` has its
first end in `Nc2`. Suppose `p₁` is adjacent to every vertex of `Nc1` off `R i j`, `p₂` is adjacent
to every vertex of `Nc2` off `R i j`, and every edge from `Q` to a rung vertex off `R i j` goes from
`p₁` to `Nc1` or from `p₂` to `Nc2`. Then `ij` is a traversal of `R` with ends `p₁` and `p₂`. -/
theorem isTraversal_of_branch_conditions
    {G : SimpleGraph V} {J : SimpleGraph U} {S : U → U → Set V} {N : U → Set V}
    (hSN : IsJStripSystem G J S N)
    {R : U → U → List V} (hR : ∀ u v : U, J.Adj u v → IsUVRung G J S N u v (R u v))
    {F : Set V} {Q : List V} {p₁ p₂ : V} (hQF : F = {x : V | x ∈ Q})
    (hp₁ : p₁ ∈ F) (hp₂ : p₂ ∈ F)
    {Nc1 Nc2 : Set V} {i j : U} (hij : J.Adj i j)
    (hNc1 : Nc1 ⊆ N i) (hNc2 : Nc2 ⊆ N j)
    (hhead1 : ∀ w : U, J.Adj i w → ∃ r : V, r ∈ R i w ∧ r ∈ N i ∧ r ∈ Nc1)
    (hU1 : ∀ x ∈ Nc1, x ∉ R i j → G.Adj p₁ x)
    (hU3 : ∀ x ∈ Q, ∀ y ∈ (⋃ (a : U) (b : U) (_ : J.Adj a b), {z : V | z ∈ R a b}),
      y ∉ R i j → G.Adj x y → (x = p₁ ∧ y ∈ Nc1) ∨ (x = p₂ ∧ y ∈ Nc2))
    (hhead2 : ∀ w : U, J.Adj j w → ∃ r : V, r ∈ R j w ∧ r ∈ N j ∧ r ∈ Nc2)
    (hU2 : ∀ x ∈ Nc2, x ∉ R i j → G.Adj p₂ x) :
    IsTraversal G J N F p₁ p₂ R i j := by
  classical
  -- a vertex of a rung at an edge different from `ij` is not on `R_ij`
  have hnotij : ∀ (a b : U), J.Adj a b → s(a, b) ≠ s(i, j) → ∀ z : V, z ∈ R a b → z ∉ R i j := by
    intro a b hab hne z hz hzij
    exact hne (edge_eq_of_mem_strips hSN hab hij
      (rung_subset_strip (hR a b hab) z hz)
      (rung_subset_strip (hR i j hij) z hzij))
  have hmemK : ∀ (a b : U), J.Adj a b → ∀ z : V, z ∈ R a b →
      z ∈ (⋃ (c : U) (d : U) (_ : J.Adj c d), {y : V | y ∈ R c d}) := by
    intro a b hab z hz
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
    exact ⟨a, b, hab, hz⟩
  refine ⟨hij, ?_, ?_, ?_⟩
  · -- first bullet
    intro w hwj hiw
    obtain ⟨r, hrR, hrN, hrNc⟩ := hhead1 w hiw
    have hne : s(i, w) ≠ s(i, j) := by
      intro h
      rcases Sym2.eq_iff.mp h with ⟨-, h2⟩ | ⟨h1, -⟩
      · exact hwj h2
      · exact hij.ne h1
    have hrnot : r ∉ R i j := hnotij i w hiw hne r hrR
    refine ⟨r, hrR, hrN, hrR, hp₁, (hU1 r hrNc hrnot).symm, ?_⟩
    intro a haR f hfF hadj
    have hfQ : f ∈ Q := by rw [hQF] at hfF; exact hfF
    have hanot : a ∉ R i j := hnotij i w hiw hne a haR
    rcases hU3 f hfQ a (hmemK i w hiw a haR) hanot hadj.symm with ⟨hfp, haNc⟩ | ⟨hfp, haNc⟩
    · refine ⟨?_, hfp⟩
      exact eq_of_mem_rung_inter_N (hR i w hiw) haR (hNc1 haNc) hrR hrN
    · exfalso
      have h1 : a ∈ S i w ∩ N j :=
        ⟨rung_subset_strip (hR i w hiw) a haR, hNc2 haNc⟩
      rw [strip_inter_N_eq_empty hSN hiw hij.ne.symm
        (fun h => hwj h.symm)] at h1
      exact h1
  · -- second bullet
    intro w hwi hjw
    obtain ⟨r, hrR, hrN, hrNc⟩ := hhead2 w hjw
    have hne : s(j, w) ≠ s(i, j) := by
      intro h
      rcases Sym2.eq_iff.mp h with ⟨h1, -⟩ | ⟨-, h2⟩
      · exact hij.ne h1.symm
      · exact hwi h2
    have hrnot : r ∉ R i j := hnotij j w hjw hne r hrR
    refine ⟨r, hrR, hrN, hrR, hp₂, (hU2 r hrNc hrnot).symm, ?_⟩
    intro a haR f hfF hadj
    have hfQ : f ∈ Q := by rw [hQF] at hfF; exact hfF
    have hanot : a ∉ R i j := hnotij j w hjw hne a haR
    rcases hU3 f hfQ a (hmemK j w hjw a haR) hanot hadj.symm with ⟨hfp, haNc⟩ | ⟨hfp, haNc⟩
    · exfalso
      have h1 : a ∈ S j w ∩ N i :=
        ⟨rung_subset_strip (hR j w hjw) a haR, hNc1 haNc⟩
      rw [strip_inter_N_eq_empty hSN hjw hij.ne
        (fun h => hwi h.symm)] at h1
      exact h1
    · refine ⟨?_, hfp⟩
      exact eq_of_mem_rung_inter_N (hR j w hjw) haR (hNc2 haNc) hrR hrN
  · -- third bullet
    intro u v huv hnd a haR f hfF hadj
    have hfQ : f ∈ Q := by rw [hQF] at hfF; exact hfF
    have hne : s(u, v) ≠ s(i, j) := by
      intro h
      rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> subst h1 <;> subst h2 <;> simp at hnd
    have hanot : a ∉ R i j := hnotij u v huv hne a haR
    have hiuv : i ≠ u ∧ i ≠ v ∧ j ≠ u ∧ j ≠ v := by
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil,
        and_true, not_or] at hnd
      refine ⟨?_, ?_, ?_, ?_⟩ <;> intro h <;> subst h <;> tauto
    rcases hU3 f hfQ a (hmemK u v huv a haR) hanot hadj.symm with ⟨-, haNc⟩ | ⟨-, haNc⟩
    · have h1 : a ∈ S u v ∩ N i :=
        ⟨rung_subset_strip (hR u v huv) a haR, hNc1 haNc⟩
      rw [strip_inter_N_eq_empty hSN huv hiuv.1 hiuv.2.1] at h1
      exact h1
    · have h1 : a ∈ S u v ∩ N j :=
        ⟨rung_subset_strip (hR u v huv) a haR, hNc2 haNc⟩
      rw [strip_inter_N_eq_empty hSN huv hiuv.2.2.1 hiuv.2.2.2] at h1
      exact h1

end PaperLib.PerfectGraph

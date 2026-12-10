/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.StripSystem.Defs
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.PathGlue
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.PathThroughConnectedSet
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.StripSystem.Axioms
import Mathlib.Tactic.TypeStar

/-!
# The minimal set is the vertex set of a path

Let `F` be a connected set outside a strip system that is minimal with nonlocal attachments, and
suppose two edges of `J` with no common end have strips meeting its attachments. This file shows
that `F` is the vertex set of a path. Take attachments `x` and `x'` in the two strips, which form a
nonlocal pair. A shortest path in `F` between a neighbour of `x` and a neighbour of `x'` has
nonlocal attachments, so by minimality its vertex set is `F`.

## Main results

* `exists_path_eq_of_minimal_nonlocal`: the minimal set is a path

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

/-- Let `(S, N)` be a `J`-strip system with `J` 3-connected, and let `F` be a nonempty connected set
outside the system such that every connected subset of `F` whose attachments are not local equals
`F`. Suppose two edges of `J` with four distinct ends have strips meeting the attachments of `F`.
Then `F` is the vertex set of a path from `f₁` to `fn`, for some `f₁` and `fn`. -/
theorem exists_path_eq_of_minimal_nonlocal {V U : Type*} [Finite V] [Finite U]
    (G : SimpleGraph V) (J : SimpleGraph U)
    (S : U → U → Set V) (N : U → Set V) (hSN : IsJStripSystem G J S N)
    (F : Set V) (hFcompl : F ⊆ (stripSystemVertices J S)ᶜ)
    (hFconn : ConnectedSet G F)
    (hFmin : ∀ F₁ : Set V, F₁ ⊆ F → ConnectedSet G F₁ →
      ¬ LocalForStripSystem J S N (attachments G F₁ (stripSystemVertices J S)) → F₁ = F)
    (hdisjActive : ∃ u v u' v' : U, J.Adj u v ∧ J.Adj u' v' ∧ [u, v, u', v'].Nodup ∧
      (attachments G F (stripSystemVertices J S) ∩ S u v).Nonempty ∧
      (attachments G F (stripSystemVertices J S) ∩ S u' v').Nonempty) :
    ∃ (P : List V) (f₁ fn : V), IsPathFrom G P f₁ fn ∧ F = {x : V | x ∈ P} := by
  have := Fintype.ofFinite U
  have := Fintype.ofFinite V
  classical
  obtain ⟨u, v, u', v', huv, hu'v', hnd, hx, hx'⟩ := hdisjActive
  obtain ⟨x, hxa, hxS⟩ := hx
  obtain ⟨x', hx'a, hx'S⟩ := hx'
  -- The two chosen attachments lie outside `F` and each has a neighbour in `F`.
  have hxV : x ∈ stripSystemVertices J S := hxa.1
  have hx'V : x' ∈ stripSystemVertices J S := hx'a.1
  have hxF : x ∉ F := fun h => (hFcompl h) hxV
  have hx'F : x' ∉ F := fun h => (hFcompl h) hx'V
  -- The two edges are disjoint, so the two strips are distinct and anticomplete.
  have hedge : s(u, v) ≠ s(u', v') := by
    intro h
    rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> subst h1 <;> subst h2 <;> simp at hnd
  have hne : x ≠ x' := by
    intro h
    subst h
    exact hedge (edge_eq_of_mem_strips hSN huv hu'v' hxS hx'S)
  have hnadj : ¬ G.Adj x x' :=
    not_adj_of_disjoint_edges hSN huv hu'v' hnd hxS hx'S
  -- A path from `x` to `x'` whose interior is a connected subset of `F` attached to both.
  obtain ⟨p, hp, h3, hint, hconn, ⟨d, hd, hxd⟩, ⟨d', hd', hx'd'⟩⟩ :=
    exists_path_interior_attached hFconn hne hnadj hxa.2 hx'a.2
  set F₁ : Set V := {z : V | z ∈ interior p} with hF₁
  have hxF₁ : x ∈ attachments G F₁ (stripSystemVertices J S) := ⟨hxV, d, hd, hxd⟩
  have hx'F₁ : x' ∈ attachments G F₁ (stripSystemVertices J S) := ⟨hx'V, d', hd', hx'd'⟩
  -- `{x, x'}` is not local, hence neither is the whole attachment set of `F₁`.
  have hnotlocal :
      ¬ LocalForStripSystem J S N (attachments G F₁ (stripSystemVertices J S)) := by
    rintro (⟨w, hw⟩ | ⟨a, b, hab, hsub⟩)
    · have hxNw : x ∈ N w := hw hxF₁
      have hx'Nw : x' ∈ N w := hw hx'F₁
      have hwuv : w = u ∨ w = v := by
        by_contra hc
        push Not at hc
        have h0 : x ∈ S u v ∩ N w := ⟨hxS, hxNw⟩
        rw [strip_inter_N_eq_empty hSN huv hc.1 hc.2] at h0
        exact h0
      have hwu'v' : w = u' ∨ w = v' := by
        by_contra hc
        push Not at hc
        have h0 : x' ∈ S u' v' ∩ N w := ⟨hx'S, hx'Nw⟩
        rw [strip_inter_N_eq_empty hSN hu'v' hc.1 hc.2] at h0
        exact h0
      rcases hwuv with rfl | rfl <;> rcases hwu'v' with h | h <;> subst h <;> simp at hnd
    · have h1 : s(a, b) = s(u, v) :=
        edge_eq_of_mem_strips hSN hab huv (hsub hxF₁) hxS
      have h2 : s(a, b) = s(u', v') :=
        edge_eq_of_mem_strips hSN hab hu'v' (hsub hx'F₁) hx'S
      exact hedge (h1.symm.trans h2)
  -- Minimality of `F` forces `F` to be that interior.
  have hFeq : F₁ = F := hFmin F₁ hint hconn hnotlocal
  refine ⟨interior p, p[1]'(by omega), p[p.length - 2]'(by omega),
    isPathFrom_interior hp.1 h3, ?_⟩
  rw [← hFeq]

end PaperLib.PerfectGraph

/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.StripSystem.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.StripSystem.Axioms
import Mathlib.Tactic.TypeStar

/-!
# Choosing a rung on every edge

Let `(S, N)` be a `J`-strip system, and let `R₀` be a `uv`-rung. This file chooses a rung for every
edge of `J`, such that the rung for `vu` is the reverse of the rung for `uv` and the rung for `uv`
is `R₀`. Every edge has a rung, by the axioms of a strip system. The reverse of an `ab`-rung is a
`ba`-rung, since reversing exchanges the two ends and the strips `S a b` and `S b a` are equal.

## Main results

* `isUVRung_reverse`: reversing a rung
* `exists_symmetric_rung_family`: a symmetric choice through `R₀`

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V U : Type*} {G : SimpleGraph V} {J : SimpleGraph U}
  {S : U → U → Set V} {N : U → Set V}

/-- In a `J`-strip system, the reverse of an `ab`-rung is a `ba`-rung. -/
theorem isUVRung_reverse (hSN : IsJStripSystem G J S N) {a b : U} {R : List V}
    (hR : IsUVRung G J S N a b R) : IsUVRung G J S N b a R.reverse := by
  obtain ⟨hab, s, t, hpath, hsub, hs, ht⟩ := hR
  refine ⟨hab.symm, t, s, isPathFrom_reverse hpath, ?_, ?_, ?_⟩
  · intro x hx
    rw [List.mem_reverse] at hx
    rw [← IsJStripSystem.symm hSN _ _ hab]
    exact hsub x hx
  · intro x hx
    rw [List.mem_reverse] at hx
    exact ht x hx
  · intro x hx
    rw [List.mem_reverse] at hx
    exact hs x hx

/-- Let `(S, N)` be a `J`-strip system and let `R₀` be a `uv`-rung. Then there is a choice of rungs
`R`, with an `ab`-rung `R a b` for every edge `ab` of `J`, such that `R b a` is the reverse of `R a
b` and `R u v = R₀`. -/
theorem exists_symmetric_rung_family [Finite U]
    (hSN : IsJStripSystem G J S N) {u v : U} (huv : J.Adj u v)
    {R₀ : List V} (hR₀ : IsUVRung G J S N u v R₀) :
    ∃ R : U → U → List V,
      (∀ a b : U, J.Adj a b → IsUVRung G J S N a b (R a b)) ∧
      (∀ a b : U, J.Adj a b → R b a = (R a b).reverse) ∧
      R u v = R₀ := by
  have := Fintype.ofFinite U
  classical
  obtain ⟨Rs, hRs, -⟩ := IsJStripSystem.exists_special_rungs hSN
  have huvne : u ≠ v := huv.ne
  obtain ⟨f, hfinj⟩ : ∃ f : U → ℕ, Function.Injective f :=
    ⟨fun a => ((Fintype.equivFin U a : Fin (Fintype.card U)) : ℕ),
      fun a b h => (Fintype.equivFin U).injective (Fin.ext h)⟩
  refine ⟨fun a b =>
      if a = u ∧ b = v then R₀
      else if a = v ∧ b = u then R₀.reverse
      else if f a < f b then Rs a b else (Rs b a).reverse, ?_, ?_, ?_⟩
  · intro a b hab
    dsimp only
    split_ifs with h1 h2 _
    · obtain ⟨rfl, rfl⟩ := h1
      exact hR₀
    · obtain ⟨rfl, rfl⟩ := h2
      exact isUVRung_reverse hSN hR₀
    · exact hRs a b hab
    · exact isUVRung_reverse hSN (hRs b a hab.symm)
  · intro a b hab
    have hne : a ≠ b := hab.ne
    have hfab : f a ≠ f b := fun h => hne (hfinj h)
    dsimp only
    split_ifs with h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 <;>
      simp_all <;> omega
  · dsimp only
    rw [ite_eq_left (And.intro rfl rfl)]

/-- **A symmetric choice of rungs meets each strip in exactly its own rung.**

The vertex set of the appearance `L(H)` that a choice of rungs forms is
`K = ⋃_{cd ∈ E(J)} V(R_cd)`.  Because the strips are pairwise disjoint and the family is
symmetric, `K ∩ S_{ab}` is exactly `V(R_ab)`: no *other* vertex of the strip `S_{ab}` sneaks into
`K`.  This is what makes `G|K` decompose into the rungs. -/
private theorem mem_rung_of_mem_union (h : IsJStripSystem G J S N) {R : U → U → List V}
    (hR : ∀ a b : U, J.Adj a b → IsUVRung G J S N a b (R a b))
    (hsym : ∀ a b : U, J.Adj a b → R b a = (R a b).reverse)
    {a b : U} (hab : J.Adj a b) {x : V}
    (hxK : x ∈ ⋃ (c : U) (d : U) (_ : J.Adj c d), {z : V | z ∈ R c d})
    (hxS : x ∈ S a b) : x ∈ R a b := by
  simp only [Set.mem_iUnion, Set.mem_ofPred_eq] at hxK
  obtain ⟨c, d, hcd, hxcd⟩ := hxK
  have hxScd : x ∈ S c d := rung_subset_strip (hR c d hcd) x hxcd
  have hsame : s(a, b) = s(c, d) :=
    edge_eq_of_mem_strips h hab hcd hxS hxScd
  rcases Sym2.eq_iff.mp hsame with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1, h2]
    exact hxcd
  · rw [h1, h2, hsym c d hcd, List.mem_reverse]
    exact hxcd

end PaperLib.PerfectGraph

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
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.StripSystem.Axioms
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.StripSystem.SymmetricRungChoice
import Mathlib.Tactic.TypeStar

/-!
# A family of rungs through two given rungs

A `J`-strip system `(S, N)` in `G` gives a strip `S_{uv}` for each edge `uv` of `J` and a set `N_u`
for each vertex `u` of `J`. A `uv`-rung is a path in `S_{uv}` whose first vertex is its only vertex
in `N_u` and whose last vertex is its only vertex in `N_v`. A family of rungs picks one `ab`-rung
for each edge `ab` of `J`, with the `ba`-rung the reverse of the `ab`-rung. This file shows that for
edges `uv` and `uw` with a common end, any `uv`-rung and any `uw`-rung can be put into one such
family.

## Main results

* `exists_symmetric_rungs_through_two`: the family

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

/-- Let `uv` and `uw` be edges of `J` with `v ≠ w`, let `P` be a `uv`-rung and `Q` a `uw`-rung. Then
there is a family `R` of rungs, with `R a b` an `ab`-rung for every edge `ab` and `R b a` the
reverse of `R a b`, such that `R u v = P` and `R u w = Q`. -/
theorem exists_symmetric_rungs_through_two
    {V U : Type*} [Finite V] [Finite U]
    (G : SimpleGraph V) (J : SimpleGraph U)
    (S : U → U → Set V) (N : U → Set V)
    (hSN : IsJStripSystem G J S N)
    (u v w : U) (huv : J.Adj u v) (huw : J.Adj u w) (hvw : v ≠ w)
    (P Q : List V) (hP : IsUVRung G J S N u v P) (hQ : IsUVRung G J S N u w Q) :
    ∃ R : U → U → List V,
      (∀ a b : U, J.Adj a b → IsUVRung G J S N a b (R a b)) ∧
      (∀ a b : U, J.Adj a b → R b a = (R a b).reverse) ∧
      R u v = P ∧ R u w = Q := by
  have := Fintype.ofFinite V
  have := Fintype.ofFinite U
  classical
  obtain ⟨Rs, hRs, -⟩ := exists_special_rungs
      hSN
  obtain ⟨f, hfinj⟩ : ∃ f : U → ℕ, Function.Injective f :=
    ⟨fun a => ((Fintype.equivFin U a : Fin (Fintype.card U)) : ℕ),
      fun a b h => (Fintype.equivFin U).injective (Fin.ext h)⟩
  refine ⟨fun a b =>
      if a = u ∧ b = v then P
      else if a = v ∧ b = u then P.reverse
      else if a = u ∧ b = w then Q
      else if a = w ∧ b = u then Q.reverse
      else if f a < f b then Rs a b else (Rs b a).reverse, ?_, ?_, ?_, ?_⟩
  · intro a b hab
    dsimp only
    split_ifs with h1 h2 h3 h4 _
    · obtain ⟨rfl, rfl⟩ := h1
      exact hP
    · obtain ⟨rfl, rfl⟩ := h2
      exact isUVRung_reverse hSN hP
    · obtain ⟨rfl, rfl⟩ := h3
      exact hQ
    · obtain ⟨rfl, rfl⟩ := h4
      exact isUVRung_reverse hSN hQ
    · exact hRs a b hab
    · exact isUVRung_reverse hSN (hRs b a hab.symm)
  · intro a b hab
    have hne : a ≠ b := hab.ne
    have hfab : f a ≠ f b := fun h => hne (hfinj h)
    dsimp only
    split_ifs <;> simp_all <;> omega
  · dsimp only
    rw [ite_eq_left ⟨rfl, rfl⟩]
  · dsimp only
    simp [huv.ne, hvw.symm]

end PaperLib.PerfectGraph

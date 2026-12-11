/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Subgraph
import Mathlib.Data.Fin.VecNotation
import Mathlib.Logic.Equiv.PartialEquiv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.TypeStar

/-!
# A `K₃,₃` subgraph from six vertices

In one branch of the proof about cross tracks, the tracks become `P = p₁-p₂-p₃` and `Q = q₁-q₂-q₃`
with the edges `p₁q₁, p₁q₃, p₃q₁, p₃q₃` and the track `p₂q₂`. These nine edges form a `K₃,₃` with
sides `{p₁, p₃, q₂}` and `{q₁, q₃, p₂}`. This file builds that subgraph.

## Main results

* `exists_k33_subgraph_of_six`: the `K₃,₃` subgraph

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

-- `fin_cases` already reduces the `![…]` applications, so the `Matrix.cons_val_*` lemmas passed
-- to the case bashes below are redundant in most branches; they are kept because dropping them
-- makes the `simp only` fail outright in the branches where they *are* what closes the goal.

namespace PaperLib.PerfectGraph

variable {W : Type*}

/-- The subgraph spanned by six vertices arranged as a `K₃,₃`. -/
private def k33Subgraph (H : SimpleGraph W) (w : Fin 3 ⊕ Fin 3 → W)
    (hw : ∀ s t, (completeBipartiteGraph (Fin 3) (Fin 3)).Adj s t → H.Adj (w s) (w t)) :
    H.Subgraph where
  verts := Set.range w
  Adj := fun x y =>
    ∃ s t, (completeBipartiteGraph (Fin 3) (Fin 3)).Adj s t ∧ x = w s ∧ y = w t
  adj_sub := by rintro x y ⟨s, t, hst, rfl, rfl⟩; exact hw s t hst
  edge_vert := by rintro x y ⟨s, t, hst, rfl, rfl⟩; exact ⟨s, rfl⟩
  symm := by refine ⟨?_⟩; rintro x y ⟨s, t, hst, rfl, rfl⟩; exact ⟨t, s, hst.symm, rfl, rfl⟩

/-- **Six vertices in `K₃,₃` position span a `K₃,₃` subgraph.**

`w` names the six vertices, with `Sum.inl` indexing one side of the bipartition and `Sum.inr`
the other; `hw` says every cross pair is an edge of `H`. -/
private theorem exists_k33_subgraph {H : SimpleGraph W} (w : Fin 3 ⊕ Fin 3 → W)
    (hinj : Function.Injective w)
    (hw : ∀ s t, (completeBipartiteGraph (Fin 3) (Fin 3)).Adj s t → H.Adj (w s) (w t)) :
    ∃ J : H.Subgraph, Nonempty (J.coe ≃g completeBipartiteGraph (Fin 3) (Fin 3)) := by
  refine ⟨k33Subgraph H w hw, ⟨SimpleGraph.Iso.symm ?_⟩⟩
  refine ⟨Equiv.ofInjective w hinj, ?_⟩
  intro s t
  constructor
  · rintro ⟨s', t', hst', h1, h2⟩
    rw [hinj h1, hinj h2]
    exact hst'
  · intro h
    exact ⟨s, t, h, rfl, rfl⟩

/-- If `p₁, p₂, p₃, q₁, q₂, q₃` are distinct and each of `p₁, p₃, q₂` is adjacent to each of `q₁,
q₃, p₂`, then `H` has a subgraph isomorphic to `K₃,₃`. -/
theorem exists_k33_subgraph_of_six {H : SimpleGraph W} (p₁ p₂ p₃ q₁ q₂ q₃ : W)
    (hnd : [p₁, p₂, p₃, q₁, q₂, q₃].Nodup)
    (e11 : H.Adj p₁ q₁) (e13 : H.Adj p₁ q₃) (e1p : H.Adj p₁ p₂)
    (e31 : H.Adj p₃ q₁) (e33 : H.Adj p₃ q₃) (e3p : H.Adj p₃ p₂)
    (e21 : H.Adj q₂ q₁) (e23 : H.Adj q₂ q₃) (e2p : H.Adj q₂ p₂) :
    ∃ J : H.Subgraph, Nonempty (J.coe ≃g completeBipartiteGraph (Fin 3) (Fin 3)) := by
  -- `hnd` unfolds to the fifteen inequalities between the six vertices
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true] at hnd
  refine exists_k33_subgraph (Sum.elim ![p₁, p₃, q₂] ![q₁, q₃, p₂]) ?_ ?_
  · rintro (i | i) (j | j) h <;> fin_cases i <;> fin_cases j <;>
      simp only [Sum.elim_inl, Sum.elim_inr] at h <;> simp_all
  · have key : ∀ i j : Fin 3, H.Adj (![p₁, p₃, q₂] i) (![q₁, q₃, p₂] j) := by
      intro i j
      fin_cases i <;> fin_cases j <;> assumption
    rintro (i | i) (j | j) hst
    · exact absurd hst (by simp [_root_.completeBipartiteGraph_adj])
    · exact key i j
    · exact (key j i).symm
    · exact absurd hst (by simp [_root_.completeBipartiteGraph_adj])

end PaperLib.PerfectGraph

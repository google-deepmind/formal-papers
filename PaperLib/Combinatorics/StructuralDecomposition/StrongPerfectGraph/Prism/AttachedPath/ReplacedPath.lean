/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.AttachedPath.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.ConnectedUnion
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathExtraction
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Basic
import Mathlib.Tactic.TypeStar

/-!
# Replacing a path of a prism

Let `f` be a path from `s` to `t` outside a prism, where `s` sees the two vertices `a l` with
`l ≠ m` and `t` sees a vertex of `R m` other than `a m`. If there are no other edges between `f` and
the prism, except edges that end in `a m`, then `f` and `R m` without `a m` contain a path from `s`
to `b m`. This path together with the other two paths of the prism forms a new prism, in which `s`
takes the place of `a m`.

## Main results

* `JoinsTriangleToRung.exists_isPrism_update`: the new prism

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*} {G : SimpleGraph V} {a b : Fin 3 → V} {R : Fin 3 → List V} {f : List V}
  {s t : V} {m : Fin 3}

/-- Let `f` be a path from `s` to `t` outside a prism that joins the triangle `a` to the path `R m`.
Then there is a prism that differs from the given one only in the path `R m` and its end `a m`,
which is replaced by `s`. All vertices of the new path are in `f` or in `R m`, and `a m` is not on
it. -/
theorem JoinsTriangleToRung.exists_isPrism_update (hout : JoinsTriangleToRung G a R m f s t)
    (hf : IsPathOutsidePrism G a b R f s t) :
    ∃ P, IsPrism G (Function.update a m s) b (Function.update R m P) ∧
      ∀ z ∈ P, z ∈ f ∨ z ∈ R m ∧ z ≠ a m := by
  obtain ⟨h, hf, hfR⟩ := hf
  obtain ⟨hs, ht⟩ := hf.ends_mem
  obtain ⟨y, hy, hya, hty⟩ := hout.exists_adj
  obtain ⟨P, hP, hPS⟩ := ConnectedSet.exists_isPathFrom
    (hf.isPathList.connectedSet_setOf_mem.union
      (h.isPathFrom m).connectedSet_sdiff_first (Or.inr ⟨t, ht, y, ⟨hy, hya⟩, hty⟩))
    (Or.inl hs) (Or.inr ⟨h.b_mem m, (h.ne m).symm⟩)
  -- the edges between the new path and the other two paths
  have hcross : ∀ {l}, l ≠ m → ∀ {u v}, u ∈ P → v ∈ R l →
      (G.Adj u v ↔ (u = s ∧ v = a l) ∨ (u = b m ∧ v = b l)) := by
    intro l hl u v hu hv
    rcases hPS u hu with hu | hu
    · have hub : u ≠ b m := fun he => hfR hu m (he ▸ h.b_mem m)
      refine ⟨fun huv => ?_, ?_⟩
      · rcases hout.eq_of_adj hu hv (fun he => h.disjoint hl hv (he ▸ h.a_mem m)) huv with
          ⟨hus, -, hva⟩ | ⟨-, hlm⟩
        exacts [Or.inl ⟨hus, hva⟩, absurd hlm hl]
      · rintro (⟨rfl, rfl⟩ | ⟨he, -⟩)
        exacts [hout.adj hl, absurd he hub]
    · rw [h.adj_iff hl.symm hu.1 hv]
      refine or_congr (iff_of_false (fun hc => hu.2 hc.1) fun hc => ?_) Iff.rfl
      exact hfR hs m (hc.1 ▸ hu.1)
  refine ⟨P, ⟨fun i => ?_, fun i => ?_, fun {i j} hij u v hu hv => ?_⟩, hPS⟩
  · by_cases hi : i = m
    · subst hi
      simpa using hP
    · simpa [hi] using h.isPathFrom i
  · by_cases hi : i = m
    · subst hi
      simpa using fun he : s = b i => hfR hs i (he ▸ h.b_mem i)
    · simpa [hi] using h.ne i
  · by_cases hi : i = m
    · subst hi
      simp only [Function.update_self, Function.update_of_ne hij.symm] at hu hv ⊢
      exact hcross hij.symm hu hv
    · by_cases hj : j = m
      · subst hj
        simp only [Function.update_self, Function.update_of_ne hij] at hu hv ⊢
        rw [G.adj_comm, hcross hij hv hu]
        tauto
      · simp only [Function.update_of_ne hi, Function.update_of_ne hj] at hu hv ⊢
        exact h.adj_iff hij hu hv

end PaperLib.PerfectGraph

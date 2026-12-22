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
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathGlue
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.StripSystem.Axioms
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.TypeStar

/-!
# The hole through the single vertex

Let `L` be an `hj`-rung of positive length whose end `r` in `N h` is its only vertex adjacent to a
vertex `f₁` outside the strip system. Let `b` be a vertex of `N j` in another strip `S i j` that is
also adjacent to `f₁`. This file shows that `L` has odd length. The end of `L` in `N j` is adjacent
to `b`, by the axioms of a strip system, so `f₁`, `L` and `b` form a hole of length three more than
the length of `L`. This hole is even since `G` is Berge.

## Main results

* `odd_pathLength_rung_of_adj_ends`: the rung has odd length

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V U : Type*}

/-- Let `G` be Berge with a `J`-strip system `(S, N)`, let `ij` be an edge of `J`, and let `h ≠ i`.
Let `L` be an `hj`-rung of positive length, and let `f₁` lie outside the system. Suppose `r` is a
vertex of `L` in `N h` that is adjacent to `f₁`, and no other vertex of `L` is adjacent to `f₁`. If
some `b ∈ N j ∩ S i j` is adjacent to `f₁`, then `L` has odd length. -/
theorem odd_pathLength_rung_of_adj_ends {G : SimpleGraph V} (hG : IsBerge G) {J : SimpleGraph U}
    {S : U → U → Set V} {N : U → Set V} (hSN : IsJStripSystem G J S N)
    {h i j : U} (hij : J.Adj i j) (hhi : h ≠ i)
    {L : List V} (hL : IsUVRung G J S N h j L)
    {f₁ r b : V} (hf₁ : f₁ ∉ stripSystemVertices J S)
    (hrL : r ∈ L) (hrN : r ∈ N h) (hrf : G.Adj r f₁)
    (hruniq : ∀ x ∈ L, G.Adj x f₁ → x = r)
    (hbN : b ∈ N j) (hbS : b ∈ S i j) (hbf : G.Adj b f₁)
    (hpos : 0 < pathLength L) :
    Odd (pathLength L) := by
  classical
  have hhj : J.Adj h j := hL.1
  obtain ⟨-, s, t, hpath, hsub, hsN, htN⟩ := hL
  have hsL : s ∈ L := List.mem_of_mem_head? hpath.2.1
  have htL : t ∈ L := List.mem_of_getLast? hpath.2.2
  have hrs : r = s := (hsN r hrL).mp hrN
  subst hrs
  -- the two strips at `j`
  have hSjh : S j h = S h j := (IsJStripSystem.symm hSN _ _ hhj).symm
  have hSji : S j i = S i j := (IsJStripSystem.symm hSN _ _ hij).symm
  have hjh : J.Adj j h := hhj.symm
  have hji : J.Adj j i := hij.symm
  have hhine : h ≠ i := hhi
  -- `b` is not on the rung, and `f₁` is not either
  have hLsub : ∀ x ∈ L, x ∈ S h j := hsub
  have hbnotL : b ∉ L := by
    intro hbL
    have h1 : b ∈ S h j := hLsub b hbL
    have h2 : s(h, j) = s(i, j) :=
      edge_eq_of_mem_strips hSN hhj hij h1 hbS
    rcases Sym2.eq_iff.mp h2 with ⟨e1, -⟩ | ⟨e1, e2⟩
    · exact hhi e1
    · exact hij.ne' e2
  have hfnotL : f₁ ∉ L := fun hx =>
    hf₁ (strip_subset_vertices hhj (hLsub f₁ hx))
  have hbf₁ne : b ≠ f₁ := by
    intro hc
    exact hf₁ (hc ▸ strip_subset_vertices hij hbS)
  -- the edge `r_jh r_ji`
  have htb : G.Adj t b :=
    stripSystemNuv_complete hSN hjh hji hhi
      ⟨(htN t htL).mpr rfl, by rw [hSjh]; exact hLsub t htL⟩ ⟨hbN, by rw [hSji]; exact hbS⟩
  -- the second path of the cycle
  have hR : IsPathFrom G [b, f₁] b f₁ := by
    refine ⟨⟨by simp, by simp [hbf₁ne], ?_⟩, rfl, rfl⟩
    intro p q hp hq
    have hp' : p < 2 := by simpa using hp
    have hq' : q < 2 := by simpa using hq
    interval_cases p <;> interval_cases q <;> simp [hbf, hbf.symm]
  -- the cycle is a hole
  have hhole : IsHoleList G (L ++ [b, f₁]) := by
    refine glue_hole hpath hR ?_ ?_ ?_
    · intro x hx hxR
      have hx2 : x = b ∨ x = f₁ := by simpa using hxR
      rcases hx2 with hc | hc
      · exact hbnotL (hc ▸ hx)
      · exact hfnotL (hc ▸ hx)
    · intro x hx y hy
      have hy2 : y = b ∨ y = f₁ := by simpa using hy
      rcases hy2 with hyb | hyf
      · rw [hyb]
        constructor
        · intro hadj
          have hxNj := (mem_N_of_adj hSN hjh hji hhi
            (by rw [hSjh]; exact hLsub x hx) (by rw [hSji]; exact hbS) hadj).1
          exact Or.inl ⟨(htN x hx).mp hxNj, rfl⟩
        · rintro (⟨hxt, -⟩ | ⟨-, hc⟩)
          · rw [hxt]; exact htb
          · exact absurd hc hbf₁ne
      · rw [hyf]
        constructor
        · intro hadj
          exact Or.inr ⟨hruniq x hx hadj, rfl⟩
        · rintro (⟨-, hc⟩ | ⟨hxs, -⟩)
          · exact absurd hc.symm hbf₁ne
          · rw [hxs]; exact hrf
    · have := path_length_pos hpath.1
      simp only [pathLength] at hpos
      simp only [List.length_cons, List.length_nil]
      omega
  have heven := hG.even_of_isHoleList hhole
  simp only [List.length_append, List.length_cons, List.length_nil] at heven
  simp only [pathLength] at hpos ⊢
  have hlen : 0 < L.length := path_length_pos hpath.1
  rw [Nat.even_iff] at heven
  rw [Nat.odd_iff]
  omega

end PaperLib.PerfectGraph

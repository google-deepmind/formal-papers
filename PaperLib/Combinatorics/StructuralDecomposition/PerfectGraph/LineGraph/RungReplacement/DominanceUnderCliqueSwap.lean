/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.RungReplacement.DominantVertices
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.Defs
public import Mathlib.Data.Fin.VecNotation
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.RungReplacement.DominanceViaTriangles
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.RungReplacement.RungReplacementTheorem
import Mathlib.Tactic.TypeStar

/-!
# Dominance after changing one end clique

This file shows that dominance for the two end cliques does not change when a rung replacement
changes one clique. The proof uses the prisms related by rung replacement. It also handles end
cliques with only three vertices.

## Main definitions

* `SingleCliqueSwap`: one end clique changes, with matching prisms in both directions
* `OneCliqueReplacement`: at most one of the two end cliques changes

## Main results

* `dominant_iff_of_one_clique_replacement`: dominance is the same before and after the change
* `dominant_of_complete_remainders`: dominance from complete clique remainders

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

/-- Each triangle of `N` through two vertices other than `t`, one of them `anchor` (or with
`t = anchor`), lies in a prism of `G` with even paths of length at least two, and replacing `t` by
`t'` in that prism gives another prism. These are the two prisms to which
`two_le_neighbours_of_rung_replacement` applies. -/
@[expose] def SwapPrisms {V : Type*} (G : SimpleGraph V) (N M : Set V) (t t' anchor : V) : Prop :=
  ∀ x ∈ N \ {t}, ∀ z ∈ N \ {t}, x ≠ z → (t = anchor ∨ x = anchor ∨ z = anchor) →
    ∃ (b : Fin 3 → V) (P₁ P₂ P₃ P₁' : List V),
      b 0 ∈ M ∧ b 1 ∈ M ∧ b 2 ∈ M ∧ b 0 ≠ b 1 ∧ b 0 ≠ b 2 ∧ b 1 ≠ b 2 ∧
      FormPrism G ![t, x, z] b P₁ P₂ P₃ ∧
      Even (pathLength P₁) ∧ Even (pathLength P₂) ∧ Even (pathLength P₃) ∧
      2 ≤ pathLength P₁ ∧ 2 ≤ pathLength P₂ ∧ 2 ≤ pathLength P₃ ∧
      IsPathFrom G P₁' t' (b 0) ∧ FormPrism G ![t', x, z] b P₁' P₂ P₃

/-- One changed endpoint clique, with prism witnesses in both directions. -/
@[expose] def SingleCliqueSwap {V : Type*} (G : SimpleGraph V) (N M N' : Set V) : Prop :=
  ∃ t t' a a', t ∈ N ∧ t' ∈ N' ∧ a ∈ N ∧ a' ∈ N' ∧
    N' = (N \ {t}) ∪ {t'} ∧ N = (N' \ {t'}) ∪ {t} ∧
    SwapPrisms G N M t t' a ∧ SwapPrisms G N' M t' t a'

/-- The replacement changes at most one of the two distinguished cliques. The last
alternative reverses the names of the distinguished ends. -/
@[expose] def OneCliqueReplacement {V : Type*} (G : SimpleGraph V) (N₁ N₂ N₁' N₂' : Set V) : Prop :=
  (N₁' = N₁ ∧ N₂' = N₂) ∨
    (N₂' = N₂ ∧ SingleCliqueSwap G N₁ N₂ N₁') ∨
    (N₁' = N₁ ∧ SingleCliqueSwap G N₂ N₁ N₂')

private theorem subsingleton_after_swap {V : Type*} [Finite V]
    (G : SimpleGraph V) (hG : IsBerge G) (N M : Set V) (t t' y : V)
    (hN : 3 ≤ N.ncard) (hM : 3 ≤ M.ncard) (ht : t ∈ N)
    (anchor : V) (hanchor : anchor ∈ N)
    (hprisms : SwapPrisms G N M t t' anchor) (hy : IsDominantFor G N M y) :
    (((N \ {t}) ∪ {t'}) \ G.neighborSet y).Subsingleton := by
  have := Fintype.ofFinite V
  classical
  have htriN := (subsingleton_diff_iff_triangles
      hN).mp hy.1
  have htriM := (subsingleton_diff_iff_triangles
      hM).mp hy.2
  have key : ∀ x ∈ N \ {t}, ¬ G.Adj y x → G.Adj y t' := by
    intro x hx hnx
    obtain ⟨z, hzN, hz⟩ : (N \ ({t, x} : Set V)).Nonempty := by
      rw [Set.sdiff_nonempty]
      intro hsub
      have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
      have hpair := Set.ncard_pair (Ne.symm hx.2)
      omega
    have hzt : z ≠ t := fun h => hz (Or.inl h)
    have hzx : z ≠ x := fun h => hz (Or.inr h)
    obtain ⟨w, hwN, hwt, hwx, ha⟩ : ∃ w ∈ N, w ≠ t ∧ w ≠ x ∧
        (t = anchor ∨ x = anchor ∨ w = anchor) := by
      by_cases hat : anchor = t
      · exact ⟨z, hzN, hzt, hzx, Or.inl hat.symm⟩
      by_cases hax : anchor = x
      · exact ⟨z, hzN, hzt, hzx, Or.inr (Or.inl hax.symm)⟩
      · exact ⟨anchor, hanchor, hat, hax, Or.inr (Or.inr rfl)⟩
    have hwrem : w ∈ N \ {t} := ⟨hwN, hwt⟩
    obtain ⟨b, P₁, P₂, P₃, P₁', hb0, hb1, hb2, hb01, hb02, hb12, hpr,
      he1, he2, he3, hl1, hl2, hl3, hP₁', hpr'⟩ := hprisms x hx w hwrem hwx.symm ha
    have hmajor : MajorForPrism G ![t, x, w] b y := by
      constructor
      · simpa using htriN t ht x hx.1 w hwN (Ne.symm hx.2) hwt.symm hwx.symm
      · simpa using htriM (b 0) hb0 (b 1) hb1 (b 2) hb2 hb01 hb02 hb12
    have htwo := two_le_neighbours_of_rung_replacement G hG ![t, x, w] b
      P₁ P₂ P₃ hpr he2 he3 hl2 hl3 t' P₁' (by simpa using hpr') y hmajor
    by_contra hnt
    have hsub : ({t', x, w} : Set V) ∩ G.neighborSet y ⊆ {w} := by
      rintro v ⟨hv, hyv⟩
      rcases hv with rfl | rfl | rfl
      · exact (hnt hyv).elim
      · exact (hnx hyv).elim
      · rfl
    have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
    simp only [Set.ncard_singleton] at hle
    have htwo' : 2 ≤ (({t', x, w} : Set V) ∩ G.neighborSet y).ncard := by
      simpa using htwo
    omega
  rintro x ⟨hx, hnx⟩ z ⟨hz, hnz⟩
  rcases hx with hx | rfl <;> rcases hz with hz | rfl
  · exact hy.1 ⟨hx.1, hnx⟩ ⟨hz.1, hnz⟩
  · exact (hnz (key x hx hnx)).elim
  · exact (hnx (key z hz hnz)).elim
  · rfl

/-- If the end cliques change by one rung replacement and all four cliques have at least three
vertices, then a vertex is dominant for the old pair exactly when it is dominant for the new pair.
-/
theorem dominant_iff_of_one_clique_replacement {V : Type*} [Finite V]
    (G : SimpleGraph V) (hG : IsBerge G) (N₁ N₂ N₁' N₂' : Set V)
    (h₁ : 3 ≤ N₁.ncard) (h₂ : 3 ≤ N₂.ncard)
    (h₁' : 3 ≤ N₁'.ncard) (h₂' : 3 ≤ N₂'.ncard)
    (hrep : OneCliqueReplacement G N₁ N₂ N₁' N₂') (y : V) :
    IsDominantFor G N₁ N₂ y ↔ IsDominantFor G N₁' N₂' y := by
  classical
  have := Fintype.ofFinite V
  rcases hrep with ⟨he1, he2⟩ | ⟨he2, t, t', a, a', ht, ht', ha, ha', heq, heq', hf, hr⟩ |
      ⟨he1, t, t', a, a', ht, ht', ha, ha', heq, heq', hf, hr⟩
  · rw [he1, he2]
  · subst N₂'
    constructor
    · intro hy
      refine ⟨?_, hy.2⟩
      rw [heq]
      exact subsingleton_after_swap G hG N₁ N₂ t t' y h₁ h₂ ht a ha hf hy
    · intro hy
      refine ⟨?_, hy.2⟩
      rw [heq']
      exact subsingleton_after_swap G hG N₁' N₂ t' t y h₁' h₂ ht' a' ha' hr hy
  · subst N₁'
    constructor
    · intro hy
      refine ⟨hy.1, ?_⟩
      rw [heq]
      exact subsingleton_after_swap G hG N₂ N₁ t t' y h₂ h₁ ht a ha hf ⟨hy.2, hy.1⟩
    · intro hy
      refine ⟨hy.1, ?_⟩
      rw [heq']
      exact subsingleton_after_swap G hG N₂' N₁ t' t y h₂' h₁ ht' a' ha' hr ⟨hy.2, hy.1⟩

/-- All vertices of a clique except its named rung end are common neighbours of `Y`. -/
theorem dominant_of_complete_remainders {V : Type*} (G : SimpleGraph V)
    (N₁ N₂ Y : Set V) (r₁ r₂ : V)
    (h₁ : ∀ x ∈ N₁ \ {r₁}, VertexComplete G x Y)
    (h₂ : ∀ x ∈ N₂ \ {r₂}, VertexComplete G x Y) :
    ∀ y ∈ Y, IsDominantFor G N₁ N₂ y := by
  have side (N : Set V) (r : V) (h : ∀ x ∈ N \ {r}, VertexComplete G x Y)
      (y : V) (hy : y ∈ Y) : (N \ G.neighborSet y).Subsingleton := by
    have heq : ∀ x ∈ N \ G.neighborSet y, x = r := by
      rintro x ⟨hx, hnx⟩
      by_contra hxr
      exact hnx (h x ⟨hx, hxr⟩ y hy).symm
    intro x hx z hz
    exact (heq x hx).trans (heq z hz).symm
  exact fun y hy => ⟨side N₁ r₁ h₁ y hy, side N₂ r₂ h₂ y hy⟩

/-- If `r` is a vertex of `N` that is not `Y`-complete, and at most one vertex of `N` is not
`Y'`-complete for some `Y'` containing `Y`, then every vertex of `N` other than `r` is
`Y'`-complete. -/
theorem complete_remainder_of_missing_end {V : Type*} (G : SimpleGraph V)
    (N Y Y' : Set V) (r : V) (hYY' : Y ⊆ Y') (hrN : r ∈ N)
    (hr : ¬ VertexComplete G r Y)
    (hsmall : (N \ {x | VertexComplete G x Y'}).Subsingleton) :
    ∀ x ∈ N \ {r}, VertexComplete G x Y' := by
  intro x hx
  by_contra hxc
  have hrc : ¬ VertexComplete G r Y' := fun h => hr (fun y hy => h y (hYY' hy))
  exact hx.2 (hsmall ⟨hx.1, hxc⟩ ⟨hrN, hrc⟩)

end PaperLib.PerfectGraph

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
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.VertexConnectivity
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.StripSystem.Axioms
import Mathlib.Tactic.TypeStar

/-!
# Choosing an edge and end sets of a strip system

This file makes the choices used in the proof of the main theorem on strip systems. First, pick an
edge of `J` whose strip is not inside a set `X`, if one exists. Second, if `X` saturates the strip
system, then at every vertex `u` of `J` at most one set `N_{ue}` is not inside `X`. The vertices of
`N u` outside its strip form a nonempty subset of `X`. Third, for two vertices of `J` there is a
vertex of the strip system in neither of their sets `N`.

## Main results

* `exists_selected_edge`: the edge
* `IsJStripSystem.exists_exceptional_end`: the exceptional strip at a vertex of `J`
* `nonempty_N_diff_strip`: some vertex of `N u` is outside a given strip at `u`
* `exists_mem_strip_off_ends`: a vertex outside two of the sets `N`

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V U : Type*}
  {G : SimpleGraph V} {J : SimpleGraph U} {S : U → U → Set V} {N : U → Set V}

/-- If `J` is 3-connected, then some edge of `J` has a strip that is not inside `X`, unless `X`
contains all strips. -/
theorem exists_selected_edge [Finite U] (hJ : J.IsVertexConnected 3) (X : Set V) :
    ∃ b₁ b₂ : U, J.Adj b₁ b₂ ∧ (S b₁ b₂ ⊆ X → stripSystemVertices J S ⊆ X) := by
  by_cases h : ∃ a b, J.Adj a b ∧ ¬ S a b ⊆ X
  · obtain ⟨a, b, hab, h⟩ := h
    exact ⟨a, b, hab, fun h' => absurd h' h⟩
  · push Not at h
    obtain ⟨u⟩ := hJ.nonempty
    obtain ⟨v, huv⟩ := hJ.exists_adj u
    exact ⟨u, v, huv, fun _ => Set.iUnion_subset fun a => Set.iUnion₂_subset (h a)⟩

/-- Let `X` saturate the strip system, and let `uv` be an edge of `J`. Then `X` contains all
vertices of `N u` outside the strip of some edge `ue`. The vertex `e` can be chosen to be `v` if `X`
contains all sets `N_{uw}`. -/
theorem IsJStripSystem.exists_exceptional_end (hSN : IsJStripSystem G J S N) {X : Set V}
    (hsat : SaturatesStripSystem J S N X) {u v : U} (huv : J.Adj u v) :
    ∃ e, J.Adj u e ∧ N u \ S u e ⊆ X ∧
      ((∀ w, J.Adj u w → stripSystemNuv S N u w ⊆ X) → e = v) := by
  by_cases hbad : ∃ e, J.Adj u e ∧ ¬ stripSystemNuv S N u e ⊆ X
  · obtain ⟨e, hue, he⟩ := hbad
    refine ⟨e, hue, fun z ⟨hzN, hze⟩ => ?_, fun hall => absurd (hall e hue) he⟩
    obtain ⟨w, huw, hz⟩ := hSN.mem_Nuv_of_mem_N hzN
    by_contra hzX
    exact hze (hsat u ⟨huw, fun h => hzX (h hz)⟩ ⟨hue, he⟩ ▸ hz.2)
  · push Not at hbad
    refine ⟨v, huv, fun z hz => ?_, fun _ => rfl⟩
    obtain ⟨w, huw, hzw⟩ := hSN.mem_Nuv_of_mem_N hz.1
    exact hbad w huw hzw

/-- Some vertex of `N u` is not in the strip of the edge `ue`, since `u` has another neighbour. -/
theorem nonempty_N_diff_strip [Finite U] (hJ : J.IsVertexConnected 3) (hSN : IsJStripSystem G J S N)
    {u e : U} (hue : J.Adj u e) : (N u \ S u e).Nonempty := by
  obtain ⟨w, huw, hwe, -⟩ := hJ.exists_adj_ne_ne u e e
  obtain ⟨z, hz⟩ := hSN.stripSystemNuv_nonempty huw
  exact ⟨z, hz.1, fun hze => hwe (hSN.eq_of_mem_stripSystemNuv huw hue hz ⟨hz.1, hze⟩)⟩

/-- For any two vertices `b₁` and `b₂` of `J`, some strip of an edge that avoids both has a vertex.
This vertex lies neither in `N b₁` nor in `N b₂`. -/
theorem exists_mem_strip_off_ends [Finite U] (hJ : J.IsVertexConnected 3)
    (hSN : IsJStripSystem G J S N) (b₁ b₂ : U) :
    ∃ (c d : U) (x : V), J.Adj c d ∧ s(c, d) ≠ s(b₁, b₂) ∧ x ∈ S c d ∧ x ∉ N b₁ ∧ x ∉ N b₂ := by
  obtain ⟨c, hbc, hc, -⟩ := hJ.exists_adj_ne_ne b₁ b₂ b₂
  obtain ⟨d, hcd, hd₁, hd₂⟩ := hJ.exists_adj_ne_ne c b₁ b₂
  obtain ⟨x, hx⟩ := hSN.strip_nonempty hcd
  exact ⟨c, d, x, hcd,
    fun h => (Sym2.mem_iff.mp (h ▸ Sym2.mem_mk_left c d)).elim hbc.ne' hc, hx,
    hSN.notMem_N_of_mem_strip hcd hbc.ne hd₁.symm hx,
    hSN.notMem_N_of_mem_strip hcd hc.symm hd₂.symm hx⟩

end PaperLib.PerfectGraph

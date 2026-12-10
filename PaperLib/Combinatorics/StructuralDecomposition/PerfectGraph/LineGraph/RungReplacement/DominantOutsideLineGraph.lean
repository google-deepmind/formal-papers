/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.RungReplacement.DominantVertices
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Subdivision.BranchEnds
import Mathlib.Tactic.TypeStar

/-!
# Dominant vertices lie outside the line graph

This file shows that no vertex of `L(H)` is dominant for the end cliques of a branch of length at
least three. Such a vertex would be an edge of `H` meeting almost all edges at both ends.

## Main results

* `dominant_not_mem_appearance`: no vertex of the appearance is dominant

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

/-- If `J` is 3-connected and `B` is a branch of length at least three with ends `c₁, c₂`, then no
vertex of `K` is dominant for the two end cliques. -/
theorem dominant_not_mem_appearance {V U W : Type*} [Finite V] [Finite U]
    [Finite W]
    (G : SimpleGraph V) (J : SimpleGraph U) (hJ : IsKConnected J 3)
    (H : SimpleGraph W) (K : Set V) (φ : H.lineGraph ≃g G.induce K)
    (happ : IsAppearance G J H K)
    (B : List W) (c₁ c₂ : W)
    (hbranch : IsBranch H B) (hfrom : IsTrackFrom H B c₁ c₂)
    (hlen : 3 ≤ trackLength B)
    (y : V) (hy : IsDominantFor G (NSet G H K φ c₁) (NSet G H K φ c₂) y) :
    y ∉ K := by
  have := Fintype.ofFinite U
  have := Fintype.ofFinite V
  have := Fintype.ofFinite W
  classical
  intro hyK
  obtain ⟨hne, hc₁b, hc₂b, hnadj⟩ :=
    branchEnds_ne_and_not_adj J hJ H happ.isBipartiteSubdivision.1 B c₁ c₂
        hbranch hfrom
      (by omega)
  obtain ⟨col⟩ := happ.isBipartiteSubdivision.2
  -- the edge of `H` that the vertex `y` of `L(H)` is
  set e₀ : H.edgeSet := φ.symm ⟨y, hyK⟩ with he₀
  have hy₀ : (↑(φ e₀) : V) = y := by rw [he₀, RelIso.apply_symm_apply]
  -- adjacency across the appearance
  have hdict : ∀ f : H.edgeSet, G.Adj y (↑(φ f) : V) ↔ H.lineGraph.Adj e₀ f := by
    intro f
    rw [← hy₀]
    exact φ.map_adj_iff
  -- the counting step, applied to whichever of `c₁, c₂` is not an end of `e₀`
  have key : ∀ c : W, c ∈ branchVertices H → c ∉ (↑e₀ : Sym2 W) →
      ¬ (NSet G H K φ c \ G.neighborSet y).Subsingleton := by
    intro c hcb hce hsubs
    -- at most one neighbour of `c` lies on `e₀`, else `H` has a triangle
    have hbad : {w : W | w ∈ H.neighborSet c ∧ w ∈ (↑e₀ : Sym2 W)}.Subsingleton := by
      rintro w₁ ⟨hw₁n, hw₁e⟩ w₂ ⟨hw₂n, hw₂e⟩
      by_contra hw
      have hedge : (↑e₀ : Sym2 W) = s(w₁, w₂) := (Sym2.mem_and_mem_iff hw).mp ⟨hw₁e, hw₂e⟩
      have hw₁w₂ : H.Adj w₁ w₂ := by
        have : (↑e₀ : Sym2 W) ∈ H.edgeSet := e₀.2
        rw [hedge] at this
        exact this
      have h1 : col c ≠ col w₁ := col.valid hw₁n
      have h2 : col c ≠ col w₂ := col.valid hw₂n
      have h3 : col w₁ ≠ col w₂ := col.valid hw₁w₂
      have b1 : ((col c : Fin 2) : ℕ) < 2 := (col c).isLt
      have b2 : ((col w₁ : Fin 2) : ℕ) < 2 := (col w₁).isLt
      have b3 : ((col w₂ : Fin 2) : ℕ) < 2 := (col w₂).isLt
      have n1 : ((col c : Fin 2) : ℕ) ≠ ((col w₁ : Fin 2) : ℕ) := fun h => h1 (Fin.ext h)
      have n2 : ((col c : Fin 2) : ℕ) ≠ ((col w₂ : Fin 2) : ℕ) := fun h => h2 (Fin.ext h)
      have n3 : ((col w₁ : Fin 2) : ℕ) ≠ ((col w₂ : Fin 2) : ℕ) := fun h => h3 (Fin.ext h)
      omega
    -- hence `c` has two neighbours off `e₀`
    have hnontriv : (H.neighborSet c \ {w : W | w ∈ (↑e₀ : Sym2 W)}).Nontrivial := by
      by_contra hcon
      rw [Set.not_nontrivial_iff] at hcon
      have hcover : H.neighborSet c ⊆
          {w : W | w ∈ H.neighborSet c ∧ w ∈ (↑e₀ : Sym2 W)} ∪
            (H.neighborSet c \ {w : W | w ∈ (↑e₀ : Sym2 W)}) := by
        intro w hw
        by_cases hwe : w ∈ (↑e₀ : Sym2 W)
        · exact Or.inl ⟨hw, hwe⟩
        · exact Or.inr ⟨hw, hwe⟩
      have hle1 : {w : W | w ∈ H.neighborSet c ∧ w ∈ (↑e₀ : Sym2 W)}.ncard ≤ 1 := by
        rcases hbad.eq_empty_or_singleton with h | ⟨a, h⟩ <;> rw [h] <;> simp
      have hle2 : (H.neighborSet c \ {w : W | w ∈ (↑e₀ : Sym2 W)}).ncard ≤ 1 := by
        rcases hcon.eq_empty_or_singleton with h | ⟨a, h⟩ <;> rw [h] <;> simp
      have := Set.ncard_le_ncard hcover (Set.toFinite _)
      have hun := Set.ncard_union_le
        {w : W | w ∈ H.neighborSet c ∧ w ∈ (↑e₀ : Sym2 W)}
        (H.neighborSet c \ {w : W | w ∈ (↑e₀ : Sym2 W)})
      have hcb' : 3 ≤ (H.neighborSet c).ncard := mem_branchVertices_iff.mp hcb
      omega
    obtain ⟨w₁, ⟨hw₁n, hw₁e⟩, w₂, ⟨hw₂n, hw₂e⟩, hw₁₂⟩ := hnontriv
    -- the two corresponding edges of `δ_H(c)`
    have hf₁ : s(c, w₁) ∈ H.edgeSet := hw₁n
    have hf₂ : s(c, w₂) ∈ H.edgeSet := hw₂n
    have hmemN : ∀ (w : W) (hw : s(c, w) ∈ H.edgeSet),
        (↑(φ ⟨s(c, w), hw⟩) : V) ∈ NSet G H K φ c :=
      fun w hw => ⟨s(c, w), hw, ⟨hw, by simp⟩, rfl⟩
    have hnotadj : ∀ (w : W) (hw : s(c, w) ∈ H.edgeSet), w ∉ (↑e₀ : Sym2 W) →
        (↑(φ ⟨s(c, w), hw⟩) : V) ∉ G.neighborSet y := by
      intro w hw hwe hcon
      have := (hdict ⟨s(c, w), hw⟩).mp hcon
      rw [SimpleGraph.lineGraph_adj_iff_exists] at this
      obtain ⟨-, z, hz₁, hz₂⟩ := this
      rcases Sym2.mem_iff.mp hz₂ with rfl | rfl
      · exact hce hz₁
      · exact hwe hz₁
    have heq := hsubs ⟨hmemN w₁ hf₁, hnotadj w₁ hf₁ hw₁e⟩
      ⟨hmemN w₂ hf₂, hnotadj w₂ hf₂ hw₂e⟩
    -- `φ` is injective, so the two vertices are distinct
    apply hw₁₂
    have : (⟨s(c, w₁), hf₁⟩ : H.edgeSet) = ⟨s(c, w₂), hf₂⟩ := by
      apply φ.injective
      exact Subtype.ext heq
    have h' : s(c, w₁) = s(c, w₂) := congrArg Subtype.val this
    exact (Sym2.congr_right).mp h'
  -- at least one of `c₁, c₂` is not an end of `e₀`
  by_cases h₁ : c₁ ∈ (↑e₀ : Sym2 W)
  · have h₂ : c₂ ∉ (↑e₀ : Sym2 W) := by
      intro h₂
      have hedge : (↑e₀ : Sym2 W) = s(c₁, c₂) := (Sym2.mem_and_mem_iff hne).mp ⟨h₁, h₂⟩
      have : (↑e₀ : Sym2 W) ∈ H.edgeSet := e₀.2
      rw [hedge] at this
      exact hnadj this
    exact key c₂ hc₂b h₂ hy.2
  · exact key c₁ hc₁b h₁ hy.1

end PaperLib.PerfectGraph

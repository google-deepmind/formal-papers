/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.MajorAttachment.CompleteExtraEdges
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.MajorAttachment.K33EnlargementModel
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.MajorAttachment.BranchExtensionSubdivision
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.MajorAttachment.ComplementK4Appearance
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.MajorAttachment.EvenBranchBipartite
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.MajorAttachment.PathAsNewBranch
import Mathlib.Logic.Equiv.PartialEquiv
import Mathlib.Tactic.TypeStar

/-!
# A `K₃,₃` enlargement in the complement

This file builds the appearance of a `K₃,₃` enlargement in `Gᶜ` that finishes the odd antipath case
of the major attachment theorem. In the complement the nine edges again form `L(K₃,₃)`, and the
antipath adds one new branch.

## Main results

* `k33_enlargement_appears_compl`: a `K₃,₃`-enlargement appears in the complement

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

/-- In the final odd configuration, some enlargement of `K₃,₃` has an appearance in `Gᶜ`. The nine
edges are relabelled by a shear, and the odd antipath becomes a new even branch. -/
theorem k33_enlargement_appears_compl
    {V : Type*} (G : SimpleGraph V)
    {n : ℕ} (H : SimpleGraph (Fin n)) (K : Set V) (φ : H.lineGraph ≃g G.induce K)
    (Y : Set V) (hYout : ∀ y ∈ Y, y ∉ K)
    (Q : List V) (y₁ y₂ : V) (hQ : IsAntipathFrom G Q y₁ y₂)
    (hQY : ∀ x : V, x ∈ Q ↔ x ∈ Y) (hodd : Odd (pathLength Q))
    (a c : Fin 3 → Fin n) (ha : Function.Injective a) (hc : Function.Injective c)
    (hcross : ∀ i j, H.Adj (a i) (c j))
    (hclasses : ∀ i j : Fin 3, s(a i, c j) ∈
      if j = i then extraEdges G H K φ Y y₁
      else if j = i + 1 then extraEdges G H K φ Y y₂
      else completeEdges G H K φ Y) : Appears Gᶜ k33ModelEnlarged := by
  classical
  let oldEdge : (Fin 3 × Fin 3) → H.edgeSet := fun ij =>
    ⟨s(a (k33ModelShear ij).1, c (k33ModelShear ij).2), hcross _ _⟩
  let w : (Fin 3 × Fin 3) → V := fun ij => (φ (oldEdge ij) : V)
  have hwinj : Function.Injective w := by
    intro i j hij
    have heq : oldEdge i = oldEdge j := φ.injective (Subtype.ext hij)
    have hval : s(a (k33ModelShear i).1, c (k33ModelShear i).2) =
        s(a (k33ModelShear j).1, c (k33ModelShear j).2) := congrArg Subtype.val heq
    apply k33ModelShear_injective
    rcases Sym2.eq_iff.mp hval with ⟨hA, hC⟩ | ⟨hAC, _⟩
    · exact Prod.ext (ha hA) (hc hC)
    · exact False.elim ((hcross _ _).ne hAC)
  have hdisj : ∀ i j : Fin 3 × Fin 3,
      DisjointEdges s(a i.1, c i.2) s(a j.1, c j.2) ↔ i.1 ≠ j.1 ∧ i.2 ≠ j.2 := by
    intro i j
    constructor
    · intro hd
      constructor
      · intro h; exact hd (a i.1) ⟨by simp, by simp [h]⟩
      · intro h; exact hd (c i.2) ⟨by simp, by simp [h]⟩
    · rintro ⟨hA, hC⟩ v ⟨hv, hv'⟩
      rcases Sym2.mem_iff.mp hv with hv | hv <;> rcases Sym2.mem_iff.mp hv' with hv' | hv'
      · exact hA (ha (hv.symm.trans hv'))
      · exact (hcross _ _).ne (hv.symm.trans hv')
      · exact (hcross _ _).ne (hv'.symm.trans hv)
      · exact hC (hc (hv.symm.trans hv'))
  have hrel : ∀ i j : Fin 3 × Fin 3,
      k33Model.lineGraph.Adj (k33ModelEdgeEquiv i) (k33ModelEdgeEquiv j) ↔ Gᶜ.Adj (w i) (w j) := by
    intro i j
    -- unfold the goal: the steps below need this form
    change k33Model.lineGraph.Adj (k33ModelEdge i) (k33ModelEdge j) ↔ _
    rw [k33Model_lineGraph_adj, compl_adj_image_iff_disjoint G H K φ (oldEdge i) (oldEdge j)]
    exact (hdisj (k33ModelShear i) (k33ModelShear j)).trans (k33ModelShear_disjoint i j) |>.symm
  let φ₀ := lineGraphIsoInduceOfEdgeIndex Gᶜ k33Model k33ModelEdgeEquiv w hwinj hrel
  have hlabel : ∀ ij, (φ₀ (k33ModelEdge ij) : V) = w ij := by
    intro ij
    -- unfold the goal: the steps below need this form
    change w (k33ModelEdgeEquiv.symm (k33ModelEdgeEquiv ij)) = w ij
    rw [Equiv.symm_apply_apply]
  have hQout : ∀ x ∈ Q, x ∈ (Set.range w)ᶜ := by
    intro x hx ⟨ij, heq⟩
    have hxK : x ∈ K := by rw [← heq]; exact (φ (oldEdge ij)).property
    exact hYout x ((hQY x).mp hx) hxK
  have hYrel : ∀ x ∈ Y, ∀ ij : Fin 3 × Fin 3,
      Gᶜ.Adj x (w ij) ↔ (x = y₁ ∧ ij.1 = 0) ∨ (x = y₂ ∧ ij.1 = 1) := by
    intro x hx ij
    have hclass := hclasses (k33ModelShear ij).1 (k33ModelShear ij).2
    have hi0 := (k33ModelShear_class ij).1
    have hi1 := (k33ModelShear_class ij).2
    by_cases h0 : ij.1 = 0
    · rw [ite_eq_left (hi0.mpr h0)] at hclass
      have h := compl_adj_image_of_extraEdges_iff G H K Y φ (hcross _ _) hclass hx (hYout x hx)
      rw [h]
      simp [h0]
    · rw [ite_eq_right (fun h => h0 (hi0.mp h))] at hclass
      by_cases h1 : ij.1 = 1
      · rw [ite_eq_left (hi1.mpr h1)] at hclass
        have h := compl_adj_image_of_extraEdges_iff G H K Y φ (hcross _ _) hclass hx (hYout x hx)
        rw [h]
        simp [h1]
      · rw [ite_eq_right (fun h => h1 (hi1.mp h))] at hclass
        have h := not_compl_adj_image_of_completeEdges G H K Y φ (hcross _ _) hclass hx
        exact iff_of_false h (by simp [h0, h1])
  have hlen : 0 < Q.length := List.length_pos_of_ne_nil hQ.ne_nil
  have hhead : Q[0]'hlen = y₁ := getElem_zero_of_head? hQ.head?_eq hlen
  have hlast : Q[Q.length - 1]'(by omega) = y₂ := getElem_last_of_getLast? hQ.getLast?_eq hlen
  have hattach : ∀ (i : Fin Q.length) (e : k33Model.edgeSet),
      Gᶜ.Adj Q[i.val] (φ₀ e : V) ↔
        (i.val = 0 ∧ (0 : Fin 6) ∈ (e : Sym2 (Fin 6))) ∨
        (i.val + 1 = Q.length ∧ (1 : Fin 6) ∈ (e : Sym2 (Fin 6))) := by
    intro i e
    obtain ⟨ij, rfl⟩ := k33ModelEdge_bijective.2 e
    rw [hlabel, hYrel _ ((hQY _).mp (List.getElem_mem i.isLt))]
    have h0 : Q[i.val] = y₁ ↔ i.val = 0 := by
      rw [← hhead]; exact hQ.nodup.getElem_inj_iff
    have h1 : Q[i.val] = y₂ ↔ i.val + 1 = Q.length := by
      rw [← hlast, hQ.nodup.getElem_inj_iff]
      omega
    -- unfold the goal: the steps below need this form
    change _ ↔ (i.val = 0 ∧ (0 : Fin 6) ∈ k33ModelEdgeVal ij) ∨
      (i.val + 1 = Q.length ∧ (1 : Fin 6) ∈ k33ModelEdgeVal ij)
    rw [zero_mem_k33ModelEdgeVal, one_mem_k33ModelEdgeVal, h0, h1]
  obtain ⟨H', ρ, p, ψ, hext, hplen⟩ := exists_appearance_add_path_branch
    Gᶜ (Set.range w) 6 k33Model φ₀ 0 1 (by decide) (by decide) Q y₁ y₂ hQ hQout hattach
  have hsub := subdivision_of_extension k33Model 0 1
    (by decide) (by decide) H' ρ p hext
  have heven : Even (trackLength p) := by
    rw [Nat.even_iff]
    rw [Nat.odd_iff] at hodd
    simp only [pathLength] at hodd
    simp only [trackLength, hplen]
    omega
  have hbip := bipartite_of_even_extension k33Model 0 1 k33ModelColoring
    (by rfl) (by rfl) H' ρ p hext heven
  exact ⟨_, H', Set.range w ∪ {x | x ∈ Q}, ⟨hsub, hbip⟩, ⟨ψ⟩⟩

end PaperLib.PerfectGraph

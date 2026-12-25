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
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.VertexConnectivity
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.StripSystem.Axioms
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.StripSystem.RungSymmetry
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.StripSystem.ZeroRungOfDegenerate
import Mathlib.Tactic.TypeStar

/-!
# Saturation inside two end sets forces a degenerate appearance

Let `(S, N)` be a `J`-strip system whose rungs form `L(H₀)`, and let `X` saturate it. Suppose every
vertex of `X` on the rungs lies in `N b₁ ∪ N b₂` for two vertices `b₁` and `b₂` of `J`. Then every
other vertex of `J` has at most one neighbour other than `b₁` and `b₂`. This file shows that `J` is
then `K₄` and the appearance is degenerate. The rungs around a cycle of length four through `b₁` and
`b₂` have length zero.

## Main results

* `degenerateAppearance_of_saturation_in_two_ends`: the degenerate case

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51 (statement 8.6)
-/

public section

namespace PaperLib.PerfectGraph

/-- Let `J` be 3-connected, let the rungs `R` of a `J`-strip system form `L(H₀)`, and let `X`
saturate the strip system. If every vertex of `X` on the rungs lies in `N b₁ ∪ N b₂` for two
vertices `b₁` and `b₂` of `J`, then `J` is isomorphic to `K₄` and the appearance `L(H₀)` of `J` is
degenerate. -/
theorem degenerateAppearance_of_saturation_in_two_ends {V U W : Type*} [Finite U] [Finite W]
    {G : SimpleGraph V} {J : SimpleGraph U} (hJ : J.IsVertexConnected 3) {S : U → U → Set V}
    {N : U → Set V} (hSN : IsJStripSystem G J S N) {X : Set V} (hsat : SaturatesStripSystem J S N X)
    {b₁ b₂ : U} (hb : b₁ ≠ b₂) {H₀ : SimpleGraph W} {R : U → U → List V}
    (hForms : FormsLineGraph G J S N R H₀) (hX : X ∩ rungUnion J R ⊆ N b₁ ∪ N b₂) :
    Nonempty (J ≃g (⊤ : SimpleGraph (Fin 4))) ∧ DegenerateAppearance J H₀ := by
  have hrung := hForms.isUVRung
  -- if `X` contains the end of the strip of `wp` at `w`, then `p` or `w` is one of `b₁` and `b₂`
  have hend : ∀ {w p}, J.Adj w p → w ≠ b₁ → w ≠ b₂ → stripSystemNuv S N w p ⊆ X →
      ∃ s ∈ R w p, s ∈ N w ∧ s ∈ N p ∧ (p = b₁ ∨ p = b₂) := by
    intro w p hwp hw₁ hw₂ hsub
    obtain ⟨s, hsR, hsS, hsN, -⟩ := (hrung w p hwp).exists_head
    have key : ∀ {b}, w ≠ b → s ∈ N b → p = b := fun hwb hsb =>
      ((hSN.eq_or_eq_of_mem_strip_of_mem_N hwp hsS hsb).resolve_left hwb.symm).symm
    refine ⟨s, hsR, hsN, ?_⟩
    rcases hX ⟨hsub ⟨hsN, hsS⟩, mem_rungUnion.mpr ⟨w, p, hwp, hsR⟩⟩ with h | h
    exacts [⟨key hw₁ h ▸ h, Or.inl (key hw₁ h)⟩, ⟨key hw₂ h ▸ h, Or.inr (key hw₂ h)⟩]
  have hbad : ∀ {w p}, J.Adj w p → w ≠ b₁ → w ≠ b₂ → p ≠ b₁ → p ≠ b₂ →
      ¬ stripSystemNuv S N w p ⊆ X := fun hwp hw₁ hw₂ hp₁ hp₂ hsub =>
    have ⟨_, _, _, _, h⟩ := hend hwp hw₁ hw₂ hsub
    h.elim hp₁ hp₂
  -- so `J` has only two other vertices `c` and `d`
  obtain ⟨c, -, hc₁, hc₂⟩ := hJ.exists_adj_ne_ne b₁ b₁ b₂
  obtain ⟨d, hcd, hd₁, hd₂⟩ := hJ.exists_adj_ne_ne c b₁ b₂
  have hnbr : ∀ {w p}, J.Adj w p → w ≠ b₁ → w ≠ b₂ → p ≠ b₁ → p ≠ b₂ →
      ∀ q, J.Adj w q → q = p ∨ q = b₁ ∨ q = b₂ := by
    intro w p hwp hw₁ hw₂ hp₁ hp₂ q hwq
    by_contra! h
    exact h.1 (hsat w ⟨hwq, hbad hwq hw₁ hw₂ h.2.1 h.2.2⟩ ⟨hwp, hbad hwp hw₁ hw₂ hp₁ hp₂⟩)
  have hcover := hJ.cover_of_adj hc₁ hc₂ (hnbr hcd hc₁ hc₂ hd₁ hd₂) (hnbr hcd.symm hd₁ hd₂ hc₁ hc₂)
  have hK₄ := hJ.nonempty_iso_top_of_injective Function.injective_id hcover
  obtain ⟨e⟩ := id hK₄
  have hadj : ∀ {x y}, x ≠ y → J.Adj x y := fun hxy => e.map_adj_iff.mp (e.injective.ne hxy)
  -- the rungs from `c` and `d` to `b₁` and `b₂` have length zero
  have hzero : ∀ {w p b}, J.Adj w p → w ≠ b₁ → w ≠ b₂ → p ≠ b₁ → p ≠ b₂ → b = b₁ ∨ b = b₂ →
      pathLength (R w b) = 0 ∧ pathLength (R b w) = 0 := by
    intro w p b hwp hw₁ hw₂ hp₁ hp₂ hb'
    have hwb : J.Adj w b := hadj (hb'.elim (fun h => h ▸ hw₁) fun h => h ▸ hw₂)
    have hsub : stripSystemNuv S N w b ⊆ X := by_contra fun h => by
      obtain rfl := hsat w ⟨hwb, h⟩ ⟨hwp, hbad hwp hw₁ hw₂ hp₁ hp₂⟩
      exact hb'.elim hp₁ hp₂
    obtain ⟨s, hsR, hsw, hsb, -⟩ := hend hwb hw₁ hw₂ hsub
    have h := (hrung w b hwb).pathLength_eq_zero_of_common_end hsR hsw hsb
    exact ⟨h, by
      rwa [(rungChoice_of_formsLineGraph hJ hSN hForms).reverse w b hwb, pathLength_reverse]⟩
  have hc := fun {b} => hzero (b := b) hcd hc₁ hc₂ hd₁ hd₂
  have hd := fun {b} => hzero (b := b) hcd.symm hd₁ hd₂ hc₁ hc₂
  exact ⟨hK₄, degenerate_of_zero_four_cycle hJ hSN hForms hK₄
    (by simp [hc₁.symm, hb, hd₁.symm, hc₂, hcd.ne, hd₂.symm])
    (fun u => by rcases hcover u with h | h | h | h <;> simp [h])
    (hc (Or.inl rfl)).2 (hc (Or.inr rfl)).1 (hd (Or.inr rfl)).2 (hd (Or.inl rfl)).1⟩

end PaperLib.PerfectGraph

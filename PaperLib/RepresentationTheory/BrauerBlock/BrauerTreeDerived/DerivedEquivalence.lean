/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RepresentationTheory.BrauerBlock.BrauerTreeDerived.SlideEnd

/-!
# Induction on Tree Distance and Proof of Rickard's Brauer Tree Theorem

This module completes the proof of Rickard's derived Morita classification of Brauer tree algebras
over an arbitrary field `K` by combining the star-or-slide dichotomy (`LeafSlide`), the Kauer
leaf-slide derived Morita equivalence (`SlideEnd`), and the star Brauer tree normal form
(`StarTree`):

1. `isDerivedMoritaEquivalent_starBrauerTree_of_totalDist`: strong induction on
   `brauerTreeTotalDist Γ w₀` proving that any finite Brauer tree `Γ` with a vertex `w₀` outside
   which all vertices have multiplicity `1` has unpruned full Brauer algebra `K`-linearly derived
   Morita equivalent to the star algebra
   `(starBrauerTree (Nat.card Γ.Polygon) Γ.exceptionalMult).FullBrauerAlgebra K`.
2. `isDerivedMoritaEquivalent_starBrauerTree`: unconditional star reduction for any finite Brauer
   tree `Γ`.
3. `rickard_brauerTree_isDerivedMoritaEquivalent`: any two finite Brauer trees with the same
   polygon count and exceptional multiplicity have `K`-linearly derived Morita equivalent full
   Brauer algebras.

## References

* Yanbo Li, Zeren Zheng, *Derivations and Hochschild cohomology of zigzag algebras*,
  arXiv:2303.00349 (2023) (source licensed under CC BY 4.0).
-/

public section

universe w u u₁ u₂

namespace PaperLib.BrauerTreeDerived

open BrauerConfiguration

/-- Strong induction on `brauerTreeTotalDist Γ w₀` reducing any finite Brauer tree `Γ` around a
multiplicity-concentrating vertex `w₀` to `starBrauerTree (Nat.card Γ.Polygon) Γ.exceptionalMult`
up to `K`-linear derived Morita equivalence. -/
theorem isDerivedMoritaEquivalent_starBrauerTree_of_totalDist (K : Type w) [Field K] :
    ∀ (D : ℕ) {H : Type u} [Fintype H]
      (Γ : BrauerConfiguration H) [Γ.IsBrauerTree]
      (w₀ : Γ.Vertex), (∀ w : Γ.Vertex, w ≠ w₀ → Γ.m w = 1) →
      brauerTreeTotalDist Γ w₀ = D →
      have : NeZero (Nat.card Γ.Polygon) :=
        ⟨Nat.ne_of_gt (@Nat.card_pos _ Γ.polygon_nonempty _)⟩
      have : NeZero Γ.exceptionalMult := ⟨Nat.ne_of_gt Γ.exceptionalMult_pos⟩
      PaperLib.RingTheory.Morita.IsDerivedMoritaEquivalent K (Γ.FullBrauerAlgebra K)
        ((starBrauerTree (Nat.card Γ.Polygon) Γ.exceptionalMult).FullBrauerAlgebra K) := by
  classical
  intro D
  induction D using Nat.strongRecOn with
  | ind D ih =>
    intro H _ Γ _ w₀ hm_other hD
    have : NeZero (Nat.card Γ.Polygon) :=
      ⟨Nat.ne_of_gt (@Nat.card_pos _ Γ.polygon_nonempty _)⟩
    have : NeZero Γ.exceptionalMult := ⟨Nat.ne_of_gt Γ.exceptionalMult_pos⟩
    rcases star_or_exists_leafSlideDatum_lt Γ w₀ hm_other with hstar | ⟨h₀, hd, w₀', hslide⟩
    · obtain ⟨eqv⟩ := nonempty_configEquiv_starBrauerTree Γ w₀ hm_other hstar
      exact PaperLib.RingTheory.Morita.IsDerivedMoritaEquivalent.of_algEquiv
        (eqv.fullBrauerAlgEquiv K)
    · let Γ' := leafSlideConfig Γ h₀ hd
      let _ : Γ'.IsBrauerTree := hd.isBrauerTree_leafSlideConfig
      obtain ⟨hm_other', hlt⟩ := hslide
      rw [hD] at hlt
      have hstep : PaperLib.RingTheory.Morita.IsDerivedMoritaEquivalent K
          (Γ.FullBrauerAlgebra K) (Γ'.FullBrauerAlgebra K) :=
        isDerivedMoritaEquivalent_leafSlideConfig K Γ h₀ hd
      have hEdges' : Nat.card Γ'.Polygon = Nat.card Γ.Polygon :=
        Nat.card_congr (leafSlidePolygonEquiv hd)
      have hMult' : Γ'.exceptionalMult = Γ.exceptionalMult :=
        exceptionalMult_leafSlideConfig hd
      have : NeZero (Nat.card Γ'.Polygon) :=
        ⟨Nat.ne_of_gt (@Nat.card_pos _ Γ'.polygon_nonempty _)⟩
      have : NeZero Γ'.exceptionalMult := ⟨Nat.ne_of_gt Γ'.exceptionalMult_pos⟩
      have hrec : PaperLib.RingTheory.Morita.IsDerivedMoritaEquivalent K
          (Γ'.FullBrauerAlgebra K)
          ((starBrauerTree (Nat.card Γ'.Polygon) Γ'.exceptionalMult).FullBrauerAlgebra K) :=
        ih (brauerTreeTotalDist Γ' w₀') hlt Γ' w₀' hm_other' rfl
      have hcongr : PaperLib.RingTheory.Morita.IsDerivedMoritaEquivalent K
          ((starBrauerTree (Nat.card Γ'.Polygon) Γ'.exceptionalMult).FullBrauerAlgebra K)
          ((starBrauerTree (Nat.card Γ.Polygon) Γ.exceptionalMult).FullBrauerAlgebra K) :=
        PaperLib.RingTheory.Morita.IsDerivedMoritaEquivalent.of_algEquiv
          ((configEquivStarCongr hEdges' hMult').fullBrauerAlgEquiv K)
      exact hstep.trans (hrec.trans hcongr)

/-- Every finite Brauer tree `Γ` has unpruned full Brauer algebra `K`-linearly derived Morita
equivalent to `(starBrauerTree (Nat.card Γ.Polygon) Γ.exceptionalMult).FullBrauerAlgebra K`. -/
theorem isDerivedMoritaEquivalent_starBrauerTree (K : Type w) [Field K]
    {H : Type u} [Finite H] (Γ : BrauerConfiguration H) [Γ.IsBrauerTree] :
    have : NeZero (Nat.card Γ.Polygon) :=
      ⟨Nat.ne_of_gt (@Nat.card_pos _ Γ.polygon_nonempty _)⟩
    have : NeZero Γ.exceptionalMult := ⟨Nat.ne_of_gt Γ.exceptionalMult_pos⟩
    PaperLib.RingTheory.Morita.IsDerivedMoritaEquivalent K (Γ.FullBrauerAlgebra K)
      ((starBrauerTree (Nat.card Γ.Polygon) Γ.exceptionalMult).FullBrauerAlgebra K) := by
  classical
  cases nonempty_fintype H
  obtain ⟨w₀, hm_other⟩ := exists_root_forall_ne_m_eq_one Γ
  exact isDerivedMoritaEquivalent_starBrauerTree_of_totalDist K
    (brauerTreeTotalDist Γ w₀) Γ w₀ hm_other rfl

/-- Complete proof of Rickard's derived Morita classification of Brauer tree algebras over any
field `K`. -/
theorem rickard_brauerTree_isDerivedMoritaEquivalent
    (K : Type w) [Field K]
    {H₁ : Type u₁} [Finite H₁] (Γ₁ : BrauerConfiguration H₁) [Γ₁.IsBrauerTree]
    {H₂ : Type u₂} [Finite H₂] (Γ₂ : BrauerConfiguration H₂) [Γ₂.IsBrauerTree]
    (hEdges : Nat.card Γ₁.Polygon = Nat.card Γ₂.Polygon)
    (hMult : Γ₁.exceptionalMult = Γ₂.exceptionalMult) :
    PaperLib.RingTheory.Morita.IsDerivedMoritaEquivalent K
      (Γ₁.FullBrauerAlgebra K) (Γ₂.FullBrauerAlgebra K) := by
  have : NeZero (Nat.card Γ₁.Polygon) :=
    ⟨Nat.ne_of_gt (@Nat.card_pos _ Γ₁.polygon_nonempty _)⟩
  have : NeZero Γ₁.exceptionalMult := ⟨Nat.ne_of_gt Γ₁.exceptionalMult_pos⟩
  have : NeZero (Nat.card Γ₂.Polygon) :=
    ⟨Nat.ne_of_gt (@Nat.card_pos _ Γ₂.polygon_nonempty _)⟩
  have : NeZero Γ₂.exceptionalMult := ⟨Nat.ne_of_gt Γ₂.exceptionalMult_pos⟩
  have h₁ := isDerivedMoritaEquivalent_starBrauerTree K Γ₁
  have h₂ := isDerivedMoritaEquivalent_starBrauerTree K Γ₂
  have hstar : PaperLib.RingTheory.Morita.IsDerivedMoritaEquivalent K
      ((starBrauerTree (Nat.card Γ₁.Polygon) Γ₁.exceptionalMult).FullBrauerAlgebra K)
      ((starBrauerTree (Nat.card Γ₂.Polygon) Γ₂.exceptionalMult).FullBrauerAlgebra K) :=
    PaperLib.RingTheory.Morita.IsDerivedMoritaEquivalent.of_algEquiv
      ((configEquivStarCongr hEdges hMult).fullBrauerAlgEquiv K)
  exact h₁.trans (hstar.trans h₂.symm)

end PaperLib.BrauerTreeDerived

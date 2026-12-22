/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.OddWheel.Attachment.PathConfiguration
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.CompleteEdgeParity
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.OddWheel.Attachment.CompleteEdgeCount
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.OddWheel.Attachment.NotBothMixed
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.ParityFunction
import Mathlib.Tactic.TypeStar

/-!
# When the first attachment set is mixed

Let `(C, Y)` be a wheel in a graph in `F₆`, and let `F` be a connected set off `C` and `Y` with no
`Y`-complete vertex, whose attachments on `C` include two vertices of opposite wheel parity and two
nonadjacent vertices. The attachment theorem for odd wheels says that then some vertex of `F`
enlarges the hub, or some vertex of `F` has a special set of rim neighbours, or a path through `F`
joins the ends of three consecutive `Y`-complete rim vertices. In the main case `F` is the interior
of a path `x₁-f₁-⋯-f_k-x₂` with `k ≥ 2`, where `x₁, x₂` are nonadjacent rim vertices of opposite
wheel parity. Let `X₁` be the set of rim attachments of `F \ {f_k}` and `X₂` that of `F \ {f₁}`.
This file starts the proof that `X₁` has no two vertices of opposite wheel parity. If it has, then
`X₁` is a single rim edge `p₁p₂` of `Y`-complete vertices of opposite parity, and every vertex of
`X₂` has the same parity as `p₂`. In particular `f₁` is the only neighbour of `p₁` in `F`.

## Main definitions

* `MixedFirstAttachments`: the configuration when `X₁` is mixed

## Main results

* `exists_mixedFirstAttachments`: the configuration

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

attribute [local instance] Classical.propDecidable

variable {V : Type*}

/-! ### Configuration when the first attachment set is mixed

When `X₁` contains two vertices of opposite wheel parity, it consists of a single rim edge
`p₁p₂` whose ends are both `Y`-complete, and all members of `X₂` share the wheel parity of one of
them. Calling that end `p₂` ensures that `p₁` has no neighbour in `F \ {f₁}`. -/

/-- The configuration when `X₁` is mixed: `X₁ = {p₁, p₂}` is a rim edge of `Y`-complete vertices of
opposite wheel parity `π`, every vertex of `X₂` has the same parity as `p₂`, and `f₁` is the only
neighbour of `p₁` in `F`. -/
structure MixedFirstAttachments (G : SimpleGraph V) (C : List V) (Y F : Set V) (P : List V)
    (x₁ x₂ f₁ fk p₁ p₂ : V) (π : V → ℕ) : Prop where
  /-- The ambient attachment path configuration. -/
  attachmentPathConfig : AttachmentPathConfig G C Y F P x₁ x₂ f₁ fk
  /-- Wheel parity takes values in `{0, 1}`. -/
  parity_lt_two : ∀ z : V, π z < 2
  /-- `π` classifies wheel parity on `C`. -/
  sameWheelParity_iff : ∀ a b : V, a ∈ C → b ∈ C → a ≠ b →
    (SameWheelParity G C Y a b ↔ π a = π b)
  /-- The attachment set `X₁` equals `{p₁, p₂}`. -/
  rimAttachments_eq_pair : rimAttachments G C (F \ {fk}) = {p₁, p₂}
  /-- `p₁` and `p₂` are adjacent on the rim. -/
  adj_p₁_p₂ : G.Adj p₁ p₂
  /-- `p₁` is `Y`-complete. -/
  vertexComplete_p₁ : VertexComplete G p₁ Y
  /-- `p₂` is `Y`-complete. -/
  vertexComplete_p₂ : VertexComplete G p₂ Y
  /-- `p₁` and `p₂` have opposite wheel parity. -/
  parity_ne : π p₁ ≠ π p₂
  /-- Every member of `X₂` has the same wheel parity as `p₂`. -/
  parity_eq_of_mem_rimAttachments : ∀ z ∈ rimAttachments G C (F \ {f₁}), π z = π p₂
  /-- `p₁` does not belong to `X₂`. -/
  p₁_notMem_rimAttachments : p₁ ∉ rimAttachments G C (F \ {f₁})
  /-- `f₁` is adjacent to `p₁`. -/
  adj_p₁_f₁ : G.Adj p₁ f₁
  /-- `p₁` lies on the rim. -/
  p₁_mem_C : p₁ ∈ C
  /-- `p₂` lies on the rim. -/
  p₂_mem_C : p₂ ∈ C

/-- Build a `MixedFirstAttachments` structure once `p₁, p₂` are ordered so that `X₂` shares the
parity of `p₂`. -/
private theorem mk_mixedFirstAttachments {G : SimpleGraph V} {C : List V} {Y F : Set V}
    {P : List V} {x₁ x₂ f₁ fk p₁ p₂ z₀ : V} {π : V → ℕ}
    (h : AttachmentPathConfig G C Y F P x₁ x₂ f₁ fk)
    (hπ2 : ∀ z : V, π z < 2)
    (hπ : ∀ a b : V, a ∈ C → b ∈ C → a ≠ b → (SameWheelParity G C Y a b ↔ π a = π b))
    (hX₁eq : rimAttachments G C (F \ {fk}) = {p₁, p₂})
    (hp₁ : p₁ ∈ rimAttachments G C (F \ {fk})) (hp₁C : p₁ ∈ C) (hp₂C : p₂ ∈ C)
    (hadj : G.Adj p₁ p₂) (hy1 : VertexComplete G p₁ Y) (hy2 : VertexComplete G p₂ Y)
    (hπne : π p₁ ≠ π p₂) (hz₀ : z₀ ∈ rimAttachments G C (F \ {f₁}))
    (hmono2 : ∀ a ∈ rimAttachments G C (F \ {f₁}), ∀ b ∈ rimAttachments G C (F \ {f₁}), π a = π b)
    (hzp₂ : π z₀ = π p₂) :
    MixedFirstAttachments G C Y F P x₁ x₂ f₁ fk p₁ p₂ π := by
  have hp₁notX₂ : p₁ ∉ rimAttachments G C (F \ {f₁}) := by
    intro hmem
    exact hπne ((hmono2 p₁ hmem z₀ hz₀).trans hzp₂)
  obtain ⟨g, hg, hgadj⟩ : ∃ g ∈ F \ {fk}, G.Adj p₁ g := hp₁.2
  have hgf₁ : g = f₁ := by
    by_contra hgne
    exact hp₁notX₂ ⟨hp₁C, g, ⟨hg.1, hgne⟩, hgadj⟩
  exact
    { attachmentPathConfig := h
      parity_lt_two := hπ2
      sameWheelParity_iff := hπ
      rimAttachments_eq_pair := hX₁eq
      adj_p₁_p₂ := hadj
      vertexComplete_p₁ := hy1
      vertexComplete_p₂ := hy2
      parity_ne := hπne
      parity_eq_of_mem_rimAttachments := fun z hz => (hmono2 z hz z₀ hz₀).trans hzp₂
      p₁_notMem_rimAttachments := hp₁notX₂
      adj_p₁_f₁ := hgf₁ ▸ hgadj
      p₁_mem_C := hp₁C
      p₂_mem_C := hp₂C }

/-- In an attachment path configuration, if `AttachmentSetsNotBothMixed` holds and `X₁` has two
vertices of opposite wheel parity, then the configuration `MixedFirstAttachments` holds for some
`p₁, p₂` and parity function `π`. -/
theorem exists_mixedFirstAttachments [Finite V] {G : SimpleGraph V} {C : List V} {Y F : Set V}
    {P : List V} {x₁ x₂ f₁ fk : V} (h : AttachmentPathConfig G C Y F P x₁ x₂ f₁ fk) (hc2 :
        AttachmentSetsNotBothMixed G)
    (hopp1 : HasOppositeParityPair G C Y (rimAttachments G C (F \ {fk}))) :
    ∃ (p₁ p₂ : V) (π : V → ℕ), MixedFirstAttachments G C Y F P x₁ x₂ f₁ fk p₁ p₂ π := by
  classical
  have hC : IsHoleList G C := h.isWheel.isHoleList
  have ⟨⟨⟨⟨hBerge, _⟩, _⟩, _⟩, _⟩ := h.inF6
  have heven : Even (cycCount G Y C C.length) := even_cycCount_of_wheel hBerge h.isWheel
  obtain ⟨π, hπ2, hπ⟩ := exists_parity_function hC heven
  -- `X₁` consists of two adjacent vertices `u, v` of opposite wheel parity.
  obtain ⟨u, v, hu, hv, huv, hopuv, hall⟩ :=
    eq_pair_of_hasOppositeParityPair (Z := rimAttachments G C (F \ {fk}))
      hC (fun z hz => hz.1) h.not_hasOppositeParityPair_and_hasNonadjacentPair₁ hopp1
  obtain ⟨hopuvne, huC, hvC, hopuvnsame⟩ := hopuv
  have hπuv : π u ≠ π v := fun he => hopuvnsame ((hπ u v huC hvC hopuvne).mpr he)
  have hX₁eq : rimAttachments G C (F \ {fk}) = {u, v} := by
    ext z
    constructor
    · intro hz
      rcases hall z hz with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rintro (rfl | rfl)
      · exact hu
      · exact hv
  -- Both ends `u, v` are `Y`-complete.
  obtain ⟨-, hyu, hyv⟩ := (parity_step hC heven hπ huC hvC huv).mp hπuv
  -- All vertices in `X₂` share the same wheel parity.
  have hno2 : ¬ HasOppositeParityPair G C Y (rimAttachments G C (F \ {f₁})) :=
    fun hopp2 => hc2 C Y F P x₁ x₂ f₁ fk h ⟨hopp1, hopp2⟩
  have hmono2 : ∀ a ∈ rimAttachments G C (F \ {f₁}), ∀ b ∈ rimAttachments G C (F \ {f₁}),
      π a = π b := by
    intro a ha b hb
    by_cases hab : a = b
    · rw [hab]
    · have hnopp : ¬ OppositeWheelParity G C Y a b := fun hcon => hno2 ⟨a, ha, b, hb, hcon⟩
      have hsame : SameWheelParity G C Y a b := by
        by_contra hcon
        exact hnopp ⟨hab, ha.1, hb.1, hcon⟩
      exact (hπ a b ha.1 hb.1 hab).mp hsame
  -- `X₂` is nonempty because `X` has a nonadjacent pair `x₁, x₂` while `X₁ = {u, v}` is an edge.
  obtain ⟨z₀, hz₀⟩ : ∃ z : V, z ∈ rimAttachments G C (F \ {f₁}) := by
    by_contra hcon
    push Not at hcon
    have hx₁ : x₁ ∈ rimAttachments G C (F \ {fk}) := by
      rcases (h.rimAttachments_eq_union ▸ h.x₁_mem_rimAttachments :
          x₁ ∈ rimAttachments G C (F \ {fk}) ∪ rimAttachments G C (F \ {f₁})) with hm | hm
      · exact hm
      · exact absurd hm (hcon x₁)
    have hx₂ : x₂ ∈ rimAttachments G C (F \ {fk}) := by
      rcases (h.rimAttachments_eq_union ▸ h.x₂_mem_rimAttachments :
          x₂ ∈ rimAttachments G C (F \ {fk}) ∪ rimAttachments G C (F \ {f₁})) with hm | hm
      · exact hm
      · exact absurd hm (hcon x₂)
    refine h.not_adj ?_
    rcases hall x₁ hx₁ with rfl | rfl <;> rcases hall x₂ hx₂ with rfl | rfl
    · exact absurd rfl h.oppositeWheelParity.ne
    · exact huv
    · exact huv.symm
    · exact absurd rfl h.oppositeWheelParity.ne
  -- Label `p₂` as the member of `X₁` whose wheel parity matches `X₂`.
  by_cases hcase : π z₀ = π u
  · exact ⟨v, u, π, mk_mixedFirstAttachments h hπ2 hπ (by rw [hX₁eq, Set.pair_comm])
      hv hvC huC huv.symm hyv hyu hπuv.symm hz₀ hmono2 hcase⟩
  · have hzv : π z₀ = π v := by
      have h1 := hπ2 z₀; have h2 := hπ2 u; have h3 := hπ2 v; omega
    exact ⟨u, v, π, mk_mixedFirstAttachments h hπ2 hπ hX₁eq
      hu huC hvC huv hyu hyv hπuv hz₀ hmono2 hzv⟩

end PaperLib.PerfectGraph

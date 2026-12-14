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
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.ConnectedUnion
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.ExtremalChoice
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathEndExtension
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathExtraction
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathGlue
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Construction
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.LongOddPrism.OddPathCompleteEnds
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.CompleteVertexNeighbour
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.VertexOntoTriangle
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.CompleteEdgeParity
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.OddWheel.Attachment.CompleteEdgeCount
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.OddWheel.Attachment.MixedFirstAttachments
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.OddWheel.Attachment.NotBothMixed
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.OddWheel.Attachment.PathEndNeighbours
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.OddWheel.Attachment.RimIndexing
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.OddWheel.Attachment.TransitionArcs
import Mathlib.Tactic.TypeStar
import Cslib.Tactic.Membership

/-!
# The first end sees one parity class

In the configuration of the attachment theorem for odd wheels, let `X₁` be the set of attachments of
`F \ {f_k}` on the rim. This file shows that `X₁` does not contain two vertices of opposite wheel
parity. The proof first reduces to the case where `X₁ = {p₁, p₂}`, and then finds an odd path that
gives a contradiction.

## Main results

* `first_attachments_same_parity`: no opposite parity pair in `X₁`

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*}

attribute [local instance] Classical.propDecidable

/-- Dropping the last vertex of a path of length at least two gives a path ending at its
penultimate vertex. -/
private theorem pathFrom_dropLast {G : SimpleGraph V} {p : List V} {u v : V}
    (hp : IsPathFrom G p u v) (hlen : 2 ≤ p.length) :
    IsPathFrom G p.dropLast u (p[p.length - 2]'(by omega)) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [List.dropLast_eq_take]
    exact isPathList_take hp.1 (by omega)
  · have h0 : p[0]'(by omega) = u :=
      getElem_zero_of_head? hp.2.1 (by omega)
    have hh := head?_slice p (i := 0) (j := p.length - 2) (by omega) (by omega)
    rw [List.dropLast_eq_take]
    have he : p.length - 2 - 0 + 1 = p.length - 1 := by omega
    rw [he] at hh
    simpa [h0] using hh
  · have hl := getLast?_slice p
      (i := 0) (j := p.length - 2) (by omega) (by omega)
    rw [List.dropLast_eq_take]
    have he : p.length - 2 - 0 + 1 = p.length - 1 := by omega
    rw [he] at hl
    exact hl

/-- An odd path off `Y` with `Y`-complete ends, no `Y`-complete interior vertex, and two distinct
interior vertices whose rim neighbours avoid all other vertices of `p₁`'s parity cannot exist. -/
private theorem odd_path_endgame [Finite V] {G : SimpleGraph V} (hG : InF6 G)
    {C : List V} {Y : Set V} (hw : IsWheel G C Y)
    {pi : V → ℕ} (hpi2 : ∀ z : V, pi z < 2)
    (hpi : ∀ a b : V, a ∈ C → b ∈ C → a ≠ b →
      (SameWheelParity G C Y a b ↔ pi a = pi b))
    {W : List V} {p₁ x f₁ fk : V}
    (hW : IsPathFrom G W p₁ x) (hodd : Odd (pathLength W))
    (hp₁Y : VertexComplete G p₁ Y) (hxY : VertexComplete G x Y)
    (hintnc : ∀ z ∈ interior W, ¬ VertexComplete G z Y)
    (hWY : ∀ z ∈ W, z ∉ Y)
    (hf₁ : f₁ ∈ interior W) (hfk : fk ∈ interior W) (hne : f₁ ≠ fk)
    (hnbr₁ : ∀ u : V, u ∈ C → G.Adj f₁ u → u = p₁ ∨ pi u ≠ pi p₁)
    (hnbrk : ∀ u : V, u ∈ C → G.Adj fk u → pi u ≠ pi p₁) : False := by
  classical
  have ⟨⟨⟨⟨hBerge, _⟩, _⟩, _⟩, _⟩ := hG
  have hYanti := hw.anticonnected
  have h0 : 0 < (interior W).length := List.length_pos_of_mem hf₁
  rw [length_interior] at h0
  have hlen3 : 3 ≤ W.length := by omega
  have hW0 : W[0]'(by omega) = p₁ :=
    getElem_zero_of_head? hW.2.1 (by omega)
  have hWl : W[W.length - 1]'(by omega) = x :=
    getElem_last_of_getLast? hW.2.2 (by omega)
  have hends : ∀ z : V, z ∈ W → VertexComplete G z Y → z = p₁ ∨ z = x := by
    intro z hzW hzY
    by_contra hc
    push Not at hc
    exact hintnc z ((mem_interior_iff_of_pathFrom hW).mpr
      ⟨hzW, hc.1, hc.2⟩) hzY
  have hnoedge : ¬ ∃ u ∈ W, ∃ v ∈ W, EdgeComplete G Y u v := by
    rintro ⟨u, huW, v, hvW, hadj, huY, hvY⟩
    have hpx : G.Adj p₁ x := by
      rcases hends u huW huY with rfl | rfl <;>
        rcases hends v hvW hvY with rfl | rfl
      · exact absurd rfl hadj.ne
      · exact hadj
      · exact hadj.symm
      · exact absurd rfl hadj.ne
    rw [← hW0, ← hWl] at hpx
    exact path_ends_not_adj hW.1 hlen3 hpx
  have hXP : Y ⊆ {v : V | v ∈ W}ᶜ := fun y hy hmem => hWY y hmem hy
  rcases complete_edge_or_short_of_odd_path G hG.1 W p₁ x hW hodd
      Y hXP hYanti hp₁Y hxY with hedge | ⟨-, c, d, hcd, -⟩
  · exact hnoedge hedge
  have hcover : ∀ z : V, z ∈ interior W → z = f₁ ∨ z = fk := by
    have hf₁' : f₁ = c ∨ f₁ = d := by
      have h := hf₁
      rw [hcd] at h
      simpa using h
    have hfk' : fk = c ∨ fk = d := by
      have h := hfk
      rw [hcd] at h
      simpa using h
    intro z hz
    rw [hcd] at hz
    have hz' : z = c ∨ z = d := by simpa using hz
    rcases hf₁' with rfl | rfl <;> rcases hfk' with rfl | rfl <;>
      rcases hz' with rfl | rfl <;> tauto
  have h22 := exists_interior_adj_of_vertexComplete G hBerge Y hYanti W p₁ x
    hW hWY hodd hp₁Y hxY hnoedge
  obtain ⟨w, hwC, hwY, hwne, hwpi⟩ :=
    exists_same_parity_yComplete (p := p₁)
      hBerge hw hpi2 hpi
  obtain ⟨z, hzint, hzadj⟩ := h22 w hwY
  rcases hcover z hzint with rfl | rfl
  · rcases hnbr₁ w hwC hzadj.symm with rfl | hnepi
    · exact hwne rfl
    · exact hnepi hwpi
  · exact hnbrk w hwC hzadj.symm hwpi

/-! ### Setup for mixed first attachments -/

/-- Reoriented rim and interior path data for proving `first_attachments_same_parity`. -/
private structure FirstEndCtx {G : SimpleGraph V} {C : List V} {Y F : Set V} {P : List V}
    {x₁ x₂ f₁ fk p₁ p₂ : V} {pi : V → ℕ} (h : AttachmentPathConfig G C Y F P x₁ x₂ f₁ fk)
    (hs : MixedFirstAttachments G C Y F P x₁ x₂ f₁ fk p₁ p₂ pi) (D S : List V)
    (hpos : 0 < D.length) : Prop where
  hD : IsHoleList G D
  hDn : D.length = C.length
  hDC : ∀ w : V, w ∈ D ↔ w ∈ C
  hp₁ : cyc D hpos 0 = p₁
  hp₂ : cyc D hpos 1 = p₂
  hS : IsPathFrom G S f₁ fk
  hSlen : S.length = P.length - 2
  hSmemF : ∀ z ∈ S, z ∈ F

section FirstEndHelpers

variable {G : SimpleGraph V} {C : List V} {Y F : Set V} {P : List V}
  {x₁ x₂ f₁ fk p₁ p₂ : V} {pi : V → ℕ}
  {h : AttachmentPathConfig G C Y F P x₁ x₂ f₁ fk}
  {hs : MixedFirstAttachments G C Y F P x₁ x₂ f₁ fk p₁ p₂ pi} {D S : List V}
  {hpos : 0 < D.length}

/-- The underlying graph is Berge. -/
private theorem FirstEndCtx.isBerge (_ctx : FirstEndCtx h hs D S hpos) : IsBerge G := by
  have ⟨⟨⟨⟨hBerge, _⟩, _⟩, _⟩, _⟩ := h.inF6
  exact hBerge

/-- The hub `Y` is anticonnected. -/
private theorem FirstEndCtx.hYanti (_ctx : FirstEndCtx h hs D S hpos) : AnticonnectedSet G Y := by
  have hYanti := h.isWheel.anticonnected
  exact hYanti

/-- The rim `C` is disjoint from the hub `Y`. -/
private theorem FirstEndCtx.hCY (_ctx : FirstEndCtx h hs D S hpos) : ∀ z ∈ C, z ∉ Y := by
  have hCY := h.isWheel.notMem
  exact hCY

/-- The reoriented rim `D` has length at least six. -/
private theorem FirstEndCtx.hD6 (ctx : FirstEndCtx h hs D S hpos) : 6 ≤ D.length := by
  have : 6 ≤ C.length := h.isWheel.six_le_holeLength
  have := ctx.hDn
  omega

/-- Every cyclic rim vertex lies on `C`. -/
private theorem FirstEndCtx.hcycC (ctx : FirstEndCtx h hs D S hpos) (t : ℕ) :
    cyc D hpos t ∈ C :=
  (ctx.hDC _).mp (cyc_mem hpos t)

/-- Every cyclic rim vertex avoids `Y`. -/
private theorem FirstEndCtx.hcycY (ctx : FirstEndCtx h hs D S hpos) (t : ℕ) :
    cyc D hpos t ∉ Y :=
  ctx.hCY _ (ctx.hcycC t)

/-- Position `D.length` wraps back to `p₁`. -/
private theorem FirstEndCtx.hcycn (ctx : FirstEndCtx h hs D S hpos) :
    cyc D hpos D.length = p₁ :=
  (cyc_congr hpos (by rw [Nat.mod_self, Nat.zero_mod])).trans ctx.hp₁

/-- The interior path `S` has length at least two. -/
private theorem FirstEndCtx.hS2 (ctx : FirstEndCtx h hs D S hpos) : 2 ≤ S.length := by
  have := h.four_le_length; have := ctx.hSlen; omega

/-- Every vertex of `S` avoids `C`. -/
private theorem FirstEndCtx.hSnotC (ctx : FirstEndCtx h hs D S hpos) : ∀ z ∈ S, z ∉ C :=
  fun z hz => h.notMem_C z (ctx.hSmemF z hz)

/-- Every vertex of `S` avoids `Y`. -/
private theorem FirstEndCtx.hSnotY (ctx : FirstEndCtx h hs D S hpos) : ∀ z ∈ S, z ∉ Y :=
  fun z hz => h.notMem_Y z (ctx.hSmemF z hz)

/-- No vertex of `S` is `Y`-complete. -/
private theorem FirstEndCtx.hSnc (ctx : FirstEndCtx h hs D S hpos) :
    ∀ z ∈ S, ¬ VertexComplete G z Y :=
  fun z hz => h.not_vertexComplete z (ctx.hSmemF z hz)

/-- Any edge between `F` and `C` either uses `fk` or hits `p₁` or `p₂`. -/
private theorem FirstEndCtx.hFCedge (_ctx : FirstEndCtx h hs D S hpos) :
    ∀ f ∈ F, ∀ u ∈ C, G.Adj f u → f = fk ∨ u = p₁ ∨ u = p₂ := by
  intro f hf u hu hadj
  by_cases hffk : f = fk
  · exact Or.inl hffk
  · have huX : u ∈ rimAttachments G C (F \ {fk}) := ⟨hu, f, ⟨hf, hffk⟩, hadj.symm⟩
    rw [hs.rimAttachments_eq_pair] at huX
    exact Or.inr (by simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using huX)

/-- The only neighbour of `p₁` in `F` is `f₁`. -/
private theorem FirstEndCtx.hp₁_unique (_ctx : FirstEndCtx h hs D S hpos) :
    ∀ f ∈ F, G.Adj p₁ f → f = f₁ := by
  intro f hf hadj
  by_contra hne
  exact hs.p₁_notMem_rimAttachments ⟨hs.p₁_mem_C, f, ⟨hf, hne⟩, hadj⟩

/-- Every rim neighbour of `fk` has wheel parity different from `p₁`. -/
private theorem FirstEndCtx.hfkpi (_ctx : FirstEndCtx h hs D S hpos) :
    ∀ u ∈ C, G.Adj fk u → pi u ≠ pi p₁ := by
  intro u hu hadj heq
  have huX : u ∈ rimAttachments G C (F \ {f₁}) :=
    ⟨hu, fk, ⟨AttachmentPathConfig.last_mem h,
      fun he => AttachmentPathConfig.first_ne_last h he.symm⟩, hadj.symm⟩
  exact hs.parity_ne (heq.symm.trans (hs.parity_eq_of_mem_rimAttachments u huX))

/-- `fk` is not adjacent to `p₁`. -/
private theorem FirstEndCtx.hfkp₁ (ctx : FirstEndCtx h hs D S hpos) : ¬ G.Adj fk p₁ :=
  fun hadj => ctx.hfkpi p₁ hs.p₁_mem_C hadj rfl

/-- `fk` has a rim neighbour at some cyclic index `r₀i ≥ 2`. -/
private theorem FirstEndCtx.exists_fk_nbr_outside_edge (ctx : FirstEndCtx h hs D S hpos) :
    ∃ r₀i : ℕ, 2 ≤ r₀i ∧ r₀i < D.length ∧ G.Adj fk (cyc D hpos r₀i) := by
  obtain ⟨r₀, hr₀C, hfr₀, hr₀p₁, hr₀p₂⟩ :
      ∃ r : V, r ∈ C ∧ G.Adj fk r ∧ r ≠ p₁ ∧ r ≠ p₂ := by
    by_contra hc
    push Not at hc
    have hall : ∀ u ∈ rimAttachments G C F, u = p₁ ∨ u = p₂ := by
      intro u hu
      obtain ⟨huC, f, hfF, huf⟩ := hu
      rcases ctx.hFCedge f hfF u huC huf.symm with rfl | hup
      · by_cases hu1 : u = p₁
        · exact Or.inl hu1
        · exact Or.inr (hc u huC huf.symm hu1)
      · exact hup
    rcases hall x₁ h.x₁_mem_rimAttachments with hx | hx <;>
      rcases hall x₂ h.x₂_mem_rimAttachments with hy | hy
    · exact h.oppositeWheelParity.1 (hx.trans hy.symm)
    · exact h.not_adj (hx ▸ hy ▸ hs.adj_p₁_p₂)
    · exact h.not_adj (hx ▸ hy ▸ hs.adj_p₁_p₂.symm)
    · exact h.oppositeWheelParity.1 (hx.trans hy.symm)
  obtain ⟨r₀i, hr₀il, hr₀ie⟩ := cyc_surj hpos ((ctx.hDC r₀).mpr hr₀C)
  have hr₀i2 : 2 ≤ r₀i := by
    by_contra hc
    have hc' : r₀i = 0 ∨ r₀i = 1 := by omega
    rcases hc' with rfl | rfl
    · exact hr₀p₁ (hr₀ie.symm.trans ctx.hp₁)
    · exact hr₀p₂ (hr₀ie.symm.trans ctx.hp₂)
  exact ⟨r₀i, hr₀i2, hr₀il, hr₀ie.symm ▸ hfr₀⟩

/-! ### Ruling out `p₂` having only `f₁` as a neighbour in `F` -/

/-- If `p₂` sees only `f₁` in `F` and `fk` has a unique rim neighbour `r₀i ≥ 2`, the two holes
formed on either side of `r₀i` have incompatible parities. -/
private theorem FirstEndCtx.false_of_unique_fk_nbr
    (ctx : FirstEndCtx h hs D S hpos)
    (hp₂f₁ : G.Adj p₂ f₁) (hp₂_unique : ∀ g ∈ F, G.Adj p₂ g → g = f₁)
    {r₀i : ℕ} (hr₀i2 : 2 ≤ r₀i) (hr₀il : r₀i < D.length)
    (hfr₀ : G.Adj fk (cyc D hpos r₀i))
    (huniq : ∀ t : ℕ, 2 ≤ t → t < D.length → G.Adj fk (cyc D hpos t) → t = r₀i) : False := by
  have hD6 := ctx.hD6
  have hfkne := AttachmentPathConfig.first_ne_last h
  have hfkF := AttachmentPathConfig.last_mem h
  have hleft : IsHoleList G (S ++ (cycArc D hpos 1 r₀i).reverse) := by
    simpa [Nat.sub_add_cancel (show 1 ≤ r₀i by omega)] using
      (hole_of_path_and_arc ctx.hD hpos (show 1 ≤ r₀i - 1 by omega)
        (show (r₀i - 1) + 2 ≤ D.length by omega)
        ctx.hS ctx.hS2 (fun z hz hzD => ctx.hSnotC z hz ((ctx.hDC z).mp hzD)) (by
      intro z hz t ht
      have hti : 1 + t < D.length := by omega
      constructor
      · intro hadj
        rcases ctx.hFCedge z (ctx.hSmemF z hz) _ (ctx.hcycC _) hadj with hzk | hu
        · subst z
          by_cases ht0 : t = 0
          · subst t; rw [Nat.add_zero, ctx.hp₂] at hadj
            exact absurd (hp₂_unique fk hfkF hadj.symm) hfkne.symm
          · have he := huniq (1 + t) (by omega) hti hadj
            exact Or.inr ⟨rfl, by omega⟩
        · rcases hu with hu | hu
          · exact absurd (hu.trans ctx.hp₁.symm) (cyc_ne ctx.hD hpos hti (by omega) (by omega))
          · have hm := cyc_inj ctx.hD hpos (hu.trans ctx.hp₂.symm)
            rw [Nat.mod_eq_of_lt hti, Nat.mod_eq_of_lt (show 1 < D.length by omega)] at hm
            exact Or.inl ⟨hp₂_unique z (ctx.hSmemF z hz) (hu ▸ hadj.symm), by omega⟩
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · simpa [ctx.hp₂] using hp₂f₁.symm
        · rw [show 1 + (r₀i - 1) = r₀i by omega]; exact hfr₀))
  have hright : IsHoleList G (S.reverse ++ (cycArc D hpos r₀i (D.length - r₀i + 1)).reverse) := by
    refine hole_of_path_and_arc ctx.hD hpos (show 1 ≤ D.length - r₀i by omega)
      (show D.length - r₀i + 2 ≤ D.length by omega)
      (isPathFrom_reverse ctx.hS) (by simpa using ctx.hS2)
      (fun z hz hzD => ctx.hSnotC z (List.mem_reverse.mp hz) ((ctx.hDC z).mp hzD)) ?_
    intro z hz t ht
    have hzS : z ∈ S := List.mem_reverse.mp hz
    constructor
    · intro hadj
      rcases ctx.hFCedge z (ctx.hSmemF z hzS) _ (ctx.hcycC _) hadj with rfl | hu
      · by_cases htend : t = D.length - r₀i
        · subst t
          rw [show r₀i + (D.length - r₀i) = D.length by omega, ctx.hcycn] at hadj
          exact absurd hadj ctx.hfkp₁
        · have he := huniq (r₀i + t) (by omega) (by omega) hadj
          exact Or.inl ⟨rfl, by omega⟩
      · rcases hu with hu | hu
        · have htend : t = D.length - r₀i := by
            by_contra hne
            exact absurd (hu.trans ctx.hp₁.symm)
              (cyc_ne ctx.hD hpos (show r₀i + t < D.length by omega) (by omega) (by omega))
          exact Or.inr ⟨ctx.hp₁_unique z (ctx.hSmemF z hzS) (hu ▸ hadj.symm), htend⟩
        · by_cases htend : t = D.length - r₀i
          · subst t
            have he : cyc D hpos (r₀i + (D.length - r₀i)) = p₁ := by
              rw [show r₀i + (D.length - r₀i) = D.length by omega, ctx.hcycn]
            exact absurd (he.symm.trans hu) hs.adj_p₁_p₂.ne
          · exact absurd (hu.trans ctx.hp₂.symm)
              (cyc_ne ctx.hD hpos (show r₀i + t < D.length by omega) (by omega) (by omega))
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · rw [Nat.add_zero]; exact hfr₀
      · rw [show r₀i + (D.length - r₀i) = D.length by omega, ctx.hcycn]
        exact hs.adj_p₁_f₁.symm
  have heL := ctx.isBerge.even_of_isHoleList hleft
  have heR := ctx.isBerge.even_of_isHoleList hright
  have heC := ctx.isBerge.even_of_isHoleList h.isWheel.isHoleList
  have hP4 := h.four_le_length; have hDn := ctx.hDn
  simp only [holeLength, List.length_append, List.length_reverse, cycArc_length,
    ctx.hSlen] at heL heR heC
  obtain ⟨a, ha⟩ := heL; obtain ⟨b, hb⟩ := heR; obtain ⟨c, hc⟩ := heC
  omega

/-- Cross-edges between the complementary rim arcs `B` (from `p₁` to `cyc b`) and `A` (from `p₂`
to `cyc a`) consist solely of the edge `p₁ - p₂` when `cyc a` and `cyc b` are nonadjacent. -/
private theorem FirstEndCtx.complementary_arcs_cross_adj
    (ctx : FirstEndCtx h hs D S hpos)
    {a b : ℕ} (ha2 : 2 ≤ a) (hablt : a < b) (hbl : b < D.length)
    (habnadj : ¬ G.Adj (cyc D hpos a) (cyc D hpos b)) :
    ∀ x ∈ (cycArc D hpos b (D.length - b + 1)).reverse, ∀ y ∈ cycArc D hpos 1 a,
      (G.Adj x y ↔ x = p₁ ∧ y = p₂) := by
  intro x hx y hy
  rw [List.mem_reverse] at hx
  obtain ⟨t, ht, htx⟩ := (mem_cycArc hpos).mp hx
  obtain ⟨s, hs', hsy⟩ := (mem_cycArc hpos).mp hy
  have his : 1 + s < D.length := by omega
  constructor
  · intro hadj
    by_cases hend : b + t = D.length
    · have hx1 : x = p₁ := by rw [← htx, hend, ctx.hcycn]
      have hi := cyc_adj_index ctx.hD hpos (by omega : 0 < D.length) his
        (by simpa only [ctx.hp₁, hsy, hx1] using hadj)
      have hsi : 1 + s = 1 := by rcases hi with h | h | h | h <;> omega
      exact ⟨hx1, by rw [← hsy, hsi, ctx.hp₂]⟩
    · have hi := cyc_adj_index ctx.hD hpos (by omega : b + t < D.length) his
        (by rw [htx, hsy]; exact hadj)
      have hbound : b + t = b ∧ 1 + s = a ∧ b = a + 1 := by
        rcases hi with h | h | h | h <;> omega
      exact absurd (by rw [← hbound.2.1, ← hbound.1, hsy, htx]; exact hadj.symm) habnadj
  · rintro ⟨rfl, rfl⟩; exact hs.adj_p₁_p₂

/-- If `p₂` sees only `f₁` in `F` and `fk` has two nonadjacent rim neighbours `a < b`, then `fk`
can be linked onto the triangle `p₁ p₂ f₁`, contradicting `adj_two_of_linked_onto_triangle`. -/
private theorem FirstEndCtx.false_of_nonadj_fk_nbrs
    (ctx : FirstEndCtx h hs D S hpos)
    (hp₂f₁ : G.Adj p₂ f₁) (hp₂_unique : ∀ g ∈ F, G.Adj p₂ g → g = f₁)
    (hp₂no : ∀ g ∈ F \ {f₁}, ¬ G.Adj p₂ g)
    {a b : ℕ} (ha2 : 2 ≤ a) (hablt : a < b) (hbl : b < D.length)
    (hfa : G.Adj fk (cyc D hpos a)) (hfb : G.Adj fk (cyc D hpos b))
    (habnadj : ¬ G.Adj (cyc D hpos a) (cyc D hpos b)) : False := by
  have hD6 := ctx.hD6; have hS2 := ctx.hS2
  have hfkne := AttachmentPathConfig.first_ne_last h
  have hfkF := AttachmentPathConfig.last_mem h
  let A : List V := cycArc D hpos 1 a
  let B : List V := (cycArc D hpos b (D.length - b + 1)).reverse
  let T : List V := S.dropLast
  let q : V := S[S.length - 2]'(by omega)
  have hA : IsPathFrom G A p₂ (cyc D hpos a) := by
    have hh := cycArc_isPathFrom ctx.hD hpos (a := 1) (L := a) (by omega) (by omega)
    rw [show 1 + a - 1 = a by omega, ctx.hp₂] at hh; exact hh
  have hB : IsPathFrom G B p₁ (cyc D hpos b) := by
    have hh := cycArc_isPathFrom ctx.hD hpos (a := b) (L := D.length - b + 1) (by omega) (by omega)
    rw [show b + (D.length - b + 1) - 1 = D.length by omega, ctx.hcycn] at hh
    exact isPathFrom_reverse hh
  have hT : IsPathFrom G T f₁ q := by simpa only [T, q] using pathFrom_dropLast ctx.hS hS2
  have hTsub : ∀ z ∈ T, z ∈ S := fun z hz => List.mem_of_mem_dropLast hz
  have hfkT : fk ∉ T := by
    intro hmem
    have hh := (mem_dropLast_iff ctx.hS.1.nodup ctx.hS.1.ne_nil).mp hmem
    exact hh.2 (by rw [← Option.some_inj, ← List.getLast?_eq_some_getLast]; exact ctx.hS.2.2.symm)
  have hBT : ∀ z ∈ B, z ∉ T := fun z hzB hzT => ctx.hSnotC z (hTsub z hzT) ((ctx.hDC z).mp (by
    rw [List.mem_reverse] at hzB
    obtain ⟨t, _, rfl⟩ := (mem_cycArc hpos).mp hzB
    exact cyc_mem hpos _))
  have hAT : ∀ z ∈ A, z ∉ T := fun z hzA hzT => ctx.hSnotC z (hTsub z hzT) ((ctx.hDC z).mp (by
    obtain ⟨t, _, rfl⟩ := (mem_cycArc hpos).mp hzA; exact cyc_mem hpos _))
  have hBA : ∀ z ∈ B, z ∉ A := by
    intro z hzB hzA
    rw [List.mem_reverse] at hzB
    obtain ⟨t, ht, htz⟩ := (mem_cycArc hpos).mp hzB
    obtain ⟨s, hs', hsz⟩ := (mem_cycArc hpos).mp hzA
    have his : 1 + s < D.length := by omega
    by_cases hend : b + t = D.length
    · have he0 : cyc D hpos (b + t) = cyc D hpos 0 := cyc_congr hpos (by simp [hend])
      have hm := cyc_inj ctx.hD hpos (he0.symm.trans (htz.trans hsz.symm))
      rw [Nat.zero_mod, Nat.mod_eq_of_lt his] at hm; omega
    · have hm := cyc_inj ctx.hD hpos (htz.trans hsz.symm)
      rw [Nat.mod_eq_of_lt (by omega : b + t < D.length), Nat.mod_eq_of_lt his] at hm; omega
  have hBTcross : ∀ x ∈ B, ∀ z ∈ T, (G.Adj x z ↔ x = p₁ ∧ z = f₁) := by
    intro x hx z hz
    have hzS := hTsub z hz
    constructor
    · intro hadj
      rw [List.mem_reverse] at hx
      obtain ⟨t, ht, htx⟩ := (mem_cycArc hpos).mp hx
      rcases ctx.hFCedge z (ctx.hSmemF z hzS) x (htx ▸ ctx.hcycC _) hadj.symm with hzk | hxp
      · exact absurd (hzk ▸ hz) hfkT
      · rcases hxp with hxp | hxp
        · exact ⟨hxp, ctx.hp₁_unique z (ctx.hSmemF z hzS) (hxp ▸ hadj)⟩
        · by_cases he : b + t = D.length
          · exact absurd ((htx.symm.trans (by rw [he, ctx.hcycn])).symm.trans hxp) hs.adj_p₁_p₂.ne
          · have hm := cyc_inj ctx.hD hpos (htx.trans (hxp.trans ctx.hp₂.symm))
            rw [Nat.mod_eq_of_lt (by omega : b + t < D.length),
              Nat.mod_eq_of_lt (by omega : 1 < D.length)] at hm; omega
    · rintro ⟨rfl, rfl⟩; exact hs.adj_p₁_f₁
  have hATcross : ∀ x ∈ A, ∀ z ∈ T, (G.Adj x z ↔ x = p₂ ∧ z = f₁) := by
    intro x hx z hz
    have hzS := hTsub z hz
    constructor
    · intro hadj
      obtain ⟨t, ht, htx⟩ := (mem_cycArc hpos).mp hx
      rcases ctx.hFCedge z (ctx.hSmemF z hzS) x (htx ▸ ctx.hcycC _) hadj.symm with hzk | hxp
      · exact absurd (hzk ▸ hz) hfkT
      · rcases hxp with hxp | hxp
        · have hm := cyc_inj ctx.hD hpos (htx.trans (hxp.trans ctx.hp₁.symm))
          rw [Nat.mod_eq_of_lt (by omega : 1 + t < D.length), Nat.zero_mod] at hm; omega
        · exact ⟨hxp, hp₂_unique z (ctx.hSmemF z hzS) (hxp ▸ hadj)⟩
    · rintro ⟨rfl, rfl⟩; exact hp₂f₁
  have hBAcross : ∀ x ∈ B, ∀ y ∈ A, (G.Adj x y ↔ x = p₁ ∧ y = p₂) :=
    ctx.complementary_arcs_cross_adj ha2 hablt hbl habnadj
  have hfkq : G.Adj fk q := by
    have hadj := path_adj_succ ctx.hS.1
      (i := S.length - 2) (by omega : S.length - 2 + 1 < S.length)
    have hlast : S[S.length - 1]'(by omega) = fk := getElem_last_of_getLast? ctx.hS.2.2 (by omega)
    simpa only [q, show S.length - 2 + 1 = S.length - 1 by omega, hlast] using hadj.symm
  have hlink : VertexCanBeLinkedOntoTriangle G fk p₁ p₂ f₁ :=
    ⟨B, A, T, ⟨hB.1, hA.1, hT.1⟩, ⟨hBA, hBT, hAT⟩,
      ⟨Or.inl hB.2.1, Or.inl hA.2.1, Or.inl hT.2.1⟩, ⟨hBAcross, hBTcross, hATcross⟩,
      ⟨⟨cyc D hpos b, (isPathFrom_ends_mem hB).2, hfb⟩,
        ⟨cyc D hpos a, (isPathFrom_ends_mem hA).2, hfa⟩,
        ⟨q, (isPathFrom_ends_mem hT).2, hfkq⟩⟩⟩
  rcases adj_two_of_linked_onto_triangle G ctx.isBerge fk p₁ p₂ f₁ hlink with h12 | h13 | h23
  · exact ctx.hfkp₁ h12.1
  · exact ctx.hfkp₁ h13.1
  · exact hp₂no fk ⟨hfkF, hfkne.symm⟩ h23.1.symm

/-- If `p₂` sees only `f₁` in `F` and `fk` has two adjacent rim neighbours `a, a + 1` (and no
others), then `S` and `D` form a long prism, contradicting `InF6 G`. -/
private theorem FirstEndCtx.false_of_adj_fk_nbrs (ctx : FirstEndCtx h hs D S hpos)
    (hp₂f₁ : G.Adj p₂ f₁) (hp₂_unique : ∀ g ∈ F, G.Adj p₂ g → g = f₁)
    (hp₂no : ∀ g ∈ F \ {f₁}, ¬ G.Adj p₂ g)
    {a : ℕ} (ha2 : 2 ≤ a) (ha1 : a + 1 < D.length)
    (hfa : G.Adj fk (cyc D hpos a)) (hfb : G.Adj fk (cyc D hpos (a + 1)))
    (hNab : ∀ t : ℕ, 2 ≤ t → t < D.length → G.Adj fk (cyc D hpos t) → t = a ∨ t = a + 1) :
    False := by
  have hfkne := AttachmentPathConfig.first_ne_last h
  have hfkF := AttachmentPathConfig.last_mem h
  have hSD : ∀ z ∈ S, z ∉ D := fun z hzS hzD => ctx.hSnotC z hzS ((ctx.hDC z).mp hzD)
  have hcross : ∀ p ∈ S, ∀ q ∈ D, (G.Adj p q ↔
      ((p = f₁ ∧ (q = cyc D hpos 0 ∨ q = cyc D hpos 1)) ∨
        (p = fk ∧ (q = cyc D hpos a ∨ q = cyc D hpos (a + 1))))) := by
    intro p hpS q hqD
    have hpF := ctx.hSmemF p hpS
    constructor
    · intro hadj
      rcases ctx.hFCedge p hpF q ((ctx.hDC q).mp hqD) hadj with hpfk | hqend
      · refine Or.inr ⟨hpfk, ?_⟩
        obtain ⟨t, ht, htq⟩ := cyc_surj hpos hqD
        have hfkt : G.Adj fk (cyc D hpos t) := by rw [htq]; exact hpfk ▸ hadj
        have ht0 : t ≠ 0 := fun he => ctx.hfkp₁ (by rwa [he, ctx.hp₁] at hfkt)
        have ht1 : t ≠ 1 := fun he =>
          hp₂no fk ⟨hfkF, hfkne.symm⟩ (by rw [he, ctx.hp₂] at hfkt; exact hfkt.symm)
        rcases hNab t (by omega) ht hfkt with hta | htb
        · exact Or.inl (by rw [← htq, hta])
        · exact Or.inr (by rw [← htq, htb])
      · rcases hqend with hq1 | hq2
        · exact Or.inl ⟨ctx.hp₁_unique p hpF (hq1 ▸ hadj.symm), Or.inl (hq1.trans ctx.hp₁.symm)⟩
        · exact Or.inl ⟨hp₂_unique p hpF (hq2 ▸ hadj.symm), Or.inr (hq2.trans ctx.hp₂.symm)⟩
    · rintro (⟨rfl, hq⟩ | ⟨rfl, hq⟩)
      · rcases hq with rfl | rfl
        · rw [ctx.hp₁]; exact hs.adj_p₁_f₁.symm
        · rw [ctx.hp₂]; exact hp₂f₁.symm
      · rcases hq with rfl | rfl
        · exact hfa
        · exact hfb
  have hprism := exists_longPrism_of_rim_triangles ctx.hD hpos ctx.hD6
    (γ := a) ha2 (by omega) ctx.hS hfkne hSD hcross
  have ⟨⟨_, hnoLong, _⟩, _⟩ := h.inF6
  exact hnoLong hprism

/-- `p₂` has a neighbour in `F \ {f₁}`. -/
private theorem FirstEndCtx.exists_adj_p2_sdiff_first
    (ctx : FirstEndCtx h hs D S hpos)
    {r₀i : ℕ} (hr₀i2 : 2 ≤ r₀i) (hr₀il : r₀i < D.length) (hfr₀ : G.Adj fk (cyc D hpos r₀i)) :
    ∃ g ∈ F \ {f₁}, G.Adj p₂ g := by
  by_contra hp₂no
  push Not at hp₂no
  have hp₂X₁ : p₂ ∈ rimAttachments G C (F \ {fk}) := by rw [hs.rimAttachments_eq_pair]; simp
  obtain ⟨-, g₁, hg₁F, hp₂g₁⟩ := hp₂X₁
  have hg₁f₁ : g₁ = f₁ := by by_contra hne; exact hp₂no g₁ ⟨hg₁F.1, hne⟩ hp₂g₁
  have hp₂f₁ : G.Adj p₂ f₁ := hg₁f₁ ▸ hp₂g₁
  have hp₂_unique : ∀ g ∈ F, G.Adj p₂ g → g = f₁ :=
    fun g hgF hadj => by by_contra hne; exact hp₂no g ⟨hgF, hne⟩ hadj
  let N : ℕ → Prop := fun t => 2 ≤ t ∧ t < D.length ∧ G.Adj fk (cyc D hpos t)
  have hr₀N : N r₀i := ⟨hr₀i2, hr₀il, hfr₀⟩
  by_cases huniq : ∀ t : ℕ, N t → t = r₀i
  · exact ctx.false_of_unique_fk_nbr hp₂f₁ hp₂_unique hr₀i2 hr₀il hfr₀
      (fun t h1 h2 h3 => huniq t ⟨h1, h2, h3⟩)
  · by_cases hpair : ∃ a b : ℕ, N a ∧ N b ∧ a ≠ b ∧ ¬ G.Adj (cyc D hpos a) (cyc D hpos b)
    · obtain ⟨a₀, b₀, haN, hbN, hab, habnadj⟩ := hpair
      rcases lt_or_gt_of_ne hab with hlt | hgt
      · exact ctx.false_of_nonadj_fk_nbrs hp₂f₁ hp₂_unique hp₂no haN.1 hlt hbN.2.1
          haN.2.2 hbN.2.2 habnadj
      · exact ctx.false_of_nonadj_fk_nbrs hp₂f₁ hp₂_unique hp₂no hbN.1 hgt haN.2.1
          hbN.2.2 haN.2.2 (fun h' => habnadj h'.symm)
    · have hNadj : ∀ {s t : ℕ}, N s → N t → s ≠ t → G.Adj (cyc D hpos s) (cyc D hpos t) := by
        intro s t hsN htN hst; by_contra hnadj; exact hpair ⟨s, t, hsN, htN, hst, hnadj⟩
      push Not at huniq
      obtain ⟨r₁, hr₁N, hr₁ne⟩ := huniq
      have hNtwo : ∀ t : ℕ, N t → t = r₀i ∨ t = r₁ := by
        intro t htN
        by_cases ht0 : t = r₀i; · exact Or.inl ht0
        by_cases ht1 : t = r₁; · exact Or.inr ht1
        exact (false_of_cyc_triangle ctx.hD hpos hr₀N.2.1 hr₁N.2.1 htN.2.1
          (hNadj hr₀N hr₁N hr₁ne.symm)
          (hNadj hr₀N htN (Ne.symm ht0)) (hNadj hr₁N htN (Ne.symm ht1))).elim
      obtain ⟨a, b, haN, hbN, hablt, hNab⟩ :
          ∃ a b : ℕ, N a ∧ N b ∧ a < b ∧ (∀ t : ℕ, N t → t = a ∨ t = b) := by
        rcases lt_or_gt_of_ne hr₁ne with hlt | hgt
        · exact ⟨r₁, r₀i, hr₁N, hr₀N, hlt, fun t ht => (hNtwo t ht).symm⟩
        · exact ⟨r₀i, r₁, hr₀N, hr₁N, hgt, hNtwo⟩
      have hbsucc : b = a + 1 := by
        have hi := cyc_adj_index ctx.hD hpos haN.2.1 hbN.2.1 (hNadj haN hbN (ne_of_lt hablt))
        rcases hi with hi | hi | hi | hi <;> omega
      subst hbsucc
      exact ctx.false_of_adj_fk_nbrs hp₂f₁ hp₂_unique hp₂no haN.1 hbN.2.1 haN.2.2 hbN.2.2
        (fun t h1 h2 h3 => hNab t ⟨h1, h2, h3⟩)

/-! ### The hole from the furthest `fk`-neighbour and middle complete vertices -/

/-- Closing `S.reverse` with the rim arc from the maximal `fk`-neighbour `j` to `D.length` gives
an even hole whose only `Y`-complete vertices are `p₁` and `cyc D hpos (D.length - 1)`. -/
private theorem FirstEndCtx.hole_complete_of_max_fk_nbr [Finite V]
    (ctx : FirstEndCtx h hs D S hpos)
    {j : ℕ} (hj2 : 2 ≤ j) (hjn : j < D.length) (hfkj : G.Adj fk (cyc D hpos j))
    (hjmax : ∀ t : ℕ, 2 ≤ t → t < D.length → G.Adj fk (cyc D hpos t) → t ≤ j) :
    Even (S.length + (D.length - j) + 1) ∧
      {w : V | w ∈ (S.reverse ++ (cycArc D hpos j (D.length - j + 1)).reverse) ∧
        VertexComplete G w Y} = {p₁, cyc D hpos (D.length - 1)} ∧
      VertexComplete G (cyc D hpos (D.length - 1)) Y := by
  have hD6 := ctx.hD6
  have hH₁ : IsHoleList G (S.reverse ++ (cycArc D hpos j (D.length - j + 1)).reverse) := by
    refine hole_of_path_and_arc ctx.hD hpos
      (show 1 ≤ D.length - j by omega) (show D.length - j + 2 ≤ D.length by omega)
      (isPathFrom_reverse ctx.hS) (by simpa using ctx.hS2)
      (fun z hz hzD => ctx.hSnotC z (List.mem_reverse.mp hz) ((ctx.hDC z).mp hzD)) ?_
    intro z hz t ht
    have hzS : z ∈ S := List.mem_reverse.mp hz
    constructor
    · intro hadj
      rcases ctx.hFCedge z (ctx.hSmemF z hzS) _ (ctx.hcycC _) hadj with rfl | hu
      · by_cases htend : t = D.length - j
        · subst t
          rw [show j + (D.length - j) = D.length by omega, ctx.hcycn] at hadj
          exact absurd hadj ctx.hfkp₁
        · have hle := hjmax (j + t) (by omega) (by omega) hadj
          exact Or.inl ⟨rfl, by omega⟩
      · rcases hu with hu | hu
        · have htend : t = D.length - j := by
            by_contra hne
            exact absurd (hu.trans ctx.hp₁.symm)
              (cyc_ne ctx.hD hpos (show j + t < D.length by omega) (by omega) (by omega))
          exact Or.inr ⟨ctx.hp₁_unique z (ctx.hSmemF z hzS) (hu ▸ hadj.symm), htend⟩
        · by_cases htend : t = D.length - j
          · subst t
            have he : cyc D hpos (j + (D.length - j)) = p₁ := by
              rw [show j + (D.length - j) = D.length by omega, ctx.hcycn]
            exact absurd (he.symm.trans hu) hs.adj_p₁_p₂.ne
          · exact absurd (hu.trans ctx.hp₂.symm)
              (cyc_ne ctx.hD hpos (show j + t < D.length by omega) (by omega) (by omega))
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact hfkj
      · rw [show j + (D.length - j) = D.length by omega, ctx.hcycn]; exact hs.adj_p₁_f₁.symm
  have hcycEven := even_cycCount_of_wheel ctx.isBerge h.isWheel
  have hstepD : ∀ u v : V, u ∈ D → v ∈ D → G.Adj u v → (pi u ≠ pi v ↔ EdgeComplete G Y u v) :=
    fun u v hu hv huv => parity_step h.isWheel.isHoleList hcycEven hs.sameWheelParity_iff
      ((ctx.hDC u).mp hu) ((ctx.hDC v).mp hv) huv
  have hpij : pi (cyc D hpos j) ≠ pi (cyc D hpos (j + (D.length - j))) := by
    rw [show j + (D.length - j) = D.length by omega, ctx.hcycn]
    exact ctx.hfkpi _ (ctx.hcycC j) hfkj
  obtain ⟨hHpar, -, c₁, d₁, hHset, hc₁d₁, hadjc₁d₁⟩ :=
    hole_unique_completeEdge ctx.hD hpos ctx.isBerge ctx.hYanti
      (fun z hzD => ctx.hCY z ((ctx.hDC z).mp hzD)) hs.parity_lt_two hstepD
      (show 1 ≤ D.length - j by omega) (show D.length - j + 2 ≤ D.length by omega)
      (fun z hz => ctx.hSnotY z (List.mem_reverse.mp hz))
      (fun z hz => ctx.hSnc z (List.mem_reverse.mp hz)) hpij hH₁
  have hp₁H : p₁ ∈ (S.reverse ++ (cycArc D hpos j (D.length - j + 1)).reverse) := by
    refine List.mem_append.mpr (Or.inr ?_)
    rw [List.mem_reverse, mem_cycArc hpos]
    exact ⟨D.length - j, by omega, by rw [show j + (D.length - j) = D.length by omega, ctx.hcycn]⟩
  have hp₁pair : p₁ = c₁ ∨ p₁ = d₁ := by
    have hm : p₁ ∈ {w : V | w ∈ (S.reverse ++
        (cycArc D hpos j (D.length - j + 1)).reverse) ∧ VertexComplete G w Y} :=
      ⟨hp₁H, hs.vertexComplete_p₁⟩
    rw [hHset] at hm; simpa using hm
  have hother : ∀ q : V, q ∈ (S.reverse ++ (cycArc D hpos j (D.length - j + 1)).reverse) →
      VertexComplete G q Y → q ≠ p₁ → G.Adj p₁ q → q = cyc D hpos (D.length - 1) := by
    intro q hqH hqY hqp₁ hadj
    rcases List.mem_append.mp hqH with hqS | hqA
    · exact absurd hqY (ctx.hSnc q (List.mem_reverse.mp hqS))
    · rw [List.mem_reverse] at hqA
      obtain ⟨t, ht, htq⟩ := (mem_cycArc hpos).mp hqA
      by_cases htend : t = D.length - j
      · exact absurd (by rw [← htq, htend, show j + (D.length - j) = D.length by omega, ctx.hcycn])
          hqp₁
      · have hi := cyc_adj_index ctx.hD hpos (show 0 < D.length by omega)
          (show j + t < D.length by omega) (by simpa only [ctx.hp₁, htq] using hadj)
        have he : j + t = D.length - 1 := by rcases hi with hi | hi | hi | hi <;> omega
        rw [← htq, he]
  have hHcomplete :
      {w : V | w ∈ (S.reverse ++ (cycArc D hpos j (D.length - j + 1)).reverse) ∧
        VertexComplete G w Y} = {p₁, cyc D hpos (D.length - 1)} := by
    rcases hp₁pair with hp₁c | hp₁d
    · have hdset : d₁ ∈ {w : V | w ∈ (S.reverse ++
          (cycArc D hpos j (D.length - j + 1)).reverse) ∧ VertexComplete G w Y} := by
        rw [hHset]; exact Or.inr rfl
      have hdpn := hother d₁ hdset.1 hdset.2
        (fun he => hc₁d₁ (hp₁c.symm.trans he.symm)) (hp₁c ▸ hadjc₁d₁)
      rw [hHset, ← hp₁c, hdpn]
    · have hcset : c₁ ∈ {w : V | w ∈ (S.reverse ++
          (cycArc D hpos j (D.length - j + 1)).reverse) ∧ VertexComplete G w Y} := by
        rw [hHset]; exact Or.inl rfl
      have hcpn := hother c₁ hcset.1 hcset.2
        (fun he => hc₁d₁ (he.trans hp₁d)) (hp₁d ▸ hadjc₁d₁.symm)
      rw [hHset, ← hp₁d, hcpn, Set.pair_comm]
  have hpnY : VertexComplete G (cyc D hpos (D.length - 1)) Y := by
    have hm : cyc D hpos (D.length - 1) ∈ ({p₁, cyc D hpos (D.length - 1)} : Set V) := by simp
    rw [← hHcomplete] at hm; exact hm.2
  exact ⟨by simpa only [List.length_reverse] using hHpar, hHcomplete, hpnY⟩

/-- There is a `Y`-complete rim vertex `cyc D hpos s` with `3 ≤ s < j`. -/
private theorem FirstEndCtx.exists_mid_complete_lt [Finite V]
    (ctx : FirstEndCtx h hs D S hpos)
    {j : ℕ} (hjn : j < D.length)
    (hHcomplete : {w : V | w ∈ (S.reverse ++ (cycArc D hpos j (D.length - j + 1)).reverse) ∧
        VertexComplete G w Y} = {p₁, cyc D hpos (D.length - 1)})
    (hpnY : VertexComplete G (cyc D hpos (D.length - 1)) Y) :
    ∃ s : ℕ, 3 ≤ s ∧ s < j ∧ s + 2 ≤ D.length ∧ VertexComplete G (cyc D hpos s) Y := by
  have hD6 := ctx.hD6
  have hcycEven := even_cycCount_of_wheel ctx.isBerge h.isWheel
  have hstepD : ∀ u v : V, u ∈ D → v ∈ D → G.Adj u v → (pi u ≠ pi v ↔ EdgeComplete G Y u v) :=
    fun u v hu hv huv => parity_step h.isWheel.isHoleList hcycEven hs.sameWheelParity_iff
      ((ctx.hDC u).mp hu) ((ctx.hDC v).mp hv) huv
  obtain ⟨s, hs3, hsn, hsY⟩ :
      ∃ s : ℕ, 3 ≤ s ∧ s + 2 ≤ D.length ∧ VertexComplete G (cyc D hpos s) Y := by
    by_contra hcon
    have hnoMid : ∀ t : ℕ, 3 ≤ t → t + 2 ≤ D.length → ¬ VertexComplete G (cyc D hpos t) Y :=
      fun t ht3 htn htY => hcon ⟨t, ht3, htn, htY⟩
    have hadjsucc : ∀ t : ℕ, G.Adj (cyc D hpos t) (cyc D hpos (t + 1)) :=
      fun t => (cyc_adj ctx.hD hpos t (t + 1)).mpr (Or.inl rfl)
    have hadjwrap : G.Adj (cyc D hpos 0) (cyc D hpos (D.length - 1)) := by
      refine (cyc_adj ctx.hD hpos 0 (D.length - 1)).mpr (Or.inr ?_)
      rw [Nat.zero_mod, show D.length - 1 + 1 = D.length by omega, Nat.mod_self]
    have hpi01 : pi (cyc D hpos 0) ≠ pi (cyc D hpos 1) :=
      (hstepD _ _ (cyc_mem hpos _) (cyc_mem hpos _) (hadjsucc 0)).mpr
        ⟨hadjsucc 0, by simpa only [ctx.hp₁] using hs.vertexComplete_p₁,
          by simpa only [ctx.hp₂] using hs.vertexComplete_p₂⟩
    have hpi0n : pi (cyc D hpos 0) ≠ pi (cyc D hpos (D.length - 1)) :=
      (hstepD _ _ (cyc_mem hpos _) (cyc_mem hpos _) hadjwrap).mpr
        ⟨hadjwrap, by simpa only [ctx.hp₁] using hs.vertexComplete_p₁, hpnY⟩
    have htel := parity_telescope (G := G) (C := D) (Y := Y) (π := pi)
      hs.parity_lt_two hstepD (fun t => cyc D hpos t) 2 (D.length - 1) (by omega)
      (fun t _ _ => cyc_mem hpos t) (fun t _ _ => hadjsucc t)
    have hempty : (Finset.Ico 2 (D.length - 1)).filter
        (fun t => EdgeComplete G Y (cyc D hpos t) (cyc D hpos (t + 1))) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro t ht
      simp only [Finset.mem_filter, Finset.mem_Ico] at ht
      obtain ⟨⟨ht2, htn⟩, htE⟩ := ht
      by_cases he : t = 2
      · exact hnoMid (t + 1) (by omega) (by omega) htE.2.2
      · exact hnoMid t (by omega) (by omega) htE.2.1
    rw [hempty] at htel
    simp only [Finset.card_empty, Nat.zero_add] at htel
    have hnotY2 : ¬ VertexComplete G (cyc D hpos 2) Y := by
      intro hY2
      have hpi12 : pi (cyc D hpos 1) ≠ pi (cyc D hpos 2) :=
        (hstepD _ _ (cyc_mem hpos _) (cyc_mem hpos _) (hadjsucc 1)).mpr
          ⟨hadjsucc 1, by simpa only [ctx.hp₂] using hs.vertexComplete_p₂, hY2⟩
      have h0 := hs.parity_lt_two (cyc D hpos 0); have h1 := hs.parity_lt_two (cyc D hpos 1)
      have h2 := hs.parity_lt_two (cyc D hpos 2)
      have hn := hs.parity_lt_two (cyc D hpos (D.length - 1))
      omega
    have hall : ∀ z : V, z ∈ C → VertexComplete G z Y →
        z = p₁ ∨ z = p₂ ∨ z = cyc D hpos (D.length - 1) := by
      intro z hzC hzY
      obtain ⟨t, ht, htz⟩ := cyc_surj hpos ((ctx.hDC z).mpr hzC)
      by_cases ht0 : t = 0; · exact Or.inl (by rw [← htz, ht0, ctx.hp₁])
      by_cases ht1 : t = 1; · exact Or.inr (Or.inl (by rw [← htz, ht1, ctx.hp₂]))
      by_cases htn : t = D.length - 1; · exact Or.inr (Or.inr (by rw [← htz, htn]))
      exfalso
      by_cases ht2 : t = 2
      · exact hnotY2 (by rw [← htz] at hzY; simpa only [ht2] using hzY)
      · exact hnoMid t (by omega) (by omega) (htz ▸ hzY)
    obtain ⟨A, B, E, K, hAC, hBC, hEC, hKC, hAY, hBY, hEY, hKY,
        hAB, hAE, hAK, hBE, hBK, hEK⟩ := exists_four_vertexComplete_of_isWheel h.isWheel
    exact false_of_four_distinct_in_three (hall A hAC hAY) (hall B hBC hBY)
      (hall E hEC hEY) (hall K hKC hKY) hAB hAE hAK hBE hBK hEK
  have hsj : s < j := by
    by_contra hnot
    have hsH : cyc D hpos s ∈ (S.reverse ++ (cycArc D hpos j (D.length - j + 1)).reverse) := by
      refine List.mem_append.mpr (Or.inr ?_)
      rw [List.mem_reverse, mem_cycArc hpos]
      exact ⟨s - j, by omega, by congr 1; omega⟩
    have hm : cyc D hpos s ∈ ({p₁, cyc D hpos (D.length - 1)} : Set V) :=
      hHcomplete ▸ ⟨hsH, hsY⟩
    have hm' : cyc D hpos s = p₁ ∨ cyc D hpos s = cyc D hpos (D.length - 1) := by simpa using hm
    rcases hm' with he | he
    · exact cyc_ne ctx.hD hpos (by omega) (by omega) (by omega) (he.trans ctx.hp₁.symm)
    · have hi := cyc_inj ctx.hD hpos he
      rw [Nat.mod_eq_of_lt (show s < D.length by omega),
        Nat.mod_eq_of_lt (show D.length - 1 < D.length by omega)] at hi
      omega
  exact ⟨s, hs3, hsj, hsn, hsY⟩

/-- Appending the rim arc from `j` to `D.length - 1` onto a path `R₂` from `p₂` to `fk` through
`F \ {f₁}` yields an even path. -/
private theorem FirstEndCtx.even_path_p2_to_pn [Finite V]
    (ctx : FirstEndCtx h hs D S hpos)
    {R₂ : List V} (hR₂ : IsPathFrom G R₂ p₂ fk) (hR₂len : 2 ≤ R₂.length)
    (hR₂shape : ∀ z ∈ R₂, z = p₂ ∨ z ∈ F \ {f₁})
    {j : ℕ} (hj4 : 4 ≤ j) (hjn : j < D.length) (hfkj : G.Adj fk (cyc D hpos j))
    (hjmax : ∀ t : ℕ, 2 ≤ t → t < D.length → G.Adj fk (cyc D hpos t) → t ≤ j)
    (hHcomplete : {w : V | w ∈ (S.reverse ++ (cycArc D hpos j (D.length - j + 1)).reverse) ∧
        VertexComplete G w Y} = {p₁, cyc D hpos (D.length - 1)})
    (hpnY : VertexComplete G (cyc D hpos (D.length - 1)) Y) :
    Even (pathLength (R₂ ++ cycArc D hpos j (D.length - j))) := by
  let A₁ : List V := cycArc D hpos j (D.length - j)
  have hA₁ : IsPathFrom G A₁ (cyc D hpos j) (cyc D hpos (D.length - 1)) := by
    have hh := cycArc_isPathFrom ctx.hD hpos (a := j) (L := D.length - j) (by omega) (by omega)
    rw [show j + (D.length - j) - 1 = D.length - 1 by omega] at hh; exact hh
  have hR₂A₁disj : ∀ x ∈ R₂, x ∉ A₁ := by
    intro x hxR hxA
    obtain ⟨t, ht, htx⟩ := (mem_cycArc hpos).mp hxA
    rcases hR₂shape x hxR with rfl | hxF
    · have hi := cyc_inj ctx.hD hpos (htx.trans ctx.hp₂.symm)
      rw [Nat.mod_eq_of_lt (show j + t < D.length by omega),
        Nat.mod_eq_of_lt (show 1 < D.length by omega)] at hi; omega
    · exact h.notMem_C x hxF.1 (htx ▸ ctx.hcycC _)
  have hR₂A₁cross : ∀ x ∈ R₂, ∀ y ∈ A₁, (G.Adj x y ↔ x = fk ∧ y = cyc D hpos j) := by
    intro x hxR y hyA
    obtain ⟨t, ht, hty⟩ := (mem_cycArc hpos).mp hyA
    have he : j + t < D.length := by omega
    constructor
    · intro hadj
      rcases hR₂shape x hxR with rfl | hxF
      · have hi := cyc_adj_index ctx.hD hpos (show 1 < D.length by omega) he
          (by simpa only [ctx.hp₂, hty] using hadj)
        rcases hi with hi | hi | hi | hi <;> omega
      · rcases ctx.hFCedge x hxF.1 y (hty ▸ ctx.hcycC _) hadj with rfl | hyend
        · have hle := hjmax (j + t) (by omega) he (hty.symm ▸ hadj)
          exact ⟨rfl, by rw [← hty, show t = 0 by omega, Nat.add_zero]⟩
        · rcases hyend with hy1 | hy2
          · have hi := cyc_inj ctx.hD hpos (hty.trans (hy1.trans ctx.hp₁.symm))
            rw [Nat.mod_eq_of_lt he, Nat.zero_mod] at hi; omega
          · have hi := cyc_inj ctx.hD hpos (hty.trans (hy2.trans ctx.hp₂.symm))
            rw [Nat.mod_eq_of_lt he, Nat.mod_eq_of_lt (show 1 < D.length by omega)] at hi; omega
    · rintro ⟨rfl, rfl⟩; exact hfkj
  have hW₂₁ : IsPathFrom G (R₂ ++ A₁) p₂ (cyc D hpos (D.length - 1)) :=
    glue_path hR₂ hA₁ hR₂A₁disj hR₂A₁cross
  have hW₂₁Y : ∀ x ∈ R₂ ++ A₁, x ∉ Y := by
    intro x hx
    rcases List.mem_append.mp hx with hxR | hxA
    · rcases hR₂shape x hxR with rfl | hxF
      · simpa only [ctx.hp₂] using ctx.hcycY 1
      · exact h.notMem_Y x hxF.1
    · obtain ⟨t, _, rfl⟩ := (mem_cycArc hpos).mp hxA; exact ctx.hcycY (j + t)
  have hW₂₁int : ∀ x ∈ interior (R₂ ++ A₁), ¬ VertexComplete G x Y ∧ ¬ G.Adj p₁ x := by
    intro x hx
    obtain ⟨hxW, hxne2, hxnen⟩ := (mem_interior_iff_of_pathFrom hW₂₁).mp hx
    rcases List.mem_append.mp hxW with hxR | hxA
    · rcases hR₂shape x hxR with hxp₂ | hxF
      · exact absurd hxp₂ hxne2
      · exact ⟨h.not_vertexComplete x hxF.1, fun hadj => hxF.2 (ctx.hp₁_unique x hxF.1 hadj)⟩
    · obtain ⟨t, ht, htx⟩ := (mem_cycArc hpos).mp hxA
      have he : j + t < D.length := by omega
      refine ⟨?_, ?_⟩
      · intro hxY
        have hxH : x ∈ (S.reverse ++ (cycArc D hpos j (D.length - j + 1)).reverse) := by
          refine List.mem_append.mpr (Or.inr ?_)
          rw [List.mem_reverse, mem_cycArc hpos]; exact ⟨t, by omega, htx⟩
        have hm : x ∈ ({p₁, cyc D hpos (D.length - 1)} : Set V) := hHcomplete ▸ ⟨hxH, hxY⟩
        rcases (by simpa using hm : x = p₁ ∨ x = cyc D hpos (D.length - 1)) with hx1 | hxn
        · have hi := cyc_inj ctx.hD hpos (htx.trans (hx1.trans ctx.hp₁.symm))
          rw [Nat.mod_eq_of_lt he, Nat.zero_mod] at hi; omega
        · exact hxnen hxn
      · intro hadj
        have hi := cyc_adj_index ctx.hD hpos (show 0 < D.length by omega) he
          (by simpa only [ctx.hp₁, htx] using hadj)
        have hend : j + t = D.length - 1 := by rcases hi with hi | hi | hi | hi <;> omega
        exact hxnen (by rw [← htx, hend])
  refine even_of_clean ctx.isBerge ctx.hYanti hW₂₁ ?_ hW₂₁Y
    hs.vertexComplete_p₂ hpnY (fun x hx => (hW₂₁int x hx).1) hs.vertexComplete_p₁
    (fun x hx => (hW₂₁int x hx).2)
  simp only [List.length_append, cycArc_length]; omega

/-- `fk` has a rim neighbour strictly between `cyc D hpos 2` and `cyc D hpos (D.length - 1)`. -/
private theorem FirstEndCtx.exists_mid_fk_nbr [Finite V]
    (ctx : FirstEndCtx h hs D S hpos)
    {j : ℕ} (hj4 : 4 ≤ j) (hjn : j < D.length) (hfkj : G.Adj fk (cyc D hpos j))
    (hpnY : VertexComplete G (cyc D hpos (D.length - 1)) Y) :
    ∃ g : ℕ, 3 ≤ g ∧ g + 2 ≤ D.length ∧ G.Adj fk (cyc D hpos g) := by
  have hD6 := ctx.hD6
  have hcycEven := even_cycCount_of_wheel ctx.isBerge h.isWheel
  have hstepD : ∀ u v : V, u ∈ D → v ∈ D → G.Adj u v → (pi u ≠ pi v ↔ EdgeComplete G Y u v) :=
    fun u v hu hv huv => parity_step h.isWheel.isHoleList hcycEven hs.sameWheelParity_iff
      ((ctx.hDC u).mp hu) ((ctx.hDC v).mp hv) huv
  have hadjwrap : G.Adj p₁ (cyc D hpos (D.length - 1)) := by
    rw [← ctx.hp₁]
    refine (cyc_adj ctx.hD hpos 0 (D.length - 1)).mpr (Or.inr ?_)
    rw [Nat.zero_mod, show D.length - 1 + 1 = D.length by omega, Nat.mod_self]
  have hp₂nepn : p₂ ≠ cyc D hpos (D.length - 1) :=
    ctx.hp₂ ▸ cyc_ne ctx.hD hpos (by omega) (by omega) (by omega)
  have hpip₂pn : pi p₂ = pi (cyc D hpos (D.length - 1)) := by
    have hpi0n : pi p₁ ≠ pi (cyc D hpos (D.length - 1)) :=
      (hstepD p₁ _ ((ctx.hDC p₁).mpr hs.p₁_mem_C) (cyc_mem hpos _) hadjwrap).mpr
        ⟨hadjwrap, hs.vertexComplete_p₁, hpnY⟩
    have h0 := hs.parity_lt_two p₁; have h1 := hs.parity_lt_two p₂
    have hn := hs.parity_lt_two (cyc D hpos (D.length - 1)); have h01 := hs.parity_ne; omega
  have hsame₂n : SameWheelParity G C Y p₂ (cyc D hpos (D.length - 1)) :=
    (hs.sameWheelParity_iff p₂ _ hs.p₂_mem_C (ctx.hcycC _) hp₂nepn).mpr hpip₂pn
  have ⟨hoxne, _, _, hnsame⟩ := h.oppositeWheelParity
  obtain ⟨u₀, hu₀Att, hu₀p₁, hu₀p₂, hu₀pn⟩ :
      ∃ u ∈ rimAttachments G C F, u ≠ p₁ ∧ u ≠ p₂ ∧ u ≠ cyc D hpos (D.length - 1) := by
    by_contra hcon
    have hall : ∀ u : V, u ∈ rimAttachments G C F →
        u = p₁ ∨ u = p₂ ∨ u = cyc D hpos (D.length - 1) := by
      intro u hu; by_contra hout; push Not at hout; exact hcon ⟨u, hu, hout.1, hout.2.1, hout.2.2⟩
    rcases hall x₁ h.x₁_mem_rimAttachments with rfl | rfl | rfl <;>
      rcases hall x₂ h.x₂_mem_rimAttachments with rfl | rfl | rfl
    · exact hoxne rfl
    · exact h.not_adj hs.adj_p₁_p₂
    · exact h.not_adj hadjwrap
    · exact h.not_adj hs.adj_p₁_p₂.symm
    · exact hoxne rfl
    · exact hnsame hsame₂n
    · exact h.not_adj hadjwrap.symm
    · exact hnsame (sameWheelParity_symm hsame₂n)
    · exact hoxne rfl
  obtain ⟨hu₀C, g₀, hg₀F, hu₀g₀⟩ := hu₀Att
  have hg₀fk : g₀ = fk := by
    rcases ctx.hFCedge g₀ hg₀F u₀ hu₀C hu₀g₀.symm with hgf | huend
    · exact hgf
    · rcases huend with hu1 | hu2
      · exact absurd hu1 hu₀p₁
      · exact absurd hu2 hu₀p₂
  obtain ⟨u₀i, hu₀il, hu₀ie⟩ := cyc_surj hpos ((ctx.hDC u₀).mpr hu₀C)
  have hu₀i0 : u₀i ≠ 0 := fun he => hu₀p₁ (by rw [← hu₀ie, he, ctx.hp₁])
  have hu₀i1 : u₀i ≠ 1 := fun he => hu₀p₂ (by rw [← hu₀ie, he, ctx.hp₂])
  have hu₀in : u₀i ≠ D.length - 1 := fun he => hu₀pn (by rw [← hu₀ie, he])
  have hfku₀i : G.Adj fk (cyc D hpos u₀i) := by rw [hu₀ie, ← hg₀fk]; exact hu₀g₀.symm
  by_contra hcon
  have hnoMidNbr : ∀ t : ℕ, 3 ≤ t → t + 2 ≤ D.length → ¬ G.Adj fk (cyc D hpos t) :=
    fun t ht3 htn hadj => hcon ⟨t, ht3, htn, hadj⟩
  have hu₀i2 : u₀i = 2 := by by_contra hne; exact hnoMidNbr u₀i (by omega) (by omega) hfku₀i
  have hjlast : j = D.length - 1 := by by_contra hne; exact hnoMidNbr j (by omega) (by omega) hfkj
  let A₀ : List V := cycArc D hpos 2 (D.length - 2)
  have hA₀ : IsPathFrom G A₀ (cyc D hpos 2) (cyc D hpos (D.length - 1)) := by
    have hh := cycArc_isPathFrom ctx.hD hpos (a := 2) (L := D.length - 2) (by omega) (by omega)
    rw [show 2 + (D.length - 2) - 1 = D.length - 1 by omega] at hh; exact hh
  have hA₀len : A₀.length = D.length - 2 := by simp only [A₀, cycArc_length]
  have hfkA₀ : fk ∉ A₀ := fun hmem => by
    obtain ⟨t, _, hte⟩ := (mem_cycArc hpos).mp hmem
    exact h.notMem_C fk (AttachmentPathConfig.last_mem h) (hte ▸ ctx.hcycC _)
  have hfkA₀int : ∀ x ∈ interior A₀, ¬ G.Adj fk x := by
    intro x hx hadj
    obtain ⟨hxA, hxne0, hxnel⟩ := (mem_interior_iff_of_pathFrom hA₀).mp hx
    obtain ⟨t, ht, hte⟩ := (mem_cycArc hpos).mp hxA
    have ht0 : t ≠ 0 := fun he => hxne0 (by rw [← hte, he, Nat.add_zero])
    have htlast : t ≠ D.length - 3 := fun he => hxnel (by rw [← hte, he]; congr 1; omega)
    exact hnoMidNbr (2 + t) (by omega) (by omega) (hte.symm ▸ hadj)
  have hoddHole : IsHoleList G (fk :: A₀) :=
    isHoleList_of_path_add_vertex hA₀ (by simp only [pathLength, hA₀len]; omega)
      (hu₀i2 ▸ hfku₀i) (hjlast ▸ hfkj) hfkA₀ hfkA₀int
  have hDeven : Even D.length := ctx.hDn ▸ ctx.isBerge.even_of_isHoleList h.isWheel.isHoleList
  have hevenlen := ctx.isBerge.even_of_isHoleList hoddHole
  simp only [holeLength, List.length_cons, hA₀len] at hevenlen
  obtain ⟨m, hm⟩ := hDeven; obtain ⟨b, hb⟩ := hevenlen; omega

/-! ### Closest middle pair and the final odd-path contradiction -/

/-- A closest pair `(r, t)` of a middle `fk`-neighbour and a middle `Y`-complete rim vertex yields
a rim arc `A₂` from `cyc D hpos r` to `cyc D hpos t` meeting `fk` only at `r` and `Y`-complete
vertices only at `t`. -/
private theorem FirstEndCtx.exists_closest_middle_arc (ctx : FirstEndCtx h hs D S hpos)
    {g s : ℕ} (hg3 : 3 ≤ g) (hgn : g + 2 ≤ D.length) (hfg : G.Adj fk (cyc D hpos g))
    (hs3 : 3 ≤ s) (hsn : s + 2 ≤ D.length) (hsY : VertexComplete G (cyc D hpos s) Y) :
    ∃ (r t : ℕ) (A₂ : List V),
      3 ≤ r ∧ r + 2 ≤ D.length ∧ G.Adj fk (cyc D hpos r) ∧
      3 ≤ t ∧ t + 2 ≤ D.length ∧ VertexComplete G (cyc D hpos t) Y ∧
      IsPathFrom G A₂ (cyc D hpos r) (cyc D hpos t) ∧ 1 ≤ A₂.length ∧
      (∀ x ∈ A₂, ∃ z : ℕ, min r t ≤ z ∧ z ≤ max r t ∧ cyc D hpos z = x) ∧
      (∀ z : ℕ, min r t ≤ z → z ≤ max r t → (G.Adj fk (cyc D hpos z) ↔ z = r)) ∧
      (∀ x ∈ A₂, VertexComplete G x Y → x = cyc D hpos t) := by
  have hexpair : ∃ p : ℕ × ℕ,
      (3 ≤ p.1 ∧ p.1 + 2 ≤ D.length ∧ G.Adj fk (cyc D hpos p.1)) ∧
      (3 ≤ p.2 ∧ p.2 + 2 ≤ D.length ∧ VertexComplete G (cyc D hpos p.2) Y) :=
    ⟨(g, s), ⟨hg3, hgn, hfg⟩, ⟨hs3, hsn, hsY⟩⟩
  obtain ⟨⟨r, t⟩, ⟨⟨hr3, hrn, hfr⟩, ⟨ht3, htn, htY⟩⟩, hmin⟩ :=
    exists_min_nat
      (fun p : ℕ × ℕ =>
        (3 ≤ p.1 ∧ p.1 + 2 ≤ D.length ∧ G.Adj fk (cyc D hpos p.1)) ∧
        (3 ≤ p.2 ∧ p.2 + 2 ≤ D.length ∧ VertexComplete G (cyc D hpos p.2) Y))
      (fun p => max p.1 p.2 - min p.1 p.2) hexpair
  simp only at hmin hr3 hrn hfr ht3 htn htY
  have hbetweenAdj : ∀ z : ℕ, min r t < z → z < max r t → ¬ G.Adj fk (cyc D hpos z) := by
    intro z hz1 hz2 hadjz
    have hh := hmin (z, t) ⟨⟨by omega, by omega, hadjz⟩, ⟨ht3, htn, htY⟩⟩
    simp only at hh; omega
  have hbetweenY : ∀ z : ℕ, min r t < z → z < max r t → ¬ VertexComplete G (cyc D hpos z) Y := by
    intro z hz1 hz2 hzY
    have hh := hmin (r, z) ⟨⟨hr3, hrn, hfr⟩, ⟨by omega, by omega, hzY⟩⟩
    simp only at hh; omega
  have hrnotY : r ≠ t → ¬ VertexComplete G (cyc D hpos r) Y := by
    intro hrt hrY
    have hh := hmin (r, r) ⟨⟨hr3, hrn, hfr⟩, ⟨hr3, hrn, hrY⟩⟩
    simp only at hh; omega
  have htnotAdj : r ≠ t → ¬ G.Adj fk (cyc D hpos t) := by
    intro hrt hadjt
    have hh := hmin (t, t) ⟨⟨ht3, htn, hadjt⟩, ⟨ht3, htn, htY⟩⟩
    simp only at hh; omega
  obtain ⟨A₂, hA₂, hA₂len, hA₂mem⟩ := exists_arc_between ctx.hD hpos 0 r t (by omega)
  simp only [Nat.zero_add] at hA₂ hA₂mem
  refine ⟨r, t, A₂, hr3, hrn, hfr, ht3, htn, htY, hA₂, by omega,
    fun x hx => (hA₂mem x).mp hx, ?_, ?_⟩
  · intro z hz1 hz2
    constructor
    · intro hadjz
      by_contra hzr
      rcases Nat.lt_or_ge (min r t) z with hlow | hlow
      · rcases Nat.lt_or_ge z (max r t) with hhigh | hhigh
        · exact hbetweenAdj z hlow hhigh hadjz
        · exact htnotAdj (by omega) (by rw [show t = z by omega]; exact hadjz)
      · exact htnotAdj (by omega) (by rw [show t = z by omega]; exact hadjz)
    · rintro rfl; exact hfr
  · intro x hxA hxY
    obtain ⟨z, hz1, hz2, hzx⟩ := (hA₂mem x).mp hxA
    by_contra hxne
    have hzt : z ≠ t := fun he => hxne (by rw [← hzx, he])
    by_cases hzr : z = r
    · exact hrnotY (by omega) (by rw [← hzr, hzx]; exact hxY)
    · exact hbetweenY z (by omega) (by omega) (hzx.symm ▸ hxY)

/-- Gluing `R₂` to the closest middle arc `A₂` yields an even-length path from `p₂` to `cyc t`,
because `p₁` is `Y`-complete and anticomplete to its interior. -/
private theorem FirstEndCtx.even_glued_R2_A2 [Finite V]
    (ctx : FirstEndCtx h hs D S hpos)
    {R₂ : List V} (hR₂ : IsPathFrom G R₂ p₂ fk) (hR₂len : 2 ≤ R₂.length)
    (hR₂shape : ∀ z ∈ R₂, z = p₂ ∨ z ∈ F \ {f₁})
    {r t : ℕ} {A₂ : List V}
    (hr3 : 3 ≤ r) (hrn : r + 2 ≤ D.length) (hfr : G.Adj fk (cyc D hpos r))
    (ht3 : 3 ≤ t) (htn : t + 2 ≤ D.length) (htY : VertexComplete G (cyc D hpos t) Y)
    (hA₂ : IsPathFrom G A₂ (cyc D hpos r) (cyc D hpos t)) (hA₂lenpos : 1 ≤ A₂.length)
    (hA₂sub : ∀ x ∈ A₂, ∃ z : ℕ, min r t ≤ z ∧ z ≤ max r t ∧ cyc D hpos z = x)
    (hfkArc : ∀ z : ℕ, min r t ≤ z → z ≤ max r t → (G.Adj fk (cyc D hpos z) ↔ z = r))
    (hA₂unique : ∀ x ∈ A₂, VertexComplete G x Y → x = cyc D hpos t) :
    Even (pathLength (R₂ ++ A₂)) := by
  have hA₂C : ∀ x ∈ A₂, x ∈ C := fun x hx => by
    obtain ⟨z, -, -, rfl⟩ := hA₂sub x hx; exact ctx.hcycC z
  have hA₂range : ∀ x ∈ A₂, ∃ z : ℕ, 3 ≤ z ∧ z + 2 ≤ D.length ∧ cyc D hpos z = x := by
    intro x hx; obtain ⟨z, hz1, hz2, hzx⟩ := hA₂sub x hx; exact ⟨z, by omega, by omega, hzx⟩
  have hR₂A₂disj : ∀ x ∈ R₂, x ∉ A₂ := by
    intro x hxR hxA
    obtain ⟨z, hz3, hzn, hzx⟩ := hA₂range x hxA
    rcases hR₂shape x hxR with rfl | hxF
    · have hi := cyc_inj ctx.hD hpos (hzx.trans ctx.hp₂.symm)
      rw [Nat.mod_eq_of_lt (by omega : z < D.length),
        Nat.mod_eq_of_lt (by omega : 1 < D.length)] at hi; omega
    · exact h.notMem_C x hxF.1 (hzx ▸ ctx.hcycC z)
  have hR₂A₂cross : ∀ x ∈ R₂, ∀ y ∈ A₂, (G.Adj x y ↔ x = fk ∧ y = cyc D hpos r) := by
    intro x hxR y hyA
    obtain ⟨z, hz1, hz2, hzy⟩ := hA₂sub y hyA
    have hzlt : z < D.length := by omega
    constructor
    · intro hadj
      rcases hR₂shape x hxR with rfl | hxF
      · have hi := cyc_adj_index ctx.hD hpos (by omega : 1 < D.length) hzlt
          (by simpa only [ctx.hp₂, hzy] using hadj)
        rcases hi with hi | hi | hi | hi <;> omega
      · rcases ctx.hFCedge x hxF.1 y (hA₂C y hyA) hadj with rfl | hyend
        · exact ⟨rfl, by rw [← hzy, (hfkArc z hz1 hz2).mp (hzy.symm ▸ hadj)]⟩
        · rcases hyend with hy1 | hy2
          · have hi := cyc_inj ctx.hD hpos (hzy.trans (hy1.trans ctx.hp₁.symm))
            rw [Nat.mod_eq_of_lt hzlt, Nat.zero_mod] at hi; omega
          · have hi := cyc_inj ctx.hD hpos (hzy.trans (hy2.trans ctx.hp₂.symm))
            rw [Nat.mod_eq_of_lt hzlt, Nat.mod_eq_of_lt (by omega : 1 < D.length)] at hi; omega
    · rintro ⟨rfl, rfl⟩; exact hfr
  have hW₂₂ : IsPathFrom G (R₂ ++ A₂) p₂ (cyc D hpos t) := glue_path hR₂ hA₂ hR₂A₂disj hR₂A₂cross
  have hW₂₂Y : ∀ x ∈ R₂ ++ A₂, x ∉ Y := by
    intro x hx
    rcases List.mem_append.mp hx with hxR | hxA
    · rcases hR₂shape x hxR with rfl | hxF
      · simpa only [ctx.hp₂] using ctx.hcycY 1
      · exact h.notMem_Y x hxF.1
    · exact ctx.hCY x (hA₂C x hxA)
  have hW₂₂int : ∀ x ∈ interior (R₂ ++ A₂), ¬ VertexComplete G x Y ∧ ¬ G.Adj p₁ x := by
    intro x hx
    obtain ⟨hxW, hxne2, hxnet⟩ := (mem_interior_iff_of_pathFrom hW₂₂).mp hx
    rcases List.mem_append.mp hxW with hxR | hxA
    · rcases hR₂shape x hxR with hxp₂ | hxF
      · exact absurd hxp₂ hxne2
      · exact ⟨h.not_vertexComplete x hxF.1, fun hadj => hxF.2 (ctx.hp₁_unique x hxF.1 hadj)⟩
    · refine ⟨fun hxY => hxnet (hA₂unique x hxA hxY), fun hadj => ?_⟩
      obtain ⟨z, hz3, hzn, hzx⟩ := hA₂range x hxA
      have hi := cyc_adj_index ctx.hD hpos (by omega : 0 < D.length)
        (by omega : z < D.length) (by simpa only [ctx.hp₁, hzx] using hadj)
      rcases hi with hi | hi | hi | hi <;> omega
  refine even_of_clean ctx.isBerge ctx.hYanti hW₂₂ ?_ hW₂₂Y
    hs.vertexComplete_p₂ htY (fun x hx => (hW₂₂int x hx).1) hs.vertexComplete_p₁
    (fun x hx => (hW₂₂int x hx).2)
  simp only [List.length_append]; omega

/-- Combining the parity of `H₁`, `R₂ ++ A₁`, and `R₂ ++ A₂` makes `p₁ :: S ++ A₂` an odd path
whose interior contains `f₁` and `fk`, yielding a contradiction via `odd_path_endgame`. -/
private theorem FirstEndCtx.false_of_closest_middle_arc [Finite V]
    (ctx : FirstEndCtx h hs D S hpos)
    {R₂ : List V} (hR₂ : IsPathFrom G R₂ p₂ fk) (hR₂len : 2 ≤ R₂.length)
    (hR₂shape : ∀ z ∈ R₂, z = p₂ ∨ z ∈ F \ {f₁})
    {j r t : ℕ} {A₂ : List V}
    (hHpar : Even (S.length + (D.length - j) + 1))
    (hW₂₁even : Even (pathLength (R₂ ++ cycArc D hpos j (D.length - j))))
    (hr3 : 3 ≤ r) (hrn : r + 2 ≤ D.length) (hfr : G.Adj fk (cyc D hpos r))
    (ht3 : 3 ≤ t) (htn : t + 2 ≤ D.length) (htY : VertexComplete G (cyc D hpos t) Y)
    (hA₂ : IsPathFrom G A₂ (cyc D hpos r) (cyc D hpos t)) (hA₂lenpos : 1 ≤ A₂.length)
    (hA₂sub : ∀ x ∈ A₂, ∃ z : ℕ, min r t ≤ z ∧ z ≤ max r t ∧ cyc D hpos z = x)
    (hfkArc : ∀ z : ℕ, min r t ≤ z → z ≤ max r t → (G.Adj fk (cyc D hpos z) ↔ z = r))
    (hA₂unique : ∀ x ∈ A₂, VertexComplete G x Y → x = cyc D hpos t) : False := by
  have hA₂C : ∀ x ∈ A₂, x ∈ C := fun x hx => by
    obtain ⟨z, -, -, rfl⟩ := hA₂sub x hx; exact ctx.hcycC z
  have hA₂range : ∀ x ∈ A₂, ∃ z : ℕ, 3 ≤ z ∧ z + 2 ≤ D.length ∧ cyc D hpos z = x := by
    intro x hx; obtain ⟨z, hz1, hz2, hzx⟩ := hA₂sub x hx; exact ⟨z, by omega, by omega, hzx⟩
  have hW₂₂even : Even (pathLength (R₂ ++ A₂)) := ctx.even_glued_R2_A2 hR₂ hR₂len hR₂shape hr3 hrn
    hfr ht3 htn htY hA₂ hA₂lenpos hA₂sub hfkArc hA₂unique
  let R₁ : List V := p₁ :: S
  have hR₁ : IsPathFrom G R₁ p₁ fk :=
    isPathFrom_cons ctx.hS hs.adj_p₁_f₁ (fun hp₁S => ctx.hSnotC p₁ hp₁S hs.p₁_mem_C)
      (fun x hxS hxf₁ hadj => hxf₁ (ctx.hp₁_unique x (ctx.hSmemF x hxS) hadj))
  have hR₁A₂disj : ∀ x ∈ R₁, x ∉ A₂ := by
    intro x hxR hxA
    obtain ⟨z, hz3, hzn, hzx⟩ := hA₂range x hxA
    rcases (by simpa only [R₁, List.mem_cons] using hxR : x = p₁ ∨ x ∈ S) with rfl | hxS
    · have hi := cyc_inj ctx.hD hpos (hzx.trans ctx.hp₁.symm)
      rw [Nat.mod_eq_of_lt (by omega : z < D.length), Nat.zero_mod] at hi; omega
    · exact ctx.hSnotC x hxS (hA₂C x hxA)
  have hR₁A₂cross : ∀ x ∈ R₁, ∀ y ∈ A₂, (G.Adj x y ↔ x = fk ∧ y = cyc D hpos r) := by
    intro x hxR y hyA
    obtain ⟨z, hz1, hz2, hzy⟩ := hA₂sub y hyA
    have hzlt : z < D.length := by omega
    constructor
    · intro hadj
      rcases (by simpa only [R₁, List.mem_cons] using hxR : x = p₁ ∨ x ∈ S) with rfl | hxS
      · have hi := cyc_adj_index ctx.hD hpos (by omega : 0 < D.length) hzlt
          (by simpa only [ctx.hp₁, hzy] using hadj)
        rcases hi with hi | hi | hi | hi <;> omega
      · rcases ctx.hFCedge x (ctx.hSmemF x hxS) y (hA₂C y hyA) hadj with rfl | hyend
        · exact ⟨rfl, by rw [← hzy, (hfkArc z hz1 hz2).mp (hzy.symm ▸ hadj)]⟩
        · rcases hyend with hy1 | hy2
          · have hi := cyc_inj ctx.hD hpos (hzy.trans (hy1.trans ctx.hp₁.symm))
            rw [Nat.mod_eq_of_lt hzlt, Nat.zero_mod] at hi; omega
          · have hi := cyc_inj ctx.hD hpos (hzy.trans (hy2.trans ctx.hp₂.symm))
            rw [Nat.mod_eq_of_lt hzlt, Nat.mod_eq_of_lt (by omega : 1 < D.length)] at hi; omega
    · rintro ⟨rfl, rfl⟩; exact hfr
  have hW₁₂ : IsPathFrom G (R₁ ++ A₂) p₁ (cyc D hpos t) := glue_path hR₁ hA₂ hR₁A₂disj hR₁A₂cross
  have hW₁₂Y : ∀ x ∈ R₁ ++ A₂, x ∉ Y := by
    intro x hx
    rcases List.mem_append.mp hx with hxR | hxA
    · rcases (by simpa only [R₁, List.mem_cons] using hxR : x = p₁ ∨ x ∈ S) with rfl | hxS
      · exact ctx.hCY x hs.p₁_mem_C
      · exact ctx.hSnotY x hxS
    · exact ctx.hCY x (hA₂C x hxA)
  have hW₁₂int : ∀ x ∈ interior (R₁ ++ A₂), ¬ VertexComplete G x Y := by
    intro x hx
    obtain ⟨hxW, hxne1, hxnet⟩ := (mem_interior_iff_of_pathFrom hW₁₂).mp hx
    rcases List.mem_append.mp hxW with hxR | hxA
    · rcases (by simpa only [R₁, List.mem_cons] using hxR : x = p₁ ∨ x ∈ S) with hxp₁ | hxS
      · exact absurd hxp₁ hxne1
      · exact ctx.hSnc x hxS
    · exact fun hxY => hxnet (hA₂unique x hxA hxY)
  have hW₁₂odd : Odd (pathLength (R₁ ++ A₂)) := by
    rw [Nat.odd_iff]
    rw [Nat.even_iff] at hHpar hW₂₁even hW₂₂even
    simp only [pathLength, List.length_append, cycArc_length] at hW₂₁even
    simp only [pathLength, List.length_append] at hW₂₂even
    simp only [pathLength, List.length_append, R₁, List.length_cons]
    omega
  have hf₁F := AttachmentPathConfig.first_mem h
  have hfkF := AttachmentPathConfig.last_mem h
  have hfkne := AttachmentPathConfig.first_ne_last h
  have hf₁int : f₁ ∈ interior (R₁ ++ A₂) :=
    (mem_interior_iff_of_pathFrom hW₁₂).mpr
      ⟨List.mem_append.mpr (Or.inl (List.mem_cons.mpr (Or.inr (isPathFrom_ends_mem ctx.hS).1))),
        fun he => h.notMem_C f₁ hf₁F (he ▸ hs.p₁_mem_C),
        fun he => h.notMem_C f₁ hf₁F (he ▸ ctx.hcycC t)⟩
  have hfkint : fk ∈ interior (R₁ ++ A₂) :=
    (mem_interior_iff_of_pathFrom hW₁₂).mpr
      ⟨List.mem_append.mpr (Or.inl (List.mem_cons.mpr (Or.inr (isPathFrom_ends_mem ctx.hS).2))),
        fun he => h.notMem_C fk hfkF (he ▸ hs.p₁_mem_C),
        fun he => h.notMem_C fk hfkF (he ▸ ctx.hcycC t)⟩
  refine odd_path_endgame h.inF6 h.isWheel hs.parity_lt_two hs.sameWheelParity_iff hW₁₂ hW₁₂odd
    hs.vertexComplete_p₁ htY hW₁₂int hW₁₂Y hf₁int hfkint hfkne ?_ ctx.hfkpi
  intro u huC hfu
  rcases ctx.hFCedge f₁ hf₁F u huC hfu with he | (rfl | rfl)
  · exact absurd he hfkne
  · exact Or.inl rfl
  · exact Or.inr (Ne.symm hs.parity_ne)

end FirstEndHelpers

/-- In the configuration of the attachment theorem for odd wheels, the attachments of `F \ {f_k}` on
the rim contain no two vertices of opposite wheel parity. The statement is for every graph in `F₆`
and every such configuration. -/
theorem first_attachments_same_parity [Finite V] (G : SimpleGraph V) : FirstAttachmentsSameParity
    G := by
  classical
  intro C Y F P x₁ x₂ f₁ fk h hc2 hopp
  obtain ⟨p₁, p₂, pi, hs⟩ := exists_mixedFirstAttachments h hc2 hopp
  have hC : IsHoleList G C := h.isWheel.isHoleList
  have hP4 : 4 ≤ P.length := h.four_le_length
  have hfkne : f₁ ≠ fk := AttachmentPathConfig.first_ne_last h
  have hfkF : fk ∈ F := AttachmentPathConfig.last_mem h
  obtain ⟨D, hD, hDn, hDC, hpos, hpos1, hD0, hD1⟩ :=
    exists_reorient hC hs.p₁_mem_C hs.p₂_mem_C hs.adj_p₁_p₂
  have hp₁ : cyc D hpos 0 = p₁ := by rw [cyc_eq hpos (by omega)]; exact hD0
  have hp₂ : cyc D hpos 1 = p₂ := by rw [cyc_eq hpos (by omega)]; exact hD1
  let S : List V := (P.drop 1).take (P.length - 2 - 1 + 1)
  have hS : IsPathFrom G S f₁ fk := by
    have hS' := isPathFrom_slice h.isPathFrom.1
      (show (1 : ℕ) < P.length - 2 by omega) (show P.length - 2 < P.length by omega)
    rw [AttachmentPathConfig.getElem_one h, AttachmentPathConfig.getElem_length_sub_two h] at hS'
    exact hS'
  have hSlen : S.length = P.length - 2 := by
    dsimp only [S]
    rw [length_slice P (show (1 : ℕ) ≤ P.length - 2 by omega)
      (show P.length - 2 < P.length by omega)]
    omega
  have hSmemF : ∀ z ∈ S, z ∈ F := by
    intro z hz
    obtain ⟨t, ht, ht1, ht2, rfl⟩ := (mem_slice_iff P
      (show (1 : ℕ) ≤ P.length - 2 by omega) (show P.length - 2 < P.length by omega)).mp hz
    rw [h.eq_interior]
    exact getElem_mem_interior h.isPathFrom.1 ht (by omega) (by omega)
  have ctx : FirstEndCtx h hs D S hpos := ⟨hD, hDn, hDC, hp₁, hp₂, hS, hSlen, hSmemF⟩
  obtain ⟨r₀i, hr₀i2, hr₀il, hfr₀⟩ := ctx.exists_fk_nbr_outside_edge
  obtain ⟨g₂, hg₂F, hp₂g₂⟩ := ctx.exists_adj_p2_sdiff_first hr₀i2 hr₀il hfr₀
  have hF₂conn : ConnectedSet G (F \ {f₁}) := by
    rw [h.eq_interior, ← AttachmentPathConfig.getElem_one h]
    exact connectedSet_sdiff_first h.isPathFrom.1 h.four_le_length
  have hF₂plus : ConnectedSet G ((F \ {f₁}) ∪ {p₂}) :=
    connectedSet_union_singleton hF₂conn ⟨g₂, hg₂F, hp₂g₂⟩
  obtain ⟨R₂, hR₂, hR₂mem⟩ :=
    exists_isPathFrom_of_connected hF₂plus
      (show p₂ ∈ (F \ {f₁}) ∪ {p₂} from Or.inr rfl) (Or.inl ⟨hfkF, hfkne.symm⟩)
  have hR₂shape : ∀ z ∈ R₂, z = p₂ ∨ z ∈ F \ {f₁} := fun z hz => (hR₂mem z hz).symm
  have hR₂len : 2 ≤ R₂.length := by
    have hposR := path_length_pos hR₂.1
    have h0 : R₂[0]'hposR = p₂ := getElem_zero_of_head? hR₂.2.1 hposR
    have hl : R₂[R₂.length - 1]'(by omega) = fk := getElem_last_of_getLast? hR₂.2.2 hposR
    by_contra hc
    have : p₂ = fk := by rw [← h0, ← hl]; congr 1; omega
    exact h.notMem_C fk hfkF (this ▸ hs.p₂_mem_C)
  let J : ℕ → Prop := fun t => 2 ≤ t ∧ t < D.length ∧ G.Adj fk (cyc D hpos t)
  obtain ⟨j, ⟨hj2, hjn, hfkj⟩, hjmax⟩ := exists_max_nat J (fun t => t) D.length
    (fun t ht => Nat.le_of_lt ht.2.1) ⟨r₀i, hr₀i2, hr₀il, hfr₀⟩
  have hjmax' : ∀ t : ℕ, 2 ≤ t → t < D.length → G.Adj fk (cyc D hpos t) → t ≤ j :=
    fun t h1 h2 h3 => hjmax t ⟨h1, h2, h3⟩
  obtain ⟨hHpar, hHcomplete, hpnY⟩ := ctx.hole_complete_of_max_fk_nbr hj2 hjn hfkj hjmax'
  obtain ⟨s, hs3, hsj, hsn, hsY⟩ := ctx.exists_mid_complete_lt hjn hHcomplete hpnY
  have hW₂₁even := ctx.even_path_p2_to_pn hR₂ hR₂len hR₂shape (by omega) hjn hfkj hjmax'
    hHcomplete hpnY
  obtain ⟨g, hg3, hgn, hfg⟩ := ctx.exists_mid_fk_nbr (by omega) hjn hfkj hpnY
  obtain ⟨r, t, A₂, hr3, hrn, hfr, ht3, htn, htY, hA₂, hA₂len, hA₂sub, hfkArc, hA₂unique⟩ :=
    ctx.exists_closest_middle_arc hg3 hgn hfg hs3 hsn hsY
  exact ctx.false_of_closest_middle_arc hR₂ hR₂len hR₂shape hHpar hW₂₁even
    hr3 hrn hfr ht3 htn htY hA₂ hA₂len hA₂sub hfkArc hA₂unique

end PaperLib.PerfectGraph

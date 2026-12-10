/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Decomposition.Classes.Defs
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.ExtremalChoice
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.Hole
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.PathThroughConnectedSet
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.CompleteEdgeParity
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.OddWheel.Attachment.SingleVertex
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.OddWheel.RimPath.Outcomes
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.ParityFunction
import Mathlib.Tactic.TypeStar

/-!
# Reducing the attachment theorem to a minimal set

Let `(C, Y)` be a wheel in a graph in `F₆`, and let `F` be a connected set off `C` and `Y` with no
`Y`-complete vertex, whose attachments on `C` include two vertices of opposite wheel parity and two
nonadjacent vertices. The attachment theorem for odd wheels says that then some vertex of `F`
enlarges the hub, or some vertex of `F` has a special set of rim neighbours, or a path through `F`
joins the ends of three consecutive `Y`-complete rim vertices. This file reduces the theorem to a
smallest set `F` satisfying the hypotheses. The outcome for a subset gives the outcome for `F`. If
the smallest set has one vertex, the result on a single vertex applies. So the theorem follows from
the statement that a smallest such set with at least two vertices and a nonadjacent attachment pair
of opposite parity cannot exist.

## Main definitions

* `IsMixedAttachmentSet`: the hypotheses on `F`
* `OddWheelAttachmentOutcome`: the three outcomes
* `NoLargeMinimalMixedSet`: the remaining case cannot occur

## Main results

* `outcome_of_noLargeMinimalMixedSet`: the reduction

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*} {G : SimpleGraph V} {C : List V} {Y : Set V}

/-! ### The hypotheses and the conclusion, bundled -/

/-- The hypotheses of the attachment theorem on `F`: `F` is connected, off `C` and `Y`, has no
`Y`-complete vertex, and its rim attachments include two vertices of opposite wheel parity and two
distinct nonadjacent vertices. It is `MixedAttachments` with the clauses in another order. -/
@[expose] def IsMixedAttachmentSet (G : SimpleGraph V) (C : List V) (Y : Set V) (F : Set V) :
    Prop :=
  ConnectedSet G F ∧ (∀ f ∈ F, f ∉ C) ∧ (∀ f ∈ F, f ∉ Y) ∧
    (∀ f ∈ F, ¬ VertexComplete G f Y) ∧
    (∃ a ∈ attachments G F {u : V | u ∈ C}, ∃ b ∈ attachments G F {u : V | u ∈ C},
      OppositeWheelParity G C Y a b) ∧
    (∃ a ∈ attachments G F {u : V | u ∈ C}, ∃ b ∈ attachments G F {u : V | u ∈ C},
      a ≠ b ∧ ¬ G.Adj a b)

/-- The outcomes of the attachment theorem for `F`. Some `v ∈ F` makes `(C, Y ∪ {v})` a wheel. Or
some `v ∈ F` has at least four rim neighbours, among them three consecutive `(Y ∪ {v})`-complete rim
vertices `p₁, p₂, p₃`, and its other rim neighbours have the wheel parity of `p₁`. Or there are
three consecutive `Y`-complete rim vertices `p₁, p₂, p₃` and a path from `p₁` to `p₃` with interior
in `F` and no edges from its interior to the rest of the rim. -/
@[expose] def OddWheelAttachmentOutcome (G : SimpleGraph V) (C : List V) (Y : Set V) (F : Set V) :
    Prop :=
  (∃ v ∈ F, IsWheel G C (Y ∪ {v})) ∨
  (∃ v ∈ F, 4 ≤ (G.neighborSet v ∩ {u : V | u ∈ C}).ncard ∧
    ∃ p₁ p₂ p₃ : V, IsPathList G [p₁, p₂, p₃] ∧
      (∃ k : ℕ, [p₁, p₂, p₃] <+: C.rotate k ∨ [p₃, p₂, p₁] <+: C.rotate k) ∧
      VertexComplete G p₁ (Y ∪ {v}) ∧ VertexComplete G p₂ (Y ∪ {v}) ∧
      VertexComplete G p₃ (Y ∪ {v}) ∧
      ∀ u ∈ C, G.Adj v u → u ≠ p₁ → u ≠ p₂ → u ≠ p₃ → SameWheelParity G C Y u p₁) ∨
  (∃ p₁ p₂ p₃ : V,
    (∃ k : ℕ, [p₁, p₂, p₃] <+: C.rotate k ∨ [p₃, p₂, p₁] <+: C.rotate k) ∧
    VertexComplete G p₁ Y ∧ VertexComplete G p₂ Y ∧ VertexComplete G p₃ Y ∧
    ∃ P : List V, IsPathFrom G P p₁ p₃ ∧ (∀ x ∈ interior P, x ∈ F) ∧
      ∀ x ∈ interior P, ∀ u ∈ C, u ≠ p₁ → u ≠ p₂ → u ≠ p₃ → ¬ G.Adj x u)

/-- If `F` satisfies `IsMixedAttachmentSet` and has no nonadjacent rim attachments of opposite
wheel parity, then `OddWheelAttachmentOutcome` holds. -/
private def ClaimOneHolds (G : SimpleGraph V) (C : List V) (Y : Set V) : Prop :=
  ∀ F : Set V, IsMixedAttachmentSet G C Y F →
    (¬ ∃ x₁ ∈ attachments G F {u : V | u ∈ C}, ∃ x₂ ∈ attachments G F {u : V | u ∈ C},
      x₁ ≠ x₂ ∧ ¬ G.Adj x₁ x₂ ∧ OppositeWheelParity G C Y x₁ x₂) →
    OddWheelAttachmentOutcome G C Y F

/-- There is no set `F` that satisfies `IsMixedAttachmentSet`, has the fewest vertices among its
subsets that do, has at least two vertices, and has two nonadjacent attachments of opposite wheel
parity. -/
@[expose] def NoLargeMinimalMixedSet (G : SimpleGraph V) (C : List V) (Y : Set V) : Prop :=
  ∀ F : Set V, IsMixedAttachmentSet G C Y F →
    (∀ F' : Set V, F' ⊆ F → IsMixedAttachmentSet G C Y F' → F.ncard ≤ F'.ncard) →
    2 ≤ F.ncard →
    (∃ x₁ ∈ attachments G F {u : V | u ∈ C}, ∃ x₂ ∈ attachments G F {u : V | u ∈ C},
      x₁ ≠ x₂ ∧ ¬ G.Adj x₁ x₂ ∧ OppositeWheelParity G C Y x₁ x₂) →
    False

/-! ### Reduction to a minimal attachment set -/

/-- `OddWheelAttachmentOutcome` is monotone in the attachment set `F`. -/
private theorem concl_mono {F F' : Set V} (hsub : F' ⊆ F) (h : OddWheelAttachmentOutcome G C Y F')
    : OddWheelAttachmentOutcome G C Y F := by
  rcases h with h | h | h
  · obtain ⟨v, hvF, hw⟩ := h
    exact Or.inl ⟨v, hsub hvF, hw⟩
  · obtain ⟨v, hvF, hrest⟩ := h
    exact Or.inr (Or.inl ⟨v, hsub hvF, hrest⟩)
  · obtain ⟨p₁, p₂, p₃, harc, hc₁, hc₂, hc₃, P, hP, hint, hno⟩ := h
    exact Or.inr (Or.inr ⟨p₁, p₂, p₃, harc, hc₁, hc₂, hc₃, P, hP,
      fun x hx => hsub (hint x hx), hno⟩)

/-- Every set satisfying `IsMixedAttachmentSet` contains a subset of minimum cardinality
satisfying the same condition. -/
private theorem exists_minimal {F : Set V} (hF : IsMixedAttachmentSet G C Y F) :
    ∃ F' : Set V, F' ⊆ F ∧ IsMixedAttachmentSet G C Y F' ∧
      ∀ F'' : Set V, F'' ⊆ F' → IsMixedAttachmentSet G C Y F'' → F'.ncard ≤ F''.ncard := by
  classical
  obtain ⟨F', ⟨hsub, hgood⟩, hmin⟩ :=
    exists_min_nat (fun S : Set V => S ⊆ F ∧ IsMixedAttachmentSet G C Y S)
      (fun S => S.ncard) ⟨F, subset_rfl, hF⟩
  exact ⟨F', hsub, hgood, fun F'' h1 h2 => hmin F'' ⟨h1.trans hsub, h2⟩⟩

/-- Every set satisfying `IsMixedAttachmentSet` is nonempty. -/
private theorem goodF_nonempty {F : Set V} (hF : IsMixedAttachmentSet G C Y F) : F.Nonempty := by
  obtain ⟨-, -, -, -, ⟨a, ha, -⟩, -⟩ := hF
  obtain ⟨-, f, hfF, -⟩ := ha
  exact ⟨f, hfF⟩

/-! ### The assembly -/

/-- Passing to a minimal subset reduces `OddWheelAttachmentOutcome` to the single-vertex case,
the case without nonadjacent opposite-parity attachments, and `NoLargeMinimalMixedSet`. -/
private theorem outcome_of_minimal_cases [Finite V] (hG : InF6 G) (hwheel : IsWheel G C Y)
    (hC1 : ClaimOneHolds G C Y) (hD : NoLargeMinimalMixedSet G C Y)
    {F : Set V} (hF : IsMixedAttachmentSet G C Y F) : OddWheelAttachmentOutcome G C Y F := by
  have := Fintype.ofFinite V
  classical
  obtain ⟨F', hsub, hgood, hmin⟩ := exists_minimal hF
  refine concl_mono hsub ?_
  by_cases hbig : 2 ≤ F'.ncard
  · by_cases hpair : ∃ x₁ ∈ attachments G F' {u : V | u ∈ C},
        ∃ x₂ ∈ attachments G F' {u : V | u ∈ C},
        x₁ ≠ x₂ ∧ ¬ G.Adj x₁ x₂ ∧ OppositeWheelParity G C Y x₁ x₂
    · exact absurd (hD F' hgood hmin hbig hpair) (fun h => h)
    · exact hC1 F' hgood hpair
  · obtain ⟨v, hvF⟩ := goodF_nonempty hgood
    have hcard : F' = {v} := by
      have hfin : F'.Finite := Set.toFinite _
      have h1 : ({v} : Set V) ⊆ F' := Set.singleton_subset_iff.mpr hvF
      have h2 : F'.ncard ≤ ({v} : Set V).ncard := by
        rw [Set.ncard_singleton]
        omega
      exact (Set.eq_of_subset_of_ncard_le h1 h2 hfin).symm
    obtain ⟨_, hFC, hFY, hFnc, ⟨a, ha, b, hb, hab⟩, ⟨x, hxa, y, hyb, hxyne, hnadj⟩⟩ :
        ConnectedSet G F' ∧ (∀ f ∈ F', f ∉ C) ∧ (∀ f ∈ F', f ∉ Y) ∧
          (∀ f ∈ F', ¬ VertexComplete G f Y) ∧
          (∃ a ∈ attachments G F' {u : V | u ∈ C}, ∃ b ∈ attachments G F' {u : V | u ∈ C},
            OppositeWheelParity G C Y a b) ∧
          (∃ a ∈ attachments G F' {u : V | u ∈ C}, ∃ b ∈ attachments G F' {u : V | u ∈ C},
            a ≠ b ∧ ¬ G.Adj a b) := hgood
    have hatt : ∀ w : V, w ∈ attachments G F' {u : V | u ∈ C} ↔ (w ∈ C ∧ G.Adj w v) := by
      intro w
      constructor
      · rintro ⟨hwC, f, hfF, hadj⟩
        rw [hcard] at hfF
        rw [Set.mem_singleton_iff.mp hfF] at hadj
        exact ⟨hwC, hadj⟩
      · rintro ⟨hwC, hadj⟩
        exact ⟨hwC, v, hvF, hadj⟩
    obtain ⟨haC, hva⟩ := (hatt a).mp ha
    obtain ⟨hbC, hvb⟩ := (hatt b).mp hb
    obtain ⟨hxC, hvx⟩ := (hatt x).mp hxa
    obtain ⟨hyC, hvy⟩ := (hatt y).mp hyb
    exact outcome_of_single_vertex hG hwheel (hFC v hvF) (hFY v hvF) (hFnc v hvF)
      hva.symm hvb.symm hab ⟨x, hxC, y, hyC, hvx.symm, hvy.symm, hxyne, hnadj⟩ hvF

/-! ### No nonadjacent attachments of opposite parity -/

/-- On a hole of length at least six, if `u, m, w` are consecutive with `π u ≠ π m` and
`π w ≠ π m`, and every pair of attachments of opposite parity is adjacent, then no other
attachment can lie on the rim. -/
private theorem attachments_subset_triple {F : Set V}
    (hC : IsHoleList G C) (hn6 : 6 ≤ C.length) {π : V → ℕ}
    (hπ : ∀ x y : V, x ∈ C → y ∈ C → x ≠ y → (SameWheelParity G C Y x y ↔ π x = π y))
    (hkey : ∀ x y : V, x ∈ attachments G F {z : V | z ∈ C} →
      y ∈ attachments G F {z : V | z ∈ C} → OppositeWheelParity G C Y x y → G.Adj x y)
    {u m w : V} (huX : u ∈ attachments G F {z : V | z ∈ C})
    (hmX : m ∈ attachments G F {z : V | z ∈ C}) (hwX : w ∈ attachments G F {z : V | z ∈ C})
    (hum : G.Adj u m) (hmw : G.Adj m w) (huw : u ≠ w) (hpu : π u ≠ π m) (hpw : π w ≠ π m) :
    ∀ z : V, z ∈ attachments G F {t : V | t ∈ C} → z = u ∨ z = m ∨ z = w := by
  have huC : u ∈ C := huX.1; have hmC : m ∈ C := hmX.1; have hwC : w ∈ C := hwX.1
  obtain ⟨iu, hiu, hiue⟩ := List.getElem_of_mem huC
  obtain ⟨im, him, hime⟩ := List.getElem_of_mem hmC
  obtain ⟨iw, hiw, hiwe⟩ := List.getElem_of_mem hwC
  have hidx : ∀ (i j : ℕ) (hi : i < C.length) (hj : j < C.length),
      G.Adj (C[i]'hi) (C[j]'hj) → (j = (i + 1) % C.length ∨ i = (j + 1) % C.length) :=
    fun i j hi hj h => (hole_adj_iff hC hi hj).mp h
  have hmod : ∀ i : ℕ, i < C.length →
      (i + 1) % C.length = if i + 1 = C.length then 0 else i + 1 := by
    intro i hi
    by_cases h : i + 1 = C.length
    · simp [h]
    · rw [ite_eq_right h, Nat.mod_eq_of_lt (by omega)]
  have hium : G.Adj (C[iu]'hiu) (C[im]'him) := by rw [hiue, hime]; exact hum
  have himw : G.Adj (C[im]'him) (C[iw]'hiw) := by rw [hime, hiwe]; exact hmw
  have hiuw : iu ≠ iw := by rintro rfl; exact huw (hiue.symm.trans hiwe)
  intro z hz
  by_contra hcon
  push Not at hcon
  obtain ⟨hzu, hzm, hzw⟩ := hcon
  have hzC : z ∈ C := hz.1
  obtain ⟨iz, hiz, hize⟩ := List.getElem_of_mem hzC
  have hzune : iz ≠ iu := fun he => hzu (hize.symm.trans (he ▸ hiue))
  have hzmne : iz ≠ im := fun he => hzm (hize.symm.trans (he ▸ hime))
  have hzwne : iz ≠ iw := fun he => hzw (hize.symm.trans (he ▸ hiwe))
  -- `z` must share the parity of `m`, since `m` already has both rim neighbours `u` and `w`.
  have hpz : π z = π m := by
    by_contra hpc
    have hadjzm : G.Adj z m :=
      hkey z m hz hmX ⟨hzm, hzC, hmC, fun hs => hpc ((hπ z m hzC hmC hzm).mp hs)⟩
    have h1 := hidx iz im hiz him (by rw [hize, hime]; exact hadjzm)
    have h2 := hidx iu im hiu him hium
    have h3 := hidx im iw him hiw himw
    rw [hmod iz hiz, hmod im him] at h1
    rw [hmod iu hiu, hmod im him] at h2
    rw [hmod im him, hmod iw hiw] at h3
    split_ifs at h1 h2 h3 <;> omega
  have hadjzu : G.Adj z u := hkey z u hz huX
    ⟨hzu, hzC, huC, fun hs => hpu (((hπ z u hzC huC hzu).mp hs).symm.trans hpz)⟩
  have hadjzw : G.Adj z w := hkey z w hz hwX
    ⟨hzw, hzC, hwC, fun hs => hpw (((hπ z w hzC hwC hzw).mp hs).symm.trans hpz)⟩
  have hA := hidx iz iu hiz hiu (by rw [hize, hiue]; exact hadjzu)
  have hB := hidx iz iw hiz hiw (by rw [hize, hiwe]; exact hadjzw)
  have hC1 := hidx iu im hiu him hium
  have hC2 := hidx im iw him hiw himw
  rw [hmod iz hiz, hmod iu hiu] at hA
  rw [hmod iz hiz, hmod iw hiw] at hB
  rw [hmod iu hiu, hmod im him] at hC1
  rw [hmod im him, hmod iw hiw] at hC2
  split_ifs at hA hB hC1 hC2 <;> omega

/-- Three consecutive vertices `u, m, w` on a hole `C` of length at least six appear as a prefix
of some rotation of `C`, in either the forward or reverse order. -/
private theorem exists_rotate_prefix_triple (hC : IsHoleList G C) (hn6 : 6 ≤ C.length)
    {u m w : V} (huC : u ∈ C) (hmC : m ∈ C) (hwC : w ∈ C)
    (hum : G.Adj u m) (hmw : G.Adj m w) (huw : u ≠ w) :
    ∃ k : ℕ, [u, m, w] <+: C.rotate k ∨ [w, m, u] <+: C.rotate k := by
  have hn : 0 < C.length := by omega
  have hnd : C.Nodup := hC.2.1
  obtain ⟨iu, hiu, hiue⟩ := List.getElem_of_mem huC
  obtain ⟨im, him, hime⟩ := List.getElem_of_mem hmC
  obtain ⟨iw, hiw, hiwe⟩ := List.getElem_of_mem hwC
  have hiuw : iu ≠ iw := by rintro rfl; exact huw (hiue.symm.trans hiwe)
  have hmod : ∀ i : ℕ, i < C.length →
      (i + 1) % C.length = if i + 1 = C.length then 0 else i + 1 := by
    intro i hi
    by_cases h : i + 1 = C.length
    · simp [h]
    · rw [ite_eq_right h, Nat.mod_eq_of_lt (by omega)]
  have hstep : ∀ (s : ℕ) (hs : s < C.length) (t : ℕ) (ht : t < C.length) (z : V),
      C[t]'ht = z → (s + 1) % C.length = im → (im + 1) % C.length = t →
      ∃ k : ℕ, [C[s]'hs, m, z] <+: C.rotate k := by
    intro s hs t ht z hz h1 h2
    refine ⟨s, ?_⟩
    have hs2 : (s + 2) % C.length = t := by
      rw [show (s + 2) % C.length = ((s + 1) % C.length + 1) % C.length by rw [Nat.mod_add_mod],
        h1, h2]
    have e1 : C[s % C.length]'(Nat.mod_lt _ hn) = C[s]'hs :=
      (List.Nodup.getElem_inj_iff hnd).mpr (Nat.mod_eq_of_lt hs)
    have e2 : C[(s + 1) % C.length]'(Nat.mod_lt _ hn) = m := by
      rw [(List.Nodup.getElem_inj_iff hnd).mpr h1]; exact hime
    have e3 : C[(s + 2) % C.length]'(Nat.mod_lt _ hn) = z := by
      rw [(List.Nodup.getElem_inj_iff hnd).mpr hs2]; exact hz
    have heq : (C.rotate s).take 3 = [C[s]'hs, m, z] := by
      rw [take_three_eq hn (show 3 ≤ C.length by omega) s, e1, e2, e3]
    rw [← heq]
    exact List.take_prefix _ _
  have hcases : ((iu + 1) % C.length = im ∧ (im + 1) % C.length = iw) ∨
      ((iw + 1) % C.length = im ∧ (im + 1) % C.length = iu) := by
    have h1 := (hole_adj_iff hC hiu him).mp (by rw [hiue, hime]; exact hum)
    have h2 := (hole_adj_iff hC him hiw).mp (by rw [hime, hiwe]; exact hmw)
    rw [hmod iu hiu, hmod im him] at h1
    rw [hmod im him, hmod iw hiw] at h2
    rw [hmod iu hiu, hmod im him, hmod iw hiw]
    split_ifs at h1 h2 ⊢ <;> omega
  rcases hcases with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · obtain ⟨k, hk⟩ := hstep iu hiu iw hiw w hiwe h1 h2
    rw [hiue] at hk
    exact ⟨k, Or.inl hk⟩
  · obtain ⟨k, hk⟩ := hstep iw hiw iu hiu u hiue h1 h2
    rw [hiwe] at hk
    exact ⟨k, Or.inr hk⟩

/-- If `F` has no nonadjacent rim attachments of opposite wheel parity, then its attachments are
three consecutive `Y`-complete rim vertices, giving the third outcome of
`OddWheelAttachmentOutcome`. -/
private theorem claimOneHolds_of_wheel [Finite V] (hG : InF6 G)
    (hwheel : IsWheel G C Y) : ClaimOneHolds G C Y := by
  have := Fintype.ofFinite V
  classical
  intro F hF hno
  have ⟨⟨⟨⟨hBerge, _⟩, _⟩, _⟩, _⟩ := hG
  have hC : IsHoleList G C := hwheel.isHoleList
  have hn6 : 6 ≤ C.length := hwheel.six_le_holeLength
  have heven : Even (cycCount G Y C C.length) := even_cycCount_of_wheel hBerge hwheel
  obtain ⟨π, hπ2, hπ⟩ := exists_parity_function hC heven
  obtain ⟨hconn, hFC, _, _, ⟨a, ha, b, hb, hab⟩, ⟨x, hxa, y, hyb, hxyne, hnadj⟩⟩ :
      ConnectedSet G F ∧ (∀ f ∈ F, f ∉ C) ∧ (∀ f ∈ F, f ∉ Y) ∧
        (∀ f ∈ F, ¬ VertexComplete G f Y) ∧
        (∃ a ∈ attachments G F {u : V | u ∈ C}, ∃ b ∈ attachments G F {u : V | u ∈ C},
          OppositeWheelParity G C Y a b) ∧
        (∃ a ∈ attachments G F {u : V | u ∈ C}, ∃ b ∈ attachments G F {u : V | u ∈ C},
          a ≠ b ∧ ¬ G.Adj a b) := hF
  -- Attachments of opposite wheel parity must be adjacent.
  have hkey : ∀ u w : V, u ∈ attachments G F {z : V | z ∈ C} →
      w ∈ attachments G F {z : V | z ∈ C} → OppositeWheelParity G C Y u w → G.Adj u w := by
    intro u w hu hw hopp
    by_contra hcon
    exact hno ⟨u, hu, w, hw, hopp.ne, hcon, hopp⟩
  -- Adjacent rim vertices of opposite wheel parity are both `Y`-complete.
  have hedgeY : ∀ u w : V, u ∈ C → w ∈ C → G.Adj u w → OppositeWheelParity G C Y u w →
      VertexComplete G u Y ∧ VertexComplete G w Y := by
    intro u w hu hw hadj hopp
    obtain ⟨_, _, _, hnsame⟩ := hopp
    constructor
    · by_contra hcon
      exact hnsame (sameWheelParity_of_adj_of_not_complete hC heven hu hw hadj hcon)
    · by_contra hcon
      exact hnsame (sameWheelParity_symm
        (sameWheelParity_of_adj_of_not_complete hC heven hw hu hadj.symm hcon))
  obtain ⟨habne, haC, hbC, habnsame⟩ := hab
  have hadjab : G.Adj a b := hkey a b ha hb ⟨habne, haC, hbC, habnsame⟩
  have hpab : π a ≠ π b := fun he => habnsame ((hπ a b haC hbC habne).mpr he)
  -- A third attachment exists because two attachments are nonadjacent.
  obtain ⟨c, hc, hca, hcb⟩ : ∃ c ∈ attachments G F {z : V | z ∈ C}, c ≠ a ∧ c ≠ b := by
    rcases eq_or_ne x a with rfl | hxa'
    · rcases eq_or_ne y b with rfl | hyb'
      · exact absurd hadjab hnadj
      · exact ⟨y, hyb, fun he => hxyne he.symm, hyb'⟩
    · rcases eq_or_ne x b with rfl | hxb'
      · rcases eq_or_ne y a with rfl | hya'
        · exact absurd hadjab.symm hnadj
        · exact ⟨y, hyb, hya', fun he => hxyne he.symm⟩
      · exact ⟨x, hxa, hxa', hxb'⟩
  have hcC : c ∈ C := hc.1
  obtain ⟨u, m, w, huX, hmX, hwX, hum, hmw, huw, hpu, hpw⟩ :
      ∃ u m w : V, u ∈ attachments G F {z : V | z ∈ C} ∧
        m ∈ attachments G F {z : V | z ∈ C} ∧ w ∈ attachments G F {z : V | z ∈ C} ∧
        G.Adj u m ∧ G.Adj m w ∧ u ≠ w ∧ π u ≠ π m ∧ π w ≠ π m := by
    have hpor : π c ≠ π a ∨ π c ≠ π b := by omega
    rcases hpor with hcase | hcase
    · have hopp : OppositeWheelParity G C Y c a :=
        ⟨hca, hcC, haC, fun hs => hcase ((hπ c a hcC haC hca).mp hs)⟩
      exact ⟨c, a, b, hc, ha, hb, hkey c a hc ha hopp, hadjab, hcb, hcase, hpab.symm⟩
    · have hopp : OppositeWheelParity G C Y c b :=
        ⟨hcb, hcC, hbC, fun hs => hcase ((hπ c b hcC hbC hcb).mp hs)⟩
      exact ⟨a, b, c, ha, hb, hc, hadjab, (hkey c b hc hb hopp).symm, hca.symm, hpab, hcase⟩
  have huC : u ∈ C := huX.1; have hmC : m ∈ C := hmX.1; have hwC : w ∈ C := hwX.1
  obtain ⟨hcu, hcm⟩ := hedgeY u m huC hmC hum
    ⟨hum.ne, huC, hmC, fun hs => hpu ((hπ u m huC hmC hum.ne).mp hs)⟩
  obtain ⟨-, hcw⟩ := hedgeY m w hmC hwC hmw
    ⟨hmw.ne, hmC, hwC, fun hs => hpw ((hπ m w hmC hwC hmw.ne).mp hs).symm⟩
  have honly := attachments_subset_triple hC hn6 hπ hkey huX hmX hwX hum hmw huw hpu hpw
  obtain ⟨P, hP, hPint⟩ := exists_path_interior_in hconn
    huX.2 hwX.2
  refine Or.inr (Or.inr ⟨u, m, w, exists_rotate_prefix_triple hC hn6 huC hmC hwC hum hmw huw,
    hcu, hcm, hcw, P, hP, hPint, ?_⟩)
  intro z hz t htC ht₁ ht₂ ht₃ hadj
  rcases honly t ⟨htC, z, hPint z hz, hadj.symm⟩ with rfl | rfl | rfl
  · exact ht₁ rfl
  · exact ht₂ rfl
  · exact ht₃ rfl

/-- Let `G` be in `F₆` and `(C, Y)` a wheel with `NoLargeMinimalMixedSet G C Y`. Then every set `F`
satisfying `IsMixedAttachmentSet` satisfies one of the outcomes. -/
theorem outcome_of_noLargeMinimalMixedSet [Finite V] (hG : InF6 G) (hwheel : IsWheel G C Y)
    (hD : NoLargeMinimalMixedSet G C Y) {F : Set V} (hF : IsMixedAttachmentSet G C Y F) :
        OddWheelAttachmentOutcome G C Y F :=
  haveI := Fintype.ofFinite V
  open scoped Classical in
  outcome_of_minimal_cases hG hwheel (claimOneHolds_of_wheel hG hwheel) hD hF

end PaperLib.PerfectGraph

/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.OddWheel.Attachment.CyclicPositions
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.OddWheel.Attachment.PathConfiguration
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Construction
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.CompleteEdgeParity
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.ParityFunction
import Mathlib.Tactic.TypeStar

/-!
# The two attachment sets are not both mixed

Let `(C, Y)` be a wheel in a graph in `F₆`, and let `F` be a connected set off `C` and `Y` with no
`Y`-complete vertex, whose attachments on `C` include two vertices of opposite wheel parity and two
nonadjacent vertices. The attachment theorem for odd wheels says that then some vertex of `F`
enlarges the hub, or some vertex of `F` has a special set of rim neighbours, or a path through `F`
joins the ends of three consecutive `Y`-complete rim vertices. In the main case `F` is the interior
of a path `x₁-f₁-⋯-f_k-x₂` with `k ≥ 2`, where `x₁, x₂` are nonadjacent rim vertices of opposite
wheel parity. Let `X₁` be the set of rim attachments of `F \ {f_k}` and `X₂` that of `F \ {f₁}`.
This file proves that `X₁` and `X₂` do not both contain two vertices of opposite wheel parity. If
they did, each would be a single rim edge with `Y`-complete ends, and the path with the two edges
would form a long prism.

## Main results

* `attachment_sets_not_both_mixed`: the two sets are not both mixed
* `exists_longPrism_of_rim_triangles`: the long prism

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

attribute [local instance] Classical.propDecidable

variable {V : Type*}

/-! ### A hole has no triangle -/

/-- Three pairwise-adjacent vertices of a hole are impossible. -/
private theorem hole_no_triangle_mem {G : SimpleGraph V} {C : List V} (hC : IsHoleList G C)
    {u v w : V}
    (hu : u ∈ C) (hv : v ∈ C) (hw : w ∈ C)
    (huv : G.Adj u v) (huw : G.Adj u w) (hvw : G.Adj v w) : False := by
  have hn4 : 4 ≤ C.length := hC.1
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hu
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hv
  obtain ⟨l, hl, rfl⟩ := List.getElem_of_mem hw
  have d1 : i ≠ j := by rintro rfl; exact G.irrefl huv
  have d2 : i ≠ l := by rintro rfl; exact G.irrefl huw
  have d3 : j ≠ l := by rintro rfl; exact G.irrefl hvw
  have e1 := hole_adj_index hC hi hj huv
  have e2 := hole_adj_index hC hi hl huw
  have e3 := hole_adj_index hC hj hl hvw
  omega

/-! ### Mixed attachment sets are single rim edges -/

/-- Let `Z` be a set of rim vertices with two vertices of opposite wheel parity but no two
nonadjacent vertices. Then `Z` is a single rim edge `uv`, whose ends have opposite wheel parity.
Three pairwise adjacent vertices would form a triangle in the hole. -/
theorem eq_pair_of_hasOppositeParityPair {G : SimpleGraph V} {C : List V} {Y : Set V} (hC :
    IsHoleList G C)
    {Z : Set V} (hZC : ∀ z ∈ Z, z ∈ C)
    (hdich : ¬ (HasOppositeParityPair G C Y Z ∧ HasNonadjacentPair G Z)) (hopp :
        HasOppositeParityPair G C Y Z) :
    ∃ u v : V, u ∈ Z ∧ v ∈ Z ∧ G.Adj u v ∧ OppositeWheelParity G C Y u v ∧
      ∀ z ∈ Z, z = u ∨ z = v := by
  have hnn : ¬ HasNonadjacentPair G Z := fun hn => hdich ⟨hopp, hn⟩
  have hadjall : ∀ p ∈ Z, ∀ q ∈ Z, p ≠ q → G.Adj p q := by
    intro p hp q hq hne
    by_contra hc
    exact hnn ⟨p, hp, q, hq, hne, hc⟩
  obtain ⟨u, hu, v, hv, hopuv⟩ := hopp
  refine ⟨u, v, hu, hv, hadjall u hu v hv hopuv.1, hopuv, ?_⟩
  intro z hz
  by_contra hcon
  push Not at hcon
  exact hole_no_triangle_mem hC (hZC z hz) (hZC u hu) (hZC v hv)
    (hadjall z hz u hu hcon.1) (hadjall z hz v hv hcon.2)
    (hadjall u hu v hv hopuv.1)

/-! ### The two rim edges are disjoint -/

/-- If two rim edges `uv` and `wz` shared an end, then every pair of members of `X` of opposite
wheel parity would be adjacent, because wheel parity is two-valued and the shared end forces the
other two ends into the same class. This contradicts the existence of a nonadjacent pair in `X`
of opposite wheel parity. -/
private theorem not_share {G : SimpleGraph V} {π : V → ℕ} {X : Set V} {u v w z x₁ x₂ : V}
    (hπ2 : ∀ t : V, π t < 2)
    (hX : ∀ t ∈ X, t = u ∨ t = v ∨ t = w ∨ t = z)
    (hx₁ : x₁ ∈ X) (hx₂ : x₂ ∈ X) (hnadj : ¬ G.Adj x₁ x₂) (hπx : π x₁ ≠ π x₂)
    (huv : G.Adj u v) (hwz : G.Adj w z)
    (hπuv : π u ≠ π v) (hπwz : π w ≠ π z) : u ≠ w := by
  intro huw
  rw [← huw] at hwz hπwz hX
  have hvz : π v = π z := by
    have t1 := hπ2 u; have t2 := hπ2 v; have t3 := hπ2 z; omega
  have hall : ∀ p ∈ X, ∀ q ∈ X, π p ≠ π q → G.Adj p q := by
    intro p hp q hq hpq
    rcases hX p hp with hp' | hp' | hp' | hp' <;> rcases hX q hq with hq' | hq' | hq' | hq' <;>
      rw [hp', hq'] at hpq ⊢ <;>
      first
        | exact huv
        | exact huv.symm
        | exact hwz
        | exact hwz.symm
        | (exfalso; omega)
  exact hnadj (hall x₁ hx₁ x₂ hx₂ hπx)

/-! ### The long prism -/

/-- A cyclic position reached by walking forward from `base` at most as far as one full turn
is never equal to a position strictly before `base` (and non-zero). -/
private theorem mod_ne_of_range {n s base t : ℕ} (hb : base + t ≤ n)
    (hlow : s < base) (hs0 : 0 < s) : (base + t) % n ≠ s := by
  rcases Nat.lt_or_ge (base + t) n with hlt | hge
  · rw [Nat.mod_eq_of_lt hlt]; omega
  · have he : base + t = n := by omega
    rw [he, Nat.mod_self]; omega

/-- Adjacency between the two rim arcs `cycArc D hpos 1 γ` and
`(cycArc D hpos (γ + 1) (D.length - γ)).reverse` occurs only at the two joining rim edges. -/
private theorem rim_arcs_cross_adj {G : SimpleGraph V} {D : List V} (hD : IsHoleList G D)
    (hpos : 0 < D.length) (hn6 : 6 ≤ D.length) {γ : ℕ} (hγ1 : 2 ≤ γ) (hγ2 : γ + 2 ≤ D.length) :
    ∀ p ∈ cycArc D hpos 1 γ, ∀ q ∈ (cycArc D hpos (γ + 1) (D.length - γ)).reverse,
      G.Adj p q ↔
        (p = cyc D hpos 1 ∧ q = cyc D hpos 0) ∨
          (p = cyc D hpos γ ∧ q = cyc D hpos (γ + 1)) := by
  intro p hp q hq
  obtain ⟨s, hs, rfl⟩ := (mem_cycArc hpos).mp hp
  obtain ⟨t, ht, rfl⟩ := (mem_cycArc hpos).mp (List.mem_reverse.mp hq)
  have hslt : 1 + s < D.length := by omega
  have hBA : G.Adj (cyc D hpos 1) (cyc D hpos 0) := (cyc_adj hD hpos 1 0).mpr (Or.inr rfl)
  have hCDadj : G.Adj (cyc D hpos γ) (cyc D hpos (γ + 1)) :=
    (cyc_adj hD hpos γ (γ + 1)).mpr (Or.inl rfl)
  rcases Nat.lt_or_ge (γ + 1 + t) D.length with hlt | hge
  · constructor
    · intro hadj
      have e := cyc_adj_index hD hpos hslt hlt hadj
      have hst : 1 + s = γ ∧ γ + 1 + t = γ + 1 := by omega
      exact Or.inr ⟨by rw [hst.1], by rw [hst.2]⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exfalso
        have e1 := cyc_inj hD hpos h1
        have e2 := cyc_inj hD hpos h2
        rw [Nat.mod_eq_of_lt hslt, Nat.mod_eq_of_lt (show 1 < D.length by omega)] at e1
        rw [Nat.mod_eq_of_lt hlt, Nat.zero_mod] at e2
        omega
      · have e1 := cyc_inj hD hpos h1
        have e2 := cyc_inj hD hpos h2
        rw [Nat.mod_eq_of_lt hslt, Nat.mod_eq_of_lt (show γ < D.length by omega)] at e1
        rw [Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt (show γ + 1 < D.length by omega)] at e2
        rw [e1, e2]
        exact hCDadj
  · have he : γ + 1 + t = D.length := by omega
    have hzero : cyc D hpos (γ + 1 + t) = cyc D hpos 0 :=
      cyc_congr hpos (by rw [he, Nat.mod_self, Nat.zero_mod])
    rw [hzero]
    constructor
    · intro hadj
      have e := cyc_adj_index hD hpos hslt (show 0 < D.length by omega) hadj
      have hs1 : 1 + s = 1 := by omega
      exact Or.inl ⟨by rw [hs1], rfl⟩
    · rintro (⟨h1, _⟩ | ⟨_, h2⟩)
      · have e1 := cyc_inj hD hpos h1
        rw [Nat.mod_eq_of_lt hslt, Nat.mod_eq_of_lt (show 1 < D.length by omega)] at e1
        rw [e1]
        exact hBA
      · exact absurd h2 (cyc_ne hD hpos (by omega) (by omega) (by omega))

/-- Let `D` be a hole of length at least six, and let `S` be a path off `D` from `g₁` to `g₂`.
Suppose the only edges between `S` and `D` join `g₁` to the rim vertices at positions `0, 1`, and
`g₂` to those at positions `γ, γ + 1`, where `2 ≤ γ` and `γ + 2 ≤ |D|`. Then `G` contains a long
prism. Its paths are `S` and the two arcs of `D` between the triangles, whose lengths add up to at
least four. -/
theorem exists_longPrism_of_rim_triangles {G : SimpleGraph V} {D : List V} (hD : IsHoleList G D)
    (hpos : 0 < D.length) (hn6 : 6 ≤ D.length) {γ : ℕ} (hγ1 : 2 ≤ γ) (hγ2 : γ + 2 ≤ D.length)
    {g₁ g₂ : V} {S : List V} (hS : IsPathFrom G S g₁ g₂) (hg : g₁ ≠ g₂)
    (hSD : ∀ p ∈ S, p ∉ D)
    (hcross : ∀ p ∈ S, ∀ q ∈ D, (G.Adj p q ↔
      ((p = g₁ ∧ (q = cyc D hpos 0 ∨ q = cyc D hpos 1)) ∨
        (p = g₂ ∧ (q = cyc D hpos γ ∨ q = cyc D hpos (γ + 1)))))) :
    ∃ (α β : Fin 3 → V) (Q₁ Q₂ Q₃ : List V), IsLongPrism G α β Q₁ Q₂ Q₃ := by
  classical
  set A : V := cyc D hpos 0 with hA
  set B : V := cyc D hpos 1 with hB
  set Cc : V := cyc D hpos γ with hCc
  set Dd : V := cyc D hpos (γ + 1) with hDd
  have hg₁S : g₁ ∈ S := (isPathFrom_ends_mem hS).1
  have hg₂S : g₂ ∈ S := (isPathFrom_ends_mem hS).2
  have hg₁A : G.Adj g₁ A := (hcross g₁ hg₁S A (cyc_mem hpos 0)).mpr (Or.inl ⟨rfl, Or.inl rfl⟩)
  have hg₁B : G.Adj g₁ B := (hcross g₁ hg₁S B (cyc_mem hpos 1)).mpr (Or.inl ⟨rfl, Or.inr rfl⟩)
  have hg₂C : G.Adj g₂ Cc := (hcross g₂ hg₂S Cc (cyc_mem hpos γ)).mpr (Or.inr ⟨rfl, Or.inl rfl⟩)
  have hg₂D : G.Adj g₂ Dd :=
    (hcross g₂ hg₂S Dd (cyc_mem hpos (γ + 1))).mpr (Or.inr ⟨rfl, Or.inr rfl⟩)
  have hBA : G.Adj B A := by rw [hA, hB, cyc_adj hD hpos]; exact Or.inr rfl
  have hCDadj : G.Adj Cc Dd := by rw [hCc, hDd, cyc_adj hD hpos]; exact Or.inl rfl
  have hne : ∀ s t : ℕ, s < D.length → t < D.length → s ≠ t →
      cyc D hpos s ≠ cyc D hpos t := fun s t hs ht hst => cyc_ne hD hpos hs ht hst
  have harc1 : IsPathFrom G (cycArc D hpos 1 γ) B Cc := by
    have h := cycArc_isPathFrom hD hpos (a := 1) (L := γ) (by omega) (by omega)
    have hidx : (1 : ℕ) + γ - 1 = γ := by omega
    rw [hidx] at h; exact h
  have harc2' : IsPathFrom G (cycArc D hpos (γ + 1) (D.length - γ)).reverse A Dd := by
    have h := cycArc_isPathFrom hD hpos (a := γ + 1) (L := D.length - γ) (by omega) (by omega)
    have hidx : γ + 1 + (D.length - γ) - 1 = D.length := by omega
    have hcycn : cyc D hpos D.length = A :=
      cyc_congr hpos (by rw [Nat.mod_self, Nat.zero_mod])
    rw [hidx, hcycn] at h
    exact isPathFrom_reverse h
  have h1ne : ∀ t, t < γ → cyc D hpos (1 + t) ≠ A ∧ cyc D hpos (1 + t) ≠ Dd :=
    fun t ht => ⟨hne (1 + t) 0 (by omega) (by omega) (by omega),
      hne (1 + t) (γ + 1) (by omega) (by omega) (by omega)⟩
  have h2ne : ∀ t, t < D.length - γ → cyc D hpos (γ + 1 + t) ≠ B ∧ cyc D hpos (γ + 1 + t) ≠ Cc := by
    intro t ht
    refine ⟨fun he => ?_, fun he => ?_⟩
    · have hmod := cyc_inj hD hpos (he.trans hB)
      rw [Nat.mod_eq_of_lt (show 1 < D.length by omega)] at hmod
      exact mod_ne_of_range (by omega) (by omega) (by omega) hmod
    · have hmod := cyc_inj hD hpos (he.trans hCc)
      rw [Nat.mod_eq_of_lt (show γ < D.length by omega)] at hmod
      exact mod_ne_of_range (by omega) (by omega) (by omega) hmod
  refine exists_isLongPrism_of_data (a0 := g₁) (a1 := B) (a2 := A) (b0 := g₂) (b1 := Cc) (b2 := Dd)
    hg₁B hg₁A hBA hg₂C hg₂D hCDadj hg
    (fun he => hSD g₁ hg₁S (he ▸ cyc_mem hpos γ))
    (fun he => hSD g₁ hg₁S (he ▸ cyc_mem hpos (γ + 1)))
    (fun he => hSD g₂ hg₂S (he ▸ cyc_mem hpos 1))
    (hne 1 γ (by omega) (by omega) (by omega))
    (hne 1 (γ + 1) (by omega) (by omega) (by omega))
    (fun he => hSD g₂ hg₂S (he ▸ cyc_mem hpos 0))
    (hne 0 γ (by omega) (by omega) (by omega))
    (hne 0 (γ + 1) (by omega) (by omega) (by omega))
    hS harc1 harc2' ?_ ?_ (rim_arcs_cross_adj hD hpos hn6 hγ1 hγ2) ?_
  · intro p hp q hq
    obtain ⟨t, ht, rfl⟩ := (mem_cycArc hpos).mp hq
    obtain ⟨hnA, hnD⟩ := h1ne t ht
    rw [hcross p hp _ (cyc_mem hpos _)]
    constructor
    · rintro (⟨rfl, hq | hq⟩ | ⟨rfl, hq | hq⟩)
      · exact absurd hq hnA
      · exact Or.inl ⟨rfl, hq⟩
      · exact Or.inr ⟨rfl, hq⟩
      · exact absurd hq hnD
    · rintro (⟨rfl, hq⟩ | ⟨rfl, hq⟩)
      · exact Or.inl ⟨rfl, Or.inr hq⟩
      · exact Or.inr ⟨rfl, Or.inl hq⟩
  · intro p hp q hq
    obtain ⟨t, ht, rfl⟩ := (mem_cycArc hpos).mp (List.mem_reverse.mp hq)
    obtain ⟨hnB, hnC⟩ := h2ne t ht
    rw [hcross p hp _ (cyc_mem hpos _)]
    constructor
    · rintro (⟨rfl, hq | hq⟩ | ⟨rfl, hq | hq⟩)
      · exact Or.inl ⟨rfl, hq⟩
      · exact absurd hq hnB
      · exact absurd hq hnC
      · exact Or.inr ⟨rfl, hq⟩
    · rintro (⟨rfl, hq⟩ | ⟨rfl, hq⟩)
      · exact Or.inl ⟨rfl, Or.inl hq⟩
      · exact Or.inr ⟨rfl, Or.inr hq⟩
  · have hl1 : pathLength (cycArc D hpos 1 γ) = γ - 1 := by rw [pathLength.eq_1, cycArc_length]
    have hl2 : pathLength (cycArc D hpos (γ + 1) (D.length - γ)).reverse = D.length - γ - 1 := by
      rw [pathLength_reverse, pathLength.eq_1, cycArc_length]
    rcases Nat.lt_or_ge γ 3 with h | h
    · exact Or.inr (Or.inr (by rw [hl2]; omega))
    · exact Or.inr (Or.inl (by rw [hl1]; omega))

/-! ### The two attachment sets are not both mixed -/

/-- Reorient the rim at `a, b` and derive a long-prism contradiction from disjoint attachment edges
`ab` (attached only to `f₁`) and `cd` (attached only to `fk`). -/
private theorem false_of_disjoint_attachment_edges {G : SimpleGraph V} {C : List V}
    {Y F : Set V} {P : List V} {x₁ x₂ f₁ fk a b c d : V}
    (h : AttachmentPathConfig G C Y F P x₁ x₂ f₁ fk)
    (haC : a ∈ C) (hbC : b ∈ C) (hcC : c ∈ C) (hdC : d ∈ C)
    (hab : G.Adj a b) (hcd : G.Adj c d)
    (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d)
    (hadjf₁ : ∀ u : V, (u = a ∨ u = b) → G.Adj u f₁)
    (hadjfk : ∀ u : V, (u = c ∨ u = d) → G.Adj u fk)
    (hFC : ∀ w ∈ C, ∀ g ∈ F, G.Adj w g →
      ((g = f₁ ∧ (w = a ∨ w = b)) ∨ (g = fk ∧ (w = c ∨ w = d)))) : False := by
  have hl := h.four_le_length
  have hC : IsHoleList G C := h.isWheel.isHoleList
  have hn6 : 6 ≤ C.length := h.isWheel.six_le_holeLength
  have hSpath : IsPathFrom G ((P.drop 1).take (P.length - 2 - 1 + 1)) f₁ fk := by
    have hsl := isPathFrom_slice h.isPathFrom.1
      (show (1 : ℕ) < P.length - 2 by omega) (show P.length - 2 < P.length by omega)
    rw [AttachmentPathConfig.getElem_one h, AttachmentPathConfig.getElem_length_sub_two h] at hsl
    exact hsl
  have hSF : ∀ p ∈ (P.drop 1).take (P.length - 2 - 1 + 1), p ∈ F := by
    intro p hp
    obtain ⟨k, hk, h1, h2, rfl⟩ :=
      (mem_slice_iff P (show (1 : ℕ) ≤ P.length - 2 by omega)
        (show P.length - 2 < P.length by omega)).mp hp
    rw [h.eq_interior]
    exact getElem_mem_interior h.isPathFrom.1 hk (by omega) (by omega)
  obtain ⟨D, hD, hDlen, hDmem, hpos, hone, hD0, hD1⟩ := exists_reorient hC haC hbC hab
  have hcyc0 : cyc D hpos 0 = a := by rw [cyc_eq hpos hpos]; exact hD0
  have hcyc1 : cyc D hpos 1 = b := by rw [cyc_eq hpos hone]; exact hD1
  have hn6D : 6 ≤ D.length := by omega
  obtain ⟨sc, hsc, hscc⟩ := cyc_surj hpos ((hDmem c).mpr hcC)
  obtain ⟨sd, hsd, hsdd⟩ := cyc_surj hpos ((hDmem d).mpr hdC)
  have hsc0 : sc ≠ 0 := fun he => hac (by rw [← hscc, he, hcyc0])
  have hsc1 : sc ≠ 1 := fun he => hbc (by rw [← hscc, he, hcyc1])
  have hsd0 : sd ≠ 0 := fun he => had (by rw [← hsdd, he, hcyc0])
  have hsd1 : sd ≠ 1 := fun he => hbd (by rw [← hsdd, he, hcyc1])
  have hidx := cyc_adj_index hD hpos hsc hsd (by rw [hscc, hsdd]; exact hcd)
  have ⟨⟨_, hnoLong, _⟩, _⟩ := h.inF6
  have hkey : ∀ (u w : V) (su sw : ℕ), su < D.length → sw < D.length →
      cyc D hpos su = u → cyc D hpos sw = w → sw = su + 1 → 2 ≤ su → su + 2 ≤ D.length →
      (u = c ∨ u = d) → (w = c ∨ w = d) → u ≠ w → False := by
    intro u w su sw _ _ hcu hcw hsucc hsu2 hsu2' huc hwc hne
    refine hnoLong (exists_longPrism_of_rim_triangles hD hpos hn6D hsu2 hsu2' hSpath
      (AttachmentPathConfig.first_ne_last h)
      (fun p hp hpD => h.notMem_C p (hSF p hp) ((hDmem p).mp hpD)) ?_)
    intro p hp q hqD
    have hpF : p ∈ F := hSF p hp
    have hqC : q ∈ C := (hDmem q).mp hqD
    have hcsu : cyc D hpos (su + 1) = w := hsucc ▸ hcw
    rw [hcyc0, hcyc1, hcu, hcsu]
    constructor
    · intro hadj
      rcases hFC q hqC p hpF hadj.symm with ⟨hg, hw⟩ | ⟨hg, hw⟩
      · exact Or.inl ⟨hg, hw⟩
      · refine Or.inr ⟨hg, ?_⟩
        rcases hw with hw' | hw' <;> rcases huc with hu' | hu' <;> rcases hwc with hw2 | hw2
        exacts [absurd (hu'.trans hw2.symm) hne, Or.inl (hw'.trans hu'.symm),
          Or.inr (hw'.trans hw2.symm), absurd (hu'.trans hw2.symm) hne,
          absurd (hu'.trans hw2.symm) hne, Or.inr (hw'.trans hw2.symm),
          Or.inl (hw'.trans hu'.symm), absurd (hu'.trans hw2.symm) hne]
    · rintro (⟨rfl, hq | hq⟩ | ⟨rfl, hq | hq⟩)
      · exact (hadjf₁ q (Or.inl hq)).symm
      · exact (hadjf₁ q (Or.inr hq)).symm
      · rcases huc with rfl | rfl
        exacts [(hadjfk q (Or.inl hq)).symm, (hadjfk q (Or.inr hq)).symm]
      · rcases hwc with rfl | rfl
        exacts [(hadjfk q (Or.inl hq)).symm, (hadjfk q (Or.inr hq)).symm]
  rcases hidx with e | e | ⟨e1, _⟩ | ⟨e1, _⟩
  · exact hkey c d sc sd hsc hsd hscc hsdd e (by omega) (by omega) (Or.inl rfl) (Or.inr rfl) hcd.ne
  · exact hkey d c sd sc hsd hsc hsdd hscc e (by omega) (by omega) (Or.inr rfl) (Or.inl rfl)
      hcd.ne.symm
  · exact hsc0 e1
  · exact hsd0 e1

/-- Every graph satisfies `AttachmentSetsNotBothMixed`. -/
theorem attachment_sets_not_both_mixed [Finite V] (G : SimpleGraph V) :
    AttachmentSetsNotBothMixed G := by
  classical
  rintro C Y F P x₁ x₂ f₁ fk h ⟨ho₁, ho₂⟩
  have hC : IsHoleList G C := h.isWheel.isHoleList
  have ⟨⟨⟨⟨hBerge, _⟩, _⟩, _⟩, _⟩ := h.inF6
  have heven : Even (cycCount G Y C C.length) := even_cycCount_of_wheel hBerge h.isWheel
  obtain ⟨π, hπ2, hπ⟩ := exists_parity_function hC heven
  obtain ⟨a, b, haZ, hbZ, hab, hopab, hZ₁⟩ :=
    eq_pair_of_hasOppositeParityPair (Z := rimAttachments G C (F \ {fk}))
      hC (fun z hz => hz.1) h.not_hasOppositeParityPair_and_hasNonadjacentPair₁ ho₁
  obtain ⟨c, d, hcZ, hdZ, hcd, hopcd, hZ₂⟩ :=
    eq_pair_of_hasOppositeParityPair (Z := rimAttachments G C (F \ {f₁}))
      hC (fun z hz => hz.1) h.not_hasOppositeParityPair_and_hasNonadjacentPair₂ ho₂
  obtain ⟨habne, haC, hbC, habns⟩ := hopab
  obtain ⟨hcdne, hcC, hdC, hcdns⟩ := hopcd
  obtain ⟨hxne, hx₁C, hx₂C, hxns⟩ := h.oppositeWheelParity
  have hπab : π a ≠ π b := fun he => habns ((hπ a b haC hbC habne).mpr he)
  have hπcd : π c ≠ π d := fun he => hcdns ((hπ c d hcC hdC hcdne).mpr he)
  have hπx : π x₁ ≠ π x₂ := fun he => hxns ((hπ x₁ x₂ hx₁C hx₂C hxne).mpr he)
  have hX : ∀ t ∈ rimAttachments G C F, t = a ∨ t = b ∨ t = c ∨ t = d := by
    intro t ht
    rcases (h.rimAttachments_eq_union ▸ ht :
        t ∈ rimAttachments G C (F \ {fk}) ∪ rimAttachments G C (F \ {f₁})) with ht' | ht'
    · rcases hZ₁ t ht' with h' | h'
      · exact Or.inl h'
      · exact Or.inr (Or.inl h')
    · rcases hZ₂ t ht' with h' | h'
      · exact Or.inr (Or.inr (Or.inl h'))
      · exact Or.inr (Or.inr (Or.inr h'))
  have hXbadc : ∀ t ∈ rimAttachments G C F, t = a ∨ t = b ∨ t = d ∨ t = c :=
    fun t ht => by rcases hX t ht with h' | h' | h' | h' <;> tauto
  have hXba : ∀ t ∈ rimAttachments G C F, t = b ∨ t = a ∨ t = c ∨ t = d :=
    fun t ht => by rcases hX t ht with h' | h' | h' | h' <;> tauto
  have hXbadc' : ∀ t ∈ rimAttachments G C F, t = b ∨ t = a ∨ t = d ∨ t = c :=
    fun t ht => by rcases hX t ht with h' | h' | h' | h' <;> tauto
  have hx₁ := h.x₁_mem_rimAttachments
  have hx₂ := h.x₂_mem_rimAttachments
  have hac : a ≠ c := not_share hπ2 hX hx₁ hx₂ h.not_adj hπx hab hcd hπab hπcd
  have had : a ≠ d := not_share hπ2 hXbadc hx₁ hx₂ h.not_adj hπx hab hcd.symm hπab hπcd.symm
  have hbc : b ≠ c := not_share hπ2 hXba hx₁ hx₂ h.not_adj hπx hab.symm hcd hπab.symm hπcd
  have hbd : b ≠ d :=
    not_share hπ2 hXbadc' hx₁ hx₂ h.not_adj hπx hab.symm hcd.symm hπab.symm hπcd.symm
  -- Edges between `F` and `{a, b}` use only `f₁`, and edges between `F` and `{c, d}` use only `fk`.
  have honly₁ : ∀ u : V, (u = a ∨ u = b) → ∀ g ∈ F, G.Adj u g → g = f₁ := by
    intro u hu g hg hadj
    by_contra hgf
    have huC : u ∈ C := by rcases hu with rfl | rfl; exacts [haC, hbC]
    have hu₂ : u ∈ rimAttachments G C (F \ {f₁}) := ⟨huC, g, ⟨hg, hgf⟩, hadj⟩
    rcases hu with rfl | rfl <;> rcases hZ₂ u hu₂ with h' | h'
    exacts [hac h', had h', hbc h', hbd h']
  have honly₂ : ∀ u : V, (u = c ∨ u = d) → ∀ g ∈ F, G.Adj u g → g = fk := by
    intro u hu g hg hadj
    by_contra hgf
    have huC : u ∈ C := by rcases hu with rfl | rfl; exacts [hcC, hdC]
    have hu₁ : u ∈ rimAttachments G C (F \ {fk}) := ⟨huC, g, ⟨hg, hgf⟩, hadj⟩
    rcases hu with rfl | rfl <;> rcases hZ₁ u hu₁ with h' | h'
    exacts [hac h'.symm, hbc h'.symm, had h'.symm, hbd h'.symm]
  have hadjf₁ : ∀ u : V, (u = a ∨ u = b) → G.Adj u f₁ := by
    intro u hu
    have hu₁ : u ∈ rimAttachments G C (F \ {fk}) := by rcases hu with rfl | rfl; exacts [haZ, hbZ]
    obtain ⟨-, g, hg, hadj⟩ := hu₁
    rwa [← honly₁ u hu g hg.1 hadj]
  have hadjfk : ∀ u : V, (u = c ∨ u = d) → G.Adj u fk := by
    intro u hu
    have hu₂ : u ∈ rimAttachments G C (F \ {f₁}) := by rcases hu with rfl | rfl; exacts [hcZ, hdZ]
    obtain ⟨-, g, hg, hadj⟩ := hu₂
    rwa [← honly₂ u hu g hg.1 hadj]
  have hFC : ∀ w ∈ C, ∀ g ∈ F, G.Adj w g →
      ((g = f₁ ∧ (w = a ∨ w = b)) ∨ (g = fk ∧ (w = c ∨ w = d))) := by
    intro w hwC g hg hadj
    rcases hX w ⟨hwC, g, hg, hadj⟩ with h' | h' | h' | h'
    · exact Or.inl ⟨honly₁ w (Or.inl h') g hg hadj, Or.inl h'⟩
    · exact Or.inl ⟨honly₁ w (Or.inr h') g hg hadj, Or.inr h'⟩
    · exact Or.inr ⟨honly₂ w (Or.inl h') g hg hadj, Or.inl h'⟩
    · exact Or.inr ⟨honly₂ w (Or.inr h') g hg hadj, Or.inr h'⟩
  exact false_of_disjoint_attachment_edges h haC hbC hcC hdC hab hcd hac had hbc hbd
    hadjf₁ hadjfk hFC

end PaperLib.PerfectGraph

/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Decomposition.Classes.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Decomposition.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.OptimalWheel.FewestCompleteEdges
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.OptimalWheel.KiteTail
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Hole
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.OptimalWheel.FourCompleteEdges
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.OptimalWheel.NoWheel.CompleteEdgeLayout
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.OptimalWheel.NoWheel.FourCompleteEdges
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.ParityFunction
import Mathlib.Tactic.TypeStar

/-!
# The two triples of complete vertices

Since the optimal wheel is not odd, its four `Y`-complete rim edges are `x₀z`, `zx₁`, `c₁c₂` and
`c₂c₃` for rim vertices in this order. These six vertices are distinct, except that possibly `x₁ =
c₁` or `c₃ = x₀`. This file reads off that configuration from the positions found earlier.

## Main results

* `exists_two_complete_triples`: the configuration

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*}

/-- Every `Y`-complete edge of `C` is one of the four edges of the two consecutive triples. -/
private theorem two_triples_edges_exhaustive {G : SimpleGraph V} {C : List V} {Y : Set V}
    (hC : IsHoleList G C) (hn6 : 6 ≤ C.length) {k d : ℕ}
    (hlay : ∀ i < C.length, CycEdge G Y C (k + i) ↔ i = 0 ∨ i = 1 ∨ i = d ∨ i = d + 1)
    {x₀ z x₁ c₁ c₂ c₃ : V}
    (hx₀' : x₀ = C[(k + 0) % C.length]'(Nat.mod_lt _ (by omega)))
    (hz' : z = C[(k + 1) % C.length]'(Nat.mod_lt _ (by omega)))
    (hx₁' : x₁ = C[(k + 2) % C.length]'(Nat.mod_lt _ (by omega)))
    (hc₁' : c₁ = C[(k + d) % C.length]'(Nat.mod_lt _ (by omega)))
    (hc₂' : c₂ = C[(k + (d + 1)) % C.length]'(Nat.mod_lt _ (by omega)))
    (hc₃' : c₃ = C[(k + (d + 2)) % C.length]'(Nat.mod_lt _ (by omega))) :
    ∀ u v : V, u ∈ C → v ∈ C → EdgeComplete G Y u v →
      ({u, v} : Set V) = {x₀, z} ∨ ({u, v} : Set V) = {z, x₁} ∨
      ({u, v} : Set V) = {c₁, c₂} ∨ ({u, v} : Set V) = {c₂, c₃} := by
  have hn : 0 < C.length := by omega
  have gidx : ∀ (a b : ℕ) (ha : a < C.length) (hb : b < C.length), a = b →
      C[a]'ha = C[b]'hb := fun _ _ _ _ h => by subst h; rfl
  intro u v huC hvC hEuv
  obtain ⟨m, hmlt, hme, hmv⟩ := exists_pos_of_yEdge hC huC hvC hEuv
  obtain ⟨t, htlt, hteq⟩ := exists_offset_mod_eq hn k m
  have hcet : CycEdge G Y C (k + t) := (cycEdge_congr hteq).mpr hme
  have hpu : C[m % C.length]'(Nat.mod_lt _ hn) =
      C[(k + t) % C.length]'(Nat.mod_lt _ hn) := gidx _ _ _ _ hteq.symm
  have hpv : C[(m + 1) % C.length]'(Nat.mod_lt _ hn) =
      C[(k + (t + 1)) % C.length]'(Nat.mod_lt _ hn) := by
    refine gidx _ _ (Nat.mod_lt _ hn) (Nat.mod_lt _ hn) ?_
    have e : (k + (t + 1)) % C.length = (m + 1) % C.length := by
      conv_lhs => rw [show k + (t + 1) = (k + t) + 1 from by omega]
      rw [← Nat.mod_add_mod (k + t) C.length 1, hteq, Nat.mod_add_mod]
    exact e.symm
  have hu' : u = C[(k + t) % C.length]'(Nat.mod_lt _ hn) ∧
      v = C[(k + (t + 1)) % C.length]'(Nat.mod_lt _ hn) ∨
      v = C[(k + t) % C.length]'(Nat.mod_lt _ hn) ∧
      u = C[(k + (t + 1)) % C.length]'(Nat.mod_lt _ hn) := by
    rcases hmv with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;>
      rw [List.getElem?_eq_getElem (Nat.mod_lt _ hn)] at e1 e2
    · exact Or.inl ⟨by rw [← Option.some_inj.mp e1, hpu], by rw [← Option.some_inj.mp e2, hpv]⟩
    · exact Or.inr ⟨by rw [← Option.some_inj.mp e1, hpu], by rw [← Option.some_inj.mp e2, hpv]⟩
  have hpair : ({u, v} : Set V) = {C[(k + t) % C.length]'(Nat.mod_lt _ hn),
      C[(k + (t + 1)) % C.length]'(Nat.mod_lt _ hn)} :=
    hu'.elim (fun ⟨h1, h2⟩ => by rw [h1, h2])
      (fun ⟨h1, h2⟩ => by rw [h1, h2]; exact Set.pair_comm _ _)
  rcases (hlay t htlt).mp hcet with rfl | rfl | rfl | rfl
  · left; rw [hpair, hx₀', hz']
  · right; left; rw [hpair, hz', hx₁']
  · right; right; left; rw [hpair, hc₁', hc₂']
  · right; right; right; rw [hpair, hc₂', hc₃']

/-- Pairwise distinctness of the six vertices of the two triples and existence of a `Y`-complete
edge avoiding `{x₀, z, x₁}`. -/
private theorem two_triples_distinct_and_edge {G : SimpleGraph V} {C : List V} {Y : Set V}
    (hC : IsHoleList G C) (hn6 : 6 ≤ C.length) {k d : ℕ} (hd2 : 2 ≤ d) (hdn : d + 2 ≤ C.length)
    {x₀ z x₁ c₁ c₂ c₃ : V} (hc₁C : c₁ ∈ C) (hc₂C : c₂ ∈ C) (hc₃C : c₃ ∈ C)
    (hE2 : EdgeComplete G Y c₁ c₂) (hE3 : EdgeComplete G Y c₂ c₃)
    (hx₀' : x₀ = C[(k + 0) % C.length]'(Nat.mod_lt _ (by omega)))
    (hz' : z = C[(k + 1) % C.length]'(Nat.mod_lt _ (by omega)))
    (hx₁' : x₁ = C[(k + 2) % C.length]'(Nat.mod_lt _ (by omega)))
    (hc₁' : c₁ = C[(k + d) % C.length]'(Nat.mod_lt _ (by omega)))
    (hc₂' : c₂ = C[(k + (d + 1)) % C.length]'(Nat.mod_lt _ (by omega)))
    (hc₃' : c₃ = C[(k + (d + 2)) % C.length]'(Nat.mod_lt _ (by omega))) :
    (x₁ = c₁ ↔ d = 2) ∧ (c₃ = x₀ ↔ d + 2 = C.length) ∧
      (x₀ ≠ z ∧ x₀ ≠ x₁ ∧ x₀ ≠ c₁ ∧ x₀ ≠ c₂ ∧ z ≠ x₁ ∧ z ≠ c₁ ∧ z ≠ c₂ ∧ z ≠ c₃ ∧
        x₁ ≠ c₂ ∧ x₁ ≠ c₃ ∧ c₁ ≠ c₂ ∧ c₁ ≠ c₃ ∧ c₂ ≠ c₃) ∧
      (∃ u v : V, u ∈ C ∧ v ∈ C ∧ (u ≠ x₀ ∧ u ≠ z ∧ u ≠ x₁) ∧
        (v ≠ x₀ ∧ v ≠ z ∧ v ≠ x₁) ∧ EdgeComplete G Y u v) := by
  have hn : 0 < C.length := by omega
  have gidx : ∀ (a b : ℕ) (ha : a < C.length) (hb : b < C.length), a = b →
      C[a]'ha = C[b]'hb := fun _ _ _ _ h => by subst h; rfl
  have hne : ∀ s t : ℕ, s % C.length ≠ t % C.length →
      C[(k + s) % C.length]'(Nat.mod_lt _ hn) ≠ C[(k + t) % C.length]'(Nat.mod_lt _ hn) :=
    fun _ _ hst => hole_ne_of_ne_index hC _ _ fun h => hst (Nat.ModEq.add_left_cancel' k h)
  have key : ∀ s t : ℕ, s < C.length → t < C.length → s ≠ t →
      C[(k + s) % C.length]'(Nat.mod_lt _ hn) ≠ C[(k + t) % C.length]'(Nat.mod_lt _ hn) :=
    fun s t hs ht hst => hne s t (by rw [Nat.mod_eq_of_lt hs, Nat.mod_eq_of_lt ht]; exact hst)
  have hd3mod : (d + 2) % C.length = 0 ∨ ((d + 2) % C.length = d + 2 ∧ d + 2 < C.length) := by
    rcases Nat.lt_or_ge (d + 2) C.length with h | h
    · exact Or.inr ⟨Nat.mod_eq_of_lt h, h⟩
    · exact Or.inl (by rw [show d + 2 = C.length by omega]; exact Nat.mod_self _)
  have hc₃'' : c₃ = C[(k + ((d + 2) % C.length)) % C.length]'(Nat.mod_lt _ hn) := by
    rw [hc₃']; exact gidx _ _ _ _ (by rw [Nat.add_mod_mod])
  have hd3lt : (d + 2) % C.length < C.length := Nat.mod_lt _ hn
  have hd3ne : (d + 2) % C.length ≠ 1 ∧ (d + 2) % C.length ≠ 2 ∧
      (d + 2) % C.length ≠ d ∧ (d + 2) % C.length ≠ d + 1 := by
    rcases hd3mod with hm | ⟨hm, hmlt⟩ <;> rw [hm] <;> omega
  refine ⟨⟨fun h => by
        by_contra hc
        exact key 2 d (by omega) (by omega) (by omega) (by rw [← hx₁', ← hc₁']; exact h),
      fun h => by rw [hx₁', hc₁', h]⟩,
    ⟨fun h => by
        rcases hd3mod with hm | ⟨hm, hmlt⟩
        · rcases Nat.lt_or_ge (d + 2) C.length with hlt2 | hge2
          · rw [Nat.mod_eq_of_lt hlt2] at hm; omega
          · omega
        · exact absurd (by rw [← hc₃', ← hx₀']; exact h)
            (hne (d + 2) 0 (by rw [hm, Nat.mod_eq_of_lt (by omega)]; omega)),
      fun h => by
        rw [hc₃', hx₀']
        exact gidx _ _ _ _
          (by rw [show k + (d + 2) = (k + 0) + C.length from by omega, Nat.add_mod_right])⟩,
    ⟨by rw [hx₀', hz']; exact key 0 1 (by omega) (by omega) (by omega),
     by rw [hx₀', hx₁']; exact key 0 2 (by omega) (by omega) (by omega),
     by rw [hx₀', hc₁']; exact key 0 d (by omega) (by omega) (by omega),
     by rw [hx₀', hc₂']; exact key 0 (d + 1) (by omega) (by omega) (by omega),
     by rw [hz', hx₁']; exact key 1 2 (by omega) (by omega) (by omega),
     by rw [hz', hc₁']; exact key 1 d (by omega) (by omega) (by omega),
     by rw [hz', hc₂']; exact key 1 (d + 1) (by omega) (by omega) (by omega),
     by rw [hz', hc₃'']; exact key 1 _ (by omega) hd3lt (by omega),
     by rw [hx₁', hc₂']; exact key 2 (d + 1) (by omega) (by omega) (by omega),
     by rw [hx₁', hc₃'']; exact key 2 _ (by omega) hd3lt (by omega),
     by rw [hc₁', hc₂']; exact key d (d + 1) (by omega) (by omega) (by omega),
     by rw [hc₁', hc₃'']; exact key d _ (by omega) hd3lt (by omega),
     by rw [hc₂', hc₃'']; exact key (d + 1) _ (by omega) hd3lt (by omega)⟩, ?_⟩
  rcases Nat.lt_or_ge 2 d with hd | hd
  · exact ⟨c₁, c₂, hc₁C, hc₂C,
      ⟨by rw [hc₁', hx₀']; exact key d 0 (by omega) (by omega) (by omega),
       by rw [hc₁', hz']; exact key d 1 (by omega) (by omega) (by omega),
       by rw [hc₁', hx₁']; exact key d 2 (by omega) (by omega) (by omega)⟩,
      ⟨by rw [hc₂', hx₀']; exact key (d + 1) 0 (by omega) (by omega) (by omega),
       by rw [hc₂', hz']; exact key (d + 1) 1 (by omega) (by omega) (by omega),
       by rw [hc₂', hx₁']; exact key (d + 1) 2 (by omega) (by omega) (by omega)⟩, hE2⟩
  · exact ⟨c₂, c₃, hc₂C, hc₃C,
      ⟨by rw [hc₂', hx₀']; exact key (d + 1) 0 (by omega) (by omega) (by omega),
       by rw [hc₂', hz']; exact key (d + 1) 1 (by omega) (by omega) (by omega),
       by rw [hc₂', hx₁']; exact key (d + 1) 2 (by omega) (by omega) (by omega)⟩,
      ⟨by rw [hc₃', hx₀']; exact key (d + 2) 0 (by omega) (by omega) (by omega),
       by rw [hc₃', hz']; exact key (d + 2) 1 (by omega) (by omega) (by omega),
       by rw [hc₃', hx₁']; exact key (d + 2) 2 (by omega) (by omega) (by omega)⟩, hE3⟩

/-- Let `G` be in `F₈` with no balanced skew partition, and let `(C, Y)` be an optimal wheel with as
few `Y`-complete rim edges as possible among wheels with hub `Y`. Then there are rim vertices `x₀,
z, x₁, c₁, c₂, c₃` in this order, all `Y`-complete, such that the `Y`-complete rim edges are exactly
`x₀z`, `zx₁`, `c₁c₂` and `c₂c₃`. They are distinct except that possibly `x₁ = c₁` or `c₃ = x₀`. Also
`x₀, x₁` are the rim neighbours of `z`, `c₁, c₃` are the rim neighbours of `c₂`, and some
`Y`-complete rim edge avoids `x₀, z, x₁`. -/
theorem exists_two_complete_triples [Finite V] (G : SimpleGraph V) (hG : InF8 G)
    (hbsp : ¬ AdmitsBalancedSkewPartition G)
    (C : List V) (Y : Set V) (hopt : OptimalWheel G C Y)
    (hmin : ∀ C' : List V, IsWheel G C' Y → yEdgeCount G Y C ≤ yEdgeCount G Y C') :
    ∃ (x₀ z x₁ c₁ c₂ c₃ : V) (k d : ℕ),
      2 ≤ d ∧ d + 2 ≤ C.length ∧
      [x₀, z, x₁] <+: C.rotate k ∧
      [c₁, c₂, c₃] <+: C.rotate (k + d) ∧
      (x₀ ∈ C ∧ z ∈ C ∧ x₁ ∈ C ∧ c₁ ∈ C ∧ c₂ ∈ C ∧ c₃ ∈ C) ∧
      (VertexComplete G x₀ Y ∧ VertexComplete G z Y ∧ VertexComplete G x₁ Y ∧
        VertexComplete G c₁ Y ∧ VertexComplete G c₂ Y ∧ VertexComplete G c₃ Y) ∧
      IsRimNeighbours G C z x₀ x₁ ∧
      IsRimNeighbours G C c₂ c₁ c₃ ∧
      (x₁ = c₁ ↔ d = 2) ∧ (c₃ = x₀ ↔ d + 2 = C.length) ∧
      (x₀ ≠ z ∧ x₀ ≠ x₁ ∧ x₀ ≠ c₁ ∧ x₀ ≠ c₂ ∧ z ≠ x₁ ∧ z ≠ c₁ ∧ z ≠ c₂ ∧ z ≠ c₃ ∧
        x₁ ≠ c₂ ∧ x₁ ≠ c₃ ∧ c₁ ≠ c₂ ∧ c₁ ≠ c₃ ∧ c₂ ≠ c₃) ∧
      (∃ u v : V, u ∈ C ∧ v ∈ C ∧ (u ≠ x₀ ∧ u ≠ z ∧ u ≠ x₁) ∧
        (v ≠ x₀ ∧ v ≠ z ∧ v ≠ x₁) ∧ EdgeComplete G Y u v) ∧
      (∀ u v : V, u ∈ C → v ∈ C → EdgeComplete G Y u v →
        ({u, v} : Set V) = {x₀, z} ∨ ({u, v} : Set V) = {z, x₁} ∨
        ({u, v} : Set V) = {c₁, c₂} ∨ ({u, v} : Set V) = {c₂, c₃}) := by
  classical
  have hw : IsWheel G C Y := hopt.1
  have hC : IsHoleList G C := hw.isHoleList
  have hn6 : 6 ≤ C.length := hw.six_le_holeLength
  have hn : 0 < C.length := by omega
  have ⟨⟨_, hnoOdd, _⟩, _⟩ := hG
  have hno : ¬ IsOddWheel G C Y := fun h => hnoOdd ⟨C, Y, h⟩
  have h4 : yEdgeCount G Y C = 4 := exactly_four_yEdges G hG hbsp C Y hopt hmin
  obtain ⟨k, d, hd2, hdn, hlay⟩ := exists_yEdge_layout hC hn6 hw hno h4
  have gidx : ∀ (a b : ℕ) (ha : a < C.length) (hb : b < C.length), a = b →
      C[a]'ha = C[b]'hb := fun _ _ _ _ h => by subst h; rfl
  have hlenrot : ∀ q : ℕ, (C.rotate q).length = C.length := fun q => List.length_rotate C q
  have hget : ∀ (q i : ℕ) (hi : i < (C.rotate q).length),
      (C.rotate q)[i]'hi = C[(q + i) % C.length]'(Nat.mod_lt _ hn) := fun q i hi => by
    rw [getElem_rotate_eq hn hi]; exact gidx _ _ _ _ (congrArg (· % C.length) (by omega))
  have hcons : ∀ L : List V, 3 ≤ L.length →
      ∃ (a b c : V) (r : List V), L = a :: b :: c :: r := fun L hL => by
    match L with
    | [] | [_] | [_, _] => simp at hL
    | a :: b :: c :: r => exact ⟨a, b, c, r, rfl⟩
  have hread : ∀ (q : ℕ) (a b c : V) (r : List V), C.rotate q = a :: b :: c :: r →
      a = C[(q + 0) % C.length]'(Nat.mod_lt _ hn) ∧
      b = C[(q + 1) % C.length]'(Nat.mod_lt _ hn) ∧
      c = C[(q + 2) % C.length]'(Nat.mod_lt _ hn) := fun q a b c r hrq => by
    have h0 : 0 < (C.rotate q).length := by rw [hlenrot]; omega
    have h1 : 1 < (C.rotate q).length := by rw [hlenrot]; omega
    have h2 : 2 < (C.rotate q).length := by rw [hlenrot]; omega
    have e0 : (C.rotate q)[0]? = some a := by rw [hrq]; rfl
    have e1 : (C.rotate q)[1]? = some b := by rw [hrq]; rfl
    have e2 : (C.rotate q)[2]? = some c := by rw [hrq]; rfl
    rw [List.getElem?_eq_getElem h0] at e0
    rw [List.getElem?_eq_getElem h1] at e1
    rw [List.getElem?_eq_getElem h2] at e2
    exact ⟨by rw [← Option.some_inj.mp e0, hget q 0 h0],
      by rw [← Option.some_inj.mp e1, hget q 1 h1],
      by rw [← Option.some_inj.mp e2, hget q 2 h2]⟩
  obtain ⟨x₀, z, x₁, r₁, hr₁⟩ := hcons (C.rotate k) (by rw [hlenrot]; omega)
  obtain ⟨c₁, c₂, c₃, r₂, hr₂⟩ := hcons (C.rotate (k + d)) (by rw [hlenrot]; omega)
  obtain ⟨hx₀', hz', hx₁'⟩ := hread k x₀ z x₁ r₁ hr₁
  obtain ⟨hc₁, hc₂, hc₃⟩ := hread (k + d) c₁ c₂ c₃ r₂ hr₂
  have hc₁' : c₁ = C[(k + d) % C.length]'(Nat.mod_lt _ hn) := by
    rw [hc₁]; exact gidx _ _ _ _ (congrArg (· % C.length) (by omega))
  have hc₂' : c₂ = C[(k + (d + 1)) % C.length]'(Nat.mod_lt _ hn) := by
    rw [hc₂]; exact gidx _ _ _ _ (congrArg (· % C.length) (by omega))
  have hc₃' : c₃ = C[(k + (d + 2)) % C.length]'(Nat.mod_lt _ hn) := by
    rw [hc₃]; exact gidx _ _ _ _ (congrArg (· % C.length) (by omega))
  have hE : ∀ s : ℕ, CycEdge G Y C (k + s) →
      EdgeComplete G Y (C[(k + s) % C.length]'(Nat.mod_lt _ hn))
        (C[(k + (s + 1)) % C.length]'(Nat.mod_lt _ hn)) := fun s hce => by
    have h := (cycEdge_iff_getElem hn (k + s)).mp hce
    rwa [gidx ((k + s + 1) % C.length) ((k + (s + 1)) % C.length) (Nat.mod_lt _ hn)
      (Nat.mod_lt _ hn) (congrArg (· % C.length) (by omega))] at h
  have hE0 : EdgeComplete G Y x₀ z := by
    rw [hx₀', hz']; exact hE 0 ((hlay 0 (by omega)).mpr (Or.inl rfl))
  have hE1 : EdgeComplete G Y z x₁ := by
    rw [hz', hx₁']; exact hE 1 ((hlay 1 (by omega)).mpr (Or.inr (Or.inl rfl)))
  have hE2 : EdgeComplete G Y c₁ c₂ := by
    rw [hc₁', hc₂']; exact hE d ((hlay d (by omega)).mpr (Or.inr (Or.inr (Or.inl rfl))))
  have hE3 : EdgeComplete G Y c₂ c₃ := by
    rw [hc₂', hc₃']
    have h := hE (d + 1) ((hlay (d + 1) (by omega)).mpr (Or.inr (Or.inr (Or.inr rfl))))
    rwa [gidx ((k + (d + 1 + 1)) % C.length) ((k + (d + 2)) % C.length) (Nat.mod_lt _ hn)
      (Nat.mod_lt _ hn) (congrArg (· % C.length) (by omega))] at h
  have hpre1 : [x₀, z, x₁] <+: C.rotate k := ⟨r₁, by rw [hr₁]; rfl⟩
  have hpre2 : [c₁, c₂, c₃] <+: C.rotate (k + d) := ⟨r₂, by rw [hr₂]; rfl⟩
  obtain ⟨hx₀C, hzC, hx₁C, hnb⟩ := hole_triple hC ⟨k, hpre1⟩
  obtain ⟨hc₁C, hc₂C, hc₃C, hnbc⟩ := hole_triple hC ⟨k + d, hpre2⟩
  obtain ⟨hxc, hcx, hdist, hedge⟩ := two_triples_distinct_and_edge hC hn6 hd2 hdn hc₁C hc₂C hc₃C
    hE2 hE3 hx₀' hz' hx₁' hc₁' hc₂' hc₃'
  exact ⟨x₀, z, x₁, c₁, c₂, c₃, k, d, hd2, hdn, hpre1, hpre2,
    ⟨hx₀C, hzC, hx₁C, hc₁C, hc₂C, hc₃C⟩,
    ⟨hE0.2.1, hE0.2.2, hE1.2.2, hE2.2.1, hE2.2.2, hE3.2.2⟩, hnb, hnbc,
    hxc, hcx, hdist, hedge,
    two_triples_edges_exhaustive hC hn6 hlay hx₀' hz' hx₁' hc₁' hc₂' hc₃'⟩

end PaperLib.PerfectGraph

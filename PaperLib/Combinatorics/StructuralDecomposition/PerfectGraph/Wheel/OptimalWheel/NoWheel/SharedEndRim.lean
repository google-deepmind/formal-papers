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
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.OptimalWheel.KiteTail
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.OnlyTwoComplete
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.OptimalWheel.RimSurgery
import Mathlib.Tactic.TypeStar

/-!
# Replacing the shared end

When the two triples of `Y`-complete rim vertices meet at an end `x`, deleting `x` and adding a
clean path between its rim neighbours gives a new hole. Its two other complete edges stay disjoint,
so it is a wheel, and the segment through one neighbour of `x` has length one. So the new wheel is
odd, which is impossible in `F₈`.

## Main results

* `false_of_shared_end_triples`: the contradiction

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*}
variable {G : SimpleGraph V} {C : List V} {Y : Set V}

/-- Every interior vertex of `Q` lies outside the rim `C`. -/
private theorem interior_outside [Finite V] (hC : IsHoleList G C) (hlen : 6 ≤ C.length)
    {x p q : V} (hx : x ∈ C) (hnb : IsRimNeighbours G C x p q)
    (hxY : VertexComplete G x Y) {Q : List V} (hQ : IsPathFrom G Q p q)
    (hnc : ∀ v ∈ interior Q, ¬ VertexComplete G v Y)
    (hiso : ∀ c ∈ C, ∀ v ∈ interior Q, G.Adj c v → c = p ∨ c = q) :
    ∀ v ∈ interior Q, v ∉ C := by
  classical
  have := Fintype.ofFinite V
  obtain ⟨hnbne, hpC, hqC, hxp, hxq, -⟩ := hnb
  intro v hv hvC
  obtain ⟨a, b, r, k, hrot⟩ := exists_rim_normal_form hC hvC
  have hpre : [a, v, b] <+: C.rotate k := ⟨r, hrot.symm⟩
  obtain ⟨haC, _, hbC, hvne, -, -, hva, hvb, -⟩ := hole_triple hC ⟨k, hpre⟩
  have ha : a = p ∨ a = q := hiso a haC v hv hva.symm
  have hb : b = p ∨ b = q := hiso b hbC v hv hvb.symm
  have hvp : G.Adj v p := by
    rcases ha with rfl | rfl
    · exact hva
    · rcases hb with rfl | rfl
      · exact hvb
      · exact (hvne rfl).elim
  have hvq : G.Adj v q := by
    rcases hb with rfl | rfl
    · rcases ha with rfl | rfl
      · exact (hvne rfl).elim
      · exact hva
    · exact hvb
  have hvx : v ≠ x := fun he => hnc v hv (he ▸ hxY)
  exact hole_no_four_cycle hC (by omega) hx hpC hvC hqC
    hxp.ne hvx.symm hxq.ne hvp.ne' hnbne hvq.ne
    hxp hvp.symm hvq hxq.symm

/-- Replacing `x` by `Q` produces a hole where `p-u` is an isolated `Y`-complete edge, contradicting
the surviving fourth `Y`-complete vertex in `F₈`. -/
private theorem replacement_absurd [Finite V] (hG : InF8 G) (hw : IsWheel G C Y)
    {x p q u : V} (hxC : x ∈ C) (hnb : IsRimNeighbours G C x p q)
    (hxY : VertexComplete G x Y) (hpY : VertexComplete G p Y)
    (hqY : VertexComplete G q Y)
    (huC : u ∈ C) (hux : u ≠ x) (huY : VertexComplete G u Y) (hpu : G.Adj p u)
    (hpNbr : ∀ w ∈ C, G.Adj p w → w = x ∨ w = u)
    (huNbr : ∀ w ∈ C, G.Adj u w → VertexComplete G w Y → w = p ∨ w = x)
    {Q : List V} (hQ : IsPathFrom G Q p q)
    (hQY : ∀ v ∈ interior Q, v ∉ Y)
    (hQnc : ∀ v ∈ interior Q, ¬ VertexComplete G v Y)
    (hQiso : ∀ c ∈ C, ∀ v ∈ interior Q, G.Adj c v → c = p ∨ c = q)
    (hfourth : ∃ c ∈ C, c ≠ x ∧ c ≠ p ∧ c ≠ u ∧ VertexComplete G c Y) : False := by
  classical
  have := Fintype.ofFinite V
  obtain ⟨⟨⟨⟨⟨⟨hBerge, -⟩, -⟩, -⟩, -⟩, hnoOW, -⟩, -⟩ := hG
  have ⟨_, hpC, _, hxp, _, _⟩ := hnb
  have hQC := interior_outside hw.isHoleList hw.six_le_holeLength hxC hnb hxY hQ hQnc hQiso
  obtain ⟨a, b, r, k, hrot⟩ := exists_rim_normal_form hw.isHoleList hxC
  have hpre : [a, x, b] <+: C.rotate k := ⟨r, hrot.symm⟩
  obtain ⟨-, -, -, habnb⟩ := hole_triple hw.isHoleList ⟨k, hpre⟩
  have heq := rimNeighbours_pair_eq habnb hnb
  have hor : (a = p ∧ b = q) ∨ (a = q ∧ b = p) := Set.pair_eq_pair_iff.mp heq
  have hsurgery : ∃ D : List V, IsHoleList G D ∧ 6 ≤ holeLength D ∧
      (∀ v ∈ D, v ∉ Y) ∧
      (∀ v : V, v ∈ D ↔ ((v ∈ C ∧ v ≠ x) ∨ v ∈ interior Q)) := by
    rcases hor with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · subst a b
      obtain ⟨D, hD, hn, hY, hm, _, _⟩ :=
        exists_rim_surgery_of_wheel hw p x q Q ⟨k, hpre⟩ hpY hxY hqY hQ
          (fun v hv => ⟨hQC v hv, hQY v hv⟩) hQnc
          (fun v hv c hc hcp _ hcq hadj => (hQiso c hc v hv hadj.symm).elim hcp hcq)
      exact ⟨D, hD, hn, hY, hm⟩
    · subst a b
      obtain ⟨D, hD, hn, hY, hm, _, _⟩ :=
        exists_rim_surgery_of_wheel hw q x p Q.reverse ⟨k, hpre⟩ hqY hxY hpY
          (isPathFrom_reverse hQ)
          (fun v hv => ⟨hQC v (mem_interior_reverse.mp hv),
            hQY v (mem_interior_reverse.mp hv)⟩)
          (fun v hv => hQnc v (mem_interior_reverse.mp hv))
          (fun v hv c hc hcq _ hcp hadj =>
            (hQiso c hc v (mem_interior_reverse.mp hv) hadj.symm).elim hcp hcq)
      refine ⟨D, hD, hn, hY, ?_⟩
      intro v
      simpa only [mem_interior_reverse] using hm v
  obtain ⟨D, hD, hn, hY, hm⟩ := hsurgery
  have hD6 : 6 ≤ D.length := hn
  have hpD : p ∈ D := (hm p).mpr (Or.inl ⟨hpC, hxp.ne'⟩)
  have huD : u ∈ D := (hm u).mpr (Or.inl ⟨huC, hux⟩)
  -- `p-u` is a length-one segment of `D`: neither flanking vertex on `D` is `Y`-complete.
  have hnbr : ∀ w ∈ D, (G.Adj w p ∨ G.Adj w u) → VertexComplete G w Y → w = p ∨ w = u := by
    intro w hwD hadj hwY
    rcases (hm w).mp hwD with ⟨hwC, hwx⟩ | hwQ
    · rcases hadj with h | h
      · rcases hpNbr w hwC h.symm with he | he
        · exact absurd he hwx
        · exact Or.inr he
      · rcases huNbr w hwC h.symm hwY with he | he
        · exact Or.inl he
        · exact absurd he hwx
    · exact absurd hwY (hQnc w hwQ)
  have honly := only_two_complete hBerge hnoOW
    hD hD6 hw.nonempty hw.anticonnected hY hpD huD hpu hpY huY hnbr
  -- A fourth `Y`-complete vertex survives on `D`, so `(D, Y)` would have to be odd.
  obtain ⟨c, hcC, hcxne, hcp, hcu, hcY⟩ := hfourth
  rcases honly c ((hm c).mpr (Or.inl ⟨hcC, hcxne⟩)) hcY with he | he
  · exact hcp he
  · exact hcu he

/-- Two distinct neighbours on a hole are its two rim neighbours. -/
private theorem rimNeighbours_of_two [Finite V] (hC : IsHoleList G C) {x p q : V}
    (hx : x ∈ C) (hp : p ∈ C) (hq : q ∈ C) (hpq : p ≠ q)
    (hxp : G.Adj x p) (hxq : G.Adj x q) : IsRimNeighbours G C x p q := by
  classical
  have := Fintype.ofFinite V
  obtain ⟨a, b, r, k, hrot⟩ := exists_rim_normal_form hC hx
  have hpre : [a, x, b] <+: C.rotate k := ⟨r, hrot.symm⟩
  obtain ⟨-, -, -, -, -, -, -, -, hnonly⟩ := hole_triple hC ⟨k, hpre⟩
  refine ⟨hpq, hp, hq, hxp, hxq, ?_⟩
  have hpab := hnonly p hp hxp
  have hqab := hnonly q hq hxq
  intro w hw hwx
  have hwab := hnonly w hw hwx
  rcases hpab with hpab | hpab <;> rcases hqab with hqab | hqab <;>
    rcases hwab with hwab | hwab <;> grind

/-- Let `G` be in `F₈` and let `(C, Y)` be a wheel. Let `p` and `q` be distinct rim vertices with
rim neighbours `x, u` and `v, x`, where `x, p, q, u, v` are `Y`-complete and the `Y`-complete rim
edges are exactly `xp`, `pu`, `vq` and `qx`. Let `Q` be a path from `p` to `q` whose interior is off
`Y`, has no `Y`-complete vertex, and has no rim neighbour other than `p` and `q`. Then we get a
contradiction. -/
theorem false_of_shared_end_triples [Finite V] (hG : InF8 G) (hw : IsWheel G C Y)
    {x p q u v : V} (hpC : p ∈ C) (hqC : q ∈ C) (hpq : p ≠ q)
    (hp : IsRimNeighbours G C p x u) (hq : IsRimNeighbours G C q v x)
    (hxY : VertexComplete G x Y) (hpY : VertexComplete G p Y)
    (hqY : VertexComplete G q Y) (huY : VertexComplete G u Y)
    (hvY : VertexComplete G v Y)
    (hedgeY : ∀ a ∈ C, ∀ b ∈ C, EdgeComplete G Y a b →
      ({a, b} : Set V) = {x, p} ∨ ({a, b} : Set V) = {p, u} ∨
        ({a, b} : Set V) = {v, q} ∨ ({a, b} : Set V) = {q, x})
    {Q : List V} (hQ : IsPathFrom G Q p q)
    (hQY : ∀ w ∈ interior Q, w ∉ Y)
    (hQnc : ∀ w ∈ interior Q, ¬ VertexComplete G w Y)
    (hQiso : ∀ c ∈ C, ∀ w ∈ interior Q, G.Adj c w → c = p ∨ c = q) : False := by
  classical
  have := Fintype.ofFinite V
  have hC := hw.isHoleList
  have ⟨hpne, hxC, huC, hpx, hpu, hponly⟩ := hp
  have ⟨hqne, hvC, _, hqv, hqx, _⟩ := hq
  have hpv : p ≠ v := by
    intro he
    exact rimNeighbours_not_adj hC hqC hq (he ▸ hpx)
  have huq : u ≠ q := by
    intro he
    exact rimNeighbours_not_adj hC hpC hp (by rw [he]; exact hqx.symm)
  have huv : u ≠ v := by
    intro he
    have hqu : G.Adj q u := he ▸ hqv
    exact hole_no_four_cycle hC
      (by have := hw.six_le_holeLength; rw [holeLength] at this; omega)
      hpC huC hqC hxC hpu.ne hpq hpx.ne huq hpne.symm hqx.ne
      hpu hqu.symm hqx hpx.symm
  have hux : u ≠ x := hpne.symm
  have hup : u ≠ p := hpu.ne'
  -- The only `Y`-complete neighbour of `u` on the old rim other than the deleted `x` is `p`:
  -- any other one would make a fifth `Y`-complete edge.
  have huNbr : ∀ w ∈ C, G.Adj u w → VertexComplete G w Y → w = p ∨ w = x := by
    intro w hwC hadj hwY
    have hE : EdgeComplete G Y u w := ⟨hadj, huY, hwY⟩
    rcases hedgeY u huC w hwC hE with h | h | h | h <;>
      rcases Set.pair_eq_pair_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact absurd h1 hux
    · exact absurd h1 hup
    · exact absurd h1 hup
    · exact Or.inl h2
    · exact absurd h1 huv
    · exact absurd h1 huq
    · exact absurd h1 huq
    · exact absurd h1 hux
  have hxnb := rimNeighbours_of_two hC hxC hpC hqC hpq hpx.symm hqx.symm
  refine replacement_absurd hG hw hxC hxnb hxY hpY hqY huC hux huY hpu
    hponly huNbr hQ hQY hQnc hQiso ⟨v, hvC, hqne, hpv.symm, huv.symm, hvY⟩

end PaperLib.PerfectGraph

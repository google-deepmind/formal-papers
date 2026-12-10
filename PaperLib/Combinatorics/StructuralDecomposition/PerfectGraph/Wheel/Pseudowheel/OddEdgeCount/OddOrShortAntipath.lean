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
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.AntipathParity
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.PathExtraction
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.PathGlue
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.LongOddPrism.EvenPathCompleteEnds
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.LongOddPrism.OddPathCompleteEnds
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.RousselRubio.CompleteEdgeParity
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.Pseudowheel.OddEdgeCount.CompleteEdgesPrefix
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.Pseudowheel.OddEdgeCount.LastCompleteIndex
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.Pseudowheel.OddEdgeCount.PenultimateIndex
import Mathlib.Tactic.TypeStar
import Cslib.Tactic.Membership

/-!
# An odd number of complete edges

This is a reformulation of the result on even paths with complete ends. Let `X` and `Y` be disjoint
nonempty anticonnected sets complete to each other, and let `P` be an even path with `p₁`
`X`-complete, `pₙ` not, and `pₙ` the only `Y`-complete vertex. If some `Y`-complete vertex misses
both `pₙ₋₁` and `pₙ₋₂`, then `P` has an odd number of `X`-complete edges, or `n = 3` with an odd
antipath through `X`.

## Main results

* `odd_completeEdges_or_short_antipath`: the two outcomes

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51 (statement 18.2)
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*}

/-- Even-index case of `odd_completeEdges_or_short_antipath`: if the last `X`-complete vertex of
`p` sits at an even index `m`, then `p.length = 3` and there is an odd antipath from `pn1` to `pₙ`
with interior in `X`. -/
private theorem short_antipath_of_even_max_complete [Finite V] {G : SimpleGraph V}
    (hBerge : IsBerge G) (hF5 : InF5 G) {X Y : Set V}
    (hXY : Disjoint X Y) (hXa : AnticonnectedSet G X) (hYa : AnticonnectedSet G Y)
    (hcompl : G.IsCompleteBetween X Y)
    {p : List V} {p₁ pn2 pn1 pₙ : V} (hp : IsPathList G p)
    (heven : Even (pathLength p)) (hlen3 : 3 ≤ p.length)
    (hhead : p.head? = some p₁) (hlast : p.getLast? = some pₙ)
    (hlast1 : p.dropLast.getLast? = some pn1) (hlast2 : p.dropLast.dropLast.getLast? = some pn2)
    (hp₁X : VertexComplete G p₁ X) (hYuniq : ∀ w ∈ p, (VertexComplete G w Y ↔ w = pₙ))
    (hvy : ∃ v : V, VertexComplete G v Y ∧ ¬ G.Adj v pn1 ∧ ¬ G.Adj v pn2)
    {m : ℕ} (hm : m < p.length) (hmlast : m < p.length - 1) (hmEven : Even m)
    (hmX : VertexComplete G (p[m]'hm) X)
    (hmax : ∀ (k : ℕ) (hk : k < p.length), VertexComplete G (p[k]'hk) X → k ≤ m) :
    p.length = 3 ∧ ∃ q : List V, IsAntipathFrom G q pn1 pₙ ∧ Odd (pathLength q) ∧
      ∀ w ∈ interior q, w ∈ X := by
  have := Fintype.ofFinite V
  classical
  have hplen : pathLength p = p.length - 1 := pathLength.eq_1 p
  have h0lt : 0 < p.length := by omega
  have hnlt : p.length - 1 < p.length := by omega
  have hp0 : p[0]'h0lt = p₁ := getElem_zero_of_head? hhead h0lt
  have hpLast : p[p.length - 1]'hnlt = pₙ := getElem_last_of_getLast? hlast h0lt
  let t : List V := (p.drop m).take ((p.length - 1) - m + 1)
  have htFrom : IsPathFrom G t (p[m]'hm) pₙ := by
    simpa [t, hpLast] using isPathFrom_slice hp hmlast hnlt
  have htlen : t.length = (p.length - 1) - m + 1 := length_slice p (le_of_lt hmlast) hnlt
  have htplen : pathLength t = pathLength p - m := by rw [pathLength.eq_1, htlen, hplen]; omega
  have hteven : Even (pathLength t) := by
    rw [Nat.even_iff] at heven hmEven ⊢; rw [htplen]; omega
  have htpos : 0 < pathLength t := by rw [htplen]; omega
  have htXuniq : ∀ u ∈ t, (VertexComplete G u X ↔ u = p[m]'hm) := by
    intro u hu
    obtain ⟨k, hk, hmk, _, hku⟩ := (mem_slice_iff p (le_of_lt hmlast) hnlt).mp hu
    refine ⟨fun huX => ?_, fun hueq => hueq ▸ hmX⟩
    have hkm : k ≤ m := hmax k hk (hku ▸ huX)
    obtain rfl : k = m := by omega
    exact hku.symm
  have htYuniq : ∀ u ∈ t, (VertexComplete G u Y ↔ u = pₙ) := fun u hu =>
    hYuniq u (List.drop_subset _ _ (List.take_subset _ _ hu))
  obtain ⟨htwo, c, htshape, Q, R, ⟨hQ, hQint⟩, ⟨hR, hRint⟩, hxor⟩ :=
    length_two_and_antipaths_of_even_path G hF5 X Y hXY
      hXa hYa hcompl t (p[m]'hm) pₙ htFrom.1 hteven htpos htFrom.2.1 htFrom.2.2 htXuniq htYuniq
  have hmidx : m = p.length - 3 := by rw [htplen] at htwo; omega
  have hpn2idx : p[p.length - 3]'(by omega) = pn2 := by
    have h := hlast2; rw [dropLast_dropLast_getLast?_eq p hlen3] at h; exact Option.some.inj h
  have hpn1idx : p[p.length - 2]'(by omega) = pn1 := by
    have h := hlast1; rw [dropLast_getLast?_eq p (by omega)] at h; exact Option.some.inj h
  have hpm : p[m]'hm = pn2 := by rw [← hpn2idx]; congr
  have h1t : 1 < t.length := by rw [htlen]; omega
  have hc : c = pn1 := by
    have hget : t[1]'h1t = p[p.length - 2]'(by omega) := getElem_slice' p h1t (by omega) (by omega)
    exact (by simpa [htshape] using hget : c = p[p.length - 2]'(by omega)).trans hpn1idx
  have hQ' : IsAntipathFrom G Q pn1 pₙ := by simpa [hc] using hQ
  have hR' : IsAntipathFrom G R pn2 pn1 := by simpa [hpm, hc] using hR
  have hadj21 : G.Adj pn2 pn1 := by
    rw [← hpn2idx, ← hpn1idx]
    convert path_adj_succ hp (i := p.length - 3) (by omega) using 1; congr; omega
  obtain ⟨v, hvY, hvn1, hvn2⟩ := hvy
  have hReven : Even (pathLength R) :=
    even_pathLength_of_witness hBerge hadj21 hvY hvn2 hvn1
      (fun h => hvn1 (h ▸ hadj21)) (fun h => hvn2 (h ▸ hadj21.symm)) hR' hRint
  have hQodd : Odd (pathLength Q) := by
    rcases hxor with ⟨hQo, -⟩ | ⟨hRo, -⟩
    · exact hQo
    · rw [Nat.even_iff] at hReven; rw [Nat.odd_iff] at hRo; omega
  have hlenEq : p.length = 3 := by
    by_contra hne
    have hadj1n : G.Adj pn1 pₙ := by
      rw [← hpn1idx, ← hpLast]
      convert path_adj_succ hp (i := p.length - 2) (by omega) using 1; congr; omega
    have hQeven : Even (pathLength Q) :=
      even_pathLength_of_witness hBerge hadj1n hp₁X
        (by
          rw [← hp0, ← hpn1idx]
          exact path_not_adj_of_gap hp (by omega) (by omega) (by omega) (by omega))
        (by rw [← hp0, ← hpLast]; exact path_ends_not_adj hp hlen3)
        (by rw [← hp0, ← hpn1idx]; exact path_ne_of_ne_index hp (by omega) (by omega) (by omega))
        (by rw [← hp0, ← hpLast]; exact path_ne_of_ne_index hp (by omega) (by omega) (by omega))
        hQ' hQint
    rw [Nat.even_iff] at hQeven; rw [Nat.odd_iff] at hQodd; omega
  exact ⟨hlenEq, Q, hQ', hQodd, hQint⟩

/-- Length-three subcase when the last `X`-complete vertex sits at `m = 3`: an antipath through `Y`
and the odd antipath through `X` contradict `IsBerge`. -/
private theorem false_of_short_odd_prefix [Finite V] {G : SimpleGraph V}
    (hBerge : IsBerge G) {X Y : Set V}
    (hXY : Disjoint X Y) (hYa : AnticonnectedSet G Y) (hcompl : G.IsCompleteBetween X Y)
    {p : List V} {p₁ pₙ : V} (hp : IsPathList G p)
    (heven : Even (pathLength p)) (hpX : ∀ w ∈ p, w ∉ X)
    (hhead : p.head? = some p₁) (hlast : p.getLast? = some pₙ)
    (hYuniq : ∀ w ∈ p, (VertexComplete G w Y ↔ w = pₙ))
    {m : ℕ} (hm : m < p.length) (hmlast : m < p.length - 1) (hm3 : m = 3)
    (honly : ∀ w ∈ p, VertexComplete G w X → w = p₁ ∨ w = p[m]'hm)
    {c d : V} (hinter : interior (p.take (m + 1)) = [c, d])
    {Q : List V} (hQ : IsAntipathFrom G Q c d) (hQodd : Odd (pathLength Q))
    (hQint : ∀ w ∈ interior Q, w ∈ X) : False := by
  have := Fintype.ofFinite V
  classical
  have hplen : pathLength p = p.length - 1 := pathLength.eq_1 p
  have hlen5 : 5 ≤ p.length := by obtain ⟨k, hk⟩ := heven; omega
  have h0lt : 0 < p.length := by omega
  have hnlt : p.length - 1 < p.length := by omega
  have hp0 : p[0]'h0lt = p₁ := getElem_zero_of_head? hhead h0lt
  have hpLast : p[p.length - 1]'hnlt = pₙ := getElem_last_of_getLast? hlast h0lt
  have hq4 : (p.take (m + 1)).length = 4 := by simp only [List.length_take]; omega
  obtain ⟨a, b, c', d', hshape⟩ := length_eq_four hq4
  have hinter' : [b, c'] = [c, d] := by rw [hshape] at hinter; simpa [interior] using hinter
  have hbc : b = c := by simpa using congrArg List.head? hinter'
  have hcd : c' = d := by simpa using congrArg List.tail hinter'
  have hc : c = p[1]'(by omega) :=
    hbc.symm.trans (by have h : (p.take (m + 1))[1]'(by omega) = p[1]'(by omega) := by simp
                       simpa [hshape] using h)
  have hd : d = p[2]'(by omega) :=
    hcd.symm.trans (by have h : (p.take (m + 1))[2]'(by omega) = p[2]'(by omega) := by simp
                       simpa [hshape] using h)
  have hcp : c ∈ p := hc ▸ List.getElem_mem (by omega)
  have hdp : d ∈ p := hd ▸ List.getElem_mem (by omega)
  have hnotY : ∀ (i : ℕ) (hi : i < p.length), i = 1 ∨ i = 2 →
      p[i]'hi ∉ Y ∧ ¬ VertexComplete G (p[i]'hi) Y := by
    intro i hi h12
    have hip : p[i]'hi ∈ p := List.getElem_mem hi
    refine ⟨fun hiy => ?_, fun hcomp => ?_⟩
    · rcases honly _ hip (fun x hx => (hcompl hx hiy).symm) with h | h
      · exact path_ne_of_ne_index hp hi h0lt (by omega) (h.trans hp0.symm)
      · exact path_ne_of_ne_index hp hi hm (by omega) h
    · exact path_ne_of_ne_index hp hi hnlt (by omega) (((hYuniq _ hip).mp hcomp).trans hpLast.symm)
  obtain ⟨hcY, hcNotC⟩ := hnotY 1 (by omega) (Or.inl rfl)
  obtain ⟨hdY, hdNotC⟩ := hnotY 2 (by omega) (Or.inr rfl)
  rw [← hc] at hcY hcNotC; rw [← hd] at hdY hdNotC
  have hcMiss : ∃ y ∈ Y, ¬ G.Adj c y := by by_contra h; push Not at h; exact hcNotC h
  have hdMiss : ∃ y ∈ Y, ¬ G.Adj d y := by by_contra h; push Not at h; exact hdNotC h
  obtain ⟨R, hR, hRint⟩ := exists_antipath_interior_in hYa hcY hdY hcMiss hdMiss
  have hadjcd : G.Adj c d := by rw [hc, hd]; exact path_adj_succ hp (i := 1) (by omega)
  have hpₙY : VertexComplete G pₙ Y := (hYuniq pₙ (mem_of_getLast?_eq_some hlast)).mpr rfl
  have hReven : Even (pathLength R) :=
    even_pathLength_of_witness hBerge hadjcd hpₙY
      (by
        rw [hc, ← hpLast]
        exact path_not_adj_of_gap hp (by omega) (by omega) (by omega) (by omega))
      (by
        rw [hd, ← hpLast]
        exact path_not_adj_of_gap hp (by omega) (by omega) (by omega) (by omega))
      (by rw [hc, ← hpLast]; exact path_ne_of_ne_index hp (by omega) (by omega) (by omega))
      (by rw [hd, ← hpLast]; exact path_ne_of_ne_index hp (by omega) (by omega) (by omega))
      hR hRint
  have hsumEven : Even (pathLength R + pathLength Q) :=
    even_add_pathLength_of_two_antipaths hBerge hXY hcompl hadjcd (hpX c hcp) (hpX d hdp)
      hR hRint hQ hQint
  rw [Nat.even_iff] at hReven hsumEven; rw [Nat.odd_iff] at hQodd; omega

/-- Odd-index case of `odd_completeEdges_or_short_antipath`: when the last `X`-complete vertex of
`p` sits at an odd index `m` while the prefix has an even number of `X`-complete edges, we obtain a
contradiction. -/
private theorem false_of_odd_max_complete [Finite V] {G : SimpleGraph V}
    (hBerge : IsBerge G) (hF5 : InF5 G) {X Y : Set V}
    (hXY : Disjoint X Y) (hXa : AnticonnectedSet G X) (hYa : AnticonnectedSet G Y)
    (hcompl : G.IsCompleteBetween X Y)
    {p : List V} {p₁ pₙ : V} (hp : IsPathList G p)
    (heven : Even (pathLength p)) (hpX : ∀ w ∈ p, w ∉ X)
    (hhead : p.head? = some p₁) (hlast : p.getLast? = some pₙ)
    (hp₁X : VertexComplete G p₁ X) (hYuniq : ∀ w ∈ p, (VertexComplete G w Y ↔ w = pₙ))
    {m : ℕ} (hm : m < p.length) (hmlast : m < p.length - 1) (hmOdd : Odd m)
    (hmX : VertexComplete G (p[m]'hm) X)
    (hprefixEven : Even {e : Sym2 V | ∃ u ∈ p.take (m + 1), ∃ v ∈ p.take (m + 1),
      e = s(u, v) ∧ EdgeComplete G X u v}.ncard) : False := by
  have := Fintype.ofFinite V
  classical
  have hmpos : 0 < m := by rw [Nat.odd_iff] at hmOdd; omega
  have hp0 : p[0]'(by omega) = p₁ := getElem_zero_of_head? hhead (by omega)
  let q : List V := p.take (m + 1)
  have hqFrom : IsPathFrom G q p₁ (p[m]'hm) := by
    simpa [q, hp0] using isPathFrom_slice hp hmpos hm
  have hqlen : q.length = m + 1 := by simp only [q, List.length_take]; omega
  have hqplen : pathLength q = m := by rw [pathLength.eq_1, hqlen]; omega
  have hqodd : Odd (pathLength q) := by simpa [hqplen] using hmOdd
  have hqpar := (completeEdge_parity G hBerge X hXa p hpX).1 q p₁ (p[m]'hm)
    (Or.inl ⟨hp, (List.take_prefix (m + 1) p).isInfix⟩) hqFrom hp₁X hmX
  have honly : ∀ w ∈ p, VertexComplete G w X → w = p₁ ∨ w = p[m]'hm := by
    rcases hqpar with hpar | honly
    · have hpreMod : {e : Sym2 V | ∃ u ∈ q, ∃ v ∈ q,
          e = s(u, v) ∧ EdgeComplete G X u v}.ncard % 2 = 0 := by
        simpa [q] using Nat.even_iff.mp hprefixEven
      have hqMod : pathLength q % 2 = 1 := Nat.odd_iff.mp hqodd
      omega
    · exact honly
  have hXsub : X ⊆ {v : V | v ∈ q}ᶜ := fun x hx hxq => hpX x (List.take_subset _ _ hxq) hx
  rcases complete_edge_or_short_of_odd_path G hF5 q p₁ (p[m]'hm)
      hqFrom hqodd X hXsub hXa hp₁X hmX with hedge | hshort
  · obtain ⟨u, huq, v, hvq, hEdge⟩ := hedge
    have hadjEnds : G.Adj p₁ (p[m]'hm) := by
      rcases honly u (List.take_subset _ _ huq) hEdge.2.1 with rfl | rfl <;>
        rcases honly v (List.take_subset _ _ hvq) hEdge.2.2 with rfl | rfl
      · exact (G.irrefl hEdge.1).elim
      · exact hEdge.1
      · exact hEdge.1.symm
      · exact (G.irrefl hEdge.1).elim
    have hset : {e : Sym2 V | ∃ a ∈ q, ∃ b ∈ q, e = s(a, b) ∧ EdgeComplete G X a b} =
        {s(p₁, p[m]'hm)} := by
      ext e
      refine ⟨?_, fun he => by
        rw [Set.mem_singleton_iff] at he; subst e
        exact ⟨p₁, (isPathFrom_ends_mem hqFrom).1, p[m]'hm, (isPathFrom_ends_mem hqFrom).2,
          rfl, hadjEnds, hp₁X, hmX⟩⟩
      rintro ⟨a, haq, b, hbq, rfl, hEc⟩
      simp only [Set.mem_singleton_iff]
      rcases honly a (List.take_subset _ _ haq) hEc.2.1 with rfl | rfl <;>
        rcases honly b (List.take_subset _ _ hbq) hEc.2.2 with rfl | rfl
      · exact (G.irrefl hEc.1).elim
      · rfl
      · exact Sym2.eq_swap
      · exact (G.irrefl hEc.1).elim
    have hbad : Even (1 : ℕ) := by
      rw [← Set.ncard_singleton (s(p₁, p[m]'hm)), ← hset]; simpa [q] using hprefixEven
    norm_num [Nat.even_iff] at hbad
  · obtain ⟨hq3, c, d, hinter, Q, hQ, hQodd, hQint⟩ := hshort
    exact false_of_short_odd_prefix hBerge hXY hYa hcompl hp heven hpX hhead hlast hYuniq
      hm hmlast (by omega) honly hinter hQ hQodd hQint

/-- Let `G` be in `F₇`, and let `X` and `Y` be disjoint nonempty anticonnected sets complete to each
other. Let `P = p₁-⋯-pₙ` be a path of positive even length such that `p₁` is `X`-complete, `pₙ` is
not, and `pₙ` is the only `Y`-complete vertex of `P`. Suppose some `Y`-complete vertex is adjacent
to neither `pₙ₋₁` nor `pₙ₋₂`. Then the number of `X`-complete edges of `P` is odd, or `n = 3` and
there is an odd antipath from `pₙ₋₁` to `pₙ` with interior in `X`. This is statement 18.2 of
Chudnovsky, Robertson, Seymour and Thomas (2006). -/
theorem odd_completeEdges_or_short_antipath [Finite V] (G : SimpleGraph V) (hG : InF7 G) (X Y :
    Set V)
    (hXY : Disjoint X Y)
    (hXa : AnticonnectedSet G X) (hYa : AnticonnectedSet G Y)
    (hcompl : G.IsCompleteBetween X Y)
    (p : List V) (p₁ pn2 pn1 pₙ : V) (hp : IsPathList G p)
    (heven : Even (pathLength p)) (hpos : 0 < pathLength p)
    (hhead : p.head? = some p₁) (hlast : p.getLast? = some pₙ)
    (hlast1 : p.dropLast.getLast? = some pn1)
    (hlast2 : p.dropLast.dropLast.getLast? = some pn2)
    (hp₁X : VertexComplete G p₁ X) (hpₙX : ¬ VertexComplete G pₙ X)
    (hYuniq : ∀ w ∈ p, (VertexComplete G w Y ↔ w = pₙ))
    (hvy : ∃ v : V, VertexComplete G v Y ∧ ¬ G.Adj v pn1 ∧ ¬ G.Adj v pn2) :
    Odd {e : Sym2 V | ∃ u ∈ p, ∃ v ∈ p, e = s(u, v) ∧ EdgeComplete G X u v}.ncard ∨
    (p.length = 3 ∧ ∃ q : List V, IsAntipathFrom G q pn1 pₙ ∧ Odd (pathLength q) ∧
      ∀ w ∈ interior q, w ∈ X) := by
  have := Fintype.ofFinite V
  classical
  let E : Set (Sym2 V) := {e : Sym2 V | ∃ u ∈ p, ∃ v ∈ p, e = s(u, v) ∧ EdgeComplete G X u v}
  by_cases hEodd : Odd E.ncard
  · exact Or.inl hEodd
  right
  have hF5 : InF5 G := hG.1.1
  have ⟨⟨⟨hBerge, _⟩, _⟩, _⟩ := hF5
  have hplen : pathLength p = p.length - 1 := pathLength.eq_1 p
  have hlen3 : 3 ≤ p.length := by obtain ⟨k, hk⟩ := heven; omega
  have h0lt : 0 < p.length := by omega
  have hnlt : p.length - 1 < p.length := by omega
  have hp0 : p[0]'h0lt = p₁ := getElem_zero_of_head? hhead h0lt
  have hpLast : p[p.length - 1]'hnlt = pₙ := getElem_last_of_getLast? hlast h0lt
  have hendsNotAdj : ¬ G.Adj p₁ pₙ := by rw [← hp0, ← hpLast]; exact path_ends_not_adj hp hlen3
  have hpX : ∀ w ∈ p, w ∉ X := fun w hw hwX =>
    hendsNotAdj (((hYuniq w hw).mp (hcompl hwX)) ▸ hp₁X w hwX)
  obtain ⟨m, hm, hmX, hmax⟩ := exists_max_complete_index G X p h0lt (by simpa [hp0] using hp₁X)
  have hmlast : m < p.length - 1 := by
    by_contra hnot
    have hmeq : m = p.length - 1 := by omega
    exact hpₙX ((by rw [← hpLast]; congr : p[m]'hm = pₙ) ▸ hmX)
  have hprefixEven : Even {e : Sym2 V | ∃ u ∈ p.take (m + 1), ∃ v ∈ p.take (m + 1),
      e = s(u, v) ∧ EdgeComplete G X u v}.ncard := by
    rw [← completeEdges_eq_take_of_last_complete G X p m hmax]
    exact Nat.not_odd_iff_even.mp hEodd
  rcases Nat.even_or_odd m with hmEven | hmOdd
  · exact short_antipath_of_even_max_complete hBerge hF5 hXY hXa hYa hcompl hp heven hlen3
      hhead hlast hlast1 hlast2 hp₁X hYuniq hvy hm hmlast hmEven hmX hmax
  · exact (false_of_odd_max_complete hBerge hF5 hXY hXa hYa hcompl hp heven hpX hhead hlast
      hp₁X hYuniq hm hmlast hmOdd hmX hprefixEven).elim

end PaperLib.PerfectGraph

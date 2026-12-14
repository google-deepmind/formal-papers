/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.CompletePair.AuxiliaryGraph
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Hole
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.HoleIndices
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.HoleMinusVertex
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathExtraction
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathGlue
import Mathlib.Tactic.TypeStar

/-!
# The auxiliary graph has no odd antihole

An odd antihole of the auxiliary graph must use the new vertex and exactly two of its nonneighbours.
This gives an odd antipath between adjacent vertices of `P \ pₙ` with interior in `X ∪ {pₙ}`, and a
second odd antipath through `Y`. Together they lead to an odd antihole in `G`, which is impossible.

## Main results

* `false_of_odd_antihole_auxGraph`: no odd antihole

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

section Helpers

variable {V : Type*}

/-- On an induced path the first end is adjacent to exactly one interior vertex, namely `r[1]`. -/
private theorem adj_head_interior {H : SimpleGraph V} {r : List V} {a b : V}
    (hr : IsPathFrom H r a b) (h3 : 3 ≤ r.length) {z : V} (hz : z ∈ interior r) :
    (H.Adj a z ↔ z = (r[1]'(by omega))) := by
  have hrl : IsPathList H r := hr.isPathList
  have hpos : 0 < r.length := by omega
  have h0 : (r[0]'hpos) = a := getElem_zero_of_head? hr.head?_eq hpos
  obtain ⟨k, hk, hk1, hk2, rfl⟩ := exists_getElem_of_mem_interior hrl hz
  constructor
  · intro hadj
    rw [← h0] at hadj
    have hcc := (hr.adj_iff hpos hk).mp hadj
    exact hr.nodup.getElem_inj_iff.mpr (by omega)
  · intro heq
    have hk' : k = 1 := hr.nodup.getElem_inj_iff.mp heq
    rw [← h0]
    exact (hr.adj_iff hpos hk).mpr (by omega)

/-- On an induced path the last end is adjacent to exactly one interior vertex, namely
`r[|r| - 2]`. -/
private theorem adj_last_interior {H : SimpleGraph V} {r : List V} {a b : V}
    (hr : IsPathFrom H r a b) (h3 : 3 ≤ r.length) {z : V} (hz : z ∈ interior r) :
    (H.Adj b z ↔ z = (r[r.length - 2]'(by omega))) := by
  have hrl : IsPathList H r := hr.isPathList
  have hpos : 0 < r.length := by omega
  have hlt : r.length - 1 < r.length := by omega
  have hn : (r[r.length - 1]'hlt) = b := getElem_last_of_getLast? hr.getLast?_eq hpos
  obtain ⟨k, hk, hk1, hk2, rfl⟩ := exists_getElem_of_mem_interior hrl hz
  constructor
  · intro hadj
    rw [← hn] at hadj
    have hcc := (hr.adj_iff hlt hk).mp hadj
    exact hr.nodup.getElem_inj_iff.mpr (by omega)
  · intro heq
    have hk' : k = r.length - 2 := hr.nodup.getElem_inj_iff.mp heq
    rw [← hn]
    exact (hr.adj_iff hlt hk).mpr (by omega)

/-- The hole is `Q ++ (R*)ᵣₑᵥ`, so its length is exactly `pathLength Q + pathLength R`; the only
input beyond disjointness is that the two interiors are `G`-complete to each other (which in
`Gᶜ` means anticomplete). -/
private theorem glue_antihole {G : SimpleGraph V} {Q R : List V} {u v : V}
    (hQ : IsAntipathFrom G Q u v) (hR : IsAntipathFrom G R u v)
    (hQ3 : 3 ≤ Q.length) (hR3 : 3 ≤ R.length)
    (hdisj : ∀ x ∈ Q, x ∉ interior R)
    (hcr : ∀ x ∈ interior Q, ∀ z ∈ interior R, G.Adj x z) :
    IsHoleList Gᶜ (Q ++ (interior R).reverse) ∧
      holeLength (Q ++ (interior R).reverse) = pathLength Q + pathLength R := by
  have hQ' : IsPathFrom Gᶜ Q u v := hQ
  have hR' : IsPathFrom Gᶜ R u v := hR
  have hQl : IsPathList Gᶜ Q := hQ'.1
  have hRl : IsPathList Gᶜ R := hR'.1
  have hne : u ≠ v := by
    refine isPathFrom_ends_ne hQ' ?_
    rw [pathLength.eq_1]
    omega
  have hIR : IsPathFrom Gᶜ (interior R) (R[1]'(by omega))
      (R[R.length - 2]'(by omega)) := isPathFrom_interior hRl hR3
  have hIRrev : IsPathFrom Gᶜ (interior R).reverse (R[R.length - 2]'(by omega))
      (R[1]'(by omega)) := isPathFrom_reverse hIR
  have hdisj' : ∀ x ∈ Q, x ∉ (interior R).reverse := by
    intro x hx hc
    exact hdisj x hx (List.mem_reverse.mp hc)
  have hcross : ∀ x ∈ Q, ∀ z ∈ (interior R).reverse,
      (Gᶜ.Adj x z ↔ ((x = v ∧ z = (R[R.length - 2]'(by omega))) ∨
        (x = u ∧ z = (R[1]'(by omega))))) := by
    intro x hx z hz'
    have hz : z ∈ interior R := List.mem_reverse.mp hz'
    by_cases hxu : x = u
    · rw [hxu, adj_head_interior hR' hR3 hz]
      constructor
      · intro h
        exact Or.inr ⟨rfl, h⟩
      · rintro (⟨hc, -⟩ | ⟨-, hc⟩)
        · exact absurd hc hne
        · exact hc
    · by_cases hxv : x = v
      · rw [hxv, adj_last_interior hR' hR3 hz]
        constructor
        · intro h
          exact Or.inl ⟨rfl, h⟩
        · rintro (⟨-, hc⟩ | ⟨hc, -⟩)
          · exact hc
          · exact absurd hc.symm hne
      · have hxi : x ∈ interior Q :=
          (mem_interior_iff_of_pathFrom hQ').mpr ⟨hx, hxu, hxv⟩
        refine iff_of_false ?_ ?_
        · intro hadj
          exact hadj.2 (hcr x hxi z hz)
        · rintro (⟨hc, -⟩ | ⟨hc, -⟩)
          · exact hxv hc
          · exact hxu hc
  have hrevlen : (interior R).reverse.length = R.length - 2 := by
    rw [List.length_reverse, length_interior]
  have hlen : 4 ≤ Q.length + (interior R).reverse.length := by
    rw [hrevlen]; omega
  refine ⟨glue_hole hQ' hIRrev hdisj' hcross hlen, ?_⟩
  have e1 : holeLength (Q ++ (interior R).reverse) = Q.length + (R.length - 2) := by
    rw [holeLength, List.length_append, hrevlen]
  rw [e1, pathLength.eq_1, pathLength.eq_1]
  omega

/-- A vertex nonadjacent to both ends of an antipath `R` and complete to its interior closes `R`
into an antihole of length `pathLength R + 2`. -/
private theorem close_antipath {G : SimpleGraph V} {R : List V} {u v w : V}
    (hR : IsAntipathFrom G R u v) (hR3 : 3 ≤ R.length) (hwR : w ∉ R)
    (hwu : ¬ G.Adj w u) (hwv : ¬ G.Adj w v)
    (hwint : ∀ z ∈ interior R, G.Adj w z) :
    IsHoleList Gᶜ (R ++ [w]) ∧ holeLength (R ++ [w]) = pathLength R + 2 := by
  have hR' : IsPathFrom Gᶜ R u v := hR
  have hRl : IsPathList Gᶜ R := hR'.1
  have humem : u ∈ R := mem_of_head?_eq_some hR'.2.1
  have hvmem : v ∈ R := mem_of_getLast?_eq_some hR'.2.2
  have hwu' : w ≠ u := fun h => hwR (h ▸ humem)
  have hwv' : w ≠ v := fun h => hwR (h ▸ hvmem)
  have hsing : IsPathFrom Gᶜ [w] w w := ⟨isPathList_singleton Gᶜ w, rfl, rfl⟩
  have hdisj : ∀ x ∈ R, x ∉ [w] := by
    intro x hx hc
    simp only [List.mem_singleton] at hc
    exact hwR (hc ▸ hx)
  have hcross : ∀ x ∈ R, ∀ z ∈ [w], (Gᶜ.Adj x z ↔ ((x = v ∧ z = w) ∨ (x = u ∧ z = w))) := by
    intro x hx z hz
    simp only [List.mem_singleton] at hz
    rw [hz]
    by_cases hxu : x = u
    · rw [hxu]
      exact iff_of_true ⟨fun h => hwu' h.symm, fun h => hwu h.symm⟩ (Or.inr ⟨rfl, rfl⟩)
    · by_cases hxv : x = v
      · rw [hxv]
        exact iff_of_true ⟨fun h => hwv' h.symm, fun h => hwv h.symm⟩ (Or.inl ⟨rfl, rfl⟩)
      · have hxi : x ∈ interior R :=
          (mem_interior_iff_of_pathFrom hR').mpr ⟨hx, hxu, hxv⟩
        refine iff_of_false ?_ ?_
        · intro hadj
          exact hadj.2 (hwint x hxi).symm
        · rintro (⟨hc, -⟩ | ⟨hc, -⟩)
          · exact hxv hc
          · exact hxu hc
  have hslen : ([w] : List V).length = 1 := rfl
  have hlen : 4 ≤ R.length + ([w] : List V).length := by rw [hslen]; omega
  refine ⟨glue_hole hR' hsing hdisj hcross hlen, ?_⟩
  have e1 : holeLength (R ++ [w]) = R.length + 1 := by
    rw [holeLength, List.length_append, hslen]
  rw [e1, pathLength.eq_1]
  omega

/-- Any element of `V ⊕ Unit` other than the new vertex comes from `V`. -/
private theorem exists_inl {x : V ⊕ Unit} (h : x ≠ (Sum.inr () : V ⊕ Unit)) :
    ∃ a : V, x = Sum.inl a := by
  rcases x with a | t
  · exact ⟨a, rfl⟩
  · cases t; exact absurd rfl h

/-- An antipath between two adjacent vertices has at least three vertices. -/
private theorem three_le_length_of_antipath_adj {G : SimpleGraph V} {R : List V} {u v : V}
    (hR : IsAntipathFrom G R u v) (hadjuv : G.Adj u v) : 3 ≤ R.length := by
  have hRpos : 0 < R.length := path_length_pos hR.isPathList
  rcases (by omega : R.length = 1 ∨ R.length = 2 ∨ 3 ≤ R.length) with h1 | h2 | h3
  · exfalso
    obtain ⟨z, rfl⟩ := List.length_eq_one_iff.mp h1
    have e1 : z = u := by simpa only [List.head?_cons, Option.some.injEq] using hR.head?_eq
    have e2 : z = v := by
      simpa only [List.getLast?_singleton, Option.some.injEq] using hR.getLast?_eq
    exact hadjuv.ne (e1.symm.trans e2)
  · exfalso
    exact (isPathFrom_ends_adj_of_length_one hR (by rw [pathLength.eq_1]; omega)).2 hadjuv
  · exact h3

/-- From an odd antihole in the auxiliary graph `completePairAuxGraph G p X pn`, extracts two
adjacent vertices `u, v ∈ p \ {pn}` outside `X` and an odd antipath `Q` in `G` between them with
vertices in `p ∪ X` and interior in `X ∪ {pn}`. -/
private theorem exists_odd_antipath_of_aux_antihole {G : SimpleGraph V}
    (hG : IsBerge G) {X : Set V} {p : List V} {pn : V} (hpnmem : pn ∈ p)
    {D : List (V ⊕ Unit)} (hD : IsHoleList (completePairAuxGraph G p X pn)ᶜ D)
    (hDodd : Odd (holeLength D)) :
    ∃ (u v : V) (Q : List V),
      u ∈ p ∧ v ∈ p ∧ u ∉ X ∧ v ∉ X ∧ u ≠ pn ∧ v ≠ pn ∧ G.Adj u v ∧
      IsAntipathFrom G Q u v ∧ 3 ≤ Q.length ∧ Odd (pathLength Q) ∧
      (∀ z ∈ Q, z ∈ p ∨ z ∈ X) ∧ (∀ z ∈ interior Q, z ∈ X ∨ z = pn) := by
  classical
  have hoddD : Odd D.length := hDodd
  have hy : (Sum.inr () : V ⊕ Unit) ∈ D := by
    by_contra hyD
    obtain ⟨D₀, hD₀, hD₀len⟩ := exists_eq_map_inl (fun x hx hc => hyD (hc ▸ hx))
    have h2 : IsHoleList (completePairRestrict G p X)ᶜ D₀ :=
      (isHoleList_compl_map_inl (completePairRestrict G p X)
        (completePairNewNeighbours X pn) D₀).mpr (hD₀ ▸ hD)
    have hev : Even D₀.length := hG.even_of_isHoleList_compl (isHoleList_compl_of_restrict h2)
    rw [Nat.even_iff] at hev; rw [Nat.odd_iff] at hoddD; omega
  have hmemW : ∀ z : V, (Sum.inl z : V ⊕ Unit) ∈ D → z ∈ p ∨ z ∈ X := by
    intro z hz; by_contra hzW
    refine notMem_compl_hole_of_isolated hD ?_ hz
    rintro (a | t) hadj
    · exact hzW ((completePairAuxGraph_adj_inl z a).mp hadj).2.1
    · rcases (completePairAuxGraph_adj_inl_inr z t).mp hadj with h | rfl
      · exact hzW (Or.inr h)
      · exact hzW (Or.inl hpnmem)
  obtain ⟨r, hE0fun⟩ := exists_rotate_head hy
  set E := D.rotate r
  have hE : IsHoleList (completePairAuxGraph G p X pn)ᶜ E := isHoleList_rotate hD r
  have hEodd : Odd E.length := by simpa only [E, List.length_rotate] using hoddD
  have hE5 : 5 ≤ E.length := by
    have := hE.four_le_length; obtain ⟨k, hk⟩ := hEodd; omega
  have hEy : E[0]'(by omega) = Sum.inr () := hE0fun (by omega)
  have hEnd : E.Nodup := hE.nodup
  have htail : IsPathFrom (completePairAuxGraph G p X pn)ᶜ E.tail
      (E[1]'(by omega)) (E[E.length - 1]'(by omega)) := isPathFrom_tail_of_isHoleList hE hE5
  have hE1ne : E[1]'(by omega) ≠ Sum.inr () := fun hcon => by
    have := hEnd.getElem_inj_iff.mp (hcon.trans hEy.symm); omega
  have hEvne : E[E.length - 1]'(by omega) ≠ Sum.inr () := fun hcon => by
    have := hEnd.getElem_inj_iff.mp (hcon.trans hEy.symm); omega
  obtain ⟨u, hu⟩ := exists_inl hE1ne
  obtain ⟨v, hv⟩ := exists_inl hEvne
  have huv : u ≠ v := fun hc => hole_getElem_one_ne_last hE hE5 (by rw [hu, hv, hc])
  have hyu : ¬ (completePairAuxGraph G p X pn).Adj (Sum.inr ()) (Sum.inl u) := by
    have h := (hole_adj_head_iff hE hE5 (by omega : 1 < E.length)).mpr (Or.inl rfl)
    rw [hEy, hu] at h; exact h.2
  have hyv : ¬ (completePairAuxGraph G p X pn).Adj (Sum.inr ()) (Sum.inl v) := by
    have h := (hole_adj_head_iff hE hE5 (by omega : E.length - 1 < E.length)).mpr (Or.inr rfl)
    rw [hEy, hv] at h; exact h.2
  have huX : u ∉ X := fun hc => hyu ((completePairAuxGraph_adj_inr_inl u ()).mpr (Or.inl hc))
  have hvX : v ∉ X := fun hc => hyv ((completePairAuxGraph_adj_inr_inl v ()).mpr (Or.inl hc))
  have hup : u ∈ p :=
    (hmemW u (List.mem_rotate.mp (hu ▸ List.getElem_mem (by omega)))).resolve_right huX
  have hvp : v ∈ p :=
    (hmemW v (List.mem_rotate.mp (hv ▸ List.getElem_mem (by omega)))).resolve_right hvX
  have hadjuv : G.Adj u v := by
    have h1 : (completePairAuxGraph G p X pn).Adj (Sum.inl u) (Sum.inl v) := by
      by_contra hc
      exact hole_not_adj_getElem_one_last hE hE5 (by
        rw [hu, hv]; exact ⟨fun he => huv (Sum.inl_injective he), hc⟩)
    exact ((completePairAuxGraph_adj_inl u v).mp h1).1
  obtain ⟨Q, hQeq, hQlen⟩ := exists_eq_map_inl fun x hx hcon =>
    ((hole_mem_tail_iff hE hE5 x).mp hx).2 (hcon.trans hEy.symm)
  have hQmemW : ∀ z ∈ Q, z ∈ p ∨ z ∈ X := fun z hz =>
    hmemW z (List.mem_rotate.mp (List.mem_of_mem_tail (hQeq ▸ List.mem_map.mpr ⟨z, hz, rfl⟩)))
  have hQanti : IsAntipathFrom G Q u v :=
    (isAntipathFrom_iff_of_subset fun z hz => mem_completePairKeptSet.mpr (hQmemW z hz)).mp
      ((isPathFrom_compl_map_inl (completePairRestrict G p X) (completePairNewNeighbours X pn)
        Q u v).mpr (by rw [← hQeq, ← hu, ← hv]; exact htail))
  have hQlen' : Q.length = E.length - 1 := by rw [hQlen, List.length_tail]
  have hQodd : Odd (pathLength Q) := by
    rw [pathLength.eq_1, hQlen', Nat.odd_iff]; rw [Nat.odd_iff] at hEodd; omega
  have hQint : ∀ z ∈ interior Q, z ∈ X ∨ z = pn := by
    intro z hz
    have hz1 : (Sum.inl z : V ⊕ Unit) ∈ interior E.tail := by
      rw [hQeq, interior_map]; exact List.mem_map.mpr ⟨z, hz, rfl⟩
    obtain ⟨hzE, hz0, hzu, hzv⟩ := (hole_mem_interior_tail_iff hE hE5 (Sum.inl z)).mp hz1
    obtain ⟨k, hk, hkeq⟩ := List.getElem_of_mem hzE
    have hk0 : k ≠ 0 := by rintro rfl; exact hz0 hkeq.symm
    have hk1 : k ≠ 1 := by rintro rfl; exact hzu hkeq.symm
    have hkn : k ≠ E.length - 1 := fun hc => hzv (hkeq ▸ hEnd.getElem_inj_iff.mpr hc)
    have hnadj : ¬ (completePairAuxGraph G p X pn)ᶜ.Adj (E[0]'(by omega)) (E[k]'hk) := by
      rw [hole_adj_head_iff hE hE5 hk]; omega
    rw [hEy, hkeq] at hnadj
    by_contra hcon
    exact hnadj ⟨by simp, fun hadj => hcon ((completePairAuxGraph_adj_inr_inl z ()).mp hadj)⟩
  exact ⟨u, v, Q, hup, hvp, huX, hvX,
    fun hc => hyu ((completePairAuxGraph_adj_inr_inl u ()).mpr (Or.inr hc)),
    fun hc => hyv ((completePairAuxGraph_adj_inr_inl v ()).mpr (Or.inr hc)),
    hadjuv, hQanti, by omega, hQodd, hQmemW, hQint⟩

/-- Two adjacent vertices `u, v ∈ p \ {pn}` on a path `p` of length at least four, with one
adjacent to `pn`, are both distinct from and nonadjacent to `p₁`. -/
private theorem ends_far_from_head_of_adj_last {G : SimpleGraph V} {p : List V} {p₁ pn u v : V}
    (hp : IsPathList G p) (hm5 : 5 ≤ p.length)
    (hhead : p.head? = some p₁) (hlast : p.getLast? = some pn)
    (hup : u ∈ p) (hvp : v ∈ p) (hupn : u ≠ pn) (hvpn : v ≠ pn)
    (hadjuv : G.Adj u v) (hpnuv : G.Adj pn u ∨ G.Adj pn v) :
    u ≠ p₁ ∧ v ≠ p₁ ∧ ¬ G.Adj p₁ u ∧ ¬ G.Adj p₁ v := by
  have hp0 : p[0]'(by omega) = p₁ := getElem_zero_of_head? hhead (by omega)
  have hplast : p[p.length - 1]'(by omega) = pn := getElem_last_of_getLast? hlast (by omega)
  obtain ⟨i, hi, hieq⟩ := List.getElem_of_mem hup
  obtain ⟨j, hj, hjeq⟩ := List.getElem_of_mem hvp
  have hij : i + 1 = j ∨ j + 1 = i := (hp.adj_iff hi hj).mp (by rw [hieq, hjeq]; exact hadjuv)
  have hine : i ≠ p.length - 1 := fun hc =>
    hupn (by rw [← hieq, ← hplast]; exact hp.nodup.getElem_inj_iff.mpr hc)
  have hjne : j ≠ p.length - 1 := fun hc =>
    hvpn (by rw [← hjeq, ← hplast]; exact hp.nodup.getElem_inj_iff.mpr hc)
  have hpn2 : i = p.length - 2 ∨ j = p.length - 2 := by
    rcases hpnuv with h | h
    · left;
        have := (hp.adj_iff (i := p.length - 1)
            (j := i) (by omega) hi).mp (by rw [hplast, hieq]; exact h)
      omega
    · right;
        have := (hp.adj_iff (i := p.length - 1)
            (j := j) (by omega) hj).mp (by rw [hplast, hjeq]; exact h)
      omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← hieq, ← hp0]; intro hc; exact absurd (hp.nodup.getElem_inj_iff.mp hc) (by omega)
  · rw [← hjeq, ← hp0]; intro hc; exact absurd (hp.nodup.getElem_inj_iff.mp hc) (by omega)
  · rw [← hp0, ← hieq];
      intro hadj; have := (hp.adj_iff (i := 0) (j := i) (by omega) hi).mp hadj; omega
  · rw [← hp0, ← hjeq];
      intro hadj; have := (hp.adj_iff (i := 0) (j := j) (by omega) hj).mp hadj; omega

end Helpers

section Main

/-- Let `G` be Berge, let `X` and `Y` be disjoint nonempty anticonnected sets complete to each
other, and let `P = p₁-⋯-pₙ` be a path off `X ∪ Y`, such that `p₁` is the only
`X`-complete vertex of `P` and `pₙ` is the only `Y`-complete vertex of `P`. If `P` has length at
least four, the auxiliary graph has no odd antihole. -/
theorem false_of_odd_antihole_auxGraph {V : Type*}
    {G : SimpleGraph V} (hG : IsBerge G) {X Y : Set V}
    (hXY : Disjoint X Y) (hXa : AnticonnectedSet G X) (hYa : AnticonnectedSet G Y)
    (hcompl : G.IsCompleteBetween X Y)
    {p : List V} {p₁ pn : V} (hp : IsPathList G p) (hpXY : ∀ w ∈ p, w ∉ X ∪ Y)
    (h4 : 4 ≤ pathLength p)
    (hhead : p.head? = some p₁) (hlast : p.getLast? = some pn)
    (hXuniq : ∀ w ∈ p, (VertexComplete G w X ↔ w = p₁))
    (hYuniq : ∀ w ∈ p, (VertexComplete G w Y ↔ w = pn))
    {D : List (V ⊕ Unit)} (hD : IsHoleList (completePairAuxGraph G p X pn)ᶜ D)
    (hDodd : Odd (holeLength D)) :
    False := by
  classical
  have hm5 : 5 ≤ p.length := by have := length_eq_pathLength_add_one hp; omega
  have hpX : ∀ w ∈ p, w ∉ X := fun w hw hc => hpXY w hw (Or.inl hc)
  have hpY : ∀ w ∈ p, w ∉ Y := fun w hw hc => hpXY w hw (Or.inr hc)
  have hXnY : ∀ x ∈ X, x ∉ Y := fun x hx hc => (Set.disjoint_left.mp hXY) hx hc
  have hp₁mem : p₁ ∈ p := mem_of_head?_eq_some hhead
  have hpnmem : pn ∈ p := mem_of_getLast?_eq_some hlast
  have hpnY : VertexComplete G pn Y := (hYuniq pn hpnmem).mpr rfl
  have hp₁X : VertexComplete G p₁ X := (hXuniq p₁ hp₁mem).mpr rfl
  obtain ⟨u, v, Q, hup, hvp, _, _, hupn, hvpn, hadjuv, hQanti, hQ3, hQodd, hQmemW, hQint⟩ :=
    exists_odd_antipath_of_aux_antihole hG hpnmem hD hDodd
  have hnbrY : ∀ w ∈ p, w ≠ pn → ∃ y₀ ∈ Y, ¬ G.Adj w y₀ := fun w hw hne => by
    by_contra hcon; push Not at hcon; exact hne ((hYuniq w hw).mp hcon)
  obtain ⟨R, hR, hRint⟩ := exists_antipath_interior_in hYa
    (hpY u hup) (hpY v hvp) (hnbrY u hup hupn) (hnbrY v hvp hvpn)
  have hR3 : 3 ≤ R.length := three_le_length_of_antipath_adj hR hadjuv
  have hRodd : Odd (pathLength R) := by
    have hdisjQR : ∀ x ∈ Q, x ∉ interior R := fun x hx hc =>
      (hQmemW x hx).elim (fun h => hpY x h (hRint x hc)) (fun h => hXnY x h (hRint x hc))
    have hcrQR : ∀ x ∈ interior Q, ∀ z ∈ interior R, G.Adj x z := fun x hx z hz =>
      (hQint x hx).elim (fun h => hcompl h (hRint z hz)) (fun h => h ▸ hpnY z (hRint z hz))
    obtain ⟨hhole1, hlen1⟩ := glue_antihole hQanti hR hQ3 hR3 hdisjQR hcrQR
    have heven1 := hG.even_of_isHoleList_compl hhole1
    rw [hlen1, Nat.even_iff] at heven1; rw [Nat.odd_iff] at hQodd ⊢; omega
  have hpnuv : G.Adj pn u ∨ G.Adj pn v := by
    by_contra hcon; push Not at hcon
    have hpnR : pn ∉ R := fun hc => by
      by_cases h1 : pn = u
      · exact hupn h1.symm
      by_cases h2 : pn = v
      · exact hvpn h2.symm
      exact hpY pn hpnmem (hRint pn ((mem_interior_iff_of_pathFrom hR).mpr ⟨hc, h1, h2⟩))
    obtain ⟨hhole2, hlen2⟩ :=
      close_antipath hR hR3 hpnR hcon.1 hcon.2 (fun z hz => hpnY z (hRint z hz))
    have heven2 := hG.even_of_isHoleList_compl hhole2
    rw [hlen2, Nat.even_iff] at heven2; rw [Nat.odd_iff] at hRodd; omega
  obtain ⟨hup₁, hvp₁, hnp₁u, hnp₁v⟩ :=
    ends_far_from_head_of_adj_last hp hm5 hhead hlast hup hvp hupn hvpn hadjuv hpnuv
  have hnbrX : ∀ w ∈ p, w ≠ p₁ → ∃ x ∈ X, ¬ G.Adj w x := fun w hw hne => by
    by_contra hcon; push Not at hcon; exact hne ((hXuniq w hw).mp hcon)
  obtain ⟨S, hS, hSint⟩ := exists_antipath_interior_in hXa
    (hpX u hup) (hpX v hvp) (hnbrX u hup hup₁) (hnbrX v hvp hvp₁)
  have hS3 : 3 ≤ S.length := three_le_length_of_antipath_adj hS hadjuv
  have hSodd : Odd (pathLength S) := by
    have hdisjSR : ∀ x ∈ S, x ∉ interior R := fun x hx hc => by
      by_cases h1 : x = u
      · exact hpY u hup (h1 ▸ hRint x hc)
      by_cases h2 : x = v
      · exact hpY v hvp (h2 ▸ hRint x hc)
      exact hXnY x (hSint x ((mem_interior_iff_of_pathFrom hS).mpr ⟨hx, h1, h2⟩)) (hRint x hc)
    obtain ⟨hhole3, hlen3⟩ :=
      glue_antihole hS hR hS3 hR3 hdisjSR (fun x hx z hz => hcompl (hSint x hx) (hRint z hz))
    have heven3 := hG.even_of_isHoleList_compl hhole3
    rw [hlen3, Nat.even_iff] at heven3; rw [Nat.odd_iff] at hRodd ⊢; omega
  have hp₁S : p₁ ∉ S := fun hc => by
    by_cases h1 : p₁ = u
    · exact hup₁ h1.symm
    by_cases h2 : p₁ = v
    · exact hvp₁ h2.symm
    exact hpX p₁ hp₁mem (hSint p₁ ((mem_interior_iff_of_pathFrom hS).mpr ⟨hc, h1, h2⟩))
  obtain ⟨hhole4, hlen4⟩ :=
    close_antipath hS hS3 hp₁S hnp₁u hnp₁v (fun z hz => hp₁X z (hSint z hz))
  have heven4 := hG.even_of_isHoleList_compl hhole4
  rw [hlen4, Nat.even_iff] at heven4; rw [Nat.odd_iff] at hSodd; omega

end Main

end PaperLib.PerfectGraph

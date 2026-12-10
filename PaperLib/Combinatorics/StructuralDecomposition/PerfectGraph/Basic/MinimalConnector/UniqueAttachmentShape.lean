/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.MinimalConnector.Shapes
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.ConnectedUnion
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.MinimalConnector.UniqueWitness
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.PathExtraction
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.PathGlue
import Mathlib.Tactic.TypeStar
import Cslib.Tactic.Membership

/-!
# The shape of a minimal connector

Let `F` be a minimum connected set meeting three sets `N 0, N 1, N 2`, with `v i ∈ F ∩ N i`
distinct. Suppose `F` is the union of a path `Q` from `v 0` to `v 1` and a path `R` from `v 2` to a
vertex `z` of `Q`, where `R` meets `Q` only in `z` and the vertex of `R` before `z` sees only `z` on
`Q`. This file shows that `F` then has one of the two standard shapes: a spider with three legs, or
a path through it whose ends lie in two of the sets.

## Main results

* `spider_or_throughPath_of_unique_attachment`: the two shapes

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

private theorem pathSet_sdiff_first
    {V : Type*} {G : SimpleGraph V} {p : List V} {a b : V}
    (hp : IsPathFrom G p a b) (hlen : 2 ≤ p.length) :
    ConnectedSet G ({w : V | w ∈ p} \ {a}) := by
  rcases p with _ | ⟨x, t⟩
  · simp at hlen
  · have hxa : x = a := by simpa using hp.2.1
    subst x
    have hnt : a ∉ t := (List.nodup_cons.mp hp.nodup).1
    have ht : IsPathList G t := by
      have htpos : 0 < t.length := by
        simp only [List.length_cons] at hlen
        omega
      simpa using isPathList_drop hp.1 (k := 1) (by
        simpa using htpos)
    convert
        connectedSet_setOf_mem_of_isPathList
        ht using 1
    ext w
    simp only [Set.mem_sdiff, Set.mem_ofPred_eq, Set.mem_singleton_iff, List.mem_cons]
    constructor
    · rintro ⟨hw, hwa⟩
      rcases hw with hwa' | hw
      · exact absurd hwa' hwa
      · exact hw
    · intro hw
      exact ⟨Or.inr hw, fun h => hnt (h ▸ hw)⟩

private theorem pathSet_sdiff_last
    {V : Type*} {G : SimpleGraph V} {p : List V} {a b : V}
    (hp : IsPathFrom G p a b) (hlen : 2 ≤ p.length) :
    ConnectedSet G ({w : V | w ∈ p} \ {b}) := by
  have hr := isPathFrom_reverse hp
  have hc := pathSet_sdiff_first hr (by simpa using hlen)
  simpa using hc

private theorem pathFrom_dropLast
    {V : Type*} {G : SimpleGraph V} {p : List V} {a b : V}
    (hp : IsPathFrom G p a b) (hlen : 2 ≤ p.length) :
    IsPathFrom G p.dropLast a (p[p.length - 2]'(by omega)) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [List.dropLast_eq_take]
    exact isPathList_take hp.1 (by omega)
  · have h0 : p[0]'(by omega) = a :=
      getElem_zero_of_head? hp.2.1 (by omega)
    have hh := head?_slice p
      (i := 0) (j := p.length - 2) (by omega) (by omega)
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

/-- An end case of `spider_or_throughPath_of_unique_attachment`. Suppose `R` without its last
vertex reaches `Q'` only at the first vertex `v k` of `Q'`, where `Q'` is a path from `v k` to `v j`
with the same vertices as `Q`. Then `R` without its last vertex, followed by `Q'`, is a path through
`F` from `v 2` to `v j` that meets `N k`. -/
private theorem throughPath_of_attach_end
    {V : Type*} [Finite V] {G : SimpleGraph V} {F : Set V} {N : Fin 3 → Set V} {v : Fin 3 → V}
    (hv : ∀ i : Fin 3, v i ∈ F ∧ v i ∈ N i)
    (hpair : ∀ i j : Fin 3, i ≠ j → v i ≠ v j)
    (hmin : ∀ S : Set V, S ⊆ F → ConnectedSet G S →
      (∀ i : Fin 3, ∃ x ∈ S, x ∈ N i) → F.ncard ≤ S.ncard)
    {Q R Q' : List V} {z : V} {j k : Fin 3} (h2j : (2 : Fin 3) ≠ j) (h2k : (2 : Fin 3) ≠ k)
    (hjk : j ≠ k) (hR : IsPathFrom G R (v 2) z) (hzQ : z ∈ Q)
    (hcover : F = {w : V | w ∈ Q} ∪ {w : V | w ∈ R})
    (hQ' : IsPathFrom G Q' (v k) (v j)) (hQ'mem : ∀ w, w ∈ Q' ↔ w ∈ Q) (hQ'len : 2 ≤ Q'.length)
    {r : V} (hRpre : IsPathFrom G R.dropLast (v 2) r) (hdisj : ∀ x ∈ R.dropLast, x ∉ Q')
    (hcross : ∀ x ∈ R.dropLast, ∀ y ∈ Q', (G.Adj x y ↔ (x = r ∧ y = v k))) :
    ∃ i j k : Fin 3, ∃ P : List V, ∃ a b : V, ThroughPath G F N i j k P a b := by
  have hT := glue_path hRpre hQ' hdisj hcross
  have hTcover : F = {w : V | w ∈ R.dropLast ++ Q'} := by
    rw [hcover]
    ext w
    simp only [Set.mem_union, Set.mem_ofPred_eq, List.mem_append, hQ'mem]
    constructor
    · rintro (hwQ | hwR)
      · exact Or.inr hwQ
      · by_cases hwz : w = z
        · subst w
          exact Or.inr hzQ
        · refine Or.inl (List.mem_dropLast_of_mem_of_ne_getLast hwR ?_)
          have hget : R.getLast (path_ne_nil hR.1) = z := by
            rw [← Option.some_inj, ← List.getLast?_eq_some_getLast]
            exact hR.2.2
          simpa [hget] using hwz
    · rintro (hwR | hwQ)
      · exact Or.inr (List.mem_of_mem_dropLast hwR)
      · exact Or.inl hwQ
  have hlen : 2 ≤ (R.dropLast ++ Q').length := by
    simp only [List.length_append]
    omega
  have hfirst : ConnectedSet G (F \ {v 2}) := by
    rw [hTcover]
    exact pathSet_sdiff_first hT hlen
  have hlast : ConnectedSet G (F \ {v j}) := by
    rw [hTcover]
    exact pathSet_sdiff_last hT hlen
  refine ⟨2, j, k, R.dropLast ++ Q', v 2, v j, h2j, h2k, hjk, hT, ?_, (hv 2).2, (hv j).2,
    eq_witness_of_connected_delete G F N v hv hpair hmin 2 hfirst,
    eq_witness_of_connected_delete G F N v hv hpair hmin j hlast, v k, ?_, (hv k).2⟩
  · intro w hw
    rw [hTcover]
    exact hw
  · exact List.mem_append_right _ (mem_of_head?_eq_some hQ'.2.1)

/-- Two vertices of a path `Q`, one in `Q.take (s + 1)` and one in `Q.drop s`, neither equal to
`z = Q[s]`, are distinct and nonadjacent, since their indices differ by at least two. -/
private theorem sep_take_drop {V : Type*} {G : SimpleGraph V} {Q : List V} {u w z : V} {s : ℕ}
    (hQ : IsPathFrom G Q u w) (hs : s < Q.length) (hzs : z = Q[s]'hs) :
    ∀ a ∈ Q.take (s + 1), ∀ b ∈ (Q.drop s).reverse,
      a ≠ z → b ≠ z → a ≠ b ∧ ¬ G.Adj a b := by
  intro a ha b hb haz hbz
  obtain ⟨ia, hia, hea⟩ := List.mem_iff_getElem.mp ha
  have hiaQ : ia < Q.length := by
    rw [List.length_take] at hia
    omega
  have heaQ : Q[ia]'hiaQ = a := by
    simpa only [List.getElem_take] using hea
  have hb' : b ∈ Q.drop s := by simpa using hb
  obtain ⟨ib, hib, heb⟩ := List.mem_iff_getElem.mp hb'
  have hibQ : s + ib < Q.length := by
    simp only [List.length_drop] at hib
    omega
  have hebQ : Q[s + ib]'hibQ = b := by
    simpa only [List.getElem_drop] using heb
  have hiale : ia ≤ s := by rw [List.length_take] at hia; omega
  have hiane : ia ≠ s := by
    intro he
    apply haz
    have heq : Q[ia]'hiaQ = Q[s]'hs := hQ.nodup.getElem_inj_iff.mpr he
    exact heaQ.symm.trans (heq.trans hzs.symm)
  have hibpos : 0 < ib := by
    by_contra hc
    have he : ib = 0 := by omega
    apply hbz
    have heq : Q[s + ib]'hibQ = Q[s]'hs :=
      hQ.nodup.getElem_inj_iff.mpr (by omega)
    exact hebQ.symm.trans (heq.trans hzs.symm)
  constructor
  · intro he
    have hi := hQ.nodup.getElem_inj_iff.mp (heaQ.trans (he.trans hebQ.symm))
    omega
  · intro hadj
    have hadj' : G.Adj (Q[ia]'hiaQ) (Q[s + ib]'hibQ) := by
      simpa [heaQ, hebQ] using hadj
    rcases (path_adj_iff hQ.1 hiaQ hibQ).mp hadj'
        with h | h
    · omega
    · omega

/-- Let `R` be a path ending at `z = Q[s]` that meets `Q` only in `z`, where only the second to last
vertex of `R` has a neighbour on `Q`, namely `Q[s]`. Then a vertex of `R` and a vertex of `Q`,
neither equal to `z`, are distinct and nonadjacent. -/
private theorem sep_leg_path {V : Type*} {G : SimpleGraph V} {Q R : List V} {u z : V} {s : ℕ}
    (hQnd : Q.Nodup) (hR : IsPathFrom G R u z) (hRlen : 2 ≤ R.length)
    (hinter : {w : V | w ∈ R} ∩ {w : V | w ∈ Q} = {z})
    (hclean : ∀ (t d : ℕ) (ht : t + 2 < R.length) (hd : d < Q.length),
      ¬ G.Adj (R[t]'(by omega)) (Q[d]'hd)) (hs : s < Q.length) (hzs : z = Q[s]'hs)
    (hattach : ∀ (d : ℕ) (hd : d < Q.length), G.Adj (R[R.length - 2]'(by omega)) (Q[d]'hd) ↔ d = s)
    (hRz : R[R.length - 1]'(by omega) = z) :
    ∀ a ∈ R, ∀ b ∈ Q, a ≠ z → b ≠ z → a ≠ b ∧ ¬ G.Adj a b := by
  intro a ha b hb haz hbz
  obtain ⟨ia, hia, hea⟩ := List.mem_iff_getElem.mp ha
  obtain ⟨ib, hib, heb⟩ := List.mem_iff_getElem.mp hb
  have hianlast : ia ≠ R.length - 1 := by
    intro he
    apply haz
    have heq : R[ia]'hia = R[R.length - 1]'(by omega) :=
      hR.nodup.getElem_inj_iff.mpr he
    exact hea.symm.trans (heq.trans hRz)
  have hiaBefore : ia < R.length - 1 := by omega
  have hibne : ib ≠ s := by
    intro he
    apply hbz
    have heq : Q[ib]'hib = Q[s]'hs := hQnd.getElem_inj_iff.mpr he
    exact heb.symm.trans (heq.trans hzs.symm)
  constructor
  · intro heab
    have hi : a ∈ ({w : V | w ∈ R} ∩ {w : V | w ∈ Q}) := ⟨ha, heab ▸ hb⟩
    rw [hinter] at hi
    exact haz (by simpa using hi)
  · by_cases hiy : ia = R.length - 2
    · intro hadj
      have hadj' : G.Adj (R[R.length - 2]'(by omega)) (Q[ib]'hib) := by
        simpa [← hea, ← heb, hiy] using hadj
      exact hibne ((hattach ib hib).mp hadj')
    · have hiClean : ia + 2 < R.length := by omega
      intro hadj
      apply hclean ia ib hiClean hib
      simpa [hea, heb] using hadj

/-- A vertex `z = Q[s]` with `0 < s < |Q| - 1` of a path `Q` from `a` to `b` is neither `a` nor
`b`, since the vertices of a path are distinct. -/
private theorem ne_ends_of_getElem_interior {V : Type*} {G : SimpleGraph V} {Q : List V} {a b z : V}
    {s : ℕ} (hQ : IsPathFrom G Q a b) (hs : s < Q.length) (hzs : z = Q[s]'hs) (hspos : 0 < s)
    (hsint : s + 1 < Q.length) : z ≠ a ∧ z ≠ b := by
  constructor
  · intro he
    have h0 := getElem_zero_of_head? hQ.2.1 (by omega)
    have he' : Q[s]'hs = Q[0]'(by omega) := by rw [← hzs, he, ← h0]
    have := hQ.nodup.getElem_inj_iff.mp he'
    omega
  · intro he
    have hlast := getElem_last_of_getLast? hQ.2.2 (by omega)
    have he' : Q[s]'hs = Q[Q.length - 1]'(by omega) := by rw [← hzs, he, ← hlast]
    have := hQ.nodup.getElem_inj_iff.mp he'
    omega

/-- Splitting a path `Q` from `a` to `b` at an interior vertex `z = Q[s]` gives a path from `a` to
`z` and, reversed, a path from `b` to `z`. -/
private theorem isPathFrom_take_and_drop_reverse {V : Type*} {G : SimpleGraph V} {Q : List V}
    {a b z : V} {s : ℕ} (hQ : IsPathFrom G Q a b) (hs : s < Q.length) (hzs : z = Q[s]'hs)
    (hspos : 0 < s) (hsint : s + 1 < Q.length) :
    IsPathFrom G (Q.take (s + 1)) a z ∧ IsPathFrom G (Q.drop s).reverse b z := by
  constructor
  · have hp := isPathFrom_slice hQ.1 (i := 0) (j := s) hspos hs
    have h0 := getElem_zero_of_head? hQ.2.1 (by omega)
    simpa [h0, ← hzs] using hp
  · have hp := isPathFrom_slice hQ.1 (i := s) (j := Q.length - 1) (by omega) (by omega)
    have hlast := getElem_last_of_getLast? hQ.2.2 (by omega)
    have hpr := isPathFrom_reverse hp
    have he : Q.length - 1 - s + 1 = (Q.drop s).length := by
      simp only [List.length_drop]
      omega
    rw [he, List.take_length] at hpr
    simpa [hlast, ← hzs] using hpr

/-- The interior case of `spider_or_throughPath_of_unique_attachment`: `z` is neither end of `Q`.
Then `F` is a spider with centre `z`, whose legs are the two parts of `Q` and the path `R`. -/
private theorem spider_of_attach_interior {V : Type*} [Finite V] {G : SimpleGraph V} {F : Set V}
    {N : Fin 3 → Set V} {v : Fin 3 → V} (hv : ∀ i : Fin 3, v i ∈ F ∧ v i ∈ N i)
    (hpair : ∀ i j : Fin 3, i ≠ j → v i ≠ v j)
    (hmin : ∀ S : Set V, S ⊆ F → ConnectedSet G S → (∀ i : Fin 3, ∃ x ∈ S, x ∈ N i) →
      F.ncard ≤ S.ncard) {Q R : List V} {z : V} {s : ℕ} (hQ : IsPathFrom G Q (v 0) (v 1))
    (hQF : ∀ w ∈ Q, w ∈ F) (hR : IsPathFrom G R (v 2) z) (hRF : ∀ w ∈ R, w ∈ F) (hv2Q : v 2 ∉ Q)
    (hzQ : z ∈ Q) (hRlen : 2 ≤ R.length) (hinter : {w : V | w ∈ R} ∩ {w : V | w ∈ Q} = {z})
    (hcover : F = {w : V | w ∈ Q} ∪ {w : V | w ∈ R})
    (hclean : ∀ (t d : ℕ) (ht : t + 2 < R.length) (hd : d < Q.length),
      ¬ G.Adj (R[t]'(by omega)) (Q[d]'hd)) (hs : s < Q.length) (hzs : z = Q[s]'hs)
    (hattach : ∀ (d : ℕ) (hd : d < Q.length), G.Adj (R[R.length - 2]'(by omega)) (Q[d]'hd) ↔ d = s)
    (hQlen : 2 ≤ Q.length) (hRz : R[R.length - 1]'(by omega) = z) (hspos : 0 < s)
    (hsint : s + 1 < Q.length) : ∃ u : V, ∃ P : Fin 3 → List V, Spider G F N v u P := by
  classical
  obtain ⟨hz0, hz1⟩ := ne_ends_of_getElem_interior hQ hs hzs hspos hsint
  have hz2 : z ≠ v 2 := by
    intro he
    apply hv2Q
    rw [← he]
    exact hzQ
  have hv0R : v 0 ∉ R := by
    intro hvR
    have hvQ := mem_of_head?_eq_some hQ.2.1
    have hi : v 0 ∈ ({w : V | w ∈ R} ∩ {w : V | w ∈ Q}) := ⟨hvR, hvQ⟩
    rw [hinter] at hi
    have heq : v 0 = z := by simpa using hi
    exact hz0 heq.symm
  have hv1R : v 1 ∉ R := by
    intro hvR
    have hvQ := mem_of_getLast?_eq_some hQ.2.2
    have hi : v 1 ∈ ({w : V | w ∈ R} ∩ {w : V | w ∈ Q}) := ⟨hvR, hvQ⟩
    rw [hinter] at hi
    have heq : v 1 = z := by simpa using hi
    exact hz1 heq.symm
  have hRconn : ConnectedSet G {w : V | w ∈ R} :=
    connectedSet_setOf_mem_of_isPathList hR.1
  have hzR : z ∈ R := mem_of_getLast?_eq_some hR.2.2
  have hdel0 : ConnectedSet G (F \ {v 0}) := by
    rw [hcover, Set.union_sdiff_distrib,
      Set.sdiff_singleton_eq_self (s := {w : V | w ∈ R}) hv0R]
    exact connectedSet_union (pathSet_sdiff_first hQ hQlen) hRconn
      (Or.inl ⟨z, ⟨hzQ, hz0⟩, hzR⟩)
  have hdel1 : ConnectedSet G (F \ {v 1}) := by
    rw [hcover, Set.union_sdiff_distrib,
      Set.sdiff_singleton_eq_self (s := {w : V | w ∈ R}) hv1R]
    exact connectedSet_union (pathSet_sdiff_last hQ hQlen) hRconn
      (Or.inl ⟨z, ⟨hzQ, hz1⟩, hzR⟩)
  have hdel2 : ConnectedSet G (F \ {v 2}) := by
    rw [hcover, Set.union_sdiff_distrib,
      Set.sdiff_singleton_eq_self (s := {w : V | w ∈ Q}) hv2Q]
    exact connectedSet_union (connectedSet_setOf_mem_of_isPathList hQ.1)
      (pathSet_sdiff_first hR hRlen) (Or.inl ⟨z, hzQ, ⟨hzR, hz2⟩⟩)
  have huniq : ∀ i : Fin 3, ∀ w ∈ F, w ∈ N i → w = v i := by
    intro i
    fin_cases i
    · exact eq_witness_of_connected_delete
        G F N v hv hpair hmin 0 hdel0
    · exact eq_witness_of_connected_delete
        G F N v hv hpair hmin 1 hdel1
    · exact eq_witness_of_connected_delete
        G F N v hv hpair hmin 2 hdel2
  obtain ⟨hP0, hP1⟩ := isPathFrom_take_and_drop_reverse hQ hs hzs hspos hsint
  have hsepQ : ∀ a ∈ Q.take (s + 1), ∀ b ∈ (Q.drop s).reverse,
      a ≠ z → b ≠ z → a ≠ b ∧ ¬ G.Adj a b := sep_take_drop hQ hs hzs
  have hsepRQ : ∀ a ∈ R, ∀ b ∈ Q, a ≠ z → b ≠ z → a ≠ b ∧ ¬ G.Adj a b :=
    sep_leg_path hQ.nodup hR hRlen hinter hclean hs hzs hattach hRz
  refine ⟨z, fun i => if i = 0 then Q.take (s + 1)
    else if i = 1 then (Q.drop s).reverse else R, ?_⟩
  refine ⟨fun i => (hv i).2, huniq, ?_, ?_, ?_, ?_⟩
  · intro i
    fin_cases i <;> simp [hz0, hz1, hz2]
  · intro i
    fin_cases i
    · simpa using hP0
    · simpa using hP1
    · simpa using hR
  · intro i w hw
    fin_cases i
    · apply hQF w
      exact (List.take_sublist (s + 1) Q).subset (by simpa using hw)
    · apply hQF w
      exact (List.drop_sublist s Q).subset (by simpa using hw)
    · exact hRF w (by simpa using hw)
  · intro i j hij a ha b hb haz hbz
    fin_cases i <;> fin_cases j
    all_goals simp only [Fin.zero_eta, Fin.isValue, ↓reduceIte] at ha hb
    all_goals try { exact absurd rfl hij }
    · exact hsepQ a ha b hb haz hbz
    · have h := hsepRQ b hb a ((List.take_sublist (s + 1) Q).subset ha) hbz haz
      exact ⟨h.1.symm, fun hadj => h.2 hadj.symm⟩
    · have h := hsepQ b hb a ha hbz haz
      exact ⟨h.1.symm, fun hadj => h.2 hadj.symm⟩
    · have h := hsepRQ b hb a ((List.drop_sublist s Q).subset (by simpa using ha)) hbz haz
      exact ⟨h.1.symm, fun hadj => h.2 hadj.symm⟩
    · exact hsepRQ a ha b ((List.take_sublist (s + 1) Q).subset hb) haz hbz
    · exact hsepRQ a ha b ((List.drop_sublist s Q).subset (by simpa using hb)) haz hbz

/-- Let `F` be a connected set of minimum size meeting `N 0, N 1, N 2`, with distinct `v i ∈ F ∩ N
i`. Suppose `F` is the union of a path `Q` from `v 0` to `v 1` and a path `R` from `v 2` to `z =
Q[s]`, where `R` meets `Q` only in `z`, no vertex of `R` other than the last two has a neighbour on
`Q`, and the second to last vertex of `R` sees only `z` on `Q`. Then `F` holds a spider for `v` or a
path through `F` of the kind described by `ThroughPath`. -/
theorem spider_or_throughPath_of_unique_attachment
    {V : Type*} [Finite V]
    (G : SimpleGraph V) (F : Set V) (N : Fin 3 → Set V) (v : Fin 3 → V)
    (hv : ∀ i : Fin 3, v i ∈ F ∧ v i ∈ N i)
    (hpair : ∀ i j : Fin 3, i ≠ j → v i ≠ v j)
    (hmin : ∀ S : Set V, S ⊆ F → ConnectedSet G S →
      (∀ i : Fin 3, ∃ x ∈ S, x ∈ N i) → F.ncard ≤ S.ncard)
    (Q R : List V) (z : V) (s : ℕ)
    (hQ : IsPathFrom G Q (v 0) (v 1))
    (hQF : ∀ w ∈ Q, w ∈ F)
    (hR : IsPathFrom G R (v 2) z)
    (hRF : ∀ w ∈ R, w ∈ F)
    (hv2Q : v 2 ∉ Q)
    (hzQ : z ∈ Q)
    (hRlen : 2 ≤ R.length)
    (hinter : {w : V | w ∈ R} ∩ {w : V | w ∈ Q} = {z})
    (hcover : F = {w : V | w ∈ Q} ∪ {w : V | w ∈ R})
    (hclean : ∀ (t d : ℕ) (ht : t + 2 < R.length) (hd : d < Q.length),
      ¬ G.Adj (R[t]'(by omega)) (Q[d]'hd))
    (hs : s < Q.length)
    (hzs : z = Q[s]'hs)
    (hattach : ∀ (d : ℕ) (hd : d < Q.length),
      G.Adj (R[R.length - 2]'(by omega)) (Q[d]'hd) ↔ d = s) :
    (∃ u : V, ∃ P : Fin 3 → List V, Spider G F N v u P) ∨
    (∃ i j k : Fin 3, ∃ P : List V, ∃ a b : V, ThroughPath G F N i j k P a b) := by
  have := Fintype.ofFinite V
  classical
  have hQlen : 2 ≤ Q.length := by
    have hne := hpair 0 1 (by decide)
    by_contra hc
    have hlen : Q.length = 1 := by
      have := path_length_pos hQ.1
      omega
    obtain ⟨q, rfl⟩ := List.length_eq_one_iff.mp hlen
    have e0 : q = v 0 := by simpa using hQ.2.1
    have e1 : q = v 1 := by simpa using hQ.2.2
    exact hne (e0.symm.trans e1)
  have hRz : R[R.length - 1]'(by omega) = z :=
    getElem_last_of_getLast? hR.2.2 (by omega)
  have hRpre := pathFrom_dropLast hR hRlen
  have hcross : ∀ x ∈ R.dropLast, ∀ y ∈ Q,
      (G.Adj x y ↔ (x = R[R.length - 2]'(by omega) ∧ y = Q[s]'hs)) := by
    intro x hx y hy
    obtain ⟨t, ht, rfl⟩ := List.mem_iff_getElem.mp hx
    obtain ⟨d, hd, rfl⟩ := List.mem_iff_getElem.mp hy
    have htR : t < R.length - 1 := by simpa using ht
    simp only [List.getElem_dropLast]
    by_cases hty : t = R.length - 2
    · subst t
      rw [hattach d hd]
      constructor
      · intro h
        constructor
        · rfl
        · subst d; rfl
      · rintro ⟨-, he⟩
        exact hQ.nodup.getElem_inj_iff.mp he
    · have hlt : t + 2 < R.length := by omega
      have hn := hclean t d hlt hd
      constructor
      · exact fun hadj => absurd hadj hn
      · rintro ⟨he, -⟩
        have het := hR.nodup.getElem_inj_iff.mp he
        exact absurd het hty
  have hdisj : ∀ x ∈ R.dropLast, x ∉ Q := by
    intro x hxR hxQ
    have hxR' : x ∈ R := List.mem_of_mem_dropLast hxR
    have hxI : x ∈ ({w : V | w ∈ R} ∩ {w : V | w ∈ Q}) := ⟨hxR', hxQ⟩
    rw [hinter] at hxI
    have hxz : x = z := by simpa using hxI
    subst x
    obtain ⟨t, ht, he⟩ := List.mem_iff_getElem.mp hxR
    have htR : t < R.length - 1 := by simpa using ht
    simp only [List.getElem_dropLast] at he
    have := hR.nodup.getElem_inj_iff.mp (he.trans hRz.symm)
    omega
  by_cases hleft : s = 0
  · subst s
    have hQ0 : Q[0]'hs = v 0 := getElem_zero_of_head? hQ.2.1 hs
    right
    exact throughPath_of_attach_end hv hpair hmin (j := 1) (k := 0) (by decide) (by decide)
      (by decide) hR hzQ hcover hQ (fun _ => Iff.rfl) hQlen hRpre hdisj
      (fun x hx y hy => by simpa [hQ0] using hcross x hx y hy)
  · by_cases hright : s + 1 = Q.length
    · have hQs : Q[s]'hs = v 1 :=
        (hQ.nodup.getElem_inj_iff.mpr (by omega)).trans
          (getElem_last_of_getLast? hQ.2.2 (by omega))
      right
      exact throughPath_of_attach_end hv hpair hmin (j := 0) (k := 1) (by decide) (by decide)
        (by decide) hR hzQ hcover (isPathFrom_reverse hQ) (fun _ => List.mem_reverse)
        (by simpa using hQlen) hRpre (fun x hx hy => hdisj x hx (by simpa using hy))
        (fun x hx y hy => by simpa [hQs] using hcross x hx y (by simpa using hy))
    · left
      exact spider_of_attach_interior hv hpair hmin hQ hQF hR hRF hv2Q hzQ hRlen hinter hcover
        hclean hs hzs hattach hQlen hRz (by omega) (by omega)

end PaperLib.PerfectGraph

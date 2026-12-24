/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.StripSystem.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Indices
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Adjacency
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.StripSystem.Axioms
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.StripSystem.Dictionary.RungEnds
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.Counting
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.Datum.Compose
import Mathlib.Tactic.TypeStar

/-!
# The branch of a rung

Let a choice of rungs `R` in a `J`-strip system form a line graph `L(H)`, where `J` is 3-connected.
For an edge `uv` of `J`, this file finds the branch `B` of `H` whose edges are the vertices of the
rung `R u v`. Its length is one more than the length of the rung. The edges of `H` at its two ends
are sent into `N u` and `N v`, and at each end at most one of them is sent into the strip `S u v`.
Two helper facts are also proved: a track whose ends are branch-vertices and whose interior has none
is a branch, and two tracks with the same ends are equal when the edges of one are edges of the
other.

## Main definitions

* `otherEnd`: the other end of an edge

## Main results

* `exists_branch_of_rung_dictionary`: the branch of a rung, for a given rung-end dictionary
* `exists_branch_of_rung`: the branch of a rung
* `isBranch_of_ends_branch`: a track between branch-vertices is a branch

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

section Aux

variable {W : Type*}

private theorem otherEnd_ex (e : Sym2 W) (a : W) : ∃ b : W, a ∈ e → e = s(a, b) := by
  by_cases h : a ∈ e
  · obtain ⟨b, hb⟩ := Sym2.mem_iff_exists.mp h
    exact ⟨b, fun _ => hb⟩
  · exact ⟨a, fun hc => absurd hc h⟩

/-- The end of the edge `e` other than `a` (junk if `a ∉ e`). -/
noncomputable def otherEnd (e : Sym2 W) (a : W) : W := Classical.choose (otherEnd_ex e a)

/-- If `a` is an end of the edge `e`, then `e` joins `a` to `otherEnd e a`. -/
theorem otherEnd_spec {e : Sym2 W} {a : W} (h : a ∈ e) : e = s(a, otherEnd e a) :=
  Classical.choose_spec (otherEnd_ex e a) h

/-- Two tracks with the same first vertex, the edges of the first among the edges of the
second, agree index by index as far as the first one goes. -/
private theorem getElem?_eq_of_trackEdges_subset {p p' : List W} {x : W}
    (hnd : p.Nodup) (hnd' : p'.Nodup)
    (hh : p.head? = some x) (hh' : p'.head? = some x)
    (hsub : trackEdges p ⊆ trackEdges p') :
    ∀ i, i < p.length → p[i]? = p'[i]? := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i IH =>
    intro hi
    match i with
    | 0 =>
      rw [List.head?_eq_getElem?] at hh hh'
      rw [hh, hh']
    | (j + 1) =>
      have hj : j < p.length := by omega
      have hIHj : p[j]? = p'[j]? := IH j (by omega) hj
      have hpj : p[j]? = some (p[j]'hj) := List.getElem?_eq_getElem hj
      have hp'j : p'[j]? = some (p[j]'hj) := by rw [← hIHj, hpj]
      have hjlt' : j < p'.length := by
        by_contra hcon
        rw [List.getElem?_eq_none (by omega)] at hp'j
        simp at hp'j
      have hval : p'[j]'hjlt' = p[j]'hj := by
        have h0 := List.getElem?_eq_getElem hjlt'
        rw [h0] at hp'j
        exact Option.some_injective _ hp'j
      have hmem : s(p[j]'hj, p[j + 1]'hi) ∈ trackEdges p := ⟨j, hi, rfl⟩
      obtain ⟨k, hk, heq⟩ := hsub hmem
      rcases Sym2.eq_iff.mp heq with ⟨e1, e2⟩ | ⟨e1, e2⟩
      · have hjk : j = k := by
          have hv : p'[j]'hjlt' = p'[k]'(by omega) := by rw [hval, e1]
          exact hnd'.getElem_inj_iff.mp hv
        subst hjk
        rw [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hk, e2]
      · exfalso
        have hjk : j = k + 1 := by
          have hv : p'[j]'hjlt' = p'[k + 1]'hk := by rw [hval, e1]
          exact hnd'.getElem_inj_iff.mp hv
        have hIHk : p[k]? = p'[k]? := IH k (by omega) (by omega)
        have h1 : p'[k]'(by omega) = p[k]'(by omega) := by
          have ha := List.getElem?_eq_getElem (show k < p.length by omega)
          have hb := List.getElem?_eq_getElem (show k < p'.length by omega)
          rw [ha, hb] at hIHk
          exact (Option.some_injective _ hIHk).symm
        have hcc : p[j + 1]'hi = p[k]'(show k < p.length by omega) := by rw [e2, h1]
        have := hnd.getElem_inj_iff.mp hcc
        omega

/-- Let `p` and `p'` be lists without repeated vertices, both from `x` to `y`. If every edge of `p`
is an edge of `p'`, then `p = p'`. -/
theorem eq_of_trackEdges_subset_of_nodup {p p' : List W} {x y : W}
    (hnd : p.Nodup) (hnd' : p'.Nodup)
    (hh : p.head? = some x) (hh' : p'.head? = some x)
    (hl : p.getLast? = some y) (hl' : p'.getLast? = some y)
    (hsub : trackEdges p ⊆ trackEdges p') : p = p' := by
  have key := getElem?_eq_of_trackEdges_subset hnd hnd' hh hh' hsub
  have hpne : p ≠ [] := by
    intro hcon
    rw [hcon] at hh
    simp at hh
  have hp'ne : p' ≠ [] := by
    intro hcon
    rw [hcon] at hh'
    simp at hh'
  have hplen : 0 < p.length := List.length_pos_of_ne_nil hpne
  have hp'len : 0 < p'.length := List.length_pos_of_ne_nil hp'ne
  set m := p.length - 1 with hm
  set m' := p'.length - 1 with hm'
  have hpm : p[m]? = some y := by
    rw [List.getLast?_eq_getElem?] at hl
    exact hl
  have hp'm' : p'[m']? = some y := by
    rw [List.getLast?_eq_getElem?] at hl'
    exact hl'
  have hkm : p[m]? = p'[m]? := key m (by omega)
  have hp'm : p'[m]? = some y := by rw [← hkm, hpm]
  have hmlt' : m < p'.length := by
    by_contra hcon
    rw [List.getElem?_eq_none (by omega)] at hp'm
    simp at hp'm
  have hmm' : m = m' := by
    have e1 := List.getElem?_eq_getElem hmlt'
    have e2 := List.getElem?_eq_getElem (show m' < p'.length by omega)
    rw [e1] at hp'm
    rw [e2] at hp'm'
    have hval : p'[m]'hmlt' = p'[m']'(show m' < p'.length by omega) :=
      (Option.some_injective _ hp'm).trans (Option.some_injective _ hp'm').symm
    exact hnd'.getElem_inj_iff.mp hval
  have hlen : p.length = p'.length := by omega
  refine List.ext_getElem? ?_
  intro i
  by_cases hi : i < p.length
  · exact key i hi
  · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]

/-- **A track whose two ends are branch-vertices and whose interior contains none is a
branch.**  (Maximality: any larger such track would have a branch-vertex in its interior.) -/
theorem isBranch_of_ends_branch {H : SimpleGraph W} {q : List W} {a b : W}
    (hq : IsTrackFrom H q a b) (hab : a ≠ b)
    (hint : ∀ w ∈ interior q, w ∉ branchVertices H)
    (ha : a ∈ branchVertices H) (hb : b ∈ branchVertices H) :
    IsBranch H q := by
  refine ⟨hq.isTrackList, hint, ?_⟩
  intro q' hq' hint' hsub hverts
  have haq' : a ∈ q' := hverts a (List.mem_of_mem_head? hq.head?_eq)
  have hbq' : b ∈ q' := hverts b (List.mem_of_getLast? hq.getLast?_eq)
  have hq'ne : q' ≠ [] := hq'.1
  obtain ⟨x', hx'⟩ : ∃ x', q'.head? = some x' := by
    cases hc : q' with
    | nil => exact absurd hc hq'ne
    | cons c l => exact ⟨c, by simp⟩
  obtain ⟨y', hy'⟩ : ∃ y', q'.getLast? = some y' :=
    ⟨q'.getLast hq'ne, List.getLast?_eq_some_getLast hq'ne⟩
  have hane : a ∉ interior q' := fun hmem => hint' a hmem ha
  have hbne : b ∉ interior q' := fun hmem => hint' b hmem hb
  have ha' := mem_ends_of_mem hx' hy' haq' hane
  have hb' := mem_ends_of_mem hx' hy' hbq' hbne
  rcases ha' with rfl | rfl
  · have hby : b = y' := by
      rcases hb' with h | h
      · exact absurd h.symm hab
      · exact h
    subst hby
    have := eq_of_trackEdges_subset_of_nodup hq.nodup hq'.2.1 hq.head?_eq hx' hq.getLast?_eq hy'
        hsub
    rw [this]
  · have hbx : b = x' := by
      rcases hb' with h | h
      · exact h
      · exact absurd h.symm hab
    subst hbx
    have hrevnd : q'.reverse.Nodup := by simpa using hq'.2.1
    have hrevh : q'.reverse.head? = some a := by
      rw [List.head?_reverse]; exact hy'
    have hrevl : q'.reverse.getLast? = some b := by
      rw [List.getLast?_reverse]; exact hx'
    have hsub' : trackEdges q ⊆ trackEdges q'.reverse := by
      rw [trackEdges_reverse]; exact hsub
    have := eq_of_trackEdges_subset_of_nodup hq.nodup hrevnd hq.head?_eq hrevh hq.getLast?_eq hrevl
        hsub'
    rw [this, trackEdges_reverse]

end Aux

/-- Each vertex of the walk `wf` lies on the edge `ee i` of its index and not on the next edge. -/
private theorem walk_mem_edge_and_not_mem_next {V U W : Type*} {J : SimpleGraph U}
    {R : U → U → List V} {ι : U → W} {E : U → U → Sym2 W} {u v : U} (huv : J.Adj u v)
    (hEmemIncid : ∀ (a b : U), J.Adj a b → ι a ∈ E a b) {ee : ℕ → Sym2 W}
    (hMeet : ∀ (i : ℕ), i + 1 < (R u v).length → ∃ w ∈ ee i, w ∈ ee (i + 1))
    (hDisj : ∀ (i j : ℕ), i < (R u v).length → j < (R u v).length → ¬(i + 1 = j ∨ j + 1 = i) →
      i ≠ j → ∀ w ∈ ee i, w ∈ ee j → False) (hee0 : ee 0 = E u v) {wf : ℕ → W} (hwf0 : wf 0 = ι u)
    (hwfs : ∀ (k : ℕ), wf (k + 1) = otherEnd (ee k) (wf k))
    (hIotaU1 : 1 < (R u v).length → ι u ∉ ee 1) :
    ∀ i < (R u v).length, wf i ∈ ee i ∧ (i + 1 < (R u v).length → wf i ∉ ee (i + 1)) := by
  intro i
  induction i with
  | zero =>
    intro _
    refine ⟨?_, ?_⟩
    · rw [hwf0, hee0]; exact hEmemIncid u v huv
    · intro h1n; rw [hwf0]; exact hIotaU1 h1n
  | succ k IH =>
    intro hk1
    obtain ⟨hmem, hnot⟩ := IH (by omega)
    have hnotk : wf k ∉ ee (k + 1) := hnot hk1
    have hedgek : ee k = s(wf k, wf (k + 1)) := by
      rw [hwfs k]; exact otherEnd_spec hmem
    obtain ⟨c, hc1, hc2⟩ := hMeet k hk1
    have hcw : c = wf (k + 1) := by
      rw [hedgek] at hc1
      rcases Sym2.mem_iff.mp hc1 with h | h
      · exact absurd (by rw [← h]; exact hc2) hnotk
      · exact h
    subst hcw
    refine ⟨hc2, ?_⟩
    intro hk2 hcon
    have hmemk : wf (k + 1) ∈ ee k := by rw [hedgek]; exact Sym2.mem_mk_right _ _
    exact hDisj k (k + 2) (by omega) hk2 (by omega) (by omega) _ hmemk hcon

/-- The vertices of the walk `wf` up to the length of the rung are distinct. -/
private theorem walk_vertex_ne_of_lt {V U W : Type*} {H : SimpleGraph W} {R : U → U → List V}
    {u v : U} {ef : ℕ → ↑H.edgeSet} {ee : ℕ → Sym2 W} (heedef : ∀ (i : ℕ), ee i = ↑(ef i))
    (hefNe : ∀ (i j : ℕ), i < (R u v).length → j < (R u v).length → i ≠ j → ef i ≠ ef j)
    (hDisj : ∀ (i j : ℕ), i < (R u v).length → j < (R u v).length → ¬(i + 1 = j ∨ j + 1 = i) →
      i ≠ j → ∀ w ∈ ee i, w ∈ ee j → False) {wf : ℕ → W}
    (hinv : ∀ i < (R u v).length, wf i ∈ ee i ∧ (i + 1 < (R u v).length → wf i ∉ ee (i + 1)))
    (hwfNe : ∀ i < (R u v).length, wf i ≠ wf (i + 1))
    (hwfMemPrev : ∀ i < (R u v).length, wf (i + 1) ∈ ee i) :
    ∀ (i j : ℕ), i ≤ (R u v).length → j ≤ (R u v).length → i < j → wf i ≠ wf j := by
  intro i j hi hj hij hcon
  have hi' : i < (R u v).length := by omega
  have hjm : j - 1 < (R u v).length := by omega
  have hmem1 : wf i ∈ ee i := (hinv i hi').1
  have hmem2 : wf j ∈ ee (j - 1) := by
    have h := hwfMemPrev (j - 1) hjm
    rwa [show j - 1 + 1 = j from by omega] at h
  rw [hcon] at hmem1
  rcases Nat.lt_or_ge (i + 1) j with hlt | hge
  · by_cases hcase : j - 1 = i + 1
    · have h1 : wf j ∈ ee (i + 1) := by rwa [hcase] at hmem2
      have h2 : wf (i + 1) ∈ ee i := hwfMemPrev i hi'
      have h3 : wf (i + 1) ∈ ee (i + 1) := (hinv (i + 1) (by omega)).1
      have hneEE : ee i ≠ ee (i + 1) := by
        intro hc
        refine hefNe i (i + 1) hi' (by omega) (by omega) (Subtype.ext ?_)
        rw [← heedef i, ← heedef (i + 1), hc]
      have h4 := subsingleton_inter_of_ne hneEE hmem1 h1 h2 h3
      exact hwfNe i hi' (hcon.trans h4)
    · exact hDisj i (j - 1) hi' hjm (by omega) (by omega) _ hmem1 hmem2
  · have hji : j = i + 1 := by omega
    subst hji
    exact hwfNe i hi' hcon

/-- For every edge `vw` of `J` with `w ≠ u`, the edge `E v w` meets the last edge of the walk. -/
private theorem last_edge_meets_edges_at_far_end {V U W : Type*} {G : SimpleGraph V}
    {J : SimpleGraph U} {S : U → U → Set V} {N : U → Set V} (hSN : IsJStripSystem G J S N)
    {H : SimpleGraph W} {R : U → U → List V}
    {φ : H.lineGraph ≃g SimpleGraph.induce (⋃ a, ⋃ b, ⋃ (_ : J.Adj a b), {x | x ∈ R a b}) G}
    {E : U → U → Sym2 W} (hEedge : ∀ (u v : U), J.Adj u v → E u v ∈ H.edgeSet) {u v : U}
    (huv : J.Adj u v) {sf : (a b : U) → J.Adj a b → V}
    (hsfStrip : ∀ (a b : U) (a_1 : J.Adj a b), sf a b a_1 ∈ S a b)
    (hsfN : ∀ (a b : U) (a_1 : J.Adj a b), sf a b a_1 ∈ N a)
    (hsfφ : ∀ (a b : U) (a_1 : J.Adj a b) (he : E a b ∈ H.edgeSet), ↑(φ ⟨E a b, he⟩) = sf a b a_1)
    {s₀ t₀ : V} (hpath : IsPathFrom G (R u v) s₀ t₀) (hstrip : ∀ x ∈ R u v, x ∈ S u v)
    (hNv : ∀ x ∈ R u v, x ∈ N v ↔ x = t₀) (hn1 : 1 ≤ (R u v).length)
    (hLast : (R u v)[(R u v).length - 1] = t₀) {idx : ℕ → V}
    (hidxlt : ∀ (i : ℕ) (hi : i < (R u v).length), idx i = (R u v)[i])
    (hidxMem : ∀ (i : ℕ), idx i ∈ R u v) {ef : ℕ → ↑H.edgeSet}
    (hefφ : ∀ (i : ℕ), ↑(φ (ef i)) = idx i) {ee : ℕ → Sym2 W} (heedef : ∀ (i : ℕ), ee i = ↑(ef i))
    {B : List W} (hBlen : B.length = (R u v).length + 1) :
    ∀ (w : U), J.Adj v w → u ≠ w → ∃ z ∈ ee ((R u v).length - 1), z ∈ E v w := by
  intro w hvw hwu
  have hidxNv : idx ((R u v).length - 1) ∈ N v := by
    rw [hidxlt _ (by omega), hLast]
    have := hNv t₀ (List.mem_of_getLast? hpath.2.2)
    exact this.mpr rfl
  have hidxSvu : idx ((R u v).length - 1) ∈ S v u := by
    rw [← IsJStripSystem.symm hSN _ _ huv]
    exact hstrip _ (hidxMem _)
  have hadjG : G.Adj (idx ((R u v).length - 1)) (sf v w hvw) :=
    stripSystemNuv_complete hSN huv.symm hvw hwu
      ⟨hidxNv, hidxSvu⟩
      ⟨hsfN v w hvw, hsfStrip v w hvw⟩
  have hadjI : G.Adj (↑(φ (ef ((R u v).length - 1))))
      (↑(φ (⟨E v w, hEedge v w hvw⟩ : H.edgeSet))) := by
    rw [hefφ _, hsfφ v w hvw (hEedge v w hvw)]
    exact hadjG
  have hadjL : H.lineGraph.Adj (ef ((R u v).length - 1)) ⟨E v w, hEedge v w hvw⟩ :=
    φ.map_rel_iff.mp hadjI
  obtain ⟨-, z, hz1, hz2⟩ := SimpleGraph.lineGraph_adj_iff_exists.mp hadjL
  exact ⟨z, by rw [heedef _]; exact hz1, hz2⟩

/-- The branch-vertex `ι v` lies on the last edge of the walk. -/
private theorem far_branchVertex_mem_last_edge {V U W : Type*} {J : SimpleGraph U}
    {H : SimpleGraph W} {R : U → U → List V} {ι : U → W} {E : U → U → Sym2 W}
    (hEedge : ∀ (u v : U), J.Adj u v → E u v ∈ H.edgeSet)
    (hEinj : ∀ (u v v' : U), J.Adj u v → J.Adj u v' → E u v = E u v' → v = v') {u v : U}
    (hbip : H.IsBipartite) (hEmemIncid : ∀ (a b : U), J.Adj a b → ι a ∈ E a b) {ee : ℕ → Sym2 W}
    (heeEdge : ∀ (i : ℕ), ee i ∈ H.edgeSet) {w₁ w₂ : U} (hw12 : w₁ ≠ w₂) (hvw₁ : J.Adj v w₁)
    (hvw₂ : J.Adj v w₂) (hw₁u : u ≠ w₁) (hw₂u : u ≠ w₂)
    (hMeetEnd : ∀ (w : U), J.Adj v w → u ≠ w → ∃ z ∈ ee ((R u v).length - 1), z ∈ E v w) :
    ι v ∈ ee ((R u v).length - 1) := by
  by_contra hcon
  obtain ⟨z₁, hz₁a, hz₁b⟩ := hMeetEnd w₁ hvw₁ hw₁u
  obtain ⟨z₂, hz₂a, hz₂b⟩ := hMeetEnd w₂ hvw₂ hw₂u
  obtain ⟨x₁, hx₁⟩ := Sym2.mem_iff_exists.mp (hEmemIncid v w₁ hvw₁)
  obtain ⟨x₂, hx₂⟩ := Sym2.mem_iff_exists.mp (hEmemIncid v w₂ hvw₂)
  have hz₁x : z₁ = x₁ := by
    rw [hx₁] at hz₁b
    rcases Sym2.mem_iff.mp hz₁b with h | h
    · exact absurd (by rw [← h]; exact hz₁a) hcon
    · exact h
  have hz₂x : z₂ = x₂ := by
    rw [hx₂] at hz₂b
    rcases Sym2.mem_iff.mp hz₂b with h | h
    · exact absurd (by rw [← h]; exact hz₂a) hcon
    · exact h
  have hx12 : x₁ ≠ x₂ := by
    intro hc
    have hEE : E v w₁ = E v w₂ := by rw [hx₁, hx₂, hc]
    exact hw12 (hEinj v w₁ w₂ hvw₁ hvw₂ hEE)
  have hx₁mem : x₁ ∈ ee ((R u v).length - 1) := by rw [← hz₁x]; exact hz₁a
  have hx₂mem : x₂ ∈ ee ((R u v).length - 1) := by rw [← hz₂x]; exact hz₂a
  have heeeq : ee ((R u v).length - 1) = s(x₁, x₂) :=
    eq_sym2_of_mem_mem hx12 hx₁mem hx₂mem
  have hadj12 : H.Adj x₁ x₂ := by
    have h := heeEdge ((R u v).length - 1)
    rw [heeeq] at h
    exact h
  have hadjv1 : H.Adj (ι v) x₁ := by
    have h := hEedge v w₁ hvw₁
    rw [hx₁] at h
    exact h
  have hadjv2 : H.Adj (ι v) x₂ := by
    have h := hEedge v w₂ hvw₂
    rw [hx₂] at h
    exact h
  exact no_triangle_of_bipartite hbip hadjv1 hadj12 hadjv2

/-- The walk ends at the branch-vertex `ι v`. -/
private theorem walk_end_eq_far_branchVertex {V U W : Type*} {N : U → Set V} {R : U → U → List V}
    {ι : U → W} {u v : U} (hn1 : 1 ≤ (R u v).length) {idx : ℕ → V}
    (hkeyNv : ∀ i < (R u v).length, idx i ∈ N v → i = (R u v).length - 1) {ee : ℕ → Sym2 W}
    (hstepN : ∀ (a : U), ∀ m < (R u v).length, ι a ∈ ee m → idx m ∈ N a) {wf : ℕ → W}
    (hwf0 : wf 0 = ι u) (hedge : ∀ i < (R u v).length, ee i = s(wf i, wf (i + 1)))
    (hwfMemPrev : ∀ i < (R u v).length, wf (i + 1) ∈ ee i) {B : List W}
    (hBlen : B.length = (R u v).length + 1) (hIotaVmem : ι v ∈ ee ((R u v).length - 1))
    (hιuv : ι u ≠ ι v) :
    wf (R u v).length = ι v := by
  have hedgeE : ee ((R u v).length - 1)
      = s(wf ((R u v).length - 1), wf ((R u v).length)) := by
    have h := hedge ((R u v).length - 1) (by omega)
    rwa [show (R u v).length - 1 + 1 = (R u v).length from by omega] at h
  have hmem := hIotaVmem
  rw [hedgeE] at hmem
  rcases Sym2.mem_iff.mp hmem with h | h
  · exfalso
    by_cases hnn : (R u v).length = 1
    · rw [hnn] at h
      simp only [Nat.sub_self] at h
      rw [hwf0] at h
      exact hιuv h.symm
    · have hprev : wf ((R u v).length - 1) ∈ ee ((R u v).length - 2) := by
        have h2 := hwfMemPrev ((R u v).length - 2) (by omega)
        rwa [show (R u v).length - 2 + 1 = (R u v).length - 1 from by omega] at h2
      have h3 : ι v ∈ ee ((R u v).length - 2) := by rw [h]; exact hprev
      have h4 := hkeyNv ((R u v).length - 2) (by omega)
        (hstepN v ((R u v).length - 2) (by omega) h3)
      omega
  · exact h.symm

/-- No interior vertex of the track `B` is a branch-vertex of `H`. -/
private theorem interior_not_mem_branchVertices {V U W : Type*} {N : U → Set V}
    {H : SimpleGraph W} {R : U → U → List V} {ι : U → W} (hrange : Set.range ι = branchVertices H)
    {u v : U} (hn1 : 1 ≤ (R u v).length) {idx : ℕ → V}
    (hkeyNu : ∀ i < (R u v).length, idx i ∈ N u → i = 0)
    (hkeyNv : ∀ i < (R u v).length, idx i ∈ N v → i = (R u v).length - 1) {ee : ℕ → Sym2 W}
    (hstepN : ∀ (a : U), ∀ m < (R u v).length, ι a ∈ ee m → idx m ∈ N a)
    (hstepUV : ∀ (a : U), ∀ m < (R u v).length, ι a ∈ ee m → a = u ∨ a = v) {wf : ℕ → W}
    (hinv : ∀ i < (R u v).length, wf i ∈ ee i ∧ (i + 1 < (R u v).length → wf i ∉ ee (i + 1)))
    (hwfMemPrev : ∀ i < (R u v).length, wf (i + 1) ∈ ee i) {B : List W}
    (hBlen : B.length = (R u v).length + 1) (hBget : ∀ (i : ℕ) (hi : i < B.length), B[i] = wf i) :
    ∀ w ∈ interior B, w ∉ branchVertices H := by
  intro w hw hbr
  rw [mem_interior_iff_exists_getElem_succ] at hw
  obtain ⟨j, hj, hjw⟩ := hw
  have hi1 : 1 ≤ j + 1 := by omega
  have hin : j + 1 < (R u v).length := by omega
  have hwi : w = wf (j + 1) := by rw [← hjw]; exact hBget _ _
  rw [← hrange] at hbr
  obtain ⟨a, ha⟩ := hbr
  have haw : ι a = wf (j + 1) := ha.trans hwi
  have hmemA : wf (j + 1) ∈ ee j := hwfMemPrev j (by omega)
  have hmemB : wf (j + 1) ∈ ee (j + 1) := (hinv (j + 1) hin).1
  have hau : a = u ∨ a = v := hstepUV a (j + 1) hin (by rw [haw]; exact hmemB)
  rcases hau with hau1 | hau1
  · have hNa := hstepN a (j + 1) hin (by rw [haw]; exact hmemB)
    rw [hau1] at hNa
    have := hkeyNu (j + 1) hin hNa
    omega
  · have hNa := hstepN a j (by omega) (by rw [haw]; exact hmemA)
    rw [hau1] at hNa
    have := hkeyNv j (by omega) hNa
    omega

/-- Indexing a `uv`-rung `L` by a total function `ℕ → V`, with `N u` and `N v` occurring only at
indices `0` and `L.length - 1`. -/
private theorem rung_vertex_index {V U : Type*} {G : SimpleGraph V} {N : U → Set V}
    {u v : U} {L : List V} {s₀ t₀ : V} (hpath : IsPathFrom G L s₀ t₀)
    (hNu : ∀ x ∈ L, x ∈ N u ↔ x = s₀) (hNv : ∀ x ∈ L, x ∈ N v ↔ x = t₀) :
    ∃ idx : ℕ → V,
      (∀ (i : ℕ) (hi : i < L.length), idx i = L[i]'hi) ∧
      (∀ i : ℕ, idx i ∈ L) ∧
      (∀ i : ℕ, i < L.length → idx i ∈ N u → i = 0) ∧
      (∀ i : ℕ, i < L.length → idx i ∈ N v → i = L.length - 1) := by
  have hn1 : 1 ≤ L.length := List.length_pos_of_ne_nil hpath.ne_nil
  have hLnodup : L.Nodup := hpath.nodup
  have hHead : L[0]'(by omega) = s₀ := by
    have h1 := hpath.head?_eq
    rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at h1
    exact Option.some_injective _ h1
  have hLast : L[L.length - 1]'(by omega) = t₀ := by
    have h1 := hpath.getLast?_eq
    rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at h1
    exact Option.some_injective _ h1
  let idx : ℕ → V := fun i => (L[i]?).getD (L[0]'(by omega))
  have hidxlt : ∀ (i : ℕ) (hi : i < L.length), idx i = L[i]'hi := fun i hi => by
    simp only [idx, List.getElem?_eq_getElem hi, Option.getD_some]
  have hidxMem : ∀ i : ℕ, idx i ∈ L := fun i => by
    by_cases hi : i < L.length
    · rw [hidxlt i hi]; exact List.getElem_mem hi
    · simp only [idx, List.getElem?_eq_none (show L.length ≤ i by omega), Option.getD_none]
      exact List.getElem_mem _
  refine ⟨idx, hidxlt, hidxMem, fun i hi hmem => ?_, fun i hi hmem => ?_⟩
  · have h1 : L[i]'hi = L[0]'(by omega) := by
      rw [← hidxlt i hi, (hNu (idx i) (hidxMem i)).mp hmem, hHead]
    exact hLnodup.getElem_inj_iff.mp h1
  · have h1 : L[i]'hi = L[L.length - 1]'(by omega) := by
      rw [← hidxlt i hi, (hNv (idx i) (hidxMem i)).mp hmem, hLast]
    exact hLnodup.getElem_inj_iff.mp h1

/-- Incidence, adjacency, and endpoint properties of the sequence of edges `ee` of `H` corresponding
to the vertices of a rung `R u v`. -/
private theorem rung_edge_sequence_facts {V U W : Type*} {G : SimpleGraph V} {J : SimpleGraph U}
    {S : U → U → Set V} {N : U → Set V} (hSN : IsJStripSystem G J S N)
    {H : SimpleGraph W} {R : U → U → List V}
    {φ : H.lineGraph ≃g G.induce (⋃ (a : U) (b : U) (_ : J.Adj a b), {x : V | x ∈ R a b})}
    {ι : U → W} {E : U → U → Sym2 W}
    (hEedge : ∀ u v : U, J.Adj u v → E u v ∈ H.edgeSet)
    (hincid : ∀ u : U, H.incidenceSet (ι u) = {e : Sym2 W | ∃ v : U, J.Adj u v ∧ e = E u v})
    {sf : ∀ a b : U, J.Adj a b → V}
    (hsfHead : ∀ a b : U, ∀ hab : J.Adj a b, (R a b).head? = some (sf a b hab))
    (hsfN : ∀ a b : U, ∀ hab : J.Adj a b, sf a b hab ∈ N a)
    (hsfφ : ∀ a b : U, ∀ hab : J.Adj a b, ∀ he : E a b ∈ H.edgeSet,
      (↑(φ ⟨E a b, he⟩) : V) = sf a b hab)
    {u v : U} (huv : J.Adj u v) {s₀ t₀ : V} (hpath : IsPathFrom G (R u v) s₀ t₀)
    (hstrip : ∀ x ∈ R u v, x ∈ S u v)
    {idx : ℕ → V} (hidxlt : ∀ (i : ℕ) (hi : i < (R u v).length), idx i = (R u v)[i]'hi)
    (hidxMem : ∀ i : ℕ, idx i ∈ R u v)
    {ef : ℕ → H.edgeSet} (hefφ : ∀ i : ℕ, (↑(φ (ef i)) : V) = idx i)
    {ee : ℕ → Sym2 W} (heedef : ∀ i : ℕ, ee i = ((ef i : H.edgeSet) : Sym2 W)) :
    (∀ i j : ℕ, i < (R u v).length → j < (R u v).length → i ≠ j → ef i ≠ ef j) ∧
      (∀ i : ℕ, i + 1 < (R u v).length → ∃ w : W, w ∈ ee i ∧ w ∈ ee (i + 1)) ∧
      (∀ i j : ℕ, i < (R u v).length → j < (R u v).length →
        ¬ (i + 1 = j ∨ j + 1 = i) → i ≠ j → ∀ w : W, w ∈ ee i → w ∈ ee j → False) ∧
      ee 0 = E u v ∧
      (∀ (a : U) (m : ℕ), m < (R u v).length → ι a ∈ ee m → idx m ∈ N a) ∧
      (∀ (a : U) (m : ℕ), m < (R u v).length → ι a ∈ ee m → a = u ∨ a = v) := by
  have hn1 : 1 ≤ (R u v).length := List.length_pos_of_ne_nil hpath.ne_nil
  have hLnodup : (R u v).Nodup := hpath.nodup
  have heeEdge : ∀ i : ℕ, ee i ∈ H.edgeSet := fun i => heedef i ▸ (ef i).property
  have hefNe : ∀ i j : ℕ, i < (R u v).length → j < (R u v).length → i ≠ j → ef i ≠ ef j := by
    intro i j hi hj hij hcon
    have h1 : idx i = idx j := by rw [← hefφ i, ← hefφ j, hcon]
    rw [hidxlt i hi, hidxlt j hj] at h1
    exact hij (hLnodup.getElem_inj_iff.mp h1)
  have hefAdj : ∀ i j : ℕ, i < (R u v).length → j < (R u v).length →
      (H.lineGraph.Adj (ef i) (ef j) ↔ (i + 1 = j ∨ j + 1 = i)) := by
    intro i j hi hj
    have key : H.lineGraph.Adj (ef i) (ef j) ↔ G.Adj (idx i) (idx j) := by
      constructor
      · intro h
        have h3 : G.Adj (↑(φ (ef i))) (↑(φ (ef j))) := φ.map_rel_iff.mpr h
        rwa [hefφ i, hefφ j] at h3
      · intro h
        have h3 : G.Adj (↑(φ (ef i))) (↑(φ (ef j))) := by rw [hefφ i, hefφ j]; exact h
        exact φ.map_rel_iff.mp h3
    rw [key, hidxlt i hi, hidxlt j hj]
    exact hpath.adj_iff hi hj
  have hMeet : ∀ i : ℕ, i + 1 < (R u v).length → ∃ w : W, w ∈ ee i ∧ w ∈ ee (i + 1) := by
    intro i hi
    have hadj : H.lineGraph.Adj (ef i) (ef (i + 1)) :=
      (hefAdj i (i + 1) (by omega) hi).mpr (Or.inl rfl)
    obtain ⟨-, w, hw1, hw2⟩ := SimpleGraph.lineGraph_adj_iff_exists.mp hadj
    exact ⟨w, by rw [heedef i]; exact hw1, by rw [heedef (i + 1)]; exact hw2⟩
  have hDisj : ∀ i j : ℕ, i < (R u v).length → j < (R u v).length →
      ¬ (i + 1 = j ∨ j + 1 = i) → i ≠ j → ∀ w : W, w ∈ ee i → w ∈ ee j → False := by
    intro i j hi hj hcons hne w hw1 hw2
    rw [heedef i] at hw1; rw [heedef j] at hw2
    have hadj : H.lineGraph.Adj (ef i) (ef j) :=
      SimpleGraph.lineGraph_adj_iff_exists.mpr ⟨hefNe i j hi hj hne, w, hw1, hw2⟩
    exact hcons ((hefAdj i j hi hj).mp hadj)
  have hee0 : ee 0 = E u v := by
    have h1 : idx 0 = sf u v huv := by
      have h2 : (R u v)[0]? = some (sf u v huv) := by
        rw [← List.head?_eq_getElem?]; exact hsfHead u v huv
      rw [hidxlt 0 (by omega)]
      rw [List.getElem?_eq_getElem (show 0 < (R u v).length by omega)] at h2
      exact Option.some_injective _ h2
    have h4 : φ (ef 0) = φ ⟨E u v, hEedge u v huv⟩ :=
      Subtype.ext (by rw [hefφ 0, h1, hsfφ u v huv (hEedge u v huv)])
    rw [heedef 0, φ.injective h4]
  have hstepN : ∀ (a : U) (m : ℕ), m < (R u v).length → ι a ∈ ee m → idx m ∈ N a := by
    intro a m hm hmem
    have hmem' : ee m ∈ H.incidenceSet (ι a) := ⟨heeEdge m, hmem⟩
    rw [hincid a] at hmem'
    obtain ⟨b, hb, hEq⟩ := hmem'
    have h5 : ef m = ⟨E a b, hEedge a b hb⟩ := Subtype.ext (by rw [← heedef m]; exact hEq)
    have h6 : idx m = sf a b hb := by rw [← hefφ m, h5]; exact hsfφ a b hb (hEedge a b hb)
    rw [h6]; exact hsfN a b hb
  have hstepUV : ∀ (a : U) (m : ℕ), m < (R u v).length → ι a ∈ ee m → a = u ∨ a = v := by
    intro a m hm hmem
    have hNa := hstepN a m hm hmem
    by_contra hc
    push Not at hc
    have hempty := strip_inter_N_eq_empty hSN huv hc.1 hc.2
    have : idx m ∈ S u v ∩ N a := ⟨hstrip (idx m) (hidxMem m), hNa⟩
    rw [hempty] at this
    exact this
  exact ⟨hefNe, hMeet, hDisj, hee0, hstepN, hstepUV⟩

/-- Assembles the walk `wf` into a branch `B` of `H` from `ι u` to `ι v` whose edges correspond
under `φ` to the vertices of `R u v`. -/
private theorem branch_of_walk_and_edges {V U W : Type*} {G : SimpleGraph V} {J : SimpleGraph U}
    {N : U → Set V} {H : SimpleGraph W} {R : U → U → List V}
    {φ : H.lineGraph ≃g G.induce (⋃ (a : U) (b : U) (_ : J.Adj a b), {x : V | x ∈ R a b})}
    {ι : U → W} {E : U → U → Sym2 W}
    (hιinj : Function.Injective ι) (hrange : Set.range ι = branchVertices H)
    {u v : U} (huv : J.Adj u v) (hn1 : 1 ≤ (R u v).length)
    {idx : ℕ → V} (hidxlt : ∀ (i : ℕ) (hi : i < (R u v).length), idx i = (R u v)[i]'hi)
    (hkeyNu : ∀ i : ℕ, i < (R u v).length → idx i ∈ N u → i = 0)
    (hkeyNv : ∀ i : ℕ, i < (R u v).length → idx i ∈ N v → i = (R u v).length - 1)
    {ef : ℕ → H.edgeSet} (hefφ : ∀ i : ℕ, (↑(φ (ef i)) : V) = idx i)
    {ee : ℕ → Sym2 W} (heedef : ∀ i : ℕ, ee i = ((ef i : H.edgeSet) : Sym2 W))
    (hee0 : ee 0 = E u v)
    (hstepN : ∀ (a : U) (m : ℕ), m < (R u v).length → ι a ∈ ee m → idx m ∈ N a)
    (hstepUV : ∀ (a : U) (m : ℕ), m < (R u v).length → ι a ∈ ee m → a = u ∨ a = v)
    {wf : ℕ → W} (hwf0 : wf 0 = ι u)
    (hinv : ∀ i : ℕ, i < (R u v).length →
      (wf i ∈ ee i ∧ (i + 1 < (R u v).length → wf i ∉ ee (i + 1))))
    (hedge : ∀ i : ℕ, i < (R u v).length → ee i = s(wf i, wf (i + 1)))
    (hadjW : ∀ i : ℕ, i < (R u v).length → H.Adj (wf i) (wf (i + 1)))
    (hwfMemPrev : ∀ i : ℕ, i < (R u v).length → wf (i + 1) ∈ ee i)
    (hwfInj : ∀ i j : ℕ, i ≤ (R u v).length → j ≤ (R u v).length → i < j → wf i ≠ wf j)
    (hIotaVmem : ι v ∈ ee ((R u v).length - 1)) :
    ∃ B : List W, IsBranch H B ∧ IsTrackFrom H B (ι u) (ι v) ∧
      E u v ∈ trackEdges B ∧
      {x : V | ∃ (e : Sym2 W) (he : e ∈ H.edgeSet),
        e ∈ trackEdges B ∧ x = (↑(φ ⟨e, he⟩) : V)} = {x : V | x ∈ R u v} ∧
      B.length = (R u v).length + 1 := by
  have heeEdge : ∀ i : ℕ, ee i ∈ H.edgeSet := fun i => heedef i ▸ (ef i).property
  let B : List W := List.ofFn (fun i : Fin ((R u v).length + 1) => wf (i : ℕ))
  have hBlen : B.length = (R u v).length + 1 := by simp only [B, List.length_ofFn]
  have hBget : ∀ (i : ℕ) (hi : i < B.length), B[i]'hi = wf i := fun i hi => by
    simp only [B, List.getElem_ofFn]
  have hBnodup : B.Nodup := by
    rw [List.nodup_iff_getElem?_ne_getElem?]
    intro i j hij hj hcon
    have hi : i < B.length := by omega
    rw [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj] at hcon
    have h1 := Option.some_injective _ hcon
    rw [hBget i hi, hBget j hj] at h1
    exact hwfInj i j (by omega) (by omega) hij h1
  have hBtrack : IsTrackList H B := by
    refine ⟨fun hcon => by rw [hcon] at hBlen; simp at hBlen, hBnodup, fun i hi => ?_⟩
    rw [hBget i (by omega), hBget (i + 1) hi]
    exact hadjW i (by omega)
  have hBhead : B.head? = some (ι u) := by
    have h0 : 0 < B.length := by omega
    rw [List.head?_eq_getElem?, List.getElem?_eq_getElem h0, hBget 0 h0, hwf0]
  have hBlast : B.getLast? = some (wf ((R u v).length)) := by
    have h0 : (R u v).length < B.length := by omega
    have hsub : B.length - 1 = (R u v).length := by omega
    rw [List.getLast?_eq_getElem?, hsub, List.getElem?_eq_getElem h0, hBget _ h0]
  have hιuv : ι u ≠ ι v := fun h => huv.ne (hιinj h)
  have hwfEnd : wf ((R u v).length) = ι v :=
    walk_end_eq_far_branchVertex hn1 hkeyNv hstepN hwf0 hedge hwfMemPrev hBlen hIotaVmem hιuv
  have hBint : ∀ w ∈ interior B, w ∉ branchVertices H :=
    interior_not_mem_branchVertices hrange hn1 hkeyNu hkeyNv hstepN hstepUV hinv hwfMemPrev
      hBlen hBget
  have hBfrom : IsTrackFrom H B (ι u) (ι v) := ⟨hBtrack, hBhead, by rw [hBlast, hwfEnd]⟩
  have hBbranch : IsBranch H B :=
    isBranch_of_ends_branch hBfrom hιuv hBint (hrange ▸ ⟨u, rfl⟩) (hrange ▸ ⟨v, rfl⟩)
  have htrackB : trackEdges B = {e : Sym2 W | ∃ i : ℕ, i < (R u v).length ∧ e = ee i} := by
    ext e
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact ⟨i, by omega, by rw [hBget i (by omega), hBget (i + 1) hi, hedge i (by omega)]⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨i, by omega, by rw [hBget i (by omega), hBget (i + 1) (by omega), hedge i hi]⟩
  have hφee : ∀ (i : ℕ) (hi : ee i ∈ H.edgeSet), (↑(φ ⟨ee i, hi⟩) : V) = idx i := fun i hi => by
    have hsub : (⟨ee i, hi⟩ : H.edgeSet) = ef i := Subtype.ext (heedef i)
    rw [hsub, hefφ i]
  refine ⟨B, hBbranch, hBfrom, by rw [htrackB]; exact ⟨0, by omega, hee0.symm⟩, ?_, hBlen⟩
  ext x
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨e, he, hemem, rfl⟩
    rw [htrackB] at hemem
    obtain ⟨i, hi, rfl⟩ := hemem
    rw [hφee i he, hidxlt i hi]
    exact List.getElem_mem hi
  · intro hx
    obtain ⟨i, hi, hxi⟩ := List.mem_iff_getElem.mp hx
    exact ⟨ee i, heeEdge i, by rw [htrackB]; exact ⟨i, hi, rfl⟩,
      by rw [hφee i (heeEdge i), hidxlt i hi]; exact hxi.symm⟩

/-- Let `(S, N)` be a `J`-strip system with `J` 3-connected, let a choice of rungs `R` form `L(H)`,
and let `φ`, `ι` and `E` be a rung-end dictionary, as given by `exists_rung_end_dictionary_of_iso`.
Then for every edge `uv` of `J` there is a branch `B` of `H` from `ι u` to `ι v` that contains the
edge `E u v`, such that `φ` sends the edges of `B` onto the vertices of `R u v`. Also `B` has one
more vertex than `R u v`. -/
theorem exists_branch_of_rung_dictionary {V U W : Type*} [Finite U]
    (G : SimpleGraph V) (J : SimpleGraph U) (hJ : IsKConnected J 3)
    (S : U → U → Set V) (N : U → Set V) (hSN : IsJStripSystem G J S N)
    (H : SimpleGraph W) (R : U → U → List V)
    (hForms : FormsLineGraph G J S N R H)
    (φ : H.lineGraph ≃g G.induce (⋃ (a : U) (b : U) (_ : J.Adj a b), {x : V | x ∈ R a b}))
    (ι : U → W) (E : U → U → Sym2 W)
    (hιinj : Function.Injective ι)
    (hrange : Set.range ι = branchVertices H)
    (hEedge : ∀ u v : U, J.Adj u v → E u v ∈ H.edgeSet)
    (hincid : ∀ u : U, H.incidenceSet (ι u) = {e : Sym2 W | ∃ v : U, J.Adj u v ∧ e = E u v})
    (hEinj : ∀ u v v' : U, J.Adj u v → J.Adj u v' → E u v = E u v' → v = v')
    (hEφ : ∀ u v : U, J.Adj u v → ∀ he : E u v ∈ H.edgeSet, ∀ s t : V,
        IsPathFrom G (R u v) s t → (↑(φ ⟨E u v, he⟩) : V) = s)
    (u v : U) (huv : J.Adj u v) :
    ∃ B : List W, IsBranch H B ∧ IsTrackFrom H B (ι u) (ι v) ∧
      E u v ∈ trackEdges B ∧
      {x : V | ∃ (e : Sym2 W) (he : e ∈ H.edgeSet),
        e ∈ trackEdges B ∧ x = (↑(φ ⟨e, he⟩) : V)} = {x : V | x ∈ R u v} ∧
      B.length = (R u v).length + 1 := by
  classical
  have hbip : H.IsBipartite := hForms.2.isBipartiteSubdivision.2
  have hheadData : ∀ a b : U, J.Adj a b → ∃ s : V,
      (R a b).head? = some s ∧ s ∈ R a b ∧ s ∈ S a b ∧ s ∈ N a ∧
      (∀ he : E a b ∈ H.edgeSet, (↑(φ ⟨E a b, he⟩) : V) = s) := by
    intro a b hab
    obtain ⟨-, s, t, hp, hsubs, hs, -⟩ := hForms.1 a b hab
    have hsR : s ∈ R a b := List.mem_of_mem_head? hp.head?_eq
    exact ⟨s, hp.head?_eq, hsR, hsubs s hsR, (hs s hsR).mpr rfl, fun he => hEφ a b hab he s t hp⟩
  choose! sf hsfHead hsfMem hsfStrip hsfN hsfφ using hheadData
  have hEmemIncid : ∀ a b : U, J.Adj a b → ι a ∈ E a b := fun a b hab => by
    have hmem : E a b ∈ H.incidenceSet (ι a) := by rw [hincid a]; exact ⟨b, hab, rfl⟩
    exact hmem.2
  obtain ⟨-, s₀, t₀, hpath, hstrip, hNu, hNv⟩ := hForms.1 u v huv
  have hn1 : 1 ≤ (R u v).length := List.length_pos_of_ne_nil hpath.ne_nil
  have hLast : (R u v)[(R u v).length - 1]'(by omega) = t₀ := by
    have h1 := hpath.getLast?_eq
    rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at h1
    exact Option.some_injective _ h1
  obtain ⟨idx, hidxlt, hidxMem, hkeyNu, hkeyNv⟩ := rung_vertex_index hpath hNu hNv
  have hidxK : ∀ i : ℕ,
      idx i ∈ (⋃ (a : U) (b : U) (_ : J.Adj a b), {x : V | x ∈ R a b}) := fun i => by
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq]; exact ⟨u, v, huv, hidxMem i⟩
  let ef : ℕ → H.edgeSet := fun i => φ.symm ⟨idx i, hidxK i⟩
  have hefφ : ∀ i : ℕ, (↑(φ (ef i)) : V) = idx i := fun i => by
    simp only [ef, RelIso.apply_symm_apply]
  let ee : ℕ → Sym2 W := fun i => ((ef i : H.edgeSet) : Sym2 W)
  have heeEdge : ∀ i : ℕ, ee i ∈ H.edgeSet := fun i => (ef i).property
  obtain ⟨hefNe, hMeet, hDisj, hee0, hstepN, hstepUV⟩ :=
    rung_edge_sequence_facts hSN hEedge hincid hsfHead hsfN hsfφ huv hpath hstrip hidxlt hidxMem
      hefφ (fun _ => rfl)
  let wf : ℕ → W := fun i =>
    Nat.rec (motive := fun _ => W) (ι u) (fun k acc => otherEnd (ee k) acc) i
  have hwf0 : wf 0 = ι u := rfl
  have hwfs : ∀ k : ℕ, wf (k + 1) = otherEnd (ee k) (wf k) := fun _ => rfl
  have hIotaU1 : 1 < (R u v).length → ι u ∉ ee 1 := fun h1n hcon => by
    have := hkeyNu 1 h1n (hstepN u 1 h1n hcon); omega
  have hinv := walk_mem_edge_and_not_mem_next huv hEmemIncid hMeet hDisj hee0 hwf0 hwfs hIotaU1
  have hedge : ∀ i : ℕ, i < (R u v).length → ee i = s(wf i, wf (i + 1)) := fun i hi =>
    otherEnd_spec (hinv i hi).1
  have hadjW : ∀ i : ℕ, i < (R u v).length → H.Adj (wf i) (wf (i + 1)) := fun i hi => by
    have h := heeEdge i; rw [hedge i hi] at h; exact h
  have hwfMemPrev : ∀ i : ℕ, i < (R u v).length → wf (i + 1) ∈ ee i := fun i hi => by
    rw [hedge i hi]; exact Sym2.mem_mk_right _ _
  have hwfInj := walk_vertex_ne_of_lt (fun _ => rfl) hefNe hDisj hinv (fun i hi => (hadjW i hi).ne)
    hwfMemPrev
  obtain ⟨w₁, w₂, hw₁, hw₂, hw12⟩ := exists_two_mem
    (two_le_ncard_diff (s := J.neighborSet v) (a := u) (three_le_degree_of_three_connected J hJ v))
  have hMeetEnd : ∀ w : U, J.Adj v w → u ≠ w → ∃ z : W, z ∈ ee ((R u v).length - 1) ∧ z ∈ E v w :=
    last_edge_meets_edges_at_far_end hSN hEedge huv hsfStrip hsfN hsfφ hpath hstrip hNv hn1 hLast
      hidxlt hidxMem hefφ (fun _ => rfl)
        (List.length_replicate (n := (R u v).length + 1) (a := ι u))
  have hIotaVmem : ι v ∈ ee ((R u v).length - 1) :=
    far_branchVertex_mem_last_edge hEedge hEinj hbip hEmemIncid heeEdge hw12 hw₁.1 hw₂.1
      (fun h => hw₁.2 (by simp [h])) (fun h => hw₂.2 (by simp [h])) hMeetEnd
  exact branch_of_walk_and_edges hιinj hrange huv hn1 hidxlt hkeyNu hkeyNv hefφ (fun _ => rfl)
    hee0 hstepN hstepUV rfl hinv hedge hadjW hwfMemPrev hwfInj hIotaVmem

/-- Let `(S, N)` be a `J`-strip system with `J` 3-connected, and let a choice of rungs `R` form
`L(H)`. For every edge `uv` of `J`, there are an isomorphism `φ` and a branch `B` of `H` from `b₁`
to `b₂` with these properties. The length of `B` is one more than the length of `R u v`. Every edge
of `H` at `b₁` is sent into `N u`, and every edge at `b₂` is sent into `N v`. At each of `b₁` and
`b₂`, at most one edge of `H` is sent into `S u v`. -/
theorem exists_branch_of_rung {V U W : Type*} [Finite U]
    (G : SimpleGraph V) (J : SimpleGraph U) (hJ : IsKConnected J 3)
    (S : U → U → Set V) (N : U → Set V) (hSN : IsJStripSystem G J S N)
    (H : SimpleGraph W) (R : U → U → List V)
    (hForms : FormsLineGraph G J S N R H)
    (u v : U) (huv : J.Adj u v) :
    ∃ (φ : H.lineGraph ≃g G.induce (⋃ (a : U) (b : U) (_ : J.Adj a b), {x : V | x ∈ R a b}))
      (B : List W) (b₁ b₂ : W),
      IsBranch H B ∧ IsTrackFrom H B b₁ b₂ ∧
      pathLength B = pathLength (R u v) + 1 ∧
      (∀ e ∈ H.incidenceSet b₁, ∀ he : e ∈ H.edgeSet, (↑(φ ⟨e, he⟩) : V) ∈ N u) ∧
      (∀ e ∈ H.incidenceSet b₂, ∀ he : e ∈ H.edgeSet, (↑(φ ⟨e, he⟩) : V) ∈ N v) ∧
      {e ∈ H.incidenceSet b₁ | ∀ he : e ∈ H.edgeSet, (↑(φ ⟨e, he⟩) : V) ∈ S u v}.Subsingleton ∧
      {e ∈ H.incidenceSet b₂ | ∀ he : e ∈ H.edgeSet,
        (↑(φ ⟨e, he⟩) : V) ∈ S u v}.Subsingleton := by
  classical
  have hbip : H.IsBipartite := hForms.2.isBipartiteSubdivision.2
  obtain ⟨ι₀, T, hι₀inj, htrack0, hlen0, hrev0, hdisj0, hnew0, hcover0, hedges0⟩ :=
      hForms.2.isBipartiteSubdivision.1
  have : Finite W := by
    have hsubset : (Set.univ : Set W) ⊆
        Set.range ι₀ ∪ ⋃ (a : U) (b : U), {w : W | w ∈ T a b} := by
      intro w _
      rcases hcover0 w with ⟨a, rfl⟩ | ⟨a, b, hab, hw⟩
      · exact Or.inl ⟨a, rfl⟩
      · refine Or.inr ?_
        simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
        exact ⟨a, b, interior_subset hw⟩
    have hfin : (Set.univ : Set W).Finite :=
      Set.Finite.subset (Set.Finite.union (Set.finite_range _)
        (Set.finite_iUnion fun a => Set.finite_iUnion fun b => (T a b).finite_toSet)) hsubset
    exact Set.finite_univ_iff.mp hfin
  obtain ⟨φ, ι, E, hιinj, hrange, hEedge, hincid, hEinj, hEφ⟩ :=
    exists_iso_rung_end_dictionary G J hJ S N hSN H R hForms
  obtain ⟨B, hBbranch, hBfrom, -, -, hBlen⟩ := exists_branch_of_rung_dictionary G J hJ S N hSN H R
    hForms φ ι E hιinj hrange hEedge hincid hEinj hEφ u v huv
  -- the `a`-end of the rung on the edge `ab`, and its `φ`-preimage `E a b`
  have hheadData : ∀ a b : U, J.Adj a b → ∃ s : V,
      (R a b).head? = some s ∧ s ∈ R a b ∧ s ∈ S a b ∧ s ∈ N a ∧
      (∀ he : E a b ∈ H.edgeSet, (↑(φ ⟨E a b, he⟩) : V) = s) := by
    intro a b hab
    obtain ⟨-, s, t, hp, hsubs, hs, -⟩ := hForms.1 a b hab
    have hsR : s ∈ R a b := List.mem_of_mem_head? hp.head?_eq
    exact ⟨s, hp.head?_eq, hsR, hsubs s hsR, (hs s hsR).mpr rfl, fun he => hEφ a b hab he s t hp⟩
  choose! sf hsfHead hsfMem hsfStrip hsfN hsfφ using hheadData
  refine ⟨φ, B, ι u, ι v, hBbranch, hBfrom, ?_, ?_, ?_, ?_, ?_⟩
  · have hpos : 0 < (R u v).length := List.length_pos_of_mem (hsfMem u v huv)
    unfold pathLength
    omega
  · intro e he' he
    rw [hincid u] at he'
    obtain ⟨b, hb, rfl⟩ := he'
    rw [hsfφ u b hb he]
    exact hsfN u b hb
  · intro e he' he
    rw [hincid v] at he'
    obtain ⟨b, hb, rfl⟩ := he'
    rw [hsfφ v b hb he]
    exact hsfN v b hb
  · rintro e₁ ⟨h₁a, h₁b⟩ e₂ ⟨h₂a, h₂b⟩
    rw [hincid u] at h₁a h₂a
    obtain ⟨b₁, hb₁, rfl⟩ := h₁a
    obtain ⟨b₂, hb₂, rfl⟩ := h₂a
    have key : ∀ b : U, J.Adj u b →
        (∀ he : E u b ∈ H.edgeSet, (↑(φ ⟨E u b, he⟩) : V) ∈ S u v) → b = v := by
      intro b hb hS
      have hmem : sf u b hb ∈ S u v := by
        rw [← hsfφ u b hb (hEedge u b hb)]
        exact hS (hEedge u b hb)
      have heq := edge_eq_of_mem_strips hSN hb huv (hsfStrip u b hb) hmem
      rcases Sym2.eq_iff.mp heq with ⟨-, h⟩ | ⟨h1, -⟩
      · exact h
      · exact absurd h1 huv.ne
    rw [key b₁ hb₁ h₁b, key b₂ hb₂ h₂b]
  · rintro e₁ ⟨h₁a, h₁b⟩ e₂ ⟨h₂a, h₂b⟩
    rw [hincid v] at h₁a h₂a
    obtain ⟨b₁, hb₁, rfl⟩ := h₁a
    obtain ⟨b₂, hb₂, rfl⟩ := h₂a
    have key : ∀ b : U, J.Adj v b →
        (∀ he : E v b ∈ H.edgeSet, (↑(φ ⟨E v b, he⟩) : V) ∈ S u v) → b = u := by
      intro b hb hS
      have hmem : sf v b hb ∈ S u v := by
        rw [← hsfφ v b hb (hEedge v b hb)]
        exact hS (hEedge v b hb)
      have heq := edge_eq_of_mem_strips hSN hb huv (hsfStrip v b hb) hmem
      rcases Sym2.eq_iff.mp heq with ⟨h1, -⟩ | ⟨-, h2⟩
      · exact absurd h1.symm huv.ne
      · exact h2
    rw [key b₁ hb₁ h₁b, key b₂ hb₂ h₂b]

end PaperLib.PerfectGraph

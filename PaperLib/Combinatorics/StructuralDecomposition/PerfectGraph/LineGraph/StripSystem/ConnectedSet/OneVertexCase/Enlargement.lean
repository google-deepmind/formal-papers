/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.StripSystem.Defs
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.PathGlue
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.PathThroughConnectedSet
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.StripSystem.Axioms
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.StripSystem.Dictionary.RungEnds
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.StripSystem.EnlargeStrip
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Subdivision.Counting
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.OptimalWheel.KiteTail
import Mathlib.Combinatorics.Matroid.Basic
import Mathlib.Tactic.TypeStar
import Cslib.Tactic.Membership

/-!
# Adding the set to a strip

Let `(S, N)` be a maximal `J`-strip system, and let `F` be a connected set outside it that is
minimal with nonlocal attachments. Let `x` be an attachment in `S u v` but not in `N v`, and suppose
the attachments of `F` outside `S u v` are exactly the vertices of `N v` outside `S u v`. This file
derives a contradiction. By minimality, `F` is the vertex set of a path from `p₁` to `p₂` with these
properties. The end `p₁` is complete to `N v` minus `S u v`, and no other vertex of the path has
neighbours there. The end `p₂` is adjacent to `x`, and no other vertex of the path has neighbours in
`S u v` minus `N v`. Then adding `p₁` to `N v` and `F` to `S u v` gives a larger strip system,
against maximality.

## Main results

* `false_of_attachments_diff_strip_eq`: the contradiction

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V U : Type*} [Fintype V] [DecidableEq V] [Fintype U]

omit [Fintype V] [DecidableEq V] in
/-- A stretch of a path, with named ends, allowing the one-vertex stretch `i = j`. -/
private theorem isPathFrom_slice' {G : SimpleGraph V} {p : List V} (h : IsPathList G p) {i j : ℕ}
    (hij : i ≤ j) (hj : j < p.length) :
    IsPathFrom G ((p.drop i).take (j - i + 1)) (p[i]'(by omega)) (p[j]'hj) :=
  ⟨isPathList_take (isPathList_drop h (by omega)) (by omega),
    head?_slice p hij hj, getLast?_slice p hij hj⟩

omit [Fintype V] [DecidableEq V] [Fintype U] in
/-- **A vertex of `S_uv \ N_v` and a vertex of `N_v \ S_uv` never form a local pair.**  The
first lies in `N_w` only for `w = u`, and `N_u ∩ N_v ⊆ S_uv`; and the two lie in different
strips. -/
private theorem pair_not_local {G : SimpleGraph V} {J : SimpleGraph U} {S : U → U → Set V}
    {N : U → Set V} (hSN : IsJStripSystem G J S N) {u v : U} (huv : J.Adj u v)
    {z w : V} (hzS : z ∈ S u v) (hzN : z ∉ N v) (hwN : w ∈ N v) (hwS : w ∉ S u v) :
    ¬ LocalForStripSystem J S N ({z, w} : Set V) := by
  rintro (⟨c, hc⟩ | ⟨c, d, hcd, hsub⟩)
  · have hzc : z ∈ N c := hc (by simp)
    have hwc : w ∈ N c := hc (by simp)
    have hcu : c = u := by
      by_contra hcon
      have hcv : c ≠ v := by rintro rfl; exact hzN hzc
      have h0 : z ∈ S u v ∩ N c := ⟨hzS, hzc⟩
      rw [strip_inter_N_eq_empty hSN huv hcon hcv] at h0
      exact h0
    subst hcu
    exact hwS (N_inter_N_subset_strip hSN huv.ne huv ⟨hwc, hwN⟩)
  · have h1 : s(u, v) = s(c, d) :=
      edge_eq_of_mem_strips hSN huv hcd hzS (hsub (by simp))
    have h2 : S c d = S u v := by
      rcases Sym2.eq_iff.mp h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · exact strip_symm hSN hcd
    exact hwS (h2 ▸ hsub (by simp))

omit [DecidableEq V] [Fintype V] [Fintype U] in
/-- **Minimality forbids a proper stretch of the path from carrying a non-local pair.**

If `F` is the vertex set of the path `P` and two vertices `a`, `b` forming a non-local pair
attach to the stretch of `P` between positions `i` and `j`, then that stretch is all of `P`; so
no position outside `[i,j]` can exist. -/
private theorem subpath_not_all [Finite V] (G : SimpleGraph V) (J : SimpleGraph U)
    (S : U → U → Set V)
    (N : U → Set V) (F : Set V)
    (hFmin : ∀ F₁ : Set V, F₁ ⊆ F → ConnectedSet G F₁ →
      ¬ LocalForStripSystem J S N (attachments G F₁ (stripSystemVertices J S)) → F₁ = F)
    (P : List V) (hP : IsPathList G P) (hPF : F = {z : V | z ∈ P})
    (i j : ℕ) (hij : i ≤ j) (hj : j < P.length)
    (k : ℕ) (hk : k < P.length) (hkout : k < i ∨ j < k)
    (a b : V) (haV : a ∈ stripSystemVertices J S) (hbV : b ∈ stripSystemVertices J S)
    (hpair : ¬ LocalForStripSystem J S N ({a, b} : Set V))
    (hai : G.Adj a (P[i]'(by omega))) (hbj : G.Adj b (P[j]'hj)) : False := by
  have := Fintype.ofFinite V
  classical
  set F₁ : Set V := {z : V | z ∈ (P.drop i).take (j - i + 1)} with hF₁
  have hslice : IsPathList G ((P.drop i).take (j - i + 1)) :=
    isPathList_take (isPathList_drop hP (by omega)) (by omega)
  have hsub : F₁ ⊆ F := by
    intro z hz
    rw [hPF]
    obtain ⟨m, hm, -, -, hmz⟩ := (mem_slice_iff P hij hj).mp hz
    rw [← hmz]
    exact List.getElem_mem hm
  have hiF₁ : (P[i]'(by omega)) ∈ F₁ :=
    (mem_slice_iff P hij hj).mpr ⟨i, by omega, le_rfl, hij, rfl⟩
  have hjF₁ : (P[j]'hj) ∈ F₁ :=
    (mem_slice_iff P hij hj).mpr ⟨j, hj, hij, le_rfl, rfl⟩
  have hnotlocal : ¬ LocalForStripSystem J S N
      (attachments G F₁ (stripSystemVertices J S)) := by
    intro hloc
    apply hpair
    have haA : a ∈ attachments G F₁ (stripSystemVertices J S) := ⟨haV, _, hiF₁, hai⟩
    have hbA : b ∈ attachments G F₁ (stripSystemVertices J S) := ⟨hbV, _, hjF₁, hbj⟩
    rcases hloc with ⟨c, hc⟩ | ⟨c, d, hcd, hcsub⟩
    · exact Or.inl ⟨c, by rintro y (rfl | rfl); exacts [hc haA, hc hbA]⟩
    · exact Or.inr ⟨c, d, hcd, by rintro y (rfl | rfl); exacts [hcsub haA, hcsub hbA]⟩
  have hF₁F : F₁ = F :=
    hFmin F₁ hsub (connectedSet_of_isPathList hslice) hnotlocal
  have hkF : (P[k]'hk) ∈ F := by rw [hPF]; exact List.getElem_mem hk
  rw [← hF₁F] at hkF
  obtain ⟨m, hm, hmi, hmj, hmk⟩ := (mem_slice_iff P hij hj).mp hkF
  have : m = k := hP.nodup.getElem_inj_iff.mp hmk
  omega

/-- Rewriting the index of a `getElem` is a motive error; this is the usable form. -/
private theorem gidx {W : Type*} (q : List W) {a b : ℕ} (h : a = b)
    (ha : a < q.length) (hb : b < q.length) : q[a]'ha = q[b]'hb := by
  subst h; rfl

omit [DecidableEq V] [Fintype V] [Fintype U] in
/-- By the minimality of `F`, there is a path `P` with `V(P) = F` and ends `p₁` and `p₂` such that
`p₁` is complete to `N_v \ N_vu`, no other vertex of `P` has a neighbour in `N_v \ N_vu`, `p₂` is
adjacent to `x`, and no other vertex of `P` has a neighbour in `S_uv \ N_v`. -/
private theorem path_structure [Finite V] [Finite U]
    (G : SimpleGraph V) (J : SimpleGraph U) (S : U → U → Set V) (N : U → Set V)
    (hSN : IsJStripSystem G J S N)
    (F : Set V) (hFconn : ConnectedSet G F)
    (hFmin : ∀ F₁ : Set V, F₁ ⊆ F → ConnectedSet G F₁ →
      ¬ LocalForStripSystem J S N (attachments G F₁ (stripSystemVertices J S)) → F₁ = F)
    (u v : U) (huv : J.Adj u v)
    (x y0 : V)
    (hxF : ∃ f ∈ F, G.Adj x f) (hxS : x ∈ S u v) (hxNv : x ∉ N v)
    (hy0F : ∃ f ∈ F, G.Adj y0 f) (hy0N : y0 ∈ N v) (hy0S : y0 ∉ S u v) :
    ∃ (P : List V) (p1 p2 : V), IsPathFrom G P p2 p1 ∧ F = {z : V | z ∈ P} ∧
      (∀ z : V, z ∈ S u v → z ∉ N v → ∀ f ∈ F, G.Adj z f → f = p2) ∧
      (∀ y : V, y ∈ N v → y ∉ S u v → ∀ f ∈ F, G.Adj y f → f = p1) := by
  have := Fintype.ofFinite V
  have := Fintype.ofFinite U
  classical
  have hxV : x ∈ stripSystemVertices J S :=
    strip_subset_vertices huv hxS
  have hy0V : y0 ∈ stripSystemVertices J S :=
    N_subset_vertices hSN v hy0N
  have hne : x ≠ y0 := fun h => hy0S (h ▸ hxS)
  have hxSvu : x ∈ S v u := by rw [← strip_symm hSN huv]; exact hxS
  have hnadj : ¬ G.Adj x y0 := by
    have h1 := N_subset_iUnion hSN v hy0N
    simp only [Set.mem_iUnion] at h1
    obtain ⟨a, hva, hy0Sa⟩ := h1
    have hau : a ≠ u := by
      rintro rfl
      exact hy0S (by rw [strip_symm hSN huv]; exact hy0Sa)
    intro hadj
    obtain ⟨-, hno⟩ := hSN.common_end v u a huv.symm hva (Ne.symm hau)
    exact hxNv (hno x hxSvu y0 hy0Sa hadj).1
  obtain ⟨p, hp, h3, hint, hconn, -, -⟩ :=
    exists_path_interior_attached hFconn hne hnadj hxF hy0F
  have hplen : 0 < p.length := by omega
  have hp0 : p[0]'hplen = x := getElem_zero_of_head? hp.head?_eq hplen
  have hplast : p[p.length - 1]'(by omega) = y0 :=
    getElem_last_of_getLast? hp.getLast?_eq hplen
  have hPfrom : IsPathFrom G (interior p) (p[1]'(by omega)) (p[p.length - 2]'(by omega)) :=
    isPathFrom_interior hp.isPathList h3
  set P : List V := interior p with hPdef
  set p2 : V := p[1]'(by omega) with hp2def
  set p1 : V := p[p.length - 2]'(by omega) with hp1def
  have hxp2 : G.Adj x p2 := by
    have h := path_adj_succ hp.isPathList (by omega : 0 + 1 < p.length)
    rwa [hp0, gidx p (by omega : 0 + 1 = 1)] at h
  have hy0p1 : G.Adj p1 y0 := by
    have h := path_adj_succ hp.isPathList (by omega : p.length - 2 + 1 < p.length)
    rwa [gidx p (by omega : p.length - 2 + 1 = p.length - 1) (by omega) (by omega), hplast] at h
  have hPlen : 0 < P.length := path_length_pos hPfrom.isPathList
  have hP0 : P[0]'hPlen = p2 := getElem_zero_of_head? hPfrom.head?_eq hPlen
  have hPlast : P[P.length - 1]'(by omega) = p1 :=
    getElem_last_of_getLast? hPfrom.getLast?_eq hPlen
  have hPF : {z : V | z ∈ P} = F := by
    refine hFmin {z : V | z ∈ P} hint hconn ?_
    intro hloc
    apply pair_not_local hSN huv hxS hxNv hy0N hy0S
    have haA : x ∈ attachments G {z : V | z ∈ P} (stripSystemVertices J S) :=
      ⟨hxV, p2, by rw [← hP0]; exact List.getElem_mem hPlen, hxp2⟩
    have hbA : y0 ∈ attachments G {z : V | z ∈ P} (stripSystemVertices J S) :=
      ⟨hy0V, p1, by rw [← hPlast]; exact List.getElem_mem (by omega), hy0p1.symm⟩
    rcases hloc with ⟨c, hc⟩ | ⟨c, d, hcd, hcsub⟩
    · exact Or.inl ⟨c, by rintro y (rfl | rfl); exacts [hc haA, hc hbA]⟩
    · exact Or.inr ⟨c, d, hcd, by rintro y (rfl | rfl); exacts [hcsub haA, hcsub hbA]⟩
  refine ⟨P, p1, p2, hPfrom, hPF.symm, ?_, ?_⟩
  · intro z hzS hzN f hfF hadj
    by_contra hfne
    have hfP : f ∈ P := by rw [← hPF] at hfF; exact hfF
    obtain ⟨i, hi, hif⟩ := List.mem_iff_getElem.mp hfP
    have hi0 : i ≠ 0 := by
      rintro rfl
      exact hfne (by rw [← hif, hP0])
    exact subpath_not_all G J S N F hFmin P hPfrom.isPathList hPF.symm i (P.length - 1)
      (by omega) (by omega) 0 hPlen (Or.inl (by omega)) z y0
      (strip_subset_vertices huv hzS) hy0V
      (pair_not_local hSN huv hzS hzN hy0N hy0S)
      (by rw [hif]; exact hadj) (by rw [hPlast]; exact hy0p1.symm)
  · intro y hyN hyS f hfF hadj
    by_contra hfne
    have hfP : f ∈ P := by rw [← hPF] at hfF; exact hfF
    obtain ⟨i, hi, hif⟩ := List.mem_iff_getElem.mp hfP
    have hilast : i ≠ P.length - 1 := by
      rintro rfl
      exact hfne (by rw [← hif, hPlast])
    exact subpath_not_all G J S N F hFmin P hPfrom.isPathList hPF.symm 0 i
      (by omega) hi (P.length - 1) (by omega) (Or.inr (by omega)) x y
      hxV (N_subset_vertices hSN v hyN)
      (pair_not_local hSN huv hxS hxNv hyN hyS)
      (by rw [hP0]; exact hxp2) (by rw [hif]; exact hadj)

omit [Fintype U] [DecidableEq V] [Fintype V] in
/-- Truncating a `u`-`v` rung at its first neighbour of `p2` and gluing `P` onto it yields a
`u`-`v` rung in the enlarged strip system that covers all of `F`. -/
private theorem exists_enlarged_uvRung_covering_F
    {G : SimpleGraph V} {J : SimpleGraph U} {S S' : U → U → Set V} {N N' : U → Set V}
    (hSN : IsJStripSystem G J S N) {u v : U} (huv : J.Adj u v)
    {F : Set V} (hFV : ∀ f ∈ F, f ∉ stripSystemVertices J S)
    {P : List V} {p1 p2 : V} (hPfrom : IsPathFrom G P p2 p1) (hFP : F = {z : V | z ∈ P})
    (hstripAtP2 : ∀ z : V, z ∈ S u v → z ∉ N v → ∀ f ∈ F, G.Adj z f → f = p2)
    {x : V} (hxS : x ∈ S u v) (hxNv : x ∉ N v) (hxp2 : G.Adj x p2)
    (hSuv' : S' u v = S u v ∪ F) (hNu' : N' u = N u) (hNv' : N' v = N v ∪ {p1}) :
    ∃ R : List V, IsUVRung G J S' N' u v R ∧ ∀ z ∈ F, z ∈ R := by
  classical
  have hPsubF : ∀ z ∈ P, z ∈ F := fun z hz => by rw [hFP]; exact hz
  have hp1F : p1 ∈ F := by rw [hFP]; exact List.mem_of_getLast? hPfrom.getLast?_eq
  obtain ⟨R0, ⟨-, s0, t0, hp0, hsub0, hs0, ht0⟩, hxR0⟩ := exists_uvRung_of_mem_strip hSN huv hxS
  have hR0len : 0 < R0.length := path_length_pos hp0.isPathList
  have hR0last : R0[R0.length - 1]'(by omega) = t0 :=
    getElem_last_of_getLast? hp0.getLast?_eq hR0len
  have hR00 : R0[0]'hR0len = s0 := getElem_zero_of_head? hp0.head?_eq hR0len
  obtain ⟨jx, hjx, hjxx⟩ := List.mem_iff_getElem.mp hxR0
  have hjxlast : jx < R0.length - 1 := by
    rcases Nat.lt_or_ge jx (R0.length - 1) with h | h
    · exact h
    · refine absurd ((ht0 x hxR0).mpr ?_) hxNv
      rw [← hjxx, ← hR0last]
      exact gidx R0 (by omega) hjx (by omega)
  have hex : ∃ i, ∃ h : i < R0.length, G.Adj (R0[i]'h) p2 := ⟨jx, hjx, by rw [hjxx]; exact hxp2⟩
  obtain ⟨hklt, hkadj⟩ := Nat.find_spec hex
  set k := Nat.find hex
  have hkjx : k ≤ jx := Nat.find_le ⟨hjx, by rw [hjxx]; exact hxp2⟩
  have hkmin : ∀ m : ℕ, m < k → ¬ ∃ h : m < R0.length, G.Adj (R0[m]'h) p2 :=
    fun m hm => Nat.find_min hex hm
  set Rpre : List V := (R0.drop 0).take (k - 0 + 1)
  have hRpre : IsPathFrom G Rpre (R0[0]'hR0len) (R0[k]'hklt) :=
    isPathFrom_slice' hp0.isPathList (Nat.zero_le k) hklt
  have hpremem : ∀ y ∈ Rpre, ∃ (m : ℕ) (hm : m < R0.length), m ≤ k ∧ R0[m]'hm = y := by
    intro y hy
    obtain ⟨m, hm, -, hmk, hmy⟩ := (mem_slice_iff R0 (Nat.zero_le k) hklt).mp hy
    exact ⟨m, hm, hmk, hmy⟩
  have hpreS : ∀ y ∈ Rpre, y ∈ S u v ∧ y ∉ N v := by
    intro y hy
    obtain ⟨m, hm, hmk, hmy⟩ := hpremem y hy
    have hyR0 : y ∈ R0 := hmy ▸ List.getElem_mem hm
    refine ⟨hsub0 y hyR0, fun hyN => ?_⟩
    have hmeq : m = R0.length - 1 :=
      hp0.nodup.getElem_inj_iff.mp (by rw [hmy, (ht0 y hyR0).mp hyN, hR0last])
    omega
  have hdisj : ∀ y ∈ Rpre, y ∉ P := fun y hy hyP =>
    hFV y (hPsubF y hyP) (strip_subset_vertices huv (hpreS y hy).1)
  have hcross : ∀ y ∈ Rpre, ∀ z ∈ P, (G.Adj y z ↔ (y = R0[k]'hklt ∧ z = p2)) := by
    intro y hy z hz
    constructor
    · intro hadj
      have hzp2 : z = p2 := hstripAtP2 y (hpreS y hy).1 (hpreS y hy).2 z (hPsubF z hz) hadj
      obtain ⟨m, hm, hmk, hmy⟩ := hpremem y hy
      have hkm : k ≤ m := by
        by_contra hc
        exact hkmin m (by omega) ⟨hm, by rw [hmy, ← hzp2]; exact hadj⟩
      exact ⟨by rw [← hmy]; exact gidx R0 (by omega) hm hklt, hzp2⟩
    · rintro ⟨rfl, rfl⟩; exact hkadj
  refine ⟨Rpre ++ P, ⟨huv, R0[0]'hR0len, p1, glue_path hRpre hPfrom hdisj hcross, ?_, ?_, ?_⟩,
    fun z hz => List.mem_append.mpr (Or.inr (by rw [hFP] at hz; exact hz))⟩
  · intro y hy
    rw [hSuv']
    rcases List.mem_append.mp hy with h | h
    · exact Or.inl (hpreS y h).1
    · exact Or.inr (hPsubF y h)
  · intro y hy
    rw [hNu']
    rcases List.mem_append.mp hy with h | h
    · obtain ⟨m, hm, -, hmy⟩ := hpremem y h
      rw [hs0 y (hmy ▸ List.getElem_mem hm), hR00]
    · constructor
      · intro hh
        exact absurd (N_subset_vertices hSN u hh) (hFV y (hPsubF y h))
      · intro hh
        exfalso
        refine hFV y (hPsubF y h) ?_
        rw [hh, hR00]
        exact strip_subset_vertices huv (hsub0 s0 (List.mem_of_mem_head? hp0.head?_eq))
  · intro y hy
    rw [hNv']
    rcases List.mem_append.mp hy with h | h
    · constructor
      · rintro (hh | hh)
        · exact absurd hh (hpreS y h).2
        · exact absurd (strip_subset_vertices huv (hh ▸ (hpreS y h).1)) (hFV p1 hp1F)
      · intro hh
        exact absurd (strip_subset_vertices huv (hh ▸ (hpreS y h).1)) (hFV p1 hp1F)
    · exact ⟨fun hh => hh.elim
        (fun hN => absurd (N_subset_vertices hSN v hN) (hFV y (hPsubF y h))) id, Or.inr⟩

omit [Fintype U] [DecidableEq V] [Fintype V] in
/-- Let `(S, N)` be a maximal `J`-strip system, where `J` is 3-connected, and let `F` be a nonempty
connected set outside it such that every connected subset of `F` whose attachments are not local
equals `F`. Let `x` be an attachment of `F` in `S u v` but not in `N v`. If the attachments of `F`
outside `S u v` are exactly the vertices of `N v` outside `S u v`, then we get a contradiction. -/
theorem false_of_attachments_diff_strip_eq [Finite U] [Finite V]
    (G : SimpleGraph V) (J : SimpleGraph U) (hJ : IsKConnected J 3)
    (S : U → U → Set V) (N : U → Set V) (hSN : IsJStripSystem G J S N)
    (hmax : MaximalStripSystem G J S N)
    (F : Set V) (hFcompl : F ⊆ (stripSystemVertices J S)ᶜ) (hFne : F.Nonempty)
    (hFconn : ConnectedSet G F)
    (hFmin : ∀ F₁ : Set V, F₁ ⊆ F → ConnectedSet G F₁ →
      ¬ LocalForStripSystem J S N (attachments G F₁ (stripSystemVertices J S)) → F₁ = F)
    (u v : U) (huv : J.Adj u v) (x : V)
    (hxX : x ∈ attachments G F (stripSystemVertices J S))
    (hxS : x ∈ S u v) (hxNv : x ∉ N v)
    (hidentity : attachments G F (stripSystemVertices J S) \ S u v = N v \ S u v) :
    False := by
  have := Fintype.ofFinite U
  have := Fintype.ofFinite V
  classical
  have hXtoN : ∀ z : V, z ∈ attachments G F (stripSystemVertices J S) → z ∉ S u v → z ∈ N v :=
    fun z hz hzS => (by rw [← hidentity]; exact ⟨hz, hzS⟩ : z ∈ N v \ S u v).1
  have hNtoX : ∀ z : V, z ∈ N v → z ∉ S u v → z ∈ attachments G F (stripSystemVertices J S) :=
    fun z hz hzS =>
      (by rw [hidentity]; exact ⟨hz, hzS⟩ : z ∈ attachments G F (stripSystemVertices J S) \ S u v).1
  have hFdisj : Disjoint F (stripSystemVertices J S) :=
    Set.disjoint_left.mpr fun f hf hfV => (hFcompl hf) hfV
  have hFV : ∀ f ∈ F, f ∉ stripSystemVertices J S := fun f hf => hFcompl hf
  obtain ⟨w, hw⟩ : (J.neighborSet v \ {u}).Nonempty := by
    rw [← Set.ncard_pos (Set.toFinite _)]
    have := two_le_ncard_diff (a := u) (three_le_degree_of_three_connected J hJ v)
    omega
  have hsne : s(v, w) ≠ s(u, v) := by
    intro hc
    rcases Sym2.eq_iff.mp hc with ⟨h1, -⟩ | ⟨-, h2⟩
    · exact huv.ne h1.symm
    · exact hw.2 h2
  obtain ⟨y0, hy0N, hy0Sw⟩ := stripSystemNuv_nonempty hSN hw.1
  have hy0S : y0 ∉ S u v := fun h =>
    Set.disjoint_left.mp (strip_disjoint hSN hw.1 huv hsne) hy0Sw h
  have hy0X : y0 ∈ attachments G F (stripSystemVertices J S) := hNtoX y0 hy0N hy0S
  obtain ⟨P, p1, p2, hPfrom, hFP, hstripAtP2, hendAtP1⟩ :=
    path_structure G J S N hSN F hFconn hFmin u v huv x y0 hxX.2 hxS hxNv
      hy0X.2 hy0N hy0S
  have hp1F : p1 ∈ F := by rw [hFP]; exact List.mem_of_getLast? hPfrom.getLast?_eq
  set S' : U → U → Set V := fun a b => if s(a, b) = s(u, v) then S u v ∪ F else S a b
  set N' : U → Set V := fun c => if c = v then N v ∪ {p1} else N c
  have hSuv' : S' u v = S u v ∪ F := ite_eq_left rfl
  have hSvu' : S' v u = S u v ∪ F := ite_eq_left Sym2.eq_swap
  have hS'other : ∀ a b : U, J.Adj a b → s(a, b) ≠ s(u, v) → S' a b = S a b :=
    fun _ _ _ h => ite_eq_right h
  have hNu' : N' u = N u := ite_eq_right huv.ne
  have hNv' : N' v = N v ∪ {p1} := ite_eq_left rfl
  have hN'other : ∀ c : U, c ≠ u → c ≠ v → N' c = N c := fun _ _ h => ite_eq_right h
  have holdrung : ∀ R : List V, IsUVRung G J S N u v R → IsUVRung G J S' N' u v R := by
    rintro R ⟨-, s, t, hpath, hsub, hs, ht⟩
    refine ⟨huv, s, t, hpath, fun y hy => hSuv' ▸ Or.inl (hsub y hy),
      fun y hy => hNu' ▸ hs y hy, fun y hy => ?_⟩
    rw [hNv']
    exact ⟨fun h => h.elim (ht y hy).mp
      (fun hyp => absurd (strip_subset_vertices huv (hyp ▸ hsub y hy)) (hFV p1 hp1F)),
      fun h => Or.inl ((ht y hy).mpr h)⟩
  obtain ⟨fx, hfxF, hxfx⟩ := hxX.2
  have hxp2 : G.Adj x p2 := hstripAtP2 x hxS hxNv fx hfxF hxfx ▸ hxfx
  obtain ⟨Rnew, hnewrung, hRnewF⟩ := exists_enlarged_uvRung_covering_F hSN huv hFV hPfrom hFP
    hstripAtP2 hxS hxNv hxp2 hSuv' hNu' hNv'
  have hcover : ∀ z ∈ S u v ∪ F, ∃ R : List V, IsUVRung G J S' N' u v R ∧ z ∈ R := by
    rintro z (hz | hz)
    · obtain ⟨R, hR, hzR⟩ := exists_uvRung_of_mem_strip hSN huv hz
      exact ⟨R, holdrung R hR, hzR⟩
    · exact ⟨Rnew, hnewrung, hRnewF z hz⟩
  refine false_of_enlarge_strip_by_set
    G J S N hSN hmax u v huv F hFne hFdisj ∅ {p1} (by simp) (by simpa using hp1F)
    S' N' hSuv' hSvu' hS'other (by rw [hNu']; simp) hNv' hN'other ?_ ?_ ?_ hcover
  · intro f hf a b hab hne y hy hadj
    right
    have hyX : y ∈ attachments G F (stripSystemVertices J S) :=
      ⟨strip_subset_vertices hab hy, f, hf, hadj.symm⟩
    have hyS : y ∉ S u v := fun hc => hne (edge_eq_of_mem_strips hSN hab huv hy hc)
    have hyN : y ∈ N v := hXtoN y hyX hyS
    exact ⟨by simpa using hendAtP1 y hyN hyS f hf hadj.symm, hyN⟩
  · intro _ _ _ _ hp; exact absurd hp (by simp)
  · intro a hva hau p hp y hy
    subst hp
    have hsne' : s(v, a) ≠ s(u, v) := by
      intro hc
      rcases Sym2.eq_iff.mp hc with ⟨h1, -⟩ | ⟨-, h2⟩
      · exact huv.ne h1.symm
      · exact hau h2
    have hyS : y ∉ S u v := fun h =>
      Set.disjoint_left.mp (strip_disjoint hSN hva huv hsne') hy.2 h
    obtain ⟨g, hgF, hyg⟩ := (hNtoX y hy.1 hyS).2
    exact (hendAtP1 y hy.1 hyS g hgF hyg ▸ hyg).symm

end PaperLib.PerfectGraph

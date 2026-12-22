/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.Pseudowheel.SingleVertex.CompleteWindow
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.InducedPathEnds
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.AntipathParity
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.ConnectedUnion
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathEndExtension
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathExtraction
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathGlue
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.LongOddPrism.EvenPathCompleteEnds
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.LongOddPrism.OddPathCompleteEnds
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.BalancedOfVertex
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.CompletePair.PathsOrAntipaths
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.Pseudowheel.Construction
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.Pseudowheel.FiveVertexTrack
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.Pseudowheel.OddEdgeCount.OddOrShortAntipath
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.Pseudowheel.OddEdgeCount.PenultimateIndex
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.Pseudowheel.SingleVertex.Windows
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.TypeStar

/-!
# Paths into the window

Let `G` be in `F₇`, and let `(X, Y, P)` be an optimal pseudowheel, where `P` runs from `p₁` to `pₙ`.
Let `v` be a vertex outside `X ∪ Y` and `P` that is not `Y`-complete. Let `i` and `j` be the first
and last positions after `p₁` with a `Y`-complete vertex. This file rules out a path from `v` into
the window between `i` and `j`, and handles two cases where `v` is `X`-complete.

## Main results

* `false_of_path_into_window`: no path into the window
* `not_adj_first_complete_of_xComplete`: `v` misses the first complete vertex
* `false_of_xComplete_adj_second`: a case where `v` sees the second vertex

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section
namespace PaperLib.PerfectGraph
open PaperLib.SimpleGraph (IsBerge)
variable {V : Type*}

/-- Membership in `P.take (h + 1)` corresponds to indices `t ≤ h` of `P`. -/
private theorem mem_take_succ_iff {W : Type*} {P : List W} {h : ℕ} (hh : h < P.length) (x : W) :
    x ∈ P.take (h + 1) ↔ ∃ (t : ℕ) (ht : t < P.length), t ≤ h ∧ P[t]'ht = x := by
  simpa using mem_slice_iff P (i := 0) (j := h) (Nat.zero_le h) hh (x := x)

/-- Gluing `P.take (h + 1) ++ [v]` and `P.drop k` gives a path from `p₁` to `pₙ` when `h` and `k`
are the first and last neighbours of `v` on `P` with `h + 2 ≤ k`. -/
private theorem path_replacing_window_isPathFrom {G : SimpleGraph V} {P : List V} {p₁ pₙ v : V}
    (hP : IsPathList G P) (hhead : P.head? = some p₁) (hlast : P.getLast? = some pₙ)
    (hvP : v ∉ P) {h k : ℕ} (hh : h < P.length) (hk : k < P.length)
    (hhpos : 0 < h) (hgap : h + 2 ≤ k) (hvh : G.Adj v (P[h]'hh)) (hvk : G.Adj v (P[k]'hk))
    (hext : ∀ (t : ℕ) (ht : t < P.length), G.Adj v (P[t]'ht) → h ≤ t ∧ t ≤ k) :
    IsPathFrom G ((P.take (h + 1) ++ [v]) ++ P.drop k) p₁ pₙ := by
  have hnd : P.Nodup := hP.nodup
  have h0lt : 0 < P.length := by omega
  have hnlt : P.length - 1 < P.length := by omega
  have hp0 : P[0]'h0lt = p₁ := getElem_zero_of_head? hhead h0lt
  have hpn : P[P.length - 1]'hnlt = pₙ := getElem_last_of_getLast? hlast h0lt
  have hLfrom : IsPathFrom G (P.take (h + 1)) p₁ (P[h]'hh) := by
    have hs := isPathFrom_slice hP hhpos hh; rw [hp0] at hs; simpa using hs
  have hRfrom : IsPathFrom G (P.drop k) (P[k]'hk) pₙ := by
    have hs := isPathFrom_slice' hP (show k ≤ P.length - 1 by omega) hnlt
    rw [hpn, show P.length - 1 - k + 1 = P.length - k by omega] at hs
    have htake : (P.drop k).take (P.length - k) = P.drop k := by
      rw [← List.length_drop]; exact List.take_length
    rwa [htake] at hs
  have hvL : v ∉ P.take (h + 1) := fun hv => by
    obtain ⟨t, ht, -, heq⟩ := (mem_take_succ_iff hh v).mp hv
    exact hvP (heq ▸ List.getElem_mem ht)
  have hLother : ∀ x ∈ P.take (h + 1), x ≠ P[h]'hh → ¬ G.Adj v x := by
    intro x hx hxne hadj
    obtain ⟨t, ht, hth, rfl⟩ := (mem_take_succ_iff hh x).mp hx
    have hht := (hext t ht hadj).1
    have hteq : t = h := by omega
    subst t; exact hxne rfl
  have hLVfrom : IsPathFrom G (P.take (h + 1) ++ [v]) p₁ v :=
    isPathFrom_concat hLfrom hvh hvL hLother
  refine glue_path hLVfrom hRfrom ?_ ?_
  · intro x hxLV hxR
    rcases List.mem_append.mp hxLV with hxL | hxv
    · obtain ⟨s, hs, hsh, hseq⟩ := (mem_take_succ_iff hh x).mp hxL
      obtain ⟨t, ht, hkt, hteq⟩ := mem_drop_iff_exists_le_getElem.mp hxR
      have : s = t := hnd.getElem_inj_iff.mp (hseq.trans hteq.symm); omega
    · obtain ⟨t, ht, -, heq⟩ := mem_drop_iff_exists_le_getElem.mp hxR
      exact hvP (List.mem_singleton.mp hxv ▸ heq ▸ List.getElem_mem ht)
  · intro x hx y hy
    obtain ⟨t, ht, hkt, rfl⟩ := mem_drop_iff_exists_le_getElem.mp hy
    constructor
    · intro hadj
      rcases List.mem_append.mp hx with hxL | hxv
      · obtain ⟨s, hs, hsh, rfl⟩ := (mem_take_succ_iff hh x).mp hxL
        have hidx := (hP.adj_iff hs ht).mp hadj; omega
      · rw [List.mem_singleton.mp hxv] at hadj ⊢
        have htk := (hext t ht hadj).2
        exact ⟨rfl, getElem_eq_of_index_eq P (by omega) ht hk⟩
    · rintro ⟨rfl, heq⟩
      have hteq : t = k := hnd.getElem_inj_iff.mp heq
      subst t; exact hvk

/-- Splicing `[v]` into `P` between `h` and `k` produces a pseudowheel when a `Y`-complete vertex
survives outside the removed interval `(h, k)`. -/
private theorem window_shortcut_pseudowheel [Finite V] {G : SimpleGraph V} (hG : InF7 G)
    {X Y : Set V} {P : List V} {p₁ pₙ v : V} (hopt : OptimalPseudowheel G X Y P)
    (hhead : P.head? = some p₁) (hlast : P.getLast? = some pₙ)
    (hvXY : v ∉ X ∪ Y) (hvP : v ∉ P) (hvX : ¬ VertexComplete G v X)
    {h k : ℕ} (hh : h < P.length) (hk : k < P.length) (hhpos : 0 < h) (hgap : h + 2 ≤ k)
    (hP'from : IsPathFrom G ((P.take (h + 1) ++ [v]) ++ P.drop k) p₁ pₙ)
    {tY : ℕ} (htY : tY < P.length) (htRange : (1 ≤ tY ∧ tY ≤ h) ∨ k ≤ tY)
    (htYC : VertexComplete G (P[tY]'htY) Y) :
    IsPseudowheel G X Y ((P.take (h + 1) ++ [v]) ++ P.drop k) := by
  obtain ⟨hP, hlen7, -, houtU, hXuniq, hp₁Y, hpₙY, hP1Y, -⟩ :=
    pseudowheel_basic_facts G hG X Y P p₁ pₙ hopt.1 hhead hlast
  obtain ⟨hXY, hXne, hYne, hXanti, hYanti, hcompl⟩ := hopt.1.1
  have hnd : P.Nodup := hP.nodup
  have h0lt : 0 < P.length := by omega
  have hnlt : P.length - 1 < P.length := by omega
  have hp0 : P[0]'h0lt = p₁ := getElem_zero_of_head? hhead h0lt
  have hpn : P[P.length - 1]'hnlt = pₙ := getElem_last_of_getLast? hlast h0lt
  set P' : List V := (P.take (h + 1) ++ [v]) ++ P.drop k with hP'def
  have hP'mem : ∀ x : V, x ∈ P' ↔ x ∈ P.take (h + 1) ∨ x = v ∨ x ∈ P.drop k := fun x => by
    simp [P']
  have hP'len : P'.length = h + 2 + (P.length - k) := by
    rw [hP'def, List.length_append, List.length_append, List.length_take, List.length_singleton,
      List.length_drop]; omega
  have hP'5 : 5 ≤ P'.length := by
    rw [hP'len]
    rcases htRange with ⟨ht1, hth⟩ | hkt
    · have htne1 : tY ≠ 1 := fun he => by subst tY; exact hP1Y (by omega) htYC
      omega
    · have htneLast : tY ≠ P.length - 1 := fun he => hpₙY (hpn ▸ (by simpa [he] using htYC))
      omega
  have hP'out : ∀ x ∈ P', x ∉ X ∧ x ∉ Y := fun x hx => by
    rcases (hP'mem x).mp hx with hxL | rfl | hxR
    · obtain ⟨t, ht, -, rfl⟩ := (mem_take_succ_iff hh x).mp hxL
      exact ⟨fun h => houtU _ (List.getElem_mem ht) (Or.inl h),
        fun h => houtU _ (List.getElem_mem ht) (Or.inr h)⟩
    · exact ⟨fun h => hvXY (Or.inl h), fun h => hvXY (Or.inr h)⟩
    · obtain ⟨t, ht, -, rfl⟩ := mem_drop_iff_exists_le_getElem.mp hxR
      exact ⟨fun h => houtU _ (List.getElem_mem ht) (Or.inl h),
        fun h => houtU _ (List.getElem_mem ht) (Or.inr h)⟩
  have hP'X : ∀ x ∈ P', VertexComplete G x X ↔ (x = p₁ ∨ x = pₙ) := fun x hx => by
    rcases (hP'mem x).mp hx with hxL | rfl | hxR
    · obtain ⟨t, ht, hth, rfl⟩ := (mem_take_succ_iff hh x).mp hxL
      refine ⟨fun hc => ?_, ?_⟩
      · rcases (hXuniq _ (List.getElem_mem ht)).mp hc with hp | hn
        · exact Or.inl hp
        · rw [← hpn] at hn; have := hnd.getElem_inj_iff.mp hn; omega
      · rintro (hp | hn)
        · exact (hXuniq _ (List.getElem_mem ht)).mpr (Or.inl hp)
        · rw [← hpn] at hn; have := hnd.getElem_inj_iff.mp hn; omega
    · refine ⟨fun hc => absurd hc hvX, ?_⟩
      rintro (hp | hn)
      · exact absurd (hp ▸ List.mem_of_mem_head? hhead) hvP
      · exact absurd (hn ▸ List.mem_of_mem_getLast? hlast) hvP
    · obtain ⟨t, ht, hkt, rfl⟩ := mem_drop_iff_exists_le_getElem.mp hxR
      refine ⟨fun hc => ?_, ?_⟩
      · rcases (hXuniq _ (List.getElem_mem ht)).mp hc with hp | hn
        · rw [← hp0] at hp; have := hnd.getElem_inj_iff.mp hp; omega
        · exact Or.inr hn
      · rintro (hp | hn)
        · rw [← hp0] at hp; have := hnd.getElem_inj_iff.mp hp; omega
        · exact (hXuniq _ (List.getElem_mem ht)).mpr (Or.inr hn)
  have hP'1lt : 1 < P'.length := by omega
  have hP'1 : P'[1]'hP'1lt = P[1]'(by omega) := by
    have h1L : 1 < (P.take (h + 1)).length := by rw [List.length_take]; omega
    have h1LV : 1 < (P.take (h + 1) ++ [v]).length := by
      rw [List.length_append, List.length_singleton]; omega
    simp only [P']
    rw [List.getElem_append_left h1LV, List.getElem_append_left h1L, List.getElem_take]
  have hP'tail : P'.tail.head? = some (P[1]'(by omega)) := by
    rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by rw [List.length_tail]; omega)]
    simp [hP'1]
  have htMem : P[tY]'htY ∈ P' := by
    rcases htRange with ⟨-, hth⟩ | hkt
    · exact (hP'mem _).mpr (Or.inl ((mem_take_succ_iff hh _).mpr ⟨tY, htY, hth, rfl⟩))
    · exact (hP'mem _).mpr (Or.inr (Or.inr (mem_drop_iff_exists_le_getElem.mpr ⟨tY, htY, hkt,
        rfl⟩)))
  have htNe : P[tY]'htY ≠ p₁ := by
    rw [← hp0]
    exact path_ne_of_ne_index hP htY h0lt (by rcases htRange with ⟨ht1, -⟩ | hkt <;> omega)
  exact isPseudowheel_mk hXY hXne hYne hXanti hYanti hcompl hP'from hP'tail hP'out hP'5 hP'X
    hp₁Y ⟨P[tY]'htY, htMem, htNe, htYC⟩ (hP1Y (by omega)) hpₙY

/-- If a vertex `v` off `P` has no covering subpath and is not `X`-complete, then no `Y`-complete
vertex of `P` can lie in `[1, h]` or `[k, n - 1]`, where `h` and `k` are the extremal neighbours of
`v` on `P`. -/
private theorem no_outer_yComplete_of_bad_vertex [Finite V] {G : SimpleGraph V} (hG : InF7 G)
    {X Y : Set V} {P : List V} {p₁ pₙ v : V} (hopt : OptimalPseudowheel G X Y P)
    (hhead : P.head? = some p₁) (hlast : P.getLast? = some pₙ)
    (hvXY : v ∉ X ∪ Y) (hvP : v ∉ P) (hvY : ¬ VertexComplete G v Y)
    (hvX : ¬ VertexComplete G v X) (hbad : ¬ VertexHasCoveringSubpath G X Y P p₁ pₙ v)
    {h k : ℕ} (hh : h < P.length) (hk : k < P.length) (hhpos : 0 < h) (hgap : h + 2 ≤ k)
    (hP'from : IsPathFrom G ((P.take (h + 1) ++ [v]) ++ P.drop k) p₁ pₙ)
    (hext : ∀ (t : ℕ) (ht : t < P.length), G.Adj v (P[t]'ht) → h ≤ t ∧ t ≤ k)
    {tY : ℕ} (htY : tY < P.length) (htRange : (1 ≤ tY ∧ tY ≤ h) ∨ k ≤ tY)
    (htYC : VertexComplete G (P[tY]'htY) Y) : False := by
  classical
  obtain ⟨hP, -, -, -, -, -, -, -, -⟩ :=
    pseudowheel_basic_facts G hG X Y P p₁ pₙ hopt.1 hhead hlast
  have hnd : P.Nodup := hP.nodup
  set P' : List V := (P.take (h + 1) ++ [v]) ++ P.drop k with hP'def
  have hP'mem : ∀ x : V, x ∈ P' ↔ x ∈ P.take (h + 1) ∨ x = v ∨ x ∈ P.drop k := fun x => by
    simp [P']
  have hP'pw : IsPseudowheel G X Y P' := window_shortcut_pseudowheel hG hopt hhead hlast hvXY hvP
    hvX hh hk hhpos hgap hP'from htY htRange htYC
  have hsubset : {x : V | x ∈ P' ∧ VertexComplete G x Y} ⊆
      {x : V | x ∈ P ∧ VertexComplete G x Y} := by
    rintro x ⟨hx, hxY⟩
    refine ⟨?_, hxY⟩
    rcases (hP'mem x).mp hx with hxL | rfl | hxR
    · obtain ⟨t, ht, -, rfl⟩ := (mem_take_succ_iff hh x).mp hxL; exact List.getElem_mem ht
    · exact absurd hxY hvY
    · obtain ⟨t, ht, -, rfl⟩ := mem_drop_iff_exists_le_getElem.mp hxR; exact List.getElem_mem ht
  have hnoGapY : ∀ (s : ℕ) (hs : s < P.length), h < s → s < k →
      ¬ VertexComplete G (P[s]'hs) Y := fun s hs hhs hsk hsY => by
    have hsNot : P[s]'hs ∉ {x : V | x ∈ P' ∧ VertexComplete G x Y} := by
      rintro ⟨hsMem, -⟩
      rcases (hP'mem _).mp hsMem with hsL | hsv | hsR
      · obtain ⟨r, hr, hrh, heq⟩ := (mem_take_succ_iff hh _).mp hsL
        have := hnd.getElem_inj_iff.mp heq; omega
      · exact hvP (hsv ▸ List.getElem_mem hs)
      · obtain ⟨r, hr, hkr, heq⟩ := mem_drop_iff_exists_le_getElem.mp hsR
        have := hnd.getElem_inj_iff.mp heq; omega
    exact hopt.2.1 ⟨X, Y, P', hP'pw, Set.ncard_lt_ncard
      ((Set.ssubset_iff_of_subset hsubset).mpr ⟨P[s]'hs, ⟨List.getElem_mem hs, hsY⟩, hsNot⟩)
      (Set.toFinite _)⟩
  exact hbad (subpath_window G X Y P hP p₁ pₙ hhead hlast v h k (by omega) hk
    (fun t ht hadj => hext t ht hadj) hnoGapY (fun hvc => absurd hvc hvX))

/-- Gluing `Q.reverse` to `P.drop k` yields an induced path from `q` to `pₙ`. -/
private theorem glued_suffix_isPathFrom {G : SimpleGraph V} {P Q : List V} {pₙ v q : V}
    (hP : IsPathList G P) (hlast : P.getLast? = some pₙ) (hvP : v ∉ P)
    {i j h k : ℕ} (hk : k < P.length) (hjk : j < k) (hvk : G.Adj v (P[k]'hk))
    (hext : ∀ (t : ℕ) (ht : t < P.length), G.Adj v (P[t]'ht) → h ≤ t ∧ t ≤ k)
    (hQ : IsPathFrom G Q v q)
    (hQsub : ∀ w ∈ Q, w ≠ v → ∃ (t : ℕ) (ht : t < P.length), i < t ∧ t < j ∧ (P[t]'ht) = w) :
    IsPathFrom G (Q.reverse ++ P.drop k) q pₙ := by
  have hnd : P.Nodup := hP.nodup
  have h0lt : 0 < P.length := by omega
  have hnlt : P.length - 1 < P.length := by omega
  have hpn : P[P.length - 1]'hnlt = pₙ := getElem_last_of_getLast? hlast h0lt
  have hRfrom : IsPathFrom G (P.drop k) (P[k]'hk) pₙ := by
    have hs := isPathFrom_slice' hP (by omega : k ≤ P.length - 1) hnlt
    rw [hpn, show P.length - 1 - k + 1 = P.length - k by omega] at hs
    have htake : (P.drop k).take (P.length - k) = P.drop k := by
      rw [← List.length_drop]; exact List.take_length
    rwa [htake] at hs
  refine glue_path (isPathFrom_reverse hQ) hRfrom ?_ ?_
  · intro x hxQ hxR
    rcases eq_or_ne x v with rfl | hxv
    · obtain ⟨t, ht, -, heq⟩ := mem_drop_iff_exists_le_getElem.mp hxR;
        exact hvP (heq ▸ List.getElem_mem ht)
    · obtain ⟨s, hs, -, hsj, heqs⟩ := hQsub x (List.mem_reverse.mp hxQ) hxv
      obtain ⟨t, ht, hkt, heqt⟩ := mem_drop_iff_exists_le_getElem.mp hxR
      have : s = t := hnd.getElem_inj_iff.mp (heqs.trans heqt.symm); omega
  · intro x hxQ y hyR
    obtain ⟨t, ht, hkt, rfl⟩ := mem_drop_iff_exists_le_getElem.mp hyR
    constructor
    · intro hadj
      rcases eq_or_ne x v with rfl | hxv
      · have htk := (hext t ht hadj).2
        exact ⟨rfl, getElem_eq_of_index_eq P (by omega) ht hk⟩
      · obtain ⟨s, hs, -, hsj, rfl⟩ := hQsub x (List.mem_reverse.mp hxQ) hxv
        have hidx := (hP.adj_iff hs ht).mp hadj; omega
    · rintro ⟨rfl, heq⟩
      have heq' : t = k := hnd.getElem_inj_iff.mp heq; subst t; exact hvk

/-- Gluing `Q.reverse` to `P.drop k` yields an odd-length path from `q` to `pₙ`. -/
private theorem odd_glued_suffix_of_window_path [Finite V] {G : SimpleGraph V} (hBerge : IsBerge G)
    {X Y : Set V} {P Q : List V} {p₁ pₙ v q : V}
    (hXY : Disjoint X Y) (hXanti : AnticonnectedSet G X) (hYanti : AnticonnectedSet G Y)
    (hcompl : G.IsCompleteBetween X Y)
    (hP : IsPathList G P) (hlen7 : 7 ≤ P.length) (hhead : P.head? = some p₁)
    (hlast : P.getLast? = some pₙ) (houtU : ∀ w ∈ P, w ∉ X ∪ Y)
    (hXuniq : ∀ w ∈ P, VertexComplete G w X ↔ w = p₁ ∨ w = pₙ) (hp₁Y : VertexComplete G p₁ Y)
    (hvXY : v ∉ X ∪ Y) (hvP : v ∉ P) (hvX : ¬ VertexComplete G v X) (hv0 : ¬ G.Adj v p₁)
    {i j h k : ℕ} (hj : j < P.length) (h1i : 1 ≤ i) (hij : i ≤ j)
    (hk : k < P.length) (hjk : j < k) (hvk : G.Adj v (P[k]'hk))
    (hext : ∀ (t : ℕ) (ht : t < P.length), G.Adj v (P[t]'ht) → h ≤ t ∧ t ≤ k)
    (hminmax : ∀ (t : ℕ) (ht : t < P.length), 1 ≤ t →
      VertexComplete G (P[t]'ht) Y → i ≤ t ∧ t ≤ j)
    (hQ : IsPathFrom G Q v q) (hQlen1 : 1 ≤ pathLength Q) (hvq : v ≠ q)
    (hQY : ∀ w ∈ Q, VertexComplete G w Y ↔ w = q)
    (hQsub : ∀ w ∈ Q, w ≠ v → ∃ (t : ℕ) (ht : t < P.length), i < t ∧ t < j ∧ (P[t]'ht) = w) :
    Odd (pathLength Q + (P.length - k)) := by
  have hnd : P.Nodup := hP.nodup
  have h0lt : 0 < P.length := by omega
  have hnlt : P.length - 1 < P.length := by omega
  have hp0 : P[0]'h0lt = p₁ := getElem_zero_of_head? hhead h0lt
  have hpn : P[P.length - 1]'hnlt = pₙ := getElem_last_of_getLast? hlast h0lt
  set RQ : List V := Q.reverse ++ P.drop k with hRQdef
  have hRQfrom : IsPathFrom G RQ q pₙ :=
    glued_suffix_isPathFrom hP hlast hvP hk hjk hvk hext hQ hQsub
  have hRQmem : ∀ x : V, x ∈ RQ ↔ x ∈ Q ∨ x ∈ P.drop k := fun x => by simp [RQ]
  have hRQlen : pathLength RQ = pathLength Q + (P.length - k) := by
    rw [pathLength.eq_1, pathLength.eq_1, hRQdef, List.length_append, List.length_reverse,
      List.length_drop]
    have := path_length_pos hQ.1; omega
  have hRQout : ∀ x ∈ RQ, x ∉ Y ∪ X := fun x hx hxy => by
    rcases (hRQmem x).mp hx with hxQ | hxR
    · rcases eq_or_ne x v with rfl | hxv
      · exact hxy.elim (fun h => hvXY (Or.inr h)) (fun h => hvXY (Or.inl h))
      · obtain ⟨t, ht, -, -, rfl⟩ := hQsub x hxQ hxv
        exact hxy.elim (fun h => houtU _ (List.getElem_mem ht) (Or.inr h))
          (fun h => houtU _ (List.getElem_mem ht) (Or.inl h))
    · obtain ⟨t, ht, -, rfl⟩ := mem_drop_iff_exists_le_getElem.mp hxR
      exact hxy.elim (fun h => houtU _ (List.getElem_mem ht) (Or.inr h))
        (fun h => houtU _ (List.getElem_mem ht) (Or.inl h))
  have hRQY : ∀ x ∈ RQ, VertexComplete G x Y ↔ x = q := fun x hx => by
    rcases (hRQmem x).mp hx with hxQ | hxR
    · exact hQY x hxQ
    · obtain ⟨t, ht, hkt, rfl⟩ := mem_drop_iff_exists_le_getElem.mp hxR
      refine ⟨fun htY => by have := (hminmax t ht (by omega) htY).2; omega, fun heq => ?_⟩
      obtain ⟨s, hs, -, hsj, heqs⟩ := hQsub q (List.mem_of_mem_getLast? hQ.2.2) hvq.symm
      obtain ⟨r, hr, hkr, heqr⟩ := mem_drop_iff_exists_le_getElem.mp (heq ▸ hxR)
      have := hnd.getElem_inj_iff.mp (heqs.trans heqr.symm); omega
  have hRQX : ∀ x ∈ RQ, VertexComplete G x X ↔ x = pₙ := fun x hx => by
    rcases (hRQmem x).mp hx with hxQ | hxR
    · constructor
      · intro hxX
        rcases eq_or_ne x v with rfl | hxv
        · exact absurd hxX hvX
        · obtain ⟨t, ht, hit, -, rfl⟩ := hQsub x hxQ hxv
          rcases (hXuniq _ (List.getElem_mem ht)).mp hxX with hp | hn
          · rw [← hp0] at hp; have := hnd.getElem_inj_iff.mp hp; omega
          · exact hn
      · intro heq
        rcases eq_or_ne x v with rfl | hxv
        · exact absurd (heq ▸ List.mem_of_mem_getLast? hlast) hvP
        · obtain ⟨t, ht, -, htj, heqt⟩ := hQsub x hxQ hxv
          rw [heq, ← hpn] at heqt; have := hnd.getElem_inj_iff.mp heqt; omega
    · obtain ⟨t, ht, hkt, rfl⟩ := mem_drop_iff_exists_le_getElem.mp hxR
      refine ⟨fun hxX => ?_, fun hn => (hXuniq _ (List.getElem_mem ht)).mpr (Or.inr hn)⟩
      rcases (hXuniq _ (List.getElem_mem ht)).mp hxX with hp | hn
      · rw [← hp0] at hp; have := hnd.getElem_inj_iff.mp hp; omega
      · exact hn
  have hp1NotRQ : p₁ ∉ RQ := fun hpRQ => by
    rcases (hRQmem p₁).mp hpRQ with hpQ | hpR
    · rcases eq_or_ne p₁ v with heq | hne
      · exact hvP (heq ▸ List.mem_of_mem_head? hhead)
      · obtain ⟨t, ht, hit, -, heqt⟩ := hQsub p₁ hpQ hne
        rw [← hp0] at heqt; have := hnd.getElem_inj_iff.mp heqt; omega
    · obtain ⟨t, ht, hkt, heqt⟩ := mem_drop_iff_exists_le_getElem.mp hpR
      rw [← hp0] at heqt; have := hnd.getElem_inj_iff.mp heqt; omega
  have hp1AntiRQ : ∀ x ∈ RQ, ¬ G.Adj p₁ x := fun x hx => by
    rcases (hRQmem x).mp hx with hxQ | hxR
    · rcases eq_or_ne x v with rfl | hxv
      · exact fun h => hv0 h.symm
      · obtain ⟨t, ht, hit, -, rfl⟩ := hQsub x hxQ hxv
        rw [← hp0]; exact path_not_adj_of_gap hP h0lt ht (by omega) (by omega)
    · obtain ⟨t, ht, hkt, rfl⟩ := mem_drop_iff_exists_le_getElem.mp hxR
      rw [← hp0]; exact path_not_adj_of_gap hP h0lt ht (by omega) (by omega)
  have hp1X : VertexComplete G p₁ X := (hXuniq p₁ (List.mem_of_mem_head? hhead)).mpr (Or.inl rfl)
  have hp1Out := houtU p₁ (List.mem_of_mem_head? hhead)
  have hbalY : Balanced G ({x : V | x ∈ RQ} \ {q}) Y :=
    balanced_of_complete_anticomplete_vertex G hBerge _ Y p₁
      (fun hp => hp.elim (fun h => hp1NotRQ h.1) (fun h => hp1Out (Or.inr h)))
      hp₁Y (fun x hxA => hp1AntiRQ x hxA.1)
  have hbalX : Balanced G ({x : V | x ∈ RQ} \ {pₙ}) X :=
    balanced_of_complete_anticomplete_vertex G hBerge _ X p₁
      (fun hp => hp.elim (fun h => hp1NotRQ h.1) (fun h => hp1Out (Or.inl h)))
      hp1X (fun x hxA => hp1AntiRQ x hxA.1)
  rw [← hRQlen]
  by_contra hnot
  have hres := paths_or_antipaths_of_complete_pair G hBerge Y X hXY.symm hYanti hXanti
    (fun _ hy _ hx => (hcompl hx hy).symm) RQ q pₙ hRQfrom.1 hRQout
    (Nat.not_odd_iff_even.mp hnot) (by rw [hRQlen]; omega) hRQfrom.2.1 hRQfrom.2.2 hRQY hRQX
  exact hres.2.elim (fun hn => hn hbalY) (fun hn => hn hbalX)

/-- Gluing `P.take (h + 1)` to `Q` yields an induced path from `p₁` to `q`. -/
private theorem glued_prefix_isPathFrom {G : SimpleGraph V} {P Q : List V} {p₁ v q : V}
    (hP : IsPathList G P) (hhead : P.head? = some p₁) (hvP : v ∉ P)
    {i j h k : ℕ} (hh : h < P.length) (hhpos : 0 < h) (hhi : h < i) (hvh : G.Adj v (P[h]'hh))
    (hext : ∀ (t : ℕ) (ht : t < P.length), G.Adj v (P[t]'ht) → h ≤ t ∧ t ≤ k)
    (hQ : IsPathFrom G Q v q)
    (hQsub : ∀ w ∈ Q, w ≠ v → ∃ (t : ℕ) (ht : t < P.length), i < t ∧ t < j ∧ (P[t]'ht) = w) :
    IsPathFrom G (P.take (h + 1) ++ Q) p₁ q := by
  have hnd : P.Nodup := hP.nodup
  have h0lt : 0 < P.length := by omega
  have hp0 : P[0]'h0lt = p₁ := getElem_zero_of_head? hhead h0lt
  have hLfrom : IsPathFrom G (P.take (h + 1)) p₁ (P[h]'hh) := by
    have hs := isPathFrom_slice hP hhpos hh; rw [hp0] at hs; simpa using hs
  refine glue_path hLfrom hQ ?_ ?_
  · intro x hxL hxQ
    obtain ⟨s, hs, hsh, heqs⟩ := (mem_take_succ_iff hh x).mp hxL
    rcases eq_or_ne x v with heq | hxv
    · exact hvP (heq ▸ heqs ▸ List.getElem_mem hs)
    · obtain ⟨t, ht, hit, -, heqt⟩ := hQsub x hxQ hxv
      have := hnd.getElem_inj_iff.mp (heqs.trans heqt.symm); omega
  · intro x hxL y hyQ
    obtain ⟨s, hs, hsh, rfl⟩ := (mem_take_succ_iff hh x).mp hxL
    constructor
    · intro hadj
      rcases eq_or_ne y v with rfl | hyv
      · have hhs := (hext s hs hadj.symm).1
        exact ⟨getElem_eq_of_index_eq P (by omega) hs hh, rfl⟩
      · obtain ⟨t, ht, hit, -, rfl⟩ := hQsub y hyQ hyv
        have hidx := (hP.adj_iff hs ht).mp hadj; omega
    · rintro ⟨heq, rfl⟩
      have hsEq : s = h := hnd.getElem_inj_iff.mp heq; subst s; exact hvh.symm

/-- Reorients an odd antipath between the two interior vertices `[c, d]` of a length-three path so
that it runs from `v` to `u`. -/
private theorem antipath_between_two_interior_vertices {G : SimpleGraph V} {Z : Set V}
    {L₀ S : List V} {u v c d : V} (huv : u ≠ v)
    (huI : u ∈ interior L₀) (hvI : v ∈ interior L₀) (hInt : interior L₀ = [c, d])
    (hS : IsAntipathFrom G S c d) (hSodd : Odd (pathLength S))
    (hSint : ∀ x ∈ interior S, x ∈ Z) :
    ∃ S' : List V, IsAntipathFrom G S' v u ∧ Odd (pathLength S') ∧
      ∀ x ∈ interior S', x ∈ Z := by
  rw [hInt] at huI hvI
  rcases (by simpa using huI : u = c ∨ u = d) with huc | hud <;>
    rcases (by simpa using hvI : v = c ∨ v = d) with hvc | hvd
  · exact absurd (huc.trans hvc.symm) huv
  · exact ⟨S.reverse, by simpa [hvd, huc] using isAntipathFrom_reverse hS,
      by simpa [pathLength_reverse] using hSodd, fun x hx => hSint x (mem_interior_reverse.mp hx)⟩
  · exact ⟨S, by simpa [hvc, hud] using hS, hSodd, hSint⟩
  · exact absurd (hud.trans hvd.symm) huv

/-- An odd path of length at least two whose only `Z`-complete vertices are its endpoints must have
length three and yields an odd `Z`-interior antipath between any two distinct interior vertices. -/
private theorem short_antipath_of_odd_path_only_ends [Finite V] {G : SimpleGraph V} (hF5 : InF5 G)
    {Z : Set V} {R : List V} {a b u v : V}
    (hRfrom : IsPathFrom G R a b) (hRodd : Odd (pathLength R)) (hRlen2 : 2 ≤ pathLength R)
    (hRout : ∀ z ∈ Z, z ∉ R) (hZanti : AnticonnectedSet G Z)
    (haZ : VertexComplete G a Z) (hbZ : VertexComplete G b Z)
    (hRZ : ∀ x ∈ R, VertexComplete G x Z → x = a ∨ x = b)
    (huv : u ≠ v) (huInt : u ∈ interior R) (hvInt : v ∈ interior R) :
    pathLength R = 3 ∧ ∃ S : List V, IsAntipathFrom G S v u ∧ Odd (pathLength S) ∧
      ∀ x ∈ interior S, x ∈ Z := by
  rcases complete_edge_or_short_of_odd_path G hF5 R a b hRfrom hRodd Z hRout hZanti haZ hbZ with
      ⟨x, hx, y, hy, hxy, hxZ, hyZ⟩ | ⟨hlen3, c, d, hInt, S, hS, hSodd, hSint⟩
  · rcases hRZ x hx hxZ with rfl | rfl <;> rcases hRZ y hy hyZ with rfl | rfl
    · exact (G.irrefl hxy).elim
    · exact (not_adj_of_two_le_pathLength hRfrom hRlen2 hxy).elim
    · exact (not_adj_of_two_le_pathLength hRfrom hRlen2 hxy.symm).elim
    · exact (G.irrefl hxy).elim
  · exact ⟨hlen3, antipath_between_two_interior_vertices huv huInt hvInt hInt hS hSodd hSint⟩

/-- From the odd path among `P.take (h + 1) ++ Q` and `P'`, we deduce `h = 1` and an odd antipath
between `v` and `P[1]` with interior in `Y` or in `X`. -/
private theorem exists_odd_antipath_from_window_paths [Finite V] {G : SimpleGraph V} (hF5 : InF5 G)
    {X Y : Set V} {P Q : List V} {p₁ pₙ v q : V}
    (hXanti : AnticonnectedSet G X) (hYanti : AnticonnectedSet G Y)
    (hP : IsPathList G P) (hlen7 : 7 ≤ P.length) (hhead : P.head? = some p₁)
    (hlast : P.getLast? = some pₙ) (houtU : ∀ w ∈ P, w ∉ X ∪ Y)
    (hXuniq : ∀ w ∈ P, VertexComplete G w X ↔ w = p₁ ∨ w = pₙ) (hp₁Y : VertexComplete G p₁ Y)
    (hvXY : v ∉ X ∪ Y) (hvP : v ∉ P) (hvX : ¬ VertexComplete G v X)
    {i j h k : ℕ} (hh : h < P.length) (hk : k < P.length)
    (hhpos : 0 < h) (hhi : h < i) (hvh : G.Adj v (P[h]'hh))
    (hext : ∀ (t : ℕ) (ht : t < P.length), G.Adj v (P[t]'ht) → h ≤ t ∧ t ≤ k)
    (hminmax : ∀ (t : ℕ) (ht : t < P.length), 1 ≤ t →
      VertexComplete G (P[t]'ht) Y → i ≤ t ∧ t ≤ j)
    (hP'from : IsPathFrom G ((P.take (h + 1) ++ [v]) ++ P.drop k) p₁ pₙ)
    (hQ : IsPathFrom G Q v q) (hQlen1 : 1 ≤ pathLength Q) (hvq : v ≠ q) (hqY : VertexComplete G q Y)
    (hQY : ∀ w ∈ Q, VertexComplete G w Y ↔ w = q)
    (hQsub : ∀ w ∈ Q, w ≠ v → ∃ (t : ℕ) (ht : t < P.length), i < t ∧ t < j ∧ (P[t]'ht) = w)
    (hRQodd : Odd (pathLength Q + (P.length - k))) :
    h = 1 ∧
      ((∃ S : List V, IsAntipathFrom G S v (P[1]'(by omega)) ∧
          Odd (pathLength S) ∧ ∀ x ∈ interior S, x ∈ Y) ∨
        (∃ S : List V, IsAntipathFrom G S v (P[1]'(by omega)) ∧
          Odd (pathLength S) ∧ ∀ x ∈ interior S, x ∈ X)) := by
  have hnd : P.Nodup := hP.nodup
  have h0lt : 0 < P.length := by omega
  have hnlt : P.length - 1 < P.length := by omega
  have hp0 : P[0]'h0lt = p₁ := getElem_zero_of_head? hhead h0lt
  have hpn : P[P.length - 1]'hnlt = pₙ := getElem_last_of_getLast? hlast h0lt
  set A : List V := P.take (h + 1) ++ Q with hAdef
  have hAfrom : IsPathFrom G A p₁ q :=
    glued_prefix_isPathFrom hP hhead hvP hh hhpos hhi hvh hext hQ hQsub
  have hAlen : pathLength A = h + 1 + pathLength Q := by
    rw [pathLength.eq_1, pathLength.eq_1, hAdef, List.length_append, List.length_take]
    have := path_length_pos hQ.1; omega
  set P' : List V := (P.take (h + 1) ++ [v]) ++ P.drop k with hP'def
  have hBlen : pathLength P' = h + 1 + (P.length - k) := by
    rw [pathLength.eq_1, hP'def, List.length_append, List.length_append, List.length_take,
      List.length_singleton, List.length_drop]; omega
  have hoddPaths : Odd (pathLength A) ∨ Odd (pathLength P') := by
    by_cases hAo : Odd (pathLength A)
    · exact Or.inl hAo
    · right
      rw [Nat.not_odd_iff_even, Nat.even_iff, hAlen] at hAo
      rw [Nat.odd_iff] at hRQodd ⊢; rw [hBlen]; omega
  have hp1ne : P[1]'(by omega) ≠ p₁ := by
    rw [← hp0]; exact path_ne_of_ne_index hP (by omega) h0lt (by omega)
  have hp1nePn : P[1]'(by omega) ≠ pₙ := by
    rw [← hpn]; exact path_ne_of_ne_index hP (by omega) hnlt (by omega)
  have hp1neQ : P[1]'(by omega) ≠ q := fun he => by
    obtain ⟨t, ht, hit, -, heqt⟩ := hQsub q (List.mem_of_mem_getLast? hQ.2.2) hvq.symm
    have : t = 1 := hnd.getElem_inj_iff.mp (heqt.trans he.symm); omega
  have hp1v : P[1]'(by omega) ≠ v := fun he => hvP (he ▸ List.getElem_mem (by omega))
  have hp1L : P[1]'(by omega) ∈ P.take (h + 1) :=
    (mem_take_succ_iff hh _).mpr ⟨1, by omega, by omega, rfl⟩
  rcases hoddPaths with hAo | hBo
  · have hAoutY : ∀ y ∈ Y, y ∉ A := fun y hy hmem => by
      rcases List.mem_append.mp (hAdef ▸ hmem) with hxL | hxQ
      · exact houtU _ (List.mem_of_mem_take hxL) (Or.inr hy)
      · rcases eq_or_ne y v with rfl | hxv
        · exact hvXY (Or.inr hy)
        · obtain ⟨t, ht, -, -, rfl⟩ := hQsub y hxQ hxv
          exact houtU _ (List.getElem_mem ht) (Or.inr hy)
    have hAY : ∀ x ∈ A, VertexComplete G x Y → x = p₁ ∨ x = q := fun x hx hxY => by
      rcases List.mem_append.mp (hAdef ▸ hx) with hxL | hxQ
      · obtain ⟨t, ht, hth, rfl⟩ := (mem_take_succ_iff hh x).mp hxL
        by_cases ht0 : t = 0
        · exact Or.inl ((getElem_eq_of_index_eq P ht0 ht h0lt).trans hp0)
        · have := (hminmax t ht (by omega) hxY).1; omega
      · exact Or.inr ((hQY x hxQ).mp hxY)
    obtain ⟨hlen3, hS⟩ := short_antipath_of_odd_path_only_ends hF5 hAfrom hAo (by rw [hAlen]; omega)
      hAoutY hYanti hp₁Y hqY hAY hp1v
      ((mem_interior_iff_of_pathFrom hAfrom).mpr
        ⟨hAdef ▸ List.mem_append_left _ hp1L, hp1ne, hp1neQ⟩)
      ((mem_interior_iff_of_pathFrom hAfrom).mpr
        ⟨hAdef ▸ List.mem_append_right _ (List.mem_of_mem_head? hQ.2.1),
          fun he => hvP (he ▸ List.mem_of_mem_head? hhead), hvq⟩)
    exact ⟨by rw [hAlen] at hlen3; omega, Or.inl hS⟩
  · have hBoutX : ∀ x ∈ X, x ∉ P' := fun x hx hmem => by
      rcases List.mem_append.mp (hP'def ▸ hmem) with hxLV | hxR
      · rcases List.mem_append.mp hxLV with hxL | hxv
        · exact houtU _ (List.mem_of_mem_take hxL) (Or.inl hx)
        · exact hvXY (Or.inl (List.mem_singleton.mp hxv ▸ hx))
      · exact houtU _ (List.mem_of_mem_drop hxR) (Or.inl hx)
    have hBX : ∀ x ∈ P', VertexComplete G x X → x = p₁ ∨ x = pₙ := fun x hx hxX => by
      rcases List.mem_append.mp (hP'def ▸ hx) with hxLV | hxR
      · rcases List.mem_append.mp hxLV with hxL | hxv
        · exact (hXuniq _ (List.mem_of_mem_take hxL)).mp hxX
        · exact absurd (List.mem_singleton.mp hxv ▸ hxX) hvX
      · exact (hXuniq _ (List.mem_of_mem_drop hxR)).mp hxX
    obtain ⟨hlen3, hS⟩ := short_antipath_of_odd_path_only_ends hF5 hP'from hBo
      (by rw [hBlen]; omega)
      hBoutX hXanti ((hXuniq p₁ (List.mem_of_mem_head? hhead)).mpr (Or.inl rfl))
      ((hXuniq pₙ (List.mem_of_mem_getLast? hlast)).mpr (Or.inr rfl)) hBX hp1v
      ((mem_interior_iff_of_pathFrom hP'from).mpr
        ⟨hP'def ▸ List.mem_append_left _ (List.mem_append_left _ hp1L), hp1ne, hp1nePn⟩)
      ((mem_interior_iff_of_pathFrom hP'from).mpr
        ⟨hP'def ▸ List.mem_append_left _ (List.mem_append_right _ (List.mem_singleton_self v)),
          fun he => hvP (he ▸ List.mem_of_mem_head? hhead),
          fun he => hvP (he ▸ List.mem_of_mem_getLast? hlast)⟩)
    exact ⟨by rw [hBlen] at hlen3; omega, Or.inr hS⟩

/-- An odd antipath between `v` and `P[1]` with interior in `X` or `Y` upgrades to both, forcing
`v` to see both `pₙ` and `q`, which contradicts `Odd (pathLength Q + (P.length - k))`. -/
private theorem false_of_odd_antipath_to_second {G : SimpleGraph V} (hBerge : IsBerge G)
    {X Y : Set V} {P Q : List V} {p₁ pₙ v q : V}
    (hXY : Disjoint X Y) (hXanti : AnticonnectedSet G X) (hYanti : AnticonnectedSet G Y)
    (hcompl : G.IsCompleteBetween X Y)
    (hP : IsPathList G P) (hlen7 : 7 ≤ P.length) (hhead : P.head? = some p₁)
    (hlast : P.getLast? = some pₙ) (houtU : ∀ w ∈ P, w ∉ X ∪ Y)
    (hXuniq : ∀ w ∈ P, VertexComplete G w X ↔ w = p₁ ∨ w = pₙ)
    (hP1Y : ∀ h1 : 1 < P.length, ¬ VertexComplete G (P[1]'h1) Y)
    (hvXY : v ∉ X ∪ Y) (hvY : ¬ VertexComplete G v Y) (hvX : ¬ VertexComplete G v X)
    {i j k : ℕ} (h2i : 2 ≤ i) (hk : k < P.length)
    (hvp1 : G.Adj v (P[1]'(by omega)))
    (hext : ∀ (t : ℕ) (ht : t < P.length), G.Adj v (P[t]'ht) → 1 ≤ t ∧ t ≤ k)
    (hQ : IsPathFrom G Q v q) (hvq : v ≠ q) (hqY : VertexComplete G q Y)
    (hQsub : ∀ w ∈ Q, w ≠ v → ∃ (t : ℕ) (ht : t < P.length), i < t ∧ t < j ∧ (P[t]'ht) = w)
    (hRQodd : Odd (pathLength Q + (P.length - k)))
    (hOddAnti : (∃ S : List V, IsAntipathFrom G S v (P[1]'(by omega)) ∧
        Odd (pathLength S) ∧ ∀ x ∈ interior S, x ∈ Y) ∨
      (∃ S : List V, IsAntipathFrom G S v (P[1]'(by omega)) ∧
        Odd (pathLength S) ∧ ∀ x ∈ interior S, x ∈ X)) : False := by
  have h0lt : 0 < P.length := by omega
  have hnlt : P.length - 1 < P.length := by omega
  have hp0 : P[0]'h0lt = p₁ := getElem_zero_of_head? hhead h0lt
  have hpn : P[P.length - 1]'hnlt = pₙ := getElem_last_of_getLast? hlast h0lt
  have hp1mem : P[1]'(by omega) ∈ P := List.getElem_mem (by omega)
  have hp1ne : P[1]'(by omega) ≠ p₁ := by
    rw [← hp0]; exact path_ne_of_ne_index hP (by omega) h0lt (by omega)
  have hp1nePn : P[1]'(by omega) ≠ pₙ := by
    rw [← hpn]; exact path_ne_of_ne_index hP (by omega) hnlt (by omega)
  have hvNotX : v ∉ X := fun h => hvXY (Or.inl h)
  have hvNotY : v ∉ Y := fun h => hvXY (Or.inr h)
  have hp1NotX : P[1]'(by omega) ∉ X := fun h => houtU _ hp1mem (Or.inl h)
  have hp1NotY : P[1]'(by omega) ∉ Y := fun h => houtU _ hp1mem (Or.inr h)
  have hp1NotCompleteX : ¬ VertexComplete G (P[1]'(by omega)) X := fun hc =>
    ((hXuniq _ hp1mem).mp hc).elim hp1ne hp1nePn
  have hp1NotCompleteY : ¬ VertexComplete G (P[1]'(by omega)) Y := hP1Y (by omega)
  have miss_of_not_complete : ∀ {z : V} {S : Set V},
      ¬ VertexComplete G z S → ∃ x ∈ S, ¬ G.Adj z x := fun hn => by
    by_contra hc; push Not at hc; exact hn hc
  have hBoth :
      (∃ SX : List V, IsAntipathFrom G SX v (P[1]'(by omega)) ∧
        Odd (pathLength SX) ∧ ∀ x ∈ interior SX, x ∈ X) ∧
      (∃ SY : List V, IsAntipathFrom G SY v (P[1]'(by omega)) ∧
        Odd (pathLength SY) ∧ ∀ x ∈ interior SY, x ∈ Y) := by
    rcases hOddAnti with ⟨SY, hSY, hSYodd, hSYint⟩ | ⟨SX, hSX, hSXodd, hSXint⟩
    · obtain ⟨SX, hSX, hSXint⟩ := exists_antipath_interior_in hXanti hvNotX hp1NotX
        (miss_of_not_complete hvX) (miss_of_not_complete hp1NotCompleteX)
      have heven := even_add_pathLength_of_two_antipaths hBerge hXY hcompl hvp1 hvNotX hp1NotX
        hSY hSYint hSX hSXint
      rw [Nat.even_iff] at heven; rw [Nat.odd_iff] at hSYodd
      exact ⟨⟨SX, hSX, Nat.odd_iff.mpr (by omega), hSXint⟩,
        ⟨SY, hSY, Nat.odd_iff.mpr hSYodd, hSYint⟩⟩
    · obtain ⟨SY, hSY, hSYint⟩ := exists_antipath_interior_in hYanti hvNotY hp1NotY
        (miss_of_not_complete hvY) (miss_of_not_complete hp1NotCompleteY)
      have heven := even_add_pathLength_of_two_antipaths hBerge hXY hcompl hvp1 hvNotX hp1NotX
        hSY hSYint hSX hSXint
      rw [Nat.even_iff] at heven; rw [Nat.odd_iff] at hSXodd
      exact ⟨⟨SX, hSX, Nat.odd_iff.mpr hSXodd, hSXint⟩,
        ⟨SY, hSY, Nat.odd_iff.mpr (by omega), hSYint⟩⟩
  obtain ⟨⟨SX, hSX, hSXodd, hSXint⟩, ⟨SY, hSY, hSYodd, hSYint⟩⟩ := hBoth
  have hcoverX : ∀ z : V, VertexComplete G z X → G.Adj z v ∨ G.Adj z (P[1]'(by omega)) := by
    intro z hzX; by_contra hnone; push Not at hnone
    exact (Nat.not_even_iff_odd.mpr hSXodd) (even_pathLength_of_witness hBerge hvp1 hzX
      hnone.1 hnone.2 (fun he => hvX (he ▸ hzX)) (fun he => hp1NotCompleteX (he ▸ hzX)) hSX hSXint)
  have hcoverY : ∀ z : V, VertexComplete G z Y → G.Adj z v ∨ G.Adj z (P[1]'(by omega)) := by
    intro z hzY; by_contra hnone; push Not at hnone
    exact (Nat.not_even_iff_odd.mpr hSYodd) (even_pathLength_of_witness hBerge hvp1 hzY
      hnone.1 hnone.2 (fun he => hvY (he ▸ hzY)) (fun he => hp1NotCompleteY (he ▸ hzY)) hSY hSYint)
  have hpₙX : VertexComplete G pₙ X := (hXuniq pₙ (List.mem_of_mem_getLast? hlast)).mpr (Or.inr rfl)
  have hvpn : G.Adj v pₙ := (hcoverX pₙ hpₙX).elim (fun h => h.symm)
    (fun h => absurd h (hpn ▸ path_not_adj_of_gap hP hnlt (by omega) (by omega) (by omega)))
  have hkLast : k = P.length - 1 := by
    have := hext (P.length - 1) hnlt (hpn.symm ▸ hvpn); omega
  obtain ⟨tq, htq, hitq, -, heqq⟩ := hQsub q (List.mem_of_mem_getLast? hQ.2.2) hvq.symm
  have hqvAdj : G.Adj q v := (hcoverY q hqY).elim id
    (fun h => absurd h (heqq ▸ path_not_adj_of_gap hP htq (by omega) (by omega) (by omega)))
  have hQone : pathLength Q = 1 := pathLength_one_of_ends_adj hQ hqvAdj.symm
  rw [Nat.odd_iff, hQone, hkLast] at hRQodd; omega

/-- Let `G` be in `F₇`, and let `(X, Y, P)` be an optimal pseudowheel, where `P` runs from `p₁` to
`pₙ`. Let `v` be a vertex outside `X ∪ Y` and `P` that is not `Y`-complete. Let `i` and `j` be the
first and last positions after `p₁` with a `Y`-complete vertex. Under the remaining case
assumptions, there is no path `Q` from `v` to a vertex `q` whose only `Y`-complete vertex is `q` and
whose other vertices lie strictly between positions `i` and `j`. -/
theorem false_of_path_into_window [Finite V] (G : SimpleGraph V) (hG : InF7 G) (X Y : Set V)
    (P : List V) (p₁ pₙ v : V) (hopt : OptimalPseudowheel G X Y P)
    (hhead : P.head? = some p₁) (hlast : P.getLast? = some pₙ)
    (hvXY : v ∉ X ∪ Y) (hvP : v ∉ P) (hvY : ¬ VertexComplete G v Y)
    (hvX : ¬ VertexComplete G v X) (hv0 : ¬ G.Adj v p₁)
    (hbad : ¬ VertexHasCoveringSubpath G X Y P p₁ pₙ v)
    (i j : ℕ) (hi : i < P.length) (hj : j < P.length) (h1i : 1 ≤ i)
    (hij : i ≤ j) (hYi : VertexComplete G (P[i]'hi) Y)
    (hYj : VertexComplete G (P[j]'hj) Y)
    (hminmax : ∀ (t : ℕ) (ht : t < P.length), 1 ≤ t →
      VertexComplete G (P[t]'ht) Y → i ≤ t ∧ t ≤ j)
    (Q : List V) (q : V) (hQ : IsPathFrom G Q v q)
    (hQY : ∀ w ∈ Q, VertexComplete G w Y ↔ w = q)
    (hQsub : ∀ w ∈ Q, w ≠ v → ∃ (t : ℕ) (ht : t < P.length),
      i < t ∧ t < j ∧ (P[t]'ht) = w) : False := by
  classical
  obtain ⟨hP, hlen7, -, houtU, hXuniq, hp₁Y, -, hP1Y, -⟩ :=
    pseudowheel_basic_facts G hG X Y P p₁ pₙ hopt.1 hhead hlast
  obtain ⟨hXY, -, -, hXanti, hYanti, hcompl⟩ := hopt.1.1
  have ⟨⟨hF5, _⟩, _⟩ := hG
  have ⟨⟨⟨hBerge, _⟩, _⟩, _⟩ := hF5
  have h0lt : 0 < P.length := by omega
  have hp0 : P[0]'h0lt = p₁ := getElem_zero_of_head? hhead h0lt
  have hQpos : 0 < Q.length := path_length_pos hQ.1
  have hqY : VertexComplete G q Y := (hQY q (List.mem_of_mem_getLast? hQ.2.2)).mpr rfl
  have hvq : v ≠ q := fun he => hvY (he ▸ hqY)
  have hQlen1 : 1 ≤ pathLength Q := by
    rw [pathLength.eq_1]; by_contra hc
    obtain ⟨x, hx⟩ := List.length_eq_one_iff.mp (show Q.length = 1 by omega)
    rw [hx] at hQ; exact hvq (by simpa using hQ.2.1.symm.trans hQ.2.2)
  have hexNbr : ∃ t, t < P.length ∧ 0 ≤ t ∧ (∃ ht : t < P.length, G.Adj v (P[t]'ht)) := by
    have hQ1 : 1 < Q.length := by rw [pathLength.eq_1] at hQlen1; omega
    have hadj := path_adj_succ hQ.1 (i := 0) hQ1
    have hQ0 : Q[0]'(by omega) = v := getElem_zero_of_head? hQ.2.1 (by omega)
    obtain ⟨t, ht, -, -, heq⟩ := hQsub _ (List.getElem_mem hQ1) fun he => by
      have := (hQ.1.nodup).getElem_inj_iff.mp (he.trans hQ0.symm); omega
    exact ⟨t, ht, Nat.zero_le _, ht, by rw [hQ0, ← heq] at hadj; exact hadj⟩
  obtain ⟨h, k, hh, hk, -, hhk, hvhEx, hvkEx, hext0⟩ :=
    exists_minmax_index P.length 0 (fun t => ∃ ht : t < P.length, G.Adj v (P[t]'ht)) hexNbr
  have hvh : G.Adj v (P[h]'hh) := by simpa only using hvhEx.choose_spec
  have hvk : G.Adj v (P[k]'hk) := by simpa only using hvkEx.choose_spec
  have hext : ∀ (t : ℕ) (ht : t < P.length), G.Adj v (P[t]'ht) → h ≤ t ∧ t ≤ k :=
    fun t ht hadj => hext0 t ht (Nat.zero_le _) ⟨ht, hadj⟩
  have hhpos : 0 < h := by
    by_contra hc; exact hv0 (hp0 ▸ by simpa [show h = 0 by omega] using hvh)
  have hgap : h + 2 ≤ k := by
    by_contra hc
    exact hbad (subpath_window G X Y P hP p₁ pₙ hhead hlast v h k hhk hk hext
      (fun _ _ _ _ => by omega) (fun hvc => absurd hvc hvX))
  have hP'from := path_replacing_window_isPathFrom hP hhead hlast hvP hh hk hhpos hgap hvh hvk hext
  have hhi : h < i := by
    by_contra hc
    exact no_outer_yComplete_of_bad_vertex hG hopt hhead hlast hvXY hvP hvY hvX hbad hh hk hhpos
      hgap hP'from hext hi (Or.inl ⟨h1i, by omega⟩) hYi
  have hjk : j < k := by
    by_contra hc
    exact no_outer_yComplete_of_bad_vertex hG hopt hhead hlast hvXY hvP hvY hvX hbad hh hk hhpos
      hgap hP'from hext hj (Or.inr (by omega)) hYj
  have hRQodd := odd_glued_suffix_of_window_path hBerge hXY hXanti hYanti hcompl hP hlen7 hhead
    hlast houtU hXuniq hp₁Y hvXY hvP hvX hv0 hj h1i hij hk hjk hvk hext hminmax hQ hQlen1 hvq hQY
    hQsub
  obtain ⟨hh1, hOddAnti⟩ := exists_odd_antipath_from_window_paths hF5 hXanti hYanti hP hlen7 hhead
    hlast houtU hXuniq hp₁Y hvXY hvP hvX hh hk hhpos hhi hvh hext hminmax hP'from hQ
    hQlen1 hvq hqY hQY hQsub hRQodd
  subst hh1
  exact false_of_odd_antipath_to_second hBerge hXY hXanti hYanti hcompl hP hlen7 hhead hlast houtU
    hXuniq hP1Y hvXY hvY hvX (by omega) hk hvh hext hQ hvq hqY hQsub hRQodd hOddAnti

/-- The pairs `{P[1], P[2]}` against `X` and `{p₁, P[1]}` against `Y ∪ {v}` are balanced when
`P[j]` (`j ≥ 5`) is complete to `Y ∪ {v}`. -/
private theorem balanced_prefix_pairs_of_late_complete {G : SimpleGraph V} (hBerge : IsBerge G)
    {X Y : Set V} {P : List V} {p₁ pₙ v : V}
    (hP : IsPathList G P) (hlen7 : 7 ≤ P.length) (hhead : P.head? = some p₁)
    (hlast : P.getLast? = some pₙ) (houtU : ∀ w ∈ P, w ∉ X ∪ Y) (hvP : v ∉ P)
    (hpₙX : VertexComplete G pₙ X) {j : ℕ} (hj : j < P.length) (hj5 : 5 ≤ j)
    (hjYv : VertexComplete G (P[j]'hj) (Y ∪ {v})) :
    Balanced G ({P[1]'(by omega), P[2]'(by omega)} : Set V) X ∧
      Balanced G ({p₁, P[1]'(by omega)} : Set V) (Y ∪ {v}) := by
  have h0lt : 0 < P.length := by omega
  have hnlt : P.length - 1 < P.length := by omega
  have hp0 : P[0]'h0lt = p₁ := getElem_zero_of_head? hhead h0lt
  have hpn : P[P.length - 1]'hnlt = pₙ := getElem_last_of_getLast? hlast h0lt
  have hnd : P.Nodup := hP.nodup
  refine ⟨balanced_of_complete_anticomplete_vertex G hBerge _ _ pₙ
      (fun h => h.elim (fun ha => by
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha
          rcases ha with he | he <;> (rw [← hpn] at he; have := hnd.getElem_inj_iff.mp he; omega))
        (fun hx => houtU pₙ (List.mem_of_mem_getLast? hlast) (Or.inl hx)))
      hpₙX (fun z hz => by
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
        rcases hz with rfl | rfl <;>
          (rw [← hpn]; exact path_not_adj_of_gap hP hnlt (by omega) (by omega) (by omega))),
    balanced_of_complete_anticomplete_vertex G hBerge _ _ (P[j]'hj)
      (fun h => h.elim (fun ha => by
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha
          rcases ha with he | he
          · rw [← hp0] at he; have := hnd.getElem_inj_iff.mp he; omega
          · have := hnd.getElem_inj_iff.mp he; omega)
        (fun hy => hy.elim (fun hyY => houtU _ (List.getElem_mem hj) (Or.inr hyY))
          (fun hv => hvP (by simpa using hv.symm ▸ List.getElem_mem hj))))
      hjYv (fun z hz => by
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
        rcases hz with rfl | rfl
        · rw [← hp0]; exact path_not_adj_of_gap hP hj h0lt (by omega) (by omega)
        · exact path_not_adj_of_gap hP hj (by omega) (by omega) (by omega))⟩

/-- Let `G` be in `F₇`, and let `(X, Y, P)` be an optimal pseudowheel, where `P` runs from `p₁` to
`pₙ`. Let `v` be a vertex outside `X ∪ Y` and `P` that is not `Y`-complete. Suppose `v` is
`X`-complete, not adjacent to `p₁`, and adjacent to every `Y`-complete vertex of `P` except possibly
those at positions `0` and `2`. Then `v` is not adjacent to the first `Y`-complete vertex after
`p₁`. -/
theorem not_adj_first_complete_of_xComplete [Finite V] (G : SimpleGraph V) (hG : InF7 G) (X Y :
    Set V)
    (P : List V) (p₁ pₙ v : V) (hopt : OptimalPseudowheel G X Y P)
    (hhead : P.head? = some p₁) (hlast : P.getLast? = some pₙ)
    (hvXY : v ∉ X ∪ Y) (hvP : v ∉ P) (hvY : ¬ VertexComplete G v Y)
    (hvX : VertexComplete G v X) (hv0 : ¬ G.Adj v p₁)
    (i j : ℕ) (hi : i < P.length) (hj : j < P.length) (h1i : 1 ≤ i)
    (hYi : VertexComplete G (P[i]'hi) Y) (hYj : VertexComplete G (P[j]'hj) Y)
    (hminmax : ∀ (t : ℕ) (ht : t < P.length), 1 ≤ t →
      VertexComplete G (P[t]'ht) Y → i ≤ t ∧ t ≤ j)
    (hYadj : ∀ (t : ℕ) (ht : t < P.length), VertexComplete G (P[t]'ht) Y →
      t ≠ 0 → t ≠ 2 → G.Adj v (P[t]'ht)) :
    ¬ G.Adj v (P[i]'hi) := by
  classical
  obtain ⟨hP, hlen7, _, houtU, hXuniq, _, _, _, _⟩ :=
    pseudowheel_basic_facts G hG X Y P p₁ pₙ hopt.1 hhead hlast
  obtain ⟨hXY, _, _, hXanti, hYanti, hcompl⟩ := hopt.1.1
  have ⟨⟨hF5, _⟩, _⟩ := hG
  have ⟨⟨⟨hBerge, _⟩, _⟩, _⟩ := hF5
  have h0lt : 0 < P.length := by omega
  have hnlt : P.length - 1 < P.length := by omega
  have hp0 : P[0]'h0lt = p₁ := getElem_zero_of_head? hhead h0lt
  have hpn : P[P.length - 1]'hnlt = pₙ := getElem_last_of_getLast? hlast h0lt
  have hnd : P.Nodup := hP.nodup
  have hgap : 3 ≤ j - i :=
    three_le_sub_of_complete_window G hG X Y P p₁ pₙ hopt hhead hlast i j hminmax
  have hiEven : Even i := even_first_complete_index G hG X Y P p₁ pₙ hopt hhead hlast i hi h1i hYi
    (fun t ht ht1 htY => (hminmax t ht ht1 htY).1)
  intro hvi
  obtain ⟨y0, hy0Y, hvy0⟩ : ∃ y ∈ Y, ¬ G.Adj v y := by by_contra hc; push Not at hc; exact hvY hc
  let Yv : Set V := Y ∪ {v}
  have hvNotY : v ∉ Y := fun hv => hvXY (Or.inr hv)
  have hYvanti : AnticonnectedSet G Yv :=
    connectedSet_union_singleton (G := Gᶜ) hYanti ⟨y0, hy0Y, ⟨fun he => hvNotY (he ▸ hy0Y), hvy0⟩⟩
  have hXYv : Disjoint X Yv :=
    Set.disjoint_union_right.mpr
      ⟨hXY, Set.disjoint_singleton_right.mpr (fun hv => hvXY (Or.inl hv))⟩
  have hcomplYv : G.IsCompleteBetween X Yv := fun x hx z hz =>
    hz.elim (fun hzY => hcompl hx hzY) (fun hzv => (Set.mem_singleton_iff.mp hzv ▸ hvX x hx).symm)
  let B : List V := P.take (i + 1)
  have hBfrom : IsPathFrom G B p₁ (P[i]'hi) := by
    have hs := isPathFrom_slice hP (show 0 < i by omega) hi; rw [hp0] at hs; simpa [B] using hs
  have hBlen : pathLength B = i := by rw [pathLength.eq_1, List.length_take]; omega
  have hBX : ∀ x ∈ B, VertexComplete G x X ↔ x = p₁ := fun x hx => by
    obtain ⟨t, ht, hti, rfl⟩ := (mem_take_succ_iff hi x).mp hx
    refine ⟨fun htX => ?_, fun hp => (hXuniq _ (List.getElem_mem ht)).mpr (Or.inl hp)⟩
    rcases (hXuniq _ (List.getElem_mem ht)).mp htX with hp | hn
    · exact hp
    · rw [← hpn] at hn; have := hnd.getElem_inj_iff.mp hn; omega
  have hBYv : ∀ x ∈ B, VertexComplete G x Yv ↔ x = P[i]'hi := fun x hx => by
    obtain ⟨t, ht, hti, rfl⟩ := (mem_take_succ_iff hi x).mp hx
    constructor
    · intro htYv
      have hit := (hminmax t ht (by
        by_contra hc; have ht0 : t = 0 := by omega
        subst t; exact hv0 (hp0 ▸ (htYv v (Or.inr rfl)).symm)) (fun y hy => htYv y (Or.inl hy))).1
      exact getElem_eq_of_index_eq P (by omega) ht hi
    · intro heq
      have htiEq : t = i := hnd.getElem_inj_iff.mp heq; subst t
      exact fun z hz => hz.elim (fun hzY => hYi z hzY)
        (fun hzv => (Set.mem_singleton_iff.mp hzv ▸ hvi).symm)
  obtain ⟨hBtwo, c, hBshape, QX, RY, ⟨hQXanti, hQXint⟩, ⟨hRYanti, hRYint⟩, hxor⟩ :=
    length_two_and_antipaths_of_even_path G hF5 X Yv hXYv hXanti hYvanti hcomplYv B p₁ (P[i]'hi)
      hBfrom.1 (hBlen.symm ▸ hiEven) (by rw [hBlen]; omega) hBfrom.2.1 hBfrom.2.2 hBX hBYv
  have hi2 : i = 2 := by rw [hBlen] at hBtwo; omega
  have hc : c = P[1]'(by omega) := by
    have hB1 : B[1]? = some (P[1]'(by omega)) := by simp [B, hi2]
    have hshape1 := congrArg (fun l : List V => l[1]?) hBshape
    simpa [hB1] using hshape1.symm
  have hpₙX : VertexComplete G pₙ X := (hXuniq pₙ (List.mem_of_mem_getLast? hlast)).mpr (Or.inr rfl)
  have hjYv : VertexComplete G (P[j]'hj) Yv := fun z hz => hz.elim (fun hzY => hYj z hzY)
    (fun hzv => (Set.mem_singleton_iff.mp hzv ▸ hYadj j hj hYj (by omega) (by omega)).symm)
  obtain ⟨hbalPX, hbalYv⟩ := balanced_prefix_pairs_of_late_complete hBerge hP hlen7 hhead hlast
    houtU hvP hpₙX hj (by omega) hjYv
  rw [hc, getElem_eq_of_index_eq P hi2 hi (by omega)] at hQXanti
  rw [hc] at hRYanti
  rcases hxor with ⟨hQodd, -⟩ | ⟨hRodd, -⟩
  · exact hbalPX.2 _ _ QX (by simp) (by simp) (path_adj_succ hP (show 2 < P.length by omega))
      hQXanti hQXint hQodd
  · exact hbalYv.2 _ _ RY (by simp) (by simp)
      (by rw [← hp0]; exact path_adj_succ hP (show 1 < P.length by omega)) hRYanti hRYint hRodd

/-- In the `false_of_xComplete_adj_second` setting, applying `odd_completeEdges_or_short_antipath`
to `P[2..r] ++ [v]` forces `r = 3` and `P[3]` to be `Y`-complete. -/
private theorem third_vertex_yComplete_of_xComplete_adj_second [Finite V] {G : SimpleGraph V}
    (hG : InF7 G) {X Y : Set V} {P : List V} {p₁ pₙ v : V}
    (hXY : Disjoint X Y) (hXanti : AnticonnectedSet G X) (hYanti : AnticonnectedSet G Y)
    (hcompl : G.IsCompleteBetween X Y)
    (hP : IsPathList G P) (hlen7 : 7 ≤ P.length) (hhead : P.head? = some p₁)
    (hlast : P.getLast? = some pₙ) (houtU : ∀ w ∈ P, w ∉ X ∪ Y)
    (hXuniq : ∀ w ∈ P, VertexComplete G w X ↔ w = p₁ ∨ w = pₙ) (hp₁Y : VertexComplete G p₁ Y)
    (hvP : v ∉ P) (hvY : ¬ VertexComplete G v Y) (hvX : VertexComplete G v X)
    (hv0 : ¬ G.Adj v p₁) {r : ℕ} (hr : r < P.length) (hr3 : 3 ≤ r) (hrLast : r < P.length - 1)
    (hrOdd : Odd r) (hvr : G.Adj v (P[r]'hr))
    (hmid1r : ∀ (m : ℕ) (hm : m < P.length), 1 < m → m < r → ¬ G.Adj v (P[m]'hm))
    (hP2Y : VertexComplete G (P[2]'(by omega)) Y)
    (hYadj : ∀ (t : ℕ) (ht : t < P.length), VertexComplete G (P[t]'ht) Y →
      t ≠ 0 → t ≠ 2 → G.Adj v (P[t]'ht)) :
    r = 3 ∧ VertexComplete G (P[r]'hr) Y := by
  have ⟨⟨⟨⟨⟨hBerge, _⟩, _⟩, _⟩, _⟩, _⟩ := hG
  have hnd : P.Nodup := hP.nodup
  have h0lt : 0 < P.length := by omega
  have hnlt : P.length - 1 < P.length := by omega
  have hp0 : P[0]'h0lt = p₁ := getElem_zero_of_head? hhead h0lt
  have hpn : P[P.length - 1]'hnlt = pₙ := getElem_last_of_getLast? hlast h0lt
  let S : List V := (P.drop 2).take (r - 2 + 1)
  have hSfrom : IsPathFrom G S (P[2]'(by omega)) (P[r]'hr) := isPathFrom_slice hP (by omega) hr
  have hvS : v ∉ S := fun hmem => by
    obtain ⟨t, ht, -, -, heq⟩ := (mem_slice_iff P (show 2 ≤ r by omega) hr).mp hmem
    exact hvP (heq ▸ List.getElem_mem ht)
  have hSother : ∀ x ∈ S, x ≠ P[r]'hr → ¬ G.Adj v x := fun x hx hxne hadj => by
    obtain ⟨t, ht, h2t, htr, rfl⟩ := (mem_slice_iff P (show 2 ≤ r by omega) hr).mp hx
    have htr' : t < r := by
      by_contra hc; exact hxne (getElem_eq_of_index_eq P (by omega) ht hr)
    exact hmid1r t ht (by omega) htr' hadj
  set C : List V := S ++ [v] with hCdef
  have hCfrom : IsPathFrom G C (P[2]'(by omega)) v := isPathFrom_concat hSfrom hvr hvS hSother
  have hSlen : S.length = r - 1 := by rw [length_slice P (show 2 ≤ r by omega) hr]; omega
  have hClen : C.length = r := by
    rw [hCdef, List.length_append, List.length_singleton, hSlen]; omega
  have hCplen : pathLength C = r - 1 := by rw [pathLength.eq_1, hClen]
  have hCeven : Even (pathLength C) := by
    rw [hCplen, Nat.even_iff]; rw [Nat.odd_iff] at hrOdd; omega
  have hCmem : ∀ x : V, x ∈ C ↔
      (∃ (t : ℕ) (ht : t < P.length), 2 ≤ t ∧ t ≤ r ∧ P[t]'ht = x) ∨ x = v := fun x => by
    rw [hCdef, List.mem_append, List.mem_singleton, mem_slice_iff P (show 2 ≤ r by omega) hr]
  have hCXuniq : ∀ x ∈ C, VertexComplete G x X ↔ x = v := fun x hx => by
    refine ⟨fun hxX => ?_, fun hxv => hxv ▸ hvX⟩
    rcases (hCmem x).mp hx with ⟨t, ht, h2t, htr, rfl⟩ | hxv
    · rcases (hXuniq _ (List.getElem_mem ht)).mp hxX with hp | hn
      · rw [← hp0] at hp; have := hnd.getElem_inj_iff.mp hp; omega
      · rw [← hpn] at hn; have := hnd.getElem_inj_iff.mp hn; omega
    · exact hxv
  have hClast1 : C.dropLast.getLast? = some (P[r]'hr) := by
    simp only [C, List.dropLast_concat]; exact getLast?_slice P (show 2 ≤ r by omega) hr
  have hClast2 : C.dropLast.dropLast.getLast? = some (P[r - 1]'(by omega)) := by
    rw [dropLast_dropLast_getLast?_eq C (by rw [hClen]; omega)]
    have hidx : C[C.length - 3]'(by omega) = P[r - 1]'(by omega) := by
      simp only [C, hClen]
      rw [List.getElem_append_left (by rw [hSlen]; omega)]
      exact getElem_slice' P (by rw [hSlen]; omega) (by omega) (by omega)
    rw [hidx]
  have hp1X : VertexComplete G p₁ X := (hXuniq p₁ (List.mem_of_mem_head? hhead)).mpr (Or.inl rfl)
  have hp1r : ¬ G.Adj p₁ (P[r]'hr) := hp0 ▸ path_not_adj_of_gap hP h0lt hr (by omega) (by omega)
  have hp1rm1 : ¬ G.Adj p₁ (P[r - 1]'(by omega)) :=
    hp0 ▸ path_not_adj_of_gap hP h0lt (by omega) (by omega) (by omega)
  have hCYends : ∀ x ∈ C, VertexComplete G x Y → x = P[2]'(by omega) ∨ x = P[r]'hr := by
    intro x hx hxY
    rcases (hCmem x).mp hx with ⟨t, ht, h2t, htr, rfl⟩ | hxv
    · by_cases ht2 : t = 2
      · exact Or.inl (getElem_eq_of_index_eq P ht2 ht (by omega))
      · by_cases htrEq : t = r
        · exact Or.inr (getElem_eq_of_index_eq P htrEq ht hr)
        · exact absurd (hYadj t ht hxY (by omega) ht2) (hmid1r t ht (by omega) (by omega))
    · exact absurd (hxv ▸ hxY) hvY
  rcases odd_completeEdges_or_short_antipath G hG Y X hXY.symm hYanti hXanti
      (fun _ hy _ hx => (hcompl hx hy).symm) C (P[2]'(by omega)) (P[r - 1]'(by omega)) (P[r]'hr) v
      hCfrom.1 hCeven (by rw [hCplen]; omega) hCfrom.2.1 hCfrom.2.2 hClast1 hClast2 hP2Y hvY
      hCXuniq ⟨p₁, hp1X, hp1r, hp1rm1⟩ with hEodd | ⟨-, AQ, hAQ, hAQodd, hAQint⟩
  · obtain ⟨_, u, hu, w, hw, -, huw, huY, hwY⟩ := Set.nonempty_of_ncard_ne_zero
      (by obtain ⟨m, hm⟩ := hEodd; omega :
        {e : Sym2 V | ∃ u ∈ C, ∃ w ∈ C, e = s(u, w) ∧ EdgeComplete G Y u w}.ncard ≠ 0)
    have h2rY : G.Adj (P[2]'(by omega)) (P[r]'hr) ∧ VertexComplete G (P[r]'hr) Y := by
      rcases hCYends u hu huY with hu2 | hur <;> rcases hCYends w hw hwY with hw2 | hwr
      · exact (G.irrefl (hu2 ▸ hw2 ▸ huw)).elim
      · exact ⟨by simpa [hu2, hwr] using huw, by simpa [hwr] using hwY⟩
      · exact ⟨by simpa [hur, hw2] using huw.symm, by simpa [hur] using huY⟩
      · exact (G.irrefl (hur ▸ hwr ▸ huw)).elim
    have hidx := (hP.adj_iff (show 2 < P.length by omega) hr).mp h2rY.1
    exact ⟨by omega, h2rY.2⟩
  · exfalso
    have hp1neR : p₁ ≠ P[r]'hr := by rw [← hp0]; exact path_ne_of_ne_index hP h0lt hr (by omega)
    have hp1neV : p₁ ≠ v := fun he => hvP (he ▸ List.mem_of_mem_head? hhead)
    have hp1notY : p₁ ∉ Y := fun hy => houtU p₁ (List.mem_of_mem_head? hhead) (Or.inr hy)
    have hbalPair : Balanced G ({P[r]'hr, v} : Set V) Y :=
      balanced_of_complete_anticomplete_vertex G hBerge _ _ p₁
        (by simp [hp1neR, hp1neV, hp1notY]) hp₁Y
        (fun z hz => hz.elim (fun hzr => hzr ▸ hp1r) (fun hzv => fun hadj => hv0 (hzv ▸ hadj).symm))
    exact hbalPair.2 _ _ AQ (by simp) (by simp) hvr.symm hAQ hAQint hAQodd

/-- When `P[2]` and `P[3]` are `Y`-complete and `v` is adjacent to `P[1]` and `P[3]` (missing `p₁`
and `P[2]`), the five-vertex track `[p₁, P[1], P[2], P[3], v]` yields a contradiction. -/
private theorem five_track_absurd_of_third_complete [Finite V] {G : SimpleGraph V} (hG : InF7 G)
    {X Y : Set V} {P : List V} {p₁ pₙ v : V}
    (hXY : Disjoint X Y) (hYne : Y.Nonempty)
    (hXanti : AnticonnectedSet G X) (hYanti : AnticonnectedSet G Y)
    (hcompl : G.IsCompleteBetween X Y)
    (hP : IsPathList G P) (hlen7 : 7 ≤ P.length) (hhead : P.head? = some p₁)
    (hlast : P.getLast? = some pₙ) (houtU : ∀ w ∈ P, w ∉ X ∪ Y)
    (hXuniq : ∀ w ∈ P, VertexComplete G w X ↔ w = p₁ ∨ w = pₙ) (hp₁Y : VertexComplete G p₁ Y)
    (hP1Y : ∀ h1 : 1 < P.length, ¬ VertexComplete G (P[1]'h1) Y)
    (hvXY : v ∉ X ∪ Y) (hvP : v ∉ P) (hvY : ¬ VertexComplete G v Y) (hvX : VertexComplete G v X)
    (hv0 : ¬ G.Adj v p₁) (hv2 : ¬ G.Adj v (P[2]'(by omega)))
    (hP3vadj : G.Adj (P[3]'(by omega)) v)
    (hP2Y : VertexComplete G (P[2]'(by omega)) Y)
    (hP3Y : VertexComplete G (P[3]'(by omega)) Y) : False := by
  have h0lt : 0 < P.length := by omega
  have hnlt : P.length - 1 < P.length := by omega
  have hp0 : P[0]'h0lt = p₁ := getElem_zero_of_head? hhead h0lt
  have hpn : P[P.length - 1]'hnlt = pₙ := getElem_last_of_getLast? hlast h0lt
  have hnd : P.Nodup := hP.nodup
  have hPne : ∀ (a b : ℕ) (ha : a < P.length) (hb : b < P.length), a ≠ b → P[a]'ha ≠ P[b]'hb :=
    fun _ _ ha hb hab => path_ne_of_ne_index hP ha hb hab
  have hPv : ∀ (a : ℕ) (ha : a < P.length), P[a]'ha ≠ v := fun _ ha he =>
    hvP (he ▸ List.getElem_mem ha)
  have hTnd : [p₁, P[1]'(by omega), P[2]'(by omega), P[3]'(by omega), v].Nodup := by
    rw [← hp0]
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil,
      not_false_eq_true, and_true]
    exact ⟨⟨hPne 0 1 h0lt (by omega) (by omega), hPne 0 2 h0lt (by omega) (by omega),
        hPne 0 3 h0lt (by omega) (by omega), hPv 0 h0lt⟩,
      ⟨hPne 1 2 (by omega) (by omega) (by omega), hPne 1 3 (by omega) (by omega) (by omega),
        hPv 1 (by omega)⟩,
      ⟨hPne 2 3 (by omega) (by omega) (by omega), hPv 2 (by omega)⟩, hPv 3 (by omega)⟩
  have htrack : IsTrackList G [p₁, P[1]'(by omega), P[2]'(by omega), P[3]'(by omega), v] := by
    refine ⟨by simp, hTnd, fun t ht => ?_⟩
    have ht3 : t ≤ 3 := by
      have := Nat.lt_of_succ_lt_succ (by simpa [Nat.succ_eq_add_one] using ht); omega
    interval_cases t
    · simpa [← hp0] using path_adj_succ hP (show 1 < P.length by omega)
    · simpa using path_adj_succ hP (show 2 < P.length by omega)
    · simpa using path_adj_succ hP (show 3 < P.length by omega)
    · simpa using hP3vadj
  have hTout : ∀ w ∈ [p₁, P[1]'(by omega), P[2]'(by omega), P[3]'(by omega), v], w ∉ X ∪ Y := by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with hw | hw | hw | hw | hw
    · subst w; exact houtU p₁ (List.mem_of_mem_head? hhead)
    · subst w; exact houtU _ (List.getElem_mem (show 1 < P.length by omega))
    · subst w; exact houtU _ (List.getElem_mem (show 2 < P.length by omega))
    · subst w; exact houtU _ (List.getElem_mem (show 3 < P.length by omega))
    · subst w; exact hvXY
  have hPnotX : ∀ (a : ℕ) (ha : a < P.length), 0 < a → a < P.length - 1 →
      ¬ VertexComplete G (P[a]'ha) X := fun a ha ha0 han hX => by
    rcases (hXuniq _ (List.getElem_mem ha)).mp hX with hp | hn
    · rw [← hp0] at hp; have := hnd.getElem_inj_iff.mp hp; omega
    · rw [← hpn] at hn; have := hnd.getElem_inj_iff.mp hn; omega
  have hp1X : VertexComplete G p₁ X := (hXuniq p₁ (List.mem_of_mem_head? hhead)).mpr (Or.inl rfl)
  rcases vertexComplete_second_or_last_of_five_track G hG X Y hXY hYne hXanti hYanti hcompl
      p₁ (P[1]'(by omega)) (P[2]'(by omega)) (P[3]'(by omega)) v htrack hTout
      ⟨by rw [← hp0]; exact path_not_adj_of_gap hP h0lt (by omega) (by omega) (by omega),
        by rw [← hp0]; exact path_not_adj_of_gap hP h0lt (by omega) (by omega) (by omega),
        fun hadj => hv0 hadj.symm,
        path_not_adj_of_gap hP (by omega) (by omega) (by omega) (by omega),
        fun hadj => hv2 hadj.symm⟩
      ⟨hp1X, hvX⟩ ⟨hPnotX 1 (by omega) (by omega) (by omega),
        hPnotX 2 (by omega) (by omega) (by omega), hPnotX 3 (by omega) (by omega) (by omega)⟩
      hp₁Y hP2Y hP3Y with hP1Y' | hvY'
  · exact hP1Y (by omega) hP1Y'
  · exact hvY hvY'

/-- Let `G` be in `F₇`, and let `(X, Y, P)` be an optimal pseudowheel, where `P` runs from `p₁` to
`pₙ`. Let `v` be a vertex outside `X ∪ Y` and `P` that is not `Y`-complete. Suppose `v` is
`X`-complete and not adjacent to `p₁`, and adjacent to every `Y`-complete vertex of `P` except
possibly those at positions `0` and `2`. If `v` is adjacent to the second vertex of `P` and to a
vertex strictly inside the window, but not to the first `Y`-complete vertex after `p₁`, then we get
a contradiction. -/
theorem false_of_xComplete_adj_second [Finite V] (G : SimpleGraph V) (hG : InF7 G)
    (X Y : Set V)
    (P : List V) (p₁ pₙ v : V) (hopt : OptimalPseudowheel G X Y P)
    (hhead : P.head? = some p₁) (hlast : P.getLast? = some pₙ)
    (hvXY : v ∉ X ∪ Y) (hvP : v ∉ P) (hvY : ¬ VertexComplete G v Y)
    (hvX : VertexComplete G v X) (hv0 : ¬ G.Adj v p₁)
    (i j : ℕ) (hi : i < P.length) (hj : j < P.length) (h1i : 1 ≤ i)
    (hYi : VertexComplete G (P[i]'hi) Y)
    (tQ : ℕ) (htQ : tQ < P.length) (hitQ : i < tQ) (htQj : tQ < j)
    (hvtQ : G.Adj v (P[tQ]'htQ))
    (h1lt : 1 < P.length) (hv1 : G.Adj v (P[1]'h1lt))
    (hvi : ¬ G.Adj v (P[i]'hi))
    (hYadj : ∀ (t : ℕ) (ht : t < P.length), VertexComplete G (P[t]'ht) Y →
      t ≠ 0 → t ≠ 2 → G.Adj v (P[t]'ht)) : False := by
  classical
  obtain ⟨hP, hlen7, _, houtU, hXuniq, hp₁Y, _, hP1Y, _⟩ :=
    pseudowheel_basic_facts G hG X Y P p₁ pₙ hopt.1 hhead hlast
  obtain ⟨hXY, hXne, hYne, hXanti, hYanti, hcompl⟩ := hopt.1.1
  have ⟨⟨⟨⟨⟨hBerge, _⟩, _⟩, _⟩, _⟩, _⟩ := hG
  have hi2 : i = 2 := by by_contra hne; exact hvi (hYadj i hi hYi (by omega) hne)
  obtain ⟨r, _, hr, -, hir, -, hvrEx, -, hrext⟩ := exists_minmax_index P.length (i + 1)
    (fun t => ∃ ht : t < P.length, G.Adj v (P[t]'ht)) ⟨tQ, htQ, by omega, htQ, hvtQ⟩
  have hvr : G.Adj v (P[r]'hr) := by simpa only using hvrEx.choose_spec
  have hrleQ : r ≤ tQ := (hrext tQ htQ (by omega) ⟨htQ, hvtQ⟩).1
  have hmid1r : ∀ (m : ℕ) (hm : m < P.length), 1 < m → m < r → ¬ G.Adj v (P[m]'hm) := by
    intro m hm hm1 hmr hadj
    by_cases hmi : m = i
    · subst m; exact hvi hadj
    · have := (hrext m hm (by omega) ⟨hm, hadj⟩).1; omega
  have hH : IsHoleList G (v :: (P.drop 1).take (r - 1 + 1)) :=
    hole_from_two_neighbours G P hP v hvP 1 r (by omega) hr hv1 hvr hmid1r
  have hrOdd : Odd r := by
    have hHeven := hBerge.even_of_isHoleList hH
    have hslen : ((P.drop 1).take (r - 1 + 1)).length = r := by
      rw [length_slice P (show 1 ≤ r by omega) hr]; omega
    simp only [List.length_cons, hslen] at hHeven
    rw [Nat.even_iff] at hHeven; exact Nat.odd_iff.mpr (by omega)
  have hP2Y : VertexComplete G (P[2]'(by omega)) Y := by simpa [hi2] using hYi
  obtain ⟨hr3, hPrY⟩ := third_vertex_yComplete_of_xComplete_adj_second hG hXY hXanti hYanti hcompl
    hP hlen7 hhead hlast houtU hXuniq hp₁Y hvP hvY hvX hv0 hr (by omega) (by omega) hrOdd hvr
    hmid1r hP2Y hYadj
  exact five_track_absurd_of_third_complete hG hXY hYne hXanti hYanti hcompl hP hlen7 hhead
    hlast houtU hXuniq hp₁Y hP1Y hvXY hvP hvY hvX hv0 (by simpa [hi2] using hvi)
    (by simpa [hr3] using hvr.symm) hP2Y (by simpa [hr3] using hPrY)

end PaperLib.PerfectGraph
end

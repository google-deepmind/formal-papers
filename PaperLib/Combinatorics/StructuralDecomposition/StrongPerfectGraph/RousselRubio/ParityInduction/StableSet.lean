/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathCompleteEdges
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.ParityInduction.CompleteEnds
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.ClosePath
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.ExtremalChoice
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Lists
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathEndExtension
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathInterior
import Mathlib.Tactic.TypeStar

/-!
# The parity count for a stable set

Let `G` be Berge, let `T` be a finite nonempty stable set, and let `P` be an odd path whose two ends
are `T`-complete. If `T` contains no leap for `P`, then an odd number of edges of `P` are
`T`-complete.

The proof first counts the edges of `P` whose two ends have a common neighbour in `T`. Mark the
vertices of `P` that have a neighbour in `T`. If two marked vertices are at odd distance along `P`
and no vertex between them is marked, then they are consecutive and have a common neighbour in `T`.
So the marked vertices cut `P` into pieces of even length and single edges of the counted kind, and
the count has the parity of the length of `P`. This holds for every nonempty subset of `T` as well.
A count over the subsets of `T` then gives the parity of the number of edges of `P` whose two ends
are both adjacent to all of `T`.

## Main results

* `ncard_edgeCompleteIndices_mod_two_of_stable`: the count for a stable set

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
* F. Roussel, P. Rubio, *About skew partitions in minimal imperfect graphs*, J. Combin. Theory Ser.
  B 83 (2001) 171–190, doi:10.1006/jctb.2001.2044
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

/-! ### From meeting the subsets to containing the set -/

/-- Let `N i` be sets, only finitely many of them nonempty, and let `T` be finite and nonempty.
Suppose that for every nonempty `S ⊆ T`, the number of `i` such that `N i` meets `S` has the parity
of `p`. Then the number of `i` such that `N i` contains `T` has the parity of `p`. -/
private theorem ncard_subset_mod_two {α : Type*} {N : ℕ → Set α} {T : Set α} {p : ℕ}
    (hN : {i | (N i).Nonempty}.Finite) (hT : T.Finite) (hne : T.Nonempty)
    (h : ∀ S ⊆ T, S.Nonempty → {i | ∃ t ∈ S, t ∈ N i}.ncard % 2 = p % 2) :
    {i | T ⊆ N i}.ncard % 2 = p % 2 := by
  -- the same count, restricted to the `i` such that `N i` contains `R`
  have key : ∀ R : Set α, R.Finite → R ⊆ T → ∀ S ⊆ T, S.Nonempty →
      {i | (∃ t ∈ S, t ∈ N i) ∧ R ⊆ N i}.ncard % 2 = p % 2 := by
    intro R hR
    induction R, hR using Set.Finite.induction_on with
    | empty =>
      intro _ S hS hSne
      simpa only [Set.empty_subset, and_true] using h S hS hSne
    | @insert u R _ _ ih =>
      intro hRT S hS hSne
      obtain ⟨huT, hRT⟩ := Set.insert_subset_iff.mp hRT
      have hfin : ∀ S' : Set α, {i | (∃ t ∈ S', t ∈ N i) ∧ R ⊆ N i}.Finite := fun S' =>
        hN.subset fun i hi => let ⟨⟨t, _, ht⟩, _⟩ := hi; ⟨t, ht⟩
      have hcard := Set.ncard_union_add_ncard_inter _ _ (hfin S) (hfin {u})
      have hunion : {i | (∃ t ∈ S, t ∈ N i) ∧ R ⊆ N i} ∪ {i | (∃ t ∈ ({u} : Set α), t ∈ N i) ∧
          R ⊆ N i} = {i | (∃ t ∈ insert u S, t ∈ N i) ∧ R ⊆ N i} := by
        ext i
        simp only [Set.mem_union, Set.mem_ofPred_eq, Set.exists_mem_insert, Set.mem_singleton_iff,
          exists_eq_left]
        rw [← or_and_right, or_comm]
      have hinter : {i | (∃ t ∈ S, t ∈ N i) ∧ R ⊆ N i} ∩ {i | (∃ t ∈ ({u} : Set α), t ∈ N i) ∧
          R ⊆ N i} = {i | (∃ t ∈ S, t ∈ N i) ∧ insert u R ⊆ N i} := by
        ext i
        simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.insert_subset_iff,
          Set.mem_singleton_iff, exists_eq_left]
        tauto
      rw [hunion, hinter] at hcard
      have h1 := ih hRT S hS hSne
      have h2 := ih hRT {u} (Set.singleton_subset_iff.mpr huT) (Set.singleton_nonempty u)
      have h3 := ih hRT (insert u S) (Set.insert_subset huT hS) (Set.insert_nonempty u S)
      omega
  obtain ⟨t, ht⟩ := hne
  have heq : {i | T ⊆ N i} = {i | (∃ x ∈ ({t} : Set α), x ∈ N i) ∧ T ⊆ N i} := by
    ext i
    exact ⟨fun hi => ⟨⟨t, rfl, hi ht⟩, hi⟩, fun hi => hi.2⟩
  rw [heq]
  exact key T hT subset_rfl {t} (Set.singleton_subset_iff.mpr ht) (Set.singleton_nonempty t)

/-! ### Edges whose ends have a common neighbour in `T` -/

variable {V : Type*} {G : SimpleGraph V} {T : Set V} {P : List V} {r s : V}

/-- The common neighbours of the ends of the edge at position `i` of `P`. -/
private def edgeCommonNeighbors (G : SimpleGraph V) (P : List V) (i : ℕ) : Set V :=
  {t | ∃ _ : i + 1 < P.length, G.Adj P[i] t ∧ G.Adj P[i + 1] t}

/-- Let `T` be stable, let `P` be a path with `T`-complete ends, and suppose that `T` contains no
leap for `P`. Let `P[a]` and `P[c]` have neighbours in `T`, where `a < c` and no vertex
between them has one. If `c - a` is odd, then `c = a + 1`, and `P[a]` and `P[c]` have a common
neighbour in `T`. -/
private theorem exists_common_neighbour_of_odd_gap (hG : IsBerge G)
    (hstable : T.Pairwise fun x y => ¬ G.Adj x y) (hP : IsPathWithCompleteEnds G T P r s)
    (hno : ∀ u ∈ T, ∀ v ∈ T, ¬ IsLeapForPath G P u v) {a c : ℕ} (hac : a < c) (hc : c < P.length)
    (ha : ∃ t ∈ T, G.Adj P[a] t) (hct : ∃ t ∈ T, G.Adj P[c] t)
    (hbet : ∀ (k : ℕ) (hk : k < P.length), a < k → k < c → ∀ t ∈ T, ¬ G.Adj P[k] t)
    (hodd : Odd (c - a)) :
    c = a + 1 ∧ ∃ t ∈ T, G.Adj P[a] t ∧ G.Adj P[c] t := by
  have hsl := hP.isPathList.isPathFrom_slice hac.le hc
  have hlen : pathLength ((P.drop a).take (c - a + 1)) = c - a := by
    rw [pathLength, length_slice P hac.le hc]
    omega
  have hcom : ∃ t ∈ T, G.Adj P[a] t ∧ G.Adj P[c] t := by
    by_contra hcom
    obtain ⟨u, hu, hau⟩ := ha
    obtain ⟨v, hv, hcv⟩ := hct
    have hcu : ¬ G.Adj P[c] u := fun h => hcom ⟨u, hu, hau, h⟩
    have hav : ¬ G.Adj P[a] v := fun h => hcom ⟨v, hv, h, hcv⟩
    have huv : u ≠ v := fun h => hcu (h ▸ hcv)
    have hnadj : ¬ G.Adj u v := hstable hu hv huv
    have hu' : ∀ (k : ℕ) (hk : k < P.length), a < k → k ≤ c → ¬ G.Adj u P[k] :=
      fun k hk h1 h2 h => by
        rcases h2.eq_or_lt with rfl | h2
        exacts [hcu h.symm, hbet k hk h1 h2 u hu h.symm]
    have hv' : ∀ (k : ℕ) (hk : k < P.length), a ≤ k → k < c → ¬ G.Adj v P[k] :=
      fun k hk h1 h2 h => by
        rcases h1.eq_or_lt with rfl | h1
        exacts [hav h.symm, hbet k hk h1 h2 v hv h.symm]
    -- `u-P[a]-⋯-P[c]-v` is an odd path
    have hQ := hsl.cons_concat hau.symm hcv.symm hnadj huv
      (fun x hx hxa => by
        obtain ⟨k, hk, h1, h2, rfl⟩ := (mem_slice_iff P hac.le hc).mp hx
        exact hu' k hk (h1.lt_of_ne fun h => hxa (getElem_congr_idx (c := P) h).symm) h2)
      (fun x hx hxc => by
        obtain ⟨k, hk, h1, h2, rfl⟩ := (mem_slice_iff P hac.le hc).mp hx
        exact hv' k hk h1 (h2.lt_of_ne fun h => hxc (getElem_congr_idx (c := P) h)))
    -- so a `T`-complete vertex of `P` has a neighbour among `P[a], …, P[c]`
    have hnext : ∀ (i : ℕ) (hi : i < P.length), VertexComplete G P[i] T →
        ∃ k, a ≤ k ∧ k ≤ c ∧ (i + 1 = k ∨ k + 1 = i) := by
      intro i hi hiT
      obtain ⟨x, hx, hix⟩ := exists_adj_interior_of_odd_pathLength hG hQ hnadj (hiT u hu)
        (hiT v hv) (odd_pathLength_cons_append_singleton u v (hlen.symm ▸ hodd))
      rw [interior_cons_append_singleton] at hx
      obtain ⟨k, hk, h1, h2, rfl⟩ := (mem_slice_iff P hac.le hc).mp hx
      exact ⟨k, h1, h2, (hP.adj_iff hi hk).mp hix⟩
    have hr := hP.complete_getElem_zero
    have hs := hP.complete_getElem_last
    obtain ⟨k, hak, hkc, hk⟩ := hnext 0 (by omega) hr
    obtain ⟨l, hal, hlc, hl⟩ := hnext (P.length - 1) (by omega) hs
    have ha0 : a ≠ 0 := by rintro rfl; exact hav (hr v hv)
    have hcn : c ≠ P.length - 1 := by rintro rfl; exact hcu (hs u hu)
    -- the first and the last vertex of `P` are such vertices, so `u, v` is a leap
    obtain rfl : a = 1 := by omega
    obtain rfl : c = P.length - 2 := by omega
    refine hno u hu v hv ⟨hP.isPathList, by rw [pathLength]; omega, huv, hnadj,
      fun i hi => ⟨fun h => ?_, ?_⟩, fun i hi => ⟨fun h => ?_, ?_⟩⟩
    · by_contra hi'
      exact hu' i hi (by omega) (by omega) h
    · rintro (rfl | rfl | rfl)
      exacts [(hr u hu).symm, hau.symm, (hs u hu).symm]
    · by_contra hi'
      exact hv' i hi (by omega) (by omega) h
    · rintro (rfl | rfl | rfl)
      exacts [(hr v hv).symm, hcv.symm, (hs v hv).symm]
  obtain ⟨t, ht, hat, hct'⟩ := hcom
  refine ⟨by_contra fun hne => Nat.not_even_iff_odd.mpr hodd ?_, t, ht, hat, hct'⟩
  rw [← hlen]
  refine even_pathLength_of_common_neighbour hG hsl
    (hP.isPathList.not_adj_of_gap _ hc (by omega) (by omega)) hat.symm hct'.symm
    fun x hx h => ?_
  obtain ⟨k, hk, h1, h2, rfl⟩ := (mem_interior_slice_iff P hac.le hc).mp hx
  exact hbet k hk h1 h2 t ht h.symm

/-- Let `T` be nonempty and stable, let `P` be a path with `T`-complete ends, and suppose that
`T` contains no leap for `P`. Then the number of edges of `P` whose ends have a common neighbour in
`T` has the same parity as the length of `P`. -/
private theorem ncard_edgeCommonNeighbors_mod_two (hG : IsBerge G) (hT : T.Nonempty)
    (hstable : T.Pairwise fun x y => ¬ G.Adj x y) (hP : IsPathWithCompleteEnds G T P r s)
    (hno : ∀ u ∈ T, ∀ v ∈ T, ¬ IsLeapForPath G P u v) :
    {i | ∃ t ∈ T, t ∈ edgeCommonNeighbors G P i}.ncard % 2 = pathLength P % 2 := by
  obtain ⟨t₀, ht₀⟩ := hT
  have hpos := hP.isPathList.length_pos
  -- the same count up to a vertex `P[c]` that has a neighbour in `T`
  have key : ∀ (c : ℕ) (hc : c < P.length), (∃ t ∈ T, G.Adj P[c] t) →
      {i | i < c ∧ ∃ t ∈ T, t ∈ edgeCommonNeighbors G P i}.ncard % 2 = c % 2 := by
    intro c
    induction c using Nat.strong_induction_on with
    | _ c ih =>
      intro hc hct
      rcases Nat.eq_zero_or_pos c with rfl | hc0
      · simp
      -- `P[a]` is the last such vertex before `P[c]`
      obtain ⟨a, ⟨hac, ha⟩, hmax⟩ := exists_max_nat
        (fun a => ∃ h : a < c, ∃ t ∈ T, G.Adj (P[a]'(h.trans hc)) t) id c (fun a h => h.1.le)
        ⟨0, hc0, t₀, ht₀, hP.complete_getElem_zero t₀ ht₀⟩
      have hbet : ∀ (k : ℕ) (hk : k < P.length), a < k → k < c → ∀ t ∈ T, ¬ G.Adj P[k] t :=
        fun k hk h1 h2 t ht h => Nat.not_lt.mpr (hmax k ⟨h2, t, ht, h⟩) h1
      have hrec := ih a hac (hac.trans hc) ha
      by_cases hodd : Odd (c - a)
      · -- if the gap is odd, then the two vertices are consecutive and have a common neighbour, so
        -- the count grows by one
        obtain ⟨rfl, t, ht, hat, hct'⟩ :=
          exists_common_neighbour_of_odd_gap hG hstable hP hno hac hc ha hct hbet hodd
        have heq : {i | i < a + 1 ∧ ∃ t ∈ T, t ∈ edgeCommonNeighbors G P i} =
            insert a {i | i < a ∧ ∃ t ∈ T, t ∈ edgeCommonNeighbors G P i} := by
          ext i
          refine ⟨fun ⟨hi, hit⟩ => ?_, ?_⟩
          · rcases (Nat.lt_succ_iff.mp hi).eq_or_lt with h | h
            exacts [Or.inl h, Or.inr ⟨h, hit⟩]
          · rintro (rfl | ⟨hi, hit⟩)
            exacts [⟨Nat.lt_succ_self _, t, ht, hc, hat, hct'⟩, ⟨Nat.lt_succ_of_lt hi, hit⟩]
        have hnot : a ∉ {i | i < a ∧ ∃ t ∈ T, t ∈ edgeCommonNeighbors G P i} := fun h =>
          lt_irrefl a h.1
        have hfin : {i | i < a ∧ ∃ t ∈ T, t ∈ edgeCommonNeighbors G P i}.Finite :=
          (Set.finite_lt_nat a).subset fun i hi => hi.1
        rw [heq, Set.ncard_insert_of_notMem hnot hfin]
        omega
      · -- if the gap is even, then there is no such edge between the two vertices, so the count
        -- stays the same
        have hne : c ≠ a + 1 := by
          rintro rfl
          exact hodd ⟨0, by omega⟩
        have heq : {i | i < c ∧ ∃ t ∈ T, t ∈ edgeCommonNeighbors G P i} =
            {i | i < a ∧ ∃ t ∈ T, t ∈ edgeCommonNeighbors G P i} := by
          ext i
          refine ⟨fun ⟨hi, hit⟩ => ⟨by_contra fun hia => ?_, hit⟩,
            fun ⟨hi, hit⟩ => ⟨hi.trans hac, hit⟩⟩
          obtain ⟨t, ht, hi1, h1, h2⟩ := hit
          have hia' : i = a := by_contra fun h => hbet i (by omega) (by omega) hi t ht h1
          exact hbet (i + 1) hi1 (by omega) (by omega) t ht h2
        rw [Nat.not_odd_iff_even] at hodd
        obtain ⟨m, hm⟩ := hodd
        rw [heq]
        omega
  have heq : {i | ∃ t ∈ T, t ∈ edgeCommonNeighbors G P i} =
      {i | i < P.length - 1 ∧ ∃ t ∈ T, t ∈ edgeCommonNeighbors G P i} := by
    ext i
    refine ⟨fun hit => ⟨?_, hit⟩, fun hi => hi.2⟩
    obtain ⟨t, -, hi, -⟩ := hit
    omega
  rw [heq]
  exact key (P.length - 1) (by omega) ⟨t₀, ht₀, hP.complete_getElem_last t₀ ht₀⟩

/-- Let `G` be Berge, let `T` be finite, nonempty and stable, and let `P` be an odd path with
`T`-complete ends. If `T` contains no leap for `P`, then the number of `T`-complete edges of `P` has
the same parity as the length of `P`. -/
theorem ncard_edgeCompleteIndices_mod_two_of_stable (hG : IsBerge G) (hfin : T.Finite)
    (hT : T.Nonempty) (hstable : T.Pairwise fun x y => ¬ G.Adj x y)
    (hP : IsPathWithCompleteEnds G T P r s)
    (hno : ∀ u ∈ T, ∀ v ∈ T, ¬ IsLeapForPath G P u v) :
    (edgeCompleteIndices G T P).ncard % 2 = pathLength P % 2 := by
  have heq : edgeCompleteIndices G T P = {i | T ⊆ edgeCommonNeighbors G P i} := by
    ext i
    refine ⟨fun ⟨hi, _, h1, h2⟩ t ht => ⟨hi, h1 t ht, h2 t ht⟩, fun h => ?_⟩
    obtain ⟨t₀, ht₀⟩ := hT
    obtain ⟨hi, -⟩ := h ht₀
    refine (hP.isPathList.mem_edgeCompleteIndices_iff hi).mpr ⟨fun t ht => ?_, fun t ht => ?_⟩
    · obtain ⟨_, h1, _⟩ := h ht
      exact h1
    · obtain ⟨_, _, h2⟩ := h ht
      exact h2
  rw [heq]
  refine ncard_subset_mod_two ((Set.finite_lt_nat P.length).subset ?_) hfin hT fun S hS hSne =>
    ncard_edgeCommonNeighbors_mod_two hG hSne (hstable.mono hS) (hP.mono hS)
      fun u hu v hv => hno u (hS hu) v (hS hv)
  rintro i ⟨t, hi, -⟩
  exact Nat.lt_of_succ_lt hi

end PaperLib.PerfectGraph

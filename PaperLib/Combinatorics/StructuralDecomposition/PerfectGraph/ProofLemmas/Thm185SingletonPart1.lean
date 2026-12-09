/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.Thm181Local
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.Thm185Claim6Bridge
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.Thm185Helpers
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.Thm185TripleRRReduction
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.Thm186Setup
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.Thm183EdgeCount
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.Thm183LineOddCase
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.HoleYEdgeParity
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.AntiholeCompletion
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.PathGlue
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.PathAttach
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.SubpathIsSlice
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.PseudowheelBuilder
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Statements.S13.Thm_13_6
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Statements.S13.Thm_13_7
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Statements.S02.Thm_2_2
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Statements.S02.Thm_2_6
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Statements.S02.Thm_2_9
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Statements.S18.Thm_18_4
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Statements.S18.Thm_18_2

@[expose] public section


namespace PaperLib.PerfectGraph.Thm185Singleton

open PaperLib.PerfectGraph.Types.Core PaperLib.PerfectGraph.Types.Core.SPGT
open PaperLib.PerfectGraph.Types.Pseudowheels PaperLib.PerfectGraph.Types.Pseudowheels.SPGT
open PaperLib.PerfectGraph.Types.Classes PaperLib.PerfectGraph.Types.Classes.SPGT
open PaperLib.PerfectGraph.ProofLemmas

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The conclusion of 18.5 for a vertex `v`: there is a subpath `q` of `P` containing all
neighbours of `v` in `P`, with no `Y`-complete vertex in its interior, and such that if `v` is
`X`-complete then either `q` has vertex set `{p₁}` or `pₙ ∈ q`. -/
abbrev VertexGood (G : SimpleGraph V) (X Y : Set V) (P : List V)
    (p₁ pₙ v : V) : Prop :=
  ∃ q : List V, IsPathList G q ∧ q <:+: P ∧
    (∀ w ∈ P, G.Adj v w → w ∈ q) ∧
    (∀ w ∈ SPGT.interior q, ¬ VertexComplete G w Y) ∧
    (VertexComplete G v X → ({w : V | w ∈ q} = {p₁} ∨ pₙ ∈ q))

omit [Fintype V] [DecidableEq V] in
theorem depIndex (q : List V) {a b : ℕ} (hab : a = b)
    (ha : a < q.length) (hb : b < q.length) : q[a]'ha = q[b]'hb := by
  subst b
  rfl

omit [Fintype V] [DecidableEq V] in
theorem pathLength_one_of_ends_adj {G : SimpleGraph V} {p : List V} {a b : V}
    (hp : IsPathFrom G p a b) (hadj : G.Adj a b) : pathLength p = 1 := by
  have hpos : 0 < p.length := PathBasics.path_length_pos hp.1
  have h0 : p[0]'hpos = a := PathBasics.getElem_zero_of_head? hp.2.1 hpos
  have hl : p[p.length - 1]'(by omega) = b :=
    PathBasics.getElem_last_of_getLast? hp.2.2 hpos
  have hkey := (PathBasics.path_adj_iff hp.1 hpos (show p.length - 1 < p.length by omega)).mp
    (by rw [h0, hl]; exact hadj)
  rw [PathBasics.pathLength_eq]
  omega

omit [Fintype V] [DecidableEq V] in
theorem eq_pair_of_pathLength_one {G : SimpleGraph V} {p : List V} {a b : V}
    (hp : IsPathFrom G p a b) (hlen : pathLength p = 1) : p = [a,b] := by
  have hlen2 : p.length = 2 := by rw [PathBasics.pathLength_eq] at hlen; omega
  obtain ⟨x, y, hxy⟩ := PathGlue.length_eq_two hlen2
  rw [hxy] at hp ⊢
  have hx : x = a := Option.some_injective _ hp.2.1
  have hy : y = b := by simpa using Option.some_injective _ hp.2.2
  rw [hx, hy]

omit [Fintype V] [DecidableEq V] in
theorem pathFrom_ends_not_adj {G : SimpleGraph V} {p : List V} {a b : V}
    (hp : IsPathFrom G p a b) (hlen : 2 ≤ pathLength p) : ¬ G.Adj a b := by
  have hpos : 0 < p.length := PathBasics.path_length_pos hp.1
  have h0 : p[0]'hpos = a := PathBasics.getElem_zero_of_head? hp.2.1 hpos
  have hl : p[p.length - 1]'(by omega) = b :=
    PathBasics.getElem_last_of_getLast? hp.2.2 hpos
  rw [← h0, ← hl]
  apply PathBasics.path_ends_not_adj hp.1
  rw [PathBasics.pathLength_eq] at hlen
  omega

omit [Fintype V] [DecidableEq V] in
theorem isPathFrom_slice_le {G : SimpleGraph V} {p : List V}
    (h : IsPathList G p) {i j : ℕ} (hij : i ≤ j) (hj : j < p.length) :
    IsPathFrom G ((p.drop i).take (j - i + 1)) (p[i]'(by omega)) (p[j]'hj) := by
  refine ⟨?_, PathBasics.head?_slice p hij hj, PathBasics.getLast?_slice p hij hj⟩
  rcases eq_or_lt_of_le hij with he | hlt
  · have hlen : ((p.drop i).take (j - i + 1)).length = 1 := by
      rw [PathBasics.length_slice p hij hj]
      omega
    obtain ⟨x, hx⟩ := List.length_eq_one_iff.mp hlen
    rw [hx]
    exact PathBasics.isPathList_singleton G x
  · exact PathBasics.isPathList_slice h hlt hj

omit [DecidableEq V] [Fintype V] in
theorem y_window_size [Finite V] (G : SimpleGraph V) (hG : InF7 G) (X Y : Set V)
    (P : List V) (p₁ pₙ : V) (hopt : OptimalPseudowheel G X Y P)
    (hhead : P.head? = some p₁) (hlast : P.getLast? = some pₙ)
    (i j : ℕ) (_hi : i < P.length) (_hj : j < P.length) (_h1i : 1 ≤ i)
    (hminmax : ∀ (t : ℕ) (ht : t < P.length), 1 ≤ t →
      VertexComplete G (P[t]'ht) Y → i ≤ t ∧ t ≤ j) :
    3 ≤ j - i := by
  classical
  have := Fintype.ofFinite V
  obtain ⟨hP, hlen7, heven, houtU, hXuniq, hp₁Y, hpₙY, hP1Y, hYex⟩ :=
    Thm185Helpers.setup G hG X Y P p₁ pₙ hopt.1 hhead hlast
  have h184 := _root_.PaperLib.PerfectGraph.Statements.S18.SPGT.thm_18_4 G hG X Y P hopt.1
  have hcard : 3 ≤ (Thm183EdgeCount.YEdgeIdx G Y P).ncard := by
    rw [← Thm183EdgeCount.yEdges_ncard_eq_index_ncard hP]
    exact h184.1.2
  have hsub : Thm183EdgeCount.YEdgeIdx G Y P ⊆ Set.Ico i j := by
    intro k hk
    obtain ⟨hk1, hkY, hk1Y⟩ := hk
    have hkpos : 1 ≤ k := by
      by_contra h
      have hk0 : k = 0 := by omega
      subst k
      exact hP1Y hk1 hk1Y
    have hki := hminmax k (by omega) hkpos hkY
    have hki1 := hminmax (k + 1) hk1 (by omega) hk1Y
    exact ⟨hki.1, by omega⟩
  have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
  simpa using (le_trans hcard hle)

omit [DecidableEq V] [Fintype V] in
private theorem exists_y_internal [Finite V] (G : SimpleGraph V) (hG : InF7 G) (X Y : Set V)
    (P : List V) (p₁ pₙ : V) (hopt : OptimalPseudowheel G X Y P)
    (hhead : P.head? = some p₁) (hlast : P.getLast? = some pₙ)
    (i j : ℕ) (_hi : i < P.length) (_hj : j < P.length) (_h1i : 1 ≤ i)
    (hminmax : ∀ (t : ℕ) (ht : t < P.length), 1 ≤ t →
      VertexComplete G (P[t]'ht) Y → i ≤ t ∧ t ≤ j) :
    ∃ (s : ℕ) (hs : s < P.length), i < s ∧ s < j ∧ VertexComplete G (P[s]'hs) Y := by
  classical
  have := Fintype.ofFinite V
  obtain ⟨hP, hlen7, heven, houtU, hXuniq, hp₁Y, hpₙY, hP1Y, hYex⟩ :=
    Thm185Helpers.setup G hG X Y P p₁ pₙ hopt.1 hhead hlast
  have h184 := _root_.PaperLib.PerfectGraph.Statements.S18.SPGT.thm_18_4 G hG X Y P hopt.1
  have hcard : 3 ≤ (Thm183EdgeCount.YEdgeIdx G Y P).ncard := by
    rw [← Thm183EdgeCount.yEdges_ncard_eq_index_ncard hP]
    exact h184.1.2
  by_contra hno
  push Not at hno
  have hsub : Thm183EdgeCount.YEdgeIdx G Y P ⊆ ({j - 1} : Set ℕ) := by
    intro k hk
    obtain ⟨hk1, hkY, hk1Y⟩ := hk
    have hkpos : 1 ≤ k := by
      by_contra h
      have hk0 : k = 0 := by omega
      subst k
      exact hP1Y hk1 hk1Y
    have hki := hminmax k (by omega) hkpos hkY
    have hki1 := hminmax (k + 1) hk1 (by omega) hk1Y
    have hnot : ¬ (k + 1 < j) := by
      intro hlt
      exact hno (k + 1) hk1 (by omega) hlt hk1Y
    have : k = j - 1 := by omega
    simp [this]
  have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
  simp at hle
  omega

omit [DecidableEq V] [Fintype V] in
theorem first_y_even [Finite V] (G : SimpleGraph V) (hG : InF7 G) (X Y : Set V)
    (P : List V) (p₁ pₙ : V) (hopt : OptimalPseudowheel G X Y P)
    (hhead : P.head? = some p₁) (hlast : P.getLast? = some pₙ)
    (i : ℕ) (hi : i < P.length) (h1i : 1 ≤ i)
    (hYi : VertexComplete G (P[i]'hi) Y)
    (hmin : ∀ (t : ℕ) (ht : t < P.length), 1 ≤ t →
      VertexComplete G (P[t]'ht) Y → i ≤ t) : Even i := by
  classical
  have := Fintype.ofFinite V
  obtain ⟨hP, hlen7, heven, houtU, hXuniq, hp₁Y, hpₙY, hP1Y, hYex⟩ :=
    Thm185Helpers.setup G hG X Y P p₁ pₙ hopt.1 hhead hlast
  obtain ⟨hXY, hXne, hYne, hXanti, hYanti, hcompl⟩ := hopt.1.1
  have h0lt : 0 < P.length := by omega
  have hp0 : P[0]'h0lt = p₁ := PathBasics.getElem_zero_of_head? hhead h0lt
  have hi2 : 2 ≤ i := by
    by_contra h
    have hi1 : i = 1 := by omega
    subst i
    exact hP1Y hi hYi
  let q : List V := (P.drop 0).take (i - 0 + 1)
  have hqfrom0 : IsPathFrom G q (P[0]'h0lt) (P[i]'hi) := by
    exact PathBasics.isPathFrom_slice hP (by omega) hi
  have hqfrom : IsPathFrom G q p₁ (P[i]'hi) := by
    rw [← hp0]
    exact hqfrom0
  have hqinf : q <:+: P := Thm185Helpers.slice_infix P 0 (i - 0 + 1)
  have hqint : ∀ w ∈ SPGT.interior q, ¬ VertexComplete G w Y := by
    intro w hw hwY
    obtain ⟨t, ht, ht0, hti, rfl⟩ :=
      (PathBasics.mem_interior_slice_iff hP (show 0 < i by omega) hi).mp hw
    exact (not_lt_of_ge (hmin t ht (by omega) hwY)) hti
  have hqLen : q.length = i + 1 := by
    simp [q]
    omega
  have hmax : ∀ (r : List V), r <:+: P →
      (∀ w ∈ SPGT.interior r, ¬ VertexComplete G w Y) → q <:+: r → r = q := by
    intro r hrP hrint hqr
    obtain ⟨s, hslen, hrEq⟩ := Thm185Helpers.infix_eq_slice r P hrP
    have hrpos : 0 < r.length := by
      have hle : q.length ≤ r.length := List.IsInfix.length_le hqr
      omega
    have hrend : s + r.length - 1 < P.length := by omega
    have hrEq' : r = (P.drop s).take (s + r.length - 1 - s + 1) := by
      have hc : s + r.length - 1 - s + 1 = r.length := by omega
      simpa [hc] using hrEq
    have hqsub : ∀ z ∈ q, z ∈ r := by
      obtain ⟨l, rr, hlr⟩ := hqr
      intro z hz
      rw [← hlr]
      simp [hz]
    have hp0q : P[0]'h0lt ∈ q := by
      dsimp [q]
      exact (PathBasics.mem_slice_iff P (Nat.zero_le i) hi).mpr
        ⟨0, h0lt, le_rfl, Nat.zero_le i, rfl⟩
    have hp0r := hqsub _ hp0q
    have hs0 : s = 0 := by
      rw [hrEq'] at hp0r
      obtain ⟨t, ht, hst, -, heq⟩ :=
        (PathBasics.mem_slice_iff P (by omega : s ≤ s + r.length - 1) hrend).mp hp0r
      have ht0 : t = 0 := (List.Nodup.getElem_inj_iff (PathBasics.path_nodup hP)).mp heq
      omega
    subst s
    have hrend0 : r.length - 1 < P.length := by simpa using hrend
    have hrEq0 : r = (P.drop 0).take (r.length - 1 - 0 + 1) := by
      rw [show r.length - 1 - 0 + 1 = r.length by omega]
      simpa using hrEq
    have hpiq : P[i]'hi ∈ q := by
      dsimp [q]
      exact (PathBasics.mem_slice_iff P (Nat.zero_le i) hi).mpr
        ⟨i, hi, Nat.zero_le i, le_rfl, rfl⟩
    have hpir := hqsub _ hpiq
    have hirlen : i < r.length := by
      rw [hrEq0] at hpir
      obtain ⟨t, ht, -, htr, heq⟩ :=
        (PathBasics.mem_slice_iff P (by omega : 0 ≤ r.length - 1) hrend0).mp hpir
      have hti : t = i := (List.Nodup.getElem_inj_iff (PathBasics.path_nodup hP)).mp heq
      omega
    have hrle : r.length ≤ i + 1 := by
      by_contra h
      have hmemint : P[i]'hi ∈ SPGT.interior r := by
        rw [hrEq0]
        exact (PathBasics.mem_interior_slice_iff hP (show 0 < r.length - 1 by omega) hrend0).mpr
          ⟨i, hi, by omega, by omega, rfl⟩
      exact hrint _ hmemint hYi
    have hrlen : r.length = i + 1 := by omega
    rw [hrEq, hrlen]
    dsimp [q]
  obtain ⟨t, ht, ht1, htY⟩ := hYex
  have hptne : P[t]'ht ≠ p₁ := by
    rw [← hp0]
    exact PathBasics.path_ne_of_ne_index hP ht h0lt (by omega)
  have htwo : 2 ≤ {w : V | w ∈ P ∧ VertexComplete G w Y}.ncard :=
    (Set.one_lt_ncard (Set.toFinite _)).mpr
      ⟨p₁, ⟨PathBasics.head_mem hhead, hp₁Y⟩, P[t]'ht,
        ⟨List.getElem_mem ht, htY⟩, hptne.symm⟩
  have h183 := _root_.PaperLib.PerfectGraph.Statements.S18.SPGT.thm_18_3 G hG X Y hXY hXne hYne
    hXanti hYanti hcompl P p₁ pₙ hP houtU (by omega) hhead hlast hXuniq
  have hpar := (h183.2 htwo).1 q p₁ (P[i]'hi) hqinf hqfrom hqint hmax (by
    rw [PathBasics.pathLength_eq, hqLen]
    omega)
  have hendempty : {w : V | (w = p₁ ∨ w = P[i]'hi) ∧
      (w = p₁ ∨ w = pₙ) ∧ ¬ VertexComplete G w Y} = ∅ := by
    ext w
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨rfl | rfl, -, hw⟩
    · exact hw hp₁Y
    · exact hw hYi
  rw [hendempty, Set.ncard_empty, Nat.zero_mod] at hpar
  rw [PathBasics.pathLength_eq, hqLen] at hpar
  exact Nat.even_iff.mpr (by omega)

omit [DecidableEq V] [Fintype V] in
private theorem crossing_hole_absurd [Finite V] (G : SimpleGraph V) (hG : InF7 G) (X Y : Set V)
    (P : List V) (p₁ pₙ v : V) (hopt : OptimalPseudowheel G X Y P)
    (hhead : P.head? = some p₁) (hlast : P.getLast? = some pₙ)
    (hvP : v ∉ P) (hvnotY : v ∉ Y) (hvY : ¬ VertexComplete G v Y)
    (i j : ℕ) (hi : i < P.length) (hj : j < P.length) (h1i : 1 ≤ i)
    (hminmax : ∀ (t : ℕ) (ht : t < P.length), 1 ≤ t →
      VertexComplete G (P[t]'ht) Y → i ≤ t ∧ t ≤ j)
    (hnoMid : ∀ (t : ℕ) (ht : t < P.length), i < t → t < j →
      ¬ G.Adj v (P[t]'ht))
    (hleft : ∃ (t : ℕ) (ht : t < P.length), t ≤ i ∧ G.Adj v (P[t]'ht))
    (hright : ∃ (t : ℕ) (ht : t < P.length), j ≤ t ∧ G.Adj v (P[t]'ht)) : False := by
  have := Fintype.ofFinite V
  classical
  obtain ⟨hP, hlen7, heven, houtU, hXuniq, hp₁Y, hpₙY, hP1Y, hYex⟩ :=
    Thm185Helpers.setup G hG X Y P p₁ pₙ hopt.1 hhead hlast
  obtain ⟨hXY, hXne, hYne, hXanti, hYanti, hcompl⟩ := hopt.1.1
  have hBerge : Berge G := hG.1.1.1.1
  have hgap : 3 ≤ j - i :=
    y_window_size G hG X Y P p₁ pₙ hopt hhead hlast i j hi hj h1i hminmax
  let L : Finset ℕ := (Finset.range (i + 1)).filter
    (fun t => ∃ ht : t < P.length, G.Adj v (P[t]'ht))
  have hLne : L.Nonempty := by
    obtain ⟨t, ht, hti, hadj⟩ := hleft
    exact ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ⟨ht, hadj⟩⟩⟩
  let l := L.max' hLne
  have hlmem : l ∈ L := L.max'_mem hLne
  obtain ⟨hrangeL, hllen⟩ := Finset.mem_filter.mp hlmem
  have hli : l ≤ i := by simpa using Finset.mem_range.mp hrangeL
  let hllt : l < P.length := hllen.choose
  have hladj : G.Adj v (P[l]'hllt) := hllen.choose_spec
  have hleftMax : ∀ (t : ℕ) (ht : t < P.length), t ≤ i → G.Adj v (P[t]'ht) → t ≤ l := by
    intro t ht hti hadj
    exact Finset.le_max' L t
      (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ⟨ht, hadj⟩⟩)
  let R : Finset ℕ := (Finset.range P.length).filter
    (fun t => j ≤ t ∧ ∃ ht : t < P.length, G.Adj v (P[t]'ht))
  have hRne : R.Nonempty := by
    obtain ⟨t, ht, hjt, hadj⟩ := hright
    exact ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ht, hjt, ⟨ht, hadj⟩⟩⟩
  let r := R.min' hRne
  have hrmem : r ∈ R := R.min'_mem hRne
  obtain ⟨hrange, hjr, hrEx⟩ := Finset.mem_filter.mp hrmem
  have hrlt : r < P.length := Finset.mem_range.mp hrange
  have hradj : G.Adj v (P[r]'hrlt) := by simpa only using hrEx.choose_spec
  have hrightMin : ∀ (t : ℕ) (ht : t < P.length), j ≤ t → G.Adj v (P[t]'ht) → r ≤ t := by
    intro t ht hjt hadj
    exact Finset.min'_le R t
      (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ht, hjt, ⟨ht, hadj⟩⟩)
  have hlr : l + 2 ≤ r := by omega
  have hbetween : ∀ (t : ℕ) (ht : t < P.length), l < t → t < r →
      ¬ G.Adj v (P[t]'ht) := by
    intro t ht hlt htr hadj
    by_cases hti : t ≤ i
    · exact (not_le_of_gt hlt) (hleftMax t ht hti hadj)
    by_cases htj : t < j
    · exact hnoMid t ht (by omega) htj hadj
    · exact (not_le_of_gt htr) (hrightMin t ht (by omega) hadj)
  let C : List V := v :: (P.drop l).take (r - l + 1)
  have hC : IsHoleList G C := by
    exact Thm185Helpers.hole_from_two_neighbours G P hP v hvP l r hlr hrlt hladj hradj
      hbetween
  have hCY : ∀ w ∈ C, w ∉ Y := by
    intro w hw
    rcases List.mem_cons.mp hw with rfl | hw
    · exact hvnotY
    · intro hwY
      exact houtU w (List.mem_of_mem_drop (List.mem_of_mem_take hw)) (Or.inr hwY)
  have hyeq : HoleYEdgeParity.yEdges G Y C = HoleYEdgeParity.yEdges G Y P := by
    ext e
    constructor
    · rintro ⟨u, hu, w, hw, rfl, huw, huY, hwY⟩
      have huP : u ∈ P := by
        rcases List.mem_cons.mp hu with rfl | hu
        · exact absurd huY hvY
        · exact List.mem_of_mem_drop (List.mem_of_mem_take hu)
      have hwP : w ∈ P := by
        rcases List.mem_cons.mp hw with rfl | hw
        · exact absurd hwY hvY
        · exact List.mem_of_mem_drop (List.mem_of_mem_take hw)
      exact ⟨u, huP, w, hwP, rfl, huw, huY, hwY⟩
    · rintro ⟨u, hu, w, hw, rfl, huw, huY, hwY⟩
      obtain ⟨a, ha, rfl⟩ := List.getElem_of_mem hu
      obtain ⟨b, hb, rfl⟩ := List.getElem_of_mem hw
      have habidx := (PathBasics.path_adj_iff hP ha hb).mp huw
      have ha1 : 1 ≤ a := by
        by_contra h
        have ha0 : a = 0 := by omega
        subst a
        have hb1 : b = 1 := by rcases habidx with h | h <;> omega
        subst b
        exact hP1Y hb hwY
      have hb1 : 1 ≤ b := by
        by_contra h
        have hb0 : b = 0 := by omega
        subst b
        have ha1' : a = 1 := by rcases habidx with h | h <;> omega
        subst a
        exact hP1Y ha huY
      have haij := hminmax a ha ha1 huY
      have hbij := hminmax b hb hb1 hwY
      have haC : P[a]'ha ∈ C := by
        apply List.mem_cons_of_mem
        exact (PathBasics.mem_slice_iff P (by omega : l ≤ r) hrlt).mpr
          ⟨a, ha, by omega, by omega, rfl⟩
      have hbC : P[b]'hb ∈ C := by
        apply List.mem_cons_of_mem
        exact (PathBasics.mem_slice_iff P (by omega : l ≤ r) hrlt).mpr
          ⟨b, hb, by omega, by omega, rfl⟩
      exact ⟨_, haC, _, hbC, rfl, huw, huY, hwY⟩
  have h184 := _root_.PaperLib.PerfectGraph.Statements.S18.SPGT.thm_18_4 G hG X Y P hopt.1
  exact HoleYEdgeParity.not_odd_ge_three_yEdges' hBerge hYanti hC hCY
    (by rw [hyeq]; exact h184.1.1) (by rw [hyeq]; exact h184.1.2)

omit [DecidableEq V] [Fintype V] in
private theorem left_only_xcomplete_absurd [Finite V] (G : SimpleGraph V) (hG : InF7 G)
    (X Y : Set V) (P : List V) (p₁ pₙ v : V)
    (hopt : OptimalPseudowheel G X Y P)
    (hhead : P.head? = some p₁) (hlast : P.getLast? = some pₙ)
    (hvXY : v ∉ X ∪ Y) (hvP : v ∉ P) (hvY : ¬ VertexComplete G v Y)
    (hvX : VertexComplete G v X) (hv0 : ¬ G.Adj v p₁)
    (i j : ℕ) (hi : i < P.length) (hj : j < P.length) (h1i : 1 ≤ i)
    (hij : i ≤ j) (hYi : VertexComplete G (P[i]'hi) Y)
    (hYj : VertexComplete G (P[j]'hj) Y)
    (hminmax : ∀ (t : ℕ) (ht : t < P.length), 1 ≤ t →
      VertexComplete G (P[t]'ht) Y → i ≤ t ∧ t ≤ j)
    (hnbr : ∀ (t : ℕ) (ht : t < P.length), G.Adj v (P[t]'ht) → t ≤ i)
    (hex : ∃ (t : ℕ) (ht : t < P.length), G.Adj v (P[t]'ht)) : False := by
  have := Fintype.ofFinite V
  classical
  obtain ⟨hP, hlen7, hevenP, houtU, hXuniq, hp₁Y, hpₙY, hP1Y, hYex⟩ :=
    Thm185Helpers.setup G hG X Y P p₁ pₙ hopt.1 hhead hlast
  obtain ⟨hXY, hXne, hYne, hXanti, hYanti, hcompl⟩ := hopt.1.1
  have hBerge : Berge G := hG.1.1.1.1
  have hgap : 3 ≤ j - i :=
    y_window_size G hG X Y P p₁ pₙ hopt hhead hlast i j hi hj h1i hminmax
  have hiEven : Even i :=
    first_y_even G hG X Y P p₁ pₙ hopt hhead hlast i hi h1i hYi
      (fun t ht ht1 htY => (hminmax t ht ht1 htY).1)
  let N : Finset ℕ := (Finset.range P.length).filter
    (fun t => ∃ ht : t < P.length, G.Adj v (P[t]'ht))
  have hNne : N.Nonempty := by
    obtain ⟨t, ht, hadj⟩ := hex
    exact ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ht, ⟨ht, hadj⟩⟩⟩
  let k := N.max' hNne
  have hkmem : k ∈ N := N.max'_mem hNne
  obtain ⟨hkrange, hkEx⟩ := Finset.mem_filter.mp hkmem
  have hklt : k < P.length := Finset.mem_range.mp hkrange
  have hkadj : G.Adj v (P[k]'hklt) := by simpa only using hkEx.choose_spec
  have hkmax : ∀ (t : ℕ) (ht : t < P.length), G.Adj v (P[t]'ht) → t ≤ k := by
    intro t ht hadj
    exact Finset.le_max' N t
      (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ht, ⟨ht, hadj⟩⟩)
  have hki : k ≤ i := hnbr k hklt hkadj
  have hkpos : 1 ≤ k := by
    by_contra h
    have hk0 : k = 0 := by omega
    apply hv0
    have hp0 : P[0]'(by omega) = p₁ :=
      PathBasics.getElem_zero_of_head? hhead (by omega)
    have hkadj0 : G.Adj v (P[0]'(by omega)) := by
      simpa [hk0] using hkadj
    rw [← hp0]
    exact hkadj0
  have hnlt : P.length - 1 < P.length := by omega
  have hpn : P[P.length - 1]'hnlt = pₙ :=
    PathBasics.getElem_last_of_getLast? hlast (by omega)
  let S : List V := (P.drop k).take (P.length - 1 - k + 1)
  have hSfrom : IsPathFrom G S (P[k]'hklt) pₙ := by
    have h := PathBasics.isPathFrom_slice hP (show k < P.length - 1 by omega) hnlt
    rw [hpn] at h
    exact h
  have hSmem : ∀ w : V, w ∈ S ↔ ∃ (t : ℕ) (ht : t < P.length),
      k ≤ t ∧ t ≤ P.length - 1 ∧ (P[t]'ht) = w := by
    intro w
    exact PathBasics.mem_slice_iff P (by omega) hnlt
  have hvS : v ∉ S := by
    intro hv
    obtain ⟨t, ht, -, -, heq⟩ := (hSmem v).mp hv
    exact hvP (by rw [← heq]; exact List.getElem_mem ht)
  have hother : ∀ w ∈ S, w ≠ P[k]'hklt → ¬ G.Adj v w := by
    intro w hw hwne hadj
    obtain ⟨t, ht, hkt, -, rfl⟩ := (hSmem w).mp hw
    have htk := hkmax t ht hadj
    have hteq : t = k := by omega
    subst t
    exact hwne rfl
  let Rpath : List V := v :: S
  have hRfrom : IsPathFrom G Rpath v pₙ :=
    PathAttach.isPathFrom_cons hSfrom hkadj hvS hother
  have hSlen : S.length = P.length - k := by
    dsimp [S]
    rw [PathBasics.length_slice P (by omega : k ≤ P.length - 1) hnlt]
    omega
  have hRlen : pathLength Rpath = P.length - k := by
    rw [PathBasics.pathLength_eq]
    simp [Rpath, hSlen]
  have hR4 : 4 ≤ pathLength Rpath := by omega
  have hXR : X ⊆ {w : V | w ∈ Rpath}ᶜ := by
    intro x hxX hxR
    rcases List.mem_cons.mp hxR with rfl | hxS
    · exact hvXY (Or.inl hxX)
    · obtain ⟨t, ht, -, -, rfl⟩ := (hSmem x).mp hxS
      exact houtU _ (List.getElem_mem ht) (Or.inl hxX)
  have hpnX : VertexComplete G pₙ X := by
    exact (hXuniq pₙ (PathBasics.getLast_mem hlast)).mpr (Or.inr rfl)
  have hRX : ∀ w ∈ Rpath, VertexComplete G w X ↔ (w = v ∨ w = pₙ) := by
    intro w hw
    constructor
    · intro hwX
      rcases List.mem_cons.mp hw with rfl | hwS
      · exact Or.inl rfl
      · right
        obtain ⟨t, ht, hkt, -, rfl⟩ := (hSmem w).mp hwS
        rcases (hXuniq _ (List.getElem_mem ht)).mp hwX with ht0 | htn
        · have hp0 : P[0]'(by omega) = p₁ := PathBasics.getElem_zero_of_head? hhead (by omega)
          rw [← hp0] at ht0
          have : t = 0 := (List.Nodup.getElem_inj_iff (PathBasics.path_nodup hP)).mp ht0
          omega
        · exact htn
    · rintro (rfl | rfl)
      · exact hvX
      · exact hpnX
  have hRendsNotAdj : ¬ G.Adj v pₙ := by
    have hna := PathBasics.path_ends_not_adj hRfrom.1 (by
      rw [PathBasics.pathLength_eq] at hR4
      omega)
    have hpos : 0 < Rpath.length := PathBasics.path_length_pos hRfrom.1
    rw [PathBasics.getElem_zero_of_head? hRfrom.2.1 hpos,
      PathBasics.getElem_last_of_getLast? hRfrom.2.2 hpos] at hna
    exact hna
  have hReven : Even (pathLength Rpath) := by
    by_contra hnot
    have hodd : Odd (pathLength Rpath) := Nat.not_even_iff_odd.mp hnot
    rcases _root_.PaperLib.PerfectGraph.Statements.S13.SPGT.thm_13_6 G hG.1.1 Rpath v pₙ hRfrom hodd
        X hXR hXanti hvX hpnX with hedge | hshort
    · obtain ⟨u, hu, w, hw, huw, huX, hwX⟩ := hedge
      rcases (hRX u hu).mp huX with rfl | rfl <;>
        rcases (hRX w hw).mp hwX with rfl | rfl
      · exact G.irrefl huw
      · exact hRendsNotAdj huw
      · exact hRendsNotAdj huw.symm
      · exact G.irrefl huw
    · omega
  let Tbase : List V := (P.drop k).take (i - k + 1)
  have hTbaseFrom : IsPathFrom G Tbase (P[k]'hklt) (P[i]'hi) :=
    isPathFrom_slice_le hP hki hi
  have hTmem : ∀ w : V, w ∈ Tbase ↔ ∃ (t : ℕ) (ht : t < P.length),
      k ≤ t ∧ t ≤ i ∧ (P[t]'ht) = w := by
    intro w
    exact PathBasics.mem_slice_iff P hki hi
  have hvT : v ∉ Tbase := by
    intro hv
    obtain ⟨t, ht, -, -, heq⟩ := (hTmem v).mp hv
    exact hvP (by rw [← heq]; exact List.getElem_mem ht)
  have hTother : ∀ w ∈ Tbase, w ≠ P[k]'hklt → ¬ G.Adj v w := by
    intro w hw hwne hadj
    obtain ⟨t, ht, hkt, -, rfl⟩ := (hTmem w).mp hw
    have htk := hkmax t ht hadj
    have hteq : t = k := by omega
    subst t
    exact hwne rfl
  let T : List V := v :: Tbase
  have hTfrom : IsPathFrom G T v (P[i]'hi) :=
    PathAttach.isPathFrom_cons hTbaseFrom hkadj hvT hTother
  have hTbaseLen : Tbase.length = i - k + 1 := by
    dsimp [Tbase]
    rw [PathBasics.length_slice P hki hi]
  have hTlen : pathLength T = i - k + 1 := by
    rw [PathBasics.pathLength_eq]
    simp [T, hTbaseLen]
  have hTeven : Even (pathLength T) := by
    rw [Nat.even_iff] at hevenP hReven hiEven ⊢
    rw [PathBasics.pathLength_eq] at hevenP
    rw [hRlen] at hReven
    rw [hTlen]
    omega
  have hTpos : 0 < pathLength T := by rw [hTlen]; omega
  have hTX : ∀ w ∈ T, VertexComplete G w X ↔ w = v := by
    intro w hw
    constructor
    · intro hwX
      rcases List.mem_cons.mp hw with rfl | hwB
      · rfl
      · obtain ⟨t, ht, hkt, hti, rfl⟩ := (hTmem w).mp hwB
        rcases (hXuniq _ (List.getElem_mem ht)).mp hwX with ht0 | htn
        · have hp0 : P[0]'(by omega) = p₁ := PathBasics.getElem_zero_of_head? hhead (by omega)
          rw [← hp0] at ht0
          have : t = 0 := (List.Nodup.getElem_inj_iff (PathBasics.path_nodup hP)).mp ht0
          omega
        · rw [← hpn] at htn
          have : t = P.length - 1 :=
            (List.Nodup.getElem_inj_iff (PathBasics.path_nodup hP)).mp htn
          omega
    · rintro rfl
      exact hvX
  have hTY : ∀ w ∈ T, VertexComplete G w Y ↔ w = P[i]'hi := by
    intro w hw
    constructor
    · intro hwY
      rcases List.mem_cons.mp hw with rfl | hwB
      · exact absurd hwY hvY
      · obtain ⟨t, ht, hkt, hti, rfl⟩ := (hTmem w).mp hwB
        have hit := (hminmax t ht (by omega) hwY).1
        have hti' : t = i := by omega
        subst t
        rfl
    · rintro rfl
      exact hYi
  obtain ⟨hT2, c, hTshape, AQ, AR, ⟨hAQ, hAQint⟩, ⟨hAR, hARint⟩, hxor⟩ :=
    _root_.PaperLib.PerfectGraph.Statements.S13.SPGT.thm_13_7 G hG.1.1 X Y hXY hXne hYne
      hXanti hYanti hcompl T v (P[i]'hi) hTfrom.1 hTeven hTpos hTfrom.2.1 hTfrom.2.2 hTX hTY
  have hik : i = k + 1 := by rw [hTlen] at hT2; omega
  have hc : c = P[k]'hklt := by
    have hT1 : 1 < T.length := by
      rw [PathBasics.pathLength_eq] at hT2
      omega
    have hshape1 : T[1]'hT1 = c := by simp [hTshape]
    have hbasepos : 0 < Tbase.length := by rw [hTbaseLen]; omega
    have hbase0 : Tbase[0]'hbasepos = P[k]'hklt :=
      PathBasics.getElem_zero_of_head? hTbaseFrom.2.1 hbasepos
    have hT1base : T[1]'hT1 = Tbase[0]'hbasepos := by simp [T]
    rw [← hshape1, hT1base, hbase0]
  have hkiAdj : G.Adj (P[k]'hklt) (P[i]'hi) :=
    (PathBasics.path_adj_iff hP hklt hi).mpr (Or.inl hik.symm)
  have hjv : ¬ G.Adj (P[j]'hj) v := by
    intro hadj
    have := hnbr j hj hadj.symm
    omega
  have hjk : ¬ G.Adj (P[j]'hj) (P[k]'hklt) :=
    PathBasics.path_not_adj_of_gap hP hj hklt (by omega) (by omega)
  have hjneV : P[j]'hj ≠ v := by
    intro heq
    apply hvP
    rw [← heq]
    exact List.getElem_mem hj
  have hjneK : P[j]'hj ≠ P[k]'hklt :=
    PathBasics.path_ne_of_ne_index hP hj hklt (by omega)
  have hpnk : ¬ G.Adj pₙ (P[k]'hklt) := by
    rw [← hpn]
    exact PathBasics.path_not_adj_of_gap hP hnlt hklt (by omega) (by omega)
  have hpni : ¬ G.Adj pₙ (P[i]'hi) := by
    rw [← hpn]
    exact PathBasics.path_not_adj_of_gap hP hnlt hi (by omega) (by omega)
  have hpnneK : pₙ ≠ P[k]'hklt := by
    rw [← hpn]
    exact PathBasics.path_ne_of_ne_index hP hnlt hklt (by omega)
  have hpnneI : pₙ ≠ P[i]'hi := by
    rw [← hpn]
    exact PathBasics.path_ne_of_ne_index hP hnlt hi (by omega)
  have hAReven : Even (pathLength AR) := by
    rw [hc] at hAR
    exact AntiholeCompletion.even_pathLength_of_witness hBerge hkadj hYj hjv hjk
      hjneV hjneK hAR hARint
  have hAQeven : Even (pathLength AQ) := by
    rw [hc] at hAQ
    exact AntiholeCompletion.even_pathLength_of_witness hBerge hkiAdj hpnX hpnk hpni
      hpnneK hpnneI hAQ hAQint
  rcases hxor with ⟨hAQodd, -⟩ | ⟨hARodd, -⟩
  · exact Nat.not_even_iff_odd.mpr hAQodd hAQeven
  · exact Nat.not_even_iff_odd.mpr hARodd hAReven

omit [DecidableEq V] [Fintype V] in
theorem claim2_path [Finite V] (G : SimpleGraph V) (hG : InF7 G) (X Y : Set V)
    (P : List V) (p₁ pₙ v : V) (hopt : OptimalPseudowheel G X Y P)
    (hhead : P.head? = some p₁) (hlast : P.getLast? = some pₙ)
    (hvXY : v ∉ X ∪ Y) (hvP : v ∉ P) (hvY : ¬ VertexComplete G v Y)
    (i j : ℕ) (hi : i < P.length) (hj : j < P.length) (h1i : 1 ≤ i)
    (hij : i ≤ j) (hYi : VertexComplete G (P[i]'hi) Y)
    (hYj : VertexComplete G (P[j]'hj) Y)
    (hminmax : ∀ (t : ℕ) (ht : t < P.length), 1 ≤ t →
      VertexComplete G (P[t]'ht) Y → i ≤ t ∧ t ≤ j) :
    VertexGood G X Y P p₁ pₙ v ∨
      ∃ (Q : List V) (q : V), IsPathFrom G Q v q ∧
        (∀ w ∈ Q, VertexComplete G w Y ↔ w = q) ∧
        (∀ w ∈ Q, w ≠ v → ∃ (t : ℕ) (ht : t < P.length),
          i < t ∧ t < j ∧ (P[t]'ht) = w) := by
  have := Fintype.ofFinite V
  classical
  obtain ⟨hP, hlen7, heven, houtU, hXuniq, hp₁Y, hpₙY, hP1Y, hYex⟩ :=
    Thm185Helpers.setup G hG X Y P p₁ pₙ hopt.1 hhead hlast
  obtain ⟨s, hs, his, hsj, hsY⟩ :=
    exists_y_internal G hG X Y P p₁ pₙ hopt hhead hlast i j hi hj h1i hminmax
  by_cases hmid : ∃ (t : ℕ) (ht : t < P.length), i < t ∧ t < j ∧
      G.Adj v (P[t]'ht)
  · obtain ⟨t, ht, hit, htj, hadj⟩ := hmid
    right
    exact Thm185Helpers.claim2_of_neighbour G Y P hP v hvP hvY i j t s ht hs hit htj
      his hsj hadj hsY
  · have hnoMid : ∀ (t : ℕ) (ht : t < P.length), i < t → t < j →
        ¬ G.Adj v (P[t]'ht) := by
      intro t ht hit htj hadj
      exact hmid ⟨t, ht, hit, htj, hadj⟩
    by_cases hleft : ∃ (t : ℕ) (ht : t < P.length), t ≤ i ∧ G.Adj v (P[t]'ht)
    · by_cases hright : ∃ (t : ℕ) (ht : t < P.length), j ≤ t ∧ G.Adj v (P[t]'ht)
      · exact (crossing_hole_absurd G hG X Y P p₁ pₙ v hopt hhead hlast hvP
          (fun hv => hvXY (Or.inr hv)) hvY i j hi hj h1i hminmax hnoMid hleft hright).elim
      · have hnbr : ∀ (t : ℕ) (ht : t < P.length), G.Adj v (P[t]'ht) → t ≤ i := by
          intro t ht hadj
          by_contra hti
          by_cases htj : t < j
          · exact hnoMid t ht (by omega) htj hadj
          · exact hright ⟨t, ht, by omega, hadj⟩
        by_cases hvX : VertexComplete G v X
        · by_cases hv0 : G.Adj v p₁
          · left
            exact Thm185Helpers.claim1 G hG X Y P p₁ pₙ hopt hhead hlast v hvXY hvP hvY
              hv0 hvX
          · exact (left_only_xcomplete_absurd G hG X Y P p₁ pₙ v hopt hhead hlast hvXY hvP
              hvY hvX hv0 i j hi hj h1i hij hYi hYj hminmax hnbr
              (by obtain ⟨t, ht, -, hadj⟩ := hleft; exact ⟨t, ht, hadj⟩)).elim
        · left
          exact Thm185Helpers.window_le G X Y P hP p₁ pₙ hhead hlast v hvX i hi hnbr
            (by
              intro t ht ht1 hti htY
              exact (not_lt_of_ge (hminmax t ht ht1 htY).1) hti)
    · left
      apply Thm185Helpers.window_after G X Y P hP p₁ pₙ hhead hlast v j hj
      · intro t ht hadj
        by_contra htj
        by_cases hti : t ≤ i
        · exact hleft ⟨t, ht, hti, hadj⟩
        · exact hnoMid t ht (by omega) (by omega) hadj
      · intro t ht hjt htY
        have := (hminmax t ht (by omega) htY).2
        omega

end PaperLib.PerfectGraph.Thm185Singleton
end

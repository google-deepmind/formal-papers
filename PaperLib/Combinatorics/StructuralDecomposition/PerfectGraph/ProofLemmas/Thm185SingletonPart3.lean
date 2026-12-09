/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.Thm185SingletonPart2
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

/-!
Part 3 of the 4 files that make up the module
`PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.Thm185Singleton`,
which is split to keep each file short. It continues
`PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.Thm185SingletonPart2`.
-/

@[expose] public section
namespace PaperLib.PerfectGraph.Thm185Singleton
open PaperLib.PerfectGraph.Types.Core PaperLib.PerfectGraph.Types.Core.SPGT
open PaperLib.PerfectGraph.Types.Pseudowheels PaperLib.PerfectGraph.Types.Pseudowheels.SPGT
open PaperLib.PerfectGraph.Types.Classes PaperLib.PerfectGraph.Types.Classes.SPGT
open PaperLib.PerfectGraph.ProofLemmas
variable {V : Type*} [Fintype V] [DecidableEq V]

omit [DecidableEq V] [Fintype V] in
theorem xcomplete_good [Finite V] (G : SimpleGraph V) (hG : InF7 G) (X Y : Set V)
    (P : List V) (p₁ pₙ v : V) (hopt : OptimalPseudowheel G X Y P)
    (hhead : P.head? = some p₁) (hlast : P.getLast? = some pₙ)
    (hvXY : v ∉ X ∪ Y) (hvP : v ∉ P) (hvY : ¬ VertexComplete G v Y)
    (hvX : VertexComplete G v X) : VertexGood G X Y P p₁ pₙ v := by
  have := Fintype.ofFinite V
  classical
  by_cases hv0 : G.Adj v p₁
  · exact Thm185Helpers.claim1 G hG X Y P p₁ pₙ hopt hhead hlast v hvXY hvP hvY hv0 hvX
  obtain ⟨hP, hlen7, hevenP, houtU, hXuniq, hp₁Y, hpₙY, hP1Y, hYex⟩ :=
    Thm185Helpers.setup G hG X Y P p₁ pₙ hopt.1 hhead hlast
  obtain ⟨hXY, hXne, hYne, hXanti, hYanti, hcompl⟩ := hopt.1.1
  have hBerge : Berge G := hG.1.1.1.1
  have h0lt : 0 < P.length := by omega
  have hnlt : P.length - 1 < P.length := by omega
  have hp0 : P[0]'h0lt = p₁ := PathBasics.getElem_zero_of_head? hhead h0lt
  have hpn : P[P.length - 1]'hnlt = pₙ :=
    PathBasics.getElem_last_of_getLast? hlast h0lt
  have hp1nePn : p₁ ≠ pₙ := by
    rw [← hp0, ← hpn]
    exact PathBasics.path_ne_of_ne_index hP h0lt hnlt (by omega)
  have hnd : P.Nodup := PathBasics.path_nodup hP
  obtain ⟨i, j, hi, hj, h1i, hij, hYiEx, hYjEx, hminmax0⟩ :=
    Thm185Helpers.exists_minmax_index P.length 1
      (fun t => ∃ ht : t < P.length, VertexComplete G (P[t]'ht) Y)
      (by obtain ⟨t, ht, ht1, htY⟩ := hYex; exact ⟨t, ht, ht1, ht, htY⟩)
  have hYi : VertexComplete G (P[i]'hi) Y := by simpa only using hYiEx.choose_spec
  have hYj : VertexComplete G (P[j]'hj) Y := by simpa only using hYjEx.choose_spec
  have hminmax : ∀ (t : ℕ) (ht : t < P.length), 1 ≤ t →
      VertexComplete G (P[t]'ht) Y → i ≤ t ∧ t ≤ j := by
    intro t ht ht1 htY
    exact hminmax0 t ht ht1 ⟨ht, htY⟩
  by_contra hbad
  rcases claim2_path G hG X Y P p₁ pₙ v hopt hhead hlast hvXY hvP hvY
      i j hi hj h1i hij hYi hYj hminmax with hdone | ⟨Q, q, hQ, hQY, hQsub⟩
  · exact hbad hdone
  have hqQ : q ∈ Q := PathBasics.getLast_mem hQ.2.2
  have hqY : VertexComplete G q Y := (hQY q hqQ).mpr rfl
  have hvq : v ≠ q := by
    intro he
    exact hvY (he ▸ hqY)
  have hQlen1 : 1 ≤ pathLength Q := by
    rw [PathBasics.pathLength_eq]
    have hQpos := PathBasics.path_length_pos hQ.1
    by_contra hc
    have hlen : Q.length = 1 := by omega
    obtain ⟨x, hx⟩ := List.length_eq_one_iff.mp hlen
    rw [hx] at hQ
    exact hvq (by simpa using hQ.2.1.symm.trans hQ.2.2)
  have hQ1lt : 1 < Q.length := by rw [PathBasics.pathLength_eq] at hQlen1; omega
  have hQ0 : Q[0]'(by omega) = v :=
    PathBasics.getElem_zero_of_head? hQ.2.1 (by omega)
  have hQ1mem : Q[1]'hQ1lt ∈ Q := List.getElem_mem hQ1lt
  have hQ1ne : Q[1]'hQ1lt ≠ v := by
    intro he
    have := (PathBasics.path_nodup hQ.1).getElem_inj_iff.mp (he.trans hQ0.symm)
    omega
  obtain ⟨tQ, htQ, hitQ, htQj, hQ1eq⟩ := hQsub _ hQ1mem hQ1ne
  have hvQ1 : G.Adj v (Q[1]'hQ1lt) := by
    rw [← hQ0]
    exact PathBasics.path_adj_succ hQ.1 hQ1lt
  have hvtQ : G.Adj v (P[tQ]'htQ) := by rw [hQ1eq]; exact hvQ1
  have hexNbr : ∃ t, t < P.length ∧ 0 ≤ t ∧
      (∃ ht : t < P.length, G.Adj v (P[t]'ht)) :=
    ⟨tQ, htQ, Nat.zero_le _, htQ, hvtQ⟩
  obtain ⟨h, k, hh, hk, -, hhk, hvhEx, hvkEx, hext⟩ :=
    Thm185Helpers.exists_minmax_index P.length 0
      (fun t => ∃ ht : t < P.length, G.Adj v (P[t]'ht)) hexNbr
  have hvh : G.Adj v (P[h]'hh) := by simpa only using hvhEx.choose_spec
  have hhpos : 0 < h := by
    by_contra hc
    have hh0 : h = 0 := by omega
    apply hv0
    rw [← hp0]
    simpa [hh0] using hvh
  have htle : h ≤ tQ := (hext tQ htQ (Nat.zero_le _) ⟨htQ, hvtQ⟩).1
  have hhj : h < j := by omega
  have hjlast : j < P.length - 1 := by
    by_contra hc
    have hjeq : j = P.length - 1 := by omega
    apply hpₙY
    rw [← hpn]
    simpa [hjeq] using hYj
  let L : List V := P.take (h + 1)
  have hLfrom : IsPathFrom G L p₁ (P[h]'hh) := by
    have hs := PathBasics.isPathFrom_slice hP hhpos hh
    rw [hp0] at hs
    simpa [L] using hs
  have hLmem : ∀ x : V, x ∈ L ↔ ∃ (t : ℕ) (ht : t < P.length),
      t ≤ h ∧ P[t]'ht = x := by
    intro x
    constructor
    · intro hx
      obtain ⟨t, ht, heq⟩ := List.getElem_of_mem hx
      have htP : t < P.length := by
        dsimp [L] at ht
        simp only [List.length_take, lt_min_iff] at ht
        exact ht.2
      exact ⟨t, htP, by
        dsimp [L] at ht
        simp only [List.length_take, lt_min_iff] at ht
        omega, by simpa [L] using heq⟩
    · rintro ⟨t, ht, hth, rfl⟩
      have htL : t < L.length := by simp [L]; omega
      have he : L[t]'htL = P[t]'ht := by simp [L]
      rw [← he]
      exact List.getElem_mem htL
  have hvL : v ∉ L := by
    intro hv
    obtain ⟨t, ht, -, heq⟩ := (hLmem v).mp hv
    exact hvP (by rw [← heq]; exact List.getElem_mem ht)
  have hLother : ∀ x ∈ L, x ≠ P[h]'hh → ¬ G.Adj v x := by
    intro x hx hxne hadj
    obtain ⟨t, ht, hth, rfl⟩ := (hLmem x).mp hx
    have hht := (hext t ht (Nat.zero_le _) ⟨ht, hadj⟩).1
    have hteq : t = h := by omega
    subst t
    exact hxne rfl
  let LV : List V := L ++ [v]
  have hLVfrom : IsPathFrom G LV p₁ v := by
    simpa [LV] using PathAttach.isPathFrom_concat hLfrom hvh hvL hLother
  have hLVmem : ∀ x : V, x ∈ LV ↔ x ∈ L ∨ x = v := by
    intro x
    simp [LV]
  have hLVlen : pathLength LV = h + 1 := by
    rw [PathBasics.pathLength_eq]
    simp [LV, L]
    omega
  have hLVout : ∀ x ∈ LV, x ∉ X ∧ x ∉ Y := by
    intro x hx
    rcases (hLVmem x).mp hx with hxL | rfl
    · obtain ⟨t, ht, -, rfl⟩ := (hLmem x).mp hxL
      exact ⟨fun h => houtU _ (List.getElem_mem ht) (Or.inl h),
        fun h => houtU _ (List.getElem_mem ht) (Or.inr h)⟩
    · exact ⟨fun h => hvXY (Or.inl h), fun h => hvXY (Or.inr h)⟩
  have hLVX : ∀ x ∈ LV, VertexComplete G x X ↔ (x = p₁ ∨ x = v) := by
    intro x hx
    rcases (hLVmem x).mp hx with hxL | rfl
    · obtain ⟨t, ht, hth, rfl⟩ := (hLmem x).mp hxL
      constructor
      · intro htX
        rcases (hXuniq _ (List.getElem_mem ht)).mp htX with hp | hn
        · exact Or.inl hp
        · rw [← hpn] at hn
          have := hnd.getElem_inj_iff.mp hn
          omega
      · rintro (hp | hv)
        · exact (hXuniq _ (List.getElem_mem ht)).mpr (Or.inl hp)
        · exfalso
          exact hvP (by rw [← hv]; exact List.getElem_mem ht)
    · exact ⟨fun _ => Or.inr rfl, fun _ => hvX⟩
  have hhodd : Odd h := by
    apply Nat.not_even_iff_odd.mp
    intro hheven
    have hLVodd : Odd (pathLength LV) := by
      obtain ⟨m, hm⟩ := hheven
      rw [hLVlen]
      exact ⟨m, by omega⟩
    have hnoedge : ¬ ∃ u ∈ LV, ∃ w ∈ LV, EdgeComplete G X u w := by
      rintro ⟨u, hu, w, hw, huw, huX, hwX⟩
      rcases (hLVX u hu).mp huX with rfl | rfl <;>
        rcases (hLVX w hw).mp hwX with rfl | rfl
      · exact G.irrefl huw
      · exact hv0 huw.symm
      · exact hv0 huw
      · exact G.irrefl huw
    have h136 := _root_.PaperLib.PerfectGraph.Statements.S13.SPGT.thm_13_6 G hG.1.1 LV p₁ v
      hLVfrom hLVodd X (fun x hx hmem => (hLVout x hmem).1 hx) hXanti
      ((hLVX p₁ (PathBasics.head_mem hLVfrom.2.1)).mpr (Or.inl rfl)) hvX
    rcases h136 with hedge | ⟨hlen3, c, d, hint, S, hS, hSodd, hSint⟩
    · exact hnoedge hedge
    · have hh2 : h = 2 := by rw [hLVlen] at hlen3; omega
      have hpₙX : VertexComplete G pₙ X :=
        (hXuniq pₙ (PathBasics.getLast_mem hlast)).mpr (Or.inr rfl)
      obtain ⟨w, hwint, hpnw⟩ :=
        _root_.PaperLib.PerfectGraph.Statements.S02.SPGT.thm_2_2 G hBerge X hXanti LV p₁ v
          hLVfrom (fun x hx hX => (hLVout x hx).1 hX) hLVodd
          ((hLVX p₁ (PathBasics.head_mem hLVfrom.2.1)).mpr (Or.inl rfl)) hvX
          hnoedge pₙ hpₙX
      have hwLV := (PathBasics.mem_interior_iff_of_pathFrom hLVfrom).mp hwint
      rcases (hLVmem w).mp hwLV.1 with hwL | hwv
      · obtain ⟨t, ht, hth, rfl⟩ := (hLmem w).mp hwL
        rw [← hpn] at hpnw
        exact PathBasics.path_not_adj_of_gap hP hnlt ht (by omega) (by omega) hpnw
      · exact hwLV.2.2 hwv
  have hnoLeftY : ∀ (t : ℕ) (ht : t < P.length), 1 ≤ t → t ≤ h →
      ¬ VertexComplete G (P[t]'ht) Y := by
    intro t ht ht1 hth htY
    have htne1 : t ≠ 1 := by
      intro he
      subst t
      exact hP1Y ht htY
    have hh3 : 3 ≤ h := by
      obtain ⟨m, hm⟩ := hhodd
      omega
    have hLV1lt : 1 < LV.length := by
      rw [PathBasics.length_eq_pathLength_add_one hLVfrom.1, hLVlen]
      omega
    have hLV1 : LV[1]'hLV1lt = P[1]'(by omega) := by
      have h1L : 1 < L.length := by simp [L]; omega
      change (L ++ [v])[1]'_ = P[1]'_
      rw [List.getElem_append_left h1L]
      simp [L]
    have hLVtail : LV.tail.head? = some (P[1]'(by omega)) := by
      rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by simp; omega)]
      simp [hLV1]
    have htLV : P[t]'ht ∈ LV := by
      apply (hLVmem _).mpr
      left
      exact (hLmem _).mpr ⟨t, ht, hth, rfl⟩
    have htnep₁ : P[t]'ht ≠ p₁ := by
      rw [← hp0]
      exact PathBasics.path_ne_of_ne_index hP ht h0lt (by omega)
    have hpwLV : IsPseudowheel G X Y LV :=
      PseudowheelBuilder.isPseudowheel_mk hXY hXne hYne hXanti hYanti hcompl hLVfrom
        hLVtail hLVout (by rw [PathBasics.length_eq_pathLength_add_one hLVfrom.1, hLVlen]; omega)
        hLVX hp₁Y ⟨P[t]'ht, htLV, htnep₁, htY⟩ (hP1Y (by omega)) hvY
    have hsubset : {x : V | x ∈ LV ∧ VertexComplete G x Y} ⊆
        {x : V | x ∈ P ∧ VertexComplete G x Y} := by
      rintro x ⟨hx, hxY⟩
      refine ⟨?_, hxY⟩
      rcases (hLVmem x).mp hx with hxL | rfl
      · obtain ⟨s, hs, -, rfl⟩ := (hLmem x).mp hxL
        exact List.getElem_mem hs
      · exact absurd hxY hvY
    have hjNot : P[j]'hj ∉ {x : V | x ∈ LV ∧ VertexComplete G x Y} := by
      rintro ⟨hjLV, -⟩
      rcases (hLVmem _).mp hjLV with hjL | hjv
      · obtain ⟨s, hs, hsh, heq⟩ := (hLmem _).mp hjL
        have : s = j := hnd.getElem_inj_iff.mp heq
        omega
      · exact hvP (by rw [← hjv]; exact List.getElem_mem hj)
    exact hopt.2.1 ⟨X, Y, LV, hpwLV,
      Set.ncard_lt_ncard
        ((Set.ssubset_iff_of_subset hsubset).mpr
          ⟨P[j]'hj, ⟨List.getElem_mem hj, hYj⟩, hjNot⟩)
        (Set.toFinite _)⟩
  have hhi : h < i := by
    by_contra hc
    exact hnoLeftY i hi h1i (by omega) hYi
  have hQout : ∀ x ∈ Q, x ∉ X ∧ x ∉ Y := by
    intro x hx
    rcases eq_or_ne x v with rfl | hxv
    · exact ⟨fun h => hvXY (Or.inl h), fun h => hvXY (Or.inr h)⟩
    · obtain ⟨t, ht, -, -, rfl⟩ := hQsub x hx hxv
      exact ⟨fun h => houtU _ (List.getElem_mem ht) (Or.inl h),
        fun h => houtU _ (List.getElem_mem ht) (Or.inr h)⟩
  have hQX : ∀ x ∈ Q, VertexComplete G x X ↔ x = v := by
    intro x hx
    constructor
    · intro hxX
      by_contra hxv
      obtain ⟨t, ht, hit, htj, rfl⟩ := hQsub x hx hxv
      rcases (hXuniq _ (List.getElem_mem ht)).mp hxX with hp | hn
      · rw [← hp0] at hp
        have := hnd.getElem_inj_iff.mp hp
        omega
      · rw [← hpn] at hn
        have := hnd.getElem_inj_iff.mp hn
        omega
    · rintro rfl
      exact hvX
  have hp1NotQ : p₁ ∉ Q := by
    intro hpQ
    rcases eq_or_ne p₁ v with he | hne
    · exact hvP (by rw [← he]; exact PathBasics.head_mem hhead)
    · obtain ⟨t, ht, hit, -, heqt⟩ := hQsub p₁ hpQ hne
      rw [← hp0] at heqt
      have := hnd.getElem_inj_iff.mp heqt
      omega
  have hp1AntiQ : ∀ x ∈ Q, ¬ G.Adj p₁ x := by
    intro x hx
    rcases eq_or_ne x v with rfl | hxv
    · exact fun h => hv0 h.symm
    · obtain ⟨t, ht, hit, -, rfl⟩ := hQsub x hx hxv
      rw [← hp0]
      exact PathBasics.path_not_adj_of_gap hP h0lt ht (by omega) (by omega)
  have hp1X : VertexComplete G p₁ X :=
    (hXuniq p₁ (PathBasics.head_mem hhead)).mpr (Or.inl rfl)
  have hp1Out : p₁ ∉ X ∧ p₁ ∉ Y :=
    ⟨fun hx => houtU p₁ (PathBasics.head_mem hhead) (Or.inl hx),
      fun hy => houtU p₁ (PathBasics.head_mem hhead) (Or.inr hy)⟩
  have hbalX : SPGT.Balanced G ({x : V | x ∈ Q} \ {v}) X := by
    refine _root_.PaperLib.PerfectGraph.Statements.S02.SPGT.thm_2_6 G hBerge
      ({x : V | x ∈ Q} \ {v}) X
      (Set.disjoint_left.mpr (fun x hxA hxX => (hQout x hxA.1).1 hxX)) p₁ ?_ hp1X ?_
    · rintro (hpA | hpX)
      · exact hp1NotQ hpA.1
      · exact hp1Out.1 hpX
    · intro x hxA
      exact hp1AntiQ x hxA.1
  have hbalY : SPGT.Balanced G ({x : V | x ∈ Q} \ {q}) Y := by
    refine _root_.PaperLib.PerfectGraph.Statements.S02.SPGT.thm_2_6 G hBerge
      ({x : V | x ∈ Q} \ {q}) Y
      (Set.disjoint_left.mpr (fun x hxA hxY => (hQout x hxA.1).2 hxY)) p₁ ?_ hp₁Y ?_
    · rintro (hpA | hpY)
      · exact hp1NotQ hpA.1
      · exact hp1Out.2 hpY
    · intro x hxA
      exact hp1AntiQ x hxA.1
  have hQodd : Odd (pathLength Q) := by
    by_contra hnot
    have hQeven : Even (pathLength Q) := Nat.not_odd_iff_even.mp hnot
    have h29 := _root_.PaperLib.PerfectGraph.Statements.S02.SPGT.thm_2_9 G hBerge X Y hXY hXne hYne
      hXanti hYanti hcompl Q v q hQ.1
      (fun x hx hxy => by
        rcases hxy with hxX | hxY
        · exact (hQout x hx).1 hxX
        · exact (hQout x hx).2 hxY)
      hQeven (by omega) hQ.2.1 hQ.2.2 hQX hQY
    rcases h29.2 with hn | hn
    · exact hn hbalX
    · exact hn hbalY
  let A : List V := L ++ Q
  have hLQdisj : ∀ x ∈ L, x ∉ Q := by
    intro x hxL hxQ
    obtain ⟨s, hs, hsh, heqs⟩ := (hLmem x).mp hxL
    rcases eq_or_ne x v with heq | hxv
    · exact hvP (by rw [← heq, ← heqs]; exact List.getElem_mem hs)
    · obtain ⟨t, ht, hit, -, heqt⟩ := hQsub x hxQ hxv
      have : s = t := hnd.getElem_inj_iff.mp (heqs.trans heqt.symm)
      omega
  have hLQCross : ∀ x ∈ L, ∀ y ∈ Q,
      (G.Adj x y ↔ (x = P[h]'hh ∧ y = v)) := by
    intro x hxL y hyQ
    obtain ⟨s, hs, hsh, rfl⟩ := (hLmem x).mp hxL
    constructor
    · intro hadj
      rcases eq_or_ne y v with rfl | hyv
      · have hhs := (hext s hs (Nat.zero_le _) ⟨hs, hadj.symm⟩).1
        have heq : s = h := by omega
        exact ⟨depIndex P heq hs hh, rfl⟩
      · obtain ⟨t, ht, hit, -, rfl⟩ := hQsub y hyQ hyv
        have hidx := (PathBasics.path_adj_iff hP hs ht).mp hadj
        omega
    · rintro ⟨heq, rfl⟩
      have hsEq : s = h := hnd.getElem_inj_iff.mp heq
      subst s
      exact hvh.symm
  have hAfrom : IsPathFrom G A p₁ q := by
    simpa [A] using PathGlue.glue_path hLfrom hQ hLQdisj hLQCross
  have hAmem : ∀ x : V, x ∈ A ↔ x ∈ L ∨ x ∈ Q := by
    intro x
    simp [A]
  have hAlen : pathLength A = h + 1 + pathLength Q := by
    rw [PathBasics.pathLength_eq, PathBasics.pathLength_eq]
    simp [A, L]
    omega
  have hAout : ∀ x ∈ A, x ∉ X ∧ x ∉ Y := by
    intro x hx
    rcases (hAmem x).mp hx with hxL | hxQ
    · obtain ⟨t, ht, -, rfl⟩ := (hLmem x).mp hxL
      exact ⟨fun h => houtU _ (List.getElem_mem ht) (Or.inl h),
        fun h => houtU _ (List.getElem_mem ht) (Or.inr h)⟩
    · exact hQout x hxQ
  have hAY : ∀ x ∈ A, VertexComplete G x Y ↔ (x = p₁ ∨ x = q) := by
    intro x hx
    rcases (hAmem x).mp hx with hxL | hxQ
    · obtain ⟨t, ht, hth, rfl⟩ := (hLmem x).mp hxL
      constructor
      · intro htY
        by_cases ht0 : t = 0
        · left
          exact (depIndex P ht0 ht h0lt).trans hp0
        · exact absurd htY (hnoLeftY t ht (by omega) hth)
      · rintro (hp | hq)
        · rw [← hp0] at hp
          have ht0 : t = 0 := hnd.getElem_inj_iff.mp hp
          subst t
          simpa [hp0] using hp₁Y
        · exfalso
          have : P[t]'ht ∈ Q := by rw [hq]; exact hqQ
          exact hLQdisj _ hxL this
    · constructor
      · intro hxY
        exact Or.inr ((hQY x hxQ).mp hxY)
      · rintro (hp | hq)
        · exfalso
          exact hp1NotQ (by rw [← hp]; exact hxQ)
        · exact (hQY x hxQ).mpr hq
  have hAodd : Odd (pathLength A) := by
    obtain ⟨mh, hmh⟩ := hhodd
    obtain ⟨mq, hmq⟩ := hQodd
    rw [hAlen]
    exact ⟨mh + mq + 1, by omega⟩
  have hnoAYedge : ¬ ∃ u ∈ A, ∃ w ∈ A, EdgeComplete G Y u w := by
    rintro ⟨u, hu, w, hw, huw, huY, hwY⟩
    rcases (hAY u hu).mp huY with rfl | rfl <;>
      rcases (hAY w hw).mp hwY with rfl | rfl
    · exact G.irrefl huw
    · exact pathFrom_ends_not_adj hAfrom (by rw [hAlen]; omega) huw
    · exact pathFrom_ends_not_adj hAfrom (by rw [hAlen]; omega) huw.symm
    · exact G.irrefl huw
  have h136A := _root_.PaperLib.PerfectGraph.Statements.S13.SPGT.thm_13_6 G hG.1.1 A p₁ q
    hAfrom hAodd Y (fun y hy hmem => (hAout y hmem).2 hy) hYanti hp₁Y hqY
  have hAthree : pathLength A = 3 := by
    rcases h136A with hedge | hthree
    · exact absurd hedge hnoAYedge
    · exact hthree.1
  have hh1 : h = 1 := by
    rw [hAlen] at hAthree
    obtain ⟨mh, hmh⟩ := hhodd
    obtain ⟨mq, hmq⟩ := hQodd
    omega
  have hQone : pathLength Q = 1 := by rw [hAlen, hh1] at hAthree; omega
  have hvqAdj : G.Adj v q := PathBasics.isPathFrom_ends_adj_of_length_one hQ hQone
  have hLeq : L = [p₁, P[1]'(by omega)] := by
    have hLone : pathLength L = 1 := by
      rw [PathBasics.pathLength_eq]
      simp [L, hh1, show 2 ≤ P.length by omega]
    have he := eq_pair_of_pathLength_one hLfrom hLone
    have hidx : P[h]'hh = P[1]'(by omega) := depIndex P hh1 hh (by omega)
    simpa [hidx] using he
  have hQeq : Q = [v,q] := eq_pair_of_pathLength_one hQ hQone
  have hAeq : A = [p₁, P[1]'(by omega), v, q] := by
    simp [A, hLeq, hQeq]
  have hcoverY : ∀ z : V, VertexComplete G z Y →
      G.Adj z v ∨ G.Adj z (P[1]'(by omega)) := by
    intro z hzY
    obtain ⟨w, hw, hzw⟩ :=
      _root_.PaperLib.PerfectGraph.Statements.S02.SPGT.thm_2_2 G hBerge Y hYanti A p₁ q hAfrom
        (fun y hy hmem => (hAout y hy).2 hmem) hAodd hp₁Y hqY hnoAYedge z hzY
    rw [hAeq] at hw
    have hw' : w = P[1]'(by omega) ∨ w = v := by simpa [SPGT.interior] using hw
    rcases hw' with rfl | rfl
    · exact Or.inr hzw
    · exact Or.inl hzw
  have hYadj : ∀ (t : ℕ) (ht : t < P.length), VertexComplete G (P[t]'ht) Y →
      t ≠ 0 → t ≠ 2 → G.Adj v (P[t]'ht) := by
    intro t ht htY ht0 ht2
    rcases hcoverY _ htY with hadj | hadj
    · exact hadj.symm
    · have hidx := (PathBasics.path_adj_iff hP ht (show 1 < P.length by omega)).mp hadj
      omega
  have hvi : ¬ G.Adj v (P[i]'hi) :=
    xcomplete_not_adj_first_y G hG X Y P p₁ pₙ v hopt hhead hlast hvXY hvP hvY hvX hv0
      i j hi hj h1i hYi hYj hminmax hYadj
  have hv1 : G.Adj v (P[1]'(by omega)) := by simpa [hh1] using hvh
  exact xcomplete_contradiction_from_i2 G hG X Y P p₁ pₙ v hopt hhead hlast hvXY hvP hvY hvX hv0
    i j hi hj h1i hYi tQ htQ hitQ htQj hvtQ (by omega) hv1 hvi hYadj

end PaperLib.PerfectGraph.Thm185Singleton
end

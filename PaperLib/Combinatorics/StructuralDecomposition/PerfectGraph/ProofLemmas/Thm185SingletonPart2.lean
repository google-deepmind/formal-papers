/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.Thm185SingletonPart1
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
Part 2 of the 4 files that make up the module
`PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.Thm185Singleton`,
which is split to keep each file short. It continues
`PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.Thm185SingletonPart1`.
-/

@[expose] public section
namespace PaperLib.PerfectGraph.Thm185Singleton
open PaperLib.PerfectGraph.Types.Core PaperLib.PerfectGraph.Types.Core.SPGT
open PaperLib.PerfectGraph.Types.Pseudowheels PaperLib.PerfectGraph.Types.Pseudowheels.SPGT
open PaperLib.PerfectGraph.Types.Classes PaperLib.PerfectGraph.Types.Classes.SPGT
open PaperLib.PerfectGraph.ProofLemmas
variable {V : Type*} [Fintype V] [DecidableEq V]

omit [DecidableEq V] [Fintype V] in
theorem nonX_nonadj_absurd [Finite V] (G : SimpleGraph V) (hG : InF7 G) (X Y : Set V)
    (P : List V) (p₁ pₙ v : V) (hopt : OptimalPseudowheel G X Y P)
    (hhead : P.head? = some p₁) (hlast : P.getLast? = some pₙ)
    (hvXY : v ∉ X ∪ Y) (hvP : v ∉ P) (hvY : ¬ VertexComplete G v Y)
    (hvX : ¬ VertexComplete G v X) (hv0 : ¬ G.Adj v p₁)
    (hbad : ¬ VertexGood G X Y P p₁ pₙ v)
    (i j : ℕ) (hi : i < P.length) (hj : j < P.length) (h1i : 1 ≤ i)
    (hij : i ≤ j) (hYi : VertexComplete G (P[i]'hi) Y)
    (hYj : VertexComplete G (P[j]'hj) Y)
    (hminmax : ∀ (t : ℕ) (ht : t < P.length), 1 ≤ t →
      VertexComplete G (P[t]'ht) Y → i ≤ t ∧ t ≤ j)
    (Q : List V) (q : V) (hQ : IsPathFrom G Q v q)
    (hQY : ∀ w ∈ Q, VertexComplete G w Y ↔ w = q)
    (hQsub : ∀ w ∈ Q, w ≠ v → ∃ (t : ℕ) (ht : t < P.length),
      i < t ∧ t < j ∧ (P[t]'ht) = w) : False := by
  have := Fintype.ofFinite V
  classical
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
  have hQpos : 0 < Q.length := PathBasics.path_length_pos hQ.1
  have hqQ : q ∈ Q := PathBasics.getLast_mem hQ.2.2
  have hqY : VertexComplete G q Y := (hQY q hqQ).mpr rfl
  have hvq : v ≠ q := by
    intro he
    exact hvY (he ▸ hqY)
  have hQlen1 : 1 ≤ pathLength Q := by
    rw [PathBasics.pathLength_eq]
    by_contra hc
    have hlen : Q.length = 1 := by omega
    have heq : v = q := by
      obtain ⟨x, hx⟩ := List.length_eq_one_iff.mp hlen
      rw [hx] at hQ
      simpa using hQ.2.1.symm.trans hQ.2.2
    exact hvq heq
  have hexNbr : ∃ t, t < P.length ∧ 0 ≤ t ∧
      (∃ ht : t < P.length, G.Adj v (P[t]'ht)) := by
    have hQ1 : 1 < Q.length := by rw [PathBasics.pathLength_eq] at hQlen1; omega
    have hadj := PathBasics.path_adj_succ hQ.1 (i := 0) hQ1
    have hQ0 : Q[0]'(by omega) = v :=
      PathBasics.getElem_zero_of_head? hQ.2.1 (by omega)
    have hmem : Q[1]'hQ1 ∈ Q := List.getElem_mem hQ1
    obtain ⟨t, ht, hit, htj, heq⟩ := hQsub _ hmem (by
      intro he
      have hndQ := PathBasics.path_nodup hQ.1
      have := hndQ.getElem_inj_iff.mp (he.trans hQ0.symm)
      omega)
    refine ⟨t, ht, Nat.zero_le _, ht, ?_⟩
    rw [hQ0, ← heq] at hadj
    exact hadj
  obtain ⟨h, k, hh, hk, -, hhk, hvhEx, hvkEx, hext⟩ :=
    Thm185Helpers.exists_minmax_index P.length 0
      (fun t => ∃ ht : t < P.length, G.Adj v (P[t]'ht)) hexNbr
  have hvh : G.Adj v (P[h]'hh) := by simpa only using hvhEx.choose_spec
  have hvk : G.Adj v (P[k]'hk) := by simpa only using hvkEx.choose_spec
  have hhpos : 0 < h := by
    by_contra hc
    have hh0 : h = 0 := by omega
    apply hv0
    rw [← hp0]
    simpa [hh0] using hvh
  have hgap : h + 2 ≤ k := by
    by_contra hc
    apply hbad
    exact Thm185Helpers.subpath_window G X Y P hP p₁ pₙ hhead hlast v h k hhk hk
      (fun t ht hadj => hext t ht (Nat.zero_le _) ⟨ht, hadj⟩)
      (by intro t ht hht htk; omega)
      (fun hvc => absurd hvc hvX)
  let L : List V := P.take (h + 1)
  let R : List V := P.drop k
  have hLfrom : IsPathFrom G L p₁ (P[h]'hh) := by
    have hs := PathBasics.isPathFrom_slice hP (show 0 < h by omega) hh
    rw [hp0] at hs
    simpa [L] using hs
  have hRfrom : IsPathFrom G R (P[k]'hk) pₙ := by
    have hs := isPathFrom_slice_le hP (show k ≤ P.length - 1 by omega) hnlt
    rw [hpn] at hs
    have hc : P.length - 1 - k + 1 = P.length - k := by omega
    rw [hc] at hs
    have htake : (P.drop k).take (P.length - k) = P.drop k := by
      rw [← List.length_drop]
      exact List.take_length
    rw [htake] at hs
    simpa [R] using hs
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
  have hRmem : ∀ x : V, x ∈ R ↔ ∃ (t : ℕ) (ht : t < P.length),
      k ≤ t ∧ P[t]'ht = x := by
    intro x
    constructor
    · intro hx
      obtain ⟨r, hr, heq⟩ := List.getElem_of_mem hx
      have ht : k + r < P.length := by dsimp [R] at hr; simp only [List.length_drop] at hr; omega
      exact ⟨k + r, ht, by omega, by simpa [R] using heq⟩
    · rintro ⟨t, ht, hkt, rfl⟩
      have hr : t - k < R.length := by simp [R]; omega
      have he : R[t - k]'hr = P[t]'ht := by
        simp only [R, List.getElem_drop]
        exact depIndex P (by omega) (by omega) ht
      rw [← he]
      exact List.getElem_mem hr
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
  have hLVRdisj : ∀ x ∈ LV, x ∉ R := by
    intro x hxLV hxR
    rcases (hLVmem x).mp hxLV with hxL | rfl
    · obtain ⟨s, hs, hsh, hseq⟩ := (hLmem x).mp hxL
      obtain ⟨t, ht, hkt, hteq⟩ := (hRmem x).mp hxR
      have he : P[s]'hs = P[t]'ht := hseq.trans hteq.symm
      have : s = t := hnd.getElem_inj_iff.mp he
      omega
    · obtain ⟨t, ht, -, heq⟩ := (hRmem _).mp hxR
      exact hvP (by rw [← heq]; exact List.getElem_mem ht)
  have hLVRCross : ∀ x ∈ LV, ∀ y ∈ R,
      (G.Adj x y ↔ (x = v ∧ y = P[k]'hk)) := by
    intro x hx y hy
    obtain ⟨t, ht, hkt, rfl⟩ := (hRmem y).mp hy
    constructor
    · intro hadj
      rcases (hLVmem x).mp hx with hxL | rfl
      · obtain ⟨s, hs, hsh, rfl⟩ := (hLmem x).mp hxL
        have hidx := (PathBasics.path_adj_iff hP hs ht).mp hadj
        omega
      · have htk := (hext t ht (Nat.zero_le _) ⟨ht, hadj⟩).2
        have hteq : t = k := by omega
        exact ⟨rfl, depIndex P hteq ht hk⟩
    · rintro ⟨rfl, heq⟩
      have hteq : t = k := hnd.getElem_inj_iff.mp heq
      subst t
      exact hvk
  let P' : List V := LV ++ R
  have hP'from : IsPathFrom G P' p₁ pₙ := by
    simpa [P'] using PathGlue.glue_path hLVfrom hRfrom hLVRdisj hLVRCross
  have hP'mem : ∀ x : V, x ∈ P' ↔ x ∈ L ∨ x = v ∨ x ∈ R := by
    intro x
    simp [P', LV]
  have hP'len : P'.length = h + 2 + (P.length - k) := by
    simp [P', LV, L, R]
    omega
  by_cases houterY : ∃ (t : ℕ) (ht : t < P.length),
      ((1 ≤ t ∧ t ≤ h) ∨ k ≤ t) ∧ VertexComplete G (P[t]'ht) Y
  · obtain ⟨tY, htY, htRange, htYC⟩ := houterY
    have hP'5 : 5 ≤ P'.length := by
      rw [hP'len]
      rcases htRange with ⟨ht1, hth⟩ | hkt
      · have htne1 : tY ≠ 1 := by
          intro he
          subst tY
          exact hP1Y (by omega) htYC
        omega
      · have htneLast : tY ≠ P.length - 1 := by
          intro he
          apply hpₙY
          rw [← hpn]
          simpa [he] using htYC
        omega
    have hP'out : ∀ x ∈ P', x ∉ X ∧ x ∉ Y := by
      intro x hx
      rcases (hP'mem x).mp hx with hxL | rfl | hxR
      · obtain ⟨t, ht, -, rfl⟩ := (hLmem x).mp hxL
        exact ⟨fun h => houtU _ (List.getElem_mem ht) (Or.inl h),
          fun h => houtU _ (List.getElem_mem ht) (Or.inr h)⟩
      · exact ⟨fun h => hvXY (Or.inl h), fun h => hvXY (Or.inr h)⟩
      · obtain ⟨t, ht, -, rfl⟩ := (hRmem x).mp hxR
        exact ⟨fun h => houtU _ (List.getElem_mem ht) (Or.inl h),
          fun h => houtU _ (List.getElem_mem ht) (Or.inr h)⟩
    have hP'X : ∀ x ∈ P', VertexComplete G x X ↔ (x = p₁ ∨ x = pₙ) := by
      intro x hx
      rcases (hP'mem x).mp hx with hxL | rfl | hxR
      · obtain ⟨t, ht, hth, rfl⟩ := (hLmem x).mp hxL
        constructor
        · intro hc
          rcases (hXuniq _ (List.getElem_mem ht)).mp hc with hp | hn
          · exact Or.inl hp
          · exfalso
            rw [← hpn] at hn
            have := hnd.getElem_inj_iff.mp hn
            omega
        · rintro (hp | hn)
          · exact (hXuniq _ (List.getElem_mem ht)).mpr (Or.inl hp)
          · exfalso
            rw [← hpn] at hn
            have := hnd.getElem_inj_iff.mp hn
            omega
      · constructor
        · exact fun hc => absurd hc hvX
        · rintro (hp | hn)
          · exact absurd (by rw [hp]; exact PathBasics.head_mem hhead) hvP
          · exact absurd (by rw [hn]; exact PathBasics.getLast_mem hlast) hvP
      · obtain ⟨t, ht, hkt, rfl⟩ := (hRmem x).mp hxR
        constructor
        · intro hc
          rcases (hXuniq _ (List.getElem_mem ht)).mp hc with hp | hn
          · exfalso
            rw [← hp0] at hp
            have := hnd.getElem_inj_iff.mp hp
            omega
          · exact Or.inr hn
        · rintro (hp | hn)
          · exfalso
            rw [← hp0] at hp
            have := hnd.getElem_inj_iff.mp hp
            omega
          · exact (hXuniq _ (List.getElem_mem ht)).mpr (Or.inr hn)
    have hP'1lt : 1 < P'.length := by omega
    have hP'1 : P'[1]'hP'1lt = P[1]'(by omega) := by
      have h1L : 1 < L.length := by simp [L]; omega
      have h1LV : 1 < LV.length := by simp [LV]; omega
      change (LV ++ R)[1]'_ = P[1]'_
      rw [List.getElem_append_left h1LV]
      change (L ++ [v])[1]'_ = P[1]'_
      rw [List.getElem_append_left h1L]
      simp [L]
    have hP'tail : P'.tail.head? = some (P[1]'(by omega)) := by
      rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by simp; omega)]
      simp [hP'1]
    have htMem : P[tY]'htY ∈ P' := by
      rcases htRange with ⟨-, hth⟩ | hkt
      · exact (hP'mem _).mpr (Or.inl ((hLmem _).mpr ⟨tY, htY, hth, rfl⟩))
      · exact (hP'mem _).mpr (Or.inr (Or.inr ((hRmem _).mpr ⟨tY, htY, hkt, rfl⟩)))
    have htNe : P[tY]'htY ≠ p₁ := by
      rw [← hp0]
      exact PathBasics.path_ne_of_ne_index hP htY h0lt (by
        rcases htRange with ⟨ht1, -⟩ | hkt <;> omega)
    have hP'pw : IsPseudowheel G X Y P' :=
      PseudowheelBuilder.isPseudowheel_mk hXY hXne hYne hXanti hYanti hcompl hP'from
        hP'tail hP'out hP'5 hP'X hp₁Y ⟨P[tY]'htY, htMem, htNe, htYC⟩
        (hP1Y (by omega)) hpₙY
    have hsubset : {x : V | x ∈ P' ∧ VertexComplete G x Y} ⊆
        {x : V | x ∈ P ∧ VertexComplete G x Y} := by
      rintro x ⟨hx, hxY⟩
      refine ⟨?_, hxY⟩
      rcases (hP'mem x).mp hx with hxL | rfl | hxR
      · obtain ⟨t, ht, -, rfl⟩ := (hLmem x).mp hxL
        exact List.getElem_mem ht
      · exact absurd hxY hvY
      · obtain ⟨t, ht, -, rfl⟩ := (hRmem x).mp hxR
        exact List.getElem_mem ht
    have hnoGapY : ∀ (s : ℕ) (hs : s < P.length), h < s → s < k →
        ¬ VertexComplete G (P[s]'hs) Y := by
      intro s hs hhs hsk hsY
      have hsNot : P[s]'hs ∉ {x : V | x ∈ P' ∧ VertexComplete G x Y} := by
        rintro ⟨hsMem, -⟩
        rcases (hP'mem _).mp hsMem with hsL | hsv | hsR
        · obtain ⟨r, hr, hrh, heq⟩ := (hLmem _).mp hsL
          have : r = s := hnd.getElem_inj_iff.mp heq
          omega
        · exact hvP (by rw [← hsv]; exact List.getElem_mem hs)
        · obtain ⟨r, hr, hkr, heq⟩ := (hRmem _).mp hsR
          have : r = s := hnd.getElem_inj_iff.mp heq
          omega
      apply hopt.2.1
      exact ⟨X, Y, P', hP'pw,
        Set.ncard_lt_ncard
          ((Set.ssubset_iff_of_subset hsubset).mpr
            ⟨P[s]'hs, ⟨List.getElem_mem hs, hsY⟩, hsNot⟩)
          (Set.toFinite _)⟩
    apply hbad
    exact Thm185Helpers.subpath_window G X Y P hP p₁ pₙ hhead hlast v h k hhk hk
      (fun t ht hadj => hext t ht (Nat.zero_le _) ⟨ht, hadj⟩)
      hnoGapY (fun hvc => absurd hvc hvX)
  · push Not at houterY
    have hhi : h < i := by
      by_contra hc
      exact houterY i hi (Or.inl ⟨h1i, by omega⟩) hYi
    have hjk : j < k := by
      by_contra hc
      exact houterY j hj (Or.inr (by omega)) hYj
    let RQ : List V := Q.reverse ++ R
    have hQRdisj : ∀ x ∈ Q.reverse, x ∉ R := by
      intro x hxQ hxR
      have hxQ' : x ∈ Q := List.mem_reverse.mp hxQ
      rcases eq_or_ne x v with rfl | hxv
      · obtain ⟨t, ht, -, heq⟩ := (hRmem _).mp hxR
        exact hvP (by rw [← heq]; exact List.getElem_mem ht)
      · obtain ⟨s, hs, his, hsj, heqs⟩ := hQsub x hxQ' hxv
        obtain ⟨t, ht, hkt, heqt⟩ := (hRmem x).mp hxR
        have : s = t := hnd.getElem_inj_iff.mp (heqs.trans heqt.symm)
        omega
    have hQRCross : ∀ x ∈ Q.reverse, ∀ y ∈ R,
        (G.Adj x y ↔ (x = v ∧ y = P[k]'hk)) := by
      intro x hxQ y hyR
      have hxQ' : x ∈ Q := List.mem_reverse.mp hxQ
      obtain ⟨t, ht, hkt, rfl⟩ := (hRmem y).mp hyR
      constructor
      · intro hadj
        rcases eq_or_ne x v with rfl | hxv
        · have htk := (hext t ht (Nat.zero_le _) ⟨ht, hadj⟩).2
          have heq : t = k := by omega
          exact ⟨rfl, depIndex P heq ht hk⟩
        · obtain ⟨s, hs, his, hsj, rfl⟩ := hQsub x hxQ' hxv
          have hidx := (PathBasics.path_adj_iff hP hs ht).mp hadj
          omega
      · rintro ⟨rfl, heq⟩
        have heq' : t = k := hnd.getElem_inj_iff.mp heq
        subst t
        exact hvk
    have hRQfrom : IsPathFrom G RQ q pₙ := by
      simpa [RQ] using PathGlue.glue_path (PathBasics.isPathFrom_reverse hQ) hRfrom
        hQRdisj hQRCross
    have hRQmem : ∀ x : V, x ∈ RQ ↔ x ∈ Q ∨ x ∈ R := by
      intro x
      simp [RQ]
    have hRQlen : pathLength RQ = pathLength Q + (P.length - k) := by
      rw [PathBasics.pathLength_eq, PathBasics.pathLength_eq]
      simp [RQ, R]
      omega
    have hRQout : ∀ x ∈ RQ, x ∉ X ∧ x ∉ Y := by
      intro x hx
      rcases (hRQmem x).mp hx with hxQ | hxR
      · rcases eq_or_ne x v with rfl | hxv
        · exact ⟨fun h => hvXY (Or.inl h), fun h => hvXY (Or.inr h)⟩
        · obtain ⟨t, ht, -, -, rfl⟩ := hQsub x hxQ hxv
          exact ⟨fun h => houtU _ (List.getElem_mem ht) (Or.inl h),
            fun h => houtU _ (List.getElem_mem ht) (Or.inr h)⟩
      · obtain ⟨t, ht, -, rfl⟩ := (hRmem x).mp hxR
        exact ⟨fun h => houtU _ (List.getElem_mem ht) (Or.inl h),
          fun h => houtU _ (List.getElem_mem ht) (Or.inr h)⟩
    have hRQY : ∀ x ∈ RQ, VertexComplete G x Y ↔ x = q := by
      intro x hx
      rcases (hRQmem x).mp hx with hxQ | hxR
      · exact hQY x hxQ
      · obtain ⟨t, ht, hkt, rfl⟩ := (hRmem x).mp hxR
        constructor
        · intro htY
          have htj := (hminmax t ht (by omega) htY).2
          omega
        · intro heq
          exfalso
          have hqR : q ∈ R := by rw [← heq]; exact hxR
          have hqQ : q ∈ Q := PathBasics.getLast_mem hQ.2.2
          have hqne : q ≠ v := hvq.symm
          obtain ⟨s, hs, -, hsj, heqs⟩ := hQsub q hqQ hqne
          obtain ⟨r, hr, hkr, heqr⟩ := (hRmem q).mp hqR
          have : s = r := hnd.getElem_inj_iff.mp (heqs.trans heqr.symm)
          omega
    have hRQX : ∀ x ∈ RQ, VertexComplete G x X ↔ x = pₙ := by
      intro x hx
      rcases (hRQmem x).mp hx with hxQ | hxR
      · constructor
        · intro hxX
          rcases eq_or_ne x v with rfl | hxv
          · exact absurd hxX hvX
          · obtain ⟨t, ht, hit, htj, rfl⟩ := hQsub x hxQ hxv
            rcases (hXuniq _ (List.getElem_mem ht)).mp hxX with hp | hn
            · rw [← hp0] at hp
              have := hnd.getElem_inj_iff.mp hp
              omega
            · exact hn
        · intro heq
          rcases eq_or_ne x v with rfl | hxv
          · exfalso
            apply hvP
            rw [heq]
            exact PathBasics.getLast_mem hlast
          · obtain ⟨t, ht, -, htj, heqt⟩ := hQsub x hxQ hxv
            rw [heq, ← hpn] at heqt
            have := hnd.getElem_inj_iff.mp heqt
            omega
      · obtain ⟨t, ht, hkt, rfl⟩ := (hRmem x).mp hxR
        constructor
        · intro hxX
          rcases (hXuniq _ (List.getElem_mem ht)).mp hxX with hp | hn
          · rw [← hp0] at hp
            have := hnd.getElem_inj_iff.mp hp
            omega
          · exact hn
        · intro hn
          exact (hXuniq _ (List.getElem_mem ht)).mpr (Or.inr hn)
    have hp1NotRQ : p₁ ∉ RQ := by
      intro hpRQ
      rcases (hRQmem p₁).mp hpRQ with hpQ | hpR
      · rcases eq_or_ne p₁ v with heq | hne
        · exact hvP (by rw [← heq]; exact PathBasics.head_mem hhead)
        · obtain ⟨t, ht, hit, -, heqt⟩ := hQsub p₁ hpQ hne
          rw [← hp0] at heqt
          have := hnd.getElem_inj_iff.mp heqt
          omega
      · obtain ⟨t, ht, hkt, heqt⟩ := (hRmem p₁).mp hpR
        rw [← hp0] at heqt
        have := hnd.getElem_inj_iff.mp heqt
        omega
    have hp1AntiRQ : ∀ x ∈ RQ, ¬ G.Adj p₁ x := by
      intro x hx
      rcases (hRQmem x).mp hx with hxQ | hxR
      · rcases eq_or_ne x v with rfl | hxv
        · exact fun h => hv0 h.symm
        · obtain ⟨t, ht, hit, -, rfl⟩ := hQsub x hxQ hxv
          rw [← hp0]
          exact PathBasics.path_not_adj_of_gap hP h0lt ht (by omega) (by omega)
      · obtain ⟨t, ht, hkt, rfl⟩ := (hRmem x).mp hxR
        rw [← hp0]
        exact PathBasics.path_not_adj_of_gap hP h0lt ht (by omega) (by omega)
    have hp1X : VertexComplete G p₁ X :=
      (hXuniq p₁ (PathBasics.head_mem hhead)).mpr (Or.inl rfl)
    have hp1Out : p₁ ∉ X ∧ p₁ ∉ Y := by
      exact ⟨fun h => houtU p₁ (PathBasics.head_mem hhead) (Or.inl h),
        fun h => houtU p₁ (PathBasics.head_mem hhead) (Or.inr h)⟩
    have hbalY : SPGT.Balanced G ({x : V | x ∈ RQ} \ {q}) Y := by
      refine _root_.PaperLib.PerfectGraph.Statements.S02.SPGT.thm_2_6 G hBerge
        ({x : V | x ∈ RQ} \ {q}) Y
        (Set.disjoint_left.mpr (fun x hxA hxY => (hRQout x hxA.1).2 hxY)) p₁ ?_ hp₁Y ?_
      · intro hp
        rcases hp with hpA | hpY
        · exact hp1NotRQ hpA.1
        · exact hp1Out.2 hpY
      · intro x hxA
        exact hp1AntiRQ x hxA.1
    have hbalX : SPGT.Balanced G ({x : V | x ∈ RQ} \ {pₙ}) X := by
      refine _root_.PaperLib.PerfectGraph.Statements.S02.SPGT.thm_2_6 G hBerge
        ({x : V | x ∈ RQ} \ {pₙ}) X
        (Set.disjoint_left.mpr (fun x hxA hxX => (hRQout x hxA.1).1 hxX)) p₁ ?_ hp1X ?_
      · intro hp
        rcases hp with hpA | hpX
        · exact hp1NotRQ hpA.1
        · exact hp1Out.1 hpX
      · intro x hxA
        exact hp1AntiRQ x hxA.1
    have hRQodd : Odd (pathLength RQ) := by
      by_contra hnot
      have hEven : Even (pathLength RQ) := Nat.not_odd_iff_even.mp hnot
      have hpos : 0 < pathLength RQ := by
        rw [hRQlen]
        omega
      have h29 := _root_.PaperLib.PerfectGraph.Statements.S02.SPGT.thm_2_9 G hBerge Y X hXY.symm
          hYne hXne
        hYanti hXanti (fun y hy x hx => (hcompl x hx y hy).symm) RQ q pₙ hRQfrom.1
        (fun x hx hxy => by
          rcases hxy with hxY | hxX
          · exact (hRQout x hx).2 hxY
          · exact (hRQout x hx).1 hxX)
        hEven hpos hRQfrom.2.1 hRQfrom.2.2 hRQY hRQX
      rcases h29.2 with hn | hn
      · exact hn hbalY
      · exact hn hbalX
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
      · rcases eq_or_ne x v with rfl | hxv
        · exact ⟨fun h => hvXY (Or.inl h), fun h => hvXY (Or.inr h)⟩
        · obtain ⟨t, ht, -, -, rfl⟩ := hQsub x hxQ hxv
          exact ⟨fun h => houtU _ (List.getElem_mem ht) (Or.inl h),
            fun h => houtU _ (List.getElem_mem ht) (Or.inr h)⟩
    have hAY : ∀ x ∈ A, VertexComplete G x Y ↔ (x = p₁ ∨ x = q) := by
      intro x hx
      rcases (hAmem x).mp hx with hxL | hxQ
      · obtain ⟨t, ht, hth, rfl⟩ := (hLmem x).mp hxL
        constructor
        · intro htY
          by_cases ht0 : t = 0
          · left
            exact (depIndex P ht0 ht h0lt).trans hp0
          · have hit := (hminmax t ht (by omega) htY).1
            omega
        · rintro (hp | hq)
          · rw [← hp0] at hp
            have ht0 : t = 0 := hnd.getElem_inj_iff.mp hp
            subst t
            simpa [hp0] using hp₁Y
          · exfalso
            have hqQ' : q ∈ Q := PathBasics.getLast_mem hQ.2.2
            have hqv : q ≠ v := hvq.symm
            obtain ⟨r, hr, hir, -, heqr⟩ := hQsub q hqQ' hqv
            have : t = r := hnd.getElem_inj_iff.mp (hq.trans heqr.symm)
            omega
      · constructor
        · intro hxY
          exact Or.inr ((hQY x hxQ).mp hxY)
        · rintro (hp | hq)
          · exfalso
            have hpneV : p₁ ≠ v := by
              intro he
              exact hvP (by rw [← he]; exact PathBasics.head_mem hhead)
            obtain ⟨t, ht, hit, -, heqt⟩ := hQsub p₁ (by simpa [hp] using hxQ) hpneV
            rw [← hp0] at heqt
            have := hnd.getElem_inj_iff.mp heqt
            omega
          · exact (hQY x hxQ).mpr hq
    have hBout : ∀ x ∈ P', x ∉ X ∧ x ∉ Y := by
      intro x hx
      rcases (hP'mem x).mp hx with hxL | rfl | hxR
      · obtain ⟨t, ht, -, rfl⟩ := (hLmem x).mp hxL
        exact ⟨fun h => houtU _ (List.getElem_mem ht) (Or.inl h),
          fun h => houtU _ (List.getElem_mem ht) (Or.inr h)⟩
      · exact ⟨fun h => hvXY (Or.inl h), fun h => hvXY (Or.inr h)⟩
      · obtain ⟨t, ht, -, rfl⟩ := (hRmem x).mp hxR
        exact ⟨fun h => houtU _ (List.getElem_mem ht) (Or.inl h),
          fun h => houtU _ (List.getElem_mem ht) (Or.inr h)⟩
    have hBX : ∀ x ∈ P', VertexComplete G x X ↔ (x = p₁ ∨ x = pₙ) := by
      intro x hx
      rcases (hP'mem x).mp hx with hxL | rfl | hxR
      · obtain ⟨t, ht, hth, rfl⟩ := (hLmem x).mp hxL
        constructor
        · intro hc
          rcases (hXuniq _ (List.getElem_mem ht)).mp hc with hp | hn
          · exact Or.inl hp
          · rw [← hpn] at hn
            have := hnd.getElem_inj_iff.mp hn
            omega
        · rintro (hp | hn)
          · exact (hXuniq _ (List.getElem_mem ht)).mpr (Or.inl hp)
          · rw [← hpn] at hn
            have := hnd.getElem_inj_iff.mp hn
            omega
      · constructor
        · exact fun hc => absurd hc hvX
        · rintro (hp | hn)
          · exact absurd (by rw [hp]; exact PathBasics.head_mem hhead) hvP
          · exact absurd (by rw [hn]; exact PathBasics.getLast_mem hlast) hvP
      · obtain ⟨t, ht, hkt, rfl⟩ := (hRmem x).mp hxR
        constructor
        · intro hc
          rcases (hXuniq _ (List.getElem_mem ht)).mp hc with hp | hn
          · rw [← hp0] at hp
            have := hnd.getElem_inj_iff.mp hp
            omega
          · exact Or.inr hn
        · rintro (hp | hn)
          · rw [← hp0] at hp
            have := hnd.getElem_inj_iff.mp hp
            omega
          · exact (hXuniq _ (List.getElem_mem ht)).mpr (Or.inr hn)
    have hBlen : pathLength P' = h + 1 + (P.length - k) := by
      rw [PathBasics.pathLength_eq, hP'len]
      omega
    have hoddPaths : Odd (pathLength A) ∨ Odd (pathLength P') := by
      by_cases hAo : Odd (pathLength A)
      · exact Or.inl hAo
      · right
        rw [Nat.not_odd_iff_even, Nat.even_iff] at hAo
        rw [Nat.odd_iff] at hRQodd ⊢
        rw [hAlen] at hAo
        rw [hRQlen] at hRQodd
        rw [hBlen]
        omega
    have hp1ne : P[1]'(by omega) ≠ p₁ := by
      rw [← hp0]
      exact PathBasics.path_ne_of_ne_index hP (by omega) h0lt (by omega)
    have hp1nePn : P[1]'(by omega) ≠ pₙ := by
      rw [← hpn]
      exact PathBasics.path_ne_of_ne_index hP (by omega) hnlt (by omega)
    have hp1A : P[1]'(by omega) ∈ A := by
      apply (hAmem _).mpr
      left
      exact (hLmem _).mpr ⟨1, by omega, by omega, rfl⟩
    have hvA : v ∈ A := (hAmem _).mpr (Or.inr (PathBasics.head_mem hQ.2.1))
    have hp1B : P[1]'(by omega) ∈ P' := by
      exact (hP'mem _).mpr (Or.inl ((hLmem _).mpr ⟨1, by omega, by omega, rfl⟩))
    have hvB : v ∈ P' := (hP'mem _).mpr (Or.inr (Or.inl rfl))
    have hp1neQ : P[1]'(by omega) ≠ q := by
      intro he
      have hqQ' : q ∈ Q := PathBasics.getLast_mem hQ.2.2
      have hqv : q ≠ v := hvq.symm
      obtain ⟨t, ht, hit, -, heqt⟩ := hQsub q hqQ' hqv
      rw [← he] at heqt
      have : t = 1 := hnd.getElem_inj_iff.mp heqt
      omega
    have hp1IntA : P[1]'(by omega) ∈ SPGT.interior A :=
      (PathBasics.mem_interior_iff_of_pathFrom hAfrom).mpr ⟨hp1A, hp1ne, hp1neQ⟩
    have hvIntA : v ∈ SPGT.interior A :=
      (PathBasics.mem_interior_iff_of_pathFrom hAfrom).mpr ⟨hvA,
        (fun he => hvP (by simpa [he] using PathBasics.head_mem hhead)), hvq⟩
    have hp1IntB : P[1]'(by omega) ∈ SPGT.interior P' :=
      (PathBasics.mem_interior_iff_of_pathFrom hP'from).mpr ⟨hp1B, hp1ne, hp1nePn⟩
    have hvIntB : v ∈ SPGT.interior P' :=
      (PathBasics.mem_interior_iff_of_pathFrom hP'from).mpr ⟨hvB,
        (fun he => hvP (by simpa [he] using PathBasics.head_mem hhead)),
        (fun he => hvP (by simpa [he] using PathBasics.getLast_mem hlast))⟩
    have hp1v : P[1]'(by omega) ≠ v := by
      intro he
      exact hvP (by rw [← he]; exact List.getElem_mem (by omega))
    have hOddAnti : h = 1 ∧
        ((∃ S : List V, IsAntipathFrom G S v (P[1]'(by omega)) ∧
            Odd (pathLength S) ∧ ∀ x ∈ SPGT.interior S, x ∈ Y) ∨
          (∃ S : List V, IsAntipathFrom G S v (P[1]'(by omega)) ∧
            Odd (pathLength S) ∧ ∀ x ∈ SPGT.interior S, x ∈ X)) := by
      rcases hoddPaths with hAo | hBo
      · have hres := _root_.PaperLib.PerfectGraph.Statements.S13.SPGT.thm_13_6 G hG.1.1 A p₁ q
          hAfrom hAo Y (fun y hy hmem => (hAout y hmem).2 hy) hYanti hp₁Y hqY
        rcases hres with hedge | ⟨hlen3, c, d, hInt, S, hS, hSodd, hSint⟩
        · obtain ⟨u, hu, w, hw, huw, huY, hwY⟩ := hedge
          rcases (hAY u hu).mp huY with rfl | rfl <;>
            rcases (hAY w hw).mp hwY with rfl | rfl
          · exact (G.irrefl huw).elim
          · exact (pathFrom_ends_not_adj hAfrom (by rw [hAlen]; omega) huw).elim
          · exact (pathFrom_ends_not_adj hAfrom (by rw [hAlen]; omega) huw.symm).elim
          · exact (G.irrefl huw).elim
        · have hh1 : h = 1 := by rw [hAlen] at hlen3; omega
          have hp1cd : P[1]'(by omega) = c ∨ P[1]'(by omega) = d := by
            rw [hInt] at hp1IntA
            simpa using hp1IntA
          have hvcd : v = c ∨ v = d := by rw [hInt] at hvIntA; simpa using hvIntA
          refine ⟨hh1, Or.inl ?_⟩
          rcases hp1cd with hp1c | hp1d <;> rcases hvcd with hvc | hvd
          · exact absurd (hp1c.trans hvc.symm) hp1v
          · refine ⟨S.reverse, ?_, ?_, ?_⟩
            · simpa [hvd, hp1c] using PathBasics.isAntipathFrom_reverse hS
            · simpa [PathBasics.pathLength_reverse] using hSodd
            · intro x hx
              exact hSint x ((PathBasics.mem_interior_reverse).mp hx)
          · refine ⟨S, ?_, hSodd, hSint⟩
            simpa [hvc, hp1d] using hS
          · exact absurd (hp1d.trans hvd.symm) hp1v
      · have hpₙX : VertexComplete G pₙ X :=
          (hXuniq pₙ (PathBasics.getLast_mem hlast)).mpr (Or.inr rfl)
        have hres := _root_.PaperLib.PerfectGraph.Statements.S13.SPGT.thm_13_6 G hG.1.1 P' p₁ pₙ
          hP'from hBo X (fun x hx hmem => (hBout x hmem).1 hx) hXanti hp1X hpₙX
        rcases hres with hedge | ⟨hlen3, c, d, hInt, S, hS, hSodd, hSint⟩
        · obtain ⟨u, hu, w, hw, huw, huX, hwX⟩ := hedge
          rcases (hBX u hu).mp huX with rfl | rfl <;>
            rcases (hBX w hw).mp hwX with rfl | rfl
          · exact (G.irrefl huw).elim
          · exact (pathFrom_ends_not_adj hP'from (by rw [hBlen]; omega) huw).elim
          · exact (pathFrom_ends_not_adj hP'from (by rw [hBlen]; omega) huw.symm).elim
          · exact (G.irrefl huw).elim
        · have hh1 : h = 1 := by rw [hBlen] at hlen3; omega
          have hp1cd : P[1]'(by omega) = c ∨ P[1]'(by omega) = d := by
            rw [hInt] at hp1IntB
            simpa using hp1IntB
          have hvcd : v = c ∨ v = d := by rw [hInt] at hvIntB; simpa using hvIntB
          refine ⟨hh1, Or.inr ?_⟩
          rcases hp1cd with hp1c | hp1d <;> rcases hvcd with hvc | hvd
          · exact absurd (hp1c.trans hvc.symm) hp1v
          · refine ⟨S.reverse, ?_, ?_, ?_⟩
            · simpa [hvd, hp1c] using PathBasics.isAntipathFrom_reverse hS
            · simpa [PathBasics.pathLength_reverse] using hSodd
            · intro x hx
              exact hSint x ((PathBasics.mem_interior_reverse).mp hx)
          · refine ⟨S, ?_, hSodd, hSint⟩
            simpa [hvc, hp1d] using hS
          · exact absurd (hp1d.trans hvd.symm) hp1v
    obtain ⟨hh1, hOddAnti⟩ := hOddAnti
    have hvNotX : v ∉ X := fun h => hvXY (Or.inl h)
    have hvNotY : v ∉ Y := fun h => hvXY (Or.inr h)
    have hp1mem : P[1]'(by omega) ∈ P := List.getElem_mem (by omega)
    have hp1NotX : P[1]'(by omega) ∉ X :=
      fun h => houtU _ hp1mem (Or.inl h)
    have hp1NotY : P[1]'(by omega) ∉ Y :=
      fun h => houtU _ hp1mem (Or.inr h)
    have hp1NotCompleteX : ¬ VertexComplete G (P[1]'(by omega)) X := by
      intro hc
      rcases (hXuniq _ hp1mem).mp hc with he | he
      · exact hp1ne he
      · exact hp1nePn he
    have hp1NotCompleteY : ¬ VertexComplete G (P[1]'(by omega)) Y :=
      hP1Y (by omega)
    have miss_of_not_complete : ∀ {z : V} {S : Set V},
        ¬ VertexComplete G z S → ∃ x ∈ S, ¬ G.Adj z x := by
      intro z S hn
      by_contra hc
      push Not at hc
      exact hn hc
    have hvp1 : G.Adj v (P[1]'(by omega)) := by
      simpa [hh1] using hvh
    have hBoth :
        (∃ SX : List V, IsAntipathFrom G SX v (P[1]'(by omega)) ∧
          Odd (pathLength SX) ∧ ∀ x ∈ SPGT.interior SX, x ∈ X) ∧
        (∃ SY : List V, IsAntipathFrom G SY v (P[1]'(by omega)) ∧
          Odd (pathLength SY) ∧ ∀ x ∈ SPGT.interior SY, x ∈ Y) := by
      rcases hOddAnti with ⟨SY, hSY, hSYodd, hSYint⟩ | ⟨SX, hSX, hSXodd, hSXint⟩
      · obtain ⟨SX, hSX, hSXint⟩ :=
          InducedPathExtraction.exists_antipath_interior_in hXanti hvNotX hp1NotX
            (miss_of_not_complete hvX) (miss_of_not_complete hp1NotCompleteX)
        have heven := AntiholeCompletion.even_add_pathLength_of_two_antipaths
          hBerge hXY hcompl hvp1 hvNotX hp1NotX hvNotY hp1NotY
          hSY hSYint hSX hSXint
        have hSXodd' : Odd (pathLength SX) := by
          rw [Nat.even_iff] at heven
          rw [Nat.odd_iff] at hSYodd ⊢
          omega
        exact ⟨⟨SX, hSX, hSXodd', hSXint⟩, ⟨SY, hSY, hSYodd, hSYint⟩⟩
      · obtain ⟨SY, hSY, hSYint⟩ :=
          InducedPathExtraction.exists_antipath_interior_in hYanti hvNotY hp1NotY
            (miss_of_not_complete hvY) (miss_of_not_complete hp1NotCompleteY)
        have heven := AntiholeCompletion.even_add_pathLength_of_two_antipaths
          hBerge hXY hcompl hvp1 hvNotX hp1NotX hvNotY hp1NotY
          hSY hSYint hSX hSXint
        have hSYodd' : Odd (pathLength SY) := by
          rw [Nat.even_iff] at heven
          rw [Nat.odd_iff] at hSXodd ⊢
          omega
        exact ⟨⟨SX, hSX, hSXodd, hSXint⟩, ⟨SY, hSY, hSYodd', hSYint⟩⟩
    obtain ⟨⟨SX, hSX, hSXodd, hSXint⟩, ⟨SY, hSY, hSYodd, hSYint⟩⟩ := hBoth
    have hcoverX : ∀ z : V, VertexComplete G z X →
        G.Adj z v ∨ G.Adj z (P[1]'(by omega)) := by
      intro z hzX
      by_contra hnone
      push Not at hnone
      have hznev : z ≠ v := by
        intro he
        subst z
        exact hvX hzX
      have hznp1 : z ≠ P[1]'(by omega) := by
        intro he
        subst z
        exact hp1NotCompleteX hzX
      have heven := AntiholeCompletion.even_pathLength_of_witness hBerge hvp1
        hzX hnone.1 hnone.2 hznev hznp1 hSX hSXint
      exact (Nat.not_even_iff_odd.mpr hSXodd) heven
    have hcoverY : ∀ z : V, VertexComplete G z Y →
        G.Adj z v ∨ G.Adj z (P[1]'(by omega)) := by
      intro z hzY
      by_contra hnone
      push Not at hnone
      have hznev : z ≠ v := by
        intro he
        subst z
        exact hvY hzY
      have hznp1 : z ≠ P[1]'(by omega) := by
        intro he
        subst z
        exact hp1NotCompleteY hzY
      have heven := AntiholeCompletion.even_pathLength_of_witness hBerge hvp1
        hzY hnone.1 hnone.2 hznev hznp1 hSY hSYint
      exact (Nat.not_even_iff_odd.mpr hSYodd) heven
    have hpₙX : VertexComplete G pₙ X :=
      (hXuniq pₙ (PathBasics.getLast_mem hlast)).mpr (Or.inr rfl)
    have hpnNotAdjP1 : ¬ G.Adj pₙ (P[1]'(by omega)) := by
      rw [← hpn]
      exact PathBasics.path_not_adj_of_gap hP hnlt (by omega) (by omega) (by omega)
    have hvpn : G.Adj v pₙ := by
      rcases hcoverX pₙ hpₙX with h | h
      · exact h.symm
      · exact (hpnNotAdjP1 h).elim
    have hkLast : k = P.length - 1 := by
      have he := hext (P.length - 1) hnlt (Nat.zero_le _) ⟨hnlt, by
        rw [hpn]
        exact hvpn⟩
      omega
    obtain ⟨tq, htq, hitq, htqj, heqq⟩ := hQsub q hqQ hvq.symm
    have hqNotAdjP1 : ¬ G.Adj q (P[1]'(by omega)) := by
      rw [← heqq]
      exact PathBasics.path_not_adj_of_gap hP htq (by omega) (by omega) (by omega)
    have hqvAdj : G.Adj q v := by
      rcases hcoverY q hqY with h | h
      · exact h
      · exact (hqNotAdjP1 h).elim
    have hQone : pathLength Q = 1 := pathLength_one_of_ends_adj hQ hqvAdj.symm
    rw [Nat.odd_iff, hRQlen, hQone, hkLast] at hRQodd
    omega

omit [DecidableEq V] [Fintype V] in
/-- In `xcomplete_good`, `v` cannot be adjacent to the first `Y`-complete vertex `P[i]`. -/
theorem xcomplete_not_adj_first_y [Finite V] (G : SimpleGraph V) (hG : InF7 G) (X Y : Set V)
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
  have := Fintype.ofFinite V
  classical
  obtain ⟨hP, hlen7, _, houtU, hXuniq, hp₁Y, _, _, _⟩ :=
    Thm185Helpers.setup G hG X Y P p₁ pₙ hopt.1 hhead hlast
  obtain ⟨hXY, hXne, _, hXanti, hYanti, hcompl⟩ := hopt.1.1
  have hBerge : Berge G := hG.1.1.1.1
  have h0lt : 0 < P.length := by omega
  have hnlt : P.length - 1 < P.length := by omega
  have hp0 : P[0]'h0lt = p₁ := PathBasics.getElem_zero_of_head? hhead h0lt
  have hpn : P[P.length - 1]'hnlt = pₙ :=
    PathBasics.getElem_last_of_getLast? hlast h0lt
  have hnd : P.Nodup := PathBasics.path_nodup hP
  have hp1Out : p₁ ∉ X ∧ p₁ ∉ Y :=
    ⟨fun hx => houtU p₁ (PathBasics.head_mem hhead) (Or.inl hx),
      fun hy => houtU p₁ (PathBasics.head_mem hhead) (Or.inr hy)⟩
  have hgap : 3 ≤ j - i :=
    y_window_size G hG X Y P p₁ pₙ hopt hhead hlast i j hi hj h1i hminmax
  have hiEven : Even i :=
    first_y_even G hG X Y P p₁ pₙ hopt hhead hlast i hi h1i hYi
      (fun t ht ht1 htY => (hminmax t ht ht1 htY).1)
  intro hvi
  obtain ⟨y0, hy0Y, hvy0⟩ : ∃ y ∈ Y, ¬ G.Adj v y := by
    by_contra hc
    push Not at hc
    exact hvY hc
  let Yv : Set V := Y ∪ {v}
  have hvNotY : v ∉ Y := fun hv => hvXY (Or.inr hv)
  have hvNotX : v ∉ X := fun hv => hvXY (Or.inl hv)
  have hvney : v ≠ y0 := fun he => hvNotY (he ▸ hy0Y)
  have hYvanti : AnticonnectedSet G Yv := by
    dsimp [Yv]
    exact ConnectedSetUnionAttach.connectedSet_union_singleton (G := Gᶜ) hYanti
      ⟨y0, hy0Y, ⟨hvney, hvy0⟩⟩
  have hXYv : Disjoint X Yv := by
    dsimp [Yv]
    rw [Set.disjoint_union_right]
    exact ⟨hXY, Set.disjoint_singleton_right.mpr hvNotX⟩
  have hcomplYv : Complete G X Yv := by
    intro x hx z hz
    rcases hz with hzY | hzv
    · exact hcompl x hx z hzY
    · rw [Set.mem_singleton_iff] at hzv
      subst z
      exact (hvX x hx).symm
  let B : List V := P.take (i + 1)
  have hBfrom0 : IsPathFrom G B (P[0]'h0lt) (P[i]'hi) := by
    simpa [B] using PathBasics.isPathFrom_slice hP (show 0 < i by omega) hi
  have hBfrom : IsPathFrom G B p₁ (P[i]'hi) := by rw [← hp0]; exact hBfrom0
  have hBlen : pathLength B = i := by
    rw [PathBasics.pathLength_eq]
    simp [B]
    omega
  have hBmem : ∀ x : V, x ∈ B ↔ ∃ (t : ℕ) (ht : t < P.length),
      t ≤ i ∧ P[t]'ht = x := by
    intro x
    constructor
    · intro hx
      obtain ⟨t, ht, heq⟩ := List.getElem_of_mem hx
      have htP : t < P.length := by
        dsimp [B] at ht
        simp only [List.length_take, lt_min_iff] at ht
        exact ht.2
      exact ⟨t, htP, by
        dsimp [B] at ht
        simp only [List.length_take, lt_min_iff] at ht
        omega, by simpa [B] using heq⟩
    · rintro ⟨t, ht, hti, rfl⟩
      have htB : t < B.length := by simp [B]; omega
      have he : B[t]'htB = P[t]'ht := by simp [B]
      rw [← he]
      exact List.getElem_mem htB
  have hBX : ∀ x ∈ B, VertexComplete G x X ↔ x = p₁ := by
    intro x hx
    obtain ⟨t, ht, hti, rfl⟩ := (hBmem x).mp hx
    constructor
    · intro htX
      rcases (hXuniq _ (List.getElem_mem ht)).mp htX with hp | hn
      · exact hp
      · rw [← hpn] at hn
        have := hnd.getElem_inj_iff.mp hn
        omega
    · intro hp
      exact (hXuniq _ (List.getElem_mem ht)).mpr (Or.inl hp)
  have hBYv : ∀ x ∈ B, VertexComplete G x Yv ↔ x = P[i]'hi := by
    intro x hx
    obtain ⟨t, ht, hti, rfl⟩ := (hBmem x).mp hx
    constructor
    · intro htYv
      have htY : VertexComplete G (P[t]'ht) Y := fun y hy => htYv y (Or.inl hy)
      have hit := (hminmax t ht (by
        by_contra hc
        have ht0 : t = 0 := by omega
        subst t
        have h0v : G.Adj (P[0]'ht) v := htYv v (Or.inr rfl)
        rw [hp0] at h0v
        exact hv0 h0v.symm) htY).1
      have htiEq : t = i := by omega
      exact depIndex P htiEq ht hi
    · intro heq
      have htiEq : t = i := hnd.getElem_inj_iff.mp heq
      subst t
      intro z hz
      rcases hz with hzY | hzv
      · exact hYi z hzY
      · rw [Set.mem_singleton_iff] at hzv
        subst z
        exact hvi.symm
  have hYvne : Yv.Nonempty := ⟨v, Or.inr rfl⟩
  have hBeven : Even (pathLength B) := by simpa only [hBlen] using hiEven
  have h137 := _root_.PaperLib.PerfectGraph.Statements.S13.SPGT.thm_13_7 G hG.1.1 X Yv
    hXYv hXne hYvne hXanti hYvanti hcomplYv B p₁ (P[i]'hi)
    hBfrom.1 hBeven (by rw [hBlen]; omega) hBfrom.2.1 hBfrom.2.2 hBX hBYv
  obtain ⟨hBtwo, c, hBshape, QX, RY, ⟨hQXanti, hQXint⟩,
    ⟨hRYanti, hRYint⟩, hxor⟩ := h137
  have hi2 : i = 2 := by rw [hBlen] at hBtwo; omega
  have hc : c = P[1]'(by omega) := by
    have hB1 : B[1]? = some (P[1]'(by omega)) := by simp [B, hi2]
    have hshape1 := congrArg (fun l : List V => l[1]?) hBshape
    simpa [hB1] using hshape1.symm
  have hpₙX : VertexComplete G pₙ X :=
    (hXuniq pₙ (PathBasics.getLast_mem hlast)).mpr (Or.inr rfl)
  have hpₙnotA : pₙ ∉ ({P[1]'(by omega), P[2]'(by omega)} : Set V) := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    rintro (he | he) <;> rw [← hpn] at he
    all_goals have := hnd.getElem_inj_iff.mp he; omega
  have hpₙnotX : pₙ ∉ X := fun hx =>
    houtU pₙ (PathBasics.getLast_mem hlast) (Or.inl hx)
  have hpₙanti : VertexAnticomplete G pₙ ({P[1]'(by omega), P[2]'(by omega)} : Set V) := by
    intro z hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl <;> rw [← hpn]
    all_goals exact PathBasics.path_not_adj_of_gap hP hnlt (by omega) (by omega) (by omega)
  have hbalPX : SPGT.Balanced G ({P[1]'(by omega), P[2]'(by omega)} : Set V) X :=
    _root_.PaperLib.PerfectGraph.Statements.S02.SPGT.thm_2_6 G hBerge _ _
      (Set.disjoint_left.mpr (fun z hz hx =>
        houtU z (by rcases hz with rfl | rfl <;> simp) (Or.inl hx))) pₙ
      (fun h => h.elim hpₙnotA hpₙnotX) hpₙX hpₙanti
  have hjYv : VertexComplete G (P[j]'hj) Yv := by
    intro z hz
    rcases hz with hzY | hzv
    · exact hYj z hzY
    · rw [Set.mem_singleton_iff] at hzv
      subst z
      exact (hYadj j hj hYj (by omega) (by omega)).symm
  have hjnotA : P[j]'hj ∉ ({p₁, P[1]'(by omega)} : Set V) := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    rintro (he | he)
    · rw [← hp0] at he
      have := hnd.getElem_inj_iff.mp he
      omega
    · have := hnd.getElem_inj_iff.mp he
      omega
  have hjnotYv : P[j]'hj ∉ Yv := by
    rintro (hy | hv)
    · exact houtU _ (List.getElem_mem hj) (Or.inr hy)
    · exact hvP (by simpa using hv.symm ▸ List.getElem_mem hj)
  have hjanti : VertexAnticomplete G (P[j]'hj) ({p₁, P[1]'(by omega)} : Set V) := by
    intro z hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl
    · rw [← hp0]
      exact PathBasics.path_not_adj_of_gap hP hj h0lt (by omega) (by omega)
    · exact PathBasics.path_not_adj_of_gap hP hj (by omega) (by omega) (by omega)
  have hpairYvDisj : Disjoint ({p₁, P[1]'(by omega)} : Set V) Yv := by
    apply Set.disjoint_left.mpr
    intro z hz hzyv
    rcases hz with rfl | rfl
    · rcases hzyv with hy | hv
      · exact hp1Out.2 hy
      · rw [Set.mem_singleton_iff] at hv
        exact hvP (hv ▸ PathBasics.head_mem hhead)
    · rcases hzyv with hy | hv
      · exact houtU _ (List.getElem_mem (show 1 < P.length by omega)) (Or.inr hy)
      · rw [Set.mem_singleton_iff] at hv
        exact hvP (hv ▸ List.getElem_mem (show 1 < P.length by omega))
  have hbalYv : SPGT.Balanced G ({p₁, P[1]'(by omega)} : Set V) Yv :=
    _root_.PaperLib.PerfectGraph.Statements.S02.SPGT.thm_2_6 G hBerge _ _ hpairYvDisj
      (P[j]'hj)
      (fun h => h.elim hjnotA hjnotYv) hjYv hjanti
  have hPi2 : P[i]'hi = P[2]'(by omega) := depIndex P hi2 hi (by omega)
  rw [hc, hPi2] at hQXanti
  rw [hc] at hRYanti
  rcases hxor with ⟨hQodd, -⟩ | ⟨hRodd, -⟩
  · exact hbalPX.2 _ _ QX (by simp) (by simp)
      (PathBasics.path_adj_succ hP (show 2 < P.length by omega)) hQXanti hQXint hQodd
  · exact hbalYv.2 _ _ RY (by simp) (by simp)
      (by rw [← hp0]; exact PathBasics.path_adj_succ hP (show 1 < P.length by omega))
      hRYanti hRYint hRodd

omit [DecidableEq V] [Fintype V] in
/-- Endgame of `xcomplete_good` once `v` sees `P[1]` and `P[tQ]` (`i < tQ < j`) but not `P[i]`. -/
theorem xcomplete_contradiction_from_i2 [Finite V] (G : SimpleGraph V) (hG : InF7 G)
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
  have := Fintype.ofFinite V
  classical
  obtain ⟨hP, hlen7, _, houtU, hXuniq, hp₁Y, _, hP1Y, _⟩ :=
    Thm185Helpers.setup G hG X Y P p₁ pₙ hopt.1 hhead hlast
  obtain ⟨hXY, hXne, hYne, hXanti, hYanti, hcompl⟩ := hopt.1.1
  have hBerge : Berge G := hG.1.1.1.1
  have h0lt : 0 < P.length := by omega
  have hnlt : P.length - 1 < P.length := by omega
  have hp0 : P[0]'h0lt = p₁ := PathBasics.getElem_zero_of_head? hhead h0lt
  have hpn : P[P.length - 1]'hnlt = pₙ :=
    PathBasics.getElem_last_of_getLast? hlast h0lt
  have hnd : P.Nodup := PathBasics.path_nodup hP
  have hp1Out : p₁ ∉ X ∧ p₁ ∉ Y :=
    ⟨fun hx => houtU p₁ (PathBasics.head_mem hhead) (Or.inl hx),
      fun hy => houtU p₁ (PathBasics.head_mem hhead) (Or.inr hy)⟩
  have hi2 : i = 2 := by
    by_contra hne
    exact hvi (hYadj i hi hYi (by omega) hne)
  have hexRight : ∃ t, t < P.length ∧ i + 1 ≤ t ∧
      (∃ ht : t < P.length, G.Adj v (P[t]'ht)) :=
    ⟨tQ, htQ, by omega, htQ, hvtQ⟩
  obtain ⟨r, rmax, hr, hrmax, hir, -, hvrEx, -, hrext⟩ :=
    Thm185Helpers.exists_minmax_index P.length (i + 1)
      (fun t => ∃ ht : t < P.length, G.Adj v (P[t]'ht)) hexRight
  have hvr : G.Adj v (P[r]'hr) := by simpa only using hvrEx.choose_spec
  have hrleQ : r ≤ tQ :=
    (hrext tQ htQ (by omega) ⟨htQ, hvtQ⟩).1
  have hrj : r < j := by omega
  have hrmin : ∀ (t : ℕ) (ht : t < P.length), i < t → t < r →
      ¬ G.Adj v (P[t]'ht) := by
    intro t ht hit htr hadj
    have hrt := (hrext t ht (by omega) ⟨ht, hadj⟩).1
    omega
  have hmid1r : ∀ (m : ℕ) (hm : m < P.length), 1 < m → m < r →
      ¬ G.Adj v (P[m]'hm) := by
    intro m hm hm1 hmr
    by_cases hmi : m = i
    · subst m
      exact hvi
    · exact hrmin m hm (by omega) hmr
  let H : List V := v :: (P.drop 1).take (r - 1 + 1)
  have hH : IsHoleList G H := by
    dsimp [H]
    exact Thm185Helpers.hole_from_two_neighbours G P hP v hvP 1 r
      (by omega) hr hv1 hvr hmid1r
  have hHlen : holeLength H = r + 1 := by
    have hslen : ((P.drop 1).take (r - 1 + 1)).length = r := by
      rw [PathBasics.length_slice P (show 1 ≤ r by omega) hr]
      omega
    simp only [H, holeLength, List.length_cons]
    rw [hslen]
  have hHeven : Even (holeLength H) := hBerge.1 H hH
  have hrOdd : Odd r := by
    rw [hHlen, Nat.even_iff] at hHeven
    rw [Nat.odd_iff]
    omega
  let S : List V := (P.drop 2).take (r - 2 + 1)
  have hSfrom : IsPathFrom G S (P[2]'(by omega)) (P[r]'hr) := by
    simpa [S] using PathBasics.isPathFrom_slice hP (show 2 < r by omega) hr
  have hvS : v ∉ S := by
    intro hmem
    obtain ⟨t, ht, -, -, heq⟩ :=
      (PathBasics.mem_slice_iff P (show 2 ≤ r by omega) hr).mp hmem
    exact hvP (by rw [← heq]; exact List.getElem_mem ht)
  have hSother : ∀ x ∈ S, x ≠ P[r]'hr → ¬ G.Adj v x := by
    intro x hx hxne hadj
    obtain ⟨t, ht, h2t, htr, rfl⟩ :=
      (PathBasics.mem_slice_iff P (show 2 ≤ r by omega) hr).mp hx
    have htr' : t < r := by
      by_contra hc
      have hteq : t = r := by omega
      exact hxne (depIndex P hteq ht hr)
    exact hmid1r t ht (by omega) htr' hadj
  let C : List V := S ++ [v]
  have hCfrom : IsPathFrom G C (P[2]'(by omega)) v := by
    simpa [C] using PathAttach.isPathFrom_concat hSfrom hvr hvS hSother
  have hSlen : S.length = r - 1 := by
    dsimp [S]
    rw [PathBasics.length_slice P (show 2 ≤ r by omega) hr]
    omega
  have hClen : C.length = r := by
    simp only [C, List.length_append, List.length_singleton]
    rw [hSlen]
    omega
  have hCplen : pathLength C = r - 1 := by
    rw [PathBasics.pathLength_eq, hClen]
  have hCeven : Even (pathLength C) := by
    rw [hCplen, Nat.even_iff]
    rw [Nat.odd_iff] at hrOdd
    omega
  have hCpos : 0 < pathLength C := by rw [hCplen]; omega
  have hCmem : ∀ x : V, x ∈ C ↔
      (∃ (t : ℕ) (ht : t < P.length), 2 ≤ t ∧ t ≤ r ∧ P[t]'ht = x) ∨ x = v := by
    intro x
    rw [show C = S ++ [v] by rfl, List.mem_append, List.mem_singleton]
    rw [show S = (P.drop 2).take (r - 2 + 1) by rfl,
      PathBasics.mem_slice_iff P (show 2 ≤ r by omega) hr]
  have hCXuniq : ∀ x ∈ C, VertexComplete G x X ↔ x = v := by
    intro x hx
    constructor
    · intro hxX
      rcases (hCmem x).mp hx with ⟨t, ht, h2t, htr, htx⟩ | hxv
      · rw [← htx] at hxX
        rcases (hXuniq _ (List.getElem_mem ht)).mp hxX with hp | hn
        · rw [← hp0] at hp
          have := hnd.getElem_inj_iff.mp hp
          omega
        · rw [← hpn] at hn
          have := hnd.getElem_inj_iff.mp hn
          omega
      · exact hxv
    · intro hxv
      rw [hxv]
      exact hvX
  have hClast1 : C.dropLast.getLast? = some (P[r]'hr) := by
    simp only [C, List.dropLast_concat]
    simpa [S] using PathBasics.getLast?_slice P (show 2 ≤ r by omega) hr
  have hClast2 : C.dropLast.dropLast.getLast? = some (P[r - 1]'(by omega)) := by
    rw [PaperLib.PerfectGraph.ProofLemmas.Thm182DropLastIndex.dropLast_dropLast_getLast?_eq C
      (by rw [hClen]; omega)]
    have hidx : C[C.length - 3]'(by omega) = P[r - 1]'(by omega) := by
      simp only [C, hClen]
      rw [List.getElem_append_left (by rw [hSlen]; omega)]
      exact PathBasics.getElem_slice' P (by rw [hSlen]; omega) (by omega) (by omega)
    rw [hidx]
  have hp1X : VertexComplete G p₁ X :=
    (hXuniq p₁ (PathBasics.head_mem hhead)).mpr (Or.inl rfl)
  have hp1r : ¬ G.Adj p₁ (P[r]'hr) := by
    rw [← hp0]
    exact PathBasics.path_not_adj_of_gap hP h0lt hr (by omega) (by omega)
  have hp1rm1 : ¬ G.Adj p₁ (P[r - 1]'(by omega)) := by
    rw [← hp0]
    exact PathBasics.path_not_adj_of_gap hP h0lt (by omega) (by omega) (by omega)
  have h182 := _root_.PaperLib.PerfectGraph.Statements.S18.SPGT.thm_18_2 G hG Y X
    (Disjoint.symm hXY) hYne hXne hYanti hXanti
    (fun y hy x hx => (hcompl x hx y hy).symm)
    C (P[2]'(by omega)) (P[r - 1]'(by omega)) (P[r]'hr) v hCfrom.1
    hCeven hCpos hCfrom.2.1 hCfrom.2.2 hClast1 hClast2
    (by simpa [hi2] using hYi) hvY hCXuniq
    ⟨p₁, hp1X, hp1r, hp1rm1⟩
  have hCYends : ∀ x ∈ C, VertexComplete G x Y →
      x = P[2]'(by omega) ∨ x = P[r]'hr := by
    intro x hx hxY
    rcases (hCmem x).mp hx with ⟨t, ht, h2t, htr, htx⟩ | hxv
    · rw [← htx] at hxY ⊢
      by_cases ht2 : t = 2
      · exact Or.inl (depIndex P ht2 ht (by omega))
      · by_cases htrEq : t = r
        · exact Or.inr (depIndex P htrEq ht hr)
        · have hvt := hYadj t ht hxY (by omega) ht2
          exact absurd hvt (hmid1r t ht (by omega) (by omega))
    · exact absurd (hxv ▸ hxY) hvY
  have hr3Y : r = 3 ∧ VertexComplete G (P[r]'hr) Y := by
    rcases h182 with hEodd | ⟨hCthree, AQ, hAQ, hAQodd, hAQint⟩
    · have hEpos : 0 < {e : Sym2 V | ∃ u ∈ C, ∃ w ∈ C,
          e = s(u, w) ∧ EdgeComplete G Y u w}.ncard := by
        obtain ⟨m, hm⟩ := hEodd
        omega
      obtain ⟨e, he⟩ := Set.nonempty_of_ncard_ne_zero (by omega :
        {e : Sym2 V | ∃ u ∈ C, ∃ w ∈ C,
          e = s(u, w) ∧ EdgeComplete G Y u w}.ncard ≠ 0)
      change ∃ u ∈ C, ∃ w ∈ C, e = s(u, w) ∧ EdgeComplete G Y u w at he
      obtain ⟨u, hu, w, hw, -, huw, huY, hwY⟩ := he
      have huEnd := hCYends u hu huY
      have hwEnd := hCYends w hw hwY
      have h2rY : G.Adj (P[2]'(by omega)) (P[r]'hr) ∧
          VertexComplete G (P[r]'hr) Y := by
        rcases huEnd with hu2 | hur <;> rcases hwEnd with hw2 | hwr
        · exfalso
          rw [hu2, hw2] at huw
          exact G.irrefl huw
        · exact ⟨by simpa [hu2, hwr] using huw, by simpa [hwr] using hwY⟩
        · exact ⟨by simpa [hur, hw2] using huw.symm, by simpa [hur] using huY⟩
        · exfalso
          rw [hur, hwr] at huw
          exact G.irrefl huw
      have hrEq : r = 3 := by
        have hidx := (PathBasics.path_adj_iff hP (show 2 < P.length by omega) hr).mp h2rY.1
        omega
      exact ⟨hrEq, h2rY.2⟩
    · exfalso
      have hpairY : Disjoint ({P[r]'hr, v} : Set V) Y := by
        apply Set.disjoint_left.mpr
        intro z hz hzY
        rcases hz with hzr | hzv
        · exact houtU _ (hzr ▸ List.getElem_mem hr) (Or.inr hzY)
        · exact hvXY (Or.inr (hzv ▸ hzY))
      have hp1neR : p₁ ≠ P[r]'hr := by
        rw [← hp0]
        exact PathBasics.path_ne_of_ne_index hP h0lt hr (by omega)
      have hp1neV : p₁ ≠ v := by
        intro he
        exact hvP (by rw [← he]; exact PathBasics.head_mem hhead)
      have hp1antiPair : VertexAnticomplete G p₁ ({P[r]'hr, v} : Set V) := by
        intro z hz
        rcases hz with hzr | hzv
        · exact hzr ▸ hp1r
        · exact fun hadj => hv0 (hzv ▸ hadj).symm
      have hbalPair : SPGT.Balanced G ({P[r]'hr, v} : Set V) Y :=
        _root_.PaperLib.PerfectGraph.Statements.S02.SPGT.thm_2_6 G hBerge _ _ hpairY p₁
          (by simp [hp1neR, hp1neV, hp1Out.2]) hp₁Y hp1antiPair
      exact hbalPair.2 _ _ AQ (by simp) (by simp) hvr.symm hAQ hAQint hAQodd
  obtain ⟨hr3, hPrY⟩ := hr3Y
  have hp1P1 : p₁ ≠ P[1]'(by omega) := by
    rw [← hp0]
    exact PathBasics.path_ne_of_ne_index hP h0lt (by omega) (by omega)
  have hp1P2 : p₁ ≠ P[2]'(by omega) := by
    rw [← hp0]
    exact PathBasics.path_ne_of_ne_index hP h0lt (by omega) (by omega)
  have hp1P3 : p₁ ≠ P[3]'(by omega) := by
    rw [← hp0]
    exact PathBasics.path_ne_of_ne_index hP h0lt (by omega) (by omega)
  have hP1P2 : P[1]'(by omega) ≠ P[2]'(by omega) :=
    PathBasics.path_ne_of_ne_index hP (by omega) (by omega) (by omega)
  have hP1P3 : P[1]'(by omega) ≠ P[3]'(by omega) :=
    PathBasics.path_ne_of_ne_index hP (by omega) (by omega) (by omega)
  have hP2P3 : P[2]'(by omega) ≠ P[3]'(by omega) :=
    PathBasics.path_ne_of_ne_index hP (by omega) (by omega) (by omega)
  have hp1v : p₁ ≠ v := by
    intro he
    exact hvP (he ▸ PathBasics.head_mem hhead)
  have hP1v : P[1]'(by omega) ≠ v := by
    intro he
    exact hvP (he ▸ List.getElem_mem (show 1 < P.length by omega))
  have hP2v : P[2]'(by omega) ≠ v := by
    intro he
    exact hvP (he ▸ List.getElem_mem (show 2 < P.length by omega))
  have hP3v : P[3]'(by omega) ≠ v := by
    intro he
    exact hvP (he ▸ List.getElem_mem (show 3 < P.length by omega))
  have hTnd : [p₁, P[1]'(by omega), P[2]'(by omega), P[3]'(by omega), v].Nodup := by
    simp [List.nodup_cons, hp1P1, hp1P2, hp1P3, hp1v, hP1P2, hP1P3,
      hP1v, hP2P3, hP2v, hP3v]
  have hp1P1adj : G.Adj p₁ (P[1]'(by omega)) := by
    rw [← hp0]
    exact PathBasics.path_adj_succ hP (show 1 < P.length by omega)
  have hP1P2adj : G.Adj (P[1]'(by omega)) (P[2]'(by omega)) :=
    PathBasics.path_adj_succ hP (show 2 < P.length by omega)
  have hP2P3adj : G.Adj (P[2]'(by omega)) (P[3]'(by omega)) :=
    PathBasics.path_adj_succ hP (show 3 < P.length by omega)
  have hP3vadj : G.Adj (P[3]'(by omega)) v := by simpa [hr3] using hvr.symm
  have htrack : PaperLib.PerfectGraph.Types.Tracks.SPGT.IsTrackList G
      [p₁, P[1]'(by omega), P[2]'(by omega), P[3]'(by omega), v] := by
    refine ⟨by simp, hTnd, ?_⟩
    intro t ht
    have ht4 : t < 4 := by
      exact Nat.lt_of_succ_lt_succ (by simpa [Nat.succ_eq_add_one] using ht)
    have ht3 : t ≤ 3 := by omega
    interval_cases t
    · simpa using hp1P1adj
    · simpa using hP1P2adj
    · simpa using hP2P3adj
    · simpa using hP3vadj
  have hTout : ∀ w ∈ [p₁, P[1]'(by omega), P[2]'(by omega), P[3]'(by omega), v],
      w ∉ X ∪ Y := by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with hw | hw | hw | hw | hw
    · subst w
      exact houtU p₁ (PathBasics.head_mem hhead)
    · subst w
      exact houtU _ (List.getElem_mem (show 1 < P.length by omega))
    · subst w
      exact houtU _ (List.getElem_mem (show 2 < P.length by omega))
    · subst w
      exact houtU _ (List.getElem_mem (show 3 < P.length by omega))
    · subst w
      exact hvXY
  have hP1notX : ¬ VertexComplete G (P[1]'(by omega)) X := by
    intro hX
    rcases (hXuniq _ (List.getElem_mem (show 1 < P.length by omega))).mp hX with hp | hn
    · exact hp1P1 hp.symm
    · rw [← hpn] at hn
      have := hnd.getElem_inj_iff.mp hn
      omega
  have hP2notX : ¬ VertexComplete G (P[2]'(by omega)) X := by
    intro hX
    rcases (hXuniq _ (List.getElem_mem (show 2 < P.length by omega))).mp hX with hp | hn
    · exact hp1P2 hp.symm
    · rw [← hpn] at hn
      have := hnd.getElem_inj_iff.mp hn
      omega
  have hP3notX : ¬ VertexComplete G (P[3]'(by omega)) X := by
    intro hX
    rcases (hXuniq _ (List.getElem_mem (show 3 < P.length by omega))).mp hX with hp | hn
    · exact hp1P3 hp.symm
    · rw [← hpn] at hn
      have := hnd.getElem_inj_iff.mp hn
      omega
  have hp1P2non : ¬ G.Adj p₁ (P[2]'(by omega)) := by
    rw [← hp0]
    exact PathBasics.path_not_adj_of_gap hP h0lt (by omega) (by omega) (by omega)
  have hp1P3non : ¬ G.Adj p₁ (P[3]'(by omega)) := by
    rw [← hp0]
    exact PathBasics.path_not_adj_of_gap hP h0lt (by omega) (by omega) (by omega)
  have hP1P3non : ¬ G.Adj (P[1]'(by omega)) (P[3]'(by omega)) :=
    PathBasics.path_not_adj_of_gap hP (by omega) (by omega) (by omega) (by omega)
  have hP2vnon : ¬ G.Adj (P[2]'(by omega)) v := by
    intro hadj
    exact hvi (by simpa [hi2] using hadj.symm)
  have hP2Y : VertexComplete G (P[2]'(by omega)) Y := by simpa [hi2] using hYi
  have hP3Y : VertexComplete G (P[3]'(by omega)) Y := by simpa [hr3] using hPrY
  have h181 := PaperLib.PerfectGraph.Thm181Local.thm181_local G hG X Y hXY hXne hYne
    hXanti hYanti hcompl p₁ (P[1]'(by omega)) (P[2]'(by omega)) (P[3]'(by omega)) v
    htrack hTout
    ⟨hp1P2non, hp1P3non, (fun hadj => hv0 hadj.symm), hP1P3non, hP2vnon⟩
    ⟨hp1X, hvX⟩ ⟨hP1notX, hP2notX, hP3notX⟩ hp₁Y hP2Y hP3Y
  rcases h181 with hP1Y' | hvY'
  · exact hP1Y (by omega) hP1Y'
  · exact hvY hvY'

end PaperLib.PerfectGraph.Thm185Singleton
end

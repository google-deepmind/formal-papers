/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.Thm185SingletonPart3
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
Part 4 of the 4 files that make up the module
`PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.Thm185Singleton`,
which is split to keep each file short. It continues
`PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.Thm185SingletonPart3`.
-/

@[expose] public section
namespace PaperLib.PerfectGraph.Thm185Singleton
open PaperLib.PerfectGraph.Types.Core PaperLib.PerfectGraph.Types.Core.SPGT
open PaperLib.PerfectGraph.Types.Pseudowheels PaperLib.PerfectGraph.Types.Pseudowheels.SPGT
open PaperLib.PerfectGraph.Types.Classes PaperLib.PerfectGraph.Types.Classes.SPGT
open PaperLib.PerfectGraph.ProofLemmas
variable {V : Type*} [Fintype V] [DecidableEq V]

omit [DecidableEq V] [Fintype V] in
private theorem nonx_adj_good [Finite V] (G : SimpleGraph V) (hG : InF7 G) (X Y : Set V)
    (P : List V) (p₁ pₙ v : V) (hopt : OptimalPseudowheel G X Y P)
    (hhead : P.head? = some p₁) (hlast : P.getLast? = some pₙ)
    (hvXY : v ∉ X ∪ Y) (hvP : v ∉ P) (hvY : ¬ VertexComplete G v Y)
    (hvX : ¬ VertexComplete G v X) (hv0 : G.Adj v p₁) :
    VertexGood G X Y P p₁ pₙ v := by
  have := Fintype.ofFinite V
  classical
  by_contra hbad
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
    ⟨0, h0lt, Nat.zero_le _, h0lt, by simpa [hp0] using hv0⟩
  obtain ⟨h, k, hh, hk, -, hhk, hvhEx, hvkEx, hext⟩ :=
    Thm185Helpers.exists_minmax_index P.length 0
      (fun t => ∃ ht : t < P.length, G.Adj v (P[t]'ht)) hexNbr
  have hvh : G.Adj v (P[h]'hh) := by simpa only using hvhEx.choose_spec
  have hvk : G.Adj v (P[k]'hk) := by simpa only using hvkEx.choose_spec
  have hh0 : h = 0 := by
    have hle := (hext 0 h0lt (Nat.zero_le _) ⟨h0lt, by simpa [hp0] using hv0⟩).1
    omega
  have htk : tQ ≤ k := (hext tQ htQ (Nat.zero_le _) ⟨htQ, hvtQ⟩).2
  have hik : i < k := by omega
  obtain ⟨x0, hx0X, hvx0⟩ : ∃ x ∈ X, ¬ G.Adj v x := by
    by_contra hc
    push Not at hc
    exact hvX hc
  obtain ⟨y0, hy0Y, hvy0⟩ : ∃ y ∈ Y, ¬ G.Adj v y := by
    by_contra hc
    push Not at hc
    exact hvY hc
  let Yv : Set V := Y ∪ {v}
  have hvNotX : v ∉ X := fun hx => hvXY (Or.inl hx)
  have hvNotY : v ∉ Y := fun hy => hvXY (Or.inr hy)
  have hYvanti : AnticonnectedSet G Yv := by
    dsimp [Yv]
    exact ConnectedSetUnionAttach.connectedSet_union_singleton (G := Gᶜ) hYanti
      ⟨y0, hy0Y, ⟨(fun he => hvNotY (he ▸ hy0Y)), hvy0⟩⟩
  have hXYvanti : AnticonnectedSet G (X ∪ Yv) := by
    apply ConnectedSetUnionAttach.connectedSet_union (G := Gᶜ) hXanti hYvanti
    right
    refine ⟨x0, hx0X, v, Or.inr rfl, ?_⟩
    rw [SimpleGraph.compl_adj]
    exact ⟨fun he => hvNotX (he ▸ hx0X), fun hadj => hvx0 hadj.symm⟩
  have hp₁X : VertexComplete G p₁ X :=
    (hXuniq p₁ (PathBasics.head_mem hhead)).mpr (Or.inl rfl)
  have hpₙX : VertexComplete G pₙ X :=
    (hXuniq pₙ (PathBasics.getLast_mem hlast)).mpr (Or.inr rfl)
  have hp₁Yv : VertexComplete G p₁ Yv := by
    intro z hz
    rcases hz with hzY | hzv
    · exact hp₁Y z hzY
    · rw [Set.mem_singleton_iff] at hzv
      subst z
      exact hv0.symm
  have hPoutYv : ∀ z ∈ P, z ∉ Yv := by
    intro z hz hzyv
    rcases hzyv with hzY | hzv
    · exact houtU z hz (Or.inr hzY)
    · rw [Set.mem_singleton_iff] at hzv
      exact hvP (hzv ▸ hz)
  have hPoutX : ∀ z ∈ P, z ∉ X := by
    intro z hz hzX
    exact houtU z hz (Or.inl hzX)
  have hclaim5 : ¬ VertexComplete G (P[P.length - 2]'(by omega)) Yv := by
    intro hn1Yv
    let D : List V := P.take (P.length - 1)
    have hDfrom : IsPathFrom G D p₁ (P[P.length - 2]'(by omega)) := by
      have hs := PathBasics.isPathFrom_slice hP (show 0 < P.length - 2 by omega)
        (show P.length - 2 < P.length by omega)
      rw [hp0] at hs
      have htake : P.length - 2 + 1 = P.length - 1 := by omega
      simpa [D, htake] using hs
    have hDlen : pathLength D = P.length - 2 := by
      rw [PathBasics.pathLength_eq]
      simp [D]
      omega
    have hDodd : Odd (pathLength D) := by
      rw [hDlen, Nat.odd_iff]
      rw [PathBasics.pathLength_eq, Nat.even_iff] at hevenP
      omega
    have hDout : ∀ z ∈ D, z ∉ Yv := by
      intro z hz
      exact hPoutYv z (List.mem_of_mem_take hz)
    have h136 := _root_.PaperLib.PerfectGraph.Statements.S13.SPGT.thm_13_6 G hG.1.1 D p₁
      (P[P.length - 2]'(by omega)) hDfrom hDodd Yv
      (fun y hy hyD => hDout y hyD hy) hYvanti hp₁Yv hn1Yv
    have hedge : ∃ u ∈ D, ∃ w ∈ D, EdgeComplete G Yv u w := by
      rcases h136 with hedge | ⟨hlen3, -⟩
      · exact hedge
      · rw [hDlen] at hlen3
        omega
    obtain ⟨u, huD, w, hwD, huw, huYv, hwYv⟩ := hedge
    have huP : u ∈ P := List.mem_of_mem_take huD
    have hwP : w ∈ P := List.mem_of_mem_take hwD
    obtain ⟨a, ha, rfl⟩ := List.getElem_of_mem huP
    obtain ⟨b, hb, rfl⟩ := List.getElem_of_mem hwP
    have haBound : a < P.length - 1 := by
      obtain ⟨a', ha', he⟩ := List.getElem_of_mem huD
      have ha'Bound : a' < P.length - 1 := by simpa [D] using ha'
      have he' : P[a]'ha = P[a']'(by omega) := by
        rw [← he]
        simp only [D, List.getElem_take]
      have haa : a = a' := hnd.getElem_inj_iff.mp he'
      omega
    have hbBound : b < P.length - 1 := by
      obtain ⟨b', hb', he⟩ := List.getElem_of_mem hwD
      have hb'Bound : b' < P.length - 1 := by simpa [D] using hb'
      have he' : P[b]'hb = P[b']'(by omega) := by
        rw [← he]
        simp only [D, List.getElem_take]
      have hbb : b = b' := hnd.getElem_inj_iff.mp he'
      omega
    have habAdj := (PathBasics.path_adj_iff hP ha hb).mp huw
    have ha0 : a ≠ 0 := by
      intro hae
      subst a
      have hb1 : b = 1 := by omega
      subst b
      exact hP1Y hb (fun y hy => hwYv y (Or.inl hy))
    have hb0 : b ≠ 0 := by
      intro hbe
      subst b
      have ha1 : a = 1 := by omega
      subst a
      exact hP1Y ha (fun y hy => huYv y (Or.inl hy))
    have hexBefore : ∃ t, t < P.length - 2 ∧ 1 ≤ t ∧
        (∃ ht : t < P.length, VertexComplete G (P[t]'ht) Yv) := by
      by_cases haLast : a = P.length - 2
      · refine ⟨b, by omega, by omega, hb, hwYv⟩
      · refine ⟨a, by omega, by omega, ha, huYv⟩
    obtain ⟨l, jp, hl, hjpSmall, hl1, hljp, hlYvEx, hjpYvEx, hYvext⟩ :=
      Thm185Helpers.exists_minmax_index (P.length - 2) 1
        (fun t => ∃ ht : t < P.length, VertexComplete G (P[t]'ht) Yv) hexBefore
    have hjp : jp < P.length := by omega
    have hjpYv : VertexComplete G (P[jp]'hjp) Yv := by
      simpa only using hjpYvEx.choose_spec
    have hjp2 : 2 ≤ jp := by
      by_contra hc
      have hjp1 : jp = 1 := by omega
      subst jp
      exact hP1Y hjp (fun y hy => hjpYv y (Or.inl hy))
    have hjLast : j = P.length - 2 := by
      have hn1Y : VertexComplete G (P[P.length - 2]'(by omega)) Y := fun y hy => hn1Yv y (Or.inl hy)
      have hle := (hminmax (P.length - 2) (by omega) (by omega) hn1Y).2
      have hjNotLast : j < P.length - 1 := by
        by_contra hc
        have heq : j = P.length - 1 := by omega
        apply hpₙY
        rw [← hpn]
        simpa [heq] using hYj
      omega
    let T : List V := (P.drop jp).take ((P.length - 1) - jp + 1)
    have hTfrom : IsPathFrom G T (P[jp]'hjp) pₙ := by
      have hs := PathBasics.isPathFrom_slice hP (show jp < P.length - 1 by omega) hnlt
      rw [hpn] at hs
      simpa [T] using hs
    have hTlen : pathLength T = (P.length - 1) - jp := by
      rw [PathBasics.pathLength_eq]
      dsimp [T]
      rw [PathBasics.length_slice P (by omega) hnlt]
      omega
    have hTlong : 1 < pathLength T := by rw [hTlen]; omega
    have hToutYv : ∀ z ∈ T, z ∉ Yv := by
      intro z hz
      exact hPoutYv z (List.drop_subset _ _ (List.take_subset _ _ hz))
    have hToutX : ∀ z ∈ T, z ∉ X := by
      intro z hz
      exact hPoutX z (List.drop_subset _ _ (List.take_subset _ _ hz))
    have hTXuniq : ∀ z ∈ T, VertexComplete G z X ↔ z = pₙ := by
      intro z hz
      have hzP := List.drop_subset jp P (List.take_subset _ (P.drop jp) hz)
      constructor
      · intro hzX
        rcases (hXuniq z hzP).mp hzX with hz1 | hzn
        · obtain ⟨t, ht, hjpt, -, heq⟩ :=
            (PathBasics.mem_slice_iff P (show jp ≤ P.length - 1 by omega) hnlt).mp hz
          rw [← hp0] at hz1
          have := hnd.getElem_inj_iff.mp (heq.trans hz1)
          omega
        · exact hzn
      · rintro rfl
        exact hpₙX
    have hp1notT : p₁ ∉ T := by
      intro hz
      obtain ⟨t, ht, hjpt, -, heq⟩ :=
        (PathBasics.mem_slice_iff P (show jp ≤ P.length - 1 by omega) hnlt).mp hz
      rw [← hp0] at heq
      have := hnd.getElem_inj_iff.mp heq
      omega
    have hp1outXYv : p₁ ∉ Yv ∪ X := by
      rintro (hyv | hx)
      · exact hPoutYv p₁ (PathBasics.head_mem hhead) hyv
      · exact hPoutX p₁ (PathBasics.head_mem hhead) hx
    have hp1comp : VertexComplete G p₁ (Yv ∪ X) := by
      intro z hz
      rcases hz with hzYv | hzX
      · exact hp₁Yv z hzYv
      · exact hp₁X z hzX
    have hp1antiT : VertexAnticomplete G p₁ {z : V | z ∈ T} := by
      intro z hz
      obtain ⟨t, ht, hjpt, -, rfl⟩ :=
        (PathBasics.mem_slice_iff P (show jp ≤ P.length - 1 by omega) hnlt).mp hz
      rw [← hp0]
      exact PathBasics.path_not_adj_of_gap hP h0lt ht (by omega) (by omega)
    have hTlast1 : T.dropLast.getLast? =
        some (P[P.length - 2]'(by omega)) := by
      dsimp [T]
      rw [PaperLib.PerfectGraph.ProofLemmas.Thm182DropLastIndex.dropLast_getLast?_eq _ (by
        simp only [List.length_take, List.length_drop]
        omega)]
      congr 1
      simp only [List.getElem_take, List.getElem_drop, List.length_take, List.length_drop]
      congr 1; omega
    have hpₙNotYv : ¬ VertexComplete G pₙ Yv := by
      intro hpₙYv
      exact hpₙY (fun y hy => hpₙYv y (Or.inl hy))
    have hx0OutYv : x0 ∉ Yv := by
      rintro (hx0Y | hx0v)
      · exact Set.disjoint_left.mp hXY hx0X hx0Y
      · rw [Set.mem_singleton_iff] at hx0v
        exact hvNotX (hx0v ▸ hx0X)
    obtain ⟨yn, hynY, hpₙyn⟩ : ∃ y ∈ Y, ¬ G.Adj pₙ y := by
      by_contra hc
      push Not at hc
      exact hpₙY hc
    have hpₙMissYv : ∃ y ∈ Yv, ¬ G.Adj pₙ y :=
      ⟨yn, Or.inl hynY, hpₙyn⟩
    have hx0MissYv : ∃ y ∈ Yv, ¬ G.Adj x0 y :=
      ⟨v, Or.inr rfl, fun h => hvx0 h.symm⟩
    have hnot :=
      PaperLib.PerfectGraph.ProofLemmas.Thm185TripleRRReduction.penultimate_not_complete
        G hG T (P[jp]'hjp) (P[P.length - 2]'(by omega)) pₙ hTfrom.1 hTlong
        hTfrom.2.1 hTfrom.2.2 hTlast1 Yv X hToutYv hToutX hYvanti hXanti
        (by simpa [Set.union_comm] using hXYvanti) hjpYv hTXuniq
        p₁ hp1outXYv hp1notT hp1comp hp1antiT hpₙNotYv x0 hx0X hx0OutYv
        hpₙMissYv hx0MissYv (hpₙX x0 hx0X)
    exact hnot hn1Yv
  have hjOdd : Odd j := by
    have hlineOdd : Odd (P.length - 1 - j) := by
      by_cases hfar : j + 2 ≤ P.length - 1
      · exact PaperLib.PerfectGraph.ProofLemmas.Thm183LineOddCase.line_odd_of_last_end_not_YComplete
          G hG.1.1 X Y hXY hXne hYne hXanti hYanti hcompl P p₁ pₙ hP houtU
          (by omega : 5 ≤ P.length) hhead hlast hXuniq j (by omega) hfar
          (by
            intro t ht hjt htlast htY
            have := (hminmax t ht (by omega) htY).2
            omega)
          hYj hpₙY ⟨0, h0lt, by omega, by simpa [hp0] using hp₁Y⟩
      · have hjNear : j = P.length - 2 := by
          have hjNotLast : j < P.length - 1 := by
            by_contra hc
            have heq : j = P.length - 1 := by omega
            apply hpₙY
            rw [← hpn]
            simpa [heq] using hYj
          omega
        rw [hjNear]
        exact ⟨0, by omega⟩
    rw [Nat.odd_iff] at hlineOdd ⊢
    rw [PathBasics.pathLength_eq, Nat.even_iff] at hevenP
    omega
  have h184 := _root_.PaperLib.PerfectGraph.Statements.S18.SPGT.thm_18_4 G hG X Y P hopt.1
  have hIdx3 : 3 ≤ (Thm183EdgeCount.YEdgeIdx G Y P).ncard := by
    rw [← Thm183EdgeCount.yEdges_ncard_eq_index_ncard hP]
    exact h184.1.2
  obtain ⟨a, ha, ha2, haOdd, haNe, haY⟩ : ∃ (a : ℕ) (ha : a < P.length),
      2 ≤ a ∧ Odd a ∧ a ≠ P.length - 2 ∧ VertexComplete G (P[a]'ha) Y := by
    by_contra hnone
    push Not at hnone
    have hsub : Thm183EdgeCount.YEdgeIdx G Y P ⊆
        ({P.length - 3, P.length - 2} : Set ℕ) := by
      intro t ht
      obtain ⟨ht1, htY, ht1Y⟩ := ht
      rcases Nat.even_or_odd t with htEven | htOdd
      · have htpos : 0 < t := by
          by_contra hc
          have ht0 : t = 0 := by omega
          subst t
          exact hP1Y ht1 ht1Y
        have ht1Odd : Odd (t + 1) := by
          rw [Nat.even_iff] at htEven
          rw [Nat.odd_iff]
          omega
        have heq : t + 1 = P.length - 2 := by
          by_contra hne
          exact hnone (t + 1) ht1 (by omega) ht1Odd hne ht1Y
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
        exact Or.inl (by omega)
      · have ht2 : 2 ≤ t := by
          by_contra hc
          have ht1eq : t = 1 := by
            rw [Nat.odd_iff] at htOdd
            omega
          subst t
          exact hP1Y (by omega) htY
        have heq : t = P.length - 2 := by
          by_contra hne
          exact hnone t (by omega) ht2 htOdd hne htY
        simp [heq]
    have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
    have hpair : ({P.length - 3, P.length - 2} : Set ℕ).ncard ≤ 2 := by
      calc
        ({P.length - 3, P.length - 2} : Set ℕ).ncard ≤
            ({P.length - 2} : Set ℕ).ncard + 1 := Set.ncard_insert_le _ _
        _ = 2 := by simp
    omega
  have hjlast : j < P.length - 1 := by
    by_contra hc
    have hjEq : j = P.length - 1 := by omega
    apply hpₙY
    rw [← hpn]
    simpa only [depIndex P hjEq hj hnlt] using hYj
  have hclaim6 : ¬ G.Adj v pₙ := by
    intro hvpn
    have haj : a ≤ j := (hminmax a ha (by omega) haY).2
    have hjaEven : Even (j - a) := by
      rw [Nat.even_iff]
      rw [Nat.odd_iff] at haOdd hjOdd
      omega
    let R : List V := (P.drop a).take (j - a + 1)
    have hRfrom : IsPathFrom G R (P[a]'ha) (P[j]'hj) := by
      simpa [R] using isPathFrom_slice_le hP haj hj
    have hRinf : R <:+: P := Thm185Helpers.slice_infix P a (j - a + 1)
    have hRlen : pathLength R = j - a := by
      rw [PathBasics.pathLength_eq]
      dsimp [R]
      rw [PathBasics.length_slice P haj hj]
      omega
    have hRedgeEven : Even {e : Sym2 V | ∃ u ∈ R, ∃ w ∈ R,
        e = s(u, w) ∧ EdgeComplete G Y u w}.ncard := by
      have h23 := (_root_.PaperLib.PerfectGraph.Statements.S02.SPGT.thm_2_3 G hBerge Y hYanti P
        (Or.inl hP) (fun z hz hzy => houtU z hz (Or.inr hzy))).1 R
        (P[a]'ha) (P[j]'hj) (Or.inl ⟨hP, hRinf⟩) hRfrom haY hYj
      rcases h23 with hpar | hOnly
      · rw [Nat.even_iff]
        rw [Nat.even_iff] at hjaEven
        calc
          {e : Sym2 V | ∃ u ∈ R, ∃ w ∈ R,
              e = s(u, w) ∧ EdgeComplete G Y u w}.ncard % 2 = pathLength R % 2 := hpar
          _ = (j - a) % 2 := by rw [hRlen]
          _ = 0 := hjaEven
      · exfalso
        have hp0Only := hOnly p₁ (PathBasics.head_mem hhead) hp₁Y
        rcases hp0Only with he | he
        · rw [← hp0] at he
          have := hnd.getElem_inj_iff.mp he
          omega
        · rw [← hp0] at he
          have := hnd.getElem_inj_iff.mp he
          omega
    let T : List V := (P.drop a).take ((P.length - 1) - a + 1)
    have hTfrom : IsPathFrom G T (P[a]'ha) pₙ := by
      have haLast : a < P.length - 1 := lt_of_le_of_lt haj hjlast
      have hs := PathBasics.isPathFrom_slice hP haLast hnlt
      rw [hpn] at hs
      simpa [T] using hs
    have hTlen : pathLength T = (P.length - 1) - a := by
      rw [PathBasics.pathLength_eq]
      dsimp [T]
      rw [PathBasics.length_slice P (by omega) hnlt]
      omega
    have hTodd : Odd (pathLength T) := by
      rw [hTlen, Nat.odd_iff]
      rw [PathBasics.pathLength_eq, Nat.even_iff] at hevenP
      rw [Nat.odd_iff] at haOdd
      omega
    have hTlong : 1 < pathLength T := by
      have haN3 : a ≤ P.length - 3 := by omega
      rw [hTlen]
      omega
    have hTedgeEq : {e : Sym2 V | ∃ u ∈ T, ∃ w ∈ T,
          e = s(u, w) ∧ EdgeComplete G Y u w} =
        {e : Sym2 V | ∃ u ∈ R, ∃ w ∈ R,
          e = s(u, w) ∧ EdgeComplete G Y u w} := by
      ext e
      constructor
      · rintro ⟨u, hu, w, hw, rfl, huw, huY, hwY⟩
        obtain ⟨tu, htu, hatu, -, rfl⟩ :=
          (PathBasics.mem_slice_iff P (show a ≤ P.length - 1 by omega) hnlt).mp hu
        obtain ⟨tw, htw, hatw, -, rfl⟩ :=
          (PathBasics.mem_slice_iff P (show a ≤ P.length - 1 by omega) hnlt).mp hw
        have htuj : tu ≤ j := (hminmax tu htu (by omega) huY).2
        have htwj : tw ≤ j := (hminmax tw htw (by omega) hwY).2
        exact ⟨_, (PathBasics.mem_slice_iff P haj hj).mpr ⟨tu, htu, hatu, htuj, rfl⟩,
          _, (PathBasics.mem_slice_iff P haj hj).mpr ⟨tw, htw, hatw, htwj, rfl⟩,
          rfl, huw, huY, hwY⟩
      · rintro ⟨u, hu, w, hw, rfl, huw, huY, hwY⟩
        obtain ⟨tu, htu, hatu, htuj, rfl⟩ := (PathBasics.mem_slice_iff P haj hj).mp hu
        obtain ⟨tw, htw, hatw, htwj, rfl⟩ := (PathBasics.mem_slice_iff P haj hj).mp hw
        exact ⟨_, (PathBasics.mem_slice_iff P (show a ≤ P.length - 1 by omega) hnlt).mpr
            ⟨tu, htu, hatu, by omega, rfl⟩,
          _, (PathBasics.mem_slice_iff P (show a ≤ P.length - 1 by omega) hnlt).mpr
            ⟨tw, htw, hatw, by omega, rfl⟩, rfl, huw, huY, hwY⟩
    have hXvanti : AnticonnectedSet G (X ∪ {v}) :=
      ConnectedSetUnionAttach.connectedSet_union_singleton (G := Gᶜ) hXanti
        ⟨x0, hx0X, ⟨(fun he => hvNotX (he ▸ hx0X)), hvx0⟩⟩
    have hToutY : ∀ z ∈ T, z ∉ Y := by
      intro z hz hzY
      exact houtU z (List.drop_subset _ _ (List.take_subset _ _ hz)) (Or.inr hzY)
    have hToutXv : ∀ z ∈ T, z ∉ X ∪ {v} := by
      intro z hz hzXv
      rcases hzXv with hzX | hzv
      · exact houtU z (List.drop_subset _ _ (List.take_subset _ _ hz)) (Or.inl hzX)
      · rw [Set.mem_singleton_iff] at hzv
        exact hvP (hzv ▸ List.drop_subset _ _ (List.take_subset _ _ hz))
    have hTXuniq : ∀ z ∈ T, VertexComplete G z X ↔ z = pₙ := by
      intro z hz
      have hzP := List.drop_subset a P (List.take_subset _ (P.drop a) hz)
      constructor
      · intro hzX
        rcases (hXuniq z hzP).mp hzX with hz1 | hzn
        · obtain ⟨t, ht, hat, -, heq⟩ :=
            (PathBasics.mem_slice_iff P (show a ≤ P.length - 1 by omega) hnlt).mp hz
          rw [← hp0] at hz1
          have := hnd.getElem_inj_iff.mp (heq.trans hz1)
          omega
        · exact hzn
      · rintro rfl
        exact hpₙX
    have hTXvuniq : ∀ z ∈ T, VertexComplete G z (X ∪ {v}) ↔ z = pₙ := by
      intro z hz
      constructor
      · intro hzXv
        have hzX : VertexComplete G z X := fun x hx => hzXv x (Or.inl hx)
        exact (hTXuniq z hz).mp hzX
      · rintro rfl
        intro z hz
        rcases hz with hzX | hzv
        · exact hpₙX z hzX
        · rw [Set.mem_singleton_iff] at hzv
          subst z
          exact hvpn.symm
    have hp1notT : p₁ ∉ T := by
      intro hz
      obtain ⟨t, ht, hat, -, heq⟩ :=
        (PathBasics.mem_slice_iff P (show a ≤ P.length - 1 by omega) hnlt).mp hz
      rw [← hp0] at heq
      have := hnd.getElem_inj_iff.mp heq
      omega
    have hp1outYXv : p₁ ∉ Y ∪ (X ∪ {v}) := by
      rintro (hy | hx | hv)
      · exact houtU p₁ (PathBasics.head_mem hhead) (Or.inr hy)
      · exact houtU p₁ (PathBasics.head_mem hhead) (Or.inl hx)
      · rw [Set.mem_singleton_iff] at hv
        exact hvP (hv ▸ PathBasics.head_mem hhead)
    have hp1compYXv : VertexComplete G p₁ (Y ∪ (X ∪ {v})) := by
      intro z hz
      rcases hz with hzY | hzX | hzv
      · exact hp₁Y z hzY
      · exact hp₁X z hzX
      · rw [Set.mem_singleton_iff] at hzv
        subst z
        exact hv0.symm
    have hp1antiT : VertexAnticomplete G p₁ {z : V | z ∈ T} := by
      intro z hz
      obtain ⟨t, ht, hat, -, rfl⟩ :=
        (PathBasics.mem_slice_iff P (show a ≤ P.length - 1 by omega) hnlt).mp hz
      rw [← hp0]
      exact PathBasics.path_not_adj_of_gap hP h0lt ht (by omega) (by omega)
    have hTedgeEven : Even {e : Sym2 V | ∃ u ∈ T, ∃ w ∈ T,
        e = s(u, w) ∧ EdgeComplete G Y u w}.ncard := by
      rw [hTedgeEq]
      exact hRedgeEven
    exact PaperLib.PerfectGraph.ProofLemmas.Thm185Claim6Bridge.even_complete_edges_absurd
      G hG Y X hXY.symm hYne hXne hYanti hXanti
      (fun y hy x hx => (hcompl x hx y hy).symm) v
      (fun h => h.elim (fun hy => hvXY (Or.inr hy)) (fun hx => hvXY (Or.inl hx)))
      hvY hvX hXvanti
      (by simpa [Yv, Set.union_assoc, Set.union_left_comm, Set.union_comm] using hXYvanti)
      T (P[a]'ha) pₙ hTfrom.1 hTodd hTlong hTfrom.2.1 hTfrom.2.2 hToutY
      (fun z hz hzX => hToutXv z hz (Or.inl hzX))
      (fun hvT => hToutXv v hvT (Or.inr rfl)) haY hTXuniq hTXvuniq p₁
      hp1outYXv hp1notT hp1compYXv hp1antiT hTedgeEven
  have hclaim7 : ∀ (m : ℕ) (hm : m < P.length), G.Adj v (P[m]'hm) →
      ∀ S : List V, IsAntipathFrom G S v (P[m]'hm) →
        (∀ z ∈ SPGT.interior S, z ∈ Y) → Odd (pathLength S) → False := by
    intro m hm hvm SY hSY hSYint hSYodd
    have hmpos : 0 < m := by
      by_contra hc
      have hm0 : m = 0 := by omega
      have hpm0 : P[m]'hm = p₁ := (depIndex P hm0 hm h0lt).trans hp0
      have hSYne1 : pathLength SY ≠ 1 := by
        intro hlen1
        have hadjc := PathBasics.isPathFrom_ends_adj_of_length_one hSY hlen1
        rw [SimpleGraph.compl_adj] at hadjc
        exact hadjc.2 (by rw [hpm0]; exact hv0)
      have hSYlen3 : 3 ≤ pathLength SY := by
        obtain ⟨r, hr⟩ := hSYodd
        omega
      have hlen4 : 4 ≤ SY.length := by rw [PathBasics.pathLength_eq] at hSYlen3; omega
      have hpen : SY[SY.length - 2]'(by omega) ∈ SPGT.interior SY :=
        PathBasics.getElem_mem_interior hSY.1 (by omega) (by omega) (by omega)
      have hpenY := hSYint _ hpen
      have hadjc : Gᶜ.Adj (SY[SY.length - 2]'(by omega))
          (SY[SY.length - 1]'(by omega)) :=
        by
          have hadj := PathBasics.path_adj_succ hSY.1 (i := SY.length - 2) (by omega)
          have heq : SY[SY.length - 2 + 1]'(by omega) =
              SY[SY.length - 1]'(by omega) := depIndex SY (by omega) (by omega) (by omega)
          rwa [heq] at hadj
      have hlastSY : SY[SY.length - 1]'(by omega) = p₁ := by
        have he := PathBasics.getElem_last_of_getLast? hSY.2.2 (by omega)
        simpa [hpm0] using he
      rw [hlastSY, SimpleGraph.compl_adj] at hadjc
      exact hadjc.2 (hp₁Y _ hpenY).symm
    have hmlast : m < P.length - 1 := by
      by_contra hc
      have hmeq : m = P.length - 1 := by omega
      apply hclaim6
      rw [← hpn]
      simpa [hmeq] using hvm
    have hpmNotX : P[m]'hm ∉ X := hPoutX _ (List.getElem_mem hm)
    have hpmNotY : P[m]'hm ∉ Y := fun hy => houtU _ (List.getElem_mem hm) (Or.inr hy)
    have hpmX : ¬ VertexComplete G (P[m]'hm) X := by
      intro hc
      rcases (hXuniq _ (List.getElem_mem hm)).mp hc with he | he
      · rw [← hp0] at he
        have := hnd.getElem_inj_iff.mp he
        omega
      · rw [← hpn] at he
        have := hnd.getElem_inj_iff.mp he
        omega
    have miss_of_not_complete : ∀ {z : V} {A : Set V},
        ¬ VertexComplete G z A → ∃ x ∈ A, ¬ G.Adj z x := by
      intro z A hn
      by_contra hc
      push Not at hc
      exact hn hc
    obtain ⟨SX, hSX, hSXint⟩ :=
      InducedPathExtraction.exists_antipath_interior_in hXanti hvNotX hpmNotX
        (miss_of_not_complete hvX) (miss_of_not_complete hpmX)
    have hpar := AntiholeCompletion.even_add_pathLength_of_two_antipaths
      hBerge hXY hcompl hvm hvNotX hpmNotX hvNotY hpmNotY
      hSY hSYint hSX hSXint
    have hSXodd : Odd (pathLength SX) := by
      rw [Nat.even_iff] at hpar
      rw [Nat.odd_iff] at hSYodd ⊢
      omega
    have hmNear : m = P.length - 2 := by
      by_contra hne
      have hmGap : m + 2 ≤ P.length - 1 := by omega
      have hpnm : ¬ G.Adj pₙ (P[m]'hm) := by
        rw [← hpn]
        exact PathBasics.path_not_adj_of_gap hP hnlt hm (by omega) (by omega)
      have hpnv : ¬ G.Adj pₙ v := fun hadj => hclaim6 hadj.symm
      have hpnnv : pₙ ≠ v := by
        intro he
        exact hvP (by rw [← he]; exact PathBasics.getLast_mem hlast)
      have hpnmne : pₙ ≠ P[m]'hm := by
        rw [← hpn]
        exact PathBasics.path_ne_of_ne_index hP hnlt hm (by omega)
      have hSXeven := AntiholeCompletion.even_pathLength_of_witness hBerge hvm hpₙX
        hpnv hpnm hpnnv hpnmne hSX hSXint
      exact (Nat.not_even_iff_odd.mpr hSXodd) hSXeven
    have hmOdd : Odd m := by
      rw [hmNear, Nat.odd_iff]
      rw [PathBasics.pathLength_eq, Nat.even_iff] at hevenP
      omega
    have hcoverY : ∀ z : V, VertexComplete G z Y →
        G.Adj z v ∨ G.Adj z (P[m]'hm) := by
      intro z hzY
      by_cases hzv : z = v
      · subst z
        exact Or.inr hvm
      by_cases hzm : z = P[m]'hm
      · subst z
        exact Or.inl hvm.symm
      by_contra hnone
      push Not at hnone
      have heven := AntiholeCompletion.even_pathLength_of_witness hBerge hvm hzY
        hnone.1 hnone.2 hzv hzm hSY hSYint
      exact (Nat.not_even_iff_odd.mpr hSYodd) heven
    have hvj : G.Adj v (P[j]'hj) := by
      rcases hcoverY _ hYj with hjv | hjm
      · exact hjv.symm
      · by_cases hjmEq : j = m
        · simpa [hjmEq] using hvm
        · have hidx := (PathBasics.path_adj_iff hP hj hm).mp hjm
          rw [Nat.odd_iff] at hjOdd hmOdd
          omega
    have hjNotN1 : j ≠ P.length - 2 := by
      intro he
      apply hclaim5
      intro z hz
      rcases hz with hzY | hzv
      · have := hYj z hzY
        simpa [he] using this
      · rw [Set.mem_singleton_iff] at hzv
        subst z
        simpa [he] using hvj.symm
    have hjGap : j + 3 ≤ P.length - 1 := by
      have hjLast : j < P.length - 1 := by
        by_contra hc
        have he : j = P.length - 1 := by omega
        apply hpₙY
        rw [← hpn]
        simpa [he] using hYj
      rw [Nat.odd_iff] at hjOdd
      rw [PathBasics.pathLength_eq, Nat.even_iff] at hevenP
      omega
    let U : List V := (P.drop j).take ((P.length - 1) - j + 1)
    let RY : List V := U.reverse
    have hUfrom : IsPathFrom G U (P[j]'hj) pₙ := by
      have hs := PathBasics.isPathFrom_slice hP (show j < P.length - 1 by omega) hnlt
      rw [hpn] at hs
      simpa [U] using hs
    have hRYfrom : IsPathFrom G RY pₙ (P[j]'hj) := by
      simpa [RY] using PathBasics.isPathFrom_reverse hUfrom
    have hRYlen : pathLength RY = (P.length - 1) - j := by
      rw [show RY = U.reverse by rfl, PathBasics.pathLength_reverse,
        PathBasics.pathLength_eq]
      dsimp [U]
      rw [PathBasics.length_slice P (by omega) hnlt]
      omega
    have hRYodd : Odd (pathLength RY) := by
      rw [hRYlen, Nat.odd_iff]
      rw [PathBasics.pathLength_eq, Nat.even_iff] at hevenP
      rw [Nat.odd_iff] at hjOdd
      omega
    have hRYlong : 1 < pathLength RY := by rw [hRYlen]; omega
    have hRYoutX : ∀ z ∈ RY, z ∉ X := by
      intro z hz
      exact hPoutX z (List.drop_subset _ _ (List.take_subset _ _ (List.mem_reverse.mp hz)))
    have hRYoutYv : ∀ z ∈ RY, z ∉ Yv := by
      intro z hz
      exact hPoutYv z (List.drop_subset _ _ (List.take_subset _ _ (List.mem_reverse.mp hz)))
    have hRYXfirst : ∀ z ∈ RY, VertexComplete G z X ↔ z = pₙ := by
      intro z hz
      have hzU := List.mem_reverse.mp hz
      have hzP := List.drop_subset j P (List.take_subset _ (P.drop j) hzU)
      constructor
      · intro hzX
        rcases (hXuniq z hzP).mp hzX with hz1 | hzn
        · obtain ⟨t, ht, hjt, -, heq⟩ :=
            (PathBasics.mem_slice_iff P (show j ≤ P.length - 1 by omega) hnlt).mp hzU
          rw [← hp0] at hz1
          have := hnd.getElem_inj_iff.mp (heq.trans hz1)
          omega
        · exact hzn
      · rintro rfl
        exact hpₙX
    have hRYYvlast : ∀ z ∈ RY, VertexComplete G z Yv ↔ z = P[j]'hj := by
      intro z hz
      have hzU := List.mem_reverse.mp hz
      constructor
      · intro hzYv
        obtain ⟨t, ht, hjt, -, rfl⟩ :=
          (PathBasics.mem_slice_iff P (show j ≤ P.length - 1 by omega) hnlt).mp hzU
        have htY : VertexComplete G (P[t]'ht) Y := fun y hy => hzYv y (Or.inl hy)
        have htj := (hminmax t ht (by omega) htY).2
        have heq : t = j := by omega
        exact depIndex P heq ht hj
      · rintro rfl
        intro z hz
        rcases hz with hzY | hzv
        · exact hYj z hzY
        · rw [Set.mem_singleton_iff] at hzv
          subst z
          exact hvj.symm
    have hp1notRY : p₁ ∉ RY := by
      intro hz
      have hzU := List.mem_reverse.mp hz
      obtain ⟨t, ht, hjt, -, heq⟩ :=
        (PathBasics.mem_slice_iff P (show j ≤ P.length - 1 by omega) hnlt).mp hzU
      rw [← hp0] at heq
      have := hnd.getElem_inj_iff.mp heq
      omega
    have hp1outXYv : p₁ ∉ X ∪ Yv := by
      rintro (hx | hyv)
      · exact hPoutX p₁ (PathBasics.head_mem hhead) hx
      · exact hPoutYv p₁ (PathBasics.head_mem hhead) hyv
    have hp1compXYv : VertexComplete G p₁ (X ∪ Yv) := by
      intro z hz
      rcases hz with hzX | hzYv
      · exact hp₁X z hzX
      · exact hp₁Yv z hzYv
    have hp1antiRY : VertexAnticomplete G p₁ {z : V | z ∈ RY} := by
      intro z hz
      have hzU := List.mem_reverse.mp hz
      obtain ⟨t, ht, hjt, -, rfl⟩ :=
        (PathBasics.mem_slice_iff P (show j ≤ P.length - 1 by omega) hnlt).mp hzU
      rw [← hp0]
      exact PathBasics.path_not_adj_of_gap hP h0lt ht (by omega) (by omega)
    have hUlong : 1 < pathLength U := by
      simpa [RY, PathBasics.pathLength_reverse] using hRYlong
    have hUoutYv : ∀ z ∈ U, z ∉ Yv := by
      intro z hz
      exact hPoutYv z (List.drop_subset _ _ (List.take_subset _ _ hz))
    have hUoutX : ∀ z ∈ U, z ∉ X := by
      intro z hz
      exact hPoutX z (List.drop_subset _ _ (List.take_subset _ _ hz))
    have hUXlast : ∀ z ∈ U, VertexComplete G z X ↔ z = pₙ := by
      intro z hz
      apply hRYXfirst z
      simpa [RY] using List.mem_reverse.mpr hz
    have hjYv : VertexComplete G (P[j]'hj) Yv := by
      intro z hz
      rcases hz with hzY | hzv
      · exact hYj z hzY
      · rw [Set.mem_singleton_iff] at hzv
        subst z
        exact hvj.symm
    have hUlast1 : U.dropLast.getLast? =
        some (P[P.length - 2]'(by omega)) := by
      dsimp [U]
      rw [PaperLib.PerfectGraph.ProofLemmas.Thm182DropLastIndex.dropLast_getLast?_eq _ (by
        simp only [List.length_take, List.length_drop]
        omega)]
      congr 1
      simp only [List.getElem_take, List.getElem_drop, List.length_take, List.length_drop]
      congr 1; omega
    have hp1notU : p₁ ∉ U := by
      intro hz
      apply hp1notRY
      simpa [RY] using List.mem_reverse.mpr hz
    have hp1antiU : VertexAnticomplete G p₁ {z : V | z ∈ U} := by
      intro z hz
      apply hp1antiRY z
      simpa [RY] using List.mem_reverse.mpr hz
    have hpₙNotYv : ¬ VertexComplete G pₙ Yv := by
      intro hpₙYv
      exact hpₙY (fun y hy => hpₙYv y (Or.inl hy))
    have hnot :=
      Thm185TripleRRReduction.penultimate_not_adj_of_two_edge_antipath
        G hG U (P[j]'hj) (P[P.length - 2]'(by omega)) pₙ hUfrom.1 hUlong
        hUfrom.2.1 hUfrom.2.2 hUlast1 Yv X hUoutYv hUoutX hYvanti hXanti
        (by simpa [Set.union_comm] using hXYvanti) hjYv hUXlast
        p₁ (by simpa [Set.union_comm] using hp1outXYv) hp1notU
        (by simpa [Set.union_comm] using hp1compXYv) hp1antiU hpₙNotYv
        x0 v hx0X (Or.inr rfl) (fun h => hclaim6 h.symm) hvx0 (hpₙX x0 hx0X)
    apply hnot
    simpa [hmNear] using hvm.symm
  have hjk : j < k := by
    by_contra hc
    have hkj : k ≤ j := by omega
    have hkLast : k < P.length - 1 := by
      by_contra hklast
      have hkeq : k = P.length - 1 := by omega
      apply hclaim6
      rw [← hpn]
      simpa [hkeq] using hvk
    have hkN2 : k ≤ P.length - 3 := by
      by_contra hc2
      have hkeq : k = P.length - 2 := by omega
      have hjeq : j = P.length - 2 := by
        have hjLast : j < P.length - 1 := by
          by_contra hc3
          have hjEq : j = P.length - 1 := by omega
          apply hpₙY
          rw [← hpn]
          simpa [hjEq] using hYj
        omega
      apply hclaim5
      intro z hz
      rcases hz with hzY | hzv
      · simpa [hkeq, hjeq] using hYj z hzY
      · rw [Set.mem_singleton_iff] at hzv
        subst z
        simpa [hkeq] using hvk.symm
    let Suf : List V := (P.drop k).take ((P.length - 1) - k + 1)
    have hSufFrom : IsPathFrom G Suf (P[k]'hk) pₙ := by
      have hs := PathBasics.isPathFrom_slice hP (show k < P.length - 1 by omega) hnlt
      rw [hpn] at hs
      simpa [Suf] using hs
    have hvSuf : v ∉ Suf := by
      intro hz
      exact hvP (List.drop_subset _ _ (List.take_subset _ _ hz))
    have hvSufOther : ∀ z ∈ Suf, z ≠ P[k]'hk → ¬ G.Adj v z := by
      intro z hz hzne hadj
      obtain ⟨t, ht, hkt, -, rfl⟩ :=
        (PathBasics.mem_slice_iff P (show k ≤ P.length - 1 by omega) hnlt).mp hz
      have htk := (hext t ht (Nat.zero_le _) ⟨ht, hadj⟩).2
      have hteq : t = k := by omega
      exact hzne (depIndex P hteq ht hk)
    have hvSufFrom : IsPathFrom G (v :: Suf) v pₙ :=
      PathAttach.isPathFrom_cons hSufFrom hvk hvSuf hvSufOther
    have hp1neV : p₁ ≠ v := by
      intro he
      exact hvP (by rw [← he]; exact PathBasics.head_mem hhead)
    have hp1notSuf : p₁ ∉ Suf := by
      intro hz
      obtain ⟨t, ht, hkt, -, heq⟩ :=
        (PathBasics.mem_slice_iff P (show k ≤ P.length - 1 by omega) hnlt).mp hz
      rw [← hp0] at heq
      have := hnd.getElem_inj_iff.mp heq
      omega
    have hp1Other : ∀ z ∈ v :: Suf, z ≠ v → ¬ G.Adj p₁ z := by
      intro z hz hzv
      rcases List.mem_cons.mp hz with rfl | hz
      · exact absurd rfl hzv
      · obtain ⟨t, ht, hkt, -, rfl⟩ :=
          (PathBasics.mem_slice_iff P (show k ≤ P.length - 1 by omega) hnlt).mp hz
        rw [← hp0]
        exact PathBasics.path_not_adj_of_gap hP h0lt ht (by omega) (by omega)
    let B : List V := p₁ :: v :: Suf
    have hBfrom : IsPathFrom G B p₁ pₙ := by
      simpa [B] using PathAttach.isPathFrom_cons hvSufFrom hv0.symm
        (by simp [hp1neV, hp1notSuf]) hp1Other
    have hBlen : B.length = P.length - k + 2 := by
      simp [B, Suf]
      omega
    have hB5 : 5 ≤ B.length := by rw [hBlen]; omega
    have hBmem : ∀ z : V, z ∈ B ↔ z = p₁ ∨ z = v ∨ z ∈ Suf := by
      intro z
      simp [B]
    have hBout : ∀ z ∈ B, z ∉ X ∧ z ∉ Y := by
      intro z hz
      rcases (hBmem z).mp hz with hz1 | hzv | hzS
      · rw [hz1]
        exact ⟨hPoutX p₁ (PathBasics.head_mem hhead),
          fun hy => houtU p₁ (PathBasics.head_mem hhead) (Or.inr hy)⟩
      · rw [hzv]
        exact ⟨hvNotX, hvNotY⟩
      · have hzP := List.drop_subset k P (List.take_subset _ (P.drop k) hzS)
        exact ⟨hPoutX z hzP, fun hy => houtU z hzP (Or.inr hy)⟩
    have hBX : ∀ z ∈ B, VertexComplete G z X ↔ (z = p₁ ∨ z = pₙ) := by
      intro z hz
      rcases (hBmem z).mp hz with hz1 | hzv | hzS
      · rw [hz1]
        simp [hp₁X, hp1nePn]
      · rw [hzv]
        constructor
        · exact fun hc => absurd hc hvX
        · rintro (he | he)
          · exact absurd he.symm hp1neV
          · exact absurd (by rw [he]; exact PathBasics.getLast_mem hlast) hvP
      · have hzP := List.drop_subset k P (List.take_subset _ (P.drop k) hzS)
        constructor
        · intro hzX
          rcases (hXuniq z hzP).mp hzX with hz1 | hzn
          · exfalso
            obtain ⟨t, ht, hkt, -, heq⟩ :=
              (PathBasics.mem_slice_iff P (show k ≤ P.length - 1 by omega) hnlt).mp hzS
            rw [← hp0] at hz1
            have := hnd.getElem_inj_iff.mp (heq.trans hz1)
            omega
          · exact Or.inr hzn
        · rintro (hz1 | hzn)
          · exfalso
            exact hp1notSuf (by simpa [hz1] using hzS)
          · exact (hXuniq z hzP).mpr (Or.inr hzn)
    have hBj : P[j]'hj ∈ B := by
      apply (hBmem _).mpr
      right; right
      exact (PathBasics.mem_slice_iff P (show k ≤ P.length - 1 by omega) hnlt).mpr
        ⟨j, hj, hkj, by omega, rfl⟩
    have hB2 : B.tail.head? = some v := by simp [B]
    have hBpw : IsPseudowheel G X Y B :=
      PseudowheelBuilder.isPseudowheel_mk hXY hXne hYne hXanti hYanti hcompl
        hBfrom hB2 hBout hB5 hBX hp₁Y ⟨P[j]'hj, hBj, (by
          intro he
          rw [← hp0] at he
          have := hnd.getElem_inj_iff.mp he
          omega), hYj⟩ hvY hpₙY
    have hsubY : {z : V | z ∈ B ∧ VertexComplete G z Y} ⊆
        {z : V | z ∈ P ∧ VertexComplete G z Y} := by
      rintro z ⟨hzB, hzY⟩
      refine ⟨?_, hzY⟩
      rcases (hBmem z).mp hzB with rfl | rfl | hzS
      · exact PathBasics.head_mem hhead
      · exact absurd hzY hvY
      · exact List.drop_subset k P (List.take_subset _ (P.drop k) hzS)
    have hiNotB : P[i]'hi ∉ B := by
      intro hzB
      rcases (hBmem _).mp hzB with he | he | hzS
      · rw [← hp0] at he
        have := hnd.getElem_inj_iff.mp he
        omega
      · exact hvP (by rw [← he]; exact List.getElem_mem hi)
      · obtain ⟨t, ht, hkt, -, he⟩ :=
          (PathBasics.mem_slice_iff P (show k ≤ P.length - 1 by omega) hnlt).mp hzS
        have := hnd.getElem_inj_iff.mp he
        omega
    exact hopt.2.1 ⟨X, Y, B, hBpw, Set.ncard_lt_ncard
      ((Set.ssubset_iff_of_subset hsubY).mpr
        ⟨P[i]'hi, ⟨List.getElem_mem hi, hYi⟩, fun hz => hiNotB hz.1⟩)
      (Set.toFinite _)⟩
  have hQodd : Odd (pathLength Q) := by
    by_contra hnotOdd
    have hQeven : Even (pathLength Q) := Nat.not_odd_iff_even.mp hnotOdd
    have hp1notQ : p₁ ∉ Q := by
      intro hz
      by_cases he : p₁ = v
      · exact hvP (by rw [← he]; exact PathBasics.head_mem hhead)
      · obtain ⟨t, ht, hit, -, heq⟩ := hQsub p₁ hz he
        rw [← hp0] at heq
        have := hnd.getElem_inj_iff.mp heq
        omega
    have hp1Qother : ∀ z ∈ Q, z ≠ v → ¬ G.Adj p₁ z := by
      intro z hz hzv
      obtain ⟨t, ht, hit, -, rfl⟩ := hQsub z hz hzv
      rw [← hp0]
      exact PathBasics.path_not_adj_of_gap hP h0lt ht (by omega) (by omega)
    let A : List V := p₁ :: Q
    have hAfrom : IsPathFrom G A p₁ q := by
      simpa [A] using PathAttach.isPathFrom_cons hQ hv0.symm hp1notQ hp1Qother
    have hAlen : pathLength A = pathLength Q + 1 := by
      rw [PathBasics.pathLength_eq, PathBasics.pathLength_eq]
      simp [A]
      omega
    have hAodd : Odd (pathLength A) := by
      rw [hAlen, Nat.odd_iff]
      rw [Nat.even_iff] at hQeven
      omega
    have hAmem : ∀ z : V, z ∈ A ↔ z = p₁ ∨ z ∈ Q := by
      intro z
      simp [A]
    have hAY : ∀ z ∈ A, VertexComplete G z Y ↔ (z = p₁ ∨ z = q) := by
      intro z hz
      rcases (hAmem z).mp hz with hz1 | hzQ
      · rw [hz1]
        constructor
        · exact fun _ => Or.inl rfl
        · rintro (_ | he)
          · exact hp₁Y
          · exfalso
            exact hp1notQ (by simpa [← he] using hqQ)
      · constructor
        · intro hzY
          exact Or.inr ((hQY z hzQ).mp hzY)
        · rintro (he | he)
          · exfalso
            exact hp1notQ (by simpa [he] using hzQ)
          · exact (hQY z hzQ).mpr he
    have hAoutY : ∀ z ∈ A, z ∉ Y := by
      intro z hz hzY
      rcases (hAmem z).mp hz with hz1 | hzQ
      · rw [hz1] at hzY
        exact houtU p₁ (PathBasics.head_mem hhead) (Or.inr hzY)
      · by_cases hzv : z = v
        · exact hvNotY (hzv ▸ hzY)
        · obtain ⟨t, ht, -, -, rfl⟩ := hQsub z hzQ hzv
          exact houtU _ (List.getElem_mem ht) (Or.inr hzY)
    have hp1q : ¬ G.Adj p₁ q := by
      obtain ⟨t, ht, hit, -, heq⟩ := hQsub q hqQ hvq.symm
      rw [← heq, ← hp0]
      exact PathBasics.path_not_adj_of_gap hP h0lt ht (by omega) (by omega)
    have hAnoedge : ¬ ∃ u ∈ A, ∃ w ∈ A, EdgeComplete G Y u w := by
      rintro ⟨u, hu, w, hw, huw, huY, hwY⟩
      rcases (hAY u hu).mp huY with rfl | rfl <;>
        rcases (hAY w hw).mp hwY with rfl | rfl
      · exact G.irrefl huw
      · exact hp1q huw
      · exact hp1q huw.symm
      · exact G.irrefl huw
    rcases _root_.PaperLib.PerfectGraph.Statements.S13.SPGT.thm_13_6 G hG.1.1 A p₁ q
        hAfrom hAodd Y (fun y hy hyA => hAoutY y hyA hy) hYanti hp₁Y hqY with hedge |
        ⟨hAthree, c, d, hInt, SY, hSY, hSYodd, hSYint⟩
    · exact hAnoedge hedge
    · have hQtwo : pathLength Q = 2 := by rw [hAlen] at hAthree; omega
      have hQlen3 : Q.length = 3 := by rw [PathBasics.pathLength_eq] at hQtwo; omega
      obtain ⟨q0, q1, q2, hQeq⟩ := PrismBasics.length_eq_three hQlen3
      have hq0 : q0 = v := by
        rw [hQeq] at hQ
        exact Option.some_injective _ hQ.2.1
      have hq2 : q2 = q := by
        rw [hQeq] at hQ
        simpa using Option.some_injective _ hQ.2.2
      have hq1 : q1 = Q[1]'hQ1lt := by simp [hQeq]
      have hAshape : A = [p₁, v, q1, q] := by
        change p₁ :: Q = [p₁, v, q1, q]
        rw [hQeq, hq0, hq2]
      have hcd : c = v ∧ d = Q[1]'hQ1lt := by
        rw [hAshape] at hInt
        change [v, q1] = [c, d] at hInt
        have hpair := List.cons.inj hInt
        have htail := List.cons.inj hpair.2
        exact ⟨hpair.1.symm, htail.1.symm.trans hq1⟩
      apply hclaim7 tQ htQ hvtQ
      · simpa [hcd.1, hcd.2, hQ1eq] using hSY
      · exact hSYint
      · exact hSYodd
  have hkEven : Even k := by
    apply Nat.not_odd_iff_even.mp
    intro hkOdd
    have hkLast : k < P.length - 1 := by
      by_contra hc
      have hkeq : k = P.length - 1 := by omega
      apply hclaim6
      rw [← hpn]
      simpa [hkeq] using hvk
    let Suf : List V := (P.drop k).take ((P.length - 1) - k + 1)
    have hSufFrom : IsPathFrom G Suf (P[k]'hk) pₙ := by
      have hs := PathBasics.isPathFrom_slice hP (show k < P.length - 1 by omega) hnlt
      rw [hpn] at hs
      simpa [Suf] using hs
    have hvSuf : v ∉ Suf := by
      intro hz
      exact hvP (List.drop_subset _ _ (List.take_subset _ _ hz))
    have hvSufOther : ∀ z ∈ Suf, z ≠ P[k]'hk → ¬ G.Adj v z := by
      intro z hz hzne hadj
      obtain ⟨t, ht, hkt, -, rfl⟩ :=
        (PathBasics.mem_slice_iff P (show k ≤ P.length - 1 by omega) hnlt).mp hz
      have htk := (hext t ht (Nat.zero_le _) ⟨ht, hadj⟩).2
      have hteq : t = k := by omega
      exact hzne (depIndex P hteq ht hk)
    have hvSufFrom : IsPathFrom G (v :: Suf) v pₙ :=
      PathAttach.isPathFrom_cons hSufFrom hvk hvSuf hvSufOther
    have hp1neV : p₁ ≠ v := by
      intro he
      exact hvP (by rw [← he]; exact PathBasics.head_mem hhead)
    have hp1notSuf : p₁ ∉ Suf := by
      intro hz
      obtain ⟨t, ht, hkt, -, heq⟩ :=
        (PathBasics.mem_slice_iff P (show k ≤ P.length - 1 by omega) hnlt).mp hz
      rw [← hp0] at heq
      have := hnd.getElem_inj_iff.mp heq
      omega
    have hp1Other : ∀ z ∈ v :: Suf, z ≠ v → ¬ G.Adj p₁ z := by
      intro z hz hzv
      rcases List.mem_cons.mp hz with rfl | hz
      · exact absurd rfl hzv
      · obtain ⟨t, ht, hkt, -, rfl⟩ :=
          (PathBasics.mem_slice_iff P (show k ≤ P.length - 1 by omega) hnlt).mp hz
        rw [← hp0]
        exact PathBasics.path_not_adj_of_gap hP h0lt ht (by omega) (by omega)
    let B : List V := p₁ :: v :: Suf
    have hBfrom : IsPathFrom G B p₁ pₙ := by
      simpa [B] using PathAttach.isPathFrom_cons hvSufFrom hv0.symm
        (by simp [hp1neV, hp1notSuf]) hp1Other
    have hBlen : pathLength B = (P.length - 1) - k + 2 := by
      rw [PathBasics.pathLength_eq]
      simp [B, Suf]
      omega
    have hBodd : Odd (pathLength B) := by
      rw [hBlen, Nat.odd_iff]
      rw [PathBasics.pathLength_eq, Nat.even_iff] at hevenP
      rw [Nat.odd_iff] at hkOdd
      omega
    have hBmem : ∀ z : V, z ∈ B ↔ z = p₁ ∨ z = v ∨ z ∈ Suf := by
      intro z
      simp [B]
    have hBoutX : ∀ z ∈ B, z ∉ X := by
      intro z hz
      rcases (hBmem z).mp hz with hz1 | hzv | hzS
      · rw [hz1]
        exact hPoutX p₁ (PathBasics.head_mem hhead)
      · rw [hzv]
        exact hvNotX
      · exact hPoutX z (List.drop_subset _ _ (List.take_subset _ _ hzS))
    have hBX : ∀ z ∈ B, VertexComplete G z X ↔ (z = p₁ ∨ z = pₙ) := by
      intro z hz
      rcases (hBmem z).mp hz with hz1 | hzv | hzS
      · rw [hz1]
        exact ⟨fun _ => Or.inl rfl, fun _ => hp₁X⟩
      · rw [hzv]
        exact ⟨fun hc => absurd hc hvX, by
          rintro (he | he)
          · exact absurd he.symm hp1neV
          · exact absurd (by rw [he]; exact PathBasics.getLast_mem hlast) hvP⟩
      · have hzP := List.drop_subset k P (List.take_subset _ (P.drop k) hzS)
        constructor
        · intro hzX
          rcases (hXuniq z hzP).mp hzX with hz1 | hzn
          · exfalso
            exact hp1notSuf (by simpa [hz1] using hzS)
          · exact Or.inr hzn
        · rintro (hz1 | hzn)
          · exfalso
            exact hp1notSuf (by simpa [hz1] using hzS)
          · exact (hXuniq z hzP).mpr (Or.inr hzn)
    have hBnoedge : ¬ ∃ u ∈ B, ∃ w ∈ B, EdgeComplete G X u w := by
      rintro ⟨u, hu, w, hw, huw, huX, hwX⟩
      rcases (hBX u hu).mp huX with rfl | rfl <;>
        rcases (hBX w hw).mp hwX with rfl | rfl
      · exact G.irrefl huw
      · exact pathFrom_ends_not_adj hBfrom (by rw [hBlen]; omega) huw
      · exact pathFrom_ends_not_adj hBfrom (by rw [hBlen]; omega) huw.symm
      · exact G.irrefl huw
    rcases _root_.PaperLib.PerfectGraph.Statements.S13.SPGT.thm_13_6 G hG.1.1 B p₁ pₙ
        hBfrom hBodd X (fun x hx hxB => hBoutX x hxB hx) hXanti hp₁X hpₙX with hedge |
        ⟨hBthree, c, d, hInt, SX, hSX, hSXodd, hSXint⟩
    · exact hBnoedge hedge
    · have hkNear : k = P.length - 2 := by rw [hBlen] at hBthree; omega
      have hBshape : B = [p₁, v, P[k]'hk, pₙ] := by
        have hSlen : Suf.length = 2 := by
          dsimp [Suf]
          rw [PathBasics.length_slice P (show k ≤ P.length - 1 by omega) hnlt]
          omega
        obtain ⟨s0, s1, hSeq⟩ := PathGlue.length_eq_two hSlen
        have hs0 : s0 = P[k]'hk := by
          have hh := hSufFrom.2.1
          rw [hSeq] at hh
          exact Option.some_injective _ hh
        have hs1 : s1 = pₙ := by
          have hh := hSufFrom.2.2
          rw [hSeq] at hh
          simpa using Option.some_injective _ hh
        simp [B, hSeq, hs0, hs1]
      have hcd : c = v ∧ d = P[k]'hk := by
        rw [hBshape] at hInt
        change [v, P[k]'hk] = [c, d] at hInt
        have hpair := List.cons.inj hInt
        have htail := List.cons.inj hpair.2
        exact ⟨hpair.1.symm, htail.1.symm⟩
      have hPkNotY : ¬ VertexComplete G (P[k]'hk) Y := by
        intro hkY
        apply hclaim5
        intro z hz
        rcases hz with hzY | hzv
        · simpa [hkNear] using hkY z hzY
        · rw [Set.mem_singleton_iff] at hzv
          subst z
          simpa [hkNear] using hvk.symm
      obtain ⟨SY, hSY, hSYint⟩ :=
        InducedPathExtraction.exists_antipath_interior_in hYanti hvNotY
          (fun hy => houtU _ (List.getElem_mem hk) (Or.inr hy))
          (by
            by_contra hc
            push Not at hc
            exact hvY hc)
          (by
            by_contra hc
            push Not at hc
            exact hPkNotY hc)
      have hpar := AntiholeCompletion.even_add_pathLength_of_two_antipaths
        hBerge hXY hcompl hvk hvNotX (hPoutX _ (List.getElem_mem hk))
        hvNotY (fun hy => houtU _ (List.getElem_mem hk) (Or.inr hy))
        hSY hSYint (by simpa [hcd.1, hcd.2] using hSX) hSXint
      have hSYodd : Odd (pathLength SY) := by
        rw [Nat.even_iff] at hpar
        rw [Nat.odd_iff] at hSXodd ⊢
        omega
      exact hclaim7 k hk hvk SY hSY hSYint hSYodd
  have hkLast : k < P.length - 1 := by
    by_contra hc
    have hkeq : k = P.length - 1 := by omega
    apply hclaim6
    rw [← hpn]
    simpa [hkeq] using hvk
  let Suf : List V := (P.drop k).take ((P.length - 1) - k + 1)
  have hSufFrom : IsPathFrom G Suf (P[k]'hk) pₙ := by
    have hs := PathBasics.isPathFrom_slice hP (show k < P.length - 1 by omega) hnlt
    rw [hpn] at hs
    simpa [Suf] using hs
  have hQrev : IsPathFrom G Q.reverse q v := PathBasics.isPathFrom_reverse hQ
  have hQSdisj : ∀ z ∈ Q.reverse, z ∉ Suf := by
    intro z hzQ hzS
    have hzQ' := List.mem_reverse.mp hzQ
    by_cases hzv : z = v
    · exact hvP (hzv ▸ List.drop_subset _ _ (List.take_subset _ _ hzS))
    · obtain ⟨t, ht, hit, htj, heq⟩ := hQsub z hzQ' hzv
      obtain ⟨s, hs, hks, -, heq'⟩ :=
        (PathBasics.mem_slice_iff P (show k ≤ P.length - 1 by omega) hnlt).mp hzS
      have := hnd.getElem_inj_iff.mp (heq.trans heq'.symm)
      omega
  have hQScross : ∀ x ∈ Q.reverse, ∀ z ∈ Suf,
      G.Adj x z ↔ (x = v ∧ z = P[k]'hk) := by
    intro x hxQ z hzS
    have hxQ' := List.mem_reverse.mp hxQ
    obtain ⟨s, hs, hks, -, heqS⟩ :=
      (PathBasics.mem_slice_iff P (show k ≤ P.length - 1 by omega) hnlt).mp hzS
    by_cases hxv : x = v
    · subst x
      constructor
      · intro hadj
        have hsk := (hext s hs (Nat.zero_le _) ⟨hs, by rw [heqS]; exact hadj⟩).2
        have heq : s = k := by omega
        exact ⟨rfl, by rw [← heqS]; exact depIndex P heq hs hk⟩
      · rintro ⟨-, rfl⟩
        exact hvk
    · obtain ⟨t, ht, hit, htj, heqQ⟩ := hQsub x hxQ' hxv
      constructor
      · intro hadj
        exfalso
        rw [← heqQ, ← heqS] at hadj
        exact PathBasics.path_not_adj_of_gap hP ht hs (by omega) (by omega) hadj
      · rintro ⟨he, -⟩
        exact absurd he hxv
  let R : List V := Q.reverse ++ Suf
  have hRfrom : IsPathFrom G R q pₙ := by
    simpa [R] using PathGlue.glue_path hQrev hSufFrom hQSdisj hQScross
  have hSufLen : Suf.length = (P.length - 1) - k + 1 := by
    dsimp [Suf]
    rw [PathBasics.length_slice P (show k ≤ P.length - 1 by omega) hnlt]
  have hRlen : pathLength R = pathLength Q + 1 + ((P.length - 1) - k) := by
    rw [PathBasics.pathLength_eq, PathBasics.pathLength_eq]
    simp [R, hSufLen]
    omega
  have hReven : Even (pathLength R) := by
    rw [hRlen, Nat.even_iff]
    rw [Nat.odd_iff] at hQodd
    rw [Nat.even_iff] at hkEven hevenP
    rw [PathBasics.pathLength_eq] at hevenP
    omega
  have hRlong : 2 < pathLength R := by rw [hRlen]; omega
  have hRmem : ∀ z : V, z ∈ R ↔ z ∈ Q ∨ z ∈ Suf := by
    intro z
    simp [R]
  have hRX : ∀ z ∈ R, VertexComplete G z X ↔ z = pₙ := by
    intro z hz
    rcases (hRmem z).mp hz with hzQ | hzS
    · constructor
      · intro hzX
        by_cases hzv : z = v
        · exact absurd (hzv ▸ hzX) hvX
        · obtain ⟨t, ht, hit, htj, rfl⟩ := hQsub z hzQ hzv
          rcases (hXuniq _ (List.getElem_mem ht)).mp hzX with hp | hn
          · rw [← hp0] at hp
            have := hnd.getElem_inj_iff.mp hp
            omega
          · rw [← hpn] at hn
            have := hnd.getElem_inj_iff.mp hn
            omega
      · intro hzp
        exfalso
        have hpnQrev : pₙ ∈ Q.reverse := List.mem_reverse.mpr (by
          simpa [hzp] using hzQ)
        exact hQSdisj pₙ hpnQrev (PathBasics.getLast_mem hSufFrom.2.2)
    · have hzP := List.drop_subset k P (List.take_subset _ (P.drop k) hzS)
      constructor
      · intro hzX
        rcases (hXuniq z hzP).mp hzX with hz1 | hzn
        · exfalso
          obtain ⟨t, ht, hkt, -, heq⟩ :=
            (PathBasics.mem_slice_iff P (show k ≤ P.length - 1 by omega) hnlt).mp hzS
          rw [← hp0] at hz1
          have := hnd.getElem_inj_iff.mp (heq.trans hz1)
          omega
        · exact hzn
      · rintro rfl
        exact hpₙX
  have hRY : ∀ z ∈ R, VertexComplete G z Y ↔ z = q := by
    intro z hz
    rcases (hRmem z).mp hz with hzQ | hzS
    · exact hQY z hzQ
    · constructor
      · intro hzY
        obtain ⟨t, ht, hkt, -, rfl⟩ :=
          (PathBasics.mem_slice_iff P (show k ≤ P.length - 1 by omega) hnlt).mp hzS
        have htj := (hminmax t ht (by omega) hzY).2
        omega
      · intro hzq
        exfalso
        have hqS : q ∈ Suf := by simpa [hzq] using hzS
        exact hQSdisj q (List.mem_reverse.mpr hqQ) hqS
  have hRout : ∀ z ∈ R, z ∉ X ∪ Y := by
    intro z hz hxy
    rcases (hRmem z).mp hz with hzQ | hzS
    · by_cases hzv : z = v
      · exact hvXY (hzv ▸ hxy)
      · obtain ⟨t, ht, -, -, rfl⟩ := hQsub z hzQ hzv
        exact houtU _ (List.getElem_mem ht) hxy
    · exact houtU z (List.drop_subset _ _ (List.take_subset _ _ hzS)) hxy
  have h137 := _root_.PaperLib.PerfectGraph.Statements.S13.SPGT.thm_13_7 G hG.1.1 Y X
    (Disjoint.symm hXY) hYne hXne hYanti hXanti
    (fun y hy x hx => (hcompl x hx y hy).symm) R q pₙ hRfrom.1 hReven
    (by rw [hRlen]; omega) hRfrom.2.1 hRfrom.2.2 hRY hRX
  exact (by obtain ⟨hRtwo, -⟩ := h137; omega)

omit [DecidableEq V] [Fintype V] in
theorem singleton_good [Finite V] (G : SimpleGraph V) (hG : InF7 G) (X Y : Set V)
    (P : List V) (p₁ pₙ v : V) (hopt : OptimalPseudowheel G X Y P)
    (hhead : P.head? = some p₁) (hlast : P.getLast? = some pₙ)
    (hvXY : v ∉ X ∪ Y) (hvP : v ∉ P) (hvY : ¬ VertexComplete G v Y) :
    VertexGood G X Y P p₁ pₙ v := by
  have := Fintype.ofFinite V
  classical
  by_cases hvX : VertexComplete G v X
  · exact xcomplete_good G hG X Y P p₁ pₙ v hopt hhead hlast hvXY hvP hvY hvX
  by_cases hv0 : G.Adj v p₁
  · exact nonx_adj_good G hG X Y P p₁ pₙ v hopt hhead hlast hvXY hvP hvY hvX hv0
  by_contra hbad
  obtain ⟨hP, -, -, -, -, -, -, -, hYex⟩ :=
    Thm185Helpers.setup G hG X Y P p₁ pₙ hopt.1 hhead hlast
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
  rcases claim2_path G hG X Y P p₁ pₙ v hopt hhead hlast hvXY hvP hvY
      i j hi hj h1i hij hYi hYj hminmax with hdone | ⟨Q, q, hQ, hQY, hQsub⟩
  · exact hbad hdone
  · exact nonX_nonadj_absurd G hG X Y P p₁ pₙ v hopt hhead hlast
      hvXY hvP hvY hvX hv0 hbad i j hi hj h1i hij hYi hYj hminmax Q q hQ hQY hQsub

omit [DecidableEq V] [Fintype V] in
theorem two_le_ncard_of_counterexample [Finite V] (G : SimpleGraph V) (hG : InF7 G) (X Y : Set V)
    (P : List V) (p₁ pₙ : V) (hopt : OptimalPseudowheel G X Y P)
    (hhead : P.head? = some p₁) (hlast : P.getLast? = some pₙ)
    (F : Set V) (hF : PaperLib.PerfectGraph.ProofLemmas.Thm186Setup.Adm G X Y P F)
    (hne : ¬ PaperLib.PerfectGraph.ProofLemmas.Thm186Setup.Good G X Y P p₁ pₙ F) :
    2 ≤ F.ncard := by
  have := Fintype.ofFinite V
  classical
  by_contra hlt
  have hp₁P : p₁ ∈ P := PathBasics.head_mem hhead
  obtain ⟨s, t, hst⟩ := List.append_of_mem hp₁P
  have hinfix : [p₁] <:+: P := ⟨s, t, by rw [hst]; simp⟩
  have hint : ∀ w ∈ SPGT.interior [p₁], ¬ VertexComplete G w Y := by
    intro w hw
    simp [SPGT.interior] at hw
  refine hne ?_
  rcases (by omega : F.ncard = 0 ∨ F.ncard = 1) with h0 | h1
  · have hFe : F = ∅ := (Set.ncard_eq_zero (Set.toFinite F)).mp h0
    subst hFe
    refine ⟨[p₁], PathBasics.isPathList_singleton G p₁, hinfix, ?_, hint, ?_⟩
    · intro w hw
      obtain ⟨-, f, hf, -⟩ := hw
      exact absurd hf (Set.notMem_empty f)
    · rintro ⟨f, hf, -⟩
      exact absurd hf (Set.notMem_empty f)
  · obtain ⟨v, rfl⟩ := Set.ncard_eq_one.mp h1
    have hv : v ∈ ({v} : Set V) := rfl
    obtain ⟨hvXY, hvP⟩ := hF.1 v hv
    have hvY := hF.2.2 v hv
    obtain ⟨q, hq1, hq2, hq3, hq4, hq5⟩ :=
      singleton_good G hG X Y P p₁ pₙ v hopt hhead hlast hvXY hvP hvY
    refine ⟨q, hq1, hq2, ?_, hq4, ?_⟩
    · intro w hw
      obtain ⟨hwP, f, hf, hadj⟩ := hw
      rw [Set.mem_singleton_iff] at hf
      subst f
      exact hq3 w hwP hadj.symm
    · rintro ⟨f, hf, hfX⟩
      rw [Set.mem_singleton_iff] at hf
      subst f
      exact hq5 hfX

end PaperLib.PerfectGraph.Thm185Singleton

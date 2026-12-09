/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.Thm186Claim2Part1
public import Mathlib
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Types.Core
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Types.Appearances
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Types.Pseudowheels
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Types.Classes
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.Thm186Setup
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.Thm186Claim1
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.Thm186FSizeTwo
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.PathBasics
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.PathGlue
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.PathAttach
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.HoleBasics
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.SubpathIsSlice
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.InducedPathExtraction
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.ConnectedSetUnionAttach
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.MinimalConnectedIsPath
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.PseudowheelBuilder
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.HoleYEdgeParity
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.Thm183EdgeCount
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.OddWheelAttachmentArcs
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.OddWheelAttachmentClaim2
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Types.RousselRubio
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Statements.S02.Thm_2_10
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Statements.S18.Thm_18_3
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Statements.S18.Thm_18_4

/-!
Part 2 of the 3 files that make up the module
`PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.Thm186Claim2`,
which is split to keep each file short. It continues
`PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.Thm186Claim2Part1`.
-/

@[expose] public section
namespace PaperLib.PerfectGraph.ProofLemmas.Thm186Claim2
open PaperLib.PerfectGraph.Types.Core PaperLib.PerfectGraph.Types.Core.SPGT
open PaperLib.PerfectGraph.Types.Appearances PaperLib.PerfectGraph.Types.Appearances.SPGT
open PaperLib.PerfectGraph.Types.Pseudowheels PaperLib.PerfectGraph.Types.Pseudowheels.SPGT
open PaperLib.PerfectGraph.Types.Classes PaperLib.PerfectGraph.Types.Classes.SPGT
open PaperLib.PerfectGraph.Types.RousselRubio PaperLib.PerfectGraph.Types.RousselRubio.SPGT
open PaperLib.PerfectGraph.ProofLemmas.Thm186Setup
variable {V : Type*} [Fintype V] [DecidableEq V]

omit [DecidableEq V] [Fintype V] in
/-- The opaque structural half of claim (2). -/
theorem exists_frame [Finite V] (G : SimpleGraph V) (hG : InF7 G) (X Y : Set V)
    (P : List V) (p₁ pₙ : V) (hopt : OptimalPseudowheel G X Y P)
    (hhead : P.head? = some p₁) (hlast : P.getLast? = some pₙ)
    (F : Set V) (hmin : MinCounterexample G X Y P p₁ pₙ F)
    (a b : ℕ) (halen : a < P.length) (hblen : b < P.length)
    (ha0 : 0 < a) (hab : a < b)
    (haatt : (P[a]'halen) ∈ attachments G F {w : V | w ∈ P})
    (hbY : VertexComplete G (P[b]'hblen) Y) :
    ∃ _fr : Frame G X Y P F a b halen, True := by
  have := Fintype.ofFinite V
  classical
  obtain ⟨⟨hXY, hXne, hYne, hXanti, hYanti, hcompl⟩, q₁, q₂, qₙ,
    ⟨hPfrom, hq₂h, hPXY, hPlen⟩, hXuniq0, hq₁Y, hother, hq₂Y, hqₙY0⟩ := hopt.1
  have hP : IsPathList G P := hPfrom.1
  have hBerge : Berge G := hG.1.1.1.1
  have hq₁ : q₁ = p₁ := Option.some_injective _ (hPfrom.2.1.symm.trans hhead)
  have hqn : qₙ = pₙ := Option.some_injective _ (hPfrom.2.2.symm.trans hlast)
  have hXuniq : ∀ v ∈ P, VertexComplete G v X ↔ (v = p₁ ∨ v = pₙ) := by
    intro v hv
    rw [← hq₁, ← hqn]
    exact hXuniq0 v hv
  have hp₁Y : VertexComplete G p₁ Y := by rw [← hq₁]; exact hq₁Y
  have hpₙY : ¬ VertexComplete G pₙ Y := by rw [← hqn]; exact hqₙY0
  have h0lt : 0 < P.length := by omega
  have hnlt : P.length - 1 < P.length := by omega
  have h1lt : 1 < P.length := by omega
  have hnd : P.Nodup := PathBasics.path_nodup hP
  have hp0 : P[0]'h0lt = p₁ := PathBasics.getElem_zero_of_head? hhead h0lt
  have hpn : P[P.length - 1]'hnlt = pₙ :=
    PathBasics.getElem_last_of_getLast? hlast h0lt
  have hp1 : P[1]'h1lt = q₂ := by
    have h := hq₂h
    rw [List.head?_eq_getElem?,
      List.getElem?_eq_getElem (show 0 < P.tail.length by simp; omega)] at h
    simpa using h
  have hFP : ∀ f ∈ F, f ∉ P := fun f hf => (hmin.1.1 f hf).2
  have hFXY : ∀ f ∈ F, f ∉ X ∪ Y := fun f hf => (hmin.1.1 f hf).1
  have hFY : ∀ f ∈ F, ¬ VertexComplete G f Y := hmin.1.2.2
  have hFconn : ConnectedSet G F := hmin.1.2.1
  have hPY : ∀ w ∈ P, w ∉ Y := fun w hw => (hPXY w hw).2
  have hFcard : 2 ≤ F.ncard :=
    Thm186FSizeTwo.two_le_ncard_of_counterexample G hG X Y P p₁ pₙ hopt hhead hlast F
      hmin.1 hmin.2.1
  -- Claim (1) supplies the target at the far end of the path through `F`.
  obtain ⟨fX, hfXF, hfXX⟩ :=
    Thm186Claim1.claim1 G hG X Y P p₁ pₙ hopt hhead hlast F hmin
  obtain ⟨-, fₐ, hfₐF, hafₐ⟩ := haatt
  have hUconn : ConnectedSet G (F ∪ {P[a]'halen}) :=
    ConnectedSetUnionAttach.connectedSet_union_singleton hFconn ⟨fₐ, hfₐF, hafₐ⟩
  obtain ⟨T, hTfrom, hTin⟩ :=
    InducedPathExtraction.exists_isPathFrom_of_connected hUconn
      (show P[a]'halen ∈ F ∪ {P[a]'halen} from Or.inr rfl)
      (show fX ∈ F ∪ {P[a]'halen} from Or.inl hfXF)
  have hTl : IsPathList G T := hTfrom.1
  have hTpos : 0 < T.length := PathBasics.path_length_pos hTl
  have hT0 : T[0]'hTpos = P[a]'halen :=
    PathBasics.getElem_zero_of_head? hTfrom.2.1 hTpos
  have hTlast : T[T.length - 1]'(by omega) = fX :=
    PathBasics.getElem_last_of_getLast? hTfrom.2.2 hTpos
  have hTaF : P[a]'halen ∉ F := fun h => hFP _ h (List.getElem_mem halen)
  have hTlen2 : 2 ≤ T.length := by
    by_contra h
    have he : (0 : ℕ) = T.length - 1 := by omega
    exact hTaF (by rw [← hT0, gidx T he hTpos (by omega), hTlast]; exact hfXF)
  have hexK : ∃ k, ∃ hk : k < T.length, 0 < k ∧ VertexComplete G (T[k]'hk) X := by
    refine ⟨T.length - 1, by omega, by omega, ?_⟩
    rw [hTlast]
    exact hfXX
  obtain ⟨hklen, hkpos, hkX⟩ := Nat.find_spec hexK
  set k : ℕ := Nat.find hexK with hkdef
  have hkmin : ∀ (i : ℕ) (hi : i < T.length), 0 < i → i < k →
      ¬ VertexComplete G (T[i]'hi) X := by
    intro i hi hi0 hik hiX
    exact Nat.find_min hexK hik ⟨hi, hi0, hiX⟩
  set Q : List V := T.take (k + 1) with hQdef
  have hQlen : Q.length = k + 1 := by rw [hQdef, List.length_take]; omega
  have hQl : IsPathList G Q := by
    rw [hQdef]
    exact PathBasics.isPathList_take hTl (by omega)
  have hQfrom : IsPathFrom G Q (P[a]'halen) (T[k]'hklen) := by
    refine ⟨hQl, ?_, ?_⟩
    · rw [hQdef, List.head?_take, ite_eq_right (by omega)]
      exact hTfrom.2.1
    · rw [hQdef, List.getLast?_take, ite_eq_right (by omega)]
      simp only [Nat.add_sub_cancel, List.getElem?_eq_getElem hklen, Option.some_or]
  have hQtailPath : IsPathList G Q.tail := by
    simpa only [List.drop_one] using PathBasics.isPathList_drop hQl (show 1 < Q.length by omega)
  have hQtailConn : ConnectedSet G {z : V | z ∈ Q.tail} :=
    InducedPathExtraction.connectedSet_setOf_mem_of_isPathList hQtailPath
  have hQtailSub : {z : V | z ∈ Q.tail} ⊆ F := by
    intro z hz
    have hzT : z ∈ T := by
      have hzQ : z ∈ Q := List.mem_of_mem_tail hz
      rw [hQdef] at hzQ
      exact List.mem_of_mem_take hzQ
    rcases hTin z hzT with hzF | hza
    · exact hzF
    · have hza' : z = P[a]'halen := by simpa using hza
      obtain ⟨l, hQlcons⟩ := List.head?_eq_some_iff.mp hQfrom.2.1
      have hQnd := PathBasics.path_nodup hQl
      rw [hQlcons, List.nodup_cons] at hQnd
      exfalso
      apply hQnd.1
      simpa [hQlcons, hza'] using hz
  have hQlastMem : T[k]'hklen ∈ Q.tail := by
    rw [hQdef]
    have hktail : k - 1 < (T.take (k + 1)).tail.length := by simp; omega
    have he : (T.take (k + 1)).tail[k - 1]'hktail = T[k]'hklen := by
      simp only [List.getElem_tail, List.getElem_take]
      exact gidx T (by omega) (by omega) hklen
    rw [← he]
    exact List.getElem_mem hktail
  have hQ1lt : 1 < Q.length := by rw [hQlen]; omega
  have hQfirstMem : Q[1]'hQ1lt ∈ Q.tail := by
    have hzero : 0 < Q.tail.length := by simp; omega
    have he : Q.tail[0]'hzero = Q[1]'hQ1lt := by simp
    rw [← he]
    exact List.getElem_mem hzero
  have hQa1 : G.Adj (P[a]'halen) (Q[1]'hQ1lt) := by
    have hadj := PathBasics.path_adj_succ hQl (show 0 + 1 < Q.length by omega)
    have hzero : Q[0]'(by omega) = P[a]'halen :=
      PathBasics.getElem_zero_of_head? hQfrom.2.1 (by omega)
    rw [hzero] at hadj
    exact hadj
  have hAdmTail : Adm G X Y P {z : V | z ∈ Q.tail} := by
    refine ⟨?_, hQtailConn, ?_⟩
    · intro z hz
      exact hmin.1.1 z (hQtailSub hz)
    · intro z hz
      exact hFY z (hQtailSub hz)
  have hTailEq : F = {z : V | z ∈ Q.tail} := by
    apply Set.Subset.antisymm ?_ hQtailSub
    by_contra hnot
    have hproper : {z : V | z ∈ Q.tail} ⊂ F :=
      (Set.ssubset_iff_subset_ne).2 ⟨hQtailSub, fun he => hnot (by rw [he])⟩
    have hcardlt : {z : V | z ∈ Q.tail}.ncard < F.ncard :=
      Set.ncard_lt_ncard hproper (Set.toFinite F)
    obtain ⟨R, hRl, hRinf, hRatt, hRint, hRend⟩ :=
      hmin.2.2 _ hAdmTail hcardlt
    have haattTail : (P[a]'halen) ∈
        attachments G {z : V | z ∈ Q.tail} {z : V | z ∈ P} :=
      ⟨List.getElem_mem halen, Q[1]'hQ1lt, hQfirstMem, hQa1⟩
    have haR : P[a]'halen ∈ R := hRatt _ haattTail
    have hkTailX : VertexComplete G (T[k]'hklen) X := hkX
    rcases hRend ⟨T[k]'hklen, hQlastMem, hkTailX⟩ with hsingle | hlastR
    · have haeq : P[a]'halen = p₁ := by
        have : P[a]'halen ∈ ({p₁} : Set V) := by rw [← hsingle]; exact haR
        simpa using this
      rw [← hp0] at haeq
      have := (List.Nodup.getElem_inj_iff hnd).mp haeq
      omega
    · have hRsub : ∀ z ∈ R, z ∈ P := by
        obtain ⟨s, t, hst⟩ := hRinf
        intro z hz
        rw [← hst]
        simp [hz]
      obtain ⟨r, hrle, hmemR, hor⟩ :=
        SubpathIsSlice.exists_index_of_subpath hP hRl hRsub
      have hidx : ∀ (t : ℕ) (ht : t < P.length), P[t]'ht ∈ R →
          r ≤ t ∧ t < r + R.length := by
        intro t ht htR
        obtain ⟨j, hj, h1, h2, h3⟩ := (hmemR _).mp htR
        have hjt : j = t := (List.Nodup.getElem_inj_iff hnd).mp h3
        subst hjt
        exact ⟨h1, h2⟩
      obtain ⟨hra, har⟩ := hidx a halen haR
      have hpnR : P[P.length - 1]'hnlt ∈ R := by rw [hpn]; exact hlastR
      obtain ⟨hrn, hnr⟩ := hidx (P.length - 1) hnlt hpnR
      have hrend : r + R.length = P.length := by omega
      have hRq : r + R.length - 1 - r + 1 = R.length := by omega
      have hrb : r < b := lt_of_le_of_lt hra hab
      have hbn : b ≠ P.length - 1 := by
        intro he
        apply hpₙY
        rw [← hpn]
        rw [gidx P he hblen hnlt] at hbY
        exact hbY
      have hbend : b < r + R.length - 1 := by omega
      have hbintSlice : P[b]'hblen ∈
          SPGT.interior ((P.drop r).take R.length) := by
        have h := PathBasics.mem_interior_slice_iff (p := P) hP
          (i := r) (j := r + R.length - 1) (by omega) (by omega)
          (x := P[b]'hblen)
        rw [hRq] at h
        exact h.mpr ⟨b, hblen, hrb, hbend, rfl⟩
      apply hRint (P[b]'hblen)
      · rcases hor with he | he
        · rw [he]
          exact hbintSlice
        · rw [← PathBasics.mem_interior_reverse, he]
          exact hbintSlice
      · exact hbY
  have hQtailF : ∀ z, z ∈ Q.tail ↔ z ∈ F := by
    intro z
    simp only [hTailEq, Set.mem_ofPred_eq]
  have hQlen3 : 3 ≤ Q.length := by
    have hcard : F.ncard ≤ Q.tail.length := by
      rw [hTailEq, ← List.coe_toFinset, Set.ncard_coe_finset]
      exact List.toFinset_card_le _
    simp only [List.length_tail] at hcard
    omega
  have hk_last : k = Q.length - 1 := by rw [hQlen]; omega
  have hQlastEq : Q[Q.length - 1]'(by omega) = T[k]'hklen := by
    have hkQ : k < Q.length := by omega
    calc
      Q[Q.length - 1]'(by omega) = Q[k]'hkQ := gidx Q hk_last.symm (by omega) hkQ
      _ = T[k]'hklen := by simp [Q]
  have hFmem : ∀ z : V, z ∈ F ↔
      ∃ (i : ℕ) (hi : i < Q.length), 1 ≤ i ∧ Q[i]'hi = z := by
    intro z
    rw [hTailEq]
    constructor
    · intro hz
      obtain ⟨j, hj, hjz⟩ := List.mem_iff_getElem.mp hz
      have hj' : j + 1 < Q.length := by
        simp only [List.length_tail] at hj
        omega
      refine ⟨j + 1, hj', by omega, ?_⟩
      rw [← hjz]
      simp
    · rintro ⟨i, hi, hi1, rfl⟩
      have hj : i - 1 < Q.tail.length := by simp; omega
      have he : Q.tail[i - 1]'hj = Q[i]'hi := by
        simp only [List.getElem_tail]
        exact gidx Q (by omega) (by omega) hi
      rw [← he]
      exact List.getElem_mem hj
  have hfkF : Q[Q.length - 1]'(by omega) ∈ F :=
    (hFmem _).mpr ⟨Q.length - 1, by omega, by omega, rfl⟩
  have hf1F : Q[1]'hQ1lt ∈ F := (hFmem _).mpr ⟨1, hQ1lt, le_rfl, rfl⟩
  have hfkX : VertexComplete G (Q[Q.length - 1]'(by omega)) X := by
    rw [hQlastEq]
    exact hkX
  have huniqueX : ∀ z ∈ F, VertexComplete G z X →
      z = Q[Q.length - 1]'(by omega) := by
    intro z hzF hzX
    obtain ⟨i, hi, hi1, rfl⟩ := (hFmem z).mp hzF
    have : ¬ i < k := by
      intro hik
      have hQiT : Q[i]'hi = T[i]'(by omega) := by simp [Q]
      exact hkmin i (by omega) (by omega) hik (by rw [hQiT] at hzX; exact hzX)
    have hieq : i = Q.length - 1 := by rw [hQlen]; omega
    exact gidx Q hieq hi (by omega)
  have hf1fk : Q[1]'hQ1lt ≠ Q[Q.length - 1]'(by omega) :=
    PathBasics.path_ne_of_ne_index hQl hQ1lt (by omega) (by omega)
  -- The two proper connected sets used in the paper are `F \ {f_k}` and `F \ {f₁}`.
  set F₁ : Set V := {z : V | z ∈ SPGT.interior Q} with hF₁def
  set F₂ : Set V := {z : V | z ∈ Q.drop 2} with hF₂def
  have hF₁sub : F₁ ⊆ F := by
    intro z hz
    rw [hF₁def] at hz
    exact hQtailSub (List.mem_of_mem_dropLast hz)
  have hF₂sub : F₂ ⊆ F := by
    intro z hz
    rw [hF₂def] at hz
    have hzTail : z ∈ Q.tail := by
      change z ∈ Q.drop 2 at hz
      have hdrop : Q.drop 2 = Q.tail.tail := by
        cases Q with
        | nil => rfl
        | cons x l => cases l <;> rfl
      have hz' : z ∈ Q.tail.tail := by rw [← hdrop]; exact hz
      exact List.mem_of_mem_tail hz'
    exact hQtailSub hzTail
  have hF₁conn : ConnectedSet G F₁ := by
    rw [hF₁def]
    exact MinimalConnectedIsPath.connectedSet_interior hQfrom
  have hF₂path : IsPathList G (Q.drop 2) := PathBasics.isPathList_drop hQl (by omega)
  have hF₂conn : ConnectedSet G F₂ := by
    rw [hF₂def]
    exact InducedPathExtraction.connectedSet_setOf_mem_of_isPathList hF₂path
  have hfkF₂ : Q[Q.length - 1]'(by omega) ∈ F₂ := by
    rw [hF₂def]
    have hi : Q.length - 1 - 2 < (Q.drop 2).length := by simp; omega
    have hiQ : 2 + (Q.length - 1 - 2) < Q.length := by
      simp only [List.length_drop] at hi
      omega
    have he : (Q.drop 2)[Q.length - 1 - 2]'hi = Q[Q.length - 1]'(by omega) := by
      simp only [List.getElem_drop]
      exact gidx Q (by omega) hiQ (by omega)
    rw [← he]
    exact List.getElem_mem hi
  have hF₂idx : ∀ (m : ℕ) (hm : m < Q.length), 2 ≤ m → Q[m]'hm ∈ F₂ := by
    intro m hm hm2
    rw [hF₂def]
    have hi : m - 2 < (Q.drop 2).length := by simp; omega
    have he : (Q.drop 2)[m - 2]'hi = Q[m]'hm := by
      simp only [List.getElem_drop]
      exact gidx Q (by omega) (by omega) hm
    rw [← he]
    exact List.getElem_mem hi
  have hf1F₁ : Q[1]'hQ1lt ∈ F₁ := by
    rw [hF₁def]
    exact PathBasics.getElem_mem_interior hQl hQ1lt (by omega) (by omega)
  have hfknotF₁ : Q[Q.length - 1]'(by omega) ∉ F₁ := by
    intro hz
    rw [hF₁def] at hz
    obtain ⟨i, hi, hi1, hi2, he⟩ := PathBasics.exists_getElem_of_mem_interior hQl hz
    have hieq : i = Q.length - 1 := (List.Nodup.getElem_inj_iff (PathBasics.path_nodup hQl)).mp he
    omega
  have hf1notF₂ : Q[1]'hQ1lt ∉ F₂ := by
    intro hz
    rw [hF₂def] at hz
    obtain ⟨i, hi, he⟩ := List.getElem_of_mem hz
    have hiQ : 2 + i < Q.length := by
      simp only [List.length_drop] at hi
      omega
    have heq : Q[2 + i]'hiQ = Q[1]'hQ1lt := by simpa using he
    have := (List.Nodup.getElem_inj_iff (PathBasics.path_nodup hQl)).mp heq
    omega
  have hF₁proper : F₁ ⊂ F :=
    (Set.ssubset_iff_subset_ne).2 ⟨hF₁sub, fun he => hfknotF₁ (by rw [he]; exact hfkF)⟩
  have hF₂proper : F₂ ⊂ F :=
    (Set.ssubset_iff_subset_ne).2 ⟨hF₂sub, fun he => hf1notF₂ (by rw [he]; exact hf1F)⟩
  have hAdm₁ : Adm G X Y P F₁ :=
    ⟨fun z hz => hmin.1.1 z (hF₁sub hz), hF₁conn,
      fun z hz => hFY z (hF₁sub hz)⟩
  have hAdm₂ : Adm G X Y P F₂ :=
    ⟨fun z hz => hmin.1.1 z (hF₂sub hz), hF₂conn,
      fun z hz => hFY z (hF₂sub hz)⟩
  obtain ⟨P₁, hP₁, hP₁inf, hP₁att, hP₁int, hP₁end⟩ :=
    hmin.2.2 F₁ hAdm₁ (Set.ncard_lt_ncard hF₁proper (Set.toFinite F))
  obtain ⟨P₂, hP₂, hP₂inf, hP₂att, hP₂int, hP₂end⟩ :=
    hmin.2.2 F₂ hAdm₂ (Set.ncard_lt_ncard hF₂proper (Set.toFinite F))
  have hP₁sub : ∀ z ∈ P₁, z ∈ P := by
    obtain ⟨s, t, hst⟩ := hP₁inf
    intro z hz
    rw [← hst]
    simp [hz]
  have hP₂sub : ∀ z ∈ P₂, z ∈ P := by
    obtain ⟨s, t, hst⟩ := hP₂inf
    intro z hz
    rw [← hst]
    simp [hz]
  obtain ⟨a₁, ha₁le, hmemP₁, horP₁⟩ :=
    SubpathIsSlice.exists_index_of_subpath hP hP₁ hP₁sub
  obtain ⟨a₂, ha₂le, hmemP₂, horP₂⟩ :=
    SubpathIsSlice.exists_index_of_subpath hP hP₂ hP₂sub
  have hP₁ne : P₁ ≠ [] := PathBasics.path_ne_nil hP₁
  have hP₂ne : P₂ ≠ [] := PathBasics.path_ne_nil hP₂
  have hP₁pos : 0 < P₁.length := PathBasics.path_length_pos hP₁
  have hP₂pos : 0 < P₂.length := PathBasics.path_length_pos hP₂
  set b₁ : ℕ := a₁ + P₁.length - 1 with hb₁def
  set b₂ : ℕ := a₂ + P₂.length - 1 with hb₂def
  have ha₁lt : a₁ < P.length := by omega
  have hb₁lt : b₁ < P.length := by omega
  have ha₂lt : a₂ < P.length := by omega
  have hb₂lt : b₂ < P.length := by omega
  have hb₁span : b₁ - a₁ + 1 = P₁.length := by simp [b₁]; omega
  have hb₂span : b₂ - a₂ + 1 = P₂.length := by simp [b₂]; omega
  have hP₁range : ∀ (j : ℕ) (hj : j < P.length), P[j]'hj ∈ P₁ ↔
      a₁ ≤ j ∧ j ≤ b₁ := by
    intro j hj
    rw [hmemP₁]
    constructor
    · rintro ⟨i, hi, h1, h2, he⟩
      have hij : i = j := (List.Nodup.getElem_inj_iff hnd).mp he
      subst hij
      exact ⟨h1, by omega⟩
    · rintro ⟨h1, h2⟩
      exact ⟨j, hj, h1, by omega, rfl⟩
  have hP₂range : ∀ (j : ℕ) (hj : j < P.length), P[j]'hj ∈ P₂ ↔
      a₂ ≤ j ∧ j ≤ b₂ := by
    intro j hj
    rw [hmemP₂]
    constructor
    · rintro ⟨i, hi, h1, h2, he⟩
      have hij : i = j := (List.Nodup.getElem_inj_iff hnd).mp he
      subst hij
      exact ⟨h1, by omega⟩
    · rintro ⟨h1, h2⟩
      exact ⟨j, hj, h1, by omega, rfl⟩
  have haatt₁ : P[a]'halen ∈ attachments G F₁ {z : V | z ∈ P} :=
    ⟨List.getElem_mem halen, Q[1]'hQ1lt, hf1F₁, hQa1⟩
  have haP₁ : P[a]'halen ∈ P₁ := hP₁att _ haatt₁
  have ha₁a : a₁ ≤ a := (hP₁range a halen).mp haP₁ |>.1
  have hab₁ : a ≤ b₁ := (hP₁range a halen).mp haP₁ |>.2
  have hP₁noY : ∀ (j : ℕ) (hj : j < P.length), a₁ < j → j < b₁ →
      ¬ VertexComplete G (P[j]'hj) Y := by
    intro j hj h1 h2 hjY
    apply hP₁int (P[j]'hj) _ hjY
    rcases horP₁ with he | he
    · rw [he, ← hb₁span]
      exact (PathBasics.mem_interior_slice_iff hP (by omega) hb₁lt).mpr
        ⟨j, hj, h1, h2, rfl⟩
    · rw [← PathBasics.mem_interior_reverse, he, ← hb₁span]
      exact (PathBasics.mem_interior_slice_iff hP (by omega) hb₁lt).mpr
        ⟨j, hj, h1, h2, rfl⟩
  have hP₂noY : ∀ (j : ℕ) (hj : j < P.length), a₂ < j → j < b₂ →
      ¬ VertexComplete G (P[j]'hj) Y := by
    intro j hj h1 h2 hjY
    apply hP₂int (P[j]'hj) _ hjY
    rcases horP₂ with he | he
    · rw [he, ← hb₂span]
      exact (PathBasics.mem_interior_slice_iff hP (by omega) hb₂lt).mpr
        ⟨j, hj, h1, h2, rfl⟩
    · rw [← PathBasics.mem_interior_reverse, he, ← hb₂span]
      exact (PathBasics.mem_interior_slice_iff hP (by omega) hb₂lt).mpr
        ⟨j, hj, h1, h2, rfl⟩
  have hP₂ends : (a₂ = 0 ∧ b₂ = 0) ∨ b₂ = P.length - 1 := by
    rcases hP₂end ⟨Q[Q.length - 1]'(by omega), hfkF₂, hfkX⟩ with hs | hn
    · left
      have hsetmem : ∀ z ∈ P₂, z = p₁ := by
        intro z hz
        have : z ∈ ({p₁} : Set V) := by rw [← hs]; exact hz
        simpa using this
      have haeq : P[a₂]'ha₂lt = p₁ :=
        hsetmem _ ((hP₂range a₂ ha₂lt).mpr ⟨le_rfl, by omega⟩)
      have hbeq : P[b₂]'hb₂lt = p₁ :=
        hsetmem _ ((hP₂range b₂ hb₂lt).mpr ⟨by omega, le_rfl⟩)
      rw [← hp0] at haeq hbeq
      exact ⟨(List.Nodup.getElem_inj_iff hnd).mp haeq,
        (List.Nodup.getElem_inj_iff hnd).mp hbeq⟩
    · right
      have hpnP₂ : P[P.length - 1]'hnlt ∈ P₂ := by rw [hpn]; exact hn
      exact (hP₂range _ hnlt).mp hpnP₂ |>.2 |> fun h => by omega
  -- Tighten `P₁` to the first and last actual attachments of `F₁`.
  have hW₁ex : ∃ j, ∃ hj : j < P.length,
      P[j]'hj ∈ attachments G F₁ {z : V | z ∈ P} := ⟨a, halen, haatt₁⟩
  obtain ⟨hαlt, hαatt⟩ := Nat.find_spec hW₁ex
  set α : ℕ := Nat.find hW₁ex with hαdef
  have hαmin : ∀ (j : ℕ) (hj : j < P.length), j < α →
      P[j]'hj ∉ attachments G F₁ {z : V | z ∈ P} := by
    intro j hj hjα hatt
    exact Nat.find_min hW₁ex hjα ⟨hj, hatt⟩
  obtain ⟨β, hβltP, hβQ, hβmax⟩ :=
    exists_greatest
      (Q := fun j => ∃ hj : j < P.length,
        P[j]'hj ∈ attachments G F₁ {z : V | z ∈ P})
      P.length ⟨α, hαlt, hαlt, hαatt⟩
  obtain ⟨hβlt, hβatt⟩ := hβQ
  have hαa : α ≤ a := by
    by_contra hlt
    exact hαmin a halen (by omega) haatt₁
  have haβ : a ≤ β := hβmax a halen ⟨halen, haatt₁⟩
  have hαβ : α ≤ β := le_trans hαa haβ
  have hαP₁ : P[α]'hαlt ∈ P₁ := hP₁att _ hαatt
  have hβP₁ : P[β]'hβlt ∈ P₁ := hP₁att _ hβatt
  have ha₁α : a₁ ≤ α := (hP₁range α hαlt).mp hαP₁ |>.1
  have hβb₁ : β ≤ b₁ := (hP₁range β hβlt).mp hβP₁ |>.2
  have hW₁range : ∀ (j : ℕ) (hj : j < P.length),
      P[j]'hj ∈ attachments G F₁ {z : V | z ∈ P} → α ≤ j ∧ j ≤ β := by
    intro j hj hatt
    constructor
    · by_contra hlt
      exact hαmin j hj (by omega) hatt
    · exact hβmax j hj ⟨hj, hatt⟩
  have hαβnoY : ∀ (j : ℕ) (hj : j < P.length), α < j → j < β →
      ¬ VertexComplete G (P[j]'hj) Y := by
    intro j hj hαj hjβ
    exact hP₁noY j hj (by omega) (by omega)
  have hβb : β ≤ b := by
    by_contra hlt
    exact hαβnoY b hblen (lt_of_le_of_lt hαa hab) (by omega) hbY
  have hQfrom' : IsPathFrom G Q (P[a]'halen) (Q[Q.length - 1]'(by omega)) := by
    rw [hQlastEq]
    exact hQfrom
  let fr : Frame G X Y P F a b halen :=
    { Q := Q
      hQl := hQl
      hQlen3 := hQlen3
      hQfrom := hQfrom'
      htailF := hQtailF
      hFmem := hFmem
      hfkX := hfkX
      huniqueX := huniqueX
      α := α
      β := β
      a₂ := a₂
      b₂ := b₂
      hαlt := hαlt
      hβlt := hβlt
      ha₂lt := ha₂lt
      hb₂lt := hb₂lt
      hαa := hαa
      haβ := haβ
      hβb := hβb
      hαatt := by simpa [F₁] using hαatt
      hβatt := by simpa [F₁] using hβatt
      hW₁range := by
        intro j hj hatt
        exact hW₁range j hj (by simpa [F₁] using hatt)
      hαβnoY := hαβnoY
      hP₂noY := hP₂noY
      hP₂ends := hP₂ends
      hW₂range := by
        intro j hj hatt
        exact (hP₂range j hj).mp (hP₂att _ (by simpa [F₂] using hatt)) }
  exact ⟨fr, trivial⟩
  /-
  -- If every attachment of `F₂` starts at or after `p_b` (in particular if `W₂` is
  -- empty), the left endpoint of the tight `P₁` is joined to `f₁`.  Replacing the tail of
  -- `P` after that endpoint by `F` then invokes optimality and clears all `Y`-complete
  -- vertices to its left.
  have hleft_of_F₂_after :
      (∀ (j : ℕ) (hj : j < P.length),
        P[j]'hj ∈ attachments G F₂ {z : V | z ∈ P} → b ≤ j) →
      G.Adj (P[α]'hαlt) (Q[1]'hQ1lt) ∧
        ∀ (j : ℕ) (hj : j < P.length), 0 < j → j ≤ α →
          ¬ VertexComplete G (P[j]'hj) Y := by
    obsolete
    /- intro hF₂after
    have hαf₁ : G.Adj (P[α]'hαlt) (Q[1]'hQ1lt) := by
      obtain ⟨-, z, hzF₁, hαz⟩ := hαatt
      obtain ⟨m, hm, hm1, hm2, he⟩ := PathBasics.exists_getElem_of_mem_interior hQl
        (by simpa [F₁] using hzF₁)
      have hmle : m ≤ Q.length - 2 := by omega
      have hm_eq : m = 1 := by
        by_contra hne
        have hm2' : 2 ≤ m := by omega
        have hzF₂ : z ∈ F₂ := by
          rw [← he]
          exact hF₂idx m hm hm2'
        have hatt₂ : P[α]'hαlt ∈ attachments G F₂ {z : V | z ∈ P} :=
          ⟨List.getElem_mem hαlt, z, hzF₂, hαz⟩
        have := hF₂after α hαlt hatt₂
        omega
      subst hm_eq
      rw [he]
      exact hαz
    have hTailFrom : IsPathFrom G Q.tail (Q[1]'hQ1lt)
        (Q[Q.length - 1]'(by omega)) := by
      refine ⟨hQtailPath, tail_head?_getElem hQ1lt, ?_⟩
      rw [List.getLast?_tail, if_neg (by omega), List.getLast?_eq_getElem?,
        List.getElem?_eq_getElem (show Q.length - 1 < Q.length by omega)]
    have hLfrom : IsPathFrom G ((P.drop 0).take (α - 0 + 1))
        (P[0]'h0lt) (P[α]'hαlt) := isPathFrom_slice_le hP (Nat.zero_le α) hαlt
    have hmemL : ∀ x : V, x ∈ (P.drop 0).take (α - 0 + 1) ↔
        ∃ (i : ℕ) (hi : i < P.length), i ≤ α ∧ P[i]'hi = x := by
      intro x
      rw [PathBasics.mem_slice_iff P (Nat.zero_le α) hαlt]
      constructor
      · rintro ⟨i, hi, -, hiα, rfl⟩
        exact ⟨i, hi, hiα, rfl⟩
      · rintro ⟨i, hi, hiα, rfl⟩
        exact ⟨i, hi, Nat.zero_le i, hiα, rfl⟩
    have hmemTail : ∀ x : V, x ∈ Q.tail ↔
        ∃ (m : ℕ) (hm : m < Q.length), 1 ≤ m ∧ Q[m]'hm = x := by
      intro x
      constructor
      · intro hx
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
        have hm : i + 1 < Q.length := by simp only [List.length_tail] at hi; omega
        refine ⟨i + 1, hm, by omega, ?_⟩
        simp
      · rintro ⟨m, hm, hm1, rfl⟩
        have hi : m - 1 < Q.tail.length := by simp; omega
        have he : Q.tail[m - 1]'hi = Q[m]'hm := by
          simp only [List.getElem_tail]
          exact gidx Q (by omega) (by omega) hm
        rw [← he]
        exact List.getElem_mem hi
    have hP'from0 : IsPathFrom G
        ((P.drop 0).take (α - 0 + 1) ++ Q.tail)
        (P[0]'h0lt) (Q[Q.length - 1]'(by omega)) := by
      refine PathGlue.glue_path hLfrom hTailFrom ?_ ?_
      · intro x hx hxt
        exact hFP x (hQtailSub hxt) (by
          obtain ⟨i, hi, -, rfl⟩ := (hmemL x).mp hx
          exact List.getElem_mem hi)
      · intro x hx y hy
        obtain ⟨i, hi, hiα, rfl⟩ := (hmemL x).mp hx
        obtain ⟨m, hm, hm1, rfl⟩ := (hmemTail y).mp hy
        constructor
        · intro hadj
          have hmF : Q[m]'hm ∈ F := (hFmem _).mpr ⟨m, hm, hm1, rfl⟩
          by_cases hmlast : m = Q.length - 1
          · have hmF₂ : Q[m]'hm ∈ F₂ := by
              exact hF₂idx m hm (by omega)
            have hatt₂ : P[i]'hi ∈ attachments G F₂ {z : V | z ∈ P} :=
              ⟨List.getElem_mem hi, _, hmF₂, hadj⟩
            have := hF₂after i hi hatt₂
            omega
          · have hmInt : Q[m]'hm ∈ F₁ := by
              rw [hF₁def]
              exact PathBasics.getElem_mem_interior hQl hm hm1 (by omega)
            have hatt₁ : P[i]'hi ∈ attachments G F₁ {z : V | z ∈ P} :=
              ⟨List.getElem_mem hi, _, hmInt, hadj⟩
            have hirange := hW₁range i hi hatt₁
            have hiαeq : i = α := by omega
            subst hiαeq
            have mmeq : m = 1 := by
              by_contra hmne
              have hmF₂ : Q[m]'hm ∈ F₂ := hF₂idx m hm (by omega)
              have hatt₂ : P[α]'hαlt ∈ attachments G F₂ {z : V | z ∈ P} :=
                ⟨List.getElem_mem hαlt, _, hmF₂, hadj⟩
              have := hF₂after α hαlt hatt₂
              omega
            subst mmeq
            exact ⟨rfl, rfl⟩
        · rintro ⟨hiαeq, hm1eq⟩
          have hiEq : i = α := (List.Nodup.getElem_inj_iff hnd).mp hiαeq
          have hmEq : m = 1 :=
            (List.Nodup.getElem_inj_iff (PathBasics.path_nodup hQl)).mp hm1eq
          subst hiEq
          subst hmEq
          exact hαf₁
    set P' : List V := (P.drop 0).take (α - 0 + 1) ++ Q.tail with hP'def
    have hP'from : IsPathFrom G P' p₁ (Q[Q.length - 1]'(by omega)) := by
      rw [← hp0]
      exact hP'from0
    have hP'l : IsPathList G P' := hP'from.1
    have hmemP' : ∀ x : V, x ∈ P' ↔
        ((∃ (i : ℕ) (hi : i < P.length), i ≤ α ∧ P[i]'hi = x) ∨ x ∈ Q.tail) := by
      intro x
      rw [hP'def, List.mem_append, hmemL]
    have hP'Y : ∀ w ∈ P', VertexComplete G w Y → w = p₁ := by
      intro w hw hwY
      by_contra hwne
      have hwF : w ∉ F := fun h => hFY w h hwY
      obtain ⟨j, hj, hjα, rfl⟩ : ∃ (j : ℕ) (hj : j < P.length),
          j ≤ α ∧ P[j]'hj = w := by
        rcases (hmemP' w).mp hw with h | h
        · exact h
        · exact absurd (hQtailSub h) hwF
      have hj0 : j ≠ 0 := by
        rintro rfl
        exact hwne (by rw [← hp0])
      have hj1 : j ≠ 1 := by
        rintro rfl
        exact hq₂Y (by rw [← hp1]; exact hwY)
      have hP'len : P'.length = α + 1 + (Q.length - 1) := by
        rw [hP'def, List.length_append, PathBasics.length_slice P (Nat.zero_le α) hαlt]
        simp
      have hP'5 : 5 ≤ P'.length := by omega
      have hP'1lt : 1 < P'.length := by omega
      have hP'2 : P'[1]'hP'1lt = q₂ := by
        have hP'0 : P'[0]'(by omega) = p₁ :=
          PathBasics.getElem_zero_of_head? hP'from.2.1 (by omega)
        have hadj01 := PathBasics.path_adj_succ hP'l (show 0 + 1 < P'.length by omega)
        rw [hP'0] at hadj01
        have hq₂P' : q₂ ∈ P' := by
          apply (hmemP' q₂).mpr
          left
          exact ⟨1, h1lt, by omega, hp1⟩
        obtain ⟨t, ht, htq⟩ := List.getElem_of_mem hq₂P'
        have hp₁P' : p₁ ∈ P' := PathBasics.head_mem hP'from.2.1
        obtain ⟨s, hs, hsp⟩ := List.getElem_of_mem hp₁P'
        have hs0 : s = 0 := by
          have hhead0 : P'[0]'(by omega) = p₁ := hP'0
          rw [← hsp] at hhead0
          exact (List.Nodup.getElem_inj_iff (PathBasics.path_nodup hP'l)).mp hhead0.symm
        have hadj : G.Adj p₁ q₂ := by
          rw [← hp0, ← hp1]
          exact PathBasics.path_adj_succ hP (show 0 + 1 < P.length by omega)
        have htidx := (PathBasics.path_adj_iff hP'l hs ht).mp (by rw [hsp, htq]; exact hadj)
        have ht1 : t = 1 := by omega
        exact (gidx P' ht1.symm hP'1lt ht).trans htq
      have hout : ∀ v ∈ P', v ∉ X ∧ v ∉ Y := by
        intro v hv
        rcases (hmemP' v).mp hv with ⟨i, hi, -, rfl⟩ | htail
        · exact hPXY _ (List.getElem_mem hi)
        · exact ⟨fun hx => hFXY _ (hQtailSub htail) (Set.mem_union_left _ hx),
            fun hy => hFXY _ (hQtailSub htail) (Set.mem_union_right _ hy)⟩
      have hXc : ∀ v ∈ P', VertexComplete G v X ↔
          (v = p₁ ∨ v = Q[Q.length - 1]'(by omega)) := by
        intro v hv
        rcases (hmemP' v).mp hv with ⟨i, hi, hiα, rfl⟩ | htail
        · constructor
          · intro hvX
            rcases (hXuniq _ (List.getElem_mem hi)).mp hvX with h | h
            · exact Or.inl h
            · exfalso
              have hiLast : i = P.length - 1 := by
                rw [← hpn] at h
                exact (List.Nodup.getElem_inj_iff hnd).mp h
              omega
          · rintro (h | h)
            · exact (hXuniq _ (List.getElem_mem hi)).mpr (Or.inl h)
            · exfalso
              exact hFP _ hfkF (by rw [← h]; exact List.getElem_mem hi)
        · constructor
          · intro hvX
            exact Or.inr (huniqueX v (hQtailSub htail) hvX)
          · rintro (rfl | rfl)
            · exfalso
              exact hFP _ (hQtailSub htail) (PathBasics.head_mem hhead)
            · exact hfkX
      have hpw : IsPseudowheel G X Y P' :=
        PseudowheelBuilder.isPseudowheel_mk hXY hXne hYne hXanti hYanti hcompl hP'from
          (tail_head?_getElem hP'1lt |>.trans (congrArg some hP'2)) hout hP'5 hXc hp₁Y
          ⟨P[j]'hj, hw, hwne, hwY⟩
          hq₂Y (hFY _ hfkF)
      have hsubset : {v : V | v ∈ P' ∧ VertexComplete G v Y} ⊆
          {v : V | v ∈ P ∧ VertexComplete G v Y} := by
        rintro v ⟨hv, hvY⟩
        refine ⟨?_, hvY⟩
        rcases (hmemP' v).mp hv with ⟨i, hi, -, rfl⟩ | htail
        · exact List.getElem_mem hi
        · exact absurd hvY (hFY _ (hQtailSub htail))
      have hbnot : P[b]'hblen ∉ {v : V | v ∈ P' ∧ VertexComplete G v Y} := by
        rintro ⟨hbP', -⟩
        rcases (hmemP' _).mp hbP' with ⟨i, hi, hiα, hieq⟩ | htail
        · have hib : i = b := (List.Nodup.getElem_inj_iff hnd).mp hieq
          omega
        · exact hFP _ (hQtailSub htail) (List.getElem_mem hblen)
      exact hopt.2.1 ⟨X, Y, P', hpw,
        Set.ncard_lt_ncard
          ((Set.ssubset_iff_of_subset hsubset).mpr
            ⟨P[b]'hblen, ⟨List.getElem_mem hblen, hbY⟩, hbnot⟩)
          (Set.toFinite _)⟩
    refine ⟨hαf₁, ?_⟩
    intro j hj hj0 hjα hjY
    exact (by
      have hmem : P[j]'hj ∈ P' := (hmemP' _).mpr (Or.inl ⟨j, hj, hjα, rfl⟩)
      have he := hP'Y _ hmem hjY
      rw [← hp0] at he
      have := (List.Nodup.getElem_inj_iff hnd).mp he
      omega)
    -/
  have h184 := _root_.PaperLib.PerfectGraph.Statements.S18.SPGT.thm_18_4 G hG X Y P hopt.1
  have hoddP : Odd (HoleYEdgeParity.yEdges G Y P).ncard := h184.1.1
  have hthreeP : 3 ≤ (HoleYEdgeParity.yEdges G Y P).ncard := h184.1.2
  rcases hP₂ends with hzero | hlast₂
  · obsolete
  · have hbn : b ≠ P.length - 1 := by
      intro he
      apply hpₙY
      rw [← hpn]
      rw [gidx P he hblen hnlt] at hbY
      exact hbY
    have hblast : b < P.length - 1 := by omega
    have hba₂ : b ≤ a₂ := by
      by_contra hlt
      exact hP₂noY b hblen (by omega) (by omega) hbY
    have hF₂after : ∀ (j : ℕ) (hj : j < P.length),
        P[j]'hj ∈ attachments G F₂ {z : V | z ∈ P} → b ≤ j := by
      intro j hj hatt
      have hjP₂ := hP₂att _ hatt
      have hjrange := (hP₂range j hj).mp hjP₂
      omega
    obtain ⟨hαf₁, hleftY⟩ := hleft_of_F₂_after hF₂after
    by_cases hW₂ex : ∃ j, ∃ hj : j < P.length,
        P[j]'hj ∈ attachments G F₂ {z : V | z ∈ P}
    · obsolete
      /- obtain ⟨hγlt, hγatt⟩ := Nat.find_spec hW₂ex
      set γ : ℕ := Nat.find hW₂ex with hγdef
      have hγmin : ∀ (j : ℕ) (hj : j < P.length), j < γ →
          P[j]'hj ∉ attachments G F₂ {z : V | z ∈ P} := by
        intro j hj hjγ hatt
        exact Nat.find_min hW₂ex hjγ ⟨hj, hatt⟩
      have ha₂γ : a₂ ≤ γ := by
        have hmem := hP₂att _ hγatt
        exact (hP₂range γ hγlt).mp hmem |>.1
      have hβγle : β ≤ γ := by omega
      have hβγ : β < γ := by
        rcases eq_or_lt_of_le hβγle with heq | hlt
        · exfalso
          have hYloc0 : ∀ (j : ℕ) (hj : j < P.length),
              VertexComplete G (P[j]'hj) Y → j = 0 ∨ j = β := by
            intro j hj hjY
            by_cases hj0 : j = 0
            · exact Or.inl hj0
            right
            by_cases hjβ : j < β
            · rcases le_or_gt j α with hjα | hαj
              · exact absurd hjY (hleftY j hj (by omega) hjα)
              · exact absurd hjY (hαβnoY j hj hαj hjβ)
            · by_cases hβj : β < j
              · have hjlast : j < P.length - 1 := by
                  by_contra hn
                  have hjEq : j = P.length - 1 := by omega
                  apply hpₙY
                  rw [← hpn]
                  rw [gidx P hjEq hj hnlt] at hjY
                  exact hjY
                exact absurd hjY (hP₂noY j hj (by omega) (by omega))
              · omega
          have hempty : HoleYEdgeParity.yEdges G Y P = ∅ := by
            ext e
            simp only [Set.mem_empty_iff_false, iff_false]
            rintro ⟨u, hu, v, hv, rfl, huv, huY, hvY⟩
            obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hu
            obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hv
            have hiLoc := hYloc0 i hi huY
            have hjLoc := hYloc0 j hj hvY
            have hadjIdx := (PathBasics.path_adj_iff hP hi hj).mp huv
            rcases hiLoc with hiLoc | hiLoc
            · rcases hjLoc with hjLoc | hjLoc
              · have hij : i = j := by omega
                exact G.irrefl _ ((gidx P hij hi hj) ▸ huv)
              · omega
            · rcases hjLoc with hjLoc | hjLoc
              · omega
              · have hij : i = j := by omega
                exact G.irrefl _ ((gidx P hij hi hj) ▸ huv)
          rw [hempty, Set.ncard_empty] at hthreeP
          omega
        · exact hlt
      have hβf₁ : G.Adj (P[β]'hβlt) (Q[1]'hQ1lt) := by
        obtain ⟨-, z, hzF₁, hβz⟩ := hβatt
        obtain ⟨m, hm, hm1, hm2, he⟩ := PathBasics.exists_getElem_of_mem_interior hQl
          (by simpa [F₁] using hzF₁)
        have hmEq : m = 1 := by
          by_contra hne
          have hmF₂ : Q[m]'hm ∈ F₂ := hF₂idx m hm (by omega)
          have hatt₂ : P[β]'hβlt ∈ attachments G F₂ {z : V | z ∈ P} :=
            ⟨List.getElem_mem hβlt, _, hmF₂, by rw [he]; exact hβz⟩
          by_contra hnot
          exact hγmin β hβlt hβγ hatt₂
        subst hmEq
        rw [he]
        exact hβz
      have hγfk : G.Adj (P[γ]'hγlt) (Q[Q.length - 1]'(by omega)) := by
        obtain ⟨-, z, hzF₂, hγz⟩ := hγatt
        obtain ⟨m, hm, hm1, he⟩ := (hFmem z).mp (hF₂sub hzF₂)
        have hm2 : 2 ≤ m := by
          by_contra hlt
          have hmEq : m = 1 := by omega
          subst hmEq
          exact hf1notF₂ (by rw [he]; exact hzF₂)
        have hmEq : m = Q.length - 1 := by
          by_contra hne
          have hmF₁ : Q[m]'hm ∈ F₁ := by
            rw [hF₁def]
            exact PathBasics.getElem_mem_interior hQl hm (by omega) (by omega)
          have hatt₁ : P[γ]'hγlt ∈ attachments G F₁ {z : V | z ∈ P} :=
            ⟨List.getElem_mem hγlt, _, hmF₁, by rw [he]; exact hγz⟩
          have := hW₁range γ hγlt hatt₁
          omega
        have he' : z = Q[Q.length - 1]'(by omega) := by
          rw [← he]
          exact gidx Q hmEq hm (by omega)
        rw [he'] at hγz
        exact hγz
      have hTailFrom : IsPathFrom G Q.tail (Q[1]'hQ1lt)
          (Q[Q.length - 1]'(by omega)) := by
        refine ⟨hQtailPath, tail_head?_getElem hQ1lt, ?_⟩
        rw [List.getLast?_tail, if_neg (by omega), List.getLast?_eq_getElem?,
          List.getElem?_eq_getElem (show Q.length - 1 < Q.length by omega)]
      set S : List V := (P.drop β).take (γ - β + 1) with hSdef
      have hSfrom : IsPathFrom G S (P[β]'hβlt) (P[γ]'hγlt) := by
        rw [hSdef]
        exact PathBasics.isPathFrom_slice hP hβγ hγlt
      have hSrev : IsPathFrom G S.reverse (P[γ]'hγlt) (P[β]'hβlt) :=
        PathBasics.isPathFrom_reverse hSfrom
      have hmemS : ∀ x : V, x ∈ S.reverse ↔
          ∃ (j : ℕ) (hj : j < P.length), β ≤ j ∧ j ≤ γ ∧ P[j]'hj = x := by
        intro x
        rw [List.mem_reverse, hSdef, PathBasics.mem_slice_iff P (le_of_lt hβγ) hγlt]
      have hmemTail : ∀ x : V, x ∈ Q.tail ↔
          ∃ (m : ℕ) (hm : m < Q.length), 1 ≤ m ∧ Q[m]'hm = x := by
        intro x
        constructor
        · intro hx
          obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
          have hm : i + 1 < Q.length := by simp only [List.length_tail] at hi; omega
          exact ⟨i + 1, hm, by omega, by simp⟩
        · rintro ⟨m, hm, hm1, rfl⟩
          have hi : m - 1 < Q.tail.length := by simp; omega
          have he : Q.tail[m - 1]'hi = Q[m]'hm := by
            simp only [List.getElem_tail]
            exact gidx Q (by omega) (by omega) hm
          rw [← he]
          exact List.getElem_mem hi
      have hHole : IsHoleList G (Q.tail ++ S.reverse) := by
        refine PathGlue.glue_hole hTailFrom hSrev ?_ ?_ ?_
        · intro x hx hxs
          obtain ⟨j, hj, -, -, rfl⟩ := (hmemS x).mp hxs
          exact hFP _ (hQtailSub hx) (List.getElem_mem hj)
        · intro x hx y hy
          obtain ⟨m, hm, hm1, rfl⟩ := (hmemTail x).mp hx
          obtain ⟨j, hj, hβj, hjγ, rfl⟩ := (hmemS y).mp hy
          constructor
          · intro hadj
            rcases eq_or_lt_of_le hm1 with hmone | hmgt
            · subst hmone
              have hatt : P[j]'hj ∈ attachments G F₁ {z : V | z ∈ P} :=
                ⟨List.getElem_mem hj, _, hf1F₁, hadj.symm⟩
              have hjle := (hW₁range j hj hatt).2
              have hjeq : j = β := by omega
              subst hjeq
              exact Or.inr ⟨rfl, rfl⟩
            · by_cases hmlast : m = Q.length - 1
              · subst hmlast
                have hatt : P[j]'hj ∈ attachments G F₂ {z : V | z ∈ P} :=
                  ⟨List.getElem_mem hj, _, hfkF₂, hadj.symm⟩
                have hjge : γ ≤ j := by
                  by_contra hlt
                  exact hγmin j hj (by omega) hatt
                have hjeq : j = γ := by omega
                subst hjeq
                exact Or.inl ⟨rfl, rfl⟩
              · have hmF₁ : Q[m]'hm ∈ F₁ := by
                  rw [hF₁def]
                  exact PathBasics.getElem_mem_interior hQl hm hm1 (by omega)
                have hatt₁ : P[j]'hj ∈ attachments G F₁ {z : V | z ∈ P} :=
                  ⟨List.getElem_mem hj, _, hmF₁, hadj.symm⟩
                have hjle := (hW₁range j hj hatt₁).2
                omega
          · rintro (⟨hm, hj⟩ | ⟨hm, hj⟩)
            · have hmEq : m = Q.length - 1 :=
                (List.Nodup.getElem_inj_iff (PathBasics.path_nodup hQl)).mp hm
              have hjEq : j = γ := (List.Nodup.getElem_inj_iff hnd).mp hj
              subst hmEq
              subst hjEq
              exact hγfk.symm
            · have hmEq : m = 1 :=
                (List.Nodup.getElem_inj_iff (PathBasics.path_nodup hQl)).mp hm
              have hjEq : j = β := (List.Nodup.getElem_inj_iff hnd).mp hj
              subst hmEq
              subst hjEq
              exact hβf₁.symm
        · rw [hSdef, List.length_reverse, PathBasics.length_slice P (le_of_lt hβγ) hγlt]
          simp
          omega
      have hYloc : ∀ (j : ℕ) (hj : j < P.length),
          VertexComplete G (P[j]'hj) Y → j = 0 ∨ (β ≤ j ∧ j ≤ γ) := by
        intro j hj hjY
        by_cases hj0 : j = 0
        · exact Or.inl hj0
        right
        constructor
        · by_contra hlt
          rcases le_or_gt j α with hjα | hαj
          · exact absurd hjY (hleftY j hj (by omega) hjα)
          · exact absurd hjY (hαβnoY j hj hαj (by omega))
        · by_contra hlt
          have hjlast : j < P.length - 1 := by
            by_contra hn
            have hjEq : j = P.length - 1 := by omega
            apply hpₙY
            rw [← hpn]
            rw [gidx P hjEq hj hnlt] at hjY
            exact hjY
          exact hP₂noY j hj (by omega) (by omega) hjY
      have hHY : ∀ w ∈ Q.tail ++ S.reverse, w ∉ Y := by
        intro w hw
        rw [List.mem_append] at hw
        rcases hw with hw | hw
        · exact fun h => hFXY _ (hQtailSub hw) (Set.mem_union_right _ h)
        · obtain ⟨j, hj, -, -, rfl⟩ := (hmemS w).mp hw
          exact hPY _ (List.getElem_mem hj)
      have hyeq : HoleYEdgeParity.yEdges G Y (Q.tail ++ S.reverse) =
          HoleYEdgeParity.yEdges G Y P := by
        have hto : ∀ w ∈ Q.tail ++ S.reverse, VertexComplete G w Y → w ∈ P := by
          intro w hw hwY
          rw [List.mem_append] at hw
          rcases hw with hw | hw
          · exact absurd hwY (hFY _ (hQtailSub hw))
          · obtain ⟨j, hj, -, -, rfl⟩ := (hmemS w).mp hw
            exact List.getElem_mem hj
        have hfrom : ∀ (i : ℕ) (hi : i < P.length), VertexComplete G (P[i]'hi) Y →
            ∀ (j : ℕ) (hj : j < P.length), G.Adj (P[i]'hi) (P[j]'hj) →
              VertexComplete G (P[j]'hj) Y → P[i]'hi ∈ Q.tail ++ S.reverse := by
          intro i hi hiY j hj hij hjY
          rcases hYloc i hi hiY with hi0 | hir
          · subst hi0
            have hidx := (PathBasics.path_adj_iff hP hi hj).mp hij
            have hj1 : j = 1 := by omega
            subst hj1
            exact absurd hjY (by rw [hp1]; exact hq₂Y)
          · rw [List.mem_append]
            exact Or.inr ((hmemS _).mpr ⟨i, hi, hir.1, hir.2, rfl⟩)
        ext e
        constructor
        · rintro ⟨u, hu, v, hv, rfl, huv, huY, hvY⟩
          exact ⟨u, hto u hu huY, v, hto v hv hvY, rfl, huv, huY, hvY⟩
        · rintro ⟨u, hu, v, hv, rfl, huv, huY, hvY⟩
          obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hu
          obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hv
          exact ⟨_, hfrom i hi huY j hj huv hvY, _, hfrom j hj hvY i hi huv.symm huY,
            rfl, huv, huY, hvY⟩
      exact HoleYEdgeParity.not_odd_ge_three_yEdges' hBerge hYanti hHole hHY
        (by rw [hyeq]; exact hoddP) (by rw [hyeq]; exact hthreeP)
      -/
    · obsolete
  -/

omit [DecidableEq V] [Fintype V] in
/-- The single-edge exceptional case in the printed parity argument.  The hole through
`p₀,F,p_α` has the `X`-complete edge `p₀f_k`; 2.10 gives either a clean cap, which
together with the triangle at `p_αp_βf₁` makes a long prism, or a leap, which closes
through the other `X`-complete end `p_n` to make an odd hole. -/
theorem zero_exception_contra [Finite V] (G : SimpleGraph V) (hG : InF7 G) (X Y : Set V)
    (P : List V) (p₁ pₙ : V) (hopt : OptimalPseudowheel G X Y P)
    (hhead : P.head? = some p₁) (hlast : P.getLast? = some pₙ)
    (F : Set V) (hmin : MinCounterexample G X Y P p₁ pₙ F)
    (a b : ℕ) (halen : a < P.length) (hblen : b < P.length)
    (_ha0 : 0 < a) (_hab : a < b) (hbY : VertexComplete G (P[b]'hblen) Y)
    (fr : Frame G X Y P F a b halen)
    (hzero : fr.a₂ = 0 ∧ fr.b₂ = 0)
    (hW₂ex : ∃ j, ∃ hj : j < P.length,
      P[j]'hj ∈ attachments G {z : V | z ∈ fr.Q.drop 2} {z : V | z ∈ P})
    (hαY : VertexComplete G (P[fr.α]'fr.hαlt) Y)
    (hβY : VertexComplete G (P[fr.β]'fr.hβlt) Y)
    (hstep : fr.β = fr.α + 1) : False := by
  have := Fintype.ofFinite V
  classical
  let Q : List V := fr.Q
  let α : ℕ := fr.α
  let β : ℕ := fr.β
  have hQl : IsPathList G Q := fr.hQl
  have hQlen3 : 3 ≤ Q.length := fr.hQlen3
  have hαlt : α < P.length := fr.hαlt
  have hβlt : β < P.length := fr.hβlt
  have hαa : α ≤ a := fr.hαa
  have hβb : β ≤ b := fr.hβb
  have hstep' : β = α + 1 := by simpa [α, β] using hstep
  have hαY' : VertexComplete G (P[α]'hαlt) Y := by simpa [α] using hαY
  have hβY' : VertexComplete G (P[β]'hβlt) Y := by simpa [β] using hβY
  have hW₁range : ∀ (j : ℕ) (hj : j < P.length),
      P[j]'hj ∈ attachments G {z : V | z ∈ SPGT.interior Q} {z : V | z ∈ P} →
        α ≤ j ∧ j ≤ β := by
    simpa [Q, α, β] using fr.hW₁range
  have hW₂range : ∀ (j : ℕ) (hj : j < P.length),
      P[j]'hj ∈ attachments G {z : V | z ∈ Q.drop 2} {z : V | z ∈ P} →
        j = 0 := by
    intro j hj hatt
    have hr := fr.hW₂range j hj (by simpa [Q] using hatt)
    omega
  have htailF : ∀ z : V, z ∈ Q.tail ↔ z ∈ F := by simpa [Q] using fr.htailF
  have hFmem : ∀ z : V, z ∈ F ↔
      ∃ (m : ℕ) (hm : m < Q.length), 1 ≤ m ∧ Q[m]'hm = z := by
    simpa [Q] using fr.hFmem
  obtain ⟨⟨hXY, hXne, hYne, hXanti, hYanti, hcompl⟩, q₁, q₂, qₙ,
    ⟨hPfrom, hq₂h, hPXY, hPlen⟩, hXuniq0, hq₁Y, hother, hq₂Y, hqₙY⟩ := hopt.1
  have hP : IsPathList G P := hPfrom.1
  have hPnd : P.Nodup := PathBasics.path_nodup hP
  have hQnd : Q.Nodup := PathBasics.path_nodup hQl
  have hBerge : Berge G := hG.1.1.1.1
  have h0lt : 0 < P.length := by omega
  have h1lt : 1 < P.length := by omega
  have hnlt : P.length - 1 < P.length := by omega
  have hp0 : P[0]'h0lt = p₁ := PathBasics.getElem_zero_of_head? hhead h0lt
  have hpn : P[P.length - 1]'hnlt = pₙ :=
    PathBasics.getElem_last_of_getLast? hlast h0lt
  have hp1 : P[1]'h1lt = q₂ := by
    have h := hq₂h
    rw [List.head?_eq_getElem?,
      List.getElem?_eq_getElem (show 0 < P.tail.length by simp; omega)] at h
    simpa using h
  have hq₁ : q₁ = p₁ := Option.some_injective _ (hPfrom.2.1.symm.trans hhead)
  have hqₙ : qₙ = pₙ := Option.some_injective _ (hPfrom.2.2.symm.trans hlast)
  have hp0X : VertexComplete G (P[0]'h0lt) X := by
    rw [hp0, ← hq₁]
    exact (hXuniq0 q₁ (PathBasics.head_mem hPfrom.2.1)).mpr (Or.inl rfl)
  have hpnX : VertexComplete G (P[P.length - 1]'hnlt) X := by
    rw [hpn, ← hqₙ]
    exact (hXuniq0 qₙ (PathBasics.getLast_mem hPfrom.2.2)).mpr (Or.inr rfl)
  have hXuniq : ∀ v ∈ P, VertexComplete G v X ↔ (v = p₁ ∨ v = pₙ) := by
    intro v hv
    rw [← hq₁, ← hqₙ]
    exact hXuniq0 v hv
  have hFP : ∀ z ∈ F, z ∉ P := fun z hz => (hmin.1.1 z hz).2
  have hFXY : ∀ z ∈ F, z ∉ X ∪ Y := fun z hz => (hmin.1.1 z hz).1
  have hF₂idx : ∀ (m : ℕ) (hm : m < Q.length), 2 ≤ m → Q[m]'hm ∈ Q.drop 2 := by
    intro m hm hm2
    have hi : m - 2 < (Q.drop 2).length := by simp; omega
    have he : (Q.drop 2)[m - 2]'hi = Q[m]'hm := by
      simp only [List.getElem_drop]
      exact gidx Q (by omega) (by omega) hm
    rw [← he]
    exact List.getElem_mem hi
  have hαtwo : 2 ≤ α := by
    have hα0 : α ≠ 0 := by
      intro he
      have hβ1 : β = 1 := by omega
      apply hq₂Y
      rw [← hp1]
      rw [gidx P hβ1 hβlt h1lt] at hβY'
      exact hβY'
    have hα1 : α ≠ 1 := by
      intro he
      apply hq₂Y
      rw [← hp1]
      rw [gidx P he hαlt h1lt] at hαY'
      exact hαY'
    omega
  have hblast : b < P.length - 1 := by
    have hpₙY : ¬ VertexComplete G pₙ Y := by rw [← hqₙ]; exact hqₙY
    by_contra hb
    have he : b = P.length - 1 := by omega
    apply hpₙY
    rw [← hpn]
    rw [gidx P he hblen hnlt] at hbY
    exact hbY
  have hf1Int : Q[1]'(by omega) ∈ SPGT.interior Q :=
    PathBasics.getElem_mem_interior hQl (by omega) (by omega) (by omega)
  have hAttF1 : ∀ (j : ℕ) (hj : j < P.length), 0 < j →
      P[j]'hj ∈ attachments G {z : V | z ∈ SPGT.interior Q} {z : V | z ∈ P} →
      G.Adj (P[j]'hj) (Q[1]'(by omega)) := by
    intro j hj hj0 hatt
    obtain ⟨-, z, hz, hjz⟩ := hatt
    obtain ⟨m, hm, hm1, hm2, he⟩ := PathBasics.exists_getElem_of_mem_interior hQl hz
    have hmEq : m = 1 := by
      by_contra hne
      have hatt₂ : P[j]'hj ∈ attachments G {z : V | z ∈ Q.drop 2} {z : V | z ∈ P} :=
        ⟨List.getElem_mem hj, Q[m]'hm, hF₂idx m hm (by omega), by rw [he]; exact hjz⟩
      have := hW₂range j hj hatt₂
      omega
    have he' : Q[1]'(by omega) = z := (gidx Q hmEq.symm (by omega) hm).trans he
    rw [he']
    exact hjz
  have hαf1 : G.Adj (P[α]'hαlt) (Q[1]'(by omega)) :=
    hAttF1 α hαlt (by omega) (by simpa [Q, α] using fr.hαatt)
  have hβf1 : G.Adj (P[β]'hβlt) (Q[1]'(by omega)) :=
    hAttF1 β hβlt (by omega) (by simpa [Q, β] using fr.hβatt)
  have hp0fk : G.Adj (P[0]'h0lt) (Q[Q.length - 1]'(by omega)) := by
    obtain ⟨j, hj, hatt⟩ := hW₂ex
    have hj0 : j = 0 := hW₂range j hj (by simpa [Q] using hatt)
    obtain ⟨-, z, hz, hjz⟩ := hatt
    have hzQ : z ∈ Q.drop 2 := by simpa [Q] using hz
    obtain ⟨r, hr, hre⟩ := List.getElem_of_mem hzQ
    have hm : 2 + r < Q.length := by simp only [List.length_drop] at hr; omega
    have hzEq : Q[2 + r]'hm = z := by simpa using hre
    have hmLast : 2 + r = Q.length - 1 := by
      by_contra hne
      have hInt : Q[2 + r]'hm ∈ SPGT.interior Q :=
        PathBasics.getElem_mem_interior hQl hm (by omega) (by omega)
      have hatt₁ : P[j]'hj ∈
          attachments G {z : V | z ∈ SPGT.interior Q} {z : V | z ∈ P} :=
        ⟨List.getElem_mem hj, Q[2 + r]'hm, hInt, by rw [hzEq]; exact hjz⟩
      have hrange := hW₁range j hj hatt₁
      omega
    have hpj : P[j]'hj = P[0]'h0lt := gidx P hj0 hj h0lt
    have hqz : Q[Q.length - 1]'(by omega) = z :=
      (gidx Q hmLast.symm (by omega) hm).trans hzEq
    rw [← hpj, hqz]
    exact hjz
  have hPrefix : IsPathFrom G (P.take (α + 1)) (P[0]'h0lt) (P[α]'hαlt) := by
    simpa using PathBasics.isPathFrom_slice hP (show 0 < α by omega) hαlt
  have hTail : IsPathFrom G Q.tail (Q[1]'(by omega)) (Q[Q.length - 1]'(by omega)) := by
    have ht : IsPathList G Q.tail := by
      simpa only [List.drop_one] using PathBasics.isPathList_drop hQl (show 1 < Q.length by omega)
    refine ⟨ht, tail_head?_getElem (by omega), ?_⟩
    rw [List.getLast?_tail, ite_eq_right (by omega), List.getLast?_eq_getElem?,
      List.getElem?_eq_getElem (show Q.length - 1 < Q.length by omega)]
  have hmemPrefix : ∀ z : V, z ∈ P.take (α + 1) ↔
      ∃ (j : ℕ) (hj : j < P.length), j ≤ α ∧ P[j]'hj = z := by
    intro z
    have h := PathBasics.mem_slice_iff P (i := 0) (j := α) (Nat.zero_le α) hαlt (x := z)
    simpa using h
  have hmemTail : ∀ z : V, z ∈ Q.tail ↔
      ∃ (m : ℕ) (hm : m < Q.length), 1 ≤ m ∧ Q[m]'hm = z := by
    intro z
    rw [htailF, hFmem]
  let C : List V := P.take (α + 1) ++ Q.tail
  have hC : IsHoleList G C := by
    dsimp [C]
    refine PathGlue.glue_hole hPrefix hTail ?_ ?_ (by simp; omega)
    · intro z hzP hzQ
      obtain ⟨j, hj, -, rfl⟩ := (hmemPrefix z).mp hzP
      exact hFP _ ((htailF _).mp hzQ) (List.getElem_mem hj)
    · intro z hzP w hzQ
      obtain ⟨j, hj, hjα, rfl⟩ := (hmemPrefix z).mp hzP
      obtain ⟨m, hm, hm1, rfl⟩ := (hmemTail w).mp hzQ
      constructor
      · intro hadj
        rcases eq_or_lt_of_le hm1 with rfl | hm2
        · have hatt₁ : P[j]'hj ∈
              attachments G {z : V | z ∈ SPGT.interior Q} {z : V | z ∈ P} :=
            ⟨List.getElem_mem hj, Q[1]'hm, hf1Int, hadj⟩
          have hjEq : j = α := by have := hW₁range j hj hatt₁; omega
          exact Or.inl ⟨gidx P hjEq hj hαlt, rfl⟩
        · have hatt₂ : P[j]'hj ∈
              attachments G {z : V | z ∈ Q.drop 2} {z : V | z ∈ P} :=
            ⟨List.getElem_mem hj, Q[m]'hm, hF₂idx m hm hm2, hadj⟩
          have hjEq : j = 0 := hW₂range j hj hatt₂
          have hmEq : m = Q.length - 1 := by
            by_contra hne
            have hInt : Q[m]'hm ∈ SPGT.interior Q :=
              PathBasics.getElem_mem_interior hQl hm hm1 (by omega)
            have hatt₁ : P[j]'hj ∈
                attachments G {z : V | z ∈ SPGT.interior Q} {z : V | z ∈ P} :=
              ⟨List.getElem_mem hj, Q[m]'hm, hInt, hadj⟩
            have := hW₁range j hj hatt₁
            omega
          exact Or.inr ⟨gidx P hjEq hj h0lt, gidx Q hmEq hm (by omega)⟩
      · rintro (⟨hjEq, hmEq⟩ | ⟨hjEq, hmEq⟩)
        · have hj' : j = α := hPnd.getElem_inj_iff.mp hjEq
          have hm' : m = 1 := hQnd.getElem_inj_iff.mp hmEq
          subst j; subst m
          exact hαf1
        · have hj' : j = 0 := hPnd.getElem_inj_iff.mp hjEq
          have hm' : m = Q.length - 1 := hQnd.getElem_inj_iff.mp hmEq
          subst j; subst m
          exact hp0fk
  have hClen : C.length = α + 1 + (Q.length - 1) := by simp [C]; omega
  have hC5 : 5 ≤ C.length := by omega
  have hC6 : 6 ≤ C.length := by
    have heven : Even (holeLength C) := hBerge.1 C hC
    obtain ⟨r, hr⟩ := heven
    simp only [holeLength] at hr
    omega
  have hmemC : ∀ z : V, z ∈ C ↔
      ((∃ (j : ℕ) (hj : j < P.length), j ≤ α ∧ P[j]'hj = z) ∨ z ∈ Q.tail) := by
    intro z
    simp only [C, List.mem_append, hmemPrefix]
  have hCX : ∀ z ∈ C, z ∉ X := by
    intro z hzC hzX
    rcases (hmemC z).mp hzC with ⟨j, hj, -, rfl⟩ | hzQ
    · exact (hPXY _ (List.getElem_mem hj)).1 hzX
    · exact hFXY z ((htailF z).mp hzQ) (Set.mem_union_left _ hzX)
  have hp0C : P[0]'h0lt ∈ C := (hmemC _).mpr (Or.inl ⟨0, h0lt, by omega, rfl⟩)
  have hfkC : Q[Q.length - 1]'(by omega) ∈ C := (hmemC _).mpr (Or.inr (by
    apply (hmemTail _).mpr
    exact ⟨Q.length - 1, by omega, by omega, rfl⟩))
  have hOnlyX : ∀ z ∈ C, VertexComplete G z X →
      z = P[0]'h0lt ∨ z = Q[Q.length - 1]'(by omega) := by
    intro z hzC hzX
    rcases (hmemC z).mp hzC with ⟨j, hj, hjα, rfl⟩ | hzQ
    · rcases (hXuniq _ (List.getElem_mem hj)).mp hzX with he | he
      · left
        rw [hp0] at ⊢
        exact he
      · exfalso
        rw [← hpn] at he
        have hjlast := hPnd.getElem_inj_iff.mp he
        omega
    · right
      exact fr.huniqueX z ((htailF z).mp hzQ) hzX
  have h210 := _root_.PaperLib.PerfectGraph.Statements.S02.SPGT.thm_2_10 G hBerge X hXanti C hC hCX
    (by simp only [holeLength] at hC5 ⊢; omega) (P[0]'h0lt) (Q[Q.length - 1]'(by omega))
    hp0C hfkC hp0fk hp0X (by simpa [Q] using fr.hfkX) hOnlyX
  rcases h210 with hhat | hleap
  · obtain ⟨hh, hhX, hhat⟩ := hhat
    have hmemDrop : ∀ z : V, z ∈ P.drop β ↔
        ∃ (j : ℕ) (hj : j < P.length), β ≤ j ∧ P[j]'hj = z := by
      intro z
      constructor
      · intro hz
        obtain ⟨r, hr, rfl⟩ := List.getElem_of_mem hz
        have hj : β + r < P.length := by simp only [List.length_drop] at hr; omega
        exact ⟨β + r, hj, by omega, by simp⟩
      · rintro ⟨j, hj, hβj, rfl⟩
        have hr : j - β < (P.drop β).length := by simp; omega
        have he : (P.drop β)[j - β]'hr = P[j]'hj := by
          simp only [List.getElem_drop]
          exact gidx P (by omega) (by omega) hj
        rw [← he]
        exact List.getElem_mem hr
    have hβdrop : P[β]'hβlt ∈ P.drop β :=
      (hmemDrop _).mpr ⟨β, hβlt, le_rfl, rfl⟩
    have hpndrop : P[P.length - 1]'hnlt ∈ P.drop β :=
      (hmemDrop _).mpr ⟨P.length - 1, hnlt, by omega, rfl⟩
    have hdropPath : IsPathList G (P.drop β) := PathBasics.isPathList_drop hP hβlt
    have hdropConn : ConnectedSet G {z : V | z ∈ P.drop β} :=
      InducedPathExtraction.connectedSet_setOf_mem_of_isPathList hdropPath
    have hUconn : ConnectedSet G ({z : V | z ∈ P.drop β} ∪ {hh}) :=
      ConnectedSetUnionAttach.connectedSet_union_singleton hdropConn
        ⟨P[P.length - 1]'hnlt, hpndrop, (hpnX hh hhX).symm⟩
    obtain ⟨S, hS, hSin⟩ :=
      InducedPathExtraction.exists_isPathFrom_of_connected hUconn
        (show hh ∈ {z : V | z ∈ P.drop β} ∪ {hh} from Or.inr rfl)
        (show P[β]'hβlt ∈ {z : V | z ∈ P.drop β} ∪ {hh} from Or.inl hβdrop)
    have hhpβ : hh ≠ P[β]'hβlt := by
      intro he
      exact (hPXY _ (List.getElem_mem hβlt)).1 (he ▸ hhX)
    have hSC : ∀ z ∈ S, z ∉ C := by
      intro z hzS hzC
      rcases hSin z hzS with hzDrop | hzH
      · obtain ⟨j, hj, hβj, rfl⟩ := (hmemDrop z).mp hzDrop
        rcases (hmemC _).mp hzC with ⟨i, hi, hiα, he⟩ | hzQ
        · have hij : i = j := hPnd.getElem_inj_iff.mp he
          omega
        · exact hFP _ ((htailF _).mp hzQ) (List.getElem_mem hj)
      · have hzEq : z = hh := by simpa using hzH
        subst z
        exact hCX hh hzC hhX
    have hcross : ∀ z ∈ S, ∀ w ∈ C, G.Adj z w ↔
        ((z = hh ∧ (w = P[0]'h0lt ∨ w = Q[Q.length - 1]'(by omega))) ∨
          (z = P[β]'hβlt ∧ (w = P[α]'hαlt ∨ w = Q[1]'(by omega)))) := by
      intro z hzS w hwC
      rcases hSin z hzS with hzDrop | hzH
      · obtain ⟨j, hj, hβj, rfl⟩ := (hmemDrop z).mp hzDrop
        have hjNotH : P[j]'hj ≠ hh := by
          intro he
          exact (hPXY _ (List.getElem_mem hj)).1 (he ▸ hhX)
        constructor
        · intro hadj
          right
          rcases (hmemC w).mp hwC with ⟨i, hi, hiα, rfl⟩ | hwQ
          · have hidx := (PathBasics.path_adj_iff hP hj hi).mp hadj
            have hjEq : j = β := by omega
            have hiEq : i = α := by omega
            exact ⟨gidx P hjEq hj hβlt, Or.inl (gidx P hiEq hi hαlt)⟩
          · obtain ⟨m, hm, hm1, he⟩ := (hmemTail w).mp hwQ
            have hmEq : m = 1 := by
              by_contra hmne
              have hatt₂ : P[j]'hj ∈
                  attachments G {z : V | z ∈ Q.drop 2} {z : V | z ∈ P} :=
                ⟨List.getElem_mem hj, Q[m]'hm, hF₂idx m hm (by omega),
                  by rw [he]; exact hadj⟩
              have := hW₂range j hj hatt₂
              omega
            have hatt₁ : P[j]'hj ∈
                attachments G {z : V | z ∈ SPGT.interior Q} {z : V | z ∈ P} :=
              ⟨List.getElem_mem hj, Q[m]'hm,
                PathBasics.getElem_mem_interior hQl hm (by omega) (by omega),
                by rw [he]; exact hadj⟩
            have hjEq : j = β := by have := hW₁range j hj hatt₁; omega
            exact ⟨gidx P hjEq hj hβlt,
              Or.inr (he.symm.trans (gidx Q hmEq hm (by omega)))⟩
        · rintro (⟨hzH, -⟩ | ⟨hzβ, hw⟩)
          · exact absurd hzH hjNotH
          · have hjEq : j = β := hPnd.getElem_inj_iff.mp hzβ
            subst j
            rcases hw with hwα | hwf1
            · rw [hwα]
              exact (PathBasics.path_adj_iff hP hβlt hαlt).mpr (Or.inr (by omega))
            · rw [hwf1]
              exact hβf1
      · have hzEq : z = hh := by simpa using hzH
        subst z
        have hhatOnly := hhat.2.2.2.2.2.2
        constructor
        · intro hhw
          left
          refine ⟨rfl, ?_⟩
          by_cases hw0 : w = P[0]'h0lt
          · exact Or.inl hw0
          by_cases hwfk : w = Q[Q.length - 1]'(by omega)
          · exact Or.inr hwfk
          exact (hhatOnly w hwC hw0 hwfk hhw).elim
        · rintro (⟨-, hw⟩ | ⟨hhEq, -⟩)
          · rcases hw with rfl | rfl
            · exact hhat.2.2.2.2.1
            · exact hhat.2.2.2.2.2.1
          · exact absurd hhEq hhpβ
    have hαC : P[α]'hαlt ∈ C :=
      (hmemC _).mpr (Or.inl ⟨α, hαlt, le_rfl, rfl⟩)
    have hf1C : Q[1]'(by omega) ∈ C := (hmemC _).mpr (Or.inr (by
      apply (hmemTail _).mpr
      exact ⟨1, by omega, by omega, rfl⟩))
    have hp0neα : P[0]'h0lt ≠ P[α]'hαlt :=
      fun he => (by have := hPnd.getElem_inj_iff.mp he; omega)
    have hp0nef1 : P[0]'h0lt ≠ Q[1]'(by omega) := fun he =>
      hFP _ ((htailF _).mp ((hmemTail _).mpr ⟨1, by omega, by omega, rfl⟩))
        (by rw [← he]; exact List.getElem_mem h0lt)
    have hfkneα : Q[Q.length - 1]'(by omega) ≠ P[α]'hαlt := fun he =>
      hFP _ ((htailF _).mp ((hmemTail _).mpr
        ⟨Q.length - 1, by omega, by omega, rfl⟩))
        (by rw [he]; exact List.getElem_mem hαlt)
    have hfknef1 : Q[Q.length - 1]'(by omega) ≠ Q[1]'(by omega) := fun he => by
      have := hQnd.getElem_inj_iff.mp he
      omega
    exact two_caps_contra hG hC hC6 hp0C hfkC hp0fk hαC hf1C hαf1
      hp0neα hp0nef1 hfkneα hfknef1 hS hhpβ hSC hcross
  · obtain ⟨aa, haaX, bb, hbbX, hleap | hleap⟩ := hleap
    all_goals
      have hpnC : P[P.length - 1]'hnlt ∉ C := by
        intro hzC
        rcases (hmemC _).mp hzC with ⟨j, hj, hjα, he⟩ | hzQ
        · have hjlast : j = P.length - 1 := hPnd.getElem_inj_iff.mp he
          omega
        · exact hFP _ ((htailF _).mp hzQ) (List.getElem_mem hnlt)
      have hpnAnti : ∀ z ∈ C, ¬ G.Adj (P[P.length - 1]'hnlt) z := by
        intro z hzC hadj
        rcases (hmemC z).mp hzC with ⟨j, hj, hjα, rfl⟩ | hzQ
        · have hidx := (PathBasics.path_adj_iff hP hnlt hj).mp hadj
          omega
        · obtain ⟨m, hm, hm1, he⟩ := (hFmem z).mp ((htailF z).mp hzQ)
          by_cases hmOne : m = 1
          · have hatt₁ : P[P.length - 1]'hnlt ∈
                attachments G {z : V | z ∈ SPGT.interior Q} {z : V | z ∈ P} :=
              ⟨List.getElem_mem hnlt, Q[m]'hm,
                PathBasics.getElem_mem_interior hQl hm (by omega) (by omega),
                by rw [he]; exact hadj⟩
            have hr := hW₁range (P.length - 1) hnlt hatt₁
            omega
          · have hatt₂ : P[P.length - 1]'hnlt ∈
                attachments G {z : V | z ∈ Q.drop 2} {z : V | z ∈ P} :=
              ⟨List.getElem_mem hnlt, Q[m]'hm, hF₂idx m hm (by omega), by rw [he]; exact hadj⟩
            have := hW₂range (P.length - 1) hnlt hatt₂
            omega
      exact leap_common_neighbor_contra hBerge hC hleap hpnC
        (hpnX aa haaX) (hpnX bb hbbX) hpnAnti

end PaperLib.PerfectGraph.ProofLemmas.Thm186Claim2
end

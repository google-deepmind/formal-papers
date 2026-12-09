/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.Thm186Claim2Part2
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
Part 3 of the 3 files that make up the module
`PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.Thm186Claim2`,
which is split to keep each file short. It continues
`PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.Thm186Claim2Part2`.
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
/-- The optimality step common to both cases of claim (2): if all attachments of
`F \ {f₁}` occur at or after the assumed `Y`-complete vertex, then the tight left endpoint is
joined to `f₁`, and no noninitial vertex before that endpoint is `Y`-complete. -/
private theorem left_clear [Finite V] (G : SimpleGraph V) (X Y : Set V) (P : List V) (p₁ pₙ : V)
    (hopt : OptimalPseudowheel G X Y P) (hhead : P.head? = some p₁)
    (hlast : P.getLast? = some pₙ) (F : Set V)
    (hmin : MinCounterexample G X Y P p₁ pₙ F)
    (a b : ℕ) (halen : a < P.length) (hblen : b < P.length)
    (_ha0 : 0 < a) (hab : a < b) (hbY : VertexComplete G (P[b]'hblen) Y)
    (fr : Frame G X Y P F a b halen)
    (hF₂after : ∀ (j : ℕ) (hj : j < P.length),
      P[j]'hj ∈ attachments G {z : V | z ∈ fr.Q.drop 2} {z : V | z ∈ P} → b ≤ j) :
    G.Adj (P[fr.α]'fr.hαlt) (fr.Q[1]'(by have := fr.hQlen3; omega)) ∧
      ∀ (j : ℕ) (hj : j < P.length), 0 < j → j ≤ fr.α →
        ¬ VertexComplete G (P[j]'hj) Y := by
  have := Fintype.ofFinite V
  classical
  revert hF₂after
  rcases fr with ⟨Q, hQl, hQlen3, hQfrom, htailF, hFmem, hfkX, huniqueX,
    α, β, a₂, b₂, hαlt, hβlt, ha₂lt, hb₂lt, hαa, haβ, hβb,
    hαatt, hβatt, hW₁range, hαβnoY, hP₂noY, hP₂ends, hW₂range⟩
  intro hAfter
  have hAfter' : ∀ (j : ℕ) (hj : j < P.length),
      P[j]'hj ∈ attachments G {z : V | z ∈ Q.drop 2} {z : V | z ∈ P} → b ≤ j := by
    simpa using hAfter
  obtain ⟨⟨hXY, hXne, hYne, hXanti, hYanti, hcompl⟩, q₁, q₂, qₙ,
    ⟨hPfrom, hq₂h, hPXY, hPlen⟩, hXuniq0, hq₁Y, hother, hq₂Y, hqₙY⟩ := hopt.1
  have hP : IsPathList G P := hPfrom.1
  have hnd : P.Nodup := PathBasics.path_nodup hP
  have hq₁ : q₁ = p₁ := Option.some_injective _ (hPfrom.2.1.symm.trans hhead)
  have hqn : qₙ = pₙ := Option.some_injective _ (hPfrom.2.2.symm.trans hlast)
  have h0lt : 0 < P.length := by omega
  have hp0 : P[0]'h0lt = p₁ := PathBasics.getElem_zero_of_head? hhead h0lt
  have h1lt : 1 < P.length := by omega
  have hp1 : P[1]'h1lt = q₂ := by
    have h := hq₂h
    rw [List.head?_eq_getElem?,
      List.getElem?_eq_getElem (show 0 < P.tail.length by simp; omega)] at h
    simpa using h
  have hXuniq : ∀ v ∈ P, VertexComplete G v X ↔ (v = p₁ ∨ v = pₙ) := by
    intro v hv
    rw [← hq₁, ← hqn]
    exact hXuniq0 v hv
  have hp₁Y : VertexComplete G p₁ Y := by rw [← hq₁]; exact hq₁Y
  have hFP : ∀ z ∈ F, z ∉ P := fun z hz => (hmin.1.1 z hz).2
  have hFXY : ∀ z ∈ F, z ∉ X ∪ Y := fun z hz => (hmin.1.1 z hz).1
  have hFY : ∀ z ∈ F, ¬ VertexComplete G z Y := hmin.1.2.2
  have hF₂idx : ∀ (m : ℕ) (hm : m < Q.length), 2 ≤ m → Q[m]'hm ∈
      {z : V | z ∈ Q.drop 2} := by
    intro m hm hm2
    have hi : m - 2 < (Q.drop 2).length := by simp; omega
    have he : (Q.drop 2)[m - 2]'hi = Q[m]'hm := by
      simp only [List.getElem_drop]
      exact gidx Q (by omega) (by omega) hm
    rw [← he]
    exact List.getElem_mem hi
  have hf1F : Q[1]'(by omega) ∈ F :=
    (hFmem _).mpr ⟨1, by omega, le_rfl, rfl⟩
  have hfkF : Q[Q.length - 1]'(by omega) ∈ F :=
    (hFmem _).mpr ⟨Q.length - 1, by omega, by omega, rfl⟩
  have hf1F₁ : Q[1]'(by omega) ∈ {z : V | z ∈ SPGT.interior Q} :=
    PathBasics.getElem_mem_interior hQl (by omega) (by omega) (by omega)
  have hαf1 : G.Adj (P[α]'hαlt) (Q[1]'(by omega)) := by
    obtain ⟨-, z, hzF₁, hαz⟩ := hαatt
    obtain ⟨m, hm, hm1, hm2, he⟩ :=
      PathBasics.exists_getElem_of_mem_interior hQl hzF₁
    have hmEq : m = 1 := by
      by_contra hne
      have hmF₂ := hF₂idx m hm (by omega)
      have hatt₂ : P[α]'hαlt ∈
          attachments G {z : V | z ∈ Q.drop 2} {z : V | z ∈ P} :=
        ⟨List.getElem_mem hαlt, Q[m]'hm, hmF₂, by rw [he]; exact hαz⟩
      have := hAfter' α hαlt hatt₂
      omega
    have he' : Q[1]'(by omega) = z := by
      exact (gidx Q hmEq.symm (by omega) hm).trans he
    rw [he']
    exact hαz
  have hTailFrom : IsPathFrom G Q.tail (Q[1]'(by omega))
      (Q[Q.length - 1]'(by omega)) := by
    have htailPath : IsPathList G Q.tail := by
      simpa only [List.drop_one] using PathBasics.isPathList_drop hQl (show 1 < Q.length by omega)
    refine ⟨htailPath, tail_head?_getElem (by omega), ?_⟩
    rw [List.getLast?_tail, ite_eq_right (by omega), List.getLast?_eq_getElem?,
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
      exact ⟨i + 1, hm, by omega, by simp⟩
    · rintro ⟨m, hm, hm1, rfl⟩
      have hi : m - 1 < Q.tail.length := by simp; omega
      have he : Q.tail[m - 1]'hi = Q[m]'hm := by
        simp only [List.getElem_tail]
        exact gidx Q (by omega) (by omega) hm
      rw [← he]
      exact List.getElem_mem hi
  have hP'from0 : IsPathFrom G ((P.drop 0).take (α - 0 + 1) ++ Q.tail)
      (P[0]'h0lt) (Q[Q.length - 1]'(by omega)) := by
    refine PathGlue.glue_path hLfrom hTailFrom ?_ ?_
    · intro x hx hxt
      obtain ⟨i, hi, -, rfl⟩ := (hmemL x).mp hx
      exact hFP _ ((htailF _).mp hxt) (List.getElem_mem hi)
    · intro x hx y hy
      obtain ⟨i, hi, hiα, rfl⟩ := (hmemL x).mp hx
      obtain ⟨m, hm, hm1, rfl⟩ := (hmemTail y).mp hy
      constructor
      · intro hadj
        by_cases hmlast : m = Q.length - 1
        · have hatt₂ : P[i]'hi ∈
              attachments G {z : V | z ∈ Q.drop 2} {z : V | z ∈ P} :=
            ⟨List.getElem_mem hi, Q[m]'hm, hF₂idx m hm (by omega), hadj⟩
          have := hAfter' i hi hatt₂
          omega
        · have hmF₁ : Q[m]'hm ∈ {z : V | z ∈ SPGT.interior Q} :=
            PathBasics.getElem_mem_interior hQl hm hm1 (by omega)
          have hatt₁ : P[i]'hi ∈
              attachments G {z : V | z ∈ SPGT.interior Q} {z : V | z ∈ P} :=
            ⟨List.getElem_mem hi, Q[m]'hm, hmF₁, hadj⟩
          have hir := hW₁range i hi hatt₁
          have hiEq : i = α := by omega
          have hmEq : m = 1 := by
            by_contra hmne
            have hatt₂ : P[i]'hi ∈
                attachments G {z : V | z ∈ Q.drop 2} {z : V | z ∈ P} :=
              ⟨List.getElem_mem hi, Q[m]'hm, hF₂idx m hm (by omega), hadj⟩
            have := hAfter' i hi hatt₂
            omega
          exact ⟨gidx P hiEq hi hαlt, gidx Q hmEq hm (by omega)⟩
      · rintro ⟨he1, he2⟩
        have hiEq : i = α := (List.Nodup.getElem_inj_iff hnd).mp he1
        have hmEq : m = 1 :=
          (List.Nodup.getElem_inj_iff (PathBasics.path_nodup hQl)).mp he2
        subst hiEq
        subst hmEq
        exact hαf1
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
    obtain ⟨j, hj, hjα, rfl⟩ :
        ∃ (j : ℕ) (hj : j < P.length), j ≤ α ∧ P[j]'hj = w := by
      rcases (hmemP' w).mp hw with h | h
      · exact h
      · exact absurd hwY (hFY _ ((htailF _).mp h))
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
    set p₂' : V := P'[1]'hP'1lt with hp₂'def
    have hp₂'head : P'.tail.head? = some p₂' := by
      rw [hp₂'def]
      exact tail_head?_getElem hP'1lt
    have hp₂'Y : ¬ VertexComplete G p₂' Y := by
      intro hpY
      have hpMem : p₂' ∈ P' := by rw [hp₂'def]; exact List.getElem_mem _
      rcases (hmemP' _).mp hpMem with ⟨i, hi, hiα, hieq⟩ | htail
      · have hP'0 : P'[0]'(by omega) = p₁ :=
          PathBasics.getElem_zero_of_head? hP'from.2.1 (by omega)
        have hadj0 : G.Adj p₁ p₂' := by
          rw [← hP'0, hp₂'def]
          exact PathBasics.path_adj_succ hP'l (show 0 + 1 < P'.length by omega)
        have hadjP : G.Adj (P[0]'h0lt) (P[i]'hi) := by rw [hp0, hieq]; exact hadj0
        have hiIdx := (PathBasics.path_adj_iff hP h0lt hi).mp hadjP
        have hiEq : i = 1 := by omega
        subst hiEq
        apply hq₂Y
        rw [← hieq] at hpY
        rw [hp1] at hpY
        exact hpY
      · exact hFY _ ((htailF _).mp htail) hpY
    have hout : ∀ v ∈ P', v ∉ X ∧ v ∉ Y := by
      intro v hv
      rcases (hmemP' v).mp hv with ⟨i, hi, -, rfl⟩ | htail
      · exact hPXY _ (List.getElem_mem hi)
      · exact ⟨fun hx => hFXY _ ((htailF _).mp htail) (Set.mem_union_left _ hx),
          fun hy => hFXY _ ((htailF _).mp htail) (Set.mem_union_right _ hy)⟩
    have hXc : ∀ v ∈ P', VertexComplete G v X ↔
        (v = p₁ ∨ v = Q[Q.length - 1]'(by omega)) := by
      intro v hv
      rcases (hmemP' v).mp hv with ⟨i, hi, hiα, rfl⟩ | htail
      · constructor
        · intro hvX
          rcases (hXuniq _ (List.getElem_mem hi)).mp hvX with he | he
          · exact Or.inl he
          · exfalso
            have hin : i = P.length - 1 := by
              have hpN : P[P.length - 1]'(by omega) = pₙ :=
                PathBasics.getElem_last_of_getLast? hlast (by omega)
              rw [← hpN] at he
              exact (List.Nodup.getElem_inj_iff hnd).mp he
            omega
        · rintro (he | he)
          · exact (hXuniq _ (List.getElem_mem hi)).mpr (Or.inl he)
          · exfalso
            exact hFP _ hfkF (by rw [← he]; exact List.getElem_mem hi)
      · constructor
        · intro hvX
          exact Or.inr (huniqueX v ((htailF _).mp htail) hvX)
        · rintro (rfl | rfl)
          · exfalso
            exact hFP _ ((htailF _).mp htail) (PathBasics.head_mem hhead)
          · exact hfkX
    have hpw : IsPseudowheel G X Y P' :=
      PseudowheelBuilder.isPseudowheel_mk hXY hXne hYne hXanti hYanti hcompl hP'from
        hp₂'head hout hP'5 hXc hp₁Y ⟨P[j]'hj, hw, hwne, hwY⟩ hp₂'Y (hFY _ hfkF)
    have hsubset : {v : V | v ∈ P' ∧ VertexComplete G v Y} ⊆
        {v : V | v ∈ P ∧ VertexComplete G v Y} := by
      rintro v ⟨hv, hvY⟩
      refine ⟨?_, hvY⟩
      rcases (hmemP' v).mp hv with ⟨i, hi, -, rfl⟩ | htail
      · exact List.getElem_mem hi
      · exact absurd hvY (hFY _ ((htailF _).mp htail))
    have hbnot : P[b]'hblen ∉ {v : V | v ∈ P' ∧ VertexComplete G v Y} := by
      rintro ⟨hbP', -⟩
      rcases (hmemP' _).mp hbP' with ⟨i, hi, hiα, hieq⟩ | htail
      · have hib : i = b := (List.Nodup.getElem_inj_iff hnd).mp hieq
        omega
      · exact hFP _ ((htailF _).mp htail) (List.getElem_mem hblen)
    exact hopt.2.1 ⟨X, Y, P', hpw,
      Set.ncard_lt_ncard
        ((Set.ssubset_iff_of_subset hsubset).mpr
          ⟨P[b]'hblen, ⟨List.getElem_mem hblen, hbY⟩, hbnot⟩)
        (Set.toFinite _)⟩
  refine ⟨hαf1, ?_⟩
  intro j hj hj0 hjα hjY
  have hmem : P[j]'hj ∈ P' := (hmemP' _).mpr (Or.inl ⟨j, hj, hjα, rfl⟩)
  have he := hP'Y _ hmem hjY
  rw [← hp0] at he
  have := (List.Nodup.getElem_inj_iff hnd).mp he
  omega

omit [DecidableEq V] [Fintype V] in
/-- The `b₂ = n` case when `F \ {f₁}` has an actual attachment.  The first such
attachment and the last attachment of `F \ {f_k}` close the path through `F` into the hole
used in the printed proof. -/
private theorem last_nonempty_contra [Finite V] (G : SimpleGraph V) (hG : InF7 G) (X Y : Set V)
    (P : List V) (p₁ pₙ : V) (hopt : OptimalPseudowheel G X Y P)
    (hhead : P.head? = some p₁) (hlast : P.getLast? = some pₙ)
    (F : Set V) (hmin : MinCounterexample G X Y P p₁ pₙ F)
    (a b : ℕ) (halen : a < P.length) (hblen : b < P.length)
    (ha0 : 0 < a) (hab : a < b) (hbY : VertexComplete G (P[b]'hblen) Y)
    (fr : Frame G X Y P F a b halen) (hlast₂ : fr.b₂ = P.length - 1)
    (hW₂ex : ∃ j, ∃ hj : j < P.length,
      P[j]'hj ∈ attachments G {z : V | z ∈ fr.Q.drop 2} {z : V | z ∈ P}) : False := by
  have := Fintype.ofFinite V
  classical
  let Q : List V := fr.Q
  let α : ℕ := fr.α
  let β : ℕ := fr.β
  let a₂ : ℕ := fr.a₂
  let b₂ : ℕ := fr.b₂
  have hQl : IsPathList G Q := fr.hQl
  have hQlen3 : 3 ≤ Q.length := fr.hQlen3
  have hαlt : α < P.length := fr.hαlt
  have hβlt : β < P.length := fr.hβlt
  have ha₂lt : a₂ < P.length := fr.ha₂lt
  have hb₂lt : b₂ < P.length := fr.hb₂lt
  have hαa : α ≤ a := fr.hαa
  have haβ : a ≤ β := fr.haβ
  have hβb : β ≤ b := fr.hβb
  have hβatt : P[β]'hβlt ∈
      attachments G {z : V | z ∈ SPGT.interior Q} {z : V | z ∈ P} := by
    simpa [Q, β] using fr.hβatt
  have hW₁range : ∀ (j : ℕ) (hj : j < P.length),
      P[j]'hj ∈ attachments G {z : V | z ∈ SPGT.interior Q} {z : V | z ∈ P} →
        α ≤ j ∧ j ≤ β := by
    simpa [Q, α, β] using fr.hW₁range
  have hαβnoY : ∀ (j : ℕ) (hj : j < P.length), α < j → j < β →
      ¬ VertexComplete G (P[j]'hj) Y := by
    simpa [α, β] using fr.hαβnoY
  have hP₂noY : ∀ (j : ℕ) (hj : j < P.length), a₂ < j → j < b₂ →
      ¬ VertexComplete G (P[j]'hj) Y := by
    simpa [a₂, b₂] using fr.hP₂noY
  have hW₂range : ∀ (j : ℕ) (hj : j < P.length),
      P[j]'hj ∈ attachments G {z : V | z ∈ Q.drop 2} {z : V | z ∈ P} →
        a₂ ≤ j ∧ j ≤ b₂ := by
    simpa [Q, a₂, b₂] using fr.hW₂range
  have htailF : ∀ z : V, z ∈ Q.tail ↔ z ∈ F := by
    simpa [Q] using fr.htailF
  have hFmem : ∀ z : V, z ∈ F ↔
      ∃ (i : ℕ) (hi : i < Q.length), 1 ≤ i ∧ Q[i]'hi = z := by
    simpa [Q] using fr.hFmem
  have hfkF : Q[Q.length - 1]'(by omega) ∈ F :=
    (hFmem _).mpr ⟨Q.length - 1, by omega, by omega, rfl⟩
  obtain ⟨⟨hXY, hXne, hYne, hXanti, hYanti, hcompl⟩, q₁, q₂, qₙ,
    ⟨hPfrom, hq₂h, hPXY, hPlen⟩, hXuniq0, hq₁Y, hother, hq₂Y, hqₙY⟩ := hopt.1
  have hP : IsPathList G P := hPfrom.1
  have hnd : P.Nodup := PathBasics.path_nodup hP
  have hBerge : Berge G := hG.1.1.1.1
  have hqn : qₙ = pₙ := Option.some_injective _ (hPfrom.2.2.symm.trans hlast)
  have hpₙY : ¬ VertexComplete G pₙ Y := by rw [← hqn]; exact hqₙY
  have h0lt : 0 < P.length := by omega
  have hnlt : P.length - 1 < P.length := by omega
  have h1lt : 1 < P.length := by omega
  have hpn : P[P.length - 1]'hnlt = pₙ :=
    PathBasics.getElem_last_of_getLast? hlast h0lt
  have hp1 : P[1]'h1lt = q₂ := by
    have h := hq₂h
    rw [List.head?_eq_getElem?,
      List.getElem?_eq_getElem (show 0 < P.tail.length by simp; omega)] at h
    simpa using h
  have hFP : ∀ z ∈ F, z ∉ P := fun z hz => (hmin.1.1 z hz).2
  have hFXY : ∀ z ∈ F, z ∉ X ∪ Y := fun z hz => (hmin.1.1 z hz).1
  have hFY : ∀ z ∈ F, ¬ VertexComplete G z Y := hmin.1.2.2
  have hPY : ∀ z ∈ P, z ∉ Y := fun z hz => (hPXY z hz).2
  have hQtailSub : ∀ z : V, z ∈ Q.tail → z ∈ F := by
    intro z hz
    exact (htailF z).mp hz
  have hF₂sub : ∀ z : V, z ∈ Q.drop 2 → z ∈ F := by
    intro z hz
    apply hQtailSub z
    have he : Q.drop 2 = Q.tail.tail := by
      cases Q with
      | nil => rfl
      | cons x l => cases l <;> rfl
    rw [he] at hz
    exact List.mem_of_mem_tail hz
  have hF₂idx : ∀ (m : ℕ) (hm : m < Q.length), 2 ≤ m →
      Q[m]'hm ∈ {z : V | z ∈ Q.drop 2} := by
    intro m hm hm2
    have hi : m - 2 < (Q.drop 2).length := by simp; omega
    have he : (Q.drop 2)[m - 2]'hi = Q[m]'hm := by
      simp only [List.getElem_drop]
      exact gidx Q (by omega) (by omega) hm
    rw [← he]
    exact List.getElem_mem hi
  have hf1F₁ : Q[1]'(by omega) ∈ {z : V | z ∈ SPGT.interior Q} :=
    PathBasics.getElem_mem_interior hQl (by omega) (by omega) (by omega)
  have hfkF₂ : Q[Q.length - 1]'(by omega) ∈ {z : V | z ∈ Q.drop 2} :=
    hF₂idx _ (by omega) (by omega)
  have hf1notF₂ : Q[1]'(by omega) ∉ {z : V | z ∈ Q.drop 2} := by
    intro hz
    obtain ⟨i, hi, he⟩ := List.getElem_of_mem hz
    have hiQ : 2 + i < Q.length := by simp only [List.length_drop] at hi; omega
    have heq : Q[2 + i]'hiQ = Q[1]'(by omega) := by simpa using he
    have := (List.Nodup.getElem_inj_iff (PathBasics.path_nodup hQl)).mp heq
    omega
  have hbn : b ≠ P.length - 1 := by
    intro he
    apply hpₙY
    rw [← hpn]
    rw [gidx P he hblen hnlt] at hbY
    exact hbY
  have hblast : b < P.length - 1 := by omega
  have hba₂ : b ≤ a₂ := by
    by_contra hlt
    have hb₂last : b₂ = P.length - 1 := by simpa [b₂] using hlast₂
    exact hP₂noY b hblen (by omega) (by omega) hbY
  have hF₂after : ∀ (j : ℕ) (hj : j < P.length),
      P[j]'hj ∈ attachments G {z : V | z ∈ Q.drop 2} {z : V | z ∈ P} → b ≤ j := by
    intro j hj hatt
    have hjrange := hW₂range j hj hatt
    omega
  obtain ⟨hαf1, hleftY⟩ := left_clear G X Y P p₁ pₙ hopt hhead hlast F hmin
    a b halen hblen ha0 hab hbY fr (by simpa [Q] using hF₂after)
  have hleftY' : ∀ (j : ℕ) (hj : j < P.length), 0 < j → j ≤ α →
      ¬ VertexComplete G (P[j]'hj) Y := by
    simpa [α] using hleftY
  obtain ⟨hγlt, hγatt⟩ := Nat.find_spec hW₂ex
  let γ : ℕ := Nat.find hW₂ex
  have hγmin : ∀ (j : ℕ) (hj : j < P.length), j < γ →
      P[j]'hj ∉ attachments G {z : V | z ∈ Q.drop 2} {z : V | z ∈ P} := by
    intro j hj hjγ hatt
    exact Nat.find_min hW₂ex hjγ ⟨hj, hatt⟩
  have ha₂γ : a₂ ≤ γ := (hW₂range γ hγlt hγatt).1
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
          · exact absurd hjY (hleftY' j hj (by omega) hjα)
          · exact absurd hjY (hαβnoY j hj hαj hjβ)
        · by_cases hβj : β < j
          · have hjlast : j < P.length - 1 := by
              by_contra hn
              have hjEq : j = P.length - 1 := by omega
              apply hpₙY
              rw [← hpn]
              rw [gidx P hjEq hj hnlt] at hjY
              exact hjY
            have hb₂last : b₂ = P.length - 1 := by simpa [b₂] using hlast₂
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
        rcases hiLoc with hiLoc | hiLoc <;> rcases hjLoc with hjLoc | hjLoc
        · have hij : i = j := by omega
          exact (G.ne_of_adj huv) (gidx P hij hi hj)
        · omega
        · omega
        · have hij : i = j := by omega
          exact (G.ne_of_adj huv) (gidx P hij hi hj)
      have hthreeP : 3 ≤ (HoleYEdgeParity.yEdges G Y P).ncard :=
        (_root_.PaperLib.PerfectGraph.Statements.S18.SPGT.thm_18_4 G hG X Y P hopt.1).1.2
      have hzero : (HoleYEdgeParity.yEdges G Y P).ncard = 0 := by
        rw [hempty, Set.ncard_empty]
      omega
    · exact hlt
  have hβf1 : G.Adj (P[β]'hβlt) (Q[1]'(by omega)) := by
    obtain ⟨-, z, hzF₁, hβz⟩ := hβatt
    obtain ⟨m, hm, hm1, hm2, he⟩ :=
      PathBasics.exists_getElem_of_mem_interior hQl hzF₁
    have hmEq : m = 1 := by
      by_contra hne
      have hmF₂ := hF₂idx m hm (by omega)
      have hatt₂ : P[β]'hβlt ∈
          attachments G {z : V | z ∈ Q.drop 2} {z : V | z ∈ P} :=
        ⟨List.getElem_mem hβlt, Q[m]'hm, hmF₂, by rw [he]; exact hβz⟩
      exact (hγmin β hβlt hβγ hatt₂).elim
    have he' : Q[1]'(by omega) = z := (gidx Q hmEq.symm (by omega) hm).trans he
    rw [he']
    exact hβz
  have hγfk : G.Adj (P[γ]'hγlt) (Q[Q.length - 1]'(by omega)) := by
    obtain ⟨-, z, hzF₂, hγz⟩ := hγatt
    obtain ⟨m, hm, hm1, he⟩ := (hFmem z).mp (hF₂sub z hzF₂)
    have hm2 : 2 ≤ m := by
      by_contra hlt
      have hmEq : m = 1 := by omega
      subst hmEq
      exact hf1notF₂ (by rw [he]; exact hzF₂)
    have hmEq : m = Q.length - 1 := by
      by_contra hne
      have hmF₁ : Q[m]'hm ∈ {z : V | z ∈ SPGT.interior Q} :=
        PathBasics.getElem_mem_interior hQl hm (by omega) (by omega)
      have hatt₁ : P[γ]'hγlt ∈
          attachments G {z : V | z ∈ SPGT.interior Q} {z : V | z ∈ P} :=
        ⟨List.getElem_mem hγlt, Q[m]'hm, hmF₁, by rw [he]; exact hγz⟩
      have := hW₁range γ hγlt hatt₁
      omega
    have he' : z = Q[Q.length - 1]'(by omega) := by
      rw [← he]
      exact gidx Q hmEq hm (by omega)
    rw [he'] at hγz
    exact hγz
  have hTailFrom : IsPathFrom G Q.tail (Q[1]'(by omega))
      (Q[Q.length - 1]'(by omega)) := by
    have ht : IsPathList G Q.tail := by
      simpa only [List.drop_one] using PathBasics.isPathList_drop hQl (show 1 < Q.length by omega)
    refine ⟨ht, tail_head?_getElem (by omega), ?_⟩
    rw [List.getLast?_tail, ite_eq_right (by omega), List.getLast?_eq_getElem?,
      List.getElem?_eq_getElem (show Q.length - 1 < Q.length by omega)]
  let S : List V := (P.drop β).take (γ - β + 1)
  have hSfrom : IsPathFrom G S (P[β]'hβlt) (P[γ]'hγlt) := by
    dsimp [S]
    exact PathBasics.isPathFrom_slice hP hβγ hγlt
  have hSrev : IsPathFrom G S.reverse (P[γ]'hγlt) (P[β]'hβlt) :=
    PathBasics.isPathFrom_reverse hSfrom
  have hmemS : ∀ x : V, x ∈ S.reverse ↔
      ∃ (j : ℕ) (hj : j < P.length), β ≤ j ∧ j ≤ γ ∧ P[j]'hj = x := by
    intro x
    rw [List.mem_reverse]
    dsimp [S]
    rw [PathBasics.mem_slice_iff P (le_of_lt hβγ) hγlt]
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
      exact hFP _ (hQtailSub _ hx) (List.getElem_mem hj)
    · intro x hx y hy
      obtain ⟨m, hm, hm1, rfl⟩ := (hmemTail x).mp hx
      obtain ⟨j, hj, hβj, hjγ, rfl⟩ := (hmemS y).mp hy
      constructor
      · intro hadj
        rcases eq_or_lt_of_le hm1 with hmone | hmgt
        · subst hmone
          have hatt : P[j]'hj ∈
              attachments G {z : V | z ∈ SPGT.interior Q} {z : V | z ∈ P} :=
            ⟨List.getElem_mem hj, _, hf1F₁, hadj.symm⟩
          have hjle := (hW₁range j hj hatt).2
          have hjeq : j = β := by omega
          subst hjeq
          exact Or.inr ⟨rfl, rfl⟩
        · by_cases hmlast : m = Q.length - 1
          · subst hmlast
            have hatt : P[j]'hj ∈
                attachments G {z : V | z ∈ Q.drop 2} {z : V | z ∈ P} :=
              ⟨List.getElem_mem hj, _, hfkF₂, hadj.symm⟩
            have hjge : γ ≤ j := by
              by_contra hlt
              exact hγmin j hj (by omega) hatt
            have hjeq : j = γ := by omega
            subst hjeq
            exact Or.inl ⟨rfl, rfl⟩
          · have hmF₁ : Q[m]'hm ∈ {z : V | z ∈ SPGT.interior Q} :=
              PathBasics.getElem_mem_interior hQl hm hm1 (by omega)
            have hatt₁ : P[j]'hj ∈
                attachments G {z : V | z ∈ SPGT.interior Q} {z : V | z ∈ P} :=
              ⟨List.getElem_mem hj, _, hmF₁, hadj.symm⟩
            have hjle := (hW₁range j hj hatt₁).2
            have hmF₂ := hF₂idx m hm (by omega)
            have hatt₂ : P[j]'hj ∈
                attachments G {z : V | z ∈ Q.drop 2} {z : V | z ∈ P} :=
              ⟨List.getElem_mem hj, _, hmF₂, hadj.symm⟩
            exact (hγmin j hj (by omega) hatt₂).elim
      · rintro (⟨hm', hj'⟩ | ⟨hm', hj'⟩)
        · have hmEq : m = Q.length - 1 :=
            (List.Nodup.getElem_inj_iff (PathBasics.path_nodup hQl)).mp hm'
          have hjEq : j = γ := (List.Nodup.getElem_inj_iff hnd).mp hj'
          subst hmEq
          subst hjEq
          exact hγfk.symm
        · have hmEq : m = 1 :=
            (List.Nodup.getElem_inj_iff (PathBasics.path_nodup hQl)).mp hm'
          have hjEq : j = β := (List.Nodup.getElem_inj_iff hnd).mp hj'
          subst hmEq
          subst hjEq
          exact hβf1.symm
    · dsimp [S]
      rw [List.length_reverse, PathBasics.length_slice P (le_of_lt hβγ) hγlt]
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
      · exact absurd hjY (hleftY' j hj (by omega) hjα)
      · exact absurd hjY (hαβnoY j hj hαj (by omega))
    · by_contra hlt
      have hjlast : j < P.length - 1 := by
        by_contra hn
        have hjEq : j = P.length - 1 := by omega
        apply hpₙY
        rw [← hpn]
        rw [gidx P hjEq hj hnlt] at hjY
        exact hjY
      have hb₂last : b₂ = P.length - 1 := by simpa [b₂] using hlast₂
      exact hP₂noY j hj (by omega) (by omega) hjY
  have hHY : ∀ w ∈ Q.tail ++ S.reverse, w ∉ Y := by
    intro w hw
    rw [List.mem_append] at hw
    rcases hw with hw | hw
    · exact fun h => hFXY _ (hQtailSub _ hw) (Set.mem_union_right _ h)
    · obtain ⟨j, hj, -, -, rfl⟩ := (hmemS w).mp hw
      exact hPY _ (List.getElem_mem hj)
  have hyeq : HoleYEdgeParity.yEdges G Y (Q.tail ++ S.reverse) =
      HoleYEdgeParity.yEdges G Y P := by
    have hto : ∀ w ∈ Q.tail ++ S.reverse, VertexComplete G w Y → w ∈ P := by
      intro w hw hwY
      rw [List.mem_append] at hw
      rcases hw with hw | hw
      · exact absurd hwY (hFY _ (hQtailSub _ hw))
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
  have h184 := _root_.PaperLib.PerfectGraph.Statements.S18.SPGT.thm_18_4 G hG X Y P hopt.1
  exact HoleYEdgeParity.not_odd_ge_three_yEdges' hBerge hYanti hHole hHY
    (by rw [hyeq]; exact h184.1.1) (by rw [hyeq]; exact h184.1.2)

omit [DecidableEq V] [Fintype V] in
/-- The path `f_k-⋯-f₁-p_β-⋯-p_n` contradicts 18.3 whenever no vertex of its
`P`-suffix attaches to `F \ {f₁}` and that suffix has an odd number of `Y`-complete edges. -/
private theorem suffix_path_contra [Finite V] (G : SimpleGraph V) (hG : InF7 G) (X Y : Set V)
    (P : List V) (p₁ pₙ : V) (hopt : OptimalPseudowheel G X Y P)
    (hhead : P.head? = some p₁) (hlast : P.getLast? = some pₙ)
    (F : Set V) (hmin : MinCounterexample G X Y P p₁ pₙ F)
    (a b : ℕ) (halen : a < P.length) (ha0 : 0 < a)
    (fr : Frame G X Y P F a b halen)
    (hNoF₂ : ∀ (j : ℕ) (hj : j < P.length), fr.β ≤ j →
      P[j]'hj ∉ attachments G {z : V | z ∈ fr.Q.drop 2} {z : V | z ∈ P})
    (hoddSuffix : Odd (HoleYEdgeParity.yEdges G Y (P.drop fr.β)).ncard) : False := by
  have := Fintype.ofFinite V
  classical
  let Q : List V := fr.Q
  let β : ℕ := fr.β
  have hQl : IsPathList G Q := fr.hQl
  have hQlen3 : 3 ≤ Q.length := fr.hQlen3
  have hβlt : β < P.length := fr.hβlt
  have hβpos : 0 < β := by have := fr.haβ; omega
  have hβatt : P[β]'hβlt ∈
      attachments G {z : V | z ∈ SPGT.interior Q} {z : V | z ∈ P} := by
    simpa [Q, β] using fr.hβatt
  have hW₁range : ∀ (j : ℕ) (hj : j < P.length),
      P[j]'hj ∈ attachments G {z : V | z ∈ SPGT.interior Q} {z : V | z ∈ P} →
        fr.α ≤ j ∧ j ≤ β := by
    simpa [Q, β] using fr.hW₁range
  have hNoF₂' : ∀ (j : ℕ) (hj : j < P.length), β ≤ j →
      P[j]'hj ∉ attachments G {z : V | z ∈ Q.drop 2} {z : V | z ∈ P} := by
    simpa [Q, β] using hNoF₂
  have hoddSuffix' : Odd (HoleYEdgeParity.yEdges G Y (P.drop β)).ncard := by
    simpa [β] using hoddSuffix
  have htailF : ∀ z : V, z ∈ Q.tail ↔ z ∈ F := by
    simpa [Q] using fr.htailF
  have hFmem : ∀ z : V, z ∈ F ↔
      ∃ (i : ℕ) (hi : i < Q.length), 1 ≤ i ∧ Q[i]'hi = z := by
    simpa [Q] using fr.hFmem
  have hfkF' : Q[Q.length - 1]'(by omega) ∈ F :=
    (hFmem _).mpr ⟨Q.length - 1, by omega, by omega, rfl⟩
  obtain ⟨⟨hXY, hXne, hYne, hXanti, hYanti, hcompl⟩, q₁, q₂, qₙ,
    ⟨hPfrom, hq₂h, hPXY, hPlen⟩, hXuniq0, hq₁Y, hother, hq₂Y, hqₙY⟩ := hopt.1
  have hP : IsPathList G P := hPfrom.1
  have hnd : P.Nodup := PathBasics.path_nodup hP
  have hq1 : q₁ = p₁ := Option.some_injective _ (hPfrom.2.1.symm.trans hhead)
  have hqn : qₙ = pₙ := Option.some_injective _ (hPfrom.2.2.symm.trans hlast)
  have hpₙY : ¬ VertexComplete G pₙ Y := by rw [← hqn]; exact hqₙY
  have h0lt : 0 < P.length := by omega
  have hnlt : P.length - 1 < P.length := by omega
  have hpn : P[P.length - 1]'hnlt = pₙ :=
    PathBasics.getElem_last_of_getLast? hlast h0lt
  have hXuniq : ∀ v ∈ P, VertexComplete G v X ↔ (v = p₁ ∨ v = pₙ) := by
    intro v hv
    rw [← hq1, ← hqn]
    exact hXuniq0 v hv
  have hFP : ∀ z ∈ F, z ∉ P := fun z hz => (hmin.1.1 z hz).2
  have hFXY : ∀ z ∈ F, z ∉ X ∪ Y := fun z hz => (hmin.1.1 z hz).1
  have hFY : ∀ z ∈ F, ¬ VertexComplete G z Y := hmin.1.2.2
  have hF₂idx : ∀ (m : ℕ) (hm : m < Q.length), 2 ≤ m →
      Q[m]'hm ∈ {z : V | z ∈ Q.drop 2} := by
    intro m hm hm2
    have hi : m - 2 < (Q.drop 2).length := by simp; omega
    have he : (Q.drop 2)[m - 2]'hi = Q[m]'hm := by
      simp only [List.getElem_drop]
      exact gidx Q (by omega) (by omega) hm
    rw [← he]
    exact List.getElem_mem hi
  have hf1F₁ : Q[1]'(by omega) ∈ {z : V | z ∈ SPGT.interior Q} :=
    PathBasics.getElem_mem_interior hQl (by omega) (by omega) (by omega)
  have hβf1 : G.Adj (P[β]'hβlt) (Q[1]'(by omega)) := by
    obtain ⟨-, z, hzF₁, hβz⟩ := hβatt
    obtain ⟨m, hm, hm1, hm2, he⟩ :=
      PathBasics.exists_getElem_of_mem_interior hQl hzF₁
    have hmEq : m = 1 := by
      by_contra hne
      have hatt₂ : P[β]'hβlt ∈
          attachments G {z : V | z ∈ Q.drop 2} {z : V | z ∈ P} :=
        ⟨List.getElem_mem hβlt, Q[m]'hm, hF₂idx m hm (by omega), by rw [he]; exact hβz⟩
      exact (hNoF₂' β hβlt le_rfl hatt₂).elim
    have he' : Q[1]'(by omega) = z := (gidx Q hmEq.symm (by omega) hm).trans he
    rw [he']
    exact hβz
  have hTailFrom : IsPathFrom G Q.tail (Q[1]'(by omega))
      (Q[Q.length - 1]'(by omega)) := by
    have ht : IsPathList G Q.tail := by
      simpa only [List.drop_one] using PathBasics.isPathList_drop hQl (show 1 < Q.length by omega)
    refine ⟨ht, tail_head?_getElem (by omega), ?_⟩
    rw [List.getLast?_tail, ite_eq_right (by omega), List.getLast?_eq_getElem?,
      List.getElem?_eq_getElem (show Q.length - 1 < Q.length by omega)]
  have hTailRev : IsPathFrom G Q.tail.reverse (Q[Q.length - 1]'(by omega))
      (Q[1]'(by omega)) := PathBasics.isPathFrom_reverse hTailFrom
  have hDropFrom : IsPathFrom G (P.drop β) (P[β]'hβlt) pₙ := by
    refine ⟨PathBasics.isPathList_drop hP hβlt, ?_, ?_⟩
    · rw [List.head?_drop, List.getElem?_eq_getElem hβlt]
    · rw [List.getLast?_drop, ite_eq_right (by omega)]
      exact hlast
  have hmemTail : ∀ x : V, x ∈ Q.tail.reverse ↔
      ∃ (m : ℕ) (hm : m < Q.length), 1 ≤ m ∧ Q[m]'hm = x := by
    intro x
    rw [List.mem_reverse]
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
  have hmemDrop : ∀ x : V, x ∈ P.drop β ↔
      ∃ (j : ℕ) (hj : j < P.length), β ≤ j ∧ P[j]'hj = x := by
    intro x
    constructor
    · intro hx
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
      have hj : β + i < P.length := by simp only [List.length_drop] at hi; omega
      exact ⟨β + i, hj, by omega, by simp⟩
    · rintro ⟨j, hj, hβj, rfl⟩
      have hi : j - β < (P.drop β).length := by simp; omega
      have he : (P.drop β)[j - β]'hi = P[j]'hj := by
        simp only [List.getElem_drop]
        exact gidx P (by omega) (by omega) hj
      rw [← he]
      exact List.getElem_mem hi
  let R : List V := Q.tail.reverse ++ P.drop β
  have hRfrom : IsPathFrom G R (Q[Q.length - 1]'(by omega)) pₙ := by
    dsimp [R]
    refine PathGlue.glue_path hTailRev hDropFrom ?_ ?_
    · intro x hx hxp
      obtain ⟨j, hj, -, rfl⟩ := (hmemDrop x).mp hxp
      exact hFP _ ((htailF _).mp (by simpa using hx)) (List.getElem_mem hj)
    · intro x hx y hy
      obtain ⟨m, hm, hm1, rfl⟩ := (hmemTail x).mp hx
      obtain ⟨j, hj, hβj, rfl⟩ := (hmemDrop y).mp hy
      constructor
      · intro hadj
        rcases eq_or_lt_of_le hm1 with hmone | hmgt
        · subst hmone
          have hatt₁ : P[j]'hj ∈
              attachments G {z : V | z ∈ SPGT.interior Q} {z : V | z ∈ P} :=
            ⟨List.getElem_mem hj, _, hf1F₁, hadj.symm⟩
          have hjle := (hW₁range j hj hatt₁).2
          have hjeq : j = β := by omega
          subst hjeq
          exact ⟨rfl, rfl⟩
        · have hatt₂ : P[j]'hj ∈
              attachments G {z : V | z ∈ Q.drop 2} {z : V | z ∈ P} :=
            ⟨List.getElem_mem hj, _, hF₂idx m hm (by omega), hadj.symm⟩
          exact (hNoF₂' j hj hβj hatt₂).elim
      · rintro ⟨hm', hj'⟩
        have hmEq : m = 1 :=
          (List.Nodup.getElem_inj_iff (PathBasics.path_nodup hQl)).mp hm'
        have hjEq : j = β := (List.Nodup.getElem_inj_iff hnd).mp hj'
        subst hmEq
        subst hjEq
        exact hβf1.symm
  have hRXY : ∀ w ∈ R, w ∉ X ∪ Y := by
    intro w hw
    change w ∈ Q.tail.reverse ++ P.drop β at hw
    rcases List.mem_append.mp hw with hw | hw
    · have hwF : w ∈ F := (htailF _).mp (by simpa using hw)
      exact hFXY w hwF
    · obtain ⟨j, hj, -, rfl⟩ := (hmemDrop w).mp hw
      rintro (hx | hy)
      · exact (hPXY _ (List.getElem_mem hj)).1 hx
      · exact (hPXY _ (List.getElem_mem hj)).2 hy
  have hRX : ∀ w ∈ R, VertexComplete G w X ↔
      (w = Q[Q.length - 1]'(by omega) ∨ w = pₙ) := by
    intro w hw
    change w ∈ Q.tail.reverse ++ P.drop β at hw
    rcases List.mem_append.mp hw with hw | hw
    · have hwF : w ∈ F := (htailF _).mp (by simpa using hw)
      constructor
      · intro hwX
        exact Or.inl (fr.huniqueX w hwF hwX)
      · rintro (rfl | rfl)
        · exact fr.hfkX
        · exfalso
          exact hFP _ hwF (by rw [← hpn]; exact List.getElem_mem hnlt)
    · obtain ⟨j, hj, hβj, rfl⟩ := (hmemDrop w).mp hw
      constructor
      · intro hwX
        rcases (hXuniq _ (List.getElem_mem hj)).mp hwX with he | he
        · rw [← PathBasics.getElem_zero_of_head? hhead h0lt] at he
          have hj0 := (List.Nodup.getElem_inj_iff hnd).mp he
          omega
        · exact Or.inr he
      · rintro (he | he)
        · exfalso
          exact hFP _ hfkF' (by rw [← he]; exact List.getElem_mem hj)
        · exact (hXuniq _ (List.getElem_mem hj)).mpr (Or.inr he)
  have hyeq : HoleYEdgeParity.yEdges G Y R =
      HoleYEdgeParity.yEdges G Y (P.drop β) := by
    have hto : ∀ w ∈ R, VertexComplete G w Y → w ∈ P.drop β := by
      intro w hw hwY
      change w ∈ Q.tail.reverse ++ P.drop β at hw
      rcases List.mem_append.mp hw with hw | hw
      · exact absurd hwY (hFY _ ((htailF _).mp (by simpa using hw)))
      · exact hw
    ext e
    constructor
    · rintro ⟨u, hu, v, hv, rfl, huv, huY, hvY⟩
      exact ⟨u, hto u hu huY, v, hto v hv hvY, rfl, huv, huY, hvY⟩
    · rintro ⟨u, hu, v, hv, rfl, huv, huY, hvY⟩
      exact ⟨u, by change u ∈ Q.tail.reverse ++ P.drop β; simp [hu],
        v, by change v ∈ Q.tail.reverse ++ P.drop β; simp [hv],
        rfl, huv, huY, hvY⟩
  have hoddR : Odd (HoleYEdgeParity.yEdges G Y R).ncard := by
    rw [hyeq]
    exact hoddSuffix'
  obtain ⟨e, he⟩ : (HoleYEdgeParity.yEdges G Y (P.drop β)).Nonempty :=
    Set.nonempty_of_ncard_ne_zero (by rw [Nat.odd_iff] at hoddSuffix'; omega)
  obtain ⟨u, hu, v, hv, rfl, huv, huY, hvY⟩ := he
  obtain ⟨i, hi, hβi, hiu⟩ := (hmemDrop u).mp hu
  obtain ⟨j, hj, hβj, hjv⟩ := (hmemDrop v).mp hv
  have hidx := (PathBasics.path_adj_iff hP hi hj).mp (by rw [hiu, hjv]; exact huv)
  have hinlast : i ≠ P.length - 1 := by
    intro heq
    apply hpₙY
    rw [← hpn, ← gidx P heq hi hnlt, hiu]
    exact huY
  have hjnlast : j ≠ P.length - 1 := by
    intro heq
    apply hpₙY
    rw [← hpn, ← gidx P heq hj hnlt, hjv]
    exact hvY
  have hR5 : 5 ≤ R.length := by
    change 5 ≤ (Q.tail.reverse ++ P.drop β).length
    simp only [List.length_append, List.length_reverse, List.length_tail, List.length_drop]
    omega
  have huR : u ∈ R := by
    change u ∈ Q.tail.reverse ++ P.drop β
    exact List.mem_append_right _ hu
  have hvR : v ∈ R := by
    change v ∈ Q.tail.reverse ++ P.drop β
    exact List.mem_append_right _ hv
  have htwoY : 2 ≤ {w : V | w ∈ R ∧ VertexComplete G w Y}.ncard :=
    (Set.one_lt_ncard (Set.toFinite _)).mpr
      ⟨u, ⟨huR, huY⟩, v, ⟨hvR, hvY⟩, G.ne_of_adj huv⟩
  have h183 := _root_.PaperLib.PerfectGraph.Statements.S18.SPGT.thm_18_3 G hG X Y hXY hXne hYne
    hXanti hYanti hcompl R (Q[Q.length - 1]'(by omega)) pₙ hRfrom.1 hRXY hR5
    hRfrom.2.1 hRfrom.2.2 hRX
  have hpar := (h183.2 htwoY).2
  have hendempty : {w : V | (w = Q[Q.length - 1]'(by omega) ∨ w = pₙ) ∧
      VertexComplete G w Y} = ∅ := by
    ext w
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨rfl | rfl, hwY⟩
    · exact hFY _ ((htailF _).mp (by
          have hi : Q.length - 1 - 1 < Q.tail.length := by simp; omega
          have he : Q.tail[Q.length - 1 - 1]'hi = Q[Q.length - 1]'(by omega) := by
            simp only [List.getElem_tail]
            exact gidx Q (by omega) (by omega) (by omega)
          rw [← he]
          exact List.getElem_mem hi)) hwY
    · exact hpₙY hwY
  rw [hendempty, Set.ncard_empty] at hpar
  change (HoleYEdgeParity.yEdges G Y R).ncard % 2 = 0 at hpar
  rw [Nat.odd_iff] at hoddR
  omega

omit [DecidableEq V] [Fintype V] in
/-- The `a₂=b₂=0` case with a genuine attachment.  The left part has even
`Y`-complete-edge count by 2.3.  Unless the one edge between the two tight endpoints is
itself `Y`-complete, the odd total count therefore lies in the right suffix and 18.3 applies;
the remaining one-edge exception is `zero_exception_contra`. -/
private theorem zero_nonempty_contra [Finite V] (G : SimpleGraph V) (hG : InF7 G) (X Y : Set V)
    (P : List V) (p₁ pₙ : V) (hopt : OptimalPseudowheel G X Y P)
    (hhead : P.head? = some p₁) (hlast : P.getLast? = some pₙ)
    (F : Set V) (hmin : MinCounterexample G X Y P p₁ pₙ F)
    (a b : ℕ) (halen : a < P.length) (hblen : b < P.length)
    (ha0 : 0 < a) (hab : a < b) (hbY : VertexComplete G (P[b]'hblen) Y)
    (fr : Frame G X Y P F a b halen) (hzero : fr.a₂ = 0 ∧ fr.b₂ = 0)
    (hW₂ex : ∃ j, ∃ hj : j < P.length,
      P[j]'hj ∈ attachments G {z : V | z ∈ fr.Q.drop 2} {z : V | z ∈ P}) : False := by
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
  have haβ : a ≤ β := fr.haβ
  have hβb : β ≤ b := fr.hβb
  have hαβ : α ≤ β := by omega
  have hαβnoY : ∀ (j : ℕ) (hj : j < P.length), α < j → j < β →
      ¬ VertexComplete G (P[j]'hj) Y := by simpa [α, β] using fr.hαβnoY
  have hW₁range : ∀ (j : ℕ) (hj : j < P.length),
      P[j]'hj ∈ attachments G {z : V | z ∈ SPGT.interior Q} {z : V | z ∈ P} →
        α ≤ j ∧ j ≤ β := by
    simpa [Q, α, β] using fr.hW₁range
  have hW₂range : ∀ (j : ℕ) (hj : j < P.length),
      P[j]'hj ∈ attachments G {z : V | z ∈ Q.drop 2} {z : V | z ∈ P} → j = 0 := by
    intro j hj hatt
    have := fr.hW₂range j hj (by simpa [Q] using hatt)
    omega
  have htailF : ∀ z : V, z ∈ Q.tail ↔ z ∈ F := by simpa [Q] using fr.htailF
  have hFmem : ∀ z : V, z ∈ F ↔
      ∃ (m : ℕ) (hm : m < Q.length), 1 ≤ m ∧ Q[m]'hm = z := by
    simpa [Q] using fr.hFmem
  obtain ⟨⟨hXY, hXne, hYne, hXanti, hYanti, hcompl⟩, q₁, q₂, qₙ,
    ⟨hPfrom, hq₂h, hPXY, hPlen⟩, hXuniq, hq₁Y, hother, hq₂Y, hqₙY⟩ := hopt.1
  have hP : IsPathList G P := hPfrom.1
  have hPnd : P.Nodup := PathBasics.path_nodup hP
  have hQnd : Q.Nodup := PathBasics.path_nodup hQl
  have hBerge : Berge G := hG.1.1.1.1
  have h0lt : 0 < P.length := by omega
  have h1lt : 1 < P.length := by omega
  have hp1 : P[1]'h1lt = q₂ := by
    have h := hq₂h
    rw [List.head?_eq_getElem?,
      List.getElem?_eq_getElem (show 0 < P.tail.length by simp; omega)] at h
    simpa using h
  have hp0Y : VertexComplete G (P[0]'h0lt) Y := by
    have hq₁ : q₁ = p₁ := Option.some_injective _ (hPfrom.2.1.symm.trans hhead)
    have hp0 : P[0]'h0lt = p₁ := PathBasics.getElem_zero_of_head? hhead h0lt
    rw [hp0, ← hq₁]
    exact hq₁Y
  have hFP : ∀ z ∈ F, z ∉ P := fun z hz => (hmin.1.1 z hz).2
  have hFXY : ∀ z ∈ F, z ∉ X ∪ Y := fun z hz => (hmin.1.1 z hz).1
  have hFY : ∀ z ∈ F, ¬ VertexComplete G z Y := hmin.1.2.2
  have hF₂idx : ∀ (m : ℕ) (hm : m < Q.length), 2 ≤ m → Q[m]'hm ∈ Q.drop 2 := by
    intro m hm hm2
    have hr : m - 2 < (Q.drop 2).length := by simp; omega
    have he : (Q.drop 2)[m - 2]'hr = Q[m]'hm := by
      simp only [List.getElem_drop]
      exact gidx Q (by omega) (by omega) hm
    rw [← he]
    exact List.getElem_mem hr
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
    rw [(gidx Q hmEq.symm (by omega) hm).trans he]
    exact hjz
  have hαf1_of_pos (hαpos : 0 < α) : G.Adj (P[α]'hαlt) (Q[1]'(by omega)) :=
    hAttF1 α hαlt hαpos (by simpa [Q, α] using fr.hαatt)
  have hp0fk_of_pos (hαpos : 0 < α) :
      G.Adj (P[0]'h0lt) (Q[Q.length - 1]'(by omega)) := by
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
      have := hW₁range j hj hatt₁
      omega
    rw [← gidx P hj0 hj h0lt, (gidx Q hmLast.symm (by omega) hm).trans hzEq]
    exact hjz
  let E := PaperLib.PerfectGraph.ProofLemmas.Thm183EdgeCount.YEdgeIdx G Y P
  let Eleft : Set ℕ := {k | k ∈ E ∧ k < α}
  let Eright : Set ℕ := {k | k ∈ E ∧ β ≤ k}
  have hleftEven : Even Eleft.ncard := by
    by_cases hα2 : 2 ≤ α
    · have hPrefix : IsPathFrom G (P.take (α + 1)) (P[0]'h0lt) (P[α]'hαlt) := by
        simpa using PathBasics.isPathFrom_slice hP (show 0 < α by omega) hαlt
      have hαf1 : G.Adj (P[α]'hαlt) (Q[1]'(by omega)) := hαf1_of_pos (by omega)
      have hp0fk : G.Adj (P[0]'h0lt) (Q[Q.length - 1]'(by omega)) :=
        hp0fk_of_pos (by omega)
      have hTail : IsPathFrom G Q.tail (Q[1]'(by omega)) (Q[Q.length - 1]'(by omega)) := by
        have ht : IsPathList G Q.tail := by
          simpa only [List.drop_one] using
            PathBasics.isPathList_drop hQl (show 1 < Q.length by omega)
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
      have hCY : ∀ z ∈ C, z ∉ Y := by
        intro z hzC hzY
        rcases List.mem_append.mp hzC with hzP | hzQ
        · exact (hPXY z (List.mem_of_mem_take hzP)).2 hzY
        · exact hFXY z ((htailF z).mp hzQ) (Set.mem_union_right _ hzY)
      have hyeq : HoleYEdgeParity.yEdges G Y C =
          HoleYEdgeParity.yEdges G Y (P.take (α + 1)) := by
        ext e
        constructor
        · rintro ⟨u, hu, v, hv, rfl, huv, huY, hvY⟩
          have hup : u ∈ P.take (α + 1) := by
            rcases List.mem_append.mp hu with hu | hu
            · exact hu
            · exact absurd huY (hFY u ((htailF u).mp hu))
          have hvp : v ∈ P.take (α + 1) := by
            rcases List.mem_append.mp hv with hv | hv
            · exact hv
            · exact absurd hvY (hFY v ((htailF v).mp hv))
          exact ⟨u, hup, v, hvp, rfl, huv, huY, hvY⟩
        · rintro ⟨u, hu, v, hv, rfl, huv, huY, hvY⟩
          exact ⟨u, by exact List.mem_append_left _ hu, v, by exact List.mem_append_left _ hv,
            rfl, huv, huY, hvY⟩
      have hPrefixPath : IsPathList G (P.take (α + 1)) := hPrefix.1
      have hleftEq :
          (PaperLib.PerfectGraph.ProofLemmas.Thm183EdgeCount.YEdgeIdx G Y (P.take (α + 1))).ncard =
            Eleft.ncard := by
        simpa [E, Eleft] using yEdgeIdx_take_ncard G Y P hαlt
      by_contra hnotEven
      have hoddLeft : Odd Eleft.ncard := Nat.not_even_iff_odd.mp hnotEven
      have hoddPrefix : Odd (HoleYEdgeParity.yEdges G Y (P.take (α + 1))).ncard := by
        rw [PaperLib.PerfectGraph.ProofLemmas.Thm183EdgeCount.yEdges_ncard_eq_index_ncard
            hPrefixPath,
          hleftEq]
        exact hoddLeft
      have hoddC : Odd (HoleYEdgeParity.yEdges G Y C).ncard := by rw [hyeq]; exact hoddPrefix
      have hidxNonempty :
          (PaperLib.PerfectGraph.ProofLemmas.Thm183EdgeCount.YEdgeIdx G Y
              (P.take (α + 1))).Nonempty := by
        apply Set.nonempty_of_ncard_ne_zero
        rw [hleftEq]
        intro hz
        rw [hz] at hoddLeft
        exact Nat.not_odd_zero hoddLeft
      obtain ⟨k, hk, hkY, hk1Y⟩ := hidxNonempty
      have htakeLen : (P.take (α + 1)).length = α + 1 := by simp; omega
      have hk0 : k ≠ 0 := by
        intro he
        subst k
        apply hq₂Y
        rw [← hp1]
        simpa only [List.getElem_take] using hk1Y
      have hkP : k + 1 < P.length := by rw [htakeLen] at hk; omega
      have hkP0 : k < P.length := by omega
      have hkY' : VertexComplete G (P[k]'hkP0) Y := by
        simpa only [List.getElem_take] using hkY
      have hk1Y' : VertexComplete G (P[k + 1]'hkP) Y := by
        simpa only [List.getElem_take] using hk1Y
      have hkC : P[k]'hkP0 ∈ C := by
        change P[k]'hkP0 ∈ P.take (α + 1) ++ Q.tail
        apply List.mem_append_left
        apply (hmemPrefix _).mpr
        exact ⟨k, hkP0, by rw [htakeLen] at hk; omega, rfl⟩
      have hk1C : P[k + 1]'hkP ∈ C := by
        change P[k + 1]'hkP ∈ P.take (α + 1) ++ Q.tail
        apply List.mem_append_left
        apply (hmemPrefix _).mpr
        exact ⟨k + 1, hkP, by rw [htakeLen] at hk; omega, rfl⟩
      have hp0C : P[0]'h0lt ∈ C := by
        change P[0]'h0lt ∈ P.take (α + 1) ++ Q.tail
        apply List.mem_append_left
        exact (hmemPrefix _).mpr ⟨0, h0lt, by omega, rfl⟩
      have h23 := (_root_.PaperLib.PerfectGraph.Statements.S02.SPGT.thm_2_3 G hBerge Y hYanti C
        (Or.inr hC) hCY).2 hC
      rcases h23 with heven | ⟨c, d, hset, -, -⟩
      · exact hnotEven (by
          rw [← hleftEq,
            ← PaperLib.PerfectGraph.ProofLemmas.Thm183EdgeCount.yEdges_ncard_eq_index_ncard
                hPrefixPath,
            ← hyeq]
          exact heven)
      · have hp0pair : P[0]'h0lt ∈ ({c, d} : Set V) := by
          rw [← hset]
          exact ⟨hp0C, hp0Y⟩
        have hkpair : P[k]'hkP0 ∈ ({c, d} : Set V) := by rw [← hset]; exact ⟨hkC, hkY'⟩
        have hk1pair : P[k + 1]'hkP ∈ ({c, d} : Set V) := by
          rw [← hset]; exact ⟨hk1C, hk1Y'⟩
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp0pair hkpair hk1pair
        have h0k : P[0]'h0lt ≠ P[k]'hkP0 := fun he => by
          have := hPnd.getElem_inj_iff.mp he; omega
        have h0k1 : P[0]'h0lt ≠ P[k + 1]'hkP := fun he => by
          have := hPnd.getElem_inj_iff.mp he; omega
        have hkk1 : P[k]'hkP0 ≠ P[k + 1]'hkP := fun he => by
          have := hPnd.getElem_inj_iff.mp he; omega
        rcases hp0pair with h | h <;> rcases hkpair with h' | h' <;>
          rcases hk1pair with h'' | h''
        · exact h0k (h.trans h'.symm)
        · exact h0k (h.trans h'.symm)
        · exact h0k1 (h.trans h''.symm)
        · exact hkk1 (h'.trans h''.symm)
        · exact hkk1 (h'.trans h''.symm)
        · exact h0k1 (h.trans h''.symm)
        · exact h0k (h.trans h'.symm)
        · exact h0k (h.trans h'.symm)
    · have hEmpty : Eleft = ∅ := by
        ext k
        simp only [Eleft, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨⟨hk, hkY, hk1Y⟩, hkα⟩
        have hk0 : k = 0 := by omega
        subst k
        apply hq₂Y
        rw [← hp1]
        exact hk1Y
      rw [hEmpty, Set.ncard_empty]
      exact Even.zero
  by_cases hException :
      β = α + 1 ∧ VertexComplete G (P[α]'hαlt) Y ∧
        VertexComplete G (P[β]'hβlt) Y
  · exact zero_exception_contra G hG X Y P p₁ pₙ hopt hhead hlast F hmin a b halen hblen
      ha0 hab hbY fr hzero hW₂ex hException.2.1 hException.2.2
      (by simpa [α, β] using hException.1)
  have hcover : E = Eleft ∪ Eright := by
    ext k
    constructor
    · intro hk
      by_cases hkα : k < α
      · exact Or.inl ⟨hk, hkα⟩
      by_cases hβk : β ≤ k
      · exact Or.inr ⟨hk, hβk⟩
      exfalso
      rcases hk with ⟨hklen, hkY, hk1Y⟩
      have hkEq : k = α := by
        by_contra hne
        exact hαβnoY k (by omega) (by omega) (by omega) hkY
      have hstep : β = α + 1 := by
        by_contra hne
        have hk1lt : k + 1 < β := by omega
        exact hαβnoY (k + 1) hklen (by omega) hk1lt hk1Y
      apply hException
      refine ⟨hstep, ?_, ?_⟩
      · simpa only [gidx P hkEq (by omega) hαlt] using hkY
      · have he : k + 1 = β := by omega
        simpa only [gidx P he hklen hβlt] using hk1Y
    · rintro (hk | hk)
      · exact hk.1
      · exact hk.1
  have hdisj : Disjoint Eleft Eright := by
    rw [Set.disjoint_left]
    rintro k ⟨-, hkα⟩ ⟨-, hβk⟩
    omega
  have hEfinite : E.Finite :=
    Set.Finite.subset (Set.finite_Iio P.length) (by
      rintro k ⟨hk, -, -⟩
      exact (show k < P.length by omega))
  have hleftFinite : Eleft.Finite := hEfinite.subset (fun _ h => h.1)
  have hrightFinite : Eright.Finite := hEfinite.subset (fun _ h => h.1)
  have hcard : E.ncard = Eleft.ncard + Eright.ncard := by
    rw [hcover, Set.ncard_union_eq hdisj hleftFinite hrightFinite]
  have hoddE : Odd E.ncard := by
    have h184 := (_root_.PaperLib.PerfectGraph.Statements.S18.SPGT.thm_18_4 G hG X Y P hopt.1).1.1
    change Odd (HoleYEdgeParity.yEdges G Y P).ncard at h184
    rw [PaperLib.PerfectGraph.ProofLemmas.Thm183EdgeCount.yEdges_ncard_eq_index_ncard hP] at h184
    simpa [E] using h184
  have hoddRight : Odd Eright.ncard := by
    rw [Nat.odd_iff] at hoddE ⊢
    rw [Nat.even_iff] at hleftEven
    omega
  have hoddDropIdx : Odd
      (PaperLib.PerfectGraph.ProofLemmas.Thm183EdgeCount.YEdgeIdx G Y (P.drop β)).ncard := by
    rw [yEdgeIdx_drop_ncard G Y P hβlt]
    simpa [E, Eright] using hoddRight
  have hoddSuffix : Odd (HoleYEdgeParity.yEdges G Y (P.drop β)).ncard := by
    rw [PaperLib.PerfectGraph.ProofLemmas.Thm183EdgeCount.yEdges_ncard_eq_index_ncard
      (PathBasics.isPathList_drop hP hβlt)]
    exact hoddDropIdx
  have hNoF₂ : ∀ (j : ℕ) (hj : j < P.length), fr.β ≤ j →
      P[j]'hj ∉ attachments G {z : V | z ∈ fr.Q.drop 2} {z : V | z ∈ P} := by
    intro j hj hβj hatt
    have hj0 := hW₂range j hj (by simpa [Q] using hatt)
    omega
  exact suffix_path_contra G hG X Y P p₁ pₙ hopt hhead hlast F hmin a b halen ha0
    fr hNoF₂ (by simpa [β] using hoddSuffix)

omit [DecidableEq V] [Fintype V] in
/-- If `F \ {f₁}` has no attachment at all, optimality moves every `Y`-complete edge into
the suffix beginning at the last attachment of `F \ {f_k}`; `suffix_path_contra` then applies.
This is the empty-attachment case omitted from the corresponding sentence in the paper. -/
private theorem empty_F₂_contra [Finite V] (G : SimpleGraph V) (hG : InF7 G) (X Y : Set V)
    (P : List V) (p₁ pₙ : V) (hopt : OptimalPseudowheel G X Y P)
    (hhead : P.head? = some p₁) (hlast : P.getLast? = some pₙ)
    (F : Set V) (hmin : MinCounterexample G X Y P p₁ pₙ F)
    (a b : ℕ) (halen : a < P.length) (hblen : b < P.length)
    (ha0 : 0 < a) (hab : a < b) (hbY : VertexComplete G (P[b]'hblen) Y)
    (fr : Frame G X Y P F a b halen)
    (hW₂none : ¬ ∃ j, ∃ hj : j < P.length,
      P[j]'hj ∈ attachments G {z : V | z ∈ fr.Q.drop 2} {z : V | z ∈ P}) : False := by
  have := Fintype.ofFinite V
  classical
  let Q : List V := fr.Q
  let α : ℕ := fr.α
  let β : ℕ := fr.β
  have hαlt : α < P.length := fr.hαlt
  have hβlt : β < P.length := fr.hβlt
  have hαβnoY : ∀ (j : ℕ) (hj : j < P.length), α < j → j < β →
      ¬ VertexComplete G (P[j]'hj) Y := by
    simpa [α, β] using fr.hαβnoY
  obtain ⟨⟨hXY, hXne, hYne, hXanti, hYanti, hcompl⟩, q₁, q₂, qₙ,
    ⟨hPfrom, hq₂h, hPXY, hPlen⟩, hXuniq0, hq₁Y, hother, hq₂Y, hqₙY⟩ := hopt.1
  have hP : IsPathList G P := hPfrom.1
  have hnd : P.Nodup := PathBasics.path_nodup hP
  have h1lt : 1 < P.length := by omega
  have hp1 : P[1]'h1lt = q₂ := by
    have h := hq₂h
    rw [List.head?_eq_getElem?,
      List.getElem?_eq_getElem (show 0 < P.tail.length by simp; omega)] at h
    simpa using h
  have hF₂after : ∀ (j : ℕ) (hj : j < P.length),
      P[j]'hj ∈ attachments G {z : V | z ∈ Q.drop 2} {z : V | z ∈ P} → b ≤ j := by
    intro j hj hatt
    exact (hW₂none ⟨j, hj, by simpa [Q] using hatt⟩).elim
  obtain ⟨hαf1, hleftY⟩ := left_clear G X Y P p₁ pₙ hopt hhead hlast F hmin
    a b halen hblen ha0 hab hbY fr (by simpa [Q] using hF₂after)
  have hleftY' : ∀ (j : ℕ) (hj : j < P.length), 0 < j → j ≤ α →
      ¬ VertexComplete G (P[j]'hj) Y := by
    simpa [α] using hleftY
  have hYloc : ∀ (j : ℕ) (hj : j < P.length),
      VertexComplete G (P[j]'hj) Y → j = 0 ∨ β ≤ j := by
    intro j hj hjY
    by_cases hj0 : j = 0
    · exact Or.inl hj0
    right
    by_contra hjβ
    rcases le_or_gt j α with hjα | hαj
    · exact hleftY' j hj (by omega) hjα hjY
    · exact hαβnoY j hj hαj (by omega) hjY
  have hmemDrop : ∀ (j : ℕ) (hj : j < P.length), β ≤ j → P[j]'hj ∈ P.drop β := by
    intro j hj hβj
    have hi : j - β < (P.drop β).length := by simp; omega
    have he : (P.drop β)[j - β]'hi = P[j]'hj := by
      simp only [List.getElem_drop]
      exact gidx P (by omega) (by omega) hj
    rw [← he]
    exact List.getElem_mem hi
  have hyeq : HoleYEdgeParity.yEdges G Y P =
      HoleYEdgeParity.yEdges G Y (P.drop β) := by
    have hinto : ∀ (i : ℕ) (hi : i < P.length), VertexComplete G (P[i]'hi) Y →
        ∀ (j : ℕ) (hj : j < P.length), G.Adj (P[i]'hi) (P[j]'hj) →
          VertexComplete G (P[j]'hj) Y → P[i]'hi ∈ P.drop β := by
      intro i hi hiY j hj hij hjY
      rcases hYloc i hi hiY with hi0 | hβi
      · subst hi0
        have hidx := (PathBasics.path_adj_iff hP hi hj).mp hij
        have hj1 : j = 1 := by omega
        subst hj1
        exact absurd hjY (by rw [hp1]; exact hq₂Y)
      · exact hmemDrop i hi hβi
    ext e
    constructor
    · rintro ⟨u, hu, v, hv, rfl, huv, huY, hvY⟩
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hu
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hv
      exact ⟨_, hinto i hi huY j hj huv hvY, _, hinto j hj hvY i hi huv.symm huY,
        rfl, huv, huY, hvY⟩
    · rintro ⟨u, hu, v, hv, rfl, huv, huY, hvY⟩
      exact ⟨u, List.mem_of_mem_drop hu, v, List.mem_of_mem_drop hv, rfl, huv, huY, hvY⟩
  have hoddSuffix : Odd (HoleYEdgeParity.yEdges G Y (P.drop β)).ncard := by
    rw [← hyeq]
    exact (_root_.PaperLib.PerfectGraph.Statements.S18.SPGT.thm_18_4 G hG X Y P hopt.1).1.1
  have hNoF₂ : ∀ (j : ℕ) (hj : j < P.length), fr.β ≤ j →
      P[j]'hj ∉ attachments G {z : V | z ∈ fr.Q.drop 2} {z : V | z ∈ P} := by
    intro j hj hβj hatt
    exact hW₂none ⟨j, hj, hatt⟩
  exact suffix_path_contra G hG X Y P p₁ pₙ hopt hhead hlast F hmin a b halen ha0
    fr hNoF₂ (by simpa [β] using hoddSuffix)

omit [DecidableEq V] [Fintype V] in
/-- **18.6, claim (2)**: *"There do not exist `a, b` with `1 < a < b ≤ n` such that `p_a` is an
attachment of `F` and `p_b` is `Y`-complete."* -/
theorem claim2 [Finite V] (G : SimpleGraph V) (hG : InF7 G) (X Y : Set V)
    (P : List V) (p₁ pₙ : V) (hopt : OptimalPseudowheel G X Y P)
    (hhead : P.head? = some p₁) (hlast : P.getLast? = some pₙ)
    (F : Set V) (hmin : MinCounterexample G X Y P p₁ pₙ F) :
    ¬ ∃ (a b : ℕ) (ha : a < P.length) (hb : b < P.length),
        0 < a ∧ a < b ∧ (P[a]'ha) ∈ attachments G F {w : V | w ∈ P} ∧
        VertexComplete G (P[b]'hb) Y := by
  have := Fintype.ofFinite V
  classical
  rintro ⟨a, b, halen, hblen, ha0, hab, haatt, hbY⟩
  obtain ⟨fr, -⟩ := exists_frame G hG X Y P p₁ pₙ hopt hhead hlast F hmin
    a b halen hblen ha0 hab haatt hbY
  by_cases hW₂ex : ∃ j, ∃ hj : j < P.length,
      P[j]'hj ∈ attachments G {z : V | z ∈ fr.Q.drop 2} {z : V | z ∈ P}
  · rcases fr.hP₂ends with hzero | hlast₂
    · exact zero_nonempty_contra G hG X Y P p₁ pₙ hopt hhead hlast F hmin a b
        halen hblen ha0 hab hbY fr hzero hW₂ex
    · exact last_nonempty_contra G hG X Y P p₁ pₙ hopt hhead hlast F hmin a b
        halen hblen ha0 hab hbY fr hlast₂ hW₂ex
  · exact empty_F₂_contra G hG X Y P p₁ pₙ hopt hhead hlast F hmin a b halen
      hblen ha0 hab hbY fr hW₂ex


end PaperLib.PerfectGraph.ProofLemmas.Thm186Claim2

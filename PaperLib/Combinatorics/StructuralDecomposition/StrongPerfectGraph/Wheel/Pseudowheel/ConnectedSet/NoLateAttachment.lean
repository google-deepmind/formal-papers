/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Decomposition.Classes.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.Pseudowheel.ConnectedSet.MinimalCounterexample
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.InducedPathEnds
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathGlue
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.CompleteEdgeParity
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.Pseudowheel.CompleteEdgeCount
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.Pseudowheel.ConnectedSet.FrameCases
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.Pseudowheel.Construction
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.Pseudowheel.EdgeParity.Combined
import Mathlib.Tactic.TypeStar

/-!
# No attachment before a complete vertex

Let `G` be in `F₇`, and let `(X, Y, P)` be an optimal pseudowheel, where `P` runs from `p₁` to `pₙ`.
Let `F` be a smallest connected set off `X ∪ Y` and `P`, with no `Y`-complete vertex, that has no
covering subpath. This file shows that no attachment of `F` at a position `a > 0` is followed by a
`Y`-complete vertex at a later position.

## Main results

* `no_attachment_before_complete`: no such pair of positions

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section
namespace PaperLib.PerfectGraph
open PaperLib.SimpleGraph (IsBerge)
variable {V : Type*}

/-- If `P` has at least two vertices and its tail begins with `q₂`, then `P[1] = q₂`. -/
private theorem second_eq_of_tail_head? {W : Type*} {P : List W} {q₂ : W} (h1lt : 1 < P.length)
    (hq₂h : P.tail.head? = some q₂) : P[1]'h1lt = q₂ := by
  have h := hq₂h
  rw [List.head?_eq_getElem?,
    List.getElem?_eq_getElem (show 0 < P.tail.length by rw [List.length_tail]; omega)] at h
  simpa using h

/-- The tail of a path `Q` of length at least three is a path from `Q[1]` to `Q[Q.length - 1]`. -/
private theorem tail_isPathFrom {G : SimpleGraph V} {Q : List V} (hQl : IsPathList G Q)
    (hQlen3 : 3 ≤ Q.length) :
    IsPathFrom G Q.tail (Q[1]'(by omega)) (Q[Q.length - 1]'(by omega)) := by
  refine ⟨by simpa only [List.drop_one] using isPathList_drop hQl (show 1 < Q.length by omega),
    tail_head?_getElem (by omega), ?_⟩
  rw [List.getLast?_tail, ite_eq_right (by omega), List.getLast?_eq_getElem?,
    List.getElem?_eq_getElem (show Q.length - 1 < Q.length by omega)]

/-- Membership in `Q.tail` corresponds to indices `m ≥ 1` of `Q`. -/
private theorem mem_tail_iff {W : Type*} {Q : List W} (x : W) :
    x ∈ Q.tail ↔ ∃ (m : ℕ) (hm : m < Q.length), 1 ≤ m ∧ Q[m]'hm = x := by
  constructor
  · intro hx
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    have hm : i + 1 < Q.length := by simp only [List.length_tail] at hi; omega
    exact ⟨i + 1, hm, by omega, by simp⟩
  · rintro ⟨m, hm, hm1, rfl⟩
    have hi : m - 1 < Q.tail.length := by rw [List.length_tail]; omega
    have he : Q.tail[m - 1]'hi = Q[m]'hm := by
      simp only [List.getElem_tail]; exact getElem_eq_of_index_eq Q (by omega) (by omega) hm
    rw [← he]; exact List.getElem_mem hi

/-- When `Q.drop 2` has no attachments before `b`, the prefix `P[0..α]` glued to `Q.tail` is an
induced path from `P[0]` to `Q[Q.length - 1]`. -/
private theorem left_tail_path_isPathFrom {G : SimpleGraph V} {P Q : List V} {F : Set V}
    {α β b : ℕ} (hP : IsPathList G P) (hQl : IsPathList G Q) (hQlen3 : 3 ≤ Q.length)
    (htailF : ∀ z : V, z ∈ Q.tail ↔ z ∈ F) (hFP : ∀ z ∈ F, z ∉ P)
    (hαlt : α < P.length) (hαb : α < b) (hαf1 : G.Adj (P[α]'hαlt) (Q[1]'(by omega)))
    (hW₁range : ∀ (j : ℕ) (hj : j < P.length),
      P[j]'hj ∈ attachments G {z : V | z ∈ interior Q} {z : V | z ∈ P} → α ≤ j ∧ j ≤ β)
    (hAfter : ∀ (j : ℕ) (hj : j < P.length),
      P[j]'hj ∈ attachments G {z : V | z ∈ Q.drop 2} {z : V | z ∈ P} → b ≤ j) :
    IsPathFrom G ((P.drop 0).take (α - 0 + 1) ++ Q.tail)
      (P[0]'(by omega)) (Q[Q.length - 1]'(by omega)) := by
  have hnd : P.Nodup := hP.nodup
  have hLfrom := isPathFrom_slice' hP (Nat.zero_le α) hαlt
  have hmemL : ∀ x : V, x ∈ (P.drop 0).take (α - 0 + 1) ↔
      ∃ (i : ℕ) (hi : i < P.length), i ≤ α ∧ P[i]'hi = x := fun x => by
    rw [mem_slice_iff P (Nat.zero_le α) hαlt]
    exact ⟨fun ⟨i, hi, _, hiα, he⟩ => ⟨i, hi, hiα, he⟩,
      fun ⟨i, hi, hiα, he⟩ => ⟨i, hi, Nat.zero_le i, hiα, he⟩⟩
  refine glue_path hLfrom (tail_isPathFrom hQl hQlen3) ?_ ?_
  · intro x hx hxt
    obtain ⟨i, hi, -, rfl⟩ := (hmemL x).mp hx
    exact hFP _ ((htailF _).mp hxt) (List.getElem_mem hi)
  · intro x hx y hy
    obtain ⟨i, hi, hiα, rfl⟩ := (hmemL x).mp hx
    obtain ⟨m, hm, hm1, rfl⟩ := (mem_tail_iff y).mp hy
    constructor
    · intro hadj
      by_cases hmlast : m = Q.length - 1
      · have := hAfter i hi ⟨List.getElem_mem hi, Q[m]'hm,
          mem_drop_iff_exists_le_getElem.mpr ⟨m, hm, by omega, rfl⟩, hadj⟩
        omega
      · have hir := hW₁range i hi ⟨List.getElem_mem hi, Q[m]'hm,
          getElem_mem_interior hQl hm hm1 (by omega), hadj⟩
        have hiEq : i = α := by omega
        have hmEq : m = 1 := by
          by_contra hmne
          have := hAfter i hi ⟨List.getElem_mem hi, Q[m]'hm,
            mem_drop_iff_exists_le_getElem.mpr ⟨m, hm, by omega, rfl⟩, hadj⟩
          omega
        exact ⟨getElem_eq_of_index_eq P hiEq hi hαlt, getElem_eq_of_index_eq Q hmEq hm (by omega)⟩
    · rintro ⟨he1, he2⟩
      have hiEq : i = α := (List.Nodup.getElem_inj_iff hnd).mp he1
      have hmEq : m = 1 := (List.Nodup.getElem_inj_iff hQl.nodup).mp he2
      subst hiEq; subst hmEq; exact hαf1

/-- If `P[j]` with `1 < j ≤ α` is `Y`-complete, then replacing the tail of `P` after `α` by
`Q.tail` produces a pseudowheel with strictly fewer `Y`-complete vertices, contradicting
optimality of `P`. -/
private theorem false_of_left_tail_yComplete [Finite V] {G : SimpleGraph V} {X Y F : Set V}
    {P Q : List V} {p₁ pₙ : V} (hopt : OptimalPseudowheel G X Y P)
    (hhead : P.head? = some p₁) (hlast : P.getLast? = some pₙ)
    (hFP : ∀ z ∈ F, z ∉ P) (hFXY : ∀ z ∈ F, z ∉ X ∪ Y) (hFY : ∀ z ∈ F, ¬ VertexComplete G z Y)
    (hQlen3 : 3 ≤ Q.length) (htailF : ∀ z : V, z ∈ Q.tail ↔ z ∈ F)
    (hfkF : Q[Q.length - 1]'(by omega) ∈ F)
    (hfkX : VertexComplete G (Q[Q.length - 1]'(by omega)) X)
    (huniqueX : ∀ z ∈ F, VertexComplete G z X → z = Q[Q.length - 1]'(by omega))
    {α b j : ℕ} (hαlt : α < P.length) (hblen : b < P.length) (hαb : α < b)
    (hbY : VertexComplete G (P[b]'hblen) Y)
    (hP'from : IsPathFrom G ((P.drop 0).take (α - 0 + 1) ++ Q.tail) p₁
      (Q[Q.length - 1]'(by omega)))
    (hj : j < P.length) (hjα : j ≤ α) (hj0 : j ≠ 0) (hjY : VertexComplete G (P[j]'hj) Y) :
    False := by
  classical
  obtain ⟨⟨hXY, hXne, hYne, hXanti, hYanti, hcompl⟩, q₁, q₂, qₙ,
    ⟨hPfrom, hq₂h, hPXY, hPlen⟩, hXuniq0, hq₁Y, -, hq₂Y, -⟩ := hopt.1
  have hP : IsPathList G P := hPfrom.1
  have hnd : P.Nodup := hP.nodup
  have hq₁ : q₁ = p₁ := Option.some_injective _ (hPfrom.2.1.symm.trans hhead)
  have hqn : qₙ = pₙ := Option.some_injective _ (hPfrom.2.2.symm.trans hlast)
  have h0lt : 0 < P.length := by omega
  have hp0 : P[0]'h0lt = p₁ := getElem_zero_of_head? hhead h0lt
  have h1lt : 1 < P.length := by omega
  have hp1 : P[1]'h1lt = q₂ := second_eq_of_tail_head? h1lt hq₂h
  have hXuniq : ∀ v ∈ P, VertexComplete G v X ↔ (v = p₁ ∨ v = pₙ) := fun v hv => by
    rw [← hq₁, ← hqn]; exact hXuniq0 v hv
  have hp₁Y : VertexComplete G p₁ Y := hq₁ ▸ hq₁Y
  set P' : List V := (P.drop 0).take (α - 0 + 1) ++ Q.tail with hP'def
  have hP'l : IsPathList G P' := hP'from.1
  have hmemP' : ∀ x : V, x ∈ P' ↔
      ((∃ (i : ℕ) (hi : i < P.length), i ≤ α ∧ P[i]'hi = x) ∨ x ∈ Q.tail) := fun x => by
    rw [hP'def, List.mem_append, mem_slice_iff P (Nat.zero_le α) hαlt]
    exact ⟨fun h => h.elim (fun ⟨i, hi, _, hiα, he⟩ => Or.inl ⟨i, hi, hiα, he⟩) Or.inr,
      fun h => h.elim (fun ⟨i, hi, hiα, he⟩ => Or.inl ⟨i, hi, Nat.zero_le i, hiα, he⟩) Or.inr⟩
  have hj1 : j ≠ 1 := by rintro rfl; exact hq₂Y (hp1 ▸ hjY)
  have hP'len : P'.length = α + 1 + (Q.length - 1) := by
    rw [hP'def, List.length_append, length_slice P (Nat.zero_le α) hαlt, List.length_tail]; omega
  have hP'5 : 5 ≤ P'.length := by omega
  have hP'1lt : 1 < P'.length := by omega
  set p₂' : V := P'[1]'hP'1lt with hp₂'def
  have hp₂'Y : ¬ VertexComplete G p₂' Y := by
    intro hpY
    rcases (hmemP' _).mp (hp₂'def ▸ List.getElem_mem hP'1lt) with ⟨i, hi, -, hieq⟩ | htail
    · have hP'0 : P'[0]'(by omega) = p₁ := getElem_zero_of_head? hP'from.2.1 (by omega)
      have hadj0 : G.Adj p₁ p₂' := by
        rw [← hP'0, hp₂'def]; exact path_adj_succ hP'l (by omega : 0 + 1 < P'.length)
      have hiIdx := (hP.adj_iff h0lt hi).mp (by rw [hp0, hieq]; exact hadj0)
      have hiEq : i = 1 := by omega
      subst hiEq; exact hq₂Y (by rw [← hp1, hieq]; exact hpY)
    · exact hFY _ ((htailF _).mp htail) hpY
  have hout : ∀ v ∈ P', v ∉ X ∧ v ∉ Y := fun v hv => by
    rcases (hmemP' v).mp hv with ⟨i, hi, -, rfl⟩ | htail
    · exact hPXY _ (List.getElem_mem hi)
    · exact ⟨fun hx => hFXY _ ((htailF _).mp htail) (Set.mem_union_left _ hx),
        fun hy => hFXY _ ((htailF _).mp htail) (Set.mem_union_right _ hy)⟩
  have hXc : ∀ v ∈ P', VertexComplete G v X ↔ (v = p₁ ∨ v = Q[Q.length - 1]'(by omega)) := by
    intro v hv
    rcases (hmemP' v).mp hv with ⟨i, hi, hiα, rfl⟩ | htail
    · refine ⟨fun hvX => ?_, ?_⟩
      · rcases (hXuniq _ (List.getElem_mem hi)).mp hvX with he | he
        · exact Or.inl he
        · exfalso
          have hpN : P[P.length - 1]'(by omega) = pₙ := getElem_last_of_getLast? hlast (by omega)
          rw [← hpN] at he; have := (List.Nodup.getElem_inj_iff hnd).mp he; omega
      · rintro (he | he)
        · exact (hXuniq _ (List.getElem_mem hi)).mpr (Or.inl he)
        · exact absurd (he ▸ List.getElem_mem hi) (hFP _ hfkF)
    · refine ⟨fun hvX => Or.inr (huniqueX v ((htailF _).mp htail) hvX), ?_⟩
      rintro (rfl | rfl)
      · exact absurd (List.mem_of_mem_head? hhead) (hFP _ ((htailF _).mp htail))
      · exact hfkX
  have hjne : P[j]'hj ≠ p₁ := by
    rw [← hp0]; exact fun he => hj0 ((List.Nodup.getElem_inj_iff hnd).mp he)
  have hpw : IsPseudowheel G X Y P' := isPseudowheel_mk hXY hXne hYne hXanti hYanti hcompl
    hP'from (tail_head?_getElem hP'1lt) hout hP'5 hXc hp₁Y
    ⟨P[j]'hj, (hmemP' _).mpr (Or.inl ⟨j, hj, hjα, rfl⟩), hjne, hjY⟩ hp₂'Y (hFY _ hfkF)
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
    · have := (List.Nodup.getElem_inj_iff hnd).mp hieq; omega
    · exact hFP _ ((htailF _).mp htail) (List.getElem_mem hblen)
  exact hopt.2.1 ⟨X, Y, P', hpw, Set.ncard_lt_ncard
    ((Set.ssubset_iff_of_subset hsubset).mpr
      ⟨P[b]'hblen, ⟨List.getElem_mem hblen, hbY⟩, hbnot⟩)
    (Set.toFinite _)⟩

/-- When `Q.drop 2` has no attachments before `b`, `Q[1]` is adjacent to `P[α]` and no vertex of
`P` at positions `1..α` is `Y`-complete. -/
private theorem left_clear [Finite V] (G : SimpleGraph V) (X Y : Set V) (P : List V) (p₁ pₙ : V)
    (hopt : OptimalPseudowheel G X Y P) (hhead : P.head? = some p₁)
    (hlast : P.getLast? = some pₙ) (F : Set V)
    (hmin : IsMinimalUncoveredSet G X Y P p₁ pₙ F)
    (a b : ℕ) (halen : a < P.length) (hblen : b < P.length)
    (hab : a < b) (hbY : VertexComplete G (P[b]'hblen) Y)
    (fr : AttachmentFrame G X Y P F a b halen)
    (hF₂after : ∀ (j : ℕ) (hj : j < P.length),
      P[j]'hj ∈ attachments G {z : V | z ∈ fr.Q.drop 2} {z : V | z ∈ P} → b ≤ j) :
    G.Adj (P[fr.α]'fr.α_lt_length) (fr.Q[1]'(by have := fr.three_le_length; omega)) ∧
      ∀ (j : ℕ) (hj : j < P.length), 0 < j → j ≤ fr.α →
        ¬ VertexComplete G (P[j]'hj) Y := by
  classical
  revert hF₂after
  rcases fr with ⟨Q, hQl, hQlen3, hQfrom, htailF, hFmem, hfkX, huniqueX,
    α, β, a₂, b₂, hαlt, hβlt, ha₂lt, hb₂lt, hαa, haβ, hβb,
    hαatt, hβatt, hW₁range, hαβnoY, hP₂noY, hP₂ends, hW₂range⟩
  intro hAfter
  have hAfter' : ∀ (j : ℕ) (hj : j < P.length),
      P[j]'hj ∈ attachments G {z : V | z ∈ Q.drop 2} {z : V | z ∈ P} → b ≤ j := by
    simpa using hAfter
  obtain ⟨-, _, _, _, ⟨hPfrom, -, -, hPlen⟩, -, -, -, -, -⟩ := hopt.1
  have hP : IsPathList G P := hPfrom.1
  have h0lt : 0 < P.length := by omega
  have hp0 : P[0]'h0lt = p₁ := getElem_zero_of_head? hhead h0lt
  have ⟨⟨hFout, _, hFY⟩, _, _⟩ := hmin
  have hFP : ∀ z ∈ F, z ∉ P := fun z hz => (hFout z hz).2
  have hFXY : ∀ z ∈ F, z ∉ X ∪ Y := fun z hz => (hFout z hz).1
  have hfkF : Q[Q.length - 1]'(by omega) ∈ F :=
    (hFmem _).mpr ⟨Q.length - 1, by omega, by omega, rfl⟩
  have hαf1 : G.Adj (P[α]'hαlt) (Q[1]'(by omega)) := by
    obtain ⟨-, z, hzF₁, hαz⟩ := hαatt
    obtain ⟨m, hm, hm1, -, he⟩ := exists_getElem_of_mem_interior hQl hzF₁
    have hmEq : m = 1 := by
      by_contra hne
      have := hAfter' α hαlt ⟨List.getElem_mem hαlt, Q[m]'hm,
        mem_drop_iff_exists_le_getElem.mpr ⟨m, hm, by omega, rfl⟩, he ▸ hαz⟩
      omega
    exact ((getElem_eq_of_index_eq Q hmEq.symm (by omega) hm).trans he) ▸ hαz
  have hP'from : IsPathFrom G ((P.drop 0).take (α - 0 + 1) ++ Q.tail) p₁
      (Q[Q.length - 1]'(by omega)) := by
    rw [← hp0]
    exact left_tail_path_isPathFrom hP hQl hQlen3 htailF hFP hαlt (by omega) hαf1 hW₁range hAfter'
  exact ⟨hαf1, fun j hj hj0 hjα hjY =>
    false_of_left_tail_yComplete hopt hhead hlast hFP hFXY hFY hQlen3 htailF hfkF hfkX huniqueX
      hαlt hblen (by omega) hbY hP'from hj hjα (by omega) hjY⟩

/-- Gluing `Q.tail` to the reversed slice `P[β..γ]` gives a hole whose `Y`-complete edges coincide
with those of `P`, contradicting the odd-edge count in a Berge graph. -/
private theorem last_nonempty_hole_absurd [Finite V] {G : SimpleGraph V} (hBerge : IsBerge G)
    {X Y : Set V} {P Q : List V} {F : Set V} {α β γ : ℕ}
    (hYanti : AnticonnectedSet G Y) (hP : IsPathList G P)
    (h1lt : 1 < P.length) (hP1Y : ¬ VertexComplete G (P[1]'h1lt) Y) (hPY : ∀ z ∈ P, z ∉ Y)
    (hQl : IsPathList G Q) (hQlen3 : 3 ≤ Q.length)
    (htailF : ∀ z : V, z ∈ Q.tail ↔ z ∈ F) (hFP : ∀ z ∈ F, z ∉ P)
    (hFXY : ∀ z ∈ F, z ∉ X ∪ Y) (hFY : ∀ z ∈ F, ¬ VertexComplete G z Y)
    (hβlt : β < P.length) (hγlt : γ < P.length) (hβγ : β < γ)
    (hW₁range : ∀ (j : ℕ) (hj : j < P.length),
      P[j]'hj ∈ attachments G {z : V | z ∈ interior Q} {z : V | z ∈ P} → α ≤ j ∧ j ≤ β)
    (hγmin : ∀ (j : ℕ) (hj : j < P.length), j < γ →
      P[j]'hj ∉ attachments G {z : V | z ∈ Q.drop 2} {z : V | z ∈ P})
    (hβf1 : G.Adj (P[β]'hβlt) (Q[1]'(by omega)))
    (hγfk : G.Adj (P[γ]'hγlt) (Q[Q.length - 1]'(by omega)))
    (hYloc : ∀ (j : ℕ) (hj : j < P.length),
      VertexComplete G (P[j]'hj) Y → j = 0 ∨ (β ≤ j ∧ j ≤ γ))
    (hoddP : Odd (yEdges G Y P).ncard) (h3P : 3 ≤ (yEdges G Y P).ncard) : False := by
  have hnd : P.Nodup := hP.nodup
  have hf1F₁ : Q[1]'(by omega) ∈ {z : V | z ∈ interior Q} :=
    getElem_mem_interior hQl (by omega) (by omega) (by omega)
  have hfkF₂ : Q[Q.length - 1]'(by omega) ∈ {z : V | z ∈ Q.drop 2} :=
    mem_drop_iff_exists_le_getElem.mpr ⟨Q.length - 1, by omega, by omega, rfl⟩
  set S : List V := (P.drop β).take (γ - β + 1) with hSdef
  have hSrev : IsPathFrom G S.reverse (P[γ]'hγlt) (P[β]'hβlt) :=
    isPathFrom_reverse (isPathFrom_slice hP hβγ hγlt)
  have hmemS : ∀ x : V, x ∈ S.reverse ↔
      ∃ (j : ℕ) (hj : j < P.length), β ≤ j ∧ j ≤ γ ∧ P[j]'hj = x := fun x => by
    rw [List.mem_reverse, hSdef, mem_slice_iff P (le_of_lt hβγ) hγlt]
  have hHole : IsHoleList G (Q.tail ++ S.reverse) := by
    refine glue_hole (tail_isPathFrom hQl hQlen3) hSrev ?_ ?_ ?_
    · intro x hx hxs
      obtain ⟨j, hj, -, -, rfl⟩ := (hmemS x).mp hxs
      exact hFP _ ((htailF _).mp hx) (List.getElem_mem hj)
    · intro x hx y hy
      obtain ⟨m, hm, hm1, rfl⟩ := (mem_tail_iff x).mp hx
      obtain ⟨j, hj, hβj, hjγ, rfl⟩ := (hmemS y).mp hy
      constructor
      · intro hadj
        rcases eq_or_lt_of_le hm1 with hmone | hmgt
        · subst hmone
          have hjle := (hW₁range j hj ⟨List.getElem_mem hj, _, hf1F₁, hadj.symm⟩).2
          have hjeq : j = β := by omega
          subst hjeq; exact Or.inr ⟨rfl, rfl⟩
        · by_cases hmlast : m = Q.length - 1
          · subst hmlast
            have hjge : γ ≤ j := by
              by_contra hlt
              exact hγmin j hj (by omega) ⟨List.getElem_mem hj, _, hfkF₂, hadj.symm⟩
            have hjeq : j = γ := by omega
            subst hjeq; exact Or.inl ⟨rfl, rfl⟩
          · have hjle := (hW₁range j hj ⟨List.getElem_mem hj, _,
              getElem_mem_interior hQl hm hm1 (by omega), hadj.symm⟩).2
            exact (hγmin j hj (by omega) ⟨List.getElem_mem hj, _,
              mem_drop_iff_exists_le_getElem.mpr ⟨m, hm, by omega, rfl⟩, hadj.symm⟩).elim
      · rintro (⟨hm', hj'⟩ | ⟨hm', hj'⟩)
        · have hmEq : m = Q.length - 1 := (List.Nodup.getElem_inj_iff hQl.nodup).mp hm'
          have hjEq : j = γ := (List.Nodup.getElem_inj_iff hnd).mp hj'
          subst hmEq; subst hjEq; exact hγfk.symm
        · have hmEq : m = 1 := (List.Nodup.getElem_inj_iff hQl.nodup).mp hm'
          have hjEq : j = β := (List.Nodup.getElem_inj_iff hnd).mp hj'
          subst hmEq; subst hjEq; exact hβf1.symm
    · rw [List.length_tail, List.length_reverse, hSdef, length_slice P (le_of_lt hβγ) hγlt]; omega
  have hHY : ∀ w ∈ Q.tail ++ S.reverse, w ∉ Y := fun w hw => by
    rcases List.mem_append.mp hw with hw | hw
    · exact fun h => hFXY _ ((htailF _).mp hw) (Set.mem_union_right _ h)
    · obtain ⟨j, hj, -, -, rfl⟩ := (hmemS w).mp hw
      exact hPY _ (List.getElem_mem hj)
  have hyeq : yEdges G Y (Q.tail ++ S.reverse) = yEdges G Y P := by
    have hto : ∀ w ∈ Q.tail ++ S.reverse, VertexComplete G w Y → w ∈ P := fun w hw hwY => by
      rcases List.mem_append.mp hw with hw | hw
      · exact absurd hwY (hFY _ ((htailF _).mp hw))
      · obtain ⟨j, hj, -, -, rfl⟩ := (hmemS w).mp hw; exact List.getElem_mem hj
    have hfrom : ∀ (i : ℕ) (hi : i < P.length), VertexComplete G (P[i]'hi) Y →
        ∀ (j : ℕ) (hj : j < P.length), G.Adj (P[i]'hi) (P[j]'hj) →
          VertexComplete G (P[j]'hj) Y → P[i]'hi ∈ Q.tail ++ S.reverse := by
      intro i hi hiY j hj hij hjY
      rcases hYloc i hi hiY with hi0 | hir
      · subst hi0
        have hidx := (hP.adj_iff hi hj).mp hij
        have hj1 : j = 1 := by omega
        subst hj1; exact absurd hjY hP1Y
      · exact List.mem_append_right _ ((hmemS _).mpr ⟨i, hi, hir.1, hir.2, rfl⟩)
    ext e
    constructor
    · rintro ⟨u, hu, v, hv, rfl, huv, huY, hvY⟩
      exact ⟨u, hto u hu huY, v, hto v hv hvY, rfl, huv, huY, hvY⟩
    · rintro ⟨u, hu, v, hv, rfl, huv, huY, hvY⟩
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hu
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hv
      exact ⟨_, hfrom i hi huY j hj huv hvY, _, hfrom j hj hvY i hi huv.symm huY,
        rfl, huv, huY, hvY⟩
  exact false_of_odd_three_le_yEdges_ncard hBerge hYanti hHole hHY
    (by rw [hyeq]; exact hoddP) (by rw [hyeq]; exact h3P)

/-- From the attachment bounds `β ≤ γ` and `Y`-complete localization `j = 0 ∨ β ≤ j ≤ γ`, we
obtain strict separation `β < γ` and the end edges `P[β] - Q[1]` and `P[γ] - Q[last]`. -/
private theorem last_nonempty_endpoints {G : SimpleGraph V} {Y F : Set V} {P Q : List V}
    {α β γ : ℕ} (hP : IsPathList G P) (hQl : IsPathList G Q) (hQlen3 : 3 ≤ Q.length)
    (htailF : ∀ z : V, z ∈ Q.tail ↔ z ∈ F)
    (hFmem : ∀ z : V, z ∈ F ↔ ∃ (i : ℕ) (hi : i < Q.length), 1 ≤ i ∧ Q[i]'hi = z)
    (hβlt : β < P.length) (hγlt : γ < P.length) (hβγle : β ≤ γ)
    (h1lt : 1 < P.length) (hP1Y : ¬ VertexComplete G (P[1]'h1lt) Y)
    (hβatt : P[β]'hβlt ∈ attachments G {z : V | z ∈ interior Q} {z : V | z ∈ P})
    (hγatt : P[γ]'hγlt ∈ attachments G {z : V | z ∈ Q.drop 2} {z : V | z ∈ P})
    (hW₁range : ∀ (j : ℕ) (hj : j < P.length),
      P[j]'hj ∈ attachments G {z : V | z ∈ interior Q} {z : V | z ∈ P} → α ≤ j ∧ j ≤ β)
    (hγmin : ∀ (j : ℕ) (hj : j < P.length), j < γ →
      P[j]'hj ∉ attachments G {z : V | z ∈ Q.drop 2} {z : V | z ∈ P})
    (hYloc : ∀ (j : ℕ) (hj : j < P.length),
      VertexComplete G (P[j]'hj) Y → j = 0 ∨ (β ≤ j ∧ j ≤ γ))
    (h3P : 3 ≤ (yEdges G Y P).ncard) :
    β < γ ∧ G.Adj (P[β]'hβlt) (Q[1]'(by omega)) ∧
      G.Adj (P[γ]'hγlt) (Q[Q.length - 1]'(by omega)) := by
  have hF₂sub : ∀ z : V, z ∈ Q.drop 2 → z ∈ F := fun z hz => by
    have he : Q.drop 2 = Q.tail.tail := by cases Q with | nil => rfl | cons _ l => cases l <;> rfl
    exact (htailF z).mp (List.mem_of_mem_tail (he ▸ hz))
  have hf1notF₂ : Q[1]'(by omega) ∉ {z : V | z ∈ Q.drop 2} := fun hz => by
    obtain ⟨m, hm, hm2, heq⟩ := mem_drop_iff_exists_le_getElem.mp hz
    have := (List.Nodup.getElem_inj_iff hQl.nodup).mp heq; omega
  have hβγ : β < γ := by
    rcases eq_or_lt_of_le hβγle with heq | hlt
    · exfalso
      have hempty : yEdges G Y P = ∅ := by
        ext e; simp only [Set.mem_empty_iff_false, iff_false]
        rintro ⟨u, hu, v, hv, rfl, huv, huY, hvY⟩
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hu
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hv
        have hiLoc := hYloc i hi huY
        have hjLoc := hYloc j hj hvY
        have hadjIdx := (hP.adj_iff hi hj).mp huv
        have hi1 : i ≠ 1 := fun h => hP1Y (getElem_eq_of_index_eq P h hi h1lt ▸ huY)
        have hj1 : j ≠ 1 := fun h => hP1Y (getElem_eq_of_index_eq P h hj h1lt ▸ hvY)
        rcases hiLoc with hiLoc | hiLoc <;> rcases hjLoc with hjLoc | hjLoc <;> omega
      rw [hempty, Set.ncard_empty] at h3P; omega
    · exact hlt
  have hβf1 : G.Adj (P[β]'hβlt) (Q[1]'(by omega)) := by
    obtain ⟨-, z, hzF₁, hβz⟩ := hβatt
    obtain ⟨m, hm, hm1, -, he⟩ := exists_getElem_of_mem_interior hQl hzF₁
    have hmEq : m = 1 := by
      by_contra hne
      exact hγmin β hβlt hβγ ⟨List.getElem_mem hβlt, Q[m]'hm,
        mem_drop_iff_exists_le_getElem.mpr ⟨m, hm, by omega, rfl⟩, he ▸ hβz⟩
    exact ((getElem_eq_of_index_eq Q hmEq.symm (by omega) hm).trans he) ▸ hβz
  have hγfk : G.Adj (P[γ]'hγlt) (Q[Q.length - 1]'(by omega)) := by
    obtain ⟨-, z, hzF₂, hγz⟩ := hγatt
    obtain ⟨m, hm, hm1, he⟩ := (hFmem z).mp (hF₂sub z hzF₂)
    have hm2 : 2 ≤ m := by
      by_contra hlt
      have hmEq : m = 1 := by omega
      subst hmEq; exact hf1notF₂ (he ▸ hzF₂)
    have hmEq : m = Q.length - 1 := by
      by_contra hne
      have := hW₁range γ hγlt ⟨List.getElem_mem hγlt, Q[m]'hm,
        getElem_mem_interior hQl hm (by omega) (by omega), he ▸ hγz⟩
      omega
    exact (he.symm.trans (getElem_eq_of_index_eq Q hmEq hm (by omega))) ▸ hγz
  exact ⟨hβγ, hβf1, hγfk⟩

/-- Rules out the case where the second covering subpath reaches `pₙ` and `Q.drop 2` has an
attachment on `P`. -/
private theorem last_nonempty_contra [Finite V] (G : SimpleGraph V) (hG : InF7 G) (X Y : Set V)
    (P : List V) (p₁ pₙ : V) (hopt : OptimalPseudowheel G X Y P)
    (hhead : P.head? = some p₁) (hlast : P.getLast? = some pₙ)
    (F : Set V) (hmin : IsMinimalUncoveredSet G X Y P p₁ pₙ F)
    (a b : ℕ) (halen : a < P.length) (hblen : b < P.length)
    (hab : a < b) (hbY : VertexComplete G (P[b]'hblen) Y)
    (fr : AttachmentFrame G X Y P F a b halen) (hlast₂ : fr.b₂ = P.length - 1)
    (hW₂ex : ∃ j, ∃ hj : j < P.length,
      P[j]'hj ∈ attachments G {z : V | z ∈ fr.Q.drop 2} {z : V | z ∈ P}) : False := by
  classical
  obtain ⟨⟨-, -, -, -, hYanti, -⟩, _, q₂, qₙ,
    ⟨hPfrom, hq₂h, hPXY, hPlen⟩, -, -, -, hq₂Y, hqₙY⟩ := hopt.1
  have hP : IsPathList G P := hPfrom.1
  have ⟨⟨⟨⟨⟨hBerge, _⟩, _⟩, _⟩, _⟩, _⟩ := hG
  have hqn : qₙ = pₙ := Option.some_injective _ (hPfrom.2.2.symm.trans hlast)
  have hpₙY : ¬ VertexComplete G pₙ Y := hqn ▸ hqₙY
  have hnlt : P.length - 1 < P.length := by omega
  have h1lt : 1 < P.length := by omega
  have hpn : P[P.length - 1]'hnlt = pₙ := getElem_last_of_getLast? hlast (by omega)
  have hp1 : P[1]'h1lt = q₂ := second_eq_of_tail_head? h1lt hq₂h
  have ⟨⟨hFout, _, hFY⟩, _, _⟩ := hmin
  have hFP : ∀ z ∈ F, z ∉ P := fun z hz => (hFout z hz).2
  have hFXY : ∀ z ∈ F, z ∉ X ∪ Y := fun z hz => (hFout z hz).1
  have hPY : ∀ z ∈ P, z ∉ Y := fun z hz => (hPXY z hz).2
  have hblast : b < P.length - 1 := by
    by_contra h; exact hpₙY (hpn ▸ (getElem_eq_of_index_eq P (by omega) hblen hnlt ▸ hbY))
  have hba₂ : b ≤ fr.a₂ := by
    by_contra hlt
    exact fr.not_vertexComplete_of_a₂_lt_of_lt_b₂ b hblen (by omega) (by omega) hbY
  have hF₂after : ∀ (j : ℕ) (hj : j < P.length),
      P[j]'hj ∈ attachments G {z : V | z ∈ fr.Q.drop 2} {z : V | z ∈ P} → b ≤ j :=
    fun j hj hatt => by have := fr.a₂_le_and_le_b₂_of_mem_attachments j hj hatt; omega
  obtain ⟨-, hleftY⟩ := left_clear G X Y P p₁ pₙ hopt hhead hlast F hmin
    a b halen hblen hab hbY fr hF₂after
  obtain ⟨hγlt, hγatt⟩ := Nat.find_spec hW₂ex
  let γ : ℕ := Nat.find hW₂ex
  have hγmin : ∀ (j : ℕ) (hj : j < P.length), j < γ →
      P[j]'hj ∉ attachments G {z : V | z ∈ fr.Q.drop 2} {z : V | z ∈ P} := fun j hj hjγ hatt =>
    Nat.find_min hW₂ex hjγ ⟨hj, hatt⟩
  have ha₂γ : fr.a₂ ≤ γ := (fr.a₂_le_and_le_b₂_of_mem_attachments γ hγlt hγatt).1
  have hYloc : ∀ (j : ℕ) (hj : j < P.length),
      VertexComplete G (P[j]'hj) Y → j = 0 ∨ (fr.β ≤ j ∧ j ≤ γ) := by
    intro j hj hjY
    by_cases hj0 : j = 0
    · exact Or.inl hj0
    right
    refine ⟨?_, ?_⟩
    · by_contra hlt
      rcases le_or_gt j fr.α with hjα | hαj
      · exact absurd hjY (hleftY j hj (by omega) hjα)
      · exact absurd hjY (fr.not_vertexComplete_of_α_lt_of_lt_β j hj hαj (by omega))
    · by_contra hlt
      have hjlast : j < P.length - 1 := by
        by_contra hn; exact hpₙY (hpn ▸ (getElem_eq_of_index_eq P (by omega) hj hnlt ▸ hjY))
      exact fr.not_vertexComplete_of_a₂_lt_of_lt_b₂ j hj (by omega) (by omega) hjY
  have hoddE := odd_completeEdges_of_pseudowheel G hG X Y P hopt.1
  have hoddP : Odd (yEdges G Y P).ncard := hoddE.1.1
  have h3P : 3 ≤ (yEdges G Y P).ncard := hoddE.1.2
  obtain ⟨hβγ, hβf1, hγfk⟩ := last_nonempty_endpoints hP fr.isPathList fr.three_le_length
    fr.mem_tail_iff fr.mem_F_iff fr.β_lt_length hγlt (by have := fr.β_le_b; omega) h1lt
    (hp1 ▸ hq₂Y) fr.getElem_β_mem_attachments hγatt fr.α_le_and_le_β_of_mem_attachments hγmin
    hYloc h3P
  exact last_nonempty_hole_absurd hBerge hYanti hP h1lt (hp1 ▸ hq₂Y) hPY fr.isPathList
    fr.three_le_length fr.mem_tail_iff hFP hFXY hFY fr.β_lt_length hγlt hβγ
    fr.α_le_and_le_β_of_mem_attachments hγmin hβf1 hγfk hYloc hoddP h3P

/-- When `Q.drop 2` has no attachments at or after `β`, gluing `Q.tail.reverse` to `P.drop β`
gives an induced path from `Q[Q.length - 1]` to `pₙ`. -/
private theorem suffix_glued_path_isPathFrom {G : SimpleGraph V} {P Q : List V} {pₙ : V}
    {F : Set V} {α β : ℕ} (hP : IsPathList G P) (hlast : P.getLast? = some pₙ)
    (hQl : IsPathList G Q) (hQlen3 : 3 ≤ Q.length)
    (htailF : ∀ z : V, z ∈ Q.tail ↔ z ∈ F) (hFP : ∀ z ∈ F, z ∉ P)
    (hβlt : β < P.length) (hβf1 : G.Adj (P[β]'hβlt) (Q[1]'(by omega)))
    (hW₁range : ∀ (j : ℕ) (hj : j < P.length),
      P[j]'hj ∈ attachments G {z : V | z ∈ interior Q} {z : V | z ∈ P} → α ≤ j ∧ j ≤ β)
    (hNoF₂ : ∀ (j : ℕ) (hj : j < P.length), β ≤ j →
      P[j]'hj ∉ attachments G {z : V | z ∈ Q.drop 2} {z : V | z ∈ P}) :
    IsPathFrom G (Q.tail.reverse ++ P.drop β) (Q[Q.length - 1]'(by omega)) pₙ := by
  have hnd : P.Nodup := hP.nodup
  have hf1F₁ : Q[1]'(by omega) ∈ {z : V | z ∈ interior Q} :=
    getElem_mem_interior hQl (by omega) (by omega) (by omega)
  have hDropFrom : IsPathFrom G (P.drop β) (P[β]'hβlt) pₙ := by
    refine ⟨isPathList_drop hP hβlt, ?_, ?_⟩
    · rw [List.head?_drop, List.getElem?_eq_getElem hβlt]
    · rw [List.getLast?_drop, ite_eq_right (by omega)]; exact hlast
  refine glue_path (isPathFrom_reverse (tail_isPathFrom hQl hQlen3)) hDropFrom ?_ ?_
  · intro x hx hxp
    obtain ⟨j, hj, -, rfl⟩ := mem_drop_iff_exists_le_getElem.mp hxp
    exact hFP _ ((htailF _).mp (List.mem_reverse.mp hx)) (List.getElem_mem hj)
  · intro x hx y hy
    obtain ⟨m, hm, hm1, rfl⟩ := (mem_tail_iff x).mp (List.mem_reverse.mp hx)
    obtain ⟨j, hj, hβj, rfl⟩ := mem_drop_iff_exists_le_getElem.mp hy
    constructor
    · intro hadj
      rcases eq_or_lt_of_le hm1 with hmone | hmgt
      · subst hmone
        have hjle := (hW₁range j hj ⟨List.getElem_mem hj, _, hf1F₁, hadj.symm⟩).2
        have hjeq : j = β := by omega
        subst hjeq; exact ⟨rfl, rfl⟩
      · exact (hNoF₂ j hj hβj ⟨List.getElem_mem hj, _,
          mem_drop_iff_exists_le_getElem.mpr ⟨m, hm, by omega, rfl⟩, hadj.symm⟩).elim
    · rintro ⟨hm', hj'⟩
      have hmEq : m = 1 := (List.Nodup.getElem_inj_iff hQl.nodup).mp hm'
      have hjEq : j = β := (List.Nodup.getElem_inj_iff hnd).mp hj'
      subst hmEq; subst hjEq; exact hβf1.symm

/-- On `R = Q.tail.reverse ++ P.drop β`, vertices avoid `X ∪ Y`, only the ends are `X`-complete,
and `yEdges G Y R = yEdges G Y (P.drop β)`. -/
private theorem suffix_glued_path_complete_props {G : SimpleGraph V} {X Y F : Set V}
    {P Q : List V} {p₁ pₙ : V} {β : ℕ}
    (hP : IsPathList G P) (hPXY : ∀ v ∈ P, v ∉ X ∧ v ∉ Y)
    (hhead : P.head? = some p₁) (hlast : P.getLast? = some pₙ)
    (hXuniq : ∀ v ∈ P, VertexComplete G v X ↔ (v = p₁ ∨ v = pₙ))
    (hQlen3 : 3 ≤ Q.length) (htailF : ∀ z : V, z ∈ Q.tail ↔ z ∈ F)
    (hFP : ∀ z ∈ F, z ∉ P) (hFXY : ∀ z ∈ F, z ∉ X ∪ Y) (hFY : ∀ z ∈ F, ¬ VertexComplete G z Y)
    (hfkF : Q[Q.length - 1]'(by omega) ∈ F)
    (hfkX : VertexComplete G (Q[Q.length - 1]'(by omega)) X)
    (huniqueX : ∀ z ∈ F, VertexComplete G z X → z = Q[Q.length - 1]'(by omega))
    (hβpos : 0 < β) (hβlt : β < P.length) :
    let R : List V := Q.tail.reverse ++ P.drop β
    (∀ w ∈ R, w ∉ X ∪ Y) ∧
    (∀ w ∈ R, VertexComplete G w X ↔ (w = Q[Q.length - 1]'(by omega) ∨ w = pₙ)) ∧
    yEdges G Y R = yEdges G Y (P.drop β) := by
  intro R
  have hnd : P.Nodup := hP.nodup
  have h0lt : 0 < P.length := by omega
  have hnlt : P.length - 1 < P.length := by omega
  have hpn : P[P.length - 1]'hnlt = pₙ := getElem_last_of_getLast? hlast h0lt
  refine ⟨fun w hw => ?_, fun w hw => ?_, ?_⟩
  · rcases List.mem_append.mp hw with hw | hw
    · exact hFXY w ((htailF _).mp (List.mem_reverse.mp hw))
    · obtain ⟨j, hj, -, rfl⟩ := mem_drop_iff_exists_le_getElem.mp hw
      rintro (hx | hy)
      · exact (hPXY _ (List.getElem_mem hj)).1 hx
      · exact (hPXY _ (List.getElem_mem hj)).2 hy
  · rcases List.mem_append.mp hw with hw | hw
    · have hwF : w ∈ F := (htailF _).mp (List.mem_reverse.mp hw)
      refine ⟨fun hwX => Or.inl (huniqueX w hwF hwX), ?_⟩
      rintro (rfl | rfl)
      · exact hfkX
      · exact absurd (hpn ▸ List.getElem_mem hnlt) (hFP _ hwF)
    · obtain ⟨j, hj, hβj, rfl⟩ := mem_drop_iff_exists_le_getElem.mp hw
      refine ⟨fun hwX => ?_, ?_⟩
      · rcases (hXuniq _ (List.getElem_mem hj)).mp hwX with he | he
        · rw [← getElem_zero_of_head? hhead h0lt] at he
          have := (List.Nodup.getElem_inj_iff hnd).mp he; omega
        · exact Or.inr he
      · rintro (he | he)
        · exact absurd (he ▸ List.getElem_mem hj) (hFP _ hfkF)
        · exact (hXuniq _ (List.getElem_mem hj)).mpr (Or.inr he)
  · have hto : ∀ w ∈ R, VertexComplete G w Y → w ∈ P.drop β := fun w hw hwY => by
      rcases List.mem_append.mp hw with hw | hw
      · exact absurd hwY (hFY _ ((htailF _).mp (List.mem_reverse.mp hw)))
      · exact hw
    ext e
    constructor
    · rintro ⟨u, hu, v, hv, rfl, huv, huY, hvY⟩
      exact ⟨u, hto u hu huY, v, hto v hv hvY, rfl, huv, huY, hvY⟩
    · rintro ⟨u, hu, v, hv, rfl, huv, huY, hvY⟩
      exact ⟨u, List.mem_append_right _ hu, v, List.mem_append_right _ hv,
        rfl, huv, huY, hvY⟩

/-- Rules out having an odd number of `Y`-complete edges in `P.drop β` when `Q.drop 2` has no
attachments at or after `β`, by gluing `Q.tail.reverse` to `P.drop β` and applying complete-edge
parity. -/
private theorem suffix_path_contra [Finite V] (G : SimpleGraph V) (hG : InF7 G) (X Y : Set V)
    (P : List V) (p₁ pₙ : V) (hopt : OptimalPseudowheel G X Y P)
    (hhead : P.head? = some p₁) (hlast : P.getLast? = some pₙ)
    (F : Set V) (hmin : IsMinimalUncoveredSet G X Y P p₁ pₙ F)
    (a b : ℕ) (halen : a < P.length) (ha0 : 0 < a)
    (fr : AttachmentFrame G X Y P F a b halen)
    (hNoF₂ : ∀ (j : ℕ) (hj : j < P.length), fr.β ≤ j →
      P[j]'hj ∉ attachments G {z : V | z ∈ fr.Q.drop 2} {z : V | z ∈ P})
    (hoddSuffix : Odd (yEdges G Y (P.drop fr.β)).ncard) : False := by
  classical
  let Q : List V := fr.Q
  let β : ℕ := fr.β
  have hQl : IsPathList G Q := fr.isPathList
  have hQlen3 : 3 ≤ Q.length := fr.three_le_length
  have hβlt : β < P.length := fr.β_lt_length
  have hβpos : 0 < β := by have := fr.a_le_β; omega
  have hβatt : P[β]'hβlt ∈ attachments G {z : V | z ∈ interior Q} {z : V | z ∈ P} := by
    simpa [Q, β] using fr.getElem_β_mem_attachments
  have hW₁range : ∀ (j : ℕ) (hj : j < P.length),
      P[j]'hj ∈ attachments G {z : V | z ∈ interior Q} {z : V | z ∈ P} → fr.α ≤ j ∧ j ≤ β := by
    simpa [Q, β] using fr.α_le_and_le_β_of_mem_attachments
  have hNoF₂' : ∀ (j : ℕ) (hj : j < P.length), β ≤ j →
      P[j]'hj ∉ attachments G {z : V | z ∈ Q.drop 2} {z : V | z ∈ P} := by
    simpa [Q, β] using hNoF₂
  have hoddSuffix' : Odd (yEdges G Y (P.drop β)).ncard := by simpa [β] using hoddSuffix
  have htailF : ∀ z : V, z ∈ Q.tail ↔ z ∈ F := by simpa [Q] using fr.mem_tail_iff
  have hFmem : ∀ z : V, z ∈ F ↔ ∃ (i : ℕ) (hi : i < Q.length), 1 ≤ i ∧ Q[i]'hi = z := by
    simpa [Q] using fr.mem_F_iff
  have hfkF' : Q[Q.length - 1]'(by omega) ∈ F :=
    (hFmem _).mpr ⟨Q.length - 1, by omega, by omega, rfl⟩
  obtain ⟨⟨hXY, -, -, hXanti, hYanti, hcompl⟩, q₁, _, qₙ,
    ⟨hPfrom, -, hPXY, hPlen⟩, hXuniq0, -, -, -, hqₙY⟩ := hopt.1
  have hP : IsPathList G P := hPfrom.1
  have hq1 : q₁ = p₁ := Option.some_injective _ (hPfrom.2.1.symm.trans hhead)
  have hqn : qₙ = pₙ := Option.some_injective _ (hPfrom.2.2.symm.trans hlast)
  have hpₙY : ¬ VertexComplete G pₙ Y := hqn ▸ hqₙY
  have h0lt : 0 < P.length := by omega
  have hnlt : P.length - 1 < P.length := by omega
  have hpn : P[P.length - 1]'hnlt = pₙ := getElem_last_of_getLast? hlast h0lt
  have hXuniq : ∀ v ∈ P, VertexComplete G v X ↔ (v = p₁ ∨ v = pₙ) := fun v hv => by
    rw [← hq1, ← hqn]; exact hXuniq0 v hv
  have ⟨⟨hFout, _, hFY⟩, _, _⟩ := hmin
  have hFP : ∀ z ∈ F, z ∉ P := fun z hz => (hFout z hz).2
  have hFXY : ∀ z ∈ F, z ∉ X ∪ Y := fun z hz => (hFout z hz).1
  have hβf1 : G.Adj (P[β]'hβlt) (Q[1]'(by omega)) := by
    obtain ⟨-, z, hzF₁, hβz⟩ := hβatt
    obtain ⟨m, hm, hm1, -, he⟩ := exists_getElem_of_mem_interior hQl hzF₁
    have hmEq : m = 1 := by
      by_contra hne
      exact hNoF₂' β hβlt le_rfl ⟨List.getElem_mem hβlt, Q[m]'hm,
        mem_drop_iff_exists_le_getElem.mpr ⟨m, hm, by omega, rfl⟩, he ▸ hβz⟩
    exact ((getElem_eq_of_index_eq Q hmEq.symm (by omega) hm).trans he) ▸ hβz
  set R : List V := Q.tail.reverse ++ P.drop β with hRdef
  have hRfrom : IsPathFrom G R (Q[Q.length - 1]'(by omega)) pₙ :=
    suffix_glued_path_isPathFrom hP hlast hQl hQlen3 htailF hFP hβlt hβf1 hW₁range hNoF₂'
  obtain ⟨hRXY, hRX, hyeq⟩ := suffix_glued_path_complete_props hP hPXY hhead hlast hXuniq
    hQlen3 htailF hFP hFXY hFY hfkF' fr.vertexComplete_last fr.eq_last_of_vertexComplete hβpos hβlt
  have hoddR : Odd (yEdges G Y R).ncard := hyeq ▸ hoddSuffix'
  have hne : (yEdges G Y (P.drop β)).Nonempty :=
    Set.nonempty_of_ncard_ne_zero (by rw [Nat.odd_iff] at hoddSuffix'; omega)
  obtain ⟨_, u, hu, v, hv, rfl, huv, huY, hvY⟩ := hne
  obtain ⟨i, hi, hβi, hiu⟩ := mem_drop_iff_exists_le_getElem.mp hu
  obtain ⟨j, hj, hβj, hjv⟩ := mem_drop_iff_exists_le_getElem.mp hv
  have hidx := (hP.adj_iff hi hj).mp (by rw [hiu, hjv]; exact huv)
  have hinlast : i ≠ P.length - 1 := fun heq =>
    hpₙY (hpn ▸ (getElem_eq_of_index_eq P heq hi hnlt ▸ (hiu.symm ▸ huY)))
  have hjnlast : j ≠ P.length - 1 := fun heq =>
    hpₙY (hpn ▸ (getElem_eq_of_index_eq P heq hj hnlt ▸ (hjv.symm ▸ hvY)))
  have hR5 : 5 ≤ R.length := by
    rw [hRdef, List.length_append, List.length_reverse, List.length_tail, List.length_drop]; omega
  have htwoY : 2 ≤ {w : V | w ∈ R ∧ VertexComplete G w Y}.ncard :=
    (Set.one_lt_ncard (Set.toFinite _)).mpr ⟨u, ⟨hRdef ▸ List.mem_append_right _ hu, huY⟩,
      v, ⟨hRdef ▸ List.mem_append_right _ hv, hvY⟩, G.ne_of_adj huv⟩
  have hpar := ((even_pathLength_and_completeEdge_parity G hG X Y hXY hXanti hYanti hcompl
    R (Q[Q.length - 1]'(by omega)) pₙ hRfrom.1 hRXY hR5 hRfrom.2.1 hRfrom.2.2 hRX).2 htwoY).2
  have hendempty : {w : V | (w = Q[Q.length - 1]'(by omega) ∨ w = pₙ) ∧
      VertexComplete G w Y} = ∅ := by
    ext w; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨rfl | rfl, hwY⟩
    · exact hFY _ hfkF' hwY
    · exact hpₙY hwY
  rw [hendempty, Set.ncard_empty] at hpar
  have hmod0 : (yEdges G Y R).ncard % 2 = 0 := hpar
  rw [Nat.odd_iff] at hoddR; omega

/-- When `Q.drop 2` attaches only at `P[0]` and `2 ≤ α`, gluing `P.take (α + 1)` to `Q.tail` yields
a hole off `Y`. -/
private theorem zero_nonempty_prefix_hole {G : SimpleGraph V} {X Y : Set V} {P Q : List V}
    {F : Set V} {α β : ℕ} (hP : IsPathList G P) (hPXY : ∀ v ∈ P, v ∉ X ∧ v ∉ Y)
    (hQl : IsPathList G Q) (hQlen3 : 3 ≤ Q.length)
    (htailF : ∀ z : V, z ∈ Q.tail ↔ z ∈ F) (hFP : ∀ z ∈ F, z ∉ P) (hFXY : ∀ z ∈ F, z ∉ X ∪ Y)
    (hαlt : α < P.length) (hα2 : 2 ≤ α)
    (hW₁range : ∀ (j : ℕ) (hj : j < P.length),
      P[j]'hj ∈ attachments G {z : V | z ∈ interior Q} {z : V | z ∈ P} → α ≤ j ∧ j ≤ β)
    (hW₂range : ∀ (j : ℕ) (hj : j < P.length),
      P[j]'hj ∈ attachments G {z : V | z ∈ Q.drop 2} {z : V | z ∈ P} → j = 0)
    (hαf1 : G.Adj (P[α]'hαlt) (Q[1]'(by omega)))
    (hp0fk : G.Adj (P[0]'(by omega)) (Q[Q.length - 1]'(by omega))) :
    IsHoleList G (P.take (α + 1) ++ Q.tail) ∧ (∀ z ∈ P.take (α + 1) ++ Q.tail, z ∉ Y) := by
  have hPnd : P.Nodup := hP.nodup
  have hQnd : Q.Nodup := hQl.nodup
  have h0lt : 0 < P.length := by omega
  have hf1Int : Q[1]'(by omega) ∈ interior Q :=
    getElem_mem_interior hQl (by omega) (by omega) (by omega)
  have hPrefix : IsPathFrom G (P.take (α + 1)) (P[0]'h0lt) (P[α]'hαlt) := by
    simpa using isPathFrom_slice hP (show 0 < α by omega) hαlt
  have hmemPrefix : ∀ z : V, z ∈ P.take (α + 1) ↔
      ∃ (j : ℕ) (hj : j < P.length), j ≤ α ∧ P[j]'hj = z := fun z => by
    simpa using mem_slice_iff P (i := 0) (j := α) (Nat.zero_le α) hαlt (x := z)
  refine ⟨?_, fun z hzC hzY => ?_⟩
  · refine glue_hole hPrefix (tail_isPathFrom hQl hQlen3) ?_ ?_
      (by rw [List.length_take, List.length_tail]; omega)
    · intro z hzP hzQ
      obtain ⟨j, hj, -, rfl⟩ := (hmemPrefix z).mp hzP
      exact hFP _ ((htailF _).mp hzQ) (List.getElem_mem hj)
    · intro z hzP w hzQ
      obtain ⟨j, hj, hjα, rfl⟩ := (hmemPrefix z).mp hzP
      obtain ⟨m, hm, hm1, rfl⟩ := (mem_tail_iff w).mp hzQ
      constructor
      · intro hadj
        rcases eq_or_lt_of_le hm1 with rfl | hm2
        · have hjEq : j = α := by
            have := hW₁range j hj ⟨List.getElem_mem hj, Q[1]'hm, hf1Int, hadj⟩; omega
          exact Or.inl ⟨getElem_eq_of_index_eq P hjEq hj hαlt, rfl⟩
        · have hjEq : j = 0 := hW₂range j hj ⟨List.getElem_mem hj, Q[m]'hm,
            mem_drop_iff_exists_le_getElem.mpr ⟨m, hm, hm2, rfl⟩, hadj⟩
          have hmEq : m = Q.length - 1 := by
            by_contra hne
            have := hW₁range j hj ⟨List.getElem_mem hj, Q[m]'hm,
              getElem_mem_interior hQl hm hm1 (by omega), hadj⟩
            omega
          exact Or.inr ⟨getElem_eq_of_index_eq P hjEq hj h0lt,
            getElem_eq_of_index_eq Q hmEq hm (by omega)⟩
      · rintro (⟨hjEq, hmEq⟩ | ⟨hjEq, hmEq⟩)
        · have hj' : j = α := hPnd.getElem_inj_iff.mp hjEq
          have hm' : m = 1 := hQnd.getElem_inj_iff.mp hmEq
          subst j; subst m; exact hαf1
        · have hj' : j = 0 := hPnd.getElem_inj_iff.mp hjEq
          have hm' : m = Q.length - 1 := hQnd.getElem_inj_iff.mp hmEq
          subst j; subst m; exact hp0fk
  · rcases List.mem_append.mp hzC with hzP | hzQ
    · exact (hPXY z (List.mem_of_mem_take hzP)).2 hzY
    · exact hFXY z ((htailF z).mp hzQ) (Set.mem_union_right _ hzY)

/-- In the zero-attachment case, the number of `Y`-complete edges on `P` strictly before `α` is
even. -/
private theorem zero_nonempty_left_even [Finite V] {G : SimpleGraph V} (hBerge : IsBerge G)
    {X Y : Set V} {P Q : List V} {F : Set V} {α β : ℕ}
    (hYanti : AnticonnectedSet G Y) (hP : IsPathList G P) (hPXY : ∀ v ∈ P, v ∉ X ∧ v ∉ Y)
    (h1lt : 1 < P.length) (hp0Y : VertexComplete G (P[0]'(by omega)) Y)
    (hP1Y : ¬ VertexComplete G (P[1]'h1lt) Y)
    (hQl : IsPathList G Q) (hQlen3 : 3 ≤ Q.length)
    (htailF : ∀ z : V, z ∈ Q.tail ↔ z ∈ F) (hFP : ∀ z ∈ F, z ∉ P)
    (hFXY : ∀ z ∈ F, z ∉ X ∪ Y) (hFY : ∀ z ∈ F, ¬ VertexComplete G z Y)
    (hαlt : α < P.length)
    (hW₁range : ∀ (j : ℕ) (hj : j < P.length),
      P[j]'hj ∈ attachments G {z : V | z ∈ interior Q} {z : V | z ∈ P} → α ≤ j ∧ j ≤ β)
    (hW₂range : ∀ (j : ℕ) (hj : j < P.length),
      P[j]'hj ∈ attachments G {z : V | z ∈ Q.drop 2} {z : V | z ∈ P} → j = 0)
    (hαf1_of_pos : 0 < α → G.Adj (P[α]'hαlt) (Q[1]'(by omega)))
    (hp0fk_of_pos : 0 < α → G.Adj (P[0]'(by omega)) (Q[Q.length - 1]'(by omega))) :
    Even {k | k ∈ completeEdgeIndices G Y P ∧ k < α}.ncard := by
  have hPnd : P.Nodup := hP.nodup
  have h0lt : 0 < P.length := by omega
  by_cases hα2 : 2 ≤ α
  · obtain ⟨hC, hCY⟩ := zero_nonempty_prefix_hole hP hPXY hQl hQlen3 htailF hFP hFXY hαlt hα2
      hW₁range hW₂range (hαf1_of_pos (by omega)) (hp0fk_of_pos (by omega))
    set C : List V := P.take (α + 1) ++ Q.tail with hCdef
    have hmemPrefix : ∀ z : V, z ∈ P.take (α + 1) ↔
        ∃ (j : ℕ) (hj : j < P.length), j ≤ α ∧ P[j]'hj = z := fun z => by
      simpa using mem_slice_iff P (i := 0) (j := α) (Nat.zero_le α) hαlt (x := z)
    have hyeq : yEdges G Y C = yEdges G Y (P.take (α + 1)) := by
      ext e
      constructor
      · rintro ⟨u, hu, v, hv, rfl, huv, huY, hvY⟩
        have hup : u ∈ P.take (α + 1) := (List.mem_append.mp (hCdef ▸ hu)).elim id
          (fun h => absurd huY (hFY u ((htailF u).mp h)))
        have hvp : v ∈ P.take (α + 1) := (List.mem_append.mp (hCdef ▸ hv)).elim id
          (fun h => absurd hvY (hFY v ((htailF v).mp h)))
        exact ⟨u, hup, v, hvp, rfl, huv, huY, hvY⟩
      · rintro ⟨u, hu, v, hv, rfl, huv, huY, hvY⟩
        exact ⟨u, hCdef ▸ List.mem_append_left _ hu, v, hCdef ▸ List.mem_append_left _ hv,
          rfl, huv, huY, hvY⟩
    have hPrefixPath : IsPathList G (P.take (α + 1)) := isPathList_take hP (by omega)
    have hleftEq : (completeEdgeIndices G Y (P.take (α + 1))).ncard =
        {k | k ∈ completeEdgeIndices G Y P ∧ k < α}.ncard :=
      ncard_completeEdgeIndices_take G Y P hαlt
    by_contra hnotEven
    have hoddLeft : Odd {k | k ∈ completeEdgeIndices G Y P ∧ k < α}.ncard :=
      Nat.not_even_iff_odd.mp hnotEven
    have hidxNonempty : (completeEdgeIndices G Y (P.take (α + 1))).Nonempty :=
      Set.nonempty_of_ncard_ne_zero (by
        rw [hleftEq]; intro hz; rw [hz] at hoddLeft; exact Nat.not_odd_zero hoddLeft)
    obtain ⟨k, hk, hkY, hk1Y⟩ := hidxNonempty
    have htakeLen : (P.take (α + 1)).length = α + 1 := by rw [List.length_take]; omega
    have hk0 : k ≠ 0 := fun he => by
      subst k; exact hP1Y (by simpa only [List.getElem_take] using hk1Y)
    have hkP : k + 1 < P.length := by rw [htakeLen] at hk; omega
    have hkP0 : k < P.length := by omega
    have hkY' : VertexComplete G (P[k]'hkP0) Y := by simpa only [List.getElem_take] using hkY
    have hk1Y' : VertexComplete G (P[k + 1]'hkP) Y := by simpa only [List.getElem_take] using hk1Y
    have hkC : P[k]'hkP0 ∈ C := hCdef ▸ List.mem_append_left _
      ((hmemPrefix _).mpr ⟨k, hkP0, by rw [htakeLen] at hk; omega, rfl⟩)
    have hk1C : P[k + 1]'hkP ∈ C := hCdef ▸ List.mem_append_left _
      ((hmemPrefix _).mpr ⟨k + 1, hkP, by rw [htakeLen] at hk; omega, rfl⟩)
    have hp0C : P[0]'h0lt ∈ C :=
      hCdef ▸ List.mem_append_left _ ((hmemPrefix _).mpr ⟨0, h0lt, by omega, rfl⟩)
    rcases (completeEdge_parity G hBerge Y hYanti C hCY).2 hC with heven | ⟨c, d, hset, -, -⟩
    · exact hnotEven (by
        rw [← hleftEq, ← ncard_yEdges_eq_ncard_completeEdgeIndices hPrefixPath, ← hyeq]
        exact heven)
    · have hp0pair : P[0]'h0lt ∈ ({c, d} : Set V) := by rw [← hset]; exact ⟨hp0C, hp0Y⟩
      have hkpair : P[k]'hkP0 ∈ ({c, d} : Set V) := by rw [← hset]; exact ⟨hkC, hkY'⟩
      have hk1pair : P[k + 1]'hkP ∈ ({c, d} : Set V) := by rw [← hset]; exact ⟨hk1C, hk1Y'⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp0pair hkpair hk1pair
      have h0k : P[0]'h0lt ≠ P[k]'hkP0 := fun he => by have := hPnd.getElem_inj_iff.mp he; omega
      have h0k1 : P[0]'h0lt ≠ P[k + 1]'hkP := fun he => by have := hPnd.getElem_inj_iff.mp he; omega
      have hkk1 : P[k]'hkP0 ≠ P[k + 1]'hkP := fun he => by have := hPnd.getElem_inj_iff.mp he; omega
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
  · have hEmpty : {k | k ∈ completeEdgeIndices G Y P ∧ k < α} = ∅ := by
      ext k; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨⟨hk, -, hk1Y⟩, hkα⟩
      have hk0 : k = 0 := by omega
      subst k; exact hP1Y hk1Y
    rw [hEmpty, Set.ncard_empty]; exact Even.zero

/-- If `P` has an odd number of `Y`-complete edges, an even number before `α`, no `Y`-complete
vertex strictly between `α` and `β`, and no single `Y`-complete edge `(α, β)`, then `P.drop β`
has an odd number of `Y`-complete edges. -/
private theorem odd_yEdges_drop_of_gap {G : SimpleGraph V} {Y : Set V} {P : List V} {α β : ℕ}
    (hP : IsPathList G P) (hαlt : α < P.length) (hβlt : β < P.length) (hαβ : α ≤ β)
    (hαβnoY : ∀ (j : ℕ) (hj : j < P.length), α < j → j < β → ¬ VertexComplete G (P[j]'hj) Y)
    (hnoEdge : ¬ (β = α + 1 ∧ VertexComplete G (P[α]'hαlt) Y ∧ VertexComplete G (P[β]'hβlt) Y))
    (hoddP : Odd (yEdges G Y P).ncard)
    (hleftEven : Even {k | k ∈ completeEdgeIndices G Y P ∧ k < α}.ncard) :
    Odd (yEdges G Y (P.drop β)).ncard := by
  set E := completeEdgeIndices G Y P
  set Eleft : Set ℕ := {k | k ∈ E ∧ k < α}
  set Eright : Set ℕ := {k | k ∈ E ∧ β ≤ k}
  have hcover : E = Eleft ∪ Eright := by
    ext k
    refine ⟨fun hk => ?_, fun h => h.elim (fun hk => hk.1) (fun hk => hk.1)⟩
    by_cases hkα : k < α
    · exact Or.inl ⟨hk, hkα⟩
    by_cases hβk : β ≤ k
    · exact Or.inr ⟨hk, hβk⟩
    exfalso
    rcases hk with ⟨hklen, hkY, hk1Y⟩
    have hkEq : k = α := by by_contra hne; exact hαβnoY k (by omega) (by omega) (by omega) hkY
    have hstep : β = α + 1 := by
      by_contra hne; exact hαβnoY (k + 1) hklen (by omega) (by omega) hk1Y
    exact hnoEdge ⟨hstep, by simpa only [getElem_eq_of_index_eq P hkEq (by omega) hαlt] using hkY,
      by simpa only [getElem_eq_of_index_eq P (show k + 1 = β by omega) hklen hβlt] using hk1Y⟩
  have hdisj : Disjoint Eleft Eright := Set.disjoint_left.mpr (fun _ ⟨_, h1⟩ ⟨_, h2⟩ => by omega)
  have hEfinite : E.Finite :=
    Set.Finite.subset (Set.finite_Iio P.length) (fun _ ⟨hk, _, _⟩ => Set.mem_Iio.mpr (by omega))
  have hcard : E.ncard = Eleft.ncard + Eright.ncard := by
    rw [hcover, Set.ncard_union_eq hdisj (hEfinite.subset fun _ h => h.1)
      (hEfinite.subset fun _ h => h.1)]
  have hoddE : Odd E.ncard := by
    rw [ncard_yEdges_eq_ncard_completeEdgeIndices hP] at hoddP; exact hoddP
  have hoddRight : Odd Eright.ncard := by
    rw [Nat.odd_iff] at hoddE ⊢; rw [Nat.even_iff] at hleftEven; omega
  rw [ncard_yEdges_eq_ncard_completeEdgeIndices (isPathList_drop hP hβlt),
    ncard_completeEdgeIndices_drop G Y P hβlt]
  exact hoddRight

/-- Rules out the case where the second covering subpath is the single vertex `p₁` and `Q.drop 2`
has an attachment on `P`. -/
private theorem zero_nonempty_contra [Finite V] (G : SimpleGraph V) (hG : InF7 G) (X Y : Set V)
    (P : List V) (p₁ pₙ : V) (hopt : OptimalPseudowheel G X Y P)
    (hhead : P.head? = some p₁) (hlast : P.getLast? = some pₙ)
    (F : Set V) (hmin : IsMinimalUncoveredSet G X Y P p₁ pₙ F)
    (a b : ℕ) (halen : a < P.length) (hblen : b < P.length)
    (ha0 : 0 < a) (hbY : VertexComplete G (P[b]'hblen) Y)
    (fr : AttachmentFrame G X Y P F a b halen) (hzero : fr.a₂ = 0 ∧ fr.b₂ = 0)
    (hW₂ex : ∃ j, ∃ hj : j < P.length,
      P[j]'hj ∈ attachments G {z : V | z ∈ fr.Q.drop 2} {z : V | z ∈ P}) : False := by
  classical
  have hW₂range : ∀ (j : ℕ) (hj : j < P.length),
      P[j]'hj ∈ attachments G {z : V | z ∈ fr.Q.drop 2} {z : V | z ∈ P} → j = 0 :=
    fun j hj hatt => by have := fr.a₂_le_and_le_b₂_of_mem_attachments j hj hatt; omega
  obtain ⟨⟨-, -, -, -, hYanti, -⟩, q₁, q₂, _,
    ⟨hPfrom, hq₂h, hPXY, hPlen⟩, -, hq₁Y, -, hq₂Y, -⟩ := hopt.1
  have hP : IsPathList G P := hPfrom.1
  have ⟨⟨⟨⟨⟨hBerge, _⟩, _⟩, _⟩, _⟩, _⟩ := hG
  have h0lt : 0 < P.length := by omega
  have h1lt : 1 < P.length := by omega
  have hp1 : P[1]'h1lt = q₂ := second_eq_of_tail_head? h1lt hq₂h
  have hp0Y : VertexComplete G (P[0]'h0lt) Y := by
    rw [getElem_zero_of_head? hhead h0lt, ← Option.some_injective _ (hPfrom.2.1.symm.trans hhead)]
    exact hq₁Y
  have ⟨⟨hFout, _, hFY⟩, _, _⟩ := hmin
  have hαf1_of_pos (hαpos : 0 < fr.α) :
      G.Adj (P[fr.α]'fr.α_lt_length) (fr.Q[1]'(by have := fr.three_le_length; omega)) := by
    obtain ⟨-, z, hz, hjz⟩ := fr.getElem_α_mem_attachments
    obtain ⟨m, hm, hm1, -, he⟩ := exists_getElem_of_mem_interior fr.isPathList hz
    have hmEq : m = 1 := by
      by_contra hne
      have := hW₂range fr.α fr.α_lt_length ⟨List.getElem_mem fr.α_lt_length, fr.Q[m]'hm,
        mem_drop_iff_exists_le_getElem.mpr ⟨m, hm, by omega, rfl⟩, he ▸ hjz⟩
      omega
    exact ((getElem_eq_of_index_eq fr.Q hmEq.symm (by have := fr.three_le_length; omega) hm).trans
      he) ▸ hjz
  have hp0fk_of_pos (hαpos : 0 < fr.α) :
      G.Adj (P[0]'h0lt) (fr.Q[fr.Q.length - 1]'(by have := fr.three_le_length; omega)) := by
    obtain ⟨j, hj, hatt⟩ := hW₂ex
    have hj0 : j = 0 := hW₂range j hj hatt
    obtain ⟨-, z, hz, hjz⟩ := hatt
    obtain ⟨m, hm, hm2, hzEq⟩ := mem_drop_iff_exists_le_getElem.mp hz
    have hmLast : m = fr.Q.length - 1 := by
      by_contra hne
      have := fr.α_le_and_le_β_of_mem_attachments j hj ⟨List.getElem_mem hj, fr.Q[m]'hm,
        getElem_mem_interior fr.isPathList hm (by omega) (by omega), hzEq ▸ hjz⟩
      omega
    rw [← getElem_eq_of_index_eq P hj0 hj h0lt,
      (getElem_eq_of_index_eq fr.Q hmLast.symm (by have := fr.three_le_length; omega)
          hm).trans hzEq]
    exact hjz
  have hleftEven : Even {k | k ∈ completeEdgeIndices G Y P ∧ k < fr.α}.ncard :=
    zero_nonempty_left_even hBerge hYanti hP hPXY h1lt hp0Y (hp1 ▸ hq₂Y) fr.isPathList
      fr.three_le_length
      fr.mem_tail_iff (fun z hz => (hFout z hz).2) (fun z hz => (hFout z hz).1) hFY fr.α_lt_length
      fr.α_le_and_le_β_of_mem_attachments hW₂range hαf1_of_pos hp0fk_of_pos
  by_cases hException : fr.β = fr.α + 1 ∧
      VertexComplete G (P[fr.α]'fr.α_lt_length) Y ∧ VertexComplete G (P[fr.β]'fr.β_lt_length) Y
  · exact false_of_zero_exception G hG X Y P p₁ pₙ hopt hhead hlast F hmin a b halen hblen
      hbY fr hzero hW₂ex hException.2.1 hException.2.2 hException.1
  have hoddSuffix : Odd (yEdges G Y (P.drop fr.β)).ncard :=
    odd_yEdges_drop_of_gap hP fr.α_lt_length fr.β_lt_length (le_trans fr.α_le_a fr.a_le_β)
      fr.not_vertexComplete_of_α_lt_of_lt_β hException
      (odd_completeEdges_of_pseudowheel G hG X Y P hopt.1).1.1 hleftEven
  have hNoF₂ : ∀ (j : ℕ) (hj : j < P.length), fr.β ≤ j →
      P[j]'hj ∉ attachments G {z : V | z ∈ fr.Q.drop 2} {z : V | z ∈ P} := fun j hj hβj hatt => by
    have hβpos : 0 < fr.β := by have := fr.a_le_β; omega
    have := hW₂range j hj hatt; omega
  exact suffix_path_contra G hG X Y P p₁ pₙ hopt hhead hlast F hmin a b halen ha0 fr hNoF₂
    hoddSuffix

/-- Rules out the case where `Q.drop 2` has no attachments on `P` at all. -/
private theorem empty_F₂_contra [Finite V] (G : SimpleGraph V) (hG : InF7 G) (X Y : Set V)
    (P : List V) (p₁ pₙ : V) (hopt : OptimalPseudowheel G X Y P)
    (hhead : P.head? = some p₁) (hlast : P.getLast? = some pₙ)
    (F : Set V) (hmin : IsMinimalUncoveredSet G X Y P p₁ pₙ F)
    (a b : ℕ) (halen : a < P.length) (hblen : b < P.length)
    (ha0 : 0 < a) (hab : a < b) (hbY : VertexComplete G (P[b]'hblen) Y)
    (fr : AttachmentFrame G X Y P F a b halen)
    (hW₂none : ¬ ∃ j, ∃ hj : j < P.length,
      P[j]'hj ∈ attachments G {z : V | z ∈ fr.Q.drop 2} {z : V | z ∈ P}) : False := by
  classical
  let Q : List V := fr.Q
  let α : ℕ := fr.α
  let β : ℕ := fr.β
  have hαβnoY : ∀ (j : ℕ) (hj : j < P.length), α < j → j < β →
      ¬ VertexComplete G (P[j]'hj) Y := by simpa [α, β] using fr.not_vertexComplete_of_α_lt_of_lt_β
  obtain ⟨-, _, q₂, _, ⟨hPfrom, hq₂h, -, hPlen⟩, -, -, -, hq₂Y, -⟩ := hopt.1
  have hP : IsPathList G P := hPfrom.1
  have h1lt : 1 < P.length := by omega
  have hp1 : P[1]'h1lt = q₂ := second_eq_of_tail_head? h1lt hq₂h
  have hF₂after : ∀ (j : ℕ) (hj : j < P.length),
      P[j]'hj ∈ attachments G {z : V | z ∈ Q.drop 2} {z : V | z ∈ P} → b ≤ j := fun j hj hatt =>
    (hW₂none ⟨j, hj, by simpa [Q] using hatt⟩).elim
  obtain ⟨-, hleftY⟩ := left_clear G X Y P p₁ pₙ hopt hhead hlast F hmin
    a b halen hblen hab hbY fr (by simpa [Q] using hF₂after)
  have hleftY' : ∀ (j : ℕ) (hj : j < P.length), 0 < j → j ≤ α →
      ¬ VertexComplete G (P[j]'hj) Y := by simpa [α] using hleftY
  have hYloc : ∀ (j : ℕ) (hj : j < P.length), VertexComplete G (P[j]'hj) Y → j = 0 ∨ β ≤ j := by
    intro j hj hjY
    by_cases hj0 : j = 0
    · exact Or.inl hj0
    right; by_contra hjβ
    rcases le_or_gt j α with hjα | hαj
    · exact hleftY' j hj (by omega) hjα hjY
    · exact hαβnoY j hj hαj (by omega) hjY
  have hyeq : yEdges G Y P = yEdges G Y (P.drop β) := by
    have hinto : ∀ (i : ℕ) (hi : i < P.length), VertexComplete G (P[i]'hi) Y →
        ∀ (j : ℕ) (hj : j < P.length), G.Adj (P[i]'hi) (P[j]'hj) →
          VertexComplete G (P[j]'hj) Y → P[i]'hi ∈ P.drop β := by
      intro i hi hiY j hj hij hjY
      rcases hYloc i hi hiY with hi0 | hβi
      · subst hi0
        have hidx := (hP.adj_iff hi hj).mp hij
        have hj1 : j = 1 := by omega
        subst hj1; exact absurd hjY (hp1 ▸ hq₂Y)
      · exact mem_drop_iff_exists_le_getElem.mpr ⟨i, hi, hβi, rfl⟩
    ext e
    constructor
    · rintro ⟨u, hu, v, hv, rfl, huv, huY, hvY⟩
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hu
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hv
      exact ⟨_, hinto i hi huY j hj huv hvY, _, hinto j hj hvY i hi huv.symm huY,
        rfl, huv, huY, hvY⟩
    · rintro ⟨u, hu, v, hv, rfl, huv, huY, hvY⟩
      exact ⟨u, List.mem_of_mem_drop hu, v, List.mem_of_mem_drop hv, rfl, huv, huY, hvY⟩
  have hoddSuffix : Odd (yEdges G Y (P.drop β)).ncard :=
    hyeq ▸ (odd_completeEdges_of_pseudowheel G hG X Y P hopt.1).1.1
  exact suffix_path_contra G hG X Y P p₁ pₙ hopt hhead hlast F hmin a b halen ha0 fr
    (fun j hj _ hatt => hW₂none ⟨j, hj, hatt⟩) (by simpa [β] using hoddSuffix)

/-- Let `G` be in `F₇`, and let `(X, Y, P)` be an optimal pseudowheel, where `P` runs from `p₁` to
`pₙ`. Let `F` be a smallest connected set off `X ∪ Y` and `P`, with no `Y`-complete vertex, that has
no covering subpath. Then there are no positions `0 < a < b` such that the vertex at `a` is an
attachment of `F` and the vertex at `b` is `Y`-complete. -/
theorem no_attachment_before_complete [Finite V] (G : SimpleGraph V) (hG : InF7 G) (X Y : Set V)
    (P : List V) (p₁ pₙ : V) (hopt : OptimalPseudowheel G X Y P)
    (hhead : P.head? = some p₁) (hlast : P.getLast? = some pₙ)
    (F : Set V) (hmin : IsMinimalUncoveredSet G X Y P p₁ pₙ F) :
    ¬ ∃ (a b : ℕ) (ha : a < P.length) (hb : b < P.length),
        0 < a ∧ a < b ∧ (P[a]'ha) ∈ attachments G F {w : V | w ∈ P} ∧
        VertexComplete G (P[b]'hb) Y := by
  classical
  rintro ⟨a, b, halen, hblen, ha0, hab, haatt, hbY⟩
  obtain ⟨fr⟩ := exists_attachmentFrame G hG X Y P p₁ pₙ hopt hhead hlast F hmin
    a b halen hblen ha0 hab haatt hbY
  by_cases hW₂ex : ∃ j, ∃ hj : j < P.length,
      P[j]'hj ∈ attachments G {z : V | z ∈ fr.Q.drop 2} {z : V | z ∈ P}
  · rcases fr.a₂_eq_zero_and_b₂_eq_zero_or_b₂_eq with hzero | hlast₂
    · exact zero_nonempty_contra G hG X Y P p₁ pₙ hopt hhead hlast F hmin a b
        halen hblen ha0 hbY fr hzero hW₂ex
    · exact last_nonempty_contra G hG X Y P p₁ pₙ hopt hhead hlast F hmin a b
        halen hblen hab hbY fr hlast₂ hW₂ex
  · exact empty_F₂_contra G hG X Y P p₁ pₙ hopt hhead hlast F hmin a b halen
      hblen ha0 hab hbY fr hW₂ex

end PaperLib.PerfectGraph

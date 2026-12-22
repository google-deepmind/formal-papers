/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.SimpleGraph.CrossedCubeIsoperimetry
public import PaperLib.Combinatorics.SimpleGraph.StructureConnectivity
public import Mathlib.Combinatorics.SimpleGraph.LineGraph

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# BCube-based Data Center (BCDC) Graphs $B_n$: Structure and Connectivity

This module defines the $n$-dimensional BCube-based Data Center graph $B_n$ (`bcdcGraph`)
recursively on the edge set of the crossed cube $CQ_n$, identifies $B_n$ with the line graph
`SimpleGraph.lineGraph (crossedCubeGraph n)`, and establishes its vertex count,
$(2n - 2)$-regularity, edge count, vertex connectivity $\kappa(B_n) = 2n - 2$, $0$-extra vertex
connectivity $\kappa_0(B_n) = 2n - 2$ ($n \ge 3$), and $1$-extra vertex connectivity
$\kappa_1(B_n) = 3n - 4$ ($n \ge 4$) under standard Lean axioms.

## Main declarations

* BCDC graph $B_n$: `SimpleGraph.BCDCVertex`, `SimpleGraph.bcdcGraph`,
  `SimpleGraph.bcdcGraph_eq_lineGraph`, `SimpleGraph.bcdcGraphIsoLineGraph`,
  `SimpleGraph.bcdcGraph_adj_iff`, `SimpleGraph.instDecidableRelBcdcGraphAdj`.
* Structural invariants: `SimpleGraph.card_bcdcVertex`, `SimpleGraph.degree_bcdcGraph`,
  `SimpleGraph.isRegularOfDegree_bcdcGraph`, `SimpleGraph.card_edgeFinset_bcdcGraph`,
  `SimpleGraph.bcdcGraph_ne_top`.
* Connectivity invariants: `SimpleGraph.isVertexConnected_bcdcGraph`,
  `SimpleGraph.connected_bcdcGraph`, `SimpleGraph.vertexConnectivity_bcdcGraph`,
  `SimpleGraph.extraVertexConnectivity_bcdcGraph_zero`,
  `SimpleGraph.extraVertexConnectivity_bcdcGraph_one`.
* Non-vacuity witnesses: `SimpleGraph.card_bcdcVertex_three_witness`,
  `SimpleGraph.extraVertexConnectivity_bcdcGraph_four_one_witness`.

## References

* Lina Ba, Heping Zhang, *The structure connectivity of Data Center Networks*, arXiv:2212.13003
  (2022) (source licensed under CC BY 4.0).
-/

public section

namespace SimpleGraph

open Finset

/-! ### 1. BCDC Graph $B_n$ and Line-Graph Identification -/

/-- Vertices of the $n$-dimensional BCDC graph $B_n$, identified with the edge set of the
crossed cube $CQ_n$. -/
abbrev BCDCVertex (n : ℕ) : Type := (crossedCubeGraph n).edgeSet

private def isBCDCSub {k : ℕ} (b : Bool) (e : BCDCVertex (k + 3)) : Prop :=
  ∀ v ∈ (e : Sym2 (Fin (k + 3) → Bool)), v (Fin.last (k + 2)) = b

private def isBCDCCross {k : ℕ} (e : BCDCVertex (k + 3)) : Prop :=
  (∃ u ∈ (e : Sym2 (Fin (k + 3) → Bool)), u (Fin.last (k + 2)) = false) ∧
    (∃ v ∈ (e : Sym2 (Fin (k + 3) → Bool)), v (Fin.last (k + 2)) = true)

private def bcdcProj {k : ℕ} {b : Bool} (e : BCDCVertex (k + 3)) (h : isBCDCSub b e) :
    BCDCVertex (k + 2) :=
  ⟨e.val.map (· ∘ Fin.castSucc), by
    rcases e with ⟨e, he⟩; induction e using Sym2.ind with | _ u v =>
    change (crossedCubeGraph (k + 2)).Adj (u ∘ Fin.castSucc) (v ∘ Fin.castSucc)
    rw [mem_edgeSet, crossedCubeGraph_succ_succ_adj] at he
    simpa [h u (Sym2.mem_mk_left u v), h v (Sym2.mem_mk_right u v)] using he⟩

private def bcdcAdj : ∀ n : ℕ, BCDCVertex n → BCDCVertex n → Prop
  | 0, _, _ => False
  | 1, _, _ => False
  | 2, e₁, e₂ => e₁ ≠ e₂ ∧ ∃ v, v ∈ (e₁ : Sym2 (Fin 2 → Bool)) ∧ v ∈ (e₂ : Sym2 (Fin 2 → Bool))
  | k + 3, e₁, e₂ =>
    (∃ (h₁ : isBCDCSub false e₁) (h₂ : isBCDCSub false e₂),
      bcdcAdj (k + 2) (bcdcProj e₁ h₁) (bcdcProj e₂ h₂)) ∨
    (∃ (h₁ : isBCDCSub true e₁) (h₂ : isBCDCSub true e₂),
      bcdcAdj (k + 2) (bcdcProj e₁ h₁) (bcdcProj e₂ h₂)) ∨
    (isBCDCSub false e₁ ∧ isBCDCCross e₂ ∧
      ∃ c ∈ (e₂ : Sym2 (Fin (k + 3) → Bool)),
        c (Fin.last (k + 2)) = false ∧ c ∈ (e₁ : Sym2 (Fin (k + 3) → Bool))) ∨
    (isBCDCCross e₁ ∧ isBCDCSub false e₂ ∧
      ∃ c ∈ (e₁ : Sym2 (Fin (k + 3) → Bool)),
        c (Fin.last (k + 2)) = false ∧ c ∈ (e₂ : Sym2 (Fin (k + 3) → Bool))) ∨
    (isBCDCSub true e₁ ∧ isBCDCCross e₂ ∧
      ∃ d ∈ (e₂ : Sym2 (Fin (k + 3) → Bool)),
        d (Fin.last (k + 2)) = true ∧ d ∈ (e₁ : Sym2 (Fin (k + 3) → Bool))) ∨
    (isBCDCCross e₁ ∧ isBCDCSub true e₂ ∧
      ∃ d ∈ (e₁ : Sym2 (Fin (k + 3) → Bool)),
        d (Fin.last (k + 2)) = true ∧ d ∈ (e₂ : Sym2 (Fin (k + 3) → Bool)))

private theorem bcdcAdj_iff_lineGraph :
    ∀ n (e₁ e₂ : BCDCVertex n),
      bcdcAdj n e₁ e₂ ↔ ((crossedCubeGraph n).lineGraph).Adj e₁ e₂
  | 0, e₁, _ => by
    exfalso; rcases e₁ with ⟨e, he⟩; induction e using Sym2.ind with | _ u v =>
    rw [mem_edgeSet, crossedCubeGraph_zero] at he; exact he
  | 1, e₁, e₂ => by
    simp only [bcdcAdj, lineGraph_adj_iff_exists, false_iff, not_and]
    intro hne; exfalso; apply hne
    rcases e₁ with ⟨a, ha⟩; rcases e₂ with ⟨b, hb⟩
    induction a using Sym2.ind with | _ u₁ v₁ =>
    induction b using Sym2.ind with | _ u₂ v₂ =>
    apply Subtype.ext; dsimp
    rw [mem_edgeSet, crossedCubeGraph_one, top_adj] at ha hb
    have hb1 : ∀ x : Fin 1 → Bool, x = (fun _ ↦ false) ∨ x = (fun _ ↦ true) := fun x ↦ by
      cases hx : x 0
      · left; exact funext fun i ↦ by fin_cases i; exact hx
      · right; exact funext fun i ↦ by fin_cases i; exact hx
    rcases hb1 u₁ with rfl | rfl <;> rcases hb1 v₁ with rfl | rfl <;>
      rcases hb1 u₂ with rfl | rfl <;> rcases hb1 v₂ with rfl | rfl <;>
      first | exact (ha rfl).elim | exact (hb rfl).elim | rfl | exact Sym2.eq_swap
  | 2, e₁, e₂ => by simp [bcdcAdj, lineGraph_adj_iff_exists]
  | k + 3, e₁, e₂ => by
    have htrich : ∀ e : BCDCVertex (k + 3),
        isBCDCSub false e ∨ isBCDCSub true e ∨ isBCDCCross e := by
      rintro ⟨e, he⟩; induction e using Sym2.ind with | _ u v =>
      cases hu : u (Fin.last (k + 2)) <;> cases hv : v (Fin.last (k + 2))
      · left; exact fun w hw ↦ (Sym2.mem_iff.1 hw).elim (· ▸ hu) (· ▸ hv)
      · exact Or.inr (Or.inr ⟨⟨u, Sym2.mem_mk_left _ _, hu⟩, ⟨v, Sym2.mem_mk_right _ _, hv⟩⟩)
      · exact Or.inr (Or.inr ⟨⟨v, Sym2.mem_mk_right _ _, hv⟩, ⟨u, Sym2.mem_mk_left _ _, hu⟩⟩)
      · right; left; exact fun w hw ↦ (Sym2.mem_iff.1 hw).elim (· ▸ hu) (· ▸ hv)
    have hproj_eq : ∀ {b} (h₁ : isBCDCSub b e₁) (h₂ : isBCDCSub b e₂),
        bcdcProj e₁ h₁ = bcdcProj e₂ h₂ ↔ e₁ = e₂ := by
      intro b h₁ h₂
      refine ⟨fun h ↦ Subtype.ext ?_, fun h ↦ by subst h; rfl⟩
      rcases e₁ with ⟨a, ha⟩; rcases e₂ with ⟨c, hc⟩
      induction a using Sym2.ind with | _ u₁ v₁ =>
      induction c using Sym2.ind with | _ u₂ v₂ =>
      have hm : s(u₁ ∘ Fin.castSucc, v₁ ∘ Fin.castSucc) =
          s(u₂ ∘ Fin.castSucc, v₂ ∘ Fin.castSucc) := congrArg Subtype.val h
      have hf : ∀ x y : Fin (k + 3) → Bool, x (Fin.last (k + 2)) = b →
          y (Fin.last (k + 2)) = b → x ∘ Fin.castSucc = y ∘ Fin.castSucc → x = y :=
        fun x y hx hy hxy ↦ funext fun j ↦
          Fin.lastCases (hx.trans hy.symm) (fun i ↦ congrFun hxy i) j
      dsimp
      rcases Sym2.eq_iff.1 hm with ⟨h11, h22⟩ | ⟨h12, h21⟩
      · rw [hf u₁ u₂ (h₁ _ (Sym2.mem_mk_left _ _)) (h₂ _ (Sym2.mem_mk_left _ _)) h11,
          hf v₁ v₂ (h₁ _ (Sym2.mem_mk_right _ _)) (h₂ _ (Sym2.mem_mk_right _ _)) h22]
      · rw [hf u₁ v₂ (h₁ _ (Sym2.mem_mk_left _ _)) (h₂ _ (Sym2.mem_mk_right _ _)) h12,
          hf v₁ u₂ (h₁ _ (Sym2.mem_mk_right _ _)) (h₂ _ (Sym2.mem_mk_left _ _)) h21, Sym2.eq_swap]
    have hproj_mem : ∀ {b} (h₁ : isBCDCSub b e₁) (h₂ : isBCDCSub b e₂),
        (∃ x, x ∈ (bcdcProj e₁ h₁ : Sym2 (Fin (k + 2) → Bool)) ∧
          x ∈ (bcdcProj e₂ h₂ : Sym2 (Fin (k + 2) → Bool))) ↔
        (∃ v, v ∈ (e₁ : Sym2 (Fin (k + 3) → Bool)) ∧ v ∈ (e₂ : Sym2 (Fin (k + 3) → Bool))) := by
      intro b h₁ h₂
      refine ⟨fun ⟨x, hx1, hx2⟩ ↦ ?_, fun ⟨v, hv1, hv2⟩ ↦
        ⟨v ∘ Fin.castSucc, Sym2.mem_map.2 ⟨v, hv1, rfl⟩, Sym2.mem_map.2 ⟨v, hv2, rfl⟩⟩⟩
      rcases Sym2.mem_map.1 hx1 with ⟨v₁, hv1, rfl⟩
      rcases Sym2.mem_map.1 hx2 with ⟨v₂, hv2, h12⟩
      have heq : v₁ = v₂ := funext fun j ↦
        Fin.lastCases ((h₁ v₁ hv1).trans (h₂ v₂ hv2).symm) (fun i ↦ (congrFun h12 i).symm) j
      exact ⟨v₁, hv1, heq ▸ hv2⟩
    have hne_sc : ∀ {b} {a c : BCDCVertex (k + 3)}, isBCDCSub b a → isBCDCCross c → a ≠ c := by
      intro b a c ha hc heq; subst heq
      cases b
      · rcases hc.2 with ⟨v, hv, hvt⟩; exact Bool.false_ne_true ((ha v hv).symm.trans hvt)
      · rcases hc.1 with ⟨v, hv, hvf⟩; exact Bool.false_ne_true (hvf.symm.trans (ha v hv))
    have hcross_eq : isBCDCCross e₁ → isBCDCCross e₂ →
        (∃ v, v ∈ (e₁ : Sym2 (Fin (k + 3) → Bool)) ∧ v ∈ (e₂ : Sym2 (Fin (k + 3) → Bool))) →
        e₁ = e₂ := by
      intro hc1 hc2 ⟨w, hw1, hw2⟩
      rcases e₁ with ⟨a, ha⟩; rcases e₂ with ⟨b, hb⟩
      induction a using Sym2.ind with | _ u₁ v₁ =>
      induction b using Sym2.ind with | _ u₂ v₂ =>
      have ha' : (crossedCubeGraph (k + 3)).Adj u₁ v₁ := (crossedCubeGraph (k + 3)).mem_edgeSet.1 ha
      have hb' : (crossedCubeGraph (k + 3)).Adj u₂ v₂ := (crossedCubeGraph (k + 3)).mem_edgeSet.1 hb
      have hd : ∀ (x y : Fin (k + 3) → Bool) (h : s(x, y) ∈ (crossedCubeGraph (k + 3)).edgeSet),
          isBCDCCross ⟨s(x, y), h⟩ → x (Fin.last (k + 2)) ≠ y (Fin.last (k + 2)) := by
        rintro x y _ ⟨⟨p, hp, hpf⟩, ⟨q, hq, hqt⟩⟩ hEq
        rcases Sym2.mem_iff.1 hp with rfl | rfl <;> rcases Sym2.mem_iff.1 hq with rfl | rfl <;>
          simp_all
      have hd1 := hd u₁ v₁ ha hc1
      have hd2 := hd u₂ v₂ hb hc2
      apply Subtype.ext; dsimp
      rcases Sym2.mem_iff.1 hw1 with rfl | rfl <;> rcases Sym2.mem_iff.1 hw2 with hwu | hwv
      · subst hwu
        have hvv : v₁ = v₂ :=
          crossedCubeGraph_eq_of_adj_last_ne ha' hb' (Ne.symm hd1) (Ne.symm hd2)
        rw [hvv]
      · subst hwv
        have hvu : v₁ = u₂ := crossedCubeGraph_eq_of_adj_last_ne ha' hb'.symm (Ne.symm hd1) hd2
        rw [hvu, Sym2.eq_swap]
      · subst hwu
        have huv : u₁ = v₂ := crossedCubeGraph_eq_of_adj_last_ne ha'.symm hb' hd1 (Ne.symm hd2)
        rw [huv, Sym2.eq_swap]
      · subst hwv
        have huu : u₁ = u₂ := crossedCubeGraph_eq_of_adj_last_ne ha'.symm hb'.symm hd1 hd2
        rw [huu]
    rw [lineGraph_adj_iff_exists]
    constructor
    · rintro (⟨h₁, h₂, hadj⟩ | ⟨h₁, h₂, hadj⟩ | ⟨h₁, h₂, c, hc2, _, hc1⟩ |
        ⟨h₁, h₂, c, hc1, _, hc2⟩ | ⟨h₁, h₂, d, hd2, _, hd1⟩ | ⟨h₁, h₂, d, hd1, _, hd2⟩)
      · rw [bcdcAdj_iff_lineGraph (k + 2), lineGraph_adj_iff_exists] at hadj
        exact ⟨fun h ↦ hadj.1 ((hproj_eq h₁ h₂).2 h), (hproj_mem h₁ h₂).1 hadj.2⟩
      · rw [bcdcAdj_iff_lineGraph (k + 2), lineGraph_adj_iff_exists] at hadj
        exact ⟨fun h ↦ hadj.1 ((hproj_eq h₁ h₂).2 h), (hproj_mem h₁ h₂).1 hadj.2⟩
      · exact ⟨hne_sc h₁ h₂, ⟨c, hc1, hc2⟩⟩
      · exact ⟨(hne_sc h₂ h₁).symm, ⟨c, hc1, hc2⟩⟩
      · exact ⟨hne_sc h₁ h₂, ⟨d, hd1, hd2⟩⟩
      · exact ⟨(hne_sc h₂ h₁).symm, ⟨d, hd1, hd2⟩⟩
    · rintro ⟨hne, v, hv1, hv2⟩
      rcases htrich e₁ with h1f | h1t | h1c <;> rcases htrich e₂ with h2f | h2t | h2c
      · left; exact ⟨h1f, h2f, (bcdcAdj_iff_lineGraph (k + 2) _ _).2
          (lineGraph_adj_iff_exists.2 ⟨fun h ↦ hne ((hproj_eq h1f h2f).1 h),
            (hproj_mem h1f h2f).2 ⟨v, hv1, hv2⟩⟩)⟩
      · exact (Bool.false_ne_true ((h1f v hv1).symm.trans (h2t v hv2))).elim
      · exact Or.inr (Or.inr (Or.inl ⟨h1f, h2c, v, hv2, h1f v hv1, hv1⟩))
      · exact (Bool.false_ne_true ((h2f v hv2).symm.trans (h1t v hv1))).elim
      · right; left; exact ⟨h1t, h2t, (bcdcAdj_iff_lineGraph (k + 2) _ _).2
          (lineGraph_adj_iff_exists.2 ⟨fun h ↦ hne ((hproj_eq h1t h2t).1 h),
            (hproj_mem h1t h2t).2 ⟨v, hv1, hv2⟩⟩)⟩
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h1t, h2c, v, hv2, h1t v hv1, hv1⟩))))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h1c, h2f, v, hv1, h2f v hv2, hv2⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h1c, h2t, v, hv1, h2t v hv2, hv2⟩))))
      · exact (hne (hcross_eq h1c h2c ⟨v, hv1, hv2⟩)).elim

/-- The $n$-dimensional **BCDC graph** $B_n$, defined recursively on the edge set of $CQ_n$
from the $4$-cycle $B_2$ by joining $B_{n-1}^0$, $B_{n-1}^1$, and the cross-edge set $S_n$. -/
def bcdcGraph (n : ℕ) : SimpleGraph (BCDCVertex n) where
  Adj := bcdcAdj n
  symm := ⟨fun e₁ e₂ h ↦
    (bcdcAdj_iff_lineGraph n e₂ e₁).2 (((bcdcAdj_iff_lineGraph n e₁ e₂).1 h).symm)⟩
  loopless := ⟨fun e h ↦
    (crossedCubeGraph n).lineGraph.loopless.irrefl e ((bcdcAdj_iff_lineGraph n e e).1 h)⟩

/-- $B_n$ coincides with the line graph of the crossed cube $CQ_n$ for every `n : ℕ`. -/
theorem bcdcGraph_eq_lineGraph (n : ℕ) :
    bcdcGraph n = (crossedCubeGraph n).lineGraph := by
  ext e₁ e₂; exact bcdcAdj_iff_lineGraph n e₁ e₂

/-- Graph isomorphism between `bcdcGraph n` and `(crossedCubeGraph n).lineGraph`. -/
def bcdcGraphIsoLineGraph (n : ℕ) :
    bcdcGraph n ≃g (crossedCubeGraph n).lineGraph where
  toEquiv := Equiv.refl _
  map_rel_iff' := by rw [bcdcGraph_eq_lineGraph n]; intro _ _; rfl

/-- Adjacency characterization of `bcdcGraph n`: two edges of $CQ_n$ are adjacent in $B_n$
iff they are distinct and share an endpoint. -/
@[simp, grind =]
theorem bcdcGraph_adj_iff {n : ℕ} {e₁ e₂ : BCDCVertex n} :
    (bcdcGraph n).Adj e₁ e₂ ↔
      e₁ ≠ e₂ ∧ ∃ v, v ∈ (e₁ : Sym2 (Fin n → Bool)) ∧ v ∈ (e₂ : Sym2 (Fin n → Bool)) := by
  change bcdcAdj n e₁ e₂ ↔ _
  rw [bcdcAdj_iff_lineGraph, lineGraph_adj_iff_exists]

/-- Decidability of adjacency in `bcdcGraph n`. -/
instance instDecidableRelBcdcGraphAdj (n : ℕ) :
    DecidableRel (bcdcGraph n).Adj := fun e₁ e₂ ↦
  decidable_of_iff
    (e₁ ≠ e₂ ∧ ∃ v, v ∈ (e₁ : Sym2 (Fin n → Bool)) ∧ v ∈ (e₂ : Sym2 (Fin n → Bool)))
    bcdcGraph_adj_iff.symm

/-! ### 2. Order, Degree, Size, and Connectivity Invariants of $B_n$ -/

private theorem card_fin_bool (n : ℕ) : Fintype.card (Fin n → Bool) = 2 ^ n := by simp

/-- For `1 ≤ n`, $B_n$ has `n * 2 ^ (n - 1)` vertices. -/
theorem card_bcdcVertex {n : ℕ} (hn : 1 ≤ n) :
    Fintype.card (BCDCVertex n) = n * 2 ^ (n - 1) := by
  have hcard_eq : Fintype.card (BCDCVertex n) = #((crossedCubeGraph n).edgeFinset) := by
    rw [← Set.toFinset_card]; congr 1
  have hhand := (crossedCubeGraph n).sum_degrees_eq_twice_card_edges
  have hsum : ∑ v : Fin n → Bool, (crossedCubeGraph n).degree v = n * 2 ^ n := by
    simp only [degree_crossedCubeGraph, Finset.sum_const, Finset.card_univ, card_fin_bool,
      smul_eq_mul]
    rw [mul_comm]
  have hpow : 2 ^ n = 2 * 2 ^ (n - 1) := by
    cases n with | zero => omega | succ m => simp [pow_succ']
  rw [hsum, hpow] at hhand
  rw [hcard_eq]
  linarith

/-- Every vertex of $B_n$ (`2 ≤ n`) has degree `2 * n - 2`. -/
theorem degree_bcdcGraph {n : ℕ} (hn : 2 ≤ n) (e : BCDCVertex n) :
    (bcdcGraph n).degree e = 2 * n - 2 := by
  rw [← card_neighborFinset_eq_degree]
  rcases e with ⟨e, he⟩; induction e using Sym2.ind with | _ u v =>
  have huv : (crossedCubeGraph n).Adj u v := he
  let f : (Fin n → Bool) → (Fin n → Bool) → Sym2 (Fin n → Bool) := fun a x ↦ s(a, x)
  let N₁ := (((crossedCubeGraph n).neighborFinset u).erase v).image (f u)
  let N₂ := (((crossedCubeGraph n).neighborFinset v).erase u).image (f v)
  have hval : ((bcdcGraph n).neighborFinset ⟨s(u, v), he⟩).image Subtype.val = N₁ ∪ N₂ := by
    ext e'; induction e' using Sym2.ind with | _ x y =>
    simp only [Finset.mem_image, mem_neighborFinset, bcdcGraph_adj_iff, Finset.mem_union,
      N₁, N₂, Finset.mem_erase, f]
    constructor
    · rintro ⟨⟨a, ha⟩, ⟨hne, w, hw1, hw2⟩, rfl⟩
      rcases Sym2.mem_iff.1 hw1 with rfl | rfl <;> rcases Sym2.mem_iff.1 hw2 with rfl | rfl
      · exact Or.inl ⟨y, ⟨fun h ↦ hne (Subtype.ext (by simp [h])), ha⟩, rfl⟩
      · exact Or.inl ⟨x, ⟨fun h ↦ hne (Subtype.ext (by simp [h, Sym2.eq_swap])), ha.symm⟩,
          Sym2.eq_swap⟩
      · exact Or.inr ⟨y, ⟨fun h ↦ hne (Subtype.ext (by simp [h, Sym2.eq_swap])), ha⟩, rfl⟩
      · exact Or.inr ⟨x, ⟨fun h ↦ hne (Subtype.ext (by simp [h])), ha.symm⟩, Sym2.eq_swap⟩
    · rintro (⟨z, ⟨hzv, huz⟩, hxy⟩ | ⟨z, ⟨hzu, hvz⟩, hxy⟩)
      · refine ⟨⟨s(u, z), huz⟩, ⟨fun heq ↦ ?_, u, Sym2.mem_mk_left _ _, Sym2.mem_mk_left _ _⟩, hxy⟩
        rcases Sym2.eq_iff.1 (congrArg Subtype.val heq) with ⟨_, h1⟩ | ⟨_, h2⟩
        · exact hzv h1.symm
        · exact huv.ne h2.symm
      · refine ⟨⟨s(v, z), hvz⟩, ⟨fun heq ↦ ?_, v, Sym2.mem_mk_right _ _, Sym2.mem_mk_left _ _⟩, hxy⟩
        rcases Sym2.eq_iff.1 (congrArg Subtype.val heq) with ⟨h1, _⟩ | ⟨h1, h2⟩
        · exact huv.ne h1
        · exact hzu h1.symm
  have hdisj : Disjoint N₁ N₂ := Finset.disjoint_left.2 fun e' h1 h2 ↦ by
    rcases Finset.mem_image.1 h1 with ⟨x, _, rfl⟩
    rcases Finset.mem_image.1 h2 with ⟨y, _, hxy⟩
    rcases Sym2.eq_iff.1 hxy with ⟨hvu, _⟩ | ⟨hvy, _⟩
    · exact huv.ne hvu.symm
    · exact (Finset.mem_erase.1 (by assumption)).1 hvy.symm
  have hinj : ∀ a, Function.Injective (f a) := fun a x y h ↦
    (Sym2.eq_iff.1 h).elim (fun h ↦ h.2) (fun h ↦ h.2.trans h.1)
  have hN1 : N₁.card = n - 1 := by
    rw [Finset.card_image_of_injective _ (hinj u),
      Finset.card_erase_of_mem ((mem_neighborFinset _ _ _).2 huv),
      card_neighborFinset_eq_degree, degree_crossedCubeGraph]
  have hN2 : N₂.card = n - 1 := by
    rw [Finset.card_image_of_injective _ (hinj v),
      Finset.card_erase_of_mem ((mem_neighborFinset _ _ _).2 huv.symm),
      card_neighborFinset_eq_degree, degree_crossedCubeGraph]
  have hcard : ((bcdcGraph n).neighborFinset ⟨s(u, v), he⟩).card = (N₁ ∪ N₂).card := by
    rw [← hval, Finset.card_image_of_injective _ Subtype.val_injective]
  rw [hcard, Finset.card_union_of_disjoint hdisj, hN1, hN2]; omega

/-- $B_n$ is `(2 * n - 2)`-regular for every `2 ≤ n`. -/
theorem isRegularOfDegree_bcdcGraph {n : ℕ} (hn : 2 ≤ n) :
    (bcdcGraph n).IsRegularOfDegree (2 * n - 2) :=
  degree_bcdcGraph hn

/-- For `2 ≤ n`, $B_n$ has `n * (n - 1) * 2 ^ (n - 1)` edges. -/
theorem card_edgeFinset_bcdcGraph {n : ℕ} (hn : 2 ≤ n) :
    #((bcdcGraph n).edgeFinset) = n * (n - 1) * 2 ^ (n - 1) := by
  have hhand := (bcdcGraph n).sum_degrees_eq_twice_card_edges
  have hsum : ∑ e : BCDCVertex n, (bcdcGraph n).degree e = (2 * n - 2) * (n * 2 ^ (n - 1)) := by
    rw [Finset.sum_congr rfl (fun e _ ↦ degree_bcdcGraph hn e), Finset.sum_const, Finset.card_univ,
      card_bcdcVertex (by omega), smul_eq_mul, mul_comm]
  rw [hsum] at hhand
  have hmul : (2 * n - 2) * (n * 2 ^ (n - 1)) = 2 * (n * (n - 1) * 2 ^ (n - 1)) := by
    cases n with
    | zero => omega
    | succ m =>
      have : 2 * (m + 1) - 2 = 2 * m := by omega
      rw [this, Nat.add_sub_cancel]; ring
  linarith

private theorem two_mul_le_card_bcdcVertex {n : ℕ} (hn : 2 ≤ n) :
    2 * n ≤ Fintype.card (BCDCVertex n) := by
  rw [card_bcdcVertex (by omega)]
  have h2pow : 2 ≤ 2 ^ (n - 1) :=
    (by decide : 2 = 2 ^ 1).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  nlinarith

/-- For `2 ≤ n`, $B_n$ is not a complete graph. -/
theorem bcdcGraph_ne_top {n : ℕ} (hn : 2 ≤ n) : bcdcGraph n ≠ ⊤ := by
  intro htop
  have hle := two_mul_le_card_bcdcVertex hn
  obtain ⟨e⟩ := Fintype.card_pos_iff.1 (by omega : 0 < Fintype.card (BCDCVertex n))
  have hdeg1 := degree_bcdcGraph hn e
  have hdeg2 : (bcdcGraph n).degree e = Fintype.card (BCDCVertex n) - 1 := by
    rw [← card_neighborFinset_eq_degree]
    have hset : (bcdcGraph n).neighborFinset e = Finset.univ.erase e := by
      ext x; simp [htop, ne_comm]
    rw [hset, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
  omega

private theorem cutEdgeFinset_le_encard_of_subset {n : ℕ} {S : Set (BCDCVertex n)}
    {U : Finset (Fin n → Bool)}
    (hU : ∀ e ∈ (crossedCubeGraph n).cutEdgeFinset U,
      ∃ h : e ∈ (crossedCubeGraph n).edgeSet, (⟨e, h⟩ : BCDCVertex n) ∈ S) :
    (#((crossedCubeGraph n).cutEdgeFinset U) : ℕ∞) ≤ S.encard := by
  let P : Set (BCDCVertex n) :=
    (Subtype.val : BCDCVertex n → Sym2 (Fin n → Bool)) ⁻¹'
      (((crossedCubeGraph n).cutEdgeFinset U : Finset _) : Set _)
  have hsub : P ⊆ S := by rintro ⟨e, he⟩ hmem; obtain ⟨_, hmemS⟩ := hU e hmem; exact hmemS
  have himg : Subtype.val '' P = (((crossedCubeGraph n).cutEdgeFinset U : Finset _) : Set _) := by
    ext e
    simp only [P, Set.mem_image, Set.mem_preimage, Finset.mem_coe, Subtype.exists,
      exists_and_right, exists_eq_right]
    exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨mem_edgeFinset.1 ((mem_edgeBoundaryFinset _).1 h).1, h⟩⟩
  have hcard : P.encard = (#((crossedCubeGraph n).cutEdgeFinset U) : ℕ∞) := by
    rw [← Subtype.val_injective.encard_image P, himg, Set.encard_coe_eq_coe_finsetCard]
  exact hcard ▸ Set.encard_le_encard hsub

private theorem exists_disjoint_cutEdge_subset_of_not_preconnected {n : ℕ}
    {S : Set (BCDCVertex n)} (hnp : ¬ ((bcdcGraph n).induce Sᶜ).Preconnected)
    {k : ℕ} (hcomp : ∀ C : ((bcdcGraph n).induce Sᶜ).ConnectedComponent,
      (k : ℕ∞) ≤ C.supp.encard) :
    ∃ A B : Finset (Fin n → Bool),
      Disjoint A B ∧
      (k = 1 → 2 ≤ A.card ∧ 2 ≤ B.card) ∧
      (k = 2 → 3 ≤ A.card ∧ 3 ≤ B.card) ∧
      (∀ e ∈ (crossedCubeGraph n).cutEdgeFinset A,
        ∃ h : e ∈ (crossedCubeGraph n).edgeSet, (⟨e, h⟩ : BCDCVertex n) ∈ S) ∧
      (∀ e ∈ (crossedCubeGraph n).cutEdgeFinset B,
        ∃ h : e ∈ (crossedCubeGraph n).edgeSet, (⟨e, h⟩ : BCDCVertex n) ∈ S) := by
  classical
  have hex : ∃ x y : ↑(Sᶜ : Set (BCDCVertex n)), ¬ ((bcdcGraph n).induce Sᶜ).Reachable x y := by
    by_contra hall; push Not at hall; exact hnp hall
  obtain ⟨x₀, y₀, hxy₀⟩ := hex
  let C₀ := ((bcdcGraph n).induce Sᶜ).connectedComponentMk x₀
  let E₁ : Finset (BCDCVertex n) := Finset.univ.filter fun e ↦
    ∃ he : e ∈ Sᶜ, ((bcdcGraph n).induce Sᶜ).connectedComponentMk ⟨e, he⟩ = C₀
  let E₂ : Finset (BCDCVertex n) := Finset.univ.filter fun e ↦
    ∃ he : e ∈ Sᶜ, ((bcdcGraph n).induce Sᶜ).connectedComponentMk ⟨e, he⟩ ≠ C₀
  let A : Finset (Fin n → Bool) := Finset.univ.filter fun v ↦ ∃ e ∈ E₁, v ∈ (e : Sym2 _)
  let B : Finset (Fin n → Bool) := Finset.univ.filter fun v ↦ ∃ e ∈ E₂, v ∈ (e : Sym2 _)
  have hno_adj : ∀ e₁ ∈ E₁, ∀ e₂ ∈ E₂, ¬ (bcdcGraph n).Adj e₁ e₂ := by
    intro e₁ he₁ e₂ he₂ hadj
    obtain ⟨h1, hc1⟩ := (Finset.mem_filter.1 he₁).2
    obtain ⟨h2, hc2⟩ := (Finset.mem_filter.1 he₂).2
    exact hc2 ((ConnectedComponent.eq.2 (Adj.reachable (G := (bcdcGraph n).induce Sᶜ)
      (u := ⟨e₁, h1⟩) (v := ⟨e₂, h2⟩) hadj)).symm.trans hc1)
  have hdisj : Disjoint A B := Finset.disjoint_left.2 fun v hvA hvB ↦ by
    obtain ⟨e₁, he₁, hve₁⟩ := (Finset.mem_filter.1 hvA).2
    obtain ⟨e₂, he₂, hve₂⟩ := (Finset.mem_filter.1 hvB).2
    have hne : e₁ ≠ e₂ := fun h ↦ by
      subst h; exact (Finset.mem_filter.1 he₂).2.2 (Finset.mem_filter.1 he₁).2.2
    exact hno_adj e₁ he₁ e₂ he₂ (bcdcGraph_adj_iff.2 ⟨hne, v, hve₁, hve₂⟩)
  have hcutA : ∀ e ∈ (crossedCubeGraph n).cutEdgeFinset A,
      ∃ h : e ∈ (crossedCubeGraph n).edgeSet, (⟨e, h⟩ : BCDCVertex n) ∈ S := by
    intro e he
    have heE : e ∈ (crossedCubeGraph n).edgeSet :=
      mem_edgeFinset.1 ((mem_edgeBoundaryFinset _).1 he).1
    refine ⟨heE, ?_⟩
    by_contra hnotS
    obtain ⟨⟨u, huA, hue⟩, ⟨v, hvA, hve⟩⟩ := ((mem_edgeBoundaryFinset _).1 he).2
    let ev : BCDCVertex n := ⟨e, heE⟩
    by_cases hC : ((bcdcGraph n).induce Sᶜ).connectedComponentMk ⟨ev, hnotS⟩ = C₀
    · exact hvA (Finset.mem_filter.2 ⟨Finset.mem_univ _, ev,
        Finset.mem_filter.2 ⟨Finset.mem_univ _, hnotS, hC⟩, hve⟩)
    · obtain ⟨e₁, he₁, hue₁⟩ := (Finset.mem_filter.1 huA).2
      have hne : e₁ ≠ ev := fun h ↦ by subst h; exact hC (Finset.mem_filter.1 he₁).2.2
      exact hno_adj e₁ he₁ ev (Finset.mem_filter.2 ⟨Finset.mem_univ _, hnotS, hC⟩)
        (bcdcGraph_adj_iff.2 ⟨hne, u, hue₁, hue⟩)
  have hcutB : ∀ e ∈ (crossedCubeGraph n).cutEdgeFinset B,
      ∃ h : e ∈ (crossedCubeGraph n).edgeSet, (⟨e, h⟩ : BCDCVertex n) ∈ S := by
    intro e he
    have heE : e ∈ (crossedCubeGraph n).edgeSet :=
      mem_edgeFinset.1 ((mem_edgeBoundaryFinset _).1 he).1
    refine ⟨heE, ?_⟩
    by_contra hnotS
    obtain ⟨⟨u, huB, hue⟩, ⟨v, hvB, hve⟩⟩ := ((mem_edgeBoundaryFinset _).1 he).2
    let ev : BCDCVertex n := ⟨e, heE⟩
    by_cases hC : ((bcdcGraph n).induce Sᶜ).connectedComponentMk ⟨ev, hnotS⟩ = C₀
    · obtain ⟨e₂, he₂, hue₂⟩ := (Finset.mem_filter.1 huB).2
      have hne : ev ≠ e₂ := fun h ↦ by subst h; exact (Finset.mem_filter.1 he₂).2.2 hC
      exact hno_adj ev (Finset.mem_filter.2 ⟨Finset.mem_univ _, hnotS, hC⟩) e₂ he₂
        (bcdcGraph_adj_iff.2 ⟨hne, u, hue, hue₂⟩)
    · exact hvB (Finset.mem_filter.2 ⟨Finset.mem_univ _, ev,
        Finset.mem_filter.2 ⟨Finset.mem_univ _, hnotS, hC⟩, hve⟩)
  have hverts1 : ∀ (E : Finset (BCDCVertex n)) (Vset : Finset (Fin n → Bool)),
      (∀ v, v ∈ Vset ↔ ∃ e ∈ E, v ∈ (e : Sym2 _)) → 1 ≤ E.card → 2 ≤ Vset.card := by
    intro E Vset hV hE
    obtain ⟨⟨e, he⟩, heE⟩ := Finset.card_pos.1 (by omega : 0 < E.card)
    induction e using Sym2.ind with | _ u v =>
    have huv : (crossedCubeGraph n).Adj u v := (crossedCubeGraph n).mem_edgeSet.1 he
    have hsub : ({u, v} : Finset (Fin n → Bool)) ⊆ Vset := fun x hx ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with hx | hx
      · rw [hx]; exact (hV u).2 ⟨⟨s(u, v), he⟩, heE, Sym2.mem_mk_left _ _⟩
      · rw [hx]; exact (hV v).2 ⟨⟨s(u, v), he⟩, heE, Sym2.mem_mk_right _ _⟩
    exact (Finset.card_pair huv.ne) ▸ Finset.card_le_card hsub
  have hverts2 : ∀ (E : Finset (BCDCVertex n)) (Vset : Finset (Fin n → Bool)),
      (∀ v, v ∈ Vset ↔ ∃ e ∈ E, v ∈ (e : Sym2 _)) → 2 ≤ E.card → 3 ≤ Vset.card := by
    intro E Vset hV hE
    obtain ⟨⟨a, ha⟩, he₁, ⟨b, hb⟩, he₂, hne⟩ := Finset.one_lt_card.1 (by omega : 1 < E.card)
    induction a using Sym2.ind with | _ u₁ v₁ =>
    induction b using Sym2.ind with | _ u₂ v₂ =>
    have ha' : (crossedCubeGraph n).Adj u₁ v₁ := (crossedCubeGraph n).mem_edgeSet.1 ha
    have hb' : (crossedCubeGraph n).Adj u₂ v₂ := (crossedCubeGraph n).mem_edgeSet.1 hb
    have hex3 : ∃ w ∈ Vset, w ≠ u₁ ∧ w ≠ v₁ := by
      by_cases h1 : u₂ ≠ u₁ ∧ u₂ ≠ v₁
      · exact ⟨u₂, (hV u₂).2 ⟨⟨s(u₂, v₂), hb⟩, he₂, Sym2.mem_mk_left _ _⟩, h1.1, h1.2⟩
      · by_cases h2 : v₂ ≠ u₁ ∧ v₂ ≠ v₁
        · exact ⟨v₂, (hV v₂).2 ⟨⟨s(u₂, v₂), hb⟩, he₂, Sym2.mem_mk_right _ _⟩, h2.1, h2.2⟩
        · exfalso; apply hne; apply Subtype.ext; dsimp
          push Not at h1 h2
          by_cases hu : u₂ = u₁
          · by_cases hv : v₂ = u₁
            · exact (hb'.ne (hu.trans hv.symm)).elim
            · rw [hu, h2 hv]
          · by_cases hv : v₂ = u₁
            · rw [h1 hu, hv, Sym2.eq_swap]
            · exact (hb'.ne ((h1 hu).trans (h2 hv).symm)).elim
    obtain ⟨w, hw, hwu1, hwv1⟩ := hex3
    have hsub : ({w, u₁, v₁} : Finset (Fin n → Bool)) ⊆ Vset := fun x hx ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with hx | hx | hx
      · rw [hx]; exact hw
      · rw [hx]; exact (hV u₁).2 ⟨⟨s(u₁, v₁), ha⟩, he₁, Sym2.mem_mk_left _ _⟩
      · rw [hx]; exact (hV v₁).2 ⟨⟨s(u₁, v₁), ha⟩, he₁, Sym2.mem_mk_right _ _⟩
    exact (Finset.card_eq_three.2 ⟨w, u₁, v₁, hwu1, hwv1, ha'.ne, rfl⟩) ▸ Finset.card_le_card hsub
  have hE1_ge : k ≤ E₁.card := by
    have hsub : (Subtype.val '' C₀.supp : Set (BCDCVertex n)) ⊆ (E₁ : Set (BCDCVertex n)) := by
      rintro _ ⟨⟨e, he⟩, hxC, rfl⟩; exact Finset.mem_filter.2 ⟨Finset.mem_univ _, he, hxC⟩
    have hle : (k : ℕ∞) ≤ (E₁.card : ℕ∞) := by
      calc (k : ℕ∞) ≤ C₀.supp.encard := hcomp C₀
        _ = (Subtype.val '' C₀.supp).encard := (Subtype.val_injective.encard_image _).symm
        _ ≤ (E₁ : Set (BCDCVertex n)).encard := Set.encard_le_encard hsub
        _ = (E₁.card : ℕ∞) := Set.encard_coe_eq_coe_finsetCard E₁
    exact_mod_cast hle
  have hE2_ge : k ≤ E₂.card := by
    let D₀ := ((bcdcGraph n).induce Sᶜ).connectedComponentMk y₀
    have hneCD : D₀ ≠ C₀ := fun h ↦ hxy₀ (ConnectedComponent.eq.1 h.symm)
    have hsub : (Subtype.val '' D₀.supp : Set (BCDCVertex n)) ⊆ (E₂ : Set (BCDCVertex n)) := by
      rintro _ ⟨⟨e, he⟩, hxD, rfl⟩
      have hxe : ((bcdcGraph n).induce Sᶜ).connectedComponentMk ⟨e, he⟩ = D₀ := hxD
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, he, hxe.symm ▸ hneCD⟩
    have hle : (k : ℕ∞) ≤ (E₂.card : ℕ∞) := by
      calc (k : ℕ∞) ≤ D₀.supp.encard := hcomp D₀
        _ = (Subtype.val '' D₀.supp).encard := (Subtype.val_injective.encard_image _).symm
        _ ≤ (E₂ : Set (BCDCVertex n)).encard := Set.encard_le_encard hsub
        _ = (E₂.card : ℕ∞) := Set.encard_coe_eq_coe_finsetCard E₂
    exact_mod_cast hle
  exact ⟨A, B, hdisj,
    fun hk ↦ by subst hk; exact ⟨hverts1 E₁ A (fun v ↦ by simp [A]) hE1_ge,
      hverts1 E₂ B (fun v ↦ by simp [B]) hE2_ge⟩,
    fun hk ↦ by subst hk; exact ⟨hverts2 E₁ A (fun v ↦ by simp [A]) hE1_ge,
      hverts2 E₂ B (fun v ↦ by simp [B]) hE2_ge⟩,
    hcutA, hcutB⟩

/-- For `2 ≤ n`, $B_n$ is `(2 * n - 2)`-vertex-connected. -/
theorem isVertexConnected_bcdcGraph {n : ℕ} (hn : 2 ≤ n) :
    (bcdcGraph n).IsVertexConnected ((2 * n - 2 : ℕ) : ℕ∞) := by
  rw [isVertexConnected_iff]
  constructor
  · rw [ENat.card_eq_coe_fintype_card]
    have := two_mul_le_card_bcdcVertex hn
    exact_mod_cast (by omega : 2 * n - 2 + 1 ≤ Fintype.card (BCDCVertex n))
  · intro S hS
    by_contra hnp
    obtain ⟨A, B, hdisj, h1, _, hcutA, hcutB⟩ :=
      exists_disjoint_cutEdge_subset_of_not_preconnected hnp (k := 1) fun C ↦ by
        simpa using Set.one_le_encard_iff_nonempty.2 C.nonempty_supp
    obtain ⟨hA2, hB2⟩ := h1 rfl
    have hAB : A.card + B.card ≤ 2 ^ n := by
      rw [← Finset.card_union_of_disjoint hdisj, ← card_fin_bool n]; exact Finset.card_le_univ _
    have hpow : 2 ^ n = 2 * 2 ^ (n - 1) := by
      cases n with | zero => omega | succ m => simp [pow_succ']
    have hge : ((2 * n - 2 : ℕ) : ℕ∞) ≤ S.encard := by
      by_cases hAh : A.card ≤ 2 ^ (n - 1)
      · exact (Nat.cast_le.2 (card_cutEdgeFinset_crossedCubeGraph_ge_of_two hn hA2 hAh)).trans
          (cutEdgeFinset_le_encard_of_subset hcutA)
      · exact
          (Nat.cast_le.2
            (card_cutEdgeFinset_crossedCubeGraph_ge_of_two hn hB2 (by omega))).trans
            (cutEdgeFinset_le_encard_of_subset hcutB)
    exact (lt_of_le_of_lt hge hS).false

/-- For `2 ≤ n`, $B_n$ is connected. -/
theorem connected_bcdcGraph {n : ℕ} (hn : 2 ≤ n) : (bcdcGraph n).Connected := by
  have h1 : (bcdcGraph n).IsVertexConnected 1 :=
    (isVertexConnected_bcdcGraph hn).anti (by exact_mod_cast (by omega : 1 ≤ 2 * n - 2))
  exact (isVertexConnected_one.1 h1).1

/-- For `2 ≤ n`, the vertex connectivity of $B_n$ is `2 * n - 2`. -/
theorem vertexConnectivity_bcdcGraph {n : ℕ} (hn : 2 ≤ n) :
    (bcdcGraph n).vertexConnectivity = (2 * n - 2 : ℕ) := by
  have hne : Nonempty (BCDCVertex n) := (connected_bcdcGraph hn).nonempty
  apply le_antisymm
  · obtain ⟨e⟩ := hne
    have hcut : (bcdcGraph n).IsVertexCut ((bcdcGraph n).neighborSet e) := by
      rw [isVertexCut_iff_not_preconnected_or_subsingleton]
      left; intro hpre
      have hcard_lt : (insert e ((bcdcGraph n).neighborFinset e)).card <
          Fintype.card (BCDCVertex n) := by
        rw [Finset.card_insert_of_notMem (by simp), card_neighborFinset_eq_degree,
          degree_bcdcGraph hn]
        have := two_mul_le_card_bcdcVertex hn; omega
      have hex : ∃ w : BCDCVertex n, w ∉ insert e ((bcdcGraph n).neighborFinset e) := by
        by_contra hall; push Not at hall
        have := Finset.card_le_card (s := Finset.univ)
          (t := insert e ((bcdcGraph n).neighborFinset e)) fun w _ ↦ hall w
        rw [Finset.card_univ] at this; omega
      obtain ⟨w, hw⟩ := hex
      have hwe : w ≠ e := fun h ↦ hw (h ▸ Finset.mem_insert_self _ _)
      have hwN : w ∉ (bcdcGraph n).neighborSet e := fun h ↦
        hw (Finset.mem_insert_of_mem ((mem_neighborFinset _ _ _).2 h))
      obtain ⟨p⟩ := hpre ⟨e, by simp⟩ ⟨w, hwN⟩
      cases p with
      | nil => exact hwe rfl
      | @cons _ y _ hadj _ => exact y.property hadj
    have henc : ((bcdcGraph n).neighborSet e).encard = (2 * n - 2 : ℕ) := by
      rw [← coe_neighborFinset, Set.encard_coe_eq_coe_finsetCard,
        card_neighborFinset_eq_degree, degree_bcdcGraph hn]
    exact hcut.vertexConnectivity_le.trans henc.le
  · exact (isVertexConnected_iff_le_vertexConnectivity (2 * n - 2)).1
      (isVertexConnected_bcdcGraph hn)

/-- For `3 ≤ n`, the `0`-extra vertex connectivity of $B_n$ is `2 * n - 2`. -/
theorem extraVertexConnectivity_bcdcGraph_zero {n : ℕ} (hn : 3 ≤ n) :
    (bcdcGraph n).extraVertexConnectivity 0 = (2 * n - 2 : ℕ) := by
  rw [extraVertexConnectivity_zero_eq_vertexConnectivity (bcdcGraph_ne_top (by omega)),
    vertexConnectivity_bcdcGraph (by omega)]

/-- For `4 ≤ n`, the `1`-extra vertex connectivity of $B_n$ is `3 * n - 4`. -/
theorem extraVertexConnectivity_bcdcGraph_one {n : ℕ} (hn : 4 ≤ n) :
    (bcdcGraph n).extraVertexConnectivity 1 = (3 * n - 4 : ℕ) := by
  apply le_antisymm
  · let v : Fin n → Bool := fun _ ↦ false
    let u : Fin n → Bool := crossedCubeNbr n v ⟨0, by omega⟩
    let w : Fin n → Bool := crossedCubeNbr n v ⟨1, by omega⟩
    have huv : (crossedCubeGraph n).Adj u v := (crossedCubeNbr_adj n v ⟨0, by omega⟩).symm
    have hvw : (crossedCubeGraph n).Adj v w := crossedCubeNbr_adj n v ⟨1, by omega⟩
    have huw : ¬ (crossedCubeGraph n).Adj u w := not_adj_of_adj_of_adj_crossedCubeGraph huv hvw
    have huw_ne : u ≠ w := fun h ↦ by
      have hval := congrArg Fin.val (crossedCubeNbr_dim_injective n v h); simp at hval
    let A : Finset (Fin n → Bool) := {u, v, w}
    have hA_card : A.card = 3 := Finset.card_eq_three.2 ⟨u, v, w, huv.ne, huw_ne, hvw.ne, rfl⟩
    let S : Set (BCDCVertex n) := {e | e.val ∈ (crossedCubeGraph n).cutEdgeFinset A}
    have hS_card : S.encard = (3 * n - 4 : ℕ) := by
      have himg :
          Subtype.val '' S = (((crossedCubeGraph n).cutEdgeFinset A : Finset _) : Set _) := by
        ext e
        simp only [S, Set.mem_image, Set.mem_ofPred_eq, Finset.mem_coe, Subtype.exists,
          exists_and_right, exists_eq_right]
        exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨mem_edgeFinset.1 ((mem_edgeBoundaryFinset _).1 h).1, h⟩⟩
      rw [← Subtype.val_injective.encard_image, himg, Set.encard_coe_eq_coe_finsetCard]
      congr 1
      have hsum := two_mul_card_internalEdgeFinset_add_card_edgeBoundaryFinset
        (crossedCubeGraph n) A
      have hdeg : ∑ x ∈ A, (crossedCubeGraph n).degree x = 3 * n := by
        simp only [degree_crossedCubeGraph, Finset.sum_const, hA_card, smul_eq_mul]
      have hint_eq : (crossedCubeGraph n).internalEdgeFinset A = {s(u, v), s(v, w)} := by
        ext e; induction e using Sym2.ind with | _ x y =>
        rw [mk_mem_internalEdgeFinset]; simp only [A, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨hadj, rfl | rfl | rfl, rfl | rfl | rfl⟩ <;>
            first | exact (hadj.ne rfl).elim | exact (huw hadj).elim | exact (huw hadj.symm).elim |
              exact Or.inl rfl | exact Or.inl Sym2.eq_swap | exact Or.inr rfl |
              exact Or.inr Sym2.eq_swap
        · rintro (h | h) <;> rcases Sym2.eq_iff.1 h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact ⟨huv, Or.inl rfl, Or.inr (Or.inl rfl)⟩
          · exact ⟨huv.symm, Or.inr (Or.inl rfl), Or.inl rfl⟩
          · exact ⟨hvw, Or.inr (Or.inl rfl), Or.inr (Or.inr rfl)⟩
          · exact ⟨hvw.symm, Or.inr (Or.inr rfl), Or.inr (Or.inl rfl)⟩
      have hpair_ne : s(u, v) ≠ s(v, w) := fun h ↦
        (Sym2.eq_iff.1 h).elim (fun h ↦ huv.ne h.1) (fun h ↦ huw_ne h.1)
      have hint_card : #((crossedCubeGraph n).internalEdgeFinset A) = 2 := by
        rw [hint_eq, Finset.card_pair hpair_ne]
      omega
    have hdeg_out : ∀ x ∉ A, 2 ≤ (((crossedCubeGraph n).neighborFinset x) \ A).card := by
      intro x hxA
      have hinter_le : (((crossedCubeGraph n).neighborFinset x) ∩ A).card ≤ 2 := by
        have hlt : (((crossedCubeGraph n).neighborFinset x) ∩ A).card < A.card := by
          refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2
            ⟨Finset.inter_subset_right, fun heq ↦ ?_⟩)
          have hu_in : u ∈ (crossedCubeGraph n).neighborFinset x ∩ A := by rw [heq]; simp [A]
          have hv_in : v ∈ (crossedCubeGraph n).neighborFinset x ∩ A := by rw [heq]; simp [A]
          exact not_adj_of_adj_of_adj_crossedCubeGraph
            ((mem_neighborFinset _ _ _).1 (Finset.mem_inter.1 hu_in).1) huv
            ((mem_neighborFinset _ _ _).1 (Finset.mem_inter.1 hv_in).1)
        omega
      have hpart := Finset.card_sdiff_add_card_inter ((crossedCubeGraph n).neighborFinset x) A
      rw [card_neighborFinset_eq_degree, degree_crossedCubeGraph] at hpart; omega
    let e₁ : BCDCVertex n := ⟨s(u, v), (crossedCubeGraph n).mem_edgeSet.2 huv⟩
    let e₂ : BCDCVertex n := ⟨s(v, w), (crossedCubeGraph n).mem_edgeSet.2 hvw⟩
    have he1_notS : e₁ ∉ S := fun h ↦ by
      obtain ⟨_, _, z, hzA, hze⟩ := (mem_edgeBoundaryFinset _).1 h
      rcases Sym2.mem_iff.1 hze with rfl | rfl <;> exact hzA (by simp [A])
    have he2_notS : e₂ ∉ S := fun h ↦ by
      obtain ⟨_, _, z, hzA, hze⟩ := (mem_edgeBoundaryFinset _).1 h
      rcases Sym2.mem_iff.1 hze with rfl | rfl <;> exact hzA (by simp [A])
    have he12_adj : ((bcdcGraph n).induce Sᶜ).Adj ⟨e₁, he1_notS⟩ ⟨e₂, he2_notS⟩ := by
      change (bcdcGraph n).Adj e₁ e₂
      refine bcdcGraph_adj_iff.2 ⟨fun h ↦ ?_, v, Sym2.mem_mk_right _ _, Sym2.mem_mk_left _ _⟩
      exact (Sym2.eq_iff.1 (congrArg Subtype.val h)).elim (fun h ↦ huv.ne h.1) (fun h ↦ huw_ne h.1)
    have hsplit_e : ∀ (e : BCDCVertex n), e ∉ S →
        (∀ x ∈ (e : Sym2 _), x ∈ A) ∨ (∀ x ∈ (e : Sym2 _), x ∉ A) := by
      intro e he; by_contra h; push Not at h
      obtain ⟨⟨x, hxe, hxA⟩, ⟨y, hye, hyA⟩⟩ := h
      exact he ((mem_edgeBoundaryFinset _).2 ⟨mem_edgeFinset.2 e.property, ⟨y, hyA, hye⟩, ⟨x, hxA,
          hxe⟩⟩)
    have hcut : (bcdcGraph n).IsExtraVertexCut 1 S := by
      rw [isExtraVertexCut_def]
      constructor
      · intro hpre
        have hAc_pos : 0 < (Finset.univ \ A).card := by
          rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, card_fin_bool, hA_card]
          have : 16 ≤ 2 ^ n :=
            (by decide : 16 = 2 ^ 4).trans_le (Nat.pow_le_pow_right (by decide) hn)
          omega
        obtain ⟨x, hx⟩ := Finset.card_pos.1 hAc_pos
        have hxA : x ∉ A := (Finset.mem_sdiff.1 hx).2
        have hpos_out : 0 < (((crossedCubeGraph n).neighborFinset x) \ A).card := by
          have := hdeg_out x hxA; omega
        obtain ⟨y, hy⟩ := Finset.card_pos.1 hpos_out
        obtain ⟨hxy, hyA⟩ := Finset.mem_sdiff.1 hy
        let e₃ : BCDCVertex n :=
          ⟨s(x, y), (crossedCubeGraph n).mem_edgeSet.2 ((mem_neighborFinset _ _ _).1 hxy)⟩
        have he3_notS : e₃ ∉ S := fun h ↦ by
          obtain ⟨_, ⟨z, hzA, hze⟩, _⟩ := (mem_edgeBoundaryFinset _).1 h
          rcases Sym2.mem_iff.1 hze with rfl | rfl <;> first | exact hxA hzA | exact hyA hzA
        have hpres : ∀ {a b : ↑(Sᶜ : Set (BCDCVertex n))},
            ((bcdcGraph n).induce Sᶜ).Reachable a b →
            (∀ z ∈ (a.val : Sym2 _), z ∈ A) → (∀ z ∈ (b.val : Sym2 _), z ∈ A) := by
          rintro a b ⟨p⟩
          induction p with
          | nil => exact id
          | @cons c d _ hadj _ ih =>
            intro hc
            obtain ⟨_, z, hzc, hzd⟩ := bcdcGraph_adj_iff.1 hadj
            exact ih ((hsplit_e d.val d.property).elim id fun hNone ↦ (hNone z hzd (hc z hzc)).elim)
        exact hxA (hpres (hpre ⟨e₁, he1_notS⟩ ⟨e₃, he3_notS⟩)
          (fun z hz ↦ (Sym2.mem_iff.1 hz).elim (fun h ↦ by simp [A, h]) (fun h ↦ by simp [A, h]))
          x (Sym2.mem_mk_left _ _))
      · intro C
        obtain ⟨⟨e, heS⟩, heC⟩ := C.nonempty_supp
        have htwo : ∃ f : ↑(Sᶜ : Set (BCDCVertex n)),
            f ≠ ⟨e, heS⟩ ∧ ((bcdcGraph n).induce Sᶜ).Adj ⟨e, heS⟩ f := by
          rcases hsplit_e e heS with hAll | hNone
          · rcases e with ⟨e', he'⟩; induction e' using Sym2.ind with | _ x y =>
            have hxy' : (crossedCubeGraph n).Adj x y := (crossedCubeGraph n).mem_edgeSet.1 he'
            have hxA := hAll x (Sym2.mem_mk_left _ _)
            have hyA := hAll y (Sym2.mem_mk_right _ _)
            have hcases : (⟨s(x, y), he'⟩ : BCDCVertex n) = e₁ ∨
                (⟨s(x, y), he'⟩ : BCDCVertex n) = e₂ := by
              simp only [A, Finset.mem_insert, Finset.mem_singleton] at hxA hyA
              rcases hxA with rfl | rfl | rfl <;> rcases hyA with rfl | rfl | rfl <;>
                first | exact (hxy'.ne rfl).elim | exact (huw hxy').elim |
                  exact (huw hxy'.symm).elim | exact Or.inl rfl | exact Or.inr rfl |
                  exact Or.inl (Subtype.ext Sym2.eq_swap) | exact Or.inr (Subtype.ext Sym2.eq_swap)
            rcases hcases with h1 | h2
            · refine ⟨⟨e₂, he2_notS⟩, fun heq ↦ he12_adj.ne (by simp [← h1, heq]), ?_⟩
              simpa [h1] using he12_adj
            · refine ⟨⟨e₁, he1_notS⟩, fun heq ↦ he12_adj.ne (by simp [← h2, heq]), ?_⟩
              simpa [h2] using he12_adj.symm
          · rcases e with ⟨e', he'⟩; induction e' using Sym2.ind with | _ x y =>
            have hxy' : (crossedCubeGraph n).Adj x y := (crossedCubeGraph n).mem_edgeSet.1 he'
            have hxA := hNone x (Sym2.mem_mk_left _ _)
            have h2 := hdeg_out x hxA
            have hex : ∃ z ∈ ((crossedCubeGraph n).neighborFinset x) \ A, z ≠ y := by
              have hcard : 0 < ((((crossedCubeGraph n).neighborFinset x) \ A).erase y).card := by
                by_cases hm : y ∈ ((crossedCubeGraph n).neighborFinset x) \ A
                · rw [Finset.card_erase_of_mem hm]; omega
                · rw [Finset.erase_eq_of_notMem hm]; omega
              obtain ⟨z, hz⟩ := Finset.card_pos.1 hcard
              exact ⟨z, (Finset.mem_erase.1 hz).2, (Finset.mem_erase.1 hz).1⟩
            obtain ⟨z, hz, hzy⟩ := hex
            obtain ⟨hxz, hzA⟩ := Finset.mem_sdiff.1 hz
            let f : BCDCVertex n :=
              ⟨s(x, z), (crossedCubeGraph n).mem_edgeSet.2 ((mem_neighborFinset _ _ _).1 hxz)⟩
            have hfS : f ∉ S := fun h ↦ by
              obtain ⟨_, ⟨p, hpA, hpf⟩, _⟩ := (mem_edgeBoundaryFinset _).1 h
              rcases Sym2.mem_iff.1 hpf with rfl | rfl <;> first | exact hxA hpA | exact hzA hpA
            have hne_ef : f ≠ ⟨s(x, y), he'⟩ := fun heq ↦
              (Sym2.eq_iff.1 (congrArg Subtype.val heq)).elim (fun h ↦ hzy h.2)
                (fun h ↦ hxy'.ne h.1)
            refine ⟨⟨f, hfS⟩, fun h ↦ hne_ef (congrArg Subtype.val h), ?_⟩
            change (bcdcGraph n).Adj ⟨s(x, y), he'⟩ f
            exact bcdcGraph_adj_iff.2 ⟨hne_ef.symm, x, Sym2.mem_mk_left _ _, Sym2.mem_mk_left _ _⟩
        obtain ⟨f, hfe, hadj⟩ := htwo
        have hfC : f ∈ C.supp := by
          change ((bcdcGraph n).induce Sᶜ).connectedComponentMk f = C
          rw [← heC, ConnectedComponent.eq]; exact hadj.reachable.symm
        have hsub : ({⟨e, heS⟩, f} : Set _) ⊆ C.supp := fun z hz ↦ by
          rcases hz with rfl | rfl <;> assumption
        have h2 : (1 + 1 : ℕ∞) = ({⟨e, heS⟩, f} : Set _).encard := by
          rw [Set.encard_pair hfe.symm]; norm_num
        exact h2.le.trans (Set.encard_le_encard hsub)
    exact (extraVertexConnectivity_le_encard hcut).trans hS_card.le
  · rw [le_extraVertexConnectivity_iff]
    intro S hS
    obtain ⟨hnp, hcomp⟩ := (isExtraVertexCut_def _ _ _).1 hS
    obtain ⟨A, B, hdisj, _, h2, hcutA, hcutB⟩ :=
      exists_disjoint_cutEdge_subset_of_not_preconnected hnp (k := 2) fun C ↦ by
        simpa [one_add_one_eq_two] using hcomp C
    obtain ⟨hA3, hB3⟩ := h2 rfl
    have hAB : A.card + B.card ≤ 2 ^ n := by
      rw [← Finset.card_union_of_disjoint hdisj, ← card_fin_bool n]; exact Finset.card_le_univ _
    have hpow : 2 ^ n = 2 * 2 ^ (n - 1) := by
      cases n with | zero => omega | succ m => simp [pow_succ']
    by_cases hAh : A.card ≤ 2 ^ (n - 1)
    · exact (Nat.cast_le.2 (card_cutEdgeFinset_crossedCubeGraph_ge_of_three hn hA3 hAh)).trans
        (cutEdgeFinset_le_encard_of_subset hcutA)
    · exact
        (Nat.cast_le.2
          (card_cutEdgeFinset_crossedCubeGraph_ge_of_three hn hB3 (by omega))).trans
          (cutEdgeFinset_le_encard_of_subset hcutB)

/-! ### 3. Non-Vacuity Witnesses -/

/-- Non-vacuity witness: $B_3$ has $12$ vertices, $24$ edges, and vertex connectivity $4$. -/
theorem card_bcdcVertex_three_witness :
    Fintype.card (BCDCVertex 3) = 12 ∧
      #((bcdcGraph 3).edgeFinset) = 24 ∧
      (bcdcGraph 3).vertexConnectivity = 4 :=
  ⟨by simpa using card_bcdcVertex (n := 3) (by decide),
    by simpa using card_edgeFinset_bcdcGraph (n := 3) (by decide),
    by simpa using vertexConnectivity_bcdcGraph (n := 3) (by decide)⟩

/-- Non-vacuity witness: $B_4$ has `0`-extra vertex connectivity `6` and `1`-extra vertex
connectivity `8`. -/
theorem extraVertexConnectivity_bcdcGraph_four_one_witness :
    (bcdcGraph 4).extraVertexConnectivity 0 = 6 ∧
      (bcdcGraph 4).extraVertexConnectivity 1 = 8 :=
  ⟨by simpa using extraVertexConnectivity_bcdcGraph_zero (n := 4) (by decide),
    by simpa using extraVertexConnectivity_bcdcGraph_one (n := 4) (by decide)⟩

end SimpleGraph

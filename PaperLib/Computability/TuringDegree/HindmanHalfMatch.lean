/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Computability.TuringDegree.BlockSeq

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Nat.BitIndices
import TauCeti.Computability.Primrec.Bitwise
import TauCeti.Computability.Primrec.List

/-!
# Effective Towsner Half-Matching (Lemmas 2.4–2.5)

This module formalizes the effective half-matching core (Lemmas 2.4 and 2.5) of Henry Towsner,
*A Simple Proof and Some Difficult Examples for Hindman's Theorem*, *Notre Dame Journal of Formal
Logic* **53** (2012), no. 1, 53–65, in binary block-sequence coordinates.

All definitions and theorems live in `namespace PaperLib.Computability` and are proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

- `HalfMatches`, `ValidFinSet`, `validFinSetBool`, `Lemma24GoodStep`, `NotCase1`: half-matching
  and block-extension predicates for Towsner Lemmas 2.4 and 2.5.
- `lemma24GoodStepCode`, `halfMatchSeqCode`: uniform `Z`-programs constructing a half-matched
  block sequence under `NotCase1` with zero extra Turing jumps (Lemma 2.4).
- `combineHalfMatchSet`, `lemma25SearchCode`: pigeonhole existence and uniform `Z.jump.jump`-
  program locating a valid finite set `(B, M)` satisfying `NotCase1 c B M` (Lemma 2.5).
-/

public section

open scoped Computability

namespace PaperLib.Computability

open Encodable Denumerable TauCeti.Oracle.Single

private lemma pfun_bind_some {α β : Type} (a : α) (f : α →. β) :
    (Part.some a >>= f) = f a :=
  Part.bind_some a (fun x ↦ f x)

/-! ### 1. Towsner Lemma 2.4: effective zero-jump half-matched block sequence -/

/-- A finite list `B` half-matches `s` under coloring `c` if some `b ∈ B` satisfies
`c s = c (b + s)`. -/
def HalfMatches (c : ℕ → ℕ) (B : List ℕ) (s : ℕ) : Prop :=
  ∃ b ∈ B, c s = c (b + s)

theorem halfMatches_iff {c : ℕ → ℕ} {B : List ℕ} {s : ℕ} :
    HalfMatches c B s ↔ ∃ b ∈ B, c s = c (b + s) := by rfl

/-- `ValidFinSet B M` asserts that `B` is a nonempty finite list of positive integers with all bits
strictly below `M`. -/
def ValidFinSet (B : List ℕ) (M : ℕ) : Prop :=
  B ≠ [] ∧ ∀ b ∈ B, 0 < b ∧ b < 2 ^ M

theorem validFinSet_iff {B : List ℕ} {M : ℕ} :
    ValidFinSet B M ↔ B ≠ [] ∧ ∀ b ∈ B, 0 < b ∧ b < 2 ^ M := by rfl

theorem ValidFinSet.pos_bound {B : List ℕ} {M : ℕ} (h : ValidFinSet B M) : 0 < M := by
  obtain ⟨b, hb⟩ := List.exists_mem_of_ne_nil B h.1
  obtain ⟨hbpos, hblt⟩ := h.2 b hb
  by_contra h0
  have hM0 : M = 0 := by omega
  rw [hM0, pow_zero] at hblt
  omega

/-- Decidable primitive recursive witness for `ValidFinSet`. -/
def validFinSetBool (B : List ℕ) (M : ℕ) : Bool :=
  decide (B ≠ []) && B.all fun b ↦ decide (0 < b) && decide (b < 2 ^ M)

theorem primrec₂_validFinSetBool : Primrec₂ validFinSetBool := by
  have hne : Primrec fun p : List ℕ × ℕ ↦ decide (p.1 ≠ []) :=
    (Primrec.not.comp (Primrec.beq.comp Primrec.fst (Primrec.const []))).of_eq fun p ↦ by
      cases p.1 <;> simp
  have hmem : Primrec₂ fun (p : List ℕ × ℕ) (b : ℕ) ↦ decide (0 < b) && decide (b < 2 ^ p.2) :=
    Primrec.and.comp
      ((PrimrecRel.decide (R := (· < ·)) Primrec.nat_lt).comp (Primrec.const 0) Primrec.snd)
      ((PrimrecRel.decide (R := (· < ·)) Primrec.nat_lt).comp Primrec.snd
        (Primrec.nat_pow.comp (Primrec.const 2) (Primrec.snd.comp Primrec.fst)))
  exact Primrec.and.comp hne (Primrec.list_all Primrec.fst hmem)

theorem validFinSetBool_eq_true_iff (B : List ℕ) (M : ℕ) :
    validFinSetBool B M = true ↔ ValidFinSet B M := by
  simp [validFinSetBool, ValidFinSet]

/-- One extension step in Towsner's Lemma 2.4: `s > 0` lies strictly above `M` and `D`, and `B`
half-matches `d + s` for every `d ∈ blockNU D`. -/
def Lemma24GoodStep (c : ℕ → ℕ) (B D : List ℕ) (M s : ℕ) : Prop :=
  0 < s ∧ 2 ^ max M (listBitBound D) ∣ s ∧ ∀ d ∈ blockNU D, HalfMatches c B (d + s)

/-- Failure of the first clause of Towsner's Lemma 2.4 for `(B, M)`. -/
def NotCase1 (c : ℕ → ℕ) (B : List ℕ) (M : ℕ) : Prop :=
  ∀ D : List ℕ, isBlockListAbove M D = true → ∃ s : ℕ, Lemma24GoodStep c B D M s

private lemma primrec_l24Queries :
    Primrec fun q : ℕ ↦
      let B : List ℕ := ofNat (List ℕ) q.unpair.1.unpair.1
      let D : List ℕ := ofNat (List ℕ) q.unpair.1.unpair.2.unpair.2
      let s : ℕ := q.unpair.2
      encode ((blockNU D).flatMap fun d ↦ (d + s) :: B.map fun b ↦ b + (d + s)) := by
  have hB : Primrec fun q : ℕ ↦ ofNat (List ℕ) q.unpair.1.unpair.1 :=
    (Primrec.ofNat (List ℕ)).comp
      (Primrec.fst.comp (Primrec.unpair.comp (Primrec.fst.comp Primrec.unpair)))
  have hD : Primrec fun q : ℕ ↦ ofNat (List ℕ) q.unpair.1.unpair.2.unpair.2 :=
    (Primrec.ofNat (List ℕ)).comp
      (Primrec.snd.comp (Primrec.unpair.comp
        (Primrec.snd.comp (Primrec.unpair.comp (Primrec.fst.comp Primrec.unpair)))))
  have hs : Primrec fun q : ℕ ↦ q.unpair.2 := Primrec.snd.comp Primrec.unpair
  have hnu : Primrec fun q : ℕ ↦ blockNU (ofNat (List ℕ) q.unpair.1.unpair.2.unpair.2) :=
    primrec_blockNU.comp hD
  have hinner : Primrec₂ fun (q : ℕ) (d : ℕ) ↦
      (d + q.unpair.2) ::
        (ofNat (List ℕ) q.unpair.1.unpair.1).map fun b ↦ b + (d + q.unpair.2) := by
    have hds : Primrec fun p : ℕ × ℕ ↦ p.2 + p.1.unpair.2 :=
      Primrec.nat_add.comp Primrec.snd (hs.comp Primrec.fst)
    have hmap : Primrec fun p : ℕ × ℕ ↦
        (ofNat (List ℕ) p.1.unpair.1.unpair.1).map fun b ↦ b + (p.2 + p.1.unpair.2) :=
      Primrec.list_map (hB.comp Primrec.fst)
        (Primrec.nat_add.comp Primrec.snd (hds.comp Primrec.fst)).to₂
    exact Primrec.list_cons.comp hds hmap
  exact Primrec.encode.comp (Primrec.list_flatMap hnu hinner)

private def checkGroups (k : ℕ) (ys : List ℕ) (m : ℕ) : Bool :=
  (List.range m).all fun i ↦
    let start := i * (k + 1)
    let c0 := ys.getD start 0
    (List.range k).any fun j ↦ ys.getD (start + 1 + j) 0 == c0

private lemma primrec_checkGroups :
    Primrec fun p : ℕ × List ℕ × ℕ ↦ checkGroups p.1 p.2.1 p.2.2 := by
  have hk : Primrec fun p : ℕ × List ℕ × ℕ ↦ p.1 := Primrec.fst
  have hys : Primrec fun p : ℕ × List ℕ × ℕ ↦ p.2.1 := Primrec.fst.comp Primrec.snd
  have hm : Primrec fun p : ℕ × List ℕ × ℕ ↦ p.2.2 := Primrec.snd.comp Primrec.snd
  have hinner : Primrec₂ fun (p : ℕ × List ℕ × ℕ) (i : ℕ) ↦
      (List.range p.1).any fun j ↦
        p.2.1.getD (i * (p.1 + 1) + 1 + j) 0 == p.2.1.getD (i * (p.1 + 1)) 0 := by
    have hstart : Primrec fun q : (ℕ × List ℕ × ℕ) × ℕ ↦ q.2 * (q.1.1 + 1) :=
      Primrec.nat_mul.comp Primrec.snd (Primrec.succ.comp (hk.comp Primrec.fst))
    have hc0 : Primrec fun q : (ℕ × List ℕ × ℕ) × ℕ ↦ q.1.2.1.getD (q.2 * (q.1.1 + 1)) 0 :=
      (Primrec.list_getD 0).comp (hys.comp Primrec.fst) hstart
    have htest : Primrec₂ fun (q : (ℕ × List ℕ × ℕ) × ℕ) (j : ℕ) ↦
        q.1.2.1.getD (q.2 * (q.1.1 + 1) + 1 + j) 0 == q.1.2.1.getD (q.2 * (q.1.1 + 1)) 0 :=
      Primrec.beq.comp
        ((Primrec.list_getD 0).comp (hys.comp (Primrec.fst.comp Primrec.fst))
          (Primrec.nat_add.comp (Primrec.succ.comp (hstart.comp Primrec.fst)) Primrec.snd))
        (hc0.comp Primrec.fst)
    exact Primrec.list_any (Primrec.list_range.comp (hk.comp Primrec.fst)) htest
  exact Primrec.list_all (Primrec.list_range.comp hm) hinner

private lemma getD_flatMap_fixedLen {α : Type*} (d₀ : α) (L : List ℕ) (f : ℕ → List α) (w : ℕ)
    (hw : ∀ x ∈ L, (f x).length = w) :
    ∀ i (hi : i < L.length), ∀ t, t < w →
      (L.flatMap f).getD (i * w + t) d₀ = (f L[i]).getD t d₀ := by
  induction L with
  | nil => intro i hi; simp at hi
  | cons a rest ih =>
    intro i hi t ht
    have hfa : (f a).length = w := hw a List.mem_cons_self
    rw [List.flatMap_cons]
    cases i with
    | zero =>
      simp only [zero_mul, zero_add, List.getElem_cons_zero]
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
        List.getElem?_append_left (by omega)]
    | succ i =>
      have hi' : i < rest.length := Nat.lt_of_succ_lt_succ hi
      have hidx : (i + 1) * w + t = w + (i * w + t) := by
        rw [Nat.add_mul, one_mul, Nat.add_comm (i * w), Nat.add_assoc]
      rw [hidx, List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hfa,
        Nat.add_sub_cancel_left]
      simpa [List.getD_eq_getElem?_getD] using
        ih (fun x hx ↦ hw x (List.mem_cons_of_mem a hx)) i hi' t ht

private lemma checkGroups_eq_true_iff (c : ℕ → ℕ) (B D : List ℕ) (s : ℕ) :
    checkGroups B.length
      (((blockNU D).flatMap fun d ↦ (d + s) :: B.map fun b ↦ b + (d + s)).map c)
      (blockNU D).length = true ↔
      ∀ d ∈ blockNU D, HalfMatches c B (d + s) := by
  let f : ℕ → List ℕ := fun d ↦ c (d + s) :: B.map fun b ↦ c (b + (d + s))
  have hmap : (((blockNU D).flatMap fun d ↦ (d + s) :: B.map fun b ↦ b + (d + s)).map c) =
      (blockNU D).flatMap f := by
    rw [List.map_flatMap]
    congr 1
    funext d
    simp [f]
  rw [hmap]
  have hw : ∀ d ∈ blockNU D, (f d).length = B.length + 1 := fun d _ ↦ by simp [f]
  simp only [checkGroups, List.all_eq_true, List.mem_range, List.any_eq_true, beq_iff_eq]
  constructor
  · intro h d hd
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hd
    obtain ⟨j, hj, hcj⟩ := h i hi
    have h0 := getD_flatMap_fixedLen 0 (blockNU D) f (B.length + 1) hw i hi 0 (Nat.zero_lt_succ _)
    simp only [add_zero] at h0
    have h1 := getD_flatMap_fixedLen 0 (blockNU D) f (B.length + 1) hw i hi (j + 1)
      (Nat.succ_lt_succ hj)
    have hidx : i * (B.length + 1) + 1 + j = i * (B.length + 1) + (j + 1) := by omega
    rw [hidx, h1, h0] at hcj
    have hf0 : (f (blockNU D)[i]).getD 0 0 = c ((blockNU D)[i] + s) := by simp [f]
    have hf1 : (f (blockNU D)[i]).getD (j + 1) 0 = c (B[j] + ((blockNU D)[i] + s)) := by
      simp [f, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
    rw [hf0, hf1] at hcj
    exact ⟨B[j], List.getElem_mem hj, hcj.symm⟩
  · intro h i hi
    obtain ⟨b, hb, hcb⟩ := h (blockNU D)[i] (List.getElem_mem hi)
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hb
    refine ⟨j, hj, ?_⟩
    have h0 := getD_flatMap_fixedLen 0 (blockNU D) f (B.length + 1) hw i hi 0 (Nat.zero_lt_succ _)
    simp only [add_zero] at h0
    have h1 := getD_flatMap_fixedLen 0 (blockNU D) f (B.length + 1) hw i hi (j + 1)
      (Nat.succ_lt_succ hj)
    have hidx : i * (B.length + 1) + 1 + j = i * (B.length + 1) + (j + 1) := by omega
    rw [hidx, h1, h0]
    simp [f, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, hcb]

private lemma primrec_l24Comb :
    Primrec fun p : ℕ ↦
      let q := p.unpair.1
      let B : List ℕ := ofNat (List ℕ) q.unpair.1.unpair.1
      let M : ℕ := q.unpair.1.unpair.2.unpair.1
      let D : List ℕ := ofNat (List ℕ) q.unpair.1.unpair.2.unpair.2
      let s : ℕ := q.unpair.2
      let ys : List ℕ := ofNat (List ℕ) p.unpair.2
      if decide (0 < s) && decide (s % 2 ^ max M (listBitBound D) = 0) &&
          checkGroups B.length ys (blockNU D).length then 1 else 0 := by
  have hq : Primrec fun p : ℕ ↦ p.unpair.1 := Primrec.fst.comp Primrec.unpair
  have hB : Primrec fun p : ℕ ↦ ofNat (List ℕ) p.unpair.1.unpair.1.unpair.1 :=
    (Primrec.ofNat (List ℕ)).comp
      (Primrec.fst.comp (Primrec.unpair.comp (Primrec.fst.comp (Primrec.unpair.comp hq))))
  have hM : Primrec fun p : ℕ ↦ p.unpair.1.unpair.1.unpair.2.unpair.1 :=
    Primrec.fst.comp (Primrec.unpair.comp (Primrec.snd.comp
      (Primrec.unpair.comp (Primrec.fst.comp (Primrec.unpair.comp hq)))))
  have hD : Primrec fun p : ℕ ↦ ofNat (List ℕ) p.unpair.1.unpair.1.unpair.2.unpair.2 :=
    (Primrec.ofNat (List ℕ)).comp (Primrec.snd.comp (Primrec.unpair.comp (Primrec.snd.comp
      (Primrec.unpair.comp (Primrec.fst.comp (Primrec.unpair.comp hq))))))
  have hs : Primrec fun p : ℕ ↦ p.unpair.1.unpair.2 :=
    Primrec.snd.comp (Primrec.unpair.comp hq)
  have hys : Primrec fun p : ℕ ↦ ofNat (List ℕ) p.unpair.2 :=
    (Primrec.ofNat (List ℕ)).comp (Primrec.snd.comp Primrec.unpair)
  have hc1 : Primrec fun p : ℕ ↦ decide (0 < p.unpair.1.unpair.2) :=
    (PrimrecRel.decide (R := (· < ·)) Primrec.nat_lt).comp (Primrec.const 0) hs
  have hbd : Primrec fun p : ℕ ↦
      2 ^ max p.unpair.1.unpair.1.unpair.2.unpair.1
        (listBitBound (ofNat (List ℕ) p.unpair.1.unpair.1.unpair.2.unpair.2)) :=
    Primrec.nat_pow.comp (Primrec.const 2) (Primrec.nat_max.comp hM (primrec_listBitBound.comp hD))
  have hc2 : Primrec fun p : ℕ ↦
      decide (p.unpair.1.unpair.2 %
        2 ^ max p.unpair.1.unpair.1.unpair.2.unpair.1
          (listBitBound (ofNat (List ℕ) p.unpair.1.unpair.1.unpair.2.unpair.2)) = 0) :=
    (PrimrecRel.decide (R := (· = ·)) Primrec.eq).comp (Primrec.nat_mod.comp hs hbd)
      (Primrec.const 0)
  have hc3 : Primrec fun p : ℕ ↦
      checkGroups (ofNat (List ℕ) p.unpair.1.unpair.1.unpair.1).length
        (ofNat (List ℕ) p.unpair.2)
        (blockNU (ofNat (List ℕ) p.unpair.1.unpair.1.unpair.2.unpair.2)).length :=
    primrec_checkGroups.comp
      ((Primrec.list_length.comp hB).pair
        (hys.pair (Primrec.list_length.comp (primrec_blockNU.comp hD))))
  have hall := Primrec.and.comp (Primrec.and.comp hc1 hc2) hc3
  exact Primrec.ite (Primrec.eq.comp hall (Primrec.const true)) (Primrec.const 1) (Primrec.const 0)

/-- `Z`-program testing `Lemma24GoodStep c B D M s` on input
`Nat.pair (Nat.pair (encode B) (Nat.pair M (encode D))) s`. -/
noncomputable def lemma24GoodStepCode (ec : Code) : Code :=
  queryBatchCode (primCode primrec_l24Queries) (primCode primrec_l24Comb) ec

theorem primrec_lemma24GoodStepCode : Primrec lemma24GoodStepCode :=
  primrec_queryBatchCode.comp
    (Primrec.pair (Primrec.const (primCode primrec_l24Queries, primCode primrec_l24Comb))
      Primrec.id)

theorem eval_lemma24GoodStepCode {Z : Set ℕ} {ec : Code} {c : ℕ → ℕ}
    (hc : ∀ x, Code.eval Z.oracle ec x = Part.some (c x))
    (B D : List ℕ) (M s : ℕ) :
    let _ := Classical.propDecidable
    Code.eval Z.oracle (lemma24GoodStepCode ec)
        (Nat.pair (Nat.pair (encode B) (Nat.pair M (encode D))) s) =
      Part.some (if Lemma24GoodStep c B D M s then 1 else 0) := by
  classical
  let q := (blockNU D).flatMap fun d ↦ (d + s) :: B.map fun b ↦ b + (d + s)
  refine eval_queryBatchCode (q := q) (f := c) ?_ (fun u _ ↦ hc u) ?_
  · rw [eval_primCode]
    simp only [Nat.unpair_pair, ofNat_encode, q]
  · rw [eval_primCode]
    simp only [Nat.unpair_pair, ofNat_encode]
    have hiff : (decide (0 < s) && decide (s % 2 ^ max M (listBitBound D) = 0) &&
        checkGroups B.length (q.map c) (blockNU D).length) = true ↔
        Lemma24GoodStep c B D M s := by
      rw [Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq,
        checkGroups_eq_true_iff c B D s, Lemma24GoodStep, Nat.dvd_iff_mod_eq_zero, and_assoc]
    by_cases hg : Lemma24GoodStep c B D M s
    · simp [hg, hiff.mpr hg]
    · have hf : (decide (0 < s) && decide (s % 2 ^ max M (listBitBound D) = 0) &&
          checkGroups B.length (q.map c) (blockNU D).length) = false :=
        Bool.eq_false_iff.mpr (mt hiff.mp hg)
      simp [hg, hf]

private lemma primrec_l24Init :
    Primrec fun a : ℕ ↦ encode ([2 ^ a.unpair.2] : List ℕ) :=
  Primrec.encode.comp <|
    Primrec.list_cons.comp
      (Primrec.nat_pow.comp (Primrec.const 2) (Primrec.snd.comp Primrec.unpair))
      (Primrec.const [])

private lemma primrec_l24NextArg :
    Primrec fun p : ℕ ↦
      Nat.pair p.unpair.1.unpair.1 (Nat.pair p.unpair.1.unpair.2 p.unpair.2.unpair.2) :=
  Primrec₂.natPair.comp
    (Primrec.fst.comp (Primrec.unpair.comp (Primrec.fst.comp Primrec.unpair)))
    (Primrec₂.natPair.comp
      (Primrec.snd.comp (Primrec.unpair.comp (Primrec.fst.comp Primrec.unpair)))
      (Primrec.snd.comp (Primrec.unpair.comp (Primrec.snd.comp Primrec.unpair))))

private lemma primrec_l24Snoc :
    Primrec fun p : ℕ ↦ encode (ofNat (List ℕ) p.unpair.1 ++ [p.unpair.2]) :=
  Primrec.encode.comp <|
    Primrec.list_concat.comp
      ((Primrec.ofNat (List ℕ)).comp (Primrec.fst.comp Primrec.unpair))
      (Primrec.snd.comp Primrec.unpair)

private lemma primrec_l24ExtractPair :
    Primrec fun q : ℕ ↦
      let i := q.unpair.1
      let D : List ℕ := ofNat (List ℕ) q.unpair.2
      D.getD (2 * i) 0 + D.getD (2 * i + 1) 0 := by
  have hi : Primrec fun q : ℕ ↦ q.unpair.1 := Primrec.fst.comp Primrec.unpair
  have hD : Primrec fun q : ℕ ↦ ofNat (List ℕ) q.unpair.2 :=
    (Primrec.ofNat (List ℕ)).comp (Primrec.snd.comp Primrec.unpair)
  have h2i : Primrec fun q : ℕ ↦ 2 * q.unpair.1 := Primrec.nat_mul.comp (Primrec.const 2) hi
  exact Primrec.nat_add.comp
    ((Primrec.list_getD 0).comp hD h2i)
    ((Primrec.list_getD 0).comp hD (Primrec.succ.comp h2i))

private lemma primrec_twoMulSucc : Primrec fun i : ℕ ↦ 2 * i + 1 :=
  Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.id)

private noncomputable def l24SeqListCode (ec : Code) : Code :=
  Code.prec (primCode primrec_l24Init)
    (Code.comp (primCode primrec_l24Snoc)
      (Code.pair (Code.comp Code.right Code.right)
        (Code.comp (findTrueCode (lemma24GoodStepCode ec)) (primCode primrec_l24NextArg))))

private lemma primrec_l24SeqListCode : Primrec l24SeqListCode :=
  Code.primrec₂_prec.comp (Primrec.const (primCode primrec_l24Init))
    (Code.primrec₂_comp.comp (Primrec.const (primCode primrec_l24Snoc))
      (Code.primrec₂_pair.comp (Primrec.const (Code.comp Code.right Code.right))
        (Code.primrec₂_comp.comp (primrec_findTrueCode.comp primrec_lemma24GoodStepCode)
          (Primrec.const (primCode primrec_l24NextArg)))))

/-- **Effective Towsner Lemma 2.4 (`halfMatchSeqCode`)**: given a `Z`-program `ec` computing `c`,
and `(B, M)`, constructs a `Z`-program (with zero extra jumps) computing a block sequence `g`
above `M` half-matched by `B` whenever `NotCase1 c B M` holds. -/
noncomputable def halfMatchSeqCode (ec : Code) (B : List ℕ) (M : ℕ) : Code :=
  Code.comp (primCode primrec_l24ExtractPair)
    (Code.pair idCode
      (Code.comp (l24SeqListCode ec)
        (Code.pair (constCode (Nat.pair (encode B) M)) (primCode primrec_twoMulSucc))))

/-- `halfMatchSeqCode` is primitive recursive in `(ec, B, M)`. -/
theorem primrec_halfMatchSeqCode :
    Primrec fun p : (Code × List ℕ) × ℕ ↦ halfMatchSeqCode p.1.1 p.1.2 p.2 := by
  have hec : Primrec fun p : (Code × List ℕ) × ℕ ↦ p.1.1 := Primrec.fst.comp Primrec.fst
  have hB : Primrec fun p : (Code × List ℕ) × ℕ ↦ p.1.2 := Primrec.snd.comp Primrec.fst
  have hM : Primrec fun p : (Code × List ℕ) × ℕ ↦ p.2 := Primrec.snd
  have hconst : Primrec fun p : (Code × List ℕ) × ℕ ↦ constCode (Nat.pair (encode p.1.2) p.2) :=
    primrec_constCode.comp (Primrec₂.natPair.comp (Primrec.encode.comp hB) hM)
  exact Code.primrec₂_comp.comp (Primrec.const (primCode primrec_l24ExtractPair))
    (Code.primrec₂_pair.comp (Primrec.const idCode)
      (Code.primrec₂_comp.comp (primrec_l24SeqListCode.comp hec)
        (Code.primrec₂_pair.comp hconst (Primrec.const (primCode primrec_twoMulSucc)))))

private lemma pairwise_flatMap_pair :
    ∀ l : List ℕ, l.Pairwise (· < ·) →
      (l.flatMap fun i ↦ [2 * i, 2 * i + 1]).Pairwise (· < ·) := by
  intro l hpw
  induction l with
  | nil => simp
  | cons a rest ih =>
    rw [List.pairwise_cons] at hpw
    simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.pairwise_cons,
      List.mem_cons, List.mem_flatMap]
    refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_, ih hpw.2⟩
    · rcases hx with rfl | ⟨b, hb, hxb⟩
      · omega
      · have hab := hpw.1 b hb
        rcases hxb with rfl | rfl | hnil
        · omega
        · omega
        · simp at hnil
    · rcases hx with ⟨b, hb, hxb⟩
      have hab := hpw.1 b hb
      rcases hxb with rfl | rfl | hnil
      · omega
      · omega
      · simp at hnil

private lemma sum_map_flatMap_pair (l : List ℕ) (f : ℕ → ℕ) :
    ((l.flatMap fun i ↦ [2 * i, 2 * i + 1]).map f).sum =
      (l.map fun i ↦ f (2 * i) + f (2 * i + 1)).sum := by
  induction l with
  | nil => simp
  | cons a rest ih => simp [ih, add_assoc]

/-- Semantic correctness of `halfMatchSeqCode` (Towsner Lemma 2.4, zero extra jumps): under
`NotCase1 c B M`, `halfMatchSeqCode ec B M` computes relative to `Z.oracle` a block sequence `g`
above `M` such that `B` half-matches `evalMask g e` for every `e > 0`. -/
theorem eval_halfMatchSeqCode {Z : Set ℕ} {ec : Code} {c : ℕ → ℕ}
    (hc : ∀ x, Code.eval Z.oracle ec x = Part.some (c x))
    {B : List ℕ} {M : ℕ} (hnc1 : NotCase1 c B M) :
    ∃ g : ℕ → ℕ,
      (∀ i, Code.eval Z.oracle (halfMatchSeqCode ec B M) i = Part.some (g i)) ∧
      IsBlockSeq g ∧
      (∀ i, M ≤ padicValNat 2 (g i)) ∧
      (∀ e > 0, HalfMatches c B (evalMask g e)) := by
  classical
  let nextS : List ℕ → ℕ := fun D ↦
    if h : ∃ s, Lemma24GoodStep c B D M s then Nat.find h else 0
  let Dseq : ℕ → List ℕ := fun n ↦ Nat.rec [2 ^ M] (fun _ D ↦ D ++ [nextS D]) n
  have hD_len : ∀ n, (Dseq n).length = n + 1 := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => simp [Dseq, ih]
  have hD_block : ∀ n, isBlockListAbove M (Dseq n) = true := by
    intro n
    induction n with
    | zero => exact isBlockListAbove_singleton_two_pow M
    | succ n ih =>
      have hex : ∃ s, Lemma24GoodStep c B (Dseq n) M s := hnc1 (Dseq n) ih
      have hspec : Lemma24GoodStep c B (Dseq n) M (nextS (Dseq n)) := by
        simpa [nextS, hex] using Nat.find_spec hex
      exact isBlockListAbove_append_singleton ih hspec.1 hspec.2.1
  have hD_eval : ∀ n,
      Code.eval Z.oracle (l24SeqListCode ec) (Nat.pair (Nat.pair (encode B) M) n) =
        Part.some (encode (Dseq n)) := by
    intro n
    induction n with
    | zero =>
      rw [l24SeqListCode, Code.eval_prec_zero, eval_primCode, Nat.unpair_pair]
      rfl
    | succ n ih =>
      conv_lhs => unfold l24SeqListCode
      rw [Code.eval_prec_succ]
      change Code.eval Z.oracle (l24SeqListCode ec) (Nat.pair (Nat.pair (encode B) M) n) >>= _ = _
      rw [ih, Part.bind_eq_bind, Part.bind_some]
      have hex : ∃ s, Lemma24GoodStep c B (Dseq n) M s := hnc1 (Dseq n) (hD_block n)
      have hfind : Code.eval Z.oracle (findTrueCode (lemma24GoodStepCode ec))
          (Nat.pair (encode B) (Nat.pair M (encode (Dseq n)))) =
          Part.some (nextS (Dseq n)) := by
        have h1 := @eval_findTrueCode Z.oracle (lemma24GoodStepCode ec)
          (Nat.pair (encode B) (Nat.pair M (encode (Dseq n))))
          (fun s ↦ Lemma24GoodStep c B (Dseq n) M s)
          (fun _ ↦ Classical.propDecidable _)
          (fun s ↦ eval_lemma24GoodStepCode hc B (Dseq n) M s) hex
        simpa [nextS, hex] using h1
      rw [Code.eval_comp, Code.eval_pair, Code.eval_comp, Code.eval_right, pfun_bind_some,
        Code.eval_right, Code.eval_comp, eval_primCode, pfun_bind_some]
      simp only [Nat.unpair_pair, hfind, Seq.seq, Part.map_eq_map, Part.map_some, Part.bind_some]
      rw [pfun_bind_some, eval_primCode, Nat.unpair_pair, ofNat_encode]
  have hD_multi : ∀ n e, 0 < e → e < 2 ^ (Dseq n).length → 2 ≤ e.bitIndices.length →
      HalfMatches c B ((e.bitIndices.map fun j ↦ (Dseq n).getD j 0).sum) := by
    intro n
    induction n with
    | zero =>
      intro e he hlt h2
      have hlen : (Dseq 0).length = 1 := rfl
      rw [hlen, pow_one] at hlt
      have he1 : e = 1 := by omega
      subst he1
      simp at h2
    | succ n ih =>
      intro e he hlt h2
      have hDsucc : Dseq (n + 1) = Dseq n ++ [nextS (Dseq n)] := rfl
      let s := nextS (Dseq n)
      have hspec : Lemma24GoodStep c B (Dseq n) M s := by
        have hex := hnc1 (Dseq n) (hD_block n)
        simpa [s, nextS, hex] using Nat.find_spec hex
      rw [hDsucc] at hlt ⊢
      simp only [List.length_append, List.length_singleton, pow_succ] at hlt
      let N := 2 ^ (Dseq n).length
      have hN : 0 < N := Nat.two_pow_pos _
      let r := e % N
      let q := e / N
      have heq : e = r + N * q := by
        have hdm := Nat.div_add_mod e N
        dsimp only [r, q]; omega
      have hq_lt : q < 2 := (Nat.div_lt_iff_lt_mul hN).mpr (by dsimp only [N]; omega)
      have hr_lt : r < N := Nat.mod_lt e hN
      have hget_left : ∀ j < (Dseq n).length, (Dseq n ++ [s]).getD j 0 = (Dseq n).getD j 0 :=
        fun j hj ↦ by simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hj]
      have hget_last : (Dseq n ++ [s]).getD (Dseq n).length 0 = s := by
        simp [List.getD_eq_getElem?_getD]
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (Nat.lt_succ_iff.mp hq_lt) with hq0 | hq1
      · rw [hq0, mul_zero, add_zero] at heq
        have he_lt : e < 2 ^ (Dseq n).length := heq ▸ hr_lt
        have hsum_eq : (e.bitIndices.map fun j ↦ (Dseq n ++ [s]).getD j 0).sum =
            (e.bitIndices.map fun j ↦ (Dseq n).getD j 0).sum := by
          congr 1
          refine List.map_congr_left fun j hj ↦ hget_left j ?_
          exact (le_log_two_of_mem_bitIndices hj).trans_lt ((lt_two_pow_iff_log_lt he).mp he_lt)
        rw [hsum_eq]
        exact ih e he he_lt h2
      · rw [hq1, mul_one] at heq
        rcases Nat.eq_zero_or_pos r with hr0 | hr_pos
        · have he_eq : e = 2 ^ (Dseq n).length := by rw [hr0, zero_add] at heq; exact heq
          rw [he_eq, Nat.bitIndices_two_pow] at h2
          simp at h2
        · have he_eq : e = r + 2 ^ (Dseq n).length := heq
          have hlt_log : Nat.log 2 r < padicValNat 2 (2 ^ (Dseq n).length) := by
            rw [padicValNat_two_pow]
            exact (lt_two_pow_iff_log_lt hr_pos).mp hr_lt
          have hbits : e.bitIndices = r.bitIndices ++ [(Dseq n).length] := by
            rw [he_eq, bitIndices_add_of_log_lt_padicValNat (Nat.two_pow_pos _) hlt_log,
              Nat.bitIndices_two_pow]
          have hd_mem : (r.bitIndices.map fun j ↦ (Dseq n).getD j 0).sum ∈ blockNU (Dseq n) :=
            mem_blockNU_iff.mpr ⟨r, hr_pos, hr_lt, rfl⟩
          have hsum_eq : (e.bitIndices.map fun j ↦ (Dseq n ++ [s]).getD j 0).sum =
              (r.bitIndices.map fun j ↦ (Dseq n).getD j 0).sum + s := by
            rw [hbits, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
              hget_last]
            congr 2
            refine List.map_congr_left fun j hj ↦ hget_left j ?_
            exact (le_log_two_of_mem_bitIndices hj).trans_lt
              ((lt_two_pow_iff_log_lt hr_pos).mp hr_lt)
          rw [hsum_eq]
          exact hspec.2.2 _ hd_mem
  have hD_stable : ∀ {m n j : ℕ}, j < m + 1 → m ≤ n →
      (Dseq n).getD j 0 = (Dseq m).getD j 0 := by
    intro m n j hjm hmn
    induction hmn with
    | refl => rfl
    | @step k hmk ih =>
      have hmk' : m ≤ k := hmk
      have hlenk : (Dseq k).length = k + 1 := hD_len k
      change (Dseq k ++ [nextS (Dseq k)]).getD j 0 = _
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega),
        ← List.getD_eq_getElem?_getD]
      exact ih
  let dVal : ℕ → ℕ := fun j ↦ (Dseq j).getD j 0
  have hdVal_eq : ∀ {n j : ℕ}, j ≤ n → (Dseq n).getD j 0 = dVal j :=
    fun hjn ↦ hD_stable (Nat.lt_succ_self _) hjn
  have hdVal_block : IsBlockSeq dVal := isBlockSeq_iff.mpr fun k ↦ by
    have hbk := isBlockListAbove_eq_true_iff.mp (hD_block (k + 1))
    have hlen : (Dseq (k + 1)).length = k + 2 := hD_len (k + 1)
    have hlt_k : k < (Dseq (k + 1)).length := by omega
    have hlt_k1 : k + 1 < (Dseq (k + 1)).length := by omega
    have hgk : dVal k = (Dseq (k + 1))[k]'hlt_k := by
      rw [← hdVal_eq (Nat.le_succ k), List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem hlt_k, Option.getD_some]
    have hgk1 : dVal (k + 1) = (Dseq (k + 1))[k + 1]'hlt_k1 := by
      dsimp only [dVal]
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt_k1, Option.getD_some]
    rw [hgk, hgk1]
    exact ⟨hbk.2.1 _ (List.getElem_mem hlt_k), hbk.2.2.2 k hlt_k1⟩
  have hdVal_M : ∀ k, M ≤ padicValNat 2 (dVal k) := by
    intro k
    have h0 : M ≤ padicValNat 2 (dVal 0) :=
      (isBlockListAbove_eq_true_iff.mp (hD_block 0)).2.2.1
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · exact h0
    · exact h0.trans ((padicValNat_two_le_log_two (hdVal_block.pos 0)).trans
        (hdVal_block.log_lt_padicValNat hk).le)
  let g : ℕ → ℕ := fun i ↦ dVal (2 * i) + dVal (2 * i + 1)
  have hg_block : IsBlockSeq g := isBlockSeq_iff.mpr fun i ↦ by
    have hpos_i : 0 < g i := Nat.add_pos_left (hdVal_block.pos (2 * i)) _
    have hlt_i : Nat.log 2 (dVal (2 * i)) < padicValNat 2 (dVal (2 * i + 1)) :=
      (isBlockSeq_iff.mp hdVal_block (2 * i)).2
    have hlt_i1 : Nat.log 2 (dVal (2 * (i + 1))) < padicValNat 2 (dVal (2 * (i + 1) + 1)) :=
      (isBlockSeq_iff.mp hdVal_block (2 * (i + 1))).2
    refine ⟨hpos_i, ?_⟩
    rw [log_add_of_log_lt (hdVal_block.pos (2 * i + 1)) hlt_i,
      padicValNat_add_of_log_lt (hdVal_block.pos (2 * (i + 1)))
        (hdVal_block.pos (2 * (i + 1) + 1)) hlt_i1]
    exact (isBlockSeq_iff.mp hdVal_block (2 * i + 1)).2
  have hg_M : ∀ i, M ≤ padicValNat 2 (g i) := by
    intro i
    rw [padicValNat_add_of_log_lt (hdVal_block.pos (2 * i)) (hdVal_block.pos (2 * i + 1))
      (isBlockSeq_iff.mp hdVal_block (2 * i)).2]
    exact hdVal_M (2 * i)
  refine ⟨g, fun i ↦ ?_, hg_block, hg_M, fun e he ↦ ?_⟩
  · rw [halfMatchSeqCode, Code.eval_comp, Code.eval_pair, eval_idCode, Code.eval_comp,
      Code.eval_pair, eval_constCode, eval_primCode]
    simp only [Seq.seq, Part.map_eq_map, Part.map_some, Part.bind_some]
    rw [pfun_bind_some, hD_eval (2 * i + 1)]
    simp only [Part.map_some]
    rw [pfun_bind_some, eval_primCode]
    simp only [Nat.unpair_pair, ofNat_encode]
    rw [hdVal_eq (Nat.le_succ (2 * i))]
  · let n := 2 * (Nat.log 2 e) + 1
    let e2 : ℕ := (e.bitIndices.map fun i ↦ 2 ^ (2 * i) + 2 ^ (2 * i + 1)).sum
    have hbits_e2 : e2.bitIndices = e.bitIndices.flatMap fun i ↦ [2 * i, 2 * i + 1] := by
      have hsorted : (e.bitIndices.flatMap fun i ↦ [2 * i, 2 * i + 1]).SortedLT :=
        List.sortedLT_iff_pairwise.mpr <|
          pairwise_flatMap_pair e.bitIndices (List.sortedLT_iff_pairwise.mp Nat.bitIndices_sorted)
      have hsum : ((e.bitIndices.flatMap fun i ↦ [2 * i, 2 * i + 1]).map (fun j ↦ 2 ^ j)).sum =
          e2 := sum_map_flatMap_pair e.bitIndices (fun j ↦ 2 ^ j)
      rw [← hsum, Nat.bitIndices_sum_map_two_pow hsorted]
    have he2_pos : 0 < e2 := by
      obtain ⟨i₀, hi₀⟩ := List.exists_mem_of_ne_nil _ (bitIndices_ne_nil_of_pos he)
      have hle : 2 ^ (2 * i₀) + 2 ^ (2 * i₀ + 1) ≤ e2 :=
        List.le_sum_of_mem (List.mem_map.mpr ⟨i₀, hi₀, rfl⟩)
      have hpos0 : 0 < 2 ^ (2 * i₀) + 2 ^ (2 * i₀ + 1) :=
        Nat.add_pos_left (Nat.two_pow_pos _) _
      omega
    have he2_len2 : 2 ≤ e2.bitIndices.length := by
      rw [hbits_e2]
      have hlen_fm : (e.bitIndices.flatMap fun i ↦ [2 * i, 2 * i + 1]).length =
          2 * e.bitIndices.length := by
        generalize e.bitIndices = l
        induction l with
        | nil => simp
        | cons _ rest ih => simp [ih]; omega
      have hpos_l : 1 ≤ e.bitIndices.length :=
        List.length_pos_of_ne_nil (bitIndices_ne_nil_of_pos he)
      omega
    have he2_lt : e2 < 2 ^ (Dseq n).length := by
      rw [lt_two_pow_iff_log_lt he2_pos, hD_len n]
      have hmem := mem_bitIndices_log_two he2_pos
      rw [hbits_e2, List.mem_flatMap] at hmem
      obtain ⟨i, hi, hmemi⟩ := hmem
      have hi_le : i ≤ Nat.log 2 e := le_log_two_of_mem_bitIndices hi
      rcases List.mem_cons.mp hmemi with h0 | h1
      · omega
      · rw [List.mem_singleton.mp h1]; omega
    have hsum_eq : (e2.bitIndices.map fun j ↦ (Dseq n).getD j 0).sum = evalMask g e := by
      rw [hbits_e2, sum_map_flatMap_pair, evalMask_def]
      congr 1
      refine List.map_congr_left fun i hi ↦ ?_
      have hi_le : i ≤ Nat.log 2 e := le_log_two_of_mem_bitIndices hi
      rw [hdVal_eq (show 2 * i ≤ n by omega), hdVal_eq (show 2 * i + 1 ≤ n by omega)]
    rw [← hsum_eq]
    exact hD_multi n e2 he2_pos he2_lt he2_len2

/-! ### 2. Towsner Lemma 2.5: pigeonhole existence and uniform `Z''` search -/

/-- Combine finite set `B` with all nonempty sums of a block-ordered list `D` above `B`. -/
def combineHalfMatchSet (B D : List ℕ) : List ℕ :=
  B ++ blockNU D ++ (B.flatMap fun b ↦ (blockNU D).map (b + ·))

/-- **Towsner Lemma 2.5 (Existence)**: every coloring `c : ℕ → ℕ` taking values `< R` (for `R > 0`)
on positive integers admits a finite nonempty set `(B, M)` satisfying `ValidFinSet B M` and
`NotCase1 c B M`. -/
theorem exists_notCase1_of_colorBound {c : ℕ → ℕ} {R : ℕ} (hR : 0 < R)
    (hc : ∀ x > 0, c x < R) :
    ∃ B : List ℕ, ∃ M : ℕ, ValidFinSet B M ∧ NotCase1 c B M := by
  classical
  by_contra hno
  push Not at hno
  let step : (List ℕ × ℕ) → (List ℕ × List ℕ × ℕ) := fun st ↦
    if hv : ValidFinSet st.1 st.2 then
      have hexD : ∃ D : List ℕ, isBlockListAbove st.2 D = true ∧
          ∀ s, ¬ Lemma24GoodStep c st.1 D st.2 s := by
        have hnot := hno st.1 st.2 hv
        unfold NotCase1 at hnot; push Not at hnot; exact hnot
      let D := Classical.choose hexD
      (D, combineHalfMatchSet st.1 D, max st.2 (listBitBound D))
    else ([1], st.1, st.2)
  let seq : ℕ → (List ℕ × List ℕ × ℕ) := fun k ↦
    Nat.rec ([1], [1], 1) (fun _ prev ↦ step (prev.2.1, prev.2.2)) k
  let D : ℕ → List ℕ := fun k ↦ (seq k).1
  let B : ℕ → List ℕ := fun k ↦ (seq k).2.1
  let M : ℕ → ℕ := fun k ↦ (seq k).2.2
  have hvalid : ∀ k, ValidFinSet (B k) (M k) := by
    intro k
    induction k with
    | zero =>
      refine ⟨List.cons_ne_nil _ _, fun b hb ↦ ?_⟩
      change b ∈ ([1] : List ℕ) at hb
      rw [List.mem_singleton.mp hb]
      change 0 < 1 ∧ 1 < 2 ^ 1
      omega
    | succ k ih =>
      have hfail := hno (B k) (M k) ih
      have hexD : ∃ D' : List ℕ, isBlockListAbove (M k) D' = true ∧
          ∀ s, ¬ Lemma24GoodStep c (B k) D' (M k) s := by
        unfold NotCase1 at hfail; push Not at hfail; exact hfail
      have hseq_succ : seq (k + 1) = step (B k, M k) := rfl
      have hstep_eq : step (B k, M k) =
          (Classical.choose hexD, combineHalfMatchSet (B k) (Classical.choose hexD),
            max (M k) (listBitBound (Classical.choose hexD))) := by
        dsimp only [step]
        simp only [ih, ↓reduceDIte]
      have hDk_eq : D (k + 1) = Classical.choose hexD := by
        dsimp only [D]; rw [hseq_succ, hstep_eq]
      have hBk_eq : B (k + 1) = combineHalfMatchSet (B k) (D (k + 1)) := by
        dsimp only [B]; rw [hseq_succ, hstep_eq, hDk_eq]
      have hMk_eq : M (k + 1) = max (M k) (listBitBound (D (k + 1))) := by
        dsimp only [M]; rw [hseq_succ, hstep_eq, hDk_eq]
      have hDk_ab : isBlockListAbove (M k) (D (k + 1)) = true := by
        rw [hDk_eq]; exact (Classical.choose_spec hexD).1
      rw [hBk_eq, hMk_eq]
      refine ⟨?_, fun x hx ↦ ?_⟩
      · intro hnil
        simp only [combineHalfMatchSet, List.append_eq_nil_iff] at hnil
        exact ih.1 hnil.1.1
      · simp only [combineHalfMatchSet, List.mem_append, List.mem_flatMap, List.mem_map] at hx
        rcases hx with (hx | hx) | ⟨b, hb, d, hd, rfl⟩
        · obtain ⟨hpos, hlt⟩ := ih.2 x hx
          exact ⟨hpos, hlt.trans_le (Nat.pow_le_pow_right (by decide) (le_max_left _ _))⟩
        · obtain ⟨hpos, -, hlog⟩ := blockNU_props_of_isBlockListAbove hDk_ab hx
          exact ⟨hpos, (lt_two_pow_iff_log_lt hpos).mpr (hlog.trans_le (le_max_right _ _))⟩
        · obtain ⟨hbpos, hblt⟩ := ih.2 b hb
          obtain ⟨hdpos, hddvd, hdlog⟩ := blockNU_props_of_isBlockListAbove hDk_ab hd
          have hlt_bd : Nat.log 2 b < padicValNat 2 d :=
            ((lt_two_pow_iff_log_lt hbpos).mp hblt).trans_le
              ((two_pow_dvd_iff_le_padicValNat hdpos.ne').mp hddvd)
          have hpos' : 0 < b + d := Nat.add_pos_left hbpos d
          refine ⟨hpos', (lt_two_pow_iff_log_lt hpos').mpr ?_⟩
          rw [log_add_of_log_lt hdpos hlt_bd]
          exact hdlog.trans_le (le_max_right _ _)
  have hD_spec : ∀ k, isBlockListAbove (M k) (D (k + 1)) = true ∧
      ∀ s, ¬ Lemma24GoodStep c (B k) (D (k + 1)) (M k) s := by
    intro k
    have ih := hvalid k
    have hfail := hno (B k) (M k) ih
    have hexD : ∃ D' : List ℕ, isBlockListAbove (M k) D' = true ∧
        ∀ s, ¬ Lemma24GoodStep c (B k) D' (M k) s := by
      unfold NotCase1 at hfail; push Not at hfail; exact hfail
    have hDk_eq : D (k + 1) = Classical.choose hexD := by
      change (step (B k, M k)).1 = _; dsimp only [step]; simp only [ih, ↓reduceDIte]
    rw [hDk_eq]
    exact Classical.choose_spec hexD
  have hM_succ : ∀ k, M (k + 1) = max (M k) (listBitBound (D (k + 1))) := fun k ↦ by
    have ih := hvalid k
    change (step (B k, M k)).2.2 = max (M k) (listBitBound (step (B k, M k)).1)
    dsimp only [step]; simp only [ih, ↓reduceDIte]
  have hB_succ : ∀ k, B (k + 1) = combineHalfMatchSet (B k) (D (k + 1)) := fun k ↦ by
    have ih := hvalid k
    change (step (B k, M k)).2.1 = combineHalfMatchSet (B k) (step (B k, M k)).1
    dsimp only [step]; simp only [ih, ↓reduceDIte]
  have hM_mono : Monotone M := monotone_nat_of_le_succ fun k ↦ by
    rw [hM_succ k]; exact le_max_left _ _
  have hsum_mem_B : ∀ (j : ℕ) (d : ℕ → ℕ), (∀ m ≤ j, d m ∈ blockNU (D m)) →
      ∀ i ≤ j, (∑ m ∈ Finset.Icc i j, d m) ∈ B j := by
    intro j d hd
    induction j with
    | zero =>
      intro i hi
      have hi0 : i = 0 := Nat.eq_zero_of_le_zero hi
      subst hi0
      have hd0 : d 0 ∈ blockNU [1] := hd 0 le_rfl
      obtain ⟨e, he, hlt, heq⟩ := mem_blockNU_iff.mp hd0
      have he1 : e = 1 := by simp at hlt; omega
      subst he1
      simp only [Finset.Icc_self, Finset.sum_singleton]
      change d 0 ∈ ([1] : List ℕ)
      simpa using heq
    | succ j ih =>
      intro i hi
      rw [hB_succ j, combineHalfMatchSet]
      rcases Nat.eq_or_lt_of_le hi with rfl | hlt
      · simp only [Finset.Icc_self, Finset.sum_singleton, List.mem_append]
        exact Or.inl (Or.inr (hd (j + 1) le_rfl))
      · have hij : i ≤ j := Nat.le_of_lt_succ hlt
        have hsplit : ∑ m ∈ Finset.Icc i (j + 1), d m =
            (∑ m ∈ Finset.Icc i j, d m) + d (j + 1) := by
          rw [← Finset.sum_Icc_succ_top (Nat.le_succ_of_le hij)]
        rw [hsplit, List.mem_append, List.mem_flatMap]
        right
        exact ⟨∑ m ∈ Finset.Icc i j, d m,
          ih (fun m hm ↦ hd m (hm.trans (Nat.le_succ j))) i hij,
          List.mem_map.mpr ⟨d (j + 1), hd (j + 1) le_rfl, rfl⟩⟩
  have hhalf_all : ∀ s > 0, 2 ^ M (R - 1) ∣ s → HalfMatches c (B (R - 1)) s := by
    intro s hs hsdvd
    have hback : ∀ t ≤ R - 1, ∃ d : ℕ → ℕ,
        (∀ m, R - 1 - t < m → m ≤ R - 1 →
          d m ∈ blockNU (D m) ∧
          ¬ HalfMatches c (B (m - 1)) ((∑ l ∈ Finset.Icc m (R - 1), d l) + s)) := by
      intro t
      induction t with
      | zero =>
        intro _
        exact ⟨fun _ ↦ 0, fun m h1 h2 ↦ by omega⟩
      | succ t ih =>
        intro ht
        obtain ⟨d, hd⟩ := ih (Nat.le_of_succ_le ht)
        let k : ℕ := R - 1 - t
        have hk_pos : 0 < k := by omega
        have hk_le : k ≤ R - 1 := by omega
        let tailS : ℕ := (∑ l ∈ Finset.Icc (k + 1) (R - 1), d l) + s
        have htail_pos : 0 < tailS := Nat.add_pos_right _ hs
        have htail_dvd : 2 ^ M k ∣ tailS := by
          refine dvd_add ?_ ((Nat.pow_dvd_pow 2 (hM_mono hk_le)).trans hsdvd)
          refine Finset.dvd_sum fun l hl ↦ ?_
          rw [Finset.mem_Icc] at hl
          have hl1 : R - 1 - t < l := by omega
          have hdl := (hd l hl1 hl.2).1
          have hdl_ab : isBlockListAbove (M (l - 1)) (D l) = true := by
            have h := (hD_spec (l - 1)).1
            have heq : l - 1 + 1 = l := by omega
            rwa [heq] at h
          have hdvd_l := (blockNU_props_of_isBlockListAbove hdl_ab hdl).2.1
          exact (Nat.pow_dvd_pow 2 (hM_mono (by omega : k ≤ l - 1))).trans hdvd_l
        have hnotgood : ¬ Lemma24GoodStep c (B (k - 1)) (D k) (M (k - 1)) tailS := by
          have h := (hD_spec (k - 1)).2 tailS
          have heq : k - 1 + 1 = k := by omega
          rwa [heq] at h
        have hMk_eq : max (M (k - 1)) (listBitBound (D k)) = M k := by
          have h := hM_succ (k - 1)
          have heq : k - 1 + 1 = k := by omega
          rw [heq] at h
          exact h.symm
        have hex_bad : ∃ dk ∈ blockNU (D k), ¬ HalfMatches c (B (k - 1)) (dk + tailS) := by
          by_contra hall
          push Not at hall
          exact hnotgood ⟨htail_pos, hMk_eq.symm ▸ htail_dvd, hall⟩
        obtain ⟨dk, hdk_mem, hdk_bad⟩ := hex_bad
        let d' : ℕ → ℕ := fun m ↦ if m = k then dk else d m
        refine ⟨d', fun m hm1 hm2 ↦ ?_⟩
        have hsum_tail : ∑ l ∈ Finset.Icc (k + 1) (R - 1), d' l =
            ∑ l ∈ Finset.Icc (k + 1) (R - 1), d l :=
          Finset.sum_congr rfl fun l hl ↦ by
            rw [Finset.mem_Icc] at hl; simp [d', show l ≠ k by omega]
        by_cases hmk : m = k
        · subst hmk
          refine ⟨by simp [d', hdk_mem], ?_⟩
          have hsplit : ∑ l ∈ Finset.Icc k (R - 1), d' l =
              dk + ∑ l ∈ Finset.Icc (k + 1) (R - 1), d' l := by
            have hunion : Finset.Icc k (R - 1) = insert k (Finset.Icc (k + 1) (R - 1)) := by
              ext l; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
            rw [hunion, Finset.sum_insert (by simp [Finset.mem_Icc])]
            simp [d']
          rw [hsplit, hsum_tail, add_assoc]
          exact hdk_bad
        · have hm_gt : R - 1 - t < m := by omega
          have hsum_eq : ∑ l ∈ Finset.Icc m (R - 1), d' l =
              ∑ l ∈ Finset.Icc m (R - 1), d l :=
            Finset.sum_congr rfl fun l hl ↦ by
              rw [Finset.mem_Icc] at hl; simp [d', show l ≠ k by omega]
          simpa [d', hmk, hsum_eq] using hd m hm_gt hm2
    obtain ⟨dRaw, hdRaw⟩ := hback (R - 1) le_rfl
    let d : ℕ → ℕ := fun m ↦ if m = 0 then 1 else dRaw m
    have hd_mem : ∀ m ≤ R - 1, d m ∈ blockNU (D m) := by
      intro m hm
      rcases Nat.eq_zero_or_pos m with rfl | hmpos
      · change 1 ∈ blockNU [1]
        exact mem_blockNU_iff.mpr ⟨1, Nat.zero_lt_one, by decide, by simp⟩
      · simp only [d, hmpos.ne', ↓reduceIte]
        exact (hdRaw m (by omega) hm).1
    have hd_bad : ∀ m, 0 < m → m ≤ R - 1 →
        ¬ HalfMatches c (B (m - 1)) ((∑ l ∈ Finset.Icc m (R - 1), d l) + s) := by
      intro m hmpos hmle
      have hsum : ∑ l ∈ Finset.Icc m (R - 1), d l = ∑ l ∈ Finset.Icc m (R - 1), dRaw l :=
        Finset.sum_congr rfl fun l hl ↦ by
          rw [Finset.mem_Icc] at hl; simp [d, show l ≠ 0 by omega]
      rw [hsum]
      exact (hdRaw m (by omega) hmle).2
    let x : Fin (R + 1) → ℕ := fun k ↦
      if k.val = R then s else (∑ l ∈ Finset.Icc k.val (R - 1), d l) + s
    have hx_pos : ∀ k : Fin (R + 1), 0 < x k := fun k ↦ by
      dsimp only [x]
      split_ifs <;> [exact hs; exact Nat.add_pos_right _ hs]
    let col : Fin (R + 1) → Fin R := fun k ↦ ⟨c (x k), hc (x k) (hx_pos k)⟩
    obtain ⟨k₁, k₂, hne, hcol⟩ := Fintype.exists_ne_map_eq_of_card_lt col (by simp)
    have hceq : c (x k₁) = c (x k₂) := congrArg Fin.val hcol
    have hwlog : ∃ i j : Fin (R + 1), i.val < j.val ∧ c (x i) = c (x j) := by
      rcases lt_trichotomy k₁.val k₂.val with hlt | heq | hgt
      · exact ⟨k₁, k₂, hlt, hceq⟩
      · exact absurd (Fin.ext heq) hne
      · exact ⟨k₂, k₁, hgt, hceq.symm⟩
    obtain ⟨i, j, hij, hcij⟩ := hwlog
    have hi_le : i.val ≤ R - 1 := by omega
    by_cases hjR : j.val = R
    · have hxi : x i = (∑ l ∈ Finset.Icc i.val (R - 1), d l) + s := by
        simp [x, show i.val ≠ R by omega]
      have hxj : x j = s := by simp [x, hjR]
      rw [hxi, hxj] at hcij
      exact ⟨∑ l ∈ Finset.Icc i.val (R - 1), d l, hsum_mem_B (R -
        1) d hd_mem i.val hi_le, hcij.symm⟩
    · have hj_le : j.val ≤ R - 1 := by omega
      have hj_pos : 0 < j.val := by omega
      have hxi : x i = (∑ l ∈ Finset.Icc i.val (R - 1), d l) + s := by
        simp [x, show i.val ≠ R by omega]
      have hxj : x j = (∑ l ∈ Finset.Icc j.val (R - 1), d l) + s := by
        simp [x, hjR]
      have hsplit : ∑ l ∈ Finset.Icc i.val (R - 1), d l =
          (∑ l ∈ Finset.Icc i.val (j.val - 1), d l) + ∑ l ∈ Finset.Icc j.val (R - 1), d l := by
        have hunion : Finset.Icc i.val (j.val - 1) ∪ Finset.Icc j.val (R - 1) =
            Finset.Icc i.val (R - 1) := by
          ext l; simp only [Finset.mem_union, Finset.mem_Icc]; omega
        have hdisj : Disjoint (Finset.Icc i.val (j.val - 1)) (Finset.Icc j.val (R - 1)) := by
          rw [Finset.disjoint_left]; intro l h1 h2
          rw [Finset.mem_Icc] at h1 h2; omega
        rw [← Finset.sum_union hdisj, hunion]
      have hb_mem : ∑ l ∈ Finset.Icc i.val (j.val - 1), d l ∈ B (j.val - 1) :=
        hsum_mem_B (j.val - 1) d (fun m hm ↦ hd_mem m (by omega)) i.val (by omega)
      have hbad := hd_bad j.val hj_pos hj_le
      rw [hxi, hxj, hsplit, add_assoc] at hcij
      exact absurd ⟨∑ l ∈ Finset.Icc i.val (j.val - 1), d l, hb_mem, hcij.symm⟩ hbad
  refine hno (B (R - 1)) (M (R - 1)) (hvalid (R - 1)) fun D' hD' ↦ ?_
  let K := max (M (R - 1)) (listBitBound D')
  refine ⟨2 ^ K, Nat.two_pow_pos K, dvd_rfl, fun d hd ↦ ?_⟩
  obtain ⟨hdpos, hddvd, -⟩ := blockNU_props_of_isBlockListAbove hD' hd
  exact hhalf_all (d + 2 ^ K) (Nat.add_pos_left hdpos _)
    (dvd_add hddvd (Nat.pow_dvd_pow 2 (le_max_left _ _)))

/-! ### 3. Uniform `Z''` search program for Lemma 2.5 -/

private lemma primrec_l25MatrixArg :
    Primrec fun q : ℕ ↦
      Nat.pair (Nat.pair q.unpair.1.unpair.1 (Nat.pair q.unpair.1.unpair.2 q.unpair.2.unpair.1))
        q.unpair.2.unpair.2 :=
  Primrec₂.natPair.comp
    (Primrec₂.natPair.comp
      (Primrec.fst.comp (Primrec.unpair.comp (Primrec.fst.comp Primrec.unpair)))
      (Primrec₂.natPair.comp
        (Primrec.snd.comp (Primrec.unpair.comp (Primrec.fst.comp Primrec.unpair)))
        (Primrec.fst.comp (Primrec.unpair.comp (Primrec.snd.comp Primrec.unpair)))))
    (Primrec.snd.comp (Primrec.unpair.comp (Primrec.snd.comp Primrec.unpair)))

private lemma primrec_l25MatrixComb :
    Primrec fun p : ℕ ↦
      let q := p.unpair.1
      let B : List ℕ := ofNat (List ℕ) q.unpair.1.unpair.1
      let M : ℕ := q.unpair.1.unpair.2
      let D : List ℕ := ofNat (List ℕ) q.unpair.2.unpair.1
      let good := p.unpair.2
      if validFinSetBool B M && (!isBlockListAbove M D || decide (good = 1)) then 1 else 0 := by
  have hq : Primrec fun p : ℕ ↦ p.unpair.1 := Primrec.fst.comp Primrec.unpair
  have hB : Primrec fun p : ℕ ↦ ofNat (List ℕ) p.unpair.1.unpair.1.unpair.1 :=
    (Primrec.ofNat (List ℕ)).comp
      (Primrec.fst.comp (Primrec.unpair.comp (Primrec.fst.comp (Primrec.unpair.comp hq))))
  have hM : Primrec fun p : ℕ ↦ p.unpair.1.unpair.1.unpair.2 :=
    Primrec.snd.comp (Primrec.unpair.comp (Primrec.fst.comp (Primrec.unpair.comp hq)))
  have hD : Primrec fun p : ℕ ↦ ofNat (List ℕ) p.unpair.1.unpair.2.unpair.1 :=
    (Primrec.ofNat (List ℕ)).comp
      (Primrec.fst.comp (Primrec.unpair.comp (Primrec.snd.comp (Primrec.unpair.comp hq))))
  have hgood : Primrec fun p : ℕ ↦ p.unpair.2 := Primrec.snd.comp Primrec.unpair
  have hv := primrec₂_validFinSetBool.comp hB hM
  have hab := primrec₂_isBlockListAbove.comp hM hD
  have h1 := (PrimrecRel.decide (R := (· = ·)) Primrec.eq).comp hgood (Primrec.const 1)
  have hcond := Primrec.and.comp hv (Primrec.or.comp (Primrec.not.comp hab) h1)
  exact Primrec.ite (Primrec.eq.comp hcond (Primrec.const true)) (Primrec.const 1) (Primrec.const 0)

private noncomputable def lemma25MatrixCode (ec : Code) : Code :=
  Code.comp (primCode primrec_l25MatrixComb)
    (Code.pair idCode (Code.comp (lemma24GoodStepCode ec) (primCode primrec_l25MatrixArg)))

private lemma primrec_lemma25MatrixCode : Primrec lemma25MatrixCode :=
  Code.primrec₂_comp.comp (Primrec.const (primCode primrec_l25MatrixComb))
    (Code.primrec₂_pair.comp (Primrec.const idCode)
      (Code.primrec₂_comp.comp primrec_lemma24GoodStepCode
        (Primrec.const (primCode primrec_l25MatrixArg))))

/-- **Effective Towsner Lemma 2.5 (`lemma25SearchCode`)**: given a `Z`-program `ec` computing a
finite-range coloring `c`, constructs a `Z.jump.jump`-program that on input `0` outputs
`Nat.pair (encode B) M` satisfying `ValidFinSet B M ∧ NotCase1 c B M`. -/
noncomputable def lemma25SearchCode (ec : Code) : Code :=
  findTrueCode (Code.comp (decidePi2Code (lemma25MatrixCode ec)) Code.right)

/-- `lemma25SearchCode` is primitive recursive in `ec`. -/
theorem primrec_lemma25SearchCode : Primrec lemma25SearchCode :=
  primrec_findTrueCode.comp <|
    Code.primrec₂_comp.comp (primrec_decidePi2Code.comp primrec_lemma25MatrixCode)
      (Primrec.const Code.right)

/-- Semantic correctness of `lemma25SearchCode` (Towsner Lemma 2.5): relative to `Z.jump.jump`,
it outputs a pair `Nat.pair (encode B) M` with `ValidFinSet B M ∧ NotCase1 c B M`. -/
theorem eval_lemma25SearchCode {Z : Set ℕ} {ec : Code} {c : ℕ → ℕ} {R : ℕ}
    (hR : 0 < R) (hc : ∀ x, Code.eval Z.oracle ec x = Part.some (c x))
    (hbd : ∀ x > 0, c x < R) :
    ∃ B : List ℕ, ∃ M : ℕ,
      Code.eval Z.jump.jump.oracle (lemma25SearchCode ec) 0 =
        Part.some (Nat.pair (encode B) M) ∧
      ValidFinSet B M ∧ NotCase1 c B M := by
  classical
  have hmat : ∀ p u v : ℕ,
      Code.eval Z.oracle (lemma25MatrixCode ec) (Nat.pair p (Nat.pair u v)) =
        Part.some (if ValidFinSet (ofNat (List ℕ) p.unpair.1) p.unpair.2 ∧
          (isBlockListAbove p.unpair.2 (ofNat (List ℕ) u) = true →
            Lemma24GoodStep c (ofNat (List ℕ) p.unpair.1) (ofNat (List ℕ) u) p.unpair.2 v)
          then 1 else 0) := by
    intro p u v
    let B := ofNat (List ℕ) p.unpair.1
    let M := p.unpair.2
    let D := ofNat (List ℕ) u
    rw [lemma25MatrixCode, Code.eval_comp, Code.eval_pair, eval_idCode, Code.eval_comp,
      eval_primCode, pfun_bind_some]
    simp only [Nat.unpair_pair]
    have hstep := eval_lemma24GoodStepCode hc B D M v
    have hBenc : encode B = p.unpair.1 := encode_ofNat _
    have hDenc : encode D = u := encode_ofNat _
    rw [hBenc, hDenc] at hstep
    rw [hstep]
    simp only [Seq.seq, Part.map_eq_map, Part.map_some, Part.bind_some]
    rw [pfun_bind_some, eval_primCode]
    simp only [Nat.unpair_pair]
    have hiff : (validFinSetBool B M &&
        (!isBlockListAbove M D || decide ((if Lemma24GoodStep c B D M v then 1 else 0) = 1))) =
        true ↔ ValidFinSet B M ∧ (isBlockListAbove M D = true → Lemma24GoodStep c B D M v) := by
      rw [Bool.and_eq_true, validFinSetBool_eq_true_iff, Bool.or_eq_true, Bool.not_eq_true',
        decide_eq_true_eq]
      refine and_congr_right fun _ ↦ ?_
      by_cases hab : isBlockListAbove M D = true <;> by_cases hg : Lemma24GoodStep c B D M v <;>
        simp [hab, hg]
    change Part.some (if (validFinSetBool B M &&
        (!isBlockListAbove M D || decide ((if Lemma24GoodStep c B D M v then 1 else 0) = 1))) =
        true then 1 else 0) = Part.some (if ValidFinSet B M ∧
          (isBlockListAbove M D = true → Lemma24GoodStep c B D M v) then 1 else 0)
    exact congrArg Part.some (if_congr hiff rfl rfl)
  have hpi2 : ∀ p : ℕ,
      Code.eval Z.jump.jump.oracle (Code.comp (decidePi2Code (lemma25MatrixCode ec)) Code.right)
        (Nat.pair 0 p) =
      Part.some (if ValidFinSet (ofNat (List ℕ) p.unpair.1) p.unpair.2 ∧
        NotCase1 c (ofNat (List ℕ) p.unpair.1) p.unpair.2 then 1 else 0) := by
    intro p
    rw [Code.eval_comp, Code.eval_right, pfun_bind_some, Nat.unpair_pair]
    have hdec := eval_decidePi2Code (hmat p)
    rw [hdec]
    congr 1
    refine if_congr ?_ rfl rfl
    constructor
    · intro h
      have hv : ValidFinSet (ofNat (List ℕ) p.unpair.1) p.unpair.2 := (h 0).choose_spec.1
      refine ⟨hv, fun D hD ↦ ?_⟩
      obtain ⟨s, -, hs⟩ := h (encode D)
      rw [ofNat_encode] at hs
      exact ⟨s, hs hD⟩
    · rintro ⟨hv, hnc⟩ u
      by_cases hab : isBlockListAbove p.unpair.2 (ofNat (List ℕ) u) = true
      · obtain ⟨s, hs⟩ := hnc (ofNat (List ℕ) u) hab
        exact ⟨s, hv, fun _ ↦ hs⟩
      · exact ⟨0, hv, fun h ↦ absurd h hab⟩
  obtain ⟨B₀, M₀, hV₀, hNC₀⟩ := exists_notCase1_of_colorBound hR hbd
  have hex : ∃ p : ℕ, ValidFinSet (ofNat (List ℕ) p.unpair.1) p.unpair.2 ∧
      NotCase1 c (ofNat (List ℕ) p.unpair.1) p.unpair.2 :=
    ⟨Nat.pair (encode B₀) M₀, by simpa using hV₀, by simpa using hNC₀⟩
  have hres := eval_findTrueCode hpi2 hex
  let p := Nat.find hex
  have hp_spec := Nat.find_spec hex
  refine ⟨ofNat (List ℕ) p.unpair.1, p.unpair.2, ?_, hp_spec.1, hp_spec.2⟩
  simpa [lemma25SearchCode, p, encode_ofNat, Nat.pair_unpair] using hres

end PaperLib.Computability

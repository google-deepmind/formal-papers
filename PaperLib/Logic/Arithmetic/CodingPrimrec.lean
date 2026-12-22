/-
Copyright (c) 2026 The FormalPapers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Computability.Primrec.List
public import PaperLib.Logic.Arithmetic.ArithSyntax

import Mathlib.Tactic.Linarith

/-!
# Primitive Recursive Gödel Coding and Syntactic Operations on Arithmetic

This module establishes `Primcodable` instances on well-scoped first-order arithmetic terms
(`ArithTerm n`) and formulas (`ArithFormula n`, including `ArithSentence`), and proves that numeral
encoding, variable weakening, single-variable substitution, unary numeral instantiation, and
diagonal self-instantiation on Gödel codes are primitive recursive.

## Main definitions

- `PaperLib.Logic.Arithmetic.instPrimcodableArithTerm`,
  `PaperLib.Logic.Arithmetic.instPrimcodableArithFormula`: `Primcodable` instances for `ArithTerm n`
  and `ArithFormula n`.
- `PaperLib.Logic.Arithmetic.normTermCode`, `PaperLib.Logic.Arithmetic.normFormulaCode`,
  `PaperLib.Logic.Arithmetic.weakenFormulaCode`, `PaperLib.Logic.Arithmetic.subst0FormulaCode`:
  code-level normalizers, weakening, and bound-variable substitution across runtime arity `n`.
- `PaperLib.Logic.Arithmetic.encodeNumeral`: arity-independent Gödel code of numeral `k`.
- `PaperLib.Logic.Arithmetic.applyInst1Code`, `PaperLib.Logic.Arithmetic.diagCodeFn`: code-level
  unary instantiation and diagonal self-instantiation.

## Main results

- `PaperLib.Logic.Arithmetic.primrec₂_normTermCode`,
  `PaperLib.Logic.Arithmetic.primrec₂_normFormulaCode`,
  `PaperLib.Logic.Arithmetic.primrec₂_weakenFormulaCode`,
  `PaperLib.Logic.Arithmetic.primrec_subst0FormulaCode`: primitive recursiveness of runtime-arity
  syntax operations on Gödel codes.
- `PaperLib.Logic.Arithmetic.primrec_ofNatFormula`,
  `PaperLib.Logic.Arithmetic.primrec_encodeNumeral`,
  `PaperLib.Logic.Arithmetic.primrec_weakenFormula`,
  `PaperLib.Logic.Arithmetic.primrec_subst0Formula`,
  `PaperLib.Logic.Arithmetic.primrec_inst1`,
  `PaperLib.Logic.Arithmetic.primrec_instParam`,
  `PaperLib.Logic.Arithmetic.primrec_impFormula`,
  `PaperLib.Logic.Arithmetic.primrec_allFormula`,
  `PaperLib.Logic.Arithmetic.primrec_eqFormula`,
  `PaperLib.Logic.Arithmetic.primrec_leFormula`,
  `PaperLib.Logic.Arithmetic.primrec_numeralTerm`,
  `PaperLib.Logic.Arithmetic.primrec_addTerm`,
  `PaperLib.Logic.Arithmetic.primrec_mulTerm`,
  `PaperLib.Logic.Arithmetic.primrec_substConstFormula`,
  `PaperLib.Logic.Arithmetic.primrec₂_applyInst1Code`,
  `PaperLib.Logic.Arithmetic.primrec_diagCodeFn`: primitive recursiveness of syntax decoders,
  constructors, and substitution operations.

## References

- K. Gödel, "Über formal unentscheidbare Sätze der Principia Mathematica und verwandter Systeme I,"
  *Monatshefte für Mathematik und Physik* **38** (1931), 173–198, doi:10.1007/BF01700692.
- R. Kaye, *Models of Peano Arithmetic*, Oxford Logic Guides **15**, Clarendon Press, Oxford,
  1991, ISBN 978-0-19-853213-2.
* W. Ackermann (1937), Die Widerspruchsfreiheit der allgemeinen Mengenlehre, Math. Ann. 114,
  305-315 — Ackermann bit-coding of hereditarily finite sets missing from
  AckermannUniformEncoding.lean.
* P. Elias (1975), Universal codeword sets and representations of the integers, IEEE Trans.
  Inform. Theory 21(2), 194-203 — Elias gamma and delta prefix codes missing from
  AckermannUniformEncoding.lean.
* Related mechanization: Coq: R. O'Connor (2005), Essential Incompleteness of Arithmetic
  Verified by Coq, TPHOLs 2005 (related formalization of representability and Gödel's first
  incompleteness theorem)
* Related mechanization: Isabelle/HOL: L. C. Paulson (2015), A Mechanised Proof of Gödel's
  Incompleteness Theorems Using Nominal Isabelle, J. Autom. Reasoning 55 / AFP
  HereditarilyFinite & Incompleteness.
* Angshul Majumdar, *Universal NP-Hardness of Clustering under General Utilities*,
  arXiv:2603.00210 (2026) (source licensed under CC BY 4.0).

## Tags

Gödel numbering, primitive recursive, syntax encoding, first-order arithmetic
-/

public section

namespace PaperLib.Logic.Arithmetic

private lemma unpair_right_lt_of_fst_ne_zero {m : ℕ} (h : m.unpair.1 ≠ 0) : m.unpair.2 < m := by
  have hp := lt_pair_of_pos_left (tag := m.unpair.1) (pay := m.unpair.2) (Nat.pos_of_ne_zero h)
  rwa [Nat.pair_unpair] at hp

private lemma termFuel_ind {α : Type*} (aux : ℕ → ℕ → α)
    (hstep : ∀ {m f₁ f₂ : ℕ},
      (∀ y < m, aux f₁ y = aux f₂ y) → aux (f₁ + 1) m = aux (f₂ + 1) m) :
    ∀ (m fuel : ℕ), m < fuel → aux fuel m = aux (m + 1) m := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro fuel hfuel
    rcases fuel with _ | fuel
    · omega
    exact hstep fun y hy ↦ (ih y hy fuel (by omega)).trans (ih y hy m hy).symm

private def termCodeStep {α : Type*} (dflt : α) (on0 on1 : ℕ → α)
    (on2 : α → α) (on3 on4 : α → α → α) (rec : ℕ → α) (k : ℕ) : α :=
  let tag := k.unpair.1
  let pay := k.unpair.2
  if tag = 0 then on0 pay
  else if tag = 1 then on1 pay
  else if tag = 2 then on2 (rec pay)
  else if tag = 3 then on3 (rec pay.unpair.1) (rec pay.unpair.2)
  else if tag = 4 then on4 (rec pay.unpair.1) (rec pay.unpair.2)
  else dflt

private lemma termCodeStep_congr {α : Type*} (dflt : α) (on0 on1 : ℕ → α)
    (on2 : α → α) (on3 on4 : α → α → α) {f g : ℕ → α} {m : ℕ}
    (hfg : ∀ y < m, f y = g y) :
    termCodeStep dflt on0 on1 on2 on3 on4 f m =
      termCodeStep dflt on0 on1 on2 on3 on4 g m := by
  dsimp only [termCodeStep]
  rcases htag : m.unpair.1 with _ | _ | _ | _ | _ | t
  · rfl
  · rfl
  · have hpay : m.unpair.2 < m := unpair_right_lt_of_fst_ne_zero (by omega)
    simp [hfg m.unpair.2 hpay]
  · have hpay : m.unpair.2 < m := unpair_right_lt_of_fst_ne_zero (by omega)
    simp [hfg _ (lt_of_le_of_lt (Nat.unpair_left_le _) hpay),
      hfg _ (lt_of_le_of_lt (Nat.unpair_right_le _) hpay)]
  · have hpay : m.unpair.2 < m := unpair_right_lt_of_fst_ne_zero (by omega)
    simp [hfg _ (lt_of_le_of_lt (Nat.unpair_left_le _) hpay),
      hfg _ (lt_of_le_of_lt (Nat.unpair_right_le _) hpay)]
  · simp

private lemma decodeTermAux_eq_ofNatTerm {n : ℕ} :
    ∀ (m fuel : ℕ), m < fuel → decodeTermAux fuel n m = ofNatTerm n m :=
  termFuel_ind (fun fuel k ↦ decodeTermAux fuel n k) fun hrec ↦ by
    rw [decodeTermAux_succ, decodeTermAux_succ]
    exact termCodeStep_congr (.zero : ArithTerm n)
      (fun pay ↦ if h : pay < n then .var ⟨pay, h⟩ else .zero)
      (fun _ ↦ .zero) .succ .add .mul hrec

private lemma decodeFormulaAux_eq_ofNatFormula :
    ∀ (m n fuel : ℕ), m < fuel → decodeFormulaAux fuel n m = ofNatFormula n m := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro n fuel hfuel
    rcases fuel with _ | fuel
    · omega
    rw [ofNatFormula_eq_decodeFormulaAux, decodeFormulaAux_succ, decodeFormulaAux_succ]
    dsimp only []
    rcases htag : m.unpair.1 with _ | _ | _ | _ | _ | t
    · rfl
    · rfl
    · rfl
    · have hpay : m.unpair.2 < m := unpair_right_lt_of_fst_ne_zero (by omega)
      have hp1 : m.unpair.2.unpair.1 < m := lt_of_le_of_lt (Nat.unpair_left_le _) hpay
      have hp2 : m.unpair.2.unpair.2 < m := lt_of_le_of_lt (Nat.unpair_right_le _) hpay
      simp [ih _ hp1 n fuel (by omega), ih _ hp2 n fuel (by omega),
        ih _ hp1 n m hp1, ih _ hp2 n m hp2]
    · have hpay : m.unpair.2 < m := unpair_right_lt_of_fst_ne_zero (by omega)
      simp [ih _ hpay (n + 1) fuel (by omega), ih _ hpay (n + 1) m hpay]
    · simp

private def encodeTermStep (onVar : ℕ → ℕ) (rec : ℕ → ℕ) (k : ℕ) : ℕ :=
  termCodeStep (Nat.pair 1 0) onVar (fun _ ↦ Nat.pair 1 0)
    (Nat.pair 2) (fun a b ↦ Nat.pair 3 (Nat.pair a b)) (fun a b ↦ Nat.pair 4 (Nat.pair a b))
    rec k

private lemma primrec₂_encodeTermRec {α : Type*} [Primcodable α] (onVar : α → ℕ → ℕ)
    (honVar : Primrec₂ onVar) (f : α → ℕ → ℕ)
    (hf : ∀ (a : α) (k : ℕ), f a k = encodeTermStep (onVar a) (f a) k) :
    Primrec₂ f := by
  let gBody : α × List ℕ → ℕ := fun p ↦
    encodeTermStep (onVar p.1) (fun y ↦ p.2.getD y 0) p.2.length
  have hk : Primrec (fun p : α × List ℕ ↦ p.2.length) := Primrec.list_length.comp Primrec.snd
  have htag : Primrec (fun p : α × List ℕ ↦ p.2.length.unpair.1) :=
    Primrec.fst.comp (Primrec.unpair.comp hk)
  have hpay : Primrec (fun p : α × List ℕ ↦ p.2.length.unpair.2) :=
    Primrec.snd.comp (Primrec.unpair.comp hk)
  have hp1 : Primrec (fun p : α × List ℕ ↦ p.2.length.unpair.2.unpair.1) :=
    Primrec.fst.comp (Primrec.unpair.comp hpay)
  have hp2 : Primrec (fun p : α × List ℕ ↦ p.2.length.unpair.2.unpair.2) :=
    Primrec.snd.comp (Primrec.unpair.comp hpay)
  have hgetPay : Primrec (fun p : α × List ℕ ↦ p.2.getD p.2.length.unpair.2 0) :=
    (Primrec.list_getD 0).comp Primrec.snd hpay
  have hget1 : Primrec (fun p : α × List ℕ ↦ p.2.getD p.2.length.unpair.2.unpair.1 0) :=
    (Primrec.list_getD 0).comp Primrec.snd hp1
  have hget2 : Primrec (fun p : α × List ℕ ↦ p.2.getD p.2.length.unpair.2.unpair.2 0) :=
    (Primrec.list_getD 0).comp Primrec.snd hp2
  have hgBody : Primrec gBody := by
    refine Primrec.ite ((Primrec.eq (α := ℕ)).comp htag (Primrec.const 0))
      (honVar.comp Primrec.fst hpay) ?_
    refine Primrec.ite ((Primrec.eq (α := ℕ)).comp htag (Primrec.const 1))
      (Primrec.const (Nat.pair 1 0)) ?_
    refine Primrec.ite ((Primrec.eq (α := ℕ)).comp htag (Primrec.const 2))
      (Primrec₂.natPair.comp (Primrec.const 2) hgetPay) ?_
    refine Primrec.ite ((Primrec.eq (α := ℕ)).comp htag (Primrec.const 3))
      (Primrec₂.natPair.comp (Primrec.const 3) (Primrec₂.natPair.comp hget1 hget2)) ?_
    exact Primrec.ite ((Primrec.eq (α := ℕ)).comp htag (Primrec.const 4))
      (Primrec₂.natPair.comp (Primrec.const 4) (Primrec₂.natPair.comp hget1 hget2))
      (Primrec.const (Nat.pair 1 0))
  let g : α → List ℕ → Option ℕ := fun a IH ↦ some (gBody (a, IH))
  have hg : Primrec₂ g := Primrec.to₂ (Primrec.option_some_iff.2 hgBody)
  refine Primrec.nat_strong_rec f hg fun a k ↦ ?_
  dsimp only [g, gBody, encodeTermStep]
  rw [List.length_map, List.length_range]
  congr 1
  rw [hf a k]
  exact (termCodeStep_congr (Nat.pair 1 0) (onVar a) (fun _ ↦ Nat.pair 1 0)
    (Nat.pair 2) (fun u v ↦ Nat.pair 3 (Nat.pair u v)) (fun u v ↦ Nat.pair 4 (Nat.pair u v))
    fun y hy ↦ by simp [List.getD_eq_getElem?_getD, hy]).symm

/-- Canonical Gödel code `encodeTerm (ofNatTerm n k)` at runtime arity `n`. -/
@[expose]
def normTermCode (n k : ℕ) : ℕ :=
  encodeTerm (ofNatTerm n k)

/-- Explicit expression for `normTermCode`. -/
theorem normTermCode_eq_encodeTerm (n k : ℕ) :
    normTermCode n k = encodeTerm (ofNatTerm n k) := rfl

@[simp]
theorem normTermCode_encodeTerm {n : ℕ} (t : ArithTerm n) :
    normTermCode n (encodeTerm t) = encodeTerm t := by
  simp [normTermCode]

/-- `normTermCode` is primitive recursive. -/
theorem primrec₂_normTermCode : Primrec₂ normTermCode := by
  have honVar : Primrec₂ (fun n pay : ℕ ↦ if pay < n then Nat.pair 0 pay else Nat.pair 1 0) :=
    Primrec.to₂ (Primrec.ite (Primrec.nat_lt.comp Primrec.snd Primrec.fst)
      (Primrec₂.natPair.comp (Primrec.const 0) Primrec.snd)
      (Primrec.const (Nat.pair 1 0)))
  refine primrec₂_encodeTermRec _ honVar normTermCode fun n k ↦ ?_
  rw [normTermCode, ofNatTerm_eq_decodeTermAux, decodeTermAux_succ]
  dsimp only [encodeTermStep, termCodeStep]
  rcases htag : k.unpair.1 with _ | _ | _ | _ | _ | t
  · split_ifs <;> simp
  · simp
  · have hpay_lt : k.unpair.2 < k := unpair_right_lt_of_fst_ne_zero (by omega)
    simp [normTermCode, decodeTermAux_eq_ofNatTerm k.unpair.2 k hpay_lt]
  · have hpay_lt : k.unpair.2 < k := unpair_right_lt_of_fst_ne_zero (by omega)
    simp [normTermCode,
      decodeTermAux_eq_ofNatTerm _ k (lt_of_le_of_lt (Nat.unpair_left_le _) hpay_lt),
      decodeTermAux_eq_ofNatTerm _ k (lt_of_le_of_lt (Nat.unpair_right_le _) hpay_lt)]
  · have hpay_lt : k.unpair.2 < k := unpair_right_lt_of_fst_ne_zero (by omega)
    simp [normTermCode,
      decodeTermAux_eq_ofNatTerm _ k (lt_of_le_of_lt (Nat.unpair_left_le _) hpay_lt),
      decodeTermAux_eq_ofNatTerm _ k (lt_of_le_of_lt (Nat.unpair_right_le _) hpay_lt)]
  · simp

/-- Canonical Gödel code `encodeFormula (ofNatFormula n k)` at runtime arity `n`. -/
@[expose]
def normFormulaCode (n k : ℕ) : ℕ :=
  encodeFormula (ofNatFormula n k)

/-- Explicit expression for `normFormulaCode`. -/
theorem normFormulaCode_eq_encodeFormula (n k : ℕ) :
    normFormulaCode n k = encodeFormula (ofNatFormula n k) := rfl

@[simp]
theorem normFormulaCode_encodeFormula {n : ℕ} (φ : ArithFormula n) :
    normFormulaCode n (encodeFormula φ) = encodeFormula φ := by
  simp [normFormulaCode]

private def normFormulaRow (B k : ℕ) : List ℕ :=
  (List.range (B - k)).map (fun n ↦ normFormulaCode n k)

/-- `normFormulaCode` is primitive recursive. -/
theorem primrec₂_normFormulaCode : Primrec₂ normFormulaCode := by
  let stepOne : (ℕ × List (List ℕ)) × ℕ → ℕ := fun q ↦
    let IH := q.1.2
    let k := IH.length
    let n := q.2
    let tag := k.unpair.1
    let pay := k.unpair.2
    if tag = 0 then
      Nat.pair 0 (Nat.pair (normTermCode n pay.unpair.1) (normTermCode n pay.unpair.2))
    else if tag = 1 then
      Nat.pair 1 (Nat.pair (normTermCode n pay.unpair.1) (normTermCode n pay.unpair.2))
    else if tag = 2 then Nat.pair 2 0
    else if tag = 3 then
      Nat.pair 3 (Nat.pair ((IH.getD pay.unpair.1 []).getD n 0)
        ((IH.getD pay.unpair.2 []).getD n 0))
    else if tag = 4 then
      Nat.pair 4 ((IH.getD pay []).getD (n + 1) 0)
    else Nat.pair 2 0
  have hIH : Primrec (fun q : (ℕ × List (List ℕ)) × ℕ ↦ q.1.2) :=
    Primrec.snd.comp Primrec.fst
  have hk : Primrec (fun q : (ℕ × List (List ℕ)) × ℕ ↦ q.1.2.length) :=
    Primrec.list_length.comp hIH
  have hn : Primrec (fun q : (ℕ × List (List ℕ)) × ℕ ↦ q.2) := Primrec.snd
  have htag : Primrec (fun q : (ℕ × List (List ℕ)) × ℕ ↦ q.1.2.length.unpair.1) :=
    Primrec.fst.comp (Primrec.unpair.comp hk)
  have hpay : Primrec (fun q : (ℕ × List (List ℕ)) × ℕ ↦ q.1.2.length.unpair.2) :=
    Primrec.snd.comp (Primrec.unpair.comp hk)
  have hp1 : Primrec (fun q : (ℕ × List (List ℕ)) × ℕ ↦ q.1.2.length.unpair.2.unpair.1) :=
    Primrec.fst.comp (Primrec.unpair.comp hpay)
  have hp2 : Primrec (fun q : (ℕ × List (List ℕ)) × ℕ ↦ q.1.2.length.unpair.2.unpair.2) :=
    Primrec.snd.comp (Primrec.unpair.comp hpay)
  have hnt1 : Primrec (fun q : (ℕ × List (List ℕ)) × ℕ ↦
      normTermCode q.2 q.1.2.length.unpair.2.unpair.1) :=
    primrec₂_normTermCode.comp hn hp1
  have hnt2 : Primrec (fun q : (ℕ × List (List ℕ)) × ℕ ↦
      normTermCode q.2 q.1.2.length.unpair.2.unpair.2) :=
    primrec₂_normTermCode.comp hn hp2
  have hrowPay : Primrec (fun q : (ℕ × List (List ℕ)) × ℕ ↦
      (q.1.2.getD q.1.2.length.unpair.2 []).getD (q.2 + 1) 0) :=
    (Primrec.list_getD 0).comp ((Primrec.list_getD []).comp hIH hpay) (Primrec.succ.comp hn)
  have hrow1 : Primrec (fun q : (ℕ × List (List ℕ)) × ℕ ↦
      (q.1.2.getD q.1.2.length.unpair.2.unpair.1 []).getD q.2 0) :=
    (Primrec.list_getD 0).comp ((Primrec.list_getD []).comp hIH hp1) hn
  have hrow2 : Primrec (fun q : (ℕ × List (List ℕ)) × ℕ ↦
      (q.1.2.getD q.1.2.length.unpair.2.unpair.2 []).getD q.2 0) :=
    (Primrec.list_getD 0).comp ((Primrec.list_getD []).comp hIH hp2) hn
  have hstep : Primrec stepOne := by
    refine Primrec.ite ((Primrec.eq (α := ℕ)).comp htag (Primrec.const 0))
      (Primrec₂.natPair.comp (Primrec.const 0) (Primrec₂.natPair.comp hnt1 hnt2)) ?_
    refine Primrec.ite ((Primrec.eq (α := ℕ)).comp htag (Primrec.const 1))
      (Primrec₂.natPair.comp (Primrec.const 1) (Primrec₂.natPair.comp hnt1 hnt2)) ?_
    refine Primrec.ite ((Primrec.eq (α := ℕ)).comp htag (Primrec.const 2))
      (Primrec.const (Nat.pair 2 0)) ?_
    refine Primrec.ite ((Primrec.eq (α := ℕ)).comp htag (Primrec.const 3))
      (Primrec₂.natPair.comp (Primrec.const 3) (Primrec₂.natPair.comp hrow1 hrow2)) ?_
    exact Primrec.ite ((Primrec.eq (α := ℕ)).comp htag (Primrec.const 4))
      (Primrec₂.natPair.comp (Primrec.const 4) hrowPay)
      (Primrec.const (Nat.pair 2 0))
  let g : ℕ → List (List ℕ) → Option (List ℕ) := fun B IH ↦
    some ((List.range (B - IH.length)).map (fun n ↦ stepOne ((B, IH), n)))
  have hg : Primrec₂ g := Primrec.to₂ (Primrec.option_some_iff.2
    (Primrec.list_map
      (Primrec.list_range.comp (Primrec.nat_sub.comp Primrec.fst
        (Primrec.list_length.comp Primrec.snd)))
      hstep.to₂))
  have hrow : Primrec₂ normFormulaRow := by
    refine Primrec.nat_strong_rec normFormulaRow hg fun B k ↦ ?_
    dsimp only [g, normFormulaRow]
    rw [List.length_map, List.length_range]
    congr 1
    refine List.map_congr_left fun n hn_mem ↦ ?_
    have hn_lt : n < B - k := List.mem_range.mp hn_mem
    dsimp only [stepOne]
    rw [List.length_map, List.length_range]
    rw [normFormulaCode, ofNatFormula_eq_decodeFormulaAux, decodeFormulaAux_succ]
    dsimp only []
    by_cases h0 : k.unpair.1 = 0
    · simp [h0, normTermCode]
    by_cases h1 : k.unpair.1 = 1
    · simp [h1, normTermCode]
    by_cases h2 : k.unpair.1 = 2
    · simp [h2]
    have hpay_lt : k.unpair.2 < k := unpair_right_lt_of_fst_ne_zero h0
    by_cases h3 : k.unpair.1 = 3
    · have hp1_lt : k.unpair.2.unpair.1 < k := lt_of_le_of_lt (Nat.unpair_left_le _) hpay_lt
      have hp2_lt : k.unpair.2.unpair.2 < k := lt_of_le_of_lt (Nat.unpair_right_le _) hpay_lt
      have hn1 : n < B - k.unpair.2.unpair.1 := by omega
      have hn2 : n < B - k.unpair.2.unpair.2 := by omega
      simp only [h3, ↓reduceIte, normFormulaRow, List.getD_eq_getElem?_getD,
        List.getElem?_map, List.getElem?_range, hn1, hn2, Option.map_some, Option.getD_some,
        hp1_lt, hp2_lt]
      simp [normFormulaCode,
        decodeFormulaAux_eq_ofNatFormula _ n k hp1_lt,
        decodeFormulaAux_eq_ofNatFormula _ n k hp2_lt]
    by_cases h4 : k.unpair.1 = 4
    · have hn_succ : n + 1 < B - k.unpair.2 := by omega
      simp only [h4, ↓reduceIte, normFormulaRow, List.getD_eq_getElem?_getD,
        List.getElem?_map, List.getElem?_range, hn_succ, Option.map_some, Option.getD_some,
        hpay_lt]
      simp [normFormulaCode,
        decodeFormulaAux_eq_ofNatFormula _ (n + 1) k hpay_lt]
    simp [h0, h1, h2, h3, h4]
  have hmain : Primrec (fun p : ℕ × ℕ ↦ (normFormulaRow (p.1 + p.2 + 1) p.2).getD p.1 0) :=
    (Primrec.list_getD 0).comp
      (hrow.comp (Primrec.succ.comp (Primrec.nat_add.comp Primrec.fst Primrec.snd)) Primrec.snd)
      Primrec.fst
  refine hmain.to₂.of_eq fun n k ↦ ?_
  have hlt : n < (n + k + 1) - k := by omega
  simp [normFormulaRow, List.getD_eq_getElem?_getD, hlt]

/-- `ArithTerm n` is `Primcodable` for every free-variable arity `n`. -/
instance instPrimcodableArithTerm (n : ℕ) : Primcodable (ArithTerm n) where
  prim := by
    have hp : Primrec (fun k : ℕ ↦ if normTermCode n k = k then k + 1 else 0) :=
      Primrec.ite
        ((Primrec.eq (α := ℕ)).comp (primrec₂_normTermCode.comp (Primrec.const n) Primrec.id)
          Primrec.id)
        Primrec.succ (Primrec.const 0)
    have hnat : Nat.Primrec (fun k : ℕ ↦ if normTermCode n k = k then k + 1 else 0) :=
      by simpa using Primrec.nat_iff.mp hp
    refine hnat.of_eq fun k ↦ ?_
    change (if normTermCode n k = k then k + 1 else 0) =
      Encodable.encode (if encodeTerm (ofNatTerm n k) = k then some (ofNatTerm n k) else none)
    dsimp only [normTermCode]
    split_ifs with h <;> simp [Encodable.encode, h]

/-- `ArithFormula n` (including `ArithSentence` at `n = 0`) is `Primcodable` for every `n`. -/
instance instPrimcodableArithFormula (n : ℕ) : Primcodable (ArithFormula n) where
  prim := by
    have hp : Primrec (fun k : ℕ ↦ if normFormulaCode n k = k then k + 1 else 0) :=
      Primrec.ite
        ((Primrec.eq (α := ℕ)).comp (primrec₂_normFormulaCode.comp (Primrec.const n) Primrec.id)
          Primrec.id)
        Primrec.succ (Primrec.const 0)
    have hnat : Nat.Primrec (fun k : ℕ ↦ if normFormulaCode n k = k then k + 1 else 0) :=
      by simpa using Primrec.nat_iff.mp hp
    refine hnat.of_eq fun k ↦ ?_
    change (if normFormulaCode n k = k then k + 1 else 0) =
      Encodable.encode (if encodeFormula (ofNatFormula n k) = k then
        some (ofNatFormula n k) else none)
    dsimp only [normFormulaCode]
    split_ifs with h <;> simp [Encodable.encode, h]

/-- Total decoder `ofNatFormula n` is primitive recursive. -/
theorem primrec_ofNatFormula (n : ℕ) : Primrec (ofNatFormula n) := by
  refine Primrec.encode_iff.mp ?_
  exact (primrec₂_normFormulaCode.comp (Primrec.const n) Primrec.id).of_eq fun _ ↦ rfl

/-- Code of standard numeral `k` (independent of free-variable arity). -/
@[expose]
def encodeNumeral : ℕ → ℕ
  | 0 => Nat.pair 1 0
  | k + 1 => Nat.pair 2 (encodeNumeral k)

/-- Gödel code of `ArithTerm.numeral k` is `encodeNumeral k`. -/
@[simp]
theorem encodeTerm_numeral {n : ℕ} (k : ℕ) :
    encodeTerm (ArithTerm.numeral (n := n) k) = encodeNumeral k := by
  induction k with
  | zero => simp [ArithTerm.numeral_zero, encodeNumeral]
  | succ k ih => simp [ArithTerm.numeral_succ, encodeNumeral, ih]

/-- `encodeNumeral` is primitive recursive. -/
theorem primrec_encodeNumeral : Primrec encodeNumeral := by
  refine (Primrec.nat_rec₁ (Nat.pair 1 0)
    (Primrec₂.natPair.comp (Primrec.const 2) Primrec.snd).to₂).of_eq fun k ↦ ?_
  induction k with
  | zero => rfl
  | succ k ih => simp [encodeNumeral, ← ih]

private def shiftTermAux : ℕ → ℕ → ℕ
  | 0, _ => Nat.pair 1 0
  | fuel + 1, k =>
    let tag := k.unpair.1
    let pay := k.unpair.2
    if tag = 0 then Nat.pair 0 (pay + 1)
    else if tag = 1 then Nat.pair 1 0
    else if tag = 2 then Nat.pair 2 (shiftTermAux fuel pay)
    else if tag = 3 then
      Nat.pair 3 (Nat.pair (shiftTermAux fuel pay.unpair.1) (shiftTermAux fuel pay.unpair.2))
    else if tag = 4 then
      Nat.pair 4 (Nat.pair (shiftTermAux fuel pay.unpair.1) (shiftTermAux fuel pay.unpair.2))
    else Nat.pair 1 0

private def shiftTermCode (k : ℕ) : ℕ :=
  shiftTermAux (k + 1) k

private lemma shiftTermAux_eq :
    ∀ (m fuel : ℕ), m < fuel → shiftTermAux fuel m = shiftTermCode m :=
  termFuel_ind shiftTermAux fun hrec ↦
    termCodeStep_congr (Nat.pair 1 0) (fun pay ↦ Nat.pair 0 (pay + 1)) (fun _ ↦ Nat.pair 1 0)
      (Nat.pair 2) (fun a b ↦ Nat.pair 3 (Nat.pair a b)) (fun a b ↦ Nat.pair 4 (Nat.pair a b)) hrec

private lemma shiftTermCode_encodeTerm {n : ℕ} (t : ArithTerm n) :
    shiftTermCode (encodeTerm t) = encodeTerm t.weaken := by
  induction t with
  | var i => simp [shiftTermCode, shiftTermAux]
  | zero => simp [shiftTermCode, shiftTermAux]
  | succ t ih =>
    have hlt : encodeTerm t < Nat.pair 2 (encodeTerm t) :=
      lt_pair_of_pos_left (tag := 2) (pay := encodeTerm t) (by decide)
    have hsub : shiftTermAux (Nat.pair 2 (encodeTerm t)) (encodeTerm t) =
        encodeTerm t.weaken := (shiftTermAux_eq (encodeTerm t) _ hlt).trans ih
    simp [shiftTermCode, shiftTermAux, hsub]
  | add t₁ t₂ ih₁ ih₂ =>
    have hlt : Nat.pair (encodeTerm t₁) (encodeTerm t₂) <
        Nat.pair 3 (Nat.pair (encodeTerm t₁) (encodeTerm t₂)) :=
      lt_pair_of_pos_left (tag := 3) (pay := Nat.pair (encodeTerm t₁) (encodeTerm t₂)) (by decide)
    have h₁ : encodeTerm t₁ < Nat.pair 3 (Nat.pair (encodeTerm t₁) (encodeTerm t₂)) :=
      lt_of_le_of_lt (Nat.left_le_pair _ _) hlt
    have h₂ : encodeTerm t₂ < Nat.pair 3 (Nat.pair (encodeTerm t₁) (encodeTerm t₂)) :=
      lt_of_le_of_lt (Nat.right_le_pair _ _) hlt
    have hs₁ := (shiftTermAux_eq (encodeTerm t₁) _ h₁).trans ih₁
    have hs₂ := (shiftTermAux_eq (encodeTerm t₂) _ h₂).trans ih₂
    simp [shiftTermCode, shiftTermAux, hs₁, hs₂]
  | mul t₁ t₂ ih₁ ih₂ =>
    have hlt : Nat.pair (encodeTerm t₁) (encodeTerm t₂) <
        Nat.pair 4 (Nat.pair (encodeTerm t₁) (encodeTerm t₂)) :=
      lt_pair_of_pos_left (tag := 4) (pay := Nat.pair (encodeTerm t₁) (encodeTerm t₂)) (by decide)
    have h₁ : encodeTerm t₁ < Nat.pair 4 (Nat.pair (encodeTerm t₁) (encodeTerm t₂)) :=
      lt_of_le_of_lt (Nat.left_le_pair _ _) hlt
    have h₂ : encodeTerm t₂ < Nat.pair 4 (Nat.pair (encodeTerm t₁) (encodeTerm t₂)) :=
      lt_of_le_of_lt (Nat.right_le_pair _ _) hlt
    have hs₁ := (shiftTermAux_eq (encodeTerm t₁) _ h₁).trans ih₁
    have hs₂ := (shiftTermAux_eq (encodeTerm t₂) _ h₂).trans ih₂
    simp [shiftTermCode, shiftTermAux, hs₁, hs₂]

private lemma primrec_shiftTermCode : Primrec shiftTermCode := by
  have honVar : Primrec₂ (fun (_ : Unit) (pay : ℕ) ↦ Nat.pair 0 (pay + 1)) :=
    Primrec.to₂ (Primrec₂.natPair.comp (Primrec.const 0) (Primrec.succ.comp Primrec.snd))
  have h2 : Primrec₂ (fun (_ : Unit) (k : ℕ) ↦ shiftTermCode k) :=
    primrec₂_encodeTermRec _ honVar (fun _ k ↦ shiftTermCode k) fun _ k ↦
      termCodeStep_congr (Nat.pair 1 0) (fun pay ↦ Nat.pair 0 (pay + 1)) (fun _ ↦ Nat.pair 1 0)
        (Nat.pair 2) (fun a b ↦ Nat.pair 3 (Nat.pair a b)) (fun a b ↦ Nat.pair 4 (Nat.pair a b))
        fun y hy ↦ shiftTermAux_eq y k hy
  exact h2.comp (Primrec.const ()) Primrec.id

private def substTermAux : ℕ → List ℕ → ℕ → ℕ
  | 0, _, _ => Nat.pair 1 0
  | fuel + 1, σ, k =>
    let tag := k.unpair.1
    let pay := k.unpair.2
    if tag = 0 then σ.getD pay (Nat.pair 1 0)
    else if tag = 1 then Nat.pair 1 0
    else if tag = 2 then Nat.pair 2 (substTermAux fuel σ pay)
    else if tag = 3 then
      Nat.pair 3 (Nat.pair (substTermAux fuel σ pay.unpair.1) (substTermAux fuel σ pay.unpair.2))
    else if tag = 4 then
      Nat.pair 4 (Nat.pair (substTermAux fuel σ pay.unpair.1) (substTermAux fuel σ pay.unpair.2))
    else Nat.pair 1 0

private def substTermCodes (σ : List ℕ) (k : ℕ) : ℕ :=
  substTermAux (k + 1) σ k

private lemma substTermAux_eq (σ : List ℕ) :
    ∀ (m fuel : ℕ), m < fuel → substTermAux fuel σ m = substTermCodes σ m :=
  termFuel_ind (fun fuel k ↦ substTermAux fuel σ k) fun hrec ↦
    termCodeStep_congr (Nat.pair 1 0) (fun pay ↦ σ.getD pay (Nat.pair 1 0)) (fun _ ↦ Nat.pair 1 0)
      (Nat.pair 2) (fun a b ↦ Nat.pair 3 (Nat.pair a b)) (fun a b ↦ Nat.pair 4 (Nat.pair a b)) hrec

private lemma substTermCodes_encodeTerm {m n : ℕ} (s : Fin m → ArithTerm n) (t : ArithTerm m) :
    substTermCodes (List.ofFn (fun i ↦ encodeTerm (s i))) (encodeTerm t) =
      encodeTerm (t.subst s) := by
  induction t with
  | var i =>
    simp [substTermCodes, substTermAux, List.getD_eq_getElem?_getD, i.isLt]
  | zero =>
    simp [substTermCodes, substTermAux]
  | succ t ih =>
    have hlt : encodeTerm t < Nat.pair 2 (encodeTerm t) :=
      lt_pair_of_pos_left (tag := 2) (pay := encodeTerm t) (by decide)
    have hs := (substTermAux_eq _ (encodeTerm t) _ hlt).trans ih
    simp [substTermCodes, substTermAux, hs]
  | add t₁ t₂ ih₁ ih₂ =>
    have hlt : Nat.pair (encodeTerm t₁) (encodeTerm t₂) <
        Nat.pair 3 (Nat.pair (encodeTerm t₁) (encodeTerm t₂)) :=
      lt_pair_of_pos_left (tag := 3) (pay := Nat.pair (encodeTerm t₁) (encodeTerm t₂)) (by decide)
    have h₁ : encodeTerm t₁ < Nat.pair 3 (Nat.pair (encodeTerm t₁) (encodeTerm t₂)) :=
      lt_of_le_of_lt (Nat.left_le_pair _ _) hlt
    have h₂ : encodeTerm t₂ < Nat.pair 3 (Nat.pair (encodeTerm t₁) (encodeTerm t₂)) :=
      lt_of_le_of_lt (Nat.right_le_pair _ _) hlt
    have hs₁ := (substTermAux_eq _ (encodeTerm t₁) _ h₁).trans ih₁
    have hs₂ := (substTermAux_eq _ (encodeTerm t₂) _ h₂).trans ih₂
    simp [substTermCodes, substTermAux, hs₁, hs₂]
  | mul t₁ t₂ ih₁ ih₂ =>
    have hlt : Nat.pair (encodeTerm t₁) (encodeTerm t₂) <
        Nat.pair 4 (Nat.pair (encodeTerm t₁) (encodeTerm t₂)) :=
      lt_pair_of_pos_left (tag := 4) (pay := Nat.pair (encodeTerm t₁) (encodeTerm t₂)) (by decide)
    have h₁ : encodeTerm t₁ < Nat.pair 4 (Nat.pair (encodeTerm t₁) (encodeTerm t₂)) :=
      lt_of_le_of_lt (Nat.left_le_pair _ _) hlt
    have h₂ : encodeTerm t₂ < Nat.pair 4 (Nat.pair (encodeTerm t₁) (encodeTerm t₂)) :=
      lt_of_le_of_lt (Nat.right_le_pair _ _) hlt
    have hs₁ := (substTermAux_eq _ (encodeTerm t₁) _ h₁).trans ih₁
    have hs₂ := (substTermAux_eq _ (encodeTerm t₂) _ h₂).trans ih₂
    simp [substTermCodes, substTermAux, hs₁, hs₂]

private lemma primrec₂_substTermCodes : Primrec₂ substTermCodes := by
  have honVar : Primrec₂ (fun (σ : List ℕ) (pay : ℕ) ↦ σ.getD pay (Nat.pair 1 0)) :=
    Primrec.to₂ ((Primrec.list_getD (Nat.pair 1 0)).comp Primrec.fst Primrec.snd)
  exact primrec₂_encodeTermRec _ honVar substTermCodes fun σ k ↦
    termCodeStep_congr (Nat.pair 1 0) (fun pay ↦ σ.getD pay (Nat.pair 1 0)) (fun _ ↦ Nat.pair 1 0)
      (Nat.pair 2) (fun a b ↦ Nat.pair 3 (Nat.pair a b)) (fun a b ↦ Nat.pair 4 (Nat.pair a b))
      fun y hy ↦ substTermAux_eq σ y k hy

private def liftSubstCodes (σ : List ℕ) : List ℕ :=
  Nat.pair 0 0 :: σ.map shiftTermCode

private lemma liftSubstCodes_ofFn {m n : ℕ} (s : Fin m → ArithTerm n) :
    liftSubstCodes (List.ofFn (fun i ↦ encodeTerm (s i))) =
      List.ofFn (fun i : Fin (m + 1) ↦ encodeTerm (ArithTerm.liftSubst s i)) := by
  apply List.ext_getElem
  · simp [liftSubstCodes]
  · intro i h1 h2
    rcases i with _ | i
    · simp [liftSubstCodes]
    · simp [liftSubstCodes, shiftTermCode_encodeTerm]

private def iterLiftSubstCodes : ℕ → List ℕ → List ℕ
  | 0, σ => σ
  | d + 1, σ => liftSubstCodes (iterLiftSubstCodes d σ)

private lemma primrec₂_iterLiftSubstCodes : Primrec₂ iterLiftSubstCodes := by
  have hlift : Primrec liftSubstCodes :=
    Primrec.list_cons.comp (Primrec.const (Nat.pair 0 0))
      (Primrec.list_map Primrec.id (primrec_shiftTermCode.comp Primrec.snd).to₂)
  refine (Primrec.nat_rec' Primrec.fst Primrec.snd
    (hlift.comp (Primrec.snd.comp Primrec.snd)).to₂).to₂.of_eq fun d σ ↦ ?_
  induction d with
  | zero => rfl
  | succ d ih =>
    dsimp only at ih ⊢
    rw [ih, iterLiftSubstCodes]

private def substFormulaAux : ℕ → List ℕ → ℕ → ℕ
  | 0, _, _ => Nat.pair 2 0
  | fuel + 1, σ, k =>
    let tag := k.unpair.1
    let pay := k.unpair.2
    if tag = 0 then
      Nat.pair 0 (Nat.pair (substTermCodes σ pay.unpair.1) (substTermCodes σ pay.unpair.2))
    else if tag = 1 then
      Nat.pair 1 (Nat.pair (substTermCodes σ pay.unpair.1) (substTermCodes σ pay.unpair.2))
    else if tag = 2 then Nat.pair 2 0
    else if tag = 3 then
      Nat.pair 3 (Nat.pair (substFormulaAux fuel σ pay.unpair.1)
        (substFormulaAux fuel σ pay.unpair.2))
    else if tag = 4 then
      Nat.pair 4 (substFormulaAux fuel (liftSubstCodes σ) pay)
    else Nat.pair 2 0

private def substFormulaCodes (σ : List ℕ) (k : ℕ) : ℕ :=
  substFormulaAux (k + 1) σ k

private lemma substFormulaAux_eq :
    ∀ (m : ℕ) (σ : List ℕ) (fuel : ℕ), m < fuel →
      substFormulaAux fuel σ m = substFormulaCodes σ m := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro σ fuel hfuel
    rcases fuel with _ | fuel
    · omega
    rw [substFormulaCodes]
    conv_lhs => rw [substFormulaAux]
    conv_rhs => rw [substFormulaAux]
    by_cases h0 : m.unpair.1 = 0
    · simp [h0]
    by_cases h1 : m.unpair.1 = 1
    · simp [h1]
    by_cases h2 : m.unpair.1 = 2
    · simp [h2]
    have hpos : 1 ≤ m.unpair.1 := by omega
    have hpay : m.unpair.2 < m := by
      have hp := lt_pair_of_pos_left (tag := m.unpair.1) (pay := m.unpair.2) hpos
      rwa [Nat.pair_unpair] at hp
    by_cases h3 : m.unpair.1 = 3
    · have hp1 : m.unpair.2.unpair.1 < m := lt_of_le_of_lt (Nat.unpair_left_le _) hpay
      have hp2 : m.unpair.2.unpair.2 < m := lt_of_le_of_lt (Nat.unpair_right_le _) hpay
      simp [h3, ih _ hp1 σ fuel (by omega), ih _ hp2 σ fuel (by omega),
        ih _ hp1 σ m hp1, ih _ hp2 σ m hp2]
    by_cases h4 : m.unpair.1 = 4
    · simp [h4, ih _ hpay (liftSubstCodes σ) fuel (by omega),
        ih _ hpay (liftSubstCodes σ) m hpay]
    simp [h0, h1, h2, h3, h4]

private lemma substFormulaCodes_encodeFormula :
    ∀ {m n : ℕ} (s : Fin m → ArithTerm n) (φ : ArithFormula m),
      substFormulaCodes (List.ofFn (fun i ↦ encodeTerm (s i))) (encodeFormula φ) =
        encodeFormula (φ.subst s) := by
  intro m n s φ
  induction φ generalizing n with
  | eq t₁ t₂ =>
    simp [substFormulaCodes, substFormulaAux, substTermCodes_encodeTerm]
  | le t₁ t₂ =>
    simp [substFormulaCodes, substFormulaAux, substTermCodes_encodeTerm]
  | bot =>
    simp [substFormulaCodes, substFormulaAux]
  | imp φ ψ ih₁ ih₂ =>
    have hlt : Nat.pair (encodeFormula φ) (encodeFormula ψ) <
        Nat.pair 3 (Nat.pair (encodeFormula φ) (encodeFormula ψ)) :=
      lt_pair_of_pos_left (tag := 3) (by decide)
    have h₁ : encodeFormula φ < Nat.pair 3 (Nat.pair (encodeFormula φ) (encodeFormula ψ)) :=
      lt_of_le_of_lt (Nat.left_le_pair _ _) hlt
    have h₂ : encodeFormula ψ < Nat.pair 3 (Nat.pair (encodeFormula φ) (encodeFormula ψ)) :=
      lt_of_le_of_lt (Nat.right_le_pair _ _) hlt
    have hs₁ := (substFormulaAux_eq (encodeFormula φ) _ _ h₁).trans (ih₁ s)
    have hs₂ := (substFormulaAux_eq (encodeFormula ψ) _ _ h₂).trans (ih₂ s)
    simp [substFormulaCodes, substFormulaAux, hs₁, hs₂]
  | all φ ih =>
    have hlt : encodeFormula φ < Nat.pair 4 (encodeFormula φ) :=
      lt_pair_of_pos_left (tag := 4) (by decide)
    have hs : substFormulaAux (Nat.pair 4 (encodeFormula φ))
        (liftSubstCodes (List.ofFn (fun i ↦ encodeTerm (s i)))) (encodeFormula φ) =
        encodeFormula (φ.subst (ArithTerm.liftSubst s)) := by
      rw [substFormulaAux_eq (encodeFormula φ) _ _ hlt, liftSubstCodes_ofFn]
      exact ih (ArithTerm.liftSubst s)
    simp [substFormulaCodes, substFormulaAux, hs]

private def substFormulaRow (p : List ℕ × ℕ) (k : ℕ) : List ℕ :=
  (List.range (p.2 - k)).map (fun d ↦ substFormulaCodes (iterLiftSubstCodes d p.1) k)

private lemma primrec₂_substFormulaCodes : Primrec₂ substFormulaCodes := by
  let stepOne : ((List ℕ × ℕ) × List (List ℕ)) × ℕ → ℕ := fun q ↦
    let σ₀ := q.1.1.1
    let IH := q.1.2
    let k := IH.length
    let d := q.2
    let σ := iterLiftSubstCodes d σ₀
    let tag := k.unpair.1
    let pay := k.unpair.2
    if tag = 0 then
      Nat.pair 0 (Nat.pair (substTermCodes σ pay.unpair.1) (substTermCodes σ pay.unpair.2))
    else if tag = 1 then
      Nat.pair 1 (Nat.pair (substTermCodes σ pay.unpair.1) (substTermCodes σ pay.unpair.2))
    else if tag = 2 then Nat.pair 2 0
    else if tag = 3 then
      Nat.pair 3 (Nat.pair ((IH.getD pay.unpair.1 []).getD d 0)
        ((IH.getD pay.unpair.2 []).getD d 0))
    else if tag = 4 then
      Nat.pair 4 ((IH.getD pay []).getD (d + 1) 0)
    else Nat.pair 2 0
  have hσ₀ : Primrec (fun q : ((List ℕ × ℕ) × List (List ℕ)) × ℕ ↦ q.1.1.1) :=
    Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
  have hIH : Primrec (fun q : ((List ℕ × ℕ) × List (List ℕ)) × ℕ ↦ q.1.2) :=
    Primrec.snd.comp Primrec.fst
  have hk : Primrec (fun q : ((List ℕ × ℕ) × List (List ℕ)) × ℕ ↦ q.1.2.length) :=
    Primrec.list_length.comp hIH
  have hd : Primrec (fun q : ((List ℕ × ℕ) × List (List ℕ)) × ℕ ↦ q.2) := Primrec.snd
  have hσ : Primrec (fun q : ((List ℕ × ℕ) × List (List ℕ)) × ℕ ↦
      iterLiftSubstCodes q.2 q.1.1.1) :=
    primrec₂_iterLiftSubstCodes.comp hd hσ₀
  have htag : Primrec (fun q : ((List ℕ × ℕ) × List (List ℕ)) × ℕ ↦ q.1.2.length.unpair.1) :=
    Primrec.fst.comp (Primrec.unpair.comp hk)
  have hpay : Primrec (fun q : ((List ℕ × ℕ) × List (List ℕ)) × ℕ ↦ q.1.2.length.unpair.2) :=
    Primrec.snd.comp (Primrec.unpair.comp hk)
  have hp1 : Primrec (fun q : ((List ℕ × ℕ) × List (List ℕ)) × ℕ ↦
      q.1.2.length.unpair.2.unpair.1) :=
    Primrec.fst.comp (Primrec.unpair.comp hpay)
  have hp2 : Primrec (fun q : ((List ℕ × ℕ) × List (List ℕ)) × ℕ ↦
      q.1.2.length.unpair.2.unpair.2) :=
    Primrec.snd.comp (Primrec.unpair.comp hpay)
  have hst1 : Primrec (fun q : ((List ℕ × ℕ) × List (List ℕ)) × ℕ ↦
      substTermCodes (iterLiftSubstCodes q.2 q.1.1.1) q.1.2.length.unpair.2.unpair.1) :=
    primrec₂_substTermCodes.comp hσ hp1
  have hst2 : Primrec (fun q : ((List ℕ × ℕ) × List (List ℕ)) × ℕ ↦
      substTermCodes (iterLiftSubstCodes q.2 q.1.1.1) q.1.2.length.unpair.2.unpair.2) :=
    primrec₂_substTermCodes.comp hσ hp2
  have hrowPay : Primrec (fun q : ((List ℕ × ℕ) × List (List ℕ)) × ℕ ↦
      (q.1.2.getD q.1.2.length.unpair.2 []).getD (q.2 + 1) 0) :=
    (Primrec.list_getD 0).comp ((Primrec.list_getD []).comp hIH hpay) (Primrec.succ.comp hd)
  have hrow1 : Primrec (fun q : ((List ℕ × ℕ) × List (List ℕ)) × ℕ ↦
      (q.1.2.getD q.1.2.length.unpair.2.unpair.1 []).getD q.2 0) :=
    (Primrec.list_getD 0).comp ((Primrec.list_getD []).comp hIH hp1) hd
  have hrow2 : Primrec (fun q : ((List ℕ × ℕ) × List (List ℕ)) × ℕ ↦
      (q.1.2.getD q.1.2.length.unpair.2.unpair.2 []).getD q.2 0) :=
    (Primrec.list_getD 0).comp ((Primrec.list_getD []).comp hIH hp2) hd
  have hstep : Primrec stepOne := by
    refine Primrec.ite ((Primrec.eq (α := ℕ)).comp htag (Primrec.const 0))
      (Primrec₂.natPair.comp (Primrec.const 0) (Primrec₂.natPair.comp hst1 hst2)) ?_
    refine Primrec.ite ((Primrec.eq (α := ℕ)).comp htag (Primrec.const 1))
      (Primrec₂.natPair.comp (Primrec.const 1) (Primrec₂.natPair.comp hst1 hst2)) ?_
    refine Primrec.ite ((Primrec.eq (α := ℕ)).comp htag (Primrec.const 2))
      (Primrec.const (Nat.pair 2 0)) ?_
    refine Primrec.ite ((Primrec.eq (α := ℕ)).comp htag (Primrec.const 3))
      (Primrec₂.natPair.comp (Primrec.const 3) (Primrec₂.natPair.comp hrow1 hrow2)) ?_
    exact Primrec.ite ((Primrec.eq (α := ℕ)).comp htag (Primrec.const 4))
      (Primrec₂.natPair.comp (Primrec.const 4) hrowPay)
      (Primrec.const (Nat.pair 2 0))
  let g : List ℕ × ℕ → List (List ℕ) → Option (List ℕ) := fun p IH ↦
    some ((List.range (p.2 - IH.length)).map (fun d ↦ stepOne ((p, IH), d)))
  have hg : Primrec₂ g := Primrec.to₂ (Primrec.option_some_iff.2
    (Primrec.list_map
      (Primrec.list_range.comp (Primrec.nat_sub.comp (Primrec.snd.comp Primrec.fst)
        (Primrec.list_length.comp Primrec.snd)))
      hstep.to₂))
  have hrow : Primrec₂ substFormulaRow := by
    refine Primrec.nat_strong_rec substFormulaRow hg fun p k ↦ ?_
    dsimp only [g, substFormulaRow]
    rw [List.length_map, List.length_range]
    congr 1
    refine List.map_congr_left fun d hd_mem ↦ ?_
    have hd_lt : d < p.2 - k := List.mem_range.mp hd_mem
    dsimp only [stepOne]
    rw [List.length_map, List.length_range]
    rw [substFormulaCodes]
    conv_rhs => rw [substFormulaAux]
    by_cases h0 : k.unpair.1 = 0
    · simp [h0]
    by_cases h1 : k.unpair.1 = 1
    · simp [h1]
    by_cases h2 : k.unpair.1 = 2
    · simp [h2]
    have hpos : 1 ≤ k.unpair.1 := by omega
    have hpay_lt : k.unpair.2 < k := by
      have hp := lt_pair_of_pos_left (tag := k.unpair.1) (pay := k.unpair.2) hpos
      rwa [Nat.pair_unpair] at hp
    by_cases h3 : k.unpair.1 = 3
    · have hp1_lt : k.unpair.2.unpair.1 < k := lt_of_le_of_lt (Nat.unpair_left_le _) hpay_lt
      have hp2_lt : k.unpair.2.unpair.2 < k := lt_of_le_of_lt (Nat.unpair_right_le _) hpay_lt
      have hd1 : d < p.2 - k.unpair.2.unpair.1 := by omega
      have hd2 : d < p.2 - k.unpair.2.unpair.2 := by omega
      simp [h3, substFormulaRow, List.getD_eq_getElem?_getD, hp1_lt, hp2_lt, hd1, hd2,
        substFormulaAux_eq _ _ k hp1_lt, substFormulaAux_eq _ _ k hp2_lt]
    by_cases h4 : k.unpair.1 = 4
    · have hd_succ : d + 1 < p.2 - k.unpair.2 := by omega
      simp [h4, substFormulaRow, List.getD_eq_getElem?_getD, hpay_lt, hd_succ,
        iterLiftSubstCodes, substFormulaAux_eq _ _ k hpay_lt]
    simp [h0, h1, h2, h3, h4]
  have hmain : Primrec (fun p : List ℕ × ℕ ↦ (substFormulaRow (p.1, p.2 + 1) p.2).getD 0 0) :=
    (Primrec.list_getD 0).comp
      (hrow.comp (Primrec.pair Primrec.fst (Primrec.succ.comp Primrec.snd)) Primrec.snd)
      (Primrec.const 0)
  refine hmain.to₂.of_eq fun σ k ↦ ?_
  simp [substFormulaRow, iterLiftSubstCodes, List.getD_eq_getElem?_getD]

/-- `ArithFormula.weaken` is primitive recursive at every arity `n`. -/
theorem primrec_weakenFormula (n : ℕ) : Primrec (ArithFormula.weaken (n := n)) := by
  let σ : List ℕ := List.ofFn (fun i : Fin n ↦ encodeTerm (ArithTerm.var i.succ))
  refine Primrec.encode_iff.mp ?_
  exact (primrec₂_substFormulaCodes.comp (Primrec.const σ) Primrec.encode).of_eq fun φ ↦ by
    change substFormulaCodes σ (encodeFormula φ) = encodeFormula φ.weaken
    exact substFormulaCodes_encodeFormula (fun i : Fin n ↦ ArithTerm.var i.succ) φ

/-- `ArithFormula.subst0` is primitive recursive at every arity `n`. -/
theorem primrec_subst0Formula (n : ℕ) : Primrec₂ (ArithFormula.subst0 (n := n)) := by
  let tailCodes : List ℕ := List.ofFn (fun i : Fin n ↦ encodeTerm (ArithTerm.var i))
  have hσ : Primrec (fun p : ArithFormula (n + 1) × ArithTerm n ↦
      Encodable.encode p.2 :: tailCodes) :=
    Primrec.list_cons.comp (Primrec.encode.comp Primrec.snd) (Primrec.const tailCodes)
  have hmain : Primrec (fun p : ArithFormula (n + 1) × ArithTerm n ↦ p.1.subst0 p.2) := by
    refine Primrec.encode_iff.mp ?_
    exact (primrec₂_substFormulaCodes.comp hσ (Primrec.encode.comp Primrec.fst)).of_eq
      fun ⟨φ, t⟩ ↦ by
        change substFormulaCodes (encodeTerm t :: tailCodes) (encodeFormula φ) =
          encodeFormula (φ.subst0 t)
        have hlist : (encodeTerm t :: tailCodes) =
            List.ofFn (fun i : Fin (n + 1) ↦
              encodeTerm ((Fin.cases t ArithTerm.var : Fin (n + 1) → ArithTerm n) i)) := by
          apply List.ext_getElem
          · simp [tailCodes]
          · intro i h1 h2
            rcases i with _ | i <;> simp [tailCodes]
        rw [hlist, substFormulaCodes_encodeFormula]
        rfl
  exact hmain.to₂

/-- `ArithFormula.inst1` is primitive recursive. -/
theorem primrec_inst1 : Primrec₂ ArithFormula.inst1 := by
  have hσ : Primrec (fun p : ArithFormula 1 × ℕ ↦ [encodeNumeral p.2]) :=
    Primrec.list_cons.comp (primrec_encodeNumeral.comp Primrec.snd) (Primrec.const [])
  have hmain : Primrec (fun p : ArithFormula 1 × ℕ ↦ p.1.inst1 p.2) := by
    refine Primrec.encode_iff.mp ?_
    exact (primrec₂_substFormulaCodes.comp hσ (Primrec.encode.comp Primrec.fst)).of_eq
      fun ⟨φ, a⟩ ↦ by
        change substFormulaCodes [encodeNumeral a] (encodeFormula φ) = encodeFormula (φ.inst1 a)
        have hlist : [encodeNumeral a] =
            List.ofFn (fun _ : Fin 1 ↦ encodeTerm (ArithTerm.numeral (n := 0) a)) := by
          simp
        rw [hlist, substFormulaCodes_encodeFormula]
        rfl
  exact hmain.to₂

/-- `ArithFormula.instParam` is primitive recursive. -/
theorem primrec_instParam : Primrec₂ ArithFormula.instParam := by
  have hσ : Primrec (fun p : ArithFormula 2 × ℕ ↦ [encodeNumeral p.2, Nat.pair 0 0]) :=
    Primrec.list_cons.comp (primrec_encodeNumeral.comp Primrec.snd)
      (Primrec.const [Nat.pair 0 0])
  have hmain : Primrec (fun p : ArithFormula 2 × ℕ ↦ p.1.instParam p.2) := by
    refine Primrec.encode_iff.mp ?_
    exact (primrec₂_substFormulaCodes.comp hσ (Primrec.encode.comp Primrec.fst)).of_eq
      fun ⟨φ, a⟩ ↦ by
        change substFormulaCodes [encodeNumeral a, Nat.pair 0 0] (encodeFormula φ) =
          encodeFormula (φ.instParam a)
        have hlist : [encodeNumeral a, Nat.pair 0 0] =
            List.ofFn (fun i : Fin 2 ↦
              encodeTerm ((Fin.cases (.numeral a) (fun _ ↦ .var 0) : Fin 2 → ArithTerm 1) i)) := by
          simp [List.ofFn_succ]
        rw [hlist, substFormulaCodes_encodeFormula]
        rfl
  exact hmain.to₂

/-- Runtime-arity formula weakening on Gödel codes:
`weakenFormulaCode n k = encodeFormula (ofNatFormula n k).weaken`. -/
@[expose]
def weakenFormulaCode (n k : ℕ) : ℕ :=
  encodeFormula (ofNatFormula n k).weaken

/-- Explicit expression for `weakenFormulaCode`. -/
theorem weakenFormulaCode_eq_encodeFormula (n k : ℕ) :
    weakenFormulaCode n k = encodeFormula (ofNatFormula n k).weaken := rfl

@[simp]
theorem weakenFormulaCode_encodeFormula {n : ℕ} (φ : ArithFormula n) :
    weakenFormulaCode n (encodeFormula φ) = encodeFormula φ.weaken := by
  simp [weakenFormulaCode]

/-- `weakenFormulaCode` is primitive recursive. -/
theorem primrec₂_weakenFormulaCode : Primrec₂ weakenFormulaCode := by
  have hσ : Primrec (fun p : ℕ × ℕ ↦ (List.range p.1).map (fun i ↦ Nat.pair 0 (i + 1))) :=
    Primrec.list_map (Primrec.list_range.comp Primrec.fst)
      (Primrec₂.natPair.comp (Primrec.const 0) (Primrec.succ.comp Primrec.snd)).to₂
  refine (primrec₂_substFormulaCodes.comp hσ primrec₂_normFormulaCode).to₂.of_eq fun n k ↦ ?_
  dsimp only [weakenFormulaCode, normFormulaCode]
  have hlist : (List.range n).map (fun i ↦ Nat.pair 0 (i + 1)) =
      List.ofFn (fun i : Fin n ↦ encodeTerm (ArithTerm.var i.succ : ArithTerm (n + 1))) := by
    apply List.ext_getElem
    · simp
    · intro i h1 h2
      simp
  rw [hlist, substFormulaCodes_encodeFormula]
  rfl

/-- Runtime-arity bound-variable substitution on Gödel codes:
`subst0FormulaCode n φk tk = encodeFormula ((ofNatFormula (n + 1) φk).subst0 (ofNatTerm n tk))`. -/
@[expose]
def subst0FormulaCode (n φk tk : ℕ) : ℕ :=
  encodeFormula ((ofNatFormula (n + 1) φk).subst0 (ofNatTerm n tk))

/-- Explicit expression for `subst0FormulaCode`. -/
theorem subst0FormulaCode_eq_encodeFormula (n φk tk : ℕ) :
    subst0FormulaCode n φk tk =
      encodeFormula ((ofNatFormula (n + 1) φk).subst0 (ofNatTerm n tk)) := rfl

/-- `subst0FormulaCode` is primitive recursive. -/
theorem primrec_subst0FormulaCode :
    Primrec (fun p : (ℕ × ℕ) × ℕ ↦ subst0FormulaCode p.1.1 p.1.2 p.2) := by
  have hn : Primrec (fun p : (ℕ × ℕ) × ℕ ↦ p.1.1) := Primrec.fst.comp Primrec.fst
  have hφk : Primrec (fun p : (ℕ × ℕ) × ℕ ↦ p.1.2) := Primrec.snd.comp Primrec.fst
  have htk : Primrec (fun p : (ℕ × ℕ) × ℕ ↦ p.2) := Primrec.snd
  have htail : Primrec (fun p : (ℕ × ℕ) × ℕ ↦ (List.range p.1.1).map (fun i ↦ Nat.pair 0 i)) :=
    Primrec.list_map (Primrec.list_range.comp hn)
      (Primrec₂.natPair.comp (Primrec.const 0) Primrec.snd).to₂
  have hσ : Primrec (fun p : (ℕ × ℕ) × ℕ ↦
      normTermCode p.1.1 p.2 :: (List.range p.1.1).map (fun i ↦ Nat.pair 0 i)) :=
    Primrec.list_cons.comp (primrec₂_normTermCode.comp hn htk) htail
  have hφc : Primrec (fun p : (ℕ × ℕ) × ℕ ↦ normFormulaCode (p.1.1 + 1) p.1.2) :=
    primrec₂_normFormulaCode.comp (Primrec.succ.comp hn) hφk
  refine (primrec₂_substFormulaCodes.comp hσ hφc).of_eq fun ⟨⟨n, φk⟩, tk⟩ ↦ ?_
  dsimp only [subst0FormulaCode, normFormulaCode, normTermCode]
  have hlist : encodeTerm (ofNatTerm n tk) :: (List.range n).map (fun i ↦ Nat.pair 0 i) =
      List.ofFn (fun i : Fin (n + 1) ↦
        encodeTerm ((Fin.cases (ofNatTerm n tk) ArithTerm.var : Fin (n + 1) → ArithTerm n) i)) := by
    apply List.ext_getElem
    · simp
    · intro i h1 h2
      rcases i with _ | i <;> simp
  rw [hlist, substFormulaCodes_encodeFormula]
  rfl

/-- `ArithFormula.imp` is primitive recursive at every arity `n`. -/
theorem primrec_impFormula (n : ℕ) : Primrec₂ (ArithFormula.imp (n := n)) := by
  have h : Primrec (fun p : ArithFormula n × ArithFormula n ↦ p.1.imp p.2) :=
    Primrec.encode_iff.mp
      ((Primrec₂.natPair.comp (Primrec.const 3)
        (Primrec₂.natPair.comp (Primrec.encode.comp Primrec.fst)
          (Primrec.encode.comp Primrec.snd))).of_eq fun ⟨_, _⟩ ↦ rfl)
  exact h.to₂

/-- `ArithFormula.all` is primitive recursive at every arity `n`. -/
theorem primrec_allFormula (n : ℕ) : Primrec (ArithFormula.all (n := n)) :=
  Primrec.encode_iff.mp
    ((Primrec₂.natPair.comp (Primrec.const 4) Primrec.encode).of_eq fun _ ↦ rfl)

/-- `ArithFormula.eq` is primitive recursive at every arity `n`. -/
theorem primrec_eqFormula (n : ℕ) : Primrec₂ (ArithFormula.eq (n := n)) := by
  have h : Primrec (fun p : ArithTerm n × ArithTerm n ↦ ArithFormula.eq p.1 p.2) :=
    Primrec.encode_iff.mp
      ((Primrec₂.natPair.comp (Primrec.const 0)
        (Primrec₂.natPair.comp (Primrec.encode.comp Primrec.fst)
          (Primrec.encode.comp Primrec.snd))).of_eq fun ⟨_, _⟩ ↦ rfl)
  exact h.to₂

/-- `ArithFormula.le` is primitive recursive at every arity `n`. -/
theorem primrec_leFormula (n : ℕ) : Primrec₂ (ArithFormula.le (n := n)) := by
  have h : Primrec (fun p : ArithTerm n × ArithTerm n ↦ ArithFormula.le p.1 p.2) :=
    Primrec.encode_iff.mp
      ((Primrec₂.natPair.comp (Primrec.const 1)
        (Primrec₂.natPair.comp (Primrec.encode.comp Primrec.fst)
          (Primrec.encode.comp Primrec.snd))).of_eq fun ⟨_, _⟩ ↦ rfl)
  exact h.to₂

/-- `ArithTerm.numeral` is primitive recursive at every arity `n`. -/
theorem primrec_numeralTerm (n : ℕ) : Primrec (ArithTerm.numeral (n := n)) :=
  Primrec.encode_iff.mp (primrec_encodeNumeral.of_eq fun k ↦ (encodeTerm_numeral k).symm)

/-- `ArithTerm.add` is primitive recursive at every arity `n`. -/
theorem primrec_addTerm (n : ℕ) : Primrec₂ (ArithTerm.add (n := n)) := by
  have h : Primrec (fun p : ArithTerm n × ArithTerm n ↦ p.1.add p.2) :=
    Primrec.encode_iff.mp
      ((Primrec₂.natPair.comp (Primrec.const 3)
        (Primrec₂.natPair.comp (Primrec.encode.comp Primrec.fst)
          (Primrec.encode.comp Primrec.snd))).of_eq fun ⟨_, _⟩ ↦ rfl)
  exact h.to₂

/-- `ArithTerm.mul` is primitive recursive at every arity `n`. -/
theorem primrec_mulTerm (n : ℕ) : Primrec₂ (ArithTerm.mul (n := n)) := by
  have h : Primrec (fun p : ArithTerm n × ArithTerm n ↦ p.1.mul p.2) :=
    Primrec.encode_iff.mp
      ((Primrec₂.natPair.comp (Primrec.const 4)
        (Primrec₂.natPair.comp (Primrec.encode.comp Primrec.fst)
          (Primrec.encode.comp Primrec.snd))).of_eq fun ⟨_, _⟩ ↦ rfl)
  exact h.to₂

/-- Constant-variable substitution `φ ↦ φ.subst (fun _ ↦ .var i)` is primitive recursive. -/
theorem primrec_substConstFormula (m n : ℕ) (i : Fin n) :
    Primrec (fun φ : ArithFormula m ↦ φ.subst (fun _ ↦ .var i)) := by
  let σ : List ℕ := List.ofFn (fun _ : Fin m ↦ encodeTerm (ArithTerm.var i))
  refine Primrec.encode_iff.mp ?_
  exact (primrec₂_substFormulaCodes.comp (Primrec.const σ) Primrec.encode).of_eq fun φ ↦
    substFormulaCodes_encodeFormula (fun _ : Fin m ↦ ArithTerm.var i) φ

/-- Code-level unary instantiation `applyInst1Code e a = godelCode ((ofNatFormula 1 e).inst1 a)`. -/
@[expose]
def applyInst1Code (e a : ℕ) : ℕ :=
  godelCode ((ofNatFormula 1 e).inst1 a)

/-- Explicit expression for `applyInst1Code`. -/
theorem applyInst1Code_eq_godelCode (e a : ℕ) :
    applyInst1Code e a = godelCode ((ofNatFormula 1 e).inst1 a) := rfl

@[simp]
theorem applyInst1Code_encodeFormula (θ : ArithFormula 1) (a : ℕ) :
    applyInst1Code (encodeFormula θ) a = godelCode (θ.inst1 a) := by
  simp [applyInst1Code]

/-- `applyInst1Code` is primitive recursive. -/
theorem primrec₂_applyInst1Code : Primrec₂ applyInst1Code :=
  Primrec.to₂ (Primrec.encode.comp
    (primrec_inst1.comp ((primrec_ofNatFormula 1).comp Primrec.fst) Primrec.snd))

/-- Diagonal substitution code `diagCodeFn e = godelCode ((ofNatFormula 1 e).inst1 e)`. -/
@[expose]
def diagCodeFn (e : ℕ) : ℕ :=
  applyInst1Code e e

/-- Explicit expression for `diagCodeFn`. -/
theorem diagCodeFn_eq_applyInst1Code (e : ℕ) : diagCodeFn e = applyInst1Code e e := rfl

@[simp]
theorem diagCodeFn_encodeFormula (θ : ArithFormula 1) :
    diagCodeFn (encodeFormula θ) = godelCode (θ.inst1 (encodeFormula θ)) := by
  simp [diagCodeFn]

/-- `diagCodeFn` is primitive recursive. -/
theorem primrec_diagCodeFn : Primrec diagCodeFn :=
  primrec₂_applyInst1Code.comp Primrec.id Primrec.id

end PaperLib.Logic.Arithmetic

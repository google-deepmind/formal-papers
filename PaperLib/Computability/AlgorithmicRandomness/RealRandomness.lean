/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.NumberTheory.Real.Irrational
public import PaperLib.Computability.AlgorithmicRandomness.UniversalTest
public import PaperLib.Computability.ComputableAnalysis.EffectiveEncoding

import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Computability.RE

/-!
# Real-Number Martin-Löf Randomness and the Binary Expansion Bridge

This module develops the canonical bridge between Cantor-space Martin-Löf randomness
(`Computability.IsMartinLofRandom` on `ℕ → Bool`) and real-number Martin-Löf randomness on `ℝ`
equipped with Lebesgue measure `MeasureTheory.volume`, unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

- Binary expansion `Computability.binarySeqToReal : (ℕ → Bool) → ℝ` with summability, unit-interval
  bounds, surjectivity onto `[0, 1]`, dyadic cylinder endpoints `Computability.dyadicLeft` and
  `Computability.dyadicRight` (with computability), exact cylinder characterization of preimages of
  open rational intervals `Set.Ioo (a : ℝ) b`, continuity, measurability, and pushforward of
  `fairCoinMeasure` to `MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)`.
- Real-number uniformly c.e. open sequences (`Computability.IsUniformCEOpenRealSeq`), real
  Martin-Löf tests (`Computability.IsRealMartinLofTest`), real Martin-Löf randomness
  (`Computability.IsRealMartinLofRandom`), real Solovay tests (`Computability.IsRealSolovayTest`),
  and infinitely-often capture (`Computability.CapturesRealSolovay`).
- Irrationality, rational translation and positive rational scaling invariance, exact equivalence
  with Cantor-space randomness under `binarySeqToReal`, Solovay's equivalence theorem on `ℝ`,
  closed-interval thickening helpers for Martin-Löf and Solovay tests, and non-vacuity /
  non-tautology witnesses in `Set.Ioo (0 : ℝ) 1`.

## Main definitions

- `Computability.binarySeqToReal`, `Computability.dyadicLeft`, `Computability.dyadicRight`:
  binary expansion map and dyadic rational cylinder endpoints.
- `Computability.IsUniformCEOpenRealSeq`, `Computability.IsRealMartinLofTest`,
  `Computability.IsRealMartinLofRandom`, `Computability.IsRealSolovayTest`,
  `Computability.CapturesRealSolovay`: real-number randomness and Solovay test predicates.

## Main results

- `Computability.summable_binarySeqToReal`, `Computability.mem_Ioo_binarySeqToReal_iff`,
  `Computability.measurable_binarySeqToReal`, `Computability.map_binarySeqToReal_fairCoinMeasure`,
  `Computability.fairCoinMeasure_preimage_binarySeqToReal`: binary expansion calculus,
  open-interval preimages, and Lebesgue pushforward.
- `Computability.not_isRealMartinLofRandom_rat`, `Computability.IsRealMartinLofRandom.irrational`,
  `Computability.isRealMartinLofRandom_add_rat_iff`,
  `Computability.isRealMartinLofRandom_mul_rat_pos_iff`,
  `Computability.isRealMartinLofRandom_binarySeqToReal_iff`,
  `Computability.isRealMartinLofRandom_iff_exists_binarySeqToReal`,
  `Computability.IsRealMartinLofRandom.not_capturesRealSolovay`,
  `Computability.isRealMartinLofRandom_iff_forall_realSolovay`: structural theorems, Cantor-space
  bridge, and Solovay's equivalence theorem on `ℝ`.
- `Computability.exists_not_mem_iUnion_Icc_of_isRealMartinLofRandom`,
  `Computability.not_frequently_mem_Icc_of_isRealMartinLofRandom`,
  `Computability.exists_isRealMartinLofRandom_Ioo`,
  `Computability.exists_not_isRealMartinLofRandom_Ioo`: closed-interval test helpers and
  unit-interval witnesses.

## References

- R. G. Downey and D. R. Hirschfeldt, *Algorithmic Randomness and Complexity*, Theory and
  Applications of Computability, Springer, New York, 2010, ISBN 978-0-387-95567-4.
- A. Nies, *Computability and Randomness*, Oxford Logic Guides **51**, Oxford University Press,
  Oxford, 2009, `doi:10.1093/acprof:oso/9780199230761.001.0001`, ISBN 978-0-19-923076-1.
* Ivan Titov, *Extending the Limit Theorem of Barmpalias and Lewis-Pye to all reals*,
  arXiv:2407.14445 (2024) (source licensed under CC BY 4.0).

## Tags

algorithmic randomness, Martin-Löf randomness, Solovay test, binary expansion, Lebesgue measure
-/

public section

namespace Computability

open scoped ENNReal

section EffectiveRatHelpers

private lemma computablePred_comp {α β : Type*} [Primcodable α] [Primcodable β] {p : β → Prop}
    (hp : ComputablePred p) {f : α → β} (hf : Computable f) : ComputablePred (fun a ↦ p (f a)) := by
  obtain ⟨g, hg, hEq⟩ := ComputablePred.computable_iff.mp hp
  exact ComputablePred.computable_iff.mpr ⟨fun a ↦ g (f a), hg.comp hf,
    funext fun a ↦ congr_fun hEq (f a)⟩

private lemma rePred_and_computablePred {α : Type*} [Primcodable α] {p q : α → Prop}
    (hp : ComputablePred p) (hq : REPred q) : REPred (fun a ↦ p a ∧ q a) := by
  obtain ⟨g, hg, hEq⟩ := ComputablePred.computable_iff.mp hp
  refine (Partrec.cond hg hq Partrec.none).of_eq fun a ↦ Part.ext fun u ↦ ?_
  have hpa : p a ↔ g a = true := by simpa using congr_fun hEq a
  cases u; cases hga : g a <;> simp [hpa, hga]

private lemma rePred_exists_primcodable {α β : Type*} [Primcodable α] [Primcodable β]
    {p : α × β → Prop} (hp : REPred p) : REPred (fun a ↦ ∃ b : β, p (a, b)) := by
  obtain ⟨c, hc⟩ := Nat.Partrec.Code.exists_code.mp hp
  have hdom : ∀ (a : α) (b : β), p (a, b) ↔ (c.eval (Encodable.encode (a, b))).Dom := by
    intro a b
    have ha := congr_fun hc (Encodable.encode (a, b))
    simp only [Encodable.encodek] at ha
    rw [ha, Part.dom_iff_mem]; simp
  let check : (α × ℕ) × β → Bool := fun q ↦
    (c.evaln q.1.2.unpair.1 (Encodable.encode (q.1.1, q.2))).isSome
  have hcheck : Computable check :=
    Primrec.option_isSome.to_comp.comp <|
      Nat.Partrec.Code.primrec_evaln.to_comp.comp <|
        (((Computable.fst.comp (Computable.unpair.comp (Computable.snd.comp Computable.fst))).pair
          (Computable.const c)).pair
          (Computable.encode.comp ((Computable.fst.comp Computable.fst).pair Computable.snd)))
  have hdec : Computable (fun q : α × ℕ ↦ Encodable.decode (α := β) q.2.unpair.2) :=
    Primrec.decode.to_comp.comp (Computable.snd.comp (Computable.unpair.comp Computable.snd))
  have hcond : ComputablePred (fun q : (α × ℕ) × β ↦ check (q.1, q.2) = true) :=
    ComputablePred.computable_iff.mpr ⟨check, hcheck, funext fun _ ↦ propext (by simp)⟩
  have hpred := ComputablePred.exists_eq_some_and (q := fun q b ↦ check (q, b) = true) hdec hcond
  refine (ComputablePred.rePred_exists
    (p := fun a n ↦ ∃ b : β, Encodable.decode n.unpair.2 = some b ∧ check ((a, n), b) = true)
    hpred).of_eq fun a ↦ ?_
  refine ⟨fun ⟨n, b, _, hchk⟩ ↦ ?_, fun ⟨b, hb⟩ ↦ ?_⟩
  · obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp hchk
    exact ⟨b, (hdom a b).mpr (Part.dom_iff_mem.mpr ⟨y, Nat.Partrec.Code.evaln_sound hy⟩)⟩
  · obtain ⟨y, hy⟩ := Part.dom_iff_mem.mp ((hdom a b).mp hb)
    obtain ⟨k, hk⟩ := Nat.Partrec.Code.evaln_complete.mp hy
    exact ⟨Nat.pair k (Encodable.encode b), b, by rw [Nat.unpair_pair, Encodable.encodek],
      by simp only [check, Nat.unpair_pair]; exact Option.isSome_iff_exists.mpr ⟨y, hk⟩⟩

private lemma computable_rat_eq : ComputablePred (fun p : ℚ × ℚ ↦ p.1 = p.2) :=
  Computable.computablePred (Primrec.eq.decide.to_comp)

private lemma tsum_two_inv_pow_eq_two : (∑' e : ℕ, (2 : ℝ≥0∞)⁻¹ ^ e) = 2 := by
  rw [ENNReal.tsum_geometric]
  have hsub : (1 : ℝ≥0∞) - (2 : ℝ≥0∞)⁻¹ = (2 : ℝ≥0∞)⁻¹ :=
    ENNReal.sub_eq_of_eq_add (by norm_num) ENNReal.inv_two_add_inv_two.symm
  rw [hsub, inv_inv]

private lemma ofReal_two_inv_pow (n : ℕ) :
    ENNReal.ofReal ((2 : ℝ)⁻¹ ^ n) = (2 : ℝ≥0∞)⁻¹ ^ n := by
  rw [ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_inv_of_pos (by norm_num),
    ENNReal.ofReal_ofNat]

private lemma two_mul_two_inv_pow_succ (n : ℕ) :
    (2 : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ (n + 1) = (2 : ℝ≥0∞)⁻¹ ^ n := by
  rw [pow_succ', ← mul_assoc, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]

end EffectiveRatHelpers

section BinaryExpansion

/-- Binary expansion map sending `X : ℕ → Bool` to `∑' n, if X n then 2⁻¹ ^ (n + 1) else 0`. -/
@[expose]
noncomputable def binarySeqToReal (X : ℕ → Bool) : ℝ :=
  ∑' n : ℕ, if X n then (2 : ℝ)⁻¹ ^ (n + 1) else 0

/-- Definitional characterization of `Computability.binarySeqToReal`. -/
lemma binarySeqToReal_def (X : ℕ → Bool) :
    binarySeqToReal X = ∑' n : ℕ, if X n then (2 : ℝ)⁻¹ ^ (n + 1) else 0 := rfl

private lemma summable_two_inv_pow_succ : Summable (fun n : ℕ ↦ (2 : ℝ)⁻¹ ^ (n + 1)) :=
  (summable_nat_add_iff 1).mpr (summable_geometric_of_lt_one (by norm_num) (by norm_num))

private lemma tsum_two_inv_pow_succ : (∑' n : ℕ, (2 : ℝ)⁻¹ ^ (n + 1)) = 1 := by
  have h : (∑' n : ℕ, (2 : ℝ)⁻¹ ^ (n + 1)) = (2 : ℝ)⁻¹ * ∑' n : ℕ, (2 : ℝ)⁻¹ ^ n := by
    rw [← tsum_mul_left]; congr 1; ext n; rw [pow_succ']
  rw [h, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num

/-- The binary expansion series for `X : ℕ → Bool` is summable. -/
theorem summable_binarySeqToReal (X : ℕ → Bool) :
    Summable (fun n : ℕ ↦ if X n then (2 : ℝ)⁻¹ ^ (n + 1) else 0) :=
  Summable.of_nonneg_of_le (fun n ↦ by split_ifs <;> positivity)
    (fun n ↦ by split_ifs <;> [exact le_rfl; positivity]) summable_two_inv_pow_succ

/-- `binarySeqToReal X` is nonnegative for every `X : ℕ → Bool`. -/
theorem binarySeqToReal_nonneg (X : ℕ → Bool) : 0 ≤ binarySeqToReal X :=
  tsum_nonneg fun n ↦ by split_ifs <;> positivity

/-- `binarySeqToReal X` is at most `1` for every `X : ℕ → Bool`. -/
theorem binarySeqToReal_le_one (X : ℕ → Bool) : binarySeqToReal X ≤ 1 := by
  rw [binarySeqToReal_def, ← tsum_two_inv_pow_succ]
  exact (summable_binarySeqToReal X).tsum_le_tsum
    (fun n ↦ by split_ifs <;> [exact le_rfl; positivity]) summable_two_inv_pow_succ

/-- `binarySeqToReal X` belongs to `Set.Icc (0 : ℝ) 1` for every `X : ℕ → Bool`. -/
theorem binarySeqToReal_mem_Icc (X : ℕ → Bool) : binarySeqToReal X ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨binarySeqToReal_nonneg X, binarySeqToReal_le_one X⟩

/-- Recursive binary-expansion shift identity
`binarySeqToReal X = (if X 0 then 2⁻¹ else 0) + 2⁻¹ * binarySeqToReal (fun n ↦ X (n + 1))`. -/
theorem binarySeqToReal_shift (X : ℕ → Bool) :
    binarySeqToReal X =
      (if X 0 then (2 : ℝ)⁻¹ else 0) + (2 : ℝ)⁻¹ * binarySeqToReal (fun n ↦ X (n + 1)) := by
  rw [binarySeqToReal_def, (summable_binarySeqToReal X).tsum_eq_zero_add]
  simp only [zero_add, pow_one]; congr 1
  rw [binarySeqToReal_def, ← tsum_mul_left]; congr 1; ext n; split_ifs <;> simp [pow_succ']

/-- Left dyadic rational endpoint of the cylinder determined by `σ : List Bool`. -/
@[expose]
def dyadicLeft : List Bool → ℚ
  | [] => 0
  | b :: τ => (if b then (2⁻¹ : ℚ) else 0) + (2⁻¹ : ℚ) * dyadicLeft τ

/-- Definitional base equation `dyadicLeft [] = 0`. -/
@[simp, grind =] lemma dyadicLeft_nil : dyadicLeft [] = 0 := rfl

/-- Recursive equation for `dyadicLeft (b :: τ)`. -/
@[simp, grind =] lemma dyadicLeft_cons (b : Bool) (τ : List Bool) :
    dyadicLeft (b :: τ) = (if b then (2⁻¹ : ℚ) else 0) + (2⁻¹ : ℚ) * dyadicLeft τ := rfl

/-- Right dyadic rational endpoint `dyadicLeft σ + 2⁻¹ ^ σ.length` of `σ : List Bool`. -/
@[expose]
def dyadicRight (σ : List Bool) : ℚ :=
  dyadicLeft σ + (2⁻¹ : ℚ) ^ σ.length

/-- Definitional characterization of `Computability.dyadicRight`. -/
lemma dyadicRight_def (σ : List Bool) :
    dyadicRight σ = dyadicLeft σ + (2⁻¹ : ℚ) ^ σ.length := rfl

/-- `dyadicRight [] = 1`. -/
@[simp, grind =] lemma dyadicRight_nil : dyadicRight [] = 1 := by simp [dyadicRight_def]

/-- Recursive equation for `dyadicRight (b :: τ)`. -/
lemma dyadicRight_cons (b : Bool) (τ : List Bool) :
    dyadicRight (b :: τ) = (if b then (2⁻¹ : ℚ) else 0) + (2⁻¹ : ℚ) * dyadicRight τ := by
  simp only [dyadicRight_def, dyadicLeft_cons, List.length_cons, pow_succ']; ring

/-- `dyadicLeft σ` is nonnegative for every `σ : List Bool`. -/
theorem dyadicLeft_nonneg (σ : List Bool) : 0 ≤ dyadicLeft σ := by
  induction σ with
  | nil => simp
  | cons b τ ih => rw [dyadicLeft_cons]; cases b <;> simp <;> linarith

/-- `dyadicRight σ` is at most `1` for every `σ : List Bool`. -/
theorem dyadicRight_le_one (σ : List Bool) : dyadicRight σ ≤ 1 := by
  induction σ with
  | nil => simp
  | cons b τ ih => rw [dyadicRight_cons]; cases b <;> simp <;> linarith

/-- `dyadicLeft σ < dyadicRight σ` for every `σ : List Bool`. -/
theorem dyadicLeft_lt_dyadicRight (σ : List Bool) : dyadicLeft σ < dyadicRight σ := by
  rw [dyadicRight_def]; linarith [show (0 : ℚ) < (2⁻¹ : ℚ) ^ σ.length by positivity]

/-- Width formula `dyadicRight σ - dyadicLeft σ = 2⁻¹ ^ σ.length`. -/
@[simp, grind =] theorem dyadicRight_sub_dyadicLeft (σ : List Bool) :
    dyadicRight σ - dyadicLeft σ = (2⁻¹ : ℚ) ^ σ.length := by
  rw [dyadicRight_def]; ring

private lemma dyadicLeft_append_singleton (σ : List Bool) (b : Bool) :
    dyadicLeft (σ ++ [b]) =
      dyadicLeft σ + if b then (2⁻¹ : ℚ) ^ (σ.length + 1) else 0 := by
  induction σ with
  | nil => cases b <;> simp
  | cons c τ ih =>
    simp only [List.cons_append, dyadicLeft_cons, ih, List.length_cons, pow_succ']
    cases b
    · simp
    · simp; ring

private def dyadicNum : List Bool → ℕ
  | [] => 0
  | b :: τ => (if b then 2 ^ τ.length else 0) + dyadicNum τ

private lemma dyadicLeft_eq_dyadicNum_div (σ : List Bool) :
    dyadicLeft σ = (dyadicNum σ : ℚ) / (2 : ℚ) ^ σ.length := by
  induction σ with
  | nil => simp [dyadicNum]
  | cons b τ ih =>
    rw [dyadicLeft_cons, dyadicNum, ih, List.length_cons, pow_succ']
    have hne : (2 : ℚ) ^ τ.length ≠ 0 := pow_ne_zero _ two_ne_zero
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte, zero_add]; ring
    · simp only [↓reduceIte, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat]; field_simp [hne]

private lemma dyadicNum_lt (σ : List Bool) : dyadicNum σ < 2 ^ σ.length := by
  induction σ with
  | nil => simp [dyadicNum]
  | cons b τ ih => rw [dyadicNum, List.length_cons, pow_succ']; cases b <;> simp <;> omega

private lemma dyadicNum_inj {σ τ : List Bool} (hlen : σ.length = τ.length)
    (hEq : dyadicNum σ = dyadicNum τ) : σ = τ := by
  induction σ generalizing τ with
  | nil => cases τ <;> simp_all
  | cons a σ' ih =>
    cases τ with
    | nil => simp at hlen
    | cons b τ' =>
      have hlen' : σ'.length = τ'.length := by simpa using hlen
      have hσ : dyadicNum σ' < 2 ^ τ'.length := hlen' ▸ dyadicNum_lt σ'
      have hτ := dyadicNum_lt τ'
      rw [dyadicNum, dyadicNum, hlen'] at hEq
      have hab : a = b := by
        cases a <;> cases b <;> simp only [Bool.false_eq_true, ↓reduceIte, zero_add] at hEq
        · rfl
        · omega
        · omega
        · rfl
      subst hab
      have htail : dyadicNum σ' = dyadicNum τ' := by
        cases a <;> simp only [Bool.false_eq_true, ↓reduceIte, zero_add] at hEq <;> omega
      exact congr_arg (a :: ·) (ih hlen' htail)

private lemma exists_word_dyadicNum_eq (n : ℕ) {k : ℕ} (hk : k < 2 ^ n) :
    ∃ σ : List Bool, σ.length = n ∧ dyadicNum σ = k := by
  induction n generalizing k with
  | zero => exact ⟨[], rfl, by simp [dyadicNum]; omega⟩
  | succ n ih =>
    by_cases hlt : k < 2 ^ n
    · obtain ⟨τ, hlen, hEq⟩ := ih hlt
      exact ⟨false :: τ, by simp [hlen], by simp [dyadicNum, hEq]⟩
    · have hle : 2 ^ n ≤ k := not_lt.mp hlt
      obtain ⟨τ, hlen, hEq⟩ := ih (k := k - 2 ^ n) (by rw [pow_succ'] at hk; omega)
      exact ⟨true :: τ, by simp [hlen], by simp [dyadicNum, hlen, hEq]; omega⟩

private lemma primrec_dyadicNum : Primrec dyadicNum := by
  have hpow2 : Primrec (fun n : ℕ ↦ 2 ^ n) := by
    refine (Primrec.nat_rec₁ 1
      (Primrec.nat_mul.comp Primrec.snd (Primrec.const 2)).to₂).of_eq fun n ↦ ?_
    induction n with
    | zero => rfl
    | succ n ih => simp [Nat.pow_succ, ih]
  have hstep : Primrec fun p : List Bool × (Bool × (List Bool × ℕ)) ↦
      (if p.2.1 then 2 ^ p.2.2.1.length else 0) + p.2.2.2 := by
    have hpow : Primrec fun p : List Bool × (Bool × (List Bool × ℕ)) ↦ 2 ^ p.2.2.1.length :=
      hpow2.comp (Primrec.list_length.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)))
    have hbit : Primrec fun p : List Bool × (Bool × (List Bool × ℕ)) ↦
        if p.2.1 then 2 ^ p.2.2.1.length else 0 :=
      (Primrec.cond (Primrec.fst.comp Primrec.snd) hpow (Primrec.const 0)).of_eq fun p ↦ by
        cases p.2.1 <;> rfl
    exact Primrec.nat_add.comp hbit (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  refine (Primrec.list_rec Primrec.id (Primrec.const 0) hstep.to₂).of_eq fun σ ↦ ?_
  induction σ with
  | nil => rfl
  | cons b τ ih => exact congr_arg ((if b then 2 ^ τ.length else 0) + ·) ih

/-- `Computability.dyadicLeft` is computable on `List Bool`. -/
theorem computable_dyadicLeft : Computable dyadicLeft := by
  have hnum : Computable (fun σ : List Bool ↦ (dyadicNum σ : ℚ)) :=
    computable_rat_ofNat.comp primrec_dyadicNum.to_comp
  have hden : Computable (fun σ : List Bool ↦ (2 : ℚ) ^ σ.length) :=
    computable_rat_pow.comp (Computable.const (2 : ℚ)) Computable.list_length
  exact (computable_rat_div.comp hnum hden).of_eq fun σ ↦ (dyadicLeft_eq_dyadicNum_div σ).symm

/-- `Computability.dyadicRight` is computable on `List Bool`. -/
theorem computable_dyadicRight : Computable dyadicRight :=
  (computable_rat_add.comp computable_dyadicLeft
    (computable_rat_pow.comp (Computable.const (2⁻¹ : ℚ)) Computable.list_length)).of_eq
    fun _ ↦ rfl

private lemma mem_wordCylinder_cons_destruct {b : Bool} {τ : List Bool} {X : ℕ → Bool}
    (hX : X ∈ PiNat.wordCylinder (b :: τ)) :
    X 0 = b ∧ (fun n ↦ X (n + 1)) ∈ PiNat.wordCylinder τ :=
  ⟨by simpa using PiNat.mem_wordCylinder_iff.mp hX 0 (Nat.zero_lt_succ _),
    PiNat.mem_wordCylinder_iff.mpr fun i hi ↦ by
      simpa using PiNat.mem_wordCylinder_iff.mp hX (i + 1) (Nat.succ_lt_succ hi)⟩

private lemma dyadicRight_sub_dyadicLeft_real (σ : List Bool) :
    (dyadicRight σ : ℝ) - (dyadicLeft σ : ℝ) = (2 : ℝ)⁻¹ ^ σ.length := by
  rw [dyadicRight_def]; push_cast; ring

private lemma tendsto_two_inv_pow_zero :
    Filter.Tendsto (fun n : ℕ ↦ (2 : ℝ)⁻¹ ^ n) Filter.atTop (nhds 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

/-- If `X ∈ PiNat.wordCylinder σ`, then `dyadicLeft σ ≤ binarySeqToReal X`. -/
theorem dyadicLeft_le_binarySeqToReal {σ : List Bool} {X : ℕ → Bool}
    (hX : X ∈ PiNat.wordCylinder σ) :
    (dyadicLeft σ : ℝ) ≤ binarySeqToReal X := by
  induction σ generalizing X with
  | nil => simp [binarySeqToReal_nonneg]
  | cons b τ ih =>
    obtain ⟨h0, htail⟩ := mem_wordCylinder_cons_destruct hX
    rw [binarySeqToReal_shift, h0, dyadicLeft_cons]; push_cast
    have hle := ih htail; cases b <;> simp <;> linarith

/-- If `X ∈ PiNat.wordCylinder σ`, then `binarySeqToReal X ≤ dyadicRight σ`. -/
theorem binarySeqToReal_le_dyadicRight {σ : List Bool} {X : ℕ → Bool}
    (hX : X ∈ PiNat.wordCylinder σ) :
    binarySeqToReal X ≤ (dyadicRight σ : ℝ) := by
  induction σ generalizing X with
  | nil => simp [binarySeqToReal_le_one]
  | cons b τ ih =>
    obtain ⟨h0, htail⟩ := mem_wordCylinder_cons_destruct hX
    rw [binarySeqToReal_shift, h0, dyadicRight_cons]; push_cast
    have hle := ih htail; cases b <;> simp <;> linarith

/-- Every `x ∈ Set.Icc (0 : ℝ) 1` admits a binary expansion `X : ℕ → Bool` with
`binarySeqToReal X = x`. -/
theorem exists_binarySeqToReal_eq {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    ∃ X : ℕ → Bool, binarySeqToReal X = x := by
  classical
  let nextState : ℝ → ℝ := fun r ↦ if (2 : ℝ)⁻¹ ≤ r then 2 * r - 1 else 2 * r
  let state : ℕ → ℝ := fun n ↦ nextState^[n] x
  let X : ℕ → Bool := fun n ↦ decide ((2 : ℝ)⁻¹ ≤ state n)
  have hstate_mem : ∀ n : ℕ, state n ∈ Set.Icc (0 : ℝ) 1 := by
    intro n; induction n with
    | zero => simpa [state] using hx
    | succ n ih =>
      rw [show state (n + 1) = nextState (state n) from Function.iterate_succ_apply' nextState n x]
      dsimp only [nextState]; split_ifs <;> constructor <;> linarith [ih.1, ih.2]
  have hstate_eq : ∀ n : ℕ,
      (dyadicLeft (prefixWord X n) : ℝ) + (2 : ℝ)⁻¹ ^ n * state n = x := by
    intro n; induction n with
    | zero => simp [state]
    | succ n ih =>
      rw [prefixWord_succ, dyadicLeft_append_singleton, length_prefixWord,
        show state (n + 1) = nextState (state n) from Function.iterate_succ_apply' nextState n x]
      dsimp only [nextState]
      by_cases h : (2 : ℝ)⁻¹ ≤ state n
      · have hXn : X n = true := by simp [X, h]
        simp only [hXn, h, ↓reduceIte]; push_cast; rw [pow_succ']; linarith
      · have hXn : X n = false := by simp [X, h]
        simp only [hXn, h, Bool.false_eq_true, ↓reduceIte, add_zero]
        rw [pow_succ']; linarith
  refine ⟨X, sub_eq_zero.mp <| abs_nonpos_iff.mp <|
    ge_of_tendsto' tendsto_two_inv_pow_zero fun n ↦ ?_⟩
  have hL := dyadicLeft_le_binarySeqToReal (prefixWord_self_mem_wordCylinder X n)
  have hR := binarySeqToReal_le_dyadicRight (prefixWord_self_mem_wordCylinder X n)
  have hdiff := (length_prefixWord X n) ▸ dyadicRight_sub_dyadicLeft_real (prefixWord X n)
  have hxL : (dyadicLeft (prefixWord X n) : ℝ) ≤ x := by
    rw [← hstate_eq n]
    linarith [mul_nonneg (by positivity : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ n) (hstate_mem n).1]
  have hxR : x ≤ (dyadicLeft (prefixWord X n) : ℝ) + (2 : ℝ)⁻¹ ^ n := by
    rw [← hstate_eq n]
    linarith [mul_le_mul_of_nonneg_left (hstate_mem n).2 (by positivity : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ n)]
  rw [abs_le]; constructor <;> linarith

/-- Exact characterization of the preimage of an open rational interval `(a, b)` under
`binarySeqToReal`: `binarySeqToReal X ∈ Set.Ioo (a : ℝ) b` iff some prefix cylinder containing `X`
has dyadic endpoints strictly inside `(a, b)`. -/
theorem mem_Ioo_binarySeqToReal_iff {X : ℕ → Bool} {a b : ℚ} :
    binarySeqToReal X ∈ Set.Ioo (a : ℝ) (b : ℝ) ↔
      ∃ σ : List Bool, a < dyadicLeft σ ∧ dyadicRight σ < b ∧ X ∈ PiNat.wordCylinder σ := by
  refine ⟨fun ⟨ha, hb⟩ ↦ ?_, fun ⟨σ, ha, hb, hXσ⟩ ↦ ?_⟩
  · have hpos : (0 : ℝ) < min (binarySeqToReal X - (a : ℝ)) ((b : ℝ) - binarySeqToReal X) :=
      lt_min (sub_pos.mpr ha) (sub_pos.mpr hb)
    obtain ⟨n, hn⟩ := (tendsto_two_inv_pow_zero.eventually (gt_mem_nhds hpos)).exists
    have hL := dyadicLeft_le_binarySeqToReal (prefixWord_self_mem_wordCylinder X n)
    have hR := binarySeqToReal_le_dyadicRight (prefixWord_self_mem_wordCylinder X n)
    have hdiff := (length_prefixWord X n) ▸ dyadicRight_sub_dyadicLeft_real (prefixWord X n)
    refine ⟨prefixWord X n, ?_, ?_, prefixWord_self_mem_wordCylinder X n⟩
    · exact_mod_cast (by linarith [lt_of_lt_of_le hn (min_le_left _ _)] :
        (a : ℝ) < (dyadicLeft (prefixWord X n) : ℝ))
    · exact_mod_cast (by linarith [lt_of_lt_of_le hn (min_le_right _ _)] :
        (dyadicRight (prefixWord X n) : ℝ) < (b : ℝ))
  · exact ⟨lt_of_lt_of_le (by exact_mod_cast ha) (dyadicLeft_le_binarySeqToReal hXσ),
      lt_of_le_of_lt (binarySeqToReal_le_dyadicRight hXσ) (by exact_mod_cast hb)⟩

/-- `binarySeqToReal` is continuous from Cantor space `ℕ → Bool` to `ℝ`. -/
theorem continuous_binarySeqToReal : Continuous binarySeqToReal := by
  refine continuous_iff_continuousAt.mpr fun X ↦ ?_
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨n, hn⟩ := (tendsto_two_inv_pow_zero.eventually (gt_mem_nhds hε)).exists
  refine Filter.mem_of_superset
    ((PiNat.isOpen_wordCylinder _).mem_nhds (prefixWord_self_mem_wordCylinder X n)) fun Y hYcyl ↦ ?_
  change dist (binarySeqToReal Y) (binarySeqToReal X) < ε
  have hXL := dyadicLeft_le_binarySeqToReal (prefixWord_self_mem_wordCylinder X n)
  have hXR := binarySeqToReal_le_dyadicRight (prefixWord_self_mem_wordCylinder X n)
  have hYL := dyadicLeft_le_binarySeqToReal hYcyl
  have hYR := binarySeqToReal_le_dyadicRight hYcyl
  have hdiff := (length_prefixWord X n) ▸ dyadicRight_sub_dyadicLeft_real (prefixWord X n)
  rw [Real.dist_eq, abs_lt]; constructor <;> linarith

/-- `binarySeqToReal` is Borel measurable. -/
theorem measurable_binarySeqToReal : Measurable binarySeqToReal :=
  continuous_binarySeqToReal.measurable

private lemma dyadicLeft_le_of_prefix {u v : List Bool} (h : u <+: v) :
    dyadicLeft u ≤ dyadicLeft v := by
  rcases h with ⟨r, rfl⟩
  induction u with
  | nil => simp [dyadicLeft_nonneg]
  | cons a u' ih => simp only [List.cons_append, dyadicLeft_cons]; linarith

private lemma dyadicRight_le_of_prefix {u v : List Bool} (h : u <+: v) :
    dyadicRight v ≤ dyadicRight u := by
  rcases h with ⟨r, rfl⟩
  induction u with
  | nil => simp [dyadicRight_le_one]
  | cons a u' ih => simp only [List.cons_append, dyadicRight_cons]; linarith

private lemma fairCoinMeasure_wordsOfLength_filter_lt (n m : ℕ) (hm : m ≤ 2 ^ n) :
    fairCoinMeasure (⋃ σ ∈ (wordsOfLength n).toFinset.filter (fun σ ↦ dyadicNum σ < m),
        PiNat.wordCylinder σ) = (m : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ n := by
  let S := (wordsOfLength n).toFinset.filter (fun σ ↦ dyadicNum σ < m)
  have hcard : S.card = m := by
    have hbij : S.card = (Finset.range m).card := by
      refine Finset.card_bij (fun σ _ ↦ dyadicNum σ) ?_ ?_ ?_
      · intro σ hσ; rw [Finset.mem_range]; exact (Finset.mem_filter.mp hσ).2
      · intro σ₁ hσ₁ σ₂ hσ₂ hEq
        have h1 : σ₁.length = n := by simpa [S] using (Finset.mem_filter.mp hσ₁).1
        have h2 : σ₂.length = n := by simpa [S] using (Finset.mem_filter.mp hσ₂).1
        exact dyadicNum_inj (h1.trans h2.symm) hEq
      · intro j hj
        obtain ⟨σ, hlen, hnum⟩ :=
          exists_word_dyadicNum_eq n (lt_of_lt_of_le (Finset.mem_range.mp hj) hm)
        exact ⟨σ, Finset.mem_filter.mpr
          ⟨by simp [hlen], by simpa [hnum] using Finset.mem_range.mp hj⟩, hnum⟩
    simpa using hbij
  have hdisj : Set.PairwiseDisjoint (S : Set (List Bool)) PiNat.wordCylinder := by
    intro σ hσ τ hτ hne
    have h1 : σ.length = n := by simpa [S] using (Finset.mem_filter.mp hσ).1
    have h2 : τ.length = n := by simpa [S] using (Finset.mem_filter.mp hτ).1
    have hpf : InformationTheory.IsPrefixFree {w : List Bool | w.length = n} :=
      InformationTheory.IsPrefixFree.of_length_eq n (fun _ hw ↦ hw)
    exact PiNat.disjoint_wordCylinder_iff.mpr fun h ↦
      h.elim (fun h' ↦ hne (hpf σ h1 τ h2 h')) (fun h' ↦ hne (hpf τ h2 σ h1 h').symm)
  rw [MeasureTheory.measure_biUnion_finset hdisj (fun σ _ ↦ PiNat.measurableSet_wordCylinder σ)]
  have hsum : ∑ σ ∈ S, fairCoinMeasure (PiNat.wordCylinder σ) = ∑ _σ ∈ S, (2 : ℝ≥0∞)⁻¹ ^ n :=
    Finset.sum_congr rfl fun σ hσ ↦ by
      have hlen : σ.length = n := by simpa [S] using (Finset.mem_filter.mp hσ).1
      rw [fairCoinMeasure_wordCylinder, hlen]
  rw [hsum, Finset.sum_const, nsmul_eq_mul, hcard]

private lemma fairCoinMeasure_preimage_Iic_eq (c : ℝ) (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    fairCoinMeasure (binarySeqToReal ⁻¹' Set.Iic c) = ENNReal.ofReal c := by
  have hpow0 := tendsto_two_inv_pow_zero
  have hmul_cancel (n : ℕ) : ((2 : ℝ) ^ n * c) * (2 : ℝ)⁻¹ ^ n = c := by
    rw [mul_comm ((2 : ℝ) ^ n) c, mul_assoc, ← mul_pow,
      mul_inv_cancel₀ two_ne_zero, one_pow, mul_one]
  refine le_antisymm ?_ ?_
  -- Step 1: upper bound via length-n dyadic cylinders covering (-∞, c]
  · have hbound : ∀ n : ℕ,
        fairCoinMeasure (binarySeqToReal ⁻¹' Set.Iic c) ≤ ENNReal.ofReal (c + (2 : ℝ)⁻¹ ^ n) := by
      intro n
      let k : ℕ := ⌊(2 : ℝ) ^ n * c⌋₊
      let m : ℕ := min (k + 1) (2 ^ n)
      have hsub : binarySeqToReal ⁻¹' Set.Iic c ⊆
          ⋃ σ ∈ (wordsOfLength n).toFinset.filter (fun σ ↦ dyadicNum σ < m),
            PiNat.wordCylinder σ := by
        intro X hX
        refine Set.mem_iUnion₂.mpr ⟨prefixWord X n, ?_, prefixWord_self_mem_wordCylinder X n⟩
        rw [Finset.mem_filter, List.mem_toFinset, mem_wordsOfLength]
        refine ⟨length_prefixWord X n, lt_min ?_ ?_⟩
        · have hle : (dyadicLeft (prefixWord X n) : ℝ) ≤ c :=
            (dyadicLeft_le_binarySeqToReal (prefixWord_self_mem_wordCylinder X n)).trans hX
          have hEq : (dyadicNum (prefixWord X n) : ℝ) =
              (2 : ℝ) ^ n * (dyadicLeft (prefixWord X n) : ℝ) := by
            rw [dyadicLeft_eq_dyadicNum_div, length_prefixWord]; push_cast
            rw [mul_div_cancel₀ _ (pow_ne_zero _ two_ne_zero)]
          have hfloor : dyadicNum (prefixWord X n) ≤ k :=
            Nat.le_floor (hEq ▸ mul_le_mul_of_nonneg_left hle (by positivity))
          omega
        · simpa only [length_prefixWord] using dyadicNum_lt (prefixWord X n)
      have hreal : (m : ℝ) * (2 : ℝ)⁻¹ ^ n ≤ c + (2 : ℝ)⁻¹ ^ n := by
        have hm : (m : ℝ) ≤ (k : ℝ) + 1 := by exact_mod_cast min_le_left (k + 1) (2 ^ n)
        have hmul : (k : ℝ) * (2 : ℝ)⁻¹ ^ n ≤ c :=
          (mul_le_mul_of_nonneg_right (Nat.floor_le (mul_nonneg (by positivity) hc0))
            (by positivity)).trans_eq (hmul_cancel n)
        have hpos : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ n := by positivity
        nlinarith
      calc fairCoinMeasure (binarySeqToReal ⁻¹' Set.Iic c)
          ≤ (m : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ n :=
            (MeasureTheory.measure_mono hsub).trans_eq
              (fairCoinMeasure_wordsOfLength_filter_lt n m (min_le_right _ _))
        _ = ENNReal.ofReal ((m : ℝ) * (2 : ℝ)⁻¹ ^ n) := by
            rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast, ofReal_two_inv_pow]
        _ ≤ ENNReal.ofReal (c + (2 : ℝ)⁻¹ ^ n) := ENNReal.ofReal_le_ofReal hreal
    have ht : Filter.Tendsto (fun n : ℕ ↦ ENNReal.ofReal (c + (2 : ℝ)⁻¹ ^ n))
        Filter.atTop (nhds (ENNReal.ofReal c)) := by
      simpa [Function.comp_def] using ENNReal.continuous_ofReal.continuousAt.tendsto.comp
        ((tendsto_const_nhds (x := c)).add hpow0)
    exact ge_of_tendsto' ht hbound
  -- Step 2: lower bound via length-n dyadic cylinders contained in (-∞, c]
  · have hbound : ∀ n : ℕ,
        ENNReal.ofReal (c - (2 : ℝ)⁻¹ ^ n) ≤ fairCoinMeasure (binarySeqToReal ⁻¹' Set.Iic c) := by
      intro n
      let k : ℕ := ⌊(2 : ℝ) ^ n * c⌋₊
      have hk_le : k ≤ 2 ^ n := Nat.floor_le_of_le <| by
        push_cast; nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) n]
      have hsub : (⋃ σ ∈ (wordsOfLength n).toFinset.filter (fun σ ↦ dyadicNum σ < k),
            PiNat.wordCylinder σ) ⊆ binarySeqToReal ⁻¹' Set.Iic c := by
        intro X hX; rcases Set.mem_iUnion₂.mp hX with ⟨σ, hσ, hXσ⟩
        rw [Finset.mem_filter, List.mem_toFinset, mem_wordsOfLength] at hσ
        refine (binarySeqToReal_le_dyadicRight hXσ).trans ?_
        have hR : (dyadicRight σ : ℝ) = ((dyadicNum σ + 1 : ℕ) : ℝ) * (2 : ℝ)⁻¹ ^ n := by
          rw [dyadicRight_def, dyadicLeft_eq_dyadicNum_div, hσ.1]; push_cast; rw [inv_pow]; ring
        have h1 : ((dyadicNum σ + 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast hσ.2
        have hk : (k : ℝ) ≤ (2 : ℝ) ^ n * c := Nat.floor_le (mul_nonneg (by positivity) hc0)
        rw [hR]
        exact (mul_le_mul_of_nonneg_right (h1.trans hk) (by positivity)).trans_eq (hmul_cancel n)
      have hreal : c - (2 : ℝ)⁻¹ ^ n ≤ (k : ℝ) * (2 : ℝ)⁻¹ ^ n := by
        have hstep : c ≤ ((k : ℝ) + 1) * (2 : ℝ)⁻¹ ^ n :=
          (hmul_cancel n).symm ▸
            mul_le_mul_of_nonneg_right (Nat.lt_floor_add_one _).le (by positivity)
        linarith
      calc ENNReal.ofReal (c - (2 : ℝ)⁻¹ ^ n)
          ≤ ENNReal.ofReal ((k : ℝ) * (2 : ℝ)⁻¹ ^ n) := ENNReal.ofReal_le_ofReal hreal
        _ = (k : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ n := by
            rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast, ofReal_two_inv_pow]
        _ ≤ fairCoinMeasure (binarySeqToReal ⁻¹' Set.Iic c) :=
            (fairCoinMeasure_wordsOfLength_filter_lt n k hk_le) ▸ MeasureTheory.measure_mono hsub
    have ht : Filter.Tendsto (fun n : ℕ ↦ ENNReal.ofReal (c - (2 : ℝ)⁻¹ ^ n))
        Filter.atTop (nhds (ENNReal.ofReal c)) := by
      simpa [Function.comp_def] using ENNReal.continuous_ofReal.continuousAt.tendsto.comp
        ((tendsto_const_nhds (x := c)).sub hpow0)
    exact le_of_tendsto' ht hbound

/-- Pushforward of `fairCoinMeasure` under `binarySeqToReal` equals Lebesgue measure restricted to
`Set.Icc (0 : ℝ) 1`. -/
theorem map_binarySeqToReal_fairCoinMeasure :
    MeasureTheory.Measure.map binarySeqToReal fairCoinMeasure =
      MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1) := by
  have : MeasureTheory.IsFiniteMeasure
      (MeasureTheory.Measure.map binarySeqToReal fairCoinMeasure) :=
    MeasureTheory.Measure.isFiniteMeasure_map fairCoinMeasure binarySeqToReal
  refine MeasureTheory.Measure.ext_of_Iic _ _ fun c ↦ ?_
  rw [MeasureTheory.Measure.map_apply measurable_binarySeqToReal measurableSet_Iic,
    MeasureTheory.Measure.restrict_apply measurableSet_Iic]
  by_cases hc0 : c < 0
  · have hpre : binarySeqToReal ⁻¹' Set.Iic c = ∅ := by
      ext X; simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_empty_iff_false, iff_false, not_le]
      exact lt_of_lt_of_le hc0 (binarySeqToReal_nonneg X)
    have hinter : Set.Iic c ∩ Set.Icc (0 : ℝ) 1 = ∅ := by
      ext x; simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc, Set.mem_empty_iff_false,
        iff_false, not_and]
      intro h1 h2 _; linarith
    rw [hpre, hinter]; simp
  · push Not at hc0
    by_cases hc1 : c ≤ 1
    · have hinter : Set.Iic c ∩ Set.Icc (0 : ℝ) 1 = Set.Icc (0 : ℝ) c := by
        ext x; simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc]
        exact ⟨fun ⟨hxc, hx0, _⟩ ↦ ⟨hx0, hxc⟩, fun ⟨hx0, hxc⟩ ↦ ⟨hxc, hx0, hxc.trans hc1⟩⟩
      rw [hinter, Real.volume_Icc, sub_zero]
      exact fairCoinMeasure_preimage_Iic_eq c hc0 hc1
    · push Not at hc1
      have hpre : binarySeqToReal ⁻¹' Set.Iic c = Set.univ := by
        ext X; simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_univ, iff_true]
        exact (binarySeqToReal_le_one X).trans hc1.le
      have hinter : Set.Iic c ∩ Set.Icc (0 : ℝ) 1 = Set.Icc (0 : ℝ) 1 := by
        ext x; simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc, and_iff_right_iff_imp]
        intro hx; exact hx.2.trans hc1.le
      rw [hpre, fairCoinMeasure_univ, hinter, Real.volume_Icc, sub_zero, ENNReal.ofReal_one]

/-- Preimage measure formula: for every measurable `S : Set ℝ`,
`fairCoinMeasure (binarySeqToReal ⁻¹' S) = MeasureTheory.volume (S ∩ Set.Icc 0 1)`. -/
theorem fairCoinMeasure_preimage_binarySeqToReal {S : Set ℝ} (hS : MeasurableSet S) :
    fairCoinMeasure (binarySeqToReal ⁻¹' S) = MeasureTheory.volume (S ∩ Set.Icc (0 : ℝ) 1) := by
  rw [← MeasureTheory.Measure.map_apply measurable_binarySeqToReal hS,
    map_binarySeqToReal_fairCoinMeasure, MeasureTheory.Measure.restrict_apply hS]

end BinaryExpansion

section RealMartinLofRandomness

/-- A sequence `U : ℕ → Set ℝ` is a uniformly c.e. sequence of open subsets of `ℝ` if some r.e.
predicate `R : ℕ × ℚ × ℚ → Prop` enumerates open rational intervals `(a, b)` generating each
`U m`. -/
@[expose]
def IsUniformCEOpenRealSeq (U : ℕ → Set ℝ) : Prop :=
  ∃ R : ℕ × ℚ × ℚ → Prop, REPred R ∧
    ∀ m : ℕ, U m = ⋃ (p : ℚ × ℚ) (_ : R (m, p)), Set.Ioo (p.1 : ℝ) (p.2 : ℝ)

/-- Definitional equality unfolding `Computability.IsUniformCEOpenRealSeq`. -/
lemma isUniformCEOpenRealSeq_def (U : ℕ → Set ℝ) :
    IsUniformCEOpenRealSeq U =
      (∃ R : ℕ × ℚ × ℚ → Prop, REPred R ∧
        ∀ m : ℕ, U m = ⋃ (p : ℚ × ℚ) (_ : R (m, p)), Set.Ioo (p.1 : ℝ) (p.2 : ℝ)) := rfl

/-- Logical characterization of `Computability.IsUniformCEOpenRealSeq`. -/
@[simp, grind =] lemma isUniformCEOpenRealSeq_iff {U : ℕ → Set ℝ} :
    IsUniformCEOpenRealSeq U ↔
      ∃ R : ℕ × ℚ × ℚ → Prop, REPred R ∧
        ∀ m : ℕ, U m = ⋃ (p : ℚ × ℚ) (_ : R (m, p)), Set.Ioo (p.1 : ℝ) (p.2 : ℝ) := Iff.rfl

/-- Every level `U m` of a uniformly c.e. open sequence on `ℝ` is open. -/
theorem IsUniformCEOpenRealSeq.isOpen {U : ℕ → Set ℝ} (hU : IsUniformCEOpenRealSeq U) (m : ℕ) :
    IsOpen (U m) := by
  obtain ⟨R, -, hEq⟩ := hU
  rw [hEq m]; exact isOpen_iUnion fun _ ↦ isOpen_iUnion fun _ ↦ isOpen_Ioo

/-- Every level `U m` of a uniformly c.e. open sequence on `ℝ` is measurable. -/
theorem IsUniformCEOpenRealSeq.measurableSet {U : ℕ → Set ℝ} (hU : IsUniformCEOpenRealSeq U)
    (m : ℕ) : MeasurableSet (U m) :=
  (hU.isOpen m).measurableSet

/-- A sequence `U : ℕ → Set ℝ` is a real Martin-Löf test if it is uniformly c.e. open and satisfies
`MeasureTheory.volume (U m) ≤ 2⁻¹ ^ m` for every `m : ℕ`. -/
@[expose]
def IsRealMartinLofTest (U : ℕ → Set ℝ) : Prop :=
  IsUniformCEOpenRealSeq U ∧ ∀ m : ℕ, MeasureTheory.volume (U m) ≤ (2 : ℝ≥0∞)⁻¹ ^ m

/-- Definitional equality unfolding `Computability.IsRealMartinLofTest`. -/
lemma isRealMartinLofTest_def (U : ℕ → Set ℝ) :
    IsRealMartinLofTest U =
      (IsUniformCEOpenRealSeq U ∧ ∀ m : ℕ, MeasureTheory.volume (U m) ≤ (2 : ℝ≥0∞)⁻¹ ^ m) := rfl

/-- Logical characterization of `Computability.IsRealMartinLofTest`. -/
@[simp, grind =] lemma isRealMartinLofTest_iff {U : ℕ → Set ℝ} :
    IsRealMartinLofTest U ↔
      IsUniformCEOpenRealSeq U ∧ ∀ m : ℕ, MeasureTheory.volume (U m) ≤ (2 : ℝ≥0∞)⁻¹ ^ m := Iff.rfl

/-- Every real Martin-Löf test is a uniformly c.e. open sequence on `ℝ`. -/
lemma IsRealMartinLofTest.isUniformCEOpenRealSeq {U : ℕ → Set ℝ} (hU : IsRealMartinLofTest U) :
    IsUniformCEOpenRealSeq U := hU.1

/-- Level-`m` dyadic Lebesgue measure bound for a real Martin-Löf test `U`. -/
lemma IsRealMartinLofTest.measure_le {U : ℕ → Set ℝ} (hU : IsRealMartinLofTest U) (m : ℕ) :
    MeasureTheory.volume (U m) ≤ (2 : ℝ≥0∞)⁻¹ ^ m := hU.2 m

/-- A real number `x : ℝ` is Martin-Löf random if it avoids `⋂ m : ℕ, U m` for every real
Martin-Löf test `U`. -/
@[expose]
def IsRealMartinLofRandom (x : ℝ) : Prop :=
  ∀ U : ℕ → Set ℝ, IsRealMartinLofTest U → x ∉ ⋂ m : ℕ, U m

/-- Definitional equality unfolding `Computability.IsRealMartinLofRandom`. -/
lemma isRealMartinLofRandom_def (x : ℝ) :
    IsRealMartinLofRandom x =
      (∀ U : ℕ → Set ℝ, IsRealMartinLofTest U → x ∉ ⋂ m : ℕ, U m) := rfl

/-- Logical characterization of `Computability.IsRealMartinLofRandom`. -/
@[simp, grind =] lemma isRealMartinLofRandom_iff {x : ℝ} :
    IsRealMartinLofRandom x ↔ ∀ U : ℕ → Set ℝ, IsRealMartinLofTest U → x ∉ ⋂ m : ℕ, U m :=
  Iff.rfl

/-- A sequence `S : ℕ → Set ℝ` is a real Solovay test if it is uniformly c.e. open and satisfies
`(∑' k : ℕ, MeasureTheory.volume (S k)) ≠ ⊤`. -/
@[expose]
def IsRealSolovayTest (S : ℕ → Set ℝ) : Prop :=
  IsUniformCEOpenRealSeq S ∧ (∑' k : ℕ, MeasureTheory.volume (S k)) ≠ ⊤

/-- Definitional equality unfolding `Computability.IsRealSolovayTest`. -/
lemma isRealSolovayTest_def (S : ℕ → Set ℝ) :
    IsRealSolovayTest S =
      (IsUniformCEOpenRealSeq S ∧ (∑' k : ℕ, MeasureTheory.volume (S k)) ≠ ⊤) := rfl

/-- Logical characterization of `Computability.IsRealSolovayTest`. -/
@[simp, grind =] lemma isRealSolovayTest_iff {S : ℕ → Set ℝ} :
    IsRealSolovayTest S ↔
      IsUniformCEOpenRealSeq S ∧ (∑' k : ℕ, MeasureTheory.volume (S k)) ≠ ⊤ := Iff.rfl

/-- A real Solovay test `S` captures `x : ℝ` if `x ∈ S k` for infinitely many `k : ℕ`. -/
@[expose]
def CapturesRealSolovay (S : ℕ → Set ℝ) (x : ℝ) : Prop :=
  ∃ᶠ k in Filter.atTop, x ∈ S k

/-- Definitional equality unfolding `Computability.CapturesRealSolovay`. -/
lemma capturesRealSolovay_def (S : ℕ → Set ℝ) (x : ℝ) :
    CapturesRealSolovay S x = (∃ᶠ k in Filter.atTop, x ∈ S k) := rfl

/-- Logical characterization of `Computability.CapturesRealSolovay`. -/
@[simp, grind =] lemma capturesRealSolovay_iff {S : ℕ → Set ℝ} {x : ℝ} :
    CapturesRealSolovay S x ↔ ∃ᶠ k in Filter.atTop, x ∈ S k := Iff.rfl

private lemma isUniformCEOpenRealSeq_of_computable_endpoints {a b : ℕ → ℚ}
    (ha : Computable a) (hb : Computable b) :
    IsUniformCEOpenRealSeq (fun m ↦ Set.Ioo (a m : ℝ) (b m : ℝ)) := by
  have h1 : ComputablePred (fun q : ℕ × ℚ × ℚ ↦ q.2.1 = a q.1) :=
    computablePred_comp computable_rat_eq
      ((Computable.fst.comp Computable.snd).pair (ha.comp Computable.fst))
  have h2 : ComputablePred (fun q : ℕ × ℚ × ℚ ↦ q.2.2 = b q.1) :=
    computablePred_comp computable_rat_eq
      ((Computable.snd.comp Computable.snd).pair (hb.comp Computable.fst))
  refine isUniformCEOpenRealSeq_iff.mpr ⟨_, (h1.and h2).to_re, fun m ↦ ?_⟩
  ext x; simp only [Set.mem_iUnion, exists_prop]
  exact ⟨fun hx ↦ ⟨(a m, b m), ⟨rfl, rfl⟩, hx⟩,
    fun ⟨p, ⟨hpa, hpb⟩, hx⟩ ↦ by simpa [hpa, hpb] using hx⟩

private lemma isUniformCEOpenRealSeq_preimage_add_rat {U : ℕ → Set ℝ}
    (hU : IsUniformCEOpenRealSeq U) (q : ℚ) :
    IsUniformCEOpenRealSeq (fun m ↦ (· + (q : ℝ)) ⁻¹' U m) := by
  obtain ⟨R, hR, hUEq⟩ := isUniformCEOpenRealSeq_iff.mp hU
  have hmap : Computable (fun p : ℕ × ℚ × ℚ ↦ (p.1, p.2.1 + q, p.2.2 + q)) :=
    Computable.fst.pair
      ((computable_rat_add.comp (Computable.fst.comp Computable.snd) (Computable.const q)).pair
        (computable_rat_add.comp (Computable.snd.comp Computable.snd) (Computable.const q)))
  refine isUniformCEOpenRealSeq_iff.mpr ⟨_, hR.comp hmap, fun m ↦ ?_⟩
  ext y; simp only [Set.mem_preimage, hUEq m, Set.mem_iUnion, exists_prop, Set.mem_Ioo]
  refine ⟨fun ⟨p, hRp, h1, h2⟩ ↦ ⟨(p.1 - q, p.2 - q), by simpa [sub_add_cancel] using hRp,
      by push_cast; linarith, by push_cast; linarith⟩,
    fun ⟨p, hRp, h1, h2⟩ ↦ ⟨(p.1 + q, p.2 + q), hRp,
      by push_cast; linarith, by push_cast; linarith⟩⟩

/-- No rational number `q : ℚ` is Martin-Löf random as a real number. -/
theorem not_isRealMartinLofRandom_rat (q : ℚ) : ¬ IsRealMartinLofRandom (q : ℝ) := by
  intro hrand
  let a : ℕ → ℚ := fun m ↦ q - (2⁻¹ : ℚ) ^ (m + 1)
  let b : ℕ → ℚ := fun m ↦ q + (2⁻¹ : ℚ) ^ (m + 1)
  have hpow : Computable (fun m : ℕ ↦ (2⁻¹ : ℚ) ^ (m + 1)) :=
    computable_rat_pow.comp (Computable.const (2⁻¹ : ℚ)) Computable.succ
  have hce := isUniformCEOpenRealSeq_of_computable_endpoints
    (computable_rat_sub.comp (Computable.const q) hpow)
    (computable_rat_add.comp (Computable.const q) hpow)
  have hmeas : ∀ m : ℕ, MeasureTheory.volume (Set.Ioo (a m : ℝ) (b m : ℝ)) ≤ (2 : ℝ≥0∞)⁻¹ ^ m := by
    intro m; rw [Real.volume_Ioo]
    have hsub : (b m : ℝ) - (a m : ℝ) = (2 : ℝ)⁻¹ ^ m := by
      simp only [a, b]; push_cast; rw [pow_succ']; ring
    rw [hsub, ofReal_two_inv_pow]
  have hmem : (q : ℝ) ∈ ⋂ m : ℕ, Set.Ioo (a m : ℝ) (b m : ℝ) :=
    Set.mem_iInter.mpr fun m ↦ by
      have hpos : (0 : ℝ) < (2 : ℝ)⁻¹ ^ (m + 1) := by positivity
      simp only [a, b, Set.mem_Ioo]; push_cast; exact ⟨by linarith, by linarith⟩
  exact isRealMartinLofRandom_iff.mp hrand _ (isRealMartinLofTest_iff.mpr ⟨hce, hmeas⟩) hmem

/-- Every real Martin-Löf random number is irrational. -/
theorem IsRealMartinLofRandom.irrational {x : ℝ} (hx : IsRealMartinLofRandom x) :
    Irrational x := by
  rintro ⟨q, rfl⟩; exact not_isRealMartinLofRandom_rat q hx

private lemma isRealMartinLofRandom_add_rat {x : ℝ} (hx : IsRealMartinLofRandom x) (q : ℚ) :
    IsRealMartinLofRandom (x + (q : ℝ)) := by
  refine isRealMartinLofRandom_iff.mpr fun U hU hmem ↦ ?_
  have hV_ce := isUniformCEOpenRealSeq_preimage_add_rat hU.isUniformCEOpenRealSeq q
  have hV_meas : ∀ m : ℕ, MeasureTheory.volume ((· + (q : ℝ)) ⁻¹' U m) ≤ (2 : ℝ≥0∞)⁻¹ ^ m :=
    fun m ↦ by rw [MeasureTheory.measure_preimage_add_right]; exact hU.measure_le m
  exact isRealMartinLofRandom_iff.mp hx _ (isRealMartinLofTest_iff.mpr ⟨hV_ce, hV_meas⟩)
    (Set.mem_iInter.mpr fun m ↦ Set.mem_iInter.mp hmem m)

/-- Rational translation invariance: `x + q` is real Martin-Löf random iff `x` is. -/
theorem isRealMartinLofRandom_add_rat_iff {x : ℝ} (q : ℚ) :
    IsRealMartinLofRandom (x + (q : ℝ)) ↔ IsRealMartinLofRandom x :=
  ⟨fun h ↦ by simpa using isRealMartinLofRandom_add_rat h (-q),
    fun h ↦ isRealMartinLofRandom_add_rat h q⟩

private lemma isRealMartinLofRandom_mul_rat_pos {x : ℝ} (hx : IsRealMartinLofRandom x)
    {e : ℚ} (he : 0 < e) : IsRealMartinLofRandom ((e : ℝ) * x) := by
  refine isRealMartinLofRandom_iff.mpr fun U hU hmem ↦ ?_
  obtain ⟨R, hR, hUEq⟩ := isUniformCEOpenRealSeq_iff.mp hU.isUniformCEOpenRealSeq
  have heR : (0 : ℝ) < (e : ℝ) := by exact_mod_cast he
  have hene : (e : ℝ) ≠ 0 := heR.ne'
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one heR (by norm_num : (2 : ℝ)⁻¹ < 1)
  have hinv_le : (e : ℝ)⁻¹ ≤ (2 : ℝ) ^ k := by
    simpa [inv_pow] using ((inv_lt_inv₀ heR (by positivity)).mpr hk).le
  let V : ℕ → Set ℝ := fun m ↦ ((e : ℝ) * ·) ⁻¹' U (m + k)
  have hV_ce : IsUniformCEOpenRealSeq V := by
    have hmap : Computable (fun p : ℕ × ℚ × ℚ ↦ (p.1 + k, e * p.2.1, e * p.2.2)) :=
      (Primrec.nat_add.to_comp.comp Computable.fst (Computable.const k)).pair
        ((computable_rat_mul.comp (Computable.const e) (Computable.fst.comp Computable.snd)).pair
          (computable_rat_mul.comp (Computable.const e) (Computable.snd.comp Computable.snd)))
    refine isUniformCEOpenRealSeq_iff.mpr ⟨_, hR.comp hmap, fun m ↦ ?_⟩
    ext y; simp only [V, Set.mem_preimage, hUEq (m + k), Set.mem_iUnion, exists_prop, Set.mem_Ioo]
    refine ⟨fun ⟨p, hRp, h1, h2⟩ ↦ ⟨(e⁻¹ * p.1, e⁻¹ * p.2),
        by simpa [mul_inv_cancel_left₀ he.ne'] using hRp,
        by
          push_cast
          simpa [inv_mul_cancel_left₀ hene] using mul_lt_mul_of_pos_left h1 (inv_pos.mpr heR),
        by
          push_cast
          simpa [inv_mul_cancel_left₀ hene] using mul_lt_mul_of_pos_left h2 (inv_pos.mpr heR)⟩,
      fun ⟨p, hRp, h1, h2⟩ ↦ ⟨(e * p.1, e * p.2), hRp,
        by push_cast; exact mul_lt_mul_of_pos_left h1 heR,
        by push_cast; exact mul_lt_mul_of_pos_left h2 heR⟩⟩
  have hV_meas : ∀ m : ℕ, MeasureTheory.volume (V m) ≤ (2 : ℝ≥0∞)⁻¹ ^ m := by
    intro m; dsimp only [V]
    rw [Real.volume_preimage_mul_left hene, abs_of_pos (inv_pos.mpr heR)]
    have hcoef : ENNReal.ofReal (e : ℝ)⁻¹ ≤ (2 : ℝ≥0∞) ^ k :=
      (ENNReal.ofReal_le_ofReal hinv_le).trans_eq
        (by rw [ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat])
    calc ENNReal.ofReal (e : ℝ)⁻¹ * MeasureTheory.volume (U (m + k))
        ≤ (2 : ℝ≥0∞) ^ k * (2 : ℝ≥0∞)⁻¹ ^ (m + k) := mul_le_mul' hcoef (hU.measure_le (m + k))
      _ = ((2 : ℝ≥0∞) ^ k * (2 : ℝ≥0∞)⁻¹ ^ k) * (2 : ℝ≥0∞)⁻¹ ^ m := by rw [pow_add]; ring
      _ = (2 : ℝ≥0∞)⁻¹ ^ m := by
          rw [← ENNReal.inv_pow, ENNReal.mul_inv_cancel (pow_ne_zero k two_ne_zero)
            (ENNReal.pow_ne_top ENNReal.ofNat_ne_top), one_mul]
  exact isRealMartinLofRandom_iff.mp hx V (isRealMartinLofTest_iff.mpr ⟨hV_ce, hV_meas⟩)
    (Set.mem_iInter.mpr fun m ↦ Set.mem_iInter.mp hmem (m + k))

/-- Positive rational scaling invariance: `(e : ℝ) * x` is real Martin-Löf random iff `x` is, for
every rational `e > 0`. -/
theorem isRealMartinLofRandom_mul_rat_pos_iff {x : ℝ} {e : ℚ} (he : 0 < e) :
    IsRealMartinLofRandom ((e : ℝ) * x) ↔ IsRealMartinLofRandom x :=
  ⟨fun h ↦ by
      have heR : (e : ℝ) ≠ 0 := by exact_mod_cast he.ne'
      simpa [Rat.cast_inv, inv_mul_cancel_left₀ heR] using
        isRealMartinLofRandom_mul_rat_pos h (inv_pos.mpr he),
    fun h ↦ isRealMartinLofRandom_mul_rat_pos h he⟩

private lemma isUniformCEOpenSeq_preimage_binarySeqToReal {U : ℕ → Set ℝ}
    (hU : IsUniformCEOpenRealSeq U) :
    IsUniformCEOpenSeq (fun m ↦ binarySeqToReal ⁻¹' U m) := by
  obtain ⟨R, hR, hUEq⟩ := isUniformCEOpenRealSeq_iff.mp hU
  have hlt1 : ComputablePred (fun q : (ℕ × List Bool) × (ℚ × ℚ) ↦ q.2.1 < dyadicLeft q.1.2) :=
    computablePred_comp computablePred_rat_lt
      ((Computable.fst.comp Computable.snd).pair
        (computable_dyadicLeft.comp (Computable.snd.comp Computable.fst)))
  have hlt2 : ComputablePred (fun q : (ℕ × List Bool) × (ℚ × ℚ) ↦ dyadicRight q.1.2 < q.2.2) :=
    computablePred_comp computablePred_rat_lt
      ((computable_dyadicRight.comp (Computable.snd.comp Computable.fst)).pair
        (Computable.snd.comp Computable.snd))
  have hR' : REPred (fun q : (ℕ × List Bool) × (ℚ × ℚ) ↦ R (q.1.1, q.2)) :=
    hR.comp ((Computable.fst.comp Computable.fst).pair Computable.snd)
  have hS_re := rePred_exists_primcodable
    ((rePred_and_computablePred (hlt1.and hlt2) hR').of_eq fun _ ↦ and_assoc)
  refine isUniformCEOpenSeq_iff.mpr ⟨_, hS_re, fun m ↦ ?_⟩
  ext X; simp only [Set.mem_preimage, hUEq m, Set.mem_iUnion, exists_prop]
  refine ⟨fun ⟨ab, hRab, hXab⟩ ↦ ?_, fun ⟨σ, ⟨ab, ha, hb, hRab⟩, hXσ⟩ ↦
      ⟨ab, hRab, mem_Ioo_binarySeqToReal_iff.mpr ⟨σ, ha, hb, hXσ⟩⟩⟩
  obtain ⟨σ, ha, hb, hXσ⟩ := mem_Ioo_binarySeqToReal_iff.mp hXab
  exact ⟨σ, ⟨ab, ha, hb, hRab⟩, hXσ⟩

private lemma isMartinLofRandom_of_isRealMartinLofRandom {X : ℕ → Bool}
    (hX : IsRealMartinLofRandom (binarySeqToReal X)) : IsMartinLofRandom X := by
  have hirr : Irrational (binarySeqToReal X) := hX.irrational
  refine isMartinLofRandom_iff.mpr fun V hV hmem ↦ ?_
  obtain ⟨R, hR, hVEq⟩ := isUniformCEOpenSeq_iff.mp hV.isUniformCEOpenSeq
  let U : ℕ → Set ℝ := fun m ↦
    ⋃ (σ : List Bool) (_ : R (m, σ)), Set.Ioo (dyadicLeft σ : ℝ) (dyadicRight σ : ℝ)
  have hU_ce : IsUniformCEOpenRealSeq U := by
    have h1 : ComputablePred (fun q : (ℕ × ℚ × ℚ) × List Bool ↦ q.1.2.1 = dyadicLeft q.2) :=
      computablePred_comp computable_rat_eq
        ((Computable.fst.comp (Computable.snd.comp Computable.fst)).pair
          (computable_dyadicLeft.comp Computable.snd))
    have h2 : ComputablePred (fun q : (ℕ × ℚ × ℚ) × List Bool ↦ q.1.2.2 = dyadicRight q.2) :=
      computablePred_comp computable_rat_eq
        ((Computable.snd.comp (Computable.snd.comp Computable.fst)).pair
          (computable_dyadicRight.comp Computable.snd))
    have hR' : REPred (fun q : (ℕ × ℚ × ℚ) × List Bool ↦ R (q.1.1, q.2)) :=
      hR.comp ((Computable.fst.comp Computable.fst).pair Computable.snd)
    have hS_re := rePred_exists_primcodable
      ((rePred_and_computablePred (h1.and h2) hR').of_eq fun _ ↦ and_assoc)
    refine isUniformCEOpenRealSeq_iff.mpr ⟨_, hS_re, fun m ↦ ?_⟩
    ext x; simp only [U, Set.mem_iUnion, exists_prop]
    exact ⟨fun ⟨σ, hRσ, hx⟩ ↦ ⟨(dyadicLeft σ, dyadicRight σ), ⟨σ, rfl, rfl, hRσ⟩, hx⟩,
      fun ⟨ab, ⟨σ, h1, h2, hRσ⟩, hx⟩ ↦ ⟨σ, hRσ, by simpa [h1, h2] using hx⟩⟩
  have hU_meas : ∀ m : ℕ, MeasureTheory.volume (U m) ≤ (2 : ℝ≥0∞)⁻¹ ^ m := by
    intro m
    let S : Set (List Bool) := {σ : List Bool | R (m, σ)}
    let M : Set (List Bool) := minimalPrefixes S
    have hsub : U m ⊆ ⋃ σ : M, Set.Ioo (dyadicLeft σ.val : ℝ) (dyadicRight σ.val : ℝ) := by
      intro x hx; rcases Set.mem_iUnion₂.mp hx with ⟨σ, hRσ, hxσ⟩
      obtain ⟨τ, hτM, hτσ⟩ := exists_mem_minimalPrefixes_isPrefix (S := S) hRσ
      exact Set.mem_iUnion.mpr ⟨⟨τ, hτM⟩,
        lt_of_le_of_lt (by exact_mod_cast dyadicLeft_le_of_prefix hτσ) hxσ.1,
        lt_of_lt_of_le hxσ.2 (by exact_mod_cast dyadicRight_le_of_prefix hτσ)⟩
    have : Countable M := M.to_countable
    calc MeasureTheory.volume (U m)
        ≤ MeasureTheory.volume (⋃ σ : M, Set.Ioo (dyadicLeft σ.val : ℝ) (dyadicRight σ.val : ℝ)) :=
          MeasureTheory.measure_mono hsub
      _ ≤ ∑' σ : M, MeasureTheory.volume (Set.Ioo (dyadicLeft σ.val : ℝ) (dyadicRight σ.val : ℝ)) :=
          MeasureTheory.measure_iUnion_le _
      _ = ∑' σ : M, (2 : ℝ≥0∞)⁻¹ ^ σ.val.length := by
          congr 1; ext σ
          rw [Real.volume_Ioo, dyadicRight_sub_dyadicLeft_real, ofReal_two_inv_pow]
      _ = fairCoinMeasure (⋃ σ ∈ M, PiNat.wordCylinder σ) :=
          (fairCoinMeasure_biUnion_of_isPrefixFree (isPrefixFree_minimalPrefixes S)).symm
      _ = fairCoinMeasure (V m) := by rw [biUnion_minimalPrefixes_wordCylinder]; simp [S, hVEq m]
      _ ≤ (2 : ℝ≥0∞)⁻¹ ^ m := hV.measure_le m
  refine isRealMartinLofRandom_iff.mp hX U (isRealMartinLofTest_iff.mpr ⟨hU_ce, hU_meas⟩)
    (Set.mem_iInter.mpr fun m ↦ ?_)
  have hm := Set.mem_iInter.mp hmem m; rw [hVEq m] at hm
  rcases Set.mem_iUnion₂.mp hm with ⟨σ, hRσ, hXσ⟩
  exact Set.mem_iUnion₂.mpr ⟨σ, hRσ,
    lt_of_le_of_ne (dyadicLeft_le_binarySeqToReal hXσ) fun hEq ↦ hirr ⟨dyadicLeft σ, hEq⟩,
    lt_of_le_of_ne (binarySeqToReal_le_dyadicRight hXσ) fun hEq ↦ hirr ⟨dyadicRight σ, hEq.symm⟩⟩

private lemma isRealMartinLofRandom_of_isMartinLofRandom {X : ℕ → Bool}
    (hX : IsMartinLofRandom X) : IsRealMartinLofRandom (binarySeqToReal X) := by
  refine isRealMartinLofRandom_iff.mpr fun U hU hmem ↦ ?_
  have hV_ce := isUniformCEOpenSeq_preimage_binarySeqToReal hU.isUniformCEOpenRealSeq
  have hV_meas : ∀ m : ℕ, fairCoinMeasure (binarySeqToReal ⁻¹' U m) ≤ (2 : ℝ≥0∞)⁻¹ ^ m :=
    fun m ↦ by
      rw [fairCoinMeasure_preimage_binarySeqToReal (hU.isUniformCEOpenRealSeq.measurableSet m)]
      exact (MeasureTheory.measure_mono Set.inter_subset_left).trans (hU.measure_le m)
  exact isMartinLofRandom_iff.mp hX _ (isMartinLofTest_iff.mpr ⟨hV_ce, hV_meas⟩)
    (Set.mem_iInter.mpr fun m ↦ Set.mem_iInter.mp hmem m)

/-- **Cantor-Space / Real-Line Bridge Theorem**: `binarySeqToReal X` is real Martin-Löf random if
and only if `X` is Martin-Löf random in Cantor space `ℕ → Bool`. -/
theorem isRealMartinLofRandom_binarySeqToReal_iff {X : ℕ → Bool} :
    IsRealMartinLofRandom (binarySeqToReal X) ↔ IsMartinLofRandom X :=
  ⟨isMartinLofRandom_of_isRealMartinLofRandom, isRealMartinLofRandom_of_isMartinLofRandom⟩

/-- For every `x ∈ Set.Ico (0 : ℝ) 1`, `x` is real Martin-Löf random iff `x = binarySeqToReal X`
for some Martin-Löf random binary sequence `X : ℕ → Bool`. -/
theorem isRealMartinLofRandom_iff_exists_binarySeqToReal {x : ℝ} (hx : x ∈ Set.Ico (0 : ℝ) 1) :
    IsRealMartinLofRandom x ↔ ∃ X : ℕ → Bool, binarySeqToReal X = x ∧ IsMartinLofRandom X := by
  refine ⟨fun hrand ↦ ?_, fun ⟨X, hEq, hX⟩ ↦ hEq ▸ isRealMartinLofRandom_binarySeqToReal_iff.mpr hX⟩
  obtain ⟨X, hEq⟩ := exists_binarySeqToReal_eq ⟨hx.1, hx.2.le⟩
  exact ⟨X, hEq, isRealMartinLofRandom_binarySeqToReal_iff.mp (hEq.symm ▸ hrand)⟩

/-- No real Solovay test captures a real Martin-Löf random number infinitely often. -/
theorem IsRealMartinLofRandom.not_capturesRealSolovay {x : ℝ} (hx : IsRealMartinLofRandom x)
    {S : ℕ → Set ℝ} (hS : IsRealSolovayTest S) : ¬ CapturesRealSolovay S x := by
  intro hcap
  let q : ℚ := (⌊x⌋ : ℚ)
  have hshift_mem : x - (q : ℝ) ∈ Set.Ico (0 : ℝ) 1 := by
    simp only [q, Rat.cast_intCast, Set.mem_Ico]
    exact ⟨sub_nonneg.mpr (Int.floor_le x), sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one x)⟩
  have hshift_rand : IsRealMartinLofRandom (x - (q : ℝ)) := by
    simpa [sub_eq_add_neg] using (isRealMartinLofRandom_add_rat_iff (x := x) (-q)).mpr hx
  obtain ⟨X, hXeq, hXrand⟩ :=
    (isRealMartinLofRandom_iff_exists_binarySeqToReal hshift_mem).mp hshift_rand
  let S' : ℕ → Set ℝ := fun k ↦ (· + (q : ℝ)) ⁻¹' S k
  have hS'_ce := isUniformCEOpenRealSeq_preimage_add_rat hS.1 q
  let T : ℕ → Set (ℕ → Bool) := fun k ↦ binarySeqToReal ⁻¹' S' k
  have hT_tsum : (∑' k : ℕ, fairCoinMeasure (T k)) ≠ ⊤ := by
    refine ne_top_of_le_ne_top hS.2 (tsum_le_tsum fun k ↦ ?_)
    dsimp only [T]
    rw [fairCoinMeasure_preimage_binarySeqToReal (hS'_ce.measurableSet k)]
    exact (MeasureTheory.measure_mono Set.inter_subset_left).trans_eq
      (MeasureTheory.measure_preimage_add_right _ _ _)
  have hT_cap : CapturesSolovay T X :=
    capturesSolovay_iff.mpr (hcap.mono fun k hk ↦ by
      have hEq : binarySeqToReal X + (q : ℝ) = x := by rw [hXeq]; ring
      simpa [T, S', hEq] using hk)
  exact isMartinLofRandom_iff_forall_solovay.mp hXrand T
    ⟨isUniformCEOpenSeq_preimage_binarySeqToReal hS'_ce, hT_tsum⟩ hT_cap

/-- **Real Solovay Characterization Theorem**: `x : ℝ` is real Martin-Löf random if and only if no
real Solovay test captures `x` infinitely often. -/
theorem isRealMartinLofRandom_iff_forall_realSolovay {x : ℝ} :
    IsRealMartinLofRandom x ↔
      ∀ S : ℕ → Set ℝ, IsRealSolovayTest S → ¬ CapturesRealSolovay S x := by
  refine ⟨fun hx _ hS ↦ hx.not_capturesRealSolovay hS, fun h ↦
    isRealMartinLofRandom_iff.mpr fun U hU hmem ↦ ?_⟩
  have hsum : (∑' k : ℕ, MeasureTheory.volume (U k)) ≤ 2 :=
    (tsum_le_tsum hU.measure_le).trans_eq tsum_two_inv_pow_eq_two
  exact h U ⟨hU.isUniformCEOpenRealSeq, ne_of_lt (hsum.trans_lt ENNReal.ofNat_lt_top)⟩
    (Filter.frequently_atTop.mpr fun N ↦ ⟨N, le_rfl, Set.mem_iInter.mp hmem N⟩)

/-- **Closed-interval Martin-Löf test helper**: if `L : ℕ → ℕ → List (ℚ × ℚ)` is computable and
each level union `⋃ n, ⋃ p ∈ L i n, [p.1, p.2]` has Lebesgue measure at most `2⁻¹ ^ (i + 1)`, then
every real Martin-Löf random number `x` avoids some level `i`. -/
theorem exists_not_mem_iUnion_Icc_of_isRealMartinLofRandom
    {L : ℕ → ℕ → List (ℚ × ℚ)} (hL : Computable₂ L)
    (hmeas : ∀ i : ℕ,
      MeasureTheory.volume (⋃ n : ℕ, ⋃ p ∈ L i n, Set.Icc (p.1 : ℝ) (p.2 : ℝ)) ≤
        (2 : ℝ≥0∞)⁻¹ ^ (i + 1))
    {x : ℝ} (hx : IsRealMartinLofRandom x) :
    ∃ i : ℕ, x ∉ ⋃ n : ℕ, ⋃ p ∈ L i n, Set.Icc (p.1 : ℝ) (p.2 : ℝ) := by
  by_contra hall; push Not at hall
  let δ : ℕ → ℕ → ℚ := fun i s ↦ (2⁻¹ : ℚ) ^ (i + s + 3)
  let U : ℕ → Set ℝ := fun i ↦
    ⋃ (s : ℕ) (p : ℚ × ℚ) (_ : (L i s.unpair.1)[s.unpair.2]? = some p),
      Set.Ioo ((p.1 - δ i s : ℚ) : ℝ) ((p.2 + δ i s : ℚ) : ℝ)
  -- Step 1: verify U is uniformly c.e. open via Cantor pairing over L i n
  have hU_ce : IsUniformCEOpenRealSeq U := by
    let getEntry : (ℕ × ℚ × ℚ) × ℕ → Option (ℚ × ℚ) :=
      fun q ↦ (L q.1.1 q.2.unpair.1)[q.2.unpair.2]?
    have hget : Computable getEntry :=
      Computable.list_getElem?.comp
        (hL.comp (Computable.fst.comp Computable.fst)
          (Computable.fst.comp (Computable.unpair.comp Computable.snd)))
        (Computable.snd.comp (Computable.unpair.comp Computable.snd))
    let δq : ((ℕ × ℚ × ℚ) × ℕ) × (ℚ × ℚ) → ℚ := fun r ↦ δ r.1.1.1 r.1.2
    have hδq : Computable δq :=
      computable_rat_pow.comp (Computable.const (2⁻¹ : ℚ))
        (Primrec.nat_add.to_comp.comp
          (Primrec.nat_add.to_comp.comp
            (Computable.fst.comp (Computable.fst.comp Computable.fst))
            (Computable.snd.comp Computable.fst))
          (Computable.const 3))
    have h1 : ComputablePred (fun r : ((ℕ × ℚ × ℚ) × ℕ) × (ℚ × ℚ) ↦
        r.1.1.2.1 = r.2.1 - δ r.1.1.1 r.1.2) :=
      computablePred_comp computable_rat_eq
        ((Computable.fst.comp (Computable.snd.comp (Computable.fst.comp Computable.fst))).pair
          (computable_rat_sub.comp (Computable.fst.comp Computable.snd) hδq))
    have h2 : ComputablePred (fun r : ((ℕ × ℚ × ℚ) × ℕ) × (ℚ × ℚ) ↦
        r.1.1.2.2 = r.2.2 + δ r.1.1.1 r.1.2) :=
      computablePred_comp computable_rat_eq
        ((Computable.snd.comp (Computable.snd.comp (Computable.fst.comp Computable.fst))).pair
          (computable_rat_add.comp (Computable.snd.comp Computable.snd) hδq))
    have hQ := ComputablePred.exists_eq_some_and
      (q := fun q p ↦ q.1.2.1 = p.1 - δ q.1.1 q.2 ∧ q.1.2.2 = p.2 + δ q.1.1 q.2) hget (h1.and h2)
    have hR_re := ComputablePred.rePred_exists
      (p := fun ab s ↦ ∃ p : ℚ × ℚ, getEntry (ab, s) = some p ∧
        ab.2.1 = p.1 - δ ab.1 s ∧ ab.2.2 = p.2 + δ ab.1 s) hQ
    refine isUniformCEOpenRealSeq_iff.mpr ⟨_, hR_re, fun i ↦ ?_⟩
    ext y; simp only [U, getEntry, Set.mem_iUnion, exists_prop]
    exact ⟨fun ⟨s, p, hp, hy⟩ ↦ ⟨(p.1 - δ i s, p.2 + δ i s), ⟨s, p, hp, rfl, rfl⟩, hy⟩,
      fun ⟨ab, ⟨s, p, hp, ha, hb⟩, hy⟩ ↦ ⟨s, p, hp, by simpa [ha, hb] using hy⟩⟩
  -- Step 2: bound volume (U i) ≤ 2⁻¹ ^ i by splitting off thickening wings E s
  have hU_meas : ∀ i : ℕ, MeasureTheory.volume (U i) ≤ (2 : ℝ≥0∞)⁻¹ ^ i := by
    intro i
    let C : Set ℝ := ⋃ n : ℕ, ⋃ p ∈ L i n, Set.Icc (p.1 : ℝ) (p.2 : ℝ)
    let E : ℕ → Set ℝ := fun s ↦
      match (L i s.unpair.1)[s.unpair.2]? with
      | none => ∅
      | some p =>
        Set.Ioo ((p.1 - δ i s : ℚ) : ℝ) (p.1 : ℝ) ∪
          Set.Ioo (p.2 : ℝ) ((p.2 + δ i s : ℚ) : ℝ)
    have hsub : U i ⊆ C ∪ ⋃ s : ℕ, E s := by
      intro y hy
      rcases Set.mem_iUnion.mp hy with ⟨s, hy⟩
      rcases Set.mem_iUnion₂.mp hy with ⟨p, hp, hya, hyb⟩
      by_cases hyC : y ∈ Set.Icc (p.1 : ℝ) (p.2 : ℝ)
      · exact Or.inl (Set.mem_iUnion.mpr
          ⟨s.unpair.1, Set.mem_iUnion₂.mpr ⟨p, List.mem_of_getElem? hp, hyC⟩⟩)
      · refine Or.inr (Set.mem_iUnion.mpr ⟨s, ?_⟩); dsimp only [E]; rw [hp]
        rcases lt_or_ge y (p.1 : ℝ) with h1 | h1
        · exact Or.inl ⟨hya, h1⟩
        · exact Or.inr ⟨by by_contra hle; exact hyC ⟨h1, not_lt.mp hle⟩, hyb⟩
    have hE_le : ∀ s : ℕ, MeasureTheory.volume (E s) ≤ (2 : ℝ≥0∞)⁻¹ ^ (i + s + 2) := by
      intro s; dsimp only [E]
      cases (L i s.unpair.1)[s.unpair.2]? with
      | none => simp
      | some p =>
        have hδs : (δ i s : ℝ) = (2 : ℝ)⁻¹ ^ (i + s + 3) := by simp only [δ]; push_cast; rfl
        refine (MeasureTheory.measure_union_le _ _).trans_eq ?_
        rw [Real.volume_Ioo, Real.volume_Ioo]; push_cast
        have h1 : (p.1 : ℝ) - ((p.1 : ℝ) - (δ i s : ℝ)) = (2 : ℝ)⁻¹ ^ (i + s + 3) := by
          rw [← hδs]; ring
        have h2 : (p.2 : ℝ) + (δ i s : ℝ) - (p.2 : ℝ) = (2 : ℝ)⁻¹ ^ (i + s + 3) := by
          rw [← hδs]; ring
        rw [h1, h2, ofReal_two_inv_pow, ← two_mul, two_mul_two_inv_pow_succ]
    have hsumE : (∑' s : ℕ, MeasureTheory.volume (E s)) ≤ (2 : ℝ≥0∞)⁻¹ ^ (i + 1) := by
      calc (∑' s : ℕ, MeasureTheory.volume (E s))
          ≤ ∑' s : ℕ, (2 : ℝ≥0∞)⁻¹ ^ (i + s + 2) := tsum_le_tsum hE_le
        _ = (2 : ℝ≥0∞)⁻¹ ^ (i + 2) * ∑' s : ℕ, (2 : ℝ≥0∞)⁻¹ ^ s := by
            rw [← ENNReal.tsum_mul_left]; congr 1; ext s; rw [← pow_add]; congr 1; omega
        _ = (2 : ℝ≥0∞)⁻¹ ^ (i + 1) := by
            rw [tsum_two_inv_pow_eq_two, mul_comm]; exact two_mul_two_inv_pow_succ (i + 1)
    calc MeasureTheory.volume (U i)
        ≤ MeasureTheory.volume C + MeasureTheory.volume (⋃ s : ℕ, E s) :=
          (MeasureTheory.measure_mono hsub).trans (MeasureTheory.measure_union_le _ _)
      _ ≤ (2 : ℝ≥0∞)⁻¹ ^ (i + 1) + ∑' s : ℕ, MeasureTheory.volume (E s) :=
          add_le_add (hmeas i) (MeasureTheory.measure_iUnion_le E)
      _ ≤ (2 : ℝ≥0∞)⁻¹ ^ (i + 1) + (2 : ℝ≥0∞)⁻¹ ^ (i + 1) := add_le_add le_rfl hsumE
      _ = (2 : ℝ≥0∞)⁻¹ ^ i := by rw [← two_mul]; exact two_mul_two_inv_pow_succ i
  -- Step 3: deduce x ∈ ⋂ i, U i, contradicting real Martin-Löf randomness of x
  have hmemU : x ∈ ⋂ i : ℕ, U i := Set.mem_iInter.mpr fun i ↦ by
    rcases Set.mem_iUnion.mp (hall i) with ⟨n, hn⟩
    rcases Set.mem_iUnion₂.mp hn with ⟨p, hp, hxp⟩
    obtain ⟨k, hk, hget⟩ := List.getElem_of_mem hp
    have hpos : (0 : ℝ) < (δ i (Nat.pair n k) : ℝ) := by simp only [δ]; push_cast; positivity
    exact Set.mem_iUnion.mpr ⟨Nat.pair n k, Set.mem_iUnion₂.mpr
      ⟨p, by rw [Nat.unpair_pair]; exact List.getElem?_eq_some_iff.mpr ⟨hk, hget⟩,
        by push_cast; linarith [hxp.1], by push_cast; linarith [hxp.2]⟩⟩
  exact isRealMartinLofRandom_iff.mp hx U (isRealMartinLofTest_iff.mpr ⟨hU_ce, hU_meas⟩) hmemU

/-- **Closed-interval Solovay test helper**: if `f : ℕ → ℚ × ℚ` is computable and
`(∑' k, MeasureTheory.volume (Set.Icc (f k).1 (f k).2)) ≠ ⊤`, then no real Martin-Löf random number
`x` belongs to `Set.Icc (f k).1 (f k).2` for infinitely many `k`. -/
theorem not_frequently_mem_Icc_of_isRealMartinLofRandom
    {f : ℕ → ℚ × ℚ} (hf : Computable f)
    (hsum : (∑' k : ℕ, MeasureTheory.volume (Set.Icc ((f k).1 : ℝ) ((f k).2 : ℝ))) ≠ ⊤)
    {x : ℝ} (hx : IsRealMartinLofRandom x) :
    ¬ (∃ᶠ k in Filter.atTop, x ∈ Set.Icc ((f k).1 : ℝ) ((f k).2 : ℝ)) := by
  intro hfreq
  let δ : ℕ → ℚ := fun k ↦ (2⁻¹ : ℚ) ^ (k + 2)
  let a : ℕ → ℚ := fun k ↦ (f k).1 - δ k
  let b : ℕ → ℚ := fun k ↦ (f k).2 + δ k
  let S : ℕ → Set ℝ := fun k ↦ Set.Ioo (a k : ℝ) (b k : ℝ)
  have hδ : Computable δ :=
    computable_rat_pow.comp (Computable.const (2⁻¹ : ℚ))
      (Primrec.nat_add.to_comp.comp Computable.id (Computable.const 2))
  have hS_ce := isUniformCEOpenRealSeq_of_computable_endpoints
    (computable_rat_sub.comp (Computable.fst.comp hf) hδ)
    (computable_rat_add.comp (Computable.snd.comp hf) hδ)
  have hS_le : ∀ k : ℕ,
      MeasureTheory.volume (S k) ≤
        MeasureTheory.volume (Set.Icc ((f k).1 : ℝ) ((f k).2 : ℝ)) + (2 : ℝ≥0∞)⁻¹ ^ (k + 1) := by
    intro k; rw [Real.volume_Ioo, Real.volume_Icc]
    have hsub : (b k : ℝ) - (a k : ℝ) = ((f k).2 : ℝ) - ((f k).1 : ℝ) + 2 * (δ k : ℝ) := by
      simp only [a, b]; push_cast; ring
    have h2δ : ENNReal.ofReal (2 * (δ k : ℝ)) = (2 : ℝ≥0∞)⁻¹ ^ (k + 1) := by
      simp only [δ]; push_cast
      rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat, ofReal_two_inv_pow]
      exact two_mul_two_inv_pow_succ (k + 1)
    rw [hsub]; exact ENNReal.ofReal_add_le.trans_eq (by rw [h2δ])
  have hS_tsum : (∑' k : ℕ, MeasureTheory.volume (S k)) ≠ ⊤ := by
    have htail : (∑' k : ℕ, (2 : ℝ≥0∞)⁻¹ ^ (k + 1)) = 1 := by
      have h : (∑' k : ℕ, (2 : ℝ≥0∞)⁻¹ ^ (k + 1)) =
          (2 : ℝ≥0∞)⁻¹ * ∑' k : ℕ, (2 : ℝ≥0∞)⁻¹ ^ k := by
        rw [← ENNReal.tsum_mul_left]; congr 1; ext k; rw [pow_succ']
      rw [h, tsum_two_inv_pow_eq_two, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top]
    refine ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hsum, ENNReal.one_ne_top⟩) ?_
    exact (tsum_le_tsum hS_le).trans_eq (by rw [tsum_add, htail])
  have hcap : CapturesRealSolovay S x :=
    capturesRealSolovay_iff.mpr (hfreq.mono fun k hk ↦ by
      have hpos : (0 : ℝ) < (δ k : ℝ) := by simp only [δ]; push_cast; positivity
      simp only [S, a, b, Set.mem_Ioo]; push_cast; exact ⟨by linarith [hk.1], by linarith [hk.2]⟩)
  exact hx.not_capturesRealSolovay ⟨hS_ce, hS_tsum⟩ hcap

/-- Non-vacuity witness: there exists a real Martin-Löf random number in `Set.Ioo (0 : ℝ) 1`. -/
theorem exists_isRealMartinLofRandom_Ioo :
    ∃ x ∈ Set.Ioo (0 : ℝ) 1, IsRealMartinLofRandom x := by
  obtain ⟨X, hX⟩ := exists_isMartinLofRandom
  have hrand := isRealMartinLofRandom_binarySeqToReal_iff.mpr hX
  have hirr := hrand.irrational
  exact ⟨binarySeqToReal X,
    ⟨lt_of_le_of_ne (binarySeqToReal_nonneg X) fun h0 ↦ hirr ⟨0, by simpa using h0⟩,
     lt_of_le_of_ne (binarySeqToReal_le_one X) fun h1 ↦ hirr ⟨1, by simpa using h1.symm⟩⟩, hrand⟩

/-- Non-tautology witness: there exists a real number in `Set.Ioo (0 : ℝ) 1` that is not real
Martin-Löf random. -/
theorem exists_not_isRealMartinLofRandom_Ioo :
    ∃ x ∈ Set.Ioo (0 : ℝ) 1, ¬ IsRealMartinLofRandom x :=
  ⟨((2⁻¹ : ℚ) : ℝ), ⟨by norm_num, by norm_num⟩, not_isRealMartinLofRandom_rat (2⁻¹ : ℚ)⟩

end RealMartinLofRandomness

end Computability

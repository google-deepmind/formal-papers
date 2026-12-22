/-
Copyright (c) 2026 The FormalPapers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Data.Rat.Defs
public import Mathlib.Order.Partition.Finpartition
public import PaperLib.Computability.Complexity.ExactThreeCover.Defs
public import PaperLib.Computability.Complexity.KarpReduction.Basic
public import PaperLib.Computability.Complexity.PolynomialTime.BinaryNatList
public import PaperLib.Computability.Complexity.PolynomialTime.CslibBridge
public import PaperLib.Computability.Complexity.PolynomialTime.ExtendedGCD

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.List.GetD
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import PaperLib.Computability.Complexity.BinaryArith.Basic
import PaperLib.Computability.Complexity.BinaryArith.PolyTime
import PaperLib.Computability.Complexity.CookLevin.Reduction
import PaperLib.Computability.Complexity.ExactThreeCover.PolyTime
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.BinaryDivision
import PaperLib.Computability.Complexity.PolynomialTime.Combinators
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import PaperLib.Computability.Complexity.PolynomialTime.SignedBinaryArithmetic

/-!
# NP-Completeness of Discrete Metric `k`-Median

This module establishes NP-completeness (under standard Lean axioms) on multi-stack Turing machines
(`Turing.FinTM2`) for **Discrete Metric `k`-Median (`MetricKMedian`)**: deciding whether an
`n`-point rational metric space admits a `k`-partition of discrete `k`-median cost at most `bound`.
NP-hardness is proved via a polynomial-time many-one reduction from canonical Exact Cover by 3-Sets
(`Computability.exactThreeCoverLanguage`) over `{0, 1, 2}` graph metrics.

## Main definitions

- `PaperLib.Computability.Complexity.MetricKMedianInstance`,
  `PaperLib.Computability.Complexity.distEntry`,
  `PaperLib.Computability.Complexity.IsMetricMatrix`,
  `PaperLib.Computability.Complexity.isMetricMatrixBool`,
  `PaperLib.Computability.Complexity.MetricKMedian`: discrete metric `k`-median decision problem.

## Main results

- `PaperLib.Computability.Complexity.isMetricMatrixBool_eq_true_iff`,
  `PaperLib.Computability.Complexity.computableInPolyTime_isMetricMatrixBool`.
- `PaperLib.Computability.Complexity.MetricKMedian.mem_NP`,
  `PaperLib.Computability.Complexity.MetricKMedian.fromThreeExactCover_mem_iff`,
  `PaperLib.Computability.Complexity.polyTimeReducible_ThreeExactCover_MetricKMedian`,
  `PaperLib.Computability.Complexity.MetricKMedian_npHard`,
  `PaperLib.Computability.Complexity.MetricKMedian_npComplete`.

## References

- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of
  NP-Completeness*, W. H. Freeman, San Francisco, 1979, ISBN 978-0-7167-1045-5.
- O. Kariv and S. L. Hakimi, *An algorithmic approach to network location problems. II: The
  p-medians*, SIAM J. Appl. Math. **37** (1979), no. 3, 539–560, doi:10.1137/0137041.
-/

public section

namespace PaperLib.Computability.Complexity

open Finset _root_.Computability PaperLib.Computability PaperLib.Computability.PolyCombinators

/-! ### 1. Exposed Rational Encodings and Polynomial-Time Rational Arithmetic -/

/-- Canonical 2-element zigzag serialization `[intToNatCode q.num, q.den]` of `q : ℚ`. -/
@[expose] def ratToNats (q : ℚ) : List ℕ := [intToNatCode q.num, q.den]
/-- Exposed binary encoding of `ℚ`. -/
@[expose] def encRat : ℚ ↪ List Bool where
  toFun q := encodeBinaryNatList (ratToNats q)
  inj' a b h := by
    have hl := encodeBinaryNatList_injective h
    simp only [ratToNats, List.cons.injEq, and_true] at hl
    exact Rat.ext (by simpa [natCodeToInt_intToNatCode] using congrArg natCodeToInt hl.1) hl.2
/-- Exposed binary encoding of `List ℚ`. -/
@[expose] def encRatList : List ℚ ↪ List Bool where
  toFun qs := encodeBinaryNatList (qs.flatMap ratToNats)
  inj' xs ys h := by
    have hinj : ∀ l₁ l₂ : List ℚ, l₁.flatMap ratToNats = l₂.flatMap ratToNats → l₁ = l₂ := by
      intro l₁; induction l₁ with
      | nil => intro l₂ h'; cases l₂ with | nil => rfl | cons _ _ => simp [ratToNats] at h'
      | cons a as ih =>
        intro l₂ h'; cases l₂ with
        | nil => simp [ratToNats] at h'
        | cons b bs =>
          simp only [List.flatMap_cons, ratToNats, List.cons_append, List.nil_append,
            List.cons.injEq] at h'
          exact congrArg₂ List.cons (Rat.ext
            (by simpa [natCodeToInt_intToNatCode] using congrArg natCodeToInt h'.1) h'.2.1)
            (ih bs h'.2.2)
    exact hinj xs ys (encodeBinaryNatList_injective h)
/-- Exposed binary encoding of a rational matrix `List (List ℚ)` as a framed list of rows. -/
@[expose] def encRatMat : List (List ℚ) ↪ List Bool := encList encRatList

private def ratAddRaw (p q : List ℕ) : List ℕ :=
  let aN := natCodeToInt (p.getD 0 0); let aD := p.getD 1 0
  let bN := natCodeToInt (q.getD 0 0); let bD := q.getD 1 0
  let rawN := aN * (bD : ℤ) + bN * (aD : ℤ); let rawD := aD * bD
  let g := extGcdG rawN.natAbs rawD
  [intToNatCode (rawN / (g : ℤ)), rawD / g]

private theorem ratAddRaw_spec (a b : ℚ) :
    ratAddRaw (ratToNats a) (ratToNats b) = ratToNats (a + b) ∧
    (a + b).num.natAbs ≤ a.num.natAbs * b.den + b.num.natAbs * a.den ∧
    (a + b).den ≤ a.den * b.den := by
  unfold ratAddRaw ratToNats
  simp only [List.getD_cons_zero, List.getD_cons_succ, natCodeToInt_intToNatCode]
  set rawN : ℤ := a.num * (b.den : ℤ) + b.num * (a.den : ℤ)
  set rawD : ℕ := a.den * b.den
  set g : ℕ := extGcdG rawN.natAbs rawD
  have hg : g = Nat.gcd rawN.natAbs rawD := extGcdG_eq_gcd rawN.natAbs rawD
  have hrawD_pos : 0 < rawD := Nat.mul_pos a.den_pos b.den_pos
  have hg_pos : 0 < g := hg ▸ Nat.gcd_pos_of_pos_right _ hrawD_pos
  have hgdvdN : (g : ℤ) ∣ rawN := hg ▸ Int.natCast_dvd.mpr (Nat.gcd_dvd_left rawN.natAbs rawD)
  have hgdvdD : g ∣ rawD := hg ▸ Nat.gcd_dvd_right rawN.natAbs rawD
  have hnumAbs : (rawN / (g : ℤ)).natAbs = rawN.natAbs / g := by
    obtain ⟨k, hk⟩ := hgdvdN
    rw [hk, Int.mul_ediv_cancel_left _ (by omega : (g : ℤ) ≠ 0), Int.natAbs_mul,
      Int.natAbs_natCast, Nat.mul_div_cancel_left _ hg_pos]
  have hcop : Nat.Coprime (rawN / (g : ℤ)).natAbs (rawD / g) := by
    rw [hnumAbs, hg]; exact Nat.coprime_div_gcd_div_gcd (hg ▸ hg_pos)
  have hden_ne : rawD / g ≠ 0 := (Nat.div_pos (Nat.le_of_dvd hrawD_pos hgdvdD) hg_pos).ne'
  let q' : ℚ := ⟨rawN / (g : ℤ), rawD / g, hden_ne, hcop⟩
  have hq' : a + b = q' := by
    have hqN : ((q'.num : ℚ)) * (g : ℚ) = (rawN : ℚ) := by exact_mod_cast Int.ediv_mul_cancel hgdvdN
    have hqD : ((q'.den : ℚ)) * (g : ℚ) = (rawD : ℚ) := by exact_mod_cast Nat.div_mul_cancel hgdvdD
    have ha : (a.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr a.den_nz
    have hb : (b.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr b.den_nz
    have hqd : (q'.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q'.den_nz
    rw [← Rat.num_div_den a, ← Rat.num_div_den b, ← Rat.num_div_den q',
      div_add_div _ _ ha hb, div_eq_div_iff (mul_ne_zero ha hb) hqd]
    rw [show (a.num : ℚ) * (b.den : ℚ) + (a.den : ℚ) * (b.num : ℚ) = (rawN : ℚ) by
        simp only [rawN]; push_cast; ring,
      show (a.den : ℚ) * (b.den : ℚ) = (rawD : ℚ) by simp only [rawD]; push_cast; ring,
      ← hqN, ← hqD]; ring
  rw [hq']
  refine ⟨rfl, ?_, Nat.div_le_self _ _⟩
  calc q'.num.natAbs = rawN.natAbs / g := hnumAbs
    _ ≤ rawN.natAbs := Nat.div_le_self _ _
    _ ≤ (a.num * (b.den : ℤ)).natAbs + (b.num * (a.den : ℤ)).natAbs := Int.natAbs_add_le _ _
    _ = a.num.natAbs * b.den + b.num.natAbs * a.den := by simp [Int.natAbs_mul]

private theorem computableInPolyTime_ratAddRaw :
    ComputableInPolyTime (encodeProdList encodeBinaryNatList encodeBinaryNatList)
      encodeBinaryNatList (fun p ↦ ratAddRaw p.1 p.2) := by
  let E := encodeProdList encodeBinaryNatList encodeBinaryNatList
  have haN := (((pfst : ComputableInPolyTime E _ _).prodMk (pconst 0)).comp
    computableInPolyTime_getD_binNatList).comp computableInPolyTime_natCodeToInt
  have haD := ((pfst : ComputableInPolyTime E _ _).prodMk (pconst 1)).comp
    computableInPolyTime_getD_binNatList
  have hbN := (((psnd : ComputableInPolyTime E _ _).prodMk (pconst 0)).comp
    computableInPolyTime_getD_binNatList).comp computableInPolyTime_natCodeToInt
  have hbD := ((psnd : ComputableInPolyTime E _ _).prodMk (pconst 1)).comp
    computableInPolyTime_getD_binNatList
  have hrawN := (((haN.prodMk (hbD.comp computableInPolyTime_natCast_int)).comp
    computableInPolyTime_mul_int).prodMk ((hbN.prodMk
    (haD.comp computableInPolyTime_natCast_int)).comp computableInPolyTime_mul_int)).comp
    computableInPolyTime_add_int
  have hrawD := (haD.prodMk hbD).comp computableInPolyTime_mul_nat_binary
  have hg := ((hrawN.comp computableInPolyTime_natAbs_int).prodMk hrawD).comp
    computableInPolyTime_extGcdG
  exact ((((hrawN.prodMk (hg.comp computableInPolyTime_natCast_int)).comp
    computableInPolyTime_ediv_int).comp computableInPolyTime_intToNatCode).prodMk
    (((hrawD.prodMk hg).comp computableInPolyTime_div_nat_binary).comp
      computableInPolyTime_singleton_binNatList)).comp computableInPolyTime_cons_binNatList

private theorem computableInPolyTime_ratToNats {α αΓ : Type} {ea : α → List αΓ} {f : α → ℚ}
    (hf : ComputableInPolyTime ea encRat f) :
    ComputableInPolyTime ea encodeBinaryNatList (fun x ↦ ratToNats (f x)) :=
  hf.comp (computableInPolyTime_reencode_along (computableInPolyTime_id encodeBinaryNatList)
    ratToNats (fun _ ↦ rfl) (fun _ ↦ rfl))

private theorem computableInPolyTime_rat_add {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℚ}
    (hf : ComputableInPolyTime ea encRat f) (hg : ComputableInPolyTime ea encRat g) :
    ComputableInPolyTime ea encRat (fun x ↦ f x + g x) :=
  computableInPolyTime_of_raw
    ((((computableInPolyTime_ratToNats hf).prodMk (computableInPolyTime_ratToNats hg)).comp
      computableInPolyTime_ratAddRaw).comp computableInPolyTime_encodeBinaryNatList_raw)
    fun x ↦ congrArg encodeBinaryNatList (ratAddRaw_spec (f x) (g x)).1

private theorem computableInPolyTime_rat_le {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {f g : α → ℚ} (hf : ComputableInPolyTime ea encRat f) (hg : ComputableInPolyTime ea encRat g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x ≤ g x)) := by
  have hf' := computableInPolyTime_ratToNats hf; have hg' := computableInPolyTime_ratToNats hg
  have haN := ((hf'.prodMk (pconst 0)).comp computableInPolyTime_getD_binNatList).comp
    computableInPolyTime_natCodeToInt
  have haD := ((hf'.prodMk (pconst 1)).comp computableInPolyTime_getD_binNatList).comp
    computableInPolyTime_natCast_int
  have hbN := ((hg'.prodMk (pconst 0)).comp computableInPolyTime_getD_binNatList).comp
    computableInPolyTime_natCodeToInt
  have hbD := ((hg'.prodMk (pconst 1)).comp computableInPolyTime_getD_binNatList).comp
    computableInPolyTime_natCast_int
  exact ((((haN.prodMk hbD).comp computableInPolyTime_mul_int).prodMk
    ((hbN.prodMk haD).comp computableInPolyTime_mul_int)).comp computableInPolyTime_le_int).of_eq
    fun x ↦ by
      simp only [Function.comp_apply, ratToNats, List.getD_cons_zero, List.getD_cons_succ,
        natCodeToInt_intToNatCode]
      apply Bool.eq_iff_iff.mpr
      rw [decide_eq_true_eq, decide_eq_true_eq]
      conv_rhs =>
        rw [← Rat.num_div_den (f x), ← Rat.num_div_den (g x),
          div_le_div_iff₀ (Nat.cast_pos.mpr (f x).den_pos) (Nat.cast_pos.mpr (g x).den_pos)]
      exact_mod_cast Iff.rfl

private theorem computableInPolyTime_rat_eq {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {f g : α → ℚ} (hf : ComputableInPolyTime ea encRat f) (hg : ComputableInPolyTime ea encRat g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x = g x)) :=
  ((computableInPolyTime_rat_le hf hg).and (computableInPolyTime_rat_le hg hf)).of_eq fun x ↦ by
    apply Bool.eq_iff_iff.mpr
    rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq, decide_eq_true_eq,
      ← le_antisymm_iff]

private theorem length_encodeBinaryNat_le_of_mem {d : ℕ} {ds : List ℕ} (hd : d ∈ ds) :
    (encodeBinaryNat d).length ≤ (encodeBinaryNatList ds).length := by
  induction ds with
  | nil => cases hd
  | cons x xs ih =>
    rw [encodeBinaryNatList_cons, List.length_append, List.length_append]
    rcases List.mem_cons.mp hd with rfl | hmem
    · have hfm : ∀ bs : List Bool, (bs.flatMap fun b ↦ [true, b]).length = 2 * bs.length := fun bs ↦
        by induction bs with | nil => rfl | cons _ _ h => simp; omega
      rw [hfm]; omega
    · have := ih hmem; omega

private theorem length_encodeBinaryNatList_le_of_lt (ds : List ℕ) (B : ℕ)
    (h : ∀ v ∈ ds, v < 2 ^ B) : (encodeBinaryNatList ds).length ≤ ds.length * (2 * B + 2) := by
  have hfm : ∀ bs : List Bool, (bs.flatMap fun b ↦ [true, b]).length = 2 * bs.length := fun bs ↦ by
    induction bs with | nil => rfl | cons _ _ ih => simp; omega
  induction ds with
  | nil => simp
  | cons d ds ih =>
    rw [encodeBinaryNatList_cons, List.length_append, List.length_append, hfm, List.length_cons,
      Nat.add_one_mul]
    have h1 := length_encodeBinaryNat_le_of_lt_two_pow d B (h d List.mem_cons_self)
    have h2 := ih fun v hv ↦ h v (List.mem_cons_of_mem _ hv)
    simp only [List.length_cons, List.length_nil]; nlinarith

private theorem flatMap_ratToNats_getD (qs : List ℚ) (i : ℕ) (hi : i < qs.length) :
    (qs.flatMap ratToNats).getD (2 * i) 0 = intToNatCode (qs[i]'hi).num ∧
    (qs.flatMap ratToNats).getD (2 * i + 1) 0 = (qs[i]'hi).den := by
  induction qs generalizing i with
  | nil => simp at hi
  | cons q rest ih =>
    cases i with
    | zero => exact ⟨rfl, rfl⟩
    | succ i' =>
      have h1 : 2 * (i' + 1) = 2 * i' + 2 := by omega
      have h2 : 2 * i' + 2 + 1 = (2 * i' + 1) + 2 := by omega
      rw [h1, h2]; exact ih i' (by simp at hi; omega)

private def ratSumStep (p : (List ℚ × ℕ) × List ℕ) : List ℕ :=
  let L := p.1.1.flatMap ratToNats
  ratAddRaw p.2 [L.getD (2 * p.1.2) 0, L.getD (2 * p.1.2 + 1) 0]

private theorem iterNatList_ratSumStep_eq (qs : List ℚ) (k : ℕ) (hk : k ≤ qs.length) :
    iterNatList ratSumStep (fun _ ↦ [0, 1]) qs k = ratToNats ((qs.take k).foldl (· + ·) 0) := by
  induction k with
  | zero => simp [ratToNats]
  | succ k ih =>
    have hk' : k < qs.length := by omega
    rw [iterNatList_succ, ih (by omega), List.take_succ_eq_append_getElem hk', List.foldl_append,
      List.foldl_cons, List.foldl_nil]
    unfold ratSumStep; dsimp only
    rw [(flatMap_ratToNats_getD qs k hk').1, (flatMap_ratToNats_getD qs k hk').2]
    exact (ratAddRaw_spec _ _).1

private theorem computableInPolyTime_ratSum :
    ComputableInPolyTime encRatList encRat (fun l : List ℚ ↦ l.sum) := by
  have hL : ComputableInPolyTime encRatList encodeBinaryNatList
      (fun l : List ℚ ↦ l.flatMap ratToNats) :=
    computableInPolyTime_reencode_along (computableInPolyTime_id encodeBinaryNatList)
      (fun l : List ℚ ↦ l.flatMap ratToNats) (fun _ ↦ rfl) (fun _ ↦ rfl)
  have hlen : ComputableInPolyTime encRatList unaryUnit List.length :=
    (pdiv (hL.comp computableInPolyTime_length_binNatList) (pconst 2)).of_eq fun l ↦ by
      dsimp only [Function.comp_apply]
      rw [length_flatMap_const (f := ratToNats) (m := 2) (fun _ ↦ rfl)]; omega
  have hstep : ComputableInPolyTime
      (encodeProdList (encodeProdList encRatList unaryUnit) encodeBinaryNatList)
      encodeBinaryNatList ratSumStep := by
    let E := encodeProdList (encodeProdList encRatList unaryUnit) encodeBinaryNatList
    have hl : ComputableInPolyTime E encodeBinaryNatList (fun p ↦ p.1.1.flatMap ratToNats) :=
      (pfst.comp pfst).comp hL
    have hk : ComputableInPolyTime E unaryUnit (fun p ↦ p.1.2) := pfst.comp psnd
    have he0 := (hl.prodMk (pmul (pconst 2) hk)).comp computableInPolyTime_getD_binNatList
    have he1 := (hl.prodMk (padd (pmul (pconst 2) hk) (pconst 1))).comp
      computableInPolyTime_getD_binNatList
    have hq := (he0.prodMk (he1.comp computableInPolyTime_singleton_binNatList)).comp
      computableInPolyTime_cons_binNatList
    exact (psnd.prodMk hq).comp computableInPolyTime_ratAddRaw
  have hiter := computableInPolyTime_iterate_natList hlen (pconst [0, 1]) hstep
    (Polynomial.C 4 * (Polynomial.X * (Polynomial.X + Polynomial.C 2) + Polynomial.C 4))
    fun l i hi ↦ by
      rw [iterNatList_ratSumStep_eq l i hi]
      set M := (encRatList l).length
      have hM_elem : ∀ q ∈ l.take i, q.num.natAbs < 2 ^ M ∧ q.den < 2 ^ M := by
        intro q hq; have hql := List.mem_of_mem_take hq
        have h1 : intToNatCode q.num < 2 ^ M := (lt_two_pow_length_encodeBinaryNat _).trans_le
          (Nat.pow_le_pow_right (by omega) (length_encodeBinaryNat_le_of_mem
            (List.mem_flatMap.mpr ⟨q, hql, by simp [ratToNats]⟩)))
        have h2 : q.den < 2 ^ M := (lt_two_pow_length_encodeBinaryNat _).trans_le
          (Nat.pow_le_pow_right (by omega) (length_encodeBinaryNat_le_of_mem
            (List.mem_flatMap.mpr ⟨q, hql, by simp [ratToNats]⟩)))
        have hna : q.num.natAbs ≤ intToNatCode q.num := by
          simpa [natCodeToInt_intToNatCode] using natAbs_natCodeToInt_le (intToNatCode q.num)
        exact ⟨hna.trans_lt h1, h2⟩
      have hrev : ∀ (t : List ℚ) (acc : ℚ) (k : ℕ),
          (∀ q ∈ t, q.num.natAbs < 2 ^ M ∧ q.den < 2 ^ M) →
          acc.num.natAbs ≤ k * 2 ^ (M * (k + 1)) → acc.den ≤ 2 ^ (M * k) →
          (t.foldl (· + ·) acc).num.natAbs ≤ (k + t.length) * 2 ^ (M * (k + t.length + 1)) ∧
            (t.foldl (· + ·) acc).den ≤ 2 ^ (M * (k + t.length)) := by
        intro t; induction t with
        | nil => intro acc k _ hnum hden; simpa using ⟨hnum, hden⟩
        | cons q qs ih =>
          intro acc k hqs hnum hden
          have hq := hqs q List.mem_cons_self; have hadd := (ratAddRaw_spec acc q).2
          have hden' : (acc + q).den ≤ 2 ^ (M * (k + 1)) :=
            (hadd.2.trans (Nat.mul_le_mul hden hq.2.le)).trans_eq (by rw [← pow_add]; ring_nf)
          have hnum' : (acc + q).num.natAbs ≤ (k + 1) * 2 ^ (M * (k + 1 + 1)) := by
            have hp1 : 2 ^ (M * (k + 1)) * 2 ^ M = 2 ^ (M * (k + 2)) := by rw [← pow_add]; ring_nf
            have hp2 : 2 ^ M * 2 ^ (M * k) ≤ 2 ^ (M * (k + 2)) := by
              rw [← pow_add]; exact Nat.pow_le_pow_right (by omega) (by nlinarith)
            calc (acc + q).num.natAbs ≤ acc.num.natAbs * q.den + q.num.natAbs * acc.den := hadd.1
              _ ≤ (k * 2 ^ (M * (k + 1))) * 2 ^ M + 2 ^ M * 2 ^ (M * k) :=
                Nat.add_le_add (Nat.mul_le_mul hnum hq.2.le) (Nat.mul_le_mul hq.1.le hden)
              _ = k * (2 ^ (M * (k + 1)) * 2 ^ M) + 2 ^ M * 2 ^ (M * k) := by ring
              _ ≤ k * 2 ^ (M * (k + 2)) + 2 ^ (M * (k + 2)) := by
                rw [hp1]; exact Nat.add_le_add_left hp2 _
              _ = (k + 1) * 2 ^ (M * (k + 1 + 1)) := by ring
          simpa only [List.foldl_cons, List.length_cons, Nat.add_assoc, Nat.add_comm 1] using
            ih (acc + q) (k + 1) (fun x hx ↦ hqs x (List.mem_cons_of_mem _ hx)) hnum' hden'
      have htake : ((l.take i).foldl (· + ·) 0).num.natAbs ≤
          (l.take i).length * 2 ^ (M * ((l.take i).length + 1)) ∧
          ((l.take i).foldl (· + ·) 0).den ≤ 2 ^ (M * (l.take i).length) := by
        simpa using hrev (l.take i) 0 0 hM_elem (by simp) (by simp)
      have hlen_le : (l.take i).length ≤ M := by
        have h1 : ∀ ds : List ℕ, ds.length ≤ (encodeBinaryNatList ds).length := fun ds ↦ by
          induction ds with
          | nil => simp
          | cons _ _ ih => rw [encodeBinaryNatList_cons]; simp; omega
        have h2 := h1 (l.flatMap ratToNats)
        rw [length_flatMap_const (f := ratToNats) (m := 2) (fun _ ↦ rfl)] at h2
        have hlM : l.length ≤ M := by
          change l.length ≤ (encodeBinaryNatList (l.flatMap ratToNats)).length; omega
        rw [List.length_take]; exact (Nat.min_le_right _ _).trans hlM
      have h1 : (l.take i).length ≤ 2 ^ M := Nat.lt_two_pow_self.le.trans
        (Nat.pow_le_pow_right (by omega) hlen_le)
      have h2 : (l.take i).length * 2 ^ (M * ((l.take i).length + 1)) ≤ 2 ^ (M * (M + 2)) :=
        (Nat.mul_le_mul h1 (Nat.pow_le_pow_right (by omega)
          (show M * ((l.take i).length + 1) ≤ M * (M + 1) by nlinarith))).trans_eq
          (by rw [← pow_add]; ring_nf)
      have hB : ∀ v ∈ ratToNats ((l.take i).foldl (· + ·) 0), v < 2 ^ (M * (M + 2) + 3) := by
        intro v hv
        have hnum_lt : ((l.take i).foldl (· + ·) 0).num.natAbs < 2 ^ (M * (M + 2) + 1) :=
          lt_of_le_of_lt (htake.1.trans h2) (Nat.pow_lt_pow_right (by omega) (by omega))
        have hden_lt : ((l.take i).foldl (· + ·) 0).den < 2 ^ (M * (M + 2) + 3) :=
          lt_of_le_of_lt (htake.2.trans (Nat.pow_le_pow_right (by omega)
            (show M * (l.take i).length ≤ M * (M + 2) + 2 by nlinarith)))
            (Nat.pow_lt_pow_right (by omega) (by omega))
        simp only [ratToNats, List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl
        · have hzz := intToNatCode_le ((l.take i).foldl (· + ·) 0).num
          have hpow3 : 2 ^ (M * (M + 2) + 3) = 4 * 2 ^ (M * (M + 2) + 1) := by ring
          have hpos1 : 1 ≤ 2 ^ (M * (M + 2) + 1) := Nat.one_le_two_pow; omega
        · exact hden_lt
      have hle := length_encodeBinaryNatList_le_of_lt _ _ hB
      rw [show (ratToNats ((l.take i).foldl (· + ·) 0)).length = 2 from rfl] at hle
      simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X]
      omega
  exact computableInPolyTime_of_raw (hiter.comp computableInPolyTime_encodeBinaryNatList_raw)
    fun l ↦ by
      dsimp only [Function.comp_apply]
      rw [iterNatList_ratSumStep_eq l l.length le_rfl, List.take_length, List.sum_eq_foldl]; rfl

private lemma sum_map_range (n : ℕ) (f : ℕ → ℚ) :
    ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]; simp
private lemma sum_finpartition_attach {n : ℕ} (P : Finpartition (univ : Finset (Fin n)))
    (f : Fin n → ℚ) : ∑ i : Fin n, f i = ∑ C ∈ P.parts.attach, ∑ i ∈ C.val, f i := by
  have hu : (univ : Finset (Fin n)) = P.parts.biUnion id := by
    rw [← sup_eq_biUnion, P.sup_parts]
  rw [sum_attach P.parts (fun C : Finset (Fin n) ↦ ∑ i ∈ C, f i)]
  calc ∑ i ∈ (univ : Finset (Fin n)), f i = ∑ i ∈ P.parts.biUnion id, f i :=
        congrArg (fun s ↦ ∑ i ∈ s, f i) hu
    _ = ∑ C ∈ P.parts, ∑ i ∈ C, f i := by
        rw [sum_biUnion (fun A hA B hB hAB ↦ P.disjoint hA hB hAB)]; rfl

private lemma sum_finpartition_card_sub_one {N k : ℕ}
    (P : Finpartition (univ : Finset (Fin N))) (hPcard : P.parts.card = k) :
    ∑ B ∈ P.parts.attach, (B.val.card - 1 : ℕ) = N - k := by
  have h1 : ∑ B ∈ P.parts.attach, B.val.card = N := by
    rw [sum_attach P.parts (fun B : Finset (Fin N) ↦ B.card)]
    calc ∑ x ∈ P.parts, x.card = (P.parts.sup id).card := by
          rw [sup_eq_biUnion, card_biUnion (fun A hA B hB hAB ↦ P.disjoint hA hB hAB)]; rfl
      _ = N := by rw [P.sup_parts, card_univ, Fintype.card_fin]
  have h2 : ∑ B ∈ P.parts.attach, (B.val.card - 1 : ℕ) + P.parts.attach.card =
      ∑ B ∈ P.parts.attach, B.val.card := by
    rw [show P.parts.attach.card = ∑ _B ∈ P.parts.attach, 1 by simp, ← sum_add_distrib]
    exact sum_congr rfl fun B _ ↦ by
      have := (P.nonempty_of_mem_parts B.property).card_pos; omega
  rw [card_attach, hPcard, h1] at h2; omega

private lemma exists_finpartition_of_assign {n k : ℕ} (assign : Fin n → ℕ) (cOf : ℕ → Fin n)
    (hlt : ∀ i : Fin n, assign i < k) (hrep : ∀ a < k, assign (cOf a) = a) :
    ∃ P : Finpartition (univ : Finset (Fin n)), P.parts.card = k ∧
      ∀ C ∈ P.parts, ∃ a < k, cOf a ∈ C ∧ ∀ i ∈ C, assign i = a := by
  classical
  let part (a : ℕ) : Finset (Fin n) := univ.filter fun i ↦ assign i = a
  let parts : Finset (Finset (Fin n)) := (Finset.range k).image part
  have hne : ∀ a < k, (part a).Nonempty := fun a ha ↦
    ⟨cOf a, mem_filter.mpr ⟨mem_univ _, hrep a ha⟩⟩
  have hinj : Set.InjOn part ↑(Finset.range k) := fun a ha b hb hab ↦ by
    have hca : cOf a ∈ part b := hab ▸ mem_filter.mpr ⟨mem_univ _, hrep a (mem_range.mp ha)⟩
    exact (hrep a (mem_range.mp ha)).symm.trans (mem_filter.mp hca).2
  have hdisj : (parts : Set (Finset (Fin n))).PairwiseDisjoint id := by
    intro C₁ hC₁ C₂ hC₂ hCne
    obtain ⟨a₁, _, rfl⟩ := mem_image.mp hC₁; obtain ⟨a₂, _, rfl⟩ := mem_image.mp hC₂
    exact Finset.disjoint_left.mpr fun i h1 h2 ↦ hCne (congrArg part
      ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2))
  have hsup : parts.sup id = (univ : Finset (Fin n)) := by
    ext i; simp only [mem_sup, id_eq, mem_univ, iff_true, parts, mem_image, mem_range]
    exact ⟨part (assign i), ⟨assign i, hlt i, rfl⟩, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩
  have hnotBot : (⊥ : Finset (Fin n)) ∉ parts := fun h ↦ by
    obtain ⟨a, ha, heq⟩ := mem_image.mp h
    exact (hne a (mem_range.mp ha)).ne_empty heq
  refine ⟨⟨parts, Finset.supIndep_iff_pairwiseDisjoint.mpr hdisj, hsup, hnotBot⟩,
    by rw [card_image_of_injOn hinj, card_range], fun C hC ↦ ?_⟩
  obtain ⟨a, ha, rfl⟩ := mem_image.mp hC
  exact ⟨a, mem_range.mp ha, mem_filter.mpr ⟨mem_univ _, hrep a (mem_range.mp ha)⟩,
    fun i hi ↦ (mem_filter.mp hi).2⟩

/-! ### 2. Discrete Metric `k`-Median (`MetricKMedian`) -/

/-- An instance `(n, dist, k, bound)` of **Discrete Metric `k`-Median**: `n` points (unary),
explicit `n × n` rational distance matrix `dist`, cluster count `k` (binary), and rational cost
threshold `bound`. -/
@[ext] structure MetricKMedianInstance where
  /-- Number of points in the metric space, encoded in unary. -/
  n : ℕ
  /-- Explicit `n × n` pairwise rational distance matrix. -/
  dist : List (List ℚ)
  /-- Target number of clusters `k`. -/
  k : ℕ
  /-- Upper bound on the discrete `k`-median cost. -/
  bound : ℚ
  deriving DecidableEq, Repr

/-- Exposed binary encoding of `MetricKMedianInstance`. -/
@[expose] def encMetricKMedian : MetricKMedianInstance ↪ List Bool where
  toFun x := encPair encUnary (encPair encRatMat
    (encPair ⟨encodeBinaryNat, encodeBinaryNat_injective⟩ encRat)) (x.n, x.dist, x.k, x.bound)
  inj' a b h := by
    have hr := (encPair encUnary (encPair encRatMat
      (encPair ⟨encodeBinaryNat, encodeBinaryNat_injective⟩ encRat))).injective h
    simp only [Prod.mk.injEq] at hr
    exact MetricKMedianInstance.ext hr.1 hr.2.1 hr.2.2.1 hr.2.2.2

/-- Entry `(i, j)` of a rational matrix `dist`, defaulting to `0` out of bounds. -/
@[expose] def distEntry (dist : List (List ℚ)) (i j : ℕ) : ℚ := (dist.getD i []).getD j 0

@[simp] theorem distEntry_nil (i j : ℕ) : distEntry [] i j = 0 := by simp [distEntry]
@[simp] theorem distEntry_cons_zero (row : List ℚ) (rows : List (List ℚ)) (j : ℕ) :
    distEntry (row :: rows) 0 j = row.getD j 0 := rfl
@[simp] theorem distEntry_cons_succ (row : List ℚ) (rows : List (List ℚ)) (i j : ℕ) :
    distEntry (row :: rows) (i + 1) j = distEntry rows i j := rfl

/-- Evaluating `distEntry` on a matrix built via `List.range` maps inside bounds. -/
theorem distEntry_map_range {m n : ℕ} (f : ℕ → ℕ → ℚ) {i j : ℕ} (hi : i < m) (hj : j < n) :
    distEntry ((List.range m).map fun r ↦ (List.range n).map fun c ↦ f r c) i j = f i j := by
  simp [distEntry, List.getD_eq_getElem?_getD, hi, hj]

/-- Evaluating `distEntry` on a matrix built via `List.ofFn`. -/
theorem distEntry_ofFn {m n : ℕ} (f : Fin m → Fin n → ℚ) (i : Fin m) (j : Fin n) :
    distEntry (List.ofFn fun r : Fin m ↦ List.ofFn fun c : Fin n ↦ f r c) i.val j.val = f i j := by
  simp [distEntry, List.getD_eq_getElem?_getD]

/-- Explicit `List.getD` expression for `distEntry`. -/
theorem distEntry_eq_getD (dist : List (List ℚ)) (i j : ℕ) :
    distEntry dist i j = (dist.getD i []).getD j 0 := rfl

private abbrev encRatMatFramed : List (List ℚ) → List Bool :=
  fun rows ↦ encodeFramedBoolLists (rows.map fun r ↦ encRatList r)

private lemma hasCslib_encRatMat : HasCslibEncoding encRatMatFramed encRatMat :=
  HasCslibEncoding.of_framedList fun rows ↦ by
    simp [encRatMatFramed, encodeFramedBoolLists_def, List.flatMap_map]

/-- Polynomial-time extraction of `distEntry (dist a) (i a) (j a)` with unary indices `i, j`. -/
theorem computableInPolyTime_distEntry_unary {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {dist : α → List (List ℚ)} {i j : α → ℕ}
    (hd : ComputableInPolyTime ea encRatMat dist)
    (hi : ComputableInPolyTime ea unaryUnit i)
    (hj : ComputableInPolyTime ea unaryUnit j) :
    ComputableInPolyTime ea encRat (fun a ↦ distEntry (dist a) (i a) (j a)) := by
  have hdF : ComputableInPolyTime ea encodeFramedBoolLists
      (fun a ↦ (dist a).map fun r ↦ encRatList r) :=
    (hd.comp hasCslib_encRatMat.of_cslib).comp
      (computableInPolyTime_reencode_along (computableInPolyTime_id encodeFramedBoolLists)
        (fun rs : List (List ℚ) ↦ rs.map fun r ↦ encRatList r) (fun _ ↦ rfl) (fun _ ↦ rfl))
  have hrow : ComputableInPolyTime ea encodeBinaryNatList
      (fun a ↦ ((dist a).getD (i a) []).flatMap ratToNats) :=
    computableInPolyTime_of_raw ((hdF.prodMk hi).comp computableInPolyTime_framedBoolLists_getD)
      fun a ↦ by
        dsimp only [Function.comp_apply]
        by_cases hlt : i a < (dist a).length
        · rw [List.getD_eq_getElem _ _ (by simp [hlt]), List.getElem_map,
            List.getD_eq_getElem _ _ hlt]; rfl
        · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by omega)]; simp
  have hlen : ComputableInPolyTime ea unaryUnit (fun a ↦ ((dist a).getD (i a) []).length) :=
    (pdiv (hrow.comp computableInPolyTime_length_binNatList) (pconst 2)).of_eq fun a ↦ by
      dsimp only [Function.comp_apply]
      rw [length_flatMap_const (f := ratToNats) (m := 2) (fun _ ↦ rfl)]; omega
  have hnum := (hrow.prodMk (pmul (pconst 2) hj)).comp computableInPolyTime_getD_binNatList
  have hden := (hrow.prodMk (padd (pmul (pconst 2) hj) (pconst 1))).comp
    computableInPolyTime_getD_binNatList
  have hpair := (hnum.prodMk (hden.comp computableInPolyTime_singleton_binNatList)).comp
    computableInPolyTime_cons_binNatList
  exact computableInPolyTime_of_raw
    ((ComputableInPolyTime.ite (plt hj hlen) hpair (pconst [0, 1])).comp
      computableInPolyTime_encodeBinaryNatList_raw) fun a ↦ congrArg encodeBinaryNatList (by
        dsimp only [Function.comp_apply, distEntry]
        by_cases hjlt : j a < ((dist a).getD (i a) []).length
        · simp only [decide_eq_true hjlt, ↓reduceIte]
          have hg := flatMap_ratToNats_getD ((dist a).getD (i a) []) (j a) hjlt
          rw [hg.1, hg.2, List.getD_eq_getElem _ _ hjlt]; rfl
        · simp only [decide_eq_false hjlt, Bool.false_eq_true, ↓reduceIte,
            List.getD_eq_default _ _ (Nat.le_of_not_lt hjlt)]; simp [ratToNats])

/-- Predicate asserting that `dist` defines a symmetric nonnegative zero-diagonal metric satisfying
the triangle inequality on `Fin n` (with identity of indiscernibles `d i j = 0 ↔ i = j`). -/
@[expose] def IsMetricMatrix (n : ℕ) (dist : List (List ℚ)) : Prop :=
  (∀ i j : Fin n, 0 ≤ distEntry dist i.val j.val) ∧
  (∀ i j : Fin n, distEntry dist i.val j.val = 0 ↔ i = j) ∧
  (∀ i j : Fin n, distEntry dist i.val j.val = distEntry dist j.val i.val) ∧
  (∀ i j l : Fin n,
    distEntry dist i.val l.val ≤ distEntry dist i.val j.val + distEntry dist j.val l.val)

/-- Executable Boolean test for `IsMetricMatrix`. -/
def isMetricMatrixBool (n : ℕ) (dist : List (List ℚ)) : Bool :=
  ((List.range n).all fun i ↦ (List.range n).all fun j ↦
    decide (0 ≤ distEntry dist i j) &&
    (decide (distEntry dist i j = 0) == decide (i = j)) &&
    decide (distEntry dist i j = distEntry dist j i)) &&
  ((List.range n).all fun i ↦ (List.range n).all fun j ↦ (List.range n).all fun l ↦
    decide (distEntry dist i l ≤ distEntry dist i j + distEntry dist j l))

theorem isMetricMatrixBool_eq_true_iff (n : ℕ) (dist : List (List ℚ)) :
    isMetricMatrixBool n dist = true ↔ IsMetricMatrix n dist := by
  simp only [isMetricMatrixBool, IsMetricMatrix, Bool.and_eq_true, List.all_eq_true,
    List.mem_range, beq_iff_eq, decide_eq_decide, decide_eq_true_eq]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨fun i j ↦ (h1 i.val i.isLt j.val j.isLt).1.1,
      fun i j ↦ (h1 i.val i.isLt j.val j.isLt).1.2.trans Fin.ext_iff.symm,
      fun i j ↦ (h1 i.val i.isLt j.val j.isLt).2,
      fun i j l ↦ h2 i.val i.isLt j.val j.isLt l.val l.isLt⟩
  · rintro ⟨hnn, h0, hsymm, htri⟩
    exact ⟨fun i hi j hj ↦ ⟨⟨hnn ⟨i, hi⟩ ⟨j, hj⟩, (h0 ⟨i, hi⟩ ⟨j, hj⟩).trans Fin.ext_iff⟩,
        hsymm ⟨i, hi⟩ ⟨j, hj⟩⟩,
      fun i hi j hj l hl ↦ htri ⟨i, hi⟩ ⟨j, hj⟩ ⟨l, hl⟩⟩

private lemma dite_lt_pos {α : Type*} {a k : ℕ} (ha : a < k) (t : a < k → α) (e : ¬a < k → α) :
    dite (a < k) t e = t ha := by split_ifs; rfl

theorem computableInPolyTime_isMetricMatrixBool :
    ComputableInPolyTime (encPair encUnary encRatMat) encodeBool
      (fun p : ℕ × List (List ℚ) ↦ isMetricMatrixBool p.1 p.2) := by
  have hPair : HasCslibEncoding (encodeProdList unaryUnit encRatMatFramed)
      (encPair encUnary encRatMat) := by
    let _ := hasCslib_encRatMat; infer_instance
  have hraw : ComputableInPolyTime (encPair encUnary encRatMat)
      (encodeProdList unaryUnit encRatMatFramed) id := hPair.of_cslib
  have hn : ComputableInPolyTime (encPair encUnary encRatMat) unaryUnit Prod.fst := hraw.comp pfst
  have hdist : ComputableInPolyTime (encPair encUnary encRatMat) encRatMat Prod.snd :=
    (hraw.comp psnd).comp hasCslib_encRatMat.to_cslib
  let E1 := encodeProdList (encPair encUnary encRatMat) unaryUnit
  let E2 := encodeProdList E1 unaryUnit
  let E3 := encodeProdList E2 unaryUnit
  have hd12 := computableInPolyTime_distEntry_unary ((pfst.comp pfst).comp hdist)
    (pfst.comp psnd) psnd
  have hd21 := computableInPolyTime_distEntry_unary ((pfst.comp pfst).comp hdist)
    psnd (pfst.comp psnd)
  have hbeq : ComputableInPolyTime E2 encodeBool
      (fun q ↦ decide (distEntry q.1.1.2 q.1.2 q.2 = 0) == decide (q.1.2 = q.2)) := by
    have h1 := computableInPolyTime_rat_eq hd12 (pconst (0 : ℚ))
    have h2 : ComputableInPolyTime E2 encodeBool (fun q ↦ decide (q.1.2 = q.2)) :=
      peq (pfst.comp psnd) psnd
    exact ((h1.and h2).or (h1.not.and h2.not)).of_eq fun q ↦ by
      have hbool : ∀ a b : Bool, (a && b || !a && !b) = (a == b) := by
        intro a b; cases a <;> cases b <;> rfl
      exact hbool _ _
  have hpart1 : ComputableInPolyTime (encPair encUnary encRatMat) encodeBool
      (fun p ↦ (List.range p.1).all fun i ↦ (List.range p.1).all fun j ↦
        decide (0 ≤ distEntry p.2 i j) &&
        (decide (distEntry p.2 i j = 0) == decide (i = j)) &&
        decide (distEntry p.2 i j = distEntry p.2 j i)) :=
    hn.forall_lt ((pfst.comp hn).forall_lt
      (((computableInPolyTime_rat_le (pconst (0 : ℚ)) hd12).and hbeq).and
        (computableInPolyTime_rat_eq hd12 hd21)))
  have hdist3 : ComputableInPolyTime E3 encRatMat (fun r ↦ r.1.1.1.2) :=
    ((pfst.comp pfst).comp pfst).comp hdist
  have hi3 : ComputableInPolyTime E3 unaryUnit (fun r ↦ r.1.1.2) := (pfst.comp pfst).comp psnd
  have hj3 : ComputableInPolyTime E3 unaryUnit (fun r ↦ r.1.2) := pfst.comp psnd
  have hl3 : ComputableInPolyTime E3 unaryUnit Prod.snd := psnd
  have hpart2 : ComputableInPolyTime (encPair encUnary encRatMat) encodeBool
      (fun p ↦ (List.range p.1).all fun i ↦ (List.range p.1).all fun j ↦
        (List.range p.1).all fun l ↦
          decide (distEntry p.2 i l ≤ distEntry p.2 i j + distEntry p.2 j l)) :=
    hn.forall_lt ((pfst.comp hn).forall_lt (((pfst.comp pfst).comp hn).forall_lt
      (computableInPolyTime_rat_le (computableInPolyTime_distEntry_unary hdist3 hi3 hl3)
        (computableInPolyTime_rat_add (computableInPolyTime_distEntry_unary hdist3 hi3 hj3)
          (computableInPolyTime_distEntry_unary hdist3 hj3 hl3)))))
  exact hpart1.and hpart2

/-- **Discrete Metric `k`-Median**: valid metric instances admitting a `k`-partition `P` of `Fin n`
whose discrete `k`-median cost `∑_{C ∈ P} min_{c ∈ C} ∑_{i ∈ C} d(i, c)` is at most `bound`. -/
@[expose] def MetricKMedian : Set MetricKMedianInstance :=
  {x | IsMetricMatrix x.n x.dist ∧
    ∃ P : Finpartition (univ : Finset (Fin x.n)), P.parts.card = x.k ∧
      ∑ C ∈ P.parts.attach, C.val.inf' (P.nonempty_of_mem_parts C.property)
        (fun c ↦ ∑ i ∈ C.val, distEntry x.dist i.val c.val) ≤ x.bound}

namespace MetricKMedian

private abbrev MKMRaw : Type := ℕ × List (List ℚ) × ℕ × ℚ
private abbrev encMKMProd : MKMRaw → List (Unit ⊕ Bool ⊕ Bool ⊕ Bool) :=
  encodeProdList unaryUnit (encodeProdList encRatMatFramed (encodeProdList encodeBinaryNat encRat))
private abbrev encMKMEmb : MKMRaw ↪ List Bool :=
  encPair encUnary (encPair encRatMat
    (encPair ⟨encodeBinaryNat, encodeBinaryNat_injective⟩ encRat))

private lemma hasCslib_mkmRaw : HasCslibEncoding encMKMProd encMKMEmb := by
  let _ := hasCslib_encRatMat
  let _ : HasCslibEncoding encodeBinaryNat ⟨encodeBinaryNat, encodeBinaryNat_injective⟩ :=
    HasCslibEncoding.of_eq fun _ ↦ rfl
  let _ : HasCslibEncoding encRat encRat := HasCslibEncoding.of_eq fun _ ↦ rfl
  infer_instance
private def toMKMRaw (x : MetricKMedianInstance) : MKMRaw := (x.n, x.dist, x.k, x.bound)
private lemma encMetricKMedian_eq_raw (x : MetricKMedianInstance) :
    encMetricKMedian x = encMKMEmb (toMKMRaw x) := by
  simp only [encMetricKMedian, encMKMEmb, toMKMRaw, Function.Embedding.coeFn_mk, encPair_apply]
private theorem computableInPolyTime_toMKMRaw :
    ComputableInPolyTime encMetricKMedian encMKMProd toMKMRaw :=
  computableInPolyTime_reencode_along hasCslib_mkmRaw.of_cslib toMKMRaw
    encMetricKMedian_eq_raw (fun _ ↦ rfl)

private def check (p : MetricKMedianInstance × List Bool) : Bool :=
  let x := p.1
  let L := decodeBinaryNatList p.2
  isMetricMatrixBool x.n x.dist &&
  if decide (x.n = 0) then decide (x.k = 0) && decide (0 ≤ x.bound)
  else
    let kU := clampBinToUnary x.n x.k
    decide (1 ≤ x.k) && decide (x.k ≤ x.n) &&
    ((List.range x.n).all fun i ↦ decide (L.getD i 0 < x.k)) &&
    ((List.range kU).all fun a ↦
      decide (L.getD (x.n + a) 0 < x.n) &&
      decide (L.getD (clampBinToUnary x.n (L.getD (x.n + a) 0)) 0 = a)) &&
    decide (((List.range x.n).map fun i ↦
      distEntry x.dist i
        (clampBinToUnary x.n (L.getD (x.n + clampBinToUnary x.n (L.getD i 0)) 0))).sum ≤ x.bound)

private theorem computableInPolyTime_check :
    ComputableInPolyTime (encodeProdList encMetricKMedian (id : List Bool → List Bool))
      encodeBool check := by
  let E := encodeProdList encMetricKMedian (id : List Bool → List Bool)
  have hraw : ComputableInPolyTime E encMKMProd (fun p ↦ toMKMRaw p.1) :=
    pfst.comp computableInPolyTime_toMKMRaw
  have hn : ComputableInPolyTime E unaryUnit (fun p ↦ p.1.n) := hraw.comp pfst
  have hnB := hn.comp computableInPolyTime_unary_to_binary
  have hdistF : ComputableInPolyTime E encRatMatFramed (fun p ↦ p.1.dist) :=
    (hraw.comp psnd).comp pfst
  have hdist : ComputableInPolyTime E encRatMat (fun p ↦ p.1.dist) :=
    hdistF.comp hasCslib_encRatMat.to_cslib
  have hkB : ComputableInPolyTime E encodeBinaryNat (fun p ↦ p.1.k) :=
    ((hraw.comp psnd).comp psnd).comp pfst
  have hbound : ComputableInPolyTime E encRat (fun p ↦ p.1.bound) :=
    ((hraw.comp psnd).comp psnd).comp psnd
  have hL : ComputableInPolyTime E encodeBinaryNatList (fun p ↦ decodeBinaryNatList p.2) :=
    psnd.comp computableInPolyTime_decodeBinaryNatList
  have hPair : HasCslibEncoding (encodeProdList unaryUnit encRatMatFramed)
      (encPair encUnary encRatMat) := by let _ := hasCslib_encRatMat; infer_instance
  have hmet : ComputableInPolyTime E encodeBool (fun p ↦ isMetricMatrixBool p.1.n p.1.dist) :=
    ((hn.prodMk hdistF).comp hPair.to_cslib).comp computableInPolyTime_isMetricMatrixBool
  have hkU := computableInPolyTime_clampBinToUnary hn hkB
  have hbr0 := ((hkB.prodMk (pconst 0)).comp computableInPolyTime_eq_nat_binary).and
    (computableInPolyTime_rat_le (pconst (0 : ℚ)) hbound)
  have h1k := ((pconst 1).prodMk hkB).comp computableInPolyTime_le_nat_binary
  have hkn := (hkB.prodMk hnB).comp computableInPolyTime_le_nat_binary
  let E1 := encodeProdList E unaryUnit
  have hL1 : ComputableInPolyTime E1 encodeBinaryNatList (fun q ↦ decodeBinaryNatList q.1.2) :=
    pfst.comp hL
  have hlab : ComputableInPolyTime E encodeBool
      (fun p ↦ (List.range p.1.n).all fun i ↦
        decide ((decodeBinaryNatList p.2).getD i 0 < p.1.k)) :=
    hn.forall_lt ((((hL1.prodMk psnd).comp computableInPolyTime_getD_binNatList).prodMk
      (pfst.comp hkB)).comp computableInPolyTime_lt_nat_binary)
  have hca := (hL1.prodMk (padd (pfst.comp hn) psnd)).comp computableInPolyTime_getD_binNatList
  have hcaU := computableInPolyTime_clampBinToUnary (pfst.comp hn) hca
  have hcen : ComputableInPolyTime E encodeBool
      (fun p ↦ (List.range (clampBinToUnary p.1.n p.1.k)).all fun a ↦
        decide ((decodeBinaryNatList p.2).getD (p.1.n + a) 0 < p.1.n) &&
        decide ((decodeBinaryNatList p.2).getD
          (clampBinToUnary p.1.n ((decodeBinaryNatList p.2).getD (p.1.n + a) 0)) 0 = a)) :=
    hkU.forall_lt (((hca.prodMk (pfst.comp hnB)).comp computableInPolyTime_lt_nat_binary).and
      ((((hL1.prodMk hcaU).comp computableInPolyTime_getD_binNatList).prodMk
        (psnd.comp computableInPolyTime_unary_to_binary)).comp computableInPolyTime_eq_nat_binary))
  have hli := (hL1.prodMk psnd).comp computableInPolyTime_getD_binNatList
  have hliU := computableInPolyTime_clampBinToUnary (pfst.comp hn) hli
  have hcli := (hL1.prodMk (padd (pfst.comp hn) hliU)).comp computableInPolyTime_getD_binNatList
  have hcliU := computableInPolyTime_clampBinToUnary (pfst.comp hn) hcli
  have hd_i := computableInPolyTime_distEntry_unary (pfst.comp hdist) psnd hcliU
  have hcostList : ComputableInPolyTime E encRatList
      (fun p ↦ (List.range p.1.n).map fun i ↦
        distEntry p.1.dist i (clampBinToUnary p.1.n
          ((decodeBinaryNatList p.2).getD (p.1.n +
            clampBinToUnary p.1.n ((decodeBinaryNatList p.2).getD i 0)) 0))) :=
    computableInPolyTime_of_raw
      ((computableInPolyTime_build_flatMap_binNatList hn (computableInPolyTime_ratToNats hd_i)).comp
        computableInPolyTime_encodeBinaryNatList_raw) fun p ↦ congrArg encodeBinaryNatList (by
          dsimp only [Function.comp_apply]; rw [List.flatMap_map])
  have hcost := computableInPolyTime_rat_le (hcostList.comp computableInPolyTime_ratSum) hbound
  exact (hmet.and (ComputableInPolyTime.ite (peq hn (pconst 0)) hbr0
    ((((h1k.and hkn).and hlab).and hcen).and hcost))).of_eq fun _ ↦ rfl

/-- `MetricKMedian` belongs to `InNP encMetricKMedian`. -/
theorem mem_NP : InNP encMetricKMedian MetricKMedian := by
  let pCert : Polynomial ℕ := Polynomial.C 4 * Polynomial.X * (Polynomial.X + Polynomial.C 1)
  refine inNP_iff.mpr ⟨pCert, check, computableInPolyTime_check, fun x ↦ ?_⟩
  constructor
  · rintro ⟨hmet, P, hPcard, hcost⟩
    have hmet_bool : isMetricMatrixBool x.n x.dist = true :=
      (isMetricMatrixBool_eq_true_iff x.n x.dist).mpr hmet
    set Llen := (encMetricKMedian x).length
    have hnL : x.n ≤ Llen := by
      have hf : ∀ bs : List Bool, bs.length ≤ (frameBits bs).length := fun bs ↦ by
        induction bs with | nil => simp | cons _ _ ih => rw [frameBits_cons]; simp; omega
      have h1 : Llen = (frameBits (encUnary x.n)).length +
          (encPair encRatMat (encPair ⟨encodeBinaryNat, encodeBinaryNat_injective⟩ encRat)
            (x.dist, x.k, x.bound)).length := by
        simp only [Llen, encMetricKMedian, Function.Embedding.coeFn_mk, encPair_apply,
          List.length_append]
      have hlen_u : (encUnary x.n).length = x.n := by rw [encUnary_apply, List.length_replicate]
      have h2 := hf (encUnary x.n); omega
    by_cases hn0 : x.n = 0
    · refine ⟨[], by simp [pCert], ?_⟩
      have hemp : P.parts = ∅ := by
        by_contra hne
        obtain ⟨C, hC⟩ := Finset.ne_empty_iff_nonempty.mp hne
        obtain ⟨i, _⟩ := P.nonempty_of_mem_parts hC; exact Fin.elim0 (hn0 ▸ i)
      have hk0 : x.k = 0 := by rw [← hPcard, hemp, card_empty]
      have hcost0 : 0 ≤ x.bound := by
        have hattach : P.parts.attach = ∅ := card_eq_zero.mp (by rw [card_attach, hemp, card_empty])
        rwa [hattach, sum_empty] at hcost
      rw [hn0] at hmet_bool; simp [check, hmet_bool, hn0, hk0, hcost0]
    · have hkle : x.k ≤ x.n := by
        have hsup : (P.parts.sup id).card = x.n := by rw [P.sup_parts, card_univ, Fintype.card_fin]
        have hsum_c : ∑ C ∈ P.parts, C.card = (P.parts.sup id).card := by
          rw [sup_eq_biUnion, card_biUnion (fun A hA B hB hAB ↦ P.disjoint hA hB hAB)]; rfl
        have hle_sum : P.parts.card ≤ ∑ C ∈ P.parts, C.card := by
          calc P.parts.card = ∑ _C ∈ P.parts, 1 := by simp
            _ ≤ ∑ C ∈ P.parts, C.card :=
              sum_le_sum fun C hC ↦ Nat.succ_le_of_lt (P.nonempty_of_mem_parts hC).card_pos
        omega
      have hk1 : 1 ≤ x.k := by
        by_contra hlt; have hk0 : x.k = 0 := by omega
        have hemp : P.parts = ∅ := card_eq_zero.mp (hPcard.trans hk0)
        have huniv : (univ : Finset (Fin x.n)) = ∅ := by
          rw [← P.sup_parts, hemp, sup_empty, bot_eq_empty]
        exact hn0 (by simpa [Fintype.card_fin] using congrArg Finset.card huniv)
      let e := P.parts.equivFin.trans (finCongr hPcard)
      have hvpart : ∀ i : Fin x.n, ∃ C : P.parts, i ∈ C.val := fun i ↦ by
        have hi : i ∈ P.parts.sup id := by rw [P.sup_parts]; exact mem_univ i
        rw [sup_eq_biUnion, mem_biUnion] at hi
        rcases hi with ⟨C, hC, hiC⟩; exact ⟨⟨C, hC⟩, hiC⟩
      let partOf (i : Fin x.n) : P.parts := Classical.choose (hvpart i)
      have hpartOf_eq : ∀ (C : P.parts) {i : Fin x.n}, i ∈ C.val → partOf i = C := by
        intro C i hi; by_contra hne
        exact Finset.disjoint_left.mp
          (P.disjoint (partOf i).property C.property (Subtype.coe_ne_coe.mpr hne))
          (Classical.choose_spec (hvpart i)) hi
      have hmin : ∀ C : P.parts, ∃ c ∈ C.val,
          C.val.inf' (P.nonempty_of_mem_parts C.property)
            (fun m ↦ ∑ i ∈ C.val, distEntry x.dist i.val m.val) =
          ∑ i ∈ C.val, distEntry x.dist i.val c.val :=
        fun C ↦ Finset.exists_mem_eq_inf' (P.nonempty_of_mem_parts C.property) _
      choose cMin hcMin_mem hcMin_eq using hmin
      let labels : List ℕ := List.ofFn fun i : Fin x.n ↦ (e (partOf i)).val
      let centers : List ℕ := List.ofFn fun a : Fin x.k ↦ (cMin (e.symm a)).val
      let L : List ℕ := labels ++ centers
      refine ⟨encodeBinaryNatList L, ?_, ?_⟩
      · have hval_lt : ∀ v ∈ L, v < 2 ^ Llen := fun v hv ↦ by
          have hv_lt_n : v < x.n := by
            rcases List.mem_append.mp hv with hm | hm
            · obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).mp hm
              exact (e (partOf i)).isLt.trans_le hkle
            · obtain ⟨a, rfl⟩ := (List.mem_ofFn' _ _).mp hm
              exact (cMin (e.symm a)).isLt
          exact hv_lt_n.trans_le (hnL.trans Nat.lt_two_pow_self.le)
        have hlen := length_encodeBinaryNatList_le_of_lt L Llen hval_lt
        have hLlen : L.length = x.n + x.k := by simp [L, labels, centers]
        rw [hLlen] at hlen
        simp only [pCert, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C,
          Polynomial.eval_X]
        nlinarith
      · have hdec : decodeBinaryNatList (encodeBinaryNatList L) = L :=
          decodeBinaryNatList_encodeBinaryNatList L
        have hL_lab : ∀ (i : ℕ) (hi : i < x.n),
            L.getD i 0 = (e (partOf ⟨i, hi⟩)).val := fun i hi ↦ by
          have hltL : i < L.length := by simp only [L, labels, List.length_append, List.length_ofFn]
                                         omega
          rw [List.getD_eq_getElem _ _ hltL, List.getElem_append_left (by simp [labels, hi])]
          simp [labels]
        have hL_cen : ∀ (a : ℕ) (ha : a < x.k), L.getD (x.n + a) 0 = (cMin (e.symm ⟨a, ha⟩)).val :=
          fun a ha ↦ by
            rw [List.getD_eq_getElem _ _ (by simp [L, labels, centers, ha]),
              List.getElem_append_right (by simp [labels])]
            simp [labels, centers]
        simp only [check, hdec, hmet_bool, decide_eq_false hn0, Bool.false_eq_true, ↓reduceIte,
          Bool.true_and, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
          clampBinToUnary_eq_min, Nat.min_eq_left hkle]
        refine ⟨⟨⟨⟨hk1, hkle⟩, fun i hi ↦ ?_⟩, fun a ha ↦ ?_⟩, ?_⟩
        · rw [hL_lab i hi]; exact (e (partOf ⟨i, hi⟩)).isLt
        · rw [hL_cen a ha]
          have hlt := (cMin (e.symm ⟨a, ha⟩)).isLt
          refine ⟨hlt, ?_⟩
          rw [Nat.min_eq_left hlt.le, hL_lab _ hlt, hpartOf_eq (e.symm ⟨a, ha⟩) (hcMin_mem _),
            e.apply_symm_apply]
        · set gTerm : Fin x.n → ℚ := fun i ↦
            distEntry x.dist i.val
              (min (L.getD (x.n + min (L.getD i.val 0) x.n) 0) x.n)
          have hsum_eq : ((List.range x.n).map fun i ↦
                distEntry x.dist i (min (L.getD (x.n + min (L.getD i 0) x.n) 0) x.n)).sum =
              ∑ C ∈ P.parts.attach, C.val.inf' (P.nonempty_of_mem_parts C.property)
                (fun c ↦ ∑ i ∈ C.val, distEntry x.dist i.val c.val) := by
            rw [sum_map_range, ← Fin.sum_univ_eq_sum_range]
            change ∑ i : Fin x.n, gTerm i = _
            rw [sum_finpartition_attach P gTerm]
            refine sum_congr rfl fun C _ ↦ ?_
            rw [hcMin_eq C]
            refine sum_congr rfl fun i hi ↦ ?_
            dsimp [gTerm]
            rw [hL_lab i.val i.isLt, hpartOf_eq C hi,
              Nat.min_eq_left ((e C).isLt.trans_le hkle).le, hL_cen (e C).val (e C).isLt,
              e.symm_apply_apply, Nat.min_eq_left (cMin C).isLt.le]
          rwa [hsum_eq]
  · rintro ⟨w, _, hV⟩
    simp only [check, Bool.and_eq_true, isMetricMatrixBool_eq_true_iff] at hV
    rcases hV with ⟨hmet, hrest⟩
    refine ⟨hmet, ?_⟩
    by_cases hn0 : x.n = 0
    · simp only [decide_eq_true hn0, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hrest
      rcases hrest with ⟨hxk, hbound⟩
      have hemp : (univ : Finset (Fin x.n)) = ⊥ :=
        card_eq_zero.mp (by rw [card_univ, Fintype.card_fin, hn0])
      let P : Finpartition (univ : Finset (Fin x.n)) := (Finpartition.empty _).copy hemp.symm
      have hPparts : P.parts = ∅ := by simp [P]
      have hattach : P.parts.attach = ∅ :=
        card_eq_zero.mp (by rw [card_attach, hPparts, card_empty])
      refine ⟨P, by rw [hPparts, card_empty, hxk], by rw [hattach, sum_empty]; exact hbound⟩
    · set L := decodeBinaryNatList w
      simp only [decide_eq_false hn0, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true,
        decide_eq_true_eq, List.all_eq_true, List.mem_range, clampBinToUnary_eq_min] at hrest
      rcases hrest with ⟨⟨⟨⟨_, hkle⟩, hlt_k⟩, hcenters_raw⟩, hcost⟩
      have hmin_kn : min x.k x.n = x.k := Nat.min_eq_left hkle
      have hcenters : ∀ a < x.k, L.getD (x.n + a) 0 < x.n ∧
          L.getD (L.getD (x.n + a) 0) 0 = a := fun a ha ↦ by
        have h := hcenters_raw a (hmin_kn.symm ▸ ha)
        rwa [Nat.min_eq_left h.1.le] at h
      have hpos : 0 < x.n := Nat.pos_of_ne_zero hn0
      let cOf (a : ℕ) : Fin x.n := if ha : a < x.k then ⟨L.getD (x.n + a) 0, (hcenters a ha).1⟩
        else ⟨0, hpos⟩
      obtain ⟨P, hPcard, hPclusters⟩ :=
        exists_finpartition_of_assign (fun i : Fin x.n ↦ L.getD i.val 0)
        cOf (fun i ↦ hlt_k i.val i.isLt) fun a ha ↦ by
          dsimp [cOf]; rw [dite_lt_pos ha]; exact (hcenters a ha).2
      refine ⟨P, hPcard, ?_⟩
      set fTerm : Fin x.n → ℚ := fun i ↦
        distEntry x.dist i.val (min (L.getD (x.n + min (L.getD i.val 0) x.n) 0) x.n)
      have hsum_univ : ∑ i : Fin x.n, fTerm i =
          ((List.range x.n).map fun i ↦
            distEntry x.dist i (min (L.getD (x.n + min (L.getD i 0) x.n) 0) x.n)).sum := by
        rw [sum_map_range, ← Fin.sum_univ_eq_sum_range]
      have hpart_le : ∀ C ∈ P.parts.attach,
          C.val.inf' (P.nonempty_of_mem_parts C.property)
            (fun c ↦ ∑ i ∈ C.val, distEntry x.dist i.val c.val) ≤ ∑ i ∈ C.val, fTerm i := by
        intro C _
        obtain ⟨a, ha, hcaC, hmemC⟩ := hPclusters C.val C.property
        have hsum_ca : ∑ i ∈ C.val, fTerm i = ∑ i ∈ C.val, distEntry x.dist i.val (cOf a).val :=
          sum_congr rfl fun i hi ↦ by
            dsimp [fTerm, cOf]
            rw [dite_lt_pos ha, hmemC i hi, Nat.min_eq_left (ha.trans_le hkle).le,
              Nat.min_eq_left (hcenters a ha).1.le]
        rw [hsum_ca]
        exact inf'_le (fun c : Fin x.n ↦ ∑ i ∈ C.val, distEntry x.dist i.val c.val) hcaC
      exact ((sum_le_sum hpart_le).trans_eq
        ((sum_finpartition_attach P fTerm).symm.trans hsum_univ)).trans hcost

/-! ### 3. Dominating-Set Equivalence on `{0, 1, 2}` Graph Metrics -/

private lemma exists_dominating_of_kMedian_le {N k : ℕ} {dist : List (List ℚ)}
    {adj : ℕ → ℕ → Bool}
    (hdist : ∀ i j : Fin N, distEntry dist i.val j.val =
      if i.val = j.val then 0 else if adj i.val j.val = true then 1 else 2)
    {P : Finpartition (univ : Finset (Fin N))} (hPcard : P.parts.card = k)
    (hcost : ∑ B ∈ P.parts.attach, B.val.inf' (P.nonempty_of_mem_parts B.property)
      (fun c ↦ ∑ i ∈ B.val, distEntry dist i.val c.val) ≤ ((N - k : ℕ) : ℚ)) :
    ∃ Dom : Finset (Fin N), Dom.card = k ∧
      ∀ v : Fin N, v ∈ Dom ∨ ∃ d ∈ Dom, adj v.val d.val = true := by
  have hcenter : ∀ B : P.parts, ∃ c ∈ B.val,
      B.val.inf' (P.nonempty_of_mem_parts B.property)
        (fun z ↦ ∑ i ∈ B.val, distEntry dist i.val z.val) =
      ∑ i ∈ B.val, distEntry dist i.val c.val :=
    fun B ↦ Finset.exists_mem_eq_inf' (P.nonempty_of_mem_parts B.property) _
  choose center hcenter_mem hcenter_eq using hcenter
  have hcenter_inj : Function.Injective center := fun B₁ B₂ h ↦ by
    by_contra hne
    exact Finset.disjoint_left.mp (P.disjoint B₁.property B₂.property (Subtype.coe_ne_coe.mpr hne))
      (hcenter_mem B₁) (h ▸ hcenter_mem B₂)
  let Dom : Finset (Fin N) := P.parts.attach.image center
  have hDom_card : Dom.card = k := by
    rw [card_image_of_injective _ hcenter_inj, card_attach, hPcard]
  have hsum_parts : ∑ B ∈ P.parts.attach, (B.val.card - 1 : ℕ) = N - k :=
    sum_finpartition_card_sub_one P hPcard
  have hlower : ∀ B : P.parts,
      ((B.val.card - 1 : ℕ) : ℚ) ≤ ∑ i ∈ B.val, distEntry dist i.val (center B).val := fun B ↦ by
    have hc0 : distEntry dist (center B).val (center B).val = 0 := by rw [hdist]; simp
    rw [← sum_erase_add _ _ (hcenter_mem B), hc0, add_zero]
    calc ((B.val.card - 1 : ℕ) : ℚ) = ∑ _i ∈ B.val.erase (center B), (1 : ℚ) := by
          simp [card_erase_of_mem (hcenter_mem B)]
      _ ≤ ∑ i ∈ B.val.erase (center B), distEntry dist i.val (center B).val :=
          sum_le_sum fun i hi ↦ by
            have hne : i.val ≠ (center B).val := fun h ↦ (mem_erase.mp hi).1 (Fin.ext h)
            rw [hdist i (center B)]; simp only [hne, ↓reduceIte]; split_ifs <;> norm_num
  refine ⟨Dom, hDom_card, fun v ↦ ?_⟩
  have hv : v ∈ P.parts.sup id := by rw [P.sup_parts]; exact mem_univ v
  rw [sup_eq_biUnion, mem_biUnion] at hv; rcases hv with ⟨B, hB, hvB⟩
  let Bp : P.parts := ⟨B, hB⟩
  by_cases hvc : v = center Bp
  · exact Or.inl (hvc ▸ mem_image_of_mem center (mem_attach _ Bp))
  · right; refine ⟨center Bp, mem_image_of_mem center (mem_attach _ Bp), ?_⟩
    have hsum_le : ∑ A ∈ P.parts.attach, ∑ i ∈ A.val, distEntry dist i.val (center A).val ≤
        ∑ A ∈ P.parts.attach, ((A.val.card - 1 : ℕ) : ℚ) := by
      calc _ = ∑ A ∈ P.parts.attach, A.val.inf' (P.nonempty_of_mem_parts A.property)
              (fun z ↦ ∑ i ∈ A.val, distEntry dist i.val z.val) :=
            sum_congr rfl fun A _ ↦ (hcenter_eq A).symm
        _ ≤ ((N - k : ℕ) : ℚ) := hcost
        _ = ∑ A ∈ P.parts.attach, ((A.val.card - 1 : ℕ) : ℚ) := by exact_mod_cast hsum_parts.symm
    have hBp_eq := ((sum_eq_sum_iff_of_le (fun A _ ↦ hlower A)).mp
      (le_antisymm (sum_le_sum fun A _ ↦ hlower A) hsum_le) Bp (mem_attach _ Bp)).symm
    have hc0 : distEntry dist (center Bp).val (center Bp).val = 0 := by rw [hdist]; simp
    have hcB : center Bp ∈ B := hcenter_mem Bp
    rw [← sum_erase_add B _ hcB, hc0, add_zero] at hBp_eq
    have h1sum : ∑ _i ∈ B.erase (center Bp), (1 : ℚ) = ((B.card - 1 : ℕ) : ℚ) := by
      rw [sum_const, card_erase_of_mem hcB, nsmul_eq_mul, mul_one]
    have hv_eq := (sum_eq_sum_iff_of_le (s := B.erase (center Bp)) (f := fun _ ↦ (1 : ℚ))
      (g := fun i ↦ distEntry dist i.val (center Bp).val) fun i hi ↦ by
        have hne : i.val ≠ (center Bp).val := fun h ↦ (mem_erase.mp hi).1 (Fin.ext h)
        rw [hdist i (center Bp)]; simp only [hne, ↓reduceIte]; split_ifs <;> norm_num).mp
      (h1sum.trans hBp_eq.symm) v (mem_erase.mpr ⟨hvc, hvB⟩)
    have hne : v.val ≠ (center Bp).val := fun h ↦ hvc (Fin.ext h)
    rw [hdist v (center Bp)] at hv_eq; simp only [hne, ↓reduceIte] at hv_eq
    by_cases hadj : adj v.val (center Bp).val = true
    · exact hadj
    · simp [hadj] at hv_eq

private lemma exists_kMedian_le_of_dominating {N k : ℕ} {dist : List (List ℚ)}
    {adj : ℕ → ℕ → Bool}
    (hdist : ∀ i j : Fin N, distEntry dist i.val j.val =
      if i.val = j.val then 0 else if adj i.val j.val = true then 1 else 2)
    {Dom : Finset (Fin N)} (hDom_card : Dom.card = k)
    (hdom_all : ∀ v : Fin N, ∃ d ∈ Dom, v = d ∨ adj v.val d.val = true) :
    ∃ P : Finpartition (univ : Finset (Fin N)), P.parts.card = k ∧
      ∑ B ∈ P.parts.attach, B.val.inf' (P.nonempty_of_mem_parts B.property)
        (fun c ↦ ∑ i ∈ B.val, distEntry dist i.val c.val) ≤ ((N - k : ℕ) : ℚ) := by
  by_cases hN0 : N = 0
  · have hDom_emp : Dom = ∅ := eq_empty_iff_forall_notMem.mpr fun v _ ↦ Fin.elim0 (hN0 ▸ v)
    have hk0 : k = 0 := by rw [← hDom_card, hDom_emp, card_empty]
    have hemp : (univ : Finset (Fin N)) = ⊥ :=
      card_eq_zero.mp (by rw [card_univ, Fintype.card_fin, hN0])
    let P : Finpartition (univ : Finset (Fin N)) := (Finpartition.empty _).copy hemp.symm
    have hPparts : P.parts = ∅ := by simp [P]
    have hattach : P.parts.attach = ∅ := card_eq_zero.mp (by rw [card_attach, hPparts, card_empty])
    refine ⟨P, by rw [hPparts, card_empty, hk0], by rw [hattach, sum_empty, hN0, hk0]; norm_num⟩
  · have hNpos : 0 < N := Nat.pos_of_ne_zero hN0
    let eDom : Dom ≃ Fin k := Dom.equivFin.trans (finCongr hDom_card)
    let αFin (v : Fin N) : Dom :=
      if hv : v ∈ Dom then ⟨v, hv⟩
      else ⟨Classical.choose (hdom_all v), (Classical.choose_spec (hdom_all v)).1⟩
    let cOf (a : ℕ) : Fin N := if ha : a < k then (eDom.symm ⟨a, ha⟩).val else ⟨0, hNpos⟩
    have hα_self : ∀ d : Dom, αFin d.val = d := fun d ↦ by simp [αFin, d.property]
    have hα_dist : ∀ v : Fin N, v ≠ (αFin v).val → distEntry dist v.val (αFin v).val.val = 1 := by
      intro v hne
      have hvnot : v ∉ Dom := fun hv ↦ hne (by simp [αFin, hv])
      have hαeq : (αFin v).val = Classical.choose (hdom_all v) := by simp [αFin, hvnot]
      have hspec := (Classical.choose_spec (hdom_all v)).2
      rw [hαeq] at hne ⊢
      rcases hspec with hEq | hadj
      · exact (hne hEq).elim
      · rw [hdist v (Classical.choose (hdom_all v))]
        simp [Fin.val_ne_of_ne hne, hadj]
    obtain ⟨P, hPcard, hPclusters⟩ := exists_finpartition_of_assign
      (fun v : Fin N ↦ (eDom (αFin v)).val) cOf (fun v ↦ (eDom (αFin v)).isLt) fun a ha ↦ by
        dsimp [cOf]; rw [dite_lt_pos ha, hα_self (eDom.symm ⟨a, ha⟩), eDom.apply_symm_apply]
    refine ⟨P, hPcard, ?_⟩
    have hsum_parts : ∑ B ∈ P.parts.attach, (B.val.card - 1 : ℕ) = N - k :=
      sum_finpartition_card_sub_one P hPcard
    have hpart_le : ∀ B ∈ P.parts.attach,
        B.val.inf' (P.nonempty_of_mem_parts B.property)
          (fun c ↦ ∑ i ∈ B.val, distEntry dist i.val c.val) ≤ ((B.val.card - 1 : ℕ) : ℚ) := by
      intro B _
      obtain ⟨a, ha, hdB, hmemB⟩ := hPclusters B.val B.property
      let d : Fin N := cOf a
      have hd_eq : d = (eDom.symm ⟨a, ha⟩).val := by dsimp [d, cOf]; rw [dite_lt_pos ha]
      have hsum_d : ((B.val.card - 1 : ℕ) : ℚ) = ∑ i ∈ B.val, distEntry dist i.val d.val := by
        have hd0 : distEntry dist d.val d.val = 0 := by rw [hdist d d]; simp
        rw [← sum_erase_add _ _ hdB, hd0, add_zero]
        have h1 : ∀ i ∈ B.val.erase d, distEntry dist i.val d.val = 1 := fun i hi ↦ by
          obtain ⟨hid, hiB⟩ := mem_erase.mp hi
          have hαi : (αFin i).val = d := by
            have hfin : eDom (αFin i) = ⟨a, ha⟩ := Fin.ext (hmemB i hiB)
            rw [hd_eq, ← eDom.symm_apply_apply (αFin i), hfin]
          rw [← hαi]; exact hα_dist i fun hEq ↦ hid (hEq.trans hαi)
        rw [sum_congr rfl h1, sum_const, card_erase_of_mem hdB, nsmul_eq_mul, mul_one]
      rw [hsum_d]; exact inf'_le (fun c : Fin N ↦ ∑ i ∈ B.val, distEntry dist i.val c.val) hdB
    exact (sum_le_sum hpart_le).trans_eq (by exact_mod_cast hsum_parts)

/-! ### 4. Reduction from Canonical `ExactThreeCover` to `MetricKMedian` -/

/-- Fixed accepted `MetricKMedian` instance (`n = 1, k = 1, bound = 0`). -/
def yesInstance : MetricKMedianInstance := ⟨1, [[0]], 1, 0⟩

private theorem yesInstance_mem : yesInstance ∈ MetricKMedian := by
  change IsMetricMatrix 1 [[0]] ∧
    ∃ P : Finpartition (univ : Finset (Fin 1)), P.parts.card = 1 ∧
      ∑ C ∈ P.parts.attach, C.val.inf' (P.nonempty_of_mem_parts C.property)
        (fun c ↦ ∑ i ∈ C.val, distEntry [[0]] i.val c.val) ≤ 0
  refine ⟨⟨fun i j ↦ ?_, fun i j ↦ ?_, fun i j ↦ ?_, fun i j l ↦ ?_⟩, ?_⟩
  · fin_cases i; fin_cases j; simp [distEntry]
  · fin_cases i; fin_cases j; simp [distEntry]
  · fin_cases i; fin_cases j; simp [distEntry]
  · fin_cases i; fin_cases j; fin_cases l; simp [distEntry]
  · obtain ⟨P, hPparts⟩ : ∃ P : Finpartition (univ : Finset (Fin 1)), P.parts = {univ} :=
      ⟨Finpartition.indiscrete (univ_nonempty_iff.mpr inferInstance).ne_empty, rfl⟩
    refine ⟨P, by rw [hPparts, card_singleton], sum_nonpos fun C _ ↦ ?_⟩
    obtain ⟨c₀, hc₀⟩ := P.nonempty_of_mem_parts C.property
    have h0 : ∑ i ∈ C.val, distEntry [[0]] i.val c₀.val = 0 :=
      sum_eq_zero fun i _ ↦ by fin_cases i; fin_cases c₀; rfl
    exact (inf'_le (fun c : Fin 1 ↦ ∑ i ∈ C.val, distEntry [[0]] i.val c.val) hc₀).trans_eq h0

/-- Fixed rejected `MetricKMedian` instance (`n = 2` at distance `1`, `k = 1`, `bound = 0`). -/
def noInstance : MetricKMedianInstance := ⟨2, [[0, 1], [1, 0]], 1, 0⟩

private theorem noInstance_notMem : noInstance ∉ MetricKMedian := by
  change ¬(IsMetricMatrix 2 [[0, 1], [1, 0]] ∧
    ∃ P : Finpartition (univ : Finset (Fin 2)), P.parts.card = 1 ∧
      ∑ C ∈ P.parts.attach, C.val.inf' (P.nonempty_of_mem_parts C.property)
        (fun c ↦ ∑ i ∈ C.val, distEntry [[0, 1], [1, 0]] i.val c.val) ≤ 0)
  rintro ⟨_, P, hPcard, hcost⟩
  obtain ⟨C, hCP⟩ := card_eq_one.mp hPcard
  have hCuniv : C = (univ : Finset (Fin 2)) := by
    have hs := P.sup_parts; rw [hCP, sup_singleton, id_eq] at hs; exact hs
  have hU_mem : (univ : Finset (Fin 2)) ∈ P.parts := hCuniv ▸ (hCP ▸ mem_singleton_self C)
  have hle_sum := single_le_sum (f := fun B : P.parts ↦
      B.val.inf' (P.nonempty_of_mem_parts B.property)
        (fun c ↦ ∑ i ∈ B.val, distEntry [[0, 1], [1, 0]] i.val c.val))
    (fun B _ ↦ Finset.le_inf' (P.nonempty_of_mem_parts B.property) _ fun c _ ↦ sum_nonneg fun i _ ↦
      by fin_cases i <;> fin_cases c <;> norm_num [distEntry])
    (mem_attach P.parts ⟨univ, hU_mem⟩)
  have hinf1 : (1 : ℚ) ≤ (univ : Finset (Fin 2)).inf' (P.nonempty_of_mem_parts hU_mem)
      (fun c ↦ ∑ i ∈ (univ : Finset (Fin 2)), distEntry [[0, 1], [1, 0]] i.val c.val) :=
    Finset.le_inf' (P.nonempty_of_mem_parts hU_mem) _ fun c _ ↦ by
      rw [Fin.sum_univ_two]; fin_cases c <;> norm_num [distEntry]
  linarith

private def x3cRawAdj (I : ExactThreeCoverInstance) (a b : ℕ) : Bool :=
  let r := I.triples.length; let u := I.numElts
  (decide (a = 0) && decide (b = 1)) ||
  (decide (a = 0) && decide (2 ≤ b) && decide (b < 2 + r)) ||
  (decide (2 ≤ a) && decide (a < 2 + r) && decide (2 + r ≤ b) && decide (b < 2 + r + u) &&
    (decide (b - (2 + r) = tripleA1 I (a - 2)) ||
     decide (b - (2 + r) = tripleA2 I (a - 2)) ||
     decide (b - (2 + r) = tripleA3 I (a - 2))))

private def x3cAdj (I : ExactThreeCoverInstance) (i j : ℕ) : Bool :=
  x3cRawAdj I i j || x3cRawAdj I j i

private def x3cDistMatrix (I : ExactThreeCoverInstance) : List (List ℚ) :=
  let N := 2 + I.triples.length + I.numElts
  (List.range N).map fun i ↦ (List.range N).map fun j ↦
    if decide (i = j) then (0 : ℚ) else if x3cAdj I i j then (1 : ℚ) else (2 : ℚ)

/-- Polynomial-time reduction from canonical `ExactThreeCoverInstance` to `MetricKMedian`. -/
def fromThreeExactCover (I : ExactThreeCoverInstance) : MetricKMedianInstance :=
  if !(decide I.IsWellFormed) then noInstance
  else if decide (I.numElts = 0) then yesInstance
  else
    let m := I.numElts / 3
    let N := 2 + I.triples.length + I.numElts
    ⟨N, x3cDistMatrix I, m + 1, ((N - (m + 1) : ℕ) : ℚ)⟩

private lemma x3cRawAdj_eq_true_iff (I : ExactThreeCoverInstance) (a b : ℕ) :
    x3cRawAdj I a b = true ↔
      (a = 0 ∧ b = 1) ∨
      (a = 0 ∧ 2 ≤ b ∧ b < 2 + I.triples.length) ∨
      (2 ≤ a ∧ a < 2 + I.triples.length ∧ 2 + I.triples.length ≤ b ∧
        b < 2 + I.triples.length + I.numElts ∧
        (b - (2 + I.triples.length) = tripleA1 I (a - 2) ∨
         b - (2 + I.triples.length) = tripleA2 I (a - 2) ∨
         b - (2 + I.triples.length) = tripleA3 I (a - 2))) := by
  unfold x3cRawAdj
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, or_assoc, and_assoc]

private lemma distEntry_x3cDistMatrix (I : ExactThreeCoverInstance) {i j : ℕ}
    (hi : i < 2 + I.triples.length + I.numElts) (hj : j < 2 + I.triples.length + I.numElts) :
    distEntry (x3cDistMatrix I) i j =
      if i = j then 0 else if x3cAdj I i j = true then 1 else 2 := by
  unfold distEntry x3cDistMatrix
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi,
    Option.map_some, Option.getD_some, List.getElem?_range hj]
  by_cases hij : i = j <;> simp [hij]

private lemma isMetricMatrix_x3cDistMatrix (I : ExactThreeCoverInstance) :
    IsMetricMatrix (2 + I.triples.length + I.numElts) (x3cDistMatrix I) := by
  refine ⟨fun i j ↦ ?_, fun i j ↦ ?_, fun i j ↦ ?_, fun i j l ↦ ?_⟩
  · rw [distEntry_x3cDistMatrix I i.isLt j.isLt]; split_ifs <;> norm_num
  · rw [distEntry_x3cDistMatrix I i.isLt j.isLt]
    split_ifs with h1
    · exact ⟨fun _ ↦ Fin.ext h1, fun _ ↦ rfl⟩
    · exact ⟨fun h ↦ by norm_num at h, fun h ↦ (h1 (congrArg Fin.val h)).elim⟩
    · exact ⟨fun h ↦ by norm_num at h, fun h ↦ (h1 (congrArg Fin.val h)).elim⟩
  · rw [distEntry_x3cDistMatrix I i.isLt j.isLt, distEntry_x3cDistMatrix I j.isLt i.isLt]
    by_cases hij : i.val = j.val
    · simp [hij]
    · simp [hij, Ne.symm hij, x3cAdj, Bool.or_comm]
  · by_cases hil : i = l
    · subst hil; rw [distEntry_x3cDistMatrix I i.isLt i.isLt]; simp only [↓reduceIte]
      have h1 : 0 ≤ distEntry (x3cDistMatrix I) i.val j.val := by
        rw [distEntry_x3cDistMatrix I i.isLt j.isLt]; split_ifs <;> norm_num
      have h2 : 0 ≤ distEntry (x3cDistMatrix I) j.val i.val := by
        rw [distEntry_x3cDistMatrix I j.isLt i.isLt]; split_ifs <;> norm_num
      linarith
    by_cases hij : i = j
    · subst hij; rw [distEntry_x3cDistMatrix I i.isLt i.isLt]; simp
    by_cases hjl : j = l
    · subst hjl; rw [distEntry_x3cDistMatrix I j.isLt j.isLt]; simp
    have hle2 : distEntry (x3cDistMatrix I) i.val l.val ≤ 2 := by
      rw [distEntry_x3cDistMatrix I i.isLt l.isLt]; split_ifs <;> norm_num
    have hge1_a : 1 ≤ distEntry (x3cDistMatrix I) i.val j.val := by
      rw [distEntry_x3cDistMatrix I i.isLt j.isLt]; simp only [Fin.val_ne_of_ne hij, ↓reduceIte]
      split_ifs <;> norm_num
    have hge1_b : 1 ≤ distEntry (x3cDistMatrix I) j.val l.val := by
      rw [distEntry_x3cDistMatrix I j.isLt l.isLt]; simp only [Fin.val_ne_of_ne hjl, ↓reduceIte]
      split_ifs <;> norm_num
    linarith

private theorem computableInPolyTime_fromThreeExactCover :
    ComputableInPolyTime encodeExactThreeCover encMetricKMedian fromThreeExactCover := by
  have hu := computableInPolyTime_numElts_exactThreeCover
  have hr := computableInPolyTime_numTriples_exactThreeCover
  have hwf := computableInPolyTime_isWellFormed_exactThreeCover
  have hN := padd (padd (pconst 2) hr) hu
  have hk := padd (pdiv hu (pconst 3)) (pconst 1)
  have hbound : ComputableInPolyTime encodeExactThreeCover encRat
      (fun I ↦ (((2 + I.triples.length + I.numElts) - (I.numElts / 3 + 1) : ℕ) : ℚ)) := by
    have hzz := (((psub hN hk).comp computableInPolyTime_unary_to_binary).comp
      computableInPolyTime_natCast_int).comp computableInPolyTime_intToNatCode
    exact computableInPolyTime_of_raw
      (((hzz.prodMk (pconst [1])).comp computableInPolyTime_cons_binNatList).comp
        computableInPolyTime_encodeBinaryNatList_raw) fun I ↦ congrArg encodeBinaryNatList (by
          simp [ratToNats])
  let E1 := encodeProdList encodeExactThreeCover unaryUnit
  let E2 := encodeProdList E1 unaryUnit
  have hrawAdj {fa fb : (ExactThreeCoverInstance × ℕ) × ℕ → ℕ}
      (hfa : ComputableInPolyTime E2 unaryUnit fa)
      (hfb : ComputableInPolyTime E2 unaryUnit fb) :
      ComputableInPolyTime E2 encodeBool (fun q ↦ x3cRawAdj q.1.1 (fa q) (fb q)) := by
    have hI2 : ComputableInPolyTime E2 encodeExactThreeCover (fun q ↦ q.1.1) := pfst.comp pfst
    have hr2 := hI2.comp hr
    have hu2 := hI2.comp hu
    have h2r := padd (pconst 2) hr2
    have h2ru := padd h2r hu2
    have hsubA := psub hfa (pconst 2)
    have hsubB := psub hfb h2r
    have ha1 := (hI2.prodMk hsubA).comp computableInPolyTime_tripleA1
    have ha2 := (hI2.prodMk hsubA).comp computableInPolyTime_tripleA2
    have ha3 := (hI2.prodMk hsubA).comp computableInPolyTime_tripleA3
    exact (((peq hfa (pconst 0)).and (peq hfb (pconst 1))).or
      (((peq hfa (pconst 0)).and (ple (pconst 2) hfb)).and (plt hfb h2r))).or
      (((((ple (pconst 2) hfa).and (plt hfa h2r)).and (ple h2r hfb)).and (plt hfb h2ru)).and
        (((peq hsubB ha1).or (peq hsubB ha2)).or (peq hsubB ha3)))
  have hcell : ComputableInPolyTime E2 encodeBinaryNatList
      (fun q ↦ ratToNats (if decide (q.1.2 = q.2) then (0 : ℚ)
        else if x3cAdj q.1.1 q.1.2 q.2 then (1 : ℚ) else (2 : ℚ))) :=
    (ComputableInPolyTime.ite (peq (pfst.comp psnd) psnd) (pconst (ratToNats 0))
      (ComputableInPolyTime.ite ((hrawAdj (pfst.comp psnd) psnd).or
        (hrawAdj psnd (pfst.comp psnd)))
        (pconst (ratToNats 1)) (pconst (ratToNats 2)))).of_eq fun q ↦ by
      dsimp only [Function.comp_apply, x3cAdj]
      by_cases h1 : q.1.2 = q.2
      · simp [h1]
      · simp only [decide_eq_false h1, Bool.false_eq_true, ↓reduceIte]
        have hite : ∀ b : Bool,
            (if b = true then ratToNats 1 else ratToNats 2) =
              ratToNats (if b = true then 1 else 2) := fun b ↦ by cases b <;> rfl
        exact hite _
  have hrow : ComputableInPolyTime E1 (id : List Bool → List Bool)
      (fun p ↦ encRatList ((List.range (2 + p.1.triples.length + p.1.numElts)).map fun j ↦
        if decide (p.2 = j) then (0 : ℚ) else if x3cAdj p.1 p.2 j then (1 : ℚ) else (2 : ℚ))) :=
    ((computableInPolyTime_build_flatMap_binNatList (pfst.comp hN) hcell).comp
      computableInPolyTime_encodeBinaryNatList_raw).of_eq fun p ↦ congrArg encodeBinaryNatList (by
        dsimp only [Function.comp_apply]; rw [List.flatMap_map])
  have hmatF : ComputableInPolyTime encodeExactThreeCover encRatMatFramed
      (fun I ↦ x3cDistMatrix I) :=
    computableInPolyTime_of_raw (computableInPolyTime_framedBoolLists_build hN hrow) fun I ↦ by
      dsimp only [Function.comp_apply, encRatMatFramed, x3cDistMatrix]
      rw [List.map_map]; rfl
  have hcore : ComputableInPolyTime encodeExactThreeCover encMetricKMedian
      (fun I ↦ ⟨2 + I.triples.length + I.numElts, x3cDistMatrix I, I.numElts / 3 + 1,
        (((2 + I.triples.length + I.numElts) - (I.numElts / 3 + 1) : ℕ) : ℚ)⟩) :=
    computableInPolyTime_of_raw
      (((hN.prodMk (hmatF.prodMk
          ((hk.comp computableInPolyTime_unary_to_binary).prodMk hbound))).comp
        hasCslib_mkmRaw.to_cslib).comp (computableInPolyTime_encode_raw encMKMEmb))
      fun _ ↦ by
        dsimp only [Function.comp_apply, id_eq]; exact (encMetricKMedian_eq_raw ⟨_, _, _, _⟩).symm
  exact (ComputableInPolyTime.ite hwf.not (pconst noInstance)
    (ComputableInPolyTime.ite (peq hu (pconst 0)) (pconst yesInstance) hcore)).of_eq fun _ ↦ rfl

theorem fromThreeExactCover_mem_iff (I : ExactThreeCoverInstance) :
    fromThreeExactCover I ∈ MetricKMedian ↔ I ∈ exactThreeCoverLanguage := by
  unfold fromThreeExactCover
  rw [mem_exactThreeCoverLanguage_iff]
  by_cases hwf : I.IsWellFormed
  · simp only [decide_eq_true hwf, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    by_cases hu0 : I.numElts = 0
    · simp only [decide_eq_true hu0, ↓reduceIte]
      refine ⟨fun _ ↦ ⟨hwf, ∅, empty_subset _, fun x ↦ Fin.elim0 (hu0 ▸ x)⟩,
        fun _ ↦ yesInstance_mem⟩
    · simp only [decide_eq_false hu0, Bool.false_eq_true, ↓reduceIte]
      set m := I.numElts / 3
      have hUm : I.numElts = 3 * m := (Nat.mul_div_cancel' hwf.1).symm
      set r := I.triples.length
      set N := 2 + r + I.numElts
      have hdist_fn : ∀ i j : Fin N,
          distEntry (x3cDistMatrix I) i.val j.val =
            if i.val = j.val then 0 else if x3cAdj I i.val j.val = true then 1 else 2 :=
        fun i j ↦ distEntry_x3cDistMatrix I i.isLt j.isLt
      constructor
      · rintro ⟨_, P, hPcard, hcost⟩
        obtain ⟨Dom, hDom_card, hdom_all⟩ := exists_dominating_of_kMedian_le hdist_fn hPcard hcost
        refine ⟨hwf, ?_⟩
        let h0 : Fin N := ⟨0, by omega⟩
        let p1 : Fin N := ⟨1, by omega⟩
        have hp1_dom : h0 ∈ Dom ∨ p1 ∈ Dom := by
          rcases hdom_all p1 with hp | ⟨d, hd, hadj⟩
          · exact Or.inr hp
          · have hd0 : d.val = 0 := by
              unfold x3cAdj at hadj
              rw [Bool.or_eq_true, x3cRawAdj_eq_true_iff, x3cRawAdj_eq_true_iff] at hadj
              rcases hadj with (⟨h1, _⟩ | ⟨h1, _, _⟩ | ⟨h1, _, _, _, _⟩) |
                (⟨h1, _⟩ | ⟨_, h1, _⟩ | ⟨_, _, h1, _, _⟩) <;> (dsimp [p1] at *; omega)
            have hd_eq : d = h0 := Fin.ext hd0
            exact Or.inl (hd_eq ▸ hd)
        let Dom' : Finset (Fin N) := (Dom.erase h0).erase p1
        have hDom'_le : Dom'.card ≤ m := by
          have hDom_m : Dom.card = m + 1 := hDom_card
          have hp1_ne_h0 : p1 ≠ h0 := fun h ↦ by
            have := congrArg Fin.val h; dsimp [p1, h0] at this; omega
          dsimp only [Dom']
          rcases hp1_dom with hh0 | hp1
          · have := card_erase_add_one hh0
            have := card_erase_le (s := Dom.erase h0) (a := p1); omega
          · have hp1' : p1 ∈ Dom.erase h0 := mem_erase.mpr ⟨hp1_ne_h0, hp1⟩
            have := card_erase_add_one hp1'; have := card_erase_le (s := Dom) (a := h0); omega
        let elemSet (w : Fin N) : Finset (Fin I.numElts) :=
          univ.filter fun t ↦ w.val = 2 + r + t.val ∨ x3cAdj I (2 + r + t.val) w.val = true
        have hcover_U : (univ : Finset (Fin I.numElts)) ⊆ Dom'.biUnion elemSet := by
          intro t _; rw [mem_biUnion]
          let xt : Fin N := ⟨2 + r + t.val, by omega⟩
          rcases hdom_all xt with hxt | ⟨d, hd, hadj⟩
          · refine ⟨xt, mem_erase.mpr ⟨fun h ↦ ?_, mem_erase.mpr ⟨fun h ↦ ?_, hxt⟩⟩,
              by simp [elemSet, xt]⟩
            · have := congrArg Fin.val h; dsimp [xt, p1] at this; omega
            · have := congrArg Fin.val h; dsimp [xt, h0] at this; omega
          · have hd_ge2 : 2 ≤ d.val := by
              unfold x3cAdj at hadj
              rw [Bool.or_eq_true, x3cRawAdj_eq_true_iff, x3cRawAdj_eq_true_iff] at hadj
              rcases hadj with (⟨h1, _⟩ | ⟨h1, _, _⟩ | ⟨_, h1, _, _, _⟩) |
                (⟨_, h1⟩ | ⟨_, _, h1⟩ | ⟨h1, _, _, _, _⟩) <;> (dsimp [xt] at *; omega)
            refine ⟨d, mem_erase.mpr ⟨fun h ↦ ?_, mem_erase.mpr ⟨fun h ↦ ?_, hd⟩⟩,
              by simp [elemSet, xt, hadj]⟩
            · have := congrArg Fin.val h; dsimp [p1] at this; omega
            · have := congrArg Fin.val h; dsimp [h0] at this; omega
        have hcard_elemSet : ∀ w ∈ Dom', (elemSet w).card ≤ 3 ∧
            ((elemSet w).card = 3 → 2 ≤ w.val ∧ w.val < 2 + r) := by
          intro w hw
          have hw2 : 2 ≤ w.val := by
            have : w.val ≠ 1 := fun h ↦ (mem_erase.mp hw).1 (Fin.ext h)
            have : w.val ≠ 0 := fun h ↦ (mem_erase.mp (mem_erase.mp hw).2).1 (Fin.ext h)
            omega
          by_cases hwr : w.val < 2 + r
          · refine ⟨?_, fun _ ↦ ⟨hw2, hwr⟩⟩
            have hidx : w.val - 2 < I.triples.length := by omega
            let tw := I.triples[w.val - 2]'hidx
            have htw_wf : tw.WellFormed I.numElts := hwf.2 tw (List.getElem_mem hidx)
            have hsub : elemSet w ⊆ tw.toFinset I.numElts := fun t ht ↦ by
              simp only [elemSet, mem_filter, mem_univ, true_and] at ht
              rcases ht with hEq | hadj
              · omega
              · unfold x3cAdj at hadj
                rw [Bool.or_eq_true, x3cRawAdj_eq_true_iff, x3cRawAdj_eq_true_iff] at hadj
                rcases hadj with (⟨h1, _⟩ | ⟨h1, _, _⟩ | ⟨_, h2, _, _, _⟩) |
                  (⟨_, h2⟩ | ⟨_, _, h2⟩ | ⟨_, _, _, _, hmem⟩) <;> try omega
                rw [Nat.add_sub_cancel_left] at hmem
                rw [ExactThreeCoverTriple.mem_toFinset_iff]
                simpa [tripleA1, tripleA2, tripleA3, List.getElem?_eq_getElem hidx, tw] using hmem
            calc (elemSet w).card ≤ (tw.toFinset I.numElts).card := card_le_card hsub
              _ = 3 := ExactThreeCoverTriple.card_toFinset_of_wellFormed htw_wf
          · have hsingle : elemSet w = {⟨w.val - (2 + r), by omega⟩} := by
              ext t; simp only [elemSet, mem_filter, mem_univ, true_and, mem_singleton, Fin.ext_iff]
              refine ⟨fun h ↦ ?_, fun h ↦ Or.inl (by omega)⟩
              rcases h with hEq | hadj
              · omega
              · unfold x3cAdj at hadj
                rw [Bool.or_eq_true, x3cRawAdj_eq_true_iff, x3cRawAdj_eq_true_iff] at hadj
                rcases hadj with (⟨h1, _⟩ | ⟨h1, _, _⟩ | ⟨_, h2, _, _, _⟩) |
                  (⟨h1, _⟩ | ⟨h1, _, _⟩ | ⟨_, h2, _, _, _⟩) <;> omega
            rw [hsingle, card_singleton]; exact ⟨by decide, fun h ↦ by omega⟩
        have hsum_3m : 3 * m ≤ ∑ w ∈ Dom', (elemSet w).card := by
          calc 3 * m = (univ : Finset (Fin I.numElts)).card := by simp [Fintype.card_fin, hUm]
            _ ≤ (Dom'.biUnion elemSet).card := card_le_card hcover_U
            _ ≤ ∑ w ∈ Dom', (elemSet w).card := card_biUnion_le
        have hsum_ub : ∑ w ∈ Dom', (elemSet w).card ≤ Dom'.card * 3 :=
          (sum_le_sum fun w hw ↦ (hcard_elemSet w hw).1).trans_eq (by simp)
        have hDom'_eq : Dom'.card = m := by have := hsum_3m.trans hsum_ub; omega
        have hsum_eq3 : ∑ w ∈ Dom', (elemSet w).card = ∑ _w ∈ Dom', 3 :=
          le_antisymm (sum_le_sum fun w hw ↦ (hcard_elemSet w hw).1)
            (by simpa [hDom'_eq, Nat.mul_comm] using hsum_3m)
        have hall_triple : ∀ w ∈ Dom', 2 ≤ w.val ∧ w.val < 2 + r := fun w hw ↦
          (hcard_elemSet w hw).2 ((sum_eq_sum_iff_of_le (fun z hz ↦
            (hcard_elemSet z hz).1)).mp hsum_eq3 w hw)
        have hbi_eq : (Dom'.biUnion elemSet).card = ∑ w ∈ Dom', (elemSet w).card :=
          le_antisymm card_biUnion_le (by
            calc ∑ w ∈ Dom', (elemSet w).card = 3 * m := by
                  rw [hsum_eq3, sum_const, smul_eq_mul, hDom'_eq, Nat.mul_comm]
              _ = (univ : Finset (Fin I.numElts)).card := by simp [Fintype.card_fin, hUm]
              _ ≤ (Dom'.biUnion elemSet).card := card_le_card hcover_U)
        have hpw_disj : (Dom' : Set (Fin N)).PairwiseDisjoint elemSet := by
          intro w₁ hw₁ w₂ hw₂ hne
          refine Finset.disjoint_left.mpr fun t ht1 ht2 ↦ ?_
          have hsub_u : Dom'.biUnion elemSet ⊆
              (Dom'.erase w₁).biUnion elemSet ∪ (elemSet w₁).erase t := fun s hs ↦ by
            obtain ⟨w, hw, hsw⟩ := mem_biUnion.mp hs
            by_cases hww₁ : w = w₁
            · subst hww₁
              by_cases hst : s = t
              · subst hst
                exact mem_union_left _ (mem_biUnion.mpr ⟨w₂, mem_erase.mpr ⟨hne.symm, hw₂⟩, ht2⟩)
              · exact mem_union_right _ (mem_erase.mpr ⟨hst, hsw⟩)
            · exact mem_union_left _ (mem_biUnion.mpr ⟨w, mem_erase.mpr ⟨hww₁, hw⟩, hsw⟩)
          have hlt : (Dom'.biUnion elemSet).card < ∑ w ∈ Dom', (elemSet w).card := by
            have := sum_erase_add Dom' (fun w ↦ (elemSet w).card) hw₁
            have := card_erase_add_one ht1
            calc (Dom'.biUnion elemSet).card ≤
                  ((Dom'.erase w₁).biUnion elemSet ∪ (elemSet w₁).erase t).card :=
                    card_le_card hsub_u
              _ ≤ ((Dom'.erase w₁).biUnion elemSet).card + ((elemSet w₁).erase t).card :=
                  card_union_le _ _
              _ ≤ (∑ w ∈ Dom'.erase w₁, (elemSet w).card) + ((elemSet w₁).erase t).card :=
                  Nat.add_le_add_right card_biUnion_le _
              _ < ∑ w ∈ Dom', (elemSet w).card := by omega
          exact (hlt.ne hbi_eq).elim
        have helemSet_eq : ∀ (w : Fin N) (hw : w ∈ Dom'),
            elemSet w =
              (I.triples[w.val - 2]'(by have := hall_triple w hw; omega)).toFinset I.numElts :=
          fun w hw ↦ by
            obtain ⟨hw_lo, hw_hi⟩ := hall_triple w hw
            have hidx : w.val - 2 < I.triples.length := by omega
            ext t; simp only [elemSet, mem_filter, mem_univ, true_and,
              ExactThreeCoverTriple.mem_toFinset_iff]
            constructor
            · rintro (hEq | hadj)
              · omega
              · unfold x3cAdj at hadj
                rw [Bool.or_eq_true, x3cRawAdj_eq_true_iff, x3cRawAdj_eq_true_iff] at hadj
                rcases hadj with (⟨h1, _⟩ | ⟨h1, _, _⟩ | ⟨_, h2, _, _, _⟩) |
                  (⟨_, h2⟩ | ⟨_, _, h2⟩ | ⟨_, _, _, _, hmem⟩) <;> try omega
                rw [Nat.add_sub_cancel_left] at hmem
                simpa [tripleA1, tripleA2, tripleA3, List.getElem?_eq_getElem hidx] using hmem
            · intro ht
              right; unfold x3cAdj
              rw [Bool.or_eq_true, x3cRawAdj_eq_true_iff, x3cRawAdj_eq_true_iff]
              right; right; right
              refine ⟨hw_lo, hw_hi, by omega, by omega, ?_⟩
              rw [Nat.add_sub_cancel_left]
              simpa [tripleA1, tripleA2, tripleA3, List.getElem?_eq_getElem hidx] using ht
        let C : Finset (Finset (Fin I.numElts)) := Dom'.image elemSet
        refine ⟨C, (ExactThreeCoverInstance.isExactCover_iff_pairwiseDisjoint_biUnion I C).mpr
          ⟨?_, ?_, ?_⟩⟩
        · intro S hS
          obtain ⟨w, hw, rfl⟩ := mem_image.mp hS
          rw [ExactThreeCoverInstance.mem_collection_iff]
          have hidx : w.val - 2 < I.triples.length := by have := hall_triple w hw; omega
          exact ⟨I.triples[w.val - 2]'hidx, List.getElem_mem hidx, (helemSet_eq w hw).symm⟩
        · intro S₁ hS₁ S₂ hS₂ hne
          obtain ⟨w₁, hw₁, rfl⟩ := mem_image.mp hS₁
          obtain ⟨w₂, hw₂, rfl⟩ := mem_image.mp hS₂
          exact hpw_disj hw₁ hw₂ (fun h ↦ hne (h ▸ rfl))
        · apply Finset.Subset.antisymm (Finset.subset_univ _)
          intro t ht
          obtain ⟨w, hw, htw⟩ := mem_biUnion.mp (hcover_U ht)
          exact mem_biUnion.mpr ⟨elemSet w, mem_image_of_mem _ hw, htw⟩
      · rintro ⟨_, C, hEC⟩
        have hCcard : C.card = m := by
          have := ExactThreeCoverInstance.IsWellFormed.card_cover_mul_three hwf hEC; omega
        refine ⟨isMetricMatrix_x3cDistMatrix I, ?_⟩
        have hj_of_mem : ∀ S ∈ C, ∃ (j : ℕ) (hj : j < r),
            (I.triples[j]'hj).toFinset I.numElts = S := fun S hSC ↦ by
          obtain ⟨t, ht, rfl⟩ := ExactThreeCoverInstance.mem_collection_iff.mp (hEC.1 hSC)
          obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ht
          exact ⟨j, hj, rfl⟩
        choose jOf hjOf_lt hjOf_eq using hj_of_mem
        have hjOf_inj : ∀ (S₁ S₂ : C), jOf S₁.val S₁.property = jOf S₂.val S₂.property → S₁ = S₂ :=
          fun S₁ S₂ hEq ↦ Subtype.ext (by
            have h1 := hjOf_eq S₁.val S₁.property; have h2 := hjOf_eq S₂.val S₂.property
            rw [← h1, ← h2]; congr 2)
        let Dom : Finset (Fin N) :=
          insert ⟨0, by omega⟩ (C.attach.image fun S ↦ ⟨2 + jOf S.val S.property, by
            have := hjOf_lt S.val S.property; omega⟩)
        have hDom_card : Dom.card = m + 1 := by
          rw [card_insert_of_notMem (fun h ↦ by
            obtain ⟨S, _, hEq⟩ := mem_image.mp h
            have := congrArg Fin.val hEq; dsimp at this; omega),
            card_image_of_injective _ fun S₁ S₂ hEq ↦ hjOf_inj S₁ S₂ (by
              have := congrArg Fin.val hEq; dsimp at this; omega),
            card_attach, hCcard]
        have hdom_all : ∀ v : Fin N, ∃ d ∈ Dom, v = d ∨ x3cAdj I v.val d.val = true := by
          intro v
          by_cases hv0 : v.val = 0
          · exact ⟨⟨0, by omega⟩, mem_insert_self _ _, Or.inl (Fin.ext hv0)⟩
          by_cases hv1 : v.val = 1
          · refine ⟨⟨0, by omega⟩, mem_insert_self _ _, Or.inr ?_⟩
            unfold x3cAdj; rw [Bool.or_eq_true, x3cRawAdj_eq_true_iff, x3cRawAdj_eq_true_iff]
            exact Or.inr (Or.inl ⟨rfl, hv1⟩)
          by_cases hvr : v.val < 2 + r
          · refine ⟨⟨0, by omega⟩, mem_insert_self _ _, Or.inr ?_⟩
            unfold x3cAdj; rw [Bool.or_eq_true, x3cRawAdj_eq_true_iff, x3cRawAdj_eq_true_iff]
            exact Or.inr (Or.inr (Or.inl ⟨rfl, by omega, hvr⟩))
          · let x_elt : Fin I.numElts := ⟨v.val - (2 + r), by omega⟩
            obtain ⟨S, ⟨hSC, hxS⟩, _⟩ := hEC.2 x_elt
            let dS : Fin N := ⟨2 + jOf S hSC, by have := hjOf_lt S hSC; omega⟩
            refine ⟨dS, mem_insert_of_mem (mem_image_of_mem _ (mem_attach _ ⟨S, hSC⟩)), Or.inr ?_⟩
            unfold x3cAdj; rw [Bool.or_eq_true, x3cRawAdj_eq_true_iff, x3cRawAdj_eq_true_iff]
            have hjl := hjOf_lt S hSC
            right; right; right
            refine ⟨by dsimp [dS]; omega, by dsimp [dS]; omega, by omega, v.isLt, ?_⟩
            dsimp [dS]; rw [Nat.add_sub_cancel_left]
            rw [← hjOf_eq S hSC, ExactThreeCoverTriple.mem_toFinset_iff] at hxS
            simpa [tripleA1, tripleA2, tripleA3, List.getElem?_eq_getElem hjl, x_elt] using hxS
        exact exists_kMedian_le_of_dominating hdist_fn hDom_card hdom_all
  · simp only [decide_eq_false hwf, Bool.not_false, ↓reduceIte]
    exact ⟨fun h ↦ (noInstance_notMem h).elim, fun h ↦ (hwf h.1).elim⟩

end MetricKMedian

/-- Canonical `ExactThreeCover` reduces in polynomial time to `MetricKMedian`. -/
theorem polyTimeReducible_ThreeExactCover_MetricKMedian :
    PolyTimeManyOneReducible encodeExactThreeCover encMetricKMedian
      exactThreeCoverLanguage MetricKMedian :=
  polyTimeManyOneReducible_iff.mpr
    ⟨MetricKMedian.fromThreeExactCover, MetricKMedian.computableInPolyTime_fromThreeExactCover,
      fun I ↦ (MetricKMedian.fromThreeExactCover_mem_iff I).symm⟩

/-- `MetricKMedian` is `NP`-hard. -/
theorem MetricKMedian_npHard : IsNPHard encMetricKMedian MetricKMedian :=
  IsNPHard.of_threeSAT_reducible
    (polyTimeManyOneReducible_threeSAT_exactThreeCover.trans
      polyTimeReducible_ThreeExactCover_MetricKMedian)
/-- **Discrete Metric `k`-Median is `NP`-complete.** -/
theorem MetricKMedian_npComplete : IsNPComplete encMetricKMedian MetricKMedian :=
  isNPComplete_iff.mpr ⟨MetricKMedian.mem_NP, MetricKMedian_npHard⟩

end PaperLib.Computability.Complexity

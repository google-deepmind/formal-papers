/-
Copyright (c) 2026 The FormalPapers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Data.Rat.Defs
public import PaperLib.Computability.Complexity.Clique
public import PaperLib.Computability.Complexity.KarpReduction.Basic
public import PaperLib.Computability.Complexity.MinBisection
public import PaperLib.Computability.Complexity.PolynomialTime.CslibBridge
public import PaperLib.Computability.Complexity.PolynomialTime.ExtendedGCD

import Mathlib.Data.Finset.Card
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import PaperLib.Computability.Complexity.CookLevin.Reduction
import PaperLib.Computability.Complexity.IndependentSet
import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.BinaryArithmetic
import PaperLib.Computability.Complexity.PolynomialTime.BinaryDivision
import PaperLib.Computability.Complexity.PolynomialTime.BinaryNatList
import PaperLib.Computability.Complexity.PolynomialTime.Combinators
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import PaperLib.Computability.Complexity.PolynomialTime.SignedBinaryArithmetic
import PaperLib.Computability.Complexity.SimpleMinBisection

/-!
# Polynomial-Time Graph-Clustering Primitives and NP-Completeness of Bisection and Dense Subgraphs

Establishes polynomial-time primitives for rational list summation
(`computableInPolyTime_rat_listSum`), first-occurrence deduplication (`distinctNatList`), and
induced-subgraph connectivity (`graphConnectedBool`, `graphConnectedBool_eq_true_iff`,
`computableInPolyTime_graphConnectedBool`) on `SimpleGraph.FinGraph`, together with unconditional
NP-completeness proofs (under standard Lean axioms) for **Minimum Bisection (`MinimumBisection`)**
and **Fixed-Density Connected Subgraph (`FixedDensityConnectedSubgraph`)**.

## References

- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of
  NP-Completeness*, W. H. Freeman, San Francisco, 1979, ISBN 978-0-7167-1045-5.
- M. R. Garey, D. S. Johnson, and L. Stockmeyer, *Some simplified NP-complete graph problems*,
  Theoret. Comput. Sci. **1** (1976), no. 3, 237–267, doi:10.1016/0304-3975(76)90059-1.
- K. Holzapfel, S. Kosub, M. G. Maaß, and H. Täubig, *The complexity of detecting fixed-density
  clusters*, Discrete Appl. Math. **154** (2006), no. 11, 1547–1562,
  doi:10.1016/j.dam.2005.10.015.
-/

public section

namespace PaperLib.Computability.Complexity

open Finset _root_.Computability PaperLib.Computability PaperLib.Computability.PolyCombinators

/-! ### 1. Polynomial-Time Rational List Summation -/

/-- Canonical binary encoding of a rational number `q : ℚ` as `[intToNatCode q.num, q.den]`. -/
def encodeRat (q : ℚ) : List Bool :=
  encodeBinaryNatList [intToNatCode q.num, q.den]

/-- Canonical binary encoding of a list of rationals as a flat binary natural-number list. -/
def clusterEncodeRatList (l : List ℚ) : List Bool :=
  encodeBinaryNatList (l.flatMap fun q ↦ [intToNatCode q.num, q.den])

private def ratFlat (l : List ℚ) : List ℕ :=
  l.flatMap fun q ↦ [intToNatCode q.num, q.den]

private lemma length_ratFlat (l : List ℚ) : (ratFlat l).length = 2 * l.length := by
  induction l with
  | nil => rfl
  | cons _ _ ih =>
    simp only [ratFlat, List.flatMap_cons, List.length_append, List.length_cons,
      List.length_nil] at ih ⊢; omega

private lemma ratFlat_getD_num (l : List ℚ) {k : ℕ} (hk : k < l.length) :
    (ratFlat l).getD (2 * k) 0 = intToNatCode (l[k]'hk).num := by
  have h := getD_flatMap_const (f := fun q : ℚ ↦ [intToNatCode q.num, q.den]) (m := 2)
    (fun _ ↦ rfl) l 0 hk (by omega : 0 < 2)
  simpa [ratFlat, Nat.mul_comm] using h

private lemma ratFlat_getD_den (l : List ℚ) {k : ℕ} (hk : k < l.length) :
    (ratFlat l).getD (2 * k + 1) 0 = (l[k]'hk).den := by
  have h := getD_flatMap_const (f := fun q : ℚ ↦ [intToNatCode q.num, q.den]) (m := 2)
    (fun _ ↦ rfl) l 0 hk (by omega : 1 < 2)
  simpa [ratFlat, Nat.mul_comm] using h

private def ratSumStep (q : (List ℕ × ℕ) × List ℕ) : List ℕ :=
  let L := q.1.1; let k := q.1.2; let st := q.2
  let N := natCodeToInt (st.getD 0 0); let D := st.getD 1 1
  let a := natCodeToInt (L.getD (2 * k) 0); let b := L.getD (2 * k + 1) 1
  [intToNatCode (N * (b : ℤ) + a * (D : ℤ)), D * b]

private def ratSumAcc (L : List ℕ) (k : ℕ) : List ℕ :=
  iterNatList ratSumStep (fun _ ↦ [0, 1]) L k

private def ratSumReduce (L : List ℕ) : List ℕ :=
  let st := ratSumAcc L (L.length / 2)
  let N := natCodeToInt (st.getD 0 0); let D := st.getD 1 1
  let g := extGcdG N.natAbs D
  if decide (g = 0) then [0, 1] else [intToNatCode (N / (g : ℤ)), D / g]

private lemma ratSumAcc_spec (l : List ℚ) :
    ∀ k ≤ l.length,
      ∃ (N : ℤ) (D : ℕ),
        ratSumAcc (ratFlat l) k = [intToNatCode N, D] ∧
        0 < D ∧
        D ≤ ((l.take k).map Rat.den).prod ∧
        N.natAbs ≤ ((l.take k).map fun q ↦ q.num.natAbs).sum * D ∧
        (N : ℚ) / (D : ℚ) = (l.take k).sum := by
  intro k; induction k with
  | zero =>
    intro _
    exact ⟨0, 1, by simp [ratSumAcc, intToNatCode_zero], Nat.one_pos, by simp, by simp, by simp⟩
  | succ k ih =>
    intro hk
    obtain ⟨N, D, hst, hDpos, hDle, hNle, hsum⟩ := ih (Nat.le_of_succ_le hk)
    set q := l[k]'hk
    have h1 := ratFlat_getD_num l hk
    have h2 := ratFlat_getD_den l hk
    have h2' : (ratFlat l).getD (2 * k + 1) 1 = q.den := by
      have hlt : 2 * k + 1 < (ratFlat l).length := by rw [length_ratFlat]; omega
      rw [List.getD_eq_getElem _ _ hlt, ← List.getD_eq_getElem _ 0 hlt]; exact h2
    have hstep : ratSumAcc (ratFlat l) (k + 1) =
        [intToNatCode (N * (q.den : ℤ) + q.num * (D : ℤ)), D * q.den] := by
      rw [ratSumAcc, iterNatList_succ]
      change ratSumStep ((ratFlat l, k), ratSumAcc (ratFlat l) k) = _
      rw [hst]; dsimp only [ratSumStep]
      rw [List.getD_cons_zero, List.getD_cons_succ, List.getD_cons_zero, h1, h2',
        natCodeToInt_intToNatCode, natCodeToInt_intToNatCode]
    refine ⟨N * (q.den : ℤ) + q.num * (D : ℤ), D * q.den, hstep, Nat.mul_pos hDpos q.pos,
        ?_, ?_, ?_⟩
    · rw [List.take_succ_eq_append_getElem hk, List.map_append, List.map_singleton,
        List.prod_append, List.prod_singleton]
      exact Nat.mul_le_mul_right _ hDle
    · rw [List.take_succ_eq_append_getElem hk, List.map_append, List.map_singleton,
        List.sum_append, List.sum_singleton, Nat.add_mul]
      have htri : (N * (q.den : ℤ) + q.num * (D : ℤ)).natAbs ≤
          N.natAbs * q.den + q.num.natAbs * D := by
        have := Int.natAbs_add_le (N * (q.den : ℤ)) (q.num * (D : ℤ))
        simpa [Int.natAbs_mul] using this
      have h1' : N.natAbs * q.den ≤ ((l.take k).map fun r ↦ r.num.natAbs).sum * (D * q.den) :=
        (Nat.mul_le_mul_right _ hNle).trans_eq (Nat.mul_assoc _ _ _)
      have h2'' : q.num.natAbs * D ≤ q.num.natAbs * (D * q.den) :=
        Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right D q.pos)
      exact htri.trans (Nat.add_le_add h1' h2'')
    · rw [List.take_succ_eq_append_getElem hk, List.sum_append, List.sum_singleton, ← hsum]
      have hD0 : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hDpos.ne'
      have hq0 : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.pos.ne'
      have hq_div : (q : ℚ) = (q.num : ℚ) / (q.den : ℚ) := (Rat.num_div_den q).symm
      calc ((N * (q.den : ℤ) + q.num * (D : ℤ) : ℤ) : ℚ) / ((D * q.den : ℕ) : ℚ)
          = (N : ℚ) / (D : ℚ) + (q.num : ℚ) / (q.den : ℚ) := by push_cast; field_simp [hD0, hq0]
        _ = (N : ℚ) / (D : ℚ) + q := by rw [← hq_div]

private lemma length_encodeBinaryNatList_append (xs ys : List ℕ) :
    (encodeBinaryNatList (xs ++ ys)).length =
      (encodeBinaryNatList xs).length + (encodeBinaryNatList ys).length := by
  simp [encodeBinaryNatList_def]

private lemma prod_le_two_pow_encodeRatFlat (l : List ℚ) :
    ∀ k ≤ l.length,
      ((l.take k).map Rat.den).prod ≤ 2 ^ (encodeBinaryNatList (ratFlat l)).length := by
  intro k hk
  have h1 : ((l.take k).map Rat.den).prod ≤ (l.map Rat.den).prod := by
    have hsplit : l = l.take k ++ l.drop k := (List.take_append_drop k l).symm
    conv_rhs => rw [hsplit]
    rw [List.map_append, List.prod_append]
    exact Nat.le_mul_of_pos_right _ (List.prod_pos fun d hd ↦ by
      obtain ⟨q, _, rfl⟩ := List.mem_map.mp hd; exact q.pos)
  refine h1.trans ?_
  clear k hk h1
  induction l with
  | nil => simp [ratFlat]
  | cons q qs ih =>
    have hflat : ratFlat (q :: qs) = [intToNatCode q.num, q.den] ++ ratFlat qs := rfl
    rw [List.map_cons, List.prod_cons, hflat, length_encodeBinaryNatList_append, pow_add]
    have hq_lt : q.den < 2 ^ (encodeBinaryNatList [intToNatCode q.num, q.den]).length := by
      have h := sum_lt_two_pow_length_encodeBinaryNatList [intToNatCode q.num, q.den]
      simp only [List.sum_cons, List.sum_nil, add_zero] at h; omega
    exact Nat.mul_le_mul hq_lt.le ih

private lemma sum_num_le_ratFlat_sum (l : List ℚ) :
    (l.map fun q ↦ q.num.natAbs).sum ≤ (ratFlat l).sum := by
  induction l with
  | nil => simp [ratFlat]
  | cons q qs ih =>
    have hflat : ratFlat (q :: qs) = [intToNatCode q.num, q.den] ++ ratFlat qs := rfl
    rw [List.map_cons, List.sum_cons, hflat, List.sum_append]
    simp only [List.sum_cons, List.sum_nil, add_zero]
    have hcode : q.num.natAbs ≤ intToNatCode q.num := by
      have := natAbs_natCodeToInt_le (intToNatCode q.num)
      rwa [natCodeToInt_intToNatCode] at this
    omega

private lemma sum_num_le_two_pow_encodeRatFlat (l : List ℚ) (k : ℕ) :
    ((l.take k).map fun q ↦ q.num.natAbs).sum ≤ 2 ^ (encodeBinaryNatList (ratFlat l)).length := by
  have htake : ((l.take k).map fun q ↦ q.num.natAbs).sum ≤ (l.map fun q ↦ q.num.natAbs).sum := by
    conv_rhs => rw [← List.take_append_drop k l]
    rw [List.map_append, List.sum_append]; omega
  exact (htake.trans (sum_num_le_ratFlat_sum l)).trans
    (sum_lt_two_pow_length_encodeBinaryNatList (ratFlat l)).le

private lemma ratSumReduce_eq (l : List ℚ) :
    ratSumReduce (ratFlat l) = [intToNatCode l.sum.num, l.sum.den] := by
  have hlen : (ratFlat l).length / 2 = l.length := by rw [length_ratFlat]; omega
  obtain ⟨N, D, hst, hDpos, -, -, hsum⟩ := ratSumAcc_spec l l.length le_rfl
  rw [List.take_length] at hsum
  dsimp only [ratSumReduce]
  rw [hlen, hst, List.getD_cons_zero, List.getD_cons_succ, List.getD_cons_zero,
    natCodeToInt_intToNatCode, extGcdG_eq_gcd]
  set g := Nat.gcd N.natAbs D
  have hgpos : 0 < g := Nat.gcd_pos_of_pos_right _ hDpos
  simp only [hgpos.ne', decide_false, Bool.false_eq_true, ↓reduceIte]
  have hdvdN : (g : ℤ) ∣ N := Int.natCast_dvd.mpr (Nat.gcd_dvd_left _ _)
  have hdvdD : g ∣ D := Nat.gcd_dvd_right _ _
  have hcop : Nat.Coprime (N / (g : ℤ)).natAbs (D / g) := by
    have hna : (N / (g : ℤ)).natAbs = N.natAbs / g := by
      have hmul : (N / (g : ℤ)).natAbs * g = N.natAbs := by
        calc (N / (g : ℤ)).natAbs * g = (N / (g : ℤ) * (g : ℤ)).natAbs := by simp [Int.natAbs_mul]
          _ = N.natAbs := by rw [Int.ediv_mul_cancel hdvdN]
      exact Nat.eq_div_of_mul_eq_left hgpos.ne' hmul
    rw [hna]; exact Nat.coprime_div_gcd_div_gcd hgpos
  have hD'pos : 0 < D / g := Nat.div_pos (Nat.le_of_dvd hDpos hdvdD) hgpos
  have hrat : (⟨N / (g : ℤ), D / g, hD'pos.ne', hcop⟩ : ℚ) = l.sum := by
    rw [← hsum, ← Rat.num_div_den ⟨N / (g : ℤ), D / g, hD'pos.ne', hcop⟩]
    dsimp only
    have hD'0 : ((D / g : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hD'pos.ne'
    have hD0 : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hDpos.ne'
    have hNmul : ((N / (g : ℤ) : ℤ) : ℚ) * (g : ℚ) = (N : ℚ) := by
      exact_mod_cast Int.ediv_mul_cancel hdvdN
    have hDmul : ((D / g : ℕ) : ℚ) * (g : ℚ) = (D : ℚ) := by
      exact_mod_cast Nat.div_mul_cancel hdvdD
    rw [div_eq_div_iff hD'0 hD0]
    calc ((N / (g : ℤ) : ℤ) : ℚ) * (D : ℚ)
        = ((N / (g : ℤ) : ℤ) : ℚ) * (((D / g : ℕ) : ℚ) * (g : ℚ)) := by rw [hDmul]
      _ = (((N / (g : ℤ) : ℤ) : ℚ) * (g : ℚ)) * ((D / g : ℕ) : ℚ) := by ring
      _ = (N : ℚ) * ((D / g : ℕ) : ℚ) := by rw [hNmul]
  have hnum := congrArg Rat.num hrat; have hden := congrArg Rat.den hrat
  dsimp only at hnum hden; rw [hnum, hden]

private lemma length_encodeBinaryNat_le_of_lt_two_pow {n k : ℕ} (h : n < 2 ^ k) :
    (encodeBinaryNat n).length ≤ k := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [encodeBinaryNat_def]
  · have h1 := length_encodeBinaryNat_le n
    have h2 : Nat.log 2 n < k := (Nat.log_lt_iff_lt_pow (by omega) hn.ne').mpr h
    omega

/-- Summing a list of binary rationals (`clusterEncodeRatList` to `encodeRat`) is computable in
polynomial
time. -/
theorem computableInPolyTime_rat_listSum :
    ComputableInPolyTime clusterEncodeRatList encodeRat (List.sum : List ℚ → ℚ) := by
  have hstep : ComputableInPolyTime
      (encodeProdList (encodeProdList encodeBinaryNatList unaryUnit) encodeBinaryNatList)
      encodeBinaryNatList ratSumStep := by
    let E := encodeProdList (encodeProdList encodeBinaryNatList unaryUnit) encodeBinaryNatList
    have hL : ComputableInPolyTime E encodeBinaryNatList (fun q ↦ q.1.1) := pfst.comp pfst
    have hk : ComputableInPolyTime E unaryUnit (fun q ↦ q.1.2) := pfst.comp psnd
    have hst : ComputableInPolyTime E encodeBinaryNatList Prod.snd := psnd
    have hN : ComputableInPolyTime E encodeSignedBinaryInt (fun q ↦ natCodeToInt (q.2.getD 0 0)) :=
      ((hst.prodMk (pconst 0)).comp computableInPolyTime_getD_binNatList).comp
        computableInPolyTime_natCodeToInt
    have hD : ComputableInPolyTime E encodeBinaryNat (fun q ↦ q.2.getD 1 1) := by
      have hlen := hst.comp computableInPolyTime_length_binNatList
      exact ((plt (pconst 1) hlen).ite
        ((hst.prodMk (pconst 1)).comp computableInPolyTime_getD_binNatList)
        (pconst 1)).of_eq fun q ↦ by
          by_cases h : 1 < q.2.length
          · simp [h]
          · simp [h]
    have ha : ComputableInPolyTime E encodeSignedBinaryInt
        (fun q ↦ natCodeToInt (q.1.1.getD (2 * q.1.2) 0)) :=
      ((hL.prodMk (pmul (pconst 2) hk)).comp computableInPolyTime_getD_binNatList).comp
        computableInPolyTime_natCodeToInt
    have hb : ComputableInPolyTime E encodeBinaryNat (fun q ↦ q.1.1.getD (2 * q.1.2 + 1) 1) := by
      have hidx := padd (pmul (pconst 2) hk) (pconst 1)
      have hlen := hL.comp computableInPolyTime_length_binNatList
      exact ((plt hidx hlen).ite
        ((hL.prodMk hidx).comp computableInPolyTime_getD_binNatList)
        (pconst 1)).of_eq fun q ↦ by
          by_cases h : 2 * q.1.2 + 1 < q.1.1.length
          · simp [h]
          · simp [h]
    have hN' : ComputableInPolyTime E encodeBinaryNat
        (fun q ↦ intToNatCode
          (natCodeToInt (q.2.getD 0 0) * ((q.1.1.getD (2 * q.1.2 + 1) 1 : ℕ) : ℤ) +
            natCodeToInt (q.1.1.getD (2 * q.1.2) 0) * ((q.2.getD 1 1 : ℕ) : ℤ))) :=
      (((hN.prodMk (hb.comp computableInPolyTime_natCast_int)).comp
          computableInPolyTime_mul_int).prodMk
        ((ha.prodMk (hD.comp computableInPolyTime_natCast_int)).comp
          computableInPolyTime_mul_int)).comp
        computableInPolyTime_add_int |>.comp computableInPolyTime_intToNatCode
    have hD' := (hD.prodMk hb).comp computableInPolyTime_mul_bin
    exact (hN'.prodMk (hD'.comp computableInPolyTime_singleton_binNatList)).comp
      computableInPolyTime_cons_binNatList
  have hacc : ComputableInPolyTime clusterEncodeRatList encodeBinaryNatList
      (fun l : List ℚ ↦ ratSumAcc (ratFlat l) ((ratFlat l).length / 2)) := by
    have hbound : ComputableInPolyTime clusterEncodeRatList unaryUnit
        (fun l : List ℚ ↦ (ratFlat l).length / 2) :=
      pdiv (computableInPolyTime_reencode_along computableInPolyTime_length_binNatList ratFlat
        (fun _ ↦ rfl) (fun _ ↦ rfl)) (pconst 2)
    have hstep' : ComputableInPolyTime
        (encodeProdList (encodeProdList clusterEncodeRatList unaryUnit) encodeBinaryNatList)
        encodeBinaryNatList
        (fun q : (List ℚ × ℕ) × List ℕ ↦ ratSumStep ((ratFlat q.1.1, q.1.2), q.2)) :=
      computableInPolyTime_reencode_along hstep
        (fun q : (List ℚ × ℕ) × List ℕ ↦ ((ratFlat q.1.1, q.1.2), q.2))
        (fun q ↦ by
          rw [encodeProdList_apply, encodeProdList_apply, encodeProdList_apply,
            encodeProdList_apply]; rfl)
        (fun _ ↦ rfl)
    have hiter_eq : ∀ (l : List ℚ) (k : ℕ),
        iterNatList (fun q : (List ℚ × ℕ) × List ℕ ↦ ratSumStep ((ratFlat q.1.1, q.1.2), q.2))
          (fun _ ↦ [0, 1]) l k = ratSumAcc (ratFlat l) k := fun l k ↦ by
      dsimp only [ratSumAcc]
      induction k with
      | zero => rw [iterNatList_zero, iterNatList_zero]
      | succ k ih => rw [iterNatList_succ, iterNatList_succ, ih]
    refine (computableInPolyTime_iterate_natList hbound (pconst [0, 1]) hstep'
      (Polynomial.C 16 * Polynomial.X + Polynomial.C 16) fun l j hj ↦ ?_).of_eq
      fun l ↦ hiter_eq l ((ratFlat l).length / 2)
    have hj' : j ≤ l.length := by rw [length_ratFlat] at hj; omega
    obtain ⟨N, D, hst, -, hDle, hNle, -⟩ := ratSumAcc_spec l j hj'
    rw [hiter_eq l j, hst]
    set B := (encodeBinaryNatList (ratFlat l)).length
    have hB_eq : (clusterEncodeRatList l).length = B := rfl
    have hD2 : D ≤ 2 ^ B := hDle.trans (prod_le_two_pow_encodeRatFlat l j hj')
    have hN2 : N.natAbs ≤ 2 ^ (2 * B) := by
      calc N.natAbs ≤ ((l.take j).map fun q ↦ q.num.natAbs).sum * D := hNle
        _ ≤ 2 ^ B * 2 ^ B := Nat.mul_le_mul (sum_num_le_two_pow_encodeRatFlat l j) hD2
        _ = 2 ^ (2 * B) := by rw [← pow_add, two_mul]
    have hH : ∀ z ∈ ([intToNatCode N, D] : List ℕ), z ≤ 2 ^ (2 * B + 2) := by
      intro z hz; simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl
      · have := intToNatCode_le N
        have : 2 * 2 ^ (2 * B) + 1 ≤ 2 ^ (2 * B + 2) := by
          have : 1 ≤ 2 ^ (2 * B) := Nat.one_le_pow _ _ (by omega)
          rw [pow_add]; omega
        omega
      · exact hD2.trans (Nat.pow_le_pow_right (by omega) (by omega))
    have hbd := length_encodeBinaryNatList_le_of_forall_le [intToNatCode N, D] (2 ^ (2 * B + 2)) hH
    have hbl : (encodeBinaryNat (2 ^ (2 * B + 2))).length ≤ 2 * B + 3 :=
      length_encodeBinaryNat_le_of_lt_two_pow (Nat.pow_lt_pow_right (by omega) (by omega))
    simp only [List.length_cons, List.length_nil, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_X, hB_eq] at hbd ⊢
    omega
  have hred : ComputableInPolyTime encodeBinaryNatList encodeBinaryNatList
      (fun st : List ℕ ↦
        let N := natCodeToInt (st.getD 0 0); let D := st.getD 1 1
        let g := extGcdG N.natAbs D
        if decide (g = 0) then [0, 1] else [intToNatCode (N / (g : ℤ)), D / g]) := by
    have hN : ComputableInPolyTime encodeBinaryNatList encodeSignedBinaryInt
        (fun st ↦ natCodeToInt (st.getD 0 0)) :=
      (((computableInPolyTime_id encodeBinaryNatList).prodMk (pconst 0)).comp
        computableInPolyTime_getD_binNatList).comp computableInPolyTime_natCodeToInt
    have hD : ComputableInPolyTime encodeBinaryNatList encodeBinaryNat (fun st ↦ st.getD 1 1) :=
      ((plt (pconst 1) computableInPolyTime_length_binNatList).ite
        (((computableInPolyTime_id encodeBinaryNatList).prodMk (pconst 1)).comp
          computableInPolyTime_getD_binNatList)
        (pconst 1)).of_eq fun st ↦ by
          by_cases h : 1 < st.length
          · simp [h]
          · simp [h]
    have hg := ((hN.comp computableInPolyTime_natAbs_int).prodMk hD).comp
      computableInPolyTime_extGcdG
    have hnum := ((hN.prodMk (hg.comp computableInPolyTime_natCast_int)).comp
      computableInPolyTime_ediv_int).comp computableInPolyTime_intToNatCode
    have hden := (hD.prodMk hg).comp computableInPolyTime_div_nat_binary
    have hpair := (hnum.prodMk (hden.comp computableInPolyTime_singleton_binNatList)).comp
      computableInPolyTime_cons_binNatList
    exact ((hg.prodMk (pconst 0)).comp computableInPolyTime_eq_bin).ite (pconst [0, 1]) hpair
  exact computableInPolyTime_of_encode_eq (hacc.comp hred) fun l ↦ (congrArg encodeBinaryNatList
    (ratSumReduce_eq l)).symm

/-! ### 2. Deduplication and Induced-Subgraph Connectivity -/

/-- Deduplication of a natural-number list preserving first occurrences. -/
def distinctNatList (S : List ℕ) : List ℕ :=
  (List.range S.length).flatMap fun i ↦
    if (List.range i).all (fun j ↦ decide (S.getD j 0 ≠ S.getD i 0)) then [S.getD i 0] else []

theorem mem_distinctNatList {S : List ℕ} {v : ℕ} : v ∈ distinctNatList S ↔ v ∈ S := by
  simp only [distinctNatList, List.mem_flatMap, List.mem_range]
  constructor
  · rintro ⟨i, hi, hv⟩
    split_ifs at hv with h
    · simp only [List.mem_singleton] at hv
      rw [hv, List.getD_eq_getElem _ _ hi]; exact List.getElem_mem hi
    · cases hv
  · intro hv
    obtain ⟨i₀, hi₀, hv₀⟩ := List.getElem_of_mem hv
    have hex : ∃ j, ∃ hj : j < S.length, S[j]'hj = v := ⟨i₀, hi₀, hv₀⟩
    let j₀ := Nat.find hex; obtain ⟨hj₀, hvj₀⟩ := Nat.find_spec hex
    refine ⟨j₀, hj₀, ?_⟩
    have hall : (List.range j₀).all (fun j ↦ decide (S.getD j 0 ≠ S.getD j₀ 0)) = true := by
      rw [List.all_eq_true]; intro j hj; have hlt := List.mem_range.mp hj
      rw [decide_eq_true_eq, List.getD_eq_getElem _ _ (hlt.trans hj₀),
        List.getD_eq_getElem _ _ hj₀, hvj₀]
      exact fun heq ↦ Nat.find_min hex hlt ⟨hlt.trans hj₀, heq⟩
    simp only [hall, ↓reduceIte, List.mem_singleton]
    rw [List.getD_eq_getElem _ _ hj₀, hvj₀]

theorem nodup_distinctNatList (S : List ℕ) : (distinctNatList S).Nodup := by
  dsimp only [distinctNatList]
  refine List.nodup_flatMap.mpr ⟨fun i _ ↦ by split_ifs <;> simp, ?_⟩
  refine List.nodup_range.pairwise_of_forall_ne fun i hi j hj hij x hxi hxj ↦ ?_
  dsimp only at hxi hxj
  split_ifs at hxi with h1
  · split_ifs at hxj with h2
    · simp only [List.mem_singleton] at hxi hxj
      rw [List.all_eq_true] at h1 h2
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · exact (decide_eq_true_eq.mp (h2 i (List.mem_range.mpr hlt))) (hxi.symm.trans hxj)
      · exact (decide_eq_true_eq.mp (h1 j (List.mem_range.mpr hgt))) (hxj.symm.trans hxi)
    · cases hxj
  · cases hxi

theorem computableInPolyTime_distinctNatList :
    ComputableInPolyTime encodeBinaryNatList encodeBinaryNatList distinctNatList := by
  let E := encodeProdList encodeBinaryNatList unaryUnit
  have hS : ComputableInPolyTime E encodeBinaryNatList Prod.fst := pfst
  have hi : ComputableInPolyTime E unaryUnit Prod.snd := psnd
  have hSi : ComputableInPolyTime E encodeBinaryNat (fun p ↦ p.1.getD p.2 0) :=
    computableInPolyTime_getD_binNatList
  have hcond : ComputableInPolyTime E encodeBool
      (fun p ↦ (List.range p.2).all fun j ↦ decide (p.1.getD j 0 ≠ p.1.getD p.2 0)) := by
    refine ComputableInPolyTime.forall_lt
      (P := fun q : (List ℕ × ℕ) × ℕ ↦ decide (q.1.1.getD q.2 0 ≠ q.1.1.getD q.1.2 0)) hi ?_
    exact ((((pfst.comp hS).prodMk psnd).comp computableInPolyTime_getD_binNatList).prodMk
      (pfst.comp hSi)).comp computableInPolyTime_eq_bin |>.not |>.of_eq fun _ ↦ by simp
  have hf := hcond.ite (hSi.comp computableInPolyTime_singleton_binNatList) (pconst [])
  exact (computableInPolyTime_build_flatMap_binNatList computableInPolyTime_length_binNatList
    hf).of_eq fun _ ↦ rfl

private noncomputable def finAdjBool (G : SimpleGraph.FinGraph) (u v : ℕ) : Bool :=
  (SimpleGraph.encodeFinGraph G).getD (u * G.1 + v) false

private lemma finAdjBool_eq (G : SimpleGraph.FinGraph) (u v : Fin G.1) :
    finAdjBool G u.val v.val = (let _ := Classical.decRel G.2.Adj; decide (G.2.Adj u v)) := by
  classical
  have hlen : ∀ a : Fin G.1,
      ((List.finRange G.1).map fun b ↦
        let _ := Classical.decRel G.2.Adj; decide (G.2.Adj a b)).length = G.1 := fun _ ↦ by simp
  have hget : ∀ (L : List (Fin G.1)) (f : Fin G.1 → List Bool) (m : ℕ),
      (∀ x ∈ L, (f x).length = m) → ∀ (i j : ℕ) (hi : i < L.length) (hj : j < m),
      (L.flatMap f)[i * m + j]? = (f (L[i]'hi))[j]? := by
    intro L f m hf; induction L with
    | nil => intro i _ hi; cases hi
    | cons x xs ih =>
      intro i j hi hj; cases i with
      | zero =>
        simp only [Nat.zero_mul, zero_add, List.flatMap_cons]
        rw [List.getElem?_append_left (by rw [hf x List.mem_cons_self]; exact hj)]; rfl
      | succ i =>
        simp only [List.flatMap_cons]
        have hx : (f x).length = m := hf x List.mem_cons_self
        have hidx : (i + 1) * m + j = m + (i * m + j) := by ring
        rw [hidx, List.getElem?_append_right (by omega), hx, Nat.add_sub_cancel_left]
        exact ih (fun y hy ↦ hf y (List.mem_cons_of_mem x hy)) i j (Nat.lt_of_succ_lt_succ hi) hj
  dsimp only [finAdjBool]
  rw [List.getD_eq_getElem?_getD, SimpleGraph.encodeFinGraph_def]
  have hfin : (List.finRange G.1).length = G.1 := List.length_finRange
  have hres := hget (List.finRange G.1)
    (fun a ↦ (List.finRange G.1).map fun b ↦
      let _ := Classical.decRel G.2.Adj; decide (G.2.Adj a b))
    G.1 (fun a _ ↦ hlen a) u.val v.val (by simp [hfin]) v.isLt
  rw [hres]; simp [v.isLt]

private noncomputable def maskRelaxStep (G : SimpleGraph.FinGraph) (mask vis : List Bool) :
    List Bool :=
  (List.range G.1).map fun u ↦
    vis.getD u false || (mask.getD u false &&
      (List.range G.1).any fun v ↦ vis.getD v false && finAdjBool G v u)

private noncomputable def maskConnectedBool (G : SimpleGraph.FinGraph) (mask : List Bool) : Bool :=
  let s₀ := findFirstLt G.1 (fun u ↦ mask.getD u false)
  if decide (s₀ < G.1) then
    let vis₀ := (List.range G.1).map fun u ↦ decide (u = s₀)
    let visN := iterUnary (fun q : ((SimpleGraph.FinGraph × List Bool) × ℕ) × List Bool ↦
      maskRelaxStep q.1.1.1 q.1.1.2 q.2) (fun _ ↦ vis₀) (G, mask) G.1
    (List.range G.1).all fun u ↦ !mask.getD u false || visN.getD u false
  else false

/-- Polynomial-time test deciding whether the subgraph of `G : SimpleGraph.FinGraph` induced on
`{v : Fin G.1 | v.val ∈ S}` is connected. -/
noncomputable def graphConnectedBool (G : SimpleGraph.FinGraph) (S : List ℕ) : Bool :=
  let mask := (List.range G.1).map fun u ↦ (List.range S.length).any fun k ↦ decide (S.getD k 0 = u)
  maskConnectedBool G mask

private lemma maskRelaxStep_getD (G : SimpleGraph.FinGraph) (mask vis : List Bool) {u : ℕ}
    (hu : u < G.1) :
    (maskRelaxStep G mask vis).getD u false =
      (vis.getD u false || (mask.getD u false &&
        (List.range G.1).any fun v ↦ vis.getD v false && finAdjBool G v u)) := by
  dsimp only [maskRelaxStep]
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hu]; rfl

private lemma iterUnary_maskRelax_eq (G : SimpleGraph.FinGraph) (mask vis₀ : List Bool) (k : ℕ) :
    iterUnary (fun q : ((SimpleGraph.FinGraph × List Bool) × ℕ) × List Bool ↦
        maskRelaxStep q.1.1.1 q.1.1.2 q.2) (fun _ ↦ vis₀) (G, mask) k =
      (maskRelaxStep G mask)^[k] vis₀ := by
  induction k with
  | zero => rw [iterUnary_zero]; rfl
  | succ k ih => rw [iterUnary_succ, ih, Function.iterate_succ_apply']

private lemma iterUnary_maskRelax_mono (G : SimpleGraph.FinGraph) (mask vis₀ : List Bool) {u : ℕ}
    (hu : u < G.1) :
    ∀ {a b : ℕ}, a ≤ b → ((maskRelaxStep G mask)^[a] vis₀).getD u false = true →
      ((maskRelaxStep G mask)^[b] vis₀).getD u false = true := by
  intro a b hab h; obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  induction d with
  | zero => simpa using h
  | succ d ih =>
    rw [← Nat.add_assoc, Function.iterate_succ_apply', maskRelaxStep_getD G mask _ hu,
      ih (Nat.le_add_right a d), Bool.true_or]

private lemma maskConnectedBool_eq_true_iff (G : SimpleGraph.FinGraph) (mask : List Bool) :
    maskConnectedBool G mask = true ↔
      (G.2.induce {v : Fin G.1 | mask.getD v.val false = true}).Connected := by
  classical
  dsimp only [maskConnectedBool]
  set s₀ := findFirstLt G.1 (fun u ↦ mask.getD u false)
  set H := G.2.induce {v : Fin G.1 | mask.getD v.val false = true}
  by_cases hs : s₀ < G.1
  · simp only [decide_eq_true hs, ↓reduceIte, iterUnary_maskRelax_eq]
    have hex : ∃ k < G.1, mask.getD k false = true := by
      by_contra hno
      push Not at hno
      have hall_f : ∀ k < G.1, mask.getD k false = false := fun k hk ↦
        Bool.eq_false_iff.mpr (hno k hk)
      have heq := (findFirstLt_spec G.1 (fun u ↦ mask.getD u false)).2 hall_f
      exact hs.ne heq
    have hs_mem : mask.getD s₀ false = true := (findFirstLt_spec G.1 _).1 hex |>.2.1
    let v₀ : {v : Fin G.1 // mask.getD v.val false = true} := ⟨⟨s₀, hs⟩, hs_mem⟩
    let vis₀ := (List.range G.1).map fun u ↦ decide (u = s₀)
    have hsound : ∀ (k : ℕ) (u : Fin G.1),
        ((maskRelaxStep G mask)^[k] vis₀).getD u.val false = true →
        ∃ hu : mask.getD u.val false = true, H.Reachable v₀ ⟨u, hu⟩ := by
      intro k; induction k with
      | zero =>
        intro u hu
        have hu0 : u.val = s₀ := by simpa [vis₀, List.getD_eq_getElem?_getD, u.isLt] using hu
        have : u = ⟨s₀, hs⟩ := Fin.ext hu0; subst this
        exact ⟨hs_mem, SimpleGraph.Reachable.refl v₀⟩
      | succ k ih =>
        intro u hu
        rw [Function.iterate_succ_apply', maskRelaxStep_getD G mask _ u.isLt, Bool.or_eq_true] at hu
        rcases hu with hprev | hand
        · exact ih u hprev
        · rw [Bool.and_eq_true, List.any_eq_true] at hand
          obtain ⟨hum, v, hv_mem, hve⟩ := hand
          have hv_lt := List.mem_range.mp hv_mem
          rw [Bool.and_eq_true, finAdjBool_eq G ⟨v, hv_lt⟩ u] at hve
          obtain ⟨hvm, hreach⟩ := ih ⟨v, hv_lt⟩ hve.1
          have hadj : H.Adj ⟨⟨v, hv_lt⟩, hvm⟩ ⟨u, hum⟩ := decide_eq_true_eq.mp hve.2
          exact ⟨hum, hreach.trans hadj.reachable⟩
    have hwalk : ∀ (u z : {v : Fin G.1 // mask.getD v.val false = true}) (p : H.Walk u z), z = v₀ →
        ((maskRelaxStep G mask)^[p.length] vis₀).getD u.val.val false = true := by
      intro u z p; induction p with
      | nil => rintro rfl; simp [v₀, vis₀, List.getD_eq_getElem?_getD, hs]
      | @cons u w z hadj q ih =>
        rintro rfl
        rw [SimpleGraph.Walk.length_cons, Function.iterate_succ_apply',
          maskRelaxStep_getD G mask _ u.val.isLt, Bool.or_eq_true]
        right; rw [Bool.and_eq_true, List.any_eq_true]
        refine ⟨u.property, w.val.val, List.mem_range.mpr w.val.isLt, ?_⟩
        rw [Bool.and_eq_true, finAdjBool_eq G w.val u.val, decide_eq_true_eq]
        exact ⟨ih rfl, hadj.symm⟩
    constructor
    · intro hall
      rw [List.all_eq_true] at hall; rw [SimpleGraph.connected_iff]
      refine ⟨fun u w ↦ ?_, ⟨v₀⟩⟩
      have hu : ((maskRelaxStep G mask)^[G.1] vis₀).getD u.val.val false = true := by
        have h := hall u.val.val (List.mem_range.mpr u.val.isLt)
        rw [Bool.or_eq_true, u.property] at h; simpa using h
      have hw : ((maskRelaxStep G mask)^[G.1] vis₀).getD w.val.val false = true := by
        have h := hall w.val.val (List.mem_range.mpr w.val.isLt)
        rw [Bool.or_eq_true, w.property] at h; simpa using h
      exact (hsound G.1 u.val hu).2.symm.trans (hsound G.1 w.val hw).2
    · intro hconn
      rw [List.all_eq_true]; intro u hu_mem
      have hu_lt := List.mem_range.mp hu_mem
      by_cases hum : mask.getD u false = true
      · simp only [hum, Bool.not_true, Bool.false_or]
        let u' : {v : Fin G.1 // mask.getD v.val false = true} := ⟨⟨u, hu_lt⟩, hum⟩
        obtain ⟨p, hp⟩ := (hconn.preconnected u' v₀).exists_isPath
        have hplen : p.length ≤ G.1 := by
          have hnd := hp.support_nodup.map (Subtype.val_injective)
          have hle : (p.support.map Subtype.val).toFinset.card ≤ (univ : Finset (Fin G.1)).card :=
            card_le_univ _
          rw [List.toFinset_card_of_nodup hnd, List.length_map, SimpleGraph.Walk.length_support,
            card_univ, Fintype.card_fin] at hle; omega
        exact iterUnary_maskRelax_mono G mask vis₀ hu_lt hplen (hwalk u' v₀ p rfl)
      · rw [Bool.eq_false_iff.mpr hum]; rfl
  · simp only [decide_eq_false hs, Bool.false_eq_true, ↓reduceIte, false_iff]
    intro hconn; obtain ⟨⟨v, hv⟩⟩ := hconn.nonempty
    exact hs ((findFirstLt_spec G.1 (fun u ↦ mask.getD u false)).1 ⟨v.val, v.isLt, hv⟩).1

private lemma computableInPolyTime_numVertices_finGraph :
    ComputableInPolyTime SimpleGraph.encodeFinGraph unaryUnit Sigma.fst :=
  ((computableInPolyTime_length SimpleGraph.encodeFinGraph).comp
    computableInPolyTime_isqrt_unary).of_eq fun G ↦ by
      dsimp only [Function.comp_apply]
      rw [SimpleGraph.length_encodeFinGraph]; exact Nat.sqrt_eq G.1

private lemma computableInPolyTime_maskConnectedBool :
    ComputableInPolyTime (encodeProdList SimpleGraph.encodeFinGraph (id : List Bool → List Bool))
      encodeBool (fun p : SimpleGraph.FinGraph × List Bool ↦ maskConnectedBool p.1 p.2) := by
  let E := encodeProdList SimpleGraph.encodeFinGraph (id : List Bool → List Bool)
  have hG : ComputableInPolyTime E SimpleGraph.encodeFinGraph Prod.fst := pfst
  have hm : ComputableInPolyTime E (id : List Bool → List Bool) Prod.snd := psnd
  have hn : ComputableInPolyTime E unaryUnit (fun p ↦ p.1.1) :=
    (hG.comp computableInPolyTime_numVertices_finGraph).of_eq fun _ ↦ rfl
  have hs₀ : ComputableInPolyTime E unaryUnit
      (fun p ↦ findFirstLt p.1.1 (fun u ↦ p.2.getD u false)) :=
    computableInPolyTime_findFirst_lt hn (pget_d (pfst.comp hm) psnd)
  have hvis₀ : ComputableInPolyTime E (id : List Bool → List Bool)
      (fun p ↦ (List.range p.1.1).map fun u ↦
        decide (u = findFirstLt p.1.1 (fun u ↦ p.2.getD u false))) :=
    ComputableInPolyTime.build_bool_list hn (peq psnd (pfst.comp hs₀))
  have hstep : ComputableInPolyTime
      (encodeProdList (encodeProdList E unaryUnit) (id : List Bool → List Bool))
      (id : List Bool → List Bool)
      (fun q : ((SimpleGraph.FinGraph × List Bool) × ℕ) × List Bool ↦
        maskRelaxStep q.1.1.1 q.1.1.2 q.2) := by
    let E1 := encodeProdList (encodeProdList E unaryUnit) (id : List Bool → List Bool)
    have hG1 : ComputableInPolyTime E1 SimpleGraph.encodeFinGraph (fun q ↦ q.1.1.1) :=
      pfst.comp (pfst.comp hG)
    have hn1 : ComputableInPolyTime E1 unaryUnit (fun q ↦ q.1.1.1.1) :=
      (hG1.comp computableInPolyTime_numVertices_finGraph).of_eq fun _ ↦ rfl
    have hm1 : ComputableInPolyTime E1 (id : List Bool → List Bool) (fun q ↦ q.1.1.2) :=
      pfst.comp (pfst.comp hm)
    have hv1 : ComputableInPolyTime E1 (id : List Bool → List Bool) Prod.snd := psnd
    let E2 := encodeProdList E1 unaryUnit
    have hvu := pget_d (pfst.comp hv1) (psnd : ComputableInPolyTime E2 unaryUnit Prod.snd)
    have hmu := pget_d (pfst.comp hm1) (psnd : ComputableInPolyTime E2 unaryUnit Prod.snd)
    have hany : ComputableInPolyTime E2 encodeBool
        (fun r ↦ (List.range r.1.1.1.1.1).any fun v ↦
          r.1.2.getD v false && finAdjBool r.1.1.1.1 v r.2) := by
      have hn2 : ComputableInPolyTime E2 unaryUnit (fun r ↦ r.1.1.1.1.1) :=
        ((pfst (ea := E1) (eb := unaryUnit)).comp hn1).of_eq fun _ ↦ rfl
      let E3 := encodeProdList E2 unaryUnit
      have hG2 : ComputableInPolyTime E2 SimpleGraph.encodeFinGraph (fun r ↦ r.1.1.1.1) :=
        (pfst (ea := E1) (eb := unaryUnit)).comp hG1
      have hG3 : ComputableInPolyTime E3 (id : List Bool → List Bool)
          (fun w ↦ SimpleGraph.encodeFinGraph w.1.1.1.1.1) :=
        computableInPolyTime_reencode_along
          ((pfst (ea := E2) (eb := unaryUnit)).comp hG2) id (fun _ ↦ rfl) (fun _ ↦ rfl)
      have hn3 : ComputableInPolyTime E3 unaryUnit (fun w ↦ w.1.1.1.1.1.1) :=
        (pfst (ea := E2) (eb := unaryUnit)).comp ((pfst (ea := E1) (eb := unaryUnit)).comp hn1)
      have hadj : ComputableInPolyTime E3 encodeBool
          (fun w ↦ finAdjBool w.1.1.1.1.1 w.2 w.1.2) :=
        pget_d hG3 (padd (pmul psnd hn3) (pfst.comp psnd))
      have hP : ComputableInPolyTime E3 encodeBool
          (fun w ↦ w.1.1.2.getD w.2 false && finAdjBool w.1.1.1.1.1 w.2 w.1.2) :=
        (pget_d ((pfst (ea := E2) (eb := unaryUnit)).comp
          ((pfst (ea := E1) (eb := unaryUnit)).comp hv1)) psnd).and hadj
      exact ComputableInPolyTime.exists_lt hn2 hP
    exact (ComputableInPolyTime.build_bool_list hn1 (hvu.or (hmu.and hany))).of_eq fun _ ↦ rfl
  have hiter := ComputableInPolyTime.iterate_unary hn hvis₀ hstep Polynomial.X fun p j _ ↦ by
    have hlen : (iterUnary (fun q : ((SimpleGraph.FinGraph × List Bool) × ℕ) × List Bool ↦
        maskRelaxStep q.1.1.1 q.1.1.2 q.2)
      (fun p' ↦ (List.range p'.1.1).map fun u ↦
        decide (u = findFirstLt p'.1.1 (fun u ↦ p'.2.getD u false))) p j).length = p.1.1 := by
      induction j with
      | zero => rw [iterUnary_zero]; simp
      | succ k _ => rw [iterUnary_succ]; simp [maskRelaxStep]
    have hlen_e : (E p).length = p.1.1 * p.1.1 + p.2.length := by
      dsimp only [E]; rw [length_encodeProdList, SimpleGraph.length_encodeFinGraph]; rfl
    rw [hlen, Polynomial.eval_X, hlen_e]
    have hsq : p.1.1 ≤ p.1.1 * p.1.1 := Nat.le_mul_self p.1.1
    omega
  have hall : ComputableInPolyTime E encodeBool
      (fun p ↦ (List.range p.1.1).all fun u ↦
        !p.2.getD u false ||
          (iterUnary (fun q : ((SimpleGraph.FinGraph × List Bool) × ℕ) × List Bool ↦
              maskRelaxStep q.1.1.1 q.1.1.2 q.2)
            (fun p' ↦ (List.range p'.1.1).map fun u ↦
              decide (u = findFirstLt p'.1.1 (fun u ↦ p'.2.getD u false))) p p.1.1).getD u false) :=
    ComputableInPolyTime.forall_lt hn
      ((pget_d (pfst.comp hm) psnd).not.or (pget_d (pfst.comp hiter) psnd))
  exact ((plt hs₀ hn).ite hall (pconst false)).of_eq fun p ↦ by
    dsimp only [maskConnectedBool]
    by_cases h : findFirstLt p.1.1 (fun u ↦ p.2.getD u false) < p.1.1
    · simp only [decide_eq_true h, ↓reduceIte]
      have heq_it : ∀ k,
          iterUnary (fun q : ((SimpleGraph.FinGraph × List Bool) × ℕ) × List Bool ↦
              maskRelaxStep q.1.1.1 q.1.1.2 q.2)
            (fun p' ↦ (List.range p'.1.1).map fun u ↦
              decide (u = findFirstLt p'.1.1 (fun u ↦ p'.2.getD u false))) p k =
          iterUnary (fun q : ((SimpleGraph.FinGraph × List Bool) × ℕ) × List Bool ↦
              maskRelaxStep q.1.1.1 q.1.1.2 q.2)
            (fun _ ↦ (List.range p.1.1).map fun u ↦
              decide (u = findFirstLt p.1.1 (fun u ↦ p.2.getD u false))) (p.1, p.2) k := fun k ↦ by
        induction k with
        | zero => rw [iterUnary_zero, iterUnary_zero]
        | succ k ih => rw [iterUnary_succ, iterUnary_succ, ih]
      rw [heq_it p.1.1]
    · simp only [decide_eq_false h, Bool.false_eq_true, ↓reduceIte]

/-- Exact correctness of `graphConnectedBool`. -/
theorem graphConnectedBool_eq_true_iff (G : SimpleGraph.FinGraph) (S : List ℕ) :
    graphConnectedBool G S = true ↔ (G.2.induce {v : Fin G.1 | v.val ∈ S}).Connected := by
  dsimp only [graphConnectedBool]; rw [maskConnectedBool_eq_true_iff]
  have hset : {v : Fin G.1 |
      ((List.range G.1).map fun u ↦
        (List.range S.length).any fun k ↦ decide (S.getD k 0 = u)).getD v.val false = true} =
      {v : Fin G.1 | v.val ∈ S} := by
    ext v
    simp only [Set.mem_ofPred_eq, getD_map_range_lt _ false v.isLt, List.any_eq_true,
      List.mem_range, decide_eq_true_eq]
    constructor
    · rintro ⟨k, hk, heq⟩
      rw [← heq, List.getD_eq_getElem _ _ hk]; exact List.getElem_mem hk
    · intro hv; obtain ⟨k, hk, hkv⟩ := List.getElem_of_mem hv
      exact ⟨k, hk, (List.getD_eq_getElem _ _ hk).trans hkv⟩
  rw [hset]

/-- `graphConnectedBool` is computable in polynomial time. -/
theorem computableInPolyTime_graphConnectedBool :
    ComputableInPolyTime (encodeProdList SimpleGraph.encodeFinGraph encodeBinaryNatList) encodeBool
      (fun p : SimpleGraph.FinGraph × List ℕ ↦ graphConnectedBool p.1 p.2) := by
  let E := encodeProdList SimpleGraph.encodeFinGraph encodeBinaryNatList
  have hG : ComputableInPolyTime E SimpleGraph.encodeFinGraph Prod.fst := pfst
  have hS : ComputableInPolyTime E encodeBinaryNatList Prod.snd := psnd
  have hn : ComputableInPolyTime E unaryUnit (fun p ↦ p.1.1) :=
    (hG.comp computableInPolyTime_numVertices_finGraph).of_eq fun _ ↦ rfl
  have hbit : ComputableInPolyTime (encodeProdList E unaryUnit) encodeBool
      (fun q ↦ (List.range q.1.2.length).any fun k ↦ decide (q.1.2.getD k 0 = q.2)) :=
    ComputableInPolyTime.exists_lt ((pfst.comp hS).comp computableInPolyTime_length_binNatList)
      (((((pfst.comp (pfst.comp hS)).prodMk psnd).comp computableInPolyTime_getD_binNatList).prodMk
        ((pfst.comp psnd).comp computableInPolyTime_unary_to_bin)).comp computableInPolyTime_eq_bin)
  have hmask : ComputableInPolyTime E (id : List Bool → List Bool)
      (fun p ↦ (List.range p.1.1).map fun u ↦
        (List.range p.2.length).any fun k ↦ decide (p.2.getD k 0 = u)) :=
    (ComputableInPolyTime.build_bool_list hn hbit).of_eq fun _ ↦ rfl
  exact (hG.prodMk hmask).comp computableInPolyTime_maskConnectedBool

/-! ### 3. Minimum Bisection (`MinimumBisection`) -/

/-- An instance `(graph, bound)` of **Minimum Bisection**. -/
abbrev MinimumBisectionInstance : Type := PaperLib.Computability.MinBisectionInstance

/-- **Minimum Bisection**: even-order graphs admitting an equitable vertex subset with cut capacity
at most `bound`. -/
@[expose] def MinimumBisection : Set MinimumBisectionInstance :=
  PaperLib.Computability.minBisectionLanguage

/-- `MinimumBisection` is `NP`-hard. -/
theorem MinimumBisection_npHard : IsNPHard encodeMinBisection MinimumBisection :=
  minBisectionLanguage_isNPHard

/-- **Minimum Bisection is `NP`-complete.** -/
theorem MinimumBisection_npComplete : IsNPComplete encodeMinBisection MinimumBisection :=
  minBisectionLanguage_isNPComplete

/-! ### 4. Fixed-Density Connected Subgraph (`FixedDensityConnectedSubgraph`) -/

/-- An instance `(graph, size, minEdges)` of **Fixed-Density Connected Subgraph (FDCS)**. -/
@[ext]
structure FDCSInstance where
  /-- Host finite simple graph. -/
  graph : SimpleGraph.FinGraph
  /-- Target vertex count `s`. -/
  size : ℕ
  /-- Minimum required induced edge count `τ`. -/
  minEdges : ℕ

/-- Canonical encoding of `FDCSInstance`. -/
noncomputable def encFDCS (x : FDCSInstance) : List (Bool ⊕ Bool) :=
  encodeProdList SimpleGraph.encodeFinGraph encodeBinaryNatList (x.graph, [x.size, x.minEdges])

/-- Number of undirected edges of `G` with both endpoints in `S`. -/
@[expose]
def inducedEdgesCount {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) : ℕ :=
  ((S.powersetCard 2).filter fun e ↦ ∃ u ∈ e, ∃ v ∈ e, G.Adj u v).card

/-- Explicit `powersetCard 2` filter-cardinality expression for `inducedEdgesCount`. -/
theorem inducedEdgesCount_eq_card_filter {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) :
    inducedEdgesCount G S =
      ((S.powersetCard 2).filter fun e ↦ ∃ u ∈ e, ∃ v ∈ e, G.Adj u v).card := rfl

/-- **Fixed-Density Connected Subgraph (FDCS)**: graphs containing a connected `s`-vertex induced
subgraph with at least `τ` induced edges. -/
@[expose]
def FixedDensityConnectedSubgraph : Set FDCSInstance :=
  {x | let _ := Classical.decRel x.graph.2.Adj
    ∃ S : Finset (Fin x.graph.1),
      S.card = x.size ∧
      (x.graph.2.induce (S : Set (Fin x.graph.1))).Connected ∧
      x.minEdges ≤ inducedEdgesCount x.graph.2 S}

theorem mem_fixedDensityConnectedSubgraph_iff {x : FDCSInstance} :
    x ∈ FixedDensityConnectedSubgraph ↔
      let _ := Classical.decRel x.graph.2.Adj
      ∃ S : Finset (Fin x.graph.1),
        S.card = x.size ∧
        (x.graph.2.induce (S : Set (Fin x.graph.1))).Connected ∧
        x.minEdges ≤ inducedEdgesCount x.graph.2 S := Iff.rfl

namespace FixedDensityConnectedSubgraph

private lemma orderedAdjPairs_eq_two_mul_inducedEdges {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (S : Finset (Fin n)) :
    ((S ×ˢ S).filter fun p ↦ G.Adj p.1 p.2).card = 2 * inducedEdgesCount G S := by
  let E2 := (S.powersetCard 2).filter fun e ↦ ∃ u ∈ e, ∃ v ∈ e, G.Adj u v
  have hbi : ((S ×ˢ S).filter fun p ↦ G.Adj p.1 p.2) =
      E2.biUnion fun e ↦ (e ×ˢ e).filter fun p ↦ p.1 ≠ p.2 := by
    ext ⟨a, b⟩
    simp only [mem_filter, mem_product, mem_biUnion, E2, mem_powersetCard]
    constructor
    · rintro ⟨⟨ha, hb⟩, hadj⟩
      exact ⟨{a, b}, ⟨⟨insert_subset_iff.mpr ⟨ha, singleton_subset_iff.mpr hb⟩, card_pair hadj.ne⟩,
        a, mem_insert_self _ _, b, mem_insert_of_mem (mem_singleton_self _), hadj⟩,
        ⟨mem_insert_self _ _, mem_insert_of_mem (mem_singleton_self _)⟩, hadj.ne⟩
    · rintro ⟨e, ⟨⟨heS, hcard2⟩, u, hue, v, hve, hadj⟩, ⟨hae, hbe⟩, hne⟩
      refine ⟨⟨heS hae, heS hbe⟩, ?_⟩
      obtain ⟨x, y, hxy, rfl⟩ := card_eq_two.mp hcard2
      have h1 : ({a, b} : Finset _) = {x, y} :=
        eq_of_subset_of_card_le (insert_subset_iff.mpr ⟨hae, singleton_subset_iff.mpr hbe⟩)
          (by rw [card_pair hxy, card_pair hne])
      have h2 : ({u, v} : Finset _) = {x, y} :=
        eq_of_subset_of_card_le (insert_subset_iff.mpr ⟨hue, singleton_subset_iff.mpr hve⟩)
          (by rw [card_pair hxy, card_pair hadj.ne])
      have ha_in : a ∈ ({u, v} : Finset _) := (h1.trans h2.symm) ▸ mem_insert_self _ _
      have hb_in : b ∈ ({u, v} : Finset _) :=
        (h1.trans h2.symm) ▸ mem_insert_of_mem (mem_singleton_self _)
      simp only [mem_insert, mem_singleton] at ha_in hb_in
      rcases ha_in with rfl | rfl <;> rcases hb_in with rfl | rfl
      · exact (hne rfl).elim
      · exact hadj
      · exact hadj.symm
      · exact (hne rfl).elim
  rw [hbi, card_biUnion]
  · have h2 : ∀ e ∈ E2, ((e ×ˢ e).filter fun p ↦ p.1 ≠ p.2).card = 2 := by
      intro e he
      have hcard2 : e.card = 2 := (mem_powersetCard.mp (mem_filter.mp he).1).2
      obtain ⟨x, y, hxy, rfl⟩ := card_eq_two.mp hcard2
      have hfilt : (({x, y} : Finset _) ×ˢ ({x, y} : Finset _)).filter (fun p ↦ p.1 ≠ p.2) =
          {(x, y), (y, x)} := by
        ext ⟨a, b⟩; simp only [mem_filter, mem_product, mem_insert, mem_singleton, Prod.mk.injEq]
        constructor
        · rintro ⟨⟨rfl | rfl, rfl | rfl⟩, hne⟩ <;> [exact (hne rfl).elim; exact Or.inl ⟨rfl, rfl⟩;
            exact Or.inr ⟨rfl, rfl⟩; exact (hne rfl).elim]
        · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> [exact ⟨⟨Or.inl rfl, Or.inr rfl⟩, hxy⟩;
            exact ⟨⟨Or.inr rfl, Or.inl rfl⟩, hxy.symm⟩]
      rw [hfilt, card_pair (fun h ↦ hxy (Prod.mk.inj h).1)]
    rw [sum_congr rfl h2, sum_const, smul_eq_mul, Nat.mul_comm]
    dsimp only [E2, inducedEdgesCount]; congr 1
    exact congrArg Finset.card (by ext e; simp [mem_filter])
  · intro e₁ he₁ e₂ he₂ hne
    refine Finset.disjoint_left.mpr fun ⟨a, b⟩ hp1 hp2 ↦ hne ?_
    simp only [mem_filter, mem_product] at hp1 hp2
    have hc1 := (mem_powersetCard.mp (mem_filter.mp he₁).1).2
    have hc2 := (mem_powersetCard.mp (mem_filter.mp he₂).1).2
    have h1 : ({a, b} : Finset _) = e₁ :=
      eq_of_subset_of_card_le (insert_subset_iff.mpr ⟨hp1.1.1, singleton_subset_iff.mpr hp1.1.2⟩)
        (by rw [hc1, card_pair hp1.2])
    have h2 : ({a, b} : Finset _) = e₂ :=
      eq_of_subset_of_card_le (insert_subset_iff.mpr ⟨hp2.1.1, singleton_subset_iff.mpr hp2.1.2⟩)
        (by rw [hc2, card_pair hp2.2])
    exact h1.symm.trans h2

/-- `FixedDensityConnectedSubgraph` belongs to `NP`. -/
theorem mem_NP : InNP encFDCS FixedDensityConnectedSubgraph := by
  let V : FDCSInstance × List Bool → Bool := fun p ↦
    let G := p.1.graph; let n := G.1; let w := p.2
    let cardS := ((List.range n).filter fun u ↦ w.getD u false).length
    let ordEdges := ((List.range (n * n)).filter fun idx ↦
      w.getD (idx / n) false && w.getD (idx % n) false &&
        (SimpleGraph.encodeFinGraph G).getD idx false).length
    decide (cardS = p.1.size) && maskConnectedBool G w && decide (2 * p.1.minEdges ≤ ordEdges)
  have hV : ComputableInPolyTime (encodeProdList encFDCS id) encodeBool V := by
    let E := encodeProdList encFDCS (id : List Bool → List Bool)
    have hG' : ComputableInPolyTime E SimpleGraph.encodeFinGraph (fun p ↦ p.1.graph) :=
      (pfst.comp (computableInPolyTime_reencode_along
        (pfst : ComputableInPolyTime (encodeProdList SimpleGraph.encodeFinGraph encodeBinaryNatList)
          SimpleGraph.encodeFinGraph Prod.fst)
        (fun x : FDCSInstance ↦ (x.graph, [x.size, x.minEdges])) (fun _ ↦ rfl) (fun _ ↦ rfl))).of_eq
        fun _ ↦ rfl
    have hL : ComputableInPolyTime E encodeBinaryNatList (fun p ↦ [p.1.size, p.1.minEdges]) :=
      (pfst.comp (computableInPolyTime_reencode_along
        (psnd : ComputableInPolyTime (encodeProdList SimpleGraph.encodeFinGraph encodeBinaryNatList)
          encodeBinaryNatList Prod.snd)
        (fun x : FDCSInstance ↦ (x.graph, [x.size, x.minEdges])) (fun _ ↦ rfl) (fun _ ↦ rfl))).of_eq
        fun _ ↦ rfl
    have hsz : ComputableInPolyTime E encodeBinaryNat (fun p ↦ p.1.size) :=
      ((hL.prodMk (pconst 0)).comp computableInPolyTime_getD_binNatList).of_eq fun _ ↦ rfl
    have hme : ComputableInPolyTime E encodeBinaryNat (fun p ↦ p.1.minEdges) :=
      ((hL.prodMk (pconst 1)).comp computableInPolyTime_getD_binNatList).of_eq fun _ ↦ rfl
    have hw : ComputableInPolyTime E (id : List Bool → List Bool) Prod.snd := psnd
    have hn : ComputableInPolyTime E unaryUnit (fun p ↦ p.1.graph.1) :=
      (hG'.comp computableInPolyTime_numVertices_finGraph).of_eq fun _ ↦ rfl
    have hcard : ComputableInPolyTime E encodeBinaryNat
        (fun p ↦ ((List.range p.1.graph.1).filter fun u ↦ p.2.getD u false).length) :=
      ((ComputableInPolyTime.count_lt hn (pget_d (pfst.comp hw) psnd)).comp
        computableInPolyTime_unary_to_bin).of_eq fun _ ↦ rfl
    have hpred : ComputableInPolyTime (encodeProdList E unaryUnit) encodeBool
        (fun q ↦ q.1.2.getD (q.2 / q.1.1.graph.1) false && q.1.2.getD (q.2 % q.1.1.graph.1) false &&
          (SimpleGraph.encodeFinGraph q.1.1.graph).getD q.2 false) := by
      have hG1 : ComputableInPolyTime (encodeProdList E unaryUnit) (id : List Bool → List Bool)
          (fun q ↦ SimpleGraph.encodeFinGraph q.1.1.graph) :=
        computableInPolyTime_reencode_along (pfst.comp hG') id (fun _ ↦ rfl) (fun _ ↦ rfl)
      exact ((pget_d (pfst.comp hw) (pdiv psnd (pfst.comp hn))).and
        (pget_d (pfst.comp hw) (pmod psnd (pfst.comp hn)))).and (pget_d hG1 psnd)
    have hord : ComputableInPolyTime E encodeBinaryNat
        (fun p ↦ ((List.range (p.1.graph.1 * p.1.graph.1)).filter fun idx ↦
          p.2.getD (idx / p.1.graph.1) false && p.2.getD (idx % p.1.graph.1) false &&
            (SimpleGraph.encodeFinGraph p.1.graph).getD idx false).length) :=
      ((ComputableInPolyTime.count_lt (pmul hn hn) hpred).comp
        computableInPolyTime_unary_to_bin).of_eq fun _ ↦ rfl
    exact (((hcard.prodMk hsz).comp computableInPolyTime_eq_bin).and
      ((hG'.prodMk hw).comp computableInPolyTime_maskConnectedBool)).and
      ((((pconst 2).prodMk hme).comp computableInPolyTime_mul_bin).prodMk hord |>.comp
        computableInPolyTime_le_bin)
  refine inNP_iff.mpr ⟨Polynomial.X, V, hV, fun x ↦ ?_⟩
  let _ := Classical.decRel x.graph.2.Adj
  let G := x.graph; let n := G.1
  have hord_eq : ∀ w : List Bool,
      let S : Finset (Fin n) := univ.filter fun v ↦ w.getD v.val false = true
      ((List.range (n * n)).filter fun idx ↦
        w.getD (idx / n) false && w.getD (idx % n) false &&
          (SimpleGraph.encodeFinGraph G).getD idx false).length =
        ((S ×ˢ S).filter fun p ↦ G.2.Adj p.1 p.2).card := by
    intro w S
    rw [← List.toFinset_card_of_nodup (List.nodup_range.filter _)]
    refine Finset.card_bij
      (fun idx hidx ↦
        have hlt : idx < n * n :=
          List.mem_range.mp (List.mem_filter.mp (List.mem_toFinset.mp hidx)).1
        have hnpos : 0 < n := by
          rcases Nat.eq_zero_or_pos n with h0 | hp
          · simp [h0] at hlt
          · exact hp
        (⟨idx / n, Nat.div_lt_of_lt_mul hlt⟩, ⟨idx % n, Nat.mod_lt _ hnpos⟩))
      (fun idx hidx ↦ ?_) (fun i₁ h₁ i₂ h₂ heq ↦ ?_) (fun ⟨u, v⟩ hp ↦ ?_)
    · obtain ⟨hlt, hcond⟩ := List.mem_filter.mp (List.mem_toFinset.mp hidx)
      have hlt' := List.mem_range.mp hlt
      have hnpos : 0 < n := by
        rcases Nat.eq_zero_or_pos n with h0 | hp
        · simp [h0] at hlt'
        · exact hp
      simp only [Bool.and_eq_true] at hcond
      have hidx_eq : idx / n * n + idx % n = idx := by
        rw [Nat.mul_comm]; exact Nat.div_add_mod idx n
      have hadj := finAdjBool_eq G ⟨idx / n, Nat.div_lt_of_lt_mul hlt'⟩
        ⟨idx % n, Nat.mod_lt _ hnpos⟩
      dsimp only [finAdjBool] at hadj; rw [hidx_eq] at hadj
      simp only [S, mem_filter, mem_product, mem_univ, true_and]
      exact ⟨⟨hcond.1.1, hcond.1.2⟩, decide_eq_true_eq.mp (hadj.symm.trans hcond.2)⟩
    · have h1 := congrArg (fun p : Fin n × Fin n ↦ p.1.val) heq
      have h2 := congrArg (fun p : Fin n × Fin n ↦ p.2.val) heq
      dsimp only at h1 h2
      rw [← Nat.div_add_mod i₁ n, ← Nat.div_add_mod i₂ n, h1, h2]
    · simp only [S, mem_filter, mem_product, mem_univ, true_and] at hp
      have hlt : u.val * n + v.val < n * n := by
        have := Nat.mul_le_mul_right n (Nat.succ_le_of_lt u.isLt); rw [Nat.succ_mul] at this; omega
      have hnpos : 0 < n := Nat.pos_of_ne_zero (by omega)
      have hdiv : (u.val * n + v.val) / n = u.val := by
        rw [Nat.mul_comm, Nat.mul_add_div hnpos, Nat.div_eq_of_lt v.isLt, add_zero]
      have hmod : (u.val * n + v.val) % n = v.val := by
        rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt v.isLt]
      have hadj := finAdjBool_eq G u v; dsimp only [finAdjBool] at hadj
      refine ⟨u.val * n + v.val, List.mem_toFinset.mpr (List.mem_filter.mpr
        ⟨List.mem_range.mpr hlt, ?_⟩), Prod.ext (Fin.ext hdiv) (Fin.ext hmod)⟩
      rw [hdiv, hmod, hadj, hp.1.1, hp.1.2, decide_eq_true hp.2]; rfl
  have hcard_eq : ∀ w : List Bool,
      ((List.range n).filter fun u ↦ w.getD u false).length =
        (univ.filter fun v : Fin n ↦ w.getD v.val false = true).card := fun w ↦ by
    rw [← List.toFinset_card_of_nodup (List.nodup_range.filter _)]
    refine Finset.card_bij
      (fun u hu ↦ ⟨u, List.mem_range.mp (List.mem_filter.mp (List.mem_toFinset.mp hu)).1⟩)
      (fun u hu ↦ mem_filter.mpr ⟨mem_univ _, (List.mem_filter.mp (List.mem_toFinset.mp hu)).2⟩)
      (fun _ _ _ _ h ↦ congrArg Fin.val h)
      (fun v hv ↦ ⟨v.val, List.mem_toFinset.mpr
        (List.mem_filter.mpr ⟨List.mem_range.mpr v.isLt, (mem_filter.mp hv).2⟩), rfl⟩)
  constructor
  · rintro ⟨S, hScard, hconn, hedg⟩
    let w : List Bool := (List.range n).map fun u ↦ decide (∃ h : u < n, (⟨u, h⟩ : Fin n) ∈ S)
    have hw_len : w.length ≤ Polynomial.X.eval (encFDCS x).length := by
      have h1 : (encFDCS x).length = n * n + (encodeBinaryNatList [x.size, x.minEdges]).length := by
        rw [encFDCS, length_encodeProdList, SimpleGraph.length_encodeFinGraph]
      have h2 : w.length = n := by simp [w]
      have h3 : n ≤ n * n := Nat.le_mul_self n
      simp only [Polynomial.eval_X]; omega
    have hw_get (v : Fin n) : w.getD v.val false = decide (v ∈ S) := by
      dsimp only [w]; rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range v.isLt]
      simp [v.isLt]
    have hS_eq : univ.filter (fun v : Fin n ↦ w.getD v.val false = true) = S := by
      ext v; rw [mem_filter]; simp only [mem_univ, true_and, hw_get, decide_eq_true_eq]
    refine ⟨w, hw_len, ?_⟩
    dsimp only [V]
    simp only [Bool.and_eq_true, decide_eq_true_eq, maskConnectedBool_eq_true_iff]
    have hset : {v : Fin n | w.getD v.val false = true} = (S : Set (Fin n)) := by
      ext v; simp only [Set.mem_ofPred_eq, hw_get, decide_eq_true_eq, mem_coe]
    have hcard_w : ((List.range n).filter fun u ↦ w.getD u false).length = S.card := by
      rw [hcard_eq w, hS_eq]
    have hord_w : ((List.range (n * n)).filter fun idx ↦
        w.getD (idx / n) false && w.getD (idx % n) false &&
          (SimpleGraph.encodeFinGraph G).getD idx false).length =
        2 * inducedEdgesCount x.graph.2 S := by
      have := hord_eq w; dsimp only at this; rw [hS_eq] at this
      exact this.trans (orderedAdjPairs_eq_two_mul_inducedEdges x.graph.2 S)
    change (((List.range n).filter fun u ↦ w.getD u false).length = x.size ∧ _) ∧ _
    rw [hcard_w, hset, hord_w]; exact ⟨⟨hScard, hconn⟩, by omega⟩
  · rintro ⟨w, -, hVw⟩
    dsimp only [V] at hVw
    simp only [Bool.and_eq_true, decide_eq_true_eq, maskConnectedBool_eq_true_iff] at hVw
    let S : Finset (Fin n) := univ.filter fun v ↦ w.getD v.val false = true
    have hset : (S : Set (Fin n)) = {v : Fin n | w.getD v.val false = true} := by ext v; simp [S]
    have hcard_w : S.card = x.size := (hcard_eq w).symm.trans hVw.1.1
    have hord_w : ((List.range (n * n)).filter fun idx ↦
        w.getD (idx / n) false && w.getD (idx % n) false &&
          (SimpleGraph.encodeFinGraph G).getD idx false).length =
        2 * inducedEdgesCount x.graph.2 S :=
      (hord_eq w).trans (orderedAdjPairs_eq_two_mul_inducedEdges x.graph.2 S)
    have hedg : 2 * x.minEdges ≤ 2 * inducedEdgesCount x.graph.2 S := by
      rw [← hord_w]; exact hVw.2
    exact ⟨S, hcard_w, hset ▸ hVw.1.2, by omega⟩

/-- Fixed accepted `FDCS` instance (`1` vertex, `s = 1`, `τ = 0`). -/
def yesInstance : FDCSInstance := ⟨⟨1, ⊥⟩, 1, 0⟩

private theorem yesInstance_mem : yesInstance ∈ FixedDensityConnectedSubgraph := by
  let _ := Classical.decRel yesInstance.graph.2.Adj
  refine ⟨univ, by decide, ?_, Nat.zero_le _⟩
  rw [SimpleGraph.connected_iff]
  refine ⟨fun u v ↦ ?_, ⟨⟨⟨0, by decide⟩, mem_univ _⟩⟩⟩
  have hu : u.val.val < 1 := u.val.isLt; have hv : v.val.val < 1 := v.val.isLt
  have : u = v := Subtype.ext (Fin.ext (by omega))
  subst this; exact SimpleGraph.Reachable.refl u

/-- Fixed rejected `FDCS` instance (`0` vertices, `s = 1`, `τ = 0`). -/
def noInstance : FDCSInstance := ⟨⟨0, ⊥⟩, 1, 0⟩

private theorem noInstance_notMem : noInstance ∉ FixedDensityConnectedSubgraph := by
  let _ := Classical.decRel noInstance.graph.2.Adj
  rintro ⟨S, hcard, _, _⟩
  have h0 : S.card ≤ 0 := (card_le_univ S).trans_eq (Fintype.card_fin 0)
  change S.card = 1 at hcard; omega

/-- Polynomial-time reduction from `Clique` to `FixedDensityConnectedSubgraph`. -/
def fromClique (x : CliqueInstance) : FDCSInstance :=
  if decide (x.2 = 0) then yesInstance
  else if decide (x.2 = 1) then
    if decide (x.1.1 = 0) then noInstance else yesInstance
  else ⟨x.1, x.2, x.2 * (x.2 - 1) / 2⟩

private theorem computableInPolyTime_fromClique :
    ComputableInPolyTime encodeClique encFDCS fromClique := by
  have hG : ComputableInPolyTime encodeClique SimpleGraph.encodeFinGraph Prod.fst :=
    computableInPolyTime_graph_clique
  have hm : ComputableInPolyTime encodeClique unaryUnit Prod.snd :=
    computableInPolyTime_target_clique
  have hn : ComputableInPolyTime encodeClique unaryUnit (fun x : CliqueInstance ↦ x.1.1) :=
    computableInPolyTime_numVertices_clique
  have hpair : ComputableInPolyTime encodeClique encFDCS
      (fun x : CliqueInstance ↦ ⟨x.1, x.2, x.2 * (x.2 - 1) / 2⟩) := by
    have hmB := hm.comp computableInPolyTime_unary_to_bin
    have hedgB :=
      (pdiv (pmul hm (psub hm (pconst 1))) (pconst 2)).comp computableInPolyTime_unary_to_bin
    have hlist := (hmB.prodMk (hedgB.comp computableInPolyTime_singleton_binNatList)).comp
      computableInPolyTime_cons_binNatList
    exact computableInPolyTime_of_encode_eq (hG.prodMk hlist) fun _ ↦ rfl
  exact (peq hm (pconst 0)).ite (pconst yesInstance)
    ((peq hm (pconst 1)).ite
      ((peq hn (pconst 0)).ite (pconst noInstance) (pconst yesInstance)) hpair)

theorem fromClique_mem_iff (x : CliqueInstance) :
    fromClique x ∈ FixedDensityConnectedSubgraph ↔ x ∈ cliqueLanguage := by
  let _ := Classical.decRel x.1.2.Adj
  dsimp only [fromClique]
  by_cases hm0 : x.2 = 0
  · simp only [decide_eq_true hm0, ↓reduceIte]
    exact ⟨fun _ ↦ mem_cliqueLanguage_iff.mpr ⟨∅, by simp [hm0]⟩, fun _ ↦ yesInstance_mem⟩
  · simp only [decide_eq_false hm0, Bool.false_eq_true, ↓reduceIte]
    by_cases hm1 : x.2 = 1
    · simp only [decide_eq_true hm1, ↓reduceIte]
      by_cases hn0 : x.1.1 = 0
      · simp only [decide_eq_true hn0, ↓reduceIte]
        refine ⟨fun h ↦ (noInstance_notMem h).elim, fun hcl ↦ ?_⟩
        obtain ⟨S, hS⟩ := mem_cliqueLanguage_iff.mp hcl
        have h0 : S.card ≤ 0 := (card_le_univ S).trans_eq (by rw [Fintype.card_fin, hn0])
        have := hS.card_eq; omega
      · simp only [decide_eq_false hn0, Bool.false_eq_true, ↓reduceIte]
        exact ⟨fun _ ↦ mem_cliqueLanguage_iff.mpr
          ⟨{⟨0, Nat.pos_of_ne_zero hn0⟩}, by simp [hm1]⟩, fun _ ↦ yesInstance_mem⟩
    · simp only [decide_eq_false hm1, Bool.false_eq_true, ↓reduceIte]
      have hm_ge2 : 2 ≤ x.2 := by omega
      rw [mem_cliqueLanguage_iff, mem_fixedDensityConnectedSubgraph_iff]
      constructor
      · rintro ⟨S, hScard, _, hedg⟩
        dsimp only at S hScard hedg
        have hpow : (S.powersetCard 2).card = x.2 * (x.2 - 1) / 2 := by
          rw [card_powersetCard, hScard, Nat.choose_two_right]
        have hfilt_eq : ((S.powersetCard 2).filter
            fun e ↦ ∃ u ∈ e, ∃ v ∈ e, x.1.2.Adj u v) = S.powersetCard 2 := by
          refine eq_of_subset_of_card_le (filter_subset _ _) ?_
          rw [hpow]; convert hedg using 1
          exact congrArg Finset.card (by ext e; simp [mem_filter])
        refine ⟨S, ?_⟩
        rw [SimpleGraph.isNClique_iff]
        refine ⟨fun u hu v hv huv ↦ ?_, hScard⟩
        have he : ({u, v} : Finset _) ∈ S.powersetCard 2 :=
          mem_powersetCard.mpr
            ⟨insert_subset_iff.mpr ⟨hu, singleton_subset_iff.mpr hv⟩, card_pair huv⟩
        rw [← hfilt_eq, mem_filter] at he
        obtain ⟨_, a, ha, b, hb, hadj⟩ := he
        simp only [mem_insert, mem_singleton] at ha hb
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
        · exact (hadj.ne rfl).elim
        · exact hadj
        · exact hadj.symm
        · exact (hadj.ne rfl).elim
      · rintro ⟨S, hcl⟩
        rw [SimpleGraph.isNClique_iff] at hcl
        obtain ⟨hclique, hScard⟩ := hcl
        obtain ⟨v₀, hv₀⟩ := card_pos.mp (by omega : 0 < S.card)
        refine ⟨S, hScard, ?_, ?_⟩
        · rw [SimpleGraph.connected_iff]
          refine ⟨fun u w ↦ ?_, ⟨⟨v₀, hv₀⟩⟩⟩
          by_cases huw : u = w
          · subst huw; exact SimpleGraph.Reachable.refl u
          · have hadj : (x.1.2.induce (S : Set (Fin x.1.1))).Adj u w :=
              hclique u.property w.property (Subtype.coe_ne_coe.mpr huw)
            exact hadj.reachable
        · dsimp only [inducedEdgesCount]
          have hfilt : ((S.powersetCard 2).filter fun e ↦ ∃ u ∈ e, ∃ v ∈ e, x.1.2.Adj u v) =
              S.powersetCard 2 := by
            refine filter_true_of_mem fun e he ↦ ?_
            obtain ⟨heS, hc2⟩ := mem_powersetCard.mp he
            obtain ⟨u, v, huv, rfl⟩ := card_eq_two.mp hc2
            exact ⟨u, mem_insert_self _ _, v, mem_insert_of_mem (mem_singleton_self _),
              hclique (heS (mem_insert_self _ _))
                (heS (mem_insert_of_mem (mem_singleton_self _))) huv⟩
          have hcard_f : #({e ∈ powersetCard 2 S | ∃ u ∈ e, ∃ v ∈ e, x.1.2.Adj u v}) =
              x.2 * (x.2 - 1) / 2 := by
            rw [hfilt, card_powersetCard, hScard, Nat.choose_two_right]
          convert hcard_f.ge using 1
          exact congrArg Finset.card (by ext e; simp [mem_filter])

end FixedDensityConnectedSubgraph

/-- `Clique` reduces in polynomial time to `FixedDensityConnectedSubgraph`. -/
theorem polyTimeReducible_Clique_FixedDensityConnectedSubgraph :
    PolyTimeManyOneReducible encodeClique encFDCS cliqueLanguage FixedDensityConnectedSubgraph :=
  polyTimeManyOneReducible_iff.mpr ⟨FixedDensityConnectedSubgraph.fromClique,
    FixedDensityConnectedSubgraph.computableInPolyTime_fromClique,
    fun x ↦ (FixedDensityConnectedSubgraph.fromClique_mem_iff x).symm⟩

/-- `FixedDensityConnectedSubgraph` is `NP`-hard. -/
theorem FixedDensityConnectedSubgraph_npHard :
    IsNPHard encFDCS FixedDensityConnectedSubgraph :=
  IsNPHard.of_threeSAT_reducible
    ((polyTimeManyOneReducible_threeSAT_independentSet.trans
      polyTimeManyOneReducible_independentSet_clique).trans
      polyTimeReducible_Clique_FixedDensityConnectedSubgraph)

/-- **Fixed-Density Connected Subgraph (FDCS) is `NP`-complete.** -/
theorem FixedDensityConnectedSubgraph_npComplete :
    IsNPComplete encFDCS FixedDensityConnectedSubgraph :=
  isNPComplete_iff.mpr ⟨FixedDensityConnectedSubgraph.mem_NP, FixedDensityConnectedSubgraph_npHard⟩

end PaperLib.Computability.Complexity

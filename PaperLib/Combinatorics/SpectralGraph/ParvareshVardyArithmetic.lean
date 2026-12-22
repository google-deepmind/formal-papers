module

public import PaperLib.Combinatorics.SpectralGraph.ParvareshVardyCode
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Data.Nat.Log
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.BinaryArithmetic
import PaperLib.Computability.Complexity.PolynomialTime.Combinators
import PaperLib.Computability.Complexity.PolynomialTime.Composition

/-!
# Executable Parvaresh–Vardy Polynomial Arithmetic over Explicit Binary Fields

Bit-level arithmetic in `𝔽_{2^t}[X] / (X ^ (2 * 3 ^ k) + X ^ (3 ^ k) + 1)` over an explicit
irreducible-polynomial presentation of `𝔽_{2^t}`, algebraic agreement with `pvNeighbor`,
polynomial-time computability (`MultiTapePolyTime`), and polynomial-size De Morgan neighbor-list
circuits (`BooleanCircuit.MultiCircuit`), under standard Lean axioms.

## Main definitions

* `PaperLib.ParvareshVardy.encPvParam`, `pvNeighborBits`, `pvNeighborNat`: parameter encoding and
  executable Parvaresh–Vardy neighbor functions.

## Main results

* `PaperLib.ParvareshVardy.computableInPolyTime_pvNeighborBits`: polynomial-time computability.
* `PaperLib.ParvareshVardy.isBipartiteExpander_pvNeighborNat`: lossless bipartite expansion.
* `PaperLib.ParvareshVardy.exists_circuit_pvNeighborNat`: polynomial-size neighbor-list circuits.

## References

* V. Guruswami, C. Umans, and S. Vadhan, *Unbalanced expanders and randomness extractors from
  Parvaresh–Vardy codes*, J. ACM 56(4):1–34, 2009. doi:10.1145/1538902.1538904.
* R. Lidl and H. Niederreiter, *Finite Fields*, 2nd ed., Cambridge Univ. Press, 1997.
-/

public section

namespace PaperLib.ParvareshVardy

open Polynomial Finset BooleanCircuit
open _root_.Computability PaperLib.Computability PaperLib.Computability.PolyCombinators
open PaperLib.ProofComplexity

/-! ### Self-Contained Binary Field Arithmetic over `𝔽₂[X] / (m)` -/

private def zmod2OfBool (b : Bool) : ZMod 2 := if b then 1 else 0
private def zmod2EquivBool : ZMod 2 ≃ Bool where
  toFun x := decide (x = 1); invFun := zmod2OfBool
  left_inv x := by fin_cases x <;> rfl
  right_inv b := by cases b <;> rfl
private theorem zmod2OfBool_xor (a b : Bool) :
    zmod2OfBool (a ^^ b) = zmod2OfBool a + zmod2OfBool b := by cases a <;> cases b <;> rfl
private theorem zmod2OfBool_mod2 (n : ℕ) : zmod2OfBool (decide (n % 2 = 1)) = (n : ZMod 2) := by
  have hmod : n % 2 = 0 ∨ n % 2 = 1 := Nat.mod_two_eq_zero_or_one n
  rw [show (n : ZMod 2) = ((2 * (n / 2) + n % 2 : ℕ) : ZMod 2) by rw [Nat.div_add_mod]]
  push_cast; rw [show (2 : ZMod 2) = 0 from rfl, zero_mul, zero_add]
  rcases hmod with h | h <;> simp [h, zmod2OfBool]
private noncomputable def polyOfBits (w : List Bool) : (ZMod 2)[X] :=
  ∑ i ∈ Finset.range w.length, C (zmod2OfBool (w.getD i false)) * X ^ i
private theorem coeff_polyOfBits (w : List Bool) (i : ℕ) :
    (polyOfBits w).coeff i = zmod2OfBool (w.getD i false) := by
  simp only [polyOfBits, Polynomial.finsetSum_coeff, coeff_C_mul, coeff_X_pow, mul_ite, mul_one,
    mul_zero]
  by_cases hi : i < w.length
  · rw [Finset.sum_eq_single i (fun j _ hj ↦ by simp [hj.symm])
      (fun h ↦ absurd (Finset.mem_range.2 hi) h)]; simp
  · rw [Finset.sum_eq_zero fun j hj ↦ by
      have : j ≠ i := fun h ↦ hi (h ▸ Finset.mem_range.1 hj); simp [this.symm]]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (not_lt.1 hi)]; rfl
private theorem polyOfBits_ext {w₁ w₂ : List Bool}
    (h : ∀ i, w₁.getD i false = w₂.getD i false) : polyOfBits w₁ = polyOfBits w₂ := by
  ext i; simp only [coeff_polyOfBits, h]
private theorem polyOfBits_take_eq {t : ℕ} {w : List Bool}
    (hw : ∀ i ≥ t, w.getD i false = false) : polyOfBits (w.take t) = polyOfBits w := by
  apply polyOfBits_ext; intro i; by_cases hi : i < t
  · simp [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hi]
  · rw [hw i (not_lt.1 hi), List.getD_eq_getElem?_getD,
      List.getElem?_eq_none ((List.length_take_le t w).trans (not_lt.1 hi))]; rfl
private theorem natDegree_polyOfBits_lt {n : ℕ} (hn : 0 < n) {w : List Bool}
    (hw : ∀ i ≥ n, w.getD i false = false) : (polyOfBits w).natDegree < n := by
  rw [← polyOfBits_take_eq hw, polyOfBits]; refine (natDegree_sum_le _ _).trans_lt ?_
  rw [Finset.fold_max_lt]; exact ⟨hn, fun i hi ↦ (natDegree_C_mul_X_pow_le _ _).trans_lt
    ((Finset.mem_range.1 hi).trans_le (List.length_take_le n w))⟩
private theorem polyOfBits_monic_deg {t : ℕ} {w : List Bool}
    (hlen : w.length = t + 1) (htop : w.getD t false = true) :
    (polyOfBits w).Monic ∧ (polyOfBits w).natDegree = t := by
  have hle : (polyOfBits w).natDegree ≤ t := Nat.lt_succ_iff.1
    (natDegree_polyOfBits_lt (Nat.succ_pos t) fun i hi ↦ by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl)
  have hct : (polyOfBits w).coeff t = 1 := by rw [coeff_polyOfBits, htop]; rfl
  have hdeg : (polyOfBits w).natDegree = t :=
    le_antisymm hle (Polynomial.le_natDegree_of_ne_zero (by rw [hct]; decide))
  exact ⟨by rw [Polynomial.Monic, Polynomial.leadingCoeff, hdeg, hct], hdeg⟩
private theorem encodeBinaryNat_len_le_iff (a t : ℕ) : (encodeBinaryNat a).length ≤ t ↔ a < 2 ^ t :=
  ⟨fun h ↦ (lt_two_pow_length_encodeBinaryNat a).trans_le (Nat.pow_le_pow_right (by decide) h),
   fun h ↦ length_encodeBinaryNat_le_of_lt_two_pow a t h⟩
private theorem encodeBinaryNat_getD_top {c t : ℕ} (h : (encodeBinaryNat c).length = t + 1) :
    (encodeBinaryNat c).getD t false = true := by
  by_contra hfl; have hf : (encodeBinaryNat c).getD t false = false := Bool.eq_false_iff.2 hfl
  have hbit (i : ℕ) : c.testBit i = (lsbValue ((encodeBinaryNat c).take t)).testBit i := by
    have h1 := testBit_lsbValue (encodeBinaryNat c) i
    rw [lsbValue, evalBits_encodeBinaryNat] at h1; rw [h1, testBit_lsbValue]
    by_cases hi : i < t
    · simp [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hi]
    · by_cases hit : i = t
      · subst hit; rw [hf, List.getD_eq_getElem?_getD,
          List.getElem?_eq_none (List.length_take_le _ _)]; rfl
      · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega),
          List.getD_eq_getElem?_getD,
          List.getElem?_eq_none ((List.length_take_le _ _).trans (by omega))]
  have hlt : c < 2 ^ t := (Nat.eq_of_testBit_eq hbit) ▸ (lsbValue_lt_two_pow _).trans_le
    (Nat.pow_le_pow_right (by decide) (List.length_take_le _ _))
  have := (encodeBinaryNat_len_le_iff c t).2 hlt; omega
private theorem exists_code_of_poly (f : (ZMod 2)[X]) :
    ∃ c : ℕ, polyOfBits (encodeBinaryNat c) = f := by
  let w := (List.range (f.natDegree + 1)).map fun i ↦ decide (f.coeff i = 1)
  refine ⟨lsbValue w, ?_⟩; ext i; rw [coeff_polyOfBits]
  have h1 := testBit_lsbValue (encodeBinaryNat (lsbValue w)) i
  rw [lsbValue, evalBits_encodeBinaryNat] at h1; rw [← h1, testBit_lsbValue]
  by_cases hi : i < f.natDegree + 1
  · rw [show w.getD i false = decide (f.coeff i = 1) from getD_map_range_lt _ false hi]
    exact zmod2EquivBool.left_inv (f.coeff i)
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp [w]; omega)]
    exact (Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)).symm
private def polyMul2Bits (t : ℕ) (a b : List Bool) : List Bool :=
  (List.range (2 * t)).map fun k ↦ decide (((List.range t).filter fun i ↦
    a.getD i false && decide (i ≤ k) && decide (k - i < t) && b.getD (k - i) false).length % 2 = 1)
private theorem length_polyMul2Bits (t : ℕ) (a b : List Bool) :
    (polyMul2Bits t a b).length = 2 * t := by simp [polyMul2Bits]
private theorem polyOfBits_polyMul2Bits (t : ℕ) (a b : List Bool) :
    polyOfBits (polyMul2Bits t a b) = polyOfBits (a.take t) * polyOfBits (b.take t) := by
  ext k; rw [coeff_polyOfBits, Polynomial.coeff_mul]
  have htake (w : List Bool) (i : ℕ) :
      (polyOfBits (w.take t)).coeff i = if i < t then zmod2OfBool (w.getD i false) else 0 := by
    rw [coeff_polyOfBits]; by_cases hi : i < t
    · simp [hi, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hi]
    · simp only [hi, ↓reduceIte]; rw [List.getD_eq_getElem?_getD,
        List.getElem?_eq_none ((List.length_take_le t w).trans (not_lt.1 hi))]; rfl
  by_cases hk : k < 2 * t
  · rw [polyMul2Bits, getD_map_range_lt _ false hk, zmod2OfBool_mod2,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun x y ↦ (polyOfBits (a.take t)).coeff x * (polyOfBits (b.take t)).coeff y)]
    let P (i : ℕ) : Bool :=
      a.getD i false && decide (i ≤ k) && decide (k - i < t) && b.getD (k - i) false
    have hcard : (((List.range t).filter P).length : ZMod 2) =
        ∑ i ∈ Finset.range t, if P i = true then (1 : ZMod 2) else 0 := by
      rw [← List.toFinset_card_of_nodup (List.nodup_range.filter _),
        show ((List.range t).filter P).toFinset = (Finset.range t).filter (P · = true) by
          ext i; simp only [List.mem_toFinset, List.mem_filter, List.mem_range, Finset.mem_filter,
            Finset.mem_range], Finset.card_filter, Nat.cast_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> simp
    change (((List.range t).filter P).length : ZMod 2) = _; rw [hcard]
    have hsub1 : (∑ i ∈ Finset.range t, if P i = true then (1 : ZMod 2) else 0) =
        ∑ i ∈ Finset.range (min t (k + 1)),
          (polyOfBits (a.take t)).coeff i * (polyOfBits (b.take t)).coeff (k - i) := by
      rw [← Finset.sum_subset (Finset.range_mono (Nat.min_le_left t (k + 1)))]
      · refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hi' := Finset.mem_range.1 hi
        have hit : i < t := lt_of_lt_of_le hi' (Nat.min_le_left _ _)
        have hik : i ≤ k := Nat.lt_succ_iff.1 (lt_of_lt_of_le hi' (Nat.min_le_right _ _))
        dsimp only [P]; rw [htake a i, htake b (k - i), ite_eq_left hit]
        by_cases hki : k - i < t
        · simp only [hik, decide_true, Bool.and_true, hki, ↓reduceIte]
          cases a.getD i false <;> cases b.getD (k - i) false <;> rfl
        · simp [hki]
      · intro i hi hni; have := Finset.mem_range.1 hi
        have : ¬ i < min t (k + 1) := fun h ↦ hni (Finset.mem_range.2 h)
        simp [P, Nat.not_le.2 (show k < i by omega)]
    rw [hsub1]; symm; rw [← Finset.sum_subset (Finset.range_mono (Nat.min_le_right t (k + 1)))]
    intro i hi hni; have := Finset.mem_range.1 hi
    have : ¬ i < min t (k + 1) := fun h ↦ hni (Finset.mem_range.2 h)
    rw [htake a i, ite_eq_right (not_lt.2 (show t ≤ i by omega)), zero_mul]
  · rw [List.getD_eq_getElem?_getD,
      List.getElem?_eq_none (by rw [length_polyMul2Bits]; exact not_lt.1 hk)]
    change (0 : ZMod 2) = _; symm; refine Finset.sum_eq_zero fun ij hij ↦ ?_
    have hsum := Finset.mem_antidiagonal.1 hij; rw [htake a ij.1, htake b ij.2]
    by_cases h1 : ij.1 < t <;> [simp [show ¬ ij.2 < t by omega]; simp [h1]]
private def polyMul2Eq (t a b c : ℕ) : Bool :=
  let prod := polyMul2Bits t (encodeBinaryNat a) (encodeBinaryNat b)
  (List.range (2 * t)).all fun k ↦ prod.getD k false == (encodeBinaryNat c).getD k false
private def isIrredCode (searchBound t c : ℕ) : Bool :=
  decide ((encodeBinaryNat c).length = t + 1) &&
    (List.range searchBound).all fun a ↦
      if decide (a < 2) || decide (t < (encodeBinaryNat a).length) then true
      else (List.range searchBound).all fun b ↦
        if decide (b < 2) || decide (t < (encodeBinaryNat b).length) then true
        else !polyMul2Eq t a b c
private def leastIrredCode (searchBound t : ℕ) : ℕ :=
  ((List.range searchBound).filter fun i ↦
    (List.range (i + 1)).all fun j ↦ !isIrredCode searchBound t j).length
private theorem exists_irreducible_zmod2 {t : ℕ} (ht : t ≠ 0) :
    ∃ f : (ZMod 2)[X], f.Monic ∧ f.natDegree = t ∧ Irreducible f := by
  have : NeZero t := ⟨ht⟩; let K := GaloisField 2 t; let _ : Fintype K := Fintype.ofFinite K
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Kˣ)
  have hint : IsIntegral (ZMod 2) (g : K) := Algebra.IsIntegral.isIntegral (g : K)
  refine ⟨minpoly (ZMod 2) (g : K), minpoly.monic hint, ?_, minpoly.irreducible hint⟩
  have htop : IntermediateField.adjoin (ZMod 2) ({(g : K)} : Set K) = ⊤ := by
    rw [eq_top_iff]; intro x _; by_cases hx : x = 0
    · rw [hx]; exact zero_mem _
    · obtain ⟨n, hn⟩ := hg (Units.mk0 x hx)
      have hgx : (g : K) ^ n = x := by
        simpa [Units.val_zpow_eq_zpow_val] using congrArg (fun u : Kˣ ↦ (u : K)) hn
      rw [← hgx]; exact zpow_mem (IntermediateField.subset_adjoin _ _ (Set.mem_singleton _)) n
  have hfin : Module.finrank (ZMod 2) K = (minpoly (ZMod 2) (g : K)).natDegree := by
    rw [← IntermediateField.adjoin.finrank hint, htop]
    exact (LinearEquiv.finrank_eq IntermediateField.topEquiv.toLinearEquiv).symm
  have hcard1 : Fintype.card K = 2 ^ t := by
    rw [← Nat.card_eq_fintype_card]; exact GaloisField.card 2 t ht
  have hcard2 : Fintype.card K = 2 ^ Module.finrank (ZMod 2) K := by
    simpa [ZMod.card] using Module.card_eq_pow_finrank (K := ZMod 2) (V := K)
  rw [← hfin]; exact Nat.pow_right_injective (by decide : 1 < 2) (hcard2.symm.trans hcard1)
private theorem polyOfBits_encode_deg {a : ℕ} (ha : a ≠ 0) :
    (polyOfBits (encodeBinaryNat a)).Monic ∧
      (polyOfBits (encodeBinaryNat a)).natDegree + 1 = (encodeBinaryNat a).length := by
  have hpos : 0 < (encodeBinaryNat a).length := by
    by_contra h0; have := (encodeBinaryNat_len_le_iff a 0).1 (by omega); omega
  have hk : (encodeBinaryNat a).length = ((encodeBinaryNat a).length - 1) + 1 := by omega
  obtain ⟨hm, hd⟩ := polyOfBits_monic_deg hk (encodeBinaryNat_getD_top hk)
  exact ⟨hm, by omega⟩
private theorem isIrredCode_iff {searchBound t c : ℕ} (ht : 1 ≤ t)
    (hB : 2 ^ (t + 1) ≤ searchBound) :
    isIrredCode searchBound t c = true ↔
      (polyOfBits (encodeBinaryNat c)).Monic ∧ (polyOfBits (encodeBinaryNat c)).natDegree = t ∧
        Irreducible (polyOfBits (encodeBinaryNat c)) := by
  have h2t_le : 2 ^ t ≤ searchBound := (Nat.pow_le_pow_right (by decide) (Nat.le_succ t)).trans hB
  have hcode_deg (a : ℕ) : (2 ≤ a ∧ a < 2 ^ t) ↔
      1 ≤ (polyOfBits (encodeBinaryNat a)).natDegree ∧
        (polyOfBits (encodeBinaryNat a)).natDegree < t := by
    by_cases ha0 : a = 0
    · subst ha0; simp [polyOfBits, encodeBinaryNat_def]
    · have hd := (polyOfBits_encode_deg ha0).2
      have h1 : (encodeBinaryNat a).length ≤ 1 ↔ a < 2 := by
        simpa using encodeBinaryNat_len_le_iff a 1
      rw [← encodeBinaryNat_len_le_iff a t]; omega
  have hmulEq (a b : ℕ) (ha : a < 2 ^ t) (hb : b < 2 ^ t) (hc : c < 2 ^ (t + 1)) :
      polyMul2Eq t a b c = true ↔
        polyOfBits (encodeBinaryNat a) * polyOfBits (encodeBinaryNat b) =
          polyOfBits (encodeBinaryNat c) := by
    have hc_len : (encodeBinaryNat c).length ≤ 2 * t :=
      ((encodeBinaryNat_len_le_iff c (t + 1)).2 hc).trans (by omega)
    rw [← List.take_of_length_le ((encodeBinaryNat_len_le_iff a t).2 ha),
      ← List.take_of_length_le ((encodeBinaryNat_len_le_iff b t).2 hb), ← polyOfBits_polyMul2Bits]
    simp only [polyMul2Eq, List.all_eq_true, List.mem_range, beq_iff_eq]
    refine ⟨fun hall ↦ polyOfBits_ext fun k ↦ ?_, fun hpeq k _ ↦ ?_⟩
    · by_cases hk : k < 2 * t
      · exact hall k hk
      · rw [List.getD_eq_getElem?_getD,
          List.getElem?_eq_none (by rw [length_polyMul2Bits]; exact not_lt.1 hk),
          List.getD_eq_getElem?_getD, List.getElem?_eq_none (hc_len.trans (not_lt.1 hk))]
    · have := congrArg (fun p : (ZMod 2)[X] ↦ p.coeff k) hpeq
      simp only [coeff_polyOfBits] at this; exact zmod2EquivBool.symm.injective this
  simp only [isIrredCode, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range]
  constructor
  · rintro ⟨hlen, hno⟩
    obtain ⟨hmon, hdeg⟩ := polyOfBits_monic_deg hlen (encodeBinaryNat_getD_top hlen)
    have hc_lt : c < 2 ^ (t + 1) := (encodeBinaryNat_len_le_iff c (t + 1)).1 hlen.le
    refine ⟨hmon, hdeg, fun hu ↦ by have := Polynomial.natDegree_eq_zero_of_isUnit hu; omega,
      fun p q hpq ↦ ?_⟩
    by_contra hne; push Not at hne
    have hp0 : p ≠ 0 := fun h ↦ hmon.ne_zero (by rw [hpq, h, zero_mul])
    have hq0 : q ≠ 0 := fun h ↦ hmon.ne_zero (by rw [hpq, h, mul_zero])
    have hdeg1 : ∀ {r : (ZMod 2)[X]}, r ≠ 0 → ¬ IsUnit r → 1 ≤ r.natDegree := fun {r} hr0 hru ↦ by
      by_contra h0; exact hru (Polynomial.isUnit_iff_degree_eq_zero.2
        ((Polynomial.degree_eq_natDegree hr0).trans (by simp [show r.natDegree = 0 by omega])))
    have hpdeg := hdeg1 hp0 hne.1; have hqdeg := hdeg1 hq0 hne.2
    have hsum : p.natDegree + q.natDegree = t := by
      rw [← Polynomial.natDegree_mul hp0 hq0, ← hpq, hdeg]
    obtain ⟨a, ha⟩ := exists_code_of_poly p; obtain ⟨b, hb⟩ := exists_code_of_poly q
    obtain ⟨ha2, halt⟩ := (hcode_deg a).2 (by rw [ha]; omega)
    obtain ⟨hb2, hblt⟩ := (hcode_deg b).2 (by rw [hb]; omega)
    have hab := hno a (lt_of_lt_of_le halt h2t_le)
    rw [show (decide (a < 2) || decide (t < (encodeBinaryNat a).length)) = false by
      simp [show ¬ a < 2 by omega, (encodeBinaryNat_len_le_iff a t).2 halt]] at hab
    simp only [Bool.false_eq_true, ↓reduceIte, List.all_eq_true, List.mem_range] at hab
    have hbb := hab b (lt_of_lt_of_le hblt h2t_le)
    rw [show (decide (b < 2) || decide (t < (encodeBinaryNat b).length)) = false by
      simp [show ¬ b < 2 by omega, (encodeBinaryNat_len_le_iff b t).2 hblt]] at hbb
    simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_eq_true'] at hbb
    exact Bool.false_ne_true (hbb.symm.trans ((hmulEq a b halt hblt hc_lt).2 (by rw [ha, hb, hpq])))
  · rintro ⟨_, hdeg, hirr⟩
    have hc0 : c ≠ 0 := by rintro rfl; simp [polyOfBits, encodeBinaryNat_def] at hdeg; omega
    have hclen : (encodeBinaryNat c).length = t + 1 := by
      have := (polyOfBits_encode_deg hc0).2; omega
    have hc_lt : c < 2 ^ (t + 1) := (encodeBinaryNat_len_le_iff c (t + 1)).1 hclen.le
    refine ⟨hclen, fun a _ ↦ ?_⟩
    by_cases ha : (decide (a < 2) || decide (t < (encodeBinaryNat a).length)) = true
    · rw [ite_eq_left ha]
    · rw [ite_eq_right ha]; simp only [List.all_eq_true, List.mem_range]
      simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_lt] at ha; intro b _
      by_cases hb : (decide (b < 2) || decide (t < (encodeBinaryNat b).length)) = true
      · rw [ite_eq_left hb]
      · rw [ite_eq_right hb]; simp only [Bool.not_eq_true']
        simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_lt] at hb
        apply Bool.eq_false_iff.2; intro htrue
        have heq := (hmulEq a b ((encodeBinaryNat_len_le_iff a t).1 ha.2)
          ((encodeBinaryNat_len_le_iff b t).1 hb.2) hc_lt).1 htrue
        have ha_deg := ((hcode_deg a).1 ⟨ha.1, (encodeBinaryNat_len_le_iff a t).1 ha.2⟩).1
        have hb_deg := ((hcode_deg b).1 ⟨hb.1, (encodeBinaryNat_len_le_iff b t).1 hb.2⟩).1
        rcases hirr.isUnit_or_isUnit heq.symm with hu | hu <;>
          have := Polynomial.natDegree_eq_zero_of_isUnit hu <;> omega
private theorem leastIrredCode_spec {searchBound t : ℕ} (ht : 1 ≤ t)
    (hB : 2 ^ (t + 1) ≤ searchBound) :
    leastIrredCode searchBound t = leastIrredCode (2 ^ (t + 1)) t ∧
      isIrredCode (2 ^ (t + 1)) t (leastIrredCode (2 ^ (t + 1)) t) = true := by
  have hex : ∃ c < 2 ^ (t + 1), isIrredCode (2 ^ (t + 1)) t c = true := by
    obtain ⟨f, hmon, hdeg, hirr⟩ := exists_irreducible_zmod2 (show t ≠ 0 by omega)
    obtain ⟨c, hc⟩ := exists_code_of_poly f
    have hirrC := (isIrredCode_iff ht le_rfl (c := c)).2 ⟨hc ▸ hmon, hc ▸ hdeg, hc ▸ hirr⟩
    have hlen : (encodeBinaryNat c).length = t + 1 := by
      have h' := hirrC; simp only [isIrredCode, Bool.and_eq_true, decide_eq_true_eq] at h'
      exact h'.1
    exact ⟨c, (encodeBinaryNat_len_le_iff c (t + 1)).1 hlen.le, hirrC⟩
  have hchar (B : ℕ) (hB' : 2 ^ (t + 1) ≤ B) : leastIrredCode B t = Nat.find hex := by
    set c₀ := Nat.find hex; have hc₀_spec := Nat.find_spec hex
    have hagree (c : ℕ) : isIrredCode B t c = isIrredCode (2 ^ (t + 1)) t c :=
      Bool.eq_iff_iff.2 ((isIrredCode_iff ht hB').trans (isIrredCode_iff ht le_rfl).symm)
    have hfilt : (List.range B).filter (fun i ↦
        (List.range (i + 1)).all fun j ↦ !isIrredCode B t j) =
        (List.range B).filter fun i ↦ decide (i < c₀) := by
      refine List.filter_congr fun i _ ↦ Bool.eq_iff_iff.2 ?_
      simp only [List.all_eq_true, List.mem_range, Bool.not_eq_true', decide_eq_true_eq]
      refine ⟨fun hall ↦ ?_, fun hilt j hj ↦ ?_⟩
      · by_contra hge; have hfl := hall c₀ (by omega); rw [hagree] at hfl
        exact Bool.false_ne_true (hfl.symm.trans hc₀_spec.2)
      · rw [hagree]; apply Bool.eq_false_iff.2; intro htr
        exact Nat.find_min hex (show j < c₀ by omega)
          ⟨lt_trans (show j < c₀ by omega) hc₀_spec.1, htr⟩
    rw [leastIrredCode, hfilt, length_filter_range_lt B c₀ (lt_of_lt_of_le hc₀_spec.1 hB').le]
  rw [hchar searchBound hB, hchar (2 ^ (t + 1)) le_rfl]; exact ⟨rfl, (Nat.find_spec hex).2⟩
private noncomputable def modulusPoly (t : ℕ) : (ZMod 2)[X] :=
  polyOfBits (encodeBinaryNat (leastIrredCode (2 ^ (t + 1)) t))
private theorem modulusPoly_spec {t : ℕ} (ht : t ≠ 0) :
    (modulusPoly t).Monic ∧ (modulusPoly t).natDegree = t ∧ Irreducible (modulusPoly t) :=
  (isIrredCode_iff (Nat.pos_of_ne_zero ht) le_rfl).1
    (leastIrredCode_spec (Nat.pos_of_ne_zero ht) le_rfl).2
private abbrev BinField (t : ℕ) : Type := AdjoinRoot (modulusPoly t)
private theorem binField_fact {t : ℕ} (ht : t ≠ 0) : Fact (Irreducible (modulusPoly t)) :=
  ⟨(modulusPoly_spec ht).2.2⟩
private noncomputable def equivBits {t : ℕ} (ht : t ≠ 0) : BinField t ≃ (Fin t → Bool) := by
  haveI := binField_fact ht
  let pb := AdjoinRoot.powerBasis (modulusPoly_spec ht).1.ne_zero
  have hdim : pb.dim = t := by rw [AdjoinRoot.powerBasis_dim, (modulusPoly_spec ht).2.1]
  exact pb.basis.equivFun.toEquiv.trans (Equiv.arrowCongr (finCongr hdim) zmod2EquivBool)
@[instance_reducible]
private noncomputable def binFieldFintype {t : ℕ} (ht : t ≠ 0) : Fintype (BinField t) :=
  Fintype.ofEquiv (Fin t → Bool) (equivBits ht).symm
private theorem binField_card {t : ℕ} (ht : t ≠ 0) :
    @Fintype.card (BinField t) (binFieldFintype ht) = 2 ^ t := by
  let _ := binFieldFintype ht; rw [Fintype.card_congr (equivBits ht)]; simp
private noncomputable def toF {t : ℕ} (_ : t ≠ 0) (a : List Bool) : BinField t :=
  AdjoinRoot.mk (modulusPoly t) (polyOfBits (a.take t))
private theorem equivBits_toF {t : ℕ} (ht : t ≠ 0) (a : List Bool) (j : Fin t) :
    equivBits ht (toF ht a) j = a.getD j.val false := by
  have := binField_fact ht; let pb := AdjoinRoot.powerBasis (modulusPoly_spec ht).1.ne_zero
  have hdim : pb.dim = t := by rw [AdjoinRoot.powerBasis_dim, (modulusPoly_spec ht).2.1]
  have hmk : toF ht a = ∑ i : Fin pb.dim, zmod2OfBool (a.getD i.val false) • pb.basis i := by
    dsimp only [toF]
    have hpoly : polyOfBits (a.take t) =
        ∑ i : Fin pb.dim, C (zmod2OfBool (a.getD i.val false)) * X ^ i.val := by
      ext k; rw [coeff_polyOfBits, Polynomial.finsetSum_coeff]
      simp only [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
      by_cases hk : k < t
      · rw [Finset.sum_eq_single ⟨k, by omega⟩
          (fun i _ hi ↦ by have : i.val ≠ k := fun h ↦ hi (Fin.ext h); simp [this.symm])
          (fun h ↦ absurd (Finset.mem_univ _) h)]
        simp [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hk]
      · rw [Finset.sum_eq_zero fun i _ ↦ by
          have : k ≠ i.val := fun h ↦ hk (h ▸ Nat.lt_of_lt_of_eq i.isLt hdim); simp [this]]
        rw [List.getD_eq_getElem?_getD,
          List.getElem?_eq_none ((List.length_take_le t a).trans (not_lt.1 hk))]; rfl
    rw [hpoly, map_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_mul, map_pow, AdjoinRoot.mk_C, AdjoinRoot.mk_X, pb.basis_eq_pow]
    exact (Algebra.smul_def _ _).symm
  change zmod2EquivBool (pb.basis.equivFun (toF ht a) ((finCongr hdim).symm j)) = _
  rw [hmk, map_sum]
  simp only [Module.Basis.equivFun_apply, map_smul, Module.Basis.repr_self, Finset.sum_apply,
    Pi.smul_apply, Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, finCongr_symm, finCongr_apply, Fin.val_cast]
  exact zmod2EquivBool.right_inv _
private theorem toF_ext {t : ℕ} (ht : t ≠ 0) {a b : List Bool}
    (h : ∀ i < t, a.getD i false = b.getD i false) : toF ht a = toF ht b :=
  (equivBits ht).injective <| funext fun j ↦ by
    rw [equivBits_toF ht, equivBits_toF ht, h j.val j.isLt]
private theorem toF_ofFn_equivBits {t : ℕ} (ht : t ≠ 0) (z : BinField t) :
    toF ht (List.ofFn (equivBits ht z)) = z :=
  (equivBits ht).injective <| funext fun j ↦ by
    rw [equivBits_toF ht, List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]
private def fieldRedStep (t : ℕ) (mBits : List Bool) (j : ℕ) (r : List Bool) : List Bool :=
  (List.range (2 * t)).map fun idx ↦
    if r.getD (2 * t - 1 - j) false then
      if idx == 2 * t - 1 - j then false
      else if decide (2 * t - 1 - j - t ≤ idx) && decide (idx < 2 * t - 1 - j) then
        r.getD idx false ^^ mBits.getD (idx - (2 * t - 1 - j - t)) false
      else r.getD idx false
    else r.getD idx false
private def fieldMulMod (t : ℕ) (mBits a b : List Bool) : List Bool :=
  ((List.range t).foldl (fun r j ↦ fieldRedStep t mBits j r) (polyMul2Bits t a b)).take t
private theorem length_fieldRedStep (t : ℕ) (mBits : List Bool) (j : ℕ) (r : List Bool) :
    (fieldRedStep t mBits j r).length = 2 * t := by simp [fieldRedStep]
private theorem length_fieldMulMod (t : ℕ) (mBits a b : List Bool) :
    (fieldMulMod t mBits a b).length = t := by
  have hlen : ∀ l : List ℕ, ∀ r : List Bool, r.length = 2 * t →
      (l.foldl (fun acc j ↦ fieldRedStep t mBits j acc) r).length = 2 * t := fun l ↦ by
    induction l with
    | nil => exact fun _ hr ↦ hr
    | cons _ _ ih => exact fun _ _ ↦ ih _ (by simp [fieldRedStep])
  rw [fieldMulMod, List.length_take, hlen (List.range t) _ (length_polyMul2Bits t a b)]; omega
private theorem polyOfBits_fieldRedStep {t : ℕ} {mBits : List Bool}
    (hmlen : mBits.length = t + 1) (hmtop : mBits.getD t false = true)
    {j : ℕ} (hj : j < t) {r : List Bool} (hrlen : r.length = 2 * t) :
    polyOfBits (fieldRedStep t mBits j r) =
      polyOfBits r +
        if r.getD (2 * t - 1 - j) false then X ^ (t - 1 - j) * polyOfBits mBits else 0 := by
  set k := 2 * t - 1 - j; have hkt : k - t = t - 1 - j := by omega
  ext idx; rw [coeff_polyOfBits, Polynomial.coeff_add, coeff_polyOfBits]
  by_cases hidx : idx < 2 * t
  · rw [fieldRedStep, getD_map_range_lt _ false hidx]
    change zmod2OfBool (if r.getD k false then if idx == k then false
      else if decide (k - t ≤ idx) && decide (idx < k) then
        r.getD idx false ^^ mBits.getD (idx - (k - t)) false
      else r.getD idx false else r.getD idx false) = _
    by_cases hrk : r.getD k false = true
    · rw [ite_eq_left hrk, ite_eq_left hrk, Polynomial.coeff_X_pow_mul']
      by_cases h1 : idx = k
      · subst h1; rw [beq_self_eq_true, ite_eq_left rfl, ite_eq_left (by omega), coeff_polyOfBits,
          show k - (t - 1 - j) = t by omega, hmtop, hrk]; rfl
      · rw [beq_false_of_ne h1, ite_eq_right Bool.false_ne_true]
        by_cases h2 : k - t ≤ idx ∧ idx < k
        · rw [show (decide (k - t ≤ idx) && decide (idx < k)) = true by simp [h2],
            ite_eq_left rfl, zmod2OfBool_xor, ite_eq_left (by omega), coeff_polyOfBits, hkt]
        · rw [show (decide (k - t ≤ idx) && decide (idx < k)) = false by
            simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; tauto,
            ite_eq_right Bool.false_ne_true]
          by_cases hge : t - 1 - j ≤ idx
          · have hm0 : mBits.getD (idx - (t - 1 - j)) false = false := by
              rw [List.getD_eq_getElem?_getD,
                List.getElem?_eq_none (by dsimp only [k] at h1 h2; omega)]; rfl
            rw [ite_eq_left hge, coeff_polyOfBits, hm0]; simp [zmod2OfBool]
          · rw [ite_eq_right hge, add_zero]
    · rw [ite_eq_right hrk, ite_eq_right hrk, Polynomial.coeff_zero, add_zero]
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [length_fieldRedStep]; omega),
      List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [hrlen]; omega)]
    split_ifs with hrk
    · rw [Polynomial.coeff_X_pow_mul']; by_cases hge : t - 1 - j ≤ idx
      · rw [ite_eq_left hge, coeff_polyOfBits, List.getD_eq_getElem?_getD,
          List.getElem?_eq_none (by omega)]; rfl
      · rw [ite_eq_right hge]; rfl
    · simp
private theorem toF_fieldMulMod {t : ℕ} (ht : t ≠ 0) (a b : List Bool) :
    toF ht (fieldMulMod t (encodeBinaryNat (leastIrredCode (2 ^ (t + 1)) t)) a b) =
      toF ht a * toF ht b := by
  set mBits := encodeBinaryNat (leastIrredCode (2 ^ (t + 1)) t)
  have hirr := (leastIrredCode_spec (Nat.pos_of_ne_zero ht) le_rfl).2
  have hmlen : mBits.length = t + 1 := by
    simp only [isIrredCode, Bool.and_eq_true, decide_eq_true_eq] at hirr; exact hirr.1
  have hmtop : mBits.getD t false = true := encodeBinaryNat_getD_top hmlen
  have hinv : ∀ n ≤ t,
      let r := (List.range n).foldl (fun acc j ↦ fieldRedStep t mBits j acc) (polyMul2Bits t a b)
      r.length = 2 * t ∧ AdjoinRoot.mk (modulusPoly t) (polyOfBits r) = toF ht a * toF ht b ∧
        ∀ idx ≥ 2 * t - n, r.getD idx false = false := by
    intro n hn; induction n with
    | zero =>
      refine ⟨by simpa using length_polyMul2Bits t a b,
        by simp only [List.range_zero, List.foldl_nil, polyOfBits_polyMul2Bits, map_mul]; rfl,
        fun idx hidx ↦ by simp only [List.range_zero, List.foldl_nil]
                          rw [List.getD_eq_getElem?_getD,
                            List.getElem?_eq_none (by rw [length_polyMul2Bits]; omega)]; rfl⟩
    | succ n ih =>
      obtain ⟨hrlen, hrmk, hrhi⟩ := ih (Nat.le_of_succ_le hn)
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      set r := (List.range n).foldl (fun acc j ↦ fieldRedStep t mBits j acc) (polyMul2Bits t a b)
      refine ⟨length_fieldRedStep t mBits n r, ?_, fun idx hidx ↦ ?_⟩
      · rw [polyOfBits_fieldRedStep hmlen hmtop (Nat.lt_of_succ_le hn) hrlen, map_add, hrmk]
        split_ifs
        · rw [map_mul, show polyOfBits mBits = modulusPoly t from rfl, AdjoinRoot.mk_self,
            mul_zero, add_zero]
        · rw [map_zero, add_zero]
      · by_cases hlt : idx < 2 * t
        · rw [fieldRedStep, getD_map_range_lt _ false hlt]
          by_cases hrk : r.getD (2 * t - 1 - n) false = true
          · rw [ite_eq_left hrk]; by_cases heq : idx = 2 * t - 1 - n
            · simp [heq]
            · simp only [beq_false_of_ne heq, Bool.false_eq_true, ↓reduceIte,
                show decide (idx < 2 * t - 1 - n) = false by
                  simp [show ¬ idx < 2 * t - 1 - n by omega],
                Bool.and_false]
              exact hrhi idx (by omega)
          · rw [ite_eq_right hrk]; by_cases heq : idx = 2 * t - 1 - n
            · subst heq; exact Bool.eq_false_iff.2 hrk
            · exact hrhi idx (by omega)
        · rw [List.getD_eq_getElem?_getD,
            List.getElem?_eq_none (by rw [length_fieldRedStep]; exact not_lt.1 hlt)]; rfl
  obtain ⟨_, hmk, hhi⟩ := hinv t le_rfl
  change toF ht (fieldMulMod t mBits a b) = _; dsimp only [toF, fieldMulMod]
  rw [List.take_take, min_self, polyOfBits_take_eq (fun i hi ↦ hhi i (by omega)), hmk]; rfl

/-! ### Executable Flat Bit-String Quotient-Ring Arithmetic -/

private def fZero (t : ℕ) : List Bool := List.replicate t false
private def fOne (t : ℕ) : List Bool := (List.range t).map fun i ↦ decide (i = 0)
private def fAdd (t : ℕ) (a b : List Bool) : List Bool :=
  (List.range t).map fun i ↦ a.getD i false ^^ b.getD i false
private def coeffAt (t : ℕ) (P : List Bool) (i : ℕ) : List Bool :=
  (List.range t).map fun j ↦ P.getD (i * t + j) false
private def pZero (t s : ℕ) : List Bool := List.replicate (2 * s * t) false
private def pOne (t s : ℕ) : List Bool := (List.range (2 * s * t)).map fun p ↦ decide (p = 0)
private def pAdd (t s : ℕ) (P Q : List Bool) : List Bool :=
  (List.range (2 * s * t)).map fun p ↦ P.getD p false ^^ Q.getD p false
private def pScale (t s : ℕ) (mBits c P : List Bool) : List Bool :=
  (List.range (2 * s)).flatMap fun i ↦ fieldMulMod t mBits c (coeffAt t P i)
private def pMulXMod (t s : ℕ) (P : List Bool) : List Bool :=
  (List.range (2 * s * t)).map fun p ↦
    if p / t == 0 then P.getD ((2 * s - 1) * t + p % t) false
    else if p / t == s then
      P.getD ((p / t - 1) * t + p % t) false ^^ P.getD ((2 * s - 1) * t + p % t) false
    else P.getD ((p / t - 1) * t + p % t) false
private def decodePoly (t s : ℕ) (uBits : List Bool) : List Bool :=
  (List.range (2 * s * t)).map fun p ↦ uBits.getD p false
private def pMulStep (t s : ℕ) (mBits Q : List Bool) (st : List Bool × List Bool) (i : ℕ) :
    List Bool × List Bool :=
  (pMulXMod t s st.1, pAdd t s st.2 (pScale t s mBits (coeffAt t Q i) st.1))
private def pMulMod (t s : ℕ) (mBits P Q : List Bool) : List Bool :=
  ((List.range (2 * s)).foldl (pMulStep t s mBits Q) (decodePoly t s P, pZero t s)).2
private def pPowStep (t s : ℕ) (mBits hBits : List Bool) (st : List Bool × List Bool) (i : ℕ) :
    List Bool × List Bool :=
  (pMulMod t s mBits st.1 st.1,
    if hBits.getD i false then pMulMod t s mBits st.2 st.1 else st.2)
private def pPowMod (t s : ℕ) (mBits P hBits : List Bool) : List Bool :=
  ((List.range hBits.length).foldl (pPowStep t s mBits hBits) (decodePoly t s P, pOne t s)).2
private def pEvalStep (t : ℕ) (mBits P y : List Bool) (st : List Bool × List Bool) (i : ℕ) :
    List Bool × List Bool :=
  (fieldMulMod t mBits st.1 y, fAdd t st.2 (fieldMulMod t mBits (coeffAt t P i) st.1))
private def pEval (t s : ℕ) (mBits P y : List Bool) : List Bool :=
  ((List.range (2 * s)).foldl (pEvalStep t mBits P y) (fOne t, fZero t)).2
private def pvIterStep (t s : ℕ) (mBits hBits y : List Bool) (st : List Bool × List Bool) (_ : ℕ) :
    List Bool × List Bool :=
  (pPowMod t s mBits st.1 hBits, st.2 ++ pEval t s mBits st.1 y)

/-- Framed encoding of Parvaresh–Vardy runtime parameters
`(searchBound, t, s, m, hBits, yBits)`, with `(searchBound, t, s, m)` in unary and
`(hBits, yBits)` as raw bit strings. -/
abbrev encPvParam : (ℕ × ℕ × ℕ × ℕ × List Bool × List Bool) ↪ List Bool :=
  encPair encUnary (encPair encUnary (encPair encUnary
    (encPair encUnary (encPair encBits encBits))))

/-- Executable computation of the `(m + 1) * t` little-endian output bits of the Parvaresh–Vardy
neighbor of `uBits` at evaluation point `yBits` over `𝔽_{2^t}` modulo
`X ^ (2 * s) + X ^ s + 1`, using irreducible-polynomial search bound `searchBound` and exponent
bits `hBits`. -/
def pvNeighborBits (uBits : List Bool) (searchBound t s m : ℕ)
    (hBits yBits : List Bool) : List Bool :=
  let mBits := encodeBinaryNat (leastIrredCode searchBound t); let yPad := fAdd t yBits []
  ((List.range m).foldl (pvIterStep t s mBits hBits yPad) (decodePoly t s uBits, yPad)).2

/-- Natural-number neighbor function mapping left vertex `u` (at bit width `wU`) and edge label `j`
to the Parvaresh–Vardy right neighbor in `Fin ((2 ^ t) ^ (m + 1))`. -/
@[expose] def pvNeighborNat (wU t k m h u j : ℕ) : ℕ :=
  lsbValue (pvNeighborBits (lowBits wU u) (2 ^ (t + 1)) t (3 ^ k) m h.bits (lowBits t j))

/-! #### Word-Length Invariants and Algebraic Soundness -/

private theorem length_pMulMod (t s : ℕ) (mBits P Q : List Bool) :
    (pMulMod t s mBits P Q).length = 2 * s * t := by
  dsimp [pMulMod]; induction List.range (2 * s) using List.reverseRecOn with
  | nil => simp [pZero] | append_singleton _ _ _ => simp [pMulStep, pAdd]
private theorem length_pPowMod (t s : ℕ) (mBits P hBits : List Bool) :
    (pPowMod t s mBits P hBits).length = 2 * s * t := by
  dsimp [pPowMod]; induction List.range hBits.length using List.reverseRecOn with
  | nil => simp [pOne]
  | append_singleton _ i ih =>
    simp only [List.foldl_append, List.foldl_cons, List.foldl_nil, pPowStep]
    cases hBits.getD i false <;> [exact ih; exact length_pMulMod ..]
private theorem length_pEval (t s : ℕ) (mBits P y : List Bool) :
    (pEval t s mBits P y).length = t := by
  dsimp [pEval]; induction List.range (2 * s) using List.reverseRecOn with
  | nil => simp [fZero] | append_singleton _ _ _ => simp [pEvalStep, fAdd]

/-- `pvNeighborBits` always produces a bit string of exact length `(m + 1) * t`. -/
@[simp] theorem length_pvNeighborBits (uBits : List Bool) (searchBound t s m : ℕ)
    (hBits yBits : List Bool) :
    (pvNeighborBits uBits searchBound t s m hBits yBits).length = (m + 1) * t := by
  dsimp only [pvNeighborBits]; induction m with
  | zero => simp [fAdd]
  | succ r ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    dsimp only [pvIterStep]; rw [List.length_append, ih, length_pEval]; ring

private noncomputable def toPoly {t : ℕ} (ht : t ≠ 0) (s : ℕ) (P : List Bool) : (BinField t)[X] :=
  ∑ i ∈ Finset.range (2 * s), C (toF ht (coeffAt t P i)) * X ^ i
private theorem getD_coeffAt {t : ℕ} (P : List Bool) (i j : ℕ) (hj : j < t) :
    (coeffAt t P i).getD j false = P.getD (i * t + j) false := getD_map_range_lt _ false hj
private theorem toPoly_decodePoly {t : ℕ} (ht : t ≠ 0) (s : ℕ) (P : List Bool) :
    toPoly ht s (decodePoly t s P) = toPoly ht s P := by
  refine Finset.sum_congr rfl fun i hi ↦ ?_; have hi' := Finset.mem_range.1 hi
  congr 2; refine toF_ext ht fun j hj ↦ ?_
  rw [getD_coeffAt _ _ _ hj, getD_coeffAt _ _ _ hj, decodePoly,
    getD_map_range_lt _ false (by nlinarith)]
private theorem toF_fZero {t : ℕ} (ht : t ≠ 0) : toF ht (fZero t) = 0 :=
  (toF_ext ht (b := []) fun i hi ↦ by simp [fZero, List.getD_eq_getElem?_getD, hi]).trans
    (by simp [toF, polyOfBits])
private theorem toF_fOne {t : ℕ} (ht : t ≠ 0) : toF ht (fOne t) = 1 :=
  (toF_ext ht (b := [true]) fun i hi ↦ by
    rw [fOne, getD_map_range_lt _ false hi]; cases i <;> simp).trans (by
    dsimp only [toF]; rw [List.take_of_length_le (Nat.pos_of_ne_zero ht),
      show polyOfBits [true] = 1 by simp [polyOfBits, zmod2OfBool], map_one])
private theorem toF_fAdd {t : ℕ} (ht : t ≠ 0) (a b : List Bool) :
    toF ht (fAdd t a b) = toF ht a + toF ht b := by
  dsimp only [toF]; rw [← map_add]; congr 1; ext i
  rw [coeff_polyOfBits, Polynomial.coeff_add, coeff_polyOfBits, coeff_polyOfBits]
  by_cases hi : i < t
  · simp [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hi, fAdd, hi, zmod2OfBool_xor]
  · simp [List.getD_eq_getElem?_getD,
      List.getElem?_eq_none ((List.length_take_le t _).trans (not_lt.1 hi)), zmod2OfBool]
private theorem toF_fAdd_nil {t : ℕ} (ht : t ≠ 0) (a : List Bool) :
    toF ht (fAdd t a []) = toF ht a := by
  rw [toF_fAdd, show toF ht [] = 0 by simp [toF, polyOfBits], add_zero]
private theorem natDegree_toPoly_lt {t : ℕ} (ht : t ≠ 0) {s : ℕ} (hs : 0 < 2 * s) (P : List Bool) :
    (toPoly ht s P).natDegree < 2 * s := by
  refine (natDegree_sum_le _ _).trans_lt ?_; rw [Finset.fold_max_lt]
  exact ⟨hs, fun i hi ↦ (natDegree_C_mul_X_pow_le _ _).trans_lt (Finset.mem_range.1 hi)⟩
private theorem modByMonic_self_lt {F : Type*} [Field F] {E p : F[X]}
    (hE : E.Monic) (hp : p.natDegree < E.natDegree) : p %ₘ E = p := by
  rw [Polynomial.modByMonic_eq_self_iff hE, Polynomial.degree_eq_natDegree hE.ne_zero]
  exact Polynomial.degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.2 hp)
private theorem modByMonic_mul_right {F : Type*} [Field F] {E : F[X]} (hE : E.Monic)
    (a b : F[X]) : (a * (b %ₘ E)) %ₘ E = (a * b) %ₘ E := by
  symm; apply Polynomial.modByMonic_eq_of_dvd_sub hE; rw [← mul_sub]
  exact dvd_mul_of_dvd_right
    ⟨b /ₘ E, (eq_sub_of_add_eq' (Polynomial.modByMonic_add_div b E)).symm⟩ a
private theorem toPoly_pZero {t : ℕ} (ht : t ≠ 0) (s : ℕ) : toPoly ht s (pZero t s) = 0 :=
  Finset.sum_eq_zero fun i _ ↦ by
    rw [show toF ht (coeffAt t (pZero t s) i) = 0 from (toF_ext ht fun j hj ↦ by
      simp [coeffAt, pZero, fZero, List.getD_eq_getElem?_getD, hj]).trans (toF_fZero ht),
      map_zero, zero_mul]
private theorem toPoly_pOne {t : ℕ} (ht : t ≠ 0) {s : ℕ} (hs : 1 ≤ s) :
    toPoly ht s (pOne t s) = 1 := by
  have ht_pos : 0 < t := Nat.pos_of_ne_zero ht; rw [toPoly, Finset.sum_eq_single 0]
  · have hc : toF ht (coeffAt t (pOne t s) 0) = 1 := by
      rw [← toF_fOne ht]; refine toF_ext ht fun j hj ↦ ?_
      rw [getD_coeffAt _ _ _ hj, zero_mul, zero_add, pOne,
        getD_map_range_lt _ false (by nlinarith), fOne, getD_map_range_lt _ false hj]
    rw [hc, map_one, pow_zero, mul_one]
  · intro i hi hi0; have hi' := Finset.mem_range.1 hi; have hi1 : 1 ≤ i := Nat.pos_of_ne_zero hi0
    have hc : toF ht (coeffAt t (pOne t s) i) = 0 := by
      rw [← toF_fZero ht]; refine toF_ext ht fun j hj ↦ ?_
      have hne : i * t + j ≠ 0 := by nlinarith
      rw [getD_coeffAt _ _ _ hj, pOne, getD_map_range_lt _ false (by nlinarith),
        decide_eq_false hne]; simp [fZero, List.getD_eq_getElem?_getD, hj]
    rw [hc, map_zero, zero_mul]
  · intro h0; exact absurd (Finset.mem_range.2 (by omega)) h0
private theorem toPoly_pAdd {t : ℕ} (ht : t ≠ 0) (s : ℕ) (P Q : List Bool) :
    toPoly ht s (pAdd t s P Q) = toPoly ht s P + toPoly ht s Q := by
  simp only [toPoly, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i hi ↦ ?_; have hi' := Finset.mem_range.1 hi
  have hc : toF ht (coeffAt t (pAdd t s P Q) i) =
      toF ht (coeffAt t P i) + toF ht (coeffAt t Q i) := by
    rw [← toF_fAdd ht]; refine toF_ext ht fun j hj ↦ ?_
    rw [getD_coeffAt _ _ _ hj, pAdd, getD_map_range_lt _ false (by nlinarith), fAdd,
      getD_map_range_lt _ false hj, getD_coeffAt _ _ _ hj, getD_coeffAt _ _ _ hj]
  rw [hc, map_add, add_mul]
private theorem toPoly_pScale {t : ℕ} (ht : t ≠ 0) (s : ℕ) (c P : List Bool) :
    toPoly ht s (pScale t s (encodeBinaryNat (leastIrredCode (2 ^ (t + 1)) t)) c P) =
      C (toF ht c) * toPoly ht s P := by
  set mBits := encodeBinaryNat (leastIrredCode (2 ^ (t + 1)) t)
  simp only [toPoly, Finset.mul_sum]; refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hi' := Finset.mem_range.1 hi
  have hc : toF ht (coeffAt t (pScale t s mBits c P) i) = toF ht c * toF ht (coeffAt t P i) := by
    rw [← toF_fieldMulMod ht c (coeffAt t P i)]; refine toF_ext ht fun j hj ↦ ?_
    rw [getD_coeffAt _ _ _ hj, pScale,
      getD_flatMap_const (m := t) (fun _ ↦ length_fieldMulMod t mBits c _)
        (List.range (2 * s)) false (by simpa using hi') hj, List.getElem_range]
  rw [hc, map_mul, mul_assoc]
private theorem coeff_toPoly {t : ℕ} (ht : t ≠ 0) (s : ℕ) (P : List Bool) (i : ℕ) :
    (toPoly ht s P).coeff i = if i < 2 * s then toF ht (coeffAt t P i) else 0 := by
  simp only [toPoly, Polynomial.finsetSum_coeff, coeff_C_mul, coeff_X_pow, mul_ite, mul_one,
    mul_zero]
  by_cases hi : i < 2 * s
  · rw [ite_eq_left hi, Finset.sum_eq_single i (fun _ _ hne ↦ by simp [hne.symm])
      (fun hm ↦ absurd (Finset.mem_range.2 hi) hm), ite_eq_left rfl]
  · rw [ite_eq_right hi]; exact Finset.sum_eq_zero fun j hj ↦ by
      simp [show i ≠ j from fun h ↦ hi (h ▸ Finset.mem_range.1 hj)]
private theorem toPoly_pMulXMod {t k : ℕ} (ht : t ≠ 0) (P : List Bool) :
    have := binField_fact ht
    toPoly ht (3 ^ k) (pMulXMod t (3 ^ k) P) =
      (X * toPoly ht (3 ^ k) P) %ₘ trinom (BinField t) k := by
  have := binField_fact ht
  have : CharP (BinField t) 2 :=
    charP_of_injective_algebraMap (algebraMap (ZMod 2) (BinField t)).injective 2
  set s := 3 ^ k; set E := trinom (BinField t) k; have hs : 1 ≤ s := Nat.one_le_pow _ _ (by decide)
  have ht_pos : 0 < t := Nat.pos_of_ne_zero ht; have hE : E.Monic := monic_trinom _ k
  rw [← modByMonic_self_lt (p := toPoly ht s (pMulXMod t s P)) hE
    (by rw [natDegree_trinom]; exact natDegree_toPoly_lt ht (by omega) _)]
  apply Polynomial.modByMonic_eq_of_dvd_sub hE; refine ⟨C (toF ht (coeffAt t P (2 * s - 1))), ?_⟩
  rw [CharTwo.sub_eq_add]; ext i
  simp only [show E = X ^ (2 * s) + X ^ s + 1 from rfl, add_mul, Polynomial.coeff_add,
    coeff_toPoly, coeff_X_pow_mul', coeff_C, one_mul]
  have hmc (hi : i < 2 * s) : toF ht (coeffAt t (pMulXMod t s P) i) =
      if i = 0 then toF ht (coeffAt t P (2 * s - 1))
      else if i = s then toF ht (coeffAt t P (i - 1)) + toF ht (coeffAt t P (2 * s - 1))
      else toF ht (coeffAt t P (i - 1)) := by
    have hdiv (j : ℕ) (hj : j < t) : (i * t + j) / t = i := by
      rw [mul_comm i t, Nat.mul_add_div ht_pos, Nat.div_eq_of_lt hj, add_zero]
    have hmod (j : ℕ) (hj : j < t) : (i * t + j) % t = j := by
      rw [mul_comm i t, Nat.mul_add_mod, Nat.mod_eq_of_lt hj]
    by_cases h0 : i = 0
    · rw [ite_eq_left h0]; refine toF_ext ht fun j hj ↦ ?_
      rw [getD_coeffAt _ _ _ hj, pMulXMod, getD_map_range_lt _ false (by nlinarith),
        hdiv j hj, hmod j hj, getD_coeffAt _ _ _ hj]; simp [h0]
    · rw [ite_eq_right h0]; by_cases hsi : i = s
      · rw [ite_eq_left hsi, ← toF_fAdd ht (coeffAt t P (i - 1)) (coeffAt t P (2 * s - 1))]
        refine toF_ext ht fun j hj ↦ ?_
        rw [getD_coeffAt _ _ _ hj, pMulXMod, getD_map_range_lt _ false (by nlinarith),
          hdiv j hj, hmod j hj, fAdd, getD_map_range_lt _ false hj, getD_coeffAt _ _ _ hj,
          getD_coeffAt _ _ _ hj, beq_false_of_ne h0, hsi, beq_self_eq_true]; rfl
      · rw [ite_eq_right hsi]; refine toF_ext ht fun j hj ↦ ?_
        rw [getD_coeffAt _ _ _ hj, pMulXMod, getD_map_range_lt _ false (by nlinarith),
          hdiv j hj, hmod j hj, getD_coeffAt _ _ _ hj, beq_false_of_ne h0, beq_false_of_ne hsi]; rfl
  rcases i with _ | i
  · simp [hmc (by omega), show 2 * s ≠ 0 by omega, show s ≠ 0 by omega]
  · simp only [Polynomial.coeff_X_mul, coeff_toPoly]
    by_cases hi : i + 1 < 2 * s
    · rw [ite_eq_left hi, hmc hi, ite_eq_left (by omega : i < 2 * s)]
      by_cases hsi : i + 1 = s
      · simp only [hsi, ↓reduceIte, show ¬ 2 * s ≤ s by omega,
          show s - 1 = i by omega, show s ≠ 0 by omega, le_refl, Nat.sub_self, add_zero, zero_add]
        rw [add_right_comm, CharTwo.add_self_eq_zero, zero_add]
      · simp only [Nat.succ_ne_zero, ↓reduceIte, hsi, show i + 1 - 1 = i by omega,
          CharTwo.add_self_eq_zero, show ¬ 2 * s ≤ i + 1 by omega, add_zero]
        by_cases hge : s ≤ i + 1
        · simp [hge, show i + 1 - s ≠ 0 by omega]
        · simp [hge]
    · by_cases heq : i + 1 = 2 * s
      · rw [heq]; simp [show 2 * s - 1 < 2 * s by omega, show i = 2 * s - 1 by omega,
          show s ≤ 2 * s by omega, show 2 * s - s ≠ 0 by omega, show s ≠ 0 by omega]
      · simp [hi, show ¬ i < 2 * s by omega, show 2 * s ≤ i + 1 by omega,
          show s ≤ i + 1 by omega, show i + 1 - 2 * s ≠ 0 by omega, show i + 1 - s ≠ 0 by omega]
private theorem toPoly_pMulMod {t k : ℕ} (ht : t ≠ 0) (P Q : List Bool) :
    have := binField_fact ht
    toPoly ht (3 ^ k)
      (pMulMod t (3 ^ k) (encodeBinaryNat (leastIrredCode (2 ^ (t + 1)) t)) P Q) =
      (toPoly ht (3 ^ k) Q * toPoly ht (3 ^ k) P) %ₘ trinom (BinField t) k := by
  have := binField_fact ht; set mBits := encodeBinaryNat (leastIrredCode (2 ^ (t + 1)) t)
  set s := 3 ^ k; set E := trinom (BinField t) k
  have hE : E.Monic := monic_trinom _ k; have hEdeg : E.natDegree = 2 * s := natDegree_trinom _ k
  have hs_pos : 0 < 2 * s := by positivity
  suffices hinv : ∀ n ≤ 2 * s,
      let st := (List.range n).foldl (pMulStep t s mBits Q) (decodePoly t s P, pZero t s)
      toPoly ht s st.1 = (X ^ n * toPoly ht s P) %ₘ E ∧
        toPoly ht s st.2 =
          ((∑ i ∈ Finset.range n, C (toF ht (coeffAt t Q i)) * X ^ i) * toPoly ht s P) %ₘ E from
    (hinv (2 * s) le_rfl).2
  intro n hn; induction n with
  | zero =>
    refine ⟨by simp only [List.range_zero, List.foldl_nil, pow_zero, one_mul, toPoly_decodePoly]
               exact (modByMonic_self_lt hE (hEdeg ▸ natDegree_toPoly_lt ht hs_pos P)).symm,
            by simp only [List.range_zero, List.foldl_nil, toPoly_pZero ht, Finset.range_zero,
                Finset.sum_empty, zero_mul, Polynomial.zero_modByMonic]⟩
  | succ n ih =>
    obtain ⟨h1v, h2v⟩ := ih (Nat.le_of_succ_le hn)
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]; dsimp only [pMulStep]
    set st := (List.range n).foldl (pMulStep t s mBits Q) (decodePoly t s P, pZero t s)
    refine ⟨by rw [toPoly_pMulXMod ht, h1v, modByMonic_mul_right hE, pow_succ', mul_assoc], ?_⟩
    rw [toPoly_pAdd ht, h2v, toPoly_pScale ht]
    have hsc_mod : C (toF ht (coeffAt t Q n)) * toPoly ht s st.1 =
        (C (toF ht (coeffAt t Q n)) * X ^ n * toPoly ht s P) %ₘ E := by
      have hdeg : (C (toF ht (coeffAt t Q n)) * toPoly ht s st.1).natDegree < E.natDegree := by
        rw [← toPoly_pScale ht s (coeffAt t Q n) st.1, hEdeg]; exact natDegree_toPoly_lt ht hs_pos _
      rw [← modByMonic_self_lt hE hdeg, h1v, modByMonic_mul_right hE, mul_assoc]
    rw [hsc_mod, ← Polynomial.add_modByMonic, Finset.sum_range_succ, add_mul]
private theorem lsbValue_append_singleton (l : List Bool) (b : Bool) :
    lsbValue (l ++ [b]) = lsbValue l + b.toNat * 2 ^ l.length := by
  induction l with
  | nil => cases b <;> simp
  | cons a l ih => simp only [List.cons_append, lsbValue_cons, ih, List.length_cons, pow_succ]; ring
private theorem toPoly_pPowMod {t k : ℕ} (ht : t ≠ 0) (P hBits : List Bool) :
    have := binField_fact ht
    toPoly ht (3 ^ k)
      (pPowMod t (3 ^ k) (encodeBinaryNat (leastIrredCode (2 ^ (t + 1)) t)) P hBits) =
      (toPoly ht (3 ^ k) P ^ lsbValue hBits) %ₘ trinom (BinField t) k := by
  have := binField_fact ht; set mBits := encodeBinaryNat (leastIrredCode (2 ^ (t + 1)) t)
  set s := 3 ^ k; set E := trinom (BinField t) k
  have hE : E.Monic := monic_trinom _ k; have hEdeg : E.natDegree = 2 * s := natDegree_trinom _ k
  have hs1 : 1 ≤ s := Nat.one_le_pow _ _ (by decide); have hs_pos : 0 < 2 * s := by positivity
  have hmod_mul (a b : (BinField t)[X]) : ((a %ₘ E) * (b %ₘ E)) %ₘ E = (a * b) %ₘ E := by
    rw [modByMonic_mul_right hE, mul_comm, modByMonic_mul_right hE, mul_comm]
  suffices hinv : ∀ n ≤ hBits.length,
      let st := (List.range n).foldl (pPowStep t s mBits hBits) (decodePoly t s P, pOne t s)
      toPoly ht s st.1 = (toPoly ht s P ^ (2 ^ n)) %ₘ E ∧
        toPoly ht s st.2 = (toPoly ht s P ^ lsbValue (hBits.take n)) %ₘ E by
    simpa [pPowMod] using (hinv hBits.length le_rfl).2
  intro n hn; induction n with
  | zero =>
    refine ⟨by simp only [List.range_zero, List.foldl_nil, pow_zero, pow_one, toPoly_decodePoly]
               exact (modByMonic_self_lt hE (hEdeg ▸ natDegree_toPoly_lt ht hs_pos P)).symm,
            by simp only [List.range_zero, List.foldl_nil, List.take_zero, lsbValue_nil, pow_zero,
                toPoly_pOne ht hs1]
               exact (modByMonic_self_lt hE (by rw [hEdeg]; simp; omega)).symm⟩
  | succ n ih =>
    obtain ⟨h1v, h2v⟩ := ih (Nat.le_of_succ_le hn)
    have htake : hBits.take (n + 1) = hBits.take n ++ [hBits.getD n false] := by
      rw [List.take_add_one, List.getElem?_eq_getElem hn, Option.toList_some,
        List.getD_eq_getElem _ _ hn]
    have hlenT : (hBits.take n).length = n := by simp [Nat.le_of_succ_le hn]
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]; dsimp only [pPowStep]
    set st := (List.range n).foldl (pPowStep t s mBits hBits) (decodePoly t s P, pOne t s)
    refine ⟨by rw [toPoly_pMulMod ht, h1v, hmod_mul, ← pow_add, pow_succ, mul_two], ?_⟩
    rw [htake, lsbValue_append_singleton, hlenT]
    cases hBits.getD n false
    · simpa using h2v
    · simp only [↓reduceIte, Bool.toNat_true, one_mul]
      rw [toPoly_pMulMod ht, h1v, h2v, hmod_mul, ← pow_add, add_comm]
private theorem toF_pEval {t : ℕ} (ht : t ≠ 0) (s : ℕ) (P y : List Bool) :
    toF ht (pEval t s (encodeBinaryNat (leastIrredCode (2 ^ (t + 1)) t)) P y) =
      (toPoly ht s P).eval (toF ht y) := by
  set mBits := encodeBinaryNat (leastIrredCode (2 ^ (t + 1)) t)
  suffices hinv : ∀ n ≤ 2 * s,
      let st := (List.range n).foldl (pEvalStep t mBits P y) (fOne t, fZero t)
      toF ht st.1 = toF ht y ^ n ∧
        toF ht st.2 =
          (∑ i ∈ Finset.range n, C (toF ht (coeffAt t P i)) * X ^ i).eval (toF ht y) from
    (hinv (2 * s) le_rfl).2
  intro n hn; induction n with
  | zero => simp [toF_fOne ht, toF_fZero ht]
  | succ n ih =>
    obtain ⟨h1v, h2v⟩ := ih (Nat.le_of_succ_le hn)
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]; dsimp only [pEvalStep]
    refine ⟨by rw [toF_fieldMulMod ht, h1v, pow_succ], ?_⟩
    rw [toF_fAdd ht, h2v, toF_fieldMulMod ht, h1v, Finset.sum_range_succ,
      Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_X]
private theorem decodePoly_injective {t s w : ℕ} (ht : t ≠ 0) (hw : w ≤ 2 * s * t) :
    Function.Injective (fun x : BitString w ↦ toPoly ht s (decodePoly t s (List.ofFn x))) := by
  intro x₁ x₂ hpoly; dsimp only at hpoly; funext b; have ht_pos : 0 < t := Nat.pos_of_ne_zero ht
  have hb_lt : b.val < 2 * s * t := lt_of_lt_of_le b.isLt hw
  have hi : b.val / t < 2 * s := Nat.div_lt_of_lt_mul (by linarith)
  have hj : b.val % t < t := Nat.mod_lt _ ht_pos
  have hij : b.val / t * t + b.val % t = b.val := by
    rw [mul_comm (b.val / t) t]; exact Nat.div_add_mod b.val t
  have hcoeff (x : BitString w) :
      equivBits ht ((toPoly ht s (decodePoly t s (List.ofFn x))).coeff (b.val / t))
        ⟨b.val % t, hj⟩ = x b := by
    rw [coeff_toPoly, ite_eq_left hi, equivBits_toF ht, getD_coeffAt _ _ _ hj, hij, decodePoly,
      getD_map_range_lt _ false hb_lt, List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]
  rw [← hcoeff x₁, ← hcoeff x₂, hpoly]
private def flattenWords : ∀ {r : ℕ}, (Fin r → List Bool) → List Bool
  | 0, _ => [] | _ + 1, f => flattenWords (fun i ↦ f i.castSucc) ++ f (Fin.last _)
private theorem length_flattenWords {t : ℕ} :
    ∀ {r : ℕ} (f : Fin r → List Bool), (∀ i, (f i).length = t) → (flattenWords f).length = r * t
  | 0, _, _ => by simp [flattenWords]
  | r + 1, f, hf => by
    rw [flattenWords, List.length_append, length_flattenWords _ (fun i ↦ hf i.castSucc),
      hf (Fin.last r)]; ring
private theorem getElem_flattenWords {t : ℕ} :
    ∀ {r : ℕ} (f : Fin r → List Bool) (hf : ∀ i, (f i).length = t) (a : Fin r) (b : Fin t),
      (flattenWords f)[a.val * t + b.val]'(by
        rw [length_flattenWords f hf]; nlinarith [a.isLt, b.isLt]) =
      (f a)[b.val]'(by rw [hf a]; exact b.isLt)
  | 0, _, _, a, _ => a.elim0
  | r + 1, f, hf, a, b => by
    simp only [flattenWords]
    have hpref := length_flattenWords (fun i : Fin r ↦ f i.castSucc) (fun i ↦ hf i.castSucc)
    rcases lt_or_eq_of_le (Nat.lt_succ_iff.1 a.isLt) with har | har
    · have hlt : a.val * t + b.val < r * t := by nlinarith [b.isLt]
      rw [List.getElem_append_left (by omega)]
      simpa [show (⟨a.val, har⟩ : Fin r).castSucc = a from Fin.ext rfl] using
        getElem_flattenWords (fun i : Fin r ↦ f i.castSucc) (fun i ↦ hf i.castSucc) ⟨a.val, har⟩ b
    · have ha_eq : a = Fin.last r := Fin.ext har; subst ha_eq
      rw [List.getElem_append_right (by rw [hpref]; exact Nat.le_add_right _ _)]; simp [hpref]
private noncomputable def rightTupleEquivFin {t : ℕ} (ht : t ≠ 0) (m : ℕ) :
    (BinField t × (Fin m → BinField t)) ≃ Fin ((2 ^ t) ^ (m + 1)) := by
  have ht_pos : 0 < t := Nat.pos_of_ne_zero ht
  have hpow : (2 ^ t) ^ (m + 1) = 2 ^ ((m + 1) * t) := by rw [← pow_mul, mul_comm t]
  let e1 : (BinField t × (Fin m → BinField t)) ≃ (Fin (m + 1) → BinField t) :=
    { toFun := fun v ↦ Fin.cases v.1 v.2, invFun := fun g ↦ (g 0, fun i ↦ g i.succ),
      left_inv := fun _ ↦ by simp,
      right_inv := fun g ↦ funext fun i ↦ Fin.cases rfl (fun _ ↦ rfl) i }
  let e2 : (Fin (m + 1) → BinField t) ≃ { l : List Bool // l.length = (m + 1) * t } :=
    { toFun := fun g ↦ ⟨flattenWords fun i ↦ List.ofFn (equivBits ht (g i)),
        length_flattenWords _ fun _ ↦ List.length_ofFn⟩
      invFun := fun l i ↦ toF ht (coeffAt t l.val i.val)
      left_inv := fun g ↦ funext fun i ↦ (equivBits ht).injective <| funext fun j ↦ by
        rw [equivBits_toF ht, getD_coeffAt _ _ _ j.isLt]
        have hlen := length_flattenWords (fun k : Fin (m + 1) ↦ List.ofFn (equivBits ht (g k)))
          (fun _ ↦ List.length_ofFn)
        have hlt : i.val * t + j.val < (m + 1) * t := by nlinarith [i.isLt, j.isLt]
        rw [List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (by rw [hlen]; exact hlt), Option.getD_some,
          getElem_flattenWords _ (fun _ ↦ List.length_ofFn) i j, List.getElem_ofFn]
      right_inv := fun l ↦ Subtype.ext <| List.ext_getElem
          (by rw [l.property]; exact length_flattenWords _ fun _ ↦ List.length_ofFn) fun p _ h₂ ↦ by
        have hp : p < (m + 1) * t := l.property ▸ h₂
        let a : Fin (m + 1) := ⟨p / t, Nat.div_lt_of_lt_mul (by linarith)⟩
        let b : Fin t := ⟨p % t, Nat.mod_lt _ ht_pos⟩
        have hab : a.val * t + b.val = p := by
          dsimp [a, b]; rw [mul_comm (p / t) t]; exact Nat.div_add_mod p t
        have hge := getElem_flattenWords
          (fun i : Fin (m + 1) ↦ List.ofFn (equivBits ht (toF ht (coeffAt t l.val i.val))))
          (fun _ ↦ List.length_ofFn) a b
        simp only [hab] at hge
        rw [hge, List.getElem_ofFn, equivBits_toF ht, getD_coeffAt _ _ _ b.isLt, hab,
          List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h₂, Option.getD_some] }
  let e3 : { l : List Bool // l.length = (m + 1) * t } ≃ Fin ((2 ^ t) ^ (m + 1)) :=
    { toFun := fun l ↦ ⟨lsbValue l.val, by
        have hlt := lsbValue_lt_two_pow l.val; rw [l.property] at hlt; rwa [hpow]⟩
      invFun := fun v ↦ ⟨lowBits ((m + 1) * t) v.val, by simp [lowBits]⟩
      left_inv := fun l ↦ Subtype.ext <| by
        have heq := lowBits_lsbValue l.val; rwa [l.property] at heq
      right_inv := fun v ↦ Fin.ext (lsbValue_lowBits_of_lt (lt_of_lt_of_eq v.isLt hpow)) }
  exact e1.trans (e2.trans e3)
private theorem pvNeighborBits_spec {t k m h searchBound : ℕ} (ht : t ≠ 0)
    (hB : 2 ^ (t + 1) ≤ searchBound) (uBits yBits : List Bool) :
    have := binField_fact ht; let P := toPoly ht (3 ^ k) (decodePoly t (3 ^ k) uBits)
    have hP : P.natDegree < (trinom (BinField t) k).natDegree := by
      rw [natDegree_trinom]; exact natDegree_toPoly_lt ht (by positivity) _
    lsbValue (pvNeighborBits uBits searchBound t (3 ^ k) m h.bits yBits) =
      (rightTupleEquivFin ht m
        (pvNeighbor (trinom (BinField t) k) h m ⟨P, hP⟩ (toF ht yBits))).val := by
  have := binField_fact ht; have hcode := (leastIrredCode_spec (Nat.pos_of_ne_zero ht) hB).1
  set mBits := encodeBinaryNat (leastIrredCode (2 ^ (t + 1)) t)
  set s := 3 ^ k; set E := trinom (BinField t) k; have hE : E.Monic := monic_trinom _ k
  set yPad := fAdd t yBits []; have hy_eq : toF ht yPad = toF ht yBits := toF_fAdd_nil ht yBits
  set P₀ := decodePoly t s uBits
  have hP₀_deg : (toPoly ht s P₀).natDegree < E.natDegree := by
    rw [natDegree_trinom]; exact natDegree_toPoly_lt ht (by positivity) _
  have hbits_eq (w : List Bool) (z : BinField t) (hw : w.length = t) (hz : toF ht w = z) :
      w = List.ofFn (equivBits ht z) := by
    subst hz; refine List.ext_getElem (by simp [hw]) fun j h₁ _ ↦ ?_
    rw [List.getElem_ofFn, equivBits_toF ht]; simp [List.getD_eq_getElem?_getD, h₁]
  let gFn (r : ℕ) : Fin (r + 1) → List Bool :=
    Fin.cases (List.ofFn (equivBits ht (toF ht yBits))) fun i ↦
      List.ofFn (equivBits ht ((pvPowerRem E h (toPoly ht s P₀) i.val).eval (toF ht yBits)))
  have hiter (r : ℕ) :
      let st := (List.range r).foldl (pvIterStep t s mBits h.bits yPad) (P₀, yPad)
      toPoly ht s st.1 = pvPowerRem E h (toPoly ht s P₀) r ∧ st.2 = flattenWords (gFn r) := by
    induction r with
    | zero =>
      exact ⟨by simp only [List.range_zero, List.foldl_nil, pvPowerRem_zero]
                exact (modByMonic_self_lt hE hP₀_deg).symm,
             by simp only [List.range_zero, List.foldl_nil, flattenWords, List.nil_append]
                exact hbits_eq yPad (toF ht yBits) (by simp [yPad, fAdd]) hy_eq⟩
    | succ r ihr =>
      obtain ⟨h1v, h2v⟩ := ihr
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      dsimp only [pvIterStep]
      set st := (List.range r).foldl (pvIterStep t s mBits h.bits yPad) (P₀, yPad)
      have hp_v := toPoly_pPowMod (k := k) ht st.1 h.bits; rw [lsbValue_bits] at hp_v
      refine ⟨by rw [hp_v, h1v, pvPowerRem_succ hE], ?_⟩; rw [h2v]; conv_rhs => rw [flattenWords]
      rw [show (fun i : Fin (r + 1) ↦ gFn (r + 1) i.castSucc) = gFn r from
        funext fun i ↦ Fin.cases rfl (fun _ ↦ rfl) i,
        show gFn (r + 1) (Fin.last (r + 1)) = List.ofFn (equivBits ht
          ((pvPowerRem E h (toPoly ht s P₀) r).eval (toF ht yBits))) by
          rw [show Fin.last (r + 1) = (Fin.last r).succ from Fin.ext rfl]; rfl]
      congr 1
      exact hbits_eq _ _ (length_pEval t s mBits st.1 yPad) (by rw [toF_pEval ht s, h1v, hy_eq])
  exact congrArg lsbValue (by
    dsimp only [pvNeighborBits, rightTupleEquivFin, Equiv.trans_apply, Equiv.coe_fn_mk]; rw [hcode]
    exact (hiter m).2.trans (congrArg flattenWords (funext fun i ↦ Fin.cases rfl (fun _ ↦ rfl) i)))

/-- **Lossless bipartite expansion of executable `pvNeighborNat`**: over `𝔽_{2^t}` with
`Nat.Coprime t 6`, `pvNeighborNat` defines an `(r, 2 ^ t, (1 - ε) * 2 ^ t)`-expander on `Fin M` and
`Fin ((2 ^ t) ^ (m + 1))`. -/
theorem isBipartiteExpander_pvNeighborNat {M r t k m h : ℕ}
    (ht : 1 ≤ t) (hcop : Nat.Coprime t 6) (hh : 2 ≤ h) (hm : 1 ≤ m)
    (hcap : Nat.clog 2 M ≤ 2 * 3 ^ k * t) (hr : r ≤ h ^ m)
    (hbound : m * (h - 1) * (2 * 3 ^ k - 1) < 2 ^ t)
    {ε : ℝ} (ha : (1 - ε) * (2 ^ t : ℝ) ≤ ((2 ^ t - m * (h - 1) * (2 * 3 ^ k - 1) : ℕ) : ℝ)) :
    let d := 2 ^ t; let N := d ^ (m + 1); let wU := Nat.clog 2 M
    (∀ u < M, ∀ j < d, pvNeighborNat wU t k m h u j < N) ∧
    (∀ u < M, Set.InjOn (pvNeighborNat wU t k m h u) { j | j < d }) ∧
    IsBipartiteExpander
      (fun (u : Fin M) (v : Fin N) ↦ ∃ j : Fin d, pvNeighborNat wU t k m h u.val j.val = v.val)
      r d ((1 - ε) * (d : ℝ)) := by
  have ht0 : t ≠ 0 := by omega
  have := binField_fact ht0; let _ : Fintype (BinField t) := binFieldFintype ht0
  set d := 2 ^ t; set wU := Nat.clog 2 M; set E := trinom (BinField t) k
  have hcardF : Fintype.card (BinField t) = 2 ^ t := binField_card ht0
  have hEdeg : E.natDegree = 2 * 3 ^ k := natDegree_trinom _ k
  let eRight := rightTupleEquivFin ht0 m
  let ιLeft (u : Fin M) : PvLeft (BinField t) E :=
    ⟨toPoly ht0 (3 ^ k) (decodePoly t (3 ^ k) (lowBits wU u.val)), by
      rw [hEdeg]; exact natDegree_toPoly_lt ht0 (by positivity) _⟩
  have hlow_ofFn (w n : ℕ) : lowBits w n = List.ofFn fun i : Fin w ↦ n.testBit i.val :=
    List.ext_getElem (by simp [lowBits]) fun i _ _ ↦ by simp [lowBits]
  have hιLeft : Function.Injective ιLeft := fun u₁ u₂ h12 ↦ Fin.ext <| by
    have hlow : lowBits wU u₁.val = lowBits wU u₂.val := by
      rw [hlow_ofFn wU u₁.val, hlow_ofFn wU u₂.val]
      exact congrArg List.ofFn (decodePoly_injective ht0 hcap
        (a₁ := fun i : Fin wU ↦ u₁.val.testBit i.val) (a₂ := fun i : Fin wU ↦ u₂.val.testBit i.val)
        (by simpa [ιLeft, hlow_ofFn] using congrArg Subtype.val h12))
    have hM_le : M ≤ 2 ^ wU := Nat.le_pow_clog (by decide) M
    rw [← lsbValue_lowBits_of_lt (lt_of_lt_of_le u₁.isLt hM_le),
      ← lsbValue_lowBits_of_lt (lt_of_lt_of_le u₂.isLt hM_le), hlow]
  let eField : Fin d ≃ BinField t :=
    { toFun := fun j ↦ toF ht0 (lowBits t j.val)
      invFun := fun y ↦ ⟨lsbValue (List.ofFn (equivBits ht0 y)), by
        simpa [d] using lsbValue_lt_two_pow (List.ofFn (equivBits ht0 y))⟩
      left_inv := fun j ↦ Fin.ext <| by
        dsimp only
        rw [show List.ofFn (equivBits ht0 (toF ht0 (lowBits t j.val))) = lowBits t j.val from
          List.ext_getElem (by simp [lowBits]) fun i _ h₂ ↦ by
            rw [List.getElem_ofFn, equivBits_toF ht0, List.getD_eq_getElem?_getD,
              List.getElem?_eq_getElem h₂, Option.getD_some], lsbValue_lowBits_of_lt j.isLt]
      right_inv := fun y ↦ by
        dsimp only; rw [show lowBits t (lsbValue (List.ofFn (equivBits ht0 y))) =
          List.ofFn (equivBits ht0 y) by simpa using lowBits_lsbValue (List.ofFn (equivBits ht0 y)),
          toF_ofFn_equivBits ht0] }
  have hspec (u : Fin M) (j : Fin d) :
      pvNeighborNat wU t k m h u.val j.val =
        (eRight (pvNeighbor E h m (ιLeft u) (eField j))).val :=
    pvNeighborBits_spec (k := k) (m := m) (h := h) ht0 le_rfl (lowBits wU u.val) (lowBits t j.val)
  refine ⟨fun u hu j hj ↦ by rw [hspec ⟨u, hu⟩ ⟨j, hj⟩]; exact (eRight _).isLt,
    fun u hu j₁ hj₁ j₂ hj₂ h12 ↦ ?_, ?_⟩
  · rw [hspec ⟨u, hu⟩ ⟨j₁, hj₁⟩, hspec ⟨u, hu⟩ ⟨j₂, hj₂⟩] at h12
    exact congrArg Fin.val (eField.injective (pvNeighbor_injective E h m (ιLeft ⟨u, hu⟩)
      (eRight.injective (Fin.ext h12))))
  · have hexp0 := isBipartiteExpander_pvAdj (monic_trinom (BinField t) k)
      (irreducible_trinom hcardF hcop k) (two_le_natDegree_trinom (BinField t) k) hh hm
      (by rwa [hcardF, hEdeg])
    rw [hcardF, hEdeg] at hexp0
    have hadj_eq : (fun (u : Fin M) (v : Fin (d ^ (m + 1))) ↦
        ∃ j : Fin d, pvNeighborNat wU t k m h u.val j.val = v.val) =
        fun u v ↦ pvAdj E h m (ιLeft u) (eRight.symm v) := by
      funext u v; apply propext; rw [pvAdj_iff_exists]
      exact ⟨fun ⟨j, hj⟩ ↦ ⟨eField j, eRight.injective <| by
          rw [eRight.apply_symm_apply]; exact Fin.ext (by rw [← hspec u j, hj])⟩,
        fun ⟨y, hy⟩ ↦ ⟨eField.symm y, by
          rw [hspec u (eField.symm y), eField.apply_symm_apply, hy, eRight.apply_symm_apply]⟩⟩
    rw [hadj_eq]
    exact isBipartiteExpander_pullback hexp0 ιLeft hιLeft eRight hr (by simpa [d] using ha)

/-! ### Multi-Stack Turing-Machine Polynomial-Time Certificates -/

section PolyTimeCerts

private abbrev eRaw : List Bool → List Bool := id
private theorem poly_foldl_pair {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {N L : α → ℕ} {init1 init2 : α → List Bool}
    {step : α → List Bool × List Bool → ℕ → List Bool × List Bool}
    (hN : ComputableInPolyTime ea unaryUnit N) (hL : ComputableInPolyTime ea unaryUnit L)
    (hi1 : ComputableInPolyTime ea eRaw init1) (hi2 : ComputableInPolyTime ea eRaw init2)
    (hs1 : ComputableInPolyTime (encodeProdList (encodeProdList ea unaryUnit)
      (encodeProdList eRaw eRaw)) eRaw (fun p ↦ (step p.1.1 p.2 p.1.2).1))
    (hs2 : ComputableInPolyTime (encodeProdList (encodeProdList ea unaryUnit)
      (encodeProdList eRaw eRaw)) eRaw (fun p ↦ (step p.1.1 p.2 p.1.2).2))
    (S : Polynomial ℕ)
    (hinv : ∀ x j, j ≤ N x → let st := (List.range j).foldl (step x) (init1 x, init2 x)
      st.1.length = L x ∧ st.1.length + st.2.length ≤ S.eval (ea x).length) :
    ComputableInPolyTime ea eRaw fun x ↦
      ((List.range (N x)).foldl (step x) (init1 x, init2 x)).2 := by
  let eSt := encodeProdList (encodeProdList ea unaryUnit) eRaw
  have hLS : ComputableInPolyTime eSt unaryUnit (fun p ↦ L p.1.1) := (pfst.comp pfst).comp hL
  have hW : ComputableInPolyTime eSt eRaw (fun p ↦ p.2) := psnd
  have hPair : ComputableInPolyTime eSt
      (encodeProdList (encodeProdList ea unaryUnit) (encodeProdList eRaw eRaw))
      (fun p ↦ (p.1, ((List.range (L p.1.1)).map fun k ↦ p.2.getD k false, p.2.drop (L p.1.1)))) :=
    pfst.prodMk ((hLS.build_bool_list (pget_d (pfst.comp hW) psnd)).prodMk
      (polyTime_list_drop hW hLS))
  let stepRaw (p : (α × ℕ) × List Bool) : List Bool :=
    let s := ((List.range (L p.1.1)).map fun k ↦ p.2.getD k false, p.2.drop (L p.1.1))
    (step p.1.1 s p.1.2).1 ++ (step p.1.1 s p.1.2).2
  have hEq : ∀ x j, j ≤ N x → iterUnary stepRaw (fun x ↦ init1 x ++ init2 x) x j =
      ((List.range j).foldl (step x) (init1 x, init2 x)).1 ++
        ((List.range j).foldl (step x) (init1 x, init2 x)).2 := fun x j hj ↦ by
    induction j with
    | zero => simp [iterUnary_zero]
    | succ j ih =>
      have hl1 := (hinv x j (Nat.le_of_succ_le hj)).1
      rw [iterUnary_succ, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
        ih (Nat.le_of_succ_le hj)]
      set st := (List.range j).foldl (step x) (init1 x, init2 x)
      have hf : ((List.range (L x)).map fun k ↦ (st.1 ++ st.2).getD k false) = st.1 :=
        List.ext_getElem (by simp [hl1]) fun k hk _ ↦ by
          simp only [List.length_map, List.length_range] at hk
          simp [List.getD_eq_getElem?_getD,
            List.getElem?_append_left (hl1.symm ▸ hk), hl1.symm ▸ hk]
      have hd : (st.1 ++ st.2).drop (L x) = st.2 := by rw [← hl1, List.drop_left]
      dsimp only [stepRaw]; rw [hf, hd]
  have hStepRaw : ComputableInPolyTime eSt eRaw stepRaw := papp (hPair.comp hs1) (hPair.comp hs2)
  exact (polyTime_list_drop (hN.iterate_unary (papp hi1 hi2) hStepRaw S fun x j hj ↦ by
    rw [hEq x j hj, List.length_append]; exact (hinv x j hj).2) hL).of_eq fun x ↦ by
    rw [hEq x (N x) le_rfl, ← (hinv x (N x) le_rfl).1, List.drop_left]
private theorem poly_polyMul2Bits :
    ComputableInPolyTime (encodeProdList unaryUnit (encodeProdList eRaw eRaw)) eRaw
      (fun q : ℕ × List Bool × List Bool ↦ polyMul2Bits q.1 q.2.1 q.2.2) := by
  let eIn := encodeProdList unaryUnit (encodeProdList eRaw eRaw)
  let eK := encodeProdList eIn unaryUnit; let eI := encodeProdList eK unaryUnit
  have htK : ComputableInPolyTime eK unaryUnit (fun q ↦ q.1.1) := pfst.comp pfst
  have ht : ComputableInPolyTime eI unaryUnit (fun r ↦ r.1.1.1) := (pfst.comp pfst).comp pfst
  have ha : ComputableInPolyTime eI eRaw (fun r ↦ r.1.1.2.1) :=
    ((pfst.comp pfst).comp psnd).comp pfst
  have hb : ComputableInPolyTime eI eRaw (fun r ↦ r.1.1.2.2) :=
    ((pfst.comp pfst).comp psnd).comp psnd
  have hk : ComputableInPolyTime eI unaryUnit (fun r ↦ r.1.2) := pfst.comp psnd
  exact (pmul (pconst 2) pfst).build_bool_list (peq (pmod (htK.count_lt
    ((((pget_d ha psnd).and (ple psnd hk)).and (plt (psub hk psnd) ht)).and
      (pget_d hb (psub hk psnd)))) (pconst 2)) (pconst 1))
private theorem poly_leastIrredBits :
    ComputableInPolyTime (encodeProdList unaryUnit unaryUnit) eRaw
      (fun p : ℕ × ℕ ↦ encodeBinaryNat (leastIrredCode p.1 p.2)) := by
  let eBT := encodeProdList unaryUnit unaryUnit; let eBTC := encodeProdList eBT unaryUnit
  let eBTCA := encodeProdList eBTC unaryUnit; let eBTCAB := encodeProdList eBTCA unaryUnit
  have hBin {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ} {f : α → ℕ}
      (hf : ComputableInPolyTime ea unaryUnit f) :
      ComputableInPolyTime ea eRaw (fun x ↦ encodeBinaryNat (f x)) :=
    (hf.comp computableInPolyTime_unary_to_bin).comp computableInPolyTime_encodeBinaryNat_raw
  have hLen {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ} {f : α → ℕ}
      (hf : ComputableInPolyTime ea unaryUnit f) :
      ComputableInPolyTime ea unaryUnit (fun x ↦ (encodeBinaryNat (f x)).length) :=
    (hBin hf).comp (computableInPolyTime_length _)
  have hMulEq : ComputableInPolyTime eBTCAB encodeBool
      (fun r : (((ℕ × ℕ) × ℕ) × ℕ) × ℕ ↦ polyMul2Eq r.1.1.1.2 r.1.2 r.2 r.1.1.2) := by
    have ht : ComputableInPolyTime eBTCAB unaryUnit (fun r ↦ r.1.1.1.2) :=
      ((pfst.comp pfst).comp pfst).comp psnd
    have hprod := (ht.prodMk ((hBin (pfst.comp psnd)).prodMk (hBin psnd))).comp poly_polyMul2Bits
    exact (pmul (pconst 2) ht).forall_lt ((pget_d (pfst.comp hprod) psnd).beq_bool
      (pget_d (pfst.comp (hBin ((pfst.comp pfst).comp psnd))) psnd))
  have hInnerB : ComputableInPolyTime eBTCA encodeBool
      (fun q : ((ℕ × ℕ) × ℕ) × ℕ ↦ (List.range q.1.1.1).all fun b ↦
        if decide (b < 2) || decide (q.1.1.2 < (encodeBinaryNat b).length) then true
        else !polyMul2Eq q.1.1.2 q.2 b q.1.2) :=
    ((pfst.comp pfst).comp pfst).forall_lt (ComputableInPolyTime.ite
      ((plt psnd (pconst 2)).or (plt (((pfst.comp pfst).comp pfst).comp psnd) (hLen psnd)))
      (pconst true) hMulEq.not)
  have hIrred : ComputableInPolyTime eBTC encodeBool
      (fun q : (ℕ × ℕ) × ℕ ↦ isIrredCode q.1.1 q.1.2 q.2) :=
    (peq (hLen psnd) (padd (pfst.comp psnd) (pconst 1))).and ((pfst.comp pfst).forall_lt
      (ComputableInPolyTime.ite ((plt psnd (pconst 2)).or (plt ((pfst.comp pfst).comp psnd)
        (hLen psnd))) (pconst true) hInnerB))
  exact hBin (pfst.count_lt ((padd psnd (pconst 1)).forall_lt
    (((pfst.comp pfst).prodMk psnd).comp hIrred).not))
private theorem poly_fieldMulMod :
    ComputableInPolyTime (encodeProdList (encodeProdList unaryUnit eRaw) (encodeProdList eRaw eRaw))
      eRaw (fun q : (ℕ × List Bool) × List Bool × List Bool ↦
        fieldMulMod q.1.1 q.1.2 q.2.1 q.2.2) := by
  let eIn := encodeProdList (encodeProdList unaryUnit eRaw) (encodeProdList eRaw eRaw)
  let eSt := encodeProdList (encodeProdList eIn unaryUnit) eRaw
  let eIdx := encodeProdList eSt unaryUnit
  have ht : ComputableInPolyTime eIn unaryUnit (fun q ↦ q.1.1) := pfst.comp pfst
  have hstep : ComputableInPolyTime eSt eRaw
      (fun p : (((ℕ × List Bool) × List Bool × List Bool) × ℕ) × List Bool ↦
        fieldRedStep p.1.1.1.1 p.1.1.1.2 p.1.2 p.2) := by
    have htS : ComputableInPolyTime eSt unaryUnit (fun p ↦ p.1.1.1.1) := (pfst.comp pfst).comp ht
    have hkI : ComputableInPolyTime eIdx unaryUnit _ :=
      pfst.comp (psub (psub (pmul (pconst 2) htS) (pconst 1)) (pfst.comp psnd))
    have hktI := psub hkI (pfst.comp htS)
    have hmI : ComputableInPolyTime eIdx eRaw (fun r ↦ r.1.1.1.1.2) :=
      ((computableInPolyTime_fst eSt unaryUnit).comp ((computableInPolyTime_fst _ eRaw).comp
        (computableInPolyTime_fst eIn unaryUnit))).comp
        ((computableInPolyTime_fst _ _).comp (computableInPolyTime_snd unaryUnit eRaw))
    have hrI : ComputableInPolyTime eIdx eRaw (fun r ↦ r.1.2) := pfst.comp psnd
    refine ((pmul (pconst 2) htS).build_bool_list (ComputableInPolyTime.ite (pget_d hrI hkI)
      (ComputableInPolyTime.ite (peq psnd hkI) (pconst false)
        (ComputableInPolyTime.ite ((ple hktI psnd).and (plt psnd hkI))
          ((pget_d hrI psnd).beq_bool (pget_d hmI (psub psnd hktI))).not (pget_d hrI psnd)))
      (pget_d hrI psnd))).of_eq fun p ↦ ?_
    unfold fieldRedStep; refine List.ext_getElem (by simp) fun idx _ _ ↦ ?_
    simp only [List.getElem_map, List.getElem_range, Function.comp_apply]
    by_cases hrk : p.2.getD (2 * p.1.1.1.1 - 1 - p.1.2) false = true
    · rw [ite_eq_left hrk, ite_eq_left hrk]; by_cases h1 : idx = 2 * p.1.1.1.1 - 1 - p.1.2
      · simp [h1]
      · simp only [h1, decide_false, beq_false_of_ne h1, Bool.false_eq_true, ↓reduceIte]; split_ifs
        · cases p.2.getD idx false <;>
            cases p.1.1.1.2.getD (idx - (2 * p.1.1.1.1 - 1 - p.1.2 - p.1.1.1.1)) false <;> rfl
        · rfl
    · rw [ite_eq_right hrk, ite_eq_right hrk]
  have hinv (q : (ℕ × List Bool) × List Bool × List Bool) (n : ℕ) :
      iterUnary (fun p : (((ℕ × List Bool) × List Bool × List Bool) × ℕ) × List Bool ↦
          fieldRedStep p.1.1.1.1 p.1.1.1.2 p.1.2 p.2)
        (fun q ↦ polyMul2Bits q.1.1 q.2.1 q.2.2) q n =
        (List.range n).foldl (fun r j ↦ fieldRedStep q.1.1 q.1.2 j r)
          (polyMul2Bits q.1.1 q.2.1 q.2.2) ∧
        ((List.range n).foldl (fun r j ↦ fieldRedStep q.1.1 q.1.2 j r)
          (polyMul2Bits q.1.1 q.2.1 q.2.2)).length = 2 * q.1.1 := by
    induction n with
    | zero => exact ⟨by simp [iterUnary_zero], length_polyMul2Bits _ _ _⟩
    | succ _ ih =>
      rw [iterUnary_succ, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih.1]
      exact ⟨rfl, length_fieldRedStep _ _ _ _⟩
  have hinit : ComputableInPolyTime eIn eRaw (fun q ↦ polyMul2Bits q.1.1 q.2.1 q.2.2) :=
    (ht.prodMk psnd).comp poly_polyMul2Bits
  have hiter := ht.iterate_unary hinit hstep (Polynomial.C 2 * Polynomial.X) fun q j _ ↦ by
    have : q.1.1 ≤ (eIn q).length := by simp [eIn]; omega
    rw [(hinv q j).1, (hinv q j).2]
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]; omega
  exact (ht.build_bool_list (pget_d (pfst.comp hiter) psnd)).of_eq fun q ↦ by
    dsimp only [Function.comp_apply, fieldMulMod]; rw [(hinv q q.1.1).1]
    have h2q := (hinv q q.1.1).2
    refine List.ext_getElem (by simp [h2q]; omega) fun i hi _ ↦ by
      simp only [List.length_map, List.length_range] at hi
      rw [List.getElem_map, List.getElem_range, List.getElem_take,
        List.getD_eq_getElem _ _ (by omega)]
private theorem poly_pAdd :
    ComputableInPolyTime (encodeProdList (encodeProdList unaryUnit unaryUnit)
      (encodeProdList eRaw eRaw)) eRaw
      (fun q : (ℕ × ℕ) × List Bool × List Bool ↦ pAdd q.1.1 q.1.2 q.2.1 q.2.2) :=
  ((pmul (pmul (pconst 2) (pfst.comp psnd)) (pfst.comp pfst)).build_bool_list
    ((pget_d (pfst.comp (psnd.comp pfst)) psnd).beq_bool
      (pget_d (pfst.comp (psnd.comp psnd)) psnd)).not).of_eq fun q ↦ by
    unfold pAdd; refine List.ext_getElem (by simp) fun i _ _ ↦ ?_
    simp only [List.getElem_map, List.getElem_range, Function.comp_apply]
    cases q.2.1.getD i false <;> cases q.2.2.getD i false <;> rfl
private theorem poly_pMulXMod :
    ComputableInPolyTime (encodeProdList (encodeProdList unaryUnit unaryUnit) eRaw) eRaw
      (fun q : (ℕ × ℕ) × List Bool ↦ pMulXMod q.1.1 q.1.2 q.2) := by
  let eP := encodeProdList (encodeProdList (encodeProdList unaryUnit unaryUnit) eRaw) unaryUnit
  have ht : ComputableInPolyTime eP unaryUnit (fun r ↦ r.1.1.1) := (pfst.comp pfst).comp pfst
  have hs : ComputableInPolyTime eP unaryUnit (fun r ↦ r.1.1.2) := (pfst.comp pfst).comp psnd
  have hP : ComputableInPolyTime eP eRaw (fun r ↦ r.1.2) := pfst.comp psnd
  have hi := pdiv psnd ht; have hj := pmod psnd ht
  have hlead := pget_d hP (padd (pmul (psub (pmul (pconst 2) hs) (pconst 1)) ht) hj)
  have hprev := pget_d hP (padd (pmul (psub hi (pconst 1)) ht) hj)
  refine ((pmul (pmul (pconst 2) (pfst.comp psnd)) (pfst.comp pfst)).build_bool_list
    (ComputableInPolyTime.ite (peq hi (pconst 0)) hlead
      (ComputableInPolyTime.ite (peq hi hs) (hprev.beq_bool hlead).not hprev))).of_eq fun q ↦ ?_
  unfold pMulXMod; refine List.ext_getElem (by simp) fun idx _ _ ↦ ?_
  simp only [List.getElem_map, List.getElem_range, Function.comp_apply]
  by_cases h0 : idx / q.1.1 = 0
  · simp [h0]
  · simp only [h0, decide_false, beq_false_of_ne h0, Bool.false_eq_true, ↓reduceIte]
    by_cases h1 : idx / q.1.1 = q.1.2
    · simp only [h1, decide_true, beq_self_eq_true, ↓reduceIte]
      cases q.2.getD ((q.1.2 - 1) * q.1.1 + idx % q.1.1) false <;>
        cases q.2.getD ((2 * q.1.2 - 1) * q.1.1 + idx % q.1.1) false <;> rfl
    · simp [h1, beq_false_of_ne h1]
private abbrev eP3 : ((ℕ × ℕ) × List Bool) × List Bool × List Bool →
    List (((Unit ⊕ Unit) ⊕ Bool) ⊕ Bool ⊕ Bool) :=
  encodeProdList (encodeProdList (encodeProdList unaryUnit unaryUnit) eRaw)
    (encodeProdList eRaw eRaw)
private abbrev eP3S := encodeProdList (encodeProdList eP3 unaryUnit) (encodeProdList eRaw eRaw)
private theorem eP3_ts_le (q : ((ℕ × ℕ) × List Bool) × List Bool × List Bool) :
    q.1.1.1 ≤ (eP3 q).length ∧ q.1.1.2 ≤ (eP3 q).length := by simp [eP3]; omega
private theorem p3_ht : ComputableInPolyTime eP3 unaryUnit (fun q ↦ q.1.1.1) :=
  (pfst.comp pfst).comp pfst
private theorem p3_hs : ComputableInPolyTime eP3 unaryUnit (fun q ↦ q.1.1.2) :=
  (pfst.comp pfst).comp psnd
private theorem p3_hL : ComputableInPolyTime eP3 unaryUnit (fun q ↦ 2 * q.1.1.2 * q.1.1.1) :=
  pmul (pmul (pconst 2) p3_hs) p3_ht
private theorem p3_htS : ComputableInPolyTime eP3S unaryUnit (fun p ↦ p.1.1.1.1.1) :=
  (pfst.comp pfst).comp p3_ht
private theorem p3_hsS : ComputableInPolyTime eP3S unaryUnit (fun p ↦ p.1.1.1.1.2) :=
  (pfst.comp pfst).comp p3_hs
private theorem p3_hmS : ComputableInPolyTime eP3S eRaw (fun p ↦ p.1.1.1.2) :=
  (pfst.comp pfst).comp (pfst.comp psnd)
private theorem p3_hQS : ComputableInPolyTime eP3S eRaw (fun p ↦ p.1.1.2.2) :=
  (pfst.comp pfst).comp (psnd.comp psnd)
private theorem p3_hst1 : ComputableInPolyTime eP3S eRaw (fun p ↦ p.2.1) := psnd.comp pfst
private theorem p3_hst2 : ComputableInPolyTime eP3S eRaw (fun p ↦ p.2.2) := psnd.comp psnd
private theorem p3_dec : ComputableInPolyTime eP3 eRaw (fun q ↦ decodePoly q.1.1.1 q.1.1.2 q.2.1) :=
  p3_hL.build_bool_list (pget_d (pfst.comp (psnd.comp pfst)) psnd)
private theorem p3_coeff {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ} {ht hi : α → ℕ}
    {hP : α → List Bool} (hht : ComputableInPolyTime ea unaryUnit ht)
    (hhi : ComputableInPolyTime ea unaryUnit hi) (hhP : ComputableInPolyTime ea eRaw hP) :
    ComputableInPolyTime ea eRaw (fun x ↦ coeffAt (ht x) (hP x) (hi x)) :=
  hht.build_bool_list (pget_d (pfst.comp hhP) (padd (pmul (pfst.comp hhi) (pfst.comp hht)) psnd))
private theorem poly_pScale : ComputableInPolyTime eP3 eRaw
    (fun q ↦ pScale q.1.1.1 q.1.1.2 q.1.2 q.2.1 q.2.2) :=
  (pmul (pconst 2) p3_hs).build_flatMap_bool ((((pfst.comp p3_ht).prodMk
    ((pfst.comp pfst).comp psnd)).prodMk (((pfst.comp psnd).comp pfst).prodMk
      (p3_coeff (pfst.comp p3_ht) psnd ((pfst.comp psnd).comp psnd)))).comp poly_fieldMulMod)
private theorem poly_pMulMod : ComputableInPolyTime eP3 eRaw
    (fun q ↦ pMulMod q.1.1.1 q.1.1.2 q.1.2 q.2.1 q.2.2) :=
  poly_foldl_pair (step := fun q ↦ pMulStep q.1.1.1 q.1.1.2 q.1.2 q.2.2)
    (pmul (pconst 2) p3_hs) p3_hL p3_dec (polyTime_list_replicate p3_hL (pconst false))
    ((((p3_htS.prodMk p3_hsS).prodMk p3_hst1).comp poly_pMulXMod).of_eq fun _ ↦ rfl)
    ((((p3_htS.prodMk p3_hsS).prodMk (p3_hst2.prodMk ((((p3_htS.prodMk p3_hsS).prodMk p3_hmS).prodMk
      ((p3_coeff p3_htS (pfst.comp psnd) p3_hQS).prodMk p3_hst1)).comp poly_pScale))).comp
        poly_pAdd).of_eq fun _ ↦ rfl)
    (Polynomial.C 4 * Polynomial.X ^ 2) fun q j _ ↦ by
      obtain ⟨ht_le, hs_le⟩ := eP3_ts_le q
      set st := (List.range j).foldl (pMulStep q.1.1.1 q.1.1.2 q.1.2 q.2.2)
        (decodePoly q.1.1.1 q.1.1.2 q.2.1, pZero q.1.1.1 q.1.1.2)
      have hl : st.1.length = 2 * q.1.1.2 * q.1.1.1 ∧ st.2.length = 2 * q.1.1.2 * q.1.1.1 := by
        cases j with
        | zero => simp [st, decodePoly, pZero]
        | succ _ => simp [st, List.range_succ, pMulStep, pMulXMod, pAdd]
      dsimp only [st, pZero] at hl; refine ⟨hl.1, ?_⟩
      simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X]
      rw [hl.1, hl.2]; nlinarith
private theorem poly_pPowMod : ComputableInPolyTime eP3 eRaw
    (fun q ↦ pPowMod q.1.1.1 q.1.1.2 q.1.2 q.2.1 q.2.2) := by
  have hpar := (p3_htS.prodMk p3_hsS).prodMk p3_hmS
  exact poly_foldl_pair (step := fun q ↦ pPowStep q.1.1.1 q.1.1.2 q.1.2 q.2.2)
    (plen (psnd.comp psnd)) p3_hL p3_dec (p3_hL.build_bool_list (peq psnd (pconst 0)))
    (((hpar.prodMk (p3_hst1.prodMk p3_hst1)).comp poly_pMulMod).of_eq fun _ ↦ rfl)
    ((ComputableInPolyTime.ite (pget_d p3_hQS (pfst.comp psnd))
      ((hpar.prodMk (p3_hst2.prodMk p3_hst1)).comp poly_pMulMod) p3_hst2).of_eq fun _ ↦ rfl)
    (Polynomial.C 4 * Polynomial.X ^ 2) fun q j _ ↦ by
      obtain ⟨ht_le, hs_le⟩ := eP3_ts_le q
      have hl : ∀ n, ((List.range n).foldl (pPowStep q.1.1.1 q.1.1.2 q.1.2 q.2.2)
          (decodePoly q.1.1.1 q.1.1.2 q.2.1, pOne q.1.1.1 q.1.1.2)).1.length =
          2 * q.1.1.2 * q.1.1.1 ∧ ((List.range n).foldl (pPowStep q.1.1.1 q.1.1.2 q.1.2 q.2.2)
          (decodePoly q.1.1.1 q.1.1.2 q.2.1, pOne q.1.1.1 q.1.1.2)).2.length =
          2 * q.1.1.2 * q.1.1.1 := fun n ↦ by
        induction n with
        | zero => simp [decodePoly, pOne]
        | succ n ih =>
          rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
          dsimp only [pPowStep]; refine ⟨length_pMulMod _ _ _ _ _, ?_⟩
          cases q.2.2.getD n false <;> [exact ih.2; exact length_pMulMod _ _ _ _ _]
      have hlj := hl j; dsimp only [pOne] at hlj; refine ⟨hlj.1, ?_⟩
      simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X]
      rw [hlj.1, hlj.2]; nlinarith
private theorem poly_pEval : ComputableInPolyTime eP3 eRaw
    (fun q ↦ pEval q.1.1.1 q.1.1.2 q.1.2 q.2.1 q.2.2) := by
  have hprod := ((p3_htS.prodMk p3_hmS).prodMk
    ((p3_coeff p3_htS (pfst.comp psnd) ((pfst.comp pfst).comp (psnd.comp pfst))).prodMk
      p3_hst1)).comp poly_fieldMulMod
  have hs2 : ComputableInPolyTime eP3S eRaw (fun p ↦ fAdd p.1.1.1.1.1 p.2.2
      (fieldMulMod p.1.1.1.1.1 p.1.1.1.2 (coeffAt p.1.1.1.1.1 p.1.1.2.1 p.1.2) p.2.1)) :=
    (p3_htS.build_bool_list
      ((pget_d (pfst.comp p3_hst2) psnd).beq_bool (pget_d (pfst.comp hprod) psnd)).not).of_eq
      fun p ↦ by
        unfold fAdd; refine List.ext_getElem (by simp) fun j _ _ ↦ ?_
        simp only [List.getElem_map, List.getElem_range, Function.comp_apply]
        cases p.2.2.getD j false <;> cases (fieldMulMod p.1.1.1.1.1 p.1.1.1.2
          (coeffAt p.1.1.1.1.1 p.1.1.2.1 p.1.2) p.2.1).getD j false <;> rfl
  exact poly_foldl_pair (step := fun q ↦ pEvalStep q.1.1.1 q.1.2 q.2.1 q.2.2)
    (pmul (pconst 2) p3_hs) p3_ht (p3_ht.build_bool_list (peq psnd (pconst 0)))
    (polyTime_list_replicate p3_ht (pconst false))
    ((((p3_htS.prodMk p3_hmS).prodMk (p3_hst1.prodMk p3_hQS)).comp poly_fieldMulMod).of_eq
      fun _ ↦ rfl) (hs2.of_eq fun _ ↦ rfl) (Polynomial.C 2 * Polynomial.X) fun q j _ ↦ by
      have ht_le := (eP3_ts_le q).1
      set st := (List.range j).foldl (pEvalStep q.1.1.1 q.1.2 q.2.1 q.2.2)
        (fOne q.1.1.1, fZero q.1.1.1)
      have hl : st.1.length = q.1.1.1 ∧ st.2.length = q.1.1.1 := by
        cases j with
        | zero => simp [st, fOne, fZero]
        | succ _ =>
          dsimp only [st]; rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
          exact ⟨length_fieldMulMod _ _ _ _, by simp [pEvalStep, fAdd]⟩
      dsimp only [st, fOne, fZero] at hl; refine ⟨hl.1, ?_⟩
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]; rw [hl.1, hl.2]; omega

/-- `pvNeighborBits` is computable in polynomial time. -/
theorem computableInPolyTime_pvNeighborBits :
    MultiTapePolyTime
      (fun q : List Bool × (ℕ × ℕ × ℕ × ℕ × List Bool × List Bool) ↦
        pvNeighborBits q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2.1 q.2.2.2.2.2.1 q.2.2.2.2.2.2)
      (encPair encBits encPvParam) encBits := by
  let ePar := encodeProdList unaryUnit (encodeProdList unaryUnit (encodeProdList unaryUnit
    (encodeProdList unaryUnit (encodeProdList eRaw eRaw))))
  let eIn := encodeProdList eRaw ePar
  let eP := encodeProdList (encodeProdList eIn unaryUnit) (encodeProdList eRaw eRaw)
  have hbPar : HasCslibEncoding ePar encPvParam := inferInstance
  have hbIn : HasCslibEncoding eIn (encPair encBits encPvParam) := inferInstance
  have hB : ComputableInPolyTime eIn unaryUnit (fun q ↦ q.2.1) := psnd.comp pfst
  have ht : ComputableInPolyTime eIn unaryUnit (fun q ↦ q.2.2.1) := (psnd.comp psnd).comp pfst
  have hs : ComputableInPolyTime eIn unaryUnit (fun q ↦ q.2.2.2.1) :=
    ((psnd.comp psnd).comp psnd).comp pfst
  have hm : ComputableInPolyTime eIn unaryUnit (fun q ↦ q.2.2.2.2.1) :=
    (((psnd.comp psnd).comp psnd).comp psnd).comp pfst
  have hhB : ComputableInPolyTime eIn eRaw (fun q ↦ q.2.2.2.2.2.1) :=
    ((((psnd.comp psnd).comp psnd).comp psnd).comp psnd).comp pfst
  have hyB : ComputableInPolyTime eIn eRaw (fun q ↦ q.2.2.2.2.2.2) :=
    ((((psnd.comp psnd).comp psnd).comp psnd).comp psnd).comp psnd
  have hyPad : ComputableInPolyTime eIn eRaw (fun q ↦ fAdd q.2.2.1 q.2.2.2.2.2.2 []) :=
    (ht.build_bool_list (pget_d (pfst.comp hyB) psnd)).of_eq fun q ↦ by
      unfold fAdd; refine List.ext_getElem (by simp) fun j _ _ ↦ by simp
  have hL := pmul (pmul (pconst 2) hs) ht
  have hP0 : ComputableInPolyTime eIn eRaw (fun q ↦ decodePoly q.2.2.1 q.2.2.2.1 q.1) :=
    hL.build_bool_list (pget_d (pfst.comp pfst) psnd)
  have hpar : ComputableInPolyTime eP (encodeProdList (encodeProdList unaryUnit unaryUnit) eRaw)
      (fun p ↦ ((p.1.1.2.2.1, p.1.1.2.2.2.1),
        encodeBinaryNat (leastIrredCode p.1.1.2.1 p.1.1.2.2.1))) :=
    (((pfst.comp pfst).comp ht).prodMk ((pfst.comp pfst).comp hs)).prodMk
      ((pfst.comp pfst).comp ((hB.prodMk ht).comp poly_leastIrredBits))
  have hst1 : ComputableInPolyTime eP eRaw (fun p ↦ p.2.1) := psnd.comp pfst
  have hst2 : ComputableInPolyTime eP eRaw (fun p ↦ p.2.2) := psnd.comp psnd
  have hres := poly_foldl_pair (step := fun q ↦ pvIterStep q.2.2.1 q.2.2.2.1
      (encodeBinaryNat (leastIrredCode q.2.1 q.2.2.1)) q.2.2.2.2.2.1
      (fAdd q.2.2.1 q.2.2.2.2.2.2 [])) hm hL hP0 hyPad
    (((hpar.prodMk (hst1.prodMk ((pfst.comp pfst).comp hhB))).comp poly_pPowMod).of_eq fun _ ↦ rfl)
    ((papp hst2 ((hpar.prodMk (hst1.prodMk ((pfst.comp pfst).comp hyPad))).comp poly_pEval)).of_eq
      fun _ ↦ rfl)
    (Polynomial.C 3 * Polynomial.X ^ 2 + Polynomial.X) fun q j hj ↦ by
      have htsm : q.2.2.1 ≤ (eIn q).length ∧ q.2.2.2.1 ≤ (eIn q).length ∧
          q.2.2.2.2.1 ≤ (eIn q).length := by simp [eIn, ePar]; omega
      have hl : ∀ n, ((List.range n).foldl (pvIterStep q.2.2.1 q.2.2.2.1
            (encodeBinaryNat (leastIrredCode q.2.1 q.2.2.1)) q.2.2.2.2.2.1
            (fAdd q.2.2.1 q.2.2.2.2.2.2 [])) (decodePoly q.2.2.1 q.2.2.2.1 q.1,
            fAdd q.2.2.1 q.2.2.2.2.2.2 [])).1.length = 2 * q.2.2.2.1 * q.2.2.1 ∧
          ((List.range n).foldl (pvIterStep q.2.2.1 q.2.2.2.1
            (encodeBinaryNat (leastIrredCode q.2.1 q.2.2.1)) q.2.2.2.2.2.1
            (fAdd q.2.2.1 q.2.2.2.2.2.2 [])) (decodePoly q.2.2.1 q.2.2.2.1 q.1,
            fAdd q.2.2.1 q.2.2.2.2.2.2 [])).2.length = (n + 1) * q.2.2.1 := fun n ↦ by
        induction n with
        | zero => simp [decodePoly, fAdd]
        | succ n ih =>
          rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
          dsimp only [pvIterStep]
          exact ⟨length_pPowMod _ _ _ _ _, by rw [List.length_append, ih.2, length_pEval]; ring⟩
      refine ⟨(hl j).1, ?_⟩
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
        Polynomial.eval_C, Polynomial.eval_X]
      rw [(hl j).1, (hl j).2]; nlinarith
  exact (hbIn.of_cslib.comp hres).of_eq fun _ ↦ rfl

private theorem length_frameBits_pv (w : List Bool) : (frameBits w).length = 2 * w.length + 1 := by
  induction w with | nil => rfl | cons _ w ih => simp [frameBits_cons, ih]; omega
private theorem length_encPair_pv {α β : Type} (eA : α ↪ List Bool) (eB : β ↪ List Bool)
    (p : α × β) : (encPair eA eB p).length = 2 * (eA p.1).length + 1 + (eB p.2).length := by
  simp [encPair_apply, length_frameBits_pv]

/-- Uniform polynomial-size De Morgan neighbor-list circuit builder for `pvNeighborNat`. -/
theorem exists_circuit_pvNeighborNat :
    ∃ C₀ K₀ : ℕ, ∀ (M t k m h : ℕ),
      1 ≤ t → 1 ≤ m → h ≤ 2 ^ t → 2 * 3 ^ k ≤ 3 * Nat.clog 2 M → m ≤ Nat.clog 2 M →
      let d := 2 ^ t; let wU := Nat.clog 2 M; let wV := (m + 1) * t
      ∃ c : MultiCircuit (Fin wU) (Fin (d * wV)),
        c.size ≤ C₀ * (d + wU + 2) ^ K₀ ∧
        ∀ (x : BitString wU) (j : Fin d) (b : Fin wV) (idx : Fin (d * wV)),
          idx.val = j.val * wV + b.val →
          c.eval x idx =
            (pvNeighborNat wU t k m h (lsbValue (List.ofFn x)) j.val).testBit b.val := by
  let encFull := encPair encUnary encPvParam
  let bitPred : List Bool × (ℕ × (ℕ × ℕ × ℕ × ℕ × List Bool × List Bool)) → Bool :=
    fun q ↦ (pvNeighborBits q.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2.1 q.2.2.2.2.2.1
      q.2.2.2.2.2.2.1 q.2.2.2.2.2.2.2).getD q.2.1 false
  have hbitPred : MultiTapePolyTime bitPred (encPair encBits encFull) encBool := by
    let eFull := encodeProdList unaryUnit (fun p ↦ encPvParam p)
    let eIn := encodeProdList eRaw eFull
    have hbFull : HasCslibEncoding eFull encFull := inferInstance
    have hbIn : HasCslibEncoding eIn (encPair encBits encFull) := inferInstance
    have hbPair : HasCslibEncoding (encodeProdList eRaw (fun p ↦ encPvParam p))
        (encPair encBits encPvParam) := inferInstance
    have hBits := (((computableInPolyTime_fst eRaw eFull).prodMk
      ((computableInPolyTime_snd eRaw eFull).comp (computableInPolyTime_snd unaryUnit _))).comp
        hbPair.to_cslib).comp computableInPolyTime_pvNeighborBits
    exact (hbIn.of_cslib.comp (pget_d hBits
      ((computableInPolyTime_snd eRaw eFull).comp (computableInPolyTime_fst unaryUnit _)))).comp
      instHasCslibEncodingBool.to_cslib
  obtain ⟨C₁, K₁, hcirc⟩ := exists_circuit_family_of_polyTime_bits hbitPred
  refine ⟨C₁ * 48 ^ K₁, 2 * K₁ + 3, fun M t k m h ht hm hh hdeg hm_le ↦ ?_⟩
  have _ := ht; have _ := hm; set d := 2 ^ t; set wU := Nat.clog 2 M; set wV := (m + 1) * t
  have hwV_pos : 0 < wV := by positivity
  let mkParam (idx : Fin (d * wV)) :=
    (idx.val % wV, (2 ^ (t + 1), (t, (3 ^ k, (m, (h.bits, lowBits t (idx.val / wV)))))))
  let bitC (idx : Fin (d * wV)) : Circuit (Fin wU) := (hcirc wU (mkParam idx)).choose
  have ht_le_d : t ≤ d := le_of_lt Nat.lt_two_pow_self
  have hh_len : h.bits.length ≤ t + 1 := by
    rw [Nat.size_eq_bits_len]; rcases eq_or_ne h 0 with rfl | _
    · simp
    · rw [Nat.size_le]; exact lt_of_le_of_lt hh (by rw [pow_succ]; omega)
  have hsk_le : 3 ^ k ≤ 2 * wU := by omega
  have hwV_le : wV ≤ (wU + 1) * d := Nat.mul_le_mul (by omega) ht_le_d
  have hsize_one (idx : Fin (d * wV)) :
      (bitC idx).size ≤ C₁ * 48 ^ K₁ * (d + wU + 2) ^ (2 * K₁) := by
    have hb_le : idx.val % wV ≤ (wU + 1) * d := (Nat.mod_lt _ hwV_pos).le.trans hwV_le
    have hlen : wU + (encFull (mkParam idx)).length + 2 ≤ 48 * (d + wU + 2) ^ 2 := by
      simp only [encFull, encPvParam, mkParam, length_encPair_pv, encUnary_apply,
        List.length_replicate, encBits, Function.Embedding.refl_apply, lowBits,
        List.length_map, List.length_range]
      rw [show 2 ^ (t + 1) = 2 * d by dsimp [d]; ring]; nlinarith
    calc (bitC idx).size ≤ C₁ * (wU + (encFull (mkParam idx)).length + 2) ^ K₁ :=
          (hcirc wU (mkParam idx)).choose_spec.1
      _ ≤ C₁ * (48 * (d + wU + 2) ^ 2) ^ K₁ := Nat.mul_le_mul_left C₁ (Nat.pow_le_pow_left hlen K₁)
      _ = C₁ * 48 ^ K₁ * (d + wU + 2) ^ (2 * K₁) := by rw [mul_pow, ← pow_mul, ← mul_assoc]
  refine ⟨MultiCircuit.ofCircuitFamily bitC, ?_, fun x j b idx hidx ↦ ?_⟩
  · have hdwV : d * wV ≤ (d + wU + 2) ^ 3 := (Nat.mul_le_mul_left d hwV_le).trans <| by
      rw [show (d + wU + 2) ^ 3 = (d + wU + 2) * ((d + wU + 2) * (d + wU + 2)) by ring]
      exact Nat.mul_le_mul (by omega) (Nat.mul_le_mul (by omega) (by omega))
    rw [MultiCircuit.size_ofCircuitFamily]
    calc ∑ idx : Fin (d * wV), (bitC idx).size
        ≤ d * wV * (C₁ * 48 ^ K₁ * (d + wU + 2) ^ (2 * K₁)) := by
          simpa [Fintype.card_fin] using
            Finset.sum_le_sum (s := (Finset.univ : Finset (Fin (d * wV)))) fun idx _ ↦ hsize_one idx
      _ ≤ (d + wU + 2) ^ 3 * (C₁ * 48 ^ K₁ * (d + wU + 2) ^ (2 * K₁)) :=
          Nat.mul_le_mul_right _ hdwV
      _ = C₁ * 48 ^ K₁ * (d + wU + 2) ^ (2 * K₁ + 3) := by ring
  · have hdiv : idx.val / wV = j.val := by
      rw [hidx, mul_comm j.val wV, Nat.mul_add_div hwV_pos,
        Nat.div_eq_zero_iff.2 (.inr b.isLt), add_zero]
    have hmod : idx.val % wV = b.val := by
      rw [hidx, mul_comm j.val wV, Nat.mul_add_mod, Nat.mod_eq_of_lt b.isLt]
    rw [MultiCircuit.eval_ofCircuitFamily, (hcirc wU (mkParam idx)).choose_spec.2 x]
    dsimp [bitPred, mkParam, pvNeighborNat]
    rw [hdiv, hmod, testBit_lsbValue, show lowBits wU (lsbValue (List.ofFn x)) = List.ofFn x by
      simpa using lowBits_lsbValue (List.ofFn x)]

end PolyTimeCerts

end PaperLib.ParvareshVardy

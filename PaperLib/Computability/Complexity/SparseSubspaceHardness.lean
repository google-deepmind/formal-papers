/-
Copyright (c) 2026 The FormalPapers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Computability.Complexity.SparseSystemHardness

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import PaperLib.Computability.Complexity.CookLevin.Reduction
import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.BinaryArithmetic
import PaperLib.Computability.Complexity.PolynomialTime.BinaryDivision
import PaperLib.Computability.Complexity.PolynomialTime.BinaryNatList
import PaperLib.Computability.Complexity.PolynomialTime.Combinators
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import PaperLib.Computability.Complexity.PolynomialTime.ExtendedGCD
import PaperLib.Computability.Complexity.PolynomialTime.SignedBinaryArithmetic

/-!
# NP-Completeness of Sparse Subspace Clustering Decision (`SSCDecision`)

This module establishes NP-completeness (under standard Lean axioms) on multi-stack Turing machines
for **Sparse Subspace Clustering Decision (`SSCDecision`)**: given a `d × N` rational data matrix
`X` and a total off-diagonal sparsity budget `k ∈ ℕ`, decide whether there exists an `N × N`
rational self-representation matrix `Z` satisfying `X Z = X`, `diag(Z) = 0`, and `‖Z‖₀ ≤ k`.

NP-membership verifies a guessed off-diagonal support mask via exact integer-clearing and
fraction-free Bareiss elimination (`ratLinearSystemFeasible`); NP-hardness reduces from
`SparseLinearSystem` via zero-column stripping and the duplicated-dictionary gadget
`X' = [A' | A' | b]` with budget `k = 2 n' + t`.

## Main definitions

- `PaperLib.Computability.Complexity.SSCDecisionInstance`,
  `PaperLib.Computability.Complexity.encSSCDecision`,
  `PaperLib.Computability.Complexity.SSCDecision`: sparse subspace clustering `ℓ₀` decision problem.
- `PaperLib.Computability.Complexity.SSCDecision.nonzeroCols`,
  `PaperLib.Computability.Complexity.SSCDecision.yesInstance`,
  `PaperLib.Computability.Complexity.SSCDecision.fromSparseLinearSystem`: polynomial-time reduction
  from `SparseLinearSystem` to `SSCDecision`.

## Main results

- `PaperLib.Computability.Complexity.SSCDecision.mem_NP`,
  `PaperLib.Computability.Complexity.SSCDecision.fromSparseLinearSystem_mem_iff`,
  `PaperLib.Computability.Complexity.polyTimeReducible_SparseLinearSystem_SSCDecision`,
  `PaperLib.Computability.Complexity.SSCDecision_npHard`,
  `PaperLib.Computability.Complexity.SSCDecision_npComplete`.

## References

- E. Elhamifar and R. Vidal, *Sparse subspace clustering: Algorithm, theory, and applications*,
  IEEE Trans. Pattern Anal. Mach. Intell. **35** (2013), no. 11, 2765–2781,
  doi:10.1109/TPAMI.2013.57.

## Tags

computational complexity, NP-completeness, sparse subspace clustering, self-representation
-/

public section

namespace PaperLib.Computability.Complexity

open Finset _root_.Computability PaperLib.Computability PaperLib.Computability.PolyCombinators
open scoped _root_.Matrix

/-- An instance `(d, N, data, budget)` of **Sparse Subspace Clustering Decision**: a `d × N`
rational data matrix `data` (`d, N` in unary) and a binary off-diagonal `ℓ₀` budget `budget`. -/
@[ext]
structure SSCDecisionInstance where
  /-- Ambient dimension (rows of `X`), encoded in unary. -/
  d : ℕ
  /-- Number of data points (columns of `X`), encoded in unary. -/
  N : ℕ
  /-- Explicit `d × N` rational data matrix `X`. -/
  data : List (List ℚ)
  /-- Total off-diagonal sparsity budget `k` (`‖Z‖₀ ≤ k`), encoded in binary. -/
  budget : ℕ
  deriving DecidableEq, Repr

private abbrev SSCRaw : Type := ℕ × ℕ × List ℕ × List ℕ × ℕ
private abbrev encSSCRaw : SSCRaw ↪ List Bool :=
  encPair encUnary (encPair encUnary (encPair encBinNatListEmb
    (encPair encBinNatListEmb encBinNatEmb)))
private abbrev encSSCProd : SSCRaw → List (Unit ⊕ Unit ⊕ Bool ⊕ Bool ⊕ Bool) :=
  encodeProdList unaryUnit (encodeProdList unaryUnit (encodeProdList encodeBinaryNatList
    (encodeProdList encodeBinaryNatList encodeBinaryNat)))
private def toSSCRaw (x : SSCDecisionInstance) : SSCRaw :=
  (x.d, x.N, encodeRectRat x.d x.N x.data, encodeRatMat x.data, x.budget)

/-- Canonical binary encoding of `SSCDecisionInstance`: unary `(d, N)` paired with binary
natural-number lists encoding the `d × N` rational table, ragged `data`, and `budget`. -/
def encSSCDecision : SSCDecisionInstance ↪ List Bool where
  toFun x := encSSCRaw (toSSCRaw x)
  inj' x y h := by
    have hr := encSSCRaw.injective h
    simp only [toSSCRaw, Prod.mk.injEq] at hr
    exact SSCDecisionInstance.ext hr.1 hr.2.1 (encodeRatMat_injective hr.2.2.2.1) hr.2.2.2.2

/-- **Sparse Subspace Clustering Decision (`SSCDecision`)**: instances admitting an `N × N`
rational self-representation matrix `Z` satisfying `X Z = X`, `diag(Z) = 0`, and `‖Z‖₀ ≤ budget`.
-/
@[expose]
def SSCDecision : Set SSCDecisionInstance :=
  {x | ∃ Z : Fin x.N → Fin x.N → ℚ,
    (∀ r : Fin x.d, ∀ j : Fin x.N,
      ∑ l : Fin x.N, matEntry x.data r.val l.val * Z l j = matEntry x.data r.val j.val) ∧
    (∀ j : Fin x.N, Z j j = 0) ∧
    ((univ : Finset (Fin x.N × Fin x.N)).filter fun p ↦ Z p.1 p.2 ≠ 0).card ≤ x.budget}

/-- Membership characterization for `SSCDecision`. -/
theorem mem_sscDecision_iff {x : SSCDecisionInstance} :
    x ∈ SSCDecision ↔
      ∃ Z : Fin x.N → Fin x.N → ℚ,
        (∀ r : Fin x.d, ∀ j : Fin x.N,
          ∑ l : Fin x.N, matEntry x.data r.val l.val * Z l j = matEntry x.data r.val j.val) ∧
        (∀ j : Fin x.N, Z j j = 0) ∧
        ((univ : Finset (Fin x.N × Fin x.N)).filter fun p ↦ Z p.1 p.2 ≠ 0).card ≤ x.budget :=
  Iff.rfl

namespace SSCDecision

private lemma hasCslib_sscRaw : HasCslibEncoding encSSCProd encSSCRaw := by
  let _ : HasCslibEncoding encodeBinaryNat encBinNatEmb := HasCslibEncoding.of_eq fun _ ↦ rfl
  let _ : HasCslibEncoding encodeBinaryNatList encBinNatListEmb :=
    HasCslibEncoding.of_eq fun _ ↦ rfl
  infer_instance

private lemma computableInPolyTime_toSSCRaw :
    ComputableInPolyTime encSSCDecision encSSCProd toSSCRaw :=
  computableInPolyTime_reencode_along hasCslib_sscRaw.of_cslib toSSCRaw
    (fun _ ↦ rfl) (fun _ ↦ rfl)

private lemma length_encSSC_ge_components (x : SSCDecisionInstance) :
    x.d ≤ (encSSCDecision x).length ∧
    x.N ≤ (encSSCDecision x).length ∧
    (encodeBinaryNatList (encodeRectRat x.d x.N x.data)).length ≤ (encSSCDecision x).length := by
  have hframe : ∀ w : List Bool, (frameBits w).length = 2 * w.length + 1 := by
    intro w; induction w with
    | nil => rfl
    | cons _ _ ih => rw [frameBits_cons, List.length_cons, List.length_cons, ih,
        List.length_cons]; omega
  have hlen : (encSSCDecision x).length =
      (frameBits (encUnary x.d)).length + ((frameBits (encUnary x.N)).length +
        ((frameBits (encodeBinaryNatList (encodeRectRat x.d x.N x.data))).length +
          ((frameBits (encodeBinaryNatList (encodeRatMat x.data))).length +
            (encodeBinaryNat x.budget).length))) := by
    change (encSSCRaw (toSSCRaw x)).length = _
    simp only [encSSCRaw, toSSCRaw, encPair_apply, List.length_append]; rfl
  rw [hlen, hframe, hframe, hframe, hframe]
  simp only [encUnary_apply, List.length_replicate]; omega

private def sscRowDenomStep (p : ((SSCDecisionInstance × ℕ) × ℕ) × List ℕ) : List ℕ :=
  [p.2.headD 1 *
    (encodeRectRat p.1.1.1.d p.1.1.1.N p.1.1.1.data).getD
      (2 * (p.1.1.2 * p.1.1.1.N + p.1.2) + 1) 1]

private def sscRowDenom (x : SSCDecisionInstance) (r : ℕ) : ℕ :=
  (iterNatList sscRowDenomStep (fun _ ↦ [1]) (x, r) x.N).headD 1

private lemma iterNatList_sscRowDenomStep (x : SSCDecisionInstance) (r k : ℕ) :
    iterNatList sscRowDenomStep (fun _ ↦ [1]) (x, r) k =
    [∏ l ∈ Finset.range k,
      (encodeRectRat x.d x.N x.data).getD (2 * (r * x.N + l) + 1) 1] := by
  induction k with
  | zero => rw [iterNatList_zero]; simp
  | succ k ih =>
    rw [iterNatList_succ, ih, Finset.prod_range_succ]
    simp only [sscRowDenomStep, List.headD_cons]

private lemma sscRowDenom_eq_of_lt (x : SSCDecisionInstance) {r : ℕ} (hr : r < x.d) :
    sscRowDenom x r = ∏ l ∈ Finset.range x.N, (matEntry x.data r l).den := by
  unfold sscRowDenom; rw [iterNatList_sscRowDenomStep, List.headD_cons]
  exact Finset.prod_congr rfl fun l hl ↦
    (SparseLinearSystem.getD_encodeRectRat x.data hr (Finset.mem_range.mp hl)).2

private lemma sscRowDenom_pos (x : SSCDecisionInstance) {r : ℕ} (hr : r < x.d) :
    0 < sscRowDenom x r := by
  rw [sscRowDenom_eq_of_lt x hr]
  exact Nat.pos_of_ne_zero (Finset.prod_ne_zero_iff.mpr fun l _ ↦ (matEntry x.data r l).pos.ne')

private lemma dvd_sscRowDenom (x : SSCDecisionInstance) {r l : ℕ} (hr : r < x.d) (hl : l < x.N) :
    (matEntry x.data r l).den ∣ sscRowDenom x r := by
  rw [sscRowDenom_eq_of_lt x hr]
  exact Finset.dvd_prod_of_mem _ (Finset.mem_range.mpr hl)

private lemma sscRectDenProd_le (x : SSCDecisionInstance) (r k : ℕ) (hk : k ≤ x.N) :
    (∏ l ∈ Finset.range k,
        (encodeRectRat x.d x.N x.data).getD (2 * (r * x.N + l) + 1) 1) ≤
      2 ^ (encodeBinaryNatList (encodeRectRat x.d x.N x.data)).length := by
  set L := encodeRectRat x.d x.N x.data
  have hLlen : L.length = 2 * (x.d * x.N) := by
    simp [L, encodeRectRat, length_flatMap_const
      (f := fun idx : ℕ ↦
        let q := matEntry x.data (idx / x.N) (idx % x.N); [intToNatCode q.num, q.den])
      (m := 2) (fun _ ↦ rfl), mul_comm]
  by_cases hr : r < x.d
  · have hlt : ∀ l ∈ Finset.range k, 2 * (r * x.N + l) + 1 < L.length := fun l hl ↦ by
      have hl' : l < x.N := (Finset.mem_range.mp hl).trans_le hk
      have h1 : r * x.N + l < x.d * x.N := (Nat.add_lt_add_left hl' _).trans_le (by
          rw [show r * x.N + x.N = (r + 1) * x.N by ring]; exact Nat.mul_le_mul_right x.N hr)
      omega
    have hle : (∏ l ∈ Finset.range k, L.getD (2 * (r * x.N + l) + 1) 1) ≤
        ∏ l ∈ Finset.range k, max 1 (L.getD (2 * (r * x.N + l) + 1) 0) :=
      Finset.prod_le_prod fun l hl ↦ by
        have hltl := hlt l hl
        rw [List.getD_eq_getElem _ _ hltl, List.getD_eq_getElem _ _ hltl]; exact le_max_right _ _
    exact hle.trans ((SparseLinearSystem.list_prod_le_of_inj (Finset.range k) L
      (fun l ↦ 2 * (r * x.N + l) + 1) (fun _ _ _ _ h ↦ by omega) hlt).trans
      (SparseLinearSystem.prod_max_one_le_two_pow_len L))
  · have hprod1 : (∏ l ∈ Finset.range k, L.getD (2 * (r * x.N + l) + 1) 1) = 1 :=
      Finset.prod_eq_one fun l _ ↦ List.getD_eq_default _ _ (by
        have := Nat.mul_le_mul_right x.N (Nat.le_of_not_lt hr); omega)
    rw [hprod1]; exact Nat.one_le_two_pow

private lemma computableInPolyTime_sscRowDenom :
    ComputableInPolyTime (encodeProdList encSSCDecision unaryUnit) encodeBinaryNat
      (fun q : SSCDecisionInstance × ℕ ↦ sscRowDenom q.1 q.2) := by
  let E := encodeProdList encSSCDecision unaryUnit
  let Est := encodeProdList (encodeProdList E unaryUnit) encodeBinaryNatList
  have hraw : ComputableInPolyTime E encSSCProd (fun q ↦ toSSCRaw q.1) :=
    pfst.comp computableInPolyTime_toSSCRaw
  have hN : ComputableInPolyTime E unaryUnit (fun q ↦ q.1.N) := hraw.comp (psnd.comp pfst)
  have hinit : ComputableInPolyTime E encodeBinaryNatList
      (fun _ : SSCDecisionInstance × ℕ ↦ [1]) := pconst [1]
  have hraw_st : ComputableInPolyTime Est encSSCProd (fun q ↦ toSSCRaw q.1.1.1) :=
    ((pfst.comp pfst).comp pfst).comp computableInPolyTime_toSSCRaw
  have hN_st : ComputableInPolyTime Est unaryUnit (fun q ↦ q.1.1.1.N) :=
    hraw_st.comp (psnd.comp pfst)
  have hLrect_st : ComputableInPolyTime Est encodeBinaryNatList
      (fun q ↦ encodeRectRat q.1.1.1.d q.1.1.1.N q.1.1.1.data) :=
    hraw_st.comp (psnd.comp (psnd.comp pfst))
  have hr_st : ComputableInPolyTime Est unaryUnit (fun q ↦ q.1.1.2) := pfst.comp (pfst.comp psnd)
  have hl_st : ComputableInPolyTime Est unaryUnit (fun q ↦ q.1.2) := pfst.comp psnd
  have hidx_st := padd (pmul (pconst 2) (padd (pmul hr_st hN_st) hl_st)) (pconst 1)
  have hden_st := SparseLinearSystem.computableInPolyTime_getD_default1 hLrect_st hidx_st
  have hacc := SparseLinearSystem.computableInPolyTime_headD_default1 (ea := Est) (fL := Prod.snd)
    psnd
  have hstep : ComputableInPolyTime Est encodeBinaryNatList sscRowDenomStep :=
    ((hacc.prodMk hden_st).comp computableInPolyTime_mul_nat_binary).comp
      computableInPolyTime_singleton_binNatList
  have hiter := computableInPolyTime_iterate_natList hN hinit hstep
    (Polynomial.C 2 * Polynomial.X + Polynomial.C 4) fun q k hk ↦ by
      rw [iterNatList_sscRowDenomStep]
      have h1 := sscRectDenProd_le q.1 q.2 k hk
      have h2 := (length_encSSC_ge_components q.1).2.2
      have h3 : (encSSCDecision q.1).length ≤ (E q).length := by simp [E]
      have hpow :
          (∏ l ∈ Finset.range k,
            (encodeRectRat q.1.d q.1.N q.1.data).getD (2 * (q.2 * q.1.N + l) + 1) 1) <
          2 ^ ((E q).length + 1) :=
        (h1.trans (Nat.pow_le_pow_right (by omega) (h2.trans h3))).trans_lt
          (Nat.pow_lt_pow_right (by omega) (by omega))
      have hb := SparseLinearSystem.length_encBinNatList_le_of_singleton _ ((E q).length + 1) hpow
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      omega
  exact SparseLinearSystem.computableInPolyTime_headD_default1 hiter

private def sscMaskedMat (x : SSCDecisionInstance) (mask : List Bool) :
    Matrix (Fin (x.d * x.N + x.N * x.N)) (Fin (x.N * x.N)) ℤ :=
  Matrix.of fun row col ↦
    if row.val < x.d * x.N then
      if col.val % x.N = row.val % x.N then
        scaleRatEntry (sscRowDenom x (row.val / x.N))
          (matEntry x.data (row.val / x.N) (col.val / x.N))
      else 0
    else if !mask.getD (row.val - x.d * x.N) false &&
        decide (col.val = row.val - x.d * x.N) then 1 else 0

private def sscMaskedRhs (x : SSCDecisionInstance) : Fin (x.d * x.N + x.N * x.N) → ℤ :=
  fun row ↦
    if row.val < x.d * x.N then
      scaleRatEntry (sscRowDenom x (row.val / x.N))
        (matEntry x.data (row.val / x.N) (row.val % x.N))
    else 0

private def sscMaskVerifier (p : SSCDecisionInstance × List Bool) : Bool :=
  let M := p.1.N * p.1.N
  let aug := encodeAugMatrix (sscMaskedMat p.1 p.2) (sscMaskedRhs p.1)
  decide (p.2.length = M) && decide (bitsCountTrue p.2 ≤ p.1.budget) &&
    ((List.range p.1.N).all fun j ↦ !p.2.getD (j * p.1.N + j) false) &&
    ratLinearSystemFeasible (p.1.d * p.1.N + M) M aug

private lemma computableInPolyTime_sscMaskVerifier :
    ComputableInPolyTime (encodeProdList encSSCDecision (id : List Bool → List Bool))
      encodeBool sscMaskVerifier := by
  let E := encodeProdList encSSCDecision (id : List Bool → List Bool)
  let EK := encodeProdList E unaryUnit
  have hx : ComputableInPolyTime E encSSCDecision Prod.fst := pfst
  have hmask : ComputableInPolyTime E (id : List Bool → List Bool) Prod.snd := psnd
  have hraw := hx.comp computableInPolyTime_toSSCRaw
  have hd : ComputableInPolyTime E unaryUnit (fun p ↦ p.1.d) := hraw.comp pfst
  have hN : ComputableInPolyTime E unaryUnit (fun p ↦ p.1.N) := hraw.comp (psnd.comp pfst)
  have hLrect : ComputableInPolyTime E encodeBinaryNatList
      (fun p ↦ encodeRectRat p.1.d p.1.N p.1.data) := hraw.comp (psnd.comp (psnd.comp pfst))
  have hbud : ComputableInPolyTime E encodeBinaryNat (fun p ↦ p.1.budget) :=
    hraw.comp (psnd.comp (psnd.comp (psnd.comp psnd)))
  have hDN := pmul hd hN
  have hM := pmul hN hN
  have hRows := padd hDN hM
  have htot := pmul hRows (padd hM (pconst 1))
  have hpK : ComputableInPolyTime EK E Prod.fst := pfst
  have hiK : ComputableInPolyTime EK unaryUnit Prod.snd := psnd
  have hxK := hpK.comp hx
  have hmaskK := hpK.comp hmask
  have hNK := hpK.comp hN
  have hDNK := hpK.comp hDN
  have hMK := hpK.comp hM
  have hLrectK := hpK.comp hLrect
  have hM1K := padd hMK (pconst 1)
  have hrowK := pdiv hiK hM1K
  have hcolK := pmod hiK hM1K
  have hrK := pdiv hrowK hNK
  have hjK := pmod hrowK hNK
  have hlK := pdiv hcolK hNK
  have hj'K := pmod hcolK hNK
  have hD := (hxK.prodMk hrK).comp computableInPolyTime_sscRowDenom
  have hmatIdx := pmul (pconst 2) (padd (pmul hrK hNK) hlK)
  have hrhsIdx := pmul (pconst 2) (padd (pmul hrK hNK) hjK)
  have hscale {f : (SSCDecisionInstance × List Bool) × ℕ → ℕ}
      (hidx : ComputableInPolyTime EK unaryUnit f) :=
    ((((hLrectK.prodMk hidx).comp computableInPolyTime_getD_binNatList).comp
        computableInPolyTime_natCodeToInt).prodMk
      (((hD.prodMk (SparseLinearSystem.computableInPolyTime_getD_default1 hLrectK
          (padd hidx (pconst 1)))).comp computableInPolyTime_div_nat_binary).comp
        computableInPolyTime_natCast_int)).comp
      computableInPolyTime_mul_int |>.comp computableInPolyTime_intToNatCode
  have htopEntry := ComputableInPolyTime.ite (plt hcolK hMK)
    (ComputableInPolyTime.ite (peq hj'K hjK) (hscale hmatIdx) (pconst (intToNatCode 0)))
    (hscale hrhsIdx)
  have hsubR := psub hrowK hDNK
  have hbotEntry : ComputableInPolyTime EK encodeBinaryNat _ := ComputableInPolyTime.ite
    (((plt hcolK hMK).and (pget_d hmaskK hsubR).not).and (peq hcolK hsubR))
    (pconst (intToNatCode 1)) (pconst (intToNatCode 0))
  have hentry := ComputableInPolyTime.ite (plt hrowK hDNK) htopEntry hbotEntry
  have haug : ComputableInPolyTime E encodeBinaryNatList
      (fun p ↦ encodeAugMatrix (sscMaskedMat p.1 p.2) (sscMaskedRhs p.1)) := by
    refine (computableInPolyTime_build_binNatList htot hentry).of_eq fun p ↦ ?_
    refine List.ext_getElem (by rw [length_encodeAugMatrix, List.length_map, List.length_range])
      fun k hk₁ hk₂ ↦ ?_
    simp only [List.length_map, List.length_range] at hk₁
    have hdiv : k / (p.1.N * p.1.N + 1) < p.1.d * p.1.N + p.1.N * p.1.N :=
      Nat.div_lt_of_lt_mul (by rwa [mul_comm])
    have hmod : k % (p.1.N * p.1.N + 1) < p.1.N * p.1.N + 1 := Nat.mod_lt _ (Nat.succ_pos _)
    have hidx : k = (k / (p.1.N * p.1.N + 1)) * (p.1.N * p.1.N + 1) + k % (p.1.N * p.1.N + 1) := by
      have := Nat.div_add_mod k (p.1.N * p.1.N + 1); linarith
    have hget : (encodeAugMatrix (sscMaskedMat p.1 p.2) (sscMaskedRhs p.1))[k]'hk₂ =
        (encodeAugMatrix (sscMaskedMat p.1 p.2) (sscMaskedRhs p.1)).getD
          ((k / (p.1.N * p.1.N + 1)) * (p.1.N * p.1.N + 1) + k % (p.1.N * p.1.N + 1)) 0 := by
      rw [← hidx, List.getD_eq_getElem _ _ hk₂]
    rw [hget, List.getElem_map, List.getElem_range,
      encodeAugMatrix_getD (sscMaskedMat p.1 p.2) (sscMaskedRhs p.1)
        ⟨k / (p.1.N * p.1.N + 1), hdiv⟩ ⟨k % (p.1.N * p.1.N + 1), hmod⟩]
    simp only [Function.comp_apply]
    by_cases hr_lt : k / (p.1.N * p.1.N + 1) < p.1.d * p.1.N
    · have hNpos : 0 < p.1.N := by
        by_contra h0; have : p.1.N = 0 := by omega
        rw [this, mul_zero] at hr_lt; omega
      have hr_d : (k / (p.1.N * p.1.N + 1)) / p.1.N < p.1.d :=
        Nat.div_lt_of_lt_mul (by rw [mul_comm p.1.N p.1.d]; exact hr_lt)
      have hj_N : (k / (p.1.N * p.1.N + 1)) % p.1.N < p.1.N := Nat.mod_lt _ hNpos
      simp only [hr_lt, decide_true, ↓reduceIte]
      by_cases hc_lt : k % (p.1.N * p.1.N + 1) < p.1.N * p.1.N
      · have hne : (⟨k % (p.1.N * p.1.N + 1), hmod⟩ : Fin (p.1.N * p.1.N + 1)) =
            (⟨k % (p.1.N * p.1.N + 1), hc_lt⟩ : Fin (p.1.N * p.1.N)).castSucc := rfl
        rw [hne, PaperLib.Matrix.augMatrix_castSucc]
        have hl_N : (k % (p.1.N * p.1.N + 1)) / p.1.N < p.1.N :=
          Nat.div_lt_of_lt_mul hc_lt
        obtain ⟨hnum, hden⟩ := SparseLinearSystem.getD_encodeRectRat p.1.data hr_d hl_N
        simp only [hc_lt, decide_true, ↓reduceIte, sscMaskedMat, Matrix.of_apply, hr_lt]
        by_cases hmodEq : (k % (p.1.N * p.1.N + 1)) % p.1.N =
            (k / (p.1.N * p.1.N + 1)) % p.1.N
        · simp only [hmodEq, decide_true, ↓reduceIte, scaleRatEntry, hnum, hden,
            natCodeToInt_intToNatCode]
        · simp [hmodEq]
      · have heq : (⟨k % (p.1.N * p.1.N + 1), hmod⟩ : Fin (p.1.N * p.1.N + 1)) =
            Fin.last (p.1.N * p.1.N) := by ext; simp; omega
        rw [heq, PaperLib.Matrix.augMatrix_last]
        obtain ⟨hnum, hden⟩ := SparseLinearSystem.getD_encodeRectRat p.1.data hr_d hj_N
        simp only [hc_lt, decide_false, Bool.false_eq_true, ↓reduceIte, sscMaskedRhs, hr_lt,
          scaleRatEntry, hnum, hden, natCodeToInt_intToNatCode]
    · simp only [hr_lt, decide_false, Bool.false_eq_true, ↓reduceIte]
      by_cases hc_lt : k % (p.1.N * p.1.N + 1) < p.1.N * p.1.N
      · have hne : (⟨k % (p.1.N * p.1.N + 1), hmod⟩ : Fin (p.1.N * p.1.N + 1)) =
            (⟨k % (p.1.N * p.1.N + 1), hc_lt⟩ : Fin (p.1.N * p.1.N)).castSucc := rfl
        rw [hne, PaperLib.Matrix.augMatrix_castSucc]
        simp only [hc_lt, decide_true, Bool.true_and, sscMaskedMat, Matrix.of_apply, hr_lt,
          ↓reduceIte]
        split_ifs <;> simp
      · have heq : (⟨k % (p.1.N * p.1.N + 1), hmod⟩ : Fin (p.1.N * p.1.N + 1)) =
            Fin.last (p.1.N * p.1.N) := by ext; simp; omega
        rw [heq, PaperLib.Matrix.augMatrix_last]; simp [hc_lt, sscMaskedRhs, hr_lt]
  have hfeas := ((hRows.prodMk hM).prodMk haug).comp
    SparseLinearSystem.computableInPolyTime_ratLinearSystemFeasible
  have hcntLe := (((hmask.comp computableInPolyTime_bitsCountTrue).comp
    computableInPolyTime_unary_to_binary).prodMk hbud).comp computableInPolyTime_le_nat_binary
  have hdiag : ComputableInPolyTime E encodeBool
      (fun p : SSCDecisionInstance × List Bool ↦
        (List.range p.1.N).all fun j ↦ !p.2.getD (j * p.1.N + j) false) :=
    hN.forall_lt ((pget_d (pfst.comp hmask) (padd (pmul psnd (pfst.comp hN)) psnd)).not)
  exact (((peq (plen hmask) hM).and hcntLe).and hdiag).and hfeas

/-- `SSCDecision` belongs to `Computability.InNP encSSCDecision`. -/
theorem mem_NP : InNP encSSCDecision SSCDecision := by
  refine inNP_iff.mpr ⟨Polynomial.X * Polynomial.X, sscMaskVerifier,
    computableInPolyTime_sscMaskVerifier, fun x ↦ ?_⟩
  let M := x.N * x.N
  let pairEquiv : Fin x.N × Fin x.N ≃ Fin M :=
    { toFun := fun p ↦ ⟨p.1.val * x.N + p.2.val, by dsimp [M]; nlinarith [p.1.isLt, p.2.isLt]⟩
      invFun := fun idx ↦
        have hNpos : 0 < x.N := by
          by_contra h0; have hx0 : x.N = 0 := by omega
          have hM0 : M = 0 := by dsimp [M]; rw [hx0]
          exact Fin.elim0 (hM0 ▸ idx)
        (⟨idx.val / x.N, (Nat.div_lt_iff_lt_mul hNpos).mpr idx.isLt⟩,
         ⟨idx.val % x.N, Nat.mod_lt _ hNpos⟩)
      left_inv := fun ⟨l, j⟩ ↦ by
        have hNpos : 0 < x.N := Nat.pos_of_ne_zero fun h ↦ Fin.elim0 (h ▸ l)
        ext
        · dsimp only
          rw [Nat.mul_comm l.val x.N, Nat.mul_add_div hNpos, Nat.div_eq_of_lt j.isLt, Nat.add_zero]
        · dsimp only; rw [Nat.mul_add_mod', Nat.mod_eq_of_lt j.isLt]
      right_inv := fun idx ↦ by
        ext; dsimp only; rw [Nat.mul_comm (idx.val / x.N) x.N]; exact Nat.div_add_mod idx.val x.N }
  simp only [SSCDecision, Set.mem_ofPred_eq, sscMaskVerifier, Bool.and_eq_true,
    decide_eq_true_eq, List.all_eq_true, List.mem_range, Bool.not_eq_true',
    ratLinearSystemFeasible_eq_true_iff, Polynomial.eval_mul, Polynomial.eval_X]
  constructor
  · rintro ⟨Z, hXZ, hdiag, hcard⟩
    let mask : List Bool := List.ofFn fun idx : Fin M ↦
      decide (Z (pairEquiv.symm idx).1 (pairEquiv.symm idx).2 ≠ 0)
    have hmlen : mask.length = M := List.length_ofFn
    have hNle := (length_encSSC_ge_components x).2.1
    refine ⟨mask, hmlen.le.trans (Nat.mul_le_mul hNle hNle), ⟨⟨hmlen, ?_⟩, ?_⟩,
      fun idx ↦ Z (pairEquiv.symm idx).1 (pairEquiv.symm idx).2, fun row ↦ ?_⟩
    · rw [bitsCountTrue_eq_card_filter_fin hmlen]
      have hfilt : (univ.filter fun idx : Fin M ↦ mask.getD idx.val false = true) =
          (univ.filter fun idx : Fin M ↦ Z (pairEquiv.symm idx).1 (pairEquiv.symm idx).2 ≠ 0) := by
        ext idx; simp [mask, List.getD_eq_getElem?_getD]
      rw [hfilt]
      have hbij : (univ.filter fun idx : Fin M ↦
          Z (pairEquiv.symm idx).1 (pairEquiv.symm idx).2 ≠ 0).card =
          ((univ : Finset (Fin x.N × Fin x.N)).filter fun p ↦ Z p.1 p.2 ≠ 0).card :=
        Finset.card_bij (fun idx _ ↦ pairEquiv.symm idx)
          (fun idx hidx ↦ mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hidx).2⟩)
          (fun _ _ _ _ h ↦ pairEquiv.symm.injective h)
          (fun p hp ↦ ⟨pairEquiv p, mem_filter.mpr ⟨mem_univ _, by
            rw [pairEquiv.symm_apply_apply]; exact (mem_filter.mp hp).2⟩,
            pairEquiv.symm_apply_apply p⟩)
      rw [hbij]; exact hcard
    · intro j hj
      let jFin : Fin x.N := ⟨j, hj⟩
      have hlt : j * x.N + j < M := (pairEquiv (jFin, jFin)).isLt
      have hget : mask.getD (j * x.N + j) false =
          decide (Z (pairEquiv.symm ⟨j * x.N + j, hlt⟩).1
            (pairEquiv.symm ⟨j * x.N + j, hlt⟩).2 ≠ 0) := by
        simp [mask, List.getD_eq_getElem?_getD, hlt]
      have hsymm : pairEquiv.symm ⟨j * x.N + j, hlt⟩ = (jFin, jFin) :=
        pairEquiv.symm_apply_apply (jFin, jFin)
      rw [hget, hsymm, hdiag jFin]; simp
    · by_cases hr_lt : row.val < x.d * x.N
      · have hNpos : 0 < x.N := by
          by_contra h0; have hN0 : x.N = 0 := by omega
          have hmul0 : x.d * x.N = 0 := by rw [hN0, mul_zero]
          omega
        have hr_d : row.val / x.N < x.d :=
          Nat.div_lt_of_lt_mul (by rw [mul_comm x.N x.d]; exact hr_lt)
        have hj_N : row.val % x.N < x.N := Nat.mod_lt _ hNpos
        simp only [sscMaskedMat, sscMaskedRhs, Matrix.of_apply, hr_lt, ↓reduceIte]
        rw [← Fintype.sum_equiv pairEquiv
          (fun p : Fin x.N × Fin x.N ↦
            if p.2.val = row.val % x.N then
              (sscRowDenom x (row.val / x.N) : ℚ) *
                (matEntry x.data (row.val / x.N) p.1.val * Z p.1 p.2)
            else 0)
          _ (fun ⟨l, j'⟩ ↦ by
            have hmod : (pairEquiv (l, j')).val % x.N = j'.val := by
              change (l.val * x.N + j'.val) % x.N = j'.val
              rw [Nat.mul_add_mod', Nat.mod_eq_of_lt j'.isLt]
            have hdiv : (pairEquiv (l, j')).val / x.N = l.val := by
              change (l.val * x.N + j'.val) / x.N = l.val
              rw [Nat.mul_comm l.val x.N, Nat.mul_add_div hNpos, Nat.div_eq_of_lt j'.isLt,
                Nat.add_zero]
            rw [pairEquiv.symm_apply_apply, hmod, hdiv]
            by_cases heq : j'.val = row.val % x.N
            · simp only [heq, ↓reduceIte]
              rw [cast_scaleRatEntry (dvd_sscRowDenom x hr_d l.isLt), mul_assoc]
            · simp [heq])]
        rw [Fintype.sum_prod_type]
        let jFin : Fin x.N := ⟨row.val % x.N, hj_N⟩
        have hinner : ∀ l : Fin x.N,
            ∑ j' : Fin x.N, (if j'.val = row.val % x.N then
              (sscRowDenom x (row.val / x.N) : ℚ) *
                (matEntry x.data (row.val / x.N) l.val * Z l j') else 0) =
            (sscRowDenom x (row.val / x.N) : ℚ) *
              (matEntry x.data (row.val / x.N) l.val * Z l jFin) := fun l ↦ by
          have heq_ite : ∀ j' : Fin x.N,
              (if j'.val = row.val % x.N then
                (sscRowDenom x (row.val / x.N) : ℚ) *
                  (matEntry x.data (row.val / x.N) l.val * Z l j') else 0) =
              (if j' = jFin then (sscRowDenom x (row.val / x.N) : ℚ) *
                  (matEntry x.data (row.val / x.N) l.val * Z l jFin) else 0) := fun j' ↦ by
            by_cases hjj : j' = jFin
            · subst hjj; simp [jFin]
            · have hne : j'.val ≠ row.val % x.N := fun h ↦ hjj (Fin.ext h)
              simp [hjj, hne]
          rw [sum_congr rfl fun j' _ ↦ heq_ite j']; simp
        rw [sum_congr rfl fun l _ ↦ hinner l, ← mul_sum, hXZ ⟨row.val / x.N, hr_d⟩ jFin,
          cast_scaleRatEntry (dvd_sscRowDenom x hr_d hj_N)]
      · simp only [sscMaskedMat, sscMaskedRhs, Matrix.of_apply, hr_lt, ↓reduceIte, Int.cast_zero]
        refine Finset.sum_eq_zero fun idx _ ↦ ?_
        by_cases heq : idx.val = row.val - x.d * x.N
        · have hmget : mask.getD (row.val - x.d * x.N) false =
              decide (Z (pairEquiv.symm idx).1 (pairEquiv.symm idx).2 ≠ 0) := by
            rw [← heq]; simp [mask, List.getD_eq_getElem?_getD, show idx.val < M from idx.isLt]
          rw [hmget]
          by_cases hznz : Z (pairEquiv.symm idx).1 (pairEquiv.symm idx).2 = 0 <;>
            simp [hznz, heq, ne_eq]
        · simp [heq]
  · rintro ⟨mask, -, ⟨⟨hmlen, hbudget⟩, hdiag_m⟩, z, hz⟩
    let Z : Fin x.N → Fin x.N → ℚ := fun l j ↦ z (pairEquiv (l, j))
    have hzero_of_false : ∀ idx : Fin M, mask.getD idx.val false = false → z idx = 0 := by
      intro idx hmf
      have hrow := hz ⟨x.d * x.N + idx.val, Nat.add_lt_add_left idx.isLt (x.d * x.N)⟩
      have hnot : ¬ x.d * x.N + idx.val < x.d * x.N := by omega
      have hsub : x.d * x.N + idx.val - x.d * x.N = idx.val := Nat.add_sub_cancel_left _ _
      simp only [sscMaskedMat, sscMaskedRhs, Matrix.of_apply, hnot, ↓reduceIte, hsub, hmf,
        Bool.not_false, Bool.true_and, Int.cast_zero] at hrow
      have hterm : ∀ idx' : Fin M,
          ((if decide (idx'.val = idx.val) then (1 : ℤ) else 0 : ℤ) : ℚ) * z idx' =
            if idx' = idx then z idx else 0 := fun idx' ↦ by
        by_cases heq : idx' = idx
        · subst heq; simp
        · have hne : idx'.val ≠ idx.val := fun h ↦ heq (Fin.ext h)
          simp [heq, hne]
      rw [sum_congr rfl fun idx' _ ↦ hterm idx'] at hrow
      simpa only [sum_ite_eq', mem_univ, ↓reduceIte] using hrow
    refine ⟨Z, fun r j ↦ ?_, fun j ↦ ?_, ?_⟩
    · have hNpos : 0 < x.N := Nat.pos_of_ne_zero fun h ↦ Fin.elim0 (h ▸ j)
      have hrow_lt : r.val * x.N + j.val < x.d * x.N := by
        have h1 : r.val * x.N + x.N = (r.val + 1) * x.N := by ring
        have h2 : (r.val + 1) * x.N ≤ x.d * x.N := Nat.mul_le_mul_right x.N r.isLt
        omega
      have hrow := hz ⟨r.val * x.N + j.val, lt_of_lt_of_le hrow_lt (Nat.le_add_right _ _)⟩
      have hdiv_r : (r.val * x.N + j.val) / x.N = r.val := by
        rw [Nat.mul_comm r.val x.N, Nat.mul_add_div hNpos, Nat.div_eq_of_lt j.isLt, Nat.add_zero]
      have hmod_r : (r.val * x.N + j.val) % x.N = j.val := by
        rw [Nat.mul_add_mod', Nat.mod_eq_of_lt j.isLt]
      simp only [sscMaskedMat, sscMaskedRhs, Matrix.of_apply, hrow_lt, ↓reduceIte, hdiv_r,
        hmod_r] at hrow
      have hD_pos : (0 : ℚ) < (sscRowDenom x r.val : ℚ) :=
        Nat.cast_pos.mpr (sscRowDenom_pos x r.isLt)
      rw [← Fintype.sum_equiv pairEquiv
        (fun p : Fin x.N × Fin x.N ↦
          if p.2 = j then (sscRowDenom x r.val : ℚ) * (matEntry x.data r.val p.1.val * Z p.1 p.2)
          else 0)
        _ (fun ⟨l, j'⟩ ↦ by
          have hmod : (pairEquiv (l, j')).val % x.N = j'.val := by
            change (l.val * x.N + j'.val) % x.N = j'.val
            rw [Nat.mul_add_mod', Nat.mod_eq_of_lt j'.isLt]
          have hdiv : (pairEquiv (l, j')).val / x.N = l.val := by
            change (l.val * x.N + j'.val) / x.N = l.val
            rw [Nat.mul_comm l.val x.N, Nat.mul_add_div hNpos, Nat.div_eq_of_lt j'.isLt,
              Nat.add_zero]
          rw [hmod, hdiv]
          by_cases hjj : j' = j
          · subst hjj; simp only [↓reduceIte]
            rw [cast_scaleRatEntry (dvd_sscRowDenom x r.isLt l.isLt), mul_assoc]
          · have hne : j'.val ≠ j.val := fun h ↦ hjj (Fin.ext h)
            simp [hjj, hne])] at hrow
      rw [Fintype.sum_prod_type] at hrow
      have hsimp : ∑ l : Fin x.N, ∑ j' : Fin x.N,
          (if j' = j then (sscRowDenom x r.val : ℚ) * (matEntry x.data r.val l.val * Z l j')
            else 0) =
          (sscRowDenom x r.val : ℚ) * ∑ l : Fin x.N, matEntry x.data r.val l.val * Z l j := by
        rw [mul_sum]; refine sum_congr rfl fun l _ ↦ by simp
      rw [hsimp, cast_scaleRatEntry (dvd_sscRowDenom x r.isLt j.isLt)] at hrow
      exact mul_left_cancel₀ hD_pos.ne' hrow
    · exact hzero_of_false (pairEquiv (j, j)) (hdiag_m j.val j.isLt)
    · have hcnt_M : bitsCountTrue mask =
          (univ.filter fun idx : Fin M ↦ mask.getD idx.val false = true).card :=
        bitsCountTrue_eq_card_filter_fin hmlen
      have hinj :
          ((univ : Finset (Fin x.N × Fin x.N)).filter fun p ↦ Z p.1 p.2 ≠ 0).card =
            ((univ : Finset (Fin M)).filter fun idx ↦ z idx ≠ 0).card :=
        Finset.card_bij (fun p _ ↦ pairEquiv p)
          (fun p hp ↦ mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hp).2⟩)
          (fun _ _ _ _ h ↦ pairEquiv.injective h)
          (fun idx hidx ↦ ⟨pairEquiv.symm idx,
            mem_filter.mpr ⟨mem_univ _, by
              dsimp [Z]; rw [pairEquiv.apply_symm_apply]; exact (mem_filter.mp hidx).2⟩,
            pairEquiv.apply_symm_apply idx⟩)
      have hsub : ((univ : Finset (Fin M)).filter fun idx ↦ z idx ≠ 0).card ≤
          (univ.filter fun idx : Fin M ↦ mask.getD idx.val false = true).card := by
        refine card_le_card fun idx hidx ↦ ?_
        rw [mem_filter] at hidx ⊢
        refine ⟨mem_univ _, ?_⟩
        cases hmb : mask.getD idx.val false
        · exact (hidx.2 (hzero_of_false idx hmb)).elim
        · rfl
      exact hinj.le.trans (hsub.trans (hcnt_M.symm ▸ hbudget))

/-! #### Reduction from `SparseLinearSystem` to `SSCDecision` -/

/-- Indices `j < n` of nonzero columns of `mat` across rows `0 .. m - 1`. -/
def nonzeroCols (x : SparseLinearSystemInstance) : List ℕ :=
  ((List.range x.n).map fun j ↦
    if (List.range x.m).any (fun i ↦ !decide (matEntry x.mat i j = 0)) then [j] else []).flatten

private lemma mem_nonzeroCols_iff (x : SparseLinearSystemInstance) (j : ℕ) :
    j ∈ nonzeroCols x ↔ j < x.n ∧ ∃ i < x.m, matEntry x.mat i j ≠ 0 := by
  simp only [nonzeroCols, List.mem_flatten, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨l, ⟨j', hj', hEq⟩, hjl⟩
    by_cases hany : (List.range x.m).any (fun i ↦ !decide (matEntry x.mat i j' = 0)) = true
    · simp only [hany, ↓reduceIte] at hEq
      rw [← hEq, List.mem_singleton] at hjl
      subst hjl
      simp only [List.any_eq_true, List.mem_range, Bool.not_eq_true',
        decide_eq_false_iff_not] at hany
      exact ⟨hj', hany⟩
    · simp only [hany, Bool.false_eq_true, ↓reduceIte] at hEq
      rw [← hEq] at hjl
      nomatch hjl
  · rintro ⟨hj, i, hi, hnz⟩
    have hany : (List.range x.m).any (fun i' ↦ !decide (matEntry x.mat i' j = 0)) = true := by
      simp only [List.any_eq_true, List.mem_range, Bool.not_eq_true', decide_eq_false_iff_not]
      exact ⟨i, hi, hnz⟩
    exact ⟨[j], ⟨j, hj, by simp [hany]⟩, List.mem_singleton_self j⟩

private lemma nodup_nonzeroCols (x : SparseLinearSystemInstance) : (nonzeroCols x).Nodup := by
  have hsub : (nonzeroCols x).Sublist (List.range x.n) := by
    unfold nonzeroCols
    have hrec : ∀ (l : List ℕ) (p : ℕ → Bool),
        ((l.map fun j ↦ if p j then [j] else []).flatten).Sublist l := by
      intro l p
      induction l with
      | nil => simp
      | cons a as ih =>
        simp only [List.map_cons, List.flatten_cons]
        cases p a <;> simp [ih, List.Sublist.cons]
    exact hrec (List.range x.n) _
  exact hsub.nodup List.nodup_range

private lemma intToNatCode_eq_zero_iff (z : ℤ) : intToNatCode z = 0 ↔ z = 0 :=
  ⟨fun h ↦ by simpa using congrArg natCodeToInt h, fun h ↦ by simp [h]⟩

private lemma rat_eq_zero_iff_code (q : ℚ) : q = 0 ↔ intToNatCode q.num = 0 := by
  rw [intToNatCode_eq_zero_iff, Rat.num_eq_zero]

private theorem computableInPolyTime_nonzeroCols :
    ComputableInPolyTime encSparseLinearSystem encodeBinaryNatList nonzeroCols := by
  let E := encSparseLinearSystem
  let EJ := encodeProdList E unaryUnit
  have hraw : ComputableInPolyTime E encSparseProd toSparseRaw :=
    SparseLinearSystem.computableInPolyTime_toSparseRaw
  have hm : ComputableInPolyTime E unaryUnit (fun x ↦ x.m) := hraw.comp pfst
  have hn : ComputableInPolyTime E unaryUnit (fun x ↦ x.n) := hraw.comp (psnd.comp pfst)
  have hLrect : ComputableInPolyTime E encodeBinaryNatList
      (fun x ↦ encodeRectRat x.m x.n x.mat) := hraw.comp (psnd.comp (psnd.comp pfst))
  have hmJ : ComputableInPolyTime EJ unaryUnit (fun q ↦ q.1.m) := pfst.comp hm
  have hallZero : ComputableInPolyTime EJ encodeBool
      (fun q : SparseLinearSystemInstance × ℕ ↦
        (List.range q.1.m).all fun i ↦
          decide ((encodeRectRat q.1.m q.1.n q.1.mat).getD (2 * (i * q.1.n + q.2)) 0 = 0)) := by
    have hidx := pmul (pconst 2) (padd (pmul psnd ((pfst.comp pfst).comp hn)) (pfst.comp psnd))
    have hval := (((pfst.comp pfst).comp hLrect).prodMk hidx).comp
      computableInPolyTime_getD_binNatList
    exact (hmJ.forall_lt ((hval.prodMk (pconst 0)).comp computableInPolyTime_eq_binNat)).of_eq
      fun _ ↦ rfl
  have hstep : ComputableInPolyTime EJ encodeBinaryNatList
      (fun q : SparseLinearSystemInstance × ℕ ↦
        if !((List.range q.1.m).all fun i ↦
            decide ((encodeRectRat q.1.m q.1.n q.1.mat).getD (2 * (i * q.1.n + q.2)) 0 = 0))
        then [q.2] else []) :=
    ComputableInPolyTime.ite hallZero.not
      ((psnd.comp computableInPolyTime_unary_to_binary).comp
        computableInPolyTime_singleton_binNatList)
      (pconst [])
  refine (computableInPolyTime_build_flatMap_binNatList hn hstep).of_eq fun x ↦ ?_
  unfold nonzeroCols
  rw [← List.flatMap_def]
  refine List.flatMap_congr fun j hj ↦ ?_
  have hj_lt : j < x.n := List.mem_range.mp hj
  have hpred :
      (!((List.range x.m).all fun i ↦
          decide ((encodeRectRat x.m x.n x.mat).getD (2 * (i * x.n + j)) 0 = 0))) =
      ((List.range x.m).any fun i ↦ !decide (matEntry x.mat i j = 0)) := by
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.not_eq_true', List.all_eq_false, List.any_eq_true, List.mem_range,
      decide_eq_false_iff_not, decide_eq_true_eq]
    refine exists_congr fun i ↦ and_congr_right fun hi ↦ ?_
    rw [(SparseLinearSystem.getD_encodeRectRat x.mat hi hj_lt).1, ← rat_eq_zero_iff_code]
  rw [hpred]

/-- Fixed accepted `SSCDecision` instance (`0 × 0`). -/
def yesInstance : SSCDecisionInstance := ⟨0, 0, [], 0⟩

private theorem yesInstance_mem : yesInstance ∈ SSCDecision :=
  ⟨fun i ↦ Fin.elim0 i, fun r ↦ Fin.elim0 r, fun j ↦ Fin.elim0 j,
    le_trans (card_le_univ _) (by decide)⟩

/-- Polynomial-time reduction from `SparseLinearSystem` to `SSCDecision` via `[A' | A' | b]`. -/
def fromSparseLinearSystem (x : SparseLinearSystemInstance) : SSCDecisionInstance :=
  if (List.range x.m).all (fun i ↦ decide (vecEntry x.rhs i = 0)) then yesInstance
  else
    let cols := nonzeroCols x
    let n' := cols.length
    let N := 2 * n' + 1
    let data := (List.range x.m).map fun i ↦
      (List.range N).map fun l ↦
        if decide (l < n') then matEntry x.mat i (cols.getD l 0)
        else if decide (l < 2 * n') then matEntry x.mat i (cols.getD (l - n') 0)
        else vecEntry x.rhs i
    ⟨x.m, N, data, 2 * n' + x.budget⟩

private lemma getD_nonzeroCols_lt (x : SparseLinearSystemInstance) {l : ℕ}
    (hl : l < (nonzeroCols x).length) : (nonzeroCols x).getD l 0 < x.n := by
  rw [List.getD_eq_getElem _ 0 hl]
  exact ((mem_nonzeroCols_iff x _).mp (List.getElem_mem hl)).1

theorem computableInPolyTime_fromSparseLinearSystem :
    ComputableInPolyTime encSparseLinearSystem encSSCDecision fromSparseLinearSystem := by
  let E := encSparseLinearSystem
  let EI := encodeProdList E unaryUnit
  have hraw : ComputableInPolyTime E encSparseProd toSparseRaw :=
    SparseLinearSystem.computableInPolyTime_toSparseRaw
  have hm : ComputableInPolyTime E unaryUnit (fun x ↦ x.m) := hraw.comp pfst
  have hn : ComputableInPolyTime E unaryUnit (fun x ↦ x.n) := hraw.comp (psnd.comp pfst)
  have hLrect : ComputableInPolyTime E encodeBinaryNatList
      (fun x ↦ encodeRectRat x.m x.n x.mat) := hraw.comp (psnd.comp (psnd.comp pfst))
  have hLrhs : ComputableInPolyTime E encodeBinaryNatList (fun x ↦ encodeRatList x.rhs) :=
    hraw.comp (psnd.comp (psnd.comp (psnd.comp (psnd.comp pfst))))
  have hbud : ComputableInPolyTime E encodeBinaryNat (fun x ↦ x.budget) :=
    hraw.comp (psnd.comp (psnd.comp (psnd.comp (psnd.comp psnd))))
  have hcols : ComputableInPolyTime E encodeBinaryNatList nonzeroCols :=
    computableInPolyTime_nonzeroCols
  have hn' : ComputableInPolyTime E unaryUnit (fun x ↦ (nonzeroCols x).length) :=
    hcols.comp computableInPolyTime_length_binNatList
  have h2n' := pmul (pconst 2) hn'
  have hN := padd h2n' (pconst 1)
  have hzeroRhs : ComputableInPolyTime E encodeBool
      (fun x ↦ (List.range x.m).all fun i ↦
        decide (SparseLinearSystem.rawVecNumCode (encodeRatList x.rhs) i = 0)) :=
    hm.forall_lt
      ((((pfst.comp hLrhs).prodMk psnd).comp SparseLinearSystem.computableInPolyTime_rawVecNum
        |>.prodMk (pconst 0)).comp computableInPolyTime_eq_binNat)
  have hxI : ComputableInPolyTime EI E Prod.fst := pfst
  have hkI : ComputableInPolyTime EI unaryUnit Prod.snd := psnd
  have hnI := hxI.comp hn
  have hLrectI := hxI.comp hLrect
  have hLrhsI := hxI.comp hLrhs
  have hcolsI := hxI.comp hcols
  have hn'I := hxI.comp hn'
  have h2n'I := hxI.comp h2n'
  have hNI := hxI.comp hN
  let mkEntry (hiF hlF : SparseLinearSystemInstance × ℕ → ℕ)
      (hparF : SparseLinearSystemInstance × ℕ → Bool)
      (hiC : ComputableInPolyTime EI unaryUnit hiF)
      (hlC : ComputableInPolyTime EI unaryUnit hlF)
      (hparC : ComputableInPolyTime EI encodeBool hparF) :=
    let hc1 := computableInPolyTime_clampBinToUnary hnI
      ((hcolsI.prodMk hlC).comp computableInPolyTime_getD_binNatList)
    let hc2 := computableInPolyTime_clampBinToUnary hnI
      ((hcolsI.prodMk (psub hlC hn'I)).comp computableInPolyTime_getD_binNatList)
    let hidx1 := pmul (pconst 2) (padd (pmul hiC hnI) hc1)
    let hidx2 := pmul (pconst 2) (padd (pmul hiC hnI) hc2)
    let hget1 := ComputableInPolyTime.ite hparC
      (SparseLinearSystem.computableInPolyTime_getD_default1 hLrectI (padd hidx1 (pconst 1)))
      ((hLrectI.prodMk hidx1).comp computableInPolyTime_getD_binNatList)
    let hget2 := ComputableInPolyTime.ite hparC
      (SparseLinearSystem.computableInPolyTime_getD_default1 hLrectI (padd hidx2 (pconst 1)))
      ((hLrectI.prodMk hidx2).comp computableInPolyTime_getD_binNatList)
    let hgetR := ComputableInPolyTime.ite hparC
      ((hLrhsI.prodMk hiC).comp SparseLinearSystem.computableInPolyTime_rawVecDen)
      ((hLrhsI.prodMk hiC).comp SparseLinearSystem.computableInPolyTime_rawVecNum)
    ComputableInPolyTime.ite (plt hlC hn'I) hget1
      (ComputableInPolyTime.ite (plt hlC h2n'I) hget2 hgetR)
  have hrectEntry := mkEntry (fun q ↦ (q.2 / 2) / (2 * (nonzeroCols q.1).length + 1))
    (fun q ↦ (q.2 / 2) % (2 * (nonzeroCols q.1).length + 1))
    (fun q ↦ decide (q.2 % 2 = 1))
    (pdiv (pdiv hkI (pconst 2)) hNI)
    (pmod (pdiv hkI (pconst 2)) hNI)
    (peq (pmod hkI (pconst 2)) (pconst 1))
  have hrectBuild := computableInPolyTime_build_binNatList (pmul (pconst 2) (pmul hm hN)) hrectEntry
  have hrowW := padd (pconst 1) (pmul (pconst 2) hN)
  have hrowWI := hxI.comp hrowW
  have hposI := pmod hkI hrowWI
  have hp1I := psub hposI (pconst 1)
  have hmatVal := mkEntry
    (fun q ↦ q.2 / (1 + 2 * (2 * (nonzeroCols q.1).length + 1)))
    (fun q ↦ (q.2 % (1 + 2 * (2 * (nonzeroCols q.1).length + 1)) - 1) / 2)
    (fun q ↦ decide ((q.2 % (1 + 2 * (2 * (nonzeroCols q.1).length + 1)) - 1) % 2 = 1))
    (pdiv hkI hrowWI)
    (pdiv hp1I (pconst 2))
    (peq (pmod hp1I (pconst 2)) (pconst 1))
  have hmatEntry := ComputableInPolyTime.ite (peq hposI (pconst 0))
    (hNI.comp computableInPolyTime_unary_to_binary) hmatVal
  have hmatBuild := computableInPolyTime_build_binNatList (pmul hm hrowW) hmatEntry
  have hnewBud := ((h2n'.comp computableInPolyTime_unary_to_binary).prodMk hbud).comp
    computableInPolyTime_add_binNat
  have hconsRaw := hm.prodMk (hN.prodMk (hrectBuild.prodMk (hmatBuild.prodMk hnewBud)))
  have hrawAll : ComputableInPolyTime E encSSCProd
      (fun x ↦ toSSCRaw (fromSparseLinearSystem x)) := by
    refine (ComputableInPolyTime.ite hzeroRhs (pconst (toSSCRaw yesInstance)) hconsRaw).of_eq
      fun x ↦ ?_
    have hzero_eq :
        ((List.range x.m).all fun i ↦
          decide (SparseLinearSystem.rawVecNumCode (encodeRatList x.rhs) i = 0)) =
        ((List.range x.m).all fun i ↦ decide (vecEntry x.rhs i = 0)) := by
      apply Bool.eq_iff_iff.mpr
      simp only [List.all_eq_true, List.mem_range, decide_eq_true_eq]
      refine forall₂_congr fun i _ ↦ ?_
      unfold SparseLinearSystem.rawVecNumCode
      rw [(SparseLinearSystem.vecEntry_from_encodeRatList x.rhs i).1, ← rat_eq_zero_iff_code]
    unfold fromSparseLinearSystem
    rw [hzero_eq]
    by_cases hz : (List.range x.m).all (fun i ↦ decide (vecEntry x.rhs i = 0)) = true
    · simp [hz]
    · simp only [hz, Bool.false_eq_true, ↓reduceIte, toSSCRaw]
      set cols := nonzeroCols x
      set n' := cols.length
      set N := 2 * n' + 1
      set data := (List.range x.m).map fun i ↦
        (List.range N).map fun l ↦
          if decide (l < n') then matEntry x.mat i (cols.getD l 0)
          else if decide (l < 2 * n') then matEntry x.mat i (cols.getD (l - n') 0)
          else vecEntry x.rhs i
      have hcell : ∀ (i l : ℕ) (par : Bool), i < x.m → l < N →
          (if decide (l < n') then
            if par then (encodeRectRat x.m x.n x.mat).getD
              (2 * (i * x.n + clampBinToUnary x.n (cols.getD l 0)) + 1) 1
            else (encodeRectRat x.m x.n x.mat).getD
              (2 * (i * x.n + clampBinToUnary x.n (cols.getD l 0))) 0
          else if decide (l < 2 * n') then
            if par then (encodeRectRat x.m x.n x.mat).getD
              (2 * (i * x.n + clampBinToUnary x.n (cols.getD (l - n') 0)) + 1) 1
            else (encodeRectRat x.m x.n x.mat).getD
              (2 * (i * x.n + clampBinToUnary x.n (cols.getD (l - n') 0))) 0
          else
            if par then SparseLinearSystem.rawVecDen (encodeRatList x.rhs) i
            else SparseLinearSystem.rawVecNumCode (encodeRatList x.rhs) i) =
          if par then (matEntry data i l).den else intToNatCode (matEntry data i l).num := by
        intro i l par hi hl
        rw [matEntry_map_range _ hi hl]
        by_cases h1 : l < n'
        · simp only [h1, decide_true, ↓reduceIte]
          have hc : cols.getD l 0 < x.n := getD_nonzeroCols_lt x h1
          rw [clampBinToUnary_eq_min, Nat.min_eq_left hc.le]
          obtain ⟨hnum, hden⟩ := SparseLinearSystem.getD_encodeRectRat x.mat hi hc
          cases par
          · simp only [Bool.false_eq_true, ↓reduceIte]; exact hnum
          · simp only [↓reduceIte]; exact hden
        · by_cases h2 : l < 2 * n'
          · simp only [h1, h2, decide_false, decide_true, Bool.false_eq_true, ↓reduceIte]
            have hsub : l - n' < n' := by omega
            have hc : cols.getD (l - n') 0 < x.n := getD_nonzeroCols_lt x hsub
            rw [clampBinToUnary_eq_min, Nat.min_eq_left hc.le]
            obtain ⟨hnum, hden⟩ := SparseLinearSystem.getD_encodeRectRat x.mat hi hc
            cases par
            · simp only [Bool.false_eq_true, ↓reduceIte]; exact hnum
            · simp only [↓reduceIte]; exact hden
          · simp only [h1, h2, decide_false, Bool.false_eq_true, ↓reduceIte]
            obtain ⟨hnum, hden⟩ := SparseLinearSystem.vecEntry_from_encodeRatList x.rhs i
            cases par
            · simp only [Bool.false_eq_true, ↓reduceIte, SparseLinearSystem.rawVecNumCode]
              exact hnum
            · simp only [↓reduceIte, SparseLinearSystem.rawVecDen]; exact hden
      have hrect_eq : ((List.range (2 * (x.m * N))).map fun k ↦
          let i := (k / 2) / N; let l := (k / 2) % N; let par := decide (k % 2 = 1)
          if decide (l < n') then
            if par then (encodeRectRat x.m x.n x.mat).getD
              (2 * (i * x.n + clampBinToUnary x.n (cols.getD l 0)) + 1) 1
            else (encodeRectRat x.m x.n x.mat).getD
              (2 * (i * x.n + clampBinToUnary x.n (cols.getD l 0))) 0
          else if decide (l < 2 * n') then
            if par then (encodeRectRat x.m x.n x.mat).getD
              (2 * (i * x.n + clampBinToUnary x.n (cols.getD (l - n') 0)) + 1) 1
            else (encodeRectRat x.m x.n x.mat).getD
              (2 * (i * x.n + clampBinToUnary x.n (cols.getD (l - n') 0))) 0
          else
            if par then SparseLinearSystem.rawVecDen (encodeRatList x.rhs) i
            else SparseLinearSystem.rawVecNumCode (encodeRatList x.rhs) i) =
          encodeRectRat x.m N data := by
        have hlenR : (encodeRectRat x.m N data).length = 2 * (x.m * N) := by
          simp [encodeRectRat, length_flatMap_const
            (f := fun idx : ℕ ↦
              let q := matEntry data (idx / N) (idx % N); [intToNatCode q.num, q.den])
            (m := 2) (fun _ ↦ rfl), mul_comm]
        refine List.ext_getElem (by rw [hlenR, List.length_map, List.length_range])
          fun k hk₁ hk₂ ↦ ?_
        simp only [List.length_map, List.length_range] at hk₁
        have hNpos : 0 < N := by omega
        have hidx_lt : k / 2 < x.m * N := by omega
        have hi : (k / 2) / N < x.m := Nat.div_lt_of_lt_mul (by rwa [mul_comm])
        have hl : (k / 2) % N < N := Nat.mod_lt _ hNpos
        rw [List.getElem_map, List.getElem_range]
        have hc := hcell ((k / 2) / N) ((k / 2) % N) (decide (k % 2 = 1)) hi hl
        dsimp only at hc ⊢; rw [hc]
        have hget : (encodeRectRat x.m N data)[k]'hk₂ = (encodeRectRat x.m N data).getD k 0 :=
          (List.getD_eq_getElem _ 0 hk₂).symm
        rw [hget]
        have hk_eq : k = (k / 2) * 2 + k % 2 := by have := Nat.div_add_mod k 2; omega
        have h0 := getD_flatMap_const
          (f := fun idx : ℕ ↦
            let q := matEntry data (idx / N) (idx % N); [intToNatCode q.num, q.den])
          (m := 2) (fun _ ↦ rfl) (List.range (x.m * N)) 0 (k := k / 2) (j := k % 2)
          (by simp [hidx_lt]) (Nat.mod_lt k (by omega))
        rw [← hk_eq, List.getElem_range] at h0
        change _ = (encodeRectRat x.m N data).getD k 0
        rw [encodeRectRat, h0]
        rcases Nat.mod_two_eq_zero_or_one k with hpar | hpar <;> simp [hpar]
      have hmat_eq : ((List.range (x.m * (1 + 2 * N))).map fun k ↦
          if decide (k % (1 + 2 * N) = 0) then N
          else
            let i := k / (1 + 2 * N); let l := (k % (1 + 2 * N) - 1) / 2
            let par := decide ((k % (1 + 2 * N) - 1) % 2 = 1)
            if decide (l < n') then
              if par then (encodeRectRat x.m x.n x.mat).getD
                (2 * (i * x.n + clampBinToUnary x.n (cols.getD l 0)) + 1) 1
              else (encodeRectRat x.m x.n x.mat).getD
                (2 * (i * x.n + clampBinToUnary x.n (cols.getD l 0))) 0
            else if decide (l < 2 * n') then
              if par then (encodeRectRat x.m x.n x.mat).getD
                (2 * (i * x.n + clampBinToUnary x.n (cols.getD (l - n') 0)) + 1) 1
              else (encodeRectRat x.m x.n x.mat).getD
                (2 * (i * x.n + clampBinToUnary x.n (cols.getD (l - n') 0))) 0
            else
              if par then SparseLinearSystem.rawVecDen (encodeRatList x.rhs) i
              else SparseLinearSystem.rawVecNumCode (encodeRatList x.rhs) i) =
          encodeRatMat data := by
        let rowOf (i : ℕ) : List ℚ := (List.range N).map fun l ↦
          if decide (l < n') then matEntry x.mat i (cols.getD l 0)
          else if decide (l < 2 * n') then matEntry x.mat i (cols.getD (l - n') 0)
          else vecEntry x.rhs i
        have hmat_flat : encodeRatMat data =
            (List.range x.m).flatMap fun i ↦ (rowOf i).length :: encodeRatList (rowOf i) := by
          simp [encodeRatMat, data, List.flatMap_map, rowOf]
        have hrow_len : ∀ i : ℕ, ((rowOf i).length :: encodeRatList (rowOf i)).length = 1 + 2 * N :=
          fun i ↦ by simp [rowOf, length_encodeRatList]; omega
        have hlenM : (encodeRatMat data).length = x.m * (1 + 2 * N) := by
          rw [hmat_flat, length_flatMap_const (m := 1 + 2 * N) hrow_len, List.length_range]
        refine List.ext_getElem (by rw [hlenM, List.length_map, List.length_range])
          fun k hk₁ hk₂ ↦ ?_
        simp only [List.length_map, List.length_range] at hk₁
        have hwpos : 0 < 1 + 2 * N := by omega
        have hi : k / (1 + 2 * N) < x.m := Nat.div_lt_of_lt_mul (by rwa [mul_comm])
        have hpos_lt : k % (1 + 2 * N) < 1 + 2 * N := Nat.mod_lt _ hwpos
        have hk_eq : k = (k / (1 + 2 * N)) * (1 + 2 * N) + k % (1 + 2 * N) := by
          have := Nat.div_add_mod k (1 + 2 * N); rw [mul_comm] at this; omega
        have hget : (encodeRatMat data)[k]'hk₂ = (encodeRatMat data).getD k 0 :=
          (List.getD_eq_getElem _ 0 hk₂).symm
        rw [List.getElem_map, List.getElem_range, hget]
        have h0 := getD_flatMap_const
          (f := fun i : ℕ ↦ (rowOf i).length :: encodeRatList (rowOf i))
          (m := 1 + 2 * N) hrow_len (List.range x.m) 0
          (k := k / (1 + 2 * N)) (j := k % (1 + 2 * N))
          (by simp [hi]) hpos_lt
        rw [← hk_eq, List.getElem_range] at h0
        change _ = (encodeRatMat data).getD k 0
        rw [hmat_flat, h0]
        by_cases hpos0 : k % (1 + 2 * N) = 0
        · simp [hpos0, rowOf]
        · simp only [hpos0, decide_false, Bool.false_eq_true, ↓reduceIte]
          have hsub_lt : k % (1 + 2 * N) - 1 < 2 * N := by omega
          have hl : (k % (1 + 2 * N) - 1) / 2 < N := by omega
          have hc := hcell (k / (1 + 2 * N)) ((k % (1 + 2 * N) - 1) / 2)
            (decide ((k % (1 + 2 * N) - 1) % 2 = 1)) hi hl
          rw [hc]
          have hpos_succ : k % (1 + 2 * N) = (k % (1 + 2 * N) - 1) + 1 := by omega
          rw [hpos_succ, List.getD_cons_succ]
          set row := rowOf (k / (1 + 2 * N))
          have hrow_eq_len : row.length = N := by simp [row, rowOf]
          have hrow_entry : row[(k % (1 + 2 * N) - 1) / 2]'(by rw [hrow_eq_len]; exact hl) =
              matEntry data (k / (1 + 2 * N)) ((k % (1 + 2 * N) - 1) / 2) := by
            simp [row, rowOf, matEntry, List.getD_eq_getElem?_getD, data, hi, hl]
          have h1 := getD_flatMap_const (f := fun q : ℚ ↦ [intToNatCode q.num, q.den])
            (m := 2) (fun _ ↦ rfl) row 0
            (k := (k % (1 + 2 * N) - 1) / 2) (j := (k % (1 + 2 * N) - 1) % 2)
            (by rw [hrow_eq_len]; exact hl) (Nat.mod_lt _ (by omega))
          have hsub_eq : ((k % (1 + 2 * N) - 1) / 2) * 2 + (k % (1 + 2 * N) - 1) % 2 =
              k % (1 + 2 * N) - 1 := by
            have := Nat.div_add_mod (k % (1 + 2 * N) - 1) 2; omega
          rw [hsub_eq, hrow_entry] at h1
          rw [encodeRatList, h1]
          rcases Nat.mod_two_eq_zero_or_one (k % (1 + 2 * N) - 1) with hpar | hpar <;> simp [hpar]
      exact Prod.ext rfl (Prod.ext rfl (Prod.ext hrect_eq (Prod.ext hmat_eq rfl)))
  exact computableInPolyTime_of_encode_eq (hrawAll.comp hasCslib_sscRaw.to_cslib) fun _ ↦ rfl

theorem fromSparseLinearSystem_mem_iff (x : SparseLinearSystemInstance) :
    fromSparseLinearSystem x ∈ SSCDecision ↔ x ∈ SparseLinearSystem := by
  by_cases hb0 : (List.range x.m).all (fun i ↦ decide (vecEntry x.rhs i = 0)) = true
  · have hfx : fromSparseLinearSystem x = yesInstance := by
      simp [fromSparseLinearSystem, hb0]
    rw [hfx]
    have hmemSLS : x ∈ SparseLinearSystem := by
      refine ⟨fun _ ↦ 0, fun i ↦ ?_, by simp⟩
      have hall := List.all_eq_true.mp hb0 i.val (List.mem_range.mpr i.isLt)
      simp only [decide_eq_true_eq] at hall
      simp [hall]
    exact ⟨fun _ ↦ hmemSLS, fun _ ↦ yesInstance_mem⟩
  · let cols := nonzeroCols x
    let n' := cols.length
    let N := 2 * n' + 1
    let data := (List.range x.m).map fun i ↦
      (List.range N).map fun l ↦
        if decide (l < n') then matEntry x.mat i (cols.getD l 0)
        else if decide (l < 2 * n') then matEntry x.mat i (cols.getD (l - n') 0)
        else vecEntry x.rhs i
    have hfx : fromSparseLinearSystem x = ⟨x.m, N, data, 2 * n' + x.budget⟩ := by
      simp [fromSparseLinearSystem, hb0, cols, n', N, data]
    rw [hfx]
    have hdata_entry : ∀ (i : Fin x.m) (l : Fin N),
        matEntry data i.val l.val =
          if l.val < n' then matEntry x.mat i.val (cols.getD l.val 0)
          else if l.val < 2 * n' then matEntry x.mat i.val (cols.getD (l.val - n') 0)
          else vecEntry x.rhs i.val := by
      intro i l
      rw [matEntry_map_range (fun r c ↦
        if decide (c < n') then matEntry x.mat r (cols.getD c 0)
        else if decide (c < 2 * n') then matEntry x.mat r (cols.getD (c - n') 0)
        else vecEntry x.rhs r) i.isLt l.isLt]
      simp only [decide_eq_true_eq]
    have hcols_nd : cols.Nodup := nodup_nonzeroCols x
    have hcols_mem : ∀ c : Fin n', cols.getD c.val 0 < x.n ∧
        ∃ i < x.m, matEntry x.mat i (cols.getD c.val 0) ≠ 0 := by
      intro c
      have hc_lt : c.val < cols.length := c.isLt
      rw [List.getD_eq_getElem cols 0 hc_lt]
      exact (mem_nonzeroCols_iff x cols[c.val]).mp (List.getElem_mem hc_lt)
    have hcols_inj : ∀ c₁ c₂ : Fin n', cols.getD c₁.val 0 = cols.getD c₂.val 0 → c₁ = c₂ := by
      intro c₁ c₂ hEq
      rw [List.getD_eq_getElem cols 0 c₁.isLt, List.getD_eq_getElem cols 0 c₂.isLt] at hEq
      have h1 := hcols_nd.idxOf_getElem c₁.val c₁.isLt
      have h2 := hcols_nd.idxOf_getElem c₂.val c₂.isLt
      rw [hEq] at h1
      exact Fin.ext (h1.symm.trans h2)
    constructor
    · -- Soundness: `SSCDecision → SparseLinearSystem`
      rintro ⟨Z, hXZ, hdiag, hcard⟩
      dsimp only at Z hXZ hdiag hcard
      let colNnz (j : Fin N) : Finset (Fin N) := univ.filter fun l : Fin N ↦ Z l j ≠ 0
      have hsum_cols :
          ∑ j : Fin N, (colNnz j).card =
            ((univ : Finset (Fin N × Fin N)).filter fun p ↦ Z p.1 p.2 ≠ 0).card := by
        simp only [colNnz, card_filter]
        symm
        rw [Fintype.sum_prod_type, sum_comm]
      have hge1 : ∀ j : Fin N, j.val < 2 * n' → 1 ≤ (colNnz j).card := by
        intro j hj2n
        by_cases hj1 : j.val < n'
        · obtain ⟨_, i_nat, hi_lt, hnz_col⟩ := hcols_mem ⟨j.val, hj1⟩
          let i : Fin x.m := ⟨i_nat, hi_lt⟩
          have heq := hXZ i j
          rw [hdata_entry i j] at heq
          simp only [hj1, ↓reduceIte] at heq
          by_contra h0
          have hemp : colNnz j = ∅ := card_eq_zero.mp (by omega)
          have hsum0 : ∑ l : Fin N, matEntry data i.val l.val * Z l j = 0 :=
            sum_eq_zero fun l _ ↦ by
              have hl0 : Z l j = 0 := by
                by_contra hlnz
                exact notMem_empty l (hemp ▸ mem_filter.mpr ⟨mem_univ _, hlnz⟩)
              rw [hl0, mul_zero]
          exact hnz_col (hsum0 ▸ heq).symm
        · have hsub_lt : j.val - n' < n' := by omega
          obtain ⟨_, i_nat, hi_lt, hnz_col⟩ := hcols_mem ⟨j.val - n', hsub_lt⟩
          let i : Fin x.m := ⟨i_nat, hi_lt⟩
          have heq := hXZ i j
          rw [hdata_entry i j] at heq
          simp only [hj1, hj2n, ↓reduceIte] at heq
          by_contra h0
          have hemp : colNnz j = ∅ := card_eq_zero.mp (by omega)
          have hsum0 : ∑ l : Fin N, matEntry data i.val l.val * Z l j = 0 :=
            sum_eq_zero fun l _ ↦ by
              have hl0 : Z l j = 0 := by
                by_contra hlnz
                exact notMem_empty l (hemp ▸ mem_filter.mpr ⟨mem_univ _, hlnz⟩)
              rw [hl0, mul_zero]
          exact hnz_col (hsum0 ▸ heq).symm
      let lastCol : Fin N := ⟨2 * n', by dsimp [N]; omega⟩
      have hsplit_N : ∑ j : Fin N, (colNnz j).card =
          (∑ j ∈ univ.erase lastCol, (colNnz j).card) + (colNnz lastCol).card :=
        (sum_erase_add _ _ (mem_univ lastCol)).symm
      have herase_ge : 2 * n' ≤ ∑ j ∈ univ.erase lastCol, (colNnz j).card := by
        have herase_card : (univ.erase lastCol).card = 2 * n' := by
          rw [card_erase_of_mem (mem_univ lastCol), card_univ, Fintype.card_fin]
          rfl
        calc
          2 * n' = ∑ _j ∈ univ.erase lastCol, 1 := by simp [herase_card]
          _ ≤ ∑ j ∈ univ.erase lastCol, (colNnz j).card := sum_le_sum fun j hj ↦ by
            have hne : j ≠ lastCol := (mem_erase.mp hj).1
            have hj_lt : j.val < 2 * n' := by
              have := j.isLt
              have : j.val ≠ 2 * n' := fun h ↦ hne (Fin.ext h)
              dsimp [N] at this ⊢; omega
            exact hge1 j hj_lt
      have hlast_le : (colNnz lastCol).card ≤ x.budget := by
        have htot := hcard
        rw [← hsum_cols, hsplit_N] at htot
        omega
      let u : Fin n' → ℚ := fun c ↦
        Z ⟨c.val, by dsimp [N]; omega⟩ lastCol + Z ⟨n' + c.val, by dsimp [N]; omega⟩ lastCol
      have hu_card : (univ.filter fun c : Fin n' ↦ u c ≠ 0).card ≤ (colNnz lastCol).card := by
        let pick (c : Fin n') : Fin N :=
          if Z ⟨c.val, by dsimp [N]; omega⟩ lastCol ≠ 0 then ⟨c.val, by dsimp [N]; omega⟩
          else ⟨n' + c.val, by dsimp [N]; omega⟩
        refine Finset.card_le_card_of_injOn pick
          (fun c hc ↦ ?_) (fun c₁ _ c₂ _ hEq ↦ ?_)
        · have huc : u c ≠ 0 := (mem_filter.mp hc).2
          refine mem_filter.mpr ⟨mem_univ _, ?_⟩
          dsimp [pick]
          by_cases h1 : Z ⟨c.val, by dsimp [N]; omega⟩ lastCol ≠ 0
          · simp only [h1, not_false_eq_true, ↓reduceIte]
          · simp only [h1, ↓reduceIte]
            push Not at h1
            intro h2
            apply huc
            dsimp [u]
            rw [h1, h2, add_zero]
        · have hv : (pick c₁).val = (pick c₂).val := congrArg Fin.val hEq
          dsimp [pick] at hv
          have hc1_lt : c₁.val < n' := c₁.isLt
          have hc2_lt : c₂.val < n' := c₂.isLt
          by_cases h1 : Z ⟨c₁.val, by dsimp [N]; omega⟩ lastCol ≠ 0 <;>
            by_cases h2 : Z ⟨c₂.val, by dsimp [N]; omega⟩ lastCol ≠ 0
          · simp only [h1, h2, not_false_eq_true, ↓reduceIte] at hv; exact Fin.ext hv
          · simp only [h1, h2, not_false_eq_true, ↓reduceIte] at hv; omega
          · simp only [h1, h2, not_false_eq_true, ↓reduceIte] at hv; omega
          · simp only [h1, h2, ↓reduceIte] at hv; exact Fin.ext (by omega)
      let z : Fin x.n → ℚ := fun j ↦
        if hmem : j.val ∈ cols then
          u ⟨cols.idxOf j.val, List.idxOf_lt_length_iff.mpr hmem⟩
        else 0
      refine ⟨z, fun i ↦ ?_, ?_⟩
      · have heq := hXZ i lastCol
        have hlast_rhs : matEntry data i.val lastCol.val = vecEntry x.rhs i.val := by
          rw [hdata_entry i lastCol]
          have hnot1 : ¬(lastCol.val < n') := by dsimp [lastCol]; omega
          have hnot2 : ¬(lastCol.val < 2 * n') := by dsimp [lastCol]; omega
          simp [hnot1, hnot2]
        rw [hlast_rhs] at heq
        rw [← heq]
        have hlhs : ∑ j : Fin x.n, matEntry x.mat i.val j.val * z j =
            ∑ c : Fin n', matEntry x.mat i.val (cols.getD c.val 0) * u c := by
          let embFun (c : Fin n') : Fin x.n := ⟨cols.getD c.val 0, (hcols_mem c).1⟩
          let emb : Fin n' ↪ Fin x.n :=
            ⟨embFun, fun c₁ c₂ h ↦ hcols_inj c₁ c₂ (congrArg Fin.val h)⟩
          have hvanish : ∀ j : Fin x.n, j ∉ univ.map emb →
              matEntry x.mat i.val j.val * z j = 0 := by
            intro j hjnot
            have hnot_cols : j.val ∉ cols := by
              intro hmem
              apply hjnot
              let c : Fin n' := ⟨cols.idxOf j.val, List.idxOf_lt_length_iff.mpr hmem⟩
              refine mem_map.mpr ⟨c, mem_univ c, Fin.ext ?_⟩
              change cols.getD (cols.idxOf j.val) 0 = j.val
              rw [List.getD_eq_getElem cols 0 (List.idxOf_lt_length_iff.mpr hmem),
                List.getElem_idxOf (List.idxOf_lt_length_iff.mpr hmem)]
            dsimp [z]
            simp [hnot_cols]
          rw [← sum_subset (subset_univ (univ.map emb)) fun j _ hj ↦ hvanish j hj, sum_map]
          refine sum_congr rfl fun c _ ↦ ?_
          have hc_lt : c.val < cols.length := c.isLt
          have hget : cols.getD c.val 0 = cols[c.val] := List.getD_eq_getElem cols 0 hc_lt
          have hmem : cols[c.val] ∈ cols := List.getElem_mem hc_lt
          have hidx : cols.idxOf cols[c.val] = c.val := hcols_nd.idxOf_getElem c.val hc_lt
          have hz_c : z (emb c) = u c := by
            have hval : (emb c).val = cols[c.val] := hget
            dsimp [z]
            simp only [hval, hmem, ↓reduceDIte]
            congr 1
            ext
            exact hidx
          rw [hz_c]
          rfl
        have hrhs_sum : ∑ l : Fin N, matEntry data i.val l.val * Z l lastCol =
            ∑ c : Fin n', matEntry x.mat i.val (cols.getD c.val 0) * u c := by
          have hdiag0 : Z lastCol lastCol = 0 := hdiag lastCol
          rw [← sum_erase_add _ _ (mem_univ lastCol), hdiag0, mul_zero, add_zero]
          let emb1Fun (c : Fin n') : Fin N := ⟨c.val, by dsimp [N]; omega⟩
          let emb1 : Fin n' ↪ Fin N :=
            ⟨emb1Fun, fun c₁ c₂ h ↦ Fin.ext (congrArg (Fin.val : Fin N → ℕ) h)⟩
          let emb2Fun (c : Fin n') : Fin N := ⟨n' + c.val, by dsimp [N]; omega⟩
          let emb2 : Fin n' ↪ Fin N :=
            ⟨emb2Fun, fun c₁ c₂ h ↦ by
              have hv : n' + c₁.val = n' + c₂.val := congrArg Fin.val h
              exact Fin.ext (by omega)⟩
          have hdisj12 : Disjoint (univ.map emb1) (univ.map emb2) := by
            refine Finset.disjoint_left.mpr fun l hl1 hl2 ↦ ?_
            obtain ⟨c₁, _, rfl⟩ := mem_map.mp hl1
            obtain ⟨c₂, _, hEq⟩ := mem_map.mp hl2
            have hv : (emb1 c₁).val = (emb2 c₂).val := congrArg (Fin.val : Fin N → ℕ) hEq.symm
            change c₁.val = n' + c₂.val at hv
            have hc1_lt : c₁.val < n' := c₁.isLt
            omega
          have hunion12 : univ.map emb1 ∪ univ.map emb2 = univ.erase lastCol := by
            ext l
            simp only [mem_union, mem_map, mem_univ, true_and, mem_erase]
            constructor
            · rintro (⟨c, rfl⟩ | ⟨c, rfl⟩)
              · refine ⟨fun h ↦ ?_, trivial⟩
                have hv : c.val = 2 * n' := congrArg Fin.val h
                have := c.isLt; omega
              · refine ⟨fun h ↦ ?_, trivial⟩
                have hv : n' + c.val = 2 * n' := congrArg Fin.val h
                have := c.isLt; omega
            · rintro ⟨hne, _⟩
              have hl_lt : l.val < 2 * n' := by
                have := l.isLt
                have : l.val ≠ 2 * n' := fun h ↦ hne (Fin.ext h)
                dsimp [N] at this ⊢; omega
              by_cases hl1 : l.val < n'
              · exact Or.inl ⟨⟨l.val, hl1⟩, Fin.ext rfl⟩
              · exact Or.inr ⟨⟨l.val - n', by omega⟩, Fin.ext (by
                  change n' + (l.val - n') = l.val; omega)⟩
          rw [← hunion12, sum_union hdisj12, sum_map, sum_map, ← sum_add_distrib]
          refine sum_congr rfl fun c _ ↦ ?_
          have h1 : matEntry data i.val (emb1 c).val =
              matEntry x.mat i.val (cols.getD c.val 0) := by
            rw [hdata_entry i (emb1 c)]
            have hval1 : (emb1 c).val = c.val := rfl
            rw [hval1]; simp [c.isLt]
          have h2 : matEntry data i.val (emb2 c).val =
              matEntry x.mat i.val (cols.getD c.val 0) := by
            rw [hdata_entry i (emb2 c)]
            have hval2 : (emb2 c).val = n' + c.val := rfl
            rw [hval2]
            have hnot1 : ¬(n' + c.val < n') := by omega
            have hlt2 : n' + c.val < 2 * n' := by have := c.isLt; omega
            have hsub : n' + c.val - n' = c.val := by omega
            simp [hnot1, hlt2, hsub]
          have hZ1 : Z (emb1 c) lastCol = Z ⟨c.val, by dsimp [N]; omega⟩ lastCol := rfl
          have hZ2 : Z (emb2 c) lastCol = Z ⟨n' + c.val, by dsimp [N]; omega⟩ lastCol := rfl
          rw [h1, h2, hZ1, hZ2]; dsimp [u]; ring
        rw [hlhs, hrhs_sum]
      · have hz_le : (univ.filter fun j : Fin x.n ↦ z j ≠ 0).card ≤
            (univ.filter fun c : Fin n' ↦ u c ≠ 0).card := by
          by_cases hfilt_emp : (univ.filter fun j : Fin x.n ↦ z j ≠ 0) = ∅
          · rw [hfilt_emp, card_empty]; exact Nat.zero_le _
          · obtain ⟨j₀, hj₀⟩ := ne_empty_iff_nonempty.mp hfilt_emp
            have hzj₀ : z j₀ ≠ 0 := (mem_filter.mp hj₀).2
            have hj₀_mem : j₀.val ∈ cols := by
              by_contra hnot; dsimp [z] at hzj₀; simp [hnot] at hzj₀
            have hn'_pos : 0 < n' :=
              Nat.lt_of_le_of_lt (Nat.zero_le _) (List.idxOf_lt_length_iff.mpr hj₀_mem)
            refine Finset.card_le_card_of_injOn
              (fun j ↦ if hmem : j.val ∈ cols then
                ⟨cols.idxOf j.val, List.idxOf_lt_length_iff.mpr hmem⟩ else ⟨0, hn'_pos⟩)
              (fun j hj ↦ ?_) (fun j₁ hj₁ j₂ hj₂ hEq ↦ ?_)
            · have hzj : z j ≠ 0 := (mem_filter.mp hj).2
              have hmem : j.val ∈ cols := by
                by_contra hnot; dsimp [z] at hzj; simp [hnot] at hzj
              dsimp [z] at hzj
              simp only [hmem, ↓reduceDIte] at hzj ⊢
              exact mem_coe.mpr (mem_filter.mpr ⟨mem_univ _, hzj⟩)
            · have hzj1 : z j₁ ≠ 0 := (mem_filter.mp (mem_coe.mp hj₁)).2
              have hzj2 : z j₂ ≠ 0 := (mem_filter.mp (mem_coe.mp hj₂)).2
              have hm1 : j₁.val ∈ cols := by
                by_contra hnot; dsimp [z] at hzj1; simp [hnot] at hzj1
              have hm2 : j₂.val ∈ cols := by
                by_contra hnot; dsimp [z] at hzj2; simp [hnot] at hzj2
              simp only [hm1, hm2, ↓reduceDIte] at hEq
              have hv : cols.idxOf j₁.val = cols.idxOf j₂.val := congrArg Fin.val hEq
              have hlt1 := List.idxOf_lt_length_iff.mpr hm1
              have hlt2 := List.idxOf_lt_length_iff.mpr hm2
              have h12 : cols[cols.idxOf j₁.val]'hlt1 = cols[cols.idxOf j₂.val]'hlt2 := by simp [hv]
              exact Fin.ext
                ((List.getElem_idxOf hlt1).symm.trans (h12.trans (List.getElem_idxOf hlt2)))
        exact hz_le.trans (hu_card.trans hlast_le)
    · -- Completeness: `SparseLinearSystem → SSCDecision`
      rintro ⟨z, hAz, hcard⟩
      let u : Fin n' → ℚ := fun c ↦ z ⟨cols.getD c.val 0, (hcols_mem c).1⟩
      let Z : Fin N → Fin N → ℚ := fun l j ↦
        if j.val < n' then
          if l.val = n' + j.val then 1 else 0
        else if j.val < 2 * n' then
          if l.val = j.val - n' then 1 else 0
        else
          if hl1 : l.val < n' then u ⟨l.val, hl1⟩ else 0
      refine ⟨Z, fun i j ↦ ?_, fun j ↦ ?_, ?_⟩
      · dsimp only at i j ⊢
        by_cases hj1 : j.val < n'
        · let l₀ : Fin N := ⟨n' + j.val, by dsimp [N]; omega⟩
          have hterm : ∀ l : Fin N,
              matEntry data i.val l.val * Z l j =
                if l = l₀ then matEntry x.mat i.val (cols.getD j.val 0) else 0 := by
            intro l
            dsimp [Z]
            simp only [hj1, ↓reduceIte]
            by_cases hll₀ : l = l₀
            · subst hll₀
              have hl₀_eq : l₀.val = n' + j.val := rfl
              simp only [hl₀_eq, ↓reduceIte, mul_one]
              rw [hdata_entry i l₀, hl₀_eq]
              have hnot1 : ¬(n' + j.val < n') := by omega
              have hlt2 : n' + j.val < 2 * n' := by omega
              have hsub : n' + j.val - n' = j.val := by omega
              simp [hnot1, hlt2, hsub]
            · have hne : l.val ≠ n' + j.val := fun h ↦ hll₀ (Fin.ext h)
              simp [hne, hll₀]
          rw [sum_congr rfl fun l _ ↦ hterm l]
          simp only [sum_ite_eq', mem_univ, ↓reduceIte]
          rw [hdata_entry i j]
          simp [hj1]
        · by_cases hj2 : j.val < 2 * n'
          · let l₀ : Fin N := ⟨j.val - n', by dsimp [N]; omega⟩
            have hterm : ∀ l : Fin N,
                matEntry data i.val l.val * Z l j =
                  if l = l₀ then matEntry x.mat i.val (cols.getD (j.val - n') 0) else 0 := by
              intro l
              dsimp [Z]
              simp only [hj1, hj2, ↓reduceIte]
              by_cases hll₀ : l = l₀
              · subst hll₀
                have hl₀_eq : l₀.val = j.val - n' := rfl
                simp only [hl₀_eq, ↓reduceIte, mul_one]
                rw [hdata_entry i l₀, hl₀_eq]
                have hlt1 : j.val - n' < n' := by omega
                simp [hlt1]
              · have hne : l.val ≠ j.val - n' := fun h ↦ hll₀ (Fin.ext h)
                simp [hne, hll₀]
            rw [sum_congr rfl fun l _ ↦ hterm l]
            simp only [sum_ite_eq', mem_univ, ↓reduceIte]
            rw [hdata_entry i j]
            simp [hj1, hj2]
          · have hrhs_j : matEntry data i.val j.val = vecEntry x.rhs i.val := by
              rw [hdata_entry i j]
              simp [hj1, hj2]
            rw [hrhs_j, ← hAz i]
            let emb1Fun' (c : Fin n') : Fin N := ⟨c.val, by dsimp [N]; omega⟩
            let emb1 : Fin n' ↪ Fin N :=
              ⟨emb1Fun', fun c₁ c₂ h ↦ Fin.ext (congrArg (Fin.val : Fin N → ℕ) h)⟩
            have hlhs_Z : ∑ l : Fin N, matEntry data i.val l.val * Z l j =
                ∑ c : Fin n', matEntry x.mat i.val (cols.getD c.val 0) * u c := by
              have hvanish : ∀ l : Fin N, l ∉ univ.map emb1 →
                matEntry data i.val l.val * Z l j = 0 := by
                intro l hlnot
                have hnot1 : ¬(l.val < n') := fun hl1 ↦
                  hlnot (mem_map.mpr ⟨⟨l.val, hl1⟩, mem_univ _, Fin.ext rfl⟩)
                dsimp [Z]
                simp [hj1, hj2, hnot1]
              rw [← sum_subset (subset_univ (univ.map emb1)) fun l _ hl ↦ hvanish l hl, sum_map]
              refine sum_congr rfl fun c _ ↦ ?_
              rw [hdata_entry i (emb1 c)]
              have hval1 : (emb1 c).val = c.val := rfl
              dsimp [Z]
              simp [hval1, c.isLt, hj1, hj2]
            let embColsFun (c : Fin n') : Fin x.n := ⟨cols.getD c.val 0, (hcols_mem c).1⟩
            let embCols : Fin n' ↪ Fin x.n :=
              ⟨embColsFun, fun c₁ c₂ h ↦ hcols_inj c₁ c₂ (congrArg Fin.val h)⟩
            have hrhs_A : ∑ k : Fin x.n, matEntry x.mat i.val k.val * z k =
                ∑ c : Fin n', matEntry x.mat i.val (cols.getD c.val 0) * u c := by
              have hvanishA : ∀ k : Fin x.n, k ∉ univ.map embCols →
                  matEntry x.mat i.val k.val * z k = 0 := by
                intro k hknot
                have hnot_cols : k.val ∉ cols := by
                  intro hmem
                  apply hknot
                  let c : Fin n' := ⟨cols.idxOf k.val, List.idxOf_lt_length_iff.mpr hmem⟩
                  refine mem_map.mpr ⟨c, mem_univ c, Fin.ext ?_⟩
                  change cols.getD (cols.idxOf k.val) 0 = k.val
                  rw [List.getD_eq_getElem cols 0 (List.idxOf_lt_length_iff.mpr hmem),
                    List.getElem_idxOf (List.idxOf_lt_length_iff.mpr hmem)]
                have hzero_entry : matEntry x.mat i.val k.val = 0 := by
                  by_contra hnz_e
                  exact hnot_cols ((mem_nonzeroCols_iff x k.val).mpr ⟨k.isLt, i.val, i.isLt, hnz_e⟩)
                rw [hzero_entry, zero_mul]
              rw [← sum_subset (subset_univ (univ.map embCols)) fun k _ hk ↦ hvanishA k hk,
                sum_map]
              rfl
            rw [hlhs_Z, hrhs_A]
      · dsimp only at j ⊢
        dsimp [Z]
        by_cases hj1 : j.val < n'
        · have hne : ¬(j.val = n' + j.val) := by omega
          simp only [hj1, hne, ↓reduceIte]
        · by_cases hj2 : j.val < 2 * n'
          · have hne : ¬(j.val = j.val - n') := by omega
            simp only [hj1, hj2, hne, ↓reduceIte]
          · simp [hj1, hj2]
      · dsimp only
        let colNnz (j : Fin N) : Finset (Fin N) := univ.filter fun l : Fin N ↦ Z l j ≠ 0
        have hsum_cols :
            ((univ : Finset (Fin N × Fin N)).filter fun p ↦ Z p.1 p.2 ≠ 0).card =
              ∑ j : Fin N, (colNnz j).card := by
          simp only [colNnz, card_filter]
          rw [Fintype.sum_prod_type, sum_comm]
        rw [hsum_cols]; let lastCol : Fin N := ⟨2 * n', by dsimp [N]; omega⟩
        rw [← sum_erase_add _ _ (mem_univ lastCol)]
        have herase_le : ∑ j ∈ univ.erase lastCol, (colNnz j).card ≤ 2 * n' := by
          have herase_card : (univ.erase lastCol).card = 2 * n' := by
            rw [card_erase_of_mem (mem_univ lastCol), card_univ, Fintype.card_fin]; rfl
          calc
            ∑ j ∈ univ.erase lastCol, (colNnz j).card ≤ ∑ _j ∈ univ.erase lastCol, 1 :=
              sum_le_sum fun j hj ↦ by
                have hne : j ≠ lastCol := (mem_erase.mp hj).1
                have hj2 : j.val < 2 * n' := by
                  have := j.isLt
                  have : j.val ≠ 2 * n' := fun h ↦ hne (Fin.ext h)
                  dsimp [N] at this ⊢; omega
                by_cases hj1 : j.val < n'
                · let l₀ : Fin N := ⟨n' + j.val, by dsimp [N]; omega⟩
                  have hsub : colNnz j ⊆ {l₀} := by
                    intro l hl
                    have hlz : Z l j ≠ 0 := (mem_filter.mp hl).2
                    dsimp [Z] at hlz
                    simp only [hj1, ↓reduceIte] at hlz
                    by_contra hne_l
                    have : l.val ≠ n' + j.val := fun h ↦ hne_l (mem_singleton.mpr (Fin.ext h))
                    simp [this] at hlz
                  exact (card_le_card hsub).trans_eq (card_singleton l₀)
                · let l₀ : Fin N := ⟨j.val - n', by dsimp [N]; omega⟩
                  have hsub : colNnz j ⊆ {l₀} := by
                    intro l hl
                    have hlz : Z l j ≠ 0 := (mem_filter.mp hl).2
                    dsimp [Z] at hlz
                    simp only [hj1, hj2, ↓reduceIte] at hlz
                    by_contra hne_l
                    have : l.val ≠ j.val - n' := fun h ↦ hne_l (mem_singleton.mpr (Fin.ext h))
                    simp [this] at hlz
                  exact (card_le_card hsub).trans_eq (card_singleton l₀)
            _ = 2 * n' := by simp [herase_card]
        have hlast_le : (colNnz lastCol).card ≤ x.budget := by
          by_cases hlast_emp : colNnz lastCol = ∅
          · rw [hlast_emp, card_empty]; exact Nat.zero_le _
          · obtain ⟨l₀, hl₀⟩ := ne_empty_iff_nonempty.mp hlast_emp
            have hlz₀ : Z l₀ lastCol ≠ 0 := (mem_filter.mp hl₀).2
            dsimp [Z, lastCol] at hlz₀
            have hnot1 : ¬(2 * n' < n') := by omega
            have hnot2 : ¬(2 * n' < 2 * n') := by omega
            simp only [hnot1, hnot2, ↓reduceIte] at hlz₀
            have hl₀_lt : l₀.val < n' := by
              by_contra hnot_l; simp [hnot_l] at hlz₀
            have hx_n_pos : 0 < x.n :=
              Nat.lt_of_le_of_lt (Nat.zero_le _) (hcols_mem ⟨l₀.val, hl₀_lt⟩).1
            have hinj_last : (colNnz lastCol).card ≤
                (univ.filter fun k : Fin x.n ↦ z k ≠ 0).card := by
              refine Finset.card_le_card_of_injOn
                (fun l ↦ if hl1 : l.val < n' then ⟨cols.getD l.val 0, (hcols_mem ⟨l.val, hl1⟩).1⟩
                         else ⟨0, hx_n_pos⟩)
                (fun l hl ↦ ?_) (fun l₁ hl₁ l₂ hl₂ hEq ↦ ?_)
              · have hlz : Z l lastCol ≠ 0 := (mem_filter.mp hl).2
                dsimp [Z, lastCol] at hlz
                simp only [hnot1, hnot2, ↓reduceIte] at hlz
                have hl1 : l.val < n' := by
                  by_contra hnot_l; simp [hnot_l] at hlz
                simp only [hl1, ↓reduceDIte] at hlz ⊢
                exact mem_coe.mpr (mem_filter.mpr ⟨mem_univ _, hlz⟩)
              · have hlz1 : Z l₁ lastCol ≠ 0 := (mem_filter.mp (mem_coe.mp hl₁)).2
                have hlz2 : Z l₂ lastCol ≠ 0 := (mem_filter.mp (mem_coe.mp hl₂)).2
                dsimp [Z, lastCol] at hlz1 hlz2
                simp only [hnot1, hnot2, ↓reduceIte] at hlz1 hlz2
                have h1 : l₁.val < n' := by
                  by_contra h; simp [h] at hlz1
                have h2 : l₂.val < n' := by
                  by_contra h; simp [h] at hlz2
                simp only [h1, h2, ↓reduceDIte] at hEq
                have hv : cols.getD l₁.val 0 = cols.getD l₂.val 0 := congrArg Fin.val hEq
                have hc_eq := hcols_inj ⟨l₁.val, h1⟩ ⟨l₂.val, h2⟩ hv
                have hv_l : l₁.val = l₂.val := congrArg (Fin.val : Fin n' → ℕ) hc_eq
                exact Fin.ext hv_l
            exact hinj_last.trans hcard
        omega

end SSCDecision

/-- `SparseLinearSystem` reduces to `SSCDecision` in polynomial time. -/
theorem polyTimeReducible_SparseLinearSystem_SSCDecision :
    PolyTimeManyOneReducible encSparseLinearSystem encSSCDecision
      SparseLinearSystem SSCDecision :=
  polyTimeManyOneReducible_iff.mpr
    ⟨SSCDecision.fromSparseLinearSystem,
      SSCDecision.computableInPolyTime_fromSparseLinearSystem,
      fun x ↦ (SSCDecision.fromSparseLinearSystem_mem_iff x).symm⟩

/-- **Sparse Subspace Clustering Decision (`SSCDecision`) is `NP`-hard.** -/
theorem SSCDecision_npHard : IsNPHard encSSCDecision SSCDecision :=
  IsNPHard.of_threeSAT_reducible
    ((((polyTimeManyOneReducible_threeSAT_posPartition.trans
      polyTimeManyOneReducible_posPartition_posSubsetSum).trans
        polyTimeManyOneReducible_posSubsetSum_subsetSum).trans
      polyTimeManyOneReducible_subsetSum_SparseLinearSystem).trans
      polyTimeReducible_SparseLinearSystem_SSCDecision)

/-- **Sparse Subspace Clustering Decision (`SSCDecision`) is `NP`-complete.** -/
theorem SSCDecision_npComplete : IsNPComplete encSSCDecision SSCDecision :=
  isNPComplete_iff.mpr ⟨SSCDecision.mem_NP, SSCDecision_npHard⟩

end PaperLib.Computability.Complexity

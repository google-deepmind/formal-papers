module

public import PaperLib.Computability.Complexity.BinaryNat
public import PaperLib.Computability.Complexity.Partition
public import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine

import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition

/-!
# Polynomial-Time Binary and Mixed Binary-Unary Natural-Number Arithmetic

Establishes polynomial-time computability (`Computability.ComputableInPolyTime`) on multi-stack
Turing machines (`Turing.FinTM2`) for binary Euclidean division and truncated predecessor under
`Computability.encodeBinaryNat`, mixed binary-unary subtraction, Euclidean division, and binomial
coefficients with `Computability.unaryUnit`, building on the binary arithmetic primitives in
`PaperLib.Computability.Complexity.BinaryNat`, under standard Lean axioms.

## Main declarations

- `Computability.computableInPolyTime_pred_binary`: binary truncated predecessor `n ↦ Nat.pred n`
  is computable in polynomial time.
- `Computability.computableInPolyTime_sub_binary_unary`: mixed binary-unary truncated subtraction
  `(n, k) ↦ n - k` is computable in polynomial time.
- `Computability.computableInPolyTime_natDiv_binary`: binary Euclidean quotient `(a, b) ↦ a / b` is
  computable in polynomial time.
- `Computability.computableInPolyTime_natDiv_binary_unary`: mixed binary-unary Euclidean quotient
  `(n, d) ↦ n / d` is computable in polynomial time.
- `Computability.computableInPolyTime_choose_binary_unary`: mixed binary-unary binomial coefficient
  `(n, k) ↦ n.choose k` is computable in polynomial time.
- `Computability.exists_binaryNatArith_witness`: concrete non-vacuity witness bundling binomial
  evaluation `(10 : ℕ).choose 3 = 120` with polynomial-time binary-unary binomial computability.

## References

* Riley Brown, Istvan Miklos, *Fixed-Parameter Tractability of $t$-Uniform Hypergraphicality*,
  arXiv:2606.08523 (2026) (source licensed under CC BY 4.0).
-/

public section

namespace Computability

open Turing

section PolyTimeHelpers

variable {α β γ αΓ βΓ γΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ} {ec : γ → List γΓ}

private lemma pid [Finite αΓ] (ea : α → List αΓ) : ComputableInPolyTime ea ea id :=
  computableInPolyTime_id ea

private lemma pfst [Finite αΓ] [Finite βΓ] :
    ComputableInPolyTime (encodeProdList ea eb) ea Prod.fst :=
  computableInPolyTime_fst ea eb

private lemma psnd [Finite αΓ] [Finite βΓ] :
    ComputableInPolyTime (encodeProdList ea eb) eb Prod.snd :=
  computableInPolyTime_snd ea eb

private lemma pfst_of [Finite βΓ] [Finite γΓ]
    {f : α → β × γ} (hf : ComputableInPolyTime ea (encodeProdList eb ec) f) :
    ComputableInPolyTime ea eb (fun x ↦ (f x).1) :=
  hf.comp (computableInPolyTime_fst eb ec)

private lemma psnd_of [Finite βΓ] [Finite γΓ]
    {f : α → β × γ} (hf : ComputableInPolyTime ea (encodeProdList eb ec) f) :
    ComputableInPolyTime ea ec (fun x ↦ (f x).2) :=
  hf.comp (computableInPolyTime_snd eb ec)

private lemma pconst [Finite αΓ] (b : β) :
    ComputableInPolyTime ea eb (fun _ ↦ b) :=
  computableInPolyTime_const ea eb b

private lemma padd {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x + g x) :=
  (hf.prodMk hg).comp computableInPolyTime_add_unary

private lemma psub {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x - g x) :=
  (hf.prodMk hg).comp computableInPolyTime_sub_unary

private lemma pgetD {f : α → List Bool} {g : α → ℕ}
    (hf : ComputableInPolyTime ea (id : List Bool → List Bool) f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ (f x).getD (g x) false) :=
  (hf.prodMk hg).comp computableInPolyTime_list_getD

private lemma pappend {f g : α → List Bool}
    (hf : ComputableInPolyTime ea (id : List Bool → List Bool) f)
    (hg : ComputableInPolyTime ea (id : List Bool → List Bool) g) :
    ComputableInPolyTime ea (id : List Bool → List Bool) (fun x ↦ f x ++ g x) :=
  (hf.prodMk hg).comp computableInPolyTime_list_append

private lemma preplicate {f : α → ℕ} {g : α → Bool}
    (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea encodeBool g) :
    ComputableInPolyTime ea (id : List Bool → List Bool)
      (fun x ↦ List.replicate (f x) (g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_list_replicate

private lemma plen {f : α → List Bool}
    (hf : ComputableInPolyTime ea (id : List Bool → List Bool) f) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ (f x).length) :=
  hf.comp (computableInPolyTime_length (id : List Bool → List Bool))

private lemma encBinPoly :
    ComputableInPolyTime encodeBinaryNat (id : List Bool → List Bool) encodeBinaryNat :=
  (computableInPolyTime_id (id : List Bool → List Bool)).reencode fun _ ↦ rfl

private lemma natOfBitsPoly :
    ComputableInPolyTime (id : List Bool → List Bool) encodeBinaryNat natOfBits :=
  computableInPolyTime_stripTrailingFalse.reencode fun L ↦
    (stripTrailingFalse_eq_encodeBinaryNat L).symm

end PolyTimeHelpers

section BinaryNatArith

private lemma lt_two_pow_length_encodeBinaryNat (n : ℕ) :
    n < 2 ^ (encodeBinaryNat n).length := by
  simpa using natOfBits_lt_two_pow (encodeBinaryNat n)

private lemma length_encodeBinaryNat_le_of_lt_two_pow {n k : ℕ} (h : n < 2 ^ k) :
    (encodeBinaryNat n).length ≤ k := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · exact (length_encodeBinaryNat_le n).trans (Nat.log_lt_of_lt_pow hn h)

/-- Binary natural-number predecessor `n ↦ Nat.pred n` (with `Nat.pred 0 = 0`) is computable in
polynomial time under `Computability.encodeBinaryNat`. -/
theorem computableInPolyTime_pred_binary :
    ComputableInPolyTime encodeBinaryNat encodeBinaryNat Nat.pred :=
  (((computableInPolyTime_id encodeBinaryNat).prodMk (pconst 1)).comp
    computableInPolyTime_sub_binary).of_eq fun n ↦ by simp [Nat.pred_eq_sub_one]

private lemma computableInPolyTime_binary_of_unary :
    ComputableInPolyTime unaryUnit encodeBinaryNat id := by
  let encStep := encodeProdList (encodeProdList unaryUnit unaryUnit) (id : List Bool → List Bool)
  let step : (ℕ × ℕ) × List Bool → List Bool := fun q ↦ encodeBinaryNat (natOfBits q.2 + 1)
  have hstep : ComputableInPolyTime encStep (id : List Bool → List Bool) step :=
    (((psnd.comp natOfBitsPoly).prodMk (pconst 1)).comp
      computableInPolyTime_add_binary).comp encBinPoly
  have hinv : ∀ n k, iterUnary step (fun _ ↦ []) n k = encodeBinaryNat k := fun n k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [iterUnary_succ, ih]
      dsimp only [step]
      rw [natOfBits_encodeBinaryNat]
  have hiter := (computableInPolyTime_id unaryUnit).iterate_unary
    (pconst []) hstep Polynomial.X fun n j hj ↦ by
      rw [hinv n j, Polynomial.eval_X, length_unaryUnit]
      exact (length_encodeBinaryNat_le_of_lt_two_pow Nat.lt_two_pow_self).trans hj
  exact (hiter.comp natOfBitsPoly).of_eq fun n ↦ by
    dsimp only [Function.comp_apply, id_eq]
    rw [hinv n n, natOfBits_encodeBinaryNat]

/-- Mixed binary-unary truncated subtraction `(n, k) ↦ n - k` is computable in polynomial time
from `encodeProdList encodeBinaryNat unaryUnit` to `encodeBinaryNat`. -/
theorem computableInPolyTime_sub_binary_unary :
    ComputableInPolyTime (encodeProdList encodeBinaryNat unaryUnit) encodeBinaryNat
      (fun p ↦ p.1 - p.2) :=
  (pfst.prodMk (psnd.comp computableInPolyTime_binary_of_unary)).comp
    computableInPolyTime_sub_binary

private def packDivPair (k rem quot : ℕ) : List Bool :=
  let bs := encodeBinaryNat rem
  bs ++ List.replicate (k - bs.length) false ++ encodeBinaryNat quot

private def unpackDivRem (k : ℕ) (st : List Bool) : ℕ :=
  natOfBits ((List.range k).map fun i ↦ st.getD i false)

private def unpackDivQuot (k : ℕ) (st : List Bool) : ℕ :=
  natOfBits ((List.range (st.length - k)).map fun i ↦ st.getD (k + i) false)

private lemma unpackDivRem_pack (k rem quot : ℕ) (hrem : (encodeBinaryNat rem).length ≤ k) :
    unpackDivRem k (packDivPair k rem quot) = rem := by
  set bs := encodeBinaryNat rem
  set pad := List.replicate (k - bs.length) false
  have hpref_len : (bs ++ pad).length = k := by simp [pad, hrem]
  have hpref : ((List.range k).map fun i ↦ (packDivPair k rem quot).getD i false) = bs ++ pad := by
    refine List.ext_getElem (by simp [hpref_len]) fun i hi _ ↦ ?_
    simp only [List.length_map, List.length_range] at hi
    simp only [packDivPair, List.getElem_map, List.getElem_range, List.getD_eq_getElem?_getD]
    rw [List.getElem?_append_left (hpref_len.symm ▸ hi),
      List.getElem?_eq_getElem (hpref_len.symm ▸ hi), Option.getD_some]
  rw [unpackDivRem, hpref, natOfBits_append, natOfBits_replicate_false, mul_zero, add_zero,
    natOfBits_encodeBinaryNat]

private lemma unpackDivQuot_pack (k rem quot : ℕ) (hrem : (encodeBinaryNat rem).length ≤ k) :
    unpackDivQuot k (packDivPair k rem quot) = quot := by
  set bs := encodeBinaryNat rem
  set pad := List.replicate (k - bs.length) false
  set qbs := encodeBinaryNat quot
  have hpref_len : (bs ++ pad).length = k := by simp [pad, hrem]
  have htot : (packDivPair k rem quot).length - k = qbs.length := by
    rw [packDivPair, List.length_append]
    change (bs ++ pad).length + qbs.length - k = qbs.length
    rw [hpref_len]; omega
  have hmap :
      ((List.range ((packDivPair k rem quot).length - k)).map
        fun i ↦ (packDivPair k rem quot).getD (k + i) false) = qbs := by
    rw [htot]
    refine List.ext_getElem (by simp) fun i hi _ ↦ ?_
    simp only [List.length_map, List.length_range] at hi
    simp only [packDivPair, List.getElem_map, List.getElem_range, List.getD_eq_getElem?_getD]
    rw [List.getElem?_append_right (by rw [hpref_len]; omega), hpref_len,
      Nat.add_sub_cancel_left, List.getElem?_eq_getElem hi, Option.getD_some]
  rw [unpackDivQuot, hmap, natOfBits_encodeBinaryNat]

private def divStep : ((ℕ × ℕ) × ℕ) × List Bool → List Bool := fun q ↦
  let a := q.1.1.1
  let b := q.1.1.2
  let j := q.1.2
  let st := q.2
  if b = 0 then []
  else
    let k := (encodeBinaryNat b).length
    let rem := unpackDivRem k st
    let quot := unpackDivQuot k st
    let bit := (encodeBinaryNat a).reverse.getD j false
    let rem2 := rem + rem + (if bit then 1 else 0)
    let remNext := if b ≤ rem2 then rem2 - b else rem2
    let quotNext := if b ≤ rem2 then quot + quot + 1 else quot + quot
    packDivPair k remNext quotNext

private lemma iterUnary_divStep_eq (a b j : ℕ) (hb : b ≠ 0)
    (hj : j ≤ (encodeBinaryNat a).length) :
    iterUnary divStep (fun p ↦ List.replicate (encodeBinaryNat p.2).length false) (a, b) j =
      packDivPair (encodeBinaryNat b).length
        (natOfBits (((encodeBinaryNat a).reverse.take j).reverse) % b)
        (natOfBits (((encodeBinaryNat a).reverse.take j).reverse) / b) := by
  set r := (encodeBinaryNat a).reverse
  set k := (encodeBinaryNat b).length
  have hr_len : r.length = (encodeBinaryNat a).length := List.length_reverse
  have hb_pos : 0 < b := Nat.pos_of_ne_zero hb
  induction j with
  | zero => simp [packDivPair, k]
  | succ j ih =>
    have htake : r.take (j + 1) = r.take j ++ [r.getD j false] := by
      rw [List.take_add_one, List.getElem?_eq_getElem (by omega),
        List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
      rfl
    set vj := natOfBits ((r.take j).reverse)
    have hrem_lt : vj % b < b := Nat.mod_lt vj hb_pos
    have hrem_len : (encodeBinaryNat (vj % b)).length ≤ k :=
      length_encodeBinaryNat_le_of_lt_two_pow
        (hrem_lt.trans (lt_two_pow_length_encodeBinaryNat b))
    have hv1 :
        natOfBits ((r.take (j + 1)).reverse) = (if r.getD j false then 1 else 0) + 2 * vj := by
      rw [htake, List.reverse_append, List.reverse_singleton, List.singleton_append,
        natOfBits_cons]
    rw [iterUnary_succ, ih (by omega)]
    dsimp only [divStep]
    rw [ite_eq_right hb, unpackDivRem_pack k (vj % b) (vj / b) hrem_len,
      unpackDivQuot_pack k (vj % b) (vj / b) hrem_len, hv1]
    set rem2 := vj % b + vj % b + (if r.getD j false then 1 else 0)
    have hdiv_vj : b * (vj / b) + vj % b = vj := Nat.div_add_mod vj b
    have hval : (if r.getD j false then 1 else 0) + 2 * vj = b * (2 * (vj / b)) + rem2 := by
      dsimp only [rem2]; linarith
    have hrem2_lt : rem2 < 2 * b := by
      dsimp only [rem2]; split_ifs <;> omega
    by_cases hle : b ≤ rem2
    · have hdecomp : b * (2 * (vj / b) + 1) + (rem2 - b) =
          (if r.getD j false then 1 else 0) + 2 * vj := by
        rw [hval, mul_add, mul_one, add_assoc, Nat.add_sub_of_le hle]
      have hq : ((if r.getD j false then 1 else 0) + 2 * vj) / b = vj / b + vj / b + 1 := by
        rw [← hdecomp, Nat.mul_add_div hb_pos,
          Nat.div_eq_of_lt (by omega : rem2 - b < b)]
        omega
      have hr : ((if r.getD j false then 1 else 0) + 2 * vj) % b = rem2 - b := by
        rw [← hdecomp, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega : rem2 - b < b)]
      simp only [hle, ↓reduceIte, hq, hr]
      rfl
    · have hlt : rem2 < b := by omega
      have hq : ((if r.getD j false then 1 else 0) + 2 * vj) / b = vj / b + vj / b := by
        rw [hval, Nat.mul_add_div hb_pos, Nat.div_eq_of_lt hlt]; omega
      have hr : ((if r.getD j false then 1 else 0) + 2 * vj) % b = rem2 := by
        rw [hval, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
      simp only [hle, ↓reduceIte, hq, hr]
      rfl

/-- Binary natural-number Euclidean division `(a, b) ↦ a / b` (with `a / 0 = 0`) is computable in
polynomial time under `Computability.encodeBinaryNat`. -/
theorem computableInPolyTime_natDiv_binary :
    ComputableInPolyTime (encodeProdList encodeBinaryNat encodeBinaryNat) encodeBinaryNat
      (fun p ↦ p.1 / p.2) := by
  let enc := encodeProdList encodeBinaryNat encodeBinaryNat
  let encStep := encodeProdList (encodeProdList enc unaryUnit) (id : List Bool → List Bool)
  let init : ℕ × ℕ → List Bool := fun p ↦ List.replicate (encodeBinaryNat p.2).length false
  have hstep : ComputableInPolyTime encStep (id : List Bool → List Bool) divStep := by
    have hq := pid encStep
    have ha : ComputableInPolyTime encStep encodeBinaryNat (fun q ↦ q.1.1.1) :=
      pfst_of (pfst_of (pfst_of hq))
    have hb : ComputableInPolyTime encStep encodeBinaryNat (fun q ↦ q.1.1.2) :=
      psnd_of (pfst_of (pfst_of hq))
    have hj : ComputableInPolyTime encStep unaryUnit (fun q ↦ q.1.2) :=
      psnd_of (pfst_of hq)
    have hst : ComputableInPolyTime encStep (id : List Bool → List Bool) (fun q ↦ q.2) :=
      psnd_of hq
    have hk : ComputableInPolyTime encStep unaryUnit
        (fun q ↦ (encodeBinaryNat q.1.1.2).length) :=
      plen (hb.comp encBinPoly)
    have hrem : ComputableInPolyTime encStep encodeBinaryNat
        (fun q ↦ unpackDivRem (encodeBinaryNat q.1.1.2).length q.2) := by
      let encR := encodeProdList encStep unaryUnit
      have hr := pid encR
      have hbits := hk.build_bool_list (pgetD (psnd_of (pfst_of hr)) (psnd_of hr))
      exact hbits.comp natOfBitsPoly
    have hquot : ComputableInPolyTime encStep encodeBinaryNat
        (fun q ↦ unpackDivQuot (encodeBinaryNat q.1.1.2).length q.2) := by
      let encR := encodeProdList encStep unaryUnit
      have hr := pid encR
      have hbits := (psub (plen hst) hk).build_bool_list
        (pgetD (psnd_of (pfst_of hr)) (padd ((pfst_of hr).comp hk) (psnd_of hr)))
      exact hbits.comp natOfBitsPoly
    have hbit : ComputableInPolyTime encStep encodeBool
        (fun q ↦ (encodeBinaryNat q.1.1.1).reverse.getD q.1.2 false) :=
      pgetD ((ha.comp encBinPoly).comp computableInPolyTime_list_reverse) hj
    have hrem2 : ComputableInPolyTime encStep encodeBinaryNat
        (fun q ↦ unpackDivRem (encodeBinaryNat q.1.1.2).length q.2 +
          unpackDivRem (encodeBinaryNat q.1.1.2).length q.2 +
          (if (encodeBinaryNat q.1.1.1).reverse.getD q.1.2 false then 1 else 0)) :=
      (((hrem.prodMk hrem).comp computableInPolyTime_add_binary).prodMk
        (ComputableInPolyTime.ite hbit (pconst 1) (pconst 0))).comp computableInPolyTime_add_binary
    have hle : ComputableInPolyTime encStep encodeBool
        (fun q ↦ decide (q.1.1.2 ≤
          unpackDivRem (encodeBinaryNat q.1.1.2).length q.2 +
            unpackDivRem (encodeBinaryNat q.1.1.2).length q.2 +
            (if (encodeBinaryNat q.1.1.1).reverse.getD q.1.2 false then 1 else 0))) :=
      (hb.prodMk hrem2).comp computableInPolyTime_le_binary
    have hremNext := ComputableInPolyTime.ite hle
      ((hrem2.prodMk hb).comp computableInPolyTime_sub_binary) hrem2
    have htwiceQ := (hquot.prodMk hquot).comp computableInPolyTime_add_binary
    have hquotNext := ComputableInPolyTime.ite hle
      ((htwiceQ.prodMk (pconst 1)).comp computableInPolyTime_add_binary) htwiceQ
    have hremBs := hremNext.comp encBinPoly
    have hpad := preplicate (psub hk (plen hremBs)) (pconst false)
    have hquotBs := hquotNext.comp encBinPoly
    have hpack := pappend (pappend hremBs hpad) hquotBs
    have hb0 := (hb.prodMk (pconst 0)).comp computableInPolyTime_eq_binary
    exact (ComputableInPolyTime.ite hb0 (pconst []) hpack).of_eq fun q ↦ by
      simp only [Function.comp_apply, divStep, packDivPair]
      by_cases h : q.1.1.2 = 0 <;> simp [h]
  have hbound : ComputableInPolyTime enc unaryUnit (fun p ↦ (encodeBinaryNat p.1).length) :=
    plen (pfst.comp encBinPoly)
  have hinit : ComputableInPolyTime enc (id : List Bool → List Bool) init :=
    preplicate (plen (psnd.comp encBinPoly)) (pconst false)
  have hiter := hbound.iterate_unary hinit hstep Polynomial.X fun ⟨a, b⟩ j hj ↦ by
    rw [Polynomial.eval_X]
    simp only [enc, length_encodeProdList]
    by_cases hb0 : b = 0
    · subst hb0
      have hnil : ∀ m, iterUnary divStep init (a, 0) m = [] := fun m ↦ by
        induction m with
        | zero => simp [init]
        | succ m ihm =>
          rw [iterUnary_succ, ihm]
          simp [divStep]
      rw [hnil j, List.length_nil]
      exact Nat.zero_le _
    · rw [iterUnary_divStep_eq a b j hb0 hj]
      set k := (encodeBinaryNat b).length
      set v := natOfBits (((encodeBinaryNat a).reverse.take j).reverse)
      have hrem_len : (encodeBinaryNat (v % b)).length ≤ k :=
        length_encodeBinaryNat_le_of_lt_two_pow
          ((Nat.mod_lt v (Nat.pos_of_ne_zero hb0)).trans (lt_two_pow_length_encodeBinaryNat b))
      have hv_lt : v / b < 2 ^ (encodeBinaryNat a).length := by
        refine (Nat.div_le_self v b).trans_lt ?_
        have h1 := natOfBits_lt_two_pow (((encodeBinaryNat a).reverse.take j).reverse)
        have h2 : (((encodeBinaryNat a).reverse.take j).reverse).length ≤
            (encodeBinaryNat a).length := by simp
        exact h1.trans_le (Nat.pow_le_pow_right (by decide) h2)
      have hq_len : (encodeBinaryNat (v / b)).length ≤ (encodeBinaryNat a).length :=
        length_encodeBinaryNat_le_of_lt_two_pow hv_lt
      simp only [packDivPair, List.length_append, List.length_replicate]
      omega
  have hunpack : ComputableInPolyTime enc encodeBinaryNat
      (fun p ↦ unpackDivQuot (encodeBinaryNat p.2).length
        (iterUnary divStep init p (encodeBinaryNat p.1).length)) := by
    let encU := encodeProdList enc unaryUnit
    have hu := pid encU
    have hk_enc : ComputableInPolyTime enc unaryUnit (fun p ↦ (encodeBinaryNat p.2).length) :=
      plen (psnd.comp encBinPoly)
    have hbits := (psub (plen hiter) hk_enc).build_bool_list
      (pgetD ((pfst_of hu).comp hiter) (padd ((pfst_of hu).comp hk_enc) (psnd_of hu)))
    exact hbits.comp natOfBitsPoly
  refine (ComputableInPolyTime.ite ((psnd.prodMk (pconst 0)).comp computableInPolyTime_eq_binary)
    (pconst 0) hunpack).of_eq fun ⟨a, b⟩ ↦ ?_
  dsimp only [Function.comp_apply]
  by_cases hb0 : b = 0
  · subst hb0; simp
  · have hrem_len : (encodeBinaryNat (a % b)).length ≤ (encodeBinaryNat b).length :=
      length_encodeBinaryNat_le_of_lt_two_pow
        ((Nat.mod_lt a (Nat.pos_of_ne_zero hb0)).trans (lt_two_pow_length_encodeBinaryNat b))
    rw [iterUnary_divStep_eq a b (encodeBinaryNat a).length hb0 le_rfl]
    have htake_all : (((encodeBinaryNat a).reverse.take (encodeBinaryNat a).length).reverse) =
        encodeBinaryNat a := by
      rw [← List.length_reverse (as := encodeBinaryNat a), List.take_length,
        List.reverse_reverse]
    rw [htake_all, natOfBits_encodeBinaryNat,
      unpackDivQuot_pack (encodeBinaryNat b).length (a % b) (a / b) hrem_len]
    simp [hb0]

/-- Mixed binary-unary integer division `(n, d) ↦ n / d` (with `n / 0 = 0`) is computable in
polynomial time from `encodeProdList encodeBinaryNat unaryUnit` to `encodeBinaryNat`. -/
theorem computableInPolyTime_natDiv_binary_unary :
    ComputableInPolyTime (encodeProdList encodeBinaryNat unaryUnit) encodeBinaryNat
      (fun p ↦ p.1 / p.2) :=
  (pfst.prodMk (psnd.comp computableInPolyTime_binary_of_unary)).comp
    computableInPolyTime_natDiv_binary

private lemma choose_le_succ_pow (n s : ℕ) : n.choose s ≤ (n + 1) ^ s := by
  induction s with
  | zero => simp
  | succ s ih =>
    have hrec := Nat.choose_succ_right_eq n s
    calc
      n.choose (s + 1) ≤ n.choose (s + 1) * (s + 1) :=
        Nat.le_mul_of_pos_right _ (Nat.succ_pos s)
      _ = n.choose s * (n - s) := hrec
      _ ≤ (n + 1) ^ s * (n + 1) := Nat.mul_le_mul ih (by omega)
      _ = (n + 1) ^ (s + 1) := (pow_succ (n + 1) s).symm

/-- Mixed binary-unary binomial coefficient `(n, k) ↦ n.choose k` is computable in polynomial
time from `encodeProdList encodeBinaryNat unaryUnit` to `encodeBinaryNat`. -/
theorem computableInPolyTime_choose_binary_unary :
    ComputableInPolyTime (encodeProdList encodeBinaryNat unaryUnit) encodeBinaryNat
      (fun p ↦ p.1.choose p.2) := by
  let enc := encodeProdList encodeBinaryNat unaryUnit
  let encStep := encodeProdList (encodeProdList enc unaryUnit) (id : List Bool → List Bool)
  let step : ((ℕ × ℕ) × ℕ) × List Bool → List Bool := fun q ↦
    encodeBinaryNat ((natOfBits q.2 * (q.1.1.1 - q.1.2)) / (q.1.2 + 1))
  have hstep : ComputableInPolyTime encStep (id : List Bool → List Bool) step := by
    have hq := pid encStep
    have hsub := ((pfst_of (pfst_of (pfst_of hq))).prodMk (psnd_of (pfst_of hq))).comp
      computableInPolyTime_sub_binary_unary
    have hmul := ((psnd_of hq).comp natOfBitsPoly |>.prodMk hsub).comp
      computableInPolyTime_mul_binary
    have hs1 := padd (psnd_of (pfst_of hq)) (pconst 1)
    exact ((hmul.prodMk hs1).comp computableInPolyTime_natDiv_binary_unary).comp encBinPoly
  have hinv : ∀ (p : ℕ × ℕ) (s : ℕ),
      iterUnary step (fun _ ↦ encodeBinaryNat 1) p s = encodeBinaryNat (p.1.choose s) := by
    intro ⟨n, _⟩ s
    induction s with
    | zero => simp
    | succ s ih =>
      rw [iterUnary_succ, ih]
      dsimp only [step]
      rw [natOfBits_encodeBinaryNat, ← Nat.choose_succ_right_eq n s,
        Nat.mul_div_cancel _ (Nat.succ_pos s)]
  have hiter := psnd.iterate_unary (ea := enc) (pconst (encodeBinaryNat 1)) hstep
    (Polynomial.X ^ 2 + Polynomial.C 1) fun ⟨n, k⟩ s hs ↦ by
      rw [hinv (n, k) s]
      set m := (encodeBinaryNat n).length
      have hn1 : n + 1 ≤ 2 ^ m := lt_two_pow_length_encodeBinaryNat n
      have hch_lt : n.choose s < 2 ^ (m * s + 1) := by
        calc
          n.choose s ≤ (n + 1) ^ s := choose_le_succ_pow n s
          _ ≤ (2 ^ m) ^ s := Nat.pow_le_pow_left hn1 s
          _ = 2 ^ (m * s) := (pow_mul 2 m s).symm
          _ < 2 ^ (m * s + 1) := Nat.pow_lt_pow_right Nat.one_lt_two (Nat.lt_succ_self _)
      have hlen_le := length_encodeBinaryNat_le_of_lt_two_pow hch_lt
      have hms : m * s ≤ (m + k) ^ 2 := by
        have hmk : s ≤ m + k := by omega
        nlinarith
      simp only [enc, length_encodeProdList, length_unaryUnit, Polynomial.eval_add,
        Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C]
      change (encodeBinaryNat (n.choose s)).length ≤ (m + k) ^ 2 + 1
      omega
  exact (hiter.comp natOfBitsPoly).of_eq fun ⟨n, k⟩ ↦ by
    dsimp only [Function.comp_apply]
    rw [hinv (n, k) k, natOfBits_encodeBinaryNat]

/-- Concrete non-vacuity witness bundling binomial evaluation `(10 : ℕ).choose 3 = 120` with
polynomial-time binary-unary binomial computability. -/
theorem exists_binaryNatArith_witness :
    (10 : ℕ).choose 3 = 120 ∧
      ComputableInPolyTime (encodeProdList encodeBinaryNat unaryUnit) encodeBinaryNat
        (fun p ↦ p.1.choose p.2) :=
  ⟨by decide, computableInPolyTime_choose_binary_unary⟩

end BinaryNatArith

end Computability

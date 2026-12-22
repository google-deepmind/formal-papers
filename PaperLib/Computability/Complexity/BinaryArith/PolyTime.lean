module

public import PaperLib.Computability.Complexity.BinaryArith.Basic
public import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine

import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition

/-!
# Polynomial-Time Framed List Operations and Binary `ℕ` / `ℤ` Arithmetic

Polynomial-time (`Computability.ComputableInPolyTime`) arithmetic library under standard Lean axioms
over `encodeFramedBoolLists`, `encodeBinaryNat`, `encodeBinaryInt`, `encodeBinaryNatList`, and
`encodeBinaryIntList`, built solely from `ArrayMachine` combinators (`iterate_unary`,
`build_bool_list`, `build_flatMap_bool`, `count_lt`, `exists_lt`, `forall_lt`).

## Main declarations

- **Framed bitstring list primitives**: `computableInPolyTime_framedBoolLists_length`,
  `computableInPolyTime_framedBoolLists_getD`, `computableInPolyTime_framedBoolLists_append`,
  `computableInPolyTime_framedBoolLists_cons`, `computableInPolyTime_framedBoolLists_build`.
- **Binary `ℕ` arithmetic**: `computableInPolyTime_unaryUnit_to_binaryNat`,
  `computableInPolyTime_binaryNat_isZero`, `computableInPolyTime_binaryNat_bitLen`,
  `computableInPolyTime_binaryNat_eq`, `computableInPolyTime_binaryNat_le`,
  `computableInPolyTime_binaryNat_lt`, `computableInPolyTime_binaryNat_add`,
  `computableInPolyTime_binaryNat_sub`, `computableInPolyTime_binaryNat_mul`,
  `computableInPolyTime_binaryNat_mod_unary_pos`, `computableInPolyTime_binaryNat_min_unary`,
  `computableInPolyTime_binaryNat_shiftLeft_unary`.
- **Binary `ℤ` arithmetic**: `computableInPolyTime_int_ofNat`,
  `computableInPolyTime_int_natAbs`, `computableInPolyTime_int_isNeg`,
  `computableInPolyTime_binaryInt_neg`, `computableInPolyTime_binaryInt_eq`,
  `computableInPolyTime_binaryInt_le`, `computableInPolyTime_binaryInt_lt`,
  `computableInPolyTime_binaryInt_add`, `computableInPolyTime_binaryInt_sub`,
  `computableInPolyTime_binaryInt_mul`.
- **Binary `List ℕ` & `List ℤ` operations**: `computableInPolyTime_binaryNatList_length`,
  `_getD`, `_sum`, `_prod`; `computableInPolyTime_binaryIntList_length`, `_getD`, `_sum`, `_prod`,
  `_minD`, `_maxD`.
- **Concrete witnesses**: `inP_binaryInt_nonneg`, `exists_binaryInt_nonneg_witness`,
  `binaryIntList_arith_witness`.

## References

* Richard Mandel, Alexander Ushakov, *The Diophantine problem for systems of algebraic equations
  with exponents*, arXiv:2210.00086 (2022) (source licensed under CC BY 4.0).
-/

public section

namespace Computability

/-! ### Private Combinator Shorthands and Encoding Bridges -/

section Helpers
variable {α β γ αΓ βΓ γΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ} {ec : γ → List γΓ}

private lemma pfst [Finite αΓ] [Finite βΓ] :
    ComputableInPolyTime (encodeProdList ea eb) ea Prod.fst := computableInPolyTime_fst ea eb

private lemma psnd [Finite αΓ] [Finite βΓ] :
    ComputableInPolyTime (encodeProdList ea eb) eb Prod.snd := computableInPolyTime_snd ea eb

private lemma pconst [Finite αΓ] (b : β) : ComputableInPolyTime ea eb (fun _ ↦ b) :=
  computableInPolyTime_const ea eb b

private lemma padd {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x + g x) :=
  (hf.prodMk hg).comp computableInPolyTime_add_unary

private lemma pmul {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x * g x) :=
  (hf.prodMk hg).comp computableInPolyTime_mul_unary

private lemma psub {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x - g x) :=
  (hf.prodMk hg).comp computableInPolyTime_sub_unary

private lemma pdiv {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x / g x) :=
  (hf.prodMk hg).comp computableInPolyTime_div_unary

private lemma pmod {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x % g x) :=
  (hf.prodMk hg).comp computableInPolyTime_mod_unary

private lemma peq {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x = g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_eq_unary

private lemma ple {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x ≤ g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_le_unary

private lemma plt {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x < g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_lt_unary

private lemma pgetD {f : α → List Bool} {g : α → ℕ} (hf : ComputableInPolyTime ea id f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ (f x).getD (g x) false) :=
  (hf.prodMk hg).comp computableInPolyTime_list_getD

private lemma phead {f : α → List Bool} (hf : ComputableInPolyTime ea id f) :
    ComputableInPolyTime ea encodeBool (fun x ↦ (f x).headD false) :=
  hf.comp computableInPolyTime_list_headD

private lemma ptail {f : α → List Bool} (hf : ComputableInPolyTime ea id f) :
    ComputableInPolyTime ea id (fun x ↦ (f x).tail) :=
  hf.comp computableInPolyTime_list_tail

private lemma plen {f : α → List Bool} (hf : ComputableInPolyTime ea id f) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ (f x).length) :=
  hf.comp (computableInPolyTime_length (id : List Bool → List Bool))

private lemma papp {f g : α → List Bool} (hf : ComputableInPolyTime ea id f)
    (hg : ComputableInPolyTime ea id g) :
    ComputableInPolyTime ea id (fun x ↦ f x ++ g x) :=
  (hf.prodMk hg).comp computableInPolyTime_list_append

private lemma pcons {b : α → Bool} {f : α → List Bool} (hb : ComputableInPolyTime ea encodeBool b)
    (hf : ComputableInPolyTime ea id f) :
    ComputableInPolyTime ea id (fun x ↦ b x :: f x) :=
  (hb.prodMk hf).comp computableInPolyTime_list_cons

private lemma prev {f : α → List Bool} (hf : ComputableInPolyTime ea id f) :
    ComputableInPolyTime ea id (fun x ↦ (f x).reverse) :=
  hf.comp computableInPolyTime_list_reverse

private lemma prepl {n : α → ℕ} {b : α → Bool} (hn : ComputableInPolyTime ea unaryUnit n)
    (hb : ComputableInPolyTime ea encodeBool b) :
    ComputableInPolyTime ea id (fun x ↦ List.replicate (n x) (b x)) :=
  (hn.prodMk hb).comp computableInPolyTime_list_replicate

private lemma pbit {b : α → Bool} (hb : ComputableInPolyTime ea encodeBool b) :
    ComputableInPolyTime ea id (fun x ↦ [b x]) :=
  hb.comp computableInPolyTime_list_encodeBool_to_list

private lemma pxor {a b : α → Bool} (ha : ComputableInPolyTime ea encodeBool a)
    (hb : ComputableInPolyTime ea encodeBool b) :
    ComputableInPolyTime ea encodeBool (fun x ↦ xor (a x) (b x)) :=
  (ha.beq_bool hb).not.of_eq fun x ↦ by cases a x <;> cases b x <;> rfl

private lemma to_raw {f : α → β} (hf : ComputableInPolyTime ea eb f) :
    ComputableInPolyTime ea (id : List βΓ → List βΓ) (fun x ↦ eb (f x)) := by
  rcases computableInPolyTime_iff.mp hf with ⟨M⟩
  exact computableInPolyTime_iff.mpr ⟨{ M with outputsFun := fun a ↦ M.outputsFun a }⟩

private lemma of_raw {f : α → β}
    (hf : ComputableInPolyTime ea (id : List βΓ → List βΓ) (fun x ↦ eb (f x))) :
    ComputableInPolyTime ea eb f := by
  rcases computableInPolyTime_iff.mp hf with ⟨M⟩
  exact computableInPolyTime_iff.mpr ⟨{ M with outputsFun := fun a ↦ M.outputsFun a }⟩

private lemma lift_in {eb' : β → List αΓ} {g : β → γ} {f : α → β}
    (hg : ComputableInPolyTime eb' ec g) (heq : ∀ x, ea x = eb' (f x)) :
    ComputableInPolyTime ea ec (g ∘ f) := by
  rcases computableInPolyTime_iff.mp hg with ⟨M⟩
  exact computableInPolyTime_iff.mpr
    ⟨{ M with outputsFun := fun a ↦ by simpa [heq a] using M.outputsFun (f a) }⟩

private lemma take_add_one_eq_append_getD {ι : Type*} (l : List ι) (d : ι) {k : ℕ}
    (hk : k < l.length) : l.take (k + 1) = l.take k ++ [l.getD k d] := by
  rw [List.take_add_one, List.getElem?_eq_getElem hk, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem hk]
  rfl

private lemma list_map_range_getD_self (l : List Bool) :
    (List.range l.length).map (fun i ↦ l.getD i false) = l := by
  refine List.ext_getElem (by simp) fun i hi _ ↦ ?_
  simp only [List.length_map, List.length_range] at hi
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]

private lemma computableInPolyTime_listBool_eq :
    ComputableInPolyTime (encodeProdList (id : List Bool → List Bool) (id : List Bool → List Bool))
      encodeBool (fun p ↦ decide (p.1 = p.2)) := by
  let enc := encodeProdList (id : List Bool → List Bool) (id : List Bool → List Bool)
  have h1 : ComputableInPolyTime enc (id : List Bool → List Bool) Prod.fst := pfst
  have h2 : ComputableInPolyTime enc (id : List Bool → List Bool) Prod.snd := psnd
  have hlen := peq (plen h1) (plen h2)
  have hbits := (plen h1).forall_lt
    ((pgetD (pfst.comp h1) psnd).beq_bool (pgetD (pfst.comp h2) psnd))
  refine (hlen.and hbits).of_eq fun ⟨a, b⟩ ↦ ?_
  by_cases h : a = b
  · subst h; simp
  · rw [decide_eq_false h, Bool.and_eq_false_iff]
    by_cases hl : a.length = b.length
    · right
      simp only [List.all_eq_false, List.mem_range]
      by_contra hall
      push Not at hall
      apply h
      refine List.ext_getElem hl fun i hi _ ↦ ?_
      have := hall i hi
      simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi,
        List.getElem?_eq_getElem (hl ▸ hi)] using this
    · left; simp [hl]

end Helpers

/-! ### Section 1: Polynomial-Time Primitives on `encodeFramedBoolLists` -/

/-- Computing `List.length` on `encodeFramedBoolLists` is polynomial-time computable. -/
theorem computableInPolyTime_framedBoolLists_length :
    ComputableInPolyTime encodeFramedBoolLists unaryUnit List.length := by
  have hraw : ComputableInPolyTime encodeFramedBoolLists (id : List Bool → List Bool)
      encodeFramedBoolLists := to_raw (computableInPolyTime_id encodeFramedBoolLists)
  have hB := pdiv (plen hraw) (pconst 2)
  have hP := (pgetD (pfst.comp hraw) (pmul (pconst 2) psnd)).not
  exact (hB.count_lt hP).of_eq fun ls ↦ by
    dsimp only [Function.comp_apply]
    rw [← framedDelimCount_def, framedDelimCount_encodeFramedBoolLists_half_len]

/-- Indexed element lookup `(ls, i) ↦ ls.getD i []` on `encodeFramedBoolLists` is polynomial-time
computable. -/
theorem computableInPolyTime_framedBoolLists_getD :
    ComputableInPolyTime (encodeProdList encodeFramedBoolLists unaryUnit)
      (id : List Bool → List Bool) (fun p ↦ p.1.getD p.2 []) := by
  let enc := encodeProdList encodeFramedBoolLists unaryUnit
  let enc1 := encodeProdList enc unaryUnit
  have hL0 : ComputableInPolyTime enc (id : List Bool → List Bool)
      (fun p : List (List Bool) × ℕ ↦ encodeFramedBoolLists p.1) :=
    pfst.comp (to_raw (computableInPolyTime_id encodeFramedBoolLists))
  have hB := pdiv (plen hL0) (pconst 2)
  have hL1 : ComputableInPolyTime enc1 (id : List Bool → List Bool)
      (fun q : (List (List Bool) × ℕ) × ℕ ↦ encodeFramedBoolLists q.1.1) := pfst.comp hL0
  have hidx1 : ComputableInPolyTime enc1 unaryUnit
      (fun q : (List (List Bool) × ℕ) × ℕ ↦ q.1.2) := pfst.comp psnd
  have hp1 : ComputableInPolyTime enc1 unaryUnit (fun q : (List (List Bool) × ℕ) × ℕ ↦ q.2) := psnd
  have hdelim : ComputableInPolyTime enc1 unaryUnit
      (fun q : (List (List Bool) × ℕ) × ℕ ↦ framedDelimCount (encodeFramedBoolLists q.1.1) q.2) :=
    (hp1.count_lt (pgetD (pfst.comp hL1) (pmul (pconst 2) psnd)).not).of_eq fun q ↦ by
      dsimp only [Function.comp_apply]
      rw [← framedDelimCount_def]
  have hcond := (pgetD hL1 (pmul (pconst 2) hp1)).and (peq hdelim hidx1)
  have hchunk := ComputableInPolyTime.ite hcond
    (pbit (pgetD hL1 (padd (pmul (pconst 2) hp1) (pconst 1)))) (pconst [])
  exact (hB.build_flatMap_bool hchunk).of_eq fun ⟨ls, idx⟩ ↦
    framedGetD_encodeFramedBoolLists ls idx

/-- Appending two framed bitstring lists `(ls₁, ls₂) ↦ ls₁ ++ ls₂` is polynomial-time computable. -/
theorem computableInPolyTime_framedBoolLists_append :
    ComputableInPolyTime (encodeProdList encodeFramedBoolLists encodeFramedBoolLists)
      encodeFramedBoolLists (fun p ↦ p.1 ++ p.2) :=
  (computableInPolyTime_map (Sum.elim id id : Bool ⊕ Bool → Bool)).reencode fun ⟨_, _⟩ ↦ by
    simp [encodeProdList_apply, Function.comp_def]

private def encodeFramedSingle (l : List Bool) : List Bool :=
  l.flatMap (fun b ↦ [true, b]) ++ [false, false]

private lemma computableInPolyTime_encodeFramedSingle :
    ComputableInPolyTime (id : List Bool → List Bool) (id : List Bool → List Bool)
      encodeFramedSingle := by
  have hbody := (plen (computableInPolyTime_id (id : List Bool → List Bool))).build_flatMap_bool
    (pcons (pconst true) (pbit (pgetD pfst psnd)))
  refine (papp hbody (pconst [false, false])).of_eq fun l ↦ ?_
  simp only [encodeFramedSingle]
  congr 1
  have h := congrArg (fun xs ↦ xs.flatMap fun b ↦ [true, b]) (list_map_range_getD_self l)
  simpa [List.flatMap_map] using h

/-- Prepending a bitstring `(l, ls) ↦ l :: ls` under `encodeFramedBoolLists` is polynomial-time
computable. -/
theorem computableInPolyTime_framedBoolLists_cons :
    ComputableInPolyTime (encodeProdList (id : List Bool → List Bool) encodeFramedBoolLists)
      encodeFramedBoolLists (fun p ↦ p.1 :: p.2) := by
  let enc := encodeProdList (id : List Bool → List Bool) encodeFramedBoolLists
  have h1 : ComputableInPolyTime enc (id : List Bool → List Bool)
      (fun p : List Bool × List (List Bool) ↦ encodeFramedSingle p.1) :=
    pfst.comp computableInPolyTime_encodeFramedSingle
  have h2 : ComputableInPolyTime enc (id : List Bool → List Bool)
      (fun p : List Bool × List (List Bool) ↦ encodeFramedBoolLists p.2) :=
    psnd.comp (to_raw (computableInPolyTime_id encodeFramedBoolLists))
  exact of_raw ((papp h1 h2).of_eq fun ⟨l, ls⟩ ↦ by
    simp [encodeFramedSingle, encodeFramedBoolLists_cons])

/-- Building a framed encoded list `x ↦ encodeFramedBoolLists ((List.range (bound x)).map ...)` in
polynomial time from polynomial-time `bound` and element generator `f`. -/
theorem computableInPolyTime_framedBoolLists_build {α αΓ : Type} {ea : α → List αΓ}
    {bound : α → ℕ} {f : α × ℕ → List Bool}
    (hbound : ComputableInPolyTime ea unaryUnit bound)
    (hf : ComputableInPolyTime (encodeProdList ea unaryUnit) (id : List Bool → List Bool) f) :
    ComputableInPolyTime ea (id : List Bool → List Bool)
      (fun x ↦ encodeFramedBoolLists ((List.range (bound x)).map fun i ↦ f (x, i))) :=
  (hbound.build_flatMap_bool (hf.comp computableInPolyTime_encodeFramedSingle)).of_eq fun x ↦ by
    rw [encodeFramedBoolLists_def, List.flatMap_map]
    rfl

/-! ### Section 2: Polynomial-Time Binary `ℕ` Arithmetic -/

private lemma computableInPolyTime_trimTrailingFalse :
    ComputableInPolyTime (id : List Bool → List Bool) (id : List Bool → List Bool)
      trimTrailingFalse := by
  let step : (List Bool × ℕ) × List Bool → List Bool :=
    fun p ↦ if p.1.1.getD p.1.2 false then List.replicate (p.1.2 + 1) true else p.2
  have hinv : ∀ L k, iterUnary step (fun _ ↦ []) L k = List.replicate (effBitLenAux L k) true := by
    intro L k
    induction k with
    | zero => simp [effBitLenAux_zero]
    | succ k ih =>
      rw [iterUnary_succ, ih]
      simp only [step, effBitLenAux_succ]
      split_ifs <;> rfl
  have hstep : ComputableInPolyTime
      (encodeProdList (encodeProdList (id : List Bool → List Bool) unaryUnit)
        (id : List Bool → List Bool))
      (id : List Bool → List Bool) step :=
    ComputableInPolyTime.ite (pgetD (pfst.comp pfst) (pfst.comp psnd))
      (prepl (padd (pfst.comp psnd) (pconst 1)) (pconst true)) psnd
  have heff : ComputableInPolyTime (id : List Bool → List Bool) unaryUnit
      (fun L ↦ effBitLenAux L L.length) := by
    have hiter := (plen (computableInPolyTime_id (id : List Bool → List Bool))).iterate_unary
      (pconst []) hstep Polynomial.X fun L j hj ↦ by
        rw [hinv L j, List.length_replicate]
        exact (effBitLenAux_le L j).trans (by simpa using hj)
    exact (plen hiter).of_eq fun L ↦ by
      dsimp only [Function.comp_apply, id_eq]
      rw [hinv L L.length, List.length_replicate]
  exact (heff.build_bool_list (pgetD pfst psnd)).of_eq fun L ↦ (trimTrailingFalse_def L).symm

/-- Zero test `n ↦ decide (n = 0)` on `encodeBinaryNat` is polynomial-time computable. -/
theorem computableInPolyTime_binaryNat_isZero :
    ComputableInPolyTime encodeBinaryNat encodeBool (fun n ↦ decide (n = 0)) :=
  (peq (computableInPolyTime_length encodeBinaryNat) (pconst 0)).of_eq fun n ↦ by
    simp only [length_encodeBinaryNat_eq_zero_iff]

/-- Bit-length function `n ↦ (encodeBinaryNat n).length` in unary is polynomial-time computable. -/
theorem computableInPolyTime_binaryNat_bitLen :
    ComputableInPolyTime encodeBinaryNat unaryUnit (fun n ↦ (encodeBinaryNat n).length) :=
  computableInPolyTime_length encodeBinaryNat

/-- Equality test `(a, b) ↦ decide (a = b)` on `encodeBinaryNat` is polynomial-time computable. -/
theorem computableInPolyTime_binaryNat_eq :
    ComputableInPolyTime (encodeProdList encodeBinaryNat encodeBinaryNat) encodeBool
      (fun p ↦ decide (p.1 = p.2)) :=
  (((pfst.comp (to_raw (computableInPolyTime_id encodeBinaryNat))).prodMk
    (psnd.comp (to_raw (computableInPolyTime_id encodeBinaryNat)))).comp
      computableInPolyTime_listBool_eq).of_eq fun ⟨a, b⟩ ↦ by
    simp [encodeBinaryNat_injective.eq_iff]

private def rawBinLt (A B : List Bool) : Bool :=
  (List.range (A.length + B.length)).any fun i ↦
    !(A.getD i false) && B.getD i false &&
      (List.range (A.length + B.length)).all fun j ↦
        decide (j ≤ i) || (A.getD j false == B.getD j false)

private lemma rawBinLt_eq (A B : List Bool) :
    rawBinLt A B = decide (evalBits A < evalBits B) := by
  rw [Bool.eq_iff_iff, decide_eq_true_eq, evalBits_lt_iff_exists_msb_diff]
  simp only [rawBinLt, List.any_eq_true, List.mem_range, Bool.and_eq_true, Bool.not_eq_true',
    List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq]
  constructor
  · rintro ⟨i, hi, ⟨h1, h2⟩, h3⟩
    exact ⟨i, hi, h1, h2, fun j hj hij ↦ (h3 j hj).resolve_left (by omega)⟩
  · rintro ⟨i, hi, h1, h2, h3⟩
    exact ⟨i, hi, ⟨h1, h2⟩,
      fun j hj ↦ if hle : j ≤ i then Or.inl hle else Or.inr (h3 j hj (by omega))⟩

private lemma computableInPolyTime_rawBinLt :
    ComputableInPolyTime (encodeProdList (id : List Bool → List Bool) (id : List Bool → List Bool))
      encodeBool (fun p ↦ rawBinLt p.1 p.2) := by
  let enc := encodeProdList (id : List Bool → List Bool) (id : List Bool → List Bool)
  have hA : ComputableInPolyTime enc (id : List Bool → List Bool) Prod.fst := pfst
  have hB : ComputableInPolyTime enc (id : List Bool → List Bool) Prod.snd := psnd
  have hL := padd (plen hA) (plen hB)
  have hall := (pfst.comp hL).forall_lt
    ((ple psnd (pfst.comp psnd)).or
      ((pgetD ((pfst.comp pfst).comp hA) psnd).beq_bool
        (pgetD ((pfst.comp pfst).comp hB) psnd)))
  have hbody := ((pgetD (pfst.comp hA) psnd).not.and (pgetD (pfst.comp hB) psnd)).and hall
  exact hL.exists_lt hbody

/-- Strict comparison `(a, b) ↦ decide (a < b)` on `encodeBinaryNat` is polynomial-time
computable. -/
theorem computableInPolyTime_binaryNat_lt :
    ComputableInPolyTime (encodeProdList encodeBinaryNat encodeBinaryNat) encodeBool
      (fun p ↦ decide (p.1 < p.2)) :=
  (((pfst.comp (to_raw (computableInPolyTime_id encodeBinaryNat))).prodMk
    (psnd.comp (to_raw (computableInPolyTime_id encodeBinaryNat)))).comp
      computableInPolyTime_rawBinLt).of_eq fun ⟨a, b⟩ ↦ by
    simp [rawBinLt_eq]

/-- Non-strict comparison `(a, b) ↦ decide (a ≤ b)` on `encodeBinaryNat` is polynomial-time
computable. -/
theorem computableInPolyTime_binaryNat_le :
    ComputableInPolyTime (encodeProdList encodeBinaryNat encodeBinaryNat) encodeBool
      (fun p ↦ decide (p.1 ≤ p.2)) :=
  ((psnd.prodMk pfst).comp computableInPolyTime_binaryNat_lt).not.of_eq fun ⟨a, b⟩ ↦ by
    by_cases h : a ≤ b <;> simp [h]; omega

private lemma fullAdd_bit (x y c : Bool) :
    (if xor (xor x y) c then 1 else 0) +
      2 * (if (x && y) || (c && (x || y)) then 1 else 0) =
    (if x then 1 else 0) + (if y then 1 else 0) + (if c then 1 else 0) := by
  cases x <;> cases y <;> cases c <;> decide

private lemma fullSub_bit (x y brw : Bool) :
    (if xor (xor x y) brw then 1 else 0) + (if y then 1 else 0) + (if brw then 1 else 0) =
    (if x then 1 else 0) + 2 * (if (!x && (y || brw)) || (y && brw) then 1 else 0) := by
  cases x <;> cases y <;> cases brw <;> decide

private def rawBinAddStep : ((List Bool × List Bool) × ℕ) × List Bool → List Bool := fun p ↦
  let c := p.2.headD false
  let x := p.1.1.1.getD p.1.2 false
  let y := p.1.1.2.getD p.1.2 false
  ((x && y) || (c && (x || y))) :: xor (xor x y) c :: p.2.tail

private def rawBinAdd (A B : List Bool) : List Bool :=
  trimTrailingFalse (iterUnary rawBinAddStep (fun _ ↦ [false]) (A, B)
    (A.length + B.length + 1)).tail.reverse

private lemma rawBinAdd_inv (A B : List Bool) (k : ℕ) :
    ∃ (c : Bool) (bits : List Bool),
      iterUnary rawBinAddStep (fun _ ↦ [false]) (A, B) k = c :: bits.reverse ∧
      bits.length = k ∧
      evalBits bits + (if c then 2 ^ k else 0) = evalBits A % 2 ^ k + evalBits B % 2 ^ k := by
  induction k with
  | zero => exact ⟨false, [], iterUnary_zero _ _ _, rfl, by simp [Nat.mod_one]⟩
  | succ k ih =>
    rcases ih with ⟨c, bits, hst, hlen, hsum⟩
    let x := A.getD k false
    let y := B.getD k false
    let s := xor (xor x y) c
    let c' := (x && y) || (c && (x || y))
    refine ⟨c', bits ++ [s], ?_, by simp [hlen], ?_⟩
    · rw [iterUnary_succ, hst]; simp [rawBinAddStep, x, y, s, c']
    · have hmul : ((if s then 1 else 0) + 2 * (if c' then 1 else 0)) * 2 ^ k =
          ((if x then 1 else 0) + (if y then 1 else 0) + (if c then 1 else 0)) * 2 ^ k :=
        congrArg (· * 2 ^ k) (fullAdd_bit x y c)
      have hi : ∀ b : Bool, (if b then 2 ^ k else 0) = (if b then 1 else 0) * 2 ^ k := fun b ↦ by
        cases b <;> simp
      have hi2 : (if c' then 2 * 2 ^ k else 0) = 2 * (if c' then 1 else 0) * 2 ^ k := by
        cases c' <;> simp
      rw [evalBits_append, hlen, evalBits_mod_two_pow_succ A k, evalBits_mod_two_pow_succ B k]
      simp only [evalBits_cons, evalBits_nil, mul_zero, add_zero, pow_succ']
      rw [hi c] at hsum
      rw [hi (A.getD k false), hi (B.getD k false), hi2]
      linarith

private lemma rawBinAdd_eq (A B : List Bool) :
    rawBinAdd A B = encodeBinaryNat (evalBits A + evalBits B) := by
  set M := A.length + B.length + 1
  rcases rawBinAdd_inv A B M with ⟨c, bits, hst, _, hsum⟩
  have ha : evalBits A < 2 ^ (A.length + B.length) :=
    lt_of_lt_of_le (evalBits_lt_two_pow A) (Nat.pow_le_pow_right (by decide) (by omega))
  have hb : evalBits B < 2 ^ (A.length + B.length) :=
    lt_of_lt_of_le (evalBits_lt_two_pow B) (Nat.pow_le_pow_right (by decide) (by omega))
  have hM : 2 ^ M = 2 ^ (A.length + B.length) + 2 ^ (A.length + B.length) := by
    simp only [M, pow_succ']; omega
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hsum
  have hc : c = false := by
    cases c
    · rfl
    · simp only [↓reduceIte] at hsum; omega
  rw [hc] at hsum
  simp only [Bool.false_eq_true, ↓reduceIte, add_zero] at hsum
  rw [rawBinAdd, hst, List.tail_cons, List.reverse_reverse,
    trimTrailingFalse_eq_encodeBinaryNat, hsum]

private lemma computableInPolyTime_rawBinAdd :
    ComputableInPolyTime (encodeProdList (id : List Bool → List Bool) (id : List Bool → List Bool))
      (id : List Bool → List Bool) (fun p ↦ rawBinAdd p.1 p.2) := by
  let enc := encodeProdList (id : List Bool → List Bool) (id : List Bool → List Bool)
  let encS := encodeProdList (encodeProdList enc unaryUnit) (id : List Bool → List Bool)
  have hA : ComputableInPolyTime enc (id : List Bool → List Bool) Prod.fst := pfst
  have hB : ComputableInPolyTime enc (id : List Bool → List Bool) Prod.snd := psnd
  have hc : ComputableInPolyTime encS encodeBool (fun p ↦ p.2.headD false) := phead psnd
  have hx : ComputableInPolyTime encS encodeBool (fun p ↦ p.1.1.1.getD p.1.2 false) :=
    pgetD ((pfst.comp pfst).comp hA) (pfst.comp psnd)
  have hy : ComputableInPolyTime encS encodeBool (fun p ↦ p.1.1.2.getD p.1.2 false) :=
    pgetD ((pfst.comp pfst).comp hB) (pfst.comp psnd)
  have hstep : ComputableInPolyTime encS (id : List Bool → List Bool) rawBinAddStep :=
    pcons ((hx.and hy).or (hc.and (hx.or hy))) (pcons (pxor (pxor hx hy) hc) (ptail psnd))
  have hbound := padd (padd (plen hA) (plen hB)) (pconst 1)
  have hiter := hbound.iterate_unary (pconst [false]) hstep (Polynomial.X + Polynomial.C 2)
    fun ⟨A, B⟩ j hj ↦ by
      rcases rawBinAdd_inv A B j with ⟨c, bits, hst, hlen, _⟩
      rw [hst, List.length_cons, List.length_reverse, hlen]
      simp only [enc, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C,
        length_encodeProdList, id_eq]
      dsimp only at hj
      omega
  exact (prev (ptail hiter)).comp computableInPolyTime_trimTrailingFalse

/-- Binary addition `(a, b) ↦ a + b` on `encodeBinaryNat` is polynomial-time computable. -/
theorem computableInPolyTime_binaryNat_add :
    ComputableInPolyTime (encodeProdList encodeBinaryNat encodeBinaryNat) encodeBinaryNat
      (fun p ↦ p.1 + p.2) :=
  of_raw ((((pfst.comp (to_raw (computableInPolyTime_id encodeBinaryNat))).prodMk
    (psnd.comp (to_raw (computableInPolyTime_id encodeBinaryNat)))).comp
      computableInPolyTime_rawBinAdd).of_eq fun ⟨a, b⟩ ↦ by
    simp [rawBinAdd_eq])

/-- Converting a natural number from unary (`unaryUnit`) to binary (`encodeBinaryNat`) is
polynomial-time computable. -/
theorem computableInPolyTime_unaryUnit_to_binaryNat :
    ComputableInPolyTime unaryUnit encodeBinaryNat id := by
  let step : (ℕ × ℕ) × List Bool → List Bool := fun p ↦ rawBinAdd p.2 [true]
  have hinv : ∀ n k, iterUnary step (fun _ ↦ []) n k = encodeBinaryNat k := by
    intro n k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [iterUnary_succ, ih]
      simp [step, rawBinAdd_eq]
  have hstep : ComputableInPolyTime
      (encodeProdList (encodeProdList unaryUnit unaryUnit) (id : List Bool → List Bool))
      (id : List Bool → List Bool) step :=
    (psnd.prodMk (pconst [true])).comp computableInPolyTime_rawBinAdd
  have hiter := (computableInPolyTime_id unaryUnit).iterate_unary (pconst []) hstep Polynomial.X
    fun n j hj ↦ by
      rw [hinv n j, Polynomial.eval_X, length_unaryUnit]
      exact (length_encodeBinaryNat_le_self j).trans hj
  exact of_raw (hiter.of_eq fun n ↦ hinv n n)

private def rawBinSubStep : ((List Bool × List Bool) × ℕ) × List Bool → List Bool := fun p ↦
  let brw := p.2.headD false
  let x := p.1.1.1.getD p.1.2 false
  let y := p.1.1.2.getD p.1.2 false
  ((!x && (y || brw)) || (y && brw)) :: xor (xor x y) brw :: p.2.tail

private def rawBinSub (A B : List Bool) : List Bool :=
  if rawBinLt B A then
    trimTrailingFalse (iterUnary rawBinSubStep (fun _ ↦ [false]) (A, B) A.length).tail.reverse
  else []

private lemma rawBinSub_inv (A B : List Bool) (k : ℕ) :
    ∃ (brw : Bool) (bits : List Bool),
      iterUnary rawBinSubStep (fun _ ↦ [false]) (A, B) k = brw :: bits.reverse ∧
      bits.length = k ∧
      evalBits bits + evalBits B % 2 ^ k =
        evalBits A % 2 ^ k + (if brw then 2 ^ k else 0) := by
  induction k with
  | zero => exact ⟨false, [], iterUnary_zero _ _ _, rfl, by simp [Nat.mod_one]⟩
  | succ k ih =>
    rcases ih with ⟨brw, bits, hst, hlen, hsum⟩
    let x := A.getD k false
    let y := B.getD k false
    let d := xor (xor x y) brw
    let brw' := (!x && (y || brw)) || (y && brw)
    refine ⟨brw', bits ++ [d], ?_, by simp [hlen], ?_⟩
    · rw [iterUnary_succ, hst]; simp [rawBinSubStep, x, y, d, brw']
    · have hmul : ((if d then 1 else 0) + (if y then 1 else 0) + (if brw then 1 else 0)) * 2 ^ k =
          ((if x then 1 else 0) + 2 * (if brw' then 1 else 0)) * 2 ^ k :=
        congrArg (· * 2 ^ k) (fullSub_bit x y brw)
      have hi : ∀ b : Bool, (if b then 2 ^ k else 0) = (if b then 1 else 0) * 2 ^ k := fun b ↦ by
        cases b <;> simp
      have hi2 : (if brw' then 2 * 2 ^ k else 0) = 2 * (if brw' then 1 else 0) * 2 ^ k := by
        cases brw' <;> simp
      rw [evalBits_append, hlen, evalBits_mod_two_pow_succ A k, evalBits_mod_two_pow_succ B k]
      simp only [evalBits_cons, evalBits_nil, mul_zero, add_zero, pow_succ']
      rw [hi brw] at hsum
      rw [hi (A.getD k false), hi (B.getD k false), hi2]
      linarith

private lemma rawBinSub_eq (A B : List Bool) :
    rawBinSub A B = encodeBinaryNat (evalBits A - evalBits B) := by
  rw [rawBinSub, rawBinLt_eq]
  by_cases hlt : evalBits B < evalBits A
  · simp only [hlt, decide_true, ↓reduceIte]
    rcases rawBinSub_inv A B A.length with ⟨brw, bits, hst, hlen, hsum⟩
    have ha : evalBits A < 2 ^ A.length := evalBits_lt_two_pow A
    have hb : evalBits B < 2 ^ A.length := lt_trans hlt ha
    rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hsum
    have hbits_lt : evalBits bits < 2 ^ A.length := hlen ▸ evalBits_lt_two_pow bits
    have hbrw : brw = false := by
      cases brw
      · rfl
      · simp only [↓reduceIte] at hsum; omega
    rw [hbrw] at hsum
    simp only [Bool.false_eq_true, ↓reduceIte, add_zero] at hsum
    rw [hst, List.tail_cons, List.reverse_reverse, trimTrailingFalse_eq_encodeBinaryNat,
      show evalBits bits = evalBits A - evalBits B by omega]
  · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte]
    rw [show evalBits A - evalBits B = 0 by omega, encodeBinaryNat_zero]

private lemma computableInPolyTime_rawBinSub :
    ComputableInPolyTime (encodeProdList (id : List Bool → List Bool) (id : List Bool → List Bool))
      (id : List Bool → List Bool) (fun p ↦ rawBinSub p.1 p.2) := by
  let enc := encodeProdList (id : List Bool → List Bool) (id : List Bool → List Bool)
  let encS := encodeProdList (encodeProdList enc unaryUnit) (id : List Bool → List Bool)
  have hA : ComputableInPolyTime enc (id : List Bool → List Bool) Prod.fst := pfst
  have hB : ComputableInPolyTime enc (id : List Bool → List Bool) Prod.snd := psnd
  have hbrw : ComputableInPolyTime encS encodeBool (fun p ↦ p.2.headD false) := phead psnd
  have hx : ComputableInPolyTime encS encodeBool (fun p ↦ p.1.1.1.getD p.1.2 false) :=
    pgetD ((pfst.comp pfst).comp hA) (pfst.comp psnd)
  have hy : ComputableInPolyTime encS encodeBool (fun p ↦ p.1.1.2.getD p.1.2 false) :=
    pgetD ((pfst.comp pfst).comp hB) (pfst.comp psnd)
  have hstep : ComputableInPolyTime encS (id : List Bool → List Bool) rawBinSubStep :=
    pcons ((hx.not.and (hy.or hbrw)).or (hy.and hbrw)) (pcons (pxor (pxor hx hy) hbrw) (ptail psnd))
  have hiter := (plen hA).iterate_unary (pconst [false]) hstep (Polynomial.X + Polynomial.C 1)
    fun ⟨A, B⟩ j hj ↦ by
      rcases rawBinSub_inv A B j with ⟨brw, bits, hst, hlen, _⟩
      rw [hst, List.length_cons, List.length_reverse, hlen]
      simp only [enc, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C,
        length_encodeProdList, id_eq]
      dsimp only at hj
      omega
  exact ComputableInPolyTime.ite ((hB.prodMk hA).comp computableInPolyTime_rawBinLt)
    ((prev (ptail hiter)).comp computableInPolyTime_trimTrailingFalse) (pconst [])

/-- Binary truncated subtraction `(a, b) ↦ a - b` on `encodeBinaryNat` is polynomial-time
computable. -/
theorem computableInPolyTime_binaryNat_sub :
    ComputableInPolyTime (encodeProdList encodeBinaryNat encodeBinaryNat) encodeBinaryNat
      (fun p ↦ p.1 - p.2) :=
  of_raw ((((pfst.comp (to_raw (computableInPolyTime_id encodeBinaryNat))).prodMk
    (psnd.comp (to_raw (computableInPolyTime_id encodeBinaryNat)))).comp
      computableInPolyTime_rawBinSub).of_eq fun ⟨a, b⟩ ↦ by
    simp [rawBinSub_eq])

private def rawBinShiftLeft (A : List Bool) (k : ℕ) : List Bool :=
  trimTrailingFalse (List.replicate k false ++ A)

private lemma rawBinShiftLeft_eq (A : List Bool) (k : ℕ) :
    rawBinShiftLeft A k = encodeBinaryNat (evalBits A * 2 ^ k) := by
  rw [rawBinShiftLeft, trimTrailingFalse_eq_encodeBinaryNat, evalBits_replicate_false_append]

private lemma computableInPolyTime_rawBinShiftLeft :
    ComputableInPolyTime (encodeProdList (id : List Bool → List Bool) unaryUnit)
      (id : List Bool → List Bool) (fun p ↦ rawBinShiftLeft p.1 p.2) :=
  (papp (prepl psnd (pconst false)) pfst).comp computableInPolyTime_trimTrailingFalse

/-- Left shift `(n, k) ↦ n * 2 ^ k` with binary `n` and unary `k` is polynomial-time computable. -/
theorem computableInPolyTime_binaryNat_shiftLeft_unary :
    ComputableInPolyTime (encodeProdList encodeBinaryNat unaryUnit) encodeBinaryNat
      (fun p ↦ p.1 * 2 ^ p.2) :=
  of_raw ((((pfst.comp (to_raw (computableInPolyTime_id encodeBinaryNat))).prodMk psnd).comp
      computableInPolyTime_rawBinShiftLeft).of_eq fun ⟨n, k⟩ ↦ by
    simp [rawBinShiftLeft_eq])

private def rawBinMulStep : ((List Bool × List Bool) × ℕ) × List Bool → List Bool := fun p ↦
  if p.1.1.2.getD p.1.2 false then rawBinAdd p.2 (rawBinShiftLeft p.1.1.1 p.1.2) else p.2

private def rawBinMul (A B : List Bool) : List Bool :=
  iterUnary rawBinMulStep (fun _ ↦ []) (A, B) B.length

private lemma rawBinMul_inv (A B : List Bool) (k : ℕ) :
    iterUnary rawBinMulStep (fun _ ↦ []) (A, B) k =
      encodeBinaryNat (evalBits A * (evalBits B % 2 ^ k)) := by
  induction k with
  | zero => simp [Nat.mod_one]
  | succ k ih =>
    rw [iterUnary_succ, ih]
    simp only [rawBinMulStep, evalBits_mod_two_pow_succ]
    cases B.getD k false
    · simp
    · simp [rawBinAdd_eq, rawBinShiftLeft_eq, mul_add]

private lemma rawBinMul_eq (A B : List Bool) :
    rawBinMul A B = encodeBinaryNat (evalBits A * evalBits B) := by
  rw [rawBinMul, rawBinMul_inv, Nat.mod_eq_of_lt (evalBits_lt_two_pow B)]

private lemma computableInPolyTime_rawBinMul :
    ComputableInPolyTime (encodeProdList (id : List Bool → List Bool) (id : List Bool → List Bool))
      (id : List Bool → List Bool) (fun p ↦ rawBinMul p.1 p.2) := by
  have hstep : ComputableInPolyTime
      (encodeProdList
        (encodeProdList (encodeProdList (id : List Bool → List Bool) (id : List Bool → List Bool))
          unaryUnit)
        (id : List Bool → List Bool))
      (id : List Bool → List Bool) rawBinMulStep :=
    ComputableInPolyTime.ite (pgetD ((pfst.comp pfst).comp psnd) (pfst.comp psnd))
      ((psnd.prodMk ((((pfst.comp pfst).comp pfst).prodMk (pfst.comp psnd)).comp
        computableInPolyTime_rawBinShiftLeft)).comp computableInPolyTime_rawBinAdd)
      psnd
  exact (plen psnd).iterate_unary (pconst []) hstep Polynomial.X fun ⟨A, B⟩ j _ ↦ by
    rw [rawBinMul_inv, Polynomial.eval_X, length_encodeProdList, id_eq, id_eq]
    refine length_encodeBinaryNat_le_of_lt_two_pow _ _ ?_
    rw [pow_add]
    exact Nat.mul_lt_mul_of_lt_of_lt (evalBits_lt_two_pow A)
      (lt_of_le_of_lt (Nat.mod_le _ _) (evalBits_lt_two_pow B))

/-- Binary multiplication `(a, b) ↦ a * b` on `encodeBinaryNat` is polynomial-time computable. -/
theorem computableInPolyTime_binaryNat_mul :
    ComputableInPolyTime (encodeProdList encodeBinaryNat encodeBinaryNat) encodeBinaryNat
      (fun p ↦ p.1 * p.2) :=
  of_raw ((((pfst.comp (to_raw (computableInPolyTime_id encodeBinaryNat))).prodMk
    (psnd.comp (to_raw (computableInPolyTime_id encodeBinaryNat)))).comp
      computableInPolyTime_rawBinMul).of_eq fun ⟨a, b⟩ ↦ by
    simp [rawBinMul_eq])

/-- Computing remainder `(n, m) ↦ if m = 0 then 0 else n % m` for binary `n` and unary `m` is
polynomial-time computable via MSB-to-LSB Horner reduction. -/
theorem computableInPolyTime_binaryNat_mod_unary_pos :
    ComputableInPolyTime (encodeProdList encodeBinaryNat unaryUnit) unaryUnit
      (fun p ↦ if p.2 = 0 then 0 else p.1 % p.2) := by
  let enc := encodeProdList encodeBinaryNat unaryUnit
  let encS := encodeProdList (encodeProdList enc unaryUnit) (id : List Bool → List Bool)
  let step : ((ℕ × ℕ) × ℕ) × List Bool → List Bool := fun q ↦
    if decide (q.1.1.2 = 0) then []
    else
      let L := (encodeBinaryNat q.1.1.1).length
      let bit := if (encodeBinaryNat q.1.1.1).getD (L - 1 - q.1.2) false then 1 else 0
      List.replicate ((2 * q.2.length + bit) % q.1.1.2) true
  have hinv : ∀ n m k, k ≤ (encodeBinaryNat n).length →
      iterUnary step (fun _ ↦ []) (n, m) k =
        if m = 0 then []
        else List.replicate ((n / 2 ^ ((encodeBinaryNat n).length - k)) % m) true := by
    intro n m k hk
    induction k with
    | zero =>
      by_cases hm : m = 0
      · simp [hm]
      · simp [hm, Nat.div_eq_of_lt (lt_two_pow_length_encodeBinaryNat n)]
    | succ k ih =>
      rw [iterUnary_succ, ih (by omega)]
      by_cases hm : m = 0
      · simp [step, hm]
      · simp only [step, hm, decide_false, Bool.false_eq_true, ↓reduceIte, List.length_replicate]
        congr 1
        set t := (encodeBinaryNat n).length - (k + 1)
        have ht1 : (encodeBinaryNat n).length - k = t + 1 := by omega
        have ht2 : (encodeBinaryNat n).length - 1 - k = t := by omega
        rw [ht1, ht2]
        conv_rhs => rw [div_two_pow_eq_encodeBinaryNat n t]
        rw [Nat.add_mod, Nat.mul_mod, Nat.mod_mod_of_dvd _ (dvd_refl m), ← Nat.mul_mod,
          ← Nat.add_mod]
  have hA : ComputableInPolyTime encS (id : List Bool → List Bool)
      (fun q : ((ℕ × ℕ) × ℕ) × List Bool ↦ encodeBinaryNat q.1.1.1) :=
    ((pfst.comp pfst).comp pfst).comp (to_raw (computableInPolyTime_id encodeBinaryNat))
  have hm : ComputableInPolyTime encS unaryUnit
      (fun q : ((ℕ × ℕ) × ℕ) × List Bool ↦ q.1.1.2) := (pfst.comp pfst).comp psnd
  have hj : ComputableInPolyTime encS unaryUnit
      (fun q : ((ℕ × ℕ) × ℕ) × List Bool ↦ q.1.2) := pfst.comp psnd
  have hst : ComputableInPolyTime encS (id : List Bool → List Bool) Prod.snd := psnd
  have hbit : ComputableInPolyTime encS unaryUnit
      (fun q : ((ℕ × ℕ) × ℕ) × List Bool ↦
        if (encodeBinaryNat q.1.1.1).getD ((encodeBinaryNat q.1.1.1).length - 1 - q.1.2) false
        then 1 else 0) :=
    ComputableInPolyTime.ite
      (pgetD hA (psub (psub (plen hA) (pconst 1)) hj)) (pconst 1) (pconst 0)
  have hstep : ComputableInPolyTime encS (id : List Bool → List Bool) step :=
    ComputableInPolyTime.ite (peq hm (pconst 0)) (pconst [])
      (prepl (pmod (padd (pmul (pconst 2) (plen hst)) hbit) hm) (pconst true))
  have hiter := (pfst.comp computableInPolyTime_binaryNat_bitLen).iterate_unary (pconst [])
    hstep Polynomial.X fun ⟨n, m⟩ j hj ↦ by
      rw [hinv n m j hj, Polynomial.eval_X, length_encodeProdList, length_unaryUnit]
      by_cases hm0 : m = 0
      · simp [hm0]
      · simp only [hm0, ↓reduceIte, List.length_replicate]
        have := Nat.mod_lt (n / 2 ^ ((encodeBinaryNat n).length - j)) (Nat.pos_of_ne_zero hm0)
        omega
  exact (plen hiter).of_eq fun ⟨n, m⟩ ↦ by
    dsimp only [Function.comp_apply]
    rw [hinv n m (encodeBinaryNat n).length le_rfl]
    by_cases hm0 : m = 0 <;> simp [hm0]

/-- Computing `min n m` in unary from binary `n` and unary `m` is polynomial-time computable. -/
theorem computableInPolyTime_binaryNat_min_unary :
    ComputableInPolyTime (encodeProdList encodeBinaryNat unaryUnit) unaryUnit
      (fun p ↦ min p.1 p.2) := by
  have hlt := (pfst.prodMk (psnd.comp computableInPolyTime_unaryUnit_to_binaryNat)).comp
    computableInPolyTime_binaryNat_lt
  refine (ComputableInPolyTime.ite hlt computableInPolyTime_binaryNat_mod_unary_pos psnd).of_eq
    fun ⟨n, m⟩ ↦ ?_
  by_cases h : n < m
  · have hm : m ≠ 0 := by omega
    simp [h, hm, Nat.mod_eq_of_lt h, min_eq_left (le_of_lt h)]
  · simp [h, min_eq_right (by omega : m ≤ n)]

/-! ### Section 3: Polynomial-Time Binary `ℤ` Arithmetic -/

/-- Embedding `Int.ofNat : ℕ → ℤ` from `encodeBinaryNat` to `encodeBinaryInt` is polynomial-time
computable. -/
theorem computableInPolyTime_int_ofNat :
    ComputableInPolyTime encodeBinaryNat encodeBinaryInt Int.ofNat :=
  of_raw ((pcons (pconst false) (to_raw (computableInPolyTime_id encodeBinaryNat))).of_eq fun n ↦ by
    simp [Int.ofNat_eq_natCast])

/-- Magnitude `Int.natAbs : ℤ → ℕ` from `encodeBinaryInt` to `encodeBinaryNat` is polynomial-time
computable. -/
theorem computableInPolyTime_int_natAbs :
    ComputableInPolyTime encodeBinaryInt encodeBinaryNat Int.natAbs :=
  computableInPolyTime_list_tail.reencode fun z ↦ by rw [encodeBinaryInt_def]; rfl

/-- Sign predicate `z ↦ decide (z < 0)` on `encodeBinaryInt` is polynomial-time computable. -/
theorem computableInPolyTime_int_isNeg :
    ComputableInPolyTime encodeBinaryInt encodeBool (fun z ↦ decide (z < 0)) :=
  (phead (to_raw (computableInPolyTime_id encodeBinaryInt))).of_eq fun z ↦ by
    rw [encodeBinaryInt_def]; rfl

private def rawIntIsNeg (Z : List Bool) : Bool :=
  Z.headD false && !decide ((trimTrailingFalse Z.tail).length = 0)

private lemma rawIntIsNeg_eq (Z : List Bool) : rawIntIsNeg Z = decide (evalIntBits Z < 0) := by
  simp only [rawIntIsNeg, evalIntBits_def, trimTrailingFalse_eq_encodeBinaryNat,
    length_encodeBinaryNat_eq_zero_iff]
  cases Z.headD false <;> by_cases h : evalBits Z.tail = 0 <;> simp [h, Nat.pos_iff_ne_zero]

private lemma computableInPolyTime_rawIntIsNeg :
    ComputableInPolyTime (id : List Bool → List Bool) encodeBool rawIntIsNeg :=
  (phead (computableInPolyTime_id (id : List Bool → List Bool))).and
    (peq (plen ((ptail (computableInPolyTime_id (id : List Bool → List Bool))).comp
      computableInPolyTime_trimTrailingFalse)) (pconst 0)).not

private def rawBinIntNeg (Z : List Bool) : List Bool :=
  (!rawIntIsNeg Z && !decide ((trimTrailingFalse Z.tail).length = 0)) ::
    trimTrailingFalse Z.tail

private lemma rawBinIntNeg_eq (Z : List Bool) :
    rawBinIntNeg Z = encodeBinaryInt (-(evalIntBits Z)) := by
  simp only [rawBinIntNeg, rawIntIsNeg_eq, trimTrailingFalse_eq_encodeBinaryNat,
    length_encodeBinaryNat_eq_zero_iff, encodeBinaryInt_def, Int.natAbs_neg, natAbs_evalIntBits]
  congr 1
  rw [evalIntBits_def]
  cases Z.headD false <;> by_cases h : evalBits Z.tail = 0 <;> simp [h, Nat.pos_iff_ne_zero]

private lemma computableInPolyTime_rawBinIntNeg :
    ComputableInPolyTime (id : List Bool → List Bool) (id : List Bool → List Bool)
      rawBinIntNeg := by
  have hmag := (ptail (computableInPolyTime_id (id : List Bool → List Bool))).comp
    computableInPolyTime_trimTrailingFalse
  exact pcons (computableInPolyTime_rawIntIsNeg.not.and (peq (plen hmag) (pconst 0)).not) hmag

/-- Integer negation `z ↦ -z` on `encodeBinaryInt` is polynomial-time computable. -/
theorem computableInPolyTime_binaryInt_neg :
    ComputableInPolyTime encodeBinaryInt encodeBinaryInt Neg.neg :=
  of_raw (((to_raw (computableInPolyTime_id encodeBinaryInt)).comp
    computableInPolyTime_rawBinIntNeg).of_eq fun z ↦ by simp [rawBinIntNeg_eq])

/-- Integer equality `(z₁, z₂) ↦ decide (z₁ = z₂)` on `encodeBinaryInt` is polynomial-time
computable. -/
theorem computableInPolyTime_binaryInt_eq :
    ComputableInPolyTime (encodeProdList encodeBinaryInt encodeBinaryInt) encodeBool
      (fun p ↦ decide (p.1 = p.2)) :=
  (((pfst.comp (to_raw (computableInPolyTime_id encodeBinaryInt))).prodMk
    (psnd.comp (to_raw (computableInPolyTime_id encodeBinaryInt)))).comp
      computableInPolyTime_listBool_eq).of_eq fun ⟨z₁, z₂⟩ ↦ by
    simp [encodeBinaryInt_injective.eq_iff]

private def rawBinIntLt (Z₁ Z₂ : List Bool) : Bool :=
  if rawIntIsNeg Z₁ then
    if rawIntIsNeg Z₂ then rawBinLt Z₂.tail Z₁.tail else true
  else
    if rawIntIsNeg Z₂ then false else rawBinLt Z₁.tail Z₂.tail

private lemma rawBinIntLt_eq (Z₁ Z₂ : List Bool) :
    rawBinIntLt Z₁ Z₂ = decide (evalIntBits Z₁ < evalIntBits Z₂) := by
  have h1 : (evalBits Z₁.tail : ℤ) = |evalIntBits Z₁| := by
    rw [← natAbs_evalIntBits, Int.natCast_natAbs]
  have h2 : (evalBits Z₂.tail : ℤ) = |evalIntBits Z₂| := by
    rw [← natAbs_evalIntBits, Int.natCast_natAbs]
  rw [rawBinIntLt, rawIntIsNeg_eq, rawIntIsNeg_eq, rawBinLt_eq, rawBinLt_eq]
  by_cases hs1 : evalIntBits Z₁ < 0 <;> by_cases hs2 : evalIntBits Z₂ < 0
  · rw [abs_of_neg hs1] at h1; rw [abs_of_neg hs2] at h2
    simp only [hs1, hs2, decide_true, ↓reduceIte, decide_eq_decide]; omega
  · simp [hs1, hs2, show evalIntBits Z₁ < evalIntBits Z₂ by omega]
  · simp [hs1, hs2, show ¬ (evalIntBits Z₁ < evalIntBits Z₂) by omega]
  · rw [abs_of_nonneg (not_lt.mp hs1)] at h1; rw [abs_of_nonneg (not_lt.mp hs2)] at h2
    simp only [hs1, hs2, decide_false, Bool.false_eq_true, ↓reduceIte, decide_eq_decide]; omega

private lemma computableInPolyTime_rawBinIntLt :
    ComputableInPolyTime (encodeProdList (id : List Bool → List Bool) (id : List Bool → List Bool))
      encodeBool (fun p ↦ rawBinIntLt p.1 p.2) :=
  ComputableInPolyTime.ite (pfst.comp computableInPolyTime_rawIntIsNeg)
    (ComputableInPolyTime.ite (psnd.comp computableInPolyTime_rawIntIsNeg)
      (((ptail psnd).prodMk (ptail pfst)).comp computableInPolyTime_rawBinLt) (pconst true))
    (ComputableInPolyTime.ite (psnd.comp computableInPolyTime_rawIntIsNeg)
      (pconst false) (((ptail pfst).prodMk (ptail psnd)).comp computableInPolyTime_rawBinLt))

/-- Strict integer comparison `(z₁, z₂) ↦ decide (z₁ < z₂)` on `encodeBinaryInt` is polynomial-time
computable. -/
theorem computableInPolyTime_binaryInt_lt :
    ComputableInPolyTime (encodeProdList encodeBinaryInt encodeBinaryInt) encodeBool
      (fun p ↦ decide (p.1 < p.2)) :=
  (((pfst.comp (to_raw (computableInPolyTime_id encodeBinaryInt))).prodMk
    (psnd.comp (to_raw (computableInPolyTime_id encodeBinaryInt)))).comp
      computableInPolyTime_rawBinIntLt).of_eq fun ⟨z₁, z₂⟩ ↦ by
    simp [rawBinIntLt_eq]

/-- Non-strict integer comparison `(z₁, z₂) ↦ decide (z₁ ≤ z₂)` on `encodeBinaryInt` is
polynomial-time computable. -/
theorem computableInPolyTime_binaryInt_le :
    ComputableInPolyTime (encodeProdList encodeBinaryInt encodeBinaryInt) encodeBool
      (fun p ↦ decide (p.1 ≤ p.2)) :=
  ((psnd.prodMk pfst).comp computableInPolyTime_binaryInt_lt).not.of_eq fun ⟨z₁, z₂⟩ ↦ by
    by_cases h : z₁ ≤ z₂ <;> simp [h]; omega

private def rawBinIntAdd (Z₁ Z₂ : List Bool) : List Bool :=
  if rawIntIsNeg Z₁ == rawIntIsNeg Z₂ then
    let mag := rawBinAdd Z₁.tail Z₂.tail
    if rawIntIsNeg Z₁ then rawBinIntNeg (false :: mag) else false :: mag
  else if rawIntIsNeg Z₁ then
    if rawBinLt Z₂.tail Z₁.tail then rawBinIntNeg (false :: rawBinSub Z₁.tail Z₂.tail)
    else false :: rawBinSub Z₂.tail Z₁.tail
  else
    if rawBinLt Z₁.tail Z₂.tail then rawBinIntNeg (false :: rawBinSub Z₂.tail Z₁.tail)
    else false :: rawBinSub Z₁.tail Z₂.tail

private lemma rawBinIntAdd_eq (Z₁ Z₂ : List Bool) :
    rawBinIntAdd Z₁ Z₂ = encodeBinaryInt (evalIntBits Z₁ + evalIntBits Z₂) := by
  have h1 : (evalBits Z₁.tail : ℤ) = |evalIntBits Z₁| := by
    rw [← natAbs_evalIntBits, Int.natCast_natAbs]
  have h2 : (evalBits Z₂.tail : ℤ) = |evalIntBits Z₂| := by
    rw [← natAbs_evalIntBits, Int.natCast_natAbs]
  have hpos : ∀ n : ℕ, false :: encodeBinaryNat n = encodeBinaryInt (n : ℤ) := fun n ↦
    (encodeBinaryInt_ofNat n).symm
  have hneg : ∀ n : ℕ, rawBinIntNeg (false :: encodeBinaryNat n) = encodeBinaryInt (-(n : ℤ)) :=
    fun n ↦ by rw [hpos, rawBinIntNeg_eq, evalIntBits_encodeBinaryInt]
  rw [rawBinIntAdd, rawIntIsNeg_eq, rawIntIsNeg_eq, rawBinAdd_eq, rawBinSub_eq, rawBinSub_eq,
    rawBinLt_eq, rawBinLt_eq]
  by_cases hs1 : evalIntBits Z₁ < 0 <;> by_cases hs2 : evalIntBits Z₂ < 0
  · simp only [hs1, hs2, decide_true, beq_self_eq_true, ↓reduceIte, hneg]
    congr 1; rw [abs_of_neg hs1] at h1; rw [abs_of_neg hs2] at h2; omega
  · simp only [hs1, hs2, decide_true, decide_false, show (true == false) = false by decide,
      Bool.false_eq_true, ↓reduceIte]
    rw [abs_of_neg hs1] at h1; rw [abs_of_nonneg (not_lt.mp hs2)] at h2
    by_cases hlt : evalBits Z₂.tail < evalBits Z₁.tail
    · simp only [hlt, decide_true, ↓reduceIte, hneg]; congr 1; omega
    · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte, hpos]; congr 1; omega
  · simp only [hs1, hs2, decide_false, decide_true, show (false == true) = false by decide,
      Bool.false_eq_true, ↓reduceIte]
    rw [abs_of_nonneg (not_lt.mp hs1)] at h1; rw [abs_of_neg hs2] at h2
    by_cases hlt : evalBits Z₁.tail < evalBits Z₂.tail
    · simp only [hlt, decide_true, ↓reduceIte, hneg]; congr 1; omega
    · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte, hpos]; congr 1; omega
  · simp only [hs1, hs2, decide_false, beq_self_eq_true, ↓reduceIte, Bool.false_eq_true, hpos]
    congr 1; rw [abs_of_nonneg (not_lt.mp hs1)] at h1; rw [abs_of_nonneg (not_lt.mp hs2)] at h2
    omega

private lemma computableInPolyTime_rawBinIntAdd :
    ComputableInPolyTime (encodeProdList (id : List Bool → List Bool) (id : List Bool → List Bool))
      (id : List Bool → List Bool) (fun p ↦ rawBinIntAdd p.1 p.2) := by
  let enc := encodeProdList (id : List Bool → List Bool) (id : List Bool → List Bool)
  have hZ1 : ComputableInPolyTime enc (id : List Bool → List Bool) Prod.fst := pfst
  have hZ2 : ComputableInPolyTime enc (id : List Bool → List Bool) Prod.snd := psnd
  have hs1 := hZ1.comp computableInPolyTime_rawIntIsNeg
  have hs2 := hZ2.comp computableInPolyTime_rawIntIsNeg
  have hadd := pcons (pconst false) (((ptail hZ1).prodMk (ptail hZ2)).comp
    computableInPolyTime_rawBinAdd)
  have hsub12 := pcons (pconst false) (((ptail hZ1).prodMk (ptail hZ2)).comp
    computableInPolyTime_rawBinSub)
  have hsub21 := pcons (pconst false) (((ptail hZ2).prodMk (ptail hZ1)).comp
    computableInPolyTime_rawBinSub)
  have hlt12 := ((ptail hZ1).prodMk (ptail hZ2)).comp computableInPolyTime_rawBinLt
  have hlt21 := ((ptail hZ2).prodMk (ptail hZ1)).comp computableInPolyTime_rawBinLt
  exact ComputableInPolyTime.ite (hs1.beq_bool hs2)
    (ComputableInPolyTime.ite hs1 (hadd.comp computableInPolyTime_rawBinIntNeg) hadd)
    (ComputableInPolyTime.ite hs1
      (ComputableInPolyTime.ite hlt21 (hsub12.comp computableInPolyTime_rawBinIntNeg) hsub21)
      (ComputableInPolyTime.ite hlt12 (hsub21.comp computableInPolyTime_rawBinIntNeg) hsub12))

/-- Integer addition `(z₁, z₂) ↦ z₁ + z₂` on `encodeBinaryInt` is polynomial-time computable. -/
theorem computableInPolyTime_binaryInt_add :
    ComputableInPolyTime (encodeProdList encodeBinaryInt encodeBinaryInt) encodeBinaryInt
      (fun p ↦ p.1 + p.2) :=
  of_raw ((((pfst.comp (to_raw (computableInPolyTime_id encodeBinaryInt))).prodMk
    (psnd.comp (to_raw (computableInPolyTime_id encodeBinaryInt)))).comp
      computableInPolyTime_rawBinIntAdd).of_eq fun ⟨z₁, z₂⟩ ↦ by
    simp [rawBinIntAdd_eq])

/-- Integer subtraction `(z₁, z₂) ↦ z₁ - z₂` on `encodeBinaryInt` is polynomial-time computable. -/
theorem computableInPolyTime_binaryInt_sub :
    ComputableInPolyTime (encodeProdList encodeBinaryInt encodeBinaryInt) encodeBinaryInt
      (fun p ↦ p.1 - p.2) :=
  ((pfst.prodMk (psnd.comp computableInPolyTime_binaryInt_neg)).comp
    computableInPolyTime_binaryInt_add).of_eq fun ⟨z₁, z₂⟩ ↦ by
      simp [sub_eq_add_neg]

private def rawBinIntMul (Z₁ Z₂ : List Bool) : List Bool :=
  let mag := false :: rawBinMul Z₁.tail Z₂.tail
  if rawIntIsNeg Z₁ == rawIntIsNeg Z₂ then mag else rawBinIntNeg mag

private lemma rawBinIntMul_eq (Z₁ Z₂ : List Bool) :
    rawBinIntMul Z₁ Z₂ = encodeBinaryInt (evalIntBits Z₁ * evalIntBits Z₂) := by
  rw [rawBinIntMul, rawIntIsNeg_eq, rawIntIsNeg_eq, rawBinMul_eq,
    ← natAbs_evalIntBits Z₁, ← natAbs_evalIntBits Z₂]
  dsimp only
  have hpos : false :: encodeBinaryNat ((evalIntBits Z₁).natAbs * (evalIntBits Z₂).natAbs) =
      encodeBinaryInt (((evalIntBits Z₁).natAbs * (evalIntBits Z₂).natAbs : ℕ) : ℤ) :=
    (encodeBinaryInt_ofNat _).symm
  rw [hpos, rawBinIntNeg_eq, evalIntBits_encodeBinaryInt]
  by_cases hs1 : evalIntBits Z₁ < 0 <;> by_cases hs2 : evalIntBits Z₂ < 0
  · simp only [hs1, hs2, decide_true, beq_self_eq_true, ↓reduceIte]
    congr 1; push_cast
    rw [abs_of_neg hs1, abs_of_neg hs2]; ring
  · simp only [hs1, hs2, decide_true, decide_false, show (true == false) = false by decide,
      Bool.false_eq_true, ↓reduceIte]
    congr 1; push_cast
    rw [abs_of_neg hs1, abs_of_nonneg (not_lt.mp hs2)]; ring
  · simp only [hs1, hs2, decide_false, decide_true, show (false == true) = false by decide,
      Bool.false_eq_true, ↓reduceIte]
    congr 1; push_cast
    rw [abs_of_nonneg (not_lt.mp hs1), abs_of_neg hs2]; ring
  · simp only [hs1, hs2, decide_false, beq_self_eq_true, ↓reduceIte]
    congr 1; push_cast
    rw [abs_of_nonneg (not_lt.mp hs1), abs_of_nonneg (not_lt.mp hs2)]

private lemma computableInPolyTime_rawBinIntMul :
    ComputableInPolyTime (encodeProdList (id : List Bool → List Bool) (id : List Bool → List Bool))
      (id : List Bool → List Bool) (fun p ↦ rawBinIntMul p.1 p.2) := by
  let enc := encodeProdList (id : List Bool → List Bool) (id : List Bool → List Bool)
  have hZ1 : ComputableInPolyTime enc (id : List Bool → List Bool) Prod.fst := pfst
  have hZ2 : ComputableInPolyTime enc (id : List Bool → List Bool) Prod.snd := psnd
  have hmag := pcons (pconst false) (((ptail hZ1).prodMk (ptail hZ2)).comp
    computableInPolyTime_rawBinMul)
  exact ComputableInPolyTime.ite
    ((hZ1.comp computableInPolyTime_rawIntIsNeg).beq_bool
      (hZ2.comp computableInPolyTime_rawIntIsNeg))
    hmag (hmag.comp computableInPolyTime_rawBinIntNeg)

/-- Integer multiplication `(z₁, z₂) ↦ z₁ * z₂` on `encodeBinaryInt` is polynomial-time
computable. -/
theorem computableInPolyTime_binaryInt_mul :
    ComputableInPolyTime (encodeProdList encodeBinaryInt encodeBinaryInt) encodeBinaryInt
      (fun p ↦ p.1 * p.2) :=
  of_raw ((((pfst.comp (to_raw (computableInPolyTime_id encodeBinaryInt))).prodMk
    (psnd.comp (to_raw (computableInPolyTime_id encodeBinaryInt)))).comp
      computableInPolyTime_rawBinIntMul).of_eq fun ⟨z₁, z₂⟩ ↦ by
    simp [rawBinIntMul_eq])

/-! ### Section 4: Polynomial-Time Binary `List ℕ` and `List ℤ` Operations -/

/-- Computing `List.length` on `encodeBinaryNatList` is polynomial-time computable. -/
theorem computableInPolyTime_binaryNatList_length :
    ComputableInPolyTime encodeBinaryNatList unaryUnit List.length :=
  (lift_in computableInPolyTime_framedBoolLists_length
    encodeBinaryNatList_eq_encodeFramedBoolLists).of_eq fun ds ↦ by simp

/-- Indexed lookup `(ds, i) ↦ ds.getD i 0` on `encodeBinaryNatList` is polynomial-time
computable. -/
theorem computableInPolyTime_binaryNatList_getD :
    ComputableInPolyTime (encodeProdList encodeBinaryNatList unaryUnit) encodeBinaryNat
      (fun p ↦ p.1.getD p.2 0) := by
  have h := lift_in (ea := encodeProdList encodeBinaryNatList unaryUnit)
    (f := fun p : List ℕ × ℕ ↦ (p.1.map encodeBinaryNat, p.2))
    computableInPolyTime_framedBoolLists_getD fun ⟨ds, i⟩ ↦ by
      simp [encodeProdList_apply, encodeBinaryNatList_eq_encodeFramedBoolLists]
  exact of_raw (h.of_eq fun ⟨ds, i⟩ ↦ by
    dsimp only [Function.comp_apply]
    by_cases hi : i < ds.length
    · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi,
        List.getElem?_eq_getElem (by simpa using hi : i < (ds.map encodeBinaryNat).length)]
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simpa using hi),
        List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
      simp)

/-- Computing `List.sum` on `encodeBinaryNatList` is polynomial-time computable. -/
theorem computableInPolyTime_binaryNatList_sum :
    ComputableInPolyTime encodeBinaryNatList encodeBinaryNat List.sum := by
  let step : (List ℕ × ℕ) × List Bool → List Bool :=
    fun q ↦ rawBinAdd q.2 (encodeBinaryNat (q.1.1.getD q.1.2 0))
  have hinv : ∀ ds k, k ≤ ds.length →
      iterUnary step (fun _ ↦ []) ds k = encodeBinaryNat (ds.take k).sum := by
    intro ds k hk
    induction k with
    | zero => simp
    | succ k ih =>
      rw [iterUnary_succ, ih (by omega), take_add_one_eq_append_getD ds 0 (by omega),
        List.sum_append, List.sum_singleton]
      simp [step, rawBinAdd_eq]
  have hstep : ComputableInPolyTime
      (encodeProdList (encodeProdList encodeBinaryNatList unaryUnit) (id : List Bool → List Bool))
      (id : List Bool → List Bool) step :=
    (psnd.prodMk (pfst.comp (to_raw computableInPolyTime_binaryNatList_getD))).comp
      computableInPolyTime_rawBinAdd
  have hiter := computableInPolyTime_binaryNatList_length.iterate_unary (pconst []) hstep
    Polynomial.X fun ds j hj ↦ by
      rw [hinv ds j hj, Polynomial.eval_X]
      refine length_encodeBinaryNat_le_of_lt_two_pow _ _
        (lt_of_le_of_lt ?_ (natList_sum_lt_two_pow ds))
      conv_rhs => rw [← List.take_append_drop j ds, List.sum_append]
      omega
  exact of_raw (hiter.of_eq fun ds ↦ by rw [hinv ds ds.length le_rfl, List.take_length])

/-- Computing `List.prod` on `encodeBinaryNatList` is polynomial-time computable. -/
theorem computableInPolyTime_binaryNatList_prod :
    ComputableInPolyTime encodeBinaryNatList encodeBinaryNat List.prod := by
  let step : (List ℕ × ℕ) × List Bool → List Bool :=
    fun q ↦ rawBinMul q.2 (encodeBinaryNat (q.1.1.getD q.1.2 0))
  have hinv : ∀ ds k, k ≤ ds.length →
      iterUnary step (fun _ ↦ encodeBinaryNat 1) ds k = encodeBinaryNat (ds.take k).prod := by
    intro ds k hk
    induction k with
    | zero => simp
    | succ k ih =>
      rw [iterUnary_succ, ih (by omega), take_add_one_eq_append_getD ds 0 (by omega),
        List.prod_append, List.prod_singleton]
      simp [step, rawBinMul_eq]
  have hstep : ComputableInPolyTime
      (encodeProdList (encodeProdList encodeBinaryNatList unaryUnit) (id : List Bool → List Bool))
      (id : List Bool → List Bool) step :=
    (psnd.prodMk (pfst.comp (to_raw computableInPolyTime_binaryNatList_getD))).comp
      computableInPolyTime_rawBinMul
  have hiter := computableInPolyTime_binaryNatList_length.iterate_unary
    (pconst (encodeBinaryNat 1)) hstep (Polynomial.X + Polynomial.C 1) fun ds j hj ↦ by
      rw [hinv ds j hj, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
      have h1 := length_encodeBinaryNat_prod_le (ds.take j)
      have h2 : ((ds.take j).map fun d ↦ (encodeBinaryNat d).length).sum ≤
          (ds.map fun d ↦ (encodeBinaryNat d).length).sum := by
        conv_rhs => rw [← List.take_append_drop j ds, List.map_append, List.sum_append]
        omega
      have h3 : (ds.map fun d ↦ (encodeBinaryNat d).length).sum ≤
          (encodeBinaryNatList ds).length := by
        rw [encodeBinaryNatList_eq_encodeFramedBoolLists, length_encodeFramedBoolLists,
          List.map_map]
        have : (ds.map (List.length ∘ encodeBinaryNat)).sum =
            (ds.map fun d ↦ (encodeBinaryNat d).length).sum := rfl
        omega
      omega
  exact of_raw (hiter.of_eq fun ds ↦ by rw [hinv ds ds.length le_rfl, List.take_length])

/-- Computing `List.length` on `encodeBinaryIntList` is polynomial-time computable. -/
theorem computableInPolyTime_binaryIntList_length :
    ComputableInPolyTime encodeBinaryIntList unaryUnit List.length :=
  (lift_in computableInPolyTime_framedBoolLists_length
    encodeBinaryIntList_def).of_eq fun zs ↦ by simp

/-- Indexed lookup `(zs, i) ↦ zs.getD i 0` on `encodeBinaryIntList` is polynomial-time
computable. -/
theorem computableInPolyTime_binaryIntList_getD :
    ComputableInPolyTime (encodeProdList encodeBinaryIntList unaryUnit) encodeBinaryInt
      (fun p ↦ p.1.getD p.2 0) := by
  have hraw := lift_in (ea := encodeProdList encodeBinaryIntList unaryUnit)
    (f := fun p : List ℤ × ℕ ↦ (p.1.map encodeBinaryInt, p.2))
    computableInPolyTime_framedBoolLists_getD fun ⟨zs, i⟩ ↦ by
      simp [encodeProdList_apply, encodeBinaryIntList_def]
  have hcond := plt psnd (pfst.comp computableInPolyTime_binaryIntList_length)
  exact of_raw ((ComputableInPolyTime.ite hcond hraw (pconst [false])).of_eq fun ⟨zs, i⟩ ↦ by
    dsimp only [Function.comp_apply]
    by_cases hi : i < zs.length
    · simp [hi, List.getD_eq_getElem?_getD]
    · simp [hi, List.getD_eq_getElem?_getD])

private lemma natAbs_list_sum_le (zs : List ℤ) : zs.sum.natAbs ≤ (zs.map Int.natAbs).sum := by
  induction zs with
  | nil => simp
  | cons z zs ih =>
    simp only [List.sum_cons, List.map_cons]
    exact (Int.natAbs_add_le z zs.sum).trans (by omega)

private lemma natAbs_list_prod (zs : List ℤ) : zs.prod.natAbs = (zs.map Int.natAbs).prod := by
  induction zs with
  | nil => simp
  | cons z zs ih => simp [Int.natAbs_mul, ih]

private lemma sum_natAbs_bitLen_le_intList (zs : List ℤ) :
    (zs.map fun z ↦ (encodeBinaryNat z.natAbs).length).sum ≤ (encodeBinaryIntList zs).length := by
  have hcmp : (zs.map fun z ↦ (encodeBinaryNat z.natAbs).length).sum ≤
      (zs.map fun z ↦ (encodeBinaryInt z).length).sum := by
    induction zs with
    | nil => simp
    | cons z zs ih =>
      simp only [List.map_cons, List.sum_cons]
      have := length_encodeBinaryInt z
      omega
  have h3 : (zs.map fun z ↦ (encodeBinaryInt z).length).sum ≤ (encodeBinaryIntList zs).length := by
    rw [encodeBinaryIntList_def, length_encodeFramedBoolLists, List.map_map]
    have : (zs.map (List.length ∘ encodeBinaryInt)).sum =
        (zs.map fun z ↦ (encodeBinaryInt z).length).sum := rfl
    omega
  omega

/-- Computing `List.sum` on `encodeBinaryIntList` is polynomial-time computable. -/
theorem computableInPolyTime_binaryIntList_sum :
    ComputableInPolyTime encodeBinaryIntList encodeBinaryInt List.sum := by
  let step : (List ℤ × ℕ) × List Bool → List Bool :=
    fun q ↦ rawBinIntAdd q.2 (encodeBinaryInt (q.1.1.getD q.1.2 0))
  have hinv : ∀ zs k, k ≤ zs.length →
      iterUnary step (fun _ ↦ [false]) zs k = encodeBinaryInt (zs.take k).sum := by
    intro zs k hk
    induction k with
    | zero => simp
    | succ k ih =>
      rw [iterUnary_succ, ih (by omega), take_add_one_eq_append_getD zs 0 (by omega),
        List.sum_append, List.sum_singleton]
      simp [step, rawBinIntAdd_eq]
  have hstep : ComputableInPolyTime
      (encodeProdList (encodeProdList encodeBinaryIntList unaryUnit) (id : List Bool → List Bool))
      (id : List Bool → List Bool) step :=
    (psnd.prodMk (pfst.comp (to_raw computableInPolyTime_binaryIntList_getD))).comp
      computableInPolyTime_rawBinIntAdd
  have hiter := computableInPolyTime_binaryIntList_length.iterate_unary (pconst [false]) hstep
    (Polynomial.X + Polynomial.C 1) fun zs j hj ↦ by
      rw [hinv zs j hj, length_encodeBinaryInt, Polynomial.eval_add, Polynomial.eval_X,
        Polynomial.eval_C]
      have hle : ((zs.take j).sum).natAbs ≤ (zs.map Int.natAbs).sum := by
        refine (natAbs_list_sum_le (zs.take j)).trans ?_
        conv_rhs => rw [← List.take_append_drop j zs, List.map_append, List.sum_append]
        omega
      have hlen := length_encodeBinaryNat_le_of_lt_two_pow _ _
        (lt_of_le_of_lt hle (intList_abs_sum_lt_two_pow zs))
      omega
  exact of_raw (hiter.of_eq fun zs ↦ by rw [hinv zs zs.length le_rfl, List.take_length])

/-- Computing `List.prod` on `encodeBinaryIntList` is polynomial-time computable. -/
theorem computableInPolyTime_binaryIntList_prod :
    ComputableInPolyTime encodeBinaryIntList encodeBinaryInt List.prod := by
  let step : (List ℤ × ℕ) × List Bool → List Bool :=
    fun q ↦ rawBinIntMul q.2 (encodeBinaryInt (q.1.1.getD q.1.2 0))
  have hinv : ∀ zs k, k ≤ zs.length →
      iterUnary step (fun _ ↦ encodeBinaryInt 1) zs k = encodeBinaryInt (zs.take k).prod := by
    intro zs k hk
    induction k with
    | zero => simp
    | succ k ih =>
      rw [iterUnary_succ, ih (by omega), take_add_one_eq_append_getD zs 0 (by omega),
        List.prod_append, List.prod_singleton]
      simp [step, rawBinIntMul_eq]
  have hstep : ComputableInPolyTime
      (encodeProdList (encodeProdList encodeBinaryIntList unaryUnit) (id : List Bool → List Bool))
      (id : List Bool → List Bool) step :=
    (psnd.prodMk (pfst.comp (to_raw computableInPolyTime_binaryIntList_getD))).comp
      computableInPolyTime_rawBinIntMul
  have hiter := computableInPolyTime_binaryIntList_length.iterate_unary
    (pconst (encodeBinaryInt 1)) hstep (Polynomial.X + Polynomial.C 2) fun zs j hj ↦ by
      rw [hinv zs j hj, length_encodeBinaryInt, natAbs_list_prod, Polynomial.eval_add,
        Polynomial.eval_X, Polynomial.eval_C]
      have h1 := length_encodeBinaryNat_prod_le ((zs.take j).map Int.natAbs)
      have h2 : (((zs.take j).map Int.natAbs).map fun d ↦ (encodeBinaryNat d).length).sum ≤
          (zs.map fun z ↦ (encodeBinaryNat z.natAbs).length).sum := by
        rw [List.map_map]
        conv_rhs => rw [← List.take_append_drop j zs, List.map_append, List.sum_append]
        have : ((zs.take j).map ((fun d ↦ (encodeBinaryNat d).length) ∘ Int.natAbs)).sum =
            ((zs.take j).map fun z ↦ (encodeBinaryNat z.natAbs).length).sum := rfl
        omega
      have h3 := sum_natAbs_bitLen_le_intList zs
      omega
  exact of_raw (hiter.of_eq fun zs ↦ by rw [hinv zs zs.length le_rfl, List.take_length])

private lemma computableInPolyTime_binaryIntList_foldl_select
    (op : ℤ → ℤ → ℤ) (rawSel : List Bool × List Bool → Bool)
    (hraw : ComputableInPolyTime
      (encodeProdList (id : List Bool → List Bool) (id : List Bool → List Bool))
      encodeBool rawSel)
    (hop : ∀ x y, op x y = if rawSel (encodeBinaryInt x, encodeBinaryInt y) then x else y) :
    ComputableInPolyTime encodeBinaryIntList encodeBinaryInt
      (fun zs ↦ zs.foldl op (zs.headD 0)) := by
  let encS := encodeProdList (encodeProdList encodeBinaryIntList unaryUnit)
    (id : List Bool → List Bool)
  let step : (List ℤ × ℕ) × List Bool → List Bool := fun q ↦
    let cur := encodeBinaryInt (q.1.1.getD q.1.2 0)
    if rawSel (q.2, cur) then q.2 else cur
  have hinv : ∀ zs k, k ≤ zs.length →
      iterUnary step (fun zs ↦ encodeBinaryInt (zs.getD 0 0)) zs k =
        encodeBinaryInt ((zs.take k).foldl op (zs.headD 0)) := by
    intro zs k hk
    induction k with
    | zero => cases zs <;> simp
    | succ k ih =>
      rw [iterUnary_succ, ih (by omega), take_add_one_eq_append_getD zs 0 (by omega),
        List.foldl_append, List.foldl_cons, List.foldl_nil]
      simp only [step, hop]
      split_ifs <;> rfl
  have hcur : ComputableInPolyTime encS (id : List Bool → List Bool)
      (fun q : (List ℤ × ℕ) × List Bool ↦ encodeBinaryInt (q.1.1.getD q.1.2 0)) :=
    pfst.comp (to_raw computableInPolyTime_binaryIntList_getD)
  have hstep : ComputableInPolyTime encS (id : List Bool → List Bool) step :=
    ComputableInPolyTime.ite ((psnd.prodMk hcur).comp hraw) psnd hcur
  have hinit : ComputableInPolyTime encodeBinaryIntList (id : List Bool → List Bool)
      (fun zs ↦ encodeBinaryInt (zs.getD 0 0)) :=
    ((computableInPolyTime_id encodeBinaryIntList).prodMk (pconst 0)).comp
      (to_raw computableInPolyTime_binaryIntList_getD)
  have hmem_or : ∀ (zs : List ℤ) (a : ℤ), zs.foldl op a = a ∨ zs.foldl op a ∈ zs := by
    intro zs
    induction zs with
    | nil => intro a; exact Or.inl rfl
    | cons z zs ih =>
      intro a
      simp only [List.foldl_cons, List.mem_cons]
      rcases ih (op a z) with h | h
      · rw [h, hop a z]; split_ifs
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr h)
  have hlen_mem : ∀ {z : ℤ} {zs : List ℤ}, z ∈ zs →
      (encodeBinaryInt z).length ≤ (encodeBinaryIntList zs).length := by
    intro z zs hz
    have hsum : (encodeBinaryInt z).length ≤ (zs.map fun w ↦ (encodeBinaryInt w).length).sum := by
      induction zs with
      | nil => cases hz
      | cons w ws ih =>
        simp only [List.map_cons, List.sum_cons]
        rcases List.mem_cons.mp hz with rfl | hmem
        · omega
        · have := ih hmem; omega
    rw [encodeBinaryIntList_def, length_encodeFramedBoolLists, List.map_map]
    have : (zs.map (List.length ∘ encodeBinaryInt)).sum =
        (zs.map fun w ↦ (encodeBinaryInt w).length).sum := rfl
    omega
  have hiter := computableInPolyTime_binaryIntList_length.iterate_unary hinit hstep
    (Polynomial.X + Polynomial.C 1) fun zs j hj ↦ by
      rw [hinv zs j hj, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
      rcases hmem_or (zs.take j) (zs.headD 0) with h | h
      · rw [h]
        cases zs with
        | nil => simp
        | cons z zs' =>
          have := hlen_mem (z := z) (zs := z :: zs') (List.mem_cons_self ..)
          simp only [List.headD_cons]; omega
      · have := hlen_mem (List.mem_of_mem_take h); omega
  exact of_raw (hiter.of_eq fun zs ↦ by rw [hinv zs zs.length le_rfl, List.take_length])

/-- Computing the list minimum `zs ↦ zs.foldl min (zs.headD 0)` on `encodeBinaryIntList` is
polynomial-time computable. -/
theorem computableInPolyTime_binaryIntList_minD :
    ComputableInPolyTime encodeBinaryIntList encodeBinaryInt
      (fun zs ↦ zs.foldl min (zs.headD 0)) :=
  computableInPolyTime_binaryIntList_foldl_select min (fun p ↦ !rawBinIntLt p.2 p.1)
    ((psnd.prodMk pfst).comp computableInPolyTime_rawBinIntLt).not fun x y ↦ by
      rw [rawBinIntLt_eq, evalIntBits_encodeBinaryInt, evalIntBits_encodeBinaryInt]
      by_cases h : x ≤ y
      · simp [show ¬ (y < x) by omega, min_eq_left h]
      · simp [show y < x by omega, min_eq_right (le_of_lt (by omega : y < x))]

/-- Computing the list maximum `zs ↦ zs.foldl max (zs.headD 0)` on `encodeBinaryIntList` is
polynomial-time computable. -/
theorem computableInPolyTime_binaryIntList_maxD :
    ComputableInPolyTime encodeBinaryIntList encodeBinaryInt
      (fun zs ↦ zs.foldl max (zs.headD 0)) :=
  computableInPolyTime_binaryIntList_foldl_select max (fun p ↦ !rawBinIntLt p.1 p.2)
    computableInPolyTime_rawBinIntLt.not fun x y ↦ by
      rw [rawBinIntLt_eq, evalIntBits_encodeBinaryInt, evalIntBits_encodeBinaryInt]
      by_cases h : y ≤ x
      · simp [show ¬ (x < y) by omega, max_eq_left h]
      · simp [show x < y by omega, max_eq_right (le_of_lt (by omega : x < y))]

/-! ### Section 5: Concrete Complexity and Arithmetic Witnesses -/

/-- Non-vacuity complexity witness: the set of nonnegative integers `{z : ℤ | 0 ≤ z}` belongs to
`InP encodeBinaryInt`. -/
theorem inP_binaryInt_nonneg : InP encodeBinaryInt {z : ℤ | 0 ≤ z} :=
  inP_iff.mpr ⟨fun z ↦ !decide (z < 0), fun z ↦ by simp [not_lt],
    computableInPolyTime_int_isNeg.not⟩

/-- Non-vacuity separation witness for `inP_binaryInt_nonneg`: both a member (`5`) and a
non-member (`-6`) exist. -/
theorem exists_binaryInt_nonneg_witness :
    ∃ a b : ℤ, a ∈ {z : ℤ | 0 ≤ z} ∧ b ∉ {z : ℤ | 0 ≤ z} :=
  ⟨5, -6, by decide, by decide⟩

/-- Concrete arithmetic witness verifying `List.sum`, `List.prod`, `minD`, and `maxD` on
a mixed-sign integer list `[-3, 5, -2, 4]`. -/
theorem binaryIntList_arith_witness :
    ([-3, 5, -2, 4] : List ℤ).sum = 4 ∧
    ([-3, 5, -2, 4] : List ℤ).prod = 120 ∧
    ([-3, 5, -2, 4] : List ℤ).foldl min (([-3, 5, -2, 4] : List ℤ).headD 0) = -3 ∧
    ([-3, 5, -2, 4] : List ℤ).foldl max (([-3, 5, -2, 4] : List ℤ).headD 0) = 5 := by
  decide

end Computability

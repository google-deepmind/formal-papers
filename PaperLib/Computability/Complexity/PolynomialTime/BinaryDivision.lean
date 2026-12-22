module

public import PaperLib.Computability.Complexity.Partition
public import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine

import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Polynomial-Time Binary Arithmetic for Natural Numbers

This module develops bit-string decoding and canonical normalization (`Computability.ofBinaryBits`,
`Computability.normalizeBinaryBits`), polynomial-time unary-to-binary and binary-to-unary
conversions, and polynomial-time binary natural-number arithmetic (`Nat.succ`, addition,
comparisons, truncated subtraction, dyadic shifts, multiplication, integer division, and remainder)
under `Computability.encodeBinaryNat`. Signed binary integer encodings and arithmetic are developed
in `PaperLib.Computability.Complexity.PolynomialTime.SignedBinaryArithmetic`.

## Main declarations

- **Bit-string decoding & normalization**: `Computability.ofBinaryBits`,
  `Computability.normalizeBinaryBits`, `Computability.normalizeBinaryBits_eq_encodeBinaryNat`,
  `Computability.computableInPolyTime_normalizeBinaryBits`,
  `Computability.computableInPolyTime_ofBinaryBits`.
- **Unary--binary conversions**: `Computability.computableInPolyTime_two_pow_unary_to_binary`,
  `Computability.computableInPolyTime_unary_to_binary`,
  `Computability.computableInPolyTime_binary_bitLength`.
- **Binary `ℕ` arithmetic**: `Computability.computableInPolyTime_succ_nat_binary`,
  `Computability.computableInPolyTime_add_nat_binary`,
  `Computability.computableInPolyTime_le_nat_binary`,
  `Computability.computableInPolyTime_lt_nat_binary`,
  `Computability.computableInPolyTime_eq_nat_binary`,
  `Computability.computableInPolyTime_sub_nat_binary`,
  `Computability.computableInPolyTime_shiftLeft_unary`,
  `Computability.computableInPolyTime_shiftRight_unary`,
  `Computability.computableInPolyTime_mul_nat_binary`,
  `Computability.computableInPolyTime_div_nat_binary`,
  `Computability.computableInPolyTime_mod_nat_binary`.

## References

* Aras Bacho, Svetlana Selivanova, Martin Ziegler, *What is a POLYNOMIAL-TIME Computable
  L2-Function?*, arXiv:2601.17078 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Computability

/-! ### Section 1: Bit-String Decoding and Canonical Normalization -/

/-- Least-significant-bit-first decoding of a bit list `bs : List Bool` to `ℕ`. -/
def ofBinaryBits : List Bool → ℕ
  | [] => 0
  | b :: bs => (if b then 1 else 0) + 2 * ofBinaryBits bs

/-- Definitional unfolding of `Computability.ofBinaryBits`. -/
lemma ofBinaryBits_def (bs : List Bool) :
    ofBinaryBits bs =
      match bs with
      | [] => 0
      | b :: bs' => (if b then 1 else 0) + 2 * ofBinaryBits bs' := by
  cases bs <;> rfl

/-- Decoding the empty bit string gives `0`. -/
@[simp, grind =]
lemma ofBinaryBits_nil : ofBinaryBits [] = 0 := rfl

/-- Decoding `b :: bs` adds `b` as the least significant bit and doubles `ofBinaryBits bs`. -/
@[simp, grind =]
lemma ofBinaryBits_cons (b : Bool) (bs : List Bool) :
    ofBinaryBits (b :: bs) = (if b then 1 else 0) + 2 * ofBinaryBits bs := rfl

/-- Decoding the canonical binary encoding `encodeBinaryNat n` recovers `n`. -/
@[simp, grind =]
lemma ofBinaryBits_encodeBinaryNat (n : ℕ) : ofBinaryBits (encodeBinaryNat n) = n := by
  rw [encodeBinaryNat_def]
  induction n using Nat.binaryRec with
  | zero => simp
  | bit b m ih =>
    rcases eq_or_ne m 0 with rfl | hm0
    · cases b <;> simp [Nat.bit]
    · rw [Nat.bits_append_bit m b (fun h ↦ absurd h hm0), ofBinaryBits_cons, ih]
      cases b <;> simp [Nat.bit]; omega

private lemma ofBinaryBits_append (xs ys : List Bool) :
    ofBinaryBits (xs ++ ys) = ofBinaryBits xs + 2 ^ xs.length * ofBinaryBits ys := by
  induction xs with
  | nil => simp
  | cons b xs ih =>
    simp only [List.cons_append, ofBinaryBits_cons, List.length_cons, ih, pow_succ']
    ring

private lemma ofBinaryBits_lt_two_pow (L : List Bool) : ofBinaryBits L < 2 ^ L.length := by
  induction L with
  | nil => simp
  | cons b xs ih =>
    simp only [ofBinaryBits_cons, List.length_cons, pow_succ']
    cases b <;> simp <;> omega

private lemma ofBinaryBits_take_succ (L : List Bool) (j : ℕ) :
    ofBinaryBits (L.take (j + 1)) =
      ofBinaryBits (L.take j) + (if L.getD j false then 1 else 0) * 2 ^ j := by
  induction L generalizing j with
  | nil => simp
  | cons x xs ih =>
    cases j with
    | zero => simp
    | succ j =>
      simp only [List.take_succ_cons, ofBinaryBits_cons, List.getD_cons_succ, ih j, pow_succ']
      ring

/-- Strip leading `false` entries from a bit list. -/
def stripLeadingFalse : List Bool → List Bool
  | [] => []
  | false :: bs => stripLeadingFalse bs
  | true :: bs => true :: bs

/-- Canonical normalization of a bit list by stripping trailing `false` bits. -/
def normalizeBinaryBits (bs : List Bool) : List Bool :=
  (stripLeadingFalse bs.reverse).reverse

/-- Definitional unfolding of `Computability.normalizeBinaryBits`. -/
lemma normalizeBinaryBits_def (bs : List Bool) :
    normalizeBinaryBits bs = (stripLeadingFalse bs.reverse).reverse := rfl

private lemma normalizeBinaryBits_append_true (u : List Bool) :
    normalizeBinaryBits (u ++ [true]) = u ++ [true] := by
  simp [normalizeBinaryBits_def, stripLeadingFalse]

private lemma normalizeBinaryBits_append_false (u : List Bool) :
    normalizeBinaryBits (u ++ [false]) = normalizeBinaryBits u := by
  simp [normalizeBinaryBits_def, stripLeadingFalse]

private lemma encodeBinaryNat_ofBinaryBits_append_true (u : List Bool) :
    encodeBinaryNat (ofBinaryBits (u ++ [true])) = u ++ [true] := by
  have hpos : ofBinaryBits (u ++ [true]) ≠ 0 := by
    rw [ofBinaryBits_append]; simp
  rw [encodeBinaryNat_def]
  induction u with
  | nil => simp [Nat.one_bits]
  | cons a u' ih =>
    have hpos' : ofBinaryBits (u' ++ [true]) ≠ 0 := by
      rw [ofBinaryBits_append]; simp
    cases a
    · simp only [List.cons_append, ofBinaryBits_cons, Bool.false_eq_true, ↓reduceIte, zero_add]
      rw [Nat.bit0_bits _ hpos', ih hpos']
    · simp only [List.cons_append, ofBinaryBits_cons, ↓reduceIte]
      have hcomm : 1 + 2 * ofBinaryBits (u' ++ [true]) = 2 * ofBinaryBits (u' ++ [true]) + 1 := by
        omega
      rw [hcomm, Nat.bit1_bits, ih hpos']

/-- Canonical normalization agrees with `encodeBinaryNat ∘ ofBinaryBits` on all bit strings. -/
theorem normalizeBinaryBits_eq_encodeBinaryNat (bs : List Bool) :
    normalizeBinaryBits bs = encodeBinaryNat (ofBinaryBits bs) := by
  induction bs using List.reverseRecOn with
  | nil => simp [normalizeBinaryBits_def, stripLeadingFalse]
  | append_singleton u b ih =>
    cases b
    · rw [normalizeBinaryBits_append_false, ih, ofBinaryBits_append]; simp
    · rw [normalizeBinaryBits_append_true, encodeBinaryNat_ofBinaryBits_append_true]

/-! ### Private Combinator Helpers -/

section CombHelpers

variable {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}

private lemma pfst [Finite αΓ] [Finite βΓ] :
    ComputableInPolyTime (encodeProdList ea eb) ea Prod.fst :=
  computableInPolyTime_fst ea eb

private lemma psnd [Finite αΓ] [Finite βΓ] :
    ComputableInPolyTime (encodeProdList ea eb) eb Prod.snd :=
  computableInPolyTime_snd ea eb

private lemma pconst [Finite αΓ] (b : β) :
    ComputableInPolyTime ea eb (fun _ ↦ b) :=
  computableInPolyTime_const ea eb b

private lemma pid [Finite αΓ] : ComputableInPolyTime ea ea id :=
  computableInPolyTime_id ea

private lemma paddU {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x + g x) :=
  (hf.prodMk hg).comp computableInPolyTime_add_unary

private lemma psubU {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x - g x) :=
  (hf.prodMk hg).comp computableInPolyTime_sub_unary

private lemma pleU {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x ≤ g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_le_unary

private lemma pgetD {f : α → List Bool} {g : α → ℕ}
    (hf : ComputableInPolyTime ea (id : List Bool → List Bool) f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ (f x).getD (g x) false) :=
  (hf.prodMk hg).comp computableInPolyTime_list_getD

private lemma pcons {b : α → Bool} {f : α → List Bool}
    (hb : ComputableInPolyTime ea encodeBool b)
    (hf : ComputableInPolyTime ea (id : List Bool → List Bool) f) :
    ComputableInPolyTime ea (id : List Bool → List Bool) (fun x ↦ b x :: f x) :=
  (hb.prodMk hf).comp computableInPolyTime_list_cons

private lemma pappend {f g : α → List Bool}
    (hf : ComputableInPolyTime ea (id : List Bool → List Bool) f)
    (hg : ComputableInPolyTime ea (id : List Bool → List Bool) g) :
    ComputableInPolyTime ea (id : List Bool → List Bool) (fun x ↦ f x ++ g x) :=
  (hf.prodMk hg).comp computableInPolyTime_list_append

private lemma toIdOut {f : α → β} (hf : ComputableInPolyTime ea eb f) :
    ComputableInPolyTime ea (id : List βΓ → List βΓ) (eb ∘ f) := by
  rcases computableInPolyTime_iff.mp hf with ⟨M⟩
  exact computableInPolyTime_iff.mpr ⟨{ M with outputsFun := fun a ↦ M.outputsFun a }⟩

private lemma ofIdOut {f : α → β}
    (hf : ComputableInPolyTime ea (id : List βΓ → List βΓ) (eb ∘ f)) :
    ComputableInPolyTime ea eb f := by
  rcases computableInPolyTime_iff.mp hf with ⟨M⟩
  exact computableInPolyTime_iff.mpr ⟨{ M with outputsFun := fun a ↦ M.outputsFun a }⟩

end CombHelpers

private lemma computableInPolyTime_list_drop :
    ComputableInPolyTime (encodeProdList (id : List Bool → List Bool) unaryUnit)
      (id : List Bool → List Bool) (fun p ↦ p.1.drop p.2) := by
  let enc := encodeProdList (id : List Bool → List Bool) unaryUnit
  have hlen : ComputableInPolyTime enc unaryUnit (fun p : List Bool × ℕ ↦ p.1.length) :=
    pfst.comp (computableInPolyTime_length (id : List Bool → List Bool))
  have hcnt : ComputableInPolyTime enc unaryUnit (fun p : List Bool × ℕ ↦ p.1.length - p.2) :=
    psubU hlen psnd
  refine (hcnt.build_bool_list (pgetD (pfst.comp pfst) (paddU (pfst.comp psnd) psnd))).of_eq
    fun ⟨L, k⟩ ↦ ?_
  refine List.ext_getElem (by simp) fun i h1 _ ↦ ?_
  simp only [List.length_map, List.length_range] at h1
  simp [List.getD_eq_getElem?_getD, show k + i < L.length by omega]

/-- Canonical normalization `normalizeBinaryBits` is computable in polynomial time. -/
theorem computableInPolyTime_normalizeBinaryBits :
    ComputableInPolyTime (id : List Bool → List Bool) (id : List Bool → List Bool)
      normalizeBinaryBits := by
  let idB : List Bool → List Bool := id
  let step : (List Bool × ℕ) × List Bool → List Bool :=
    fun p ↦ if p.2.headD false then p.2 else p.2.tail
  have hstrip : ∀ (init : List Bool → List Bool) (u : List Bool) (k : ℕ),
      (init u).length ≤ k → iterUnary step init u k = stripLeadingFalse (init u) := by
    intro init u
    have haux : ∀ (w : List Bool) (k : ℕ),
        w.length ≤ k → iterUnary step (fun _ ↦ w) u k = stripLeadingFalse w := by
      intro w; induction w with
      | nil =>
        intro k _; induction k with
        | zero => simp [iterUnary_zero, stripLeadingFalse]
        | succ k ih => rw [iterUnary_succ, ih (Nat.zero_le _)]; rfl
      | cons b ws ih =>
        intro k hk; cases k with
        | zero => simp at hk
        | succ k =>
          have hiter_eq : ∀ m,
              iterUnary step (fun _ ↦ b :: ws) u (m + 1) =
                iterUnary step (fun _ ↦ if b then b :: ws else ws) u m := fun m ↦ by
            induction m with
            | zero => simp [iterUnary_zero, iterUnary_succ, step]
            | succ m ihm => rw [iterUnary_succ, ihm, iterUnary_succ]
          rw [hiter_eq k]
          cases b
          · simp only [Bool.false_eq_true, ↓reduceIte, stripLeadingFalse]
            exact ih k (by simp at hk; omega)
          · simp only [↓reduceIte, stripLeadingFalse]
            clear ih hk
            induction k with
            | zero => simp [iterUnary_zero]
            | succ k ihk => rw [iterUnary_succ, ihk]; rfl
    have heq : ∀ m, iterUnary step init u m = iterUnary step (fun _ ↦ init u) u m := fun m ↦ by
      induction m with
      | zero => simp [iterUnary_zero]
      | succ m ihm => rw [iterUnary_succ, ihm, iterUnary_succ]
    intro k hk; rw [heq k]; exact haux (init u) k hk
  have hstep : ComputableInPolyTime
      (encodeProdList (encodeProdList idB unaryUnit) idB) idB step :=
    ComputableInPolyTime.ite (psnd.comp computableInPolyTime_list_headD)
      psnd (psnd.comp computableInPolyTime_list_tail)
  have hiter := (computableInPolyTime_length idB).iterate_unary
    computableInPolyTime_list_reverse hstep Polynomial.X fun u j ↦ by
      induction j with
      | zero => intro _; simp [iterUnary_zero, idB]
      | succ j ih =>
        intro hj
        have ih' := ih (by omega)
        rw [iterUnary_succ]; dsimp only [step]
        split_ifs
        · exact ih'
        · rcases hst : iterUnary step List.reverse u j with _ | ⟨_, tl⟩
          · simp
          · rw [hst, List.length_cons] at ih'
            simp only [List.tail_cons]
            omega
  exact (hiter.comp computableInPolyTime_list_reverse).of_eq fun bs ↦ by
    dsimp only [Function.comp_apply]
    rw [hstrip List.reverse bs (idB bs).length (by simp [idB]), normalizeBinaryBits_def]

/-- Decoding a bit list `bs : List Bool` to `ℕ` (encoded via `encodeBinaryNat`) is computable in
polynomial time. -/
theorem computableInPolyTime_ofBinaryBits :
    ComputableInPolyTime (id : List Bool → List Bool) encodeBinaryNat ofBinaryBits :=
  ofIdOut (computableInPolyTime_normalizeBinaryBits.of_eq normalizeBinaryBits_eq_encodeBinaryNat)

/-! ### Section 2: Unary ↔ Binary Conversions -/

private lemma encodeBinaryNat_two_pow (n : ℕ) :
    encodeBinaryNat (2 ^ n) = List.replicate n false ++ [true] := by
  induction n with
  | zero => simp [encodeBinaryNat_def, Nat.one_bits]
  | succ n ih =>
    rw [pow_succ', encodeBinaryNat_def, Nat.bit0_bits (2 ^ n) (Nat.ne_of_gt (Nat.two_pow_pos n)),
      ← encodeBinaryNat_def, ih, List.replicate_succ, List.cons_append]

/-- Computing `n ↦ 2 ^ n` from unary input to binary output is computable in polynomial time. -/
theorem computableInPolyTime_two_pow_unary_to_binary :
    ComputableInPolyTime unaryUnit encodeBinaryNat (fun n : ℕ ↦ 2 ^ n) := by
  have hrep : ComputableInPolyTime unaryUnit (id : List Bool → List Bool)
      (fun n : ℕ ↦ List.replicate n false ++ [true]) :=
    pappend
      (((pid (ea := unaryUnit)).prodMk (pconst false)).comp computableInPolyTime_list_replicate)
      (pconst [true])
  exact ofIdOut (hrep.of_eq fun n ↦ (encodeBinaryNat_two_pow n).symm)

/-- Computing the bit-length `n ↦ (encodeBinaryNat n).length` from binary to unary is computable
in polynomial time. -/
theorem computableInPolyTime_binary_bitLength :
    ComputableInPolyTime encodeBinaryNat unaryUnit (fun n : ℕ ↦ (encodeBinaryNat n).length) := by
  have hlen : ComputableInPolyTime (id : List Bool → List Bool) unaryUnit
      (fun L : List Bool ↦ L.length) :=
    computableInPolyTime_length (id : List Bool → List Bool)
  rcases computableInPolyTime_iff.mp hlen with ⟨M⟩
  exact computableInPolyTime_iff.mpr
    ⟨{ M with outputsFun := fun n ↦ by simpa using M.outputsFun (encodeBinaryNat n) }⟩

/-! ### Section 3: Binary Natural-Number Arithmetic (`encodeBinaryNat`) -/

private def addBitsStep (q : ((List Bool × List Bool) × ℕ) × List Bool) : List Bool :=
  let c := q.2.headD false
  let a := q.1.1.1.getD q.1.2 false
  let b := q.1.1.2.getD q.1.2 false
  ((a && b) || ((a != b) && c)) :: ((a != b) != c) :: q.2.tail

private def addBitsRaw (A B : List Bool) : List Bool :=
  (iterUnary addBitsStep (fun _ ↦ [false]) (A, B) (max A.length B.length + 1)).tail.reverse

private lemma addBitsStep_invariant (A B : List Bool) (k : ℕ) :
    let st := iterUnary addBitsStep (fun _ ↦ [false]) (A, B) k
    st.length = k + 1 ∧
    ofBinaryBits st.tail.reverse + (if st.headD false then 1 else 0) * 2 ^ k =
      ofBinaryBits (A.take k) + ofBinaryBits (B.take k) := by
  induction k with
  | zero => simp [iterUnary_zero]
  | succ k ih =>
    rcases ih with ⟨hlen, hval⟩
    rw [iterUnary_succ]; dsimp only [addBitsStep]
    generalize iterUnary addBitsStep (fun _ ↦ [false]) (A, B) k = st at hlen hval ⊢
    rcases st with _ | ⟨hd, tl⟩
    · simp at hlen
    · simp only [List.length_cons] at hlen
      have htl_len : tl.length = k := by omega
      refine ⟨by simp [htl_len], ?_⟩
      simp only [List.headD_cons, List.tail_cons, List.reverse_cons, ofBinaryBits_append,
        List.length_reverse, htl_len, ofBinaryBits_cons, ofBinaryBits_nil, pow_succ'] at hval ⊢
      rw [Nat.mul_comm (2 ^ k) _, ofBinaryBits_take_succ A k, ofBinaryBits_take_succ B k]
      cases hd <;> cases A.getD k false <;> cases B.getD k false <;>
        simp at hval ⊢ <;> omega

private lemma ofBinaryBits_addBitsRaw (A B : List Bool) :
    ofBinaryBits (addBitsRaw A B) = ofBinaryBits A + ofBinaryBits B := by
  let N := max A.length B.length + 1
  have hinv := addBitsStep_invariant A B N
  dsimp only [addBitsRaw, N] at hinv ⊢
  have hAN : A.take N = A := List.take_of_length_le (by omega)
  have hBN : B.take N = B := List.take_of_length_le (by omega)
  have hc0 : (iterUnary addBitsStep (fun _ ↦ [false]) (A, B) N).headD false = false := by
    have hltA : A.getD (max A.length B.length) false = false :=
      List.getD_eq_default _ _ (Nat.le_max_left _ _)
    have hltB : B.getD (max A.length B.length) false = false :=
      List.getD_eq_default _ _ (Nat.le_max_right _ _)
    simp only [N, iterUnary_succ, addBitsStep, hltA, hltB, List.headD_cons]
    cases (iterUnary addBitsStep (fun _ ↦ [false]) (A, B) (max A.length B.length)).headD false <;>
      rfl
  rw [hc0, hAN, hBN] at hinv
  simpa using hinv.2

private abbrev encBitsPair :=
  encodeProdList (id : List Bool → List Bool) (id : List Bool → List Bool)

private abbrev encBitsIter :=
  encodeProdList (encodeProdList encBitsPair unaryUnit) (id : List Bool → List Bool)

private lemma computableInPolyTime_maxBitsLen :
    ComputableInPolyTime encBitsPair unaryUnit
      (fun p : List Bool × List Bool ↦ max p.1.length p.2.length) := by
  let idB : List Bool → List Bool := id
  have hlenA : ComputableInPolyTime encBitsPair unaryUnit
      (fun p : List Bool × List Bool ↦ p.1.length) :=
    pfst.comp (computableInPolyTime_length idB)
  have hlenB : ComputableInPolyTime encBitsPair unaryUnit
      (fun p : List Bool × List Bool ↦ p.2.length) :=
    psnd.comp (computableInPolyTime_length idB)
  exact (ComputableInPolyTime.ite (pleU hlenA hlenB) hlenB hlenA).of_eq fun ⟨A, B⟩ ↦ by
    by_cases h : A.length ≤ B.length <;> simp [h, Nat.max_def]

private lemma computableInPolyTime_iterStateHead :
    ComputableInPolyTime encBitsIter encodeBool
      (fun q : ((List Bool × List Bool) × ℕ) × List Bool ↦ q.2.headD false) :=
  psnd.comp computableInPolyTime_list_headD

private lemma computableInPolyTime_iterFstBit :
    ComputableInPolyTime encBitsIter encodeBool
      (fun q : ((List Bool × List Bool) × ℕ) × List Bool ↦ q.1.1.1.getD q.1.2 false) :=
  pgetD ((pfst.comp pfst).comp pfst) (pfst.comp psnd)

private lemma computableInPolyTime_iterSndBit :
    ComputableInPolyTime encBitsIter encodeBool
      (fun q : ((List Bool × List Bool) × ℕ) × List Bool ↦ q.1.1.2.getD q.1.2 false) :=
  pgetD ((pfst.comp pfst).comp psnd) (pfst.comp psnd)

private lemma computableInPolyTime_addBitsRaw :
    ComputableInPolyTime encBitsPair (id : List Bool → List Bool)
      (fun p : List Bool × List Bool ↦ addBitsRaw p.1 p.2) := by
  let idB : List Bool → List Bool := id
  have hbound : ComputableInPolyTime encBitsPair unaryUnit
      (fun p : List Bool × List Bool ↦ max p.1.length p.2.length + 1) :=
    paddU computableInPolyTime_maxBitsLen (pconst 1)
  have hc := computableInPolyTime_iterStateHead
  have ha := computableInPolyTime_iterFstBit
  have hb := computableInPolyTime_iterSndBit
  have haxb := (ha.beq_bool hb).not
  have hs := (haxb.beq_bool hc).not
  have hc' := (ha.and hb).or (haxb.and hc)
  have hstep : ComputableInPolyTime encBitsIter idB addBitsStep :=
    (pcons hc' (pcons hs (psnd.comp computableInPolyTime_list_tail))).of_eq
      fun ⟨⟨⟨A, B⟩, k⟩, st⟩ ↦ by
      dsimp only [addBitsStep, Function.comp_apply]
      have h1 : (!(A.getD k false == B.getD k false)) = (A.getD k false != B.getD k false) := by
        cases A.getD k false <;> cases B.getD k false <;> rfl
      have h2 : (!((A.getD k false != B.getD k false) == st.headD false)) =
          ((A.getD k false != B.getD k false) != st.headD false) := by
        cases (A.getD k false != B.getD k false) <;> cases st.headD false <;> rfl
      rw [h1, h2]
  have hiter := hbound.iterate_unary (pconst [false]) hstep
    (Polynomial.X + Polynomial.C 2) fun ⟨A, B⟩ j hj ↦ by
      rw [(addBitsStep_invariant A B j).1]
      simp only [encBitsPair, length_encodeProdList, id_eq, Polynomial.eval_add,
        Polynomial.eval_X, Polynomial.eval_C] at hj ⊢
      have hmax : max A.length B.length ≤ A.length + B.length := Nat.max_le.mpr ⟨by omega, by omega⟩
      omega
  exact ((hiter.comp computableInPolyTime_list_tail).comp computableInPolyTime_list_reverse).of_eq
    fun ⟨_, _⟩ ↦ rfl

/-- Binary addition `(a, b) ↦ a + b` under `encodeBinaryNat` is computable in polynomial time. -/
theorem computableInPolyTime_add_nat_binary :
    ComputableInPolyTime (encodeProdList encodeBinaryNat encodeBinaryNat) encodeBinaryNat
      (fun p : ℕ × ℕ ↦ p.1 + p.2) := by
  let idB : List Bool → List Bool := id
  have hpair : ComputableInPolyTime (encodeProdList encodeBinaryNat encodeBinaryNat)
      (encodeProdList idB idB) (fun p : ℕ × ℕ ↦ (encodeBinaryNat p.1, encodeBinaryNat p.2)) :=
    (toIdOut (pfst (ea := encodeBinaryNat) (eb := encodeBinaryNat))).prodMk
      (toIdOut (psnd (ea := encodeBinaryNat) (eb := encodeBinaryNat)))
  refine ofIdOut (((hpair.comp computableInPolyTime_addBitsRaw).comp
    computableInPolyTime_normalizeBinaryBits).of_eq fun ⟨a, b⟩ ↦ ?_)
  dsimp only [Function.comp_apply]
  rw [normalizeBinaryBits_eq_encodeBinaryNat, ofBinaryBits_addBitsRaw,
    ofBinaryBits_encodeBinaryNat, ofBinaryBits_encodeBinaryNat]

/-- Binary successor `n ↦ n + 1` under `encodeBinaryNat` is computable in polynomial time. -/
theorem computableInPolyTime_succ_nat_binary :
    ComputableInPolyTime encodeBinaryNat encodeBinaryNat Nat.succ :=
  (((pid (ea := encodeBinaryNat)).prodMk (pconst 1)).comp
    computableInPolyTime_add_nat_binary).of_eq fun _ ↦ rfl

/-- Converting unary `n` (`unaryUnit`) to binary `n` (`encodeBinaryNat`) is computable in
polynomial time. -/
theorem computableInPolyTime_unary_to_binary :
    ComputableInPolyTime unaryUnit encodeBinaryNat id := by
  let idB : List Bool → List Bool := id
  have hsuccBits : ComputableInPolyTime idB idB
      (fun bs : List Bool ↦ encodeBinaryNat (ofBinaryBits bs + 1)) :=
    toIdOut (computableInPolyTime_ofBinaryBits.comp computableInPolyTime_succ_nat_binary)
  have hinv : ∀ (n k : ℕ),
      iterUnary ((fun bs ↦ encodeBinaryNat (ofBinaryBits bs + 1)) ∘ Prod.snd)
        (fun _ ↦ []) n k = encodeBinaryNat k := fun n k ↦ by
    induction k with
    | zero => simp [iterUnary_zero]
    | succ k ih => rw [iterUnary_succ, ih, Function.comp_apply, ofBinaryBits_encodeBinaryNat]
  have hiter := (pid (ea := unaryUnit)).iterate_unary (pconst []) (psnd.comp hsuccBits)
    (Polynomial.X + Polynomial.C 1) fun n j hj ↦ by
      rw [hinv n j]
      have hlog : Nat.log 2 j ≤ n := by
        rcases eq_or_ne j 0 with rfl | _
        · simp
        · exact (Nat.log_mono_right hj).trans (Nat.log_le_self 2 n)
      have hlen := length_encodeBinaryNat_le j
      simp only [length_unaryUnit, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
      omega
  exact ofIdOut (hiter.of_eq fun n ↦ hinv n n)

private def cmpLeStep (q : ((List Bool × List Bool) × ℕ) × List Bool) : List Bool :=
  if q.1.1.1.getD q.1.2 false == q.1.1.2.getD q.1.2 false then q.2
  else [q.1.1.2.getD q.1.2 false]

private lemma ofBinaryBits_take_le_iff (A B : List Bool) (k : ℕ) :
    iterUnary cmpLeStep (fun _ ↦ [true]) (A, B) k =
      [decide (ofBinaryBits (A.take k) ≤ ofBinaryBits (B.take k))] := by
  have hbound : ∀ (L : List Bool) (j : ℕ), ofBinaryBits (L.take j) < 2 ^ j := fun L j ↦ by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [ofBinaryBits_take_succ, pow_succ']
      cases L.getD j false <;> simp <;> omega
  induction k with
  | zero => simp [iterUnary_zero]
  | succ k ih =>
    rw [iterUnary_succ, ih]; dsimp only [cmpLeStep]
    rw [ofBinaryBits_take_succ A k, ofBinaryBits_take_succ B k]
    have hA := hbound A k; have hB := hbound B k
    cases A.getD k false <;> cases B.getD k false <;> simp <;> omega

/-- Binary less-or-equal comparison `(a, b) ↦ decide (a ≤ b)` under `encodeBinaryNat` is
computable in polynomial time. -/
theorem computableInPolyTime_le_nat_binary :
    ComputableInPolyTime (encodeProdList encodeBinaryNat encodeBinaryNat) encodeBool
      (fun p : ℕ × ℕ ↦ decide (p.1 ≤ p.2)) := by
  let idB : List Bool → List Bool := id
  have hbound := computableInPolyTime_maxBitsLen
  have ha := computableInPolyTime_iterFstBit
  have hb := computableInPolyTime_iterSndBit
  have hstep : ComputableInPolyTime encBitsIter idB cmpLeStep :=
    (ComputableInPolyTime.ite (ha.beq_bool hb) psnd
      (hb.comp computableInPolyTime_list_encodeBool_to_list)).of_eq fun ⟨⟨⟨_, _⟩, _⟩, _⟩ ↦ rfl
  have hiter := hbound.iterate_unary (pconst [true]) hstep
    (Polynomial.C 1) fun ⟨A, B⟩ j _ ↦ by rw [ofBinaryBits_take_le_iff]; simp
  have hcmpBits : ComputableInPolyTime encBitsPair encodeBool
      (fun p : List Bool × List Bool ↦ decide (ofBinaryBits p.1 ≤ ofBinaryBits p.2)) :=
    (hiter.comp computableInPolyTime_list_headD).of_eq fun ⟨A, B⟩ ↦ by
      dsimp only [Function.comp_apply]
      rw [ofBinaryBits_take_le_iff,
        List.take_of_length_le (Nat.le_max_left A.length B.length),
        List.take_of_length_le (Nat.le_max_right A.length B.length)]
      rfl
  have hpair : ComputableInPolyTime (encodeProdList encodeBinaryNat encodeBinaryNat) encBitsPair
      (fun p : ℕ × ℕ ↦ (encodeBinaryNat p.1, encodeBinaryNat p.2)) :=
    (toIdOut (pfst (ea := encodeBinaryNat) (eb := encodeBinaryNat))).prodMk
      (toIdOut (psnd (ea := encodeBinaryNat) (eb := encodeBinaryNat)))
  exact (hpair.comp hcmpBits).of_eq fun ⟨a, b⟩ ↦ by simp

/-- Binary strict less-than comparison `(a, b) ↦ decide (a < b)` under `encodeBinaryNat` is
computable in polynomial time. -/
theorem computableInPolyTime_lt_nat_binary :
    ComputableInPolyTime (encodeProdList encodeBinaryNat encodeBinaryNat) encodeBool
      (fun p : ℕ × ℕ ↦ decide (p.1 < p.2)) :=
  (((pfst (ea := encodeBinaryNat) (eb := encodeBinaryNat)).comp
      computableInPolyTime_succ_nat_binary).prodMk
    (psnd (ea := encodeBinaryNat) (eb := encodeBinaryNat))).comp
    computableInPolyTime_le_nat_binary

/-- Binary equality test `(a, b) ↦ decide (a = b)` under `encodeBinaryNat` is computable in
polynomial time. -/
theorem computableInPolyTime_eq_nat_binary :
    ComputableInPolyTime (encodeProdList encodeBinaryNat encodeBinaryNat) encodeBool
      (fun p : ℕ × ℕ ↦ decide (p.1 = p.2)) := by
  refine (computableInPolyTime_le_nat_binary.and
    (((psnd (ea := encodeBinaryNat) (eb := encodeBinaryNat)).prodMk
      (pfst (ea := encodeBinaryNat) (eb := encodeBinaryNat))).comp
      computableInPolyTime_le_nat_binary)).of_eq fun ⟨a, b⟩ ↦ ?_
  by_cases h : a = b
  · simp [h]
  · simp only [Function.comp_apply, decide_eq_false h, Bool.and_eq_false_iff,
      decide_eq_false_iff_not]; omega

private def subBitsStep (q : ((List Bool × List Bool) × ℕ) × List Bool) : List Bool :=
  let bw := q.2.headD false
  let a := q.1.1.1.getD q.1.2 false
  let b := q.1.1.2.getD q.1.2 false
  ((!a && (b || bw)) || (b && bw)) :: ((a != b) != bw) :: q.2.tail

private def subBitsRaw (A B : List Bool) : List Bool :=
  (iterUnary subBitsStep (fun _ ↦ [false]) (A, B) (max A.length B.length)).tail.reverse

private lemma subBitsStep_invariant (A B : List Bool) (k : ℕ) :
    let st := iterUnary subBitsStep (fun _ ↦ [false]) (A, B) k
    st.length = k + 1 ∧
    ofBinaryBits st.tail.reverse + ofBinaryBits (B.take k) =
      ofBinaryBits (A.take k) + (if st.headD false then 1 else 0) * 2 ^ k := by
  induction k with
  | zero => simp [iterUnary_zero]
  | succ k ih =>
    rcases ih with ⟨hlen, hval⟩
    rw [iterUnary_succ]; dsimp only [subBitsStep]
    generalize iterUnary subBitsStep (fun _ ↦ [false]) (A, B) k = st at hlen hval ⊢
    rcases st with _ | ⟨hd, tl⟩
    · simp at hlen
    · simp only [List.length_cons] at hlen
      have htl_len : tl.length = k := by omega
      refine ⟨by simp [htl_len], ?_⟩
      simp only [List.headD_cons, List.tail_cons, List.reverse_cons, ofBinaryBits_append,
        List.length_reverse, htl_len, ofBinaryBits_cons, ofBinaryBits_nil, pow_succ'] at hval ⊢
      rw [Nat.mul_comm (2 ^ k) _, ofBinaryBits_take_succ A k, ofBinaryBits_take_succ B k]
      cases hd <;> cases A.getD k false <;> cases B.getD k false <;>
        simp at hval ⊢ <;> omega

private lemma ofBinaryBits_subBitsRaw_of_le (A B : List Bool)
    (hle : ofBinaryBits B ≤ ofBinaryBits A) :
    ofBinaryBits (subBitsRaw A B) = ofBinaryBits A - ofBinaryBits B := by
  let N := max A.length B.length
  have hinv := subBitsStep_invariant A B N
  dsimp only [subBitsRaw, N] at hinv ⊢
  rw [List.take_of_length_le (Nat.le_max_left _ _),
    List.take_of_length_le (Nat.le_max_right _ _)] at hinv
  generalize iterUnary subBitsStep (fun _ ↦ [false]) (A, B) (max A.length B.length) = st at hinv ⊢
  rcases st with _ | ⟨bw, tl⟩
  · simp at hinv
  · simp only [List.length_cons, List.tail_cons, List.headD_cons] at hinv ⊢
    have htl_len : tl.reverse.length = max A.length B.length := by
      rw [List.length_reverse]; omega
    have hbound : ofBinaryBits tl.reverse < 2 ^ max A.length B.length := by
      calc ofBinaryBits tl.reverse < 2 ^ tl.reverse.length := ofBinaryBits_lt_two_pow _
        _ = 2 ^ max A.length B.length := by rw [htl_len]
    cases bw <;> simp at hinv <;> omega

private lemma computableInPolyTime_subBitsRaw :
    ComputableInPolyTime encBitsPair (id : List Bool → List Bool)
      (fun p : List Bool × List Bool ↦ subBitsRaw p.1 p.2) := by
  let idB : List Bool → List Bool := id
  have hbound := computableInPolyTime_maxBitsLen
  have hbw := computableInPolyTime_iterStateHead
  have ha := computableInPolyTime_iterFstBit
  have hb := computableInPolyTime_iterSndBit
  have haxb := (ha.beq_bool hb).not
  have hd := (haxb.beq_bool hbw).not
  have hbw' := (ha.not.and (hb.or hbw)).or (hb.and hbw)
  have hstep : ComputableInPolyTime encBitsIter idB subBitsStep :=
    (pcons hbw' (pcons hd (psnd.comp computableInPolyTime_list_tail))).of_eq
      fun ⟨⟨⟨A, B⟩, k⟩, st⟩ ↦ by
      dsimp only [subBitsStep, Function.comp_apply]
      have h1 : (!(A.getD k false == B.getD k false)) = (A.getD k false != B.getD k false) := by
        cases A.getD k false <;> cases B.getD k false <;> rfl
      have h2 : (!((A.getD k false != B.getD k false) == st.headD false)) =
          ((A.getD k false != B.getD k false) != st.headD false) := by
        cases (A.getD k false != B.getD k false) <;> cases st.headD false <;> rfl
      rw [h1, h2]
  have hiter := hbound.iterate_unary (pconst [false]) hstep
    (Polynomial.X + Polynomial.C 1) fun ⟨A, B⟩ j hj ↦ by
      rw [(subBitsStep_invariant A B j).1]
      simp only [encBitsPair, length_encodeProdList, id_eq, Polynomial.eval_add,
        Polynomial.eval_X, Polynomial.eval_C] at hj ⊢
      have hmax : max A.length B.length ≤ A.length + B.length := Nat.max_le.mpr ⟨by omega, by omega⟩
      omega
  exact ((hiter.comp computableInPolyTime_list_tail).comp computableInPolyTime_list_reverse).of_eq
    fun ⟨_, _⟩ ↦ rfl

/-- Binary truncated subtraction `(a, b) ↦ a - b` under `encodeBinaryNat` is computable in
polynomial time. -/
theorem computableInPolyTime_sub_nat_binary :
    ComputableInPolyTime (encodeProdList encodeBinaryNat encodeBinaryNat) encodeBinaryNat
      (fun p : ℕ × ℕ ↦ p.1 - p.2) := by
  let idB : List Bool → List Bool := id
  let enc := encodeProdList encodeBinaryNat encodeBinaryNat
  have hpair : ComputableInPolyTime enc (encodeProdList idB idB)
      (fun p : ℕ × ℕ ↦ (encodeBinaryNat p.1, encodeBinaryNat p.2)) :=
    (toIdOut (pfst (ea := encodeBinaryNat) (eb := encodeBinaryNat))).prodMk
      (toIdOut (psnd (ea := encodeBinaryNat) (eb := encodeBinaryNat)))
  have hraw : ComputableInPolyTime enc encodeBinaryNat
      (fun p : ℕ × ℕ ↦ ofBinaryBits (subBitsRaw (encodeBinaryNat p.1) (encodeBinaryNat p.2))) :=
    ofIdOut (((hpair.comp computableInPolyTime_subBitsRaw).comp
      computableInPolyTime_normalizeBinaryBits).of_eq fun ⟨_, _⟩ ↦ by
        dsimp only [Function.comp_apply]
        rw [normalizeBinaryBits_eq_encodeBinaryNat])
  refine (ComputableInPolyTime.ite
    (((psnd (ea := encodeBinaryNat) (eb := encodeBinaryNat)).prodMk
      (pfst (ea := encodeBinaryNat) (eb :=
        encodeBinaryNat))).comp computableInPolyTime_le_nat_binary)
    hraw (pconst 0)).of_eq fun ⟨a, b⟩ ↦ ?_
  by_cases h : b ≤ a
  · simp [h, ofBinaryBits_subBitsRaw_of_le (encodeBinaryNat a) (encodeBinaryNat b) (by simpa)]
  · simp [h, show a - b = 0 by omega]

/-- Left dyadic shift `(n, k) ↦ n * 2 ^ k` (with `n` in binary and `k` in unary) is computable in
polynomial time. -/
theorem computableInPolyTime_shiftLeft_unary :
    ComputableInPolyTime (encodeProdList encodeBinaryNat unaryUnit) encodeBinaryNat
      (fun p : ℕ × ℕ ↦ p.1 * 2 ^ p.2) := by
  let idB : List Bool → List Bool := id
  let enc := encodeProdList encodeBinaryNat unaryUnit
  have hzeros : ComputableInPolyTime enc idB (fun p : ℕ × ℕ ↦ List.replicate p.2 false) :=
    ((psnd (ea := encodeBinaryNat) (eb := unaryUnit)).prodMk (pconst false)).comp
      computableInPolyTime_list_replicate
  have hbits : ComputableInPolyTime enc idB (fun p : ℕ × ℕ ↦ encodeBinaryNat p.1) :=
    toIdOut (pfst (ea := encodeBinaryNat) (eb := unaryUnit))
  refine ofIdOut (((pappend hzeros hbits).comp computableInPolyTime_normalizeBinaryBits).of_eq
    fun ⟨n, k⟩ ↦ ?_)
  dsimp only [Function.comp_apply]
  rw [normalizeBinaryBits_eq_encodeBinaryNat, ofBinaryBits_append, ofBinaryBits_encodeBinaryNat]
  have hz : ofBinaryBits (List.replicate k false) = 0 := by
    induction k with | zero => rfl | succ k ih => simp [List.replicate_succ, ih]
  rw [hz, List.length_replicate, zero_add, Nat.mul_comm]

/-- Right dyadic shift `(n, k) ↦ n / 2 ^ k` (with `n` in binary and `k` in unary) is computable
in polynomial time. -/
theorem computableInPolyTime_shiftRight_unary :
    ComputableInPolyTime (encodeProdList encodeBinaryNat unaryUnit) encodeBinaryNat
      (fun p : ℕ × ℕ ↦ p.1 / 2 ^ p.2) := by
  let idB : List Bool → List Bool := id
  let enc := encodeProdList encodeBinaryNat unaryUnit
  have hbits : ComputableInPolyTime enc idB (fun p : ℕ × ℕ ↦ encodeBinaryNat p.1) :=
    toIdOut (pfst (ea := encodeBinaryNat) (eb := unaryUnit))
  have hdrop := (hbits.prodMk (psnd (ea := encodeBinaryNat) (eb := unaryUnit))).comp
    computableInPolyTime_list_drop
  have hdrop_succ : ∀ (L : List Bool) (k : ℕ), L.drop (k + 1) = L.tail.drop k := fun L k ↦ by
    cases L <;> simp
  refine ofIdOut (hdrop.of_eq fun ⟨n, k⟩ ↦ ?_)
  dsimp only [Function.comp_apply]
  induction k generalizing n with
  | zero => simp
  | succ k ih =>
    rw [hdrop_succ, pow_succ', ← Nat.div_div_eq_div_mul, ← ih (n / 2)]
    have htail : (encodeBinaryNat n).tail = encodeBinaryNat (n / 2) := by
      rw [encodeBinaryNat_def, encodeBinaryNat_def, ← Nat.div2_val, Nat.div2_bits_eq_tail]
    rw [htail]

/-- Binary multiplication `(a, b) ↦ a * b` under `encodeBinaryNat` is computable in polynomial
time. -/
theorem computableInPolyTime_mul_nat_binary :
    ComputableInPolyTime (encodeProdList encodeBinaryNat encodeBinaryNat) encodeBinaryNat
      (fun p : ℕ × ℕ ↦ p.1 * p.2) := by
  let idB : List Bool → List Bool := id
  let enc0 := encodeProdList encodeBinaryNat encodeBinaryNat
  let enc := encodeProdList (encodeProdList enc0 unaryUnit) idB
  have hbound : ComputableInPolyTime enc0 unaryUnit
      (fun p : ℕ × ℕ ↦ (encodeBinaryNat p.2).length) :=
    (psnd (ea := encodeBinaryNat) (eb := encodeBinaryNat)).comp
      computableInPolyTime_binary_bitLength
  let step : ((ℕ × ℕ) × ℕ) × List Bool → List Bool :=
    fun q ↦ if (encodeBinaryNat q.1.1.2).getD q.1.2 false then
      encodeBinaryNat (ofBinaryBits q.2 + q.1.1.1 * 2 ^ q.1.2)
    else q.2
  have hinv : ∀ (a b k : ℕ),
      iterUnary step (fun _ ↦ []) (a, b) k =
        encodeBinaryNat (a * ofBinaryBits ((encodeBinaryNat b).take k)) := fun a b k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [iterUnary_succ, ih]; dsimp only [step]
      rw [ofBinaryBits_take_succ (encodeBinaryNat b) k]
      cases (encodeBinaryNat b).getD k false <;> simp [ofBinaryBits_encodeBinaryNat, Nat.mul_add]
  have hbit : ComputableInPolyTime enc encodeBool
      (fun q : ((ℕ × ℕ) × ℕ) × List Bool ↦ (encodeBinaryNat q.1.1.2).getD q.1.2 false) :=
    pgetD (toIdOut ((pfst.comp pfst).comp psnd)) (pfst.comp psnd)
  have hterm : ComputableInPolyTime enc encodeBinaryNat
      (fun q : ((ℕ × ℕ) × ℕ) × List Bool ↦ q.1.1.1 * 2 ^ q.1.2) :=
    (((pfst.comp pfst).comp pfst).prodMk (pfst.comp psnd)).comp computableInPolyTime_shiftLeft_unary
  have hsum : ComputableInPolyTime enc idB
      (fun q : ((ℕ × ℕ) × ℕ) × List Bool ↦
        encodeBinaryNat (ofBinaryBits q.2 + q.1.1.1 * 2 ^ q.1.2)) :=
    toIdOut (((psnd.comp computableInPolyTime_ofBinaryBits).prodMk hterm).comp
      computableInPolyTime_add_nat_binary)
  have hiter := hbound.iterate_unary (pconst []) (step := step)
    (ComputableInPolyTime.ite hbit hsum psnd)
    (Polynomial.X + Polynomial.C 1) fun ⟨a, b⟩ j _ ↦ by
      rw [hinv a b j]
      have htake_le : ofBinaryBits ((encodeBinaryNat b).take j) ≤ b := by
        have hsp : encodeBinaryNat b =
            (encodeBinaryNat b).take j ++ (encodeBinaryNat b).drop j :=
          (List.take_append_drop j (encodeBinaryNat b)).symm
        have hval := congrArg ofBinaryBits hsp
        rw [ofBinaryBits_encodeBinaryNat, ofBinaryBits_append] at hval
        omega
      have hprod_le : a * ofBinaryBits ((encodeBinaryNat b).take j) ≤ a * b :=
        Nat.mul_le_mul_left a htake_le
      have ha_le : a < 2 ^ (encodeBinaryNat a).length := by
        simpa using ofBinaryBits_lt_two_pow (encodeBinaryNat a)
      have hb_le : b < 2 ^ (encodeBinaryNat b).length := by
        simpa using ofBinaryBits_lt_two_pow (encodeBinaryNat b)
      have hpow : a * b < 2 ^ ((encodeBinaryNat a).length + (encodeBinaryNat b).length) := by
        rw [pow_add]; exact Nat.mul_lt_mul_of_lt_of_lt ha_le hb_le
      have hlen := length_encodeBinaryNat_le (a * ofBinaryBits ((encodeBinaryNat b).take j))
      have hlog : Nat.log 2 (a * ofBinaryBits ((encodeBinaryNat b).take j)) ≤
          (encodeBinaryNat a).length + (encodeBinaryNat b).length := by
        rcases eq_or_ne (a * ofBinaryBits ((encodeBinaryNat b).take j)) 0 with h0 | hne
        · simp [h0]
        · exact le_of_lt ((Nat.log_lt_iff_lt_pow (by decide) hne).mpr
            (lt_of_le_of_lt hprod_le hpow))
      simp only [enc0, length_encodeProdList, Polynomial.eval_add, Polynomial.eval_X,
        Polynomial.eval_C]
      omega
  refine ofIdOut (hiter.of_eq fun ⟨a, b⟩ ↦ ?_)
  dsimp only [Function.comp_apply]
  rw [hinv a b (encodeBinaryNat b).length, List.take_length, ofBinaryBits_encodeBinaryNat]

private def divPrefix (a n k : ℕ) : ℕ :=
  ofBinaryBits ((encodeBinaryNat a).drop (n - k))

private lemma divPrefix_zero (a n : ℕ) (hn : (encodeBinaryNat a).length ≤ n) :
    divPrefix a n 0 = 0 := by
  simp [divPrefix, List.drop_of_length_le hn]

private lemma divPrefix_succ (a n k : ℕ) (hk : k < n) :
    divPrefix a n (k + 1) =
      2 * divPrefix a n k + (if (encodeBinaryNat a).getD (n - 1 - k) false then 1 else 0) := by
  have hdrop : ∀ (L : List Bool) (i : ℕ),
      ofBinaryBits (L.drop i) =
        (if L.getD i false then 1 else 0) + 2 * ofBinaryBits (L.drop (i + 1)) := fun L i ↦ by
    induction L generalizing i with
    | nil => simp
    | cons x xs ih =>
      cases i with
      | zero => simp
      | succ i => simp [ih i]
  dsimp only [divPrefix]
  rw [show n - (k + 1) = n - 1 - k by omega, hdrop (encodeBinaryNat a) (n - 1 - k),
    show n - 1 - k + 1 = n - k by omega]
  ring

private lemma divPrefix_eq_self (a n : ℕ) : divPrefix a n n = a := by simp [divPrefix]

/-- Binary remainder `(a, b) ↦ a % b` under `encodeBinaryNat` is computable in polynomial time. -/
theorem computableInPolyTime_mod_nat_binary :
    ComputableInPolyTime (encodeProdList encodeBinaryNat encodeBinaryNat) encodeBinaryNat
      (fun p : ℕ × ℕ ↦ p.1 % p.2) := by
  let idB : List Bool → List Bool := id
  let enc0 := encodeProdList encodeBinaryNat encodeBinaryNat
  let enc := encodeProdList (encodeProdList enc0 unaryUnit) idB
  have hbound : ComputableInPolyTime enc0 unaryUnit
      (fun p : ℕ × ℕ ↦ (encodeBinaryNat p.1).length) :=
    (pfst (ea := encodeBinaryNat) (eb := encodeBinaryNat)).comp
      computableInPolyTime_binary_bitLength
  let step : ((ℕ × ℕ) × ℕ) × List Bool → List Bool := fun q ↦
    let a := q.1.1.1; let b := q.1.1.2; let k := q.1.2
    let bit := (encodeBinaryNat a).getD ((encodeBinaryNat a).length - 1 - k) false
    let r' := 2 * ofBinaryBits q.2 + (if bit then 1 else 0)
    if decide (b ≤ r') then encodeBinaryNat (r' - b) else encodeBinaryNat r'
  have hinv_rem : ∀ (a b k : ℕ), k ≤ (encodeBinaryNat a).length →
      iterUnary step (fun _ ↦ []) (a, b) k =
        encodeBinaryNat (divPrefix a (encodeBinaryNat a).length k % b) := fun a b k hk ↦ by
    induction k with
    | zero => simp [iterUnary_zero, divPrefix_zero a (encodeBinaryNat a).length le_rfl]
    | succ k ih =>
      rw [iterUnary_succ, ih (by omega)]
      dsimp only [step]
      rw [ofBinaryBits_encodeBinaryNat, divPrefix_succ a (encodeBinaryNat a).length k (by omega)]
      set x := divPrefix a (encodeBinaryNat a).length k
      set d := if (encodeBinaryNat a).getD ((encodeBinaryNat a).length - 1 - k) false then 1 else 0
      rcases eq_or_ne b 0 with rfl | hb0
      · simp
      · have hbp : 0 < b := Nat.pos_of_ne_zero hb0
        have hx_lt : x % b < b := Nat.mod_lt x hbp
        have hd_le : d ≤ 1 := by dsimp [d]; split_ifs <;> omega
        have hdecomp : 2 * x + d = b * (2 * (x / b)) + (2 * (x % b) + d) := by
          have hdm := Nat.div_add_mod x b
          linarith
        have hmod_step : (2 * x + d) % b = (2 * (x % b) + d) % b := by
          conv_lhs => rw [hdecomp]
          exact Nat.mul_add_mod b (2 * (x / b)) (2 * (x % b) + d)
        rw [hmod_step]
        by_cases hle : b ≤ 2 * (x % b) + d
        · simp only [hle, decide_true, ↓reduceIte]
          congr 1
          have hsub : 2 * (x % b) + d = b + (2 * (x % b) + d - b) := by omega
          have hrem_lt : 2 * (x % b) + d - b < b := by omega
          rw [hsub, Nat.add_mod_left, Nat.add_sub_cancel_left]
          exact (Nat.mod_eq_of_lt hrem_lt).symm
        · simp only [hle, decide_false, Bool.false_eq_true, ↓reduceIte]
          congr 1
          have hrem_lt : 2 * (x % b) + d < b := by omega
          exact (Nat.mod_eq_of_lt hrem_lt).symm
  have hn_enc : ComputableInPolyTime enc unaryUnit
      (fun q : ((ℕ × ℕ) × ℕ) × List Bool ↦ (encodeBinaryNat q.1.1.1).length) :=
    (pfst.comp pfst).comp hbound
  have hidx_enc : ComputableInPolyTime enc unaryUnit
      (fun q : ((ℕ × ℕ) × ℕ) × List Bool ↦ (encodeBinaryNat q.1.1.1).length - 1 - q.1.2) :=
    psubU (psubU hn_enc (pconst 1)) (pfst.comp psnd)
  have hbit_enc : ComputableInPolyTime enc encodeBool
      (fun q : ((ℕ × ℕ) × ℕ) × List Bool ↦
        (encodeBinaryNat q.1.1.1).getD ((encodeBinaryNat q.1.1.1).length - 1 - q.1.2) false) :=
    pgetD (toIdOut ((pfst.comp pfst).comp pfst)) hidx_enc
  have hr_enc : ComputableInPolyTime enc encodeBinaryNat
      (fun q : ((ℕ × ℕ) × ℕ) × List Bool ↦ ofBinaryBits q.2) :=
    psnd.comp computableInPolyTime_ofBinaryBits
  have hr'_enc : ComputableInPolyTime enc encodeBinaryNat
      (fun q : ((ℕ × ℕ) × ℕ) × List Bool ↦
        2 * ofBinaryBits q.2 +
          if (encodeBinaryNat q.1.1.1).getD
            ((encodeBinaryNat q.1.1.1).length - 1 - q.1.2) false then 1 else 0) :=
    (((hr_enc.prodMk hr_enc).comp computableInPolyTime_add_nat_binary).prodMk
      (ComputableInPolyTime.ite hbit_enc (pconst 1) (pconst 0))).comp
      computableInPolyTime_add_nat_binary |>.of_eq fun q ↦ by
        dsimp only [Function.comp_apply]; omega
  have hb_enc : ComputableInPolyTime enc encodeBinaryNat
      (fun q : ((ℕ × ℕ) × ℕ) × List Bool ↦ q.1.1.2) := (pfst.comp pfst).comp psnd
  have hstep_enc : ComputableInPolyTime enc idB
      (fun q : ((ℕ × ℕ) × ℕ) × List Bool ↦ step q) :=
    ComputableInPolyTime.ite ((hb_enc.prodMk hr'_enc).comp computableInPolyTime_le_nat_binary)
      (toIdOut ((hr'_enc.prodMk hb_enc).comp computableInPolyTime_sub_nat_binary))
      (toIdOut hr'_enc)
  have hiter := hbound.iterate_unary (pconst []) (step := step) hstep_enc
    (Polynomial.X + Polynomial.C 1) fun ⟨a, b⟩ j hj ↦ by
      rw [hinv_rem a b j hj]
      have hmod_le : divPrefix a (encodeBinaryNat a).length j % b ≤ a := by
        have hle_a : divPrefix a (encodeBinaryNat a).length j ≤ a := by
          have hsp : encodeBinaryNat a =
              (encodeBinaryNat a).take ((encodeBinaryNat a).length - j) ++
                (encodeBinaryNat a).drop ((encodeBinaryNat a).length - j) :=
            (List.take_append_drop _ _).symm
          have hv := congrArg ofBinaryBits hsp
          rw [ofBinaryBits_encodeBinaryNat, ofBinaryBits_append] at hv
          have hpow : 1 ≤ 2 ^ ((encodeBinaryNat a).take ((encodeBinaryNat a).length - j)).length :=
            Nat.one_le_two_pow
          dsimp [divPrefix]; nlinarith
        exact (Nat.mod_le _ b).trans hle_a
      have hlen := length_encodeBinaryNat_le (divPrefix a (encodeBinaryNat a).length j % b)
      have ha_lt : a < 2 ^ ((encodeBinaryNat a).length + 1) :=
        lt_of_lt_of_le (by simpa using ofBinaryBits_lt_two_pow (encodeBinaryNat a))
          (Nat.pow_le_pow_right (by decide) (Nat.le_succ _))
      have hlog : Nat.log 2 (divPrefix a (encodeBinaryNat a).length j % b) ≤
          (encodeBinaryNat a).length := by
        rcases eq_or_ne (divPrefix a (encodeBinaryNat a).length j % b) 0 with h0 | hne
        · simp [h0]
        · exact Nat.lt_succ_iff.mp ((Nat.log_lt_iff_lt_pow (by decide) hne).mpr
            (lt_of_le_of_lt hmod_le ha_lt))
      simp only [enc0, length_encodeProdList, Polynomial.eval_add, Polynomial.eval_X,
        Polynomial.eval_C]
      omega
  refine (hiter.comp computableInPolyTime_ofBinaryBits).of_eq fun ⟨a, b⟩ ↦ ?_
  dsimp only [Function.comp_apply]
  rw [hinv_rem a b (encodeBinaryNat a).length le_rfl, ofBinaryBits_encodeBinaryNat,
    divPrefix_eq_self]

/-- Binary integer division `(a, b) ↦ a / b` (with `a / 0 = 0`) under `encodeBinaryNat` is
computable in polynomial time. -/
theorem computableInPolyTime_div_nat_binary :
    ComputableInPolyTime (encodeProdList encodeBinaryNat encodeBinaryNat) encodeBinaryNat
      (fun p : ℕ × ℕ ↦ p.1 / p.2) := by
  let enc0 := encodeProdList encodeBinaryNat encodeBinaryNat
  let encQ := encodeProdList enc0 unaryUnit
  have hbound : ComputableInPolyTime enc0 unaryUnit
      (fun p : ℕ × ℕ ↦ (encodeBinaryNat p.1).length) :=
    (pfst (ea := encodeBinaryNat) (eb := encodeBinaryNat)).comp
      computableInPolyTime_binary_bitLength
  have haQ : ComputableInPolyTime encQ encodeBinaryNat (fun q : (ℕ × ℕ) × ℕ ↦ q.1.1) :=
    pfst.comp pfst
  have hbQ : ComputableInPolyTime encQ encodeBinaryNat (fun q : (ℕ × ℕ) × ℕ ↦ q.1.2) :=
    pfst.comp psnd
  have hjQ : ComputableInPolyTime encQ unaryUnit (fun q : (ℕ × ℕ) × ℕ ↦ q.2) := psnd
  have hj1Q : ComputableInPolyTime encQ unaryUnit (fun q : (ℕ × ℕ) × ℕ ↦ q.2 + 1) :=
    paddU hjQ (pconst 1)
  have hshift0 : ComputableInPolyTime encQ encodeBinaryNat
      (fun q : (ℕ × ℕ) × ℕ ↦ q.1.2 * 2 ^ q.2) :=
    (hbQ.prodMk hjQ).comp computableInPolyTime_shiftLeft_unary
  have hshift1 : ComputableInPolyTime encQ encodeBinaryNat
      (fun q : (ℕ × ℕ) × ℕ ↦ q.1.2 * 2 ^ (q.2 + 1)) :=
    (hbQ.prodMk hj1Q).comp computableInPolyTime_shiftLeft_unary
  have hbitQ : ComputableInPolyTime encQ encodeBool
      (fun q : (ℕ × ℕ) × ℕ ↦ decide (q.1.2 * 2 ^ q.2 ≤ q.1.1 % (q.1.2 * 2 ^ (q.2 + 1)))) :=
    (hshift0.prodMk ((haQ.prodMk hshift1).comp computableInPolyTime_mod_nat_binary)).comp
      computableInPolyTime_le_nat_binary
  have hq_pos : ComputableInPolyTime enc0 encodeBinaryNat
      (fun p : ℕ × ℕ ↦
        ofBinaryBits ((List.range (encodeBinaryNat p.1).length).map
          fun j ↦ decide (p.2 * 2 ^ j ≤ p.1 % (p.2 * 2 ^ (j + 1))))) :=
    (hbound.build_bool_list hbitQ).comp computableInPolyTime_ofBinaryBits
  have hbits_range : ∀ (n q : ℕ),
      ofBinaryBits ((List.range n).map fun j ↦ decide ((q / 2 ^ j) % 2 = 1)) = q % 2 ^ n := by
    intro n; induction n with
    | zero => intro q; simp [Nat.mod_one]
    | succ n ih =>
      intro q
      rw [List.range_succ_eq_map, List.map_cons, List.map_map, ofBinaryBits_cons, pow_zero,
        Nat.div_one]
      have hmap : ((List.range n).map ((fun j ↦ decide ((q / 2 ^ j) % 2 = 1)) ∘ (· + 1))) =
          ((List.range n).map fun j ↦ decide (((q / 2) / 2 ^ j) % 2 = 1)) := by
        refine List.map_congr_left fun j _ ↦ ?_
        dsimp only [Function.comp_apply]
        rw [pow_succ', ← Nat.div_div_eq_div_mul]
      rw [hmap, ih (q / 2), pow_succ']
      have hdecomp : q = (2 * 2 ^ n) * ((q / 2) / 2 ^ n) + (2 * ((q / 2) % 2 ^ n) + q % 2) := by
        calc q = 2 * (q / 2) + q % 2 := (Nat.div_add_mod q 2).symm
          _ = 2 * (2 ^ n * ((q / 2) / 2 ^ n) + (q / 2) % 2 ^ n) + q % 2 := by
              rw [Nat.div_add_mod (q / 2) (2 ^ n)]
          _ = (2 * 2 ^ n) * ((q / 2) / 2 ^ n) + (2 * ((q / 2) % 2 ^ n) + q % 2) := by ring
      have hlt : 2 * ((q / 2) % 2 ^ n) + q % 2 < 2 * 2 ^ n := by
        have := Nat.mod_lt (q / 2) (Nat.two_pow_pos n)
        have := Nat.mod_lt q (by decide : 0 < 2)
        omega
      conv_rhs => rw [hdecomp]
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
      have hmod2 : q % 2 < 2 := Nat.mod_lt q (by decide)
      by_cases hmod : q % 2 = 1 <;> simp [hmod] <;> omega
  refine (ComputableInPolyTime.ite
    (((pconst 0).prodMk (psnd (ea := encodeBinaryNat) (eb := encodeBinaryNat))).comp
      computableInPolyTime_lt_nat_binary)
    hq_pos (pconst 0)).of_eq fun ⟨a, b⟩ ↦ ?_
  by_cases hb0 : b = 0
  · subst hb0; simp
  · have hbp : 0 < b := Nat.pos_of_ne_zero hb0
    simp only [hbp, decide_true, ↓reduceIte, Function.comp_apply]
    have hpred : ∀ j : ℕ,
        decide (b * 2 ^ j ≤ a % (b * 2 ^ (j + 1))) = decide (((a / b) / 2 ^ j) % 2 = 1) := by
      intro j
      set M := b * 2 ^ j
      have hM : 0 < M := Nat.mul_pos hbp (Nat.two_pow_pos j)
      have hM2 : b * 2 ^ (j + 1) = 2 * M := by dsimp [M]; rw [pow_succ']; ring
      have hdiv : (a / b) / 2 ^ j = a / M := by
        dsimp [M]; rw [Nat.div_div_eq_div_mul]
      rw [hM2, hdiv, decide_eq_decide]
      have hdecomp : a = 2 * M * (a / (2 * M)) + a % (2 * M) := (Nat.div_add_mod a (2 * M)).symm
      have hrem_lt : a % (2 * M) < 2 * M := Nat.mod_lt a (by omega)
      have ha_div : a / M = 2 * (a / (2 * M)) + (a % (2 * M)) / M := by
        calc a / M = (M * (2 * (a / (2 * M))) + a % (2 * M)) / M := by
              rw [← mul_assoc, mul_comm M 2, ← hdecomp]
          _ = 2 * (a / (2 * M)) + (a % (2 * M)) / M := Nat.mul_add_div hM _ _
      rw [ha_div]
      by_cases hle : M ≤ a % (2 * M)
      · have hq1 : (a % (2 * M)) / M = 1 := by
          apply Nat.le_antisymm
          · exact Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul hM).mpr (by omega))
          · exact (Nat.le_div_iff_mul_le hM).mpr (by omega)
        simp [hle, hq1]
      · have hq0 : (a % (2 * M)) / M = 0 := Nat.div_eq_of_lt (by omega)
        simp [hle, hq0]
    have hmap_eq : ((List.range (encodeBinaryNat a).length).map
          fun j ↦ decide (b * 2 ^ j ≤ a % (b * 2 ^ (j + 1)))) =
        ((List.range (encodeBinaryNat a).length).map
          fun j ↦ decide (((a / b) / 2 ^ j) % 2 = 1)) :=
      List.map_congr_left fun j _ ↦ hpred j
    rw [hmap_eq, hbits_range]
    have ha_lt : a < 2 ^ (encodeBinaryNat a).length := by
      simpa using ofBinaryBits_lt_two_pow (encodeBinaryNat a)
    exact Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.div_le_self a b) ha_lt)

end Computability

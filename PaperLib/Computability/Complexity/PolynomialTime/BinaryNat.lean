module

public import PaperLib.Computability.Complexity.Partition

import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Polynomial-Time Binary Arithmetic and Exponential Dominance over Polynomials

This module develops textbook polynomial-time binary arithmetic and order comparisons over the
canonical LSB-first binary natural-number encoding `Computability.encodeBinaryNat` in Mathlib's
multi-stack Turing machine model (`Turing.FinTM2`), together with bit-length bounds, LSB-first
bit-list evaluation and normalization, and eventual dominance of `2 ^ m` over arbitrary univariate
polynomials `p : Polynomial ℕ`, proved under standard Lean axioms.

## Main declarations

- **Raw encoding bridges**: `Computability.computableInPolyTime_encode_raw`,
  `Computability.computableInPolyTime_of_raw`,
  `Computability.computableInPolyTime_encodeBinaryNat_raw`,
  `Computability.computableInPolyTime_encodeBinaryNatList_raw`.
- **Binary bit-length bounds**: `Computability.lt_two_pow_length_encodeBinaryNat`,
  `Computability.length_encodeBinaryNat_le_of_lt_two_pow`,
  `Computability.length_encodeBinaryNat_ge_log2_succ`,
  `Computability.length_encodeBinaryNat_mono`.
- **LSB-first bit evaluation & normalization**: `Computability.evalBits`,
  `Computability.evalBits_def`, `Computability.evalBits_nil`, `Computability.evalBits_cons`,
  `Computability.evalBits_lt_two_pow`, `Computability.evalBits_encodeBinaryNat`,
  `Computability.normBits`, `Computability.normBits_def`,
  `Computability.normBits_eq_encodeBinaryNat`, `Computability.computableInPolyTime_normBits`.
- **Polynomial-time binary arithmetic & comparisons**:
  `Computability.computableInPolyTime_div2_binNat`,
  `Computability.computableInPolyTime_mod2_eq_zero_binNat`,
  `Computability.computableInPolyTime_add_binNat`,
  `Computability.computableInPolyTime_lt_binNat`,
  `Computability.computableInPolyTime_le_binNat`,
  `Computability.computableInPolyTime_eq_binNat`,
  `Computability.computableInPolyTime_sub_binNat`,
  `Computability.computableInPolyTime_mul_binNat`.
- **Exponential dominance over polynomials**: `Computability.exists_poly_lt_two_pow`.

## Source correspondence

- Standard complexity theory background: S. Arora and B. Barak, *Computational Complexity: A
  Modern Approach* (Cambridge University Press, 2009), Chapter 1; M. Sipser, *Introduction to the
  Theory of Computation* (3rd ed., Cengage Learning, 2012), Chapter 7.

## References

* Prakash Gawas, Antoine Legrain, Louis-Martin Rousseau, *Notification Timing for On-Demand
  Personnel Scheduling*, arXiv:2312.06139 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Computability

/-! ### 1. Raw Encoding Bridges, Bit-Length Bounds, and Bit-List Normalization -/

section PolyTimeShort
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

end PolyTimeShort

/-- Viewing any finite-alphabet encoding `ea : α → List αΓ` as a polynomial-time map into raw
symbol lists `id : List αΓ → List αΓ`. -/
theorem computableInPolyTime_encode_raw {α αΓ : Type} [Finite αΓ] (ea : α → List αΓ) :
    ComputableInPolyTime ea (id : List αΓ → List αΓ) ea :=
  (computableInPolyTime_id (id : List αΓ → List αΓ)).reencode fun _ ↦ rfl

/-- Wrapping a polynomial-time raw list map `raw : α → List βΓ` satisfying `raw x = eb (f x)` into
`ComputableInPolyTime ea eb f`. -/
theorem computableInPolyTime_of_raw {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}
    {f : α → β} {raw : α → List βΓ}
    (hraw : ComputableInPolyTime ea (id : List βΓ → List βΓ) raw)
    (heq : ∀ x, raw x = eb (f x)) :
    ComputableInPolyTime ea eb f := by
  rcases computableInPolyTime_iff.mp hraw with ⟨M⟩
  exact computableInPolyTime_iff.mpr ⟨{ M with
    outputsFun := fun x ↦ by simpa only [id_eq, heq x] using M.outputsFun x }⟩

/-- Viewing `encodeBinaryNat` as a polynomial-time map into `List Bool`. -/
theorem computableInPolyTime_encodeBinaryNat_raw :
    ComputableInPolyTime encodeBinaryNat (id : List Bool → List Bool) encodeBinaryNat :=
  computableInPolyTime_encode_raw encodeBinaryNat

/-- Viewing `encodeBinaryNatList` as a polynomial-time map into `List Bool`. -/
theorem computableInPolyTime_encodeBinaryNatList_raw :
    ComputableInPolyTime encodeBinaryNatList (id : List Bool → List Bool) encodeBinaryNatList :=
  computableInPolyTime_encode_raw encodeBinaryNatList

private lemma encodeBinaryNat_eq_cons_of_ne_zero (n : ℕ) (hn : n ≠ 0) :
    encodeBinaryNat n = decide (n % 2 = 1) :: encodeBinaryNat (n / 2) := by
  rw [encodeBinaryNat_def, encodeBinaryNat_def]
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · rw [show 2 * k / 2 = k by omega, show (2 * k) % 2 = 0 by omega,
      Nat.bit0_bits k (by omega)]
    rfl
  · rw [show (2 * k + 1) / 2 = k by omega, show (2 * k + 1) % 2 = 1 by omega, Nat.bit1_bits k]
    rfl

/-- Every natural number `n` is strictly bounded by `2 ^ (encodeBinaryNat n).length`. -/
theorem lt_two_pow_length_encodeBinaryNat (n : ℕ) :
    n < 2 ^ (encodeBinaryNat n).length := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · rw [encodeBinaryNat_eq_cons_of_ne_zero n hn, List.length_cons, pow_succ']
      have hdiv := ih (n / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero hn) (by decide))
      omega

/-- If `n < 2 ^ k`, then the binary encoding `encodeBinaryNat n` has length at most `k`. -/
theorem length_encodeBinaryNat_le_of_lt_two_pow (n k : ℕ) (h : n < 2 ^ k) :
    (encodeBinaryNat n).length ≤ k := by
  induction k generalizing n with
  | zero =>
    obtain rfl : n = 0 := by simpa using h
    simp
  | succ k ih =>
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · rw [encodeBinaryNat_eq_cons_of_ne_zero n hn, List.length_cons]
      have hdiv : n / 2 < 2 ^ k := by rw [pow_succ'] at h; omega
      exact Nat.succ_le_succ (ih (n / 2) hdiv)

/-- Lower bound on binary bit-length for positive integers: if `1 ≤ n`, then
`Nat.log 2 n + 1 ≤ (encodeBinaryNat n).length`. -/
theorem length_encodeBinaryNat_ge_log2_succ {n : ℕ} (hn : 1 ≤ n) :
    Nat.log 2 n + 1 ≤ (encodeBinaryNat n).length := by
  have hpow : 2 ^ Nat.log 2 n < 2 ^ (encodeBinaryNat n).length :=
    lt_of_le_of_lt (Nat.pow_log_le_self 2 (by omega)) (lt_two_pow_length_encodeBinaryNat n)
  exact Nat.succ_le_of_lt ((Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hpow)

/-- Monotonicity of binary bit-length: if `a ≤ b`, then `(encodeBinaryNat a).length ≤
(encodeBinaryNat b).length`. -/
theorem length_encodeBinaryNat_mono {a b : ℕ} (hab : a ≤ b) :
    (encodeBinaryNat a).length ≤ (encodeBinaryNat b).length :=
  length_encodeBinaryNat_le_of_lt_two_pow a (encodeBinaryNat b).length
    (lt_of_le_of_lt hab (lt_two_pow_length_encodeBinaryNat b))

/-- LSB-first numerical evaluation of a Boolean bit-list. -/
def evalBits : List Bool → ℕ
  | [] => 0
  | b :: bs => (if b then 1 else 0) + 2 * evalBits bs

/-- Definitional expansion of `evalBits`. -/
theorem evalBits_def (bs : List Bool) :
    evalBits bs =
      match bs with | [] => 0 | b :: bs => (if b then 1 else 0) + 2 * evalBits bs := by
  cases bs <;> rfl

/-- Evaluating the empty bit-list yields `0`. -/
@[simp, grind =]
theorem evalBits_nil : evalBits [] = 0 := rfl

/-- Evaluating `b :: bs` in LSB-first order yields `(if b then 1 else 0) + 2 * evalBits bs`. -/
@[simp, grind =]
theorem evalBits_cons (b : Bool) (bs : List Bool) :
    evalBits (b :: bs) = (if b then 1 else 0) + 2 * evalBits bs := rfl

private lemma evalBits_append_singleton (bs : List Bool) (b : Bool) :
    evalBits (bs ++ [b]) = evalBits bs + (if b then 1 else 0) * 2 ^ bs.length := by
  induction bs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.cons_append, evalBits_cons, ih, List.length_cons, pow_succ']
    ring

/-- The numerical value `evalBits bs` of any Boolean list `bs` is strictly less than
`2 ^ bs.length`. -/
theorem evalBits_lt_two_pow (bs : List Bool) : evalBits bs < 2 ^ bs.length := by
  induction bs with
  | nil => simp
  | cons b bs ih =>
    simp only [evalBits_cons, List.length_cons, pow_succ']
    cases b <;> simp <;> omega

/-- `evalBits` is a left inverse to `encodeBinaryNat`. -/
@[simp, grind =]
theorem evalBits_encodeBinaryNat (n : ℕ) : evalBits (encodeBinaryNat n) = n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · rw [encodeBinaryNat_eq_cons_of_ne_zero n hn, evalBits_cons,
        ih (n / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero hn) (by decide))]
      by_cases hmod : n % 2 = 1 <;> simp [hmod] <;> omega

private lemma evalBits_eq_sum_getD (bs : List Bool) (N : ℕ) (hN : bs.length ≤ N) :
    (∑ i ∈ Finset.range N, (if bs.getD i false then 1 else 0) * 2 ^ i) = evalBits bs := by
  induction bs generalizing N with
  | nil => simp
  | cons b bs ih =>
    cases N with
    | zero => simp at hN
    | succ N =>
      rw [Finset.sum_range_succ', evalBits_cons]
      simp only [List.getD_cons_zero, List.getD_cons_succ, pow_zero, mul_one, pow_succ']
      have hsub := ih N (by simpa using hN)
      have hmul : (∑ i ∈ Finset.range N, (if bs.getD i false then 1 else 0) * (2 * 2 ^ i)) =
          2 * ∑ i ∈ Finset.range N, (if bs.getD i false then 1 else 0) * 2 ^ i := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hmul, hsub]
      omega

private def stripLeadingFalse : List Bool → List Bool
  | [] => []
  | false :: xs => stripLeadingFalse xs
  | true :: xs => true :: xs

private lemma dropWhile_not_eq_stripLeadingFalse (r : List Bool) :
    r.dropWhile (!·) = stripLeadingFalse r := by
  induction r with
  | nil => rfl
  | cons b xs ih => cases b <;> simp [stripLeadingFalse, ih]

private lemma encodeBinaryNat_evalBits_append_true (u : List Bool) :
    encodeBinaryNat (evalBits (u ++ [true])) = u ++ [true] := by
  induction u with
  | nil => simp [encodeBinaryNat_def, Nat.one_bits]
  | cons b us ih =>
    have hpos : 0 < evalBits (us ++ [true]) := by
      rw [evalBits_append_singleton]
      have : 0 < 2 ^ us.length := by positivity
      simp only [↓reduceIte, one_mul]
      omega
    have hn : evalBits (b :: (us ++ [true])) ≠ 0 := by
      rw [evalBits_cons]; omega
    rw [List.cons_append, encodeBinaryNat_eq_cons_of_ne_zero _ hn, evalBits_cons]
    have hdiv : ((if b then 1 else 0) + 2 * evalBits (us ++ [true])) / 2 =
        evalBits (us ++ [true]) := by
      cases b <;> simp only [↓reduceIte, Bool.false_eq_true, zero_add] <;> omega
    have hmod : decide (((if b then 1 else 0) + 2 * evalBits (us ++ [true])) % 2 = 1) = b := by
      cases b <;> simp
    rw [hdiv, hmod, ih]

/-- Canonical LSB-first bit-list normalization: removes trailing `false` bits so that every
Boolean bit-list normalizes to the canonical `encodeBinaryNat` representation of its numerical
value. -/
def normBits (bs : List Bool) : List Bool :=
  (bs.reverse.dropWhile (!·)).reverse

/-- Definitional expansion of `normBits`. -/
theorem normBits_def (bs : List Bool) :
    normBits bs = (bs.reverse.dropWhile (!·)).reverse := rfl

/-- Normalizing any bit-list `bs` yields the canonical binary encoding `encodeBinaryNat` of
`evalBits bs`. -/
theorem normBits_eq_encodeBinaryNat (bs : List Bool) :
    normBits bs = encodeBinaryNat (evalBits bs) := by
  rw [normBits_def, dropWhile_not_eq_stripLeadingFalse]
  suffices ∀ r : List Bool,
      (stripLeadingFalse r).reverse = encodeBinaryNat (evalBits r.reverse) by
    simpa using this bs.reverse
  intro r
  induction r with
  | nil => simp [stripLeadingFalse]
  | cons b xs ih =>
    cases b
    · simp only [stripLeadingFalse, List.reverse_cons, evalBits_append_singleton,
        Bool.false_eq_true, ↓reduceIte, zero_mul, add_zero]
      exact ih
    · simp only [stripLeadingFalse, List.reverse_cons]
      exact (encodeBinaryNat_evalBits_append_true xs.reverse).symm

/-- Bit-list normalization `normBits` is computable in deterministic polynomial time on raw
`List Bool` inputs. -/
theorem computableInPolyTime_normBits :
    ComputableInPolyTime (id : List Bool → List Bool) (id : List Bool → List Bool) normBits := by
  let step : (List Bool × ℕ) × List Bool → List Bool :=
    fun p ↦ if p.2.headD false then p.2 else p.2.tail
  have hstep_drop : ∀ (k : ℕ) (r : List Bool), r.length ≤ k →
      iterUnary step id r k = stripLeadingFalse r := fun k ↦ by
    induction k with
    | zero =>
      intro r hr
      obtain rfl : r = [] := List.eq_nil_of_length_eq_zero (by omega)
      simp [stripLeadingFalse]
    | succ k ih =>
      intro r hr
      have hcomm : ∀ (m : ℕ) (u : List Bool),
          iterUnary step id u (m + 1) =
            iterUnary step id (if u.headD false then u else u.tail) m := by
        intro m
        induction m with
        | zero => intro u; simp [step]
        | succ m ihm =>
          intro u
          rw [iterUnary_succ, ihm u, iterUnary_succ]
      rw [hcomm k r]
      cases r with
      | nil => simpa [stripLeadingFalse] using ih [] (Nat.zero_le k)
      | cons b xs =>
        cases b
        · simpa [stripLeadingFalse] using ih xs (by simpa using hr)
        · have hfix : ∀ m, iterUnary step id (true :: xs) m = true :: xs := fun m ↦ by
            induction m with
            | zero => simp
            | succ m ihm => rw [iterUnary_succ, ihm]; rfl
          rw [List.headD_cons, ite_eq_left rfl, hfix k]
          rfl
  have hlen : ∀ (r : List Bool) (j : ℕ), (iterUnary step id r j).length ≤ r.length := fun r j ↦ by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [iterUnary_succ]
      dsimp only [step]
      split_ifs
      · exact ih
      · have htl : (iterUnary step id r j).tail.length ≤ (iterUnary step id r j).length :=
          by simp [List.length_tail]
        exact htl.trans ih
  have hstrip : ComputableInPolyTime (id : List Bool → List Bool) (id : List Bool → List Bool)
      stripLeadingFalse := by
    have hiter := (computableInPolyTime_length (id : List Bool → List Bool)).iterate_unary
      (computableInPolyTime_id (id : List Bool → List Bool))
      (step := step)
      (ComputableInPolyTime.ite (psnd.comp computableInPolyTime_list_headD)
        psnd (psnd.comp computableInPolyTime_list_tail))
      Polynomial.X
      (fun r j _ ↦ by simpa using hlen r j)
    exact hiter.of_eq fun r ↦ hstep_drop r.length r le_rfl
  exact ((computableInPolyTime_list_reverse.comp hstrip).comp
    computableInPolyTime_list_reverse).of_eq fun bs ↦ by
    simp only [Function.comp_apply, normBits_def, dropWhile_not_eq_stripLeadingFalse]

/-! ### 2. Polynomial-Time Binary Arithmetic and Order Comparisons -/

/-- Halving `n ↦ n / 2` is computable in polynomial time on `encodeBinaryNat`. -/
theorem computableInPolyTime_div2_binNat :
    ComputableInPolyTime encodeBinaryNat encodeBinaryNat (fun n ↦ n / 2) := by
  refine computableInPolyTime_of_raw
    (computableInPolyTime_encodeBinaryNat_raw.comp computableInPolyTime_list_tail) fun n ↦ ?_
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · simp [encodeBinaryNat_eq_cons_of_ne_zero n hn]

/-- Parity test `n ↦ decide (n % 2 = 0)` is computable in polynomial time on `encodeBinaryNat`. -/
theorem computableInPolyTime_mod2_eq_zero_binNat :
    ComputableInPolyTime encodeBinaryNat encodeBool (fun n ↦ decide (n % 2 = 0)) := by
  refine (computableInPolyTime_encodeBinaryNat_raw.comp
    computableInPolyTime_list_headD).not.of_eq fun n ↦ ?_
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · rw [Function.comp_apply, encodeBinaryNat_eq_cons_of_ne_zero n hn, List.headD_cons]
    by_cases h : n % 2 = 0 <;> simp [h]; omega

/-- Binary addition `(a, b) ↦ a + b` is computable in polynomial time on `encodeBinaryNat`. -/
theorem computableInPolyTime_add_binNat :
    ComputableInPolyTime (encodeProdList encodeBinaryNat encodeBinaryNat) encodeBinaryNat
      (fun p ↦ p.1 + p.2) := by
  let enc := encodeProdList encodeBinaryNat encodeBinaryNat
  let haRaw : ComputableInPolyTime enc (id : List Bool → List Bool)
      (fun p : ℕ × ℕ ↦ encodeBinaryNat p.1) :=
    pfst.comp computableInPolyTime_encodeBinaryNat_raw
  let hbRaw : ComputableInPolyTime enc (id : List Bool → List Bool)
      (fun p : ℕ × ℕ ↦ encodeBinaryNat p.2) :=
    psnd.comp computableInPolyTime_encodeBinaryNat_raw
  let bound : ℕ × ℕ → ℕ :=
    fun p ↦ (encodeBinaryNat p.1).length + (encodeBinaryNat p.2).length + 1
  have hbound : ComputableInPolyTime enc unaryUnit bound :=
    ((((haRaw.comp (computableInPolyTime_length _)).prodMk
      (hbRaw.comp (computableInPolyTime_length _))).comp computableInPolyTime_add_unary).comp
      computableInPolyTime_succ_unary).of_eq fun _ ↦ rfl
  let step : ((ℕ × ℕ) × ℕ) × List Bool → List Bool := fun q ↦
    let b₁ := (encodeBinaryNat q.1.1.1).getD q.1.2 false
    let b₂ := (encodeBinaryNat q.1.1.2).getD q.1.2 false
    let c := q.2.headD false
    let sumBit := !(b₁ == b₂) != c
    let nextCarry := (b₁ && b₂) || (b₁ && c) || (b₂ && c)
    nextCarry :: sumBit :: q.2.tail
  let encS := encodeProdList (encodeProdList enc unaryUnit) (id : List Bool → List Bool)
  have hb₁ : ComputableInPolyTime encS encodeBool
      (fun q : ((ℕ × ℕ) × ℕ) × List Bool ↦ (encodeBinaryNat q.1.1.1).getD q.1.2 false) :=
    (((pfst.comp pfst).comp haRaw).prodMk (pfst.comp psnd)).comp computableInPolyTime_list_getD
  have hb₂ : ComputableInPolyTime encS encodeBool
      (fun q : ((ℕ × ℕ) × ℕ) × List Bool ↦ (encodeBinaryNat q.1.1.2).getD q.1.2 false) :=
    (((pfst.comp pfst).comp hbRaw).prodMk (pfst.comp psnd)).comp computableInPolyTime_list_getD
  have hc : ComputableInPolyTime encS encodeBool
      (fun q : ((ℕ × ℕ) × ℕ) × List Bool ↦ q.2.headD false) :=
    psnd.comp computableInPolyTime_list_headD
  have hsumBit : ComputableInPolyTime encS encodeBool
      (fun q : ((ℕ × ℕ) × ℕ) × List Bool ↦
        !(((encodeBinaryNat q.1.1.1).getD q.1.2 false) ==
          ((encodeBinaryNat q.1.1.2).getD q.1.2 false)) != (q.2.headD false)) :=
    ((hb₁.beq_bool hb₂).not.beq_bool hc).not.of_eq fun q ↦ by
      cases (encodeBinaryNat q.1.1.1).getD q.1.2 false <;>
        cases (encodeBinaryNat q.1.1.2).getD q.1.2 false <;>
        cases q.2.headD false <;> rfl
  have hcarry : ComputableInPolyTime encS encodeBool
      (fun q : ((ℕ × ℕ) × ℕ) × List Bool ↦
        (((encodeBinaryNat q.1.1.1).getD q.1.2 false &&
          (encodeBinaryNat q.1.1.2).getD q.1.2 false) ||
         ((encodeBinaryNat q.1.1.1).getD q.1.2 false && q.2.headD false)) ||
        ((encodeBinaryNat q.1.1.2).getD q.1.2 false && q.2.headD false)) :=
    ((hb₁.and hb₂).or (hb₁.and hc)).or (hb₂.and hc)
  have hstep : ComputableInPolyTime encS (id : List Bool → List Bool) step :=
    (hcarry.prodMk ((hsumBit.prodMk (psnd.comp computableInPolyTime_list_tail)).comp
      computableInPolyTime_list_cons)).comp computableInPolyTime_list_cons
  have hinv : ∀ (p : ℕ × ℕ) (k : ℕ),
      let st := iterUnary step (fun _ ↦ [false]) p k
      st.length = k + 1 ∧
      evalBits st.tail.reverse + (if st.headD false then 1 else 0) * 2 ^ k =
        (∑ i ∈ Finset.range k,
          (if (encodeBinaryNat p.1).getD i false then 1 else 0) * 2 ^ i) +
        (∑ i ∈ Finset.range k,
          (if (encodeBinaryNat p.2).getD i false then 1 else 0) * 2 ^ i) := by
    intro p k
    induction k with
    | zero => simp
    | succ k ih =>
      obtain ⟨hlen, hval⟩ := ih
      have htl_len : (iterUnary step (fun _ ↦ [false]) p k).tail.length = k := by
        have := List.length_tail (l := iterUnary step (fun _ ↦ [false]) p k); omega
      rw [iterUnary_succ]
      refine And.intro ?_ ?_
      · change (step ((p, k), iterUnary step (fun _ ↦ [false]) p k)).length = k + 1 + 1
        simp only [step, List.length_cons, htl_len]
      · change evalBits ((step ((p, k), iterUnary step (fun _ ↦ [false]) p k)).tail.reverse) +
            (if (step ((p, k), iterUnary step (fun _ ↦ [false]) p k)).headD false = true then
              1 else 0) * 2 ^ (k + 1) = _
        simp only [step, List.tail_cons, List.reverse_cons, evalBits_append_singleton,
          List.length_reverse, htl_len, List.headD_cons, Finset.sum_range_succ, pow_succ']
        set b₁ := (encodeBinaryNat p.1).getD k false
        set b₂ := (encodeBinaryNat p.2).getD k false
        set c := (iterUnary step (fun _ ↦ [false]) p k).headD false
        have hbit : (if (!(b₁ == b₂) != c) then 1 else 0) +
            2 * (if ((b₁ && b₂) || (b₁ && c) || (b₂ && c)) then 1 else 0) =
            (if b₁ then 1 else 0) + (if b₂ then 1 else 0) + (if c then 1 else 0) := by
          cases b₁ <;> cases b₂ <;> cases c <;> decide
        calc evalBits (iterUnary step (fun _ ↦ [false]) p k).tail.reverse +
              (if (!(b₁ == b₂) != c) = true then 1 else 0) * 2 ^ k +
              (if ((b₁ && b₂) || (b₁ && c) || (b₂ && c)) = true then 1 else 0) * (2 * 2 ^ k)
            = evalBits (iterUnary step (fun _ ↦ [false]) p k).tail.reverse +
              ((if (!(b₁ == b₂) != c) = true then 1 else 0) +
                2 * (if ((b₁ && b₂) || (b₁ && c) || (b₂ && c)) = true then 1 else 0)) *
              2 ^ k := by ring
          _ = evalBits (iterUnary step (fun _ ↦ [false]) p k).tail.reverse +
              ((if b₁ = true then 1 else 0) + (if b₂ = true then 1 else 0) +
                (if c = true then 1 else 0)) * 2 ^ k := by rw [hbit]
          _ = (evalBits (iterUnary step (fun _ ↦ [false]) p k).tail.reverse +
                (if c = true then 1 else 0) * 2 ^ k) +
              (if b₁ = true then 1 else 0) * 2 ^ k +
              (if b₂ = true then 1 else 0) * 2 ^ k := by ring
          _ = (∑ i ∈ Finset.range k,
                (if (encodeBinaryNat p.1).getD i false = true then 1 else 0) * 2 ^ i +
                (if b₁ = true then 1 else 0) * 2 ^ k) +
              (∑ i ∈ Finset.range k,
                (if (encodeBinaryNat p.2).getD i false = true then 1 else 0) * 2 ^ i +
                (if b₂ = true then 1 else 0) * 2 ^ k) := by rw [hval]; ring
  have hiter := hbound.iterate_unary (pconst [false]) hstep
    (Polynomial.X + Polynomial.C 2) fun ⟨a, b⟩ j hj ↦ by
      rw [(hinv (a, b) j).1]
      simp only [enc, bound, length_encodeProdList, Polynomial.eval_add, Polynomial.eval_X,
        Polynomial.eval_C] at hj ⊢
      omega
  have hraw := ((hiter.comp computableInPolyTime_list_tail).comp
    computableInPolyTime_list_reverse).comp computableInPolyTime_normBits
  refine computableInPolyTime_of_raw hraw fun ⟨a, b⟩ ↦ ?_
  dsimp only [Function.comp_apply]
  rw [normBits_eq_encodeBinaryNat]
  congr 1
  let L := (encodeBinaryNat a).length + (encodeBinaryNat b).length
  have hN : bound (a, b) = L + 1 := rfl
  obtain ⟨_, hval⟩ := hinv (a, b) (L + 1)
  have hcarry0 : (iterUnary step (fun _ ↦ [false]) (a, b) (L + 1)).headD false = false := by
    have hb₁0 : (encodeBinaryNat a).getD L false = false := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl
    have hb₂0 : (encodeBinaryNat b).getD L false = false := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl
    rw [iterUnary_succ]
    change (step (((a, b), L), iterUnary step (fun _ ↦ [false]) (a, b) L)).headD false = false
    dsimp only [step]
    rw [hb₁0, hb₂0, List.headD_cons]
    cases (iterUnary step (fun _ ↦ [false]) (a, b) L).headD false <;> rfl
  rw [hcarry0] at hval
  simp only [Bool.false_eq_true, ↓reduceIte, zero_mul, add_zero] at hval
  change evalBits (iterUnary step (fun _ ↦ [false]) (a, b) (bound (a, b))).tail.reverse = a + b
  rw [hN, hval, evalBits_eq_sum_getD (encodeBinaryNat a) (L + 1) (by omega),
    evalBits_eq_sum_getD (encodeBinaryNat b) (L + 1) (by omega),
    evalBits_encodeBinaryNat, evalBits_encodeBinaryNat]

private def subBorrowStep (q : ((ℕ × ℕ) × ℕ) × List Bool) : List Bool :=
  let b₁ := (encodeBinaryNat q.1.1.1).getD q.1.2 false
  let b₂ := (encodeBinaryNat q.1.1.2).getD q.1.2 false
  let br := q.2.headD false
  let diffBit := !(b₁ == b₂) != br
  let nextBorrow := ((!b₁) && (b₂ || br)) || (b₁ && b₂ && br)
  nextBorrow :: diffBit :: q.2.tail

private lemma subBorrow_iter_spec (a b : ℕ) :
    let N := (encodeBinaryNat a).length + (encodeBinaryNat b).length
    let st := iterUnary subBorrowStep (fun _ ↦ [false]) (a, b) N
    (st.headD false = decide (a < b)) ∧
    (a ≥ b → evalBits st.tail.reverse = a - b) := by
  have hinv : ∀ k : ℕ,
      let st := iterUnary subBorrowStep (fun _ ↦ [false]) (a, b) k
      st.length = k + 1 ∧
      (∑ i ∈ Finset.range k, (if (encodeBinaryNat a).getD i false then 1 else 0) * 2 ^ i) +
        (if st.headD false then 1 else 0) * 2 ^ k =
      (∑ i ∈ Finset.range k, (if (encodeBinaryNat b).getD i false then 1 else 0) * 2 ^ i) +
        evalBits st.tail.reverse := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      obtain ⟨hlen, hval⟩ := ih
      have htl_len : (iterUnary subBorrowStep (fun _ ↦ [false]) (a, b) k).tail.length = k := by
        have := List.length_tail (l := iterUnary subBorrowStep (fun _ ↦ [false]) (a, b) k)
        omega
      rw [iterUnary_succ]
      refine And.intro ?_ ?_
      · change (subBorrowStep (((a, b), k),
          iterUnary subBorrowStep (fun _ ↦ [false]) (a, b) k)).length = k + 1 + 1
        simp only [subBorrowStep, List.length_cons, htl_len]
      · change (∑ i ∈ Finset.range (k + 1),
            (if (encodeBinaryNat a).getD i false = true then 1 else 0) * 2 ^ i) +
            (if (subBorrowStep (((a, b), k),
              iterUnary subBorrowStep (fun _ ↦ [false]) (a, b) k)).headD false = true then
              1 else 0) * 2 ^ (k + 1) =
          (∑ i ∈ Finset.range (k + 1),
            (if (encodeBinaryNat b).getD i false = true then 1 else 0) * 2 ^ i) +
          evalBits (subBorrowStep (((a, b), k),
            iterUnary subBorrowStep (fun _ ↦ [false]) (a, b) k)).tail.reverse
        simp only [subBorrowStep, List.headD_cons, List.tail_cons, List.reverse_cons,
          evalBits_append_singleton, List.length_reverse, htl_len, Finset.sum_range_succ,
          pow_succ']
        set b₁ := (encodeBinaryNat a).getD k false
        set b₂ := (encodeBinaryNat b).getD k false
        set br := (iterUnary subBorrowStep (fun _ ↦ [false]) (a, b) k).headD false
        have hbit : (if b₁ then 1 else 0) +
            2 * (if (((!b₁) && (b₂ || br)) || (b₁ && b₂ && br)) then 1 else 0) =
            (if b₂ then 1 else 0) + (if br then 1 else 0) +
            (if (!(b₁ == b₂) != br) then 1 else 0) := by
          cases b₁ <;> cases b₂ <;> cases br <;> decide
        calc (∑ i ∈ Finset.range k,
                (if (encodeBinaryNat a).getD i false = true then 1 else 0) * 2 ^ i +
                (if b₁ = true then 1 else 0) * 2 ^ k) +
              (if (((!b₁) && (b₂ || br)) || (b₁ && b₂ && br)) = true then 1 else 0) * (2 * 2 ^ k)
            = ∑ i ∈ Finset.range k,
                (if (encodeBinaryNat a).getD i false = true then 1 else 0) * 2 ^ i +
              ((if b₁ = true then 1 else 0) +
                2 * (if (((!b₁) && (b₂ || br)) || (b₁ && b₂ && br)) = true then 1 else 0)) *
              2 ^ k := by ring
          _ = ∑ i ∈ Finset.range k,
                (if (encodeBinaryNat a).getD i false = true then 1 else 0) * 2 ^ i +
              ((if b₂ = true then 1 else 0) + (if br = true then 1 else 0) +
                (if (!(b₁ == b₂) != br) = true then 1 else 0)) * 2 ^ k := by rw [hbit]
          _ = (∑ i ∈ Finset.range k,
                (if (encodeBinaryNat a).getD i false = true then 1 else 0) * 2 ^ i +
                (if br = true then 1 else 0) * 2 ^ k) +
              (if b₂ = true then 1 else 0) * 2 ^ k +
              (if (!(b₁ == b₂) != br) = true then 1 else 0) * 2 ^ k := by ring
          _ = _ := by rw [hval]; ring
  let N := (encodeBinaryNat a).length + (encodeBinaryNat b).length
  obtain ⟨hlen, hval⟩ := hinv N
  rw [evalBits_eq_sum_getD (encodeBinaryNat a) N (by omega),
    evalBits_eq_sum_getD (encodeBinaryNat b) N (by omega),
    evalBits_encodeBinaryNat, evalBits_encodeBinaryNat] at hval
  let st := iterUnary subBorrowStep (fun _ ↦ [false]) (a, b) N
  have htl_len : st.tail.reverse.length = N := by
    rw [List.length_reverse]
    have := List.length_tail (l := st); change st.length = N + 1 at hlen; omega
  have hlt_pow : evalBits st.tail.reverse < 2 ^ N := by
    simpa [htl_len] using evalBits_lt_two_pow st.tail.reverse
  change (st.headD false = decide (a < b)) ∧ (a ≥ b → evalBits st.tail.reverse = a - b)
  cases hbr : st.headD false
  · change (iterUnary subBorrowStep (fun _ ↦ [false]) (a, b) N).headD false = false at hbr
    change a + (if (iterUnary subBorrowStep (fun _ ↦ [false]) (a, b) N).headD false = true then
      1 else 0) * 2 ^ N = b + evalBits (iterUnary subBorrowStep (fun _ ↦ [false])
        (a, b) N).tail.reverse at hval
    rw [hbr] at hval
    simp only [Bool.false_eq_true, ↓reduceIte, zero_mul, add_zero] at hval
    have hge : b ≤ a := by omega
    refine ⟨(decide_eq_false (by omega)).symm, fun _ ↦ ?_⟩
    change evalBits (iterUnary subBorrowStep (fun _ ↦ [false]) (a, b) N).tail.reverse = a - b
    omega
  · change (iterUnary subBorrowStep (fun _ ↦ [false]) (a, b) N).headD false = true at hbr
    change a + (if (iterUnary subBorrowStep (fun _ ↦ [false]) (a, b) N).headD false = true then
      1 else 0) * 2 ^ N = b + evalBits (iterUnary subBorrowStep (fun _ ↦ [false])
        (a, b) N).tail.reverse at hval
    rw [hbr] at hval
    simp only [↓reduceIte, one_mul] at hval
    change evalBits (iterUnary subBorrowStep (fun _ ↦ [false]) (a, b) N).tail.reverse <
      2 ^ N at hlt_pow
    have hlt : a < b := by omega
    refine ⟨(decide_eq_true hlt).symm, fun hge ↦ absurd hge (by omega)⟩

private lemma computableInPolyTime_subBorrow_state :
    ComputableInPolyTime (encodeProdList encodeBinaryNat encodeBinaryNat)
      (id : List Bool → List Bool)
      (fun p : ℕ × ℕ ↦ iterUnary subBorrowStep (fun _ ↦ [false]) p
        ((encodeBinaryNat p.1).length + (encodeBinaryNat p.2).length)) := by
  let enc := encodeProdList encodeBinaryNat encodeBinaryNat
  let haRaw : ComputableInPolyTime enc (id : List Bool → List Bool)
      (fun p : ℕ × ℕ ↦ encodeBinaryNat p.1) :=
    pfst.comp computableInPolyTime_encodeBinaryNat_raw
  let hbRaw : ComputableInPolyTime enc (id : List Bool → List Bool)
      (fun p : ℕ × ℕ ↦ encodeBinaryNat p.2) :=
    psnd.comp computableInPolyTime_encodeBinaryNat_raw
  have hbound : ComputableInPolyTime enc unaryUnit
      (fun p : ℕ × ℕ ↦ (encodeBinaryNat p.1).length + (encodeBinaryNat p.2).length) :=
    ((haRaw.comp (computableInPolyTime_length _)).prodMk
      (hbRaw.comp (computableInPolyTime_length _))).comp computableInPolyTime_add_unary
  let encS := encodeProdList (encodeProdList enc unaryUnit) (id : List Bool → List Bool)
  have hb₁ : ComputableInPolyTime encS encodeBool
      (fun q : ((ℕ × ℕ) × ℕ) × List Bool ↦ (encodeBinaryNat q.1.1.1).getD q.1.2 false) :=
    (((pfst.comp pfst).comp haRaw).prodMk (pfst.comp psnd)).comp computableInPolyTime_list_getD
  have hb₂ : ComputableInPolyTime encS encodeBool
      (fun q : ((ℕ × ℕ) × ℕ) × List Bool ↦ (encodeBinaryNat q.1.1.2).getD q.1.2 false) :=
    (((pfst.comp pfst).comp hbRaw).prodMk (pfst.comp psnd)).comp computableInPolyTime_list_getD
  have hbr : ComputableInPolyTime encS encodeBool
      (fun q : ((ℕ × ℕ) × ℕ) × List Bool ↦ q.2.headD false) :=
    psnd.comp computableInPolyTime_list_headD
  have hdiff : ComputableInPolyTime encS encodeBool
      (fun q : ((ℕ × ℕ) × ℕ) × List Bool ↦
        !(((encodeBinaryNat q.1.1.1).getD q.1.2 false) ==
          ((encodeBinaryNat q.1.1.2).getD q.1.2 false)) != (q.2.headD false)) :=
    ((hb₁.beq_bool hb₂).not.beq_bool hbr).not.of_eq fun q ↦ by
      cases (encodeBinaryNat q.1.1.1).getD q.1.2 false <;>
        cases (encodeBinaryNat q.1.1.2).getD q.1.2 false <;>
        cases q.2.headD false <;> rfl
  have hnb : ComputableInPolyTime encS encodeBool
      (fun q : ((ℕ × ℕ) × ℕ) × List Bool ↦
        ((!((encodeBinaryNat q.1.1.1).getD q.1.2 false)) &&
          ((encodeBinaryNat q.1.1.2).getD q.1.2 false || q.2.headD false)) ||
        (((encodeBinaryNat q.1.1.1).getD q.1.2 false &&
          (encodeBinaryNat q.1.1.2).getD q.1.2 false) && q.2.headD false)) :=
    (hb₁.not.and (hb₂.or hbr)).or ((hb₁.and hb₂).and hbr)
  have hstep : ComputableInPolyTime encS (id : List Bool → List Bool) subBorrowStep :=
    (hnb.prodMk ((hdiff.prodMk (psnd.comp computableInPolyTime_list_tail)).comp
      computableInPolyTime_list_cons)).comp computableInPolyTime_list_cons
  have hlen : ∀ (p : ℕ × ℕ) (j : ℕ),
      (iterUnary subBorrowStep (fun _ ↦ [false]) p j).length = j + 1 := fun p j ↦ by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [iterUnary_succ]
      simp only [subBorrowStep, List.length_cons]
      have := List.length_tail (l := iterUnary subBorrowStep (fun _ ↦ [false]) p j); omega
  exact hbound.iterate_unary (pconst [false]) hstep (Polynomial.X + Polynomial.C 1)
    fun ⟨a, b⟩ j hj ↦ by
      rw [hlen (a, b) j]
      simp only [enc, length_encodeProdList, Polynomial.eval_add, Polynomial.eval_X,
        Polynomial.eval_C] at hj ⊢
      omega

/-- Binary strict less-than `(a, b) ↦ decide (a < b)` is computable in polynomial time. -/
theorem computableInPolyTime_lt_binNat :
    ComputableInPolyTime (encodeProdList encodeBinaryNat encodeBinaryNat) encodeBool
      (fun p ↦ decide (p.1 < p.2)) :=
  (computableInPolyTime_subBorrow_state.comp computableInPolyTime_list_headD).of_eq
    fun ⟨a, b⟩ ↦ (subBorrow_iter_spec a b).1

/-- Binary less-or-equal `(a, b) ↦ decide (a ≤ b)` is computable in polynomial time. -/
theorem computableInPolyTime_le_binNat :
    ComputableInPolyTime (encodeProdList encodeBinaryNat encodeBinaryNat) encodeBool
      (fun p ↦ decide (p.1 ≤ p.2)) :=
  ((psnd.prodMk pfst).comp computableInPolyTime_lt_binNat).not.of_eq fun ⟨a, b⟩ ↦ by
    dsimp only [Function.comp_apply]
    by_cases h : a ≤ b <;> simp [h, show (b < a) ↔ ¬ (a ≤ b) by omega]

/-- Binary equality `(a, b) ↦ decide (a = b)` is computable in polynomial time. -/
theorem computableInPolyTime_eq_binNat :
    ComputableInPolyTime (encodeProdList encodeBinaryNat encodeBinaryNat) encodeBool
      (fun p ↦ decide (p.1 = p.2)) :=
  (computableInPolyTime_le_binNat.and
    ((psnd.prodMk pfst).comp computableInPolyTime_le_binNat)).of_eq fun ⟨a, b⟩ ↦ by
    dsimp only [Function.comp_apply]
    by_cases h : a = b <;> simp [h]; omega

/-- Binary truncated subtraction `(a, b) ↦ a - b` is computable in polynomial time. -/
theorem computableInPolyTime_sub_binNat :
    ComputableInPolyTime (encodeProdList encodeBinaryNat encodeBinaryNat) encodeBinaryNat
      (fun p ↦ p.1 - p.2) := by
  have hnormDiff := ((computableInPolyTime_subBorrow_state.comp
    computableInPolyTime_list_tail).comp computableInPolyTime_list_reverse).comp
    computableInPolyTime_normBits
  refine computableInPolyTime_of_raw
    (ComputableInPolyTime.ite computableInPolyTime_lt_binNat (pconst []) hnormDiff)
    fun ⟨a, b⟩ ↦ ?_
  by_cases hlt : a < b
  · simp [hlt, show a - b = 0 by omega]
  · simp only [decide_eq_false hlt, Bool.false_eq_true, ↓reduceIte, Function.comp_apply,
      normBits_eq_encodeBinaryNat, (subBorrow_iter_spec a b).2 (by omega)]

private def hornerProd (r : List Bool) (b : ℕ) : ℕ → ℕ
  | 0 => 0
  | j + 1 => 2 * hornerProd r b j + (if r.getD j false then b else 0)

private lemma hornerProd_append (r : List Bool) (x : Bool) (b : ℕ) :
    hornerProd (r ++ [x]) b (r.length + 1) =
      2 * hornerProd r b r.length + (if x then b else 0) := by
  have hcongr : ∀ j ≤ r.length, hornerProd (r ++ [x]) b j = hornerProd r b j := fun j hj ↦ by
    induction j with
    | zero => rfl
    | succ j ih =>
      simp only [hornerProd, ih (by omega), List.getD_eq_getElem?_getD,
        List.getElem?_append_left (by omega : j < r.length)]
  simp only [hornerProd, hcongr r.length le_rfl, List.getD_eq_getElem?_getD,
    List.getElem?_append_right le_rfl, Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]

private lemma hornerProd_reverse_eq_evalBits_mul (bs : List Bool) (b : ℕ) :
    hornerProd bs.reverse b bs.length = evalBits bs * b := by
  induction bs with
  | nil => simp [hornerProd]
  | cons x xs ih =>
    have hlen : (x :: xs).length = xs.reverse.length + 1 := by simp
    rw [List.reverse_cons, hlen, hornerProd_append, List.length_reverse, ih, evalBits_cons]
    cases x <;> simp <;> ring

private lemma hornerProd_lt_two_pow (r : List Bool) (b j : ℕ) :
    hornerProd r b j < 2 ^ (j + (encodeBinaryNat b).length) := by
  have hle : hornerProd r b j ≤ (2 ^ j - 1) * b := by
    induction j with
    | zero => simp [hornerProd]
    | succ j ih =>
      rw [hornerProd, pow_succ']
      have hpos : 1 ≤ 2 ^ j := Nat.one_le_two_pow
      cases r.getD j false
      · simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
        calc 2 * hornerProd r b j ≤ 2 * ((2 ^ j - 1) * b) := Nat.mul_le_mul_left 2 ih
          _ = (2 * 2 ^ j - 2) * b := by rw [← mul_assoc, Nat.mul_sub_left_distrib, mul_one]
          _ ≤ (2 * 2 ^ j - 1) * b := Nat.mul_le_mul_right b (by omega)
      · simp only [↓reduceIte]
        calc 2 * hornerProd r b j + b ≤ 2 * ((2 ^ j - 1) * b) + b :=
              Nat.add_le_add_right (Nat.mul_le_mul_left 2 ih) b
          _ = (2 * 2 ^ j - 1) * b := by
              have : 2 * ((2 ^ j - 1) * b) + b = (2 * (2 ^ j - 1) + 1) * b := by ring
              rw [this]; congr 1; omega
  have hb := lt_two_pow_length_encodeBinaryNat b
  rw [pow_add]
  rcases eq_or_ne b 0 with rfl | hb0
  · simp only [mul_zero, Nat.le_zero] at hle; rw [hle]; positivity
  · calc hornerProd r b j ≤ (2 ^ j - 1) * b := hle
      _ ≤ 2 ^ j * (2 ^ (encodeBinaryNat b).length - 1) :=
          Nat.mul_le_mul (Nat.sub_le _ _) (by omega)
      _ < 2 ^ j * 2 ^ (encodeBinaryNat b).length :=
          Nat.mul_lt_mul_of_pos_left (by omega) (by positivity)

/-- Binary multiplication `(a, b) ↦ a * b` is computable in polynomial time on
`encodeBinaryNat`. -/
theorem computableInPolyTime_mul_binNat :
    ComputableInPolyTime (encodeProdList encodeBinaryNat encodeBinaryNat) encodeBinaryNat
      (fun p ↦ p.1 * p.2) := by
  let enc := encodeProdList encodeBinaryNat encodeBinaryNat
  let haRev : ComputableInPolyTime enc (id : List Bool → List Bool)
      (fun p : ℕ × ℕ ↦ (encodeBinaryNat p.1).reverse) :=
    (pfst.comp computableInPolyTime_encodeBinaryNat_raw).comp computableInPolyTime_list_reverse
  have hbound : ComputableInPolyTime enc unaryUnit
      (fun p : ℕ × ℕ ↦ (encodeBinaryNat p.1).length) :=
    (pfst.comp computableInPolyTime_encodeBinaryNat_raw).comp (computableInPolyTime_length _)
  let encS := encodeProdList (encodeProdList enc unaryUnit) (id : List Bool → List Bool)
  let accNat : ((ℕ × ℕ) × ℕ) × List Bool → ℕ := fun q ↦ evalBits q.2
  have hacc : ComputableInPolyTime encS encodeBinaryNat accNat :=
    computableInPolyTime_of_raw (psnd.comp computableInPolyTime_normBits)
      fun q ↦ normBits_eq_encodeBinaryNat q.2
  have hacc2 : ComputableInPolyTime encS encodeBinaryNat (fun q ↦ accNat q + accNat q) :=
    (hacc.prodMk hacc).comp computableInPolyTime_add_binNat
  have hb : ComputableInPolyTime encS encodeBinaryNat
      (fun q : ((ℕ × ℕ) × ℕ) × List Bool ↦ q.1.1.2) :=
    (pfst.comp pfst).comp psnd
  have hbit : ComputableInPolyTime encS encodeBool
      (fun q : ((ℕ × ℕ) × ℕ) × List Bool ↦
        (encodeBinaryNat q.1.1.1).reverse.getD q.1.2 false) :=
    (((pfst.comp pfst).comp haRev).prodMk (pfst.comp psnd)).comp computableInPolyTime_list_getD
  have hstepNat : ComputableInPolyTime encS encodeBinaryNat
      (fun q : ((ℕ × ℕ) × ℕ) × List Bool ↦
        if (encodeBinaryNat q.1.1.1).reverse.getD q.1.2 false then
          (accNat q + accNat q) + q.1.1.2
        else accNat q + accNat q) :=
    ComputableInPolyTime.ite hbit
      ((hacc2.prodMk hb).comp computableInPolyTime_add_binNat) hacc2
  let step : ((ℕ × ℕ) × ℕ) × List Bool → List Bool := fun q ↦
    encodeBinaryNat
      (if (encodeBinaryNat q.1.1.1).reverse.getD q.1.2 false then
        (accNat q + accNat q) + q.1.1.2
       else accNat q + accNat q)
  have hstep : ComputableInPolyTime encS (id : List Bool → List Bool) step :=
    hstepNat.comp computableInPolyTime_encodeBinaryNat_raw
  have hinv : ∀ (a b j : ℕ),
      iterUnary step (fun _ ↦ []) (a, b) j =
        encodeBinaryNat (hornerProd (encodeBinaryNat a).reverse b j) := fun a b j ↦ by
    induction j with
    | zero => simp [hornerProd]
    | succ j ih =>
      rw [iterUnary_succ, ih]
      dsimp only [step, accNat]
      rw [evalBits_encodeBinaryNat, hornerProd, two_mul]
      cases (encodeBinaryNat a).reverse.getD j false <;> simp
  have hiter := hbound.iterate_unary (pconst []) hstep Polynomial.X fun ⟨a, b⟩ j hj ↦ by
    rw [hinv a b j]
    have hlt := hornerProd_lt_two_pow (encodeBinaryNat a).reverse b j
    have hle := length_encodeBinaryNat_le_of_lt_two_pow _ _ hlt
    simp only [enc, length_encodeProdList, Polynomial.eval_X] at hj ⊢
    omega
  refine computableInPolyTime_of_raw hiter fun ⟨a, b⟩ ↦ ?_
  rw [hinv a b (encodeBinaryNat a).length, hornerProd_reverse_eq_evalBits_mul,
    evalBits_encodeBinaryNat]

/-! ### 3. Exponential Dominance over Univariate Polynomials -/

private lemma two_mul_le_two_pow (n : ℕ) : 2 * n ≤ 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rcases eq_or_ne n 0 with rfl | hn
    · decide
    · have h2 : 2 ≤ 2 ^ n := by
        simpa using Nat.pow_le_pow_right (by decide : 1 ≤ 2) (Nat.pos_of_ne_zero hn)
      rw [pow_succ']
      omega

private lemma exists_eval_lt_add_two_pow (p : Polynomial ℕ) :
    ∃ K : ℕ, ∀ m : ℕ, p.eval m < (m + 2) ^ K := by
  induction p using Polynomial.induction_on' with
  | add r s hr hs =>
    rcases hr with ⟨Kr, hKr⟩
    rcases hs with ⟨Ks, hKs⟩
    refine ⟨Kr + Ks + 1, fun m ↦ ?_⟩
    simp only [Polynomial.eval_add]
    have h1 : (m + 2) ^ Kr ≤ (m + 2) ^ (Kr + Ks) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    have h2 : (m + 2) ^ Ks ≤ (m + 2) ^ (Kr + Ks) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    have hr_m := hKr m
    have hs_m := hKs m
    calc r.eval m + s.eval m
        < (m + 2) ^ (Kr + Ks) + (m + 2) ^ (Kr + Ks) := by omega
      _ = 2 * (m + 2) ^ (Kr + Ks) := by ring
      _ ≤ (m + 2) * (m + 2) ^ (Kr + Ks) := Nat.mul_le_mul_right _ (by omega)
      _ = (m + 2) ^ (Kr + Ks + 1) := by rw [pow_succ']
  | monomial d c =>
    refine ⟨c + 1 + d, fun m ↦ ?_⟩
    simp only [Polynomial.eval_monomial]
    have hc : c < (m + 2) ^ (c + 1) :=
      lt_of_lt_of_le (lt_trans (Nat.lt_succ_self c) Nat.lt_two_pow_self)
        (Nat.pow_le_pow_left (by omega) (c + 1))
    have hd : m ^ d ≤ (m + 2) ^ d := Nat.pow_le_pow_left (by omega) d
    have hpos : 0 < (m + 2) ^ d := by positivity
    calc c * m ^ d
        ≤ c * (m + 2) ^ d := Nat.mul_le_mul_left c hd
      _ < (m + 2) ^ (c + 1) * (m + 2) ^ d := Nat.mul_lt_mul_of_pos_right hc hpos
      _ = (m + 2) ^ (c + 1 + d) := (pow_add (m + 2) (c + 1) d).symm

/-- Every univariate polynomial `p : Polynomial ℕ` is eventually strictly dominated by `2 ^ m`:
there exists `N : ℕ` such that `p.eval m < 2 ^ m` for all `m ≥ N`. -/
theorem exists_poly_lt_two_pow (p : Polynomial ℕ) :
    ∃ N : ℕ, ∀ m ≥ N, p.eval m < 2 ^ m := by
  rcases exists_eval_lt_add_two_pow p with ⟨K, hK⟩
  rcases eq_or_ne K 0 with rfl | hK0
  · exact ⟨0, fun m _ ↦ lt_of_lt_of_le (by simpa using hK m) Nat.one_le_two_pow⟩
  · refine ⟨K * (2 * K + 3), fun m hm ↦ lt_of_lt_of_le (hK m) ?_⟩
    let q := m / K
    have hq_ge : 2 * K + 3 ≤ q :=
      (Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero hK0)).mpr (by linarith)
    let r := q - (K + 1)
    have hqr : q = K + 1 + r := by omega
    have hr_ge : K + 2 ≤ r := by omega
    have hmod : m % K < K := Nat.mod_lt m (Nat.pos_of_ne_zero hK0)
    have hdiv_eq : K * q + m % K = m := Nat.div_add_mod m K
    have hm_le : m + 2 ≤ (K + 1) * (q + 2) := by nlinarith
    have hK_pow : K + 1 ≤ 2 ^ K := Nat.succ_le_of_lt Nat.lt_two_pow_self
    have hq2_le : q + 2 ≤ 2 ^ (r + 1) := by
      have h2r : 2 * r ≤ 2 ^ r := two_mul_le_two_pow r
      rw [pow_succ']
      omega
    have hm_pow : m + 2 ≤ 2 ^ q := by
      calc m + 2
          ≤ (K + 1) * (q + 2) := hm_le
        _ ≤ 2 ^ K * 2 ^ (r + 1) := Nat.mul_le_mul hK_pow hq2_le
        _ = 2 ^ q := by rw [← pow_add, show K + (r + 1) = q by omega]
    calc (m + 2) ^ K
        ≤ (2 ^ q) ^ K := Nat.pow_le_pow_left hm_pow K
      _ = 2 ^ (K * q) := by rw [← pow_mul, mul_comm]
      _ ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) (Nat.mul_div_le m K)

end Computability

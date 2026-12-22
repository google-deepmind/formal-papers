module

public import PaperLib.Computability.Complexity.PolynomialTime.BinaryNatList
public import PaperLib.Computability.Complexity.PolynomialTime.SignedBinaryArithmetic

import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Polynomial-Time List Iteration, Signed Codecs, and Extended Euclidean Algorithm

This module develops deterministic polynomial-time combinators over finite-alphabet multi-stack
Turing machines (`Turing.FinTM2`) under standard Lean axioms: bounded iteration on binary-encoded
natural-number lists, unary first-index search, clamped binary-to-unary conversion, a
polynomial-time signed integer zigzag codec into `ℕ` (together with signed remainder, signed
equality, and non-negative modular reduction), and the executable Extended Euclidean Algorithm
producing exact Bézout coefficients with linear-size intermediate bounds.

## Main definitions

- `PaperLib.Computability.iterNatList`: bounded iteration of a state transition on `List ℕ`.
- `PaperLib.Computability.findFirstLt`: first index `< N` satisfying a Boolean predicate, or `N`.
- `PaperLib.Computability.clampBinToUnary`: unary count clamping a natural number against a bound.
- `PaperLib.Computability.intToNatCode`, `PaperLib.Computability.natCodeToInt`: signed integer
  zigzag codec `ℤ → ℕ` and its left inverse `ℕ → ℤ`.
- `PaperLib.Computability.modNatD`: non-negative canonical residue `z mod D` in `ℕ`.
- `PaperLib.Computability.extGcdStep`, `PaperLib.Computability.extGcdRun`,
  `PaperLib.Computability.extGcdList`, `PaperLib.Computability.extGcdG`,
  `PaperLib.Computability.extGcdCoeffA`, `PaperLib.Computability.extGcdCoeffB`: executable
  Extended Euclidean Algorithm and its extracted GCD and Bézout outputs.

## Main results

- `PaperLib.Computability.computableInPolyTime_iterate_natList`: polynomial-time bounded
  iteration on binary-encoded `List ℕ` states.
- `PaperLib.Computability.findFirstLt_spec`,
  `PaperLib.Computability.computableInPolyTime_findFirst_lt`: correctness and polynomial-time
  computability of unary first-index search.
- `PaperLib.Computability.clampBinToUnary_eq_min`,
  `PaperLib.Computability.computableInPolyTime_clampBinToUnary`,
  `PaperLib.Computability.computableInPolyTime_binToUnary_of_le`: clamped and bounded
  binary-to-unary conversion in polynomial time.
- `PaperLib.Computability.natCodeToInt_intToNatCode`,
  `PaperLib.Computability.computableInPolyTime_intToNatCode`,
  `PaperLib.Computability.computableInPolyTime_natCodeToInt`,
  `PaperLib.Computability.computableInPolyTime_emod_int`,
  `PaperLib.Computability.computableInPolyTime_eq_int`,
  `PaperLib.Computability.computableInPolyTime_modNatD`: polynomial-time signed zigzag codec,
  signed remainder, signed equality, and non-negative modular reduction.
- `PaperLib.Computability.extGcdG_eq_gcd`, `PaperLib.Computability.extGcd_bezout`,
  `PaperLib.Computability.natAbs_extGcdCoeffA_le`,
  `PaperLib.Computability.natAbs_extGcdCoeffB_le`,
  `PaperLib.Computability.computableInPolyTime_extGcdList`,
  `PaperLib.Computability.computableInPolyTime_extGcdG`,
  `PaperLib.Computability.computableInPolyTime_extGcdCoeffA`,
  `PaperLib.Computability.computableInPolyTime_extGcdCoeffB`: correctness, linear coefficient
  bounds, and polynomial-time computability of the Extended Euclidean Algorithm.
- `PaperLib.Computability.computableInPolyTime_natSqrt`: polynomial-time binary integer floor
  square root `Nat.sqrt` via binary search.

## References

- S. Arora and B. Barak, *Computational Complexity: A Modern Approach*, Cambridge University
  Press, 2009, Chapter 1.
- J. von zur Gathen and J. Gerhard, *Modern Computer Algebra*, 3rd ed., Cambridge University
  Press, 2013, Chapter 3.
-/

public section

namespace PaperLib.Computability

open _root_.Computability

section PolyTimeHelpers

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

private lemma pgetD [Finite αΓ] {f : α → List ℕ}
    (hf : ComputableInPolyTime ea encodeBinaryNatList f) (k : ℕ) :
    ComputableInPolyTime ea encodeBinaryNat (fun x ↦ (f x).getD k 0) :=
  (hf.prodMk (pconst k)).comp computableInPolyTime_getD_binNatList

private lemma pconsNat {f : α → ℕ} {g : α → List ℕ}
    (hf : ComputableInPolyTime ea encodeBinaryNat f)
    (hg : ComputableInPolyTime ea encodeBinaryNatList g) :
    ComputableInPolyTime ea encodeBinaryNatList (fun x ↦ f x :: g x) :=
  (hf.prodMk hg).comp computableInPolyTime_cons_binNatList

end PolyTimeHelpers

/-! ### 1. Bounded Iteration on Binary-Encoded Natural-Number Lists -/

/-- `k`-step bounded iteration of a list transition `step : (α × ℕ) × List ℕ → List ℕ`
starting from `init x : List ℕ`. -/
def iterNatList {α : Type*} (step : (α × ℕ) × List ℕ → List ℕ) (init : α → List ℕ) (x : α) :
    ℕ → List ℕ
  | 0 => init x
  | k + 1 => step ((x, k), iterNatList step init x k)

/-- At step `0`, `iterNatList` returns `init x`. -/
@[simp, grind =]
theorem iterNatList_zero {α : Type*} (step : (α × ℕ) × List ℕ → List ℕ) (init : α → List ℕ)
    (x : α) : iterNatList step init x 0 = init x := by
  simp [iterNatList]

/-- At step `k + 1`, `iterNatList` applies `step` to `((x, k), iterNatList step init x k)`. -/
@[simp, grind =]
theorem iterNatList_succ {α : Type*} (step : (α × ℕ) × List ℕ → List ℕ) (init : α → List ℕ)
    (x : α) (k : ℕ) :
    iterNatList step init x (k + 1) = step ((x, k), iterNatList step init x k) := by
  simp [iterNatList]

/-- Bounded unary iteration on binary-encoded `List ℕ` states: if `bound`, `init`, and `step` are
computable in polynomial time and every intermediate state `iterNatList step init x j`
(`j ≤ bound x`) has `encodeBinaryNatList`-length at most `S.eval (ea x).length`, then
`x ↦ iterNatList step init x (bound x)` is computable in polynomial time. -/
theorem computableInPolyTime_iterate_natList {α αΓ : Type} {ea : α → List αΓ}
    {bound : α → ℕ} {init : α → List ℕ} {step : (α × ℕ) × List ℕ → List ℕ}
    (hbound : ComputableInPolyTime ea unaryUnit bound)
    (hinit : ComputableInPolyTime ea encodeBinaryNatList init)
    (hstep : ComputableInPolyTime
      (encodeProdList (encodeProdList ea unaryUnit) encodeBinaryNatList)
      encodeBinaryNatList step)
    (S : Polynomial ℕ)
    (hS : ∀ x j, j ≤ bound x →
      (encodeBinaryNatList (iterNatList step init x j)).length ≤ S.eval (ea x).length) :
    ComputableInPolyTime ea encodeBinaryNatList (fun x ↦ iterNatList step init x (bound x)) := by
  rcases computableInPolyTime_iff.mp hbound with ⟨Mb⟩
  let _ := Mb.tm.Γk₀Fin
  let _ : Fintype αΓ := Fintype.ofEquiv _ Mb.inputAlphabet
  let initRaw : α → List Bool := fun x ↦ encodeBinaryNatList (init x)
  let stepRaw : (α × ℕ) × List Bool → List Bool :=
    fun p ↦ encodeBinaryNatList (step (p.1, decodeBinaryNatList p.2))
  have hinv : ∀ x j, iterUnary stepRaw initRaw x j =
      encodeBinaryNatList (iterNatList step init x j) := fun x j ↦ by
    induction j with
    | zero => rw [iterUnary_zero, iterNatList_zero]
    | succ j ih =>
      rw [iterUnary_succ, ih, iterNatList_succ]
      simp [stepRaw, decodeBinaryNatList_encodeBinaryNatList]
  have hinitRaw : ComputableInPolyTime ea (id : List Bool → List Bool) initRaw :=
    hinit.comp computableInPolyTime_encodeBinaryNatList_raw
  have hstepRaw : ComputableInPolyTime
      (encodeProdList (encodeProdList ea unaryUnit) (id : List Bool → List Bool))
      (id : List Bool → List Bool) stepRaw :=
    ((pfst.prodMk (psnd.comp computableInPolyTime_decodeBinaryNatList)).comp hstep).comp
      computableInPolyTime_encodeBinaryNatList_raw
  have hiter := hbound.iterate_unary hinitRaw hstepRaw S fun x j hj ↦ by
    rw [hinv x j]; exact hS x j hj
  exact computableInPolyTime_of_raw hiter fun x ↦ hinv x (bound x)

/-! ### 2. Unary First-Index Search and Clamped Binary-to-Unary Conversion -/

private lemma filter_range_decide_lt (N k : ℕ) (hk : k ≤ N) :
    (List.range N).filter (fun i ↦ decide (i < k)) = List.range k := by
  induction N with
  | zero =>
    obtain rfl : k = 0 := Nat.eq_zero_of_le_zero hk
    rfl
  | succ N ih =>
    rw [List.range_succ, List.filter_append]
    rcases Nat.eq_or_lt_of_le hk with rfl | hlt
    · have hleft : (List.range N).filter (fun i ↦ decide (i < N + 1)) = List.range N := by
        rw [List.filter_eq_self]
        intro i hi
        exact decide_eq_true (Nat.lt_succ_of_lt (List.mem_range.mp hi))
      rw [hleft, List.filter_cons, List.filter_nil]
      simp [List.range_succ]
    · have hle : k ≤ N := Nat.le_of_lt_succ hlt
      have hnot : ¬ (N < k) := by omega
      rw [ih hle, List.filter_cons, List.filter_nil, decide_eq_false hnot]
      simp

private lemma length_filter_range_eq_of_eq_lt (N k : ℕ) (hk : k ≤ N) (Q : ℕ → Bool)
    (hQ : ∀ i < N, Q i = decide (i < k)) :
    ((List.range N).filter Q).length = k := by
  have hcongr : (List.range N).filter Q = (List.range N).filter (fun i ↦ decide (i < k)) :=
    List.filter_congr fun i hi ↦ hQ i (List.mem_range.mp hi)
  rw [hcongr, filter_range_decide_lt N k hk, List.length_range]

/-- First index `k < N` with `P k = true`, or `N` if `P k = false` for all `k < N`. -/
def findFirstLt (N : ℕ) (P : ℕ → Bool) : ℕ :=
  ((List.range N).filter (fun i ↦ !((List.range (i + 1)).any P))).length

/-- `findFirstLt N P` never exceeds the search bound `N`. -/
theorem findFirstLt_le (N : ℕ) (P : ℕ → Bool) : findFirstLt N P ≤ N :=
  (List.length_filter_le _ _).trans (by simp)

/-- Specification of `findFirstLt N P`: when an index `k < N` satisfies `P k = true`,
`findFirstLt N P` is the least such index; otherwise `findFirstLt N P = N`. -/
theorem findFirstLt_spec (N : ℕ) (P : ℕ → Bool) :
    ((∃ k < N, P k = true) →
      findFirstLt N P < N ∧ P (findFirstLt N P) = true ∧
        ∀ j < findFirstLt N P, P j = false) ∧
    ((∀ k < N, P k = false) → findFirstLt N P = N) := by
  classical
  let Q : ℕ → Bool := fun i ↦ !((List.range (i + 1)).any P)
  have hQ_iff : ∀ i, Q i = true ↔ ∀ j ≤ i, P j = false := fun i ↦ by
    simp only [Q, Bool.not_eq_true', List.any_eq_false, List.mem_range, Bool.not_eq_true]
    exact ⟨fun h j hj ↦ h j (Nat.lt_succ_of_le hj), fun h j hj ↦ h j (Nat.le_of_lt_succ hj)⟩
  constructor
  · intro hex
    let k₀ := Nat.find hex
    have hk₀ : k₀ < N ∧ P k₀ = true := Nat.find_spec hex
    have hk₀_min : ∀ j < k₀, P j = false := fun j hj ↦ by
      have hnot : ¬ (j < N ∧ P j = true) := Nat.find_min hex hj
      have hjN : j < N := lt_trans hj hk₀.1
      cases hPj : P j
      · rfl
      · exact False.elim (hnot ⟨hjN, hPj⟩)
    have hval : findFirstLt N P = k₀ := by
      refine length_filter_range_eq_of_eq_lt N k₀ (le_of_lt hk₀.1) Q fun i _ ↦ ?_
      by_cases hi : i < k₀
      · rw [decide_eq_true hi, (hQ_iff i).mpr fun j hj ↦ hk₀_min j (lt_of_le_of_lt hj hi)]
      · rw [decide_eq_false hi]
        cases hQi : Q i
        · rfl
        · have hfalse := (hQ_iff i).mp hQi k₀ (by omega)
          rw [hk₀.2] at hfalse
          cases hfalse
    rw [hval]
    exact ⟨hk₀.1, hk₀.2, hk₀_min⟩
  · intro hall
    refine length_filter_range_eq_of_eq_lt N N le_rfl Q fun i hi ↦ ?_
    rw [decide_eq_true hi, (hQ_iff i).mpr fun j hj ↦ hall j (lt_of_le_of_lt hj hi)]

/-- Unary first-index search `x ↦ findFirstLt (bound x) (fun i ↦ P (x, i))` is computable in
polynomial time whenever `bound` (into unary) and `P` are computable in polynomial time. -/
theorem computableInPolyTime_findFirst_lt {α αΓ : Type} {ea : α → List αΓ}
    {bound : α → ℕ} {P : α × ℕ → Bool}
    (hbound : ComputableInPolyTime ea unaryUnit bound)
    (hP : ComputableInPolyTime (encodeProdList ea unaryUnit) encodeBool P) :
    ComputableInPolyTime ea unaryUnit
      (fun x ↦ findFirstLt (bound x) (fun i ↦ P (x, i))) := by
  rcases computableInPolyTime_iff.mp hbound with ⟨Mb⟩
  let _ := Mb.tm.Γk₀Fin
  let _ : Fintype αΓ := Fintype.ofEquiv _ Mb.inputAlphabet
  have hQ : ComputableInPolyTime (encodeProdList ea unaryUnit) encodeBool
      (fun p : α × ℕ ↦ !((List.range (p.2 + 1)).any (fun j ↦ P (p.1, j)))) :=
    ((psnd.comp computableInPolyTime_succ_unary).exists_lt
      (((pfst.comp pfst).prodMk psnd).comp hP)).not
  exact hbound.count_lt hQ

/-- Clamped unary value of `x : ℕ` against `bound : ℕ`, defined as the number of indices
`i < bound` satisfying `i < x`. -/
def clampBinToUnary (bound x : ℕ) : ℕ :=
  ((List.range bound).filter (fun i ↦ decide (i < x))).length

/-- `clampBinToUnary bound x` equals `min x bound`. -/
@[simp, grind =]
theorem clampBinToUnary_eq_min (bound x : ℕ) :
    clampBinToUnary bound x = min x bound := by
  refine length_filter_range_eq_of_eq_lt bound (min x bound) (min_le_right x bound)
    (fun i ↦ decide (i < x)) fun i hi ↦ ?_
  by_cases h : i < x
  · have hm : i < min x bound := lt_min h hi
    simp [h, hm]
  · have hm : ¬ (i < min x bound) := fun hlt ↦ h (lt_of_lt_of_le hlt (min_le_left x bound))
    simp [h, hm]

/-- Clamped binary-to-unary conversion `x ↦ clampBinToUnary (bound x) (f x)` is computable in
polynomial time whenever `bound` is unary-computable and `f` is binary-computable. -/
theorem computableInPolyTime_clampBinToUnary {α αΓ : Type} {ea : α → List αΓ}
    {bound f : α → ℕ}
    (hbound : ComputableInPolyTime ea unaryUnit bound)
    (hf : ComputableInPolyTime ea encodeBinaryNat f) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ clampBinToUnary (bound x) (f x)) := by
  rcases computableInPolyTime_iff.mp hbound with ⟨Mb⟩
  let _ := Mb.tm.Γk₀Fin
  let _ : Fintype αΓ := Fintype.ofEquiv _ Mb.inputAlphabet
  have hP : ComputableInPolyTime (encodeProdList ea unaryUnit) encodeBool
      (fun p : α × ℕ ↦ decide (p.2 < f p.1)) :=
    ((psnd.comp computableInPolyTime_unary_to_binary).prodMk (pfst.comp hf)).comp
      computableInPolyTime_lt_nat_binary
  exact hbound.count_lt hP

/-- Bounded binary-to-unary conversion: if `f` is computable in polynomial time into binary,
`bound` is computable in polynomial time into unary, and `f x ≤ bound x` for all `x`, then `f` is
computable in polynomial time into unary. -/
theorem computableInPolyTime_binToUnary_of_le {α αΓ : Type} {ea : α → List αΓ}
    {bound f : α → ℕ}
    (hbound : ComputableInPolyTime ea unaryUnit bound)
    (hf : ComputableInPolyTime ea encodeBinaryNat f)
    (hle : ∀ x, f x ≤ bound x) :
    ComputableInPolyTime ea unaryUnit f :=
  (computableInPolyTime_clampBinToUnary hbound hf).of_eq fun x ↦ by
    rw [clampBinToUnary_eq_min, Nat.min_eq_left (hle x)]

/-! ### 3. Signed Integer Zigzag Codec, Remainder, Equality, and Modular Reduction -/

/-- Signed integer zigzag encoding `ℤ → ℕ`: sends `z < 0` to `2 * z.natAbs + 1` and `z ≥ 0` to
`2 * z.natAbs`. -/
def intToNatCode (z : ℤ) : ℕ :=
  if z < 0 then 2 * z.natAbs + 1 else 2 * z.natAbs

/-- Left inverse `ℕ → ℤ` to the signed integer zigzag encoding `intToNatCode`. -/
def natCodeToInt (n : ℕ) : ℤ :=
  if n % 2 = 1 then -((n / 2 : ℕ) : ℤ) else ((n / 2 : ℕ) : ℤ)

/-- Definitional equation for `intToNatCode`. -/
theorem intToNatCode_eq (z : ℤ) :
    intToNatCode z = if z < 0 then 2 * z.natAbs + 1 else 2 * z.natAbs := by
  simp [intToNatCode]

/-- Definitional equation for `natCodeToInt`. -/
theorem natCodeToInt_eq (n : ℕ) :
    natCodeToInt n = if n % 2 = 1 then -((n / 2 : ℕ) : ℤ) else ((n / 2 : ℕ) : ℤ) := by
  simp [natCodeToInt]

/-- `natCodeToInt` is a left inverse to `intToNatCode`. -/
@[simp, grind =]
theorem natCodeToInt_intToNatCode (z : ℤ) : natCodeToInt (intToNatCode z) = z := by
  by_cases hz : z < 0
  · simp only [intToNatCode, natCodeToInt, hz, ↓reduceIte]
    have hmod : (2 * z.natAbs + 1) % 2 = 1 := by omega
    have hdiv : (2 * z.natAbs + 1) / 2 = z.natAbs := by omega
    simp only [hmod, ↓reduceIte, hdiv]
    omega
  · simp only [intToNatCode, natCodeToInt, hz, ↓reduceIte]
    have hmod : (2 * z.natAbs) % 2 ≠ 1 := by omega
    have hdiv : (2 * z.natAbs) / 2 = z.natAbs := by omega
    simp only [hmod, ↓reduceIte, hdiv]
    omega

/-- The zigzag code of `0 : ℤ` is `0`. -/
@[simp, grind =]
theorem intToNatCode_zero : intToNatCode 0 = 0 := by
  simp [intToNatCode]

/-- Decoding the zigzag code `0` gives `0 : ℤ`. -/
@[simp, grind =]
theorem natCodeToInt_zero : natCodeToInt 0 = 0 := by
  simp [natCodeToInt]

/-- Linear upper bound `intToNatCode z ≤ 2 * z.natAbs + 1`. -/
theorem intToNatCode_le (z : ℤ) : intToNatCode z ≤ 2 * z.natAbs + 1 := by
  by_cases hz : z < 0 <;> simp [intToNatCode, hz]

/-- Magnitude bound `(natCodeToInt n).natAbs ≤ n`. -/
theorem natAbs_natCodeToInt_le (n : ℕ) : (natCodeToInt n).natAbs ≤ n := by
  by_cases h : n % 2 = 1 <;> simp [natCodeToInt, h] <;> omega

/-- The signed zigzag encoder `intToNatCode` is computable in polynomial time. -/
theorem computableInPolyTime_intToNatCode :
    ComputableInPolyTime encodeSignedBinaryInt encodeBinaryNat intToNatCode := by
  have hneg : ComputableInPolyTime encodeSignedBinaryInt encodeBool (fun z : ℤ ↦ decide (z < 0)) :=
    ((pid (ea := encodeSignedBinaryInt)).prodMk (pconst 0)).comp computableInPolyTime_lt_int
  have htwoAbs : ComputableInPolyTime encodeSignedBinaryInt encodeBinaryNat
      (fun z : ℤ ↦ 2 * z.natAbs) :=
    ((pconst 2).prodMk computableInPolyTime_natAbs_int).comp computableInPolyTime_mul_nat_binary
  refine (ComputableInPolyTime.ite hneg
    (htwoAbs.comp computableInPolyTime_succ_nat_binary) htwoAbs).of_eq fun z ↦ ?_
  by_cases hz : z < 0 <;> simp [intToNatCode, hz]

/-- The signed zigzag decoder `natCodeToInt` is computable in polynomial time. -/
theorem computableInPolyTime_natCodeToInt :
    ComputableInPolyTime encodeBinaryNat encodeSignedBinaryInt natCodeToInt := by
  have hodd : ComputableInPolyTime encodeBinaryNat encodeBool (fun n : ℕ ↦ decide (n % 2 = 1)) :=
    computableInPolyTime_mod2_eq_zero_binNat.not.of_eq fun n ↦ by
      by_cases h : n % 2 = 0
      · simp [h]
      · simp [h]; omega
  have hpos : ComputableInPolyTime encodeBinaryNat encodeSignedBinaryInt
      (fun n : ℕ ↦ ((n / 2 : ℕ) : ℤ)) :=
    computableInPolyTime_div2_binNat.comp computableInPolyTime_natCast_int
  have hneg : ComputableInPolyTime encodeBinaryNat encodeSignedBinaryInt
      (fun n : ℕ ↦ -((n / 2 : ℕ) : ℤ)) :=
    hpos.comp computableInPolyTime_neg_int
  refine (ComputableInPolyTime.ite hodd hneg hpos).of_eq fun n ↦ ?_
  by_cases h : n % 2 = 1 <;> simp [natCodeToInt, h]

/-- Signed Euclidean integer remainder `(x, y) ↦ x % y` is computable in polynomial time. -/
theorem computableInPolyTime_emod_int :
    ComputableInPolyTime (encodeProdList encodeSignedBinaryInt encodeSignedBinaryInt)
      encodeSignedBinaryInt (fun p : ℤ × ℤ ↦ p.1 % p.2) := by
  have hmul : ComputableInPolyTime (encodeProdList encodeSignedBinaryInt encodeSignedBinaryInt)
      encodeSignedBinaryInt (fun p : ℤ × ℤ ↦ p.2 * (p.1 / p.2)) :=
    ((psnd (ea := encodeSignedBinaryInt) (eb := encodeSignedBinaryInt)).prodMk
      computableInPolyTime_ediv_int).comp computableInPolyTime_mul_int
  refine (((pfst (ea := encodeSignedBinaryInt) (eb := encodeSignedBinaryInt)).prodMk hmul).comp
    computableInPolyTime_sub_int).of_eq fun ⟨x, y⟩ ↦ ?_
  dsimp only [Function.comp_apply]
  linarith [Int.mul_ediv_add_emod x y]

/-- Signed integer equality `(x, y) ↦ decide (x = y)` is computable in polynomial time. -/
theorem computableInPolyTime_eq_int :
    ComputableInPolyTime (encodeProdList encodeSignedBinaryInt encodeSignedBinaryInt) encodeBool
      (fun p : ℤ × ℤ ↦ decide (p.1 = p.2)) := by
  refine (computableInPolyTime_le_int.and
    (((psnd (ea := encodeSignedBinaryInt) (eb := encodeSignedBinaryInt)).prodMk
      (pfst (ea := encodeSignedBinaryInt) (eb := encodeSignedBinaryInt))).comp
      computableInPolyTime_le_int)).of_eq fun ⟨x, y⟩ ↦ ?_
  by_cases h : x = y
  · simp [h]
  · simp only [Function.comp_apply, decide_eq_false h, Bool.and_eq_false_iff,
      decide_eq_false_iff_not]
    omega

/-- Non-negative canonical residue of `z : ℤ` modulo `D : ℕ`, returning `0` when `D = 0`. -/
def modNatD (z : ℤ) (D : ℕ) : ℕ :=
  if D = 0 then 0 else (z % (D : ℤ)).toNat

/-- Reduction modulo `0` returns `0`. -/
@[simp, grind =]
theorem modNatD_zero (z : ℤ) : modNatD z 0 = 0 := by simp [modNatD]

/-- For positive `D`, `modNatD z D < D`. -/
theorem modNatD_lt_of_pos (z : ℤ) {D : ℕ} (hD : 0 < D) : modNatD z D < D := by
  have hne : D ≠ 0 := Nat.ne_of_gt hD
  have hlt : z % (D : ℤ) < (D : ℤ) := Int.emod_lt_of_pos z (Int.natCast_pos.mpr hD)
  simp only [modNatD, hne, ↓reduceIte]
  omega

/-- `modNatD z D ≤ D` holds for every `z : ℤ` and `D : ℕ`. -/
theorem modNatD_le (z : ℤ) (D : ℕ) : modNatD z D ≤ D := by
  rcases Nat.eq_zero_or_pos D with rfl | hD
  · simp
  · exact le_of_lt (modNatD_lt_of_pos z hD)

/-- For positive `D`, casting `modNatD z D` back to `ℤ` recovers `z % (D : ℤ)`. -/
theorem intCast_modNatD_of_pos (z : ℤ) {D : ℕ} (hD : 0 < D) :
    (modNatD z D : ℤ) = z % (D : ℤ) := by
  have hne : D ≠ 0 := Nat.ne_of_gt hD
  have hnn : 0 ≤ z % (D : ℤ) := Int.emod_nonneg z (Int.natCast_ne_zero.mpr hne)
  simp [modNatD, hne, Int.toNat_of_nonneg hnn]

/-- Non-negative modular reduction `(z, D) ↦ modNatD z D` is computable in polynomial time. -/
theorem computableInPolyTime_modNatD :
    ComputableInPolyTime (encodeProdList encodeSignedBinaryInt encodeBinaryNat) encodeBinaryNat
      (fun p : ℤ × ℕ ↦ modNatD p.1 p.2) := by
  have hD0 : ComputableInPolyTime (encodeProdList encodeSignedBinaryInt encodeBinaryNat) encodeBool
      (fun p : ℤ × ℕ ↦ decide (p.2 = 0)) :=
    ((psnd (ea := encodeSignedBinaryInt) (eb := encodeBinaryNat)).prodMk (pconst 0)).comp
      computableInPolyTime_eq_nat_binary
  have hrem : ComputableInPolyTime (encodeProdList encodeSignedBinaryInt encodeBinaryNat)
      encodeBinaryNat (fun p : ℤ × ℕ ↦ (p.1 % (p.2 : ℤ)).toNat) :=
    (((pfst (ea := encodeSignedBinaryInt) (eb := encodeBinaryNat)).prodMk
      ((psnd (ea := encodeSignedBinaryInt) (eb := encodeBinaryNat)).comp
        computableInPolyTime_natCast_int)).comp computableInPolyTime_emod_int).comp
      computableInPolyTime_toNat_int
  refine (ComputableInPolyTime.ite hD0 (pconst 0) hrem).of_eq fun ⟨z, D⟩ ↦ ?_
  by_cases h : D = 0 <;> simp [modNatD, h]

/-! ### 4. Executable Extended Euclidean Algorithm -/

/-- Single unsigned transition step of the Extended Euclidean Algorithm on a 7-element state
`[r₀, r₁, u₀, u₁, v₀, v₁, sgn]`. When `r₁ = 0`, the state is left unchanged. -/
def extGcdStep (st : List ℕ) : List ℕ :=
  let r0 := st.getD 0 0
  let r1 := st.getD 1 0
  let u0 := st.getD 2 0
  let u1 := st.getD 3 0
  let v0 := st.getD 4 0
  let v1 := st.getD 5 0
  let sgn := st.getD 6 0
  if r1 = 0 then st
  else
    let q := r0 / r1
    let r2 := r0 % r1
    [r1, r2, u1, u0 + q * u1, v1, v0 + q * v1, 1 - sgn]

/-- Bounded iteration of `extGcdStep` for `(encodeBinaryNat a).length + (encodeBinaryNat b).length
+ 2` steps starting from `[a, b, 1, 0, 0, 1, 0]`. -/
def extGcdRun (a b : ℕ) : List ℕ :=
  iterNatList (fun p ↦ extGcdStep p.2) (fun p : ℕ × ℕ ↦ [p.1, p.2, 1, 0, 0, 1, 0]) (a, b)
    ((encodeBinaryNat a).length + (encodeBinaryNat b).length + 2)

/-- Executable Extended Euclidean Algorithm outputting `[g, intToNatCode α, intToNatCode β]`
with `g = Nat.gcd a b` and `α * a + β * b = g`. -/
def extGcdList (a b : ℕ) : List ℕ :=
  if a = 0 then [b, intToNatCode 0, intToNatCode 1]
  else if b = 0 then [a, intToNatCode 1, intToNatCode 0]
  else
    let st := extGcdRun a b
    let r0 := st.getD 0 0
    let u0 := st.getD 2 0
    let v0 := st.getD 4 0
    let sgn := st.getD 6 0
    let α : ℤ := if sgn = 0 then (u0 : ℤ) else -(u0 : ℤ)
    let β : ℤ := if sgn = 0 then -(v0 : ℤ) else (v0 : ℤ)
    [r0, intToNatCode α, intToNatCode β]

/-- Extracted GCD component of `extGcdList a b`. -/
def extGcdG (a b : ℕ) : ℕ :=
  (extGcdList a b).getD 0 0

/-- Extracted first Bézout coefficient of `extGcdList a b`. -/
def extGcdCoeffA (a b : ℕ) : ℤ :=
  natCodeToInt ((extGcdList a b).getD 1 0)

/-- Extracted second Bézout coefficient of `extGcdList a b`. -/
def extGcdCoeffB (a b : ℕ) : ℤ :=
  natCodeToInt ((extGcdList a b).getD 2 0)

private def extGcdIter (a b t : ℕ) : List ℕ :=
  iterNatList (fun p ↦ extGcdStep p.2) (fun p : ℕ × ℕ ↦ [p.1, p.2, 1, 0, 0, 1, 0]) (a, b) t

private lemma extGcdIter_zero (a b : ℕ) :
    extGcdIter a b 0 = [a, b, 1, 0, 0, 1, 0] := rfl

private lemma extGcdIter_succ (a b t : ℕ) :
    extGcdIter a b (t + 1) = extGcdStep (extGcdIter a b t) := rfl

private lemma extGcdStep_eq (r0 r1 u0 u1 v0 v1 sgn : ℕ) :
    extGcdStep [r0, r1, u0, u1, v0, v1, sgn] =
      if r1 = 0 then [r0, r1, u0, u1, v0, v1, sgn]
      else [r1, r0 % r1, u1, u0 + r0 / r1 * u1, v1, v0 + r0 / r1 * v1, 1 - sgn] := rfl

private lemma two_mul_mod_lt_of_le {r0 r1 : ℕ} (hr1 : 0 < r1) (hle : r1 ≤ r0) :
    2 * (r0 % r1) < r0 := by
  by_cases h2 : 2 * r1 ≤ r0
  · have hmod : r0 % r1 < r1 := Nat.mod_lt r0 hr1
    omega
  · have hq_ge : 1 ≤ r0 / r1 := Nat.div_pos hle hr1
    have hq_lt : r0 / r1 < 2 := (Nat.div_lt_iff_lt_mul hr1).mpr (by omega)
    have hq : r0 / r1 = 1 := by omega
    have hdm := Nat.div_add_mod r0 r1
    rw [hq, mul_one] at hdm
    omega

private lemma extGcdIter_inv {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (t : ℕ) :
    ∃ r0 r1 u0 u1 v0 v1 sgn : ℕ,
      extGcdIter a b t = [r0, r1, u0, u1, v0, v1, sgn] ∧
      (sgn = 0 ∨ sgn = 1) ∧
      1 ≤ r0 ∧
      Nat.gcd r0 r1 = Nat.gcd a b ∧
      (if sgn = 0 then (u0 : ℤ) * a - (v0 : ℤ) * b else (v0 : ℤ) * b - (u0 : ℤ) * a) = (r0 : ℤ) ∧
      (if sgn = 0 then (v1 : ℤ) * b - (u1 : ℤ) * a else (u1 : ℤ) * a - (v1 : ℤ) * b) = (r1 : ℤ) ∧
      u0 * r1 + u1 * r0 = b ∧
      v0 * r1 + v1 * r0 = a ∧
      r0 ≤ max a b ∧ r1 ≤ max a b ∧ u0 ≤ b ∧ u1 ≤ b ∧ v0 ≤ a ∧ v1 ≤ a ∧
      (t = 0 → r0 = a ∧ r1 = b) ∧
      (1 ≤ t → r1 ≤ r0 ∧ 2 ^ (t - 1) * r0 * r1 ≤ a * b) := by
  induction t with
  | zero =>
    refine ⟨a, b, 1, 0, 0, 1, 0, rfl, Or.inl rfl, ha, rfl, ?_, ?_, ?_, ?_,
      le_max_left a b, le_max_right a b, hb, Nat.zero_le b, Nat.zero_le a, ha,
      fun _ ↦ ⟨rfl, rfl⟩, fun h ↦ absurd h (by omega)⟩
    · simp
    · simp
    · ring
    · ring
  | succ t ih =>
    rcases ih with ⟨r0, r1, u0, u1, v0, v1, sgn, hst, hsgn, hr0, hgcd, hbez0, hbez1,
      hcrossU, hcrossV, hr0le, hr1le, hu0le, hu1le, hv0le, hv1le, ht0, ht1⟩
    rw [extGcdIter_succ, hst, extGcdStep_eq]
    by_cases hr1z : r1 = 0
    · subst hr1z
      simp only [↓reduceIte]
      refine ⟨r0, 0, u0, u1, v0, v1, sgn, rfl, hsgn, hr0, hgcd, hbez0, hbez1,
        hcrossU, hcrossV, hr0le, hr1le, hu0le, hu1le, hv0le, hv1le,
        fun h ↦ absurd h (by omega), fun _ ↦ ⟨Nat.zero_le r0, by simp⟩⟩
    · simp only [hr1z, ↓reduceIte]
      have hr1pos : 0 < r1 := Nat.pos_of_ne_zero hr1z
      set q := r0 / r1
      set r2 := r0 % r1
      have hr2lt : r2 < r1 := Nat.mod_lt r0 hr1pos
      have hdm : r1 * q + r2 = r0 := Nat.div_add_mod r0 r1
      have hdmZ : (r2 : ℤ) = (r0 : ℤ) - (q : ℤ) * (r1 : ℤ) := by
        have h : ((r1 * q + r2 : ℕ) : ℤ) = (r0 : ℤ) := by exact_mod_cast hdm
        push_cast at h
        linarith
      have hgcd' : Nat.gcd r1 r2 = Nat.gcd a b := by
        rw [← hgcd, Nat.gcd_comm r0 r1, Nat.gcd_rec r1 r0, Nat.gcd_comm]
      have hcrossU' : u1 * r2 + (u0 + q * u1) * r1 = b := by
        have h : u1 * r2 + (u0 + q * u1) * r1 = u0 * r1 + u1 * (r1 * q + r2) := by ring
        rw [h, hdm, hcrossU]
      have hcrossV' : v1 * r2 + (v0 + q * v1) * r1 = a := by
        have h : v1 * r2 + (v0 + q * v1) * r1 = v0 * r1 + v1 * (r1 * q + r2) := by ring
        rw [h, hdm, hcrossV]
      have hu2le : u0 + q * u1 ≤ b := by
        have h1 : u0 + q * u1 ≤ (u0 + q * u1) * r1 := Nat.le_mul_of_pos_right _ hr1pos
        omega
      have hv2le : v0 + q * v1 ≤ a := by
        have h1 : v0 + q * v1 ≤ (v0 + q * v1) * r1 := Nat.le_mul_of_pos_right _ hr1pos
        omega
      have hprod : 2 ^ t * r1 * r2 ≤ a * b := by
        rcases Nat.eq_zero_or_pos t with rfl | htpos
        · obtain ⟨hr0a, hr1b⟩ := ht0 rfl
          have hr2le : r2 ≤ a := by
            change r0 % r1 ≤ a
            rw [hr0a, hr1b]
            exact Nat.mod_le a b
          calc
            2 ^ 0 * r1 * r2 = r2 * b := by rw [hr1b]; ring
            _ ≤ a * b := Nat.mul_le_mul_right b hr2le
        · obtain ⟨hr1_le_r0, hpow⟩ := ht1 htpos
          have h2r2 : 2 * r2 < r0 := two_mul_mod_lt_of_le hr1pos hr1_le_r0
          have hpowEq : 2 ^ t = 2 ^ (t - 1) * 2 := by
            cases t with
            | zero => omega
            | succ k => simp [pow_succ]
          calc
            2 ^ t * r1 * r2 = 2 ^ (t - 1) * (2 * r2) * r1 := by rw [hpowEq]; ring
            _ ≤ 2 ^ (t - 1) * r0 * r1 := by
              apply Nat.mul_le_mul_right
              apply Nat.mul_le_mul_left
              exact le_of_lt h2r2
            _ ≤ a * b := hpow
      refine ⟨r1, r2, u1, u0 + q * u1, v1, v0 + q * v1, 1 - sgn, rfl, ?_, hr1pos, hgcd',
        ?_, ?_, hcrossU', hcrossV', hr1le, le_trans (le_of_lt hr2lt) hr1le,
        hu1le, hu2le, hv1le, hv2le, fun h ↦ absurd h (by omega), fun _ ↦ ⟨le_of_lt hr2lt, by
          simpa using hprod⟩⟩
      · rcases hsgn with rfl | rfl <;> simp
      · rcases hsgn with rfl | rfl <;> simpa using hbez1
      · rcases hsgn with rfl | rfl
        · simp only [Nat.sub_zero, one_ne_zero, ↓reduceIte]
          simp only [↓reduceIte] at hbez0 hbez1
          push_cast
          nlinarith
        · simp only [Nat.sub_self, ↓reduceIte]
          simp only [one_ne_zero, ↓reduceIte] at hbez0 hbez1
          push_cast
          nlinarith

private lemma extGcdIter_mem_le (a b t : ℕ) :
    (extGcdIter a b t).length = 7 ∧
    ∀ x ∈ extGcdIter a b t, x ≤ max (max a b) 1 := by
  by_cases ha : a = 0
  · subst ha
    by_cases hb : b = 0
    · subst hb
      induction t with
      | zero =>
        refine ⟨rfl, ?_⟩
        intro x hx
        simp only [extGcdIter_zero, List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
      | succ t ih =>
        have hst : extGcdIter 0 0 t = [0, 0, 1, 0, 0, 1, 0] := by
          clear ih
          induction t with
          | zero => rfl
          | succ k ihk => rw [extGcdIter_succ, ihk]; rfl
        rw [extGcdIter_succ, hst]
        refine ⟨rfl, ?_⟩
        intro x hx
        simp only [extGcdStep_eq, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    · cases t with
      | zero =>
        refine ⟨rfl, ?_⟩
        intro x hx
        simp only [extGcdIter_zero, List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
      | succ t =>
        have hst : extGcdIter 0 b (t + 1) = [b, 0, 0, 1, 1, 0, 1] := by
          induction t with
          | zero =>
            rw [extGcdIter_succ, extGcdIter_zero, extGcdStep_eq]
            simp [hb]
          | succ k ihk =>
            rw [extGcdIter_succ, ihk, extGcdStep_eq]
            rfl
        rw [hst]
        refine ⟨rfl, ?_⟩
        intro x hx
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  · by_cases hb : b = 0
    · subst hb
      have hst : extGcdIter a 0 t = [a, 0, 1, 0, 0, 1, 0] := by
        induction t with
        | zero => rfl
        | succ k ihk => rw [extGcdIter_succ, ihk]; rfl
      rw [hst]
      refine ⟨rfl, ?_⟩
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    · rcases extGcdIter_inv (Nat.pos_of_ne_zero ha) (Nat.pos_of_ne_zero hb) t with
        ⟨r0, r1, u0, u1, v0, v1, sgn, hst, hsgn, _, _, _, _, _, _,
          hr0le, hr1le, hu0le, hu1le, hv0le, hv1le, _, _⟩
      rw [hst]
      refine ⟨rfl, ?_⟩
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega

private lemma extGcdRun_spec {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    ∃ r0 u0 u1 v0 v1 sgn : ℕ,
      extGcdRun a b = [r0, 0, u0, u1, v0, v1, sgn] ∧
      (sgn = 0 ∨ sgn = 1) ∧
      r0 = Nat.gcd a b ∧
      (if sgn = 0 then (u0 : ℤ) * a - (v0 : ℤ) * b else (v0 : ℤ) * b - (u0 : ℤ) * a) = (r0 : ℤ) ∧
      u0 ≤ b ∧ v0 ≤ a := by
  set K := (encodeBinaryNat a).length + (encodeBinaryNat b).length + 2
  rcases extGcdIter_inv ha hb K with
    ⟨r0, r1, u0, u1, v0, v1, sgn, hst, hsgn, hr0, hgcd, hbez0, _, _, _, _, _,
      hu0le, _, hv0le, _, _, ht1⟩
  have hK1 : 1 ≤ K := by omega
  obtain ⟨_, hpow⟩ := ht1 hK1
  have hab_lt : a * b < 2 ^ (K - 1) := by
    have ha_lt : a < 2 ^ (encodeBinaryNat a).length := lt_two_pow_length_encodeBinaryNat a
    have hb_lt : b < 2 ^ (encodeBinaryNat b).length := lt_two_pow_length_encodeBinaryNat b
    have hmul : a * b < 2 ^ (encodeBinaryNat a).length * 2 ^ (encodeBinaryNat b).length :=
      Nat.mul_lt_mul'' ha_lt hb_lt
    rw [← pow_add] at hmul
    have hstep : 2 ^ ((encodeBinaryNat a).length + (encodeBinaryNat b).length) < 2 ^ (K - 1) :=
      Nat.pow_lt_pow_right (by decide : 1 < 2) (by omega)
    exact lt_trans hmul hstep
  have hr1_zero : r1 = 0 := by
    by_contra hr1ne
    have hr1pos : 1 ≤ r1 := Nat.pos_of_ne_zero hr1ne
    have hge : 2 ^ (K - 1) ≤ 2 ^ (K - 1) * r0 * r1 := by
      have h1 : 1 ≤ r0 * r1 := Nat.mul_le_mul hr0 hr1pos
      calc
        2 ^ (K - 1) = 2 ^ (K - 1) * 1 := (mul_one _).symm
        _ ≤ 2 ^ (K - 1) * (r0 * r1) := Nat.mul_le_mul_left _ h1
        _ = 2 ^ (K - 1) * r0 * r1 := (mul_assoc _ _ _).symm
    omega
  subst hr1_zero
  have hr0_eq : r0 = Nat.gcd a b := by simpa using hgcd
  exact ⟨r0, u0, u1, v0, v1, sgn, hst, hsgn, hr0_eq, hbez0, hu0le, hv0le⟩

/-- The GCD output `extGcdG a b` equals `Nat.gcd a b`. -/
theorem extGcdG_eq_gcd (a b : ℕ) : extGcdG a b = Nat.gcd a b := by
  by_cases ha : a = 0
  · subst ha; simp [extGcdG, extGcdList]
  · by_cases hb : b = 0
    · subst hb; simp [extGcdG, extGcdList, ha]
    · rcases extGcdRun_spec (Nat.pos_of_ne_zero ha) (Nat.pos_of_ne_zero hb) with
        ⟨r0, u0, u1, v0, v1, sgn, hrun, _, hr0, _, _, _⟩
      simp [extGcdG, extGcdList, ha, hb, hrun, hr0]

/-- Bézout identity: `extGcdCoeffA a b * a + extGcdCoeffB a b * b = Nat.gcd a b` in `ℤ`. -/
theorem extGcd_bezout (a b : ℕ) :
    extGcdCoeffA a b * (a : ℤ) + extGcdCoeffB a b * (b : ℤ) = (Nat.gcd a b : ℤ) := by
  by_cases ha : a = 0
  · subst ha; simp [extGcdCoeffA, extGcdCoeffB, extGcdList]
  · by_cases hb : b = 0
    · subst hb; simp [extGcdCoeffA, extGcdCoeffB, extGcdList, ha]
    · rcases extGcdRun_spec (Nat.pos_of_ne_zero ha) (Nat.pos_of_ne_zero hb) with
        ⟨r0, u0, u1, v0, v1, sgn, hrun, hsgn, hr0, hbez, _, _⟩
      simp only [extGcdCoeffA, extGcdCoeffB, extGcdList, ha, hb, ↓reduceIte, hrun,
        List.getD_cons_zero, List.getD_cons_succ, natCodeToInt_intToNatCode]
      rw [← hr0]
      rcases hsgn with rfl | rfl
      · simp only [↓reduceIte] at hbez ⊢
        linarith
      · simp only [one_ne_zero, ↓reduceIte] at hbez ⊢
        linarith

/-- Linear magnitude bound `(extGcdCoeffA a b).natAbs ≤ max 1 b`. -/
theorem natAbs_extGcdCoeffA_le (a b : ℕ) : (extGcdCoeffA a b).natAbs ≤ max 1 b := by
  by_cases ha : a = 0
  · subst ha; simp [extGcdCoeffA, extGcdList]
  · by_cases hb : b = 0
    · subst hb; simp [extGcdCoeffA, extGcdList, ha]
    · rcases extGcdRun_spec (Nat.pos_of_ne_zero ha) (Nat.pos_of_ne_zero hb) with
        ⟨r0, u0, u1, v0, v1, sgn, hrun, hsgn, _, _, hu0, _⟩
      simp only [extGcdCoeffA, extGcdList, ha, hb, ↓reduceIte, hrun,
        List.getD_cons_zero, List.getD_cons_succ, natCodeToInt_intToNatCode]
      rcases hsgn with rfl | rfl <;> simp <;> omega

/-- Linear magnitude bound `(extGcdCoeffB a b).natAbs ≤ max 1 a`. -/
theorem natAbs_extGcdCoeffB_le (a b : ℕ) : (extGcdCoeffB a b).natAbs ≤ max 1 a := by
  by_cases ha : a = 0
  · subst ha; simp [extGcdCoeffB, extGcdList]
  · by_cases hb : b = 0
    · subst hb; simp [extGcdCoeffB, extGcdList, ha]
    · rcases extGcdRun_spec (Nat.pos_of_ne_zero ha) (Nat.pos_of_ne_zero hb) with
        ⟨r0, u0, u1, v0, v1, sgn, hrun, hsgn, _, _, _, hv0⟩
      simp only [extGcdCoeffB, extGcdList, ha, hb, ↓reduceIte, hrun,
        List.getD_cons_zero, List.getD_cons_succ, natCodeToInt_intToNatCode]
      rcases hsgn with rfl | rfl <;> simp <;> omega

private lemma computableInPolyTime_extGcdStep :
    ComputableInPolyTime encodeBinaryNatList encodeBinaryNatList extGcdStep := by
  have hr0 := pgetD (pid (ea := encodeBinaryNatList)) 0
  have hr1 := pgetD (pid (ea := encodeBinaryNatList)) 1
  have hu0 := pgetD (pid (ea := encodeBinaryNatList)) 2
  have hu1 := pgetD (pid (ea := encodeBinaryNatList)) 3
  have hv0 := pgetD (pid (ea := encodeBinaryNatList)) 4
  have hv1 := pgetD (pid (ea := encodeBinaryNatList)) 5
  have hsgn := pgetD (pid (ea := encodeBinaryNatList)) 6
  have hr1z : ComputableInPolyTime encodeBinaryNatList encodeBool
      (fun st : List ℕ ↦ decide (st.getD 1 0 = 0)) :=
    (hr1.prodMk (pconst 0)).comp computableInPolyTime_eq_nat_binary
  have hq : ComputableInPolyTime encodeBinaryNatList encodeBinaryNat
      (fun st : List ℕ ↦ st.getD 0 0 / st.getD 1 0) :=
    (hr0.prodMk hr1).comp computableInPolyTime_div_nat_binary
  have hr2 : ComputableInPolyTime encodeBinaryNatList encodeBinaryNat
      (fun st : List ℕ ↦ st.getD 0 0 % st.getD 1 0) :=
    (hr0.prodMk hr1).comp computableInPolyTime_mod_nat_binary
  have hu2 : ComputableInPolyTime encodeBinaryNatList encodeBinaryNat
      (fun st : List ℕ ↦ st.getD 2 0 + (st.getD 0 0 / st.getD 1 0) * st.getD 3 0) :=
    (hu0.prodMk ((hq.prodMk hu1).comp computableInPolyTime_mul_nat_binary)).comp
      computableInPolyTime_add_nat_binary
  have hv2 : ComputableInPolyTime encodeBinaryNatList encodeBinaryNat
      (fun st : List ℕ ↦ st.getD 4 0 + (st.getD 0 0 / st.getD 1 0) * st.getD 5 0) :=
    (hv0.prodMk ((hq.prodMk hv1).comp computableInPolyTime_mul_nat_binary)).comp
      computableInPolyTime_add_nat_binary
  have hsgn' : ComputableInPolyTime encodeBinaryNatList encodeBinaryNat
      (fun st : List ℕ ↦ 1 - st.getD 6 0) :=
    ((pconst 1).prodMk hsgn).comp computableInPolyTime_sub_nat_binary
  have hnext : ComputableInPolyTime encodeBinaryNatList encodeBinaryNatList
      (fun st : List ℕ ↦
        [st.getD 1 0, st.getD 0 0 % st.getD 1 0, st.getD 3 0,
          st.getD 2 0 + (st.getD 0 0 / st.getD 1 0) * st.getD 3 0,
          st.getD 5 0,
          st.getD 4 0 + (st.getD 0 0 / st.getD 1 0) * st.getD 5 0,
          1 - st.getD 6 0]) :=
    pconsNat hr1 (pconsNat hr2 (pconsNat hu1 (pconsNat hu2
      (pconsNat hv1 (pconsNat hv2 (hsgn'.comp computableInPolyTime_singleton_binNatList))))))
  refine (ComputableInPolyTime.ite hr1z (pid (ea := encodeBinaryNatList)) hnext).of_eq fun st ↦ ?_
  simp [extGcdStep]

private lemma computableInPolyTime_extGcdRun :
    ComputableInPolyTime (encodeProdList encodeBinaryNat encodeBinaryNat) encodeBinaryNatList
      (fun p : ℕ × ℕ ↦ extGcdRun p.1 p.2) := by
  let enc := encodeProdList encodeBinaryNat encodeBinaryNat
  have hbound : ComputableInPolyTime enc unaryUnit
      (fun p : ℕ × ℕ ↦ (encodeBinaryNat p.1).length + (encodeBinaryNat p.2).length + 2) :=
    ((computableInPolyTime_length enc).prodMk (pconst 2)).comp
      computableInPolyTime_add_unary |>.of_eq fun ⟨a, b⟩ ↦ by
        simp [enc, length_encodeProdList]
  have hinit : ComputableInPolyTime enc encodeBinaryNatList
      (fun p : ℕ × ℕ ↦ [p.1, p.2, 1, 0, 0, 1, 0]) :=
    pconsNat (pfst (ea := encodeBinaryNat) (eb := encodeBinaryNat))
      (pconsNat (psnd (ea := encodeBinaryNat) (eb := encodeBinaryNat)) (pconst [1, 0, 0, 1, 0]))
  have hstep : ComputableInPolyTime
      (encodeProdList (encodeProdList enc unaryUnit) encodeBinaryNatList)
      encodeBinaryNatList (fun q : ((ℕ × ℕ) × ℕ) × List ℕ ↦ extGcdStep q.2) :=
    psnd.comp computableInPolyTime_extGcdStep
  refine computableInPolyTime_iterate_natList hbound hinit hstep
    (Polynomial.C 14 * Polynomial.X + Polynomial.C 28) fun ⟨a, b⟩ j _ ↦ ?_
  obtain ⟨hlen, hmem⟩ := extGcdIter_mem_le a b j
  have hboundEnc := length_encodeBinaryNatList_le_of_forall_le (extGcdIter a b j)
    (max (max a b) 1) hmem
  have hmaxLen : (encodeBinaryNat (max (max a b) 1)).length ≤
      (encodeBinaryNat a).length + (encodeBinaryNat b).length + 1 := by
    have h1 : (encodeBinaryNat 1).length ≤ 1 :=
      length_encodeBinaryNat_le_of_lt_two_pow 1 1 (by omega)
    rcases le_total (max a b) 1 with hle | hle
    · rw [max_eq_right hle]; omega
    · rw [max_eq_left hle]
      rcases le_total a b with hab | hab
      · rw [max_eq_right hab]; omega
      · rw [max_eq_left hab]; omega
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
    length_encodeProdList]
  change (encodeBinaryNatList (extGcdIter a b j)).length ≤ _
  rw [hlen] at hboundEnc
  omega

/-- The Extended Euclidean Algorithm `(a, b) ↦ extGcdList a b` is computable in polynomial time. -/
theorem computableInPolyTime_extGcdList :
    ComputableInPolyTime (encodeProdList encodeBinaryNat encodeBinaryNat) encodeBinaryNatList
      (fun p : ℕ × ℕ ↦ extGcdList p.1 p.2) := by
  let enc := encodeProdList encodeBinaryNat encodeBinaryNat
  have ha0 : ComputableInPolyTime enc encodeBool (fun p : ℕ × ℕ ↦ decide (p.1 = 0)) :=
    ((pfst (ea := encodeBinaryNat) (eb := encodeBinaryNat)).prodMk (pconst 0)).comp
      computableInPolyTime_eq_nat_binary
  have hb0 : ComputableInPolyTime enc encodeBool (fun p : ℕ × ℕ ↦ decide (p.2 = 0)) :=
    ((psnd (ea := encodeBinaryNat) (eb := encodeBinaryNat)).prodMk (pconst 0)).comp
      computableInPolyTime_eq_nat_binary
  have hcaseA0 : ComputableInPolyTime enc encodeBinaryNatList
      (fun p : ℕ × ℕ ↦ [p.2, intToNatCode 0, intToNatCode 1]) :=
    pconsNat (psnd (ea := encodeBinaryNat) (eb := encodeBinaryNat))
      (pconst [intToNatCode 0, intToNatCode 1])
  have hcaseB0 : ComputableInPolyTime enc encodeBinaryNatList
      (fun p : ℕ × ℕ ↦ [p.1, intToNatCode 1, intToNatCode 0]) :=
    pconsNat (pfst (ea := encodeBinaryNat) (eb := encodeBinaryNat))
      (pconst [intToNatCode 1, intToNatCode 0])
  have hrun := computableInPolyTime_extGcdRun
  have hr0 := pgetD hrun 0
  have hu0 := pgetD hrun 2
  have hv0 := pgetD hrun 4
  have hsgn := pgetD hrun 6
  have hsgn0 : ComputableInPolyTime enc encodeBool
      (fun p : ℕ × ℕ ↦ decide ((extGcdRun p.1 p.2).getD 6 0 = 0)) :=
    (hsgn.prodMk (pconst 0)).comp computableInPolyTime_eq_nat_binary
  have hu0Z := hu0.comp computableInPolyTime_natCast_int
  have hv0Z := hv0.comp computableInPolyTime_natCast_int
  have hα : ComputableInPolyTime enc encodeSignedBinaryInt
      (fun p : ℕ × ℕ ↦ if decide ((extGcdRun p.1 p.2).getD 6 0 = 0) then
        ((extGcdRun p.1 p.2).getD 2 0 : ℤ) else -((extGcdRun p.1 p.2).getD 2 0 : ℤ)) :=
    ComputableInPolyTime.ite hsgn0 hu0Z (hu0Z.comp computableInPolyTime_neg_int)
  have hβ : ComputableInPolyTime enc encodeSignedBinaryInt
      (fun p : ℕ × ℕ ↦ if decide ((extGcdRun p.1 p.2).getD 6 0 = 0) then
        -((extGcdRun p.1 p.2).getD 4 0 : ℤ) else ((extGcdRun p.1 p.2).getD 4 0 : ℤ)) :=
    ComputableInPolyTime.ite hsgn0 (hv0Z.comp computableInPolyTime_neg_int) hv0Z
  have hmain : ComputableInPolyTime enc encodeBinaryNatList
      (fun p : ℕ × ℕ ↦
        [(extGcdRun p.1 p.2).getD 0 0,
          intToNatCode (if decide ((extGcdRun p.1 p.2).getD 6 0 = 0) then
            ((extGcdRun p.1 p.2).getD 2 0 : ℤ) else -((extGcdRun p.1 p.2).getD 2 0 : ℤ)),
          intToNatCode (if decide ((extGcdRun p.1 p.2).getD 6 0 = 0) then
            -((extGcdRun p.1 p.2).getD 4 0 : ℤ) else ((extGcdRun p.1 p.2).getD 4 0 : ℤ))]) :=
    pconsNat hr0 (pconsNat (hα.comp computableInPolyTime_intToNatCode)
      ((hβ.comp computableInPolyTime_intToNatCode).comp computableInPolyTime_singleton_binNatList))
  refine (ComputableInPolyTime.ite ha0 hcaseA0
    (ComputableInPolyTime.ite hb0 hcaseB0 hmain)).of_eq fun ⟨a, b⟩ ↦ ?_
  by_cases ha : a = 0
  · simp [extGcdList, ha]
  · by_cases hb : b = 0
    · simp [extGcdList, ha, hb]
    · simp [extGcdList, ha, hb]

/-- Computing the GCD `(a, b) ↦ extGcdG a b` in binary is computable in polynomial time. -/
theorem computableInPolyTime_extGcdG :
    ComputableInPolyTime (encodeProdList encodeBinaryNat encodeBinaryNat) encodeBinaryNat
      (fun p : ℕ × ℕ ↦ extGcdG p.1 p.2) :=
  pgetD computableInPolyTime_extGcdList 0

/-- Computing the first Bézout coefficient `(a, b) ↦ extGcdCoeffA a b` in signed binary is
computable in polynomial time. -/
theorem computableInPolyTime_extGcdCoeffA :
    ComputableInPolyTime (encodeProdList encodeBinaryNat encodeBinaryNat) encodeSignedBinaryInt
      (fun p : ℕ × ℕ ↦ extGcdCoeffA p.1 p.2) :=
  (pgetD computableInPolyTime_extGcdList 1).comp computableInPolyTime_natCodeToInt

/-- Computing the second Bézout coefficient `(a, b) ↦ extGcdCoeffB a b` in signed binary is
computable in polynomial time. -/
theorem computableInPolyTime_extGcdCoeffB :
    ComputableInPolyTime (encodeProdList encodeBinaryNat encodeBinaryNat) encodeSignedBinaryInt
      (fun p : ℕ × ℕ ↦ extGcdCoeffB p.1 p.2) :=
  (pgetD computableInPolyTime_extGcdList 2).comp computableInPolyTime_natCodeToInt

/-! ### 4. Polynomial-Time Binary Integer Square Root -/

private lemma length_encodeBinaryNat_eq_size (N : ℕ) :
    (encodeBinaryNat N).length = N.size := by
  have hlt : N < 2 ^ (encodeBinaryNat N).length := lt_two_pow_length_encodeBinaryNat N
  have h1 : N.size ≤ (encodeBinaryNat N).length := Nat.size_le.mpr hlt
  have h2 : (encodeBinaryNat N).length ≤ N.size :=
    length_encodeBinaryNat_le_of_lt_two_pow N N.size (Nat.lt_size_self N)
  omega

private def isqrtStep (N : ℕ) (ac : ℕ × ℕ) : ℕ × ℕ :=
  let m := (ac.fst + ac.snd) / 2
  if m * m ≤ N then (m, ac.snd) else (ac.fst, m)

private lemma isqrtStep_bracket (N : ℕ) :
    ∀ k, ((isqrtStep N)^[k] (0, N + 1)).fst < ((isqrtStep N)^[k] (0, N + 1)).snd ∧
      ((isqrtStep N)^[k] (0, N + 1)).snd ≤ N + 1 ∧
      ((isqrtStep N)^[k] (0, N + 1)).fst * ((isqrtStep N)^[k] (0, N + 1)).fst ≤ N ∧
      N < ((isqrtStep N)^[k] (0, N + 1)).snd * ((isqrtStep N)^[k] (0, N + 1)).snd
  | 0 => by
    refine ⟨Nat.zero_lt_succ N, le_rfl, by simp, ?_⟩
    dsimp
    nlinarith
  | k + 1 => by
    rw [Function.iterate_succ_apply']
    obtain ⟨_, hle, hla, hhc⟩ := isqrtStep_bracket N k
    dsimp [isqrtStep]
    set a := ((isqrtStep N)^[k] (0, N + 1)).fst
    set c := ((isqrtStep N)^[k] (0, N + 1)).snd
    set m := (a + c) / 2
    have hma : a ≤ m := by omega
    have hmc : m < c := by omega
    split_ifs with hm
    · exact ⟨hmc, hle, hm, hhc⟩
    · have hne : m ≠ a := by
        intro heq
        apply hm
        rw [heq]
        exact hla
      have hlt' : a < m := lt_of_le_of_ne hma (Ne.symm hne)
      exact ⟨hlt', le_trans (le_of_lt hmc) hle, hla, Nat.lt_of_not_le hm⟩

private lemma isqrtStep_width (N : ℕ) :
    ∀ k, ((isqrtStep N)^[k] (0, N + 1)).snd - ((isqrtStep N)^[k] (0, N + 1)).fst - 1 ≤
      N / 2 ^ k
  | 0 => by simp
  | k + 1 => by
    rw [Function.iterate_succ_apply']
    obtain ⟨_, _, hla, _⟩ := isqrtStep_bracket N k
    have hk := isqrtStep_width N k
    dsimp [isqrtStep]
    set a := ((isqrtStep N)^[k] (0, N + 1)).fst
    set c := ((isqrtStep N)^[k] (0, N + 1)).snd
    set m := (a + c) / 2
    have hpow : N / 2 ^ (k + 1) = (N / 2 ^ k) / 2 := by
      rw [pow_succ, Nat.div_div_eq_div_mul]
    rw [hpow]
    split_ifs with hm
    · have hstep : c - m - 1 = (c - a - 1) / 2 := by omega
      rw [hstep]
      exact Nat.div_le_div_right hk
    · have hne : m ≠ a := by
        intro heq
        apply hm
        rw [heq]
        exact hla
      have hstep : m - a - 1 ≤ (c - a - 1) / 2 := by omega
      exact le_trans hstep (Nat.div_le_div_right hk)

private lemma isqrtIter_eq_natSqrt (N : ℕ) :
    ((isqrtStep N)^[N.size] (0, N + 1)).fst = Nat.sqrt N := by
  obtain ⟨_, _, hla, hhc⟩ := isqrtStep_bracket N N.size
  have hw := isqrtStep_width N N.size
  have hlt2 : N < 2 ^ N.size := Nat.lt_size_self N
  rw [Nat.div_eq_of_lt hlt2] at hw
  have hca : ((isqrtStep N)^[N.size] (0, N + 1)).snd =
      ((isqrtStep N)^[N.size] (0, N + 1)).fst + 1 := by omega
  rw [hca] at hhc
  exact Nat.eq_sqrt.mpr ⟨hla, hhc⟩

private def isqrtListStep (q : (ℕ × ℕ) × List ℕ) : List ℕ :=
  let a := q.2.getD 0 0
  let c := q.2.getD 1 0
  let m := (a + c) / 2
  if m * m ≤ q.1.1 then [m, c] else [a, m]

private lemma iterNatList_isqrt (N k : ℕ) :
    iterNatList isqrtListStep (fun n => [0, n + 1]) N k =
      [((isqrtStep N)^[k] (0, N + 1)).fst, ((isqrtStep N)^[k] (0, N + 1)).snd] := by
  induction k with
  | zero => simp [iterNatList_zero]
  | succ k ih =>
    rw [iterNatList_succ, ih, Function.iterate_succ_apply']
    simp only [isqrtListStep, isqrtStep, List.getD_cons_zero, List.getD_cons_succ]
    split_ifs <;> rfl

private lemma computableInPolyTime_mkPairNatList {α αΓ : Type} {ea : α → List αΓ}
    {f g : α → ℕ}
    (hf : ComputableInPolyTime ea encodeBinaryNat f)
    (hg : ComputableInPolyTime ea encodeBinaryNat g) :
    ComputableInPolyTime ea encodeBinaryNatList (fun x => [f x, g x]) :=
  pconsNat hf (hg.comp computableInPolyTime_singleton_binNatList)

/-- Under the canonical binary encoding `encodeBinaryNat`, the integer floor square root
`Nat.sqrt` is computable in deterministic polynomial time. -/
theorem computableInPolyTime_natSqrt :
    ComputableInPolyTime encodeBinaryNat encodeBinaryNat Nat.sqrt := by
  let encS := encodeProdList (encodeProdList encodeBinaryNat unaryUnit) encodeBinaryNatList
  have hN : ComputableInPolyTime encS encodeBinaryNat (fun q : (ℕ × ℕ) × List ℕ => q.1.1) :=
    pfst.comp pfst
  have ha : ComputableInPolyTime encS encodeBinaryNat (fun q : (ℕ × ℕ) × List ℕ => q.2.getD 0 0) :=
    (psnd.prodMk (pconst 0)).comp computableInPolyTime_getD_binNatList
  have hc : ComputableInPolyTime encS encodeBinaryNat (fun q : (ℕ × ℕ) × List ℕ => q.2.getD 1 0) :=
    (psnd.prodMk (pconst 1)).comp computableInPolyTime_getD_binNatList
  have hm : ComputableInPolyTime encS encodeBinaryNat
      (fun q : (ℕ × ℕ) × List ℕ => (q.2.getD 0 0 + q.2.getD 1 0) / 2) :=
    (((ha.prodMk hc).comp computableInPolyTime_add_nat_binary).prodMk (pconst 2)).comp
      computableInPolyTime_div_nat_binary
  have hcond : ComputableInPolyTime encS encodeBool
      (fun q : (ℕ × ℕ) × List ℕ =>
        decide (((q.2.getD 0 0 + q.2.getD 1 0) / 2) *
          ((q.2.getD 0 0 + q.2.getD 1 0) / 2) ≤ q.1.1)) :=
    (((hm.prodMk hm).comp computableInPolyTime_mul_nat_binary).prodMk hN).comp
      computableInPolyTime_le_nat_binary
  have hstep : ComputableInPolyTime encS encodeBinaryNatList isqrtListStep :=
    (ComputableInPolyTime.ite hcond (computableInPolyTime_mkPairNatList hm hc)
      (computableInPolyTime_mkPairNatList ha hm)).of_eq fun q => by
        dsimp only [isqrtListStep]
        by_cases h : (q.2.getD 0 0 + q.2.getD 1 0) / 2 *
            ((q.2.getD 0 0 + q.2.getD 1 0) / 2) ≤ q.1.1 <;> simp only [h, decide_true,
              decide_false, ↓reduceIte, Bool.false_eq_true]
  have hinit : ComputableInPolyTime encodeBinaryNat encodeBinaryNatList (fun n => [0, n + 1]) :=
    computableInPolyTime_mkPairNatList (pconst 0) computableInPolyTime_succ_nat_binary
  have hbound : ComputableInPolyTime encodeBinaryNat unaryUnit (fun n : ℕ => n.size) :=
    computableInPolyTime_binary_bitLength.of_eq length_encodeBinaryNat_eq_size
  have hiter := computableInPolyTime_iterate_natList hbound hinit hstep
    (Polynomial.C 4 * Polynomial.X + Polynomial.C 8) fun N j _ => by
      rw [iterNatList_isqrt]
      obtain ⟨hlt, hle, _, _⟩ := isqrtStep_bracket N j
      have hmem : ∀ x ∈ [((isqrtStep N)^[j] (0, N + 1)).fst,
          ((isqrtStep N)^[j] (0, N + 1)).snd], x ≤ N + 1 := by
        intro x hx
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl
        · exact le_trans (le_of_lt hlt) hle
        · exact hle
      have hlen := length_encodeBinaryNatList_le_of_forall_le _ (N + 1) hmem
      have hs1 : (encodeBinaryNat (N + 1)).length ≤ (encodeBinaryNat N).length + 1 := by
        rw [length_encodeBinaryNat_eq_size, length_encodeBinaryNat_eq_size]
        exact Nat.size_le.mpr <| by
          have hlt2 : N < 2 ^ N.size := Nat.lt_size_self N
          have hpos : 1 ≤ 2 ^ N.size := Nat.one_le_two_pow
          rw [pow_succ']
          omega
      simp only [List.length_cons, List.length_nil, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_X] at hlen ⊢
      omega
  exact ((hiter.prodMk (pconst 0)).comp computableInPolyTime_getD_binNatList).of_eq fun N => by
    simp only [Function.comp_apply, iterNatList_isqrt, List.getD_cons_zero]
    exact isqrtIter_eq_natSqrt N

end PaperLib.Computability

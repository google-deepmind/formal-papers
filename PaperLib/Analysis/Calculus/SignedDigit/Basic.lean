module

public import Mathlib.Basic.Sign.Defs
public import Mathlib.Data.Stream.Defs
public import Mathlib.Topology.Algebra.InfiniteSum.Real

import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Stream.Init

/-!
# Binary Signed-Digit Representations and Coinductive Real Streams

This module develops binary signed-digit representations over `{-1, 0, 1}`
(`PaperLib.Real.SignedDigit`), the infinite-series evaluation map `PaperLib.Real.evalSignedDigit`
on `Stream' PaperLib.Real.SignedDigit` together with rational and real partial sums, total stream
corecursion `PaperLib.Real.strCoRec` with its coinductive evaluation theorem
`PaperLib.Real.evalSignedDigit_strCoRec`, and the coinductive signed-digit interval
`PaperLib.Real.CoI : Set ℝ` defined as the greatest fixed point of `PaperLib.Real.signedDigitOp`.

## Main definitions

- `PaperLib.Real.SignedDigit`, `PaperLib.Real.SignedDigit.toInt`,
  `PaperLib.Real.SignedDigit.toReal`, `PaperLib.Real.SignedDigit.neg`,
  `PaperLib.Real.SignedDigit.signEquiv`: signed binary digits `{-1, 0, 1}` and their basic
  operations.
- `PaperLib.Real.evalSignedDigitTerm`, `PaperLib.Real.evalSignedDigit`,
  `PaperLib.Real.partialSumSignedDigit`, `PaperLib.Real.ratPartialSumSignedDigit`: infinite
  signed-digit stream evaluation and finite real/rational prefix sums.
- `PaperLib.Real.strCoRec`: total stream corecursion with immediate-tail short-circuiting or
  recursive state transitions.
- `PaperLib.Real.signedDigitOp`, `PaperLib.Real.CoI`: monotone signed-digit operator and the
  coinductive signed-digit interval defined as its greatest fixed point.

## Main results

- `PaperLib.Real.summable_evalSignedDigitTerm`, `PaperLib.Real.evalSignedDigit_cons`,
  `PaperLib.Real.evalSignedDigit_tail`, `PaperLib.Real.abs_evalSignedDigit_le_one`,
  `PaperLib.Real.evalSignedDigit_const`: summability, recurrence, and bounds for stream evaluation.
- `PaperLib.Real.ratCast_ratPartialSumSignedDigit`,
  `PaperLib.Real.evalSignedDigit_eq_partialSum_add`,
  `PaperLib.Real.abs_evalSignedDigit_sub_partialSum_le`: finite prefix sums and dyadic remainder
  bounds.
- `PaperLib.Real.strCoRec_eq`, `PaperLib.Real.head_strCoRec`, `PaperLib.Real.tail_strCoRec`,
  `PaperLib.Real.evalSignedDigit_strCoRec`: stream corecursion unfolding equations and
  bisimulation-style evaluation correctness.
- `PaperLib.Real.coI_elim`, `PaperLib.Real.coI_coind`, `PaperLib.Real.coI_coind_simple`,
  `PaperLib.Real.coI_compat`, `PaperLib.Real.coI_closure_inv`, `PaperLib.Real.mem_coI_iff`,
  `PaperLib.Real.evalSignedDigit_mem_coI`, `PaperLib.Real.mem_coI_iff_exists_evalSignedDigit`:
  coinductive signed-digit characterization of `[-1, 1]` and non-vacuity/separation witnesses.

## References

- U. Berger, *From coinductive proofs to exact real arithmetic: theory and applications*,
  Logical Methods in Computer Science **7** (2011), no. 1, DOI: `10.2168/lmcs-7(1:8)2011`.
- N. L. Carothers, *Real Analysis*, Cambridge University Press, 2000,
  DOI: `10.1017/cbo9780511814228`.
- R. M. Dudley, *Real Analysis and Probability*, Cambridge University Press, 2002,
  DOI: `10.1017/cbo9780511755347`.
* Franziskus Wiesnet, Nils Köpp, *Limits of real numbers in the binary signed digit
  representation*, arXiv:2103.15702 (2021) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.Real

open scoped Stream'

/-! ### Signed binary digits -/

/-- The finite type of balanced binary signed digits `{-1, 0, 1}`. -/
inductive SignedDigit : Type
  /-- The negative digit `-1`. -/
  | negOne
  /-- The neutral digit `0`. -/
  | zero
  /-- The positive digit `1`. -/
  | one
  deriving DecidableEq, Repr

namespace SignedDigit

/-- Default signed digit `0`. -/
instance : Inhabited SignedDigit := ⟨.zero⟩

/-- Finite enumeration of the three signed digits `{-1, 0, 1}`. -/
instance : Fintype SignedDigit where
  elems := ⟨{.negOne, .zero, .one}, by decide⟩
  complete d := by cases d <;> simp

/-- Integer value of a signed digit in `{-1, 0, 1}`. -/
@[expose] def toInt : SignedDigit → ℤ
  | .negOne => -1
  | .zero => 0
  | .one => 1

@[simp]
lemma toInt_negOne : toInt .negOne = -1 := rfl

@[simp]
lemma toInt_zero : toInt .zero = 0 := rfl

@[simp]
lemma toInt_one : toInt .one = 1 := rfl

/-- Every signed digit has integer absolute value at most `1`. -/
theorem abs_toInt_le_one (d : SignedDigit) : |d.toInt| ≤ 1 := by
  cases d <;> decide

/-- `SignedDigit.toInt` is injective. -/
theorem toInt_injective : Function.Injective toInt := by
  intro a b hab
  cases a <;> cases b <;> simp_all

/-- Real value of a signed digit in `{-1, 0, 1}`. -/
@[expose] def toReal : SignedDigit → ℝ := fun d ↦ (d.toInt : ℝ)

/-- Unfolding identity expressing `SignedDigit.toReal` as the integer cast of
`SignedDigit.toInt`. -/
lemma toReal_eq_intCast (d : SignedDigit) : d.toReal = (d.toInt : ℝ) := rfl

@[simp]
lemma toReal_negOne : toReal .negOne = -1 := by
  simp [toReal_eq_intCast]

@[simp]
lemma toReal_zero : toReal .zero = 0 := by
  simp [toReal_eq_intCast]

@[simp]
lemma toReal_one : toReal .one = 1 := by
  simp [toReal_eq_intCast]

@[simp]
lemma abs_toReal_le_one (d : SignedDigit) : |d.toReal| ≤ 1 := by
  cases d <;> simp

/-- `SignedDigit.toReal` is injective. -/
theorem toReal_injective : Function.Injective toReal :=
  fun _ _ h ↦ toInt_injective (Int.cast_injective h)

/-- Negation involution on signed digits. -/
@[expose] def neg : SignedDigit → SignedDigit
  | .negOne => .one
  | .zero => .zero
  | .one => .negOne

@[simp]
lemma neg_negOne : neg .negOne = .one := rfl

@[simp]
lemma neg_zero : neg .zero = .zero := rfl

@[simp]
lemma neg_one : neg .one = .negOne := rfl

@[simp]
lemma neg_neg (d : SignedDigit) : d.neg.neg = d := by
  cases d <;> rfl

@[simp]
lemma toInt_neg (d : SignedDigit) : d.neg.toInt = -d.toInt := by
  cases d <;> rfl

@[simp]
lemma toReal_neg (d : SignedDigit) : d.neg.toReal = -d.toReal := by
  cases d <;> simp

/-- Canonical equivalence between `PaperLib.Real.SignedDigit` and `SignType`. -/
@[expose] def signEquiv : SignedDigit ≃ SignType where
  toFun
    | .negOne => -1
    | .zero => 0
    | .one => 1
  invFun
    | .neg => .negOne
    | .zero => .zero
    | .pos => .one
  left_inv d := by cases d <;> rfl
  right_inv s := by cases s <;> rfl

@[simp]
lemma signEquiv_apply (d : SignedDigit) :
    signEquiv d = match d with | .negOne => -1 | .zero => 0 | .one => 1 :=
  rfl

@[simp]
lemma signEquiv_symm_apply (s : SignType) :
    signEquiv.symm s = match s with | .neg => .negOne | .zero => .zero | .pos => .one :=
  rfl

end SignedDigit

/-! ### Stream evaluation and finite prefix sums -/

section StreamEvaluation

/-- The `n`-th dyadic summand `d_n * 2^{-(n + 1)}` of a signed-digit stream. -/
@[expose] noncomputable def evalSignedDigitTerm (s : Stream' SignedDigit) (n : ℕ) : ℝ :=
  (s.get n).toReal * (2 : ℝ) ^ (-((n : ℤ) + 1))

/-- Definitional expansion of `PaperLib.Real.evalSignedDigitTerm`. -/
lemma evalSignedDigitTerm_def (s : Stream' SignedDigit) (n : ℕ) :
    evalSignedDigitTerm s n = (s.get n).toReal * (2 : ℝ) ^ (-((n : ℤ) + 1)) :=
  rfl

@[simp]
lemma evalSignedDigitTerm_zero (s : Stream' SignedDigit) :
    evalSignedDigitTerm s 0 = (s.head).toReal / 2 := by
  simp [evalSignedDigitTerm, Stream'.head, div_eq_mul_inv]

@[simp]
lemma evalSignedDigitTerm_succ (s : Stream' SignedDigit) (n : ℕ) :
    evalSignedDigitTerm s (n + 1) = evalSignedDigitTerm s.tail n / 2 := by
  simp only [evalSignedDigitTerm, Stream'.get_tail]
  have hpow : (2 : ℝ) ^ (-(((n + 1 : ℕ) : ℤ) + 1)) = (2 : ℝ) ^ (-((n : ℤ) + 1)) / 2 := by
    rw [Nat.cast_add, Nat.cast_one, neg_add, neg_add, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    norm_num [div_eq_mul_inv]
  rw [hpow, mul_div_assoc]

/-- Termwise absolute-value majorization of `PaperLib.Real.evalSignedDigitTerm` by
`(1 / 2) / 2 ^ n`. -/
theorem abs_evalSignedDigitTerm_le (s : Stream' SignedDigit) (n : ℕ) :
    |evalSignedDigitTerm s n| ≤ (1 : ℝ) / 2 / 2 ^ n := by
  have hpos : (0 : ℝ) ≤ (2 : ℝ) ^ (-((n : ℤ) + 1)) := zpow_nonneg (by norm_num) _
  have hpow : (2 : ℝ) ^ (-((n : ℤ) + 1)) = (1 : ℝ) / 2 / 2 ^ n := by
    rw [neg_add, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_neg, zpow_natCast, zpow_neg,
      zpow_one, div_eq_mul_inv, div_eq_mul_inv, one_mul, mul_comm]
  rw [evalSignedDigitTerm_def, abs_mul, abs_of_nonneg hpos, hpow]
  exact mul_le_of_le_one_left (by positivity) (SignedDigit.abs_toReal_le_one _)

/-- Every signed-digit stream has a summable series of dyadic terms. -/
theorem summable_evalSignedDigitTerm (s : Stream' SignedDigit) :
    Summable (evalSignedDigitTerm s) := by
  refine Summable.of_norm_bounded (summable_geometric_two' 1) fun n ↦ ?_
  rw [_root_.Real.norm_eq_abs]
  exact abs_evalSignedDigitTerm_le s n

/-- Real number denoted by a binary signed-digit stream `s`, defined as
`∑' n, (s.get n).toReal * 2^{-(n + 1)}`. -/
@[expose] noncomputable def evalSignedDigit (s : Stream' SignedDigit) : ℝ :=
  ∑' n : ℕ, evalSignedDigitTerm s n

/-- Definitional expansion of `PaperLib.Real.evalSignedDigit`. -/
lemma evalSignedDigit_def (s : Stream' SignedDigit) :
    evalSignedDigit s = ∑' n : ℕ, evalSignedDigitTerm s n :=
  rfl

/-- Head-tail recurrence for `PaperLib.Real.evalSignedDigit`. -/
theorem evalSignedDigit_tail (s : Stream' SignedDigit) :
    evalSignedDigit s = ((s.head).toReal + evalSignedDigit s.tail) / 2 := by
  rw [evalSignedDigit_def, (summable_evalSignedDigitTerm s).tsum_eq_zero_add,
    evalSignedDigitTerm_zero]
  have htail : (∑' n : ℕ, evalSignedDigitTerm s (n + 1)) = evalSignedDigit s.tail / 2 := by
    simp_rw [evalSignedDigitTerm_succ, div_eq_mul_inv,
      (summable_evalSignedDigitTerm s.tail).tsum_mul_right, evalSignedDigit_def]
  rw [htail, add_div]

/-- Cons equation for `PaperLib.Real.evalSignedDigit`: prepending `d` computes
`(d.toReal + eval s) / 2`. -/
@[simp]
lemma evalSignedDigit_cons (d : SignedDigit) (s : Stream' SignedDigit) :
    evalSignedDigit (d :: s) = (d.toReal + evalSignedDigit s) / 2 := by
  simpa using evalSignedDigit_tail (d :: s)

/-- Every signed-digit stream evaluates to a real number in `[-1, 1]`. -/
theorem abs_evalSignedDigit_le_one (s : Stream' SignedDigit) : |evalSignedDigit s| ≤ 1 := by
  rw [evalSignedDigit_def, ← _root_.Real.norm_eq_abs]
  refine tsum_of_norm_bounded (hasSum_geometric_two' 1) fun n ↦ ?_
  rw [_root_.Real.norm_eq_abs]
  exact abs_evalSignedDigitTerm_le s n

/-- A constant signed-digit stream evaluates to the real value of its repeated digit. -/
@[simp]
lemma evalSignedDigit_const (d : SignedDigit) :
    evalSignedDigit (Stream'.const d) = d.toReal := by
  have h := evalSignedDigit_tail (Stream'.const d)
  simp only [Stream'.head, Stream'.get_const, Stream'.tail_const] at h
  linarith

/-- Negating every digit in a stream negates its real value. -/
@[simp]
lemma evalSignedDigit_map_neg (s : Stream' SignedDigit) :
    evalSignedDigit (s.map SignedDigit.neg) = -evalSignedDigit s := by
  simp only [evalSignedDigit_def, evalSignedDigitTerm_def, Stream'.get_map,
    SignedDigit.toReal_neg, neg_mul]
  exact tsum_neg

/-- The `n`-th real partial sum of a signed-digit stream `s`. -/
@[expose] noncomputable def partialSumSignedDigit (s : Stream' SignedDigit) (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range n, evalSignedDigitTerm s i

/-- Definitional expansion of `PaperLib.Real.partialSumSignedDigit`. -/
lemma partialSumSignedDigit_def (s : Stream' SignedDigit) (n : ℕ) :
    partialSumSignedDigit s n = ∑ i ∈ Finset.range n, evalSignedDigitTerm s i :=
  rfl

@[simp]
lemma partialSumSignedDigit_zero (s : Stream' SignedDigit) :
    partialSumSignedDigit s 0 = 0 := by
  simp [partialSumSignedDigit]

@[simp]
lemma partialSumSignedDigit_succ (s : Stream' SignedDigit) (n : ℕ) :
    partialSumSignedDigit s (n + 1) = partialSumSignedDigit s n + evalSignedDigitTerm s n := by
  simp [partialSumSignedDigit, Finset.sum_range_succ]

/-- The `n`-th exact rational partial sum of a signed-digit stream `s`. -/
@[expose] def ratPartialSumSignedDigit (s : Stream' SignedDigit) (n : ℕ) : ℚ :=
  ∑ i ∈ Finset.range n, ((s.get i).toInt : ℚ) * (2 : ℚ) ^ (-((i : ℤ) + 1))

/-- Definitional expansion of `PaperLib.Real.ratPartialSumSignedDigit`. -/
lemma ratPartialSumSignedDigit_def (s : Stream' SignedDigit) (n : ℕ) :
    ratPartialSumSignedDigit s n =
      ∑ i ∈ Finset.range n, ((s.get i).toInt : ℚ) * (2 : ℚ) ^ (-((i : ℤ) + 1)) :=
  rfl

@[simp]
lemma ratPartialSumSignedDigit_zero (s : Stream' SignedDigit) :
    ratPartialSumSignedDigit s 0 = 0 := by
  simp [ratPartialSumSignedDigit]

@[simp]
lemma ratPartialSumSignedDigit_succ (s : Stream' SignedDigit) (n : ℕ) :
    ratPartialSumSignedDigit s (n + 1) =
      ratPartialSumSignedDigit s n + ((s.get n).toInt : ℚ) * (2 : ℚ) ^ (-((n : ℤ) + 1)) := by
  simp [ratPartialSumSignedDigit, Finset.sum_range_succ]

/-- Casting `PaperLib.Real.ratPartialSumSignedDigit s n` to `ℝ` recovers
`PaperLib.Real.partialSumSignedDigit s n`. -/
@[simp, norm_cast]
lemma ratCast_ratPartialSumSignedDigit (s : Stream' SignedDigit) (n : ℕ) :
    (ratPartialSumSignedDigit s n : ℝ) = partialSumSignedDigit s n := by
  simp only [ratPartialSumSignedDigit_def, partialSumSignedDigit_def, evalSignedDigitTerm_def,
    SignedDigit.toReal_eq_intCast]
  push_cast
  rfl

/-- Decomposition of `PaperLib.Real.evalSignedDigit s` into its `n`-th partial sum and scaled tail
evaluation `2^{-n} * PaperLib.Real.evalSignedDigit (s.drop n)`. -/
theorem evalSignedDigit_eq_partialSum_add (s : Stream' SignedDigit) (n : ℕ) :
    evalSignedDigit s =
      partialSumSignedDigit s n + (2 : ℝ) ^ (-(n : ℤ)) * evalSignedDigit (s.drop n) := by
  rw [evalSignedDigit_def, ← (summable_evalSignedDigitTerm s).sum_add_tsum_nat_add n,
    partialSumSignedDigit_def, evalSignedDigit_def,
    ← (summable_evalSignedDigitTerm (s.drop n)).tsum_mul_left ((2 : ℝ) ^ (-(n : ℤ)))]
  congr 1
  refine tsum_congr fun k ↦ ?_
  simp only [evalSignedDigitTerm_def, Stream'.get_drop]
  rw [Nat.add_comm n k, ← mul_assoc, mul_comm ((2 : ℝ) ^ (-(n : ℤ))), mul_assoc,
    ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
  congr 2
  push_cast
  ring

/-- Error bound `|evalSignedDigit s - partialSumSignedDigit s n| ≤ 2^{-n}` for the `n`-th
prefix sum of a signed-digit stream. -/
theorem abs_evalSignedDigit_sub_partialSum_le (s : Stream' SignedDigit) (n : ℕ) :
    |evalSignedDigit s - partialSumSignedDigit s n| ≤ (2 : ℝ) ^ (-(n : ℤ)) := by
  have hpow : (0 : ℝ) ≤ (2 : ℝ) ^ (-(n : ℤ)) := zpow_nonneg (by norm_num) _
  rw [evalSignedDigit_eq_partialSum_add s n, add_sub_cancel_left, abs_mul,
    abs_of_nonneg hpow]
  exact mul_le_of_le_one_right hpow (abs_evalSignedDigit_le_one (s.drop n))

/-- The real partial sums of a signed-digit stream converge to
`PaperLib.Real.evalSignedDigit s`. -/
theorem tendsto_partialSumSignedDigit (s : Stream' SignedDigit) :
    Filter.Tendsto (partialSumSignedDigit s) Filter.atTop (nhds (evalSignedDigit s)) := by
  have hfun : partialSumSignedDigit s = fun n ↦ ∑ i ∈ Finset.range n, evalSignedDigitTerm s i :=
    rfl
  rw [hfun, evalSignedDigit_def]
  exact (summable_evalSignedDigitTerm s).hasSum.tendsto_sum_nat

end StreamEvaluation

/-! ### Total stream corecursion -/

section StreamCorecursion

/-- Index-wise helper computing the `n`-th digit produced by `PaperLib.Real.strCoRec`. -/
private def strCoRecAt {α : Type*} :
    ℕ → α → (α → SignedDigit × (Stream' SignedDigit ⊕ α)) → SignedDigit
  | 0, a, h => (h a).1
  | n + 1, a, h =>
    match (h a).2 with
    | .inl u => u.get n
    | .inr a' => strCoRecAt n a' h

/-- Total stream corecursion with immediate-tail short-circuiting (`Sum.inl`) or recursive
state transition (`Sum.inr`). -/
def strCoRec {α : Type*} (a : α) (h : α → SignedDigit × (Stream' SignedDigit ⊕ α)) :
    Stream' SignedDigit :=
  fun n ↦ strCoRecAt n a h

/-- Head digit produced by `PaperLib.Real.strCoRec`. -/
@[simp]
lemma head_strCoRec {α : Type*} (a : α) (h : α → SignedDigit × (Stream' SignedDigit ⊕ α)) :
    (strCoRec a h).head = (h a).1 := by
  rfl

private lemma strCoRecAt_succ {α : Type*} (n : ℕ) (a : α)
    (h : α → SignedDigit × (Stream' SignedDigit ⊕ α)) :
    strCoRecAt (n + 1) a h =
      match (h a).2 with
      | .inl u => u.get n
      | .inr a' => strCoRecAt n a' h :=
  rfl

/-- Tail stream produced by `PaperLib.Real.strCoRec`. -/
@[simp]
lemma tail_strCoRec {α : Type*} (a : α) (h : α → SignedDigit × (Stream' SignedDigit ⊕ α)) :
    (strCoRec a h).tail =
      match (h a).2 with
      | .inl u => u
      | .inr a' => strCoRec a' h := by
  ext n
  rw [Stream'.get_tail]
  change strCoRecAt (n + 1) a h = _
  rw [strCoRecAt_succ]
  cases hres : (h a).2 with
  | inl u => rfl
  | inr a' => rfl

/-- One-step unfolding equation for `PaperLib.Real.strCoRec`. -/
theorem strCoRec_eq {α : Type*} (a : α) (h : α → SignedDigit × (Stream' SignedDigit ⊕ α)) :
    strCoRec a h =
      (h a).1 ::
        match (h a).2 with
        | .inl u => u
        | .inr a' => strCoRec a' h := by
  rw [← Stream'.eta (strCoRec a h), head_strCoRec, tail_strCoRec]

/-- Coinductive evaluation correctness for `PaperLib.Real.strCoRec`: if a uniformly bounded
relation `R : α → ℝ → Prop` is preserved by the coalgebra `h`, then `R a x` implies
`PaperLib.Real.evalSignedDigit (PaperLib.Real.strCoRec a h) = x`. -/
theorem evalSignedDigit_strCoRec {α : Type*}
    {h : α → SignedDigit × (Stream' SignedDigit ⊕ α)}
    (R : α → ℝ → Prop)
    (hbdd : ∃ B : ℝ, ∀ a x, R a x → |x| ≤ B)
    (hR : ∀ a x, R a x →
      let res := h a
      match res.2 with
      | .inl u => x = (res.1.toReal + evalSignedDigit u) / 2
      | .inr a' => ∃ x', R a' x' ∧ x = (res.1.toReal + x') / 2)
    {a : α} {x : ℝ} (ha : R a x) :
    evalSignedDigit (strCoRec a h) = x := by
  obtain ⟨B, hB⟩ := hbdd
  set M : ℝ := max B 0
  have hM0 : 0 ≤ M := le_max_right B 0
  have hM : ∀ a' x', R a' x' → |x'| ≤ M := fun a' x' hax' ↦ (hB a' x' hax').trans (le_max_left B 0)
  have hbound : ∀ n : ℕ, ∀ a' x', R a' x' →
      |evalSignedDigit (strCoRec a' h) - x'| ≤ (1 + M) * (2 : ℝ) ^ (-(n : ℤ)) := by
    intro n
    induction n with
    | zero =>
      intro a' x' hax'
      have hsub : |evalSignedDigit (strCoRec a' h) - x'| ≤
          |evalSignedDigit (strCoRec a' h)| + |x'| := by
        simpa [sub_eq_add_neg] using abs_add_le (evalSignedDigit (strCoRec a' h)) (-x')
      have h1 : |evalSignedDigit (strCoRec a' h)| ≤ 1 := abs_evalSignedDigit_le_one _
      have h2 : |x'| ≤ M := hM a' x' hax'
      simpa using hsub.trans (add_le_add h1 h2)
    | succ n ih =>
      intro a' x' hax'
      have hstep := hR a' x' hax'
      have heval : evalSignedDigit (strCoRec a' h) =
          ((h a').1.toReal + evalSignedDigit (strCoRec a' h).tail) / 2 := by
        simpa [head_strCoRec] using evalSignedDigit_tail (strCoRec a' h)
      rw [tail_strCoRec] at heval
      cases hnext : (h a').2 with
      | inl u =>
        simp only [hnext] at hstep heval
        rw [heval, hstep, sub_self, abs_zero]
        exact mul_nonneg (by linarith) (zpow_nonneg (by norm_num) _)
      | inr a'' =>
        simp only [hnext] at hstep heval
        obtain ⟨x'', hx'', hxeq⟩ := hstep
        have hdiff : evalSignedDigit (strCoRec a' h) - x' =
            (evalSignedDigit (strCoRec a'' h) - x'') / 2 := by
          rw [heval, hxeq]
          ring
        rw [hdiff, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        have hrec := ih a'' x'' hx''
        have hpow : (2 : ℝ) ^ (-((n + 1 : ℕ) : ℤ)) = (2 : ℝ) ^ (-(n : ℤ)) / 2 := by
          rw [Nat.cast_add, Nat.cast_one, neg_add, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0),
            zpow_neg, zpow_natCast, div_eq_mul_inv]
          norm_num
        rw [hpow, ← mul_div_assoc]
        exact div_le_div_of_nonneg_right hrec (by norm_num)
  have htend : Filter.Tendsto (fun n : ℕ ↦ (1 + M) * (2 : ℝ) ^ (-(n : ℤ)))
      Filter.atTop (nhds 0) := by
    have hpow : (fun n : ℕ ↦ (1 + M) * (2 : ℝ) ^ (-(n : ℤ))) =
        fun n : ℕ ↦ (1 + M) * ((1 : ℝ) / 2) ^ n := by
      ext n
      rw [zpow_neg, zpow_natCast, one_div, inv_pow]
    rw [hpow, ← mul_zero (1 + M)]
    exact tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
  have hle0 : |evalSignedDigit (strCoRec a h) - x| ≤ 0 :=
    le_of_tendsto_of_tendsto' tendsto_const_nhds htend fun n ↦ hbound n a x ha
  exact sub_eq_zero.mp (abs_nonpos_iff.mp hle0)

/-- Specialization of `PaperLib.Real.evalSignedDigit_strCoRec` when the invariant `R` explicitly
forces `|x| ≤ 1`. -/
theorem evalSignedDigit_strCoRec_of_abs_le_one {α : Type*}
    {h : α → SignedDigit × (Stream' SignedDigit ⊕ α)}
    (R : α → ℝ → Prop)
    (hbdd : ∀ a x, R a x → |x| ≤ 1)
    (hR : ∀ a x, R a x →
      let res := h a
      match res.2 with
      | .inl u => x = (res.1.toReal + evalSignedDigit u) / 2
      | .inr a' => ∃ x', R a' x' ∧ x = (res.1.toReal + x') / 2)
    {a : α} {x : ℝ} (ha : R a x) :
    evalSignedDigit (strCoRec a h) = x :=
  evalSignedDigit_strCoRec R ⟨1, hbdd⟩ hR ha

/-- Sharpness witness for `PaperLib.Real.evalSignedDigit_strCoRec`: dropping the boundedness
hypothesis makes the coinductive evaluation statement false. -/
theorem exists_strCoRec_invariant_ne_of_unbounded :
    ∃ (h : Unit → SignedDigit × (Stream' SignedDigit ⊕ Unit)) (R : Unit → ℝ → Prop),
      (∀ a x, R a x →
        let res := h a
        match res.2 with
        | .inl u => x = (res.1.toReal + evalSignedDigit u) / 2
        | .inr a' => ∃ x', R a' x' ∧ x = (res.1.toReal + x') / 2) ∧
      R () 1 ∧ evalSignedDigit (strCoRec () h) ≠ 1 := by
  refine ⟨fun _ ↦ (.zero, .inr ()), fun _ _ ↦ True, fun _ x _ ↦ ⟨2 * x, trivial, ?_⟩,
    trivial, ?_⟩
  · simp
  · have hconst : strCoRec () (fun _ ↦ (.zero, .inr ())) = Stream'.const .zero := by
      ext n
      simp only [Stream'.get_const]
      induction n with
      | zero => rfl
      | succ _ ih => exact ih
    rw [hconst, evalSignedDigit_const, SignedDigit.toReal_zero]
    norm_num

end StreamCorecursion

/-! ### Coinductive signed-digit interval `CoI` -/

section CoinductiveInterval

/-- Monotone operator on `Set ℝ` generating the coinductive signed-digit interval `[-1, 1]`. -/
@[expose] def signedDigitOp : Set ℝ →o Set ℝ where
  toFun X := {x : ℝ | ∃ d : SignedDigit, ∃ x' ∈ X, |x'| ≤ 1 ∧ x = (d.toReal + x') / 2}
  monotone' _ _ hXY _ := fun ⟨d, x', hx', habs, hx⟩ ↦ ⟨d, x', hXY hx', habs, hx⟩

/-- Definitional expansion of `PaperLib.Real.signedDigitOp`. -/
lemma signedDigitOp_def (X : Set ℝ) :
    signedDigitOp X = {x : ℝ | ∃ d : SignedDigit, ∃ x' ∈ X, |x'| ≤ 1 ∧ x = (d.toReal + x') / 2} :=
  rfl

@[grind =]
lemma mem_signedDigitOp_iff {X : Set ℝ} {x : ℝ} :
    x ∈ signedDigitOp X ↔
      ∃ d : SignedDigit, ∃ x' ∈ X, |x'| ≤ 1 ∧ x = (d.toReal + x') / 2 :=
  Iff.rfl

/-- The coinductive signed-digit interval, defined as the greatest fixed point of
`PaperLib.Real.signedDigitOp`. -/
@[expose] def CoI : Set ℝ := OrderHom.gfp signedDigitOp

/-- Definitional expansion of `PaperLib.Real.CoI`. -/
lemma coI_def : CoI = OrderHom.gfp signedDigitOp := rfl

/-- `PaperLib.Real.CoI` is a fixed point of `PaperLib.Real.signedDigitOp`. -/
theorem signedDigitOp_coI : signedDigitOp CoI = CoI :=
  OrderHom.map_gfp signedDigitOp

/-- Elimination principle for `PaperLib.Real.CoI`: every element of `CoI` decomposes as
`(d + x') / 2` for some signed digit `d` and some `x' ∈ CoI` with `|x'| ≤ 1`. -/
theorem coI_elim {x : ℝ} (hx : x ∈ CoI) :
    ∃ d : SignedDigit, ∃ x' ∈ CoI, |x'| ≤ 1 ∧ x = (d.toReal + x') / 2 := by
  rwa [coI_def, ← OrderHom.map_gfp signedDigitOp] at hx

/-- Enhanced (up-to `CoI ∪ -`) coinduction principle for `PaperLib.Real.CoI`. -/
theorem coI_coind {X : Set ℝ} (hX : X ⊆ signedDigitOp (CoI ∪ X)) : X ⊆ CoI := by
  have hstep : CoI ∪ X ⊆ signedDigitOp (CoI ∪ X) := by
    refine Set.union_subset ?_ hX
    calc
      CoI = signedDigitOp CoI := signedDigitOp_coI.symm
      _ ⊆ signedDigitOp (CoI ∪ X) := signedDigitOp.mono Set.subset_union_left
  exact Set.subset_union_right.trans (OrderHom.le_gfp signedDigitOp hstep)

/-- Simple coinduction principle for `PaperLib.Real.CoI`. -/
theorem coI_coind_simple {X : Set ℝ} (hX : X ⊆ signedDigitOp X) : X ⊆ CoI :=
  OrderHom.le_gfp signedDigitOp hX

/-- Compatibility of `PaperLib.Real.CoI` membership with equality in `ℝ`. -/
theorem coI_compat {x y : ℝ} (hx : x ∈ CoI) (hxy : x = y) : y ∈ CoI :=
  hxy ▸ hx

/-- Every member of `PaperLib.Real.CoI` satisfies `|x| ≤ 1`. -/
theorem abs_le_one_of_mem_coI {x : ℝ} (hx : x ∈ CoI) : |x| ≤ 1 := by
  obtain ⟨d, x', _, hx', rfl⟩ := coI_elim hx
  have hd : |d.toReal| ≤ 1 := SignedDigit.abs_toReal_le_one d
  have hsum : |d.toReal + x'| ≤ 2 := by
    calc
      |d.toReal + x'| ≤ |d.toReal| + |x'| := abs_add_le d.toReal x'
      _ ≤ 1 + 1 := add_le_add hd hx'
      _ = 2 := by norm_num
  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  linarith

/-- Backward closure of `PaperLib.Real.CoI` under signed-digit affine shifts
`x ↦ (d + x) / 2`. -/
theorem coI_closure_inv {x : ℝ} (hx : x ∈ CoI) (d : SignedDigit) :
    (d.toReal + x) / 2 ∈ CoI := by
  rw [coI_def, ← OrderHom.map_gfp signedDigitOp]
  exact ⟨d, x, hx, abs_le_one_of_mem_coI hx, rfl⟩

/-- Every real number `x` with `|x| ≤ 1` belongs to `PaperLib.Real.CoI`. -/
theorem mem_coI_of_abs_le_one {x : ℝ} (hx : |x| ≤ 1) : x ∈ CoI := by
  have hsub : {y : ℝ | |y| ≤ 1} ⊆ signedDigitOp {y : ℝ | |y| ≤ 1} := by
    intro y hy
    rw [Set.mem_ofPred_eq] at hy
    obtain ⟨hy1, hy2⟩ := abs_le.mp hy
    rcases lt_or_ge y 0 with hlt | hge
    · have hy' : |2 * y + 1| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
      refine ⟨.negOne, 2 * y + 1, Set.mem_ofPred_eq.mpr hy', hy', ?_⟩
      simp only [SignedDigit.toReal_negOne]
      ring
    · have hy' : |2 * y - 1| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
      refine ⟨.one, 2 * y - 1, Set.mem_ofPred_eq.mpr hy', hy', ?_⟩
      simp only [SignedDigit.toReal_one]
      ring
  exact coI_coind_simple hsub hx

/-- Membership in `PaperLib.Real.CoI` characterizes the closed interval `[-1, 1]`. -/
@[simp, grind =]
theorem mem_coI_iff {x : ℝ} : x ∈ CoI ↔ |x| ≤ 1 :=
  ⟨abs_le_one_of_mem_coI, mem_coI_of_abs_le_one⟩

/-- Every signed-digit stream evaluates into `PaperLib.Real.CoI`. -/
theorem evalSignedDigit_mem_coI (s : Stream' SignedDigit) : evalSignedDigit s ∈ CoI :=
  mem_coI_of_abs_le_one (abs_evalSignedDigit_le_one s)

/-- Exact characterization of `PaperLib.Real.CoI` as the image of
`Stream' PaperLib.Real.SignedDigit` under `PaperLib.Real.evalSignedDigit`. -/
theorem mem_coI_iff_exists_evalSignedDigit {x : ℝ} :
    x ∈ CoI ↔ ∃ s : Stream' SignedDigit, evalSignedDigit s = x := by
  refine ⟨fun hx ↦ ?_, fun ⟨s, hs⟩ ↦ hs ▸ evalSignedDigit_mem_coI s⟩
  classical
  let step : {y : ℝ // y ∈ CoI} → SignedDigit × (Stream' SignedDigit ⊕ {y : ℝ // y ∈ CoI}) :=
    fun y ↦
      if hy : y.val < 0 then
        (.negOne, .inr ⟨2 * y.val + 1, mem_coI_of_abs_le_one (by
          obtain ⟨hy1, _⟩ := abs_le.mp (abs_le_one_of_mem_coI y.property)
          exact abs_le.mpr ⟨by linarith, by linarith⟩)⟩)
      else
        (.one, .inr ⟨2 * y.val - 1, mem_coI_of_abs_le_one (by
          obtain ⟨_, hy2⟩ := abs_le.mp (abs_le_one_of_mem_coI y.property)
          exact abs_le.mpr ⟨by linarith, by linarith⟩)⟩)
  refine ⟨strCoRec ⟨x, hx⟩ step, evalSignedDigit_strCoRec (fun y r ↦ r = y.val)
    ⟨1, fun y r hr ↦ hr ▸ abs_le_one_of_mem_coI y.property⟩ ?_ rfl⟩
  intro y r hr
  dsimp only [step]
  split_ifs with hy
  · refine ⟨2 * y.val + 1, rfl, ?_⟩
    simp only [SignedDigit.toReal_negOne]
    linarith
  · refine ⟨2 * y.val - 1, rfl, ?_⟩
    simp only [SignedDigit.toReal_one]
    linarith

/-- Non-vacuity witness: `0 ∈ PaperLib.Real.CoI`. -/
theorem zero_mem_coI : (0 : ℝ) ∈ CoI :=
  mem_coI_of_abs_le_one (by norm_num)

/-- Non-vacuity witness: `1 ∈ PaperLib.Real.CoI`. -/
theorem one_mem_coI : (1 : ℝ) ∈ CoI :=
  mem_coI_of_abs_le_one (by norm_num)

/-- Non-vacuity witness: `-1 ∈ PaperLib.Real.CoI`. -/
theorem neg_one_mem_coI : (-1 : ℝ) ∈ CoI :=
  mem_coI_of_abs_le_one (by norm_num)

/-- Non-vacuity witness: `1 / 2 ∈ PaperLib.Real.CoI`. -/
theorem half_mem_coI : (1 / 2 : ℝ) ∈ CoI :=
  mem_coI_of_abs_le_one (by norm_num)

/-- Separation witness: `2 ∉ PaperLib.Real.CoI`. -/
theorem two_notMem_coI : (2 : ℝ) ∉ CoI := by
  rw [mem_coI_iff]
  norm_num

end CoinductiveInterval

end PaperLib.Real

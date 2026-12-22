module

public import PaperLib.Computability.Complexity.BinaryArith.PolyTime
public import PaperLib.Computability.Complexity.SignedArithmetic
public import PaperLib.Optimization.IntegerProgramming.KernelProximity

import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Polynomial-Time Base-`(k + 1)` Determinant Evaluation

Develops positional base-`b` tuple encoding and digit extraction (`Optimization.tupleDigit`,
`Optimization.tupleCode`), an explicit Leibniz expansion
`Optimization.sum_range_detTermOfCode_eq_det` of `r × r` integer determinants over `(k + 1) ^ k`
base-`(k + 1)` permutation codes (`r ≤ k`), polynomial-time computability of digit extraction
(`Optimization.computableInPolyTime_tupleDigit`), and uniform polynomial-time computability of
`r × r` integer determinants (`Optimization.computableInPolyTime_matrixDet`) whenever
`(k + 1) ^ k` is unary-polynomial-time computable, all under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- **Base-`b` tuple encoding and digit extraction**: `Optimization.tupleDigit`,
  `Optimization.tupleDigit_def`, `Optimization.tupleDigit_zero_pos`,
  `Optimization.tupleDigit_zero_code`, `Optimization.tupleDigit_lt`,
  `Optimization.tupleDigit_eq_zero_of_lt_pow`, `Optimization.tupleCode`,
  `Optimization.tupleCode_def`, `Optimization.tupleCode_zero`, `Optimization.tupleCode_lt_pow`,
  `Optimization.tupleDigit_tupleCode`, `Optimization.tupleCode_tupleDigit`.
- **Leibniz determinant sum over base-`(k + 1)` codes**: `Optimization.isInjTupleCode`,
  `Optimization.isInjTupleCode_def`, `Optimization.isInjTupleCode_zero_zero`,
  `Optimization.tupleCodeInvCount`, `Optimization.tupleCodeInvCount_def`,
  `Optimization.tupleCodeInvCount_zero`, `Optimization.detTermOfCode`,
  `Optimization.detTermOfCode_def`, `Optimization.detTermOfCode_zero_dim`,
  `Optimization.sum_range_detTermOfCode_eq_det`.
- **Polynomial-time evaluation**: `Optimization.computableInPolyTime_tupleDigit`,
  `Optimization.computableInPolyTime_matrixDet`.
- **Non-vacuity witness**: `Optimization.exists_det_eval_witness`.

## References

* Riley Brown, Istvan Miklos, *Fixed-Parameter Tractability of $t$-Uniform Hypergraphicality*,
  arXiv:2606.08523 (2026) (source licensed under CC BY 4.0).
-/

public section

namespace Optimization

open Computability

/-! ### Section 1: Base-`b` Tuple Encoding and Digit Extraction -/

/-- Base-`b` digit at position `p` of natural-number code `code`, namely `(code / b ^ p) % b`. -/
def tupleDigit (b code p : ℕ) : ℕ := (code / b ^ p) % b

/-- Definitional equality for `Optimization.tupleDigit`. -/
theorem tupleDigit_def (b code p : ℕ) : tupleDigit b code p = (code / b ^ p) % b := by rfl

/-- At position `0`, `tupleDigit b code 0 = code % b`. -/
@[simp, grind =]
theorem tupleDigit_zero_pos (b code : ℕ) : tupleDigit b code 0 = code % b := by
  simp [tupleDigit_def]

/-- Every base-`b` digit of `0` vanishes. -/
@[simp, grind =]
theorem tupleDigit_zero_code (b p : ℕ) : tupleDigit b 0 p = 0 := by
  simp [tupleDigit_def]

/-- Every base-`b` digit extracted with `0 < b` satisfies `tupleDigit b code p < b`. -/
theorem tupleDigit_lt {b : ℕ} (hb : 0 < b) (code p : ℕ) : tupleDigit b code p < b :=
  Nat.mod_lt _ hb

/-- If `code < b ^ m` and `m ≤ p`, then the base-`b` digit at position `p` is `0`. -/
theorem tupleDigit_eq_zero_of_lt_pow {b code m p : ℕ} (hcode : code < b ^ m) (hp : m ≤ p) :
    tupleDigit b code p = 0 := by
  rw [tupleDigit_def]
  rcases eq_or_ne b 0 with rfl | hb
  · rcases eq_or_ne m 0 with rfl | hm
    · simp only [pow_zero] at hcode
      obtain rfl : code = 0 := by omega
      simp
    · rw [zero_pow hm] at hcode
      omega
  · have hpow : b ^ m ≤ b ^ p := Nat.pow_le_pow_right (Nat.pos_of_ne_zero hb) hp
    rw [Nat.div_eq_of_lt (hcode.trans_le hpow), Nat.zero_mod]

/-- Base-`b` positional encoding `∑ p : Fin m, f p * b ^ p.1` of a length-`m` tuple. -/
def tupleCode {m : ℕ} (b : ℕ) (f : Fin m → ℕ) : ℕ := ∑ p : Fin m, f p * b ^ p.val

/-- Definitional equality for `Optimization.tupleCode`. -/
theorem tupleCode_def {m : ℕ} (b : ℕ) (f : Fin m → ℕ) :
    tupleCode b f = ∑ p : Fin m, f p * b ^ p.val := by rfl

/-- The base-`b` positional code of an empty tuple `Fin 0 → ℕ` is `0`. -/
@[simp, grind =]
theorem tupleCode_zero (b : ℕ) (f : Fin 0 → ℕ) : tupleCode b f = 0 := by
  simp [tupleCode_def]

private lemma tupleCode_succ {m : ℕ} (b : ℕ) (f : Fin (m + 1) → ℕ) :
    tupleCode b f = f 0 + b * tupleCode b (fun p : Fin m ↦ f p.succ) := by
  simp only [tupleCode_def, Fin.sum_univ_succ, Fin.val_zero, pow_zero, mul_one,
    Fin.val_succ, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [pow_succ']
  ring

/-- If every entry of `f : Fin m → ℕ` is strictly less than `b`, then `tupleCode b f < b ^ m`. -/
theorem tupleCode_lt_pow {m b : ℕ} (hb : 0 < b) (f : Fin m → ℕ) (hf : ∀ p, f p < b) :
    tupleCode b f < b ^ m := by
  induction m with
  | zero =>
    rw [tupleCode_def]
    simp only [Finset.univ_eq_empty, Finset.sum_empty]
    exact Nat.pow_pos hb
  | succ m ih =>
    rw [tupleCode_succ, pow_succ']
    have hrest : tupleCode b (fun p : Fin m ↦ f p.succ) < b ^ m := ih _ fun p ↦ hf p.succ
    have h0 : f 0 < b := hf 0
    have h1 : tupleCode b (fun p : Fin m ↦ f p.succ) + 1 ≤ b ^ m := hrest
    have h2 : b * (tupleCode b (fun p : Fin m ↦ f p.succ) + 1) ≤ b * b ^ m :=
      Nat.mul_le_mul_left b h1
    rw [Nat.mul_add, Nat.mul_one] at h2
    omega

/-- Extracting the `p`-th base-`b` digit from `tupleCode b f` recovers `f p` when all digits are
strictly less than `b`. -/
theorem tupleDigit_tupleCode {m b : ℕ} {f : Fin m → ℕ} (hf : ∀ p, f p < b) (p : Fin m) :
    tupleDigit b (tupleCode b f) p.val = f p := by
  induction m with
  | zero => exact p.elim0
  | succ m ih =>
    have hb : 0 < b := Nat.zero_lt_of_lt (hf 0)
    rw [tupleCode_succ]
    refine Fin.cases ?_ (fun q ↦ ?_) p
    · rw [tupleDigit_def]
      simp only [Fin.val_zero, pow_zero, Nat.div_one, Nat.add_mul_mod_self_left]
      exact Nat.mod_eq_of_lt (hf 0)
    · rw [tupleDigit_def]
      simp only [Fin.val_succ, pow_succ', ← Nat.div_div_eq_div_mul]
      rw [Nat.add_mul_div_left _ _ hb, Nat.div_eq_of_lt (hf 0), Nat.zero_add, ← tupleDigit_def]
      exact ih (fun r ↦ hf r.succ) q

/-- Re-encoding the first `m` base-`b` digits of `code < b ^ m` recovers `code`. -/
theorem tupleCode_tupleDigit {m b code : ℕ} (hb : 0 < b) (hcode : code < b ^ m) :
    tupleCode b (fun p : Fin m ↦ tupleDigit b code p.val) = code := by
  induction m generalizing code with
  | zero =>
    simp only [pow_zero] at hcode
    obtain rfl : code = 0 := by omega
    simp
  | succ m ih =>
    rw [tupleCode_succ]
    simp only [Fin.val_zero]
    have h0 : tupleDigit b code 0 = code % b := tupleDigit_zero_pos b code
    have hdiv_lt : code / b < b ^ m := by
      rw [pow_succ'] at hcode
      exact (Nat.div_lt_iff_lt_mul hb).mpr (by rw [mul_comm]; exact hcode)
    have hstep : (fun q : Fin m ↦ tupleDigit b code q.succ.val) =
        fun q : Fin m ↦ tupleDigit b (code / b) q.val := by
      ext q
      simp [tupleDigit_def, Fin.val_succ, pow_succ', ← Nat.div_div_eq_div_mul]
    rw [h0, hstep, ih hdiv_lt, Nat.mod_add_div]

/-! ### Section 2: Base-`(k + 1)` Permutation Codes and Leibniz Determinant Expansion -/

/-- Decides whether `sigCode` encodes an injective map `Fin r → Fin r` in its first `r`
base-`(k + 1)` digits and vanishes in base-`(k + 1)` digits `p` with `r ≤ p < k`. -/
def isInjTupleCode (k r sigCode : ℕ) : Bool :=
  (List.range r).all (fun p ↦ decide (tupleDigit (k + 1) sigCode p < r)) &&
    (List.range k).all (fun p ↦ decide (p < r) || decide (tupleDigit (k + 1) sigCode p = 0)) &&
    (List.range r).all (fun p ↦ (List.range r).all (fun q ↦
      decide (p = q) ||
        decide (tupleDigit (k + 1) sigCode p ≠ tupleDigit (k + 1) sigCode q)))

/-- Definitional equality for `Optimization.isInjTupleCode`. -/
theorem isInjTupleCode_def (k r sigCode : ℕ) :
    isInjTupleCode k r sigCode =
      ((List.range r).all (fun p ↦ decide (tupleDigit (k + 1) sigCode p < r)) &&
        (List.range k).all
          (fun p ↦ decide (p < r) || decide (tupleDigit (k + 1) sigCode p = 0)) &&
        (List.range r).all (fun p ↦ (List.range r).all (fun q ↦
          decide (p = q) ||
            decide (tupleDigit (k + 1) sigCode p ≠ tupleDigit (k + 1) sigCode q)))) := by
  rfl

/-- At `r = 0` and `sigCode = 0`, `isInjTupleCode k 0 0` evaluates to `true`. -/
@[simp, grind =]
theorem isInjTupleCode_zero_zero (k : ℕ) : isInjTupleCode k 0 0 = true := by
  simp [isInjTupleCode_def]

/-- Inversion count of the `r`-tuple decoded from the first `r` base-`(k + 1)` digits of
`sigCode`. -/
def tupleCodeInvCount (k r sigCode : ℕ) : ℕ :=
  ((List.range (r * r)).filter fun pq ↦
    let p := pq / r
    let q := pq % r
    decide (p < q) &&
      decide (tupleDigit (k + 1) sigCode q < tupleDigit (k + 1) sigCode p)).length

/-- Definitional equality for `Optimization.tupleCodeInvCount`. -/
theorem tupleCodeInvCount_def (k r sigCode : ℕ) :
    tupleCodeInvCount k r sigCode =
      ((List.range (r * r)).filter fun pq ↦
        let p := pq / r
        let q := pq % r
        decide (p < q) &&
          decide (tupleDigit (k + 1) sigCode q < tupleDigit (k + 1) sigCode p)).length := by
  rfl

/-- At `r = 0`, the code inversion count vanishes. -/
@[simp, grind =]
theorem tupleCodeInvCount_zero (k sigCode : ℕ) : tupleCodeInvCount k 0 sigCode = 0 := by
  simp [tupleCodeInvCount_def]

/-- Signed Leibniz determinant summand corresponding to base-`(k + 1)` code `sigCode`, returning
`0` unless `isInjTupleCode k r sigCode = true`. -/
def detTermOfCode {r : ℕ} (k : ℕ) (M : Matrix (Fin r) (Fin r) ℤ) (sigCode : ℕ) : ℤ :=
  if isInjTupleCode k r sigCode then
    (if tupleCodeInvCount k r sigCode % 2 = 0 then (1 : ℤ) else (-1 : ℤ)) *
      ∏ p ∈ Finset.range r,
        if hp : p < r then
          let q := tupleDigit (k + 1) sigCode p
          if hq : q < r then M ⟨p, hp⟩ ⟨q, hq⟩ else 0
        else 0
  else 0

/-- Definitional equality for `Optimization.detTermOfCode`. -/
theorem detTermOfCode_def {r : ℕ} (k : ℕ) (M : Matrix (Fin r) (Fin r) ℤ) (sigCode : ℕ) :
    detTermOfCode k M sigCode =
      (if isInjTupleCode k r sigCode then
        (if tupleCodeInvCount k r sigCode % 2 = 0 then (1 : ℤ) else (-1 : ℤ)) *
          ∏ p ∈ Finset.range r,
            if hp : p < r then
              let q := tupleDigit (k + 1) sigCode p
              if hq : q < r then M ⟨p, hp⟩ ⟨q, hq⟩ else 0
            else 0
      else 0) := by
  rfl

/-- For the `0 × 0` integer matrix and `sigCode = 0`, `detTermOfCode k M 0 = 1`. -/
@[simp, grind =]
theorem detTermOfCode_zero_dim (k : ℕ) (M : Matrix (Fin 0) (Fin 0) ℤ) :
    detTermOfCode k M 0 = 1 := by
  simp [detTermOfCode_def]

private lemma neg_one_pow_eq_ite_mod_two (n : ℕ) :
    (-1 : ℤ) ^ n = if n % 2 = 0 then 1 else -1 := by
  rcases Nat.even_or_odd' n with ⟨c, rfl | rfl⟩
  · have h1 : (-1 : ℤ) ^ (2 * c) = 1 := by rw [pow_mul]; simp
    have h2 : (2 * c) % 2 = 0 := by omega
    rw [h1, h2]; simp
  · have h1 : (-1 : ℤ) ^ (2 * c + 1) = -1 := by rw [pow_add, pow_mul]; simp
    have h2 : (2 * c + 1) % 2 ≠ 0 := by omega
    rw [h1, ite_eq_right_iff.mpr fun h ↦ absurd h h2]

private lemma isInjTupleCode_tupleCode {k r : ℕ} (hrk : r ≤ k) (σ : Fin r → Fin r)
    (hσ : Function.Injective σ) :
    isInjTupleCode k r (tupleCode (k + 1) fun p ↦ (σ p).val) = true := by
  let sigCode := tupleCode (k + 1) (fun p : Fin r ↦ (σ p).val)
  have hf : ∀ p : Fin r, (σ p).val < k + 1 :=
    fun p ↦ (σ p).isLt.trans_le (hrk.trans (Nat.le_succ k))
  have hsig_lt : sigCode < (k + 1) ^ r := tupleCode_lt_pow (Nat.succ_pos k) _ hf
  have hdig : ∀ (p : ℕ) (hp : p < r), tupleDigit (k + 1) sigCode p = (σ ⟨p, hp⟩).val :=
    fun p hp ↦ tupleDigit_tupleCode hf ⟨p, hp⟩
  rw [isInjTupleCode_def]
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true,
    decide_eq_true_eq]
  refine ⟨⟨fun p hp ↦ ?_, fun p _ ↦ ?_⟩, fun p hp q hq ↦ ?_⟩
  · rw [hdig p hp]; exact (σ ⟨p, hp⟩).isLt
  · by_cases hpr : p < r
    · exact Or.inl hpr
    · exact Or.inr (tupleDigit_eq_zero_of_lt_pow hsig_lt (not_lt.mp hpr))
  · by_cases hpq : p = q
    · exact Or.inl hpq
    · refine Or.inr ?_
      rw [hdig p hp, hdig q hq]
      exact fun heq ↦ hpq (congrArg Fin.val (hσ (Fin.ext heq)))

private lemma length_filter_range_eq_card (n : ℕ) (P : ℕ → Bool) :
    ((List.range n).filter P).length = ((Finset.range n).filter (fun i ↦ P i = true)).card := by
  have hnodup : ((List.range n).filter P).Nodup := List.Nodup.filter P List.nodup_range
  rw [← List.toFinset_card_of_nodup hnodup]
  congr 1
  ext i
  simp only [List.mem_toFinset, List.mem_filter, List.mem_range, Finset.mem_filter,
    Finset.mem_range]

private lemma tupleCodeInvCount_tupleCode {k r : ℕ} (hrk : r ≤ k) (σ : Fin r → Fin r) :
    tupleCodeInvCount k r (tupleCode (k + 1) fun p ↦ (σ p).val) = Matrix.permInvCount r σ := by
  let sigCode := tupleCode (k + 1) (fun p : Fin r ↦ (σ p).val)
  have hf : ∀ p : Fin r, (σ p).val < k + 1 :=
    fun p ↦ (σ p).isLt.trans_le (hrk.trans (Nat.le_succ k))
  have hdig : ∀ (p : ℕ) (hp : p < r), tupleDigit (k + 1) sigCode p = (σ ⟨p, hp⟩).val :=
    fun p hp ↦ tupleDigit_tupleCode hf ⟨p, hp⟩
  rw [tupleCodeInvCount_def, Matrix.permInvCount_def, length_filter_range_eq_card]
  rcases eq_or_ne r 0 with rfl | hr0
  · simp
  · have hrpos : 0 < r := Nat.pos_of_ne_zero hr0
    refine Finset.card_bij
      (fun pq hpq ↦
        let hp : pq / r < r :=
          Nat.div_lt_of_lt_mul (Finset.mem_range.mp (Finset.mem_filter.mp hpq).1)
        let hq : pq % r < r := Nat.mod_lt pq hrpos
        (⟨pq / r, hp⟩, ⟨pq % r, hq⟩)) ?_ ?_ ?_
    · intro pq hpq
      simp only [Finset.mem_filter, Finset.mem_range, Bool.and_eq_true, decide_eq_true_eq] at hpq
      have hp : pq / r < r := Nat.div_lt_of_lt_mul hpq.1
      have hq : pq % r < r := Nat.mod_lt pq hrpos
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def]
      refine ⟨hpq.2.1, ?_⟩
      dsimp only [sigCode] at hdig
      rw [← hdig (pq % r) hq, ← hdig (pq / r) hp]
      exact hpq.2.2
    · intro pq₁ _ pq₂ _ h
      have hd : pq₁ / r = pq₂ / r := congrArg (fun x : Fin r × Fin r ↦ x.1.val) h
      have hm : pq₁ % r = pq₂ % r := congrArg (fun x : Fin r × Fin r ↦ x.2.val) h
      rw [← Nat.div_add_mod pq₁ r, ← Nat.div_add_mod pq₂ r, hd, hm]
    · rintro ⟨p, q⟩ hpq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def] at hpq
      have hdiv : (p.val * r + q.val) / r = p.val := by
        rw [mul_comm p.val r, Nat.mul_add_div hrpos, Nat.div_eq_of_lt q.isLt, Nat.add_zero]
      have hmod : (p.val * r + q.val) % r = q.val := by
        rw [mul_comm p.val r, Nat.mul_add_mod, Nat.mod_eq_of_lt q.isLt]
      refine ⟨p.val * r + q.val, ?_, Prod.ext (Fin.ext hdiv) (Fin.ext hmod)⟩
      have hmul : p.val * r + q.val < r * r := by
        have hp1 : p.val + 1 ≤ r := p.isLt
        have h1 : (p.val + 1) * r ≤ r * r := Nat.mul_le_mul_right r hp1
        rw [Nat.add_one_mul] at h1
        have hq1 : q.val < r := q.isLt
        omega
      simp only [Finset.mem_filter, Finset.mem_range, Bool.and_eq_true, decide_eq_true_eq,
        hdiv, hmod]
      refine ⟨hmul, hpq.1, ?_⟩
      dsimp only [sigCode] at hdig
      rw [hdig q.val q.isLt, hdig p.val p.isLt]
      exact hpq.2

/-- For every `r ≤ k` and `M : Matrix (Fin r) (Fin r) ℤ`, summing `detTermOfCode k M sigCode`
over all `(k + 1) ^ k` base-`(k + 1)` tuple codes equals `M.det`. -/
theorem sum_range_detTermOfCode_eq_det {k r : ℕ} (hrk : r ≤ k)
    (M : Matrix (Fin r) (Fin r) ℤ) :
    ∑ sigCode ∈ Finset.range ((k + 1) ^ k), detTermOfCode k M sigCode = M.det := by
  have hfilter :
      ∑ sigCode ∈ Finset.range ((k + 1) ^ k), detTermOfCode k M sigCode =
        ∑ sigCode ∈ (Finset.range ((k + 1) ^ k)).filter (fun c ↦ isInjTupleCode k r c = true),
          detTermOfCode k M sigCode := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    by_cases hc : isInjTupleCode k r c = true
    · simp [hc]
    · simp [detTermOfCode_def, hc]
  rw [hfilter, Matrix.det_eq_sum_injFun M]
  symm
  refine Finset.sum_bij (fun σ _ ↦ tupleCode (k + 1) fun p : Fin r ↦ (σ p).val) ?_ ?_ ?_ ?_
  · intro σ hσ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ
    have hf : ∀ p : Fin r, (σ p).val < k + 1 :=
      fun p ↦ (σ p).isLt.trans_le (hrk.trans (Nat.le_succ k))
    have hlt_r : tupleCode (k + 1) (fun p : Fin r ↦ (σ p).val) < (k + 1) ^ r :=
      tupleCode_lt_pow (Nat.succ_pos k) _ hf
    have hlt_k : tupleCode (k + 1) (fun p : Fin r ↦ (σ p).val) < (k + 1) ^ k :=
      lt_of_lt_of_le hlt_r (Nat.pow_le_pow_right (Nat.succ_pos k) hrk)
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt_k, isInjTupleCode_tupleCode hrk σ hσ⟩
  · intro σ₁ _ σ₂ _ h
    ext p
    have h1 : ∀ q : Fin r, (σ₁ q).val < k + 1 :=
      fun q ↦ (σ₁ q).isLt.trans_le (hrk.trans (Nat.le_succ k))
    have h2 : ∀ q : Fin r, (σ₂ q).val < k + 1 :=
      fun q ↦ (σ₂ q).isLt.trans_le (hrk.trans (Nat.le_succ k))
    have hd1 := tupleDigit_tupleCode h1 p
    have hd2 := tupleDigit_tupleCode h2 p
    rw [h] at hd1
    rw [← hd1, hd2]
  · intro sigCode hsig
    simp only [Finset.mem_filter, Finset.mem_range] at hsig
    rcases hsig with ⟨hsig_lt, hinj⟩
    rw [isInjTupleCode_def] at hinj
    simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true,
      decide_eq_true_eq] at hinj
    rcases hinj with ⟨⟨h1, h2⟩, h3⟩
    let σ : Fin r → Fin r := fun p ↦ ⟨tupleDigit (k + 1) sigCode p.val, h1 p.val p.isLt⟩
    have hσ_inj : Function.Injective σ := by
      intro p q hpq
      by_contra hne
      have hpq_val : tupleDigit (k + 1) sigCode p.val = tupleDigit (k + 1) sigCode q.val :=
        congrArg Fin.val hpq
      rcases h3 p.val p.isLt q.val q.isLt with heq | hneq
      · exact hne (Fin.ext heq)
      · exact hneq hpq_val
    refine ⟨σ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hσ_inj⟩, ?_⟩
    have hback := tupleCode_tupleDigit (Nat.succ_pos k) hsig_lt
    have hsum_eq :
        tupleCode (k + 1) (fun p : Fin k ↦ tupleDigit (k + 1) sigCode p.val) =
          tupleCode (k + 1) (fun p : Fin r ↦ (σ p).val) := by
      simp only [tupleCode_def, σ]
      rw [Fin.sum_univ_eq_sum_range (fun p ↦ tupleDigit (k + 1) sigCode p * (k + 1) ^ p) k,
        Fin.sum_univ_eq_sum_range (fun p ↦ tupleDigit (k + 1) sigCode p * (k + 1) ^ p) r]
      refine (Finset.sum_subset (Finset.range_mono hrk) fun p hp hpr ↦ ?_).symm
      simp only [Finset.mem_range, not_lt] at hp hpr
      rcases h2 p hp with hbad | hzero
      · exact absurd hbad (not_lt.mpr hpr)
      · rw [hzero, zero_mul]
    rw [← hsum_eq, hback]
  · intro σ hσ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ
    let sigCode := tupleCode (k + 1) (fun p : Fin r ↦ (σ p).val)
    have hf : ∀ p : Fin r, (σ p).val < k + 1 :=
      fun p ↦ (σ p).isLt.trans_le (hrk.trans (Nat.le_succ k))
    have hinj : isInjTupleCode k r sigCode = true := isInjTupleCode_tupleCode hrk σ hσ
    have hinv : tupleCodeInvCount k r sigCode = Matrix.permInvCount r σ :=
      tupleCodeInvCount_tupleCode hrk σ
    have hprod :
        (∏ p ∈ Finset.range r,
          if hp : p < r then
            let q := tupleDigit (k + 1) sigCode p
            if hq : q < r then M ⟨p, hp⟩ ⟨q, hq⟩ else 0
          else 0) = ∏ p : Fin r, M p (σ p) := by
      rw [← Fin.prod_univ_eq_prod_range]
      refine Finset.prod_congr rfl fun p _ ↦ ?_
      have hdig : tupleDigit (k + 1) sigCode p.val = (σ p).val := tupleDigit_tupleCode hf p
      simp only [p.isLt, ↓reduceDIte, hdig, (σ p).isLt]
    rw [detTermOfCode_def, ite_eq_left_iff.mpr (fun h ↦ absurd hinj h), hinv,
      neg_one_pow_eq_ite_mod_two, hprod]

/-! ### Section 3: Polynomial-Time Digit Extraction and Determinant Evaluation -/

private lemma pfst {α β αΓ βΓ : Type} [Finite αΓ] [Finite βΓ]
    {ea : α → List αΓ} {eb : β → List βΓ} :
    ComputableInPolyTime (encodeProdList ea eb) ea Prod.fst :=
  computableInPolyTime_fst ea eb

private lemma psnd {α β αΓ βΓ : Type} [Finite αΓ] [Finite βΓ]
    {ea : α → List αΓ} {eb : β → List βΓ} :
    ComputableInPolyTime (encodeProdList ea eb) eb Prod.snd :=
  computableInPolyTime_snd ea eb

private lemma pconst {α β αΓ βΓ : Type} [Finite αΓ]
    {ea : α → List αΓ} {eb : β → List βΓ} (b : β) :
    ComputableInPolyTime ea eb (fun _ ↦ b) :=
  computableInPolyTime_const ea eb b

/-- Base-`b` digit extraction `(b, code, p) ↦ tupleDigit b code p` is computable in polynomial time
under unary encodings. -/
theorem computableInPolyTime_tupleDigit :
    ComputableInPolyTime
      (encodeProdList (encodeProdList unaryUnit unaryUnit) unaryUnit) unaryUnit
      (fun q ↦ tupleDigit q.1.1 q.1.2 q.2) := by
  let enc := encodeProdList (encodeProdList unaryUnit unaryUnit) unaryUnit
  let init : (ℕ × ℕ) × ℕ → List Bool := fun q ↦ List.replicate q.1.2 true
  let step : (((ℕ × ℕ) × ℕ) × ℕ) × List Bool → List Bool :=
    fun s ↦ List.replicate (s.2.length / s.1.1.1.1) true
  have hinit : ComputableInPolyTime enc (id : List Bool → List Bool) init :=
    ((pfst.comp psnd).prodMk (pconst true)).comp computableInPolyTime_list_replicate
  have hstep : ComputableInPolyTime
      (encodeProdList (encodeProdList enc unaryUnit) (id : List Bool → List Bool))
      (id : List Bool → List Bool) step :=
    (((psnd.comp (computableInPolyTime_length (id : List Bool → List Bool))).prodMk
      (((pfst.comp pfst).comp pfst).comp pfst) |>.comp computableInPolyTime_div_unary).prodMk
      (pconst true)).comp computableInPolyTime_list_replicate
  have hinv : ∀ (q : (ℕ × ℕ) × ℕ) (m : ℕ),
      (iterUnary step init q m).length = q.1.2 / q.1.1 ^ m := by
    intro q m
    induction m with
    | zero => simp [init]
    | succ m ih =>
      rw [iterUnary_succ]
      simp only [step, List.length_replicate, ih, pow_succ, Nat.div_div_eq_div_mul]
  have hiter : ComputableInPolyTime enc (id : List Bool → List Bool)
      (fun q ↦ iterUnary step init q q.2) :=
    psnd.iterate_unary hinit hstep Polynomial.X fun q j _ ↦ by
      rw [hinv q j, Polynomial.eval_X]
      have hle : q.1.2 / q.1.1 ^ j ≤ q.1.2 := Nat.div_le_self _ _
      simp only [length_encodeProdList, length_unaryUnit]
      omega
  have hdiv : ComputableInPolyTime enc unaryUnit (fun q ↦ q.1.2 / q.1.1 ^ q.2) :=
    (hiter.comp (computableInPolyTime_length (id : List Bool → List Bool))).of_eq fun q ↦
      hinv q q.2
  exact ((hdiv.prodMk (pfst.comp pfst)).comp computableInPolyTime_mod_unary).of_eq fun q ↦
    (tupleDigit_def q.1.1 q.1.2 q.2).symm

/-- Uniform polynomial-time determinant evaluation for `r x × r x` integer matrices whenever
`r x ≤ k x` and `x ↦ (k x + 1) ^ (k x)` is computable in unary in polynomial time. -/
theorem computableInPolyTime_matrixDet
    {α αΓ : Type} {ea : α → List αΓ}
    {k r : α → ℕ} {M : ∀ x : α, Matrix (Fin (r x)) (Fin (r x)) ℤ}
    (hk : ComputableInPolyTime ea unaryUnit k)
    (hr : ComputableInPolyTime ea unaryUnit r)
    (hrk : ∀ x, r x ≤ k x)
    (hpowK : ComputableInPolyTime ea unaryUnit (fun x ↦ (k x + 1) ^ (k x)))
    (hM : ComputableInPolyTime (encodeProdList (encodeProdList ea unaryUnit) unaryUnit)
      encodeBinaryInt
      (fun q ↦ if hp : q.1.2 < r q.1.1 then
        if hq : q.2 < r q.1.1 then M q.1.1 ⟨q.1.2, hp⟩ ⟨q.2, hq⟩ else 0 else 0)) :
    ComputableInPolyTime ea encodeBinaryInt (fun x ↦ (M x).det) := by
  rcases computableInPolyTime_iff.mp hk with ⟨Mk⟩
  let _ := Mk.tm.Γk₀Fin
  let _ : Fintype αΓ := Fintype.ofEquiv _ Mk.inputAlphabet
  let enc1 := encodeProdList ea unaryUnit
  let enc2 := encodeProdList enc1 unaryUnit
  let enc3 := encodeProdList enc2 unaryUnit
  let dig2 : (α × ℕ) × ℕ → ℕ := fun q ↦ tupleDigit (k q.1.1 + 1) q.1.2 q.2
  have hk1_1 : ComputableInPolyTime enc1 unaryUnit (fun xSig ↦ k xSig.1 + 1) :=
    (pfst.comp hk).comp computableInPolyTime_succ_unary
  have hdig2 : ComputableInPolyTime enc2 unaryUnit dig2 :=
    ((((pfst.comp hk1_1).prodMk (pfst.comp psnd)).prodMk psnd).comp
      computableInPolyTime_tupleDigit).of_eq fun _ ↦ rfl
  have hc1 : ComputableInPolyTime enc1 encodeBool
      (fun xSig ↦ (List.range (r xSig.1)).all
        (fun p ↦ decide (tupleDigit (k xSig.1 + 1) xSig.2 p < r xSig.1))) :=
    (pfst.comp hr).forall_lt
      ((hdig2.prodMk ((pfst.comp pfst).comp hr)).comp computableInPolyTime_lt_unary)
  have hc2 : ComputableInPolyTime enc1 encodeBool
      (fun xSig ↦ (List.range (k xSig.1)).all
        (fun p ↦ decide (p < r xSig.1) || decide (tupleDigit (k xSig.1 + 1) xSig.2 p = 0))) :=
    (pfst.comp hk).forall_lt
      (((psnd.prodMk ((pfst.comp pfst).comp hr)).comp computableInPolyTime_lt_unary).or
        ((hdig2.prodMk (pconst 0)).comp computableInPolyTime_eq_unary))
  have hc3_body : ComputableInPolyTime enc3 encodeBool
      (fun u ↦ decide (u.1.2 = u.2) ||
        decide (tupleDigit (k u.1.1.1 + 1) u.1.1.2 u.1.2 ≠
          tupleDigit (k u.1.1.1 + 1) u.1.1.2 u.2)) :=
    let hpeq : ComputableInPolyTime enc3 encodeBool
        (fun u : ((α × ℕ) × ℕ) × ℕ ↦ decide (u.1.2 = u.2)) :=
      ((pfst.comp psnd).prodMk psnd).comp computableInPolyTime_eq_unary
    let hdp : ComputableInPolyTime enc3 unaryUnit (fun u : ((α × ℕ) × ℕ) × ℕ ↦ dig2 u.1) :=
      pfst.comp hdig2
    let hdq : ComputableInPolyTime enc3 unaryUnit
        (fun u : ((α × ℕ) × ℕ) × ℕ ↦ dig2 (u.1.1, u.2)) :=
      ((pfst.comp pfst).prodMk psnd).comp hdig2
    let hneq : ComputableInPolyTime enc3 encodeBool
        (fun u : ((α × ℕ) × ℕ) × ℕ ↦ decide (dig2 u.1 ≠ dig2 (u.1.1, u.2))) :=
      ((hdp.prodMk hdq).comp computableInPolyTime_eq_unary).not.of_eq fun u ↦ by
        simp [dig2]
    hpeq.or hneq
  have hc3 : ComputableInPolyTime enc1 encodeBool
      (fun xSig ↦ (List.range (r xSig.1)).all (fun p ↦ (List.range (r xSig.1)).all (fun q ↦
        decide (p = q) ||
          decide (tupleDigit (k xSig.1 + 1) xSig.2 p ≠ tupleDigit (k xSig.1 + 1) xSig.2 q)))) :=
    (pfst.comp hr).forall_lt (((pfst.comp pfst).comp hr).forall_lt hc3_body)
  have hisInj : ComputableInPolyTime enc1 encodeBool
      (fun xSig ↦ isInjTupleCode (k xSig.1) (r xSig.1) xSig.2) :=
    ((hc1.and hc2).and hc3).of_eq fun xSig ↦ (isInjTupleCode_def _ _ _).symm
  have hrr : ComputableInPolyTime enc1 unaryUnit (fun xSig ↦ r xSig.1 * r xSig.1) :=
    ((pfst.comp hr).prodMk (pfst.comp hr)).comp computableInPolyTime_mul_unary
  have hinvCount : ComputableInPolyTime enc1 unaryUnit
      (fun xSig ↦ tupleCodeInvCount (k xSig.1) (r xSig.1) xSig.2) := by
    have hp_fn : ComputableInPolyTime enc2 unaryUnit (fun y : (α × ℕ) × ℕ ↦ y.2 / r y.1.1) :=
      (psnd.prodMk ((pfst.comp pfst).comp hr)).comp computableInPolyTime_div_unary
    have hq_fn : ComputableInPolyTime enc2 unaryUnit (fun y : (α × ℕ) × ℕ ↦ y.2 % r y.1.1) :=
      (psnd.prodMk ((pfst.comp pfst).comp hr)).comp computableInPolyTime_mod_unary
    have hlt_idx : ComputableInPolyTime enc2 encodeBool
        (fun y : (α × ℕ) × ℕ ↦ decide (y.2 / r y.1.1 < y.2 % r y.1.1)) :=
      (hp_fn.prodMk hq_fn).comp computableInPolyTime_lt_unary
    have hdig_q : ComputableInPolyTime enc2 unaryUnit
        (fun y : (α × ℕ) × ℕ ↦ dig2 (y.1, y.2 % r y.1.1)) :=
      (pfst.prodMk hq_fn).comp hdig2
    have hdig_p : ComputableInPolyTime enc2 unaryUnit
        (fun y : (α × ℕ) × ℕ ↦ dig2 (y.1, y.2 / r y.1.1)) :=
      (pfst.prodMk hp_fn).comp hdig2
    have hlt_val : ComputableInPolyTime enc2 encodeBool
        (fun y : (α × ℕ) × ℕ ↦
          decide (dig2 (y.1, y.2 % r y.1.1) < dig2 (y.1, y.2 / r y.1.1))) :=
      (hdig_q.prodMk hdig_p).comp computableInPolyTime_lt_unary
    exact (hrr.count_lt (hlt_idx.and hlt_val)).of_eq fun xSig ↦ by
      simp [tupleCodeInvCount_def, dig2]
  have hsgnBit : ComputableInPolyTime enc1 encodeBool
      (fun xSig ↦ decide (tupleCodeInvCount (k xSig.1) (r xSig.1) xSig.2 % 2 = 0)) :=
    (((hinvCount.prodMk (pconst 2)).comp computableInPolyTime_mod_unary).prodMk (pconst 0)).comp
      computableInPolyTime_eq_unary
  have hsign : ComputableInPolyTime enc1 encodeBinaryInt
      (fun xSig ↦ if tupleCodeInvCount (k xSig.1) (r xSig.1) xSig.2 % 2 = 0 then (1 : ℤ)
        else (-1 : ℤ)) :=
    (ComputableInPolyTime.ite hsgnBit (pconst (1 : ℤ)) (pconst (-1 : ℤ))).of_eq fun xSig ↦ by
      simp
  have hentry : ComputableInPolyTime enc2 encodeBinaryInt
      (fun y : (α × ℕ) × ℕ ↦
        if hp : y.2 < r y.1.1 then
          let q := tupleDigit (k y.1.1 + 1) y.1.2 y.2
          if hq : q < r y.1.1 then M y.1.1 ⟨y.2, hp⟩ ⟨q, hq⟩ else 0
        else 0) :=
    (((pfst.comp pfst).prodMk psnd).prodMk hdig2).comp hM
  have hprod : ComputableInPolyTime enc1 encodeBinaryInt
      (fun xSig ↦ ∏ p ∈ Finset.range (r xSig.1),
        if hp : p < r xSig.1 then
          let q := tupleDigit (k xSig.1 + 1) xSig.2 p
          if hq : q < r xSig.1 then M xSig.1 ⟨p, hp⟩ ⟨q, hq⟩ else 0
        else 0) :=
    (pfst.comp hr).prod_range_binaryInt hentry
  have hterm : ComputableInPolyTime enc1 encodeBinaryInt
      (fun xSig ↦ detTermOfCode (k xSig.1) (M xSig.1) xSig.2) :=
    (ComputableInPolyTime.ite hisInj
      ((hsign.prodMk hprod).comp computableInPolyTime_binaryInt_mul)
      (pconst (0 : ℤ))).of_eq fun xSig ↦ by
        simp [detTermOfCode_def]
  exact (hpowK.sum_range_binaryInt hterm).of_eq fun x ↦
    sum_range_detTermOfCode_eq_det (hrk x) (M x)

/-! ### Section 4: Concrete Non-Vacuity Witness -/

/-- Concrete non-vacuity witness testing base-`3` tuple encoding/decoding, the Leibniz
determinant expansion on `Matrix.of ![![2, 1], ![1, 2]]` with `det = 3`, and polynomial-time
digit extraction. -/
theorem exists_det_eval_witness :
    let M : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of ![![2, 1], ![1, 2]]
    let f : Fin 2 → ℕ := ![1, 2]
    tupleCode 3 f = 7 ∧
      tupleDigit 3 (tupleCode 3 f) 0 = 1 ∧
      tupleDigit 3 (tupleCode 3 f) 1 = 2 ∧
      ∑ sigCode ∈ Finset.range ((2 + 1) ^ 2), detTermOfCode 2 M sigCode = M.det ∧
      M.det = 3 ∧
      ComputableInPolyTime
        (encodeProdList (encodeProdList unaryUnit unaryUnit) unaryUnit) unaryUnit
        (fun q ↦ tupleDigit q.1.1 q.1.2 q.2) := by
  let M : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of ![![2, 1], ![1, 2]]
  let f : Fin 2 → ℕ := ![1, 2]
  have hf : ∀ p : Fin 2, f p < 3 := by
    intro p; fin_cases p <;> decide
  have hcode : tupleCode 3 f = 7 := by
    simp [tupleCode_def, f, Fin.sum_univ_two]
  have hd0 : tupleDigit 3 (tupleCode 3 f) 0 = 1 :=
    tupleDigit_tupleCode hf 0
  have hd1 : tupleDigit 3 (tupleCode 3 f) 1 = 2 :=
    tupleDigit_tupleCode hf 1
  have hdet_sum : ∑ sigCode ∈ Finset.range ((2 + 1) ^ 2), detTermOfCode 2 M sigCode = M.det :=
    sum_range_detTermOfCode_eq_det le_rfl M
  have hdet_val : M.det = 3 := by
    simp [M, Matrix.det_fin_two]
  exact ⟨hcode, hd0, hd1, hdet_sum, hdet_val, computableInPolyTime_tupleDigit⟩

end Optimization

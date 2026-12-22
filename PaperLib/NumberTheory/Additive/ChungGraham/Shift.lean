module

public import PaperLib.NumberTheory.Additive.ChungGraham.Basic
public import PaperLib.Data.Nat.Zeckendorf
public import Mathlib.NumberTheory.Real.GoldenRatio

import PaperLib.NumberTheory.Additive.ChungGraham.GoldenShift
import PaperLib.NumberTheory.Beatty.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Chung–Graham Double Shift, Golden-Ratio Residual, and Beatty Comparison

This module develops the Chung–Graham double-shift operator `PaperLib.Nat.cgDoubleShift`, which
shifts every even-indexed Fibonacci summand $F_{2r+2}$ in `PaperLib.Nat.chungGraham n` upward to
$F_{2r+4}$, establishes its exact golden-ratio residual identity and closed-form Beatty floor
formula $\mathrm{cgDoubleShift}(n) = \lfloor n \varphi^2 \rfloor_+ + 1$ for $n > 0$, and compares
`PaperLib.Nat.cgDoubleShift n` with the iterated Carlitz–Knuth Fibonacci successor shift
`Nat.fibSuccShift (Nat.fibSuccShift n)` via the parity of the minimal index in `n.zeckendorf`.
All results are proved under standard Lean axioms.

## Main declarations

* `PaperLib.Nat.cgShiftTwoSeq`, `PaperLib.Nat.cgShiftDownSeq`: upward index shift $i \mapsto i + 2$
  and downward index shift $i \mapsto i - 2$ on finitely supported sequences `ℕ →₀ ℕ`, preserving
  `PaperLib.Nat.IsChungGrahamRep`.
* `PaperLib.Nat.cgDoubleShift`: the Chung–Graham double-shift operator
  $n \mapsto \sum_i \gamma(n)_i F_{i+4}$, with exact digit formulas, positivity, range
  characterization `PaperLib.Nat.mem_range_cgDoubleShift_iff`, and Fibonacci action
  `PaperLib.Nat.cgDoubleShift_fib_two_mul`.
* `PaperLib.Real.cgGoldenResidual`: the Chung–Graham golden-ratio residual
  $\sum_i \gamma(n)_i \varphi^{-i-2}$, satisfying
  `(n : ℝ) * φ^2 = cgDoubleShift n - cgGoldenResidual n` and sharp bounds
  $0 < \mathrm{cgGoldenResidual}(n) < 1$ for $n > 0$.
* `PaperLib.Nat.cgDoubleShift_eq_floor_add_one`, `PaperLib.Nat.cgDoubleShift_strictMono`:
  closed-form Beatty formula $\mathrm{cgDoubleShift}(n) = \lfloor n \varphi^2 \rfloor_+ + 1$
  ($n > 0$) and strict monotonicity.
* `PaperLib.Nat.cgDoubleShift_eq_fibSuccShift_two_iff`,
  `PaperLib.Nat.cgDoubleShift_eq_fibSuccShift_two_add_one_iff`: exact comparison showing that
  `cgDoubleShift n = fibSuccShift (fibSuccShift n)` when the minimal index of `n.zeckendorf` is
  even, and `fibSuccShift (fibSuccShift n) + 1` when it is odd, with separating examples at
  `n = 2` and `n = 4`.

## References

* Leonard Carlitz, *Fibonacci Representations*, The Fibonacci Quarterly **6** (1968),
  doi:10.1080/00150517.1968.12431213.
* Kenneth B. Stolarsky, *Beatty Sequences, Continued Fractions, and Certain Shift Operators*,
  Canadian Mathematical Bulletin **19** (1976), doi:10.4153/cmb-1976-071-6.
* Aviezri S. Fraenkel, *How to Beat Your Wythoff Games' Opponent on Three Fronts*, American
  Mathematical Monthly **89** (1982), doi:10.1080/00029890.1982.11995454.
* Donald E. Knuth, *Fibonacci Multiplication*, Applied Mathematics Letters **1** (1988),
  doi:10.1016/0893-9659(88)90176-0.
* M. Lothaire, *Algebraic Combinatorics on Words*, Cambridge University Press (2002),
  doi:10.1017/cbo9781107326019.
* Jean-Paul Allouche and Jeffrey Shallit, *Automatic Sequences: Theory, Applications,
  Generalizations*, Cambridge University Press (2003), doi:10.1017/cbo9780511546563.
* Rob Burns, *Shifting Zeckendorf and Chung-Graham representations*, arXiv:2507.06162 (2025)
  (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.Nat

open _root_.Nat

/-! ### Sequence double-shift and `PaperLib.Nat.cgDoubleShift` -/

/-- Shift a finitely supported sequence `a : ℕ →₀ ℕ` upward by `2` indices (`i ↦ i + 2`),
vanishing at indices `0` and `1`. -/
noncomputable def cgShiftTwoSeq (a : ℕ →₀ ℕ) : ℕ →₀ ℕ :=
  a.embDomain ⟨(· + 2), add_left_injective 2⟩

/-- Definitional unfolding of `PaperLib.Nat.cgShiftTwoSeq`. -/
theorem cgShiftTwoSeq_def (a : ℕ →₀ ℕ) :
    cgShiftTwoSeq a = a.embDomain ⟨(· + 2), add_left_injective 2⟩ := by
  rfl

/-- Shifting the zero sequence upward by `2` yields the zero sequence. -/
@[simp, grind =]
theorem cgShiftTwoSeq_zero : cgShiftTwoSeq 0 = 0 := by
  simp [cgShiftTwoSeq_def]

/-- The shifted sequence vanishes at index `0`. -/
@[simp]
theorem cgShiftTwoSeq_apply_zero (a : ℕ →₀ ℕ) : cgShiftTwoSeq a 0 = 0 := by
  rw [cgShiftTwoSeq_def]
  refine Finsupp.embDomain_of_notMem_range _ a 0 ?_
  rintro ⟨i, hi⟩
  dsimp at hi
  omega

/-- The shifted sequence vanishes at index `1`. -/
@[simp]
theorem cgShiftTwoSeq_apply_one (a : ℕ →₀ ℕ) : cgShiftTwoSeq a 1 = 0 := by
  rw [cgShiftTwoSeq_def]
  refine Finsupp.embDomain_of_notMem_range _ a 1 ?_
  rintro ⟨i, hi⟩
  dsimp at hi
  omega

/-- Evaluating `cgShiftTwoSeq a` at `i + 2` recovers `a i`. -/
@[simp]
theorem cgShiftTwoSeq_apply_add_two (a : ℕ →₀ ℕ) (i : ℕ) : cgShiftTwoSeq a (i + 2) = a i := by
  rw [cgShiftTwoSeq_def]
  exact Finsupp.embDomain_apply_self ⟨(· + 2), add_left_injective 2⟩ a i

/-- Evaluating `cgShiftTwoSeq a` in the Chung–Graham basis shifts each Fibonacci index from
`i + 2` to `i + 4`. -/
theorem cgShiftTwoSeq_eval (a : ℕ →₀ ℕ) :
    chungGrahamEval (cgShiftTwoSeq a) = a.sum fun i c ↦ c * fib (i + 4) := by
  rw [chungGrahamEval_def, cgShiftTwoSeq_def, Finsupp.sum_embDomain]
  rfl

/-- Shifting a valid Chung–Graham representation upward by `2` preserves admissibility. -/
theorem IsChungGrahamRep.shiftTwo {a : ℕ →₀ ℕ} (ha : IsChungGrahamRep a) :
    IsChungGrahamRep (cgShiftTwoSeq a) := by
  rw [isChungGrahamRep_def]
  refine ⟨fun j ↦ ?_, fun j hj ↦ ?_, fun i' j' hi' hj' hai' haj' hij' ↦ ?_⟩
  · rcases j with _ | _ | i
    · simp
    · simp
    · rw [cgShiftTwoSeq_apply_add_two]
      exact ha.le_two i
  · rcases j with _ | _ | i
    · exact absurd hj (by decide)
    · simp
    · rw [cgShiftTwoSeq_apply_add_two]
      refine ha.apply_eq_zero_of_odd ?_
      rcases hj with ⟨r, hr⟩
      exact ⟨r - 1, by omega⟩
  · rcases i' with _ | _ | i
    · simp at hai'
    · simp at hai'
    · rcases j' with _ | _ | j
      · simp at haj'
      · simp at haj'
      · rw [cgShiftTwoSeq_apply_add_two] at hai' haj'
        have hi : Even i := by
          rcases hi' with ⟨r, hr⟩
          exact ⟨r - 1, by omega⟩
        have hj : Even j := by
          rcases hj' with ⟨r, hr⟩
          exact ⟨r - 1, by omega⟩
        obtain ⟨k, hk_even, hik, hkj, hak⟩ :=
          ha.exists_zero_between hi hj hai' haj' (by omega)
        refine ⟨k + 2, ?_, by omega, by omega, ?_⟩
        · rcases hk_even with ⟨r, rfl⟩
          exact ⟨r + 1, by omega⟩
        · simpa [cgShiftTwoSeq_apply_add_two] using hak

/-- The **Chung–Graham double-shift** operator on `ℕ`, replacing each even-indexed Fibonacci
summand `F_{2r+2}` in `PaperLib.Nat.chungGraham n` by `F_{2r+4}`. -/
noncomputable def cgDoubleShift (n : ℕ) : ℕ :=
  chungGrahamEval (cgShiftTwoSeq (chungGraham n))

/-- Definitional unfolding of `PaperLib.Nat.cgDoubleShift`. -/
theorem cgDoubleShift_def (n : ℕ) :
    cgDoubleShift n = chungGrahamEval (cgShiftTwoSeq (chungGraham n)) := by
  rfl

/-- Sum expression for `PaperLib.Nat.cgDoubleShift`:
`cgDoubleShift n = (chungGraham n).sum fun i c ↦ c * fib (i + 4)`. -/
theorem cgDoubleShift_eq_sum (n : ℕ) :
    cgDoubleShift n = (chungGraham n).sum fun i c ↦ c * fib (i + 4) := by
  rw [cgDoubleShift_def, cgShiftTwoSeq_eval]

/-- The Chung–Graham representation of `cgDoubleShift n` is `cgShiftTwoSeq (chungGraham n)`. -/
@[simp, grind =]
theorem chungGraham_cgDoubleShift (n : ℕ) :
    chungGraham (cgDoubleShift n) = cgShiftTwoSeq (chungGraham n) :=
  chungGraham_unique (isChungGrahamRep_chungGraham n).shiftTwo (cgDoubleShift_def n).symm

/-- The Chung–Graham double shift of `0` is `0`. -/
@[simp, grind =]
theorem cgDoubleShift_zero : cgDoubleShift 0 = 0 := by
  simp [cgDoubleShift_def]

/-- The `0`-th Chung–Graham digit of `cgDoubleShift n` is always `0`. -/
@[simp, grind =]
theorem cgDigit_cgDoubleShift_zero (n : ℕ) : cgDigit (cgDoubleShift n) 0 = 0 := by
  rw [cgDigit_def, chungGraham_cgDoubleShift, mul_zero, cgShiftTwoSeq_apply_zero]

/-- Shifting `n` by `cgDoubleShift` shifts every Chung–Graham digit index by `+1`. -/
@[simp, grind =]
theorem cgDigit_cgDoubleShift_succ (n r : ℕ) :
    cgDigit (cgDoubleShift n) (r + 1) = cgDigit n r := by
  rw [cgDigit_def, chungGraham_cgDoubleShift, mul_add, mul_one, cgShiftTwoSeq_apply_add_two,
    ← cgDigit_def]

/-- Shift a finitely supported sequence `a : ℕ →₀ ℕ` downward by `2` indices (`i ↦ a (i + 2)`). -/
noncomputable def cgShiftDownSeq (a : ℕ →₀ ℕ) : ℕ →₀ ℕ :=
  a.comapDomain (· + 2) (add_left_injective 2).injOn

/-- Definitional unfolding of `PaperLib.Nat.cgShiftDownSeq`. -/
theorem cgShiftDownSeq_def (a : ℕ →₀ ℕ) :
    cgShiftDownSeq a = a.comapDomain (· + 2) (add_left_injective 2).injOn := by
  rfl

/-- Shifting the zero sequence downward by `2` yields the zero sequence. -/
@[simp, grind =]
theorem cgShiftDownSeq_zero : cgShiftDownSeq 0 = 0 := by
  simp [cgShiftDownSeq_def]

/-- Value of `cgShiftDownSeq a` at `i` is `a (i + 2)`. -/
@[simp]
theorem cgShiftDownSeq_apply (a : ℕ →₀ ℕ) (i : ℕ) : cgShiftDownSeq a i = a (i + 2) := by
  rfl

/-- Shifting a valid Chung–Graham representation downward by `2` preserves admissibility. -/
theorem IsChungGrahamRep.shiftDown {a : ℕ →₀ ℕ} (ha : IsChungGrahamRep a) :
    IsChungGrahamRep (cgShiftDownSeq a) := by
  rw [isChungGrahamRep_def]
  refine ⟨fun i ↦ ha.le_two (i + 2), fun i hi ↦ ?_, fun i j hi hj hai haj hij ↦ ?_⟩
  · rw [cgShiftDownSeq_apply]
    refine ha.apply_eq_zero_of_odd ?_
    rcases hi with ⟨r, rfl⟩
    exact ⟨r + 1, by omega⟩
  · rw [cgShiftDownSeq_apply] at hai haj
    have hi2 : Even (i + 2) := by
      rcases hi with ⟨r, rfl⟩
      exact ⟨r + 1, by omega⟩
    have hj2 : Even (j + 2) := by
      rcases hj with ⟨r, rfl⟩
      exact ⟨r + 1, by omega⟩
    obtain ⟨k, hk_even, hik, hkj, hak⟩ :=
      ha.exists_zero_between hi2 hj2 hai haj (by omega)
    refine ⟨k - 2, ?_, by omega, by omega, ?_⟩
    · rcases hk_even with ⟨r, hr⟩
      exact ⟨r - 1, by omega⟩
    · rw [cgShiftDownSeq_apply, _root_.Nat.sub_add_cancel (by omega)]
      exact hak

/-- Shifting down then up by `2` recovers `a` whenever `a 0 = 0` and `a 1 = 0`. -/
theorem cgShiftTwoSeq_cgShiftDownSeq {a : ℕ →₀ ℕ} (h0 : a 0 = 0) (h1 : a 1 = 0) :
    cgShiftTwoSeq (cgShiftDownSeq a) = a := by
  ext i
  rcases i with _ | _ | i <;> simp [h0, h1]

/-- Shifting up then down by `2` recovers every sequence `a`. -/
@[simp]
theorem cgShiftDownSeq_cgShiftTwoSeq (a : ℕ →₀ ℕ) :
    cgShiftDownSeq (cgShiftTwoSeq a) = a := by
  ext i
  simp

/-- A natural number `n` lies in the range of `PaperLib.Nat.cgDoubleShift` if and only if its
`0`-th Chung–Graham digit `PaperLib.Nat.cgDigit n 0` vanishes. -/
theorem mem_range_cgDoubleShift_iff {n : ℕ} :
    n ∈ Set.range cgDoubleShift ↔ cgDigit n 0 = 0 := by
  constructor
  · rintro ⟨m, rfl⟩
    exact cgDigit_cgDoubleShift_zero m
  · intro h0
    let b : ℕ →₀ ℕ := cgShiftDownSeq (chungGraham n)
    have hb : IsChungGrahamRep b := (isChungGrahamRep_chungGraham n).shiftDown
    have h0' : chungGraham n 0 = 0 := by
      simpa [cgDigit_def] using h0
    have h1 : chungGraham n 1 = 0 := chungGraham_two_mul_add_one n 0
    refine ⟨chungGrahamEval b, ?_⟩
    rw [cgDoubleShift_def, chungGraham_chungGrahamEval hb,
      cgShiftTwoSeq_cgShiftDownSeq h0' h1, chungGrahamEval_chungGraham]

/-- `PaperLib.Nat.cgDoubleShift n` is strictly positive if and only if `n` is strictly
positive. -/
theorem cgDoubleShift_pos_iff {n : ℕ} : 0 < cgDoubleShift n ↔ 0 < n := by
  constructor
  · intro h
    by_contra! hn
    obtain rfl : n = 0 := _root_.Nat.le_zero.mp hn
    simp at h
  · intro hn
    obtain ⟨r, hr⟩ := exists_cgDigit_pos_of_pos hn
    by_contra! h0
    obtain hzero : cgDoubleShift n = 0 := _root_.Nat.le_zero.mp h0
    have hdig : cgDigit (cgDoubleShift n) (r + 1) = 0 := by
      rw [hzero, cgDigit_zero]
    rw [cgDigit_cgDoubleShift_succ] at hdig
    omega

/-- The image of `Set.Ioi 0` under `PaperLib.Nat.cgDoubleShift` consists precisely of positive
natural numbers with `0`-th Chung–Graham digit equal to `0`. -/
theorem image_cgDoubleShift_pos :
    cgDoubleShift '' Set.Ioi 0 = {n : ℕ | 0 < n ∧ cgDigit n 0 = 0} := by
  ext n
  simp only [Set.mem_image, Set.mem_Ioi, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨m, hm, rfl⟩
    exact ⟨cgDoubleShift_pos_iff.mpr hm, cgDigit_cgDoubleShift_zero m⟩
  · rintro ⟨hn, h0⟩
    obtain ⟨m, hm⟩ := mem_range_cgDoubleShift_iff.mpr h0
    refine ⟨m, cgDoubleShift_pos_iff.mp (hm ▸ hn), hm⟩

/-- On positive even-indexed Fibonacci numbers `fib (2 * k)` (`1 ≤ k`),
`PaperLib.Nat.cgDoubleShift` shifts the index by `+2` to `fib (2 * k + 2)`. -/
theorem cgDoubleShift_fib_two_mul {k : ℕ} (hk : 1 ≤ k) :
    cgDoubleShift (fib (2 * k)) = fib (2 * k + 2) := by
  obtain ⟨m, rfl⟩ := _root_.Nat.exists_eq_add_of_le' hk
  have hc : chungGraham (fib (2 * (m + 1))) = Finsupp.single (2 * m) 1 := by
    refine chungGraham_unique (isChungGrahamRep_single_two_mul m 1 (by decide)) ?_
    rw [chungGrahamEval_single, one_mul]
    rfl
  rw [cgDoubleShift_eq_sum, hc, Finsupp.sum_single_index (zero_mul _), one_mul]
  rfl

end PaperLib.Nat

namespace PaperLib.Real

open _root_.Real

/-! ### Chung–Graham golden-ratio residual and sharp unit-interval bounds -/

private lemma neg_goldenRatio_zpow_neg_of_even {k : ℕ} (hk : Even k) :
    (-goldenRatio) ^ (-(k : ℤ)) = goldenRatio ^ (-(k : ℤ)) := by
  rw [show (-goldenRatio) = (-1 : ℝ) * goldenRatio by ring, mul_zpow, zpow_neg, zpow_natCast,
    hk.neg_one_pow, inv_one, one_mul]

private lemma goldenRatio_zpow_neg_one : goldenRatio ^ (-1 : ℤ) = goldenRatio - 1 := by
  rw [zpow_neg_one]
  apply inv_eq_of_mul_eq_one_right
  have hsq : goldenRatio ^ 2 = goldenRatio + 1 := goldenRatio_sq
  nlinarith

private lemma goldenRatio_zpow_neg_two : goldenRatio ^ (-2 : ℤ) = 2 - goldenRatio := by
  rw [show (-2 : ℤ) = -((2 : ℕ) : ℤ) by rfl, zpow_neg, zpow_natCast]
  apply inv_eq_of_mul_eq_one_right
  have hsq : goldenRatio ^ 2 = goldenRatio + 1 := goldenRatio_sq
  nlinarith

private lemma goldenRatio_zpow_add_two (k : ℤ) :
    goldenRatio ^ (k + 2) = goldenRatio ^ (k + 1) + goldenRatio ^ k := by
  have hne : goldenRatio ≠ 0 := goldenRatio_ne_zero
  calc
    goldenRatio ^ (k + 2) = goldenRatio ^ k * goldenRatio ^ (2 : ℤ) := zpow_add₀ hne k 2
    _ = goldenRatio ^ k * (goldenRatio + 1) := by
      rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) by rfl, zpow_natCast, goldenRatio_sq]
    _ = goldenRatio ^ k * goldenRatio ^ (1 : ℤ) + goldenRatio ^ k := by
      rw [zpow_one]
      ring
    _ = goldenRatio ^ (k + 1) + goldenRatio ^ k := by rw [zpow_add₀ hne k 1]

private noncomputable def seqGoldenResidual (a : ℕ →₀ ℕ) : ℝ :=
  a.sum fun i c ↦ (c : ℝ) * goldenRatio ^ (-(i : ℤ) - 2)

/-- The **Chung–Graham golden-ratio residual** of `n : ℕ`, defined as
`∑ i, (PaperLib.Nat.chungGraham n i : ℝ) * Real.goldenRatio ^ (-(i : ℤ) - 2)`. -/
noncomputable def cgGoldenResidual (n : ℕ) : ℝ :=
  (PaperLib.Nat.chungGraham n).sum fun i c ↦ (c : ℝ) * goldenRatio ^ (-(i : ℤ) - 2)

/-- Definitional unfolding of `PaperLib.Real.cgGoldenResidual`. -/
theorem cgGoldenResidual_def (n : ℕ) :
    cgGoldenResidual n =
      (PaperLib.Nat.chungGraham n).sum fun i c ↦ (c : ℝ) * goldenRatio ^ (-(i : ℤ) - 2) := by
  rfl

/-- The Chung–Graham golden-ratio residual of `0` is `0`. -/
@[simp, grind =]
theorem cgGoldenResidual_zero : cgGoldenResidual 0 = 0 := by
  simp [cgGoldenResidual_def]

private lemma sum_range_two_mul_of_odd_zero_real (m : ℕ) (f : ℕ → ℝ)
    (hodd : ∀ r, f (2 * r + 1) = 0) :
    ∑ i ∈ Finset.range (2 * m), f i = ∑ r ∈ Finset.range m, f (2 * r) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [mul_add, mul_one, Finset.sum_range_succ, Finset.sum_range_succ, hodd m, add_zero, ih,
      Finset.sum_range_succ]

/-- Whenever `n < Nat.fib (2 * m + 2)`, `PaperLib.Real.cgGoldenResidual n` expands as the finite
even-digit sum of `(PaperLib.Nat.cgDigit n r : ℝ) * Real.goldenRatio ^ (-2 * (r : ℤ) - 2)` over
`r ∈ Finset.range m`. -/
theorem cgGoldenResidual_eq_sum_range {n m : ℕ} (hn : n < Nat.fib (2 * m + 2)) :
    cgGoldenResidual n =
      ∑ r ∈ Finset.range m,
        (PaperLib.Nat.cgDigit n r : ℝ) * goldenRatio ^ (-2 * (r : ℤ) - 2) := by
  have hsup : ∀ i, 2 * m ≤ i → PaperLib.Nat.chungGraham n i = 0 :=
    PaperLib.Nat.support_lt_of_chungGrahamEval_lt_fib (by simpa using hn)
  rw [cgGoldenResidual_def]
  have hsum :
      (PaperLib.Nat.chungGraham n).sum (fun i c ↦ (c : ℝ) * goldenRatio ^ (-(i : ℤ) - 2)) =
        ∑ i ∈ Finset.range (2 * m),
          (PaperLib.Nat.chungGraham n i : ℝ) * goldenRatio ^ (-(i : ℤ) - 2) := by
    refine Finsupp.sum_of_support_subset (PaperLib.Nat.chungGraham n) ?_ _ (fun _ _ ↦ by simp)
    intro i hi
    rw [Finsupp.mem_support_iff] at hi
    rw [Finset.mem_range]
    by_contra! hle
    exact hi (hsup i hle)
  rw [hsum, sum_range_two_mul_of_odd_zero_real m _ fun r ↦ by simp]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [PaperLib.Nat.cgDigit_def]
  have hexp : (-((2 * r : ℕ) : ℤ) - 2) = -2 * (r : ℤ) - 2 := by
    push_cast
    ring
  rw [hexp]

/-- Exact Binet-shift expansion of `(n : ℝ) * Real.goldenRatio ^ 2` in terms of the
Chung–Graham double shift and golden-ratio residual:
`(n : ℝ) * φ ^ 2 = cgDoubleShift n - cgGoldenResidual n`. -/
theorem natCast_mul_goldenRatio_sq_eq_cgDoubleShift_sub (n : ℕ) :
    (n : ℝ) * goldenRatio ^ 2 = (PaperLib.Nat.cgDoubleShift n : ℝ) - cgGoldenResidual n := by
  have heval : (n : ℝ) =
      ∑ i ∈ (PaperLib.Nat.chungGraham n).support,
        (PaperLib.Nat.chungGraham n i : ℝ) * (Nat.fib (i + 2) : ℝ) := by
    have hnat : n = (PaperLib.Nat.chungGraham n).sum fun i c ↦ c * Nat.fib (i + 2) := by
      rw [← PaperLib.Nat.chungGrahamEval_def]
      exact (PaperLib.Nat.chungGrahamEval_chungGraham n).symm
    conv_lhs => rw [hnat]
    rw [Finsupp.sum]
    push_cast
    rfl
  have hcg_sum : (PaperLib.Nat.cgDoubleShift n : ℝ) =
      ∑ i ∈ (PaperLib.Nat.chungGraham n).support,
        (PaperLib.Nat.chungGraham n i : ℝ) * (Nat.fib (i + 4) : ℝ) := by
    rw [PaperLib.Nat.cgDoubleShift_eq_sum, Finsupp.sum]
    push_cast
    rfl
  rw [heval, Finset.sum_mul, hcg_sum, cgGoldenResidual_def, Finsupp.sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hne : PaperLib.Nat.chungGraham n i ≠ 0 := Finsupp.mem_support_iff.mp hi
  have hi_even : Even i := by
    rcases Nat.even_or_odd i with hev | ⟨r, rfl⟩
    · exact hev
    · exact absurd (PaperLib.Nat.chungGraham_two_mul_add_one n r) hne
  have hi2_even : Even (i + 2) := by
    rcases hi_even with ⟨r, rfl⟩
    exact ⟨r + 1, by omega⟩
  have hfib := fib_mul_goldenRatio_sq (i + 2)
  have hpow : (-goldenRatio) ^ (-((i + 2 : ℕ) : ℤ)) = goldenRatio ^ (-(i : ℤ) - 2) := by
    rw [neg_goldenRatio_zpow_neg_of_even hi2_even]
    congr 1
    omega
  rw [hpow] at hfib
  rw [mul_assoc, hfib, mul_sub]

/-- For every `0 < n`, `PaperLib.Real.cgGoldenResidual n` is strictly positive. -/
theorem cgGoldenResidual_pos {n : ℕ} (hn : 0 < n) : 0 < cgGoldenResidual n := by
  obtain ⟨r, hr⟩ := PaperLib.Nat.exists_cgDigit_pos_of_pos hn
  rw [cgGoldenResidual_def, Finsupp.sum]
  refine Finset.sum_pos' (fun i _ ↦ ?_) ⟨2 * r, ?_, ?_⟩
  · exact mul_nonneg (Nat.cast_nonneg _) (zpow_pos goldenRatio_pos _).le
  · rw [Finsupp.mem_support_iff]
    rw [PaperLib.Nat.cgDigit_def] at hr
    omega
  · rw [← PaperLib.Nat.cgDigit_def]
    exact mul_pos (by exact_mod_cast hr) (zpow_pos goldenRatio_pos _)

private lemma seqGoldenResidual_eq_sum_range {a : ℕ →₀ ℕ} {N : ℕ} (hsup : ∀ i, N ≤ i → a i = 0) :
    seqGoldenResidual a =
      ∑ i ∈ Finset.range N, (a i : ℝ) * goldenRatio ^ (-(i : ℤ) - 2) := by
  rw [seqGoldenResidual]
  refine Finsupp.sum_of_support_subset a ?_ _ (fun _ _ ↦ by simp)
  intro i hi
  rw [Finsupp.mem_support_iff] at hi
  rw [Finset.mem_range]
  by_contra! hle
  exact hi (hsup i hle)

private lemma shiftDown_iter_apply (k : ℕ) (a : ℕ →₀ ℕ) (i : ℕ) :
    (PaperLib.Nat.cgShiftDownSeq^[k] a) i = a (i + 2 * k) := by
  induction k generalizing i with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', PaperLib.Nat.cgShiftDownSeq_apply, ih]
    congr 1
    omega

private lemma isChungGrahamRep_shiftDown_iter {a : ℕ →₀ ℕ} (ha : PaperLib.Nat.IsChungGrahamRep a)
    (k : ℕ) : PaperLib.Nat.IsChungGrahamRep (PaperLib.Nat.cgShiftDownSeq^[k] a) := by
  induction k with
  | zero => exact ha
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact ih.shiftDown

private lemma sum_goldenRatio_zpow_neg_two_mul (t : ℕ) :
    ∑ r ∈ Finset.range (t + 1), goldenRatio ^ (-2 * (r : ℤ) - 2) =
      goldenRatio ^ (-1 : ℤ) - goldenRatio ^ (-2 * ((t + 1 : ℕ) : ℤ) - 1) := by
  have hstep : ∀ r : ℕ,
      goldenRatio ^ (-2 * (r : ℤ) - 2) =
        goldenRatio ^ (-2 * (r : ℤ) - 1) - goldenRatio ^ (-2 * ((r + 1 : ℕ) : ℤ) - 1) := by
    intro r
    have h := goldenRatio_zpow_add_two (-2 * (r : ℤ) - 3)
    have h1 : -2 * (r : ℤ) - 3 + 2 = -2 * (r : ℤ) - 1 := by omega
    have h2 : -2 * (r : ℤ) - 3 + 1 = -2 * (r : ℤ) - 2 := by omega
    have h3 : -2 * ((r + 1 : ℕ) : ℤ) - 1 = -2 * (r : ℤ) - 3 := by push_cast; omega
    rw [h1, h2] at h
    rw [h3]
    linarith
  have hsum := Finset.sum_range_sub' (fun r : ℕ ↦ goldenRatio ^ (-2 * (r : ℤ) - 1)) (t + 1)
  have hcongr : ∑ r ∈ Finset.range (t + 1), goldenRatio ^ (-2 * (r : ℤ) - 2) =
      ∑ r ∈ Finset.range (t + 1),
        (goldenRatio ^ (-2 * (r : ℤ) - 1) - goldenRatio ^ (-2 * ((r + 1 : ℕ) : ℤ) - 1)) :=
    Finset.sum_congr rfl fun r _ ↦ hstep r
  rw [hcongr, hsum]
  simp

private lemma seqGoldenResidual_shift_split {a : ℕ →₀ ℕ}
    {k N : ℕ} (hsup : ∀ i, 2 * k + N ≤ i → a i = 0) :
    seqGoldenResidual a =
      (∑ i ∈ Finset.range (2 * k), (a i : ℝ) * goldenRatio ^ (-(i : ℤ) - 2)) +
        goldenRatio ^ (-2 * (k : ℤ)) *
          seqGoldenResidual (PaperLib.Nat.cgShiftDownSeq^[k] a) := by
  let b := PaperLib.Nat.cgShiftDownSeq^[k] a
  have hb_sup : ∀ i, N ≤ i → b i = 0 := by
    intro i hi
    dsimp [b]
    rw [shiftDown_iter_apply]
    exact hsup (i + 2 * k) (by omega)
  have ha_eq := seqGoldenResidual_eq_sum_range hsup
  have hb_eq := seqGoldenResidual_eq_sum_range hb_sup
  rw [ha_eq, Finset.sum_range_add, hb_eq, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hpow : goldenRatio ^ (-((2 * k + i : ℕ) : ℤ) - 2) =
      goldenRatio ^ (-2 * (k : ℤ)) * goldenRatio ^ (-(i : ℤ) - 2) := by
    rw [← zpow_add₀ goldenRatio_ne_zero]
    congr 1
    push_cast
    omega
  have hval : a (2 * k + i) = b i := by
    dsimp [b]
    rw [shiftDown_iter_apply, add_comm]
  rw [hval, hpow]
  ring

private lemma seqGoldenResidual_lt_one_aux :
    ∀ m : ℕ, ∀ {a : ℕ →₀ ℕ}, PaperLib.Nat.IsChungGrahamRep a →
      (∀ i, 2 * m ≤ i → a i = 0) → seqGoldenResidual a < 1 := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro a ha hsup
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · have ha0 : a = 0 := Finsupp.ext fun i ↦ hsup i (Nat.zero_le i)
      subst ha0
      simp [seqGoldenResidual]
    · have hphi_pos : 0 < goldenRatio := goldenRatio_pos
      have hphi_lt1 : goldenRatio ^ (-2 : ℤ) < 1 := by
        have h : goldenRatio ^ (-2 : ℤ) < goldenRatio ^ (0 : ℤ) :=
          zpow_lt_zpow_right₀ one_lt_goldenRatio (by decide)
        simpa using h
      have ha0_le : a 0 ≤ 2 := ha.le_two 0
      rcases (by omega : a 0 = 0 ∨ a 0 = 1 ∨ a 0 = 2) with h0 | h1 | h2
      · have hsplit := seqGoldenResidual_shift_split (a := a) (k := 1) (N := 2 * (m - 1))
          (fun i hi ↦ hsup i (by omega))
        have hb_lt : seqGoldenResidual (PaperLib.Nat.cgShiftDownSeq^[1] a) < 1 := by
          refine ih (m - 1) (by omega) (isChungGrahamRep_shiftDown_iter ha 1) fun i hi ↦ ?_
          rw [shiftDown_iter_apply]
          exact hsup (i + 2 * 1) (by omega)
        have hpre : ∑ i ∈ Finset.range (2 * 1),
            (a i : ℝ) * goldenRatio ^ (-(i : ℤ) - 2) = 0 := by
          rw [sum_range_two_mul_of_odd_zero_real 1 _ fun r ↦ by
            rw [ha.apply_two_mul_add_one r, Nat.cast_zero, zero_mul]]
          simp [h0]
        rw [hsplit, hpre, zero_add]
        have hpow_pos : 0 < goldenRatio ^ (-2 * ((1 : ℕ) : ℤ)) := zpow_pos hphi_pos _
        have hmul_lt : goldenRatio ^ (-2 * ((1 : ℕ) : ℤ)) *
            seqGoldenResidual (PaperLib.Nat.cgShiftDownSeq^[1] a) <
            goldenRatio ^ (-2 * ((1 : ℕ) : ℤ)) * 1 :=
          mul_lt_mul_of_pos_left hb_lt hpow_pos
        have hpow_eq : goldenRatio ^ (-2 * ((1 : ℕ) : ℤ)) = goldenRatio ^ (-2 : ℤ) := by
          congr 1
        linarith
      · have hsplit := seqGoldenResidual_shift_split (a := a) (k := 1) (N := 2 * (m - 1))
          (fun i hi ↦ hsup i (by omega))
        have hb_lt : seqGoldenResidual (PaperLib.Nat.cgShiftDownSeq^[1] a) < 1 := by
          refine ih (m - 1) (by omega) (isChungGrahamRep_shiftDown_iter ha 1) fun i hi ↦ ?_
          rw [shiftDown_iter_apply]
          exact hsup (i + 2 * 1) (by omega)
        have hpre : ∑ i ∈ Finset.range (2 * 1),
            (a i : ℝ) * goldenRatio ^ (-(i : ℤ) - 2) = goldenRatio ^ (-2 : ℤ) := by
          rw [sum_range_two_mul_of_odd_zero_real 1 _ fun r ↦ by
            rw [ha.apply_two_mul_add_one r, Nat.cast_zero, zero_mul]]
          simp [h1]
        have hpow_pos : 0 < goldenRatio ^ (-2 : ℤ) := zpow_pos hphi_pos _
        have hsqrt5 : (2 : ℝ) < _root_.Real.sqrt 5 := by
          rw [_root_.Real.lt_sqrt (by norm_num)]
          norm_num
        have hphi_gt : (3 : ℝ) / 2 < goldenRatio := by
          rw [goldenRatio]
          linarith
        have h2phi2 : 2 * goldenRatio ^ (-2 : ℤ) < 1 := by
          rw [goldenRatio_zpow_neg_two]
          linarith
        have hpow_eq : goldenRatio ^ (-2 * ((1 : ℕ) : ℤ)) = goldenRatio ^ (-2 : ℤ) := by
          congr 1
        rw [hsplit, hpre, hpow_eq]
        nlinarith
      · have hex : ∃ t, 1 ≤ t ∧ a (2 * t) = 0 := ⟨m, hm, hsup (2 * m) le_rfl⟩
        classical
        set t := Nat.find hex
        have ht_spec : 1 ≤ t ∧ a (2 * t) = 0 := Nat.find_spec hex
        have ht_le : t ≤ m := Nat.find_min' hex ⟨hm, hsup (2 * m) le_rfl⟩
        have ht_one : ∀ r, 1 ≤ r → r < t → a (2 * r) = 1 := by
          intro r hr1 hrt
          have hne0 : a (2 * r) ≠ 0 := by
            intro hzr
            exact Nat.find_min hex hrt ⟨hr1, hzr⟩
          have hne2 : a (2 * r) ≠ 2 := by
            intro ht2
            obtain ⟨k, hk_even, h0k, hkr, hak⟩ :=
              ha.exists_zero_between ⟨0, rfl⟩ ⟨r, by omega⟩ h2 ht2 (by omega)
            rcases hk_even with ⟨s, rfl⟩
            rw [← two_mul] at hak
            exact Nat.find_min hex (by omega) ⟨by omega, hak⟩
          have hle2 := ha.le_two (2 * r)
          omega
        have hsplit := seqGoldenResidual_shift_split (a := a) (k := t + 1)
          (N := 2 * (m - (t + 1))) (fun i hi ↦ hsup i (by omega))
        have hb_lt : seqGoldenResidual (PaperLib.Nat.cgShiftDownSeq^[t + 1] a) < 1 := by
          refine ih (m - (t + 1)) (by omega) (isChungGrahamRep_shiftDown_iter ha (t + 1))
            fun i hi ↦ ?_
          rw [shiftDown_iter_apply]
          exact hsup (i + 2 * (t + 1)) (by omega)
        have hpre : ∑ i ∈ Finset.range (2 * (t + 1)),
            (a i : ℝ) * goldenRatio ^ (-(i : ℤ) - 2) =
              goldenRatio ^ (-2 : ℤ) +
                ∑ r ∈ Finset.range t, goldenRatio ^ (-2 * (r : ℤ) - 2) := by
          rw [sum_range_two_mul_of_odd_zero_real (t + 1) _ fun r ↦ by
            rw [ha.apply_two_mul_add_one r, Nat.cast_zero, zero_mul]]
          rw [Finset.sum_range_succ]
          have hterm_t : (a (2 * t) : ℝ) * goldenRatio ^ (-((2 * t : ℕ) : ℤ) - 2) = 0 := by
            rw [ht_spec.2, Nat.cast_zero, zero_mul]
          rw [hterm_t, add_zero]
          have hcongr : ∑ r ∈ Finset.range t,
              (a (2 * r) : ℝ) * goldenRatio ^ (-((2 * r : ℕ) : ℤ) - 2) =
              ∑ r ∈ Finset.range t,
                ((if r = 0 then goldenRatio ^ (-2 : ℤ) else 0) +
                  goldenRatio ^ (-2 * (r : ℤ) - 2)) := by
            refine Finset.sum_congr rfl fun r hr ↦ ?_
            rw [Finset.mem_range] at hr
            rcases Nat.eq_zero_or_pos r with rfl | hrpos
            · simp [h2, two_mul]
            · have hr1 := ht_one r hrpos hr
              have hexp : (-((2 * r : ℕ) : ℤ) - 2) = -2 * (r : ℤ) - 2 := by
                push_cast
                ring
              simp only [Nat.ne_of_gt hrpos, ↓reduceIte, zero_add, hr1, Nat.cast_one, one_mul,
                hexp]
          rw [hcongr, Finset.sum_add_distrib, Finset.sum_ite_eq',
            ite_eq_left (Finset.mem_range.mpr ht_spec.1)]
        have hpow_pos : 0 < goldenRatio ^ (-2 * ((t + 1 : ℕ) : ℤ)) := zpow_pos hphi_pos _
        have htail_lt : goldenRatio ^ (-2 * ((t + 1 : ℕ) : ℤ)) *
            seqGoldenResidual (PaperLib.Nat.cgShiftDownSeq^[t + 1] a) <
            goldenRatio ^ (-2 * (t : ℤ) - 2) := by
          have hmul := mul_lt_mul_of_pos_left hb_lt hpow_pos
          have hpow_eq : goldenRatio ^ (-2 * ((t + 1 : ℕ) : ℤ)) =
              goldenRatio ^ (-2 * (t : ℤ) - 2) := by
            congr 1
            push_cast
            omega
          linarith
        have hgeom := sum_goldenRatio_zpow_neg_two_mul t
        have hgeom_lt : ∑ r ∈ Finset.range (t + 1), goldenRatio ^ (-2 * (r : ℤ) - 2) <
            goldenRatio ^ (-1 : ℤ) := by
          have hpos_rem : 0 < goldenRatio ^ (-2 * ((t + 1 : ℕ) : ℤ) - 1) := zpow_pos hphi_pos _
          linarith
        have hsum_one : goldenRatio ^ (-2 : ℤ) + goldenRatio ^ (-1 : ℤ) = 1 := by
          rw [goldenRatio_zpow_neg_two, goldenRatio_zpow_neg_one]
          ring
        have hrange_split : ∑ r ∈ Finset.range (t + 1), goldenRatio ^ (-2 * (r : ℤ) - 2) =
            (∑ r ∈ Finset.range t, goldenRatio ^ (-2 * (r : ℤ) - 2)) +
              goldenRatio ^ (-2 * (t : ℤ) - 2) := by
          rw [Finset.sum_range_succ]
        linarith

/-- For every `0 < n`, `PaperLib.Real.cgGoldenResidual n` is strictly less than `1`. -/
theorem cgGoldenResidual_lt_one {n : ℕ} (hn : 0 < n) : cgGoldenResidual n < 1 := by
  have hn_lt : n < Nat.fib (2 * n + 2) := by
    rcases Nat.lt_or_ge n 2 with hn2 | hn2
    · obtain rfl : n = 1 := by omega
      decide
    · have hle : 2 * n + 2 ≤ Nat.fib (2 * n + 2) := Nat.le_fib_self (by omega)
      omega
  have hsup : ∀ i, 2 * n ≤ i → PaperLib.Nat.chungGraham n i = 0 :=
    PaperLib.Nat.support_lt_of_chungGrahamEval_lt_fib (by simpa using hn_lt)
  exact seqGoldenResidual_lt_one_aux n (PaperLib.Nat.isChungGrahamRep_chungGraham n) hsup

end PaperLib.Real

namespace PaperLib.Nat

open _root_.Nat

/-! ### Closed-form Beatty formula and comparison with iterated `Nat.fibSuccShift` -/

/-- Closed-form Beatty formula for the Chung–Graham double shift: for every `0 < n`,
`cgDoubleShift n = ⌊(n : ℝ) * Real.goldenRatio ^ 2⌋₊ + 1`. -/
theorem cgDoubleShift_eq_floor_add_one {n : ℕ} (hn : 0 < n) :
    cgDoubleShift n = ⌊(n : ℝ) * _root_.Real.goldenRatio ^ 2⌋₊ + 1 := by
  have hpos : 0 < cgDoubleShift n := cgDoubleShift_pos_iff.mpr hn
  have hmul := PaperLib.Real.natCast_mul_goldenRatio_sq_eq_cgDoubleShift_sub n
  have hr_pos := PaperLib.Real.cgGoldenResidual_pos hn
  have hr_lt := PaperLib.Real.cgGoldenResidual_lt_one hn
  have hfl : ⌊(n : ℝ) * _root_.Real.goldenRatio ^ 2⌋₊ = cgDoubleShift n - 1 := by
    rw [_root_.Nat.floor_eq_iff (mul_nonneg (_root_.Nat.cast_nonneg n) (sq_nonneg _)),
      _root_.Nat.cast_sub hpos, _root_.Nat.cast_one, hmul]
    exact ⟨by linarith, by linarith⟩
  omega

/-- `PaperLib.Nat.cgDoubleShift` is strictly monotone on `ℕ`. -/
theorem cgDoubleShift_strictMono : StrictMono cgDoubleShift := by
  intro m n hmn
  rcases _root_.Nat.eq_zero_or_pos m with rfl | hm
  · rw [cgDoubleShift_zero]
    exact cgDoubleShift_pos_iff.mpr hmn
  · have hn : 0 < n := lt_trans hm hmn
    rw [cgDoubleShift_eq_floor_add_one hm, cgDoubleShift_eq_floor_add_one hn]
    have hphi2 : 1 < _root_.Real.goldenRatio ^ 2 := by
      rw [_root_.Real.goldenRatio_sq]
      linarith [_root_.Real.one_lt_goldenRatio]
    have hlt : _root_.Beatty.natSeq (_root_.Real.goldenRatio ^ 2) m <
        _root_.Beatty.natSeq (_root_.Real.goldenRatio ^ 2) n :=
      _root_.Beatty.natSeq_strictMono hphi2 hmn
    rw [_root_.Beatty.natSeq_def, _root_.Beatty.natSeq_def] at hlt
    omega

/-- `PaperLib.Nat.cgDoubleShift` is injective on `ℕ`. -/
theorem cgDoubleShift_injective : Function.Injective cgDoubleShift :=
  cgDoubleShift_strictMono.injective

/-- Equality characterization for `PaperLib.Nat.cgDoubleShift`. -/
@[simp]
theorem cgDoubleShift_eq_iff {m n : ℕ} : cgDoubleShift m = cgDoubleShift n ↔ m = n :=
  cgDoubleShift_injective.eq_iff

/-- Strict inequality characterization for `PaperLib.Nat.cgDoubleShift`. -/
@[simp]
theorem cgDoubleShift_lt_iff {m n : ℕ} : cgDoubleShift m < cgDoubleShift n ↔ m < n :=
  cgDoubleShift_strictMono.lt_iff_lt

/-- Non-strict inequality characterization for `PaperLib.Nat.cgDoubleShift`. -/
@[simp]
theorem cgDoubleShift_le_iff {m n : ℕ} : cgDoubleShift m ≤ cgDoubleShift n ↔ m ≤ n :=
  cgDoubleShift_strictMono.le_iff_le

private lemma zeckendorf_evenMin_or_oddMin {n : ℕ} (hn : 0 < n) :
    (∃ k ∈ n.zeckendorf, Even k ∧ ∀ j ∈ n.zeckendorf, k ≤ j) ∨
      (∃ k ∈ n.zeckendorf, Odd k ∧ ∀ j ∈ n.zeckendorf, k ≤ j) := by
  have hne : n.zeckendorf ≠ [] := by
    intro hnil
    have hsum := sum_zeckendorf_fib n
    rw [hnil, List.map_nil, List.sum_nil] at hsum
    omega
  have hfs_ne : n.zeckendorf.toFinset.Nonempty := by
    cases h : n.zeckendorf with
    | nil => exact (hne h).elim
    | cons a t => exact ⟨a, by simp⟩
  set k : ℕ := n.zeckendorf.toFinset.min' hfs_ne
  have hk_mem : k ∈ n.zeckendorf := List.mem_toFinset.mp (Finset.min'_mem _ hfs_ne)
  have hk_min : ∀ j ∈ n.zeckendorf, k ≤ j :=
    fun j hj ↦ Finset.min'_le _ j (List.mem_toFinset.mpr hj)
  rcases _root_.Nat.even_or_odd k with hk_even | hk_odd
  · exact Or.inl ⟨k, hk_mem, hk_even, hk_min⟩
  · exact Or.inr ⟨k, hk_mem, hk_odd, hk_min⟩

/-- When `0 < n` and the smallest index in `n.zeckendorf` is even, `PaperLib.Nat.cgDoubleShift n`
equals the double Carlitz–Knuth Fibonacci successor shift `fibSuccShift (fibSuccShift n)`. -/
theorem cgDoubleShift_eq_fibSuccShift_two_of_evenMin {n : ℕ} (hn : 0 < n)
    (heven : ∃ k ∈ n.zeckendorf, Even k ∧ ∀ j ∈ n.zeckendorf, k ≤ j) :
    cgDoubleShift n = fibSuccShift (fibSuccShift n) := by
  have hmul := PaperLib.Real.natCast_mul_goldenRatio_sq_eq_fibSuccShift_sub n
  obtain ⟨hr_pos, hr_lt⟩ := PaperLib.Real.zeckendorfGoldenResidual_bounds_of_evenMin hn heven
  have hphi_inv : _root_.Real.goldenRatio ^ (-1 : ℤ) < 1 := by
    rw [zpow_neg_one]
    exact inv_lt_one_of_one_lt₀ _root_.Real.one_lt_goldenRatio
  have hs_pos : 0 < fibSuccShift (fibSuccShift n) :=
    lt_of_lt_of_le hn ((le_fibSuccShift n).trans (le_fibSuccShift (fibSuccShift n)))
  have hfl :
      ⌊(n : ℝ) * _root_.Real.goldenRatio ^ 2⌋₊ = fibSuccShift (fibSuccShift n) - 1 := by
    rw [_root_.Nat.floor_eq_iff (mul_nonneg (_root_.Nat.cast_nonneg n) (sq_nonneg _)),
      _root_.Nat.cast_sub hs_pos, _root_.Nat.cast_one, hmul]
    exact ⟨by linarith, by linarith⟩
  rw [cgDoubleShift_eq_floor_add_one hn, hfl]
  omega

/-- When `0 < n` and the smallest index in `n.zeckendorf` is odd, `PaperLib.Nat.cgDoubleShift n`
equals `fibSuccShift (fibSuccShift n) + 1`. -/
theorem cgDoubleShift_eq_fibSuccShift_two_add_one_of_oddMin {n : ℕ} (hn : 0 < n)
    (hodd : ∃ k ∈ n.zeckendorf, Odd k ∧ ∀ j ∈ n.zeckendorf, k ≤ j) :
    cgDoubleShift n = fibSuccShift (fibSuccShift n) + 1 := by
  have hmul := PaperLib.Real.natCast_mul_goldenRatio_sq_eq_fibSuccShift_sub n
  obtain ⟨hr_lo, hr_neg⟩ := PaperLib.Real.zeckendorfGoldenResidual_bounds_of_oddMin hn hodd
  have hphi_inv2 : _root_.Real.goldenRatio ^ (-2 : ℤ) < 1 := by
    have hlt : _root_.Real.goldenRatio ^ (-2 : ℤ) < _root_.Real.goldenRatio ^ (0 : ℤ) :=
      zpow_lt_zpow_right₀ _root_.Real.one_lt_goldenRatio (by decide)
    simpa using hlt
  have hfl : ⌊(n : ℝ) * _root_.Real.goldenRatio ^ 2⌋₊ = fibSuccShift (fibSuccShift n) := by
    rw [_root_.Nat.floor_eq_iff (mul_nonneg (_root_.Nat.cast_nonneg n) (sq_nonneg _)), hmul]
    exact ⟨by linarith, by linarith⟩
  rw [cgDoubleShift_eq_floor_add_one hn, hfl]

/-- For `0 < n`, `cgDoubleShift n = fibSuccShift (fibSuccShift n)` holds if and only if the
minimal index in `n.zeckendorf` is even. -/
theorem cgDoubleShift_eq_fibSuccShift_two_iff {n : ℕ} (hn : 0 < n) :
    cgDoubleShift n = fibSuccShift (fibSuccShift n) ↔
      ∃ k ∈ n.zeckendorf, Even k ∧ ∀ j ∈ n.zeckendorf, k ≤ j := by
  constructor
  · intro heq
    rcases zeckendorf_evenMin_or_oddMin hn with heven | hodd
    · exact heven
    · have h1 := cgDoubleShift_eq_fibSuccShift_two_add_one_of_oddMin hn hodd
      omega
  · exact cgDoubleShift_eq_fibSuccShift_two_of_evenMin hn

/-- For `0 < n`, `cgDoubleShift n = fibSuccShift (fibSuccShift n) + 1` holds if and only if the
minimal index in `n.zeckendorf` is odd. -/
theorem cgDoubleShift_eq_fibSuccShift_two_add_one_iff {n : ℕ} (hn : 0 < n) :
    cgDoubleShift n = fibSuccShift (fibSuccShift n) + 1 ↔
      ∃ k ∈ n.zeckendorf, Odd k ∧ ∀ j ∈ n.zeckendorf, k ≤ j := by
  constructor
  · intro heq
    rcases zeckendorf_evenMin_or_oddMin hn with heven | hodd
    · have h0 := cgDoubleShift_eq_fibSuccShift_two_of_evenMin hn heven
      omega
    · exact hodd
  · exact cgDoubleShift_eq_fibSuccShift_two_add_one_of_oddMin hn

-- Concrete separating example at `n = 2` (`2 = fib 3`, odd minimal Zeckendorf index `3`):
-- `cgDoubleShift 2 = 6 = fibSuccShift (fibSuccShift 2) + 1`.
example :
    cgDoubleShift 2 = 6 ∧ fibSuccShift (fibSuccShift 2) = 5 ∧
      cgDoubleShift 2 = fibSuccShift (fibSuccShift 2) + 1 := by
  have hcg : cgDoubleShift 2 = 6 := by
    rw [cgDoubleShift_eq_sum, chungGraham_two, Finsupp.sum_single_index (zero_mul _)]
    decide
  have hf3 : fib 3 = 2 := rfl
  have hf5 : fib 5 = 5 := rfl
  have hfs : fibSuccShift (fibSuccShift 2) = 5 := by
    rw [← hf3, fibSuccShift_fib (by decide), fibSuccShift_fib (by decide), hf5]
  exact ⟨hcg, hfs, by omega⟩

-- Concrete separating example at `n = 4` (`4 = fib 2 + fib 4`, even minimal Zeckendorf index `2`):
-- `cgDoubleShift 4 = 11 = fibSuccShift (fibSuccShift 4)`.
example :
    cgDoubleShift 4 = 11 ∧ fibSuccShift (fibSuccShift 4) = 11 ∧
      cgDoubleShift 4 = fibSuccShift (fibSuccShift 4) := by
  have hcg : cgDoubleShift 4 = 11 := by
    rw [cgDoubleShift_eq_sum, chungGraham_four,
      Finsupp.sum_add_index' (fun _ ↦ zero_mul _) (fun _ _ _ ↦ add_mul _ _ _),
      Finsupp.sum_single_index (zero_mul _), Finsupp.sum_single_index (zero_mul _)]
    decide
  have hz4 : zeckendorf 4 = [4, 2] := by
    have hrep : ([4, 2] : List ℕ).IsZeckendorfRep := by
      simp [List.isZeckendorfRep_cons_iff]
    have hsum : ([4, 2].map fib).sum = 4 := by decide
    rw [← hsum]
    exact zeckendorf_sum_fib hrep
  have hfs : fibSuccShift (fibSuccShift 4) = 11 := by
    rw [fibSuccShift_def, zeckendorf_fibSuccShift, hz4]
    decide
  exact ⟨hcg, hfs, by omega⟩

end PaperLib.Nat

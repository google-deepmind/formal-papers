module

public import PaperLib.Algebra.ContinuedFractions.Comparison
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Minkowski's Question-Mark Function

Defines Minkowski's question-mark function `Real.minkowskiQuestionMark : ℝ → ℝ` via the
Denjoy–Salem alternating dyadic series on `[0, 1]` using the canonical Gauss-map continued-fraction
digits `GenContFract.cfDigit`, extended by `0` on `(-∞, 0]` and by `1` on `[1, ∞)`.

## Main declarations

- **Definition & basic values**: `Real.minkowskiQuestionMark`, `Real.minkowskiQuestionMark_def`,
  `Real.minkowskiQuestionMark_of_nonpos`, `Real.minkowskiQuestionMark_of_one_le`,
  `Real.minkowskiQuestionMark_zero`, `Real.minkowskiQuestionMark_one`,
  `Real.minkowskiQuestionMark_eq_tsum_of_irrational`.
- **Finite continued fractions & cylinder increments**: `Real.minkowskiQuestionMark_finEvalList`,
  `Real.minkowskiQuestionMark_finEvalInt`, `Real.minkowskiQuestionMark_finEvalInt_update_succ_sub`,
  `Real.abs_minkowskiQuestionMark_finEvalInt_update_succ_sub`,
  `Real.minkowskiQuestionMark_finEvalInt_update_add_sub`.
- **Functional equations**: `Real.minkowskiQuestionMark_gaussBranch`,
  `Real.minkowskiQuestionMark_inv_add_one`, `Real.minkowskiQuestionMark_div_add_one`,
  `Real.minkowskiQuestionMark_one_sub`.
- **Cylinder bracketing, strict monotonicity & continuity**:
  `Real.minkowskiQuestionMark_mem_Ioo_of_even`, `Real.minkowskiQuestionMark_mem_Ioo_of_odd`,
  `Real.minkowskiQuestionMark_sub_finEvalInt_bounds`, `Real.strictMonoOn_minkowskiQuestionMark`,
  `Real.minkowskiQuestionMark_monotone`, `Real.minkowskiQuestionMark_mem_Icc`,
  `Real.minkowskiQuestionMark_continuousOn`.
- **Witnesses**: `Real.minkowskiQuestionMark_rat_witness`,
  `Real.minkowskiQuestionMark_golden_ratio_witness`.

## References

* Dmitry Gayfulin, *On the derivative of the Minkowski question-mark function*, arXiv:2107.00461
  (2021) (source licensed under CC0 1.0).
-/

public section

open Filter Finset GenContFract Set Topology

namespace Real

/-- The `k`-th term of the Denjoy–Salem series for `x`: zero once `cfDigit x (k + 1) = 0`, and
`(-1)^k / 2^(∑_{i=0}^k cfDigit x (i + 1) - 1)` otherwise. -/
private noncomputable def minkowskiTerm (x : ℝ) (k : ℕ) : ℝ :=
  if cfDigit x (k + 1) = 0 then 0
  else (-1 : ℝ) ^ k / (2 : ℝ) ^ ((∑ i ∈ range (k + 1), cfDigit x (i + 1)) - 1)

/-- Minkowski's question-mark function `?(x)`, defined on `(0, 1)` by the Denjoy–Salem alternating
dyadic series over canonical continued-fraction partial quotients `GenContFract.cfDigit`, extended
by `0` for `x ≤ 0` and by `1` for `1 ≤ x`. -/
noncomputable def minkowskiQuestionMark (x : ℝ) : ℝ :=
  if x ≤ 0 then 0
  else if 1 ≤ x then 1
  else ∑' k : ℕ, if cfDigit x (k + 1) = 0 then 0
    else (-1 : ℝ) ^ k / (2 : ℝ) ^ ((∑ i ∈ range (k + 1), cfDigit x (i + 1)) - 1)

/-- Definitional unfolding of `Real.minkowskiQuestionMark`. -/
theorem minkowskiQuestionMark_def (x : ℝ) :
    minkowskiQuestionMark x =
      if x ≤ 0 then 0
      else if 1 ≤ x then 1
      else ∑' k : ℕ, if cfDigit x (k + 1) = 0 then 0
        else (-1 : ℝ) ^ k / (2 : ℝ) ^ ((∑ i ∈ range (k + 1), cfDigit x (i + 1)) - 1) := by
  rfl

private lemma minkowskiQuestionMark_eq_tsum_term {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    minkowskiQuestionMark x = ∑' k : ℕ, minkowskiTerm x k := by
  rw [minkowskiQuestionMark_def, ite_eq_right_iff.mpr (fun h ↦ (not_le.mpr hx0 h).elim),
    ite_eq_right_iff.mpr (fun h ↦ (not_le.mpr hx1 h).elim)]
  rfl

/-- `minkowskiQuestionMark x = 0` for all `x ≤ 0`. -/
@[simp] theorem minkowskiQuestionMark_of_nonpos {x : ℝ} (hx : x ≤ 0) :
    minkowskiQuestionMark x = 0 := by
  rw [minkowskiQuestionMark_def, ite_eq_left_iff.mpr (fun h ↦ (h hx).elim)]

/-- `minkowskiQuestionMark x = 1` for all `1 ≤ x`. -/
@[simp] theorem minkowskiQuestionMark_of_one_le {x : ℝ} (hx : 1 ≤ x) :
    minkowskiQuestionMark x = 1 := by
  rw [minkowskiQuestionMark_def, ite_eq_right_iff.mpr (fun h ↦ by linarith),
    ite_eq_left_iff.mpr (fun h ↦ (h hx).elim)]

/-- `minkowskiQuestionMark 0 = 0`. -/
@[grind =] theorem minkowskiQuestionMark_zero : minkowskiQuestionMark 0 = 0 :=
  minkowskiQuestionMark_of_nonpos le_rfl

/-- `minkowskiQuestionMark 1 = 1`. -/
@[grind =] theorem minkowskiQuestionMark_one : minkowskiQuestionMark 1 = 1 :=
  minkowskiQuestionMark_of_one_le le_rfl

/-! ### Private Helpers: Digit Termination, Summability, and Gauss-Branch Reduction -/

private lemma iterate_gaussMap_zero (j : ℕ) : gaussMap^[j] (0 : ℝ) = 0 := by
  induction j with
  | zero => rfl
  | succ j ih => rw [Function.iterate_succ_apply', ih, gaussMap_zero]

private lemma cfDigit_eq_zero_of_iterate_eq_zero {x : ℝ} {n : ℕ}
    (h0 : gaussMap^[n] x = 0) {k : ℕ} (hk : n ≤ k) : cfDigit x (k + 1) = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [cfDigit_succ, add_comm n m, Function.iterate_add_apply, h0, iterate_gaussMap_zero,
    gaussDigit_zero]
  rfl

private lemma cfDigit_zero_of_lt_zero {x : ℝ} (hx : x ∈ Ico (0 : ℝ) 1) {j k : ℕ}
    (hj : cfDigit x (j + 1) = 0) (hjk : j ≤ k) : cfDigit x (k + 1) = 0 := by
  have hpos : ¬ 0 < gaussMap^[j] x := by rw [← one_le_cfDigit_succ_iff hx j]; omega
  exact cfDigit_eq_zero_of_iterate_eq_zero
    (le_antisymm (not_lt.mp hpos) (iterate_gaussMap_mem_Ico hx j).1) hjk

private lemma le_sum_cfDigit_of_ne_zero {x : ℝ} (hx : x ∈ Ico (0 : ℝ) 1) {k : ℕ}
    (hk : cfDigit x (k + 1) ≠ 0) :
    k + 1 ≤ ∑ i ∈ range (k + 1), cfDigit x (i + 1) := by
  calc
    k + 1 = ∑ _i ∈ range (k + 1), (1 : ℕ) := by simp
    _ ≤ ∑ i ∈ range (k + 1), cfDigit x (i + 1) :=
      Finset.sum_le_sum fun i hi ↦ by
        by_contra h
        exact hk (cfDigit_zero_of_lt_zero hx (by omega)
          (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)))

private lemma norm_minkowskiTerm_le {x : ℝ} (hx : x ∈ Ico (0 : ℝ) 1) (k : ℕ) :
    ‖minkowskiTerm x k‖ ≤ ((1 : ℝ) / 2) ^ k := by
  rw [minkowskiTerm]
  split_ifs with h0
  · simp only [norm_zero]; positivity
  · have hsum : k ≤ (∑ i ∈ range (k + 1), cfDigit x (i + 1)) - 1 := by
      have := le_sum_cfDigit_of_ne_zero hx h0; omega
    have hpow : (0 : ℝ) < (2 : ℝ) ^ ((∑ i ∈ range (k + 1), cfDigit x (i + 1)) - 1) := by
      positivity
    rw [Real.norm_eq_abs, abs_div, abs_pow, abs_neg, abs_one, one_pow, abs_of_pos hpow,
      one_div_pow]
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) hsum)

private lemma summable_minkowskiTerm {x : ℝ} (hx : x ∈ Ico (0 : ℝ) 1) :
    Summable (minkowskiTerm x) :=
  Summable.of_norm_bounded summable_geometric_two (norm_minkowskiTerm_le hx)

private lemma two_pow_eq_two_mul_pred {n : ℕ} (hn : 1 ≤ n) :
    (2 : ℝ) ^ n = 2 * (2 : ℝ) ^ (n - 1) := by
  cases n with
  | zero => omega
  | succ m => simp [pow_succ]; ring

private lemma minkowskiTerm_gaussBranch (b : ℕ) (hb : 1 ≤ b) {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y < 1) :
    minkowskiTerm (gaussBranch (b : ℝ) y) 0 = 1 / (2 : ℝ) ^ (b - 1) ∧
    ∀ k : ℕ, minkowskiTerm (gaussBranch (b : ℝ) y) (k + 1) =
      -(minkowskiTerm y k) / (2 : ℝ) ^ b := by
  have hd1 : cfDigit (gaussBranch (b : ℝ) y) 1 = b := by
    rw [cfDigit_succ, Function.iterate_zero_apply,
      show gaussDigit (gaussBranch (b : ℝ) y) = (b : ℤ) by
        simpa using gaussDigit_gaussBranch (b : ℤ) hy0 hy1]
    exact Int.toNat_natCast b
  have hshift : ∀ k : ℕ, cfDigit (gaussBranch (b : ℝ) y) (k + 2) = cfDigit y (k + 1) := fun k ↦ by
    rw [← cfDigit_gaussMap, show gaussMap (gaussBranch (b : ℝ) y) = y by
      simpa using gaussMap_gaussBranch (b : ℤ) hy0 hy1]
  refine ⟨by rw [minkowskiTerm, ite_eq_right_iff.mpr (by rw [hd1]; omega),
    Finset.sum_range_one, hd1, pow_zero], fun k ↦ ?_⟩
  rw [minkowskiTerm, minkowskiTerm, hshift k]
  split_ifs with hk0
  · simp
  · have hsum : ∑ i ∈ range (k + 2), cfDigit (gaussBranch (b : ℝ) y) (i + 1) =
        b + ∑ i ∈ range (k + 1), cfDigit y (i + 1) := by
      rw [Finset.sum_range_succ', add_comm, hd1]
      exact congrArg (b + ·) (Finset.sum_congr rfl fun i _ ↦ hshift i)
    have hpos_y : 1 ≤ ∑ i ∈ range (k + 1), cfDigit y (i + 1) :=
      le_trans (Nat.succ_le_succ (Nat.zero_le k)) (le_sum_cfDigit_of_ne_zero ⟨hy0, hy1⟩ hk0)
    have hexp : b + (∑ i ∈ range (k + 1), cfDigit y (i + 1)) - 1 =
        b + ((∑ i ∈ range (k + 1), cfDigit y (i + 1)) - 1) := by omega
    rw [hsum, hexp, pow_add, pow_succ]
    ring

private lemma minkowskiQuestionMark_inv_nat {b : ℕ} (hb : 2 ≤ b) :
    minkowskiQuestionMark ((b : ℝ)⁻¹) = 1 / (2 : ℝ) ^ (b - 1) := by
  have hx0 : 0 < gaussBranch (b : ℝ) 0 := by rw [gaussBranch_zero_right]; positivity
  have hx1 : gaussBranch (b : ℝ) 0 < 1 := by
    rw [gaussBranch_zero_right, inv_lt_one_iff₀]; right; exact_mod_cast hb
  have h0 := minkowskiTerm_gaussBranch b (by omega) le_rfl (by norm_num : (0 : ℝ) < 1)
  rw [← gaussBranch_zero_right, minkowskiQuestionMark_eq_tsum_term hx0 hx1]
  rw [tsum_eq_single 0 fun k hk ↦ ?_, h0.1]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
  rw [h0.2 m, minkowskiTerm, cfDigit_succ, iterate_gaussMap_zero, gaussDigit_zero]
  simp

/-! ### Functional Equations -/

/-- **Gauss-branch shift identity**: for any integer `b ≥ 1` and `y ∈ [0, 1]`,
`?((b + y)⁻¹) = (1 - ?(y) / 2) / 2 ^ (b - 1)`. -/
theorem minkowskiQuestionMark_gaussBranch {b : ℕ} (hb : 1 ≤ b) {y : ℝ}
    (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    minkowskiQuestionMark (gaussBranch (b : ℝ) y) =
      (1 - minkowskiQuestionMark y / 2) / (2 : ℝ) ^ (b - 1) := by
  rcases eq_or_lt_of_le hy1 with rfl | hy1'
  · rw [minkowskiQuestionMark_one, gaussBranch_eq_inv,
      show ((b : ℝ) + 1)⁻¹ = ((b + 1 : ℕ) : ℝ)⁻¹ by push_cast; rfl,
      minkowskiQuestionMark_inv_nat (by omega), Nat.add_sub_cancel, two_pow_eq_two_mul_pred hb]
    ring
  · rcases eq_or_lt_of_le hy0 with rfl | hy0'
    · rw [minkowskiQuestionMark_zero, zero_div, sub_zero, gaussBranch_zero_right]
      rcases eq_or_lt_of_le hb with rfl | hb2
      · simp
      · exact minkowskiQuestionMark_inv_nat hb2
    · have hbR : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
      have hx0 : 0 < gaussBranch (b : ℝ) y := by rw [gaussBranch_eq_inv]; positivity
      have hx1 : gaussBranch (b : ℝ) y < 1 := by
        rw [gaussBranch_eq_inv, inv_lt_one_iff₀]; right; linarith
      have hterm := minkowskiTerm_gaussBranch b hb hy0 hy1'
      have hsumx := summable_minkowskiTerm ⟨hx0.le, hx1⟩
      rw [minkowskiQuestionMark_eq_tsum_term hx0 hx1, minkowskiQuestionMark_eq_tsum_term hy0' hy1',
        hsumx.tsum_eq_zero_add, hterm.1]
      have htail : ∑' k, minkowskiTerm (gaussBranch (b : ℝ) y) (k + 1) =
          -(∑' k, minkowskiTerm y k) / (2 : ℝ) ^ b := by
        simp_rw [hterm.2, neg_div]; rw [tsum_neg, tsum_div_const]
      rw [htail, two_pow_eq_two_mul_pred hb]
      ring

/-- Functional equation `?(1 / (x + 1)) = 1 - ?(x) / 2` for `x ∈ [0, 1]`. -/
theorem minkowskiQuestionMark_inv_add_one {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    minkowskiQuestionMark (1 / (x + 1)) = 1 - minkowskiQuestionMark x / 2 := by
  have h := minkowskiQuestionMark_gaussBranch (b := 1) le_rfl hx0 hx1
  rwa [gaussBranch_eq_inv, Nat.cast_one, Nat.sub_self, pow_zero, div_one, add_comm, ← one_div] at h

/-- Functional equation `?(x / (x + 1)) = ?(x) / 2` for `x ∈ [0, 1]`. -/
theorem minkowskiQuestionMark_div_add_one {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    minkowskiQuestionMark (x / (x + 1)) = minkowskiQuestionMark x / 2 := by
  rcases eq_or_lt_of_le hx0 with rfl | hx0'
  · simp
  · rcases eq_or_lt_of_le hx1 with rfl | hx1'
    · rw [show (1 : ℝ) / (1 + 1) = ((2 : ℕ) : ℝ)⁻¹ by norm_num,
        minkowskiQuestionMark_inv_nat le_rfl]
      norm_num
    · have ha1 : 1 ≤ cfDigit x 1 := (one_le_cfDigit_succ_iff ⟨hx0, hx1'⟩ 0).mpr hx0'
      have hx_gb : x = gaussBranch (cfDigit x 1 : ℝ) (gaussMap x) := by
        rw [show (cfDigit x 1 : ℝ) = (gaussDigit x : ℝ) by
          simpa using cfDigit_succ_cast_real ⟨hx0, hx1'⟩ 0, gaussBranch_gaussDigit_gaussMap]
      have hdiv_gb : x / (x + 1) = gaussBranch ((cfDigit x 1 + 1 : ℕ) : ℝ) (gaussMap x) := by
        have hpos : (cfDigit x 1 : ℝ) + gaussMap x ≠ 0 := by
          have := gaussMap_nonneg x; have : (1 : ℝ) ≤ (cfDigit x 1 : ℝ) := by exact_mod_cast ha1
          linarith
        conv_lhs => rw [hx_gb, gaussBranch_eq_inv]
        rw [gaussBranch_eq_inv, Nat.cast_add, Nat.cast_one]
        field_simp [hpos, (by linarith : x + 1 ≠ 0)]; ring
      have hgm := gaussMap_mem_Icc x
      rw [hdiv_gb, minkowskiQuestionMark_gaussBranch (by omega) hgm.1 hgm.2]
      conv_rhs => rw [hx_gb]
      rw [minkowskiQuestionMark_gaussBranch ha1 hgm.1 hgm.2, Nat.add_sub_cancel,
        two_pow_eq_two_mul_pred ha1]
      ring

/-- Symmetry identity `?(1 - x) = 1 - ?(x)` for all `x ∈ [0, 1]`. -/
theorem minkowskiQuestionMark_one_sub {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    minkowskiQuestionMark (1 - x) = 1 - minkowskiQuestionMark x := by
  rcases eq_or_lt_of_le hx0 with rfl | hx0'
  · simp
  · rcases eq_or_lt_of_le hx1 with rfl | hx1'
    · simp
    · rcases le_total x (1 / 2) with hle | hge
      · set y : ℝ := x / (1 - x)
        have hy0 : 0 ≤ y := div_nonneg hx0 (by linarith)
        have hy1 : y ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
        have hx_eq : x = y / (y + 1) := by dsimp [y]; field_simp [(by linarith : 1 - x ≠ 0)]; ring
        have h1x_eq : 1 - x = 1 / (y + 1) := by
          dsimp [y]; field_simp [(by linarith : 1 - x ≠ 0)]; ring
        rw [h1x_eq, minkowskiQuestionMark_inv_add_one hy0 hy1,
          hx_eq, minkowskiQuestionMark_div_add_one hy0 hy1]
      · set y : ℝ := (1 - x) / x
        have hy0 : 0 ≤ y := div_nonneg (by linarith) hx0
        have hy1 : y ≤ 1 := (div_le_one hx0').mpr (by linarith)
        have hx_eq : x = 1 / (y + 1) := by dsimp [y]; field_simp [hx0'.ne']; ring
        have h1x_eq : 1 - x = y / (y + 1) := by dsimp [y]; field_simp [hx0'.ne']; ring
        rw [h1x_eq, minkowskiQuestionMark_div_add_one hy0 hy1,
          hx_eq, minkowskiQuestionMark_inv_add_one hy0 hy1]
        ring

/-! ### Denjoy–Salem Series on Irrationals and Exact Finite Continued-Fraction Formulas -/

/-- **Denjoy–Salem series** for irrational `x ∈ (0, 1)`:
`?(x) = ∑' k, (-1)^k / 2^(∑_{i=0}^k cfDigit x (i + 1) - 1)`. -/
theorem minkowskiQuestionMark_eq_tsum_of_irrational {x : ℝ}
    (hx0 : 0 < x) (hx1 : x < 1) (hirr : Irrational x) :
    minkowskiQuestionMark x =
      ∑' k : ℕ, (-1 : ℝ) ^ k / (2 : ℝ) ^ ((∑ i ∈ range (k + 1), cfDigit x (i + 1)) - 1) := by
  rw [minkowskiQuestionMark_eq_tsum_term hx0 hx1]
  refine tsum_congr fun k ↦ ?_
  have hd := (irrational_iff_forall_one_le_cfDigit ⟨hx0.le, hx1⟩).mp hirr (k + 1) (by omega)
  rw [minkowskiTerm, ite_eq_right_iff.mpr (by omega)]

private lemma finEvalList_mem_Icc_of_pos {l : List ℕ} (hl : ∀ b ∈ l, 1 ≤ b) :
    0 ≤ finEvalList 0 l ∧ finEvalList 0 l ≤ 1 := by
  have hnn : ∀ {u : List ℕ}, (∀ b ∈ u, 1 ≤ b) → 0 ≤ finEvalList 0 u := fun {u} hu ↦ by
    rw [finEvalList_def, Int.cast_zero, zero_add]
    exact finEvalTail_nonneg fun c hc ↦ by
      rcases List.mem_map.mp hc with ⟨n, hn, rfl⟩
      exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one (hu n hn)
  refine ⟨hnn hl, ?_⟩
  cases l with
  | nil => simp
  | cons c tail =>
    rw [finEvalList_cons, Int.cast_zero, zero_add]
    refine inv_le_one_of_one_le₀ ?_
    rw [finEvalList_eq_add, Int.cast_natCast]
    have hc1 : (1 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hl c (by simp)
    linarith [hnn (u := tail) fun d hd ↦ hl d (by simp [hd])]

/-- Evaluation of `minkowskiQuestionMark` on any finite simple continued fraction
`[0; l₀, l₁, …, l_{t-1}]` with all partial quotients `≥ 1` (including trailing `1`s):
`?(finEvalList 0 l) = ∑ k ∈ range l.length, (-1)^k / 2^(∑_{i=0}^k l[i] - 1)`. -/
theorem minkowskiQuestionMark_finEvalList :
    ∀ {l : List ℕ}, (∀ b ∈ l, 1 ≤ b) →
      minkowskiQuestionMark (finEvalList 0 l) =
        ∑ k ∈ range l.length,
          (-1 : ℝ) ^ k / (2 : ℝ) ^ ((∑ i ∈ range (k + 1), l.getD i 0) - 1)
  | [], _ => by simp
  | b :: rest, hl => by
    have hb : 1 ≤ b := hl b (by simp)
    have hrest : ∀ c ∈ rest, 1 ≤ c := fun c hc ↦ hl c (by simp [hc])
    have hy := finEvalList_mem_Icc_of_pos hrest
    have hgb : finEvalList 0 (b :: rest) = gaussBranch (b : ℝ) (finEvalList 0 rest) := by
      rw [finEvalList_cons, Int.cast_zero, zero_add, finEvalList_eq_add, gaussBranch_eq_inv,
        Int.cast_natCast]
    rw [hgb, minkowskiQuestionMark_gaussBranch hb hy.1 hy.2,
      minkowskiQuestionMark_finEvalList hrest, List.length_cons, Finset.sum_range_succ']
    have hterm0 : (-1 : ℝ) ^ 0 / (2 : ℝ) ^ ((∑ i ∈ range (0 + 1), (b :: rest).getD i 0) - 1) =
        1 / (2 : ℝ) ^ (b - 1) := by simp
    rw [hterm0, sub_div, Finset.sum_div, Finset.sum_div, add_comm, sub_eq_add_neg,
      ← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hklt : k < rest.length := Finset.mem_range.mp hk
    have hsum : ∑ i ∈ range (k + 2), (b :: rest).getD i 0 =
        b + ∑ i ∈ range (k + 1), rest.getD i 0 := by
      rw [Finset.sum_range_succ']; simp [add_comm]
    have hpos : 1 ≤ ∑ i ∈ range (k + 1), rest.getD i 0 := by
      have h0 : 1 ≤ rest.getD 0 0 := by
        cases rest with
        | nil => simp at hklt
        | cons c tail => simpa using hrest c (by simp)
      exact le_trans h0 (Finset.single_le_sum (f := fun i ↦ rest.getD i 0)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr (Nat.succ_pos k)))
    have hexp : b + ∑ i ∈ range (k + 1), rest.getD i 0 - 1 =
        (b - 1) + 1 + ((∑ i ∈ range (k + 1), rest.getD i 0) - 1) := by omega
    rw [hsum, hexp, pow_add, pow_add, pow_one, pow_succ]
    ring

/-- Evaluation of `minkowskiQuestionMark` on `finEvalInt 0 a t` (`a j ≥ 1` for `1 ≤ j ≤ t`):
`?(finEvalInt 0 a t) = ∑ k ∈ range t, (-1)^k / 2^(∑_{i=0}^k a(i+1) - 1)`. -/
theorem minkowskiQuestionMark_finEvalInt {a : ℕ → ℕ} {t : ℕ}
    (ha : ∀ j, 1 ≤ j → j ≤ t → 1 ≤ a j) :
    minkowskiQuestionMark (finEvalInt 0 a t) =
      ∑ k ∈ range t, (-1 : ℝ) ^ k / (2 : ℝ) ^ ((∑ i ∈ range (k + 1), a (i + 1)) - 1) := by
  rw [finEvalInt_def, minkowskiQuestionMark_finEvalList]
  · simp only [List.length_map, List.length_range]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkt : k < t := Finset.mem_range.mp hk
    congr 2; congr 1
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hit : i < t := by rw [Finset.mem_range] at hi; omega
    simp [List.getD_eq_getElem?_getD, hit]
  · intro b hb
    rcases List.mem_map.mp hb with ⟨i, hi, rfl⟩
    exact ha (i + 1) (by omega) (by rw [List.mem_range] at hi; omega)

/-- Exact signed increment of `minkowskiQuestionMark` when increasing the last partial quotient
`a t` by `m`:
`?(finEvalInt 0 (update a t (a t + m)) t) - ?(finEvalInt 0 a t) =
  (-1)^t * (1 - 1 / 2^m) / 2^(∑_{i=0}^{t-1} a(i+1) - 1)`. -/
theorem minkowskiQuestionMark_finEvalInt_update_add_sub {a : ℕ → ℕ} {t : ℕ}
    (ht : 1 ≤ t) (ha : ∀ j, 1 ≤ j → j ≤ t → 1 ≤ a j) (m : ℕ) :
    minkowskiQuestionMark (finEvalInt 0 (Function.update a t (a t + m)) t) -
        minkowskiQuestionMark (finEvalInt 0 a t) =
      (-1 : ℝ) ^ t * (1 - 1 / (2 : ℝ) ^ m) /
        (2 : ℝ) ^ ((∑ i ∈ range t, a (i + 1)) - 1) := by
  have ha' : ∀ j, 1 ≤ j → j ≤ t → 1 ≤ Function.update a t (a t + m) j := fun j hj1 hjt ↦ by
    by_cases h : j = t
    · subst h; rw [Function.update_self]; have := ha j hj1 hjt; omega
    · rw [Function.update_of_ne h]; exact ha j hj1 hjt
  rw [minkowskiQuestionMark_finEvalInt ha', minkowskiQuestionMark_finEvalInt ha]
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' ht
  rw [Finset.sum_range_succ (f := fun k ↦ (-1 : ℝ) ^ k /
      (2 : ℝ) ^ ((∑ i ∈ range (k + 1), Function.update a (r + 1) (a (r + 1) + m) (i + 1)) - 1)),
    Finset.sum_range_succ (f := fun k ↦ (-1 : ℝ) ^ k /
      (2 : ℝ) ^ ((∑ i ∈ range (k + 1), a (i + 1)) - 1))]
  have hpref : ∑ k ∈ range r, (-1 : ℝ) ^ k /
      (2 : ℝ) ^ ((∑ i ∈ range (k + 1), Function.update a (r + 1) (a (r + 1) + m) (i + 1)) - 1) =
      ∑ k ∈ range r, (-1 : ℝ) ^ k / (2 : ℝ) ^ ((∑ i ∈ range (k + 1), a (i + 1)) - 1) := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkr : k < r := Finset.mem_range.mp hk
    congr 2; congr 1
    exact Finset.sum_congr rfl fun i hi ↦
      Function.update_of_ne (by rw [Finset.mem_range] at hi; omega) _ a
  rw [hpref, add_sub_add_left_eq_sub]
  have hlast_sum : ∑ i ∈ range (r + 1), Function.update a (r + 1) (a (r + 1) + m) (i + 1) =
      (∑ i ∈ range (r + 1), a (i + 1)) + m := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Function.update_self,
      Finset.sum_congr rfl fun i hi ↦
        Function.update_of_ne (by rw [Finset.mem_range] at hi; omega) _ a]
    omega
  have hSpos : 1 ≤ ∑ i ∈ range (r + 1), a (i + 1) :=
    le_trans (ha (r + 1) (by omega) le_rfl) (Finset.single_le_sum (f := fun i ↦ a (i + 1))
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr (Nat.lt_succ_self r)))
  have hexp : (∑ i ∈ range (r + 1), a (i + 1)) + m - 1 =
      ((∑ i ∈ range (r + 1), a (i + 1)) - 1) + m := by omega
  rw [hlast_sum, hexp, pow_add, pow_succ]
  have h2m : (2 : ℝ) ^ m ≠ 0 := by positivity
  have h2S : (2 : ℝ) ^ ((∑ i ∈ range (r + 1), a (i + 1)) - 1) ≠ 0 := by positivity
  field_simp [h2m, h2S]
  ring

/-- Exact signed increment of `minkowskiQuestionMark` across the `t`-th continued-fraction
cylinder:
`?(finEvalInt 0 (update a t (a t + 1)) t) - ?(finEvalInt 0 a t) =
  (-1)^t / 2^(∑_{i=0}^{t-1} a(i+1))`. -/
theorem minkowskiQuestionMark_finEvalInt_update_succ_sub {a : ℕ → ℕ} {t : ℕ}
    (ht : 1 ≤ t) (ha : ∀ j, 1 ≤ j → j ≤ t → 1 ≤ a j) :
    minkowskiQuestionMark (finEvalInt 0 (Function.update a t (a t + 1)) t) -
        minkowskiQuestionMark (finEvalInt 0 a t) =
      (-1 : ℝ) ^ t / (2 : ℝ) ^ (∑ i ∈ range t, a (i + 1)) := by
  rw [minkowskiQuestionMark_finEvalInt_update_add_sub ht ha 1]
  have hSpos : 1 ≤ ∑ i ∈ range t, a (i + 1) :=
    le_trans (ha 1 le_rfl ht) (Finset.single_le_sum (f := fun i ↦ a (i + 1))
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr (by omega)))
  rw [two_pow_eq_two_mul_pred hSpos, pow_one]
  ring

/-- Exact absolute image length of the `t`-th continued-fraction cylinder under
`minkowskiQuestionMark`:
`|?(finEvalInt 0 (update a t (a t + 1)) t) - ?(finEvalInt 0 a t)| =
  1 / 2^(∑_{i=0}^{t-1} a(i+1))`. -/
theorem abs_minkowskiQuestionMark_finEvalInt_update_succ_sub {a : ℕ → ℕ} {t : ℕ}
    (ht : 1 ≤ t) (ha : ∀ j, 1 ≤ j → j ≤ t → 1 ≤ a j) :
    |minkowskiQuestionMark (finEvalInt 0 (Function.update a t (a t + 1)) t) -
        minkowskiQuestionMark (finEvalInt 0 a t)| =
      1 / (2 : ℝ) ^ (∑ i ∈ range t, a (i + 1)) := by
  rw [minkowskiQuestionMark_finEvalInt_update_succ_sub ht ha, abs_div, abs_pow, abs_neg, abs_one,
    one_pow, abs_of_pos (by positivity)]

/-! ### Alternating-Tail Bounds and Cylinder Bracketing -/

private lemma alternating_tail_bounds {s : ℕ → ℕ}
    (hs0 : 1 ≤ s 0) (hs : ∀ j, s j + 1 ≤ s (j + 1)) :
    let f : ℕ → ℝ := fun j ↦ (-1 : ℝ) ^ j / (2 : ℝ) ^ (s j - 1)
    0 < ∑' j, f j ∧ ∑' j, f j < 1 / (2 : ℝ) ^ (s 0 - 1) ∧
    (1 / (2 : ℝ) ^ (s 0 - 1) - 1 / (2 : ℝ) ^ (s 1 - 1) < ∑' j, f j) := by
  intro f
  have hge : ∀ j, j + 1 ≤ s j := fun j ↦ by
    induction j with
    | zero => exact hs0
    | succ j ih => have := hs j; omega
  have hf_sum : Summable f := Summable.of_norm_bounded summable_geometric_two fun j ↦ by
    have hj : j ≤ s j - 1 := by have := hge j; omega
    dsimp [f]
    rw [abs_div, abs_pow, abs_neg, abs_one, one_pow, abs_of_pos (by positivity), one_div_pow]
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) hj)
  have hdec : ∀ j, 1 / (2 : ℝ) ^ (s (j + 1) - 1) < 1 / (2 : ℝ) ^ (s j - 1) := fun j ↦
    one_div_lt_one_div_of_lt (by positivity) (pow_lt_pow_right₀ (by norm_num)
      (by have := hge j; have := hs j; omega))
  have hpair_pos : ∀ k, 0 < f (2 * k) + f (2 * k + 1) := fun k ↦ by
    dsimp [f]
    rw [Even.neg_one_pow (even_two_mul k), Odd.neg_one_pow ⟨k, rfl⟩, neg_div]
    linarith [hdec (2 * k)]
  have he : Summable fun k ↦ f (2 * k) := hf_sum.comp_injective fun _ _ h ↦ by omega
  have ho : Summable fun k ↦ f (2 * k + 1) := hf_sum.comp_injective fun _ _ h ↦ by omega
  have htsum_pair : ∑' j, f j = ∑' k, (f (2 * k) + f (2 * k + 1)) := by
    rw [he.tsum_add ho, tsum_even_add_odd he ho]
  have hpos : 0 < ∑' j, f j := by
    rw [htsum_pair]
    exact lt_of_lt_of_le (hpair_pos 0) <| by
      simpa using (he.add ho).sum_le_tsum ({0} : Finset ℕ) fun k _ ↦ (hpair_pos k).le
  have hf1_sum : Summable fun j ↦ f (j + 1) := (summable_nat_add_iff 1).mpr hf_sum
  have hneg_pair_pos : ∀ k, 0 < -(f (2 * k + 1) + f (2 * k + 2)) := fun k ↦ by
    dsimp [f]
    rw [Odd.neg_one_pow ⟨k, rfl⟩, Even.neg_one_pow ⟨k + 1, by omega⟩, neg_div]
    linarith [hdec (2 * k + 1)]
  have hneg_tail_pos : 0 < -(∑' j, f (j + 1)) := by
    have he1 : Summable fun k ↦ f (2 * k + 1) := hf1_sum.comp_injective fun _ _ h ↦ by omega
    have ho1 : Summable fun k ↦ f (2 * k + 2) := hf1_sum.comp_injective fun _ _ h ↦ by omega
    rw [← tsum_even_add_odd (f := fun j ↦ f (j + 1)) he1 ho1, ← he1.tsum_add ho1, ← tsum_neg]
    exact lt_of_lt_of_le (hneg_pair_pos 0) <| by
      simpa using (he1.add ho1).neg.sum_le_tsum ({0} : Finset ℕ) fun k _ ↦ (hneg_pair_pos k).le
  have hlt_first : ∑' j, f j < 1 / (2 : ℝ) ^ (s 0 - 1) := by
    rw [hf_sum.tsum_eq_zero_add]
    have hf0 : f 0 = 1 / (2 : ℝ) ^ (s 0 - 1) := by simp [f]
    linarith
  have hgt_two : 1 / (2 : ℝ) ^ (s 0 - 1) - 1 / (2 : ℝ) ^ (s 1 - 1) < ∑' j, f j := by
    rw [htsum_pair]
    have h12 : (f 0 + f 1) + (f 2 + f 3) ≤ ∑' k, (f (2 * k) + f (2 * k + 1)) := by
      simpa [Finset.sum_pair (by decide : (0 : ℕ) ≠ 1)] using
        (he.add ho).sum_le_tsum ({0, 1} : Finset ℕ) fun k _ ↦ (hpair_pos k).le
    have hf0 : f 0 = 1 / (2 : ℝ) ^ (s 0 - 1) := by simp [f]
    have hf1 : f 1 = -(1 / (2 : ℝ) ^ (s 1 - 1)) := by simp [f]; ring
    linarith [hpair_pos 1]
  exact ⟨hpos, hlt_first, hgt_two⟩

private lemma minkowskiQuestionMark_sub_finEvalInt_signed {x : ℝ}
    (hx0 : 0 < x) (hx1 : x < 1) (hirr : Irrational x) (t : ℕ) :
    let S : ℕ → ℕ := fun m ↦ ∑ i ∈ range m, cfDigit x (i + 1)
    let tail : ℝ := (-1 : ℝ) ^ t * (minkowskiQuestionMark x -
      minkowskiQuestionMark (finEvalInt 0 (cfDigit x) t))
    1 / (2 : ℝ) ^ (S (t + 1) - 1) - 1 / (2 : ℝ) ^ (S (t + 2) - 1) < tail ∧
      tail < 1 / (2 : ℝ) ^ (S (t + 1) - 1) ∧ 0 < tail := by
  intro S tail
  have hd := (irrational_iff_forall_one_le_cfDigit ⟨hx0.le, hx1⟩).mp hirr
  have hsum : Summable fun k ↦
      (-1 : ℝ) ^ k / (2 : ℝ) ^ ((∑ i ∈ range (k + 1), cfDigit x (i + 1)) - 1) :=
    (summable_minkowskiTerm ⟨hx0.le, hx1⟩).congr fun k ↦ by
      rw [minkowskiTerm, ite_eq_right_iff.mpr (by have := hd (k + 1) (by omega); omega)]
  have hdiff : minkowskiQuestionMark x - minkowskiQuestionMark (finEvalInt 0 (cfDigit x) t) =
      ∑' j : ℕ, (-1 : ℝ) ^ (j + t) / (2 : ℝ) ^ (S (j + t + 1) - 1) := by
    rw [minkowskiQuestionMark_eq_tsum_of_irrational hx0 hx1 hirr,
      minkowskiQuestionMark_finEvalInt fun j hj _ ↦ hd j hj]
    exact (eq_sub_of_add_eq' (hsum.sum_add_tsum_nat_add t)).symm
  have htail_eq : tail = ∑' j : ℕ, (-1 : ℝ) ^ j / (2 : ℝ) ^ (S (j + t + 1) - 1) := by
    dsimp [tail]
    rw [hdiff, ← tsum_mul_left]
    refine tsum_congr fun j ↦ ?_
    rw [mul_div_assoc', ← pow_add, show t + (j + t) = j + 2 * t by omega, pow_add,
      Even.neg_one_pow (even_two_mul t), mul_one]
  have hs0 : 1 ≤ S (0 + t + 1) :=
    le_trans (hd 1 le_rfl) (Finset.single_le_sum (f := fun i ↦ cfDigit x (i + 1))
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr (by omega)))
  have hs_step : ∀ j, S (j + t + 1) + 1 ≤ S ((j + 1) + t + 1) := fun j ↦ by
    have hsum' : S ((j + 1) + t + 1) = S (j + t + 1) + cfDigit x ((j + t + 1) + 1) := by
      dsimp [S]; rw [show (j + 1) + t + 1 = (j + t + 1) + 1 by omega, Finset.sum_range_succ]
    have := hd ((j + t + 1) + 1) (by omega)
    omega
  have hb := alternating_tail_bounds hs0 hs_step
  rw [htail_eq]
  exact ⟨by simpa [show 0 + t + 1 = t + 1 by omega, show 1 + t + 1 = t + 2 by omega] using hb.2.2,
    by simpa [show 0 + t + 1 = t + 1 by omega] using hb.2.1, hb.1⟩

/-- **Even cylinder bracketing** for irrational `x ∈ (0, 1)`: for even `t ≥ 1`,
`?(finEvalInt 0 (cfDigit x) t) < ?(x) <
  ?(finEvalInt 0 (update (cfDigit x) t (cfDigit x t + 1)) t)`. -/
theorem minkowskiQuestionMark_mem_Ioo_of_even {x : ℝ}
    (hx0 : 0 < x) (hx1 : x < 1) (hirr : Irrational x) {t : ℕ} (ht : 1 ≤ t) (he : Even t) :
    minkowskiQuestionMark (finEvalInt 0 (cfDigit x) t) < minkowskiQuestionMark x ∧
      minkowskiQuestionMark x < minkowskiQuestionMark
        (finEvalInt 0 (Function.update (cfDigit x) t (cfDigit x t + 1)) t) := by
  have hd := (irrational_iff_forall_one_le_cfDigit ⟨hx0.le, hx1⟩).mp hirr
  have hb := minkowskiQuestionMark_sub_finEvalInt_signed hx0 hx1 hirr t
  have hinc := minkowskiQuestionMark_finEvalInt_update_succ_sub ht fun j hj _ ↦ hd j hj
  rw [Even.neg_one_pow he, one_mul] at hb
  rw [Even.neg_one_pow he] at hinc
  have hS : ∑ i ∈ range t, cfDigit x (i + 1) ≤ (∑ i ∈ range (t + 1), cfDigit x (i + 1)) - 1 := by
    rw [Finset.sum_range_succ]; have := hd (t + 1) (by omega); omega
  have hpow := one_div_le_one_div_of_le (by positivity : (0 : ℝ) < (2 : ℝ) ^ _)
    (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hS)
  exact ⟨by linarith [hb.2.2], by linarith [hb.2.1, hinc, hpow]⟩

/-- **Odd cylinder bracketing** for irrational `x ∈ (0, 1)`: for odd `t ≥ 1`,
`?(finEvalInt 0 (update (cfDigit x) t (cfDigit x t + 1)) t) < ?(x) <
  ?(finEvalInt 0 (cfDigit x) t)`. -/
theorem minkowskiQuestionMark_mem_Ioo_of_odd {x : ℝ}
    (hx0 : 0 < x) (hx1 : x < 1) (hirr : Irrational x) {t : ℕ} (ht : 1 ≤ t) (ho : Odd t) :
    minkowskiQuestionMark (finEvalInt 0 (Function.update (cfDigit x) t (cfDigit x t + 1)) t) <
        minkowskiQuestionMark x ∧
      minkowskiQuestionMark x < minkowskiQuestionMark (finEvalInt 0 (cfDigit x) t) := by
  have hd := (irrational_iff_forall_one_le_cfDigit ⟨hx0.le, hx1⟩).mp hirr
  have hb := minkowskiQuestionMark_sub_finEvalInt_signed hx0 hx1 hirr t
  have hinc := minkowskiQuestionMark_finEvalInt_update_succ_sub ht fun j hj _ ↦ hd j hj
  rw [Odd.neg_one_pow ho, neg_one_mul] at hb
  rw [Odd.neg_one_pow ho, neg_div] at hinc
  have hS : ∑ i ∈ range t, cfDigit x (i + 1) ≤ (∑ i ∈ range (t + 1), cfDigit x (i + 1)) - 1 := by
    rw [Finset.sum_range_succ]; have := hd (t + 1) (by omega); omega
  have hpow := one_div_le_one_div_of_le (by positivity : (0 : ℝ) < (2 : ℝ) ^ _)
    (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hS)
  exact ⟨by linarith [hb.2.1, hinc, hpow], by linarith [hb.2.2]⟩

/-- Quantitative two-sided bounds on `|?(x) - ?(finEvalInt 0 (cfDigit x) t)|` for irrational
`x ∈ (0, 1)` and any `t : ℕ`:
`1 / 2^(S_{t+1}) < |?(x) - ?(p_t/q_t)| < 1 / 2^(S_{t+1} - 1)`,
where `S_{t+1} = ∑ i ∈ range (t + 1), cfDigit x (i + 1)`. -/
theorem minkowskiQuestionMark_sub_finEvalInt_bounds {x : ℝ}
    (hx0 : 0 < x) (hx1 : x < 1) (hirr : Irrational x) (t : ℕ) :
    let S : ℕ := ∑ i ∈ range (t + 1), cfDigit x (i + 1)
    1 / (2 : ℝ) ^ S <
        |minkowskiQuestionMark x - minkowskiQuestionMark (finEvalInt 0 (cfDigit x) t)| ∧
      |minkowskiQuestionMark x - minkowskiQuestionMark (finEvalInt 0 (cfDigit x) t)| <
        1 / (2 : ℝ) ^ (S - 1) := by
  intro S
  have hd := (irrational_iff_forall_one_le_cfDigit ⟨hx0.le, hx1⟩).mp hirr
  have hb := minkowskiQuestionMark_sub_finEvalInt_signed hx0 hx1 hirr t
  have habs : |minkowskiQuestionMark x - minkowskiQuestionMark (finEvalInt 0 (cfDigit x) t)| =
      (-1 : ℝ) ^ t *
        (minkowskiQuestionMark x - minkowskiQuestionMark (finEvalInt 0 (cfDigit x) t)) := by
    rw [← abs_of_pos hb.2.2, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  rw [habs]
  have hSpos : 1 ≤ S :=
    le_trans (hd 1 le_rfl) (Finset.single_le_sum (f := fun i ↦ cfDigit x (i + 1))
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr (Nat.succ_pos t)))
  have hS2 : S ≤ (∑ i ∈ range (t + 2), cfDigit x (i + 1)) - 1 := by
    have hsum2 : ∑ i ∈ range (t + 2), cfDigit x (i + 1) = S + cfDigit x (t + 2) :=
      Finset.sum_range_succ (fun i ↦ cfDigit x (i + 1)) (t + 1)
    have := hd (t + 2) (by omega); omega
  have hle := one_div_le_one_div_of_le (by positivity : (0 : ℝ) < (2 : ℝ) ^ S)
    (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hS2)
  have hhalf : 1 / (2 : ℝ) ^ (S - 1) - 1 / (2 : ℝ) ^ S = 1 / (2 : ℝ) ^ S := by
    rw [two_pow_eq_two_mul_pred hSpos]; ring
  exact ⟨by linarith [hb.1, hle, hhalf], hb.2.1⟩

/-! ### Strict Monotonicity, Range Bounds, and Continuity on `[0, 1]` -/

private lemma eq_finEvalInt_of_iterate_eq_zero {x : ℝ}
    (hx : x ∈ Ico (0 : ℝ) 1) {n : ℕ} (h0 : gaussMap^[n] x = 0) :
    x = finEvalInt 0 (cfDigit x) n := by
  have hfold := eq_foldr_gaussBranch_cfDigit hx n
  rw [h0] at hfold
  rw [finEvalInt_def, finEvalList_def, Int.cast_zero, zero_add, finEvalTail_eq_foldr, List.map_map]
  simpa [Function.comp_def] using hfold

private lemma exists_fin_cf_of_not_irrational {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1)
    (hnot : ¬ Irrational x) :
    ∃ n : ℕ, 1 ≤ n ∧ (∀ k, 1 ≤ k → k ≤ n → 1 ≤ cfDigit x k) ∧ gaussMap^[n] x = 0 := by
  have hex : ∃ m, 1 ≤ m ∧ cfDigit x m = 0 := by
    by_contra hall; push Not at hall
    exact hnot ((irrational_iff_forall_one_le_cfDigit ⟨hx0.le, hx1⟩).mpr fun n hn ↦ by
      have := hall n hn; omega)
  classical
  let m₀ := Nat.find hex
  have hm₀ : 1 ≤ m₀ ∧ cfDigit x m₀ = 0 := Nat.find_spec hex
  have hm1 : cfDigit x 1 ≠ 0 := by
    have h1 : 1 ≤ cfDigit x 1 := (one_le_cfDigit_succ_iff ⟨hx0.le, hx1⟩ 0).mpr hx0
    omega
  have hm₀2 : 2 ≤ m₀ := by
    by_contra hlt; have hm1eq : m₀ = 1 := by omega
    rw [hm1eq] at hm₀; exact hm1 hm₀.2
  refine ⟨m₀ - 1, by omega, fun k hk1 hkm ↦ ?_, ?_⟩
  · have : cfDigit x k ≠ 0 := fun hz ↦ Nat.find_min hex (by omega) ⟨hk1, hz⟩
    omega
  · have hpos : ¬ 0 < gaussMap^[m₀ - 1] x := by
      rw [← one_le_cfDigit_succ_iff ⟨hx0.le, hx1⟩ (m₀ - 1), show m₀ - 1 + 1 = m₀ by omega, hm₀.2]
      omega
    exact le_antisymm (not_lt.mp hpos) (iterate_gaussMap_mem_Ico ⟨hx0.le, hx1⟩ (m₀ - 1)).1

private lemma minkowskiQuestionMark_mem_Ioo_of_fin {a : ℕ → ℕ} {n : ℕ}
    (hn : 1 ≤ n) (ha : ∀ j, 1 ≤ j → j ≤ n → 1 ≤ a j) (hlt : finEvalInt 0 a n < 1) :
    0 < minkowskiQuestionMark (finEvalInt 0 a n) ∧
      minkowskiQuestionMark (finEvalInt 0 a n) < 1 := by
  induction n generalizing a with
  | zero => omega
  | succ m ih =>
    have ha1 : 1 ≤ a 1 := ha 1 le_rfl (by omega)
    have hstep : finEvalInt 0 a (m + 1) =
        gaussBranch (a 1 : ℝ) (finEvalInt 0 (fun i ↦ a (i + 1)) m) := by
      rw [finEvalInt_succ_eq, Int.cast_zero, zero_add, finEvalInt_eq_add, Int.cast_natCast,
        gaussBranch_eq_inv]
    have ha' : ∀ j, 1 ≤ j → j ≤ m → 1 ≤ a (j + 1) :=
      fun j hj1 hjm ↦ ha (j + 1) (by omega) (by omega)
    have hy : 0 ≤ finEvalInt 0 (fun i ↦ a (i + 1)) m ∧ finEvalInt 0 (fun i ↦ a (i + 1)) m ≤ 1 := by
      rw [finEvalInt_def]
      exact finEvalList_mem_Icc_of_pos fun b hb ↦ by
        rcases List.mem_map.mp hb with ⟨i, hi, rfl⟩
        exact ha' (i + 1) (by omega) (by rw [List.mem_range] at hi; omega)
    rw [hstep, minkowskiQuestionMark_gaussBranch ha1 hy.1 hy.2]
    cases m with
    | zero =>
      rw [finEvalInt_zero, Int.cast_zero, minkowskiQuestionMark_zero, zero_div, sub_zero]
      have ha1_gt : 2 ≤ a 1 := by
        by_contra hlt2
        have h1 : a 1 = 1 := by omega
        rw [hstep, finEvalInt_zero, Int.cast_zero, h1, Nat.cast_one, gaussBranch_zero_right,
          inv_one] at hlt
        exact lt_irrefl 1 hlt
      exact ⟨by positivity, (div_lt_one (by positivity)).mpr
        (one_lt_pow₀ (by norm_num : (1 : ℝ) < 2) (by omega))⟩
    | succ r =>
      have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ (a 1 - 1) := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
      rcases eq_or_lt_of_le hy.2 with hy1eq | hy1lt
      · rw [hy1eq, minkowskiQuestionMark_one]
        exact ⟨by positivity, lt_of_le_of_lt
          (div_le_div_of_nonneg_left (by norm_num) zero_lt_one hpow) (by norm_num)⟩
      · have hih := ih (by omega) ha' hy1lt
        exact ⟨div_pos (by linarith [hih.2]) (by positivity), lt_of_le_of_lt
          (div_le_div_of_nonneg_left (by linarith [hih.2]) zero_lt_one hpow) (by linarith [hih.1])⟩

private lemma minkowskiQuestionMark_mem_Ioo_unit {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    0 < minkowskiQuestionMark x ∧ minkowskiQuestionMark x < 1 := by
  by_cases hirr : Irrational x
  · have hb := minkowskiQuestionMark_sub_finEvalInt_signed hx0 hx1 hirr 0
    rw [finEvalInt_zero, Int.cast_zero, minkowskiQuestionMark_zero, sub_zero, pow_zero,
      one_mul] at hb
    exact ⟨hb.2.2, lt_of_lt_of_le hb.2.1
      (div_le_one_of_le₀ (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)) (by positivity))⟩
  · obtain ⟨n, hn, ha, h0⟩ := exists_fin_cf_of_not_irrational hx0 hx1 hirr
    have heq := eq_finEvalInt_of_iterate_eq_zero ⟨hx0.le, hx1⟩ h0
    rw [heq] at hx1 ⊢
    exact minkowskiQuestionMark_mem_Ioo_of_fin hn ha hx1

private lemma strictMono_unit_by_first_diff :
    ∀ n : ℕ, ∀ x y : ℝ, 0 < x → x < 1 → 0 < y → y < 1 →
      (∀ k, 1 ≤ k → k ≤ n → cfDigit x k = cfDigit y k ∧ 1 ≤ cfDigit x k) →
      cfDigit x (n + 1) ≠ cfDigit y (n + 1) → x < y →
      minkowskiQuestionMark x < minkowskiQuestionMark y
  | 0, x, y, hx0, hx1, hy0, hy1, _, hne, hxy => by
    have hdx : 1 ≤ cfDigit x 1 := (one_le_cfDigit_succ_iff ⟨hx0.le, hx1⟩ 0).mpr hx0
    have hdy : 1 ≤ cfDigit y 1 := (one_le_cfDigit_succ_iff ⟨hy0.le, hy1⟩ 0).mpr hy0
    have hgx : x = gaussBranch (cfDigit x 1 : ℝ) (gaussMap x) := by
      rw [show (cfDigit x 1 : ℝ) = (gaussDigit x : ℝ) by
        simpa using cfDigit_succ_cast_real ⟨hx0.le, hx1⟩ 0, gaussBranch_gaussDigit_gaussMap]
    have hgy : y = gaussBranch (cfDigit y 1 : ℝ) (gaussMap y) := by
      rw [show (cfDigit y 1 : ℝ) = (gaussDigit y : ℝ) by
        simpa using cfDigit_succ_cast_real ⟨hy0.le, hy1⟩ 0, gaussBranch_gaussDigit_gaussMap]
    have hlt_d : cfDigit y 1 < cfDigit x 1 := by
      have hfl : ⌊y⁻¹⌋ ≤ ⌊x⁻¹⌋ := Int.floor_mono (inv_strictAnti₀ hx0 hxy).le
      have hxint : (cfDigit x 1 : ℤ) = ⌊x⁻¹⌋ := by
        simpa [gaussDigit_eq_floor_inv] using cfDigit_succ_cast_int ⟨hx0.le, hx1⟩ 0
      have hyint : (cfDigit y 1 : ℤ) = ⌊y⁻¹⌋ := by
        simpa [gaussDigit_eq_floor_inv] using cfDigit_succ_cast_int ⟨hy0.le, hy1⟩ 0
      have hne1 : cfDigit x 1 ≠ cfDigit y 1 := hne
      omega
    have hgmx := gaussMap_mem_Ico x
    have hgmy := gaussMap_mem_Ico y
    rw [hgx, minkowskiQuestionMark_gaussBranch hdx hgmx.1 hgmx.2.le,
      hgy, minkowskiQuestionMark_gaussBranch hdy hgmy.1 hgmy.2.le]
    have hmy_lt : minkowskiQuestionMark (gaussMap y) < 1 := by
      rcases eq_or_lt_of_le hgmy.1 with h0 | hp
      · rw [← h0, minkowskiQuestionMark_zero]; norm_num
      · exact (minkowskiQuestionMark_mem_Ioo_unit hp hgmy.2).2
    have hmx_ge : 0 ≤ minkowskiQuestionMark (gaussMap x) := by
      rcases eq_or_lt_of_le hgmx.1 with h0 | hp
      · rw [← h0, minkowskiQuestionMark_zero]
      · exact (minkowskiQuestionMark_mem_Ioo_unit hp hgmx.2).1.le
    have hpow : 2 * (2 : ℝ) ^ (cfDigit y 1 - 1) ≤ (2 : ℝ) ^ (cfDigit x 1 - 1) := by
      rw [← mul_comm ((2 : ℝ) ^ _), ← pow_succ]
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    calc
      (1 - minkowskiQuestionMark (gaussMap x) / 2) / (2 : ℝ) ^ (cfDigit x 1 - 1)
        ≤ 1 / (2 : ℝ) ^ (cfDigit x 1 - 1) :=
          div_le_div_of_nonneg_right (by linarith) (by positivity)
      _ ≤ 1 / (2 * (2 : ℝ) ^ (cfDigit y 1 - 1)) := one_div_le_one_div_of_le (by positivity) hpow
      _ = (1 / 2) / (2 : ℝ) ^ (cfDigit y 1 - 1) := by ring
      _ < (1 - minkowskiQuestionMark (gaussMap y) / 2) / (2 : ℝ) ^ (cfDigit y 1 - 1) :=
          div_lt_div_of_pos_right (by linarith) (by positivity)
  | m + 1, x, y, hx0, hx1, hy0, hy1, hpre, hne, hxy => by
    have h1 := hpre 1 le_rfl (by omega)
    have hdx : 1 ≤ cfDigit x 1 := h1.2
    have hgx : x = gaussBranch (cfDigit x 1 : ℝ) (gaussMap x) := by
      rw [show (cfDigit x 1 : ℝ) = (gaussDigit x : ℝ) by
        simpa using cfDigit_succ_cast_real ⟨hx0.le, hx1⟩ 0, gaussBranch_gaussDigit_gaussMap]
    have hgy : y = gaussBranch (cfDigit x 1 : ℝ) (gaussMap y) := by
      rw [h1.1, show (cfDigit y 1 : ℝ) = (gaussDigit y : ℝ) by
        simpa using cfDigit_succ_cast_real ⟨hy0.le, hy1⟩ 0, gaussBranch_gaussDigit_gaussMap]
    have hgmx := gaussMap_mem_Ico x
    have hgmy := gaussMap_mem_Ico y
    have hgy_lt_gx : gaussMap y < gaussMap x := by
      have hinv := inv_strictAnti₀ hx0 hxy
      have hx_inv : x⁻¹ = (cfDigit x 1 : ℝ) + gaussMap x := by
        rw [inv_eq_gaussDigit_add_gaussMap, show (cfDigit x 1 : ℝ) = (gaussDigit x : ℝ) by
          simpa using cfDigit_succ_cast_real ⟨hx0.le, hx1⟩ 0]
      have hy_inv : y⁻¹ = (cfDigit x 1 : ℝ) + gaussMap y := by
        rw [inv_eq_gaussDigit_add_gaussMap, h1.1, show (cfDigit y 1 : ℝ) = (gaussDigit y : ℝ) by
          simpa using cfDigit_succ_cast_real ⟨hy0.le, hy1⟩ 0]
      linarith
    rw [hgx, minkowskiQuestionMark_gaussBranch hdx hgmx.1 hgmx.2.le,
      hgy, minkowskiQuestionMark_gaussBranch hdx hgmy.1 hgmy.2.le]
    have hgx_pos : 0 < gaussMap x := lt_of_le_of_lt hgmy.1 hgy_lt_gx
    suffices minkowskiQuestionMark (gaussMap y) < minkowskiQuestionMark (gaussMap x) by
      exact div_lt_div_of_pos_right (by linarith) (by positivity)
    rcases eq_or_lt_of_le hgmy.1 with hy0_eq | hgy_pos
    · rw [← hy0_eq, minkowskiQuestionMark_zero]
      exact (minkowskiQuestionMark_mem_Ioo_unit hgx_pos hgmx.2).1
    · refine strictMono_unit_by_first_diff m (gaussMap y) (gaussMap x) hgy_pos hgmy.2 hgx_pos hgmx.2
        ?_ (by rw [cfDigit_gaussMap, cfDigit_gaussMap]; exact Ne.symm hne) hgy_lt_gx
      intro k hk1 hkm
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk1
      have hp := hpre (j + 2) (by omega) (by omega)
      rw [cfDigit_gaussMap, cfDigit_gaussMap]
      exact ⟨hp.1.symm, by rw [← hp.1]; exact hp.2⟩

/-- **Strict monotonicity on `[0, 1]`**: `x < y` implies `?(x) < ?(y)` for all `x, y ∈ [0, 1]`. -/
theorem strictMonoOn_minkowskiQuestionMark :
    StrictMonoOn minkowskiQuestionMark (Icc (0 : ℝ) 1) := by
  intro x hx y hy hxy
  rcases eq_or_lt_of_le hx.1 with rfl | hx0
  · rw [minkowskiQuestionMark_zero]
    rcases eq_or_lt_of_le hy.2 with rfl | hy1
    · rw [minkowskiQuestionMark_one]; norm_num
    · exact (minkowskiQuestionMark_mem_Ioo_unit hxy hy1).1
  · rcases eq_or_lt_of_le hy.2 with rfl | hy1
    · rw [minkowskiQuestionMark_one]
      exact (minkowskiQuestionMark_mem_Ioo_unit hx0 hxy).2
    · have hx1 : x < 1 := lt_trans hxy hy1
      have hy0 : 0 < y := lt_trans hx0 hxy
      have hdiff : ∃ k : ℕ, cfDigit x (k + 1) ≠ cfDigit y (k + 1) := by
        by_contra hall; push Not at hall
        refine hxy.ne ?_
        by_cases hirr : Irrational x
        · have hdx := (irrational_iff_forall_one_le_cfDigit ⟨hx0.le, hx1⟩).mp hirr
          have hdy : ∀ n, 1 ≤ n → 1 ≤ cfDigit y n := fun n hn ↦ by
            obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
            rw [← hall k]; exact hdx (k + 1) (by omega)
          rw [eq_infEvalInt_of_one_le_cfDigit ⟨hx0.le, hx1⟩ hdx,
            eq_infEvalInt_of_one_le_cfDigit ⟨hy0.le, hy1⟩ hdy]
          congr 1; ext n; cases n with | zero => simp | succ k => exact hall k
        · obtain ⟨n, _, _, h0⟩ := exists_fin_cf_of_not_irrational hx0 hx1 hirr
          have hdy_zero : cfDigit y (n + 1) = 0 := by
            rw [← hall n]; exact cfDigit_eq_zero_of_iterate_eq_zero h0 le_rfl
          have h0y : gaussMap^[n] y = 0 := by
            have hnp : ¬ 0 < gaussMap^[n] y := by
              rw [← one_le_cfDigit_succ_iff ⟨hy0.le, hy1⟩ n, hdy_zero]; omega
            exact le_antisymm (not_lt.mp hnp) (iterate_gaussMap_mem_Ico ⟨hy0.le, hy1⟩ n).1
          rw [eq_finEvalInt_of_iterate_eq_zero ⟨hx0.le, hx1⟩ h0,
            eq_finEvalInt_of_iterate_eq_zero ⟨hy0.le, hy1⟩ h0y]
          exact finEvalInt_congr 0 fun j hj _ ↦ by
            obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hj; exact hall k
      classical
      let n := Nat.find hdiff
      have hne := Nat.find_spec hdiff
      have hpre : ∀ k, 1 ≤ k → k ≤ n → cfDigit x k = cfDigit y k ∧ 1 ≤ cfDigit x k := by
        intro k hk1 hkn
        obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk1
        have heq : cfDigit x (j + 1) = cfDigit y (j + 1) := by
          by_contra hne'; exact Nat.find_min hdiff (by omega) hne'
        refine ⟨heq, ?_⟩
        by_contra h0
        have hx0_j : cfDigit x (j + 1) = 0 := by omega
        exact hne ((cfDigit_zero_of_lt_zero ⟨hx0.le, hx1⟩ hx0_j (by omega)).trans
          (cfDigit_zero_of_lt_zero ⟨hy0.le, hy1⟩ (by rw [← heq]; exact hx0_j) (by omega)).symm)
      exact strictMono_unit_by_first_diff n x y hx0 hx1 hy0 hy1 hpre hne hxy

/-- Global monotonicity of `minkowskiQuestionMark` on `ℝ`. -/
theorem minkowskiQuestionMark_monotone : Monotone minkowskiQuestionMark := by
  intro x y hxy
  by_cases hx0 : x ≤ 0
  · rw [minkowskiQuestionMark_of_nonpos hx0]
    by_cases hy0 : y ≤ 0
    · rw [minkowskiQuestionMark_of_nonpos hy0]
    · by_cases hy1 : 1 ≤ y
      · rw [minkowskiQuestionMark_of_one_le hy1]; norm_num
      · exact (minkowskiQuestionMark_mem_Ioo_unit (not_le.mp hy0) (not_le.mp hy1)).1.le
  · by_cases hy1 : 1 ≤ y
    · rw [minkowskiQuestionMark_of_one_le hy1]
      by_cases hx1 : 1 ≤ x
      · rw [minkowskiQuestionMark_of_one_le hx1]
      · exact (minkowskiQuestionMark_mem_Ioo_unit (not_le.mp hx0) (not_le.mp hx1)).2.le
    · exact strictMonoOn_minkowskiQuestionMark.monotoneOn
        ⟨(not_le.mp hx0).le, (not_le.mp hy1).le.trans' hxy⟩
        ⟨(not_le.mp hx0).le.trans hxy, (not_le.mp hy1).le⟩ hxy

/-- `minkowskiQuestionMark x ∈ [0, 1]` for every `x : ℝ`. -/
theorem minkowskiQuestionMark_mem_Icc (x : ℝ) : minkowskiQuestionMark x ∈ Icc (0 : ℝ) 1 := by
  by_cases hx0 : x ≤ 0
  · rw [minkowskiQuestionMark_of_nonpos hx0]; exact ⟨le_rfl, by norm_num⟩
  · by_cases hx1 : 1 ≤ x
    · rw [minkowskiQuestionMark_of_one_le hx1]; exact ⟨by norm_num, le_rfl⟩
    · have h := minkowskiQuestionMark_mem_Ioo_unit (not_le.mp hx0) (not_le.mp hx1)
      exact ⟨h.1.le, h.2.le⟩

private lemma exists_minkowskiQuestionMark_eq_dyadic (n : ℕ) :
    ∀ k : ℕ, k ≤ 2 ^ n → ∃ x ∈ Icc (0 : ℝ) 1, minkowskiQuestionMark x = (k : ℝ) / (2 : ℝ) ^ n := by
  induction n with
  | zero =>
    intro k hk; interval_cases k
    · exact ⟨0, ⟨le_rfl, by norm_num⟩, by simp⟩
    · exact ⟨1, ⟨by norm_num, le_rfl⟩, by simp⟩
  | succ n ih =>
    intro k hk
    by_cases hle : k ≤ 2 ^ n
    · obtain ⟨y, hy, hmy⟩ := ih k hle
      refine ⟨y / (y + 1), ⟨div_nonneg hy.1 (by linarith [hy.1]),
        (div_le_one (by linarith [hy.1])).mpr (by linarith)⟩, ?_⟩
      rw [minkowskiQuestionMark_div_add_one hy.1 hy.2, hmy, pow_succ]; ring
    · obtain ⟨y, hy, hmy⟩ := ih (2 ^ (n + 1) - k) (by rw [pow_succ] at hk; omega)
      refine ⟨1 / (y + 1), ⟨div_nonneg zero_le_one (by linarith [hy.1]),
        (div_le_one (by linarith [hy.1])).mpr (by linarith [hy.1])⟩, ?_⟩
      rw [minkowskiQuestionMark_inv_add_one hy.1 hy.2, hmy,
        show ((2 ^ (n + 1) - k : ℕ) : ℝ) = (2 : ℝ) ^ (n + 1) - (k : ℝ) by
          rw [Nat.cast_sub hk, Nat.cast_pow, Nat.cast_ofNat], pow_succ]
      have h2n : (2 : ℝ) ^ n ≠ 0 := by positivity
      field_simp [h2n]; ring

private lemma minkowskiQuestionMark_continuousAt {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    ContinuousAt minkowskiQuestionMark x := by
  rw [Metric.continuousAt_iff]
  intro ε hε
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (half_pos hε) (by norm_num : (1 / 2 : ℝ) < 1)
  have h2n_lt : (1 : ℝ) / (2 : ℝ) ^ n < ε / 2 := by simpa [one_div_pow] using hn
  have hmx := minkowskiQuestionMark_mem_Icc x
  have hN_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hleft : ∃ δ₁ > 0, ∀ y, x - δ₁ < y → y ≤ x →
      minkowskiQuestionMark x - minkowskiQuestionMark y < ε := by
    rcases eq_or_lt_of_le hmx.1 with h0 | hpos
    · exact ⟨1, zero_lt_one, fun y _ hyx ↦ by
        linarith [minkowskiQuestionMark_monotone hyx, (minkowskiQuestionMark_mem_Icc y).1]⟩
    · let k : ℕ := ⌈minkowskiQuestionMark x * (2 : ℝ) ^ n⌉₊ - 1
      have hk_pos : 1 ≤ ⌈minkowskiQuestionMark x * (2 : ℝ) ^ n⌉₊ :=
        Nat.one_le_iff_ne_zero.mpr fun h0 ↦ by
          have := Nat.le_ceil (minkowskiQuestionMark x * (2 : ℝ) ^ n)
          rw [h0, Nat.cast_zero] at this; linarith [mul_pos hpos hN_pos]
      have hk_le : k ≤ 2 ^ n := by
        have hceil : ⌈minkowskiQuestionMark x * (2 : ℝ) ^ n⌉₊ ≤ 2 ^ n :=
          Nat.ceil_le.mpr (by exact_mod_cast mul_le_of_le_one_left hN_pos.le hmx.2)
        omega
      obtain ⟨a, ha, hma⟩ := exists_minkowskiQuestionMark_eq_dyadic n k hk_le
      have hk_cast : (k : ℝ) = (⌈minkowskiQuestionMark x * (2 : ℝ) ^ n⌉₊ : ℝ) - 1 := by
        dsimp [k]; rw [Nat.cast_sub hk_pos, Nat.cast_one]
      have hma_lt : minkowskiQuestionMark a < minkowskiQuestionMark x := by
        rw [hma, div_lt_iff₀ hN_pos, hk_cast]
        linarith [Nat.ceil_lt_add_one (mul_pos hpos hN_pos).le]
      have hax : a < x := by
        by_contra hxa
        exact not_lt.mpr (strictMonoOn_minkowskiQuestionMark.monotoneOn ⟨hx0, hx1⟩ ha
          (not_lt.mp hxa)) hma_lt
      have hdiff_le : minkowskiQuestionMark x - minkowskiQuestionMark a ≤ 1 / (2 : ℝ) ^ n := by
        have hdiv : minkowskiQuestionMark x ≤ ((k : ℝ) + 1) / (2 : ℝ) ^ n :=
          (le_div_iff₀ hN_pos).mpr <| by
            rw [hk_cast]; linarith [Nat.le_ceil (minkowskiQuestionMark x * (2 : ℝ) ^ n)]
        have hsub : ((k : ℝ) + 1) / (2 : ℝ) ^ n - (k : ℝ) / (2 : ℝ) ^ n = 1 / (2 : ℝ) ^ n := by
          ring
        rw [hma]; linarith
      exact ⟨x - a, sub_pos.mpr hax, fun y hay _ ↦ by
        linarith [minkowskiQuestionMark_monotone (by linarith : a ≤ y)]⟩
  have hright : ∃ δ₂ > 0, ∀ y, x ≤ y → y < x + δ₂ →
      minkowskiQuestionMark y - minkowskiQuestionMark x < ε := by
    rcases eq_or_lt_of_le hmx.2 with h1 | hlt1
    · exact ⟨1, zero_lt_one, fun y _ _ ↦ by linarith [(minkowskiQuestionMark_mem_Icc y).2]⟩
    · let k : ℕ := ⌊minkowskiQuestionMark x * (2 : ℝ) ^ n⌋₊ + 1
      have hk_le : k ≤ 2 ^ n := by
        have hfl_lt : ⌊minkowskiQuestionMark x * (2 : ℝ) ^ n⌋₊ < 2 ^ n :=
          (Nat.floor_lt (mul_nonneg hmx.1 hN_pos.le)).mpr
            (by simpa using mul_lt_mul_of_pos_right hlt1 hN_pos)
        omega
      obtain ⟨b, hb, hmb⟩ := exists_minkowskiQuestionMark_eq_dyadic n k hk_le
      have hmx_lt : minkowskiQuestionMark x < minkowskiQuestionMark b := by
        rw [hmb, lt_div_iff₀ hN_pos]; dsimp [k]; rw [Nat.cast_add, Nat.cast_one]
        exact Nat.lt_floor_add_one _
      have hxb : x < b := by
        by_contra hbx
        exact not_lt.mpr (strictMonoOn_minkowskiQuestionMark.monotoneOn hb ⟨hx0, hx1⟩
          (not_lt.mp hbx)) hmx_lt
      have hdiff_le : minkowskiQuestionMark b - minkowskiQuestionMark x ≤ 1 / (2 : ℝ) ^ n := by
        have hdiv : (⌊minkowskiQuestionMark x * (2 : ℝ) ^ n⌋₊ : ℝ) / (2 : ℝ) ^ n ≤
            minkowskiQuestionMark x :=
          (div_le_iff₀ hN_pos).mpr (Nat.floor_le (mul_nonneg hmx.1 hN_pos.le))
        rw [hmb]
        have hsub : (k : ℝ) / (2 : ℝ) ^ n -
            (⌊minkowskiQuestionMark x * (2 : ℝ) ^ n⌋₊ : ℝ) / (2 : ℝ) ^ n = 1 / (2 : ℝ) ^ n := by
          dsimp [k]; rw [Nat.cast_add, Nat.cast_one]; ring
        linarith
      exact ⟨b - x, sub_pos.mpr hxb, fun y _ hyb ↦ by
        linarith [minkowskiQuestionMark_monotone (by linarith : y ≤ b)]⟩
  obtain ⟨δ₁, hδ₁, hl⟩ := hleft
  obtain ⟨δ₂, hδ₂, hr⟩ := hright
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun y hy ↦ ?_⟩
  rw [Real.dist_eq] at hy ⊢
  rcases le_total y x with hyx | hxy
  · rw [abs_of_nonpos (sub_nonpos.mpr (minkowskiQuestionMark_monotone hyx)), neg_sub]
    exact hl y (by linarith [(abs_lt.mp hy).1, min_le_left δ₁ δ₂]) hyx
  · rw [abs_of_nonneg (sub_nonneg.mpr (minkowskiQuestionMark_monotone hxy))]
    exact hr y hxy (by linarith [(abs_lt.mp hy).2, min_le_right δ₁ δ₂])

/-- **Continuity on `[0, 1]`**: `minkowskiQuestionMark` is continuous on `[0, 1]`. -/
theorem minkowskiQuestionMark_continuousOn : ContinuousOn minkowskiQuestionMark (Icc (0 : ℝ) 1) :=
  fun _ hx ↦ (minkowskiQuestionMark_continuousAt hx.1 hx.2).continuousWithinAt

/-! ### Domain-Authentic Witnesses -/

/-- Exact rational witnesses: `?(1/2) = 1/2`, `?(2/3) = 3/4`, `?(1/3) = 1/4`, `?(3/5) = 5/8`. -/
theorem minkowskiQuestionMark_rat_witness :
    minkowskiQuestionMark (1 / 2) = 1 / 2 ∧
    minkowskiQuestionMark (2 / 3) = 3 / 4 ∧
    minkowskiQuestionMark (1 / 3) = 1 / 4 ∧
    minkowskiQuestionMark (3 / 5) = 5 / 8 := by
  have h12 : (1 / 2 : ℝ) = finEvalList 0 [2] := by simp [finEvalList_cons, finEvalList_nil]
  have h23 : (2 / 3 : ℝ) = finEvalList 0 [1, 2] := by
    simp [finEvalList_cons, finEvalList_nil]; norm_num
  have h13 : (1 / 3 : ℝ) = finEvalList 0 [3] := by simp [finEvalList_cons, finEvalList_nil]
  have h35 : (3 / 5 : ℝ) = finEvalList 0 [1, 1, 2] := by
    simp [finEvalList_cons, finEvalList_nil]; norm_num
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [h12, minkowskiQuestionMark_finEvalList (by simp)]; norm_num
  · rw [h23, minkowskiQuestionMark_finEvalList (by simp)]
    simp [Finset.sum_range_succ]; norm_num
  · rw [h13, minkowskiQuestionMark_finEvalList (by simp)]; norm_num
  · rw [h35, minkowskiQuestionMark_finEvalList (by simp)]
    simp [Finset.sum_range_succ]; norm_num

/-- Non-degenerate irrational witness (reciprocal golden ratio `φ⁻¹ = (√5 - 1) / 2 = [0; 1, 1, …]`):
`?((√5 - 1) / 2) = 2 / 3`. -/
theorem minkowskiQuestionMark_golden_ratio_witness :
    minkowskiQuestionMark ((√5 - 1) / 2) = 2 / 3 := by
  have hgw := golden_ratio_infEval_witness
  set φ : ℝ := (√5 - 1) / 2
  have hφ_eq : φ = infEvalInt 0 (fun _ ↦ 1) := hgw.1.symm
  have hφ0 : 0 < φ := by linarith [hgw.2.2.1]
  have hφ1 : φ < 1 := by rw [hφ_eq]; exact hgw.2.2.2.1
  have hφirr : Irrational φ := by rw [hφ_eq]; exact hgw.2.2.2.2.1
  have hdigits : ∀ n, 1 ≤ n → cfDigit φ n = 1 := hgw.2.2.2.2.2
  rw [minkowskiQuestionMark_eq_tsum_of_irrational hφ0 hφ1 hφirr]
  have hterm : ∀ k : ℕ, (-1 : ℝ) ^ k / (2 : ℝ) ^ ((∑ i ∈ range (k + 1), cfDigit φ (i + 1)) - 1) =
      (-((1 : ℝ) / 2)) ^ k := fun k ↦ by
    have hsum : ∑ i ∈ range (k + 1), cfDigit φ (i + 1) = k + 1 := by
      rw [Finset.sum_congr rfl fun i _ ↦ hdigits (i + 1) (by omega)]; simp
    rw [hsum, Nat.add_sub_cancel, ← div_pow]; congr 1; ring
  simp_rw [hterm]
  rw [tsum_geometric_of_abs_lt_one (by norm_num : |-(1 / 2 : ℝ)| < 1)]
  norm_num

end Real

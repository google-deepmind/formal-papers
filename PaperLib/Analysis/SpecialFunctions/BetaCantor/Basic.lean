/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Real.RadixExpansion
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.Instances.CantorSet
public import TauCeti.Analysis.SpecialFunctions.CantorFunction

import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Dyadic Digit Expansions, Dyadic Power Series, and the $\beta$-Cantor Staircase

This module develops the dyadic digit expansion `Real.dyadicDigit` ($\rho_k(x)$), finite and
infinite dyadic power series `Real.dyadicPowerSeriesPartial` ($C_{P,t}(x)$) and
`Real.dyadicPowerSeries` ($C_t(x)$), the middle-$\beta$ Cantor set `Real.betaCantorSet`
($\Omega_\beta$) for $\beta \in (0, 1)$, and the $\beta$-Cantor staircase function
`Real.betaCantorFn` ($f_\beta$), establishing exact series evaluations, plateau values on
complementary gaps, self-similarity functional equations, continuity, almost-everywhere zero
derivative, and the inverse identity $f_\beta(\frac{1 - t}{t} C_t(y)) = y$.

## Main declarations

- `Real.dyadicDigit`: the $k$-th dyadic digit $\rho_k(x) \in \{0, 1\}$ ($k \ge 1$) of
  $x \in [0, 1]$ (agreeing with `Real.digits x 2` on $[0, 1)$ and taking digit $1$ at $x = 1$),
  with series recovery `Real.tsum_dyadicDigit_eq` and shift relation `Real.dyadicDigit_add_one`.
- `Real.dyadicPowerSeriesPartial`, `Real.dyadicPowerSeries`: the finite partial sum
  $C_{P,t}(x) = \sum_{n=0}^{P-1} \rho_{n+1}(x) t^{n+1}$ and infinite series
  $C_t(x) = \sum_{n=0}^{\infty} \rho_{n+1}(x) t^{n+1}$, convergence, geometric tail bounds,
  exact evaluations at $t = 1/2$ and $x \in \{0, 1/3, 1/2, 1\}$, Bernoulli shift functional
  equation `Real.dyadicPowerSeries_shift`, and strict monotonicity
  `Real.strictMonoOn_dyadicPowerSeries`.
- `Real.preBetaCantorSet`, `Real.betaCantorSet`, `Real.betaCantorCoding`: the pre-$\beta$-Cantor
  approximants, the middle-$\beta$ Cantor set $\Omega_\beta$, its symbolic coding map
  $\pi_\beta \colon (\mathbb{N} \to \mathrm{Bool}) \to \Omega_\beta$, self-similarity equation,
  compactness, Lebesgue nullity `Real.volume_betaCantorSet`, and coincidence with `cantorSet` at
  $\beta = 1/3$.
- `Real.betaCantorFn`: the $\beta$-Cantor staircase function $f_\beta \colon \mathbb{R} \to [0, 1]$,
  monotonicity, exact evaluation `Real.betaCantorFn_betaCantorCoding` on $\Omega_\beta$, plateau
  formula `Real.betaCantorFn_gap_eq` on all complementary intervals, self-similarity laws,
  continuity, almost-everywhere vanishing derivative `Real.ae_hasDerivAt_betaCantorFn`, and the
  inverse identity `Real.betaCantorFn_inv_dyadicPowerSeries` ($f_\beta(\frac{1-t}{t} C_t(y)) = y$).

## References

* Javier Rodríguez-Cuadrado, Jesús San Martín, *The Takagi Curve and the $\beta$-Cantor Function
  from Mechanical Laws*, arXiv:2012.01005 (2020) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped ENNReal

namespace Real

/-! ### Section 1: Dyadic Digit Expansion -/

section DyadicDigits

/-- The $k$-th dyadic digit $\rho_k(x) \in \{0, 1\}$ ($k \ge 1$) of $x \in [0, 1]$, matching
`Real.digits x 2 (k - 1)` on $[0, 1)$, taking digit $1$ at $x = 1$, and returning $0$ for
$k = 0$ or $x \notin [0, 1]$. -/
noncomputable def dyadicDigit (x : ℝ) : ℕ → ℝ
  | 0 => 0
  | n + 1 =>
    if x ∈ Set.Ico (0 : ℝ) 1 then (digits x 2 n : ℝ)
    else if x = 1 then 1 else 0

/-- Definitional expansion of `Real.dyadicDigit`. -/
theorem dyadicDigit_def (x : ℝ) (k : ℕ) :
    dyadicDigit x k = match k with
      | 0 => 0
      | n + 1 =>
        if x ∈ Set.Ico (0 : ℝ) 1 then (digits x 2 n : ℝ)
        else if x = 1 then 1 else 0 := by
  cases k <;> rfl

/-- At index `0`, `Real.dyadicDigit x 0` vanishes. -/
@[simp, grind =]
theorem dyadicDigit_zero_index (x : ℝ) : dyadicDigit x 0 = 0 :=
  rfl

/-- Successor-index unfolding of `Real.dyadicDigit`. -/
theorem dyadicDigit_succ (x : ℝ) (n : ℕ) :
    dyadicDigit x (n + 1) =
      if x ∈ Set.Ico (0 : ℝ) 1 then (digits x 2 n : ℝ)
      else if x = 1 then 1 else 0 :=
  rfl

/-- On `[0, 1)`, `Real.dyadicDigit x (n + 1)` equals the greedy binary digit `Real.digits x 2 n`. -/
@[simp, grind =]
theorem dyadicDigit_of_mem_Ico {x : ℝ} (hx : x ∈ Set.Ico (0 : ℝ) 1) (n : ℕ) :
    dyadicDigit x (n + 1) = (digits x 2 n : ℝ) := by
  simp [dyadicDigit_succ, hx]

/-- At `x = 1`, every positive-index dyadic digit equals `1`. -/
@[simp, grind =]
theorem dyadicDigit_one (n : ℕ) : dyadicDigit 1 (n + 1) = 1 := by
  simp [dyadicDigit_succ]

/-- At `x = 0`, every dyadic digit vanishes. -/
@[simp, grind =]
theorem dyadicDigit_zero (k : ℕ) : dyadicDigit 0 k = 0 := by
  cases k with
  | zero => rfl
  | succ n =>
    have h0 : (0 : ℝ) ∈ Set.Ico (0 : ℝ) 1 := ⟨le_rfl, zero_lt_one⟩
    rw [dyadicDigit_of_mem_Ico h0]
    simp [digits]

/-- Outside `[0, 1]`, every dyadic digit vanishes. -/
theorem dyadicDigit_of_notMem_Icc {x : ℝ} (hx : x ∉ Set.Icc (0 : ℝ) 1) (k : ℕ) :
    dyadicDigit x k = 0 := by
  cases k with
  | zero => rfl
  | succ n =>
    have h1 : x ∉ Set.Ico (0 : ℝ) 1 := by
      rw [Set.mem_Ico]
      exact fun h ↦ hx ⟨h.1, h.2.le⟩
    have h2 : x ≠ 1 := by
      intro h
      subst h
      exact hx ⟨zero_le_one, le_rfl⟩
    simp [dyadicDigit_succ, h1, h2]

/-- Every dyadic digit takes values in `{0, 1}`. -/
theorem dyadicDigit_mem_zero_one (x : ℝ) (k : ℕ) :
    dyadicDigit x k = 0 ∨ dyadicDigit x k = 1 := by
  cases k with
  | zero => exact Or.inl rfl
  | succ n =>
    rw [dyadicDigit_succ]
    split_ifs with hx h1
    · generalize digits x 2 n = d
      fin_cases d
      · exact Or.inl (by simp)
      · exact Or.inr (by simp)
    · exact Or.inr rfl
    · exact Or.inl rfl

/-- Every dyadic digit is nonnegative. -/
theorem dyadicDigit_nonneg (x : ℝ) (k : ℕ) : 0 ≤ dyadicDigit x k := by
  rcases dyadicDigit_mem_zero_one x k with h | h <;> rw [h]
  exact zero_le_one

/-- Every dyadic digit is at most `1`. -/
theorem dyadicDigit_le_one (x : ℝ) (k : ℕ) : dyadicDigit x k ≤ 1 := by
  rcases dyadicDigit_mem_zero_one x k with h | h <;> rw [h]
  exact zero_le_one

/-- The absolute value of every dyadic digit is at most `1`. -/
theorem abs_dyadicDigit_le_one (x : ℝ) (k : ℕ) : |dyadicDigit x k| ≤ 1 :=
  abs_le.mpr ⟨by linarith [dyadicDigit_nonneg x k], dyadicDigit_le_one x k⟩

/-- On `[0, 1)`, the dyadic digit sequence has infinitely many zeros (properness). -/
theorem isProperDigits_dyadicDigit {x : ℝ} (hx : x ∈ Set.Ico (0 : ℝ) 1) :
    ∀ N : ℕ, ∃ n ≥ N, dyadicDigit x (n + 1) = 0 := by
  intro N
  obtain ⟨n, hn, hlt⟩ := isProperDigits_digits one_lt_two hx N
  have h0 : (digits x 2 n : ℕ) = 0 := by omega
  exact ⟨n, hn, by simp [hx, h0]⟩

private noncomputable def dyadicFinSeq (x : ℝ) (n : ℕ) : Fin 2 :=
  if x ∈ Set.Ico (0 : ℝ) 1 then digits x 2 n else if x = 1 then 1 else 0

private lemma coe_dyadicFinSeq (x : ℝ) (n : ℕ) :
    (dyadicFinSeq x n : ℝ) = dyadicDigit x (n + 1) := by
  rw [dyadicDigit_succ, dyadicFinSeq]
  split_ifs <;> simp

private lemma ofDigits_dyadicFinSeq {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    ofDigits (dyadicFinSeq x) = x := by
  rcases lt_or_eq_of_le hx.2 with hlt | rfl
  · have hx' : x ∈ Set.Ico (0 : ℝ) 1 := ⟨hx.1, hlt⟩
    have hseq : dyadicFinSeq x = digits x 2 := funext fun n ↦ by simp [dyadicFinSeq, hx']
    rw [hseq, ofDigits_digits one_lt_two hx']
  · have hseq : dyadicFinSeq 1 = fun _ ↦ (Fin.last 1 : Fin 2) :=
      funext fun n ↦ by simp [dyadicFinSeq]
    rw [hseq, ofDigits_const_last_eq_one]

/-- Every `x ∈ [0, 1]` is the sum of its convergent binary digit series
`∑' n, dyadicDigit x (n + 1) * 2⁻¹ ^ (n + 1)`. -/
theorem hasSum_dyadicDigit {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    HasSum (fun n : ℕ ↦ dyadicDigit x (n + 1) * (2 : ℝ)⁻¹ ^ (n + 1)) x := by
  have hsum : HasSum (ofDigitsTerm (dyadicFinSeq x)) (ofDigits (dyadicFinSeq x)) := by
    rw [ofDigits]
    exact (@summable_ofDigitsTerm 2 (dyadicFinSeq x)).hasSum
  rw [ofDigits_dyadicFinSeq hx] at hsum
  exact hsum.congr_fun fun n ↦ by simp [ofDigitsTerm, coe_dyadicFinSeq, inv_pow]

/-- Binary series evaluation identity: for `x ∈ [0, 1]`,
`∑' n, dyadicDigit x (n + 1) * 2⁻¹ ^ (n + 1) = x`. -/
theorem tsum_dyadicDigit_eq {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    ∑' n : ℕ, dyadicDigit x (n + 1) * (2 : ℝ)⁻¹ ^ (n + 1) = x :=
  (hasSum_dyadicDigit hx).tsum_eq

/-- Bernoulli shift identity for dyadic digits on `[0, 1)`:
`dyadicDigit x (n + 2) = dyadicDigit (Int.fract (2 * x)) (n + 1)`. -/
theorem dyadicDigit_add_one {x : ℝ} (hx : x ∈ Set.Ico (0 : ℝ) 1) (n : ℕ) :
    dyadicDigit x (n + 2) = dyadicDigit (Int.fract (2 * x)) (n + 1) := by
  have hfr : Int.fract (2 * x) ∈ Set.Ico (0 : ℝ) 1 := ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
  rw [dyadicDigit_of_mem_Ico hx (n + 1), dyadicDigit_of_mem_Ico hfr n]
  simpa using congrArg (fun d : Fin 2 ↦ (d : ℝ)) (digits_add one_lt_two hx n 1)

/-- The first dyadic digit of `1 / 2` is `1`. -/
@[simp]
theorem dyadicDigit_half_one : dyadicDigit (2⁻¹ : ℝ) 1 = 1 := by
  have hdig : digits (2⁻¹ : ℝ) 2 = halfProperDigits := by
    rw [show (2⁻¹ : ℝ) = ofDigits halfProperDigits by rw [ofDigits_halfProperDigits, one_div]]
    exact digits_ofDigits_of_isProperDigits one_lt_two isProperDigits_halfProperDigits
  have hmem : (2⁻¹ : ℝ) ∈ Set.Ico (0 : ℝ) 1 := by constructor <;> norm_num
  rw [dyadicDigit_of_mem_Ico hmem 0, hdig, halfProperDigits_apply]
  norm_num

/-- All dyadic digits of `1 / 2` from index `2` onward vanish. -/
@[simp]
theorem dyadicDigit_half_add_two (n : ℕ) : dyadicDigit (2⁻¹ : ℝ) (n + 2) = 0 := by
  have hdig : digits (2⁻¹ : ℝ) 2 = halfProperDigits := by
    rw [show (2⁻¹ : ℝ) = ofDigits halfProperDigits by rw [ofDigits_halfProperDigits, one_div]]
    exact digits_ofDigits_of_isProperDigits one_lt_two isProperDigits_halfProperDigits
  have hmem : (2⁻¹ : ℝ) ∈ Set.Ico (0 : ℝ) 1 := by constructor <;> norm_num
  rw [dyadicDigit_of_mem_Ico hmem (n + 1), hdig, halfProperDigits_apply]
  simp

/-- The dyadic digits of `1 / 3` alternate between `0` and `1`:
`dyadicDigit (1 / 3) (n + 1) = (thirdBinaryDigits n : ℝ)`. -/
theorem dyadicDigit_third (n : ℕ) :
    dyadicDigit (3⁻¹ : ℝ) (n + 1) = (thirdBinaryDigits n : ℝ) := by
  have hdig : digits (3⁻¹ : ℝ) 2 = thirdBinaryDigits := by
    rw [show (3⁻¹ : ℝ) = ofDigits thirdBinaryDigits by rw [ofDigits_thirdBinaryDigits, one_div]]
    exact digits_ofDigits_of_isProperDigits one_lt_two isProperDigits_thirdBinaryDigits
  have hmem : (3⁻¹ : ℝ) ∈ Set.Ico (0 : ℝ) 1 := by constructor <;> norm_num
  rw [dyadicDigit_of_mem_Ico hmem n, hdig]

end DyadicDigits

/-! ### Section 2: Finite and Infinite Dyadic Power Series -/

section DyadicPowerSeries

/-- Finite dyadic power series $C_{P,t}(x) = \sum_{n=0}^{P-1} \rho_{n+1}(x) t^{n+1}$. -/
noncomputable def dyadicPowerSeriesPartial (P : ℕ) (t x : ℝ) : ℝ :=
  ∑ n ∈ Finset.range P, dyadicDigit x (n + 1) * t ^ (n + 1)

/-- Definitional expansion of `Real.dyadicPowerSeriesPartial`. -/
theorem dyadicPowerSeriesPartial_def (P : ℕ) (t x : ℝ) :
    dyadicPowerSeriesPartial P t x =
      ∑ n ∈ Finset.range P, dyadicDigit x (n + 1) * t ^ (n + 1) :=
  rfl

/-- Pointwise evaluation formula for `Real.dyadicPowerSeriesPartial`. -/
@[grind =]
theorem dyadicPowerSeriesPartial_apply (P : ℕ) (t x : ℝ) :
    dyadicPowerSeriesPartial P t x =
      ∑ n ∈ Finset.range P, dyadicDigit x (n + 1) * t ^ (n + 1) :=
  rfl

/-- At truncation order `P = 0`, `Real.dyadicPowerSeriesPartial 0 t x` vanishes. -/
@[simp]
theorem dyadicPowerSeriesPartial_zero (t x : ℝ) : dyadicPowerSeriesPartial 0 t x = 0 := by
  simp [dyadicPowerSeriesPartial]

/-- One-step recurrence for `Real.dyadicPowerSeriesPartial`. -/
theorem dyadicPowerSeriesPartial_succ (P : ℕ) (t x : ℝ) :
    dyadicPowerSeriesPartial (P + 1) t x =
      dyadicPowerSeriesPartial P t x + dyadicDigit x (P + 1) * t ^ (P + 1) :=
  Finset.sum_range_succ _ P

/-- Infinite dyadic power series $C_t(x) = \sum_{n=0}^{\infty} \rho_{n+1}(x) t^{n+1}$. -/
noncomputable def dyadicPowerSeries (t x : ℝ) : ℝ :=
  ∑' n : ℕ, dyadicDigit x (n + 1) * t ^ (n + 1)

/-- Definitional expansion of `Real.dyadicPowerSeries`. -/
theorem dyadicPowerSeries_def (t x : ℝ) :
    dyadicPowerSeries t x = ∑' n : ℕ, dyadicDigit x (n + 1) * t ^ (n + 1) :=
  rfl

/-- Pointwise evaluation formula for `Real.dyadicPowerSeries`. -/
@[grind =]
theorem dyadicPowerSeries_apply (t x : ℝ) :
    dyadicPowerSeries t x = ∑' n : ℕ, dyadicDigit x (n + 1) * t ^ (n + 1) :=
  rfl

/-- Summability of the dyadic power series for `|t| < 1`. -/
theorem summable_dyadicPowerSeries (t x : ℝ) (ht : |t| < 1) :
    Summable (fun n : ℕ ↦ dyadicDigit x (n + 1) * t ^ (n + 1)) := by
  have hgeom : Summable (fun n : ℕ ↦ |t| * |t| ^ n) :=
    (summable_geometric_of_abs_lt_one (by simpa using ht)).mul_left |t|
  refine Summable.of_norm_bounded hgeom fun n ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_pow, pow_succ']
  exact (mul_le_mul_of_nonneg_right (abs_dyadicDigit_le_one x (n + 1))
    (mul_nonneg (abs_nonneg t) (pow_nonneg (abs_nonneg t) n))).trans_eq (one_mul _)

/-- `HasSum` witness for `Real.dyadicPowerSeries` when `|t| < 1`. -/
theorem hasSum_dyadicPowerSeries (t x : ℝ) (ht : |t| < 1) :
    HasSum (fun n : ℕ ↦ dyadicDigit x (n + 1) * t ^ (n + 1)) (dyadicPowerSeries t x) :=
  (summable_dyadicPowerSeries t x ht).hasSum

/-- Convergence of the finite partial sums $C_{P,t}(x)$ to $C_t(x)$ as $P \to \infty$ for
`|t| < 1`. -/
theorem tendsto_dyadicPowerSeriesPartial (t x : ℝ) (ht : |t| < 1) :
    Tendsto (fun P : ℕ ↦ dyadicPowerSeriesPartial P t x) atTop (𝓝 (dyadicPowerSeries t x)) :=
  (hasSum_dyadicPowerSeries t x ht).tendsto_sum_nat

/-- Nonnegativity of `Real.dyadicPowerSeriesPartial` for `0 ≤ t`. -/
theorem dyadicPowerSeriesPartial_nonneg {t : ℝ} (ht : 0 ≤ t) (P : ℕ) (x : ℝ) :
    0 ≤ dyadicPowerSeriesPartial P t x :=
  Finset.sum_nonneg fun n _ ↦ mul_nonneg (dyadicDigit_nonneg x (n + 1)) (pow_nonneg ht _)

/-- Nonnegativity of `Real.dyadicPowerSeries` for `0 ≤ t`. -/
theorem dyadicPowerSeries_nonneg {t : ℝ} (ht : 0 ≤ t) (x : ℝ) :
    0 ≤ dyadicPowerSeries t x :=
  tsum_nonneg fun n ↦ mul_nonneg (dyadicDigit_nonneg x (n + 1)) (pow_nonneg ht _)

private lemma sum_range_pow_succ_eq {t : ℝ} (ht : t ≠ 1) (P : ℕ) :
    ∑ n ∈ Finset.range P, t ^ (n + 1) = t * (1 - t ^ P) / (1 - t) := by
  simp_rw [pow_succ', ← Finset.mul_sum, geom_sum_eq ht]
  have hne : 1 - t ≠ 0 := sub_ne_zero.mpr ht.symm
  field_simp [hne]
  ring

/-- Geometric upper bound for `Real.dyadicPowerSeriesPartial` when `0 ≤ t < 1`. -/
theorem dyadicPowerSeriesPartial_le {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) (P : ℕ) (x : ℝ) :
    dyadicPowerSeriesPartial P t x ≤ t * (1 - t ^ P) / (1 - t) := by
  rw [← sum_range_pow_succ_eq ht1.ne P]
  refine Finset.sum_le_sum fun n _ ↦ ?_
  simpa using mul_le_mul_of_nonneg_right (dyadicDigit_le_one x (n + 1)) (pow_nonneg ht0 (n + 1))

/-- Monotonicity of partial sums up to the infinite sum for `0 ≤ t < 1`. -/
theorem dyadicPowerSeriesPartial_le_dyadicPowerSeries {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1)
    (P : ℕ) (x : ℝ) : dyadicPowerSeriesPartial P t x ≤ dyadicPowerSeries t x :=
  (summable_dyadicPowerSeries t x (abs_lt.mpr ⟨by linarith, ht1⟩)).sum_le_tsum
    (Finset.range P) fun n _ ↦ mul_nonneg (dyadicDigit_nonneg x (n + 1)) (pow_nonneg ht0 _)

/-- Quantitative geometric truncation bound `|C_t(x) - C_{P,t}(x)| ≤ |t|^(P+1) / (1 - |t|)`
for `|t| < 1`. -/
theorem abs_dyadicPowerSeries_sub_partial_le {t : ℝ} (ht : |t| < 1) (P : ℕ) (x : ℝ) :
    |dyadicPowerSeries t x - dyadicPowerSeriesPartial P t x| ≤ |t| ^ (P + 1) / (1 - |t|) := by
  have hsum := summable_dyadicPowerSeries t x ht
  have hsplit := hsum.sum_add_tsum_nat_add P
  have hdiff : dyadicPowerSeries t x - dyadicPowerSeriesPartial P t x =
      ∑' k : ℕ, dyadicDigit x (k + P + 1) * t ^ (k + P + 1) := by
    rw [dyadicPowerSeries_def, dyadicPowerSeriesPartial_def, ← hsplit]
    ring
  have hgeom : Summable (fun k : ℕ ↦ |t| ^ (P + 1) * |t| ^ k) :=
    (summable_geometric_of_abs_lt_one (by simpa using ht)).mul_left (|t| ^ (P + 1))
  have hnorm_shift : Summable (fun k : ℕ ↦ ‖dyadicDigit x (k + P + 1) * t ^ (k + P + 1)‖) := by
    simpa [Real.norm_eq_abs] using (summable_nat_add_iff P).mpr hsum.abs
  have hnorm : ‖∑' k : ℕ, dyadicDigit x (k + P + 1) * t ^ (k + P + 1)‖ ≤
      ∑' k : ℕ, |t| ^ (P + 1) * |t| ^ k := by
    refine (norm_tsum_le_tsum_norm hnorm_shift).trans ?_
    refine hnorm_shift.tsum_mono hgeom fun k ↦ ?_
    dsimp only
    rw [Real.norm_eq_abs, abs_mul, abs_pow, show k + P + 1 = (P + 1) + k by omega, pow_add]
    exact (mul_le_mul_of_nonneg_right (abs_dyadicDigit_le_one x _)
      (mul_nonneg (pow_nonneg (abs_nonneg t) (P + 1)) (pow_nonneg (abs_nonneg t) k))).trans_eq
      (one_mul _)
  rw [hdiff, ← Real.norm_eq_abs]
  refine hnorm.trans_eq ?_
  rw [tsum_mul_left, tsum_geometric_of_abs_lt_one (by simpa using ht), div_eq_mul_inv]

/-- Geometric upper bound `C_t(x) ≤ t / (1 - t)` for `0 ≤ t < 1`. -/
theorem dyadicPowerSeries_le {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) (x : ℝ) :
    dyadicPowerSeries t x ≤ t / (1 - t) := by
  have h := abs_dyadicPowerSeries_sub_partial_le (abs_lt.mpr ⟨by linarith, ht1⟩) 0 x
  rw [dyadicPowerSeriesPartial_zero, sub_zero, pow_one, abs_of_nonneg ht0,
    abs_of_nonneg (dyadicPowerSeries_nonneg ht0 x)] at h
  exact h

/-- At `x = 0`, `Real.dyadicPowerSeriesPartial P t 0` vanishes. -/
@[simp]
theorem dyadicPowerSeriesPartial_zero_arg (P : ℕ) (t : ℝ) :
    dyadicPowerSeriesPartial P t 0 = 0 := by
  simp only [dyadicPowerSeriesPartial, dyadicDigit_zero, zero_mul, Finset.sum_const_zero]

/-- At `x = 0`, `Real.dyadicPowerSeries t 0` vanishes. -/
@[simp]
theorem dyadicPowerSeries_zero (t : ℝ) : dyadicPowerSeries t 0 = 0 := by
  simp only [dyadicPowerSeries, dyadicDigit_zero, zero_mul, tsum_zero]

/-- At `x = 1`, `Real.dyadicPowerSeriesPartial P t 1 = t * (1 - t ^ P) / (1 - t)` for `t ≠ 1`. -/
theorem dyadicPowerSeriesPartial_one (P : ℕ) {t : ℝ} (ht : t ≠ 1) :
    dyadicPowerSeriesPartial P t 1 = t * (1 - t ^ P) / (1 - t) := by
  simp only [dyadicPowerSeriesPartial, dyadicDigit_one, one_mul]
  exact sum_range_pow_succ_eq ht P

/-- At `x = 1`, `Real.dyadicPowerSeries t 1 = t / (1 - t)` for `|t| < 1`. -/
theorem dyadicPowerSeries_one {t : ℝ} (ht : |t| < 1) :
    dyadicPowerSeries t 1 = t / (1 - t) := by
  simp only [dyadicPowerSeries, dyadicDigit_one, one_mul, pow_succ', tsum_mul_left,
    tsum_geometric_of_abs_lt_one (by simpa using ht), div_eq_mul_inv]

/-- At `x = 1 / 2`, `Real.dyadicPowerSeriesPartial P t (1 / 2) = t` for every `P ≥ 1`. -/
theorem dyadicPowerSeriesPartial_half_arg {P : ℕ} (hP : 1 ≤ P) (t : ℝ) :
    dyadicPowerSeriesPartial P t (1 / 2) = t := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hP
  rw [dyadicPowerSeriesPartial, Finset.sum_range_succ']
  simp

/-- At `x = 2⁻¹`, `Real.dyadicPowerSeries t (2⁻¹ : ℝ) = t` for every `t : ℝ`. -/
@[simp]
theorem dyadicPowerSeries_inv_two_arg (t : ℝ) : dyadicPowerSeries t (2⁻¹ : ℝ) = t := by
  rw [dyadicPowerSeries, tsum_eq_single 0]
  · simp
  · intro n hn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    simp

/-- At `x = 1 / 2`, `Real.dyadicPowerSeries t (1 / 2) = t` for every `t : ℝ`. -/
theorem dyadicPowerSeries_half_arg (t : ℝ) : dyadicPowerSeries t (1 / 2) = t := by
  simpa only [one_div] using dyadicPowerSeries_inv_two_arg t

/-- At `t = 1 / 2`, `Real.dyadicPowerSeries (1 / 2) x = x` for every `x ∈ [0, 1]`. -/
theorem dyadicPowerSeries_half {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    dyadicPowerSeries (1 / 2) x = x := by
  simpa [dyadicPowerSeries, one_div] using tsum_dyadicDigit_eq hx

/-- At `x = 1 / 3`, `Real.dyadicPowerSeries t (1 / 3) = t ^ 2 / (1 - t ^ 2)` for `|t| < 1`. -/
theorem dyadicPowerSeries_third_arg {t : ℝ} (ht : |t| < 1) :
    dyadicPowerSeries t (1 / 3) = t ^ 2 / (1 - t ^ 2) := by
  have ht2 : |t ^ 2| < 1 := by
    rw [abs_pow]
    exact pow_lt_one₀ (abs_nonneg t) ht two_ne_zero
  let f : ℕ → ℝ := fun n ↦ dyadicDigit (1 / 3) (n + 1) * t ^ (n + 1)
  have hsum : Summable f := summable_dyadicPowerSeries t (1 / 3) ht
  have heven_sum : Summable (fun k : ℕ ↦ f (2 * k)) :=
    hsum.comp_injective fun a b h ↦ by omega
  have hodd_sum : Summable (fun k : ℕ ↦ f (2 * k + 1)) :=
    hsum.comp_injective fun a b h ↦ by omega
  have heven : (∑' k : ℕ, f (2 * k)) = 0 := by
    have h0 : ∀ k : ℕ, f (2 * k) = 0 := fun k ↦ by
      dsimp [f]
      rw [one_div, dyadicDigit_third (2 * k), thirdBinaryDigits_apply]
      simp
    simp_rw [h0, tsum_zero]
  have hodd : (∑' k : ℕ, f (2 * k + 1)) = t ^ 2 / (1 - t ^ 2) := by
    have h1 : ∀ k : ℕ, f (2 * k + 1) = t ^ 2 * (t ^ 2) ^ k := fun k ↦ by
      dsimp [f]
      rw [one_div, dyadicDigit_third (2 * k + 1), thirdBinaryDigits_apply]
      have hmod : (2 * k + 1) % 2 = 1 := by omega
      simp [hmod]
      ring
    simp_rw [h1]
    rw [tsum_mul_left, tsum_geometric_of_abs_lt_one ht2, div_eq_mul_inv]
  change (∑' n : ℕ, f n) = t ^ 2 / (1 - t ^ 2)
  rw [← tsum_even_add_odd heven_sum hodd_sum, heven, zero_add, hodd]

/-- Bernoulli shift functional equation for `Real.dyadicPowerSeries` on `[0, 1)`:
`C_t(x) = ρ₁(x) t + t C_t(Int.fract (2x))` for `|t| < 1`. -/
theorem dyadicPowerSeries_shift {t x : ℝ} (ht : |t| < 1) (hx : x ∈ Set.Ico (0 : ℝ) 1) :
    dyadicPowerSeries t x =
      dyadicDigit x 1 * t + t * dyadicPowerSeries t (Int.fract (2 * x)) := by
  have hsum := summable_dyadicPowerSeries t x ht
  rw [dyadicPowerSeries, ← hsum.sum_add_tsum_nat_add 1, Finset.sum_range_one, pow_one]
  congr 1
  have htail : (fun n : ℕ ↦ dyadicDigit x (n + 1 + 1) * t ^ (n + 1 + 1)) =
      fun n : ℕ ↦ t * (dyadicDigit (Int.fract (2 * x)) (n + 1) * t ^ (n + 1)) := by
    ext n
    rw [show n + 1 + 1 = n + 2 by omega, dyadicDigit_add_one hx n]
    ring
  rw [htail, tsum_mul_left, dyadicPowerSeries]

/-- For every `t ∈ (0, 1 / 2)`, `x ↦ C_t(x)` is strictly increasing on `[0, 1]`. -/
theorem strictMonoOn_dyadicPowerSeries {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    StrictMonoOn (dyadicPowerSeries t) (Set.Icc (0 : ℝ) 1) := by
  classical
  intro x hx y hy hxy
  have hxIco : x ∈ Set.Ico (0 : ℝ) 1 := ⟨hx.1, hxy.trans_le hy.2⟩
  let a : ℕ → Fin 2 := dyadicFinSeq x
  let b : ℕ → Fin 2 := dyadicFinSeq y
  have hab_ne : a ≠ b := fun heq ↦ hxy.ne (by
    rw [← ofDigits_dyadicFinSeq hx, ← ofDigits_dyadicFinSeq hy]
    exact congrArg ofDigits heq)
  let n : ℕ := Nat.find (Function.ne_iff.mp hab_ne)
  have hpre : ∀ i < n, a i = b i := fun i hi ↦ not_ne_iff.mp (Nat.find_min _ hi)
  have hne_n : a n ≠ b n := Nat.find_spec (Function.ne_iff.mp hab_ne)
  have hlt_n : a n < b n := by
    rcases lt_or_gt_of_ne hne_n with hlt | hgt
    · exact hlt
    · exfalso
      rcases lt_or_eq_of_le hy.2 with hy1 | rfl
      · have hyIco : y ∈ Set.Ico (0 : ℝ) 1 := ⟨hy.1, hy1⟩
        have hb_prop : IsProperDigits b := by
          have hseq : b = digits y 2 := funext fun k ↦ by simp [b, dyadicFinSeq, hyIco]
          exact hseq ▸ isProperDigits_digits one_lt_two hyIco
        have hyx : y < x := by
          rw [← ofDigits_dyadicFinSeq hx, ← ofDigits_dyadicFinSeq hy]
          exact hb_prop.ofDigits_lt_ofDigits_of_lt one_lt_two (fun i hi ↦ (hpre i hi).symm) hgt
        exact hxy.asymm hyx
      · have hb1 : b n = 1 := by simp [b, dyadicFinSeq]
        have han_lt : (a n : ℕ) < 2 := (a n).isLt
        have hgt_val : (b n : ℕ) < (a n : ℕ) := Fin.lt_def.mp hgt
        rw [hb1] at hgt_val
        omega
  have han0 : (a n : ℝ) = 0 := by
    have hval : (a n : ℕ) = 0 := by omega
    exact_mod_cast hval
  have hbn1 : (b n : ℝ) = 1 := by
    have hval : (b n : ℕ) = 1 := by omega
    exact_mod_cast hval
  have ht_abs : |t| < 1 := abs_lt.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hsum_x := summable_dyadicPowerSeries t x ht_abs
  have hsum_y := summable_dyadicPowerSeries t y ht_abs
  have hsplit_x := hsum_x.sum_add_tsum_nat_add (n + 1)
  have hsplit_y := hsum_y.sum_add_tsum_nat_add (n + 1)
  have hprefix : ∑ i ∈ Finset.range n, dyadicDigit x (i + 1) * t ^ (i + 1) =
      ∑ i ∈ Finset.range n, dyadicDigit y (i + 1) * t ^ (i + 1) :=
    Finset.sum_congr rfl fun i hi ↦ by
      rw [← coe_dyadicFinSeq, ← coe_dyadicFinSeq]
      exact congrArg (fun d : Fin 2 ↦ (d : ℝ) * t ^ (i + 1)) (hpre i (Finset.mem_range.mp hi))
  have htail_ge : -(t ^ (n + 2) / (1 - t)) ≤
      (∑' k : ℕ, dyadicDigit y (k + (n + 1) + 1) * t ^ (k + (n + 1) + 1)) -
        (∑' k : ℕ, dyadicDigit x (k + (n + 1) + 1) * t ^ (k + (n + 1) + 1)) := by
    have htx : Summable (fun k : ℕ ↦ dyadicDigit x (k + (n + 1) + 1) * t ^ (k + (n + 1) + 1)) :=
      (summable_nat_add_iff (n + 1)).mpr hsum_x
    have hty : Summable (fun k : ℕ ↦ dyadicDigit y (k + (n + 1) + 1) * t ^ (k + (n + 1) + 1)) :=
      (summable_nat_add_iff (n + 1)).mpr hsum_y
    have hgeom : Summable (fun k : ℕ ↦ -(t ^ (n + 2) * t ^ k)) :=
      ((summable_geometric_of_lt_one ht.1.le (by linarith [ht.2])).mul_left (t ^ (n + 2))).neg
    rw [← hty.tsum_sub htx]
    refine le_trans ?_ (hgeom.tsum_mono (hty.sub htx) fun k ↦ ?_)
    · rw [tsum_neg, tsum_mul_left, tsum_geometric_of_lt_one ht.1.le (by linarith [ht.2]),
        div_eq_mul_inv]
    · have hd_ge : -1 ≤ dyadicDigit y (k + (n + 1) + 1) - dyadicDigit x (k + (n + 1) + 1) := by
        linarith [dyadicDigit_nonneg y (k + (n + 1) + 1), dyadicDigit_le_one x (k + (n + 1) + 1)]
      have hpow_eq : t ^ (k + (n + 1) + 1) = t ^ (n + 2) * t ^ k := by
        rw [show k + (n + 1) + 1 = (n + 2) + k by omega, pow_add]
      rw [← sub_mul, hpow_eq]
      have hnonneg : 0 ≤ t ^ (n + 2) * t ^ k :=
        mul_nonneg (pow_nonneg ht.1.le _) (pow_nonneg ht.1.le _)
      simpa [neg_mul] using mul_le_mul_of_nonneg_right hd_ge hnonneg
  have hgap : 0 < t ^ (n + 1) - t ^ (n + 2) / (1 - t) := by
    have h1t : 0 < 1 - t := by linarith [ht.2]
    have h12t : 0 < 1 - 2 * t := by linarith [ht.2]
    have hpow_pos : 0 < t ^ (n + 1) := pow_pos ht.1 (n + 1)
    rw [sub_pos, div_lt_iff₀ h1t]
    have hsub : t ^ (n + 1) * (1 - t) - t ^ (n + 2) = t ^ (n + 1) * (1 - 2 * t) := by ring
    linarith [mul_pos hpow_pos h12t]
  rw [dyadicPowerSeries_def, dyadicPowerSeries_def, ← hsplit_x, ← hsplit_y,
    Finset.sum_range_succ, Finset.sum_range_succ, hprefix, ← coe_dyadicFinSeq x n,
    ← coe_dyadicFinSeq y n]
  change _ + (a n : ℝ) * t ^ (n + 1) + _ < _ + (b n : ℝ) * t ^ (n + 1) + _
  rw [han0, hbn1]
  linarith

end DyadicPowerSeries

/-! ### Section 3: The $\beta$-Cantor Set and Symbolic Coding -/

section BetaCantorSet

/-- The $n$-th pre-$\beta$-Cantor approximant $K_n(\beta) \subseteq [0, 1]$, obtained from $[0, 1]$
by inductively applying the two similarities $z \mapsto \frac{1-\beta}{2} z$ and
$z \mapsto \frac{1-\beta}{2} z + \frac{1+\beta}{2}$. -/
noncomputable def preBetaCantorSet (β : ℝ) : ℕ → Set ℝ
  | 0 => Set.Icc 0 1
  | n + 1 =>
    (fun x : ℝ ↦ ((1 - β) / 2) * x) '' preBetaCantorSet β n ∪
      (fun x : ℝ ↦ ((1 - β) / 2) * x + (1 + β) / 2) '' preBetaCantorSet β n

/-- Definitional expansion of `Real.preBetaCantorSet`. -/
theorem preBetaCantorSet_def (β : ℝ) (n : ℕ) :
    preBetaCantorSet β n = match n with
      | 0 => Set.Icc 0 1
      | k + 1 =>
        (fun x : ℝ ↦ ((1 - β) / 2) * x) '' preBetaCantorSet β k ∪
          (fun x : ℝ ↦ ((1 - β) / 2) * x + (1 + β) / 2) '' preBetaCantorSet β k := by
  cases n <;> rfl

/-- At level `0`, `Real.preBetaCantorSet β 0 = Set.Icc 0 1`. -/
@[simp]
theorem preBetaCantorSet_zero (β : ℝ) : preBetaCantorSet β 0 = Set.Icc 0 1 := rfl

/-- Successor step of `Real.preBetaCantorSet`. -/
@[simp]
theorem preBetaCantorSet_succ (β : ℝ) (n : ℕ) :
    preBetaCantorSet β (n + 1) =
      (fun x : ℝ ↦ ((1 - β) / 2) * x) '' preBetaCantorSet β n ∪
        (fun x : ℝ ↦ ((1 - β) / 2) * x + (1 + β) / 2) '' preBetaCantorSet β n := rfl

/-- The middle-$\beta$ Cantor set $\Omega_\beta = \bigcap_{n=0}^{\infty} K_n(\beta)$. -/
noncomputable def betaCantorSet (β : ℝ) : Set ℝ := ⋂ n : ℕ, preBetaCantorSet β n

/-- Definitional expansion of `Real.betaCantorSet`. -/
theorem betaCantorSet_def (β : ℝ) :
    betaCantorSet β = ⋂ n : ℕ, preBetaCantorSet β n := rfl

/-- Membership characterization for `Real.betaCantorSet`. -/
@[simp, grind =]
theorem mem_betaCantorSet_iff {β x : ℝ} :
    x ∈ betaCantorSet β ↔ ∀ n : ℕ, x ∈ preBetaCantorSet β n := Set.mem_iInter

/-- Every `x ∈ Real.betaCantorSet β` lies in `[0, 1]`. -/
theorem betaCantorSet_subset_unitInterval (β : ℝ) : betaCantorSet β ⊆ Set.Icc 0 1 :=
  Set.iInter_subset _ 0

/-- For every `β : ℝ`, `Real.betaCantorSet β` is bounded. -/
theorem isBounded_betaCantorSet (β : ℝ) : Bornology.IsBounded (betaCantorSet β) :=
  isCompact_Icc.isBounded.subset (betaCantorSet_subset_unitInterval β)

/-- For `β ∈ [-1, 1]`, the approximants `Real.preBetaCantorSet β` are antitone. -/
theorem preBetaCantorSet_antitone {β : ℝ} (hβ : β ∈ Set.Icc (-1 : ℝ) 1) :
    Antitone (preBetaCantorSet β) := by
  refine antitone_nat_of_succ_le fun n ↦ ?_
  induction n with
  | zero =>
    rintro _ (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩)
    · have h1 : 0 ≤ (1 - β) / 2 := by linarith [hβ.2]
      have h2 : (1 - β) / 2 ≤ 1 := by linarith [hβ.1]
      exact ⟨mul_nonneg h1 hx.1, (mul_le_mul_of_nonneg_left hx.2 h1).trans (by linarith)⟩
    · have h1 : 0 ≤ (1 - β) / 2 := by linarith [hβ.2]
      exact ⟨by linarith [mul_nonneg h1 hx.1, hβ.1],
        by linarith [mul_le_mul_of_nonneg_left hx.2 h1]⟩
  | succ n ih =>
    rintro _ (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩)
    · exact Or.inl ⟨x, ih hx, rfl⟩
    · exact Or.inr ⟨x, ih hx, rfl⟩

/-- Every `preBetaCantorSet β n` is closed when `β ≠ 1`. -/
theorem isClosed_preBetaCantorSet {β : ℝ} (hβ : β ≠ 1) (n : ℕ) :
    IsClosed (preBetaCantorSet β n) := by
  have ht_ne : (1 - β) / 2 ≠ 0 := div_ne_zero (sub_ne_zero.mpr hβ.symm) two_ne_zero
  let f := Homeomorph.mulLeft₀ ((1 - β) / 2) ht_ne
  let g := f.trans (Homeomorph.addRight ((1 + β) / 2))
  induction n with
  | zero => exact isClosed_Icc
  | succ n ih =>
    refine IsClosed.union ?_ ?_
    · have hf_eq : (fun x : ℝ ↦ ((1 - β) / 2) * x) '' preBetaCantorSet β n =
          f '' preBetaCantorSet β n := rfl
      rw [hf_eq]
      exact f.isClosedEmbedding.isClosed_iff_image_isClosed.mp ih
    · have hg_eq : (fun x : ℝ ↦ ((1 - β) / 2) * x + (1 + β) / 2) '' preBetaCantorSet β n =
          g '' preBetaCantorSet β n := rfl
      rw [hg_eq]
      exact g.isClosedEmbedding.isClosed_iff_image_isClosed.mp ih

/-- For `β ≠ 1`, `Real.betaCantorSet β` is closed. -/
theorem isClosed_betaCantorSet {β : ℝ} (hβ : β ≠ 1) : IsClosed (betaCantorSet β) :=
  isClosed_iInter (isClosed_preBetaCantorSet hβ)

/-- For `β ≠ 1`, `Real.betaCantorSet β` is compact. -/
theorem isCompact_betaCantorSet {β : ℝ} (hβ : β ≠ 1) : IsCompact (betaCantorSet β) :=
  isCompact_Icc.of_isClosed_subset (isClosed_betaCantorSet hβ)
    (betaCantorSet_subset_unitInterval β)

/-- Self-similarity equation for `Real.betaCantorSet`:
`Ω_β = ((1 - β) / 2) • Ω_β ∪ (((1 - β) / 2) • Ω_β + (1 + β) / 2)` for `β ∈ (0, 1)`. -/
theorem betaCantorSet_eq_union_halves {β : ℝ} (hβ : β ∈ Set.Ioo (0 : ℝ) 1) :
    betaCantorSet β =
      (fun x : ℝ ↦ ((1 - β) / 2) * x) '' betaCantorSet β ∪
        (fun x : ℝ ↦ ((1 - β) / 2) * x + (1 + β) / 2) '' betaCantorSet β := by
  have ht_ne : (1 - β) / 2 ≠ 0 := div_ne_zero (sub_ne_zero.mpr hβ.2.ne') two_ne_zero
  have hanti : Antitone (preBetaCantorSet β) :=
    preBetaCantorSet_antitone ⟨by linarith [hβ.1], hβ.2.le⟩
  have hbij1 : Function.Bijective (fun x : ℝ ↦ ((1 - β) / 2) * x) :=
    mulLeft_bijective₀ _ ht_ne
  have hbij2 : Function.Bijective (fun x : ℝ ↦ ((1 - β) / 2) * x + (1 + β) / 2) :=
    (AddGroup.addRight_bijective ((1 + β) / 2)).comp hbij1
  simp only [betaCantorSet]
  rw [Set.image_iInter hbij1, Set.image_iInter hbij2]
  simp_rw [← Function.comp_def,
    ← Set.iInter_union_of_antitone
      (Set.monotone_image.comp_antitone hanti)
      (Set.monotone_image.comp_antitone hanti),
    Function.comp_def, ← preBetaCantorSet_succ]
  exact (hanti.iInter_nat_add 1).symm

/-- At `β = 1 / 3`, `Real.betaCantorSet (1 / 3)` coincides with Mathlib's `cantorSet`. -/
theorem betaCantorSet_one_third : betaCantorSet (1 / 3) = cantorSet := by
  have hpre : ∀ n : ℕ, preBetaCantorSet (1 / 3) n = preCantorSet n := fun n ↦ by
    induction n with
    | zero => rfl
    | succ n ih =>
      simp only [preBetaCantorSet_succ, preCantorSet_succ, ih]
      congr 1 <;> ext x <;> ring_nf
  simp only [betaCantorSet, cantorSet, hpre]

/-- Symbolic coding map $\pi_\beta \colon (\mathbb{N} \to \mathrm{Bool}) \to \Omega_\beta$ sending
a binary stream $s$ to $\sum_{n=0}^{\infty} \frac{1+\beta}{2} \mathbf{1}_{s_n}
\left(\frac{1-\beta}{2}\right)^n$. -/
noncomputable def betaCantorCoding (β : ℝ) (s : ℕ → Bool) : ℝ :=
  ∑' n : ℕ, ((1 + β) / 2) * (cond (s n) (1 : ℝ) 0) * ((1 - β) / 2) ^ n

/-- Definitional expansion of `Real.betaCantorCoding`. -/
theorem betaCantorCoding_def (β : ℝ) (s : ℕ → Bool) :
    betaCantorCoding β s =
      ∑' n : ℕ, ((1 + β) / 2) * (cond (s n) (1 : ℝ) 0) * ((1 - β) / 2) ^ n :=
  rfl

/-- Pointwise series formula for `Real.betaCantorCoding`. -/
@[simp, grind =]
theorem betaCantorCoding_apply (β : ℝ) (s : ℕ → Bool) :
    betaCantorCoding β s =
      ∑' n : ℕ, ((1 + β) / 2) * (cond (s n) (1 : ℝ) 0) * ((1 - β) / 2) ^ n :=
  rfl

private lemma betaCantorCoding_term_nonneg {β : ℝ} (hβ : β ∈ Set.Ioo (0 : ℝ) 1) (b : Bool)
    (n : ℕ) : 0 ≤ ((1 + β) / 2) * (cond b (1 : ℝ) 0) * ((1 - β) / 2) ^ n := by
  have ht0 : 0 ≤ (1 - β) / 2 := by linarith [hβ.2]
  have h1b : 0 ≤ (1 + β) / 2 := by linarith [hβ.1]
  cases b
  · simp only [Bool.cond_false, mul_zero, zero_mul, le_refl]
  · simp only [Bool.cond_true, mul_one]
    exact mul_nonneg h1b (pow_nonneg ht0 n)

private lemma betaCantorCoding_term_le {β : ℝ} (hβ : β ∈ Set.Ioo (0 : ℝ) 1) (b : Bool)
    (n : ℕ) :
    ((1 + β) / 2) * (cond b (1 : ℝ) 0) * ((1 - β) / 2) ^ n ≤
      ((1 + β) / 2) * ((1 - β) / 2) ^ n := by
  have ht0 : 0 ≤ (1 - β) / 2 := by linarith [hβ.2]
  have h1b : 0 ≤ (1 + β) / 2 := by linarith [hβ.1]
  cases b
  · simp only [Bool.cond_false, mul_zero, zero_mul]
    exact mul_nonneg h1b (pow_nonneg ht0 n)
  · simp only [Bool.cond_true, mul_one, le_refl]

private lemma summable_betaCantorCoding {β : ℝ} (hβ : β ∈ Set.Ioo (0 : ℝ) 1) (s : ℕ → Bool) :
    Summable (fun n : ℕ ↦ ((1 + β) / 2) * (cond (s n) (1 : ℝ) 0) * ((1 - β) / 2) ^ n) := by
  have hgeom : Summable (fun n : ℕ ↦ ((1 + β) / 2) * ((1 - β) / 2) ^ n) :=
    (summable_geometric_of_lt_one (by linarith [hβ.2]) (by linarith [hβ.1])).mul_left
      ((1 + β) / 2)
  exact Summable.of_nonneg_of_le (fun n ↦ betaCantorCoding_term_nonneg hβ (s n) n)
    (fun n ↦ betaCantorCoding_term_le hβ (s n) n) hgeom

/-- Every coded point `Real.betaCantorCoding β s` lies in `[0, 1]` for `β ∈ (0, 1)`. -/
theorem betaCantorCoding_mem_Icc {β : ℝ} (hβ : β ∈ Set.Ioo (0 : ℝ) 1) (s : ℕ → Bool) :
    betaCantorCoding β s ∈ Set.Icc (0 : ℝ) 1 := by
  have ht0 : 0 ≤ (1 - β) / 2 := by linarith [hβ.2]
  have ht1 : (1 - β) / 2 < 1 := by linarith [hβ.1]
  have hgeom : Summable (fun n : ℕ ↦ ((1 + β) / 2) * ((1 - β) / 2) ^ n) :=
    (summable_geometric_of_lt_one ht0 ht1).mul_left ((1 + β) / 2)
  refine ⟨tsum_nonneg fun n ↦ betaCantorCoding_term_nonneg hβ (s n) n, ?_⟩
  have hle : betaCantorCoding β s ≤ ∑' n : ℕ, ((1 + β) / 2) * ((1 - β) / 2) ^ n :=
    (summable_betaCantorCoding hβ s).tsum_mono hgeom fun n ↦ betaCantorCoding_term_le hβ (s n) n
  rw [tsum_mul_left, tsum_geometric_of_lt_one ht0 ht1] at hle
  have h1 : ((1 + β) / 2) * (1 - (1 - β) / 2)⁻¹ = 1 := by
    have h1t : (1 : ℝ) - (1 - β) / 2 = (1 + β) / 2 := by ring
    rw [h1t, mul_inv_cancel₀ (by linarith [hβ.1])]
  linarith

/-- Self-similarity shift identity for `Real.betaCantorCoding`. -/
theorem betaCantorCoding_shift {β : ℝ} (hβ : β ∈ Set.Ioo (0 : ℝ) 1) (s : ℕ → Bool) :
    betaCantorCoding β s =
      ((1 - β) / 2) * betaCantorCoding β (fun n ↦ s (n + 1)) +
        if s 0 then (1 + β) / 2 else 0 := by
  have hsum := summable_betaCantorCoding hβ s
  rw [betaCantorCoding, ← hsum.sum_add_tsum_nat_add 1, Finset.sum_range_one, pow_zero, mul_one]
  have htail :
      ∑' k : ℕ, ((1 + β) / 2) * (cond (s (k + 1)) (1 : ℝ) 0) * ((1 - β) / 2) ^ (k + 1) =
        ((1 - β) / 2) * betaCantorCoding β (fun n ↦ s (n + 1)) := by
    rw [betaCantorCoding, ← tsum_mul_left]
    congr 1
    ext k
    ring
  rw [htail]
  cases s 0 <;> simp [add_comm]

/-- Quantitative strict lexicographic gap for `Real.betaCantorCoding`: if `s` and `s'` agree
before index `n` with `s n = false` and `s' n = true`, then
`π_β(s) + β ((1 - β) / 2)^n ≤ π_β(s')`. -/
theorem betaCantorCoding_strictLex {β : ℝ} (hβ : β ∈ Set.Ioo (0 : ℝ) 1) {s s' : ℕ → Bool}
    {n : ℕ} (hpre : ∀ i < n, s i = s' i) (hsn : s n = false) (hs'n : s' n = true) :
    betaCantorCoding β s + β * ((1 - β) / 2) ^ n ≤ betaCantorCoding β s' := by
  let t : ℝ := (1 - β) / 2
  have ht0 : 0 ≤ t := by dsimp [t]; linarith [hβ.2]
  have ht1 : t < 1 := by dsimp [t]; linarith [hβ.1]
  have hsum := summable_betaCantorCoding hβ s
  have hsum' := summable_betaCantorCoding hβ s'
  have hsplit := hsum.sum_add_tsum_nat_add (n + 1)
  have hsplit' := hsum'.sum_add_tsum_nat_add (n + 1)
  have hpref :
      (∑ i ∈ Finset.range n, ((1 + β) / 2) * (cond (s i) (1 : ℝ) 0) * t ^ i) =
        ∑ i ∈ Finset.range n, ((1 + β) / 2) * (cond (s' i) (1 : ℝ) 0) * t ^ i :=
    Finset.sum_congr rfl fun i hi ↦ by rw [hpre i (Finset.mem_range.mp hi)]
  have htail_ge : -t ^ (n + 1) ≤
      (∑' k : ℕ, ((1 + β) / 2) * (cond (s' (k + (n + 1))) (1 : ℝ) 0) * t ^ (k + (n + 1))) -
        (∑' k : ℕ, ((1 + β) / 2) * (cond (s (k + (n + 1))) (1 : ℝ) 0) * t ^ (k + (n + 1))) := by
    have hts : Summable (fun k : ℕ ↦
        ((1 + β) / 2) * (cond (s (k + (n + 1))) (1 : ℝ) 0) * t ^ (k + (n + 1))) :=
      (summable_nat_add_iff (n + 1)).mpr hsum
    have hts' : Summable (fun k : ℕ ↦
        ((1 + β) / 2) * (cond (s' (k + (n + 1))) (1 : ℝ) 0) * t ^ (k + (n + 1))) :=
      (summable_nat_add_iff (n + 1)).mpr hsum'
    have hgeom : Summable (fun k : ℕ ↦ -(((1 + β) / 2) * t ^ (n + 1) * t ^ k)) :=
      ((summable_geometric_of_lt_one ht0 ht1).mul_left (((1 + β) / 2) * t ^ (n + 1))).neg
    rw [← hts'.tsum_sub hts]
    refine le_trans ?_ (hgeom.tsum_mono (hts'.sub hts) fun k ↦ ?_)
    · rw [tsum_neg, tsum_mul_left, tsum_geometric_of_lt_one ht0 ht1]
      have h1t : (1 : ℝ) - t = (1 + β) / 2 := by dsimp [t]; ring
      rw [h1t, mul_right_comm, mul_inv_cancel₀ (by linarith [hβ.1]), one_mul]
    · have hpow : t ^ (k + (n + 1)) = t ^ (n + 1) * t ^ k := by
        rw [show k + (n + 1) = (n + 1) + k by omega, pow_add]
      rw [hpow]
      have hpos : 0 ≤ ((1 + β) / 2) * (t ^ (n + 1) * t ^ k) :=
        mul_nonneg (by linarith [hβ.1]) (mul_nonneg (pow_nonneg ht0 _) (pow_nonneg ht0 _))
      cases s' (k + (n + 1)) <;> cases s (k + (n + 1)) <;> simp <;> linarith
  have hdiff_n : ((1 + β) / 2) * t ^ n - t ^ (n + 1) = β * t ^ n := by
    dsimp [t]
    ring
  rw [betaCantorCoding_def, betaCantorCoding_def, ← hsplit, ← hsplit', Finset.sum_range_succ,
    Finset.sum_range_succ, hpref, hsn, hs'n]
  simp only [Bool.cond_false, Bool.cond_true, mul_zero, zero_mul, add_zero, mul_one]
  linarith

/-- For `β ∈ (0, 1)`, the coding map `Real.betaCantorCoding β` is injective on `ℕ → Bool`. -/
theorem injective_betaCantorCoding {β : ℝ} (hβ : β ∈ Set.Ioo (0 : ℝ) 1) :
    Function.Injective (betaCantorCoding β) := by
  classical
  intro s s' heq
  by_contra hne
  let n : ℕ := Nat.find (Function.ne_iff.mp hne)
  have hpre : ∀ i < n, s i = s' i := fun i hi ↦ not_ne_iff.mp (Nat.find_min _ hi)
  have hspec : s n ≠ s' n := Nat.find_spec (Function.ne_iff.mp hne)
  have hpos : 0 < β * ((1 - β) / 2) ^ n :=
    mul_pos hβ.1 (pow_pos (by linarith [hβ.2]) n)
  cases hsn : s n <;> cases hs'n : s' n
  · exact hspec (hsn.trans hs'n.symm)
  · have hle := betaCantorCoding_strictLex hβ hpre hsn hs'n; linarith
  · have hle := betaCantorCoding_strictLex hβ (fun i hi ↦ (hpre i hi).symm) hs'n hsn; linarith
  · exact hspec (hsn.trans hs'n.symm)

private lemma betaCantorCoding_mem_preBetaCantorSet {β : ℝ} (hβ : β ∈ Set.Ioo (0 : ℝ) 1)
    (n : ℕ) (s : ℕ → Bool) : betaCantorCoding β s ∈ preBetaCantorSet β n := by
  induction n generalizing s with
  | zero => exact betaCantorCoding_mem_Icc hβ s
  | succ n ih =>
    rw [preBetaCantorSet_succ, betaCantorCoding_shift hβ s]
    cases hs0 : s 0
    · exact Or.inl ⟨betaCantorCoding β (fun k ↦ s (k + 1)), ih _, by simp⟩
    · exact Or.inr ⟨betaCantorCoding β (fun k ↦ s (k + 1)), ih _, by simp⟩

private noncomputable def betaCantorStep (β x : ℝ) : ℝ :=
  if x ≤ (1 - β) / 2 then x / ((1 - β) / 2) else (x - (1 + β) / 2) / ((1 - β) / 2)

private lemma betaCantorStep_mem {β x : ℝ} (hβ : β ∈ Set.Ioo (0 : ℝ) 1)
    (hx : x ∈ betaCantorSet β) :
    betaCantorStep β x ∈ betaCantorSet β ∧
      x = ((1 - β) / 2) * betaCantorStep β x +
        (if decide (¬ x ≤ (1 - β) / 2) then (1 + β) / 2 else 0) := by
  have ht_pos : 0 < (1 - β) / 2 := by linarith [hβ.2]
  have ht_lt : (1 - β) / 2 < (1 + β) / 2 := by linarith [hβ.1]
  rw [betaCantorSet_eq_union_halves hβ] at hx
  rcases hx with ⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩
  · have hy1 : y ≤ 1 := (betaCantorSet_subset_unitInterval β hy).2
    have hle : ((1 - β) / 2) * y ≤ (1 - β) / 2 := mul_le_of_le_one_right ht_pos.le hy1
    have hstep : betaCantorStep β (((1 - β) / 2) * y) = y := by
      rw [betaCantorStep, ite_eq_left_iff.mpr (fun h ↦ (h hle).elim)]
      exact mul_div_cancel_left₀ y ht_pos.ne'
    rw [hstep]
    refine ⟨hy, ?_⟩
    simp [hle]
  · have hy0 : 0 ≤ y := (betaCantorSet_subset_unitInterval β hy).1
    have hgt : ¬ ((1 - β) / 2) * y + (1 + β) / 2 ≤ (1 - β) / 2 := by
      linarith [mul_nonneg ht_pos.le hy0]
    have hstep : betaCantorStep β (((1 - β) / 2) * y + (1 + β) / 2) = y := by
      rw [betaCantorStep, ite_eq_right_iff.mpr fun h ↦ (hgt h).elim]
      have hsub : ((1 - β) / 2) * y + (1 + β) / 2 - (1 + β) / 2 = ((1 - β) / 2) * y := by ring
      rw [hsub]
      exact mul_div_cancel_left₀ y ht_pos.ne'
    rw [hstep]
    refine ⟨hy, ?_⟩
    simp [hgt]

/-- For `β ∈ (0, 1)`, `Real.betaCantorSet β` is the exact range of `Real.betaCantorCoding β`. -/
theorem betaCantorSet_eq_range_coding {β : ℝ} (hβ : β ∈ Set.Ioo (0 : ℝ) 1) :
    betaCantorSet β = Set.range (betaCantorCoding β) := by
  ext x
  refine ⟨fun hx ↦ ?_, fun ⟨s, hs⟩ ↦ hs ▸ mem_betaCantorSet_iff.mpr fun n ↦
    betaCantorCoding_mem_preBetaCantorSet hβ n s⟩
  let y : ℕ → ℝ := fun n ↦ (betaCantorStep β)^[n] x
  let s : ℕ → Bool := fun n ↦ decide (¬ y n ≤ (1 - β) / 2)
  have hy_mem : ∀ n : ℕ, y n ∈ betaCantorSet β := fun n ↦ Nat.rec hx
    (fun k ih ↦ by simpa [y, Function.iterate_succ_apply'] using (betaCantorStep_mem hβ ih).1) n
  have hdecomp : ∀ N : ℕ,
      x = (∑ n ∈ Finset.range N, ((1 + β) / 2) * (cond (s n) (1 : ℝ) 0) * ((1 - β) / 2) ^ n) +
        ((1 - β) / 2) ^ N * y N := fun N ↦ by
    induction N with
    | zero => simp [y]
    | succ N ih =>
      have hstep := (betaCantorStep_mem hβ (hy_mem N)).2
      have hyN : y (N + 1) = betaCantorStep β (y N) :=
        Function.iterate_succ_apply' (betaCantorStep β) N x
      have hcond : ((1 + β) / 2) * (cond (s N) (1 : ℝ) 0) =
          if decide (¬ y N ≤ (1 - β) / 2) then (1 + β) / 2 else 0 := by
        dsimp [s]; cases decide (¬ y N ≤ (1 - β) / 2) <;> simp
      rw [Finset.sum_range_succ, ih, hyN, hcond, pow_succ']
      conv_lhs => rw [hstep]
      ring
  have ht0 : 0 ≤ (1 - β) / 2 := by linarith [hβ.2]
  have ht1 : (1 - β) / 2 < 1 := by linarith [hβ.1]
  have hrem0 : Tendsto (fun N : ℕ ↦ ((1 - β) / 2) ^ N * y N) atTop (𝓝 0) :=
    squeeze_zero (fun N ↦ mul_nonneg (pow_nonneg ht0 N)
      (betaCantorSet_subset_unitInterval β (hy_mem N)).1)
      (fun N ↦ mul_le_of_le_one_right (pow_nonneg ht0 N)
        (betaCantorSet_subset_unitInterval β (hy_mem N)).2)
      (tendsto_pow_atTop_nhds_zero_of_lt_one ht0 ht1)
  have hpartial : Tendsto (fun N : ℕ ↦
      ∑ n ∈ Finset.range N, ((1 + β) / 2) * (cond (s n) (1 : ℝ) 0) * ((1 - β) / 2) ^ n)
      atTop (𝓝 x) := by
    have hsub : (fun N : ℕ ↦
        ∑ n ∈ Finset.range N, ((1 + β) / 2) * (cond (s n) (1 : ℝ) 0) * ((1 - β) / 2) ^ n) =
        fun N : ℕ ↦ x - ((1 - β) / 2) ^ N * y N := funext fun N ↦ by linarith [hdecomp N]
    rw [hsub]; simpa using tendsto_const_nhds.sub hrem0
  exact ⟨s, tendsto_nhds_unique (summable_betaCantorCoding hβ s).hasSum.tendsto_sum_nat hpartial⟩

/-- `0` belongs to `Real.betaCantorSet β` for `β ∈ (0, 1)`. -/
theorem zero_mem_betaCantorSet {β : ℝ} (hβ : β ∈ Set.Ioo (0 : ℝ) 1) :
    0 ∈ betaCantorSet β := by
  rw [betaCantorSet_eq_range_coding hβ]
  exact ⟨fun _ ↦ false, by simp [betaCantorCoding]⟩

/-- `1` belongs to `Real.betaCantorSet β` for `β ∈ (0, 1)`. -/
theorem one_mem_betaCantorSet {β : ℝ} (hβ : β ∈ Set.Ioo (0 : ℝ) 1) :
    1 ∈ betaCantorSet β := by
  rw [betaCantorSet_eq_range_coding hβ]
  refine ⟨fun _ ↦ true, ?_⟩
  have ht0 : 0 ≤ (1 - β) / 2 := by linarith [hβ.2]
  have ht1 : (1 - β) / 2 < 1 := by linarith [hβ.1]
  simp only [betaCantorCoding, Bool.cond_true, mul_one, tsum_mul_left,
    tsum_geometric_of_lt_one ht0 ht1]
  have h1t : (1 : ℝ) - (1 - β) / 2 = (1 + β) / 2 := by ring
  rw [h1t, mul_inv_cancel₀ (by linarith [hβ.1])]

/-- Relation between `((1 - t) / t) * C_t(y)` (`t = (1 - β) / 2`) and
`Real.betaCantorCoding β`. -/
theorem mul_dyadicPowerSeries_eq_betaCantorCoding {β : ℝ} (hβ : β ∈ Set.Ioo (0 : ℝ) 1)
    (y : ℝ) :
    ((1 - (1 - β) / 2) / ((1 - β) / 2)) * dyadicPowerSeries ((1 - β) / 2) y =
      betaCantorCoding β (fun n ↦ decide (dyadicDigit y (n + 1) = 1)) := by
  have hne : (1 : ℝ) - β ≠ 0 := by linarith [hβ.2]
  rw [dyadicPowerSeries, betaCantorCoding, ← tsum_mul_left]
  congr 1
  ext n
  have h1t : (1 : ℝ) - (1 - β) / 2 = (1 + β) / 2 := by ring
  have hcond : (cond (decide (dyadicDigit y (n + 1) = 1)) (1 : ℝ) 0) = dyadicDigit y (n + 1) := by
    rcases dyadicDigit_mem_zero_one y (n + 1) with h0 | h1
    · simp [h0]
    · simp [h1]
  rw [h1t, hcond, pow_succ']
  field_simp [hne]

/-- For every `y : ℝ` and `β ∈ (0, 1)`, `((1 - t) / t) * C_t(y)` (with `t = (1 - β) / 2`) lies in
the $\beta$-Cantor set `Real.betaCantorSet β`. -/
theorem mul_dyadicPowerSeries_mem_betaCantorSet {β : ℝ} (hβ : β ∈ Set.Ioo (0 : ℝ) 1)
    (y : ℝ) :
    ((1 - (1 - β) / 2) / ((1 - β) / 2)) * dyadicPowerSeries ((1 - β) / 2) y ∈
      betaCantorSet β := by
  rw [mul_dyadicPowerSeries_eq_betaCantorCoding hβ y, betaCantorSet_eq_range_coding hβ]
  exact mem_range_self _

/-- Lebesgue measure of `Real.preBetaCantorSet β n` equals `(1 - β) ^ n` for `β ∈ (0, 1)`. -/
theorem volume_preBetaCantorSet {β : ℝ} (hβ : β ∈ Set.Ioo (0 : ℝ) 1) (n : ℕ) :
    volume (preBetaCantorSet β n) = ENNReal.ofReal ((1 - β) ^ n) := by
  have ht_pos : 0 < (1 - β) / 2 := by linarith [hβ.2]
  induction n with
  | zero => simp
  | succ n ih =>
    have hsub : preBetaCantorSet β n ⊆ Set.Icc 0 1 := by
      rw [← preBetaCantorSet_zero β]
      exact preBetaCantorSet_antitone ⟨by linarith [hβ.1], hβ.2.le⟩ (Nat.zero_le n)
    have hleft : (fun x : ℝ ↦ ((1 - β) / 2) * x) '' preBetaCantorSet β n =
        AffineMap.homothety (0 : ℝ) ((1 - β) / 2) '' preBetaCantorSet β n :=
      image_congr fun x _ ↦ by simp [AffineMap.homothety_apply]
    have hright : (fun x : ℝ ↦ ((1 - β) / 2) * x + (1 + β) / 2) '' preBetaCantorSet β n =
        AffineMap.homothety (1 : ℝ) ((1 - β) / 2) '' preBetaCantorSet β n :=
      image_congr fun x _ ↦ by simp [AffineMap.homothety_apply]; ring
    have hdisj : Disjoint
        ((fun x : ℝ ↦ ((1 - β) / 2) * x) '' preBetaCantorSet β n)
        ((fun x : ℝ ↦ ((1 - β) / 2) * x + (1 + β) / 2) '' preBetaCantorSet β n) := by
      refine Set.disjoint_left.mpr ?_
      rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hxy⟩
      have h1 : ((1 - β) / 2) * x ≤ (1 - β) / 2 := mul_le_of_le_one_right ht_pos.le (hsub hx).2
      have h2 : 0 ≤ ((1 - β) / 2) * y := mul_nonneg ht_pos.le (hsub hy).1
      linarith [hxy, h1, h2, hβ.1]
    have hmeas : MeasurableSet
        ((fun x : ℝ ↦ ((1 - β) / 2) * x + (1 + β) / 2) '' preBetaCantorSet β n) :=
      ((isCompact_Icc.of_isClosed_subset (isClosed_preBetaCantorSet hβ.2.ne n) hsub).image
        (by fun_prop)).isClosed.measurableSet
    rw [preBetaCantorSet_succ, measure_union hdisj hmeas, hleft, hright,
      Measure.addHaar_image_homothety, Measure.addHaar_image_homothety, ih]
    simp only [Module.finrank_self, pow_one, abs_of_pos ht_pos, ← two_mul]
    rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul ht_pos.le,
      ← ENNReal.ofReal_mul zero_le_two]
    congr 1
    ring

/-- For every `β ∈ (0, 1)`, `Real.betaCantorSet β` has Lebesgue measure zero. -/
@[simp]
theorem volume_betaCantorSet {β : ℝ} (hβ : β ∈ Set.Ioo (0 : ℝ) 1) :
    volume (betaCantorSet β) = 0 := by
  have ht0 : 0 ≤ 1 - β := by linarith [hβ.2]
  have ht1 : 1 - β < 1 := by linarith [hβ.1]
  have hlim : Tendsto (fun n : ℕ ↦ ENNReal.ofReal ((1 - β) ^ n)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, ENNReal.ofReal_zero] using
      (ENNReal.continuous_ofReal.tendsto 0).comp (tendsto_pow_atTop_nhds_zero_of_lt_one ht0 ht1)
  refine nonpos_iff_eq_zero.mp (le_of_tendsto_of_tendsto' tendsto_const_nhds hlim fun n ↦ ?_)
  rw [← volume_preBetaCantorSet hβ n]
  exact measure_mono (Set.iInter_subset _ n)

end BetaCantorSet

/-! ### Section 4: The $\beta$-Cantor Staircase Function and Inverse Identity -/

section BetaCantorFn

private noncomputable def dyadicBoolVal (s : ℕ → Bool) : ℝ :=
  ofDigits fun i ↦ cond (s i) (1 : Fin 2) 0

private lemma bddAbove_image_dyadicBoolVal (S : Set (ℕ → Bool)) :
    BddAbove (dyadicBoolVal '' S) :=
  ⟨1, forall_mem_image.2 fun _ _ ↦ ofDigits_le_one _⟩

private def boolCons (b : Bool) (s : ℕ → Bool) : ℕ → Bool
  | 0 => b
  | n + 1 => s n

private lemma dyadicBoolVal_boolCons (b : Bool) (s : ℕ → Bool) :
    dyadicBoolVal (boolCons b s) = (if b then (1 : ℝ) / 2 else 0) + dyadicBoolVal s / 2 := by
  rw [dyadicBoolVal, ofDigits_eq_sum_add_ofDigits _ 1, Finset.sum_range_one, ofDigitsTerm]
  have htail : (fun i : ℕ ↦ cond (boolCons b s (i + 1)) (1 : Fin 2) 0) =
      fun i : ℕ ↦ cond (s i) (1 : Fin 2) 0 := rfl
  rw [htail]
  cases b <;> simp [boolCons, dyadicBoolVal] <;> ring

/-- The $\beta$-Cantor staircase function $f_\beta \colon \mathbb{R} \to [0, 1]$, defined as the
supremum of binary values $\sum_{n=0}^{\infty} \mathbf{1}_{s_n} 2^{-(n+1)}$ over binary sequences
$s$ whose $\beta$-Cantor point $\pi_\beta(s) \in \Omega_\beta$ satisfies $\pi_\beta(s) \le x$. -/
noncomputable def betaCantorFn (β x : ℝ) : ℝ :=
  sSup ((fun s : ℕ → Bool ↦ ofDigits fun i ↦ cond (s i) (1 : Fin 2) 0) ''
    {s : ℕ → Bool | betaCantorCoding β s ≤ x})

/-- Definitional expansion of `Real.betaCantorFn`. -/
theorem betaCantorFn_def (β x : ℝ) :
    betaCantorFn β x =
      sSup ((fun s : ℕ → Bool ↦ ofDigits fun i ↦ cond (s i) (1 : Fin 2) 0) ''
        {s : ℕ → Bool | betaCantorCoding β s ≤ x}) := by
  rw [betaCantorFn]

private lemma betaCantorFn_eq_dyadicBoolVal (β x : ℝ) :
    betaCantorFn β x = sSup (dyadicBoolVal '' {s : ℕ → Bool | betaCantorCoding β s ≤ x}) := by
  rw [betaCantorFn]
  rfl

/-- `Real.betaCantorFn β x` is nonnegative for all `β, x : ℝ`. -/
theorem betaCantorFn_nonneg (β x : ℝ) : 0 ≤ betaCantorFn β x :=
  Real.sSup_nonneg (forall_mem_image.2 fun _ _ ↦ ofDigits_nonneg _)

/-- `Real.betaCantorFn β x` is at most `1` for all `β, x : ℝ`. -/
theorem betaCantorFn_le_one (β x : ℝ) : betaCantorFn β x ≤ 1 :=
  Real.sSup_le (forall_mem_image.2 fun _ _ ↦ ofDigits_le_one _) zero_le_one

/-- `Real.betaCantorFn β x` lies in `[0, 1]` for all `β, x : ℝ`. -/
theorem betaCantorFn_mem_Icc (β x : ℝ) : betaCantorFn β x ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨betaCantorFn_nonneg β x, betaCantorFn_le_one β x⟩

/-- For every `β : ℝ`, `Real.betaCantorFn β` is monotone increasing on `ℝ`. -/
theorem monotone_betaCantorFn (β : ℝ) : Monotone (betaCantorFn β) := fun _ y hxy ↦
  Real.sSup_le (forall_mem_image.2 fun _ hs ↦
    le_csSup (bddAbove_image_dyadicBoolVal _) (mem_image_of_mem _ (le_trans hs hxy)))
    (betaCantorFn_nonneg β y)

private lemma dyadicBoolVal_le_of_betaCantorCoding_le {β : ℝ} (hβ : β ∈ Set.Ioo (0 : ℝ) 1)
    {s s' : ℕ → Bool} (h : betaCantorCoding β s ≤ betaCantorCoding β s') :
    dyadicBoolVal s ≤ dyadicBoolVal s' := by
  classical
  by_cases hss' : s = s'
  · rw [hss']
  let n : ℕ := Nat.find (Function.ne_iff.mp hss')
  have hmin : ∀ i < n, s i = s' i := fun i hi ↦ not_ne_iff.mp (Nat.find_min _ hi)
  have hn : s n ≠ s' n := Nat.find_spec (Function.ne_iff.mp hss')
  cases hs : s n <;> cases hs' : s' n <;> simp only [hs, hs', ne_eq, not_true_eq_false] at hn
  · exact ofDigits_le_ofDigits_of_lt (n := n) (fun i hi ↦ by simp [hmin i hi]) (by simp [hs, hs'])
  · have hstrict := betaCantorCoding_strictLex hβ (fun i hi ↦ (hmin i hi).symm) hs' hs
    have hpos : 0 < β * ((1 - β) / 2) ^ n :=
      mul_pos hβ.1 (pow_pos (by linarith [hβ.2]) n)
    linarith

/-- Exact evaluation of `Real.betaCantorFn β` on coded points `Real.betaCantorCoding β s` for
`β ∈ (0, 1)`. -/
theorem betaCantorFn_betaCantorCoding {β : ℝ} (hβ : β ∈ Set.Ioo (0 : ℝ) 1) (s : ℕ → Bool) :
    betaCantorFn β (betaCantorCoding β s) = ofDigits fun i ↦ cond (s i) (1 : Fin 2) 0 :=
  le_antisymm
    (csSup_le ⟨_, mem_image_of_mem _ (le_refl (betaCantorCoding β s))⟩
      (forall_mem_image.2 fun _ ht ↦ dyadicBoolVal_le_of_betaCantorCoding_le hβ ht))
    (le_csSup (bddAbove_image_dyadicBoolVal _)
      (mem_image_of_mem _ (le_refl (betaCantorCoding β s))))

/-- Exact series evaluation of `Real.betaCantorFn β` at `x = π_β(s) ∈ Ω_β`. -/
theorem betaCantorFn_eq_tsum_of_eq_coding {β x : ℝ} (hβ : β ∈ Set.Ioo (0 : ℝ) 1)
    {s : ℕ → Bool} (hx : x = betaCantorCoding β s) :
    betaCantorFn β x = ∑' n : ℕ, (cond (s n) (1 : ℝ) 0) * (2 : ℝ)⁻¹ ^ (n + 1) := by
  rw [hx, betaCantorFn_betaCantorCoding hβ s, ofDigits]
  congr 1
  ext n
  simp only [ofDigitsTerm, inv_pow]
  cases s n <;> simp

/-- `Real.betaCantorFn β 0 = 0` for `β ∈ (0, 1)`. -/
theorem betaCantorFn_zero {β : ℝ} (hβ : β ∈ Set.Ioo (0 : ℝ) 1) :
    betaCantorFn β 0 = 0 := by
  have h := betaCantorFn_betaCantorCoding hβ (fun _ ↦ false)
  have hc0 : betaCantorCoding β (fun _ ↦ false) = 0 := by simp [betaCantorCoding]
  have hd0 : ofDigits (fun _ : ℕ ↦ cond false (1 : Fin 2) 0) = 0 := by
    simp [ofDigits_const_zero]
  rwa [hc0, hd0] at h

/-- `Real.betaCantorFn β 1 = 1` for `β ∈ (0, 1)`. -/
theorem betaCantorFn_one {β : ℝ} (hβ : β ∈ Set.Ioo (0 : ℝ) 1) :
    betaCantorFn β 1 = 1 := by
  have h := betaCantorFn_betaCantorCoding hβ (fun _ ↦ true)
  have hc1 : betaCantorCoding β (fun _ ↦ true) = 1 := by
    have ht0 : 0 ≤ (1 - β) / 2 := by linarith [hβ.2]
    have ht1 : (1 - β) / 2 < 1 := by linarith [hβ.1]
    simp only [betaCantorCoding, Bool.cond_true, mul_one, tsum_mul_left,
      tsum_geometric_of_lt_one ht0 ht1]
    have h1t : (1 : ℝ) - (1 - β) / 2 = (1 + β) / 2 := by ring
    rw [h1t, mul_inv_cancel₀ (by linarith [hβ.1])]
  have hd1 : ofDigits (fun _ : ℕ ↦ cond true (1 : Fin 2) 0) = 1 := by
    simpa using ofDigits_const_last_eq_one 1
  rwa [hc1, hd1] at h

/-- `Real.betaCantorFn β` vanishes on `(-∞, 0]` for `β ∈ (0, 1)`. -/
@[simp]
theorem betaCantorFn_of_nonpos {β : ℝ} (hβ : β ∈ Set.Ioo (0 : ℝ) 1) {x : ℝ} (hx : x ≤ 0) :
    betaCantorFn β x = 0 :=
  le_antisymm (betaCantorFn_zero hβ ▸ monotone_betaCantorFn β hx) (betaCantorFn_nonneg β x)

/-- `Real.betaCantorFn β` equals `1` on `[1, ∞)` for `β ∈ (0, 1)`. -/
@[simp]
theorem betaCantorFn_of_one_le {β : ℝ} (hβ : β ∈ Set.Ioo (0 : ℝ) 1) {x : ℝ} (hx : 1 ≤ x) :
    betaCantorFn β x = 1 :=
  le_antisymm (betaCantorFn_le_one β x) (betaCantorFn_one hβ ▸ monotone_betaCantorFn β hx)

/-- **Inverse identity for the $\beta$-Cantor staircase**: for $\beta \in (0, 1)$,
$t = \frac{1 - \beta}{2}$, and every $y \in [0, 1]$,
$$f_\beta\left(\frac{1 - t}{t} C_t(y)\right) = y.$$ -/
theorem betaCantorFn_inv_dyadicPowerSeries {β y : ℝ} (hβ : β ∈ Set.Ioo (0 : ℝ) 1)
    (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    let t := (1 - β) / 2
    betaCantorFn β ((1 - t) / t * dyadicPowerSeries t y) = y := by
  intro t
  rw [mul_dyadicPowerSeries_eq_betaCantorCoding hβ y, betaCantorFn_betaCantorCoding hβ]
  have hseq : (fun i : ℕ ↦ cond (decide (dyadicDigit y (i + 1) = 1)) (1 : Fin 2) 0) =
      dyadicFinSeq y := by
    ext i
    rw [← coe_dyadicFinSeq y i]
    rcases dyadicDigit_mem_zero_one y (i + 1) with h0 | h1
    · have hval : (dyadicFinSeq y i : ℝ) = 0 := by rw [coe_dyadicFinSeq, h0]
      have h0' : (dyadicFinSeq y i : ℕ) = 0 := by exact_mod_cast hval
      simp [h0']
    · have hval : (dyadicFinSeq y i : ℝ) = 1 := by rw [coe_dyadicFinSeq, h1]
      have h1' : (dyadicFinSeq y i : ℕ) = 1 := by exact_mod_cast hval
      simp [h1']
  rw [hseq, ofDigits_dyadicFinSeq hy]

/-- Explicit parameter form of `Real.betaCantorFn_inv_dyadicPowerSeries`. -/
theorem betaCantorFn_div_mul_dyadicPowerSeries {β t y : ℝ} (hβ : β ∈ Set.Ioo (0 : ℝ) 1)
    (ht : t = (1 - β) / 2) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    betaCantorFn β ((1 - t) / t * dyadicPowerSeries t y) = y :=
  ht ▸ betaCantorFn_inv_dyadicPowerSeries hβ hy

private lemma betaCantorCoding_gap_prefix {β : ℝ} (hβ : β ∈ Set.Ioo (0 : ℝ) 1)
    (w : ℕ → Bool) (k : ℕ) (b : Bool) :
    betaCantorCoding β (fun j ↦ if j < k then w j else if j = k then b else !b) =
      (∑ j ∈ Finset.range k, ((1 + β) / 2) * (cond (w j) (1 : ℝ) 0) * ((1 - β) / 2) ^ j) +
        if b then ((1 + β) / 2) * ((1 - β) / 2) ^ k else ((1 - β) / 2) ^ (k + 1) := by
  set t : ℝ := (1 - β) / 2
  have ht0 : 0 ≤ t := by dsimp [t]; linarith [hβ.2]
  have ht1 : t < 1 := by dsimp [t]; linarith [hβ.1]
  have hne : (1 : ℝ) + β ≠ 0 := by linarith [hβ.1]
  let s : ℕ → Bool := fun j ↦ if j < k then w j else if j = k then b else !b
  have hsplit := (summable_betaCantorCoding hβ s).sum_add_tsum_nat_add (k + 1)
  have hpref :
      ∑ j ∈ Finset.range k, ((1 + β) / 2) * (cond (s j) (1 : ℝ) 0) * t ^ j =
        ∑ j ∈ Finset.range k, ((1 + β) / 2) * (cond (w j) (1 : ℝ) 0) * t ^ j :=
    Finset.sum_congr rfl fun j hj ↦ by simp [s, Finset.mem_range.mp hj]
  rw [betaCantorCoding_def, ← hsplit, Finset.sum_range_succ, hpref]
  cases b
  · have hterm : ∀ m : ℕ, ((1 + β) / 2) * (cond (s (m + (k + 1))) (1 : ℝ) 0) *
        t ^ (m + (k + 1)) = ((1 + β) / 2) * t ^ (k + 1) * t ^ m := fun m ↦ by
      have h1 : ¬ m + (k + 1) < k := by omega
      have h2 : m + (k + 1) ≠ k := by omega
      simp only [s, h1, ↓reduceIte, h2, Bool.not_false, Bool.cond_true, mul_one]
      rw [show m + (k + 1) = (k + 1) + m by omega, pow_add]; ring
    rw [tsum_congr hterm, tsum_mul_left, tsum_geometric_of_lt_one ht0 ht1,
      show (1 : ℝ) - t = (1 + β) / 2 by dsimp [t]; ring]
    field_simp [hne]
    simp [s, t]
    ring
  · have hterm : ∀ m : ℕ, ((1 + β) / 2) * (cond (s (m + (k + 1))) (1 : ℝ) 0) *
        t ^ (m + (k + 1)) = 0 := fun m ↦ by
      have h1 : ¬ m + (k + 1) < k := by omega
      have h2 : m + (k + 1) ≠ k := by omega
      simp [s, h1, h2]
    rw [tsum_congr hterm, tsum_zero]; simp [s, t]

private lemma ofDigits_gap_prefix (w : ℕ → Bool) (k : ℕ) (b : Bool) :
    ofDigits (fun j ↦ cond (if j < k then w j else if j = k then b else !b) (1 : Fin 2) 0) =
      (∑ j ∈ Finset.range k, (cond (w j) (1 : ℝ) 0) * (2 : ℝ)⁻¹ ^ (j + 1)) +
        (2 : ℝ)⁻¹ ^ (k + 1) := by
  let s : ℕ → Bool := fun j ↦ if j < k then w j else if j = k then b else !b
  have hsplit := (@summable_ofDigitsTerm 2 (fun j ↦ cond (s j) (1 : Fin 2) 0)).sum_add_tsum_nat_add
    (k + 1)
  have hpref : ∑ j ∈ Finset.range k, ofDigitsTerm (fun j ↦ cond (s j) (1 : Fin 2) 0) j =
      ∑ j ∈ Finset.range k, (cond (w j) (1 : ℝ) 0) * (2 : ℝ)⁻¹ ^ (j + 1) :=
    Finset.sum_congr rfl fun j hj ↦ by
      simp only [ofDigitsTerm, s, Finset.mem_range.mp hj, ↓reduceIte, inv_pow]
      cases w j <;> simp
  rw [ofDigits, ← hsplit, Finset.sum_range_succ, hpref]
  cases b
  · have hterm : ∀ m : ℕ, ofDigitsTerm (fun j ↦ cond (s j) (1 : Fin 2) 0) (m + (k + 1)) =
        (2 : ℝ)⁻¹ ^ (k + 2) * (2 : ℝ)⁻¹ ^ m := fun m ↦ by
      have h1 : ¬ m + (k + 1) < k := by omega
      have h2 : m + (k + 1) ≠ k := by omega
      simp only [ofDigitsTerm, s, h1, ↓reduceIte, h2, Bool.not_false, Bool.cond_true,
        Fin.val_one, Nat.cast_one, Nat.cast_ofNat, one_mul, inv_pow]
      rw [show m + (k + 1) + 1 = (k + 2) + m by omega, pow_add]; ring
    rw [tsum_congr hterm, tsum_mul_left,
      tsum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num : (2⁻¹ : ℝ) < 1)]
    simp [ofDigitsTerm, s]; ring
  · have hterm : ∀ m : ℕ, ofDigitsTerm (fun j ↦ cond (s j) (1 : Fin 2) 0) (m + (k + 1)) = 0 :=
      fun m ↦ by
      have h1 : ¬ m + (k + 1) < k := by omega
      have h2 : m + (k + 1) ≠ k := by omega
      simp [ofDigitsTerm, s, h1, h2]
    rw [tsum_congr hterm, tsum_zero]; simp [ofDigitsTerm, s, inv_pow]

/-- Exact evaluation of `Real.betaCantorFn β` on every level-`k` complementary gap plateau:
for any prefix `w : ℕ → Bool` and depth `k : ℕ`, `f_β` takes the constant dyadic value
`∑ j ∈ Finset.range k, (cond (w j) 1 0) * 2⁻¹ ^ (j + 1) + 2⁻¹ ^ (k + 1)` across the closed gap
`[p + t^(k+1), p + ((1 + β) / 2) * t^k]`. -/
theorem betaCantorFn_gap_eq {β x : ℝ} (hβ : β ∈ Set.Ioo (0 : ℝ) 1) (w : ℕ → Bool) (k : ℕ)
    (hx : x ∈ Set.Icc
      ((∑ j ∈ Finset.range k,
          ((1 + β) / 2) * (cond (w j) (1 : ℝ) 0) * ((1 - β) / 2) ^ j) +
        ((1 - β) / 2) ^ (k + 1))
      ((∑ j ∈ Finset.range k,
          ((1 + β) / 2) * (cond (w j) (1 : ℝ) 0) * ((1 - β) / 2) ^ j) +
        ((1 + β) / 2) * ((1 - β) / 2) ^ k)) :
    betaCantorFn β x =
      (∑ j ∈ Finset.range k, (cond (w j) (1 : ℝ) 0) * (2 : ℝ)⁻¹ ^ (j + 1)) +
        (2 : ℝ)⁻¹ ^ (k + 1) := by
  let p : ℝ :=
    ∑ j ∈ Finset.range k, ((1 + β) / 2) * (cond (w j) (1 : ℝ) 0) * ((1 - β) / 2) ^ j
  let v : ℝ :=
    (∑ j ∈ Finset.range k, (cond (w j) (1 : ℝ) 0) * (2 : ℝ)⁻¹ ^ (j + 1)) + (2 : ℝ)⁻¹ ^ (k + 1)
  have hfL : betaCantorFn β (p + ((1 - β) / 2) ^ (k + 1)) = v := by
    have hcL := betaCantorCoding_gap_prefix hβ w k false
    simp only [Bool.false_eq_true, ↓reduceIte] at hcL
    rw [← hcL, betaCantorFn_betaCantorCoding hβ]; exact ofDigits_gap_prefix w k false
  have hfR : betaCantorFn β (p + ((1 + β) / 2) * ((1 - β) / 2) ^ k) = v := by
    have hcR := betaCantorCoding_gap_prefix hβ w k true
    simp only [↓reduceIte] at hcR
    rw [← hcR, betaCantorFn_betaCantorCoding hβ]; exact ofDigits_gap_prefix w k true
  exact le_antisymm ((monotone_betaCantorFn β hx.2).trans_eq hfR)
    ((hfL.symm.trans_le (monotone_betaCantorFn β hx.1)))

/-- Exact evaluation on the central removed middle gap: for `β ∈ (0, 1)` and
`x ∈ [(1 - β) / 2, (1 + β) / 2]`, `Real.betaCantorFn β x = 1 / 2`. -/
theorem betaCantorFn_middle_gap {β x : ℝ} (hβ : β ∈ Set.Ioo (0 : ℝ) 1)
    (hx : x ∈ Set.Icc ((1 - β) / 2) ((1 + β) / 2)) :
    betaCantorFn β x = 1 / 2 := by
  have h := betaCantorFn_gap_eq hβ (fun _ ↦ false) 0 (by simpa using hx)
  simpa using h

/-- Left self-similarity functional equation for `Real.betaCantorFn`:
`f_β(((1 - β) / 2) * x) = f_β(x) / 2` for `x ∈ [0, 1]`. -/
theorem betaCantorFn_left_scale {β x : ℝ} (hβ : β ∈ Set.Ioo (0 : ℝ) 1)
    (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    betaCantorFn β (((1 - β) / 2) * x) = betaCantorFn β x / 2 := by
  have ht_pos : 0 < (1 - β) / 2 := by linarith [hβ.2]
  have ht_lt : (1 - β) / 2 < (1 + β) / 2 := by linarith [hβ.1]
  let S : Set (ℕ → Bool) := {s : ℕ → Bool | betaCantorCoding β s ≤ x}
  have hS_ne : S.Nonempty := ⟨fun _ ↦ false, by simpa [S, betaCantorCoding] using hx.1⟩
  let g : ℝ → ℝ := fun y ↦ y / 2
  have himg : dyadicBoolVal '' {s : ℕ → Bool | betaCantorCoding β s ≤ ((1 - β) / 2) * x} =
      g '' (dyadicBoolVal '' S) := by
    ext y
    constructor
    · rintro ⟨s, hs, rfl⟩
      have hs0 : s 0 = false := by
        by_contra htrue
        have hs0' : s 0 = true := Bool.eq_true_of_not_eq_false htrue
        have hge : (1 + β) / 2 ≤ betaCantorCoding β s := by
          rw [betaCantorCoding_shift hβ s, hs0']
          simp only [↓reduceIte]
          linarith [mul_nonneg ht_pos.le (betaCantorCoding_mem_Icc hβ (fun n ↦ s (n + 1))).1]
        have hle : ((1 - β) / 2) * x ≤ (1 - β) / 2 := mul_le_of_le_one_right ht_pos.le hx.2
        linarith [hs.out, ht_lt]
      let s' : ℕ → Bool := fun n ↦ s (n + 1)
      have hs' : s' ∈ S := by
        have hshift := betaCantorCoding_shift hβ s
        rw [hs0] at hshift
        simp only [Bool.false_eq_true, ↓reduceIte, add_zero] at hshift
        exact (mul_le_mul_iff_right₀ ht_pos).mp (hshift ▸ hs.out)
      refine ⟨dyadicBoolVal s', mem_image_of_mem _ hs', ?_⟩
      have hseq : s = boolCons false s' := funext fun n ↦ by cases n <;> [exact hs0; rfl]
      rw [hseq, dyadicBoolVal_boolCons]
      simp [g]
    · rintro ⟨_, ⟨s', hs', rfl⟩, rfl⟩
      refine ⟨boolCons false s', ?_, ?_⟩
      · change betaCantorCoding β (boolCons false s') ≤ ((1 - β) / 2) * x
        rw [betaCantorCoding_shift hβ (boolCons false s')]
        simp only [boolCons, Bool.false_eq_true, ↓reduceIte, add_zero]
        exact mul_le_mul_of_nonneg_left hs' ht_pos.le
      · rw [dyadicBoolVal_boolCons]
        simp [g]
  have hmono : Monotone g := fun a b hab ↦ by dsimp [g]; linarith
  have hcont : Continuous g := by dsimp [g]; fun_prop
  rw [betaCantorFn_eq_dyadicBoolVal, betaCantorFn_eq_dyadicBoolVal, himg]
  change sSup (g '' (dyadicBoolVal '' S)) = g (sSup (dyadicBoolVal '' S))
  exact (hmono.map_csSup_of_continuousAt hcont.continuousAt (hS_ne.image _)
    (bddAbove_image_dyadicBoolVal S)).symm

/-- Right self-similarity functional equation for `Real.betaCantorFn`:
`f_β(((1 - β) / 2) * x + (1 + β) / 2) = (1 + f_β(x)) / 2` for `x ∈ [0, 1]`. -/
theorem betaCantorFn_right_scale {β x : ℝ} (hβ : β ∈ Set.Ioo (0 : ℝ) 1)
    (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    betaCantorFn β (((1 - β) / 2) * x + (1 + β) / 2) = (1 + betaCantorFn β x) / 2 := by
  have ht_pos : 0 < (1 - β) / 2 := by linarith [hβ.2]
  let S : Set (ℕ → Bool) := {s : ℕ → Bool | betaCantorCoding β s ≤ x}
  let T : Set (ℕ → Bool) :=
    {s : ℕ → Bool | betaCantorCoding β s ≤ ((1 - β) / 2) * x + (1 + β) / 2}
  have hS_ne : S.Nonempty := ⟨fun _ ↦ false, by simpa [S, betaCantorCoding] using hx.1⟩
  have hS_bdd : BddAbove (dyadicBoolVal '' S) := bddAbove_image_dyadicBoolVal S
  let f : ℝ → ℝ := fun y ↦ (1 + y) / 2
  have hf_bdd : BddAbove (f '' (dyadicBoolVal '' S)) :=
    ⟨1, forall_mem_image.2 (forall_mem_image.2 fun s _ ↦ by
      have h1 : dyadicBoolVal s ≤ 1 := ofDigits_le_one _; dsimp [f]; linarith)⟩
  have hsub : f '' (dyadicBoolVal '' S) ⊆ dyadicBoolVal '' T := by
    intro z hz
    rcases hz with ⟨w, ⟨s', hs', hw⟩, hzw⟩
    subst hw hzw
    refine ⟨boolCons true s', ?_, ?_⟩
    · change betaCantorCoding β (boolCons true s') ≤ ((1 - β) / 2) * x + (1 + β) / 2
      rw [betaCantorCoding_shift hβ (boolCons true s')]
      simp only [boolCons, ↓reduceIte]
      linarith [mul_le_mul_of_nonneg_left hs' ht_pos.le]
    · rw [dyadicBoolVal_boolCons]; simp [f]; ring
  have hsup_le : sSup (dyadicBoolVal '' T) ≤ sSup (f '' (dyadicBoolVal '' S)) := by
    refine Real.sSup_le ?_ (Real.sSup_nonneg
      (forall_mem_image.2 (forall_mem_image.2 fun s _ ↦ by
        have h0 : 0 ≤ dyadicBoolVal s := ofDigits_nonneg _; dsimp [f]; linarith)))
    intro z hz
    rcases hz with ⟨s, hs, hzs⟩
    subst hzs
    cases hs0 : s 0
    · have hle_half : dyadicBoolVal s ≤ 1 / 2 := by
        rw [dyadicBoolVal, ofDigits_eq_sum_add_ofDigits _ 1, Finset.sum_range_one,
          ofDigitsTerm, hs0]
        simp only [Bool.cond_false, Fin.val_zero, CharP.cast_eq_zero, zero_mul, pow_one,
          Nat.cast_ofNat, zero_add]
        linarith [ofDigits_le_one (fun i ↦ cond (s (i + 1)) (1 : Fin 2) 0)]
      have hf0 : (1 : ℝ) / 2 = f (dyadicBoolVal (fun _ ↦ false)) := by
        have hz : dyadicBoolVal (fun _ ↦ false) = 0 := by
          simp [dyadicBoolVal, ofDigits_const_zero]
        simp [f, hz]
      have h0_mem : (fun _ : ℕ ↦ false) ∈ S := by
        change betaCantorCoding β (fun _ ↦ false) ≤ x
        simpa [betaCantorCoding] using hx.1
      refine hle_half.trans (hf0 ▸ le_csSup hf_bdd ?_)
      exact mem_image_of_mem f (mem_image_of_mem dyadicBoolVal h0_mem)
    · let s' : ℕ → Bool := fun n ↦ s (n + 1)
      have hs' : s' ∈ S := by
        have hshift := betaCantorCoding_shift hβ s
        rw [hs0] at hshift
        simp only [↓reduceIte] at hshift
        have hle : ((1 - β) / 2) * betaCantorCoding β s' ≤ ((1 - β) / 2) * x := by
          linarith [hs.out]
        exact (mul_le_mul_iff_right₀ ht_pos).mp hle
      have hseq : s = boolCons true s' := funext fun n ↦ by cases n <;> [exact hs0; rfl]
      have hval : dyadicBoolVal s = f (dyadicBoolVal s') := by
        rw [hseq, dyadicBoolVal_boolCons]; simp [f]; ring
      rw [hval]
      exact le_csSup hf_bdd (mem_image_of_mem f (mem_image_of_mem dyadicBoolVal hs'))
  have hsup_eq : sSup (dyadicBoolVal '' T) = sSup (f '' (dyadicBoolVal '' S)) :=
    le_antisymm hsup_le (csSup_le_csSup (bddAbove_image_dyadicBoolVal T)
      ((hS_ne.image _).image _) hsub)
  have hmono : Monotone f := fun a b hab ↦ by dsimp [f]; linarith
  have hcont : Continuous f := by dsimp [f]; fun_prop
  rw [betaCantorFn_eq_dyadicBoolVal, betaCantorFn_eq_dyadicBoolVal]
  change sSup (dyadicBoolVal '' T) = f (sSup (dyadicBoolVal '' S))
  rw [hsup_eq, hmono.map_csSup_of_continuousAt hcont.continuousAt (hS_ne.image _) hS_bdd]

/-- The image of `Real.betaCantorSet β` under `Real.betaCantorFn β` is `[0, 1]` for `β ∈ (0, 1)`. -/
theorem image_betaCantorFn_betaCantorSet {β : ℝ} (hβ : β ∈ Set.Ioo (0 : ℝ) 1) :
    betaCantorFn β '' betaCantorSet β = Set.Icc (0 : ℝ) 1 := by
  refine ((image_subset_range _ _).trans
    (range_subset_iff.mpr (betaCantorFn_mem_Icc β))).antisymm fun y hy ↦ ?_
  let t : ℝ := (1 - β) / 2
  exact ⟨(1 - t) / t * dyadicPowerSeries t y,
    mul_dyadicPowerSeries_mem_betaCantorSet hβ y,
    betaCantorFn_inv_dyadicPowerSeries hβ hy⟩

/-- The range of `Real.betaCantorFn β` on `ℝ` is `[0, 1]` for `β ∈ (0, 1)`. -/
theorem range_betaCantorFn {β : ℝ} (hβ : β ∈ Set.Ioo (0 : ℝ) 1) :
    Set.range (betaCantorFn β) = Set.Icc (0 : ℝ) 1 :=
  (range_subset_iff.mpr (betaCantorFn_mem_Icc β)).antisymm
    (image_betaCantorFn_betaCantorSet hβ ▸ image_subset_range _ _)

/-- For every `β ∈ (0, 1)`, `Real.betaCantorFn β` is continuous on `ℝ`. -/
@[fun_prop]
theorem continuous_betaCantorFn {β : ℝ} (hβ : β ∈ Set.Ioo (0 : ℝ) 1) :
    Continuous (betaCantorFn β) := by
  let g : ℝ → Set.Icc (0 : ℝ) 1 := fun x ↦ ⟨betaCantorFn β x, betaCantorFn_mem_Icc β x⟩
  have hg : Monotone g := fun _ _ hxy ↦ monotone_betaCantorFn β hxy
  have hsurj : Function.Surjective g := fun y ↦ by
    obtain ⟨x, hx⟩ : (y : ℝ) ∈ Set.range (betaCantorFn β) :=
      (range_betaCantorFn hβ).symm ▸ y.property
    exact ⟨x, Subtype.ext hx⟩
  exact continuous_subtypeVal.comp (hg.continuous_of_surjective hsurj)

/-- `Real.betaCantorFn β` is locally constant on the complement of `Real.betaCantorSet β`. -/
theorem betaCantorFn_eventuallyEq_of_notMem {β x : ℝ} (hβ : β ∈ Set.Ioo (0 : ℝ) 1)
    (hx : x ∉ betaCantorSet β) :
    betaCantorFn β =ᶠ[𝓝 x] fun _ ↦ betaCantorFn β x := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp (isClosed_betaCantorSet hβ.2.ne).isOpen_compl x hx
  filter_upwards [Metric.ball_mem_nhds x hε] with y hy
  have hset : {s | betaCantorCoding β s ≤ y} = {s | betaCantorCoding β s ≤ x} := by
    ext s
    have hs : betaCantorCoding β s ∉ Metric.ball x ε :=
      fun h ↦ hball h ((betaCantorSet_eq_range_coding hβ).symm ▸ mem_range_self s)
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hy hs
    simp only [Set.mem_ofPred_eq]
    constructor <;> intro h <;> by_contra h' <;> exact hs ⟨by linarith, by linarith⟩
  simp only [betaCantorFn, hset]

/-- Off `Real.betaCantorSet β`, `Real.betaCantorFn β` has derivative `0`. -/
theorem hasDerivAt_betaCantorFn_of_notMem {β x : ℝ} (hβ : β ∈ Set.Ioo (0 : ℝ) 1)
    (hx : x ∉ betaCantorSet β) :
    HasDerivAt (betaCantorFn β) 0 x :=
  (hasDerivAt_const x _).congr_of_eventuallyEq (betaCantorFn_eventuallyEq_of_notMem hβ hx)

/-- For every `β ∈ (0, 1)`, `Real.betaCantorFn β` has derivative `0` almost everywhere on `ℝ`. -/
theorem ae_hasDerivAt_betaCantorFn {β : ℝ} (hβ : β ∈ Set.Ioo (0 : ℝ) 1) :
    ∀ᵐ x, HasDerivAt (betaCantorFn β) 0 x :=
  (measure_eq_zero_iff_ae_notMem.mp (volume_betaCantorSet hβ)).mono
    fun _ ↦ hasDerivAt_betaCantorFn_of_notMem hβ

/-- At `β = 1 / 3`, `Real.betaCantorFn (1 / 3)` equals `TauCeti.cantorFunction` pointwise. -/
theorem betaCantorFn_one_third_eq (x : ℝ) :
    betaCantorFn (1 / 3) x = TauCeti.cantorFunction x := by
  have hcoding : ∀ s : ℕ → Bool,
      betaCantorCoding (1 / 3) s = (cantorSetEquivNatToBool.symm s : ℝ) := fun s ↦ by
    have htern : (cantorSetEquivNatToBool.symm s : ℝ) =
        ofDigits fun i ↦ cond (s i) (2 : Fin 3) 0 := rfl
    rw [betaCantorCoding, htern, ofDigits]
    congr 1; ext n; simp only [ofDigitsTerm]
    cases s n
    · simp
    · rw [show ((cond true (2 : Fin 3) 0 : Fin 3) : ℝ) = 2 by rfl]; ring_nf
      rw [show (1 / 3 : ℝ) = 3⁻¹ by norm_num]; simp
  rw [betaCantorFn, TauCeti.cantorFunction_eq_sSup]; simp_rw [hcoding]

end BetaCantorFn

end Real

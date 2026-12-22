module

public import PaperLib.Algebra.GeneralisedGaussKuzmin.PsiMixing
public import PaperLib.Analysis.LectureErgodicTransformations.PointwiseErgodic
public import PaperLib.NumberTheory.DiophantineApproximation.BadlyApproximable
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Probability.ProbabilityMassFunction.Basic

import PaperLib.Algebra.ContinuedFractions.BorelBernstein
import PaperLib.NumberTheory.DiophantineApproximation.BestApproximation.Lagrange
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.PSeries

/-!
# Khinchin's Law, Khinchin's Constant, and Khinchin's Approximation Speed

This module develops the classical metric continued-fraction theorems of Khinchin (1935, 1936)
on top of the ergodic classical Gauss system `(ℝ, gaussMeasure, gaussMap)` and the quantitative
Khinchin–Lévy theory of `PaperLib.Algebra.GeneralisedGaussKuzmin.PsiMixing`:

1. **Stationary Gauss–Kuzmin probability distribution**: `GenContFract.gaussKuzminProb`,
   `GenContFract.gaussKuzminPMF`, exact telescoping partial sums
   `∑ k ∈ Finset.Icc 1 M, gaussKuzminProb k = 1 - log₂((M + 2) / (M + 1))`, and
   `HasSum gaussKuzminProb 1`.
2. **Khinchin's Law**: for Lebesgue-almost every `x ∈ [0, 1)`, the asymptotic empirical frequency
   of every partial quotient `k ≥ 1` in `(cfDigit x (j + 1))` and `(x.partialQuotient j)` equals
   `gaussKuzminProb k`.
3. **Khinchin's Constant and Geometric-Mean Theorem**: `GenContFract.khinchinLogConstant`,
   `GenContFract.khinchinConstant` (`2 < khinchinConstant < 3`), integrability of
   `log ((gaussDigit x).toNat)` under `gaussMeasure`, and almost-everywhere convergence of the
   partial-quotient geometric means to `khinchinConstant`.
4. **Arithmetic-Mean Divergence and Khinchin's Approximation Speed**: almost-everywhere
   divergence of partial-quotient arithmetic means to `+∞`, `n * log n < cfDigit x n` infinitely
   often a.e., almost-everywhere convergence `log (convDen x n) / n → π² / (12 * log 2)`,
   `liminf |x - x.convergent n| * q_n² * log q_n = 0` a.e., and
   `q_{n+1} / (q_n * log q_n) > M` infinitely often a.e., together with a general convergent
   lower bound `log q_k / (a_{k+1} + 2) ≤ |α - p / q| * q² * log q` for irrational `α` and
   explicit non-vacuity / separation witnesses.

## Main declarations

- `GenContFract.gaussKuzminProb`, `GenContFract.gaussKuzminPMF`,
  `GenContFract.sum_Icc_gaussKuzminProb`, `GenContFract.hasSum_gaussKuzminProb`:
  stationary Gauss–Kuzmin probability law.
- `GenContFract.ae_tendsto_freq_cfDigit`, `GenContFract.ae_tendsto_freq_partialQuotient`:
  Khinchin's Law on `[0, 1)`.
- `GenContFract.khinchinLogConstant`, `GenContFract.khinchinConstant`,
  `GenContFract.khinchinConstant_gt_one`, `GenContFract.khinchinConstant_gt_two`,
  `GenContFract.khinchinConstant_lt_three`,
  `GenContFract.ae_tendsto_geomMean_cfDigit`, `GenContFract.ae_tendsto_geomMean_partialQuotient`:
  Khinchin's constant and geometric-mean convergence theorem.
- `GenContFract.ae_frequently_cfDigit_gt_mul_log`,
  `GenContFract.ae_tendsto_arithMean_cfDigit_atTop`,
  `GenContFract.ae_tendsto_log_convDen_div`,
  `GenContFract.ae_frequently_convergent_err_mul_sq_mul_log_lt`,
  `GenContFract.ae_frequently_den_convergent_div_gt`:
  arithmetic-mean divergence and Khinchin's approximation speed.
- `GenContFract.exists_khinchin_and_not_khinchin_witness`:
  non-vacuity and separation witnesses for Khinchin's laws.

## References

* Philipp Sibbertsen, Timm Lampert, Karsten Müller, Michael Taktikos, *Do algebraic numbers
  follow Khinchin's Law?*, arXiv:2208.14359 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Function MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace GenContFract

/-! ### 1. Stationary Gauss–Kuzmin Probability Distribution -/

section GaussKuzminPMF

/-- The stationary Gauss–Kuzmin probability of partial quotient `k : ℕ`:
`0` at `k = 0`, and `log (1 + 1 / (k * (k + 2))) / log 2 = -logb 2 (1 - 1 / (k + 1)^2)`
for `k ≥ 1`. -/
noncomputable def gaussKuzminProb (k : ℕ) : ℝ :=
  if k = 0 then 0 else Real.log (1 + 1 / ((k : ℝ) * ((k : ℝ) + 2))) / Real.log 2

/-- Definitional unfolding of `GenContFract.gaussKuzminProb`. -/
theorem gaussKuzminProb_def (k : ℕ) :
    gaussKuzminProb k =
      if k = 0 then 0 else Real.log (1 + 1 / ((k : ℝ) * ((k : ℝ) + 2))) / Real.log 2 :=
  rfl

@[simp, grind =]
theorem gaussKuzminProb_zero : gaussKuzminProb 0 = 0 := by
  simp [gaussKuzminProb]

/-- Unfolding formula for `gaussKuzminProb k` when `1 ≤ k`. -/
theorem gaussKuzminProb_of_pos {k : ℕ} (hk : 1 ≤ k) :
    gaussKuzminProb k = Real.log (1 + 1 / ((k : ℝ) * ((k : ℝ) + 2))) / Real.log 2 := by
  simp [gaussKuzminProb, Nat.ne_of_gt hk]

/-- Base-2 logarithm formula for `gaussKuzminProb k` when `1 ≤ k`. -/
theorem gaussKuzminProb_eq_logb {k : ℕ} (hk : 1 ≤ k) :
    gaussKuzminProb k = Real.logb 2 (1 + 1 / ((k : ℝ) * ((k : ℝ) + 2))) := by
  rw [gaussKuzminProb_of_pos hk, Real.logb]

/-- Classical `-log₂(1 - 1/(k+1)²)` formula for `gaussKuzminProb k` when `1 ≤ k`. -/
theorem gaussKuzminProb_eq_neg_logb_one_sub {k : ℕ} (hk : 1 ≤ k) :
    gaussKuzminProb k = -Real.logb 2 (1 - 1 / ((k : ℝ) + 1) ^ 2) := by
  have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have h1 : 1 - 1 / ((k : ℝ) + 1) ^ 2 = (1 + 1 / ((k : ℝ) * ((k : ℝ) + 2)))⁻¹ := by
    field_simp; ring
  rw [gaussKuzminProb_eq_logb hk, h1, Real.logb_inv, neg_neg]

/-- Strict positivity of `gaussKuzminProb k` for `1 ≤ k`. -/
theorem gaussKuzminProb_pos {k : ℕ} (hk : 1 ≤ k) : 0 < gaussKuzminProb k := by
  rw [gaussKuzminProb_of_pos hk]
  have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have h1 : 0 < 1 / ((k : ℝ) * ((k : ℝ) + 2)) := by positivity
  exact div_pos (Real.log_pos (by linarith)) (Real.log_pos one_lt_two)

/-- Nonnegativity of `gaussKuzminProb k` for all `k : ℕ`. -/
theorem gaussKuzminProb_nonneg (k : ℕ) : 0 ≤ gaussKuzminProb k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · exact (gaussKuzminProb_pos hk).le

/-- Upper asymptotic bound `gaussKuzminProb k ≤ 1 / (k * (k + 2) * log 2)` for `1 ≤ k`. -/
theorem gaussKuzminProb_le_div {k : ℕ} (hk : 1 ≤ k) :
    gaussKuzminProb k ≤ 1 / ((k : ℝ) * ((k : ℝ) + 2) * Real.log 2) := by
  rw [gaussKuzminProb_of_pos hk]
  have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hle : Real.log (1 + 1 / ((k : ℝ) * ((k : ℝ) + 2))) ≤ 1 / ((k : ℝ) * ((k : ℝ) + 2)) := by
    linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + 1 / ((k : ℝ) * ((k : ℝ) + 2)))]
  calc Real.log (1 + 1 / ((k : ℝ) * ((k : ℝ) + 2))) / Real.log 2
      ≤ (1 / ((k : ℝ) * ((k : ℝ) + 2))) / Real.log 2 := div_le_div_of_nonneg_right hle hlog2.le
    _ = 1 / ((k : ℝ) * ((k : ℝ) + 2) * Real.log 2) := by rw [div_div]

/-- Lower asymptotic bound `1 / ((k + 1)² * log 2) ≤ gaussKuzminProb k` for `1 ≤ k`. -/
theorem gaussKuzminProb_ge_div {k : ℕ} (hk : 1 ≤ k) :
    1 / (((k : ℝ) + 1) ^ 2 * Real.log 2) ≤ gaussKuzminProb k := by
  rw [gaussKuzminProb_of_pos hk]
  have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hu_pos : 0 < 1 + 1 / ((k : ℝ) * ((k : ℝ) + 2)) := by positivity
  have h1 : 1 - (1 + 1 / ((k : ℝ) * ((k : ℝ) + 2)))⁻¹ = 1 / ((k : ℝ) + 1) ^ 2 := by
    field_simp; ring
  have hlog_ge := Real.one_sub_inv_le_log_of_pos hu_pos
  rw [h1] at hlog_ge
  calc 1 / (((k : ℝ) + 1) ^ 2 * Real.log 2)
      = (1 / ((k : ℝ) + 1) ^ 2) / Real.log 2 := by rw [div_div]
    _ ≤ Real.log (1 + 1 / ((k : ℝ) * ((k : ℝ) + 2))) / Real.log 2 :=
      div_le_div_of_nonneg_right hlog_ge hlog2.le

private lemma gaussKuzminProb_telescope {k : ℕ} (hk : 1 ≤ k) :
    gaussKuzminProb k =
      (Real.log (((k : ℝ) + 1) / (k : ℝ)) - Real.log (((k : ℝ) + 2) / ((k : ℝ) + 1))) /
        Real.log 2 := by
  have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have h1 : 1 + 1 / ((k : ℝ) * ((k : ℝ) + 2)) =
      (((k : ℝ) + 1) / (k : ℝ)) / (((k : ℝ) + 2) / ((k : ℝ) + 1)) := by
    field_simp; ring
  rw [gaussKuzminProb_of_pos hk, h1, Real.log_div (by positivity) (by positivity)]

/-- Exact telescoping partial sum for the Gauss–Kuzmin distribution:
`∑ k ∈ Finset.Icc 1 M, gaussKuzminProb k = 1 - log ((M + 2) / (M + 1)) / log 2`. -/
theorem sum_Icc_gaussKuzminProb (M : ℕ) :
    ∑ k ∈ Finset.Icc 1 M, gaussKuzminProb k =
      1 - Real.log (((M : ℝ) + 2) / ((M : ℝ) + 1)) / Real.log 2 := by
  induction M with
  | zero =>
    simp only [Finset.Icc_eq_empty_of_lt (by omega : 1 > 0), Finset.sum_empty, Nat.cast_zero,
      zero_add, div_one]
    rw [div_self (Real.log_pos one_lt_two).ne', sub_self]
  | succ m ih =>
    have hsplit : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp), ih, gaussKuzminProb_telescope (by omega)]
    simp only [Nat.cast_add, Nat.cast_one]
    have hlog2 : (Real.log 2) ≠ 0 := (Real.log_pos one_lt_two).ne'
    have hr1 : (((m : ℝ) + 1 + 1) / ((m : ℝ) + 1)) = ((m : ℝ) + 2) / ((m : ℝ) + 1) := by ring
    rw [hr1]
    field_simp [hlog2]
    ring

/-- Base-2 logarithm form of the Gauss–Kuzmin partial sum `∑ k ∈ Finset.Icc 1 M, P_K(k)`. -/
theorem sum_Icc_gaussKuzminProb_eq_logb (M : ℕ) :
    ∑ k ∈ Finset.Icc 1 M, gaussKuzminProb k =
      1 - Real.logb 2 (((M : ℝ) + 2) / ((M : ℝ) + 1)) := by
  rw [sum_Icc_gaussKuzminProb, Real.logb]

/-- Exact `Finset.range` partial sum for `gaussKuzminProb`. -/
theorem sum_range_gaussKuzminProb (M : ℕ) :
    ∑ k ∈ Finset.range (M + 1), gaussKuzminProb k =
      1 - Real.log (((M : ℝ) + 2) / ((M : ℝ) + 1)) / Real.log 2 := by
  have hsplit : Finset.range (M + 1) = insert 0 (Finset.Icc 1 M) := by
    ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  rw [hsplit, Finset.sum_insert (by simp), gaussKuzminProb_zero, zero_add, sum_Icc_gaussKuzminProb]

/-- Convergence of finite partial sums of `gaussKuzminProb` to `1`. -/
theorem tendsto_sum_range_gaussKuzminProb :
    Tendsto (fun N ↦ ∑ k ∈ Finset.range N, gaussKuzminProb k) atTop (𝓝 1) := by
  have h1 : Tendsto (fun M : ℕ ↦ ((M : ℝ) + 2) / ((M : ℝ) + 1)) atTop (𝓝 1) := by
    have heq : (fun M : ℕ ↦ ((M : ℝ) + 2) / ((M : ℝ) + 1)) =
        fun M : ℕ ↦ (1 : ℝ) + 1 / ((M : ℝ) + 1) := by
      ext M; field_simp; ring
    rw [heq]
    simpa only [add_zero] using
      (tendsto_const_nhds (x := (1 : ℝ))).add tendsto_one_div_add_atTop_nhds_zero_nat
  have hlog : Tendsto (fun M : ℕ ↦ 1 - Real.log (((M : ℝ) + 2) / ((M : ℝ) + 1)) / Real.log 2)
      atTop (𝓝 1) := by
    have hcont : Tendsto (fun M : ℕ ↦ Real.log (((M : ℝ) + 2) / ((M : ℝ) + 1)) / Real.log 2)
        atTop (𝓝 0) := by
      have hc := ((Real.continuousAt_log one_ne_zero).tendsto.comp h1).div_const (Real.log 2)
      have h0 : Real.log 1 / Real.log 2 = 0 := by simp
      simpa only [Function.comp_def, h0] using hc
    simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub hcont
  have hs : Tendsto (fun N ↦ ∑ k ∈ Finset.range (N + 1), gaussKuzminProb k) atTop (𝓝 1) := by
    simpa only [sum_range_gaussKuzminProb] using hlog
  exact (tendsto_add_atTop_iff_nat 1).mp hs

/-- The stationary Gauss–Kuzmin probabilities sum unconditionally to `1`. -/
theorem hasSum_gaussKuzminProb : HasSum gaussKuzminProb 1 :=
  (hasSum_iff_tendsto_nat_of_nonneg gaussKuzminProb_nonneg 1).mpr
    tendsto_sum_range_gaussKuzminProb

/-- Summability of the stationary Gauss–Kuzmin probability sequence. -/
theorem summable_gaussKuzminProb : Summable gaussKuzminProb :=
  hasSum_gaussKuzminProb.summable

@[simp]
theorem tsum_gaussKuzminProb : ∑' k : ℕ, gaussKuzminProb k = 1 :=
  hasSum_gaussKuzminProb.tsum_eq

/-- The stationary Gauss–Kuzmin distribution packaged as a `PMF ℕ`. -/
noncomputable def gaussKuzminPMF : PMF ℕ :=
  ⟨fun k ↦ ENNReal.ofReal (gaussKuzminProb k), by
    have hts : ∑' k : ℕ, ENNReal.ofReal (gaussKuzminProb k) = 1 := by
      rw [← ENNReal.ofReal_tsum_of_nonneg gaussKuzminProb_nonneg summable_gaussKuzminProb,
        tsum_gaussKuzminProb, ENNReal.ofReal_one]
    rw [← hts]
    exact CompleteLattice.summable.hasSum⟩

@[simp, grind =]
theorem gaussKuzminPMF_apply (k : ℕ) :
    gaussKuzminPMF k = ENNReal.ofReal (gaussKuzminProb k) := rfl

@[grind =]
theorem gaussKuzminPMF_toReal_apply (k : ℕ) :
    (gaussKuzminPMF k).toReal = gaussKuzminProb k :=
  ENNReal.toReal_ofReal (gaussKuzminProb_nonneg k)

/-- Strict positivity of `gaussKuzminPMF k` for `1 ≤ k`. -/
theorem gaussKuzminPMF_pos {k : ℕ} (hk : 1 ≤ k) : 0 < gaussKuzminPMF k := by
  rw [gaussKuzminPMF_apply, ENNReal.ofReal_pos]
  exact gaussKuzminProb_pos hk

end GaussKuzminPMF

/-! ### 2. Partial-Quotient Bridges and Khinchin's Law -/

section KhinchinLaw

/-- For irrational `x : ℝ`, the `j`-th partial quotient `x.partialQuotient j` agrees with
`cfDigit (Int.fract x) (j + 1)`. -/
theorem partialQuotient_eq_cfDigit_fract {x : ℝ} (hx : Irrational x) (j : ℕ) :
    x.partialQuotient j = cfDigit (Int.fract x) (j + 1) := by
  rw [Real.partialQuotient_def, GenContFract.Irrational.of_partDens_get?_eq_gaussDigit_iterate hx j,
    cfDigit_succ]
  have h1 : (1 : ℤ) ≤ gaussDigit (gaussMap^[j] (Int.fract x)) := by
    have hxIco : Int.fract x ∈ Ico (0 : ℝ) 1 := ⟨Int.fract_nonneg x, Int.fract_lt_one x⟩
    have hcf : 1 ≤ cfDigit (Int.fract x) (j + 1) :=
      (irrational_iff_forall_one_le_cfDigit hxIco).mp (hx.sub_intCast ⌊x⌋) (j + 1) (by omega)
    rw [cfDigit_succ] at hcf; omega
  obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ gaussDigit (gaussMap^[j] (Int.fract x)))
  rw [hm]
  simp only [Int.cast_natCast, Nat.floor_natCast, Int.toNat_natCast]

/-- For irrational `x ∈ [0, 1)`, `x.partialQuotient j = cfDigit x (j + 1)`. -/
theorem partialQuotient_eq_cfDigit_of_mem_Ico {x : ℝ} (hx01 : x ∈ Ico (0 : ℝ) 1)
    (hx : Irrational x) (j : ℕ) :
    x.partialQuotient j = cfDigit x (j + 1) := by
  rw [partialQuotient_eq_cfDigit_fract hx j, Int.fract_eq_self.mpr hx01]

private lemma volume_restrict_Ico_ac_gaussMeasure :
    volume.restrict (Ico (0 : ℝ) 1) ≪ gaussMeasure :=
  (Measure.restrict_mono Ico_subset_Icc_self le_rfl).absolutelyContinuous.trans
    volume_restrict_Icc_absolutelyContinuous_gaussMeasure

private lemma ae_restrict_Ico_of_ae_gauss {p : ℝ → Prop} (h : ∀ᵐ x ∂gaussMeasure, p x) :
    ∀ᵐ x ∂volume.restrict (Ico (0 : ℝ) 1), p x :=
  ae_iff.mpr (volume_restrict_Ico_ac_gaussMeasure (ae_iff.mp h))

private lemma ae_irrational_gaussMeasure : ∀ᵐ x ∂gaussMeasure, Irrational x := by
  rw [ae_iff]
  apply gaussMeasure_absolutelyContinuous_volume_restrict_Icc
  rw [Measure.restrict_apply' measurableSet_Icc]
  have hsub : {x : ℝ | ¬Irrational x} ∩ Icc (0 : ℝ) 1 ⊆ Set.range (Rat.cast : ℚ → ℝ) := by
    intro x ⟨hn, _⟩
    by_contra hnot
    exact hn ((irrational_iff_ne_rational x).mpr fun a b _ heq ↦
      hnot ⟨(a : ℚ) / b, by push_cast; exact heq.symm⟩)
  exact measure_mono_null hsub ((countable_range _).measure_zero volume)

private lemma ae_mem_Ico_gaussMeasure : ∀ᵐ x ∂gaussMeasure, x ∈ Ico (0 : ℝ) 1 := by
  have h1 : ∀ᵐ x ∂gaussMeasure, x ∈ Icc (0 : ℝ) 1 := by
    rw [ae_iff]; exact gaussMeasure_compl_Icc
  have h2 : ∀ᵐ x ∂gaussMeasure, x ≠ 1 := by
    rw [ae_iff]
    apply gaussMeasure_absolutelyContinuous_volume_restrict_Icc
    rw [Measure.restrict_apply' measurableSet_Icc]
    exact measure_mono_null (by intro x hx; simpa using hx.1) (measure_singleton (1 : ℝ))
  filter_upwards [h1, h2] with x hx1 hx2
  exact ⟨hx1.1, lt_of_le_of_ne hx1.2 hx2⟩

private lemma birkhoffAverage_indicator_eq_card_div {α : Type*} (T : α → α) (A : Set α)
    [DecidablePred fun x ↦ x ∈ A] (n : ℕ) (x : α) :
    birkhoffAverage ℝ T (A.indicator (1 : α → ℝ)) n x =
      ((Finset.range n).filter (fun j ↦ T^[j] x ∈ A)).card / (n : ℝ) := by
  rw [birkhoffAverage, birkhoffSum, smul_eq_mul, inv_mul_eq_div]
  congr 1
  rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hj : T^[j] x ∈ A
  · simp [hj]
  · simp [hj]

/-- **Khinchin's Law under `gaussMeasure`** (for a fixed `k ≥ 1`): for `gaussMeasure`-almost every
`x`, the empirical frequency of partial quotient `k` in `(cfDigit x (j + 1))` converges to
`gaussKuzminProb k`. -/
theorem ae_gaussMeasure_tendsto_freq_cfDigit {k : ℕ} (hk : 1 ≤ k) :
    ∀ᵐ x ∂gaussMeasure, Tendsto
      (fun n ↦ ((Finset.range n).filter (fun j ↦ cfDigit x (j + 1) = k)).card / (n : ℝ))
      atTop (𝓝 (gaussKuzminProb k)) := by
  classical
  let A : Set ℝ := Icc (0 : ℝ) 1 ∩ {y : ℝ | gaussDigit y = (k : ℤ)}
  have hA : MeasurableSet A :=
    measurableSet_Icc.inter (measurable_gaussDigit (measurableSet_singleton (k : ℤ)))
  have hmeas_prob : gaussMeasure.real A = gaussKuzminProb k := by
    have h0 := gaussMeasure_real_gaussDigit_iterate_eq 0 hk
    simp only [Function.iterate_zero, id_eq] at h0
    have hset : A = {y : ℝ | y ∈ Icc 0 1 ∧ gaussDigit y = (k : ℤ)} := rfl
    rw [hset, h0, gaussKuzminProb_of_pos hk]
  have hbirk := ergodic_gaussMap.ae_tendsto_birkhoffAverage_indicator_prob hA
  filter_upwards [hbirk, ae_mem_Ico_gaussMeasure, ae_irrational_gaussMeasure] with x hx hx01 hirr
  rw [hmeas_prob] at hx
  refine hx.congr fun n ↦ ?_
  rw [birkhoffAverage_indicator_eq_card_div]
  have hfilt : (Finset.range n).filter (fun j ↦ gaussMap^[j] x ∈ A) =
      (Finset.range n).filter (fun j ↦ cfDigit x (j + 1) = k) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range, A, mem_inter_iff, Set.mem_ofPred_eq]
    refine and_congr_right fun _ ↦ ?_
    have hjIco : gaussMap^[j] x ∈ Ico (0 : ℝ) 1 := iterate_gaussMap_mem_Ico hx01 j
    constructor
    · rintro ⟨_, hgd⟩
      rw [cfDigit_succ, hgd, Int.toNat_natCast]
    · intro hcf
      refine ⟨Ico_subset_Icc_self hjIco, ?_⟩
      rw [← cfDigit_succ_cast_int hx01 j, hcf]
  rw [hfilt]

/-- **Khinchin's Law (`cfDigit` form)**: for Lebesgue-almost every `x ∈ [0, 1)`, simultaneously for
all `k ≥ 1`, the empirical frequency of `cfDigit x (j + 1) = k` converges to
`gaussKuzminProb k`. -/
theorem ae_tendsto_freq_cfDigit :
    ∀ᵐ x ∂volume.restrict (Ico (0 : ℝ) 1), ∀ k : ℕ, 1 ≤ k →
      Tendsto
        (fun n ↦ ((Finset.range n).filter (fun j ↦ cfDigit x (j + 1) = k)).card / (n : ℝ))
        atTop (𝓝 (gaussKuzminProb k)) := by
  have hall : ∀ᵐ x ∂gaussMeasure, ∀ k : ℕ, 1 ≤ k →
      Tendsto
        (fun n ↦ ((Finset.range n).filter (fun j ↦ cfDigit x (j + 1) = k)).card / (n : ℝ))
        atTop (𝓝 (gaussKuzminProb k)) := by
    have hae := ae_all_iff.mpr fun k : {k : ℕ // 1 ≤
        k} ↦ ae_gaussMeasure_tendsto_freq_cfDigit k.property
    exact hae.mono fun x hx k hk ↦ hx ⟨k, hk⟩
  exact ae_restrict_Ico_of_ae_gauss hall

/-- **Khinchin's Law (`Real.partialQuotient` form)**: for Lebesgue-almost every `x ∈ [0, 1)`,
simultaneously for all `k ≥ 1`, the empirical frequency of `x.partialQuotient j = k` converges to
`gaussKuzminProb k`. -/
theorem ae_tendsto_freq_partialQuotient :
    ∀ᵐ x ∂volume.restrict (Ico (0 : ℝ) 1), ∀ k : ℕ, 1 ≤ k →
      Tendsto
        (fun n ↦ ((Finset.range n).filter (fun j ↦ x.partialQuotient j = k)).card / (n : ℝ))
        atTop (𝓝 (gaussKuzminProb k)) := by
  have hirr : ∀ᵐ x ∂volume.restrict (Ico (0 : ℝ) 1), Irrational x ∧ x ∈ Ico (0 : ℝ) 1 :=
    (ae_restrict_Ico_of_ae_gauss ae_irrational_gaussMeasure).and
      (ae_restrict_mem measurableSet_Ico)
  filter_upwards [ae_tendsto_freq_cfDigit, hirr] with x hx ⟨hxirr, hx01⟩ k hk
  refine (hx k hk).congr fun n ↦ ?_
  have hfilt : (Finset.range n).filter (fun j ↦ cfDigit x (j + 1) = k) =
      (Finset.range n).filter (fun j ↦ x.partialQuotient j = k) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range]
    exact and_congr_right fun _ ↦ by rw [partialQuotient_eq_cfDigit_of_mem_Ico hx01 hxirr j]
  rw [hfilt]

end KhinchinLaw

/-! ### 3. Khinchin's Constant and Geometric-Mean Theorem -/

section KhinchinConstant

/-- The logarithmic Khinchin constant `log K₀ = ∑' k : ℕ, gaussKuzminProb k * Real.log k`. -/
noncomputable def khinchinLogConstant : ℝ :=
  ∑' k : ℕ, gaussKuzminProb k * Real.log k

/-- **Khinchin's constant** `K₀ = exp (∑' k : ℕ, gaussKuzminProb k * Real.log k) ≈ 2.68545...`. -/
noncomputable def khinchinConstant : ℝ :=
  Real.exp khinchinLogConstant

theorem khinchinLogConstant_def :
    khinchinLogConstant = ∑' k : ℕ, gaussKuzminProb k * Real.log k := rfl

theorem khinchinConstant_def : khinchinConstant = Real.exp khinchinLogConstant := rfl

private lemma summable_log_div_mul_add_two :
    Summable (fun k : ℕ ↦ Real.log (k : ℝ) / ((k : ℝ) * ((k : ℝ) + 2))) := by
  have hs : Summable (fun k : ℕ ↦ (1 : ℝ) / (k : ℝ) ^ (3 / 2 : ℝ)) :=
    Real.summable_one_div_nat_rpow.mpr (by norm_num)
  refine (hs.mul_left 2).of_nonneg_of_le (fun k ↦ ?_) (fun k ↦ ?_)
  · rcases k with _ | k'
    · simp
    · exact div_nonneg (Real.log_nonneg (by exact_mod_cast Nat.succ_pos k')) (by positivity)
  · rcases k with _ | _ | k''
    · simp
    · simp
    · set m : ℕ := k'' + 2
      have hm_pos : (0 : ℝ) < m := by positivity
      have hlog_le : Real.log (m : ℝ) ≤ 2 * (m : ℝ) ^ (1 / 2 : ℝ) := by
        have h1 : Real.log ((m : ℝ) ^ (1 / 2 : ℝ)) ≤ (m : ℝ) ^ (1 / 2 : ℝ) - 1 :=
          Real.log_le_sub_one_of_pos (by positivity)
        rw [Real.log_rpow hm_pos] at h1
        linarith
      have hpow : (m : ℝ) ^ (1 / 2 : ℝ) / ((m : ℝ) * ((m : ℝ) + 2)) ≤
          1 / (m : ℝ) ^ (3 / 2 : ℝ) := by
        have hmul : (m : ℝ) ^ (1 / 2 : ℝ) * (m : ℝ) ^ (3 / 2 : ℝ) = (m : ℝ) ^ 2 := by
          rw [← Real.rpow_add hm_pos, show (1 / 2 : ℝ) + 3 / 2 = 2 by norm_num, Real.rpow_two]
        rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, hmul]
        nlinarith
      calc Real.log (m : ℝ) / ((m : ℝ) * ((m : ℝ) + 2))
          ≤ 2 * (m : ℝ) ^ (1 / 2 : ℝ) / ((m : ℝ) * ((m : ℝ) + 2)) :=
            div_le_div_of_nonneg_right hlog_le (by positivity)
        _ = 2 * ((m : ℝ) ^ (1 / 2 : ℝ) / ((m : ℝ) * ((m : ℝ) + 2))) := by ring
        _ ≤ 2 * (1 / (m : ℝ) ^ (3 / 2 : ℝ)) := mul_le_mul_of_nonneg_left hpow zero_le_two

/-- The series `∑ k, gaussKuzminProb k * Real.log k` converges unconditionally. -/
theorem summable_gaussKuzminProb_mul_log :
    Summable (fun k : ℕ ↦ gaussKuzminProb k * Real.log k) := by
  refine (summable_log_div_mul_add_two.div_const (Real.log 2)).of_nonneg_of_le
    (fun k ↦ ?_) (fun k ↦ ?_)
  · rcases k with _ | k'
    · simp
    · exact mul_nonneg (gaussKuzminProb_nonneg _)
        (Real.log_nonneg (by exact_mod_cast Nat.succ_pos k'))
  · rcases k with _ | k'
    · simp
    · have hk1 : 1 ≤ k' + 1 := by omega
      have hlog_nn : 0 ≤ Real.log ((k' + 1 : ℕ) : ℝ) :=
        Real.log_nonneg (by exact_mod_cast hk1)
      calc gaussKuzminProb (k' + 1) * Real.log ((k' + 1 : ℕ) : ℝ)
          ≤ (1 / (((k' + 1 : ℕ) : ℝ) * (((k' + 1 : ℕ) : ℝ) + 2) * Real.log 2)) *
              Real.log ((k' + 1 : ℕ) : ℝ) :=
            mul_le_mul_of_nonneg_right (gaussKuzminProb_le_div hk1) hlog_nn
        _ = (Real.log ((k' + 1 : ℕ) : ℝ) / (((k' + 1 : ℕ) : ℝ) *
              (((k' + 1 : ℕ) : ℝ) + 2))) / Real.log 2 := by
            rw [div_div, div_mul_eq_mul_div, one_mul, ← div_div, div_right_comm]

private lemma hasSum_gaussMeasure_digit_piece {f : ℕ → ℝ}
    (hf_sum : Summable fun k : ℕ ↦ gaussKuzminProb k * |f k|) :
    Integrable (fun x : ℝ ↦ f (gaussDigit x).toNat) gaussMeasure ∧
      ∫ x : ℝ, f (gaussDigit x).toNat ∂gaussMeasure = ∑' k : ℕ, gaussKuzminProb k * f k := by
  let g : ℝ → ℝ := fun x ↦ f (gaussDigit x).toNat
  let C : ℕ → Set ℝ := fun k ↦ Icc (0 : ℝ) 1 ∩ {x : ℝ | gaussDigit x = (k : ℤ)}
  have hC_meas : ∀ k : ℕ, MeasurableSet (C k) := fun k ↦
    measurableSet_Icc.inter (measurable_gaussDigit (measurableSet_singleton (k : ℤ)))
  have hC_disj : Pairwise (Disjoint on C) := fun i j hij ↦ by
    rw [Function.onFun, Set.disjoint_left]
    intro x hxi hxj
    exact hij (Int.ofNat.inj (hxi.2.symm.trans hxj.2))
  have hC_prob : ∀ k : ℕ, 1 ≤ k → gaussMeasure.real (C k) = gaussKuzminProb k := fun k hk ↦ by
    have h0 := gaussMeasure_real_gaussDigit_iterate_eq 0 hk
    simp only [Function.iterate_zero, id_eq] at h0
    rw [← gaussKuzminProb_of_pos hk] at h0
    exact h0
  have hC0 : gaussMeasure (C 0) = 0 := by
    have hsub : C 0 ⊆ ({0} : Set ℝ) := by
      intro x ⟨hx, hgd⟩
      by_contra hx0
      have hx_pos : 0 < x := lt_of_le_of_ne hx.1 (fun h ↦ hx0 h.symm)
      have h1 : (1 : ℝ) ≤ x⁻¹ := (one_le_inv₀ hx_pos).mpr hx.2
      have hgd1 : 1 ≤ gaussDigit x := by
        rw [gaussDigit_eq_floor_inv, Int.le_floor]; exact_mod_cast h1
      have hgd0 : gaussDigit x = 0 := hgd
      omega
    apply measure_mono_null hsub
    apply gaussMeasure_absolutelyContinuous_volume_restrict_Icc
    rw [Measure.restrict_apply' measurableSet_Icc]
    exact measure_mono_null inter_subset_left (measure_singleton (0 : ℝ))
  have h_ae_union : ∀ᵐ x ∂gaussMeasure, x ∈ ⋃ k : ℕ, C k := by
    filter_upwards [ae_mem_Ico_gaussMeasure] with x hx
    have hgd0 : 0 ≤ gaussDigit x := by
      rw [gaussDigit_eq_floor_inv]; exact Int.floor_nonneg.mpr (inv_nonneg.mpr hx.1)
    obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le hgd0
    exact mem_iUnion.mpr ⟨k, Ico_subset_Icc_self hx, hk⟩
  have hg_meas : Measurable g :=
    measurable_from_nat.comp ((Measurable.of_discrete (f := Int.toNat)).comp measurable_gaussDigit)
  have h_int_piece : ∀ k : ℕ, IntegrableOn g (C k) gaussMeasure := fun k ↦ by
    have hfin : gaussMeasure (C k) < ⊤ := measure_lt_top gaussMeasure _
    refine (integrableOn_const (C := f k) hfin.ne).congr_fun (fun x hx ↦ ?_) (hC_meas k)
    dsimp only [g]; rw [hx.2, Int.toNat_natCast]
  have h_sum_norm : Summable (fun k : ℕ ↦ ∫ x in C k, ‖g x‖ ∂gaussMeasure) := by
    have heq : (fun k : ℕ ↦ ∫ x in C k, ‖g x‖ ∂gaussMeasure) =
        fun k : ℕ ↦ gaussKuzminProb k * |f k| := by
      ext k
      have hconst : ∫ x in C k, ‖g x‖ ∂gaussMeasure = ∫ _ in C k, |f k| ∂gaussMeasure := by
        refine setIntegral_congr_fun (hC_meas k) fun x hx ↦ ?_
        dsimp only [g]; rw [hx.2, Int.toNat_natCast, Real.norm_eq_abs]
      rw [hconst, setIntegral_const, smul_eq_mul]
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · simp [measureReal_def, hC0]
      · rw [hC_prob k hk]
    rw [heq]; exact hf_sum
  have hg_int_U : IntegrableOn g (⋃ k : ℕ, C k) gaussMeasure :=
    integrableOn_iUnion_of_summable_integral_norm h_int_piece h_sum_norm
  have hg_int : Integrable g gaussMeasure := by
    rw [← integrableOn_univ]
    refine hg_int_U.congr_set_ae ?_
    exact (ae_eq_univ.mpr h_ae_union).symm
  have hg_eq_tsum : ∫ x : ℝ, g x ∂gaussMeasure = ∑' k : ℕ, ∫ x in C k, g x ∂gaussMeasure := by
    have hU_ae : (⋃ k : ℕ, C k) =ᵐ[gaussMeasure] univ := ae_eq_univ.mpr h_ae_union
    rw [← setIntegral_univ, ← setIntegral_congr_set hU_ae]
    exact integral_iUnion hC_meas hC_disj hg_int_U
  have hpiece_eq : (fun k : ℕ ↦ ∫ x in C k, g x ∂gaussMeasure) =
      fun k : ℕ ↦ gaussKuzminProb k * f k := by
    ext k
    have hconst : ∫ x in C k, g x ∂gaussMeasure = ∫ _ in C k, f k ∂gaussMeasure := by
      refine setIntegral_congr_fun (hC_meas k) fun x hx ↦ ?_
      dsimp only [g]; rw [hx.2, Int.toNat_natCast]
    rw [hconst, setIntegral_const, smul_eq_mul]
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp [measureReal_def, hC0]
    · rw [hC_prob k hk]
  exact ⟨hg_int, by rw [hg_eq_tsum, hpiece_eq]⟩

/-- The log first Gauss digit `x ↦ Real.log ((gaussDigit x).toNat : ℝ)` is integrable with
respect to `gaussMeasure`. -/
theorem integrable_log_gaussDigit_gaussMeasure :
    Integrable (fun x : ℝ ↦ Real.log ((gaussDigit x).toNat : ℝ)) gaussMeasure := by
  refine (hasSum_gaussMeasure_digit_piece (f := fun k : ℕ ↦ Real.log (k : ℝ)) ?_).1
  refine summable_gaussKuzminProb_mul_log.congr fun k ↦ ?_
  rcases k with _ | k'
  · simp
  · rw [abs_of_nonneg (Real.log_nonneg (by exact_mod_cast Nat.succ_pos k'))]

/-- The integral of `Real.log ((gaussDigit x).toNat : ℝ)` under `gaussMeasure` equals
`khinchinLogConstant`. -/
theorem integral_log_gaussDigit_eq_khinchinLogConstant :
    ∫ x : ℝ, Real.log ((gaussDigit x).toNat : ℝ) ∂gaussMeasure = khinchinLogConstant := by
  refine (hasSum_gaussMeasure_digit_piece (f := fun k : ℕ ↦ Real.log (k : ℝ)) ?_).2
  refine summable_gaussKuzminProb_mul_log.congr fun k ↦ ?_
  rcases k with _ | k'
  · simp
  · rw [abs_of_nonneg (Real.log_nonneg (by exact_mod_cast Nat.succ_pos k'))]

/-- Khinchin's logarithmic constant is strictly positive (`0 < khinchinLogConstant`). -/
theorem khinchinLogConstant_pos : 0 < khinchinLogConstant := by
  have hterm2 : 0 < gaussKuzminProb 2 * Real.log 2 :=
    mul_pos (gaussKuzminProb_pos (by omega)) (Real.log_pos one_lt_two)
  have hle : gaussKuzminProb 2 * Real.log 2 ≤ khinchinLogConstant :=
    summable_gaussKuzminProb_mul_log.le_tsum 2 fun k _ ↦ by
      rcases k with _ | k'
      · simp
      · exact mul_nonneg (gaussKuzminProb_nonneg _)
          (Real.log_nonneg (by exact_mod_cast Nat.succ_pos k'))
  exact hterm2.trans_le hle

/-- Khinchin's constant satisfies `1 < khinchinConstant`. -/
theorem khinchinConstant_gt_one : 1 < khinchinConstant := by
  rw [khinchinConstant_def, Real.one_lt_exp_iff]
  exact khinchinLogConstant_pos

private lemma sum_Ico_telescope_sub_two (M : ℕ) (hM : 5 ≤ M) :
    ∑ k ∈ Finset.Ico 5 M, (1 : ℝ) / ((k : ℝ) * ((k : ℝ) - 2)) =
      7 / 24 - (1 / ((M : ℝ) - 2) + 1 / ((M : ℝ) - 1)) / 2 := by
  induction M, hM using Nat.le_induction with
  | base =>
    simp only [Finset.Ico_self, Finset.sum_empty]
    norm_num
  | succ m hm ih =>
    rw [Finset.sum_Ico_succ_top hm, ih]
    have hm5 : (5 : ℝ) ≤ m := by exact_mod_cast hm
    have h0 : (m : ℝ) ≠ 0 := by linarith
    have h1 : (m : ℝ) - 1 ≠ 0 := by linarith
    have h2 : (m : ℝ) - 2 ≠ 0 := by linarith
    have h3 : (m : ℝ) + 1 - 2 = (m : ℝ) - 1 := by ring
    have h4 : (m : ℝ) + 1 - 1 = (m : ℝ) := by ring
    push_cast
    rw [h3, h4]
    field_simp [h0, h1, h2]
    ring

private lemma real_log_three_halves_gt : (0.401 : ℝ) < Real.log (3 / 2 : ℝ) := by
  let φ : ℝ → ℝ := fun u ↦ Real.log (1 + u) - (u - u ^ 2 / 2 + u ^ 3 / 3 - u ^ 4 / 4)
  have hderiv : ∀ t ∈ Icc (0 : ℝ) (1 / 2 : ℝ), HasDerivAt φ (t ^ 4 / (1 + t)) t := by
    intro t ht
    have h1t : (1 : ℝ) + t ≠ 0 := by linarith [ht.1]
    have hd1 : HasDerivAt (fun u : ℝ ↦ Real.log (1 + u)) (1 / (1 + t)) t := by
      have hlin : HasDerivAt (fun u : ℝ ↦ 1 + u) 1 t := (hasDerivAt_id t).const_add 1
      simpa only [one_div, mul_one] using hlin.log h1t
    have hd2 : HasDerivAt (fun u : ℝ ↦ u - u ^ 2 / 2 + u ^ 3 / 3 - u ^ 4 / 4)
        (1 - t + t ^ 2 - t ^ 3) t := by
      have hp1 : HasDerivAt (fun u : ℝ ↦ u) 1 t := hasDerivAt_id t
      have hp2 : HasDerivAt (fun u : ℝ ↦ u ^ 2 / 2) t t := by
        simpa using (hasDerivAt_pow 2 t).div_const 2
      have hp3 : HasDerivAt (fun u : ℝ ↦ u ^ 3 / 3) (t ^ 2) t := by
        convert (hasDerivAt_pow 3 t).div_const 3 using 1; ring
      have hp4 : HasDerivAt (fun u : ℝ ↦ u ^ 4 / 4) (t ^ 3) t := by
        convert (hasDerivAt_pow 4 t).div_const 4 using 1; ring
      exact ((hp1.sub hp2).add hp3).sub hp4
    convert hd1.sub hd2 using 1
    field_simp [h1t]; ring
  have hm : MonotoneOn φ (Icc 0 (1 / 2)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 2))
    · refine ContinuousOn.sub ?_ (by fun_prop)
      exact ContinuousOn.log (continuousOn_const.add continuousOn_id) fun u hu ↦ by linarith [hu.1]
    · refine DifferentiableOn.sub ?_ (by fun_prop)
      intro u hu
      have h1u : 1 + u ≠ 0 := by linarith [(interior_subset hu).1]
      exact (((differentiableAt_const (1 : ℝ)).add differentiableAt_id).log
        h1u).differentiableWithinAt
    · intro u hu
      have hu' : u ∈ Icc (0 : ℝ) (1 / 2 : ℝ) := interior_subset hu
      rw [(hderiv u hu').deriv]
      exact div_nonneg (pow_nonneg hu'.1 4) (by linarith [hu'.1])
  have hle := hm (⟨le_rfl, by norm_num⟩ : (0 : ℝ) ∈ Icc 0 (1 / 2))
    (⟨by norm_num, le_rfl⟩ : (1 / 2 : ℝ) ∈ Icc 0 (1 / 2)) (by norm_num)
  dsimp only [φ] at hle
  simp only [add_zero, Real.log_one, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, zero_div] at hle
  norm_num at hle; linarith

private lemma sum_range_gaussKuzminProb_mul_log_le {N : ℕ} (hN5 : 5 ≤ N) :
    ∑ k ∈ Finset.range N, gaussKuzminProb k * Real.log k ≤
      (1 / (2 * Real.log 2)) *
        ((3 / 4 : ℝ) * Real.log 2 + (1 / 3 : ℝ) * Real.log 3 + 7 / 12) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have h1 : ∑ k ∈ Finset.range N, gaussKuzminProb k * Real.log k ≤
      (1 / Real.log 2) * ∑ k ∈ Finset.Ico 2 N, Real.log (k : ℝ) / ((k : ℝ) * ((k : ℝ) + 2)) := by
    have hsplit : Finset.range N = insert 0 (insert 1 (Finset.Ico 2 N)) := by
      ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
    rw [hsplit, Finset.sum_insert (by simp), Finset.sum_insert (by simp),
      gaussKuzminProb_zero, zero_mul, zero_add, Nat.cast_one, Real.log_one, mul_zero, zero_add,
      Finset.mul_sum]
    refine Finset.sum_le_sum fun k hk ↦ ?_
    have hk2 : 2 ≤ k := (Finset.mem_Ico.mp hk).1
    have hlog_nn : 0 ≤ Real.log (k : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ k))
    have hle := mul_le_mul_of_nonneg_right (gaussKuzminProb_le_div (by omega : 1 ≤ k)) hlog_nn
    refine hle.trans_eq ?_
    have hk_ne : (k : ℝ) ≠ 0 := by positivity
    have hk2_ne : (k : ℝ) + 2 ≠ 0 := by positivity
    field_simp [hk_ne, hk2_ne, hlog2_pos.ne']
  have h2 : ∑ k ∈ Finset.Ico 2 N, Real.log (k : ℝ) / ((k : ℝ) * ((k : ℝ) + 2)) ≤
      (1 / 2 : ℝ) * ((3 / 4 : ℝ) * Real.log 2 + (1 / 3 : ℝ) * Real.log 3 + 7 / 12) := by
    have h_id : ∑ k ∈ Finset.Ico 2 N, Real.log (k : ℝ) / ((k : ℝ) * ((k : ℝ) + 2)) =
        (1 / 2 : ℝ) * (∑ k ∈ Finset.Ico 2 N, Real.log (k : ℝ) / (k : ℝ) -
          ∑ k ∈ Finset.Ico 2 N, Real.log (k : ℝ) / ((k : ℝ) + 2)) := by
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast (Finset.mem_Ico.mp hk).1
      field_simp; ring
    rw [h_id]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    have hs1 : Finset.Ico 2 N = {2, 3, 4} ∪ Finset.Ico 5 N := by
      ext k; simp only [Finset.mem_Ico, Finset.mem_union, Finset.mem_insert,
        Finset.mem_singleton]; omega
    have hdisj1 : Disjoint ({2, 3, 4} : Finset ℕ) (Finset.Ico 5 N) := by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx1
      rw [Finset.mem_Ico] at hx2; omega
    have h_shift : ∑ k ∈ Finset.Ico 2 N, Real.log (k : ℝ) / ((k : ℝ) + 2) =
        ∑ k ∈ Finset.Ico 4 (N + 2), Real.log ((k : ℝ) - 2) / (k : ℝ) := by
      refine Finset.sum_bij (fun k _ ↦ k + 2) (fun k hk ↦ ?_) (fun a _ b _ hab ↦ by omega)
        (fun b hb ↦ ?_) (fun k _ ↦ ?_)
      · rw [Finset.mem_Ico] at hk ⊢; omega
      · rw [Finset.mem_Ico] at hb; exact ⟨b - 2, Finset.mem_Ico.mpr (by omega), by omega⟩
      · push_cast; ring_nf
    have hs2 : Finset.Ico 4 (N + 2) = {4} ∪ Finset.Ico 5 N ∪ {N, N + 1} := by
      ext k; simp only [Finset.mem_Ico, Finset.mem_union, Finset.mem_insert,
        Finset.mem_singleton]; omega
    have hdisj2a : Disjoint ({4} : Finset ℕ) (Finset.Ico 5 N) := by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      rw [Finset.mem_singleton] at hx1; rw [Finset.mem_Ico] at hx2; omega
    have hdisj2b : Disjoint ({4} ∪ Finset.Ico 5 N : Finset ℕ) {N, N + 1} := by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_Ico] at hx1
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx2; omega
    have h_tail_nn : 0 ≤ ∑ k ∈ ({N, N + 1} : Finset ℕ), Real.log ((k : ℝ) - 2) / (k : ℝ) :=
      Finset.sum_nonneg fun k hk ↦ div_nonneg (Real.log_nonneg (by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hk
        have : (3 : ℝ) ≤ k := by exact_mod_cast (by rcases hk with rfl | rfl <;> omega : 3 ≤ k)
        linarith)) (Nat.cast_nonneg k)
    have hsum_left : ∑ k ∈ Finset.Ico 2 N, Real.log (k : ℝ) / (k : ℝ) =
        ∑ k ∈ ({2, 3, 4} : Finset ℕ), Real.log (k : ℝ) / (k : ℝ) +
          ∑ k ∈ Finset.Ico 5 N, Real.log (k : ℝ) / (k : ℝ) := by
      rw [hs1, Finset.sum_union hdisj1]
    have hsum_right : ∑ k ∈ Finset.Ico 2 N, Real.log (k : ℝ) / ((k : ℝ) + 2) =
        ∑ k ∈ ({4} : Finset ℕ), Real.log ((k : ℝ) - 2) / (k : ℝ) +
          ∑ k ∈ Finset.Ico 5 N, Real.log ((k : ℝ) - 2) / (k : ℝ) +
          ∑ k ∈ ({N, N + 1} : Finset ℕ), Real.log ((k : ℝ) - 2) / (k : ℝ) := by
      rw [h_shift, hs2, Finset.sum_union hdisj2b, Finset.sum_union hdisj2a]
    rw [hsum_left, hsum_right]
    have h_head1 : ∑ k ∈ ({2, 3, 4} : Finset ℕ), Real.log (k : ℝ) / (k : ℝ) =
        Real.log 2 / 2 + Real.log 3 / 3 + Real.log 4 / 4 := by
      rw [Finset.sum_insert (by decide), Finset.sum_pair (by decide)]; norm_num; ring
    have h_head2 : ∑ k ∈ ({4} : Finset ℕ), Real.log ((k : ℝ) - 2) / (k : ℝ) = Real.log 2 / 4 := by
      rw [Finset.sum_singleton]; norm_num
    have h_log4 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]; norm_num
    have h_diff_sum : ∑ k ∈ Finset.Ico 5 N, Real.log (k : ℝ) / (k : ℝ) -
        ∑ k ∈ Finset.Ico 5 N, Real.log ((k : ℝ) - 2) / (k : ℝ) ≤
        2 * ∑ k ∈ Finset.Ico 5 N, (1 : ℝ) / ((k : ℝ) * ((k : ℝ) - 2)) := by
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_le_sum fun k hk ↦ ?_
      have hk5 : (5 : ℝ) ≤ k := by exact_mod_cast (Finset.mem_Ico.mp hk).1
      have hk_pos : (0 : ℝ) < k := by linarith
      have hk2_pos : (0 : ℝ) < (k : ℝ) - 2 := by linarith
      have hdiv : Real.log (k : ℝ) / (k : ℝ) - Real.log ((k : ℝ) - 2) / (k : ℝ) =
          Real.log ((k : ℝ) / ((k : ℝ) - 2)) / (k : ℝ) := by
        rw [← sub_div, Real.log_div hk_pos.ne' hk2_pos.ne']
      have hlog_ub : Real.log ((k : ℝ) / ((k : ℝ) - 2)) ≤ 2 / ((k : ℝ) - 2) := by
        refine (Real.log_le_sub_one_of_pos (div_pos hk_pos hk2_pos)).trans_eq ?_
        field_simp [hk2_pos.ne']; ring
      rw [hdiv]
      calc Real.log ((k : ℝ) / ((k : ℝ) - 2)) / (k : ℝ)
          ≤ (2 / ((k : ℝ) - 2)) / (k : ℝ) := div_le_div_of_nonneg_right hlog_ub hk_pos.le
        _ = 2 * (1 / ((k : ℝ) * ((k : ℝ) - 2))) := by field_simp [hk_pos.ne', hk2_pos.ne']
    have htel_le : ∑ k ∈ Finset.Ico 5 N, (1 : ℝ) / ((k : ℝ) * ((k : ℝ) - 2)) ≤ 7 / 24 := by
      rw [sum_Ico_telescope_sub_two N hN5]
      have hN_r : (5 : ℝ) ≤ N := by exact_mod_cast hN5
      have hN2 : (0 : ℝ) < (N : ℝ) - 2 := by linarith
      have hN1 : (0 : ℝ) < (N : ℝ) - 1 := by linarith
      have hpos : 0 ≤ (1 / ((N : ℝ) - 2) + 1 / ((N : ℝ) - 1)) / 2 := by positivity
      linarith
    rw [h_head1, h_head2, h_log4]; linarith
  calc ∑ k ∈ Finset.range N, gaussKuzminProb k * Real.log k
      ≤ (1 / Real.log 2) * ∑ k ∈ Finset.Ico 2 N, Real.log (k : ℝ) / ((k : ℝ) * ((k : ℝ) + 2)) :=
        h1
    _ ≤ (1 / Real.log 2) *
          ((1 / 2 : ℝ) * ((3 / 4 : ℝ) * Real.log 2 + (1 / 3 : ℝ) * Real.log 3 + 7 / 12)) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = (1 / (2 * Real.log 2)) *
          ((3 / 4 : ℝ) * Real.log 2 + (1 / 3 : ℝ) * Real.log 3 + 7 / 12) := by ring

/-- Khinchin's constant satisfies `khinchinConstant < 3`. -/
theorem khinchinConstant_lt_three : khinchinConstant < 3 := by
  rw [khinchinConstant_def, ← Real.lt_log_iff_exp_lt (by norm_num)]
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog2_lo : (0.693147 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlog2_hi : Real.log 2 < (0.693148 : ℝ) := by linarith [Real.log_two_lt_d9]
  have hlog32_lo : (0.401 : ℝ) < Real.log (3 / 2 : ℝ) := real_log_three_halves_gt
  have hlog3_eq : Real.log 3 = Real.log 2 + Real.log (3 / 2 : ℝ) := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
  have hlog3_lo : (1.0941 : ℝ) < Real.log 3 := by linarith
  have hlog3_hi : Real.log 3 < (1.1932 : ℝ) := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3 / 2)]
  have htsum_le : khinchinLogConstant ≤
      (1 / (2 * Real.log 2)) *
        ((3 / 4 : ℝ) * Real.log 2 + (1 / 3 : ℝ) * Real.log 3 + 7 / 12) := by
    rw [khinchinLogConstant_def]
    exact le_of_tendsto summable_gaussKuzminProb_mul_log.hasSum.tendsto_sum_nat
      (eventually_atTop.mpr ⟨5, fun N hN5 ↦ sum_range_gaussKuzminProb_mul_log_le hN5⟩)
  have hnum : (3 / 4 : ℝ) * Real.log 2 + (1 / 3 : ℝ) * Real.log 3 + 7 / 12 <
      2 * Real.log 2 * Real.log 3 := by
    have h1 : (3 / 4 : ℝ) * Real.log 2 + (1 / 3 : ℝ) * Real.log 3 + 7 / 12 < 1.501 := by linarith
    have h2 : 1.516 < 2 * Real.log 2 * Real.log 3 := by nlinarith
    linarith
  have hlt : (1 / (2 * Real.log 2)) *
      ((3 / 4 : ℝ) * Real.log 2 + (1 / 3 : ℝ) * Real.log 3 + 7 / 12) < Real.log 3 := by
    rw [one_div_mul_eq_div, div_lt_iff₀ (by positivity)]; linarith
  exact htsum_le.trans_lt hlt

/-- **Khinchin's Geometric-Mean Theorem (`cfDigit` form)**: for Lebesgue-almost every
`x ∈ [0, 1)`, `(∏ j ∈ Finset.range n, (cfDigit x (j + 1) : ℝ)) ^ ((n : ℝ)⁻¹) → khinchinConstant`
as `n → ∞`. -/
theorem ae_tendsto_geomMean_cfDigit :
    ∀ᵐ x ∂volume.restrict (Ico (0 : ℝ) 1), Tendsto
      (fun n : ℕ ↦ (∏ j ∈ Finset.range n, (cfDigit x (j + 1) : ℝ)) ^ ((n : ℝ)⁻¹))
      atTop (𝓝 khinchinConstant) := by
  have hbirk := ergodic_gaussMap.ae_tendsto_birkhoffAverage_integral
    integrable_log_gaussDigit_gaussMeasure
  rw [integral_log_gaussDigit_eq_khinchinLogConstant] at hbirk
  have hae : ∀ᵐ x ∂gaussMeasure, Tendsto
      (fun n : ℕ ↦ (∏ j ∈ Finset.range n, (cfDigit x (j + 1) : ℝ)) ^ ((n : ℝ)⁻¹))
      atTop (𝓝 khinchinConstant) := by
    filter_upwards [hbirk, ae_mem_Ico_gaussMeasure, ae_irrational_gaussMeasure] with x hx hx01 hirr
    have hexp : Tendsto
        (fun n : ℕ ↦ Real.exp (birkhoffAverage ℝ gaussMap
          (fun y : ℝ ↦ Real.log ((gaussDigit y).toNat : ℝ)) n x))
        atTop (𝓝 khinchinConstant) :=
      (Real.continuous_exp.tendsto khinchinLogConstant).comp hx
    refine hexp.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hd_pos : ∀ j ∈ Finset.range n, 0 < (cfDigit x (j + 1) : ℝ) := fun j _ ↦ by
      exact_mod_cast (irrational_iff_forall_one_le_cfDigit hx01).mp hirr (j + 1) (by omega)
    have hprod_pos : 0 < ∏ j ∈ Finset.range n, (cfDigit x (j + 1) : ℝ) :=
      Finset.prod_pos hd_pos
    have havg : birkhoffAverage ℝ gaussMap
          (fun y : ℝ ↦ Real.log ((gaussDigit y).toNat : ℝ)) n x =
        (n : ℝ)⁻¹ * Real.log (∏ j ∈ Finset.range n, (cfDigit x (j + 1) : ℝ)) := by
      rw [birkhoffAverage, birkhoffSum, smul_eq_mul,
        Real.log_prod (fun j hj ↦ (hd_pos j hj).ne')]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [cfDigit_succ]
    rw [havg, mul_comm, Real.rpow_def_of_pos hprod_pos]
  exact ae_restrict_Ico_of_ae_gauss hae

/-- **Khinchin's Geometric-Mean Theorem (`Real.partialQuotient` form)**: for Lebesgue-almost every
`x ∈ [0, 1)`, `(∏ j ∈ Finset.range n, (x.partialQuotient j : ℝ)) ^ ((n : ℝ)⁻¹) → khinchinConstant`
as `n → ∞`. -/
theorem ae_tendsto_geomMean_partialQuotient :
    ∀ᵐ x ∂volume.restrict (Ico (0 : ℝ) 1), Tendsto
      (fun n : ℕ ↦ (∏ j ∈ Finset.range n, (x.partialQuotient j : ℝ)) ^ ((n : ℝ)⁻¹))
      atTop (𝓝 khinchinConstant) := by
  have hirr : ∀ᵐ x ∂volume.restrict (Ico (0 : ℝ) 1), Irrational x ∧ x ∈ Ico (0 : ℝ) 1 :=
    (ae_restrict_Ico_of_ae_gauss ae_irrational_gaussMeasure).and
      (ae_restrict_mem measurableSet_Ico)
  filter_upwards [ae_tendsto_geomMean_cfDigit, hirr] with x hx ⟨hxirr, hx01⟩
  refine hx.congr fun n ↦ ?_
  congr 1
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [partialQuotient_eq_cfDigit_of_mem_Ico hx01 hxirr j]

end KhinchinConstant

/-! ### 4. Arithmetic-Mean Divergence and Khinchin's Approximation Speed -/

section ApproximationSpeed

/-- The series `∑ n, 1 / ((n + 2) * log (n + 2))` diverges. -/
theorem not_summable_one_div_mul_log :
    ¬ Summable (fun n : ℕ ↦ 1 / (((n : ℝ) + 2) * Real.log ((n : ℝ) + 2))) := by
  intro hs
  let f : ℕ → ℝ := fun n ↦ if n ≤ 1 then 1 else 1 / ((n : ℝ) * Real.log (n : ℝ))
  have hf_nn : ∀ n : ℕ, 0 ≤ f n := fun n ↦ by
    dsimp only [f]
    split_ifs with h
    · exact zero_le_one
    · have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast (by omega : 2 ≤ n)
      exact div_nonneg zero_le_one
        (mul_nonneg (by linarith) (Real.log_nonneg (by linarith)))
  have hf_mono : ∀ ⦃m n : ℕ⦄, 0 < m → m ≤ n → f n ≤ f m := by
    intro m n hm hmn
    dsimp only [f]
    split_ifs with hn hm'
    · exact le_rfl
    · omega
    · have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast (by omega : 2 ≤ n)
      have hdiv_le : 1 / ((n : ℝ) * Real.log (n : ℝ)) ≤ 1 / (2 * Real.log 2) := by
        refine one_div_le_one_div_of_le (mul_pos zero_lt_two (Real.log_pos one_lt_two)) ?_
        exact mul_le_mul hn2 (Real.log_le_log zero_lt_two hn2)
          (Real.log_pos one_lt_two).le (by linarith)
      have h2log2 : 1 ≤ 2 * Real.log 2 := by linarith [Real.log_two_gt_d9]
      exact hdiv_le.trans ((one_div_le_one_div_of_le zero_lt_one h2log2).trans_eq one_div_one)
    · have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast (by omega : 2 ≤ m)
      have hmnR : (m : ℝ) ≤ n := by exact_mod_cast hmn
      have hlogm : 0 < Real.log (m : ℝ) := Real.log_pos (by linarith)
      exact one_div_le_one_div_of_le (mul_pos (by linarith) hlogm)
        (mul_le_mul hmnR (Real.log_le_log (by linarith) hmnR) hlogm.le (by linarith))
  have hf_sum : Summable f := by
    have hs_shift : Summable (fun n : ℕ ↦ f (n + 2)) := by
      refine hs.congr fun n ↦ ?_
      dsimp only [f]
      rw [ite_eq_right (by omega : ¬ n + 2 ≤ 1)]
      push_cast; rfl
    exact (_root_.summable_nat_add_iff 2).mp hs_shift
  have hcond : Summable (fun k : ℕ ↦ (2 : ℝ) ^ k * f (2 ^ k)) :=
    (summable_condensed_iff_of_nonneg hf_nn hf_mono).mpr hf_sum
  have hharm : Summable (fun k : ℕ ↦ (1 / Real.log 2) * (1 / (k : ℝ))) := by
    refine hcond.of_nonneg_of_le (fun k ↦ by positivity) (fun k ↦ ?_)
    rcases Nat.lt_or_ge k 1 with hk | hk
    · obtain rfl : k = 0 := by omega
      simp [f]
    · have hk2 : 2 ≤ 2 ^ k := by
        calc 2 = 2 ^ 1 := (pow_one 2).symm
          _ ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk
      have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
      have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
      have hf_eq : f (2 ^ k) = 1 / ((2 : ℝ) ^ k * ((k : ℝ) * Real.log 2)) := by
        dsimp only [f]
        rw [ite_eq_right (by omega : ¬ 2 ^ k ≤ 1), Nat.cast_pow, Nat.cast_two, Real.log_pow]
      rw [hf_eq]
      have heq : (2 : ℝ) ^ k * (1 / ((2 : ℝ) ^ k * ((k : ℝ) * Real.log 2))) =
          (1 / Real.log 2) * (1 / (k : ℝ)) := by
        have h2k : (2 : ℝ) ^ k ≠ 0 := by positivity
        field_simp [h2k, hkpos.ne', hlog2.ne']
      exact heq.ge
  have hharm' : Summable (fun k : ℕ ↦ (1 : ℝ) / (k : ℝ)) := by
    simpa [Real.log_pos one_lt_two |>.ne'] using hharm.mul_left (Real.log 2)
  exact Real.not_summable_one_div_natCast hharm'

/-- **Borel–Bernstein `n log n` lower bound**: for Lebesgue-almost every `x ∈ [0, 1)` and every
real `C : ℝ`, `C * n * log n < cfDigit x n` holds for infinitely many `n`. -/
theorem ae_frequently_cfDigit_gt_mul_log :
    ∀ᵐ x ∂volume.restrict (Ico (0 : ℝ) 1), Irrational x ∧ ∀ C : ℝ,
      ∃ᶠ n : ℕ in atTop, C * (n : ℝ) * Real.log (n : ℝ) < (cfDigit x n : ℝ) := by
  have h_for : ∀ M : ℕ, ∀ᵐ x ∂volume.restrict (Ico (0 : ℝ) 1),
      Irrational x ∧ ∃ᶠ n : ℕ in atTop, ((M + 1 : ℕ) : ℝ) * (n : ℝ) * Real.log (n : ℝ) <
        (cfDigit x n : ℝ) := by
    intro M
    let φ : ℕ → ℝ := fun n ↦
      if n ≤ 1 then 1 else ((M + 2 : ℕ) : ℝ) * (n : ℝ) * Real.log (n : ℝ)
    have hφ : ∀ n, 1 ≤ n → 0 < φ n := fun n hn ↦ by
      dsimp only [φ]
      split_ifs with h
      · exact zero_lt_one
      · have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast (by omega : 2 ≤ n)
        exact mul_pos (mul_pos (by positivity) (by linarith)) (Real.log_pos (by linarith))
    have hns : ¬ Summable fun n : ℕ ↦ 1 / φ n := by
      intro hs
      have h_shift : Summable (fun n : ℕ ↦ 1 / φ (n + 2)) :=
        (_root_.summable_nat_add_iff 2).mpr hs
      have h_mul : Summable (fun n : ℕ ↦
          ((M + 2 : ℕ) : ℝ) * (1 / φ (n + 2))) := h_shift.mul_left _
      have heq : (fun n : ℕ ↦ ((M + 2 : ℕ) : ℝ) * (1 / φ (n + 2))) =
          fun n : ℕ ↦ 1 / (((n : ℝ) + 2) * Real.log ((n : ℝ) + 2)) := by
        ext n
        dsimp only [φ]
        rw [ite_eq_right (by omega : ¬ n + 2 ≤ 1)]
        push_cast
        have hM2 : ((M : ℝ) + 2) ≠ 0 := by positivity
        field_simp [hM2]
      rw [heq] at h_mul
      exact not_summable_one_div_mul_log h_mul
    refine (ae_frequently_cfDigit_ge_of_not_summable hφ hns).mono fun x ⟨hirr, hfreq⟩ ↦ ?_
    refine ⟨hirr, ?_⟩
    have hfreq2 : ∃ᶠ n : ℕ in atTop, φ n ≤ (cfDigit x n : ℝ) ∧ 2 ≤ n :=
      hfreq.and_eventually (eventually_ge_atTop 2)
    refine hfreq2.mono fun n ⟨hle, hn2⟩ ↦ ?_
    dsimp only [φ] at hle
    rw [ite_eq_right (by omega : ¬ n ≤ 1)] at hle
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    have hlt : ((M + 1 : ℕ) : ℝ) < ((M + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : M + 1 < M + 2)
    have hmul_lt : ((M + 1 : ℕ) : ℝ) * (n : ℝ) * Real.log (n : ℝ) <
        ((M + 2 : ℕ) : ℝ) * (n : ℝ) * Real.log (n : ℝ) :=
      mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right hlt hn_pos) hlog_pos
    exact hmul_lt.trans_le hle
  have hall : ∀ᵐ x ∂volume.restrict (Ico (0 : ℝ) 1), ∀ M : ℕ,
      Irrational x ∧ ∃ᶠ n : ℕ in atTop, ((M + 1 : ℕ) : ℝ) * (n : ℝ) * Real.log (n : ℝ) <
        (cfDigit x n : ℝ) :=
    ae_all_iff.mpr h_for
  refine hall.mono fun x hx ↦ ⟨(hx 0).1, fun C ↦ ?_⟩
  obtain ⟨M, hM⟩ := exists_nat_ge C
  refine ((hx M).2.and_eventually (eventually_ge_atTop 2)).mono fun n ⟨hlt, hn2⟩ ↦ ?_
  have hn_nn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  have hC_le : C ≤ ((M + 1 : ℕ) : ℝ) := hM.trans (by exact_mod_cast Nat.le_succ M)
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC_le hn_nn) hlog_nn).trans_lt hlt

/-- **Divergence of partial-quotient arithmetic means (`cfDigit` form)**: for Lebesgue-almost
every `x ∈ [0, 1)`, `(∑ j ∈ Finset.range n, (cfDigit x (j + 1) : ℝ)) / n → +∞`. -/
theorem ae_tendsto_arithMean_cfDigit_atTop :
    ∀ᵐ x ∂volume.restrict (Ico (0 : ℝ) 1), Tendsto
      (fun n : ℕ ↦ (∑ j ∈ Finset.range n, (cfDigit x (j + 1) : ℝ)) / (n : ℝ)) atTop atTop := by
  have h_trunc : ∀ M : ℕ, ∀ᵐ x ∂gaussMeasure,
      ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
        (∑ k ∈ Finset.Icc 1 M, (k : ℝ) * gaussKuzminProb k) - 1 ≤
          (∑ j ∈ Finset.range n, (cfDigit x (j + 1) : ℝ)) / (n : ℝ) := by
    intro M
    let f : ℝ → ℝ := fun y ↦ min (M : ℝ) ((gaussDigit y).toNat : ℝ)
    have hf_meas : Measurable f :=
      measurable_const.inf
        ((Measurable.of_discrete (f := fun z : ℤ ↦ (z.toNat : ℝ))).comp measurable_gaussDigit)
    have hf_int : Integrable f gaussMeasure := by
      refine Integrable.of_bound hf_meas.aestronglyMeasurable (M : ℝ) ?_
      refine ae_of_all _ fun y ↦ ?_
      rw [Real.norm_of_nonneg (le_min (Nat.cast_nonneg M) (Nat.cast_nonneg _))]
      exact min_le_left _ _
    have hbirk := ergodic_gaussMap.ae_tendsto_birkhoffAverage_integral hf_int
    let C : ℕ → Set ℝ := fun k ↦ Icc (0 : ℝ) 1 ∩ {y : ℝ | gaussDigit y = (k : ℤ)}
    have hC_meas : ∀ k : ℕ, MeasurableSet (C k) := fun k ↦
      measurableSet_Icc.inter (measurable_gaussDigit (measurableSet_singleton (k : ℤ)))
    have hC_disj : Pairwise (Disjoint on C) := fun i j hij ↦ by
      rw [Function.onFun, Set.disjoint_left]
      intro y hyi hyj
      exact hij (Int.ofNat.inj (hyi.2.symm.trans hyj.2))
    have h_int_ge : ∑ k ∈ Finset.Icc 1 M, (k : ℝ) * gaussKuzminProb k ≤
        ∫ y : ℝ, f y ∂gaussMeasure := by
      have h1 : ∑ k ∈ Finset.Icc 1 M, (k : ℝ) * gaussKuzminProb k =
          ∑ k ∈ Finset.Icc 1 M, ∫ _ in C k, (k : ℝ) ∂gaussMeasure := by
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
        have h0 := gaussMeasure_real_gaussDigit_iterate_eq 0 hk1
        simp only [Function.iterate_zero, id_eq] at h0
        have hset : C k = {y : ℝ | y ∈ Icc 0 1 ∧ gaussDigit y = (k : ℤ)} := rfl
        rw [← gaussKuzminProb_of_pos hk1] at h0
        rw [setIntegral_const, smul_eq_mul, hset, h0, mul_comm]
      have h2 : ∑ k ∈ Finset.Icc 1 M, ∫ _ in C k, (k : ℝ) ∂gaussMeasure ≤
          ∑ k ∈ Finset.Icc 1 M, ∫ y in C k, f y ∂gaussMeasure := by
        refine Finset.sum_le_sum fun k hk ↦ ?_
        have hkM : k ≤ M := (Finset.mem_Icc.mp hk).2
        refine setIntegral_mono_on (integrableOn_const (measure_ne_top _ _))
          hf_int.integrableOn (hC_meas k) fun y hy ↦ ?_
        dsimp only [f]; rw [hy.2, Int.toNat_natCast]
        exact le_min (by exact_mod_cast hkM) le_rfl
      have h3 : ∑ k ∈ Finset.Icc 1 M, ∫ y in C k, f y ∂gaussMeasure =
          ∫ y in ⋃ k ∈ Finset.Icc 1 M, C k, f y ∂gaussMeasure := by
        symm
        exact integral_biUnion_finset (Finset.Icc 1 M) (fun k _ ↦ hC_meas k)
          (fun i _ j _ hij ↦ hC_disj hij) (fun k _ ↦ hf_int.integrableOn)
      have h4 : ∫ y in ⋃ k ∈ Finset.Icc 1 M, C k, f y ∂gaussMeasure ≤
          ∫ y : ℝ, f y ∂gaussMeasure :=
        setIntegral_le_integral hf_int (ae_of_all _ fun y ↦
          le_min (Nat.cast_nonneg M) (Nat.cast_nonneg _))
      linarith
    filter_upwards [hbirk] with x hx
    have h_ev := hx.eventually (lt_mem_nhds (by linarith :
      (∑ k ∈ Finset.Icc 1 M, (k : ℝ) * gaussKuzminProb k) - 1 <
        ∫ y : ℝ, f y ∂gaussMeasure))
    obtain ⟨N, hN⟩ := eventually_atTop.mp h_ev
    refine ⟨N, fun n hn ↦ ?_⟩
    have h_le : birkhoffAverage ℝ gaussMap f n x ≤
        (∑ j ∈ Finset.range n, (cfDigit x (j + 1) : ℝ)) / (n : ℝ) := by
      rw [birkhoffAverage, birkhoffSum, smul_eq_mul, inv_mul_eq_div]
      refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun j _ ↦ ?_) (Nat.cast_nonneg n)
      dsimp only [f]; rw [cfDigit_succ]; exact min_le_right _ _
    have hb_ge : (∑ k ∈ Finset.Icc 1 M, (k : ℝ) * gaussKuzminProb k) - 1 ≤
        birkhoffAverage ℝ gaussMap f n x := (hN n hn).le
    exact hb_ge.trans h_le
  have h_sum_div : Tendsto
      (fun M : ℕ ↦ ∑ k ∈ Finset.Icc 1 M, (k : ℝ) * gaussKuzminProb k) atTop atTop := by
    have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    have h_low : ∀ M : ℕ,
        (1 / (4 * Real.log 2)) * ∑ k ∈ Finset.range M, (1 : ℝ) / ((k : ℝ) + 1) ≤
          ∑ k ∈ Finset.Icc 1 M, (k : ℝ) * gaussKuzminProb k := fun M ↦ by
      have hshift : ∑ k ∈ Finset.range M, (1 : ℝ) / ((k : ℝ) + 1) =
          ∑ k ∈ Finset.Icc 1 M, (1 : ℝ) / (k : ℝ) := by
        refine Finset.sum_bij (fun k _ ↦ k + 1) (fun k hk ↦ ?_) (fun a _ b _ hab ↦ by omega)
          (fun b hb ↦ ?_) (fun k _ ↦ by push_cast; rfl)
        · rw [Finset.mem_range] at hk; exact Finset.mem_Icc.mpr (by omega)
        · rw [Finset.mem_Icc] at hb; exact ⟨b - 1, Finset.mem_range.mpr (by omega), by omega⟩
      rw [hshift, Finset.mul_sum]
      refine Finset.sum_le_sum fun k hk ↦ ?_
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
      have hle2 : (k : ℝ) + 1 ≤ 2 * (k : ℝ) := by linarith [show (1 : ℝ) ≤ k by exact_mod_cast hk1]
      have hsq : ((k : ℝ) + 1) ^ 2 ≤ 4 * (k : ℝ) ^ 2 := by nlinarith
      calc (1 / (4 * Real.log 2)) * (1 / (k : ℝ))
          = (k : ℝ) * (1 / (4 * (k : ℝ) ^ 2 * Real.log 2)) := by
            field_simp [hkpos.ne', hlog2.ne']
        _ ≤ (k : ℝ) * (1 / (((k : ℝ) + 1) ^ 2 * Real.log 2)) := by
            refine mul_le_mul_of_nonneg_left ?_ hkpos.le
            exact one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_right hsq hlog2.le)
        _ ≤ (k : ℝ) * gaussKuzminProb k :=
            mul_le_mul_of_nonneg_left (gaussKuzminProb_ge_div hk1) hkpos.le
    exact tendsto_atTop_mono h_low
      (Real.tendsto_sum_range_one_div_nat_succ_atTop.const_mul_atTop (by positivity))
  have hae_all : ∀ᵐ x ∂gaussMeasure, ∀ M : ℕ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      (∑ k ∈ Finset.Icc 1 M, (k : ℝ) * gaussKuzminProb k) - 1 ≤
        (∑ j ∈ Finset.range n, (cfDigit x (j + 1) : ℝ)) / (n : ℝ) :=
    ae_all_iff.mpr h_trunc
  have hae_gauss : ∀ᵐ x ∂gaussMeasure, Tendsto
      (fun n : ℕ ↦ (∑ j ∈ Finset.range n, (cfDigit x (j + 1) : ℝ)) / (n : ℝ)) atTop atTop := by
    refine hae_all.mono fun x hx ↦ ?_
    rw [tendsto_atTop]
    intro B
    obtain ⟨M, hM⟩ := (tendsto_atTop.mp h_sum_div (B + 1)).exists
    obtain ⟨N, hN⟩ := hx M
    refine eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩
    have hM' : B ≤ (∑ k ∈ Finset.Icc 1 M, (k : ℝ) * gaussKuzminProb k) - 1 := by linarith
    exact hM'.trans (hN n hn)
  exact ae_restrict_Ico_of_ae_gauss hae_gauss

/-- **Divergence of partial-quotient arithmetic means (`Real.partialQuotient` form)**: for
Lebesgue-almost every `x ∈ [0, 1)`, `(∑ j ∈ Finset.range n, (x.partialQuotient j : ℝ)) / n → +∞`. -/
theorem ae_tendsto_arithMean_partialQuotient_atTop :
    ∀ᵐ x ∂volume.restrict (Ico (0 : ℝ) 1), Tendsto
      (fun n : ℕ ↦ (∑ j ∈ Finset.range n, (x.partialQuotient j : ℝ)) / (n : ℝ)) atTop atTop := by
  have hirr : ∀ᵐ x ∂volume.restrict (Ico (0 : ℝ) 1), Irrational x ∧ x ∈ Ico (0 : ℝ) 1 :=
    (ae_restrict_Ico_of_ae_gauss ae_irrational_gaussMeasure).and
      (ae_restrict_mem measurableSet_Ico)
  filter_upwards [ae_tendsto_arithMean_cfDigit_atTop, hirr] with x hx ⟨hxirr, hx01⟩
  refine hx.congr fun n ↦ ?_
  congr 1
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [partialQuotient_eq_cfDigit_of_mem_Ico hx01 hxirr j]

/-- **Pointwise Khinchin–Lévy theorem**: for Lebesgue-almost every `x ∈ [0, 1)`,
`Real.log (Dynamics.convDen x n) / n → π² / (12 * Real.log 2)`. -/
theorem ae_tendsto_log_convDen_div :
    ∀ᵐ x ∂volume.restrict (Ico (0 : ℝ) 1), Tendsto
      (fun n : ℕ ↦ Real.log (Dynamics.convDen x n : ℝ) / (n : ℝ))
      atTop (𝓝 (Real.pi ^ 2 / (12 * Real.log 2))) := by
  have hbirk := ergodic_gaussMap.ae_tendsto_birkhoffAverage_integral integrable_neg_log_gaussMeasure
  rw [integral_neg_log_gaussMeasure] at hbirk
  have hae : ∀ᵐ x ∂gaussMeasure, Tendsto
      (fun n : ℕ ↦ Real.log (Dynamics.convDen x n : ℝ) / (n : ℝ))
      atTop (𝓝 (Real.pi ^ 2 / (12 * Real.log 2))) := by
    filter_upwards [hbirk, ae_mem_Ico_gaussMeasure, ae_irrational_gaussMeasure] with x hx hx01 hirr
    have hdiff : Tendsto (fun n : ℕ ↦
        Real.log (Dynamics.convDen x n : ℝ) / (n : ℝ) -
          birkhoffAverage ℝ gaussMap (fun y : ℝ ↦ -Real.log y) n x) atTop (𝓝 0) := by
      refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
        (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop :
          Tendsto (fun n : ℕ ↦ Real.log 2 / (n : ℝ)) atTop (𝓝 0))
      rw [Real.norm_eq_abs, birkhoffAverage, birkhoffSum, smul_eq_mul, inv_mul_eq_div, ← sub_div,
        abs_div, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)]
      exact div_le_div_of_nonneg_right (abs_log_convDen_sub_sum_neg_log_le hx01 hirr n)
        (Nat.cast_nonneg n)
    simpa only [zero_add, sub_add_cancel] using hdiff.add hx
  exact ae_restrict_Ico_of_ae_gauss hae

/-- **Pointwise Khinchin–Lévy theorem (`Real.convergent` form)**: for Lebesgue-almost every
`x ∈ [0, 1)`, `Real.log ((x.convergent n).den : ℝ) / n → π² / (12 * Real.log 2)`. -/
theorem ae_tendsto_log_den_convergent_div :
    ∀ᵐ x ∂volume.restrict (Ico (0 : ℝ) 1), Tendsto
      (fun n : ℕ ↦ Real.log ((x.convergent n).den : ℝ) / (n : ℝ))
      atTop (𝓝 (Real.pi ^ 2 / (12 * Real.log 2))) := by
  have hirr : ∀ᵐ x ∂volume.restrict (Ico (0 : ℝ) 1), Irrational x :=
    ae_restrict_Ico_of_ae_gauss ae_irrational_gaussMeasure
  filter_upwards [ae_tendsto_log_convDen_div, hirr] with x hx hxirr
  refine hx.congr fun n ↦ ?_
  rw [Dynamics.den_convergent_eq_convDen hxirr n]

private lemma ae_frequently_partialQuotient_gt_mul_log_den :
    ∀ᵐ x ∂volume.restrict (Ico (0 : ℝ) 1), Irrational x ∧ ∀ K : ℝ, ∃ᶠ n : ℕ in atTop,
      2 ≤ (x.convergent n).den ∧
        K * Real.log ((x.convergent n).den : ℝ) < (x.partialQuotient n : ℝ) := by
  have hirr : ∀ᵐ x ∂volume.restrict (Ico (0 : ℝ) 1), Irrational x ∧ x ∈ Ico (0 : ℝ) 1 :=
    (ae_restrict_Ico_of_ae_gauss ae_irrational_gaussMeasure).and
      (ae_restrict_mem measurableSet_Ico)
  filter_upwards [ae_tendsto_log_den_convergent_div, ae_frequently_cfDigit_gt_mul_log, hirr]
    with x hxlog ⟨_, hxfreq⟩ ⟨hxirr, hx01⟩
  refine ⟨hxirr, fun K ↦ ?_⟩
  set c₀ : ℝ := Real.pi ^ 2 / (12 * Real.log 2)
  have hc₀ : 0 < c₀ := by positivity
  have hev_log : ∀ᶠ n : ℕ in atTop, Real.log ((x.convergent n).den : ℝ) / (n : ℝ) < 2 * c₀ :=
    hxlog.eventually (gt_mem_nhds (by linarith))
  have hev_den : ∀ᶠ n : ℕ in atTop, (2 : ℕ) ≤ (x.convergent n).den :=
    (Real.tendsto_den_convergent hxirr).eventually_ge_atTop 2
  obtain ⟨C, hC⟩ := exists_nat_gt (2 * c₀ * max K 1)
  have hfreq_succ := hxfreq (C : ℝ)
  have hfreq_n : ∃ᶠ n : ℕ in atTop,
      (C : ℝ) * ((n + 1 : ℕ) : ℝ) * Real.log ((n + 1 : ℕ) : ℝ) < (cfDigit x (n + 1) : ℝ) := by
    rw [frequently_atTop] at hfreq_succ ⊢
    intro N
    obtain ⟨m, hmN, hm⟩ := hfreq_succ (N + 1)
    have hm_ne0 : m ≠ 0 := Nat.ne_of_gt (lt_of_lt_of_le (Nat.succ_pos N) hmN)
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hm_ne0
    exact ⟨n, Nat.le_of_succ_le_succ hmN, hm⟩
  have hcomb := hfreq_n.and_eventually ((eventually_ge_atTop 3).and (hev_log.and hev_den))
  refine hcomb.mono fun n ⟨hdig, hn3, hlog_ub, hden2⟩ ↦ ⟨hden2, ?_⟩
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hlog_n1 : 1 ≤ Real.log ((n + 1 : ℕ) : ℝ) := by
    have h4 : (4 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 4 ≤ n + 1)
    have hexp : Real.exp 1 ≤ ((n + 1 : ℕ) : ℝ) := Real.exp_one_lt_d9.le.trans (by linarith)
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log ((n + 1 : ℕ) : ℝ) := Real.log_le_log (Real.exp_pos 1) hexp
  have ha_gt : (C : ℝ) * (n : ℝ) < (x.partialQuotient n : ℝ) := by
    rw [partialQuotient_eq_cfDigit_of_mem_Ico hx01 hxirr n]
    have h1 : (C : ℝ) * (n : ℝ) ≤ (C : ℝ) * ((n + 1 : ℕ) : ℝ) := by
      gcongr; exact_mod_cast Nat.le_succ n
    have h2 : (C : ℝ) * ((n + 1 : ℕ) : ℝ) ≤
        (C : ℝ) * ((n + 1 : ℕ) : ℝ) * Real.log ((n + 1 : ℕ) : ℝ) :=
      le_mul_of_one_le_right (by positivity) hlog_n1
    exact (h1.trans h2).trans_lt hdig
  have hlog_n_ub : Real.log ((x.convergent n).den : ℝ) < 2 * c₀ * (n : ℝ) :=
    (div_lt_iff₀ hn_pos).mp hlog_ub
  have hlog_q_nn : 0 ≤ Real.log ((x.convergent n).den : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ (x.convergent n).den))
  calc K * Real.log ((x.convergent n).den : ℝ)
      ≤ max K 1 * Real.log ((x.convergent n).den : ℝ) :=
        mul_le_mul_of_nonneg_right (le_max_left K 1) hlog_q_nn
    _ ≤ max K 1 * (2 * c₀ * (n : ℝ)) :=
        mul_le_mul_of_nonneg_left hlog_n_ub.le (le_trans zero_le_one (le_max_right K 1))
    _ = (2 * c₀ * max K 1) * (n : ℝ) := by ring
    _ < (C : ℝ) * (n : ℝ) := mul_lt_mul_of_pos_right hC hn_pos
    _ < (x.partialQuotient n : ℝ) := ha_gt

/-- **Khinchin's approximation speed (T3)**: for Lebesgue-almost every `x ∈ [0, 1)` and every
`ε > 0`, infinitely many convergents `x.convergent n` satisfy
`|x - x.convergent n| * q_n² * log q_n < ε`. In particular, `|x - A_n / B_n| B_n² log B_n`
does not diverge to `+∞`. -/
theorem ae_frequently_convergent_err_mul_sq_mul_log_lt :
    ∀ᵐ x ∂volume.restrict (Ico (0 : ℝ) 1), ∀ ε > (0 : ℝ), ∃ᶠ n : ℕ in atTop,
      |x - (x.convergent n : ℝ)| * ((x.convergent n).den : ℝ) ^ 2 *
        Real.log ((x.convergent n).den : ℝ) < ε := by
  refine ae_frequently_partialQuotient_gt_mul_log_den.mono fun x ⟨hxirr, hfreq⟩ ε hε ↦ ?_
  refine (hfreq ε⁻¹).mono fun n ⟨hden2, hgt⟩ ↦ ?_
  have hq_pos : (0 : ℝ) < (x.convergent n).den := by exact_mod_cast (x.convergent n).pos
  have hlog_pos : 0 < Real.log ((x.convergent n).den : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < (x.convergent n).den))
  have ha_pos : (0 : ℝ) < x.partialQuotient n := by
    exact_mod_cast hxirr.one_le_partialQuotient n
  have herr := hxirr.abs_sub_convergent_le_one_div_partialQuotient_mul_sq n
  have hprod_le : |x - (x.convergent n : ℝ)| * ((x.convergent n).den : ℝ) ^ 2 *
      Real.log ((x.convergent n).den : ℝ) ≤
      Real.log ((x.convergent n).den : ℝ) / (x.partialQuotient n : ℝ) := by
    calc |x - (x.convergent n : ℝ)| * ((x.convergent n).den : ℝ) ^ 2 *
          Real.log ((x.convergent n).den : ℝ)
        ≤ (1 / ((x.partialQuotient n : ℝ) * ((x.convergent n).den : ℝ) ^ 2)) *
            ((x.convergent n).den : ℝ) ^ 2 * Real.log ((x.convergent n).den : ℝ) := by
          gcongr
      _ = Real.log ((x.convergent n).den : ℝ) / (x.partialQuotient n : ℝ) := by
          field_simp [hq_pos.ne', ha_pos.ne']
  have hlt : Real.log ((x.convergent n).den : ℝ) / (x.partialQuotient n : ℝ) < ε := by
    rw [div_lt_iff₀ ha_pos]
    calc Real.log ((x.convergent n).den : ℝ)
        = ε * (ε⁻¹ * Real.log ((x.convergent n).den : ℝ)) := by field_simp [hε.ne']
      _ < ε * (x.partialQuotient n : ℝ) := mul_lt_mul_of_pos_left hgt hε
  exact hprod_le.trans_lt hlt

/-- **Khinchin's denominator jump criterion**: for Lebesgue-almost every `x ∈ [0, 1)` and every
`M : ℝ`, `M < q_{n+1} / (q_n * log q_n)` holds for infinitely many `n`. -/
theorem ae_frequently_den_convergent_div_gt :
    ∀ᵐ x ∂volume.restrict (Ico (0 : ℝ) 1), ∀ M : ℝ, ∃ᶠ n : ℕ in atTop,
      M < ((x.convergent (n + 1)).den : ℝ) /
        (((x.convergent n).den : ℝ) * Real.log ((x.convergent n).den : ℝ)) := by
  refine ae_frequently_partialQuotient_gt_mul_log_den.mono fun x ⟨hxirr, hfreq⟩ M ↦ ?_
  refine (hfreq M).mono fun n ⟨hden2, hgt⟩ ↦ ?_
  have hq_pos : (0 : ℝ) < (x.convergent n).den := by exact_mod_cast (x.convergent n).pos
  have hlog_pos : 0 < Real.log ((x.convergent n).den : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < (x.convergent n).den))
  have hden_ge : (x.partialQuotient n : ℝ) * ((x.convergent n).den : ℝ) ≤
      ((x.convergent (n + 1)).den : ℝ) := by
    exact_mod_cast hxirr.partialQuotient_mul_den_convergent_le n
  rw [lt_div_iff₀ (mul_pos hq_pos hlog_pos)]
  calc M * (((x.convergent n).den : ℝ) * Real.log ((x.convergent n).den : ℝ))
      = (M * Real.log ((x.convergent n).den : ℝ)) * ((x.convergent n).den : ℝ) := by ring
    _ < (x.partialQuotient n : ℝ) * ((x.convergent n).den : ℝ) :=
        mul_lt_mul_of_pos_right hgt hq_pos
    _ ≤ ((x.convergent (n + 1)).den : ℝ) := hden_ge

/-- **General continued-fraction lower bound for rational approximations**: for any irrational
`α : ℝ`, any integers `p : ℤ` and `q : ℕ` with `1 ≤ q`, if `k : ℕ` satisfies
`(α.convergent k).den ≤ q < (α.convergent (k + 1)).den`, then
`1 / (α.partialQuotient k + 2 : ℝ) ≤ |α - p / q| * q²` and
`log ((α.convergent k).den) / (α.partialQuotient k + 2 : ℝ) ≤ |α - p / q| * q² * log q`. -/
theorem _root_.Irrational.one_div_partialQuotient_add_two_le_abs_sub_mul_sq {α : ℝ}
    (hα : Irrational α) {p : ℤ} {q : ℕ} (hq : 1 ≤ q) {k : ℕ}
    (hk_lo : (α.convergent k).den ≤ q) (hk_hi : q < (α.convergent (k + 1)).den) :
    1 / ((α.partialQuotient k : ℝ) + 2) ≤ |α - (p : ℝ) / (q : ℝ)| * (q : ℝ) ^ 2 ∧
      Real.log ((α.convergent k).den : ℝ) / ((α.partialQuotient k : ℝ) + 2) ≤
        |α - (p : ℝ) / (q : ℝ)| * (q : ℝ) ^ 2 * Real.log (q : ℝ) := by
  have hqk_pos : (0 : ℝ) < (α.convergent k).den := by exact_mod_cast (α.convergent k).pos
  have hq_pos : (0 : ℝ) < q := by exact_mod_cast hq
  have hconv_lt := hα.one_div_partialQuotient_add_two_mul_sq_lt_abs_sub_convergent k
  have hdist_le : |((α.convergent k).den : ℝ) * α - (α.convergent k).num| ≤
      Real.distInt ((q : ℝ) * α) :=
    Real.abs_den_convergent_mul_sub_num_le_distInt (hα.not_of_terminatedAt k) hq hk_hi
  have hdist_p : Real.distInt ((q : ℝ) * α) ≤ |(q : ℝ) * α - (p : ℝ)| :=
    Real.distInt_le_abs_sub_int ((q : ℝ) * α) p
  have h_mul_eq : ∀ (a : ℝ) (ha : 0 < a) (b : ℝ),
      a ^ 2 * |α - b / a| = a * |a * α - b| := fun a ha b ↦ by
    have h1 : a * α - b = a * (α - b / a) := by field_simp [ha.ne']
    rw [h1, abs_mul, abs_of_pos ha, sq]; ring
  have h1 : 1 / ((α.partialQuotient k : ℝ) + 2) ≤ |α - (p : ℝ) / (q : ℝ)| * (q : ℝ) ^ 2 := by
    calc 1 / ((α.partialQuotient k : ℝ) + 2)
        = ((α.convergent k).den : ℝ) ^ 2 *
            (1 / ((α.partialQuotient k + 2 : ℝ) * ((α.convergent k).den : ℝ) ^ 2)) := by
          field_simp [hqk_pos.ne']
      _ ≤ ((α.convergent k).den : ℝ) ^ 2 * |α - (α.convergent k : ℝ)| :=
          mul_le_mul_of_nonneg_left hconv_lt.le (by positivity)
      _ = ((α.convergent k).den : ℝ) *
            |((α.convergent k).den : ℝ) * α - (α.convergent k).num| := by
          rw [Rat.cast_def, h_mul_eq _ hqk_pos _]
      _ ≤ (q : ℝ) * |(q : ℝ) * α - (p : ℝ)| :=
          mul_le_mul (by exact_mod_cast hk_lo) (hdist_le.trans hdist_p) (abs_nonneg _) hq_pos.le
      _ = |α - (p : ℝ) / (q : ℝ)| * (q : ℝ) ^ 2 := by
          rw [← h_mul_eq _ hq_pos _, mul_comm]
  refine ⟨h1, ?_⟩
  have hlog_le : Real.log ((α.convergent k).den : ℝ) ≤ Real.log (q : ℝ) :=
    Real.log_le_log hqk_pos (by exact_mod_cast hk_lo)
  have hlog_nn : 0 ≤ Real.log ((α.convergent k).den : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (α.convergent k).pos)
  calc Real.log ((α.convergent k).den : ℝ) / ((α.partialQuotient k : ℝ) + 2)
      = (1 / ((α.partialQuotient k : ℝ) + 2)) * Real.log ((α.convergent k).den : ℝ) := by ring
    _ ≤ (|α - (p : ℝ) / (q : ℝ)| * (q : ℝ) ^ 2) * Real.log (q : ℝ) :=
        mul_le_mul h1 hlog_le hlog_nn (by positivity)

/-- Khinchin's constant satisfies `2 < khinchinConstant`. -/
theorem khinchinConstant_gt_two : 2 < khinchinConstant := by
  rw [khinchinConstant_def, ← Real.log_lt_iff_lt_exp (by norm_num)]
  have hsum_le : ∑ k ∈ Finset.range 64, gaussKuzminProb k * Real.log k ≤
      khinchinLogConstant :=
    summable_gaussKuzminProb_mul_log.sum_le_tsum (Finset.range 64) fun k _ ↦ by
      rcases k with _ | k'
      · simp
      · exact mul_nonneg (gaussKuzminProb_nonneg _)
          (Real.log_nonneg (by exact_mod_cast Nat.succ_pos k'))
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hs1 : Finset.range 64 = {0, 1, 2, 3} ∪ Finset.Icc 4 7 ∪ Finset.Icc 8 63 := by
    ext k; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_insert,
      Finset.mem_singleton, Finset.mem_Icc]; omega
  have hd1 : Disjoint ({0, 1, 2, 3} : Finset ℕ) (Finset.Icc 4 7) := by
    rw [Finset.disjoint_left]; intro a ha hb
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    rw [Finset.mem_Icc] at hb; omega
  have hd2 : Disjoint ({0, 1, 2, 3} ∪ Finset.Icc 4 7 : Finset ℕ) (Finset.Icc 8 63) := by
    rw [Finset.disjoint_left]; intro a ha hb
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_Icc] at ha
    rw [Finset.mem_Icc] at hb; omega
  rw [hs1, Finset.sum_union hd2, Finset.sum_union hd1] at hsum_le
  have h_head : (gaussKuzminProb 2 + gaussKuzminProb 3) * Real.log 2 ≤
      ∑ k ∈ ({0, 1, 2, 3} : Finset ℕ), gaussKuzminProb k * Real.log k := by
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_pair (by decide), gaussKuzminProb_zero, zero_mul, zero_add,
      Nat.cast_one, Real.log_one, mul_zero, zero_add]
    norm_num
    have h3 : Real.log 2 ≤ Real.log 3 := Real.log_le_log two_pos (by norm_num)
    have hp3 : 0 ≤ gaussKuzminProb 3 := gaussKuzminProb_nonneg 3
    calc (gaussKuzminProb 2 + gaussKuzminProb 3) * Real.log 2
        = gaussKuzminProb 2 * Real.log 2 + gaussKuzminProb 3 * Real.log 2 := by ring
      _ ≤ gaussKuzminProb 2 * Real.log 2 + gaussKuzminProb 3 * Real.log 3 := by gcongr
  have h_mid : (2 * Real.log 2) * ∑ k ∈ Finset.Icc 4 7, gaussKuzminProb k ≤
      ∑ k ∈ Finset.Icc 4 7, gaussKuzminProb k * Real.log k := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k hk ↦ ?_
    have hk4 : 4 ≤ k := (Finset.mem_Icc.mp hk).1
    have hlog4 : 2 * Real.log 2 ≤ Real.log k := by
      have h4k : (2 : ℝ) ^ 2 ≤ k := by exact_mod_cast (by omega : 4 ≤ k)
      calc 2 * Real.log 2 = Real.log ((2 : ℝ) ^ 2) := by rw [Real.log_pow]; norm_num
        _ ≤ Real.log (k : ℝ) := Real.log_le_log (by norm_num) h4k
    exact mul_le_mul_of_nonneg_right hlog4 (gaussKuzminProb_nonneg k) |>.trans_eq (mul_comm _ _)
  have h_tail : (3 * Real.log 2) * ∑ k ∈ Finset.Icc 8 63, gaussKuzminProb k ≤
      ∑ k ∈ Finset.Icc 8 63, gaussKuzminProb k * Real.log k := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k hk ↦ ?_
    have hk8 : 8 ≤ k := (Finset.mem_Icc.mp hk).1
    have hlog8 : 3 * Real.log 2 ≤ Real.log k := by
      have h8k : (2 : ℝ) ^ 3 ≤ k := by exact_mod_cast (by omega : 8 ≤ k)
      calc 3 * Real.log 2 = Real.log ((2 : ℝ) ^ 3) := by rw [Real.log_pow]; norm_num
        _ ≤ Real.log (k : ℝ) := Real.log_le_log (by norm_num) h8k
    exact mul_le_mul_of_nonneg_right hlog8 (gaussKuzminProb_nonneg k) |>.trans_eq (mul_comm _ _)
  have hp2 : gaussKuzminProb 2 * Real.log 2 = Real.log (9 / 8 : ℝ) := by
    rw [gaussKuzminProb_of_pos (by omega), div_mul_cancel₀ _ hlog2.ne']; norm_num
  have hp3 : gaussKuzminProb 3 * Real.log 2 = Real.log (16 / 15 : ℝ) := by
    rw [gaussKuzminProb_of_pos (by omega), div_mul_cancel₀ _ hlog2.ne']; norm_num
  have hsum47 : (∑ k ∈ Finset.Icc 4 7, gaussKuzminProb k) * Real.log 2 = Real.log (10 / 9 : ℝ) := by
    have hs : Finset.Icc 1 7 = Finset.Icc 1 3 ∪ Finset.Icc 4 7 := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    have hd : Disjoint (Finset.Icc 1 3) (Finset.Icc 4 7) := by
      rw [Finset.disjoint_left]; intro a ha hb; rw [Finset.mem_Icc] at ha hb; omega
    have h17 := sum_Icc_gaussKuzminProb 7
    have h13 := sum_Icc_gaussKuzminProb 3
    rw [hs, Finset.sum_union hd] at h17
    norm_num at h17 h13
    have hsub : ∑ k ∈ Finset.Icc 4 7, gaussKuzminProb k =
        (Real.log (5 / 4 : ℝ) - Real.log (9 / 8 : ℝ)) / Real.log 2 := by
      have : ∑ x ∈ Finset.Icc 4 7, gaussKuzminProb x =
          1 - Real.log (9 / 8 : ℝ) / Real.log 2 - (1 - Real.log (5 / 4 : ℝ) / Real.log 2) := by
        linarith
      rw [this]; ring
    rw [hsub, div_mul_cancel₀ _ hlog2.ne', ← Real.log_div (by norm_num) (by norm_num)]; norm_num
  have hsum863 : (∑ k ∈ Finset.Icc 8 63, gaussKuzminProb k) * Real.log 2 =
      Real.log (72 / 65 : ℝ) := by
    have hs : Finset.Icc 1 63 = Finset.Icc 1 7 ∪ Finset.Icc 8 63 := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    have hd : Disjoint (Finset.Icc 1 7) (Finset.Icc 8 63) := by
      rw [Finset.disjoint_left]; intro a ha hb; rw [Finset.mem_Icc] at ha hb; omega
    have h163 := sum_Icc_gaussKuzminProb 63
    have h17 := sum_Icc_gaussKuzminProb 7
    rw [hs, Finset.sum_union hd] at h163
    norm_num at h163 h17
    have hsub : ∑ k ∈ Finset.Icc 8 63, gaussKuzminProb k =
        (Real.log (9 / 8 : ℝ) - Real.log (65 / 64 : ℝ)) / Real.log 2 := by
      have : ∑ x ∈ Finset.Icc 8 63, gaussKuzminProb x =
          1 - Real.log (65 / 64 : ℝ) / Real.log 2 - (1 - Real.log (9 / 8 : ℝ) / Real.log 2) := by
        linarith
      rw [this]; ring
    rw [hsub, div_mul_cancel₀ _ hlog2.ne', ← Real.log_div (by norm_num) (by norm_num)]; norm_num
  have hprod : Real.log 2 <
      Real.log (9 / 8 : ℝ) + Real.log (16 / 15 : ℝ) +
        2 * Real.log (10 / 9 : ℝ) + 3 * Real.log (72 / 65 : ℝ) := by
    rw [show (2 : ℝ) * Real.log (10 / 9 : ℝ) = Real.log ((10 / 9 : ℝ) ^ (2 : ℕ)) by
          rw [Real.log_pow]; norm_num,
      show (3 : ℝ) * Real.log (72 / 65 : ℝ) = Real.log ((72 / 65 : ℝ) ^ (3 : ℕ)) by
          rw [Real.log_pow]; norm_num,
      ← Real.log_mul (by norm_num) (by norm_num),
      ← Real.log_mul (by positivity) (by positivity),
      ← Real.log_mul (by positivity) (by positivity)]
    exact Real.log_lt_log two_pos (by norm_num)
  nlinarith

private lemma cfDigit_sqrtTwo_sub_one (j : ℕ) : cfDigit (√2 - 1) (j + 1) = 2 := by
  have hlo : (1.41 : ℝ) < √2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hhi : √2 < (1.42 : ℝ) := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hinv : (√2 - 1)⁻¹ = √2 + 1 := by
    have hne : √2 - 1 ≠ 0 := by linarith
    field_simp [hne]; nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hfl2 : ⌊√2 + 1⌋ = 2 := by
    rw [Int.floor_eq_iff]; constructor <;> norm_num <;> linarith
  have hrec : ∀ m : ℕ, gaussMap^[m] (√2 - 1) = √2 - 1 := by
    intro m; induction m with
    | zero => rfl
    | succ m ih =>
      rw [Function.iterate_succ_apply', ih, gaussMap_eq_fract_inv, hinv, Int.fract, hfl2]
      push_cast; ring
  rw [cfDigit_succ, hrec j, gaussDigit_eq_floor_inv, hinv, hfl2]
  rfl

/-- **Non-vacuity and separation witness**: there exists `x ∈ [0, 1)` satisfying Khinchin's
Law, Khinchin's geometric-mean limit, arithmetic-mean divergence, and Khinchin's approximation
speed, while `y = √2 - 1 ∈ [0, 1)` violates all four. -/
theorem exists_khinchin_and_not_khinchin_witness :
    (∃ x ∈ Ico (0 : ℝ) 1,
      (∀ k : ℕ, 1 ≤ k → Tendsto
        (fun n ↦ ((Finset.range n).filter (fun j ↦ cfDigit x (j + 1) = k)).card / (n : ℝ))
        atTop (𝓝 (gaussKuzminProb k))) ∧
      Tendsto (fun n : ℕ ↦ (∏ j ∈ Finset.range n, (cfDigit x (j + 1) : ℝ)) ^ ((n : ℝ)⁻¹))
        atTop (𝓝 khinchinConstant) ∧
      Tendsto (fun n : ℕ ↦ (∑ j ∈ Finset.range n, (cfDigit x (j + 1) : ℝ)) / (n : ℝ))
        atTop atTop ∧
      (∀ ε > (0 : ℝ), ∃ᶠ n : ℕ in atTop,
        |x - (x.convergent n : ℝ)| * ((x.convergent n).den : ℝ) ^ 2 *
          Real.log ((x.convergent n).den : ℝ) < ε)) ∧
    (∃ y ∈ Ico (0 : ℝ) 1,
      ¬ Tendsto
        (fun n ↦ ((Finset.range n).filter (fun j ↦ cfDigit y (j + 1) = 1)).card / (n : ℝ))
        atTop (𝓝 (gaussKuzminProb 1)) ∧
      ¬ Tendsto (fun n : ℕ ↦ (∏ j ∈ Finset.range n, (cfDigit y (j + 1) : ℝ)) ^ ((n : ℝ)⁻¹))
        atTop (𝓝 khinchinConstant) ∧
      ¬ Tendsto (fun n : ℕ ↦ (∑ j ∈ Finset.range n, (cfDigit y (j + 1) : ℝ)) / (n : ℝ))
        atTop atTop) := by
  constructor
  · have hcomb : ∀ᵐ x ∂volume.restrict (Ico (0 : ℝ) 1), x ∈ Ico (0 : ℝ) 1 ∧
        (∀ k : ℕ, 1 ≤ k → Tendsto
          (fun n ↦ ((Finset.range n).filter (fun j ↦ cfDigit x (j + 1) = k)).card / (n : ℝ))
          atTop (𝓝 (gaussKuzminProb k))) ∧
        Tendsto (fun n : ℕ ↦ (∏ j ∈ Finset.range n, (cfDigit x (j + 1) : ℝ)) ^ ((n : ℝ)⁻¹))
          atTop (𝓝 khinchinConstant) ∧
        Tendsto (fun n : ℕ ↦ (∑ j ∈ Finset.range n, (cfDigit x (j + 1) : ℝ)) / (n : ℝ))
          atTop atTop ∧
        (∀ ε > (0 : ℝ), ∃ᶠ n : ℕ in atTop,
          |x - (x.convergent n : ℝ)| * ((x.convergent n).den : ℝ) ^ 2 *
            Real.log ((x.convergent n).den : ℝ) < ε) :=
      (ae_restrict_mem measurableSet_Ico).and
        (ae_tendsto_freq_cfDigit.and
          (ae_tendsto_geomMean_cfDigit.and
            (ae_tendsto_arithMean_cfDigit_atTop.and
              ae_frequently_convergent_err_mul_sq_mul_log_lt)))
    have hne : (volume.restrict (Ico (0 : ℝ) 1)) ≠ 0 := fun h0 ↦ by
      have h1 := congrArg (· (Ico (0 : ℝ) 1)) h0
      rw [Measure.restrict_apply_self, Real.volume_Ico, sub_zero, ENNReal.ofReal_one] at h1
      simp at h1
    have : NeZero (volume.restrict (Ico (0 : ℝ) 1)) := ⟨hne⟩
    exact hcomb.exists
  · have hlo : (1.41 : ℝ) < √2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
    have hhi : √2 < (1.42 : ℝ) := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    refine ⟨√2 - 1, ⟨by linarith, by linarith⟩, ?_, ?_, ?_⟩
    · have hzero : (fun n ↦ ((Finset.range n).filter
          (fun j ↦ cfDigit (√2 - 1) (j + 1) = 1)).card / (n : ℝ)) = fun _ ↦ 0 := by
        ext n
        have hemp : (Finset.range n).filter (fun j ↦ cfDigit (√2 - 1) (j + 1) = 1) = ∅ := by
          rw [Finset.filter_eq_empty_iff]; intro j _
          rw [cfDigit_sqrtTwo_sub_one j]; decide
        rw [hemp, Finset.card_empty, Nat.cast_zero, zero_div]
      rw [hzero]
      exact fun ht ↦ (gaussKuzminProb_pos le_rfl).ne' (tendsto_nhds_unique ht tendsto_const_nhds)
    · have hgm : ∀ᶠ n : ℕ in atTop,
          (∏ j ∈ Finset.range n, (cfDigit (√2 - 1) (j + 1) : ℝ)) ^ ((n : ℝ)⁻¹) = 2 := by
        filter_upwards [eventually_ge_atTop 1] with n hn
        simp_rw [cfDigit_sqrtTwo_sub_one, Nat.cast_ofNat, Finset.prod_const, Finset.card_range]
        rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two,
          mul_inv_cancel₀ (Nat.cast_pos.mpr hn).ne', Real.rpow_one]
      exact fun ht ↦ khinchinConstant_gt_two.ne'
        (tendsto_nhds_unique ht
          ((tendsto_const_nhds (x := (2 : ℝ))).congr' (hgm.mono fun _ h ↦ h.symm)))
    · have hbdd : ∀ n : ℕ,
          (∑ j ∈ Finset.range n, (cfDigit (√2 - 1) (j + 1) : ℝ)) / (n : ℝ) ≤ 2 := fun n ↦ by
        simp_rw [cfDigit_sqrtTwo_sub_one, Nat.cast_ofNat, Finset.sum_const, Finset.card_range,
          nsmul_eq_mul]
        rcases Nat.eq_zero_or_pos n with rfl | hn
        · norm_num
        · rw [div_le_iff₀ (Nat.cast_pos.mpr hn)]; ring_nf; rfl
      intro ht; obtain ⟨n, hn⟩ := (tendsto_atTop.mp ht 3).exists; linarith [hbdd n]

end ApproximationSpeed
end GenContFract

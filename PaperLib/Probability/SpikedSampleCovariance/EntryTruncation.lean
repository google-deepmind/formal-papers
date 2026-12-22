module

public import PaperLib.Probability.SpikedSampleCovariance.OperatorNormBounds

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Log
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Probability.Independence.Integration
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Entrywise Truncation, Standardization, and Operator-Norm Transfer

This module carries out the Bai–Yin / Baik–Silverstein entrywise truncation and standardization
reduction for nested slices `nestedMatrixSlice X (p k) (n k)` of a standardized finite-fourth-moment
i.i.d. array `X : Ω → ℕ × ℕ → ℝ` along a Marchenko–Pastur schedule `p k / n k → c > 0` with strictly
increasing sample sizes `StrictMono n`.

## Main definitions and results

* `truncLevel n := (n : ℝ) ^ (11 / 40 : ℝ)`, `truncEntry`, `truncMean`, `truncVar`, `truncStd`,
  `stdTruncEntry`, `stdTruncMatrix`: entrywise truncation at `n ^ (11 / 40)` followed by exact
  re-centering and re-standardization to mean `0` and variance `1`.
* `abs_truncMean_le`, `one_sub_truncVar_le`, `tendsto_truncStd_one`,
  `isStandardizedFourthMomentMatrix_stdTruncMatrix`: moment estimates and standardization properties
  of `stdTruncMatrix`.
* `eventually_measure_l2_opNorm_stdTruncMatrix_gt_le`,
  `ae_eventually_l2_opNorm_stdTruncMatrix_le`: arbitrary polynomial tail decay and a.s. eventual
  boundedness of `(√(n k))⁻¹ • stdTruncMatrix X P (p k) (n k)`.
* `ae_eventually_abs_entry_le_mul_sqrt`: dyadic Borel–Cantelli bound showing
  `max_{i < p k, j < n k} |X ω (i, j)| / √(n k) → 0` a.s. without requiring monotonicity of `p`.
* `ae_eventually_row_col_sparse_tail`: row and column sparsity (at most `29` entries exceeding
  `truncLevel (n k)` per row and column eventually a.s.).
* `ae_tendsto_l2_opNorm_nestedMatrixSlice_sub_stdTruncMatrix`: almost-sure operator-norm convergence
  `‖(√(n k))⁻¹ • (nestedMatrixSlice X (p k) (n k) ω - stdTruncMatrix X P (p k) (n k) ω)‖ → 0`.
-/

public section

open Filter MeasureTheory Set Topology
open scoped BigOperators ENNReal Matrix MatrixOrder Matrix.Norms.L2Operator

namespace ProbabilityTheory

section EntryTruncationDefs

/-- Polynomial truncation threshold `n ^ (11 / 40)` used to balance row/column tail sparsity,
high-moment operator-norm tails, and local resolvent bootstrap exponents. -/
@[expose] noncomputable def truncLevel (n : ℕ) : ℝ :=
  (n : ℝ) ^ ((11 : ℝ) / 40)

/-- Unfolding lemma for `truncLevel`. -/
@[simp] theorem truncLevel_def (n : ℕ) : truncLevel n = (n : ℝ) ^ ((11 : ℝ) / 40) := rfl

theorem truncLevel_pos {n : ℕ} (hn : 0 < n) : 0 < truncLevel n :=
  Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) _

theorem truncLevel_ge_one {n : ℕ} (hn : 0 < n) : 1 ≤ truncLevel n :=
  Real.one_le_rpow (by exact_mod_cast hn) (by norm_num)

theorem tendsto_truncLevel_atTop {n : ℕ → ℕ} (hn : Tendsto n atTop atTop) :
    Tendsto (fun k ↦ truncLevel (n k)) atTop atTop :=
  (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 11 / 40)).comp
    (tendsto_natCast_atTop_atTop.comp hn)

/-- Hard truncation of a real scalar at level `L`. -/
noncomputable def truncEntry (L x : ℝ) : ℝ :=
  if |x| ≤ L then x else 0

/-- Unfolding lemma for `truncEntry`. -/
@[simp] theorem truncEntry_def (L x : ℝ) : truncEntry L x = if |x| ≤ L then x else 0 := by rfl

theorem measurable_truncEntry (L : ℝ) : Measurable (truncEntry L) :=
  Measurable.ite (measurableSet_le continuous_abs.measurable measurable_const)
    measurable_id measurable_const

theorem abs_truncEntry_le_abs (L x : ℝ) : |truncEntry L x| ≤ |x| := by
  rw [truncEntry_def]
  split_ifs
  · exact le_rfl
  · simp

theorem abs_truncEntry_le {L : ℝ} (hL : 0 ≤ L) (x : ℝ) : |truncEntry L x| ≤ L := by
  rw [truncEntry_def]
  split_ifs with h
  · exact h
  · simpa using hL

theorem abs_sub_truncEntry_le_div_cube {L : ℝ} (hL : 0 < L) (x : ℝ) :
    |x - truncEntry L x| ≤ x ^ 4 / L ^ 3 := by
  rw [truncEntry_def]
  split_ifs with h
  · simp only [sub_self, abs_zero]; positivity
  · push Not at h
    rw [sub_zero, le_div_iff₀ (pow_pos hL 3)]
    have hL3 : L ^ 3 ≤ |x| ^ 3 := pow_le_pow_left₀ hL.le h.le 3
    calc |x| * L ^ 3 ≤ |x| * |x| ^ 3 := mul_le_mul_of_nonneg_left hL3 (abs_nonneg x)
      _ = |x| ^ 4 := by ring
      _ = x ^ 4 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, sq_abs]

theorem sq_sub_truncEntry_sq_le_div_sq {L : ℝ} (hL : 0 < L) (x : ℝ) :
    x ^ 2 - (truncEntry L x) ^ 2 ≤ x ^ 4 / L ^ 2 := by
  rw [truncEntry_def]
  split_ifs with h
  · simp only [sub_self]; positivity
  · push Not at h
    rw [zero_pow (by norm_num), sub_zero, le_div_iff₀ (pow_pos hL 2)]
    have hL2 : L ^ 2 ≤ |x| ^ 2 := pow_le_pow_left₀ hL.le h.le 2
    calc x ^ 2 * L ^ 2 ≤ x ^ 2 * |x| ^ 2 := mul_le_mul_of_nonneg_left hL2 (sq_nonneg x)
      _ = x ^ 4 := by rw [sq_abs]; ring

/-- Mean of the `(0, 0)` entry after truncation at `truncLevel n`. -/
noncomputable def truncMean {Ω : Type*} [MeasurableSpace Ω]
    (X : Ω → ℕ × ℕ → ℝ) (P : Measure Ω) (n : ℕ) : ℝ :=
  ∫ ω, truncEntry (truncLevel n) (X ω (0, 0)) ∂P

/-- Unfolding lemma for `truncMean`. -/
theorem truncMean_def {Ω : Type*} [MeasurableSpace Ω]
    (X : Ω → ℕ × ℕ → ℝ) (P : Measure Ω) (n : ℕ) :
    truncMean X P n = ∫ ω, truncEntry (truncLevel n) (X ω (0, 0)) ∂P := by rfl

/-- Variance of the `(0, 0)` entry after truncation at `truncLevel n`. -/
noncomputable def truncVar {Ω : Type*} [MeasurableSpace Ω]
    (X : Ω → ℕ × ℕ → ℝ) (P : Measure Ω) (n : ℕ) : ℝ :=
  ∫ ω, (truncEntry (truncLevel n) (X ω (0, 0)) - truncMean X P n) ^ 2 ∂P

/-- Unfolding lemma for `truncVar`. -/
theorem truncVar_def {Ω : Type*} [MeasurableSpace Ω]
    (X : Ω → ℕ × ℕ → ℝ) (P : Measure Ω) (n : ℕ) :
    truncVar X P n =
      ∫ ω, (truncEntry (truncLevel n) (X ω (0, 0)) - truncMean X P n) ^ 2 ∂P := by rfl

/-- Standard deviation of the `(0, 0)` entry after truncation at `truncLevel n`. -/
noncomputable def truncStd {Ω : Type*} [MeasurableSpace Ω]
    (X : Ω → ℕ × ℕ → ℝ) (P : Measure Ω) (n : ℕ) : ℝ :=
  Real.sqrt (truncVar X P n)

/-- Unfolding lemma for `truncStd`. -/
theorem truncStd_def {Ω : Type*} [MeasurableSpace Ω]
    (X : Ω → ℕ × ℕ → ℝ) (P : Measure Ω) (n : ℕ) :
    truncStd X P n = Real.sqrt (truncVar X P n) := by rfl

/-- Standardized truncated scalar transform corresponding to sample size `n`. -/
noncomputable def stdTruncEntry {Ω : Type*} [MeasurableSpace Ω]
    (X : Ω → ℕ × ℕ → ℝ) (P : Measure Ω) (n : ℕ) (x : ℝ) : ℝ :=
  (truncEntry (truncLevel n) x - truncMean X P n) / truncStd X P n

/-- Unfolding lemma for `stdTruncEntry`. -/
theorem stdTruncEntry_def {Ω : Type*} [MeasurableSpace Ω]
    (X : Ω → ℕ × ℕ → ℝ) (P : Measure Ω) (n : ℕ) (x : ℝ) :
    stdTruncEntry X P n x =
      (truncEntry (truncLevel n) x - truncMean X P n) / truncStd X P n := by rfl

theorem measurable_stdTruncEntry {Ω : Type*} [MeasurableSpace Ω]
    (X : Ω → ℕ × ℕ → ℝ) (P : Measure Ω) (n : ℕ) :
    Measurable (stdTruncEntry X P n) :=
  ((measurable_truncEntry (truncLevel n)).sub measurable_const).div_const _

/-- Top-left `p × n` matrix of standardized truncated entries. -/
noncomputable def stdTruncMatrix {Ω : Type*} [MeasurableSpace Ω]
    (X : Ω → ℕ × ℕ → ℝ) (P : Measure Ω) (p n : ℕ) (ω : Ω) : Matrix (Fin p) (Fin n) ℝ :=
  Matrix.of fun i j ↦ stdTruncEntry X P n (X ω (i.val, j.val))

/-- Entrywise evaluation of `stdTruncMatrix`. -/
@[simp] theorem stdTruncMatrix_apply {Ω : Type*} [MeasurableSpace Ω]
    (X : Ω → ℕ × ℕ → ℝ) (P : Measure Ω) (p n : ℕ) (ω : Ω) (i : Fin p) (j : Fin n) :
    stdTruncMatrix X P p n ω i j = stdTruncEntry X P n (X ω (i.val, j.val)) := by rfl

end EntryTruncationDefs

section MomentBounds

private lemma integrable_sq_of_integrable_pow_four {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {f : Ω → ℝ}
    (hf1 : Integrable f P) (hf4 : Integrable (fun ω ↦ (f ω) ^ 4) P) :
    Integrable (fun ω ↦ (f ω) ^ 2) P := by
  refine Integrable.mono' ((integrable_const (1 : ℝ)).add hf4)
    (hf1.aestronglyMeasurable.pow 2) (ae_of_all _ fun ω ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  change (f ω) ^ 2 ≤ 1 + (f ω) ^ 4
  nlinarith [sq_nonneg ((f ω) ^ 2 - 1)]

private lemma integrable_truncEntry {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℕ × ℕ → ℝ} {M₄ : ℝ}
    (hX : IsStandardizedFourthMomentIIDArray X P M₄) {n : ℕ} (hn : 0 < n) :
    Integrable (fun ω ↦ truncEntry (truncLevel n) (X ω (0, 0))) P := by
  rcases (isStandardizedFourthMomentIIDArray_iff X P M₄).mp hX with
    ⟨_, _, hint1, _, _, _, _⟩
  have hmeas : AEStronglyMeasurable (fun ω ↦ truncEntry (truncLevel n) (X ω (0, 0))) P :=
    ((measurable_truncEntry _).comp_aemeasurable
      hint1.aestronglyMeasurable.aemeasurable).aestronglyMeasurable
  refine Integrable.of_bound hmeas (truncLevel n) (ae_of_all _ fun ω ↦ ?_)
  rw [Real.norm_eq_abs]
  exact abs_truncEntry_le (truncLevel_pos hn).le _

/-- Mean shift bound: `|truncMean X P n| ≤ M₄ / (truncLevel n) ^ 3`. -/
theorem abs_truncMean_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℕ × ℕ → ℝ} {M₄ : ℝ}
    (hX : IsStandardizedFourthMomentIIDArray X P M₄) {n : ℕ} (hn : 0 < n) :
    |truncMean X P n| ≤ M₄ / (truncLevel n) ^ 3 := by
  have hL := truncLevel_pos hn
  have hY_int := integrable_truncEntry hX hn
  rcases (isStandardizedFourthMomentIIDArray_iff X P M₄).mp hX with
    ⟨_, _, hint1, hmean0, _, hint4, hle4⟩
  have hsub_eq : truncMean X P n =
      -(∫ ω, (X ω (0, 0) - truncEntry (truncLevel n) (X ω (0, 0))) ∂P) := by
    rw [truncMean_def, integral_sub hint1 hY_int, hmean0, zero_sub, neg_neg]
  rw [hsub_eq, abs_neg]
  calc |∫ ω, (X ω (0, 0) - truncEntry (truncLevel n) (X ω (0, 0))) ∂P|
      ≤ ∫ ω, |X ω (0, 0) - truncEntry (truncLevel n) (X ω (0, 0))| ∂P :=
        abs_integral_le_integral_abs
    _ ≤ ∫ ω, (X ω (0, 0)) ^ 4 / (truncLevel n) ^ 3 ∂P := by
        refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ abs_nonneg _)
          (hint4.div_const _)
          (ae_of_all _ fun ω ↦ abs_sub_truncEntry_le_div_cube hL _)
    _ = (∫ ω, (X ω (0, 0)) ^ 4 ∂P) / (truncLevel n) ^ 3 := integral_div _ _
    _ ≤ M₄ / (truncLevel n) ^ 3 :=
        div_le_div_of_nonneg_right hle4 (pow_nonneg hL.le 3)

/-- Truncated variance is at most `1`. -/
theorem truncVar_le_one {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℕ × ℕ → ℝ} {M₄ : ℝ}
    (hX : IsStandardizedFourthMomentIIDArray X P M₄) {n : ℕ} (hn : 0 < n) :
    truncVar X P n ≤ 1 := by
  have hL := truncLevel_pos hn
  have hY_int := integrable_truncEntry hX hn
  rcases (isStandardizedFourthMomentIIDArray_iff X P M₄).mp hX with
    ⟨_, _, hint1, _, hvar1, hint4, _⟩
  have hY2_int : Integrable (fun ω ↦ (truncEntry (truncLevel n) (X ω (0, 0))) ^ 2) P := by
    refine Integrable.of_bound (hY_int.aestronglyMeasurable.pow 2) ((truncLevel n) ^ 2)
      (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_truncEntry_le hL.le _) 2
  have hX2_int := integrable_sq_of_integrable_pow_four hint1 hint4
  let μ := truncMean X P n
  have hexpand : truncVar X P n =
      (∫ ω, (truncEntry (truncLevel n) (X ω (0, 0))) ^ 2 ∂P) - μ ^ 2 := by
    rw [truncVar_def]
    have hfun : (fun ω ↦ (truncEntry (truncLevel n) (X ω (0, 0)) - μ) ^ 2) =
        fun ω ↦ (truncEntry (truncLevel n) (X ω (0, 0))) ^ 2 -
          (2 * μ) * truncEntry (truncLevel n) (X ω (0, 0)) + μ ^ 2 := by
      funext ω; ring
    have h12 : Integrable (fun ω ↦ (truncEntry (truncLevel n) (X ω (0, 0))) ^ 2 -
        (2 * μ) * truncEntry (truncLevel n) (X ω (0, 0))) P :=
      hY2_int.sub (hY_int.const_mul _)
    rw [hfun, integral_add h12 (integrable_const _),
      integral_sub hY2_int (hY_int.const_mul _), integral_const_mul, integral_const,
      probReal_univ, one_smul]
    change (∫ ω, (truncEntry (truncLevel n) (X ω (0, 0))) ^ 2 ∂P) - 2 * μ * μ + μ ^ 2 = _
    ring
  rw [hexpand]
  have hY2_le : ∫ ω, (truncEntry (truncLevel n) (X ω (0, 0))) ^ 2 ∂P ≤ 1 := by
    rw [← hvar1]
    refine integral_mono hY2_int hX2_int fun ω ↦ ?_
    rw [← sq_abs (truncEntry _ _), ← sq_abs (X ω (0, 0))]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_truncEntry_le_abs _ _) 2
  nlinarith [sq_nonneg μ]

/-- Variance deficit bound:
`1 - truncVar X P n ≤ M₄ / (truncLevel n) ^ 2 + (M₄ / (truncLevel n) ^ 3) ^ 2`. -/
theorem one_sub_truncVar_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℕ × ℕ → ℝ} {M₄ : ℝ}
    (hX : IsStandardizedFourthMomentIIDArray X P M₄) {n : ℕ} (hn : 0 < n) :
    1 - truncVar X P n ≤ M₄ / (truncLevel n) ^ 2 + (M₄ / (truncLevel n) ^ 3) ^ 2 := by
  have hL := truncLevel_pos hn
  have hY_int := integrable_truncEntry hX hn
  have hmean_le := abs_truncMean_le hX hn
  rcases (isStandardizedFourthMomentIIDArray_iff X P M₄).mp hX with
    ⟨_, _, hint1, _, hvar1, hint4, hle4⟩
  have hY2_int : Integrable (fun ω ↦ (truncEntry (truncLevel n) (X ω (0, 0))) ^ 2) P := by
    refine Integrable.of_bound (hY_int.aestronglyMeasurable.pow 2) ((truncLevel n) ^ 2)
      (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_truncEntry_le hL.le _) 2
  have hX2_int := integrable_sq_of_integrable_pow_four hint1 hint4
  let μ := truncMean X P n
  have hexpand : truncVar X P n =
      (∫ ω, (truncEntry (truncLevel n) (X ω (0, 0))) ^ 2 ∂P) - μ ^ 2 := by
    rw [truncVar_def]
    have hfun : (fun ω ↦ (truncEntry (truncLevel n) (X ω (0, 0)) - μ) ^ 2) =
        fun ω ↦ (truncEntry (truncLevel n) (X ω (0, 0))) ^ 2 -
          (2 * μ) * truncEntry (truncLevel n) (X ω (0, 0)) + μ ^ 2 := by
      funext ω; ring
    have h12 : Integrable (fun ω ↦ (truncEntry (truncLevel n) (X ω (0, 0))) ^ 2 -
        (2 * μ) * truncEntry (truncLevel n) (X ω (0, 0))) P :=
      hY2_int.sub (hY_int.const_mul _)
    rw [hfun, integral_add h12 (integrable_const _),
      integral_sub hY2_int (hY_int.const_mul _), integral_const_mul, integral_const,
      probReal_univ, one_smul]
    change (∫ ω, (truncEntry (truncLevel n) (X ω (0, 0))) ^ 2 ∂P) - 2 * μ * μ + μ ^ 2 = _
    ring
  rw [hexpand]
  have hdiff : 1 - ∫ ω, (truncEntry (truncLevel n) (X ω (0, 0))) ^ 2 ∂P ≤
      M₄ / (truncLevel n) ^ 2 := by
    rw [← hvar1, ← integral_sub hX2_int hY2_int]
    calc ∫ ω, ((X ω (0, 0)) ^ 2 - (truncEntry (truncLevel n) (X ω (0, 0))) ^ 2) ∂P
        ≤ ∫ ω, (X ω (0, 0)) ^ 4 / (truncLevel n) ^ 2 ∂P :=
          integral_mono (hX2_int.sub hY2_int) (hint4.div_const _)
            fun ω ↦ sq_sub_truncEntry_sq_le_div_sq hL _
      _ = (∫ ω, (X ω (0, 0)) ^ 4 ∂P) / (truncLevel n) ^ 2 := integral_div _ _
      _ ≤ M₄ / (truncLevel n) ^ 2 :=
          div_le_div_of_nonneg_right hle4 (sq_nonneg _)
  have hμ_sq : μ ^ 2 ≤ (M₄ / (truncLevel n) ^ 3) ^ 2 := by
    rw [← sq_abs μ]
    exact pow_le_pow_left₀ (abs_nonneg _) hmean_le 2
  linarith

/-- Truncated mean converges to `0` as `n k → ∞`. -/
theorem tendsto_truncMean_zero {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℕ × ℕ → ℝ} {M₄ : ℝ}
    (hX : IsStandardizedFourthMomentIIDArray X P M₄)
    {n : ℕ → ℕ} (hn_pos : ∀ k, 0 < n k) (hn_top : Tendsto n atTop atTop) :
    Tendsto (fun k ↦ truncMean X P (n k)) atTop (𝓝 0) := by
  have hLtop := tendsto_truncLevel_atTop hn_top
  have hL3 : Tendsto (fun k ↦ (truncLevel (n k)) ^ 3) atTop atTop :=
    (tendsto_pow_atTop (by norm_num : 3 ≠ 0)).comp hLtop
  have hbound : Tendsto (fun k ↦ M₄ / (truncLevel (n k)) ^ 3) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hL3
  refine squeeze_zero_norm' (a := fun k ↦ M₄ / (truncLevel (n k)) ^ 3) ?_ hbound
  exact Eventually.of_forall fun k ↦ by
    rw [Real.norm_eq_abs]; exact abs_truncMean_le hX (hn_pos k)

/-- Truncated variance converges to `1` as `n k → ∞`. -/
theorem tendsto_truncVar_one {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℕ × ℕ → ℝ} {M₄ : ℝ}
    (hX : IsStandardizedFourthMomentIIDArray X P M₄)
    {n : ℕ → ℕ} (hn_pos : ∀ k, 0 < n k) (hn_top : Tendsto n atTop atTop) :
    Tendsto (fun k ↦ truncVar X P (n k)) atTop (𝓝 1) := by
  have hLtop := tendsto_truncLevel_atTop hn_top
  have hL2 : Tendsto (fun k ↦ M₄ / (truncLevel (n k)) ^ 2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp hLtop)
  have hL3 : Tendsto (fun k ↦ (M₄ / (truncLevel (n k)) ^ 3) ^ 2) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds.div_atTop
      ((tendsto_pow_atTop (by norm_num : 3 ≠ 0)).comp hLtop) :
        Tendsto (fun k ↦ M₄ / (truncLevel (n k)) ^ 3) atTop (𝓝 0)).pow 2
  have hlow : Tendsto (fun k ↦ 1 - (M₄ / (truncLevel (n k)) ^ 2 +
      (M₄ / (truncLevel (n k)) ^ 3) ^ 2)) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub (hL2.add hL3)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlow tendsto_const_nhds (fun k ↦ ?_) (fun k ↦ ?_)
  · linarith [one_sub_truncVar_le hX (hn_pos k)]
  · exact truncVar_le_one hX (hn_pos k)

/-- Truncated standard deviation converges to `1` as `n k → ∞`. -/
theorem tendsto_truncStd_one {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℕ × ℕ → ℝ} {M₄ : ℝ}
    (hX : IsStandardizedFourthMomentIIDArray X P M₄)
    {n : ℕ → ℕ} (hn_pos : ∀ k, 0 < n k) (hn_top : Tendsto n atTop atTop) :
    Tendsto (fun k ↦ truncStd X P (n k)) atTop (𝓝 1) := by
  have h := (Real.continuous_sqrt.tendsto 1).comp (tendsto_truncVar_one hX hn_pos hn_top)
  simpa [truncStd_def, Function.comp_def] using h

/-- Pointwise bound on standardized truncated entries once `1 / 2 ≤ truncVar` and `|μ| ≤ L`. -/
theorem abs_stdTruncEntry_le {Ω : Type*} [MeasurableSpace Ω]
    {X : Ω → ℕ × ℕ → ℝ} {P : Measure Ω} {n : ℕ} (hn : 0 < n)
    (hvar : 1 / 2 ≤ truncVar X P n) (hmean : |truncMean X P n| ≤ truncLevel n) (x : ℝ) :
    |stdTruncEntry X P n x| ≤ 4 * truncLevel n := by
  have hL := truncLevel_pos hn
  have hstd_ge : (1 / 2 : ℝ) ≤ truncStd X P n := by
    rw [truncStd_def]
    calc (1 / 2 : ℝ) = Real.sqrt (1 / 4) := by
          rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      _ ≤ Real.sqrt (truncVar X P n) := Real.sqrt_le_sqrt (by linarith)
  have hstd_pos : 0 < truncStd X P n := by linarith
  rw [stdTruncEntry_def, abs_div, abs_of_pos hstd_pos, div_le_iff₀ hstd_pos]
  calc |truncEntry (truncLevel n) x - truncMean X P n|
      ≤ |truncEntry (truncLevel n) x| + |truncMean X P n| := abs_sub _ _
    _ ≤ truncLevel n + truncLevel n := add_le_add (abs_truncEntry_le hL.le x) hmean
    _ = 2 * truncLevel n := by ring
    _ ≤ 4 * truncLevel n * truncStd X P n := by nlinarith

/-- Once `1 / 2 ≤ truncVar` and `|truncMean| ≤ 1`, `stdTruncMatrix X P p n` is a standardized
fourth-moment matrix with uniform fourth-moment bound `32 * M₄ + 32`. -/
theorem isStandardizedFourthMomentMatrix_stdTruncMatrix {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℕ × ℕ → ℝ} {M₄ : ℝ}
    (hX : IsStandardizedFourthMomentIIDArray X P M₄) {p n : ℕ} (hn : 0 < n)
    (hvar : 1 / 2 ≤ truncVar X P n) (hmean : |truncMean X P n| ≤ 1) :
    IsStandardizedFourthMomentMatrix (stdTruncMatrix X P p n) P (32 * M₄ + 32) := by
  have hL1 := truncLevel_ge_one hn
  have hL := truncLevel_pos hn
  have hstd_pos : 0 < truncStd X P n := by
    rw [truncStd_def]; exact Real.sqrt_pos.mpr (by linarith)
  have hstd_sq : truncStd X P n ^ 2 = truncVar X P n := by
    rw [truncStd_def, Real.sq_sqrt (by linarith)]
  have hbdd : ∀ x : ℝ, |stdTruncEntry X P n x| ≤ 4 * truncLevel n :=
    abs_stdTruncEntry_le hn hvar (hmean.trans hL1)
  have hY_int := integrable_truncEntry hX hn
  rcases (isStandardizedFourthMomentIIDArray_iff X P M₄).mp hX with
    ⟨hind, hid, hint1, _, _, hint4, hle4⟩
  let f := stdTruncEntry X P n
  have hf_meas : Measurable f := measurable_stdTruncEntry X P n
  have hid_f : ∀ (i : Fin p) (j : Fin n),
      IdentDistrib (fun ω ↦ f (X ω (i.val, j.val))) (fun ω ↦ f (X ω (0, 0))) P P :=
    fun i j ↦ (hid (i.val, j.val)).comp hf_meas
  have hmeas0 : AEStronglyMeasurable (fun ω ↦ f (X ω (0, 0))) P :=
    (hf_meas.comp_aemeasurable hint1.aestronglyMeasurable.aemeasurable).aestronglyMeasurable
  have hint0 : Integrable (fun ω ↦ f (X ω (0, 0))) P :=
    Integrable.of_bound hmeas0 (4 * truncLevel n) (ae_of_all _ fun ω ↦ by
      rw [Real.norm_eq_abs]; exact hbdd _)
  have hint0_4 : Integrable (fun ω ↦ (f (X ω (0, 0))) ^ 4) P :=
    Integrable.of_bound (hmeas0.pow 4) ((4 * truncLevel n) ^ 4) (ae_of_all _ fun ω ↦ by
      rw [Real.norm_eq_abs, abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (hbdd _) 4)
  have hmean0 : ∫ ω, f (X ω (0, 0)) ∂P = 0 := by
    simp only [f, stdTruncEntry_def, integral_div]
    rw [integral_sub hY_int (integrable_const _), integral_const, probReal_univ, one_smul]
    change (truncMean X P n - truncMean X P n) / truncStd X P n = 0
    simp
  have hvar0 : ∫ ω, (f (X ω (0, 0))) ^ 2 ∂P = 1 := by
    have hfun : (fun ω ↦ (f (X ω (0, 0))) ^ 2) =
        fun ω ↦ (truncEntry (truncLevel n) (X ω (0, 0)) - truncMean X P n) ^ 2 /
          truncVar X P n := by
      funext ω; simp only [f, stdTruncEntry_def, div_pow, hstd_sq]
    rw [hfun, integral_div, ← truncVar_def, div_self (by linarith)]
  have h4_le : ∫ ω, (f (X ω (0, 0))) ^ 4 ∂P ≤ 32 * M₄ + 32 := by
    have hstd4 : truncStd X P n ^ 4 = (truncVar X P n) ^ 2 := by
      rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hstd_sq]
    have hfun : (fun ω ↦ (f (X ω (0, 0))) ^ 4) =
        fun ω ↦ (truncEntry (truncLevel n) (X ω (0, 0)) - truncMean X P n) ^ 4 /
          (truncVar X P n) ^ 2 := by
      funext ω
      simp only [f, stdTruncEntry_def, div_pow, hstd4]
    rw [hfun, integral_div]
    have hnum_le : ∀ ω, (truncEntry (truncLevel n) (X ω (0, 0)) - truncMean X P n) ^ 4 ≤
        8 * ((X ω (0, 0)) ^ 4 + 1) := fun ω ↦ by
      set a := truncEntry (truncLevel n) (X ω (0, 0))
      set b := truncMean X P n
      have hab : (a - b) ^ 4 ≤ 8 * (a ^ 4 + b ^ 4) := by
        have h1 : (a - b) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := by nlinarith [sq_nonneg (a + b)]
        have h2 : (a - b) ^ 4 ≤ (2 * (a ^ 2 + b ^ 2)) ^ 2 := by
          rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul]
          exact pow_le_pow_left₀ (sq_nonneg _) h1 2
        nlinarith [sq_nonneg (a ^ 2 - b ^ 2)]
      have ha4 : a ^ 4 ≤ (X ω (0, 0)) ^ 4 := by
        rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, ← sq_abs a, ← sq_abs (X ω (0, 0))]
        exact pow_le_pow_left₀ (sq_nonneg _)
          (pow_le_pow_left₀ (abs_nonneg _) (abs_truncEntry_le_abs _ _) 2) 2
      have hb4 : b ^ 4 ≤ 1 := by
        rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, ← sq_abs b]
        have hb2 : |b| ^ 2 ≤ 1 := by nlinarith [abs_nonneg b, hmean]
        nlinarith [sq_nonneg (|b| ^ 2)]
      linarith
    have hint_num : Integrable
        (fun ω ↦ (truncEntry (truncLevel n) (X ω (0, 0)) - truncMean X P n) ^ 4) P := by
      refine Integrable.of_bound
        ((hY_int.aestronglyMeasurable.sub aestronglyMeasurable_const).pow 4)
        ((2 * truncLevel n) ^ 4) (ae_of_all _ fun ω ↦ ?_)
      rw [Real.norm_eq_abs, abs_pow]
      refine pow_le_pow_left₀ (abs_nonneg _) ?_ 4
      calc |truncEntry (truncLevel n) (X ω (0, 0)) - truncMean X P n|
          ≤ |truncEntry (truncLevel n) (X ω (0, 0))| + |truncMean X P n| := abs_sub _ _
        _ ≤ truncLevel n + truncLevel n :=
            add_le_add (abs_truncEntry_le hL.le _) (hmean.trans hL1)
        _ = 2 * truncLevel n := by ring
    have hint_le : ∫ ω, (truncEntry (truncLevel n) (X ω (0, 0)) - truncMean X P n) ^ 4 ∂P ≤
        8 * M₄ + 8 := by
      calc ∫ ω, (truncEntry (truncLevel n) (X ω (0, 0)) - truncMean X P n) ^ 4 ∂P
          ≤ ∫ ω, 8 * ((X ω (0, 0)) ^ 4 + 1) ∂P :=
            integral_mono hint_num ((hint4.add (integrable_const 1)).const_mul 8) hnum_le
        _ = 8 * ((∫ ω, (X ω (0, 0)) ^ 4 ∂P) + 1) := by
            rw [integral_const_mul, integral_add hint4 (integrable_const 1),
              integral_const, probReal_univ, one_smul]
        _ ≤ 8 * M₄ + 8 := by linarith
    have hv2 : (1 / 4 : ℝ) ≤ (truncVar X P n) ^ 2 := by nlinarith
    rw [div_le_iff₀ (by linarith : (0 : ℝ) < (truncVar X P n) ^ 2)]
    have hM4_nn : 0 ≤ M₄ :=
      (integral_nonneg fun ω ↦ by positivity : 0 ≤ ∫ ω, (X ω (0, 0)) ^ 4 ∂P).trans hle4
    nlinarith
  let emb : Fin p × Fin n → ℕ × ℕ := fun ij ↦ (ij.1.val, ij.2.val)
  have hemb : Function.Injective emb := fun a b hab ↦ by
    simp only [emb, Prod.mk.injEq] at hab
    exact Prod.ext (Fin.ext hab.1) (Fin.ext hab.2)
  refine (isStandardizedFourthMomentMatrix_iff (stdTruncMatrix X P p n) P (32 * M₄ + 32)).mpr
    ⟨(hind.precomp hemb).comp (fun _ ↦ f) (fun _ ↦ hf_meas), ?_, ?_, ?_, ?_, ?_⟩
  · intro i j; exact (hid_f i j).integrable_iff.mpr hint0
  · intro i j; exact (hid_f i j).integral_eq.trans hmean0
  · intro i j
    exact ((hid_f i j).comp (continuous_pow 2).measurable).integral_eq.trans hvar0
  · intro i j
    exact ((hid_f i j).comp (continuous_pow 4).measurable).integrable_iff.mpr hint0_4
  · intro i j
    exact ((hid_f i j).comp (continuous_pow 4).measurable).integral_eq.trans_le h4_le

end MomentBounds

section CoarseOpNormTail

private lemma nat_log_two_le_rpow {N : ℕ} (hN : 0 < N) :
    (Nat.log 2 N : ℝ) ≤ 30 * (N : ℝ) ^ ((1 : ℝ) / 20) := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  set t := Nat.log 2 N
  have h1 : (t : ℝ) / 30 ≤ (1 + 1 / 30 : ℝ) ^ t := by
    have hb := one_add_mul_le_pow (by norm_num : (-2 : ℝ) ≤ 1 / 30) t
    linarith
  have hbase : (1 + 1 / 30 : ℝ) ^ 20 ≤ 2 := by norm_num
  have hpow : ((t : ℝ) / 30) ^ 20 ≤ (N : ℝ) := by
    calc ((t : ℝ) / 30) ^ 20
        ≤ ((1 + 1 / 30 : ℝ) ^ t) ^ 20 := pow_le_pow_left₀ (by positivity) h1 20
      _ = ((1 + 1 / 30 : ℝ) ^ 20) ^ t := by rw [← pow_mul, mul_comm, pow_mul]
      _ ≤ (2 : ℝ) ^ t := pow_le_pow_left₀ (by positivity) hbase t
      _ ≤ (N : ℝ) := by exact_mod_cast Nat.pow_log_le_self 2 hN.ne'
  have hrpow : (t : ℝ) / 30 ≤ (N : ℝ) ^ ((1 : ℝ) / 20) := by
    have hinv : (((t : ℝ) / 30) ^ (20 : ℕ)) ^ ((1 : ℝ) / 20) = (t : ℝ) / 30 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      norm_num
    calc (t : ℝ) / 30 = (((t : ℝ) / 30) ^ (20 : ℕ)) ^ ((1 : ℝ) / 20) := hinv.symm
      _ ≤ (N : ℝ) ^ ((1 : ℝ) / 20) := Real.rpow_le_rpow (by positivity) hpow (by norm_num)
  linarith

private lemma eventually_featureDim_le_ceil_add_one_mul {p n : ℕ → ℕ} {c : ℝ}
    (hS : IsMarchenkoPasturSchedule p n c) :
    ∀ᶠ k in atTop, p k ≤ (Nat.ceil c + 1) * n k := by
  have hK_gt_c : c < ((Nat.ceil c + 1 : ℕ) : ℝ) := by
    have hc_le : c ≤ (Nat.ceil c : ℝ) := Nat.le_ceil c
    push_cast; linarith
  filter_upwards [hS.tendsto_aspectRatio.eventually (Iio_mem_nhds hK_gt_c)] with k hk
  have hlt : (p k : ℝ) < ((Nat.ceil c + 1 : ℕ) : ℝ) * (n k : ℝ) :=
    (div_lt_iff₀ (Nat.cast_pos.mpr (hS.sampleSize_pos k))).mp hk
  exact_mod_cast hlt.le

/-- **Arbitrary polynomial tail decay** for the sample covariance operator norm of `stdTruncMatrix`:
for `K = ⌈c⌉₊ + 1` and every `A : ℕ`, eventually
`P {ω | 32 * K < ‖(n k)⁻¹ • (W_k ω * (W_k ω)ᵀ)‖} ≤ ENNReal.ofReal (2 * K * ((n k) ^ A)⁻¹)`. -/
theorem eventually_measure_l2_opNorm_stdTruncMatrix_gt_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {p n : ℕ → ℕ} {c M₄ : ℝ}
    (hS : IsMarchenkoPasturSchedule p n c)
    {X : Ω → ℕ × ℕ → ℝ} (hX : IsStandardizedFourthMomentIIDArray X P M₄) (A : ℕ) :
    ∀ᶠ k in atTop,
      P {ω | (32 * ((Nat.ceil c + 1 : ℕ) : ℝ)) <
          ‖((n k : ℝ)⁻¹) •
            (stdTruncMatrix X P (p k) (n k) ω * (stdTruncMatrix X P (p k) (n k) ω)ᵀ)‖} ≤
        ENNReal.ofReal (2 * ((Nat.ceil c + 1 : ℕ) : ℝ) * ((n k : ℝ) ^ A)⁻¹) := by
  set K : ℕ := Nat.ceil c + 1
  have hK1 : 1 ≤ K := Nat.le_add_left 1 _
  have hev_p : ∀ᶠ k in atTop, p k ≤ K * n k :=
    eventually_featureDim_le_ceil_add_one_mul hS
  have hev_var : ∀ᶠ k in atTop, 1 / 2 ≤ truncVar X P (n k) :=
    (tendsto_truncVar_one hX hS.sampleSize_pos hS.tendsto_sampleSize_atTop).eventually
      (Ici_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))
  have hev_mean : ∀ᶠ k in atTop, |truncMean X P (n k)| ≤ 1 := by
    filter_upwards [(tendsto_truncMean_zero hX hS.sampleSize_pos
      hS.tendsto_sampleSize_atTop).eventually (Metric.ball_mem_nhds 0 zero_lt_one)] with k hk
    simpa [Real.dist_eq] using hk.le
  have hC_pos : (0 : ℝ) < 32 * ((33 * ((A + 1 : ℕ) : ℝ)) ^ 4) := by positivity
  have hev_n : ∀ᶠ k in atTop,
      ((32 * ((33 * ((A + 1 : ℕ) : ℝ)) ^ 4)) ^ 4 : ℝ) ≤ (n k : ℝ) :=
    (tendsto_natCast_atTop_atTop.comp hS.tendsto_sampleSize_atTop).eventually
      (eventually_ge_atTop _)
  filter_upwards [hev_p, hev_var, hev_mean, hev_n] with k hpK hvar hmean hn_big
  have hp_pos := hS.featureDim_pos k
  have hn_pos := hS.sampleSize_pos k
  have hstd := isStandardizedFourthMomentMatrix_stdTruncMatrix hX (p := p k) hn_pos hvar hmean
  set m : ℕ := (A + 1) * (Nat.log 2 (n k) + 2)
  have hm_pos : 0 < m := Nat.mul_pos (Nat.succ_pos A) (Nat.succ_pos _)
  have hL1 := truncLevel_ge_one hn_pos
  have hB1 : (1 : ℝ) ≤ 4 * truncLevel (n k) := by linarith
  have hN_pos : (0 : ℝ) < n k := Nat.cast_pos.mpr hn_pos
  have hN1 : (1 : ℝ) ≤ n k := by exact_mod_cast hn_pos
  have hstep : ((m + 1 : ℝ) ^ 4 * (4 * truncLevel (n k)) ^ 2) / (n k : ℝ) ≤ 1 / 2 := by
    have hlog := nat_log_two_le_rpow hn_pos
    have hrpow_ge1 : (1 : ℝ) ≤ (n k : ℝ) ^ ((1 : ℝ) / 20) := Real.one_le_rpow hN1 (by norm_num)
    have hm_le : (m + 1 : ℝ) ≤ 33 * ((A + 1 : ℕ) : ℝ) * (n k : ℝ) ^ ((1 : ℝ) / 20) := by
      have hm_eq : (m : ℝ) = ((A + 1 : ℕ) : ℝ) * ((Nat.log 2 (n k) : ℝ) + 2) := by
        simp [m]
      have hA1 : (1 : ℝ) ≤ ((A + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos A
      rw [hm_eq]
      nlinarith
    have hm4 : (m + 1 : ℝ) ^ 4 ≤
        (33 * ((A + 1 : ℕ) : ℝ)) ^ 4 * (n k : ℝ) ^ ((1 : ℝ) / 5) := by
      have hr4 : ((n k : ℝ) ^ ((1 : ℝ) / 20)) ^ (4 : ℕ) = (n k : ℝ) ^ ((1 : ℝ) / 5) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hN_pos.le]; norm_num
      calc (m + 1 : ℝ) ^ 4
          ≤ (33 * ((A + 1 : ℕ) : ℝ) * (n k : ℝ) ^ ((1 : ℝ) / 20)) ^ 4 :=
            pow_le_pow_left₀ (by positivity) hm_le 4
        _ = (33 * ((A + 1 : ℕ) : ℝ)) ^ 4 * ((n k : ℝ) ^ ((1 : ℝ) / 20)) ^ (4 : ℕ) := by ring
        _ = (33 * ((A + 1 : ℕ) : ℝ)) ^ 4 * (n k : ℝ) ^ ((1 : ℝ) / 5) := by rw [hr4]
    have hB2 : (4 * truncLevel (n k)) ^ 2 = 16 * (n k : ℝ) ^ ((11 : ℝ) / 20) := by
      have hr2 : ((n k : ℝ) ^ ((11 : ℝ) / 40)) ^ (2 : ℕ) = (n k : ℝ) ^ ((11 : ℝ) / 20) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hN_pos.le]; norm_num
      rw [truncLevel_def, mul_pow, hr2]; norm_num
    have hprod_rpow : (n k : ℝ) ^ ((1 : ℝ) / 5) * (n k : ℝ) ^ ((11 : ℝ) / 20) / (n k : ℝ) =
        ((n k : ℝ) ^ ((1 : ℝ) / 4))⁻¹ := by
      rw [← Real.rpow_add hN_pos]
      have h1 : (n k : ℝ) ^ ((1 : ℝ) / 5 + (11 : ℝ) / 20) / (n k : ℝ) =
          (n k : ℝ) ^ ((1 : ℝ) / 5 + (11 : ℝ) / 20) / (n k : ℝ) ^ (1 : ℝ) := by
        rw [Real.rpow_one]
      rw [h1, ← Real.rpow_sub hN_pos, ← Real.rpow_neg hN_pos.le]
      congr 1; norm_num
    have hN4 : 32 * ((33 * ((A + 1 : ℕ) : ℝ)) ^ 4) ≤ (n k : ℝ) ^ ((1 : ℝ) / 4) := by
      have hinv4 : ((32 * ((33 * ((A + 1 : ℕ) : ℝ)) ^ 4)) ^ (4 : ℕ)) ^ ((1 : ℝ) / 4) =
          32 * ((33 * ((A + 1 : ℕ) : ℝ)) ^ 4) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hC_pos.le]; norm_num
      calc 32 * ((33 * ((A + 1 : ℕ) : ℝ)) ^ 4)
          = ((32 * ((33 * ((A + 1 : ℕ) : ℝ)) ^ 4)) ^ (4 : ℕ)) ^ ((1 : ℝ) / 4) := hinv4.symm
        _ ≤ (n k : ℝ) ^ ((1 : ℝ) / 4) := Real.rpow_le_rpow (by positivity) hn_big (by norm_num)
    calc ((m + 1 : ℝ) ^ 4 * (4 * truncLevel (n k)) ^ 2) / (n k : ℝ)
        ≤ ((33 * ((A + 1 : ℕ) : ℝ)) ^ 4 * (n k : ℝ) ^ ((1 : ℝ) / 5) *
            (16 * (n k : ℝ) ^ ((11 : ℝ) / 20))) / (n k : ℝ) := by
          rw [hB2]
          exact div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right hm4 (by positivity)) hN_pos.le
      _ = 16 * ((33 * ((A + 1 : ℕ) : ℝ)) ^ 4) *
            ((n k : ℝ) ^ ((1 : ℝ) / 5) * (n k : ℝ) ^ ((11 : ℝ) / 20) / (n k : ℝ)) := by ring
      _ = 16 * ((33 * ((A + 1 : ℕ) : ℝ)) ^ 4) / (n k : ℝ) ^ ((1 : ℝ) / 4) := by
          rw [hprod_rpow, ← div_eq_mul_inv]
      _ ≤ 1 / 2 := by
          rw [div_le_iff₀ (Real.rpow_pos_of_pos hN_pos _)]; linarith
  have htail := measure_l2_opNorm_sampleCovariance_gt_le hp_pos hn_pos hm_pos hK1 hpK hB1
    hstd.iIndepFun (fun i j ↦ (hstd.integrable_entry i j).aestronglyMeasurable)
    hstd.integral_entry hstd.integral_sq_entry
    (fun ω i j ↦ abs_stdTruncEntry_le hn_pos hvar (hmean.trans hL1) _) hstep
  refine htail.trans (ENNReal.ofReal_le_ofReal ?_)
  have h2_ge : (n k : ℝ) ≤ (2 : ℝ) ^ (Nat.log 2 (n k) + 2) := by
    have hlt : n k < 2 ^ (Nat.log 2 (n k) + 1) := Nat.lt_pow_succ_log_self (by norm_num) (n k)
    have hle : n k ≤ 2 ^ (Nat.log 2 (n k) + 2) :=
      hlt.le.trans (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ _))
    exact_mod_cast hle
  have hinv_pow : ((2 : ℝ)⁻¹) ^ m ≤ ((n k : ℝ)⁻¹) ^ (A + 1) := by
    calc ((2 : ℝ)⁻¹) ^ m
        = (((2 : ℝ) ^ (Nat.log 2 (n k) + 2))⁻¹) ^ (A + 1) := by
          rw [show m = (Nat.log 2 (n k) + 2) * (A + 1) by simp [m, mul_comm], pow_mul, inv_pow]
      _ ≤ ((n k : ℝ)⁻¹) ^ (A + 1) :=
          pow_le_pow_left₀ (by positivity) (inv_anti₀ hN_pos h2_ge) (A + 1)
  calc 2 * (K : ℝ) * (n k : ℝ) * (2 : ℝ)⁻¹ ^ m
      ≤ 2 * (K : ℝ) * (n k : ℝ) * ((n k : ℝ)⁻¹) ^ (A + 1) :=
        mul_le_mul_of_nonneg_left hinv_pow (by positivity)
    _ = 2 * (K : ℝ) * ((n k : ℝ) ^ A)⁻¹ := by
        rw [inv_pow, pow_succ', mul_inv]
        field_simp [hN_pos.ne']

private lemma tsum_ennreal_ne_top_of_tail_ne_top {f : ℕ → ℝ≥0∞} {k₀ : ℕ}
    (hfin : ∀ i < k₀, f i ≠ ∞) (htail : ∑' k, f (k + k₀) ≠ ∞) : ∑' k, f k ≠ ∞ := by
  have hle : ∑' k, f k ≤ (∑ i ∈ Finset.range k₀, f i) + ∑' k, f (k + k₀) := by
    refine ENNReal.tsum_le_of_sum_range_le fun N ↦ ?_
    calc ∑ i ∈ Finset.range N, f i
        ≤ ∑ i ∈ Finset.range (k₀ + N), f i :=
          Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.le_add_left N k₀))
      _ = (∑ i ∈ Finset.range k₀, f i) + ∑ j ∈ Finset.range N, f (k₀ + j) :=
          Finset.sum_range_add f k₀ N
      _ = (∑ i ∈ Finset.range k₀, f i) + ∑ j ∈ Finset.range N, f (j + k₀) := by
          congr 1; exact Finset.sum_congr rfl fun j _ ↦ by rw [add_comm]
      _ ≤ (∑ i ∈ Finset.range k₀, f i) + ∑' k, f (k + k₀) :=
          add_le_add le_rfl (sum_le_tsum _)
  refine ne_top_of_le_ne_top ?_ hle
  exact ENNReal.add_ne_top.mpr
    ⟨(ENNReal.sum_lt_top.mpr fun i hi ↦ (hfin i (Finset.mem_range.mp hi)).lt_top).ne, htail⟩

/-- Almost surely, `‖(√(n k))⁻¹ • stdTruncMatrix X P (p k) (n k) ω‖ ≤ √(32 * (⌈c⌉₊ + 1))`
eventually. -/
theorem ae_eventually_l2_opNorm_stdTruncMatrix_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {p n : ℕ → ℕ} {c M₄ : ℝ}
    (hS : IsMarchenkoPasturSchedule p n c) (hn_mono : StrictMono n)
    {X : Ω → ℕ × ℕ → ℝ} (hX : IsStandardizedFourthMomentIIDArray X P M₄) :
    ∀ᵐ ω ∂P, ∀ᶠ k in atTop,
      ‖(Real.sqrt (n k : ℝ))⁻¹ • stdTruncMatrix X P (p k) (n k) ω‖ ≤
        Real.sqrt (32 * ((Nat.ceil c + 1 : ℕ) : ℝ)) := by
  set K : ℕ := Nat.ceil c + 1
  let E : ℕ → Set Ω := fun k ↦
    {ω | (32 * (K : ℝ)) <
      ‖((n k : ℝ)⁻¹) •
        (stdTruncMatrix X P (p k) (n k) ω * (stdTruncMatrix X P (p k) (n k) ω)ᵀ)‖}
  have hev := eventually_measure_l2_opNorm_stdTruncMatrix_gt_le hS hX 2
  obtain ⟨k₀, hk₀⟩ := eventually_atTop.mp hev
  have hsum_real : Summable (fun k ↦ 2 * (K : ℝ) * ((n k : ℝ) ^ 2)⁻¹) :=
    (summable_inv_sq_of_strictMono hS.sampleSize_pos hn_mono).mul_left (2 * (K : ℝ))
  have hsum_ne_top : ∑' k, P (E k) ≠ ∞ := by
    have htail_le : ∀ k, P (E (k + k₀)) ≤
        ENNReal.ofReal (2 * (K : ℝ) * ((n (k + k₀) : ℝ) ^ 2)⁻¹) :=
      fun k ↦ hk₀ (k + k₀) (Nat.le_add_left k₀ k)
    have hshift_sum : Summable (fun k ↦ 2 * (K : ℝ) * ((n (k + k₀) : ℝ) ^ 2)⁻¹) :=
      (summable_nat_add_iff k₀).mpr hsum_real
    have htail_ne : ∑' k, P (E (k + k₀)) ≠ ∞ := by
      refine ne_top_of_le_ne_top ?_ (tsum_le_tsum htail_le)
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hshift_sum]
      exact ENNReal.ofReal_ne_top
    exact tsum_ennreal_ne_top_of_tail_ne_top (fun i _ ↦ measure_ne_top P _) htail_ne
  have hbc : ∀ᵐ ω ∂P, ∀ᶠ k in atTop, ω ∉ E k := by
    have h0 := measure_limsup_atTop_eq_zero hsum_ne_top
    rw [ae_iff]
    refine measure_mono_null (fun ω hω ↦ ?_) h0
    simpa [Filter.limsup_eq_iInf_iSup_of_nat, Set.mem_iInter, Set.mem_iUnion] using hω
  filter_upwards [hbc] with ω hω
  filter_upwards [hω] with k hk
  have hle : ‖((n k : ℝ)⁻¹) •
      (stdTruncMatrix X P (p k) (n k) ω * (stdTruncMatrix X P (p k) (n k) ω)ᵀ)‖ ≤
      32 * (K : ℝ) := not_lt.mp hk
  let Y : Matrix (Fin (p k)) (Fin (n k)) ℝ :=
    (Real.sqrt (n k : ℝ))⁻¹ • stdTruncMatrix X P (p k) (n k) ω
  have hYY : Y * Yᵀ = ((n k : ℝ)⁻¹) •
      (stdTruncMatrix X P (p k) (n k) ω * (stdTruncMatrix X P (p k) (n k) ω)ᵀ) := by
    simp only [Y, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      ← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg (n k))]
  have hnorm_sq : ‖Y‖ ^ 2 = ‖Y * Yᵀ‖ := by
    have hT : ‖Yᵀ‖ = ‖Y‖ := by
      simp
    have hsq := Matrix.l2_opNorm_conjTranspose_mul_self Yᵀ
    rw [sq]
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial, hT] using hsq.symm
  have hle_sq : ‖Y‖ ^ 2 ≤ 32 * (K : ℝ) := by rw [hnorm_sq, hYY]; exact hle
  calc ‖Y‖ = Real.sqrt (‖Y‖ ^ 2) := (Real.sqrt_sq (norm_nonneg Y)).symm
    _ ≤ Real.sqrt (32 * (K : ℝ)) := Real.sqrt_le_sqrt hle_sq

end CoarseOpNormTail

section MaxEntryAndSparsity

private lemma dyadic_tsum_indicator_le (y : ℝ) (hy : 0 ≤ y) :
    (∑' m : ℕ, if (4 : ℝ) ^ m < y then ((4 : ℝ≥0∞) ^ m) else 0) ≤ ENNReal.ofReal (2 * y) := by
  refine ENNReal.tsum_le_of_sum_range_le fun N ↦ ?_
  let S := (Finset.range N).filter (fun m ↦ (4 : ℝ) ^ m < y)
  have hsum_eq : (∑ m ∈ Finset.range N, if (4 : ℝ) ^ m < y then ((4 : ℝ≥0∞) ^ m) else 0) =
      ∑ m ∈ S, ((4 : ℝ≥0∞) ^ m) := by
    rw [Finset.sum_filter]
  rw [hsum_eq]
  by_cases hS : S.Nonempty
  · let M := S.max' hS
    have hM_lt : (4 : ℝ) ^ M < y := (Finset.mem_filter.mp (S.max'_mem hS)).2
    have hS_sub : S ⊆ Finset.range (M + 1) := fun m hm ↦
      Finset.mem_range.mpr (Nat.lt_succ_of_le (S.le_max' m hm))
    have hreal : ∑ m ∈ Finset.range (M + 1), (4 : ℝ) ^ m ≤ 2 * y := by
      rw [geom_sum_eq (by norm_num : (4 : ℝ) ≠ 1)]
      have h4 : (4 : ℝ) ^ (M + 1) = 4 * (4 : ℝ) ^ M := by rw [pow_succ']
      linarith
    calc ∑ m ∈ S, ((4 : ℝ≥0∞) ^ m)
        ≤ ∑ m ∈ Finset.range (M + 1), ((4 : ℝ≥0∞) ^ m) :=
          Finset.sum_le_sum_of_subset hS_sub
      _ = ENNReal.ofReal (∑ m ∈ Finset.range (M + 1), (4 : ℝ) ^ m) := by
          rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ by positivity)]
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          rw [ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat]
      _ ≤ ENNReal.ofReal (2 * y) := ENNReal.ofReal_le_ofReal hreal
  · rw [Finset.not_nonempty_iff_eq_empty.mp hS, Finset.sum_empty]
    exact bot_le

/-- **Dyadic Borel–Cantelli max-entry bound** (requires no monotonicity of `p`): for every `ε > 0`,
almost surely `|X ω (i, j)| ≤ ε * √(n k)` for all `i < p k, j < n k` and all large `k`. -/
theorem ae_eventually_abs_entry_le_mul_sqrt {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {p n : ℕ → ℕ} {c M₄ : ℝ}
    (hS : IsMarchenkoPasturSchedule p n c) {X : Ω → ℕ × ℕ → ℝ}
    (hX : IsStandardizedFourthMomentIIDArray X P M₄) {ε : ℝ} (hε : 0 < ε) :
    ∀ᵐ ω ∂P, ∀ᶠ k in atTop, ∀ (i : Fin (p k)) (j : Fin (n k)),
      |X ω (i.val, j.val)| ≤ ε * Real.sqrt (n k : ℝ) := by
  rcases (isStandardizedFourthMomentIIDArray_iff X P M₄).mp hX with
    ⟨_, hid, hint1, _, _, hint4, _⟩
  set K : ℕ := Nat.ceil c + 1
  have hev_p : ∀ᶠ k in atTop, p k ≤ K * n k :=
    eventually_featureDim_le_ceil_add_one_mul hS
  let E : ℕ → Set Ω := fun m ↦
    ⋃ ij : Fin (K * 2 ^ (m + 1)) × Fin (2 ^ (m + 1)),
      {ω | ε * Real.sqrt ((2 ^ m : ℕ) : ℝ) < |X ω (ij.1.val, ij.2.val)|}
  have hEm_le : ∀ m : ℕ, P (E m) ≤
      ((4 * K : ℕ) : ℝ≥0∞) * (((4 : ℝ≥0∞) ^ m) *
        P {ω | (4 : ℝ) ^ m < (X ω (0, 0)) ^ 4 / ε ^ 4}) := fun m ↦ by
    have hident : ∀ ij : Fin (K * 2 ^ (m + 1)) × Fin (2 ^ (m + 1)),
        P {ω | ε * Real.sqrt ((2 ^ m : ℕ) : ℝ) < |X ω (ij.1.val, ij.2.val)|} =
        P {ω | (4 : ℝ) ^ m < (X ω (0, 0)) ^ 4 / ε ^ 4} := fun ij ↦ by
      have hset : {ω | ε * Real.sqrt ((2 ^ m : ℕ) : ℝ) < |X ω (ij.1.val, ij.2.val)|} =
          (fun ω ↦ X ω (ij.1.val, ij.2.val)) ⁻¹' {x : ℝ | (4 : ℝ) ^ m < x ^ 4 / ε ^ 4} := by
        ext ω
        simp only [Set.mem_ofPred_eq, Set.mem_preimage]
        rw [lt_div_iff₀ (pow_pos hε 4)]
        have hsqrt4 : (Real.sqrt ((2 ^ m : ℕ) : ℝ)) ^ 4 = (4 : ℝ) ^ m := by
          rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, Real.sq_sqrt (Nat.cast_nonneg _),
            Nat.cast_pow, Nat.cast_ofNat, ← pow_mul, mul_comm m 2, pow_mul]
          norm_num
        have hpow_eq : (ε * Real.sqrt ((2 ^ m : ℕ) : ℝ)) ^ 4 = (4 : ℝ) ^ m * ε ^ 4 := by
          rw [mul_pow, hsqrt4, mul_comm]
        have hx4 : |X ω (ij.1.val, ij.2.val)| ^ 4 = (X ω (ij.1.val, ij.2.val)) ^ 4 := by
          rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, sq_abs]
        constructor
        · intro h
          rw [← hpow_eq, ← hx4]
          exact pow_lt_pow_left₀ h (by positivity) (by norm_num)
        · intro h
          rw [← hpow_eq, ← hx4] at h
          exact lt_of_pow_lt_pow_left₀ 4 (abs_nonneg _) h
      have hmeas_set : MeasurableSet {x : ℝ | (4 : ℝ) ^ m < x ^ 4 / ε ^ 4} :=
        measurableSet_lt measurable_const ((measurable_id.pow_const 4).div_const _)
      rw [hset, (hid (ij.1.val, ij.2.val)).measure_mem_eq hmeas_set]
      rfl
    calc P (E m)
        ≤ ∑ ij : Fin (K * 2 ^ (m + 1)) × Fin (2 ^ (m + 1)),
            P {ω | ε * Real.sqrt ((2 ^ m : ℕ) : ℝ) < |X ω (ij.1.val, ij.2.val)|} :=
          measure_iUnion_fintype_le P _
      _ = ∑ _ij : Fin (K * 2 ^ (m + 1)) × Fin (2 ^ (m + 1)),
            P {ω | (4 : ℝ) ^ m < (X ω (0, 0)) ^ 4 / ε ^ 4} :=
          Finset.sum_congr rfl fun ij _ ↦ hident ij
      _ = (((K * 2 ^ (m + 1)) * 2 ^ (m + 1) : ℕ) : ℝ≥0∞) *
            P {ω | (4 : ℝ) ^ m < (X ω (0, 0)) ^ 4 / ε ^ 4} := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
            Fintype.card_fin, nsmul_eq_mul]
      _ = ((4 * K : ℕ) : ℝ≥0∞) * (((4 : ℝ≥0∞) ^ m) *
            P {ω | (4 : ℝ) ^ m < (X ω (0, 0)) ^ 4 / ε ^ 4}) := by
          rw [← mul_assoc]
          congr 1
          have hnat : K * 2 ^ (m + 1) * 2 ^ (m + 1) = (4 * K) * 4 ^ m := by
            have h2m : 2 ^ (m + 1) * 2 ^ (m + 1) = 4 * 4 ^ m := by
              rw [pow_succ, show (4 : ℕ) = 2 * 2 by rfl, mul_pow]; ring
            calc K * 2 ^ (m + 1) * 2 ^ (m + 1) = K * (2 ^ (m + 1) * 2 ^ (m + 1)) := by ring
              _ = K * (4 * 4 ^ m) := by rw [h2m]
              _ = 4 * K * 4 ^ m := by ring
          rw [hnat, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  have hsum_ne_top : ∑' m : ℕ, P (E m) ≠ ∞ := by
    let f : ℕ → Ω → ℝ≥0∞ := fun m ω ↦
      if (4 : ℝ) ^ m < (X ω (0, 0)) ^ 4 / ε ^ 4 then (4 : ℝ≥0∞) ^ m else 0
    have hf_aem : ∀ m, AEMeasurable (f m) P := fun m ↦ by
      let g : ℝ → ℝ≥0∞ := fun x ↦ if (4 : ℝ) ^ m < x ^ 4 / ε ^ 4 then (4 : ℝ≥0∞) ^ m else 0
      have hg : Measurable g :=
        Measurable.ite (measurableSet_lt measurable_const ((measurable_id.pow_const 4).div_const _))
          measurable_const measurable_const
      exact hg.comp_aemeasurable hint1.aestronglyMeasurable.aemeasurable
    have hlint_eq : ∀ m, ∫⁻ ω, f m ω ∂P =
        (4 : ℝ≥0∞) ^ m * P {ω | (4 : ℝ) ^ m < (X ω (0, 0)) ^ 4 / ε ^ 4} := fun m ↦ by
      have hnull : NullMeasurableSet {ω | (4 : ℝ) ^ m < (X ω (0, 0)) ^ 4 / ε ^ 4} P :=
        hint1.aestronglyMeasurable.aemeasurable.nullMeasurableSet_preimage
          (measurableSet_lt measurable_const ((measurable_id.pow_const 4).div_const _))
      have hind_eq : f m =
          Set.indicator {ω | (4 : ℝ) ^ m < (X ω (0, 0)) ^ 4 / ε ^ 4} (fun _ ↦ (4 : ℝ≥0∞) ^ m) := by
        funext ω; simp [f, Set.indicator]
      rw [hind_eq, lintegral_indicator₀ hnull, setLIntegral_const]
    have hsum_f_lt : ∑' m : ℕ, ∫⁻ ω, f m ω ∂P < ⊤ := by
      rw [← lintegral_tsum hf_aem]
      have hpw : ∀ ω, (∑' m : ℕ, f m ω) ≤ ENNReal.ofReal (2 * ((X ω (0, 0)) ^ 4 / ε ^ 4)) :=
        fun ω ↦ dyadic_tsum_indicator_le _ (by positivity)
      refine (lintegral_mono hpw).trans_lt ?_
      have hint_rhs : Integrable (fun ω ↦ 2 * ((X ω (0, 0)) ^ 4 / ε ^ 4)) P :=
        (hint4.div_const _).const_mul 2
      have heq_ofReal : ∫⁻ ω, ENNReal.ofReal (2 * ((X ω (0, 0)) ^ 4 / ε ^ 4)) ∂P =
          ∫⁻ ω, ‖2 * ((X ω (0, 0)) ^ 4 / ε ^ 4)‖ₑ ∂P := by
        refine lintegral_congr fun ω ↦ ?_
        rw [Real.eNorm_eq_ofReal (by positivity)]
      rw [heq_ofReal]
      exact hint_rhs.2
    have hle_total : ∑' m : ℕ, P (E m) ≤ ((4 * K : ℕ) : ℝ≥0∞) * ∑' m : ℕ, ∫⁻ ω, f m ω ∂P := by
      rw [← ENNReal.tsum_mul_left]
      exact tsum_le_tsum fun m ↦ by rw [hlint_eq m]; exact hEm_le m
    exact (hle_total.trans_lt (ENNReal.mul_lt_top (ENNReal.natCast_lt_top _) hsum_f_lt)).ne
  have hbc : ∀ᵐ ω ∂P, ∀ᶠ m in atTop, ω ∉ E m := by
    have h0 := measure_limsup_atTop_eq_zero hsum_ne_top
    rw [ae_iff]
    refine measure_mono_null (fun ω hω ↦ ?_) h0
    simpa [Filter.limsup_eq_iInf_iSup_of_nat, Set.mem_iInter, Set.mem_iUnion] using hω
  filter_upwards [hbc] with ω hω
  obtain ⟨m₀, hm₀⟩ := eventually_atTop.mp hω
  have hev_n : ∀ᶠ k in atTop, 2 ^ m₀ ≤ n k :=
    hS.tendsto_sampleSize_atTop.eventually (eventually_ge_atTop (2 ^ m₀))
  filter_upwards [hev_p, hev_n] with k hpK hnk
  intro i j
  let m := Nat.log 2 (n k)
  have hm_ge : m₀ ≤ m := by
    have h := Nat.log_mono_right (b := 2) hnk
    simpa [m, Nat.log_pow (by norm_num : 1 < 2)] using h
  have hnk_lt : n k < 2 ^ (m + 1) := Nat.lt_pow_succ_log_self (by norm_num) (n k)
  have hnk_ge : 2 ^ m ≤ n k := Nat.pow_log_le_self 2 (hS.sampleSize_pos k).ne'
  have hi_lt : i.val < K * 2 ^ (m + 1) :=
    lt_of_lt_of_le i.isLt (hpK.trans (Nat.mul_le_mul_left K hnk_lt.le))
  have hj_lt : j.val < 2 ^ (m + 1) := lt_of_lt_of_le j.isLt hnk_lt.le
  have hnot : ω ∉ E m := hm₀ m hm_ge
  have hle_m : |X ω (i.val, j.val)| ≤ ε * Real.sqrt ((2 ^ m : ℕ) : ℝ) := by
    by_contra hlt
    push Not at hlt
    exact hnot (Set.mem_iUnion.mpr ⟨(⟨i.val, hi_lt⟩, ⟨j.val, hj_lt⟩), hlt⟩)
  exact hle_m.trans (mul_le_mul_of_nonneg_left
    (Real.sqrt_le_sqrt (by exact_mod_cast hnk_ge)) hε.le)

/-- **Row and column tail sparsity**: almost surely, for all sufficiently large `k`, every row and
every column of `nestedMatrixSlice X (p k) (n k) ω` has at most `29` entries exceeding
`truncLevel (n k)` in absolute value. -/
theorem ae_eventually_row_col_sparse_tail {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {p n : ℕ → ℕ} {c M₄ : ℝ}
    (hS : IsMarchenkoPasturSchedule p n c) (hn_mono : StrictMono n) (hM₄ : 0 < M₄)
    {X : Ω → ℕ × ℕ → ℝ} (hX : IsStandardizedFourthMomentIIDArray X P M₄) :
    ∀ᵐ ω ∂P, ∀ᶠ k in atTop,
      (∀ i : Fin (p k),
        (Finset.univ.filter (fun j : Fin (n k) ↦
          truncLevel (n k) < |X ω (i.val, j.val)|)).card ≤ 29) ∧
      (∀ j : Fin (n k),
        (Finset.univ.filter (fun i : Fin (p k) ↦
          truncLevel (n k) < |X ω (i.val, j.val)|)).card ≤ 29) := by
  rcases (isStandardizedFourthMomentIIDArray_iff X P M₄).mp hX with
    ⟨hind, hid, hint1, _, _, hint4, hle4⟩
  set K : ℕ := Nat.ceil c + 1
  have hev_p : ∀ᶠ k in atTop, p k ≤ K * n k :=
    eventually_featureDim_le_ceil_add_one_mul hS
  have hprod_bound : ∀ (k : ℕ) {ι : Type} [Fintype ι] (emb : ι → ℕ × ℕ)
      (hemb : Function.Injective emb),
      P {ω | ∀ a : ι, truncLevel (n k) < |X ω (emb a)|} ≤
        ENNReal.ofReal ((M₄ / (truncLevel (n k)) ^ 4) ^ Fintype.card ι) := by
    intro k ι _ emb hemb
    have hL := truncLevel_pos (hS.sampleSize_pos k)
    let g : ℝ → ℝ := fun x ↦ if truncLevel (n k) < |x| then 1 else 0
    have hg_meas : Measurable g :=
      Measurable.ite (measurableSet_lt measurable_const continuous_abs.measurable)
        measurable_const measurable_const
    have hg_nn : ∀ x, 0 ≤ g x := fun x ↦ by dsimp only [g]; split_ifs <;> norm_num
    have hg_le1 : ∀ x, g x ≤ 1 := fun x ↦ by dsimp only [g]; split_ifs <;> norm_num
    have hg_aem : ∀ a : ι, AEStronglyMeasurable (fun ω ↦ g (X ω (emb a))) P := fun a ↦ by
      have hXa := ((hid (emb a)).integrable_iff.mpr hint1).aestronglyMeasurable.aemeasurable
      exact (hg_meas.comp_aemeasurable hXa).aestronglyMeasurable
    have hprod_int : Integrable (fun ω ↦ ∏ a : ι, g (X ω (emb a))) P :=
      Integrable.of_bound (Finset.aestronglyMeasurable_fun_prod _ fun a _ ↦ hg_aem a) 1
        (ae_of_all _ fun ω ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (Finset.prod_nonneg fun a _ ↦ hg_nn _)]
          exact (Finset.prod_le_prod₀ (fun a _ ↦ hg_nn _) (fun a _ ↦ hg_le1 _)).trans_eq (by simp))
    have hind_g : iIndepFun (fun a : ι ↦ fun ω ↦ g (X ω (emb a))) P :=
      (hind.precomp hemb).comp (fun _ ↦ g) (fun _ ↦ hg_meas)
    have hsub : {ω | ∀ a : ι, truncLevel (n k) < |X ω (emb a)|} ⊆
        {ω | (1 : ℝ) ≤ ∏ a : ι, g (X ω (emb a))} := by
      intro ω hω
      have h1 : ∀ a : ι, g (X ω (emb a)) = 1 := fun a ↦ by
        simp only [g, hω a, ↓reduceIte]
      simp [h1]
    have hmarkov := mul_meas_ge_le_integral_of_nonneg
      (ae_of_all _ fun ω ↦ Finset.prod_nonneg fun a _ ↦ hg_nn _) hprod_int 1
    rw [one_mul, hind_g.integral_fun_prod_eq_prod_integral hg_aem] at hmarkov
    have hsingle : ∀ a : ι, ∫ ω, g (X ω (emb a)) ∂P ≤ M₄ / (truncLevel (n k)) ^ 4 := fun a ↦ by
      have heq_int : ∫ ω, g (X ω (emb a)) ∂P = ∫ ω, g (X ω (0, 0)) ∂P :=
        ((hid (emb a)).comp hg_meas).integral_eq
      rw [heq_int]
      calc ∫ ω, g (X ω (0, 0)) ∂P
          ≤ ∫ ω, (X ω (0, 0)) ^ 4 / (truncLevel (n k)) ^ 4 ∂P := by
            refine integral_mono_of_nonneg (ae_of_all _ fun ω ↦ hg_nn _)
              (hint4.div_const _) (ae_of_all _ fun ω ↦ ?_)
            dsimp only [g]
            split_ifs with h
            · rw [le_div_iff₀ (pow_pos hL 4), one_mul]
              have h4 : |X ω (0, 0)| ^ 4 = (X ω (0, 0)) ^ 4 := by
                rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, sq_abs]
              rw [← h4]
              exact pow_le_pow_left₀ hL.le h.le 4
            · positivity
        _ = (∫ ω, (X ω (0, 0)) ^ 4 ∂P) / (truncLevel (n k)) ^ 4 := integral_div _ _
        _ ≤ M₄ / (truncLevel (n k)) ^ 4 :=
            div_le_div_of_nonneg_right hle4 (pow_nonneg hL.le 4)
    have hreal_le : P.real {ω | (1 : ℝ) ≤ ∏ a : ι, g (X ω (emb a))} ≤
        (M₄ / (truncLevel (n k)) ^ 4) ^ Fintype.card ι := by
      refine hmarkov.trans ?_
      calc ∏ a : ι, ∫ ω, g (X ω (emb a)) ∂P
          ≤ ∏ _a : ι, (M₄ / (truncLevel (n k)) ^ 4) :=
            Finset.prod_le_prod₀ (fun a _ ↦ integral_nonneg fun ω ↦ hg_nn _)
              (fun a _ ↦ hsingle a)
        _ = (M₄ / (truncLevel (n k)) ^ 4) ^ Fintype.card ι := by
            rw [Finset.prod_const, Finset.card_univ]
    calc P {ω | ∀ a : ι, truncLevel (n k) < |X ω (emb a)|}
        ≤ P {ω | (1 : ℝ) ≤ ∏ a : ι, g (X ω (emb a))} := measure_mono hsub
      _ = ENNReal.ofReal (P.real {ω | (1 : ℝ) ≤ ∏ a : ι, g (X ω (emb a))}) := by
          simp [Measure.real, measure_ne_top]
      _ ≤ ENNReal.ofReal ((M₄ / (truncLevel (n k)) ^ 4) ^ Fintype.card ι) :=
          ENNReal.ofReal_le_ofReal hreal_le
  let E : ℕ → Set Ω := fun k ↦
    {ω | ¬ ((∀ i : Fin (p k),
        (Finset.univ.filter (fun j : Fin (n k) ↦
          truncLevel (n k) < |X ω (i.val, j.val)|)).card ≤ 29) ∧
      (∀ j : Fin (n k),
        (Finset.univ.filter (fun i : Fin (p k) ↦
          truncLevel (n k) < |X ω (i.val, j.val)|)).card ≤ 29))}
  have hE_bound : ∀ᶠ k in atTop, P (E k) ≤
      ENNReal.ofReal (((K : ℝ) + (K : ℝ) ^ 30) * M₄ ^ 30 * ((n k : ℝ) ^ 2)⁻¹) := by
    filter_upwards [hev_p] with k hpK
    have hn_pos := hS.sampleSize_pos k
    have hN_pos : (0 : ℝ) < n k := Nat.cast_pos.mpr hn_pos
    have hL4_pow : ((truncLevel (n k)) ^ 4) ^ 30 = (n k : ℝ) ^ 33 := by
      have hL4 : (truncLevel (n k)) ^ 4 = (n k : ℝ) ^ ((11 : ℝ) / 10) := by
        rw [truncLevel_def, ← Real.rpow_natCast, ← Real.rpow_mul hN_pos.le]; norm_num
      rw [hL4, ← Real.rpow_natCast, ← Real.rpow_mul hN_pos.le]
      have hexp : (11 : ℝ) / 10 * (30 : ℕ) = (33 : ℕ) := by norm_num
      rw [hexp, Real.rpow_natCast]
    have hsub : E k ⊆
        (⋃ i : Fin (p k), ⋃ T ∈ Finset.powersetCard 30 (Finset.univ : Finset (Fin (n k))),
          {ω | ∀ j : T, truncLevel (n k) < |X ω (i.val, j.val.val)|}) ∪
        (⋃ j : Fin (n k), ⋃ T ∈ Finset.powersetCard 30 (Finset.univ : Finset (Fin (p k))),
          {ω | ∀ i : T, truncLevel (n k) < |X ω (i.val.val, j.val)|}) := by
      intro ω hω
      simp only [E, Set.mem_ofPred_eq, not_and_or, not_forall, not_le] at hω
      rcases hω with ⟨i, hi⟩ | ⟨j, hj⟩
      · left
        obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq (Nat.succ_le_of_lt hi)
        refine Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨T, Set.mem_iUnion.mpr
          ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hTcard⟩, fun x ↦ ?_⟩⟩⟩
        exact (Finset.mem_filter.mp (hTsub x.property)).2
      · right
        obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq (Nat.succ_le_of_lt hj)
        refine Set.mem_iUnion.mpr ⟨j, Set.mem_iUnion.mpr ⟨T, Set.mem_iUnion.mpr
          ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hTcard⟩, fun x ↦ ?_⟩⟩⟩
        exact (Finset.mem_filter.mp (hTsub x.property)).2
    have hrow : P (⋃ i : Fin (p k),
        ⋃ T ∈ Finset.powersetCard 30 (Finset.univ : Finset (Fin (n k))),
          {ω | ∀ j : T, truncLevel (n k) < |X ω (i.val, j.val.val)|}) ≤
        ENNReal.ofReal ((K : ℝ) * M₄ ^ 30 * ((n k : ℝ) ^ 2)⁻¹) := by
      refine (measure_iUnion_fintype_le P _).trans ?_
      have hper_i : ∀ i : Fin (p k),
          P (⋃ T ∈ Finset.powersetCard 30 (Finset.univ : Finset (Fin (n k))),
            {ω | ∀ j : T, truncLevel (n k) < |X ω (i.val, j.val.val)|}) ≤
          ENNReal.ofReal ((n k : ℝ) ^ 30 * (M₄ / (truncLevel (n k)) ^ 4) ^ 30) := fun i ↦ by
        refine (measure_biUnion_finset_le _ _).trans ?_
        calc ∑ T ∈ Finset.powersetCard 30 (Finset.univ : Finset (Fin (n k))),
              P {ω | ∀ j : T, truncLevel (n k) < |X ω (i.val, j.val.val)|}
            ≤ ∑ _T ∈ Finset.powersetCard 30 (Finset.univ : Finset (Fin (n k))),
                ENNReal.ofReal ((M₄ / (truncLevel (n k)) ^ 4) ^ 30) := by
              refine Finset.sum_le_sum fun T hT ↦ ?_
              have hTcard : Fintype.card T = 30 := by
                rw [Fintype.card_coe]; exact (Finset.mem_powersetCard.mp hT).2
              simpa [hTcard] using hprod_bound k (fun j : T ↦ (i.val, j.val.val))
                (fun a b hab ↦ Subtype.ext (Fin.ext (Prod.mk.inj hab).2))
          _ = (((Finset.powersetCard 30 (Finset.univ : Finset (Fin (n k)))).card : ℕ) : ℝ≥0∞) *
                ENNReal.ofReal ((M₄ / (truncLevel (n k)) ^ 4) ^ 30) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ENNReal.ofReal ((n k : ℝ) ^ 30) *
                ENNReal.ofReal ((M₄ / (truncLevel (n k)) ^ 4) ^ 30) := by
              refine mul_le_mul_of_nonneg_right ?_ bot_le
              rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
                ← ENNReal.ofReal_natCast]
              exact ENNReal.ofReal_le_ofReal (by exact_mod_cast Nat.choose_le_pow (n k) 30)
          _ = ENNReal.ofReal ((n k : ℝ) ^ 30 * (M₄ / (truncLevel (n k)) ^ 4) ^ 30) :=
              (ENNReal.ofReal_mul (by positivity)).symm
      calc ∑ i : Fin (p k),
            P (⋃ T ∈ Finset.powersetCard 30 (Finset.univ : Finset (Fin (n k))),
              {ω | ∀ j : T, truncLevel (n k) < |X ω (i.val, j.val.val)|})
          ≤ ∑ _i : Fin (p k),
              ENNReal.ofReal ((n k : ℝ) ^ 30 * (M₄ / (truncLevel (n k)) ^ 4) ^ 30) :=
            Finset.sum_le_sum fun i _ ↦ hper_i i
        _ = ((p k : ℕ) : ℝ≥0∞) *
              ENNReal.ofReal ((n k : ℝ) ^ 30 * (M₄ / (truncLevel (n k)) ^ 4) ^ 30) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ = ENNReal.ofReal ((p k : ℝ) *
              ((n k : ℝ) ^ 30 * (M₄ / (truncLevel (n k)) ^ 4) ^ 30)) := by
            rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
        _ ≤ ENNReal.ofReal ((K : ℝ) * M₄ ^ 30 * ((n k : ℝ) ^ 2)⁻¹) := by
            refine ENNReal.ofReal_le_ofReal ?_
            rw [div_pow, hL4_pow]
            have hp_le : (p k : ℝ) ≤ (K : ℝ) * (n k : ℝ) := by exact_mod_cast hpK
            have hsimp : (K : ℝ) * (n k : ℝ) * ((n k : ℝ) ^ 30 * (M₄ ^ 30 / (n k : ℝ) ^ 33)) =
                (K : ℝ) * M₄ ^ 30 * ((n k : ℝ) ^ 2)⁻¹ := by
              field_simp [hN_pos.ne']
            rw [← hsimp]
            exact mul_le_mul_of_nonneg_right hp_le (by positivity)
    have hcol : P (⋃ j : Fin (n k),
        ⋃ T ∈ Finset.powersetCard 30 (Finset.univ : Finset (Fin (p k))),
          {ω | ∀ i : T, truncLevel (n k) < |X ω (i.val.val, j.val)|}) ≤
        ENNReal.ofReal ((K : ℝ) ^ 30 * M₄ ^ 30 * ((n k : ℝ) ^ 2)⁻¹) := by
      refine (measure_iUnion_fintype_le P _).trans ?_
      have hper_j : ∀ j : Fin (n k),
          P (⋃ T ∈ Finset.powersetCard 30 (Finset.univ : Finset (Fin (p k))),
            {ω | ∀ i : T, truncLevel (n k) < |X ω (i.val.val, j.val)|}) ≤
          ENNReal.ofReal ((p k : ℝ) ^ 30 * (M₄ / (truncLevel (n k)) ^ 4) ^ 30) := fun j ↦ by
        refine (measure_biUnion_finset_le _ _).trans ?_
        calc ∑ T ∈ Finset.powersetCard 30 (Finset.univ : Finset (Fin (p k))),
              P {ω | ∀ i : T, truncLevel (n k) < |X ω (i.val.val, j.val)|}
            ≤ ∑ _T ∈ Finset.powersetCard 30 (Finset.univ : Finset (Fin (p k))),
                ENNReal.ofReal ((M₄ / (truncLevel (n k)) ^ 4) ^ 30) := by
              refine Finset.sum_le_sum fun T hT ↦ ?_
              have hTcard : Fintype.card T = 30 := by
                rw [Fintype.card_coe]; exact (Finset.mem_powersetCard.mp hT).2
              simpa [hTcard] using hprod_bound k (fun i : T ↦ (i.val.val, j.val))
                (fun a b hab ↦ Subtype.ext (Fin.ext (Prod.mk.inj hab).1))
          _ = (((Finset.powersetCard 30 (Finset.univ : Finset (Fin (p k)))).card : ℕ) : ℝ≥0∞) *
                ENNReal.ofReal ((M₄ / (truncLevel (n k)) ^ 4) ^ 30) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ENNReal.ofReal ((p k : ℝ) ^ 30) *
                ENNReal.ofReal ((M₄ / (truncLevel (n k)) ^ 4) ^ 30) := by
              refine mul_le_mul_of_nonneg_right ?_ bot_le
              rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
                ← ENNReal.ofReal_natCast]
              exact ENNReal.ofReal_le_ofReal (by exact_mod_cast Nat.choose_le_pow (p k) 30)
          _ = ENNReal.ofReal ((p k : ℝ) ^ 30 * (M₄ / (truncLevel (n k)) ^ 4) ^ 30) :=
              (ENNReal.ofReal_mul (by positivity)).symm
      calc ∑ j : Fin (n k),
            P (⋃ T ∈ Finset.powersetCard 30 (Finset.univ : Finset (Fin (p k))),
              {ω | ∀ i : T, truncLevel (n k) < |X ω (i.val.val, j.val)|})
          ≤ ∑ _j : Fin (n k),
              ENNReal.ofReal ((p k : ℝ) ^ 30 * (M₄ / (truncLevel (n k)) ^ 4) ^ 30) :=
            Finset.sum_le_sum fun j _ ↦ hper_j j
        _ = ((n k : ℕ) : ℝ≥0∞) *
              ENNReal.ofReal ((p k : ℝ) ^ 30 * (M₄ / (truncLevel (n k)) ^ 4) ^ 30) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ = ENNReal.ofReal ((n k : ℝ) *
              ((p k : ℝ) ^ 30 * (M₄ / (truncLevel (n k)) ^ 4) ^ 30)) := by
            rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
        _ ≤ ENNReal.ofReal ((K : ℝ) ^ 30 * M₄ ^ 30 * ((n k : ℝ) ^ 2)⁻¹) := by
            refine ENNReal.ofReal_le_ofReal ?_
            rw [div_pow, hL4_pow]
            have hp_le : (p k : ℝ) ^ 30 ≤ ((K : ℝ) * (n k : ℝ)) ^ 30 :=
              pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hpK) 30
            have hsimp : (n k : ℝ) *
                (((K : ℝ) * (n k : ℝ)) ^ 30 * (M₄ ^ 30 / (n k : ℝ) ^ 33)) =
                (K : ℝ) ^ 30 * M₄ ^ 30 * ((n k : ℝ) ^ 2)⁻¹ := by
              rw [mul_pow]; field_simp [hN_pos.ne']
            rw [← hsimp]
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hp_le (by positivity)) hN_pos.le
    calc P (E k)
        ≤ P ((⋃ i : Fin (p k), ⋃ T ∈ Finset.powersetCard 30 (Finset.univ : Finset (Fin (n k))),
              {ω | ∀ j : T, truncLevel (n k) < |X ω (i.val, j.val.val)|}) ∪
            (⋃ j : Fin (n k), ⋃ T ∈ Finset.powersetCard 30 (Finset.univ : Finset (Fin (p k))),
              {ω | ∀ i : T, truncLevel (n k) < |X ω (i.val.val, j.val)|})) := measure_mono hsub
      _ ≤ P (⋃ i : Fin (p k), ⋃ T ∈ Finset.powersetCard 30 (Finset.univ : Finset (Fin (n k))),
              {ω | ∀ j : T, truncLevel (n k) < |X ω (i.val, j.val.val)|}) +
          P (⋃ j : Fin (n k), ⋃ T ∈ Finset.powersetCard 30 (Finset.univ : Finset (Fin (p k))),
              {ω | ∀ i : T, truncLevel (n k) < |X ω (i.val.val, j.val)|}) := measure_union_le _ _
      _ ≤ ENNReal.ofReal ((K : ℝ) * M₄ ^ 30 * ((n k : ℝ) ^ 2)⁻¹) +
          ENNReal.ofReal ((K : ℝ) ^ 30 * M₄ ^ 30 * ((n k : ℝ) ^ 2)⁻¹) := add_le_add hrow hcol
      _ = ENNReal.ofReal (((K : ℝ) + (K : ℝ) ^ 30) * M₄ ^ 30 * ((n k : ℝ) ^ 2)⁻¹) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1; ring
  obtain ⟨k₀, hk₀⟩ := eventually_atTop.mp hE_bound
  have hsum_real : Summable
      (fun k ↦ ((K : ℝ) + (K : ℝ) ^ 30) * M₄ ^ 30 * ((n k : ℝ) ^ 2)⁻¹) :=
    (summable_inv_sq_of_strictMono hS.sampleSize_pos hn_mono).mul_left _
  have hsum_ne_top : ∑' k, P (E k) ≠ ∞ := by
    have hshift : Summable
        (fun k ↦ ((K : ℝ) + (K : ℝ) ^ 30) * M₄ ^ 30 * ((n (k + k₀) : ℝ) ^ 2)⁻¹) :=
      (summable_nat_add_iff k₀).mpr hsum_real
    have htail_ne : ∑' k, P (E (k + k₀)) ≠ ∞ := by
      refine ne_top_of_le_ne_top ?_
        (tsum_le_tsum fun k ↦ hk₀ (k + k₀) (Nat.le_add_left k₀ k))
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hshift]
      exact ENNReal.ofReal_ne_top
    exact tsum_ennreal_ne_top_of_tail_ne_top (fun i _ ↦ measure_ne_top P _) htail_ne
  have hbc : ∀ᵐ ω ∂P, ∀ᶠ k in atTop, ω ∉ E k := by
    have h0 := measure_limsup_atTop_eq_zero hsum_ne_top
    rw [ae_iff]
    refine measure_mono_null (fun ω hω ↦ ?_) h0
    simpa [Filter.limsup_eq_iInf_iSup_of_nat, Set.mem_iInter, Set.mem_iUnion] using hω
  filter_upwards [hbc] with ω hω
  filter_upwards [hω] with k hk
  simpa [E] using hk

end MaxEntryAndSparsity

section OperatorNormTransfer

/-- **Main entrywise truncation transfer theorem**: almost surely, the normalized Euclidean
operator-norm difference between the raw nested slice `nestedMatrixSlice X (p k) (n k)` and its
standardized truncated version `stdTruncMatrix X P (p k) (n k)` converges to `0`. -/
theorem ae_tendsto_l2_opNorm_nestedMatrixSlice_sub_stdTruncMatrix {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {p n : ℕ → ℕ} {c M₄ : ℝ}
    (hS : IsMarchenkoPasturSchedule p n c) (hn_mono : StrictMono n) (hM₄ : 0 < M₄)
    {X : Ω → ℕ × ℕ → ℝ} (hX : IsStandardizedFourthMomentIIDArray X P M₄) :
    ∀ᵐ ω ∂P, Tendsto (fun k ↦ ‖(Real.sqrt (n k : ℝ))⁻¹ •
        (nestedMatrixSlice X (p k) (n k) ω - stdTruncMatrix X P (p k) (n k) ω)‖)
      atTop (𝓝 0) := by
  set K : ℕ := Nat.ceil c + 1
  have hev_p : ∀ᶠ k in atTop, p k ≤ K * n k :=
    eventually_featureDim_le_ceil_add_one_mul hS
  have hstd_lim := tendsto_truncStd_one hX hS.sampleSize_pos hS.tendsto_sampleSize_atTop
  have hev_std_pos : ∀ᶠ k in atTop, 0 < truncStd X P (n k) :=
    hstd_lim.eventually (Ioi_mem_nhds zero_lt_one)
  have hconst_lim : Tendsto (fun k ↦ Real.sqrt (p k : ℝ) * |truncMean X P (n k)|) atTop (𝓝 0) := by
    have haux : Tendsto (fun k ↦ Real.sqrt (K : ℝ) * M₄ * ((n k : ℝ) ^ ((13 : ℝ) / 40))⁻¹)
        atTop (𝓝 0) := by
      have h1 : Tendsto (fun k ↦ (n k : ℝ) ^ ((13 : ℝ) / 40)) atTop atTop :=
        (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 13 / 40)).comp
          (tendsto_natCast_atTop_atTop.comp hS.tendsto_sampleSize_atTop)
      simpa [div_eq_mul_inv] using (tendsto_const_nhds (x := Real.sqrt (K : ℝ) * M₄)).div_atTop h1
    refine squeeze_zero_norm' ?_ haux
    filter_upwards [hev_p] with k hpK
    have hn_pos := hS.sampleSize_pos k
    have hN_pos : (0 : ℝ) < n k := Nat.cast_pos.mpr hn_pos
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (abs_nonneg _))]
    have hp_sqrt : Real.sqrt (p k : ℝ) ≤ Real.sqrt (K : ℝ) * (n k : ℝ) ^ ((1 : ℝ) / 2) := by
      rw [← Real.sqrt_eq_rpow, ← Real.sqrt_mul (Nat.cast_nonneg K)]
      exact Real.sqrt_le_sqrt (by exact_mod_cast hpK)
    have hL3 : (truncLevel (n k)) ^ 3 = (n k : ℝ) ^ ((33 : ℝ) / 40) := by
      rw [truncLevel_def, ← Real.rpow_natCast, ← Real.rpow_mul hN_pos.le]; norm_num
    calc Real.sqrt (p k : ℝ) * |truncMean X P (n k)|
        ≤ (Real.sqrt (K : ℝ) * (n k : ℝ) ^ ((1 : ℝ) / 2)) *
            (M₄ / (truncLevel (n k)) ^ 3) :=
          mul_le_mul hp_sqrt (abs_truncMean_le hX hn_pos) (abs_nonneg _) (by positivity)
      _ = Real.sqrt (K : ℝ) * M₄ * ((n k : ℝ) ^ ((1 : ℝ) / 2) / (n k : ℝ) ^ ((33 : ℝ) / 40)) := by
          rw [hL3]; ring
      _ = Real.sqrt (K : ℝ) * M₄ * ((n k : ℝ) ^ ((13 : ℝ) / 40))⁻¹ := by
          rw [← Real.rpow_sub hN_pos, ← Real.rpow_neg hN_pos.le]; congr 2; norm_num
  have hmax_all : ∀ᵐ ω ∂P, ∀ q : ℕ, ∀ᶠ k in atTop, ∀ (i : Fin (p k)) (j : Fin (n k)),
      |X ω (i.val, j.val)| ≤ ((q + 1 : ℕ) : ℝ)⁻¹ * Real.sqrt (n k : ℝ) :=
    ae_all_iff.mpr fun q ↦
      ae_eventually_abs_entry_le_mul_sqrt hS hX (inv_pos.mpr (Nat.cast_pos.mpr (Nat.succ_pos q)))
  have hsparse := ae_eventually_row_col_sparse_tail hS hn_mono hM₄ hX
  have hop := ae_eventually_l2_opNorm_stdTruncMatrix_le hS hn_mono hX
  filter_upwards [hmax_all, hsparse, hop] with ω hmax hsp hW_bd
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨q, hq⟩ : ∃ q : ℕ, (30 : ℝ) * ((q + 1 : ℕ) : ℝ)⁻¹ < ε / 3 := by
    obtain ⟨q, hq⟩ := exists_nat_gt (90 / ε)
    refine ⟨q, ?_⟩
    have hq1 : 90 / ε < ((q + 1 : ℕ) : ℝ) := hq.trans (by push_cast; linarith)
    have hpos : (0 : ℝ) < ((q + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos q)
    rw [← div_eq_mul_inv, div_lt_iff₀ hpos]
    have h1 : 90 < ((q + 1 : ℕ) : ℝ) * ε := (div_lt_iff₀ hε).mp hq1
    linarith
  have hev_const : ∀ᶠ k in atTop, Real.sqrt (p k : ℝ) * |truncMean X P (n k)| < ε / 3 :=
    hconst_lim.eventually (Iio_mem_nhds (by linarith))
  have hev_scale : ∀ᶠ k in atTop,
      |truncStd X P (n k) - 1| * Real.sqrt (32 * (K : ℝ)) < ε / 3 := by
    have hlim : Tendsto (fun k ↦ |truncStd X P (n k) - 1| * Real.sqrt (32 * (K : ℝ)))
        atTop (𝓝 0) := by
      have hdiff : Tendsto (fun k ↦ truncStd X P (n k) - 1) atTop (𝓝 0) := by
        simpa using hstd_lim.sub (tendsto_const_nhds (x := (1 : ℝ)))
      have hsub : Tendsto (fun k ↦ |truncStd X P (n k) - 1|) atTop (𝓝 0) := by
        simpa [Function.comp_def] using (continuous_abs.tendsto (0 : ℝ)).comp hdiff
      simpa using hsub.mul_const (Real.sqrt (32 * (K : ℝ)))
    exact hlim.eventually (Iio_mem_nhds (by linarith))
  have hev_all : ∀ᶠ k in atTop,
      ‖(Real.sqrt (n k : ℝ))⁻¹ •
        (nestedMatrixSlice X (p k) (n k) ω - stdTruncMatrix X P (p k) (n k) ω)‖ < ε := by
    filter_upwards [hmax q, hsp, hW_bd, hev_std_pos, hev_const, hev_scale] with
      k hmk hspk hWk hstd_pos hck hsk
    have hn_pos := hS.sampleSize_pos k
    have hsqrt_pos : 0 < Real.sqrt (n k : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn_pos)
    let T : Matrix (Fin (p k)) (Fin (n k)) ℝ :=
      Matrix.of fun i j ↦ (Real.sqrt (n k : ℝ))⁻¹ *
        (X ω (i.val, j.val) - truncEntry (truncLevel (n k)) (X ω (i.val, j.val)))
    let C : Matrix (Fin (p k)) (Fin (n k)) ℝ :=
      Matrix.of fun _ _ ↦ (Real.sqrt (n k : ℝ))⁻¹ * truncMean X P (n k)
    let S : Matrix (Fin (p k)) (Fin (n k)) ℝ :=
      (truncStd X P (n k) - 1) • ((Real.sqrt (n k : ℝ))⁻¹ • stdTruncMatrix X P (p k) (n k) ω)
    have hdecomp : (Real.sqrt (n k : ℝ))⁻¹ •
        (nestedMatrixSlice X (p k) (n k) ω - stdTruncMatrix X P (p k) (n k) ω) =
        T + C + S := by
      ext i j
      simp only [T, C, S, Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.of_apply,
        nestedMatrixSlice_apply, stdTruncMatrix_apply, stdTruncEntry_def, smul_eq_mul]
      field_simp [hstd_pos.ne']
      ring
    have hT_norm : ‖T‖ ≤ 29 * ((q + 1 : ℕ) : ℝ)⁻¹ := by
      refine Matrix.l2_opNorm_le_of_row_col_sum T (by positivity) (fun i ↦ ?_) (fun j ↦ ?_)
      · let Bad := Finset.univ.filter (fun j : Fin (n k) ↦
          truncLevel (n k) < |X ω (i.val, j.val)|)
        have hzero : ∀ j : Fin (n k), j ∉ Bad → |T i j| = 0 := fun j hj ↦ by
          have hle : |X ω (i.val, j.val)| ≤ truncLevel (n k) :=
            not_lt.mp fun hlt ↦ hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hlt⟩)
          simp only [T, Matrix.of_apply, truncEntry_def, hle, ↓reduceIte, sub_self, mul_zero,
            abs_zero]
        rw [← Finset.sum_subset (Finset.subset_univ Bad) (fun j _ hj ↦ hzero j hj)]
        calc ∑ j ∈ Bad, |T i j|
            ≤ ∑ _j ∈ Bad, ((q + 1 : ℕ) : ℝ)⁻¹ := by
              refine Finset.sum_le_sum fun j hj ↦ ?_
              have hgt : truncLevel (n k) < |X ω (i.val, j.val)| := (Finset.mem_filter.mp hj).2
              simp only [T, Matrix.of_apply, truncEntry_def, not_le.mpr hgt, ↓reduceIte, sub_zero,
                abs_mul, abs_inv, abs_of_pos hsqrt_pos]
              rw [inv_mul_le_iff₀ hsqrt_pos, mul_comm]
              exact hmk i j
          _ = (Bad.card : ℝ) * ((q + 1 : ℕ) : ℝ)⁻¹ := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ 29 * ((q + 1 : ℕ) : ℝ)⁻¹ :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast hspk.1 i) (by positivity)
      · let Bad := Finset.univ.filter (fun i : Fin (p k) ↦
          truncLevel (n k) < |X ω (i.val, j.val)|)
        have hzero : ∀ i : Fin (p k), i ∉ Bad → |T i j| = 0 := fun i hi ↦ by
          have hle : |X ω (i.val, j.val)| ≤ truncLevel (n k) :=
            not_lt.mp fun hlt ↦ hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hlt⟩)
          simp only [T, Matrix.of_apply, truncEntry_def, hle, ↓reduceIte, sub_self, mul_zero,
            abs_zero]
        rw [← Finset.sum_subset (Finset.subset_univ Bad) (fun i _ hi ↦ hzero i hi)]
        calc ∑ i ∈ Bad, |T i j|
            ≤ ∑ _i ∈ Bad, ((q + 1 : ℕ) : ℝ)⁻¹ := by
              refine Finset.sum_le_sum fun i hi ↦ ?_
              have hgt : truncLevel (n k) < |X ω (i.val, j.val)| := (Finset.mem_filter.mp hi).2
              simp only [T, Matrix.of_apply, truncEntry_def, not_le.mpr hgt, ↓reduceIte, sub_zero,
                abs_mul, abs_inv, abs_of_pos hsqrt_pos]
              rw [inv_mul_le_iff₀ hsqrt_pos, mul_comm]
              exact hmk i j
          _ = (Bad.card : ℝ) * ((q + 1 : ℕ) : ℝ)⁻¹ := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ 29 * ((q + 1 : ℕ) : ℝ)⁻¹ :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast hspk.2 j) (by positivity)
    have hC_norm : ‖C‖ ≤ Real.sqrt (p k : ℝ) * |truncMean X P (n k)| := by
      refine (Matrix.l2_opNorm_const_le _).trans_eq ?_
      rw [Real.sqrt_mul (Nat.cast_nonneg _), abs_mul, abs_inv, abs_of_pos hsqrt_pos]
      field_simp [hsqrt_pos.ne']
    have hS_norm : ‖S‖ ≤ |truncStd X P (n k) - 1| * Real.sqrt (32 * (K : ℝ)) := by
      dsimp only [S]
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left hWk (abs_nonneg _)
    have hq_nn : (0 : ℝ) ≤ ((q + 1 : ℕ) : ℝ)⁻¹ := by positivity
    have hT_lt : ‖T‖ < ε / 3 := by linarith
    have htri1 : ‖T + C + S‖ ≤ ‖T + C‖ + ‖S‖ := norm_add_le (T + C) S
    have htri2 : ‖T + C‖ ≤ ‖T‖ + ‖C‖ := norm_add_le T C
    rw [hdecomp]
    linarith
  obtain ⟨N, hN⟩ := eventually_atTop.mp hev_all
  refine ⟨N, fun k hk ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
  exact hN k hk

end OperatorNormTransfer

end ProbabilityTheory

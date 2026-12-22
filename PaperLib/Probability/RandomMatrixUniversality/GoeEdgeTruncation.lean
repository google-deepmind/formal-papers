module

public import PaperLib.Probability.RandomMatrixUniversality.WignerEnsemble
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Distributions.Gaussian.Real

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Edge Truncation, Two-Point Matching, and Order-1 Gaussian Divisibility

Foundations (under standard Lean axioms) for the truncation, matching, and Gaussian-divisibility
steps in real
symmetric Wigner soft-edge universality:
1. Truncation `H = H^{(1)} + D_N` at threshold `N^(-φ)` (`φ = ε / (4 (4 + ε))`) under uniform
   `(4 + ε)`-moments, with tail probability, mean-shift operator norm, entry bound, variance shift,
   asymptotic Wigner preservation, and uniform 4th/5th-moment bounds.
2. Exact 2-point bounded matching ensemble `twoPointEnsembleMeasure` (matching 1st/2nd/3rd moments
   off-diagonal and 1st/2nd on-diagonal) and matching Gaussian ensemble `gaussEnsembleMeasure`,
   including the exact GOE pushforward identity `gaussEnsembleMeasure_goe_map_eq`.
3. Diagonal adjustment `diagAdjVariance`, exact row-sum-1 rescaling `rescaledAdjVariance`, and
   order-1 Gaussian divisibility decomposition `baseDivVariance` with exact pushforward law.
-/

public section
noncomputable section

open Finset Function MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped BigOperators ENNReal Matrix Matrix.Norms.L2Operator NNReal
namespace ProbabilityTheory
/-! ### 1. Truncation `H → H^{(1)} + D_N` for `(4 + ε)`-moment Wigner matrices -/
/-- Truncation exponent `φ(ε) = ε / (4 (4 + ε))` for `(4 + ε)`-moment Wigner matrices. -/
def edgeTruncExp (ε : ℝ) : ℝ := ε / (4 * (4 + ε))
/-- Definitional expansion of `edgeTruncExp`. -/
theorem edgeTruncExp_def (ε : ℝ) : edgeTruncExp ε = ε / (4 * (4 + ε)) := (rfl)
/-- For `ε > 0`, `0 < edgeTruncExp ε`. -/
theorem edgeTruncExp_pos {ε : ℝ} (hε : 0 < ε) : 0 < edgeTruncExp ε := by
  rw [edgeTruncExp_def]; positivity
/-- For `ε > 0`, `edgeTruncExp ε < 1 / 4`. -/
theorem edgeTruncExp_lt_quarter {ε : ℝ} (hε : 0 < ε) : edgeTruncExp ε < 1 / 4 := by
  rw [edgeTruncExp_def, div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
/-- Key exponent identity `(1 / 2 - edgeTruncExp ε) * (4 + ε) = 2 + ε / 4`. -/
theorem edgeTruncExp_exponent_eq {ε : ℝ} (hε : 0 < ε) :
    (1 / 2 - edgeTruncExp ε) * (4 + ε) = 2 + ε / 4 := by
  rw [edgeTruncExp_def]; field_simp [show (4 : ℝ) + ε ≠ 0 by linarith]; ring
/-- Entrywise raw truncation of `H` at cutoff `N ^ (-φ)`. -/
def truncRawMatrix {Ω : Type*} {N : ℕ} (H : Ω → Matrix (Fin N) (Fin N) ℂ) (φ : ℝ) (ω : Ω) :
    Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun i j ↦ if ‖H ω i j‖ ≤ (N : ℝ) ^ (-φ) then H ω i j else 0
/-- Definitional expansion of `truncRawMatrix`. -/
theorem truncRawMatrix_def {Ω : Type*} {N : ℕ} (H : Ω → Matrix (Fin N) (Fin N) ℂ) (φ : ℝ)
    (ω : Ω) : truncRawMatrix H φ ω =
      Matrix.of fun i j ↦ if ‖H ω i j‖ ≤ (N : ℝ) ^ (-φ) then H ω i j else 0 := (rfl)
/-- Entry evaluation of `truncRawMatrix`. -/
@[simp] theorem truncRawMatrix_apply {Ω : Type*} {N : ℕ} (H : Ω → Matrix (Fin N) (Fin N) ℂ)
    (φ : ℝ) (ω : Ω) (i j : Fin N) :
    truncRawMatrix H φ ω i j = if ‖H ω i j‖ ≤ (N : ℝ) ^ (-φ) then H ω i j else 0 := (rfl)
/-- Deterministic mean-shift matrix `D_N(i, j) = E[truncRawMatrix H φ · i j]`. -/
def truncMeanShift {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    (H : Ω → Matrix (Fin N) (Fin N) ℂ) (P : Measure Ω) (φ : ℝ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun i j ↦ ∫ ω, truncRawMatrix H φ ω i j ∂P
/-- Definitional expansion of `truncMeanShift`. -/
theorem truncMeanShift_def {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    (H : Ω → Matrix (Fin N) (Fin N) ℂ) (P : Measure Ω) (φ : ℝ) :
    truncMeanShift H P φ = Matrix.of fun i j ↦ ∫ ω, truncRawMatrix H φ ω i j ∂P := (rfl)
/-- Entry evaluation of `truncMeanShift`. -/
@[simp] theorem truncMeanShift_apply {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    (H : Ω → Matrix (Fin N) (Fin N) ℂ) (P : Measure Ω) (φ : ℝ) (i j : Fin N) :
    truncMeanShift H P φ i j = ∫ ω, truncRawMatrix H φ ω i j ∂P := (rfl)
/-- Centered truncated Wigner matrix `H^{(1)} = truncRawMatrix H φ - truncMeanShift H P φ`. -/
def twTruncWigMat₁ {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    (H : Ω → Matrix (Fin N) (Fin N) ℂ) (P : Measure Ω) (φ : ℝ) (ω : Ω) :
    Matrix (Fin N) (Fin N) ℂ :=
  truncRawMatrix H φ ω - truncMeanShift H P φ
/-- Definitional expansion of `twTruncWigMat₁`. -/
theorem twTruncWigMat_def₁ {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    (H : Ω → Matrix (Fin N) (Fin N) ℂ) (P : Measure Ω) (φ : ℝ) (ω : Ω) :
    twTruncWigMat₁ H P φ ω = truncRawMatrix H φ ω - truncMeanShift H P φ := (rfl)
/-- Entry evaluation of `twTruncWigMat₁`. -/
@[simp] theorem truncWignerMatrix_apply {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    (H : Ω → Matrix (Fin N) (Fin N) ℂ) (P : Measure Ω) (φ : ℝ) (ω : Ω) (i j : Fin N) :
    twTruncWigMat₁ H P φ ω i j = truncRawMatrix H φ ω i j - truncMeanShift H P φ i j := (rfl)
section TruncationHelpers
private lemma measurable_truncRawEntry {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    {H : Ω → Matrix (Fin N) (Fin N) ℂ} (hmeas : ∀ i j, Measurable fun ω ↦ H ω i j)
    (φ : ℝ) (i j : Fin N) : Measurable fun ω ↦ truncRawMatrix H φ ω i j :=
  Measurable.ite (measurableSet_le (hmeas i j).norm measurable_const) (hmeas i j) measurable_const
private lemma norm_truncRawMatrix_le {Ω : Type*} {N : ℕ} (H : Ω → Matrix (Fin N) (Fin N) ℂ)
    (φ : ℝ) (ω : Ω) (i j : Fin N) : ‖truncRawMatrix H φ ω i j‖ ≤ (N : ℝ) ^ (-φ) := by
  rw [truncRawMatrix_apply]; split_ifs with h
  · exact h
  · rw [norm_zero]; exact Real.rpow_nonneg (Nat.cast_nonneg N) _
private lemma norm_truncRawMatrix_le_orig {Ω : Type*} {N : ℕ} (H : Ω → Matrix (Fin N) (Fin N) ℂ)
    (φ : ℝ) (ω : Ω) (i j : Fin N) : ‖truncRawMatrix H φ ω i j‖ ≤ ‖H ω i j‖ := by
  rw [truncRawMatrix_apply]; split_ifs
  · exact le_rfl
  · rw [norm_zero]; exact norm_nonneg _
private lemma variance_truncWignerMatrix_eq {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P] {H : Ω → Matrix (Fin N) (Fin N) ℂ}
    (hmeas : ∀ i j, Measurable fun ω ↦ H ω i j) (φ : ℝ) (i j : Fin N) :
    ∫ ω, ‖twTruncWigMat₁ H P φ ω i j‖ ^ 2 ∂P =
      ∫ ω, ‖truncRawMatrix H φ ω i j‖ ^ 2 ∂P - ‖truncMeanShift H P φ i j‖ ^ 2 := by
  let Y : Ω → ℂ := fun ω ↦ truncRawMatrix H φ ω i j
  let μ : ℂ := truncMeanShift H P φ i j
  have hYmeas : Measurable Y := measurable_truncRawEntry hmeas φ i j
  have hYint : Integrable Y P := Integrable.of_bound hYmeas.aestronglyMeasurable
    ((N : ℝ) ^ (-φ)) (.of_forall fun ω ↦ norm_truncRawMatrix_le H φ ω i j)
  have hYsq : Integrable (fun ω ↦ ‖Y ω‖ ^ 2) P :=
    Integrable.of_bound (hYmeas.norm.pow_const 2).aestronglyMeasurable (((N : ℝ) ^ (-φ)) ^ 2)
      (.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (norm_nonneg _) (norm_truncRawMatrix_le H φ ω i j) 2)
  have hpt (ω : Ω) : ‖twTruncWigMat₁ H P φ ω i j‖ ^ 2 =
      (‖Y ω‖ ^ 2 - 2 * Complex.reCLM (star μ * Y ω)) + ‖μ‖ ^ 2 := by
    change ‖Y ω - μ‖ ^ 2 = _
    have h := norm_sub_sq (𝕜 := ℝ) (Y ω) μ
    simpa [Complex.reCLM_apply, RCLike.inner_apply, Complex.mul_re, mul_comm, sq] using h
  have hcr : Integrable (fun ω ↦ 2 * Complex.reCLM (star μ * Y ω)) P :=
    (Complex.reCLM.integrable_comp (hYint.const_mul (star μ))).const_mul 2
  have hcr_eq : ∫ ω, 2 * Complex.reCLM (star μ * Y ω) ∂P = 2 * ‖μ‖ ^ 2 := by
    rw [integral_const_mul, Complex.reCLM.integral_comp_comm (hYint.const_mul (star μ)),
      integral_const_mul, Complex.reCLM_apply]
    change 2 * (star μ * μ).re = 2 * ‖μ‖ ^ 2
    rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
  simp_rw [hpt]
  rw [integral_add (f := fun ω ↦ ‖Y ω‖ ^ 2 - 2 * Complex.reCLM (star μ * Y ω))
      (g := fun _ ↦ ‖μ‖ ^ 2) (hYsq.sub hcr) (integrable_const _),
    integral_sub hYsq hcr, hcr_eq, integral_const, probReal_univ, one_smul]; ring
private lemma integrable_norm_entry_rpow {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P] {H : Ω → Matrix (Fin N) (Fin N) ℂ} {ε M : ℝ}
    (hN : 1 ≤ N) (hε : 0 < ε) (i j : Fin N)
    (hmem : MemLp (fun ω ↦ ((Real.sqrt N : ℝ) : ℂ) * H ω i j) (ENNReal.ofReal (4 + ε)) P)
    (hmom : ∫ ω, ‖((Real.sqrt N : ℝ) : ℂ) * H ω i j‖ ^ (4 + ε) ∂P ≤ M) :
    Integrable (fun ω ↦ ‖H ω i j‖ ^ (4 + ε)) P ∧
      ∫ ω, ‖H ω i j‖ ^ (4 + ε) ∂P ≤ M * (N : ℝ) ^ (-(4 + ε) / 2) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hspos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hNpos
  have hint_sc : Integrable (fun ω ↦ ‖((Real.sqrt N : ℝ) : ℂ) * H ω i j‖ ^ (4 + ε)) P := by
    simpa [ENNReal.toReal_ofReal (by linarith : (0 : ℝ) ≤ 4 + ε)] using hmem.integrable_norm_rpow'
  have hscale (ω : Ω) : ‖H ω i j‖ ^ (4 + ε) =
      (N : ℝ) ^ (-(4 + ε) / 2) * ‖((Real.sqrt N : ℝ) : ℂ) * H ω i j‖ ^ (4 + ε) := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hspos.le,
      Real.mul_rpow hspos.le (norm_nonneg _), ← mul_assoc, Real.sqrt_eq_rpow,
      ← Real.rpow_mul hNpos.le, ← Real.rpow_add hNpos]
    have h0 : -(4 + ε) / 2 + 1 / 2 * (4 + ε) = 0 := by ring
    rw [h0, Real.rpow_zero, one_mul]
  refine ⟨by simp_rw [hscale]; exact hint_sc.const_mul _, ?_⟩
  simp_rw [hscale]; rw [integral_const_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right hmom (Real.rpow_nonneg hNpos.le _)
/-- Master tail-moment bound on `{ω | N ^ (-φ) < ‖H ω i j‖}` for any `p ≤ 4 + ε`. -/
private lemma setIntegral_norm_rpow_gt_le {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P] {H : Ω → Matrix (Fin N) (Fin N) ℂ} {ε M p : ℝ}
    (hN : 1 ≤ N) (hε : 0 < ε) (hp : p ≤ 4 + ε) (i j : Fin N)
    (hmeas : Measurable fun ω ↦ H ω i j)
    (hmem : MemLp (fun ω ↦ ((Real.sqrt N : ℝ) : ℂ) * H ω i j) (ENNReal.ofReal (4 + ε)) P)
    (hmom : ∫ ω, ‖((Real.sqrt N : ℝ) : ℂ) * H ω i j‖ ^ (4 + ε) ∂P ≤ M) :
    ∫ ω in {ω | (N : ℝ) ^ (-edgeTruncExp ε) < ‖H ω i j‖}, ‖H ω i j‖ ^ p ∂P ≤
      M * (N : ℝ) ^ (-2 - ε / 4 - p * edgeTruncExp ε) := by
  let φ := edgeTruncExp ε
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  obtain ⟨hint, hbd⟩ := integrable_norm_entry_rpow hN hε i j hmem hmom
  have hS : MeasurableSet {ω | (N : ℝ) ^ (-φ) < ‖H ω i j‖} :=
    measurableSet_lt measurable_const hmeas.norm
  let C := (N : ℝ) ^ (φ * (4 + ε - p))
  have hpt : ∀ ω ∈ {ω | (N : ℝ) ^ (-φ) < ‖H ω i j‖},
      ‖H ω i j‖ ^ p ≤ C * ‖H ω i j‖ ^ (4 + ε) := fun ω hω ↦ by
    simp only [mem_ofPred_eq] at hω
    have hxpos : 0 < ‖H ω i j‖ := lt_trans (Real.rpow_pos_of_pos hNpos _) hω
    have h1 : (1 : ℝ) ≤ (N : ℝ) ^ (φ * (4 + ε - p)) * ‖H ω i j‖ ^ (4 + ε - p) := by
      have hmul : (1 : ℝ) ≤ (N : ℝ) ^ φ * ‖H ω i j‖ := by
        have := mul_le_mul_of_nonneg_left hω.le (Real.rpow_nonneg hNpos.le φ)
        rwa [← Real.rpow_add hNpos, add_neg_cancel, Real.rpow_zero] at this
      have hpow := Real.rpow_le_rpow zero_le_one hmul (sub_nonneg.mpr hp)
      rwa [Real.one_rpow, Real.mul_rpow (Real.rpow_nonneg hNpos.le φ) hxpos.le,
        ← Real.rpow_mul hNpos.le] at hpow
    calc ‖H ω i j‖ ^ p = 1 * ‖H ω i j‖ ^ p := (one_mul _).symm
      _ ≤ (C * ‖H ω i j‖ ^ (4 + ε - p)) * ‖H ω i j‖ ^ p :=
          mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hxpos.le p)
      _ = C * ‖H ω i j‖ ^ (4 + ε) := by rw [mul_assoc, ← Real.rpow_add hxpos, sub_add_cancel]
  have hle : ∫ ω in {ω | (N : ℝ) ^ (-φ) < ‖H ω i j‖}, ‖H ω i j‖ ^ p ∂P ≤
      ∫ ω, C * ‖H ω i j‖ ^ (4 + ε) ∂P := by
    calc ∫ ω in {ω | (N : ℝ) ^ (-φ) < ‖H ω i j‖}, ‖H ω i j‖ ^ p ∂P
        ≤ ∫ ω in {ω | (N : ℝ) ^ (-φ) < ‖H ω i j‖}, C * ‖H ω i j‖ ^ (4 + ε) ∂P := by
          refine setIntegral_mono_on ?_ (hint.const_mul C).integrableOn hS hpt
          refine (hint.const_mul C).integrableOn.mono'
            (hmeas.norm.pow_const p).aestronglyMeasurable ?_
          filter_upwards [ae_restrict_mem hS] with ω hω
          rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]; exact hpt ω hω
      _ ≤ ∫ ω, C * ‖H ω i j‖ ^ (4 + ε) ∂P :=
          setIntegral_le_integral (hint.const_mul C) (.of_forall fun _ ↦ by positivity)
  refine hle.trans ?_
  rw [integral_const_mul]
  refine (mul_le_mul_of_nonneg_left hbd (by positivity)).trans_eq ?_
  rw [mul_left_comm, ← Real.rpow_add hNpos]
  congr 2; dsimp only [φ]; rw [edgeTruncExp_def]
  field_simp [show (4 : ℝ) + ε ≠ 0 by linarith]; ring
private lemma l2_opNorm_le_card_mul_entry_bound {N : ℕ} {A : Matrix (Fin N) (Fin N) ℂ} {C : ℝ}
    (hC : 0 ≤ C) (hA : ∀ i j, ‖A i j‖ ≤ C) : ‖A‖ ≤ (N : ℝ) * C := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_
  rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq (mul_nonneg (by positivity) (norm_nonneg x))]
  refine Real.sqrt_le_sqrt ?_
  rw [EuclideanSpace.norm_sq_eq, mul_pow, EuclideanSpace.norm_sq_eq]
  have hrow (i : Fin N) : ‖(Matrix.toEuclideanLin A x).ofLp i‖ ^ 2 ≤
      (N : ℝ) * C ^ 2 * ∑ j : Fin N, ‖x.ofLp j‖ ^ 2 := by
    have h1 : ‖(Matrix.toEuclideanLin A x).ofLp i‖ ≤ C * ∑ j : Fin N, ‖x.ofLp j‖ := by
      change ‖(A.mulVec x.ofLp) i‖ ≤ _
      rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
      exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ by
        rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hA i j) (norm_nonneg _))
    have hcs : (∑ j : Fin N, ‖x.ofLp j‖) ^ 2 ≤ (N : ℝ) * ∑ j : Fin N, ‖x.ofLp j‖ ^ 2 := by
      have := _root_.sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin N)))
        (f := fun j ↦ ‖x.ofLp j‖)
      simpa [Finset.card_univ, Fintype.card_fin] using this
    calc ‖(Matrix.toEuclideanLin A x).ofLp i‖ ^ 2
        ≤ (C * ∑ j : Fin N, ‖x.ofLp j‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      _ = C ^ 2 * (∑ j : Fin N, ‖x.ofLp j‖) ^ 2 := mul_pow _ _ _
      _ ≤ C ^ 2 * ((N : ℝ) * ∑ j : Fin N, ‖x.ofLp j‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hcs (sq_nonneg C)
      _ = (N : ℝ) * C ^ 2 * ∑ j : Fin N, ‖x.ofLp j‖ ^ 2 := by ring
  calc ∑ i : Fin N, ‖(Matrix.toEuclideanLin A x).ofLp i‖ ^ 2
      ≤ ∑ _i : Fin N, ((N : ℝ) * C ^ 2 * ∑ j : Fin N, ‖x.ofLp j‖ ^ 2) :=
        Finset.sum_le_sum fun i _ ↦ hrow i
    _ = ((N : ℝ) * C) ^ 2 * ∑ j : Fin N, ‖x.ofLp j‖ ^ 2 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
end TruncationHelpers
/-- **Tail probability of raw truncation**: `P(H ≠ H_raw) ≤ M * N^(-ε / 4)`. -/
theorem measureReal_ne_truncRawMatrix_le {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    {P : Measure Ω} {H : Ω → Matrix (Fin N) (Fin N) ℂ} {c₁ c₂ c₃ ε M : ℝ}
    (hN : 1 ≤ N) (hW : IsAsymptoticWignerMatrix H P c₁ c₂ c₃) (hε : 0 < ε)
    (hmem : ∀ i j, MemLp (fun ω ↦ ((Real.sqrt N : ℝ) : ℂ) * H ω i j) (ENNReal.ofReal (4 + ε)) P)
    (hmom : ∀ i j, ∫ ω, ‖((Real.sqrt N : ℝ) : ℂ) * H ω i j‖ ^ (4 + ε) ∂P ≤ M) :
    P.real {ω | H ω ≠ truncRawMatrix H (edgeTruncExp ε) ω} ≤ M * (N : ℝ) ^ (-ε / 4) := by
  obtain ⟨_, _, _, _, hmeas, hindep, _, _, _, _, _⟩ :=
    (isAsymptoticWignerMatrix_def H P c₁ c₂ c₃).mp hW
  have _ : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  let φ := edgeTruncExp ε
  have hsub : {ω | H ω ≠ truncRawMatrix H φ ω} ⊆
      ⋃ p ∈ (Finset.univ : Finset (Fin N × Fin N)), {ω | (N : ℝ) ^ (-φ) < ‖H ω p.1 p.2‖} := by
    intro ω hω; simp only [mem_ofPred_eq, ne_eq] at hω
    by_contra hall
    have hall' (i j : Fin N) : ‖H ω i j‖ ≤ (N : ℝ) ^ (-φ) :=
      not_lt.mp fun hlt ↦ hall (Set.mem_biUnion (Finset.mem_univ (i, j)) hlt)
    exact hω (Matrix.ext fun i j ↦ by rw [truncRawMatrix_apply, ite_eq_left (hall' i j)])
  have hentry (p : Fin N × Fin N) :
      P.real {ω | (N : ℝ) ^ (-φ) < ‖H ω p.1 p.2‖} ≤ M * (N : ℝ) ^ (-2 - ε / 4) := by
    have h0 := setIntegral_norm_rpow_gt_le hN hε (by linarith : (0 : ℝ) ≤ 4 + ε) p.1 p.2
      (hmeas p.1 p.2) (hmem p.1 p.2) (hmom p.1 p.2)
    simpa [Real.rpow_zero, measureReal_def] using h0
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  calc P.real {ω | H ω ≠ truncRawMatrix H φ ω}
      ≤ P.real (⋃ p ∈ (Finset.univ : Finset (Fin N × Fin N)),
          {ω | (N : ℝ) ^ (-φ) < ‖H ω p.1 p.2‖}) := measureReal_mono hsub (measure_ne_top P _)
    _ ≤ ∑ p : Fin N × Fin N, P.real {ω | (N : ℝ) ^ (-φ) < ‖H ω p.1 p.2‖} :=
        measureReal_biUnion_finset_le _ _
    _ ≤ ∑ _p : Fin N × Fin N, M * (N : ℝ) ^ (-2 - ε / 4) := Finset.sum_le_sum fun p _ ↦ hentry p
    _ = M * (N : ℝ) ^ (-ε / 4) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
        push_cast; rw [show (N : ℝ) * (N : ℝ) * (M * (N : ℝ) ^ (-2 - ε / 4)) =
          M * ((N : ℝ) ^ (2 : ℝ) * (N : ℝ) ^ (-2 - ε / 4)) by
            rw [Real.rpow_two]; ring, ← Real.rpow_add hNpos]
        congr 2; ring
/-- **Entrywise mean-shift bound**: `‖D_N(i, j)‖ ≤ M * N^(-2 - ε/4 - φ)`. -/
theorem norm_truncMeanShift_le {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    {P : Measure Ω} {H : Ω → Matrix (Fin N) (Fin N) ℂ} {c₁ c₂ c₃ ε M : ℝ}
    (hN : 1 ≤ N) (hW : IsAsymptoticWignerMatrix H P c₁ c₂ c₃) (hε : 0 < ε)
    (hmem : ∀ i j, MemLp (fun ω ↦ ((Real.sqrt N : ℝ) : ℂ) * H ω i j) (ENNReal.ofReal (4 + ε)) P)
    (hmom : ∀ i j, ∫ ω, ‖((Real.sqrt N : ℝ) : ℂ) * H ω i j‖ ^ (4 + ε) ∂P ≤ M) (i j : Fin N) :
    ‖truncMeanShift H P (edgeTruncExp ε) i j‖ ≤
      M * (N : ℝ) ^ (-2 - ε / 4 - edgeTruncExp ε) := by
  obtain ⟨_, _, _, _, hmeas, hindep, hlp2, hmean, _, _, _⟩ :=
    (isAsymptoticWignerMatrix_def H P c₁ c₂ c₃).mp hW
  have _ : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  let φ := edgeTruncExp ε
  let S := {ω | (N : ℝ) ^ (-φ) < ‖H ω i j‖}
  have hS : MeasurableSet S := measurableSet_lt measurable_const (hmeas i j).norm
  have hintH : Integrable (fun ω ↦ H ω i j) P := (hlp2 i j).integrable one_le_two
  have hsplit : ∫ ω, truncRawMatrix H φ ω i j ∂P = -∫ ω in S, H ω i j ∂P := by
    have hadd := integral_add_compl hS hintH
    rw [hmean i j] at hadd
    have hcompl : ∫ ω in Sᶜ, H ω i j ∂P = ∫ ω, truncRawMatrix H φ ω i j ∂P := by
      rw [← integral_indicator hS.compl]
      refine integral_congr_ae (.of_forall fun ω ↦ ?_)
      simp only [Set.indicator, S, mem_compl_iff, mem_ofPred_eq, not_lt, truncRawMatrix_apply]
    rw [hcompl] at hadd; exact eq_neg_of_add_eq_zero_right hadd
  rw [truncMeanShift_apply, hsplit, norm_neg]
  refine (norm_integral_le_integral_norm _).trans ?_
  have h1 := setIntegral_norm_rpow_gt_le hN hε (by linarith : (1 : ℝ) ≤ 4 + ε) i j (hmeas i j)
    (hmem i j) (hmom i j)
  simpa [Real.rpow_one, one_mul] using h1
/-- **Operator-norm mean-shift bound**: `‖D_N‖ ≤ M * N^(-1 - ε/4 - φ)`. -/
theorem l2_opNorm_truncMeanShift_le {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    {P : Measure Ω} {H : Ω → Matrix (Fin N) (Fin N) ℂ} {c₁ c₂ c₃ ε M : ℝ}
    (hN : 1 ≤ N) (hW : IsAsymptoticWignerMatrix H P c₁ c₂ c₃) (hε : 0 < ε) (hM : 0 < M)
    (hmem : ∀ i j, MemLp (fun ω ↦ ((Real.sqrt N : ℝ) : ℂ) * H ω i j) (ENNReal.ofReal (4 + ε)) P)
    (hmom : ∀ i j, ∫ ω, ‖((Real.sqrt N : ℝ) : ℂ) * H ω i j‖ ^ (4 + ε) ∂P ≤ M) :
    ‖truncMeanShift H P (edgeTruncExp ε)‖ ≤
      M * (N : ℝ) ^ (-1 - ε / 4 - edgeTruncExp ε) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  refine (l2_opNorm_le_card_mul_entry_bound (by positivity)
    (norm_truncMeanShift_le hN hW hε hmem hmom)).trans_eq ?_
  rw [show (N : ℝ) * (M * (N : ℝ) ^ (-2 - ε / 4 - edgeTruncExp ε)) =
    M * ((N : ℝ) ^ (1 : ℝ) * (N : ℝ) ^ (-2 - ε / 4 - edgeTruncExp ε)) by
      rw [Real.rpow_one]; ring, ← Real.rpow_add hNpos]
  congr 2; ring
/-- **Deterministic entry bound for centered truncated matrix**: `‖H^{(1)}_{ij}‖ ≤ 2 N^(-φ)`
whenever `M * N^(-2 - ε/4) ≤ 1`. -/
theorem norm_truncWignerMatrix_le {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    {P : Measure Ω} {H : Ω → Matrix (Fin N) (Fin N) ℂ} {c₁ c₂ c₃ ε M : ℝ}
    (hN : 1 ≤ N) (hW : IsAsymptoticWignerMatrix H P c₁ c₂ c₃) (hε : 0 < ε)
    (hmem : ∀ i j, MemLp (fun ω ↦ ((Real.sqrt N : ℝ) : ℂ) * H ω i j) (ENNReal.ofReal (4 + ε)) P)
    (hmom : ∀ i j, ∫ ω, ‖((Real.sqrt N : ℝ) : ℂ) * H ω i j‖ ^ (4 + ε) ∂P ≤ M)
    (hMN : M * (N : ℝ) ^ (-2 - ε / 4) ≤ 1) (ω : Ω) (i j : Fin N) :
    ‖twTruncWigMat₁ H P (edgeTruncExp ε) ω i j‖ ≤ 2 * (N : ℝ) ^ (-edgeTruncExp ε) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  let φ := edgeTruncExp ε
  have hshift : ‖truncMeanShift H P φ i j‖ ≤ (N : ℝ) ^ (-φ) := by
    refine (norm_truncMeanShift_le hN hW hε hmem hmom i j).trans ?_
    rw [show -2 - ε / 4 - φ = (-2 - ε / 4) + (-φ) by ring, Real.rpow_add hNpos, ← mul_assoc]
    exact mul_le_of_le_one_left (Real.rpow_nonneg hNpos.le _) hMN
  calc ‖twTruncWigMat₁ H P φ ω i j‖
      ≤ ‖truncRawMatrix H φ ω i j‖ + ‖truncMeanShift H P φ i j‖ := norm_sub_le _ _
    _ ≤ (N : ℝ) ^ (-φ) + (N : ℝ) ^ (-φ) := add_le_add (norm_truncRawMatrix_le H φ ω i j) hshift
    _ = 2 * (N : ℝ) ^ (-φ) := (two_mul _).symm
/-- **Variance shift bound**:
`|E[‖H^{(1)}_{ij}‖²] - E[‖H_{ij}‖²]| ≤ 2 M N^(-2 - ε/4 - 2φ)` whenever `M * N^(-2 - ε/4) ≤ 1`. -/
theorem abs_variance_truncWignerMatrix_sub_le {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    {P : Measure Ω} {H : Ω → Matrix (Fin N) (Fin N) ℂ} {c₁ c₂ c₃ ε M : ℝ}
    (hN : 1 ≤ N) (hW : IsAsymptoticWignerMatrix H P c₁ c₂ c₃) (hε : 0 < ε) (hM : 0 < M)
    (hmem : ∀ i j, MemLp (fun ω ↦ ((Real.sqrt N : ℝ) : ℂ) * H ω i j) (ENNReal.ofReal (4 + ε)) P)
    (hmom : ∀ i j, ∫ ω, ‖((Real.sqrt N : ℝ) : ℂ) * H ω i j‖ ^ (4 + ε) ∂P ≤ M)
    (hMN : M * (N : ℝ) ^ (-2 - ε / 4) ≤ 1) (i j : Fin N) :
    |∫ ω, ‖twTruncWigMat₁ H P (edgeTruncExp ε) ω i j‖ ^ 2 ∂P -
        ∫ ω, ‖H ω i j‖ ^ 2 ∂P| ≤
      2 * M * (N : ℝ) ^ (-2 - ε / 4 - 2 * edgeTruncExp ε) := by
  obtain ⟨_, _, _, _, hmeas, hindep, hlp2, _, _, _, _⟩ :=
    (isAsymptoticWignerMatrix_def H P c₁ c₂ c₃).mp hW
  have _ : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  let φ := edgeTruncExp ε
  let S := {ω | (N : ℝ) ^ (-φ) < ‖H ω i j‖}
  have hS : MeasurableSet S := measurableSet_lt measurable_const (hmeas i j).norm
  have hHsq_int : Integrable (fun ω ↦ ‖H ω i j‖ ^ 2) P := (hlp2 i j).norm.integrable_sq
  have htail_eq : ∫ ω, ‖H ω i j‖ ^ 2 ∂P - ∫ ω, ‖truncRawMatrix H φ ω i j‖ ^ 2 ∂P =
      ∫ ω in S, ‖H ω i j‖ ^ 2 ∂P := by
    have hadd := integral_add_compl hS hHsq_int
    have hcompl : ∫ ω in Sᶜ, ‖H ω i j‖ ^ 2 ∂P = ∫ ω, ‖truncRawMatrix H φ ω i j‖ ^ 2 ∂P := by
      rw [← integral_indicator hS.compl]
      refine integral_congr_ae (.of_forall fun ω ↦ ?_)
      simp only [Set.indicator, S, mem_compl_iff, mem_ofPred_eq, not_lt, truncRawMatrix_apply]
      split_ifs <;> simp
    linarith
  have hdiff_eq : ∫ ω, ‖twTruncWigMat₁ H P φ ω i j‖ ^ 2 ∂P - ∫ ω, ‖H ω i j‖ ^ 2 ∂P =
      -(∫ ω in S, ‖H ω i j‖ ^ 2 ∂P + ‖truncMeanShift H P φ i j‖ ^ 2) := by
    rw [variance_truncWignerMatrix_eq hmeas φ i j]; linarith
  have htail_nn : 0 ≤ ∫ ω in S, ‖H ω i j‖ ^ 2 ∂P := setIntegral_nonneg hS fun _ _ ↦ sq_nonneg _
  rw [hdiff_eq, abs_neg, abs_of_nonneg (add_nonneg htail_nn (sq_nonneg _))]
  have htail_bd : ∫ ω in S, ‖H ω i j‖ ^ 2 ∂P ≤ M * (N : ℝ) ^ (-2 - ε / 4 - 2 * φ) := by
    simpa [Real.rpow_two] using
      setIntegral_norm_rpow_gt_le hN hε (by linarith : (2 : ℝ) ≤ 4 + ε) i j (hmeas i j)
        (hmem i j) (hmom i j)
  have hmu_bd : ‖truncMeanShift H P φ i j‖ ^ 2 ≤ M * (N : ℝ) ^ (-2 - ε / 4 - 2 * φ) := by
    have h1 := norm_truncMeanShift_le hN hW hε hmem hmom i j
    have h2 : (M * (N : ℝ) ^ (-2 - ε / 4 - φ)) ^ 2 =
        (M * (N : ℝ) ^ (-2 - ε / 4)) * (M * (N : ℝ) ^ (-2 - ε / 4 - 2 * φ)) := by
      rw [mul_pow, ← Real.rpow_natCast ((N : ℝ) ^ _) 2, ← Real.rpow_mul hNpos.le,
        show M ^ 2 * (N : ℝ) ^ ((-2 - ε / 4 - φ) * (2 : ℕ)) =
          M * M * (N : ℝ) ^ ((-2 - ε / 4) + (-2 - ε / 4 - 2 * φ)) by push_cast; ring_nf,
        Real.rpow_add hNpos]; ring
    exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans
      (h2 ▸ mul_le_of_le_one_left (by positivity) hMN)
  linarith
/-- Real symmetry is preserved by `twTruncWigMat₁`. -/
theorem isRealSymmetricEnsemble_truncWignerMatrix {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    {P : Measure Ω} {H : Ω → Matrix (Fin N) (Fin N) ℂ} (hsym : IsRealSymmetricEnsemble H)
    (φ : ℝ) : IsRealSymmetricEnsemble (twTruncWigMat₁ H P φ) := by
  rw [isRealSymmetricEnsemble_def] at hsym ⊢
  intro ω i j
  have hraw (ω' : Ω) : (truncRawMatrix H φ ω' i j).im = 0 := by
    rw [truncRawMatrix_apply]; split_ifs
    · exact hsym ω' i j
    · simp
  have him_shift : (truncMeanShift H P φ i j).im = 0 := by
    rw [truncMeanShift_apply]
    by_cases hint : Integrable (fun ω' ↦ truncRawMatrix H φ ω' i j) P
    · rw [← Complex.imCLM_apply, ← Complex.imCLM.integral_comp_comm hint]
      simp_rw [Complex.imCLM_apply, hraw]; simp
    · rw [integral_undef hint]; simp
  rw [truncWignerMatrix_apply, Complex.sub_im, hraw ω, him_shift, sub_self]
/-- **Asymptotic Wigner preservation under truncation**: for sufficiently large `N` (depending
only on `c₁, c₂, c₃, ε, M`), `twTruncWigMat₁ H P (edgeTruncExp ε)` is an asymptotic Wigner
matrix with parameters `(c₁ / 2, c₂, c₃ + 1)` and is real symmetric. -/
theorem isAsymptoticWignerMatrix_truncWignerMatrix {c₁ c₂ c₃ ε M : ℝ}
    (hc₁ : 0 < c₁) (hc₁₂ : c₁ ≤ c₂) (hc₃ : 0 ≤ c₃) (hε : 0 < ε) (hM : 0 < M) :
    ∃ N₀ : ℕ, ∀ {N : ℕ}, N₀ ≤ N →
      ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {H : Ω → Matrix (Fin N) (Fin N) ℂ},
        IsAsymptoticWignerMatrix H P c₁ c₂ c₃ → IsRealSymmetricEnsemble H →
        (∀ i j, MemLp (fun ω ↦ ((Real.sqrt N : ℝ) : ℂ) * H ω i j)
          (ENNReal.ofReal (4 + ε)) P) →
        (∀ i j, ∫ ω, ‖((Real.sqrt N : ℝ) : ℂ) * H ω i j‖ ^ (4 + ε) ∂P ≤ M) →
        IsAsymptoticWignerMatrix (twTruncWigMat₁ H P (edgeTruncExp ε)) P
          (c₁ / 2) c₂ (c₃ + 1) ∧
          IsRealSymmetricEnsemble (twTruncWigMat₁ H P (edgeTruncExp ε)) := by
  let φ := edgeTruncExp ε
  have hφ : 0 < φ := edgeTruncExp_pos hε
  have hpow_ev : ∀ᶠ x : ℝ in Filter.atTop,
      2 * M * x ^ (-(ε / 4 + 2 * φ)) ≤ min 1 (c₁ / 2) := by
    filter_upwards [(tendsto_rpow_neg_atTop (by positivity : 0 < ε / 4 + 2 * φ)).eventually
      (Iic_mem_nhds (by positivity : (0 : ℝ) < min 1 (c₁ / 2) / (2 * M)))] with x hx
    exact (le_div_iff₀' (by positivity)).mp hx
  obtain ⟨X₀, hX₀⟩ := Filter.eventually_atTop.mp (hpow_ev.and (Filter.eventually_ge_atTop (1 : ℝ)))
  refine ⟨max 1 (Nat.ceil X₀), fun {N} hN {Ω} _ {P} {H} hW hsym hmem hmom ↦ ?_⟩
  refine ⟨?_, isRealSymmetricEnsemble_truncWignerMatrix hsym φ⟩
  obtain ⟨_, _, _, hherm, hmeas, hindep, hlp2, _, hrow, hvar_lb, hvar_ub⟩ :=
    (isAsymptoticWignerMatrix_def H P c₁ c₂ c₃).mp hW
  have _ : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  have hN1 : 1 ≤ N := le_trans (le_max_left _ _) hN
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
  have hNX : X₀ ≤ (N : ℝ) :=
    le_trans (Nat.le_ceil X₀) (by exact_mod_cast le_trans (le_max_right _ _) hN)
  have hbdN : 2 * M * (N : ℝ) ^ (-(ε / 4 + 2 * φ)) ≤ min 1 (c₁ / 2) := (hX₀ (N : ℝ) hNX).1
  have hNge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
  have hMN : M * (N : ℝ) ^ (-2 - ε / 4) ≤ 1 := by
    have hle_exp : (N : ℝ) ^ (-2 - ε / 4) ≤ (N : ℝ) ^ (-(ε / 4 + 2 * φ)) :=
      Real.rpow_le_rpow_of_exponent_le hNge1 (by linarith [edgeTruncExp_lt_quarter hε])
    have h1 := hbdN.trans (min_le_left _ _)
    nlinarith [mul_le_mul_of_nonneg_left hle_exp hM.le, Real.rpow_nonneg hNpos.le (-2 - ε / 4)]
  have hsym_raw (ω : Ω) (i j : Fin N) :
      star (truncRawMatrix H φ ω j i) = truncRawMatrix H φ ω i j := by
    have hji : star (H ω j i) = H ω i j := congr_fun (congr_fun (hherm ω) i) j
    have hn : ‖H ω j i‖ = ‖H ω i j‖ := by rw [← norm_star, hji]
    simp only [truncRawMatrix_apply, hn]; split_ifs <;> simp [hji]
  have hshift_herm : (truncMeanShift H P φ).IsHermitian := by
    ext i j; simp only [Matrix.conjTranspose_apply, truncMeanShift_apply, Complex.star_def]
    rw [← integral_conj]; exact integral_congr_ae (.of_forall fun ω ↦ hsym_raw ω i j)
  have hherm_tr (ω : Ω) : (twTruncWigMat₁ H P φ ω).IsHermitian := by
    rw [twTruncWigMat_def₁]
    exact Matrix.IsHermitian.sub (by ext i j; exact hsym_raw ω i j) hshift_herm
  have hmeas_tr (i j : Fin N) : Measurable fun ω ↦ twTruncWigMat₁ H P φ ω i j :=
    (measurable_truncRawEntry hmeas φ i j).sub measurable_const
  have hindep_tr :
      iIndepFun (fun p : {ij : Fin N × Fin N // ij.1 ≤ ij.2} ↦
        fun ω ↦ twTruncWigMat₁ H P φ ω p.val.1 p.val.2) P :=
    hindep.comp
      (fun p z ↦ (if ‖z‖ ≤ (N : ℝ) ^ (-φ) then z else 0) - truncMeanShift H P φ p.val.1 p.val.2)
      fun _ ↦ (Measurable.ite (measurableSet_le continuous_norm.measurable measurable_const)
        measurable_id measurable_const).sub measurable_const
  have hmem2_tr (i j : Fin N) : MemLp (fun ω ↦ twTruncWigMat₁ H P φ ω i j) 2 P :=
    MemLp.of_bound (hmeas_tr i j).aestronglyMeasurable (2 * (N : ℝ) ^ (-φ))
      (.of_forall fun ω ↦ norm_truncWignerMatrix_le hN1 hW hε hmem hmom hMN ω i j)
  have hmean_tr (i j : Fin N) : ∫ ω, twTruncWigMat₁ H P φ ω i j ∂P = 0 := by
    have hraw_int : Integrable (fun ω ↦ truncRawMatrix H φ ω i j) P :=
      Integrable.of_bound (measurable_truncRawEntry hmeas φ i j).aestronglyMeasurable
        ((N : ℝ) ^ (-φ)) (.of_forall fun ω ↦ norm_truncRawMatrix_le H φ ω i j)
    simp_rw [truncWignerMatrix_apply]
    rw [integral_sub hraw_int (integrable_const _), integral_const, probReal_univ, one_smul,
      truncMeanShift_apply, sub_self]
  have hvar_shift (i j : Fin N) :=
    abs_variance_truncWignerMatrix_sub_le hN1 hW hε hM hmem hmom hMN i j
  have hvar_le_orig (i j : Fin N) :
      ∫ ω, ‖twTruncWigMat₁ H P φ ω i j‖ ^ 2 ∂P ≤ ∫ ω, ‖H ω i j‖ ^ 2 ∂P := by
    have hYsq : Integrable (fun ω ↦ ‖truncRawMatrix H φ ω i j‖ ^ 2) P :=
      Integrable.of_bound
        ((measurable_truncRawEntry hmeas φ i j).norm.pow_const 2).aestronglyMeasurable
        (((N : ℝ) ^ (-φ)) ^ 2) (.of_forall fun ω ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          exact pow_le_pow_left₀ (norm_nonneg _) (norm_truncRawMatrix_le H φ ω i j) 2)
    rw [variance_truncWignerMatrix_eq hmeas φ i j]
    have h2 : ∫ ω, ‖truncRawMatrix H φ ω i j‖ ^ 2 ∂P ≤ ∫ ω, ‖H ω i j‖ ^ 2 ∂P :=
      integral_mono hYsq (hlp2 i j).norm.integrable_sq fun ω ↦
        pow_le_pow_left₀ (norm_nonneg _) (norm_truncRawMatrix_le_orig H φ ω i j) 2
    linarith [sq_nonneg ‖truncMeanShift H P φ i j‖]
  have hshift_div_N :
      2 * M * (N : ℝ) ^ (-2 - ε / 4 - 2 * φ) ≤ min 1 (c₁ / 2) / (N : ℝ) ^ 2 := by
    rw [show -2 - ε / 4 - 2 * φ = (-2 : ℝ) + -(ε / 4 + 2 * φ) by ring, Real.rpow_add hNpos,
      mul_left_comm, div_eq_mul_inv, show (N : ℝ) ^ (-2 : ℝ) = ((N : ℝ) ^ 2)⁻¹ by
        rw [Real.rpow_neg hNpos.le, Real.rpow_two], mul_comm (((N : ℝ) ^ 2)⁻¹)]
    exact mul_le_mul_of_nonneg_right hbdN (inv_nonneg.mpr (sq_nonneg _))
  rw [isAsymptoticWignerMatrix_def]
  refine ⟨by linarith, by linarith, by linarith, hherm_tr, hmeas_tr, hindep_tr, hmem2_tr, hmean_tr,
    ?_, ?_, fun i j ↦ (hvar_le_orig i j).trans (hvar_ub i j)⟩
  · intro i
    have hdecomp : ∑ j : Fin N, ∫ ω, ‖twTruncWigMat₁ H P φ ω i j‖ ^ 2 ∂P - 1 =
        (∑ j : Fin N, ∫ ω, ‖H ω i j‖ ^ 2 ∂P - 1) +
        ∑ j : Fin N, (∫ ω, ‖twTruncWigMat₁ H P φ ω i j‖ ^ 2 ∂P - ∫ ω, ‖H ω i j‖ ^ 2 ∂P) := by
      rw [Finset.sum_sub_distrib]; ring
    have htri : |∑ j : Fin N, ∫ ω, ‖twTruncWigMat₁ H P φ ω i j‖ ^ 2 ∂P - 1| ≤
        |∑ j : Fin N, ∫ ω, ‖H ω i j‖ ^ 2 ∂P - 1| +
        ∑ j : Fin N, |∫ ω, ‖twTruncWigMat₁ H P φ ω i j‖ ^ 2 ∂P - ∫ ω, ‖H ω i j‖ ^ 2 ∂P| := by
      rw [hdecomp]
      exact (abs_add_le _ _).trans (add_le_add_right (Finset.abs_sum_le_sum_abs _ _) _)
    have hsum_bd : ∑ j : Fin N,
        |∫ ω, ‖twTruncWigMat₁ H P φ ω i j‖ ^ 2 ∂P - ∫ ω, ‖H ω i j‖ ^ 2 ∂P| ≤ 1 / (N : ℝ) := by
      calc ∑ j : Fin N, |∫ ω, ‖twTruncWigMat₁ H P φ ω i j‖ ^ 2 ∂P - ∫ ω, ‖H ω i j‖ ^ 2 ∂P|
          ≤ ∑ _j : Fin N, (1 / (N : ℝ) ^ 2) := Finset.sum_le_sum fun j _ ↦
            (hvar_shift i j).trans (hshift_div_N.trans
              (div_le_div_of_nonneg_right (min_le_left _ _) (sq_nonneg _)))
        _ = 1 / (N : ℝ) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            field_simp [hNpos.ne']
    calc |∑ j : Fin N, ∫ ω, ‖twTruncWigMat₁ H P φ ω i j‖ ^ 2 ∂P - 1|
        ≤ c₃ / (N : ℝ) + 1 / (N : ℝ) := htri.trans (add_le_add (hrow i) hsum_bd)
      _ = (c₃ + 1) / (N : ℝ) := by rw [add_div]
  · intro i j hij
    have hsh := (abs_sub_le_iff.mp (hvar_shift i j)).2
    have hbd2 : 2 * M * (N : ℝ) ^ (-2 - ε / 4 - 2 * φ) ≤ (c₁ / 2) / (N : ℝ) :=
      hshift_div_N.trans ((div_le_div_of_nonneg_right (min_le_right _ _) (sq_nonneg _)).trans
        (div_le_div_of_nonneg_left (by positivity) hNpos (by nlinarith)))
    have hlb := hvar_lb i j hij
    have hhalf : c₁ / 2 / (N : ℝ) = c₁ / (N : ℝ) - c₁ / 2 / (N : ℝ) := by ring
    linarith
/-- **Uniform 4th-moment bound** for `twTruncWigMat₁`:
`E[‖H^{(1)}_{ij}‖^4] ≤ 16 (M + 1) / N^2` whenever `M * N^(-2 - ε/4) ≤ 1`. -/
theorem integral_norm_truncWignerMatrix_pow_four_le {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    {P : Measure Ω} {H : Ω → Matrix (Fin N) (Fin N) ℂ} {c₁ c₂ c₃ ε M : ℝ}
    (hN : 1 ≤ N) (hW : IsAsymptoticWignerMatrix H P c₁ c₂ c₃) (hε : 0 < ε) (hM : 0 < M)
    (hmem : ∀ i j, MemLp (fun ω ↦ ((Real.sqrt N : ℝ) : ℂ) * H ω i j) (ENNReal.ofReal (4 + ε)) P)
    (hmom : ∀ i j, ∫ ω, ‖((Real.sqrt N : ℝ) : ℂ) * H ω i j‖ ^ (4 + ε) ∂P ≤ M)
    (hMN : M * (N : ℝ) ^ (-2 - ε / 4) ≤ 1) (i j : Fin N) :
    ∫ ω, ‖twTruncWigMat₁ H P (edgeTruncExp ε) ω i j‖ ^ 4 ∂P ≤
      16 * (M + 1) / (N : ℝ) ^ 2 := by
  obtain ⟨_, _, _, _, hmeas, hindep, _, _, _, _, _⟩ :=
    (isAsymptoticWignerMatrix_def H P c₁ c₂ c₃).mp hW
  have _ : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hNge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  let φ := edgeTruncExp ε
  let μ := truncMeanShift H P φ i j
  have hYmeas := measurable_truncRawEntry hmeas φ i j
  have hY4_int : Integrable (fun ω ↦ ‖truncRawMatrix H φ ω i j‖ ^ 4) P :=
    Integrable.of_bound (hYmeas.norm.pow_const 4).aestronglyMeasurable (((N : ℝ) ^ (-φ)) ^ 4)
      (.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (by positivity)]
        exact pow_le_pow_left₀ (norm_nonneg _) (norm_truncRawMatrix_le H φ ω i j) 4)
  have hpt (ω : Ω) : ‖twTruncWigMat₁ H P φ ω i j‖ ^ 4 ≤
      8 * ‖truncRawMatrix H φ ω i j‖ ^ 4 + 8 * ‖μ‖ ^ 4 := by
    have hpow := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le (truncRawMatrix H φ ω i j) μ) 4
    have halg (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : (a + b) ^ 4 ≤ 8 * a ^ 4 + 8 * b ^ 4 := by
      have : 8 * a ^ 4 + 8 * b ^ 4 - (a + b) ^ 4 =
          (a - b) ^ 2 * (7 * a ^ 2 + 10 * a * b + 7 * b ^ 2) := by ring
      nlinarith [sq_nonneg (a - b), mul_nonneg ha hb, sq_nonneg a, sq_nonneg b]
    exact hpow.trans (halg _ _ (norm_nonneg _) (norm_nonneg _))
  have hY4_bd : ∫ ω, ‖truncRawMatrix H φ ω i j‖ ^ 4 ∂P ≤ (M + 1) / (N : ℝ) ^ 2 := by
    have hint_sc : Integrable (fun ω ↦ ‖((Real.sqrt N : ℝ) : ℂ) * H ω i j‖ ^ (4 + ε)) P := by
      simpa [ENNReal.toReal_ofReal (by linarith : (0 : ℝ) ≤ 4 + ε)] using
        (hmem i j).integrable_norm_rpow'
    have hH4_le (ω : Ω) : ‖truncRawMatrix H φ ω i j‖ ^ 4 ≤
        (N : ℝ) ^ (-2 : ℝ) * (‖((Real.sqrt N : ℝ) : ℂ) * H ω i j‖ ^ (4 + ε) + 1) := by
      have h1 : ‖truncRawMatrix H φ ω i j‖ ^ 4 ≤ ‖H ω i j‖ ^ 4 :=
        pow_le_pow_left₀ (norm_nonneg _) (norm_truncRawMatrix_le_orig H φ ω i j) 4
      have h2 : ‖H ω i j‖ ^ 4 =
          (N : ℝ) ^ (-2 : ℝ) * ‖((Real.sqrt N : ℝ) : ℂ) * H ω i j‖ ^ 4 := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
          ← mul_assoc, Real.rpow_neg hNpos.le, Real.rpow_two,
          show Real.sqrt (N : ℝ) ^ 4 = (N : ℝ) ^ 2 by
            rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, Real.sq_sqrt hNpos.le],
          inv_mul_cancel₀ (pow_ne_zero 2 hNpos.ne'), one_mul]
      have h3 (u : ℝ) (hu : 0 ≤ u) : u ^ 4 ≤ u ^ (4 + ε) + 1 := by
        by_cases hu1 : u ≤ 1
        · have : u ^ 4 ≤ 1 := pow_le_one₀ hu hu1; linarith [Real.rpow_nonneg hu (4 + ε)]
        · push Not at hu1
          have hle : u ^ (4 : ℕ) ≤ u ^ (4 + ε) := by
            rw [← Real.rpow_natCast]
            exact Real.rpow_le_rpow_of_exponent_le hu1.le (by norm_num; linarith)
          linarith
      exact h1.trans (h2 ▸ mul_le_mul_of_nonneg_left (h3 _ (norm_nonneg _))
        (Real.rpow_nonneg hNpos.le _))
    have hdom : Integrable (fun ω ↦ (N : ℝ) ^ (-2 : ℝ) *
        (‖((Real.sqrt N : ℝ) : ℂ) * H ω i j‖ ^ (4 + ε) + 1)) P :=
      (hint_sc.add (integrable_const 1)).const_mul _
    refine (integral_mono hY4_int hdom hH4_le).trans ?_
    rw [integral_const_mul, integral_add hint_sc (integrable_const 1), integral_const,
      probReal_univ, one_smul, Real.rpow_neg hNpos.le, Real.rpow_two, inv_mul_eq_div]
    exact div_le_div_of_nonneg_right (by linarith [hmom i j]) (sq_nonneg _)
  have hmu4_bd : ‖μ‖ ^ 4 ≤ (M + 1) / (N : ℝ) ^ 2 := by
    have hmu1 : ‖μ‖ ≤ M * (N : ℝ) ^ (-2 - ε / 4) :=
      (norm_truncMeanShift_le hN hW hε hmem hmom i j).trans
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hNge1
          (by linarith [edgeTruncExp_pos hε])) hM.le)
    have hpow_le : ‖μ‖ ^ 4 ≤ ‖μ‖ := by
      have h3 : ‖μ‖ ^ 3 ≤ 1 := pow_le_one₀ (norm_nonneg μ) (hmu1.trans hMN)
      calc ‖μ‖ ^ 4 = ‖μ‖ ^ 3 * ‖μ‖ := by ring
        _ ≤ 1 * ‖μ‖ := mul_le_mul_of_nonneg_right h3 (norm_nonneg μ)
        _ = ‖μ‖ := one_mul _
    have hNexp : (N : ℝ) ^ (-2 - ε / 4) ≤ ((N : ℝ) ^ 2)⁻¹ := by
      rw [← Real.rpow_two, ← Real.rpow_neg hNpos.le]
      exact Real.rpow_le_rpow_of_exponent_le hNge1 (by linarith)
    calc ‖μ‖ ^ 4 ≤ ‖μ‖ := hpow_le
      _ ≤ M * (N : ℝ) ^ (-2 - ε / 4) := hmu1
      _ ≤ M * ((N : ℝ) ^ 2)⁻¹ := mul_le_mul_of_nonneg_left hNexp hM.le
      _ = M / (N : ℝ) ^ 2 := by rw [div_eq_mul_inv]
      _ ≤ (M + 1) / (N : ℝ) ^ 2 := div_le_div_of_nonneg_right (by linarith) (sq_nonneg _)
  have hW4_int : Integrable (fun ω ↦ ‖twTruncWigMat₁ H P φ ω i j‖ ^ 4) P :=
    Integrable.of_bound (((hYmeas.sub measurable_const).norm).pow_const 4).aestronglyMeasurable
      ((2 * (N : ℝ) ^ (-φ)) ^ 4) (.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (by positivity)]
        exact pow_le_pow_left₀ (norm_nonneg _)
          (norm_truncWignerMatrix_le hN hW hε hmem hmom hMN ω i j) 4)
  have hdom2 : Integrable (fun ω ↦ 8 * ‖truncRawMatrix H φ ω i j‖ ^ 4 + 8 * ‖μ‖ ^ 4) P :=
    (hY4_int.const_mul 8).add (integrable_const _)
  refine (integral_mono hW4_int hdom2 hpt).trans ?_
  rw [integral_add (hY4_int.const_mul 8) (integrable_const _), integral_const_mul, integral_const,
    probReal_univ, one_smul]
  have h16 : 8 * ((M + 1) / (N : ℝ) ^ 2) + 8 * ((M + 1) / (N : ℝ) ^ 2) =
      16 * (M + 1) / (N : ℝ) ^ 2 := by ring
  linarith
/-- **Uniform 5th-moment bound** for `twTruncWigMat₁`:
`E[‖H^{(1)}_{ij}‖^5] ≤ 32 (M + 1) N^(-2 - φ)` whenever `M * N^(-2 - ε/4) ≤ 1`. -/
theorem integral_norm_truncWignerMatrix_pow_five_le {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    {P : Measure Ω} {H : Ω → Matrix (Fin N) (Fin N) ℂ} {c₁ c₂ c₃ ε M : ℝ}
    (hN : 1 ≤ N) (hW : IsAsymptoticWignerMatrix H P c₁ c₂ c₃) (hε : 0 < ε) (hM : 0 < M)
    (hmem : ∀ i j, MemLp (fun ω ↦ ((Real.sqrt N : ℝ) : ℂ) * H ω i j) (ENNReal.ofReal (4 + ε)) P)
    (hmom : ∀ i j, ∫ ω, ‖((Real.sqrt N : ℝ) : ℂ) * H ω i j‖ ^ (4 + ε) ∂P ≤ M)
    (hMN : M * (N : ℝ) ^ (-2 - ε / 4) ≤ 1) (i j : Fin N) :
    ∫ ω, ‖twTruncWigMat₁ H P (edgeTruncExp ε) ω i j‖ ^ 5 ∂P ≤
      32 * (M + 1) * (N : ℝ) ^ (-2 - edgeTruncExp ε) := by
  obtain ⟨_, _, _, _, hmeas, hindep, _, _, _, _, _⟩ :=
    (isAsymptoticWignerMatrix_def H P c₁ c₂ c₃).mp hW
  have _ : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  let φ := edgeTruncExp ε
  have hm_tr : Measurable fun ω ↦ twTruncWigMat₁ H P φ ω i j :=
    (measurable_truncRawEntry hmeas φ i j).sub measurable_const
  have h5_int : Integrable (fun ω ↦ ‖twTruncWigMat₁ H P φ ω i j‖ ^ 5) P :=
    Integrable.of_bound (hm_tr.norm.pow_const 5).aestronglyMeasurable ((2 * (N : ℝ) ^ (-φ)) ^ 5)
      (.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (by positivity)]
        exact pow_le_pow_left₀ (norm_nonneg _)
          (norm_truncWignerMatrix_le hN hW hε hmem hmom hMN ω i j) 5)
  have h4_int : Integrable (fun ω ↦ ‖twTruncWigMat₁ H P φ ω i j‖ ^ 4) P :=
    Integrable.of_bound (hm_tr.norm.pow_const 4).aestronglyMeasurable ((2 * (N : ℝ) ^ (-φ)) ^ 4)
      (.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (by positivity)]
        exact pow_le_pow_left₀ (norm_nonneg _)
          (norm_truncWignerMatrix_le hN hW hε hmem hmom hMN ω i j) 4)
  have hpt (ω : Ω) : ‖twTruncWigMat₁ H P φ ω i j‖ ^ 5 ≤
      (2 * (N : ℝ) ^ (-φ)) * ‖twTruncWigMat₁ H P φ ω i j‖ ^ 4 := by
    rw [pow_succ']
    exact mul_le_mul_of_nonneg_right
      (norm_truncWignerMatrix_le hN hW hε hmem hmom hMN ω i j) (by positivity)
  refine (integral_mono h5_int (h4_int.const_mul _) hpt).trans ?_
  rw [integral_const_mul]
  refine (mul_le_mul_of_nonneg_left
    (integral_norm_truncWignerMatrix_pow_four_le hN hW hε hM hmem hmom hMN i j)
    (by positivity)).trans_eq ?_
  rw [show -2 - φ = (-2 : ℝ) + (-φ) by ring, Real.rpow_add hNpos,
    Real.rpow_neg hNpos.le (2 : ℝ), Real.rpow_two, div_eq_mul_inv]; ring

/-! ### 2. Exact 2-point bounded matching ensemble and matching Gaussian ensemble -/
/-- Upper-triangular coordinate index type `{p : Fin N × Fin N // p.1 ≤ p.2}`. -/
abbrev GoeUpTri (N : ℕ) := {p : Fin N × Fin N // p.1 ≤ p.2}
/-- Real symmetric complex matrix constructed from upper-triangular real coordinates. -/
def symmMatrixOfCoords {N : ℕ} (x : GoeUpTri N → ℝ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun i j ↦ ((if h : i ≤ j then x ⟨(i, j), h⟩ else x ⟨(j, i), le_of_not_ge h⟩) : ℂ)
/-- Definitional expansion of `symmMatrixOfCoords`. -/
theorem symmMatrixOfCoords_def {N : ℕ} (x : GoeUpTri N → ℝ) : symmMatrixOfCoords x =
    Matrix.of fun i j ↦
      ((if h : i ≤ j then x ⟨(i, j), h⟩ else x ⟨(j, i), le_of_not_ge h⟩) : ℂ) := (rfl)
/-- Upper-triangular entry evaluation of `symmMatrixOfCoords`. -/
@[simp] theorem symmMatrixOfCoords_apply_of_le {N : ℕ} (x : GoeUpTri N → ℝ) {i j : Fin N}
    (h : i ≤ j) : symmMatrixOfCoords x i j = (x ⟨(i, j), h⟩ : ℂ) := by
  simp [symmMatrixOfCoords_def, h]
/-- Strictly lower-triangular entry evaluation of `symmMatrixOfCoords`. -/
theorem symmMatrixOfCoords_apply_of_gt {N : ℕ} (x : GoeUpTri N → ℝ) {i j : Fin N}
    (h : j < i) : symmMatrixOfCoords x i j = (x ⟨(j, i), h.le⟩ : ℂ) := by
  simp [symmMatrixOfCoords_def, not_le.mpr h]
/-- `symmMatrixOfCoords x` is always Hermitian. -/
theorem symmMatrixOfCoords_isHermitian {N : ℕ} (x : GoeUpTri N → ℝ) :
    (symmMatrixOfCoords x).IsHermitian := by
  ext i j
  rw [Matrix.conjTranspose_apply, Complex.star_def]
  rcases le_total i j with hij | hji
  · by_cases hEq : i = j
    · subst hEq; simp
    · rw [symmMatrixOfCoords_apply_of_le x hij,
        symmMatrixOfCoords_apply_of_gt x (lt_of_le_of_ne hij hEq), Complex.conj_ofReal]
  · by_cases hEq : i = j
    · subst hEq; simp
    · rw [symmMatrixOfCoords_apply_of_le x hji,
        symmMatrixOfCoords_apply_of_gt x (lt_of_le_of_ne hji (Ne.symm hEq)), Complex.conj_ofReal]
/-- `symmMatrixOfCoords` is always a real symmetric ensemble. -/
theorem isRealSymmetricEnsemble_symmMatrixOfCoords (N : ℕ) :
    IsRealSymmetricEnsemble (symmMatrixOfCoords (N := N)) := by
  rw [isRealSymmetricEnsemble_def]; intro x i j
  by_cases h : i ≤ j
  · simp [symmMatrixOfCoords_apply_of_le x h]
  · simp [symmMatrixOfCoords_apply_of_gt x (lt_of_not_ge h)]
/-- `symmMatrixOfCoords` is continuous (hence measurable). -/
theorem continuous_symmMatrixOfCoords (N : ℕ) : Continuous (symmMatrixOfCoords (N := N)) := by
  refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
  by_cases h : i ≤ j
  · simp_rw [symmMatrixOfCoords_apply_of_le _ h]
    exact Complex.continuous_ofReal.comp (continuous_apply (⟨(i, j), h⟩ : GoeUpTri N))
  · simp_rw [symmMatrixOfCoords_apply_of_gt _ (lt_of_not_ge h)]
    exact Complex.continuous_ofReal.comp
      (continuous_apply (⟨(j, i), le_of_not_ge h⟩ : GoeUpTri N))
/-- Exact 2-point probability measure matching mean `0`, variance `v > 0`, and 3rd moment `m₃`
(falls back to `Measure.dirac 0` if `v ≤ 0`). -/
def twoPointMatchMeasure (v m₃ : ℝ) : Measure ℝ :=
  if 0 < v then
    let s := m₃ / v; let r := Real.sqrt (s ^ 2 + 4 * v)
    let a := (s + r) / 2; let b := (-s + r) / 2
    ENNReal.ofReal (b / (a + b)) • Measure.dirac a +
      ENNReal.ofReal (a / (a + b)) • Measure.dirac (-b)
  else Measure.dirac 0
/-- Definitional expansion of `twoPointMatchMeasure`. -/
theorem twoPointMatchMeasure_def (v m₃ : ℝ) : twoPointMatchMeasure v m₃ =
    if 0 < v then
      let s := m₃ / v; let r := Real.sqrt (s ^ 2 + 4 * v)
      let a := (s + r) / 2; let b := (-s + r) / 2
      ENNReal.ofReal (b / (a + b)) • Measure.dirac a +
        ENNReal.ofReal (a / (a + b)) • Measure.dirac (-b)
    else Measure.dirac 0 := (rfl)
/-- Symmetric 2-point measure `½ δ_{√v} + ½ δ_{-√v}` matching mean `0`, variance `v ≥ 0`,
and 3rd moment `0`. -/
def symmTwoPointMeasure (v : ℝ) : Measure ℝ :=
  ENNReal.ofReal (1 / 2) • Measure.dirac (Real.sqrt v) +
    ENNReal.ofReal (1 / 2) • Measure.dirac (-Real.sqrt v)
/-- Definitional expansion of `symmTwoPointMeasure`. -/
theorem symmTwoPointMeasure_def (v : ℝ) : symmTwoPointMeasure v =
    ENNReal.ofReal (1 / 2) • Measure.dirac (Real.sqrt v) +
      ENNReal.ofReal (1 / 2) • Measure.dirac (-Real.sqrt v) := (rfl)
section TwoPointProperties
private lemma twoPoint_atoms_pos {v m₃ : ℝ} (hv : 0 < v) :
    let s := m₃ / v; let r := Real.sqrt (s ^ 2 + 4 * v)
    let a := (s + r) / 2; let b := (-s + r) / 2
    0 < a ∧ 0 < b ∧ a + b = r ∧ a - b = s ∧ a * b = v ∧ max a b ≤ |s| + Real.sqrt v := by
  intro s r a b
  have hr2 : r ^ 2 = s ^ 2 + 4 * v := Real.sq_sqrt (by positivity)
  have hr_gt : |s| < r := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_lt_sqrt (sq_nonneg s) (by linarith)
  have ha : 0 < a := by dsimp only [a]; linarith [neg_abs_le s]
  have hb : 0 < b := by dsimp only [b]; linarith [le_abs_self s]
  have hr_le : r ≤ |s| + 2 * Real.sqrt v := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ |s| + 2 * Real.sqrt v)]
    refine Real.sqrt_le_sqrt ?_
    have hsq : (|s| + 2 * Real.sqrt v) ^ 2 = s ^ 2 + 4 * |s| * Real.sqrt v + 4 * v := by
      rw [add_sq, sq_abs, mul_pow, Real.sq_sqrt hv.le]; ring
    nlinarith [mul_nonneg (abs_nonneg s) (Real.sqrt_nonneg v)]
  exact ⟨ha, hb, by dsimp only [a, b]; ring, by dsimp only [a, b]; ring,
    by dsimp only [a, b]; nlinarith [hr2],
    max_le (by dsimp only [a, b]; linarith [le_abs_self s])
      (by dsimp only [a, b]; linarith [neg_abs_le s])⟩
private lemma integral_twoPoint_dirac {p q a b : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (f : ℝ → ℝ) :
    ∫ x, f x ∂(ENNReal.ofReal p • Measure.dirac a + ENNReal.ofReal q • Measure.dirac b) =
      p * f a + q * f b := by
  rw [integral_add_measure ((integrable_dirac (by simp)).smul_measure (by simp))
      ((integrable_dirac (by simp)).smul_measure (by simp)),
    integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac,
    ENNReal.toReal_ofReal hp, ENNReal.toReal_ofReal hq, smul_eq_mul, smul_eq_mul]
private lemma ae_abs_le_twoPoint_dirac {p q a b B : ℝ} (ha : |a| ≤ B) (hb : |b| ≤ B) :
    ∀ᵐ x ∂(ENNReal.ofReal p • Measure.dirac a + ENNReal.ofReal q • Measure.dirac b), |x| ≤ B := by
  have hm : MeasurableSet {x : ℝ | |x| ≤ B}ᶜ :=
    (measurableSet_le continuous_abs.measurable measurable_const).compl
  rw [ae_iff]; change (ENNReal.ofReal p • Measure.dirac a +
    ENNReal.ofReal q • Measure.dirac b) {x : ℝ | |x| ≤ B}ᶜ = 0
  simp [Measure.dirac_apply' _ hm, ha, hb]
end TwoPointProperties
/-- `twoPointMatchMeasure v m₃` is always a probability measure. -/
instance isProbabilityMeasure_twoPointMatchMeasure (v m₃ : ℝ) :
    IsProbabilityMeasure (twoPointMatchMeasure v m₃) := by
  rw [twoPointMatchMeasure_def]; split_ifs with hv
  · constructor
    obtain ⟨ha, hb, _, _, _, _⟩ := twoPoint_atoms_pos (m₃ := m₃) hv
    simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
      Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← add_div, add_comm,
      div_self (by linarith), ENNReal.ofReal_one]
  · infer_instance
/-- `symmTwoPointMeasure v` is always a probability measure. -/
instance isProbabilityMeasure_symmTwoPointMeasure (v : ℝ) :
    IsProbabilityMeasure (symmTwoPointMeasure v) := by
  constructor; rw [symmTwoPointMeasure_def]
  simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
    Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num
/-- `twoPointMatchMeasure v m₃` has mean `0`, 2nd moment `v`, 3rd moment `m₃` (for `v > 0`),
and a.e. support bound `|x| ≤ |m₃ / v| + √v`. -/
theorem twoPointMatchMeasure_moments {v m₃ : ℝ} (hv : 0 < v) :
    (∫ x, x ∂twoPointMatchMeasure v m₃ = 0) ∧
    (∫ x, x ^ 2 ∂twoPointMatchMeasure v m₃ = v) ∧
    (∫ x, x ^ 3 ∂twoPointMatchMeasure v m₃ = m₃) ∧
    (∀ᵐ x ∂twoPointMatchMeasure v m₃, |x| ≤ |m₃ / v| + Real.sqrt v) := by
  obtain ⟨ha, hb, _, hsub, hmul, hmax⟩ := twoPoint_atoms_pos (m₃ := m₃) hv
  rw [twoPointMatchMeasure_def, ite_eq_left hv]
  set s := m₃ / v; set r := Real.sqrt (s ^ 2 + 4 * v)
  set a := (s + r) / 2; set b := (-s + r) / 2
  have hab : a + b ≠ 0 := by linarith
  refine ⟨?_, ?_, ?_, ae_abs_le_twoPoint_dirac
    (by rw [abs_of_pos ha]; exact (le_max_left a b).trans hmax)
    (by rw [abs_neg, abs_of_pos hb]; exact (le_max_right a b).trans hmax)⟩
  · rw [integral_twoPoint_dirac (by positivity) (by positivity)]; field_simp [hab]; ring
  · rw [integral_twoPoint_dirac (by positivity) (by positivity)]
    have : b / (a + b) * a ^ 2 + a / (a + b) * (-b) ^ 2 = a * b := by field_simp [hab]
    rw [this, hmul]
  · rw [integral_twoPoint_dirac (by positivity) (by positivity)]
    have : b / (a + b) * a ^ 3 + a / (a + b) * (-b) ^ 3 = a * b * (a - b) := by
      field_simp [hab]; ring
    rw [this, hmul, hsub]; exact mul_div_cancel₀ m₃ hv.ne'
/-- `symmTwoPointMeasure v` has mean `0`, 2nd moment `v` (`v ≥ 0`), 3rd moment `0`,
and a.e. support bound `|x| ≤ √v`. -/
theorem symmTwoPointMeasure_moments {v : ℝ} (hv : 0 ≤ v) :
    (∫ x, x ∂symmTwoPointMeasure v = 0) ∧
    (∫ x, x ^ 2 ∂symmTwoPointMeasure v = v) ∧
    (∫ x, x ^ 3 ∂symmTwoPointMeasure v = 0) ∧
    (∀ᵐ x ∂symmTwoPointMeasure v, |x| ≤ Real.sqrt v) := by
  rw [symmTwoPointMeasure_def]
  refine ⟨by rw [integral_twoPoint_dirac (by norm_num) (by norm_num)]; ring,
    by rw [integral_twoPoint_dirac (by norm_num) (by norm_num), neg_sq, Real.sq_sqrt hv]; ring,
    by rw [integral_twoPoint_dirac (by norm_num) (by norm_num)]; ring,
    ae_abs_le_twoPoint_dirac (by rw [abs_of_nonneg (Real.sqrt_nonneg v)])
      (by rw [abs_neg, abs_of_nonneg (Real.sqrt_nonneg v)])⟩
/-- Product probability measure on `GoeUpTri N → ℝ` with exact 2-point matching coordinates
(symmetric 2-point on the diagonal, 3-moment-matching 2-point off-diagonal). -/
def twoPointEnsembleMeasure {N : ℕ} (S M₃ : Matrix (Fin N) (Fin N) ℝ) :
    Measure (GoeUpTri N → ℝ) :=
  Measure.pi fun p : GoeUpTri N ↦
    if p.val.1 = p.val.2 then symmTwoPointMeasure (S p.val.1 p.val.2)
    else twoPointMatchMeasure (S p.val.1 p.val.2) (M₃ p.val.1 p.val.2)
/-- Definitional expansion of `twoPointEnsembleMeasure`. -/
theorem twoPointEnsembleMeasure_def {N : ℕ} (S M₃ : Matrix (Fin N) (Fin N) ℝ) :
    twoPointEnsembleMeasure S M₃ = Measure.pi fun p : GoeUpTri N ↦
      if p.val.1 = p.val.2 then symmTwoPointMeasure (S p.val.1 p.val.2)
      else twoPointMatchMeasure (S p.val.1 p.val.2) (M₃ p.val.1 p.val.2) := (rfl)
/-- `twoPointEnsembleMeasure S M₃` is a probability measure. -/
instance isProbabilityMeasure_twoPointEnsembleMeasure {N : ℕ}
    (S M₃ : Matrix (Fin N) (Fin N) ℝ) : IsProbabilityMeasure (twoPointEnsembleMeasure S M₃) := by
  rw [twoPointEnsembleMeasure_def]
  have _ (p : GoeUpTri N) : IsProbabilityMeasure
      (if p.val.1 = p.val.2 then symmTwoPointMeasure (S p.val.1 p.val.2)
       else twoPointMatchMeasure (S p.val.1 p.val.2) (M₃ p.val.1 p.val.2)) := by
    split_ifs <;> infer_instance
  infer_instance
/-- Product Gaussian measure on `GoeUpTri N → ℝ` with coordinate variances `S p.1.1 p.1.2`. -/
def gaussEnsembleMeasure {N : ℕ} (S : Matrix (Fin N) (Fin N) ℝ) : Measure (GoeUpTri N → ℝ) :=
  Measure.pi fun p : GoeUpTri N ↦ gaussianReal 0 (Real.toNNReal (S p.val.1 p.val.2))
/-- Definitional expansion of `gaussEnsembleMeasure`. -/
theorem gaussEnsembleMeasure_def {N : ℕ} (S : Matrix (Fin N) (Fin N) ℝ) :
    gaussEnsembleMeasure S =
      Measure.pi fun p : GoeUpTri N ↦ gaussianReal 0 (Real.toNNReal (S p.val.1 p.val.2)) := (rfl)
/-- `gaussEnsembleMeasure S` is a probability measure. -/
instance isProbabilityMeasure_gaussEnsembleMeasure {N : ℕ} (S : Matrix (Fin N) (Fin N) ℝ) :
    IsProbabilityMeasure (gaussEnsembleMeasure S) := by
  rw [gaussEnsembleMeasure_def]; infer_instance
section ProductEnsembleHelpers
private lemma symmMatrixOfCoords_entry_moments_of_pi {N : ℕ}
    (μ : GoeUpTri N → Measure ℝ) [∀ p, IsProbabilityMeasure (μ p)]
    (S : Matrix (Fin N) (Fin N) ℝ) (hS_sym : S.IsSymm)
    (hmem2 : ∀ p : GoeUpTri N, MemLp (id : ℝ → ℝ) 2 (μ p))
    (hmean : ∀ p : GoeUpTri N, ∫ t, t ∂(μ p) = 0)
    (hvar : ∀ p : GoeUpTri N, ∫ t, t ^ 2 ∂(μ p) = S p.val.1 p.val.2) (i j : Fin N) :
    Measurable (fun x : GoeUpTri N → ℝ ↦ symmMatrixOfCoords x i j) ∧
    MemLp (fun x : GoeUpTri N → ℝ ↦ symmMatrixOfCoords x i j) 2 (Measure.pi μ) ∧
    (∫ x, symmMatrixOfCoords x i j ∂Measure.pi μ = 0) ∧
    (∫ x, ‖symmMatrixOfCoords x i j‖ ^ 2 ∂Measure.pi μ = S i j) := by
  have hcoord (p : GoeUpTri N) :
      Measurable (fun x : GoeUpTri N → ℝ ↦ (x p : ℂ)) ∧
      MemLp (fun x : GoeUpTri N → ℝ ↦ (x p : ℂ)) 2 (Measure.pi μ) ∧
      (∫ x, (x p : ℂ) ∂Measure.pi μ = 0) ∧
      (∫ x, ‖(x p : ℂ)‖ ^ 2 ∂Measure.pi μ = S p.val.1 p.val.2) := by
    have hlaw : HasLaw (fun x : GoeUpTri N → ℝ ↦ x p) (μ p) (Measure.pi μ) :=
      (measurePreserving_eval μ p).hasLaw
    refine ⟨by fun_prop, Complex.ofRealCLM.comp_memLp' (hlaw.memLp (hmem2 p)),
      by rw [integral_complex_ofReal, hlaw.integral_eq, hmean p, Complex.ofReal_zero], ?_⟩
    simp_rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
    have h2 := hlaw.integral_comp (f := fun t : ℝ ↦ t ^ 2)
      (measurable_id.pow_const 2).aestronglyMeasurable
    exact h2.trans (hvar p)
  by_cases h : i ≤ j
  · simpa [symmMatrixOfCoords_apply_of_le _ h] using hcoord ⟨(i, j), h⟩
  · have hlt : j < i := lt_of_not_ge h
    have hEq : S j i = S i j := congr_fun (congr_fun hS_sym i) j
    simpa [symmMatrixOfCoords_apply_of_gt _ hlt, hEq] using hcoord ⟨(j, i), hlt.le⟩
private lemma isAsymptoticWignerMatrix_of_pi {N : ℕ}
    (μ : GoeUpTri N → Measure ℝ) [∀ p, IsProbabilityMeasure (μ p)]
    (S : Matrix (Fin N) (Fin N) ℝ) {c₁ c₂ c₃ : ℝ}
    (hc₁ : 0 < c₁) (hc₁₂ : c₁ ≤ c₂) (hc₃ : 0 ≤ c₃) (hS_sym : S.IsSymm)
    (hrow : ∀ i : Fin N, |∑ j : Fin N, S i j - 1| ≤ c₃ / N)
    (hlb : ∀ i j : Fin N, i ≠ j → c₁ / N ≤ S i j) (hub : ∀ i j : Fin N, S i j ≤ c₂ / N)
    (hmem2 : ∀ p : GoeUpTri N, MemLp (id : ℝ → ℝ) 2 (μ p))
    (hmean : ∀ p : GoeUpTri N, ∫ t, t ∂(μ p) = 0)
    (hvar : ∀ p : GoeUpTri N, ∫ t, t ^ 2 ∂(μ p) = S p.val.1 p.val.2) :
    IsAsymptoticWignerMatrix (symmMatrixOfCoords (N := N)) (Measure.pi μ) c₁ c₂ c₃ := by
  have hm := symmMatrixOfCoords_entry_moments_of_pi μ S hS_sym hmem2 hmean hvar
  rw [isAsymptoticWignerMatrix_def]
  refine ⟨hc₁, hc₁₂, hc₃, symmMatrixOfCoords_isHermitian, fun i j ↦ (hm i j).1, ?_,
    fun i j ↦ (hm i j).2.1, fun i j ↦ (hm i j).2.2.1,
    fun i ↦ by simp_rw [(hm i _).2.2.2]; exact hrow i,
    fun i j hij ↦ by rw [(hm i j).2.2.2]; exact hlb i j hij,
    fun i j ↦ by rw [(hm i j).2.2.2]; exact hub i j⟩
  have hpi : iIndepFun (fun p : GoeUpTri N ↦ fun x : GoeUpTri N → ℝ ↦ x p) (Measure.pi μ) :=
    iIndepFun_pi (X := fun _ ↦ (id : ℝ → ℝ)) fun _ ↦ aemeasurable_id
  have hcomp := hpi.comp (fun _ : GoeUpTri N ↦ Complex.ofReal)
    (fun _ ↦ Complex.continuous_ofReal.measurable)
  convert hcomp using 2 with p; ext x; exact symmMatrixOfCoords_apply_of_le x p.property
private def twoPointCoordMeasure {N : ℕ} (S M₃ : Matrix (Fin N) (Fin N) ℝ)
    (p : GoeUpTri N) : Measure ℝ :=
  if p.val.1 = p.val.2 then symmTwoPointMeasure (S p.val.1 p.val.2)
  else twoPointMatchMeasure (S p.val.1 p.val.2) (M₃ p.val.1 p.val.2)
private instance isProbabilityMeasure_twoPointCoordMeasure {N : ℕ}
    (S M₃ : Matrix (Fin N) (Fin N) ℝ) (p : GoeUpTri N) :
    IsProbabilityMeasure (twoPointCoordMeasure S M₃ p) := by
  dsimp only [twoPointCoordMeasure]; split_ifs <;> infer_instance
private lemma twoPoint_coord_spec {N : ℕ} (S M₃ : Matrix (Fin N) (Fin N) ℝ)
    (hS_diag : ∀ i, 0 ≤ S i i) (hS_off : ∀ i j, i ≠ j → 0 < S i j) (p : GoeUpTri N) :
    let μp := twoPointCoordMeasure S M₃ p
    MemLp (id : ℝ → ℝ) 2 μp ∧ (∫ t, t ∂μp = 0) ∧ (∫ t, t ^ 2 ∂μp = S p.val.1 p.val.2) := by
  dsimp only [twoPointCoordMeasure]; split_ifs with hEq
  · have h0 : 0 ≤ S p.val.1 p.val.2 := by rw [← hEq]; exact hS_diag p.val.1
    have hm := symmTwoPointMeasure_moments h0
    exact ⟨MemLp.of_bound aemeasurable_id.aestronglyMeasurable (Real.sqrt (S p.val.1 p.val.2))
      (by filter_upwards [hm.2.2.2] with x hx; simpa [Real.norm_eq_abs] using hx), hm.1, hm.2.1⟩
  · have hm := twoPointMatchMeasure_moments (m₃ := M₃ p.val.1 p.val.2) (hS_off p.val.1 p.val.2 hEq)
    exact ⟨MemLp.of_bound aemeasurable_id.aestronglyMeasurable
      (|M₃ p.val.1 p.val.2 / S p.val.1 p.val.2| + Real.sqrt (S p.val.1 p.val.2))
      (by filter_upwards [hm.2.2.2] with x hx; simpa [Real.norm_eq_abs] using hx), hm.1, hm.2.1⟩
end ProductEnsembleHelpers
/-- Exact 1st, 2nd, and (off-diagonal) 3rd moments of `symmMatrixOfCoords` under
`twoPointEnsembleMeasure S M₃`. -/
theorem twoPointEnsembleMeasure_entry_moments {N : ℕ}
    {S M₃ : Matrix (Fin N) (Fin N) ℝ} (hS_sym : S.IsSymm) (hM₃_sym : M₃.IsSymm)
    (hS_diag : ∀ i, 0 ≤ S i i) (hS_off : ∀ i j, i ≠ j → 0 < S i j) (i j : Fin N) :
    (∫ x, symmMatrixOfCoords x i j ∂twoPointEnsembleMeasure S M₃ = 0) ∧
    (∫ x, ‖symmMatrixOfCoords x i j‖ ^ 2 ∂twoPointEnsembleMeasure S M₃ = S i j) ∧
    (i ≠ j → ∫ x, (symmMatrixOfCoords x i j).re ^ 3 ∂twoPointEnsembleMeasure S M₃ = M₃ i j) := by
  have hsp := twoPoint_coord_spec S M₃ hS_diag hS_off
  have hm := symmMatrixOfCoords_entry_moments_of_pi (twoPointCoordMeasure S M₃) S hS_sym
    (fun p ↦ (hsp p).1) (fun p ↦ (hsp p).2.1) (fun p ↦ (hsp p).2.2) i j
  refine ⟨hm.2.2.1, hm.2.2.2, fun hij ↦ ?_⟩
  have hcube (p : GoeUpTri N) (hp : p.val.1 ≠ p.val.2) :
      ∫ x, (x p) ^ 3 ∂Measure.pi (twoPointCoordMeasure S M₃) = M₃ p.val.1 p.val.2 := by
    have hlaw : HasLaw (fun x : GoeUpTri N → ℝ ↦ x p) (twoPointCoordMeasure S M₃ p)
        (Measure.pi (twoPointCoordMeasure S M₃)) :=
      (measurePreserving_eval (twoPointCoordMeasure S M₃) p).hasLaw
    refine (hlaw.integral_comp (f := fun t : ℝ ↦ t ^ 3)
      (measurable_id.pow_const 3).aestronglyMeasurable).trans ?_
    dsimp only [twoPointCoordMeasure]; rw [ite_eq_right hp]
    exact (twoPointMatchMeasure_moments (hS_off p.val.1 p.val.2 hp)).2.2.1
  rw [twoPointEnsembleMeasure_def]
  by_cases h : i ≤ j
  · simp_rw [symmMatrixOfCoords_apply_of_le _ h, Complex.ofReal_re]
    exact hcube ⟨(i, j), h⟩ hij
  · have hlt : j < i := lt_of_not_ge h
    simp_rw [symmMatrixOfCoords_apply_of_gt _ hlt, Complex.ofReal_re]
    exact (hcube ⟨(j, i), hlt.le⟩ (Ne.symm hij)).trans (congr_fun (congr_fun hM₃_sym i) j)
/-- `(symmMatrixOfCoords, twoPointEnsembleMeasure S M₃)` is an asymptotic Wigner matrix
with exact variance matrix `S`. -/
theorem isAsymptoticWignerMatrix_twoPointEnsembleMeasure {N : ℕ}
    {S M₃ : Matrix (Fin N) (Fin N) ℝ} {c₁ c₂ c₃ : ℝ}
    (hN : 1 ≤ N) (hc₁ : 0 < c₁) (hc₁₂ : c₁ ≤ c₂) (hc₃ : 0 ≤ c₃) (hS_sym : S.IsSymm)
    (hS_diag : ∀ i, 0 ≤ S i i)
    (hrow : ∀ i : Fin N, |∑ j : Fin N, S i j - 1| ≤ c₃ / N)
    (hlb : ∀ i j : Fin N, i ≠ j → c₁ / N ≤ S i j) (hub : ∀ i j : Fin N, S i j ≤ c₂ / N) :
    IsAsymptoticWignerMatrix (symmMatrixOfCoords (N := N))
      (twoPointEnsembleMeasure S M₃) c₁ c₂ c₃ := by
  have hS_off (i j : Fin N) (hij : i ≠ j) : 0 < S i j :=
    lt_of_lt_of_le (div_pos hc₁ (Nat.cast_pos.mpr hN)) (hlb i j hij)
  have hsp := twoPoint_coord_spec S M₃ hS_diag hS_off
  rw [twoPointEnsembleMeasure_def]
  exact isAsymptoticWignerMatrix_of_pi (twoPointCoordMeasure S M₃) S hc₁ hc₁₂ hc₃ hS_sym hrow
    hlb hub (fun p ↦ (hsp p).1) (fun p ↦ (hsp p).2.1) (fun p ↦ (hsp p).2.2)
/-- Support entry bound for `twoPointEnsembleMeasure S M₃`: a.e. every entry satisfies
`‖symmMatrixOfCoords x i j‖ ≤ (C₃ / c₁ + √c₂) / √N`. -/
theorem ae_norm_symmMatrixOfCoords_twoPointEnsembleMeasure_le {N : ℕ}
    {S M₃ : Matrix (Fin N) (Fin N) ℝ} {c₁ c₂ C₃ : ℝ}
    (hN : 1 ≤ N) (hc₁ : 0 < c₁) (hC₃ : 0 ≤ C₃)
    (hS_diag : ∀ i, 0 ≤ S i i) (hlb : ∀ i j : Fin N, i ≠ j → c₁ / N ≤ S i j)
    (hub : ∀ i j : Fin N, S i j ≤ c₂ / N)
    (hM₃ : ∀ i j : Fin N, |M₃ i j| ≤ C₃ * (N : ℝ) ^ (-(3 : ℝ) / 2)) :
    ∀ᵐ x ∂twoPointEnsembleMeasure S M₃, ∀ i j : Fin N,
      ‖symmMatrixOfCoords x i j‖ ≤ (C₃ / c₁ + Real.sqrt c₂) / Real.sqrt N := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hspos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hNpos
  have hcoord (p : GoeUpTri N) :
      ∀ᵐ x ∂Measure.pi (twoPointCoordMeasure S M₃),
        |x p| ≤ (C₃ / c₁ + Real.sqrt c₂) / Real.sqrt N := by
    have hqp := (measurePreserving_eval (twoPointCoordMeasure S M₃) p).quasiMeasurePreserving
    refine hqp.ae (p := fun t : ℝ ↦ |t| ≤ (C₃ / c₁ + Real.sqrt c₂) / Real.sqrt N) ?_
    dsimp only [twoPointCoordMeasure]; split_ifs with hEq
    · have h0 : 0 ≤ S p.val.1 p.val.2 := by rw [← hEq]; exact hS_diag p.val.1
      filter_upwards [(symmTwoPointMeasure_moments h0).2.2.2] with t ht
      refine ht.trans ?_
      have hc₂_nn : 0 ≤ c₂ := by
        have hu := hub p.val.1 p.val.2
        exact (div_nonneg_iff.mp (h0.trans hu)).elim And.left fun h ↦ by linarith
      have h1 : Real.sqrt (S p.val.1 p.val.2) ≤ Real.sqrt c₂ / Real.sqrt N := by
        rw [← Real.sqrt_div hc₂_nn]; exact Real.sqrt_le_sqrt (hub p.val.1 p.val.2)
      exact h1.trans (div_le_div_of_nonneg_right (by linarith [div_nonneg hC₃ hc₁.le]) hspos.le)
    · have hvpos : 0 < S p.val.1 p.val.2 :=
        lt_of_lt_of_le (div_pos hc₁ hNpos) (hlb p.val.1 p.val.2 hEq)
      filter_upwards [(twoPointMatchMeasure_moments hvpos).2.2.2] with t ht
      refine ht.trans ?_
      have h1 : |M₃ p.val.1 p.val.2 / S p.val.1 p.val.2| ≤ (C₃ / c₁) / Real.sqrt N := by
        rw [abs_div, abs_of_pos hvpos]
        refine (div_le_div₀ (by positivity : 0 ≤ C₃ * (N : ℝ) ^ (-(3 : ℝ) / 2))
          (hM₃ p.val.1 p.val.2) (div_pos hc₁ hNpos) (hlb p.val.1 p.val.2 hEq)).trans_eq ?_
        rw [div_div_eq_mul_div, show C₃ * (N : ℝ) ^ (-(3 : ℝ) / 2) * (N : ℝ) =
            C₃ * ((N : ℝ) ^ (-(3 : ℝ) / 2) * (N : ℝ) ^ (1 : ℝ)) by rw [Real.rpow_one]; ring,
          ← Real.rpow_add hNpos, show -(3 : ℝ) / 2 + 1 = -(1 / 2) by ring,
          Real.rpow_neg hNpos.le, ← Real.sqrt_eq_rpow]
        field_simp [hc₁.ne', hspos.ne']
      have hc₂_nn : 0 ≤ c₂ := by
        have hu := hub p.val.1 p.val.2
        exact (div_nonneg_iff.mp (hvpos.le.trans hu)).elim And.left fun h ↦ by linarith
      have h2 : Real.sqrt (S p.val.1 p.val.2) ≤ Real.sqrt c₂ / Real.sqrt N := by
        rw [← Real.sqrt_div hc₂_nn]; exact Real.sqrt_le_sqrt (hub p.val.1 p.val.2)
      linarith [add_div (C₃ / c₁) (Real.sqrt c₂) (Real.sqrt N)]
  rw [twoPointEnsembleMeasure_def]
  filter_upwards [ae_all_iff.mpr hcoord] with x hx i j
  by_cases h : i ≤ j
  · rw [symmMatrixOfCoords_apply_of_le _ h, Complex.norm_real, Real.norm_eq_abs]
    exact hx ⟨(i, j), h⟩
  · rw [symmMatrixOfCoords_apply_of_gt _ (lt_of_not_ge h), Complex.norm_real, Real.norm_eq_abs]
    exact hx ⟨(j, i), le_of_not_ge h⟩
/-- Exact variance identity for `symmMatrixOfCoords` under `gaussEnsembleMeasure S`. -/
theorem integral_norm_sq_symmMatrixOfCoords_gaussEnsembleMeasure {N : ℕ}
    {S : Matrix (Fin N) (Fin N) ℝ} (hS_sym : S.IsSymm) (hS_nn : ∀ i j, 0 ≤ S i j)
    (i j : Fin N) :
    ∫ x, ‖symmMatrixOfCoords x i j‖ ^ 2 ∂gaussEnsembleMeasure S = S i j := by
  rw [gaussEnsembleMeasure_def]
  exact (symmMatrixOfCoords_entry_moments_of_pi
    (fun p : GoeUpTri N ↦ gaussianReal 0 (Real.toNNReal (S p.val.1 p.val.2))) S hS_sym
    (fun _ ↦ memLp_id_gaussianReal 2) (fun _ ↦ integral_id_gaussianReal)
    (fun p ↦ by rw [integral_sq_gaussianReal]; simp [Real.coe_toNNReal _ (hS_nn p.val.1 p.val.2)])
    i j).2.2.2
/-- `(symmMatrixOfCoords, gaussEnsembleMeasure S)` is an asymptotic Wigner matrix
with exact variance matrix `S`. -/
theorem isAsymptoticWignerMatrix_gaussEnsembleMeasure {N : ℕ}
    {S : Matrix (Fin N) (Fin N) ℝ} {c₁ c₂ c₃ : ℝ}
    (hc₁ : 0 < c₁) (hc₁₂ : c₁ ≤ c₂) (hc₃ : 0 ≤ c₃) (hS_sym : S.IsSymm)
    (hS_nn : ∀ i j, 0 ≤ S i j)
    (hrow : ∀ i : Fin N, |∑ j : Fin N, S i j - 1| ≤ c₃ / N)
    (hlb : ∀ i j : Fin N, i ≠ j → c₁ / N ≤ S i j) (hub : ∀ i j : Fin N, S i j ≤ c₂ / N) :
    IsAsymptoticWignerMatrix (symmMatrixOfCoords (N := N))
      (gaussEnsembleMeasure S) c₁ c₂ c₃ := by
  rw [gaussEnsembleMeasure_def]
  exact isAsymptoticWignerMatrix_of_pi
    (fun p : GoeUpTri N ↦ gaussianReal 0 (Real.toNNReal (S p.val.1 p.val.2))) S
    hc₁ hc₁₂ hc₃ hS_sym hrow hlb hub
    (fun _ ↦ memLp_id_gaussianReal 2) (fun _ ↦ integral_id_gaussianReal)
    (fun p ↦ by rw [integral_sq_gaussianReal]; simp [Real.coe_toNNReal _ (hS_nn p.val.1 p.val.2)])
/-- Standard GOE variance matrix `S_GOE(i, j) = (if i = j then 2 else 1) / N`. -/
def goeVarianceMatrix (N : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦ (if i = j then (2 : ℝ) else 1) / (N : ℝ)
/-- Definitional expansion of `goeVarianceMatrix`. -/
theorem goeVarianceMatrix_def (N : ℕ) :
    goeVarianceMatrix N = Matrix.of fun i j ↦ (if i = j then (2 : ℝ) else 1) / (N : ℝ) := (rfl)
/-- Entry evaluation of `goeVarianceMatrix`. -/
@[simp] theorem goeVarianceMatrix_apply (N : ℕ) (i j : Fin N) :
    goeVarianceMatrix N i j = (if i = j then (2 : ℝ) else 1) / (N : ℝ) := (rfl)
/-- **Exact GOE pushforward identity**: pushing `gaussEnsembleMeasure (goeVarianceMatrix N)`
forward by `symmMatrixOfCoords` equals `(gaussianMatrixMeasure N).map (gaussianEnsemble 1 N)`. -/
theorem gaussEnsembleMeasure_goe_map_eq (N : ℕ) :
    (gaussEnsembleMeasure (goeVarianceMatrix N)).map symmMatrixOfCoords =
      (gaussianMatrixMeasure N).map (gaussianEnsemble 1 N) := by
  by_cases hN : N = 0
  · subst hN
    have hm0 : Measurable (gaussianEnsemble 1 0) := Measurable.of_eval fun i ↦ Fin.elim0 i
    ext s hs
    by_cases hne : s.Nonempty
    · obtain ⟨A₀, hA₀⟩ := hne
      have hsU : s = Set.univ := Set.eq_univ_of_forall fun A ↦ by rwa [Subsingleton.elim A A₀]
      rw [hsU, Measure.map_apply (continuous_symmMatrixOfCoords 0).measurable MeasurableSet.univ,
        Measure.map_apply hm0 MeasurableSet.univ, Set.preimage_univ, Set.preimage_univ,
        measure_univ, measure_univ]
    · rw [Set.not_nonempty_iff_eq_empty.mp hne, measure_empty, measure_empty]
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
  let c (p : GoeUpTri N) : ℝ := (Real.sqrt N)⁻¹ * (if p.val.1 = p.val.2 then Real.sqrt 2 else 1)
  let coordMap (g : Fin N × Fin N → ℝ) : GoeUpTri N → ℝ := fun p ↦ c p * g p.val
  have hcm_meas : Measurable coordMap :=
    Measurable.of_eval fun p ↦ measurable_const.mul (measurable_pi_apply p.val)
  have hcomp : symmMatrixOfCoords ∘ coordMap = gaussianEnsemble 1 N := by
    funext g; ext i j
    rcases lt_trichotomy i j with hij | rfl | hji
    · rw [Function.comp_apply, symmMatrixOfCoords_apply_of_le _ hij.le,
        gaussianEnsemble_apply_of_lt_of_eq_one g rfl hij]; simp [coordMap, c, hij.ne]
    · rw [Function.comp_apply, symmMatrixOfCoords_apply_of_le _ le_rfl,
        gaussianEnsemble_apply_self_of_eq_one g rfl i]; simp [coordMap, c, mul_assoc]
    · rw [Function.comp_apply, symmMatrixOfCoords_apply_of_gt _ hji,
        gaussianEnsemble_apply_of_gt_of_eq_one g rfl hji]; simp [coordMap, c, hji.ne]
  have hmap_coord : (gaussianMatrixMeasure N).map coordMap =
      gaussEnsembleMeasure (goeVarianceMatrix N) := by
    rw [gaussEnsembleMeasure_def]; refine (Measure.pi_eq fun s hs ↦ ?_).symm
    rw [Measure.map_apply hcm_meas (.univ_pi hs)]
    let t : Fin N × Fin N → Set ℝ := fun q ↦
      if h : q.1 ≤ q.2 then (fun y ↦ c ⟨q, h⟩ * y) ⁻¹' s ⟨q, h⟩ else Set.univ
    have hpre : coordMap ⁻¹' Set.univ.pi s = Set.univ.pi t := by
      ext g; simp only [Set.mem_preimage, mem_univ_pi, t]
      exact ⟨fun hg q ↦ by
        split_ifs with h
        · exact hg ⟨q, h⟩
        · trivial, fun hg p ↦ by simpa [p.property] using hg p.val⟩
    rw [hpre, gaussianMatrixMeasure_def, Measure.pi_pi]
    have hprod_split : (∏ q : Fin N × Fin N, gaussianReal 0 1 (t q)) =
        ∏ p : GoeUpTri N, gaussianReal 0 1 ((fun y ↦ c p * y) ⁻¹' s p) := by
      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun q : Fin N × Fin N ↦ q.1 ≤ q.2)]
      have h1 : (∏ q ∈ Finset.univ.filter (fun q : Fin N × Fin N ↦ ¬ q.1 ≤ q.2),
          gaussianReal 0 1 (t q)) = 1 :=
        Finset.prod_eq_one fun q hq ↦ by simp [t, (Finset.mem_filter.mp hq).2]
      rw [h1, mul_one]
      exact Finset.prod_bij (fun (q : Fin N × Fin N) hq ↦ ⟨q, (Finset.mem_filter.mp hq).2⟩)
        (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congr_arg Subtype.val h)
        (fun p _ ↦ ⟨p.val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, p.property⟩, rfl⟩)
        fun q hq ↦ by simp [t, (Finset.mem_filter.mp hq).2]
    rw [hprod_split]
    refine Finset.prod_congr rfl fun p _ ↦ ?_
    have hmp := Measure.map_apply (μ := gaussianReal 0 1)
      (f := fun y : ℝ ↦ c p * y) (measurable_const.mul measurable_id) (hs p)
    rw [← hmp, gaussianReal_map_const_mul, mul_zero]; congr 1; congr 1; apply NNReal.eq
    change c p ^ 2 * 1 = ((goeVarianceMatrix N p.val.1 p.val.2).toNNReal : ℝ)
    have hgoe_nn : 0 ≤ (if p.val.1 = p.val.2 then (2 : ℝ) else 1) / (N : ℝ) := by
      split_ifs <;> positivity
    rw [mul_one, goeVarianceMatrix_apply, Real.coe_toNNReal _ hgoe_nn]; dsimp only [c]
    by_cases hEq : p.val.1 = p.val.2
    · simp [hEq, mul_pow, inv_pow, Real.sq_sqrt hNpos.le, Real.sq_sqrt zero_le_two, div_eq_inv_mul]
    · simp [hEq, inv_pow, Real.sq_sqrt hNpos.le, div_eq_inv_mul]
  rw [← hmap_coord, Measure.map_map (continuous_symmMatrixOfCoords N).measurable hcm_meas, hcomp]

/-! ### 3. Diagonal adjustment, exact row-sum-1 rescaling, and order-1 Gaussian divisibility -/
/-- Diagonal-adjusted variance matrix with uniform row sum `1 + (c₃ + 2 c₂) / N`. -/
def diagAdjVariance {N : ℕ} (S : Matrix (Fin N) (Fin N) ℝ) (c₂ c₃ : ℝ) :
    Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦
    if i = j then 1 + (c₃ + 2 * c₂) / (N : ℝ) - ∑ k ∈ Finset.univ.erase i, S i k else S i j
/-- Definitional expansion of `diagAdjVariance`. -/
theorem diagAdjVariance_def {N : ℕ} (S : Matrix (Fin N) (Fin N) ℝ) (c₂ c₃ : ℝ) :
    diagAdjVariance S c₂ c₃ = Matrix.of fun i j ↦
      if i = j then 1 + (c₃ + 2 * c₂) / (N : ℝ) - ∑ k ∈ Finset.univ.erase i, S i k
      else S i j := (rfl)
/-- Rescaled adjusted variance matrix with exact row sum `1`. -/
def rescaledAdjVariance {N : ℕ} (S : Matrix (Fin N) (Fin N) ℝ) (c₂ c₃ : ℝ) :
    Matrix (Fin N) (Fin N) ℝ :=
  (1 + (c₃ + 2 * c₂) / (N : ℝ))⁻¹ • diagAdjVariance S c₂ c₃
/-- Definitional expansion of `rescaledAdjVariance`. -/
theorem rescaledAdjVariance_def {N : ℕ} (S : Matrix (Fin N) (Fin N) ℝ) (c₂ c₃ : ℝ) :
    rescaledAdjVariance S c₂ c₃ =
      (1 + (c₃ + 2 * c₂) / (N : ℝ))⁻¹ • diagAdjVariance S c₂ c₃ := (rfl)
/-- Lower off-diagonal constant `c₀ = min c₁ (2 c₂) / 2` for order-1 divisibility. -/
def divisibleConst (c₁ c₂ : ℝ) : ℝ := min c₁ (2 * c₂) / 2
/-- Definitional expansion of `divisibleConst`. -/
theorem divisibleConst_def (c₁ c₂ : ℝ) : divisibleConst c₁ c₂ = min c₁ (2 * c₂) / 2 := (rfl)
/-- Order-1 Gaussian divisibility time `t_div = min (c₀ / 4) (1 / 2)` (independent of `N`). -/
def twDivisTime₁ (c₁ c₂ : ℝ) : ℝ := min (divisibleConst c₁ c₂ / 4) (1 / 2)
/-- Definitional expansion of `twDivisTime₁`. -/
theorem twDivisTime_def₁ (c₁ c₂ : ℝ) :
    twDivisTime₁ c₁ c₂ = min (divisibleConst c₁ c₂ / 4) (1 / 2) := (rfl)
/-- `0 < twDivisTime₁ c₁ c₂` whenever `0 < c₁` and `0 < c₂`. -/
private lemma divisibleTime_pos₁ {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) :
    0 < twDivisTime₁ c₁ c₂ := by
  rw [twDivisTime_def₁, divisibleConst_def]; positivity
/-- `twDivisTime₁ c₁ c₂ ≤ 1 / 2`. -/
theorem divisibleTime_le_half (c₁ c₂ : ℝ) : twDivisTime₁ c₁ c₂ ≤ 1 / 2 := min_le_right _ _
/-- Base variance matrix `S₀ = (1 - t_div)⁻¹ (S_rescaled - t_div S_GOE)` in the order-1
Gaussian divisibility decomposition. -/
def baseDivVariance {N : ℕ} (S : Matrix (Fin N) (Fin N) ℝ) (c₁ c₂ c₃ : ℝ) :
    Matrix (Fin N) (Fin N) ℝ :=
  (1 - twDivisTime₁ c₁ c₂)⁻¹ •
    (rescaledAdjVariance S c₂ c₃ - twDivisTime₁ c₁ c₂ • goeVarianceMatrix N)
/-- Definitional expansion of `baseDivVariance`. -/
theorem baseDivVariance_def {N : ℕ} (S : Matrix (Fin N) (Fin N) ℝ) (c₁ c₂ c₃ : ℝ) :
    baseDivVariance S c₁ c₂ c₃ = (1 - twDivisTime₁ c₁ c₂)⁻¹ •
      (rescaledAdjVariance S c₂ c₃ - twDivisTime₁ c₁ c₂ • goeVarianceMatrix N) := (rfl)
/-- Symmetry of `diagAdjVariance`. -/
theorem diagAdjVariance_isSymm {N : ℕ} {S : Matrix (Fin N) (Fin N) ℝ} (hS : S.IsSymm)
    (c₂ c₃ : ℝ) : (diagAdjVariance S c₂ c₃).IsSymm := by
  ext i j; simp only [Matrix.transpose_apply, diagAdjVariance_def, Matrix.of_apply]
  by_cases hij : i = j
  · subst hij; simp
  · simp only [hij, Ne.symm hij, ↓reduceIte]; exact congr_fun (congr_fun hS i) j
/-- Symmetry of `rescaledAdjVariance`. -/
theorem rescaledAdjVariance_isSymm {N : ℕ} {S : Matrix (Fin N) (Fin N) ℝ} (hS : S.IsSymm)
    (c₂ c₃ : ℝ) : (rescaledAdjVariance S c₂ c₃).IsSymm := by
  rw [rescaledAdjVariance_def, Matrix.IsSymm, Matrix.transpose_smul, diagAdjVariance_isSymm hS]
/-- Symmetry of `baseDivVariance`. -/
theorem baseDivVariance_isSymm {N : ℕ} {S : Matrix (Fin N) (Fin N) ℝ} (hS : S.IsSymm)
    (c₁ c₂ c₃ : ℝ) : (baseDivVariance S c₁ c₂ c₃).IsSymm := by
  rw [baseDivVariance_def, Matrix.IsSymm, Matrix.transpose_smul, Matrix.transpose_sub,
    Matrix.transpose_smul, rescaledAdjVariance_isSymm hS]
  congr 2; ext i j; simp [goeVarianceMatrix_apply, eq_comm]
/-- Row sum of `diagAdjVariance` equals `1 + (c₃ + 2 c₂) / N`. -/
theorem sum_diagAdjVariance_row {N : ℕ} (S : Matrix (Fin N) (Fin N) ℝ) (c₂ c₃ : ℝ) (i : Fin N) :
    ∑ j : Fin N, diagAdjVariance S c₂ c₃ i j = 1 + (c₃ + 2 * c₂) / (N : ℝ) := by
  have hoff : ∑ k ∈ Finset.univ.erase i, diagAdjVariance S c₂ c₃ i k =
      ∑ k ∈ Finset.univ.erase i, S i k :=
    Finset.sum_congr rfl fun k hk ↦ by
      simp [diagAdjVariance_def, Ne.symm (Finset.mem_erase.mp hk).1]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), hoff]; simp [diagAdjVariance_def]
/-- Exact row sum `1` for `rescaledAdjVariance`. -/
theorem sum_rescaledAdjVariance_row_eq_one {N : ℕ} (S : Matrix (Fin N) (Fin N) ℝ) {c₂ c₃ : ℝ}
    (hc₂ : 0 < c₂) (hc₃ : 0 ≤ c₃) (i : Fin N) :
    ∑ j : Fin N, rescaledAdjVariance S c₂ c₃ i j = 1 := by
  simp_rw [rescaledAdjVariance_def, Matrix.smul_apply, smul_eq_mul]
  rw [← Finset.mul_sum, sum_diagAdjVariance_row, inv_mul_cancel₀ (by positivity)]
/-- Diagonal shift bound `|S_adj(i, i) - S(i, i)| ≤ (2 c₃ + 3 c₂) / N` (and `≥ 2 c₂ / N`). -/
theorem abs_diagAdjVariance_sub_le {N : ℕ} {S : Matrix (Fin N) (Fin N) ℝ} {c₂ c₃ : ℝ}
    (hc₂ : 0 < c₂) (hrow : ∀ i : Fin N, |∑ j : Fin N, S i j - 1| ≤ c₃ / N) (i : Fin N) :
    2 * c₂ / (N : ℝ) ≤ diagAdjVariance S c₂ c₃ i i - S i i ∧
    |diagAdjVariance S c₂ c₃ i i - S i i| ≤ (2 * c₃ + 3 * c₂) / (N : ℝ) := by
  have hdiff : diagAdjVariance S c₂ c₃ i i - S i i =
      (c₃ + 2 * c₂) / (N : ℝ) - (∑ j : Fin N, S i j - 1) := by
    have hsum := Finset.add_sum_erase Finset.univ (fun k ↦ S i k) (Finset.mem_univ i)
    simp only [diagAdjVariance_def, Matrix.of_apply, ↓reduceIte]; linarith
  obtain ⟨hlo, hhi⟩ := abs_le.mp (hrow i)
  have hdiv : 0 ≤ c₂ / (N : ℝ) := div_nonneg hc₂.le (Nat.cast_nonneg N)
  have h0 : 2 * c₂ / (N : ℝ) = 2 * (c₂ / (N : ℝ)) := by ring
  have h1 : (c₃ + 2 * c₂) / (N : ℝ) = c₃ / (N : ℝ) + 2 * (c₂ / (N : ℝ)) := by ring
  have h2 : (2 * c₃ + 3 * c₂) / (N : ℝ) = 2 * (c₃ / (N : ℝ)) + 3 * (c₂ / (N : ℝ)) := by ring
  refine ⟨by rw [hdiff]; linarith, by rw [hdiff, abs_le]; constructor <;> linarith⟩
/-- Exact row sum of `baseDivVariance`: `1 - (t_div / (1 - t_div)) / N` (within `1 / N` of `1`). -/
theorem sum_baseDivVariance_row {N : ℕ} (hN : 1 ≤ N) (S : Matrix (Fin N) (Fin N) ℝ)
    {c₁ c₂ c₃ : ℝ} (hc₂ : 0 < c₂) (hc₃ : 0 ≤ c₃) (i : Fin N) :
    ∑ j : Fin N, baseDivVariance S c₁ c₂ c₃ i j =
      1 - (twDivisTime₁ c₁ c₂ / (1 - twDivisTime₁ c₁ c₂)) / (N : ℝ) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have h1t : (1 : ℝ) - twDivisTime₁ c₁ c₂ ≠ 0 := by linarith [divisibleTime_le_half c₁ c₂]
  have hgoe_row : ∑ j : Fin N, goeVarianceMatrix N i j = 1 + 1 / (N : ℝ) := by
    have hoff : ∑ k ∈ Finset.univ.erase i, goeVarianceMatrix N i k =
        ∑ _k ∈ Finset.univ.erase i, (1 / (N : ℝ)) :=
      Finset.sum_congr rfl fun k hk ↦ by
        simp [goeVarianceMatrix_apply, Ne.symm (Finset.mem_erase.mp hk).1]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), hoff, Finset.sum_const,
      Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, goeVarianceMatrix_apply, ite_eq_left rfl, Nat.cast_sub hN, Nat.cast_one]
    field_simp [hNpos.ne']; ring
  simp_rw [baseDivVariance_def, Matrix.smul_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, sum_rescaledAdjVariance_row_eq_one S hc₂ hc₃ i,
    ← Finset.mul_sum, hgoe_row]
  field_simp [h1t, hNpos.ne']; ring
/-- Entry bounds and row-sum bound for `baseDivVariance`, certifying it defines a valid
asymptotic Wigner Gaussian ensemble. -/
theorem baseDivVariance_bounds {N : ℕ} {S : Matrix (Fin N) (Fin N) ℝ} {c₁ c₂ c₃ : ℝ}
    (hc₁ : 0 < c₁) (hc₁₂ : c₁ ≤ c₂) (hc₃ : 0 ≤ c₃)
    (hN : max 2 (Nat.ceil (c₃ + 2 * c₂)) ≤ N)
    (hS_diag : ∀ i, 0 ≤ S i i) (hrow : ∀ i : Fin N, |∑ j : Fin N, S i j - 1| ≤ c₃ / N)
    (hlb : ∀ i j : Fin N, i ≠ j → c₁ / N ≤ S i j) (hub : ∀ i j : Fin N, S i j ≤ c₂ / N) :
    (∀ i : Fin N, |∑ j : Fin N, baseDivVariance S c₁ c₂ c₃ i j - 1| ≤ 1 / (N : ℝ)) ∧
    (∀ i j : Fin N, i ≠ j →
      divisibleConst c₁ c₂ / (2 * (N : ℝ)) ≤ baseDivVariance S c₁ c₂ c₃ i j ∧
      baseDivVariance S c₁ c₂ c₃ i j ≤ 4 * (c₃ + 2 * c₂) / (N : ℝ)) ∧
    (∀ i : Fin N, 0 ≤ baseDivVariance S c₁ c₂ c₃ i i ∧
      baseDivVariance S c₁ c₂ c₃ i i ≤ 4 * (c₃ + 2 * c₂) / (N : ℝ)) := by
  have hc₂ : 0 < c₂ := lt_of_lt_of_le hc₁ hc₁₂
  have hN2 : 2 ≤ N := le_trans (le_max_left _ _) hN
  have hN1 : 1 ≤ N := by omega
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
  have hNge : c₃ + 2 * c₂ ≤ (N : ℝ) :=
    le_trans (Nat.le_ceil _) (by exact_mod_cast le_trans (le_max_right _ _) hN)
  let α := 1 + (c₃ + 2 * c₂) / (N : ℝ)
  have hα_ge : 1 ≤ α := by
    dsimp only [α]; linarith [div_nonneg (by linarith : 0 ≤ c₃ + 2 * c₂) hNpos.le]
  have hα_le : α ≤ 2 := by dsimp only [α]; linarith [(div_le_one hNpos).mpr hNge]
  have hα_inv_ge : (1 / 2 : ℝ) ≤ α⁻¹ := by rw [one_div]; exact inv_anti₀ (by linarith) hα_le
  have hα_inv_le : α⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hα_ge
  let c₀ := divisibleConst c₁ c₂
  let t := twDivisTime₁ c₁ c₂
  have hc₀_pos : 0 < c₀ := by dsimp only [c₀, divisibleConst]; positivity
  have hc₀_le1 : c₀ ≤ c₁ / 2 := div_le_div_of_nonneg_right (min_le_left _ _) zero_le_two
  have hc₀_le2 : c₀ ≤ c₂ := by
    have := min_le_right c₁ (2 * c₂); dsimp only [c₀, divisibleConst]; linarith
  have ht_pos : 0 < t := divisibleTime_pos₁ hc₁ hc₂
  have ht_half : t ≤ 1 / 2 := divisibleTime_le_half c₁ c₂
  have ht_c₀ : t ≤ c₀ / 4 := min_le_left _ _
  have h1t_pos : 0 < 1 - t := by linarith
  have h1t_inv_ge : 1 ≤ (1 - t)⁻¹ := (one_le_inv₀ h1t_pos).mpr (by linarith)
  have h1t_inv_le : (1 - t)⁻¹ ≤ 2 := by rw [inv_le_comm₀ h1t_pos zero_lt_two]; linarith
  refine ⟨?_, ?_, ?_⟩
  · intro i
    rw [sum_baseDivVariance_row hN1 S hc₂ hc₃ i, sub_sub_cancel_left, abs_neg,
      abs_of_nonneg (by positivity)]
    refine div_le_div_of_nonneg_right ?_ hNpos.le; rw [div_le_one h1t_pos]; linarith
  · intro i j hij
    have hresc_lb : c₀ / (N : ℝ) ≤ rescaledAdjVariance S c₂ c₃ i j := by
      rw [rescaledAdjVariance_def, Matrix.smul_apply, smul_eq_mul, diagAdjVariance_def,
        Matrix.of_apply, ite_eq_right hij]
      have h1 : (1 / 2 : ℝ) * (c₁ / (N : ℝ)) ≤ α⁻¹ * S i j :=
        mul_le_mul hα_inv_ge (hlb i j hij) (by positivity) (by linarith)
      have h2 : c₀ / (N : ℝ) ≤ (1 / 2 : ℝ) * (c₁ / (N : ℝ)) := by
        rw [show (1 / 2 : ℝ) * (c₁ / (N : ℝ)) = (c₁ / 2) / (N : ℝ) by ring]
        exact div_le_div_of_nonneg_right hc₀_le1 hNpos.le
      exact h2.trans h1
    have hresc_ub : rescaledAdjVariance S c₂ c₃ i j ≤ c₂ / (N : ℝ) := by
      rw [rescaledAdjVariance_def, Matrix.smul_apply, smul_eq_mul, diagAdjVariance_def,
        Matrix.of_apply, ite_eq_right hij]
      exact (mul_le_of_le_one_left ((div_nonneg hc₁.le hNpos.le).trans (hlb i j hij))
        hα_inv_le).trans (hub i j)
    rw [baseDivVariance_def, Matrix.smul_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
      smul_eq_mul, goeVarianceMatrix_apply, ite_eq_right hij]
    have hsub_lb : c₀ / (2 * (N : ℝ)) ≤ rescaledAdjVariance S c₂ c₃ i j - t * (1 / (N : ℝ)) := by
      have : t * (1 / (N : ℝ)) ≤ (c₀ / 4) / (N : ℝ) := by
        rw [mul_one_div]; exact div_le_div_of_nonneg_right ht_c₀ hNpos.le
      have hdiv : c₀ / (2 * (N : ℝ)) = (c₀ / 2) / (N : ℝ) := by ring
      have h1 : (c₀ / 2) / (N : ℝ) ≤ c₀ / (N : ℝ) - (c₀ / 4) / (N : ℝ) := by
        rw [← sub_div]; exact div_le_div_of_nonneg_right (by linarith) hNpos.le
      linarith
    have hsub_nn : 0 ≤ rescaledAdjVariance S c₂ c₃ i j - t * (1 / (N : ℝ)) :=
      (by positivity : (0 : ℝ) ≤ c₀ / (2 * (N : ℝ))).trans hsub_lb
    refine ⟨(le_mul_of_one_le_left (by positivity) h1t_inv_ge).trans
      (mul_le_mul_of_nonneg_left hsub_lb (by positivity)), ?_⟩
    have hsub_ub : rescaledAdjVariance S c₂ c₃ i j - t * (1 / (N : ℝ)) ≤ c₂ / (N : ℝ) := by
      linarith [mul_nonneg ht_pos.le (div_nonneg zero_le_one hNpos.le)]
    calc (1 - t)⁻¹ * (rescaledAdjVariance S c₂ c₃ i j - t * (1 / (N : ℝ)))
        ≤ 2 * (c₂ / (N : ℝ)) := mul_le_mul h1t_inv_le hsub_ub hsub_nn zero_le_two
      _ ≤ 4 * (c₃ + 2 * c₂) / (N : ℝ) := by
          rw [show 2 * (c₂ / (N : ℝ)) = (2 * c₂) / (N : ℝ) by ring]
          exact div_le_div_of_nonneg_right (by linarith) hNpos.le
  · intro i
    obtain ⟨hd_lb, hd_abs⟩ := abs_diagAdjVariance_sub_le hc₂ hrow i
    have hd_ge : 2 * c₂ / (N : ℝ) ≤ diagAdjVariance S c₂ c₃ i i := by linarith [hS_diag i]
    have hd_le : diagAdjVariance S c₂ c₃ i i ≤ (2 * c₃ + 4 * c₂) / (N : ℝ) := by
      have h1 := (abs_le.mp hd_abs).2; have h2 := hub i i
      have h3 : (2 * c₃ + 3 * c₂) / (N : ℝ) + c₂ / (N : ℝ) = (2 * c₃ + 4 * c₂) / (N : ℝ) := by ring
      linarith
    have hresc_lb : c₂ / (N : ℝ) ≤ rescaledAdjVariance S c₂ c₃ i i := by
      rw [rescaledAdjVariance_def, Matrix.smul_apply, smul_eq_mul]
      calc c₂ / (N : ℝ) = (1 / 2 : ℝ) * (2 * c₂ / (N : ℝ)) := by ring
        _ ≤ α⁻¹ * diagAdjVariance S c₂ c₃ i i :=
            mul_le_mul hα_inv_ge hd_ge (by positivity) (by linarith)
    have hresc_ub : rescaledAdjVariance S c₂ c₃ i i ≤ (2 * c₃ + 4 * c₂) / (N : ℝ) := by
      rw [rescaledAdjVariance_def, Matrix.smul_apply, smul_eq_mul]
      exact (mul_le_of_le_one_left ((div_nonneg (by positivity) hNpos.le).trans hd_ge)
        hα_inv_le).trans hd_le
    rw [baseDivVariance_def, Matrix.smul_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
      smul_eq_mul, goeVarianceMatrix_apply, ite_eq_left rfl]
    have hsub_nn : 0 ≤ rescaledAdjVariance S c₂ c₃ i i - t * (2 / (N : ℝ)) := by
      have : t * (2 / (N : ℝ)) ≤ (c₂ / 2) / (N : ℝ) := by
        rw [show t * (2 / (N : ℝ)) = (2 * t) / (N : ℝ) by ring]
        exact div_le_div_of_nonneg_right (by linarith) hNpos.le
      have : (c₂ / 2) / (N : ℝ) ≤ c₂ / (N : ℝ) :=
        div_le_div_of_nonneg_right (by linarith) hNpos.le
      linarith
    refine ⟨mul_nonneg (by positivity) hsub_nn, ?_⟩
    have hsub_ub : rescaledAdjVariance S c₂ c₃ i i - t * (2 / (N : ℝ)) ≤
        (2 * c₃ + 4 * c₂) / (N : ℝ) := by
      linarith [mul_nonneg ht_pos.le (div_nonneg zero_le_two hNpos.le)]
    calc (1 - t)⁻¹ * (rescaledAdjVariance S c₂ c₃ i i - t * (2 / (N : ℝ)))
        ≤ 2 * ((2 * c₃ + 4 * c₂) / (N : ℝ)) :=
          mul_le_mul h1t_inv_le hsub_ub hsub_nn zero_le_two
      _ = 4 * (c₃ + 2 * c₂) / (N : ℝ) := by ring
/-- `(symmMatrixOfCoords, gaussEnsembleMeasure (baseDivVariance S c₁ c₂ c₃))` is a valid
asymptotic Wigner matrix. -/
theorem isAsymptoticWignerMatrix_baseDivVariance {N : ℕ} {S : Matrix (Fin N) (Fin N) ℝ}
    {c₁ c₂ c₃ : ℝ} (hc₁ : 0 < c₁) (hc₁₂ : c₁ ≤ c₂) (hc₃ : 0 ≤ c₃) (hS_sym : S.IsSymm)
    (hN : max 2 (Nat.ceil (c₃ + 2 * c₂)) ≤ N)
    (hS_diag : ∀ i, 0 ≤ S i i) (hrow : ∀ i : Fin N, |∑ j : Fin N, S i j - 1| ≤ c₃ / N)
    (hlb : ∀ i j : Fin N, i ≠ j → c₁ / N ≤ S i j) (hub : ∀ i j : Fin N, S i j ≤ c₂ / N) :
    IsAsymptoticWignerMatrix (symmMatrixOfCoords (N := N))
      (gaussEnsembleMeasure (baseDivVariance S c₁ c₂ c₃))
      (divisibleConst c₁ c₂ / 2) (4 * (c₃ + 2 * c₂)) 1 := by
  obtain ⟨hrow0, hoff0, hdiag0⟩ := baseDivVariance_bounds hc₁ hc₁₂ hc₃ hN hS_diag hrow hlb hub
  have hc₂ : 0 < c₂ := lt_of_lt_of_le hc₁ hc₁₂
  have hc₀_pos : 0 < divisibleConst c₁ c₂ := by rw [divisibleConst_def]; positivity
  have hc₀_le : divisibleConst c₁ c₂ / 2 ≤ 4 * (c₃ + 2 * c₂) := by
    rw [divisibleConst_def]; linarith [min_le_right c₁ (2 * c₂)]
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  refine isAsymptoticWignerMatrix_gaussEnsembleMeasure (by positivity) hc₀_le zero_le_one
    (baseDivVariance_isSymm hS_sym c₁ c₂ c₃) ?_ hrow0
    (fun i j hij ↦ by
      rw [show divisibleConst c₁ c₂ / 2 / (N : ℝ) = divisibleConst c₁ c₂ / (2 * (N : ℝ)) by ring]
      exact (hoff0 i j hij).1)
    (fun i j ↦ by by_cases h : i = j <;> [subst h; exact (hoff0 i j h).2]; exact (hdiag0 i).2)
  intro i j; by_cases h : i = j
  · subst h; exact (hdiag0 i).1
  · exact (by positivity : (0 : ℝ) ≤ divisibleConst c₁ c₂ / (2 * (N : ℝ))).trans (hoff0 i j h).1
/-- **Exact Gaussian divisibility pushforward law** on coordinates:
`gaussEnsembleMeasure (rescaledAdjVariance S c₂ c₃)` equals the pushforward of
`(gaussEnsembleMeasure (baseDivVariance S c₁ c₂ c₃)).prod`
`  (gaussEnsembleMeasure (goeVarianceMatrix N))`
under `(x, y) ↦ fun p ↦ √(1 - t_div) * x p + √t_div * y p`. -/
theorem gaussEnsembleMeasure_rescaledAdjVariance_eq_map_divisible {N : ℕ}
    {S : Matrix (Fin N) (Fin N) ℝ} {c₁ c₂ c₃ : ℝ}
    (hc₁ : 0 < c₁) (hc₁₂ : c₁ ≤ c₂) (hc₃ : 0 ≤ c₃)
    (hN : max 2 (Nat.ceil (c₃ + 2 * c₂)) ≤ N)
    (hS_diag : ∀ i, 0 ≤ S i i) (hrow : ∀ i : Fin N, |∑ j : Fin N, S i j - 1| ≤ c₃ / N)
    (hlb : ∀ i j : Fin N, i ≠ j → c₁ / N ≤ S i j) (hub : ∀ i j : Fin N, S i j ≤ c₂ / N) :
    gaussEnsembleMeasure (rescaledAdjVariance S c₂ c₃) =
      ((gaussEnsembleMeasure (baseDivVariance S c₁ c₂ c₃)).prod
        (gaussEnsembleMeasure (goeVarianceMatrix N))).map
        (fun xy p ↦ Real.sqrt (1 - twDivisTime₁ c₁ c₂) * xy.1 p +
          Real.sqrt (twDivisTime₁ c₁ c₂) * xy.2 p) := by
  have hc₂ : 0 < c₂ := lt_of_lt_of_le hc₁ hc₁₂
  obtain ⟨_, hoff0, hdiag0⟩ := baseDivVariance_bounds hc₁ hc₁₂ hc₃ hN hS_diag hrow hlb hub
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  let t := twDivisTime₁ c₁ c₂
  have ht_pos : 0 < t := divisibleTime_pos₁ hc₁ hc₂
  have ht_half : t ≤ 1 / 2 := divisibleTime_le_half c₁ c₂
  have h1t_pos : 0 < 1 - t := by linarith
  let μ₁ (p : GoeUpTri N) :=
      gaussianReal 0 (Real.toNNReal (baseDivVariance S c₁ c₂ c₃ p.val.1 p.val.2))
  let μ₂ (p : GoeUpTri N) := gaussianReal 0 (Real.toNNReal (goeVarianceMatrix N p.val.1 p.val.2))
  let pairMap : (GoeUpTri N → ℝ) × (GoeUpTri N → ℝ) → (GoeUpTri N → ℝ × ℝ) :=
    fun xy p ↦ (xy.1 p, xy.2 p)
  have hpair_meas : Measurable pairMap :=
    Measurable.of_eval fun p ↦
      ((measurable_pi_apply p).comp measurable_fst).prodMk
        ((measurable_pi_apply p).comp measurable_snd)
  let linCoord : ℝ × ℝ → ℝ := fun z ↦ Real.sqrt (1 - t) * z.1 + Real.sqrt t * z.2
  have hlin_meas : Measurable linCoord := by fun_prop
  have hprod_pi : ((Measure.pi μ₁).prod (Measure.pi μ₂)).map pairMap =
      Measure.pi fun p : GoeUpTri N ↦ (μ₁ p).prod (μ₂ p) :=
    ((measurePreserving_arrowProdEquivProdArrow ℝ ℝ (GoeUpTri N) μ₁ μ₂).symm).map_eq
  have hcoord_law (p : GoeUpTri N) : ((μ₁ p).prod (μ₂ p)).map linCoord =
      gaussianReal 0 (Real.toNNReal (rescaledAdjVariance S c₂ c₃ p.val.1 p.val.2)) := by
    have hfac : linCoord = (fun z : ℝ × ℝ ↦ z.1 + z.2) ∘
        Prod.map (fun a : ℝ ↦ Real.sqrt (1 - t) * a) (fun b : ℝ ↦ Real.sqrt t * b) := rfl
    rw [hfac, ← Measure.map_map (by fun_prop) (by fun_prop),
      ← Measure.map_prod_map _ _ (by fun_prop) (by fun_prop),
      gaussianReal_map_const_mul, gaussianReal_map_const_mul, mul_zero, mul_zero]
    change (gaussianReal 0 _ ∗ gaussianReal 0 _) = _
    rw [gaussianReal_conv_gaussianReal, zero_add]
    congr 1; ext
    have h0_nn : 0 ≤ baseDivVariance S c₁ c₂ c₃ p.val.1 p.val.2 := by
      by_cases hEq : p.val.1 = p.val.2
      · rw [hEq]; exact (hdiag0 p.val.2).1
      · have hc₀ : 0 < divisibleConst c₁ c₂ := by rw [divisibleConst_def]; positivity
        exact (by positivity : (0 : ℝ) ≤ divisibleConst c₁ c₂ / (2 * (N : ℝ))).trans
          (hoff0 p.val.1 p.val.2 hEq).1
    have hgoe_nn : 0 ≤ goeVarianceMatrix N p.val.1 p.val.2 := by
      rw [goeVarianceMatrix_apply]; split_ifs <;> positivity
    have hresc_eq : (1 - t) * baseDivVariance S c₁ c₂ c₃ p.val.1 p.val.2 +
        t * goeVarianceMatrix N p.val.1 p.val.2 = rescaledAdjVariance S c₂ c₃ p.val.1 p.val.2 := by
      rw [baseDivVariance_def, Matrix.smul_apply, Matrix.sub_apply, Matrix.smul_apply,
        smul_eq_mul, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ h1t_pos.ne', one_mul, sub_add_cancel]
    have hresc_nn : 0 ≤ rescaledAdjVariance S c₂ c₃ p.val.1 p.val.2 :=
      hresc_eq ▸ add_nonneg (mul_nonneg h1t_pos.le h0_nn) (mul_nonneg ht_pos.le hgoe_nn)
    simp only [NNReal.coe_add, NNReal.coe_mul, Real.sq_sqrt h1t_pos.le, Real.sq_sqrt ht_pos.le,
      Real.coe_toNNReal _ h0_nn, Real.coe_toNNReal _ hgoe_nn, Real.coe_toNNReal _ hresc_nn]
    exact hresc_eq
  rw [gaussEnsembleMeasure_def, gaussEnsembleMeasure_def, gaussEnsembleMeasure_def]
  have hlin_pi : Measurable (fun z : GoeUpTri N → ℝ × ℝ ↦ fun p ↦ linCoord (z p)) :=
    Measurable.of_eval fun p ↦ hlin_meas.comp (measurable_pi_apply p)
  have hcomp : (fun xy : (GoeUpTri N → ℝ) × (GoeUpTri N → ℝ) ↦ fun p : GoeUpTri N ↦
      Real.sqrt (1 - t) * xy.1 p + Real.sqrt t * xy.2 p) =
      (fun z : GoeUpTri N → ℝ × ℝ ↦ fun p ↦ linCoord (z p)) ∘ pairMap := rfl
  rw [hcomp, ← Measure.map_map hlin_pi hpair_meas, hprod_pi,
    Measure.pi_map_pi (fun _ ↦ hlin_meas.aemeasurable)]
  congr 1; funext p; exact (hcoord_law p).symm
/-- Matrix-level order-1 Gaussian divisibility law: pushing `gaussEnsembleMeasure` of
`rescaledAdjVariance S c₂ c₃` to matrices equals the law of
`√(1 - t_div) • H₀ + √t_div • W_GOE`. -/
theorem gaussEnsembleMeasure_rescaledAdjVariance_map_symmMatrixOfCoords_eq {N : ℕ}
    {S : Matrix (Fin N) (Fin N) ℝ} {c₁ c₂ c₃ : ℝ}
    (hc₁ : 0 < c₁) (hc₁₂ : c₁ ≤ c₂) (hc₃ : 0 ≤ c₃)
    (hN : max 2 (Nat.ceil (c₃ + 2 * c₂)) ≤ N)
    (hS_diag : ∀ i, 0 ≤ S i i) (hrow : ∀ i : Fin N, |∑ j : Fin N, S i j - 1| ≤ c₃ / N)
    (hlb : ∀ i j : Fin N, i ≠ j → c₁ / N ≤ S i j) (hub : ∀ i j : Fin N, S i j ≤ c₂ / N) :
    (gaussEnsembleMeasure (rescaledAdjVariance S c₂ c₃)).map symmMatrixOfCoords =
      ((gaussEnsembleMeasure (baseDivVariance S c₁ c₂ c₃)).prod
        (gaussEnsembleMeasure (goeVarianceMatrix N))).map
        (fun xy ↦ (Real.sqrt (1 - twDivisTime₁ c₁ c₂) : ℂ) • symmMatrixOfCoords xy.1 +
          (Real.sqrt (twDivisTime₁ c₁ c₂) : ℂ) • symmMatrixOfCoords xy.2) := by
  rw [gaussEnsembleMeasure_rescaledAdjVariance_eq_map_divisible hc₁ hc₁₂ hc₃ hN hS_diag hrow
      hlb hub,
    Measure.map_map (continuous_symmMatrixOfCoords N).measurable (by fun_prop)]
  congr 1; funext ⟨x, y⟩; ext i j
  by_cases h : i ≤ j
  · simp [symmMatrixOfCoords_apply_of_le _ h]
  · simp [symmMatrixOfCoords_apply_of_gt _ (lt_of_not_ge h)]
end ProbabilityTheory

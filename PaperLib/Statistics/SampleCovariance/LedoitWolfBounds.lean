module

public import PaperLib.Statistics.SampleCovariance.LedoitWolf
public import PaperLib.Statistics.SampleCovariance.LedoitWolfFluctuations
public import PaperLib.Statistics.SampleCovariance.LedoitWolfMoments
public import PaperLib.Statistics.SampleCovariance.ScaledFrobenius
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Probability.Independence.Basic
public import TauCeti.Analysis.Matrix.SampleSecondMoment

import PaperLib.Probability.Moments.FourthMomentDeviation
import Mathlib.Algebra.Order.Star.Real
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Non-Asymptotic Mean-Squared Error Bounds for the Ledoit–Wolf Estimator

Finite-sample quadratic-mean error bounds for the Ledoit–Wolf sample statistics
$(d_n^2, \bar{b}_n^2, b_n^2, a_n^2)$ and the linear shrinkage estimator $S_n^* - \Sigma_n^*$
(Ledoit and Wolf 2004).

## Main declarations

* `ProbabilityTheory.ledoitWolfBetaBound`,
  `ProbabilityTheory.ledoitWolfDSqMseBound`,
  `ProbabilityTheory.ledoitWolfBBarSqMseBound`: closed-form non-asymptotic upper bounds for
  $\beta_n^2$, $\mathbb{E}[(d_n^2 - \delta_n^2)^2]$, and
  $\mathbb{E}[(\bar{b}_n^2 - \beta_n^2)^2]$.
* `ProbabilityTheory.memLp_ledoitWolfEstimate_apply`,
  `ProbabilityTheory.ledoitWolf_dSq_mse_le`,
  `ProbabilityTheory.ledoitWolf_bBarSq_mse_le`,
  `ProbabilityTheory.ledoitWolf_bSq_mse_le`,
  `ProbabilityTheory.ledoitWolf_aSq_mse_le`,
  `ProbabilityTheory.ledoitWolf_estimate_sub_oracle_mse_le`: finite-sample quadratic-mean error
  bounds for $d_n^2$, $\bar{b}_n^2$, $b_n^2$, $a_n^2$, and $S_n^* - \Sigma_n^*$.

## References

* Javier Enrique Aguilar, Paul-Christian Bürkner, *Dependency-Aware Shrinkage Priors for High
  Dimensional Regression*, arXiv:2505.10715 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter MeasureTheory
open scoped ENNReal InnerProductSpace Matrix Matrix.Norms.L2Operator

namespace ProbabilityTheory

/-! ### 1. Explicit Non-Asymptotic Error Bounds -/

section BoundDefs

/-- Non-asymptotic upper bound on `β_n^2` in dimension `p` with sample size `n`. -/
noncomputable def ledoitWolfBetaBound (p n C₈ CSig : ℝ) : ℝ :=
  (p / n) * (2 * √C₈) + 2 * CSig ^ 2 / n

theorem ledoitWolfBetaBound_def (p n C₈ CSig : ℝ) :
    ledoitWolfBetaBound p n C₈ CSig = (p / n) * (2 * √C₈) + 2 * CSig ^ 2 / n :=
  rfl

@[simp]
theorem ledoitWolfBetaBound_zero_constants (p n : ℝ) :
    ledoitWolfBetaBound p n 0 0 = 0 := by
  simp [ledoitWolfBetaBound]

/-- Non-asymptotic upper bound on `E[(d_n^2 - δ_n^2)^2]`. -/
noncomputable def ledoitWolfDSqMseBound (p n C₈ CSig Cp : ℝ) : ℝ :=
  (64 * CSig ^ 2 * √C₈ +
    32 * (p ^ 2 * C₈ / n ^ 2 + CSig ^ 4) +
    32 * (Cp * (p / n) + 2 * CSig ^ 2 * √C₈ + CSig ^ 4) +
    96 * (C₈ + CSig ^ 4)) / n

theorem ledoitWolfDSqMseBound_def (p n C₈ CSig Cp : ℝ) :
    ledoitWolfDSqMseBound p n C₈ CSig Cp =
      (64 * CSig ^ 2 * √C₈ +
        32 * (p ^ 2 * C₈ / n ^ 2 + CSig ^ 4) +
        32 * (Cp * (p / n) + 2 * CSig ^ 2 * √C₈ + CSig ^ 4) +
        96 * (C₈ + CSig ^ 4)) / n :=
  rfl

@[simp]
theorem ledoitWolfDSqMseBound_zero_constants (p n : ℝ) :
    ledoitWolfDSqMseBound p n 0 0 0 = 0 := by
  simp [ledoitWolfDSqMseBound]

/-- Non-asymptotic upper bound on `E[(b̄_n^2 - β_n^2)^2]`. -/
noncomputable def ledoitWolfBBarSqMseBound (p n C₈ CSig Cp : ℝ) : ℝ :=
  4 * (1 + 2 * (n⁻¹) ^ 2) *
      (8 * (p ^ 2 * C₈ + CSig ^ 4) / n ^ 3 +
        (2 * (4 * (Cp * p + 2 * CSig ^ 2 * √C₈ + CSig ^ 4))) / n ^ 2) +
    4 * (n⁻¹) ^ 2 * ledoitWolfBetaBound p n C₈ CSig ^ 2

theorem ledoitWolfBBarSqMseBound_def (p n C₈ CSig Cp : ℝ) :
    ledoitWolfBBarSqMseBound p n C₈ CSig Cp =
      4 * (1 + 2 * (n⁻¹) ^ 2) *
          (8 * (p ^ 2 * C₈ + CSig ^ 4) / n ^ 3 +
            (2 * (4 * (Cp * p + 2 * CSig ^ 2 * √C₈ + CSig ^ 4))) / n ^ 2) +
        4 * (n⁻¹) ^ 2 * ledoitWolfBetaBound p n C₈ CSig ^ 2 :=
  rfl

@[simp]
theorem ledoitWolfBBarSqMseBound_zero_constants (p n : ℝ) :
    ledoitWolfBBarSqMseBound p n 0 0 0 = 0 := by
  simp [ledoitWolfBBarSqMseBound]

end BoundDefs

/-! ### 2. Elementary Algebraic and Probability Helpers -/

section ErrorBoundHelpers

private lemma sq_min_sub_min_le (x y a b : ℝ) :
    (min x y - min a b) ^ 2 ≤ (x - a) ^ 2 + (y - b) ^ 2 := by
  have habs : |min x y - min a b| ≤ max |x - a| |y - b| := by
    rw [abs_le]
    refine ⟨?_, ?_⟩
    · have hx : -(max |x - a| |y - b|) ≤ x - a := by
        linarith [neg_abs_le (x - a), le_max_left |x - a| |y - b|]
      have hy : -(max |x - a| |y - b|) ≤ y - b := by
        linarith [neg_abs_le (y - b), le_max_right |x - a| |y - b|]
      have ha : min a b - max |x - a| |y - b| ≤ x :=
        le_trans (sub_le_sub_right (min_le_left _ _) _) (by linarith)
      have hb : min a b - max |x - a| |y - b| ≤ y :=
        le_trans (sub_le_sub_right (min_le_right _ _) _) (by linarith)
      linarith [le_min ha hb]
    · have hx : x - a ≤ max |x - a| |y - b| :=
        (le_abs_self (x - a)).trans (le_max_left _ _)
      have hy : y - b ≤ max |x - a| |y - b| :=
        (le_abs_self (y - b)).trans (le_max_right _ _)
      have ha : min x y - max |x - a| |y - b| ≤ a := by
        have := min_le_left x y; linarith
      have hb : min x y - max |x - a| |y - b| ≤ b := by
        have := min_le_right x y; linarith
      linarith [le_min ha hb]
  have hsq := pow_le_pow_left₀ (abs_nonneg _) habs 2
  rw [sq_abs] at hsq
  rcases max_choice |x - a| |y - b| with h | h <;> rw [h] at hsq
  · rw [sq_abs] at hsq
    exact hsq.trans (le_add_of_nonneg_right (sq_nonneg _))
  · rw [sq_abs] at hsq
    exact hsq.trans (le_add_of_nonneg_left (sq_nonneg _))

private lemma shrinkage_weight_diff_sq_mul_le (aSq dSq αSq δSq : ℝ)
    (ha : 0 ≤ aSq) (had : aSq ≤ dSq) (hα : 0 ≤ αSq) (hαδ : αSq ≤ δSq) (hδ : 0 < δSq) :
    ((if dSq = 0 then (0 : ℝ) else aSq / dSq) - αSq / δSq) ^ 2 * dSq ≤
      |aSq - αSq| + |dSq - δSq| := by
  by_cases hd0 : dSq = 0
  · simp only [hd0, ↓reduceIte, mul_zero]
    exact add_nonneg (abs_nonneg _) (abs_nonneg _)
  · have hd_pos : 0 < dSq := lt_of_le_of_ne (ha.trans had) (Ne.symm hd0)
    have hu0 : 0 ≤ aSq / dSq := div_nonneg ha hd_pos.le
    have hu1 : aSq / dSq ≤ 1 := (div_le_one hd_pos).mpr had
    have hv0 : 0 ≤ αSq / δSq := div_nonneg hα hδ.le
    have hv1 : αSq / δSq ≤ 1 := (div_le_one hδ).mpr hαδ
    set u : ℝ := aSq / dSq
    set v : ℝ := αSq / δSq
    have huv1 : |u - v| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    have hmul : |u - v| * dSq = |aSq - v * dSq| := by
      have hu_mul : u * dSq = aSq := div_mul_cancel₀ aSq hd0
      rw [← abs_of_pos hd_pos, ← abs_mul, abs_of_pos hd_pos, sub_mul, hu_mul]
    have htri : |aSq - v * dSq| ≤ |aSq - αSq| + |dSq - δSq| := by
      have hid : aSq - v * dSq = (aSq - αSq) - v * (dSq - δSq) := by
        have hv_eq : v * δSq = αSq := div_mul_cancel₀ αSq hδ.ne'
        linarith
      rw [hid]
      have hsub := abs_sub (aSq - αSq) (v * (dSq - δSq))
      have hv_mul : |v * (dSq - δSq)| ≤ |dSq - δSq| := by
        rw [abs_mul, abs_of_nonneg hv0]
        exact mul_le_of_le_one_left (abs_nonneg _) hv1
      linarith
    simp only [hd0, ↓reduceIte]
    calc (u - v) ^ 2 * dSq = |u - v| * (|u - v| * dSq) := by
          rw [← sq_abs (u - v)]; ring
      _ ≤ 1 * (|u - v| * dSq) :=
          mul_le_mul_of_nonneg_right huv1 (mul_nonneg (abs_nonneg _) hd_pos.le)
      _ = |aSq - v * dSq| := by rw [one_mul, hmul]
      _ ≤ |aSq - αSq| + |dSq - δSq| := htri

private lemma scaledFrobeniusNormSq_vecMulVec_sub_sample_eq
    {κ ι : Type*} [Fintype κ] [Nonempty κ] [Fintype ι]
    (M : κ → Matrix ι ι ℝ) (Sig : Matrix ι ι ℝ) :
    ((Fintype.card κ : ℝ)⁻¹) ^ 2 *
        ∑ j : κ, Matrix.scaledFrobeniusNormSq
          (M j - ((Fintype.card κ : ℝ)⁻¹) • ∑ l : κ, M l) =
      ((Fintype.card κ : ℝ)⁻¹) ^ 2 * ∑ j : κ, Matrix.scaledFrobeniusNormSq (M j - Sig) -
        (Fintype.card κ : ℝ)⁻¹ *
          Matrix.scaledFrobeniusNormSq (((Fintype.card κ : ℝ)⁻¹) • (∑ l : κ, M l) - Sig) := by
  set S : Matrix ι ι ℝ := ((Fintype.card κ : ℝ)⁻¹) • ∑ l : κ, M l
  set Z : κ → Matrix ι ι ℝ := fun j ↦ M j - Sig
  set U : Matrix ι ι ℝ := S - Sig
  have hk0 : (Fintype.card κ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hsumZ : ∑ j : κ, Z j = (Fintype.card κ : ℝ) • U := by
    ext i m
    simp only [Z, U, S, Matrix.sum_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
      Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp [hk0]
  have hdiff : ∀ j : κ, M j - S = Z j - U := fun j ↦ by dsimp [Z, U]; abel
  have hcross : ∑ j : κ, 2 * Matrix.scaledFrobeniusInner (Z j) U =
      2 * (Fintype.card κ : ℝ) * Matrix.scaledFrobeniusNormSq U := by
    rw [← Finset.mul_sum, ← Matrix.scaledFrobeniusInner_sum_left Finset.univ Z U, hsumZ,
      Matrix.scaledFrobeniusInner_smul_left, ← Matrix.scaledFrobeniusNormSq_eq_inner]
    ring
  have hlhs : (∑ j : κ, Matrix.scaledFrobeniusNormSq (M j - S)) =
      (∑ j : κ, Matrix.scaledFrobeniusNormSq (Z j)) -
        (Fintype.card κ : ℝ) * Matrix.scaledFrobeniusNormSq U := by
    simp_rw [hdiff, Matrix.scaledFrobeniusNormSq_sub, Finset.sum_add_distrib,
      Finset.sum_sub_distrib, hcross, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    ring
  change ((Fintype.card κ : ℝ)⁻¹) ^ 2 * ∑ j : κ, Matrix.scaledFrobeniusNormSq (M j - S) =
    ((Fintype.card κ : ℝ)⁻¹) ^ 2 * ∑ j : κ, Matrix.scaledFrobeniusNormSq (Z j) -
      (Fintype.card κ : ℝ)⁻¹ * Matrix.scaledFrobeniusNormSq U
  rw [hlhs]
  field_simp [hk0]

private lemma sum_scaledFrobeniusInner_eq_diag_add_offdiag
    {κ ι : Type*} [Fintype κ] [DecidableEq κ] [Fintype ι] (Z : κ → Matrix ι ι ℝ) :
    (∑ a : κ, ∑ b : κ, Matrix.scaledFrobeniusInner (Z a) (Z b)) =
      (∑ j : κ, Matrix.scaledFrobeniusNormSq (Z j)) +
        ∑ a : κ, ∑ b : κ, if a = b then (0 : ℝ) else Matrix.scaledFrobeniusInner (Z a) (Z b) := by
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have hrow : ∀ b : κ, Matrix.scaledFrobeniusInner (Z a) (Z b) =
      (if a = b then Matrix.scaledFrobeniusNormSq (Z a) else 0) +
        (if a = b then 0 else Matrix.scaledFrobeniusInner (Z a) (Z b)) := fun b ↦ by
    by_cases h : a = b
    · subst h; simp [Matrix.scaledFrobeniusNormSq_eq_inner]
    · simp [h]
  have hsum : (∑ b : κ, Matrix.scaledFrobeniusInner (Z a) (Z b)) =
      ∑ b : κ, ((if a = b then Matrix.scaledFrobeniusNormSq (Z a) else 0) +
        (if a = b then 0 else Matrix.scaledFrobeniusInner (Z a) (Z b))) :=
    Finset.sum_congr rfl fun b _ ↦ hrow b
  rw [hsum, Finset.sum_add_distrib, Finset.sum_ite_eq]
  simp only [Finset.mem_univ, ↓reduceIte]

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

private lemma memLp_div_const {f : Ω → ℝ} {p : ℝ≥0∞} (hf : MemLp f p P) (c : ℝ) :
    MemLp (fun ω ↦ f ω / c) p P := by
  simpa only [div_eq_inv_mul] using hf.const_mul c⁻¹

private lemma memLp2_sq_of_memLp4 [IsProbabilityMeasure P] {f : Ω → ℝ} (hf : MemLp f 4 P) :
    MemLp (fun ω ↦ f ω ^ 2) 2 P :=
  (memLp_two_iff_integrable_sq
    ((continuous_pow 2).comp_aestronglyMeasurable hf.aestronglyMeasurable)).mpr
    (by simpa only [← pow_mul] using integrable_pow_four_of_memLp_four hf)

private lemma integral_abs_le_sqrt_integral_sq [IsProbabilityMeasure P] {f : Ω → ℝ}
    (hf : MemLp f 2 P) :
    ∫ ω, |f ω| ∂P ≤ √(∫ ω, f ω ^ 2 ∂P) := by
  have hf2 : Integrable (fun ω ↦ f ω ^ 2) P := hf.integrable_sq
  have hfa : Integrable (fun ω ↦ |f ω|) P := (hf.integrable one_le_two).abs
  set m : ℝ := ∫ ω, |f ω| ∂P
  have hm_nn : 0 ≤ m := integral_nonneg fun _ ↦ abs_nonneg _
  have h0 : 0 ≤ ∫ ω, (|f ω| - m) ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
  have h12 : Integrable (fun ω ↦ f ω ^ 2 - 2 * m * |f ω|) P := hf2.sub (hfa.const_mul (2 * m))
  have heq : (fun ω ↦ (|f ω| - m) ^ 2) = fun ω ↦ (f ω ^ 2 - 2 * m * |f ω|) + m ^ 2 := by
    ext ω; rw [sub_sq, sq_abs]; ring
  rw [heq, integral_add h12 (integrable_const (m ^ 2)), integral_sub hf2 (hfa.const_mul (2 * m)),
    integral_const_mul, integral_const, probReal_univ, one_smul] at h0
  have hmsq : m ^ 2 ≤ ∫ ω, f ω ^ 2 ∂P := by dsimp only [m] at h0 ⊢; linarith
  rw [← Real.sqrt_sq hm_nn]
  exact Real.sqrt_le_sqrt hmsq

private lemma memLp2_scaledFrobeniusNormSq_sub {ι : Type*} [Fintype ι]
    [IsProbabilityMeasure P] {S : Ω → Matrix ι ι ℝ}
    (hS : ∀ i₁ i₂, MemLp (fun ω ↦ S ω i₁ i₂) 4 P) (A : Matrix ι ι ℝ) :
    MemLp (fun ω ↦ Matrix.scaledFrobeniusNormSq (S ω - A)) 2 P := by
  have heq : (fun ω ↦ Matrix.scaledFrobeniusNormSq (S ω - A)) =
      fun ω ↦ (∑ i₁ : ι, ∑ i₂ : ι, (S ω i₁ i₂ - A i₁ i₂) ^ 2) / (Fintype.card ι : ℝ) := by
    ext ω; rw [Matrix.scaledFrobeniusNormSq_eq_sum_sq]; rfl
  rw [heq]
  exact memLp_div_const (memLp_finsetSum Finset.univ fun i₁ _ ↦
    memLp_finsetSum Finset.univ fun i₂ _ ↦ memLp2_sq_of_memLp4 ((hS i₁ i₂).sub (memLp_const _))) _

private lemma memLp2_sampleDSq {ι : Type*} [Fintype ι] [DecidableEq ι]
    [IsProbabilityMeasure P] {S : Ω → Matrix ι ι ℝ}
    (hS : ∀ i₁ i₂, MemLp (fun ω ↦ S ω i₁ i₂) 4 P) :
    MemLp (fun ω ↦ ledoitWolfSampleDSq (S ω)) 2 P := by
  have hμ : MemLp (fun ω ↦ ledoitWolfSampleMeanEig (S ω)) 4 P := by
    have heq : (fun ω ↦ ledoitWolfSampleMeanEig (S ω)) =
        fun ω ↦ (∑ i : ι, S ω i i) / (Fintype.card ι : ℝ) := by
      ext ω; simp [ledoitWolfSampleMeanEig_def, Matrix.trace, Matrix.diag]
    rw [heq]
    exact memLp_div_const (memLp_finsetSum Finset.univ fun i _ ↦ hS i i) _
  have heq : (fun ω ↦ ledoitWolfSampleDSq (S ω)) =
      fun ω ↦ (∑ i₁ : ι, ∑ i₂ : ι,
        (S ω i₁ i₂ - (if i₁ = i₂ then ledoitWolfSampleMeanEig (S ω) else 0)) ^ 2) /
          (Fintype.card ι : ℝ) := by
    ext ω
    rw [ledoitWolfSampleDSq_def, Matrix.scaledFrobeniusNormSq_eq_sum_sq]
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite,
      mul_one, mul_zero]
  rw [heq]
  refine memLp_div_const (memLp_finsetSum Finset.univ fun i₁ _ ↦
    memLp_finsetSum Finset.univ fun i₂ _ ↦ memLp2_sq_of_memLp4 ?_) _
  by_cases hij : i₁ = i₂
  · subst hij; simp only [ite_true]; exact (hS i₁ i₁).sub hμ
  · simp only [hij, ite_false, sub_zero]; exact hS i₁ i₂

private lemma memLp2_sampleBBarSq {κ ι : Type*} [Fintype κ] [Fintype ι]
    [IsProbabilityMeasure P] {X : κ → Ω → EuclideanSpace ℝ ι} {S : Ω → Matrix ι ι ℝ}
    (hX_meas : ∀ j, Measurable (X j))
    (hX_mem : ∀ j, MemLp (fun ω ↦ ‖X j ω‖ ^ 2) 4 P)
    (hS_mem4 : ∀ i₁ i₂, MemLp (fun ω ↦ S ω i₁ i₂) 4 P) :
    MemLp (fun ω ↦ ledoitWolfSampleBBarSq (S ω) (fun j ↦ X j ω)) 2 P := by
  have heq : (fun ω ↦ ledoitWolfSampleBBarSq (S ω) (fun j ↦ X j ω)) =
      fun ω ↦ ((Fintype.card κ : ℝ)⁻¹) ^ 2 *
        ∑ j : κ, (∑ i₁ : ι, ∑ i₂ : ι, (X j ω i₁ * X j ω i₂ - S ω i₁ i₂) ^ 2) /
          (Fintype.card ι : ℝ) := by
    ext ω
    rw [ledoitWolfSampleBBarSq_def]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Matrix.scaledFrobeniusNormSq_eq_sum_sq]
    simp only [Matrix.sub_apply, Matrix.vecMulVec_apply]
  rw [heq]
  exact (memLp_finsetSum Finset.univ fun j _ ↦
    memLp_div_const (memLp_finsetSum Finset.univ fun i₁ _ ↦
      memLp_finsetSum Finset.univ fun i₂ _ ↦ memLp2_sq_of_memLp4
        ((memLp_coord_mul_of_memLp_norm_sq (hX_meas j) (hX_mem j) i₁ i₂).sub
          (hS_mem4 i₁ i₂))) _).const_mul _

/-- Square-integrability of every entry of the Ledoit–Wolf shrinkage estimator `S_n^*`. -/
theorem memLp_ledoitWolfEstimate_apply {κ ι : Type*} [Fintype κ] [Fintype ι] [DecidableEq ι]
    [IsProbabilityMeasure P] {X : κ → Ω → EuclideanSpace ℝ ι} {S : Ω → Matrix ι ι ℝ}
    (hX_meas : ∀ j, Measurable (X j))
    (hX_mem : ∀ j, MemLp (fun ω ↦ ‖X j ω‖ ^ 2) 4 P)
    (hS_mem4 : ∀ i₁ i₂, MemLp (fun ω ↦ S ω i₁ i₂) 4 P) (i₁ i₂ : ι) :
    MemLp (fun ω ↦ ledoitWolfEstimate (S ω) (fun j ↦ X j ω) i₁ i₂) 2 P := by
  have hS_mem2 : ∀ a b, MemLp (fun ω ↦ S ω a b) 2 P :=
    fun a b ↦ (hS_mem4 a b).mono_exponent (by norm_num : (2 : ℝ≥0∞) ≤ 4)
  have hbd : ∀ ω, |ledoitWolfEstimate (S ω) (fun j ↦ X j ω) i₁ i₂| ≤
      |ledoitWolfSampleMeanEig (S ω)| + |S ω i₁ i₂| := fun ω ↦ by
    rw [ledoitWolfEstimate_def, Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply,
      Matrix.one_apply, smul_eq_mul, smul_eq_mul]
    have hw0 := ledoitWolfShrinkageWeight_nonneg (S ω) (fun j ↦ X j ω)
    have hw1 := ledoitWolfShrinkageWeight_le_one (S ω) (fun j ↦ X j ω)
    by_cases hij : i₁ = i₂
    · simp only [hij, ↓reduceIte, mul_one]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_nonneg hw0, abs_of_nonneg (sub_nonneg.mpr hw1)]
      nlinarith [abs_nonneg (ledoitWolfSampleMeanEig (S ω)), abs_nonneg (S ω i₂ i₂)]
    · simp only [hij, ↓reduceIte, mul_zero, zero_add, abs_mul, abs_of_nonneg (sub_nonneg.mpr hw1)]
      nlinarith [abs_nonneg (ledoitWolfSampleMeanEig (S ω)), abs_nonneg (S ω i₁ i₂)]
  have hm_mem : MemLp (fun ω ↦ ledoitWolfSampleMeanEig (S ω)) 2 P := by
    have heq : (fun ω ↦ ledoitWolfSampleMeanEig (S ω)) =
        fun ω ↦ (∑ i : ι, S ω i i) / (Fintype.card ι : ℝ) := by
      ext ω; simp [ledoitWolfSampleMeanEig_def, Matrix.trace, Matrix.diag]
    rw [heq]; exact memLp_div_const (memLp_finsetSum Finset.univ fun i _ ↦ hS_mem2 i i) _
  refine (hm_mem.abs.add (hS_mem2 i₁ i₂).abs).mono ?_ (ae_of_all _ fun ω ↦ ?_)
  · classical
    have hd_am := (memLp2_sampleDSq hS_mem4).aemeasurable
    have hb_am := (memLp2_sampleBBarSq hX_meas hX_mem hS_mem4).aemeasurable
    have hdiv_am : AEMeasurable
        (fun ω ↦ min (ledoitWolfSampleBBarSq (S ω) (fun j ↦ X j ω)) (ledoitWolfSampleDSq (S ω)) /
          ledoitWolfSampleDSq (S ω)) P := (hb_am.inf hd_am).div hd_am
    have hw_m : AEStronglyMeasurable
        (fun ω ↦ ledoitWolfShrinkageWeight (S ω) (fun j ↦ X j ω)) P := by
      let s0 : Set Ω := (fun ω ↦ ledoitWolfSampleDSq (S ω)) ⁻¹' {0}
      have hs0 : NullMeasurableSet s0 P := hd_am.nullMeasurable (measurableSet_singleton 0)
      have hpw : (fun ω ↦ ledoitWolfShrinkageWeight (S ω) (fun j ↦ X j ω)) =
          s0.piecewise (fun _ ↦ (1 : ℝ))
            (fun ω ↦ min (ledoitWolfSampleBBarSq (S ω) (fun j ↦ X j ω))
              (ledoitWolfSampleDSq (S ω)) / ledoitWolfSampleDSq (S ω)) := by
        ext ω
        by_cases h : ledoitWolfSampleDSq (S ω) = 0
        · simp [s0, Set.piecewise, ledoitWolfShrinkageWeight_def, h]
        · simp [s0, Set.piecewise, ledoitWolfShrinkageWeight_def, ledoitWolfSampleBSq_def, h]
      rw [hpw]
      exact aestronglyMeasurable_const.piecewise hs0 hdiv_am.aestronglyMeasurable.restrict
    simp only [ledoitWolfEstimate_def, Matrix.add_apply, Matrix.smul_apply,
      Matrix.one_apply, smul_eq_mul]
    exact ((hw_m.mul hm_mem.aestronglyMeasurable).mul_const _).add
      ((aestronglyMeasurable_const.sub hw_m).mul (hS_mem2 i₁ i₂).aestronglyMeasurable)
  · dsimp only [Pi.add_apply, Pi.abs_apply]
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _))]
    exact hbd ω

end ErrorBoundHelpers

/-! ### 3. Finite-Sample MSE Bounds for `d_n^2`, `b̄_n^2`, `b_n^2`, `a_n^2`, and `S_n^*` -/

section NonasymptoticBounds

variable {Ω κ ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  [Fintype κ] [Nonempty κ] [Fintype ι] [DecidableEq ι] [Nonempty ι]

/-- Non-asymptotic quadratic-mean error bound for `d_n^2 - δ^2`. -/
theorem ledoitWolf_dSq_mse_le
    {X : κ → Ω → EuclideanSpace ℝ ι} {Sig : Matrix ι ι ℝ}
    (hX_meas : ∀ j, Measurable (X j)) (hX_indep : iIndepFun X P)
    (hX_mem : ∀ j, MemLp (fun ω ↦ ‖X j ω‖ ^ 2) 4 P)
    (hX_cov : ∀ j (i₁ i₂ : ι), ∫ ω, X j ω i₁ * X j ω i₂ ∂P = Sig i₁ i₂)
    {C₈ CSig Cp : ℝ} (hM8 : ∀ j, ∫ ω, (‖X j ω‖ ^ 2 / (Fintype.card ι : ℝ)) ^ 4 ∂P ≤ C₈)
    (hSig : ‖Sig‖ ≤ CSig) (hCp : 0 ≤ Cp)
    (hPair : ∀ a b : κ, a ≠ b →
      ∫ ω, (⟪X a ω, X b ω⟫_ℝ ^ 2 / (Fintype.card ι : ℝ)) ^ 2 ∂P ≤ Cp * (Fintype.card ι : ℝ)) :
    let S : Ω → Matrix ι ι ℝ := fun ω ↦ TauCeti.sampleSecondMoment fun j i ↦ (X j ω) i
    ∫ ω, (ledoitWolfSampleDSq (S ω) - ledoitWolfDeltaSq P S Sig) ^ 2 ∂P ≤
      ledoitWolfDSqMseBound (Fintype.card ι : ℝ) (Fintype.card κ : ℝ) C₈ CSig Cp := by
  classical
  intro S
  have hC₈ : 0 ≤ C₈ := (integral_nonneg fun _ ↦ by positivity).trans (hM8 (Classical.arbitrary κ))
  have hCSig : 0 ≤ CSig := (norm_nonneg Sig).trans hSig
  have hk_pos : (0 : ℝ) < Fintype.card κ := Nat.cast_pos.mpr Fintype.card_pos
  have hk_ge1 : (1 : ℝ) ≤ (Fintype.card κ : ℝ) := by exact_mod_cast (Fintype.card_pos (α := κ))
  let μ : ℝ := ledoitWolfMu Sig
  let A : Matrix ι ι ℝ := Sig - μ • (1 : Matrix ι ι ℝ)
  let Z : κ → Ω → Matrix ι ι ℝ :=
    fun j ω ↦ Matrix.vecMulVec (X j ω).ofLp (X j ω).ofLp - Sig
  let T1 : Ω → ℝ := fun ω ↦ 2 * Matrix.scaledFrobeniusInner A (S ω - Sig)
  let T2 : Ω → ℝ := fun ω ↦ ((Fintype.card κ : ℝ)⁻¹) ^ 2 *
    ∑ j : κ, (Matrix.scaledFrobeniusNormSq (Z j ω) -
      ∫ ω', Matrix.scaledFrobeniusNormSq (Z j ω') ∂P)
  let T3 : Ω → ℝ := fun ω ↦ ((Fintype.card κ : ℝ)⁻¹) ^ 2 *
    ∑ a : κ, ∑ b : κ, if a = b then (0 : ℝ) else Matrix.scaledFrobeniusInner (Z a ω) (Z b ω)
  let T4 : Ω → ℝ := fun ω ↦ (ledoitWolfSampleMeanEig (S ω) - μ) ^ 2
  have hS_mem4 : ∀ i₁ i₂, MemLp (fun ω ↦ S ω i₁ i₂) 4 P :=
    memLp_sampleSecondMoment_apply hX_meas hX_mem
  have hS_mem2 : ∀ i₁ i₂, MemLp (fun ω ↦ S ω i₁ i₂) 2 P :=
    fun i₁ i₂ ↦ (hS_mem4 i₁ i₂).mono_exponent (by norm_num : (2 : ℝ≥0∞) ≤ 4)
  have hS_mean := integral_sampleSecondMoment_apply hX_meas hX_mem hX_cov
  have hδ_sum := ledoitWolfDeltaSq_eq_alphaSq_add_betaSq hS_mem2 hS_mean
  have hβ_eq : ledoitWolfBetaSq P S Sig =
      ((Fintype.card κ : ℝ)⁻¹) ^ 2 * ∑ j : κ, ∫ ω', Matrix.scaledFrobeniusNormSq (Z j ω') ∂P :=
    ledoitWolf_sampleSecondMoment_betaSq_eq hX_meas hX_indep hX_mem hX_cov
  have hU_mem : MemLp (fun ω ↦ Matrix.scaledFrobeniusNormSq (S ω - Sig)) 2 P :=
    memLp2_scaledFrobeniusNormSq_sub hS_mem4 Sig
  have hU_sub : ∀ ω,
      Matrix.scaledFrobeniusNormSq (S ω - Sig) - ledoitWolfBetaSq P S Sig = T2 ω + T3 ω :=
    fun ω ↦ by
      have hnorm2 : Matrix.scaledFrobeniusNormSq (S ω - Sig) =
          ((Fintype.card κ : ℝ)⁻¹) ^ 2 *
            ∑ a : κ, ∑ b : κ, Matrix.scaledFrobeniusInner (Z a ω) (Z b ω) := by
        rw [show S ω - Sig = ((Fintype.card κ : ℝ)⁻¹) • ∑ j : κ, Z j ω from
            sampleSecondMoment_sub_eq_inv_sum (fun j ↦ X j ω) Sig,
          Matrix.scaledFrobeniusNormSq_smul, Matrix.scaledFrobeniusNormSq_eq_inner,
          Matrix.scaledFrobeniusInner_sum_left]
        congr 1
        refine Finset.sum_congr rfl fun a _ ↦ Matrix.scaledFrobeniusInner_sum_right _ _ _
      rw [hnorm2, sum_scaledFrobeniusInner_eq_diag_add_offdiag (fun j ↦ Z j ω), hβ_eq]
      dsimp only [T2, T3]
      rw [Finset.sum_sub_distrib]
      ring
  have hsplit : ∀ ω, ledoitWolfSampleDSq (S ω) - ledoitWolfDeltaSq P S Sig =
      T1 ω + T2 ω + T3 ω - T4 ω := fun ω ↦ by
    have hpy := Matrix.scaledFrobeniusNormSq_eq_sub_sq_add (S ω) μ
    change Matrix.scaledFrobeniusNormSq (S ω - μ • 1) =
      ledoitWolfSampleDSq (S ω) + T4 ω at hpy
    have hnorm1 : Matrix.scaledFrobeniusNormSq (S ω - μ • 1) =
        ledoitWolfAlphaSq Sig + T1 ω + Matrix.scaledFrobeniusNormSq (S ω - Sig) := by
      have hs : S ω - μ • (1 : Matrix ι ι ℝ) = A + (S ω - Sig) := by dsimp [A]; abel
      rw [hs, Matrix.scaledFrobeniusNormSq_add, ledoitWolfAlphaSq_def]
    linarith [hpy, hnorm1, hδ_sum, hU_sub ω]
  have hT1_bound := ledoitWolf_centered_inner_mse_le hX_meas hX_indep hX_mem hX_cov hM8 hSig
  have hT2_bound := ledoitWolf_sampleSecondMoment_diag_var_le hX_meas hX_indep hX_mem hM8 hSig
  have hT3_bound := ledoitWolf_sampleSecondMoment_offdiag_var_le hX_meas hX_indep hX_mem hX_cov
    hM8 hSig hCp hPair
  have hT4_bound := ledoitWolf_meanEig_fourth_le hX_meas hX_indep hX_mem hX_cov hM8 hSig
  have hT1_int : Integrable (fun ω ↦ T1 ω ^ 2) P := by
    have hm : MemLp T1 2 P := by
      have heq : T1 = fun ω ↦ 2 * ((∑ i₁ : ι, ∑ i₂ : ι, A i₁ i₂ * (S ω i₁ i₂ - Sig i₁ i₂)) /
          (Fintype.card ι : ℝ)) := by ext ω; simp [T1, Matrix.scaledFrobeniusInner_apply]
      rw [heq]
      exact (memLp_div_const (memLp_finsetSum Finset.univ fun i₁ _ ↦
        memLp_finsetSum Finset.univ fun i₂ _ ↦
          ((hS_mem2 i₁ i₂).sub (memLp_const _)).const_mul _) _).const_mul 2
    exact hm.integrable_sq
  have hT2_mem : MemLp T2 2 P :=
    (memLp_finsetSum Finset.univ fun j _ ↦
      (memLp2_scaledFrobeniusNormSq_sub
        (S := fun ω' ↦ Matrix.vecMulVec (X j ω').ofLp (X j ω').ofLp)
        (fun i₁ i₂ ↦ memLp_coord_mul_of_memLp_norm_sq (hX_meas j) (hX_mem j) i₁ i₂)
        Sig).sub (memLp_const _)).const_mul _
  have hT2_int : Integrable (fun ω ↦ T2 ω ^ 2) P := hT2_mem.integrable_sq
  have hT3_int : Integrable (fun ω ↦ T3 ω ^ 2) P := by
    have heq3 : (fun ω ↦ T3 ω ^ 2) =
        fun ω ↦ (Matrix.scaledFrobeniusNormSq (S ω - Sig) - ledoitWolfBetaSq P S Sig - T2 ω) ^ 2 :=
      funext fun ω ↦ by rw [hU_sub ω]; ring
    rw [heq3]
    exact ((hU_mem.sub (memLp_const _)).sub hT2_mem).integrable_sq
  have hT4_int : Integrable (fun ω ↦ T4 ω ^ 2) P := by
    have hm : MemLp (fun ω ↦ ledoitWolfSampleMeanEig (S ω) - μ) 4 P := by
      have htr : (fun ω ↦ ledoitWolfSampleMeanEig (S ω) - μ) =
          fun ω ↦ (∑ i : ι, S ω i i) / (Fintype.card ι : ℝ) - μ := by
        ext ω; simp [ledoitWolfSampleMeanEig_def, Matrix.trace, Matrix.diag]
      rw [htr]
      exact (memLp_div_const (memLp_finsetSum Finset.univ fun i _ ↦ hS_mem4 i i) _).sub
        (memLp_const _)
    simpa only [T4, ← pow_mul] using integrable_pow_four_of_memLp_four hm
  have hLHS_int : Integrable (fun ω ↦ (ledoitWolfSampleDSq (S ω) - ledoitWolfDeltaSq P S Sig) ^ 2)
      P := ((memLp2_sampleDSq hS_mem4).sub (memLp_const _)).integrable_sq
  have hpt : ∀ ω, (ledoitWolfSampleDSq (S ω) - ledoitWolfDeltaSq P S Sig) ^ 2 ≤
      4 * (T1 ω ^ 2 + T2 ω ^ 2 + T3 ω ^ 2 + T4 ω ^ 2) := fun ω ↦ by
    rw [hsplit ω]
    nlinarith [sq_nonneg (T1 ω - T2 ω), sq_nonneg (T1 ω - T3 ω), sq_nonneg (T1 ω + T4 ω),
      sq_nonneg (T2 ω - T3 ω), sq_nonneg (T2 ω + T4 ω), sq_nonneg (T3 ω + T4 ω)]
  have h12 : Integrable (fun ω ↦ T1 ω ^ 2 + T2 ω ^ 2) P := hT1_int.add hT2_int
  have h123 : Integrable (fun ω ↦ T1 ω ^ 2 + T2 ω ^ 2 + T3 ω ^ 2) P := h12.add hT3_int
  have hadd1 := integral_add h123 hT4_int
  have hadd2 := integral_add h12 hT3_int
  have hadd3 := integral_add hT1_int hT2_int
  have hk_sq : (Fintype.card κ : ℝ) ≤ (Fintype.card κ : ℝ) ^ 2 := by nlinarith
  have h2_div : 8 * ((Fintype.card ι : ℝ) ^ 2 * C₈ + CSig ^ 4) / (Fintype.card κ : ℝ) ^ 3 ≤
      8 * ((Fintype.card ι : ℝ) ^ 2 * C₈ / (Fintype.card κ : ℝ) ^ 2 + CSig ^ 4) /
        (Fintype.card κ : ℝ) := by
    have hk2 : 1 ≤ (Fintype.card κ : ℝ) ^ 2 := by nlinarith
    have hnum : (Fintype.card ι : ℝ) ^ 2 * C₈ + CSig ^ 4 ≤
        ((Fintype.card ι : ℝ) ^ 2 * C₈ / (Fintype.card κ : ℝ) ^ 2 + CSig ^ 4) *
          (Fintype.card κ : ℝ) ^ 2 := by
      have hcs : CSig ^ 4 ≤ CSig ^ 4 * (Fintype.card κ : ℝ) ^ 2 := by
        nlinarith [sq_nonneg (CSig ^ 2), hk2]
      have hdiv : (Fintype.card ι : ℝ) ^ 2 * C₈ / (Fintype.card κ : ℝ) ^ 2 *
          (Fintype.card κ : ℝ) ^ 2 = (Fintype.card ι : ℝ) ^ 2 * C₈ := by
        field_simp [hk_pos.ne']
      linarith
    calc 8 * ((Fintype.card ι : ℝ) ^ 2 * C₈ + CSig ^ 4) / (Fintype.card κ : ℝ) ^ 3
        ≤ 8 * (((Fintype.card ι : ℝ) ^ 2 * C₈ / (Fintype.card κ : ℝ) ^ 2 + CSig ^ 4) *
            (Fintype.card κ : ℝ) ^ 2) / (Fintype.card κ : ℝ) ^ 3 := by gcongr
      _ = 8 * ((Fintype.card ι : ℝ) ^ 2 * C₈ / (Fintype.card κ : ℝ) ^ 2 + CSig ^ 4) /
            (Fintype.card κ : ℝ) := by field_simp [hk_pos.ne']
  have h3_div : (2 * (4 * (Cp * (Fintype.card ι : ℝ) + 2 * CSig ^ 2 * √C₈ + CSig ^ 4))) /
        (Fintype.card κ : ℝ) ^ 2 ≤
      8 * (Cp * ((Fintype.card ι : ℝ) / (Fintype.card κ : ℝ)) + 2 * CSig ^ 2 * √C₈ + CSig ^ 4) /
        (Fintype.card κ : ℝ) := by
    have hnum : Cp * (Fintype.card ι : ℝ) + 2 * CSig ^ 2 * √C₈ + CSig ^ 4 ≤
        (Cp * ((Fintype.card ι : ℝ) / (Fintype.card κ : ℝ)) + 2 * CSig ^ 2 * √C₈ + CSig ^ 4) *
          (Fintype.card κ : ℝ) := by
      have h1 : Cp * (Fintype.card ι : ℝ) =
          Cp * ((Fintype.card ι : ℝ) / (Fintype.card κ : ℝ)) * (Fintype.card κ : ℝ) := by
        field_simp [hk_pos.ne']
      have h2 : 2 * CSig ^ 2 * √C₈ ≤ 2 * CSig ^ 2 * √C₈ * (Fintype.card κ : ℝ) := by
        have : 0 ≤ 2 * CSig ^ 2 * √C₈ := by positivity
        nlinarith
      have h3 : CSig ^ 4 ≤ CSig ^ 4 * (Fintype.card κ : ℝ) := by
        have : 0 ≤ CSig ^ 4 := by positivity
        nlinarith
      linarith
    calc (2 * (4 * (Cp * (Fintype.card ι : ℝ) + 2 * CSig ^ 2 * √C₈ + CSig ^ 4))) /
          (Fintype.card κ : ℝ) ^ 2
        ≤ (2 * (4 * ((Cp * ((Fintype.card ι : ℝ) / (Fintype.card κ : ℝ)) +
            2 * CSig ^ 2 * √C₈ + CSig ^ 4) * (Fintype.card κ : ℝ)))) /
            (Fintype.card κ : ℝ) ^ 2 := by gcongr
      _ = 8 * (Cp * ((Fintype.card ι : ℝ) / (Fintype.card κ : ℝ)) +
            2 * CSig ^ 2 * √C₈ + CSig ^ 4) / (Fintype.card κ : ℝ) := by
          field_simp [hk_pos.ne']; ring
  have h4_div : 24 * (C₈ + CSig ^ 4) / (Fintype.card κ : ℝ) ^ 2 ≤
      24 * (C₈ + CSig ^ 4) / (Fintype.card κ : ℝ) :=
    div_le_div_of_nonneg_left (by positivity) hk_pos hk_sq
  calc ∫ ω, (ledoitWolfSampleDSq (S ω) - ledoitWolfDeltaSq P S Sig) ^ 2 ∂P
      ≤ ∫ ω, 4 * (T1 ω ^ 2 + T2 ω ^ 2 + T3 ω ^ 2 + T4 ω ^ 2) ∂P :=
        integral_mono hLHS_int ((h123.add hT4_int).const_mul 4) hpt
    _ = 4 * ((∫ ω, T1 ω ^ 2 ∂P) + (∫ ω, T2 ω ^ 2 ∂P) +
          (∫ ω, T3 ω ^ 2 ∂P) + (∫ ω, T4 ω ^ 2 ∂P)) := by
        rw [integral_const_mul, hadd1, hadd2, hadd3]
    _ ≤ 4 * (16 * CSig ^ 2 * √C₈ / (Fintype.card κ : ℝ) +
          8 * ((Fintype.card ι : ℝ) ^ 2 * C₈ / (Fintype.card κ : ℝ) ^ 2 + CSig ^ 4) /
            (Fintype.card κ : ℝ) +
          8 * (Cp * ((Fintype.card ι : ℝ) / (Fintype.card κ : ℝ)) +
            2 * CSig ^ 2 * √C₈ + CSig ^ 4) / (Fintype.card κ : ℝ) +
          24 * (C₈ + CSig ^ 4) / (Fintype.card κ : ℝ)) := by
        gcongr
        · exact hT2_bound.trans h2_div
        · exact hT3_bound.trans h3_div
        · have hT4_eq : (∫ ω, T4 ω ^ 2 ∂P) =
              ∫ ω, (ledoitWolfSampleMeanEig (S ω) - μ) ^ 4 ∂P :=
            congrArg (fun f ↦ ∫ ω, f ω ∂P) (funext fun ω ↦ by dsimp [T4]; ring)
          rw [hT4_eq]
          exact hT4_bound.trans h4_div
    _ = ledoitWolfDSqMseBound (Fintype.card ι : ℝ) (Fintype.card κ : ℝ) C₈ CSig Cp := by
        rw [ledoitWolfDSqMseBound]; ring

/-- Non-asymptotic quadratic-mean error bound for `b̄_n^2 - β^2`. -/
theorem ledoitWolf_bBarSq_mse_le
    {X : κ → Ω → EuclideanSpace ℝ ι} {Sig : Matrix ι ι ℝ}
    (hX_meas : ∀ j, Measurable (X j)) (hX_indep : iIndepFun X P)
    (hX_mem : ∀ j, MemLp (fun ω ↦ ‖X j ω‖ ^ 2) 4 P)
    (hX_cov : ∀ j (i₁ i₂ : ι), ∫ ω, X j ω i₁ * X j ω i₂ ∂P = Sig i₁ i₂)
    {C₈ CSig Cp : ℝ} (hM8 : ∀ j, ∫ ω, (‖X j ω‖ ^ 2 / (Fintype.card ι : ℝ)) ^ 4 ∂P ≤ C₈)
    (hSig : ‖Sig‖ ≤ CSig) (hCp : 0 ≤ Cp)
    (hPair : ∀ a b : κ, a ≠ b →
      ∫ ω, (⟪X a ω, X b ω⟫_ℝ ^ 2 / (Fintype.card ι : ℝ)) ^ 2 ∂P ≤ Cp * (Fintype.card ι : ℝ)) :
    let S : Ω → Matrix ι ι ℝ := fun ω ↦ TauCeti.sampleSecondMoment fun j i ↦ (X j ω) i
    ∫ ω, (ledoitWolfSampleBBarSq (S ω) (fun j ↦ X j ω) - ledoitWolfBetaSq P S Sig) ^ 2 ∂P ≤
      ledoitWolfBBarSqMseBound (Fintype.card ι : ℝ) (Fintype.card κ : ℝ) C₈ CSig Cp := by
  classical
  intro S
  let Z : κ → Ω → Matrix ι ι ℝ :=
    fun j ω ↦ Matrix.vecMulVec (X j ω).ofLp (X j ω).ofLp - Sig
  let U : Ω → ℝ := fun ω ↦ Matrix.scaledFrobeniusNormSq (S ω - Sig)
  let β : ℝ := ledoitWolfBetaSq P S Sig
  let T2 : Ω → ℝ := fun ω ↦ ((Fintype.card κ : ℝ)⁻¹) ^ 2 *
    ∑ j : κ, (Matrix.scaledFrobeniusNormSq (Z j ω) -
      ∫ ω', Matrix.scaledFrobeniusNormSq (Z j ω') ∂P)
  let T3 : Ω → ℝ := fun ω ↦ ((Fintype.card κ : ℝ)⁻¹) ^ 2 *
    ∑ a : κ, ∑ b : κ, if a = b then (0 : ℝ) else Matrix.scaledFrobeniusInner (Z a ω) (Z b ω)
  have hS_mem4 : ∀ i₁ i₂, MemLp (fun ω ↦ S ω i₁ i₂) 4 P :=
    memLp_sampleSecondMoment_apply hX_meas hX_mem
  have hβ_eq : β =
      ((Fintype.card κ : ℝ)⁻¹) ^ 2 * ∑ j : κ, ∫ ω', Matrix.scaledFrobeniusNormSq (Z j ω') ∂P :=
    ledoitWolf_sampleSecondMoment_betaSq_eq hX_meas hX_indep hX_mem hX_cov
  have hU_sub : ∀ ω, U ω - β = T2 ω + T3 ω := fun ω ↦ by
    have hnorm2 : U ω = ((Fintype.card κ : ℝ)⁻¹) ^ 2 *
        ∑ a : κ, ∑ b : κ, Matrix.scaledFrobeniusInner (Z a ω) (Z b ω) := by
      dsimp only [U]
      rw [show S ω - Sig = ((Fintype.card κ : ℝ)⁻¹) • ∑ j : κ, Z j ω from
          sampleSecondMoment_sub_eq_inv_sum (fun j ↦ X j ω) Sig,
        Matrix.scaledFrobeniusNormSq_smul, Matrix.scaledFrobeniusNormSq_eq_inner,
        Matrix.scaledFrobeniusInner_sum_left]
      congr 1
      refine Finset.sum_congr rfl fun a _ ↦ Matrix.scaledFrobeniusInner_sum_right _ _ _
    rw [hnorm2, sum_scaledFrobeniusInner_eq_diag_add_offdiag (fun j ↦ Z j ω), hβ_eq]
    dsimp only [T2, T3]
    rw [Finset.sum_sub_distrib]
    ring
  have hbBar_sub : ∀ ω,
      ledoitWolfSampleBBarSq (S ω) (fun j ↦ X j ω) - β =
        T2 ω - (Fintype.card κ : ℝ)⁻¹ * U ω := fun ω ↦ by
    have hS_avg : S ω = ((Fintype.card κ : ℝ)⁻¹) •
        ∑ j : κ, Matrix.vecMulVec (X j ω).ofLp (X j ω).ofLp :=
      sampleSecondMoment_eq_inv_sum (fun j ↦ X j ω)
    have halg := scaledFrobeniusNormSq_vecMulVec_sub_sample_eq
      (fun j ↦ Matrix.vecMulVec (X j ω).ofLp (X j ω).ofLp) Sig
    rw [← hS_avg] at halg
    have h1 : ledoitWolfSampleBBarSq (S ω) (fun j ↦ X j ω) =
        ((Fintype.card κ : ℝ)⁻¹) ^ 2 * ∑ j : κ, Matrix.scaledFrobeniusNormSq (Z j ω) -
          (Fintype.card κ : ℝ)⁻¹ * U ω := halg
    have h2 : ((Fintype.card κ : ℝ)⁻¹) ^ 2 * ∑ j : κ, Matrix.scaledFrobeniusNormSq (Z j ω) - β =
        T2 ω := by
      rw [hβ_eq]; dsimp only [T2]; rw [Finset.sum_sub_distrib]; ring
    linarith
  have hU_mem : MemLp U 2 P := memLp2_scaledFrobeniusNormSq_sub hS_mem4 Sig
  have hbBar_mem := memLp2_sampleBBarSq hX_meas hX_mem hS_mem4
  have hT2_bound := ledoitWolf_sampleSecondMoment_diag_var_le hX_meas hX_indep hX_mem hM8 hSig
  have hT3_bound := ledoitWolf_sampleSecondMoment_offdiag_var_le hX_meas hX_indep hX_mem hX_cov
    hM8 hSig hCp hPair
  have hβ_bound : β ≤ ledoitWolfBetaBound (Fintype.card ι : ℝ) (Fintype.card κ : ℝ) C₈ CSig :=
    ledoitWolf_sampleSecondMoment_betaSq_le hX_meas hX_indep hX_mem hX_cov hM8 hSig
  have hT23_int : Integrable (fun ω ↦ (T2 ω + T3 ω) ^ 2) P := by
    have heq : (fun ω ↦ (T2 ω + T3 ω) ^ 2) = fun ω ↦ (U ω - β) ^ 2 := by
      ext ω; rw [hU_sub ω]
    rw [heq]; exact (hU_mem.sub (memLp_const β)).integrable_sq
  have hT2_mem : MemLp T2 2 P :=
    (memLp_finsetSum Finset.univ fun j _ ↦
      (memLp2_scaledFrobeniusNormSq_sub
        (S := fun ω' ↦ Matrix.vecMulVec (X j ω').ofLp (X j ω').ofLp)
        (fun i₁ i₂ ↦ memLp_coord_mul_of_memLp_norm_sq (hX_meas j) (hX_mem j) i₁ i₂)
        Sig).sub (memLp_const _)).const_mul _
  have hT2_int : Integrable (fun ω ↦ T2 ω ^ 2) P := hT2_mem.integrable_sq
  have hT3_int : Integrable (fun ω ↦ T3 ω ^ 2) P := by
    have heq3 : (fun ω ↦ T3 ω ^ 2) = fun ω ↦ (U ω - β - T2 ω) ^ 2 :=
      funext fun ω ↦ by rw [hU_sub ω]; ring
    rw [heq3]
    exact ((hU_mem.sub (memLp_const β)).sub hT2_mem).integrable_sq
  have hT23_bound : ∫ ω, (T2 ω + T3 ω) ^ 2 ∂P ≤
      2 * (8 * ((Fintype.card ι : ℝ) ^ 2 * C₈ + CSig ^ 4) / (Fintype.card κ : ℝ) ^ 3 +
        (2 * (4 * (Cp * (Fintype.card ι : ℝ) + 2 * CSig ^ 2 * √C₈ + CSig ^ 4))) /
          (Fintype.card κ : ℝ) ^ 2) := by
    have hpt : ∀ ω, (T2 ω + T3 ω) ^ 2 ≤ 2 * T2 ω ^ 2 + 2 * T3 ω ^ 2 := fun ω ↦ by
      nlinarith [sq_nonneg (T2 ω - T3 ω)]
    calc ∫ ω, (T2 ω + T3 ω) ^ 2 ∂P ≤ ∫ ω, 2 * T2 ω ^ 2 + 2 * T3 ω ^ 2 ∂P :=
          integral_mono hT23_int ((hT2_int.const_mul 2).add (hT3_int.const_mul 2)) hpt
      _ = 2 * (∫ ω, T2 ω ^ 2 ∂P) + 2 * (∫ ω, T3 ω ^ 2 ∂P) := by
          rw [integral_add (hT2_int.const_mul 2) (hT3_int.const_mul 2),
            integral_const_mul, integral_const_mul]
      _ ≤ _ := by linarith [hT2_bound, hT3_bound]
  have hU_sq_bound : ∫ ω, U ω ^ 2 ∂P ≤
      2 * ledoitWolfBetaBound (Fintype.card ι : ℝ) (Fintype.card κ : ℝ) C₈ CSig ^ 2 +
        2 * (2 * (8 * ((Fintype.card ι : ℝ) ^ 2 * C₈ + CSig ^ 4) / (Fintype.card κ : ℝ) ^ 3 +
          (2 * (4 * (Cp * (Fintype.card ι : ℝ) + 2 * CSig ^ 2 * √C₈ + CSig ^ 4))) /
            (Fintype.card κ : ℝ) ^ 2)) := by
    have hpt : ∀ ω, U ω ^ 2 ≤ 2 * β ^ 2 + 2 * (T2 ω + T3 ω) ^ 2 := fun ω ↦ by
      have h1 : U ω = β + (T2 ω + T3 ω) := by linarith [hU_sub ω]
      rw [h1]; nlinarith [sq_nonneg (β - (T2 ω + T3 ω))]
    have hβ_sq :
        β ^ 2 ≤ ledoitWolfBetaBound (Fintype.card ι : ℝ) (Fintype.card κ : ℝ) C₈ CSig ^ 2 :=
      pow_le_pow_left₀ (ledoitWolfBetaSq_nonneg P S Sig) hβ_bound 2
    calc ∫ ω, U ω ^ 2 ∂P ≤ ∫ ω, 2 * β ^ 2 + 2 * (T2 ω + T3 ω) ^ 2 ∂P :=
          integral_mono hU_mem.integrable_sq ((integrable_const _).add (hT23_int.const_mul 2)) hpt
      _ = 2 * β ^ 2 + 2 * ∫ ω, (T2 ω + T3 ω) ^ 2 ∂P := by
          rw [integral_add (integrable_const _) (hT23_int.const_mul 2), integral_const,
            probReal_univ, one_smul, integral_const_mul]
      _ ≤ _ := by linarith [hβ_sq, hT23_bound]
  have hpt_main : ∀ ω,
      (ledoitWolfSampleBBarSq (S ω) (fun j ↦ X j ω) - β) ^ 2 ≤
        2 * T2 ω ^ 2 + 2 * ((Fintype.card κ : ℝ)⁻¹) ^ 2 * U ω ^ 2 := fun ω ↦ by
    rw [hbBar_sub ω]
    have h1 := sq_nonneg (T2 ω + (Fintype.card κ : ℝ)⁻¹ * U ω)
    nlinarith [show ((Fintype.card κ : ℝ)⁻¹ * U ω) ^ 2 = ((Fintype.card κ : ℝ)⁻¹) ^ 2 * U ω ^ 2
      by ring]
  have hlhs_int : Integrable (fun ω ↦ (ledoitWolfSampleBBarSq (S ω) (fun j ↦ X j ω) - β) ^ 2) P :=
    (hbBar_mem.sub (memLp_const β)).integrable_sq
  calc ∫ ω, (ledoitWolfSampleBBarSq (S ω) (fun j ↦ X j ω) - β) ^ 2 ∂P
      ≤ ∫ ω, 2 * T2 ω ^ 2 + 2 * ((Fintype.card κ : ℝ)⁻¹) ^ 2 * U ω ^ 2 ∂P :=
        integral_mono hlhs_int
          ((hT2_int.const_mul 2).add (hU_mem.integrable_sq.const_mul _)) hpt_main
    _ = 2 * (∫ ω, T2 ω ^ 2 ∂P) +
          2 * ((Fintype.card κ : ℝ)⁻¹) ^ 2 * (∫ ω, U ω ^ 2 ∂P) := by
        rw [integral_add (hT2_int.const_mul 2) (hU_mem.integrable_sq.const_mul _),
          integral_const_mul, integral_const_mul]
    _ ≤ ledoitWolfBBarSqMseBound (Fintype.card ι : ℝ) (Fintype.card κ : ℝ) C₈ CSig Cp := by
        have hCSig : 0 ≤ CSig := (norm_nonneg Sig).trans hSig
        have h3_nn : 0 ≤ (2 * (4 * (Cp * (Fintype.card ι : ℝ) + 2 * CSig ^ 2 * √C₈ + CSig ^ 4))) /
            (Fintype.card κ : ℝ) ^ 2 := by positivity
        have h1 : 2 * (∫ ω, T2 ω ^ 2 ∂P) ≤
            4 * (8 * ((Fintype.card ι : ℝ) ^ 2 * C₈ + CSig ^ 4) / (Fintype.card κ : ℝ) ^ 3 +
              (2 * (4 * (Cp * (Fintype.card ι : ℝ) + 2 * CSig ^ 2 * √C₈ + CSig ^ 4))) /
                (Fintype.card κ : ℝ) ^ 2) := by
          have hd_nn : 0 ≤ 8 * ((Fintype.card ι : ℝ) ^ 2 * C₈ + CSig ^ 4) /
              (Fintype.card κ : ℝ) ^ 3 :=
            (integral_nonneg fun _ ↦ sq_nonneg _).trans hT2_bound
          linarith [hT2_bound]
        have h2 := mul_le_mul_of_nonneg_left hU_sq_bound
          (show 0 ≤ 2 * ((Fintype.card κ : ℝ)⁻¹) ^ 2 by positivity)
        rw [ledoitWolfBBarSqMseBound]; linarith

/-- Non-asymptotic quadratic-mean error bound for the clipped estimator `b_n^2 - β^2`. -/
theorem ledoitWolf_bSq_mse_le
    {X : κ → Ω → EuclideanSpace ℝ ι} {Sig : Matrix ι ι ℝ}
    (hX_meas : ∀ j, Measurable (X j)) (hX_indep : iIndepFun X P)
    (hX_mem : ∀ j, MemLp (fun ω ↦ ‖X j ω‖ ^ 2) 4 P)
    (hX_cov : ∀ j (i₁ i₂ : ι), ∫ ω, X j ω i₁ * X j ω i₂ ∂P = Sig i₁ i₂)
    {C₈ CSig Cp : ℝ} (hM8 : ∀ j, ∫ ω, (‖X j ω‖ ^ 2 / (Fintype.card ι : ℝ)) ^ 4 ∂P ≤ C₈)
    (hSig : ‖Sig‖ ≤ CSig) (hCp : 0 ≤ Cp)
    (hPair : ∀ a b : κ, a ≠ b →
      ∫ ω, (⟪X a ω, X b ω⟫_ℝ ^ 2 / (Fintype.card ι : ℝ)) ^ 2 ∂P ≤ Cp * (Fintype.card ι : ℝ)) :
    let S : Ω → Matrix ι ι ℝ := fun ω ↦ TauCeti.sampleSecondMoment fun j i ↦ (X j ω) i
    ∫ ω, (ledoitWolfSampleBSq (S ω) (fun j ↦ X j ω) - ledoitWolfBetaSq P S Sig) ^ 2 ∂P ≤
      ledoitWolfBBarSqMseBound (Fintype.card ι : ℝ) (Fintype.card κ : ℝ) C₈ CSig Cp +
        ledoitWolfDSqMseBound (Fintype.card ι : ℝ) (Fintype.card κ : ℝ) C₈ CSig Cp := by
  intro S
  have hS_mem4 := memLp_sampleSecondMoment_apply hX_meas hX_mem
  have hS_mem2 := fun i₁ i₂ ↦ (hS_mem4 i₁ i₂).mono_exponent (by norm_num : (2 : ℝ≥0∞) ≤ 4)
  have hS_mean := integral_sampleSecondMoment_apply hX_meas hX_mem hX_cov
  have hδ_sum := ledoitWolfDeltaSq_eq_alphaSq_add_betaSq hS_mem2 hS_mean
  have hβ_le_δ : ledoitWolfBetaSq P S Sig ≤ ledoitWolfDeltaSq P S Sig := by
    linarith [ledoitWolfAlphaSq_nonneg Sig]
  have hpt : ∀ ω,
      (ledoitWolfSampleBSq (S ω) (fun j ↦ X j ω) - ledoitWolfBetaSq P S Sig) ^ 2 ≤
        (ledoitWolfSampleBBarSq (S ω) (fun j ↦ X j ω) - ledoitWolfBetaSq P S Sig) ^ 2 +
          (ledoitWolfSampleDSq (S ω) - ledoitWolfDeltaSq P S Sig) ^ 2 := fun ω ↦ by
    conv_lhs => rw [ledoitWolfSampleBSq_def, ← min_eq_left hβ_le_δ]
    exact sq_min_sub_min_le _ _ _ _
  have hd_mem := memLp2_sampleDSq hS_mem4
  have hbBar_mem := memLp2_sampleBBarSq hX_meas hX_mem hS_mem4
  have hb_mem : MemLp (fun ω ↦ ledoitWolfSampleBSq (S ω) (fun j ↦ X j ω)) 2 P :=
    hbBar_mem.inf hd_mem
  have hi_b : Integrable
      (fun ω ↦ (ledoitWolfSampleBSq (S ω) (fun j ↦ X j ω) - ledoitWolfBetaSq P S Sig) ^ 2) P :=
    (hb_mem.sub (memLp_const _)).integrable_sq
  have hi_bBar : Integrable
      (fun ω ↦ (ledoitWolfSampleBBarSq (S ω) (fun j ↦ X j ω) - ledoitWolfBetaSq P S Sig) ^ 2) P :=
    (hbBar_mem.sub (memLp_const _)).integrable_sq
  have hi_d : Integrable
      (fun ω ↦ (ledoitWolfSampleDSq (S ω) - ledoitWolfDeltaSq P S Sig) ^ 2) P :=
    (hd_mem.sub (memLp_const _)).integrable_sq
  have hbBar_bound := ledoitWolf_bBarSq_mse_le hX_meas hX_indep hX_mem hX_cov hM8 hSig hCp hPair
  have hd_bound := ledoitWolf_dSq_mse_le hX_meas hX_indep hX_mem hX_cov hM8 hSig hCp hPair
  calc ∫ ω, (ledoitWolfSampleBSq (S ω) (fun j ↦ X j ω) - ledoitWolfBetaSq P S Sig) ^ 2 ∂P
      ≤ ∫ ω, (ledoitWolfSampleBBarSq (S ω) (fun j ↦ X j ω) - ledoitWolfBetaSq P S Sig) ^ 2 +
          (ledoitWolfSampleDSq (S ω) - ledoitWolfDeltaSq P S Sig) ^ 2 ∂P :=
        integral_mono hi_b (hi_bBar.add hi_d) hpt
    _ = (∫ ω, (ledoitWolfSampleBBarSq (S ω) (fun j ↦ X j ω) - ledoitWolfBetaSq P S Sig) ^ 2 ∂P) +
          (∫ ω, (ledoitWolfSampleDSq (S ω) - ledoitWolfDeltaSq P S Sig) ^ 2 ∂P) :=
        integral_add hi_bBar hi_d
    _ ≤ _ := add_le_add hbBar_bound hd_bound

/-- Non-asymptotic quadratic-mean error bound for `a_n^2 - α^2`. -/
theorem ledoitWolf_aSq_mse_le
    {X : κ → Ω → EuclideanSpace ℝ ι} {Sig : Matrix ι ι ℝ}
    (hX_meas : ∀ j, Measurable (X j)) (hX_indep : iIndepFun X P)
    (hX_mem : ∀ j, MemLp (fun ω ↦ ‖X j ω‖ ^ 2) 4 P)
    (hX_cov : ∀ j (i₁ i₂ : ι), ∫ ω, X j ω i₁ * X j ω i₂ ∂P = Sig i₁ i₂)
    {C₈ CSig Cp : ℝ} (hM8 : ∀ j, ∫ ω, (‖X j ω‖ ^ 2 / (Fintype.card ι : ℝ)) ^ 4 ∂P ≤ C₈)
    (hSig : ‖Sig‖ ≤ CSig) (hCp : 0 ≤ Cp)
    (hPair : ∀ a b : κ, a ≠ b →
      ∫ ω, (⟪X a ω, X b ω⟫_ℝ ^ 2 / (Fintype.card ι : ℝ)) ^ 2 ∂P ≤ Cp * (Fintype.card ι : ℝ)) :
    let S : Ω → Matrix ι ι ℝ := fun ω ↦ TauCeti.sampleSecondMoment fun j i ↦ (X j ω) i
    ∫ ω, (ledoitWolfSampleASq (S ω) (fun j ↦ X j ω) - ledoitWolfAlphaSq Sig) ^ 2 ∂P ≤
      2 * (ledoitWolfDSqMseBound (Fintype.card ι : ℝ) (Fintype.card κ : ℝ) C₈ CSig Cp +
        (ledoitWolfBBarSqMseBound (Fintype.card ι : ℝ) (Fintype.card κ : ℝ) C₈ CSig Cp +
          ledoitWolfDSqMseBound (Fintype.card ι : ℝ) (Fintype.card κ : ℝ) C₈ CSig Cp)) := by
  intro S
  have hS_mem4 := memLp_sampleSecondMoment_apply hX_meas hX_mem
  have hS_mem2 := fun i₁ i₂ ↦ (hS_mem4 i₁ i₂).mono_exponent (by norm_num : (2 : ℝ≥0∞) ≤ 4)
  have hS_mean := integral_sampleSecondMoment_apply hX_meas hX_mem hX_cov
  have hδ_sum := ledoitWolfDeltaSq_eq_alphaSq_add_betaSq hS_mem2 hS_mean
  have hpt : ∀ ω,
      (ledoitWolfSampleASq (S ω) (fun j ↦ X j ω) - ledoitWolfAlphaSq Sig) ^ 2 ≤
        2 * (ledoitWolfSampleDSq (S ω) - ledoitWolfDeltaSq P S Sig) ^ 2 +
          2 * (ledoitWolfSampleBSq (S ω) (fun j ↦ X j ω) - ledoitWolfBetaSq P S Sig) ^ 2 :=
    fun ω ↦ by
      have hid : ledoitWolfSampleASq (S ω) (fun j ↦ X j ω) - ledoitWolfAlphaSq Sig =
          (ledoitWolfSampleDSq (S ω) - ledoitWolfDeltaSq P S Sig) -
            (ledoitWolfSampleBSq (S ω) (fun j ↦ X j ω) - ledoitWolfBetaSq P S Sig) := by
        rw [ledoitWolfSampleASq_def]; linarith
      rw [hid]; nlinarith [sq_nonneg ((ledoitWolfSampleDSq (S ω) - ledoitWolfDeltaSq P S Sig) +
        (ledoitWolfSampleBSq (S ω) (fun j ↦ X j ω) - ledoitWolfBetaSq P S Sig))]
  have hd_mem := memLp2_sampleDSq hS_mem4
  have hbBar_mem := memLp2_sampleBBarSq hX_meas hX_mem hS_mem4
  have hb_mem := hbBar_mem.inf hd_mem
  have ha_mem : MemLp (fun ω ↦ ledoitWolfSampleASq (S ω) (fun j ↦ X j ω)) 2 P := hd_mem.sub hb_mem
  have hi_a : Integrable
      (fun ω ↦ (ledoitWolfSampleASq (S ω) (fun j ↦ X j ω) - ledoitWolfAlphaSq Sig) ^ 2) P :=
    (ha_mem.sub (memLp_const _)).integrable_sq
  have hi_d : Integrable
      (fun ω ↦ (ledoitWolfSampleDSq (S ω) - ledoitWolfDeltaSq P S Sig) ^ 2) P :=
    (hd_mem.sub (memLp_const _)).integrable_sq
  have hi_b : Integrable
      (fun ω ↦ (ledoitWolfSampleBSq (S ω) (fun j ↦ X j ω) - ledoitWolfBetaSq P S Sig) ^ 2) P :=
    (hb_mem.sub (memLp_const _)).integrable_sq
  have hd_bound := ledoitWolf_dSq_mse_le hX_meas hX_indep hX_mem hX_cov hM8 hSig hCp hPair
  have hb_bound := ledoitWolf_bSq_mse_le hX_meas hX_indep hX_mem hX_cov hM8 hSig hCp hPair
  calc ∫ ω, (ledoitWolfSampleASq (S ω) (fun j ↦ X j ω) - ledoitWolfAlphaSq Sig) ^ 2 ∂P
      ≤ ∫ ω, 2 * (ledoitWolfSampleDSq (S ω) - ledoitWolfDeltaSq P S Sig) ^ 2 +
          2 * (ledoitWolfSampleBSq (S ω) (fun j ↦ X j ω) - ledoitWolfBetaSq P S Sig) ^ 2 ∂P :=
        integral_mono hi_a ((hi_d.const_mul 2).add (hi_b.const_mul 2)) hpt
    _ = 2 * (∫ ω, (ledoitWolfSampleDSq (S ω) - ledoitWolfDeltaSq P S Sig) ^ 2 ∂P) +
          2 * (∫ ω, (ledoitWolfSampleBSq (S ω) (fun j ↦ X j ω) -
            ledoitWolfBetaSq P S Sig) ^ 2 ∂P) := by
        rw [integral_add (hi_d.const_mul 2) (hi_b.const_mul 2),
          integral_const_mul, integral_const_mul]
    _ ≤ _ := by linarith [hd_bound, hb_bound]

/-- Non-asymptotic quadratic-mean error bound between the Ledoit–Wolf estimator `S_n^*` and
the population oracle `Σ_n^* = (β_n^2 / δ_n^2) μ_n I + (α_n^2 / δ_n^2) S_n`. -/
theorem ledoitWolf_estimate_sub_oracle_mse_le
    {X : κ → Ω → EuclideanSpace ℝ ι} {Sig : Matrix ι ι ℝ}
    (hX_meas : ∀ j, Measurable (X j)) (hX_indep : iIndepFun X P)
    (hX_mem : ∀ j, MemLp (fun ω ↦ ‖X j ω‖ ^ 2) 4 P)
    (hX_cov : ∀ j (i₁ i₂ : ι), ∫ ω, X j ω i₁ * X j ω i₂ ∂P = Sig i₁ i₂)
    {C₈ CSig Cp : ℝ} (hM8 : ∀ j, ∫ ω, (‖X j ω‖ ^ 2 / (Fintype.card ι : ℝ)) ^ 4 ∂P ≤ C₈)
    (hSig : ‖Sig‖ ≤ CSig) (hCp : 0 ≤ Cp)
    (hPair : ∀ a b : κ, a ≠ b →
      ∫ ω, (⟪X a ω, X b ω⟫_ℝ ^ 2 / (Fintype.card ι : ℝ)) ^ 2 ∂P ≤ Cp * (Fintype.card ι : ℝ)) :
    let S : Ω → Matrix ι ι ℝ := fun ω ↦ TauCeti.sampleSecondMoment fun j i ↦ (X j ω) i
    let SigStar : Ω → Matrix ι ι ℝ := fun ω ↦
      if ledoitWolfDeltaSq P S Sig = 0 then ledoitWolfMu Sig • (1 : Matrix ι ι ℝ)
      else ledoitWolfOracle
        ((ledoitWolfBetaSq P S Sig / ledoitWolfDeltaSq P S Sig) * ledoitWolfMu Sig)
        (ledoitWolfAlphaSq Sig / ledoitWolfDeltaSq P S Sig) (S ω)
    let Bd := ledoitWolfDSqMseBound (Fintype.card ι : ℝ) (Fintype.card κ : ℝ) C₈ CSig Cp
    let Bb := ledoitWolfBBarSqMseBound (Fintype.card ι : ℝ) (Fintype.card κ : ℝ) C₈ CSig Cp
    ∫ ω, Matrix.scaledFrobeniusNormSq
        (ledoitWolfEstimate (S ω) (fun j ↦ X j ω) - SigStar ω) ∂P ≤
      √C₈ / (Fintype.card κ : ℝ) + (√(2 * (Bd + (Bb + Bd))) + √Bd) := by
  intro S SigStar Bd Bb
  have hC₈ : 0 ≤ C₈ := (integral_nonneg fun _ ↦ by positivity).trans (hM8 (Classical.arbitrary κ))
  have hS_mem4 := memLp_sampleSecondMoment_apply hX_meas hX_mem
  have hS_mem2 := fun i₁ i₂ ↦ (hS_mem4 i₁ i₂).mono_exponent (by norm_num : (2 : ℝ≥0∞) ≤ 4)
  have hS_mean := integral_sampleSecondMoment_apply hX_meas hX_mem hX_cov
  have hδ_sum := ledoitWolfDeltaSq_eq_alphaSq_add_betaSq hS_mem2 hS_mean
  have hm_bound := ledoitWolf_meanEig_mse_le hX_meas hX_indep hX_mem hX_cov hM8
  have hd_bound := ledoitWolf_dSq_mse_le hX_meas hX_indep hX_mem hX_cov hM8 hSig hCp hPair
  have ha_bound := ledoitWolf_aSq_mse_le hX_meas hX_indep hX_mem hX_cov hM8 hSig hCp hPair
  have hRHS_nn : 0 ≤ √C₈ / (Fintype.card κ : ℝ) + (√(2 * (Bd + (Bb + Bd))) + √Bd) := by
    positivity
  have hS_star_mem := memLp_ledoitWolfEstimate_apply hX_meas hX_mem hS_mem4
  have hSigStar_mem : ∀ i₁ i₂, MemLp (fun ω ↦ SigStar ω i₁ i₂) 2 P := fun i₁ i₂ ↦ by
    by_cases hδ0 : ledoitWolfDeltaSq P S Sig = 0
    · simp only [SigStar, hδ0, ↓reduceIte]
      exact memLp_const _
    · simp only [SigStar, hδ0, ↓reduceIte, ledoitWolfOracle_apply]
      exact (memLp_const _).add ((hS_mem2 i₁ i₂).const_mul _)
  have hS_star_int : Integrable (fun ω ↦ Matrix.scaledFrobeniusNormSq
      (ledoitWolfEstimate (S ω) (fun j ↦ X j ω) - SigStar ω)) P := by
    have heq_frob : (fun ω ↦ Matrix.scaledFrobeniusNormSq
        (ledoitWolfEstimate (S ω) (fun j ↦ X j ω) - SigStar ω)) =
        fun ω ↦ (∑ i₁ : ι, ∑ i₂ : ι,
          (ledoitWolfEstimate (S ω) (fun j ↦ X j ω) i₁ i₂ - SigStar ω i₁ i₂) ^ 2) /
            (Fintype.card ι : ℝ) := by
      ext ω; rw [Matrix.scaledFrobeniusNormSq_eq_sum_sq]; rfl
    rw [heq_frob]
    exact (integrable_finsetSum Finset.univ fun i₁ _ ↦
      integrable_finsetSum Finset.univ fun i₂ _ ↦
        ((hS_star_mem i₁ i₂).sub (hSigStar_mem i₁ i₂)).integrable_sq).div_const _
  by_cases hδ0 : ledoitWolfDeltaSq P S Sig = 0
  · have hLHS0 : ∫ ω, Matrix.scaledFrobeniusNormSq
        (ledoitWolfEstimate (S ω) (fun j ↦ X j ω) - SigStar ω) ∂P = 0 := by
      have hpt0 : ∀ ω, Matrix.scaledFrobeniusNormSq
          (ledoitWolfEstimate (S ω) (fun j ↦ X j ω) - SigStar ω) ≤
          Matrix.scaledFrobeniusNormSq (S ω - ledoitWolfMu Sig • 1) := fun ω ↦ by
        simp only [SigStar, hδ0, ↓reduceIte]
        have hdiff : ledoitWolfEstimate (S ω) (fun j ↦ X j ω) - ledoitWolfMu Sig • 1 =
            (ledoitWolfSampleMeanEig (S ω) - ledoitWolfMu Sig) • (1 : Matrix ι ι ℝ) +
              (1 - ledoitWolfShrinkageWeight (S ω) (fun j ↦ X j ω)) •
                (S ω - ledoitWolfSampleMeanEig (S ω) • 1) := by
          rw [ledoitWolfEstimate_eq_meanEig_add]; module
        have h0_inner :
            Matrix.scaledFrobeniusInner
              (S ω - ledoitWolfSampleMeanEig (S ω) • (1 : Matrix ι ι ℝ)) 1 = 0 := by
          simpa only [one_smul, ledoitWolfSampleMeanEig_def] using
            Matrix.scaledFrobeniusInner_sub_scaled_trace_one (S ω) 1
        rw [hdiff, Matrix.scaledFrobeniusNormSq_add,
          Matrix.scaledFrobeniusInner_smul_left, Matrix.scaledFrobeniusInner_smul_right,
          Matrix.scaledFrobeniusInner_comm, h0_inner,
          Matrix.scaledFrobeniusNormSq_smul, Matrix.scaledFrobeniusNormSq_one,
          Matrix.scaledFrobeniusNormSq_smul, ← ledoitWolfSampleDSq_def]
        have hw0 := ledoitWolfShrinkageWeight_nonneg (S ω) (fun j ↦ X j ω)
        have hw1 := ledoitWolfShrinkageWeight_le_one (S ω) (fun j ↦ X j ω)
        have h1w_sq : (1 - ledoitWolfShrinkageWeight (S ω) (fun j ↦ X j ω)) ^ 2 ≤ 1 := by
          nlinarith
        have hpy := Matrix.scaledFrobeniusNormSq_eq_sub_sq_add (S ω) (ledoitWolfMu Sig)
        change Matrix.scaledFrobeniusNormSq (S ω - ledoitWolfMu Sig • 1) =
          ledoitWolfSampleDSq (S ω) + (ledoitWolfSampleMeanEig (S ω) - ledoitWolfMu Sig) ^ 2 at hpy
        nlinarith [ledoitWolfSampleDSq_nonneg (S ω)]
      have hint_rhs : Integrable (fun ω ↦
          Matrix.scaledFrobeniusNormSq (S ω - ledoitWolfMu Sig • 1)) P :=
        ((memLp2_scaledFrobeniusNormSq_sub hS_mem4 _).integrable one_le_two)
      refine le_antisymm ?_ (integral_nonneg fun _ ↦ Matrix.scaledFrobeniusNormSq_nonneg _)
      calc ∫ ω, Matrix.scaledFrobeniusNormSq
            (ledoitWolfEstimate (S ω) (fun j ↦ X j ω) - SigStar ω) ∂P
          ≤ ∫ ω, Matrix.scaledFrobeniusNormSq (S ω - ledoitWolfMu Sig • 1) ∂P :=
            integral_mono hS_star_int hint_rhs hpt0
        _ = ledoitWolfDeltaSq P S Sig := rfl
        _ = 0 := hδ0
    rw [hLHS0]; exact hRHS_nn
  · have hδ_pos : 0 < ledoitWolfDeltaSq P S Sig :=
      lt_of_le_of_ne (ledoitWolfDeltaSq_nonneg P S Sig) (Ne.symm hδ0)
    have hSigStar_eq : ∀ ω, SigStar ω =
        (ledoitWolfMu Sig +
          (ledoitWolfAlphaSq Sig / ledoitWolfDeltaSq P S Sig) *
            (ledoitWolfSampleMeanEig (S ω) - ledoitWolfMu Sig)) • (1 : Matrix ι ι ℝ) +
          (ledoitWolfAlphaSq Sig / ledoitWolfDeltaSq P S Sig) •
            (S ω - ledoitWolfSampleMeanEig (S ω) • 1) := fun ω ↦ by
      simp only [SigStar, hδ0, ↓reduceIte, ledoitWolfOracle_def]
      ext i₁ i₂
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
        smul_eq_mul]
      have hβ_eq : ledoitWolfBetaSq P S Sig =
          ledoitWolfDeltaSq P S Sig - ledoitWolfAlphaSq Sig := by linarith
      field_simp [hδ0]; rw [hβ_eq]; ring
    set μ := ledoitWolfMu Sig
    set α := ledoitWolfAlphaSq Sig
    set β := ledoitWolfBetaSq P S Sig
    set δ := ledoitWolfDeltaSq P S Sig
    have hα_le_δ : α ≤ δ := by linarith [ledoitWolfBetaSq_nonneg P S Sig]
    have hβ_le_δ : β ≤ δ := by linarith [ledoitWolfAlphaSq_nonneg Sig]
    have hβδ_sq_le1 : (β / δ) ^ 2 ≤ 1 := by
      have h0 : 0 ≤ β / δ := div_nonneg (ledoitWolfBetaSq_nonneg P S Sig) hδ_pos.le
      have h1 : β / δ ≤ 1 := (div_le_one hδ_pos).mpr hβ_le_δ
      nlinarith
    have hpt : ∀ ω, Matrix.scaledFrobeniusNormSq
        (ledoitWolfEstimate (S ω) (fun j ↦ X j ω) - SigStar ω) ≤
        (ledoitWolfSampleMeanEig (S ω) - μ) ^ 2 +
          (|ledoitWolfSampleASq (S ω) (fun j ↦ X j ω) - α| +
            |ledoitWolfSampleDSq (S ω) - δ|) := fun ω ↦ by
      set m := ledoitWolfSampleMeanEig (S ω)
      set w := ledoitWolfShrinkageWeight (S ω) (fun j ↦ X j ω)
      have hdecomp : ledoitWolfEstimate (S ω) (fun j ↦ X j ω) - SigStar ω =
          ((β / δ) * (m - μ)) • (1 : Matrix ι ι ℝ) +
            ((1 - w) - α / δ) • (S ω - m • 1) := by
        rw [ledoitWolfEstimate_eq_meanEig_add, hSigStar_eq ω]
        ext i₁ i₂
        simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
          smul_eq_mul]
        have hβ_eq : β = δ - α := by linarith
        field_simp [hδ0]; rw [hβ_eq]; ring
      have h0_inner : Matrix.scaledFrobeniusInner (S ω - m • (1 : Matrix ι ι ℝ)) 1 = 0 := by
        simpa only [one_smul, m, ledoitWolfSampleMeanEig_def] using
          Matrix.scaledFrobeniusInner_sub_scaled_trace_one (S ω) 1
      have horth : Matrix.scaledFrobeniusInner (((β / δ) * (m - μ)) • (1 : Matrix ι ι ℝ))
          (((1 - w) - α / δ) • (S ω - m • 1)) = 0 := by
        rw [Matrix.scaledFrobeniusInner_smul_left, Matrix.scaledFrobeniusInner_smul_right,
          Matrix.scaledFrobeniusInner_comm, h0_inner]
        ring
      have h1w_eq : 1 - w = if ledoitWolfSampleDSq (S ω) = 0 then 0 else
          ledoitWolfSampleASq (S ω) (fun j ↦ X j ω) / ledoitWolfSampleDSq (S ω) := by
        simp only [w, ledoitWolfShrinkageWeight_def, ledoitWolfSampleASq_def]
        split_ifs with hd
        · ring
        · field_simp [hd]
      have had_le : ledoitWolfSampleASq (S ω) (fun j ↦ X j ω) ≤ ledoitWolfSampleDSq (S ω) := by
        rw [ledoitWolfSampleASq_def]
        linarith [ledoitWolfSampleBSq_nonneg (S ω) (fun j ↦ X j ω)]
      have hw_diff := shrinkage_weight_diff_sq_mul_le
        (ledoitWolfSampleASq (S ω) (fun j ↦ X j ω)) (ledoitWolfSampleDSq (S ω)) α δ
        (ledoitWolfSampleASq_nonneg (S ω) (fun j ↦ X j ω)) had_le
        (ledoitWolfAlphaSq_nonneg Sig) hα_le_δ hδ_pos
      rw [hdecomp, Matrix.scaledFrobeniusNormSq_add, horth,
        Matrix.scaledFrobeniusNormSq_smul, Matrix.scaledFrobeniusNormSq_one, mul_one,
        Matrix.scaledFrobeniusNormSq_smul, ← ledoitWolfSampleDSq_def, h1w_eq]
      have hm_le : ((β / δ) * (m - μ)) ^ 2 ≤ (m - μ) ^ 2 := by
        rw [mul_pow]
        calc (β / δ) ^ 2 * (m - μ) ^ 2 ≤ 1 * (m - μ) ^ 2 :=
              mul_le_mul_of_nonneg_right hβδ_sq_le1 (sq_nonneg _)
          _ = (m - μ) ^ 2 := one_mul _
      linarith
    have hm_mem : MemLp (fun ω ↦ ledoitWolfSampleMeanEig (S ω) - μ) 2 P := by
      have heq : (fun ω ↦ ledoitWolfSampleMeanEig (S ω) - μ) =
          fun ω ↦ (∑ i : ι, S ω i i) / (Fintype.card ι : ℝ) - μ := by
        ext ω; simp [ledoitWolfSampleMeanEig_def, Matrix.trace, Matrix.diag]
      rw [heq]; exact (memLp_div_const (memLp_finsetSum Finset.univ fun i _ ↦ hS_mem2 i i) _).sub
        (memLp_const _)
    have hd_mem : MemLp (fun ω ↦ ledoitWolfSampleDSq (S ω) - δ) 2 P :=
      (memLp2_sampleDSq hS_mem4).sub (memLp_const δ)
    have ha_mem : MemLp (fun ω ↦ ledoitWolfSampleASq (S ω) (fun j ↦ X j ω) - α) 2 P :=
      ((memLp2_sampleDSq hS_mem4).sub
        ((memLp2_sampleBBarSq hX_meas hX_mem hS_mem4).inf (memLp2_sampleDSq hS_mem4))).sub
        (memLp_const α)
    have ha_abs : ∫ ω, |ledoitWolfSampleASq (S ω) (fun j ↦ X j ω) - α| ∂P ≤
        √(2 * (Bd + (Bb + Bd))) :=
      (integral_abs_le_sqrt_integral_sq ha_mem).trans (Real.sqrt_le_sqrt ha_bound)
    have hd_abs : ∫ ω, |ledoitWolfSampleDSq (S ω) - δ| ∂P ≤ √Bd :=
      (integral_abs_le_sqrt_integral_sq hd_mem).trans (Real.sqrt_le_sqrt hd_bound)
    have h1 : Integrable (fun ω ↦ (ledoitWolfSampleMeanEig (S ω) - μ) ^ 2) P :=
      hm_mem.integrable_sq
    have ha_int : Integrable (fun ω ↦ |ledoitWolfSampleASq (S ω) (fun j ↦ X j ω) - α|) P :=
      (ha_mem.integrable one_le_two).abs
    have hd_int : Integrable (fun ω ↦ |ledoitWolfSampleDSq (S ω) - δ|) P :=
      (hd_mem.integrable one_le_two).abs
    have h2 : Integrable
        (fun ω ↦ |ledoitWolfSampleASq (S ω) (fun j ↦ X j ω) - α| +
          |ledoitWolfSampleDSq (S ω) - δ|) P :=
      ha_int.add hd_int
    calc ∫ ω, Matrix.scaledFrobeniusNormSq
          (ledoitWolfEstimate (S ω) (fun j ↦ X j ω) - SigStar ω) ∂P
        ≤ ∫ ω, (ledoitWolfSampleMeanEig (S ω) - μ) ^ 2 +
            (|ledoitWolfSampleASq (S ω) (fun j ↦ X j ω) - α| +
              |ledoitWolfSampleDSq (S ω) - δ|) ∂P :=
          integral_mono hS_star_int (h1.add h2) hpt
      _ = (∫ ω, (ledoitWolfSampleMeanEig (S ω) - μ) ^ 2 ∂P) +
            ((∫ ω, |ledoitWolfSampleASq (S ω) (fun j ↦ X j ω) - α| ∂P) +
              (∫ ω, |ledoitWolfSampleDSq (S ω) - δ| ∂P)) := by
          rw [integral_add h1 h2, integral_add ha_int hd_int]
      _ ≤ _ := by linarith [hm_bound, ha_abs, hd_abs]

end NonasymptoticBounds

end ProbabilityTheory

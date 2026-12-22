module

public import PaperLib.Statistics.SampleCovariance.LedoitWolf
public import PaperLib.Statistics.SampleCovariance.LedoitWolfMoments
public import PaperLib.Statistics.SampleCovariance.ScaledFrobenius
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Probability.Independence.Basic
public import TauCeti.Analysis.Matrix.SampleSecondMoment

import PaperLib.Probability.Moments.FourthMomentDeviation
import Mathlib.Algebra.Order.Star.Real
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Probability.Independence.Integration

/-!
# Fluctuation Variance Bounds for Sample Covariance Estimation

Non-asymptotic second-moment bounds for the diagonal quadratic fluctuation, off-diagonal
pairwise inner-product fluctuation, and centered linear functional arising in the quadratic
expansion of $\|S_n - \mu_n I\|_{F,p}^2 - \delta_n^2$ and $\bar{b}_n^2 - \beta_n^2$
(Ledoit and Wolf 2004).

## Main declarations

* `ProbabilityTheory.ledoitWolf_sampleSecondMoment_diag_var_le`: variance bound
  $\mathbb{E}[D_n^2] \le 8(p^2 C_8 + C_\Sigma^4)/n^3$ for the diagonal empirical second-moment
  fluctuation.
* `ProbabilityTheory.ledoitWolf_sampleSecondMoment_offdiag_var_le`: variance bound
  $\mathbb{E}[O_n^2] \le 8(C_p p + 2 C_\Sigma^2 \sqrt{C_8} + C_\Sigma^4)/n^2$ for the
  off-diagonal pairwise inner-product fluctuation.
* `ProbabilityTheory.ledoitWolf_centered_inner_mse_le`: second-moment bound
  $\mathbb{E}[(2\langle \Sigma_n - \mu_n I, S_n - \Sigma_n\rangle_{F,p})^2] \le
  16 C_\Sigma^2 \sqrt{C_8}/n$ for the centered linear fluctuation.

## References

* Javier Enrique Aguilar, Paul-Christian Bürkner, *Dependency-Aware Shrinkage Priors for High
  Dimensional Regression*, arXiv:2505.10715 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter MeasureTheory
open scoped ENNReal InnerProductSpace Matrix Matrix.Norms.L2Operator

namespace ProbabilityTheory

section FluctuationHelpers

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

private lemma memLp_div_const {f : Ω → ℝ} {p : ℝ≥0∞} (hf : MemLp f p P) (c : ℝ) :
    MemLp (fun ω ↦ f ω / c) p P := by
  simpa only [div_eq_inv_mul] using hf.const_mul c⁻¹

private lemma memLp2_sq_of_memLp4 [IsProbabilityMeasure P] {f : Ω → ℝ} (hf : MemLp f 4 P) :
    MemLp (fun ω ↦ f ω ^ 2) 2 P :=
  (memLp_two_iff_integrable_sq
    ((continuous_pow 2).comp_aestronglyMeasurable hf.aestronglyMeasurable)).mpr
    (by simpa only [← pow_mul] using integrable_pow_four_of_memLp_four hf)

private lemma memLp2_mul_of_memLp4 [IsProbabilityMeasure P] {f g : Ω → ℝ}
    (hf : MemLp f 4 P) (hg : MemLp g 4 P) : MemLp (fun ω ↦ f ω * g ω) 2 P := by
  refine (memLp_two_iff_integrable_sq
    (hf.aestronglyMeasurable.mul hg.aestronglyMeasurable)).mpr ?_
  have h4 : Integrable (fun ω ↦ (f ω ^ 4 + g ω ^ 4) / 2) P :=
    ((integrable_pow_four_of_memLp_four hf).add (integrable_pow_four_of_memLp_four hg)).div_const 2
  refine h4.mono'
    ((continuous_pow 2).comp_aestronglyMeasurable
      (hf.aestronglyMeasurable.mul hg.aestronglyMeasurable))
    (ae_of_all _ fun ω ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  simp only [Pi.mul_apply]
  nlinarith [sq_nonneg (f ω ^ 2 - g ω ^ 2)]

private lemma memLp_entry_sub [IsFiniteMeasure P] {ι : Type*} [Fintype ι]
    {X : Ω → EuclideanSpace ℝ ι} (hXm : Measurable X)
    (hX : MemLp (fun ω ↦ ‖X ω‖ ^ 2) 4 P) (Sig : Matrix ι ι ℝ) (i₁ i₂ : ι) :
    MemLp (fun ω ↦ X ω i₁ * X ω i₂ - Sig i₁ i₂) 4 P :=
  (memLp_coord_mul_of_memLp_norm_sq hXm hX i₁ i₂).sub (memLp_const _)

private lemma expected_norm_sq_div_sq_le [IsProbabilityMeasure P] {ι : Type*} [Fintype ι]
    {Y : Ω → EuclideanSpace ℝ ι} (hY : MemLp (fun ω ↦ ‖Y ω‖ ^ 2) 4 P) {C₈ : ℝ}
    (hM8 : ∫ ω, (‖Y ω‖ ^ 2 / (Fintype.card ι : ℝ)) ^ 4 ∂P ≤ C₈) :
    ∫ ω, (‖Y ω‖ ^ 2 / (Fintype.card ι : ℝ)) ^ 2 ∂P ≤ √C₈ := by
  rw [← Real.sqrt_sq (integral_nonneg fun _ ↦ sq_nonneg _)]
  exact Real.sqrt_le_sqrt
    ((sq_integral_sq_le_integral_pow_four (memLp_div_const hY _)).trans hM8)

private lemma memLp2_scaledFrobeniusNormSq_vecMulVec_sub [IsProbabilityMeasure P]
    {ι : Type*} [Fintype ι] {Y : Ω → EuclideanSpace ℝ ι} (hYm : Measurable Y)
    (hY : MemLp (fun ω ↦ ‖Y ω‖ ^ 2) 4 P) (Sig : Matrix ι ι ℝ) :
    MemLp (fun ω ↦ Matrix.scaledFrobeniusNormSq (Matrix.vecMulVec (Y ω).ofLp (Y ω).ofLp - Sig))
      2 P := by
  have heq :
      (fun ω ↦ Matrix.scaledFrobeniusNormSq (Matrix.vecMulVec (Y ω).ofLp (Y ω).ofLp - Sig)) =
      fun ω ↦ (∑ i : ι, ∑ j : ι, (Y ω i * Y ω j - Sig i j) ^ 2) / (Fintype.card ι : ℝ) := by
    ext ω
    rw [Matrix.scaledFrobeniusNormSq_eq_sum_sq]
    simp only [Matrix.sub_apply, Matrix.vecMulVec_apply]
  rw [heq]
  exact memLp_div_const (memLp_finsetSum Finset.univ fun i _ ↦
    memLp_finsetSum Finset.univ fun j _ ↦
      memLp2_sq_of_memLp4 (memLp_entry_sub hYm hY Sig i j)) _

end FluctuationHelpers

section FluctuationBounds

variable {Ω κ ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  [Fintype κ] [Nonempty κ] [Fintype ι]

omit [Fintype κ] [Nonempty κ] in
private lemma integral_scaledFrobeniusNormSq_sub_pow4_bound [DecidableEq ι] [Nonempty ι]
    {Y : Ω → EuclideanSpace ℝ ι} (hYm : Measurable Y)
    (hY : MemLp (fun ω ↦ ‖Y ω‖ ^ 2) 4 P) (Sig : Matrix ι ι ℝ)
    {C₈ CSig : ℝ} (hM8 : ∫ ω, (‖Y ω‖ ^ 2 / (Fintype.card ι : ℝ)) ^ 4 ∂P ≤ C₈)
    (hSig : ‖Sig‖ ≤ CSig) :
    ∫ ω, Matrix.scaledFrobeniusNormSq (Matrix.vecMulVec (Y ω).ofLp (Y ω).ofLp - Sig) ^ 2 ∂P ≤
      8 * ((Fintype.card ι : ℝ) ^ 2 * C₈ + CSig ^ 4) := by
  have hM_norm : ∀ ω, Matrix.scaledFrobeniusNormSq (Matrix.vecMulVec (Y ω).ofLp (Y ω).ofLp) ^ 2 =
      (Fintype.card ι : ℝ) ^ 2 * (‖Y ω‖ ^ 2 / (Fintype.card ι : ℝ)) ^ 4 := fun ω ↦ by
    rw [Matrix.scaledFrobeniusNormSq_vecMulVec]
    have hp : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    field_simp [hp]
  have hS_norm : Matrix.scaledFrobeniusNormSq Sig ≤ CSig ^ 2 :=
    (Matrix.scaledFrobeniusNormSq_le_l2_opNorm_sq Sig).trans
      (pow_le_pow_left₀ (norm_nonneg _) hSig 2)
  have hpt : ∀ ω,
      Matrix.scaledFrobeniusNormSq (Matrix.vecMulVec (Y ω).ofLp (Y ω).ofLp - Sig) ^ 2 ≤
        8 * (Fintype.card ι : ℝ) ^ 2 * (‖Y ω‖ ^ 2 / (Fintype.card ι : ℝ)) ^ 4 +
          8 * CSig ^ 4 := fun ω ↦ by
    have htri := Matrix.scaledFrobeniusNormSq_add_le
      (Matrix.vecMulVec (Y ω).ofLp (Y ω).ofLp) (-Sig)
    rw [← sub_eq_add_neg, Matrix.scaledFrobeniusNormSq_neg] at htri
    have hsq1 := pow_le_pow_left₀ (Matrix.scaledFrobeniusNormSq_nonneg _) htri 2
    have hS2 : Matrix.scaledFrobeniusNormSq Sig ^ 2 ≤ CSig ^ 4 := by
      rw [show CSig ^ 4 = (CSig ^ 2) ^ 2 by ring]
      exact pow_le_pow_left₀ (Matrix.scaledFrobeniusNormSq_nonneg Sig) hS_norm 2
    have hM2 := hM_norm ω
    nlinarith [sq_nonneg (Matrix.scaledFrobeniusNormSq (Matrix.vecMulVec (Y ω).ofLp (Y ω).ofLp) -
      Matrix.scaledFrobeniusNormSq Sig)]
  have hi4 := integrable_pow_four_of_memLp_four (memLp_div_const hY (Fintype.card ι : ℝ))
  have hadd := integral_add (hi4.const_mul (8 * (Fintype.card ι : ℝ) ^ 2))
    (integrable_const (8 * CSig ^ 4))
  calc ∫ ω, Matrix.scaledFrobeniusNormSq (Matrix.vecMulVec (Y ω).ofLp (Y ω).ofLp - Sig) ^ 2 ∂P
      ≤ ∫ ω, 8 * (Fintype.card ι : ℝ) ^ 2 * (‖Y ω‖ ^ 2 / (Fintype.card ι : ℝ)) ^ 4 +
          8 * CSig ^ 4 ∂P :=
        integral_mono (memLp2_scaledFrobeniusNormSq_vecMulVec_sub hYm hY Sig).integrable_sq
          ((hi4.const_mul _).add (integrable_const _)) hpt
    _ = 8 * (Fintype.card ι : ℝ) ^ 2 *
          (∫ ω, (‖Y ω‖ ^ 2 / (Fintype.card ι : ℝ)) ^ 4 ∂P) + 8 * CSig ^ 4 := by
        rw [hadd, integral_const_mul, integral_const, probReal_univ, one_smul]
    _ ≤ 8 * ((Fintype.card ι : ℝ) ^ 2 * C₈ + CSig ^ 4) := by
        have hmul := mul_le_mul_of_nonneg_left hM8
          (show 0 ≤ 8 * (Fintype.card ι : ℝ) ^ 2 by positivity)
        linarith

/-- Non-asymptotic variance bound for the diagonal sum of centered rank-one Frobenius norms. -/
theorem ledoitWolf_sampleSecondMoment_diag_var_le [DecidableEq ι] [Nonempty ι]
    {X : κ → Ω → EuclideanSpace ℝ ι} {Sig : Matrix ι ι ℝ}
    (hX_meas : ∀ j, Measurable (X j)) (hX_indep : iIndepFun X P)
    (hX_mem : ∀ j, MemLp (fun ω ↦ ‖X j ω‖ ^ 2) 4 P)
    {C₈ CSig : ℝ} (hM8 : ∀ j, ∫ ω, (‖X j ω‖ ^ 2 / (Fintype.card ι : ℝ)) ^ 4 ∂P ≤ C₈)
    (hSig : ‖Sig‖ ≤ CSig) :
    let Z : κ → Ω → Matrix ι ι ℝ :=
      fun j ω ↦ Matrix.vecMulVec (X j ω).ofLp (X j ω).ofLp - Sig
    let D : Ω → ℝ := fun ω ↦ ((Fintype.card κ : ℝ)⁻¹) ^ 2 *
      ∑ j : κ, (Matrix.scaledFrobeniusNormSq (Z j ω) -
        ∫ ω', Matrix.scaledFrobeniusNormSq (Z j ω') ∂P)
    ∫ ω, D ω ^ 2 ∂P ≤
      8 * ((Fintype.card ι : ℝ) ^ 2 * C₈ + CSig ^ 4) / (Fintype.card κ : ℝ) ^ 3 := by
  intro Z D
  let w : κ → Ω → ℝ := fun j ω ↦ Matrix.scaledFrobeniusNormSq (Z j ω) -
    ∫ ω', Matrix.scaledFrobeniusNormSq (Z j ω') ∂P
  have hw_meas : ∀ j, Measurable (w j) := fun j ↦ by
    have hm := hX_meas j
    have heq : w j = fun ω ↦
        (∑ i₁ : ι, ∑ i₂ : ι, (X j ω i₁ * X j ω i₂ - Sig i₁ i₂) ^ 2) / (Fintype.card ι : ℝ) -
          ∫ ω', Matrix.scaledFrobeniusNormSq (Z j ω') ∂P := by
      ext ω
      dsimp only [w, Z]
      rw [Matrix.scaledFrobeniusNormSq_eq_sum_sq]
      simp only [Matrix.sub_apply, Matrix.vecMulVec_apply]
    rw [heq]; fun_prop
  have hw_ind : iIndepFun w P := by
    refine hX_indep.comp (fun j v ↦ Matrix.scaledFrobeniusNormSq
      (Matrix.vecMulVec v.ofLp v.ofLp - Sig) -
        ∫ ω', Matrix.scaledFrobeniusNormSq (Z j ω') ∂P) fun j ↦ ?_
    have heq : (fun v : EuclideanSpace ℝ ι ↦
        Matrix.scaledFrobeniusNormSq (Matrix.vecMulVec v.ofLp v.ofLp - Sig) -
          ∫ ω', Matrix.scaledFrobeniusNormSq (Z j ω') ∂P) =
        fun v ↦ (∑ i : ι, ∑ i₂ : ι, (v i * v i₂ - Sig i i₂) ^ 2) /
          (Fintype.card ι : ℝ) - ∫ ω', Matrix.scaledFrobeniusNormSq (Z j ω') ∂P := by
      ext v
      rw [Matrix.scaledFrobeniusNormSq_eq_sum_sq]
      simp only [Matrix.sub_apply, Matrix.vecMulVec_apply]
    rw [heq]; fun_prop
  have hw_mem2 : ∀ j, MemLp (w j) 2 P := fun j ↦
    (memLp2_scaledFrobeniusNormSq_vecMulVec_sub (hX_meas j) (hX_mem j) Sig).sub (memLp_const _)
  have hw_zero : ∀ j, ∫ ω, w j ω ∂P = 0 := fun j ↦ by
    have heq : w j = fun ω ↦ Matrix.scaledFrobeniusNormSq (Z j ω) -
        ∫ ω', Matrix.scaledFrobeniusNormSq (Z j ω') ∂P := rfl
    rw [heq, integral_sub ((memLp2_scaledFrobeniusNormSq_vecMulVec_sub (hX_meas j)
        (hX_mem j) Sig).integrable one_le_two) (integrable_const _),
      integral_const, probReal_univ, one_smul, sub_self]
  have hw_var : ∀ j, ∫ ω, w j ω ^ 2 ∂P ≤ 8 * ((Fintype.card ι : ℝ) ^ 2 * C₈ + CSig ^ 4) :=
    fun j ↦ (integral_centered_sq_le
        (memLp2_scaledFrobeniusNormSq_vecMulVec_sub (hX_meas j) (hX_mem j) Sig) rfl).trans
      (integral_scaledFrobeniusNormSq_sub_pow4_bound (hX_meas j) (hX_mem j) Sig (hM8 j) hSig)
  have hD_eq : (fun ω ↦ D ω ^ 2) =
      fun ω ↦ ((Fintype.card κ : ℝ)⁻¹) ^ 4 * (∑ j : κ, w j ω) ^ 2 := by
    ext ω; dsimp [D, w]; ring
  rw [hD_eq, integral_const_mul]
  have hk : (Fintype.card κ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  calc ((Fintype.card κ : ℝ)⁻¹) ^ 4 * ∫ ω, (∑ j : κ, w j ω) ^ 2 ∂P
      ≤ ((Fintype.card κ : ℝ)⁻¹) ^ 4 *
          ((Fintype.card κ : ℝ) * (8 * ((Fintype.card ι : ℝ) ^ 2 * C₈ + CSig ^ 4))) :=
        mul_le_mul_of_nonneg_left
          (integral_sq_sum_le_of_iIndepFun hw_meas hw_ind hw_mem2 hw_zero hw_var) (by positivity)
    _ = 8 * ((Fintype.card ι : ℝ) ^ 2 * C₈ + CSig ^ 4) / (Fintype.card κ : ℝ) ^ 3 := by
        field_simp [hk]

/-- Non-asymptotic variance bound for the off-diagonal centered pairwise inner-product sum. -/
theorem ledoitWolf_sampleSecondMoment_offdiag_var_le [DecidableEq κ] [DecidableEq ι]
    {X : κ → Ω → EuclideanSpace ℝ ι} {Sig : Matrix ι ι ℝ}
    (hX_meas : ∀ j, Measurable (X j)) (hX_indep : iIndepFun X P)
    (hX_mem : ∀ j, MemLp (fun ω ↦ ‖X j ω‖ ^ 2) 4 P)
    (hX_cov : ∀ j (i₁ i₂ : ι), ∫ ω, X j ω i₁ * X j ω i₂ ∂P = Sig i₁ i₂)
    {C₈ CSig Cp : ℝ} (hM8 : ∀ j, ∫ ω, (‖X j ω‖ ^ 2 / (Fintype.card ι : ℝ)) ^ 4 ∂P ≤ C₈)
    (hSig : ‖Sig‖ ≤ CSig) (hCp : 0 ≤ Cp)
    (hPair : ∀ a b : κ, a ≠ b →
      ∫ ω, (⟪X a ω, X b ω⟫_ℝ ^ 2 / (Fintype.card ι : ℝ)) ^ 2 ∂P ≤ Cp * (Fintype.card ι : ℝ)) :
    let Z : κ → Ω → Matrix ι ι ℝ :=
      fun j ω ↦ Matrix.vecMulVec (X j ω).ofLp (X j ω).ofLp - Sig
    let O : Ω → ℝ := fun ω ↦ ((Fintype.card κ : ℝ)⁻¹) ^ 2 *
      ∑ a : κ, ∑ b : κ, if a = b then (0 : ℝ) else Matrix.scaledFrobeniusInner (Z a ω) (Z b ω)
    ∫ ω, O ω ^ 2 ∂P ≤
      (2 * (4 * (Cp * (Fintype.card ι : ℝ) + 2 * CSig ^ 2 * √C₈ + CSig ^ 4))) /
        (Fintype.card κ : ℝ) ^ 2 := by
  intro Z O
  let I : κ → κ → Ω → ℝ :=
    fun a b ω ↦ if a = b then 0 else Matrix.scaledFrobeniusInner (Z a ω) (Z b ω)
  have hI_mem : ∀ a b, MemLp (I a b) 2 P := fun a b ↦ by
    by_cases hab : a = b
    · simp [I, hab]
    · have heq : I a b = fun ω ↦ (∑ i₁ : ι, ∑ i₂ : ι, Z a ω i₁ i₂ * Z b ω i₁ i₂) /
          (Fintype.card ι : ℝ) := by
        ext ω; simp [I, hab, Matrix.scaledFrobeniusInner_apply]
      rw [heq]
      exact memLp_div_const (memLp_finsetSum Finset.univ fun i₁ _ ↦
        memLp_finsetSum Finset.univ fun i₂ _ ↦ memLp2_mul_of_memLp4
          (memLp_entry_sub (hX_meas a) (hX_mem a) Sig i₁ i₂)
          (memLp_entry_sub (hX_meas b) (hX_mem b) Sig i₁ i₂)) _
  have hZ_zero : ∀ j i₁ i₂, ∫ ω, Z j ω i₁ i₂ ∂P = 0 := fun j i₁ i₂ ↦ by
    simp only [Z, Matrix.sub_apply, Matrix.vecMulVec_apply]
    have hi := (memLp_coord_mul_of_memLp_norm_sq (hX_meas j) (hX_mem j) i₁ i₂).integrable
      (by norm_num)
    rw [integral_sub hi (integrable_const _), integral_const, probReal_univ, one_smul,
      hX_cov j i₁ i₂, sub_self]
  have hind_iso : ∀ a b c d : κ, a ≠ b → a ≠ c → a ≠ d →
      ∫ ω, Matrix.scaledFrobeniusInner (Z a ω) (Z b ω) * I c d ω ∂P = 0 :=
    fun a b c d hab hac had ↦ by
      have heq : (fun ω ↦ Matrix.scaledFrobeniusInner (Z a ω) (Z b ω) * I c d ω) =
          fun ω ↦ (∑ i₁ : ι, ∑ i₂ : ι, (Z a ω i₁ i₂ * (Z b ω i₁ i₂ * I c d ω))) /
            (Fintype.card ι : ℝ) := by
        ext ω
        simp only [Matrix.scaledFrobeniusInner_apply, div_mul_eq_mul_div, Finset.sum_mul]
        congr 1
        refine Finset.sum_congr rfl fun i₁ _ ↦ Finset.sum_congr rfl fun i₂ _ ↦ by ring
      have hterm_int : ∀ i₁ i₂ : ι,
          Integrable (fun ω ↦ Z a ω i₁ i₂ * (Z b ω i₁ i₂ * I c d ω)) P := fun i₁ i₂ ↦ by
        have h1 := memLp2_mul_of_memLp4
          (memLp_entry_sub (hX_meas a) (hX_mem a) Sig i₁ i₂)
          (memLp_entry_sub (hX_meas b) (hX_mem b) Sig i₁ i₂)
        have hmul := h1.integrable_mul (hI_mem c d)
        change Integrable (fun ω ↦
          ((X a ω).ofLp i₁ * (X a ω).ofLp i₂ - Sig i₁ i₂) *
            ((X b ω).ofLp i₁ * (X b ω).ofLp i₂ - Sig i₁ i₂) * I c d ω) P at hmul
        dsimp only [Z]
        simpa only [Matrix.sub_apply, Matrix.vecMulVec_apply, mul_assoc] using hmul
      rw [heq, integral_div,
        integral_finsetSum _ fun i₁ _ ↦ integrable_finsetSum _ fun i₂ _ ↦ hterm_int i₁ i₂]
      have h0 : ∀ i₁ i₂ : ι, ∫ ω, Z a ω i₁ i₂ * (Z b ω i₁ i₂ * I c d ω) ∂P = 0 :=
        fun i₁ i₂ ↦ by
          let Sfin : Finset κ := {b, c, d}
          have haS : Disjoint ({a} : Finset κ) Sfin := by
            simp [Sfin, Finset.disjoint_singleton_left, hab, hac, had]
          let φ : (↥({a} : Finset κ) → EuclideanSpace ℝ ι) → ℝ := fun f ↦
            f ⟨a, Finset.mem_singleton_self a⟩ i₁ * f ⟨a, Finset.mem_singleton_self a⟩ i₂ -
              Sig i₁ i₂
          let ψ : (↥Sfin → EuclideanSpace ℝ ι) → ℝ := fun f ↦
            let vb := f ⟨b, by simp [Sfin]⟩
            let vc := f ⟨c, by simp [Sfin]⟩
            let vd := f ⟨d, by simp [Sfin]⟩
            (vb i₁ * vb i₂ - Sig i₁ i₂) *
              (if c = d then 0 else (∑ l₁ : ι, ∑ l₂ : ι,
                (vc l₁ * vc l₂ - Sig l₁ l₂) * (vd l₁ * vd l₂ - Sig l₁ l₂)) /
                  (Fintype.card ι : ℝ))
          have hφ_m : Measurable φ := by dsimp [φ]; fun_prop
          have hψ_m : Measurable ψ := by
            dsimp [ψ]
            by_cases hcd : c = d
            · simp [hcd]
            · simp only [hcd, ↓reduceIte]; fun_prop
          have hind := (hX_indep.indepFun_finset {a} Sfin haS hX_meas).comp hφ_m hψ_m
          have hfa :
              (φ ∘ fun ω (j : ↥({a} : Finset κ)) ↦ X j.val ω) = fun ω ↦ Z a ω i₁ i₂ := rfl
          have hfb : (ψ ∘ fun ω (j : ↥Sfin) ↦ X j.val ω) = fun ω ↦ Z b ω i₁ i₂ * I c d ω := by
            ext ω
            by_cases hcd : c = d
            · simp [ψ, I, Z, hcd]
            · simp only [Function.comp_apply, ψ, I, Z, hcd, ↓reduceIte,
                Matrix.scaledFrobeniusInner_apply, Matrix.sub_apply, Matrix.vecMulVec_apply]
          change ∫ ω, (fun ω ↦ Z a ω i₁ i₂) ω * (fun ω ↦ Z b ω i₁ i₂ * I c d ω) ω ∂P = 0
          rw [← hfa, ← hfb, hind.integral_fun_mul_eq_mul_integral
            (hφ_m.comp (Measurable.of_eval fun j ↦ hX_meas j.val)).aestronglyMeasurable
            (hψ_m.comp (Measurable.of_eval fun j ↦ hX_meas j.val)).aestronglyMeasurable]
          change (∫ ω, Z a ω i₁ i₂ ∂P) * _ = 0
          rw [hZ_zero a i₁ i₂, zero_mul]
      rw [Finset.sum_eq_zero fun i₁ _ ↦ by
        rw [integral_finsetSum _ fun i₂ _ ↦ hterm_int i₁ i₂]
        exact Finset.sum_eq_zero fun i₂ _ ↦ h0 i₁ i₂, zero_div]
  have hI_sq : ∀ a b : κ, a ≠ b →
      ∫ ω, I a b ω ^ 2 ∂P ≤ 4 * (Cp * (Fintype.card ι : ℝ) + 2 * CSig ^ 2 * √C₈ + CSig ^ 4) :=
    fun a b hab ↦ by
      have heqI : ∀ ω, I a b ω =
          ⟪X a ω, X b ω⟫_ℝ ^ 2 / (Fintype.card ι : ℝ) -
          Matrix.scaledFrobeniusInner (Matrix.vecMulVec (X a ω).ofLp (X a ω).ofLp) Sig -
          Matrix.scaledFrobeniusInner Sig (Matrix.vecMulVec (X b ω).ofLp (X b ω).ofLp) +
          Matrix.scaledFrobeniusNormSq Sig := fun ω ↦ by
        simp only [I, hab, ↓reduceIte, Z, Matrix.scaledFrobeniusInner_sub_left,
          Matrix.scaledFrobeniusInner_sub_right, Matrix.scaledFrobeniusNormSq_eq_inner,
          Matrix.scaledFrobeniusInner_vecMulVec]
        ring
      have hm1 : MemLp (fun ω ↦ ⟪X a ω, X b ω⟫_ℝ ^ 2 / (Fintype.card ι : ℝ)) 2 P := by
        have heq' : (fun ω ↦ ⟪X a ω, X b ω⟫_ℝ ^ 2 / (Fintype.card ι : ℝ)) =
            fun ω ↦ (∑ i₁ : ι, ∑ i₂ : ι, (X a ω i₁ * X a ω i₂) *
              (X b ω i₁ * X b ω i₂)) / (Fintype.card ι : ℝ) := by
          ext ω
          rw [← Matrix.scaledFrobeniusInner_vecMulVec, Matrix.scaledFrobeniusInner_apply]
          simp only [Matrix.vecMulVec_apply]
        rw [heq']
        exact memLp_div_const (memLp_finsetSum Finset.univ fun i₁ _ ↦
          memLp_finsetSum Finset.univ fun i₂ _ ↦ memLp2_mul_of_memLp4
            (memLp_coord_mul_of_memLp_norm_sq (hX_meas a) (hX_mem a) i₁ i₂)
            (memLp_coord_mul_of_memLp_norm_sq (hX_meas b) (hX_mem b) i₁ i₂)) _
      have h2_int : ∀ j : κ, Integrable
          (fun ω ↦ CSig ^ 2 * (‖X j ω‖ ^ 2 / (Fintype.card ι : ℝ)) ^ 2) P := fun j ↦
        ((memLp_div_const (hX_mem j) _).mono_exponent (by norm_num)).integrable_sq.const_mul _
      have hpt : ∀ ω, I a b ω ^ 2 ≤
          4 * ((⟪X a ω, X b ω⟫_ℝ ^ 2 / (Fintype.card ι : ℝ)) ^ 2 +
            CSig ^ 2 * (‖X a ω‖ ^ 2 / (Fintype.card ι : ℝ)) ^ 2 +
            CSig ^ 2 * (‖X b ω‖ ^ 2 / (Fintype.card ι : ℝ)) ^ 2 + CSig ^ 4) := fun ω ↦ by
        set u₁ := ⟪X a ω, X b ω⟫_ℝ ^ 2 / (Fintype.card ι : ℝ)
        set u₂ := Matrix.scaledFrobeniusInner (Matrix.vecMulVec (X a ω).ofLp (X a ω).ofLp) Sig
        set u₃ := Matrix.scaledFrobeniusInner Sig (Matrix.vecMulVec (X b ω).ofLp (X b ω).ofLp)
        set u₄ := Matrix.scaledFrobeniusNormSq Sig
        have hfour : (u₁ - u₂ - u₃ + u₄) ^ 2 ≤ 4 * (u₁ ^ 2 + u₂ ^ 2 + u₃ ^ 2 + u₄ ^ 2) := by
          nlinarith [sq_nonneg (u₁ + u₂), sq_nonneg (u₁ + u₃), sq_nonneg (u₁ - u₄),
            sq_nonneg (u₂ - u₃), sq_nonneg (u₂ + u₄), sq_nonneg (u₃ + u₄)]
        have hbd : ∀ j : κ, Matrix.scaledFrobeniusInner
            (Matrix.vecMulVec (X j ω).ofLp (X j ω).ofLp) Sig ^ 2 ≤
            CSig ^ 2 * (‖X j ω‖ ^ 2 / (Fintype.card ι : ℝ)) ^ 2 := fun j ↦ by
          have hb := Matrix.abs_scaledFrobeniusInner_vecMulVec_le Sig (X j ω)
          rw [Matrix.scaledFrobeniusInner_comm] at hb
          have hsq := pow_le_pow_left₀ (abs_nonneg _)
            (hb.trans (mul_le_mul_of_nonneg_right hSig (by positivity))) 2
          rwa [sq_abs, mul_pow] at hsq
        have hu₂ := hbd a
        have hu₃ : u₃ ^ 2 ≤ CSig ^ 2 * (‖X b ω‖ ^ 2 / (Fintype.card ι : ℝ)) ^ 2 := by
          dsimp only [u₃]
          rw [Matrix.scaledFrobeniusInner_comm]
          exact hbd b
        have hu₄ : u₄ ^ 2 ≤ CSig ^ 4 := by
          have h1 := (Matrix.scaledFrobeniusNormSq_le_l2_opNorm_sq Sig).trans
            (pow_le_pow_left₀ (norm_nonneg _) hSig 2)
          simpa [u₄, ← pow_mul] using
            pow_le_pow_left₀ (Matrix.scaledFrobeniusNormSq_nonneg Sig) h1 2
        rw [heqI ω]
        linarith [hfour, hu₂, hu₃, hu₄]
      have h1_int := hm1.integrable_sq
      have h12_int : Integrable (fun ω ↦ (⟪X a ω, X b ω⟫_ℝ ^ 2 / (Fintype.card ι : ℝ)) ^ 2 +
          CSig ^ 2 * (‖X a ω‖ ^ 2 / (Fintype.card ι : ℝ)) ^ 2) P := h1_int.add (h2_int a)
      have h123_int : Integrable (fun ω ↦ (⟪X a ω, X b ω⟫_ℝ ^ 2 / (Fintype.card ι : ℝ)) ^ 2 +
          CSig ^ 2 * (‖X a ω‖ ^ 2 / (Fintype.card ι : ℝ)) ^ 2 +
          CSig ^ 2 * (‖X b ω‖ ^ 2 / (Fintype.card ι : ℝ)) ^ 2) P := h12_int.add (h2_int b)
      have hadd1 := integral_add h123_int (integrable_const (CSig ^ 4))
      have hadd2 := integral_add h12_int (h2_int b)
      have hadd3 := integral_add h1_int (h2_int a)
      calc ∫ ω, I a b ω ^ 2 ∂P
          ≤ ∫ ω, 4 * ((⟪X a ω, X b ω⟫_ℝ ^ 2 / (Fintype.card ι : ℝ)) ^ 2 +
              CSig ^ 2 * (‖X a ω‖ ^ 2 / (Fintype.card ι : ℝ)) ^ 2 +
              CSig ^ 2 * (‖X b ω‖ ^ 2 / (Fintype.card ι : ℝ)) ^ 2 + CSig ^ 4) ∂P :=
            integral_mono (hI_mem a b).integrable_sq
              ((h123_int.add (integrable_const _)).const_mul 4) hpt
        _ = 4 * ((∫ ω, (⟪X a ω, X b ω⟫_ℝ ^ 2 / (Fintype.card ι : ℝ)) ^ 2 ∂P) +
              CSig ^ 2 * (∫ ω, (‖X a ω‖ ^ 2 / (Fintype.card ι : ℝ)) ^ 2 ∂P) +
              CSig ^ 2 * (∫ ω, (‖X b ω‖ ^ 2 / (Fintype.card ι : ℝ)) ^ 2 ∂P) + CSig ^ 4) := by
            rw [integral_const_mul, hadd1, hadd2, hadd3, integral_const_mul, integral_const_mul,
              integral_const, probReal_univ, one_smul]
        _ ≤ 4 * (Cp * (Fintype.card ι : ℝ) + CSig ^ 2 * √C₈ + CSig ^ 2 * √C₈ + CSig ^ 4) := by
            gcongr
            · exact hPair a b hab
            · exact expected_norm_sq_div_sq_le (hX_mem a) (hM8 a)
            · exact expected_norm_sq_div_sq_le (hX_mem b) (hM8 b)
        _ = 4 * (Cp * (Fintype.card ι : ℝ) + 2 * CSig ^ 2 * √C₈ + CSig ^ 4) := by ring
  set M : ℝ := 4 * (Cp * (Fintype.card ι : ℝ) + 2 * CSig ^ 2 * √C₈ + CSig ^ 4)
  have hM_nn : 0 ≤ M := by
    have hCSig : 0 ≤ CSig := (norm_nonneg Sig).trans hSig
    have hp : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
    have hsq := Real.sqrt_nonneg C₈
    positivity
  have hcross : ∀ a b c d : κ,
      ∫ ω, I a b ω * I c d ω ∂P ≤
        (if a ≠ b ∧ ((a = c ∧ b = d) ∨ (a = d ∧ b = c)) then M else 0) :=
    fun a b c d ↦ by
      by_cases hab : a = b
      · simp [I, hab]
      · by_cases hcd : c = d
        · simp [I, hcd]; split_ifs <;> linarith
        · by_cases hmatch : (a = c ∧ b = d) ∨ (a = d ∧ b = c)
          · have heq : (fun ω ↦ I a b ω * I c d ω) = fun ω ↦ I a b ω ^ 2 := by
              rcases hmatch with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · ext ω; ring
              · ext ω
                have hba : I b a ω = I a b ω := by
                  simp only [I, hab, Ne.symm hab, ↓reduceIte, Matrix.scaledFrobeniusInner_comm]
                rw [hba]; ring
            rw [heq]; simp only [hab, hmatch, ne_eq, not_false_eq_true, and_self, ↓reduceIte]
            exact hI_sq a b hab
          · have hzero : ∫ ω, I a b ω * I c d ω ∂P = 0 := by
              by_cases ha : a ≠ c ∧ a ≠ d
              · simpa only [I, hab, ↓reduceIte] using hind_iso a b c d hab ha.1 ha.2
              · have hb : b ≠ c ∧ b ≠ d := by
                  rcases eq_or_ne a c with rfl | hac
                  · exact ⟨Ne.symm hab, fun hbd ↦ hmatch (Or.inl ⟨rfl, hbd⟩)⟩
                  · have had : a = d := Classical.byContradiction fun h ↦ ha ⟨hac, h⟩
                    subst had
                    exact ⟨fun hbc ↦ hmatch (Or.inr ⟨rfl, hbc⟩), Ne.symm hab⟩
                simp_rw [show ∀ ω, I a b ω * I c d ω =
                    Matrix.scaledFrobeniusInner (Z b ω) (Z a ω) * I c d ω from fun ω ↦ by
                  simp only [I, hab, ↓reduceIte, Matrix.scaledFrobeniusInner_comm]]
                exact hind_iso b a c d (Ne.symm hab) hb.1 hb.2
            rw [hzero]; split_ifs <;> linarith
  have hO_eq : (fun ω ↦ O ω ^ 2) = fun ω ↦ ((Fintype.card κ : ℝ)⁻¹) ^ 4 *
      ∑ a : κ, ∑ b : κ, ∑ c : κ, ∑ d : κ, I a b ω * I c d ω := by
    ext ω
    rw [show O ω = ((Fintype.card κ : ℝ)⁻¹) ^ 2 * ∑ a : κ, ∑ b : κ, I a b ω by simp [O, I],
      mul_pow, ← pow_mul]
    congr 1
    rw [sq, Finset.sum_mul]
    simp_rw [Finset.sum_mul, Finset.mul_sum]
  have hi_pair : ∀ a b c d : κ, Integrable (fun ω ↦ I a b ω * I c d ω) P :=
    fun a b c d ↦ (hI_mem a b).integrable_mul (hI_mem c d)
  rw [hO_eq, integral_const_mul, integral_finsetSum _ fun a _ ↦
    integrable_finsetSum _ fun b _ ↦ integrable_finsetSum _ fun c _ ↦
      integrable_finsetSum _ fun d _ ↦ hi_pair a b c d]
  have hstep : ∀ a : κ,
      ∫ ω, ∑ b : κ, ∑ c : κ, ∑ d : κ, I a b ω * I c d ω ∂P =
        ∑ b : κ, ∑ c : κ, ∑ d : κ, ∫ ω, I a b ω * I c d ω ∂P := fun a ↦ by
    rw [integral_finsetSum _ fun b _ ↦ integrable_finsetSum _ fun c _ ↦
      integrable_finsetSum _ fun d _ ↦ hi_pair a b c d]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [integral_finsetSum _ fun c _ ↦ integrable_finsetSum _ fun d _ ↦ hi_pair a b c d]
    exact Finset.sum_congr rfl fun c _ ↦ integral_finsetSum _ fun d _ ↦ hi_pair a b c d
  have houter : (∑ a : κ, ∫ ω, ∑ b : κ, ∑ c : κ, ∑ d : κ, I a b ω * I c d ω ∂P) =
      ∑ a : κ, ∑ b : κ, ∑ c : κ, ∑ d : κ, ∫ ω, I a b ω * I c d ω ∂P :=
    Finset.sum_congr rfl fun a _ ↦ hstep a
  rw [houter]
  have hsum_bound :
      (∑ a : κ, ∑ b : κ, ∑ c : κ, ∑ d : κ, ∫ ω, I a b ω * I c d ω ∂P) ≤
        2 * (Fintype.card κ : ℝ) ^ 2 * M := by
    have hsplit : ∀ a b c d : κ,
        (if a ≠ b ∧ ((a = c ∧ b = d) ∨ (a = d ∧ b = c)) then M else 0) ≤
          (if a = c ∧ b = d then M else 0) + (if a = d ∧ b = c then M else 0) :=
      fun a b c d ↦ by
        by_cases h1 : a = c ∧ b = d <;> by_cases h2 : a = d ∧ b = c <;>
          simp [h1, h2] <;> split_ifs <;> linarith
    refine (Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦
      Finset.sum_le_sum fun c _ ↦ Finset.sum_le_sum fun d _ ↦
        (hcross a b c d).trans (hsplit a b c d)).trans_eq ?_
    simp only [Finset.sum_add_distrib]
    have h1 : (∑ a : κ, ∑ b : κ, ∑ c : κ, ∑ d : κ, if a = c ∧ b = d then M else 0) =
        (Fintype.card κ : ℝ) ^ 2 * M := by
      simp_rw [show ∀ a b c d : κ, (if a = c ∧ b = d then M else 0) =
          if b = d then (if a = c then M else 0) else 0 by
        intro a b c d; split_ifs <;> simp_all]
      simp [sq, mul_assoc]
    have h2 : (∑ a : κ, ∑ b : κ, ∑ c : κ, ∑ d : κ, if a = d ∧ b = c then M else 0) =
        (Fintype.card κ : ℝ) ^ 2 * M := by
      simp_rw [show ∀ a b c d : κ, (if a = d ∧ b = c then M else 0) =
          if a = d then (if b = c then M else 0) else 0 by
        intro a b c d; split_ifs <;> simp_all]
      simp [sq, mul_assoc]
    rw [h1, h2]; ring
  have hk : (Fintype.card κ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  calc ((Fintype.card κ : ℝ)⁻¹) ^ 4 * _
      ≤ ((Fintype.card κ : ℝ)⁻¹) ^ 4 * (2 * (Fintype.card κ : ℝ) ^ 2 * M) :=
        mul_le_mul_of_nonneg_left hsum_bound (by positivity)
    _ = 2 * M / (Fintype.card κ : ℝ) ^ 2 := by field_simp [hk]

/-- Non-asymptotic quadratic bound for the centered inner-product fluctuation
`2 * ⟨Sig - μ • 1, S - Sig⟩_{F,p}`. -/
theorem ledoitWolf_centered_inner_mse_le [DecidableEq ι] [Nonempty ι]
    {X : κ → Ω → EuclideanSpace ℝ ι} {Sig : Matrix ι ι ℝ}
    (hX_meas : ∀ j, Measurable (X j)) (hX_indep : iIndepFun X P)
    (hX_mem : ∀ j, MemLp (fun ω ↦ ‖X j ω‖ ^ 2) 4 P)
    (hX_cov : ∀ j (i₁ i₂ : ι), ∫ ω, X j ω i₁ * X j ω i₂ ∂P = Sig i₁ i₂)
    {C₈ CSig : ℝ} (hM8 : ∀ j, ∫ ω, (‖X j ω‖ ^ 2 / (Fintype.card ι : ℝ)) ^ 4 ∂P ≤ C₈)
    (hSig : ‖Sig‖ ≤ CSig) :
    let S : Ω → Matrix ι ι ℝ := fun ω ↦ TauCeti.sampleSecondMoment fun j i ↦ (X j ω) i
    let A : Matrix ι ι ℝ := Sig - ledoitWolfMu Sig • (1 : Matrix ι ι ℝ)
    ∫ ω, (2 * Matrix.scaledFrobeniusInner A (S ω - Sig)) ^ 2 ∂P ≤
      16 * CSig ^ 2 * √C₈ / (Fintype.card κ : ℝ) := by
  intro S A
  let Z : κ → Ω → Matrix ι ι ℝ :=
    fun j ω ↦ Matrix.vecMulVec (X j ω).ofLp (X j ω).ofLp - Sig
  let u : κ → Ω → ℝ := fun j ω ↦ Matrix.scaledFrobeniusInner A (Z j ω)
  have hu_meas : ∀ j, Measurable (u j) := fun j ↦ by
    dsimp [u, Z]
    simp only [Matrix.scaledFrobeniusInner_apply, Matrix.sub_apply, Matrix.vecMulVec_apply]
    have hm := hX_meas j
    fun_prop
  have hu_ind : iIndepFun u P := by
    refine hX_indep.comp (fun _ v ↦ Matrix.scaledFrobeniusInner A
      (Matrix.vecMulVec v.ofLp v.ofLp - Sig)) fun _ ↦ ?_
    simp only [Matrix.scaledFrobeniusInner_apply, Matrix.sub_apply, Matrix.vecMulVec_apply]
    fun_prop
  have hu_mem : ∀ j, MemLp (u j) 2 P := fun j ↦ by
    have heq : u j = fun ω ↦ (∑ i₁ : ι, ∑ i₂ : ι, A i₁ i₂ * Z j ω i₁ i₂) /
        (Fintype.card ι : ℝ) := by ext ω; simp [u, Matrix.scaledFrobeniusInner_apply]
    rw [heq]
    exact memLp_div_const (memLp_finsetSum Finset.univ fun i₁ _ ↦
      memLp_finsetSum Finset.univ fun i₂ _ ↦
        ((memLp_entry_sub (hX_meas j) (hX_mem j) Sig i₁ i₂).mono_exponent
          (by norm_num)).const_mul _) _
  have hu_zero : ∀ j, ∫ ω, u j ω ∂P = 0 := fun j ↦ by
    have heq : u j = fun ω ↦ (∑ i₁ : ι, ∑ i₂ : ι, A i₁ i₂ * Z j ω i₁ i₂) /
        (Fintype.card ι : ℝ) := by ext ω; simp [u, Matrix.scaledFrobeniusInner_apply]
    have hZi : ∀ i₁ i₂, Integrable (fun ω ↦ A i₁ i₂ * Z j ω i₁ i₂) P := fun i₁ i₂ ↦
      ((memLp_entry_sub (hX_meas j) (hX_mem j) Sig i₁ i₂).integrable (by norm_num)).const_mul _
    have hZ0 : ∀ i₁ i₂, ∫ ω, Z j ω i₁ i₂ ∂P = 0 := fun i₁ i₂ ↦ by
      simp only [Z, Matrix.sub_apply, Matrix.vecMulVec_apply]
      have hi := (memLp_coord_mul_of_memLp_norm_sq (hX_meas j) (hX_mem j) i₁ i₂).integrable
        (by norm_num)
      rw [integral_sub hi (integrable_const _), integral_const, probReal_univ, one_smul,
        hX_cov j i₁ i₂, sub_self]
    rw [heq, integral_div, integral_finsetSum _ fun i₁ _ ↦ integrable_finsetSum _ fun i₂ _ ↦
      hZi i₁ i₂]
    have hsum0 : (∑ i₁ : ι, ∫ ω, ∑ i₂ : ι, A i₁ i₂ * Z j ω i₁ i₂ ∂P) = 0 :=
      Finset.sum_eq_zero fun i₁ _ ↦ by
        rw [integral_finsetSum _ fun i₂ _ ↦ hZi i₁ i₂]
        exact Finset.sum_eq_zero fun i₂ _ ↦ by rw [integral_const_mul, hZ0 i₁ i₂, mul_zero]
    rw [hsum0, zero_div]
  have hμ_abs : |ledoitWolfMu Sig| ≤ CSig := by
    have h1 : ledoitWolfMu Sig ^ 2 ≤ Matrix.scaledFrobeniusNormSq Sig := by
      have hpy := Matrix.scaledFrobeniusNormSq_eq_sub_sq_add Sig 0
      simp only [zero_smul, sub_zero, ledoitWolfMu_def] at hpy ⊢
      linarith [Matrix.scaledFrobeniusNormSq_nonneg (Sig - (Sig.trace / (Fintype.card ι : ℝ)) • 1)]
    have h2 := h1.trans ((Matrix.scaledFrobeniusNormSq_le_l2_opNorm_sq Sig).trans
      (pow_le_pow_left₀ (norm_nonneg _) hSig 2))
    rw [← sq_abs (ledoitWolfMu Sig)] at h2
    exact le_of_pow_le_pow_left₀ two_ne_zero ((norm_nonneg Sig).trans hSig) h2
  have hAnorm : ‖A‖ ≤ 2 * CSig := by
    have h1 : ‖(ledoitWolfMu Sig • (1 : Matrix ι ι ℝ))‖ ≤ CSig := by
      rw [norm_smul, Real.norm_eq_abs, norm_one, mul_one]; exact hμ_abs
    calc ‖A‖ = ‖Sig - ledoitWolfMu Sig • (1 : Matrix ι ι ℝ)‖ := rfl
      _ ≤ ‖Sig‖ + ‖ledoitWolfMu Sig • (1 : Matrix ι ι ℝ)‖ := norm_sub_le _ _
      _ ≤ CSig + CSig := add_le_add hSig h1
      _ = 2 * CSig := by ring
  have hu_var : ∀ j, ∫ ω, u j ω ^ 2 ∂P ≤ 4 * CSig ^ 2 * √C₈ := fun j ↦ by
    let Mj : Ω → ℝ := fun ω ↦
      Matrix.scaledFrobeniusInner A (Matrix.vecMulVec (X j ω).ofLp (X j ω).ofLp)
    have hc : ∀ ω, Mj ω - Matrix.scaledFrobeniusInner A Sig = u j ω := fun ω ↦ by
      rw [show Mj ω = Matrix.scaledFrobeniusInner A (Matrix.vecMulVec (X j ω).ofLp (X j ω).ofLp)
          from rfl,
        show u j ω =
            Matrix.scaledFrobeniusInner A (Matrix.vecMulVec (X j ω).ofLp (X j ω).ofLp - Sig)
          from rfl,
        Matrix.scaledFrobeniusInner_sub_right]
    have hmemM : MemLp Mj 2 P := by
      have heq : Mj = fun ω ↦ u j ω + Matrix.scaledFrobeniusInner A Sig := by
        ext ω; rw [← hc ω]; ring
      rw [heq]; exact (hu_mem j).add (memLp_const _)
    have hint_M : ∫ ω, Mj ω ∂P = Matrix.scaledFrobeniusInner A Sig := by
      have heq : Mj = fun ω ↦ u j ω + Matrix.scaledFrobeniusInner A Sig := by
        ext ω; rw [← hc ω]; ring
      rw [heq]
      have hadd := integral_add ((hu_mem j).integrable one_le_two)
        (integrable_const (Matrix.scaledFrobeniusInner A Sig))
      rw [hadd, hu_zero j, zero_add, integral_const, probReal_univ, one_smul]
    have hvar_le : ∫ ω, u j ω ^ 2 ∂P ≤ ∫ ω, Mj ω ^ 2 ∂P := by
      simpa only [hc] using integral_centered_sq_le hmemM hint_M
    have hptM : ∀ ω, Mj ω ^ 2 ≤ (2 * CSig) ^ 2 * (‖X j ω‖ ^ 2 / (Fintype.card ι : ℝ)) ^ 2 :=
      fun ω ↦ by
        have hb := (Matrix.abs_scaledFrobeniusInner_vecMulVec_le A (X j ω)).trans
          (mul_le_mul_of_nonneg_right hAnorm (by positivity))
        have hsq := pow_le_pow_left₀ (abs_nonneg _) hb 2
        rwa [sq_abs, mul_pow] at hsq
    have hi2 := integrable_sq_of_memLp_four (memLp_div_const (hX_mem j) (Fintype.card ι : ℝ))
    calc ∫ ω, u j ω ^ 2 ∂P ≤ ∫ ω, Mj ω ^ 2 ∂P := hvar_le
      _ ≤ ∫ ω, (2 * CSig) ^ 2 * (‖X j ω‖ ^ 2 / (Fintype.card ι : ℝ)) ^ 2 ∂P :=
          integral_mono hmemM.integrable_sq (hi2.const_mul _) hptM
      _ = (2 * CSig) ^ 2 * ∫ ω, (‖X j ω‖ ^ 2 / (Fintype.card ι : ℝ)) ^ 2 ∂P :=
          integral_const_mul _ _
      _ ≤ (2 * CSig) ^ 2 * √C₈ :=
          mul_le_mul_of_nonneg_left (expected_norm_sq_div_sq_le (hX_mem j) (hM8 j)) (sq_nonneg _)
      _ = 4 * CSig ^ 2 * √C₈ := by ring
  have hT_eq : (fun ω ↦ (2 * Matrix.scaledFrobeniusInner A (S ω - Sig)) ^ 2) =
      fun ω ↦ 4 * ((Fintype.card κ : ℝ)⁻¹) ^ 2 * (∑ j : κ, u j ω) ^ 2 := by
    ext ω
    rw [show S ω - Sig = ((Fintype.card κ : ℝ)⁻¹) • ∑ j : κ, Z j ω from
        sampleSecondMoment_sub_eq_inv_sum (fun j ↦ X j ω) Sig,
      Matrix.scaledFrobeniusInner_smul_right, Matrix.scaledFrobeniusInner_sum_right]
    dsimp [u]; ring
  rw [hT_eq, integral_const_mul]
  have hk : (Fintype.card κ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  calc 4 * ((Fintype.card κ : ℝ)⁻¹) ^ 2 * ∫ ω, (∑ j : κ, u j ω) ^ 2 ∂P
      ≤ 4 * ((Fintype.card κ : ℝ)⁻¹) ^ 2 * ((Fintype.card κ : ℝ) * (4 * CSig ^ 2 * √C₈)) :=
        mul_le_mul_of_nonneg_left
          (integral_sq_sum_le_of_iIndepFun hu_meas hu_ind hu_mem hu_zero hu_var) (by positivity)
    _ = 16 * CSig ^ 2 * √C₈ / (Fintype.card κ : ℝ) := by field_simp [hk]; ring

end FluctuationBounds

end ProbabilityTheory

module

public import PaperLib.Statistics.SampleCovariance.LedoitWolf
public import PaperLib.Statistics.SampleCovariance.LedoitWolfMoments
public import PaperLib.Statistics.SampleCovariance.ScaledFrobenius
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Probability.Independence.Basic
public import TauCeti.Analysis.Matrix.SampleSecondMoment

import PaperLib.Statistics.SampleCovariance.LedoitWolfBounds
import Mathlib.Algebra.Order.Star.Real
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# High-Dimensional $L^2$ Consistency of the Ledoit–Wolf Estimator

High-dimensional $L^2$ consistency under the proportional asymptotic regime $p_n / k_n \le C$ for
the Ledoit–Wolf sample statistics $(m_n, d_n^2, \bar{b}_n^2, b_n^2, a_n^2)$, the shrinkage
estimator $S_n^*$, and asymptotic equivalence of its expected quadratic loss with the population
linear shrinkage oracle $\Sigma_n^*$ (Ledoit and Wolf 2004).

## Main declarations

* `ProbabilityTheory.ledoitWolf_l2_consistency`: quadratic-mean convergence of
  $(m_n, d_n^2, \bar{b}_n^2, b_n^2, a_n^2, S_n^*)$ to
  $(\mu_n, \delta_n^2, \beta_n^2, \beta_n^2, \alpha_n^2, \Sigma_n^*)$ under $p_n / k_n \le C$.
* `ProbabilityTheory.ledoitWolf_l2_consistency_risk`: asymptotic oracle quadratic-risk equivalence
  $\bigl|\mathbb{E}[\|S_n^* - \Sigma_n\|_{F,p_n}^2] -
  \mathbb{E}[\|\Sigma_n^* - \Sigma_n\|_{F,p_n}^2]\bigr| \to 0$.

## References

* Javier Enrique Aguilar, Paul-Christian Bürkner, *Dependency-Aware Shrinkage Priors for High
  Dimensional Regression*, arXiv:2505.10715 (2025) (source licensed under CC BY 4.0).
-/

open Filter MeasureTheory
open scoped ENNReal InnerProductSpace Matrix Matrix.Norms.L2Operator Topology

namespace ProbabilityTheory

section AsymptoticConsistency

private lemma tendsto_zero_of_bound_div {u : ℕ → ℝ} (K : ℝ)
    {n_seq : ℕ → ℝ} (hn_top : Tendsto n_seq atTop atTop)
    (hu_nn : ∀ n, 0 ≤ u n) (hu_le : ∀ n, u n ≤ K / n_seq n) :
    Tendsto u atTop (nhds 0) := by
  have hlim : Tendsto (fun n ↦ K / n_seq n) atTop (nhds 0) := by
    simpa only [div_eq_mul_inv, mul_zero, Function.comp_def] using
      tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp hn_top)
  exact squeeze_zero hu_nn hu_le hlim

private lemma integral_sqrt_mul_sqrt_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f g : Ω → ℝ} (hf_nn : ∀ ω, 0 ≤ f ω) (hg_nn : ∀ ω, 0 ≤ g ω)
    (hf : Integrable f P) (hg : Integrable g P) :
    ∫ ω, √(f ω) * √(g ω) ∂P ≤ √(∫ ω, f ω ∂P) * √(∫ ω, g ω ∂P) := by
  have hsqrtf : MemLp (fun ω ↦ √(f ω)) 2 P :=
    (memLp_two_iff_integrable_sq
      (Real.continuous_sqrt.comp_aestronglyMeasurable hf.aestronglyMeasurable)).mpr
      (by simpa only [Real.sq_sqrt (hf_nn _)] using hf)
  have hsqrtg : MemLp (fun ω ↦ √(g ω)) 2 P :=
    (memLp_two_iff_integrable_sq
      (Real.continuous_sqrt.comp_aestronglyMeasurable hg.aestronglyMeasurable)).mpr
      (by simpa only [Real.sq_sqrt (hg_nn _)] using hg)
  have hprod_int := hsqrtf.integrable_mul hsqrtg
  set a := √(∫ ω, f ω ∂P)
  set b := √(∫ ω, g ω ∂P)
  have ha_nn : 0 ≤ a := Real.sqrt_nonneg _
  have hb_nn : 0 ≤ b := Real.sqrt_nonneg _
  have hf_int_nn : 0 ≤ ∫ ω, f ω ∂P := integral_nonneg hf_nn
  have hg_int_nn : 0 ≤ ∫ ω, g ω ∂P := integral_nonneg hg_nn
  by_cases ha0 : a = 0
  · have hf0 : ∫ ω, f ω ∂P = 0 := by
      have hsq := Real.sq_sqrt hf_int_nn
      dsimp only [a] at ha0; rw [ha0] at hsq; linarith
    have hae : f =ᵐ[P] 0 := (integral_eq_zero_iff_of_nonneg hf_nn hf).mp hf0
    have h0 : ∫ ω, √(f ω) * √(g ω) ∂P = 0 :=
      integral_eq_zero_of_ae (hae.mono fun ω hω ↦ by
        change f ω = 0 at hω; simp only [Pi.zero_apply]; rw [hω, Real.sqrt_zero, zero_mul])
    rw [h0, ha0, zero_mul]
  · by_cases hb0 : b = 0
    · have hg0 : ∫ ω, g ω ∂P = 0 := by
        have hsq := Real.sq_sqrt hg_int_nn
        dsimp only [b] at hb0; rw [hb0] at hsq; linarith
      have hae : g =ᵐ[P] 0 := (integral_eq_zero_iff_of_nonneg hg_nn hg).mp hg0
      have h0 : ∫ ω, √(f ω) * √(g ω) ∂P = 0 :=
        integral_eq_zero_of_ae (hae.mono fun ω hω ↦ by
          change g ω = 0 at hω; simp only [Pi.zero_apply]; rw [hω, Real.sqrt_zero, mul_zero])
      rw [h0, hb0, mul_zero]
    · have ha_pos : 0 < a := lt_of_le_of_ne ha_nn (Ne.symm ha0)
      have hb_pos : 0 < b := lt_of_le_of_ne hb_nn (Ne.symm hb0)
      have hnonneg : 0 ≤ ∫ ω, (√(f ω) / a - √(g ω) / b) ^ 2 ∂P :=
        integral_nonneg fun _ ↦ sq_nonneg _
      have h1 : Integrable (fun ω ↦ f ω / a ^ 2) P := hf.div_const _
      have h2 : Integrable (fun ω ↦ g ω / b ^ 2) P := hg.div_const _
      have h3 : Integrable (fun ω ↦ 2 * (√(f ω) * √(g ω)) / (a * b)) P :=
        (hprod_int.const_mul 2).div_const _
      have hexp : (fun ω ↦ (√(f ω) / a - √(g ω) / b) ^ 2) =
          fun ω ↦ (f ω / a ^ 2 + g ω / b ^ 2) - 2 * (√(f ω) * √(g ω)) / (a * b) := by
        ext ω; rw [sub_sq, div_pow, div_pow, Real.sq_sqrt (hf_nn ω), Real.sq_sqrt (hg_nn ω)]; ring
      have hsub_i := integral_sub (h1.add h2) h3
      have hadd_i := integral_add h1 h2
      dsimp only [Pi.add_apply, Pi.sub_apply] at hsub_i hadd_i
      rw [hexp, hsub_i, hadd_i, integral_div, integral_div, integral_div,
        integral_const_mul] at hnonneg
      have ha2 : (∫ ω, f ω ∂P) / a ^ 2 = 1 := by
        have hsq : a ^ 2 = ∫ ω, f ω ∂P := Real.sq_sqrt hf_int_nn
        rw [← hsq, div_self (pow_ne_zero 2 ha0)]
      have hb2 : (∫ ω, g ω ∂P) / b ^ 2 = 1 := by
        have hsq : b ^ 2 = ∫ ω, g ω ∂P := Real.sq_sqrt hg_int_nn
        rw [← hsq, div_self (pow_ne_zero 2 hb0)]
      rw [ha2, hb2, sub_nonneg, div_le_iff₀ (mul_pos ha_pos hb_pos)] at hnonneg
      linarith

/-- **High-dimensional $L^2$ consistency of the Ledoit–Wolf estimator (Ledoit and Wolf 2004)**:
along any sequence of sample sizes `k_n → ∞` and dimensions `p_n` with `p_n / k_n ≤ C`, uniform
spectral norm bound `‖Σ_n‖ ≤ C_Σ`, uniform eighth-moment bound `C_8`, and pairwise inner-product
fourth-moment bound `C_p`, the estimators `m_n`, `d_n^2`, `b̄_n^2`, `b_n^2`, `a_n^2`, and `S_n^*`
all converge in quadratic mean to `μ_n`, `δ_n^2`, `β_n^2`, `β_n^2`, `α_n^2`, and `Σ_n^*`. -/
public theorem ledoitWolf_l2_consistency
    {κ ι Ω : ℕ → Type*}
    [∀ n, Fintype (κ n)] [∀ n, Nonempty (κ n)]
    [∀ n, Fintype (ι n)] [∀ n, DecidableEq (ι n)] [∀ n, Nonempty (ι n)]
    [∀ n, MeasurableSpace (Ω n)]
    (P : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (P n)]
    (X : ∀ n, κ n → Ω n → EuclideanSpace ℝ (ι n))
    (Sig : ∀ n, Matrix (ι n) (ι n) ℝ)
    (hX_meas : ∀ n j, Measurable (X n j))
    (hX_indep : ∀ n, iIndepFun (X n) (P n))
    (hX_mem : ∀ n j, MemLp (fun ω ↦ ‖X n j ω‖ ^ 2) 4 (P n))
    (hX_cov : ∀ n j (i₁ i₂ : ι n), ∫ ω, X n j ω i₁ * X n j ω i₂ ∂(P n) = Sig n i₁ i₂)
    {C C₈ CSig Cp : ℝ} (hCp : 0 ≤ Cp)
    (hratio : ∀ n, (Fintype.card (ι n) : ℝ) / (Fintype.card (κ n) : ℝ) ≤ C)
    (hM8 : ∀ n j, ∫ ω, (‖X n j ω‖ ^ 2 / (Fintype.card (ι n) : ℝ)) ^ 4 ∂(P n) ≤ C₈)
    (hSig : ∀ n, ‖Sig n‖ ≤ CSig)
    (hPair : ∀ n (a b : κ n), a ≠ b →
      ∫ ω, (⟪X n a ω, X n b ω⟫_ℝ ^ 2 / (Fintype.card (ι n) : ℝ)) ^ 2 ∂(P n) ≤
        Cp * (Fintype.card (ι n) : ℝ))
    (hn_top : Tendsto (fun n ↦ (Fintype.card (κ n) : ℝ)) atTop atTop) :
    let S : ∀ n, Ω n → Matrix (ι n) (ι n) ℝ :=
      fun n ω ↦ TauCeti.sampleSecondMoment fun j i ↦ (X n j ω) i
    let SigStar : ∀ n, Ω n → Matrix (ι n) (ι n) ℝ := fun n ω ↦
      if ledoitWolfDeltaSq (P n) (S n) (Sig n) = 0 then ledoitWolfMu (Sig n) • 1
      else ledoitWolfOracle
        ((ledoitWolfBetaSq (P n) (S n) (Sig n) / ledoitWolfDeltaSq (P n) (S n) (Sig n)) *
          ledoitWolfMu (Sig n))
        (ledoitWolfAlphaSq (Sig n) / ledoitWolfDeltaSq (P n) (S n) (Sig n)) (S n ω)
    Tendsto (fun n ↦ ∫ ω, (ledoitWolfSampleMeanEig (S n ω) - ledoitWolfMu (Sig n)) ^ 2 ∂(P n))
        atTop (nhds 0) ∧
      Tendsto (fun n ↦ ∫ ω, (ledoitWolfSampleDSq (S n ω) -
          ledoitWolfDeltaSq (P n) (S n) (Sig n)) ^ 2 ∂(P n)) atTop (nhds 0) ∧
      Tendsto (fun n ↦ ∫ ω, (ledoitWolfSampleBBarSq (S n ω) (fun j ↦ X n j ω) -
          ledoitWolfBetaSq (P n) (S n) (Sig n)) ^ 2 ∂(P n)) atTop (nhds 0) ∧
      Tendsto (fun n ↦ ∫ ω, (ledoitWolfSampleBSq (S n ω) (fun j ↦ X n j ω) -
          ledoitWolfBetaSq (P n) (S n) (Sig n)) ^ 2 ∂(P n)) atTop (nhds 0) ∧
      Tendsto (fun n ↦ ∫ ω, (ledoitWolfSampleASq (S n ω) (fun j ↦ X n j ω) -
          ledoitWolfAlphaSq (Sig n)) ^ 2 ∂(P n)) atTop (nhds 0) ∧
      Tendsto (fun n ↦ ∫ ω, Matrix.scaledFrobeniusNormSq
          (ledoitWolfEstimate (S n ω) (fun j ↦ X n j ω) - SigStar n ω) ∂(P n))
        atTop (nhds 0) := by
  intro S SigStar
  have hC₈ : 0 ≤ C₈ :=
    (integral_nonneg fun _ ↦ by positivity).trans (hM8 0 (Classical.arbitrary (κ 0)))
  have hCSig : 0 ≤ CSig := (norm_nonneg (Sig 0)).trans (hSig 0)
  have hk_ge1 : ∀ n, (1 : ℝ) ≤ (Fintype.card (κ n) : ℝ) :=
    fun n ↦ by exact_mod_cast (Fintype.card_pos (α := κ n))
  have hk_pos : ∀ n, (0 : ℝ) < (Fintype.card (κ n) : ℝ) := fun n ↦ by linarith [hk_ge1 n]
  have hp_nn : ∀ n, (0 : ℝ) ≤ (Fintype.card (ι n) : ℝ) := fun _ ↦ Nat.cast_nonneg _
  have hratio_nn : ∀ n, 0 ≤ (Fintype.card (ι n) : ℝ) / (Fintype.card (κ n) : ℝ) :=
    fun n ↦ div_nonneg (hp_nn n) (hk_pos n).le
  have hratio_sq : ∀ n,
      (Fintype.card (ι n) : ℝ) ^ 2 / (Fintype.card (κ n) : ℝ) ^ 2 ≤ C ^ 2 := fun n ↦ by
    rw [← div_pow]; exact pow_le_pow_left₀ (hratio_nn n) (hratio n) 2
  have hβ_unif : ∀ n, ledoitWolfBetaBound (Fintype.card (ι n) : ℝ)
      (Fintype.card (κ n) : ℝ) C₈ CSig ≤ C * (2 * √C₈) + 2 * CSig ^ 2 := fun n ↦ by
    rw [ledoitWolfBetaBound_def]
    have h1 : ((Fintype.card (ι n) : ℝ) / (Fintype.card (κ n) : ℝ)) * (2 * √C₈) ≤
        C * (2 * √C₈) := mul_le_mul_of_nonneg_right (hratio n) (by positivity)
    have h2 : 2 * CSig ^ 2 / (Fintype.card (κ n) : ℝ) ≤ 2 * CSig ^ 2 :=
      div_le_self (by positivity) (hk_ge1 n)
    linarith
  set Kd : ℝ := 64 * CSig ^ 2 * √C₈ + 32 * (C ^ 2 * C₈ + CSig ^ 4) +
    32 * (Cp * C + 2 * CSig ^ 2 * √C₈ + CSig ^ 4) + 96 * (C₈ + CSig ^ 4)
  have hBd_le : ∀ n, ledoitWolfDSqMseBound (Fintype.card (ι n) : ℝ)
      (Fintype.card (κ n) : ℝ) C₈ CSig Cp ≤ Kd / (Fintype.card (κ n) : ℝ) := fun n ↦ by
    rw [ledoitWolfDSqMseBound_def]
    refine div_le_div_of_nonneg_right ?_ (hk_pos n).le
    have h1 : (Fintype.card (ι n) : ℝ) ^ 2 * C₈ / (Fintype.card (κ n) : ℝ) ^ 2 ≤ C ^ 2 * C₈ := by
      rw [mul_div_right_comm]
      exact mul_le_mul_of_nonneg_right (hratio_sq n) hC₈
    have h2 : Cp * ((Fintype.card (ι n) : ℝ) / (Fintype.card (κ n) : ℝ)) ≤ Cp * C :=
      mul_le_mul_of_nonneg_left (hratio n) hCp
    dsimp [Kd]; linarith
  set Kb : ℝ := 4 * 3 * (8 * (C ^ 2 * C₈ + CSig ^ 4) +
    2 * (4 * (Cp * C + 2 * CSig ^ 2 * √C₈ + CSig ^ 4))) +
    4 * (C * (2 * √C₈) + 2 * CSig ^ 2) ^ 2
  have hBb_le : ∀ n, ledoitWolfBBarSqMseBound (Fintype.card (ι n) : ℝ)
      (Fintype.card (κ n) : ℝ) C₈ CSig Cp ≤ Kb / (Fintype.card (κ n) : ℝ) := fun n ↦ by
    rw [ledoitWolfBBarSqMseBound_def]
    have hinv_le1 : (Fintype.card (κ n) : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (hk_ge1 n)
    have hinv_sq : ((Fintype.card (κ n) : ℝ)⁻¹) ^ 2 ≤ (Fintype.card (κ n) : ℝ)⁻¹ := by
      nlinarith [inv_nonneg.mpr (hk_pos n).le]
    have h1 : 1 + 2 * ((Fintype.card (κ n) : ℝ)⁻¹) ^ 2 ≤ 3 := by
      have : ((Fintype.card (κ n) : ℝ)⁻¹) ^ 2 ≤ 1 := by nlinarith [inv_nonneg.mpr (hk_pos n).le]
      linarith
    have h2 : 8 * ((Fintype.card (ι n) : ℝ) ^ 2 * C₈ + CSig ^ 4) / (Fintype.card (κ n) : ℝ) ^ 3 ≤
        8 * (C ^ 2 * C₈ + CSig ^ 4) / (Fintype.card (κ n) : ℝ) := by
      have hk2 : 1 ≤ (Fintype.card (κ n) : ℝ) ^ 2 := by nlinarith [hk_ge1 n]
      have hnum : (Fintype.card (ι n) : ℝ) ^ 2 * C₈ + CSig ^ 4 ≤
          (C ^ 2 * C₈ + CSig ^ 4) * (Fintype.card (κ n) : ℝ) ^ 2 := by
        have ha : (Fintype.card (ι n) : ℝ) ^ 2 * C₈ ≤
            C ^ 2 * C₈ * (Fintype.card (κ n) : ℝ) ^ 2 := by
          have := mul_le_mul_of_nonneg_right (hratio_sq n) hC₈
          rw [div_mul_eq_mul_div, div_le_iff₀ (sq_pos_of_pos (hk_pos n))] at this
          linarith
        have hb : CSig ^ 4 ≤ CSig ^ 4 * (Fintype.card (κ n) : ℝ) ^ 2 := by
          nlinarith [sq_nonneg (CSig ^ 2), hk2]
        linarith
      calc 8 * ((Fintype.card (ι n) : ℝ) ^ 2 * C₈ + CSig ^ 4) / (Fintype.card (κ n) : ℝ) ^ 3
          ≤ 8 * ((C ^ 2 * C₈ + CSig ^ 4) * (Fintype.card (κ n) : ℝ) ^ 2) /
              (Fintype.card (κ n) : ℝ) ^ 3 := by gcongr
        _ = 8 * (C ^ 2 * C₈ + CSig ^ 4) / (Fintype.card (κ n) : ℝ) := by
            field_simp [(hk_pos n).ne']
    have h3 : (2 * (4 * (Cp * (Fintype.card (ι n) : ℝ) + 2 * CSig ^ 2 * √C₈ + CSig ^ 4))) /
          (Fintype.card (κ n) : ℝ) ^ 2 ≤
        2 * (4 * (Cp * C + 2 * CSig ^ 2 * √C₈ + CSig ^ 4)) / (Fintype.card (κ n) : ℝ) := by
      have hnum : Cp * (Fintype.card (ι n) : ℝ) + 2 * CSig ^ 2 * √C₈ + CSig ^ 4 ≤
          (Cp * C + 2 * CSig ^ 2 * √C₈ + CSig ^ 4) * (Fintype.card (κ n) : ℝ) := by
        have ha : Cp * (Fintype.card (ι n) : ℝ) ≤ Cp * C * (Fintype.card (κ n) : ℝ) := by
          have := mul_le_mul_of_nonneg_left (hratio n) hCp
          rw [← mul_div_assoc, div_le_iff₀ (hk_pos n)] at this
          linarith
        have hb : 2 * CSig ^ 2 * √C₈ + CSig ^ 4 ≤
            (2 * CSig ^ 2 * √C₈ + CSig ^ 4) * (Fintype.card (κ n) : ℝ) := by
          have : 0 ≤ 2 * CSig ^ 2 * √C₈ + CSig ^ 4 := by positivity
          nlinarith [hk_ge1 n]
        linarith
      calc (2 * (4 * (Cp * (Fintype.card (ι n) : ℝ) + 2 * CSig ^ 2 * √C₈ + CSig ^ 4))) /
            (Fintype.card (κ n) : ℝ) ^ 2
          ≤ (2 * (4 * ((Cp * C + 2 * CSig ^ 2 * √C₈ + CSig ^ 4) * (Fintype.card (κ n) : ℝ)))) /
              (Fintype.card (κ n) : ℝ) ^ 2 := by gcongr
        _ = 2 * (4 * (Cp * C + 2 * CSig ^ 2 * √C₈ + CSig ^ 4)) / (Fintype.card (κ n) : ℝ) := by
            field_simp [(hk_pos n).ne']
    have h4 : 4 * ((Fintype.card (κ n) : ℝ)⁻¹) ^ 2 *
          ledoitWolfBetaBound (Fintype.card (ι n) : ℝ) (Fintype.card (κ n) : ℝ) C₈ CSig ^ 2 ≤
        4 * (C * (2 * √C₈) + 2 * CSig ^ 2) ^ 2 / (Fintype.card (κ n) : ℝ) := by
      have hβ_nn : 0 ≤ ledoitWolfBetaBound (Fintype.card (ι n) : ℝ)
          (Fintype.card (κ n) : ℝ) C₈ CSig :=
        (ledoitWolfBetaSq_nonneg (P n) (S n) (Sig n)).trans
          (ledoitWolf_sampleSecondMoment_betaSq_le (hX_meas n) (hX_indep n) (hX_mem n)
            (hX_cov n) (hM8 n) (hSig n))
      have hβ2 := pow_le_pow_left₀ hβ_nn (hβ_unif n) 2
      calc 4 * ((Fintype.card (κ n) : ℝ)⁻¹) ^ 2 *
            ledoitWolfBetaBound (Fintype.card (ι n) : ℝ) (Fintype.card (κ n) : ℝ) C₈ CSig ^ 2
          ≤ 4 * (Fintype.card (κ n) : ℝ)⁻¹ * (C * (2 * √C₈) + 2 * CSig ^ 2) ^ 2 :=
            mul_le_mul (mul_le_mul_of_nonneg_left hinv_sq (by norm_num)) hβ2
              (sq_nonneg _) (by positivity)
        _ = 4 * (C * (2 * √C₈) + 2 * CSig ^ 2) ^ 2 / (Fintype.card (κ n) : ℝ) := by
            rw [div_eq_mul_inv]; ring
    have hprod : 4 * (1 + 2 * ((Fintype.card (κ n) : ℝ)⁻¹) ^ 2) *
          (8 * ((Fintype.card (ι n) : ℝ) ^ 2 * C₈ + CSig ^ 4) / (Fintype.card (κ n) : ℝ) ^ 3 +
            (2 * (4 * (Cp * (Fintype.card (ι n) : ℝ) + 2 * CSig ^ 2 * √C₈ + CSig ^ 4))) /
              (Fintype.card (κ n) : ℝ) ^ 2) ≤
        4 * 3 * (8 * (C ^ 2 * C₈ + CSig ^ 4) / (Fintype.card (κ n) : ℝ) +
          2 * (4 * (Cp * C + 2 * CSig ^ 2 * √C₈ + CSig ^ 4)) / (Fintype.card (κ n) : ℝ)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left h1 (by norm_num)) (add_le_add h2 h3)
        (by positivity) (by norm_num)
    have hkb_eq : Kb / (Fintype.card (κ n) : ℝ) =
        4 * 3 * (8 * (C ^ 2 * C₈ + CSig ^ 4) / (Fintype.card (κ n) : ℝ) +
          2 * (4 * (Cp * C + 2 * CSig ^ 2 * √C₈ + CSig ^ 4)) / (Fintype.card (κ n) : ℝ)) +
          4 * (C * (2 * √C₈) + 2 * CSig ^ 2) ^ 2 / (Fintype.card (κ n) : ℝ) := by
      dsimp only [Kb]; ring
    rw [hkb_eq]; linarith
  have hm_lim : Tendsto (fun n ↦ ∫ ω, (ledoitWolfSampleMeanEig (S n ω) -
      ledoitWolfMu (Sig n)) ^ 2 ∂(P n)) atTop (nhds 0) :=
    tendsto_zero_of_bound_div √C₈ hn_top
      (fun n ↦ integral_nonneg fun _ ↦ sq_nonneg _)
      (fun n ↦ ledoitWolf_meanEig_mse_le (hX_meas n) (hX_indep n) (hX_mem n) (hX_cov n) (hM8 n))
  have hd_lim : Tendsto (fun n ↦ ∫ ω, (ledoitWolfSampleDSq (S n ω) -
      ledoitWolfDeltaSq (P n) (S n) (Sig n)) ^ 2 ∂(P n)) atTop (nhds 0) :=
    tendsto_zero_of_bound_div Kd hn_top
      (fun n ↦ integral_nonneg fun _ ↦ sq_nonneg _)
      (fun n ↦ (ledoitWolf_dSq_mse_le (hX_meas n) (hX_indep n) (hX_mem n) (hX_cov n)
        (hM8 n) (hSig n) hCp (hPair n)).trans (hBd_le n))
  have hbBar_lim : Tendsto (fun n ↦ ∫ ω, (ledoitWolfSampleBBarSq (S n ω) (fun j ↦ X n j ω) -
      ledoitWolfBetaSq (P n) (S n) (Sig n)) ^ 2 ∂(P n)) atTop (nhds 0) :=
    tendsto_zero_of_bound_div Kb hn_top
      (fun n ↦ integral_nonneg fun _ ↦ sq_nonneg _)
      (fun n ↦ (ledoitWolf_bBarSq_mse_le (hX_meas n) (hX_indep n) (hX_mem n) (hX_cov n)
        (hM8 n) (hSig n) hCp (hPair n)).trans (hBb_le n))
  have hb_lim : Tendsto (fun n ↦ ∫ ω, (ledoitWolfSampleBSq (S n ω) (fun j ↦ X n j ω) -
      ledoitWolfBetaSq (P n) (S n) (Sig n)) ^ 2 ∂(P n)) atTop (nhds 0) :=
    tendsto_zero_of_bound_div (Kb + Kd) hn_top
      (fun n ↦ integral_nonneg fun _ ↦ sq_nonneg _)
      (fun n ↦ (ledoitWolf_bSq_mse_le (hX_meas n) (hX_indep n) (hX_mem n) (hX_cov n)
        (hM8 n) (hSig n) hCp (hPair n)).trans (by
          rw [add_div]; exact add_le_add (hBb_le n) (hBd_le n)))
  have ha_lim : Tendsto (fun n ↦ ∫ ω, (ledoitWolfSampleASq (S n ω) (fun j ↦ X n j ω) -
      ledoitWolfAlphaSq (Sig n)) ^ 2 ∂(P n)) atTop (nhds 0) :=
    tendsto_zero_of_bound_div (2 * (Kd + (Kb + Kd))) hn_top
      (fun n ↦ integral_nonneg fun _ ↦ sq_nonneg _)
      (fun n ↦ (ledoitWolf_aSq_mse_le (hX_meas n) (hX_indep n) (hX_mem n) (hX_cov n)
        (hM8 n) (hSig n) hCp (hPair n)).trans (by
          have h1 := hBd_le n; have h2 := hBb_le n
          have heq : 2 * (Kd + (Kb + Kd)) / (Fintype.card (κ n) : ℝ) =
              2 * (Kd / (Fintype.card (κ n) : ℝ) +
                (Kb / (Fintype.card (κ n) : ℝ) + Kd / (Fintype.card (κ n) : ℝ))) := by ring
          rw [heq]; linarith))
  have hEst_lim : Tendsto (fun n ↦ ∫ ω, Matrix.scaledFrobeniusNormSq
      (ledoitWolfEstimate (S n ω) (fun j ↦ X n j ω) - SigStar n ω) ∂(P n)) atTop (nhds 0) := by
    have hg1 : Tendsto (fun n ↦ √C₈ / (Fintype.card (κ n) : ℝ)) atTop (nhds 0) :=
      tendsto_zero_of_bound_div √C₈ hn_top
        (fun _ ↦ by positivity) (fun _ ↦ le_rfl)
    have hBd_lim : Tendsto (fun n ↦ ledoitWolfDSqMseBound (Fintype.card (ι n) : ℝ)
        (Fintype.card (κ n) : ℝ) C₈ CSig Cp) atTop (nhds 0) :=
      tendsto_zero_of_bound_div Kd hn_top
        (fun n ↦ (integral_nonneg fun _ ↦ sq_nonneg _).trans
          (ledoitWolf_dSq_mse_le (hX_meas n) (hX_indep n) (hX_mem n) (hX_cov n)
            (hM8 n) (hSig n) hCp (hPair n))) hBd_le
    have hBb_lim : Tendsto (fun n ↦ ledoitWolfBBarSqMseBound (Fintype.card (ι n) : ℝ)
        (Fintype.card (κ n) : ℝ) C₈ CSig Cp) atTop (nhds 0) :=
      tendsto_zero_of_bound_div Kb hn_top
        (fun n ↦ (integral_nonneg fun _ ↦ sq_nonneg _).trans
          (ledoitWolf_bBarSq_mse_le (hX_meas n) (hX_indep n) (hX_mem n) (hX_cov n)
            (hM8 n) (hSig n) hCp (hPair n))) hBb_le
    have hBa_lim : Tendsto (fun n ↦ 2 * (ledoitWolfDSqMseBound (Fintype.card (ι n) : ℝ)
        (Fintype.card (κ n) : ℝ) C₈ CSig Cp +
        (ledoitWolfBBarSqMseBound (Fintype.card (ι n) : ℝ)
          (Fintype.card (κ n) : ℝ) C₈ CSig Cp +
          ledoitWolfDSqMseBound (Fintype.card (ι n) : ℝ)
            (Fintype.card (κ n) : ℝ) C₈ CSig Cp))) atTop (nhds 0) := by
      simpa only [add_zero, mul_zero] using (hBd_lim.add (hBb_lim.add hBd_lim)).const_mul 2
    have hg2 : Tendsto (fun n ↦
        √(2 * (ledoitWolfDSqMseBound (Fintype.card (ι n) : ℝ)
            (Fintype.card (κ n) : ℝ) C₈ CSig Cp +
          (ledoitWolfBBarSqMseBound (Fintype.card (ι n) : ℝ)
              (Fintype.card (κ n) : ℝ) C₈ CSig Cp +
            ledoitWolfDSqMseBound (Fintype.card (ι n) : ℝ)
              (Fintype.card (κ n) : ℝ) C₈ CSig Cp))) +
          √(ledoitWolfDSqMseBound (Fintype.card (ι n) : ℝ)
            (Fintype.card (κ n) : ℝ) C₈ CSig Cp)) atTop (nhds 0) := by
      simpa only [Real.sqrt_zero, add_zero, Function.comp_def] using
        (Real.continuous_sqrt.tendsto 0 |>.comp hBa_lim).add
          (Real.continuous_sqrt.tendsto 0 |>.comp hBd_lim)
    exact squeeze_zero
      (fun _ ↦ integral_nonneg fun _ ↦ Matrix.scaledFrobeniusNormSq_nonneg _)
      (fun n ↦ ledoitWolf_estimate_sub_oracle_mse_le (hX_meas n) (hX_indep n) (hX_mem n)
        (hX_cov n) (hM8 n) (hSig n) hCp (hPair n))
      (by simpa only [add_zero] using hg1.add hg2)
  exact ⟨hm_lim, hd_lim, hbBar_lim, hb_lim, ha_lim, hEst_lim⟩

/-- **Asymptotic oracle quadratic-risk equivalence (Ledoit and Wolf 2004)**:
under the proportional asymptotic regime `p_n / k_n ≤ C`, the expected scaled Frobenius loss of
the Ledoit–Wolf estimator `S_n^*` converges to that of the population linear shrinkage oracle
`Σ_n^*`. -/
public theorem ledoitWolf_l2_consistency_risk
    {κ ι Ω : ℕ → Type*}
    [∀ n, Fintype (κ n)] [∀ n, Nonempty (κ n)]
    [∀ n, Fintype (ι n)] [∀ n, DecidableEq (ι n)] [∀ n, Nonempty (ι n)]
    [∀ n, MeasurableSpace (Ω n)]
    (P : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (P n)]
    (X : ∀ n, κ n → Ω n → EuclideanSpace ℝ (ι n))
    (Sig : ∀ n, Matrix (ι n) (ι n) ℝ)
    (hX_meas : ∀ n j, Measurable (X n j))
    (hX_indep : ∀ n, iIndepFun (X n) (P n))
    (hX_mem : ∀ n j, MemLp (fun ω ↦ ‖X n j ω‖ ^ 2) 4 (P n))
    (hX_cov : ∀ n j (i₁ i₂ : ι n), ∫ ω, X n j ω i₁ * X n j ω i₂ ∂(P n) = Sig n i₁ i₂)
    {C C₈ CSig Cp : ℝ} (hCp : 0 ≤ Cp)
    (hratio : ∀ n, (Fintype.card (ι n) : ℝ) / (Fintype.card (κ n) : ℝ) ≤ C)
    (hM8 : ∀ n j, ∫ ω, (‖X n j ω‖ ^ 2 / (Fintype.card (ι n) : ℝ)) ^ 4 ∂(P n) ≤ C₈)
    (hSig : ∀ n, ‖Sig n‖ ≤ CSig)
    (hPair : ∀ n (a b : κ n), a ≠ b →
      ∫ ω, (⟪X n a ω, X n b ω⟫_ℝ ^ 2 / (Fintype.card (ι n) : ℝ)) ^ 2 ∂(P n) ≤
        Cp * (Fintype.card (ι n) : ℝ))
    (hn_top : Tendsto (fun n ↦ (Fintype.card (κ n) : ℝ)) atTop atTop) :
    let S : ∀ n, Ω n → Matrix (ι n) (ι n) ℝ :=
      fun n ω ↦ TauCeti.sampleSecondMoment fun j i ↦ (X n j ω) i
    let SigStar : ∀ n, Ω n → Matrix (ι n) (ι n) ℝ := fun n ω ↦
      if ledoitWolfDeltaSq (P n) (S n) (Sig n) = 0 then ledoitWolfMu (Sig n) • 1
      else ledoitWolfOracle
        ((ledoitWolfBetaSq (P n) (S n) (Sig n) / ledoitWolfDeltaSq (P n) (S n) (Sig n)) *
          ledoitWolfMu (Sig n))
        (ledoitWolfAlphaSq (Sig n) / ledoitWolfDeltaSq (P n) (S n) (Sig n)) (S n ω)
    Tendsto (fun n ↦
      |∫ ω, Matrix.scaledFrobeniusNormSq
          (ledoitWolfEstimate (S n ω) (fun j ↦ X n j ω) - Sig n) ∂(P n) -
        ∫ ω, Matrix.scaledFrobeniusNormSq (SigStar n ω - Sig n) ∂(P n)|)
      atTop (nhds 0) := by
  intro S SigStar
  have hC : 0 ≤ C :=
    (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)).trans (hratio 0)
  have hC₈ : 0 ≤ C₈ :=
    (integral_nonneg fun _ ↦ by positivity).trans (hM8 0 (Classical.arbitrary (κ 0)))
  have hCSig : 0 ≤ CSig := (norm_nonneg (Sig 0)).trans (hSig 0)
  have hk_ge1 : ∀ n, (1 : ℝ) ≤ (Fintype.card (κ n) : ℝ) :=
    fun n ↦ by exact_mod_cast (Fintype.card_pos (α := κ n))
  set Bβ : ℝ := C * (2 * √C₈) + 2 * CSig ^ 2
  have hBβ_nn : 0 ≤ Bβ := by positivity
  have horacle_risk : ∀ n,
      ∫ ω, Matrix.scaledFrobeniusNormSq (SigStar n ω - Sig n) ∂(P n) ≤ Bβ := fun n ↦ by
    have hS_mem4 := memLp_sampleSecondMoment_apply (hX_meas n) (hX_mem n)
    have hS_mem2 := fun i₁ i₂ ↦ (hS_mem4 i₁ i₂).mono_exponent (by norm_num : (2 : ℝ≥0∞) ≤ 4)
    have hS_mean := integral_sampleSecondMoment_apply (hX_meas n) (hX_mem n) (hX_cov n)
    have hδ_sum := ledoitWolfDeltaSq_eq_alphaSq_add_betaSq hS_mem2 hS_mean
    have hβ_le := ledoitWolf_sampleSecondMoment_betaSq_le (hX_meas n) (hX_indep n) (hX_mem n)
      (hX_cov n) (hM8 n) (hSig n)
    have hβ_unif : ledoitWolfBetaBound (Fintype.card (ι n) : ℝ)
        (Fintype.card (κ n) : ℝ) C₈ CSig ≤ Bβ := by
      rw [ledoitWolfBetaBound_def]
      have h1 : ((Fintype.card (ι n) : ℝ) / (Fintype.card (κ n) : ℝ)) * (2 * √C₈) ≤
          C * (2 * √C₈) := mul_le_mul_of_nonneg_right (hratio n) (by positivity)
      have h2 : 2 * CSig ^ 2 / (Fintype.card (κ n) : ℝ) ≤ 2 * CSig ^ 2 :=
        div_le_self (by positivity) (hk_ge1 n)
      dsimp [Bβ]; linarith
    by_cases hδ0 : ledoitWolfDeltaSq (P n) (S n) (Sig n) = 0
    · have hα0 : ledoitWolfAlphaSq (Sig n) = 0 := by
        linarith [ledoitWolfAlphaSq_nonneg (Sig n), ledoitWolfBetaSq_nonneg (P n) (S n) (Sig n)]
      have heq : (fun ω ↦ Matrix.scaledFrobeniusNormSq (SigStar n ω - Sig n)) =
          fun _ ↦ ledoitWolfAlphaSq (Sig n) := by
        ext ω
        simp only [SigStar, hδ0, ↓reduceIte, ledoitWolfAlphaSq_def]
        rw [← Matrix.scaledFrobeniusNormSq_neg, neg_sub]
      rw [heq, integral_const, probReal_univ, one_smul, hα0]
      exact hBβ_nn
    · simp only [SigStar, hδ0, ↓reduceIte]
      rw [integral_scaledFrobeniusNormSq_ledoitWolfOracle_sub hS_mem2 hS_mean]
      set α := ledoitWolfAlphaSq (Sig n)
      set β := ledoitWolfBetaSq (P n) (S n) (Sig n)
      set δ := ledoitWolfDeltaSq (P n) (S n) (Sig n)
      have hδ_pos : 0 < δ :=
        lt_of_le_of_ne (ledoitWolfDeltaSq_nonneg (P n) (S n) (Sig n)) (Ne.symm hδ0)
      have hα_nn : 0 ≤ α := ledoitWolfAlphaSq_nonneg (Sig n)
      have hβ_nn : 0 ≤ β := ledoitWolfBetaSq_nonneg (P n) (S n) (Sig n)
      have hval : (β / δ * ledoitWolfMu (Sig n) + (α / δ - 1) * ledoitWolfMu (Sig n)) ^ 2 +
          (α / δ - 1) ^ 2 * α + (α / δ) ^ 2 * β = (α / δ) * β := by
        have hβ_eq : β = δ - α := by linarith
        field_simp [hδ0]; rw [hβ_eq]; ring
      rw [hval]
      have hαδ_le1 : α / δ ≤ 1 := (div_le_one hδ_pos).mpr (by linarith)
      calc (α / δ) * β ≤ 1 * β := mul_le_mul_of_nonneg_right hαδ_le1 hβ_nn
        _ = β := one_mul _
        _ ≤ Bβ := hβ_le.trans hβ_unif
  have hEst_lim : Tendsto (fun n ↦ ∫ ω, Matrix.scaledFrobeniusNormSq
      (ledoitWolfEstimate (S n ω) (fun j ↦ X n j ω) - SigStar n ω) ∂(P n)) atTop (nhds 0) :=
    (ledoitWolf_l2_consistency P X Sig hX_meas hX_indep hX_mem hX_cov
      hCp hratio hM8 hSig hPair hn_top).2.2.2.2.2
  have hdiff_le : ∀ n,
      |∫ ω, Matrix.scaledFrobeniusNormSq
          (ledoitWolfEstimate (S n ω) (fun j ↦ X n j ω) - Sig n) ∂(P n) -
        ∫ ω, Matrix.scaledFrobeniusNormSq (SigStar n ω - Sig n) ∂(P n)| ≤
        (∫ ω, Matrix.scaledFrobeniusNormSq
            (ledoitWolfEstimate (S n ω) (fun j ↦ X n j ω) - SigStar n ω) ∂(P n)) +
          2 * √(∫ ω, Matrix.scaledFrobeniusNormSq
            (ledoitWolfEstimate (S n ω) (fun j ↦ X n j ω) - SigStar n ω) ∂(P n)) * √Bβ := by
    intro n
    let E : Ω n → Matrix (ι n) (ι n) ℝ :=
      fun ω ↦ ledoitWolfEstimate (S n ω) (fun j ↦ X n j ω) - SigStar n ω
    let V : Ω n → Matrix (ι n) (ι n) ℝ := fun ω ↦ SigStar n ω - Sig n
    have hS_mem4 := memLp_sampleSecondMoment_apply (hX_meas n) (hX_mem n)
    have hS_mem2 := fun i₁ i₂ ↦ (hS_mem4 i₁ i₂).mono_exponent (by norm_num : (2 : ℝ≥0∞) ≤ 4)
    have hS_star_mem := memLp_ledoitWolfEstimate_apply (hX_meas n) (hX_mem n) hS_mem4
    have hSigStar_mem : ∀ i₁ i₂, MemLp (fun ω ↦ SigStar n ω i₁ i₂) 2 (P n) := fun i₁ i₂ ↦ by
      by_cases hδ0 : ledoitWolfDeltaSq (P n) (S n) (Sig n) = 0
      · simp only [SigStar, hδ0, ↓reduceIte]; exact memLp_const _
      · simp only [SigStar, hδ0, ↓reduceIte, ledoitWolfOracle_apply]
        exact (memLp_const _).add ((hS_mem2 i₁ i₂).const_mul _)
    have hE_int : Integrable (fun ω ↦ Matrix.scaledFrobeniusNormSq (E ω)) (P n) := by
      have heq : (fun ω ↦ Matrix.scaledFrobeniusNormSq (E ω)) =
          fun ω ↦ (∑ i₁ : ι n, ∑ i₂ : ι n, (E ω i₁ i₂) ^ 2) / (Fintype.card (ι n) : ℝ) := by
        ext ω; rw [Matrix.scaledFrobeniusNormSq_eq_sum_sq]
      rw [heq]
      exact (integrable_finsetSum Finset.univ fun i₁ _ ↦
        integrable_finsetSum Finset.univ fun i₂ _ ↦
          ((hS_star_mem i₁ i₂).sub (hSigStar_mem i₁ i₂)).integrable_sq).div_const _
    have hV_int : Integrable (fun ω ↦ Matrix.scaledFrobeniusNormSq (V ω)) (P n) := by
      have heq : (fun ω ↦ Matrix.scaledFrobeniusNormSq (V ω)) =
          fun ω ↦ (∑ i₁ : ι n, ∑ i₂ : ι n, (V ω i₁ i₂) ^ 2) / (Fintype.card (ι n) : ℝ) := by
        ext ω; rw [Matrix.scaledFrobeniusNormSq_eq_sum_sq]
      rw [heq]
      exact (integrable_finsetSum Finset.univ fun i₁ _ ↦
        integrable_finsetSum Finset.univ fun i₂ _ ↦
          ((hSigStar_mem i₁ i₂).sub (memLp_const _)).integrable_sq).div_const _
    have hEV_int : Integrable (fun ω ↦ Matrix.scaledFrobeniusNormSq (E ω + V ω)) (P n) := by
      have heq : (fun ω ↦ Matrix.scaledFrobeniusNormSq (E ω + V ω)) =
          fun ω ↦ (∑ i₁ : ι n, ∑ i₂ : ι n, (E ω i₁ i₂ + V ω i₁ i₂) ^ 2) /
            (Fintype.card (ι n) : ℝ) := by
        ext ω; rw [Matrix.scaledFrobeniusNormSq_eq_sum_sq]; rfl
      rw [heq]
      exact (integrable_finsetSum Finset.univ fun i₁ _ ↦
        integrable_finsetSum Finset.univ fun i₂ _ ↦
          (((hS_star_mem i₁ i₂).sub (hSigStar_mem i₁ i₂)).add
            ((hSigStar_mem i₁ i₂).sub (memLp_const _))).integrable_sq).div_const _
    have hEV_eq : ∀ ω, ledoitWolfEstimate (S n ω) (fun j ↦ X n j ω) - Sig n = E ω + V ω :=
      fun ω ↦ by dsimp only [E, V]; abel
    have hcross_int : Integrable (fun ω ↦ 2 * Matrix.scaledFrobeniusInner (E ω) (V ω)) (P n) := by
      have heq : (fun ω ↦ 2 * Matrix.scaledFrobeniusInner (E ω) (V ω)) =
          fun ω ↦ Matrix.scaledFrobeniusNormSq (E ω + V ω) -
            (Matrix.scaledFrobeniusNormSq (E ω) + Matrix.scaledFrobeniusNormSq (V ω)) := by
        ext ω; rw [Matrix.scaledFrobeniusNormSq_add]; ring
      rw [heq]; exact hEV_int.sub (hE_int.add hV_int)
    have hsub_eq :
        (∫ ω, Matrix.scaledFrobeniusNormSq (E ω + V ω) ∂(P n)) -
          (∫ ω, Matrix.scaledFrobeniusNormSq (V ω) ∂(P n)) =
        (∫ ω, Matrix.scaledFrobeniusNormSq (E ω) ∂(P n)) +
          (∫ ω, 2 * Matrix.scaledFrobeniusInner (E ω) (V ω) ∂(P n)) := by
      have hid : (fun ω ↦ Matrix.scaledFrobeniusNormSq (E ω + V ω)) =
          fun ω ↦ (Matrix.scaledFrobeniusNormSq (E ω) +
            2 * Matrix.scaledFrobeniusInner (E ω) (V ω)) +
            Matrix.scaledFrobeniusNormSq (V ω) := by
        ext ω; rw [Matrix.scaledFrobeniusNormSq_add]
      have ha1 := integral_add (hE_int.add hcross_int) hV_int
      have ha2 := integral_add hE_int hcross_int
      dsimp only [Pi.add_apply] at ha1 ha2
      rw [hid, ha1, ha2]
      ring
    have hsqrtE : MemLp (fun ω ↦ √(Matrix.scaledFrobeniusNormSq (E ω))) 2 (P n) :=
      (memLp_two_iff_integrable_sq
        (Real.continuous_sqrt.comp_aestronglyMeasurable hE_int.aestronglyMeasurable)).mpr
        (by simpa only [Real.sq_sqrt (Matrix.scaledFrobeniusNormSq_nonneg _)] using hE_int)
    have hsqrtV : MemLp (fun ω ↦ √(Matrix.scaledFrobeniusNormSq (V ω))) 2 (P n) :=
      (memLp_two_iff_integrable_sq
        (Real.continuous_sqrt.comp_aestronglyMeasurable hV_int.aestronglyMeasurable)).mpr
        (by simpa only [Real.sq_sqrt (Matrix.scaledFrobeniusNormSq_nonneg _)] using hV_int)
    have hcs_pt : ∀ ω, |2 * Matrix.scaledFrobeniusInner (E ω) (V ω)| ≤
        2 * (√(Matrix.scaledFrobeniusNormSq (E ω)) * √(Matrix.scaledFrobeniusNormSq (V ω))) :=
      fun ω ↦ by
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        have hcs := Matrix.scaledFrobeniusInner_sq_le (E ω) (V ω)
        rw [← Real.sqrt_mul (Matrix.scaledFrobeniusNormSq_nonneg (E ω)),
          ← Real.sqrt_sq (abs_nonneg (Matrix.scaledFrobeniusInner (E ω) (V ω))), sq_abs]
        exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hcs) (by norm_num)
    have hcs_int := integral_sqrt_mul_sqrt_le
      (fun ω ↦ Matrix.scaledFrobeniusNormSq_nonneg (E ω))
      (fun ω ↦ Matrix.scaledFrobeniusNormSq_nonneg (V ω)) hE_int hV_int
    have habs_cross : |∫ ω, 2 * Matrix.scaledFrobeniusInner (E ω) (V ω) ∂(P n)| ≤
        2 * √(∫ ω, Matrix.scaledFrobeniusNormSq (E ω) ∂(P n)) * √Bβ := by
      calc |∫ ω, 2 * Matrix.scaledFrobeniusInner (E ω) (V ω) ∂(P n)|
          ≤ ∫ ω, |2 * Matrix.scaledFrobeniusInner (E ω) (V ω)| ∂(P n) :=
            abs_integral_le_integral_abs
        _ ≤ ∫ ω, 2 * (√(Matrix.scaledFrobeniusNormSq (E ω)) *
              √(Matrix.scaledFrobeniusNormSq (V ω))) ∂(P n) :=
            integral_mono hcross_int.abs ((hsqrtE.integrable_mul hsqrtV).const_mul 2) hcs_pt
        _ = 2 * ∫ ω, √(Matrix.scaledFrobeniusNormSq (E ω)) *
              √(Matrix.scaledFrobeniusNormSq (V ω)) ∂(P n) := integral_const_mul _ _
        _ ≤ 2 * (√(∫ ω, Matrix.scaledFrobeniusNormSq (E ω) ∂(P n)) *
              √(∫ ω, Matrix.scaledFrobeniusNormSq (V ω) ∂(P n))) :=
            mul_le_mul_of_nonneg_left hcs_int (by norm_num)
        _ ≤ 2 * (√(∫ ω, Matrix.scaledFrobeniusNormSq (E ω) ∂(P n)) * √Bβ) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (horacle_risk n)) (Real.sqrt_nonneg _))
              (by norm_num)
        _ = 2 * √(∫ ω, Matrix.scaledFrobeniusNormSq (E ω) ∂(P n)) * √Bβ := by ring
    have hE_nonneg : 0 ≤ ∫ ω, Matrix.scaledFrobeniusNormSq (E ω) ∂(P n) :=
      integral_nonneg fun _ ↦ Matrix.scaledFrobeniusNormSq_nonneg _
    have hEV_int_eq : (∫ ω, Matrix.scaledFrobeniusNormSq
        (ledoitWolfEstimate (S n ω) (fun j ↦ X n j ω) - Sig n) ∂(P n)) =
        ∫ ω, Matrix.scaledFrobeniusNormSq (E ω + V ω) ∂(P n) :=
      integral_congr_ae (ae_of_all _ fun ω ↦ congrArg Matrix.scaledFrobeniusNormSq (hEV_eq ω))
    rw [hEV_int_eq]
    change |(∫ ω, Matrix.scaledFrobeniusNormSq (E ω + V ω) ∂(P n)) -
        (∫ ω, Matrix.scaledFrobeniusNormSq (V ω) ∂(P n))| ≤
      (∫ ω, Matrix.scaledFrobeniusNormSq (E ω) ∂(P n)) +
        2 * √(∫ ω, Matrix.scaledFrobeniusNormSq (E ω) ∂(P n)) * √Bβ
    rw [hsub_eq]
    calc |(∫ ω, Matrix.scaledFrobeniusNormSq (E ω) ∂(P n)) +
            (∫ ω, 2 * Matrix.scaledFrobeniusInner (E ω) (V ω) ∂(P n))|
        ≤ |∫ ω, Matrix.scaledFrobeniusNormSq (E ω) ∂(P n)| +
            |∫ ω, 2 * Matrix.scaledFrobeniusInner (E ω) (V ω) ∂(P n)| := abs_add_le _ _
      _ ≤ (∫ ω, Matrix.scaledFrobeniusNormSq (E ω) ∂(P n)) +
            2 * √(∫ ω, Matrix.scaledFrobeniusNormSq (E ω) ∂(P n)) * √Bβ := by
          rw [abs_of_nonneg hE_nonneg]; linarith
  have hRHS_lim : Tendsto (fun n ↦
      (∫ ω, Matrix.scaledFrobeniusNormSq
          (ledoitWolfEstimate (S n ω) (fun j ↦ X n j ω) - SigStar n ω) ∂(P n)) +
        2 * √(∫ ω, Matrix.scaledFrobeniusNormSq
          (ledoitWolfEstimate (S n ω) (fun j ↦ X n j ω) - SigStar n ω) ∂(P n)) * √Bβ)
      atTop (nhds 0) := by
    have hsqrt_lim : Tendsto (fun n ↦ √(∫ ω, Matrix.scaledFrobeniusNormSq
        (ledoitWolfEstimate (S n ω) (fun j ↦ X n j ω) - SigStar n ω) ∂(P n))) atTop (nhds 0) := by
      simpa only [Real.sqrt_zero, Function.comp_def] using
        (Real.continuous_sqrt.tendsto 0).comp hEst_lim
    simpa only [mul_zero, zero_mul, add_zero] using
      hEst_lim.add ((hsqrt_lim.const_mul 2).mul_const √Bβ)
  exact squeeze_zero (fun _ ↦ abs_nonneg _) hdiff_le hRHS_lim

end AsymptoticConsistency

end ProbabilityTheory

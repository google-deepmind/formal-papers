module

public import PaperLib.Statistics.Nonparametric.SelfConsistentDensity
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.InfinitePi

import PaperLib.Probability.Concentration.BoundedDifferences
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Probability.Independence.Integration

/-!
# Strong Consistency of the Self-Consistent Fourier Density Estimator

This module proves pointwise (Lebesgue-a.e. and at continuity points) and uniform almost sure
consistency for the self-consistent density estimator (`ProbabilityTheory.sceDensity`) under
i.i.d. sampling, combining McDiarmid's bounded-differences inequality, the variance bound for the
empirical characteristic function, and the Borel–Cantelli lemma, together with an explicit
application to i.i.d. standard Gaussian samples.

## Main results

* `ProbabilityTheory.tendsto_sceDensity_ae`: almost sure `volume`-a.e. convergence of
  `sceDensity (sceAcceptableSet (T n) ...) n z` to `f z` for general densities with integrable
  characteristic function.
* `ProbabilityTheory.tendsto_sceDensity_ae_of_continuousAt`: almost sure pointwise
  convergence at every continuity point `z` of `f`.
* `ProbabilityTheory.tendsto_iSup_abs_sceDensity_sub_ae`: uniform almost sure convergence
  `⨆ z : ℝ, |sceDensity ... z - f z| → 0` when `f` is continuous on `ℝ`.
* `ProbabilityTheory.exists_iid_gaussianReal_sce_uniform_consistency`: uniform almost sure
  consistency for i.i.d. standard Gaussian samples on
  `Measure.infinitePi (fun _ ↦ gaussianReal 0 1)` with cutoff `T n = n ^ (1 / 4 : ℝ)`.

## References

* Alberto Bernacchia and Simone Pigolotti, *Self-Consistent Method for Density Estimation*,
  Journal of the Royal Statistical Society: Series B **73** (2011), no. 3, 407–422,
  doi:10.1111/j.1467-9868.2011.00772.x.
* Luc Devroye and Gábor Lugosi, *Combinatorial Methods in Density Estimation*, Springer Series
  in Statistics, Springer-Verlag, New York, 2001, doi:10.1007/978-1-4613-0125-7.
* Stéphane Boucheron, Gábor Lugosi, and Pascal Massart, *Concentration Inequalities: A
  Nonasymptotic Theory of Independence*, Oxford University Press, 2013,
  doi:10.1093/acprof:oso/9780199535255.001.0001.
* Bernard W. Silverman, *Density Estimation for Statistics and Data Analysis*, Routledge /
  Chapman & Hall, 2018, doi:10.1201/9781315140919.
* Soumik Purkayastha, Peter X. -K. Song, *Quantification and cross-fitting inference of
  asymmetric relations under generative exposure mapping models*, arXiv:2311.04696 (2023)
  (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped Topology ENNReal NNReal

namespace ProbabilityTheory

/-! ### 1. McDiarmid concentration for truncated empirical characteristic L¹ error -/

section Concentration

private noncomputable def ecfL1Icc (T : ℝ) (φ : ℝ → ℂ) (n : ℕ) (y : Fin n → ℝ) : ℝ :=
  ∫ t in Icc (-T) T, ‖(n : ℂ)⁻¹ * ∑ k : Fin n, Complex.exp (Complex.I * t * y k) - φ t‖ ∂volume

private lemma ecfL1Icc_comp_eq (T : ℝ) (φ : ℝ → ℂ) (n : ℕ) (x : ℕ → ℝ) :
    ecfL1Icc T φ n (fun k : Fin n ↦ x k.val) =
      ∫ t in Icc (-T) T, ‖empiricalCharFun x n t - φ t‖ ∂volume := by
  dsimp only [ecfL1Icc]
  congr 1; funext t; congr 1; congr 1
  rw [Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ Complex.exp (Complex.I * t * x k)) n,
    ← empiricalCharFun_def]

private lemma norm_exp_I_mul_ofReal (t x : ℝ) :
    ‖Complex.exp (Complex.I * (t : ℂ) * (x : ℂ))‖ = 1 := by
  rw [show Complex.I * (t : ℂ) * (x : ℂ) = (((t * x : ℝ) : ℂ) * Complex.I) by
      push_cast; ring,
    Complex.norm_exp_ofReal_mul_I]

private lemma norm_finMean_exp_sub_le (φ : ℝ → ℂ) (n : ℕ) (y : Fin n → ℝ) (t : ℝ) :
    ‖(n : ℂ)⁻¹ * ∑ k : Fin n, Complex.exp (Complex.I * (t : ℂ) * (y k : ℂ)) - φ t‖ ≤
      1 + ‖φ t‖ := by
  refine (norm_sub_le _ _).trans (add_le_add ?_ le_rfl)
  by_cases hn : n = 0
  · simp [hn]
  · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    rw [norm_mul, norm_inv, Complex.norm_natCast]
    have hsum : ‖∑ k : Fin n, Complex.exp (Complex.I * (t : ℂ) * (y k : ℂ))‖ ≤ (n : ℝ) := by
      refine (norm_sum_le _ _).trans_eq ?_
      simp_rw [norm_exp_I_mul_ofReal, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one]
    exact (mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hn_pos.le)).trans_eq
      (inv_mul_cancel₀ hn_pos.ne')

private lemma integrableOn_ecfL1Icc_integrand (T : ℝ) {φ : ℝ → ℂ}
    (hφ_int : IntegrableOn φ (Icc (-T) T) volume) (n : ℕ) (y : Fin n → ℝ) :
    IntegrableOn
      (fun t : ℝ ↦ ‖(n : ℂ)⁻¹ * ∑ k : Fin n, Complex.exp (Complex.I * (t : ℂ) * (y k : ℂ)) - φ t‖)
      (Icc (-T) T) volume := by
  refine ((integrableOn_const (C := (1 : ℝ)) (hs := measure_Icc_lt_top.ne)).add
    hφ_int.norm).mono' ?_ (ae_of_all _ fun t ↦ ?_)
  · exact ((continuous_const.mul (by fun_prop : Continuous fun t : ℝ ↦
      ∑ k : Fin n, Complex.exp (Complex.I * (t : ℂ) * (y k : ℂ)))).aestronglyMeasurable.sub
      hφ_int.aestronglyMeasurable).norm
  · rw [Real.norm_of_nonneg (norm_nonneg _)]
    exact norm_finMean_exp_sub_le φ n y t

private lemma continuous_ecfL1Icc (T : ℝ) {φ : ℝ → ℂ} (hφ : AEStronglyMeasurable φ volume)
    (hφ_int : IntegrableOn φ (Icc (-T) T) volume) (n : ℕ) :
    Continuous (ecfL1Icc T φ n) := by
  refine continuous_of_dominated
    (F := fun (y : Fin n → ℝ) (t : ℝ) ↦
      ‖(n : ℂ)⁻¹ * ∑ k : Fin n, Complex.exp (Complex.I * (t : ℂ) * (y k : ℂ)) - φ t‖)
    (bound := fun (t : ℝ) ↦ 1 + ‖φ t‖) ?_ ?_
    ((integrableOn_const (C := (1 : ℝ)) (hs := measure_Icc_lt_top.ne)).add hφ_int.norm) ?_
  · intro y
    exact ((continuous_const.mul (by fun_prop : Continuous fun t : ℝ ↦
      ∑ k : Fin n, Complex.exp (Complex.I * (t : ℂ) * (y k : ℂ)))).aestronglyMeasurable.sub
      hφ.restrict).norm
  · intro y
    filter_upwards with t
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    exact norm_finMean_exp_sub_le φ n y t
  · refine ae_of_all _ fun t ↦ ?_
    exact (by fun_prop : Continuous fun y : Fin n → ℝ ↦
      ‖(n : ℂ)⁻¹ * ∑ k : Fin n, Complex.exp (Complex.I * (t : ℂ) * (y k : ℂ)) - φ t‖)

private lemma hasBoundedDifferences_ecfL1Icc {T : ℝ} (hT : 0 ≤ T) {φ : ℝ → ℂ}
    (hφ : IntegrableOn φ (Icc (-T) T) volume) {n : ℕ} (hn : 0 < n) :
    HasBoundedDifferences (ecfL1Icc T φ n) (fun _ ↦ 4 * T / n) := by
  rw [hasBoundedDifferences_iff]
  intro i y y' hy
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hint_pt (w : Fin n → ℝ) := integrableOn_ecfL1Icc_integrand T hφ n w
  have hdiff_pt (t : ℝ) :
      |‖(n : ℂ)⁻¹ * ∑ k : Fin n, Complex.exp (Complex.I * t * y k) - φ t‖ -
          ‖(n : ℂ)⁻¹ * ∑ k : Fin n, Complex.exp (Complex.I * t * y' k) - φ t‖| ≤
        2 / (n : ℝ) := by
    refine (abs_norm_sub_norm_le _ _).trans ?_
    rw [show ((n : ℂ)⁻¹ * ∑ k : Fin n, Complex.exp (Complex.I * t * y k) - φ t) -
        ((n : ℂ)⁻¹ * ∑ k : Fin n, Complex.exp (Complex.I * t * y' k) - φ t) =
        (n : ℂ)⁻¹ * ∑ k : Fin n,
          (Complex.exp (Complex.I * t * y k) - Complex.exp (Complex.I * t * y' k)) by
        rw [sub_sub_sub_cancel_right, ← mul_sub, ← Finset.sum_sub_distrib],
      Finset.sum_eq_single i (fun k _ hki ↦ by simp [hy k hki])
        (fun hi ↦ absurd (Finset.mem_univ i) hi),
      norm_mul, norm_inv, Complex.norm_natCast, inv_mul_eq_div]
    refine div_le_div_of_nonneg_right ?_ hn_pos.le
    refine (norm_sub_le _ _).trans ?_
    rw [norm_exp_I_mul_ofReal, norm_exp_I_mul_ofReal]
    norm_num
  rw [ecfL1Icc, ecfL1Icc, ← integral_sub (hint_pt y) (hint_pt y')]
  calc |∫ t in Icc (-T) T,
          (‖(n : ℂ)⁻¹ * ∑ k : Fin n, Complex.exp (Complex.I * t * y k) - φ t‖ -
            ‖(n : ℂ)⁻¹ * ∑ k : Fin n, Complex.exp (Complex.I * t * y' k) - φ t‖)|
      ≤ ∫ t in Icc (-T) T,
          |‖(n : ℂ)⁻¹ * ∑ k : Fin n, Complex.exp (Complex.I * t * y k) - φ t‖ -
            ‖(n : ℂ)⁻¹ * ∑ k : Fin n, Complex.exp (Complex.I * t * y' k) - φ t‖| :=
        (Real.norm_eq_abs _).symm.trans_le ((norm_integral_le_integral_norm _).trans_eq
          (integral_congr_ae (ae_of_all _ fun _ ↦ Real.norm_eq_abs _)))
    _ ≤ ∫ _ in Icc (-T) T, (2 / (n : ℝ)) ∂volume :=
        setIntegral_mono_on ((hint_pt y).sub (hint_pt y')).norm
          (integrableOn_const (hs := measure_Icc_lt_top.ne)) measurableSet_Icc
          fun t _ ↦ hdiff_pt t
    _ = 4 * T / n := by
        rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le (by linarith),
          show T - -T = 2 * T by ring]
        ring

private lemma sq_integral_le_integral_sq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {g : Ω → ℝ} (hg : Integrable g P)
    (hg_sq : Integrable (fun ω ↦ g ω ^ 2) P) :
    (∫ ω, g ω ∂P) ^ 2 ≤ ∫ ω, g ω ^ 2 ∂P := by
  have h0 : 0 ≤ ∫ ω, (g ω - ∫ ω', g ω' ∂P) ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
  have h2_int : Integrable (fun ω ↦ 2 * g ω * ∫ ω', g ω' ∂P) P :=
    (hg.const_mul 2).mul_const _
  have hsub_int : Integrable (fun ω ↦ g ω ^ 2 - 2 * g ω * ∫ ω', g ω' ∂P) P :=
    hg_sq.sub h2_int
  have hexp : ∫ ω, (g ω - ∫ ω', g ω' ∂P) ^ 2 ∂P =
      ∫ ω, g ω ^ 2 ∂P - (∫ ω, g ω ∂P) ^ 2 := by
    simp_rw [sub_sq]
    rw [integral_add hsub_int (integrable_const _), integral_sub hg_sq h2_int,
      show (∫ ω, 2 * g ω * ∫ ω', g ω' ∂P ∂P) = 2 * (∫ ω, g ω ∂P) ^ 2 by
        rw [integral_mul_const, integral_const_mul]; ring,
      integral_const, probReal_univ, one_smul]
    ring
  linarith

private lemma integral_ecf_sub_charFun_sq_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} (hX : ∀ k, AEMeasurable (X k) P)
    (hindep : iIndepFun X P) {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hident : ∀ k, P.map (X k) = μ) {n : ℕ} (hn : 0 < n) (t : ℝ) :
    ∫ ω, ‖empiricalCharFun (fun k ↦ X k ω) n t - charFun μ t‖ ^ 2 ∂P ≤ 4 / (n : ℝ) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  -- Step 1: Center each exponential summand `U k ω = exp(it X_k(ω)) - φ_μ(t)`.
  let U : ℕ → Ω → ℂ := fun k ω ↦ Complex.exp (Complex.I * (t : ℂ) * (X k ω : ℂ)) - charFun μ t
  have hU_meas (k : ℕ) : AEMeasurable (U k) P := by
    refine AEMeasurable.sub ?_ aemeasurable_const
    exact (by fun_prop : Continuous fun x : ℝ ↦
      Complex.exp (Complex.I * (t : ℂ) * (x : ℂ))).measurable.comp_aemeasurable (hX k)
  have hU_bdd (k : ℕ) (ω : Ω) : ‖U k ω‖ ≤ 2 := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_exp_I_mul_ofReal]
    linarith [norm_charFun_le_one (μ := μ) t]
  have hU_int (k : ℕ) : Integrable (U k) P :=
    Integrable.of_bound (hU_meas k).aestronglyMeasurable 2 (ae_of_all _ (hU_bdd k))
  have hU_mean (k : ℕ) : ∫ ω, U k ω ∂P = 0 := by
    have hcexp_int : Integrable (fun ω ↦ Complex.exp (Complex.I * (t : ℂ) * (X k ω : ℂ))) P :=
      Integrable.of_bound ((by fun_prop : Continuous fun x : ℝ ↦
        Complex.exp (Complex.I * (t : ℂ) * (x : ℂ))).measurable.comp_aemeasurable
        (hX k)).aestronglyMeasurable 1 (ae_of_all _ fun ω ↦ by rw [norm_exp_I_mul_ofReal])
    rw [integral_sub hcexp_int (integrable_const _), integral_const, probReal_univ, one_smul,
      ← hident k, charFun_apply_real,
      integral_map (hX k) ((by fun_prop : Continuous fun x : ℝ ↦
        Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I)).aestronglyMeasurable)]
    have : (∫ ω, Complex.exp (Complex.I * (t : ℂ) * (X k ω : ℂ)) ∂P) =
        ∫ ω, Complex.exp ((t : ℂ) * (X k ω : ℂ) * Complex.I) ∂P := by
      congr 1; funext ω; congr 1; ring
    rw [this, sub_self]
  -- Step 2: Pairwise independence cancels off-diagonal cross terms `E[Re(U_j conj(U_k))] = 0`.
  have hcross {j k : ℕ} (hjk : j ≠ k) :
      ∫ ω, (U j ω * star (U k ω)).re ∂P = 0 := by
    have hind : (X j) ⟂ᵢ[P] (X k) := hindep.indepFun hjk
    let f₁ : ℝ → ℝ := fun x ↦ (Complex.exp (Complex.I * (t : ℂ) * (x : ℂ)) - charFun μ t).re
    let f₂ : ℝ → ℝ := fun x ↦ (Complex.exp (Complex.I * (t : ℂ) * (x : ℂ)) - charFun μ t).im
    have hf₁_m : Measurable f₁ := Complex.continuous_re.measurable.comp (by fun_prop)
    have hf₂_m : Measurable f₂ := Complex.continuous_im.measurable.comp (by fun_prop)
    have hmean_re (m : ℕ) : ∫ ω, f₁ (X m ω) ∂P = 0 := by
      have hc := Complex.reCLM.integral_comp_comm (hU_int m)
      simpa [Complex.reCLM_apply, hU_mean m, f₁, U] using hc
    have hmean_im (m : ℕ) : ∫ ω, f₂ (X m ω) ∂P = 0 := by
      have hc := Complex.imCLM.integral_comp_comm (hU_int m)
      simpa [Complex.imCLM_apply, hU_mean m, f₂, U] using hc
    have hrew : (fun ω ↦ (U j ω * star (U k ω)).re) =
        fun ω ↦ f₁ (X j ω) * f₁ (X k ω) + f₂ (X j ω) * f₂ (X k ω) := funext fun ω ↦ by
      simp [U, f₁, f₂, Complex.mul_re, Complex.conj_re, Complex.conj_im]
      ring
    have hind₁ : (fun ω ↦ f₁ (X j ω)) ⟂ᵢ[P] (fun ω ↦ f₁ (X k ω)) := hind.comp hf₁_m hf₁_m
    have hind₂ : (fun ω ↦ f₂ (X j ω)) ⟂ᵢ[P] (fun ω ↦ f₂ (X k ω)) := hind.comp hf₂_m hf₂_m
    have hint_prod1 : Integrable (fun ω ↦ f₁ (X j ω) * f₁ (X k ω)) P :=
      Integrable.of_bound ((hf₁_m.comp_aemeasurable (hX j)).mul
        (hf₁_m.comp_aemeasurable (hX k))).aestronglyMeasurable 4
        (ae_of_all _ fun ω ↦ by
          dsimp only [f₁]
          rw [Real.norm_eq_abs, abs_mul]
          exact (mul_le_mul (le_trans (Complex.abs_re_le_norm _) (hU_bdd j ω))
            (le_trans (Complex.abs_re_le_norm _) (hU_bdd k ω))
            (abs_nonneg _) (by norm_num)).trans_eq (by norm_num))
    have hint_prod2 : Integrable (fun ω ↦ f₂ (X j ω) * f₂ (X k ω)) P :=
      Integrable.of_bound ((hf₂_m.comp_aemeasurable (hX j)).mul
        (hf₂_m.comp_aemeasurable (hX k))).aestronglyMeasurable 4
        (ae_of_all _ fun ω ↦ by
          dsimp only [f₂]
          rw [Real.norm_eq_abs, abs_mul]
          exact (mul_le_mul (le_trans (Complex.abs_im_le_norm _) (hU_bdd j ω))
            (le_trans (Complex.abs_im_le_norm _) (hU_bdd k ω))
            (abs_nonneg _) (by norm_num)).trans_eq (by norm_num))
    rw [hrew, integral_add hint_prod1 hint_prod2,
      show (∫ ω, f₁ (X j ω) * f₁ (X k ω) ∂P) =
          ∫ ω, ((fun ω ↦ f₁ (X j ω)) * (fun ω ↦ f₁ (X k ω))) ω ∂P from rfl,
      show (∫ ω, f₂ (X j ω) * f₂ (X k ω) ∂P) =
          ∫ ω, ((fun ω ↦ f₂ (X j ω)) * (fun ω ↦ f₂ (X k ω))) ω ∂P from rfl,
      hind₁.integral_mul_eq_mul_integral (hf₁_m.comp_aemeasurable (hX j)).aestronglyMeasurable
        (hf₁_m.comp_aemeasurable (hX k)).aestronglyMeasurable,
      hind₂.integral_mul_eq_mul_integral (hf₂_m.comp_aemeasurable (hX j)).aestronglyMeasurable
        (hf₂_m.comp_aemeasurable (hX k)).aestronglyMeasurable,
      hmean_re j, hmean_im j, zero_mul, zero_mul, add_zero]
  -- Step 3: Expand `‖C_n(t) - φ_μ(t)‖²` and retain only diagonal variance terms.
  have hsq_exp (ω : Ω) : ‖empiricalCharFun (fun k ↦ X k ω) n t - charFun μ t‖ ^ 2 =
      (n : ℝ)⁻¹ ^ 2 *
        ∑ j ∈ Finset.range n, ∑ k ∈ Finset.range n, (U j ω * star (U k ω)).re := by
    have hsum : empiricalCharFun (fun k ↦ X k ω) n t - charFun μ t =
        (n : ℂ)⁻¹ * ∑ k ∈ Finset.range n, U k ω := by
      rw [empiricalCharFun_def, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
        nsmul_eq_mul, mul_sub, ← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hn.ne'),
        one_mul]
    rw [hsum, norm_mul, mul_pow, norm_inv, Complex.norm_natCast]
    congr 1
    set z : ℂ := ∑ k ∈ Finset.range n, U k ω
    have hz : ‖z‖ ^ 2 = (z * star z).re := by
      rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    rw [hz]
    dsimp only [z]
    rw [star_sum, Finset.sum_mul_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ ↦ by rw [Complex.re_sum]
  have hterm_int (j k : ℕ) : Integrable (fun ω ↦ (U j ω * star (U k ω)).re) P :=
    Integrable.of_bound (Complex.continuous_re.measurable.comp_aemeasurable
      ((hU_meas j).mul (Complex.continuous_conj.measurable.comp_aemeasurable
        (hU_meas k)))).aestronglyMeasurable 4 (ae_of_all _ fun ω ↦ by
      rw [Real.norm_eq_abs]
      refine (Complex.abs_re_le_norm _).trans ?_
      rw [norm_mul, norm_star]
      exact (mul_le_mul (hU_bdd j ω) (hU_bdd k ω) (norm_nonneg _) (by norm_num)).trans_eq
        (by norm_num))
  simp_rw [hsq_exp]
  rw [integral_const_mul, integral_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun k _ ↦
    hterm_int j k]
  simp_rw [integral_finsetSum _ fun k _ ↦ hterm_int _ k]
  have hdiag_sum : (∑ j ∈ Finset.range n, ∑ k ∈ Finset.range n,
      ∫ ω, (U j ω * star (U k ω)).re ∂P) ≤ 4 * (n : ℝ) := by
    calc (∑ j ∈ Finset.range n, ∑ k ∈ Finset.range n, ∫ ω, (U j ω * star (U k ω)).re ∂P)
        = ∑ j ∈ Finset.range n, ∫ ω, (U j ω * star (U j ω)).re ∂P := by
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          exact Finset.sum_eq_single j (fun k _ hkj ↦ hcross hkj.symm) (fun h ↦ absurd hj h)
      _ ≤ ∑ _ ∈ Finset.range n, (4 : ℝ) := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          calc ∫ ω, (U j ω * star (U j ω)).re ∂P
              = ∫ ω, ‖U j ω‖ ^ 2 ∂P := by
                congr 1; funext ω
                rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re,
                  Complex.normSq_eq_norm_sq]
            _ ≤ ∫ _ : Ω, (4 : ℝ) ∂P :=
                integral_mono ((hterm_int j j).congr (ae_of_all _ fun ω ↦ by
                  dsimp only
                  rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re,
                    Complex.normSq_eq_norm_sq]))
                  (integrable_const 4) fun ω ↦ by
                  simpa only [sq] using (mul_le_mul (hU_bdd j ω) (hU_bdd j ω)
                    (norm_nonneg _) (by norm_num)).trans_eq (by norm_num)
            _ = 4 := by simp
      _ = 4 * (n : ℝ) := by simp [mul_comm]
  calc (n : ℝ)⁻¹ ^ 2 * ∑ j ∈ Finset.range n, ∑ k ∈ Finset.range n,
        ∫ ω, (U j ω * star (U k ω)).re ∂P
      ≤ (n : ℝ)⁻¹ ^ 2 * (4 * (n : ℝ)) := by gcongr
    _ = 4 / (n : ℝ) := by field_simp [hn_pos.ne']

private lemma integral_ecf_sub_charFun_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} (hX : ∀ k, AEMeasurable (X k) P)
    (hindep : iIndepFun X P) {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hident : ∀ k, P.map (X k) = μ) {n : ℕ} (hn : 0 < n) (t : ℝ) :
    ∫ ω, ‖empiricalCharFun (fun k ↦ X k ω) n t - charFun μ t‖ ∂P ≤ 2 / Real.sqrt n := by
  let g : Ω → ℝ := fun ω ↦ ‖empiricalCharFun (fun k ↦ X k ω) n t - charFun μ t‖
  have hg_meas : AEMeasurable g P := by
    refine AEMeasurable.norm (AEMeasurable.sub ?_ aemeasurable_const)
    simp_rw [empiricalCharFun_def]
    refine aemeasurable_const.mul (Finset.aemeasurable_fun_sum _ fun k _ ↦ ?_)
    exact (by fun_prop : Continuous fun x : ℝ ↦
      Complex.exp (Complex.I * (t : ℂ) * (x : ℂ))).measurable.comp_aemeasurable (hX k)
  have hg_bdd (ω : Ω) : g ω ≤ 2 :=
    ((norm_sub_le _ _).trans (add_le_add (norm_empiricalCharFun_le_one (fun k ↦ X k ω) n t)
      (norm_charFun_le_one t))).trans_eq (by norm_num)
  have hg_int : Integrable g P :=
    Integrable.of_bound hg_meas.aestronglyMeasurable 2 (ae_of_all _ fun ω ↦ by
      rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hg_bdd ω)
  have hg_sq_int : Integrable (fun ω ↦ g ω ^ 2) P :=
    Integrable.of_bound (hg_meas.pow_const 2).aestronglyMeasurable 4 (ae_of_all _ fun ω ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) (hg_bdd ω) 2 |>.trans_eq (by norm_num))
  have hcs := sq_integral_le_integral_sq hg_int hg_sq_int
  have hsq_le := integral_ecf_sub_charFun_sq_le hX hindep hident hn t
  calc ∫ ω, g ω ∂P ≤ Real.sqrt ((∫ ω, g ω ∂P) ^ 2) :=
        (Real.sqrt_sq (integral_nonneg fun _ ↦ norm_nonneg _)).symm.le
    _ ≤ Real.sqrt (4 / (n : ℝ)) := Real.sqrt_le_sqrt (hcs.trans hsq_le)
    _ = 2 / Real.sqrt n := by
        rw [Real.sqrt_div (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
          Real.sqrt_sq (by norm_num)]

private lemma integral_ecfL1Icc_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} (hX : ∀ k, AEMeasurable (X k) P)
    (hindep : iIndepFun X P) {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hident : ∀ k, P.map (X k) = μ) {T : ℝ} (hT : 0 ≤ T) {n : ℕ} (hn : 0 < n) :
    ∫ ω, ecfL1Icc T (charFun μ) n (fun k : Fin n ↦ X k ω) ∂P ≤ 4 * T / Real.sqrt n := by
  have hprod_int : Integrable (fun p : Ω × ℝ ↦
      ‖empiricalCharFun (fun k ↦ X k p.1) n p.2 - charFun μ p.2‖)
      (P.prod (volume.restrict (Icc (-T) T))) := by
    have : IsFiniteMeasure (volume.restrict (Icc (-T) T)) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact measure_Icc_lt_top⟩
    refine Integrable.of_bound ?_ 2 (ae_of_all _ fun p ↦ ?_)
    · have h1 : AEMeasurable (fun p : Ω × ℝ ↦ empiricalCharFun (fun k ↦ X k p.1) n p.2)
          (P.prod (volume.restrict (Icc (-T) T))) := by
        simp_rw [empiricalCharFun_def]
        refine aemeasurable_const.mul (Finset.aemeasurable_fun_sum _ fun k _ ↦ ?_)
        exact Complex.continuous_exp.measurable.comp_aemeasurable
          ((aemeasurable_const.mul (Complex.continuous_ofReal.measurable.comp_aemeasurable
            measurable_snd.aemeasurable)).mul
            (Complex.continuous_ofReal.measurable.comp_aemeasurable ((hX k).comp_fst)))
      exact (h1.sub (measurable_charFun.comp measurable_snd).aemeasurable).norm.aestronglyMeasurable
    · rw [Real.norm_of_nonneg (norm_nonneg _)]
      exact ((norm_sub_le _ _).trans (add_le_add (norm_empiricalCharFun_le_one _ _ _)
        (norm_charFun_le_one _))).trans_eq (by norm_num)
  have hswap : ∫ ω, ecfL1Icc T (charFun μ) n (fun k : Fin n ↦ X k ω) ∂P =
      ∫ t in Icc (-T) T, ∫ ω, ‖empiricalCharFun (fun k ↦ X k ω) n t - charFun μ t‖ ∂P := by
    have hcomp : (fun ω ↦ ecfL1Icc T (charFun μ) n (fun k : Fin n ↦ X k ω)) = fun ω ↦
        ∫ t in Icc (-T) T, ‖empiricalCharFun (fun k ↦ X k ω) n t - charFun μ t‖ ∂volume :=
      funext fun ω ↦ ecfL1Icc_comp_eq T (charFun μ) n (fun k ↦ X k ω)
    rw [hcomp]
    exact integral_integral_swap hprod_int
  rw [hswap]
  have hinter_int : IntegrableOn
      (fun t : ℝ ↦ ∫ ω, ‖empiricalCharFun (fun k ↦ X k ω) n t - charFun μ t‖ ∂P)
      (Icc (-T) T) volume :=
    hprod_int.integral_prod_right
  calc ∫ t in Icc (-T) T, ∫ ω, ‖empiricalCharFun (fun k ↦ X k ω) n t - charFun μ t‖ ∂P
      ≤ ∫ _ in Icc (-T) T, (2 / Real.sqrt n) ∂volume :=
        setIntegral_mono_on hinter_int (integrableOn_const (hs := measure_Icc_lt_top.ne))
          measurableSet_Icc fun t _ ↦ integral_ecf_sub_charFun_le hX hindep hident hn t
    _ = 4 * T / Real.sqrt n := by
        rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le (by linarith),
          show T - -T = 2 * T by ring]
        ring

private lemma tendsto_ecfL1Icc_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} (hX : ∀ k, AEMeasurable (X k) P)
    (hindep : iIndepFun X P) {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hident : ∀ k, P.map (X k) = μ) {T : ℕ → ℝ} (hT_top : Tendsto T atTop atTop)
    (hT_sqrt : Tendsto (fun n : ℕ ↦ T n / Real.sqrt n) atTop (𝓝 0))
    (hT_sum : ∀ c : ℝ, 0 < c → Summable (fun n : ℕ ↦ Real.exp (-c * (n : ℝ) / ((T n) ^ 2 + 1)))) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ ecfL1Icc (T n) (charFun μ) n (fun k : Fin n ↦ X k ω))
      atTop (𝓝 0) := by
  -- Step 1: For each rational threshold `ε = 1 / (k + 1)`, bound the McDiarmid tail and apply
  -- Borel–Cantelli.
  have hbc : ∀ k : ℕ, ∀ᵐ ω ∂P, ∀ᶠ n in atTop,
      ecfL1Icc (T n) (charFun μ) n (fun m : Fin n ↦ X m ω) < 1 / ((k : ℝ) + 1) := by
    intro k
    set ε : ℝ := 1 / ((k : ℝ) + 1)
    have hε : 0 < ε := by positivity
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (hT_top.eventually_ge_atTop (1 : ℝ))
    have h4T : Tendsto (fun n : ℕ ↦ 4 * (T n / Real.sqrt n)) atTop (𝓝 0) := by
      simpa using hT_sqrt.const_mul 4
    obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp ((tendsto_order.1 h4T).2 (ε / 2) (half_pos hε))
    let N : ℕ := max N₁ (max N₂ 2)
    let s : ℕ → Set Ω := fun n ↦
      if n < N then ∅ else {ω | ε ≤ ecfL1Icc (T n) (charFun μ) n (fun m : Fin n ↦ X m ω)}
    have hs_tail (n : ℕ) (hn : N ≤ n) :
        P.real (s n) ≤ Real.exp (-(ε ^ 2 / 32) * (n : ℝ) / ((T n) ^ 2 + 1)) := by
      have hN1n : N₁ ≤ n := (le_max_left _ _).trans hn
      have hN2n : N₂ ≤ n := ((le_max_left _ _).trans (le_max_right _ _)).trans hn
      have hn2 : 2 ≤ n := ((le_max_right _ _).trans (le_max_right _ _)).trans hn
      have hn_pos : 0 < n := by omega
      have hTn1 : 1 ≤ T n := hN₁ n hN1n
      have hTn0 : 0 ≤ T n := by linarith
      have hmean : ∫ ω, ecfL1Icc (T n) (charFun μ) n (fun m : Fin n ↦ X m ω) ∂P < ε / 2 :=
        lt_of_le_of_lt (integral_ecfL1Icc_le hX hindep hident hTn0 hn_pos)
          (by simpa [mul_div_assoc] using hN₂ n hN2n)
      have hpi : P.map (fun ω (m : Fin n) ↦ X m.val ω) = Measure.pi (fun _ : Fin n ↦ μ) := by
        have hind_fin : iIndepFun (fun m : Fin n ↦ X m.val) P := hindep.precomp Fin.val_injective
        rw [hind_fin.map_fun_eq_pi_map (fun m : Fin n ↦ hX m.val)]
        congr 1; funext m; exact hident m.val
      have hchar_int : IntegrableOn (charFun μ) (Icc (-T n) (T n)) volume := by
        have : IsFiniteMeasure (volume.restrict (Icc (-T n) (T n))) :=
          ⟨by rw [Measure.restrict_apply_univ]; exact measure_Icc_lt_top⟩
        exact Integrable.of_bound measurable_charFun.aestronglyMeasurable.restrict 1
          (ae_of_all _ fun t ↦ norm_charFun_le_one t)
      let F := ecfL1Icc (T n) (charFun μ) n
      have hF_cont : Continuous F :=
        continuous_ecfL1Icc (T n) measurable_charFun.aestronglyMeasurable hchar_int n
      have hF_bd : HasBoundedDifferences F (fun _ ↦ 4 * T n / n) :=
        hasBoundedDifferences_ecfL1Icc hTn0 hchar_int hn_pos
      have hF_mean : ∫ y, F y ∂(Measure.pi fun _ : Fin n ↦ μ) < ε / 2 := by
        have hmap := integral_map (AEMeasurable.of_eval fun m : Fin n ↦ hX m.val)
          hF_cont.aestronglyMeasurable
        rw [← hpi, hmap]
        exact hmean
      have hsub : s n ⊆ {ω | ε / 2 ≤ F (fun m : Fin n ↦ X m ω) -
          ∫ y, F y ∂(Measure.pi fun _ : Fin n ↦ μ)} := by
        intro ω hω
        dsimp only [s] at hω
        split_ifs at hω with hlt
        · exact absurd hn (not_le.mpr hlt)
        · simp only [Set.mem_ofPred_eq] at hω ⊢
          linarith [hF_mean]
      have hmeas_set : MeasurableSet
          {y : Fin n → ℝ | ε / 2 ≤ F y - ∫ y', F y' ∂(Measure.pi fun _ : Fin n ↦ μ)} :=
        measurableSet_le measurable_const (hF_cont.measurable.sub measurable_const)
      have htail := hF_bd.measureReal_sub_integral_ge_le (fun _ ↦ μ) hF_cont.measurable
        (half_pos hε).le
      have hprob_eq : P.real {ω | ε / 2 ≤ F (fun m : Fin n ↦ X m ω) -
          ∫ y, F y ∂(Measure.pi fun _ : Fin n ↦ μ)} =
          (Measure.pi fun _ : Fin n ↦ μ).real
            {y : Fin n → ℝ | ε / 2 ≤ F y - ∫ y', F y' ∂(Measure.pi fun _ : Fin n ↦ μ)} := by
        have hmap_set := Measure.map_apply_of_aemeasurable
          (AEMeasurable.of_eval fun m : Fin n ↦ hX m.val) hmeas_set
        rw [← hpi] at hmap_set
        simp only [measureReal_def, ← hpi]
        rw [hmap_set]
        rfl
      have hsum_sq : (∑ _ : Fin n, (4 * T n / (n : ℝ)) ^ 2) = 16 * (T n) ^ 2 / (n : ℝ) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos.ne'
        field_simp [hn_ne]; ring
      have hexp_le : Real.exp (-2 * (ε / 2) ^ 2 / (∑ _ : Fin n, (4 * T n / (n : ℝ)) ^ 2)) ≤
          Real.exp (-(ε ^ 2 / 32) * (n : ℝ) / ((T n) ^ 2 + 1)) := by
        rw [hsum_sq]
        refine Real.exp_le_exp.mpr ?_
        have hT2_pos : 0 < (T n) ^ 2 := sq_pos_of_pos (by linarith)
        have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos.ne'
        have hid : -2 * (ε / 2) ^ 2 / (16 * (T n) ^ 2 / (n : ℝ)) =
            -(ε ^ 2 / 32) * (n : ℝ) / (T n) ^ 2 := by
          field_simp [hn_ne, hT2_pos.ne']; ring
        rw [hid, show -(ε ^ 2 / 32) * (n : ℝ) / (T n) ^ 2 = -(ε ^ 2 / 32 * (n : ℝ) / (T n) ^ 2) by
            ring,
          show -(ε ^ 2 / 32) * (n : ℝ) / ((T n) ^ 2 + 1) =
            -(ε ^ 2 / 32 * (n : ℝ) / ((T n) ^ 2 + 1)) by ring,
          neg_le_neg_iff]
        exact div_le_div_of_nonneg_left (by positivity) hT2_pos (by linarith)
      calc P.real (s n) ≤ P.real {ω | ε / 2 ≤ F (fun m : Fin n ↦ X m ω) -
              ∫ y, F y ∂(Measure.pi fun _ : Fin n ↦ μ)} :=
            measureReal_mono hsub
        _ = (Measure.pi fun _ : Fin n ↦ μ).real
              {y : Fin n → ℝ | ε / 2 ≤ F y - ∫ y', F y' ∂(Measure.pi fun _ : Fin n ↦ μ)} :=
            hprob_eq
        _ ≤ Real.exp (-2 * (ε / 2) ^ 2 / (∑ _ : Fin n, (4 * T n / (n : ℝ)) ^ 2)) := htail
        _ ≤ Real.exp (-(ε ^ 2 / 32) * (n : ℝ) / ((T n) ^ 2 + 1)) := hexp_le
    have hsum_real : Summable (fun n : ℕ ↦ P.real (s n)) := by
      rw [← summable_nat_add_iff N]
      have hdom : Summable (fun m : ℕ ↦
          Real.exp (-(ε ^ 2 / 32) * ((m + N : ℕ) : ℝ) / ((T (m + N)) ^ 2 + 1))) :=
        (hT_sum (ε ^ 2 / 32) (by positivity)).comp_injective (add_left_injective N)
      refine Summable.of_nonneg_of_le (fun _ ↦ measureReal_nonneg) (fun m ↦ ?_) hdom
      exact hs_tail (m + N) (Nat.le_add_left N m)
    have hsum_enn : (∑' n : ℕ, P (s n)) ≠ ∞ := by
      have h_eq : (fun n : ℕ ↦ P (s n)) = fun n ↦ ENNReal.ofReal (P.real (s n)) :=
        funext fun n ↦ (ofReal_measureReal (measure_ne_top P (s n))).symm
      rw [h_eq]
      exact hsum_real.tsum_ofReal_ne_top
    filter_upwards [ae_eventually_notMem hsum_enn] with ω hω
    filter_upwards [hω, eventually_ge_atTop N] with n hn_not hnN
    dsimp only [s] at hn_not
    split_ifs at hn_not with hlt
    · exact absurd hnN (not_le.mpr hlt)
    · exact lt_of_not_ge hn_not
  -- Step 2: Intersect the countably many full-measure events to get convergence to `0`.
  have hbc' : ∀ᵐ ω ∂P, ∀ k : ℕ, ∀ᶠ n in atTop,
      ecfL1Icc (T n) (charFun μ) n (fun m : Fin n ↦ X m.val ω) < 1 / ((k : ℝ) + 1) :=
    ae_all_iff.mpr hbc
  filter_upwards [hbc'] with ω hω
  rw [Metric.tendsto_atTop]
  intro δ hδ
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hδ
  obtain ⟨M, hM⟩ := eventually_atTop.mp (hω k)
  refine ⟨M, fun n hn ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg]
  · exact (hM n hn).trans hk
  · exact setIntegral_nonneg measurableSet_Icc fun _ _ ↦ norm_nonneg _

end Concentration

/-! ### 2. Almost sure consistency theorems and Gaussian i.i.d. application -/

section Consistency

private lemma tendsto_setIntegral_compl_Icc_zero {φ : ℝ → ℂ} (hφ : Integrable φ volume)
    {T : ℕ → ℝ} (hT : Tendsto T atTop atTop) :
    Tendsto (fun n : ℕ ↦ ∫ t in (Icc (-T n) (T n))ᶜ, ‖φ t‖ ∂volume) atTop (𝓝 0) := by
  have hrew (n : ℕ) : (∫ t in (Icc (-T n) (T n))ᶜ, ‖φ t‖ ∂volume) =
      ∫ t : ℝ, (Icc (-T n) (T n))ᶜ.indicator (fun s ↦ ‖φ s‖) t ∂volume := by
    rw [integral_indicator measurableSet_Icc.compl]
  simp_rw [hrew]
  rw [← integral_zero ℝ ℝ]
  refine tendsto_integral_of_dominated_convergence (fun t ↦ ‖φ t‖) ?_ hφ.norm ?_ ?_
  · exact fun n ↦ (hφ.norm.aestronglyMeasurable).indicator measurableSet_Icc.compl
  · exact fun n ↦ ae_of_all _ fun t ↦ by
      by_cases ht : t ∈ (Icc (-T n) (T n))ᶜ <;> simp [ht]
  · refine ae_of_all _ fun t ↦ ?_
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hT.eventually_ge_atTop |t|)
    refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩)
    have hmem : t ∈ Icc (-T n) (T n) := abs_le.mp (hN n hn)
    simp [hmem]

private lemma tendsto_iSup_sceDensity_sub_fourierInv_ae {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} (hX : ∀ k, AEMeasurable (X k) P)
    (hindep : iIndepFun X P) {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hident : ∀ k, P.map (X k) = μ) (hφ : Integrable (charFun μ) volume)
    {T : ℕ → ℝ} (hT_top : Tendsto T atTop atTop)
    (hT_sqrt : Tendsto (fun n : ℕ ↦ T n / Real.sqrt n) atTop (𝓝 0))
    (hT_sum : ∀ c : ℝ, 0 < c → Summable (fun n : ℕ ↦ Real.exp (-c * (n : ℝ) / ((T n) ^ 2 + 1)))) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦
        ⨆ z : ℝ, |sceDensity (sceAcceptableSet (T n) (fun k ↦ X k ω) n) (fun k ↦ X k ω) n z -
          sceFourierInv μ z|) atTop (𝓝 0) := by
  have h1 := tendsto_ecfL1Icc_ae hX hindep hident hT_top hT_sqrt hT_sum
  filter_upwards [h1] with ω hω
  let B : ℕ → ℝ := fun n ↦ (2 * Real.pi)⁻¹ *
    (ecfL1Icc (T n) (charFun μ) n (fun k : Fin n ↦ X k ω) +
      4 * T n / Real.sqrt ((n : ℝ) - 1) +
      ∫ t in (Icc (-T n) (T n))ᶜ, ‖charFun μ t‖ ∂volume)
  have hB_lim : Tendsto B atTop (𝓝 0) := by
    have hcut : Tendsto (fun n : ℕ ↦ 4 * T n / Real.sqrt ((n : ℝ) - 1)) atTop (𝓝 0) := by
      have hratio : Tendsto (fun n : ℕ ↦ Real.sqrt (n : ℝ) / Real.sqrt ((n : ℝ) - 1))
          atTop (𝓝 1) := by
        have hsq_lim : Tendsto (fun n : ℕ ↦ (n : ℝ) / ((n : ℝ) - 1)) atTop (𝓝 1) := by
          have h1' : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (1 - (n : ℝ)⁻¹)) atTop (𝓝 1) := by
            have hden : Tendsto (fun n : ℕ ↦ 1 - (n : ℝ)⁻¹) atTop (𝓝 1) := by
              simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
                (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
            simpa only [one_div, inv_one] using hden.inv₀ (by norm_num : (1 : ℝ) ≠ 0)
          refine h1'.congr' (eventually_atTop.mpr ⟨2, fun n hn ↦ ?_⟩)
          have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          have hn1 : (n : ℝ) - 1 ≠ 0 := by
            have : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
            linarith
          field_simp [hn0, hn1]
        have hsqrt := (Real.continuous_sqrt.tendsto 1).comp hsq_lim
        rw [Real.sqrt_one] at hsqrt
        refine hsqrt.congr' (eventually_atTop.mpr ⟨2, fun n _ ↦ ?_⟩)
        have hn0 : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
        dsimp only [Function.comp_def]
        exact Real.sqrt_div hn0 _
      have hprod := (hT_sqrt.const_mul 4).mul hratio
      rw [mul_zero, zero_mul] at hprod
      refine hprod.congr' (eventually_atTop.mpr ⟨2, fun n hn ↦ ?_⟩)
      have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))
      field_simp [hsqrt_pos.ne']
    have htail := tendsto_setIntegral_compl_Icc_zero hφ hT_top
    simpa [B] using ((hω.add hcut).add htail).const_mul (2 * Real.pi)⁻¹
  refine squeeze_zero' (Eventually.of_forall fun n ↦ ?_) ?_ hB_lim
  · exact Real.iSup_nonneg fun _ ↦ abs_nonneg _
  · filter_upwards [hT_top.eventually_ge_atTop (0 : ℝ), eventually_ge_atTop (2 : ℕ)] with n hTn hn
    refine ciSup_le fun z ↦ ?_
    have hbd := abs_sceDensity_sub_fourierInv_le hφ hTn (fun k ↦ X k ω) hn z
    rw [sceFourierInv_def]
    rwa [← ecfL1Icc_comp_eq (T n) (charFun μ) n (fun k ↦ X k ω)] at hbd

private lemma bddAbove_abs_sceDensity_sub_sceFourierInv {μ : Measure ℝ}
    (hφ : Integrable (charFun μ) volume) (T : ℝ) (x : ℕ → ℝ) (n : ℕ) :
    BddAbove (Set.range fun y : ℝ ↦
      |sceDensity (sceAcceptableSet T x n) x n y - sceFourierInv μ y|) := by
  have hzero_bound (h0 : ∀ t : ℝ, sceKernelFourier (sceAcceptableSet T x n) x n t = 0) :
      ∀ y : ℝ, |sceDensity (sceAcceptableSet T x n) x n y - sceFourierInv μ y| ≤
        (2 * Real.pi)⁻¹ * ∫ t, ‖charFun μ t‖ ∂volume := fun y ↦ by
    have hzero : sceDensity (sceAcceptableSet T x n) x n y = 0 := by
      rw [sceDensity_def]
      simp [sceCharFun_apply, h0]
    rw [hzero, zero_sub, abs_neg, sceFourierInv_def, abs_mul,
      abs_of_pos (inv_pos.mpr (by positivity))]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine (Complex.abs_re_le_norm _).trans ((norm_integral_le_integral_norm _).trans_eq ?_)
    congr 1; funext t
    rw [norm_mul, show -(t : ℂ) * (y : ℂ) * Complex.I =
      (((-(t * y) : ℝ) : ℂ) * Complex.I) by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, one_mul]
  by_cases hT : 0 ≤ T
  · by_cases hn : 1 < n
    · refine ⟨(2 * Real.pi)⁻¹ *
          ((∫ t in Icc (-T) T, ‖empiricalCharFun x n t - charFun μ t‖) +
            4 * T / Real.sqrt ((n : ℝ) - 1) +
            ∫ t in (Icc (-T) T)ᶜ, ‖charFun μ t‖), Set.forall_mem_range.mpr fun y ↦ ?_⟩
      simpa only [sceFourierInv_def] using abs_sceDensity_sub_fourierInv_le hφ hT x hn y
    · exact ⟨(2 * Real.pi)⁻¹ * ∫ t, ‖charFun μ t‖ ∂volume,
        Set.forall_mem_range.mpr (hzero_bound fun _ ↦
          sceKernelFourier_of_not_acceptable (fun h ↦ hn h.1))⟩
  · exact ⟨(2 * Real.pi)⁻¹ * ∫ t, ‖charFun μ t‖ ∂volume,
      Set.forall_mem_range.mpr (hzero_bound fun t ↦
        sceKernelFourier_of_notMem (fun h ↦ by
          linarith [abs_nonneg t, (mem_sceAcceptableSet_iff.mp h).1]))⟩

private lemma tendsto_sceDensity_at_of_iSup {μ : Measure ℝ}
    (hφ : Integrable (charFun μ) volume) {T : ℕ → ℝ} {x : ℕ → ℝ} {z y : ℝ}
    (hy : sceFourierInv μ z = y)
    (hsup : Tendsto (fun n : ℕ ↦
        ⨆ w : ℝ, |sceDensity (sceAcceptableSet (T n) x n) x n w - sceFourierInv μ w|)
      atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦ sceDensity (sceAcceptableSet (T n) x n) x n z) atTop (𝓝 y) := by
  have hpt : Tendsto (fun n : ℕ ↦
      |sceDensity (sceAcceptableSet (T n) x n) x n z - sceFourierInv μ z|) atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ abs_nonneg _)
      (fun n ↦ le_ciSup (bddAbove_abs_sceDensity_sub_sceFourierInv hφ (T n) x n) z) hsup
  rw [← hy]
  exact tendsto_iff_norm_sub_tendsto_zero.mpr (by simpa [Real.norm_eq_abs] using hpt)

/-- **Almost everywhere strong consistency** of the self-consistent density estimator: under i.i.d.
sampling from a probability density `f` with integrable characteristic function and admissible
low-pass cutoff sequence `T`, for `P`-almost every `ω`,
`sceDensity (sceAcceptableSet (T n) ...) n z` converges to `f z` for Lebesgue-almost every
`z : ℝ` (even without assuming continuity of `f`). -/
theorem tendsto_sceDensity_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} (hX : ∀ k, AEMeasurable (X k) P)
    (hindep : iIndepFun X P) (hident : ∀ k, IdentDistrib (X k) (X 0) P P) {f : ℝ → ℝ}
    (hf0 : ∀ x, 0 ≤ f x) (hf : Integrable f volume)
    (hmap : P.map (X 0) = volume.withDensity fun x ↦ ENNReal.ofReal (f x))
    (hφ : Integrable (charFun (volume.withDensity fun x ↦ ENNReal.ofReal (f x))) volume)
    {T : ℕ → ℝ} (hT_top : Tendsto T atTop atTop)
    (hT_sqrt : Tendsto (fun n : ℕ ↦ T n / Real.sqrt n) atTop (𝓝 0))
    (hT_sum : ∀ c : ℝ, 0 < c → Summable (fun n : ℕ ↦ Real.exp (-c * (n : ℝ) / ((T n) ^ 2 + 1)))) :
    ∀ᵐ ω ∂P, ∀ᵐ z ∂volume, Tendsto (fun n : ℕ ↦
        sceDensity (sceAcceptableSet (T n) (fun k ↦ X k ω) n) (fun k ↦ X k ω) n z)
      atTop (𝓝 (f z)) := by
  set μ := volume.withDensity fun x ↦ ENNReal.ofReal (f x)
  have _ : IsProbabilityMeasure μ := hmap ▸ inferInstance
  have hident_map : ∀ k, P.map (X k) = μ := fun k ↦ (hident k).map_eq.trans hmap
  have hae_f := ae_eq_sceFourierInv hf0 hf hφ
  have hsup :=
    tendsto_iSup_sceDensity_sub_fourierInv_ae hX hindep hident_map hφ hT_top hT_sqrt hT_sum
  filter_upwards [hsup] with ω hω
  filter_upwards [hae_f] with z hz
  exact tendsto_sceDensity_at_of_iSup hφ hz.symm hω

/-- **Pointwise almost sure consistency at continuity points** of the true density `f`. -/
theorem tendsto_sceDensity_ae_of_continuousAt {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} (hX : ∀ k, AEMeasurable (X k) P)
    (hindep : iIndepFun X P) (hident : ∀ k, IdentDistrib (X k) (X 0) P P) {f : ℝ → ℝ}
    (hf0 : ∀ x, 0 ≤ f x) (hf : Integrable f volume)
    (hmap : P.map (X 0) = volume.withDensity fun x ↦ ENNReal.ofReal (f x))
    (hφ : Integrable (charFun (volume.withDensity fun x ↦ ENNReal.ofReal (f x))) volume)
    {T : ℕ → ℝ} (hT_top : Tendsto T atTop atTop)
    (hT_sqrt : Tendsto (fun n : ℕ ↦ T n / Real.sqrt n) atTop (𝓝 0))
    (hT_sum : ∀ c : ℝ, 0 < c → Summable (fun n : ℕ ↦ Real.exp (-c * (n : ℝ) / ((T n) ^ 2 + 1)))) :
    ∀ᵐ ω ∂P, ∀ z : ℝ, ContinuousAt f z → Tendsto (fun n : ℕ ↦
        sceDensity (sceAcceptableSet (T n) (fun k ↦ X k ω) n) (fun k ↦ X k ω) n z)
      atTop (𝓝 (f z)) := by
  set μ := volume.withDensity fun x ↦ ENNReal.ofReal (f x)
  have _ : IsProbabilityMeasure μ := hmap ▸ inferInstance
  have hident_map : ∀ k, P.map (X k) = μ := fun k ↦ (hident k).map_eq.trans hmap
  have hsup :=
    tendsto_iSup_sceDensity_sub_fourierInv_ae hX hindep hident_map hφ hT_top hT_sqrt hT_sum
  filter_upwards [hsup] with ω hω z hz
  exact tendsto_sceDensity_at_of_iSup hφ (sceFourierInv_eq_of_continuousAt hf0 hf hφ hz) hω

/-- **Uniform almost sure consistency** of the self-consistent density estimator: when the true
probability density `f` is continuous on `ℝ` with integrable characteristic function,
`⨆ z : ℝ, |sceDensity (sceAcceptableSet (T n) ...) n z - f z| → 0` almost surely as `n → ∞`. -/
theorem tendsto_iSup_abs_sceDensity_sub_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} (hX : ∀ k, AEMeasurable (X k) P)
    (hindep : iIndepFun X P) (hident : ∀ k, IdentDistrib (X k) (X 0) P P) {f : ℝ → ℝ}
    (hf0 : ∀ x, 0 ≤ f x) (hf : Integrable f volume) (hf_cont : Continuous f)
    (hmap : P.map (X 0) = volume.withDensity fun x ↦ ENNReal.ofReal (f x))
    (hφ : Integrable (charFun (volume.withDensity fun x ↦ ENNReal.ofReal (f x))) volume)
    {T : ℕ → ℝ} (hT_top : Tendsto T atTop atTop)
    (hT_sqrt : Tendsto (fun n : ℕ ↦ T n / Real.sqrt n) atTop (𝓝 0))
    (hT_sum : ∀ c : ℝ, 0 < c → Summable (fun n : ℕ ↦ Real.exp (-c * (n : ℝ) / ((T n) ^ 2 + 1)))) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦
        ⨆ z : ℝ, |sceDensity (sceAcceptableSet (T n) (fun k ↦ X k ω) n)
          (fun k ↦ X k ω) n z - f z|)
      atTop (𝓝 0) := by
  set μ := volume.withDensity fun x ↦ ENNReal.ofReal (f x)
  have _ : IsProbabilityMeasure μ := hmap ▸ inferInstance
  have hident_map : ∀ k, P.map (X k) = μ := fun k ↦ (hident k).map_eq.trans hmap
  have hsup :=
    tendsto_iSup_sceDensity_sub_fourierInv_ae hX hindep hident_map hφ hT_top hT_sqrt hT_sum
  have heq : ∀ z : ℝ, f z = sceFourierInv μ z := fun z ↦
    (sceFourierInv_eq_of_continuousAt hf0 hf hφ hf_cont.continuousAt).symm
  simpa only [heq] using hsup

private lemma summable_exp_neg_div_quartic_root {c : ℝ} (hc : 0 < c) :
    Summable (fun n : ℕ ↦ Real.exp (-c * (n : ℝ) / (((n : ℝ) ^ (1 / 4 : ℝ)) ^ 2 + 1))) := by
  let T : ℕ → ℝ := fun n ↦ (n : ℝ) ^ (1 / 4 : ℝ)
  have h_dom : Summable (fun n : ℕ ↦ (((n : ℝ) + 1) ^ (-2 : ℝ))) := by
    have h1 : Summable (fun n : ℕ ↦ (((n + 1 : ℕ) : ℝ) ^ (2 : ℝ))⁻¹) :=
      ((Real.summable_nat_rpow_inv (p := 2)).mpr (by norm_num)).comp_injective Nat.succ_injective
    refine h1.congr fun n ↦ ?_
    rw [Nat.cast_add, Nat.cast_one, ← Real.rpow_neg (by positivity)]
  have h_lim : Tendsto (fun n : ℕ ↦
      Real.exp (-c * (n : ℝ) / ((T n) ^ 2 + 1)) / (((n : ℝ) + 1) ^ (-2 : ℝ))) atTop (𝓝 0) := by
    have h_pow : Tendsto (fun x : ℝ ↦ x ^ 4 * Real.exp (-((c / 2) * x))) atTop (𝓝 0) := by
      have ht := (tendsto_pow_mul_exp_neg_atTop_nhds_zero 4).comp
        (tendsto_const_mul_atTop_of_pos (half_pos hc) |>.mpr tendsto_id)
      have : Tendsto (fun x : ℝ ↦ (c / 2) ^ (-4 : ℤ) *
          (((c / 2) * x) ^ 4 * Real.exp (-((c / 2) * x)))) atTop (𝓝 0) := by
        simpa using ht.const_mul ((c / 2) ^ (-4 : ℤ))
      refine this.congr fun x ↦ ?_
      have hc0 : c / 2 ≠ 0 := (half_pos hc).ne'
      rw [mul_pow, zpow_neg]
      norm_cast
      field_simp [hc0]
    have h_sqrt_lim : Tendsto (fun n : ℕ ↦
        Real.sqrt n ^ 4 * Real.exp (-((c / 2) * Real.sqrt n))) atTop (𝓝 0) :=
      h_pow.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
    refine squeeze_zero' (Eventually.of_forall fun n ↦ ?_) ?_
      (by simpa using h_sqrt_lim.const_mul 4)
    · exact div_nonneg (Real.exp_pos _).le (by positivity)
    · filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      have hT2 : (T n) ^ 2 = Real.sqrt n := by
        dsimp only [T]
        rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le, Real.sqrt_eq_rpow]
        congr 1; norm_num
      have hT2_le : (T n) ^ 2 + 1 ≤ 2 * Real.sqrt n := by
        rw [hT2]
        linarith [Real.one_le_sqrt.mpr (Nat.one_le_cast.mpr hn)]
      have hexp_le : Real.exp (-c * (n : ℝ) / ((T n) ^ 2 + 1)) ≤
          Real.exp (-((c / 2) * Real.sqrt n)) := by
        refine Real.exp_le_exp.mpr ?_
        rw [show -c * (n : ℝ) / ((T n) ^ 2 + 1) = -(c * (n : ℝ) / ((T n) ^ 2 + 1)) by ring,
          neg_le_neg_iff, le_div_iff₀ (by positivity)]
        calc (c / 2) * Real.sqrt n * ((T n) ^ 2 + 1)
            ≤ (c / 2) * Real.sqrt n * (2 * Real.sqrt n) := by gcongr
          _ = c * (Real.sqrt n * Real.sqrt n) := by ring
          _ = c * (n : ℝ) := by rw [Real.mul_self_sqrt hn_pos.le]
      have hrhs_le : (((n : ℝ) + 1) ^ (-2 : ℝ))⁻¹ ≤ 4 * (Real.sqrt n) ^ 4 := by
        rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by positivity),
          Real.rpow_natCast, inv_inv]
        have h1 : (n : ℝ) + 1 ≤ 2 * (n : ℝ) := by
          linarith [(Nat.one_le_cast (α := ℝ)).mpr hn]
        have h2 : ((Real.sqrt n) ^ 4) = (n : ℝ) ^ 2 := by
          rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, Real.sq_sqrt hn_pos.le]
        rw [h2]
        nlinarith
      calc Real.exp (-c * (n : ℝ) / ((T n) ^ 2 + 1)) / (((n : ℝ) + 1) ^ (-2 : ℝ))
          = Real.exp (-c * (n : ℝ) / ((T n) ^ 2 + 1)) * ((((n : ℝ) + 1) ^ (-2 : ℝ))⁻¹) :=
            div_eq_mul_inv _ _
        _ ≤ Real.exp (-((c / 2) * Real.sqrt n)) * (4 * (Real.sqrt n) ^ 4) :=
            mul_le_mul hexp_le hrhs_le (by positivity) (by positivity)
        _ = 4 * (Real.sqrt n ^ 4 * Real.exp (-((c / 2) * Real.sqrt n))) := by ring
  obtain ⟨N : ℕ, hN⟩ := (Metric.tendsto_atTop.mp h_lim) 1 zero_lt_one
  rw [← summable_nat_add_iff N]
  refine Summable.of_nonneg_of_le (fun _ ↦ (Real.exp_pos _).le) (fun m ↦ ?_)
    (h_dom.comp_injective (add_left_injective N))
  have hm := hN (m + N) (Nat.le_add_left N m)
  rw [Real.dist_eq, sub_zero,
    abs_of_nonneg (div_nonneg (Real.exp_pos _).le (by positivity))] at hm
  exact (div_le_one (Real.rpow_pos_of_pos (by positivity) _)).mp hm.le

/-- **Uniform almost sure consistency for i.i.d. standard Gaussian samples**: on the infinite
product space `(ℕ → ℝ, Measure.infinitePi (fun _ ↦ gaussianReal 0 1))`, there exists an
admissible cutoff sequence `T` (explicitly `T n = (n : ℝ) ^ (1 / 4 : ℝ)`) for which the
self-consistent density estimator converges uniformly almost surely to `gaussianPDFReal 0 1`. -/
theorem exists_iid_gaussianReal_sce_uniform_consistency :
    ∃ (T : ℕ → ℝ),
      Tendsto T atTop atTop ∧
      Tendsto (fun n : ℕ ↦ T n / Real.sqrt n) atTop (𝓝 0) ∧
      (∀ c : ℝ, 0 < c → Summable (fun n : ℕ ↦ Real.exp (-c * (n : ℝ) / ((T n) ^ 2 + 1)))) ∧
      ∀ᵐ ω ∂(Measure.infinitePi (fun _ : ℕ ↦ gaussianReal 0 1)),
        Tendsto (fun n : ℕ ↦ ⨆ z : ℝ,
          |sceDensity (sceAcceptableSet (T n) ω n) ω n z - gaussianPDFReal 0 1 z|)
          atTop (𝓝 0) := by
  -- Step 1: Verify the cutoff growth and exponential summability conditions for `T n = n^(1/4)`.
  let T : ℕ → ℝ := fun n ↦ (n : ℝ) ^ (1 / 4 : ℝ)
  have hT_top : Tendsto T atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp tendsto_natCast_atTop_atTop
  have hT_sqrt : Tendsto (fun n : ℕ ↦ T n / Real.sqrt n) atTop (𝓝 0) := by
    have hlim : Tendsto (fun n : ℕ ↦ ((n : ℝ) ^ (-(1 / 4 : ℝ)))) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp tendsto_natCast_atTop_atTop
    refine hlim.congr' (eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩)
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    dsimp only [T]
    rw [Real.sqrt_eq_rpow, ← Real.rpow_sub hn_pos]
    congr 1; norm_num
  have hT_sum : ∀ c : ℝ, 0 < c →
      Summable (fun n : ℕ ↦ Real.exp (-c * (n : ℝ) / ((T n) ^ 2 + 1))) :=
    fun _ hc ↦ summable_exp_neg_div_quartic_root hc
  -- Step 2: Apply uniform consistency to the i.i.d. coordinate process on `Measure.infinitePi`.
  let P := Measure.infinitePi (fun _ : ℕ ↦ gaussianReal 0 1)
  have hP_prob : IsProbabilityMeasure P := inferInstance
  let X : ℕ → (ℕ → ℝ) → ℝ := fun k ω ↦ ω k
  have hX_meas : ∀ k, Measurable (X k) := fun k ↦ measurable_pi_apply k
  have hindep : iIndepFun X P := iIndepFun_infinitePi fun _ ↦ measurable_id
  have hident : ∀ k, IdentDistrib (X k) (X 0) P P := fun k ↦
    ⟨(hX_meas k).aemeasurable, (hX_meas 0).aemeasurable, by
      rw [Measure.infinitePi_map_eval, Measure.infinitePi_map_eval]⟩
  have hmap : P.map (X 0) = volume.withDensity fun x ↦ ENNReal.ofReal (gaussianPDFReal 0 1 x) := by
    rw [Measure.infinitePi_map_eval, gaussianReal_of_var_ne_zero 0 one_ne_zero]
    rfl
  have hφ : Integrable (charFun
      (volume.withDensity fun x ↦ ENNReal.ofReal (gaussianPDFReal 0 1 x))) volume := by
    have heq : (volume.withDensity fun x ↦ ENNReal.ofReal (gaussianPDFReal 0 1 x)) =
        gaussianReal 0 1 := (gaussianReal_of_var_ne_zero 0 one_ne_zero).symm
    rw [heq]
    have hchar : charFun (gaussianReal 0 1) = fun t : ℝ ↦
        Complex.exp (-(1 / 2 : ℝ) * (t : ℂ) ^ 2) := funext fun t ↦ by
      rw [charFun_gaussianReal]; congr 1; push_cast; ring
    rw [hchar]
    exact (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).norm.mono'
      (by fun_prop : Continuous fun t : ℝ ↦
        Complex.exp (-(1 / 2 : ℝ) * (t : ℂ) ^ 2)).aestronglyMeasurable
      (ae_of_all _ fun t ↦ by
        rw [show -(1 / 2 : ℝ) * (t : ℂ) ^ 2 = ((-(1 / 2 : ℝ) * t ^ 2 : ℝ) : ℂ) by push_cast; ring,
          Complex.norm_exp_ofReal, Real.norm_of_nonneg (Real.exp_pos _).le])
  have hcons := tendsto_iSup_abs_sceDensity_sub_ae (fun k ↦ (hX_meas k).aemeasurable) hindep hident
    (gaussianPDFReal_nonneg 0 1) (integrable_gaussianPDFReal 0 1)
    (by
      have : (gaussianPDFReal 0 1 : ℝ → ℝ) = fun x ↦
          (Real.sqrt (2 * Real.pi * 1))⁻¹ * Real.exp (-x ^ 2 / 2) := funext fun x ↦ by
        simp [gaussianPDFReal_def]
      rw [this]; fun_prop)
    hmap hφ hT_top hT_sqrt hT_sum
  exact ⟨T, hT_top, hT_sqrt, hT_sum, hcons⟩

end Consistency

end ProbabilityTheory

/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.MarkovProcess.BakryEmeryPoincare
public import Mathlib.MeasureTheory.Measure.TotalVariation.Defs
public import TauCeti.Analysis.Semigroups.BoundedGenerator.Basic

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.Semigroups.Generator.Invariance
import TauCeti.Analysis.Semigroups.Generator.OrbitDerivative
import TauCeti.MeasureTheory.Measure.TotalVariation.Basic

/-!
# Spectral-Gap Mixing, Bakry–Émery Curvature–Gap, and Entropy Dissipation

Functional-analytic theory of total-variation mixing, Bakry–Émery curvature-dimension spectral gap
lower bounds, and entropy dissipation along symmetric Markov $C_0$-semigroups on $L^2(\mu)$,
building on `PaperLib.Probability.MarkovProcess.BakryEmeryPoincare`:

1. Spectral-gap total-variation mixing bound (`tv_withDensity_le_of_isSpectralGap`).
2. Bakry–Émery $\lambda \ge \kappa$ spectral-gap theorem (`isSpectralGap_of_cdPos_of_tendsto`).
3. Entropy dissipation along semigroup trajectories (`entropy_realOperator_antitone`,
   `entropy_realOperator_rightContinuous`, `limsup_slope_left_entropy_realOperator_le`,
   `logRealLp`, `coeFn_logRealLp`, `logRealLp_zero`, `logRealLp_one`,
   `hasDerivAt_entropy_realOperator`).
4. Non-vacuous witness: symmetric two-state Markov semigroup on `Bool` (`Measure.fairCoinBool`)
   realizing $CD(2, \infty)$, exact optimal spectral gap $\lambda_2 = 2$, and counterexample
   showing the initial-variance term cannot be omitted in local Poincaré (`boolFlipGen`,
   `boolFlipSemigroup`, `cd_boolFlipSemigroup`, `isSpectralGap_boolFlipSemigroup`,
   `l2SpectralGap_boolFlipSemigroup`,
   `not_variance_le_two_mul_integral_l2CarreDuChamp_of_cdZero_boolFlipSemigroup`).

## Main declarations

* `ProbabilityTheory.tv_withDensity_le_of_isSpectralGap`.
* `ProbabilityTheory.isSpectralGap_of_cdPos_of_tendsto`.
* `ProbabilityTheory.entropy_realOperator_antitone`,
  `ProbabilityTheory.entropy_realOperator_rightContinuous`,
  `ProbabilityTheory.limsup_slope_left_entropy_realOperator_le`,
  `ProbabilityTheory.logRealLp`, `ProbabilityTheory.coeFn_logRealLp`,
  `ProbabilityTheory.logRealLp_zero`, `ProbabilityTheory.logRealLp_one`,
  `ProbabilityTheory.hasDerivAt_entropy_realOperator`.
* `ProbabilityTheory.boolFlipGen`,
  `ProbabilityTheory.boolFlipGen_const`, `ProbabilityTheory.boolFlipGen_sq`,
  `ProbabilityTheory.boolFlipSemigroup`, `ProbabilityTheory.boolFlipSemigroup_const`,
  `ProbabilityTheory.boolFlipSemigroup_generator_apply`,
  `ProbabilityTheory.boolFlipSemigroup_realOperator_apply`,
  `ProbabilityTheory.isSelfAdjointSemigroup_boolFlipSemigroup`,
  `ProbabilityTheory.isMarkovL2Semigroup_boolFlipSemigroup`,
  `ProbabilityTheory.l2CarreDuChamp_boolFlipSemigroup`, `ProbabilityTheory.cd_boolFlipSemigroup`,
  `ProbabilityTheory.isSpectralGap_boolFlipSemigroup`,
  `ProbabilityTheory.not_isSpectralGap_boolFlipSemigroup_three`,
  `ProbabilityTheory.l2SpectralGap_boolFlipSemigroup`,
  `ProbabilityTheory.not_variance_le_two_mul_integral_l2CarreDuChamp_of_cdZero_boolFlipSemigroup`.

## References

* Justin Salez, *Cutoff for non-negatively curved diffusions*, arXiv:2501.01304 (2025) (source
  licensed under CC BY 4.0).
-/

public section

open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal InnerProductSpace ProbabilityTheory

namespace ProbabilityTheory

/-! ### 1. Spectral-gap total-variation mixing bound -/

section SpectralGapMixing

variable {E : Type*} [MeasurableSpace E] {μ : Measure E}

private lemma coeFn_lpConst (μ : Measure E) [IsFiniteMeasure μ] (c : ℝ) :
    (Lp.const 2 μ c : E → ℝ) =ᵐ[μ] fun _ ↦ c :=
  Lp.coeFn_const 2 μ c

private lemma lpConst_smul (μ : Measure E) [IsFiniteMeasure μ] (a c : ℝ) :
    Lp.const 2 μ (a * c) = a • Lp.const 2 μ c := by
  ext1
  filter_upwards [coeFn_lpConst μ (a * c), Lp.coeFn_smul a (Lp.const 2 μ c),
    coeFn_lpConst μ c] with x h1 h2 h3
  rw [h1, h2, Pi.smul_apply, smul_eq_mul, h3]

private lemma lpConst_eq_smul_one (μ : Measure E) [IsFiniteMeasure μ] (c : ℝ) :
    Lp.const 2 μ c = c • Lp.const 2 μ (1 : ℝ) := by
  simpa only [mul_one] using lpConst_smul μ c 1

private lemma continuous_lpConst (μ : Measure E) [IsFiniteMeasure μ] :
    Continuous (Lp.const 2 μ : ℝ → Lp ℝ 2 μ) := by
  have heq : (Lp.const 2 μ : ℝ → Lp ℝ 2 μ) = fun c ↦ c • Lp.const 2 μ (1 : ℝ) :=
    funext fun c ↦ lpConst_eq_smul_one μ c
  rw [heq]; exact continuous_id.smul continuous_const

private lemma inner_lpConst_left (μ : Measure E) [IsFiniteMeasure μ] (c : ℝ) (f : Lp ℝ 2 μ) :
    ⟪Lp.const 2 μ c, f⟫_ℝ = c * ∫ x, f x ∂μ := by
  rw [L2.inner_def, ← integral_const_mul]
  exact integral_congr_ae ((coeFn_lpConst μ c).mono fun _ hx ↦ by
    dsimp only at hx ⊢; rw [hx, RCLike.inner_apply, conj_trivial, mul_comm])

private lemma norm_sq_eq_integral_sq (u : Lp ℝ 2 μ) :
    ‖u‖ ^ 2 = ∫ x, u x ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  exact integral_congr_ae (ae_of_all _ fun _ ↦ by
    dsimp only; rw [RCLike.inner_apply, conj_trivial, sq])

private lemma norm_abs_lp2 (u : Lp ℝ 2 μ) :
    ‖(|u| : Lp ℝ 2 μ)‖ = ‖u‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_eq_integral_sq,
    norm_sq_eq_integral_sq]
  exact integral_congr_ae ((Lp.coeFn_abs u).mono fun _ hx ↦ by
    dsimp only at hx ⊢; rw [hx, sq_abs])

private lemma norm_lpConst_sq (μ : Measure E) [IsProbabilityMeasure μ] (c : ℝ) :
    ‖Lp.const 2 μ c‖ ^ 2 = c ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_lpConst_left,
    integral_congr_ae (coeFn_lpConst μ c), integral_const, probReal_univ, smul_eq_mul,
    one_mul, sq]

private lemma integrable_of_lp2 (μ : Measure E) [IsFiniteMeasure μ] (f : Lp ℝ 2 μ) :
    Integrable (f : E → ℝ) μ :=
  memLp_one_iff_integrable.mp ((Lp.memLp f).mono_exponent (by norm_num))

private lemma integrable_mul_lp2 (f g : Lp ℝ 2 μ) :
    Integrable (fun x ↦ f x * g x) μ :=
  (Lp.memLp f).integrable_mul (Lp.memLp g)

private lemma inner_lp2_eq_integral_mul (u v : Lp ℝ 2 μ) :
    ⟪u, v⟫_ℝ = ∫ x, u x * v x ∂μ := by
  rw [L2.inner_def]
  exact integral_congr_ae (ae_of_all _ fun _ ↦ by
    dsimp only; rw [RCLike.inner_apply, conj_trivial, mul_comm])

private lemma integral_sub_lpConst_eq_zero (μ : Measure E) [IsProbabilityMeasure μ]
    (g : Lp ℝ 2 μ) : ∫ x, (g - Lp.const 2 μ (∫ y, g y ∂μ)) x ∂μ = 0 := by
  rw [integral_congr_ae (Lp.coeFn_sub g _)]
  change ∫ x, g x - Lp.const 2 μ (∫ y, g y ∂μ) x ∂μ = 0
  rw [integral_sub (integrable_of_lp2 μ g) (integrable_of_lp2 μ _),
    integral_congr_ae (coeFn_lpConst μ _), integral_const, probReal_univ, smul_eq_mul,
    one_mul, sub_self]

private lemma norm_sub_lpConst_sq (μ : Measure E) [IsProbabilityMeasure μ] (g : Lp ℝ 2 μ) :
    ‖g - Lp.const 2 μ (∫ x, g x ∂μ)‖ ^ 2 = ‖g‖ ^ 2 - (∫ x, g x ∂μ) ^ 2 := by
  set c := ∫ x, g x ∂μ
  rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
    real_inner_self_eq_norm_sq, real_inner_comm (Lp.const 2 μ c) g, inner_lpConst_left,
    real_inner_self_eq_norm_sq, norm_lpConst_sq]
  ring

private lemma neg_exp_neg_one_le_mul_log {x : ℝ} (hx : 0 ≤ x) :
    -Real.exp (-1) ≤ x * Real.log x := by
  rcases hx.eq_or_lt with rfl | hx_pos
  · simp [Real.exp_nonneg]
  · have hlog := Real.one_sub_inv_le_log_of_pos (mul_pos (Real.exp_pos 1) hx_pos)
    rw [Real.log_mul (Real.exp_ne_zero 1) hx_pos.ne', Real.log_exp] at hlog
    have he : (Real.exp 1 * x)⁻¹ = Real.exp (-1) / x := by
      rw [Real.exp_neg, div_eq_mul_inv, mul_inv]
    rw [he] at hlog
    have hlog' : -Real.exp (-1) / x ≤ Real.log x := by rw [neg_div]; linarith
    simpa only [mul_div_cancel₀ _ hx_pos.ne'] using mul_le_mul_of_nonneg_left hlog' hx_pos.le

private lemma one_div_exp_one_lt_half : Real.exp (-1) < 1 / 2 := by
  have he : (5 / 2 : ℝ) ≤ Real.exp 1 := by
    have hs := Real.sum_le_exp_of_nonneg (zero_le_one : (0 : ℝ) ≤ 1) 3
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one,
      Nat.factorial_two, Nat.cast_ofNat] at hs
    linarith
  rw [Real.exp_neg, inv_eq_one_div, div_lt_div_iff₀ (by positivity) two_pos]; linarith

private lemma tv_withDensity_le_half_integral_abs_sub_one [IsProbabilityMeasure μ]
    {f : E → ℝ} (hf_int : Integrable f μ) (hf_nn : 0 ≤ᵐ[μ] f) (hf1 : ∫ x, f x ∂μ = 1) :
    (1 / 2 : ℝ) * tvDist (μ.withDensity (fun x ↦ ENNReal.ofReal (f x))) μ ≤
      (1 / 2 : ℝ) * ∫ x, |f x - 1| ∂μ := by
  let ν : Measure E := μ.withDensity (fun x ↦ ENNReal.ofReal (f x))
  have hν_univ : ν Set.univ = 1 := by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hf_int hf_nn, hf1, ENNReal.ofReal_one]
  have : IsProbabilityMeasure ν := ⟨hν_univ⟩
  have hint_abs : Integrable (fun x ↦ |f x - 1|) μ := (hf_int.sub (integrable_const 1)).abs
  have hbound : ∀ A : Set E, MeasurableSet A →
      ν A ≤ μ A + ENNReal.ofReal ((1 / 2 : ℝ) * ∫ x, |f x - 1| ∂μ) := fun A hA ↦ by
    have hνA : ν A = ENNReal.ofReal (∫ x in A, f x ∂μ) := by
      rw [withDensity_apply _ hA, ← ofReal_integral_eq_lintegral_ofReal hf_int.integrableOn
        (ae_restrict_of_ae hf_nn)]
    have hμA : μ A = ENNReal.ofReal (∫ x in A, (1 : ℝ) ∂μ) := by simp [measureReal_def]
    have hint_diff : ∫ x in A, (f x - 1) ∂μ ≤ (1 / 2 : ℝ) * ∫ x, |f x - 1| ∂μ := by
      have h0 : ∫ x, (f x - 1) ∂μ = 0 := by
        have hs := integral_sub hf_int (integrable_const (1 : ℝ))
        rw [hs, hf1, integral_const, probReal_univ, smul_eq_mul, one_mul, sub_self]
      have hcompl : ∫ x in A, (f x - 1) ∂μ + ∫ x in Aᶜ, (f x - 1) ∂μ = 0 := by
        have hc := integral_add_compl hA (hf_int.sub (integrable_const (1 : ℝ)))
        simp only [Pi.sub_apply] at hc; linarith
      have h1 : ∫ x in A, (f x - 1) ∂μ ≤ ∫ x in A, |f x - 1| ∂μ :=
        integral_mono (hf_int.sub (integrable_const 1)).integrableOn hint_abs.integrableOn
          fun _ ↦ le_abs_self _
      have h2 : ∫ x in A, (f x - 1) ∂μ ≤ ∫ x in Aᶜ, |f x - 1| ∂μ := by
        have heq : ∫ x in A, (f x - 1) ∂μ = ∫ x in Aᶜ, (1 - f x) ∂μ := by
          have hn : ∫ x in Aᶜ, (1 - f x) ∂μ = -∫ x in Aᶜ, (f x - 1) ∂μ := by
            rw [← integral_neg]; congr 1; ext x; ring
          linarith
        rw [heq]
        refine integral_mono ((integrable_const 1).sub hf_int).integrableOn hint_abs.integrableOn
          fun x ↦ by rw [abs_sub_comm]; exact le_abs_self _
      have hsum := add_le_add h1 h2; rw [integral_add_compl hA hint_abs] at hsum; linarith
    rw [hνA, hμA, ← ENNReal.ofReal_add (integral_nonneg fun _ ↦ zero_le_one)
      (mul_nonneg (by norm_num) (integral_nonneg fun _ ↦ abs_nonneg _))]
    refine ENNReal.ofReal_le_ofReal ?_
    have hsub : ∫ x in A, (f x - 1) ∂μ = (∫ x in A, f x ∂μ) - ∫ x in A, (1 : ℝ) ∂μ :=
      integral_sub hf_int.integrableOn (integrable_const (1 : ℝ)).integrableOn
    linarith
  have hetv := (etvDist_le_two_mul_iff (by rw [hν_univ, measure_univ])).mpr hbound
  have htv : tvDist ν μ ≤ ∫ x, |f x - 1| ∂μ := by
    rw [tvDist, ← ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun _ ↦ abs_nonneg _),
      ENNReal.ofReal_toReal (etvDist_ne_top ν μ)]
    calc etvDist ν μ ≤ 2 * ENNReal.ofReal ((1 / 2 : ℝ) * ∫ x, |f x - 1| ∂μ) := hetv
      _ = ENNReal.ofReal 2 * ENNReal.ofReal ((1 / 2 : ℝ) * ∫ x, |f x - 1| ∂μ) := by simp
      _ = ENNReal.ofReal (∫ x, |f x - 1| ∂μ) := by
        rw [← ENNReal.ofReal_mul zero_le_two]; congr 1; ring
  linarith

/-- **Spectral-gap total-variation mixing-time bound**. -/
theorem tv_withDensity_le_of_isSpectralGap [IsProbabilityMeasure μ]
    {P : TauCeti.Semigroups.StronglyContinuousSemigroup (Lp ℝ 2 μ)}
    (hS : IsSelfAdjointSemigroup P) (hM : IsMarkovL2Semigroup P)
    {lam : ℝ} (hlam_pos : 0 < lam) (hgap : IsSpectralGap P lam)
    {f₀ : Lp ℝ 2 μ} (hf₀_nn : 0 ≤ᵐ[μ] f₀) (hf₀_int : ∫ x, f₀ x ∂μ = 1)
    (hf₀_log : Integrable (fun x ↦ f₀ x * Real.log (f₀ x)) μ)
    {ε : ℝ} (hε : ε ∈ Set.Ioo 0 1) :
    let t := (1 + ∫ x, f₀ x * Real.log (f₀ x) ∂μ) / (lam * ε)
    (1 / 2 : ℝ) * tvDist (μ.withDensity (fun x ↦ ENNReal.ofReal (P.realOperator t f₀ x))) μ ≤
      ε := by
  intro t
  set Ent := ∫ x, f₀ x * Real.log (f₀ x) ∂μ
  have hEnt_nn : 0 ≤ Ent := by
    rw [← show μ.entropy f₀ = Ent by
      rw [Measure.entropy_def, hf₀_int, Real.log_one, mul_zero, sub_zero]]
    exact Measure.entropy_nonneg μ hf₀_nn (integrable_of_lp2 μ f₀) hf₀_log
  have hε_pos : 0 < ε := hε.1
  set a := (1 + Ent) / (2 * ε)
  have ha_pos : 0 < a := by positivity
  set M := Real.exp (2 * a)
  have hM_pos : 0 < M := Real.exp_pos (2 * a)
  have hlamt : lam * t = 2 * a := by
    change lam * ((1 + Ent) / (lam * ε)) = 2 * ((1 + Ent) / (2 * ε))
    field_simp [hlam_pos.ne', hε_pos.ne']
  have hg_mem : MemLp (fun x ↦ min (f₀ x) M) 2 μ :=
    (Lp.memLp f₀).of_le_mul ((continuous_id.min continuous_const).comp_aestronglyMeasurable
      (Lp.aestronglyMeasurable f₀)) (c := 1) (hf₀_nn.mono fun x hx ↦ by
        rw [one_mul, Real.norm_of_nonneg (le_min hx hM_pos.le), Real.norm_of_nonneg hx]
        exact min_le_left _ _)
  set g : Lp ℝ 2 μ := hg_mem.toLp (fun x ↦ min (f₀ x) M)
  set h : Lp ℝ 2 μ := f₀ - g
  have hg_nn : 0 ≤ᵐ[μ] g := by
    filter_upwards [hf₀_nn, hg_mem.coeFn_toLp] with x hfx hgx
    rw [Pi.zero_apply, hgx]; exact le_min hfx hM_pos.le
  have hg_le_f₀ : (g : E → ℝ) ≤ᵐ[μ] f₀ := hg_mem.coeFn_toLp.mono fun _ hgx ↦ hgx ▸ min_le_left _ _
  have hh_nn : 0 ≤ᵐ[μ] h := by
    filter_upwards [Lp.coeFn_sub f₀ g, hg_le_f₀] with x hx hle
    rw [Pi.zero_apply, hx, Pi.sub_apply]; exact sub_nonneg.mpr hle
  set c := ∫ x, g x ∂μ
  have hc_le_one : c ≤ 1 := by
    rw [← hf₀_int]
    exact integral_mono_ae (integrable_of_lp2 μ g) (integrable_of_lp2 μ f₀) hg_le_f₀
  have hh_int : ∫ x, h x ∂μ = 1 - c := by
    rw [integral_congr_ae (Lp.coeFn_sub f₀ g)]
    change ∫ x, f₀ x - g x ∂μ = 1 - c
    rw [integral_sub (integrable_of_lp2 μ f₀) (integrable_of_lp2 μ g), hf₀_int]
  set f_t := P.realOperator t f₀
  have htv_le := tv_withDensity_le_half_integral_abs_sub_one (integrable_of_lp2 μ f_t)
    (hM.realOperator_nonneg t hf₀_nn) ((integral_realOperator_eq hS hM t f₀).trans hf₀_int)
  have hf_t_eq : f_t = P.realOperator t g + P.realOperator t h := by
    dsimp only [f_t]; rw [show f₀ = g + h by simp [h], map_add]
  have htri : ∫ x, |f_t x - 1| ∂μ ≤ ∫ x, |P.realOperator t g x - c| ∂μ + 2 * (1 - c) := by
    have hpt : (fun x ↦ |f_t x - 1|) ≤ᵐ[μ]
        fun x ↦ |P.realOperator t g x - c| + |P.realOperator t h x| + (1 - c) := by
      filter_upwards [show (f_t : E → ℝ) =ᵐ[μ]
          fun x ↦ P.realOperator t g x + P.realOperator t h x by
        rw [hf_t_eq]; exact Lp.coeFn_add _ _] with x hx
      rw [hx, show P.realOperator t g x + P.realOperator t h x - 1 =
        (P.realOperator t g x - c) + (P.realOperator t h x - (1 - c)) by ring]
      calc |(P.realOperator t g x - c) + (P.realOperator t h x - (1 - c))|
          ≤ |P.realOperator t g x - c| + |P.realOperator t h x - (1 - c)| := abs_add_le _ _
        _ ≤ |P.realOperator t g x - c| + (|P.realOperator t h x| + |1 - c|) := by
          gcongr; exact abs_sub _ _
        _ = |P.realOperator t g x - c| + |P.realOperator t h x| + (1 - c) := by
          rw [abs_of_nonneg (sub_nonneg.mpr hc_le_one)]; ring
    have hiA : Integrable (fun x ↦ |P.realOperator t g x - c|) μ :=
      ((integrable_of_lp2 μ (P.realOperator t g)).sub (integrable_const c (μ := μ))).abs
    have hiB := (integrable_of_lp2 μ (P.realOperator t h)).abs
    have hiC : Integrable (fun _ : E ↦ 1 - c) μ := integrable_const (1 - c : ℝ)
    have hiAB : Integrable (fun x ↦ |P.realOperator t g x - c| + |P.realOperator t h x|) μ :=
      hiA.add hiB
    have hiL : Integrable (fun x ↦ |f_t x - 1|) μ :=
      ((integrable_of_lp2 μ f_t).sub (integrable_const 1)).abs
    have hint := integral_mono_ae hiL (hiAB.add hiC) hpt
    simp only [Pi.add_apply] at hint
    rw [integral_add hiAB hiC, integral_add hiA hiB, integral_const,
      probReal_univ, smul_eq_mul, one_mul] at hint
    have hPh_abs : ∫ x, |P.realOperator t h x| ∂μ = 1 - c := by
      rw [integral_congr_ae ((hM.realOperator_nonneg t hh_nn).mono fun x hx ↦ abs_of_nonneg hx),
        integral_realOperator_eq hS hM t h, hh_int]
    linarith
  have hterm1 : ∫ x, |P.realOperator t g x - c| ∂μ ≤ Real.exp (-a) := by
    have hcs : ∫ x, |P.realOperator t g x - c| ∂μ ≤ ‖P.realOperator t (g - Lp.const 2 μ c)‖ := by
      have heq : ∫ x, |P.realOperator t g x - c| ∂μ =
          ⟪Lp.const 2 μ (1 : ℝ), |(P.realOperator t (g - Lp.const 2 μ c) : Lp ℝ 2 μ)|⟫_ℝ := by
        rw [inner_lpConst_left, one_mul, map_sub, hM.realOperator_const t c]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_abs (P.realOperator t g - Lp.const 2 μ c),
          Lp.coeFn_sub (P.realOperator t g) (Lp.const 2 μ c), coeFn_lpConst μ c] with x ha hs hc
        rw [ha, hs, Pi.sub_apply, hc]
      rw [heq]
      have hle := real_inner_le_norm (Lp.const 2 μ (1 : ℝ))
        |(P.realOperator t (g - Lp.const 2 μ c) : Lp ℝ 2 μ)|
      have hn1 : ‖Lp.const 2 μ (1 : ℝ)‖ = 1 := by
        rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, norm_lpConst_sq, one_pow]
      rwa [hn1, norm_abs_lp2, one_mul] at hle
    have hgap_app : ‖P.realOperator t (g - Lp.const 2 μ c)‖ ≤
        Real.exp (-lam * t) * ‖g - Lp.const 2 μ c‖ := by
      have hg' := hgap.2 (g - Lp.const 2 μ c) (integral_sub_lpConst_eq_zero μ g) t.toNNReal
      rwa [← P.realOperator_coe, Real.coe_toNNReal t (by positivity)] at hg'
    have hg_var : ‖g - Lp.const 2 μ c‖ ≤ Real.exp a := by
      have hsq : ‖g - Lp.const 2 μ c‖ ^ 2 ≤ M := by
        rw [norm_sub_lpConst_sq, norm_sq_eq_integral_sq]
        have hle_M : ∫ x, g x ^ 2 ∂μ ≤ M := calc
          ∫ x, g x ^ 2 ∂μ ≤ ∫ x, M * g x ∂μ :=
            integral_mono_ae (Lp.memLp g).integrable_sq ((integrable_of_lp2 μ g).const_mul M)
              (by filter_upwards [hg_nn, hg_mem.coeFn_toLp] with x hx0 hgx
                  rw [Pi.zero_apply] at hx0
                  rw [hgx, sq]; exact mul_le_mul_of_nonneg_right (min_le_right _ _) (by linarith))
          _ = M * c := integral_const_mul M _
          _ ≤ M * 1 := mul_le_mul_of_nonneg_left hc_le_one hM_pos.le
          _ = M := mul_one M
        linarith [sq_nonneg c]
      rw [show M = (Real.exp a) ^ 2 by
        dsimp only [M]; rw [← Real.exp_natCast_mul, show (2 : ℕ) * a = 2 * a by norm_num]] at hsq
      exact (sq_le_sq₀ (norm_nonneg _) (Real.exp_nonneg a)).mp hsq
    calc ∫ x, |P.realOperator t g x - c| ∂μ ≤ ‖P.realOperator t (g - Lp.const 2 μ c)‖ := hcs
      _ ≤ Real.exp (-lam * t) * ‖g - Lp.const 2 μ c‖ := hgap_app
      _ ≤ Real.exp (-lam * t) * Real.exp a := mul_le_mul_of_nonneg_left hg_var (Real.exp_nonneg _)
      _ = Real.exp (-a) := by
        rw [← Real.exp_add, show -lam * t = -(lam * t) by ring, hlamt,
          show -(2 * a) + a = -a by ring]
  have hterm2 : 1 - c ≤ (Ent + Real.exp (-1)) / (2 * a) := by
    rw [← hh_int, le_div_iff₀ (by positivity)]
    have hpt : (fun x ↦ 2 * a * h x) ≤ᵐ[μ] fun x ↦ f₀ x * Real.log (f₀ x) + Real.exp (-1) := by
      filter_upwards [Lp.coeFn_sub f₀ g, hg_mem.coeFn_toLp, hf₀_nn] with x h1 h2 hfx
      rw [h1, Pi.sub_apply, h2]
      by_cases hxM : f₀ x ≤ M
      · rw [min_eq_left hxM, sub_self, mul_zero]; linarith [neg_exp_neg_one_le_mul_log hfx]
      · push Not at hxM
        rw [min_eq_right hxM.le]
        have hlog_ge : 2 * a ≤ Real.log (f₀ x) := by
          rw [← Real.log_exp (2 * a)]; exact Real.log_le_log hM_pos hxM.le
        have h1' : 2 * a * (f₀ x - M) ≤ 2 * a * f₀ x := by nlinarith [hM_pos.le, ha_pos.le]
        have h2' : 2 * a * f₀ x ≤ f₀ x * Real.log (f₀ x) := by
          rw [mul_comm (2 * a) (f₀ x)]; exact mul_le_mul_of_nonneg_left hlog_ge hfx
        linarith [Real.exp_nonneg (-1)]
    have hint := integral_mono_ae ((integrable_of_lp2 μ h).const_mul (2 * a))
      (hf₀_log.add (integrable_const _)) hpt
    simp only [Pi.add_apply] at hint
    rw [integral_const_mul, integral_add hf₀_log (integrable_const (Real.exp (-1))),
      integral_const, probReal_univ, smul_eq_mul, one_mul] at hint
    linarith
  have hterm1' : (1 / 2 : ℝ) * Real.exp (-a) ≤ (1 - Real.exp (-1)) / (2 * a) := by
    have ha_le : a ≤ Real.exp (a - 1) := by linarith [Real.add_one_le_exp (a - 1)]
    have h_ae : a * Real.exp (-a) ≤ Real.exp (-1) := by
      rw [Real.exp_sub, le_div_iff₀ (Real.exp_pos 1)] at ha_le
      calc a * Real.exp (-a) = (a * Real.exp 1) * Real.exp (-a) * Real.exp (-1) := by
            rw [mul_assoc, mul_comm (Real.exp (-a)), ← mul_assoc, mul_assoc a, ← Real.exp_add]; simp
        _ ≤ Real.exp a * Real.exp (-a) * Real.exp (-1) := by gcongr
        _ = Real.exp (-1) := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
    rw [le_div_iff₀ (by positivity)]
    linarith [h_ae, one_div_exp_one_lt_half]
  calc (1 / 2 : ℝ) * tvDist (μ.withDensity (fun x ↦ ENNReal.ofReal (P.realOperator t f₀ x))) μ
      ≤ (1 / 2 : ℝ) * ∫ x, |f_t x - 1| ∂μ := htv_le
    _ ≤ (1 / 2 : ℝ) * (∫ x, |P.realOperator t g x - c| ∂μ + 2 * (1 - c)) := by gcongr
    _ = (1 / 2 : ℝ) * ∫ x, |P.realOperator t g x - c| ∂μ + (1 - c) := by ring
    _ ≤ (1 / 2 : ℝ) * Real.exp (-a) + (Ent + Real.exp (-1)) / (2 * a) := by gcongr
    _ ≤ (1 - Real.exp (-1)) / (2 * a) + (Ent + Real.exp (-1)) / (2 * a) := by gcongr
    _ = (1 + Ent) / (2 * a) := by ring
    _ = ε := by rw [show a = (1 + Ent) / (2 * ε) from rfl]; field_simp [hε_pos.ne']

end SpectralGapMixing

/-! ### 2. Bakry–Émery $\lambda \ge \kappa$ spectral-gap theorem -/

section BakryEmerySpectralGap

variable {E : Type*} [MeasurableSpace E] {μ : Measure E}

private lemma lpConst_mem_domain_and_generator_zero [IsFiniteMeasure μ]
    {P : TauCeti.Semigroups.StronglyContinuousSemigroup (Lp ℝ 2 μ)}
    (hM : IsMarkovL2Semigroup P) (c : ℝ) :
    ∃ hc : Lp.const 2 μ c ∈ P.domain,
      (P.generator ⟨Lp.const 2 μ c, P.generator_domain.symm ▸ hc⟩ : Lp ℝ 2 μ) = 0 := by
  have ht : Tendsto (fun t : ℝ ↦ (1 / t) • (P.realOperator t (Lp.const 2 μ c) - Lp.const 2 μ c))
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) := by
    simp_rw [hM.realOperator_const, sub_self, smul_zero]; exact tendsto_const_nhds
  have hc := (P.mem_domain_iff_tendsto (Lp.const 2 μ c)).mpr ⟨0, ht⟩
  exact ⟨hc, P.generator_eq_of_tendsto hc ht⟩

private lemma hasDerivAt_norm_sq_realOperator
    (P : TauCeti.Semigroups.StronglyContinuousSemigroup (Lp ℝ 2 μ))
    {u : Lp ℝ 2 μ} (hu : u ∈ P.domain) {s : ℝ} (hs : 0 < s) :
    HasDerivAt (fun r : ℝ ↦ ‖P.realOperator r u‖ ^ 2)
      (2 * ⟪P.realOperator s u, (P.generator ⟨P.realOperator s u,
        P.generator_domain.symm ▸ P.realOperator_mem_domain hu⟩ : Lp ℝ 2 μ)⟫_ℝ) s := by
  set Lps : Lp ℝ 2 μ := P.generator ⟨P.realOperator s u,
    P.generator_domain.symm ▸ P.realOperator_mem_domain hu⟩
  have hd := hasDerivAt_iff_tendsto_slope.mp
    ((P.realOperator_hasDerivWithinAt_Ici ⟨u, hu⟩ hs.le).hasDerivAt (Ici_mem_nhds hs))
  have hc : Tendsto (fun r : ℝ ↦ P.realOperator r u) (nhdsWithin s {s}ᶜ)
      (𝓝 (P.realOperator s u)) :=
    ((P.continuous_realOperator_apply u).continuousAt.tendsto).mono_left nhdsWithin_le_nhds
  have ht1 : Tendsto (fun r : ℝ ↦ ⟪(r - s)⁻¹ • (P.realOperator r u - P.realOperator s u),
      P.realOperator r u⟫_ℝ) (nhdsWithin s {s}ᶜ) (𝓝 ⟪P.realOperator s u, Lps⟫_ℝ) := by
    rw [real_inner_comm]
    exact (hd.congr fun r ↦ slope_def_module _ _ _).inner hc
  have ht2 : Tendsto (fun r : ℝ ↦ ⟪P.realOperator s u,
      (r - s)⁻¹ • (P.realOperator r u - P.realOperator s u)⟫_ℝ) (nhdsWithin s {s}ᶜ)
      (𝓝 ⟪P.realOperator s u, Lps⟫_ℝ) :=
    tendsto_const_nhds.inner (hd.congr fun r ↦ slope_def_module _ _ _)
  rw [hasDerivAt_iff_tendsto_slope, two_mul]
  refine (ht1.add ht2).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r _
  rw [slope_def_field, div_eq_mul_inv, mul_comm,
    show ‖P.realOperator r u‖ ^ 2 - ‖P.realOperator s u‖ ^ 2 =
      ⟪P.realOperator r u - P.realOperator s u, P.realOperator r u⟫_ℝ +
        ⟪P.realOperator s u, P.realOperator r u - P.realOperator s u⟫_ℝ by
      rw [inner_sub_left, inner_sub_right, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
      ring,
    mul_add, ← real_inner_smul_left, ← real_inner_smul_right]

/-- **Bakry–Émery $\lambda \ge \kappa$ spectral-gap theorem**. -/
theorem isSpectralGap_of_cdPos_of_tendsto [IsProbabilityMeasure μ]
    {P : TauCeti.Semigroups.StronglyContinuousSemigroup (Lp ℝ 2 μ)}
    (hS : IsSelfAdjointSemigroup P) (hM : IsMarkovL2Semigroup P)
    {κ : ℝ} (hκ : 0 < κ) (C : Set (Lp ℝ 2 μ)) (hC_dense : Dense C)
    (hC_inv : ∀ s : ℝ≥0, ∀ g ∈ C, P s g ∈ C)
    (hC_dom : ∀ g ∈ C, g ∈ P.domain ∧ ∃ h ∈ P.domain, (h : E → ℝ) =ᵐ[μ] fun x ↦ g x ^ 2)
    (hC_cd : ∀ g ∈ C, ∀ s : ℝ≥0,
      l2CarreDuChamp P (P s g) (P s g) ≤ᵐ[μ]
        fun x ↦ Real.exp (-2 * κ * (s : ℝ)) * markovL1Op P s (l2CarreDuChampLp P g g) x)
    (hC_erg : ∀ g ∈ C,
      Tendsto (fun t : ℝ ↦ P.realOperator t g) atTop (𝓝 (Lp.const 2 μ (∫ x, g x ∂μ)))) :
    IsSpectralGap P κ := by
  have hpoincare : ∀ g, (hgC : g ∈ C) → ‖g - Lp.const 2 μ (∫ x, g x ∂μ)‖ ^ 2 ≤
      -(1 / κ) * ⟪g, (P.generator
        ⟨g, P.generator_domain.symm ▸ (hC_dom g hgC).1⟩ : Lp ℝ 2 μ)⟫_ℝ := by
    intro g hgC
    obtain ⟨hg_dom, h_sq, hh_dom, hh_eq⟩ := hC_dom g hgC
    have hh_eq' : (h_sq : E → ℝ) =ᵐ[μ] fun x ↦ g x * g x :=
      hh_eq.mono fun _ hx ↦ by dsimp only at hx ⊢; rw [hx, sq]
    set G₀ := ∫ x, l2CarreDuChamp P g g x ∂μ
    have hG₀_eq : G₀ = -⟪g, (P.generator ⟨g, P.generator_domain.symm ▸ hg_dom⟩ : Lp ℝ 2 μ)⟫_ℝ :=
      integral_l2CarreDuChamp_eq_neg_inner_generator hS hM hg_dom hg_dom hh_dom hh_eq'
    have hbound_T : ∀ T : ℝ, 0 ≤ T →
        ‖g‖ ^ 2 - ‖P.realOperator T g‖ ^ 2 ≤ ((1 - Real.exp (-2 * κ * T)) / κ) * G₀ := by
      intro T hT
      rcases hT.eq_or_lt with rfl | hT_pos
      · simp [P.realOperator_zero]
      · let ψ : ℝ → ℝ := fun s ↦ ‖P.realOperator s g‖ ^ 2 +
            ((1 - Real.exp (-2 * κ * s)) / κ) * G₀
        have hψ_cont : ContinuousOn ψ (Set.Icc 0 T) :=
          ((P.continuous_realOperator_apply g).norm.pow 2).add
            (((continuous_const.sub (Real.continuous_exp.comp
              (continuous_const.mul continuous_id))).div_const κ).mul
              continuous_const) |>.continuousOn
        have hψ_mono : MonotoneOn ψ (Set.Icc 0 T) := by
          refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun s ↦
            2 * ⟪P.realOperator s g, (P.generator ⟨P.realOperator s g,
              P.generator_domain.symm ▸ P.realOperator_mem_domain hg_dom⟩ : Lp ℝ 2 μ)⟫_ℝ +
              2 * Real.exp (-2 * κ * s) * G₀) (convex_Icc 0 T) hψ_cont ?_ ?_
          · intro s hs
            rw [interior_Icc] at hs
            have hd1 := hasDerivAt_norm_sq_realOperator P hg_dom hs.1
            have he : HasDerivAt (fun r : ℝ ↦ Real.exp (-2 * κ * r))
                (Real.exp (-2 * κ * s) * (-2 * κ)) s := by
              have hlin : HasDerivAt (fun r : ℝ ↦ -2 * κ * r) (-2 * κ) s :=
                ((hasDerivAt_const s (-2 * κ)).mul (hasDerivAt_id' s)).congr_deriv (by ring)
              exact ((Real.hasDerivAt_exp (-2 * κ * s)).comp s hlin).congr_deriv (by ring)
            have hd2 : HasDerivAt (fun r : ℝ ↦ ((1 - Real.exp (-2 * κ * r)) / κ) * G₀)
                (2 * Real.exp (-2 * κ * s) * G₀) s :=
              ((((hasDerivAt_const s 1).sub he).div_const κ).mul_const G₀).congr_deriv (by
                field_simp [hκ.ne']; ring)
            exact (hd1.add hd2).hasDerivWithinAt
          · intro s hs
            rw [interior_Icc] at hs
            have hpsC : P s.toNNReal g ∈ C := hC_inv s.toNNReal g hgC
            obtain ⟨_, uh, uh_dom, uh_eq⟩ := hC_dom (P s.toNNReal g) hpsC
            have uh_eq' : (uh : E → ℝ) =ᵐ[μ] fun x ↦ P.realOperator s g x * P.realOperator s g x :=
              uh_eq.mono fun _ hx ↦ by
                dsimp only at hx ⊢; rw [hx, ← P.realOperator_coe, Real.coe_toNNReal s hs.1.le, sq]
            have hps_dom' : P.realOperator s g ∈ P.domain := P.realOperator_mem_domain hg_dom
            have hibp : ⟪P.realOperator s g, (P.generator ⟨P.realOperator s g,
                P.generator_domain.symm ▸ hps_dom'⟩ : Lp ℝ 2 μ)⟫_ℝ =
                -∫ x, l2CarreDuChamp P (P.realOperator s g) (P.realOperator s g) x ∂μ := by
              rw [integral_l2CarreDuChamp_eq_neg_inner_generator hS hM hps_dom' hps_dom' uh_dom
                uh_eq', neg_neg]
            have hcd_s := hC_cd g hgC s.toNNReal
            rw [← P.realOperator_coe, Real.coe_toNNReal s hs.1.le] at hcd_s
            have hint_le : ∫ x, l2CarreDuChamp P (P.realOperator s g) (P.realOperator s g) x ∂μ ≤
                Real.exp (-2 * κ * s) * G₀ := by
              calc ∫ x, l2CarreDuChamp P (P.realOperator s g) (P.realOperator s g) x ∂μ
                  ≤ ∫ x, Real.exp (-2 * κ * s) * markovL1Op P s (l2CarreDuChampLp P g g) x ∂μ :=
                    integral_mono_ae (integrable_l2CarreDuChamp P _ _)
                      ((memLp_one_iff_integrable.mp (Lp.memLp _)).const_mul _) hcd_s
                _ = Real.exp (-2 * κ * s) * ∫ x, markovL1Op P s (l2CarreDuChampLp P g g) x ∂μ :=
                    integral_const_mul _ _
                _ = Real.exp (-2 * κ * s) * G₀ := by
                    rw [integral_markovL1Op_eq hS hM s (l2CarreDuChampLp P g g)]
                    congr 1; exact integral_congr_ae (coeFn_l2CarreDuChampLp P g g)
            linarith
        have h0T := hψ_mono ⟨le_rfl, hT_pos.le⟩ ⟨hT_pos.le, le_rfl⟩ hT_pos.le
        dsimp only [ψ] at h0T
        rw [P.realOperator_zero, ContinuousLinearMap.id_apply, mul_zero, Real.exp_zero, sub_self,
          zero_div, zero_mul, add_zero] at h0T
        linarith
    have hlim_T : Tendsto (fun T : ℝ ↦ ‖g‖ ^ 2 - ‖P.realOperator T g‖ ^ 2) atTop
        (𝓝 (‖g‖ ^ 2 - (∫ x, g x ∂μ) ^ 2)) := by
      have hn := (hC_erg g hgC).norm.pow 2; rw [norm_lpConst_sq] at hn
      exact tendsto_const_nhds.sub hn
    have hlim_rhs : Tendsto (fun T : ℝ ↦ ((1 - Real.exp (-2 * κ * T)) / κ) * G₀) atTop
        (𝓝 ((1 / κ) * G₀)) := by
      have hexp := Real.tendsto_exp_atBot.comp
        (tendsto_id.const_mul_atTop_of_neg (by linarith : -2 * κ < 0))
      simpa only [Function.comp_def, id_eq, sub_zero] using
        ((tendsto_const_nhds.sub hexp).div_const κ).mul_const G₀
    have hle := le_of_tendsto_of_tendsto hlim_T hlim_rhs
      (eventually_atTop.mpr ⟨0, fun T hT ↦ hbound_T T hT⟩)
    rw [← norm_sub_lpConst_sq, hG₀_eq] at hle; linarith
  have hcore_gap : ∀ g ∈ C, ∀ t : ℝ≥0,
      ‖P t (g - Lp.const 2 μ (∫ x, g x ∂μ))‖ ≤
        Real.exp (-κ * (t : ℝ)) * ‖g - Lp.const 2 μ (∫ x, g x ∂μ)‖ := by
    intro g hgC t
    obtain ⟨hg_dom, _, _, _⟩ := hC_dom g hgC
    let c := ∫ x, g x ∂μ
    obtain ⟨hc_dom, hc_gen⟩ := lpConst_mem_domain_and_generator_zero hM c
    let g₀ : Lp ℝ 2 μ := g - Lp.const 2 μ c
    have hg₀_dom : g₀ ∈ P.domain := P.domain.sub_mem hg_dom hc_dom
    let Φ : ℝ → ℝ := fun s ↦ Real.exp (2 * κ * s) * ‖P.realOperator s g₀‖ ^ 2
    have hΦ_anti : AntitoneOn Φ (Set.Ici 0) := by
      refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := fun s ↦
        2 * κ * Real.exp (2 * κ * s) * ‖P.realOperator s g₀‖ ^ 2 +
          Real.exp (2 * κ * s) * (2 * ⟪P.realOperator s g₀, (P.generator ⟨P.realOperator s g₀,
            P.generator_domain.symm ▸ P.realOperator_mem_domain hg₀_dom⟩ : Lp ℝ 2 μ)⟫_ℝ))
        (convex_Ici 0) ?_ ?_ ?_
      · exact ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
          ((P.continuous_realOperator_apply g₀).norm.pow 2)).continuousOn
      · intro s hs
        rw [interior_Ici] at hs
        have hd1 : HasDerivAt (fun r : ℝ ↦ Real.exp (2 * κ * r))
            (2 * κ * Real.exp (2 * κ * s)) s := by
          have hlin : HasDerivAt (fun r : ℝ ↦ 2 * κ * r) (2 * κ) s :=
            ((hasDerivAt_const s (2 * κ)).mul (hasDerivAt_id' s)).congr_deriv (by ring)
          exact ((Real.hasDerivAt_exp (2 * κ * s)).comp s hlin).congr_deriv (by ring)
        exact (hd1.mul (hasDerivAt_norm_sq_realOperator P hg₀_dom hs)).hasDerivWithinAt
      · intro s hs
        rw [interior_Ici] at hs
        have hpsC : P s.toNNReal g ∈ C := hC_inv s.toNNReal g hgC
        have hps_dom : P.realOperator s g ∈ P.domain := P.realOperator_mem_domain hg_dom
        have hps₀_dom : P.realOperator s g₀ ∈ P.domain := P.realOperator_mem_domain hg₀_dom
        have hps_eq : P.realOperator s g₀ = P.realOperator s g - Lp.const 2 μ c := by
          dsimp only [g₀]; rw [map_sub, hM.realOperator_const s c]
        have hint_ps : ∫ x, P.realOperator s g x ∂μ = c := integral_realOperator_eq hS hM s g
        have hps_nn : P s.toNNReal g = P.realOperator s g := by
          rw [← P.realOperator_coe, Real.coe_toNNReal s hs.le]
        have hp_le := hpoincare (P s.toNNReal g) hpsC
        have hgen_nn : (P.generator ⟨P s.toNNReal g,
            P.generator_domain.symm ▸ (hC_dom (P s.toNNReal g) hpsC).1⟩ : Lp ℝ 2 μ) =
            (P.generator ⟨P.realOperator s g, P.generator_domain.symm ▸ hps_dom⟩ : Lp ℝ 2 μ) := by
          congr 1; exact Subtype.ext hps_nn
        rw [hgen_nn, hps_nn, hint_ps, ← hps_eq] at hp_le
        have hgen_eq : (P.generator
            ⟨P.realOperator s g₀, P.generator_domain.symm ▸ hps₀_dom⟩ : Lp ℝ 2 μ) =
            (P.generator ⟨P.realOperator s g, P.generator_domain.symm ▸ hps_dom⟩ : Lp ℝ 2 μ) := by
          have hsub : (⟨P.realOperator s g₀,
              P.generator_domain.symm ▸ hps₀_dom⟩ : P.generator.domain) =
              ⟨P.realOperator s g, P.generator_domain.symm ▸ hps_dom⟩ -
              ⟨Lp.const 2 μ c, P.generator_domain.symm ▸ hc_dom⟩ := by ext1; exact hps_eq
          rw [hsub, LinearPMap.map_sub, hc_gen, sub_zero]
        have hc_orth : ⟪Lp.const 2 μ c, (P.generator ⟨P.realOperator s g,
            P.generator_domain.symm ▸ hps_dom⟩ : Lp ℝ 2 μ)⟫_ℝ = 0 := by
          rw [inner_lpConst_left, integral_generator_eq_zero hS hM hps_dom, mul_zero]
        have hinner_eq : ⟪P.realOperator s g₀, (P.generator ⟨P.realOperator s g₀,
            P.generator_domain.symm ▸ hps₀_dom⟩ : Lp ℝ 2 μ)⟫_ℝ =
            ⟪P.realOperator s g, (P.generator ⟨P.realOperator s g,
            P.generator_domain.symm ▸ hps_dom⟩ : Lp ℝ 2 μ)⟫_ℝ := by
          rw [hgen_eq, hps_eq, inner_sub_left, hc_orth, sub_zero]
        have hle_deriv : κ * ‖P.realOperator s g₀‖ ^ 2 +
            ⟪P.realOperator s g₀, (P.generator ⟨P.realOperator s g₀,
              P.generator_domain.symm ▸ hps₀_dom⟩ : Lp ℝ 2 μ)⟫_ℝ ≤ 0 := by
          rw [hinner_eq]
          have hmul := mul_le_mul_of_nonneg_left hp_le hκ.le
          have hcancel : κ * (-(1 / κ) * ⟪P.realOperator s g, (P.generator ⟨P.realOperator s g,
              P.generator_domain.symm ▸ hps_dom⟩ : Lp ℝ 2 μ)⟫_ℝ) =
              -⟪P.realOperator s g, (P.generator ⟨P.realOperator s g,
                P.generator_domain.symm ▸ hps_dom⟩ : Lp ℝ 2 μ)⟫_ℝ := by field_simp [hκ.ne']
          linarith
        have hfac : 2 * κ * Real.exp (2 * κ * s) * ‖P.realOperator s g₀‖ ^ 2 +
            Real.exp (2 * κ * s) * (2 * ⟪P.realOperator s g₀, (P.generator ⟨P.realOperator s g₀,
              P.generator_domain.symm ▸ hps₀_dom⟩ : Lp ℝ 2 μ)⟫_ℝ) =
            2 * Real.exp (2 * κ * s) * (κ * ‖P.realOperator s g₀‖ ^ 2 +
              ⟪P.realOperator s g₀, (P.generator ⟨P.realOperator s g₀,
                P.generator_domain.symm ▸ hps₀_dom⟩ : Lp ℝ 2 μ)⟫_ℝ) := by ring
        rw [hfac]
        exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg two_pos.le (Real.exp_pos _).le) hle_deriv
    have h0t := hΦ_anti (le_rfl : (0 : ℝ) ∈ Set.Ici 0) t.coe_nonneg t.coe_nonneg
    dsimp only [Φ] at h0t
    rw [mul_zero, Real.exp_zero, one_mul, P.realOperator_zero, ContinuousLinearMap.id_apply,
      P.realOperator_coe] at h0t
    have hsq : ‖P t g₀‖ ^ 2 ≤ (Real.exp (-κ * (t : ℝ)) * ‖g₀‖) ^ 2 := by
      rw [mul_pow, ← Real.exp_natCast_mul,
        show (2 : ℕ) * (-κ * (t : ℝ)) = -(2 * κ * (t : ℝ)) by ring,
        Real.exp_neg, inv_mul_eq_div, le_div_iff₀ (Real.exp_pos _)]
      linarith [mul_comm (Real.exp (2 * κ * (t : ℝ))) (‖P t g₀‖ ^ 2)]
    exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.exp_nonneg _) (norm_nonneg _))).mp hsq
  refine ⟨hκ.le, fun f hf_int t ↦ ?_⟩
  have hsub_cont : Continuous (fun u : Lp ℝ 2 μ ↦ u - Lp.const 2 μ (∫ x, u x ∂μ)) := by
    have hint_cont : Continuous (fun u : Lp ℝ 2 μ ↦ ∫ x, u x ∂μ) := by
      have heq : (fun u : Lp ℝ 2 μ ↦ ∫ x, u x ∂μ) = fun u ↦ ⟪Lp.const 2 μ (1 : ℝ), u⟫_ℝ := by
        ext u; rw [inner_lpConst_left, one_mul]
      rw [heq]; exact continuous_const.inner continuous_id
    exact continuous_id.sub ((continuous_lpConst μ).comp hint_cont)
  have hclosed := (isClosed_le ((P t).continuous.comp hsub_cont).norm
    (continuous_const.mul hsub_cont.norm)).closure_subset_iff.mpr (fun g hgC ↦ hcore_gap g hgC t)
  rw [hC_dense.closure_eq] at hclosed
  have hc := hclosed (Set.mem_univ f)
  change ‖P t (f - Lp.const 2 μ (∫ x, f x ∂μ))‖ ≤
    Real.exp (-κ * (t : ℝ)) * ‖f - Lp.const 2 μ (∫ x, f x ∂μ)‖ at hc
  have h0 : Lp.const 2 μ (0 : ℝ) = 0 := by rw [lpConst_eq_smul_one, zero_smul]
  simpa only [hf_int, h0, sub_zero] using hc

end BakryEmerySpectralGap

/-! ### 3. Entropy dissipation along semigroup trajectories -/

section EntropyDissipation

variable {E : Type*} [MeasurableSpace E] {μ : Measure E}

/-- Antitonicity of functional entropy `t ↦ μ.entropy (P.realOperator t f)` on `[0, ∞)`. -/
theorem entropy_realOperator_antitone [IsProbabilityMeasure μ]
    {P : TauCeti.Semigroups.StronglyContinuousSemigroup (Lp ℝ 2 μ)}
    (hS : IsSelfAdjointSemigroup P) (hM : IsMarkovL2Semigroup P)
    {f : Lp ℝ 2 μ} (hf_nn : 0 ≤ᵐ[μ] f) (hf_log : Integrable (fun x ↦ f x * Real.log (f x)) μ) :
    AntitoneOn (fun t : ℝ ↦ μ.entropy (P.realOperator t f)) (Set.Ici 0) := fun s hs t ht hst ↦ by
  have h_eq : P.realOperator t f = P.realOperator (t - s) (P.realOperator s f) := by
    rw [← P.realOperator_add_apply (t - s) s (sub_nonneg.mpr hst) hs f, sub_add_cancel]
  change μ.entropy (P.realOperator t f) ≤ μ.entropy (P.realOperator s f)
  rw [h_eq]
  exact entropy_realOperator_le hS hM (t - s) (hM.realOperator_nonneg s hf_nn)
    (integrable_realOperator_mul_log hS hM s hf_nn hf_log)

/-- Right-continuity of functional entropy `t ↦ μ.entropy (P.realOperator t f)` on `[0, ∞)`. -/
theorem entropy_realOperator_rightContinuous [IsProbabilityMeasure μ]
    {P : TauCeti.Semigroups.StronglyContinuousSemigroup (Lp ℝ 2 μ)}
    (hS : IsSelfAdjointSemigroup P) (hM : IsMarkovL2Semigroup P)
    {f : Lp ℝ 2 μ} (hf_nn : 0 ≤ᵐ[μ] f) (hf_log : Integrable (fun x ↦ f x * Real.log (f x)) μ)
    {s : ℝ} (hs : 0 ≤ s) :
    ContinuousWithinAt (fun t : ℝ ↦ μ.entropy (P.realOperator t f)) (Set.Ici s) s := by
  suffices hzero : ∀ {g : Lp ℝ 2 μ}, 0 ≤ᵐ[μ] g →
      Integrable (fun x ↦ g x * Real.log (g x)) μ →
      ContinuousWithinAt (fun u : ℝ ↦ μ.entropy (P.realOperator u g)) (Set.Ici 0) 0 by
    have hg := hzero (hM.realOperator_nonneg s hf_nn)
      (integrable_realOperator_mul_log hS hM s hf_nn hf_log)
    have hsub : ContinuousWithinAt (fun t : ℝ ↦ t - s) (Set.Ici s) s :=
      (continuous_id.sub (continuous_const : Continuous fun _ : ℝ ↦ s)).continuousWithinAt
    have hcomp := hg.comp_of_eq hsub (fun _ ht ↦ Set.mem_Ici.mpr (sub_nonneg.mpr ht)) (sub_self s)
    refine hcomp.congr (fun t ht ↦ ?_) ?_
    · change μ.entropy (P.realOperator t f) =
        μ.entropy (P.realOperator (t - s) (P.realOperator s f))
      rw [← P.realOperator_add_apply (t - s) s (sub_nonneg.mpr ht) hs f, sub_add_cancel]
    · change μ.entropy (P.realOperator s f) =
        μ.entropy (P.realOperator (s - s) (P.realOperator s f))
      rw [sub_self, P.realOperator_zero_apply]
  intro g hg_nn hg_log
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  by_contra hnot
  push Not at hnot
  have hseq : ∀ n : ℕ, μ.entropy (P.realOperator (1 / ((n : ℝ) + 1)) g) ≤
      μ.entropy g - ε := fun n ↦ by
    obtain ⟨t, ht_ici, ht_dist, hε_le⟩ := hnot (1 / ((n : ℝ) + 1)) (by positivity)
    have ht_le : t ≤ 1 / ((n : ℝ) + 1) := by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg ht_ici] at ht_dist; exact ht_dist.le
    have hant := entropy_realOperator_antitone hS hM hg_nn hg_log ht_ici
      (one_div_nonneg.mpr (by positivity)) ht_le
    have h0t := entropy_realOperator_antitone hS hM hg_nn hg_log
      (le_rfl : (0 : ℝ) ∈ Set.Ici 0) ht_ici ht_ici
    change μ.entropy (P.realOperator t g) ≤ μ.entropy (P.realOperator 0 g) at h0t
    rw [P.realOperator_zero_apply] at h0t
    rw [Real.dist_eq, P.realOperator_zero_apply, abs_of_nonpos (sub_nonpos.mpr h0t),
      neg_sub] at hε_le
    linarith
  have h_lp_tend : Tendsto (fun n : ℕ ↦ P.realOperator (1 / ((n : ℝ) + 1)) g) atTop (𝓝 g) := by
    have hc : ContinuousAt (fun u : ℝ ↦ P.realOperator u g) 0 :=
      (P.continuous_realOperator_apply g).continuousAt
    have hct := hc.tendsto
    rw [P.realOperator_zero_apply g] at hct
    exact hct.comp tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨φ, _, hφ_ae⟩ := (tendstoInMeasure_of_tendsto_Lp h_lp_tend).exists_seq_tendsto_ae
  let F : ℕ → E → ℝ≥0∞ := fun k x ↦ ENNReal.ofReal
    (P.realOperator (1 / ((φ k : ℝ) + 1)) g x *
      Real.log (P.realOperator (1 / ((φ k : ℝ) + 1)) g x) + Real.exp (-1))
  have hF_meas : ∀ k : ℕ, AEMeasurable (F k) μ := fun k ↦
    ((Real.continuous_mul_log.comp_aestronglyMeasurable
      (Lp.aestronglyMeasurable _)).add aestronglyMeasurable_const).aemeasurable.ennreal_ofReal
  have hlim_ae : ∀ᵐ x ∂μ,
      ENNReal.ofReal (g x * Real.log (g x) + Real.exp (-1)) ≤ liminf (fun k ↦ F k x) atTop := by
    filter_upwards [hφ_ae] with x hx
    exact (((ENNReal.continuous_ofReal.tendsto _).comp
      (((Real.continuous_mul_log.tendsto (g x)).comp hx).add tendsto_const_nhds)).liminf_eq).ge
  have h_le_lin := (lintegral_mono_ae hlim_ae).trans (lintegral_liminf_le' hF_meas)
  have hg_add_int : Integrable (fun x ↦ g x * Real.log (g x) + Real.exp (-1)) μ :=
    hg_log.add (integrable_const _)
  have hg_add_nn : 0 ≤ᵐ[μ] fun x ↦ g x * Real.log (g x) + Real.exp (-1) :=
    hg_nn.mono fun _ hx ↦ by
      rw [Pi.zero_apply] at hx ⊢; dsimp only; linarith [neg_exp_neg_one_le_mul_log hx]
  have hbound_k : ∀ k : ℕ, ∫⁻ x, F k x ∂μ ≤
      ENNReal.ofReal (∫ x, g x * Real.log (g x) ∂μ + Real.exp (-1) - ε) := fun k ↦ by
    have hk_log := integrable_realOperator_mul_log hS hM (1 / ((φ k : ℝ) + 1)) hg_nn hg_log
    have hk_add : Integrable (fun x ↦ P.realOperator (1 / ((φ k : ℝ) + 1)) g x *
        Real.log (P.realOperator (1 / ((φ k : ℝ) + 1)) g x) + Real.exp (-1)) μ :=
      hk_log.add (integrable_const _)
    have hk_nn : 0 ≤ᵐ[μ] fun x ↦ P.realOperator (1 / ((φ k : ℝ) + 1)) g x *
        Real.log (P.realOperator (1 / ((φ k : ℝ) + 1)) g x) + Real.exp (-1) :=
      (hM.realOperator_nonneg _ hg_nn).mono fun _ hx ↦ by
        rw [Pi.zero_apply] at hx ⊢; dsimp only; linarith [neg_exp_neg_one_le_mul_log hx]
    dsimp only [F]
    rw [← ofReal_integral_eq_lintegral_ofReal hk_add hk_nn,
      integral_add hk_log (integrable_const _), integral_const, probReal_univ, smul_eq_mul, one_mul]
    apply ENNReal.ofReal_le_ofReal
    have hk_ent := hseq (φ k)
    rw [Measure.entropy_def, Measure.entropy_def, integral_realOperator_eq hS hM _ g] at hk_ent
    linarith
  have h_le_bound := h_le_lin.trans (liminf_le_of_frequently_le
    ((Eventually.of_forall hbound_k).frequently))
  have h0_le : 0 ≤ ∫ x, g x * Real.log (g x) ∂μ + Real.exp (-1) - ε := by
    have hi0 := integrable_realOperator_mul_log hS hM (1 : ℝ) hg_nn hg_log
    have hnn0 : 0 ≤ᵐ[μ] fun x ↦ P.realOperator 1 g x * Real.log (P.realOperator 1 g x) +
        Real.exp (-1) :=
      (hM.realOperator_nonneg 1 hg_nn).mono fun _ hx ↦ by
        rw [Pi.zero_apply] at hx ⊢; dsimp only; linarith [neg_exp_neg_one_le_mul_log hx]
    have hia := integral_nonneg_of_ae hnn0
    rw [integral_add hi0 (integrable_const _), integral_const, probReal_univ, smul_eq_mul, one_mul]
      at hia
    have hk0 := hseq 0
    rw [Measure.entropy_def, Measure.entropy_def, integral_realOperator_eq hS hM _ g] at hk0
    simp only [Nat.cast_zero, zero_add, div_one] at hk0
    linarith
  rw [← ofReal_integral_eq_lintegral_ofReal hg_add_int hg_add_nn,
    integral_add hg_log (integrable_const _), integral_const, probReal_univ, smul_eq_mul, one_mul,
    ENNReal.ofReal_le_ofReal_iff h0_le] at h_le_bound
  linarith

private lemma bregman_entropy_diff_le [IsProbabilityMeasure μ]
    {u v log_v : Lp ℝ 2 μ} (hu_nn : 0 ≤ᵐ[μ] u) (hv_pos : ∀ᵐ x ∂μ, 0 < v x)
    (hu_log : Integrable (fun x ↦ u x * Real.log (u x)) μ)
    (hv_log : Integrable (fun x ↦ v x * Real.log (v x)) μ)
    (hmean : ∫ x, u x ∂μ = ∫ x, v x ∂μ)
    (hlog_v : (log_v : E → ℝ) =ᵐ[μ] fun x ↦ Real.log (v x)) :
    ⟪log_v, u - v⟫_ℝ ≤ μ.entropy u - μ.entropy v := by
  have hpt : (fun x ↦ log_v x * (u x - v x) + (u x - v x)) ≤ᵐ[μ]
      fun x ↦ u x * Real.log (u x) - v x * Real.log (v x) := by
    filter_upwards [hu_nn, hv_pos, hlog_v] with x hux hvx hlx
    have hdef := entropyDefect_nonneg hvx hux; rw [entropyDefect_apply] at hdef
    rw [hlx]; linarith
  have hiL : Integrable (fun x ↦ log_v x * (u x - v x)) μ :=
    (integrable_mul_lp2 log_v (u - v)).congr
      ((Lp.coeFn_sub u v).mono fun _ hx ↦ by dsimp only; rw [hx, Pi.sub_apply])
  have hiD : Integrable (fun x ↦ u x - v x) μ :=
    (integrable_of_lp2 μ u).sub (integrable_of_lp2 μ v)
  have hint := integral_mono_ae (hiL.add hiD) (hu_log.sub hv_log) hpt
  change ∫ x, log_v x * (u x - v x) + (u x - v x) ∂μ ≤
    ∫ x, u x * Real.log (u x) - v x * Real.log (v x) ∂μ at hint
  rw [integral_add hiL hiD, integral_sub (integrable_of_lp2 μ u) (integrable_of_lp2 μ v),
    hmean, sub_self, add_zero, integral_sub hu_log hv_log] at hint
  have hinner : ⟪log_v, u - v⟫_ℝ = ∫ x, log_v x * (u x - v x) ∂μ := by
    rw [inner_lp2_eq_integral_mul]
    exact integral_congr_ae ((Lp.coeFn_sub u v).mono fun _ hx ↦ by
      dsimp only; rw [hx, Pi.sub_apply])
  rw [Measure.entropy_def, Measure.entropy_def, hmean, hinner]; linarith

/-- Left-Dini upper derivative bound for functional entropy along semigroup trajectories
(expressed in `EReal` so no a priori lower-boundedness of the difference quotient is needed). -/
theorem limsup_slope_left_entropy_realOperator_le [IsProbabilityMeasure μ]
    {P : TauCeti.Semigroups.StronglyContinuousSemigroup (Lp ℝ 2 μ)}
    (hS : IsSelfAdjointSemigroup P) (hM : IsMarkovL2Semigroup P)
    {f : Lp ℝ 2 μ} (hf_dom : f ∈ P.domain) (hf_nn : 0 ≤ᵐ[μ] f)
    (hf_log : Integrable (fun x ↦ f x * Real.log (f x)) μ)
    {t : ℝ} (ht : 0 < t)
    (hpt_pos : ∀ᵐ x ∂μ, 0 < P.realOperator t f x)
    {log_t : Lp ℝ 2 μ} (hlog_t : (log_t : E → ℝ) =ᵐ[μ] fun x ↦ Real.log (P.realOperator t f x)) :
    Filter.limsup (fun s : ℝ ↦
        (((μ.entropy (P.realOperator s f) - μ.entropy (P.realOperator t f)) / (s - t) : ℝ) :
          EReal)) (nhdsWithin t (Set.Iio t)) ≤
      (⟪log_t, (P.generator ⟨P.realOperator t f,
        P.generator_domain.symm ▸ P.realOperator_mem_domain hf_dom⟩ : Lp ℝ 2 μ)⟫_ℝ : EReal) := by
  set Lpt : Lp ℝ 2 μ :=
    P.generator ⟨P.realOperator t f, P.generator_domain.symm ▸ P.realOperator_mem_domain hf_dom⟩
  have hslope_le : ∀ᶠ s in nhdsWithin t (Set.Iio t),
      (μ.entropy (P.realOperator s f) - μ.entropy (P.realOperator t f)) / (s - t) ≤
        ⟪log_t, (s - t)⁻¹ • (P.realOperator s f - P.realOperator t f)⟫_ℝ := by
    filter_upwards [Ioo_mem_nhdsLT ht] with s hs
    have hdiff := bregman_entropy_diff_le (hM.realOperator_nonneg s hf_nn) hpt_pos
      (integrable_realOperator_mul_log hS hM s hf_nn hf_log)
      (integrable_realOperator_mul_log hS hM t hf_nn hf_log)
      (by rw [integral_realOperator_eq hS hM s f, integral_realOperator_eq hS hM t f]) hlog_t
    have hst : s - t < 0 := sub_neg.mpr hs.2
    rw [div_eq_mul_inv, mul_comm, inner_smul_right,
      ← neg_neg ((s - t)⁻¹ * ⟪log_t, P.realOperator s f - P.realOperator t f⟫_ℝ),
      ← neg_neg ((s - t)⁻¹ * (μ.entropy (P.realOperator s f) - μ.entropy (P.realOperator t f))),
      neg_le_neg_iff, ← neg_mul, ← neg_mul]
    exact mul_le_mul_of_nonneg_left hdiff (neg_nonneg.mpr (inv_nonpos.mpr hst.le))
  have hrhs_tend : Tendsto (fun s : ℝ ↦ ⟪log_t, (s - t)⁻¹ • (P.realOperator s f -
      P.realOperator t f)⟫_ℝ) (nhdsWithin t (Set.Iio t)) (𝓝 ⟪log_t, Lpt⟫_ℝ) := by
    have hd := (P.realOperator_hasDerivWithinAt_Ici ⟨f, hf_dom⟩ ht.le).hasDerivAt (Ici_mem_nhds ht)
    rw [hasDerivAt_iff_tendsto_slope] at hd
    exact (tendsto_const_nhds.inner
      (hd.mono_left (nhdsWithin_mono t (fun _ hx ↦ ne_of_lt hx)))).congr
      (fun s ↦ by rw [slope_def_module])
  have hbound : ∀ ε : ℝ, 0 < ε → Filter.limsup (fun s : ℝ ↦
      (((μ.entropy (P.realOperator s f) - μ.entropy (P.realOperator t f)) / (s - t) : ℝ) :
        EReal)) (nhdsWithin t (Set.Iio t)) ≤ ((⟪log_t, Lpt⟫_ℝ + ε : ℝ) : EReal) := fun ε hε ↦
    limsup_le_of_le (h := by
      filter_upwards [hslope_le, hrhs_tend.eventually (gt_mem_nhds (by linarith : ⟪log_t, Lpt⟫_ℝ <
        ⟪log_t, Lpt⟫_ℝ + ε))] with s hs1 hs2
      exact EReal.coe_le_coe_iff.mpr (hs1.trans hs2.le))
  cases hL : Filter.limsup (fun s : ℝ ↦
      (((μ.entropy (P.realOperator s f) - μ.entropy (P.realOperator t f)) / (s - t) : ℝ) :
        EReal)) (nhdsWithin t (Set.Iio t)) using EReal.rec with
  | bot => exact bot_le
  | top =>
      have h1 := hbound 1 one_pos
      rw [hL, top_le_iff] at h1
      exact absurd h1 (EReal.coe_ne_top _)
  | coe r =>
      rw [EReal.coe_le_coe_iff]
      exact le_of_forall_pos_le_add fun ε hε ↦ EReal.coe_le_coe_iff.mp (hL ▸ hbound ε hε)

/-- Canonical `Lp ℝ 2 μ` representative of `x ↦ Real.log (g x)` (zero if not in `L²(μ)`). -/
noncomputable def logRealLp (μ : Measure E) (g : E → ℝ) : Lp ℝ 2 μ :=
  @dite (Lp ℝ 2 μ) (MemLp (fun x ↦ Real.log (g x)) 2 μ) (Classical.propDecidable _)
    (fun h ↦ h.toLp (fun x ↦ Real.log (g x))) (fun _ ↦ 0)

/-- Almost-everywhere equality between `logRealLp μ g` and `fun x ↦ Real.log (g x)` when the
logarithm lies in `Lp ℝ 2 μ`. -/
theorem coeFn_logRealLp
    {g : E → ℝ} (hg : MemLp (fun x ↦ Real.log (g x)) 2 μ) :
    (logRealLp μ g : E → ℝ) =ᵐ[μ] fun x ↦ Real.log (g x) := by
  rw [logRealLp, dite_eq_left_of_eq_true (eq_true hg)]; exact hg.coeFn_toLp

/-- `logRealLp μ 0 = 0` since `Real.log 0 = 0`. -/
@[simp]
theorem logRealLp_zero (μ : Measure E) [IsFiniteMeasure μ] : logRealLp μ 0 = 0 := by
  have hmem : MemLp (fun x : E ↦ Real.log ((0 : E → ℝ) x)) 2 μ := by
    have hc : MemLp (fun _ : E ↦ (0 : ℝ)) 2 μ := memLp_const (0 : ℝ)
    simpa only [Pi.zero_apply, Real.log_zero] using hc
  ext1
  refine (coeFn_logRealLp hmem).trans ?_
  filter_upwards [Lp.coeFn_zero ℝ 2 μ] with x hx
  change Real.log ((0 : E → ℝ) x) = (0 : Lp ℝ 2 μ) x
  rw [hx]; simp

/-- `logRealLp μ 1 = 0` since `Real.log 1 = 0`. -/
@[simp]
theorem logRealLp_one (μ : Measure E) [IsFiniteMeasure μ] : logRealLp μ 1 = 0 := by
  have hmem : MemLp (fun x : E ↦ Real.log ((1 : E → ℝ) x)) 2 μ := by
    have hc : MemLp (fun _ : E ↦ (0 : ℝ)) 2 μ := memLp_const (0 : ℝ)
    simpa only [Pi.one_apply, Real.log_one] using hc
  ext1
  refine (coeFn_logRealLp hmem).trans ?_
  filter_upwards [Lp.coeFn_zero ℝ 2 μ] with x hx
  rw [hx, Pi.zero_apply, Pi.one_apply, Real.log_one]

/-- Differentiability of entropy `t ↦ μ.entropy (P.realOperator t f)` along positive,
$L^2$-log-continuous orbits. -/
theorem hasDerivAt_entropy_realOperator [IsProbabilityMeasure μ]
    {P : TauCeti.Semigroups.StronglyContinuousSemigroup (Lp ℝ 2 μ)}
    (hS : IsSelfAdjointSemigroup P) (hM : IsMarkovL2Semigroup P)
    {f : Lp ℝ 2 μ} (hf_dom : f ∈ P.domain) (hf_nn : 0 ≤ᵐ[μ] f)
    (hf_log : Integrable (fun x ↦ f x * Real.log (f x)) μ)
    {t : ℝ} (ht : 0 < t)
    (hpos_nhds : ∀ᶠ s in 𝓝 t, ∀ᵐ x ∂μ, 0 < P.realOperator s f x)
    (hmem_nhds : ∀ᶠ s in 𝓝 t, MemLp (fun x ↦ Real.log (P.realOperator s f x)) 2 μ)
    (hcont_log : ContinuousAt (fun s : ℝ ↦ logRealLp μ (P.realOperator s f)) t) :
    HasDerivAt (fun s : ℝ ↦ μ.entropy (P.realOperator s f))
      ⟪logRealLp μ (P.realOperator t f), (P.generator ⟨P.realOperator t f,
        P.generator_domain.symm ▸ P.realOperator_mem_domain hf_dom⟩ : Lp ℝ 2 μ)⟫_ℝ t := by
  set Lpt : Lp ℝ 2 μ :=
    P.generator ⟨P.realOperator t f, P.generator_domain.symm ▸ P.realOperator_mem_domain hf_dom⟩
  have hpt_pos := hpos_nhds.self_of_nhds
  have hpt_mem := hmem_nhds.self_of_nhds
  have hd := (P.realOperator_hasDerivWithinAt_Ici ⟨f, hf_dom⟩ ht.le).hasDerivAt (Ici_mem_nhds ht)
  rw [hasDerivAt_iff_tendsto_slope] at hd
  have hlo : Tendsto (fun s : ℝ ↦ ⟪logRealLp μ (P.realOperator t f),
      (s - t)⁻¹ • (P.realOperator s f - P.realOperator t f)⟫_ℝ) (nhdsWithin t {t}ᶜ)
      (𝓝 ⟪logRealLp μ (P.realOperator t f), Lpt⟫_ℝ) :=
    (tendsto_const_nhds.inner hd).congr (fun s ↦ by rw [slope_def_module])
  have hhi : Tendsto (fun s : ℝ ↦ ⟪logRealLp μ (P.realOperator s f),
      (s - t)⁻¹ • (P.realOperator s f - P.realOperator t f)⟫_ℝ) (nhdsWithin t {t}ᶜ)
      (𝓝 ⟪logRealLp μ (P.realOperator t f), Lpt⟫_ℝ) :=
    ((hcont_log.tendsto.mono_left nhdsWithin_le_nhds).inner hd).congr
      (fun s ↦ by rw [slope_def_module])
  have h_ev : ∀ᶠ s in nhdsWithin t {t}ᶜ,
      min ⟪logRealLp μ (P.realOperator t f),
            (s - t)⁻¹ • (P.realOperator s f - P.realOperator t f)⟫_ℝ
          ⟪logRealLp μ (P.realOperator s f),
            (s - t)⁻¹ • (P.realOperator s f - P.realOperator t f)⟫_ℝ ≤
        slope (fun u : ℝ ↦ μ.entropy (P.realOperator u f)) t s ∧
      slope (fun u : ℝ ↦ μ.entropy (P.realOperator u f)) t s ≤
        max ⟪logRealLp μ (P.realOperator t f),
            (s - t)⁻¹ • (P.realOperator s f - P.realOperator t f)⟫_ℝ
          ⟪logRealLp μ (P.realOperator s f),
            (s - t)⁻¹ • (P.realOperator s f - P.realOperator t f)⟫_ℝ := by
    filter_upwards [nhdsWithin_le_nhds hpos_nhds, nhdsWithin_le_nhds hmem_nhds,
      nhdsWithin_le_nhds (Ioi_mem_nhds ht), self_mem_nhdsWithin] with s hps hms hs0 hne
    rw [slope_def_field, div_eq_mul_inv, mul_comm]
    have hmean_st : ∫ x, P.realOperator s f x ∂μ = ∫ x, P.realOperator t f x ∂μ := by
      rw [integral_realOperator_eq hS hM s f, integral_realOperator_eq hS hM t f]
    have h1 := bregman_entropy_diff_le (hM.realOperator_nonneg s hf_nn) hpt_pos
      (integrable_realOperator_mul_log hS hM s hf_nn hf_log)
      (integrable_realOperator_mul_log hS hM t hf_nn hf_log) hmean_st (coeFn_logRealLp hpt_mem)
    have h2 := bregman_entropy_diff_le (hM.realOperator_nonneg t hf_nn) hps
      (integrable_realOperator_mul_log hS hM t hf_nn hf_log)
      (integrable_realOperator_mul_log hS hM s hf_nn hf_log) hmean_st.symm (coeFn_logRealLp hms)
    rw [← neg_sub (P.realOperator s f) (P.realOperator t f), inner_neg_right,
      ← neg_sub (μ.entropy (P.realOperator s f)) (μ.entropy (P.realOperator t f)),
      neg_le_neg_iff] at h2
    rcases ne_iff_lt_or_gt.mp hne with hlt | hgt
    · have hst : s - t < 0 := sub_neg.mpr hlt
      have hA : (s - t)⁻¹ * (μ.entropy (P.realOperator s f) - μ.entropy (P.realOperator t f)) ≤
          ⟪logRealLp μ (P.realOperator t f),
            (s - t)⁻¹ • (P.realOperator s f - P.realOperator t f)⟫_ℝ := by
        rw [inner_smul_right, ← neg_le_neg_iff, ← neg_mul, ← neg_mul]
        exact mul_le_mul_of_nonneg_left h1 (neg_nonneg.mpr (inv_nonpos.mpr hst.le))
      have hB : ⟪logRealLp μ (P.realOperator s f),
            (s - t)⁻¹ • (P.realOperator s f - P.realOperator t f)⟫_ℝ ≤
          (s - t)⁻¹ * (μ.entropy (P.realOperator s f) - μ.entropy (P.realOperator t f)) := by
        rw [inner_smul_right, ← neg_le_neg_iff, ← neg_mul, ← neg_mul]
        exact mul_le_mul_of_nonneg_left h2 (neg_nonneg.mpr (inv_nonpos.mpr hst.le))
      exact ⟨(min_le_right _ _).trans hB, hA.trans (le_max_left _ _)⟩
    · have hst : 0 < s - t := sub_pos.mpr hgt
      have hA : ⟪logRealLp μ (P.realOperator t f),
            (s - t)⁻¹ • (P.realOperator s f - P.realOperator t f)⟫_ℝ ≤
          (s - t)⁻¹ * (μ.entropy (P.realOperator s f) - μ.entropy (P.realOperator t f)) := by
        rw [inner_smul_right]; exact mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hst.le)
      have hB : (s - t)⁻¹ * (μ.entropy (P.realOperator s f) - μ.entropy (P.realOperator t f)) ≤
          ⟪logRealLp μ (P.realOperator s f),
            (s - t)⁻¹ • (P.realOperator s f - P.realOperator t f)⟫_ℝ := by
        rw [inner_smul_right]; exact mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr hst.le)
      exact ⟨(min_le_left _ _).trans hA, hB.trans (le_max_right _ _)⟩
  rw [hasDerivAt_iff_tendsto_slope]
  have hmin : Tendsto (fun s : ℝ ↦ min
      ⟪logRealLp μ (P.realOperator t f), (s - t)⁻¹ • (P.realOperator s f - P.realOperator t f)⟫_ℝ
      ⟪logRealLp μ (P.realOperator s f), (s - t)⁻¹ • (P.realOperator s f - P.realOperator t f)⟫_ℝ)
      (nhdsWithin t {t}ᶜ) (𝓝 ⟪logRealLp μ (P.realOperator t f), Lpt⟫_ℝ) := by
    simpa only [min_self] using hlo.min hhi
  have hmax : Tendsto (fun s : ℝ ↦ max
      ⟪logRealLp μ (P.realOperator t f), (s - t)⁻¹ • (P.realOperator s f - P.realOperator t f)⟫_ℝ
      ⟪logRealLp μ (P.realOperator s f), (s - t)⁻¹ • (P.realOperator s f - P.realOperator t f)⟫_ℝ)
      (nhdsWithin t {t}ᶜ) (𝓝 ⟪logRealLp μ (P.realOperator t f), Lpt⟫_ℝ) := by
    simpa only [max_self] using hlo.max hhi
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hmin hmax
    (h_ev.mono fun _ h ↦ h.1) (h_ev.mono fun _ h ↦ h.2)

end EntropyDissipation

/-! ### 4. Non-vacuity witness: symmetric two-state semigroup on `Bool` -/

section BoolFlipWitness

private lemma integral_fairCoinBool (φ : Bool → ℝ) :
    ∫ b, φ b ∂Measure.fairCoinBool = (1 / 2 : ℝ) * φ true + (1 / 2 : ℝ) * φ false := by
  have hint : ∀ b₀ : Bool, Integrable φ ((2⁻¹ : ℝ≥0∞) • Measure.dirac b₀) := fun b₀ ↦
    ((integrable_const (max |φ true| |φ false|)).mono'
      Measurable.of_discrete.aestronglyMeasurable
      (ae_of_all _ fun b ↦ by cases b <;> simp [Real.norm_eq_abs])).smul_measure
      (by simp)
  rw [Measure.fairCoinBool_def, integral_add_measure (hint true) (hint false),
    integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
  norm_num

private lemma memLp_fairCoinBool (φ : Bool → ℝ) : MemLp φ 2 Measure.fairCoinBool :=
  MemLp.of_bound Measurable.of_discrete.aestronglyMeasurable (max |φ true| |φ false|)
    (ae_of_all _ fun b ↦ by cases b <;> simp [Real.norm_eq_abs])

private lemma ae_fairCoinBool_iff {p : Bool → Prop} :
    (∀ᵐ b ∂Measure.fairCoinBool, p b) ↔ ∀ b : Bool, p b := by
  refine ⟨fun h b ↦ ?_, fun h ↦ ae_of_all _ h⟩
  by_contra hnot
  have hzero : Measure.fairCoinBool ({b} : Set Bool) = 0 :=
    measure_mono_null (Set.singleton_subset_iff.mpr hnot) (ae_iff.mp h)
  cases b <;> simp at hzero

/-- Bounded linear flip generator `(boolFlipGen f) b = f (!b) - f b` on
`Lp ℝ 2 Measure.fairCoinBool`. -/
noncomputable def boolFlipGen :
    Lp ℝ 2 Measure.fairCoinBool →L[ℝ] Lp ℝ 2 Measure.fairCoinBool :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ (memLp_fairCoinBool (fun b ↦ f (!b) - f b)).toLp
        (fun b ↦ f (!b) - f b)
      map_add' := fun f g ↦ by
        ext1; refine ae_fairCoinBool_iff.mpr fun b ↦ ?_
        have hL := ae_fairCoinBool_iff.mp
          (MemLp.coeFn_toLp (memLp_fairCoinBool (fun x ↦ (f + g) (!x) - (f + g) x))) b
        have hadd := ae_fairCoinBool_iff.mp (Lp.coeFn_add
          ((memLp_fairCoinBool (fun x ↦ f (!x) - f x)).toLp (fun x ↦ f (!x) - f x))
          ((memLp_fairCoinBool (fun x ↦ g (!x) - g x)).toLp (fun x ↦ g (!x) - g x))) b
        have h1 := ae_fairCoinBool_iff.mp
          (MemLp.coeFn_toLp (memLp_fairCoinBool (fun x ↦ f (!x) - f x))) b
        have h2 := ae_fairCoinBool_iff.mp
          (MemLp.coeFn_toLp (memLp_fairCoinBool (fun x ↦ g (!x) - g x))) b
        have hfg := ae_fairCoinBool_iff.mp (Lp.coeFn_add f g)
        dsimp only at hL h1 h2
        rw [hL, hadd, Pi.add_apply, h1, h2, hfg (!b), hfg b, Pi.add_apply, Pi.add_apply]; ring
      map_smul' := fun c f ↦ by
        ext1; refine ae_fairCoinBool_iff.mpr fun b ↦ ?_
        have hL := ae_fairCoinBool_iff.mp
          (MemLp.coeFn_toLp (memLp_fairCoinBool (fun x ↦ (c • f) (!x) - (c • f) x))) b
        have hsm := ae_fairCoinBool_iff.mp (Lp.coeFn_smul c
          ((memLp_fairCoinBool (fun x ↦ f (!x) - f x)).toLp (fun x ↦ f (!x) - f x))) b
        have h1 := ae_fairCoinBool_iff.mp
          (MemLp.coeFn_toLp (memLp_fairCoinBool (fun x ↦ f (!x) - f x))) b
        have hcf := ae_fairCoinBool_iff.mp (Lp.coeFn_smul c f)
        dsimp only at hL h1
        rw [hL, RingHom.id_apply, hsm, Pi.smul_apply, smul_eq_mul, h1,
          hcf (!b), hcf b, Pi.smul_apply, smul_eq_mul, Pi.smul_apply, smul_eq_mul]; ring }
    2 fun f ↦ by
      have h1 := ae_fairCoinBool_iff.mp
        (MemLp.coeFn_toLp (memLp_fairCoinBool (fun x ↦ f (!x) - f x)))
      have hsq : ‖(memLp_fairCoinBool (fun b ↦ f (!b) - f b)).toLp
          (fun b ↦ f (!b) - f b)‖ ^ 2 ≤ (2 * ‖f‖) ^ 2 := by
        rw [norm_sq_eq_integral_sq, integral_fairCoinBool, mul_pow,
          norm_sq_eq_integral_sq, integral_fairCoinBool, h1 true, h1 false]
        dsimp only; simp only [Bool.not_true, Bool.not_false]
        nlinarith [sq_nonneg (f true + f false)]
      exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg zero_le_two (norm_nonneg _))).mp hsq

/-- Almost-everywhere evaluation of `boolFlipGen f` on `Bool`. -/
lemma boolFlipGen_apply_ae (f : Lp ℝ 2 Measure.fairCoinBool) :
    (boolFlipGen f : Bool → ℝ) =ᵐ[Measure.fairCoinBool] fun b ↦ f (!b) - f b := by
  change ((memLp_fairCoinBool (fun b ↦ f (!b) - f b)).toLp
    (fun b ↦ f (!b) - f b) : Bool → ℝ) =ᵐ[Measure.fairCoinBool] _
  exact MemLp.coeFn_toLp _

/-- Constant functions lie in the kernel of `boolFlipGen`. -/
@[simp]
theorem boolFlipGen_const (c : ℝ) :
    boolFlipGen (Lp.const 2 Measure.fairCoinBool c) = 0 := by
  ext1; refine ae_fairCoinBool_iff.mpr fun b ↦ ?_
  have h1 := ae_fairCoinBool_iff.mp
    (boolFlipGen_apply_ae (Lp.const 2 Measure.fairCoinBool c)) b
  have hc := ae_fairCoinBool_iff.mp (coeFn_lpConst Measure.fairCoinBool c)
  have h0 := ae_fairCoinBool_iff.mp (Lp.coeFn_zero ℝ 2 Measure.fairCoinBool) b
  dsimp only at h1 hc
  rw [h1, hc (!b), hc b, h0, Pi.zero_apply, sub_self]

/-- Quadratic identity `L² = -2 L` for `boolFlipGen`. -/
@[simp]
theorem boolFlipGen_sq (f : Lp ℝ 2 Measure.fairCoinBool) :
    boolFlipGen (boolFlipGen f) = (-2 : ℝ) • boolFlipGen f := by
  ext1; refine ae_fairCoinBool_iff.mpr fun b ↦ ?_
  have h1 := ae_fairCoinBool_iff.mp (boolFlipGen_apply_ae (boolFlipGen f)) b
  have h2 := ae_fairCoinBool_iff.mp (Lp.coeFn_smul (-2 : ℝ) (boolFlipGen f)) b
  have h3 := ae_fairCoinBool_iff.mp (boolFlipGen_apply_ae f)
  dsimp only at h1 h3
  rw [h1, h2, Pi.smul_apply, smul_eq_mul, h3 (!b), h3 b, Bool.not_not]; ring

/-- Symmetric two-state Markov $C_0$-semigroup generated by `boolFlipGen`. -/
noncomputable def boolFlipSemigroup :
    TauCeti.Semigroups.StronglyContinuousSemigroup (Lp ℝ 2 Measure.fairCoinBool) :=
  TauCeti.Semigroups.StronglyContinuousSemigroup.ofBounded boolFlipGen

private noncomputable def boolFlipSemigroupExplicit :
    TauCeti.Semigroups.StronglyContinuousSemigroup (Lp ℝ 2 Measure.fairCoinBool) where
  toFun t := ContinuousLinearMap.id ℝ _ + ((1 - Real.exp (-2 * (t : ℝ))) / 2) • boolFlipGen
  map_zero' := by ext1 f; simp
  map_add' s t := by
    ext1 f
    change f + ((1 - Real.exp (-2 * ((s : ℝ) + (t : ℝ)))) / 2) • boolFlipGen f =
      (f + ((1 - Real.exp (-2 * (t : ℝ))) / 2) • boolFlipGen f) +
        ((1 - Real.exp (-2 * (s : ℝ))) / 2) •
          boolFlipGen (f + ((1 - Real.exp (-2 * (t : ℝ))) / 2) • boolFlipGen f)
    simp only [map_add, map_smul, boolFlipGen_sq, smul_smul]
    rw [show -2 * ((s : ℝ) + (t : ℝ)) = (-2 * (s : ℝ)) + (-2 * (t : ℝ)) by ring, Real.exp_add]
    module
  continuousAt_zero' _ :=
    (continuous_const.add (((continuous_const.sub (Real.continuous_exp.comp
      (continuous_const.mul NNReal.continuous_coe))).div_const 2).smul
        continuous_const)).continuousAt

private lemma boolFlipSemigroupExplicit_apply (t : ℝ≥0) (f : Lp ℝ 2 Measure.fairCoinBool) :
    boolFlipSemigroupExplicit t f =
      f + ((1 - Real.exp (-2 * (t : ℝ))) / 2) • boolFlipGen f := rfl

private lemma boolFlipSemigroup_eq_explicit : boolFlipSemigroup = boolFlipSemigroupExplicit := by
  refine (TauCeti.Semigroups.StronglyContinuousSemigroup.eq_ofBounded_of_generator_eq boolFlipGen
    (boolFlipSemigroupExplicit.generator_eq_toPMap_top_of_forall_tendsto
      (boolFlipGen : _ →ₗ[ℝ] _) fun f ↦ ?_).2).symm
  have hd : HasDerivAt (fun u : ℝ ↦ (1 - Real.exp (-2 * u)) / 2) 1 0 := by
    have he := (Real.hasDerivAt_exp (-2 * (0 : ℝ))).comp (0 : ℝ)
      ((hasDerivAt_id (0 : ℝ)).const_mul (-2 : ℝ))
    simpa using (((hasDerivAt_const (0 : ℝ) 1).sub he).div_const 2).congr_deriv (by simp)
  rw [hasDerivAt_iff_tendsto_slope] at hd
  have ht : Tendsto (fun t : ℝ ↦ (1 / t) * ((1 - Real.exp (-2 * t)) / 2))
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 1) := by
    refine (hd.mono_left (nhdsWithin_mono 0 fun _ h ↦ ne_of_gt h)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t _
    simp [slope_def_field, div_eq_mul_inv, mul_comm]
  have hlim := ht.smul (tendsto_const_nhds (x := boolFlipGen f))
  rw [one_smul] at hlim
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [boolFlipSemigroupExplicit.realOperator_def, boolFlipSemigroupExplicit_apply,
    Real.coe_toNNReal t ht.le, add_sub_cancel_left, smul_smul]

/-- Explicit pointwise formula for `boolFlipSemigroup.realOperator t f b` (`0 ≤ t`). -/
theorem boolFlipSemigroup_realOperator_apply {t : ℝ} (ht : 0 ≤ t)
    (f : Lp ℝ 2 Measure.fairCoinBool) (b : Bool) :
    boolFlipSemigroup.realOperator t f b =
      ((1 + Real.exp (-2 * t)) / 2) * f b + ((1 - Real.exp (-2 * t)) / 2) * f (!b) := by
  have hS : ∀ᵐ x ∂Measure.fairCoinBool, boolFlipSemigroup.realOperator t f x =
      ((1 + Real.exp (-2 * t)) / 2) * f x + ((1 - Real.exp (-2 * t)) / 2) * f (!x) := by
    rw [boolFlipSemigroup_eq_explicit,
      TauCeti.Semigroups.StronglyContinuousSemigroup.realOperator_def,
      boolFlipSemigroupExplicit_apply, Real.coe_toNNReal t ht]
    filter_upwards [Lp.coeFn_add f (((1 - Real.exp (-2 * t)) / 2) • boolFlipGen f),
      Lp.coeFn_smul ((1 - Real.exp (-2 * t)) / 2) (boolFlipGen f),
      boolFlipGen_apply_ae f] with x h1 h2 h3
    rw [h1, Pi.add_apply, h2, Pi.smul_apply, smul_eq_mul, h3]; ring
  exact ae_fairCoinBool_iff.mp hS b

/-- Self-adjointness of `boolFlipSemigroup` on `Lp ℝ 2 Measure.fairCoinBool`. -/
theorem isSelfAdjointSemigroup_boolFlipSemigroup : IsSelfAdjointSemigroup boolFlipSemigroup := by
  intro t f g
  rw [inner_lp2_eq_integral_mul, inner_lp2_eq_integral_mul,
    integral_fairCoinBool, integral_fairCoinBool,
    ← boolFlipSemigroup.realOperator_coe,
    boolFlipSemigroup_realOperator_apply t.coe_nonneg f true,
    boolFlipSemigroup_realOperator_apply t.coe_nonneg f false,
    boolFlipSemigroup_realOperator_apply t.coe_nonneg g true,
    boolFlipSemigroup_realOperator_apply t.coe_nonneg g false]
  simp only [Bool.not_true, Bool.not_false]; ring

/-- Markov property of `boolFlipSemigroup` on `Lp ℝ 2 Measure.fairCoinBool`. -/
theorem isMarkovL2Semigroup_boolFlipSemigroup : IsMarkovL2Semigroup boolFlipSemigroup := by
  refine ⟨fun t f hf ↦ ae_fairCoinBool_iff.mpr fun b ↦ ?_, fun t ↦ by
    ext1; refine ae_fairCoinBool_iff.mpr fun b ↦ ?_
    rw [← boolFlipSemigroup.realOperator_coe,
      boolFlipSemigroup_realOperator_apply t.coe_nonneg
        (Lp.const 2 Measure.fairCoinBool (1 : ℝ)) b,
      ae_fairCoinBool_iff.mp (coeFn_lpConst Measure.fairCoinBool 1) b,
      ae_fairCoinBool_iff.mp (coeFn_lpConst Measure.fairCoinBool 1) (!b)]
    ring⟩
  have hf_all := ae_fairCoinBool_iff.mp hf
  rw [← boolFlipSemigroup.realOperator_coe, boolFlipSemigroup_realOperator_apply t.coe_nonneg f b]
  have hexp_le : Real.exp (-2 * (t : ℝ)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by norm_num) t.coe_nonneg)
  exact add_nonneg
    (mul_nonneg (div_nonneg (by linarith [Real.exp_pos (-2 * (t : ℝ))]) zero_le_two) (hf_all b))
    (mul_nonneg (div_nonneg (by linarith) zero_le_two) (hf_all (!b)))

/-- `boolFlipSemigroup` fixes constant observables. -/
@[simp]
theorem boolFlipSemigroup_const (t : ℝ≥0) (c : ℝ) :
    boolFlipSemigroup t (Lp.const 2 Measure.fairCoinBool c) =
      Lp.const 2 Measure.fairCoinBool c := by
  rw [← boolFlipSemigroup.realOperator_coe]
  exact isMarkovL2Semigroup_boolFlipSemigroup.realOperator_const t c

/-- The generator of `boolFlipSemigroup` coincides with `boolFlipGen` on its domain. -/
@[simp]
theorem boolFlipSemigroup_generator_apply (u : Lp ℝ 2 Measure.fairCoinBool)
    (hu : u ∈ boolFlipSemigroup.generator.domain) :
    (boolFlipSemigroup.generator ⟨u, hu⟩ : Lp ℝ 2 Measure.fairCoinBool) = boolFlipGen u := by
  dsimp only [boolFlipSemigroup]
  have hge := (LinearPMap.ext_iff.mp
    (TauCeti.Semigroups.StronglyContinuousSemigroup.ofBounded_generator boolFlipGen)).2
  exact @hge u hu trivial

/-- Explicit diagonal carré du champ of `boolFlipSemigroup`. -/
theorem l2CarreDuChamp_boolFlipSemigroup (f : Lp ℝ 2 Measure.fairCoinBool) (b : Bool) :
    l2CarreDuChamp boolFlipSemigroup f f b = (1 / 2 : ℝ) * (f (!b) - f b) ^ 2 := by
  have hdom : ∀ u : Lp ℝ 2 Measure.fairCoinBool, u ∈ boolFlipSemigroup.domain := fun u ↦
    TauCeti.Semigroups.StronglyContinuousSemigroup.mem_ofBounded_domain boolFlipGen u
  let f_sq : Lp ℝ 2 Measure.fairCoinBool :=
    (memLp_fairCoinBool (fun x ↦ f x ^ 2)).toLp (fun x ↦ f x ^ 2)
  have hfsq_all := ae_fairCoinBool_iff.mp (MemLp.coeFn_toLp
    (memLp_fairCoinBool (fun x ↦ f x ^ 2)))
  have hfsq_eq : (f_sq : Bool → ℝ) =ᵐ[Measure.fairCoinBool] fun x ↦ f x * f x :=
    ae_fairCoinBool_iff.mpr fun x ↦ by
      dsimp only [f_sq]; have hx := hfsq_all x; dsimp only at hx; rw [hx, sq]
  rw [l2CarreDuChamp_eq boolFlipSemigroup (hdom f) (hdom f) (hdom f_sq) hfsq_eq]
  dsimp only; rw [boolFlipSemigroup_generator_apply, boolFlipSemigroup_generator_apply]
  have h1 := ae_fairCoinBool_iff.mp (boolFlipGen_apply_ae f_sq) b
  have h2 := ae_fairCoinBool_iff.mp (boolFlipGen_apply_ae f) b
  have hb1 := hfsq_all b
  have hb2 := hfsq_all (!b)
  dsimp only at h1 h2 hb1 hb2
  rw [h1, h2]; dsimp only [f_sq]; rw [hb1, hb2]; ring

/-- Bakry–Émery curvature condition $CD(2, \infty)$ for `boolFlipSemigroup`. -/
theorem cd_boolFlipSemigroup (f : Lp ℝ 2 Measure.fairCoinBool) (s : ℝ≥0) :
    l2CarreDuChamp boolFlipSemigroup
        (boolFlipSemigroup s f) (boolFlipSemigroup s f) =ᵐ[Measure.fairCoinBool]
      fun b ↦ Real.exp (-2 * 2 * (s : ℝ)) *
        markovL1Op boolFlipSemigroup s (l2CarreDuChampLp boolFlipSemigroup f f) b := by
  have hconst_gam : l2CarreDuChampLp boolFlipSemigroup f f =
      lp2ToLp1 Measure.fairCoinBool
        (Lp.const 2 Measure.fairCoinBool ((1 / 2 : ℝ) * (f false - f true) ^ 2)) := by
    ext1; refine ae_fairCoinBool_iff.mpr fun b ↦ ?_
    have h1 := ae_fairCoinBool_iff.mp (coeFn_l2CarreDuChampLp boolFlipSemigroup f f) b
    have h2 := ae_fairCoinBool_iff.mp (coeFn_lp2ToLp1
      (Lp.const 2 Measure.fairCoinBool ((1 / 2 : ℝ) * (f false - f true) ^ 2))) b
    have h3 := ae_fairCoinBool_iff.mp (coeFn_lpConst Measure.fairCoinBool
      ((1 / 2 : ℝ) * (f false - f true) ^ 2)) b
    rw [h1, h2, h3, l2CarreDuChamp_boolFlipSemigroup f b]
    cases b <;> simp; ring
  rw [hconst_gam, markovL1Op_const isSelfAdjointSemigroup_boolFlipSemigroup
    isMarkovL2Semigroup_boolFlipSemigroup s _]
  refine ae_fairCoinBool_iff.mpr fun b ↦ ?_
  have h2 := ae_fairCoinBool_iff.mp (coeFn_lp2ToLp1
    (Lp.const 2 Measure.fairCoinBool ((1 / 2 : ℝ) * (f false - f true) ^ 2))) b
  have h3 := ae_fairCoinBool_iff.mp (coeFn_lpConst Measure.fairCoinBool
    ((1 / 2 : ℝ) * (f false - f true) ^ 2)) b
  dsimp only
  rw [h2, h3, l2CarreDuChamp_boolFlipSemigroup, ← boolFlipSemigroup.realOperator_coe,
    boolFlipSemigroup_realOperator_apply s.coe_nonneg f (!b),
    boolFlipSemigroup_realOperator_apply s.coe_nonneg f b, Bool.not_not]
  have he : Real.exp (-2 * 2 * (s : ℝ)) = Real.exp (-2 * (s : ℝ)) ^ 2 := by
    rw [← Real.exp_natCast_mul]; congr 1; ring
  rw [he]; cases b <;> simp <;> ring

/-- `boolFlipSemigroup` satisfies `IsSpectralGap boolFlipSemigroup 2`. -/
theorem isSpectralGap_boolFlipSemigroup : IsSpectralGap boolFlipSemigroup 2 := by
  refine ⟨by norm_num, fun f hf t ↦ ?_⟩
  rw [integral_fairCoinBool] at hf
  have hopp : f false = -f true := by linarith
  have hpt : ∀ b : Bool, boolFlipSemigroup t f b = Real.exp (-2 * (t : ℝ)) * f b := fun b ↦ by
    rw [← boolFlipSemigroup.realOperator_coe, boolFlipSemigroup_realOperator_apply t.coe_nonneg f b]
    cases b <;> simp [hopp] <;> ring
  have hnorm : ‖boolFlipSemigroup t f‖ ^ 2 = (Real.exp (-2 * (t : ℝ)) * ‖f‖) ^ 2 := by
    rw [mul_pow, norm_sq_eq_integral_sq, norm_sq_eq_integral_sq,
      integral_fairCoinBool, integral_fairCoinBool, hpt true, hpt false]
    ring
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.exp_nonneg _) (norm_nonneg _))).mp hnorm.le

private lemma boolFlipSemigroup_le_two_of_isSpectralGap {lam : ℝ}
    (hlam : IsSpectralGap boolFlipSemigroup lam) : lam ≤ 2 := by
  let f : Lp ℝ 2 Measure.fairCoinBool :=
    (memLp_fairCoinBool (fun b ↦ if b then (1 : ℝ) else -1)).toLp
      (fun b ↦ if b then (1 : ℝ) else -1)
  have hf_eq : ∀ b : Bool, f b = if b then 1 else -1 :=
    ae_fairCoinBool_iff.mp (MemLp.coeFn_toLp _)
  have hf_int : ∫ b, f b ∂Measure.fairCoinBool = 0 := by
    rw [integral_fairCoinBool, hf_eq true, hf_eq false]; norm_num
  have hf_norm : ‖f‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, norm_sq_eq_integral_sq,
      integral_fairCoinBool, hf_eq true, hf_eq false]; norm_num
  have h1 := hlam.2 f hf_int 1
  have hpt : ∀ b : Bool, boolFlipSemigroup 1 f b = Real.exp (-2) * f b := fun b ↦ by
    rw [← boolFlipSemigroup.realOperator_coe, NNReal.coe_one,
      boolFlipSemigroup_realOperator_apply zero_le_one f b]
    cases b <;> simp [hf_eq true, hf_eq false] <;> ring
  have hl_norm : ‖boolFlipSemigroup 1 f‖ = Real.exp (-2) := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (Real.exp_nonneg _), norm_sq_eq_integral_sq,
      integral_fairCoinBool, hpt true, hpt false, hf_eq true, hf_eq false]
    simp only [Bool.false_eq_true, ↓reduceIte]; ring
  rw [hl_norm, hf_norm, mul_one, NNReal.coe_one, mul_one, Real.exp_le_exp] at h1
  linarith

/-- No spectral gap larger than `2` holds for `boolFlipSemigroup` (specifically `3` fails). -/
theorem not_isSpectralGap_boolFlipSemigroup_three : ¬ IsSpectralGap boolFlipSemigroup 3 :=
  fun h ↦ by linarith [boolFlipSemigroup_le_two_of_isSpectralGap h]

/-- Optimal spectral gap `l2SpectralGap boolFlipSemigroup = 2`. -/
theorem l2SpectralGap_boolFlipSemigroup : l2SpectralGap boolFlipSemigroup = 2 :=
  le_antisymm
    (csSup_le ⟨2, isSpectralGap_boolFlipSemigroup⟩ fun _ hlam ↦
      boolFlipSemigroup_le_two_of_isSpectralGap hlam)
    (le_csSup ⟨2, fun _ hlam ↦ boolFlipSemigroup_le_two_of_isSpectralGap hlam⟩
      isSpectralGap_boolFlipSemigroup)

/-- Counterexample showing that for a general probability density `f_δ`, the unsubtracted bound
`Var_{f_t μ}(g) ≤ 2 t ∫ f_t Γ(g,g) dμ` fails in
`ProbabilityTheory.variance_sub_variance_le_two_mul_integral_l2CarreDuChamp_of_cdZero` without the
initial-variance term `Var_{f_δ μ}(P_{t-δ} g)` (witnessed by `boolFlipSemigroup` with `f_δ = 1`,
`g = ±1`, `δ = 1/100`, `t = 1/10`). -/
theorem not_variance_le_two_mul_integral_l2CarreDuChamp_of_cdZero_boolFlipSemigroup :
    ∃ (δ t : ℝ) (f_δ g g_sq : Lp ℝ 2 Measure.fairCoinBool),
      0 < δ ∧ δ < t ∧
      f_δ ∈ boolFlipSemigroup.domain ∧ 0 ≤ᵐ[Measure.fairCoinBool] f_δ ∧
      ∫ b, f_δ b ∂Measure.fairCoinBool = 1 ∧
      MemLp (fun b ↦ f_δ b ^ 2) 2 Measure.fairCoinBool ∧
      g ∈ boolFlipSemigroup.domain ∧ g_sq ∈ boolFlipSemigroup.domain ∧
      (g_sq : Bool → ℝ) =ᵐ[Measure.fairCoinBool] (fun b ↦ g b ^ 2) ∧
      (∀ r ∈ Set.Icc 0 (t - δ), ∃ u ∈ boolFlipSemigroup.domain,
        (u : Bool → ℝ) =ᵐ[Measure.fairCoinBool]
          fun b ↦ boolFlipSemigroup.realOperator r g b ^ 2) ∧
      (∀ r ∈ Set.Icc 0 (t - δ),
        l2CarreDuChamp boolFlipSemigroup (boolFlipSemigroup.realOperator r g)
          (boolFlipSemigroup.realOperator r g) ≤ᵐ[Measure.fairCoinBool]
          markovL1Op boolFlipSemigroup r (l2CarreDuChampLp boolFlipSemigroup g g)) ∧
      ¬ (Var[g; Measure.fairCoinBool.withDensity
            (fun x ↦ ENNReal.ofReal (boolFlipSemigroup.realOperator (t - δ) f_δ x))] ≤
          2 * t * ∫ x, boolFlipSemigroup.realOperator (t - δ) f_δ x *
            l2CarreDuChamp boolFlipSemigroup g g x ∂Measure.fairCoinBool) := by
  have hdom : ∀ u : Lp ℝ 2 Measure.fairCoinBool, u ∈ boolFlipSemigroup.domain := fun u ↦
    TauCeti.Semigroups.StronglyContinuousSemigroup.mem_ofBounded_domain boolFlipGen u
  let f_δ : Lp ℝ 2 Measure.fairCoinBool := Lp.const 2 Measure.fairCoinBool (1 : ℝ)
  let g : Lp ℝ 2 Measure.fairCoinBool :=
    (memLp_fairCoinBool (fun b ↦ if b then (1 : ℝ) else -1)).toLp
      (fun b ↦ if b then (1 : ℝ) else -1)
  let g_sq : Lp ℝ 2 Measure.fairCoinBool := Lp.const 2 Measure.fairCoinBool (1 : ℝ)
  refine ⟨1 / 100, 1 / 10, f_δ, g, g_sq, by norm_num, by norm_num, hdom f_δ,
    (coeFn_lpConst Measure.fairCoinBool 1).mono
      (fun _ hx ↦ by dsimp only at hx ⊢; rw [hx]; norm_num),
    ?_, memLp_fairCoinBool _, hdom g, hdom g_sq, ?_, ?_, ?_, ?_⟩
  · rw [integral_fairCoinBool,
      ae_fairCoinBool_iff.mp (coeFn_lpConst Measure.fairCoinBool 1) true,
      ae_fairCoinBool_iff.mp (coeFn_lpConst Measure.fairCoinBool 1) false]
    norm_num
  · refine ae_fairCoinBool_iff.mpr fun b ↦ ?_
    have h1 := ae_fairCoinBool_iff.mp (coeFn_lpConst Measure.fairCoinBool 1) b
    have h2 := ae_fairCoinBool_iff.mp (MemLp.coeFn_toLp
      (memLp_fairCoinBool (fun b ↦ if b then (1 : ℝ) else -1))) b
    dsimp only [g_sq, g] at h1 h2 ⊢
    rw [h1, h2]; cases b <;> norm_num
  · intro r _
    exact ⟨(memLp_fairCoinBool (fun b ↦ boolFlipSemigroup.realOperator r g b ^ 2)).toLp _,
      hdom _, MemLp.coeFn_toLp _⟩
  · intro r hr
    have hcd := cd_boolFlipSemigroup g r.toNNReal
    rw [← boolFlipSemigroup.realOperator_coe, Real.coe_toNNReal r hr.1] at hcd
    refine hcd.mono fun b hb ↦ ?_
    rw [hb]
    have hm_nn := ae_fairCoinBool_iff.mp
      (markovL1Op_nonneg isSelfAdjointSemigroup_boolFlipSemigroup
        isMarkovL2Semigroup_boolFlipSemigroup r
        ((coeFn_l2CarreDuChampLp boolFlipSemigroup g g).mono fun x hx ↦ by
          rw [hx, l2CarreDuChamp_boolFlipSemigroup]; positivity)) b
    have hexp : Real.exp (-2 * 2 * r) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by norm_num) hr.1)
    exact mul_le_of_le_one_left hm_nn hexp
  · have hft : boolFlipSemigroup.realOperator ((1 / 10 : ℝ) - 1 / 100) f_δ =
        Lp.const 2 Measure.fairCoinBool (1 : ℝ) :=
      isMarkovL2Semigroup_boolFlipSemigroup.realOperator_const _ 1
    have hdens : Measure.fairCoinBool.withDensity
        (fun x ↦ ENNReal.ofReal
          (boolFlipSemigroup.realOperator ((1 / 10 : ℝ) - 1 / 100) f_δ x)) =
        Measure.fairCoinBool := by
      rw [hft]
      refine (withDensity_congr_ae ((coeFn_lpConst Measure.fairCoinBool 1).mono fun x hx ↦ by
        dsimp only at hx ⊢; rw [hx, Pi.one_apply, ENNReal.ofReal_one])).trans withDensity_one
    rw [hdens, variance_eq_sub (Lp.memLp g)]
    have hg_eq : ∀ b : Bool, g b = if b then 1 else -1 :=
      ae_fairCoinBool_iff.mp (MemLp.coeFn_toLp _)
    have hmean : ∫ b, g b ∂Measure.fairCoinBool = 0 := by
      rw [integral_fairCoinBool, hg_eq true, hg_eq false]; norm_num
    have hsq : ∫ b, ((g : Bool → ℝ) ^ 2) b ∂Measure.fairCoinBool = 1 := by
      rw [integral_fairCoinBool]
      simp only [Pi.pow_apply, hg_eq true, hg_eq false]; norm_num
    have hgam : ∫ x, boolFlipSemigroup.realOperator ((1 / 10 : ℝ) - 1 / 100) f_δ x *
        l2CarreDuChamp boolFlipSemigroup g g x ∂Measure.fairCoinBool = 2 := by
      rw [hft, integral_fairCoinBool,
        ae_fairCoinBool_iff.mp (coeFn_lpConst Measure.fairCoinBool 1) true,
        ae_fairCoinBool_iff.mp (coeFn_lpConst Measure.fairCoinBool 1) false,
        l2CarreDuChamp_boolFlipSemigroup, l2CarreDuChamp_boolFlipSemigroup]
      simp only [Bool.not_true, Bool.not_false, hg_eq true, hg_eq false]; norm_num
    rw [hsq, hmean, hgam]; norm_num

end BoolFlipWitness

end ProbabilityTheory

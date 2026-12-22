module

public import PaperLib.Probability.CentralLimitTheorem.Edgeworth
public import Mathlib.Probability.Distributions.Gamma
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic
public import TauCeti.MeasureTheory.Group.Convolution.Power
public import TauCeti.Probability.Distributions.Rademacher.Basic

import PaperLib.Probability.CentralLimitTheorem.BerryEsseen.MethodOfMoments
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import TauCeti.Probability.Cdf
import TauCeti.Probability.Distributions.Affine
import TauCeti.Probability.Distributions.Binomial.Basic
import TauCeti.Probability.Distributions.Gamma.Basic
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.Independence.ConvolutionPower

/-!
# Uniform One-Term Edgeworth Expansion under Cramér's Condition

Uniform `o(n^{-1/2})` one-term Edgeworth expansion (Petrov, *Sums of Independent Random Variables*,
Ch. VI, Thm. 7) for standardized sums of independent identically distributed real random variables
under finite third absolute moment and `ProbabilityTheory.IsCramerNonlattice`:

1. **Uniform one-term Edgeworth expansion & i.i.d. corollary**: standardized and general uniform
   expansions, eventual `ε / √n` uniform bound
   `ProbabilityTheory.eventually_abs_cdf_convolutionPower_sub_edgeworthOneTermCDF_le`, and
   random-variable corollary
   `ProbabilityTheory.tendsto_sqrt_mul_sSup_abs_measureReal_iid_sum_sub_edgeworthOneTermCDF`.
2. **Concrete distributions & lattice sharpness**: specialization to `gaussianReal 0 1` (`γ₁ = 0`)
   and `gammaMeasure 1 1` (`γ₁ = 2`), and lattice counterexample on
   `TauCeti.Probability.rademacherMeasure` proving necessity of Cramér's condition.

## Main declarations

* `ProbabilityTheory.tendsto_sqrt_mul_sSup_abs_cdf_convolutionPower_sub_edgeworthOneTermCDF_std`:
  uniform `o(n^{-1/2})` one-term Edgeworth expansion for mean-zero unit-variance nonlattice laws.
* `ProbabilityTheory.tendsto_sqrt_mul_sSup_abs_cdf_convolutionPower_sub_edgeworthOneTermCDF`,
  `ProbabilityTheory.eventually_abs_cdf_convolutionPower_sub_edgeworthOneTermCDF_le`: general
  convolution-power uniform one-term Edgeworth expansion and eventual `ε / √n` bound.
* `ProbabilityTheory.tendsto_sqrt_mul_sSup_abs_measureReal_iid_sum_sub_edgeworthOneTermCDF`:
  uniform one-term Edgeworth expansion for standardized sums of `iIndepFun` / `IdentDistrib` real
  random variables.
* `ProbabilityTheory.isCramerNonlattice_gaussianReal`,
  `ProbabilityTheory.integral_pow_three_gaussianReal_zero_one`,
  `ProbabilityTheory.tendsto_edgeworthOneTerm_gaussianReal`: Cramér's condition, vanishing third
  moment, and one-term Edgeworth expansion for Gaussian laws.
* `ProbabilityTheory.not_isCramerNonlattice_rademacherMeasure`,
  `ProbabilityTheory.rademacherMeasure_convolutionPower_two_mul_zero`,
  `ProbabilityTheory.not_tendsto_edgeworthOneTerm_rademacherMeasure`: lattice failure of Cramér's
  condition, exact even central point mass, and uniform `1 / (2 √2)` lower bound on
  `√(2(k + 1)) * |F_{2(k+1)}(0) - G_{2(k+1)}(0)|`.

## References

* Shaul K. Bar-Lev, Linard Hoessly, *Exact two-sided p-values in natural exponential families:
  coincidence, non-uniqueness, and sample-size stability*, arXiv:2608.28221 (2026) (source
  licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ComplexConjugate ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### 1. Standardized, General, and Random-Variable Uniform Expansions -/

private lemma charFun_gaussianReal_zero_one (t : ℝ) :
    charFun (gaussianReal 0 1) t = Complex.exp (-((t : ℂ) ^ 2 / 2)) := by
  rw [charFun_gaussianReal]; congr 1; simp

private lemma norm_exp_neg_sq_div_two_cplx (t : ℝ) :
    ‖Complex.exp (-((t : ℂ) ^ 2 / 2))‖ = Real.exp (-(t ^ 2 / 2)) := by
  rw [show -((t : ℂ) ^ 2 / 2) = ((-(t ^ 2 / 2) : ℝ) : ℂ) by push_cast; ring,
    Complex.norm_exp_ofReal]

private lemma charFun_convolutionPower_div_sqrt (ν : Measure ℝ) [IsFiniteMeasure ν]
    (n : ℕ) (t : ℝ) :
    charFun ((ν.convolutionPower n).map (fun s : ℝ ↦ s / Real.sqrt (n : ℝ))) t =
      (charFun ν (t / Real.sqrt (n : ℝ))) ^ n := by
  rw [show (fun s : ℝ ↦ s / Real.sqrt (n : ℝ)) = fun s : ℝ ↦ (Real.sqrt (n : ℝ))⁻¹ * s by
    ext s; ring, charFun_map_mul, Measure.charFun_convolutionPower, div_eq_inv_mul]

private noncomputable abbrev edgeworthCF (c t : ℝ) : ℂ :=
  Complex.exp (-((t : ℂ) ^ 2 / 2)) * (1 - Complex.I * (c : ℂ) * (t : ℂ) ^ 3)

private lemma hasDerivAt_exp_neg_sq_div (a t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Real.exp (-(s ^ 2 / a)))
      (Real.exp (-(t ^ 2 / a)) * (-(2 * t / a))) t := by
  convert (((hasDerivAt_pow 2 t).div_const a).neg).exp using 2; ring

private lemma integrableOn_edgeworth_diff_Ioc (ρ : Measure ℝ) [IsFiniteMeasure ρ] (c T : ℝ)
    (hint : IntegrableOn (fun t : ℝ ↦ ‖charFun ρ t - charFun (gaussianReal 0 1) t‖ / t)
      (Set.Ioc 0 T)) :
    IntegrableOn (fun t : ℝ ↦ ‖charFun ρ t - edgeworthCF c t‖ / t) (Set.Ioc 0 T) := by
  have hdiff : IntegrableOn (fun t : ℝ ↦ |c| * t ^ 2 * Real.exp (-(t ^ 2 / 2))) (Set.Ioc 0 T) :=
    (by fun_prop : Continuous fun t : ℝ ↦ |c| * t ^ 2 * Real.exp (-(t ^ 2 / 2))).integrableOn_Ioc
  refine (hint.add hdiff).mono' ((((measurable_charFun.sub
      (by fun_prop)).norm).div measurable_id).aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  have ht_pos : 0 < t := ht.1
  rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (norm_nonneg _) ht_pos.le)]
  have htri : ‖charFun ρ t - edgeworthCF c t‖ ≤
      ‖charFun ρ t - charFun (gaussianReal 0 1) t‖ +
        ‖charFun (gaussianReal 0 1) t - edgeworthCF c t‖ :=
    (show charFun ρ t - edgeworthCF c t = (charFun ρ t - charFun (gaussianReal 0 1) t) +
      (charFun (gaussianReal 0 1) t - edgeworthCF c t) by ring) ▸ norm_add_le _ _
  have hrem : ‖charFun (gaussianReal 0 1) t - edgeworthCF c t‖ / t =
      |c| * t ^ 2 * Real.exp (-(t ^ 2 / 2)) := by
    rw [charFun_gaussianReal_zero_one, show Complex.exp (-((t : ℂ) ^ 2 / 2)) - edgeworthCF c t =
        Complex.exp (-((t : ℂ) ^ 2 / 2)) * (Complex.I * (c : ℂ) * (t : ℂ) ^ 3) by
        dsimp only [edgeworthCF]; ring,
      norm_mul, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
      norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht_pos,
      norm_exp_neg_sq_div_two_cplx]
    field_simp [ht_pos.ne']
  rw [Pi.add_apply]
  exact (div_le_div_of_nonneg_right htri ht_pos.le).trans_eq (by rw [add_div, hrem])

private lemma bddAbove_range_abs_cdf_sub_edgeworthOneTermCDF (ρ : Measure ℝ)
    (γ₁ : ℝ) (n : ℕ) :
    BddAbove (Set.range fun y : ℝ ↦ |cdf ρ y - edgeworthOneTermCDF γ₁ n y|) := by
  refine ⟨1 + |γ₁| / 6, ?_⟩; rintro _ ⟨u, rfl⟩; dsimp only
  have h1 : |cdf ρ u - cdf (gaussianReal 0 1) u| ≤ 1 := abs_le.mpr
    ⟨by linarith [cdf_nonneg ρ u, cdf_le_one (gaussianReal 0 1) u],
      by linarith [cdf_le_one ρ u, cdf_nonneg (gaussianReal 0 1) u]⟩
  rw [show cdf ρ u - edgeworthOneTermCDF γ₁ n u = (cdf ρ u - cdf (gaussianReal 0 1) u) -
    (edgeworthOneTermCDF γ₁ n u - cdf (gaussianReal 0 1) u) by ring]
  exact (abs_sub _ _).trans (add_le_add h1 (abs_edgeworthOneTermCDF_sub_cdf_le γ₁ n u))

private lemma integral_pow_five_mul_exp_neg_sq_div_four_le (T : ℝ) :
    ∫ t in (0 : ℝ)..T, t ^ 5 * Real.exp (-(t ^ 2 / 4)) ≤ 64 := by
  have hd (t : ℝ) (_ : t ∈ Set.uIcc (0 : ℝ) T) :
      HasDerivAt (fun s : ℝ ↦ -2 * (s ^ 4 + 8 * s ^ 2 + 32) * Real.exp (-(s ^ 2 / 4)))
        (t ^ 5 * Real.exp (-(t ^ 2 / 4))) t := by
    convert ((((hasDerivAt_pow 4 t).add ((hasDerivAt_pow 2 t).const_mul 8)).add
        (hasDerivAt_const t 32)).const_mul (-2)).mul (hasDerivAt_exp_neg_sq_div 4 t) using 1
    dsimp only [Pi.add_apply]; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((by fun_prop : Continuous fun s : ℝ ↦ s ^ 5 * Real.exp (-(s ^ 2 / 4))).intervalIntegrable 0 T)]
  norm_num; linarith [show 0 ≤ (T ^ 4 + 8 * T ^ 2 + 32) * Real.exp (-(T ^ 2 / 4)) by positivity]

private lemma integral_pow_three_mul_exp_neg_sq_div_two_le (T : ℝ) :
    ∫ t in (0 : ℝ)..T, t ^ 3 * Real.exp (-(t ^ 2 / 2)) ≤ 2 := by
  have hd (t : ℝ) (_ : t ∈ Set.uIcc (0 : ℝ) T) :
      HasDerivAt (fun s : ℝ ↦ -(s ^ 2 + 2) * Real.exp (-(s ^ 2 / 2)))
        (t ^ 3 * Real.exp (-(t ^ 2 / 2))) t := by
    convert (((hasDerivAt_pow 2 t).add (hasDerivAt_const t 2)).neg).mul
        (hasDerivAt_exp_neg_sq_div 2 t) using 1
    dsimp only [Pi.neg_apply, Pi.add_apply]; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((by fun_prop : Continuous fun s : ℝ ↦ s ^ 3 * Real.exp (-(s ^ 2 / 2))).intervalIntegrable 0 T)]
  norm_num; linarith [show 0 ≤ (T ^ 2 + 2) * Real.exp (-(T ^ 2 / 2)) by positivity]

private lemma integral_sq_mul_exp_neg_sq_div_two_le {T : ℝ} (hT : 0 ≤ T) :
    ∫ t in (0 : ℝ)..T, t ^ 2 * Real.exp (-(t ^ 2 / 2)) ≤ 8 * Real.sqrt Real.pi := by
  have hmono : ∫ t in (0 : ℝ)..T, t ^ 2 * Real.exp (-(t ^ 2 / 2)) ≤
      ∫ t in (0 : ℝ)..T, 4 * Real.exp (-(t ^ 2 / 4)) :=
    intervalIntegral.integral_mono_on hT
      ((by fun_prop : Continuous fun t : ℝ ↦ t ^ 2 * Real.exp (-(t ^ 2 / 2))).intervalIntegrable
        0 T)
      ((by fun_prop : Continuous fun t : ℝ ↦ 4 * Real.exp (-(t ^ 2 / 4))).intervalIntegrable 0 T)
      fun t _ ↦ ((mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (t ^ 2 / 4)] :
        t ^ 2 ≤ 4 * Real.exp (t ^ 2 / 4)) (Real.exp_pos _).le).trans_eq
        (by rw [mul_assoc, ← Real.exp_add]; congr 1; congr 1; ring))
  rw [intervalIntegral.integral_const_mul] at hmono
  have hfull : ∫ t in (0 : ℝ)..T, Real.exp (-(t ^ 2 / 4)) ≤ 2 * Real.sqrt Real.pi := by
    rw [intervalIntegral.integral_of_le hT, setIntegral_congr_fun measurableSet_Ioc
      (fun t _ ↦ show Real.exp (-(t ^ 2 / 4)) = Real.exp (-(4⁻¹ : ℝ) * t ^ 2) by congr 1; ring)]
    refine (setIntegral_le_integral (integrable_exp_neg_mul_sq (by norm_num))
      (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)).trans_eq ?_
    rw [integral_gaussian, show Real.pi / (4 : ℝ)⁻¹ = 4 * Real.pi by ring,
      Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  linarith

private lemma norm_charFun_sub_one_le_sq_div_two {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hint2 : Integrable (fun x : ℝ ↦ |x| ^ 2) ν) (hmean : ∫ x : ℝ, x ∂ν = 0)
    (hvar : ∫ x : ℝ, x ^ 2 ∂ν = 1) (u : ℝ) : ‖charFun ν u - 1‖ ≤ u ^ 2 / 2 := by
  have hle := norm_charFun_sub_charFunTaylorPoly_le (n := 1) hint2 u
  rw [charFunTaylorPoly_succ, charFunTaylorPoly_zero_left] at hle
  simpa [hmean, hvar, probReal_univ, show (2 : ℕ).factorial = 2 by decide] using hle

private lemma exists_cubic_tail_bound_of_integrable_abs_pow_three {ν : Measure ℝ}
    [IsProbabilityMeasure ν] (hint3 : Integrable (fun x : ℝ ↦ |x| ^ 3) ν)
    (hmean : ∫ x : ℝ, x ∂ν = 0) (hvar : ∫ x : ℝ, x ^ 2 ∂ν = 1) {η : ℝ} (hη : 0 < η) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ δ₀ ≤ 1 ∧ δ₀ * (|∫ x : ℝ, x ^ 3 ∂ν| / 6 + η + δ₀ / 4) ≤ 1 / 4 ∧
      ∀ u : ℝ, 0 ≤ u → u ≤ δ₀ → ‖charFun ν u - (1 - (u : ℂ) ^ 2 / 2 -
        Complex.I * ((∫ x : ℝ, x ^ 3 ∂ν : ℝ) : ℂ) * (u : ℂ) ^ 3 / 6)‖ ≤ η * u ^ 3 := by
  let γ₁ : ℝ := ∫ x : ℝ, x ^ 3 ∂ν; let K₃ : ℝ := ∫ x : ℝ, |x| ^ 3 ∂ν
  let tail : ℕ → ℝ → ℝ := fun M x ↦ ({x : ℝ | (M : ℝ) < |x|}).indicator (fun y ↦ |y| ^ 3) x
  have htail_lim : Tendsto (fun M : ℕ ↦ ∫ x : ℝ, tail M x ∂ν) atTop (𝓝 0) := by
    rw [← integral_zero ℝ ℝ]
    refine tendsto_integral_of_dominated_convergence (fun x : ℝ ↦ |x| ^ 3) (fun M ↦
      hint3.aestronglyMeasurable.indicator (measurableSet_lt measurable_const
        continuous_abs.measurable)) hint3 (fun M ↦ ae_of_all _ fun x ↦ by
      rw [Real.norm_of_nonneg (Set.indicator_nonneg (fun _ _ ↦ by positivity) _)]
      exact Set.indicator_le_self' (fun _ _ ↦ by positivity) x) (ae_of_all _ fun x ↦
        tendsto_const_nhds.congr' <| by
          filter_upwards [eventually_gt_atTop (Nat.ceil |x| + 1)] with M hM
          exact (Set.indicator_of_notMem (not_lt.mpr ((Nat.le_ceil |x|).trans
            (by exact_mod_cast (by omega : Nat.ceil |x| ≤ M)))) _).symm)
  obtain ⟨M, hM⟩ := (htail_lim.eventually (Iio_mem_nhds hη)).exists
  let δ₀ : ℝ := min 1 (min (η / ((M : ℝ) * K₃ + 1)) (1 / (4 * (|γ₁| / 6 + η + 1))))
  have hpos : (0 : ℝ) < |γ₁| / 6 + η + 1 := by positivity
  have hδ1 : δ₀ ≤ 1 := min_le_left _ _
  refine ⟨δ₀, by positivity, hδ1, (mul_le_mul ((min_le_right _ _).trans (min_le_right _ _))
    (show |γ₁| / 6 + η + δ₀ / 4 ≤ |γ₁| / 6 + η + 1 by linarith) (by positivity)
    (by positivity)).trans_eq (by field_simp [hpos.ne']), fun u hu0 huδ ↦ ?_⟩
  have hpoly3 : charFunTaylorPoly ν 3 u =
      1 - (u : ℂ) ^ 2 / 2 - Complex.I * (γ₁ : ℂ) * (u : ℂ) ^ 3 / 6 := by
    rw [charFunTaylorPoly_def, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_one]
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_one, mul_one,
      integral_const, probReal_univ, smul_eq_mul, Nat.factorial_one, Complex.ofReal_one, hmean,
      Complex.ofReal_zero, mul_zero, add_zero, Nat.factorial_two, Nat.cast_ofNat, hvar,
      show (3 : ℕ).factorial = 6 by decide, mul_pow]
    rw [Complex.I_sq, pow_succ Complex.I 2, Complex.I_sq]; push_cast [γ₁]; ring
  let D : ℝ → ℂ := fun x ↦ Complex.exp (Complex.I * ((u * x : ℝ) : ℂ)) -
    ∑ k ∈ Finset.range 4, (Complex.I * ((u * x : ℝ) : ℂ)) ^ k / (k.factorial : ℂ)
  have hterm_eq (k : ℕ) : (fun x : ℝ ↦ (Complex.I * ((u * x : ℝ) : ℂ)) ^ k / (k.factorial : ℂ)) =
      fun x : ℝ ↦ ((Complex.I * u) ^ k / (k.factorial : ℂ)) * ((x ^ k : ℝ) : ℂ) :=
    funext fun _ ↦ by simp only [Complex.ofReal_pow, Complex.ofReal_mul]; ring
  have hdiff_eq : charFun ν u - charFunTaylorPoly ν 3 u = ∫ x : ℝ, D x ∂ν := by
    have hti : ∀ k ∈ Finset.range 4,
        Integrable (fun x : ℝ ↦ (Complex.I * ((u * x : ℝ) : ℂ)) ^ k / (k.factorial : ℂ)) ν :=
      fun k hk ↦ (hterm_eq k).symm ▸ (Complex.ofRealCLM.integrable_comp
        (integrable_pow_of_integrable_abs_pow (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
          hint3)).const_mul _
    have hexp : Integrable (fun x : ℝ ↦ Complex.exp (Complex.I * ((u * x : ℝ) : ℂ))) ν :=
      Integrable.of_bound (Complex.continuous_exp.comp (by fun_prop)).aestronglyMeasurable 1
        (ae_of_all _ fun _ ↦ by rw [mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I])
    rw [integral_sub hexp (integrable_finsetSum _ hti), integral_finsetSum _ hti,
      charFun_apply_real, charFunTaylorPoly_def]; congr 1
    · exact integral_congr_ae (ae_of_all _ fun _ ↦ congrArg Complex.exp (by push_cast; ring))
    · exact Finset.sum_congr rfl fun k _ ↦ by
        rw [hterm_eq k, integral_const_mul, integral_complex_ofReal]
  have hpt_bd (x : ℝ) : ‖D x‖ ≤ (u ^ 4 * (M : ℝ) / 24) * |x| ^ 3 + (u ^ 3 / 3) * tail M x := by
    rcases le_or_gt |x| (M : ℝ) with hxM | hxM
    · have h4 : ‖D x‖ ≤ u ^ 4 * |x| ^ 4 / 24 :=
        (norm_exp_I_mul_sub_sum_range_le 3 (u * x)).trans_eq (by
          rw [abs_mul, abs_of_nonneg hu0, mul_pow, show (3 + 1 : ℕ).factorial = 24 by decide]
          norm_num)
      exact h4.trans (le_add_of_le_of_nonneg ((show u ^ 4 * |x| ^ 4 / 24 =
        (u ^ 4 * |x| / 24) * |x| ^ 3 by ring).symm ▸ by gcongr)
        (mul_nonneg (by positivity) (Set.indicator_nonneg (fun _ _ ↦ by positivity) _)))
    · have h3_raw : ‖Complex.exp (Complex.I * ((u * x : ℝ) : ℂ)) - ∑ k ∈ Finset.range 3,
          (Complex.I * ((u * x : ℝ) : ℂ)) ^ k / (k.factorial : ℂ)‖ ≤ |u * x| ^ 3 / 6 := by
        simpa [show (3 : ℕ).factorial = 6 by decide] using norm_exp_I_mul_sub_sum_range_le 2 (u * x)
      have hterm3 : ‖(Complex.I * ((u * x : ℝ) : ℂ)) ^ 3 / ((3 : ℕ).factorial : ℂ)‖ =
          |u * x| ^ 3 / 6 := by simp [Complex.norm_I, show (3 : ℕ).factorial = 6 by decide]
      rw [show D x = (Complex.exp (Complex.I * ((u * x : ℝ) : ℂ)) - ∑ k ∈ Finset.range 3,
          (Complex.I * ((u * x : ℝ) : ℂ)) ^ k / (k.factorial : ℂ)) -
          (Complex.I * ((u * x : ℝ) : ℂ)) ^ 3 / ((3 : ℕ).factorial : ℂ) from by
            dsimp only [D]; rw [Finset.sum_range_succ]; ring,
        show tail M x = |x| ^ 3 from Set.indicator_of_mem hxM _]
      have hcomb : |u * x| ^ 3 / 6 + |u * x| ^ 3 / 6 = u ^ 3 / 3 * |x| ^ 3 := by
        rw [abs_mul, abs_of_nonneg hu0, mul_pow]; ring
      linarith [norm_sub_le (Complex.exp (Complex.I * ((u * x : ℝ) : ℂ)) - ∑ k ∈ Finset.range 3,
        (Complex.I * ((u * x : ℝ) : ℂ)) ^ k / (k.factorial : ℂ))
        ((Complex.I * ((u * x : ℝ) : ℂ)) ^ 3 / ((3 : ℕ).factorial : ℂ)),
        show 0 ≤ (u ^ 4 * (M : ℝ) / 24) * |x| ^ 3 by positivity]
  have hti : Integrable (tail M) ν :=
    hint3.indicator (measurableSet_lt measurable_const continuous_abs.measurable)
  have hnorm_le : ‖charFun ν u - charFunTaylorPoly ν 3 u‖ ≤
      (u ^ 4 * (M : ℝ) / 24) * K₃ + (u ^ 3 / 3) * ∫ x : ℝ, tail M x ∂ν :=
    hdiff_eq ▸ (norm_integral_le_of_norm_le ((hint3.const_mul _).add (hti.const_mul _))
      (ae_of_all _ hpt_bd)).trans_eq ((integral_add (hint3.const_mul _)
        (hti.const_mul _)).trans (by rw [integral_const_mul, integral_const_mul]))
  have hK₃_nn : 0 ≤ K₃ := integral_nonneg fun _ ↦ pow_nonneg (abs_nonneg _) 3
  have hM_le : u * ((M : ℝ) * K₃) ≤ η := by
    refine (mul_le_mul_of_nonneg_right (huδ.trans ((min_le_right _ _).trans (min_le_left _ _)))
      (by positivity)).trans ?_
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    linarith [show η * ((M : ℝ) * K₃ + 1) = η * ((M : ℝ) * K₃) + η by ring]
  have h1 := (by ring : (u ^ 4 * (M : ℝ) / 24) * K₃ = (u * ((M : ℝ) * K₃)) / 24 * u ^ 3).symm ▸
    mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hM_le (by norm_num)) (pow_nonneg hu0 3)
  have h2 := (by ring : (u ^ 3 / 3) * ∫ x : ℝ, tail M x ∂ν = ((∫ x : ℝ, tail M x ∂ν) / 3) *
    u ^ 3).symm ▸ mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hM.le (by norm_num))
      (pow_nonneg hu0 3)
  rw [hpoly3] at hnorm_le; dsimp only [γ₁] at hnorm_le
  nlinarith [hnorm_le, h1, h2, pow_nonneg hu0 3]

private lemma norm_pow_charFun_sub_edgeworth_div_le {ν : Measure ℝ}
    {γ₁ δ₀ η : ℝ} (hη : 0 < η) (hδ₀_pos : 0 < δ₀) (hδ₀1 : δ₀ ≤ 1)
    (hδ₀q : δ₀ * (|γ₁| / 6 + η + δ₀ / 4) ≤ 1 / 4)
    (h1 : ∀ u : ℝ, ‖charFun ν u - 1‖ ≤ u ^ 2 / 2)
    (h3 : ∀ u : ℝ, 0 ≤ u → u ≤ δ₀ →
      ‖charFun ν u - (1 - (u : ℂ) ^ 2 / 2 - Complex.I * (γ₁ : ℂ) * (u : ℂ) ^ 3 / 6)‖ ≤ η * u ^ 3)
    {n : ℕ} (hn : 1 ≤ n) {t : ℝ} (ht_pos : 0 < t) (ht_le : t ≤ δ₀ * Real.sqrt n) :
    ‖(charFun ν (t / Real.sqrt n)) ^ n - edgeworthCF (γ₁ / (6 * Real.sqrt n)) t‖ / t ≤
      ((|γ₁| / 6 + η + δ₀ / 4) ^ 2 / (n : ℝ)) * (t ^ 5 * Real.exp (-(t ^ 2 / 4))) +
        (1 / (4 * (n : ℝ))) * (t ^ 3 * Real.exp (-(t ^ 2 / 2))) +
        (η / Real.sqrt n) * (t ^ 2 * Real.exp (-(t ^ 2 / 2))) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsqn_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  have hsqn2 : Real.sqrt n ^ 2 = n := Real.sq_sqrt (Nat.cast_nonneg n)
  let u : ℝ := t / Real.sqrt n; have hu_pos : 0 < u := div_pos ht_pos hsqn_pos
  have hu_le : u ≤ δ₀ := (div_le_iff₀ hsqn_pos).mpr ht_le; let w : ℂ := charFun ν u - 1
  have hw_half : ‖w‖ ≤ 1 / 2 := (h1 u).trans (by nlinarith [hu_pos, hu_le.trans hδ₀1])
  have hpow_exp : (charFun ν u) ^ n = Complex.exp ((n : ℂ) * Complex.log (1 + w)) := by
    have h1w : 1 + w ≠ 0 := fun h0 ↦ by
      have hsub := norm_sub_norm_le (1 : ℂ) (-w)
      rw [sub_neg_eq_add, h0, norm_zero, norm_neg, norm_one] at hsub; linarith
    rw [show charFun ν u =
        1 + w by dsimp only [w]; ring, Complex.exp_natCast_mul, Complex.exp_log h1w]
  let e : ℂ := (Complex.log (1 + w) - w) +
    (w - (-((u : ℂ) ^ 2 / 2) - Complex.I * (γ₁ : ℂ) * (u : ℂ) ^ 3 / 6))
  have he_bd : ‖e‖ ≤ u ^ 4 / 4 + η * u ^ 3 := by
    have hinv : (1 - ‖w‖)⁻¹ ≤ 2 := by rw [inv_le_comm₀ (by linarith) two_pos]; linarith
    refine (norm_add_le _ _).trans (add_le_add ((Complex.norm_log_one_add_sub_self_le
      (lt_of_le_of_lt hw_half (by norm_num))).trans ((div_le_div_of_nonneg_right (mul_le_mul
        (pow_le_pow_left₀ (norm_nonneg _) (h1 u) 2) hinv (inv_nonneg.mpr (by linarith))
        (by positivity)) (by norm_num)).trans_eq (by ring))) ?_)
    simpa only [w, show charFun ν u - 1 - (-((u : ℂ) ^ 2 / 2) - Complex.I * (γ₁ : ℂ) *
      (u : ℂ) ^ 3 / 6) = charFun ν u - (1 - (u : ℂ) ^ 2 / 2 - Complex.I * (γ₁ : ℂ) *
      (u : ℂ) ^ 3 / 6) by ring] using h3 u hu_pos.le hu_le
  have hnu3 : (n : ℝ) * u ^ 3 = t ^ 3 / Real.sqrt n := by
    dsimp only [u]; rw [div_pow, pow_succ (Real.sqrt n) 2, hsqn2]
    field_simp [hn_pos.ne', hsqn_pos.ne']
  have hnu4 : (n : ℝ) * u ^ 4 = t ^ 4 / (n : ℝ) := by
    dsimp only [u]; rw [div_pow, show Real.sqrt n ^ 4 = (Real.sqrt n ^ 2) ^ 2 by ring, hsqn2]
    field_simp [hn_pos.ne']
  let z : ℂ := -Complex.I * ((γ₁ / (6 * Real.sqrt n) : ℝ) : ℂ) * (t : ℂ) ^ 3 + (n : ℂ) * e
  have hnlog : (n : ℂ) * Complex.log (1 + w) = -((t : ℂ) ^ 2 / 2) + z := by
    have hnu2c : (n : ℂ) * ((u : ℂ) ^ 2 / 2) = (t : ℂ) ^ 2 / 2 := by
      exact_mod_cast (by dsimp only [u]; rw [div_pow, hsqn2]; field_simp [hn_pos.ne'] :
        (n : ℝ) * (u ^ 2 / 2) = t ^ 2 / 2)
    have hnu3c : (n : ℂ) * (Complex.I * (γ₁ : ℂ) * (u : ℂ) ^ 3 / 6) =
        Complex.I * ((γ₁ / (6 * Real.sqrt n) : ℝ) : ℂ) * (t : ℂ) ^ 3 := by
      rw [show (n : ℂ) * (Complex.I * (γ₁ : ℂ) * (u : ℂ) ^ 3 / 6) =
          Complex.I * (γ₁ : ℂ) * (((n : ℝ) * u ^ 3 : ℝ) : ℂ) / 6 by push_cast; ring, hnu3]
      push_cast; ring
    rw [show Complex.log (1 + w) = -((u : ℂ) ^ 2 / 2) -
        Complex.I * (γ₁ : ℂ) * (u : ℂ) ^ 3 / 6 + e by dsimp only [e]; ring]
    dsimp only [z]; linear_combination -hnu2c - hnu3c
  have hne_bd : ‖(n : ℂ) * e‖ ≤ t ^ 4 / (4 * (n : ℝ)) + η * t ^ 3 / Real.sqrt n := by
    rw [norm_mul, Complex.norm_natCast]
    exact (mul_le_mul_of_nonneg_left he_bd hn_pos.le).trans_eq
      (by rw [mul_add, ← mul_div_assoc, hnu4, mul_left_comm, hnu3]; ring)
  let C₁ : ℝ := |γ₁| / 6 + η + δ₀ / 4
  have hz_bd : ‖z‖ ≤ C₁ * t ^ 3 / Real.sqrt n := by
    have h1z : ‖-Complex.I * ((γ₁ / (6 * Real.sqrt n) : ℝ) : ℂ) * (t : ℂ) ^ 3‖ =
        |γ₁| / 6 * t ^ 3 / Real.sqrt n := by
      rw [norm_mul, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real,
        Real.norm_eq_abs, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht_pos,
        abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 6), abs_of_pos hsqn_pos]; ring
    have h4 : t ^ 4 / (4 * (n : ℝ)) ≤ (δ₀ / 4) * t ^ 3 / Real.sqrt n := by
      rw [show t ^ 4 / (4 * (n : ℝ)) = (u / 4) * t ^ 3 / Real.sqrt n by
        dsimp only [u]; rw [show (t / Real.sqrt n / 4) * t ^ 3 / Real.sqrt n =
          t ^ 4 / (4 * (Real.sqrt n ^ 2)) by ring, hsqn2]]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right hu_le (by norm_num)) (by positivity)) hsqn_pos.le
    exact (norm_add_le _ _).trans ((add_le_add (le_of_eq h1z)
      (hne_bd.trans (add_le_add h4 le_rfl))).trans_eq (by dsimp only [C₁]; ring))
  have hz_sq_bd : ‖z‖ ≤ t ^ 2 / 4 := (hz_bd.trans_eq (by dsimp only [u]; ring)).trans <|
    (mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left hu_le (by positivity)).trans_eq
      (mul_comm _ _)) (sq_nonneg t)).trans <| (mul_le_mul_of_nonneg_right hδ₀q
        (sq_nonneg t)).trans_eq (by ring)
  have hexp_rem :
      ‖Complex.exp z - (1 + z)‖ ≤ (C₁ ^ 2 * t ^ 6 / (n : ℝ)) * Real.exp (t ^ 2 / 4) := by
    have hb := Complex.norm_exp_sub_sum_le_norm_mul_exp z 2
    rw [Finset.sum_range_succ, Finset.sum_range_one] at hb
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_one,
      Nat.factorial_one] at hb
    exact hb.trans (mul_le_mul ((pow_le_pow_left₀ (norm_nonneg z) hz_bd 2).trans_eq
      (by rw [div_pow, mul_pow, hsqn2]; ring)) (Real.exp_le_exp.mpr hz_sq_bd)
      (Real.exp_pos _).le (by positivity))
  rw [show t / Real.sqrt n = u from rfl, show (charFun ν u) ^ n - edgeworthCF
      (γ₁ / (6 * Real.sqrt n)) t = Complex.exp (-((t : ℂ) ^ 2 / 2)) *
      ((Complex.exp z - (1 + z)) + (n : ℂ) * e) by
        rw [hpow_exp, hnlog, Complex.exp_add]; dsimp only [edgeworthCF, z]; ring,
    norm_mul, norm_exp_neg_sq_div_two_cplx, mul_div_assoc]
  refine (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (by
    linarith [norm_add_le (Complex.exp z - (1 + z)) ((n : ℂ) * e)] :
      ‖(Complex.exp z - (1 + z)) + (n : ℂ) * e‖ ≤
        (C₁ ^ 2 * t ^ 6 / (n : ℝ)) * Real.exp (t ^ 2 / 4) + t ^ 4 / (4 * (n : ℝ)) +
          η * t ^ 3 / Real.sqrt n) ht_pos.le) (Real.exp_pos _).le).trans_eq ?_
  have hexp_comb : Real.exp (-(t ^ 2 / 2)) * Real.exp (t ^ 2 / 4) = Real.exp (-(t ^ 2 / 4)) := by
    rw [← Real.exp_add]; congr 1; ring
  dsimp only [C₁]
  calc Real.exp (-(t ^ 2 / 2)) * ((((|γ₁| / 6 + η + δ₀ / 4) ^ 2 * t ^ 6 / (n : ℝ) *
          Real.exp (t ^ 2 / 4)) + t ^ 4 / (4 * (n : ℝ)) + η * t ^ 3 / Real.sqrt n) / t)
      = ((|γ₁| / 6 + η + δ₀ / 4) ^ 2 / (n : ℝ)) *
          (t ^ 5 * (Real.exp (-(t ^ 2 / 2)) * Real.exp (t ^ 2 / 4))) +
          (1 / (4 * (n : ℝ))) * (t ^ 3 * Real.exp (-(t ^ 2 / 2))) +
          (η / Real.sqrt n) * (t ^ 2 * Real.exp (-(t ^ 2 / 2))) := by
          field_simp [ht_pos.ne', hsqn_pos.ne', hn_pos.ne']
    _ = _ := by rw [hexp_comb]

private lemma integrableOn_charFun_convolutionPower_div_Ioc {ν : Measure ℝ}
    [IsProbabilityMeasure ν] (h1_bd : ∀ u : ℝ, ‖charFun ν u - 1‖ ≤ u ^ 2 / 2)
    {n : ℕ} (hn : 1 ≤ n) (T : ℝ) :
    let νS := (ν.convolutionPower n).map (fun s : ℝ ↦ s / Real.sqrt (n : ℝ))
    IntegrableOn (fun t : ℝ ↦ ‖charFun νS t - charFun (gaussianReal 0 1) t‖ / t) (Set.Ioc 0 T) := by
  intro νS; have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  refine (integrableOn_const (hs := measure_Ioc_lt_top.ne) (C := T)).mono'
    ((((measurable_charFun.sub measurable_charFun).norm).div measurable_id).aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (norm_nonneg _) ht.1.le), div_le_iff₀ ht.1]
  let a : ℂ := charFun ν (t / Real.sqrt (n : ℝ))
  have hsum_le : ‖∑ j ∈ Finset.range n, a ^ j‖ ≤ n := (norm_sum_le _ _).trans <| by
    calc ∑ j ∈ Finset.range n, ‖a ^ j‖ ≤ ∑ _j ∈ Finset.range n, (1 : ℝ) :=
          Finset.sum_le_sum fun _ _ ↦ by
            rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (norm_charFun_le_one _)
      _ = n := by simp
  have hpow : ‖charFun νS t - 1‖ ≤ t ^ 2 / 2 := by
    rw [charFun_convolutionPower_div_sqrt ν n t,
      show a ^ n - 1 = (a - 1) * ∑ j ∈ Finset.range n, a ^ j by rw [mul_comm, geom_sum_mul],
      norm_mul]
    exact (mul_le_mul (h1_bd (t / Real.sqrt (n : ℝ))) hsum_le (norm_nonneg _)
      (by positivity)).trans_eq (by rw [div_pow, Real.sq_sqrt hn_pos.le]; field_simp [hn_pos.ne'])
  have hgauss : ‖charFun (gaussianReal 0 1) t - 1‖ ≤ t ^ 2 / 2 := by
    have hle1 : Real.exp (-(t ^ 2 / 2)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
    rw [charFun_gaussianReal_zero_one, show -((t : ℂ) ^ 2 / 2) = ((-(t ^ 2 / 2) : ℝ) : ℂ) by
        push_cast; ring, ← Complex.ofReal_exp, ← Complex.ofReal_one, ← Complex.ofReal_sub,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr hle1)]
    linarith [Real.add_one_le_exp (-(t ^ 2 / 2))]
  have hcomb := (show charFun νS t - charFun (gaussianReal 0 1) t =
    (charFun νS t - 1) - (charFun (gaussianReal 0 1) t - 1) by ring) ▸
      (norm_sub_le _ _).trans (add_le_add hpow hgauss)
  exact hcomb.trans (by nlinarith [ht.1, ht.2])

private lemma edgeworth_outer_tail_le {ν : Measure ℝ}
    {γ₁ δ₀ A ρ : ℝ} (hδ₀_pos : 0 < δ₀) (hδ₀A : δ₀ ≤ A) (hρ_nn : 0 ≤ ρ)
    (hρ_bd : ∀ s : ℝ, δ₀ ≤ s → ‖charFun ν s‖ ≤ ρ) {n : ℕ} (hn : 1 ≤ n) {f_disc : ℝ → ℝ}
    (hf_def : ∀ t : ℝ, 0 < t → f_disc t =
      ‖(charFun ν (t / Real.sqrt (n : ℝ))) ^ n - edgeworthCF (γ₁ / (6 * Real.sqrt (n : ℝ))) t‖ / t)
    (hf_int : IntervalIntegrable f_disc volume (δ₀ * Real.sqrt (n : ℝ)) (A * Real.sqrt (n : ℝ))) :
    Real.sqrt (n : ℝ) * (2 / Real.pi * ∫ t in (δ₀ * Real.sqrt (n : ℝ))..(A * Real.sqrt (n : ℝ)),
        f_disc t) ≤ 2 / Real.pi * (A / δ₀) *
      ((n : ℝ) * ρ ^ n +
        ((n : ℝ) + |γ₁| * A ^ 3 * (n : ℝ) ^ 2) * (Real.exp (-(δ₀ ^ 2 / 2))) ^ n) := by
  have hA_pos : 0 < A := lt_of_lt_of_le hδ₀_pos hδ₀A
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsqn_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hsqn_le_n : Real.sqrt (n : ℝ) ≤ (n : ℝ) :=
    Real.sqrt_le_iff.mpr ⟨hn_pos.le, by exact_mod_cast (by nlinarith : n ≤ n ^ 2)⟩
  let t₀ : ℝ := δ₀ * Real.sqrt (n : ℝ); let T : ℝ := A * Real.sqrt (n : ℝ)
  let c_n : ℝ := γ₁ / (6 * Real.sqrt (n : ℝ))
  let B_out : ℝ := (δ₀ * Real.sqrt (n : ℝ))⁻¹ *
    (ρ ^ n + (1 + |γ₁| * A ^ 3 * (n : ℝ)) * (Real.exp (-(δ₀ ^ 2 / 2))) ^ n)
  have ht₀_pos : 0 < t₀ := mul_pos hδ₀_pos hsqn_pos
  have ht₀_le_T : t₀ ≤ T := mul_le_mul_of_nonneg_right hδ₀A hsqn_pos.le
  have hpt_out : ∀ t ∈ Set.Ioc t₀ T, f_disc t ≤ B_out := fun t ht ↦ by
    have ht_pos : 0 < t := lt_of_lt_of_le ht₀_pos ht.1.le
    rw [hf_def t ht_pos, div_eq_inv_mul]
    have hrho_t : ‖(charFun ν (t / Real.sqrt (n : ℝ))) ^ n‖ ≤ ρ ^ n := by
      rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _)
        (hρ_bd _ ((le_div_iff₀ hsqn_pos).mpr ht.1.le)) n
    have ht0sq : t₀ ^ 2 = (n : ℝ) * δ₀ ^ 2 := by
      dsimp only [t₀]; rw [mul_pow, Real.sq_sqrt hn_pos.le]; ring
    have hexp_t : Real.exp (-(t ^ 2 / 2)) ≤ (Real.exp (-(δ₀ ^ 2 / 2))) ^ n := by
      rw [← exp_natCast_mul]; exact Real.exp_le_exp.mpr (by nlinarith [ht.1.le, ht0sq])
    have hE_t : ‖edgeworthCF c_n t‖ ≤
        (1 + |γ₁| * A ^ 3 * (n : ℝ)) * (Real.exp (-(δ₀ ^ 2 / 2))) ^ n := by
      have hp : ‖1 - Complex.I * (c_n : ℂ) * (t : ℂ) ^ 3‖ ≤ 1 + |c_n| * t ^ 3 := by
        refine (norm_sub_le _ _).trans (le_of_eq ?_)
        rw [norm_one, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
          Real.norm_eq_abs, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht_pos]
      have hc_t3 : |c_n| * t ^ 3 ≤ |γ₁| * A ^ 3 * (n : ℝ) := by
        have hcle : |c_n| ≤ |γ₁| / Real.sqrt (n : ℝ) := by
          dsimp only [c_n]; rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 6),
            abs_of_pos hsqn_pos]
          exact div_le_div_of_nonneg_left (abs_nonneg _) hsqn_pos (by linarith)
        have ht3 := (pow_le_pow_left₀ ht_pos.le ht.2 3).trans_eq (by
          rw [mul_pow, pow_succ (Real.sqrt (n : ℝ)) 2, Real.sq_sqrt hn_pos.le])
        exact (mul_le_mul hcle ht3 (by positivity) (by positivity)).trans_eq
          (by field_simp [hsqn_pos.ne'])
      dsimp only [edgeworthCF]; rw [norm_mul, norm_exp_neg_sq_div_two_cplx, mul_comm]
      exact mul_le_mul (hp.trans (by linarith)) hexp_t (Real.exp_pos _).le (by positivity)
    exact mul_le_mul (inv_anti₀ ht₀_pos ht.1.le) ((norm_sub_le _ _).trans
      (add_le_add hrho_t hE_t)) (norm_nonneg _) (by positivity)
  have hB_nn : 0 ≤ B_out := by dsimp only [B_out]; positivity
  have hint_le : ∫ t in t₀..T, f_disc t ≤ (T - t₀) * B_out := by
    rw [intervalIntegral.integral_of_le ht₀_le_T]
    refine (setIntegral_mono_on ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht₀_le_T).mp hf_int)
      (integrableOn_const (hs := measure_Ioc_lt_top.ne) (C := B_out)) measurableSet_Ioc
      hpt_out).trans_eq ?_
    rw [setIntegral_const, Real.volume_real_Ioc_of_le ht₀_le_T, smul_eq_mul]
  calc Real.sqrt (n : ℝ) * (2 / Real.pi * ∫ t in t₀..T, f_disc t)
      ≤ Real.sqrt (n : ℝ) * (2 / Real.pi * ((A * Real.sqrt (n : ℝ)) * B_out)) := by
        gcongr; exact hint_le.trans (mul_le_mul_of_nonneg_right
          (by dsimp only [T]; linarith [ht₀_pos]) hB_nn)
    _ = 2 / Real.pi * (A / δ₀) * (Real.sqrt (n : ℝ) * ρ ^ n +
          Real.sqrt (n : ℝ) * (1 + |γ₁| * A ^ 3 * (n : ℝ)) * (Real.exp (-(δ₀ ^ 2 / 2))) ^ n) := by
        dsimp only [B_out]; field_simp [hδ₀_pos.ne', hsqn_pos.ne']
    _ ≤ 2 / Real.pi * (A / δ₀) * ((n : ℝ) * ρ ^ n +
          ((n : ℝ) + |γ₁| * A ^ 3 * (n : ℝ) ^ 2) * (Real.exp (-(δ₀ ^ 2 / 2))) ^ n) := by
        have h2' : Real.sqrt (n : ℝ) * (1 + |γ₁| * A ^ 3 * (n : ℝ)) ≤
            (n : ℝ) + |γ₁| * A ^ 3 * (n : ℝ) ^ 2 := by
          nlinarith [mul_le_mul_of_nonneg_left hsqn_le_n
            (by positivity : 0 ≤ |γ₁| * A ^ 3 * (n : ℝ))]
        exact mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_right hsqn_le_n
          (pow_nonneg hρ_nn n)) (mul_le_mul_of_nonneg_right h2' (by positivity))) (by positivity)

/-- **Standardized Uniform One-Term Edgeworth Expansion (Petrov, Ch. VI, Thm. 7)**. -/
theorem tendsto_sqrt_mul_sSup_abs_cdf_convolutionPower_sub_edgeworthOneTermCDF_std
    {ν : Measure ℝ} [IsProbabilityMeasure ν] (hint3 : Integrable (fun x : ℝ ↦ |x| ^ 3) ν)
    (hmean : ∫ x : ℝ, x ∂ν = 0) (hvar : ∫ x : ℝ, x ^ 2 ∂ν = 1) (hcramer : IsCramerNonlattice ν) :
    let γ₁ : ℝ := ∫ x : ℝ, x ^ 3 ∂ν
    let νS : ℕ → Measure ℝ := fun n ↦ (ν.convolutionPower n).map (fun s : ℝ ↦ s / Real.sqrt (n : ℝ))
    Tendsto (fun n : ℕ ↦ Real.sqrt (n : ℝ) *
        sSup (Set.range fun z : ℝ ↦ |cdf (νS n) z - edgeworthOneTermCDF γ₁ n z|))
      atTop (𝓝 0) := by
  intro γ₁ νS
  have h1_bd := norm_charFun_sub_one_le_sq_div_two
    (by simpa only [sq_abs] using integrable_pow_of_integrable_abs_pow (by omega : 2 ≤ 3) hint3)
    hmean hvar
  rw [Metric.tendsto_nhds]; intro ε hε
  let M_lip : ℝ := 1 + 2 * |γ₁|; let η : ℝ := ε / 64; have hη : 0 < η := by positivity
  obtain ⟨δ₀, hδ₀_pos, hδ₀_le1, hδ₀_quad, h3_bd⟩ :=
    exists_cubic_tail_bound_of_integrable_abs_pow_three hint3 hmean hvar hη
  let A : ℝ := max δ₀ (48 * (M_lip + 1) / (Real.pi * ε))
  have hδ₀A : δ₀ ≤ A := le_max_left _ _; have hA_pos : 0 < A := lt_of_lt_of_le hδ₀_pos hδ₀A
  have hlip_term : 24 * M_lip / (Real.pi * A) < ε / 2 := by
    have hA_div := div_le_div_of_nonneg_left (by positivity : 0 ≤ 24 * M_lip)
      (by positivity : 0 < Real.pi * (48 * (M_lip + 1) / (Real.pi * ε)))
      (mul_le_mul_of_nonneg_left (le_max_right δ₀ _) Real.pi_pos.le)
    rw [show 24 * M_lip / (Real.pi * (48 * (M_lip + 1) / (Real.pi * ε))) =
      (M_lip / (M_lip + 1)) * (ε / 2) by field_simp [Real.pi_pos.ne', hε.ne']; ring] at hA_div
    exact hA_div.trans_lt (by nlinarith [(div_lt_one (by positivity)).mpr (by linarith :
      M_lip < M_lip + 1)])
  obtain ⟨ρ, hρ_nn, hρ_lt1, hρ_bd⟩ :=
    exists_lt_one_norm_charFun_le_of_isCramerNonlattice hcramer hδ₀_pos
  let C₁ : ℝ := |γ₁| / 6 + η + δ₀ / 4
  let err_in : ℕ → ℝ := fun n ↦
    2 / Real.pi * (C₁ ^ 2 / Real.sqrt n * 64 + 1 / (4 * Real.sqrt n) * 2)
  have herr_in_lim : Tendsto err_in atTop (𝓝 0) := by
    rw [show err_in = fun n : ℕ ↦ (2 / Real.pi * (C₁ ^ 2 * 64 + 1 / 2)) * (Real.sqrt (n : ℝ))⁻¹
        from funext fun _ ↦ by dsimp only [err_in]; ring,
      show (0 : ℝ) = (2 / Real.pi * (C₁ ^ 2 * 64 + 1 / 2)) * 0 by ring]
    exact tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp
      (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop))
  let r : ℝ := Real.exp (-(δ₀ ^ 2 / 2))
  let err_out : ℕ → ℝ := fun n ↦
    2 / Real.pi * (A / δ₀) * ((n : ℝ) * ρ ^ n + ((n : ℝ) + |γ₁| * A ^ 3 * (n : ℝ) ^ 2) * r ^ n)
  have herr_out_lim : Tendsto err_out atTop (𝓝 0) := by
    have hr1 : r < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (by positivity))
    rw [show err_out = fun n : ℕ ↦ 2 / Real.pi * (A / δ₀) * ((n : ℝ) * ρ ^ n +
        ((n : ℝ) * r ^ n + |γ₁| * A ^ 3 * ((n : ℝ) ^ 2 * r ^ n))) from
        funext fun _ ↦ by dsimp only [err_out]; ring,
      show (0 : ℝ) = 2 / Real.pi * (A / δ₀) * (0 + (0 + |γ₁| * A ^ 3 * 0)) by ring]
    exact tendsto_const_nhds.mul ((tendsto_self_mul_const_pow_of_lt_one hρ_nn hρ_lt1).add
      ((tendsto_self_mul_const_pow_of_lt_one (Real.exp_pos _).le hr1).add
        (tendsto_const_nhds.mul (tendsto_pow_const_mul_const_pow_of_lt_one 2
          (Real.exp_pos _).le hr1))))
  filter_upwards [eventually_ge_atTop 1,
    herr_in_lim.eventually (Iio_mem_nhds (by positivity : (0 : ℝ) < ε / 8)),
    herr_out_lim.eventually (Iio_mem_nhds (by positivity : (0 : ℝ) < ε / 8))] with n hn herr1 herr2
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsqn_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hchar_νS := charFun_convolutionPower_div_sqrt ν n
  let T : ℝ := A * Real.sqrt (n : ℝ); have hT_pos : 0 < T := mul_pos hA_pos hsqn_pos
  have hint_gauss_Ioc := integrableOn_charFun_convolutionPower_div_Ioc h1_bd hn T
  let c_n : ℝ := γ₁ / (6 * Real.sqrt (n : ℝ))
  let f_disc : ℝ → ℝ := fun t ↦ ‖charFun (νS n) t - edgeworthCF c_n t‖ / t
  have hf_int_Ioc : IntegrableOn f_disc (Set.Ioc 0 T) :=
    integrableOn_edgeworth_diff_Ioc (νS n) c_n T hint_gauss_Ioc
  let t₀ : ℝ := δ₀ * Real.sqrt (n : ℝ); have ht₀_pos : 0 < t₀ := mul_pos hδ₀_pos hsqn_pos
  have ht₀_le_T : t₀ ≤ T := mul_le_mul_of_nonneg_right hδ₀A hsqn_pos.le
  have hsplit_int : ∫ t in Set.Ioc 0 T, f_disc t =
      (∫ t in (0 : ℝ)..t₀, f_disc t) + ∫ t in t₀..T, f_disc t := by
    rw [← intervalIntegral.integral_of_le hT_pos.le,
      intervalIntegral.integral_add_adjacent_intervals
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht₀_pos.le).mpr
          (hf_int_Ioc.mono_set (Set.Ioc_subset_Ioc_right ht₀_le_T)))
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht₀_le_T).mpr
          (hf_int_Ioc.mono_set (Set.Ioc_subset_Ioc_left ht₀_pos.le)))]
  have hin_bound : Real.sqrt (n : ℝ) * (2 / Real.pi * ∫ t in (0 : ℝ)..t₀, f_disc t) ≤
      err_in n + 2 / Real.pi * (η * (8 * Real.sqrt Real.pi)) := by
    let g_in : ℝ → ℝ := fun t ↦ (C₁ ^ 2 / (n : ℝ)) * (t ^ 5 * Real.exp (-(t ^ 2 / 4))) +
      (1 / (4 * (n : ℝ))) * (t ^ 3 * Real.exp (-(t ^ 2 / 2))) +
      (η / Real.sqrt (n : ℝ)) * (t ^ 2 * Real.exp (-(t ^ 2 / 2)))
    have hmono_in : ∫ t in (0 : ℝ)..t₀, f_disc t ≤ ∫ t in (0 : ℝ)..t₀, g_in t := by
      rw [intervalIntegral.integral_of_le ht₀_pos.le, intervalIntegral.integral_of_le ht₀_pos.le]
      refine setIntegral_mono_on (hf_int_Ioc.mono_set (Set.Ioc_subset_Ioc_right ht₀_le_T))
        ((by fun_prop : Continuous g_in).intervalIntegrable 0 t₀).1 measurableSet_Ioc fun t ht ↦ ?_
      simpa only [f_disc, c_n, νS, hchar_νS] using
        norm_pow_charFun_sub_edgeworth_div_le hη hδ₀_pos hδ₀_le1 hδ₀_quad h1_bd h3_bd hn ht.1 ht.2
    have hI (f : ℝ → ℝ) (hf : Continuous f) : IntervalIntegrable f volume 0 t₀ :=
      hf.intervalIntegrable 0 t₀
    have hg_in_val : ∫ t in (0 : ℝ)..t₀, g_in t ≤ (C₁ ^ 2 / (n : ℝ)) * 64 +
        (1 / (4 * (n : ℝ))) * 2 + (η / Real.sqrt (n : ℝ)) * (8 * Real.sqrt Real.pi) := by
      rw [show (∫ t in (0 : ℝ)..t₀, g_in t) =
          (C₁ ^ 2 / (n : ℝ)) * (∫ t in (0 : ℝ)..t₀, t ^ 5 * Real.exp (-(t ^ 2 / 4))) +
            (1 / (4 * (n : ℝ))) * (∫ t in (0 : ℝ)..t₀, t ^ 3 * Real.exp (-(t ^ 2 / 2))) +
            (η / Real.sqrt (n : ℝ)) * (∫ t in (0 : ℝ)..t₀, t ^ 2 * Real.exp (-(t ^ 2 / 2))) by
        dsimp only [g_in]
        rw [intervalIntegral.integral_add ((hI _ (by fun_prop)).add (hI _ (by fun_prop)))
            (hI _ (by fun_prop)), intervalIntegral.integral_add (hI _ (by fun_prop))
            (hI _ (by fun_prop)), intervalIntegral.integral_const_mul,
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]]
      gcongr; exacts [integral_pow_five_mul_exp_neg_sq_div_four_le t₀,
        integral_pow_three_mul_exp_neg_sq_div_two_le t₀,
        integral_sq_mul_exp_neg_sq_div_two_le ht₀_pos.le]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hmono_in.trans hg_in_val)
      (by positivity)) hsqn_pos.le).trans_eq ?_
    dsimp only [err_in]; field_simp [hn_pos.ne', hsqn_pos.ne']
    nlinarith [Real.mul_self_sqrt hn_pos.le]
  have hout_bound : Real.sqrt (n : ℝ) * (2 / Real.pi * ∫ t in t₀..T, f_disc t) ≤ err_out n :=
    edgeworth_outer_tail_le hδ₀_pos hδ₀A hρ_nn hρ_bd hn
      (fun t _ ↦ by simp only [f_disc, c_n, νS, hchar_νS])
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht₀_le_T).mpr
        (hf_int_Ioc.mono_set (Set.Ioc_subset_Ioc_left ht₀_pos.le)))
  have heta_term : 2 / Real.pi * (η * (8 * Real.sqrt Real.pi)) < ε / 4 := by
    have hsq_pi : 1 < Real.sqrt Real.pi := Real.lt_sqrt_of_sq_lt (by linarith [Real.pi_gt_three])
    rw [show 2 / Real.pi * (η * (8 * Real.sqrt Real.pi)) = ε / (4 * Real.sqrt Real.pi) by
      dsimp only [η]; field_simp [Real.pi_pos.ne', (Real.sqrt_pos.mpr Real.pi_pos).ne']
      linarith [Real.mul_self_sqrt Real.pi_pos.le], div_lt_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have hpt_all (z : ℝ) : Real.sqrt (n : ℝ) * |cdf (νS n) z - edgeworthOneTermCDF γ₁ n z| ≤
      err_in n + 2 / Real.pi * (η * (8 * Real.sqrt Real.pi)) + err_out n +
        24 * M_lip / (Real.pi * A) := by
    have hs := mul_le_mul_of_nonneg_left (abs_cdf_sub_edgeworthOneTermCDF_le_of_integrableOn_Ioc
      (νS n) γ₁ n hT_pos hint_gauss_Ioc z) hsqn_pos.le
    rw [mul_add, show Real.sqrt (n : ℝ) * (24 * M_lip / (Real.pi * T)) =
        24 * M_lip / (Real.pi * A) by dsimp only [T]; field_simp [Real.pi_pos.ne', hA_pos.ne',
          hsqn_pos.ne'], show (∫ t in Set.Ioc 0 T,
        ‖charFun (νS n) t - Complex.exp (-((t : ℂ) ^ 2 / 2)) *
            (1 - Complex.I * ((γ₁ / (6 * Real.sqrt (n : ℝ)) : ℝ) : ℂ) * (t : ℂ) ^ 3)‖ / t) =
        ∫ t in Set.Ioc 0 T, f_disc t from rfl, hsplit_int, mul_add (2 / Real.pi),
      mul_add (Real.sqrt (n : ℝ))] at hs
    exact hs.trans (by linarith [hin_bound, hout_bound])
  have hsSup_le : sSup (Set.range fun z : ℝ ↦ |cdf (νS n) z - edgeworthOneTermCDF γ₁ n z|) ≤
      (err_in n + 2 / Real.pi * (η * (8 * Real.sqrt Real.pi)) + err_out n +
        24 * M_lip / (Real.pi * A)) / Real.sqrt (n : ℝ) :=
    csSup_le (Set.range_nonempty _) (by
      rintro _ ⟨z, rfl⟩; rw [le_div_iff₀ hsqn_pos, mul_comm]; exact hpt_all z)
  have hmul :=
    (mul_le_mul_of_nonneg_left hsSup_le hsqn_pos.le).trans_eq (mul_div_cancel₀ _ hsqn_pos.ne')
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg hsqn_pos.le
    (Real.sSup_nonneg (by rintro _ ⟨z, rfl⟩; exact abs_nonneg _)))]
  linarith [hmul, herr1, heta_term, herr2, hlip_term]

/-- **Uniform One-Term Edgeworth Expansion (Petrov, Ch. VI, Thm. 7)**. -/
theorem tendsto_sqrt_mul_sSup_abs_cdf_convolutionPower_sub_edgeworthOneTermCDF
    {μ : Measure ℝ} [IsProbabilityMeasure μ] (hint3 : Integrable (fun x : ℝ ↦ |x| ^ 3) μ)
    (hvar : 0 < Var[id; μ]) (hcramer : IsCramerNonlattice μ) :
    let m : ℝ := ∫ x : ℝ, x ∂μ
    let v : ℝ := Var[id; μ]
    let γ₁ : ℝ := (∫ x : ℝ, (x - m) ^ 3 ∂μ) / (Real.sqrt v) ^ 3
    let μS : ℕ → Measure ℝ := fun n ↦ (μ.convolutionPower n).map
      (fun s : ℝ ↦ (s - (n : ℝ) * m) / (Real.sqrt v * Real.sqrt (n : ℝ)))
    Tendsto (fun n : ℕ ↦ Real.sqrt (n : ℝ) *
        sSup (Set.range fun z : ℝ ↦ |cdf (μS n) z - edgeworthOneTermCDF γ₁ n z|))
      atTop (𝓝 0) := by
  intro m v γ₁ μS; have hsqv_pos : 0 < Real.sqrt v := Real.sqrt_pos.mpr hvar
  let std : ℝ → ℝ := fun x ↦ (x - m) / Real.sqrt v; let ν : Measure ℝ := μ.map std
  have hν_int3 : Integrable (fun y : ℝ ↦ |y| ^ 3) ν := by
    rw [integrable_map_measure (by fun_prop) (by fun_prop)]
    refine ((hint3.add (integrable_const (|m| ^ 3))).const_mul (4 / (Real.sqrt v) ^ 3)).mono'
      (by fun_prop) (ae_of_all _ fun x ↦ ?_)
    have h3 : |x - m| ^ 3 ≤ 4 * (|x| ^ 3 + |m| ^ 3) := by
      nlinarith [pow_le_pow_left₀ (abs_nonneg _) (abs_sub x m) 3, sq_nonneg (|x| - |m|),
        abs_nonneg x, abs_nonneg m]
    change ‖|std x| ^ 3‖ ≤ 4 / (Real.sqrt v) ^ 3 * (|x| ^ 3 + |m| ^ 3)
    rw [Real.norm_of_nonneg (pow_nonneg (abs_nonneg _) 3), show |std x| ^ 3 =
      ((Real.sqrt v) ^ 3)⁻¹ * |x - m| ^ 3 by dsimp only [std]; rw [abs_div,
        abs_of_pos hsqv_pos, div_pow, div_eq_inv_mul]]
    exact (mul_le_mul_of_nonneg_left h3 (by positivity)).trans_eq (by ring)
  have hν_mean : ∫ y : ℝ, y ∂ν = 0 := by
    have hint1 : Integrable (fun x : ℝ ↦ x) μ := by
      simpa only [pow_one] using integrable_pow_of_integrable_abs_pow (by omega : 1 ≤ 3) hint3
    rw [integral_map (by fun_prop) (by fun_prop), show (fun x : ℝ ↦ std x) = fun x ↦
        (Real.sqrt v)⁻¹ * (x - m) from funext fun _ ↦ by dsimp only [std]; ring,
      integral_const_mul, integral_sub hint1 (integrable_const m), integral_const, probReal_univ,
      smul_eq_mul, one_mul]; simp [m]
  have hν_var : ∫ y : ℝ, y ^ 2 ∂ν = 1 := by
    have hvar_eq : ∫ x : ℝ, (x - m) ^ 2 ∂μ = v := by
      simpa only [id_eq] using (variance_eq_integral measurable_id.aemeasurable).symm
    rw [integral_map (by fun_prop) (by fun_prop), show (fun x : ℝ ↦ (std x) ^ 2) = fun x ↦
        v⁻¹ * (x - m) ^ 2 from by ext _; dsimp only [std]; rw [div_pow, Real.sq_sqrt hvar.le]; ring,
      integral_const_mul, hvar_eq, inv_mul_cancel₀ hvar.ne']
  have hν_skew : ∫ y : ℝ, y ^ 3 ∂ν = γ₁ := by
    rw [integral_map (by fun_prop) (by fun_prop), show (fun x : ℝ ↦ (std x) ^ 3) = fun x ↦
        ((Real.sqrt v) ^ 3)⁻¹ * (x - m) ^ 3 from by ext _; dsimp only [std]; rw [div_pow]; ring,
      integral_const_mul, ← div_eq_inv_mul]
  have hν_cramer : IsCramerNonlattice ν := by
    change IsCramerNonlattice (μ.map std)
    rw [show std = fun x : ℝ ↦ (Real.sqrt v)⁻¹ * x + (-m / Real.sqrt v) from funext fun _ ↦ by
      dsimp only [std]; ring]
    exact isCramerNonlattice_map_affine hcramer (inv_ne_zero hsqv_pos.ne') (-m / Real.sqrt v)
  have hmain := tendsto_sqrt_mul_sSup_abs_cdf_convolutionPower_sub_edgeworthOneTermCDF_std
    hν_int3 hν_mean hν_var hν_cramer
  dsimp only at hmain; rw [hν_skew] at hmain; refine hmain.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hμS_eq : μS n = (ν.convolutionPower n).map (fun s : ℝ ↦ s / Real.sqrt (n : ℝ)) := by
    refine Measure.ext_of_charFun (funext fun t ↦ ?_)
    have hsqn_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
    dsimp only [μS]; rw [charFun_apply_real, integral_map (by fun_prop) (by fun_prop)]
    have hlhs : ∫ x : ℝ, Complex.exp ((t : ℂ) * (((x - (n : ℝ) * m) /
        (Real.sqrt v * Real.sqrt (n : ℝ))) : ℝ) * Complex.I) ∂μ.convolutionPower n =
        Complex.exp (-((t : ℂ) * (n : ℂ) * (m : ℂ) / ((Real.sqrt v : ℂ) *
          (Real.sqrt (n : ℝ) : ℂ))) * Complex.I) *
          charFun (μ.convolutionPower n) (t / (Real.sqrt v * Real.sqrt (n : ℝ))) := by
      rw [charFun_apply_real, ← integral_const_mul (μ := μ.convolutionPower n)]
      refine integral_congr_ae (ae_of_all _ fun s ↦ ?_); dsimp only [m]
      rw [← Complex.exp_add]; congr 1; push_cast; field_simp [hsqv_pos.ne', hsqn_pos.ne']; ring
    have hν_cf : charFun ν (t / Real.sqrt (n : ℝ)) =
        Complex.exp (-((t : ℂ) * (m : ℂ) / ((Real.sqrt v : ℂ) * (Real.sqrt (n : ℝ) : ℂ))) *
          Complex.I) * charFun μ (t / (Real.sqrt v * Real.sqrt (n : ℝ))) := by
      change charFun (μ.map std) (t / Real.sqrt (n : ℝ)) = _
      rw [show std = fun x : ℝ ↦ (-m / Real.sqrt v) + (Real.sqrt v)⁻¹ * x from funext fun _ ↦ by
          dsimp only [std]; ring, TauCeti.Probability.charFun_map_affine]
      congr 2 <;> [push_cast; skip] <;> field_simp [hsqv_pos.ne', hsqn_pos.ne']
    rw [hlhs, charFun_convolutionPower_div_sqrt, hν_cf, mul_pow, ← Complex.exp_natCast_mul,
      Measure.charFun_convolutionPower]; congr 2; ring
  rw [hμS_eq]

/-- Eventual uniform `ε / √n` form of
`ProbabilityTheory.tendsto_sqrt_mul_sSup_abs_cdf_convolutionPower_sub_edgeworthOneTermCDF`. -/
theorem eventually_abs_cdf_convolutionPower_sub_edgeworthOneTermCDF_le
    {μ : Measure ℝ} [IsProbabilityMeasure μ] (hint3 : Integrable (fun x : ℝ ↦ |x| ^ 3) μ)
    (hvar : 0 < Var[id; μ]) (hcramer : IsCramerNonlattice μ) {ε : ℝ} (hε : 0 < ε) :
    let m : ℝ := ∫ x : ℝ, x ∂μ
    let v : ℝ := Var[id; μ]
    let γ₁ : ℝ := (∫ x : ℝ, (x - m) ^ 3 ∂μ) / (Real.sqrt v) ^ 3
    let μS : ℕ → Measure ℝ := fun n ↦ (μ.convolutionPower n).map
      (fun s : ℝ ↦ (s - (n : ℝ) * m) / (Real.sqrt v * Real.sqrt (n : ℝ)))
    ∀ᶠ n : ℕ in atTop, ∀ z : ℝ,
      |cdf (μS n) z - edgeworthOneTermCDF γ₁ n z| ≤ ε / Real.sqrt (n : ℝ) := by
  intro m v γ₁ μS
  have hlim := tendsto_sqrt_mul_sSup_abs_cdf_convolutionPower_sub_edgeworthOneTermCDF
    hint3 hvar hcramer; dsimp only at hlim
  filter_upwards [eventually_ge_atTop 1, hlim.eventually (Iio_mem_nhds hε)] with n hn hlt z
  have hsqn_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
  rw [le_div_iff₀ hsqn_pos, mul_comm]
  exact (mul_le_mul_of_nonneg_left (le_csSup (bddAbove_range_abs_cdf_sub_edgeworthOneTermCDF
    (μS n) γ₁ n) (Set.mem_range_self z)) hsqn_pos.le).trans hlt.le

/-- **I.i.d. random-variable uniform one-term Edgeworth expansion** (Petrov, Ch. VI, Thm. 7). -/
theorem tendsto_sqrt_mul_sSup_abs_measureReal_iid_sum_sub_edgeworthOneTermCDF
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} (hind : iIndepFun X P) (hident : ∀ j : ℕ, IdentDistrib (X j) (X 0) P P)
    (hint3 : Integrable (fun ω ↦ |X 0 ω| ^ 3) P) (hvar : 0 < Var[X 0; P])
    (hcramer : IsCramerNonlattice (P.map (X 0))) :
    let γ₁ : ℝ := (∫ ω : Ω, (X 0 ω - P[X 0]) ^ 3 ∂P) / (Real.sqrt Var[X 0; P]) ^ 3
    Tendsto (fun n : ℕ ↦ Real.sqrt (n : ℝ) * sSup (Set.range fun z : ℝ ↦
        |P.real {ω | (Real.sqrt Var[X 0; P] * Real.sqrt (n : ℝ))⁻¹ *
          ∑ j ∈ Finset.range n, (X j ω - P[X 0]) ≤ z} - edgeworthOneTermCDF γ₁ n z|))
      atTop (𝓝 0) := by
  intro γ₁; let μ : Measure ℝ := P.map (X 0)
  have hX0_meas : AEMeasurable (X 0) P := (hident 0).aemeasurable_fst
  have hμ_int3 : Integrable (fun x : ℝ ↦ |x| ^ 3) μ := by
    rw [integrable_map_measure (by fun_prop) hX0_meas]; exact hint3
  have hμ_mean : ∫ x : ℝ, x ∂μ = P[X 0] := integral_map hX0_meas measurable_id.aestronglyMeasurable
  have hμ_var : Var[id; μ] = Var[X 0; P] := variance_id_map hX0_meas
  have hμ_skew : ∫ x : ℝ, (x - P[X 0]) ^ 3 ∂μ = ∫ ω : Ω, (X 0 ω - P[X 0]) ^ 3 ∂P :=
    integral_map hX0_meas (by fun_prop)
  have hmain := tendsto_sqrt_mul_sSup_abs_cdf_convolutionPower_sub_edgeworthOneTermCDF
    hμ_int3 (hμ_var ▸ hvar) hcramer
  dsimp only at hmain; rw [hμ_mean, hμ_var, hμ_skew] at hmain; refine hmain.congr fun n ↦ ?_
  have hlaw : HasLaw (∑ j ∈ Finset.range n, X j) (μ.convolutionPower n) P := by
    simpa only [Finset.card_range] using hind.hasLaw_finset_sum_convolutionPower
      (fun j ↦ ⟨(hident j).aemeasurable_fst, (hident j).map_eq⟩) (Finset.range n)
  let scale : ℝ → ℝ :=
    fun s ↦ (s - (n : ℝ) * P[X 0]) / (Real.sqrt Var[X 0; P] * Real.sqrt (n : ℝ))
  have hscale_meas : Measurable scale := by dsimp only [scale]; fun_prop
  have hscale_eq : (fun ω : Ω ↦ (Real.sqrt Var[X 0; P] * Real.sqrt (n : ℝ))⁻¹ *
        ∑ j ∈ Finset.range n, (X j ω - P[X 0])) = scale ∘ (∑ j ∈ Finset.range n, X j) := by
    ext ω; simp only [Function.comp_apply, scale, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul, Finset.sum_apply]; ring
  have hmap_eq : P.map (scale ∘ ∑ j ∈ Finset.range n, X j) = (μ.convolutionPower n).map scale := by
    rw [← AEMeasurable.map_map_of_aemeasurable hscale_meas.aemeasurable hlaw.aemeasurable,
      hlaw.map_eq]
  refine congr_arg (Real.sqrt (n : ℝ) * ·)
    (congr_arg sSup (congr_arg Set.range (funext fun z ↦ ?_)))
  change |↑(cdf ((μ.convolutionPower n).map scale) z) - edgeworthOneTermCDF γ₁ n z| = _
  rw [← hmap_eq, Measure.cdf_map P (scale ∘ ∑ j ∈ Finset.range n, X j)
      (hscale_meas.comp_aemeasurable hlaw.aemeasurable) z,
    show (scale ∘ ∑ j ∈ Finset.range n, X j) ⁻¹' Set.Iic z =
      {ω | (Real.sqrt Var[X 0; P] * Real.sqrt (n : ℝ))⁻¹ *
        ∑ j ∈ Finset.range n, (X j ω - P[X 0]) ≤ z} from by ext ω; simp [← hscale_eq]]

/-! ### 2. Non-Vacuity and Lattice Sharpness Witnesses -/

/-- Positive non-vacuity witness on `gaussianReal 0 1` (`γ₁ = 0`). -/
theorem exists_edgeworthOneTerm_gaussianReal_witness :
    IsProbabilityMeasure (gaussianReal 0 1) ∧
      Integrable (fun x : ℝ ↦ |x| ^ 3) (gaussianReal 0 1) ∧
      0 < Var[id; gaussianReal 0 1] ∧ IsCramerNonlattice (gaussianReal 0 1) ∧
      (∫ x : ℝ, (x - ∫ y : ℝ, y ∂gaussianReal 0 1) ^ 3 ∂gaussianReal 0 1) /
        (Real.sqrt Var[id; gaussianReal 0 1]) ^ 3 = 0 ∧
      Tendsto (fun n : ℕ ↦ Real.sqrt (n : ℝ) * sSup (Set.range fun z : ℝ ↦
        |cdf (((gaussianReal 0 1).convolutionPower n).map
          (fun s : ℝ ↦ s / Real.sqrt (n : ℝ))) z - edgeworthOneTermCDF 0 n z|)) atTop (𝓝 0) := by
  have hint3 : Integrable (fun x : ℝ ↦ |x| ^ 3) (gaussianReal 0 1) := by
    simpa only [Real.norm_eq_abs, id_eq] using
      (memLp_id_gaussianReal 3).integrable_norm_pow (by norm_num)
  have hvar : 0 < Var[id; gaussianReal 0 1] := by rw [variance_id_gaussianReal]; norm_num
  have hcramer := isCramerNonlattice_of_absolutelyContinuous
    (gaussianReal_absolutelyContinuous 0 one_ne_zero)
  have hsymm : (gaussianReal 0 1).map (fun x : ℝ ↦ -x) = gaussianReal 0 1 := by
    refine Measure.ext_of_charFun (funext fun t ↦ ?_)
    rw [show (fun x : ℝ ↦ -x) = fun x : ℝ ↦ 0 + (-1 : ℝ) * x from funext fun _ ↦ by ring,
      TauCeti.Probability.charFun_map_affine, charFun_gaussianReal_zero_one]
    simp [charFun_gaussianReal_zero_one]
  have hm : ∫ y : ℝ, y ∂gaussianReal 0 1 = 0 := by simp [integral_id_gaussianReal]
  have hskew0 : ∫ x : ℝ, x ^ 3 ∂gaussianReal 0 1 = 0 := by
    have h1 : ∫ x : ℝ, (-x) ^ 3 ∂gaussianReal 0 1 = ∫ x : ℝ, x ^ 3 ∂gaussianReal 0 1 := by
      conv_rhs => rw [← hsymm]
      exact (integral_map measurable_neg.aemeasurable
        (by fun_prop : Continuous fun x : ℝ ↦ x ^ 3).aestronglyMeasurable).symm
    linarith [show ∫ x : ℝ, (-x) ^ 3 ∂gaussianReal 0 1 = -∫ x : ℝ, x ^ 3 ∂gaussianReal 0 1 by
      simp_rw [show ∀ x : ℝ, (-x) ^ 3 = -(x ^ 3) by intro x; ring, integral_neg]]
  have hmain :=
    tendsto_sqrt_mul_sSup_abs_cdf_convolutionPower_sub_edgeworthOneTermCDF hint3 hvar hcramer
  dsimp only at hmain; simp only [hm, sub_zero, hskew0, zero_div, mul_zero,
    variance_id_gaussianReal, NNReal.coe_one, Real.sqrt_one, one_mul] at hmain
  exact ⟨inferInstance, hint3, hvar, hcramer, by simp [hm, hskew0], hmain⟩

/-- Positive non-vacuity witness on `gammaMeasure 1 1`, with genuine nonzero skewness `γ₁ = 2`. -/
theorem exists_edgeworthOneTerm_gammaMeasure_witness :
    IsProbabilityMeasure (gammaMeasure 1 1) ∧
      Integrable (fun x : ℝ ↦ |x| ^ 3) (gammaMeasure 1 1) ∧
      0 < Var[id; gammaMeasure 1 1] ∧ IsCramerNonlattice (gammaMeasure 1 1) ∧
      (∫ x : ℝ, (x - ∫ y : ℝ, y ∂gammaMeasure 1 1) ^ 3 ∂gammaMeasure 1 1) /
        (Real.sqrt Var[id; gammaMeasure 1 1]) ^ 3 = 2 ∧
      Tendsto (fun n : ℕ ↦ Real.sqrt (n : ℝ) * sSup (Set.range fun z : ℝ ↦
        |cdf (((gammaMeasure 1 1).convolutionPower n).map
          (fun s : ℝ ↦ (s - (n : ℝ)) / Real.sqrt (n : ℝ))) z -
          edgeworthOneTermCDF 2 n z|)) atTop (𝓝 0) := by
  have hprob := isProbabilityMeasure_gammaMeasure zero_lt_one zero_lt_one
  have hi (k : ℕ) := TauCeti.Probability.integrable_pow_gammaMeasure zero_lt_one zero_lt_one k
  have hint3 : Integrable (fun x : ℝ ↦ |x| ^ 3) (gammaMeasure 1 1) := by
    refine (hi 3).congr ?_
    filter_upwards [TauCeti.Probability.ae_pos_gammaMeasure 1 1] with x hx; rw [abs_of_pos hx]
  have hvar : 0 < Var[id; gammaMeasure 1 1] := by
    rw [TauCeti.Probability.variance_id_gammaMeasure zero_lt_one zero_lt_one]; norm_num
  have hcramer := isCramerNonlattice_withDensity
    (TauCeti.Probability.gammaMeasure_eq_withDensity_ofReal 1 1)
  have hm : ∫ y : ℝ, y ∂gammaMeasure 1 1 = 1 := by
    rw [TauCeti.Probability.integral_id_gammaMeasure zero_lt_one zero_lt_one, div_one]
  have h2 : ∫ x : ℝ, x ^ 2 ∂gammaMeasure 1 1 = 2 := by
    rw [TauCeti.Probability.integral_sq_gammaMeasure zero_lt_one zero_lt_one]; norm_num
  have h3 : ∫ x : ℝ, x ^ 3 ∂gammaMeasure 1 1 = 6 := by
    rw [TauCeti.Probability.integral_pow_gammaMeasure zero_lt_one zero_lt_one 3]
    norm_num [show (1 : ℝ) + (3 : ℕ) = (4 : ℕ) by norm_num, Real.Gamma_nat_eq_factorial,
      Nat.factorial]
  have hskew : ∫ x : ℝ, (x - 1) ^ 3 ∂gammaMeasure 1 1 = 2 := by
    have hi1 : Integrable (fun x : ℝ ↦ x) (gammaMeasure 1 1) := by simpa only [pow_one] using hi 1
    have ha : Integrable (fun x : ℝ ↦ x ^ 3 - 3 * x ^ 2) (gammaMeasure 1 1) :=
      (hi 3).sub ((hi 2).const_mul 3)
    have hb : Integrable (fun x : ℝ ↦ 3 * x - 1) (gammaMeasure 1 1) :=
      (hi1.const_mul 3).sub (integrable_const 1)
    rw [show (fun x : ℝ ↦ (x - 1) ^ 3) = fun x ↦ (x ^ 3 - 3 * x ^ 2) + (3 * x - 1) by ext x; ring,
      integral_add ha hb, integral_sub (hi 3) ((hi 2).const_mul 3), integral_sub (hi1.const_mul 3)
      (integrable_const 1), integral_const_mul, integral_const_mul, integral_const, probReal_univ,
      one_smul, h3, h2, hm]; norm_num
  have hmain :=
    tendsto_sqrt_mul_sSup_abs_cdf_convolutionPower_sub_edgeworthOneTermCDF hint3 hvar hcramer
  dsimp only at hmain
  rw [hm, hskew, TauCeti.Probability.variance_id_gammaMeasure zero_lt_one zero_lt_one] at hmain
  simp only [div_one, one_pow, Real.sqrt_one, one_mul, mul_one] at hmain
  refine ⟨hprob, hint3, hvar, hcramer, ?_, hmain⟩
  rw [hm, hskew, TauCeti.Probability.variance_id_gammaMeasure zero_lt_one zero_lt_one]; norm_num

/-- `TauCeti.Probability.rademacherMeasure` fails Cramér's nonlattice condition. -/
theorem not_isCramerNonlattice_rademacherMeasure :
    ¬ IsCramerNonlattice TauCeti.Probability.rademacherMeasure := by
  intro hc; obtain ⟨θ, hθ, T, hT⟩ := (isCramerNonlattice_iff _).mp hc
  obtain ⟨k, hk⟩ := ((tendsto_natCast_atTop_atTop.const_mul_atTop Real.two_pi_pos).eventually
    (eventually_ge_atTop T)).exists
  have hle := hT ((k : ℝ) * (2 * Real.pi)) (by linarith)
  rw [TauCeti.Probability.charFun_rademacherMeasure, Real.cos_nat_mul_two_pi,
    Complex.ofReal_one, norm_one] at hle; linarith

/-- Exact central point mass of an even convolution power of `rademacherMeasure`. -/
theorem rademacherMeasure_convolutionPower_two_mul_zero (m : ℕ) :
    (TauCeti.Probability.rademacherMeasure.convolutionPower (2 * m)).real {0} =
      ((2 * m).choose m : ℝ) / (4 : ℝ) ^ m := by
  let p : Set.Icc (0 : ℝ) 1 := ⟨1 / 2, by constructor <;> norm_num⟩
  have hlaw : Bin(ℝ, 2 * m, p).map (fun x : ℝ ↦ (-2 * (m : ℝ)) + 2 * x) =
      TauCeti.Probability.rademacherMeasure.convolutionPower (2 * m) := by
    refine Measure.ext_of_charFun (funext fun t ↦ ?_)
    rw [TauCeti.Probability.charFun_map_affine, TauCeti.Probability.charFun_map_cast_binomial,
      Measure.charFun_convolutionPower, TauCeti.Probability.charFun_rademacherMeasure,
      show Complex.exp (((-2 * (m : ℝ) : ℝ) : ℂ) * (t : ℂ) * Complex.I) =
        (Complex.exp (-(t : ℂ) * Complex.I)) ^ (2 * m) by
          rw [← Complex.exp_natCast_mul]; congr 1; push_cast; ring, ← mul_pow]; congr 1
    have hadd : Complex.exp (-(t : ℂ) * Complex.I) * Complex.exp (Complex.I * ((2 * t : ℝ) : ℂ)) =
        Complex.exp ((t : ℂ) * Complex.I) := by rw [← Complex.exp_add]; congr 1; push_cast; ring
    rw [show (1 - (p : ℂ) + (p : ℂ) * Complex.exp (Complex.I * ((2 * t : ℝ) : ℂ))) =
      (1 / 2 : ℂ) + (1 / 2 : ℂ) * Complex.exp (Complex.I * ((2 * t : ℝ) : ℂ)) by
        simp [p]; ring, mul_add, mul_left_comm (Complex.exp _) (1 / 2 : ℂ), hadd,
      Complex.ofReal_cos, Complex.cos]; ring
  rw [← hlaw, map_measureReal_apply (by fun_prop) (measurableSet_singleton _),
    show (fun x : ℝ ↦ (-2 * (m : ℝ)) + 2 * x) ⁻¹' {0} = {(m : ℝ)} from by
      ext x; simp only [Set.mem_preimage, Set.mem_singleton_iff]
      exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩,
    map_cast_binomial_real_singleton (R := ℝ) (2 * m) m p]
  simp only [p, one_div]; rw [show 1 - (2 : ℝ)⁻¹ = (2 : ℝ)⁻¹ by norm_num, mul_assoc, ← pow_add,
    show m + (2 * m - m) = 2 * m by omega, pow_mul, show ((2 : ℝ)⁻¹) ^ 2 = (4 : ℝ)⁻¹ by norm_num,
    inv_pow, div_eq_mul_inv]

/-- **Cramér nonlattice sharpness witness (`TauCeti.Probability.rademacherMeasure`)**. -/
theorem not_tendsto_edgeworthOneTerm_rademacherMeasure :
    let μ := TauCeti.Probability.rademacherMeasure
    let m : ℝ := ∫ x : ℝ, x ∂μ
    let v : ℝ := Var[id; μ]
    let γ₁ : ℝ := (∫ x : ℝ, (x - m) ^ 3 ∂μ) / (Real.sqrt v) ^ 3
    let μS : ℕ → Measure ℝ := fun n ↦ (μ.convolutionPower n).map
      (fun s : ℝ ↦ (s - (n : ℝ) * m) / (Real.sqrt v * Real.sqrt (n : ℝ)))
    IsProbabilityMeasure μ ∧ Integrable (fun x : ℝ ↦ |x| ^ 3) μ ∧ 0 < v ∧ γ₁ = 0 ∧
      ¬ IsCramerNonlattice μ ∧
      (∀ k : ℕ, 1 / (2 * Real.sqrt 2) ≤ Real.sqrt ((2 * (k + 1) : ℕ) : ℝ) *
        |cdf (μS (2 * (k + 1))) 0 - edgeworthOneTermCDF γ₁ (2 * (k + 1)) 0|) ∧
      ¬ Tendsto (fun n : ℕ ↦ Real.sqrt (n : ℝ) *
          sSup (Set.range fun z : ℝ ↦ |cdf (μS n) z - edgeworthOneTermCDF γ₁ n z|))
        atTop (𝓝 0) := by
  intro μ m v γ₁ μS
  have hm0 : m = 0 := TauCeti.Probability.integral_id_rademacherMeasure
  have hv1 : v = 1 := TauCeti.Probability.variance_id_rademacherMeasure
  have hγ₁0 : γ₁ = 0 := by
    dsimp only [γ₁, μ]
    simp only [hm0, hv1, sub_zero, TauCeti.Probability.integral_pow_rademacherMeasure 3]
    simp [show ¬ Even 3 by decide]
  have hlb (k : ℕ) : 1 / (2 * Real.sqrt 2) ≤ Real.sqrt ((2 * (k + 1) : ℕ) : ℝ) *
      |cdf (μS (2 * (k + 1))) 0 - edgeworthOneTermCDF γ₁ (2 * (k + 1)) 0| := by
    let N : ℕ := 2 * (k + 1); let Q : Measure ℝ := μ.convolutionPower N
    have hsqN_pos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr (by dsimp only [N]; positivity)
    have hQ_neg : Q.map (fun s : ℝ ↦ -s) = Q := by
      simpa only [Q, μ, ZeroHom.coe_mk, AddMonoidHom.coe_mk,
        TauCeti.Probability.rademacherMeasure_map_neg] using
        Measure.map_convolutionPower μ ⟨⟨fun s : ℝ ↦ -s, neg_zero⟩, neg_add⟩ measurable_neg N
    have hdiff_eq : |cdf (μS N) 0 - edgeworthOneTermCDF γ₁ N 0| = Q.real {0} / 2 := by
      have hsymm : Q.real (Set.Iio 0) = Q.real (Set.Ioi 0) := by
        rw [← show (fun s : ℝ ↦ -s) ⁻¹' Set.Ioi 0 = Set.Iio 0 from by ext s; simp,
          ← map_measureReal_apply measurable_neg measurableSet_Ioi, hQ_neg]
      have h1 : Q.real (Set.Iic 0) + Q.real (Set.Ioi 0) = 1 := by
        rw [← measureReal_union (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi,
          Set.Iic_union_Ioi, probReal_univ]
      have h2 : Q.real (Set.Iic 0) = Q.real (Set.Iio 0) + Q.real {0} := by
        rw [← measureReal_union (by simp : Disjoint (Set.Iio (0 : ℝ)) {0})
          (measurableSet_singleton 0), Set.Iio_union_right]
      have hcdf_eq : cdf (μS N) 0 = Q.real (Set.Iic 0) := by
        dsimp only [μS, Q]; rw [Measure.cdf_map _ _ (by fun_prop) 0]; congr 1; ext s
        simp [hm0, hv1, div_le_iff₀ hsqN_pos]
      rw [hcdf_eq, hγ₁0, edgeworthOneTermCDF_zero_left,
        TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero,
        show Q.real (Set.Iic 0) - 1 / 2 = Q.real {0} / 2 by linarith,
        abs_of_nonneg (div_nonneg measureReal_nonneg (by norm_num))]
    have hq (m : ℕ) (hm : 1 ≤ m) :
        1 ≤ 4 * (m : ℝ) * (((2 * m).choose m : ℝ) / (4 : ℝ) ^ m) ^ 2 := by
      induction m, hm using Nat.le_induction with
      | base => norm_num
      | succ j _ ih =>
        have hcb : ((j : ℝ) + 1) * ((2 * (j + 1)).choose (j + 1) : ℝ) =
            2 * (2 * (j : ℝ) + 1) * ((2 * j).choose j : ℝ) := by
          exact_mod_cast (by simpa only [Nat.centralBinom_eq_two_mul_choose] using
            Nat.succ_mul_centralBinom_succ j :
              (j + 1) * (2 * (j + 1)).choose (j + 1) = 2 * (2 * j + 1) * (2 * j).choose j)
        rw [show ((2 * (j + 1)).choose (j + 1) : ℝ) / (4 : ℝ) ^ (j + 1) =
            (2 * (j : ℝ) + 1) / (2 * (j : ℝ) + 2) * (((2 * j).choose j : ℝ) / (4 : ℝ) ^ j) by
            rw [pow_succ]; field_simp [(by positivity : (j : ℝ) + 1 ≠ 0),
              (by positivity : (2 * (j : ℝ) + 2) ≠ 0)]; linarith, mul_pow, div_pow, ← mul_assoc]
        push_cast; refine ih.trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
        rw [mul_div_assoc', le_div_iff₀ (by positivity)]; nlinarith
    have hQ0_ge : 1 / (2 * Real.sqrt ((k + 1 : ℕ) : ℝ)) ≤ Q.real {0} := by
      dsimp only [Q, N, μ]
      rw [rademacherMeasure_convolutionPower_two_mul_zero (k + 1), div_le_iff₀ (by positivity)]
      set qk : ℝ := (((2 * (k + 1)).choose (k + 1) : ℝ) / (4 : ℝ) ^ (k + 1)) *
        (2 * Real.sqrt ((k + 1 : ℕ) : ℝ))
      have hqk_nn : 0 ≤ qk := by positivity
      have hqk_sq : 1 ≤ qk ^ 2 := (hq (k + 1) (by omega)).trans_eq (by
        dsimp only [qk]; rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]; ring)
      nlinarith
    have hsk_pos : 0 < Real.sqrt ((k + 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr (by positivity)
    rw [hdiff_eq, show Real.sqrt (N : ℝ) = Real.sqrt 2 * Real.sqrt ((k + 1 : ℕ) : ℝ) by
      dsimp only [N]; rw [Nat.cast_mul, Nat.cast_ofNat, Real.sqrt_mul (by norm_num)]]
    calc 1 / (2 * Real.sqrt 2) = (Real.sqrt 2 * Real.sqrt ((k + 1 : ℕ) : ℝ)) *
          ((1 / (2 * Real.sqrt ((k + 1 : ℕ) : ℝ))) / 2) := by
          field_simp [hsk_pos.ne', (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne']
          linarith [Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      _ ≤ (Real.sqrt 2 * Real.sqrt ((k + 1 : ℕ) : ℝ)) * (Q.real {0} / 2) := by gcongr
  refine ⟨inferInstance, TauCeti.Probability.integrable_rademacherMeasure _,
    by rw [hv1]; norm_num, hγ₁0, not_isCramerNonlattice_rademacherMeasure, hlb, fun htend ↦ ?_⟩
  obtain ⟨k, hk⟩ := ((htend.comp (tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun k hk ↦ by omega⟩ :
    Tendsto (fun k : ℕ ↦ 2 * (k + 1)) atTop atTop)).eventually
      (Iio_mem_nhds (by positivity : (0 : ℝ) < 1 / (2 * Real.sqrt 2)))).exists
  exact absurd ((hlb k).trans (mul_le_mul_of_nonneg_left (le_csSup
    (bddAbove_range_abs_cdf_sub_edgeworthOneTermCDF (μS (2 * (k + 1))) γ₁ (2 * (k + 1)))
    (Set.mem_range_self 0)) (Real.sqrt_nonneg _)) |>.trans_lt hk) (lt_irrefl _)

end ProbabilityTheory

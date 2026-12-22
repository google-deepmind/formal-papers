module

public import PaperLib.Probability.Moments.OrliczPsiNorm
public import Mathlib.Basic.Real.Basic

import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import TauCeti.Probability.Distributions.Pareto.Basic

/-!
# Subexponential ($\psi_1$) Moment Growth, Complex Directional Bounds, and Tail Integrability

Reusable moment and exponential-integrability estimates for $\psi_1$ subexponential random
variables (`ProbabilityTheory.MemOrliczPsi 1`) on arbitrary probability spaces:
- $L^p$ membership of $|X|$ and integrability of $|X|^m$ for all $m \in \mathbb{N}$.
- Explicit factorial and linear-$m$ moment bounds:
  `∫ |X|^m ≤ (1 + 2 * m!) * ‖X‖_{ψ_1}^m` and `‖X‖_{L^m} ≤ 3 * m * ‖X‖_{ψ_1}` (`m ≥ 1`).
- Complex norm $\psi_1$ triangle control from real and imaginary parts, and directional
  $\psi_1$ moment bounds `∫ ‖Z‖^m ≤ (6 * m * τ)^m`.
- Real and complex directional exponential integrability `∫ exp(t * X) < ∞`
  (`|t| * ‖X‖_{ψ_1} < 1`) and `∫ exp(t * ‖Z‖) < ∞` (`t < (2 * τ)⁻¹`).
- Concrete positive and negative witnesses on `TauCeti.Probability.rademacherMeasure` and
  `ProbabilityTheory.paretoMeasure`.

## Main declarations

- `ProbabilityTheory.memLp_abs_of_memOrliczPsi_one`,
  `ProbabilityTheory.integrable_abs_pow_of_memOrliczPsi_one`,
  `ProbabilityTheory.integral_abs_pow_le_factorial_mul_psiOrliczNorm_pow`,
  `ProbabilityTheory.integral_abs_pow_le_mul_psiOrliczNorm_pow`,
  `ProbabilityTheory.rpow_integral_abs_pow_le_mul_psiOrliczNorm`
- `ProbabilityTheory.memOrliczPsi_one_norm_of_re_im`,
  `ProbabilityTheory.integral_norm_pow_le_of_directional_psiOrliczNorm`
- `ProbabilityTheory.integrable_exp_mul_abs_of_memOrliczPsi_one`,
  `ProbabilityTheory.integrable_exp_mul_norm_of_memOrliczPsi_one`,
  `ProbabilityTheory.integrable_exp_mul_norm_of_directional_psiOrliczNorm`
- `ProbabilityTheory.rademacher_subexponential_moments_witness`,
  `ProbabilityTheory.rademacher_complex_directional_witness`,
  `ProbabilityTheory.pareto_not_memOrliczPsi_one_witness`

## References

* Rohit Agrawal, *Finite-Sample Concentration of the Multinomial in Relative Entropy*,
  arXiv:1904.02291 (2019) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal

namespace ProbabilityTheory

/-! ### 1. Real $\psi_1$ Moment Growth Bounds -/

section RealMoments

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

omit [IsProbabilityMeasure μ] in
private lemma ae_zero_of_psiOrliczNorm_one_eq_zero {X : Ω → ℝ}
    (hX : AEStronglyMeasurable X μ) (hmem : MemOrliczPsi 1 X μ)
    (hzero : psiOrliczNorm 1 X μ = 0) : X =ᵐ[μ] 0 :=
  (eOrliczPsiNorm_eq_zero_iff zero_lt_one hX).mp
    ((ENNReal.toReal_eq_zero_iff _).mp hzero |>.resolve_right hmem)

private lemma lintegral_exp_div_psiOrliczNorm_le_two {X : Ω → ℝ}
    (hX : AEStronglyMeasurable X μ) (hmem : MemOrliczPsi 1 X μ)
    (hpos : 0 < psiOrliczNorm 1 X μ) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (|X ω| / psiOrliczNorm 1 X μ)) ∂μ ≤ 2 := by
  have h1 := lintegral_psiOrlicz_div_psiOrliczNorm_le_one zero_lt_one hX hmem hpos
  simp_rw [show ∀ ω, ENNReal.ofReal (Real.exp (|X ω| / psiOrliczNorm 1 X μ)) =
      ENNReal.ofReal (psiOrlicz 1 (|X ω| / psiOrliczNorm 1 X μ)) + 1 from fun ω ↦ by
    rw [← ENNReal.ofReal_one,
      ← ENNReal.ofReal_add (psiOrlicz_nonneg 1 (div_nonneg (abs_nonneg _) hpos.le)) zero_le_one,
      psiOrlicz_def, Real.rpow_one, sub_add_cancel]]
  rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one]
  exact (add_le_add_left h1 1).trans_eq one_add_one_eq_two

private lemma integrable_exp_div_psiOrliczNorm {X : Ω → ℝ}
    (hX : AEStronglyMeasurable X μ) (hmem : MemOrliczPsi 1 X μ)
    (hpos : 0 < psiOrliczNorm 1 X μ) :
    Integrable (fun ω ↦ Real.exp (|X ω| / psiOrliczNorm 1 X μ)) μ := by
  refine ⟨Real.continuous_exp.comp_aestronglyMeasurable
    ((continuous_id.div_const (psiOrliczNorm 1 X μ)).comp_aestronglyMeasurable hX.norm), ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ ↦ Real.exp_nonneg _)]
  exact (lintegral_exp_div_psiOrliczNorm_le_two hX hmem hpos).trans_lt ENNReal.ofNat_lt_top

private lemma integral_exp_div_psiOrliczNorm_le_two {X : Ω → ℝ}
    (hX : AEStronglyMeasurable X μ) (hmem : MemOrliczPsi 1 X μ)
    (hpos : 0 < psiOrliczNorm 1 X μ) :
    ∫ ω, Real.exp (|X ω| / psiOrliczNorm 1 X μ) ∂μ ≤ 2 := by
  have hint := integrable_exp_div_psiOrliczNorm hX hmem hpos
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ Real.exp_nonneg _)
    hint.aestronglyMeasurable]
  exact ENNReal.toReal_le_of_le_ofReal zero_le_two
    (by simpa using lintegral_exp_div_psiOrliczNorm_le_two hX hmem hpos)

private lemma factorial_le_pow_self (m : ℕ) : m.factorial ≤ m ^ m := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Nat.factorial_succ, pow_succ']
    exact Nat.mul_le_mul_left (k + 1) (ih.trans (Nat.pow_le_pow_left (Nat.le_succ k) k))

/-- If `X ∈ L^{ψ₁}(μ)` is a.e.-strongly-measurable on a probability space, then `|X|` belongs to
`L^p(μ)` for every finite `p : ℝ≥0`. -/
theorem memLp_abs_of_memOrliczPsi_one {X : Ω → ℝ} (hX : AEStronglyMeasurable X μ)
    (hmem : MemOrliczPsi 1 X μ) (p : ℝ≥0) :
    MemLp (fun ω ↦ |X ω|) (p : ℝ≥0∞) μ := by
  simpa only [Real.norm_eq_abs] using (hmem.memLp zero_lt_one hX p).norm

/-- Every natural absolute moment `|X| ^ m` (`m : ℕ`) of an a.e.-strongly-measurable
`X ∈ L^{ψ₁}(μ)` is Bochner integrable. -/
theorem integrable_abs_pow_of_memOrliczPsi_one {X : Ω → ℝ} (hX : AEStronglyMeasurable X μ)
    (hmem : MemOrliczPsi 1 X μ) (m : ℕ) :
    Integrable (fun ω ↦ |X ω| ^ m) μ := by
  rcases eq_or_ne m 0 with rfl | hm
  · simp
  · simpa only [Real.norm_eq_abs] using
      (hmem.memLp zero_lt_one hX (m : ℝ≥0)).integrable_norm_pow hm

/-- **Factorial moment bound for $\psi_1$ variables**: for every `m : ℕ` and
a.e.-strongly-measurable `X ∈ L^{ψ₁}(μ)`,
`∫ ω, |X ω| ^ m ∂μ ≤ (1 + 2 * (m.factorial : ℝ)) * (psiOrliczNorm 1 X μ) ^ m`. -/
theorem integral_abs_pow_le_factorial_mul_psiOrliczNorm_pow {X : Ω → ℝ}
    (hX : AEStronglyMeasurable X μ) (hmem : MemOrliczPsi 1 X μ) (m : ℕ) :
    ∫ ω, |X ω| ^ m ∂μ ≤ (1 + 2 * (m.factorial : ℝ)) * (psiOrliczNorm 1 X μ) ^ m := by
  rcases eq_or_ne m 0 with rfl | hm
  · simp [integral_const, probReal_univ]
  · set s : ℝ := psiOrliczNorm 1 X μ
    rcases eq_or_lt_of_le (psiOrliczNorm_nonneg 1 X μ) with hs0 | hspos
    · have hae : (fun ω ↦ |X ω| ^ m) =ᵐ[μ] fun _ ↦ (0 : ℝ) :=
        (ae_zero_of_psiOrliczNorm_one_eq_zero hX hmem hs0.symm).mono fun ω hω ↦ by
          simp [hω, hm]
      rw [integral_congr_ae hae, integral_zero]
      positivity
    · have hint_pow := integrable_abs_pow_of_memOrliczPsi_one hX hmem m
      have hint_exp := integrable_exp_div_psiOrliczNorm hX hmem hspos
      have hpt : ∀ ω, |X ω| ^ m ≤
          (m.factorial : ℝ) * s ^ m * Real.exp (|X ω| / s) := fun ω ↦ by
        have hfac : (|X ω| / s) ^ m ≤ (m.factorial : ℝ) * Real.exp (|X ω| / s) :=
          ((div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos m))).mp
            (Real.pow_div_factorial_le_exp (|X ω| / s) (div_nonneg (abs_nonneg _) hspos.le)
              m)).trans_eq (mul_comm _ _)
        have hpow : |X ω| ^ m = s ^ m * (|X ω| / s) ^ m := by
          rw [div_pow, mul_div_cancel₀ _ (pow_ne_zero m hspos.ne')]
        rw [hpow]
        nlinarith [pow_pos hspos m]
      have hmono := integral_mono hint_pow (hint_exp.const_mul ((m.factorial : ℝ) * s ^ m)) hpt
      rw [integral_const_mul] at hmono
      have hexp := integral_exp_div_psiOrliczNorm_le_two hX hmem hspos
      have hmul : (m.factorial : ℝ) * s ^ m * ∫ ω, Real.exp (|X ω| / s) ∂μ ≤
          2 * (m.factorial : ℝ) * s ^ m := by
        nlinarith [mul_nonneg (Nat.cast_nonneg (m.factorial)) (pow_nonneg hspos.le m)]
      have hadd : 2 * (m.factorial : ℝ) * s ^ m ≤ (1 + 2 * (m.factorial : ℝ)) * s ^ m :=
        mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hspos.le m)
      exact hmono.trans (hmul.trans hadd)

/-- **Subexponential moment growth bound**: for `1 ≤ m` and a.e.-strongly-measurable
`X ∈ L^{ψ₁}(μ)`, `∫ ω, |X ω| ^ m ∂μ ≤ (3 * (m : ℝ) * psiOrliczNorm 1 X μ) ^ m`. -/
theorem integral_abs_pow_le_mul_psiOrliczNorm_pow {X : Ω → ℝ}
    (hX : AEStronglyMeasurable X μ) (hmem : MemOrliczPsi 1 X μ) {m : ℕ} (hm : 1 ≤ m) :
    ∫ ω, |X ω| ^ m ∂μ ≤ (3 * (m : ℝ) * psiOrliczNorm 1 X μ) ^ m := by
  have hfac := integral_abs_pow_le_factorial_mul_psiOrliczNorm_pow hX hmem m
  have h1 : (1 : ℝ) ≤ (m.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos m
  have h2 : (m.factorial : ℝ) ≤ (m : ℝ) ^ m := by exact_mod_cast factorial_le_pow_self m
  have h3 : (3 : ℝ) ≤ (3 : ℝ) ^ m := le_self_pow₀ (by norm_num) (by omega)
  have hcoeff : 1 + 2 * (m.factorial : ℝ) ≤ (3 * (m : ℝ)) ^ m := by
    rw [mul_pow]
    calc 1 + 2 * (m.factorial : ℝ) ≤ 3 * (m.factorial : ℝ) := by linarith
      _ ≤ 3 * (m : ℝ) ^ m := by linarith
      _ ≤ (3 : ℝ) ^ m * (m : ℝ) ^ m :=
        mul_le_mul_of_nonneg_right h3 (pow_nonneg (Nat.cast_nonneg m) m)
  refine hfac.trans ?_
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_right hcoeff (pow_nonneg (psiOrliczNorm_nonneg 1 X μ) m)

/-- **$L^m$-norm linear growth for $\psi_1$ variables**: for `1 ≤ m` and a.e.-strongly-measurable
`X ∈ L^{ψ₁}(μ)`, `(∫ ω, |X ω| ^ m ∂μ) ^ (1 / (m : ℝ)) ≤ 3 * (m : ℝ) * psiOrliczNorm 1 X μ`. -/
theorem rpow_integral_abs_pow_le_mul_psiOrliczNorm {X : Ω → ℝ}
    (hX : AEStronglyMeasurable X μ) (hmem : MemOrliczPsi 1 X μ) {m : ℕ} (hm : 1 ≤ m) :
    (∫ ω, |X ω| ^ m ∂μ) ^ (1 / (m : ℝ)) ≤ 3 * (m : ℝ) * psiOrliczNorm 1 X μ := by
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hrhs_nn : 0 ≤ 3 * (m : ℝ) * psiOrliczNorm 1 X μ :=
    mul_nonneg (by positivity) (psiOrliczNorm_nonneg 1 X μ)
  have hpow := Real.rpow_le_rpow
    (integral_nonneg fun _ ↦ pow_nonneg (abs_nonneg _) m)
    (integral_abs_pow_le_mul_psiOrliczNorm_pow hX hmem hm)
    (one_div_nonneg.mpr (Nat.cast_nonneg m))
  rwa [← Real.rpow_natCast, ← Real.rpow_mul hrhs_nn,
    mul_one_div_cancel hm0, Real.rpow_one] at hpow

end RealMoments

/-! ### 2. Complex Norm and Directional $\psi_1$ Moment Bounds -/

section ComplexDirectional

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

omit [IsProbabilityMeasure μ] in
/-- If both real and imaginary parts of an a.e.-strongly-measurable complex variable `Z` belong
to `L^{ψ₁}(μ)`, then `ω ↦ ‖Z ω‖` belongs to `L^{ψ₁}(μ)` with
`psiOrliczNorm 1 (fun ω ↦ ‖Z ω‖) μ ≤ psiOrliczNorm 1 (fun ω ↦ (Z ω).re) μ +
psiOrliczNorm 1 (fun ω ↦ (Z ω).im) μ`. -/
theorem memOrliczPsi_one_norm_of_re_im {Z : Ω → ℂ} (hZ : AEStronglyMeasurable Z μ)
    (hre : MemOrliczPsi 1 (fun ω ↦ (Z ω).re) μ)
    (him : MemOrliczPsi 1 (fun ω ↦ (Z ω).im) μ) :
    MemOrliczPsi 1 (fun ω ↦ ‖Z ω‖) μ ∧
      psiOrliczNorm 1 (fun ω ↦ ‖Z ω‖) μ ≤
        psiOrliczNorm 1 (fun ω ↦ (Z ω).re) μ + psiOrliczNorm 1 (fun ω ↦ (Z ω).im) μ := by
  have hZm_re : AEStronglyMeasurable (fun ω ↦ (Z ω).re) μ :=
    Complex.continuous_re.comp_aestronglyMeasurable hZ
  have hZm_im : AEStronglyMeasurable (fun ω ↦ (Z ω).im) μ :=
    Complex.continuous_im.comp_aestronglyMeasurable hZ
  have habs_re : AEStronglyMeasurable (fun ω ↦ |(Z ω).re|) μ := hZm_re.norm
  have habs_im : AEStronglyMeasurable (fun ω ↦ |(Z ω).im|) μ := hZm_im.norm
  have hsum_mem : MemOrliczPsi 1 (fun ω ↦ |(Z ω).re| + |(Z ω).im|) μ := by
    rw [memOrliczPsi_iff]
    have hadd := eOrliczPsiNorm_add_le zero_lt_one le_rfl habs_re habs_im
    rw [div_one, sub_self, Real.rpow_zero, ENNReal.ofReal_one, one_mul,
      eOrliczPsiNorm_abs, eOrliczPsiNorm_abs] at hadd
    exact ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hre, him⟩) hadd
  have hpt : ∀ᵐ ω ∂μ, |‖Z ω‖| ≤ |(fun ω ↦ |(Z ω).re| + |(Z ω).im|) ω| :=
    ae_of_all _ fun ω ↦ by
      rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (by positivity)]
      exact Complex.norm_le_abs_re_add_abs_im (Z ω)
  have hmem_norm : MemOrliczPsi 1 (fun ω ↦ ‖Z ω‖) μ := by
    rw [memOrliczPsi_iff]
    exact ne_top_of_le_ne_top hsum_mem (eOrliczPsiNorm_mono_ae zero_lt_one hpt)
  have hle_sum : psiOrliczNorm 1 (fun ω ↦ ‖Z ω‖) μ ≤
      psiOrliczNorm 1 (fun ω ↦ |(Z ω).re| + |(Z ω).im|) μ :=
    psiOrliczNorm_mono_ae zero_lt_one hsum_mem hpt
  have hre_abs : MemOrliczPsi 1 (fun ω ↦ |(Z ω).re|) μ := by
    simpa [memOrliczPsi_iff] using hre
  have him_abs : MemOrliczPsi 1 (fun ω ↦ |(Z ω).im|) μ := by
    simpa [memOrliczPsi_iff] using him
  have htri := psiOrliczNorm_add_le zero_lt_one le_rfl habs_re habs_im hre_abs him_abs
  rw [div_one, sub_self, Real.rpow_zero, one_mul, psiOrliczNorm_abs, psiOrliczNorm_abs] at htri
  exact ⟨hmem_norm, hle_sum.trans htri⟩

private lemma cexp_neg_pi_div_two_mul_I :
    Complex.exp (-((Real.pi / 2 : ℝ) : ℂ) * Complex.I) = -Complex.I := by
  rw [show -((Real.pi / 2 : ℝ) : ℂ) * Complex.I = (((-Real.pi / 2 : ℝ) : ℂ)) * Complex.I by
      push_cast; ring,
    Complex.exp_mul_I]
  rw [show (((-Real.pi / 2 : ℝ) : ℂ)) = (-((Real.pi / 2 : ℝ) : ℂ)) by push_cast; ring]
  simp [Complex.cos_pi_div_two, Complex.sin_pi_div_two]

/-- **Directional $\psi_1$ complex moment bound**: if every real projection
`ω ↦ (exp (-φ * I) * Z ω).re` satisfies `MemOrliczPsi 1` with `psiOrliczNorm ≤ τ` (`0 ≤ τ`),
then for all `m ≥ 1`, `∫ ω, ‖Z ω‖ ^ m ∂μ ≤ (6 * (m : ℝ) * τ) ^ m`. -/
theorem integral_norm_pow_le_of_directional_psiOrliczNorm {Z : Ω → ℂ}
    (hZ : AEStronglyMeasurable Z μ) {τ : ℝ} (hτ : 0 ≤ τ)
    (hdir : ∀ φ : ℝ,
      MemOrliczPsi 1 (fun ω ↦ (Complex.exp (-((φ : ℂ) * Complex.I)) * Z ω).re) μ ∧
      psiOrliczNorm 1 (fun ω ↦ (Complex.exp (-((φ : ℂ) * Complex.I)) * Z ω).re) μ ≤ τ)
    {m : ℕ} (hm : 1 ≤ m) :
    ∫ ω, ‖Z ω‖ ^ m ∂μ ≤ (6 * (m : ℝ) * τ) ^ m := by
  have h0 := hdir 0
  simp only [Complex.ofReal_zero, zero_mul, neg_zero, Complex.exp_zero, one_mul] at h0
  have hpi := hdir (Real.pi / 2)
  have him_eq : (fun ω ↦ (Complex.exp (-(((Real.pi / 2 : ℝ) : ℂ) * Complex.I)) * Z ω).re) =
      fun ω ↦ (Z ω).im := by
    ext ω
    rw [show -(((Real.pi / 2 : ℝ) : ℂ) * Complex.I) = -((Real.pi / 2 : ℝ) : ℂ) * Complex.I by
      ring, cexp_neg_pi_div_two_mul_I]
    simp
  rw [him_eq] at hpi
  obtain ⟨hnorm_mem, hnorm_le⟩ := memOrliczPsi_one_norm_of_re_im hZ h0.1 hpi.1
  have htau_bound : psiOrliczNorm 1 (fun ω ↦ ‖Z ω‖) μ ≤ 2 * τ :=
    hnorm_le.trans (by linarith [h0.2, hpi.2])
  have hmom := integral_abs_pow_le_mul_psiOrliczNorm_pow hZ.norm hnorm_mem hm
  simp_rw [abs_of_nonneg (norm_nonneg _)] at hmom
  refine hmom.trans (pow_le_pow_left₀ (mul_nonneg (by positivity)
    (psiOrliczNorm_nonneg _ _ _)) ?_ m)
  have hm_nn : (0 : ℝ) ≤ 3 * (m : ℝ) := by positivity
  calc 3 * (m : ℝ) * psiOrliczNorm 1 (fun ω ↦ ‖Z ω‖) μ
      ≤ 3 * (m : ℝ) * (2 * τ) := mul_le_mul_of_nonneg_left htau_bound hm_nn
    _ = 6 * (m : ℝ) * τ := by ring
    _ = 6 * (m : ℝ) * τ := by
      have : 0 ≤ 6 * (m : ℝ) * τ := mul_nonneg (by positivity) hτ
      rfl

end ComplexDirectional

/-! ### 3. Subexponential Exponential Integrability -/

section ExponentialIntegrability

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Exponential integrability of `t * |X|` for any `X ∈ L^{ψ₁}(μ)` whenever
`t * psiOrliczNorm 1 X μ < 1`. -/
theorem integrable_exp_mul_abs_of_memOrliczPsi_one {X : Ω → ℝ}
    (hX : AEStronglyMeasurable X μ) (hmem : MemOrliczPsi 1 X μ)
    {t : ℝ} (ht : t * psiOrliczNorm 1 X μ < 1) :
    Integrable (fun ω ↦ Real.exp (t * |X ω|)) μ := by
  have hm_exp : AEStronglyMeasurable (fun ω ↦ Real.exp (t * |X ω|)) μ :=
    Real.continuous_exp.comp_aestronglyMeasurable (hX.norm.const_mul t)
  rcases le_or_gt t 0 with ht0 | htpos
  · refine (integrable_const (1 : ℝ)).mono' hm_exp (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
    exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg ht0 (abs_nonneg _))
  · set s : ℝ := psiOrliczNorm 1 X μ
    rcases eq_or_lt_of_le (psiOrliczNorm_nonneg 1 X μ) with hs0 | hspos
    · have hae : (fun ω ↦ Real.exp (t * |X ω|)) =ᵐ[μ] fun _ ↦ (1 : ℝ) :=
        (ae_zero_of_psiOrliczNorm_one_eq_zero hX hmem hs0.symm).mono fun ω hω ↦ by
          simp [hω]
      exact (integrable_const (1 : ℝ)).congr hae.symm
    · have hts_inv : t ≤ s⁻¹ := by
        rw [← one_div]
        exact (le_div_iff₀ hspos).mpr ht.le
      refine (integrable_exp_div_psiOrliczNorm hX hmem hspos).mono' hm_exp
        (ae_of_all _ fun ω ↦ ?_)
      rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
      refine Real.exp_le_exp.mpr ?_
      rw [div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_right hts_inv (abs_nonneg _)

/-- Exponential integrability of `t * X` for any `X ∈ L^{ψ₁}(μ)` whenever
`|t| * psiOrliczNorm 1 X μ < 1`. -/
theorem integrable_exp_mul_norm_of_memOrliczPsi_one {X : Ω → ℝ}
    (hX : AEStronglyMeasurable X μ) (hmem : MemOrliczPsi 1 X μ)
    {t : ℝ} (ht : |t| * psiOrliczNorm 1 X μ < 1) :
    Integrable (fun ω ↦ Real.exp (t * X ω)) μ := by
  have hm_exp : AEStronglyMeasurable (fun ω ↦ Real.exp (t * X ω)) μ :=
    Real.continuous_exp.comp_aestronglyMeasurable (hX.const_mul t)
  refine (integrable_exp_mul_abs_of_memOrliczPsi_one hX hmem ht).mono' hm_exp
    (ae_of_all _ fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
  exact Real.exp_le_exp.mpr ((le_abs_self (t * X ω)).trans_eq (abs_mul t (X ω)))

/-- Complex directional exponential integrability: if every real projection
`ω ↦ (exp (-φ * I) * Z ω).re` satisfies `MemOrliczPsi 1` with `psiOrliczNorm ≤ τ` (`0 < τ`),
then `ω ↦ Real.exp (t * ‖Z ω‖)` is integrable whenever `0 ≤ t < (2 * τ)⁻¹`. -/
theorem integrable_exp_mul_norm_of_directional_psiOrliczNorm {Z : Ω → ℂ}
    (hZ : AEStronglyMeasurable Z μ) {τ : ℝ} (hτ : 0 < τ)
    (hdir : ∀ φ : ℝ,
      MemOrliczPsi 1 (fun ω ↦ (Complex.exp (-((φ : ℂ) * Complex.I)) * Z ω).re) μ ∧
      psiOrliczNorm 1 (fun ω ↦ (Complex.exp (-((φ : ℂ) * Complex.I)) * Z ω).re) μ ≤ τ)
    {t : ℝ} (ht0 : 0 ≤ t) (ht : t < (2 * τ)⁻¹) :
    Integrable (fun ω ↦ Real.exp (t * ‖Z ω‖)) μ := by
  have h0 := hdir 0
  simp only [Complex.ofReal_zero, zero_mul, neg_zero, Complex.exp_zero, one_mul] at h0
  have hpi := hdir (Real.pi / 2)
  have him_eq : (fun ω ↦ (Complex.exp (-(((Real.pi / 2 : ℝ) : ℂ) * Complex.I)) * Z ω).re) =
      fun ω ↦ (Z ω).im := by
    ext ω
    rw [show -(((Real.pi / 2 : ℝ) : ℂ) * Complex.I) = -((Real.pi / 2 : ℝ) : ℂ) * Complex.I by
      ring, cexp_neg_pi_div_two_mul_I]
    simp
  rw [him_eq] at hpi
  obtain ⟨hnorm_mem, hnorm_le⟩ := memOrliczPsi_one_norm_of_re_im hZ h0.1 hpi.1
  have htau_bound : psiOrliczNorm 1 (fun ω ↦ ‖Z ω‖) μ ≤ 2 * τ :=
    hnorm_le.trans (by linarith [h0.2, hpi.2])
  have ht_mul : t * (2 * τ) < 1 := by
    rw [← one_div] at ht
    exact (lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * τ)).mp ht
  have hts : t * psiOrliczNorm 1 (fun ω ↦ ‖Z ω‖) μ < 1 :=
    (mul_le_mul_of_nonneg_left htau_bound ht0).trans_lt ht_mul
  have hint := integrable_exp_mul_abs_of_memOrliczPsi_one hZ.norm hnorm_mem hts
  simpa only [abs_of_nonneg (norm_nonneg _)] using hint

end ExponentialIntegrability

/-! ### 4. Concrete Positive and Negative Witnesses -/

section Witnesses

/-- Positive real witness on `TauCeti.Probability.rademacherMeasure`: `id` belongs to
`L^{ψ₁}` with `psiOrliczNorm = (Real.log 2)⁻¹`, satisfies the polynomial moment bound
`1 ≤ (3 * m / log 2)^m` for `1 ≤ m`, and has integrable `exp (t * x)` for `|t| < Real.log 2`. -/
theorem rademacher_subexponential_moments_witness :
    MemOrliczPsi 1 (id : ℝ → ℝ) TauCeti.Probability.rademacherMeasure ∧
    psiOrliczNorm 1 (id : ℝ → ℝ) TauCeti.Probability.rademacherMeasure = (Real.log 2)⁻¹ ∧
    (∀ m : ℕ, 1 ≤ m →
      ∫ x : ℝ, |x| ^ m ∂TauCeti.Probability.rademacherMeasure ≤ (3 * (m : ℝ) / Real.log 2) ^ m) ∧
    (∀ t : ℝ, |t| < Real.log 2 →
      Integrable (fun x : ℝ ↦ Real.exp (t * x)) TauCeti.Probability.rademacherMeasure) := by
  obtain ⟨hmem, hnorm⟩ := memOrliczPsi_id_rademacherMeasure zero_lt_one
  rw [div_one, Real.rpow_one, one_div] at hnorm
  refine ⟨hmem, hnorm, fun m hm ↦ ?_, fun t ht ↦ ?_⟩
  · have hpow := integral_abs_pow_le_mul_psiOrliczNorm_pow aestronglyMeasurable_id hmem hm
    rwa [hnorm, ← div_eq_mul_inv] at hpow
  · refine integrable_exp_mul_norm_of_memOrliczPsi_one aestronglyMeasurable_id hmem ?_
    rw [hnorm, ← div_eq_mul_inv]
    exact (div_lt_one (Real.log_pos one_lt_two)).mpr ht

/-- Positive complex directional witness on `TauCeti.Probability.rademacherMeasure`: embedding
`Z(x) = (x : ℂ)` satisfies the directional $\psi_1$ bound with `τ = (Real.log 2)⁻¹`, giving
explicit moment bounds `∫ ‖Z‖^m ≤ (6 * m / log 2)^m` and exponential integrability on
`0 ≤ t < Real.log 2 / 2`. -/
theorem rademacher_complex_directional_witness :
    let Z : ℝ → ℂ := fun x ↦ (x : ℂ)
    let τ : ℝ := (Real.log 2)⁻¹
    (0 < τ) ∧
    (∀ φ : ℝ,
      MemOrliczPsi 1 (fun x ↦ (Complex.exp (-((φ : ℂ) * Complex.I)) * Z x).re)
        TauCeti.Probability.rademacherMeasure ∧
      psiOrliczNorm 1 (fun x ↦ (Complex.exp (-((φ : ℂ) * Complex.I)) * Z x).re)
        TauCeti.Probability.rademacherMeasure ≤ τ) ∧
    (∀ m : ℕ, 1 ≤ m →
      ∫ x : ℝ, ‖Z x‖ ^ m ∂TauCeti.Probability.rademacherMeasure ≤
        (6 * (m : ℝ) * τ) ^ m) ∧
    (∀ t : ℝ, 0 ≤ t → t < (2 * τ)⁻¹ →
      Integrable (fun x : ℝ ↦ Real.exp (t * ‖Z x‖)) TauCeti.Probability.rademacherMeasure) := by
  intro Z τ
  obtain ⟨hmem, hnorm⟩ := memOrliczPsi_id_rademacherMeasure zero_lt_one
  rw [div_one, Real.rpow_one, one_div] at hnorm
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hτ : 0 < τ := inv_pos.mpr hlog2
  have hZ : AEStronglyMeasurable Z TauCeti.Probability.rademacherMeasure :=
    Complex.continuous_ofReal.measurable.aestronglyMeasurable
  have hdir : ∀ φ : ℝ,
      MemOrliczPsi 1 (fun x ↦ (Complex.exp (-((φ : ℂ) * Complex.I)) * Z x).re)
        TauCeti.Probability.rademacherMeasure ∧
      psiOrliczNorm 1 (fun x ↦ (Complex.exp (-((φ : ℂ) * Complex.I)) * Z x).re)
        TauCeti.Probability.rademacherMeasure ≤ τ := fun φ ↦ by
    have hre : (fun x : ℝ ↦ (Complex.exp (-((φ : ℂ) * Complex.I)) * Z x).re) =
        fun x : ℝ ↦ Real.cos φ * id x := by
      ext x
      have hce : Complex.exp (-((φ : ℂ) * Complex.I)) =
          Complex.cos (φ : ℂ) - Complex.sin (φ : ℂ) * Complex.I := by
        rw [← neg_mul, ← Complex.ofReal_neg, Complex.exp_mul_I]
        simp [Complex.cos_neg, Complex.sin_neg, sub_eq_add_neg]
      rw [hce, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
      simp only [Z, Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, id_eq]
      ring
    rw [hre]
    refine ⟨?_, ?_⟩
    · rw [memOrliczPsi_iff, eOrliczPsiNorm_const_mul zero_lt_one]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hmem
    · rw [psiOrliczNorm_const_mul zero_lt_one, hnorm]
      exact (mul_le_mul_of_nonneg_right (Real.abs_cos_le_one φ) hτ.le).trans_eq (one_mul τ)
  refine ⟨hτ, hdir,
    fun _ hm ↦ integral_norm_pow_le_of_directional_psiOrliczNorm hZ hτ.le hdir hm,
    fun _ ht0 ht ↦ integrable_exp_mul_norm_of_directional_psiOrliczNorm hZ hτ hdir ht0 ht⟩

/-- Hypothesis-sharpness negative witness: under `ProbabilityTheory.paretoMeasure 1 2`,
`MemOrliczPsi 1 id` fails and `exp (t * x)` fails to be integrable for every `t > 0`. -/
theorem pareto_not_memOrliczPsi_one_witness :
    ¬ MemOrliczPsi 1 (id : ℝ → ℝ) (paretoMeasure 1 2) ∧
    ∀ t : ℝ, 0 < t → ¬ Integrable (fun x : ℝ ↦ Real.exp (t * x)) (paretoMeasure 1 2) := by
  have hnot := not_memOrliczPsi_id_paretoMeasure zero_lt_one two_pos zero_lt_one
  refine ⟨hnot, fun t ht hint ↦ hnot ?_⟩
  have : IsProbabilityMeasure (paretoMeasure 1 2) :=
    isProbabilityMeasure_paretoMeasure zero_lt_one two_pos
  refine (memOrliczPsi_one_iff_exists_integrable_rpow_abs aestronglyMeasurable_id).mpr
    ⟨Real.exp t, Real.one_lt_exp_iff.mpr ht, ?_⟩
  refine hint.congr ((TauCeti.Probability.ae_paretoMeasure_mem_Ici 1 2).mono fun x hx ↦ ?_)
  dsimp only [id_eq]
  rw [Real.rpow_def_of_pos (Real.exp_pos t), Real.log_exp,
    abs_of_nonneg (zero_le_one.trans hx)]

end Witnesses

end ProbabilityTheory

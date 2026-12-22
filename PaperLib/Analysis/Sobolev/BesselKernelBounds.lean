module

public import PaperLib.Analysis.Sobolev.BesselKernel
public import PaperLib.MeasureTheory.Function.LorentzSpace
public import PaperLib.Probability.ParabolicSPDE.BesselKernel
public import Mathlib.Analysis.InnerProductSpace.PiL2

import TauCeti.Analysis.Fourier.ChangeOfVariables
import TauCeti.MeasureTheory.Function.Lp.Dilation
import TauCeti.MeasureTheory.Integral.NormRpow

/-!
# Pointwise Bounds, Fourier Transform, and Lorentz Membership of the Bessel Kernel

Establishes (under standard Lean axioms) the sharp pointwise asymptotics, Fourier transform,
strict positivity, and weak- and strong-$L^p$ membership of the probabilistic Euclidean Bessel
potential kernel `ProbabilityTheory.besselKernel s` on a finite-dimensional real inner product
space `E` of dimension `d = Module.finrank ℝ E`:

1. **Rescaling relation and Fourier transform**:
   `ProbabilityTheory.besselKernel s x = (2 * π) ^ (-d) * TauCeti.besselKernel s ((2 * π)⁻¹ • x)`
   and its inverse (`ProbabilityTheory.besselKernel_eq_smul_tauCeti`,
   `ProbabilityTheory.tauCeti_besselKernel_eq_smul`), yielding the classical Stein inverse Fourier
   transform `𝓕⁻ (besselKernel s) ξ = (1 + 4π² ‖ξ‖²) ^ (-s / 2)`
   (`ProbabilityTheory.fourierInv_besselKernel`).
2. **Integrability off the origin and strict positivity**:
   for every `x ≠ 0` and every `s : ℝ`, the heat-kernel subordination integrand is integrable on
   `(0, ∞)` (`ProbabilityTheory.integrableOn_besselSubordinate`), giving pointwise strict
   positivity `0 < besselKernel s x` for `s > 0` and `x ≠ 0` (`ProbabilityTheory.besselKernel_pos`)
   and strict positivity of integrals over arbitrary positive-measure sets on nontrivial spaces
   (`ProbabilityTheory.setIntegral_besselKernel_pos`).
3. **Global Riesz and exponential upper bounds, and local Riesz lower bound**:
   for `0 < s < d`, `besselKernel s x` is globally bounded by `C * ‖x‖ ^ (s - d)` on `x ≠ 0` and
   almost everywhere (`ProbabilityTheory.exists_besselKernel_le_riesz`,
   `ProbabilityTheory.exists_ae_besselKernel_le_riesz`), decays exponentially as
   `C * exp (-‖x‖ / 2)` on `1 ≤ ‖x‖` for every `s > 0`
   (`ProbabilityTheory.exists_besselKernel_le_exp`), and satisfies the matching local lower bound
   `c * ‖x‖ ^ (s - d) ≤ besselKernel s x` on `0 < ‖x‖ ≤ 1` when `0 < s < d`
   (`ProbabilityTheory.exists_besselKernel_ge_riesz`).
4. **`L^r`, weak-`L^{d/(d-s)}`, and sharpness**:
   for `0 < s < d`, `besselKernel s ∈ L^r(E)` for `1 ≤ r < d / (d - s)`
   (`ProbabilityTheory.memLp_besselKernel_of_lt`), `besselKernel s ∈ L^{d / (d-s), ∞}(E)`
   (`ProbabilityTheory.memLorentz_besselKernel_weak`), and `besselKernel s ∉ L^r(E)` for
   `d / (d - s) ≤ r < ∞` (`ProbabilityTheory.not_memLp_besselKernel_of_le`), witnessed concretely
   on `EuclideanSpace ℝ (Fin 2)` at `s = 1` (`memLorentz_besselKernel_one_euclidean2`,
   `memLp_besselKernel_one_euclidean2_three_halves`,
   `not_memLp_besselKernel_one_euclidean2_two`).

## Main declarations

* `ProbabilityTheory.besselKernel_eq_smul_tauCeti`,
  `ProbabilityTheory.tauCeti_besselKernel_eq_smul`,
  `ProbabilityTheory.fourierInv_besselKernel`.
* `ProbabilityTheory.integrableOn_besselSubordinate`, `ProbabilityTheory.besselKernel_pos`,
  `ProbabilityTheory.setIntegral_besselKernel_pos`.
* `ProbabilityTheory.exists_besselKernel_le_riesz`,
  `ProbabilityTheory.exists_ae_besselKernel_le_riesz`,
  `ProbabilityTheory.exists_besselKernel_le_exp`,
  `ProbabilityTheory.exists_besselKernel_ge_riesz`.
* `ProbabilityTheory.memLp_besselKernel_of_lt`,
  `ProbabilityTheory.memLorentz_besselKernel_weak`,
  `ProbabilityTheory.not_memLp_besselKernel_of_le`.
* `ProbabilityTheory.memLorentz_besselKernel_one_euclidean2`,
  `ProbabilityTheory.memLp_besselKernel_one_euclidean2_three_halves`,
  `ProbabilityTheory.not_memLp_besselKernel_one_euclidean2_two`.

## References

* Ana Čolović, Xinyu Gao, *Boundedness of Bilinear Bessel Potentials*, arXiv:2603.15962 (2026)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

namespace ProbabilityTheory

open Filter MeasureTheory Metric Set TauCeti
open scoped ENNReal FourierTransform Real

section BesselKernelRelation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma heatKernel_div_two_pi_sq_smul {u : ℝ} (hu : 0 < u) (x : E) :
    TauCeti.heatKernel (u / (2 * π) ^ 2) ((2 * π)⁻¹ • x) =
      (2 * π) ^ (Module.finrank ℝ E : ℝ) * TauCeti.heatKernel u x := by
  have h2π : 0 < 2 * π := by positivity
  have h4πu : 0 < 4 * π * u := by positivity
  have hnorm : -‖(2 * π)⁻¹ • x‖ ^ 2 / (4 * (u / (2 * π) ^ 2)) = -‖x‖ ^ 2 / (4 * u) := by
    rw [norm_smul, norm_inv, Real.norm_of_nonneg h2π.le]
    field_simp
  have hpre :
      (4 * π * (u / (2 * π) ^ 2)) ^ (-(Module.finrank ℝ E : ℝ) / 2) =
        (2 * π) ^ (Module.finrank ℝ E : ℝ) *
          (4 * π * u) ^ (-(Module.finrank ℝ E : ℝ) / 2) := by
    rw [show 4 * π * (u / (2 * π) ^ 2) = (4 * π * u) / (2 * π) ^ 2 by ring,
      Real.div_rpow h4πu.le (by positivity), div_eq_mul_inv,
      ← Real.rpow_neg (by positivity),
      show -(-(Module.finrank ℝ E : ℝ) / 2) = (Module.finrank ℝ E : ℝ) / 2 by ring,
      ← Real.rpow_two (2 * π), ← Real.rpow_mul h2π.le,
      show (2 : ℝ) * ((Module.finrank ℝ E : ℝ) / 2) = (Module.finrank ℝ E : ℝ) by ring, mul_comm]
  rw [TauCeti.heatKernel_apply, TauCeti.heatKernel_apply, hpre, hnorm]
  ring

/-- **Rescaling identity relating `ProbabilityTheory.besselKernel` and `TauCeti.besselKernel`:**
for every `s : ℝ` and `x : E`,
`besselKernel s x = (2 * π) ^ (-dim E) * TauCeti.besselKernel s ((2 * π)⁻¹ • x)`. -/
theorem besselKernel_eq_smul_tauCeti (s : ℝ) (x : E) :
    besselKernel s x =
      (2 * π) ^ (-(Module.finrank ℝ E : ℝ)) * TauCeti.besselKernel s ((2 * π)⁻¹ • x) := by
  have h2π : 0 < 2 * π := by positivity
  have hmul : (2 * π) ^ (-(Module.finrank ℝ E : ℝ)) * (2 * π) ^ (Module.finrank ℝ E : ℝ) = 1 := by
    rw [← Real.rpow_add h2π, neg_add_cancel, Real.rpow_zero]
  rw [besselKernel_def, TauCeti.besselKernel_def]
  have heq : EqOn
      (fun t : ℝ ↦ t ^ (s / 2 - 1) * Real.exp (-t) * TauCeti.heatKernel t x)
      (fun t : ℝ ↦ (2 * π) ^ (-(Module.finrank ℝ E : ℝ)) *
        (t ^ (s / 2 - 1) * Real.exp (-t) *
          TauCeti.heatKernel (t / (2 * π) ^ 2) ((2 * π)⁻¹ • x)))
      (Ioi 0) := by
    intro t ht
    dsimp only
    rw [heatKernel_div_two_pi_sq_smul ht x]
    calc t ^ (s / 2 - 1) * Real.exp (-t) * TauCeti.heatKernel t x
        = ((2 * π) ^ (-(Module.finrank ℝ E : ℝ)) * (2 * π) ^ (Module.finrank ℝ E : ℝ)) *
            (t ^ (s / 2 - 1) * Real.exp (-t) * TauCeti.heatKernel t x) := by rw [hmul, one_mul]
      _ = _ := by ring
  rw [setIntegral_congr_fun measurableSet_Ioi heq, integral_const_mul]
  ring

/-- **Inverse rescaling identity relating `TauCeti.besselKernel` and
`ProbabilityTheory.besselKernel`:** for every `s : ℝ` and `x : E`,
`TauCeti.besselKernel s x = (2 * π) ^ (dim E) * besselKernel s ((2 * π) • x)`. -/
theorem tauCeti_besselKernel_eq_smul (s : ℝ) (x : E) :
    TauCeti.besselKernel s x =
      (2 * π) ^ (Module.finrank ℝ E : ℝ) * besselKernel s ((2 * π) • x) := by
  have h2π : 0 < 2 * π := by positivity
  rw [besselKernel_eq_smul_tauCeti s ((2 * π) • x), inv_smul_smul₀ h2π.ne', ← mul_assoc,
    ← Real.rpow_add h2π, add_neg_cancel, Real.rpow_zero, one_mul]

end BesselKernelRelation

section BesselKernelFourier

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma fourier_besselKernel_aux {s : ℝ} (hs : 0 < s) (ξ : E) :
    𝓕 (fun x : E ↦ (besselKernel s x : ℂ)) ξ =
      (((1 + 4 * π ^ 2 * ‖ξ‖ ^ 2) ^ (-s / 2) : ℝ) : ℂ) := by
  have h2π : 0 < 2 * π := by positivity
  have hfun : (fun x : E ↦ (besselKernel s x : ℂ)) =
      (((2 * π) ^ (-(Module.finrank ℝ E : ℝ)) : ℝ) : ℂ) •
        fun x : E ↦ (TauCeti.besselKernel s ((2 * π)⁻¹ • x) : ℂ) := by
    ext x
    rw [besselKernel_eq_smul_tauCeti s x, Complex.ofReal_mul, Pi.smul_apply, smul_eq_mul]
  have hsmul :
      (fun x : E ↦ Real.fourierChar (-(inner ℝ x ξ : ℝ)) •
        ((((2 * π) ^ (-(Module.finrank ℝ E : ℝ)) : ℝ) : ℂ) •
          (TauCeti.besselKernel s ((2 * π)⁻¹ • x) : ℂ))) =
      fun x : E ↦ (((2 * π) ^ (-(Module.finrank ℝ E : ℝ)) : ℝ) : ℂ) •
        (Real.fourierChar (-(inner ℝ x ξ : ℝ)) •
          (TauCeti.besselKernel s ((2 * π)⁻¹ • x) : ℂ)) := by
    ext x
    exact smul_comm _ _ _
  rw [hfun, Real.fourier_eq]
  simp only [Pi.smul_apply]
  rw [hsmul, integral_smul, ← Real.fourier_eq,
    TauCeti.fourier_comp_smul (fun y : E ↦ (TauCeti.besselKernel s y : ℂ)) (2 * π)⁻¹ ξ,
    inv_inv, TauCeti.fourier_besselKernel hs ((2 * π) • ξ), Complex.real_smul,
    smul_eq_mul]
  have hnorm_sq : ‖(2 * π) • ξ‖ ^ 2 = 4 * π ^ 2 * ‖ξ‖ ^ 2 := by
    rw [norm_smul, Real.norm_of_nonneg h2π.le, mul_pow]
    ring
  rw [hnorm_sq, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
  congr 1
  have hcoeff : ((2 * π) ^ (-(Module.finrank ℝ E : ℝ))) *
      |(2 * π)⁻¹ ^ Module.finrank ℝ E|⁻¹ = 1 := by
    rw [abs_of_pos (by positivity), inv_pow, inv_inv, ← Real.rpow_natCast,
      ← Real.rpow_add h2π, neg_add_cancel, Real.rpow_zero]
  rw [← mul_assoc, hcoeff, one_mul]

/-- **Inverse Fourier transform of `ProbabilityTheory.besselKernel`:** for `0 < s` and every
`ξ : E`, `𝓕⁻ (besselKernel s) ξ = (1 + 4π² ‖ξ‖²) ^ (-s / 2)`. -/
theorem fourierInv_besselKernel {s : ℝ} (hs : 0 < s) (ξ : E) :
    𝓕⁻ (fun x : E ↦ (besselKernel s x : ℂ)) ξ =
      (((1 + 4 * π ^ 2 * ‖ξ‖ ^ 2) ^ (-s / 2) : ℝ) : ℂ) := by
  rw [Real.fourierInv_eq_fourier_neg, fourier_besselKernel_aux hs, norm_neg]

end BesselKernelFourier

section BesselKernelBounds

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma heatKernel_eq_mul_rpow_exp {t : ℝ} (ht : 0 < t) (x : E) :
    TauCeti.heatKernel t x =
      (4 * π) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
        t ^ (-(Module.finrank ℝ E : ℝ) / 2) * Real.exp (-‖x‖ ^ 2 / (4 * t)) := by
  rw [TauCeti.heatKernel_apply, Real.mul_rpow (by positivity) ht.le]

private lemma exp_neg_div_le_factorial_mul {c t : ℝ} (hc : 0 < c) (ht : 0 < t) (k : ℕ) :
    Real.exp (-c / t) ≤ (Nat.factorial k : ℝ) * c ^ (-(k : ℝ)) * t ^ k := by
  have hpow := Real.pow_div_factorial_le_exp (x := c / t) (div_nonneg hc.le ht.le) k
  have hct_pos : 0 < (c / t) ^ k := pow_pos (div_pos hc ht) k
  have hk_pos : (0 : ℝ) < Nat.factorial k := by positivity
  rw [neg_div, Real.exp_neg]
  calc (Real.exp (c / t))⁻¹
      ≤ ((c / t) ^ k / (Nat.factorial k : ℝ))⁻¹ := inv_anti₀ (div_pos hct_pos hk_pos) hpow
    _ = (Nat.factorial k : ℝ) * c ^ (-(k : ℝ)) * t ^ k := by
        rw [inv_div, div_pow, div_div_eq_mul_div, ← Real.rpow_natCast c k,
          Real.rpow_neg hc.le, div_eq_mul_inv]
        ring

private lemma integrableOn_rpow_mul_exp_neg_mul_exp_neg_div (p : ℝ) {a c : ℝ}
    (ha : 0 < a) (hc : 0 < c) :
    IntegrableOn (fun t : ℝ ↦ t ^ p * Real.exp (-a * t) * Real.exp (-c / t)) (Ioi 0) volume := by
  obtain ⟨k, hk⟩ := exists_nat_gt (-p - 1)
  have hα : 0 < p + k + 1 := by linarith
  have hγ : IntegrableOn (fun u : ℝ ↦ Real.exp (-u) * u ^ (p + k + 1 - 1)) (Ioi 0) volume :=
    Real.GammaIntegral_convergent hα
  have hγ_scaled : IntegrableOn (fun t : ℝ ↦ Real.exp (-a * t) * (a * t) ^ (p + k)) (Ioi 0)
      volume := by
    have h1 : IntegrableOn (fun t : ℝ ↦ Real.exp (-(a * t)) * (a * t) ^ (p + k + 1 - 1)) (Ioi 0)
        volume := by
      rw [integrableOn_Ioi_comp_mul_left_iff
        (fun u : ℝ ↦ Real.exp (-u) * u ^ (p + k + 1 - 1)) 0 ha, mul_zero]
      exact hγ
    refine h1.congr_fun (fun t _ ↦ ?_) measurableSet_Ioi
    simp [neg_mul]
  have hmaj : IntegrableOn (fun t : ℝ ↦
      ((Nat.factorial k : ℝ) * c ^ (-(k : ℝ)) * a ^ (-(p + k))) *
        (Real.exp (-a * t) * (a * t) ^ (p + k))) (Ioi 0) volume :=
    hγ_scaled.const_mul _
  refine hmaj.mono' ?_ ?_
  · exact (((measurable_id.pow_const p).mul
      (Real.continuous_exp.measurable.comp (measurable_const.mul measurable_id))).mul
      (Real.continuous_exp.measurable.comp
        (measurable_const.div measurable_id))).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht_pos : 0 < t := ht
    have hle := exp_neg_div_le_factorial_mul hc ht_pos k
    have hpow_eq : t ^ p * t ^ k = a ^ (-(p + k)) * (a * t) ^ (p + k) := by
      rw [← Real.rpow_natCast t k, ← Real.rpow_add ht_pos,
        Real.mul_rpow ha.le ht_pos.le, ← mul_assoc, ← Real.rpow_add ha, neg_add_cancel,
        Real.rpow_zero, one_mul]
    rw [Real.norm_of_nonneg (by positivity)]
    calc t ^ p * Real.exp (-a * t) * Real.exp (-c / t)
        ≤ t ^ p * Real.exp (-a * t) * ((Nat.factorial k : ℝ) * c ^ (-(k : ℝ)) * t ^ k) := by
          gcongr
      _ = (Nat.factorial k : ℝ) * c ^ (-(k : ℝ)) * (Real.exp (-a * t) * (t ^ p * t ^ k)) := by
          ring
      _ = ((Nat.factorial k : ℝ) * c ^ (-(k : ℝ)) * a ^ (-(p + k))) *
            (Real.exp (-a * t) * (a * t) ^ (p + k)) := by rw [hpow_eq]; ring

private lemma integrableOn_rpow_mul_exp_neg_div {α c : ℝ} (hα : α < -1) (hc : 0 < c) :
    IntegrableOn (fun u : ℝ ↦ u ^ α * Real.exp (-c / u)) (Ioi 0) volume := by
  rw [← Set.Ioc_union_Ioi_eq_Ioi (a := (0 : ℝ)) (b := 1) zero_le_one]
  refine IntegrableOn.union ?_ ?_
  · obtain ⟨k, hk⟩ := exists_nat_ge (-α)
    have hαk : 0 ≤ α + k := by linarith
    refine (integrableOn_const (C := (Nat.factorial k : ℝ) * c ^ (-(k : ℝ)))
      (hs := measure_Ioc_lt_top.ne)).mono' ?_ ?_
    · exact ((measurable_id.pow_const α).mul
        (Real.continuous_exp.measurable.comp
          (measurable_const.div measurable_id))).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
      have hu_pos : 0 < u := hu.1
      have hle := exp_neg_div_le_factorial_mul hc hu_pos k
      have hu1 : u ^ (α + k) ≤ 1 := Real.rpow_le_one hu_pos.le hu.2 hαk
      rw [Real.norm_of_nonneg (by positivity)]
      calc u ^ α * Real.exp (-c / u)
          ≤ u ^ α * ((Nat.factorial k : ℝ) * c ^ (-(k : ℝ)) * u ^ k) := by gcongr
        _ = (Nat.factorial k : ℝ) * c ^ (-(k : ℝ)) * u ^ (α + k) := by
            rw [← Real.rpow_natCast u k, mul_left_comm, ← Real.rpow_add hu_pos]
        _ ≤ (Nat.factorial k : ℝ) * c ^ (-(k : ℝ)) * 1 := by gcongr
        _ = (Nat.factorial k : ℝ) * c ^ (-(k : ℝ)) := mul_one _
  · refine (integrableOn_Ioi_rpow_of_lt hα zero_lt_one).mono' ?_ ?_
    · exact ((measurable_id.pow_const α).mul
        (Real.continuous_exp.measurable.comp
          (measurable_const.div measurable_id))).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      have hu_pos : 0 < u := zero_lt_one.trans hu
      have hexp : Real.exp (-c / u) ≤ 1 :=
        Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc.le) hu_pos.le)
      rw [Real.norm_of_nonneg (by positivity)]
      exact mul_le_of_le_one_right (by positivity) hexp

private lemma setIntegral_Ioi_pos_of_pos {g : ℝ → ℝ} (hg_int : IntegrableOn g (Ioi 0) volume)
    (hg_pos : ∀ t ∈ Ioi (0 : ℝ), 0 < g t) : 0 < ∫ t in Ioi (0 : ℝ), g t := by
  refine (setIntegral_pos_iff_support_of_nonneg_ae
    ((ae_restrict_mem measurableSet_Ioi).mono fun t ht ↦ (hg_pos t ht).le) hg_int).2 ?_
  have hsub : Ioi (0 : ℝ) ⊆ Function.support g ∩ Ioi 0 :=
    fun t ht ↦ ⟨(hg_pos t ht).ne', ht⟩
  exact lt_of_lt_of_le (by simp) (measure_mono hsub)

/-- **Integrability of the subordination integrand off the origin:** for every `s : ℝ` and every
nonzero `x : E`, `t ↦ t ^ (s / 2 - 1) * Real.exp (-t) * TauCeti.heatKernel t x` is integrable on
`Set.Ioi 0`. -/
theorem integrableOn_besselSubordinate (s : ℝ) {x : E} (hx : x ≠ 0) :
    IntegrableOn (fun t : ℝ ↦ t ^ (s / 2 - 1) * Real.exp (-t) * TauCeti.heatKernel t x)
      (Ioi 0) volume := by
  set d : ℝ := (Module.finrank ℝ E : ℝ)
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hbase := integrableOn_rpow_mul_exp_neg_mul_exp_neg_div (s / 2 - 1 - d / 2)
    zero_lt_one (by positivity : 0 < ‖x‖ ^ 2 / 4)
  refine IntegrableOn.congr_fun (hbase.const_mul ((4 * π) ^ (-d / 2)))
    (fun t ht ↦ ?_) measurableSet_Ioi
  have ht_pos : 0 < t := ht
  rw [heatKernel_eq_mul_rpow_exp ht_pos x]
  have hpow : t ^ (s / 2 - 1) * t ^ (-d / 2) = t ^ (s / 2 - 1 - d / 2) := by
    rw [← Real.rpow_add ht_pos]
    congr 1
    ring
  have hexp : -‖x‖ ^ 2 / (4 * t) = -(‖x‖ ^ 2 / 4) / t := by ring
  rw [hexp]
  calc (4 * π) ^ (-d / 2) * (t ^ (s / 2 - 1 - d / 2) * Real.exp (-1 * t) *
          Real.exp (-(‖x‖ ^ 2 / 4) / t))
      = (4 * π) ^ (-d / 2) * (t ^ (s / 2 - 1) * t ^ (-d / 2) * Real.exp (-t) *
          Real.exp (-(‖x‖ ^ 2 / 4) / t)) := by rw [hpow, neg_one_mul]
    _ = t ^ (s / 2 - 1) * Real.exp (-t) *
          ((4 * π) ^ (-d / 2) * t ^ (-d / 2) * Real.exp (-(‖x‖ ^ 2 / 4) / t)) := by ring

/-- **Pointwise strict positivity off the origin:** for `0 < s` and every `x ≠ 0`,
`0 < besselKernel s x`. -/
theorem besselKernel_pos {s : ℝ} (hs : 0 < s) {x : E} (hx : x ≠ 0) :
    0 < besselKernel s x := by
  rw [besselKernel_def]
  have hγ : 0 < (Real.Gamma (s / 2))⁻¹ :=
    inv_pos.mpr (Real.Gamma_pos_of_pos (half_pos hs))
  refine mul_pos hγ (setIntegral_Ioi_pos_of_pos (integrableOn_besselSubordinate s hx) ?_)
  intro t ht
  have ht_pos : 0 < t := ht
  have hK := TauCeti.heatKernel_pos ht_pos x
  positivity

/-- **Strict positivity on positive-measure sets:** on a nontrivial finite-dimensional real inner
product space `E`, for `0 < s` and any set `A` with `0 < volume A`,
`0 < ∫ x in A, besselKernel s x`. -/
theorem setIntegral_besselKernel_pos [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [Nontrivial E] {s : ℝ} (hs : 0 < s) {A : Set E} (hA : 0 < volume A) :
    0 < ∫ x in A, besselKernel s x := by
  refine (setIntegral_pos_iff_support_of_nonneg_ae
    (.of_forall fun x ↦ besselKernel_nonneg hs x)
    (integrable_besselKernel hs).integrableOn).2 ?_
  have hdiff : volume (A \ {0}) = volume A := measure_sdiff_null (measure_singleton 0)
  have hsub : A \ {0} ⊆ Function.support (besselKernel s) ∩ A := fun x ⟨hxA, hx0⟩ ↦
    ⟨(besselKernel_pos hs hx0).ne', hxA⟩
  exact hA.trans_le (hdiff.symm.trans_le (measure_mono hsub))

/-- **Global Riesz upper bound for `0 < s < dim E`:** there exists `C > 0` such that
`besselKernel s x ≤ C * ‖x‖ ^ (s - dim E)` for all `x ≠ 0`. -/
theorem exists_besselKernel_le_riesz {s : ℝ} (hs : 0 < s)
    (hsd : s < (Module.finrank ℝ E : ℝ)) :
    ∃ C > 0, ∀ x : E, x ≠ 0 → besselKernel s x ≤ C * ‖x‖ ^ (s - (Module.finrank ℝ E : ℝ)) := by
  set d : ℝ := (Module.finrank ℝ E : ℝ)
  set α : ℝ := (s - d) / 2 - 1
  have hα : α < -1 := by simp only [α]; linarith
  have hIu_int : IntegrableOn (fun u : ℝ ↦ u ^ α * Real.exp (-1 / u)) (Ioi 0) volume :=
    integrableOn_rpow_mul_exp_neg_div hα one_pos
  have hIu_pos : 0 < ∫ u in Ioi (0 : ℝ), u ^ α * Real.exp (-1 / u) :=
    setIntegral_Ioi_pos_of_pos hIu_int fun u (hu : 0 < u) ↦ by positivity
  set C : ℝ := (Real.Gamma (s / 2))⁻¹ * (4 * π) ^ (-d / 2) * 4 ^ ((d - s) / 2) *
    ∫ u in Ioi (0 : ℝ), u ^ α * Real.exp (-1 / u)
  have hγ : 0 < (Real.Gamma (s / 2))⁻¹ := inv_pos.mpr (Real.Gamma_pos_of_pos (half_pos hs))
  refine ⟨C, by positivity, fun x hx ↦ ?_⟩
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  set a : ℝ := ‖x‖ ^ 2 / 4
  have ha_pos : 0 < a := by positivity
  have hint_sub := integrableOn_besselSubordinate s hx
  have hpt_eq : ∀ t ∈ Ioi (0 : ℝ),
      t ^ (s / 2 - 1) * TauCeti.heatKernel t x =
        (4 * π) ^ (-d / 2) * (t ^ α * Real.exp (-a / t)) := by
    intro t ht
    have ht_pos : 0 < t := ht
    rw [heatKernel_eq_mul_rpow_exp ht_pos x]
    have hpow : t ^ (s / 2 - 1) * t ^ (-d / 2) = t ^ α := by
      rw [← Real.rpow_add ht_pos]; congr 1; simp only [α]; ring
    have hexp : -‖x‖ ^ 2 / (4 * t) = -a / t := by simp only [a]; ring
    rw [← hpow, hexp]
    ring
  have hint_maj : IntegrableOn (fun t : ℝ ↦ t ^ (s / 2 - 1) * TauCeti.heatKernel t x)
      (Ioi 0) volume :=
    IntegrableOn.congr_fun
      ((integrableOn_rpow_mul_exp_neg_div hα ha_pos).const_mul ((4 * π) ^ (-d / 2)))
      (fun t ht ↦ (hpt_eq t ht).symm) measurableSet_Ioi
  have hle_int :
      ∫ t in Ioi (0 : ℝ), t ^ (s / 2 - 1) * Real.exp (-t) * TauCeti.heatKernel t x ≤
        ∫ t in Ioi (0 : ℝ), t ^ (s / 2 - 1) * TauCeti.heatKernel t x := by
    refine setIntegral_mono_on hint_sub hint_maj measurableSet_Ioi fun t ht ↦ ?_
    have ht_pos : 0 < t := ht
    have hK := (TauCeti.heatKernel_pos ht_pos x).le
    have hexp : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    calc t ^ (s / 2 - 1) * Real.exp (-t) * TauCeti.heatKernel t x
        ≤ t ^ (s / 2 - 1) * 1 * TauCeti.heatKernel t x := by gcongr
      _ = t ^ (s / 2 - 1) * TauCeti.heatKernel t x := by rw [mul_one]
  have heq_t :
      (∫ t in Ioi (0 : ℝ), t ^ (s / 2 - 1) * TauCeti.heatKernel t x) =
        (4 * π) ^ (-d / 2) * ∫ t in Ioi (0 : ℝ), t ^ α * Real.exp (-a / t) := by
    rw [← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioi hpt_eq
  have hsub_u :
      (∫ t in Ioi (0 : ℝ), t ^ α * Real.exp (-a / t)) =
        a ^ ((s - d) / 2) * ∫ u in Ioi (0 : ℝ), u ^ α * Real.exp (-1 / u) := by
    have hcomp := MeasureTheory.integral_comp_mul_left_Ioi
      (fun t : ℝ ↦ t ^ α * Real.exp (-a / t)) 0 ha_pos
    rw [mul_zero, smul_eq_mul] at hcomp
    have harg : (∫ u in Ioi (0 : ℝ), (a * u) ^ α * Real.exp (-a / (a * u))) =
        a ^ α * ∫ u in Ioi (0 : ℝ), u ^ α * Real.exp (-1 / u) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ ?_
      have hu_pos : 0 < u := hu
      rw [Real.mul_rpow ha_pos.le hu_pos.le,
        show -a / (a * u) = -1 / u by field_simp]
      ring
    rw [harg] at hcomp
    have hsolve : ∫ t in Ioi (0 : ℝ), t ^ α * Real.exp (-a / t) =
        a * (a ^ α * ∫ u in Ioi (0 : ℝ), u ^ α * Real.exp (-1 / u)) := by
      calc ∫ t in Ioi (0 : ℝ), t ^ α * Real.exp (-a / t)
          = a * (a⁻¹ * ∫ t in Ioi (0 : ℝ), t ^ α * Real.exp (-a / t)) := by
            rw [← mul_assoc, mul_inv_cancel₀ ha_pos.ne', one_mul]
        _ = a * (a ^ α * ∫ u in Ioi (0 : ℝ), u ^ α * Real.exp (-1 / u)) := by rw [← hcomp]
    rw [hsolve, ← mul_assoc, ← Real.rpow_one_add' ha_pos.le (by simp only [α]; linarith)]
    congr 2; simp only [α]; ring
  have ha_pow : a ^ ((s - d) / 2) = 4 ^ ((d - s) / 2) * ‖x‖ ^ (s - d) := by
    simp only [a]
    rw [Real.div_rpow (by positivity) (by positivity),
      ← Real.rpow_natCast ‖x‖ 2, ← Real.rpow_mul (norm_nonneg x),
      show ((2 : ℕ) : ℝ) * ((s - d) / 2) = s - d by norm_num; ring,
      div_eq_mul_inv, ← Real.rpow_neg (by positivity),
      show -((s - d) / 2) = (d - s) / 2 by ring, mul_comm]
  rw [besselKernel_def]
  calc (Real.Gamma (s / 2))⁻¹ *
        ∫ t in Ioi (0 : ℝ), t ^ (s / 2 - 1) * Real.exp (-t) * TauCeti.heatKernel t x
      ≤ (Real.Gamma (s / 2))⁻¹ *
          ∫ t in Ioi (0 : ℝ), t ^ (s / 2 - 1) * TauCeti.heatKernel t x := by gcongr
    _ = (Real.Gamma (s / 2))⁻¹ *
          ((4 * π) ^ (-d / 2) * (a ^ ((s - d) / 2) *
            ∫ u in Ioi (0 : ℝ), u ^ α * Real.exp (-1 / u))) := by rw [heq_t, hsub_u]
    _ = C * ‖x‖ ^ (s - d) := by rw [ha_pow]; simp only [C]; ring

/-- **Almost-everywhere Riesz upper bound for `0 < s < dim E`:** there exists `C > 0` such that
`besselKernel s x ≤ C * ‖x‖ ^ (s - dim E)` for `volume`-almost every `x : E`. -/
theorem exists_ae_besselKernel_le_riesz [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {s : ℝ} (hs : 0 < s) (hsd : s < (Module.finrank ℝ E : ℝ)) :
    ∃ C > 0, ∀ᵐ x ∂(volume : Measure E),
      besselKernel s x ≤ C * ‖x‖ ^ (s - (Module.finrank ℝ E : ℝ)) := by
  have hd : 0 < Module.finrank ℝ E := Nat.cast_pos.mp (hs.trans hsd)
  have : Nontrivial E := Module.nontrivial_of_finrank_pos hd
  obtain ⟨C, hC, hle⟩ := exists_besselKernel_le_riesz (E := E) hs hsd
  refine ⟨C, hC, ?_⟩
  filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (μ := (volume : Measure E)) 0)]
    with x hx
  exact hle x hx

/-- **Exponential tail bound on `‖x‖ ≥ 1`:** for every `s > 0`, there exists `C > 0` such that
`besselKernel s x ≤ C * Real.exp (-‖x‖ / 2)` whenever `1 ≤ ‖x‖`. -/
theorem exists_besselKernel_le_exp {s : ℝ} (hs : 0 < s) :
    ∃ C > 0, ∀ x : E, 1 ≤ ‖x‖ → besselKernel s x ≤ C * Real.exp (-‖x‖ / 2) := by
  set d : ℝ := (Module.finrank ℝ E : ℝ)
  set p : ℝ := s / 2 - 1 - d / 2
  have hmaj_int : IntegrableOn
      (fun t : ℝ ↦ t ^ p * Real.exp (-(1 / 2 : ℝ) * t) * Real.exp (-(1 / 8 : ℝ) / t))
      (Ioi 0) volume :=
    integrableOn_rpow_mul_exp_neg_mul_exp_neg_div p (by norm_num) (by norm_num)
  have hmaj_pos : 0 < ∫ t in Ioi (0 : ℝ),
      t ^ p * Real.exp (-(1 / 2 : ℝ) * t) * Real.exp (-(1 / 8 : ℝ) / t) :=
    setIntegral_Ioi_pos_of_pos hmaj_int fun t (ht : 0 < t) ↦ by positivity
  set C : ℝ := (Real.Gamma (s / 2))⁻¹ * (4 * π) ^ (-d / 2) *
    ∫ t in Ioi (0 : ℝ), t ^ p * Real.exp (-(1 / 2 : ℝ) * t) * Real.exp (-(1 / 8 : ℝ) / t)
  have hγ : 0 < (Real.Gamma (s / 2))⁻¹ := inv_pos.mpr (Real.Gamma_pos_of_pos (half_pos hs))
  refine ⟨C, by positivity, fun x hx ↦ ?_⟩
  have hx_ne : x ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans_le hx)
  have hsplit_exp : ∀ t : ℝ, 0 < t →
      Real.exp (-t) * Real.exp (-‖x‖ ^ 2 / (4 * t)) ≤
        Real.exp (-‖x‖ / 2) * (Real.exp (-(1 / 2 : ℝ) * t) * Real.exp (-(1 / 8 : ℝ) / t)) := by
    intro t ht
    have hsq : 0 ≤ (2 * t - ‖x‖) ^ 2 := sq_nonneg _
    have ham : ‖x‖ / 2 ≤ t / 2 + ‖x‖ ^ 2 / (8 * t) := by
      have hdiff : t / 2 + ‖x‖ ^ 2 / (8 * t) - ‖x‖ / 2 = (2 * t - ‖x‖) ^ 2 / (8 * t) := by
        field_simp; ring
      linarith [div_nonneg hsq (by positivity : 0 ≤ 8 * t)]
    have hx2 : 1 ≤ ‖x‖ ^ 2 := by nlinarith
    have htail : 1 / (8 * t) ≤ ‖x‖ ^ 2 / (8 * t) :=
      div_le_div_of_nonneg_right hx2 (by positivity)
    have hquad : ‖x‖ / 2 + t / 2 + 1 / (8 * t) ≤ t + ‖x‖ ^ 2 / (4 * t) := by
      have h2 : ‖x‖ ^ 2 / (4 * t) = ‖x‖ ^ 2 / (8 * t) + ‖x‖ ^ 2 / (8 * t) := by ring
      linarith
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have hL : -‖x‖ / 2 + (-(1 / 2 : ℝ) * t + -(1 / 8 : ℝ) / t) =
        -(‖x‖ / 2 + t / 2 + 1 / (8 * t)) := by ring
    have hR : -t + -‖x‖ ^ 2 / (4 * t) = -(t + ‖x‖ ^ 2 / (4 * t)) := by ring
    rw [hL, hR]
    linarith
  have hpt : ∀ t ∈ Ioi (0 : ℝ),
      t ^ (s / 2 - 1) * Real.exp (-t) * TauCeti.heatKernel t x ≤
        ((4 * π) ^ (-d / 2) * Real.exp (-‖x‖ / 2)) *
          (t ^ p * Real.exp (-(1 / 2 : ℝ) * t) * Real.exp (-(1 / 8 : ℝ) / t)) := by
    intro t ht
    have ht_pos : 0 < t := ht
    rw [heatKernel_eq_mul_rpow_exp ht_pos x]
    have hpow : t ^ (s / 2 - 1) * t ^ (-d / 2) = t ^ p := by
      rw [← Real.rpow_add ht_pos]; congr 1; simp only [p]; ring
    have heq_lhs : t ^ (s / 2 - 1) * Real.exp (-t) *
        ((4 * π) ^ (-d / 2) * t ^ (-d / 2) * Real.exp (-‖x‖ ^ 2 / (4 * t))) =
        (4 * π) ^ (-d / 2) * t ^ p * (Real.exp (-t) * Real.exp (-‖x‖ ^ 2 / (4 * t))) := by
      rw [← hpow]; ring
    rw [heq_lhs]
    calc (4 * π) ^ (-d / 2) * t ^ p * (Real.exp (-t) * Real.exp (-‖x‖ ^ 2 / (4 * t)))
        ≤ (4 * π) ^ (-d / 2) * t ^ p *
            (Real.exp (-‖x‖ / 2) *
              (Real.exp (-(1 / 2 : ℝ) * t) * Real.exp (-(1 / 8 : ℝ) / t))) :=
          mul_le_mul_of_nonneg_left (hsplit_exp t ht_pos) (by positivity)
      _ = ((4 * π) ^ (-d / 2) * Real.exp (-‖x‖ / 2)) *
            (t ^ p * Real.exp (-(1 / 2 : ℝ) * t) * Real.exp (-(1 / 8 : ℝ) / t)) := by ring
  rw [besselKernel_def]
  have hint_le :
      ∫ t in Ioi (0 : ℝ), t ^ (s / 2 - 1) * Real.exp (-t) * TauCeti.heatKernel t x ≤
        ((4 * π) ^ (-d / 2) * Real.exp (-‖x‖ / 2)) *
          ∫ t in Ioi (0 : ℝ),
            t ^ p * Real.exp (-(1 / 2 : ℝ) * t) * Real.exp (-(1 / 8 : ℝ) / t) := by
    rw [← integral_const_mul]
    exact setIntegral_mono_on (integrableOn_besselSubordinate s hx_ne) (hmaj_int.const_mul _)
      measurableSet_Ioi hpt
  calc (Real.Gamma (s / 2))⁻¹ *
        ∫ t in Ioi (0 : ℝ), t ^ (s / 2 - 1) * Real.exp (-t) * TauCeti.heatKernel t x
      ≤ (Real.Gamma (s / 2))⁻¹ * (((4 * π) ^ (-d / 2) * Real.exp (-‖x‖ / 2)) *
          ∫ t in Ioi (0 : ℝ),
            t ^ p * Real.exp (-(1 / 2 : ℝ) * t) * Real.exp (-(1 / 8 : ℝ) / t)) := by gcongr
    _ = C * Real.exp (-‖x‖ / 2) := by simp only [C]; ring

/-- **Local Riesz lower bound for `0 < s < dim E`:** there exists `c > 0` such that
`c * ‖x‖ ^ (s - dim E) ≤ besselKernel s x` whenever `x ≠ 0` and `‖x‖ ≤ 1`. -/
theorem exists_besselKernel_ge_riesz {s : ℝ} (hs : 0 < s)
    (hsd : s < (Module.finrank ℝ E : ℝ)) :
    ∃ c > 0, ∀ x : E, x ≠ 0 → ‖x‖ ≤ 1 →
      c * ‖x‖ ^ (s - (Module.finrank ℝ E : ℝ)) ≤ besselKernel s x := by
  set d : ℝ := (Module.finrank ℝ E : ℝ)
  set α : ℝ := (s - d) / 2 - 1
  have hα_nonpos : α ≤ 0 := by simp only [α]; linarith
  set c : ℝ := (Real.Gamma (s / 2))⁻¹ * (4 * π) ^ (-d / 2) * (2 : ℝ) ^ α *
    Real.exp (-2) * Real.exp (-(1 / 4 : ℝ))
  have hγ : 0 < (Real.Gamma (s / 2))⁻¹ := inv_pos.mpr (Real.Gamma_pos_of_pos (half_pos hs))
  refine ⟨c, by positivity, fun x hx hx1 ↦ ?_⟩
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hx2_pos : 0 < ‖x‖ ^ 2 := sq_pos_of_pos hx_pos
  have hx2_le_one : ‖x‖ ^ 2 ≤ 1 := by nlinarith
  set S : Set ℝ := Icc (‖x‖ ^ 2) (2 * ‖x‖ ^ 2)
  have hS_sub : S ⊆ Ioi 0 := fun t ht ↦ lt_of_lt_of_le hx2_pos ht.1
  have hint_sub := integrableOn_besselSubordinate s hx
  have hmono_set :
      ∫ t in S, t ^ (s / 2 - 1) * Real.exp (-t) * TauCeti.heatKernel t x ≤
        ∫ t in Ioi (0 : ℝ),
          t ^ (s / 2 - 1) * Real.exp (-t) * TauCeti.heatKernel t x :=
    setIntegral_mono_set hint_sub
      ((ae_restrict_mem measurableSet_Ioi).mono fun t (ht : 0 < t) ↦ by
        have hK := (TauCeti.heatKernel_pos ht x).le; positivity)
      hS_sub.eventuallySubset
  set M : ℝ := (4 * π) ^ (-d / 2) * (2 : ℝ) ^ α * (‖x‖ ^ 2) ^ α *
    Real.exp (-2) * Real.exp (-(1 / 4 : ℝ))
  have hpt : ∀ t ∈ S, M ≤ t ^ (s / 2 - 1) * Real.exp (-t) * TauCeti.heatKernel t x := by
    intro t ht
    have ht_pos : 0 < t := hS_sub ht
    have ht_pow : (2 * ‖x‖ ^ 2) ^ α ≤ t ^ α :=
      Real.rpow_le_rpow_of_nonpos ht_pos ht.2 hα_nonpos
    have hexp_t : Real.exp (-2) ≤ Real.exp (-t) :=
      Real.exp_le_exp.mpr (by linarith [ht.2])
    have hexp_x : Real.exp (-(1 / 4 : ℝ)) ≤ Real.exp (-‖x‖ ^ 2 / (4 * t)) := by
      refine Real.exp_le_exp.mpr ?_
      rw [neg_div, neg_le_neg_iff, div_le_iff₀ (by positivity)]
      linarith [ht.1]
    rw [Real.mul_rpow zero_le_two hx2_pos.le] at ht_pow
    rw [heatKernel_eq_mul_rpow_exp ht_pos x]
    have hpow : t ^ (s / 2 - 1) * t ^ (-d / 2) = t ^ α := by
      rw [← Real.rpow_add ht_pos]; congr 1; simp only [α]; ring
    have heq_rhs : t ^ (s / 2 - 1) * Real.exp (-t) *
        ((4 * π) ^ (-d / 2) * t ^ (-d / 2) * Real.exp (-‖x‖ ^ 2 / (4 * t))) =
        (4 * π) ^ (-d / 2) * t ^ α * Real.exp (-t) * Real.exp (-‖x‖ ^ 2 / (4 * t)) := by
      rw [← hpow]; ring
    rw [heq_rhs]
    calc M = (4 * π) ^ (-d / 2) * ((2 : ℝ) ^ α * (‖x‖ ^ 2) ^ α) *
            Real.exp (-2) * Real.exp (-(1 / 4 : ℝ)) := by simp only [M]; ring
      _ ≤ (4 * π) ^ (-d / 2) * t ^ α * Real.exp (-t) * Real.exp (-‖x‖ ^ 2 / (4 * t)) := by
          gcongr
  have hint_const : IntegrableOn (fun _ : ℝ ↦ M) S volume :=
    integrableOn_const (hs := measure_Icc_lt_top.ne)
  have hle_S : volume.real S * M ≤
      ∫ t in S, t ^ (s / 2 - 1) * Real.exp (-t) * TauCeti.heatKernel t x := by
    have hconst_int : ∫ _ in S, M = volume.real S * M := by rw [setIntegral_const, smul_eq_mul]
    rw [← hconst_int]
    exact setIntegral_mono_on hint_const (hint_sub.mono_set hS_sub) measurableSet_Icc hpt
  have hvol_S : volume.real S = ‖x‖ ^ 2 := by
    simp only [S, Real.volume_real_Icc]
    rw [max_eq_left (by linarith)]
    ring
  have hpow_x : (‖x‖ ^ 2) ^ α * ‖x‖ ^ 2 = ‖x‖ ^ (s - d) := by
    calc (‖x‖ ^ 2) ^ α * ‖x‖ ^ 2
        = (‖x‖ ^ (2 : ℝ)) ^ α * ‖x‖ ^ (2 : ℝ) := by norm_cast
      _ = ‖x‖ ^ (2 * α + 2) := by
          rw [← Real.rpow_mul hx_pos.le, ← Real.rpow_add hx_pos]
      _ = ‖x‖ ^ (s - d) := by congr 1; simp only [α]; ring
  rw [besselKernel_def]
  calc c * ‖x‖ ^ (s - d)
      = (Real.Gamma (s / 2))⁻¹ * (volume.real S * M) := by
          rw [hvol_S]
          simp only [c, M]
          rw [← hpow_x]
          ring
    _ ≤ (Real.Gamma (s / 2))⁻¹ *
          ∫ t in S, t ^ (s / 2 - 1) * Real.exp (-t) * TauCeti.heatKernel t x := by gcongr
    _ ≤ (Real.Gamma (s / 2))⁻¹ *
          ∫ t in Ioi (0 : ℝ), t ^ (s / 2 - 1) * Real.exp (-t) * TauCeti.heatKernel t x := by
          gcongr

end BesselKernelBounds

section BesselKernelLorentz

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **`L^r` membership below the critical exponent `d / (d - s)`:** for `0 < s < dim E` and
`1 ≤ r < ∞` with `r.toReal < dim E / (dim E - s)`, `besselKernel s ∈ L^r(E)`. -/
theorem memLp_besselKernel_of_lt {s : ℝ} (hs : 0 < s) (hsd : s < (Module.finrank ℝ E : ℝ))
    {r : ℝ≥0∞} (hr1 : 1 ≤ r) (hr_top : r ≠ ⊤)
    (hr_lt : r.toReal < (Module.finrank ℝ E : ℝ) / ((Module.finrank ℝ E : ℝ) - s)) :
    MemLp (besselKernel s : E → ℝ) r volume := by
  set d : ℝ := (Module.finrank ℝ E : ℝ)
  have hr0 : r ≠ 0 := (zero_lt_one.trans_le hr1).ne'
  have hds_pos : 0 < d - s := sub_pos.mpr hsd
  have hdim : (d - s) * r.toReal < d := by
    rw [mul_comm]
    exact (lt_div_iff₀ hds_pos).mp hr_lt
  have htau : MemLp (TauCeti.besselKernel s : E → ℝ) r volume :=
    TauCeti.memLp_besselKernel hs hsd hr1 hr_top hdim
  have h2π : (0 : ℝ) < 2 * π := by positivity
  have heq : (besselKernel s : E → ℝ) =
      ((2 * π) ^ (-d) : ℝ) • fun x : E ↦ TauCeti.besselKernel s ((2 * π)⁻¹ • x) := by
    ext x
    rw [besselKernel_eq_smul_tauCeti s x, Pi.smul_apply, smul_eq_mul]
  rw [memLp_iff_eLpNorm_of_ne_zero hr0, heq, eLpNorm_const_smul,
    Measure.eLpNorm_comp_inv_smul volume (TauCeti.besselKernel s : E → ℝ) h2π.ne' r]
  exact ENNReal.mul_lt_top eNorm_lt_top
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top htau.eLpNorm_lt_top)

/-- **Weak-`L^{d/(d-s)}` membership:** for `0 < s < dim E`, `besselKernel s` belongs to the
Lorentz space `L^{d / (d - s), ∞}(E)`. -/
theorem memLorentz_besselKernel_weak {s : ℝ} (hs : 0 < s) (hsd : s < (Module.finrank ℝ E : ℝ)) :
    MemLorentz (besselKernel s : E → ℝ)
      (ENNReal.ofReal ((Module.finrank ℝ E : ℝ) / ((Module.finrank ℝ E : ℝ) - s))) ∞ volume := by
  set d : ℝ := (Module.finrank ℝ E : ℝ)
  have hd_pos : 0 < d := hs.trans hsd
  have hds_pos : 0 < d - s := sub_pos.mpr hsd
  set p : ℝ≥0∞ := ENNReal.ofReal (d / (d - s))
  have hp_pos_real : 0 < d / (d - s) := div_pos hd_pos hds_pos
  have hp0 : p ≠ 0 := (ENNReal.ofReal_pos.mpr hp_pos_real).ne'
  have hp_top : p ≠ ⊤ := ENNReal.ofReal_ne_top
  have hpinv : (p⁻¹).toReal = (d - s) / d := by
    rw [ENNReal.toReal_inv, ENNReal.toReal_ofReal hp_pos_real.le, inv_div]
  have hdsd_nonneg : 0 ≤ (d - s) / d := by positivity
  obtain ⟨C, hC, hriesz⟩ := exists_besselKernel_le_riesz (E := E) hs hsd
  rw [memLorentz_iff]
  refine ⟨(integrable_besselKernel hs).aestronglyMeasurable, ?_⟩
  rw [eLorentzNorm_top_right_eq_iSup_meas_lt _ hp0 hp_top volume]
  set V : ℝ≥0∞ := volume (ball (0 : E) 1)
  have hV_lt : V < ⊤ := measure_ball_lt_top
  have hbound :
      (⨆ t ∈ Ioi (0 : ℝ),
        ENNReal.ofReal t * volume {x : E | ENNReal.ofReal t < ‖besselKernel s x‖ₑ} ^ (p⁻¹).toReal)
        ≤ ENNReal.ofReal C * V ^ ((d - s) / d) := by
    refine iSup₂_le fun t (ht : 0 < t) ↦ ?_
    set R : ℝ := (C / t) ^ (1 / (d - s))
    have hR_pos : 0 < R := Real.rpow_pos_of_pos (div_pos hC ht) _
    have hsub : {x : E | ENNReal.ofReal t < ‖besselKernel s x‖ₑ} ⊆ closedBall (0 : E) R := by
      intro x hx
      rw [mem_ofPred_eq, Real.eNorm_eq_ofReal (besselKernel_nonneg hs x),
        ENNReal.ofReal_lt_ofReal_iff'] at hx
      have hx' : t < besselKernel s x := hx.1
      rw [mem_closedBall_zero_iff]
      rcases eq_or_ne x 0 with rfl | hx0
      · simpa using hR_pos.le
      have hx_norm_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
      have h1 : t < C * ‖x‖ ^ (s - d) := hx'.trans_le (hriesz x hx0)
      have h2 : ‖x‖ ^ (d - s) < C / t := by
        have hinv : ‖x‖ ^ (-(d - s)) = (‖x‖ ^ (d - s))⁻¹ := Real.rpow_neg hx_norm_pos.le _
        rw [show s - d = -(d - s) by ring, hinv] at h1
        have h1' : t / C < (‖x‖ ^ (d - s))⁻¹ := by
          rw [div_lt_iff₀ hC]
          linarith
        have hpos_pow : 0 < ‖x‖ ^ (d - s) := Real.rpow_pos_of_pos hx_norm_pos _
        rwa [lt_inv_comm₀ (div_pos ht hC) hpos_pow, inv_div] at h1'
      have h3 : ‖x‖ < R := by
        simpa [R, ← Real.rpow_mul hx_norm_pos.le, one_div, hds_pos.ne'] using
          Real.rpow_lt_rpow (Real.rpow_nonneg hx_norm_pos.le _) h2 (one_div_pos.mpr hds_pos)
      exact h3.le
    have hmeas_le : volume {x : E | ENNReal.ofReal t < ‖besselKernel s x‖ₑ} ≤
        ENNReal.ofReal ((C / t) ^ (d / (d - s))) * V := by
      refine (measure_mono hsub).trans (le_of_eq ?_)
      rw [Measure.addHaar_closedBall volume (0 : E) hR_pos.le]
      have hpow_eq : 1 / (d - s) * (Module.finrank ℝ E : ℝ) = d / (d - s) := by
        change 1 / (d - s) * d = d / (d - s)
        ring
      simp only [R, ← Real.rpow_natCast, ← Real.rpow_mul (div_pos hC ht).le, hpow_eq]
      rfl
    have hrpow_le :
        volume {x : E | ENNReal.ofReal t < ‖besselKernel s x‖ₑ} ^ (p⁻¹).toReal ≤
          ENNReal.ofReal (C / t) * V ^ ((d - s) / d) := by
      calc volume {x : E | ENNReal.ofReal t < ‖besselKernel s x‖ₑ} ^ (p⁻¹).toReal
          ≤ (ENNReal.ofReal ((C / t) ^ (d / (d - s))) * V) ^ ((d - s) / d) := by
            rw [hpinv]
            exact ENNReal.rpow_le_rpow hmeas_le hdsd_nonneg
        _ = ENNReal.ofReal ((C / t) ^ (d / (d - s))) ^ ((d - s) / d) * V ^ ((d - s) / d) :=
            ENNReal.mul_rpow_of_nonneg _ _ hdsd_nonneg
        _ = ENNReal.ofReal (C / t) * V ^ ((d - s) / d) := by
            rw [ENNReal.ofReal_rpow_of_pos (by positivity : 0 < (C / t) ^ (d / (d - s))),
              ← Real.rpow_mul (div_pos hC ht).le,
              show d / (d - s) * ((d - s) / d) = 1 by field_simp, Real.rpow_one]
    calc ENNReal.ofReal t * volume {x : E | ENNReal.ofReal t < ‖besselKernel s x‖ₑ} ^ (p⁻¹).toReal
        ≤ ENNReal.ofReal t * (ENNReal.ofReal (C / t) * V ^ ((d - s) / d)) := by gcongr
      _ = (ENNReal.ofReal t * ENNReal.ofReal (C / t)) * V ^ ((d - s) / d) := by ring
      _ = ENNReal.ofReal C * V ^ ((d - s) / d) := by
          rw [← ENNReal.ofReal_mul ht.le, mul_div_cancel₀ C ht.ne']
  exact hbound.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    (ENNReal.rpow_lt_top_of_nonneg hdsd_nonneg hV_lt.ne))

/-- **Sharpness of the critical exponent `d / (d - s)`:** for `0 < s < dim E` and `0 < r < ∞`
with `dim E / (dim E - s) ≤ r.toReal`, `besselKernel s ∉ L^r(E)`. -/
theorem not_memLp_besselKernel_of_le {s : ℝ} (hs : 0 < s) (hsd : s < (Module.finrank ℝ E : ℝ))
    {r : ℝ≥0∞} (hr0 : r ≠ 0) (hr_top : r ≠ ⊤)
    (hr_ge : (Module.finrank ℝ E : ℝ) / ((Module.finrank ℝ E : ℝ) - s) ≤ r.toReal) :
    ¬ MemLp (besselKernel s : E → ℝ) r volume := by
  intro hmem
  set d : ℝ := (Module.finrank ℝ E : ℝ)
  have hd : 0 < Module.finrank ℝ E := Nat.cast_pos.mp (hs.trans hsd)
  have : Nontrivial E := Module.nontrivial_of_finrank_pos hd
  have hr_pos : 0 < r.toReal := ENNReal.toReal_pos hr0 hr_top
  have hds_pos : 0 < d - s := sub_pos.mpr hsd
  have hexp_le : (s - d) * r.toReal ≤ -d := by
    have hmul := (div_le_iff₀ hds_pos).mp hr_ge
    linarith
  obtain ⟨c, hc, hc_le⟩ := exists_besselKernel_ge_riesz (E := E) hs hsd
  have hint_rpow : IntegrableOn (fun x : E ↦ ‖besselKernel s x‖ ^ r.toReal) (ball 0 1) volume :=
    (hmem.integrable_norm_rpow hr0 hr_top).integrableOn
  have hint_pow : IntegrableOn (fun x : E ↦ ‖x‖ ^ (-d)) (ball 0 1) volume := by
    refine (hint_rpow.const_mul (c ^ (-r.toReal))).mono'
      (by fun_prop : Measurable fun x : E ↦ ‖x‖ ^ (-d)).aestronglyMeasurable ?_
    have hzero : volume ({0} : Set E) = 0 := measure_singleton 0
    filter_upwards [ae_restrict_mem measurableSet_ball,
      ae_restrict_of_ae (compl_mem_ae_iff.mpr hzero)] with x hxball hx0
    have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    have hx1 : ‖x‖ ≤ 1 := (mem_ball_zero_iff.mp hxball).le
    have hlow : c * ‖x‖ ^ (s - d) ≤ besselKernel s x := hc_le x hx0 hx1
    have h1 : c ^ r.toReal * ‖x‖ ^ ((s - d) * r.toReal) ≤ ‖besselKernel s x‖ ^ r.toReal := by
      calc c ^ r.toReal * ‖x‖ ^ ((s - d) * r.toReal)
          = (c * ‖x‖ ^ (s - d)) ^ r.toReal := by
            rw [Real.mul_rpow hc.le (by positivity), Real.rpow_mul hx_pos.le]
        _ ≤ besselKernel s x ^ r.toReal := Real.rpow_le_rpow (by positivity) hlow hr_pos.le
        _ = ‖besselKernel s x‖ ^ r.toReal := by
            rw [Real.norm_of_nonneg (besselKernel_nonneg hs x)]
    have h2 : ‖x‖ ^ (-d) ≤ ‖x‖ ^ ((s - d) * r.toReal) :=
      Real.rpow_le_rpow_of_exponent_ge hx_pos hx1 hexp_le
    rw [Real.norm_of_nonneg (by positivity)]
    calc ‖x‖ ^ (-d)
        ≤ ‖x‖ ^ ((s - d) * r.toReal) := h2
      _ = c ^ (-r.toReal) * (c ^ r.toReal * ‖x‖ ^ ((s - d) * r.toReal)) := by
          rw [← mul_assoc, ← Real.rpow_add hc, neg_add_cancel, Real.rpow_zero, one_mul]
      _ ≤ c ^ (-r.toReal) * ‖besselKernel s x‖ ^ r.toReal := by gcongr
  have hlt := (TauCeti.integrableOn_norm_rpow_ball_iff (E := E) (mu := volume) one_pos).mp hint_pow
  exact lt_irrefl (-d) hlt

end BesselKernelLorentz

section BesselKernelWitnesses

/-- **Non-vacuity witness in dimension `2` (`s = 1`):** `besselKernel 1` belongs to the weak
Lorentz space `L^{2, ∞}(ℝ²)`. -/
theorem memLorentz_besselKernel_one_euclidean2 :
    MemLorentz (besselKernel 1 : EuclideanSpace ℝ (Fin 2) → ℝ) 2 ∞ volume := by
  have hdim : (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) : ℝ) = 2 := by
    rw [finrank_euclideanSpace_fin]; norm_num
  have h := memLorentz_besselKernel_weak (E := EuclideanSpace ℝ (Fin 2)) one_pos (by linarith)
  simpa [hdim, show ENNReal.ofReal ((2 : ℝ) / (2 - 1)) = 2 by norm_num] using h

/-- **Non-vacuity witness in dimension `2` (`s = 1`):** `besselKernel 1` belongs to
`L^{3/2}(ℝ²)`. -/
theorem memLp_besselKernel_one_euclidean2_three_halves :
    MemLp (besselKernel 1 : EuclideanSpace ℝ (Fin 2) → ℝ) (3 / 2 : ℝ≥0∞) volume := by
  have hdim : (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) : ℝ) = 2 := by
    rw [finrank_euclideanSpace_fin]; norm_num
  have hr_toReal : ((3 / 2 : ℝ≥0∞)).toReal = 3 / 2 := by
    rw [ENNReal.toReal_div]; norm_num
  have hr1 : (1 : ℝ≥0∞) ≤ 3 / 2 := by
    rw [show (3 / 2 : ℝ≥0∞) = ENNReal.ofReal (3 / 2) by
      rw [ENNReal.ofReal_div_of_pos (by norm_num)]; norm_num]
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (by norm_num)
  have hr_top : (3 / 2 : ℝ≥0∞) ≠ ⊤ := ENNReal.div_ne_top (by norm_num) (by norm_num)
  exact memLp_besselKernel_of_lt (E := EuclideanSpace ℝ (Fin 2)) one_pos (by linarith) hr1 hr_top
    (by rw [hdim, hr_toReal]; norm_num)

/-- **Sharpness witness in dimension `2` (`s = 1`):** `besselKernel 1` does not belong to
`L²(ℝ²)`, showing that the critical exponent `d / (d - s) = 2` is sharp. -/
theorem not_memLp_besselKernel_one_euclidean2_two :
    ¬ MemLp (besselKernel 1 : EuclideanSpace ℝ (Fin 2) → ℝ) 2 volume := by
  have hdim : (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) : ℝ) = 2 := by
    rw [finrank_euclideanSpace_fin]; norm_num
  exact not_memLp_besselKernel_of_le (E := EuclideanSpace ℝ (Fin 2)) one_pos (by linarith)
    (by norm_num) (by norm_num) (by rw [hdim]; norm_num)

end BesselKernelWitnesses

end ProbabilityTheory

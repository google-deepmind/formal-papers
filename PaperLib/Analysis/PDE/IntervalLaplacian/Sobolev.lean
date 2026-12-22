module

public import PaperLib.Analysis.PDE.IntervalLaplacian.Derivatives
public import TauCeti.Analysis.InnerProductSpace.HilbertBasis.Projection

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Sobolev Equivalence, Elliptic Regularity, and Fourier Density for 1D Laplacians

Sobolev-space identifications, Poincaré bounds, variational elliptic recovery, and Fourier
truncation density for `dirichletLaplacian1D` ($A$) and `neumannZeroMeanLaplacian1D` ($A_*$) on
$(a, b)$ ($a < b$):

1. **Sobolev equivalence for half-power domains**:
   - $\mathrm{dom}(A^{1/2}) = H_0^1(a, b; \mathbb{C})$ with `dirichletDeriv1D` agreeing almost
     everywhere with `deriv rep` and
     $\|A^{1/2} u\|^2 = \int_a^b \|\mathrm{deriv}\; \mathrm{rep}\|^2$.
   - $\mathrm{dom}(A_*^{1/2}) = H^1(a, b; \mathbb{C}) \cap L^2_*(a, b; \mathbb{C})$ with
     `neumannZeroMeanDeriv1D` agreeing almost everywhere with `deriv rep` and
     $\|A_*^{1/2} v\|^2 = \int_a^b \|\mathrm{deriv}\; \mathrm{rep}\|^2$.
2. **Sharp Poincaré bounds**:
   - $\|u\| \le ((b - a) / \pi) \|\partial_x u\|$ on $\mathrm{dom}(A^{1/2})$ and
     $\|v\| \le ((b - a) / \pi) \|\partial_x v\|$ on $\mathrm{dom}(A_*^{1/2})$.
3. **Variational elliptic regularity and Fourier truncation convergence**:
   - Weak-to-strong recovery of $\mathrm{dom}(A)$ via
     `mem_dirichletLaplacian1D_domain_and_eq_of_forall_inner_deriv`
     and $\mathrm{dom}(A_*)$ via
     `mem_neumannZeroMeanLaplacian1D_domain_and_eq_of_forall_inner_deriv`.
   - Finite eigenmode truncations via `HilbertBasis.projection` in $\mathrm{dom}(A^p)$ and
     $\mathrm{dom}(A_*^p)$, converging in both $L^2$ and half-power norms.
4. **Concrete `(0, π)` witnesses**: ground-state derivatives and non-membership of $1$ in
   $\mathrm{dom}(A^{1/2})$.

## Main declarations

* `IntervalLaplacian.dirichletDeriv1D_eq_toIntervalL2_deriv`,
  `IntervalLaplacian.mem_rpow_half_dirichletLaplacian1D_domain_iff_isInH1ZeroInterval`,
  `IntervalLaplacian.norm_rpow_half_dirichletLaplacian1D_sq_eq_integral`.
* `IntervalLaplacian.neumannZeroMeanDeriv1D_eq_toIntervalL2_deriv`,
  `IntervalLaplacian.mem_rpow_half_neumannZeroMeanLaplacian1D_domain_iff_isInH1Interval`,
  `IntervalLaplacian.norm_rpow_half_neumannZeroMeanLaplacian1D_sq_eq_integral`.
* `IntervalLaplacian.norm_le_mul_norm_dirichletDeriv1D`,
  `IntervalLaplacian.norm_le_mul_norm_neumannZeroMeanDeriv1D`.
* `IntervalLaplacian.mem_dirichletLaplacian1D_domain_and_eq_of_forall_inner_deriv`,
  `IntervalLaplacian.mem_neumannZeroMeanLaplacian1D_domain_and_eq_of_forall_inner_deriv`.
* `IntervalLaplacian.sineFourierTrunc_mem_rpow_domain`,
  `IntervalLaplacian.cosineFourierTrunc_mem_rpow_domain`,
  `IntervalLaplacian.tendsto_sineFourierTrunc_rpow_half`,
  `IntervalLaplacian.tendsto_cosineFourierTrunc_rpow_half`,
  `IntervalLaplacian.intervalLaplacian_deriv_zero_pi_witness`.

## References

* Fredy Maglorio Sobrado Suárez, Gilson Tumelero, Jackson Luchesi, Marieli Musial Tumelero,
  Santos Richard Wieller Sanguino Bejarano, *Analyticity for Double Wall Carbon Nanotubes
  Modeled as Timoshenko Beams with Kelvin-Voigt and Intermediate Damping*, arXiv:2510.09865
  (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set TopologicalSpace intervalIntegral
open scoped BigOperators ENNReal InnerProductSpace _root_.LinearPMap Topology

namespace IntervalLaplacian

/-! ### 1. Sobolev Equivalences and Poincaré Bounds for Half-Power Domains -/

section SobolevAndPoincare

private lemma intervalIntegral_congr_ae_Ioo {a b : ℝ} (hab : a ≤ b) {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {f g : ℝ → E}
    (h : f =ᵐ[volume.restrict (Ioo a b)] g) : ∫ t in a..b, f t = ∫ t in a..b, g t := by
  rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab,
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
  exact integral_congr_ae h

private lemma intervalIntegral_conj_eq {a b : ℝ} (hab : a ≤ b) (f : ℝ → ℂ) :
    ∫ t in a..b, star (f t) = star (∫ t in a..b, f t) := by
  rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab,
    Complex.star_def, integral_conj]

private lemma deriv_intervalSineMode (a b : ℝ) (n : ℕ) (x : ℝ) :
    deriv (intervalSineMode a b n) x = (intervalFreq a b n : ℂ) * intervalCosineMode a b n x := by
  let c := Real.sqrt (2 / (b - a))
  let k := intervalFreq a b n
  have hd : HasDerivAt (fun t : ℝ ↦ c * Real.sin (k * (t - a)))
      (c * k * Real.cos (k * (x - a))) x := by
    convert (((hasDerivAt_id' x).sub_const a).const_mul k).sin.const_mul c using 1; ring
  have hdc : HasDerivAt (fun t : ℝ ↦ ((c * Real.sin (k * (t - a)) : ℝ) : ℂ))
      ((c * k * Real.cos (k * (x - a)) : ℝ) : ℂ) x := by
    simpa only [Function.comp_def, Complex.ofRealCLM_apply] using
      Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x hd
  have hfun : intervalSineMode a b n = fun t : ℝ ↦ ((c * Real.sin (k * (t - a)) : ℝ) : ℂ) :=
    rfl
  rw [hfun, hdc.deriv, intervalCosineMode_apply]; push_cast; ring

private lemma deriv_intervalCosineMode (a b : ℝ) (n : ℕ) (x : ℝ) :
    deriv (intervalCosineMode a b n) x =
      -(intervalFreq a b n : ℂ) * intervalSineMode a b n x := by
  let c := Real.sqrt (2 / (b - a))
  let k := intervalFreq a b n
  have hd : HasDerivAt (fun t : ℝ ↦ c * Real.cos (k * (t - a)))
      (-(c * k * Real.sin (k * (x - a)))) x := by
    convert (((hasDerivAt_id' x).sub_const a).const_mul k).cos.const_mul c using 1; ring
  have hdc : HasDerivAt (fun t : ℝ ↦ ((c * Real.cos (k * (t - a)) : ℝ) : ℂ))
      ((-(c * k * Real.sin (k * (x - a))) : ℝ) : ℂ) x := by
    simpa only [Function.comp_def, Complex.ofRealCLM_apply] using
      Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x hd
  have hfun : intervalCosineMode a b n = fun t : ℝ ↦ ((c * Real.cos (k * (t - a)) : ℝ) : ℂ) :=
    rfl
  rw [hfun, hdc.deriv, intervalSineMode_apply]; push_cast; ring

private lemma isInH1Interval_primitive_left {a b : ℝ} (hab : a < b) {f : ℝ → ℂ}
    (hf : TauCeti.IsInL2Interval a b f) :
    TauCeti.IsInH1Interval a b (fun t ↦ ∫ s in a..t, f s) ∧
      deriv (fun t ↦ ∫ s in a..t, f s) =ᵐ[volume.restrict (Ioo a b)] f := by
  have hint_uIcc : IntegrableOn f (uIcc a b) volume := by
    rw [uIcc_of_le hab.le, integrableOn_Icc_iff_integrableOn_Ioo]; exact hf.integrableOn
  have hcont : ContinuousOn (fun t ↦ ∫ s in a..t, f s) (Icc a b) := by
    simpa only [uIcc_of_le hab.le] using
      intervalIntegral.continuousOn_primitive_interval (a := a) (b := b) hint_uIcc
  have h1 : TauCeti.IsInH1Interval a b (fun t ↦ ∫ s in a..t, f s) :=
    TauCeti.isInH1Interval_of_integral_eq_sub hcont (TauCeti.isInL2Interval_iff.1 hf)
      fun t _ ↦ by simp only [intervalIntegral.integral_same, sub_zero]
  exact ⟨h1, (h1.ae_eq_deriv
    (TauCeti.hasWeakLineDerivOn_intervalIntegral_left hf.integrableOn)).symm⟩

private lemma deriv_rep_dirichlet_fourier_coeffs {a b : ℝ} (hab : a < b) {u : intervalL2 a b}
    {rep : ℝ → ℂ} (hrep : TauCeti.IsInH1ZeroInterval a b rep)
    (hae : (u : ℝ → ℂ) =ᵐ[volume.restrict (Ioo a b)] rep) :
    TauCeti.IsInZeroMeanL2Interval a b (deriv rep) ∧
      ∀ n : ℕ,
        (intervalCosineZeroMeanBasis a b hab).repr
            (toIntervalZeroMeanL2 hab (deriv rep)
              (TauCeti.isInZeroMeanL2Interval_iff.2
                ⟨TauCeti.isInL2Interval_iff.2 hrep.isInH1Interval.memLp_deriv, by
                  rw [hrep.isInH1Interval.integral_deriv_eq_sub ⟨le_rfl, hab.le⟩ ⟨hab.le, le_rfl⟩,
                    hrep.right_eq_zero, hrep.left_eq_zero, sub_self]⟩)) n =
          (intervalFreq a b n : ℂ) * (intervalSineBasis a b hab).repr u n := by
  have hzm : TauCeti.IsInZeroMeanL2Interval a b (deriv rep) :=
    TauCeti.isInZeroMeanL2Interval_iff.2
      ⟨TauCeti.isInL2Interval_iff.2 hrep.isInH1Interval.memLp_deriv, by
        rw [hrep.isInH1Interval.integral_deriv_eq_sub ⟨le_rfl, hab.le⟩ ⟨hab.le, le_rfl⟩,
          hrep.right_eq_zero, hrep.left_eq_zero, sub_self]⟩
  refine ⟨hzm, fun n ↦ ?_⟩
  rw [intervalCosineZeroMeanBasis_repr_apply, intervalSineBasis_repr_apply]
  have hdu_ae := coeFn_toIntervalZeroMeanL2_ae hab hzm
  have hL_ae : ∫ x in a..b, intervalCosineMode a b n x *
      (((toIntervalZeroMeanL2 hab (deriv rep) hzm : intervalZeroMeanL2 a b hab) : intervalL2 a b) :
        ℝ → ℂ) x =
      ∫ x in a..b, intervalCosineMode a b n x * deriv rep x :=
    intervalIntegral_congr_ae_Ioo hab.le (EventuallyEq.mul EventuallyEq.rfl hdu_ae)
  have hR_ae : ∫ x in a..b, intervalSineMode a b n x * (u : ℝ → ℂ) x =
      ∫ x in a..b, intervalSineMode a b n x * rep x :=
    intervalIntegral_congr_ae_Ioo hab.le (EventuallyEq.mul EventuallyEq.rfl hae)
  rw [hL_ae, hR_ae]
  have hcos_h1 : TauCeti.IsInH1Interval a b (intervalCosineMode a b n) :=
    TauCeti.isInH1Interval_of_contDiff ((contDiff_intervalCosineMode a b n).of_le le_top)
  have hibp := TauCeti.integral_deriv_mul_star_of_h1Zero (a := a) (b := b) hab.le hcos_h1 hrep
  have hibp_conj := congrArg star hibp
  rw [← intervalIntegral_conj_eq hab.le, star_neg, ← intervalIntegral_conj_eq hab.le] at hibp_conj
  have hstar_cos : ∀ t : ℝ, star (intervalCosineMode a b n t) = intervalCosineMode a b n t :=
    fun _ ↦ by rw [intervalCosineMode_apply, Complex.star_def, Complex.conj_ofReal]
  have hstar_sin : ∀ t : ℝ, star (intervalSineMode a b n t) = intervalSineMode a b n t :=
    fun _ ↦ by rw [intervalSineMode_apply, Complex.star_def, Complex.conj_ofReal]
  have hstar_dcos : ∀ t : ℝ, star (deriv (intervalCosineMode a b n) t) =
      -(intervalFreq a b n : ℂ) * intervalSineMode a b n t := fun t ↦ by
    rw [deriv_intervalCosineMode, star_mul', star_neg, Complex.star_def, Complex.conj_ofReal,
      ← Complex.star_def, hstar_sin]
  have hL : (∫ t in a..b, star (deriv (intervalCosineMode a b n) t * star (rep t))) =
      -(intervalFreq a b n : ℂ) * ∫ t in a..b, intervalSineMode a b n t * rep t := by
    calc (∫ t in a..b, star (deriv (intervalCosineMode a b n) t * star (rep t)))
        = ∫ t in a..b, (-(intervalFreq a b n : ℂ)) * (intervalSineMode a b n t * rep t) :=
          intervalIntegral.integral_congr fun t _ ↦ by
            rw [star_mul', star_star, hstar_dcos]; ring
      _ = _ := intervalIntegral.integral_const_mul _ _
  have hR : -(∫ t in a..b, star (intervalCosineMode a b n t * star (deriv rep t))) =
      -∫ t in a..b, intervalCosineMode a b n t * deriv rep t := by
    congr 1
    exact intervalIntegral.integral_congr fun t _ ↦ by
      rw [star_mul', star_star, hstar_cos, mul_comm]
  rw [hL, hR, neg_mul] at hibp_conj
  exact (neg_inj.mp hibp_conj).symm

private lemma deriv_rep_neumann_fourier_coeffs {a b : ℝ} (hab : a < b)
    {v : intervalZeroMeanL2 a b hab} {rep : ℝ → ℂ} (hrep : TauCeti.IsInH1Interval a b rep)
    (hae : ((v : intervalL2 a b) : ℝ → ℂ) =ᵐ[volume.restrict (Ioo a b)] rep) :
    ∀ n : ℕ,
      (intervalSineBasis a b hab).repr
          (toIntervalL2 (deriv rep) (TauCeti.isInL2Interval_iff.2 hrep.memLp_deriv)) n =
        -(intervalFreq a b n : ℂ) *
          (intervalCosineZeroMeanBasis a b hab).repr v n := by
  intro n
  rw [intervalSineBasis_repr_apply, intervalCosineZeroMeanBasis_repr_apply]
  have hL_ae : ∫ x in a..b, intervalSineMode a b n x *
      (toIntervalL2 (deriv rep) (TauCeti.isInL2Interval_iff.2 hrep.memLp_deriv) : ℝ → ℂ) x =
      ∫ x in a..b, intervalSineMode a b n x * deriv rep x :=
    intervalIntegral_congr_ae_Ioo hab.le (EventuallyEq.mul EventuallyEq.rfl
      (coeFn_toIntervalL2_ae (TauCeti.isInL2Interval_iff.2 hrep.memLp_deriv)))
  have hR_ae : ∫ x in a..b, intervalCosineMode a b n x * ((v : intervalL2 a b) : ℝ → ℂ) x =
      ∫ x in a..b, intervalCosineMode a b n x * rep x :=
    intervalIntegral_congr_ae_Ioo hab.le (EventuallyEq.mul EventuallyEq.rfl hae)
  rw [hL_ae, hR_ae]
  have hsin_h1 : TauCeti.IsInH1Interval a b (intervalSineMode a b n) :=
    TauCeti.isInH1Interval_of_contDiff ((contDiff_intervalSineMode a b n).of_le le_top)
  have hsin_h0 : TauCeti.IsInH1ZeroInterval a b (intervalSineMode a b n) :=
    (TauCeti.isInH1ZeroInterval_iff).2
      ⟨hsin_h1, intervalSineMode_left a b n, intervalSineMode_right hab n⟩
  have hibp := TauCeti.integral_deriv_mul_star_of_h1Zero (a := a) (b := b) hab.le hrep hsin_h0
  have hstar_sin : ∀ t : ℝ, star (intervalSineMode a b n t) = intervalSineMode a b n t :=
    fun _ ↦ by rw [intervalSineMode_apply, Complex.star_def, Complex.conj_ofReal]
  have hstar_cos_val : ∀ t : ℝ, star (intervalCosineMode a b n t) = intervalCosineMode a b n t :=
    fun _ ↦ by rw [intervalCosineMode_apply, Complex.star_def, Complex.conj_ofReal]
  have hstar_cos : ∀ t : ℝ, star (deriv (intervalSineMode a b n) t) =
      (intervalFreq a b n : ℂ) * intervalCosineMode a b n t := fun t ↦ by
    rw [deriv_intervalSineMode, star_mul', Complex.star_def, Complex.conj_ofReal,
      ← Complex.star_def, hstar_cos_val]
  calc ∫ t in a..b, intervalSineMode a b n t * deriv rep t
      = ∫ t in a..b, deriv rep t * star (intervalSineMode a b n t) :=
        intervalIntegral.integral_congr fun t _ ↦ by rw [hstar_sin, mul_comm]
    _ = -∫ t in a..b, rep t * star (deriv (intervalSineMode a b n) t) := hibp
    _ = -∫ t in a..b, (intervalFreq a b n : ℂ) * (intervalCosineMode a b n t * rep t) := by
        congr 1; exact intervalIntegral.integral_congr fun t _ ↦ by rw [hstar_cos]; ring
    _ = -(intervalFreq a b n : ℂ) * ∫ t in a..b, intervalCosineMode a b n t * rep t := by
        rw [intervalIntegral.integral_const_mul, neg_mul]

/-- If `u : intervalL2 a b` admits a representative `rep` in `TauCeti.IsInH1ZeroInterval a b`,
then `u ∈ dom(A^{1/2})` and `∂_x u` equals `[deriv rep]` in `L^2_*(a, b; ℂ)`. -/
theorem dirichletDeriv1D_eq_toIntervalL2_deriv (a b : ℝ) (hab : a < b) {u : intervalL2 a b}
    {rep : ℝ → ℂ} (hrep : TauCeti.IsInH1ZeroInterval a b rep)
    (hae : (u : ℝ → ℂ) =ᵐ[volume.restrict (Ioo a b)] rep) :
    ∃ hu : u ∈ ((dirichletLaplacian1D a b hab).rpow
        (isSelfAdjoint_dirichletLaplacian1D a b hab)
        (isNonnegative_dirichletLaplacian1D a b hab) (1 / 2)).domain,
      ((dirichletDeriv1D a b hab ⟨u, hu⟩ : intervalZeroMeanL2 a b hab) : intervalL2 a b) =
        toIntervalL2 (deriv rep)
          (TauCeti.isInL2Interval_iff.2 hrep.isInH1Interval.memLp_deriv) := by
  obtain ⟨hzm, hcoeff⟩ := deriv_rep_dirichlet_fourier_coeffs hab hrep hae
  let du := toIntervalZeroMeanL2 hab (deriv rep) hzm
  have hsum_du : Summable fun n : ℕ ↦
      ‖(intervalCosineZeroMeanBasis a b hab).repr du n‖ ^ 2 :=
    ((intervalCosineZeroMeanBasis a b hab).summable_norm_inner_sq du).congr
      fun n ↦ by rw [HilbertBasis.repr_apply_apply]
  have hu : u ∈ ((dirichletLaplacian1D a b hab).rpow
      (isSelfAdjoint_dirichletLaplacian1D a b hab)
      (isNonnegative_dirichletLaplacian1D a b hab) (1 / 2)).domain := by
    rw [_root_.LinearPMap.mem_rpow_domain_iff_summable_of_hilbertBasis
      (isSelfAdjoint_dirichletLaplacian1D a b hab)
      (isNonnegative_dirichletLaplacian1D a b hab)
      (intervalSineBasis a b hab) (dirichlet_eigenbasis_spec a b hab)]
    refine hsum_du.congr fun n ↦ ?_
    rw [hcoeff n, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (intervalFreq_pos hab n).le, mul_pow,
      intervalEigenvalue_rpow_half hab n, (intervalSineBasis a b hab).repr_apply_apply]
  refine ⟨hu, ?_⟩
  have hzm_eq : dirichletDeriv1D a b hab ⟨u, hu⟩ = du := by
    apply (intervalCosineZeroMeanBasis a b hab).repr.injective
    ext n
    rw [intervalCosineZeroMeanBasis_repr_dirichletDeriv1D, hcoeff n]
  simpa only [du, coe_toIntervalZeroMeanL2] using congrArg Subtype.val hzm_eq

/-- **Sobolev characterization of `dom(A^{1/2})`**: an `L²(a, b; ℂ)` class lies in
$\mathrm{dom}(A^{1/2})$ if and only if it admits a representative in $H_0^1(a, b; \mathbb{C})$. -/
theorem mem_rpow_half_dirichletLaplacian1D_domain_iff_isInH1ZeroInterval (a b : ℝ) (hab : a < b)
    (u : intervalL2 a b) :
    u ∈ ((dirichletLaplacian1D a b hab).rpow
        (isSelfAdjoint_dirichletLaplacian1D a b hab)
        (isNonnegative_dirichletLaplacian1D a b hab) (1 / 2)).domain ↔
      ∃ rep : ℝ → ℂ, TauCeti.IsInH1ZeroInterval a b rep ∧
        (u : ℝ → ℂ) =ᵐ[volume.restrict (Ioo a b)] rep := by
  constructor
  · intro hu
    let du : intervalZeroMeanL2 a b hab := dirichletDeriv1D a b hab ⟨u, hu⟩
    let rep : ℝ → ℂ := fun t ↦ ∫ s in a..t, ((du : intervalL2 a b) : ℝ → ℂ) s
    obtain ⟨hrep1, hrep_deriv⟩ :=
      isInH1Interval_primitive_left hab (intervalL2_isInL2Interval (du : intervalL2 a b))
    have hrep0 : TauCeti.IsInH1ZeroInterval a b rep :=
      (TauCeti.isInH1ZeroInterval_iff).2 ⟨hrep1, by simp [rep], du.property⟩
    let w : intervalL2 a b := toIntervalL2 rep hrep1.isInL2Interval
    obtain ⟨hw_mem, hw_deriv⟩ :=
      dirichletDeriv1D_eq_toIntervalL2_deriv a b hab hrep0 (coeFn_toIntervalL2_ae _)
    have hdu_eq : dirichletDeriv1D a b hab ⟨w, hw_mem⟩ = du := by
      apply Subtype.ext
      rw [hw_deriv]
      exact (eq_toIntervalL2_iff_ae _).2 hrep_deriv.symm |>.symm
    have hwu : w = u :=
      congrArg Subtype.val ((dirichletDeriv1D_bijective a b hab).1 hdu_eq)
    refine ⟨rep, hrep0, ?_⟩
    rw [← hwu]; exact coeFn_toIntervalL2_ae _
  · rintro ⟨rep, hrep, hae⟩
    exact (dirichletDeriv1D_eq_toIntervalL2_deriv a b hab hrep hae).1

/-- Squared norm identity `‖A^{1/2} u‖^2 = ∫ t in a..b, ‖deriv rep t‖^2` for any `H₀¹`
representative `rep` of `u`. -/
theorem norm_rpow_half_dirichletLaplacian1D_sq_eq_integral (a b : ℝ) (hab : a < b)
    {u : intervalL2 a b} {rep : ℝ → ℂ} (hrep : TauCeti.IsInH1ZeroInterval a b rep)
    (hae : (u : ℝ → ℂ) =ᵐ[volume.restrict (Ioo a b)] rep) :
    ‖(dirichletLaplacian1D a b hab).rpow
        (isSelfAdjoint_dirichletLaplacian1D a b hab)
        (isNonnegative_dirichletLaplacian1D a b hab) (1 / 2)
        ⟨u, (dirichletDeriv1D_eq_toIntervalL2_deriv a b hab hrep hae).1⟩‖ ^ 2 =
      ∫ t in a..b, ‖deriv rep t‖ ^ 2 := by
  obtain ⟨hu, hdu⟩ := dirichletDeriv1D_eq_toIntervalL2_deriv a b hab hrep hae
  rw [← norm_dirichletDeriv1D a b hab ⟨u, hu⟩]
  change ‖((dirichletDeriv1D a b hab ⟨u, hu⟩ : intervalZeroMeanL2 a b hab) : intervalL2 a b)‖ ^ 2
    = _
  rw [hdu, toIntervalL2_norm_sq hab.le
    (TauCeti.isInL2Interval_iff.2 hrep.isInH1Interval.memLp_deriv)]

/-- If `v : intervalZeroMeanL2 a b hab` admits a representative `rep` in
`TauCeti.IsInH1Interval a b`, then `v ∈ dom(A_*^{1/2})` and `∂_x v` equals `[deriv rep]` in
`L^2(a, b; ℂ)`. -/
theorem neumannZeroMeanDeriv1D_eq_toIntervalL2_deriv (a b : ℝ) (hab : a < b)
    {v : intervalZeroMeanL2 a b hab} {rep : ℝ → ℂ} (hrep : TauCeti.IsInH1Interval a b rep)
    (hae : ((v : intervalL2 a b) : ℝ → ℂ) =ᵐ[volume.restrict (Ioo a b)] rep) :
    ∃ hv : v ∈ ((neumannZeroMeanLaplacian1D a b hab).rpow
        (isSelfAdjoint_neumannZeroMeanLaplacian1D a b hab)
        (isNonnegative_neumannZeroMeanLaplacian1D a b hab) (1 / 2)).domain,
      neumannZeroMeanDeriv1D a b hab ⟨v, hv⟩ =
        toIntervalL2 (deriv rep) (TauCeti.isInL2Interval_iff.2 hrep.memLp_deriv) := by
  have hcoeff := deriv_rep_neumann_fourier_coeffs hab hrep hae
  let dv := toIntervalL2 (deriv rep) (TauCeti.isInL2Interval_iff.2 hrep.memLp_deriv)
  have hsum_dv : Summable fun n : ℕ ↦ ‖(intervalSineBasis a b hab).repr dv n‖ ^ 2 :=
    ((intervalSineBasis a b hab).summable_norm_inner_sq dv).congr
      fun n ↦ by rw [HilbertBasis.repr_apply_apply]
  have hv : v ∈ ((neumannZeroMeanLaplacian1D a b hab).rpow
      (isSelfAdjoint_neumannZeroMeanLaplacian1D a b hab)
      (isNonnegative_neumannZeroMeanLaplacian1D a b hab) (1 / 2)).domain := by
    rw [_root_.LinearPMap.mem_rpow_domain_iff_summable_of_hilbertBasis
      (isSelfAdjoint_neumannZeroMeanLaplacian1D a b hab)
      (isNonnegative_neumannZeroMeanLaplacian1D a b hab)
      (intervalCosineZeroMeanBasis a b hab) (neumann_eigenbasis_spec a b hab)]
    refine hsum_dv.congr fun n ↦ ?_
    rw [hcoeff n, neg_mul, norm_neg, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (intervalFreq_pos hab n).le, mul_pow,
      intervalEigenvalue_rpow_half hab n, (intervalCosineZeroMeanBasis a b hab).repr_apply_apply]
  refine ⟨hv, (intervalSineBasis a b hab).repr.injective ?_⟩
  ext n
  rw [intervalSineBasis_repr_neumannZeroMeanDeriv1D, hcoeff n]

/-- **Sobolev characterization of `dom(A_*^{1/2})`**: a zero-mean `L²` class lies in
$\mathrm{dom}(A_*^{1/2})$ if and only if it admits a representative in $H^1(a, b; \mathbb{C})$. -/
theorem mem_rpow_half_neumannZeroMeanLaplacian1D_domain_iff_isInH1Interval (a b : ℝ) (hab : a < b)
    (v : intervalZeroMeanL2 a b hab) :
    v ∈ ((neumannZeroMeanLaplacian1D a b hab).rpow
        (isSelfAdjoint_neumannZeroMeanLaplacian1D a b hab)
        (isNonnegative_neumannZeroMeanLaplacian1D a b hab) (1 / 2)).domain ↔
      ∃ rep : ℝ → ℂ, TauCeti.IsInH1Interval a b rep ∧
        ((v : intervalL2 a b) : ℝ → ℂ) =ᵐ[volume.restrict (Ioo a b)] rep := by
  constructor
  · intro hv
    let dv : intervalL2 a b := neumannZeroMeanDeriv1D a b hab ⟨v, hv⟩
    let w₀ : ℝ → ℂ := fun t ↦ ∫ s in a..t, (dv : ℝ → ℂ) s
    obtain ⟨hw_h1, hw_deriv⟩ := isInH1Interval_primitive_left hab (intervalL2_isInL2Interval dv)
    let c₀ : ℂ := (((b - a)⁻¹ : ℝ) : ℂ) * ∫ s in a..b, w₀ s
    let rep : ℝ → ℂ := fun t ↦ w₀ t - c₀
    have hrep1 : TauCeti.IsInH1Interval a b rep :=
      hw_h1.sub (TauCeti.isInH1Interval_const a b c₀)
    have hrep_deriv : deriv rep =ᵐ[volume.restrict (Ioo a b)] dv := by
      have hsub : deriv rep =ᵐ[volume.restrict (Ioo a b)] deriv w₀ := by
        filter_upwards [ae_restrict_of_ae (hw_h1.ae_hasDerivAt hab.le) (s := Ioo a b),
          ae_restrict_mem measurableSet_Ioo] with t htw htI
        have hI : t ∈ uIoc a b := by rw [uIoc_of_le hab.le]; exact Ioo_subset_Ioc_self htI
        have hd := ((htw hI).sub (hasDerivAt_const t c₀)).deriv
        change deriv rep t = deriv w₀ t - 0 at hd
        simpa only [sub_zero] using hd
      exact hsub.trans hw_deriv
    have hrep_mean : ∫ t in a..b, rep t = 0 := by
      have hint := hw_h1.isInL2Interval.intervalIntegrable hab.le
      rw [intervalIntegral.integral_sub hint intervalIntegrable_const,
        intervalIntegral.integral_const, Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul,
        mul_inv_cancel₀ (sub_pos.2 hab).ne', Complex.ofReal_one, one_mul, sub_self]
    have hzm : TauCeti.IsInZeroMeanL2Interval a b rep :=
      (TauCeti.isInZeroMeanL2Interval_iff).2 ⟨hrep1.isInL2Interval, hrep_mean⟩
    let z : intervalZeroMeanL2 a b hab := toIntervalZeroMeanL2 hab rep hzm
    obtain ⟨hz_mem, hz_deriv⟩ := neumannZeroMeanDeriv1D_eq_toIntervalL2_deriv a b hab hrep1
      (coeFn_toIntervalZeroMeanL2_ae hab hzm)
    have hdv_eq : neumannZeroMeanDeriv1D a b hab ⟨z, hz_mem⟩ = dv := by
      rw [hz_deriv]
      exact (eq_toIntervalL2_iff_ae _).2 hrep_deriv.symm |>.symm
    have hzv : z = v :=
      congrArg Subtype.val ((neumannZeroMeanDeriv1D_bijective a b hab).1 hdv_eq)
    refine ⟨rep, hrep1, ?_⟩
    rw [← hzv]; exact coeFn_toIntervalZeroMeanL2_ae hab hzm
  · rintro ⟨rep, hrep, hae⟩
    exact (neumannZeroMeanDeriv1D_eq_toIntervalL2_deriv a b hab hrep hae).1

/-- Squared norm identity `‖A_*^{1/2} v‖^2 = ∫ t in a..b, ‖deriv rep t‖^2` for any `H¹`
representative `rep` of `v ∈ L^2_*(a, b; ℂ)`. -/
theorem norm_rpow_half_neumannZeroMeanLaplacian1D_sq_eq_integral (a b : ℝ) (hab : a < b)
    {v : intervalZeroMeanL2 a b hab} {rep : ℝ → ℂ} (hrep : TauCeti.IsInH1Interval a b rep)
    (hae : ((v : intervalL2 a b) : ℝ → ℂ) =ᵐ[volume.restrict (Ioo a b)] rep) :
    ‖(neumannZeroMeanLaplacian1D a b hab).rpow
        (isSelfAdjoint_neumannZeroMeanLaplacian1D a b hab)
        (isNonnegative_neumannZeroMeanLaplacian1D a b hab) (1 / 2)
        ⟨v, (neumannZeroMeanDeriv1D_eq_toIntervalL2_deriv a b hab hrep hae).1⟩‖ ^ 2 =
      ∫ t in a..b, ‖deriv rep t‖ ^ 2 := by
  obtain ⟨hv, hdv⟩ := neumannZeroMeanDeriv1D_eq_toIntervalL2_deriv a b hab hrep hae
  rw [← norm_neumannZeroMeanDeriv1D a b hab ⟨v, hv⟩, hdv,
    toIntervalL2_norm_sq hab.le (TauCeti.isInL2Interval_iff.2 hrep.memLp_deriv)]

/-- Sharp Poincaré inequality for `dirichletDeriv1D`:
`‖u‖ ≤ ((b - a) / π) * ‖∂_x u‖` for all `u ∈ dom(A^{1/2})`. -/
theorem norm_le_mul_norm_dirichletDeriv1D (a b : ℝ) (hab : a < b)
    (u : ((dirichletLaplacian1D a b hab).rpow
      (isSelfAdjoint_dirichletLaplacian1D a b hab)
      (isNonnegative_dirichletLaplacian1D a b hab) (1 / 2)).domain) :
    ‖(u : intervalL2 a b)‖ ≤ ((b - a) / Real.pi) * ‖dirichletDeriv1D a b hab u‖ := by
  have hpoinc := _root_.LinearPMap.norm_rpow_le_mul_norm_rpow_of_spectralGap
    (isSelfAdjoint_dirichletLaplacian1D a b hab)
    (isNonnegative_dirichletLaplacian1D a b hab)
    (by have h : 0 < b - a := sub_pos.mpr hab; positivity)
    (spectralGap_dirichletLaplacian1D a b hab)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) u
  have hc : ((Real.pi / (b - a)) ^ 2) ^ (0 - 1 / 2 : ℝ) = (b - a) / Real.pi := by
    have hpi : 0 < Real.pi / (b - a) := div_pos Real.pi_pos (sub_pos.2 hab)
    rw [zero_sub, ← Real.rpow_natCast (Real.pi / (b - a)) 2, ← Real.rpow_mul hpi.le]
    norm_num; rw [Real.rpow_neg_one, inv_div]
  simpa only [_root_.LinearPMap.rpow_zero_apply, hc, norm_dirichletDeriv1D] using hpoinc

/-- Sharp Poincaré inequality for `neumannZeroMeanDeriv1D`:
`‖v‖ ≤ ((b - a) / π) * ‖∂_x v‖` for all `v ∈ dom(A_*^{1/2})`. -/
theorem norm_le_mul_norm_neumannZeroMeanDeriv1D (a b : ℝ) (hab : a < b)
    (v : ((neumannZeroMeanLaplacian1D a b hab).rpow
      (isSelfAdjoint_neumannZeroMeanLaplacian1D a b hab)
      (isNonnegative_neumannZeroMeanLaplacian1D a b hab) (1 / 2)).domain) :
    ‖(v : intervalZeroMeanL2 a b hab)‖ ≤
      ((b - a) / Real.pi) * ‖neumannZeroMeanDeriv1D a b hab v‖ := by
  have hpoinc := _root_.LinearPMap.norm_rpow_le_mul_norm_rpow_of_spectralGap
    (isSelfAdjoint_neumannZeroMeanLaplacian1D a b hab)
    (isNonnegative_neumannZeroMeanLaplacian1D a b hab)
    (by have h : 0 < b - a := sub_pos.mpr hab; positivity)
    (spectralGap_neumannZeroMeanLaplacian1D a b hab)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) v
  have hc : ((Real.pi / (b - a)) ^ 2) ^ (0 - 1 / 2 : ℝ) = (b - a) / Real.pi := by
    have hpi : 0 < Real.pi / (b - a) := div_pos Real.pi_pos (sub_pos.2 hab)
    rw [zero_sub, ← Real.rpow_natCast (Real.pi / (b - a)) 2, ← Real.rpow_mul hpi.le]
    norm_num; rw [Real.rpow_neg_one, inv_div]
  simpa only [_root_.LinearPMap.rpow_zero_apply, hc, norm_neumannZeroMeanDeriv1D] using hpoinc

end SobolevAndPoincare

/-! ### 2. Variational Elliptic Regularity and Finite Fourier Truncation Density -/

section EllipticAndDensity

/-- **Variational elliptic regularity for `dirichletLaplacian1D`**: if `u ∈ dom(A^{1/2})` and
`f ∈ L^2(a, b; ℂ)` satisfy `⟪∂_x φ, ∂_x u⟫ = ⟪φ, f⟫` for every `φ ∈ dom(A^{1/2})`, then
`u ∈ dom(A)` and `A u = f`. -/
theorem mem_dirichletLaplacian1D_domain_and_eq_of_forall_inner_deriv (a b : ℝ) (hab : a < b)
    (u : ((dirichletLaplacian1D a b hab).rpow
      (isSelfAdjoint_dirichletLaplacian1D a b hab)
      (isNonnegative_dirichletLaplacian1D a b hab) (1 / 2)).domain)
    (f : intervalL2 a b)
    (hvar : ∀ φ : ((dirichletLaplacian1D a b hab).rpow
        (isSelfAdjoint_dirichletLaplacian1D a b hab)
        (isNonnegative_dirichletLaplacian1D a b hab) (1 / 2)).domain,
      ⟪dirichletDeriv1D a b hab φ, dirichletDeriv1D a b hab u⟫_ℂ = ⟪(φ : intervalL2 a b), f⟫_ℂ) :
    ∃ hu : (u : intervalL2 a b) ∈ (dirichletLaplacian1D a b hab).domain,
      dirichletLaplacian1D a b hab ⟨(u : intervalL2 a b), hu⟩ = f := by
  have hmode (n : ℕ) :
      (intervalEigenvalue a b n : ℂ) *
          ⟪intervalSineBasis a b hab n, (u : intervalL2 a b)⟫_ℂ =
        ⟪intervalSineBasis a b hab n, f⟫_ℂ := by
    have hen : intervalSineBasis a b hab n ∈ ((dirichletLaplacian1D a b hab).rpow
        (isSelfAdjoint_dirichletLaplacian1D a b hab)
        (isNonnegative_dirichletLaplacian1D a b hab) (1 / 2)).domain :=
      _root_.LinearPMap.rpow_eigenbasis_mem_domain
        (isSelfAdjoint_dirichletLaplacian1D a b hab)
        (isNonnegative_dirichletLaplacian1D a b hab)
        (intervalSineBasis a b hab) (dirichlet_eigenbasis_spec a b hab) (1 / 2) n
    have htest := hvar ⟨intervalSineBasis a b hab n, hen⟩
    rw [inner_dirichletDeriv1D,
      _root_.LinearPMap.rpow_eigenbasis_apply
        (isSelfAdjoint_dirichletLaplacian1D a b hab)
        (isNonnegative_dirichletLaplacian1D a b hab)
        (intervalSineBasis a b hab) (dirichlet_eigenbasis_spec a b hab) (1 / 2) n,
      inner_smul_left, Complex.conj_ofReal,
      _root_.LinearPMap.inner_eigenbasis_rpow_apply
        (isSelfAdjoint_dirichletLaplacian1D a b hab)
        (isNonnegative_dirichletLaplacian1D a b hab)
        (intervalSineBasis a b hab) (dirichlet_eigenbasis_spec a b hab),
      ← mul_assoc, ← Complex.ofReal_mul, intervalEigenvalue_rpow_half hab n,
      ← sq, ← intervalEigenvalue_apply] at htest
    exact htest
  have hsum_f : Summable fun n : ℕ ↦ ‖⟪intervalSineBasis a b hab n, f⟫_ℂ‖ ^ 2 :=
    (intervalSineBasis a b hab).summable_norm_inner_sq f
  have hu1 : (u : intervalL2 a b) ∈ ((dirichletLaplacian1D a b hab).rpow
      (isSelfAdjoint_dirichletLaplacian1D a b hab)
      (isNonnegative_dirichletLaplacian1D a b hab) 1).domain := by
    rw [_root_.LinearPMap.mem_rpow_domain_iff_summable_of_hilbertBasis
      (isSelfAdjoint_dirichletLaplacian1D a b hab)
      (isNonnegative_dirichletLaplacian1D a b hab)
      (intervalSineBasis a b hab) (dirichlet_eigenbasis_spec a b hab)]
    refine hsum_f.congr fun n ↦ ?_
    rw [← hmode n, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (intervalEigenvalue_pos hab n).le, mul_pow, Real.rpow_one]
  have hu : (u : intervalL2 a b) ∈ (dirichletLaplacian1D a b hab).domain := by
    have h1 := _root_.LinearPMap.rpow_one
      (isSelfAdjoint_dirichletLaplacian1D a b hab)
      (isNonnegative_dirichletLaplacian1D a b hab)
    exact (_root_.LinearPMap.ext_iff.mp h1).1 ▸ hu1
  refine ⟨hu, (intervalSineBasis a b hab).repr.injective ?_⟩
  ext n
  rw [intervalSineBasis_repr_dirichletLaplacian1D, (intervalSineBasis a b hab).repr_apply_apply,
    (intervalSineBasis a b hab).repr_apply_apply, hmode n]

/-- **Variational elliptic regularity for `neumannZeroMeanLaplacian1D`**: if `v ∈ dom(A_*^{1/2})`
and `g ∈ L^2_*(a, b; ℂ)` satisfy `⟪∂_x ψ, ∂_x v⟫ = ⟪ψ, g⟫` for every `ψ ∈ dom(A_*^{1/2})`,
then `v ∈ dom(A_*)` and `A_* v = g`. -/
theorem mem_neumannZeroMeanLaplacian1D_domain_and_eq_of_forall_inner_deriv (a b : ℝ) (hab : a < b)
    (v : ((neumannZeroMeanLaplacian1D a b hab).rpow
      (isSelfAdjoint_neumannZeroMeanLaplacian1D a b hab)
      (isNonnegative_neumannZeroMeanLaplacian1D a b hab) (1 / 2)).domain)
    (g : intervalZeroMeanL2 a b hab)
    (hvar : ∀ ψ : ((neumannZeroMeanLaplacian1D a b hab).rpow
        (isSelfAdjoint_neumannZeroMeanLaplacian1D a b hab)
        (isNonnegative_neumannZeroMeanLaplacian1D a b hab) (1 / 2)).domain,
      ⟪neumannZeroMeanDeriv1D a b hab ψ, neumannZeroMeanDeriv1D a b hab v⟫_ℂ =
        ⟪(ψ : intervalZeroMeanL2 a b hab), g⟫_ℂ) :
    ∃ hv : (v : intervalZeroMeanL2 a b hab) ∈ (neumannZeroMeanLaplacian1D a b hab).domain,
      neumannZeroMeanLaplacian1D a b hab ⟨(v : intervalZeroMeanL2 a b hab), hv⟩ = g := by
  have hmode (n : ℕ) :
      (intervalEigenvalue a b n : ℂ) *
          ⟪intervalCosineZeroMeanBasis a b hab n, (v : intervalZeroMeanL2 a b hab)⟫_ℂ =
        ⟪intervalCosineZeroMeanBasis a b hab n, g⟫_ℂ := by
    have hen : intervalCosineZeroMeanBasis a b hab n ∈ ((neumannZeroMeanLaplacian1D a b hab).rpow
        (isSelfAdjoint_neumannZeroMeanLaplacian1D a b hab)
        (isNonnegative_neumannZeroMeanLaplacian1D a b hab) (1 / 2)).domain :=
      _root_.LinearPMap.rpow_eigenbasis_mem_domain
        (isSelfAdjoint_neumannZeroMeanLaplacian1D a b hab)
        (isNonnegative_neumannZeroMeanLaplacian1D a b hab)
        (intervalCosineZeroMeanBasis a b hab) (neumann_eigenbasis_spec a b hab) (1 / 2) n
    have htest := hvar ⟨intervalCosineZeroMeanBasis a b hab n, hen⟩
    rw [inner_neumannZeroMeanDeriv1D,
      _root_.LinearPMap.rpow_eigenbasis_apply
        (isSelfAdjoint_neumannZeroMeanLaplacian1D a b hab)
        (isNonnegative_neumannZeroMeanLaplacian1D a b hab)
        (intervalCosineZeroMeanBasis a b hab) (neumann_eigenbasis_spec a b hab) (1 / 2) n,
      inner_smul_left, Complex.conj_ofReal,
      _root_.LinearPMap.inner_eigenbasis_rpow_apply
        (isSelfAdjoint_neumannZeroMeanLaplacian1D a b hab)
        (isNonnegative_neumannZeroMeanLaplacian1D a b hab)
        (intervalCosineZeroMeanBasis a b hab) (neumann_eigenbasis_spec a b hab),
      ← mul_assoc, ← Complex.ofReal_mul, intervalEigenvalue_rpow_half hab n,
      ← sq, ← intervalEigenvalue_apply] at htest
    exact htest
  have hsum_g : Summable fun n : ℕ ↦ ‖⟪intervalCosineZeroMeanBasis a b hab n, g⟫_ℂ‖ ^ 2 :=
    (intervalCosineZeroMeanBasis a b hab).summable_norm_inner_sq g
  have hv1 : (v : intervalZeroMeanL2 a b hab) ∈ ((neumannZeroMeanLaplacian1D a b hab).rpow
      (isSelfAdjoint_neumannZeroMeanLaplacian1D a b hab)
      (isNonnegative_neumannZeroMeanLaplacian1D a b hab) 1).domain := by
    rw [_root_.LinearPMap.mem_rpow_domain_iff_summable_of_hilbertBasis
      (isSelfAdjoint_neumannZeroMeanLaplacian1D a b hab)
      (isNonnegative_neumannZeroMeanLaplacian1D a b hab)
      (intervalCosineZeroMeanBasis a b hab) (neumann_eigenbasis_spec a b hab)]
    refine hsum_g.congr fun n ↦ ?_
    rw [← hmode n, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (intervalEigenvalue_pos hab n).le, mul_pow, Real.rpow_one]
  have hv : (v : intervalZeroMeanL2 a b hab) ∈ (neumannZeroMeanLaplacian1D a b hab).domain := by
    have h1 := _root_.LinearPMap.rpow_one
      (isSelfAdjoint_neumannZeroMeanLaplacian1D a b hab)
      (isNonnegative_neumannZeroMeanLaplacian1D a b hab)
    exact (_root_.LinearPMap.ext_iff.mp h1).1 ▸ hv1
  refine ⟨hv, (intervalCosineZeroMeanBasis a b hab).repr.injective ?_⟩
  ext n
  rw [intervalCosineZeroMeanBasis_repr_neumannZeroMeanLaplacian1D,
    (intervalCosineZeroMeanBasis a b hab).repr_apply_apply,
    (intervalCosineZeroMeanBasis a b hab).repr_apply_apply, hmode n]

private lemma projection_rpow_mem_domain {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {B : H →ₗ.[ℂ] H} (hB : IsSelfAdjoint B)
    (hB_nn : B.IsNonnegative) (e : HilbertBasis ℕ ℂ H) {Λ : ℕ → ℝ}
    (he : ∀ n, ∃ h : e n ∈ B.domain, B ⟨e n, h⟩ = (Λ n : ℂ) • e n)
    (p : ℝ) (x : H) (s : Finset ℕ) :
    e.projection s x ∈ (B.rpow hB hB_nn p).domain := by
  rw [e.projection_eq_sum]
  exact Submodule.sum_mem _ fun n _ ↦ Submodule.smul_mem _ _
    (_root_.LinearPMap.rpow_eigenbasis_mem_domain hB hB_nn e he p n)

/-- Finite sine Fourier truncations of `u` belong to every `dom(A^p)`. -/
theorem sineFourierTrunc_mem_rpow_domain (a b : ℝ) (hab : a < b) (p : ℝ) (u : intervalL2 a b)
    (N : ℕ) :
    (intervalSineBasis a b hab).projection (Finset.range N) u ∈
      ((dirichletLaplacian1D a b hab).rpow
        (isSelfAdjoint_dirichletLaplacian1D a b hab)
        (isNonnegative_dirichletLaplacian1D a b hab) p).domain :=
  projection_rpow_mem_domain
    (isSelfAdjoint_dirichletLaplacian1D a b hab)
    (isNonnegative_dirichletLaplacian1D a b hab)
    (intervalSineBasis a b hab) (dirichlet_eigenbasis_spec a b hab) p u (Finset.range N)

/-- Finite cosine Fourier truncations of `v` belong to every `dom(A_*^p)`. -/
theorem cosineFourierTrunc_mem_rpow_domain (a b : ℝ) (hab : a < b) (p : ℝ)
    (v : intervalZeroMeanL2 a b hab) (N : ℕ) :
    (intervalCosineZeroMeanBasis a b hab).projection (Finset.range N) v ∈
      ((neumannZeroMeanLaplacian1D a b hab).rpow
        (isSelfAdjoint_neumannZeroMeanLaplacian1D a b hab)
        (isNonnegative_neumannZeroMeanLaplacian1D a b hab) p).domain :=
  projection_rpow_mem_domain
    (isSelfAdjoint_neumannZeroMeanLaplacian1D a b hab)
    (isNonnegative_neumannZeroMeanLaplacian1D a b hab)
    (intervalCosineZeroMeanBasis a b hab) (neumann_eigenbasis_spec a b hab) p v (Finset.range N)

private lemma tendsto_projection_rpow {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {B : H →ₗ.[ℂ] H} (hB : IsSelfAdjoint B)
    (hB_nn : B.IsNonnegative) (e : HilbertBasis ℕ ℂ H) {Λ : ℕ → ℝ}
    (he : ∀ n, ∃ h : e n ∈ B.domain, B ⟨e n, h⟩ = (Λ n : ℂ) • e n)
    (p : ℝ) (x : (B.rpow hB hB_nn p).domain) :
    Tendsto (fun N : ℕ ↦
        B.rpow hB hB_nn p ⟨e.projection (Finset.range N) (x : H),
          projection_rpow_mem_domain hB hB_nn e he p (x : H) (Finset.range N)⟩)
      atTop (𝓝 (B.rpow hB hB_nn p x)) := by
  have he_map (N : ℕ) :
      B.rpow hB hB_nn p ⟨e.projection (Finset.range N) (x : H),
        projection_rpow_mem_domain hB hB_nn e he p (x : H) (Finset.range N)⟩ =
      e.projection (Finset.range N) (B.rpow hB hB_nn p x) := by
    apply e.repr.injective
    ext k
    rw [e.repr_apply_apply, e.repr_apply_apply,
      _root_.LinearPMap.inner_eigenbasis_rpow_apply hB hB_nn e he,
      e.inner_projection_right, e.inner_projection_right]
    by_cases hk : k ∈ (Finset.range N : Set ℕ)
    · simp only [Set.indicator_of_mem hk,
        _root_.LinearPMap.inner_eigenbasis_rpow_apply hB hB_nn e he]
    · simp only [Set.indicator_of_notMem hk, mul_zero]
  simp_rw [he_map, e.projection_eq_sum, ← e.repr_apply_apply]
  exact (e.hasSum_repr (B.rpow hB hB_nn p x)).tendsto_sum_nat

/-- For `u ∈ dom(A^{1/2})`, finite sine Fourier truncations converge to `u` both in `L²` and in
`A^{1/2}`-norm (hence `∂_x (P_N u) → ∂_x u`). -/
theorem tendsto_sineFourierTrunc_rpow_half (a b : ℝ) (hab : a < b)
    (u : ((dirichletLaplacian1D a b hab).rpow
      (isSelfAdjoint_dirichletLaplacian1D a b hab)
      (isNonnegative_dirichletLaplacian1D a b hab) (1 / 2)).domain) :
    Tendsto (fun N : ℕ ↦
          (intervalSineBasis a b hab).projection (Finset.range N) (u : intervalL2 a b))
        atTop (𝓝 (u : intervalL2 a b)) ∧
      Tendsto (fun N : ℕ ↦
          (dirichletLaplacian1D a b hab).rpow
            (isSelfAdjoint_dirichletLaplacian1D a b hab)
            (isNonnegative_dirichletLaplacian1D a b hab) (1 / 2)
            ⟨(intervalSineBasis a b hab).projection (Finset.range N) (u : intervalL2 a b),
              sineFourierTrunc_mem_rpow_domain a b hab (1 / 2) (u : intervalL2 a b) N⟩)
        atTop
        (𝓝 ((dirichletLaplacian1D a b hab).rpow
          (isSelfAdjoint_dirichletLaplacian1D a b hab)
          (isNonnegative_dirichletLaplacian1D a b hab) (1 / 2) u)) :=
  ⟨by
    simp_rw [(intervalSineBasis a b hab).projection_eq_sum,
      ← (intervalSineBasis a b hab).repr_apply_apply]
    exact ((intervalSineBasis a b hab).hasSum_repr (u : intervalL2 a b)).tendsto_sum_nat,
    tendsto_projection_rpow
      (isSelfAdjoint_dirichletLaplacian1D a b hab)
      (isNonnegative_dirichletLaplacian1D a b hab)
      (intervalSineBasis a b hab) (dirichlet_eigenbasis_spec a b hab) (1 / 2) u⟩

/-- For `v ∈ dom(A_*^{1/2})`, finite cosine Fourier truncations converge to `v` both in `L²_*` and
in `A_*^{1/2}`-norm (hence `∂_x (P_N v) → ∂_x v`). -/
theorem tendsto_cosineFourierTrunc_rpow_half (a b : ℝ) (hab : a < b)
    (v : ((neumannZeroMeanLaplacian1D a b hab).rpow
      (isSelfAdjoint_neumannZeroMeanLaplacian1D a b hab)
      (isNonnegative_neumannZeroMeanLaplacian1D a b hab) (1 / 2)).domain) :
    Tendsto (fun N : ℕ ↦
          (intervalCosineZeroMeanBasis a b hab).projection (Finset.range N)
            (v : intervalZeroMeanL2 a b hab))
        atTop (𝓝 (v : intervalZeroMeanL2 a b hab)) ∧
      Tendsto (fun N : ℕ ↦
          (neumannZeroMeanLaplacian1D a b hab).rpow
            (isSelfAdjoint_neumannZeroMeanLaplacian1D a b hab)
            (isNonnegative_neumannZeroMeanLaplacian1D a b hab) (1 / 2)
            ⟨(intervalCosineZeroMeanBasis a b hab).projection (Finset.range N)
                (v : intervalZeroMeanL2 a b hab),
              cosineFourierTrunc_mem_rpow_domain a b hab (1 / 2)
                (v : intervalZeroMeanL2 a b hab) N⟩)
        atTop
        (𝓝 ((neumannZeroMeanLaplacian1D a b hab).rpow
          (isSelfAdjoint_neumannZeroMeanLaplacian1D a b hab)
          (isNonnegative_neumannZeroMeanLaplacian1D a b hab) (1 / 2) v)) :=
  ⟨by
    simp_rw [(intervalCosineZeroMeanBasis a b hab).projection_eq_sum,
      ← (intervalCosineZeroMeanBasis a b hab).repr_apply_apply]
    exact ((intervalCosineZeroMeanBasis a b hab).hasSum_repr
      (v : intervalZeroMeanL2 a b hab)).tendsto_sum_nat,
    tendsto_projection_rpow
      (isSelfAdjoint_neumannZeroMeanLaplacian1D a b hab)
      (isNonnegative_neumannZeroMeanLaplacian1D a b hab)
      (intervalCosineZeroMeanBasis a b hab) (neumann_eigenbasis_spec a b hab) (1 / 2) v⟩

end EllipticAndDensity

/-! ### 3. Concrete `(0, π)` Derivative and Non-Domain Witnesses -/

section Witnesses

/-- Positive `(0, π)` derivative and fractional-norm witness:
`∂_x (e_0) = e_0^*`, `∂_x (e_0^*) = -e_0`, and the constant function `1` is outside
$\mathrm{dom}(A^{1/2})$. -/
theorem intervalLaplacian_deriv_zero_pi_witness :
    let hpi : (0 : ℝ) < Real.pi := Real.pi_pos
    let A := dirichletLaplacian1D 0 Real.pi hpi
    let Astar := neumannZeroMeanLaplacian1D 0 Real.pi hpi
    let hA := isSelfAdjoint_dirichletLaplacian1D 0 Real.pi hpi
    let hAnn := isNonnegative_dirichletLaplacian1D 0 Real.pi hpi
    let hAs := isSelfAdjoint_neumannZeroMeanLaplacian1D 0 Real.pi hpi
    let hAsnn := isNonnegative_neumannZeroMeanLaplacian1D 0 Real.pi hpi
    let e₀ := intervalSineBasis 0 Real.pi hpi 0
    let c₀ := intervalCosineZeroMeanBasis 0 Real.pi hpi 0
    ∃ (he₀ : e₀ ∈ (A.rpow hA hAnn (1 / 2)).domain)
      (hc₀ : c₀ ∈ (Astar.rpow hAs hAsnn (1 / 2)).domain),
      dirichletDeriv1D 0 Real.pi hpi ⟨e₀, he₀⟩ = c₀ ∧
      neumannZeroMeanDeriv1D 0 Real.pi hpi ⟨c₀, hc₀⟩ = -e₀ ∧
      ‖dirichletDeriv1D 0 Real.pi hpi ⟨e₀, he₀⟩‖ = 1 ∧
      toIntervalL2 (fun _ ↦ (1 : ℂ))
        (TauCeti.isInL2Interval_of_continuousOn continuousOn_const) ∉
        (A.rpow hA hAnn (1 / 2)).domain := by
  intro hpi A Astar hA hAnn hAs hAsnn e₀ c₀
  have he₀ : e₀ ∈ (A.rpow hA hAnn (1 / 2)).domain :=
    _root_.LinearPMap.rpow_eigenbasis_mem_domain hA hAnn (intervalSineBasis 0 Real.pi hpi)
      (dirichlet_eigenbasis_spec 0 Real.pi hpi) (1 / 2) 0
  have hc₀ : c₀ ∈ (Astar.rpow hAs hAsnn (1 / 2)).domain :=
    _root_.LinearPMap.rpow_eigenbasis_mem_domain hAs hAsnn
      (intervalCosineZeroMeanBasis 0 Real.pi hpi) (neumann_eigenbasis_spec 0 Real.pi hpi) (1 / 2) 0
  have hd : dirichletDeriv1D 0 Real.pi hpi ⟨e₀, he₀⟩ = c₀ := by
    have h := dirichletDeriv1D_intervalSineBasis 0 Real.pi hpi 0
    have hfreq : intervalFreq 0 Real.pi 0 = 1 := by
      simp [intervalFreq_apply, Real.pi_pos.ne']
    rw [hfreq, Complex.ofReal_one, one_smul] at h
    exact h
  have hnc : neumannZeroMeanDeriv1D 0 Real.pi hpi ⟨c₀, hc₀⟩ = -e₀ := by
    have h := neumannZeroMeanDeriv1D_intervalCosineZeroMeanBasis 0 Real.pi hpi 0
    have hfreq : intervalFreq 0 Real.pi 0 = 1 := by
      simp [intervalFreq_apply, Real.pi_pos.ne']
    rw [hfreq, Complex.ofReal_one, neg_one_smul] at h
    exact h
  have h1_not : toIntervalL2 (fun _ ↦ (1 : ℂ))
      (TauCeti.isInL2Interval_of_continuousOn continuousOn_const) ∉
      (A.rpow hA hAnn (1 / 2)).domain := by
    rw [mem_rpow_half_dirichletLaplacian1D_domain_iff_isInH1ZeroInterval]
    rintro ⟨rep, hrep, hae⟩
    have heq : EqOn rep (fun _ : ℝ ↦ (1 : ℂ)) (Icc 0 Real.pi) :=
      eqOn_Icc_of_ae_eq_Ioo hpi hrep.isInH1Interval.continuousOn continuousOn_const
        ((coeFn_toIntervalL2_ae _).symm.trans hae).symm
    have hval := heq ⟨le_rfl, hpi.le⟩
    rw [hrep.left_eq_zero] at hval
    exact zero_ne_one hval
  exact ⟨he₀, hc₀, hd, hnc,
    by rw [hd]; exact (intervalCosineZeroMeanBasis 0 Real.pi hpi).orthonormal.1 0, h1_not⟩

end Witnesses

end IntervalLaplacian

end
end

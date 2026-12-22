module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
public import TauCeti.Analysis.Distribution.SchwartzSpace.Gaussian

import PaperLib.Analysis.Fourier.Uncertainty.Heisenberg
import PaperLib.Analysis.Fourier.Uncertainty.MellinPolar
import TauCeti.Analysis.Distribution.SchwartzSpace.Fourier
import TauCeti.Analysis.SpecialFunctions.Gamma.Conjugation
import TauCeti.Analysis.SpecialFunctions.Gamma.GaussSeries

/-!
# Beckner's Sharp 2D Logarithmic Uncertainty Principle

This module establishes Beckner's (1995) sharp two-dimensional logarithmic uncertainty principle
for complex-valued Schwartz functions on `EuclideanSpace ℝ (Fin 2)` under standard Lean axioms,
via log-polar
angular mode decomposition (`PaperLib.Analysis.Fourier.Uncertainty.MellinPolar`),
one-dimensional Mellin–Plancherel identities, harmonic-polynomial Gaussian subordination, and
Gauss' series monotonicity for the real part of the complex digamma function.

## Main declarations

* `Complex.re_digamma_one_half`, `Real.deriv_Gamma_div_Gamma_one_half`,
  `Real.deriv_Gamma_div_Gamma_one_half_eq`, `Complex.re_digamma_ge_re_digamma_one_half`:
  explicit evaluation of `ψ(1 / 2)` and vertical-half-plane monotonicity
  `Re ψ(a + i b) ≥ Re ψ(1 / 2)` for `a ≥ 1 / 2`.
* `SchwartzMap.beckner_logarithmic_uncertainty_finTwo_digamma`,
  `SchwartzMap.beckner_logarithmic_uncertainty_finTwo`:
  Beckner's sharp 2D logarithmic uncertainty inequality
  `(Γ'(1 / 2) / Γ(1 / 2) - log π) ∫ ‖f‖² ≤ ∫ log ‖x‖ ‖f(x)‖² + ∫ log ‖ξ‖ ‖𝓕 f(ξ)‖²`.
* `SchwartzMap.integral_log_norm_mul_norm_gaussian_pi_sq_finTwo`,
  `SchwartzMap.beckner_log_gaussian_eval`, `SchwartzMap.beckner_log_gaussian_lt_at_one`:
  exact evaluation for the self-dual Gaussian `x ↦ exp (-π ‖x‖²)` and witness that the
  constant `Γ'(1) / Γ(1) - log π` fails.
-/

public section

noncomputable section

open MeasureTheory Filter Set Topology
open scoped Real ENNReal FourierTransform SchwartzMap RealInnerProductSpace LineDeriv

/-! ### Section 1: Digamma real-part monotonicity -/

namespace Complex

private lemma nonpole_of_re_pos {s : ℂ} (hs : 0 < s.re) : ∀ m : ℕ, s ≠ -(m : ℂ) := by
  intro m hm
  have h := congrArg Complex.re hm
  simp only [neg_re, natCast_re] at h
  linarith [Nat.cast_nonneg (α := ℝ) m]

/-- Explicit real part of the complex digamma function at `1 / 2`:
`(Complex.digamma (1 / 2)).re = -2 * Real.log 2 - Real.eulerMascheroniConstant`. -/
theorem re_digamma_one_half :
    (digamma (1 / 2)).re = -2 * Real.log 2 - Real.eulerMascheroniConstant := by
  rw [digamma_one_half]
  simp [Complex.log_re]

/-- Monotonicity of the real part of complex digamma in the half-plane `Re s ≥ 1 / 2`:
for all `a, b : ℝ` with `1 / 2 ≤ a`, `(digamma (1 / 2)).re ≤ (digamma (a + b * I)).re`. -/
theorem re_digamma_ge_re_digamma_one_half {a b : ℝ} (ha : 1 / 2 ≤ a) :
    (digamma (1 / 2)).re ≤ (digamma ((a : ℂ) + (b : ℂ) * I)).re := by
  set s : ℂ := (a : ℂ) + (b : ℂ) * I
  have hs_re : s.re = a := by simp [s]
  have hs_im : s.im = b := by simp [s]
  have hs_pos : 0 < s.re := by linarith
  have hhalf_pos : (0 : ℝ) < (1 / 2 : ℂ).re := by norm_num
  have hsum_s : Summable (fun n : ℕ ↦ (1 / ((n : ℂ) + 1) - 1 / (s + n)).re) :=
    Complex.reCLM.summable (summable_gaussSeries s)
  have hsum_h : Summable (fun n : ℕ ↦ (1 / ((n : ℂ) + 1) - 1 / ((1 / 2 : ℂ) + n)).re) :=
    Complex.reCLM.summable (summable_gaussSeries (1 / 2))
  have hre_s : (digamma s).re = -Real.eulerMascheroniConstant +
      ∑' n : ℕ, (1 / ((n : ℂ) + 1) - 1 / (s + n)).re := by
    rw [digamma_eq_gaussSeries (nonpole_of_re_pos hs_pos), add_re, neg_re, ofReal_re]
    congr 1
    exact Complex.reCLM.map_tsum (summable_gaussSeries s)
  have hre_h : (digamma (1 / 2)).re = -Real.eulerMascheroniConstant +
      ∑' n : ℕ, (1 / ((n : ℂ) + 1) - 1 / ((1 / 2 : ℂ) + n)).re := by
    rw [digamma_eq_gaussSeries (nonpole_of_re_pos hhalf_pos), add_re, neg_re, ofReal_re]
    congr 1
    exact Complex.reCLM.map_tsum (summable_gaussSeries (1 / 2))
  rw [hre_s, hre_h]
  refine add_le_add_right (hsum_h.tsum_le_tsum (fun n ↦ ?_) hsum_s) _
  rw [sub_re, sub_re]
  refine sub_le_sub_left ?_ _
  have hhalf_eq : (1 / ((1 / 2 : ℂ) + (n : ℂ))).re = (1 / 2 + (n : ℝ))⁻¹ := by
    rw [show (1 / 2 : ℂ) + (n : ℂ) = ((1 / 2 + (n : ℝ) : ℝ) : ℂ) by push_cast; ring,
      one_div, ← ofReal_inv, ofReal_re]
  rw [hhalf_eq, one_div, inv_re, normSq_apply, add_re, add_im, natCast_re, natCast_im, hs_re, hs_im,
    add_zero]
  have hn_a : 0 < a + (n : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hn_half : (0 : ℝ) < 1 / 2 + (n : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) n]
  calc (a + (n : ℝ)) / ((a + (n : ℝ)) * (a + (n : ℝ)) + b * b)
      ≤ (a + (n : ℝ)) / ((a + (n : ℝ)) * (a + (n : ℝ))) := by gcongr; nlinarith
    _ = (a + (n : ℝ))⁻¹ := by field_simp
    _ ≤ (1 / 2 + (n : ℝ))⁻¹ := inv_anti₀ hn_half (by linarith)

end Complex

namespace Real

/-- Compatibility between the real Gamma logarithmic derivative at `1 / 2` and
`(Complex.digamma (1 / 2)).re`. -/
theorem deriv_Gamma_div_Gamma_one_half :
    deriv Real.Gamma (1 / 2) / Real.Gamma (1 / 2) = (Complex.digamma (1 / 2)).re := by
  have h := congrArg Complex.re (Complex.digamma_ofReal (x := (1 / 2 : ℝ)))
  rw [Complex.ofReal_re, Real.digamma_def, logDeriv_apply] at h
  simpa using h.symm

/-- Explicit value `deriv Real.Gamma (1 / 2) / Real.Gamma (1 / 2) = -2 * log 2 - γ`. -/
theorem deriv_Gamma_div_Gamma_one_half_eq :
    deriv Real.Gamma (1 / 2) / Real.Gamma (1 / 2) =
      -2 * Real.log 2 - Real.eulerMascheroniConstant := by
  rw [deriv_Gamma_div_Gamma_one_half, Complex.re_digamma_one_half]

end Real

/-! ### Section 2: Harmonic-polynomial Gaussian subordination and Mellin–Fourier intertwining -/

namespace SchwartzMap

private def polyGaussian (m : ℕ) (s : ℝ) {t : ℝ} (ht : 0 < t) :
    𝓢(EuclideanSpace ℝ (Fin 2), ℂ) :=
  smulLeftCLM ℂ (fun x : EuclideanSpace ℝ (Fin 2) ↦ holoCoord s x ^ m)
    (gaussian (V := EuclideanSpace ℝ (Fin 2)) (b := ((π * t : ℝ) : ℂ))
      (by rw [Complex.ofReal_re]; positivity))

private lemma polyGaussian_apply (m : ℕ) (s : ℝ) {t : ℝ} (ht : 0 < t)
    (x : EuclideanSpace ℝ (Fin 2)) :
    polyGaussian m s ht x =
      holoCoord s x ^ m * Complex.exp (-((π * t : ℝ) : ℂ) * (‖x‖ ^ 2 : ℝ)) := by
  rw [polyGaussian, smulLeftCLM_apply_apply (hasTemperateGrowth_holoCoord_pow m s),
    gaussian_apply, smul_eq_mul]
  simp [Complex.ofReal_pow]

private lemma lineDerivOp_polyGaussian_add (m : ℕ) {s : ℝ} (hs : s = 1 ∨ s = -1)
    {t : ℝ} (ht : 0 < t) :
    ∂_{EuclideanSpace.single (0 : Fin 2) (1 : ℝ)} (polyGaussian m s ht) +
        ((s : ℂ) * Complex.I) •
          ∂_{EuclideanSpace.single (1 : Fin 2) (1 : ℝ)} (polyGaussian m s ht) =
      (-(2 * (π : ℂ) * (t : ℂ))) • polyGaussian (m + 1) s ht := by
  let e0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  let e1 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
  let g : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ) :=
    gaussian (V := EuclideanSpace ℝ (Fin 2)) (b := ((π * t : ℝ) : ℂ))
      (by rw [Complex.ofReal_re]; positivity)
  have hderiv_dir (e x : EuclideanSpace ℝ (Fin 2)) (c : ℂ)
      (hc : HasDerivAt (fun r : ℝ ↦ holoCoord s (x + r • e)) c 0) :
      ∂_{e} (polyGaussian m s ht) x =
        ((m : ℂ) * holoCoord s x ^ (m - 1) * c +
          holoCoord s x ^ m * (-(2 * (π * t) * ⟪x, e⟫ : ℝ) : ℂ)) * g x := by
    have hcurve : HasDerivAt (fun r : ℝ ↦ x + r • e) e 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add x
    have hpt0 : x + (0 : ℝ) • e = x := by simp
    have hfderiv : HasFDerivAt (polyGaussian m s ht : EuclideanSpace ℝ (Fin 2) → ℂ)
        (fderiv ℝ (polyGaussian m s ht : EuclideanSpace ℝ (Fin 2) → ℂ) x) (x + (0 : ℝ) • e) := by
      rw [hpt0]
      exact (((polyGaussian m s ht).smooth 1).differentiable one_ne_zero x).hasFDerivAt
    have hd1 : HasDerivAt (fun r : ℝ ↦ polyGaussian m s ht (x + r • e))
        (∂_{e} (polyGaussian m s ht) x) 0 := by
      rw [lineDerivOp_apply_eq_fderiv]; exact hfderiv.comp_hasDerivAt (0 : ℝ) hcurve
    have hpow : HasDerivAt (fun r : ℝ ↦ holoCoord s (x + r • e) ^ m)
        ((m : ℂ) * holoCoord s x ^ (m - 1) * c) 0 := by
      have hg0 : HasDerivAt (fun z : ℂ ↦ z ^ m) ((m : ℂ) * holoCoord s x ^ (m - 1))
          (holoCoord s (x + (0 : ℝ) • e)) := by
        simpa [hpt0] using hasDerivAt_pow m (holoCoord s x)
      exact (hg0.scomp (0 : ℝ) hc).congr_deriv (by rw [smul_eq_mul]; ring)
    have hg_d : HasDerivAt (fun r : ℝ ↦ g (x + r • e))
        ((-(2 * (π * t) * ⟪x, e⟫ : ℝ) : ℂ) * g x) 0 := by
      have hg_f : HasFDerivAt (g : EuclideanSpace ℝ (Fin 2) → ℂ)
          (fderiv ℝ (g : EuclideanSpace ℝ (Fin 2) → ℂ) x) (x + (0 : ℝ) • e) := by
        rw [hpt0]; exact ((g.smooth 1).differentiable one_ne_zero x).hasFDerivAt
      have hdg := hg_f.comp_hasDerivAt (0 : ℝ) hcurve
      rw [← lineDerivOp_apply_eq_fderiv,
        lineDerivOp_gaussian_real_apply (mul_pos Real.pi_pos ht) e x] at hdg
      exact hdg
    have hfun : (fun r : ℝ ↦ polyGaussian m s ht (x + r • e)) =
        fun r : ℝ ↦ holoCoord s (x + r • e) ^ m * g (x + r • e) := by
      ext r; rw [polyGaussian_apply, gaussian_apply]; simp [Complex.ofReal_pow]
    rw [hfun] at hd1
    have huniq := hd1.unique (hpow.mul hg_d)
    rw [hpt0] at huniq; rw [huniq]; ring
  ext x
  simp only [add_apply, smul_apply, smul_eq_mul]
  have hc0 : HasDerivAt (fun r : ℝ ↦ holoCoord s (x + r • e0)) 1 0 := by
    have hfun : (fun r : ℝ ↦ holoCoord s (x + r • e0)) = fun r : ℝ ↦ holoCoord s x + (r : ℂ) := by
      ext r; simp [e0]; ring
    rw [hfun]
    simpa using (Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).const_add (holoCoord s x)
  have hc1 : HasDerivAt (fun r : ℝ ↦ holoCoord s (x + r • e1)) ((s : ℂ) * Complex.I) 0 := by
    have hfun : (fun r : ℝ ↦ holoCoord s (x + r • e1)) =
        fun r : ℝ ↦ holoCoord s x + ((s : ℂ) * Complex.I) * (r : ℂ) := by
      ext r; simp [e1]; ring
    rw [hfun]
    simpa using ((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).const_mul
      ((s : ℂ) * Complex.I)).const_add (holoCoord s x)
  rw [hderiv_dir e0 x 1 hc0, hderiv_dir e1 x ((s : ℂ) * Complex.I) hc1]
  have hi0 : ⟪x, e0⟫ = x 0 := by rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [e0]
  have hi1 : ⟪x, e1⟫ = x 1 := by rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [e1]
  rw [hi0, hi1, polyGaussian_apply, show g x = Complex.exp (-((π * t : ℝ) : ℂ) * (‖x‖ ^ 2 : ℝ)) by
    simp [g, gaussian_apply, Complex.ofReal_pow]]
  have hsI : ((s : ℂ) * Complex.I) ^ 2 = -1 := by rcases hs with rfl | rfl <;> simp [Complex.I_sq]
  have hps : holoCoord s x ^ (m + 1) = holoCoord s x ^ m * holoCoord s x := pow_succ _ _
  rw [hps]
  push_cast
  simp only [holoCoord_apply]
  linear_combination ((m : ℂ) * ((x 0 : ℂ) + (s : ℂ) * Complex.I * (x 1 : ℂ)) ^ (m - 1) *
    Complex.exp (-((π : ℂ) * (t : ℂ)) * (‖x‖ : ℂ) ^ 2)) * hsI

private lemma fourier_polyGaussian_apply (m : ℕ) {s : ℝ} (hs : s = 1 ∨ s = -1)
    {t : ℝ} (ht : 0 < t) (ξ : EuclideanSpace ℝ (Fin 2)) :
    𝓕 (polyGaussian m s ht) ξ =
      (-Complex.I) ^ m * ((t : ℂ)⁻¹ ^ (m + 1)) * holoCoord s ξ ^ m *
        Complex.exp (-((π / t : ℝ) : ℂ) * (‖ξ‖ ^ 2 : ℝ)) := by
  induction m with
  | zero =>
    have h0 : polyGaussian 0 s ht =
        gaussian (V := EuclideanSpace ℝ (Fin 2)) (b := ((π * t : ℝ) : ℂ))
          (by rw [Complex.ofReal_re]; positivity) := by
      ext x; rw [polyGaussian_apply, pow_zero, one_mul, gaussian_apply]; simp [Complex.ofReal_pow]
    rw [h0, fourier_gaussian_real_apply (mul_pos Real.pi_pos ht) ξ, gaussian_apply]
    have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := by simp
    have hdiv : π / (π * t) = t⁻¹ := by field_simp [Real.pi_ne_zero, ht.ne']
    have hdiv2 : π ^ 2 / (π * t) = π / t := by field_simp [Real.pi_ne_zero, ht.ne']
    rw [hfin, hdiv, hdiv2]; simp [Complex.ofReal_pow]
  | succ m ih =>
    have hD := congrArg (fun u : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ) ↦ 𝓕 u ξ)
      (lineDerivOp_polyGaussian_add m hs ht)
    rw [FourierAdd.fourier_add, FourierSMul.fourier_smul, FourierSMul.fourier_smul,
      add_apply, smul_apply, smul_apply, fourier_lineDerivOp_apply, fourier_lineDerivOp_apply] at hD
    have hi0 : ⟪ξ, EuclideanSpace.single (0 : Fin 2) (1 : ℝ)⟫ = ξ 0 := by
      rw [PiLp.inner_apply, Fin.sum_univ_two]; simp
    have hi1 : ⟪ξ, EuclideanSpace.single (1 : Fin 2) (1 : ℝ)⟫ = ξ 1 := by
      rw [PiLp.inner_apply, Fin.sum_univ_two]; simp
    rw [hi0, hi1] at hD
    simp only [smul_eq_mul] at hD
    have hne : (-(2 * (π : ℂ) * (t : ℂ))) ≠ 0 :=
      neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero two_ne_zero
        (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) (Complex.ofReal_ne_zero.mpr ht.ne'))
    apply mul_left_cancel₀ hne
    rw [← hD, ih]
    simp only [holoCoord_apply, pow_succ]
    have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
    field_simp [htC]

private lemma integrable_gamma_real_scaled {r c : ℝ} (hr : 0 < r) (hc : 0 < c) :
    IntegrableOn (fun t : ℝ ↦ t ^ (r - 1) * Real.exp (-(c * t))) (Ioi (0 : ℝ)) volume ∧
      ∫ t in Ioi (0 : ℝ), t ^ (r - 1) * Real.exp (-(c * t)) = c ^ (-r) * Real.Gamma r := by
  have hcomp := (integrableOn_Ioi_comp_mul_left_iff
    (f := fun v : ℝ ↦ Real.exp (-v) * v ^ (r - 1)) 0 hc).mpr
    (by simpa using Real.GammaIntegral_convergent hr)
  have hcongr (t : ℝ) (ht : t ∈ Ioi (0 : ℝ)) :
      c ^ (-(r - 1)) * (Real.exp (-(c * t)) * (c * t) ^ (r - 1)) =
        t ^ (r - 1) * Real.exp (-(c * t)) := by
    have ht0 : 0 < t := ht
    rw [Real.mul_rpow hc.le ht0.le]
    have hcan : c ^ (-(r - 1)) * c ^ (r - 1) = 1 := by
      rw [← Real.rpow_add hc, neg_add_cancel, Real.rpow_zero]
    calc c ^ (-(r - 1)) * (Real.exp (-(c * t)) * (c ^ (r - 1) * t ^ (r - 1)))
        = (c ^ (-(r - 1)) * c ^ (r - 1)) * (t ^ (r - 1) * Real.exp (-(c * t))) := by ring
      _ = _ := by rw [hcan, one_mul]
  have hint : IntegrableOn (fun t : ℝ ↦ t ^ (r - 1) * Real.exp (-(c * t))) (Ioi 0) volume :=
    IntegrableOn.congr_fun (hcomp.const_mul (c ^ (-(r - 1)))) hcongr measurableSet_Ioi
  refine ⟨hint, ?_⟩
  rw [← setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul,
    integral_comp_mul_left_Ioi (fun v : ℝ ↦ Real.exp (-v) * v ^ (r - 1)) 0 hc,
    mul_zero, smul_eq_mul, ← Real.Gamma_eq_integral hr, ← mul_assoc, ← Real.rpow_neg_one,
    ← Real.rpow_add hc, show -(r - 1) + -1 = -r by ring]

private lemma integrable_gamma_real_inv_scaled {r c : ℝ} (hr : 0 < r) (hc : 0 < c) :
    IntegrableOn (fun t : ℝ ↦ t ^ (-r - 1) * Real.exp (-(c / t))) (Ioi (0 : ℝ)) volume ∧
      ∫ t in Ioi (0 : ℝ), t ^ (-r - 1) * Real.exp (-(c / t)) = c ^ (-r) * Real.Gamma r := by
  have hsub_eq (w : ℝ) (hw : w ∈ Ioi (0 : ℝ)) :
      (|(-1 : ℝ) * w ^ (-1 - 1 : ℝ)|) •
        ((w ^ (-1 : ℝ)) ^ (-r - 1) * Real.exp (-(c / w ^ (-1 : ℝ)))) =
        w ^ (r - 1) * Real.exp (-(c * w)) := by
    have hw0 : 0 < w := hw
    rw [abs_mul, abs_neg, abs_one, one_mul, abs_of_pos (Real.rpow_pos_of_pos hw0 _), smul_eq_mul,
      ← Real.rpow_mul hw0.le, show (-1 : ℝ) * (-r - 1) = r + 1 by ring, ← mul_assoc,
      ← Real.rpow_add hw0, show (-1 - 1 : ℝ) + (r + 1) = r - 1 by ring, Real.rpow_neg_one,
      div_inv_eq_mul]
  have himg : (fun w : ℝ ↦ w ^ (-1 : ℝ)) '' Ioi (0 : ℝ) = Ioi (0 : ℝ) := by
    ext t; simp only [mem_image, mem_Ioi]; constructor
    · rintro ⟨w, hw, rfl⟩; exact Real.rpow_pos_of_pos hw _
    · intro ht; exact ⟨t⁻¹, inv_pos.mpr ht, by rw [Real.rpow_neg_one, inv_inv]⟩
  have hbase := integrable_gamma_real_scaled hr hc
  have hint : IntegrableOn (fun t : ℝ ↦ t ^ (-r - 1) * Real.exp (-(c / t))) (Ioi 0) volume := by
    rw [← himg]
    refine (integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi
      (fun w hw ↦ (Real.hasDerivAt_rpow_const (Or.inl (mem_Ioi.mp hw).ne')).hasDerivWithinAt)
      ((Real.rpow_left_injOn (by norm_num : (-1 : ℝ) ≠ 0)).mono
        (fun w hw ↦ le_of_lt (mem_Ioi.mp hw))) _).mpr ?_
    exact hbase.1.congr_fun (fun w hw ↦ (hsub_eq w hw).symm) measurableSet_Ioi
  refine ⟨hint, ?_⟩
  rw [← integral_comp_rpow_Ioi
    (fun t : ℝ ↦ t ^ (-r - 1) * Real.exp (-(c / t))) (p := (-1 : ℝ)) (by norm_num), ← hbase.2]
  refine setIntegral_congr_fun measurableSet_Ioi fun w hw ↦ ?_
  have hw0 : 0 < w := hw
  have h1 := hsub_eq w hw
  rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hw0 _)] at h1
  exact h1

private lemma gamma_integral_scaled {a : ℂ} (ha : 0 < a.re) {c : ℝ} (hc : 0 < c) :
    ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (a - 1) * Complex.exp (-((c * t : ℝ) : ℂ)) =
      (c : ℂ) ^ (-a) * Complex.Gamma a := by
  have hG : Complex.Gamma a = ∫ v in Ioi (0 : ℝ), (Real.exp (-v) : ℂ) * (v : ℂ) ^ (a - 1) := by
    rw [Complex.Gamma_eq_integral ha, Complex.GammaIntegral]
  have hscale := integral_comp_mul_left_Ioi
    (fun v : ℝ ↦ (Real.exp (-v) : ℂ) * (v : ℂ) ^ (a - 1)) 0 hc
  rw [mul_zero, ← hG, Complex.real_smul] at hscale
  have hpull : (∫ t in Ioi (0 : ℝ), (Real.exp (-(c * t)) : ℂ) * ((c * t : ℝ) : ℂ) ^ (a - 1)) =
      (c : ℂ) ^ (a - 1) *
        ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (a - 1) * Complex.exp (-((c * t : ℝ) : ℂ)) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    rw [Complex.ofReal_mul, Complex.ofReal_mul_cpow hc.le,
      Complex.ofReal_exp, Complex.ofReal_neg, Complex.ofReal_mul]
    ring
  rw [hpull] at hscale
  have hcne : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc.ne'
  apply mul_left_cancel₀ (Complex.cpow_ne_zero_iff.mpr (Or.inl hcne) : (c : ℂ) ^ (a - 1) ≠ 0)
  rw [hscale, ← mul_assoc]
  congr 1
  rw [← Complex.cpow_add _ _ hcne, show a - 1 + -a = (-1 : ℂ) by ring,
    Complex.cpow_neg_one, Complex.ofReal_inv]

private lemma gamma_integral_inv_scaled {b : ℂ} (hb : 0 < b.re) {c : ℝ} (hc : 0 < c) :
    ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (-b - 1) * Complex.exp (-((c / t : ℝ) : ℂ)) =
      (c : ℂ) ^ (-b) * Complex.Gamma b := by
  have hsub := (integral_comp_rpow_Ioi
    (fun t : ℝ ↦ (t : ℂ) ^ (-b - 1) * Complex.exp (-((c / t : ℝ) : ℂ)))
    (p := (-1 : ℝ)) (by norm_num)).symm
  rw [hsub, ← gamma_integral_scaled hb hc]
  refine setIntegral_congr_fun measurableSet_Ioi fun w hw ↦ ?_
  have hw0 : 0 < w := hw
  rw [abs_neg, abs_one, one_mul, Complex.real_smul, Real.rpow_neg_one, div_inv_eq_mul]
  have hw_ne : (w : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hw0.ne'
  have hw2 : ((w ^ (-1 - 1 : ℝ) : ℝ) : ℂ) = (w : ℂ) ^ (-2 : ℂ) := by
    rw [show (-1 - 1 : ℝ) = (-2 : ℝ) by norm_num, Complex.ofReal_cpow hw0.le]; norm_num
  have hwinv : ((w⁻¹ : ℝ) : ℂ) ^ (-b - 1) = (w : ℂ) ^ (b + 1) := by
    rw [Complex.ofReal_inv, Complex.cpow_def_of_ne_zero (inv_ne_zero hw_ne),
      Complex.cpow_def_of_ne_zero hw_ne, ← Complex.ofReal_inv,
      ← Complex.ofReal_log (inv_nonneg.mpr hw0.le), Real.log_inv, Complex.ofReal_neg,
      Complex.ofReal_log hw0.le]
    congr 1; ring
  rw [hw2, hwinv, ← mul_assoc, ← Complex.cpow_add _ _ hw_ne,
    show (-2 : ℂ) + (b + 1) = b - 1 by ring]

private def becknerPhase (m : ℕ) (τ : ℝ) : ℂ :=
  (-Complex.I) ^ m * (π : ℂ) ^ (-Complex.I * (τ : ℂ)) *
    Complex.Gamma (((m + 1 : ℂ) + Complex.I * (τ : ℂ)) / 2) /
    Complex.Gamma (((m + 1 : ℂ) - Complex.I * (τ : ℂ)) / 2)

private lemma rpow_pi_norm_sq_cancel {m : ℕ} {r : ℝ} (hr : r = ((m : ℝ) + 1) / 2)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ 0) :
    ‖x‖ ^ m * (π * ‖x‖ ^ 2) ^ (-r) = π ^ (-r) * ‖x‖⁻¹ := by
  rw [Real.mul_rpow Real.pi_pos.le (sq_nonneg ‖x‖),
    show (‖x‖ ^ 2) ^ (-r) = ‖x‖ ^ (2 * (-r)) by
      rw [← Real.rpow_natCast ‖x‖ 2, ← Real.rpow_mul (norm_nonneg x)]; norm_num,
    show 2 * (-r) = -(m : ℝ) + (-1 : ℝ) by rw [hr]; ring,
    Real.rpow_add (norm_pos_iff.mpr hx), Real.rpow_neg (norm_nonneg x), Real.rpow_natCast,
    Real.rpow_neg_one]
  have hcan : ‖x‖ ^ m * (‖x‖ ^ m)⁻¹ = 1 := mul_inv_cancel₀ (pow_ne_zero m (norm_pos_iff.mpr hx).ne')
  calc ‖x‖ ^ m * (π ^ (-r) * ((‖x‖ ^ m)⁻¹ * ‖x‖⁻¹))
      = (‖x‖ ^ m * (‖x‖ ^ m)⁻¹) * (π ^ (-r) * ‖x‖⁻¹) := by ring
    _ = π ^ (-r) * ‖x‖⁻¹ := by rw [hcan, one_mul]

private lemma integrable_subord_lhs (f : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ)) (m : ℕ) {s : ℝ}
    (hs : s = 1 ∨ s = -1) {a : ℂ} (ha_re : a.re = ((m : ℝ) + 1) / 2) :
    Integrable (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦
      (p.1 : ℂ) ^ (a - 1) * f p.2 * (star (holoCoord s p.2)) ^ m *
        Complex.exp (-((π * p.1 * ‖p.2‖ ^ 2 : ℝ) : ℂ)))
      ((volume.restrict (Ioi (0 : ℝ))).prod volume) := by
  have ha_pos : 0 < a.re := by rw [ha_re]; positivity
  have hmeas : AEStronglyMeasurable (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦
      (p.1 : ℂ) ^ (a - 1) * f p.2 * (star (holoCoord s p.2)) ^ m *
        Complex.exp (-((π * p.1 * ‖p.2‖ ^ 2 : ℝ) : ℂ)))
      ((volume.restrict (Ioi (0 : ℝ))).prod volume) := by
    have h1 : Measurable fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦ (p.1 : ℂ) ^ (a - 1) :=
      (Complex.continuous_ofReal.comp continuous_fst).measurable.pow_const _
    have h2 : Measurable fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦ f p.2 :=
      (f.continuous.comp continuous_snd).measurable
    have h3 : Measurable fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦ (star (holoCoord s p.2)) ^ m :=
      ((Complex.conjCLE.continuous.comp
        ((continuous_holoCoord s).comp continuous_snd)).pow m).measurable
    have h4 : Measurable fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦
        Complex.exp (-((π * p.1 * ‖p.2‖ ^ 2 : ℝ) : ℂ)) := by fun_prop
    exact (((h1.mul h2).mul h3).mul h4).aestronglyMeasurable
  rw [integrable_prod_iff' hmeas]
  have hzero : ({(0 : EuclideanSpace ℝ (Fin 2))} : Set (EuclideanSpace ℝ (Fin 2)))ᶜ ∈
      ae (volume : Measure (EuclideanSpace ℝ (Fin 2))) := by
    rw [mem_ae_iff, compl_compl]; exact measure_singleton 0
  have hx_prop (x : EuclideanSpace ℝ (Fin 2)) (hx : x ≠ 0) :
      Integrable (fun t : ℝ ↦ (t : ℂ) ^ (a - 1) * f x * (star (holoCoord s x)) ^ m *
          Complex.exp (-((π * t * ‖x‖ ^ 2 : ℝ) : ℂ))) (volume.restrict (Ioi (0 : ℝ))) ∧
        ∫ t in Ioi (0 : ℝ), ‖(t : ℂ) ^ (a - 1) * f x * (star (holoCoord s x)) ^ m *
          Complex.exp (-((π * t * ‖x‖ ^ 2 : ℝ) : ℂ))‖ =
          π ^ (-a.re) * Real.Gamma a.re * (‖x‖⁻¹ * ‖f x‖) := by
    have hc : 0 < π * ‖x‖ ^ 2 := mul_pos Real.pi_pos (pow_pos (norm_pos_iff.mpr hx) 2)
    have hbase := integrable_gamma_real_scaled ha_pos hc
    have hnorm (t : ℝ) (ht : 0 < t) :
        ‖(t : ℂ) ^ (a - 1) * f x * (star (holoCoord s x)) ^ m *
          Complex.exp (-((π * t * ‖x‖ ^ 2 : ℝ) : ℂ))‖ =
          (‖f x‖ * ‖x‖ ^ m) * (t ^ (a.re - 1) * Real.exp (-(π * ‖x‖ ^ 2 * t))) := by
      rw [norm_mul, norm_mul, norm_mul, norm_pow, norm_star, norm_holoCoord hs,
        Complex.norm_cpow_eq_rpow_re_of_pos ht, Complex.sub_re, Complex.one_re,
        Complex.norm_exp, Complex.neg_re, Complex.ofReal_re,
        show π * t * ‖x‖ ^ 2 = π * ‖x‖ ^ 2 * t by ring]
      ring
    refine ⟨(hbase.1.const_mul (‖f x‖ * ‖x‖ ^ m)).mono' ?_ ?_, ?_⟩
    · have hm1 : Measurable fun t : ℝ ↦ (t : ℂ) ^ (a - 1) :=
        Complex.continuous_ofReal.measurable.pow_const _
      have hm2 : Measurable fun t : ℝ ↦ Complex.exp (-((π * t * ‖x‖ ^ 2 : ℝ) : ℂ)) := by fun_prop
      exact (((hm1.mul measurable_const).mul measurable_const).mul hm2).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht; rw [hnorm t ht]
    · rw [setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ hnorm t ht, integral_const_mul,
        hbase.2, show ‖f x‖ * ‖x‖ ^ m * ((π * ‖x‖ ^ 2) ^ (-a.re) * Real.Gamma a.re) =
          ‖f x‖ * (‖x‖ ^ m * (π * ‖x‖ ^ 2) ^ (-a.re)) * Real.Gamma a.re by ring,
        rpow_pi_norm_sq_cancel ha_re hx]
      ring
  refine ⟨by filter_upwards [hzero] with x hx; exact (hx_prop x hx).1, ?_⟩
  refine ((integrable_inv_norm_mul_finTwo f).const_mul (π ^ (-a.re) * Real.Gamma a.re)).congr ?_
  filter_upwards [hzero] with x hx; exact (hx_prop x hx).2.symm

private lemma integrable_subord_rhs (f : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ)) (m : ℕ) {s : ℝ}
    (hs : s = 1 ∨ s = -1) {b : ℂ} (hb_re : b.re = ((m : ℝ) + 1) / 2) :
    Integrable (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦
      Complex.I ^ m * (p.1 : ℂ) ^ (-b - 1) * 𝓕 f p.2 * (star (holoCoord s p.2)) ^ m *
        Complex.exp (-((π * ‖p.2‖ ^ 2 / p.1 : ℝ) : ℂ)))
      ((volume.restrict (Ioi (0 : ℝ))).prod volume) := by
  have hb_pos : 0 < b.re := by rw [hb_re]; positivity
  have hmeas : AEStronglyMeasurable (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦
      Complex.I ^ m * (p.1 : ℂ) ^ (-b - 1) * 𝓕 f p.2 * (star (holoCoord s p.2)) ^ m *
        Complex.exp (-((π * ‖p.2‖ ^ 2 / p.1 : ℝ) : ℂ)))
      ((volume.restrict (Ioi (0 : ℝ))).prod volume) := by
    have h1 : Measurable fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦ (p.1 : ℂ) ^ (-b - 1) :=
      (Complex.continuous_ofReal.comp continuous_fst).measurable.pow_const _
    have h2 : Measurable fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦ 𝓕 f p.2 :=
      ((𝓕 f).continuous.comp continuous_snd).measurable
    have h3 : Measurable fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦ (star (holoCoord s p.2)) ^ m :=
      ((Complex.conjCLE.continuous.comp
        ((continuous_holoCoord s).comp continuous_snd)).pow m).measurable
    have h4 : Measurable fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦
        Complex.exp (-((π * ‖p.2‖ ^ 2 / p.1 : ℝ) : ℂ)) :=
      Complex.continuous_exp.measurable.comp
        (Complex.continuous_ofReal.measurable.comp
          ((measurable_const.mul ((continuous_norm.comp continuous_snd).pow 2).measurable).div
            measurable_fst)).neg
    exact ((((measurable_const.mul h1).mul h2).mul h3).mul h4).aestronglyMeasurable
  rw [integrable_prod_iff' hmeas]
  have hzero : ({(0 : EuclideanSpace ℝ (Fin 2))} : Set (EuclideanSpace ℝ (Fin 2)))ᶜ ∈
      ae (volume : Measure (EuclideanSpace ℝ (Fin 2))) := by
    rw [mem_ae_iff, compl_compl]; exact measure_singleton 0
  have hξ_prop (ξ : EuclideanSpace ℝ (Fin 2)) (hξ : ξ ≠ 0) :
      Integrable (fun t : ℝ ↦ Complex.I ^ m * (t : ℂ) ^ (-b - 1) * 𝓕 f ξ *
          (star (holoCoord s ξ)) ^ m * Complex.exp (-((π * ‖ξ‖ ^ 2 / t : ℝ) : ℂ)))
          (volume.restrict (Ioi (0 : ℝ))) ∧
        ∫ t in Ioi (0 : ℝ), ‖Complex.I ^ m * (t : ℂ) ^ (-b - 1) * 𝓕 f ξ *
          (star (holoCoord s ξ)) ^ m * Complex.exp (-((π * ‖ξ‖ ^ 2 / t : ℝ) : ℂ))‖ =
          π ^ (-b.re) * Real.Gamma b.re * (‖ξ‖⁻¹ * ‖𝓕 f ξ‖) := by
    have hc : 0 < π * ‖ξ‖ ^ 2 := mul_pos Real.pi_pos (pow_pos (norm_pos_iff.mpr hξ) 2)
    have hbase := integrable_gamma_real_inv_scaled hb_pos hc
    have hnorm (t : ℝ) (ht : 0 < t) :
        ‖Complex.I ^ m * (t : ℂ) ^ (-b - 1) * 𝓕 f ξ * (star (holoCoord s ξ)) ^ m *
          Complex.exp (-((π * ‖ξ‖ ^ 2 / t : ℝ) : ℂ))‖ =
          (‖𝓕 f ξ‖ * ‖ξ‖ ^ m) * (t ^ (-b.re - 1) * Real.exp (-(π * ‖ξ‖ ^ 2 / t))) := by
      rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_pow, Complex.norm_I, one_pow, one_mul,
        norm_pow, norm_star, norm_holoCoord hs, Complex.norm_cpow_eq_rpow_re_of_pos ht,
        Complex.sub_re, Complex.neg_re, Complex.one_re, Complex.norm_exp, Complex.neg_re,
        Complex.ofReal_re]
      ring
    refine ⟨(hbase.1.const_mul (‖𝓕 f ξ‖ * ‖ξ‖ ^ m)).mono' ?_ ?_, ?_⟩
    · have hm1 : Measurable fun t : ℝ ↦ (t : ℂ) ^ (-b - 1) :=
        Complex.continuous_ofReal.measurable.pow_const _
      have hm2 : Measurable fun t : ℝ ↦ Complex.exp (-((π * ‖ξ‖ ^ 2 / t : ℝ) : ℂ)) :=
        Complex.continuous_exp.measurable.comp
          (Complex.continuous_ofReal.measurable.comp (measurable_const.div measurable_id)).neg
      exact ((((measurable_const.mul hm1).mul measurable_const).mul measurable_const).mul
        hm2).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht; rw [hnorm t ht]
    · rw [setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ hnorm t ht, integral_const_mul,
        hbase.2, show ‖𝓕 f ξ‖ * ‖ξ‖ ^ m * ((π * ‖ξ‖ ^ 2) ^ (-b.re) * Real.Gamma b.re) =
          ‖𝓕 f ξ‖ * (‖ξ‖ ^ m * (π * ‖ξ‖ ^ 2) ^ (-b.re)) * Real.Gamma b.re by ring,
        rpow_pi_norm_sq_cancel hb_re hξ]
      ring
  refine ⟨by filter_upwards [hzero] with ξ hξ; exact (hξ_prop ξ hξ).1, ?_⟩
  refine ((integrable_inv_norm_mul_finTwo (𝓕 f)).const_mul
    (π ^ (-b.re) * Real.Gamma b.re)).congr ?_
  filter_upwards [hzero] with ξ hξ; exact (hξ_prop ξ hξ).2.symm

private lemma mellinMode_fourier_neg (f : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ)) (k : ℤ) (τ : ℝ) :
    mellinMode (𝓕 f) k (-τ) = becknerPhase k.natAbs τ * mellinMode f k τ := by
  let m : ℕ := k.natAbs
  let s : ℝ := if 0 ≤ k then 1 else -1
  have hs : s = 1 ∨ s = -1 := by dsimp [s]; split_ifs <;> simp
  let a : ℂ := ((m + 1 : ℂ) + Complex.I * (τ : ℂ)) / 2
  let b : ℂ := ((m + 1 : ℂ) - Complex.I * (τ : ℂ)) / 2
  have ha_re : a.re = ((m : ℝ) + 1) / 2 := by simp [a]
  have hb_re : b.re = ((m : ℝ) + 1) / 2 := by simp [b]
  have ha_pos : 0 < a.re := by rw [ha_re]; positivity
  have hb_pos : 0 < b.re := by rw [hb_re]; positivity
  let HL : ℝ → EuclideanSpace ℝ (Fin 2) → ℂ := fun t x ↦
    (t : ℂ) ^ (a - 1) * f x * (star (holoCoord s x)) ^ m *
      Complex.exp (-((π * t * ‖x‖ ^ 2 : ℝ) : ℂ))
  let HR : ℝ → EuclideanSpace ℝ (Fin 2) → ℂ := fun t ξ ↦
    Complex.I ^ m * (t : ℂ) ^ (-b - 1) * 𝓕 f ξ * (star (holoCoord s ξ)) ^ m *
      Complex.exp (-((π * ‖ξ‖ ^ 2 / t : ℝ) : ℂ))
  have hparseval_t {t : ℝ} (ht : 0 < t) :
      (∫ x : EuclideanSpace ℝ (Fin 2), HL t x) = ∫ ξ : EuclideanSpace ℝ (Fin 2), HR t ξ := by
    have hp := SchwartzMap.integral_inner_fourier_fourier (polyGaussian m s ht) f
    have hL : (∫ x : EuclideanSpace ℝ (Fin 2), HL t x) =
        (t : ℂ) ^ (a - 1) *
          ∫ x : EuclideanSpace ℝ (Fin 2), inner ℂ (polyGaussian m s ht x) (f x) := by
      rw [← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      dsimp only [HL]
      rw [RCLike.inner_apply', RCLike.star_def, polyGaussian_apply, map_mul, map_pow,
        ← Complex.exp_conj, map_mul, map_neg, Complex.conj_ofReal, Complex.conj_ofReal,
        ← RCLike.star_def]
      have hexp :
          Complex.exp (-((π * t * ‖x‖ ^ 2 : ℝ) : ℂ)) =
            Complex.exp (-((π * t : ℝ) : ℂ) * (‖x‖ ^ 2 : ℝ)) := by
        congr 1; push_cast; ring
      rw [hexp]
      ring
    have hR : (∫ ξ : EuclideanSpace ℝ (Fin 2), HR t ξ) =
        (t : ℂ) ^ (a - 1) *
          ∫ ξ : EuclideanSpace ℝ (Fin 2), inner ℂ (𝓕 (polyGaussian m s ht) ξ) (𝓕 f ξ) := by
      rw [← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
      dsimp only [HR]
      rw [RCLike.inner_apply', RCLike.star_def, fourier_polyGaussian_apply m hs ht, map_mul,
        map_mul, map_mul, map_pow, map_pow, map_pow, map_neg, Complex.conj_I, neg_neg,
        map_inv₀, Complex.conj_ofReal, ← Complex.exp_conj, map_mul, map_neg, Complex.conj_ofReal,
        Complex.conj_ofReal, ← RCLike.star_def]
      have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
      have hpow_t : (t : ℂ) ^ (a - 1) * ((t : ℂ)⁻¹ ^ (m + 1)) = (t : ℂ) ^ (-b - 1) := by
        rw [inv_pow, ← Complex.cpow_natCast (t : ℂ) (m + 1), ← Complex.cpow_neg,
          ← Complex.cpow_add _ _ htC]
        congr 1; dsimp [a, b]; push_cast; ring
      have hexp :
          Complex.exp (-((π * ‖ξ‖ ^ 2 / t : ℝ) : ℂ)) =
            Complex.exp (-((π / t : ℝ) : ℂ) * (‖ξ‖ ^ 2 : ℝ)) := by
        congr 1; push_cast; ring
      rw [hexp, ← hpow_t]
      ring
    rw [hL, hR, hp]
  have hHL_int : Integrable (Function.uncurry HL) ((volume.restrict (Ioi (0 : ℝ))).prod volume) :=
    integrable_subord_lhs f m hs ha_re
  have hHR_int : Integrable (Function.uncurry HR) ((volume.restrict (Ioi (0 : ℝ))).prod volume) :=
    integrable_subord_rhs f m hs hb_re
  have hEq : (∫ x : EuclideanSpace ℝ (Fin 2), ∫ t in Ioi (0 : ℝ), HL t x) =
      ∫ ξ : EuclideanSpace ℝ (Fin 2), ∫ t in Ioi (0 : ℝ), HR t ξ := by
    rw [← integral_integral_swap (f := HL) hHL_int, ← integral_integral_swap (f := HR) hHR_int]
    exact setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ hparseval_t ht
  have hzero : ({(0 : EuclideanSpace ℝ (Fin 2))} : Set (EuclideanSpace ℝ (Fin 2)))ᶜ ∈
      ae (volume : Measure (EuclideanSpace ℝ (Fin 2))) := by
    rw [mem_ae_iff, compl_compl]; exact measure_singleton 0
  have hsq_cpow (r : ℝ) (hr : 0 < r) (z : ℂ) : ((r ^ 2 : ℝ) : ℂ) ^ z = (r : ℂ) ^ (2 * z) := by
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (pow_pos hr 2).ne'),
      Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hr.ne'),
      ← Complex.ofReal_log (sq_nonneg r), Real.log_pow, ← Complex.ofReal_log hr.le]
    congr 1; push_cast; ring
  have hLHS_eval : (∫ x : EuclideanSpace ℝ (Fin 2), ∫ t in Ioi (0 : ℝ), HL t x) =
      ((π : ℂ) ^ (-a) * Complex.Gamma a) * (2 * (π : ℂ) * mellinMode f k τ) := by
    rw [← (integral_mellin_weighted f k τ).2, ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [hzero] with x hx
    have hnpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    have hc : 0 < π * ‖x‖ ^ 2 := mul_pos Real.pi_pos (pow_pos hnpos 2)
    have hpull : (∫ t in Ioi (0 : ℝ), HL t x) = (f x * (star (holoCoord s x)) ^ m) *
        ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (a - 1) * Complex.exp (-((π * ‖x‖ ^ 2 * t : ℝ) : ℂ)) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
      dsimp only [HL]; rw [show π * t * ‖x‖ ^ 2 = π * ‖x‖ ^ 2 * t by ring]; ring
    rw [hpull, gamma_integral_scaled ha_pos hc, Complex.ofReal_mul,
      Complex.ofReal_mul_cpow Real.pi_pos.le, hsq_cpow ‖x‖ hnpos (-a),
      show (2 : ℂ) * (-a) = -((m + 1 : ℂ) + Complex.I * (τ : ℂ)) by dsimp [a]; ring]
    ring
  have hRHS_eval : (∫ ξ : EuclideanSpace ℝ (Fin 2), ∫ t in Ioi (0 : ℝ), HR t ξ) =
      (Complex.I ^ m * (π : ℂ) ^ (-b) * Complex.Gamma b) *
        (2 * (π : ℂ) * mellinMode (𝓕 f) k (-τ)) := by
    rw [← (integral_mellin_weighted (𝓕 f) k (-τ)).2, ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [hzero] with ξ hξ
    have hnpos : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
    have hc : 0 < π * ‖ξ‖ ^ 2 := mul_pos Real.pi_pos (pow_pos hnpos 2)
    have hpull : (∫ t in Ioi (0 : ℝ), HR t ξ) =
        (Complex.I ^ m * 𝓕 f ξ * (star (holoCoord s ξ)) ^ m) *
          ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (-b - 1) * Complex.exp (-((π * ‖ξ‖ ^ 2 / t : ℝ) : ℂ)) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
      dsimp only [HR]; ring
    rw [hpull, gamma_integral_inv_scaled hb_pos hc, Complex.ofReal_mul,
      Complex.ofReal_mul_cpow Real.pi_pos.le, hsq_cpow ‖ξ‖ hnpos (-b),
      show (2 : ℂ) * (-b) = -((m + 1 : ℂ) + Complex.I * ((-τ : ℝ) : ℂ)) by
        dsimp [b]; push_cast; ring]
    ring
  rw [hLHS_eval, hRHS_eval] at hEq
  have h2pi : (2 * (π : ℂ)) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  have hpiC : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hGb : Complex.Gamma b ≠ 0 := Complex.Gamma_ne_zero (Complex.nonpole_of_re_pos hb_pos)
  have hfac_ne : (Complex.I ^ m * (π : ℂ) ^ (-b) * Complex.Gamma b) * (2 * (π : ℂ)) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero m Complex.I_ne_zero)
      (Complex.cpow_ne_zero_iff.mpr (Or.inl hpiC))) hGb) h2pi
  apply mul_left_cancel₀ hfac_ne
  rw [show ((Complex.I ^ m * (π : ℂ) ^ (-b) * Complex.Gamma b) * (2 * (π : ℂ))) *
      mellinMode (𝓕 f) k (-τ) = (Complex.I ^ m * (π : ℂ) ^ (-b) * Complex.Gamma b) *
        (2 * (π : ℂ) * mellinMode (𝓕 f) k (-τ)) by ring, ← hEq]
  have hI_cancel : Complex.I ^ m * (-Complex.I) ^ m = 1 := by
    rw [← mul_pow, show Complex.I * (-Complex.I) = 1 by simp [mul_neg, Complex.I_mul_I], one_pow]
  have hpi_pow : (π : ℂ) ^ (-b) * (π : ℂ) ^ (-Complex.I * (τ : ℂ)) = (π : ℂ) ^ (-a) := by
    rw [← Complex.cpow_add _ _ hpiC]; congr 1; dsimp [a, b]; ring
  calc ((π : ℂ) ^ (-a) * Complex.Gamma a) * (2 * (π : ℂ) * mellinMode f k τ)
      = ((Complex.I ^ m * (-Complex.I) ^ m) * ((π : ℂ) ^ (-b) * (π : ℂ) ^ (-Complex.I * (τ : ℂ))) *
          Complex.Gamma a) * (2 * (π : ℂ) * mellinMode f k τ) := by rw [hI_cancel, one_mul, hpi_pow]
    _ = _ := by
        have hGb' : Complex.Gamma (((k.natAbs + 1 : ℂ) - Complex.I * (τ : ℂ)) / 2) ≠ 0 := hGb
        dsimp only [becknerPhase, a, b, m]
        field_simp [hGb']

private lemma norm_becknerPhase (m : ℕ) (τ : ℝ) : ‖becknerPhase m τ‖ = 1 := by
  let a : ℂ := ((m + 1 : ℂ) + Complex.I * (τ : ℂ)) / 2
  have ha_re : a.re = ((m : ℝ) + 1) / 2 := by simp [a]
  have ha_pos : 0 < a.re := by rw [ha_re]; positivity
  have hconj : ((m + 1 : ℂ) - Complex.I * (τ : ℂ)) / 2 = star a := by
    simp [a, RCLike.star_def, sub_eq_add_neg]
  have hGne : ‖Complex.Gamma a‖ ≠ 0 :=
    norm_ne_zero_iff.mpr (Complex.Gamma_ne_zero (Complex.nonpole_of_re_pos ha_pos))
  rw [becknerPhase, norm_div, norm_mul, norm_mul, norm_pow, norm_neg, Complex.norm_I, one_pow,
    one_mul, Complex.norm_cpow_eq_rpow_re_of_pos Real.pi_pos,
    show (-Complex.I * (τ : ℂ)).re = 0 by simp, Real.rpow_zero, one_mul, hconj,
    RCLike.star_def, Complex.Gamma_conj, Complex.norm_conj, div_self hGne]

private lemma hasDerivAt_becknerPhase (m : ℕ) (τ : ℝ) :
    HasDerivAt (becknerPhase m)
      (Complex.I * (((Complex.digamma (((m + 1 : ℂ) + Complex.I * (τ : ℂ)) / 2)).re -
          Real.log π : ℝ) : ℂ) * becknerPhase m τ) τ := by
  let a : ℝ → ℂ := fun t ↦ ((m + 1 : ℂ) + Complex.I * (t : ℂ)) / 2
  let b : ℝ → ℂ := fun t ↦ ((m + 1 : ℂ) - Complex.I * (t : ℂ)) / 2
  have ha_pos : 0 < (a τ).re := by
    have h : (a τ).re = ((m : ℝ) + 1) / 2 := by simp [a]
    rw [h]; positivity
  have hb_pos : 0 < (b τ).re := by
    have h : (b τ).re = ((m : ℝ) + 1) / 2 := by simp [b]
    rw [h]; positivity
  have ha_d : HasDerivAt a (Complex.I / 2) τ := by
    simpa [a] using (((Complex.ofRealCLM.hasDerivAt (x := τ)).const_mul Complex.I).const_add
      ((m + 1 : ℂ))).div_const (2 : ℂ)
  have hb_d : HasDerivAt b (-Complex.I / 2) τ := by
    simpa [b, neg_div] using (((Complex.ofRealCLM.hasDerivAt (x := τ)).const_mul
      Complex.I).const_sub ((m + 1 : ℂ))).div_const (2 : ℂ)
  have hGa : HasDerivAt (fun t ↦ Complex.Gamma (a t))
      (Complex.digamma (a τ) * Complex.Gamma (a τ) * (Complex.I / 2)) τ := by
    refine ((Complex.differentiableAt_Gamma (a τ)
      (Complex.nonpole_of_re_pos ha_pos)).hasDerivAt.comp τ ha_d).congr_deriv ?_
    rw [Complex.digamma_def, logDeriv_apply,
      div_mul_cancel₀ _ (Complex.Gamma_ne_zero (Complex.nonpole_of_re_pos ha_pos))]
  have hGb : HasDerivAt (fun t ↦ Complex.Gamma (b t))
      (Complex.digamma (b τ) * Complex.Gamma (b τ) * (-Complex.I / 2)) τ := by
    refine ((Complex.differentiableAt_Gamma (b τ)
      (Complex.nonpole_of_re_pos hb_pos)).hasDerivAt.comp τ hb_d).congr_deriv ?_
    rw [Complex.digamma_def, logDeriv_apply,
      div_mul_cancel₀ _ (Complex.Gamma_ne_zero (Complex.nonpole_of_re_pos hb_pos))]
  have hpi_d : HasDerivAt (fun t : ℝ ↦ (π : ℂ) ^ (-Complex.I * (t : ℂ)))
      ((-Complex.I * (Real.log π : ℂ)) * (π : ℂ) ^ (-Complex.I * (τ : ℂ))) τ := by
    have hfun : (fun t : ℝ ↦ (π : ℂ) ^ (-Complex.I * (t : ℂ))) =
        fun t : ℝ ↦ Complex.exp ((Real.log π : ℂ) * (-Complex.I * (t : ℂ))) := by
      ext t
      rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero),
        ← Complex.ofReal_log Real.pi_pos.le]
    rw [hfun]
    have hlin : HasDerivAt (fun t : ℝ ↦ (Real.log π : ℂ) * (-Complex.I * (t : ℂ)))
        ((Real.log π : ℂ) * (-Complex.I)) τ := by
      simpa using ((Complex.ofRealCLM.hasDerivAt (x := τ)).const_mul (-Complex.I)).const_mul
        (Real.log π : ℂ)
    exact hlin.cexp.congr_deriv (by rw [← congrFun hfun τ]; ring)
  have hGb_ne : Complex.Gamma (b τ) ≠ 0 :=
    Complex.Gamma_ne_zero (Complex.nonpole_of_re_pos hb_pos)
  have hq := ((hpi_d.const_mul ((-Complex.I) ^ m)).mul hGa).div hGb hGb_ne
  refine hq.congr_deriv ?_
  have hb_star : b τ = star (a τ) := by simp [a, b, RCLike.star_def, sub_eq_add_neg]
  have hpsi_sum : Complex.digamma (a τ) + Complex.digamma (b τ) =
      2 * ((Complex.digamma (a τ)).re : ℂ) := by
    rw [hb_star, RCLike.star_def, Complex.digamma_conj, Complex.add_conj]
    push_cast; ring
  have hpsi_eq : Complex.digamma (((m + 1 : ℂ) - Complex.I * (τ : ℂ)) / 2) =
      2 * ((Complex.digamma (((m + 1 : ℂ) + Complex.I * (τ : ℂ)) / 2)).re : ℂ) -
        Complex.digamma (((m + 1 : ℂ) + Complex.I * (τ : ℂ)) / 2) := by
    linear_combination hpsi_sum
  simp only [Pi.mul_apply, becknerPhase, a, b]
  rw [hpsi_eq]
  push_cast
  field_simp [hGb_ne]
  ring

/-! ### Section 3: Beckner's sharp 2D logarithmic uncertainty principle -/

private lemma beckner_mode_le (f : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ)) (k : ℤ) :
    ((Complex.digamma (1 / 2)).re - Real.log π) * (2 * π * ∫ u : ℝ, ‖angularModeLift f k u‖ ^ 2) ≤
      (2 * π * ∫ u : ℝ, u * ‖angularModeLift f k u‖ ^ 2) +
        (2 * π * ∫ u : ℝ, u * ‖angularModeLift (𝓕 f) k u‖ ^ 2) := by
  let m : ℕ := k.natAbs
  let H : ℝ → ℂ := mellinMode f k
  let G : ℝ → ℂ := mellinMode (𝓕 f) k
  let φ : ℝ → ℝ := fun τ ↦
    (Complex.digamma (((m + 1 : ℂ) + Complex.I * (τ : ℂ)) / 2)).re - Real.log π
  have hpt (τ : ℝ) :
      (Complex.I * star (H τ) * deriv H τ).re + (Complex.I * star (G (-τ)) * deriv G (-τ)).re =
        φ τ * ‖H τ‖ ^ 2 := by
    have hH_d : HasDerivAt H (deriv H τ) τ :=
      (hasDerivAt_mellinMode f k τ).differentiableAt.hasDerivAt
    have hG_d : HasDerivAt G (deriv G (-τ)) (-τ) :=
      (hasDerivAt_mellinMode (𝓕 f) k (-τ)).differentiableAt.hasDerivAt
    have hG_neg : HasDerivAt (fun t : ℝ ↦ G (-t)) (-deriv G (-τ)) τ :=
      (hG_d.scomp τ (hasDerivAt_neg τ)).congr_deriv (by simp)
    have hprod_eq : (fun t : ℝ ↦ G (-t)) = fun t : ℝ ↦ becknerPhase m t * H t :=
      funext (mellinMode_fourier_neg f k)
    rw [hprod_eq] at hG_neg
    have huniq := hG_neg.unique ((hasDerivAt_becknerPhase m τ).mul hH_d)
    have hΘ_sq : star (becknerPhase m τ) * becknerPhase m τ = 1 := by
      rw [RCLike.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq,
        norm_becknerPhase, one_pow, Complex.ofReal_one]
    have hH_sq : star (H τ) * H τ = ((‖H τ‖ ^ 2 : ℝ) : ℂ) := by
      rw [RCLike.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have hG_val : G (-τ) = becknerPhase m τ * H τ := mellinMode_fourier_neg f k τ
    have hC : Complex.I * star (H τ) * deriv H τ + Complex.I * star (G (-τ)) * deriv G (-τ) =
        ((φ τ * ‖H τ‖ ^ 2 : ℝ) : ℂ) := by
      rw [hG_val, star_mul', Complex.ofReal_mul]
      calc Complex.I * star (H τ) * deriv H τ +
            Complex.I * (star (becknerPhase m τ) * star (H τ)) * deriv G (-τ)
          = Complex.I * star (H τ) * deriv H τ -
              Complex.I * (star (becknerPhase m τ) * star (H τ)) * (-deriv G (-τ)) := by ring
        _ = Complex.I * star (H τ) * deriv H τ -
              Complex.I * (star (becknerPhase m τ) * star (H τ)) *
                (Complex.I * (φ τ : ℂ) * becknerPhase m τ * H τ +
                  becknerPhase m τ * deriv H τ) := by rw [huniq]
        _ = (-(Complex.I * Complex.I)) * (φ τ : ℂ) *
              (star (becknerPhase m τ) * becknerPhase m τ) * (star (H τ) * H τ) +
              Complex.I * star (H τ) * deriv H τ *
                (1 - star (becknerPhase m τ) * becknerPhase m τ) := by ring
        _ = (φ τ : ℂ) * ((‖H τ‖ ^ 2 : ℝ) : ℂ) := by
              rw [Complex.I_mul_I, neg_neg, one_mul, hΘ_sq, hH_sq]; ring
    have hre := congrArg Complex.re hC
    rw [Complex.add_re, Complex.ofReal_re] at hre
    exact hre
  have hH_log := plancherel_mellinMode_log f k
  have hG_log := plancherel_mellinMode_log (𝓕 f) k
  have hG_neg_int : Integrable
      (fun τ : ℝ ↦ (Complex.I * star (G (-τ)) * deriv G (-τ)).re) volume :=
    hG_log.1.comp_neg
  have hphi_int : Integrable (fun τ : ℝ ↦ φ τ * ‖H τ‖ ^ 2) volume :=
    (hH_log.1.add hG_neg_int).congr (ae_of_all _ hpt)
  have hH_sq := plancherel_mellinMode_norm_sq f k
  have hle (τ : ℝ) : ((Complex.digamma (1 / 2)).re - Real.log π) * ‖H τ‖ ^ 2 ≤ φ τ * ‖H τ‖ ^ 2 := by
    refine mul_le_mul_of_nonneg_right (sub_le_sub_right ?_ _) (sq_nonneg _)
    have hsplit : ((m + 1 : ℂ) + Complex.I * (τ : ℂ)) / 2 =
        ((((m : ℝ) + 1) / 2 : ℝ) : ℂ) + ((τ / 2 : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [hsplit]
    exact Complex.re_digamma_ge_re_digamma_one_half (by linarith [Nat.cast_nonneg (α := ℝ) m])
  have hint_le := integral_mono (hH_sq.1.const_mul _) hphi_int hle
  rw [integral_const_mul, ← hH_sq.2] at hint_le
  have hrhs : (∫ τ : ℝ, φ τ * ‖H τ‖ ^ 2) =
      (2 * π * ∫ u : ℝ, u * ‖angularModeLift f k u‖ ^ 2) +
        (2 * π * ∫ u : ℝ, u * ‖angularModeLift (𝓕 f) k u‖ ^ 2) := by
    rw [← integral_congr_ae (ae_of_all _ hpt), integral_add hH_log.1 hG_neg_int,
      integral_neg_eq_self (fun τ : ℝ ↦ (Complex.I * star (G τ) * deriv G τ).re),
      ← hH_log.2, ← hG_log.2]
  rwa [hrhs] at hint_le

/-- Beckner's (1995) sharp two-dimensional logarithmic uncertainty principle (digamma form):
for every complex-valued Schwartz function `f` on `EuclideanSpace ℝ (Fin 2)`,
`((Complex.digamma (1 / 2)).re - Real.log π) * ∫ ‖f‖² ≤ ∫ log ‖x‖ * ‖f x‖² + ∫ log ‖ξ‖ * ‖𝓕 f ξ‖²`.
-/
theorem beckner_logarithmic_uncertainty_finTwo_digamma (f : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ)) :
    ((Complex.digamma (1 / 2)).re - Real.log π) * (∫ x : EuclideanSpace ℝ (Fin 2), ‖f x‖ ^ 2) ≤
      (∫ x : EuclideanSpace ℝ (Fin 2), Real.log ‖x‖ * ‖f x‖ ^ 2) +
        (∫ ξ : EuclideanSpace ℝ (Fin 2), Real.log ‖ξ‖ * ‖𝓕 f ξ‖ ^ 2) := by
  have hsq := integral_norm_sq_eq_tsum_angularModeLift f
  have hlog_f := integral_log_norm_mul_norm_sq_eq_tsum_angularModeLift f
  have hlog_Ff := integral_log_norm_mul_norm_sq_eq_tsum_angularModeLift (𝓕 f)
  rw [hsq.2, hlog_f.2, hlog_Ff.2, ← tsum_mul_left, ← tsum_mul_left, ← tsum_mul_left,
    ← tsum_mul_left, ← (hlog_f.1.mul_left (2 * π)).tsum_add (hlog_Ff.1.mul_left (2 * π))]
  exact ((hsq.1.mul_left (2 * π)).mul_left _).tsum_le_tsum (beckner_mode_le f)
    ((hlog_f.1.mul_left (2 * π)).add (hlog_Ff.1.mul_left (2 * π)))

/-- Beckner's (1995) sharp two-dimensional logarithmic uncertainty principle:
for every complex-valued Schwartz function `f` on `EuclideanSpace ℝ (Fin 2)`,
`(deriv Real.Gamma (1 / 2) / Real.Gamma (1 / 2) - Real.log π) * ∫ ‖f‖² ≤
  ∫ log ‖x‖ * ‖f x‖² + ∫ log ‖ξ‖ * ‖𝓕 f ξ‖²`. -/
theorem beckner_logarithmic_uncertainty_finTwo (f : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ)) :
    (deriv Real.Gamma (1 / 2) / Real.Gamma (1 / 2) - Real.log π) *
        (∫ x : EuclideanSpace ℝ (Fin 2), ‖f x‖ ^ 2) ≤
      (∫ x : EuclideanSpace ℝ (Fin 2), Real.log ‖x‖ * ‖f x‖ ^ 2) +
        (∫ ξ : EuclideanSpace ℝ (Fin 2), Real.log ‖ξ‖ * ‖𝓕 f ξ‖ ^ 2) := by
  rw [Real.deriv_Gamma_div_Gamma_one_half]
  exact beckner_logarithmic_uncertainty_finTwo_digamma f

/-! ### Section 4: Gaussian exact evaluation and sharpness witness -/

private lemma integrableOn_log_mul_exp_neg_Ioi :
    IntegrableOn (fun t : ℝ ↦ Real.log t * Real.exp (-t)) (Ioi (0 : ℝ)) volume := by
  have hG1 := Real.GammaIntegral_convergent (show (0 : ℝ) < 1 / 2 by norm_num)
  have hG2 := Real.GammaIntegral_convergent (show (0 : ℝ) < 2 by norm_num)
  have hdom : IntegrableOn
      (fun t : ℝ ↦ 2 * (Real.exp (-t) * t ^ ((1 / 2 : ℝ) - 1)) +
        Real.exp (-t) * t ^ ((2 : ℝ) - 1))
      (Ioi (0 : ℝ)) volume := (hG1.const_mul 2).add hG2
  refine hdom.mono' (Real.measurable_log.mul (by fun_prop)).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht0 : 0 < t := ht
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos (-t))]
  have hlog_bd : |Real.log t| ≤ 2 * t ^ ((1 / 2 : ℝ) - 1) + t ^ ((2 : ℝ) - 1) := by
    by_cases h1 : 1 ≤ t
    · rw [abs_of_nonneg (Real.log_nonneg h1), show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one]
      have hle : Real.log t ≤ t := (Real.log_le_sub_one_of_pos ht0).trans (by linarith)
      linarith [Real.rpow_pos_of_pos ht0 ((1 / 2 : ℝ) - 1)]
    · push Not at h1
      rw [abs_of_nonpos (Real.log_nonpos ht0.le h1.le), ← Real.log_inv]
      have hsq : Real.log t⁻¹ = 2 * Real.log (t ^ (-(1 / 2 : ℝ))) := by
        rw [Real.log_rpow ht0, Real.log_inv]; ring
      have hle : Real.log (t ^ (-(1 / 2 : ℝ))) ≤ t ^ (-(1 / 2 : ℝ)) :=
        (Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos ht0 _)).trans (by linarith)
      have hle2 : Real.log t⁻¹ ≤ 2 * t ^ (-(1 / 2 : ℝ)) := by linarith
      rw [show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by norm_num]
      exact le_add_of_le_of_nonneg hle2 (Real.rpow_pos_of_pos ht0 ((2 : ℝ) - 1)).le
  calc |Real.log t| * Real.exp (-t)
      ≤ (2 * t ^ ((1 / 2 : ℝ) - 1) + t ^ ((2 : ℝ) - 1)) * Real.exp (-t) :=
        mul_le_mul_of_nonneg_right hlog_bd (Real.exp_pos _).le
    _ = _ := by ring

/-- Exact logarithmic moment of the 2D self-dual Gaussian `g(x) = exp (-π ‖x‖²)`:
`∫ x, Real.log ‖x‖ * ‖g x‖ ^ 2 = (1 / 2) * (-γ - log (2 π)) * ∫ x, ‖g x‖ ^ 2`. -/
theorem integral_log_norm_mul_norm_gaussian_pi_sq_finTwo :
    let g : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ) :=
      gaussian (V := EuclideanSpace ℝ (Fin 2)) (b := (π : ℂ)) (by simpa using Real.pi_pos)
    ∫ x : EuclideanSpace ℝ (Fin 2), Real.log ‖x‖ * ‖g x‖ ^ 2 =
      (1 / 2) * (-Real.eulerMascheroniConstant - Real.log (2 * π)) *
        ∫ x : EuclideanSpace ℝ (Fin 2), ‖g x‖ ^ 2 := by
  intro g
  have hg_norm (x : EuclideanSpace ℝ (Fin 2)) : ‖g x‖ ^ 2 = Real.exp (-(2 * π * ‖x‖ ^ 2)) := by
    rw [gaussian_apply, Complex.norm_exp, ← Real.exp_natCast_mul]
    have hre : (-(π : ℂ) * (‖x‖ : ℂ) ^ 2).re = -(π * ‖x‖ ^ 2) := by
      rw [← Complex.ofReal_pow, ← Complex.ofReal_neg, ← Complex.ofReal_mul, Complex.ofReal_re]
      ring
    rw [hre]
    congr 1; push_cast; ring
  have hL2 : ∫ x : EuclideanSpace ℝ (Fin 2), ‖g x‖ ^ 2 = 1 / 2 := by
    have h := integral_norm_gaussian_sq (E := EuclideanSpace ℝ (Fin 2)) Real.pi_pos
    have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := by simp
    have hdiv : π / (2 * π) = 1 / 2 := by field_simp [Real.pi_ne_zero]
    rw [hfin, hdiv] at h
    norm_num at h
    change ∫ x : EuclideanSpace ℝ (Fin 2),
      ‖gaussian (V := EuclideanSpace ℝ (Fin 2)) (b := (π : ℂ)) (by simpa using Real.pi_pos) x‖ ^ 2 =
      1 / 2
    simpa [gaussian_apply] using h
  rw [hL2, integral_eq_polar_euclideanFinTwo_zero_two_pi
    (integrable_log_norm_mul_norm_sq_finTwo g)]
  have hpolar : (∫ r in Ioi (0 : ℝ), r • ∫ θ in (0 : ℝ)..(2 * π),
        Real.log ‖polarVec2D r θ‖ * ‖g (polarVec2D r θ)‖ ^ 2) =
      (π / 2) * ∫ r in Ioi (0 : ℝ),
        ((2 : ℝ) * r ^ ((2 : ℝ) - 1)) •
          (Real.log (r ^ (2 : ℝ)) * Real.exp (-(2 * π * r ^ (2 : ℝ)))) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
    have hr0 : 0 < r := hr
    have hθ : (∫ θ in (0 : ℝ)..(2 * π), Real.log ‖polarVec2D r θ‖ * ‖g (polarVec2D r θ)‖ ^ 2) =
        (2 * π) * (Real.log r * Real.exp (-(2 * π * r ^ 2))) := by
      have hconst : ∀ θ ∈ uIcc (0 : ℝ) (2 * π),
          Real.log ‖polarVec2D r θ‖ * ‖g (polarVec2D r θ)‖ ^ 2 =
            Real.log r * Real.exp (-(2 * π * r ^ 2)) := fun θ _ ↦ by
        rw [hg_norm, norm_polarVec2D_of_nonneg hr0.le]
      rw [intervalIntegral.integral_congr hconst, intervalIntegral.integral_const, sub_zero,
        smul_eq_mul]
    rw [smul_eq_mul, hθ, smul_eq_mul, show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one,
      Real.rpow_two, Real.log_pow]
    push_cast; ring
  rw [hpolar, integral_comp_rpow_Ioi_of_pos
    (g := fun u : ℝ ↦ Real.log u * Real.exp (-(2 * π * u))) (p := (2 : ℝ)) (by norm_num)]
  have hscale : (∫ u in Ioi (0 : ℝ), Real.log u * Real.exp (-(2 * π * u))) =
      (2 * π)⁻¹ * ∫ t in Ioi (0 : ℝ), (Real.log t - Real.log (2 * π)) * Real.exp (-t) := by
    have hcomp := integral_comp_mul_left_Ioi
      (fun t : ℝ ↦ (Real.log t - Real.log (2 * π)) * Real.exp (-t)) 0 Real.two_pi_pos
    rw [mul_zero, smul_eq_mul] at hcomp
    rw [← hcomp]
    refine setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ ?_
    have hu0 : 0 < u := hu
    rw [Real.log_mul Real.two_pi_pos.ne' hu0.ne', add_sub_cancel_left]
  rw [hscale]
  have hexp_int : IntegrableOn (fun t : ℝ ↦ Real.exp (-t)) (Ioi (0 : ℝ)) volume := by
    simpa using Real.GammaIntegral_convergent zero_lt_one
  have hexp_val : ∫ t in Ioi (0 : ℝ), Real.exp (-t) = 1 := by
    have hG1 := Real.Gamma_eq_integral zero_lt_one
    rw [Real.Gamma_one] at hG1
    simpa using hG1.symm
  have hsplit : (∫ t in Ioi (0 : ℝ), (Real.log t - Real.log (2 * π)) * Real.exp (-t)) =
      (∫ t in Ioi (0 : ℝ), Real.log t * Real.exp (-t)) -
        Real.log (2 * π) * ∫ t in Ioi (0 : ℝ), Real.exp (-t) := by
    have hsub_fn : (fun t : ℝ ↦ (Real.log t - Real.log (2 * π)) * Real.exp (-t)) =
        fun t : ℝ ↦ Real.log t * Real.exp (-t) - Real.log (2 * π) * Real.exp (-t) := by
      ext t; ring
    rw [hsub_fn, integral_sub integrableOn_log_mul_exp_neg_Ioi (hexp_int.const_mul _),
      integral_const_mul]
  rw [hsplit, hexp_val, mul_one,
    show ∫ t in Ioi (0 : ℝ), Real.log t * Real.exp (-t) = -Real.eulerMascheroniConstant by
      linarith [Real.eulerMascheroniConstant_eq_neg_integral_log]]
  field_simp [Real.pi_ne_zero]

/-- Exact Beckner logarithmic uncertainty sum for the 2D self-dual Gaussian
`g(x) = exp (-π ‖x‖²)`:
`∫ log ‖x‖ ‖g x‖² + ∫ log ‖ξ‖ ‖𝓕 g ξ‖² = (-γ - log (2 π)) * ∫ ‖g x‖²`. -/
theorem beckner_log_gaussian_eval :
    let g : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ) :=
      gaussian (V := EuclideanSpace ℝ (Fin 2)) (b := (π : ℂ)) (by simpa using Real.pi_pos)
    (∫ x : EuclideanSpace ℝ (Fin 2), Real.log ‖x‖ * ‖g x‖ ^ 2) +
        (∫ ξ : EuclideanSpace ℝ (Fin 2), Real.log ‖ξ‖ * ‖𝓕 g ξ‖ ^ 2) =
      (-Real.eulerMascheroniConstant - Real.log (2 * π)) *
        ∫ x : EuclideanSpace ℝ (Fin 2), ‖g x‖ ^ 2 := by
  intro g
  have hFg : 𝓕 g = g := by
    ext ξ
    have h := fourier_gaussian_real_apply (E := EuclideanSpace ℝ (Fin 2)) Real.pi_pos ξ
    have hdiv1 : π / π = 1 := div_self Real.pi_ne_zero
    have hdiv2 : π ^ 2 / π = π := by field_simp [Real.pi_ne_zero]
    simp only [g, gaussian_apply] at h ⊢
    rw [hdiv1, hdiv2] at h
    simp
  rw [hFg, integral_log_norm_mul_norm_gaussian_pi_sq_finTwo]
  ring

/-- Sharpness witness: the 2D self-dual Gaussian strictly beats the constant
`deriv Real.Gamma 1 / Real.Gamma 1 - Real.log π = -γ - log π`, showing that the digamma
evaluation at `1 / 2` in `beckner_logarithmic_uncertainty_finTwo` cannot be weakened to `1`. -/
theorem beckner_log_gaussian_lt_at_one :
    let g : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ) :=
      gaussian (V := EuclideanSpace ℝ (Fin 2)) (b := (π : ℂ)) (by simpa using Real.pi_pos)
    (∫ x : EuclideanSpace ℝ (Fin 2), Real.log ‖x‖ * ‖g x‖ ^ 2) +
        (∫ ξ : EuclideanSpace ℝ (Fin 2), Real.log ‖ξ‖ * ‖𝓕 g ξ‖ ^ 2) <
      (deriv Real.Gamma 1 / Real.Gamma 1 - Real.log π) *
        ∫ x : EuclideanSpace ℝ (Fin 2), ‖g x‖ ^ 2 := by
  intro g
  rw [beckner_log_gaussian_eval, Real.hasDerivAt_Gamma_one.deriv, Real.Gamma_one, div_one,
    Real.log_mul two_ne_zero Real.pi_ne_zero]
  have hpos : 0 < ∫ x : EuclideanSpace ℝ (Fin 2), ‖g x‖ ^ 2 :=
    integral_norm_gaussian_sq_pos (E := EuclideanSpace ℝ (Fin 2)) Real.pi_pos
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  nlinarith

end SchwartzMap

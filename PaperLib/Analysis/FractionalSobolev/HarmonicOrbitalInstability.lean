module

public import PaperLib.Analysis.FractionalSobolev.HarmonicActionDeriv

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Order.IntermediateValue

/-!
# Orbital Instability of Harmonic Fractional NLS Ground States

This module proves the Grillakis–Shatah–Strauss orbital instability criterion
(`0 < d/dλ ‖u_λ‖_{L²}²` implies orbital instability in `ComplexHarmonicFracSobolev E hs` under
energy-space local Cauchy well-posedness) for all `0 < s ≤ 1`, `2 < q < 2^*_s`, and
`lam₀ < λ_{1,s}`, strictly under standard Lean axioms `[propext, Classical.choice, Quot.sound]`.

## Main results

* `PaperLib.RealFracSobolev.orbitalUnstable_of_pos_slope`:
  positive mass slope together with local Cauchy well-posedness and the blow-up alternative
  implies `IsHarmonicOrbitallyUnstable hs q (u lam₀)`.

## References

* M. Grillakis, J. Shatah, and W. Strauss, *Stability theory of solitary waves in the presence of
  symmetry, I*, J. Funct. Anal. **74** (1987), no. 1, 160–197, Theorem 3
  (doi:10.1016/0022-1236(87)90044-9).
* R. Fukuizumi, *Stability and instability of standing waves for the nonlinear Schrödinger equation
  with harmonic potential*, Discrete Contin. Dyn. Syst. **7** (2001), no. 3, 525–544, Theorem 1.1
  (doi:10.3934/dcds.2001.7.525).
* M. Ohta, *Strong instability of standing waves for nonlinear Schrödinger equations with harmonic
  potential*, Funkcial. Ekvac. **61** (2018), no. 1, 135–143, Theorem 1
  (doi:10.1619/fesi.61.135).

*:
  * `orbitalUnstable_of_pos_slope`.
* Hichem Hajaiej, Linjie Song, *Comment on the Uniqueness of the Ground State Solutions of a
  Fractional NLS with a Harmonic Potential*, arXiv:2209.05389 (2022) (source licensed under CC
  BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal InnerProductSpace NNReal Real Topology
open TauCeti TauCeti.RealFracSobolev

namespace PaperLib.RealFracSobolev

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-! ### 1. Branch-Cut-Free Lyapunov Functional and Exact Time Derivative -/

section LyapunovDerivative

private lemma ofReal_re {s : ℝ} {hs : 0 < s} (u : HarmonicFracSobolev E hs) :
    (ComplexHarmonicFracSobolev.ofReal u).re = u := rfl

private lemma ofReal_im {s : ℝ} {hs : 0 < s} (u : HarmonicFracSobolev E hs) :
    (ComplexHarmonicFracSobolev.ofReal u).im = 0 := rfl

private lemma phaseRotate_re {s : ℝ} {hs : 0 < s} (θ : ℝ) (ψ : ComplexHarmonicFracSobolev E hs) :
    (ComplexHarmonicFracSobolev.phaseRotate θ ψ).re =
      Real.cos θ • ψ.re - Real.sin θ • ψ.im := rfl

private lemma phaseRotate_im {s : ℝ} {hs : 0 < s} (θ : ℝ) (ψ : ComplexHarmonicFracSobolev E hs) :
    (ComplexHarmonicFracSobolev.phaseRotate θ ψ).im =
      Real.sin θ • ψ.re + Real.cos θ • ψ.im := rfl

private lemma inner_ofReal_toLp_re {s : ℝ} {hs : 0 < s} (v : HarmonicFracSobolev E hs)
    (ψ : ComplexHarmonicFracSobolev E hs) :
    (⟪(ComplexHarmonicFracSobolev.ofReal v).toLp, ψ.toLp⟫_ℂ).re =
      ⟪v.toFracSobolev.toLp, ψ.re.toFracSobolev.toLp⟫_ℝ ∧
    (⟪(ComplexHarmonicFracSobolev.ofReal v).toLp, ψ.toLp⟫_ℂ).im =
      ⟪v.toFracSobolev.toLp, ψ.im.toFracSobolev.toLp⟫_ℝ := by
  have hint_ae : (fun x : E ↦
      ⟪(ComplexHarmonicFracSobolev.ofReal v).toLp x, ψ.toLp x⟫_ℂ) =ᵐ[volume]
      fun x : E ↦
        ((v.toFracSobolev.toLp x * ψ.re.toFracSobolev.toLp x : ℝ) : ℂ) +
        Complex.I * ((v.toFracSobolev.toLp x * ψ.im.toFracSobolev.toLp x : ℝ) : ℂ) := by
    filter_upwards [ComplexHarmonicFracSobolev.coeFn_toLp_ae (ComplexHarmonicFracSobolev.ofReal v),
      ComplexHarmonicFracSobolev.coeFn_toLp_ae ψ,
      Lp.coeFn_zero ℝ 2 (volume : Measure E)] with x hv hψ h0
    have hv0 : (ComplexHarmonicFracSobolev.ofReal v).im.toFracSobolev.toLp x = 0 := by
      rw [ofReal_im, InhomogFracSobolev.toFracSobolev_zero, RealFracSobolev.toLp_zero]
      exact h0
    rw [hv, hψ, ofReal_re, hv0]
    simp only [Complex.ofReal_zero, mul_zero, add_zero, RCLike.inner_apply,
      Complex.conj_ofReal, Complex.ofReal_mul]
    ring
  have h1 : Integrable (fun x : E ↦ v.toFracSobolev.toLp x * ψ.re.toFracSobolev.toLp x) volume :=
    by
      simpa [mul_comm] using
        (L2.integrable_inner (𝕜 := ℝ) v.toFracSobolev.toLp ψ.re.toFracSobolev.toLp)
  have h2 : Integrable (fun x : E ↦ v.toFracSobolev.toLp x * ψ.im.toFracSobolev.toLp x) volume :=
    by
      simpa [mul_comm] using
        (L2.integrable_inner (𝕜 := ℝ) v.toFracSobolev.toLp ψ.im.toFracSobolev.toLp)
  have h1c : Integrable
      (fun x : E ↦ ((v.toFracSobolev.toLp x * ψ.re.toFracSobolev.toLp x : ℝ) : ℂ)) volume :=
    Complex.ofRealCLM.integrable_comp h1
  have h2c : Integrable
      (fun x : E ↦ ((v.toFracSobolev.toLp x * ψ.im.toFracSobolev.toLp x : ℝ) : ℂ)) volume :=
    Complex.ofRealCLM.integrable_comp h2
  have hEq : ⟪(ComplexHarmonicFracSobolev.ofReal v).toLp, ψ.toLp⟫_ℂ =
      ((⟪v.toFracSobolev.toLp, ψ.re.toFracSobolev.toLp⟫_ℝ : ℝ) : ℂ) +
      Complex.I * ((⟪v.toFracSobolev.toLp, ψ.im.toFracSobolev.toLp⟫_ℝ : ℝ) : ℂ) := by
    rw [L2.inner_def, integral_congr_ae hint_ae, integral_add h1c (h2c.const_mul Complex.I),
      integral_const_mul]
    have hi1 : (∫ x : E, ((v.toFracSobolev.toLp x * ψ.re.toFracSobolev.toLp x : ℝ) : ℂ)) =
        ((∫ x : E, v.toFracSobolev.toLp x * ψ.re.toFracSobolev.toLp x : ℝ) : ℂ) :=
      Complex.ofRealCLM.integral_comp_comm h1
    have hi2 : (∫ x : E, ((v.toFracSobolev.toLp x * ψ.im.toFracSobolev.toLp x : ℝ) : ℂ)) =
        ((∫ x : E, v.toFracSobolev.toLp x * ψ.im.toFracSobolev.toLp x : ℝ) : ℂ) :=
      Complex.ofRealCLM.integral_comp_comm h2
    rw [hi1, hi2, L2.inner_def, L2.inner_def]
    simp only [RCLike.inner_apply, conj_trivial, mul_comm]
  rw [hEq]
  simp

private lemma hasDerivWithinAt_inner_ofReal_parts [Nontrivial E] {s q : ℝ} {hs : 0 < s}
    (hq : IsHarmonicSobolevSubcritical E s q) {ψ : ℝ → ComplexHarmonicFracSobolev E hs}
    (hsol : IsHarmonicFracNLSSolutionOn hs q ⊤ ψ) (v : HarmonicFracSobolev E hs)
    {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun τ ↦ ⟪v.toFracSobolev.toLp, (ψ τ).re.toFracSobolev.toLp⟫_ℝ)
      (harmonicSchrodingerForm v (ψ t).im -
        ∫ x : E, ‖(ψ t).toLp x‖ ^ (q - 2) * (v.toFracSobolev.toLp x *
          (ψ t).im.toFracSobolev.toLp x)) (Ici 0) t ∧
    HasDerivWithinAt (fun τ ↦ ⟪v.toFracSobolev.toLp, (ψ τ).im.toFracSobolev.toLp⟫_ℝ)
      (-(harmonicSchrodingerForm v (ψ t).re -
        ∫ x : E, ‖(ψ t).toLp x‖ ^ (q - 2) * (v.toFracSobolev.toLp x *
          (ψ t).re.toFracSobolev.toLp x))) (Ici 0) t := by
  have hset : {τ : ℝ | 0 ≤ τ ∧ ENNReal.ofReal τ < (⊤ : ℝ≥0∞)} = Ici (0 : ℝ) := by
    ext τ; simp [ENNReal.ofReal_lt_top]
  have hd_c := hsol.2.2.2.1 (ComplexHarmonicFracSobolev.ofReal v) t
    (by rw [hset]; exact ht)
  rw [hset] at hd_c
  have hsesq : ComplexHarmonicFracSobolev.schrodingerSesqForm
      (ComplexHarmonicFracSobolev.ofReal v) (ψ t) =
      ((harmonicSchrodingerForm v (ψ t).re : ℝ) : ℂ) +
      Complex.I * ((harmonicSchrodingerForm v (ψ t).im : ℝ) : ℂ) := by
    rw [ComplexHarmonicFracSobolev.schrodingerSesqForm_def, ofReal_re, ofReal_im]
    have h0 : ∀ w : HarmonicFracSobolev E hs, harmonicSchrodingerForm 0 w = 0 := fun w ↦ by
      have := harmonicShiftedFormCLM_apply (E := E) hs 0 0 w
      simpa using this.symm
    rw [h0, h0, add_zero, sub_zero]
  have hint_pair := integrable_complex_power_pair hq (ψ t) v
  have hnl_ae : (fun x : E ↦ (‖(ψ t).toLp x‖ ^ (q - 2) : ℝ) *
      ⟪(ComplexHarmonicFracSobolev.ofReal v).toLp x, (ψ t).toLp x⟫_ℂ) =ᵐ[volume]
      fun x : E ↦
        ((‖(ψ t).toLp x‖ ^ (q - 2) * (v.toFracSobolev.toLp x *
          (ψ t).re.toFracSobolev.toLp x) : ℝ) : ℂ) +
        Complex.I * ((‖(ψ t).toLp x‖ ^ (q - 2) * (v.toFracSobolev.toLp x *
          (ψ t).im.toFracSobolev.toLp x) : ℝ) : ℂ) := by
    filter_upwards [ComplexHarmonicFracSobolev.coeFn_toLp_ae (ComplexHarmonicFracSobolev.ofReal v),
      ComplexHarmonicFracSobolev.coeFn_toLp_ae (ψ t),
      Lp.coeFn_zero ℝ 2 (volume : Measure E)] with x hv hψ h0
    have hv0 : (ComplexHarmonicFracSobolev.ofReal v).im.toFracSobolev.toLp x = 0 := by
      rw [ofReal_im, InhomogFracSobolev.toFracSobolev_zero, RealFracSobolev.toLp_zero]
      exact h0
    rw [hv, hψ, ofReal_re, hv0]
    simp only [Complex.ofReal_zero, mul_zero, add_zero, RCLike.inner_apply,
      Complex.conj_ofReal, Complex.ofReal_mul]
    ring
  have h1c : Integrable (fun x : E ↦ ((‖(ψ t).toLp x‖ ^ (q - 2) *
      (v.toFracSobolev.toLp x * (ψ t).re.toFracSobolev.toLp x) : ℝ) : ℂ)) volume :=
    Complex.ofRealCLM.integrable_comp hint_pair.1
  have h2c : Integrable (fun x : E ↦ ((‖(ψ t).toLp x‖ ^ (q - 2) *
      (v.toFracSobolev.toLp x * (ψ t).im.toFracSobolev.toLp x) : ℝ) : ℂ)) volume :=
    Complex.ofRealCLM.integrable_comp hint_pair.2
  have hnl : (∫ x : E, (‖(ψ t).toLp x‖ ^ (q - 2) : ℝ) *
      ⟪(ComplexHarmonicFracSobolev.ofReal v).toLp x, (ψ t).toLp x⟫_ℂ) =
      ((∫ x : E, ‖(ψ t).toLp x‖ ^ (q - 2) *
        (v.toFracSobolev.toLp x * (ψ t).re.toFracSobolev.toLp x) : ℝ) : ℂ) +
      Complex.I * ((∫ x : E, ‖(ψ t).toLp x‖ ^ (q - 2) *
        (v.toFracSobolev.toLp x * (ψ t).im.toFracSobolev.toLp x) : ℝ) : ℂ) := by
    rw [integral_congr_ae hnl_ae, integral_add h1c (h2c.const_mul Complex.I), integral_const_mul]
    have hi1 : (∫ x : E, ((‖(ψ t).toLp x‖ ^ (q - 2) *
          (v.toFracSobolev.toLp x * (ψ t).re.toFracSobolev.toLp x) : ℝ) : ℂ)) =
        ((∫ x : E, ‖(ψ t).toLp x‖ ^ (q - 2) *
          (v.toFracSobolev.toLp x * (ψ t).re.toFracSobolev.toLp x) : ℝ) : ℂ) :=
      Complex.ofRealCLM.integral_comp_comm hint_pair.1
    have hi2 : (∫ x : E, ((‖(ψ t).toLp x‖ ^ (q - 2) *
          (v.toFracSobolev.toLp x * (ψ t).im.toFracSobolev.toLp x) : ℝ) : ℂ)) =
        ((∫ x : E, ‖(ψ t).toLp x‖ ^ (q - 2) *
          (v.toFracSobolev.toLp x * (ψ t).im.toFracSobolev.toLp x) : ℝ) : ℂ) :=
      Complex.ofRealCLM.integral_comp_comm hint_pair.2
    rw [hi1, hi2]
  set F := harmonicSchrodingerForm v (ψ t).re -
    ∫ x : E, ‖(ψ t).toLp x‖ ^ (q - 2) * (v.toFracSobolev.toLp x * (ψ t).re.toFracSobolev.toLp x)
  set G := harmonicSchrodingerForm v (ψ t).im -
    ∫ x : E, ‖(ψ t).toLp x‖ ^ (q - 2) * (v.toFracSobolev.toLp x * (ψ t).im.toFracSobolev.toLp x)
  have hrhs : -Complex.I * (ComplexHarmonicFracSobolev.schrodingerSesqForm
      (ComplexHarmonicFracSobolev.ofReal v) (ψ t) -
      ∫ x : E, (‖(ψ t).toLp x‖ ^ (q - 2) : ℝ) *
        ⟪(ComplexHarmonicFracSobolev.ofReal v).toLp x, (ψ t).toLp x⟫_ℂ) =
      (G : ℂ) + Complex.I * ((-F : ℝ) : ℂ) := by
    rw [hsesq, hnl]
    dsimp only [F, G]
    simp only [Complex.ofReal_sub, Complex.ofReal_neg]
    ring_nf
    rw [Complex.I_sq]
    ring
  rw [hrhs] at hd_c
  have hre_d := Complex.reCLM.hasFDerivAt.comp_hasDerivWithinAt t hd_c
  have him_d := Complex.imCLM.hasFDerivAt.comp_hasDerivWithinAt t hd_c
  constructor
  · refine (hre_d.congr (fun τ _ ↦ (inner_ofReal_toLp_re v (ψ τ)).1.symm)
      (inner_ofReal_toLp_re v (ψ t)).1.symm).congr_deriv ?_
    simp [Complex.reCLM_apply]
  · refine (him_d.congr (fun τ _ ↦ (inner_ofReal_toLp_re v (ψ τ)).2.symm)
      (inner_ofReal_toLp_re v (ψ t)).2.symm).congr_deriv ?_
    simp [Complex.imCLM_apply]

/-- Exact time derivative of the branch-cut-free Lyapunov functional
`A(t) = -⟪y, φ(t).im⟫_{L²}` where `φ(t) = phaseRotate (-arg z(t)) (ψ t)` is the `L²`-aligned
profile along a global NLS solution `ψ`. -/
private lemma hasDerivWithinAt_lyapunov [Nontrivial E] {s q lam₀ : ℝ} {hs : 0 < s}
    (hq : IsHarmonicSobolevSubcritical E s q)
    (u₀ y : HarmonicFracSobolev E hs)
    {ψ : ℝ → ComplexHarmonicFracSobolev E hs}
    (hsol : IsHarmonicFracNLSSolutionOn hs q ⊤ ψ)
    {t : ℝ} (ht : 0 ≤ t)
    (hz_ne : ⟪(ComplexHarmonicFracSobolev.ofReal u₀).toLp, (ψ t).toLp⟫_ℂ ≠ 0) :
    let z : ℝ → ℂ := fun τ ↦ ⟪(ComplexHarmonicFracSobolev.ofReal u₀).toLp, (ψ τ).toLp⟫_ℂ
    let w : ℝ → ℂ := fun τ ↦ ⟪(ComplexHarmonicFracSobolev.ofReal y).toLp, (ψ τ).toLp⟫_ℂ
    let A : ℝ → ℝ := fun τ ↦ ((z τ).im * (w τ).re - (z τ).re * (w τ).im) / ‖z τ‖
    let φt := ComplexHarmonicFracSobolev.phaseRotate (-(z t).arg) (ψ t)
    let Pt := y - (⟪y.toFracSobolev.toLp, φt.re.toFracSobolev.toLp⟫_ℝ /
      ⟪u₀.toFracSobolev.toLp, φt.re.toFracSobolev.toLp⟫_ℝ) • u₀
    HasDerivWithinAt A (realActionPairing q lam₀ φt Pt) (Ici 0) t := by
  intro z w A φt Pt
  set zr : ℝ → ℝ := fun τ ↦ ⟪u₀.toFracSobolev.toLp, (ψ τ).re.toFracSobolev.toLp⟫_ℝ
  set zi : ℝ → ℝ := fun τ ↦ ⟪u₀.toFracSobolev.toLp, (ψ τ).im.toFracSobolev.toLp⟫_ℝ
  set wr : ℝ → ℝ := fun τ ↦ ⟪y.toFracSobolev.toLp, (ψ τ).re.toFracSobolev.toLp⟫_ℝ
  set wi : ℝ → ℝ := fun τ ↦ ⟪y.toFracSobolev.toLp, (ψ τ).im.toFracSobolev.toLp⟫_ℝ
  have hzr : ∀ τ, (z τ).re = zr τ := fun τ ↦ (inner_ofReal_toLp_re u₀ (ψ τ)).1
  have hzi : ∀ τ, (z τ).im = zi τ := fun τ ↦ (inner_ofReal_toLp_re u₀ (ψ τ)).2
  have hwr : ∀ τ, (w τ).re = wr τ := fun τ ↦ (inner_ofReal_toLp_re y (ψ τ)).1
  have hwi : ∀ τ, (w τ).im = wi τ := fun τ ↦ (inner_ofReal_toLp_re y (ψ τ)).2
  have hnorm_z : ∀ τ, ‖z τ‖ = Real.sqrt (zr τ ^ 2 + zi τ ^ 2) := fun τ ↦ by
    rw [Complex.norm_def, Complex.normSq_apply, hzr τ, hzi τ]; ring_nf
  have hA_eq : ∀ τ, A τ = (zi τ * wr τ - zr τ * wi τ) / Real.sqrt (zr τ ^ 2 + zi τ ^ 2) :=
    fun τ ↦ by dsimp only [A]; rw [hzr τ, hzi τ, hwr τ, hwi τ, hnorm_z τ]
  obtain ⟨hzr_d, hzi_d⟩ := hasDerivWithinAt_inner_ofReal_parts hq hsol u₀ ht
  obtain ⟨hwr_d, hwi_d⟩ := hasDerivWithinAt_inner_ofReal_parts hq hsol y ht
  set Fu := harmonicSchrodingerForm u₀ (ψ t).re -
    ∫ x : E, ‖(ψ t).toLp x‖ ^ (q - 2) * (u₀.toFracSobolev.toLp x * (ψ t).re.toFracSobolev.toLp x)
  set Gu := harmonicSchrodingerForm u₀ (ψ t).im -
    ∫ x : E, ‖(ψ t).toLp x‖ ^ (q - 2) * (u₀.toFracSobolev.toLp x * (ψ t).im.toFracSobolev.toLp x)
  set Fy := harmonicSchrodingerForm y (ψ t).re -
    ∫ x : E, ‖(ψ t).toLp x‖ ^ (q - 2) * (y.toFracSobolev.toLp x * (ψ t).re.toFracSobolev.toLp x)
  set Gy := harmonicSchrodingerForm y (ψ t).im -
    ∫ x : E, ‖(ψ t).toLp x‖ ^ (q - 2) * (y.toFracSobolev.toLp x * (ψ t).im.toFracSobolev.toLp x)
  set r := ‖z t‖
  have hr_pos : 0 < r := norm_pos_iff.mpr hz_ne
  have hr_norm : r = Real.sqrt (zr t ^ 2 + zi t ^ 2) := hnorm_z t
  have hr_sq_pos : 0 < zr t ^ 2 + zi t ^ 2 := by
    by_contra hle; push Not at hle
    have h0 : zr t ^ 2 + zi t ^ 2 = 0 := le_antisymm hle (by positivity)
    rw [h0, Real.sqrt_zero] at hr_norm; exact hr_pos.ne' hr_norm
  have hr_sq : zr t ^ 2 + zi t ^ 2 = r ^ 2 := by
    rw [hr_norm, Real.sq_sqrt (by positivity)]
  have hnum_d : HasDerivWithinAt (fun τ ↦ zi τ * wr τ - zr τ * wi τ)
      ((-Fu) * wr t + zi t * Gy - (Gu * wi t + zr t * (-Fy))) (Ici 0) t :=
    (hzi_d.mul hwr_d).sub (hzr_d.mul hwi_d)
  have hsq_d : HasDerivWithinAt (fun τ ↦ zr τ ^ 2 + zi τ ^ 2)
      (2 * zr t * Gu + 2 * zi t * (-Fu)) (Ici 0) t := by
    have h1 := hzr_d.pow 2
    have h2 := hzi_d.pow 2
    convert h1.add h2 using 1; ring
  have hden_d : HasDerivWithinAt (fun τ ↦ Real.sqrt (zr τ ^ 2 + zi τ ^ 2))
      ((zr t * Gu - zi t * Fu) / r) (Ici 0) t := by
    have hsqrt : HasDerivWithinAt (fun τ ↦ Real.sqrt (zr τ ^ 2 + zi τ ^ 2))
        (1 / (2 * Real.sqrt (zr t ^ 2 + zi t ^ 2)) * (2 * zr t * Gu + 2 * zi t * (-Fu)))
        (Ici 0) t :=
      (Real.hasDerivAt_sqrt hr_sq_pos.ne').comp_hasDerivWithinAt t hsq_d
    refine hsqrt.congr_deriv ?_
    rw [← hr_norm]; field_simp [hr_pos.ne']; ring
  have hquot_d := hnum_d.div hden_d (by rw [← hr_norm]; exact hr_pos.ne')
  set c := zr t / r
  set sθ := zi t / r
  have hcos : Real.cos (-(z t).arg) = c := by
    rw [Real.cos_neg, Complex.cos_arg hz_ne, hzr t]
  have hsin : Real.sin (-(z t).arg) = -sθ := by
    rw [Real.sin_neg, Complex.sin_arg, hzi t]
  have hφ_re : φt.re = c • (ψ t).re + sθ • (ψ t).im := by
    dsimp only [φt]
    rw [phaseRotate_re, hcos, hsin, neg_smul, sub_neg_eq_add]
  have hinner_u_re : ⟪u₀.toFracSobolev.toLp, φt.re.toFracSobolev.toLp⟫_ℝ = r := by
    rw [hφ_re, InhomogFracSobolev.toFracSobolev_add, InhomogFracSobolev.toFracSobolev_smul,
      InhomogFracSobolev.toFracSobolev_smul, RealFracSobolev.toLp_add,
      RealFracSobolev.toLp_smul, RealFracSobolev.toLp_smul,
      inner_add_right, inner_smul_right, inner_smul_right]
    change c * zr t + sθ * zi t = r
    dsimp only [c, sθ]; field_simp [hr_pos.ne']; linarith [hr_sq]
  have hinner_y_re : ⟪y.toFracSobolev.toLp, φt.re.toFracSobolev.toLp⟫_ℝ = c * wr t + sθ * wi t := by
    rw [hφ_re, InhomogFracSobolev.toFracSobolev_add, InhomogFracSobolev.toFracSobolev_smul,
      InhomogFracSobolev.toFracSobolev_smul, RealFracSobolev.toLp_add,
      RealFracSobolev.toLp_smul, RealFracSobolev.toLp_smul,
      inner_add_right, inner_smul_right, inner_smul_right]
  have hF_rot : ∀ v : HarmonicFracSobolev E hs,
      harmonicSchrodingerForm v φt.re -
        ∫ x : E, ‖φt.toLp x‖ ^ (q - 2) * (v.toFracSobolev.toLp x * φt.re.toFracSobolev.toLp x) =
      c * (harmonicSchrodingerForm v (ψ t).re -
        ∫ x : E, ‖(ψ t).toLp x‖ ^ (q -
          2) * (v.toFracSobolev.toLp x * (ψ t).re.toFracSobolev.toLp x)) +
      sθ * (harmonicSchrodingerForm v (ψ t).im -
        ∫ x : E, ‖(ψ t).toLp x‖ ^ (q -
          2) * (v.toFracSobolev.toLp x * (ψ t).im.toFracSobolev.toLp x)) := by
    intro v
    have hlin : harmonicSchrodingerForm v φt.re =
        c * harmonicSchrodingerForm v (ψ t).re + sθ * harmonicSchrodingerForm v (ψ t).im := by
      have h := map_add (harmonicShiftedFormCLM hs 0 v) (c • (ψ t).re) (sθ • (ψ t).im)
      rw [map_smul, map_smul, ← hφ_re] at h
      simpa only [harmonicShiftedFormCLM_apply, zero_mul, sub_zero, smul_eq_mul] using h
    have hnorm_ae : (fun x : E ↦ ‖φt.toLp x‖) =ᵐ[volume] fun x : E ↦ ‖(ψ t).toLp x‖ := by
      dsimp only [φt]
      rw [ComplexHarmonicFracSobolev.toLp_phaseRotate]
      filter_upwards [Lp.coeFn_smul
        (Complex.exp ((-(z t).arg : ℝ) * Complex.I)) (ψ t).toLp] with x hx
      rw [hx, Pi.smul_apply, norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul]
    have hre_ae : (φt.re.toFracSobolev.toLp : E → ℝ) =ᵐ[volume]
        fun x : E ↦ c * (ψ t).re.toFracSobolev.toLp x + sθ * (ψ t).im.toFracSobolev.toLp x := by
      rw [hφ_re, InhomogFracSobolev.toFracSobolev_add, InhomogFracSobolev.toFracSobolev_smul,
        InhomogFracSobolev.toFracSobolev_smul, RealFracSobolev.toLp_add,
        RealFracSobolev.toLp_smul, RealFracSobolev.toLp_smul]
      filter_upwards [Lp.coeFn_add (c • (ψ t).re.toFracSobolev.toLp)
          (sθ • (ψ t).im.toFracSobolev.toLp),
        Lp.coeFn_smul c (ψ t).re.toFracSobolev.toLp,
        Lp.coeFn_smul sθ (ψ t).im.toFracSobolev.toLp] with x h1 h2 h3
      rw [h1, Pi.add_apply, h2, h3, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    have hint_p := integrable_complex_power_pair hq (ψ t) v
    have hnl : ∫ x : E, ‖φt.toLp x‖ ^ (q - 2) *
          (v.toFracSobolev.toLp x * φt.re.toFracSobolev.toLp x) =
        c * (∫ x : E, ‖(ψ t).toLp x‖ ^ (q - 2) *
          (v.toFracSobolev.toLp x * (ψ t).re.toFracSobolev.toLp x)) +
        sθ * (∫ x : E, ‖(ψ t).toLp x‖ ^ (q - 2) *
          (v.toFracSobolev.toLp x * (ψ t).im.toFracSobolev.toLp x)) := by
      have hae : (fun x : E ↦ ‖φt.toLp x‖ ^ (q - 2) *
            (v.toFracSobolev.toLp x * φt.re.toFracSobolev.toLp x)) =ᵐ[volume]
          fun x : E ↦
            c * (‖(ψ t).toLp x‖ ^ (q - 2) *
              (v.toFracSobolev.toLp x * (ψ t).re.toFracSobolev.toLp x)) +
            sθ * (‖(ψ t).toLp x‖ ^ (q - 2) *
              (v.toFracSobolev.toLp x * (ψ t).im.toFracSobolev.toLp x)) := by
        filter_upwards [hnorm_ae, hre_ae] with x hn hr
        rw [hn, hr]; ring
      rw [integral_congr_ae hae,
        integral_add (hint_p.1.const_mul c) (hint_p.2.const_mul sθ),
        integral_const_mul, integral_const_mul]
    rw [hlin, hnl]; ring
  have hPt_orth : ⟪Pt.toFracSobolev.toLp, φt.re.toFracSobolev.toLp⟫_ℝ = 0 := by
    dsimp only [Pt]
    rw [InhomogFracSobolev.toFracSobolev_sub, InhomogFracSobolev.toFracSobolev_smul,
      RealFracSobolev.toLp_sub, RealFracSobolev.toLp_smul, inner_sub_left, inner_smul_left,
      conj_trivial, hinner_u_re, div_mul_cancel₀ _ hr_pos.ne', sub_self]
  set κ := ⟪y.toFracSobolev.toLp, φt.re.toFracSobolev.toLp⟫_ℝ / r
  have hpair_eq : realActionPairing q lam₀ φt Pt = (c * Fy + sθ * Gy) - κ * (c * Fu + sθ * Gu) := by
    rw [realActionPairing_def, hPt_orth, mul_zero, sub_zero]
    have hPt_eq : Pt = y - κ • u₀ := by dsimp only [Pt, κ]; rw [hinner_u_re]
    rw [hPt_eq]
    have hlin : harmonicSchrodingerForm (y - κ • u₀) φt.re =
        harmonicSchrodingerForm y φt.re - κ * harmonicSchrodingerForm u₀ φt.re := by
      have h1 : harmonicShiftedFormCLM hs 0 (y - κ • u₀) φt.re =
          harmonicShiftedFormCLM hs 0 y φt.re - κ * harmonicShiftedFormCLM hs 0 u₀ φt.re := by
        simp [map_sub, map_smul, sub_apply, smul_apply, smul_eq_mul]
      simpa only [harmonicShiftedFormCLM_apply, zero_mul, sub_zero] using h1
    have hnl : ∫ x : E, ‖φt.toLp x‖ ^ (q - 2) *
          ((y - κ • u₀).toFracSobolev.toLp x * φt.re.toFracSobolev.toLp x) =
        (∫ x : E, ‖φt.toLp x‖ ^ (q - 2) *
          (y.toFracSobolev.toLp x * φt.re.toFracSobolev.toLp x)) -
        κ * (∫ x : E, ‖φt.toLp x‖ ^ (q - 2) *
          (u₀.toFracSobolev.toLp x * φt.re.toFracSobolev.toLp x)) := by
      have hae : (fun x : E ↦ ‖φt.toLp x‖ ^ (q - 2) *
            ((y - κ • u₀).toFracSobolev.toLp x * φt.re.toFracSobolev.toLp x)) =ᵐ[volume]
          fun x : E ↦
            ‖φt.toLp x‖ ^ (q - 2) * (y.toFracSobolev.toLp x * φt.re.toFracSobolev.toLp x) -
            κ * (‖φt.toLp x‖ ^ (q - 2) *
              (u₀.toFracSobolev.toLp x * φt.re.toFracSobolev.toLp x)) := by
        rw [InhomogFracSobolev.toFracSobolev_sub, InhomogFracSobolev.toFracSobolev_smul,
          RealFracSobolev.toLp_sub, RealFracSobolev.toLp_smul]
        filter_upwards [Lp.coeFn_sub y.toFracSobolev.toLp (κ • u₀.toFracSobolev.toLp),
          Lp.coeFn_smul κ u₀.toFracSobolev.toLp] with x h1 h2
        rw [h1, Pi.sub_apply, h2, Pi.smul_apply, smul_eq_mul]; ring
      rw [integral_congr_ae hae,
        integral_sub (integrable_complex_power_pair hq φt y).1
          ((integrable_complex_power_pair hq φt u₀).1.const_mul κ),
        integral_const_mul]
    rw [hlin, hnl]
    have hFy : harmonicSchrodingerForm y φt.re -
        ∫ x : E, ‖φt.toLp x‖ ^ (q - 2) * (y.toFracSobolev.toLp x * φt.re.toFracSobolev.toLp x) =
        c * Fy + sθ * Gy := hF_rot y
    have hFu : harmonicSchrodingerForm u₀ φt.re -
        ∫ x : E, ‖φt.toLp x‖ ^ (q - 2) * (u₀.toFracSobolev.toLp x * φt.re.toFracSobolev.toLp x) =
        c * Fu + sθ * Gu := hF_rot u₀
    calc harmonicSchrodingerForm y φt.re - κ * harmonicSchrodingerForm u₀ φt.re -
          ((∫ x : E, ‖φt.toLp x‖ ^ (q -
            2) * (y.toFracSobolev.toLp x * φt.re.toFracSobolev.toLp x)) -
            κ * ∫ x : E, ‖φt.toLp x‖ ^ (q -
              2) * (u₀.toFracSobolev.toLp x * φt.re.toFracSobolev.toLp x))
        = (harmonicSchrodingerForm y φt.re -
            ∫ x : E, ‖φt.toLp x‖ ^ (q -
              2) * (y.toFracSobolev.toLp x * φt.re.toFracSobolev.toLp x)) -
          κ * (harmonicSchrodingerForm u₀ φt.re -
            ∫ x : E, ‖φt.toLp x‖ ^ (q -
              2) * (u₀.toFracSobolev.toLp x * φt.re.toFracSobolev.toLp x)) := by
            ring
      _ = c * Fy + sθ * Gy - κ * (c * Fu + sθ * Gu) := by rw [hFy, hFu]
  refine (hquot_d.congr (fun τ _ ↦ hA_eq τ) (hA_eq t)).congr_deriv ?_
  rw [hpair_eq, ← hr_norm]
  have hκ_eq : κ = (zr t * wr t + zi t * wi t) / r ^ 2 := by
    dsimp only [κ]; rw [hinner_y_re]; dsimp only [c, sθ]; field_simp [hr_pos.ne']
  rw [hκ_eq]
  dsimp only [c, sθ]
  field_simp [hr_pos.ne']
  rw [← hr_sq]
  ring

end LyapunovDerivative

/-! ### 2. Grillakis–Shatah–Strauss Orbital Instability under Positive Mass Slope -/

section OrbitalInstability

private lemma aligned_coercivity_domination [Nontrivial E] {s q lam₀ : ℝ} {hs : 0 < s}
    (hq : IsHarmonicSobolevSubcritical E s q)
    {u₀ y : HarmonicFracSobolev E hs} (hu₀_weak : IsHarmonicWeakSolution q lam₀ u₀)
    (hy_neg : harmonicLinearizedQuadForm q lam₀ u₀ y < 0)
    {c_y c_im : ℝ} (hcy_pos : 0 < c_y) (hcim_pos : 0 < c_im)
    (hy_coerc : ∀ v : HarmonicFracSobolev E hs,
      harmonicLinearizedForm q lam₀ u₀ y v = 0 →
      c_y * ‖v‖ ^ 2 ≤ harmonicLinearizedQuadForm q lam₀ u₀ v)
    (him_coerc : ∀ v : HarmonicFracSobolev E hs,
      ⟪u₀.toFracSobolev.toLp, v.toFracSobolev.toLp⟫_ℝ = 0 →
      c_im * ‖v‖ ^ 2 ≤ harmonicImagQuadForm q lam₀ u₀ v) :
    let β : ℝ := -harmonicLinearizedQuadForm q lam₀ u₀ y
    ∃ δ₂ > 0, ∃ C_dom > 0, ∀ (φ : ComplexHarmonicFracSobolev E hs) (c₀ : ℝ), 0 < c₀ →
      ‖φ - ComplexHarmonicFracSobolev.ofReal u₀‖ ≤ δ₂ →
      ⟪φ.im.toFracSobolev.toLp, u₀.toFracSobolev.toLp⟫_ℝ = 0 →
      complexHarmonicAction q lam₀ φ ≤
        complexHarmonicAction q lam₀ (ComplexHarmonicFracSobolev.ofReal u₀) - c₀ →
      let a := harmonicLinearizedForm q lam₀ u₀ y (φ.re - u₀) /
        harmonicLinearizedQuadForm q lam₀ u₀ y
      Real.sqrt (c₀ / β) ≤ |a| ∧
      ‖φ - ComplexHarmonicFracSobolev.ofReal u₀‖ ≤ C_dom * |a| := by
  intro β
  have hβ_pos : 0 < β := by dsimp only [β]; linarith
  set c_min : ℝ := min c_y c_im
  have hcmin_pos : 0 < c_min := lt_min hcy_pos hcim_pos
  set ε₂ : ℝ := min (c_min / 8) (β / (4 * ‖y‖ ^ 2 + 1))
  have hε₂_pos : 0 < ε₂ := lt_min (by positivity) (by positivity)
  obtain ⟨δ₂, hδ₂_pos, htaylor₂⟩ :=
    complexHarmonicAction_second_order_expansion hq hu₀_weak ε₂ hε₂_pos
  set C_dom : ℝ := ‖y‖ + Real.sqrt (8 * β / c_min) + 1
  have hCdom_pos : 0 < C_dom := by positivity
  refine ⟨δ₂, hδ₂_pos, C_dom, hCdom_pos, ?_⟩
  intro φ c₀ hc₀ hh_le_δ₂ him_orth hS_le a
  set h := φ - ComplexHarmonicFracSobolev.ofReal u₀
  have hφ_eq : φ = ComplexHarmonicFracSobolev.ofReal u₀ + h := by dsimp only [h]; abel
  have hh_re : h.re = φ.re - u₀ := rfl
  have hh_im : h.im = φ.im := by
    dsimp only [h]; rw [ComplexHarmonicFracSobolev.im_sub, ofReal_im, sub_zero]
  set v := h.re - a • y
  have hv_orth : harmonicLinearizedForm q lam₀ u₀ y v = 0 := by
    have : Fact (1 ≤ ENNReal.ofReal q) := fact_one_le_ofReal_q hq.1
    have : Fact (1 ≤ ENNReal.ofReal (conjPowerExp q)) := fact_one_le_conjPowerExp hq.1
    rw [← harmonicLinearizedCLM_apply hs hq lam₀ u₀]
    dsimp only [v]
    rw [map_sub, map_smul, smul_eq_mul, harmonicLinearizedCLM_apply, harmonicLinearizedCLM_apply,
      harmonicLinearizedForm_self]
    dsimp only [a]
    rw [← hh_re, div_mul_cancel₀ _ hy_neg.ne, sub_self]
  have hLplus_split : harmonicLinearizedQuadForm q lam₀ u₀ h.re =
      -β * a ^ 2 + harmonicLinearizedQuadForm q lam₀ u₀ v := by
    have : Fact (1 ≤ ENNReal.ofReal q) := fact_one_le_ofReal_q hq.1
    have : Fact (1 ≤ ENNReal.ofReal (conjPowerExp q)) := fact_one_le_conjPowerExp hq.1
    have hdecomp : h.re = a • y + v := by dsimp only [v]; abel
    rw [hdecomp, ← harmonicLinearizedForm_self, ← harmonicLinearizedCLM_apply hs hq lam₀ u₀]
    simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul,
      harmonicLinearizedCLM_apply, harmonicLinearizedForm_self]
    rw [hv_orth, harmonicLinearizedForm_symm q lam₀ u₀ v y, hv_orth]
    dsimp only [β]; ring
  have hv_coerc : c_y * ‖v‖ ^ 2 ≤ harmonicLinearizedQuadForm q lam₀ u₀ v := hy_coerc v hv_orth
  have him_coerc' : c_im * ‖h.im‖ ^ 2 ≤ harmonicImagQuadForm q lam₀ u₀ h.im := by
    refine him_coerc h.im ?_
    rw [real_inner_comm, hh_im]; exact him_orth
  have hnorm_h_sq : ‖h‖ ^ 2 ≤ 2 * (‖v‖ ^ 2 + ‖h.im‖ ^ 2) + 2 * ‖y‖ ^ 2 * a ^ 2 := by
    have hre_sq : ‖h.re‖ ^ 2 ≤ 2 * ‖v‖ ^ 2 + 2 * ‖y‖ ^ 2 * a ^ 2 := by
      have htri : ‖h.re‖ ≤ ‖v‖ + |a| * ‖y‖ := by
        have : h.re = v + a • y := by dsimp only [v]; abel
        calc ‖h.re‖ = ‖v + a • y‖ := by rw [this]
          _ ≤ ‖v‖ + ‖a • y‖ := norm_add_le _ _
          _ = ‖v‖ + |a| * ‖y‖ := by rw [norm_smul, Real.norm_eq_abs]
      have hsq1 : ‖h.re‖ ^ 2 ≤ (‖v‖ + |a| * ‖y‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg h.re) htri 2
      have hsq2 : (‖v‖ + |a| * ‖y‖) ^ 2 ≤ 2 * ‖v‖ ^ 2 + 2 * ‖y‖ ^ 2 * a ^ 2 := by
        have hnn : 0 ≤ (‖v‖ - |a| * ‖y‖) ^ 2 := sq_nonneg _
        have hab : |a| ^ 2 = a ^ 2 := sq_abs a
        nlinarith [hnn, hab]
      exact hsq1.trans hsq2
    rw [ComplexHarmonicFracSobolev.norm_sq_eq]
    linarith [sq_nonneg ‖h.im‖]
  have hrem := (abs_le.mp (htaylor₂ h hh_le_δ₂)).1
  rw [← hφ_eq, hLplus_split] at hrem
  have h2ε₂_c : 2 * ε₂ ≤ c_min / 4 := by
    have : ε₂ ≤ c_min / 8 := min_le_left _ _
    linarith
  have h2ε₂_y : 2 * ε₂ * ‖y‖ ^ 2 ≤ β / 2 := by
    have h1 : ε₂ ≤ β / (4 * ‖y‖ ^ 2 + 1) := min_le_right _ _
    have h2 : ε₂ * (4 * ‖y‖ ^ 2 + 1) ≤ β := (le_div_iff₀ (by positivity)).mp h1
    nlinarith [hε₂_pos, sq_nonneg ‖y‖]
  have hε₂_bd : ε₂ * ‖h‖ ^ 2 ≤ (c_min / 4) * (‖v‖ ^ 2 + ‖h.im‖ ^ 2) + (β / 2) * a ^ 2 := by
    calc ε₂ * ‖h‖ ^ 2
        ≤ ε₂ * (2 * (‖v‖ ^ 2 + ‖h.im‖ ^ 2) + 2 * ‖y‖ ^ 2 * a ^ 2) :=
          mul_le_mul_of_nonneg_left hnorm_h_sq hε₂_pos.le
      _ = (2 * ε₂) * (‖v‖ ^ 2 + ‖h.im‖ ^ 2) + (2 * ε₂ * ‖y‖ ^ 2) * a ^ 2 := by ring
      _ ≤ (c_min / 4) * (‖v‖ ^ 2 + ‖h.im‖ ^ 2) + (β / 2) * a ^ 2 :=
          add_le_add (mul_le_mul_of_nonneg_right h2ε₂_c (by positivity))
            (mul_le_mul_of_nonneg_right h2ε₂_y (sq_nonneg a))
  have hcmin_v : c_min * ‖v‖ ^ 2 ≤ harmonicLinearizedQuadForm q lam₀ u₀ v :=
    (mul_le_mul_of_nonneg_right (min_le_left c_y c_im) (sq_nonneg _)).trans hv_coerc
  have hcmin_im : c_min * ‖h.im‖ ^ 2 ≤ harmonicImagQuadForm q lam₀ u₀ h.im :=
    (mul_le_mul_of_nonneg_right (min_le_right c_y c_im) (sq_nonneg _)).trans him_coerc'
  have hmaster : (c_min / 4) * (‖v‖ ^ 2 + ‖h.im‖ ^ 2) + c₀ ≤ β * a ^ 2 := by linarith
  have ha_lb : Real.sqrt (c₀ / β) ≤ |a| := by
    have hnn_term : 0 ≤ (c_min / 4) * (‖v‖ ^ 2 + ‖h.im‖ ^ 2) := by positivity
    have hsq : c₀ / β ≤ a ^ 2 := (div_le_iff₀ hβ_pos).mpr (by linarith)
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt hsq
  have hh_dom : ‖h‖ ≤ C_dom * |a| := by
    have hvim_sq : (‖v‖ + ‖h.im‖) ^ 2 ≤ (8 * β / c_min) * a ^ 2 := by
      have h1 : ‖v‖ ^ 2 + ‖h.im‖ ^ 2 ≤ (4 * β / c_min) * a ^ 2 := by
        have : (c_min / 4) * (‖v‖ ^ 2 + ‖h.im‖ ^ 2) ≤ β * a ^ 2 := by linarith
        have h2 : c_min * (‖v‖ ^ 2 + ‖h.im‖ ^ 2) ≤ 4 * β * a ^ 2 := by linarith
        calc ‖v‖ ^ 2 + ‖h.im‖ ^ 2 = (c_min * (‖v‖ ^ 2 + ‖h.im‖ ^ 2)) / c_min := by
              field_simp [hcmin_pos.ne']
          _ ≤ (4 * β * a ^ 2) / c_min := div_le_div_of_nonneg_right h2 hcmin_pos.le
          _ = (4 * β / c_min) * a ^ 2 := by ring
      have hsq_nn : 0 ≤ (‖v‖ - ‖h.im‖) ^ 2 := sq_nonneg _
      have hexp : (‖v‖ + ‖h.im‖) ^ 2 + (‖v‖ - ‖h.im‖) ^ 2 = 2 * (‖v‖ ^ 2 + ‖h.im‖ ^ 2) := by ring
      have h8 : 2 * ((4 * β / c_min) * a ^ 2) = (8 * β / c_min) * a ^ 2 := by ring
      linarith
    have hvim : ‖v‖ + ‖h.im‖ ≤ Real.sqrt (8 * β / c_min) * |a| := by
      have hsq' : (‖v‖ + ‖h.im‖) ^ 2 ≤ (Real.sqrt (8 * β / c_min) * |a|) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by positivity), sq_abs]; exact hvim_sq
      exact le_of_sq_le_sq hsq' (by positivity)
    have hh_tri : ‖h‖ ≤ ‖h.re‖ + ‖h.im‖ := by
      refine le_of_sq_le_sq ?_ (by positivity)
      rw [ComplexHarmonicFracSobolev.norm_sq_eq]
      have : 0 ≤ 2 * ‖h.re‖ * ‖h.im‖ := by positivity
      linarith [show (‖h.re‖ + ‖h.im‖) ^ 2 = ‖h.re‖ ^ 2 + ‖h.im‖ ^ 2 + 2 * ‖h.re‖ * ‖h.im‖ by ring]
    have hre_tri : ‖h.re‖ ≤ ‖v‖ + |a| * ‖y‖ := by
      have : h.re = v + a • y := by dsimp only [v]; abel
      calc ‖h.re‖ = ‖v + a • y‖ := by rw [this]
        _ ≤ ‖v‖ + ‖a • y‖ := norm_add_le _ _
        _ = ‖v‖ + |a| * ‖y‖ := by rw [norm_smul, Real.norm_eq_abs]
    dsimp only [C_dom]
    linarith [abs_nonneg a]
  exact ⟨ha_lb, hh_dom⟩

private lemma aligned_coercivity_and_deriv_sign [Nontrivial E] {s q lam₀ : ℝ} {hs : 0 < s}
    (hq : IsHarmonicSobolevSubcritical E s q)
    {u₀ y : HarmonicFracSobolev E hs} (hu₀_weak : IsHarmonicWeakSolution q lam₀ u₀)
    (hu₀_ne : u₀ ≠ 0) (hy_orth : ⟪u₀.toFracSobolev.toLp, y.toFracSobolev.toLp⟫_ℝ = 0)
    (hy_neg : harmonicLinearizedQuadForm q lam₀ u₀ y < 0)
    {c_y c_im : ℝ} (hcy_pos : 0 < c_y) (hcim_pos : 0 < c_im)
    (hy_coerc : ∀ v : HarmonicFracSobolev E hs,
      harmonicLinearizedForm q lam₀ u₀ y v = 0 →
      c_y * ‖v‖ ^ 2 ≤ harmonicLinearizedQuadForm q lam₀ u₀ v)
    (him_coerc : ∀ v : HarmonicFracSobolev E hs,
      ⟪u₀.toFracSobolev.toLp, v.toFracSobolev.toLp⟫_ℝ = 0 →
      c_im * ‖v‖ ^ 2 ≤ harmonicImagQuadForm q lam₀ u₀ v) :
    let β : ℝ := -harmonicLinearizedQuadForm q lam₀ u₀ y
    ∃ r_align > 0, ∀ (φ : ComplexHarmonicFracSobolev E hs) (c₀ : ℝ), 0 < c₀ →
      ‖φ - ComplexHarmonicFracSobolev.ofReal u₀‖ ≤ r_align →
      ⟪φ.im.toFracSobolev.toLp, u₀.toFracSobolev.toLp⟫_ℝ = 0 →
      complexHarmonicAction q lam₀ φ ≤
        complexHarmonicAction q lam₀ (ComplexHarmonicFracSobolev.ofReal u₀) - c₀ →
      let a := harmonicLinearizedForm q lam₀ u₀ y (φ.re - u₀) /
        harmonicLinearizedQuadForm q lam₀ u₀ y
      let Pφ := y - (⟪y.toFracSobolev.toLp, φ.re.toFracSobolev.toLp⟫_ℝ /
        ⟪u₀.toFracSobolev.toLp, φ.re.toFracSobolev.toLp⟫_ℝ) • u₀
      Real.sqrt (c₀ / β) ≤ |a| ∧
      (0 < a → realActionPairing q lam₀ φ Pφ ≤ -(β / 2) * a) ∧
      (a < 0 → (β / 2) * (-a) ≤ realActionPairing q lam₀ φ Pφ) := by
  intro β
  have hβ_pos : 0 < β := by dsimp only [β]; linarith
  set M := harmonicMass u₀
  have hM_pos : 0 < M := harmonicMass_pos_of_ne_zero hu₀_ne
  set sM := Real.sqrt M
  have hsM_pos : 0 < sM := Real.sqrt_pos.mpr hM_pos
  obtain ⟨K_L, hKL_nn, hKL_bd⟩ := exists_linearizedForm_bound hq (lam := lam₀) u₀
  obtain ⟨δ₂, hδ₂_pos, C_dom, hCdom_pos, hdom⟩ :=
    aligned_coercivity_domination hq hu₀_weak hy_neg hcy_pos hcim_pos hy_coerc him_coerc
  set ε₁ : ℝ := β / (8 * C_dom * (‖y‖ + 1))
  have hε₁_pos : 0 < ε₁ := by positivity
  obtain ⟨δ₁, hδ₁_pos, htaylor₁⟩ := realActionPairing_first_order_expansion hq hu₀_weak ε₁ hε₁_pos
  set δ_P : ℝ := min (M / (2 * sM + 1))
    (min (β / (8 * C_dom * (K_L * (2 * ‖y‖ * ‖u₀‖ / M) + 1)))
      (M / (2 * ‖y‖ * ‖u₀‖ + 1)))
  have hδP_pos : 0 < δ_P := by positivity
  set r_align : ℝ := min δ₂ (min δ₁ δ_P)
  refine ⟨r_align, lt_min hδ₂_pos (lt_min hδ₁_pos hδP_pos), ?_⟩
  intro φ c₀ hc₀ hφ_norm him_orth hS_le a Pφ
  set h := φ - ComplexHarmonicFracSobolev.ofReal u₀
  have hφ_eq : φ = ComplexHarmonicFracSobolev.ofReal u₀ + h := by dsimp only [h]; abel
  have hh_re : h.re = φ.re - u₀ := rfl
  have hh_le_δ₂ : ‖h‖ ≤ δ₂ := hφ_norm.trans (min_le_left _ _)
  have hh_le_δ₁ : ‖h‖ ≤ δ₁ := hφ_norm.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hh_le_δP : ‖h‖ ≤ δ_P := hφ_norm.trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨ha_lb, hh_dom⟩ := hdom φ c₀ hc₀ hh_le_δ₂ him_orth hS_le
  have hre_u_lb : M / 2 ≤ ⟪u₀.toFracSobolev.toLp, φ.re.toFracSobolev.toLp⟫_ℝ := by
    have hsplit : φ.re = u₀ + h.re := by
      dsimp only [h]; rw [ComplexHarmonicFracSobolev.re_sub, ofReal_re]; abel
    rw [hsplit, InhomogFracSobolev.toFracSobolev_add, RealFracSobolev.toLp_add, inner_add_right,
      ← harmonicMass_eq_inner_self]
    have hlu : ‖u₀.toFracSobolev.toLp‖ = sM := by
      rw [← Real.sqrt_sq (norm_nonneg _), ← harmonicMass_eq_norm_toLp_sq]
    have hcs : |⟪u₀.toFracSobolev.toLp, h.re.toFracSobolev.toLp⟫_ℝ| ≤ sM * ‖h‖ := by
      calc |⟪u₀.toFracSobolev.toLp, h.re.toFracSobolev.toLp⟫_ℝ|
          ≤ ‖u₀.toFracSobolev.toLp‖ * ‖h.re.toFracSobolev.toLp‖ := abs_real_inner_le_norm _ _
        _ ≤ sM * ‖h‖ := by
            rw [hlu]
            exact mul_le_mul_of_nonneg_left ((norm_toLp_le_norm h.re).trans (norm_re_le h))
              hsM_pos.le
    have hle_M : sM * ‖h‖ ≤ M / 2 := by
      have h1 : ‖h‖ ≤ M / (2 * sM + 1) := hh_le_δP.trans (min_le_left _ _)
      have h2 : ‖h‖ * (2 * sM + 1) ≤ M := (le_div_iff₀ (by positivity)).mp h1
      have h3 : 2 * sM * ‖h‖ ≤ ‖h‖ * (2 * sM + 1) := by linarith [norm_nonneg h]
      linarith
    linarith [(abs_le.mp hcs).1]
  have hinner_y_φ : ⟪y.toFracSobolev.toLp, φ.re.toFracSobolev.toLp⟫_ℝ =
      ⟪y.toFracSobolev.toLp, h.re.toFracSobolev.toLp⟫_ℝ := by
    have hsplit : φ.re = u₀ + h.re := by
      dsimp only [h]; rw [ComplexHarmonicFracSobolev.re_sub, ofReal_re]; abel
    rw [hsplit, InhomogFracSobolev.toFracSobolev_add, RealFracSobolev.toLp_add, inner_add_right,
      real_inner_comm u₀.toFracSobolev.toLp y.toFracSobolev.toLp, hy_orth, zero_add]
  set κ := ⟪y.toFracSobolev.toLp, φ.re.toFracSobolev.toLp⟫_ℝ /
    ⟪u₀.toFracSobolev.toLp, φ.re.toFracSobolev.toLp⟫_ℝ
  have hκ_bd : |κ| ≤ (2 * ‖y‖ / M) * ‖h‖ := by
    dsimp only [κ]
    rw [hinner_y_φ, abs_div, abs_of_pos (by linarith : 0 < ⟪u₀.toFracSobolev.toLp,
      φ.re.toFracSobolev.toLp⟫_ℝ)]
    have hnum : |⟪y.toFracSobolev.toLp, h.re.toFracSobolev.toLp⟫_ℝ| ≤ ‖y‖ * ‖h‖ := by
      calc |⟪y.toFracSobolev.toLp, h.re.toFracSobolev.toLp⟫_ℝ|
          ≤ ‖y.toFracSobolev.toLp‖ * ‖h.re.toFracSobolev.toLp‖ := abs_real_inner_le_norm _ _
        _ ≤ ‖y‖ * ‖h‖ := mul_le_mul (norm_toLp_le_norm y)
            ((norm_toLp_le_norm h.re).trans (norm_re_le h)) (norm_nonneg _) (norm_nonneg y)
    calc |⟪y.toFracSobolev.toLp, h.re.toFracSobolev.toLp⟫_ℝ| /
          ⟪u₀.toFracSobolev.toLp, φ.re.toFracSobolev.toLp⟫_ℝ
        ≤ (‖y‖ * ‖h‖) / (M / 2) :=
          div_le_div₀ (by positivity) hnum (by positivity) hre_u_lb
      _ = (2 * ‖y‖ / M) * ‖h‖ := by ring
  have hPφ_norm : ‖Pφ‖ ≤ ‖y‖ + 1 := by
    have h1 : ‖Pφ‖ ≤ ‖y‖ + |κ| * ‖u₀‖ := by
      dsimp only [Pφ]
      calc ‖y - κ • u₀‖ ≤ ‖y‖ + ‖κ • u₀‖ := norm_sub_le _ _
        _ = ‖y‖ + |κ| * ‖u₀‖ := by rw [norm_smul, Real.norm_eq_abs]
    have h2 : |κ| * ‖u₀‖ ≤ 1 := by
      have h3 : ‖h‖ ≤ M / (2 * ‖y‖ * ‖u₀‖ + 1) :=
        hh_le_δP.trans ((min_le_right _ _).trans (min_le_right _ _))
      have h4 : ‖h‖ * (2 * ‖y‖ * ‖u₀‖ + 1) ≤ M := (le_div_iff₀ (by positivity)).mp h3
      have h5 : 2 * ‖y‖ * ‖u₀‖ * ‖h‖ ≤ M := by linarith [norm_nonneg h]
      calc |κ| * ‖u₀‖ ≤ ((2 * ‖y‖ / M) * ‖h‖) * ‖u₀‖ :=
            mul_le_mul_of_nonneg_right hκ_bd (norm_nonneg u₀)
        _ = (2 * ‖y‖ * ‖u₀‖ * ‖h‖) / M := by ring
        _ ≤ M / M := div_le_div_of_nonneg_right h5 hM_pos.le
        _ = 1 := div_self hM_pos.ne'
    linarith
  have hL_y : harmonicLinearizedForm q lam₀ u₀ h.re y = -β * a := by
    rw [harmonicLinearizedForm_symm q lam₀ u₀ h.re y]
    dsimp only [a, β]
    rw [← hh_re, neg_neg, mul_div_cancel₀ _ hy_neg.ne]
  have hL_Pφ : harmonicLinearizedForm q lam₀ u₀ h.re Pφ =
      -β * a - κ * harmonicLinearizedForm q lam₀ u₀ h.re u₀ := by
    have : Fact (1 ≤ ENNReal.ofReal q) := fact_one_le_ofReal_q hq.1
    have : Fact (1 ≤ ENNReal.ofReal (conjPowerExp q)) := fact_one_le_conjPowerExp hq.1
    rw [← harmonicLinearizedCLM_apply hs hq lam₀ u₀]
    dsimp only [Pφ]
    rw [map_sub, map_smul, smul_eq_mul, harmonicLinearizedCLM_apply,
      harmonicLinearizedCLM_apply, hL_y]
  have herr1 : |realActionPairing q lam₀ φ Pφ - harmonicLinearizedForm q lam₀ u₀ h.re Pφ| ≤
      (β / 8) * |a| := by
    have h1 := htaylor₁ h hh_le_δ₁ Pφ
    rw [← hφ_eq] at h1
    calc |realActionPairing q lam₀ φ Pφ - harmonicLinearizedForm q lam₀ u₀ h.re Pφ|
        ≤ ε₁ * ‖h‖ * ‖Pφ‖ := h1
      _ ≤ ε₁ * (C_dom * |a|) * (‖y‖ + 1) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hh_dom hε₁_pos.le) hPφ_norm
            (norm_nonneg Pφ) (by positivity)
      _ = (β / 8) * |a| := by
          dsimp only [ε₁]; field_simp [hCdom_pos.ne', (show ‖y‖ + 1 ≠ 0 by positivity)]
  have herr2 : |κ * harmonicLinearizedForm q lam₀ u₀ h.re u₀| ≤ (β / 8) * |a| := by
    have h1 : |κ * harmonicLinearizedForm q lam₀ u₀ h.re u₀| ≤
        K_L * (2 * ‖y‖ * ‖u₀‖ / M) * ‖h‖ * ‖h‖ := by
      rw [abs_mul]
      calc |κ| * |harmonicLinearizedForm q lam₀ u₀ h.re u₀|
          ≤ ((2 * ‖y‖ / M) * ‖h‖) * (K_L * ‖h.re‖ * ‖u₀‖) :=
            mul_le_mul hκ_bd (hKL_bd h.re u₀) (abs_nonneg _) (by positivity)
        _ ≤ ((2 * ‖y‖ / M) * ‖h‖) * (K_L * ‖h‖ * ‖u₀‖) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (norm_re_le h) hKL_nn)
                (norm_nonneg u₀)) (by positivity)
        _ = K_L * (2 * ‖y‖ * ‖u₀‖ / M) * ‖h‖ * ‖h‖ := by ring
    have h2 : ‖h‖ ≤ β / (8 * C_dom * (K_L * (2 * ‖y‖ * ‖u₀‖ / M) + 1)) :=
      hh_le_δP.trans ((min_le_right _ _).trans (min_le_left _ _))
    have h3 : (K_L * (2 * ‖y‖ * ‖u₀‖ / M) + 1) * ‖h‖ ≤ β / (8 * C_dom) := by
      have hden : 0 < 8 * C_dom * (K_L * (2 * ‖y‖ * ‖u₀‖ / M) + 1) := by positivity
      have hmul := (le_div_iff₀ hden).mp h2
      rw [le_div_iff₀ (by positivity : (0 : ℝ) < 8 * C_dom)]
      linarith
    have hle1 : K_L * (2 * ‖y‖ * ‖u₀‖ / M) * ‖h‖ ≤
        (K_L * (2 * ‖y‖ * ‖u₀‖ / M) + 1) * ‖h‖ :=
      mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg h)
    calc |κ * harmonicLinearizedForm q lam₀ u₀ h.re u₀|
        ≤ K_L * (2 * ‖y‖ * ‖u₀‖ / M) * ‖h‖ * ‖h‖ := h1
      _ ≤ (K_L * (2 * ‖y‖ * ‖u₀‖ / M) + 1) * ‖h‖ * (C_dom * |a|) :=
          mul_le_mul hle1 hh_dom (norm_nonneg h) (by positivity)
      _ ≤ (β / (8 * C_dom)) * (C_dom * |a|) :=
          mul_le_mul_of_nonneg_right h3 (by positivity)
      _ = (β / 8) * |a| := by field_simp [hCdom_pos.ne']
  have htotal : |realActionPairing q lam₀ φ Pφ - (-β * a)| ≤ (β / 4) * |a| := by
    have hsplit : realActionPairing q lam₀ φ Pφ - (-β * a) =
        (realActionPairing q lam₀ φ Pφ - harmonicLinearizedForm q lam₀ u₀ h.re Pφ) -
          κ * harmonicLinearizedForm q lam₀ u₀ h.re u₀ := by rw [hL_Pφ]; ring
    rw [hsplit]
    exact (abs_sub _ _).trans (by linarith)
  refine ⟨ha_lb, fun ha_pos ↦ ?_, fun ha_neg ↦ ?_⟩
  · rw [abs_of_pos ha_pos] at htotal
    have h1 := (abs_le.mp htotal).2
    have h2 : 0 < β * a := mul_pos hβ_pos ha_pos
    have h3 : -β * a + β / 4 * a = -(β / 2) * a - (β * a) / 4 := by ring
    linarith
  · rw [abs_of_neg ha_neg] at htotal
    have h1 := (abs_le.mp htotal).1
    have h2 : 0 < β * (-a) := mul_pos hβ_pos (neg_pos.mpr ha_neg)
    have h3 : -β * a - β / 4 * (-a) = β / 2 * (-a) + (β * (-a)) / 4 := by ring
    linarith

private lemma exists_mass_preserving_lower_action_data [Nontrivial E] {s q lam₀ : ℝ} {hs : 0 < s}
    (hq : IsHarmonicSobolevSubcritical E s q)
    {u₀ y : HarmonicFracSobolev E hs} (hu₀_weak : IsHarmonicWeakSolution q lam₀ u₀)
    (hu₀_ne : u₀ ≠ 0) (hy_ne : y ≠ 0)
    (hy_neg : harmonicLinearizedQuadForm q lam₀ u₀ y < 0)
    {δ_orb : ℝ} (hδorb_pos : 0 < δ_orb) :
    ∃ ψ₀ : ComplexHarmonicFracSobolev E hs,
      ‖ψ₀ - ComplexHarmonicFracSobolev.ofReal u₀‖ < δ_orb ∧
      complexHarmonicAction q lam₀ ψ₀ <
        complexHarmonicAction q lam₀ (ComplexHarmonicFracSobolev.ofReal u₀) := by
  set M := harmonicMass u₀
  have hM_pos : 0 < M := harmonicMass_pos_of_ne_zero hu₀_ne
  set My : ℝ := harmonicMass y
  have hMy_pos : 0 < My := harmonicMass_pos_of_ne_zero hy_ne
  set β : ℝ := -harmonicLinearizedQuadForm q lam₀ u₀ y
  have hβ_pos : 0 < β := by dsimp only [β]; linarith
  obtain ⟨K_L, hKL_nn, hKL_bd⟩ := exists_linearizedForm_bound hq (lam := lam₀) u₀
  set B_h : ℝ := ‖y‖ + (My / M) * ‖u₀‖ + 1
  have hBh_pos : 0 < B_h := by positivity
  set ε₃ : ℝ := β / (32 * B_h ^ 2)
  have hε₃_pos : 0 < ε₃ := by positivity
  obtain ⟨δ₃, hδ₃_pos, htaylor₃⟩ :=
    complexHarmonicAction_second_order_expansion hq hu₀_weak ε₃ hε₃_pos
  set K_u : ℝ := K_L * ‖u₀‖ * ‖y‖ + K_L * ‖u₀‖ ^ 2 + 1
  have hKu_pos : 0 < K_u := by positivity
  set τ : ℝ := min 1 (min (min (δ_orb / (2 * B_h)) (δ₃ / (2 * B_h)))
    (min (β / (32 * (My / M) * K_u + 1)) (M / (2 * My * (‖u₀‖ + 1) + 1))))
  have hτ_pos : 0 < τ := by positivity
  have hτ_le1 : τ ≤ 1 := min_le_left _ _
  set denom : ℝ := M + τ ^ 2 * My
  have hdenom_pos : 0 < denom := by positivity
  set ρ_sc : ℝ := Real.sqrt (M / denom)
  have hρsc_pos : 0 < ρ_sc := Real.sqrt_pos.mpr (div_pos hM_pos hdenom_pos)
  have hρsc_le1 : ρ_sc ≤ 1 := by
    have hle : M / denom ≤ 1 := (div_le_one hdenom_pos).mpr
      (by dsimp only [denom]; linarith [show 0 ≤ τ ^ 2 * My by positivity])
    calc ρ_sc = Real.sqrt (M / denom) := rfl
      _ ≤ Real.sqrt 1 := Real.sqrt_le_sqrt hle
      _ = 1 := Real.sqrt_one
  have h1_sub_ρsc : 0 ≤ 1 - ρ_sc ∧ 1 - ρ_sc ≤ (My / M) * τ ^ 2 := by
    refine ⟨by linarith, ?_⟩
    have hsq : ρ_sc ^ 2 = M / denom := Real.sq_sqrt (div_pos hM_pos hdenom_pos).le
    have hdiff : 1 - ρ_sc ^ 2 = (τ ^ 2 * My) / denom := by
      rw [hsq]; dsimp only [denom]; field_simp [hdenom_pos.ne']; ring
    have h1 : 1 - ρ_sc ≤ 1 - ρ_sc ^ 2 := by nlinarith [hρsc_pos, hρsc_le1]
    have h2 : (τ ^ 2 * My) / denom ≤ (My / M) * τ ^ 2 := by
      have : M ≤ denom := by dsimp only [denom]; linarith [show 0 ≤ τ ^ 2 * My by positivity]
      calc (τ ^ 2 * My) / denom ≤ (τ ^ 2 * My) / M :=
            div_le_div_of_nonneg_left (by positivity) hM_pos this
        _ = (My / M) * τ ^ 2 := by ring
    exact h1.trans (by linarith)
  set w₀ : HarmonicFracSobolev E hs := ρ_sc • (u₀ + τ • y)
  set ψ₀ : ComplexHarmonicFracSobolev E hs := ComplexHarmonicFracSobolev.ofReal w₀
  set h₀ : ComplexHarmonicFracSobolev E hs := ψ₀ - ComplexHarmonicFracSobolev.ofReal u₀
  have hh₀_re : h₀.re = (ρ_sc - 1) • u₀ + (ρ_sc * τ) • y := by
    dsimp only [h₀, ψ₀, w₀]
    rw [ComplexHarmonicFracSobolev.re_sub, ofReal_re, ofReal_re]
    module
  have hh₀_im : h₀.im = 0 := by
    dsimp only [h₀, ψ₀]; rw [ComplexHarmonicFracSobolev.im_sub, ofReal_im, ofReal_im, sub_self]
  have hh₀_norm_eq : ‖h₀‖ = ‖h₀.re‖ := by
    refine le_antisymm (le_of_sq_le_sq ?_ (norm_nonneg _)) (norm_re_le h₀)
    rw [ComplexHarmonicFracSobolev.norm_sq_eq, hh₀_im, norm_zero, zero_pow two_ne_zero, add_zero]
  have hh₀_norm_le : ‖h₀‖ ≤ τ * B_h := by
    rw [hh₀_norm_eq, hh₀_re]
    have hτ2 : τ ^ 2 ≤ τ := by nlinarith [hτ_pos, hτ_le1]
    calc ‖(ρ_sc - 1) • u₀ + (ρ_sc * τ) • y‖
        ≤ ‖(ρ_sc - 1) • u₀‖ + ‖(ρ_sc * τ) • y‖ := norm_add_le _ _
      _ = |ρ_sc - 1| * ‖u₀‖ + |ρ_sc * τ| * ‖y‖ := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
      _ = (1 - ρ_sc) * ‖u₀‖ + (ρ_sc * τ) * ‖y‖ := by
          rw [abs_sub_comm, abs_of_nonneg h1_sub_ρsc.1, abs_of_pos (mul_pos hρsc_pos hτ_pos)]
      _ ≤ ((My / M) * τ ^ 2) * ‖u₀‖ + (1 * τ) * ‖y‖ :=
          add_le_add (mul_le_mul_of_nonneg_right h1_sub_ρsc.2 (norm_nonneg u₀))
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hρsc_le1 hτ_pos.le)
              (norm_nonneg y))
      _ ≤ ((My / M) * τ) * ‖u₀‖ + τ * ‖y‖ := by
          have : (My / M) * τ ^ 2 * ‖u₀‖ ≤ (My / M) * τ * ‖u₀‖ :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hτ2 (by positivity))
              (norm_nonneg u₀)
          linarith
      _ ≤ τ * B_h := by dsimp only [B_h]; linarith [hτ_pos]
  have hh₀_lt_δorb : ‖h₀‖ < δ_orb := by
    have h1 : τ ≤ δ_orb / (2 * B_h) :=
      (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
    have h2 : τ * (2 * B_h) ≤ δ_orb := (le_div_iff₀ (by positivity)).mp h1
    have h3 : τ * B_h < τ * (2 * B_h) := by linarith [mul_pos hτ_pos hBh_pos]
    linarith
  have hh₀_le_δ₃ : ‖h₀‖ ≤ δ₃ := by
    have h1 : τ ≤ δ₃ / (2 * B_h) :=
      (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
    have h2 : τ * (2 * B_h) ≤ δ₃ := (le_div_iff₀ (by positivity)).mp h1
    have h3 : τ * B_h ≤ τ * (2 * B_h) := by linarith [mul_pos hτ_pos hBh_pos]
    linarith
  refine ⟨ψ₀, hh₀_lt_δorb, ?_⟩
  have htay := (abs_le.mp (htaylor₃ h₀ hh₀_le_δ₃)).2
  have hψ₀_eq : ComplexHarmonicFracSobolev.ofReal u₀ + h₀ = ψ₀ := by dsimp only [h₀]; abel
  rw [hψ₀_eq] at htay
  have him0 : harmonicImagQuadForm q lam₀ u₀ h₀.im = 0 := by
    rw [hh₀_im, harmonicImagQuadForm_def, ← harmonicShiftedFormCLM_self (E := E) hs lam₀ 0]
    simp [InhomogFracSobolev.toFracSobolev_zero, RealFracSobolev.toLp_zero]
  have hL_exp : harmonicLinearizedQuadForm q lam₀ u₀ h₀.re =
      (ρ_sc * τ) ^ 2 * (-β) +
      2 * (ρ_sc - 1) * (ρ_sc * τ) * harmonicLinearizedForm q lam₀ u₀ u₀ y +
      (ρ_sc - 1) ^ 2 * harmonicLinearizedQuadForm q lam₀ u₀ u₀ := by
    have : Fact (1 ≤ ENNReal.ofReal q) := fact_one_le_ofReal_q hq.1
    have : Fact (1 ≤ ENNReal.ofReal (conjPowerExp q)) := fact_one_le_conjPowerExp hq.1
    rw [hh₀_re, ← harmonicLinearizedForm_self, ← harmonicLinearizedCLM_apply hs hq lam₀ u₀]
    simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul,
      harmonicLinearizedCLM_apply, harmonicLinearizedForm_self]
    rw [harmonicLinearizedForm_symm q lam₀ u₀ y u₀]
    dsimp only [β]; ring
  have hMyτ_le : (My / M) * τ ≤ 1 / 2 := by
    have h1 : τ ≤ M / (2 * My * (‖u₀‖ + 1) + 1) :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    have h2 : τ * (2 * My * (‖u₀‖ + 1) + 1) ≤ M := (le_div_iff₀ (by positivity)).mp h1
    have h3 : 2 * My * τ ≤ M := by
      have : 0 ≤ 2 * My * τ * ‖u₀‖ := by positivity
      linarith
    calc (My / M) * τ = (My * τ) / M := by ring
      _ ≤ (M / 2) / M := div_le_div_of_nonneg_right (by linarith) hM_pos.le
      _ = 1 / 2 := by field_simp [hM_pos.ne']
  have hρsc_lb : 1 / 2 ≤ ρ_sc := by
    have : (My / M) * τ ^ 2 ≤ 1 / 2 := by
      calc (My / M) * τ ^ 2 = ((My / M) * τ) * τ := by ring
        _ ≤ (1 / 2) * 1 := mul_le_mul hMyτ_le hτ_le1 hτ_pos.le (by positivity)
        _ = 1 / 2 := mul_one _
    linarith [h1_sub_ρsc.2]
  have hmain_neg : (ρ_sc * τ) ^ 2 * (-β) ≤ -(β / 4) * τ ^ 2 := by
    have hsq : (1 / 4 : ℝ) * τ ^ 2 ≤ (ρ_sc * τ) ^ 2 := by
      have h1 : (1 / 2 : ℝ) * τ ≤ ρ_sc * τ := mul_le_mul_of_nonneg_right hρsc_lb hτ_pos.le
      have h2 := pow_le_pow_left₀ (by positivity) h1 2
      linarith [show ((1 / 2 : ℝ) * τ) ^ 2 = (1 / 4) * τ ^ 2 by ring]
    have hmul := mul_le_mul_of_nonneg_left hsq hβ_pos.le
    linarith
  have hcross_bd : |2 * (ρ_sc - 1) * (ρ_sc * τ) * harmonicLinearizedForm q lam₀ u₀ u₀ y +
      (ρ_sc - 1) ^ 2 * harmonicLinearizedQuadForm q lam₀ u₀ u₀| ≤
      (β / 16) * τ ^ 2 := by
    have h1 : |2 * (ρ_sc - 1) * (ρ_sc * τ) * harmonicLinearizedForm q lam₀ u₀ u₀ y| ≤
        2 * ((My / M) * τ ^ 2) * τ * (K_L * ‖u₀‖ * ‖y‖) := by
      rw [abs_mul, abs_mul, abs_mul, show |(2 : ℝ)| = 2 by norm_num,
        abs_sub_comm, abs_of_nonneg h1_sub_ρsc.1, abs_of_pos (mul_pos hρsc_pos hτ_pos)]
      have hm1 : 2 * (1 - ρ_sc) ≤ 2 * ((My / M) * τ ^ 2) := by linarith [h1_sub_ρsc.2]
      have hm2 : ρ_sc * τ ≤ 1 * τ := mul_le_mul_of_nonneg_right hρsc_le1 hτ_pos.le
      have hm12 := mul_le_mul hm1 hm2 (mul_pos hρsc_pos hτ_pos).le (by positivity)
      calc 2 * (1 - ρ_sc) * (ρ_sc * τ) * |harmonicLinearizedForm q lam₀ u₀ u₀ y|
          ≤ 2 * ((My / M) * τ ^ 2) * (1 * τ) * (K_L * ‖u₀‖ * ‖y‖) :=
            mul_le_mul hm12 (hKL_bd u₀ y) (abs_nonneg _) (by positivity)
        _ = 2 * ((My / M) * τ ^ 2) * τ * (K_L * ‖u₀‖ * ‖y‖) := by ring
    have h2_cube : |(ρ_sc - 1) ^ 2 * harmonicLinearizedQuadForm q lam₀ u₀ u₀| ≤
        ((My / M) * τ ^ 2) * τ * (K_L * ‖u₀‖ ^ 2) := by
      rw [abs_mul, abs_pow, abs_sub_comm, abs_of_nonneg h1_sub_ρsc.1,
        ← harmonicLinearizedForm_self]
      have h1m_le_τ : 1 - ρ_sc ≤ τ := by
        calc 1 - ρ_sc ≤ (My / M) * τ ^ 2 := h1_sub_ρsc.2
          _ = ((My / M) * τ) * τ := by ring
          _ ≤ (1 / 2) * τ := mul_le_mul_of_nonneg_right hMyτ_le hτ_pos.le
          _ ≤ τ := by linarith
      have hsq : (1 - ρ_sc) ^ 2 ≤ ((My / M) * τ ^ 2) * τ := by
        rw [sq]
        exact mul_le_mul h1_sub_ρsc.2 h1m_le_τ h1_sub_ρsc.1 (by positivity)
      calc (1 - ρ_sc) ^ 2 * |harmonicLinearizedForm q lam₀ u₀ u₀ u₀|
          ≤ ((My / M) * τ ^ 2) * τ * (K_L * ‖u₀‖ * ‖u₀‖) :=
            mul_le_mul hsq (hKL_bd u₀ u₀) (abs_nonneg _) (by positivity)
        _ = ((My / M) * τ ^ 2) * τ * (K_L * ‖u₀‖ ^ 2) := by ring
    have hτ_Ku : τ * (32 * (My / M) * K_u) ≤ β := by
      have h3 : τ ≤ β / (32 * (My / M) * K_u + 1) :=
        (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
      have h4 : τ * (32 * (My / M) * K_u + 1) ≤ β := (le_div_iff₀ (by positivity)).mp h3
      linarith
    have hsum_le : |2 * (ρ_sc - 1) * (ρ_sc * τ) * harmonicLinearizedForm q lam₀ u₀ u₀ y +
        (ρ_sc - 1) ^ 2 * harmonicLinearizedQuadForm q lam₀ u₀ u₀| ≤
        2 * (My / M) * K_u * τ ^ 3 := by
      have htri := abs_add_le
        (2 * (ρ_sc - 1) * (ρ_sc * τ) * harmonicLinearizedForm q lam₀ u₀ u₀ y)
        ((ρ_sc - 1) ^ 2 * harmonicLinearizedQuadForm q lam₀ u₀ u₀)
      have hpad1 : 0 ≤ (My / M) * τ ^ 3 * (K_L * ‖u₀‖ ^ 2) := by positivity
      have hpad2 : 0 ≤ 2 * (My / M) * τ ^ 3 := by positivity
      dsimp only [K_u]
      linarith [htri, h1, h2_cube, hpad1, hpad2]
    calc _ ≤ 2 * (My / M) * K_u * τ ^ 3 := hsum_le
      _ = (1 / 16) * (τ * (32 * (My / M) * K_u)) * τ ^ 2 := by ring
      _ ≤ (1 / 16) * β * τ ^ 2 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hτ_Ku (by positivity)) (sq_nonneg τ)
      _ = (β / 16) * τ ^ 2 := by ring
  have hε₃_bd : ε₃ * ‖h₀‖ ^ 2 ≤ (β / 32) * τ ^ 2 := by
    have hsq : ‖h₀‖ ^ 2 ≤ (τ * B_h) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg h₀) hh₀_norm_le 2
    calc ε₃ * ‖h₀‖ ^ 2 ≤ ε₃ * (τ * B_h) ^ 2 := mul_le_mul_of_nonneg_left hsq hε₃_pos.le
      _ = (β / 32) * τ ^ 2 := by dsimp only [ε₃]; field_simp [hBh_pos.ne']
  have hL_ub : harmonicLinearizedQuadForm q lam₀ u₀ h₀.re ≤ -(3 * β / 16) * τ ^ 2 := by
    rw [hL_exp]; linarith [(abs_le.mp hcross_bd).2]
  have hτ2_pos : 0 < τ ^ 2 := sq_pos_of_pos hτ_pos
  have hβτ : 0 < (β / 16) * τ ^ 2 := by positivity
  linarith [htay, him0, hL_ub, hε₃_bd, hβτ]

/-- **Grillakis–Shatah–Strauss orbital instability criterion under local Cauchy well-posedness**
(strictly under standard Lean axioms `[propext, Classical.choice, Quot.sound]`): for any
`0 < s ≤ 1`, `2 < q < 2^*_s`, and `lam₀ < harmonicFirstEigenvalue E hs`, if the focusing
harmonic fractional NLS is locally well-posed in `ComplexHarmonicFracSobolev E hs` with energy
conservation and the maximal lifespan blow-up alternative, and the differentiable positive
ground-state branch `u` satisfies `IsHarmonicNondegenerate q lam₀ (u lam₀)` and
`0 < deriv (fun lam ↦ harmonicMass (u lam)) lam₀`, then `u lam₀` is orbitally unstable. -/
theorem orbitalUnstable_of_pos_slope [Nontrivial E] {s q lam₀ : ℝ} {hs : 0 < s}
    (hs₁ : s ≤ 1) (hq : IsHarmonicSobolevSubcritical E s q)
    (hlwp : ∀ ψ₀ : ComplexHarmonicFracSobolev E hs,
      ∃ (T : ℝ≥0∞) (ψ : ℝ → ComplexHarmonicFracSobolev E hs),
        ψ 0 = ψ₀ ∧
        IsHarmonicFracNLSSolutionOn hs q T ψ ∧
        ContinuousOn ψ {t : ℝ | 0 ≤ t ∧ ENNReal.ofReal t < T} ∧
        (∀ t ∈ {τ : ℝ | 0 ≤ τ ∧ ENNReal.ofReal τ < T},
          (ψ t).hamiltonianEnergy q = (ψ 0).hamiltonianEnergy q) ∧
        (T < ⊤ → ¬ ∃ M : ℝ, ∀ t ∈ {τ : ℝ | 0 ≤ τ ∧ ENNReal.ofReal τ < T}, ‖ψ t‖ ≤ M))
    (hlam₀ : lam₀ < harmonicFirstEigenvalue E hs)
    {u : ℝ → HarmonicFracSobolev E hs}
    (hu_branch : ∀ lam < harmonicFirstEigenvalue E hs,
      IsPositiveHarmonicGroundState q lam (u lam))
    (hnd : IsHarmonicNondegenerate q lam₀ (u lam₀))
    (hu_diff : DifferentiableAt ℝ u lam₀)
    (hslope : 0 < deriv (fun lam ↦ harmonicMass (u lam)) lam₀) :
    IsHarmonicOrbitallyUnstable hs q (u lam₀) := by
  set u₀ := u lam₀
  have hu₀_pos : IsPositiveHarmonicGroundState q lam₀ u₀ := hu_branch lam₀ hlam₀
  have hu₀_ne : u₀ ≠ 0 := hu₀_pos.1.1
  have hu₀_weak : IsHarmonicWeakSolution q lam₀ u₀ := hu₀_pos.1.2.1
  set M := harmonicMass u₀
  have hM_pos : 0 < M := harmonicMass_pos_of_ne_zero hu₀_ne
  set sM := Real.sqrt M
  have hsM_pos : 0 < sM := Real.sqrt_pos.mpr hM_pos
  have hsM_sq : sM ^ 2 = M := Real.sq_sqrt hM_pos.le
  -- Step 1: Spectral data `(y, c_y)` and `c_im`.
  obtain ⟨y, c_y, hcy_pos, hy_orth, hy_neg, hy_coerc⟩ :=
    exists_neg_dir_and_coercive_of_pos_slope hq hlam₀ hu_branch hnd hu_diff hslope
  obtain ⟨c_im, hcim_pos, him_coerc⟩ :=
    exists_pos_coercive_imagForm hs₁ hq hlam₀ hu₀_pos
  set β : ℝ := -harmonicLinearizedQuadForm q lam₀ u₀ y
  have hβ_pos : 0 < β := by dsimp only [β]; linarith
  have hy_ne : y ≠ 0 := by
    intro h0
    have hL0 : harmonicLinearizedQuadForm q lam₀ u₀ y = 0 := by
      rw [h0, harmonicLinearizedQuadForm_def, ← harmonicShiftedFormCLM_self (E := E) hs lam₀ 0]
      simp [InhomogFracSobolev.toFracSobolev_zero, RealFracSobolev.toLp_zero]
    linarith
  -- Step 2: Action coercivity / domination of `‖h‖` by `|a|` and first-order derivative sign.
  obtain ⟨r_align, hralign_pos, hkey_aligned⟩ :=
    aligned_coercivity_and_deriv_sign hq hu₀_weak hu₀_ne hy_orth hy_neg hcy_pos hcim_pos
      hy_coerc him_coerc
  -- Step 3: Assume orbital stability for contradiction.
  intro hstable
  set C_al : ℝ := 1 + 4 * ‖u₀‖ / sM
  have hCal_pos : 0 < C_al := by positivity
  set ε_orb : ℝ := min (sM / 4) (r_align / C_al)
  have hεorb_pos : 0 < ε_orb := lt_min (by positivity) (div_pos hralign_pos hCal_pos)
  obtain ⟨δ_orb, hδorb_pos, horb⟩ := hstable ε_orb hεorb_pos
  -- Step 4: Construct initial data `ψ₀` near `ofReal u₀` with `S(ψ₀) < S(u₀)`.
  obtain ⟨ψ₀, hh₀_lt_δorb, hS_strict⟩ :=
    exists_mass_preserving_lower_action_data hq hu₀_weak hu₀_ne hy_ne hy_neg hδorb_pos
  set c₀ : ℝ := complexHarmonicAction q lam₀ (ComplexHarmonicFracSobolev.ofReal u₀) -
    complexHarmonicAction q lam₀ ψ₀
  have hc₀_pos : 0 < c₀ := sub_pos.mpr hS_strict
  -- Step 5: Obtain the local solution `(T, ψ)` from `hlwp`, deduce `T = ⊤` via blow-up alternative,
  -- and derive a contradiction via the Lyapunov functional `A(t)`.
  obtain ⟨T, ψ, hψ0, hsol, hcont, henergy, hblowup⟩ := hlwp ψ₀
  have horb_ψ : ∀ t ∈ {τ : ℝ | 0 ≤ τ ∧ ENNReal.ofReal τ < T},
      ∃ θ : ℝ, ‖ψ t - ComplexHarmonicFracSobolev.phaseRotate θ
        (ComplexHarmonicFracSobolev.ofReal u₀)‖ < ε_orb :=
    horb T ψ hsol (by rw [hψ0]; exact hh₀_lt_δorb)
  have hnorm_bd : ∀ t ∈ {τ : ℝ | 0 ≤ τ ∧ ENNReal.ofReal τ < T}, ‖ψ t‖ ≤ ‖u₀‖ + ε_orb := by
    intro t ht
    obtain ⟨θ, hθ⟩ := horb_ψ t ht
    have htri : ‖ψ t‖ ≤ ‖ψ t - ComplexHarmonicFracSobolev.phaseRotate θ
        (ComplexHarmonicFracSobolev.ofReal u₀)‖ +
        ‖ComplexHarmonicFracSobolev.phaseRotate θ (ComplexHarmonicFracSobolev.ofReal u₀)‖ := by
      simpa using norm_add_le (ψ t - ComplexHarmonicFracSobolev.phaseRotate θ
        (ComplexHarmonicFracSobolev.ofReal u₀))
        (ComplexHarmonicFracSobolev.phaseRotate θ (ComplexHarmonicFracSobolev.ofReal u₀))
    rw [ComplexHarmonicFracSobolev.norm_phaseRotate, ComplexHarmonicFracSobolev.norm_ofReal] at htri
    linarith
  have hT_top : T = ⊤ := by
    by_contra hne
    exact hblowup (lt_top_iff_ne_top.mpr hne) ⟨‖u₀‖ + ε_orb, hnorm_bd⟩
  subst hT_top
  have hset : {τ : ℝ | 0 ≤ τ ∧ ENNReal.ofReal τ < (⊤ : ℝ≥0∞)} = Ici (0 : ℝ) := by
    ext τ; simp [ENNReal.ofReal_lt_top]
  rw [hset] at hcont henergy horb_ψ hnorm_bd
  -- Define `z(t)`, `w(t)`, `A(t)`, and aligned profile `φ(t)` on `Ici 0`.
  set z : ℝ → ℂ := fun t ↦ ⟪(ComplexHarmonicFracSobolev.ofReal u₀).toLp, (ψ t).toLp⟫_ℂ
  set w : ℝ → ℂ := fun t ↦ ⟪(ComplexHarmonicFracSobolev.ofReal y).toLp, (ψ t).toLp⟫_ℂ
  set A : ℝ → ℝ := fun t ↦ ((z t).im * (w t).re - (z t).re * (w t).im) / ‖z t‖
  set φ : ℝ → ComplexHarmonicFracSobolev E hs := fun t ↦
    ComplexHarmonicFracSobolev.phaseRotate (-(z t).arg) (ψ t)
  set a : ℝ → ℝ := fun t ↦
    harmonicLinearizedForm q lam₀ u₀ y ((φ t).re - u₀) /
      harmonicLinearizedQuadForm q lam₀ u₀ y
  set P : ℝ → HarmonicFracSobolev E hs := fun t ↦
    y - (⟪y.toFracSobolev.toLp, (φ t).re.toFracSobolev.toLp⟫_ℝ /
      ⟪u₀.toFracSobolev.toLp, (φ t).re.toFracSobolev.toLp⟫_ℝ) • u₀
  -- Step 5a: For every `t ≥ 0`, `‖z t‖ ≥ (3/4) M > 0`, `φ t` is `L²`-aligned and within `r_align`.
  have hz_lb : ∀ t : ℝ, 0 ≤ t → (3 / 4) * M ≤ ‖z t‖ := fun t ht ↦ by
    obtain ⟨θ, hθ⟩ := horb_ψ t ht
    set ψr := ComplexHarmonicFracSobolev.phaseRotate (-θ) (ψ t)
    set hr := ψr - ComplexHarmonicFracSobolev.ofReal u₀
    have hhr_norm : ‖hr‖ ≤ sM / 4 := by
      have heq : hr = ComplexHarmonicFracSobolev.phaseRotate (-θ)
          (ψ t - ComplexHarmonicFracSobolev.phaseRotate θ
            (ComplexHarmonicFracSobolev.ofReal u₀)) := by
        dsimp only [hr, ψr]
        rw [phaseRotate_sub, phaseRotate_add_angle, neg_add_cancel, phaseRotate_zero]
      rw [heq, ComplexHarmonicFracSobolev.norm_phaseRotate]
      exact hθ.le.trans (min_le_left _ _)
    have hznorm_eq : ‖z t‖ = ‖⟪(ComplexHarmonicFracSobolev.ofReal u₀).toLp, ψr.toLp⟫_ℂ‖ := by
      dsimp only [z, ψr]
      rw [ComplexHarmonicFracSobolev.toLp_phaseRotate, inner_smul_right, norm_mul,
        Complex.norm_exp_ofReal_mul_I, one_mul]
    have hre_lb : (3 / 4) * M ≤ ⟪u₀.toFracSobolev.toLp, ψr.re.toFracSobolev.toLp⟫_ℝ := by
      have hsplit : ψr.re = u₀ + hr.re := by
        dsimp only [hr]; rw [ComplexHarmonicFracSobolev.re_sub, ofReal_re]; abel
      rw [hsplit, InhomogFracSobolev.toFracSobolev_add, RealFracSobolev.toLp_add, inner_add_right,
        ← harmonicMass_eq_inner_self]
      have hlu : ‖u₀.toFracSobolev.toLp‖ = sM := by
        rw [← Real.sqrt_sq (norm_nonneg _), ← harmonicMass_eq_norm_toLp_sq]
      have hcs : |⟪u₀.toFracSobolev.toLp, hr.re.toFracSobolev.toLp⟫_ℝ| ≤ sM * (sM / 4) := by
        calc |⟪u₀.toFracSobolev.toLp, hr.re.toFracSobolev.toLp⟫_ℝ|
            ≤ ‖u₀.toFracSobolev.toLp‖ * ‖hr.re.toFracSobolev.toLp‖ := abs_real_inner_le_norm _ _
          _ ≤ sM * (sM / 4) := by
              rw [hlu]
              exact mul_le_mul_of_nonneg_left
                ((norm_toLp_le_norm hr.re).trans ((norm_re_le hr).trans hhr_norm)) hsM_pos.le
      have hsq4 : sM * (sM / 4) = (1 / 4) * M := by nlinarith [hsM_sq]
      linarith [(abs_le.mp hcs).1]
    calc (3 / 4) * M ≤ (⟪(ComplexHarmonicFracSobolev.ofReal u₀).toLp, ψr.toLp⟫_ℂ).re := by
          rw [(inner_ofReal_toLp_re u₀ ψr).1]; exact hre_lb
      _ ≤ ‖⟪(ComplexHarmonicFracSobolev.ofReal u₀).toLp, ψr.toLp⟫_ℂ‖ := Complex.re_le_norm _
      _ = ‖z t‖ := hznorm_eq.symm
  have hz_ne : ∀ t : ℝ, 0 ≤ t → z t ≠ 0 := fun t ht ↦
    norm_pos_iff.mp (lt_of_lt_of_le (by positivity) (hz_lb t ht))
  have hφ_align : ∀ t : ℝ, 0 ≤ t →
      0 ≤ ⟪(φ t).re.toFracSobolev.toLp, u₀.toFracSobolev.toLp⟫_ℝ ∧
      ⟪(φ t).im.toFracSobolev.toLp, u₀.toFracSobolev.toLp⟫_ℝ = 0 := fun t ht ↦ by
    have hne := hz_ne t ht
    have hcos : Real.cos (-(z t).arg) = (z t).re / ‖z t‖ := by
      rw [Real.cos_neg, Complex.cos_arg hne]
    have hsin : Real.sin (-(z t).arg) = -(z t).im / ‖z t‖ := by
      rw [Real.sin_neg, Complex.sin_arg, neg_div]
    have hr_pos : 0 < ‖z t‖ := norm_pos_iff.mpr hne
    have hzr : ⟪(ψ t).re.toFracSobolev.toLp, u₀.toFracSobolev.toLp⟫_ℝ = (z t).re := by
      rw [real_inner_comm]; exact (inner_ofReal_toLp_re u₀ (ψ t)).1.symm
    have hzi : ⟪(ψ t).im.toFracSobolev.toLp, u₀.toFracSobolev.toLp⟫_ℝ = (z t).im := by
      rw [real_inner_comm]; exact (inner_ofReal_toLp_re u₀ (ψ t)).2.symm
    constructor
    · dsimp only [φ]
      rw [phaseRotate_re, hcos, hsin, InhomogFracSobolev.toFracSobolev_sub,
        InhomogFracSobolev.toFracSobolev_smul, InhomogFracSobolev.toFracSobolev_smul,
        RealFracSobolev.toLp_sub, RealFracSobolev.toLp_smul, RealFracSobolev.toLp_smul,
        inner_sub_left, inner_smul_left, inner_smul_left, conj_trivial, conj_trivial, hzr, hzi]
      have : (z t).re / ‖z t‖ * (z t).re - -(z t).im / ‖z t‖ * (z t).im =
          ((z t).re ^ 2 + (z t).im ^ 2) / ‖z t‖ := by ring
      rw [this]; positivity
    · dsimp only [φ]
      rw [phaseRotate_im, hcos, hsin, InhomogFracSobolev.toFracSobolev_add,
        InhomogFracSobolev.toFracSobolev_smul, InhomogFracSobolev.toFracSobolev_smul,
        RealFracSobolev.toLp_add, RealFracSobolev.toLp_smul, RealFracSobolev.toLp_smul,
        inner_add_left, inner_smul_left, inner_smul_left, conj_trivial, conj_trivial, hzr, hzi]
      ring
  have hφ_close : ∀ t : ℝ, 0 ≤ t →
      ‖φ t - ComplexHarmonicFracSobolev.ofReal u₀‖ ≤ r_align := fun t ht ↦ by
    obtain ⟨θ, hθ⟩ := horb_ψ t ht
    obtain ⟨hre_nn, him_eq⟩ := hφ_align t ht
    have h1 := norm_sub_ofReal_le_of_L2_aligned hu₀_ne (min_le_left _ _ : ε_orb ≤ sM / 4)
      hθ.le hre_nn him_eq
    have h2 : C_al * ε_orb ≤ r_align := by
      have hle : ε_orb ≤ r_align / C_al := min_le_right _ _
      exact (le_div_iff₀' hCal_pos).mp hle
    exact h1.trans h2
  have hS_φ : ∀ t : ℝ, 0 ≤ t →
      complexHarmonicAction q lam₀ (φ t) ≤
        complexHarmonicAction q lam₀ (ComplexHarmonicFracSobolev.ofReal u₀) - c₀ := fun t ht ↦ by
    have h1 : complexHarmonicAction q lam₀ (φ t) = complexHarmonicAction q lam₀ (ψ t) := by
      dsimp only [φ]
      rw [complexHarmonicAction_def, complexHarmonicAction_def,
        ComplexHarmonicFracSobolev.hamiltonianEnergy_phaseRotate,
        ComplexHarmonicFracSobolev.mass_phaseRotate]
    have h2 : complexHarmonicAction q lam₀ (ψ t) = complexHarmonicAction q lam₀ ψ₀ := by
      rw [complexHarmonicAction_def, complexHarmonicAction_def, henergy t ht,
        hsol.2.2.2.2.1 t (by rw [hset]; exact ht), hψ0]
    rw [h1, h2]; dsimp only [c₀]; linarith
  -- Apply `hkey_aligned` at every `t ≥ 0`.
  set a_lb : ℝ := Real.sqrt (c₀ / β)
  have halb_pos : 0 < a_lb := Real.sqrt_pos.mpr (div_pos hc₀_pos hβ_pos)
  set δ_star : ℝ := (β / 2) * a_lb
  have hδstar_pos : 0 < δ_star := by positivity
  have hkey_t : ∀ t : ℝ, 0 ≤ t →
      a_lb ≤ |a t| ∧
      (0 < a t → realActionPairing q lam₀ (φ t) (P t) ≤ -δ_star) ∧
      (a t < 0 → δ_star ≤ realActionPairing q lam₀ (φ t) (P t)) := fun t ht ↦ by
    obtain ⟨h1, h2, h3⟩ :=
      hkey_aligned (φ t) c₀ hc₀_pos (hφ_close t ht) (hφ_align t ht).2 (hS_φ t ht)
    refine ⟨h1, fun hap ↦ ?_, fun han ↦ ?_⟩
    · have ha_ge : a_lb ≤ a t := by rwa [abs_of_pos hap] at h1
      have := h2 hap
      dsimp only [δ_star]; nlinarith [hβ_pos]
    · have ha_ge : a_lb ≤ -a t := by rwa [abs_of_neg han] at h1
      have := h3 han
      dsimp only [δ_star]; nlinarith [hβ_pos]
  -- Step 5b: Continuity of `a` on `Ici 0` implies constant sign of `a` on `Ici 0`.
  have ha_cont : ContinuousOn a (Ici 0) := by
    have hz_cont : ContinuousOn z (Ici 0) := by
      have hlp_cont : ContinuousOn (fun t ↦ (ψ t).toLp) (Ici 0) := by
        simpa only [hset] using hsol.2.1
      exact ContinuousOn.inner continuousOn_const hlp_cont
    have hre_cont : ContinuousOn (fun t ↦ (φ t).re) (Ici 0) := by
      have hψ_re : ContinuousOn (fun t ↦ (ψ t).re) (Ici 0) :=
        ((complexReCLM hs).continuous.comp_continuousOn hcont).congr fun t _ ↦
          (complexReCLM_apply hs (ψ t)).symm
      have hψ_im : ContinuousOn (fun t ↦ (ψ t).im) (Ici 0) :=
        ((complexImCLM hs).continuous.comp_continuousOn hcont).congr fun t _ ↦
          (complexImCLM_apply hs (ψ t)).symm
      have hzr_c : ContinuousOn (fun t ↦ (z t).re) (Ici 0) :=
        Complex.continuous_re.comp_continuousOn hz_cont
      have hzi_c : ContinuousOn (fun t ↦ (z t).im) (Ici 0) :=
        Complex.continuous_im.comp_continuousOn hz_cont
      have hzn_c : ContinuousOn (fun t ↦ ‖z t‖) (Ici 0) := hz_cont.norm
      have hc_c : ContinuousOn (fun t ↦ (z t).re / ‖z t‖) (Ici 0) :=
        hzr_c.div hzn_c fun t ht ↦ norm_ne_zero_iff.mpr (hz_ne t ht)
      have hs_c : ContinuousOn (fun t ↦ (z t).im / ‖z t‖) (Ici 0) :=
        hzi_c.div hzn_c fun t ht ↦ norm_ne_zero_iff.mpr (hz_ne t ht)
      refine (hc_c.smul hψ_re |>.add (hs_c.smul hψ_im)).congr fun t ht ↦ ?_
      dsimp only [φ]
      rw [phaseRotate_re, Real.cos_neg, Complex.cos_arg (hz_ne t ht),
        Real.sin_neg, Complex.sin_arg, neg_smul, sub_neg_eq_add]
      rfl
    have : Fact (1 ≤ ENNReal.ofReal q) := fact_one_le_ofReal_q hq.1
    have : Fact (1 ≤ ENNReal.ofReal (conjPowerExp q)) := fact_one_le_conjPowerExp hq.1
    let Ly := harmonicLinearizedCLM hs hq lam₀ u₀ y
    have hLy_c : ContinuousOn (fun t ↦ Ly ((φ t).re - u₀) /
        harmonicLinearizedQuadForm q lam₀ u₀ y) (Ici 0) :=
      (Ly.continuous.comp_continuousOn (hre_cont.sub continuousOn_const)).div_const _
    exact hLy_c.congr fun t _ ↦ by dsimp only [a, Ly]; rw [harmonicLinearizedCLM_apply]
  have ha_const_sign : (∀ t : ℝ, 0 ≤ t → 0 < a t) ∨ (∀ t : ℝ, 0 ≤ t → a t < 0) := by
    have hno_zero : ∀ t : ℝ, 0 ≤ t → a t ≠ 0 := fun t ht h0 ↦ by
      have := (hkey_t t ht).1; rw [h0, abs_zero] at this; linarith
    rcases lt_or_gt_of_ne (hno_zero 0 le_rfl) with h0_neg | h0_pos
    · right
      intro t ht
      by_contra hge
      push Not at hge
      have ht_pos : 0 < a t := lt_of_le_of_ne hge (hno_zero t ht).symm
      have h0_mem : (0 : ℝ) ∈ Icc (a 0) (a t) := ⟨h0_neg.le, ht_pos.le⟩
      have hsub : Icc (0 : ℝ) t ⊆ Ici 0 := fun x hx ↦ hx.1
      obtain ⟨t₀, ht₀_mem, ht₀_eq⟩ := intermediate_value_Icc ht (ha_cont.mono hsub) h0_mem
      exact hno_zero t₀ ht₀_mem.1 ht₀_eq
    · left
      intro t ht
      by_contra hle
      push Not at hle
      have ht_neg : a t < 0 := lt_of_le_of_ne hle (hno_zero t ht)
      have h0_mem : (0 : ℝ) ∈ Icc (a t) (a 0) := ⟨ht_neg.le, h0_pos.le⟩
      have hsub : Icc (0 : ℝ) t ⊆ Ici 0 := fun x hx ↦ hx.1
      obtain ⟨t₀, ht₀_mem, ht₀_eq⟩ := intermediate_value_Icc' ht (ha_cont.mono hsub) h0_mem
      exact hno_zero t₀ ht₀_mem.1 ht₀_eq
  -- Step 5c: Uniform boundedness of `A(t)` contradicts linear growth by MVT.
  have hA_bd : ∀ t : ℝ, 0 ≤ t → |A t| ≤ ‖y‖ * (‖u₀‖ + ε_orb) := fun t ht ↦ by
    have hne := hz_ne t ht
    have hA_inner : A t = -⟪y.toFracSobolev.toLp, (φ t).im.toFracSobolev.toLp⟫_ℝ := by
      dsimp only [A, φ]
      rw [phaseRotate_im, Real.cos_neg, Complex.cos_arg hne, Real.sin_neg, Complex.sin_arg,
        InhomogFracSobolev.toFracSobolev_add, InhomogFracSobolev.toFracSobolev_smul,
        InhomogFracSobolev.toFracSobolev_smul, RealFracSobolev.toLp_add,
        RealFracSobolev.toLp_smul, RealFracSobolev.toLp_smul,
        inner_add_right, inner_smul_right, inner_smul_right,
        ← (inner_ofReal_toLp_re y (ψ t)).1, ← (inner_ofReal_toLp_re y (ψ t)).2]
      ring
    rw [hA_inner, abs_neg]
    calc |⟪y.toFracSobolev.toLp, (φ t).im.toFracSobolev.toLp⟫_ℝ|
        ≤ ‖y.toFracSobolev.toLp‖ * ‖(φ t).im.toFracSobolev.toLp‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖y‖ * ‖φ t‖ := mul_le_mul (norm_toLp_le_norm y)
          ((norm_toLp_le_norm (φ t).im).trans (norm_im_le (φ t))) (norm_nonneg _) (norm_nonneg y)
      _ = ‖y‖ * ‖ψ t‖ := by dsimp only [φ]; rw [ComplexHarmonicFracSobolev.norm_phaseRotate]
      _ ≤ ‖y‖ * (‖u₀‖ + ε_orb) := mul_le_mul_of_nonneg_left (hnorm_bd t ht) (norm_nonneg y)
  set T_star : ℝ := (2 * ‖y‖ * (‖u₀‖ + ε_orb) + 1) / δ_star
  have hTstar_pos : 0 < T_star := by positivity
  have hA_deriv : ∀ t : ℝ, 0 ≤ t → HasDerivWithinAt A (realActionPairing q lam₀ (φ t) (P t))
      (Ici 0) t := fun t ht ↦ hasDerivWithinAt_lyapunov hq u₀ y hsol ht (hz_ne t ht)
  have hA_cont : ContinuousOn A (Icc 0 T_star) := fun t ht ↦
    (hA_deriv t ht.1).continuousWithinAt.mono fun x hx ↦ hx.1
  have hA_diff : ∀ t ∈ Ioo 0 T_star, HasDerivAt A (realActionPairing q lam₀ (φ t) (P t)) t :=
    fun t ht ↦ (hA_deriv t ht.1.le).hasDerivAt (Ici_mem_nhds ht.1)
  obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope A
    (fun t ↦ realActionPairing q lam₀ (φ t) (P t)) hTstar_pos hA_cont hA_diff
  have hdiff_eq : A T_star - A 0 = realActionPairing q lam₀ (φ c) (P c) * T_star := by
    rw [sub_zero] at hc_eq
    exact ((eq_div_iff hTstar_pos.ne').mp hc_eq).symm
  have hdiff_ub : |A T_star - A 0| ≤ 2 * ‖y‖ * (‖u₀‖ + ε_orb) := by
    calc |A T_star - A 0| ≤ |A T_star| + |A 0| := abs_sub _ _
      _ ≤ ‖y‖ * (‖u₀‖ + ε_orb) + ‖y‖ * (‖u₀‖ + ε_orb) :=
          add_le_add (hA_bd T_star hTstar_pos.le) (hA_bd 0 le_rfl)
      _ = 2 * ‖y‖ * (‖u₀‖ + ε_orb) := by ring
  have hderiv_lb : δ_star ≤ |realActionPairing q lam₀ (φ c) (P c)| := by
    rcases ha_const_sign with hpos | hneg
    · have hle := (hkey_t c hc_mem.1.le).2.1 (hpos c hc_mem.1.le)
      rw [abs_of_neg (by linarith)]
      linarith
    · have hge := (hkey_t c hc_mem.1.le).2.2 (hneg c hc_mem.1.le)
      rw [abs_of_pos (by linarith)]
      exact hge
  have hdiff_lb : 2 * ‖y‖ * (‖u₀‖ + ε_orb) + 1 ≤ |A T_star - A 0| := by
    rw [hdiff_eq, abs_mul, abs_of_pos hTstar_pos]
    calc 2 * ‖y‖ * (‖u₀‖ + ε_orb) + 1 = δ_star * T_star := by
          dsimp only [T_star]; field_simp [hδstar_pos.ne']
      _ ≤ |realActionPairing q lam₀ (φ c) (P c)| * T_star :=
          mul_le_mul_of_nonneg_right hderiv_lb hTstar_pos.le
  linarith

end OrbitalInstability

end PaperLib.RealFracSobolev

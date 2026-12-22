module

public import PaperLib.Analysis.Sobolev.Microlocal.Regularity
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.Distribution.TestFunction
import Mathlib.Analysis.Fourier.FourierTransform
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Topology.MetricSpace.Basic

/-!
# Planar Unit-Box Corner Sharpness for Microlocal Sobolev Regularity

Constructs an explicit sharpness witness for `Distribution.IsMicrolocallySobolevAt`: the regular
distribution induced by the indicator function of the unit square `[0, 1]²` in `ℝ²` fails
microlocal `H¹` regularity at the corner `x₀ = 0` in the diagonal frequency direction `ξ₀ = (1, 1)`.

## Main declarations

* `MeasureTheory.unitBoxTwo`, `MeasureTheory.unitBoxTwo_def`, `MeasureTheory.boxCornerApprox`,
  `MeasureTheory.boxCornerApprox_def`, `MeasureTheory.box_angularFourierEuclidean_corner_sub_le`:
  unit square `[0, 1]²`, leading corner oscillation term, and `O(|ξ₀|⁻¹|ξ₁|⁻² + |ξ₀|⁻²|ξ₁|⁻¹)`
  corner asymptotic for cut-off angular Fourier transforms.
* `Distribution.not_isMicrolocallySobolevAt_ofFun_indicator_box`:
  the distribution `Distribution.ofFun ⊤ (Set.indicator unitBoxTwo (fun _ ↦ 1)) volume ⊤` is not
  microlocally `H¹` at `(0, (1, 1))`.

## References

* Akira Lee, Shinya Moritoh, *Pandey-Upadhyay's wavelet transform and microlocal Sobolev
  singularities of functions*, arXiv:2502.14832 (2025) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Complex Filter Function MeasureTheory Metric Set TopologicalSpace TestFunction
open scoped ContDiff ENNReal FourierTransform InnerProductSpace Real RealInnerProductSpace

namespace MeasureTheory

private def euclidTwoToProd : EuclideanSpace ℝ (Fin 2) ≃ᵐ ℝ × ℝ :=
  (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans (MeasurableEquiv.piFinTwo fun _ ↦ ℝ)

private theorem measurePreserving_euclidTwoToProd :
    MeasurePreserving euclidTwoToProd volume volume :=
  (MeasureTheory.volume_preserving_piFinTwo fun _ ↦ ℝ).comp
    (PiLp.volume_preserving_ofLp (Fin 2))

private theorem intervalIntegral_exp_neg_mul_I_mul_eq (h h' : ℝ → ℂ)
    (hh : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt h (h' t) t)
    (hh' : ContinuousOn h' (uIcc (0 : ℝ) 1)) {ξ : ℝ} (hξ : ξ ≠ 0) :
    ∫ t in (0 : ℝ)..1, Complex.exp (-((t * ξ : ℝ) : ℂ) * Complex.I) * h t =
      (Complex.I / (ξ : ℂ)) * (Complex.exp (-((ξ : ℂ) * Complex.I)) * h 1 - h 0 -
        ∫ t in (0 : ℝ)..1, Complex.exp (-((t * ξ : ℝ) : ℂ) * Complex.I) * h' t) := by
  let c : ℂ := Complex.I / (ξ : ℂ)
  let F : ℝ → ℂ := fun t ↦ c * Complex.exp (-((t * ξ : ℝ) : ℂ) * Complex.I) * h t
  have hξC : (ξ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hξ
  have hc_mul : c * (-(ξ : ℂ) * Complex.I) = 1 := by
    dsimp only [c]
    field_simp
    simp [Complex.I_sq]
  have hderiv : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt F
      (Complex.exp (-((t * ξ : ℝ) : ℂ) * Complex.I) * h t +
        c * Complex.exp (-((t * ξ : ℝ) : ℂ) * Complex.I) * h' t) t := by
    intro t ht
    have harg : HasDerivAt (fun x : ℝ ↦ -((x * ξ : ℝ) : ℂ) * Complex.I)
        (-(ξ : ℂ) * Complex.I) t := by
      have hlin : (fun x : ℝ ↦ -((x * ξ : ℝ) : ℂ) * Complex.I) =
          fun x : ℝ ↦ (x : ℂ) * (-(ξ : ℂ) * Complex.I) := by
        ext x; push_cast; ring
      rw [hlin]
      simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const (-(ξ : ℂ) * Complex.I)
    have hmul := (harg.cexp.const_mul c).mul (hh t ht)
    convert hmul using 1
    calc Complex.exp (-((t * ξ : ℝ) : ℂ) * Complex.I) * h t +
          c * Complex.exp (-((t * ξ : ℝ) : ℂ) * Complex.I) * h' t
        = c * (-(ξ : ℂ) * Complex.I) * Complex.exp (-((t * ξ : ℝ) : ℂ) * Complex.I) * h t +
            c * Complex.exp (-((t * ξ : ℝ) : ℂ) * Complex.I) * h' t := by
          rw [hc_mul, one_mul]
      _ = c * (Complex.exp (-((t * ξ : ℝ) : ℂ) * Complex.I) * (-(ξ : ℂ) * Complex.I)) * h t +
            c * Complex.exp (-((t * ξ : ℝ) : ℂ) * Complex.I) * h' t := by ring
  have hcont_h : ContinuousOn h (uIcc (0 : ℝ) 1) :=
    fun t ht ↦ (hh t ht).continuousAt.continuousWithinAt
  have hi1 : IntervalIntegrable
      (fun t ↦ Complex.exp (-((t * ξ : ℝ) : ℂ) * Complex.I) * h t) volume 0 1 :=
    ((by fun_prop : Continuous fun t : ℝ ↦
      Complex.exp (-((t * ξ : ℝ) : ℂ) * Complex.I)).continuousOn.mul hcont_h).intervalIntegrable
  have hi2 : IntervalIntegrable
      (fun t ↦ c * Complex.exp (-((t * ξ : ℝ) : ℂ) * Complex.I) * h' t) volume 0 1 :=
    (((by fun_prop : Continuous fun t : ℝ ↦
      c * Complex.exp (-((t * ξ : ℝ) : ℂ) * Complex.I)).continuousOn).mul hh').intervalIntegrable
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hi1.add hi2)
  rw [intervalIntegral.integral_add hi1 hi2] at hftc
  have hcmul : (∫ t in (0 : ℝ)..1, c * Complex.exp (-((t * ξ : ℝ) : ℂ) * Complex.I) * h' t) =
      c * ∫ t in (0 : ℝ)..1, Complex.exp (-((t * ξ : ℝ) : ℂ) * Complex.I) * h' t := by
    simp_rw [mul_assoc, intervalIntegral.integral_const_mul]
  rw [hcmul] at hftc
  have hsub : (∫ t in (0 : ℝ)..1, Complex.exp (-((t * ξ : ℝ) : ℂ) * Complex.I) * h t) =
      F 1 - F 0 - c * ∫ t in (0 : ℝ)..1,
        Complex.exp (-((t * ξ : ℝ) : ℂ) * Complex.I) * h' t := eq_sub_of_add_eq hftc
  rw [hsub]
  simp only [F, c, one_mul, Complex.ofReal_zero, zero_mul, neg_zero,
    Complex.exp_zero, mul_one]
  rw [neg_mul]
  ring

private theorem norm_intervalIntegral_exp_neg_mul_I_mul_le (h h' : ℝ → ℂ)
    (hh : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt h (h' t) t)
    (hh' : ContinuousOn h' (Icc (0 : ℝ) 1)) {M : ℝ}
    (hb0 : ∀ t ∈ Icc (0 : ℝ) 1, ‖h t‖ ≤ M)
    (hb1 : ∀ t ∈ Icc (0 : ℝ) 1, ‖h' t‖ ≤ M) {ξ : ℝ} (hξ : ξ ≠ 0) :
    ‖∫ t in (0 : ℝ)..1, Complex.exp (-((t * ξ : ℝ) : ℂ) * Complex.I) * h t‖ ≤
      3 * M / |ξ| := by
  have hh_u : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt h (h' t) t := by
    rwa [Set.uIcc_of_le zero_le_one]
  have hh'_u : ContinuousOn h' (uIcc (0 : ℝ) 1) := by
    rwa [Set.uIcc_of_le zero_le_one]
  rw [intervalIntegral_exp_neg_mul_I_mul_eq h h' hh_u hh'_u hξ, norm_mul, norm_div,
    Complex.norm_I, Complex.norm_real]
  have hexp1 : ‖Complex.exp (-((ξ : ℂ) * Complex.I))‖ = 1 := by
    rw [← neg_mul, ← Complex.ofReal_neg]
    exact Complex.norm_exp_ofReal_mul_I (-ξ)
  have hint_le :
      ‖∫ t in (0 : ℝ)..1, Complex.exp (-((t * ξ : ℝ) : ℂ) * Complex.I) * h' t‖ ≤ M := by
    calc ‖∫ t in (0 : ℝ)..1, Complex.exp (-((t * ξ : ℝ) : ℂ) * Complex.I) * h' t‖
        ≤ ∫ t in (0 : ℝ)..1, ‖Complex.exp (-((t * ξ : ℝ) : ℂ) * Complex.I) * h' t‖ :=
          intervalIntegral.norm_integral_le_integral_norm zero_le_one
      _ ≤ ∫ _ in (0 : ℝ)..1, M := by
          refine intervalIntegral.integral_mono_on zero_le_one ?_ intervalIntegrable_const ?_
          · exact ((by fun_prop : Continuous fun t : ℝ ↦
              Complex.exp (-((t * ξ : ℝ) : ℂ) * Complex.I)).continuousOn.mul
                hh'_u).norm.intervalIntegrable
          · intro t ht
            rw [norm_mul, ← Complex.ofReal_neg, Complex.norm_exp_ofReal_mul_I, one_mul]
            exact hb1 t ht
      _ = M := by simp
  have htri : ‖Complex.exp (-((ξ : ℂ) * Complex.I)) * h 1 - h 0 -
      ∫ t in (0 : ℝ)..1, Complex.exp (-((t * ξ : ℝ) : ℂ) * Complex.I) * h' t‖ ≤ 3 * M := by
    calc ‖Complex.exp (-((ξ : ℂ) * Complex.I)) * h 1 - h 0 -
          ∫ t in (0 : ℝ)..1, Complex.exp (-((t * ξ : ℝ) : ℂ) * Complex.I) * h' t‖
        ≤ ‖Complex.exp (-((ξ : ℂ) * Complex.I)) * h 1 - h 0‖ +
            ‖∫ t in (0 : ℝ)..1, Complex.exp (-((t * ξ : ℝ) : ℂ) * Complex.I) * h' t‖ :=
          norm_sub_le _ _
      _ ≤ (‖Complex.exp (-((ξ : ℂ) * Complex.I)) * h 1‖ + ‖h 0‖) + M := by
          gcongr
          exact norm_sub_le _ _
      _ = ‖h 1‖ + ‖h 0‖ + M := by rw [norm_mul, hexp1, one_mul]
      _ ≤ M + M + M := by
          gcongr
          · exact hb0 1 ⟨zero_le_one, le_rfl⟩
          · exact hb0 0 ⟨le_rfl, zero_le_one⟩
      _ = 3 * M := by ring
  calc (1 / |ξ|) * ‖Complex.exp (-((ξ : ℂ) * Complex.I)) * h 1 - h 0 -
        ∫ t in (0 : ℝ)..1, Complex.exp (-((t * ξ : ℝ) : ℂ) * Complex.I) * h' t‖
      ≤ (1 / |ξ|) * (3 * M) := by gcongr
    _ = 3 * M / |ξ| := by ring

private theorem intervalIntegral_norm_add_mul_exp_sq (a : ℝ) (u v : ℂ) :
    ∫ t in a..(a + 2 * Real.pi),
      ‖u + v * Complex.exp (-((t : ℂ) * Complex.I))‖ ^ 2 =
    2 * Real.pi * (‖u‖ ^ 2 + ‖v‖ ^ 2) := by
  have hpt : ∀ t : ℝ, ‖u + v * Complex.exp (-((t : ℂ) * Complex.I))‖ ^ 2 =
      (‖u‖ ^ 2 + ‖v‖ ^ 2) +
        (u * star v * Complex.exp ((t : ℂ) * Complex.I)).re +
        (v * star u * Complex.exp (-((t : ℂ) * Complex.I))).re := by
    intro t
    have hC : ((‖u + v * Complex.exp (-((t : ℂ) * Complex.I))‖ ^ 2 : ℝ) : ℂ) =
        (((‖u‖ ^ 2 + ‖v‖ ^ 2 : ℝ) : ℂ) +
          u * star v * Complex.exp ((t : ℂ) * Complex.I) +
          v * star u * Complex.exp (-((t : ℂ) * Complex.I))) := by
      push_cast
      rw [← Complex.conj_mul']
      have hstar : star (u + v * Complex.exp (-((t : ℂ) * Complex.I))) =
          star u + star v * Complex.exp ((t : ℂ) * Complex.I) := by
        simp only [map_add, map_mul, Complex.star_def, ← Complex.exp_conj]
        simp [Complex.conj_ofReal]
      have hexp_mul : Complex.exp (-((t : ℂ) * Complex.I)) *
          Complex.exp ((t : ℂ) * Complex.I) = 1 := by
        rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
      change (star (u + v * Complex.exp (-((t : ℂ) * Complex.I)))) *
          (u + v * Complex.exp (-((t : ℂ) * Complex.I))) = _
      rw [hstar, ← Complex.conj_mul', ← Complex.conj_mul']
      change (star u + star v * Complex.exp ((t : ℂ) * Complex.I)) *
          (u + v * Complex.exp (-((t : ℂ) * Complex.I))) =
        star u * u + star v * v + u * star v * Complex.exp ((t : ℂ) * Complex.I) +
          v * star u * Complex.exp (-((t : ℂ) * Complex.I))
      calc (star u + star v * Complex.exp ((t : ℂ) * Complex.I)) *
            (u + v * Complex.exp (-((t : ℂ) * Complex.I)))
          = star u * u + star v * v * (Complex.exp (-((t : ℂ) * Complex.I)) *
              Complex.exp ((t : ℂ) * Complex.I)) +
            u * star v * Complex.exp ((t : ℂ) * Complex.I) +
            v * star u * Complex.exp (-((t : ℂ) * Complex.I)) := by ring
        _ = star u * u + star v * v + u * star v * Complex.exp ((t : ℂ) * Complex.I) +
            v * star u * Complex.exp (-((t : ℂ) * Complex.I)) := by rw [hexp_mul, mul_one]
    have hre := congrArg Complex.re hC
    simpa only [Complex.ofReal_re, Complex.add_re] using hre
  simp_rw [hpt]
  have hi_pos : IntervalIntegrable (fun t : ℝ ↦ Complex.exp ((t : ℂ) * Complex.I))
      volume a (a + 2 * Real.pi) :=
    (by fun_prop : Continuous fun t : ℝ ↦
      Complex.exp ((t : ℂ) * Complex.I)).intervalIntegrable _ _
  have hi_neg : IntervalIntegrable (fun t : ℝ ↦ Complex.exp (-((t : ℂ) * Complex.I)))
      volume a (a + 2 * Real.pi) :=
    (by fun_prop : Continuous fun t : ℝ ↦
      Complex.exp (-((t : ℂ) * Complex.I))).intervalIntegrable _ _
  have hi1 : IntervalIntegrable (fun t : ℝ ↦
      (‖u‖ ^ 2 + ‖v‖ ^ 2) + (u * star v * Complex.exp ((t : ℂ) * Complex.I)).re)
      volume a (a + 2 * Real.pi) :=
    intervalIntegrable_const.add
      ((by fun_prop : Continuous fun t : ℝ ↦
        (u * star v * Complex.exp ((t : ℂ) * Complex.I)).re).intervalIntegrable _ _)
  have hi2 : IntervalIntegrable (fun t : ℝ ↦
      (v * star u * Complex.exp (-((t : ℂ) * Complex.I))).re)
      volume a (a + 2 * Real.pi) :=
    (by fun_prop : Continuous fun t : ℝ ↦
      (v * star u * Complex.exp (-((t : ℂ) * Complex.I))).re).intervalIntegrable _ _
  rw [intervalIntegral.integral_add hi1 hi2,
    intervalIntegral.integral_add intervalIntegrable_const
      ((by fun_prop : Continuous fun t : ℝ ↦
        (u * star v * Complex.exp ((t : ℂ) * Complex.I)).re).intervalIntegrable _ _)]
  have hint_pos : ∫ t in a..(a + 2 * Real.pi), Complex.exp ((t : ℂ) * Complex.I) = 0 := by
    have hd : ∀ t ∈ uIcc a (a + 2 * Real.pi),
        HasDerivAt (fun x : ℝ ↦ -Complex.I * Complex.exp ((x : ℂ) * Complex.I))
          (Complex.exp ((t : ℂ) * Complex.I)) t := by
      intro t _
      have h1 := ((Complex.ofRealCLM.hasDerivAt (x := t)).mul_const Complex.I).cexp.const_mul
        (-Complex.I)
      have hderiv : -Complex.I * (Complex.exp ((t : ℂ) * Complex.I) * (1 * Complex.I)) =
          Complex.exp ((t : ℂ) * Complex.I) := by
        calc -Complex.I * (Complex.exp ((t : ℂ) * Complex.I) * (1 * Complex.I))
            = (-Complex.I * Complex.I) * Complex.exp ((t : ℂ) * Complex.I) := by ring
          _ = Complex.exp ((t : ℂ) * Complex.I) := by simp
      simpa only [Complex.ofRealCLM_apply, Complex.ofReal_one, hderiv] using h1
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi_pos]
    have hper : Complex.exp (((a + 2 * Real.pi : ℝ) : ℂ) * Complex.I) =
        Complex.exp ((a : ℂ) * Complex.I) := by
      push_cast
      rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
    rw [hper, sub_self]
  have hint_neg : ∫ t in a..(a + 2 * Real.pi), Complex.exp (-((t : ℂ) * Complex.I)) = 0 := by
    have h2 : ∀ x : ℝ, -((x : ℂ) * Complex.I) = (x : ℂ) * (-Complex.I) := fun x ↦ by ring
    have hd : ∀ t ∈ uIcc a (a + 2 * Real.pi),
        HasDerivAt (fun x : ℝ ↦ Complex.I * Complex.exp ((x : ℂ) * (-Complex.I)))
          (Complex.exp ((t : ℂ) * (-Complex.I))) t := by
      intro t _
      have h1 := ((Complex.ofRealCLM.hasDerivAt (x := t)).mul_const (-Complex.I)).cexp.const_mul
        Complex.I
      have hderiv : Complex.I * (Complex.exp ((t : ℂ) * (-Complex.I)) * (1 * -Complex.I)) =
          Complex.exp ((t : ℂ) * (-Complex.I)) := by
        calc Complex.I * (Complex.exp ((t : ℂ) * (-Complex.I)) * (1 * -Complex.I))
            = (-(Complex.I * Complex.I)) * Complex.exp ((t : ℂ) * (-Complex.I)) := by ring
          _ = Complex.exp ((t : ℂ) * (-Complex.I)) := by simp
      simpa only [Complex.ofRealCLM_apply, Complex.ofReal_one, hderiv] using h1
    have heq : (fun t : ℝ ↦ Complex.exp (-((t : ℂ) * Complex.I))) =
        fun t : ℝ ↦ Complex.exp ((t : ℂ) * (-Complex.I)) :=
      funext fun t ↦ congrArg Complex.exp (h2 t)
    rw [heq, intervalIntegral.integral_eq_sub_of_hasDerivAt hd (heq ▸ hi_neg)]
    have hper : Complex.exp (((a + 2 * Real.pi : ℝ) : ℂ) * (-Complex.I)) =
        Complex.exp ((a : ℂ) * (-Complex.I)) := by
      push_cast
      rw [add_mul, mul_neg, mul_neg, Complex.exp_add, Complex.exp_neg, Complex.exp_neg,
        Complex.exp_two_pi_mul_I, inv_one, mul_one]
    rw [hper, sub_self]
  have hr1 : (∫ t in a..(a + 2 * Real.pi),
      (u * star v * Complex.exp ((t : ℂ) * Complex.I)).re) = 0 := by
    change ∫ t in a..(a + 2 * Real.pi),
      Complex.reCLM (u * star v * Complex.exp ((t : ℂ) * Complex.I)) = 0
    rw [Complex.reCLM.intervalIntegral_comp_comm (hi_pos.const_mul (u * star v)),
      intervalIntegral.integral_const_mul, hint_pos, mul_zero, map_zero]
  have hr2 : (∫ t in a..(a + 2 * Real.pi),
      (v * star u * Complex.exp (-((t : ℂ) * Complex.I))).re) = 0 := by
    change ∫ t in a..(a + 2 * Real.pi),
      Complex.reCLM (v * star u * Complex.exp (-((t : ℂ) * Complex.I))) = 0
    rw [Complex.reCLM.intervalIntegral_comp_comm (hi_neg.const_mul (v * star u)),
      intervalIntegral.integral_const_mul, hint_neg, mul_zero, map_zero]
  rw [hr1, hr2, add_zero, add_zero, intervalIntegral.integral_const, smul_eq_mul]
  ring

private def dirDeriv (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (v p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  fderiv ℝ f p v

private theorem contDiff_dirDeriv {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf : ContDiff ℝ ∞ f) (v : EuclideanSpace ℝ (Fin 2)) :
    ContDiff ℝ ∞ (dirDeriv f v) :=
  (ContinuousLinearMap.apply ℝ ℝ v :
    (EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) →L[ℝ] ℝ).contDiff.comp (hf.fderiv_right le_rfl)

private theorem hasDerivAt_dirDeriv_fst {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf : ContDiff ℝ ∞ f) (e₀ e₁ : EuclideanSpace ℝ (Fin 2)) (x y : ℝ) :
    HasDerivAt (fun t : ℝ ↦ (f (t • e₀ + y • e₁) : ℂ))
      (dirDeriv f e₀ (x • e₀ + y • e₁) : ℂ) x := by
  have hline : HasDerivAt (fun t : ℝ ↦ t • e₀ + y • e₁) e₀ x := by
    simpa using ((hasDerivAt_id x).smul_const e₀).add_const (y • e₁)
  exact Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x
    (((hf.differentiable (by simp)) _).hasFDerivAt.comp_hasDerivAt x hline)

private theorem hasDerivAt_dirDeriv_snd {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf : ContDiff ℝ ∞ f) (e₀ e₁ : EuclideanSpace ℝ (Fin 2)) (x y : ℝ) :
    HasDerivAt (fun t : ℝ ↦ (f (x • e₀ + t • e₁) : ℂ))
      (dirDeriv f e₁ (x • e₀ + y • e₁) : ℂ) y := by
  have hline : HasDerivAt (fun t : ℝ ↦ x • e₀ + t • e₁) e₁ y := by
    simpa using ((hasDerivAt_id y).smul_const e₁).const_add (x • e₀)
  exact Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt y
    (((hf.differentiable (by simp)) _).hasFDerivAt.comp_hasDerivAt y hline)

private theorem intervalIntegral_swap_unit (F : ℝ → ℝ → ℂ)
    (hF : Continuous fun q : ℝ × ℝ ↦ F q.1 q.2) :
    (∫ y in (0 : ℝ)..1, ∫ x in (0 : ℝ)..1, F y x) =
      ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, F y x := by
  have hint : IntegrableOn (fun q : ℝ × ℝ ↦ F q.1 q.2) (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) :=
    hF.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have hprod : (volume.restrict (Icc (0 : ℝ) 1)).prod (volume.restrict (Icc (0 : ℝ) 1)) =
      volume.restrict (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) := by
    rw [Measure.volume_eq_prod, Measure.prod_restrict]
  have hint' : Integrable (fun q : ℝ × ℝ ↦ F q.1 q.2)
      ((volume.restrict (Icc (0 : ℝ) 1)).prod (volume.restrict (Icc (0 : ℝ) 1))) := by
    rwa [hprod]
  simp_rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc]
  rw [← integral_prod _ hint', integral_prod_symm _ hint']

private theorem intervalIntegrable_intervalIntegral_of_continuous (G : ℝ → ℝ → ℂ)
    (hG : Continuous fun q : ℝ × ℝ ↦ G q.1 q.2) :
    IntervalIntegrable (fun x ↦ ∫ y in (0 : ℝ)..1, G x y) volume 0 1 := by
  have hint : IntegrableOn (fun q : ℝ × ℝ ↦ G q.1 q.2) (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) :=
    hG.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have hprod : (volume.restrict (Icc (0 : ℝ) 1)).prod (volume.restrict (Icc (0 : ℝ) 1)) =
      volume.restrict (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) := by
    rw [Measure.volume_eq_prod, Measure.prod_restrict]
  have hint' : Integrable (fun q : ℝ × ℝ ↦ G q.1 q.2)
      ((volume.restrict (Icc (0 : ℝ) 1)).prod (volume.restrict (Icc (0 : ℝ) 1))) := by
    rwa [hprod]
  have hint_left : IntegrableOn (fun x ↦ ∫ y in Icc (0 : ℝ) 1, G x y) (Icc (0 : ℝ) 1) :=
    hint'.integral_prod_left
  have hint_uIcc : IntegrableOn (fun x ↦ ∫ y in (0 : ℝ)..1, G x y) (uIcc (0 : ℝ) 1) := by
    rw [Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)]
    refine hint_left.congr_fun (fun x _ ↦ ?_) measurableSet_Icc
    rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc]
  exact hint_uIcc.intervalIntegrable

private theorem intervalIntegral_integral_mono_on {a₁ b₁ a₂ b₂ : ℝ}
    (hab₁ : a₁ ≤ b₁) (hab₂ : a₂ ≤ b₂) {f g : ℝ × ℝ → ℝ}
    (hf : ContinuousOn f (Icc a₁ b₁ ×ˢ Icc a₂ b₂))
    (hg : ContinuousOn g (Icc a₁ b₁ ×ˢ Icc a₂ b₂))
    (hfg : ∀ x ∈ Icc a₁ b₁, ∀ y ∈ Icc a₂ b₂, f (x, y) ≤ g (x, y)) :
    (∫ x in a₁..b₁, ∫ y in a₂..b₂, f (x, y)) ≤ ∫ x in a₁..b₁, ∫ y in a₂..b₂, g (x, y) := by
  have hfi : IntegrableOn f (Icc a₁ b₁ ×ˢ Icc a₂ b₂) :=
    hf.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have hgi : IntegrableOn g (Icc a₁ b₁ ×ˢ Icc a₂ b₂) :=
    hg.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have hprod : (volume.restrict (Icc a₁ b₁)).prod (volume.restrict (Icc a₂ b₂)) =
      volume.restrict (Icc a₁ b₁ ×ˢ Icc a₂ b₂) := by
    rw [Measure.volume_eq_prod, Measure.prod_restrict]
  simp_rw [intervalIntegral.integral_of_le hab₂, intervalIntegral.integral_of_le hab₁,
    ← integral_Icc_eq_integral_Ioc]
  rw [← integral_prod _ (by rwa [hprod]),
    ← integral_prod _ (by rwa [hprod]), hprod]
  exact setIntegral_mono_on hfi hgi (measurableSet_Icc.prod measurableSet_Icc)
    fun ⟨x, y⟩ ⟨hx, hy⟩ ↦ hfg x hx y hy

private theorem setLIntegral_euclidTwo_box (H : ℝ → ℝ → ℝ)
    (hHc : Continuous fun q : ℝ × ℝ ↦ H q.1 q.2)
    (hH0 : ∀ x y, 0 ≤ H x y) {a₁ b₁ a₂ b₂ : ℝ} (hab₁ : a₁ ≤ b₁) (hab₂ : a₂ ≤ b₂) :
    (∫⁻ ξ in {ξ : EuclideanSpace ℝ (Fin 2) | ξ 0 ∈ Ioo a₁ b₁ ∧ ξ 1 ∈ Ioo a₂ b₂},
      ENNReal.ofReal (H (ξ 0) (ξ 1))) =
    ENNReal.ofReal (∫ x in a₁..b₁, ∫ y in a₂..b₂, H x y) := by
  have hpre : {ξ : EuclideanSpace ℝ (Fin 2) | ξ 0 ∈ Ioo a₁ b₁ ∧ ξ 1 ∈ Ioo a₂ b₂} =
      euclidTwoToProd ⁻¹' (Ioo a₁ b₁ ×ˢ Ioo a₂ b₂) := by
    ext ξ
    simp [euclidTwoToProd]
  have hcomp : (fun ξ : EuclideanSpace ℝ (Fin 2) ↦ ENNReal.ofReal (H (ξ 0) (ξ 1))) =
      fun ξ ↦ (fun q : ℝ × ℝ ↦ ENNReal.ofReal (H q.1 q.2)) (euclidTwoToProd ξ) := rfl
  have hvol : (volume : Measure (ℝ × ℝ)) = volume.prod volume := @Measure.volume_eq_prod ℝ ℝ _ _
  have hmp : MeasurePreserving euclidTwoToProd volume (volume.prod volume) := by
    rw [← hvol]
    exact measurePreserving_euclidTwoToProd
  rw [hpre, hcomp, hmp.setLIntegral_comp_preimage_emb euclidTwoToProd.measurableEmbedding
    (fun q : ℝ × ℝ ↦ ENNReal.ofReal (H q.1 q.2)) (Ioo a₁ b₁ ×ˢ Ioo a₂ b₂), ← hvol]
  have hint : IntegrableOn (fun q : ℝ × ℝ ↦ H q.1 q.2) (Ioo a₁ b₁ ×ˢ Ioo a₂ b₂) :=
    (hHc.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
  rw [← ofReal_integral_eq_lintegral_ofReal hint (.of_forall fun q ↦ hH0 q.1 q.2)]
  congr 1
  change (∫ q in Ioo a₁ b₁ ×ˢ Ioo a₂ b₂, H q.1 q.2) = ∫ x in a₁..b₁, ∫ y in a₂..b₂, H x y
  have hprod : (volume.restrict (Ioo a₁ b₁)).prod (volume.restrict (Ioo a₂ b₂)) =
      volume.restrict (Ioo a₁ b₁ ×ˢ Ioo a₂ b₂) := by
    rw [hvol, Measure.prod_restrict]
  have hint' : Integrable (fun q : ℝ × ℝ ↦ H q.1 q.2)
      ((volume.restrict (Ioo a₁ b₁)).prod (volume.restrict (Ioo a₂ b₂))) := by
    rwa [hprod]
  rw [← hprod, integral_prod _ hint']
  simp_rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab₂,
    ← intervalIntegral.integral_of_le hab₁]

private theorem box_rect_bounds {k m : ℕ} (hk : 1 ≤ k) (hkm : k ≤ m) (hmk : (m : ℝ) ≤ 2 * k)
    {x y : ℝ} (hx : x ∈ Icc (2 * Real.pi * k) (2 * Real.pi * (k + 1)))
    (hy : y ∈ Icc (2 * Real.pi * m) (2 * Real.pi * (m + 1))) :
    2 * Real.pi * k ≤ x ∧ x ≤ 4 * Real.pi * k ∧
      2 * Real.pi * k ≤ y ∧ y ≤ 6 * Real.pi * k := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hkm' : (k : ℝ) ≤ m := by exact_mod_cast hkm
  have hpi : 2 * Real.pi ≤ 2 * Real.pi * k := by nlinarith [Real.two_pi_pos]
  refine ⟨hx.1, by linarith [hx.2], ?_, ?_⟩
  · calc 2 * Real.pi * k ≤ 2 * Real.pi * m := by gcongr
      _ ≤ y := hy.1
  · calc y ≤ 2 * Real.pi * (m + 1) := hy.2
      _ ≤ 2 * Real.pi * (2 * k + k) := by gcongr
      _ = 6 * Real.pi * k := by ring

/-- The closed unit square `[0, 1]²` inside `EuclideanSpace ℝ (Fin 2)`. -/
@[expose] def unitBoxTwo : Set (EuclideanSpace ℝ (Fin 2)) :=
  WithLp.ofLp ⁻¹' Set.univ.pi fun _ : Fin 2 ↦ Set.Icc (0 : ℝ) 1

/-- Definitional unfolding of `MeasureTheory.unitBoxTwo`. -/
theorem unitBoxTwo_def :
    unitBoxTwo = WithLp.ofLp ⁻¹' Set.univ.pi fun _ : Fin 2 ↦ Set.Icc (0 : ℝ) 1 := rfl

/-- Leading `O(|ξ₀ ξ₁|⁻¹)` corner-oscillation term from integrating `(φ · 1_{[0,1]²})∧` by parts
on the unit square. -/
@[expose] def boxCornerApprox (φ : EuclideanSpace ℝ (Fin 2) → ℝ) (ξ₀ ξ₁ : ℝ) : ℂ :=
  let e₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let e₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
  (-1 + (φ (1 • e₀ + 0 • e₁) : ℂ) * Complex.exp (-((ξ₀ : ℂ) * Complex.I)) +
    (φ (0 • e₀ + 1 • e₁) : ℂ) * Complex.exp (-((ξ₁ : ℂ) * Complex.I)) -
    (φ (1 • e₀ + 1 • e₁) : ℂ) * Complex.exp (-(((ξ₀ + ξ₁ : ℝ) : ℂ) * Complex.I))) /
    ((ξ₀ : ℂ) * (ξ₁ : ℂ))

/-- Definitional unfolding of `MeasureTheory.boxCornerApprox`. -/
theorem boxCornerApprox_def (φ : EuclideanSpace ℝ (Fin 2) → ℝ) (ξ₀ ξ₁ : ℝ) :
    boxCornerApprox φ ξ₀ ξ₁ =
      (-1 + (φ (1 • WithLp.toLp 2 ![1, 0] + 0 • WithLp.toLp 2 ![0, 1]) : ℂ) *
          Complex.exp (-((ξ₀ : ℂ) * Complex.I)) +
        (φ (0 • WithLp.toLp 2 ![1, 0] + 1 • WithLp.toLp 2 ![0, 1]) : ℂ) *
          Complex.exp (-((ξ₁ : ℂ) * Complex.I)) -
        (φ (1 • WithLp.toLp 2 ![1, 0] + 1 • WithLp.toLp 2 ![0, 1]) : ℂ) *
          Complex.exp (-(((ξ₀ + ξ₁ : ℝ) : ℂ) * Complex.I))) /
        ((ξ₀ : ℂ) * (ξ₁ : ℂ)) := rfl

/-- **Unit-box corner asymptotic.** If `φ : ℝ² → ℝ` is smooth with `φ 0 = 1` and its directional
derivatives along the coordinate axes up to order three are bounded by `M` on `[0, 1]²`, then
`(φ · 1_{[0,1]²})∧(ξ)` equals `boxCornerApprox φ (ξ 0) (ξ 1)` up to
`O(|ξ₀|⁻¹|ξ₁|⁻² + |ξ₀|⁻²|ξ₁|⁻¹)`. -/
theorem box_angularFourierEuclidean_corner_sub_le (φ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (hφ₀ : ContDiff ℝ ∞ φ) (hu00 : φ 0 = 1) {M : ℝ}
    (hb : ∀ (g : EuclideanSpace ℝ (Fin 2) → ℝ),
      (g = (fun p ↦ fderiv ℝ φ p (WithLp.toLp 2 ![1, 0])) ∨
       g = (fun p ↦ fderiv ℝ φ p (WithLp.toLp 2 ![0, 1])) ∨
       g = (fun p ↦ fderiv ℝ (fun q ↦ fderiv ℝ φ q (WithLp.toLp 2 ![1, 0])) p
             (WithLp.toLp 2 ![1, 0])) ∨
       g = (fun p ↦ fderiv ℝ (fun q ↦ fderiv ℝ φ q (WithLp.toLp 2 ![0, 1])) p
             (WithLp.toLp 2 ![0, 1])) ∨
       g = (fun p ↦ fderiv ℝ (fun q ↦ fderiv ℝ φ q (WithLp.toLp 2 ![1, 0])) p
             (WithLp.toLp 2 ![0, 1])) ∨
       g = (fun p ↦ fderiv ℝ (fun q ↦ fderiv ℝ (fun r ↦ fderiv ℝ φ r
             (WithLp.toLp 2 ![1, 0])) q (WithLp.toLp 2 ![0, 1])) p (WithLp.toLp 2 ![0, 1]))) →
      ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1,
        ‖(g (x • WithLp.toLp 2 ![1, 0] + y • WithLp.toLp 2 ![0, 1]) : ℂ)‖ ≤ M)
    (ξ : EuclideanSpace ℝ (Fin 2)) (hξ₀_ne : ξ 0 ≠ 0) (hξ₁_ne : ξ 1 ≠ 0) :
    ‖angularFourierEuclidean (fun q ↦ (φ q : ℂ) * unitBoxTwo.indicator (fun _ ↦ (1 : ℂ)) q) ξ -
        boxCornerApprox φ (ξ 0) (ξ 1)‖ ≤
      9 * M / (|ξ 0| * |ξ 1| ^ 2) + 6 * M / (|ξ 0| ^ 2 * |ξ 1|) := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let e₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
  let φ₁ := dirDeriv φ e₀
  let φ₂ := dirDeriv φ e₁
  let φ₁₁ := dirDeriv φ₁ e₀
  let φ₂₂ := dirDeriv φ₂ e₁
  let φ₁₂ := dirDeriv φ₁ e₁
  let φ₁₂₂ := dirDeriv φ₁₂ e₁
  have hφ₁ : ContDiff ℝ ∞ φ₁ := contDiff_dirDeriv hφ₀ e₀
  have hφ₂ : ContDiff ℝ ∞ φ₂ := contDiff_dirDeriv hφ₀ e₁
  have hφ₁₁ : ContDiff ℝ ∞ φ₁₁ := contDiff_dirDeriv hφ₁ e₀
  have hφ₂₂ : ContDiff ℝ ∞ φ₂₂ := contDiff_dirDeriv hφ₂ e₁
  have hφ₁₂ : ContDiff ℝ ∞ φ₁₂ := contDiff_dirDeriv hφ₁ e₁
  have hφ₁₂₂ : ContDiff ℝ ∞ φ₁₂₂ := contDiff_dirDeriv hφ₁₂ e₁
  let U : (EuclideanSpace ℝ (Fin 2) → ℝ) → ℝ → ℝ → ℂ :=
    fun g x y ↦ (g (x • e₀ + y • e₁) : ℂ)
  have heuclid_symm : ∀ x y : ℝ, euclidTwoToProd.symm (x, y) = x • e₀ + y • e₁ := by
    intro x y; ext i; fin_cases i <;> simp [euclidTwoToProd, e₀, e₁]
  have hbox_mem :
      ∀ x y : ℝ, x • e₀ + y • e₁ ∈ unitBoxTwo ↔ x ∈ Icc (0 : ℝ) 1 ∧ y ∈ Icc (0 : ℝ) 1 := by
    intro x y
    simp only [unitBoxTwo, Set.mem_preimage, Set.mem_univ_pi, Set.mem_Icc, Fin.forall_fin_two]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, e₀, e₁,
      Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, mul_zero, add_zero, zero_add]
  have hinner_eq : ∀ (x y : ℝ) (η : EuclideanSpace ℝ (Fin 2)),
      ⟪x • e₀ + y • e₁, η⟫_ℝ = x * η 0 + y * η 1 := by
    intro x y η
    simp only [PiLp.inner_apply, Fin.sum_univ_two, e₀, e₁, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, mul_zero, add_zero, zero_add,
      RCLike.inner_apply, conj_trivial]
    ring
  have hfourier_eq :
      angularFourierEuclidean (fun q ↦ (φ q : ℂ) * unitBoxTwo.indicator (fun _ ↦ (1 : ℂ)) q) ξ =
        ∫ y in (0 : ℝ)..1, ∫ x in (0 : ℝ)..1,
          Complex.exp (-((x * ξ 0 : ℝ) : ℂ) * Complex.I) *
            (Complex.exp (-((y * ξ 1 : ℝ) : ℂ) * Complex.I) * U φ x y) := by
    rw [angularFourierEuclidean_apply, ← measurePreserving_euclidTwoToProd.symm.integral_comp']
    have hintegrand : (fun q : ℝ × ℝ ↦
        ((φ (euclidTwoToProd.symm q) : ℂ) *
            unitBoxTwo.indicator (fun _ ↦ (1 : ℂ)) (euclidTwoToProd.symm q)) *
          Complex.exp (-Complex.I * ⟪euclidTwoToProd.symm q, ξ⟫_ℝ)) =
        (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1).indicator fun q : ℝ × ℝ ↦
          Complex.exp (-((q.1 * ξ 0 : ℝ) : ℂ) * Complex.I) *
            (Complex.exp (-((q.2 * ξ 1 : ℝ) : ℂ) * Complex.I) * U φ q.1 q.2) := by
      ext ⟨x, y⟩
      dsimp only
      rw [heuclid_symm x y, hinner_eq x y ξ]
      by_cases hxy : x ∈ Icc (0 : ℝ) 1 ∧ y ∈ Icc (0 : ℝ) 1
      · have hb_mem : x • e₀ + y • e₁ ∈ unitBoxTwo := (hbox_mem x y).2 hxy
        rw [Set.indicator_of_mem (show (x, y) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 from hxy),
          Set.indicator_of_mem hb_mem, mul_one]
        simp only [U]
        have hexp : Complex.exp (-Complex.I * ((x * ξ 0 + y * ξ 1 : ℝ) : ℂ)) =
            Complex.exp (-((x * ξ 0 : ℝ) : ℂ) * Complex.I) *
              Complex.exp (-((y * ξ 1 : ℝ) : ℂ) * Complex.I) := by
          rw [← Complex.exp_add]
          congr 1
          push_cast
          ring
        rw [hexp]
        ring
      · have hb_nmem : x • e₀ + y • e₁ ∉ unitBoxTwo := fun h ↦ hxy ((hbox_mem x y).1 h)
        rw [Set.indicator_of_notMem (show (x, y) ∉ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 from hxy),
          Set.indicator_of_notMem hb_nmem, mul_zero, zero_mul]
    rw [hintegrand, integral_indicator (measurableSet_Icc.prod measurableSet_Icc)]
    have hcont_f : Continuous fun q : ℝ × ℝ ↦
        Complex.exp (-((q.1 * ξ 0 : ℝ) : ℂ) * Complex.I) *
          (Complex.exp (-((q.2 * ξ 1 : ℝ) : ℂ) * Complex.I) * U φ q.1 q.2) := by
      have hφc := hφ₀.continuous
      fun_prop
    have hint_prod : IntegrableOn (fun q : ℝ × ℝ ↦
        Complex.exp (-((q.1 * ξ 0 : ℝ) : ℂ) * Complex.I) *
          (Complex.exp (-((q.2 * ξ 1 : ℝ) : ℂ) * Complex.I) * U φ q.1 q.2))
        (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) :=
      hcont_f.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
    have hprod : (volume.restrict (Icc (0 : ℝ) 1)).prod (volume.restrict (Icc (0 : ℝ) 1)) =
        volume.restrict (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) := by
      rw [Measure.volume_eq_prod, Measure.prod_restrict]
    have hint_prod' : Integrable (fun q : ℝ × ℝ ↦
        Complex.exp (-((q.1 * ξ 0 : ℝ) : ℂ) * Complex.I) *
          (Complex.exp (-((q.2 * ξ 1 : ℝ) : ℂ) * Complex.I) * U φ q.1 q.2))
        ((volume.restrict (Icc (0 : ℝ) 1)).prod (volume.restrict (Icc (0 : ℝ) 1))) := by
      rwa [hprod]
    rw [← hprod, integral_prod_symm _ hint_prod']
    dsimp only
    simp_rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  rw [hfourier_eq]
  have hinner_ibp : ∀ y : ℝ,
      (∫ x in (0 : ℝ)..1, Complex.exp (-((x * ξ 0 : ℝ) : ℂ) * Complex.I) *
        (Complex.exp (-((y * ξ 1 : ℝ) : ℂ) * Complex.I) * U φ x y)) =
      (Complex.I / (ξ 0 : ℂ)) *
        (Complex.exp (-((ξ 0 : ℂ) * Complex.I)) *
          (Complex.exp (-((y * ξ 1 : ℝ) : ℂ) * Complex.I) * U φ 1 y) -
          Complex.exp (-((y * ξ 1 : ℝ) : ℂ) * Complex.I) * U φ 0 y -
          ∫ x in (0 : ℝ)..1, Complex.exp (-((x * ξ 0 : ℝ) : ℂ) * Complex.I) *
            (Complex.exp (-((y * ξ 1 : ℝ) : ℂ) * Complex.I) * U φ₁ x y)) := by
    intro y
    have hc1 := hφ₁.continuous
    exact intervalIntegral_exp_neg_mul_I_mul_eq _ _
      (fun x _ ↦ (hasDerivAt_dirDeriv_fst hφ₀ e₀ e₁ x y).const_mul _)
      (by fun_prop : Continuous fun t : ℝ ↦
        Complex.exp (-((y * ξ 1 : ℝ) : ℂ) * Complex.I) * U φ₁ t y).continuousOn hξ₀_ne
  have hout : (∫ y in (0 : ℝ)..1, ∫ x in (0 : ℝ)..1,
      Complex.exp (-((x * ξ 0 : ℝ) : ℂ) * Complex.I) *
        (Complex.exp (-((y * ξ 1 : ℝ) : ℂ) * Complex.I) * U φ x y)) =
      (Complex.I / (ξ 0 : ℂ)) *
        (Complex.exp (-((ξ 0 : ℂ) * Complex.I)) *
          (∫ y in (0 : ℝ)..1, Complex.exp (-((y * ξ 1 : ℝ) : ℂ) * Complex.I) * U φ 1 y) -
          (∫ y in (0 : ℝ)..1, Complex.exp (-((y * ξ 1 : ℝ) : ℂ) * Complex.I) * U φ 0 y) -
          ∫ x in (0 : ℝ)..1, Complex.exp (-((x * ξ 0 : ℝ) : ℂ) * Complex.I) *
            (∫ y in (0 : ℝ)..1,
              Complex.exp (-((y * ξ 1 : ℝ) : ℂ) * Complex.I) * U φ₁ x y)) := by
    rw [intervalIntegral.integral_congr (fun y _ ↦ hinner_ibp y),
      intervalIntegral.integral_const_mul]
    congr 1
    have hc0 := hφ₀.continuous
    have hc1 := hφ₁.continuous
    have hi_a : IntervalIntegrable (fun y ↦ Complex.exp (-((ξ 0 : ℂ) * Complex.I)) *
        (Complex.exp (-((y * ξ 1 : ℝ) : ℂ) * Complex.I) * U φ 1 y)) volume 0 1 :=
      (by fun_prop : Continuous fun y : ℝ ↦ Complex.exp (-((ξ 0 : ℂ) * Complex.I)) *
        (Complex.exp (-((y * ξ 1 : ℝ) : ℂ) * Complex.I) * U φ 1 y)).intervalIntegrable _ _
    have hi_b : IntervalIntegrable (fun y ↦
        Complex.exp (-((y * ξ 1 : ℝ) : ℂ) * Complex.I) * U φ 0 y) volume 0 1 :=
      (by fun_prop : Continuous fun y : ℝ ↦
        Complex.exp (-((y * ξ 1 : ℝ) : ℂ) * Complex.I) * U φ 0 y).intervalIntegrable _ _
    have hi_c : IntervalIntegrable (fun y ↦
        ∫ x in (0 : ℝ)..1, Complex.exp (-((x * ξ 0 : ℝ) : ℂ) * Complex.I) *
          (Complex.exp (-((y * ξ 1 : ℝ) : ℂ) * Complex.I) * U φ₁ x y)) volume 0 1 :=
      intervalIntegrable_intervalIntegral_of_continuous
        (fun y x ↦ Complex.exp (-((x * ξ 0 : ℝ) : ℂ) * Complex.I) *
          (Complex.exp (-((y * ξ 1 : ℝ) : ℂ) * Complex.I) * U φ₁ x y))
        (by fun_prop)
    rw [intervalIntegral.integral_sub (hi_a.sub hi_b) hi_c,
      intervalIntegral.integral_sub hi_a hi_b, intervalIntegral.integral_const_mul]
    congr 1
    rw [intervalIntegral_swap_unit
      (fun y x ↦ Complex.exp (-((x * ξ 0 : ℝ) : ℂ) * Complex.I) *
        (Complex.exp (-((y * ξ 1 : ℝ) : ℂ) * Complex.I) * U φ₁ x y))
      (by fun_prop)]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    rw [← intervalIntegral.integral_const_mul]
  have hc2 := hφ₂.continuous
  have hc12 := hφ₁₂.continuous
  have hibp_1y : (∫ y in (0 : ℝ)..1, Complex.exp (-((y * ξ 1 : ℝ) : ℂ) * Complex.I) * U φ 1 y) =
      (Complex.I / (ξ 1 : ℂ)) * (Complex.exp (-((ξ 1 : ℂ) * Complex.I)) * U φ 1 1 - U φ 1 0 -
        ∫ y in (0 : ℝ)..1, Complex.exp (-((y * ξ 1 : ℝ) : ℂ) * Complex.I) * U φ₂ 1 y) :=
    intervalIntegral_exp_neg_mul_I_mul_eq (U φ 1) (U φ₂ 1)
      (fun y _ ↦ hasDerivAt_dirDeriv_snd hφ₀ e₀ e₁ 1 y)
      (by fun_prop : Continuous fun y ↦ U φ₂ 1 y).continuousOn hξ₁_ne
  have hibp_0y : (∫ y in (0 : ℝ)..1, Complex.exp (-((y * ξ 1 : ℝ) : ℂ) * Complex.I) * U φ 0 y) =
      (Complex.I / (ξ 1 : ℂ)) * (Complex.exp (-((ξ 1 : ℂ) * Complex.I)) * U φ 0 1 - U φ 0 0 -
        ∫ y in (0 : ℝ)..1, Complex.exp (-((y * ξ 1 : ℝ) : ℂ) * Complex.I) * U φ₂ 0 y) :=
    intervalIntegral_exp_neg_mul_I_mul_eq (U φ 0) (U φ₂ 0)
      (fun y _ ↦ hasDerivAt_dirDeriv_snd hφ₀ e₀ e₁ 0 y)
      (by fun_prop : Continuous fun y ↦ U φ₂ 0 y).continuousOn hξ₁_ne
  have hibp_12 : ∀ x : ℝ,
      (∫ y in (0 : ℝ)..1, Complex.exp (-((y * ξ 1 : ℝ) : ℂ) * Complex.I) * U φ₁ x y) =
      (Complex.I / (ξ 1 : ℂ)) *
        (Complex.exp (-((ξ 1 : ℂ) * Complex.I)) * U φ₁ x 1 - U φ₁ x 0 -
          ∫ y in (0 : ℝ)..1, Complex.exp (-((y * ξ 1 : ℝ) : ℂ) * Complex.I) * U φ₁₂ x y) :=
    fun x ↦ intervalIntegral_exp_neg_mul_I_mul_eq (U φ₁ x) (U φ₁₂ x)
      (fun y _ ↦ hasDerivAt_dirDeriv_snd hφ₁ e₀ e₁ x y)
      (by fun_prop : Continuous fun y ↦ U φ₁₂ x y).continuousOn hξ₁_ne
  let I₁ := ∫ y in (0 : ℝ)..1, Complex.exp (-((y * ξ 1 : ℝ) : ℂ) * Complex.I) * U φ₂ 1 y
  let I₂ := ∫ y in (0 : ℝ)..1, Complex.exp (-((y * ξ 1 : ℝ) : ℂ) * Complex.I) * U φ₂ 0 y
  let I₃ := ∫ x in (0 : ℝ)..1, Complex.exp (-((x * ξ 0 : ℝ) : ℂ) * Complex.I) * U φ₁ x 1
  let I₄ := ∫ x in (0 : ℝ)..1, Complex.exp (-((x * ξ 0 : ℝ) : ℂ) * Complex.I) * U φ₁ x 0
  let I₅ := ∫ x in (0 : ℝ)..1, Complex.exp (-((x * ξ 0 : ℝ) : ℂ) * Complex.I) *
    (∫ y in (0 : ℝ)..1, Complex.exp (-((y * ξ 1 : ℝ) : ℂ) * Complex.I) * U φ₁₂ x y)
  have hK_int : (∫ x in (0 : ℝ)..1, Complex.exp (-((x * ξ 0 : ℝ) : ℂ) * Complex.I) *
      (∫ y in (0 : ℝ)..1, Complex.exp (-((y * ξ 1 : ℝ) : ℂ) * Complex.I) * U φ₁ x y)) =
      (Complex.I / (ξ 1 : ℂ)) *
        (Complex.exp (-((ξ 1 : ℂ) * Complex.I)) * I₃ - I₄ - I₅) := by
    have hcongr : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
        Complex.exp (-((x * ξ 0 : ℝ) : ℂ) * Complex.I) *
          (∫ y in (0 : ℝ)..1, Complex.exp (-((y * ξ 1 : ℝ) : ℂ) * Complex.I) * U φ₁ x y) =
        (Complex.I / (ξ 1 : ℂ)) *
          (Complex.exp (-((ξ 1 : ℂ) * Complex.I)) *
            (Complex.exp (-((x * ξ 0 : ℝ) : ℂ) * Complex.I) * U φ₁ x 1) -
            Complex.exp (-((x * ξ 0 : ℝ) : ℂ) * Complex.I) * U φ₁ x 0 -
            Complex.exp (-((x * ξ 0 : ℝ) : ℂ) * Complex.I) *
              ∫ y in (0 : ℝ)..1, Complex.exp (-((y * ξ 1 : ℝ) : ℂ) * Complex.I) * U φ₁₂ x y) := by
      intro x _
      rw [hibp_12 x]
      ring
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const_mul]
    congr 1
    have hc1 := hφ₁.continuous
    have hi3 : IntervalIntegrable (fun x ↦ Complex.exp (-((ξ 1 : ℂ) * Complex.I)) *
        (Complex.exp (-((x * ξ 0 : ℝ) : ℂ) * Complex.I) * U φ₁ x 1)) volume 0 1 :=
      (by fun_prop : Continuous fun x : ℝ ↦ Complex.exp (-((ξ 1 : ℂ) * Complex.I)) *
        (Complex.exp (-((x * ξ 0 : ℝ) : ℂ) * Complex.I) * U φ₁ x 1)).intervalIntegrable _ _
    have hi4 : IntervalIntegrable (fun x ↦
        Complex.exp (-((x * ξ 0 : ℝ) : ℂ) * Complex.I) * U φ₁ x 0) volume 0 1 :=
      (by fun_prop : Continuous fun x : ℝ ↦
        Complex.exp (-((x * ξ 0 : ℝ) : ℂ) * Complex.I) * U φ₁ x 0).intervalIntegrable _ _
    have hi5 : IntervalIntegrable (fun x ↦
        Complex.exp (-((x * ξ 0 : ℝ) : ℂ) * Complex.I) *
          ∫ y in (0 : ℝ)..1, Complex.exp (-((y * ξ 1 : ℝ) : ℂ) * Complex.I) * U φ₁₂ x y)
        volume 0 1 := by
      have hinner : IntervalIntegrable
          (fun x ↦ ∫ y in (0 : ℝ)..1, Complex.exp (-((y * ξ 1 : ℝ) : ℂ) * Complex.I) *
            U φ₁₂ x y) volume 0 1 :=
        intervalIntegrable_intervalIntegral_of_continuous
          (fun x y ↦ Complex.exp (-((y * ξ 1 : ℝ) : ℂ) * Complex.I) * U φ₁₂ x y)
          (by fun_prop)
      exact hinner.continuousOn_mul
        (by fun_prop : Continuous fun x : ℝ ↦
          Complex.exp (-((x * ξ 0 : ℝ) : ℂ) * Complex.I)).continuousOn
    rw [intervalIntegral.integral_sub (hi3.sub hi4) hi5,
      intervalIntegral.integral_sub hi3 hi4, intervalIntegral.integral_const_mul]
  have herr_eq : (∫ y in (0 : ℝ)..1, ∫ x in (0 : ℝ)..1,
      Complex.exp (-((x * ξ 0 : ℝ) : ℂ) * Complex.I) *
        (Complex.exp (-((y * ξ 1 : ℝ) : ℂ) * Complex.I) * U φ x y)) -
      boxCornerApprox φ (ξ 0) (ξ 1) =
      (Complex.exp (-((ξ 0 : ℂ) * Complex.I)) * I₁ - I₂ +
        Complex.exp (-((ξ 1 : ℂ) * Complex.I)) * I₃ - I₄ - I₅) /
        ((ξ 0 : ℂ) * (ξ 1 : ℂ)) := by
    change _ = Complex.I / (ξ 1 : ℂ) *
      (Complex.exp (-((ξ 1 : ℂ) * Complex.I)) * U φ 1 1 - U φ 1 0 - I₁) at hibp_1y
    change _ = Complex.I / (ξ 1 : ℂ) *
      (Complex.exp (-((ξ 1 : ℂ) * Complex.I)) * U φ 0 1 - U φ 0 0 - I₂) at hibp_0y
    rw [hout, hibp_1y, hibp_0y, hK_int]
    have hξ₀C : (ξ 0 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hξ₀_ne
    have hξ₁C : (ξ 1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hξ₁_ne
    have hexp_add : Complex.exp (-((ξ 0 : ℂ) * Complex.I)) *
        Complex.exp (-((ξ 1 : ℂ) * Complex.I)) =
        Complex.exp (-(((ξ 0 + ξ 1 : ℝ) : ℂ) * Complex.I)) := by
      push_cast
      rw [← Complex.exp_add]
      congr 1
      ring
    have hu00' : U φ 0 0 = 1 := by simp [U, hu00]
    simp only [boxCornerApprox, U, hu00']
    rw [← hexp_add]
    field_simp
    ring_nf
    simp [Complex.I_sq]
    ring
  have hc22 := hφ₂₂.continuous
  have hc11 := hφ₁₁.continuous
  have hc122 := hφ₁₂₂.continuous
  have hI₁ : ‖I₁‖ ≤ 3 * M / |ξ 1| := norm_intervalIntegral_exp_neg_mul_I_mul_le
    (U φ₂ 1) (U φ₂₂ 1) (fun y _ ↦ hasDerivAt_dirDeriv_snd hφ₂ e₀ e₁ 1 y)
    (by fun_prop : Continuous fun y ↦ U φ₂₂ 1 y).continuousOn
    (fun y hy ↦ hb _ (.inr (.inl rfl)) 1 ⟨zero_le_one, le_rfl⟩ y hy)
    (fun y hy ↦ hb _ (.inr (.inr (.inr (.inl rfl)))) 1 ⟨zero_le_one, le_rfl⟩ y hy) hξ₁_ne
  have hI₂ : ‖I₂‖ ≤ 3 * M / |ξ 1| := norm_intervalIntegral_exp_neg_mul_I_mul_le
    (U φ₂ 0) (U φ₂₂ 0) (fun y _ ↦ hasDerivAt_dirDeriv_snd hφ₂ e₀ e₁ 0 y)
    (by fun_prop : Continuous fun y ↦ U φ₂₂ 0 y).continuousOn
    (fun y hy ↦ hb _ (.inr (.inl rfl)) 0 ⟨le_rfl, zero_le_one⟩ y hy)
    (fun y hy ↦ hb _ (.inr (.inr (.inr (.inl rfl)))) 0 ⟨le_rfl, zero_le_one⟩ y hy) hξ₁_ne
  have hI₃ : ‖I₃‖ ≤ 3 * M / |ξ 0| := norm_intervalIntegral_exp_neg_mul_I_mul_le
    (fun x ↦ U φ₁ x 1) (fun x ↦ U φ₁₁ x 1) (fun x _ ↦ hasDerivAt_dirDeriv_fst hφ₁ e₀ e₁ x 1)
    (by fun_prop : Continuous fun x ↦ U φ₁₁ x 1).continuousOn
    (fun x hx ↦ hb _ (.inl rfl) x hx 1 ⟨zero_le_one, le_rfl⟩)
    (fun x hx ↦ hb _ (.inr (.inr (.inl rfl))) x hx 1 ⟨zero_le_one, le_rfl⟩) hξ₀_ne
  have hI₄ : ‖I₄‖ ≤ 3 * M / |ξ 0| := norm_intervalIntegral_exp_neg_mul_I_mul_le
    (fun x ↦ U φ₁ x 0) (fun x ↦ U φ₁₁ x 0) (fun x _ ↦ hasDerivAt_dirDeriv_fst hφ₁ e₀ e₁ x 0)
    (by fun_prop : Continuous fun x ↦ U φ₁₁ x 0).continuousOn
    (fun x hx ↦ hb _ (.inl rfl) x hx 0 ⟨le_rfl, zero_le_one⟩)
    (fun x hx ↦ hb _ (.inr (.inr (.inl rfl))) x hx 0 ⟨le_rfl, zero_le_one⟩) hξ₀_ne
  have hI₅ : ‖I₅‖ ≤ 3 * M / |ξ 1| := by
    calc ‖I₅‖ ≤ ∫ x in (0 : ℝ)..1, ‖Complex.exp (-((x * ξ 0 : ℝ) : ℂ) * Complex.I) *
          (∫ y in (0 : ℝ)..1, Complex.exp (-((y * ξ 1 : ℝ) : ℂ) * Complex.I) * U φ₁₂ x y)‖ :=
          intervalIntegral.norm_integral_le_integral_norm zero_le_one
      _ ≤ ∫ _ in (0 : ℝ)..1, 3 * M / |ξ 1| := by
          refine intervalIntegral.integral_mono_on zero_le_one ?_ intervalIntegrable_const ?_
          · have hinner : IntervalIntegrable
                (fun x ↦ ∫ y in (0 : ℝ)..1, Complex.exp (-((y * ξ 1 : ℝ) : ℂ) * Complex.I) *
                  U φ₁₂ x y) volume 0 1 :=
              intervalIntegrable_intervalIntegral_of_continuous
                (fun x y ↦ Complex.exp (-((y * ξ 1 : ℝ) : ℂ) * Complex.I) * U φ₁₂ x y)
                (by fun_prop)
            exact (hinner.continuousOn_mul
              (by fun_prop : Continuous fun x : ℝ ↦
                Complex.exp (-((x * ξ 0 : ℝ) : ℂ) * Complex.I)).continuousOn).norm
          · intro x hx
            rw [norm_mul, ← Complex.ofReal_neg, Complex.norm_exp_ofReal_mul_I, one_mul]
            exact norm_intervalIntegral_exp_neg_mul_I_mul_le (U φ₁₂ x) (U φ₁₂₂ x)
              (fun y _ ↦ hasDerivAt_dirDeriv_snd hφ₁₂ e₀ e₁ x y)
              (by fun_prop : Continuous fun y ↦ U φ₁₂₂ x y).continuousOn
              (fun y hy ↦ hb _ (.inr (.inr (.inr (.inr (.inl rfl))))) x hx y hy)
              (fun y hy ↦ hb _ (.inr (.inr (.inr (.inr (.inr rfl))))) x hx y hy) hξ₁_ne
      _ = 3 * M / |ξ 1| := by simp
  have hexp0 : ‖Complex.exp (-((ξ 0 : ℂ) * Complex.I))‖ = 1 := by
    rw [← neg_mul, ← Complex.ofReal_neg]
    exact Complex.norm_exp_ofReal_mul_I (-ξ 0)
  have hexp1 : ‖Complex.exp (-((ξ 1 : ℂ) * Complex.I))‖ = 1 := by
    rw [← neg_mul, ← Complex.ofReal_neg]
    exact Complex.norm_exp_ofReal_mul_I (-ξ 1)
  rw [herr_eq, norm_div, norm_mul, Complex.norm_real, Complex.norm_real]
  have hnum : ‖Complex.exp (-((ξ 0 : ℂ) * Complex.I)) * I₁ - I₂ +
      Complex.exp (-((ξ 1 : ℂ) * Complex.I)) * I₃ - I₄ - I₅‖ ≤
      9 * M / |ξ 1| + 6 * M / |ξ 0| := by
    calc ‖Complex.exp (-((ξ 0 : ℂ) * Complex.I)) * I₁ - I₂ +
          Complex.exp (-((ξ 1 : ℂ) * Complex.I)) * I₃ - I₄ - I₅‖
        ≤ ‖Complex.exp (-((ξ 0 : ℂ) * Complex.I)) * I₁ - I₂ +
            Complex.exp (-((ξ 1 : ℂ) * Complex.I)) * I₃ - I₄‖ + ‖I₅‖ := norm_sub_le _ _
      _ ≤ (‖Complex.exp (-((ξ 0 : ℂ) * Complex.I)) * I₁ - I₂ +
            Complex.exp (-((ξ 1 : ℂ) * Complex.I)) * I₃‖ + ‖I₄‖) + ‖I₅‖ := by
          gcongr; exact norm_sub_le _ _
      _ ≤ ((‖Complex.exp (-((ξ 0 : ℂ) * Complex.I)) * I₁ - I₂‖ +
            ‖Complex.exp (-((ξ 1 : ℂ) * Complex.I)) * I₃‖) + ‖I₄‖) + ‖I₅‖ := by
          gcongr; exact norm_add_le _ _
      _ ≤ (((‖Complex.exp (-((ξ 0 : ℂ) * Complex.I)) * I₁‖ + ‖I₂‖) +
            ‖Complex.exp (-((ξ 1 : ℂ) * Complex.I)) * I₃‖) + ‖I₄‖) + ‖I₅‖ := by
          gcongr; exact norm_sub_le _ _
      _ = ‖I₁‖ + ‖I₂‖ + ‖I₃‖ + ‖I₄‖ + ‖I₅‖ := by
          rw [norm_mul, norm_mul, hexp0, hexp1, one_mul, one_mul]
      _ ≤ 3 * M / |ξ 1| + 3 * M / |ξ 1| + 3 * M / |ξ 0| + 3 * M / |ξ 0| + 3 * M / |ξ 1| := by
          gcongr
      _ = 9 * M / |ξ 1| + 6 * M / |ξ 0| := by ring
  have h0pos : 0 < |ξ 0| := abs_pos.2 hξ₀_ne
  have h1pos : 0 < |ξ 1| := abs_pos.2 hξ₁_ne
  calc ‖Complex.exp (-((ξ 0 : ℂ) * Complex.I)) * I₁ - I₂ +
        Complex.exp (-((ξ 1 : ℂ) * Complex.I)) * I₃ - I₄ - I₅‖ / (|ξ 0| * |ξ 1|)
      ≤ (9 * M / |ξ 1| + 6 * M / |ξ 0|) / (|ξ 0| * |ξ 1|) := by gcongr
    _ = 9 * M / (|ξ 0| * |ξ 1| ^ 2) + 6 * M / (|ξ 0| ^ 2 * |ξ 1|) := by
        field_simp

private theorem box_cell_integral_ge (φ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (F : EuclideanSpace ℝ (Fin 2) → ℂ)
    (hF_cont : Continuous F) {M : ℝ} (hM0 : 0 ≤ M)
    (hdecomp : ∀ ξ : EuclideanSpace ℝ (Fin 2), ξ 0 ≠ 0 → ξ 1 ≠ 0 →
      ‖F ξ - boxCornerApprox φ (ξ 0) (ξ 1)‖ ≤
        9 * M / (|ξ 0| * |ξ 1| ^ 2) + 6 * M / (|ξ 0| ^ 2 * |ξ 1|))
    {k m : ℕ} (hk : 1 ≤ k) (hkm : k ≤ m) (hmk : (m : ℝ) ≤ 2 * k) :
    1 / (36 * (k : ℝ) ^ 2) ≤
      2 * (∫ x in (2 * Real.pi * k)..(2 * Real.pi * (k + 1)),
        ∫ y in (2 * Real.pi * m)..(2 * Real.pi * (m + 1)),
          ‖F (euclidTwoToProd.symm (x, y))‖ ^ 2 *
            (1 + ‖euclidTwoToProd.symm (x, y)‖ ^ 2)) +
      8 * Real.pi ^ 2 * (53 * (15 * M) ^ 2 / (64 * Real.pi ^ 4)) / (k : ℝ) ^ 4 := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let e₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
  let U : (EuclideanSpace ℝ (Fin 2) → ℝ) → ℝ → ℝ → ℂ :=
    fun h x y ↦ (h (x • e₀ + y • e₁) : ℂ)
  have heuclid_symm : ∀ x y : ℝ, euclidTwoToProd.symm (x, y) = x • e₀ + y • e₁ := by
    intro x y; ext i; fin_cases i <;> simp [euclidTwoToProd, e₀, e₁]
  have heuclid_norm_sq : ∀ x y : ℝ, ‖euclidTwoToProd.symm (x, y)‖ ^ 2 = x ^ 2 + y ^ 2 := by
    intro x y
    rw [heuclid_symm, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [e₀, e₁]
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast le_trans hk hkm
  let C_R : ℝ := 53 * (15 * M) ^ 2 / (64 * Real.pi ^ 4)
  let a₁ : ℝ := 2 * Real.pi * k
  let b₁ : ℝ := 2 * Real.pi * (k + 1)
  let a₂ : ℝ := 2 * Real.pi * m
  let b₂ : ℝ := 2 * Real.pi * (m + 1)
  have ha₁_pos : 0 < a₁ := by positivity
  have ha₂_pos : 0 < a₂ := by dsimp only [a₂]; positivity
  have hab₁ : a₁ ≤ b₁ := by dsimp only [a₁, b₁]; linarith [Real.two_pi_pos]
  have hab₂ : a₂ ≤ b₂ := by dsimp only [a₂, b₂]; linarith [Real.two_pi_pos]
  let G : ℝ → ℝ → ℝ := fun x y ↦
    ‖F (euclidTwoToProd.symm (x, y))‖ ^ 2 * (1 + ‖euclidTwoToProd.symm (x, y)‖ ^ 2)
  let C_fn : ℝ → ℝ → ℝ := fun x y ↦ ‖boxCornerApprox φ x y‖ ^ 2 * (1 + x ^ 2 + y ^ 2)
  let R_fn : ℝ → ℝ → ℝ := fun x y ↦
    (9 * M / (x * y ^ 2) + 6 * M / (x ^ 2 * y)) ^ 2 * (1 + x ^ 2 + y ^ 2)
  have hG_cont : Continuous fun q : ℝ × ℝ ↦ G q.1 q.2 := by
    have hsymm : Continuous euclidTwoToProd.symm := by
      rw [show (euclidTwoToProd.symm : ℝ × ℝ → EuclideanSpace ℝ (Fin 2)) =
          fun q ↦ q.1 • e₀ + q.2 • e₁ from funext fun q ↦ heuclid_symm q.1 q.2]
      fun_prop
    exact ((hF_cont.comp hsymm).norm.pow 2).mul (continuous_const.add (hsymm.norm.pow 2))
  have hC_cont : ContinuousOn (fun q : ℝ × ℝ ↦ C_fn q.1 q.2) (Icc a₁ b₁ ×ˢ Icc a₂ b₂) := by
    have hne : ∀ q ∈ Icc a₁ b₁ ×ˢ Icc a₂ b₂, (q.1 : ℂ) * (q.2 : ℂ) ≠ 0 := by
      rintro ⟨x, y⟩ ⟨⟨hx1, _⟩, ⟨hy1, _⟩⟩
      have hx0 : x ≠ 0 := (lt_of_lt_of_le ha₁_pos hx1).ne'
      have hy0 : y ≠ 0 := (lt_of_lt_of_le ha₂_pos hy1).ne'
      exact mul_ne_zero (Complex.ofReal_ne_zero.2 hx0) (Complex.ofReal_ne_zero.2 hy0)
    refine ContinuousOn.mul ?_ (by fun_prop)
    exact ContinuousOn.pow
      (ContinuousOn.norm (ContinuousOn.div (by fun_prop) (by fun_prop) hne)) 2
  have hR_cont : ContinuousOn (fun q : ℝ × ℝ ↦ R_fn q.1 q.2) (Icc a₁ b₁ ×ˢ Icc a₂ b₂) := by
    have hne1 : ∀ q ∈ Icc a₁ b₁ ×ˢ Icc a₂ b₂, q.1 * q.2 ^ 2 ≠ 0 := by
      rintro ⟨x, y⟩ ⟨⟨hx1, _⟩, ⟨hy1, _⟩⟩
      have hx0 : 0 < x := lt_of_lt_of_le ha₁_pos hx1
      have hy0 : 0 < y := lt_of_lt_of_le ha₂_pos hy1
      positivity
    have hne2 : ∀ q ∈ Icc a₁ b₁ ×ˢ Icc a₂ b₂, q.1 ^ 2 * q.2 ≠ 0 := by
      rintro ⟨x, y⟩ ⟨⟨hx1, _⟩, ⟨hy1, _⟩⟩
      have hx0 : 0 < x := lt_of_lt_of_le ha₁_pos hx1
      have hy0 : 0 < y := lt_of_lt_of_le ha₂_pos hy1
      positivity
    refine ContinuousOn.mul (ContinuousOn.pow (ContinuousOn.add
      (ContinuousOn.div continuousOn_const (by fun_prop) hne1)
      (ContinuousOn.div continuousOn_const (by fun_prop) hne2)) 2) (by fun_prop)
  have hpt_CR : ∀ x ∈ Icc a₁ b₁, ∀ y ∈ Icc a₂ b₂,
      C_fn x y ≤ 2 * G x y + 2 * R_fn x y := by
    intro x hx y hy
    have hxpos : 0 < x := lt_of_lt_of_le ha₁_pos hx.1
    have hypos : 0 < y := lt_of_lt_of_le ha₂_pos hy.1
    have h0 : (euclidTwoToProd.symm (x, y)) 0 = x := by simp [heuclid_symm, e₀, e₁]
    have h1 : (euclidTwoToProd.symm (x, y)) 1 = y := by simp [heuclid_symm, e₀, e₁]
    have hdec := hdecomp (euclidTwoToProd.symm (x, y))
      (by rw [h0]; exact hxpos.ne') (by rw [h1]; exact hypos.ne')
    rw [h0, h1] at hdec
    have htri : ‖boxCornerApprox φ x y‖ ≤ ‖F (euclidTwoToProd.symm (x, y))‖ +
        (9 * M / (|x| * |y| ^ 2) + 6 * M / (|x| ^ 2 * |y|)) := by
      calc ‖boxCornerApprox φ x y‖
          = ‖F (euclidTwoToProd.symm (x, y)) -
              (F (euclidTwoToProd.symm (x, y)) - boxCornerApprox φ x y)‖ := by ring_nf
        _ ≤ ‖F (euclidTwoToProd.symm (x, y))‖ +
              ‖F (euclidTwoToProd.symm (x, y)) - boxCornerApprox φ x y‖ := norm_sub_le _ _
        _ ≤ ‖F (euclidTwoToProd.symm (x, y))‖ +
              (9 * M / (|x| * |y| ^ 2) + 6 * M / (|x| ^ 2 * |y|)) := by gcongr
    have hsq : ‖boxCornerApprox φ x y‖ ^ 2 ≤ 2 * ‖F (euclidTwoToProd.symm (x, y))‖ ^ 2 +
        2 * (9 * M / (x * y ^ 2) + 6 * M / (x ^ 2 * y)) ^ 2 := by
      rw [abs_of_pos hxpos, abs_of_pos hypos] at htri
      have h2 := two_mul_le_add_sq ‖F (euclidTwoToProd.symm (x, y))‖
        (9 * M / (x * y ^ 2) + 6 * M / (x ^ 2 * y))
      have hc_nn : 0 ≤ ‖boxCornerApprox φ x y‖ := norm_nonneg _
      have hsq_le : ‖boxCornerApprox φ x y‖ ^ 2 ≤ (‖F (euclidTwoToProd.symm (x, y))‖ +
          (9 * M / (x * y ^ 2) + 6 * M / (x ^ 2 * y))) ^ 2 :=
        sq_le_sq' (by linarith) htri
      linarith
    have hwt : 0 ≤ 1 + x ^ 2 + y ^ 2 := by positivity
    have hG_eq : G x y = ‖F (euclidTwoToProd.symm (x, y))‖ ^ 2 * (1 + x ^ 2 + y ^ 2) := by
      dsimp only [G]
      rw [heuclid_norm_sq]
      ring_nf
    dsimp only [C_fn, R_fn]
    rw [hG_eq]
    have hmul := mul_le_mul_of_nonneg_right hsq hwt
    rw [add_mul, mul_assoc, mul_assoc] at hmul
    exact hmul
  have hR_ub : ∀ x ∈ Icc a₁ b₁, ∀ y ∈ Icc a₂ b₂, R_fn x y ≤ C_R / (k : ℝ) ^ 4 := by
    intro x hx y hy
    obtain ⟨hx_lb, hx_ub, hy_lb, hy_ub⟩ := box_rect_bounds hk hkm hmk hx hy
    have hx0 : 0 ≤ x := by linarith
    have hy0 : 0 ≤ y := by linarith
    have h1_le : 1 ≤ Real.pi ^ 2 * k ^ 2 := by
      have hpi : 1 ≤ Real.pi := by linarith [Real.two_le_pi]
      have hpi2 : (1 : ℝ) ≤ Real.pi ^ 2 := one_le_pow₀ hpi
      have hk2 : (1 : ℝ) ≤ (k : ℝ) ^ 2 := one_le_pow₀ hk1
      calc (1 : ℝ) = 1 * 1 := by norm_num
        _ ≤ Real.pi ^ 2 * (k : ℝ) ^ 2 := mul_le_mul hpi2 hk2 zero_le_one (by positivity)
    have hwt_ub : 1 + x ^ 2 + y ^ 2 ≤ 53 * Real.pi ^ 2 * k ^ 2 := by
      have hx2 : x ^ 2 ≤ (4 * Real.pi * k) ^ 2 := sq_le_sq' (by linarith) hx_ub
      have hy2 : y ^ 2 ≤ (6 * Real.pi * k) ^ 2 := sq_le_sq' (by linarith) hy_ub
      have h16 : (4 * Real.pi * k) ^ 2 = 16 * Real.pi ^ 2 * k ^ 2 := by ring
      have h36 : (6 * Real.pi * k) ^ 2 = 36 * Real.pi ^ 2 * k ^ 2 := by ring
      linarith
    have hrem_ub : 9 * M / (x * y ^ 2) + 6 * M / (x ^ 2 * y) ≤
        15 * M / (8 * Real.pi ^ 3 * k ^ 3) := by
      have hx2 : (2 * Real.pi * k) ^ 2 ≤ x ^ 2 := sq_le_sq' (by linarith) hx_lb
      have hy2 : (2 * Real.pi * k) ^ 2 ≤ y ^ 2 := sq_le_sq' (by linarith) hy_lb
      have hxy2 : (2 * Real.pi * k) ^ 3 ≤ x * y ^ 2 := by
        calc (2 * Real.pi * k) ^ 3 = (2 * Real.pi * k) * (2 * Real.pi * k) ^ 2 := by ring
          _ ≤ x * y ^ 2 := mul_le_mul hx_lb hy2 (sq_nonneg _) hx0
      have hx2y : (2 * Real.pi * k) ^ 3 ≤ x ^ 2 * y := by
        calc (2 * Real.pi * k) ^ 3 = (2 * Real.pi * k) ^ 2 * (2 * Real.pi * k) := by ring
          _ ≤ x ^ 2 * y := mul_le_mul hx2 hy_lb (by positivity) (sq_nonneg x)
      have hd1 : 9 * M / (x * y ^ 2) ≤ 9 * M / (2 * Real.pi * k) ^ 3 :=
        div_le_div_of_nonneg_left (mul_nonneg (by norm_num) hM0) (by positivity) hxy2
      have hd2 : 6 * M / (x ^ 2 * y) ≤ 6 * M / (2 * Real.pi * k) ^ 3 :=
        div_le_div_of_nonneg_left (mul_nonneg (by norm_num) hM0) (by positivity) hx2y
      calc 9 * M / (x * y ^ 2) + 6 * M / (x ^ 2 * y)
          ≤ 9 * M / (2 * Real.pi * k) ^ 3 + 6 * M / (2 * Real.pi * k) ^ 3 :=
            add_le_add hd1 hd2
        _ = 15 * M / (8 * Real.pi ^ 3 * k ^ 3) := by ring
    have hrem_nn : 0 ≤ 9 * M / (x * y ^ 2) + 6 * M / (x ^ 2 * y) := by positivity
    have hrem_sq : (9 * M / (x * y ^ 2) + 6 * M / (x ^ 2 * y)) ^ 2 ≤
        (15 * M) ^ 2 / (64 * Real.pi ^ 6 * k ^ 6) := by
      calc (9 * M / (x * y ^ 2) + 6 * M / (x ^ 2 * y)) ^ 2
          ≤ (15 * M / (8 * Real.pi ^ 3 * k ^ 3)) ^ 2 :=
            sq_le_sq' (by linarith) hrem_ub
        _ = (15 * M) ^ 2 / (64 * Real.pi ^ 6 * k ^ 6) := by ring
    have hwt_nn : 0 ≤ 1 + x ^ 2 + y ^ 2 := by positivity
    dsimp only [R_fn, C_R]
    calc (9 * M / (x * y ^ 2) + 6 * M / (x ^ 2 * y)) ^ 2 * (1 + x ^ 2 + y ^ 2)
        ≤ ((15 * M) ^ 2 / (64 * Real.pi ^ 6 * k ^ 6)) * (53 * Real.pi ^ 2 * k ^ 2) :=
          mul_le_mul hrem_sq hwt_ub hwt_nn (by positivity)
      _ = (53 * (15 * M) ^ 2 / (64 * Real.pi ^ 4)) / k ^ 4 := by
          field_simp
  have hC_lb : 1 / (36 * (k : ℝ) ^ 2) ≤ ∫ x in a₁..b₁, ∫ y in a₂..b₂, C_fn x y := by
    have hwt_lb : ∀ x ∈ Icc a₁ b₁, ∀ y ∈ Icc a₂ b₂,
        1 / (144 * Real.pi ^ 2 * (k : ℝ) ^ 2) ≤ (1 + x ^ 2 + y ^ 2) / (x ^ 2 * y ^ 2) := by
      intro x hx y hy
      obtain ⟨hx_lb, hx_ub, hy_lb, hy_ub⟩ := box_rect_bounds hk hkm hmk hx hy
      have hxpos : 0 < x := lt_of_lt_of_le ha₁_pos hx.1
      have hypos : 0 < y := lt_of_lt_of_le ha₂_pos hy.1
      have hnum : 4 * Real.pi ^ 2 * k ^ 2 ≤ 1 + x ^ 2 + y ^ 2 := by
        have hx2 : (2 * Real.pi * k) ^ 2 ≤ x ^ 2 := sq_le_sq' (by linarith) hx_lb
        have h4 : (2 * Real.pi * k) ^ 2 = 4 * Real.pi ^ 2 * k ^ 2 := by ring
        have hy2_nn : 0 ≤ y ^ 2 := sq_nonneg y
        linarith
      have hden : x ^ 2 * y ^ 2 ≤ 576 * Real.pi ^ 4 * k ^ 4 := by
        have hx2 : x ^ 2 ≤ (4 * Real.pi * k) ^ 2 := sq_le_sq' (by linarith) hx_ub
        have hy2 : y ^ 2 ≤ (6 * Real.pi * k) ^ 2 := sq_le_sq' (by linarith) hy_ub
        calc x ^ 2 * y ^ 2 ≤ (4 * Real.pi * k) ^ 2 * (6 * Real.pi * k) ^ 2 :=
              mul_le_mul hx2 hy2 (sq_nonneg y) (by positivity)
          _ = 576 * Real.pi ^ 4 * k ^ 4 := by ring
      have hden_pos : 0 < x ^ 2 * y ^ 2 := by positivity
      calc 1 / (144 * Real.pi ^ 2 * (k : ℝ) ^ 2)
          = (4 * Real.pi ^ 2 * k ^ 2) / (576 * Real.pi ^ 4 * k ^ 4) := by field_simp; ring
        _ ≤ (1 + x ^ 2 + y ^ 2) / (x ^ 2 * y ^ 2) :=
            div_le_div₀ (by positivity) hnum hden_pos hden
    let numC : ℝ → ℝ → ℂ := fun x y ↦
      (-1 + U φ 1 0 * Complex.exp (-((x : ℂ) * Complex.I))) +
        (U φ 0 1 - U φ 1 1 * Complex.exp (-((x : ℂ) * Complex.I))) *
          Complex.exp (-((y : ℂ) * Complex.I))
    have hC_eq : ∀ x ∈ Icc a₁ b₁, ∀ y ∈ Icc a₂ b₂,
        C_fn x y = ‖numC x y‖ ^ 2 * ((1 + x ^ 2 + y ^ 2) / (x ^ 2 * y ^ 2)) := by
      intro x hx y hy
      have hexp : Complex.exp (-(((x + y : ℝ) : ℂ) * Complex.I)) =
          Complex.exp (-((x : ℂ) * Complex.I)) * Complex.exp (-((y : ℂ) * Complex.I)) := by
        push_cast
        rw [add_mul, neg_add, Complex.exp_add]
      have hnum_eq : boxCornerApprox φ x y = numC x y / ((x : ℂ) * (y : ℂ)) := by
        change (-1 + (φ (1 • e₀ + 0 • e₁) : ℂ) * Complex.exp (-((x : ℂ) * Complex.I)) +
          (φ (0 • e₀ + 1 • e₁) : ℂ) * Complex.exp (-((y : ℂ) * Complex.I)) -
          (φ (1 • e₀ + 1 • e₁) : ℂ) * Complex.exp (-(((x + y : ℝ) : ℂ) * Complex.I))) /
          ((x : ℂ) * (y : ℂ)) = numC x y / ((x : ℂ) * (y : ℂ))
        simp only [numC, U, one_smul, zero_smul, add_zero, zero_add, hexp]
        congr 1
        ring
      dsimp only [C_fn]
      rw [hnum_eq, norm_div, norm_mul, Complex.norm_real, Complex.norm_real, div_pow, mul_pow]
      simp only [Real.norm_eq_abs, sq_abs]
      ring
    have hC_pt : ∀ x ∈ Icc a₁ b₁, ∀ y ∈ Icc a₂ b₂,
        (1 / (144 * Real.pi ^ 2 * (k : ℝ) ^ 2)) * ‖numC x y‖ ^ 2 ≤ C_fn x y := by
      intro x hx y hy
      rw [hC_eq x hx y hy, mul_comm]
      exact mul_le_mul_of_nonneg_left (hwt_lb x hx y hy) (sq_nonneg _)
    have hstep1 : (1 / (144 * Real.pi ^ 2 * (k : ℝ) ^ 2)) *
        (∫ x in a₁..b₁, ∫ y in a₂..b₂, ‖numC x y‖ ^ 2) ≤
        ∫ x in a₁..b₁, ∫ y in a₂..b₂, C_fn x y := by
      have hmono := intervalIntegral_integral_mono_on hab₁ hab₂
        (by fun_prop : Continuous fun q : ℝ × ℝ ↦
          (1 / (144 * Real.pi ^ 2 * (k : ℝ) ^ 2)) * ‖numC q.1 q.2‖ ^ 2).continuousOn
        hC_cont hC_pt
      simp_rw [intervalIntegral.integral_const_mul] at hmono
      exact hmono
    have hparseval : 4 * Real.pi ^ 2 ≤ ∫ x in a₁..b₁, ∫ y in a₂..b₂, ‖numC x y‖ ^ 2 := by
      have hb₂_eq : b₂ = a₂ + 2 * Real.pi := by dsimp only [a₂, b₂]; ring
      have hb₁_eq : b₁ = a₁ + 2 * Real.pi := by dsimp only [a₁, b₁]; ring
      have hinner_p : ∀ x : ℝ, ∫ y in a₂..b₂, ‖numC x y‖ ^ 2 =
          2 * Real.pi * (‖-1 + U φ 1 0 * Complex.exp (-((x : ℂ) * Complex.I))‖ ^ 2 +
            ‖U φ 0 1 - U φ 1 1 * Complex.exp (-((x : ℂ) * Complex.I))‖ ^ 2) := by
        intro x
        rw [hb₂_eq]
        exact intervalIntegral_norm_add_mul_exp_sq a₂
          (-1 + U φ 1 0 * Complex.exp (-((x : ℂ) * Complex.I)))
          (U φ 0 1 - U φ 1 1 * Complex.exp (-((x : ℂ) * Complex.I)))
      simp_rw [hinner_p]
      have hmono_x : (∫ x in a₁..b₁,
          2 * Real.pi * ‖-1 + U φ 1 0 * Complex.exp (-((x : ℂ) * Complex.I))‖ ^ 2) ≤
          ∫ x in a₁..b₁, 2 * Real.pi *
            (‖-1 + U φ 1 0 * Complex.exp (-((x : ℂ) * Complex.I))‖ ^ 2 +
              ‖U φ 0 1 - U φ 1 1 * Complex.exp (-((x : ℂ) * Complex.I))‖ ^ 2) := by
        refine intervalIntegral.integral_mono_on hab₁
          ((by fun_prop : Continuous fun x : ℝ ↦
            2 * Real.pi * ‖-1 + U φ 1 0 *
              Complex.exp (-((x : ℂ) * Complex.I))‖ ^ 2).intervalIntegrable a₁ b₁)
          ((by fun_prop : Continuous fun x : ℝ ↦ 2 * Real.pi *
            (‖-1 + U φ 1 0 * Complex.exp (-((x : ℂ) * Complex.I))‖ ^ 2 +
              ‖U φ 0 1 - U φ 1 1 *
                Complex.exp (-((x : ℂ) * Complex.I))‖ ^ 2)).intervalIntegrable a₁ b₁)
          fun x _ ↦ ?_
        have hsq : 0 ≤ ‖U φ 0 1 - U φ 1 1 * Complex.exp (-((x : ℂ) * Complex.I))‖ ^ 2 :=
          sq_nonneg _
        exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hsq) Real.two_pi_pos.le
      rw [intervalIntegral.integral_const_mul, hb₁_eq,
        intervalIntegral_norm_add_mul_exp_sq a₁ (-1 : ℂ) (U φ 1 0)] at hmono_x
      have h1_le : 4 * Real.pi ^ 2 ≤
          2 * Real.pi * (2 * Real.pi * (‖(-1 : ℂ)‖ ^ 2 + ‖U φ 1 0‖ ^ 2)) := by
        rw [norm_neg, norm_one, one_pow]
        have h1u : (1 : ℝ) ≤ 1 + ‖U φ 1 0‖ ^ 2 := le_add_of_nonneg_right (sq_nonneg _)
        calc 4 * Real.pi ^ 2
            = 2 * Real.pi * (2 * Real.pi * 1) := by ring
          _ ≤ 2 * Real.pi * (2 * Real.pi * (1 + ‖U φ 1 0‖ ^ 2)) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left h1u Real.two_pi_pos.le) Real.two_pi_pos.le
      rw [hb₁_eq]
      exact h1_le.trans hmono_x
    calc 1 / (36 * (k : ℝ) ^ 2)
        = (1 / (144 * Real.pi ^ 2 * (k : ℝ) ^ 2)) * (4 * Real.pi ^ 2) := by field_simp; ring
      _ ≤ (1 / (144 * Real.pi ^ 2 * (k : ℝ) ^ 2)) *
            (∫ x in a₁..b₁, ∫ y in a₂..b₂, ‖numC x y‖ ^ 2) := by gcongr
      _ ≤ ∫ x in a₁..b₁, ∫ y in a₂..b₂, C_fn x y := hstep1
  have hR_int : (∫ x in a₁..b₁, ∫ y in a₂..b₂, R_fn x y) ≤
      4 * Real.pi ^ 2 * (C_R / (k : ℝ) ^ 4) := by
    have hmono := intervalIntegral_integral_mono_on hab₁ hab₂ hR_cont continuousOn_const hR_ub
    simp_rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
    have hconst : (b₁ - a₁) * ((b₂ - a₂) * (C_R / (k : ℝ) ^ 4)) =
        4 * Real.pi ^ 2 * (C_R / (k : ℝ) ^ 4) := by
      dsimp only [a₁, b₁, a₂, b₂]
      ring
    rwa [hconst] at hmono
  have hsplit_int : (∫ x in a₁..b₁, ∫ y in a₂..b₂, C_fn x y) ≤
      2 * (∫ x in a₁..b₁, ∫ y in a₂..b₂, G x y) +
        2 * (∫ x in a₁..b₁, ∫ y in a₂..b₂, R_fn x y) := by
    have hmono := intervalIntegral_integral_mono_on hab₁ hab₂ hC_cont
      ((hG_cont.continuousOn.const_mul 2).add (hR_cont.const_mul 2)) hpt_CR
    dsimp only [Pi.add_apply] at hmono
    have hG_int : IntegrableOn (fun q : ℝ × ℝ ↦ 2 * G q.1 q.2) (Icc a₁ b₁ ×ˢ Icc a₂ b₂) :=
      (hG_cont.continuousOn.const_mul 2).integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
    have hR_int2 : IntegrableOn (fun q : ℝ × ℝ ↦ 2 * R_fn q.1 q.2) (Icc a₁ b₁ ×ˢ Icc a₂ b₂) :=
      (hR_cont.const_mul 2).integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
    have hprod : (volume.restrict (Icc a₁ b₁)).prod (volume.restrict (Icc a₂ b₂)) =
        volume.restrict (Icc a₁ b₁ ×ˢ Icc a₂ b₂) := by
      rw [Measure.volume_eq_prod, Measure.prod_restrict]
    have hsum_eq : (∫ x in a₁..b₁, ∫ y in a₂..b₂, (2 * G x y + 2 * R_fn x y)) =
        (∫ x in a₁..b₁, ∫ y in a₂..b₂, 2 * G x y) +
          ∫ x in a₁..b₁, ∫ y in a₂..b₂, 2 * R_fn x y := by
      simp_rw [intervalIntegral.integral_of_le hab₂, intervalIntegral.integral_of_le hab₁,
        ← integral_Icc_eq_integral_Ioc]
      rw [← integral_prod (fun q : ℝ × ℝ ↦ 2 * G q.1 q.2) (by rwa [hprod]),
        ← integral_prod (fun q : ℝ × ℝ ↦ 2 * R_fn q.1 q.2) (by rwa [hprod]),
        ← integral_prod (fun q : ℝ × ℝ ↦ 2 * G q.1 q.2 + 2 * R_fn q.1 q.2)
          (by rw [hprod]; exact hG_int.add hR_int2),
        hprod, integral_add hG_int hR_int2]
    simp_rw [intervalIntegral.integral_const_mul] at hsum_eq
    linarith
  have h2R : 2 * (4 * Real.pi ^ 2 * (C_R / (k : ℝ) ^ 4)) =
      8 * Real.pi ^ 2 * C_R / (k : ℝ) ^ 4 := by ring
  change 1 / (36 * (k : ℝ) ^ 2) ≤
    2 * (∫ x in a₁..b₁, ∫ y in a₂..b₂, G x y) + 8 * Real.pi ^ 2 * C_R / (k : ℝ) ^ 4
  linarith

end MeasureTheory

namespace Distribution

/-- **Planar unit-box corner sharpness witness.** The regular distribution induced by the indicator
of `[0, 1]²` in `ℝ²` fails `Distribution.IsMicrolocallySobolevAt` at the corner `x₀ = 0`, diagonal
frequency `ξ₀ = (1, 1)`, and Sobolev order `s = 1`. -/
theorem not_isMicrolocallySobolevAt_ofFun_indicator_box :
    ¬ (ofFun (⊤ : Opens (EuclideanSpace ℝ (Fin 2)))
        (Set.indicator unitBoxTwo (fun _ ↦ (1 : ℂ))) volume ⊤).IsMicrolocallySobolevAt
        1 0 (WithLp.toLp 2 ![1, 1]) := by
  intro hmem
  have hbox_meas : MeasurableSet unitBoxTwo :=
    (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc).preimage
      (PiLp.continuous_ofLp 2 (fun _ : Fin 2 ↦ ℝ)).measurable
  have hbox_comp : IsCompact unitBoxTwo := by
    refine (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 2).of_isClosed_subset
      ((isClosed_set_pi fun _ _ ↦ isClosed_Icc).preimage
        (PiLp.continuous_ofLp 2 (fun _ : Fin 2 ↦ ℝ))) fun q hq ↦ ?_
    rw [Metric.mem_closedBall, dist_zero_right, ← sq_le_sq₀ (norm_nonneg _) (by norm_num),
      EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    have h0 := hq (0 : Fin 2) trivial
    have h1 := hq (1 : Fin 2) trivial
    simp only [Real.norm_eq_abs, sq_abs]
    nlinarith [sq_nonneg (q 0), sq_nonneg (q 1), h0.1, h0.2, h1.1, h1.2]
  have hf_loc : LocallyIntegrable (Set.indicator unitBoxTwo (fun _ ↦ (1 : ℂ))) volume :=
    ((integrable_indicator_iff hbox_meas).2
      (integrableOn_const hbox_comp.measure_lt_top.ne)).locallyIntegrable
  obtain ⟨φ, hφ0, Γ, hΓ, hξ₀, hint⟩ :=
    (isMicrolocallySobolevAt_ofFun_iff_angularFourierEuclidean
      hf_loc 0 (WithLp.toLp 2 ![1, 1]) 1).1 hmem
  let e₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let e₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
  let φ₀ : EuclideanSpace ℝ (Fin 2) → ℝ := φ
  let φ₁ := dirDeriv φ₀ e₀
  let φ₂ := dirDeriv φ₀ e₁
  let φ₁₁ := dirDeriv φ₁ e₀
  let φ₂₂ := dirDeriv φ₂ e₁
  let φ₁₂ := dirDeriv φ₁ e₁
  let φ₁₂₂ := dirDeriv φ₁₂ e₁
  have hφ₀ : ContDiff ℝ ∞ φ₀ := φ.contDiff
  have hφ₁ : ContDiff ℝ ∞ φ₁ := contDiff_dirDeriv hφ₀ e₀
  have hφ₂ : ContDiff ℝ ∞ φ₂ := contDiff_dirDeriv hφ₀ e₁
  have hφ₁₁ : ContDiff ℝ ∞ φ₁₁ := contDiff_dirDeriv hφ₁ e₀
  have hφ₂₂ : ContDiff ℝ ∞ φ₂₂ := contDiff_dirDeriv hφ₂ e₁
  have hφ₁₂ : ContDiff ℝ ∞ φ₁₂ := contDiff_dirDeriv hφ₁ e₁
  have hφ₁₂₂ : ContDiff ℝ ∞ φ₁₂₂ := contDiff_dirDeriv hφ₁₂ e₁
  let U : (EuclideanSpace ℝ (Fin 2) → ℝ) → ℝ → ℝ → ℂ := fun g x y ↦ (g (x • e₀ + y • e₁) : ℂ)
  have hcomp_sq : IsCompact (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) := isCompact_Icc.prod isCompact_Icc
  have hex_bd : ∀ {g : EuclideanSpace ℝ (Fin 2) → ℝ}, ContDiff ℝ ∞ g →
      ∃ C : ℝ, ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, ‖U g x y‖ ≤ C := by
    intro g hg
    have hc : Continuous (fun q : ℝ × ℝ ↦ U g q.1 q.2) := by
      have hgc := hg.continuous; fun_prop
    obtain ⟨C, hC⟩ := hcomp_sq.exists_bound_of_continuousOn hc.continuousOn
    exact ⟨C, fun x hx y hy ↦ hC (x, y) ⟨hx, hy⟩⟩
  obtain ⟨M₁, hM₁⟩ := hex_bd hφ₁; obtain ⟨M₂, hM₂⟩ := hex_bd hφ₂
  obtain ⟨M₁₁, hM₁₁⟩ := hex_bd hφ₁₁; obtain ⟨M₂₂, hM₂₂⟩ := hex_bd hφ₂₂
  obtain ⟨M₁₂, hM₁₂⟩ := hex_bd hφ₁₂; obtain ⟨M₁₂₂, hM₁₂₂⟩ := hex_bd hφ₁₂₂
  set M : ℝ := max (max (max M₁ M₂) (max M₁₁ M₂₂)) (max (max M₁₂ M₁₂₂) 0)
  have hM0 : 0 ≤ M := le_trans (le_max_right _ 0) (le_max_right _ _)
  have hb_all : ∀ (g : EuclideanSpace ℝ (Fin 2) → ℝ),
      (g = (fun p ↦ fderiv ℝ φ₀ p e₀) ∨ g = (fun p ↦ fderiv ℝ φ₀ p e₁) ∨
       g = (fun p ↦ fderiv ℝ (fun q ↦ fderiv ℝ φ₀ q e₀) p e₀) ∨
       g = (fun p ↦ fderiv ℝ (fun q ↦ fderiv ℝ φ₀ q e₁) p e₁) ∨
       g = (fun p ↦ fderiv ℝ (fun q ↦ fderiv ℝ φ₀ q e₀) p e₁) ∨
       g = (fun p ↦ fderiv ℝ (fun q ↦ fderiv ℝ (fun r ↦ fderiv ℝ φ₀ r e₀) q e₁) p e₁)) →
      ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, ‖U g x y‖ ≤ M := by
    rintro g (rfl | rfl | rfl | rfl | rfl | rfl) x hx y hy
    · exact (hM₁ x hx y hy).trans (by grind)
    · exact (hM₂ x hx y hy).trans (by grind)
    · exact (hM₁₁ x hx y hy).trans (by grind)
    · exact (hM₂₂ x hx y hy).trans (by grind)
    · exact (hM₁₂ x hx y hy).trans (by grind)
    · exact (hM₁₂₂ x hx y hy).trans (by grind)
  have hu00 : φ₀ 0 = 1 := hφ0.self_of_nhds
  let F : EuclideanSpace ℝ (Fin 2) → ℂ :=
    angularFourierEuclidean (fun q ↦ (φ q : ℂ) * unitBoxTwo.indicator (fun _ ↦ (1 : ℂ)) q)
  have hF_cont : Continuous F := by
    have h1 : F = fun p ↦ 𝓕 (fun q ↦ (φ q : ℂ) * unitBoxTwo.indicator (fun _ ↦ (1 : ℂ)) q)
        ((2 * Real.pi)⁻¹ • p) := funext (angularFourierEuclidean_eq_fourier _)
    rw [h1]
    refine Continuous.comp ?_ (continuous_const_smul _)
    refine VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ ?_
    have hmeas : AEStronglyMeasurable
        (fun q ↦ (φ q : ℂ) * unitBoxTwo.indicator (fun _ ↦ (1 : ℂ)) q) :=
      (Complex.continuous_ofReal.comp φ.contDiff.continuous).aestronglyMeasurable.mul
        (aestronglyMeasurable_const.indicator hbox_meas)
    have hint_φ : Integrable (fun q ↦ ‖(φ q : ℂ)‖) :=
      (Complex.continuous_ofReal.comp φ.contDiff.continuous).norm.integrable_of_hasCompactSupport
        (φ.hasCompactSupport.comp_left Complex.ofReal_zero).norm
    refine hint_φ.mono hmeas (.of_forall fun q ↦ ?_)
    by_cases hq : q ∈ unitBoxTwo <;> simp [hq]
  have hdecomp : ∀ ξ : EuclideanSpace ℝ (Fin 2), ξ 0 ≠ 0 → ξ 1 ≠ 0 →
      ‖F ξ - boxCornerApprox φ₀ (ξ 0) (ξ 1)‖ ≤
        9 * M / (|ξ 0| * |ξ 1| ^ 2) + 6 * M / (|ξ 0| ^ 2 * |ξ 1|) :=
    box_angularFourierEuclidean_corner_sub_le φ₀ hφ₀ hu00 hb_all
  obtain ⟨δ₁, hδ₁, hball₁⟩ := Metric.isOpen_iff.1 Γ.isOpen (WithLp.toLp 2 ![1, 1]) hξ₀
  set δ : ℝ := min δ₁ (1 / 4)
  have hδ_pos : 0 < δ := lt_min hδ₁ (by norm_num)
  have hδ_le : δ ≤ 1 / 4 := min_le_right _ _
  have hball : Metric.ball (WithLp.toLp 2 ![1, 1] : EuclideanSpace ℝ (Fin 2)) δ ⊆ (Γ : Set _) :=
    (Metric.ball_subset_ball (min_le_left _ _)).trans hball₁
  obtain ⟨K₀, hK₀⟩ := exists_nat_gt (8 / δ)
  set K₁ : ℕ := max K₀ 1
  have hK₁_pos : ∀ k : ℕ, K₁ ≤ k → 0 < (k : ℝ) := fun k hk ↦
    Nat.cast_pos.2 (lt_of_lt_of_le (lt_of_lt_of_le Nat.zero_lt_one (le_max_right K₀ 1)) hk)
  have hK₁_gt : ∀ k : ℕ, K₁ ≤ k → 8 / δ < (k : ℝ) := fun k hk ↦
    lt_of_lt_of_le hK₀ (Nat.cast_le.2 (le_trans (le_max_left K₀ 1) hk))
  let mCount : ℕ → ℕ := fun k ↦ Nat.floor ((δ / 4) * (k : ℝ))
  have hmCount_ge : ∀ k : ℕ, K₁ ≤ k → (δ / 8) * (k : ℝ) ≤ (mCount k : ℝ) := by
    intro k hk
    have hk4 : 8 / δ < (k : ℝ) := hK₁_gt k hk
    have h1 : 2 < (δ / 4) * (k : ℝ) := by
      calc (2 : ℝ) = (δ / 4) * (8 / δ) := by field_simp; ring
        _ < (δ / 4) * (k : ℝ) := by gcongr
    have hfl := Nat.sub_one_lt_floor ((δ / 4) * (k : ℝ))
    linarith
  have hmCount_le : ∀ k : ℕ, (mCount k : ℝ) ≤ (δ / 4) * (k : ℝ) :=
    fun k ↦ Nat.floor_le (by positivity)
  let S : ℕ → ℕ → Set (EuclideanSpace ℝ (Fin 2)) := fun k m ↦
    {ξ | ξ 0 ∈ Ioo (2 * Real.pi * k) (2 * Real.pi * (k + 1)) ∧
      ξ 1 ∈ Ioo (2 * Real.pi * m) (2 * Real.pi * (m + 1))}
  have hS_meas : ∀ k m, MeasurableSet (S k m) := fun k m ↦ by
    have h0 : Measurable (fun ξ : EuclideanSpace ℝ (Fin 2) ↦ ξ 0) :=
      (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).measurable
    have h1 : Measurable (fun ξ : EuclideanSpace ℝ (Fin 2) ↦ ξ 1) :=
      (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1).measurable
    exact (h0 measurableSet_Ioo).inter (h1 measurableSet_Ioo)
  have hS_disj : Pairwise fun p q : ℕ × ℕ ↦ Disjoint (S p.1 p.2) (S q.1 q.2) := by
    rintro ⟨k₁, m₁⟩ ⟨k₂, m₂⟩ hpq
    rw [Set.disjoint_left]
    rintro ξ ⟨hx₁, hy₁⟩ ⟨hx₂, hy₂⟩
    by_cases hk : k₁ = k₂
    · have hm : m₁ ≠ m₂ := fun h ↦ hpq (Prod.ext hk h)
      rcases lt_or_gt_of_ne hm with h | h
      · have hle : (m₁ + 1 : ℝ) ≤ m₂ := by exact_mod_cast h
        have hpi : 2 * Real.pi * (m₁ + 1) ≤ 2 * Real.pi * m₂ := by gcongr
        linarith [hy₁.2, hy₂.1]
      · have hle : (m₂ + 1 : ℝ) ≤ m₁ := by exact_mod_cast h
        have hpi : 2 * Real.pi * (m₂ + 1) ≤ 2 * Real.pi * m₁ := by gcongr
        linarith [hy₂.2, hy₁.1]
    · rcases lt_or_gt_of_ne hk with h | h
      · have hle : (k₁ + 1 : ℝ) ≤ k₂ := by exact_mod_cast h
        have hpi : 2 * Real.pi * (k₁ + 1) ≤ 2 * Real.pi * k₂ := by gcongr
        linarith [hx₁.2, hx₂.1]
      · have hle : (k₂ + 1 : ℝ) ≤ k₁ := by exact_mod_cast h
        have hpi : 2 * Real.pi * (k₂ + 1) ≤ 2 * Real.pi * k₁ := by gcongr
        linarith [hx₂.2, hx₁.1]
  have hS_sub : ∀ k : ℕ, K₁ ≤ k → ∀ m ∈ Finset.Ico k (k + mCount k),
      S k m ⊆ (Γ : Set _) := by
    intro k hk m hm ξ ⟨hx, hy⟩
    rw [Finset.mem_Ico] at hm
    have hk_pos : 0 < (k : ℝ) := hK₁_pos k hk
    have ht : 0 < 2 * Real.pi * k := by positivity
    have hball_mem : (2 * Real.pi * k)⁻¹ • ξ ∈ Metric.ball (WithLp.toLp 2 ![1, 1]) δ := by
      rw [Metric.mem_ball, dist_eq_norm, ← sq_lt_sq₀ (norm_nonneg _) hδ_pos.le,
        EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
        Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
      have hx0 : 0 < (2 * Real.pi * k)⁻¹ * ξ 0 - 1 := by
        rw [inv_mul_eq_div, sub_pos, one_lt_div ht]
        exact hx.1
      have hx1 : (2 * Real.pi * k)⁻¹ * ξ 0 - 1 < δ / 4 := by
        have hlt : (2 * Real.pi * k)⁻¹ * ξ 0 - 1 < 1 / (k : ℝ) := by
          rw [inv_mul_eq_div, sub_lt_iff_lt_add, div_lt_iff₀ ht]
          calc ξ 0 < 2 * Real.pi * (k + 1) := hx.2
            _ = (1 / (k : ℝ) + 1) * (2 * Real.pi * k) := by field_simp; ring
        have hk4 : 1 / (k : ℝ) < δ / 4 := by
          rw [div_lt_div_iff₀ hk_pos (by norm_num)]
          have hk4' := (div_lt_iff₀ hδ_pos).1 (hK₁_gt k hk)
          linarith
        linarith
      have hy0 : 0 ≤ (2 * Real.pi * k)⁻¹ * ξ 1 - 1 := by
        have hkm : 2 * Real.pi * k ≤ 2 * Real.pi * m := by
          have : (k : ℝ) ≤ m := by exact_mod_cast hm.1
          gcongr
        rw [inv_mul_eq_div, sub_nonneg, one_le_div ht]
        linarith [hy.1]
      have hy1 : (2 * Real.pi * k)⁻¹ * ξ 1 - 1 < δ / 4 := by
        have hm1 : (m + 1 : ℝ) ≤ k + mCount k := by exact_mod_cast hm.2
        have hlt : (2 * Real.pi * k)⁻¹ * ξ 1 - 1 < (mCount k : ℝ) / (k : ℝ) := by
          rw [inv_mul_eq_div, sub_lt_iff_lt_add, div_lt_iff₀ ht]
          calc ξ 1 < 2 * Real.pi * (m + 1) := hy.2
            _ ≤ 2 * Real.pi * (k + mCount k) := by gcongr
            _ = ((mCount k : ℝ) / (k : ℝ) + 1) * (2 * Real.pi * k) := by field_simp; ring
        have hmc : (mCount k : ℝ) / (k : ℝ) ≤ δ / 4 := by
          rw [div_le_iff₀ hk_pos]
          exact hmCount_le k
        linarith
      have hsq1 : ((2 * Real.pi * k)⁻¹ * ξ 0 - 1) ^ 2 < (δ / 4) ^ 2 :=
        sq_lt_sq' (by linarith) hx1
      have hsq2 : ((2 * Real.pi * k)⁻¹ * ξ 1 - 1) ^ 2 < (δ / 4) ^ 2 :=
        sq_lt_sq' (by linarith) hy1
      nlinarith
    have hsmul := hΓ.smul_mem ht (hball hball_mem)
    rwa [smul_smul, mul_inv_cancel₀ ht.ne', one_smul] at hsmul
  let g : EuclideanSpace ℝ (Fin 2) → ℝ := fun ξ ↦ ‖F ξ‖ ^ 2 * (1 + ‖ξ‖ ^ 2)
  have hg0 : ∀ ξ, 0 ≤ g ξ := fun _ ↦ by positivity
  have hint_g : IntegrableOn g (Γ : Set _) := by
    refine hint.congr_fun (fun ξ _ ↦ ?_) Γ.isOpen.measurableSet
    change ‖F ξ‖ ^ 2 * (1 + ‖ξ‖ ^ 2) ^ (1 : ℝ) = ‖F ξ‖ ^ 2 * (1 + ‖ξ‖ ^ 2)
    rw [Real.rpow_one]
  have hfin : (∫⁻ ξ in (Γ : Set _), ENNReal.ofReal (g ξ)) < ⊤ := by
    have h2 : (∫⁻ ξ in (Γ : Set _), ‖g ξ‖ₑ) < ⊤ := hint_g.2
    simp_rw [← ofReal_norm, Real.norm_of_nonneg (hg0 _)] at h2
    exact h2
  let IΓ : ℝ := (∫⁻ ξ in (Γ : Set _), ENNReal.ofReal (g ξ)).toReal
  have hIΓ0 : 0 ≤ IΓ := ENNReal.toReal_nonneg
  have hIΓ_eq : (∫⁻ ξ in (Γ : Set _), ENNReal.ofReal (g ξ)) = ENNReal.ofReal IΓ :=
    (ENNReal.ofReal_toReal hfin.ne).symm
  let C_R : ℝ := 53 * (15 * M) ^ 2 / (64 * Real.pi ^ 4)
  have heuclid_symm : ∀ x y : ℝ, euclidTwoToProd.symm (x, y) = x • e₀ + y • e₁ := by
    intro x y; ext i; fin_cases i <;> simp [euclidTwoToProd, e₀, e₁]
  have hsum_bd : ∀ N : ℕ, ∑ k ∈ Finset.Ico K₁ (N + 1), (1 : ℝ) / (k : ℝ) ≤
      (2 * IΓ + 2 * Real.pi ^ 2 * δ * C_R * ∑' k : ℕ, (1 : ℝ) / (k : ℝ) ^ 3) * (288 / δ) := by
    intro N
    let P : Finset (ℕ × ℕ) :=
      (Finset.Ico K₁ (N + 1)).biUnion fun k ↦ (Finset.Ico k (k + mCount k)).image (k, ·)
    have hP_sub : (⋃ p ∈ P, S p.1 p.2) ⊆ (Γ : Set _) := by
      refine iUnion₂_subset fun p hp ↦ ?_
      rcases Finset.mem_biUnion.1 hp with ⟨k, hk, hpm⟩
      rcases Finset.mem_image.1 hpm with ⟨m, hm, rfl⟩
      exact hS_sub k (Finset.mem_Ico.1 hk).1 m hm
    have hP_disj : (P : Set (ℕ × ℕ)).PairwiseDisjoint (fun p : ℕ × ℕ ↦ S p.1 p.2) :=
      fun _ _ _ _ hpq ↦ hS_disj hpq
    have hlint_sum : (∑ p ∈ P, ∫⁻ ξ in S p.1 p.2, ENNReal.ofReal (g ξ)) ≤ ENNReal.ofReal IΓ := by
      rw [← hIΓ_eq, ← lintegral_biUnion_finset (s := P) hP_disj (fun p _ ↦ hS_meas p.1 p.2)]
      exact lintegral_mono_set hP_sub
    have hG_cont : Continuous fun q : ℝ × ℝ ↦ g (euclidTwoToProd.symm (q.1, q.2)) := by
      have hsymm : Continuous euclidTwoToProd.symm := by
        rw [show (euclidTwoToProd.symm : ℝ × ℝ → EuclideanSpace ℝ (Fin 2)) =
            fun q ↦ q.1 • e₀ + q.2 • e₁ from funext fun q ↦ heuclid_symm q.1 q.2]
        fun_prop
      exact ((hF_cont.comp hsymm).norm.pow 2).mul (continuous_const.add (hsymm.norm.pow 2))
    have hS_eq : ∀ p ∈ P, (∫⁻ ξ in S p.1 p.2, ENNReal.ofReal (g ξ)) =
        ENNReal.ofReal (∫ x in (2 * Real.pi * p.1)..(2 * Real.pi * (p.1 + 1)),
          ∫ y in (2 * Real.pi * p.2)..(2 * Real.pi * (p.2 + 1)),
            g (euclidTwoToProd.symm (x, y))) := by
      rintro ⟨k, m⟩ _
      have hsymm_eq : ∀ ξ : EuclideanSpace ℝ (Fin 2), euclidTwoToProd.symm (ξ 0, ξ 1) = ξ := by
        intro ξ; ext i; fin_cases i <;> rfl
      have hsub : (∫⁻ ξ in S k m, ENNReal.ofReal (g ξ)) =
          ∫⁻ ξ in {ξ : EuclideanSpace ℝ (Fin 2) |
              ξ 0 ∈ Ioo (2 * Real.pi * k) (2 * Real.pi * (k + 1)) ∧
                ξ 1 ∈ Ioo (2 * Real.pi * m) (2 * Real.pi * (m + 1))},
            ENNReal.ofReal (g (euclidTwoToProd.symm (ξ 0, ξ 1))) :=
        setLIntegral_congr_fun (hS_meas k m) fun ξ _ ↦ by rw [hsymm_eq]
      rw [hsub]
      exact setLIntegral_euclidTwo_box (fun x y ↦ g (euclidTwoToProd.symm (x, y))) hG_cont
        (fun _ _ ↦ hg0 _) (a₁ := 2 * Real.pi * (k : ℝ)) (b₁ := 2 * Real.pi * ((k : ℝ) + 1))
        (a₂ := 2 * Real.pi * (m : ℝ)) (b₂ := 2 * Real.pi * ((m : ℝ) + 1))
        (by linarith [Real.two_pi_pos]) (by linarith [Real.two_pi_pos])
    rw [Finset.sum_congr rfl hS_eq] at hlint_sum
    have hnonneg : ∀ p ∈ P, 0 ≤ ∫ x in (2 * Real.pi * p.1)..(2 * Real.pi * (p.1 + 1)),
        ∫ y in (2 * Real.pi * p.2)..(2 * Real.pi * (p.2 + 1)),
          g (euclidTwoToProd.symm (x, y)) := fun p _ ↦
      intervalIntegral.integral_nonneg (by linarith [Real.two_pi_pos]) fun _ _ ↦
        intervalIntegral.integral_nonneg (by linarith [Real.two_pi_pos]) fun _ _ ↦ hg0 _
    rw [← ENNReal.ofReal_sum_of_nonneg hnonneg, ENNReal.ofReal_le_ofReal_iff hIΓ0] at hlint_sum
    have hbi_disj : ((Finset.Ico K₁ (N + 1) : Finset ℕ) : Set ℕ).PairwiseDisjoint
        (fun k ↦ (Finset.Ico k (k + mCount k)).image (k, ·)) := by
      intro k₁ _ k₂ _ hk
      change Disjoint _ _; rw [Finset.disjoint_left]
      intro p hp1 hp2
      rcases Finset.mem_image.1 hp1 with ⟨m₁, _, rfl⟩
      rcases Finset.mem_image.1 hp2 with ⟨m₂, _, h⟩
      exact hk (Prod.ext_iff.1 h).1.symm
    have hP_lb : (δ / 288) * (∑ k ∈ Finset.Ico K₁ (N + 1), (1 : ℝ) / (k : ℝ)) ≤
        (∑ p ∈ P, ∫ x in (2 * Real.pi * p.1)..(2 * Real.pi * (p.1 + 1)),
          ∫ y in (2 * Real.pi * p.2)..(2 * Real.pi * (p.2 + 1)),
            g (euclidTwoToProd.symm (x, y))) * 2 +
        (2 * Real.pi ^ 2 * δ * C_R) * (∑ k ∈ Finset.Ico K₁ (N + 1), (1 : ℝ) / (k : ℝ) ^ 3) := by
      rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_biUnion hbi_disj]
      have himg : ∀ k : ℕ,
          (∑ p ∈ (Finset.Ico k (k + mCount k)).image (k, ·),
            ∫ x in (2 * Real.pi * p.1)..(2 * Real.pi * (p.1 + 1)),
              ∫ y in (2 * Real.pi * p.2)..(2 * Real.pi * (p.2 + 1)),
                g (euclidTwoToProd.symm (x, y))) =
          ∑ m ∈ Finset.Ico k (k + mCount k),
            ∫ x in (2 * Real.pi * k)..(2 * Real.pi * (k + 1)),
              ∫ y in (2 * Real.pi * m)..(2 * Real.pi * (m + 1)),
                g (euclidTwoToProd.symm (x, y)) :=
        fun k ↦ Finset.sum_image (fun a _ b _ h ↦ (Prod.ext_iff.1 h).2)
      rw [Finset.sum_congr rfl fun k _ ↦ himg k, Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun k hk ↦ ?_
      have hk1 : K₁ ≤ k := (Finset.mem_Ico.1 hk).1
      have hk_pos : 0 < (k : ℝ) := hK₁_pos k hk1
      have hinner : ∑ _m ∈ Finset.Ico k (k + mCount k), (1 / (36 * (k : ℝ) ^ 2)) ≤
          ∑ m ∈ Finset.Ico k (k + mCount k),
            (2 * (∫ x in (2 * Real.pi * k)..(2 * Real.pi * (k + 1)),
              ∫ y in (2 * Real.pi * m)..(2 * Real.pi * (m + 1)),
                g (euclidTwoToProd.symm (x, y))) +
              8 * Real.pi ^ 2 * C_R / (k : ℝ) ^ 4) := by
        refine Finset.sum_le_sum fun m hm ↦ ?_
        have hm' := Finset.mem_Ico.1 hm
        have hmk : (m : ℝ) ≤ 2 * k := by
          have hm1 : (m : ℝ) ≤ k + mCount k := by exact_mod_cast hm'.2.le
          have hm2 : (mCount k : ℝ) ≤ k := (hmCount_le k).trans
            (mul_le_of_le_one_left hk_pos.le (by linarith [hδ_le]))
          linarith
        exact box_cell_integral_ge φ₀ F hF_cont hM0 hdecomp (le_trans (le_max_right K₀ 1) hk1)
          hm'.1 hmk
      have hcard : (Finset.Ico k (k + mCount k)).card = mCount k := by
        rw [Nat.card_Ico, Nat.add_sub_cancel_left]
      rw [Finset.sum_const, hcard, nsmul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
        Finset.sum_const, hcard, nsmul_eq_mul] at hinner
      have hleft : (δ / 288) * ((1 : ℝ) / (k : ℝ)) ≤ (mCount k : ℝ) * (1 / (36 * (k : ℝ) ^ 2)) :=
        calc (δ / 288) * ((1 : ℝ) / (k : ℝ)) = ((δ / 8) * (k : ℝ)) * (1 / (36 * (k : ℝ) ^ 2)) := by
              field_simp; ring
          _ ≤ (mCount k : ℝ) * (1 / (36 * (k : ℝ) ^ 2)) := by gcongr; exact hmCount_ge k hk1
      have hright : (mCount k : ℝ) * (8 * Real.pi ^ 2 * C_R / (k : ℝ) ^ 4) ≤
          2 * Real.pi ^ 2 * δ * C_R * ((1 : ℝ) / (k : ℝ) ^ 3) :=
        calc (mCount k : ℝ) * (8 * Real.pi ^ 2 * C_R / (k : ℝ) ^ 4)
            ≤ ((δ / 4) * (k : ℝ)) * (8 * Real.pi ^ 2 * C_R / (k : ℝ) ^ 4) := by
              gcongr; exact hmCount_le k
          _ = 2 * Real.pi ^ 2 * δ * C_R * ((1 : ℝ) / (k : ℝ) ^ 3) := by field_simp; ring
      have hmid_eq : (∑ m ∈ Finset.Ico k (k + mCount k),
            ∫ x in (2 * Real.pi * k)..(2 * Real.pi * (k + 1)),
              ∫ y in (2 * Real.pi * m)..(2 * Real.pi * (m + 1)),
                g (euclidTwoToProd.symm (x, y))) * 2 =
          2 * (∑ m ∈ Finset.Ico k (k + mCount k),
            ∫ x in (2 * Real.pi * k)..(2 * Real.pi * (k + 1)),
              ∫ y in (2 * Real.pi * m)..(2 * Real.pi * (m + 1)),
                g (euclidTwoToProd.symm (x, y))) := mul_comm _ 2
      linarith [hleft, hinner, hright, hmid_eq]
    have hsum3 : Summable (fun k : ℕ ↦ (1 : ℝ) / (k : ℝ) ^ 3) :=
      Real.summable_one_div_nat_pow.2 (by norm_num : 1 < 3)
    have hmul3 : (2 * Real.pi ^ 2 * δ * C_R) *
        (∑ k ∈ Finset.Ico K₁ (N + 1), (1 : ℝ) / (k : ℝ) ^ 3) ≤
        (2 * Real.pi ^ 2 * δ * C_R) * ∑' k : ℕ, (1 : ℝ) / (k : ℝ) ^ 3 :=
      mul_le_mul_of_nonneg_left
        (hsum3.sum_le_tsum (Finset.Ico K₁ (N + 1)) (fun _ _ ↦ by positivity)) (by positivity)
    have hmul_sum : (∑ p ∈ P, ∫ x in (2 * Real.pi * p.1)..(2 * Real.pi * (p.1 + 1)),
        ∫ y in (2 * Real.pi * p.2)..(2 * Real.pi * (p.2 + 1)),
          g (euclidTwoToProd.symm (x, y))) * 2 ≤ 2 * IΓ := by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_left hlint_sum zero_le_two
    have htot : (δ / 288) * ∑ k ∈ Finset.Ico K₁ (N + 1), (1 : ℝ) / (k : ℝ) ≤
        2 * IΓ + 2 * Real.pi ^ 2 * δ * C_R * ∑' k : ℕ, (1 : ℝ) / (k : ℝ) ^ 3 := by
      linarith [hP_lb, hmul_sum, hmul3]
    rwa [← le_div_iff₀' (by positivity), div_eq_mul_inv, inv_div] at htot
  let B : ℝ := (2 * IΓ + 2 * Real.pi ^ 2 * δ * C_R * ∑' k : ℕ, (1 : ℝ) / (k : ℝ) ^ 3) * (288 / δ)
  have hrange : ∀ N : ℕ, ∑ k ∈ Finset.range N, (1 : ℝ) / (k : ℝ) ≤
      B + ∑ k ∈ Finset.range K₁, (1 : ℝ) / (k : ℝ) := by
    intro N
    have hsub_range : Finset.range N ⊆ Finset.range K₁ ∪ Finset.Ico K₁ (N + 1) := fun k hk ↦ by
      rw [Finset.mem_range] at hk; rw [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]; omega
    have hdisj_r : Disjoint (Finset.range K₁) (Finset.Ico K₁ (N + 1)) := by
      rw [Finset.disjoint_left]; intro k hk1 hk2
      rw [Finset.mem_range] at hk1; rw [Finset.mem_Ico] at hk2; omega
    calc ∑ k ∈ Finset.range N, (1 : ℝ) / (k : ℝ)
        ≤ ∑ k ∈ Finset.range K₁ ∪ Finset.Ico K₁ (N + 1), (1 : ℝ) / (k : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub_range (fun _ _ _ ↦ by positivity)
      _ = ∑ k ∈ Finset.range K₁, (1 : ℝ) / (k : ℝ) +
            ∑ k ∈ Finset.Ico K₁ (N + 1), (1 : ℝ) / (k : ℝ) := Finset.sum_union hdisj_r
      _ ≤ B + ∑ k ∈ Finset.range K₁, (1 : ℝ) / (k : ℝ) := by linarith [hsum_bd N]
  exact Real.not_summable_one_div_natCast
    (summable_of_sum_range_le (fun _ ↦ by positivity) hrange)

end Distribution

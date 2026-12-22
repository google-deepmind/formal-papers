module

public import PaperLib.Analysis.InnerProductSpace.ComplexGarding
public import PaperLib.Analysis.PDE.PeriodicGrating.PeriodicGratingSpace
public import PaperLib.Analysis.PDE.PeriodicGrating.QuasiPeriodicTrace

import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Variational Sobolev Theory and Gårding–Fredholm Solvability for Periodic Gratings

Variational formulation, top-boundary trace theory, Green's first identity, and Gårding–Fredholm
solvability for the two-dimensional quasi-periodic Helmholtz boundary value problem on a truncated
periodic grating cell `Ω_h = {(x, y) ∈ ℝ² : 0 < x < Λ, f(x) < y < h}`, building on the Sobolev
space foundations in `PeriodicGratingSpace` and the exterior DtN theory in `QuasiPeriodicTrace`:

1. **Continuous top-boundary trace and single-mode surjectivity**
   (`PeriodicGrating.smoothTopCoeff`, `PeriodicGrating.smoothTopTrace`,
   `PeriodicGrating.gratingTopTrace`, `PeriodicGrating.exists_gratingTopTrace_eq_single`):
   continuous trace into `H^{1/2}` at `y = h` and Fourier single-mode surjectivity.
2. **Sesquilinear grating form, Helmholtz variational identity, Gårding inequality, and Fredholm
   solvability** (`PeriodicGrating.gratingCellHelmholtzForm`,
   `PeriodicGrating.gratingCellFullForm`, `PeriodicGrating.gratingSesqForm`,
   `PeriodicGrating.gratingBoundaryRhs`, `PeriodicGrating.smoothBoundaryMismatch`,
   `PeriodicGrating.gratingCellFullForm_ofContDiffQuasiPeriodicCell`,
   `PeriodicGrating.exists_gratingSesqForm_garding`, `PeriodicGrating.im_gratingSesqForm_self`,
   `PeriodicGrating.isFredholm_rieszOpOfSesq_gratingSesqForm`,
   `PeriodicGrating.existsUnique_gratingSesqForm_of_ker_eq_bot`).

Foundational results proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## References

* Jue Wang, Yujie Wang, Lei Zhang, Enxi Zheng, *Near-field reconstruction of periodic structures
  with superimposed illumination*, arXiv:2404.07763 (2024) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

namespace PeriodicGrating

open Bornology Complex Filter Function MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff ENNReal Gradient InnerProductSpace Interval Topology

private def planarCoordCLM (j : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) j).comp
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).toContinuousLinearMap

private lemma continuous_coord (j : Fin 2) :
    Continuous (fun p : EuclideanSpace ℝ (Fin 2) ↦ p j) :=
  PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) j

private lemma planarRealVecMk_eq_linComb (x y : ℝ) :
    Elasticity.planarRealVecMk x y =
      x • Elasticity.planarBasis 0 + y • Elasticity.planarBasis 1 := by
  ext i; fin_cases i <;> simp [Elasticity.planarBasis_apply]

/-! ### 1. Continuous Top-Boundary Trace and Single-Mode Surjectivity -/

/-- The `n`-th quasi-periodic Fourier coefficient along the horizontal slice `y`:
`c_n(y) = Λ⁻¹ ∫_0^Λ φ(x, y) exp(-i α_n x) dx`. -/
def smoothTopCoeff (Λ α y : ℝ) (φ : EuclideanSpace ℝ (Fin 2) → ℂ) (n : ℤ) : ℂ :=
  (Λ : ℂ)⁻¹ * ∫ x in (0 : ℝ)..Λ,
    φ (Elasticity.planarRealVecMk x y) *
      Complex.exp (-Complex.I * (quasiFreq Λ α n : ℂ) * (x : ℂ))

/-- Unapplied definitional equality for `smoothTopCoeff`. -/
theorem smoothTopCoeff_def (Λ α y : ℝ) (φ : EuclideanSpace ℝ (Fin 2) → ℂ) :
    smoothTopCoeff Λ α y φ = fun n : ℤ ↦
      (Λ : ℂ)⁻¹ * ∫ x in (0 : ℝ)..Λ,
        φ (Elasticity.planarRealVecMk x y) *
          Complex.exp (-Complex.I * (quasiFreq Λ α n : ℂ) * (x : ℂ)) := by rfl

@[simp, grind =]
theorem smoothTopCoeff_apply (Λ α y : ℝ) (φ : EuclideanSpace ℝ (Fin 2) → ℂ) (n : ℤ) :
    smoothTopCoeff Λ α y φ n =
      (Λ : ℂ)⁻¹ * ∫ x in (0 : ℝ)..Λ,
        φ (Elasticity.planarRealVecMk x y) *
          Complex.exp (-Complex.I * (quasiFreq Λ α n : ℂ) * (x : ℂ)) := by rfl

private lemma norm_exp_neg_I_real_mul (a x : ℝ) :
    ‖Complex.exp (-Complex.I * (a : ℂ) * (x : ℂ))‖ = 1 := by
  rw [Complex.norm_exp]
  have hre : (-Complex.I * (a : ℂ) * (x : ℂ)).re = 0 := by simp [Complex.mul_re, Complex.mul_im]
  rw [hre, Real.exp_zero]

private lemma smoothTopCoeff_eq_fourierCoeffOn {Λ : ℝ} (hΛ : 0 < Λ) (α y : ℝ)
    (φ : EuclideanSpace ℝ (Fin 2) → ℂ) (n : ℤ) :
    smoothTopCoeff Λ α y φ n =
      AddCircle.fourierCoeffOn hΛ
        (fun x ↦ φ (Elasticity.planarRealVecMk x y) *
          Complex.exp (-Complex.I * (α : ℂ) * (x : ℂ))) n := by
  rw [AddCircle.fourierCoeffOn_eq_integral, sub_zero, Complex.real_smul, Complex.ofReal_div,
    Complex.ofReal_one, one_div, smoothTopCoeff_apply]
  congr 1
  refine intervalIntegral.integral_congr fun x _ ↦ ?_
  rw [smul_eq_mul, AddCircle.fourier_coe_apply]
  have hexp : Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (-n : ℤ) * (x : ℂ) / (Λ : ℂ)) *
      (φ (Elasticity.planarRealVecMk x y) * Complex.exp (-Complex.I * (α : ℂ) * (x : ℂ))) =
      φ (Elasticity.planarRealVecMk x y) *
        (Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (-n : ℤ) * (x : ℂ) / (Λ : ℂ)) *
          Complex.exp (-Complex.I * (α : ℂ) * (x : ℂ))) := by ring
  rw [hexp, ← Complex.exp_add]
  congr 2
  rw [quasiFreq_apply]; push_cast
  have hΛc : (Λ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hΛ.ne'
  field_simp [hΛc]; ring

private lemma continuous_planarSlice_horiz (y : ℝ) :
    Continuous (fun x : ℝ ↦ Elasticity.planarRealVecMk x y) := by
  have heq : (fun x : ℝ ↦ Elasticity.planarRealVecMk x y) =
      fun x : ℝ ↦ Elasticity.planarRealVecMk 0 y + x • Elasticity.planarBasis 0 := by
    ext x i; fin_cases i <;> simp [Elasticity.planarBasis_apply]
  rw [heq]; fun_prop

private lemma continuous_horiz_of_contDiffOn {U : Set (EuclideanSpace ℝ (Fin 2))} (_hU : IsOpen U)
    {y : ℝ} (hyU : ∀ x : ℝ, Elasticity.planarRealVecMk x y ∈ U) {n : ℕ∞}
    {φ : EuclideanSpace ℝ (Fin 2) → ℂ} (hφ : ContDiffOn ℝ n φ U) :
    Continuous (fun x : ℝ ↦ φ (Elasticity.planarRealVecMk x y)) :=
  hφ.continuousOn.comp_continuous (continuous_planarSlice_horiz y) hyU

private lemma continuous_planarPartial_horiz {U : Set (EuclideanSpace ℝ (Fin 2))} (hU : IsOpen U)
    {y : ℝ} (hyU : ∀ x : ℝ, Elasticity.planarRealVecMk x y ∈ U) (j : Fin 2)
    {φ : EuclideanSpace ℝ (Fin 2) → ℂ} (hφ : ContDiffOn ℝ 1 φ U) :
    Continuous (fun x : ℝ ↦ Elasticity.planarPartial j φ (Elasticity.planarRealVecMk x y)) :=
  continuous_iff_continuousAt.mpr fun x ↦ by
    have hd := (hφ.contDiffAt (hU.mem_nhds (hyU x))).fderiv_right (m := 0) (by norm_num)
    have h1 : ContinuousAt (fun p ↦ Elasticity.planarPartial j φ p)
        (Elasticity.planarRealVecMk x y) :=
      (ContinuousLinearMap.apply ℝ ℂ
        (Elasticity.planarBasis j)).continuous.continuousAt.comp hd.continuousAt
    have h2 : ContinuousAt (fun s : ℝ ↦ Elasticity.planarRealVecMk s y) x :=
      (continuous_planarSlice_horiz y).continuousAt
    exact h1.tendsto.comp h2.tendsto

private lemma memLp_modulated_slice {Λ : ℝ} (_hΛ : 0 < Λ) (α y : ℝ)
    {φ : EuclideanSpace ℝ (Fin 2) → ℂ}
    (hφ : Continuous (fun x : ℝ ↦ φ (Elasticity.planarRealVecMk x y))) :
    MemLp (fun x ↦ φ (Elasticity.planarRealVecMk x y) *
      Complex.exp (-Complex.I * (α : ℂ) * (x : ℂ))) 2 (volume.restrict (Ioc 0 Λ)) := by
  have hc : Continuous (fun x ↦ φ (Elasticity.planarRealVecMk x y) *
      Complex.exp (-Complex.I * (α : ℂ) * (x : ℂ))) := hφ.mul (by fun_prop)
  exact (memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable).mpr
    ((hc.norm.pow 2).continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self)

private lemma hasSum_sq_smoothTopCoeff {Λ : ℝ} (hΛ : 0 < Λ) (α y : ℝ)
    {φ : EuclideanSpace ℝ (Fin 2) → ℂ}
    (hφ : Continuous (fun x : ℝ ↦ φ (Elasticity.planarRealVecMk x y))) :
    HasSum (fun n : ℤ ↦ ‖smoothTopCoeff Λ α y φ n‖ ^ 2)
      (Λ⁻¹ * ∫ x in (0 : ℝ)..Λ, ‖φ (Elasticity.planarRealVecMk x y)‖ ^ 2) := by
  have h := AddCircle.hasSum_sq_fourierCoeffOn hΛ (memLp_modulated_slice hΛ α y hφ)
  simp_rw [← smoothTopCoeff_eq_fourierCoeffOn hΛ α y φ, sub_zero, smul_eq_mul] at h
  simpa only [norm_mul, norm_exp_neg_I_real_mul, mul_one] using h

private lemma smoothTopCoeff_linear_comb (Λ α y : ℝ) (a b : ℂ)
    {φ ψ : EuclideanSpace ℝ (Fin 2) → ℂ}
    (hφ : Continuous (fun x : ℝ ↦ φ (Elasticity.planarRealVecMk x y)))
    (hψ : Continuous (fun x : ℝ ↦ ψ (Elasticity.planarRealVecMk x y))) (n : ℤ) :
    smoothTopCoeff Λ α y (fun p ↦ a * φ p + b * ψ p) n =
      a * smoothTopCoeff Λ α y φ n + b * smoothTopCoeff Λ α y ψ n := by
  let E : ℝ → ℂ := fun x ↦ Complex.exp (-Complex.I * (quasiFreq Λ α n : ℂ) * (x : ℂ))
  have hE : Continuous E := by fun_prop
  have hi1 : IntervalIntegrable (fun x ↦ a * (φ (Elasticity.planarRealVecMk x y) * E x))
      volume 0 Λ := ((hφ.mul hE).const_mul a).intervalIntegrable 0 Λ
  have hi2 : IntervalIntegrable (fun x ↦ b * (ψ (Elasticity.planarRealVecMk x y) * E x))
      volume 0 Λ := ((hψ.mul hE).const_mul b).intervalIntegrable 0 Λ
  simp only [smoothTopCoeff_apply]
  have hcongr : (fun x ↦ (a * φ (Elasticity.planarRealVecMk x y) +
        b * ψ (Elasticity.planarRealVecMk x y)) * E x) =
      fun x ↦ a * (φ (Elasticity.planarRealVecMk x y) * E x) +
        b * (ψ (Elasticity.planarRealVecMk x y) * E x) := by ext x; ring
  rw [hcongr, intervalIntegral.integral_add hi1 hi2, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul]
  ring

private lemma ofReal_norm_sq_eq_mul_star (z : ℂ) : ((‖z‖ ^ 2 : ℝ) : ℂ) = z * star z := by
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]

private def polComb (z w : ℂ) : ℂ :=
  (((‖(1 : ℂ) * z + (1 : ℂ) * w‖ ^ 2 : ℝ) : ℂ) -
    ((‖(1 : ℂ) * z + (-1 : ℂ) * w‖ ^ 2 : ℝ) : ℂ)) +
    Complex.I * (((‖(1 : ℂ) * z + Complex.I * w‖ ^ 2 : ℝ) : ℂ) -
      ((‖(1 : ℂ) * z + (-Complex.I) * w‖ ^ 2 : ℝ) : ℂ))

private lemma polComb_eq (z w : ℂ) : polComb z w = 4 * (z * star w) := by
  dsimp only [polComb]; simp only [ofReal_norm_sq_eq_mul_star]
  apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im] <;> ring

private lemma tsum_smoothTopCoeff_mul_star {Λ : ℝ} (hΛ : 0 < Λ) (α y : ℝ)
    {φ ψ : EuclideanSpace ℝ (Fin 2) → ℂ}
    (hφ : Continuous (fun x : ℝ ↦ φ (Elasticity.planarRealVecMk x y)))
    (hψ : Continuous (fun x : ℝ ↦ ψ (Elasticity.planarRealVecMk x y))) :
    (Λ : ℂ) * (∑' n : ℤ, smoothTopCoeff Λ α y φ n * star (smoothTopCoeff Λ α y ψ n)) =
      ∫ x in (0 : ℝ)..Λ,
        φ (Elasticity.planarRealVecMk x y) * star (ψ (Elasticity.planarRealVecMk x y)) := by
  let φs : ℝ → ℂ := fun x ↦ φ (Elasticity.planarRealVecMk x y)
  let ψs : ℝ → ℂ := fun x ↦ ψ (Elasticity.planarRealVecMk x y)
  have hs (a b : ℂ) : HasSum
      (fun n : ℤ ↦ ((‖a * smoothTopCoeff Λ α y φ n + b * smoothTopCoeff Λ α y ψ n‖ ^ 2 : ℝ) : ℂ))
      ((Λ : ℂ)⁻¹ * ∫ x in (0 : ℝ)..Λ, ((‖a * φs x + b * ψs x‖ ^ 2 : ℝ) : ℂ)) := by
    have h0 := Complex.ofRealCLM.hasSum (hasSum_sq_smoothTopCoeff hΛ α y
      (φ := fun p ↦ a * φ p + b * ψ p) ((continuous_const.mul hφ).add (continuous_const.mul hψ)))
    simpa only [Complex.ofRealCLM_apply, Complex.ofReal_mul, Complex.ofReal_inv,
      ← intervalIntegral.integral_ofReal, smoothTopCoeff_linear_comb Λ α y a b hφ hψ] using h0
  have hint (a b : ℂ) : IntervalIntegrable
      (fun x ↦ ((‖a * φs x + b * ψs x‖ ^ 2 : ℝ) : ℂ)) volume 0 Λ :=
    (Complex.continuous_ofReal.comp
      (((continuous_const.mul hφ).add
        (continuous_const.mul hψ)).norm.pow 2)).intervalIntegrable 0 Λ
  have hcomb : HasSum (fun n : ℤ ↦ polComb (smoothTopCoeff Λ α y φ n) (smoothTopCoeff Λ α y ψ n))
      ((Λ : ℂ)⁻¹ * ∫ x in (0 : ℝ)..Λ, polComb (φs x) (ψs x)) := by
    have h0 := ((hs 1 1).sub (hs 1 (-1))).add (((hs 1 Complex.I).sub (hs 1 (-Complex.I))).mul_left
      Complex.I)
    rw [← mul_sub, ← mul_sub, mul_left_comm Complex.I (Λ : ℂ)⁻¹, ← intervalIntegral.integral_sub
      (hint 1 1) (hint 1 (-1)), ← intervalIntegral.integral_sub (hint 1 Complex.I)
      (hint 1 (-Complex.I)), ← intervalIntegral.integral_const_mul Complex.I, ← mul_add,
      ← intervalIntegral.integral_add ((hint 1 1).sub (hint 1 (-1)))
        (((hint 1 Complex.I).sub (hint 1 (-Complex.I))).const_mul Complex.I)] at h0
    exact h0
  simp_rw [polComb_eq, intervalIntegral.integral_const_mul] at hcomb
  have hdiv := hcomb.mul_left (4 : ℂ)⁻¹
  simp only [inv_mul_cancel_left₀ (by norm_num : (4 : ℂ) ≠ 0)] at hdiv
  have hΛc : (Λ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hΛ.ne'
  rw [hdiv.tsum_eq]; dsimp only [φs, ψs]; field_simp [hΛc]

private lemma hasDerivAt_horiz_slice_complex {U : Set (EuclideanSpace ℝ (Fin 2))} (hU : IsOpen U)
    {x y : ℝ} (hxU : Elasticity.planarRealVecMk x y ∈ U)
    {φ : EuclideanSpace ℝ (Fin 2) → ℂ} (hφ : ContDiffOn ℝ 1 φ U) :
    HasDerivAt (fun s : ℝ ↦ φ (Elasticity.planarRealVecMk s y))
      (Elasticity.planarPartial 0 φ (Elasticity.planarRealVecMk x y)) x := by
  have hcurve : HasDerivAt (fun s : ℝ ↦ Elasticity.planarRealVecMk s y)
      (Elasticity.planarBasis 0) x := by
    simp_rw [planarRealVecMk_eq_linComb]
    simpa using ((hasDerivAt_id x).smul_const (Elasticity.planarBasis 0)).add_const
      (y • Elasticity.planarBasis 1)
  have hd := (hφ.contDiffAt (hU.mem_nhds hxU)).differentiableAt one_ne_zero
  exact hd.hasFDerivAt.comp_hasDerivAt x hcurve

private lemma smoothTopCoeff_planarPartial_zero {Λ : ℝ} (hΛ : 0 < Λ) (α y : ℝ)
    {U : Set (EuclideanSpace ℝ (Fin 2))} (hU : IsOpen U)
    (hyU : ∀ x : ℝ, Elasticity.planarRealVecMk x y ∈ U)
    {φ : EuclideanSpace ℝ (Fin 2) → ℂ} (hφ : ContDiffOn ℝ 1 φ U)
    (hqp : ∀ x : ℝ, φ (Elasticity.planarRealVecMk (x + Λ) y) =
      Complex.exp (Complex.I * ((α * Λ : ℝ) : ℂ)) * φ (Elasticity.planarRealVecMk x y)) (n : ℤ) :
    smoothTopCoeff Λ α y (Elasticity.planarPartial 0 φ) n =
      Complex.I * (quasiFreq Λ α n : ℂ) * smoothTopCoeff Λ α y φ n := by
  let E : ℝ → ℂ := fun x ↦ Complex.exp (-Complex.I * (quasiFreq Λ α n : ℂ) * (x : ℂ))
  have hE_cont : Continuous E := by fun_prop
  have hE_deriv : ∀ x : ℝ, HasDerivAt E (-Complex.I * (quasiFreq Λ α n : ℂ) * E x) x := fun x ↦ by
    simpa [E, mul_comm, mul_left_comm, mul_assoc] using
      ((hasDerivAt_id x).ofReal_comp.const_mul (-Complex.I * (quasiFreq Λ α n : ℂ))).cexp
  let g : ℝ → ℂ := fun x ↦ φ (Elasticity.planarRealVecMk x y) * E x
  let g' : ℝ → ℂ := fun x ↦ Elasticity.planarPartial 0 φ (Elasticity.planarRealVecMk x y) * E x +
    (-Complex.I * (quasiFreq Λ α n : ℂ)) * (φ (Elasticity.planarRealVecMk x y) * E x)
  have hg_deriv : ∀ x ∈ uIcc (0 : ℝ) Λ, HasDerivAt g (g' x) x := fun x _ ↦
    ((hasDerivAt_horiz_slice_complex hU (hyU x) hφ).fun_mul (hE_deriv x)).congr_deriv
      (by dsimp [g']; ring)
  have hi1 : IntervalIntegrable
      (fun x ↦ Elasticity.planarPartial 0 φ (Elasticity.planarRealVecMk x y) * E x) volume 0 Λ :=
    ((continuous_planarPartial_horiz hU hyU 0 hφ).mul hE_cont).intervalIntegrable 0 Λ
  have hi2 : IntervalIntegrable (fun x ↦ φ (Elasticity.planarRealVecMk x y) * E x) volume 0 Λ :=
    ((continuous_horiz_of_contDiffOn hU hyU hφ).mul hE_cont).intervalIntegrable 0 Λ
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hg_deriv
    (hi1.add (hi2.const_mul (-Complex.I * (quasiFreq Λ α n : ℂ))))
  have hper : g Λ = g 0 := by
    have h0 : φ (Elasticity.planarRealVecMk Λ y) =
        Complex.exp (Complex.I * ((α * Λ : ℝ) : ℂ)) * φ (Elasticity.planarRealVecMk 0 y) := by
      simpa using hqp 0
    have hexp : Complex.exp (Complex.I * ((α * Λ : ℝ) : ℂ)) * E Λ = 1 := by
      dsimp only [E]; rw [← Complex.exp_add]
      have hp := congrArg (fun r : ℝ ↦ (r : ℂ)) (quasiFreq_period hΛ.ne' α n)
      push_cast at hp
      have harg : Complex.I * ((α * Λ : ℝ) : ℂ) + -Complex.I * (quasiFreq Λ α n : ℂ) * (Λ : ℂ) =
          ((-n : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
        push_cast; linear_combination -Complex.I * hp
      rw [harg, Complex.exp_int_mul_two_pi_mul_I]
    calc g Λ = φ (Elasticity.planarRealVecMk 0 y) *
          (Complex.exp (Complex.I * ((α * Λ : ℝ) : ℂ)) * E Λ) := by dsimp [g]; rw [h0]; ring
      _ = g 0 := by rw [hexp, mul_one]; simp [g, E]
  rw [hper, sub_self, intervalIntegral.integral_add hi1 (hi2.const_mul _),
    intervalIntegral.integral_const_mul] at hftc
  have hint : ∫ x in (0 : ℝ)..Λ,
      Elasticity.planarPartial 0 φ (Elasticity.planarRealVecMk x y) * E x =
      Complex.I * (quasiFreq Λ α n : ℂ) *
        ∫ x in (0 : ℝ)..Λ, φ (Elasticity.planarRealVecMk x y) * E x := by linear_combination hftc
  rw [smoothTopCoeff_apply, smoothTopCoeff_apply]; dsimp only [E] at hint; rw [hint]; ring

private lemma exists_weight_one_sq_le_quasiFreq_sq {Λ : ℝ} (hΛ : 0 < Λ) (α : ℝ) :
    ∃ M > 0, ∀ n : ℤ, (TauCeti.CircleSobolev.weight 1 n) ^ 2 ≤ M * (1 + quasiFreq Λ α n ^ 2) := by
  let B : ℝ := Λ / (2 * Real.pi); have hB : 0 < B := by positivity
  let A : ℝ := 1 + B * |α|; have hA : 0 < A := by positivity
  refine ⟨2 * A ^ 2 + 2 * B ^ 2, by positivity, fun n ↦ ?_⟩
  have h1 : 2 * Real.pi / Λ * |(n : ℝ)| = |quasiFreq Λ α n - α| := by
    rw [quasiFreq_apply, add_sub_cancel_left, abs_mul,
      abs_of_pos (by positivity : 0 < 2 * Real.pi / Λ)]
  have h2 : |quasiFreq Λ α n - α| ≤ |quasiFreq Λ α n| + |α| := (abs_sub _ _).trans (by simp)
  have h3 : B * (2 * Real.pi / Λ * |(n : ℝ)|) = |(n : ℝ)| := by
    dsimp only [B]; field_simp [hΛ.ne', Real.pi_ne_zero]
  have hw_le : TauCeti.CircleSobolev.weight 1 n ≤ A + B * |quasiFreq Λ α n| := by
    rw [TauCeti.CircleSobolev.weight_def, Real.rpow_one]; dsimp only [A]; nlinarith [hB]
  have hsq := pow_le_pow_left₀ (TauCeti.CircleSobolev.weight_nonneg 1 n) hw_le 2
  nlinarith [sq_abs (quasiFreq Λ α n), sq_nonneg (A - B * |quasiFreq Λ α n|),
    sq_nonneg (quasiFreq Λ α n), sq_nonneg A, sq_nonneg B]

/-- Top-boundary `H^{1/2}` trace along the horizontal line `y` of a `C¹` `α`-quasi-periodic field
defined on an open neighborhood `U` of `ℝ × {y}`. -/
def smoothTopTrace {Λ : ℝ} (hΛ : 0 < Λ) (α y : ℝ)
    {U : Set (EuclideanSpace ℝ (Fin 2))} (hU : IsOpen U)
    (hyU : ∀ x : ℝ, Elasticity.planarRealVecMk x y ∈ U)
    {φ : EuclideanSpace ℝ (Fin 2) → ℂ} (hφ : ContDiffOn ℝ 1 φ U)
    (hqp : ∀ x : ℝ, φ (Elasticity.planarRealVecMk (x + Λ) y) =
      Complex.exp (Complex.I * ((α * Λ : ℝ) : ℂ)) * φ (Elasticity.planarRealVecMk x y)) :
    TauCeti.CircleSobolev (1 / 2) ℂ :=
  ⟨smoothTopCoeff Λ α y φ, by
    rw [TauCeti.CircleSobolev.memℓp_weight_smul_iff]
    obtain ⟨M, -, hM_le⟩ := exists_weight_one_sq_le_quasiFreq_sq hΛ α
    have hs0 :=
      (hasSum_sq_smoothTopCoeff hΛ α y (continuous_horiz_of_contDiffOn hU hyU hφ)).summable
    have hs1 := (hasSum_sq_smoothTopCoeff hΛ α y
      (continuous_planarPartial_horiz hU hyU 0 hφ)).summable
    refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun n ↦ ?_) ((hs0.add hs1).mul_left M)
    have hw_half : (TauCeti.CircleSobolev.weight (1 / 2) n) ^ 2 =
        TauCeti.CircleSobolev.weight 1 n := by
      rw [sq, ← TauCeti.CircleSobolev.weight_add]; norm_num
    have hw1 : TauCeti.CircleSobolev.weight 1 n ≤ (TauCeti.CircleSobolev.weight 1 n) ^ 2 := by
      nlinarith [TauCeti.CircleSobolev.one_le_weight zero_le_one n]
    have hd : quasiFreq Λ α n ^ 2 * ‖smoothTopCoeff Λ α y φ n‖ ^ 2 =
        ‖smoothTopCoeff Λ α y (Elasticity.planarPartial 0 φ) n‖ ^ 2 := by
      rw [smoothTopCoeff_planarPartial_zero hΛ α y hU hyU hφ hqp n, norm_mul, norm_mul, norm_I,
        one_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
    calc (TauCeti.CircleSobolev.weight (1 / 2) n * ‖smoothTopCoeff Λ α y φ n‖) ^ 2
        = TauCeti.CircleSobolev.weight 1 n * ‖smoothTopCoeff Λ α y φ n‖ ^ 2 := by
          rw [mul_pow, hw_half]
      _ ≤ (M * (1 + quasiFreq Λ α n ^ 2)) * ‖smoothTopCoeff Λ α y φ n‖ ^ 2 :=
          mul_le_mul_of_nonneg_right (hw1.trans (hM_le n)) (sq_nonneg _)
      _ = M * (‖smoothTopCoeff Λ α y φ n‖ ^ 2 +
            ‖smoothTopCoeff Λ α y (Elasticity.planarPartial 0 φ) n‖ ^ 2) := by rw [← hd]; ring⟩

@[simp, grind =]
theorem coeff_smoothTopTrace {Λ : ℝ} (hΛ : 0 < Λ) (α y : ℝ)
    {U : Set (EuclideanSpace ℝ (Fin 2))} (hU : IsOpen U)
    (hyU : ∀ x : ℝ, Elasticity.planarRealVecMk x y ∈ U)
    {φ : EuclideanSpace ℝ (Fin 2) → ℂ} (hφ : ContDiffOn ℝ 1 φ U)
    (hqp : ∀ x : ℝ, φ (Elasticity.planarRealVecMk (x + Λ) y) =
      Complex.exp (Complex.I * ((α * Λ : ℝ) : ℂ)) * φ (Elasticity.planarRealVecMk x y)) (n : ℤ) :
    (smoothTopTrace hΛ α y hU hyU hφ hqp).coeff n = smoothTopCoeff Λ α y φ n := by rfl

private lemma continuous_smoothTopCoeff (Λ α : ℝ) {ψ : EuclideanSpace ℝ (Fin 2) → ℂ}
    (hψ : Continuous ψ) (n : ℤ) : Continuous (fun y : ℝ ↦ smoothTopCoeff Λ α y ψ n) := by
  have hp : Continuous (fun z : ℝ × ℝ ↦ ψ (Elasticity.planarRealVecMk z.2 z.1) *
      Complex.exp (-Complex.I * (quasiFreq Λ α n : ℂ) * (z.2 : ℂ))) := by
    have hv : Continuous (fun z : ℝ × ℝ ↦ Elasticity.planarRealVecMk z.2 z.1) := by
      simp_rw [planarRealVecMk_eq_linComb]; fun_prop
    exact (hψ.comp hv).mul (by fun_prop)
  exact continuous_const.mul
    (ContDiff.parametric_intervalIntegral (contDiff_zero.mpr hp)).continuous

private lemma hasDerivAt_smoothTopCoeff (Λ α : ℝ) {φ : EuclideanSpace ℝ (Fin 2) → ℂ}
    (hφ : ContDiff ℝ 1 φ) (n : ℤ) (y₀ : ℝ) :
    HasDerivAt (fun y : ℝ ↦ smoothTopCoeff Λ α y φ n)
      (smoothTopCoeff Λ α y₀ (Elasticity.planarPartial 1 φ) n) y₀ := by
  let E : ℝ → ℂ := fun x ↦ Complex.exp (-Complex.I * (quasiFreq Λ α n : ℂ) * (x : ℂ))
  have hE : Continuous E := by fun_prop
  let F : ℝ → ℝ → ℂ := fun y x ↦ φ (Elasticity.planarRealVecMk x y) * E x
  let F' : ℝ → ℝ → ℂ := fun y x ↦
    Elasticity.planarPartial 1 φ (Elasticity.planarRealVecMk x y) * E x
  have hd1 : Continuous (Elasticity.planarPartial 1 φ) :=
    (ContinuousLinearMap.apply ℝ ℂ (Elasticity.planarBasis 1)).continuous.comp
      (hφ.continuous_fderiv one_ne_zero)
  have hprod : Continuous (fun z : ℝ × ℝ ↦ F' z.1 z.2) := by
    have hv : Continuous (fun z : ℝ × ℝ ↦ Elasticity.planarRealVecMk z.2 z.1) := by
      simp_rw [planarRealVecMk_eq_linComb]; fun_prop
    exact (hd1.comp hv).mul (hE.comp continuous_snd)
  obtain ⟨K, hK⟩ := (isCompact_Icc (a := y₀ - 1) (b := y₀ + 1) |>.prod
    (isCompact_uIcc (a := 0) (b := Λ))).exists_bound_of_continuousOn hprod.continuousOn
  have hdiff : ∀ x y : ℝ, HasDerivAt (fun s ↦ F s x) (F' y x) y := fun x y ↦ by
    have hcurve : HasDerivAt (fun s : ℝ ↦ Elasticity.planarRealVecMk x s)
        (Elasticity.planarBasis 1) y := by
      simp_rw [planarRealVecMk_eq_linComb]
      simpa using ((hasDerivAt_id y).smul_const (Elasticity.planarBasis 1)).const_add
        (x • Elasticity.planarBasis 0)
    exact ((hφ.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt y hcurve).mul_const (E x)
  have hres := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (s := Icc (y₀ - 1) (y₀ + 1)) (bound := fun _ ↦ K) (Icc_mem_nhds (by linarith) (by linarith))
    (Eventually.of_forall fun y ↦
      ((continuous_horiz_of_contDiffOn isOpen_univ (fun _ ↦ mem_univ _)
        hφ.contDiffOn).mul hE).aestronglyMeasurable)
    (((continuous_horiz_of_contDiffOn isOpen_univ (fun _ ↦ mem_univ _)
      hφ.contDiffOn).mul hE).intervalIntegrable 0 Λ)
    (((continuous_planarPartial_horiz isOpen_univ (fun _ ↦ mem_univ _) 1
      hφ.contDiffOn).mul hE).aestronglyMeasurable)
    (Eventually.of_forall fun x hx y hy ↦ hK (y, x) ⟨hy, uIoc_subset_uIcc hx⟩)
    (intervalIntegrable_const (μ := volume)) (Eventually.of_forall fun x _ y _ ↦ hdiff x y)).2
  simpa only [F, F', E, smoothTopCoeff_apply, Pi.mul_apply] using hres.const_mul ((Λ : ℂ)⁻¹)

private lemma exists_smoothTopTrace_norm_le {f : ℝ → ℝ} (hf : Continuous f) {Λ : ℝ} (hΛ : 0 < Λ)
    {h : ℝ} (hfh : ∀ x, f x < h) (α : ℝ) :
    ∃ C_tr ≥ 0, ∀ (φ : EuclideanSpace ℝ (Fin 2) → ℂ) (hφ : ContDiff ℝ 1 φ)
      (hqp : ∀ p : EuclideanSpace ℝ (Fin 2),
        φ (Elasticity.planarRealVecMk (p 0 + Λ) (p 1)) =
          Complex.exp (Complex.I * ((α * Λ : ℝ) : ℂ)) * φ p),
      ‖smoothTopTrace hΛ α h isOpen_univ (fun _ ↦ mem_univ _) hφ.contDiffOn
        (by intro x; simpa using hqp (Elasticity.planarRealVecMk x h))‖ ≤
        C_tr * ‖ofContDiffGratingCell hf Λ h hφ‖ := by
  obtain ⟨x₀, -, hx₀_min⟩ := isCompact_Icc.exists_isMinOn
    (nonempty_Icc.mpr hΛ.le) (continuous_const.sub hf).continuousOn
  set δ₀ : ℝ := (h - f x₀) / 2
  have hδ₀ : 0 < δ₀ := div_pos (sub_pos.mpr (hfh x₀)) zero_lt_two
  have hδ₀_le : h - δ₀ ≤ h := by linarith
  have hf_le : ∀ x ∈ Ioo 0 Λ, f x ≤ h - δ₀ := fun x hx ↦ by
    have hm : h - f x₀ ≤ h - f x := hx₀_min ⟨hx.1.le, hx.2.le⟩
    dsimp only [δ₀]; linarith [hfh x₀]
  obtain ⟨M, hM, hM_le⟩ := exists_weight_one_sq_le_quasiFreq_sq hΛ α
  set K₀ : ℝ := ((1 + δ₀) * M + δ₀) / δ₀; have hK₀ : 0 < K₀ := by positivity
  set C_sq : ℝ := K₀ * Λ⁻¹; have hC_sq : 0 ≤ C_sq := by positivity
  refine ⟨Real.sqrt C_sq, Real.sqrt_nonneg _, fun φ hφ hqp ↦ ?_⟩
  let tr := smoothTopTrace hΛ α h isOpen_univ (fun _ ↦ mem_univ _) hφ.contDiffOn
    (by intro x; simpa using hqp (Elasticity.planarRealVecMk x h))
  have hd0_cont : Continuous (Elasticity.planarPartial 0 φ) :=
    (ContinuousLinearMap.apply ℝ ℂ (Elasticity.planarBasis 0)).continuous.comp
      (hφ.continuous_fderiv one_ne_zero)
  have hd1_cont : Continuous (Elasticity.planarPartial 1 φ) :=
    (ContinuousLinearMap.apply ℝ ℂ (Elasticity.planarBasis 1)).continuous.comp
      (hφ.continuous_fderiv one_ne_zero)
  let term : ℤ → ℝ → ℝ := fun n y ↦ ‖smoothTopCoeff Λ α y φ n‖ ^ 2 +
    ‖smoothTopCoeff Λ α y (Elasticity.planarPartial 0 φ) n‖ ^ 2 +
    ‖smoothTopCoeff Λ α y (Elasticity.planarPartial 1 φ) n‖ ^ 2
  have hterm_cont : ∀ n : ℤ, Continuous (term n) := fun n ↦
    (((continuous_smoothTopCoeff Λ α hφ.continuous n).norm.pow 2).add
      ((continuous_smoothTopCoeff Λ α hd0_cont n).norm.pow 2)).add
      ((continuous_smoothTopCoeff Λ α hd1_cont n).norm.pow 2)
  have hmode : ∀ n : ℤ, TauCeti.CircleSobolev.weight 1 n * ‖smoothTopCoeff Λ α h φ n‖ ^ 2 ≤
      K₀ * ∫ y in Ioc (h - δ₀) h, term n y := fun n ↦ by
    set w := TauCeti.CircleSobolev.weight 1 n
    have hw_one : 1 ≤ w := TauCeti.CircleSobolev.one_le_weight zero_le_one n
    let c : ℝ → ℂ := fun y ↦ smoothTopCoeff Λ α y φ n
    let c' : ℝ → ℂ := fun y ↦ smoothTopCoeff Λ α y (Elasticity.planarPartial 1 φ) n
    let d : ℝ → ℂ := fun y ↦ smoothTopCoeff Λ α y (Elasticity.planarPartial 0 φ) n
    let E : ℝ → ℝ := fun y ↦ (y - (h - δ₀)) * ((c y).re ^ 2 + (c y).im ^ 2)
    let E' : ℝ → ℝ := fun y ↦ ((c y).re ^ 2 + (c y).im ^ 2) +
      (y - (h - δ₀)) * (2 * (c y).re * (c' y).re + 2 * (c y).im * (c' y).im)
    have hE_deriv : ∀ y ∈ uIcc (h - δ₀) h, HasDerivAt E (E' y) y := fun y _ ↦ by
      have hcd := hasDerivAt_smoothTopCoeff Λ α hφ n y
      have hre : HasDerivAt (fun s ↦ (c s).re) (c' y).re y :=
        Complex.reCLM.hasFDerivAt.comp_hasDerivAt y hcd
      have him : HasDerivAt (fun s ↦ (c s).im) (c' y).im y :=
        Complex.imCLM.hasFDerivAt.comp_hasDerivAt y hcd
      have hsq : HasDerivAt (fun s ↦ (c s).re ^ 2 + (c s).im ^ 2)
          (2 * (c y).re * (c' y).re + 2 * (c y).im * (c' y).im) y :=
        ((hre.fun_pow 2).fun_add (him.fun_pow 2)).congr_deriv (by simp)
      exact (((hasDerivAt_id y).sub_const (h - δ₀)).fun_mul hsq).congr_deriv (by dsimp [E']; ring)
    have hE'_cont : Continuous E' := by
      have hc1 := Complex.continuous_re.comp (continuous_smoothTopCoeff Λ α hφ.continuous n)
      have hc2 := Complex.continuous_im.comp (continuous_smoothTopCoeff Λ α hφ.continuous n)
      have hc3 := Complex.continuous_re.comp (continuous_smoothTopCoeff Λ α hd1_cont n)
      have hc4 := Complex.continuous_im.comp (continuous_smoothTopCoeff Λ α hd1_cont n)
      dsimp only [E']; fun_prop
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hE_deriv
      (hE'_cont.intervalIntegrable (h - δ₀) h)
    have hEh : E h - E (h - δ₀) = δ₀ * ‖c h‖ ^ 2 := by
      simp only [E, sub_self, zero_mul, sub_zero, sub_sub_cancel, Complex.sq_norm,
        Complex.normSq_apply]; ring
    rw [hEh] at hftc
    have hpt_le : ∀ y ∈ Icc (h - δ₀) h, w * E' y ≤ δ₀ * K₀ * term n y := fun y hy ↦ by
      have hy0 : 0 ≤ y - (h - δ₀) := sub_nonneg.mpr hy.1
      have hy1 : y - (h - δ₀) ≤ δ₀ := by linarith [hy.2]
      have hcs : w * (2 * (c y).re * (c' y).re + 2 * (c y).im * (c' y).im) ≤
          w ^ 2 * ‖c y‖ ^ 2 + ‖c' y‖ ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply, Complex.sq_norm, Complex.normSq_apply]
        nlinarith [sq_nonneg (w * (c y).re - (c' y).re), sq_nonneg (w * (c y).im - (c' y).im)]
      have hcs2 : (y - (h - δ₀)) * (w * (2 * (c y).re * (c' y).re + 2 * (c y).im * (c' y).im)) ≤
          δ₀ * (w ^ 2 * ‖c y‖ ^ 2 + ‖c' y‖ ^ 2) :=
        (mul_le_mul_of_nonneg_left hcs hy0).trans (mul_le_mul_of_nonneg_right hy1 (by positivity))
      have hnorm_c : (c y).re ^ 2 + (c y).im ^ 2 = ‖c y‖ ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]; ring
      have hd_eq : quasiFreq Λ α n ^ 2 * ‖c y‖ ^ 2 = ‖d y‖ ^ 2 := by
        dsimp only [c, d]
        rw [smoothTopCoeff_planarPartial_zero hΛ α y isOpen_univ (fun _ ↦ mem_univ _)
          hφ.contDiffOn (by intro x; simpa using hqp (Elasticity.planarRealVecMk x y)) n,
          norm_mul, norm_mul, norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow,
          sq_abs]
      have hw_sq : w ≤ w ^ 2 := by nlinarith
      have hw_M : w ^ 2 * ‖c y‖ ^ 2 ≤ M * (‖c y‖ ^ 2 + ‖d y‖ ^ 2) :=
        (mul_le_mul_of_nonneg_right (hM_le n) (sq_nonneg _)).trans_eq (by rw [← hd_eq]; ring)
      have hK_eq : δ₀ * K₀ = (1 + δ₀) * M + δ₀ := mul_div_cancel₀ _ hδ₀.ne'
      calc w * E' y
          = w * ‖c y‖ ^ 2 + (y - (h - δ₀)) *
              (w * (2 * (c y).re * (c' y).re + 2 * (c y).im * (c' y).im)) := by
            dsimp only [E']; rw [hnorm_c]; ring
        _ ≤ w ^ 2 * ‖c y‖ ^ 2 + δ₀ * (w ^ 2 * ‖c y‖ ^ 2 + ‖c' y‖ ^ 2) :=
            add_le_add (mul_le_mul_of_nonneg_right hw_sq (sq_nonneg _)) hcs2
        _ = (1 + δ₀) * (w ^ 2 * ‖c y‖ ^ 2) + δ₀ * ‖c' y‖ ^ 2 := by ring
        _ ≤ (1 + δ₀) * (M * (‖c y‖ ^ 2 + ‖d y‖ ^ 2)) + δ₀ * ‖c' y‖ ^ 2 := by gcongr
        _ ≤ ((1 + δ₀) * M + δ₀) * (‖c y‖ ^ 2 + ‖d y‖ ^ 2 + ‖c' y‖ ^ 2) := by
            linarith [mul_nonneg hδ₀.le (add_nonneg (sq_nonneg ‖c y‖) (sq_nonneg ‖d y‖)),
              mul_nonneg (mul_nonneg (by positivity : 0 ≤ 1 + δ₀) hM.le) (sq_nonneg ‖c' y‖)]
        _ = δ₀ * K₀ * term n y := by rw [← hK_eq]
    have hint_le := intervalIntegral.integral_mono_on (μ := volume) hδ₀_le
      ((hE'_cont.const_mul w).intervalIntegrable _ _)
      (((hterm_cont n).const_mul (δ₀ * K₀)).intervalIntegrable _ _) hpt_le
    rw [intervalIntegral.integral_const_mul, hftc, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_of_le hδ₀_le] at hint_le
    exact le_of_mul_le_mul_left (by linarith : δ₀ * (w * ‖c h‖ ^ 2) ≤ δ₀ * _) hδ₀
  let G : EuclideanSpace ℝ (Fin 2) → ℝ := fun p ↦
    ‖φ p‖ ^ 2 + ‖Elasticity.planarPartial 0 φ p‖ ^ 2 + ‖Elasticity.planarPartial 1 φ p‖ ^ 2
  have hG_cont : Continuous G :=
    ((hφ.continuous.norm.pow 2).add (hd0_cont.norm.pow 2)).add (hd1_cont.norm.pow 2)
  have hsum_le : ∀ S : Finset ℤ,
      ∑ n ∈ S, TauCeti.CircleSobolev.weight 1 n * ‖tr.coeff n‖ ^ 2 ≤
        C_sq * ‖ofContDiffGratingCell hf Λ h hφ‖ ^ 2 := fun S ↦ by
    have hterm_int : ∀ n ∈ S, IntegrableOn (term n) (Ioc (h - δ₀) h) volume := fun n _ ↦
      (hterm_cont n).continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
    have hS1 : ∑ n ∈ S, TauCeti.CircleSobolev.weight 1 n * ‖tr.coeff n‖ ^ 2 ≤
        K₀ * ∫ y in Ioc (h - δ₀) h, ∑ n ∈ S, term n y :=
      (Finset.sum_le_sum fun n _ ↦ hmode n).trans
        (by rw [← Finset.mul_sum, ← MeasureTheory.integral_finsetSum S hterm_int])
    have hbessel : ∀ y : ℝ, ∑ n ∈ S, term n y ≤
        Λ⁻¹ * ∫ x in (0 : ℝ)..Λ, G (Elasticity.planarRealVecMk x y) := fun y ↦ by
      have sl := continuous_planarSlice_horiz y
      have hb0 := sum_le_hasSum S (fun _ _ ↦ sq_nonneg _)
        (hasSum_sq_smoothTopCoeff hΛ α y (hφ.continuous.comp sl))
      have hb1 := sum_le_hasSum S (fun _ _ ↦ sq_nonneg _)
        (hasSum_sq_smoothTopCoeff hΛ α y (hd0_cont.comp sl))
      have hb2 := sum_le_hasSum S (fun _ _ ↦ sq_nonneg _)
        (hasSum_sq_smoothTopCoeff hΛ α y (hd1_cont.comp sl))
      have i0 : IntervalIntegrable (fun x ↦ ‖φ (Elasticity.planarRealVecMk x y)‖ ^ 2)
          volume 0 Λ := ((hφ.continuous.comp sl).norm.pow 2).intervalIntegrable (μ := volume) 0 Λ
      have i1 : IntervalIntegrable (fun x ↦
          ‖Elasticity.planarPartial 0 φ (Elasticity.planarRealVecMk x y)‖ ^ 2) volume 0 Λ :=
        ((hd0_cont.comp sl).norm.pow 2).intervalIntegrable (μ := volume) 0 Λ
      have i2 : IntervalIntegrable (fun x ↦
          ‖Elasticity.planarPartial 1 φ (Elasticity.planarRealVecMk x y)‖ ^ 2) volume 0 Λ :=
        ((hd1_cont.comp sl).norm.pow 2).intervalIntegrable (μ := volume) 0 Λ
      dsimp only [term, G]; rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
      have hle := add_le_add (add_le_add hb0 hb1) hb2
      rwa [← mul_add, ← mul_add, ← intervalIntegral.integral_add i0 i1,
        ← intervalIntegral.integral_add (i0.add i1) i2] at hle
    have hG_xy : Continuous (fun z : ℝ × ℝ ↦ G (Elasticity.planarRealVecMk z.1 z.2)) :=
      hG_cont.comp (by simp_rw [planarRealVecMk_eq_linComb]; fun_prop)
    have hS2 : (∫ y in Ioc (h - δ₀) h, ∑ n ∈ S, term n y) ≤
        Λ⁻¹ * ∫ y in Ioc (h - δ₀) h, ∫ x in (0 : ℝ)..Λ, G (Elasticity.planarRealVecMk x y) := by
      rw [← integral_const_mul]
      exact setIntegral_mono_on (MeasureTheory.integrable_finsetSum S hterm_int)
        (((ContDiff.parametric_intervalIntegral (contDiff_zero.mpr
          (hG_xy.comp continuous_swap))).continuous.const_mul Λ⁻¹).continuousOn.integrableOn_Icc
          |>.mono_set Ioc_subset_Icc_self)
        measurableSet_Ioc fun y _ ↦ hbessel y
    have hswap : (∫ y in Ioc (h - δ₀) h, ∫ x in (0 : ℝ)..Λ, G (Elasticity.planarRealVecMk x y)) =
        ∫ x in Ioo 0 Λ, ∫ y in Ioo (h - δ₀) h, G (Elasticity.planarRealVecMk x y) := by
      rw [integral_Ioc_eq_integral_Ioo]
      simp_rw [intervalIntegral.integral_of_le hΛ.le, integral_Ioc_eq_integral_Ioo]
      symm; refine integral_integral_swap ?_; rw [Measure.prod_restrict]
      exact hG_xy.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc) |>.mono_set
        (Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
    have hstrip_le : (∫ x in Ioo 0 Λ, ∫ y in Ioo (h - δ₀) h, G (Elasticity.planarRealVecMk x y)) ≤
        ∫ p in gratingCell f Λ h, G p := by
      have hint_cell : IntegrableOn G (gratingCell f Λ h) volume :=
        hG_cont.continuousOn.integrableOn_compact
          (isBounded_gratingCell hf Λ h).isCompact_closure |>.mono_set subset_closure
      have hint_it : IntegrableOn (fun x ↦ ∫ y in Ioo (f x) h,
          G (Elasticity.planarRealVecMk x y)) (Ioo 0 Λ) volume :=
        integrableOn_iterated_gratingCell hf Λ h hint_cell
      rw [setIntegral_gratingCell_eq_iterated hf Λ h hint_cell]
      have heq_s : (fun x ↦ ∫ y in Ioo (h - δ₀) h, G (Elasticity.planarRealVecMk x y)) =
          fun x ↦ ∫ y in (h - δ₀)..h, G (Elasticity.planarRealVecMk x y) := by
        ext x; rw [intervalIntegral.integral_of_le hδ₀_le, integral_Ioc_eq_integral_Ioo]
      refine setIntegral_mono_on (by
          rw [heq_s]; exact (ContDiff.parametric_intervalIntegral
            (contDiff_zero.mpr hG_xy)).continuous.continuousOn.integrableOn_Icc.mono_set
            Ioo_subset_Icc_self)
        hint_it measurableSet_Ioo fun x hx ↦
        have hv : Continuous (fun y : ℝ ↦ Elasticity.planarRealVecMk x y) := by
          simp_rw [planarRealVecMk_eq_linComb]; fun_prop
        integral_mono_measure
          (Measure.restrict_mono (Ioo_subset_Ioo_left (hf_le x hx)) le_rfl)
          (Eventually.of_forall fun _ ↦ by dsimp [G]; positivity)
          ((hG_cont.comp hv).continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
    have hG_eq_norm : ∫ p in gratingCell f Λ h, G p = ‖ofContDiffGratingCell hf Λ h hφ‖ ^ 2 := by
      set w := ofContDiffGratingCell hf Λ h hφ
      have hi0 := (Lp.memLp (MagneticSchrodinger.ComplexW12.toLp w)).norm.integrable_sq
      have hi_re := (Lp.memLp (MagneticSchrodinger.ComplexW12.reGrad w)).norm.integrable_sq
      have hi_im := (Lp.memLp (MagneticSchrodinger.ComplexW12.imGrad w)).norm.integrable_sq
      have hi_grad : Integrable (fun p ↦ ‖MagneticSchrodinger.ComplexW12.reGrad w p‖ ^ 2 +
          ‖MagneticSchrodinger.ComplexW12.imGrad w p‖ ^ 2)
          (volume.restrict ↑(gratingCellOpens hf Λ h)) := hi_re.add hi_im
      have h1 : ‖w‖ ^ 2 = ‖MagneticSchrodinger.ComplexW12.toLp w‖ ^ 2 +
          (‖MagneticSchrodinger.ComplexW12.reGrad w‖ ^ 2 +
            ‖MagneticSchrodinger.ComplexW12.imGrad w‖ ^ 2) := by
        rw [MagneticSchrodinger.ComplexW12.norm_sq_eq, MagneticSchrodinger.ComplexW12.norm_toLp_sq,
          TauCeti.W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq w.re,
          TauCeti.W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq w.im,
          MagneticSchrodinger.ComplexW12.reGrad_apply, MagneticSchrodinger.ComplexW12.imGrad_apply]
        ring
      rw [← coe_gratingCellOpens hf Λ h, h1, ← Lp.integral_norm_sq_eq_norm_sq,
        ← Lp.integral_norm_sq_eq_norm_sq, ← Lp.integral_norm_sq_eq_norm_sq,
        ← integral_add hi_re hi_im, ← integral_add hi0 hi_grad]
      refine integral_congr_ae ?_
      filter_upwards [toLp_ofContDiffGratingCell_ae hf Λ h hφ,
        weakPlanarGrad_ofContDiffGratingCell_ae hf Λ h hφ] with p hval hwg
      have hwg_norm : ‖MagneticSchrodinger.ComplexW12.reGrad w p‖ ^ 2 +
          ‖MagneticSchrodinger.ComplexW12.imGrad w p‖ ^ 2 = ‖weakPlanarGrad w p‖ ^ 2 := by
        set gr := MagneticSchrodinger.ComplexW12.reGrad w p
        set gi := MagneticSchrodinger.ComplexW12.imGrad w p
        rw [← Elasticity.planarRealVecMk_eta gr, ← Elasticity.planarRealVecMk_eta gi,
          Elasticity.norm_sq_planarRealVecMk, Elasticity.norm_sq_planarRealVecMk,
          weakPlanarGrad_def, Elasticity.norm_sq_planarVecMk, Complex.sq_norm, Complex.sq_norm,
          Complex.normSq_apply, Complex.normSq_apply]
        simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
          Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im]
        ring
      dsimp only [w] at hval hwg_norm ⊢
      rw [hval, hwg_norm, hwg, Elasticity.planarGrad_def, Elasticity.norm_sq_planarVecMk]
      dsimp only [G]; ring
    have hstep1 : ∑ n ∈ S, TauCeti.CircleSobolev.weight 1 n * ‖tr.coeff n‖ ^ 2 ≤
        C_sq * ∫ x in Ioo 0 Λ, ∫ y in Ioo (h - δ₀) h, G (Elasticity.planarRealVecMk x y) := by
      have h' := hS1.trans (mul_le_mul_of_nonneg_left hS2 hK₀.le)
      rw [hswap] at h'; exact h'.trans_eq (by dsimp [C_sq]; ring)
    exact hstep1.trans (by rw [← hG_eq_norm]; exact mul_le_mul_of_nonneg_left hstrip_le hC_sq)
  have hnorm := TauCeti.CircleSobolev.hasSum_norm_sq tr
  norm_num at hnorm
  have htsum : ‖tr‖ ^ 2 ≤ C_sq * ‖ofContDiffGratingCell hf Λ h hφ‖ ^ 2 := by
    rw [← hnorm.tsum_eq]; exact hnorm.summable.tsum_le_of_sum_le hsum_le
  rw [← Real.sqrt_sq (norm_nonneg tr),
    ← Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))]
  exact Real.sqrt_le_sqrt (by rwa [mul_pow, Real.sq_sqrt hC_sq])

private def smoothCoreTopTrace {f : ℝ → ℝ} {Λ : ℝ} (hΛ : 0 < Λ) (h α : ℝ)
    (φ : EuclideanSpace ℝ (Fin 2) → ℂ) (hφ : IsGratingSmoothCore f Λ α φ) :
    TauCeti.CircleSobolev (1 / 2) ℂ :=
  smoothTopTrace hΛ α h isOpen_univ (fun _ ↦ mem_univ _)
    ((isGratingSmoothCore_iff.mp hφ).1.of_le (by simp)).contDiffOn
    fun x ↦ by simpa using (isGratingSmoothCore_iff.mp hφ).2.1 (Elasticity.planarRealVecMk x h)

private lemma smoothCoreTopTrace_add {f : ℝ → ℝ} {Λ : ℝ} (hΛ : 0 < Λ) (h α : ℝ)
    {φ₁ φ₂ : EuclideanSpace ℝ (Fin 2) → ℂ} (h₁ : IsGratingSmoothCore f Λ α φ₁)
    (h₂ : IsGratingSmoothCore f Λ α φ₂) (h₁₂ : IsGratingSmoothCore f Λ α (φ₁ + φ₂)) :
    smoothCoreTopTrace hΛ h α (φ₁ + φ₂) h₁₂ =
      smoothCoreTopTrace hΛ h α φ₁ h₁ + smoothCoreTopTrace hΛ h α φ₂ h₂ :=
  TauCeti.CircleSobolev.coeff_injective <| funext fun n ↦ by
    simpa [smoothCoreTopTrace] using smoothTopCoeff_linear_comb Λ α h 1 1
      ((isGratingSmoothCore_iff.mp h₁).1.continuous.comp (continuous_planarSlice_horiz h))
      ((isGratingSmoothCore_iff.mp h₂).1.continuous.comp (continuous_planarSlice_horiz h)) n

private lemma smoothCoreTopTrace_smul {f : ℝ → ℝ} {Λ : ℝ} (hΛ : 0 < Λ) (h α : ℝ) (c : ℂ)
    {φ : EuclideanSpace ℝ (Fin 2) → ℂ} (hφ : IsGratingSmoothCore f Λ α φ)
    (hcφ : IsGratingSmoothCore f Λ α (c • φ)) :
    smoothCoreTopTrace hΛ h α (c • φ) hcφ = c • smoothCoreTopTrace hΛ h α φ hφ :=
  TauCeti.CircleSobolev.coeff_injective <| funext fun n ↦ by
    simpa [smoothCoreTopTrace] using smoothTopCoeff_linear_comb Λ α h (ψ := fun _ ↦ 0) c 0
      ((isGratingSmoothCore_iff.mp hφ).1.continuous.comp (continuous_planarSlice_horiz h))
      continuous_const n

/-- Continuous top-boundary trace operator
`QuasiPeriodicGratingH1 hf Λ h α →L[ℂ] CircleSobolev (1 / 2) ℂ` at height `y = h`. -/
def gratingTopTrace {f : ℝ → ℝ} (hf : Continuous f) {Λ : ℝ} (hΛ : 0 < Λ) (h α : ℝ) :
    QuasiPeriodicGratingH1 hf Λ h α →L[ℂ] TauCeti.CircleSobolev (1 / 2) ℂ :=
  QuasiPeriodicGratingH1.extendOfSmoothCore hf Λ h α (smoothCoreTopTrace hΛ h α)
    (smoothCoreTopTrace_add hΛ h α) (smoothCoreTopTrace_smul hΛ h α)

/-- Evaluation of `gratingTopTrace` on a smooth core element `ofSmoothCoreGrating`. -/
theorem gratingTopTrace_ofSmoothCoreGrating {f : ℝ → ℝ} (hf : Continuous f) {Λ : ℝ} (hΛ : 0 < Λ)
    {h : ℝ} (hfh : ∀ x, f x < h) (α : ℝ)
    {φ : EuclideanSpace ℝ (Fin 2) → ℂ} (hφ : IsGratingSmoothCore f Λ α φ) :
    gratingTopTrace hf hΛ h α (ofSmoothCoreGrating hf Λ h α hφ) =
      smoothTopTrace hΛ α h isOpen_univ (fun _ ↦ mem_univ _)
        ((isGratingSmoothCore_iff.mp hφ).1.of_le (by simp)).contDiffOn
        (fun x ↦ by
          simpa using (isGratingSmoothCore_iff.mp hφ).2.1 (Elasticity.planarRealVecMk x h)) := by
  obtain ⟨C_tr, -, hC⟩ := exists_smoothTopTrace_norm_le hf hΛ hfh α
  have hbound : ∃ C : ℝ, ∀ (ψ : EuclideanSpace ℝ (Fin 2) → ℂ)
      (hψ : IsGratingSmoothCore f Λ α ψ),
      ‖smoothCoreTopTrace hΛ h α ψ hψ‖ ≤ C * ‖ofSmoothCoreGrating hf Λ h α hψ‖ := by
    refine ⟨C_tr, fun ψ hψ ↦ ?_⟩
    have hψ_sm : ContDiff ℝ 1 ψ := (isGratingSmoothCore_iff.mp hψ).1.of_le (by simp)
    have hqp := (isGratingSmoothCore_iff.mp hψ).2.1
    have hnorm : ‖ofSmoothCoreGrating hf Λ h α hψ‖ = ‖ofContDiffGratingCell hf Λ h hψ_sm‖ := by
      rw [← coe_ofSmoothCoreGrating hf Λ h α hψ]; rfl
    have heq : smoothCoreTopTrace hΛ h α ψ hψ = smoothTopTrace hΛ α h isOpen_univ
        (fun _ ↦ mem_univ _) hψ_sm.contDiffOn
        (by intro x; simpa using hqp (Elasticity.planarRealVecMk x h)) :=
      TauCeti.CircleSobolev.coeff_injective rfl
    rw [heq, hnorm]; exact hC ψ hψ_sm hqp
  exact (QuasiPeriodicGratingH1.extendOfSmoothCore_ofSmoothCoreGrating hf Λ h α
    (smoothCoreTopTrace hΛ h α) (smoothCoreTopTrace_add hΛ h α) (smoothCoreTopTrace_smul hΛ h α)
    hbound hφ).trans (TauCeti.CircleSobolev.coeff_injective rfl)

@[simp, grind =]
theorem coeff_gratingTopTrace_ofSmoothCoreGrating {f : ℝ → ℝ} (hf : Continuous f) {Λ : ℝ}
    (hΛ : 0 < Λ) {h : ℝ} (hfh : ∀ x, f x < h) (α : ℝ)
    {φ : EuclideanSpace ℝ (Fin 2) → ℂ} (hφ : IsGratingSmoothCore f Λ α φ) (n : ℤ) :
    (gratingTopTrace hf hΛ h α (ofSmoothCoreGrating hf Λ h α hφ)).coeff n =
      smoothTopCoeff Λ α h φ n := by
  rw [gratingTopTrace_ofSmoothCoreGrating hf hΛ hfh α hφ]; rfl

/-- Modewise Fourier evaluation of `gratingTopTrace` on smooth core functions. -/
theorem coeff_gratingTopTrace_of_smoothCore {f : ℝ → ℝ} (hf : Continuous f) {Λ : ℝ} (hΛ : 0 < Λ)
    {h : ℝ} (hfh : ∀ x, f x < h) (α : ℝ)
    {φ : EuclideanSpace ℝ (Fin 2) → ℂ} (hφ : IsGratingSmoothCore f Λ α φ)
    (hu : ofContDiffGratingCell hf Λ h ((isGratingSmoothCore_iff.mp hφ).1.of_le (by simp)) ∈
      quasiPeriodicGratingH1Submodule hf Λ h α) (n : ℤ) :
    (gratingTopTrace hf hΛ h α
      ⟨ofContDiffGratingCell hf Λ h ((isGratingSmoothCore_iff.mp hφ).1.of_le (by simp)),
        hu⟩).coeff n = smoothTopCoeff Λ α h φ n := by
  have heq : (⟨ofContDiffGratingCell hf Λ h ((isGratingSmoothCore_iff.mp hφ).1.of_le (by simp)),
      hu⟩ : QuasiPeriodicGratingH1 hf Λ h α) = ofSmoothCoreGrating hf Λ h α hφ :=
    Subtype.ext (coe_ofSmoothCoreGrating hf Λ h α hφ).symm
  rw [heq, coeff_gratingTopTrace_ofSmoothCoreGrating hf hΛ hfh α hφ n]

/-- **Single-mode surjectivity of `gratingTopTrace`**: for any `Λ`-periodic continuous profile
`f < h` (`Λ > 0`) and every diffraction order `n ∈ ℤ`, there exists `v : QuasiPeriodicGratingH1`
whose top-boundary trace is the `n`-th Fourier basis element `CircleSobolev.single n 1`. -/
theorem exists_gratingTopTrace_eq_single {f : ℝ → ℝ} {Λ h : ℝ} (hΛ : 0 < Λ) (hf : Continuous f)
    (hf_per : f.Periodic Λ) (hfh : ∀ x, f x < h) (α : ℝ) (n : ℤ) :
    ∃ v : QuasiPeriodicGratingH1 hf Λ h α,
      gratingTopTrace hf hΛ h α v = TauCeti.CircleSobolev.single n 1 := by
  obtain ⟨x₀, -, hx₀_min⟩ := isCompact_Icc.exists_isMinOn
    (nonempty_Icc.mpr hΛ.le) (continuous_const.sub hf).continuousOn
  set δ₀ : ℝ := (h - f x₀) / 2
  have hδ₀ : 0 < δ₀ := div_pos (sub_pos.mpr (hfh x₀)) zero_lt_two
  have hf_all : ∀ x : ℝ, f x + δ₀ ≤ h - δ₀ := fun x ↦ by
    let k : ℤ := ⌊x / Λ⌋; let r : ℝ := x - (k : ℝ) * Λ
    have hr0 : 0 ≤ r := by
      have := (le_div_iff₀ hΛ).mp (Int.floor_le (x / Λ)); dsimp [r]; linarith
    have hr1 : r ≤ Λ := by
      have := (div_lt_iff₀ hΛ).mp (Int.lt_floor_add_one (x / Λ)); dsimp [r]; linarith
    have hfr : f x = f r := by have := hf_per.int_mul k r; rwa [sub_add_cancel] at this
    have hm : h - f x₀ ≤ h - f r := hx₀_min ⟨hr0, hr1⟩
    rw [← hfr] at hm; dsimp [δ₀]; linarith [hfh x₀]
  let φ : EuclideanSpace ℝ (Fin 2) → ℂ := fun p ↦
    (Real.smoothTransition ((p 1 - (h - δ₀)) / (δ₀ / 2)) : ℂ) *
      Complex.exp (Complex.I * (quasiFreq Λ α n : ℂ) * (p 0 : ℂ))
  have hφ_core : IsGratingSmoothCore f Λ α φ := by
    refine isGratingSmoothCore_iff.mpr ⟨?_, fun p ↦ ?_, δ₀, hδ₀, fun p hp ↦ ?_⟩
    · refine (Complex.ofRealCLM.contDiff.comp
        ((Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).comp
          ((((planarCoordCLM 1).contDiff.sub contDiff_const).div_const
            (δ₀ / 2)).of_le le_top))).mul
        (((contDiff_const.mul
          (Complex.ofRealCLM.contDiff.comp (planarCoordCLM 0).contDiff)).cexp).of_le le_top)
    · dsimp only [φ]
      simp only [Elasticity.planarRealVecMk_zero_apply, Elasticity.planarRealVecMk_one_apply]
      have hp := congrArg (fun r : ℝ ↦ (r : ℂ)) (quasiFreq_period hΛ.ne' α n)
      push_cast at hp ⊢
      have harg : Complex.I * (quasiFreq Λ α n : ℂ) * ((p 0 : ℂ) + (Λ : ℂ)) =
          (Complex.I * (α * (Λ : ℂ)) + Complex.I * (quasiFreq Λ α n : ℂ) * (p 0 : ℂ)) +
            (n : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by linear_combination Complex.I * hp
      rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one, Complex.exp_add]; ring
    · have hle : (p 1 - (h - δ₀)) / (δ₀ / 2) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (by linarith [hf_all (p 0)]) (by positivity)
      dsimp only [φ]; rw [Real.smoothTransition.zero_of_nonpos hle, Complex.ofReal_zero, zero_mul]
  refine ⟨ofSmoothCoreGrating hf Λ h α hφ_core, TauCeti.CircleSobolev.coeff_injective <|
    funext fun m ↦ ?_⟩
  rw [coeff_gratingTopTrace_ofSmoothCoreGrating hf hΛ hfh α hφ_core m,
    TauCeti.CircleSobolev.coeff_single, smoothTopCoeff_apply]
  have htop : ∀ x : ℝ, φ (Elasticity.planarRealVecMk x h) =
      Complex.exp (Complex.I * (quasiFreq Λ α n : ℂ) * (x : ℂ)) := fun x ↦ by
    have hge : 1 ≤ (h - (h - δ₀)) / (δ₀ / 2) := (one_le_div (by positivity)).mpr (by linarith)
    dsimp only [φ]
    simp only [Elasticity.planarRealVecMk_zero_apply, Elasticity.planarRealVecMk_one_apply]
    rw [Real.smoothTransition.one_of_one_le hge, Complex.ofReal_one, one_mul]
  simp_rw [htop, ← Complex.exp_add]
  by_cases hmn : m = n
  · subst hmn
    have hz : ∀ x : ℝ, Complex.I * (quasiFreq Λ α m : ℂ) * (x : ℂ) +
        -Complex.I * (quasiFreq Λ α m : ℂ) * (x : ℂ) = 0 := fun _ ↦ by ring
    simp_rw [hz, Complex.exp_zero, Pi.single_eq_same, intervalIntegral.integral_const, sub_zero,
      Complex.real_smul, mul_one]
    exact inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hΛ.ne')
  · rw [Pi.single_eq_of_ne hmn]
    let k : ℤ := n - m; have hk : k ≠ 0 := sub_ne_zero.mpr (Ne.symm hmn)
    let freq : ℂ := 2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) / (Λ : ℂ)
    have hΛc : (Λ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hΛ.ne'
    have hfreq : freq ≠ 0 := div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero
      (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero)
      (Int.cast_ne_zero.mpr hk)) hΛc
    have harg : ∀ x : ℝ, Complex.I * (quasiFreq Λ α n : ℂ) * (x : ℂ) +
        -Complex.I * (quasiFreq Λ α m : ℂ) * (x : ℂ) = freq * (x : ℂ) := fun x ↦ by
      dsimp only [freq, k]; rw [quasiFreq_apply, quasiFreq_apply]; push_cast
      field_simp [hΛc]; ring
    simp_rw [harg]
    have hderiv : ∀ x ∈ uIcc (0 : ℝ) Λ,
        HasDerivAt (fun s : ℝ ↦ freq⁻¹ * Complex.exp (freq * (s : ℂ)))
          (Complex.exp (freq * (x : ℂ))) x := fun x _ ↦
      ((((hasDerivAt_id x).ofReal_comp.const_mul freq).cexp).const_mul freq⁻¹).congr_deriv
        (by rw [id_eq, Complex.ofReal_one, mul_one, mul_left_comm, inv_mul_cancel₀ hfreq, mul_one])
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((by fun_prop : Continuous fun x : ℝ ↦
        Complex.exp (freq * (x : ℂ))).intervalIntegrable 0 Λ)]
    have hfreqΛ : freq * (Λ : ℂ) = (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
      dsimp only [freq]; field_simp [hΛc]
    rw [hfreqΛ, Complex.exp_int_mul_two_pi_mul_I, Complex.ofReal_zero, mul_zero,
      Complex.exp_zero, sub_self, mul_zero]

/-! ### 2. Sesquilinear Grating Form, Green Identity, Gårding Inequality, and Solvability -/

/-- Continuous sesquilinear Helmholtz interior form
`a_0(u, v) = ∫_{Ω_h} (⟪∇v, ∇u⟫_ℂ - κ² u conj(v))` on `ComplexW12 volume (gratingCellOpens hf Λ h)`
(linear in `u`, conjugate-linear in `v`; note `⟪weakPlanarGrad v p, weakPlanarGrad u p⟫_ℂ =
∑_j ∂_j u(p) conj(∂_j v(p))`). -/
def gratingCellHelmholtzForm {f : ℝ → ℝ} (hf : Continuous f) (Λ h κ : ℝ) :
    MagneticSchrodinger.ComplexW12 volume (gratingCellOpens hf Λ h) →L[ℂ]
      MagneticSchrodinger.ComplexW12 volume (gratingCellOpens hf Λ h) →L⋆[ℂ] ℂ :=
  (innerSL ℂ).flip -
    (((1 + κ ^ 2 : ℝ) : ℂ) •
      ((innerSL ℂ).flip.bilinearComp MagneticSchrodinger.ComplexW12.toLp
        MagneticSchrodinger.ComplexW12.toLp))

private lemma gratingCellHelmholtzForm_eval {f : ℝ → ℝ} (hf : Continuous f) (Λ h κ : ℝ)
    (u v : MagneticSchrodinger.ComplexW12 volume (gratingCellOpens hf Λ h)) :
    gratingCellHelmholtzForm hf Λ h κ u v =
      ⟪v, u⟫_ℂ - ((1 + κ ^ 2 : ℝ) : ℂ) *
        ⟪MagneticSchrodinger.ComplexW12.toLp v, MagneticSchrodinger.ComplexW12.toLp u⟫_ℂ := by rfl

private lemma norm_sq_sub_toLp_sq {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (w : MagneticSchrodinger.ComplexW12 volume Ω) :
    ‖w‖ ^ 2 - ‖MagneticSchrodinger.ComplexW12.toLp w‖ ^ 2 =
      ‖MagneticSchrodinger.ComplexW12.reGrad w‖ ^ 2 +
        ‖MagneticSchrodinger.ComplexW12.imGrad w‖ ^ 2 := by
  rw [MagneticSchrodinger.ComplexW12.norm_sq_eq, MagneticSchrodinger.ComplexW12.norm_toLp_sq,
    TauCeti.W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq w.re,
    TauCeti.W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq w.im,
    MagneticSchrodinger.ComplexW12.reGrad_apply,
    MagneticSchrodinger.ComplexW12.imGrad_apply]
  ring

private lemma gratingCellHelmholtzForm_self {f : ℝ → ℝ} (hf : Continuous f) (Λ h κ : ℝ)
    (u : MagneticSchrodinger.ComplexW12 volume (gratingCellOpens hf Λ h)) :
    gratingCellHelmholtzForm hf Λ h κ u u =
      ((‖MagneticSchrodinger.ComplexW12.reGrad u‖ ^ 2 +
        ‖MagneticSchrodinger.ComplexW12.imGrad u‖ ^ 2 -
        κ ^ 2 * ‖MagneticSchrodinger.ComplexW12.toLp u‖ ^ 2 : ℝ) : ℂ) := by
  rw [gratingCellHelmholtzForm_eval, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K]
  simp only [RCLike.ofReal_eq_complex_ofReal]
  have h := norm_sq_sub_toLp_sq u
  have hc := congrArg (fun r : ℝ ↦ (r : ℂ)) h
  push_cast at hc ⊢
  linear_combination hc

private lemma re_inner_sub_inner_toLp {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (v u : MagneticSchrodinger.ComplexW12 volume Ω) :
    (⟪v, u⟫_ℂ - ⟪MagneticSchrodinger.ComplexW12.toLp v,
      MagneticSchrodinger.ComplexW12.toLp u⟫_ℂ).re =
      ⟪MagneticSchrodinger.ComplexW12.reGrad v, MagneticSchrodinger.ComplexW12.reGrad u⟫_ℝ +
        ⟪MagneticSchrodinger.ComplexW12.imGrad v, MagneticSchrodinger.ComplexW12.imGrad u⟫_ℝ := by
  let rG := MagneticSchrodinger.ComplexW12.reGrad (μ := volume) (Ω := Ω)
  let iG := MagneticSchrodinger.ComplexW12.imGrad (μ := volume) (Ω := Ω)
  let lp := MagneticSchrodinger.ComplexW12.toLp (μ := volume) (Ω := Ω)
  have h1 := norm_add_sq (𝕜 := ℂ) v u; have h2 := norm_sub_sq (𝕜 := ℂ) v u
  have h3 := norm_add_sq (𝕜 := ℂ) (lp v) (lp u); have h4 := norm_sub_sq (𝕜 := ℂ) (lp v) (lp u)
  have h5 := norm_sq_sub_toLp_sq (v + u); have h6 := norm_sq_sub_toLp_sq (v - u)
  have h5r := norm_add_sq_real (rG v) (rG u); have h5i := norm_add_sq_real (iG v) (iG u)
  have h6r := norm_sub_sq_real (rG v) (rG u); have h6i := norm_sub_sq_real (iG v) (iG u)
  simp only [map_add, map_sub] at h5 h6
  rw [h5r, h5i] at h5; rw [h6r, h6i] at h6
  simp only [RCLike.re_eq_complex_re] at h1 h2 h3 h4
  rw [Complex.sub_re]; linarith

private lemma im_inner_sub_inner_toLp {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (v u : MagneticSchrodinger.ComplexW12 volume Ω) :
    (⟪v, u⟫_ℂ - ⟪MagneticSchrodinger.ComplexW12.toLp v,
      MagneticSchrodinger.ComplexW12.toLp u⟫_ℂ).im =
      ⟪MagneticSchrodinger.ComplexW12.reGrad v, MagneticSchrodinger.ComplexW12.imGrad u⟫_ℝ -
        ⟪MagneticSchrodinger.ComplexW12.imGrad v, MagneticSchrodinger.ComplexW12.reGrad u⟫_ℝ := by
  have him_eq : (⟪v, u⟫_ℂ - ⟪MagneticSchrodinger.ComplexW12.toLp v,
        MagneticSchrodinger.ComplexW12.toLp u⟫_ℂ).im =
        (⟪Complex.I • v, u⟫_ℂ - ⟪MagneticSchrodinger.ComplexW12.toLp (Complex.I • v),
          MagneticSchrodinger.ComplexW12.toLp u⟫_ℂ).re := by
    rw [map_smul, inner_smul_left, inner_smul_left, ← mul_sub]; simp [Complex.mul_re]
  have hIv_re : MagneticSchrodinger.ComplexW12.reGrad (Complex.I • v) =
      -MagneticSchrodinger.ComplexW12.imGrad v := by simp
  have hIv_im : MagneticSchrodinger.ComplexW12.imGrad (Complex.I • v) =
      MagneticSchrodinger.ComplexW12.reGrad v := by simp
  rw [him_eq, re_inner_sub_inner_toLp, hIv_re, hIv_im, inner_neg_left]; ring

private lemma inner_planarVecMk_re_im (vr vi ur ui : EuclideanSpace ℝ (Fin 2)) :
    (⟪Elasticity.planarVecMk ((vr 0 : ℂ) + Complex.I * (vi 0 : ℂ))
        ((vr 1 : ℂ) + Complex.I * (vi 1 : ℂ)),
      Elasticity.planarVecMk ((ur 0 : ℂ) + Complex.I * (ui 0 : ℂ))
        ((ur 1 : ℂ) + Complex.I * (ui 1 : ℂ))⟫_ℂ).re = ⟪vr, ur⟫_ℝ + ⟪vi, ui⟫_ℝ ∧
    (⟪Elasticity.planarVecMk ((vr 0 : ℂ) + Complex.I * (vi 0 : ℂ))
        ((vr 1 : ℂ) + Complex.I * (vi 1 : ℂ)),
      Elasticity.planarVecMk ((ur 0 : ℂ) + Complex.I * (ui 0 : ℂ))
        ((ur 1 : ℂ) + Complex.I * (ui 1 : ℂ))⟫_ℂ).im = ⟪vr, ui⟫_ℝ - ⟪vi, ur⟫_ℝ := by
  have hir (x y : EuclideanSpace ℝ (Fin 2)) : ⟪x, y⟫_ℝ = x 0 * y 0 + x 1 * y 1 := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]; simp only [RCLike.inner_apply, conj_trivial]; ring
  rw [Elasticity.inner_planarVecMk, hir, hir, hir, hir]
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.star_def,
    Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
    Complex.I_im]
  exact ⟨by ring, by ring⟩

private lemma inner_weakPlanarGrad_re_im {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (v u : MagneticSchrodinger.ComplexW12 volume Ω) (p : EuclideanSpace ℝ (Fin 2)) :
    (⟪weakPlanarGrad v p, weakPlanarGrad u p⟫_ℂ).re =
      ⟪MagneticSchrodinger.ComplexW12.reGrad v p, MagneticSchrodinger.ComplexW12.reGrad u p⟫_ℝ +
      ⟪MagneticSchrodinger.ComplexW12.imGrad v p, MagneticSchrodinger.ComplexW12.imGrad u p⟫_ℝ ∧
    (⟪weakPlanarGrad v p, weakPlanarGrad u p⟫_ℂ).im =
      ⟪MagneticSchrodinger.ComplexW12.reGrad v p, MagneticSchrodinger.ComplexW12.imGrad u p⟫_ℝ -
      ⟪MagneticSchrodinger.ComplexW12.imGrad v p, MagneticSchrodinger.ComplexW12.reGrad u p⟫_ℝ := by
  rw [weakPlanarGrad_def, weakPlanarGrad_def]
  exact inner_planarVecMk_re_im
    (MagneticSchrodinger.ComplexW12.reGrad v p) (MagneticSchrodinger.ComplexW12.imGrad v p)
    (MagneticSchrodinger.ComplexW12.reGrad u p) (MagneticSchrodinger.ComplexW12.imGrad u p)

/-- Integral evaluation of `gratingCellHelmholtzForm`. -/
theorem gratingCellHelmholtzForm_apply {f : ℝ → ℝ} (hf : Continuous f) (Λ h κ : ℝ)
    (u v : MagneticSchrodinger.ComplexW12 volume (gratingCellOpens hf Λ h)) :
    gratingCellHelmholtzForm hf Λ h κ u v =
      ∫ p in gratingCell f Λ h,
        (⟪weakPlanarGrad v p, weakPlanarGrad u p⟫_ℂ -
          (κ : ℂ) ^ 2 * MagneticSchrodinger.ComplexW12.toLp u p *
            star (MagneticSchrodinger.ComplexW12.toLp v p)) := by
  have hint_g : Integrable (fun p ↦ ⟪weakPlanarGrad v p, weakPlanarGrad u p⟫_ℂ)
      (volume.restrict ↑(gratingCellOpens hf Λ h)) := by
    have h1 := (L2.integrable_inner (𝕜 := ℝ) (MagneticSchrodinger.ComplexW12.reGrad v)
      (MagneticSchrodinger.ComplexW12.reGrad u)).add
      (L2.integrable_inner (𝕜 := ℝ) (MagneticSchrodinger.ComplexW12.imGrad v)
        (MagneticSchrodinger.ComplexW12.imGrad u))
    have h2 := (L2.integrable_inner (𝕜 := ℝ) (MagneticSchrodinger.ComplexW12.reGrad v)
      (MagneticSchrodinger.ComplexW12.imGrad u)).sub
      (L2.integrable_inner (𝕜 := ℝ) (MagneticSchrodinger.ComplexW12.imGrad v)
        (MagneticSchrodinger.ComplexW12.reGrad u))
    refine ((Complex.ofRealCLM.integrable_comp h1).add
      ((Complex.ofRealCLM.integrable_comp h2).const_mul Complex.I)).congr
      (Eventually.of_forall fun p ↦ ?_)
    exact Complex.ext
      (by simp only [Pi.add_apply, Pi.sub_apply, Complex.ofRealCLM_apply,
        Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re,
        Complex.ofReal_im, (inner_weakPlanarGrad_re_im v u p).1]; ring)
      (by simp only [Pi.add_apply, Pi.sub_apply, Complex.ofRealCLM_apply,
        Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
        Complex.ofReal_im, (inner_weakPlanarGrad_re_im v u p).2]; ring)
  have hgrad_eq : ⟪v, u⟫_ℂ - ⟪MagneticSchrodinger.ComplexW12.toLp v,
      MagneticSchrodinger.ComplexW12.toLp u⟫_ℂ =
      ∫ p in (gratingCellOpens hf Λ h : Set (EuclideanSpace ℝ (Fin 2))),
        ⟪weakPlanarGrad v p, weakPlanarGrad u p⟫_ℂ := by
    apply Complex.ext
    · rw [re_inner_sub_inner_toLp, L2.inner_def, L2.inner_def,
        ← integral_add (L2.integrable_inner (𝕜 := ℝ) _ _) (L2.integrable_inner (𝕜 := ℝ) _ _),
        ← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hint_g]
      exact integral_congr_ae
        (Eventually.of_forall fun p ↦ (inner_weakPlanarGrad_re_im v u p).1.symm)
    · rw [im_inner_sub_inner_toLp, L2.inner_def, L2.inner_def,
        ← integral_sub (L2.integrable_inner (𝕜 := ℝ) _ _) (L2.integrable_inner (𝕜 := ℝ) _ _),
        ← Complex.imCLM_apply, ← Complex.imCLM.integral_comp_comm hint_g]
      exact integral_congr_ae
        (Eventually.of_forall fun p ↦ (inner_weakPlanarGrad_re_im v u p).2.symm)
  have hint_lp : Integrable (fun p ↦ (κ : ℂ) ^ 2 * MagneticSchrodinger.ComplexW12.toLp u p *
      star (MagneticSchrodinger.ComplexW12.toLp v p))
      (volume.restrict ↑(gratingCellOpens hf Λ h)) :=
    ((L2.integrable_inner (𝕜 := ℂ) (MagneticSchrodinger.ComplexW12.toLp v)
      (MagneticSchrodinger.ComplexW12.toLp u)).const_mul ((κ : ℂ) ^ 2)).congr
      (Eventually.of_forall fun p ↦ by dsimp only; rw [RCLike.inner_apply, Complex.star_def]; ring)
  have hlp_eq : ((κ ^ 2 : ℝ) : ℂ) * ⟪MagneticSchrodinger.ComplexW12.toLp v,
      MagneticSchrodinger.ComplexW12.toLp u⟫_ℂ =
      ∫ p in (gratingCellOpens hf Λ h : Set (EuclideanSpace ℝ (Fin 2))),
        (κ : ℂ) ^ 2 * MagneticSchrodinger.ComplexW12.toLp u p *
          star (MagneticSchrodinger.ComplexW12.toLp v p) := by
    rw [L2.inner_def, ← MeasureTheory.integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun p ↦ ?_)
    dsimp only; rw [RCLike.inner_apply, Complex.star_def]; push_cast; ring
  have hexp : gratingCellHelmholtzForm hf Λ h κ u v =
      (⟪v, u⟫_ℂ - ⟪MagneticSchrodinger.ComplexW12.toLp v,
        MagneticSchrodinger.ComplexW12.toLp u⟫_ℂ) -
        ((κ ^ 2 : ℝ) : ℂ) * ⟪MagneticSchrodinger.ComplexW12.toLp v,
          MagneticSchrodinger.ComplexW12.toLp u⟫_ℂ := by
    rw [gratingCellHelmholtzForm_eval]; push_cast; ring
  rw [← coe_gratingCellOpens hf Λ h, hexp, hgrad_eq, hlp_eq, ← integral_sub hint_g hint_lp]

/-- Coupled interior-plus-DtN conjugate-linear functional tested against
`v : QuasiPeriodicGratingH1` for `w : ComplexW12` and top-boundary trace
`γ : CircleSobolev (1 / 2) ℂ`. -/
def gratingCellFullForm {f : ℝ → ℝ} (hf : Continuous f) {Λ : ℝ} (hΛ : 0 < Λ) (h α κ : ℝ)
    (w : MagneticSchrodinger.ComplexW12 volume (gratingCellOpens hf Λ h))
    (γ : TauCeti.CircleSobolev (1 / 2) ℂ) :
    QuasiPeriodicGratingH1 hf Λ h α →L⋆[ℂ] ℂ :=
  (gratingCellHelmholtzForm hf Λ h κ w).comp
      (quasiPeriodicGratingH1Submodule hf Λ h α).subtypeL +
    (gratingDtNForm (α := α) (κ := κ) hΛ γ).comp (gratingTopTrace hf hΛ h α)

@[simp, grind =]
theorem gratingCellFullForm_apply {f : ℝ → ℝ} (hf : Continuous f) {Λ : ℝ} (hΛ : 0 < Λ)
    (h α κ : ℝ) (w : MagneticSchrodinger.ComplexW12 volume (gratingCellOpens hf Λ h))
    (γ : TauCeti.CircleSobolev (1 / 2) ℂ) (v : QuasiPeriodicGratingH1 hf Λ h α) :
    gratingCellFullForm hf hΛ h α κ w γ v =
      (∫ p in gratingCell f Λ h,
        (⟪weakPlanarGrad v.val p, weakPlanarGrad w p⟫_ℂ -
          (κ : ℂ) ^ 2 * MagneticSchrodinger.ComplexW12.toLp w p *
            star (MagneticSchrodinger.ComplexW12.toLp v.val p))) +
        gratingDtNForm (α := α) (κ := κ) hΛ γ (gratingTopTrace hf hΛ h α v) := by
  simp only [gratingCellFullForm, add_apply, ContinuousLinearMap.comp_apply,
    Submodule.subtypeL_apply, gratingCellHelmholtzForm_apply]

/-- Variational sesquilinear form `a : H^1_{qp}(Ω_h) →L[ℂ] H^1_{qp}(Ω_h) →L⋆[ℂ] ℂ` for the
truncated periodic grating Helmholtz problem. -/
def gratingSesqForm {f : ℝ → ℝ} (hf : Continuous f) {Λ : ℝ} (hΛ : 0 < Λ) (h α κ : ℝ) :
    QuasiPeriodicGratingH1 hf Λ h α →L[ℂ] QuasiPeriodicGratingH1 hf Λ h α →L⋆[ℂ] ℂ :=
  (gratingCellHelmholtzForm hf Λ h κ).bilinearComp
      (quasiPeriodicGratingH1Submodule hf Λ h α).subtypeL
      (quasiPeriodicGratingH1Submodule hf Λ h α).subtypeL +
    (gratingDtNForm (α := α) (κ := κ) hΛ).bilinearComp
      (gratingTopTrace hf hΛ h α) (gratingTopTrace hf hΛ h α)

private lemma gratingSesqForm_eval {f : ℝ → ℝ} (hf : Continuous f) {Λ : ℝ} (hΛ : 0 < Λ)
    (h α κ : ℝ) (u v : QuasiPeriodicGratingH1 hf Λ h α) :
    gratingSesqForm hf hΛ h α κ u v =
      gratingCellHelmholtzForm hf Λ h κ u.val v.val + gratingDtNForm (α := α) (κ := κ) hΛ
        (gratingTopTrace hf hΛ h α u) (gratingTopTrace hf hΛ h α v) := by rfl

@[simp, grind =]
theorem gratingSesqForm_apply {f : ℝ → ℝ} (hf : Continuous f) {Λ : ℝ} (hΛ : 0 < Λ) (h α κ : ℝ)
    (u v : QuasiPeriodicGratingH1 hf Λ h α) :
    gratingSesqForm hf hΛ h α κ u v =
      (∫ p in gratingCell f Λ h,
        (⟪weakPlanarGrad v.val p, weakPlanarGrad u.val p⟫_ℂ -
          (κ : ℂ) ^ 2 * gratingValL hf Λ h α u p * star (gratingValL hf Λ h α v p))) +
        gratingDtNForm (α := α) (κ := κ) hΛ (gratingTopTrace hf hΛ h α u)
          (gratingTopTrace hf hΛ h α v) := by
  rw [gratingSesqForm_eval, gratingCellHelmholtzForm_apply]; simp only [gratingValL_apply]

/-- `gratingSesqForm u` agrees with `gratingCellFullForm u.1 (gratingTopTrace u)`. -/
theorem gratingSesqForm_eq_gratingCellFullForm {f : ℝ → ℝ} (hf : Continuous f) {Λ : ℝ}
    (hΛ : 0 < Λ) (h α κ : ℝ) (u v : QuasiPeriodicGratingH1 hf Λ h α) :
    gratingSesqForm hf hΛ h α κ u v =
      gratingCellFullForm hf hΛ h α κ u.val (gratingTopTrace hf hΛ h α u) v := by rfl

/-- Continuous conjugate-linear top-boundary functional `ℓ_ρ : H^1_{qp}(Ω_h) →L⋆[ℂ] ℂ`
associated with boundary data `ρ ∈ H^{-1/2}`, given by `ℓ_ρ(v) = Λ ∑_n ρ_n conj((γ_h v)_n)`. -/
def gratingBoundaryRhs {f : ℝ → ℝ} (hf : Continuous f) {Λ : ℝ} (hΛ : 0 < Λ) (h α : ℝ)
    (ρ : TauCeti.CircleSobolev (-1 / 2) ℂ) :
    QuasiPeriodicGratingH1 hf Λ h α →L⋆[ℂ] ℂ :=
  (Λ : ℂ) •
    (((innerSL ℂ (E := lp (fun _ : ℤ ↦ ℂ) 2)).flip (TauCeti.CircleSobolev.toℓ2 ρ)).comp
      (((TauCeti.CircleSobolev.toℓ2ₗᵢ (s := 1 / 2) (E := ℂ)).toLinearIsometry
        ).toContinuousLinearMap.comp (gratingTopTrace hf hΛ h α)))

private lemma dual_pairing_term (ρ : TauCeti.CircleSobolev (-1 / 2) ℂ)
    (w : TauCeti.CircleSobolev (1 / 2) ℂ) (n : ℤ) :
    ⟪(TauCeti.CircleSobolev.toℓ2 w) n, (TauCeti.CircleSobolev.toℓ2 ρ) n⟫_ℂ =
      ρ.coeff n * star (w.coeff n) := by
  rw [TauCeti.CircleSobolev.toℓ2_apply, TauCeti.CircleSobolev.toℓ2_apply, RCLike.inner_apply,
    Complex.real_smul, Complex.real_smul, map_mul, Complex.conj_ofReal, ← Complex.star_def]
  have hw : (TauCeti.CircleSobolev.weight (1 / 2) n : ℂ) *
      (TauCeti.CircleSobolev.weight (-1 / 2) n : ℂ) = 1 := by
    rw [show (-1 / 2 : ℝ) = -(1 / 2) by ring, ← Complex.ofReal_mul,
      TauCeti.CircleSobolev.weight_mul_weight_neg, Complex.ofReal_one]
  linear_combination (ρ.coeff n * star (w.coeff n)) * hw

private lemma summable_dual_pairing (ρ : TauCeti.CircleSobolev (-1 / 2) ℂ)
    (w : TauCeti.CircleSobolev (1 / 2) ℂ) :
    Summable (fun n : ℤ ↦ ρ.coeff n * star (w.coeff n)) :=
  (lp.summable_inner (𝕜 := ℂ) (TauCeti.CircleSobolev.toℓ2 w)
    (TauCeti.CircleSobolev.toℓ2 ρ)).congr (dual_pairing_term ρ w)

@[simp, grind =]
theorem gratingBoundaryRhs_apply {f : ℝ → ℝ} (hf : Continuous f) {Λ : ℝ} (hΛ : 0 < Λ) (h α : ℝ)
    (ρ : TauCeti.CircleSobolev (-1 / 2) ℂ) (v : QuasiPeriodicGratingH1 hf Λ h α) :
    gratingBoundaryRhs hf hΛ h α ρ v =
      (Λ : ℂ) * ∑' n : ℤ, ρ.coeff n * star ((gratingTopTrace hf hΛ h α v).coeff n) := by
  simp only [gratingBoundaryRhs, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply, innerSL_apply_apply, LinearIsometry.coe_toContinuousLinearMap,
    LinearIsometryEquiv.coe_toLinearIsometry, TauCeti.CircleSobolev.coe_toℓ2ₗᵢ, smul_eq_mul,
    lp.inner_eq_tsum]
  exact congrArg ((Λ : ℂ) * ·)
    (tsum_congr (dual_pairing_term ρ (gratingTopTrace hf hΛ h α v)))

/-- **Injectivity of `gratingBoundaryRhs`**: `ℓ_ρ = 0` on `QuasiPeriodicGratingH1` iff `ρ = 0`. -/
theorem gratingBoundaryRhs_eq_zero_iff {f : ℝ → ℝ} {Λ h : ℝ} (hΛ : 0 < Λ) (hf : Continuous f)
    (hf_per : f.Periodic Λ) (hfh : ∀ x, f x < h) (α : ℝ)
    (ρ : TauCeti.CircleSobolev (-1 / 2) ℂ) :
    (∀ v : QuasiPeriodicGratingH1 hf Λ h α, gratingBoundaryRhs hf hΛ h α ρ v = 0) ↔ ρ = 0 := by
  refine ⟨fun h0 ↦ TauCeti.CircleSobolev.coeff_injective <| funext fun n ↦ ?_, fun hρ v ↦ by
    subst hρ; simp [gratingBoundaryRhs]⟩
  obtain ⟨v, hv⟩ := exists_gratingTopTrace_eq_single hΛ hf hf_per hfh α n
  have hv0 := h0 v
  rw [gratingBoundaryRhs_apply, hv,
    mul_eq_zero_iff_left (Complex.ofReal_ne_zero.mpr hΛ.ne')] at hv0
  rw [tsum_eq_single n (fun m hm ↦ by simp [TauCeti.CircleSobolev.coeff_single, hm])] at hv0
  simpa [TauCeti.CircleSobolev.coeff_single] using hv0

/-- Top-boundary DtN mismatch `(∂_y u|_{y=h} - T(u|_{y=h})) ∈ H^{-1/2}` of a `C¹`
`α`-quasi-periodic field `u` defined on an open neighborhood `U` of `ℝ × {h}`. -/
def smoothBoundaryMismatch {Λ : ℝ} (hΛ : 0 < Λ) (α κ h : ℝ)
    {U : Set (EuclideanSpace ℝ (Fin 2))} (hU : IsOpen U)
    (hyU : ∀ x : ℝ, Elasticity.planarRealVecMk x h ∈ U)
    {u : EuclideanSpace ℝ (Fin 2) → ℂ} (hu : ContDiffOn ℝ 1 u U)
    (hu_qp : ∀ x : ℝ, u (Elasticity.planarRealVecMk (x + Λ) h) =
      Complex.exp (Complex.I * ((α * Λ : ℝ) : ℂ)) * u (Elasticity.planarRealVecMk x h)) :
    TauCeti.CircleSobolev (-1 / 2) ℂ :=
  ⟨fun n ↦ smoothTopCoeff Λ α h (Elasticity.planarPartial 1 u) n -
      Complex.I * rayleighBeta Λ α κ n * smoothTopCoeff Λ α h u n, by
    have hm1 : Memℓp (fun n : ℤ ↦ TauCeti.CircleSobolev.weight (-1 / 2) n •
        smoothTopCoeff Λ α h (Elasticity.planarPartial 1 u) n) 2 := by
      rw [TauCeti.CircleSobolev.memℓp_weight_smul_iff]
      refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun n ↦ ?_)
        (hasSum_sq_smoothTopCoeff hΛ α h (continuous_planarPartial_horiz hU hyU 1 hu)).summable
      have hw : TauCeti.CircleSobolev.weight (-1 / 2) n ≤ 1 := by
        simpa [TauCeti.CircleSobolev.weight_zero_left] using
          TauCeti.CircleSobolev.weight_le_weight (by norm_num : (-1 / 2 : ℝ) ≤ 0) n
      calc (TauCeti.CircleSobolev.weight (-1 / 2) n *
            ‖smoothTopCoeff Λ α h (Elasticity.planarPartial 1 u) n‖) ^ 2
          ≤ (1 * ‖smoothTopCoeff Λ α h (Elasticity.planarPartial 1 u) n‖) ^ 2 := by
            gcongr; exact mul_nonneg (TauCeti.CircleSobolev.weight_nonneg _ _) (norm_nonneg _)
        _ = ‖smoothTopCoeff Λ α h (Elasticity.planarPartial 1 u) n‖ ^ 2 := by ring
    have hm2 : Memℓp (fun n : ℤ ↦ TauCeti.CircleSobolev.weight (-1 / 2) n •
        (Complex.I * rayleighBeta Λ α κ n * smoothTopCoeff Λ α h u n)) 2 := by
      have hdtn := (gratingDtN (Λ := Λ) (α := α) (κ := κ) (s := 1 / 2) hΛ
        (smoothTopTrace hΛ α h hU hyU hu hu_qp)).memℓp_weight_smul_coeff
      simpa only [show (1 / 2 - 1 : ℝ) = -1 / 2 by ring, coeff_gratingDtN, coeff_smoothTopTrace]
        using hdtn
    have hsub : Memℓp (fun n : ℤ ↦ TauCeti.CircleSobolev.weight (-1 / 2) n •
        smoothTopCoeff Λ α h (Elasticity.planarPartial 1 u) n -
        TauCeti.CircleSobolev.weight (-1 / 2) n •
          (Complex.I * rayleighBeta Λ α κ n * smoothTopCoeff Λ α h u n)) 2 := hm1.sub hm2
    simpa only [smul_sub] using hsub⟩

@[simp, grind =]
theorem coeff_smoothBoundaryMismatch {Λ : ℝ} (hΛ : 0 < Λ) (α κ h : ℝ)
    {U : Set (EuclideanSpace ℝ (Fin 2))} (hU : IsOpen U)
    (hyU : ∀ x : ℝ, Elasticity.planarRealVecMk x h ∈ U)
    {u : EuclideanSpace ℝ (Fin 2) → ℂ} (hu : ContDiffOn ℝ 1 u U)
    (hu_qp : ∀ x : ℝ, u (Elasticity.planarRealVecMk (x + Λ) h) =
      Complex.exp (Complex.I * ((α * Λ : ℝ) : ℂ)) * u (Elasticity.planarRealVecMk x h)) (n : ℤ) :
    (smoothBoundaryMismatch hΛ α κ h hU hyU hu hu_qp).coeff n =
      smoothTopCoeff Λ α h (Elasticity.planarPartial 1 u) n -
        Complex.I * rayleighBeta Λ α κ n * smoothTopCoeff Λ α h u n := by rfl

/-- **Smooth Helmholtz variational Green identity on `gratingCell`**: for any `C²`
`α`-quasi-periodic solution `u` of `Δ u + κ² u = 0` on an open neighborhood `U` of `{p | p 1 ≤ h}`
(not required to vanish on `{y = f(x)}`), its interior-plus-DtN form tested against any
`v : QuasiPeriodicGratingH1` equals `gratingBoundaryRhs` of `smoothBoundaryMismatch`. -/
theorem gratingCellFullForm_ofContDiffQuasiPeriodicCell {f : ℝ → ℝ} (hf : Continuous f)
    {Λ : ℝ} (hΛ : 0 < Λ) {h : ℝ} (hfh : ∀ x, f x < h) (α κ : ℝ)
    {U : Set (EuclideanSpace ℝ (Fin 2))} (hU : IsOpen U)
    (hhU : ∀ p : EuclideanSpace ℝ (Fin 2), p 1 ≤ h → p ∈ U)
    {u : EuclideanSpace ℝ (Fin 2) → ℂ} (hu : ContDiffOn ℝ 2 u U)
    (hu_qp : ∀ p : EuclideanSpace ℝ (Fin 2), p 1 ≤ h →
      u (Elasticity.planarRealVecMk (p 0 + Λ) (p 1)) =
        Complex.exp (Complex.I * ((α * Λ : ℝ) : ℂ)) * u p)
    (hhelm : ∀ p ∈ gratingCell f Λ h,
      Elasticity.planarScalarLaplacian u p + (κ : ℂ) ^ 2 * u p = 0)
    (v : QuasiPeriodicGratingH1 hf Λ h α) :
    gratingCellFullForm hf hΛ h α κ
      (ofContDiffQuasiPeriodicCell hf Λ h α hU hhU (hu.of_le one_le_two))
      (smoothTopTrace hΛ α h hU (fun x ↦ hhU _ (by simp)) (hu.of_le one_le_two)
        (by intro x; simpa using hu_qp (Elasticity.planarRealVecMk x h) (by simp))) v =
      gratingBoundaryRhs hf hΛ h α
        (smoothBoundaryMismatch hΛ α κ h hU (fun x ↦ hhU _ (by simp)) (hu.of_le one_le_two)
          (by intro x; simpa using hu_qp (Elasticity.planarRealVecMk x h) (by simp))) v := by
  let hu1 := hu.of_le one_le_two
  let hyU : ∀ x : ℝ, Elasticity.planarRealVecMk x h ∈ U := fun x ↦ hhU _ (by simp)
  let hqp_h : ∀ x : ℝ, u (Elasticity.planarRealVecMk (x + Λ) h) =
      Complex.exp (Complex.I * ((α * Λ : ℝ) : ℂ)) * u (Elasticity.planarRealVecMk x h) :=
    by intro x; simpa using hu_qp (Elasticity.planarRealVecMk x h) (by simp)
  refine (QuasiPeriodicGratingH1.forall_of_smoothCore hf Λ h α
    (isClosed_eq (gratingCellFullForm hf hΛ h α κ
      (ofContDiffQuasiPeriodicCell hf Λ h α hU hhU hu1)
      (smoothTopTrace hΛ α h hU hyU hu1 hqp_h)).continuous
      (gratingBoundaryRhs hf hΛ h α
        (smoothBoundaryMismatch hΛ α κ h hU hyU hu1 hqp_h)).continuous) fun φ hφ_core ↦ ?_) v
  obtain ⟨hφ_sm, hφ_qp, δ, hδ, hφ_zero⟩ := isGratingSmoothCore_iff.mp hφ_core
  have hφ1 : ContDiff ℝ 1 φ := hφ_sm.of_le (by simp)
  let F₀ : EuclideanSpace ℝ (Fin 2) → ℂ := fun p ↦ Elasticity.planarPartial 0 u p * star (φ p)
  let F₁ : EuclideanSpace ℝ (Fin 2) → ℂ := fun p ↦ Elasticity.planarPartial 1 u p * star (φ p)
  have hdu_c1 (j : Fin 2) : ContDiffOn ℝ 1 (Elasticity.planarPartial j u) U := fun p hp ↦
    ((ContinuousLinearMap.apply ℝ ℂ (Elasticity.planarBasis j)).contDiff.contDiffAt.comp p
      ((hu.contDiffAt (hU.mem_nhds hp)).fderiv_right (m := 1) (by norm_num))).contDiffWithinAt
  have hstar_φ : ContDiff ℝ 1 (fun p ↦ star (φ p)) := Complex.conjCLE.contDiff.comp hφ1
  have hF₀_c1 : ContDiffOn ℝ 1 F₀ U := (hdu_c1 0).mul hstar_φ.contDiffOn
  have hF₁_c1 : ContDiffOn ℝ 1 F₁ U := (hdu_c1 1).mul hstar_φ.contDiffOn
  have hdiv_cont (j : Fin 2) {F : EuclideanSpace ℝ (Fin 2) → ℂ} (hF : ContDiffOn ℝ 1 F U) :
      ContinuousOn (Elasticity.planarPartial j F) U := fun p hp ↦
    (((ContinuousLinearMap.apply ℝ ℂ (Elasticity.planarBasis j)).continuous.continuousAt).comp
      ((hF.contDiffAt (hU.mem_nhds hp)).fderiv_right (m := 0)
        (by norm_num)).continuousAt).continuousWithinAt
  have hcell_int : gratingCellHelmholtzForm hf Λ h κ
      (ofContDiffQuasiPeriodicCell hf Λ h α hU hhU hu1)
      (ofSmoothCoreGrating hf Λ h α hφ_core).val =
      ∫ p in gratingCell f Λ h,
        (Elasticity.planarPartial 0 F₀ p + Elasticity.planarPartial 1 F₁ p) := by
    rw [coe_ofSmoothCoreGrating, gratingCellHelmholtzForm_apply, ← coe_gratingCellOpens hf Λ h]
    refine integral_congr_ae ?_
    filter_upwards [toLp_ofContDiffQuasiPeriodicCell_ae hf Λ h α hU hhU hu1,
      weakPlanarGrad_ofContDiffQuasiPeriodicCell_ae hf Λ h α hU hhU hu1,
      toLp_ofContDiffGratingCell_ae hf Λ h hφ1,
      weakPlanarGrad_ofContDiffGratingCell_ae hf Λ h hφ1,
      ae_restrict_mem (gratingCellOpens hf Λ h).isOpen.measurableSet] with
        p hu_v hu_g hφ_v hφ_g hp
    rw [hu_v, hu_g, hφ_v, hφ_g]
    have hp_cell : p ∈ gratingCell f Λ h := (mem_gratingCellOpens_iff hf Λ h).mp hp
    have hpU : p ∈ U := hhU p (mem_gratingCell_iff.mp hp_cell).2.2.2.le
    have hu_c2 : ContDiffAt ℝ 2 u p := hu.contDiffAt (hU.mem_nhds hpU)
    have hd0 := Elasticity.planarPartial_mul 0 (hu_c2.differentiableAt_planarPartial 0)
      (hstar_φ.differentiable one_ne_zero p)
    have hd1 := Elasticity.planarPartial_mul 1 (hu_c2.differentiableAt_planarPartial 1)
      (hstar_φ.differentiable one_ne_zero p)
    dsimp only [F₀, F₁]
    rw [hd0, hd1, Elasticity.planarPartial_star, Elasticity.planarPartial_star,
      Elasticity.planarGrad_def, Elasticity.planarGrad_def, Elasticity.inner_planarVecMk]
    have hh := hhelm p hp_cell; rw [Elasticity.planarScalarLaplacian_def] at hh
    linear_combination -hh * star (φ p)
  have hint_cell (j : Fin 2) {F : EuclideanSpace ℝ (Fin 2) → ℂ} (hF : ContDiffOn ℝ 1 F U) :
      IntegrableOn (Elasticity.planarPartial j F) (gratingCell f Λ h) volume :=
    ((hdiv_cont j hF).mono (closure_gratingCell_subset Λ h hhU)).integrableOn_compact
      (isBounded_gratingCell hf Λ h).isCompact_closure |>.mono_set subset_closure
  have hint0 := hint_cell 0 hF₀_c1
  have hint1 := hint_cell 1 hF₁_c1
  have hint1_eq : ∫ p in gratingCell f Λ h, Elasticity.planarPartial 1 F₁ p =
      ∫ x in (0 : ℝ)..Λ, Elasticity.planarPartial 1 u (Elasticity.planarRealVecMk x h) *
        star (φ (Elasticity.planarRealVecMk x h)) := by
    rw [setIntegral_gratingCell_eq_iterated hf Λ h hint1, intervalIntegral.integral_of_le hΛ.le,
      integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ ?_
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (hfh x).le]
    have haff : Continuous (fun s : ℝ ↦ Elasticity.planarRealVecMk x s) := by
      simp_rw [planarRealVecMk_eq_linComb]; fun_prop
    have hsub_x : MapsTo (fun s : ℝ ↦ Elasticity.planarRealVecMk x s) (Icc (f x) h) U :=
      fun s hs ↦ hhU _ hs.2
    have hderiv : ∀ y ∈ uIcc (f x) h, HasDerivAt (fun s ↦ F₁ (Elasticity.planarRealVecMk x s))
        (Elasticity.planarPartial 1 F₁ (Elasticity.planarRealVecMk x y)) y := fun y hy ↦ by
      rw [uIcc_of_le (hfh x).le] at hy
      have hcurve : HasDerivAt (fun s : ℝ ↦ Elasticity.planarRealVecMk x s)
          (Elasticity.planarBasis 1) y := by
        simp_rw [planarRealVecMk_eq_linComb]
        simpa using ((hasDerivAt_id y).smul_const (Elasticity.planarBasis 1)).const_add
          (x • Elasticity.planarBasis 0)
      exact ((hF₁_c1.contDiffAt (hU.mem_nhds (hsub_x hy))).differentiableAt
        one_ne_zero).hasFDerivAt.comp_hasDerivAt y hcurve
    have hint_y : IntervalIntegrable
        (fun y ↦ Elasticity.planarPartial 1 F₁ (Elasticity.planarRealVecMk x y)) volume (f x) h :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le (hfh x).le).mpr
        (((hdiv_cont 1 hF₁_c1).comp haff.continuousOn hsub_x).integrableOn_Icc)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_y]
    have hbot : φ (Elasticity.planarRealVecMk x (f x)) = 0 := hφ_zero _ (by simp [hδ.le])
    simp [F₁, hbot]
  have hint0_zero : ∫ p in gratingCell f Λ h, Elasticity.planarPartial 0 F₀ p = 0 := by
    obtain ⟨Mf, hMf⟩ :=
      (isCompact_Icc (a := 0) (b := Λ)).exists_bound_of_continuousOn hf.continuousOn
    set M_bot : ℝ := -(max Mf 0 + 1)
    have hM_lt : ∀ x ∈ Ioo 0 Λ, M_bot < f x := fun x hx ↦ by
      have hb : |f x| ≤ Mf := by simpa [Real.norm_eq_abs] using hMf x ⟨hx.1.le, hx.2.le⟩
      dsimp [M_bot]; linarith [neg_le_of_abs_le hb, le_max_left Mf 0]
    have hW_open : IsOpen {q : EuclideanSpace ℝ (Fin 2) | q 1 < f (q 0) + δ} :=
      isOpen_lt (continuous_coord 1) ((hf.comp (continuous_coord 0)).add continuous_const)
    have hF₀_zero_W : ∀ q : EuclideanSpace ℝ (Fin 2), q 1 < f (q 0) + δ →
        Elasticity.planarPartial 0 F₀ q = 0 := fun q hq ↦ by
      have hev : F₀ =ᶠ[𝓝 q] 0 := Filter.eventually_of_mem (hW_open.mem_nhds hq) fun r hr ↦ by
        simp [F₀, hφ_zero r (le_of_lt hr)]
      rw [Elasticity.planarPartial_congr_nhds 0 hev, Elasticity.planarPartial_zero]
    rw [setIntegral_gratingCell_eq_iterated hf Λ h hint0]
    have hext : ∀ x ∈ Ioo 0 Λ,
        (∫ y in Ioo (f x) h, Elasticity.planarPartial 0 F₀ (Elasticity.planarRealVecMk x y)) =
          ∫ y in Ioo M_bot h, Elasticity.planarPartial 0 F₀ (Elasticity.planarRealVecMk x y) :=
      fun x hx ↦ by
        have hind : ∫ y in Ioo M_bot h, Elasticity.planarPartial 0 F₀
              (Elasticity.planarRealVecMk x y) = ∫ y in Ioo M_bot h, (Ioo (f x) h).indicator
              (fun t ↦ Elasticity.planarPartial 0 F₀ (Elasticity.planarRealVecMk x t)) y :=
          setIntegral_congr_fun measurableSet_Ioo fun y hy ↦ by
            by_cases hmem : y ∈ Ioo (f x) h
            · rw [indicator_of_mem hmem]
            · rw [indicator_of_notMem hmem,
                hF₀_zero_W _ (by have := le_of_not_gt fun g ↦ hmem ⟨g, hy.2⟩; simp; linarith)]
        rw [hind, setIntegral_indicator measurableSet_Ioo,
          inter_eq_self_of_subset_right (Ioo_subset_Ioo_left (hM_lt x hx).le)]
    rw [setIntegral_congr_fun measurableSet_Ioo hext]
    have hrect_cont : ContinuousOn
        (fun z : ℝ × ℝ ↦ Elasticity.planarPartial 0 F₀ (Elasticity.planarRealVecMk z.1 z.2))
        (Icc 0 Λ ×ˢ Icc M_bot h) :=
      (hdiv_cont 0 hF₀_c1).comp
        (by simp_rw [planarRealVecMk_eq_linComb]; fun_prop : Continuous _).continuousOn
        (fun z hz ↦ hhU _ hz.2.2)
    have hswap : (∫ x in Ioo 0 Λ, ∫ y in Ioo M_bot h,
        Elasticity.planarPartial 0 F₀ (Elasticity.planarRealVecMk x y)) =
        ∫ y in Ioo M_bot h, ∫ x in Ioo 0 Λ,
          Elasticity.planarPartial 0 F₀ (Elasticity.planarRealVecMk x y) := by
      refine integral_integral_swap ?_; rw [Measure.prod_restrict]
      exact (hrect_cont.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
        (Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
    rw [hswap]; refine setIntegral_eq_zero_of_forall_eq_zero fun y hy ↦ ?_
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hΛ.le]
    have hyU' : ∀ s : ℝ, Elasticity.planarRealVecMk s y ∈ U := fun s ↦ hhU _ hy.2.le
    have hderiv : ∀ x ∈ uIcc 0 Λ, HasDerivAt (fun s ↦ F₀ (Elasticity.planarRealVecMk s y))
        (Elasticity.planarPartial 0 F₀ (Elasticity.planarRealVecMk x y)) x :=
      fun x _ ↦ hasDerivAt_horiz_slice_complex hU (hyU' x) hF₀_c1
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((continuous_planarPartial_horiz hU hyU' 0 hF₀_c1).intervalIntegrable 0 Λ)]
    have hdu0_qp : Elasticity.planarPartial 0 u (Elasticity.planarRealVecMk Λ y) =
        Complex.exp (Complex.I * ((α * Λ : ℝ) : ℂ)) *
          Elasticity.planarPartial 0 u (Elasticity.planarRealVecMk 0 y) := by
      have hd_lhs : HasDerivAt (fun s : ℝ ↦ u (Elasticity.planarRealVecMk (s + Λ) y))
          (Elasticity.planarPartial 0 u (Elasticity.planarRealVecMk Λ y)) 0 := by
        have hadd : HasDerivAt (fun s : ℝ ↦ s + Λ) 1 0 :=
          ((hasDerivAt_id (0 : ℝ)).add_const Λ).congr_deriv (by simp)
        have h1 := (hasDerivAt_horiz_slice_complex hU
          (hyU' (0 + Λ)) hu1).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hadd
        simpa only [Function.comp_def, zero_add, ContinuousLinearMap.toSpanSingleton_apply,
          one_smul] using h1
      have hd_rhs : HasDerivAt (fun s : ℝ ↦
          Complex.exp (Complex.I * ((α * Λ : ℝ) : ℂ)) * u (Elasticity.planarRealVecMk s y))
          (Complex.exp (Complex.I * ((α * Λ : ℝ) : ℂ)) *
            Elasticity.planarPartial 0 u (Elasticity.planarRealVecMk 0 y)) 0 :=
        (hasDerivAt_horiz_slice_complex hU (hyU' 0) hu1).const_mul _
      have heq_fn : (fun s : ℝ ↦ u (Elasticity.planarRealVecMk (s + Λ) y)) =
          fun s : ℝ ↦ Complex.exp (Complex.I * ((α * Λ : ℝ) : ℂ)) *
            u (Elasticity.planarRealVecMk s y) :=
        funext fun s ↦ by simpa using hu_qp (Elasticity.planarRealVecMk s y) hy.2.le
      rw [heq_fn] at hd_lhs; exact hd_lhs.unique hd_rhs
    have hφ_qp0 : φ (Elasticity.planarRealVecMk Λ y) =
        Complex.exp (Complex.I * ((α * Λ : ℝ) : ℂ)) * φ (Elasticity.planarRealVecMk 0 y) := by
      simpa using hφ_qp (Elasticity.planarRealVecMk 0 y)
    have hunit : Complex.exp (Complex.I * ((α * Λ : ℝ) : ℂ)) *
        star (Complex.exp (Complex.I * ((α * Λ : ℝ) : ℂ))) = 1 := by
      rw [← ofReal_norm_sq_eq_mul_star, Complex.norm_exp]; simp
    dsimp only [F₀]; rw [hdu0_qp, hφ_qp0, star_mul']
    linear_combination (Elasticity.planarPartial 0 u (Elasticity.planarRealVecMk 0 y) *
      star (φ (Elasticity.planarRealVecMk 0 y))) * hunit
  simp only [gratingCellFullForm, add_apply, ContinuousLinearMap.comp_apply,
    Submodule.subtypeL_apply]
  rw [gratingBoundaryRhs_apply, hcell_int, integral_add hint0 hint1, hint0_zero, zero_add, hint1_eq,
    ← tsum_smoothTopCoeff_mul_star hΛ α h (continuous_planarPartial_horiz hU hyU 1 hu1)
      (hφ1.continuous.comp (continuous_planarSlice_horiz h)),
    gratingDtNForm_apply]
  simp_rw [coeff_gratingTopTrace_ofSmoothCoreGrating hf hΛ hfh α hφ_core, coeff_smoothTopTrace,
    coeff_smoothBoundaryMismatch]
  let ρ := smoothBoundaryMismatch hΛ α κ h hU hyU hu1 hqp_h
  let φ_tr := gratingTopTrace hf hΛ h α (ofSmoothCoreGrating hf Λ h α hφ_core)
  let u_tr := smoothTopTrace hΛ α h hU hyU hu1 hqp_h
  have hs_rhs : Summable (fun n : ℤ ↦
      (smoothTopCoeff Λ α h (Elasticity.planarPartial 1 u) n -
        Complex.I * rayleighBeta Λ α κ n * smoothTopCoeff Λ α h u n) *
        star (smoothTopCoeff Λ α h φ n)) := by
    simpa [ρ, φ_tr, coeff_gratingTopTrace_ofSmoothCoreGrating hf hΛ hfh α hφ_core] using
      summable_dual_pairing ρ φ_tr
  have hs_dtn : Summable (fun n : ℤ ↦ (-Complex.I * rayleighBeta Λ α κ n) *
      smoothTopCoeff Λ α h u n * star (smoothTopCoeff Λ α h φ n)) := by
    obtain ⟨C, -, hC⟩ := norm_rayleighBeta_le_weight (Λ := Λ) (α := α) (κ := κ) hΛ
    have hpq : (2 : ℝ≥0∞).toReal.HolderConjugate (2 : ℝ≥0∞).toReal := by
      rw [ENNReal.toReal_ofNat]; exact ⟨by norm_num, by positivity, by positivity⟩
    have hhold := (lp.tsum_mul_le_mul_norm hpq
      (TauCeti.CircleSobolev.toℓ2 u_tr) (TauCeti.CircleSobolev.toℓ2 φ_tr)).1.mul_left C
    refine (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hhold).of_norm
    rw [TauCeti.CircleSobolev.toℓ2_apply, TauCeti.CircleSobolev.toℓ2_apply, norm_smul, norm_smul,
      TauCeti.CircleSobolev.norm_weight, norm_mul, norm_mul, norm_mul, norm_neg, norm_I, one_mul,
      norm_star, show smoothTopCoeff Λ α h u n = u_tr.coeff n from rfl,
      show smoothTopCoeff Λ α h φ n = φ_tr.coeff n from
        (coeff_gratingTopTrace_ofSmoothCoreGrating hf hΛ hfh α hφ_core n).symm]
    have hw : TauCeti.CircleSobolev.weight 1 n =
        TauCeti.CircleSobolev.weight (1 / 2) n * TauCeti.CircleSobolev.weight (1 / 2) n := by
      rw [← TauCeti.CircleSobolev.weight_add]; norm_num
    calc ‖rayleighBeta Λ α κ n‖ * ‖u_tr.coeff n‖ * ‖φ_tr.coeff n‖
        ≤ (C * TauCeti.CircleSobolev.weight 1 n) * ‖u_tr.coeff n‖ * ‖φ_tr.coeff n‖ := by
          gcongr; exact hC n
      _ = C * ((TauCeti.CircleSobolev.weight (1 / 2) n * ‖u_tr.coeff n‖) *
            (TauCeti.CircleSobolev.weight (1 / 2) n * ‖φ_tr.coeff n‖)) := by rw [hw]; ring
  have hs_neu : Summable (fun n : ℤ ↦ smoothTopCoeff Λ α h (Elasticity.planarPartial 1 u) n *
      star (smoothTopCoeff Λ α h φ n)) := (hs_rhs.sub hs_dtn).congr fun n ↦ by ring
  rw [← mul_add, ← hs_neu.tsum_add hs_dtn]; congr 1; refine tsum_congr fun n ↦ ?_; ring

/-- **Gårding inequality for `gratingSesqForm`**: on `QuasiPeriodicGratingH1`, the real part of
`gratingSesqForm` plus `κ² ‖gratingValL w‖²` controls the full Sobolev norm squared. -/
theorem exists_gratingSesqForm_garding {f : ℝ → ℝ} {Λ h : ℝ} (hΛ : 0 < Λ)
    (hf : ContDiff ℝ 2 f) (hfh : ∀ x, f x < h) (α κ : ℝ) :
    ∃ C₀ > 0, ∃ β : ℝ, ∀ w : QuasiPeriodicGratingH1 hf.continuous Λ h α,
      C₀ * ‖w‖ ^ 2 ≤
        (gratingSesqForm hf.continuous hΛ h α κ w w).re +
          β * ‖gratingValL hf.continuous Λ h α w‖ ^ 2 := by
  obtain ⟨c_P, hc_P, hpoinc⟩ := exists_quasiPeriodicGratingH1_poincare hΛ hf hfh α
  refine ⟨c_P, hc_P, κ ^ 2, fun w ↦ ?_⟩
  have hre : (gratingSesqForm hf.continuous hΛ h α κ w w).re =
      (‖MagneticSchrodinger.ComplexW12.reGrad w.val‖ ^ 2 +
        ‖MagneticSchrodinger.ComplexW12.imGrad w.val‖ ^ 2 -
        κ ^ 2 * ‖MagneticSchrodinger.ComplexW12.toLp w.val‖ ^ 2) +
      (gratingDtNForm (α := α) (κ := κ) hΛ (gratingTopTrace hf.continuous hΛ h α w)
        (gratingTopTrace hf.continuous hΛ h α w)).re := by
    rw [gratingSesqForm_eval, Complex.add_re, gratingCellHelmholtzForm_self, Complex.ofReal_re]
  rw [hre, gratingValL_apply]
  have hw_poinc := hpoinc w; rw [Submodule.norm_coe] at hw_poinc
  linarith [hw_poinc, re_gratingDtNForm_self_nonneg (α := α) (κ := κ) hΛ
    (gratingTopTrace hf.continuous hΛ h α w)]

/-- **Radiative imaginary-part identity for `gratingSesqForm`**: the interior Helmholtz form is
real on the diagonal, so `Im a(u, u) = -Λ ∑_{n ∈ ℤ} Re(β_n) ‖(γ_h u)_n‖²`. -/
theorem im_gratingSesqForm_self {f : ℝ → ℝ} (hf : Continuous f) {Λ : ℝ} (hΛ : 0 < Λ)
    (h α κ : ℝ) (u : QuasiPeriodicGratingH1 hf Λ h α) :
    (gratingSesqForm hf hΛ h α κ u u).im =
      -Λ * ∑' n : ℤ, (rayleighBeta Λ α κ n).re * ‖(gratingTopTrace hf hΛ h α u).coeff n‖ ^ 2 := by
  rw [gratingSesqForm_eval, Complex.add_im, gratingCellHelmholtzForm_self, Complex.ofReal_im,
    zero_add, im_gratingDtNForm_self_eq]

/-- **Vanishing of propagating Rayleigh coefficients**: if `gratingSesqForm u u = 0`, then every
propagating top-boundary Fourier mode (`|α_n| < κ`) of `u` vanishes. -/
theorem propagating_coeff_eq_zero_of_gratingSesqForm_self_eq_zero {f : ℝ → ℝ} (hf : Continuous f)
    {Λ : ℝ} (hΛ : 0 < Λ) {h α κ : ℝ} {u : QuasiPeriodicGratingH1 hf Λ h α}
    (hu : gratingSesqForm hf hΛ h α κ u u = 0) {n : ℤ} (hn : |quasiFreq Λ α n| < κ) :
    (gratingTopTrace hf hΛ h α u).coeff n = 0 := by
  let tr := gratingTopTrace hf hΛ h α u
  obtain ⟨C, -, hC⟩ := norm_rayleighBeta_le_weight (Λ := Λ) (α := α) (κ := κ) hΛ
  have htr_sum := (TauCeti.CircleSobolev.hasSum_norm_sq tr).summable
  norm_num at htr_sum
  have hsum : Summable (fun m : ℤ ↦ (rayleighBeta Λ α κ m).re * ‖tr.coeff m‖ ^ 2) :=
    Summable.of_nonneg_of_le (fun m ↦ mul_nonneg (re_rayleighBeta_nonneg Λ α κ m) (sq_nonneg _))
      (fun m ↦ by
        have hm := mul_le_mul_of_nonneg_right ((Complex.re_le_norm _).trans (hC m))
          (sq_nonneg ‖tr.coeff m‖)
        linarith)
      (htr_sum.mul_left C)
  have him := im_gratingSesqForm_self hf hΛ h α κ u
  rw [hu, Complex.zero_im] at him
  have htsum0 : (∑' m : ℤ, (rayleighBeta Λ α κ m).re * ‖tr.coeff m‖ ^ 2) = 0 :=
    (mul_eq_zero.mp him.symm).resolve_left (neg_ne_zero.mpr hΛ.ne')
  have hle : (rayleighBeta Λ α κ n).re * ‖tr.coeff n‖ ^ 2 ≤ 0 :=
    htsum0 ▸ hsum.le_tsum n fun m _ ↦ mul_nonneg (re_rayleighBeta_nonneg Λ α κ m) (sq_nonneg _)
  have hκ : 0 < κ := (abs_nonneg _).trans_lt hn
  have hre_pos : 0 < (rayleighBeta Λ α κ n).re := by
    rw [re_rayleighBeta_of_abs_le (hn.le.trans (le_abs_self κ))]
    exact Real.sqrt_pos.mpr (sub_pos.mpr (sq_lt_sq.mpr (by rwa [abs_of_pos hκ])))
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp
    (le_antisymm (nonpos_of_mul_nonpos_right hle hre_pos) (sq_nonneg _)))

/-- The Riesz representation operator of `gratingSesqForm` is Fredholm. -/
theorem isFredholm_rieszOpOfSesq_gratingSesqForm {f : ℝ → ℝ} {Λ h : ℝ} (hΛ : 0 < Λ)
    (hf : ContDiff ℝ 2 f) (hfh : ∀ x, f x < h) (α κ : ℝ) :
    (ContinuousLinearMap.rieszOpOfSesq (gratingSesqForm hf.continuous hΛ h α κ)).IsFredholm := by
  obtain ⟨C₀, hC₀, β, hg⟩ := exists_gratingSesqForm_garding hΛ hf hfh α κ
  exact InnerProductSpace.isFredholm_rieszOpOfSesq_of_garding
    (isCompactOperator_gratingValL hΛ hf hfh α) hC₀ hg

/-- The Riesz representation operator of `gratingSesqForm` has Fredholm index zero. -/
theorem index_rieszOpOfSesq_gratingSesqForm_eq_zero {f : ℝ → ℝ} {Λ h : ℝ} (hΛ : 0 < Λ)
    (hf : ContDiff ℝ 2 f) (hfh : ∀ x, f x < h) (α κ : ℝ) :
    (ContinuousLinearMap.rieszOpOfSesq (gratingSesqForm hf.continuous hΛ h α κ)).index = 0 := by
  obtain ⟨C₀, hC₀, β, hg⟩ := exists_gratingSesqForm_garding hΛ hf hfh α κ
  exact InnerProductSpace.index_rieszOpOfSesq_eq_zero_of_garding
    (isCompactOperator_gratingValL hΛ hf hfh α) hC₀ hg

/-- **Fredholm well-posedness of `gratingSesqForm` under uniqueness**: if the homogeneous problem
`∀ v, gratingSesqForm u v = 0` admits only `u = 0`, then every continuous conjugate-linear
functional `φ : QuasiPeriodicGratingH1 →L⋆[ℂ] ℂ` (in particular `gratingBoundaryRhs ρ`) admits a
unique variational solution `u`. -/
theorem existsUnique_gratingSesqForm_of_ker_eq_bot {f : ℝ → ℝ} {Λ h : ℝ} (hΛ : 0 < Λ)
    (hf : ContDiff ℝ 2 f) (hfh : ∀ x, f x < h) (α κ : ℝ)
    (hker : ∀ u : QuasiPeriodicGratingH1 hf.continuous Λ h α,
      (∀ v : QuasiPeriodicGratingH1 hf.continuous Λ h α,
        gratingSesqForm hf.continuous hΛ h α κ u v = 0) → u = 0)
    (φ : QuasiPeriodicGratingH1 hf.continuous Λ h α →L⋆[ℂ] ℂ) :
    ∃! u : QuasiPeriodicGratingH1 hf.continuous Λ h α,
      ∀ v : QuasiPeriodicGratingH1 hf.continuous Λ h α,
        gratingSesqForm hf.continuous hΛ h α κ u v = φ v := by
  obtain ⟨C₀, hC₀, β, hg⟩ := exists_gratingSesqForm_garding hΛ hf hfh α κ
  exact InnerProductSpace.existsUnique_forall_apply_eq_of_garding_conjLinear
    (isCompactOperator_gratingValL hΛ hf hfh α) hC₀ hg hker φ

end PeriodicGrating

end

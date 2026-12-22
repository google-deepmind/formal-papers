module

public import PaperLib.Analysis.SeveralComplexVariablesDbar.BivariatePolynomial
public import PaperLib.Analysis.SeveralComplexVariablesDbar.NoellStratify
public import TauCeti.Analysis.Complex.LeviForm.Basic
public import TauCeti.Analysis.Complex.LeviForm.Laplacian
public import TauCeti.Analysis.Complex.LeviForm.MaximumPrinciple
public import TauCeti.Analysis.Complex.LeviForm.MeanValue
public import TauCeti.Analysis.Complex.LeviForm.RealTrace

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.Complex.QuadraticLeviForm
import TauCeti.Analysis.InnerProductSpace.Euclidean.Complex
import TauCeti.Analysis.MvPolynomial.Jacobian

/-!
# Calculus and Levi-Form Helpers for Noell's Homogeneous Bumping Theorem

Provides smooth Euclidean norm calculus, exact two-sided Levi-form bounds for even powers
`‖·‖ ^ (2 * N)`, homogeneity scaling of derivatives and Levi forms, `C^2` extension across the
origin for `d`-homogeneous (`d ≥ 3`) functions smooth on `{0}ᶜ`, and sphere-projection gradient
identities connecting radial extensions to `coneGradMatrix`.

## Main declarations

* `Complex.hasFDerivAt_norm_sq_complex`: real Fréchet derivative of `‖·‖ ^ 2`.
* `Complex.hasFDerivAt_norm_even_pow_complex`: real Fréchet derivative of `‖·‖ ^ (2 * N)`.
* `Complex.re_leviForm_scalar_comp_apply`, `Complex.re_leviForm_mul_apply`: real part of the Levi
  form for scalar compositions and products.
* `Complex.re_leviForm_norm_even_pow_bounds`: exact two-sided Levi bounds for `‖·‖ ^ (2 * N)`.
* `Complex.contDiff_two_of_hom`, `Complex.bounds_of_contDiff_two_hom`: `C^2` regularity and global
  value/gradient bounds for real-homogeneous functions.
* `Complex.fderiv_sphereEval_eq_coneGradMatrix`: sphere-projected polynomial derivative equals
  `coneGradMatrix`.
-/

open Set Metric Filter Topology Matrix
open scoped BigOperators ContDiff NNReal ENNReal ComplexConjugate

namespace Complex

public section

/-- Real Fréchet derivative of `z ↦ ‖z‖ ^ 2` on any complex inner-product space. -/
theorem hasFDerivAt_norm_sq_complex {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (x : E) :
    HasFDerivAt (fun z : E ↦ ‖z‖ ^ 2)
      ((2 : ℝ) • Complex.reCLM.comp ((innerSL ℂ x).restrictScalars ℝ)) x := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  have heq : (fun h : E ↦ ‖x + h‖ ^ 2 - ‖x‖ ^ 2 -
      ((2 : ℝ) • Complex.reCLM.comp ((innerSL ℂ x).restrictScalars ℝ)) h) =
      fun h : E ↦ ‖h‖ ^ 2 := by
    ext h
    rw [@norm_add_sq ℂ E _ _ _ x h]
    simp only [smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_restrictScalars', Complex.reCLM_apply, innerSL_apply_apply,
      smul_eq_mul, RCLike.re_to_complex]
    ring
  rw [heq, Asymptotics.isLittleO_iff]
  intro c hc
  filter_upwards [closedBall_mem_nhds (0 : E) hc] with h hh
  rw [mem_closedBall_zero_iff] at hh
  rw [Real.norm_of_nonneg (sq_nonneg ‖h‖), sq]
  exact mul_le_mul_of_nonneg_right hh (norm_nonneg h)

/-- Real Fréchet derivative of `z ↦ ‖z‖ ^ (2 * N)` (`1 ≤ N`) on a complex inner-product space. -/
theorem hasFDerivAt_norm_even_pow_complex {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] {N : ℕ} (hN : 1 ≤ N) (x : E) :
    HasFDerivAt (fun z : E ↦ ‖z‖ ^ (2 * N))
      (((2 * (N : ℝ) * ‖x‖ ^ (2 * N - 2)) : ℝ) •
        Complex.reCLM.comp ((innerSL ℂ x).restrictScalars ℝ)) x := by
  have hcomp : (fun z : E ↦ ‖z‖ ^ (2 * N)) = (fun t : ℝ ↦ t ^ N) ∘ (fun z : E ↦ ‖z‖ ^ 2) := by
    ext z; simp only [Function.comp_apply, ← pow_mul]
  rw [hcomp]
  have hd : HasDerivAt (fun t : ℝ ↦ t ^ N) ((N : ℝ) * (‖x‖ ^ 2) ^ (N - 1)) (‖x‖ ^ 2) :=
    hasDerivAt_pow N (‖x‖ ^ 2)
  have h1 := hd.comp_hasFDerivAt x (hasFDerivAt_norm_sq_complex x)
  convert h1 using 1
  ext v
  simp only [smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_restrictScalars', Complex.reCLM_apply, innerSL_apply_apply,
    smul_eq_mul]
  rw [← pow_mul, show 2 * (N - 1) = 2 * N - 2 by omega]
  ring

/-- Real part of the Levi form of a scalar composition `φ ∘ f`. -/
theorem re_leviForm_scalar_comp_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {φ : ℝ → ℝ} {f : E → ℝ} {x : E} (hφ : ContDiffAt ℝ 2 φ (f x)) (hf : ContDiffAt ℝ 2 f x)
    (v : E) :
    (TauCeti.leviForm (φ ∘ f) x v v).re =
      deriv φ (f x) * (TauCeti.leviForm f x v v).re +
        (1 / 4) * iteratedDeriv 2 φ (f x) *
          ((fderiv ℝ f x v) ^ 2 + (fderiv ℝ f x (Complex.I • v)) ^ 2) := by
  simp only [TauCeti.re_leviForm_apply, TauCeti.fderiv_fderiv_scalar_comp_apply hφ hf,
    smul_eq_mul]
  ring

/-- Real part of the Levi form of a product `f * g`. -/
theorem re_leviForm_mul_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f g : E → ℝ} {x : E} (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) (v : E) :
    (TauCeti.leviForm (fun z ↦ f z * g z) x v v).re =
      f x * (TauCeti.leviForm g x v v).re + g x * (TauCeti.leviForm f x v v).re +
        (1 / 2) * (fderiv ℝ f x v * fderiv ℝ g x v +
          fderiv ℝ f x (Complex.I • v) * fderiv ℝ g x (Complex.I • v)) := by
  change (TauCeti.leviForm (f * g) x v v).re = _
  simp only [TauCeti.re_leviForm_apply, TauCeti.fderiv_fderiv_mul_apply hf hg]
  ring

/-- Two-sided Levi form bounds for `z ↦ ‖z‖ ^ (2 * N)` (`1 ≤ N`) on any complex inner-product
space where `‖·‖ ^ 2` is `C^2`. -/
theorem re_leviForm_norm_even_pow_bounds {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (hsm : ContDiff ℝ 2 (fun z : E ↦ ‖z‖ ^ 2)) {N : ℕ} (hN : 1 ≤ N)
    (x v : E) :
    (N : ℝ) * ‖x‖ ^ (2 * N - 2) * ‖v‖ ^ 2 ≤
        (TauCeti.leviForm (fun z : E ↦ ‖z‖ ^ (2 * N)) x v v).re ∧
      (TauCeti.leviForm (fun z : E ↦ ‖z‖ ^ (2 * N)) x v v).re ≤
        (N : ℝ) ^ 2 * ‖x‖ ^ (2 * N - 2) * ‖v‖ ^ 2 := by
  have hcomp : (fun z : E ↦ ‖z‖ ^ (2 * N)) = (fun t : ℝ ↦ t ^ N) ∘ (fun z : E ↦ ‖z‖ ^ 2) := by
    ext z; simp only [Function.comp_apply, ← pow_mul]
  have hpow_c2 : ContDiffAt ℝ 2 (fun t : ℝ ↦ t ^ N) (‖x‖ ^ 2) := (contDiff_id.pow N).contDiffAt
  rw [hcomp, re_leviForm_scalar_comp_apply (φ := fun t : ℝ ↦ t ^ N) (f := fun z : E ↦ ‖z‖ ^ 2)
    hpow_c2 hsm.contDiffAt]
  have hLsq : (TauCeti.leviForm (fun z : E ↦ ‖z‖ ^ 2) x v v).re = ‖v‖ ^ 2 := by
    rw [TauCeti.leviForm_norm_sq, innerₛₗ_apply_apply, inner_self_eq_norm_sq_to_K]
    simp [← Complex.ofReal_pow]
  have hfd : ∀ w : E, fderiv ℝ (fun z : E ↦ ‖z‖ ^ 2) x w = 2 * (inner ℂ x w).re := fun w ↦ by
    rw [(hasFDerivAt_norm_sq_complex x).fderiv]
    simp only [smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_restrictScalars', Complex.reCLM_apply, innerSL_apply_apply,
      smul_eq_mul]
  have hgrad_sq :
      (fderiv ℝ (fun z : E ↦ ‖z‖ ^ 2) x v) ^ 2 +
        (fderiv ℝ (fun z : E ↦ ‖z‖ ^ 2) x (Complex.I • v)) ^ 2 =
      4 * ‖inner ℂ x v‖ ^ 2 := by
    rw [hfd v, hfd (Complex.I • v), inner_smul_right, Complex.mul_re, Complex.I_re, Complex.I_im,
      zero_mul, one_mul, zero_sub, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    ring
  have hcs : ‖inner ℂ x v‖ ^ 2 ≤ ‖x‖ ^ 2 * ‖v‖ ^ 2 := by
    have h1 := norm_inner_le_norm (𝕜 := ℂ) x v
    calc ‖inner ℂ x v‖ ^ 2 ≤ (‖x‖ * ‖v‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) h1 2
      _ = ‖x‖ ^ 2 * ‖v‖ ^ 2 := mul_pow ‖x‖ ‖v‖ 2
  have hd1 : deriv (fun t : ℝ ↦ t ^ N) (‖x‖ ^ 2) = (N : ℝ) * ‖x‖ ^ (2 * N - 2) := by
    rw [(hasDerivAt_pow N (‖x‖ ^ 2)).deriv, ← pow_mul, show 2 * (N - 1) = 2 * N - 2 by omega]
  rw [hLsq, hgrad_sq, hd1]
  by_cases hN1 : N = 1
  · subst hN1
    have hd2 : iteratedDeriv 2 (fun t : ℝ ↦ t ^ 1) (‖x‖ ^ 2) = 0 := by
      have hfun : (fun t : ℝ ↦ t ^ 1) = id := funext pow_one
      rw [hfun, iteratedDeriv_succ, iteratedDeriv_one]
      have hd_id : deriv (id : ℝ → ℝ) = fun _ ↦ (1 : ℝ) := funext fun y ↦ deriv_id y
      rw [hd_id, deriv_const]
    rw [hd2]
    norm_num
  · have hN2 : 2 ≤ N := by omega
    have hd2 : iteratedDeriv 2 (fun t : ℝ ↦ t ^ N) (‖x‖ ^ 2) =
        (N : ℝ) * ((N - 1 : ℕ) : ℝ) * ‖x‖ ^ (2 * N - 4) := by
      rw [iteratedDeriv_succ, iteratedDeriv_one]
      have hd_eq : deriv (fun t : ℝ ↦ t ^ N) = fun t ↦ (N : ℝ) * t ^ (N - 1) :=
        funext fun t ↦ (hasDerivAt_pow N t).deriv
      rw [hd_eq]
      have hd2' : HasDerivAt (fun t : ℝ ↦ (N : ℝ) * t ^ (N - 1))
          ((N : ℝ) * (((N - 1 : ℕ) : ℝ) * (‖x‖ ^ 2) ^ (N - 1 - 1))) (‖x‖ ^ 2) :=
        (hasDerivAt_pow (N - 1) (‖x‖ ^ 2)).const_mul (N : ℝ)
      rw [hd2'.deriv, ← pow_mul, show 2 * (N - 1 - 1) = 2 * N - 4 by omega]
      ring
    rw [hd2]
    have hpow : ‖x‖ ^ (2 * N - 4) * ‖x‖ ^ 2 = ‖x‖ ^ (2 * N - 2) := by
      rw [← pow_add, show 2 * N - 4 + 2 = 2 * N - 2 by omega]
    have hN1_cast : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
      rw [Nat.cast_sub hN, Nat.cast_one]
    have hnn : 0 ≤ (1 / 4) * ((N : ℝ) * ((N - 1 : ℕ) : ℝ) * ‖x‖ ^ (2 * N - 4)) *
        (4 * ‖inner ℂ x v‖ ^ 2) := by positivity
    constructor
    · linarith
    · have hle : (1 / 4) * ((N : ℝ) * ((N - 1 : ℕ) : ℝ) * ‖x‖ ^ (2 * N - 4)) *
          (4 * ‖inner ℂ x v‖ ^ 2) ≤
          (N : ℝ) * ((N : ℝ) - 1) * ‖x‖ ^ (2 * N - 2) * ‖v‖ ^ 2 := by
        calc (1 / 4) * ((N : ℝ) * ((N - 1 : ℕ) : ℝ) * ‖x‖ ^ (2 * N - 4)) *
              (4 * ‖inner ℂ x v‖ ^ 2)
            = (N : ℝ) * ((N - 1 : ℕ) : ℝ) * ‖x‖ ^ (2 * N - 4) * ‖inner ℂ x v‖ ^ 2 := by ring
          _ ≤ (N : ℝ) * ((N - 1 : ℕ) : ℝ) * ‖x‖ ^ (2 * N - 4) * (‖x‖ ^ 2 * ‖v‖ ^ 2) := by
              gcongr
          _ = (N : ℝ) * ((N - 1 : ℕ) : ℝ) * (‖x‖ ^ (2 * N - 4) * ‖x‖ ^ 2) * ‖v‖ ^ 2 := by ring
          _ = (N : ℝ) * ((N : ℝ) - 1) * ‖x‖ ^ (2 * N - 2) * ‖v‖ ^ 2 := by
              rw [hpow, hN1_cast]
      nlinarith

private lemma re_inner_eq_dotProduct_realCoords {n : ℕ} (z v : EuclideanSpace ℂ (Fin n)) :
    (inner ℂ z v).re =
      dotProduct (TauCeti.complexPiEquivRealPi n z.ofLp)
        (TauCeti.complexPiEquivRealPi n v.ofLp) := by
  have h1 := norm_sq_eq_sum_realCoords_sq (z + v)
  have h2 := norm_sq_eq_sum_realCoords_sq z
  have h3 := norm_sq_eq_sum_realCoords_sq v
  rw [@norm_add_sq ℂ (EuclideanSpace ℂ (Fin n)) _ _ _ z v, RCLike.re_to_complex] at h1
  have h4 : ∑ i : Fin (2 * n), (TauCeti.complexPiEquivRealPi n (z + v).ofLp i) ^ 2 =
      (∑ i : Fin (2 * n), (TauCeti.complexPiEquivRealPi n z.ofLp i) ^ 2) +
        2 * dotProduct (TauCeti.complexPiEquivRealPi n z.ofLp)
          (TauCeti.complexPiEquivRealPi n v.ofLp) +
        ∑ i : Fin (2 * n), (TauCeti.complexPiEquivRealPi n v.ofLp i) ^ 2 := by
    simp only [WithLp.ofLp_add, map_add, Pi.add_apply, dotProduct, Finset.mul_sum]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  linarith

/-- First-derivative homogeneity scaling away from `0`. -/
theorem fderiv_hom_smul {n d : ℕ} (hd : 1 ≤ d) {f : EuclideanSpace ℂ (Fin n) → ℝ}
    (hf_sm : ContDiffOn ℝ 2 f ({0}ᶜ)) (hf_hom : IsRealHomogeneous n (d : ℝ) f)
    {t : ℝ} (ht : 0 < t) {z : EuclideanSpace ℂ (Fin n)} (hz : z ≠ 0) :
    fderiv ℝ f (t • z) = t ^ (d - 1) • fderiv ℝ f z := by
  have hopen : IsOpen ({(0 : EuclideanSpace ℂ (Fin n))}ᶜ) := isOpen_compl_singleton
  have hdiff_z : DifferentiableAt ℝ f z :=
    (hf_sm.contDiffAt (hopen.mem_nhds hz)).differentiableAt (by norm_num)
  have htz : t • z ≠ 0 := smul_ne_zero ht.ne' hz
  have hdiff_tz : DifferentiableAt ℝ f (t • z) :=
    (hf_sm.contDiffAt (hopen.mem_nhds htz)).differentiableAt (by norm_num)
  let L : EuclideanSpace ℂ (Fin n) →L[ℝ] EuclideanSpace ℂ (Fin n) :=
    t • ContinuousLinearMap.id ℝ (EuclideanSpace ℂ (Fin n))
  have hcomp : (fun w ↦ f (t • w)) = fun w ↦ t ^ d * f w := by
    ext w; rw [hf_hom t ht.le w, Real.rpow_natCast]
  have h1 : HasFDerivAt (fun w ↦ f (t • w)) ((fderiv ℝ f (t • z)).comp L) z :=
    hdiff_tz.hasFDerivAt.comp z L.hasFDerivAt
  have h2 : HasFDerivAt (fun w ↦ t ^ d * f w) ((t ^ d) • fderiv ℝ f z) z :=
    hdiff_z.hasFDerivAt.const_mul (t ^ d)
  rw [hcomp] at h1
  have heq := h1.unique h2
  ext v
  have hv := congrArg (fun φ : EuclideanSpace ℂ (Fin n) →L[ℝ] ℝ ↦ φ v) heq
  simp only [ContinuousLinearMap.comp_apply, smul_apply,
    ContinuousLinearMap.id_apply, smul_eq_mul, L, map_smul] at hv
  have htd : t ^ d = t * t ^ (d - 1) := by
    conv_lhs => rw [show d = (d - 1) + 1 by omega, pow_succ]
    ring
  rw [htd] at hv
  simp only [smul_apply, smul_eq_mul]
  exact mul_left_cancel₀ ht.ne' (by linarith)

/-- Second-derivative homogeneity scaling away from `0`. -/
theorem fderiv_fderiv_hom_smul {n d : ℕ} (hd : 2 ≤ d) {f : EuclideanSpace ℂ (Fin n) → ℝ}
    (hf_sm : ContDiffOn ℝ 2 f ({0}ᶜ)) (hf_hom : IsRealHomogeneous n (d : ℝ) f)
    {t : ℝ} (ht : 0 < t) {z : EuclideanSpace ℂ (Fin n)} (hz : z ≠ 0) :
    fderiv ℝ (fderiv ℝ f) (t • z) = t ^ (d - 2) • fderiv ℝ (fderiv ℝ f) z := by
  have hopen : IsOpen ({(0 : EuclideanSpace ℂ (Fin n))}ᶜ) := isOpen_compl_singleton
  have hfd_c1 : ContDiffOn ℝ 1 (fderiv ℝ f) ({0}ᶜ) :=
    ((contDiffOn_succ_iff_fderiv_of_isOpen hopen (n := (1 : ℕ))).mp hf_sm).2.2
  have hdiff_z : DifferentiableAt ℝ (fderiv ℝ f) z :=
    (hfd_c1.contDiffAt (hopen.mem_nhds hz)).differentiableAt (by norm_num)
  have htz : t • z ≠ 0 := smul_ne_zero ht.ne' hz
  have hdiff_tz : DifferentiableAt ℝ (fderiv ℝ f) (t • z) :=
    (hfd_c1.contDiffAt (hopen.mem_nhds htz)).differentiableAt (by norm_num)
  let L : EuclideanSpace ℂ (Fin n) →L[ℝ] EuclideanSpace ℂ (Fin n) :=
    t • ContinuousLinearMap.id ℝ (EuclideanSpace ℂ (Fin n))
  have hev : (fun w ↦ fderiv ℝ f (t • w)) =ᶠ[𝓝 z] (fun w ↦ t ^ (d - 1) • fderiv ℝ f w) := by
    filter_upwards [hopen.mem_nhds hz] with w hw
    exact fderiv_hom_smul (by omega) hf_sm hf_hom ht hw
  have h1 : HasFDerivAt (fun w ↦ fderiv ℝ f (t • w)) ((fderiv ℝ (fderiv ℝ f) (t • z)).comp L) z :=
    hdiff_tz.hasFDerivAt.comp z L.hasFDerivAt
  have h2 : HasFDerivAt (fun w ↦ t ^ (d - 1) • fderiv ℝ f w)
      ((t ^ (d - 1)) • fderiv ℝ (fderiv ℝ f) z) z :=
    hdiff_z.hasFDerivAt.const_smul (t ^ (d - 1))
  have heq := (h1.congr_of_eventuallyEq hev.symm).unique h2
  ext v w
  have hvw := congrArg
    (fun φ : EuclideanSpace ℂ (Fin n) →L[ℝ] EuclideanSpace ℂ (Fin n) →L[ℝ] ℝ ↦ φ v w) heq
  simp only [ContinuousLinearMap.comp_apply, smul_apply,
    ContinuousLinearMap.id_apply, smul_eq_mul, L, map_smul] at hvw
  have htd : t ^ (d - 1) = t * t ^ (d - 2) := by
    conv_lhs => rw [show d - 1 = (d - 2) + 1 by omega, pow_succ]
    ring
  rw [htd] at hvw
  simp only [smul_apply, smul_eq_mul]
  exact mul_left_cancel₀ ht.ne' (by linarith)

/-- Levi-form homogeneity scaling away from `0`. -/
theorem re_leviForm_hom_smul {n d : ℕ} (hd : 2 ≤ d) {f : EuclideanSpace ℂ (Fin n) → ℝ}
    (hf_sm : ContDiffOn ℝ 2 f ({0}ᶜ)) (hf_hom : IsRealHomogeneous n (d : ℝ) f)
    {t : ℝ} (ht : 0 < t) {z : EuclideanSpace ℂ (Fin n)} (hz : z ≠ 0)
    (v : EuclideanSpace ℂ (Fin n)) :
    (TauCeti.leviForm f (t • z) v v).re = t ^ (d - 2) * (TauCeti.leviForm f z v v).re := by
  simp only [TauCeti.re_leviForm_apply, fderiv_fderiv_hom_smul hd hf_sm hf_hom ht hz,
    smul_apply, smul_eq_mul]
  ring

/-- Every `d`-homogeneous (`3 ≤ d`) function that is `C^∞` away from `0` is globally `C^2`. -/
theorem contDiff_two_of_hom {n d : ℕ} (hd : 3 ≤ d) {f : EuclideanSpace ℂ (Fin n) → ℝ}
    (hf_sm : ContDiffOn ℝ ∞ f ({0}ᶜ)) (hf_hom : IsRealHomogeneous n (d : ℝ) f) :
    ContDiff ℝ 2 f := by
  have hopen : IsOpen ({(0 : EuclideanSpace ℂ (Fin n))}ᶜ) := isOpen_compl_singleton
  have hf_c2 : ContDiffOn ℝ 2 f ({0}ᶜ) := hf_sm.of_le (by simp)
  have hfd_c1 : ContDiffOn ℝ 1 (fderiv ℝ f) ({0}ᶜ) :=
    ((contDiffOn_succ_iff_fderiv_of_isOpen hopen (n := (1 : ℕ))).mp hf_c2).2.2
  have hfdd_c0 : ContinuousOn (fderiv ℝ (fderiv ℝ f)) ({0}ᶜ) :=
    ((contDiffOn_succ_iff_fderiv_of_isOpen hopen (n := (0 : ℕ))).mp hfd_c1).2.2.continuousOn
  have hS_sub : sphere (0 : EuclideanSpace ℂ (Fin n)) 1 ⊆ ({0}ᶜ) := fun u hu h0 ↦ by
    subst h0; simp at hu
  have hSph_cpct : IsCompact (sphere (0 : EuclideanSpace ℂ (Fin n)) 1) :=
    isCompact_sphere (0 : EuclideanSpace ℂ (Fin n)) 1
  obtain ⟨M₀, hM₀⟩ := hSph_cpct.exists_bound_of_continuousOn (hf_c2.continuousOn.mono hS_sub)
  obtain ⟨M₁, hM₁⟩ := hSph_cpct.exists_bound_of_continuousOn (hfd_c1.continuousOn.mono hS_sub)
  obtain ⟨M₂, hM₂⟩ := hSph_cpct.exists_bound_of_continuousOn (hfdd_c0.mono hS_sub)
  let C₀ : ℝ := max M₀ 0
  let C₁ : ℝ := max M₁ 0
  let C₂ : ℝ := max M₂ 0
  have hC₀ : 0 ≤ C₀ := le_max_right _ _
  have hC₁ : 0 ≤ C₁ := le_max_right _ _
  have hC₂ : 0 ≤ C₂ := le_max_right _ _
  have hf0 : f 0 = 0 := hf_hom.map_zero (by positivity)
  have hbd0 : ∀ z, ‖f z‖ ≤ C₀ * ‖z‖ ^ d := fun z ↦ by
    by_cases hz : z = 0
    · subst hz; rw [hf0, norm_zero, norm_zero, zero_pow (by omega), mul_zero]
    · have hpos : 0 < ‖z‖ := norm_pos_iff.mpr hz
      have hu : (‖z‖⁻¹ • z) ∈ sphere (0 : EuclideanSpace ℂ (Fin n)) 1 := by
        rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hpos.ne']
      rw [hf_hom.eq_norm_rpow_mul hz, Real.rpow_natCast, norm_mul,
        Real.norm_of_nonneg (pow_nonneg hpos.le d), mul_comm]
      exact mul_le_mul_of_nonneg_right ((hM₀ _ hu).trans (le_max_left _ _)) (pow_nonneg hpos.le d)
  have hbd1 : ∀ z, z ≠ 0 → ‖fderiv ℝ f z‖ ≤ C₁ * ‖z‖ ^ (d - 1) := fun z hz ↦ by
    have hpos : 0 < ‖z‖ := norm_pos_iff.mpr hz
    have hu : (‖z‖⁻¹ • z) ∈ sphere (0 : EuclideanSpace ℂ (Fin n)) 1 := by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hpos.ne']
    have hzeq : ‖z‖ • (‖z‖⁻¹ • z) = z := by
      rw [smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]
    have h1 := fderiv_hom_smul (by omega) hf_c2 hf_hom hpos (hS_sub hu)
    rw [hzeq] at h1
    rw [h1, norm_smul, Real.norm_of_nonneg (pow_nonneg hpos.le _), mul_comm]
    exact mul_le_mul_of_nonneg_right ((hM₁ _ hu).trans (le_max_left _ _)) (pow_nonneg hpos.le _)
  have hbd2 : ∀ z, z ≠ 0 → ‖fderiv ℝ (fderiv ℝ f) z‖ ≤ C₂ * ‖z‖ ^ (d - 2) := fun z hz ↦ by
    have hpos : 0 < ‖z‖ := norm_pos_iff.mpr hz
    have hu : (‖z‖⁻¹ • z) ∈ sphere (0 : EuclideanSpace ℂ (Fin n)) 1 := by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hpos.ne']
    have hzeq : ‖z‖ • (‖z‖⁻¹ • z) = z := by
      rw [smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]
    have h1 := fderiv_fderiv_hom_smul (by omega) hf_c2 hf_hom hpos (hS_sub hu)
    rw [hzeq] at h1
    rw [h1, norm_smul, Real.norm_of_nonneg (pow_nonneg hpos.le _), mul_comm]
    exact mul_le_mul_of_nonneg_right ((hM₂ _ hu).trans (le_max_left _ _)) (pow_nonneg hpos.le _)
  have hDf0 : HasFDerivAt f (0 : EuclideanSpace ℂ (Fin n) →L[ℝ] ℝ) 0 := by
    rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
    intro c hc
    have hr : 0 < min 1 (c / (C₀ + 1)) := lt_min zero_lt_one (div_pos hc (by linarith))
    filter_upwards [closedBall_mem_nhds (0 : EuclideanSpace ℂ (Fin n)) hr] with h hh
    rw [mem_closedBall_zero_iff] at hh
    have hh1 : ‖h‖ ≤ 1 := hh.trans (min_le_left _ _)
    have hh2 : ‖h‖ ≤ c / (C₀ + 1) := hh.trans (min_le_right _ _)
    simp only [zero_add, hf0, sub_zero, zero_apply]
    have hpow : ‖h‖ ^ d ≤ ‖h‖ ^ 2 := by
      have : ‖h‖ ^ (d - 2) ≤ 1 := pow_le_one₀ (norm_nonneg h) hh1
      calc ‖h‖ ^ d = ‖h‖ ^ (d - 2) * ‖h‖ ^ 2 := by rw [← pow_add, show d - 2 + 2 = d by omega]
        _ ≤ 1 * ‖h‖ ^ 2 := mul_le_mul_of_nonneg_right this (sq_nonneg _)
        _ = ‖h‖ ^ 2 := one_mul _
    calc ‖f h‖ ≤ C₀ * ‖h‖ ^ d := hbd0 h
      _ ≤ C₀ * ‖h‖ ^ 2 := mul_le_mul_of_nonneg_left hpow hC₀
      _ = (C₀ * ‖h‖) * ‖h‖ := by ring
      _ ≤ c * ‖h‖ := by
          gcongr
          calc C₀ * ‖h‖ ≤ C₀ * (c / (C₀ + 1)) := mul_le_mul_of_nonneg_left hh2 hC₀
            _ ≤ (C₀ + 1) * (c / (C₀ + 1)) :=
                mul_le_mul_of_nonneg_right (by linarith) (div_nonneg hc.le (by linarith))
            _ = c := mul_div_cancel₀ c (by linarith)
  have hf_diff : Differentiable ℝ f := fun z ↦ by
    by_cases hz : z = 0
    · subst hz; exact hDf0.differentiableAt
    · exact (hf_c2.contDiffAt (hopen.mem_nhds hz)).differentiableAt (by norm_num)
  have hfderiv0 : fderiv ℝ f 0 = 0 := hDf0.fderiv
  have hD2f0 : HasFDerivAt (fderiv ℝ f)
      (0 : EuclideanSpace ℂ (Fin n) →L[ℝ] EuclideanSpace ℂ (Fin n) →L[ℝ] ℝ) 0 := by
    rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
    intro c hc
    have hr : 0 < min 1 (c / (C₁ + 1)) := lt_min zero_lt_one (div_pos hc (by linarith))
    filter_upwards [closedBall_mem_nhds (0 : EuclideanSpace ℂ (Fin n)) hr] with h hh
    rw [mem_closedBall_zero_iff] at hh
    simp only [zero_add, hfderiv0, sub_zero, zero_apply]
    by_cases hh0 : h = 0
    · subst hh0; rw [hfderiv0, norm_zero, norm_zero, mul_zero]
    · have hh1 : ‖h‖ ≤ 1 := hh.trans (min_le_left _ _)
      have hh2 : ‖h‖ ≤ c / (C₁ + 1) := hh.trans (min_le_right _ _)
      have hpow : ‖h‖ ^ (d - 1) ≤ ‖h‖ ^ 2 := by
        have : ‖h‖ ^ (d - 3) ≤ 1 := pow_le_one₀ (norm_nonneg h) hh1
        calc ‖h‖ ^ (d - 1) = ‖h‖ ^ (d - 3) * ‖h‖ ^ 2 := by
              rw [← pow_add, show d - 3 + 2 = d - 1 by omega]
          _ ≤ 1 * ‖h‖ ^ 2 := mul_le_mul_of_nonneg_right this (sq_nonneg _)
          _ = ‖h‖ ^ 2 := one_mul _
      calc ‖fderiv ℝ f h‖ ≤ C₁ * ‖h‖ ^ (d - 1) := hbd1 h hh0
        _ ≤ C₁ * ‖h‖ ^ 2 := mul_le_mul_of_nonneg_left hpow hC₁
        _ = (C₁ * ‖h‖) * ‖h‖ := by ring
        _ ≤ c * ‖h‖ := by
            gcongr
            calc C₁ * ‖h‖ ≤ C₁ * (c / (C₁ + 1)) := mul_le_mul_of_nonneg_left hh2 hC₁
              _ ≤ (C₁ + 1) * (c / (C₁ + 1)) :=
                  mul_le_mul_of_nonneg_right (by linarith) (div_nonneg hc.le (by linarith))
              _ = c := mul_div_cancel₀ c (by linarith)
  have hfd_diff : Differentiable ℝ (fderiv ℝ f) := fun z ↦ by
    by_cases hz : z = 0
    · subst hz; exact hD2f0.differentiableAt
    · exact (hfd_c1.contDiffAt (hopen.mem_nhds hz)).differentiableAt (by norm_num)
  have hfdd0 : fderiv ℝ (fderiv ℝ f) 0 = 0 := hD2f0.fderiv
  have hfdd_cont : Continuous (fderiv ℝ (fderiv ℝ f)) := by
    rw [continuous_iff_continuousAt]
    intro z
    by_cases hz : z = 0
    · subst hz
      rw [Metric.continuousAt_iff]
      intro ε hε
      have hr : 0 < min 1 (ε / (C₂ + 1)) := lt_min zero_lt_one (div_pos hε (by linarith))
      refine ⟨min 1 (ε / (C₂ + 1)), hr, fun w hw ↦ ?_⟩
      rw [dist_zero_right] at hw
      rw [hfdd0, dist_zero_right]
      by_cases hw0 : w = 0
      · subst hw0; rw [hfdd0, norm_zero]; exact hε
      · have hw1 : ‖w‖ ≤ 1 := hw.le.trans (min_le_left _ _)
        have hw2 : ‖w‖ < ε / (C₂ + 1) := lt_of_lt_of_le hw (min_le_right _ _)
        have hpow : ‖w‖ ^ (d - 2) ≤ ‖w‖ := by
          have : ‖w‖ ^ (d - 3) ≤ 1 := pow_le_one₀ (norm_nonneg w) hw1
          calc ‖w‖ ^ (d - 2) = ‖w‖ ^ (d - 3) * ‖w‖ := by
                rw [← pow_succ, show d - 3 + 1 = d - 2 by omega]
            _ ≤ 1 * ‖w‖ := mul_le_mul_of_nonneg_right this (norm_nonneg w)
            _ = ‖w‖ := one_mul _
        calc ‖fderiv ℝ (fderiv ℝ f) w‖ ≤ C₂ * ‖w‖ ^ (d - 2) := hbd2 w hw0
          _ ≤ C₂ * ‖w‖ := mul_le_mul_of_nonneg_left hpow hC₂
          _ < (C₂ + 1) * (ε / (C₂ + 1)) := by
              have h1 : C₂ * ‖w‖ ≤ (C₂ + 1) * ‖w‖ :=
                mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg w)
              have h2 : (C₂ + 1) * ‖w‖ < (C₂ + 1) * (ε / (C₂ + 1)) :=
                mul_lt_mul_of_pos_left hw2 (by linarith)
              linarith
          _ = ε := mul_div_cancel₀ ε (by linarith)
    · exact hfdd_c0.continuousAt (hopen.mem_nhds hz)
  have h1 : ContDiff ℝ 1 (fderiv ℝ f) :=
    contDiff_succ_iff_fderiv.mpr ⟨hfd_diff, by simp, contDiff_zero.mpr hfdd_cont⟩
  exact contDiff_succ_iff_fderiv.mpr ⟨hf_diff, by simp, h1⟩

/-- Value and Fréchet derivative bounds for any `C^2` real-homogeneous function of degree `2 * k`
(`1 ≤ k`). -/
theorem bounds_of_contDiff_two_hom {n k : ℕ} (hk : 1 ≤ k) {H : EuclideanSpace ℂ (Fin n) → ℝ}
    (hH_c2 : ContDiff ℝ 2 H) (hH_hom : IsRealHomogeneous n (2 * k : ℝ) H) :
    ∃ M D : ℝ, 0 ≤ M ∧ 0 ≤ D ∧
      (∀ z, |H z| ≤ M * ‖z‖ ^ (2 * k)) ∧
      (∀ z, ‖fderiv ℝ H z‖ ≤ D * ‖z‖ ^ (2 * k - 1)) := by
  have h2k_cast : (2 * (k : ℝ)) = ((2 * k : ℕ) : ℝ) := by push_cast; rfl
  have hH_hom_nat : IsRealHomogeneous n ((2 * k : ℕ) : ℝ) H := by rwa [← h2k_cast]
  have hH0 : H 0 = 0 := hH_hom.map_zero (by positivity)
  have hDH_cont : Continuous (fderiv ℝ H) := hH_c2.continuous_fderiv (by norm_num)
  have hSph_cpct : IsCompact (sphere (0 : EuclideanSpace ℂ (Fin n)) 1) :=
    isCompact_sphere (0 : EuclideanSpace ℂ (Fin n)) 1
  obtain ⟨M₀, hM₀⟩ := hSph_cpct.exists_bound_of_continuousOn hH_c2.continuous.continuousOn
  obtain ⟨D₀, hD₀⟩ := hSph_cpct.exists_bound_of_continuousOn hDH_cont.continuousOn
  refine ⟨max M₀ 0, max D₀ 0, le_max_right _ _, le_max_right _ _, fun z ↦ ?_, fun z ↦ ?_⟩
  · by_cases hz : z = 0
    · subst hz; rw [hH0, abs_zero, norm_zero, zero_pow (by omega), mul_zero]
    · have hpos : 0 < ‖z‖ := norm_pos_iff.mpr hz
      have hu : (‖z‖⁻¹ • z) ∈ sphere (0 : EuclideanSpace ℂ (Fin n)) 1 := by
        rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hpos.ne']
      rw [hH_hom_nat.eq_norm_rpow_mul hz, Real.rpow_natCast, abs_mul,
        abs_of_nonneg (pow_nonneg hpos.le _), mul_comm]
      exact mul_le_mul_of_nonneg_right
        ((Real.norm_eq_abs _ ▸ hM₀ _ hu).trans (le_max_left _ _)) (pow_nonneg hpos.le _)
  · by_cases hz : z = 0
    · subst hz
      have hDH0 : fderiv ℝ H 0 = 0 := by
        ext v
        have hcomp : HasDerivAt (fun t : ℝ ↦ H (t • v)) (fderiv ℝ H 0 v) 0 := by
          have h1 : HasDerivAt (fun t : ℝ ↦ t • v) v 0 := by
            simpa using (hasDerivAt_id (0 : ℝ)).smul_const v
          have h0 : HasFDerivAt H (fderiv ℝ H 0) ((0 : ℝ) • v) := by
            simpa only [zero_smul] using (hH_c2.differentiable (by norm_num) 0).hasFDerivAt
          exact h0.comp_hasDerivAt 0 h1
        have hlim : Tendsto (fun t : ℝ ↦ t⁻¹ * (H (t • v) - H 0)) (𝓝[>] 0)
            (𝓝 (fderiv ℝ H 0 v)) := by
          simpa [slope_def_field, div_eq_inv_mul] using hcomp.tendsto_slope_zero_right
        have hlim0 : Tendsto (fun t : ℝ ↦ t⁻¹ * (H (t • v) - H 0)) (𝓝[>] 0) (𝓝 0) := by
          have heq : (fun t : ℝ ↦ t⁻¹ * (H (t • v) - H 0)) =ᶠ[𝓝[>] 0]
              fun t : ℝ ↦ t ^ (2 * k - 1) * H v := by
            filter_upwards [self_mem_nhdsWithin] with t ht
            rw [mem_Ioi] at ht
            rw [hH0, sub_zero, hH_hom_nat t ht.le v, Real.rpow_natCast]
            have hpow : t ^ (2 * k) = t * t ^ (2 * k - 1) := by
              conv_lhs => rw [show 2 * k = (2 * k - 1) + 1 by omega, pow_succ]
              ring
            rw [hpow, ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ ht.ne', one_mul]
          have ht0 : Tendsto (fun t : ℝ ↦ t ^ (2 * k - 1) * H v) (𝓝[>] 0)
              (𝓝 (0 ^ (2 * k - 1) * H v)) :=
            (((continuous_pow (2 * k - 1)).mul continuous_const).continuousAt.tendsto).mono_left
              nhdsWithin_le_nhds
          rw [zero_pow (by omega), zero_mul] at ht0
          exact ht0.congr' heq.symm
        exact tendsto_nhds_unique hlim hlim0
      rw [hDH0, norm_zero, norm_zero, zero_pow (by omega), mul_zero]
    · have hpos : 0 < ‖z‖ := norm_pos_iff.mpr hz
      have hu : (‖z‖⁻¹ • z) ∈ sphere (0 : EuclideanSpace ℂ (Fin n)) 1 := by
        rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hpos.ne']
      have hu_ne : ‖z‖⁻¹ • z ≠ 0 := fun h0 ↦ by
        rw [h0, mem_sphere_zero_iff_norm, norm_zero] at hu; norm_num at hu
      have hzeq : ‖z‖ • (‖z‖⁻¹ • z) = z := by
        rw [smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]
      have h1 := fderiv_hom_smul (by omega) hH_c2.contDiffOn hH_hom_nat hpos hu_ne
      rw [hzeq] at h1
      rw [h1, norm_smul, Real.norm_of_nonneg (pow_nonneg hpos.le _), mul_comm]
      exact mul_le_mul_of_nonneg_right ((hD₀ _ hu).trans (le_max_left _ _)) (pow_nonneg hpos.le _)

/-- Smoothness (`C^∞`) of the sphere projection `w ↦ ‖w‖⁻¹ • w` on `{0}ᶜ`. -/
theorem contDiffOn_inv_norm_smul (n : ℕ) :
    ContDiffOn ℝ ∞ (fun w : EuclideanSpace ℂ (Fin n) ↦ ‖w‖⁻¹ • w) ({0}ᶜ) := by
  have hinv : ContDiffOn ℝ ∞ (fun w : EuclideanSpace ℂ (Fin n) ↦ ‖w‖⁻¹) ({0}ᶜ) := by
    have hrpow : ContDiffOn ℝ ∞ (fun w : EuclideanSpace ℂ (Fin n) ↦ (‖w‖ ^ 2) ^ (-1 / 2 : ℝ))
        ({0}ᶜ) := by
      intro w hw
      have hne : ‖w‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hw)
      exact ((Real.contDiffAt_rpow_const_of_ne (p := (-1 / 2 : ℝ)) hne).comp w
        (contDiff_norm_sq ℂ).contDiffAt).contDiffWithinAt
    refine hrpow.congr fun w hw ↦ ?_
    have hpos : 0 < ‖w‖ := norm_pos_iff.mpr hw
    rw [← Real.rpow_natCast ‖w‖ 2, ← Real.rpow_mul hpos.le]
    norm_num
    rw [Real.rpow_neg_one]
  exact hinv.smul contDiffOn_id

/-- Fréchet derivative of the sphere projection `w ↦ ‖w‖⁻¹ • w` at a unit vector `‖z‖ = 1`. -/
theorem hasFDerivAt_inv_norm_smul_of_norm_one {n : ℕ} {z : EuclideanSpace ℂ (Fin n)}
    (hz : ‖z‖ = 1) :
    HasFDerivAt (fun w : EuclideanSpace ℂ (Fin n) ↦ ‖w‖⁻¹ • w)
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℂ (Fin n)) -
        (Complex.reCLM.comp ((innerSL ℂ z).restrictScalars ℝ)).smulRight z) z := by
  have hopen : IsOpen ({(0 : EuclideanSpace ℂ (Fin n))}ᶜ) := isOpen_compl_singleton
  have hz_ne : z ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hz; norm_num at hz
  have hinv_eq : (fun w : EuclideanSpace ℂ (Fin n) ↦ ‖w‖⁻¹) =ᶠ[𝓝 z]
      fun w ↦ (‖w‖ ^ 2) ^ (-1 / 2 : ℝ) := by
    filter_upwards [hopen.mem_nhds hz_ne] with w hw
    have hpos : 0 < ‖w‖ := norm_pos_iff.mpr hw
    rw [← Real.rpow_natCast ‖w‖ 2, ← Real.rpow_mul hpos.le]
    norm_num
    rw [Real.rpow_neg_one]
  have hd_rpow : HasDerivAt (fun t : ℝ ↦ t ^ (-1 / 2 : ℝ)) (-1 / 2 : ℝ) (‖z‖ ^ 2) := by
    have h1 := Real.hasDerivAt_rpow_const (p := (-1 / 2 : ℝ)) (x := (1 : ℝ)) (Or.inl one_ne_zero)
    simpa [hz] using h1
  have hinv_fd : HasFDerivAt (fun w : EuclideanSpace ℂ (Fin n) ↦ ‖w‖⁻¹)
      (-(Complex.reCLM.comp ((innerSL ℂ z).restrictScalars ℝ))) z := by
    have h1 := (hd_rpow.comp_hasFDerivAt z (hasFDerivAt_norm_sq_complex z)).congr_of_eventuallyEq
      hinv_eq
    convert h1 using 1
    ext v
    simp only [neg_apply, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_restrictScalars', Complex.reCLM_apply, innerSL_apply_apply,
      smul_eq_mul]
    ring
  have hsmul : HasFDerivAt (fun w : EuclideanSpace ℂ (Fin n) ↦ ‖w‖⁻¹ • w)
      (‖z‖⁻¹ • ContinuousLinearMap.id ℝ (EuclideanSpace ℂ (Fin n)) +
        (-(Complex.reCLM.comp ((innerSL ℂ z).restrictScalars ℝ))).smulRight z) z :=
    hinv_fd.smul (hasFDerivAt_id z)
  have heq : ContinuousLinearMap.id ℝ (EuclideanSpace ℂ (Fin n)) -
      (Complex.reCLM.comp ((innerSL ℂ z).restrictScalars ℝ)).smulRight z =
      ‖z‖⁻¹ • ContinuousLinearMap.id ℝ (EuclideanSpace ℂ (Fin n)) +
        (-(Complex.reCLM.comp ((innerSL ℂ z).restrictScalars ℝ))).smulRight z := by
    ext v
    simp only [sub_apply, ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply,
      add_apply, neg_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_restrictScalars', Complex.reCLM_apply, innerSL_apply_apply,
      hz, inv_one, one_smul, neg_smul]
    abel
  rw [heq]
  exact hsmul

/-- On the unit sphere `‖z‖ = 1`, the derivative of the radially extended defining polynomial
`w ↦ MvPolynomial.eval (TauCeti.complexPiEquivRealPi n (‖w‖⁻¹ • w).ofLp) (f j)` equals row `j` of
`(coneGradMatrix f).map (MvPolynomial.eval (TauCeti.complexPiEquivRealPi n z.ofLp))`. -/
theorem fderiv_sphereEval_eq_coneGradMatrix {n : ℕ} {ι : Type*}
    (f : ι → MvPolynomial (Fin (2 * n)) ℝ) (j : ι)
    {z : EuclideanSpace ℂ (Fin n)} (hz : ‖z‖ = 1) (v : EuclideanSpace ℂ (Fin n)) :
    fderiv ℝ (fun w : EuclideanSpace ℂ (Fin n) ↦
        MvPolynomial.eval (TauCeti.complexPiEquivRealPi n (‖w‖⁻¹ • w).ofLp) (f j)) z v =
      (((coneGradMatrix f).map
          (MvPolynomial.eval (TauCeti.complexPiEquivRealPi n z.ofLp))) *ᵥ
        TauCeti.complexPiEquivRealPi n v.ofLp) j := by
  let φ : EuclideanSpace ℂ (Fin n) ≃L[ℝ] (Fin (2 * n) → ℝ) :=
    (TauCeti.complexEuclideanRealLinearIsometryEquiv n).toContinuousLinearEquiv.trans
      (EuclideanSpace.equiv (Fin (2 * n)) ℝ)
  have hφ (x : EuclideanSpace ℂ (Fin n)) : φ x = TauCeti.complexPiEquivRealPi n x.ofLp :=
    TauCeti.ofLp_complexEuclideanRealLinearIsometryEquiv x
  have hz_proj : ‖z‖⁻¹ • z = z := by rw [hz, inv_one, one_smul]
  have h1 : HasFDerivAt
      ((fun y : Fin (2 * n) → ℝ ↦ MvPolynomial.eval y (f j)) ∘
        (φ ∘ fun w : EuclideanSpace ℂ (Fin n) ↦ ‖w‖⁻¹ • w))
      ((∑ k : Fin (2 * n),
          MvPolynomial.eval (φ (‖z‖⁻¹ • z)) (MvPolynomial.pderiv k (f j)) •
            ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (2 * n) ↦ ℝ) k).comp
        (φ.toContinuousLinearMap.comp
          (ContinuousLinearMap.id ℝ (EuclideanSpace ℂ (Fin n)) -
            (Complex.reCLM.comp ((innerSL ℂ z).restrictScalars ℝ)).smulRight z))) z :=
    (MvPolynomial.hasFDerivAt_eval (f j) (φ (‖z‖⁻¹ • z))).comp z
      (φ.toContinuousLinearMap.hasFDerivAt.comp z
        (hasFDerivAt_inv_norm_smul_of_norm_one hz))
  have hcomp_eq : ((fun y : Fin (2 * n) → ℝ ↦ MvPolynomial.eval y (f j)) ∘
      (φ ∘ fun w : EuclideanSpace ℂ (Fin n) ↦ ‖w‖⁻¹ • w)) =
      fun w ↦ MvPolynomial.eval (TauCeti.complexPiEquivRealPi n (‖w‖⁻¹ • w).ofLp) (f j) :=
    funext fun w ↦ by simp only [Function.comp_apply, hφ]
  rw [hcomp_eq] at h1
  rw [h1.fderiv, hz_proj]
  simp only [ContinuousLinearMap.comp_apply, sum_apply, smul_apply,
    ContinuousLinearMap.proj_apply, sub_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.smulRight_apply, Complex.reCLM_apply,
    ContinuousLinearMap.coe_restrictScalars', innerSL_apply_apply, map_sub, map_smul,
    ContinuousLinearEquiv.coe_coe, smul_eq_mul, hφ, re_inner_eq_dotProduct_realCoords,
    Matrix.mulVec, dotProduct, Matrix.map_apply, coneGradMatrix_apply, map_sum, map_mul,
    MvPolynomial.eval_X]
  simp only [sub_mul, Finset.sum_sub_distrib, Finset.sum_mul, Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring

/-- First and second derivatives of `s ↦ (δ + s) ^ (3 / 4) - C_c` for `δ > 0` and `0 ≤ t`. -/
theorem phi_delta_derivs {δ C_c : ℝ} (hδ : 0 < δ) {t : ℝ} (ht : 0 ≤ t) :
    ContDiffAt ℝ 2 (fun s : ℝ ↦ (δ + s) ^ (3 / 4 : ℝ) - C_c) t ∧
      deriv (fun s : ℝ ↦ (δ + s) ^ (3 / 4 : ℝ) - C_c) t =
        (3 / 4 : ℝ) * (δ + t) ^ (-1 / 4 : ℝ) ∧
      iteratedDeriv 2 (fun s : ℝ ↦ (δ + s) ^ (3 / 4 : ℝ) - C_c) t =
        -(3 / 16 : ℝ) * (δ + t) ^ (-5 / 4 : ℝ) := by
  have hpos : 0 < δ + t := by linarith
  have hhd1 : ∀ s : ℝ, -δ < s →
      HasDerivAt (fun u : ℝ ↦ (δ + u) ^ (3 / 4 : ℝ) - C_c)
        ((3 / 4 : ℝ) * (δ + s) ^ (-1 / 4 : ℝ)) s := fun s hs ↦ by
    have hne : δ + s ≠ 0 := by linarith
    have h1 := (Real.hasDerivAt_rpow_const (p := (3 / 4 : ℝ)) (Or.inl hne)).comp s
      ((hasDerivAt_const s δ).add (hasDerivAt_id s))
    have h2 := h1.sub_const C_c
    have hexp : (3 / 4 : ℝ) - 1 = -1 / 4 := by norm_num
    convert h2 using 1
    · rfl
    · rw [hexp]; ring
  have hc2 : ContDiffAt ℝ 2 (fun s : ℝ ↦ (δ + s) ^ (3 / 4 : ℝ) - C_c) t :=
    ((Real.contDiffAt_rpow_const_of_ne (p := (3 / 4 : ℝ)) hpos.ne').comp t
      (contDiffAt_const.add contDiffAt_id)).sub contDiffAt_const
  have hd1 : deriv (fun s : ℝ ↦ (δ + s) ^ (3 / 4 : ℝ) - C_c) t =
      (3 / 4 : ℝ) * (δ + t) ^ (-1 / 4 : ℝ) :=
    (hhd1 t (by linarith)).deriv
  have hd2 : iteratedDeriv 2 (fun s : ℝ ↦ (δ + s) ^ (3 / 4 : ℝ) - C_c) t =
      -(3 / 16 : ℝ) * (δ + t) ^ (-5 / 4 : ℝ) := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    have hev : deriv (fun u : ℝ ↦ (δ + u) ^ (3 / 4 : ℝ) - C_c) =ᶠ[𝓝 t]
        fun s ↦ (3 / 4 : ℝ) * (δ + s) ^ (-1 / 4 : ℝ) := by
      filter_upwards [Ioi_mem_nhds (by linarith : -δ < t)] with s hs
      exact (hhd1 s hs).deriv
    rw [hev.deriv_eq]
    have h1 : HasDerivAt (fun s : ℝ ↦ (3 / 4 : ℝ) * (δ + s) ^ (-1 / 4 : ℝ))
        ((3 / 4 : ℝ) * ((-1 / 4 : ℝ) * (δ + t) ^ ((-1 / 4 : ℝ) - 1) * (0 + 1))) t :=
      ((Real.hasDerivAt_rpow_const (p := (-1 / 4 : ℝ)) (Or.inl hpos.ne')).comp t
        ((hasDerivAt_const t δ).add (hasDerivAt_id t))).const_mul (3 / 4 : ℝ)
    rw [h1.deriv]
    have hexp : (-1 / 4 : ℝ) - 1 = -5 / 4 := by norm_num
    rw [hexp]; ring
  exact ⟨hc2, hd1, hd2⟩

/-- Joint continuity of `(z, v) ↦ (TauCeti.leviForm f z v v).re` on `U ×ˢ univ` for `C^2` `f`. -/
theorem re_leviForm_continuous_pair {n : ℕ} {f : EuclideanSpace ℂ (Fin n) → ℝ}
    {U : Set (EuclideanSpace ℂ (Fin n))} (hU : IsOpen U) (hf : ContDiffOn ℝ 2 f U) :
    ContinuousOn (fun p : EuclideanSpace ℂ (Fin n) × EuclideanSpace ℂ (Fin n) ↦
      (TauCeti.leviForm f p.1 p.2 p.2).re) (U ×ˢ univ) := by
  have hfd1 : ContDiffOn ℝ 1 (fderiv ℝ f) U :=
    ((contDiffOn_succ_iff_fderiv_of_isOpen hU (n := (1 : ℕ))).mp hf).2.2
  have hfdd : ContinuousOn (fderiv ℝ (fderiv ℝ f)) U :=
    ((contDiffOn_succ_iff_fderiv_of_isOpen hU (n := (0 : ℕ))).mp hfd1).2.2.continuousOn
  have hpair : ∀ (c : ℂ), ContinuousOn
      (fun p : EuclideanSpace ℂ (Fin n) × EuclideanSpace ℂ (Fin n) ↦
        fderiv ℝ (fderiv ℝ f) p.1 (c • p.2) (c • p.2)) (U ×ˢ univ) := fun c ↦ by
    have hA : ContinuousOn (fun p : EuclideanSpace ℂ (Fin n) × EuclideanSpace ℂ (Fin n) ↦
        fderiv ℝ (fderiv ℝ f) p.1) (U ×ˢ univ) :=
      hfdd.comp continuous_fst.continuousOn (fun p hp ↦ hp.1)
    have hB : ContinuousOn (fun p : EuclideanSpace ℂ (Fin n) × EuclideanSpace ℂ (Fin n) ↦
        c • p.2) (U ×ˢ univ) :=
      (continuous_snd.const_smul c).continuousOn
    have h1 : ContinuousOn (fun p : EuclideanSpace ℂ (Fin n) × EuclideanSpace ℂ (Fin n) ↦
        fderiv ℝ (fderiv ℝ f) p.1 (c • p.2)) (U ×ˢ univ) :=
      isBoundedBilinearMap_apply.continuous.comp_continuousOn (hA.prodMk hB)
    exact isBoundedBilinearMap_apply.continuous.comp_continuousOn (h1.prodMk hB)
  have hre : (fun p : EuclideanSpace ℂ (Fin n) × EuclideanSpace ℂ (Fin n) ↦
      (TauCeti.leviForm f p.1 p.2 p.2).re) =
      fun p ↦ (fderiv ℝ (fderiv ℝ f) p.1 ((1 : ℂ) • p.2) ((1 : ℂ) • p.2) +
        fderiv ℝ (fderiv ℝ f) p.1 (Complex.I • p.2) (Complex.I • p.2)) / 4 := by
    ext p; simp [TauCeti.re_leviForm_apply]
  rw [hre]
  exact ((hpair 1).add (hpair Complex.I)).div_const 4

end

end Complex

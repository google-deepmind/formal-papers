module

public import PaperLib.Analysis.OrthogonalPolynomials.ChebyshevII
public import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Order.Interval.Set.ProjIcc
public import Mathlib.RingTheory.Polynomial.Basic
public import Mathlib.RingTheory.Polynomial.Chebyshev
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.ContinuousMap.Polynomial

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.DenselyOrdered

/-!
# Chebyshev Averaging Operator and Polynomial Spectral Algebra

This module defines the Chebyshev averaging operator $K_\rho$ on $C([-1, 1], \mathbb{R})$,
establishes its cosine-coordinate representation and spectral eigenfunction action on second-kind
Chebyshev polynomials $U_m$, and constructs the polynomial averaging and inverse-averaging linear
maps `Approximation.chebyshevAvgPoly` and `Approximation.chebyshevAvgPolyInv` in the $U_m$-basis.

## Main declarations

* `Approximation.chebyshevAvg`: the continuous linear averaging operator
  $(K_\rho f)(y) = \frac{1}{2} \int_{-1}^1
    f(y \cos \rho + u \sin \rho \sqrt{1 - y^2}) \, \mathrm{d}u$
  on `C(Set.Icc (-1 : ℝ) 1, ℝ)`, with `Approximation.chebyshevAvg_apply_cos`,
  `Approximation.chebyshevAvg_zero`, `Approximation.chebyshevAvg_one`, and
  `Approximation.norm_chebyshevAvg_eq_one`.
* `Approximation.chebyshevAvgEig`, `Approximation.chebyshevAvg_toContinuousMapOn_U`: eigenvalues
  $\lambda_m(\rho) = \mathrm{sinc}((m + 1)\rho) / \mathrm{sinc}\,\rho$ on the Chebyshev polynomials
  of the second kind $U_m$.
* `Approximation.chebyshevUCoeff`, `Approximation.poly_eq_sum_U`,
  `Approximation.chebyshevAvgPoly`, `Approximation.chebyshevAvgPolyInv`: expansion of real
  polynomials in $\{U_m\}$, degree preservation, intertwining with `Approximation.chebyshevAvg`,
  and left/right inverse identities for `ρ < π / r`.

## References

* Ludovico Bruni Bruno, Wolfgang Erb, *The Fekete problem in segmental polynomial
  interpolation*, arXiv:2403.09378 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open scoped Polynomial

namespace Approximation

/-! ### 1. The Chebyshev Averaging Operator -/

section AveragingOperator

private lemma chebyshevAvg_arg_mem_Icc (ρ : ℝ) {y u : ℝ}
    (hy : y ∈ Set.Icc (-1 : ℝ) 1) (hu : u ∈ Set.Icc (-1 : ℝ) 1) :
    y * Real.cos ρ + u * Real.sin ρ * Real.sqrt (1 - y ^ 2) ∈ Set.Icc (-1 : ℝ) 1 := by
  have hy_sq : y ^ 2 ≤ 1 := by nlinarith [hy.1, hy.2]
  have hu_sq : u ^ 2 ≤ 1 := by nlinarith [hu.1, hu.2]
  have hy_rem : 0 ≤ 1 - y ^ 2 := sub_nonneg.mpr hy_sq
  have hsqrt_sq : Real.sqrt (1 - y ^ 2) ^ 2 = 1 - y ^ 2 := Real.sq_sqrt hy_rem
  set s : ℝ := Real.sqrt (1 - y ^ 2)
  set z : ℝ := y * Real.cos ρ + u * Real.sin ρ * s
  have hcs : z ^ 2 + (y * Real.sin ρ - u * s * Real.cos ρ) ^ 2 =
      (y ^ 2 + u ^ 2 * s ^ 2) * (Real.cos ρ ^ 2 + Real.sin ρ ^ 2) := by
    dsimp [z]; ring
  have htrig : Real.cos ρ ^ 2 + Real.sin ρ ^ 2 = 1 := Real.cos_sq_add_sin_sq ρ
  have hz_sq : z ^ 2 ≤ 1 := by
    have h1 : z ^ 2 ≤ y ^ 2 + u ^ 2 * (1 - y ^ 2) := by
      rw [← hsqrt_sq]
      nlinarith [sq_nonneg (y * Real.sin ρ - u * s * Real.cos ρ)]
    have h2 : y ^ 2 + u ^ 2 * (1 - y ^ 2) ≤ 1 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hu_sq) hy_rem]
    exact h1.trans h2
  exact ⟨by nlinarith, by nlinarith⟩

/-- The Chebyshev averaging operator $K_\rho : C([-1, 1], \mathbb{R}) \to C([-1, 1], \mathbb{R})$
defined for $y \in [-1, 1]$ by
$K_\rho f(y) = \frac{1}{2} \int_{-1}^1 f(y\cos\rho + u\sin\rho\sqrt{1-y^2})\,\mathrm{d}u$. -/
def chebyshevAvg (ρ : ℝ) : C(Set.Icc (-1 : ℝ) 1, ℝ) →L[ℝ] C(Set.Icc (-1 : ℝ) 1, ℝ) :=
  LinearMap.mkContinuous
    { toFun := fun f ↦
        { toFun := fun y ↦ (1 / 2 : ℝ) * ∫ u in (-1 : ℝ)..1,
            f (Set.projIcc (-1 : ℝ) 1 (by norm_num)
              ((y : ℝ) * Real.cos ρ + u * Real.sin ρ * Real.sqrt (1 - (y : ℝ) ^ 2)))
          continuous_toFun := by
            refine continuous_const.mul ?_
            let F : Set.Icc (-1 : ℝ) 1 → ℝ → ℝ := fun y u ↦
              f (Set.projIcc (-1 : ℝ) 1 (by norm_num)
                ((y : ℝ) * Real.cos ρ + u * Real.sin ρ * Real.sqrt (1 - (y : ℝ) ^ 2)))
            have harg : Continuous fun p : Set.Icc (-1 : ℝ) 1 × ℝ ↦
                Set.projIcc (-1 : ℝ) 1 (by norm_num)
                  ((p.1 : ℝ) * Real.cos ρ + p.2 * Real.sin ρ * Real.sqrt (1 - (p.1 : ℝ) ^ 2)) :=
              continuous_projIcc.comp (by fun_prop)
            have heq : (fun y : Set.Icc (-1 : ℝ) 1 ↦ ∫ u in (-1 : ℝ)..1, F y u) =
                fun y : Set.Icc (-1 : ℝ) 1 ↦ ∫ u in Set.Icc (-1 : ℝ) 1, F y u := by
              ext y
              rw [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
                MeasureTheory.setIntegral_congr_set MeasureTheory.Ioc_ae_eq_Icc]
            change Continuous fun y : Set.Icc (-1 : ℝ) 1 ↦ ∫ u in (-1 : ℝ)..1, F y u
            rw [heq]
            exact continuous_parametric_integral_of_continuous (f := F)
              (by exact f.continuous.comp harg) isCompact_Icc }
      map_add' := fun f g ↦ by
        ext y
        have harg : Continuous fun u : ℝ ↦
            Set.projIcc (-1 : ℝ) 1 (by norm_num)
              ((y : ℝ) * Real.cos ρ + u * Real.sin ρ * Real.sqrt (1 - (y : ℝ) ^ 2)) :=
          continuous_projIcc.comp (by fun_prop)
        have hf : IntervalIntegrable (fun u ↦ f (Set.projIcc (-1 : ℝ) 1 (by norm_num)
            ((y : ℝ) * Real.cos ρ + u * Real.sin ρ * Real.sqrt (1 - (y : ℝ) ^ 2))))
            MeasureTheory.volume (-1) 1 :=
          (f.continuous.comp harg).intervalIntegrable _ _
        have hg : IntervalIntegrable (fun u ↦ g (Set.projIcc (-1 : ℝ) 1 (by norm_num)
            ((y : ℝ) * Real.cos ρ + u * Real.sin ρ * Real.sqrt (1 - (y : ℝ) ^ 2))))
            MeasureTheory.volume (-1) 1 :=
          (g.continuous.comp harg).intervalIntegrable _ _
        simp only [ContinuousMap.coe_mk, add_apply]
        rw [intervalIntegral.integral_add hf hg, mul_add]
      map_smul' := fun c f ↦ by
        ext y
        simp only [ContinuousMap.coe_mk, RingHom.id_apply, smul_apply, smul_eq_mul]
        rw [intervalIntegral.integral_const_mul]
        ring }
    1
    fun f ↦ by
      rw [one_mul]
      refine (ContinuousMap.norm_le _ (norm_nonneg f)).mpr fun y ↦ ?_
      have hint_norm : ‖∫ u in (-1 : ℝ)..1,
          f (Set.projIcc (-1 : ℝ) 1 (by norm_num)
            ((y : ℝ) * Real.cos ρ + u * Real.sin ρ * Real.sqrt (1 - (y : ℝ) ^ 2)))‖ ≤
          ‖f‖ * |(1 : ℝ) - (-1 : ℝ)| :=
        intervalIntegral.norm_integral_le_of_norm_le_const fun u _ ↦
          ContinuousMap.norm_coe_le_norm f _
      have hab : |(1 : ℝ) - (-1 : ℝ)| = 2 := by norm_num
      rw [hab] at hint_norm
      change ‖(1 / 2 : ℝ) * ∫ u in (-1 : ℝ)..1,
          f (Set.projIcc (-1 : ℝ) 1 (by norm_num)
            ((y : ℝ) * Real.cos ρ + u * Real.sin ρ * Real.sqrt (1 - (y : ℝ) ^ 2)))‖ ≤ ‖f‖
      rw [norm_mul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      linarith

/-- Definitional formula for `Approximation.chebyshevAvg`. -/
theorem chebyshevAvg_def (ρ : ℝ) (f : C(Set.Icc (-1 : ℝ) 1, ℝ)) (y : Set.Icc (-1 : ℝ) 1) :
    chebyshevAvg ρ f y = (1 / 2 : ℝ) * ∫ u in (-1 : ℝ)..1,
      f (Set.projIcc (-1 : ℝ) 1 (by norm_num)
        ((y : ℝ) * Real.cos ρ + u * Real.sin ρ * Real.sqrt (1 - (y : ℝ) ^ 2))) := rfl

/-- Pointwise evaluation formula for `Approximation.chebyshevAvg`. -/
@[simp, grind =]
theorem chebyshevAvg_apply (ρ : ℝ) (f : C(Set.Icc (-1 : ℝ) 1, ℝ)) (y : Set.Icc (-1 : ℝ) 1) :
    chebyshevAvg ρ f y = (1 / 2 : ℝ) * ∫ u in (-1 : ℝ)..1,
      f (Set.projIcc (-1 : ℝ) 1 (by norm_num)
        ((y : ℝ) * Real.cos ρ + u * Real.sin ρ * Real.sqrt (1 - (y : ℝ) ^ 2))) := rfl

/-- Evaluation of `Approximation.chebyshevAvg` using any global function `g : ℝ → ℝ` agreeing
with `f` on `Set.Icc (-1 : ℝ) 1`. -/
theorem chebyshevAvg_apply_eq_of_eqOn (ρ : ℝ) {f : C(Set.Icc (-1 : ℝ) 1, ℝ)} {g : ℝ → ℝ}
    (hg : ∀ x, ∀ hx : x ∈ Set.Icc (-1 : ℝ) 1, g x = f ⟨x, hx⟩) (y : Set.Icc (-1 : ℝ) 1) :
    chebyshevAvg ρ f y = (1 / 2 : ℝ) * ∫ u in (-1 : ℝ)..1,
      g ((y : ℝ) * Real.cos ρ + u * Real.sin ρ * Real.sqrt (1 - (y : ℝ) ^ 2)) := by
  rw [chebyshevAvg_apply]
  congr 1
  refine intervalIntegral.integral_congr fun u hu ↦ ?_
  rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hu
  have hmem := chebyshevAvg_arg_mem_Icc ρ y.property hu
  rw [Set.projIcc_of_mem _ hmem, hg _ hmem]

/-- At `ρ = 0`, `Approximation.chebyshevAvg` is the identity operator. -/
@[simp, grind =]
theorem chebyshevAvg_zero (f : C(Set.Icc (-1 : ℝ) 1, ℝ)) : chebyshevAvg 0 f = f := by
  ext y
  rw [chebyshevAvg_apply]
  simp only [Real.cos_zero, mul_one, Real.sin_zero, mul_zero, zero_mul, add_zero,
    Set.projIcc_of_mem _ y.property, Subtype.coe_eta, intervalIntegral.integral_const,
      sub_neg_eq_add,
    one_add_one_eq_two, smul_eq_mul]
  ring

/-- `Approximation.chebyshevAvg` fixes the constant function `1`. -/
@[simp, grind =]
theorem chebyshevAvg_one (ρ : ℝ) : chebyshevAvg ρ 1 = 1 := by
  ext y
  rw [chebyshevAvg_apply]
  simp only [one_apply, intervalIntegral.integral_const, sub_neg_eq_add,
    one_add_one_eq_two, smul_eq_mul, mul_one]
  norm_num

/-- The operator norm of `Approximation.chebyshevAvg ρ` is at most `1`. -/
theorem norm_chebyshevAvg_le_one (ρ : ℝ) : ‖chebyshevAvg ρ‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- The operator norm of `Approximation.chebyshevAvg ρ` equals `1`. -/
@[simp, grind =]
theorem norm_chebyshevAvg_eq_one (ρ : ℝ) : ‖chebyshevAvg ρ‖ = 1 := by
  refine le_antisymm (norm_chebyshevAvg_le_one ρ) ?_
  have h1 : ‖(1 : C(Set.Icc (-1 : ℝ) 1, ℝ))‖ = 1 := by
    refine le_antisymm ((ContinuousMap.norm_le _ zero_le_one).mpr fun _ ↦ by simp) ?_
    simpa [Real.norm_eq_abs] using
      ContinuousMap.norm_coe_le_norm (1 : C(Set.Icc (-1 : ℝ) 1, ℝ)) ⟨0, by norm_num⟩
  calc (1 : ℝ) = ‖chebyshevAvg ρ 1‖ := by rw [chebyshevAvg_one, h1]
    _ ≤ ‖chebyshevAvg ρ‖ * ‖(1 : C(Set.Icc (-1 : ℝ) 1, ℝ))‖ := (chebyshevAvg ρ).le_opNorm 1
    _ = ‖chebyshevAvg ρ‖ := by rw [h1, mul_one]

/-- Cosine-coordinate representation of `Approximation.chebyshevAvg`: for `0 < ρ < π`, `0 < t < π`,
and any `g : ℝ → ℝ` agreeing with `f` on `[-1, 1]`, `(chebyshevAvg ρ f) ⟨cos t, _⟩` equals
`(cos (t - ρ) - cos (t + ρ))⁻¹ * ∫ x in cos (t + ρ)..cos (t - ρ), g x`. -/
theorem chebyshevAvg_apply_cos {ρ t : ℝ} (hρ0 : 0 < ρ) (hρpi : ρ < Real.pi)
    (ht0 : 0 < t) (htpi : t < Real.pi) (f : C(Set.Icc (-1 : ℝ) 1, ℝ)) {g : ℝ → ℝ}
    (hg : ∀ x, ∀ hx : x ∈ Set.Icc (-1 : ℝ) 1, g x = f ⟨x, hx⟩) :
    chebyshevAvg ρ f ⟨Real.cos t, Real.cos_mem_Icc t⟩ =
      (Real.cos (t - ρ) - Real.cos (t + ρ))⁻¹ *
        ∫ x in Real.cos (t + ρ)..Real.cos (t - ρ), g x := by
  have hsin_t_pos : 0 < Real.sin t := Real.sin_pos_of_pos_of_lt_pi ht0 htpi
  have hsin_ρ_pos : 0 < Real.sin ρ := Real.sin_pos_of_pos_of_lt_pi hρ0 hρpi
  have hsqrt : Real.sqrt (1 - Real.cos t ^ 2) = Real.sin t := by
    rw [← Real.sin_sq t, Real.sqrt_sq hsin_t_pos.le]
  have hsub_cos : Real.cos (t - ρ) - Real.cos (t + ρ) = 2 * Real.sin t * Real.sin ρ := by
    rw [Real.cos_sub, Real.cos_add]; ring
  have hc_ne : Real.sin ρ * Real.sin t ≠ 0 := (mul_pos hsin_ρ_pos hsin_t_pos).ne'
  rw [chebyshevAvg_apply]
  have hcomp :
      (∫ u in (-1 : ℝ)..1,
          f (Set.projIcc (-1 : ℝ) 1 (by norm_num)
            (Real.cos t * Real.cos ρ + u * Real.sin ρ * Real.sqrt (1 - Real.cos t ^ 2)))) =
        (Real.sin ρ * Real.sin t)⁻¹ *
          ∫ x in Real.cos (t + ρ)..Real.cos (t - ρ),
            f (Set.projIcc (-1 : ℝ) 1 (by norm_num) x) := by
    have hfun : (fun u : ℝ ↦ f (Set.projIcc (-1 : ℝ) 1 (by norm_num)
          (Real.cos t * Real.cos ρ + u * Real.sin ρ * Real.sqrt (1 - Real.cos t ^ 2)))) =
        fun u : ℝ ↦ (fun x : ℝ ↦ f (Set.projIcc (-1 : ℝ) 1 (by norm_num) x))
          (Real.cos t * Real.cos ρ + (Real.sin ρ * Real.sin t) * u) := by
      ext u
      rw [hsqrt]
      congr 2
      ring
    have hcomp_eq := intervalIntegral.integral_comp_add_mul
      (a := (-1 : ℝ)) (b := (1 : ℝ))
      (fun x : ℝ ↦ f (Set.projIcc (-1 : ℝ) 1 (by norm_num) x)) hc_ne (Real.cos t * Real.cos ρ)
    rw [hfun]
    rw [hcomp_eq, smul_eq_mul]
    have ha : Real.cos t * Real.cos ρ + Real.sin ρ * Real.sin t * (-1) = Real.cos (t + ρ) := by
      rw [Real.cos_add]; ring
    have hb : Real.cos t * Real.cos ρ + Real.sin ρ * Real.sin t * 1 = Real.cos (t - ρ) := by
      rw [Real.cos_sub]; ring
    rw [ha, hb]
  have hcongr : (∫ x in Real.cos (t + ρ)..Real.cos (t - ρ),
        f (Set.projIcc (-1 : ℝ) 1 (by norm_num) x)) =
      ∫ x in Real.cos (t + ρ)..Real.cos (t - ρ), g x := by
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    have hsub_uIcc : Set.uIcc (Real.cos (t + ρ)) (Real.cos (t - ρ)) ⊆ Set.Icc (-1 : ℝ) 1 :=
      Set.uIcc_subset_Icc (Real.cos_mem_Icc _) (Real.cos_mem_Icc _)
    have hx_mem := hsub_uIcc hx
    rw [Set.projIcc_of_mem _ hx_mem, hg x hx_mem]
  rw [hcomp, hcongr, hsub_cos, ← mul_assoc]
  congr 1
  field_simp [hsin_t_pos.ne', hsin_ρ_pos.ne']

end AveragingOperator

/-! ### 2. Spectral Decomposition on Second-Kind Chebyshev Polynomials -/

section SpectralDecomposition

/-- The eigenvalue of `Approximation.chebyshevAvg ρ` on the `m`-th second-kind Chebyshev
polynomial `U_m`: $\lambda_m(\rho) = \mathrm{sinc}((m + 1)\rho) / \mathrm{sinc}\,\rho$. -/
def chebyshevAvgEig (ρ : ℝ) (m : ℕ) : ℝ :=
  Real.sinc (((m : ℝ) + 1) * ρ) / Real.sinc ρ

/-- Definitional formula for `Approximation.chebyshevAvgEig`. -/
theorem chebyshevAvgEig_def (ρ : ℝ) (m : ℕ) :
    chebyshevAvgEig ρ m = Real.sinc (((m : ℝ) + 1) * ρ) / Real.sinc ρ := rfl

/-- At `ρ = 0`, every eigenvalue `Approximation.chebyshevAvgEig 0 m` equals `1`. -/
@[simp, grind =]
theorem chebyshevAvgEig_zero (m : ℕ) : chebyshevAvgEig 0 m = 1 := by
  simp [chebyshevAvgEig]

/-- Trigonometric ratio formula for `Approximation.chebyshevAvgEig` when `0 < ρ < π`. -/
theorem chebyshevAvgEig_eq_div {ρ : ℝ} (hρ0 : 0 < ρ) (hρpi : ρ < Real.pi) (m : ℕ) :
    chebyshevAvgEig ρ m = Real.sin (((m : ℝ) + 1) * ρ) / (((m : ℝ) + 1) * Real.sin ρ) := by
  have hmρ_ne : ((m : ℝ) + 1) * ρ ≠ 0 := mul_ne_zero (by positivity) hρ0.ne'
  have hsin_ne : Real.sin ρ ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi hρ0 hρpi).ne'
  rw [chebyshevAvgEig, Real.sinc_of_ne_zero hmρ_ne, Real.sinc_of_ne_zero hρ0.ne']
  field_simp [hρ0.ne', hsin_ne]

/-- Positivity of `Approximation.chebyshevAvgEig ρ m` when `0 ≤ ρ < π` and `(m + 1) * ρ < π`. -/
theorem chebyshevAvgEig_pos {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρpi : ρ < Real.pi) {m : ℕ}
    (hm : ((m : ℝ) + 1) * ρ < Real.pi) : 0 < chebyshevAvgEig ρ m := by
  have hsinc_den : 0 < Real.sinc ρ := Real.sinc_pos (abs_lt.mpr ⟨by linarith [Real.pi_pos], hρpi⟩)
  have hnonneg : 0 ≤ ((m : ℝ) + 1) * ρ := mul_nonneg (by positivity) hρ0
  have hsinc_num : 0 < Real.sinc (((m : ℝ) + 1) * ρ) :=
    Real.sinc_pos (abs_lt.mpr ⟨by linarith [Real.pi_pos], hm⟩)
  exact div_pos hsinc_num hsinc_den

private lemma eq_of_eqOn_Ioo {F G : C(Set.Icc (-1 : ℝ) 1, ℝ)}
    (h : ∀ x : ℝ, ∀ hx : x ∈ Set.Ioo (-1 : ℝ) 1,
      F ⟨x, Set.Ioo_subset_Icc_self hx⟩ = G ⟨x, Set.Ioo_subset_Icc_self hx⟩) : F = G := by
  let F' : ℝ → ℝ := fun x ↦ F (Set.projIcc (-1 : ℝ) 1 (by norm_num) x)
  let G' : ℝ → ℝ := fun x ↦ G (Set.projIcc (-1 : ℝ) 1 (by norm_num) x)
  have hEq : Set.EqOn F' G' (Set.Ioo (-1 : ℝ) 1) := by
    intro x hx
    dsimp [F', G']
    rw [Set.projIcc_of_mem _ (Set.Ioo_subset_Icc_self hx)]
    exact h x hx
  have hcl : Set.EqOn F' G' (Set.Icc (-1 : ℝ) 1) := by
    rw [← closure_Ioo (by norm_num : (-1 : ℝ) ≠ 1)]
    exact hEq.closure (F.continuous.comp continuous_projIcc) (G.continuous.comp continuous_projIcc)
  ext y
  have hy := hcl y.property
  dsimp [F', G'] at hy
  rwa [Set.projIcc_of_mem _ y.property] at hy

/-- Spectral eigenfunction identity: for `0 ≤ ρ < π` and `m : ℕ`, `Approximation.chebyshevAvg ρ`
acts on the second-kind Chebyshev polynomial `U_m` by scalar multiplication by
`Approximation.chebyshevAvgEig ρ m`. -/
theorem chebyshevAvg_toContinuousMapOn_U {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρpi : ρ < Real.pi) (m : ℕ) :
    chebyshevAvg ρ ((Polynomial.Chebyshev.U ℝ (m : ℤ)).toContinuousMapOn (Set.Icc (-1 : ℝ) 1)) =
      chebyshevAvgEig ρ m •
        (Polynomial.Chebyshev.U ℝ (m : ℤ)).toContinuousMapOn (Set.Icc (-1 : ℝ) 1) := by
  rcases hρ0.eq_or_lt with rfl | hρpos
  · simp
  refine eq_of_eqOn_Ioo fun x hx ↦ ?_
  set t : ℝ := Real.arccos x
  have ht0 : 0 < t := Real.arccos_pos.mpr hx.2
  have htpi : t < Real.pi := Real.arccos_lt_pi.mpr hx.1
  have hcos : Real.cos t = x := Real.cos_arccos hx.1.le hx.2.le
  have hsin_t_pos : 0 < Real.sin t := Real.sin_pos_of_pos_of_lt_pi ht0 htpi
  have hsin_ρ_pos : 0 < Real.sin ρ := Real.sin_pos_of_pos_of_lt_pi hρpos hρpi
  have hsub_ne : (⟨x, Set.Ioo_subset_Icc_self hx⟩ : Set.Icc (-1 : ℝ) 1) =
      ⟨Real.cos t, Real.cos_mem_Icc t⟩ := Subtype.ext hcos.symm
  rw [hsub_ne, chebyshevAvg_apply_cos hρpos hρpi ht0 htpi _
    (g := (Polynomial.Chebyshev.U ℝ (m : ℤ)).eval) (fun _ _ ↦ rfl)]
  have hm1_ne : ((m : ℝ) + 1) ≠ 0 := by positivity
  have hftc : ∀ u : ℝ,
      HasDerivAt (fun y : ℝ ↦ (Polynomial.Chebyshev.T ℝ ((m : ℤ) + 1)).eval y / ((m : ℝ) + 1))
        ((Polynomial.Chebyshev.U ℝ (m : ℤ)).eval u) u := fun u ↦ by
    have hd := (Polynomial.Chebyshev.T ℝ ((m : ℤ) + 1)).hasDerivAt u
    have hTder : Polynomial.derivative (Polynomial.Chebyshev.T ℝ ((m : ℤ) + 1)) =
        Polynomial.C ((m : ℝ) + 1) * Polynomial.Chebyshev.U ℝ (m : ℤ) := by
      rw [Polynomial.Chebyshev.T_derivative_eq_U]
      simp [Polynomial.C_add]
    rw [hTder, Polynomial.eval_mul, Polynomial.eval_C] at hd
    convert hd.div_const ((m : ℝ) + 1) using 1
    field_simp [hm1_ne]
  have hint :
      ∫ u in Real.cos (t + ρ)..Real.cos (t - ρ), (Polynomial.Chebyshev.U ℝ (m : ℤ)).eval u =
        ((Polynomial.Chebyshev.T ℝ ((m : ℤ) + 1)).eval (Real.cos (t - ρ)) -
          (Polynomial.Chebyshev.T ℝ ((m : ℤ) + 1)).eval (Real.cos (t + ρ))) / ((m : ℝ) + 1) := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ ↦ hftc u)
      ((Polynomial.Chebyshev.U ℝ (m : ℤ)).continuous.intervalIntegrable _ _)]
    ring
  rw [hint]
  have hT_sub : (Polynomial.Chebyshev.T ℝ ((m : ℤ) + 1)).eval (Real.cos (t - ρ)) =
      Real.cos (((m : ℝ) + 1) * (t - ρ)) := by
    simp [Polynomial.Chebyshev.T_real_cos]
  have hT_add : (Polynomial.Chebyshev.T ℝ ((m : ℤ) + 1)).eval (Real.cos (t + ρ)) =
      Real.cos (((m : ℝ) + 1) * (t + ρ)) := by
    simp [Polynomial.Chebyshev.T_real_cos]
  have hnum : Real.cos (((m : ℝ) + 1) * (t - ρ)) - Real.cos (((m : ℝ) + 1) * (t + ρ)) =
      2 * Real.sin (((m : ℝ) + 1) * t) * Real.sin (((m : ℝ) + 1) * ρ) := by
    have h1 : ((m : ℝ) + 1) * (t - ρ) = ((m : ℝ) + 1) * t - ((m : ℝ) + 1) * ρ := by ring
    have h2 : ((m : ℝ) + 1) * (t + ρ) = ((m : ℝ) + 1) * t + ((m : ℝ) + 1) * ρ := by ring
    rw [h1, h2, Real.cos_sub, Real.cos_add]
    ring
  have hden : Real.cos (t - ρ) - Real.cos (t + ρ) = 2 * Real.sin t * Real.sin ρ := by
    rw [Real.cos_sub, Real.cos_add]; ring
  have hU_eval : (Polynomial.Chebyshev.U ℝ (m : ℤ)).eval (Real.cos t) =
      Real.sin (((m : ℝ) + 1) * t) / Real.sin t :=
    PaperLib.Polynomial.Chebyshev.U_real_cos_eq_div hsin_t_pos.ne' m
  rw [hT_sub, hT_add, hnum, hden]
  simp only [smul_apply, smul_eq_mul, Polynomial.toContinuousMapOn_apply,
    Polynomial.toContinuousMap_apply]
  rw [chebyshevAvgEig_eq_div hρpos hρpi m, hU_eval]
  field_simp [hsin_t_pos.ne', hsin_ρ_pos.ne', hm1_ne]

end SpectralDecomposition

/-! ### 3. Chebyshev-II Expansion and Polynomial Averaging / Inverse Operators -/

section PolynomialOperators

/-- Unnormalized Chebyshev-II expansion coefficient of `P : ℝ[X]` with respect to `U_m`:
`chebyshevUCoeff P m = PaperLib.Polynomial.Chebyshev.chebyshevIIBasisCoeff P m *
PaperLib.Polynomial.Chebyshev.chebyshevIINormCoeff ℝ m`. -/
noncomputable def chebyshevUCoeff (P : ℝ[X]) (m : ℕ) : ℝ :=
  PaperLib.Polynomial.Chebyshev.chebyshevIIBasisCoeff P m *
    PaperLib.Polynomial.Chebyshev.chebyshevIINormCoeff ℝ m

/-- Definitional formula for `Approximation.chebyshevUCoeff`. -/
theorem chebyshevUCoeff_def (P : ℝ[X]) (m : ℕ) :
    chebyshevUCoeff P m =
      PaperLib.Polynomial.Chebyshev.chebyshevIIBasisCoeff P m *
        PaperLib.Polynomial.Chebyshev.chebyshevIINormCoeff ℝ m := rfl

/-- The Chebyshev-II expansion coefficients of `0` vanish. -/
@[simp, grind =]
theorem chebyshevUCoeff_zero (m : ℕ) : chebyshevUCoeff 0 m = 0 := by
  have h0 : PaperLib.Polynomial.Chebyshev.chebyshevIIBasisCoeff 0 m = 0 := by
    have h := PaperLib.Polynomial.Chebyshev.chebyshevIIBasisCoeff_C_mul 0 0 m
    simpa using h
  simp [chebyshevUCoeff_def, h0]

/-- Additivity of `Approximation.chebyshevUCoeff`. -/
theorem chebyshevUCoeff_add (P Q : ℝ[X]) (m : ℕ) :
    chebyshevUCoeff (P + Q) m = chebyshevUCoeff P m + chebyshevUCoeff Q m := by
  rw [chebyshevUCoeff_def, chebyshevUCoeff_def, chebyshevUCoeff_def,
    PaperLib.Polynomial.Chebyshev.chebyshevIIBasisCoeff_add, add_mul]

/-- Scalar multiplicativity of `Approximation.chebyshevUCoeff` under `Polynomial.C c * P`. -/
theorem chebyshevUCoeff_C_mul (c : ℝ) (P : ℝ[X]) (m : ℕ) :
    chebyshevUCoeff (Polynomial.C c * P) m = c * chebyshevUCoeff P m := by
  rw [chebyshevUCoeff_def, chebyshevUCoeff_def,
    PaperLib.Polynomial.Chebyshev.chebyshevIIBasisCoeff_C_mul, mul_assoc]

/-- Scalar multiplicativity of `Approximation.chebyshevUCoeff`. -/
theorem chebyshevUCoeff_smul (c : ℝ) (P : ℝ[X]) (m : ℕ) :
    chebyshevUCoeff (c • P) m = c * chebyshevUCoeff P m := by
  rw [Polynomial.smul_eq_C_mul, chebyshevUCoeff_C_mul]

/-- `Approximation.chebyshevUCoeff P m` vanishes for `m > P.natDegree`. -/
theorem chebyshevUCoeff_of_natDegree_lt {P : ℝ[X]} {m : ℕ} (hm : P.natDegree < m) :
    chebyshevUCoeff P m = 0 := by
  rw [chebyshevUCoeff_def,
    PaperLib.Polynomial.Chebyshev.chebyshevIIBasisCoeff_of_natDegree_lt hm, zero_mul]

/-- Kronecker-delta property of `Approximation.chebyshevUCoeff` on `U_n`. -/
@[simp, grind =]
theorem chebyshevUCoeff_U (n m : ℕ) :
    chebyshevUCoeff (Polynomial.Chebyshev.U ℝ (n : ℤ)) m = if n = m then 1 else 0 := by
  have hc_ne : PaperLib.Polynomial.Chebyshev.chebyshevIINormCoeff ℝ n ≠ 0 :=
    PaperLib.Polynomial.Chebyshev.chebyshevIINormCoeff_ne_zero ℝ n
  have hU_eq : Polynomial.Chebyshev.U ℝ (n : ℤ) =
      Polynomial.C (PaperLib.Polynomial.Chebyshev.chebyshevIINormCoeff ℝ n)⁻¹ *
        PaperLib.Polynomial.Chebyshev.normalizedU ℝ n := by
    rw [PaperLib.Polynomial.Chebyshev.normalizedU_def, ← mul_assoc, ← Polynomial.C_mul,
      inv_mul_cancel₀ hc_ne, Polynomial.C_1, one_mul]
  rw [chebyshevUCoeff_def, hU_eq, PaperLib.Polynomial.Chebyshev.chebyshevIIBasisCoeff_C_mul,
    PaperLib.Polynomial.Chebyshev.chebyshevIIBasisCoeff_normalizedU]
  split_ifs with h
  · subst h; rw [mul_one, inv_mul_cancel₀ hc_ne]
  · simp

/-- Expansion of any real polynomial `P` of degree at most `n` in the Chebyshev-II basis `U_m`. -/
theorem poly_eq_sum_U {P : ℝ[X]} {n : ℕ} (hdeg : P.natDegree ≤ n) :
    P = ∑ m ∈ Finset.range (n + 1),
      Polynomial.C (chebyshevUCoeff P m) * Polynomial.Chebyshev.U ℝ (m : ℤ) := by
  conv_lhs => rw [PaperLib.Polynomial.Chebyshev.poly_eq_sum_normalizedU hdeg]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [PaperLib.Polynomial.Chebyshev.normalizedU_def, chebyshevUCoeff_def, Polynomial.C_mul]
  ring

private lemma sum_range_chebyshevUCoeff_eq {P : ℝ[X]} {n : ℕ} (hn : P.natDegree ≤ n)
    (w : ℕ → ℝ) :
    ∑ m ∈ Finset.range (P.natDegree + 1),
        Polynomial.C (w m * chebyshevUCoeff P m) * Polynomial.Chebyshev.U ℝ (m : ℤ) =
      ∑ m ∈ Finset.range (n + 1),
        Polynomial.C (w m * chebyshevUCoeff P m) * Polynomial.Chebyshev.U ℝ (m : ℤ) := by
  refine Finset.sum_subset (Finset.range_mono (Nat.add_le_add_right hn 1)) fun m _ hm ↦ ?_
  have hlt : P.natDegree < m := by
    rw [Finset.mem_range, not_lt] at hm
    exact hm
  simp [chebyshevUCoeff_of_natDegree_lt hlt]

private lemma natDegree_chebyshevMultiplier_le (w : ℕ → ℝ) (P : ℝ[X]) :
    (∑ m ∈ Finset.range (P.natDegree + 1),
        Polynomial.C (w m * chebyshevUCoeff P m) * Polynomial.Chebyshev.U ℝ (m : ℤ)).natDegree ≤
      P.natDegree := by
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun m hm ↦ ?_
  have hm_le : m ≤ P.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
  rw [Polynomial.Chebyshev.natDegree_U_natCast]
  exact hm_le

private lemma chebyshevUCoeff_chebyshevMultiplier (w : ℕ → ℝ) (P : ℝ[X]) (k : ℕ) :
    chebyshevUCoeff (∑ m ∈ Finset.range (P.natDegree + 1),
        Polynomial.C (w m * chebyshevUCoeff P m) * Polynomial.Chebyshev.U ℝ (m : ℤ)) k =
      w k * chebyshevUCoeff P k := by
  have hlin : ∀ s : Finset ℕ,
      chebyshevUCoeff (∑ m ∈ s,
          Polynomial.C (w m * chebyshevUCoeff P m) * Polynomial.Chebyshev.U ℝ (m : ℤ)) k =
        ∑ m ∈ s, w m * chebyshevUCoeff P m *
          chebyshevUCoeff (Polynomial.Chebyshev.U ℝ (m : ℤ)) k := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, chebyshevUCoeff_add, chebyshevUCoeff_C_mul, ih,
        Finset.sum_insert ha]
  rw [hlin]
  simp_rw [chebyshevUCoeff_U, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq']
  split_ifs with hk
  · rfl
  · have hgt : P.natDegree < k := by
      rw [Finset.mem_range, not_lt] at hk; exact hk
    rw [chebyshevUCoeff_of_natDegree_lt hgt, mul_zero]

/-- The polynomial Chebyshev-averaging linear operator `ℝ[X] →ₗ[ℝ] ℝ[X]`, scaling each
`U_m`-component by `Approximation.chebyshevAvgEig ρ m`. -/
def chebyshevAvgPoly (ρ : ℝ) : ℝ[X] →ₗ[ℝ] ℝ[X] where
  toFun P := ∑ m ∈ Finset.range (P.natDegree + 1),
    Polynomial.C (chebyshevAvgEig ρ m * chebyshevUCoeff P m) * Polynomial.Chebyshev.U ℝ (m : ℤ)
  map_add' P Q := by
    have hsub : ∀ (R : ℝ[X]) (N : ℕ), R.natDegree ≤ N →
        ∑ m ∈ Finset.range (R.natDegree + 1),
            Polynomial.C (chebyshevAvgEig ρ m * chebyshevUCoeff R m) *
              Polynomial.Chebyshev.U ℝ (m : ℤ) =
          ∑ m ∈ Finset.range (N + 1),
            Polynomial.C (chebyshevAvgEig ρ m * chebyshevUCoeff R m) *
              Polynomial.Chebyshev.U ℝ (m : ℤ) := fun R N hR ↦
      Finset.sum_subset (Finset.range_mono (Nat.add_le_add_right hR 1)) fun m _ hm ↦ by
        rw [Finset.mem_range, not_lt] at hm
        simp [chebyshevUCoeff_of_natDegree_lt hm]
    set N := max P.natDegree Q.natDegree
    rw [hsub (P + Q) N (Polynomial.natDegree_add_le P Q),
      hsub P N (le_max_left P.natDegree Q.natDegree),
      hsub Q N (le_max_right P.natDegree Q.natDegree), ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [chebyshevUCoeff_add, mul_add, Polynomial.C_add, add_mul]
  map_smul' c P := by
    have hsub : ∀ (R : ℝ[X]) (N : ℕ), R.natDegree ≤ N →
        ∑ m ∈ Finset.range (R.natDegree + 1),
            Polynomial.C (chebyshevAvgEig ρ m * chebyshevUCoeff R m) *
              Polynomial.Chebyshev.U ℝ (m : ℤ) =
          ∑ m ∈ Finset.range (N + 1),
            Polynomial.C (chebyshevAvgEig ρ m * chebyshevUCoeff R m) *
              Polynomial.Chebyshev.U ℝ (m : ℤ) := fun R N hR ↦
      Finset.sum_subset (Finset.range_mono (Nat.add_le_add_right hR 1)) fun m _ hm ↦ by
        rw [Finset.mem_range, not_lt] at hm
        simp [chebyshevUCoeff_of_natDegree_lt hm]
    set N := max (c • P).natDegree P.natDegree
    rw [RingHom.id_apply, hsub (c • P) N (le_max_left _ _),
      hsub P N (le_max_right _ _), Finset.smul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [chebyshevUCoeff_smul, Polynomial.smul_eq_C_mul, ← mul_assoc, ← mul_assoc,
      ← Polynomial.C_mul]
    congr 2
    ring

/-- The formal polynomial inverse-averaging linear operator `ℝ[X] →ₗ[ℝ] ℝ[X]`, scaling each
`U_m`-component by `(Approximation.chebyshevAvgEig ρ m)⁻¹`. -/
def chebyshevAvgPolyInv (ρ : ℝ) : ℝ[X] →ₗ[ℝ] ℝ[X] where
  toFun P := ∑ m ∈ Finset.range (P.natDegree + 1),
    Polynomial.C ((chebyshevAvgEig ρ m)⁻¹ * chebyshevUCoeff P m) *
      Polynomial.Chebyshev.U ℝ (m : ℤ)
  map_add' P Q := by
    have hsub : ∀ (R : ℝ[X]) (N : ℕ), R.natDegree ≤ N →
        ∑ m ∈ Finset.range (R.natDegree + 1),
            Polynomial.C ((chebyshevAvgEig ρ m)⁻¹ * chebyshevUCoeff R m) *
              Polynomial.Chebyshev.U ℝ (m : ℤ) =
          ∑ m ∈ Finset.range (N + 1),
            Polynomial.C ((chebyshevAvgEig ρ m)⁻¹ * chebyshevUCoeff R m) *
              Polynomial.Chebyshev.U ℝ (m : ℤ) := fun R N hR ↦
      Finset.sum_subset (Finset.range_mono (Nat.add_le_add_right hR 1)) fun m _ hm ↦ by
        rw [Finset.mem_range, not_lt] at hm
        simp [chebyshevUCoeff_of_natDegree_lt hm]
    set N := max P.natDegree Q.natDegree
    rw [hsub (P + Q) N (Polynomial.natDegree_add_le P Q),
      hsub P N (le_max_left P.natDegree Q.natDegree),
      hsub Q N (le_max_right P.natDegree Q.natDegree), ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [chebyshevUCoeff_add, mul_add, Polynomial.C_add, add_mul]
  map_smul' c P := by
    have hsub : ∀ (R : ℝ[X]) (N : ℕ), R.natDegree ≤ N →
        ∑ m ∈ Finset.range (R.natDegree + 1),
            Polynomial.C ((chebyshevAvgEig ρ m)⁻¹ * chebyshevUCoeff R m) *
              Polynomial.Chebyshev.U ℝ (m : ℤ) =
          ∑ m ∈ Finset.range (N + 1),
            Polynomial.C ((chebyshevAvgEig ρ m)⁻¹ * chebyshevUCoeff R m) *
              Polynomial.Chebyshev.U ℝ (m : ℤ) := fun R N hR ↦
      Finset.sum_subset (Finset.range_mono (Nat.add_le_add_right hR 1)) fun m _ hm ↦ by
        rw [Finset.mem_range, not_lt] at hm
        simp [chebyshevUCoeff_of_natDegree_lt hm]
    set N := max (c • P).natDegree P.natDegree
    rw [RingHom.id_apply, hsub (c • P) N (le_max_left _ _),
      hsub P N (le_max_right _ _), Finset.smul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [chebyshevUCoeff_smul, Polynomial.smul_eq_C_mul, ← mul_assoc, ← mul_assoc,
      ← Polynomial.C_mul]
    congr 2
    ring

/-- Definitional sum formula for `Approximation.chebyshevAvgPoly`. -/
theorem chebyshevAvgPoly_def (ρ : ℝ) (P : ℝ[X]) :
    chebyshevAvgPoly ρ P = ∑ m ∈ Finset.range (P.natDegree + 1),
      Polynomial.C (chebyshevAvgEig ρ m * chebyshevUCoeff P m) *
        Polynomial.Chebyshev.U ℝ (m : ℤ) := rfl

/-- Definitional sum formula for `Approximation.chebyshevAvgPolyInv`. -/
theorem chebyshevAvgPolyInv_def (ρ : ℝ) (P : ℝ[X]) :
    chebyshevAvgPolyInv ρ P = ∑ m ∈ Finset.range (P.natDegree + 1),
      Polynomial.C ((chebyshevAvgEig ρ m)⁻¹ * chebyshevUCoeff P m) *
        Polynomial.Chebyshev.U ℝ (m : ℤ) := rfl

/-- `Approximation.chebyshevAvgPoly ρ 0 = 0`. -/
@[simp, grind =]
theorem chebyshevAvgPoly_zero (ρ : ℝ) : chebyshevAvgPoly ρ 0 = 0 :=
  (chebyshevAvgPoly ρ).map_zero

/-- `Approximation.chebyshevAvgPolyInv ρ 0 = 0`. -/
@[simp, grind =]
theorem chebyshevAvgPolyInv_zero (ρ : ℝ) : chebyshevAvgPolyInv ρ 0 = 0 :=
  (chebyshevAvgPolyInv ρ).map_zero

/-- At `ρ = 0`, `Approximation.chebyshevAvgPoly 0` is the identity on `ℝ[X]`. -/
@[simp, grind =]
theorem chebyshevAvgPoly_zero_left (P : ℝ[X]) : chebyshevAvgPoly 0 P = P := by
  rw [chebyshevAvgPoly_def]
  simp_rw [chebyshevAvgEig_zero, one_mul]
  exact (poly_eq_sum_U (le_rfl : P.natDegree ≤ P.natDegree)).symm

/-- At `ρ = 0`, `Approximation.chebyshevAvgPolyInv 0` is the identity on `ℝ[X]`. -/
@[simp, grind =]
theorem chebyshevAvgPolyInv_zero_left (P : ℝ[X]) : chebyshevAvgPolyInv 0 P = P := by
  rw [chebyshevAvgPolyInv_def]
  simp_rw [chebyshevAvgEig_zero, inv_one, one_mul]
  exact (poly_eq_sum_U (le_rfl : P.natDegree ≤ P.natDegree)).symm

/-- Expansion of `Approximation.chebyshevAvgPoly ρ P` up to any degree bound `n ≥ P.natDegree`. -/
theorem chebyshevAvgPoly_eq_sum_of_natDegree_le (ρ : ℝ) {P : ℝ[X]} {n : ℕ} (hn : P.natDegree ≤ n) :
    chebyshevAvgPoly ρ P = ∑ m ∈ Finset.range (n + 1),
      Polynomial.C (chebyshevAvgEig ρ m * chebyshevUCoeff P m) *
        Polynomial.Chebyshev.U ℝ (m : ℤ) :=
  sum_range_chebyshevUCoeff_eq hn (chebyshevAvgEig ρ)

/-- Expansion of `Approximation.chebyshevAvgPolyInv ρ P` up to any degree bound `n ≥ P.natDegree`.
-/
theorem chebyshevAvgPolyInv_eq_sum_of_natDegree_le (ρ : ℝ) {P : ℝ[X]} {n : ℕ}
    (hn : P.natDegree ≤ n) :
    chebyshevAvgPolyInv ρ P = ∑ m ∈ Finset.range (n + 1),
      Polynomial.C ((chebyshevAvgEig ρ m)⁻¹ * chebyshevUCoeff P m) *
        Polynomial.Chebyshev.U ℝ (m : ℤ) :=
  sum_range_chebyshevUCoeff_eq hn (fun m ↦ (chebyshevAvgEig ρ m)⁻¹)

/-- Action of `Approximation.chebyshevAvgPoly` on `U_m`. -/
@[simp, grind =]
theorem chebyshevAvgPoly_U (ρ : ℝ) (m : ℕ) :
    chebyshevAvgPoly ρ (Polynomial.Chebyshev.U ℝ (m : ℤ)) =
      Polynomial.C (chebyshevAvgEig ρ m) * Polynomial.Chebyshev.U ℝ (m : ℤ) := by
  rw [chebyshevAvgPoly_eq_sum_of_natDegree_le ρ
    (le_of_eq (Polynomial.Chebyshev.natDegree_U_natCast ℝ m))]
  rw [Finset.sum_eq_single m]
  · simp
  · intro k _ hkm; simp [Ne.symm hkm]
  · intro hm; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self m)) hm

/-- Action of `Approximation.chebyshevAvgPolyInv` on `U_m`. -/
@[simp, grind =]
theorem chebyshevAvgPolyInv_U (ρ : ℝ) (m : ℕ) :
    chebyshevAvgPolyInv ρ (Polynomial.Chebyshev.U ℝ (m : ℤ)) =
      Polynomial.C (chebyshevAvgEig ρ m)⁻¹ * Polynomial.Chebyshev.U ℝ (m : ℤ) := by
  rw [chebyshevAvgPolyInv_eq_sum_of_natDegree_le ρ
    (le_of_eq (Polynomial.Chebyshev.natDegree_U_natCast ℝ m))]
  rw [Finset.sum_eq_single m]
  · simp
  · intro k _ hkm; simp [Ne.symm hkm]
  · intro hm; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self m)) hm

/-- `Approximation.chebyshevAvgPoly` does not increase `natDegree`. -/
theorem natDegree_chebyshevAvgPoly_le (ρ : ℝ) (P : ℝ[X]) :
    (chebyshevAvgPoly ρ P).natDegree ≤ P.natDegree :=
  natDegree_chebyshevMultiplier_le (chebyshevAvgEig ρ) P

/-- `Approximation.chebyshevAvgPolyInv` does not increase `natDegree`. -/
theorem natDegree_chebyshevAvgPolyInv_le (ρ : ℝ) (P : ℝ[X]) :
    (chebyshevAvgPolyInv ρ P).natDegree ≤ P.natDegree :=
  natDegree_chebyshevMultiplier_le (fun m ↦ (chebyshevAvgEig ρ m)⁻¹) P

/-- `Approximation.chebyshevAvgPoly` preserves `Polynomial.degreeLE ℝ n`. -/
theorem chebyshevAvgPoly_mem_degreeLE (ρ : ℝ) {n : ℕ} {P : ℝ[X]}
    (hP : P ∈ Polynomial.degreeLE ℝ n) :
    chebyshevAvgPoly ρ P ∈ Polynomial.degreeLE ℝ n := by
  rw [Polynomial.mem_degreeLE] at hP ⊢
  exact Polynomial.degree_le_natDegree.trans
    (WithBot.coe_le_coe.mpr ((natDegree_chebyshevAvgPoly_le ρ P).trans
      (Polynomial.natDegree_le_of_degree_le hP)))

/-- `Approximation.chebyshevAvgPolyInv` preserves `Polynomial.degreeLE ℝ n`. -/
theorem chebyshevAvgPolyInv_mem_degreeLE (ρ : ℝ) {n : ℕ} {P : ℝ[X]}
    (hP : P ∈ Polynomial.degreeLE ℝ n) :
    chebyshevAvgPolyInv ρ P ∈ Polynomial.degreeLE ℝ n := by
  rw [Polynomial.mem_degreeLE] at hP ⊢
  exact Polynomial.degree_le_natDegree.trans
    (WithBot.coe_le_coe.mpr ((natDegree_chebyshevAvgPolyInv_le ρ P).trans
      (Polynomial.natDegree_le_of_degree_le hP)))

/-- Action of `Approximation.chebyshevAvgPoly` on Chebyshev-II coefficients. -/
@[simp, grind =]
theorem chebyshevUCoeff_chebyshevAvgPoly (ρ : ℝ) (P : ℝ[X]) (m : ℕ) :
    chebyshevUCoeff (chebyshevAvgPoly ρ P) m = chebyshevAvgEig ρ m * chebyshevUCoeff P m :=
  chebyshevUCoeff_chebyshevMultiplier (chebyshevAvgEig ρ) P m

/-- Action of `Approximation.chebyshevAvgPolyInv` on Chebyshev-II coefficients. -/
@[simp, grind =]
theorem chebyshevUCoeff_chebyshevAvgPolyInv (ρ : ℝ) (P : ℝ[X]) (m : ℕ) :
    chebyshevUCoeff (chebyshevAvgPolyInv ρ P) m =
      (chebyshevAvgEig ρ m)⁻¹ * chebyshevUCoeff P m :=
  chebyshevUCoeff_chebyshevMultiplier (fun k ↦ (chebyshevAvgEig ρ k)⁻¹) P m

/-- Intertwining between `Approximation.chebyshevAvg` and `Approximation.chebyshevAvgPoly`:
for `0 ≤ ρ < π` and every polynomial `P : ℝ[X]`,
`chebyshevAvg ρ (P.toContinuousMapOn [-1, 1]) = (chebyshevAvgPoly ρ P).toContinuousMapOn [-1, 1]`.
-/
theorem chebyshevAvg_toContinuousMapOn_poly {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρpi : ρ < Real.pi)
    (P : ℝ[X]) :
    chebyshevAvg ρ (P.toContinuousMapOn (Set.Icc (-1 : ℝ) 1)) =
      (chebyshevAvgPoly ρ P).toContinuousMapOn (Set.Icc (-1 : ℝ) 1) := by
  conv_lhs => rw [poly_eq_sum_U (le_rfl : P.natDegree ≤ P.natDegree)]
  rw [chebyshevAvgPoly_def]
  let φ := Polynomial.toContinuousMapOnAlgHom (Set.Icc (-1 : ℝ) 1)
  change chebyshevAvg ρ (φ (∑ m ∈ Finset.range (P.natDegree + 1),
      Polynomial.C (chebyshevUCoeff P m) * Polynomial.Chebyshev.U ℝ (m : ℤ))) =
    φ (∑ m ∈ Finset.range (P.natDegree + 1),
      Polynomial.C (chebyshevAvgEig ρ m * chebyshevUCoeff P m) *
        Polynomial.Chebyshev.U ℝ (m : ℤ))
  rw [map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have hsmul1 : φ (Polynomial.C (chebyshevUCoeff P m) * Polynomial.Chebyshev.U ℝ (m : ℤ)) =
      chebyshevUCoeff P m •
        (Polynomial.Chebyshev.U ℝ (m : ℤ)).toContinuousMapOn (Set.Icc (-1 : ℝ) 1) := by
    rw [← Polynomial.smul_eq_C_mul, map_smul]; rfl
  have hsmul2 : φ (Polynomial.C (chebyshevAvgEig ρ m * chebyshevUCoeff P m) *
        Polynomial.Chebyshev.U ℝ (m : ℤ)) =
      (chebyshevAvgEig ρ m * chebyshevUCoeff P m) •
        (Polynomial.Chebyshev.U ℝ (m : ℤ)).toContinuousMapOn (Set.Icc (-1 : ℝ) 1) := by
    rw [← Polynomial.smul_eq_C_mul, map_smul]; rfl
  rw [hsmul1, hsmul2, (chebyshevAvg ρ).map_smul, chebyshevAvg_toContinuousMapOn_U hρ0 hρpi m,
    smul_smul, mul_comm (chebyshevUCoeff P m) (chebyshevAvgEig ρ m)]

/-- Right inverse identity `chebyshevAvgPoly ρ (chebyshevAvgPolyInv ρ P) = P` when `0 ≤ ρ < π`
and `(P.natDegree + 1) * ρ < π`. -/
theorem chebyshevAvgPoly_chebyshevAvgPolyInv {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρpi : ρ < Real.pi)
    {P : ℝ[X]} (hdeg : ((P.natDegree : ℝ) + 1) * ρ < Real.pi) :
    chebyshevAvgPoly ρ (chebyshevAvgPolyInv ρ P) = P := by
  rw [chebyshevAvgPoly_eq_sum_of_natDegree_le ρ (natDegree_chebyshevAvgPolyInv_le ρ P)]
  conv_rhs => rw [poly_eq_sum_U (le_rfl : P.natDegree ≤ P.natDegree)]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hm_le : (m : ℝ) ≤ (P.natDegree : ℝ) := by
    exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  have hm_lt : ((m : ℝ) + 1) * ρ < Real.pi :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by linarith) hρ0) hdeg
  have heig_ne : chebyshevAvgEig ρ m ≠ 0 := (chebyshevAvgEig_pos hρ0 hρpi hm_lt).ne'
  rw [chebyshevUCoeff_chebyshevAvgPolyInv, ← mul_assoc, mul_inv_cancel₀ heig_ne, one_mul]

/-- Left inverse identity `chebyshevAvgPolyInv ρ (chebyshevAvgPoly ρ P) = P` when `0 ≤ ρ < π`
and `(P.natDegree + 1) * ρ < π`. -/
theorem chebyshevAvgPolyInv_chebyshevAvgPoly {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρpi : ρ < Real.pi)
    {P : ℝ[X]} (hdeg : ((P.natDegree : ℝ) + 1) * ρ < Real.pi) :
    chebyshevAvgPolyInv ρ (chebyshevAvgPoly ρ P) = P := by
  rw [chebyshevAvgPolyInv_eq_sum_of_natDegree_le ρ (natDegree_chebyshevAvgPoly_le ρ P)]
  conv_rhs => rw [poly_eq_sum_U (le_rfl : P.natDegree ≤ P.natDegree)]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hm_le : (m : ℝ) ≤ (P.natDegree : ℝ) := by
    exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  have hm_lt : ((m : ℝ) + 1) * ρ < Real.pi :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by linarith) hρ0) hdeg
  have heig_ne : chebyshevAvgEig ρ m ≠ 0 := (chebyshevAvgEig_pos hρ0 hρpi hm_lt).ne'
  rw [chebyshevUCoeff_chebyshevAvgPoly, ← mul_assoc, inv_mul_cancel₀ heig_ne, one_mul]

/-- Auxiliary bound converting `1 ≤ r`, `0 ≤ ρ < π / r`, and `P ∈ degreeLE ℝ (r - 1)` into
`ρ < π` and `(P.natDegree + 1) * ρ < π`. -/
theorem rho_lt_pi_and_mul_lt_pi_of_degreeLE {r : ℕ} (hr : 1 ≤ r) {ρ : ℝ}
    (hρ0 : 0 ≤ ρ) (hρr : ρ < Real.pi / r) {P : ℝ[X]}
    (hP : P ∈ Polynomial.degreeLE ℝ (r - 1 : ℕ)) :
    ρ < Real.pi ∧ ((P.natDegree : ℝ) + 1) * ρ < Real.pi := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  have hr_ge_one : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hρpi : ρ < Real.pi := lt_of_lt_of_le hρr (div_le_self Real.pi_pos.le hr_ge_one)
  have hnat : P.natDegree ≤ r - 1 :=
    Polynomial.natDegree_le_of_degree_le (Polynomial.mem_degreeLE.mp hP)
  have hnat_add : (P.natDegree : ℝ) + 1 ≤ (r : ℝ) := by
    have : P.natDegree + 1 ≤ r := by omega
    exact_mod_cast this
  have hm_lt : ((P.natDegree : ℝ) + 1) * ρ < Real.pi := by
    calc ((P.natDegree : ℝ) + 1) * ρ ≤ (r : ℝ) * ρ :=
          mul_le_mul_of_nonneg_right hnat_add hρ0
      _ < (r : ℝ) * (Real.pi / r) := mul_lt_mul_of_pos_left hρr hr_pos
      _ = Real.pi := mul_div_cancel₀ _ hr_pos.ne'
  exact ⟨hρpi, hm_lt⟩

/-- Operator-level right inverse identity on `[-1, 1]`: for `1 ≤ r`, `0 ≤ ρ < π / r`, and
`P ∈ Polynomial.degreeLE ℝ (r - 1)`,
`chebyshevAvg ρ ((chebyshevAvgPolyInv ρ P).toContinuousMapOn _) = P.toContinuousMapOn _`.
-/
theorem chebyshevAvg_toContinuousMapOn_polyInv {r : ℕ} (hr : 1 ≤ r) {ρ : ℝ}
    (hρ0 : 0 ≤ ρ) (hρr : ρ < Real.pi / r) {P : ℝ[X]}
    (hP : P ∈ Polynomial.degreeLE ℝ (r - 1 : ℕ)) :
    chebyshevAvg ρ ((chebyshevAvgPolyInv ρ P).toContinuousMapOn (Set.Icc (-1 : ℝ) 1)) =
      P.toContinuousMapOn (Set.Icc (-1 : ℝ) 1) := by
  obtain ⟨hρpi, hm_lt⟩ := rho_lt_pi_and_mul_lt_pi_of_degreeLE hr hρ0 hρr hP
  rw [chebyshevAvg_toContinuousMapOn_poly hρ0 hρpi,
    chebyshevAvgPoly_chebyshevAvgPolyInv hρ0 hρpi hm_lt]

end PolynomialOperators

end Approximation

end

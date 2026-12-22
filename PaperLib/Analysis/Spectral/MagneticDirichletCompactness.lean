/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.InnerProductSpace.ComplexGarding
public import PaperLib.Analysis.Spectral.MagneticDirichletForm
public import Mathlib.Analysis.Normed.Operator.Compact.Basic

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Measure.Continuity
import TauCeti.Analysis.Sobolev.FiniteMeasure
import TauCeti.MeasureTheory.Function.Lp.CastMeasure
import TauCeti.MeasureTheory.Function.Lp.ExtendByZero
import TauCeti.MeasureTheory.Function.Lp.FrechetKolmogorov
import TauCeti.MeasureTheory.Function.Lp.Translation
import TauCeti.MeasureTheory.Measure.OpenPos

/-!
# Diamagnetic Sobolev Bounds and Rellich Compactness of the Magnetic Dirichlet Form

This module establishes the diamagnetic Sobolev estimates and Rellich–Kondrachov compactness of
the two-dimensional magnetic Dirichlet Sobolev form domain `MagneticDirichlet.FormDomain Ω B`
under a constant perpendicular magnetic field `B ∈ ℝ` on open subsets `Ω ⊆ ℝ²`:

1. **Diamagnetic Sobolev & Magnetic Poincaré Bounds**: universal positive constants
   `poincareConst` and `sobolevFourConst`, field-uniform `L²` Poincaré inequality
   `norm_valueCLM_le_of_volume_ne_top`, uniform `L²`-tail bound
   `eLpNorm_valueCLM_restrict_le_of_volume_ne_top`, and coercivity
   `isSesqCoercive_sesqEnergyForm` on open sets of finite Lebesgue measure.
2. **Rellich–Kondrachov Compactness**: compactness `isCompactOperator_valueCLM` of
   `valueCLM Ω B : FormDomain Ω B →L[ℂ] L²(Ω; ℂ)` whenever `volume (Ω : Set _) ≠ ⊤`, proved via
   smooth radial cutoffs, Fréchet–Kolmogorov translation equicontinuity, and uniform `L⁴`-to-`L²`
   tail decay.

All declarations are proved under standard Lean axioms.

## Main declarations

* `MagneticDirichlet.poincareConst`, `MagneticDirichlet.poincareConst_def`,
  `MagneticDirichlet.poincareConst_pos`, `MagneticDirichlet.sobolevFourConst`,
  `MagneticDirichlet.sobolevFourConst_def`, `MagneticDirichlet.sobolevFourConst_pos`
* `MagneticDirichlet.norm_toLp_le_poincareConst_of_isTestFunOn`,
  `MagneticDirichlet.eLpNorm_four_le_sobolevFourConst_of_isTestFunOn`,
  `MagneticDirichlet.norm_valueCLM_le_of_volume_ne_top`,
  `MagneticDirichlet.exists_norm_valueCLM_le_of_volume_ne_top`,
  `MagneticDirichlet.eLpNorm_valueCLM_restrict_le_of_volume_ne_top`,
  `MagneticDirichlet.isSesqCoercive_sesqEnergyForm`
* `MagneticDirichlet.isCompactOperator_valueCLM`

## References

* Matthias Baur, Timo Weidl, *Eigenvalues of the magnetic Dirichlet Laplacian with constant
  magnetic field on disks in the strong field limit*, arXiv:2402.01474 (2024) (source licensed
  under CC BY 4.0).
-/

public section

noncomputable section

open Bornology Filter Function MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff ENNReal InnerProductSpace NNReal Topology

namespace MagneticDirichlet

/-! ### Section 1: Diamagnetic Inequality, Magnetic Poincaré Bound & Form Coercivity -/

/-- Universal two-dimensional Dirichlet Poincaré constant `|B(0, 1)|^{-1/2}`. -/
def poincareConst : ℝ :=
  (volume.real (ball (0 : EuclideanSpace ℝ (Fin 2)) 1)) ^ (-((1 : ℝ) / 2))

theorem poincareConst_def : poincareConst =
    (volume.real (ball (0 : EuclideanSpace ℝ (Fin 2)) 1)) ^ (-((1 : ℝ) / 2)) := by
  unfold poincareConst; rfl

/-- Positivity of the universal two-dimensional Poincaré constant. -/
theorem poincareConst_pos : 0 < poincareConst := by
  rw [poincareConst_def]
  exact Real.rpow_pos_of_pos (Metric.measureReal_ball_pos volume 0 one_pos) _

/-- Universal two-dimensional `L²`-to-`L⁴` Sobolev constant `(1/2) |B(0, 1)|^{-1/2} 3^{3/4}`. -/
def sobolevFourConst : ℝ :=
  (2 : ℝ)⁻¹ * (volume.real (ball (0 : EuclideanSpace ℝ (Fin 2)) 1)) ^ (-((1 : ℝ) / 2)) *
    (3 : ℝ) ^ ((3 : ℝ) / 4)

theorem sobolevFourConst_def : sobolevFourConst =
    (2 : ℝ)⁻¹ * (volume.real (ball (0 : EuclideanSpace ℝ (Fin 2)) 1)) ^ (-((1 : ℝ) / 2)) *
      (3 : ℝ) ^ ((3 : ℝ) / 4) := by
  unfold sobolevFourConst; rfl

/-- Positivity of the universal two-dimensional `L²`-to-`L⁴` Sobolev constant. -/
theorem sobolevFourConst_pos : 0 < sobolevFourConst := by
  rw [sobolevFourConst_def]
  have hball := Metric.measureReal_ball_pos volume (0 : EuclideanSpace ℝ (Fin 2)) one_pos
  positivity

private def diamagReg (ε : ℝ) (φ : EuclideanSpace ℝ (Fin 2) → ℂ)
    (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Real.sqrt (‖φ x‖ ^ 2 + ε ^ 2) - ε

private theorem diamagReg_nonneg {ε : ℝ} (hε : 0 < ε) (φ : EuclideanSpace ℝ (Fin 2) → ℂ)
    (x : EuclideanSpace ℝ (Fin 2)) : 0 ≤ diamagReg ε φ x := by
  dsimp only [diamagReg]
  have h1 : ε ≤ Real.sqrt (‖φ x‖ ^ 2 + ε ^ 2) := by
    conv_lhs => rw [← Real.sqrt_sq hε.le]
    exact Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg _))
  linarith

private theorem diamagReg_le_norm {ε : ℝ} (_hε : 0 < ε) (φ : EuclideanSpace ℝ (Fin 2) → ℂ)
    (x : EuclideanSpace ℝ (Fin 2)) : diamagReg ε φ x ≤ ‖φ x‖ := by
  dsimp only [diamagReg]
  have h1 : Real.sqrt (‖φ x‖ ^ 2 + ε ^ 2) ≤ ‖φ x‖ + ε := by
    conv_rhs => rw [← Real.sqrt_sq (by positivity : 0 ≤ ‖φ x‖ + ε)]
    refine Real.sqrt_le_sqrt ?_
    have hnn : 0 ≤ ‖φ x‖ := norm_nonneg _
    nlinarith
  linarith

private theorem norm_sub_diamagReg_le {ε : ℝ} (_hε : 0 < ε) (φ : EuclideanSpace ℝ (Fin 2) → ℂ)
    (x : EuclideanSpace ℝ (Fin 2)) : ‖φ x‖ - diamagReg ε φ x ≤ ε := by
  dsimp only [diamagReg]
  have h1 : ‖φ x‖ ≤ Real.sqrt (‖φ x‖ ^ 2 + ε ^ 2) := by
    conv_lhs => rw [← Real.sqrt_sq (norm_nonneg (φ x))]
    exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))
  linarith

private theorem support_diamagReg_subset {ε : ℝ} (hε : 0 < ε)
    (φ : EuclideanSpace ℝ (Fin 2) → ℂ) :
    Function.support (diamagReg ε φ) ⊆ Function.support φ := fun x hx ↦ by
  rw [mem_support] at hx ⊢
  exact fun h0 ↦ hx (by simp [diamagReg, h0, Real.sqrt_sq hε.le])

private theorem tsupport_diamagReg_subset {ε : ℝ} (hε : 0 < ε)
    (φ : EuclideanSpace ℝ (Fin 2) → ℂ) :
    tsupport (diamagReg ε φ) ⊆ tsupport φ :=
  closure_mono (support_diamagReg_subset hε φ)

private theorem hasCompactSupport_diamagReg {ε : ℝ} (hε : 0 < ε)
    {φ : EuclideanSpace ℝ (Fin 2) → ℂ} (hc : HasCompactSupport φ) :
    HasCompactSupport (diamagReg ε φ) :=
  HasCompactSupport.of_support_subset_isCompact hc
    ((subset_tsupport _).trans (tsupport_diamagReg_subset hε φ))

private theorem norm_sq_complex_eq_re_im (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring

private theorem contDiff_diamagReg {ε : ℝ} (hε : 0 < ε) {φ : EuclideanSpace ℝ (Fin 2) → ℂ}
    (hφ : ContDiff ℝ (∞ : ℕ∞ω) φ) : ContDiff ℝ (∞ : ℕ∞ω) (diamagReg ε φ) := by
  have heq : diamagReg ε φ = fun x ↦
      Real.sqrt ((Complex.reCLM (φ x)) ^ 2 + (Complex.imCLM (φ x)) ^ 2 + ε ^ 2) - ε := by
    funext x; simp [diamagReg, norm_sq_complex_eq_re_im]
  rw [heq]
  have hrad : ContDiff ℝ (∞ : ℕ∞ω) (fun x ↦
      (Complex.reCLM (φ x)) ^ 2 + (Complex.imCLM (φ x)) ^ 2 + ε ^ 2) :=
    (((Complex.reCLM.contDiff.comp hφ).pow 2).add
      ((Complex.imCLM.contDiff.comp hφ).pow 2)).add contDiff_const
  exact (hrad.sqrt fun x ↦ by positivity).sub contDiff_const

private theorem fderiv_euclideanSpace_two {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : EuclideanSpace ℝ (Fin 2) →L[ℝ] F) (v : EuclideanSpace ℝ (Fin 2)) :
    L v = v 0 • L (EuclideanSpace.single 0 1) + v 1 • L (EuclideanSpace.single 1 1) := by
  have hv : v = v 0 • EuclideanSpace.single 0 1 + v 1 • EuclideanSpace.single 1 1 := by
    ext i; fin_cases i <;> simp
  conv_lhs => rw [hv]
  rw [map_add, map_smul, map_smul]

private theorem norm_fderiv_diamagReg_le (B : ℝ) {ε : ℝ} (hε : 0 < ε)
    {φ : EuclideanSpace ℝ (Fin 2) → ℂ} (hφ : ContDiff ℝ (∞ : ℕ∞ω) φ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    ‖fderiv ℝ (diamagReg ε φ) x‖ ≤ ‖magGrad B φ x‖ := by
  have hdφ : HasFDerivAt φ (fderiv ℝ φ x) x := (hφ.differentiable (by simp) x).hasFDerivAt
  have hdre : HasFDerivAt (fun y ↦ (φ y).re) (Complex.reCLM.comp (fderiv ℝ φ x)) x :=
    Complex.reCLM.hasFDerivAt.comp x hdφ
  have hdim : HasFDerivAt (fun y ↦ (φ y).im) (Complex.imCLM.comp (fderiv ℝ φ x)) x :=
    Complex.imCLM.hasFDerivAt.comp x hdφ
  have hrad : HasFDerivAt (fun y ↦ ‖φ y‖ ^ 2 + ε ^ 2)
      ((φ x).re • Complex.reCLM.comp (fderiv ℝ φ x) +
        (φ x).re • Complex.reCLM.comp (fderiv ℝ φ x) +
        ((φ x).im • Complex.imCLM.comp (fderiv ℝ φ x) +
          (φ x).im • Complex.imCLM.comp (fderiv ℝ φ x))) x := by
    have h1 := ((hdre.mul hdre).add (hdim.mul hdim)).add_const (ε ^ 2)
    have hfun : (fun y ↦ ‖φ y‖ ^ 2 + ε ^ 2) =
        fun y ↦ (φ y).re * (φ y).re + (φ y).im * (φ y).im + ε ^ 2 := by
      funext y; rw [norm_sq_complex_eq_re_im]; ring
    rw [hfun]; exact h1.congr_fderiv (by ext v; simp only [add_apply, smul_apply, smul_eq_mul])
  have hpos : 0 < ‖φ x‖ ^ 2 + ε ^ 2 := by positivity
  have hsqrt := (hrad.sqrt hpos.ne').sub_const ε
  change ‖fderiv ℝ (fun y ↦ Real.sqrt (‖φ y‖ ^ 2 + ε ^ 2) - ε) x‖ ≤ ‖magGrad B φ x‖
  rw [hsqrt.fderiv]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v ↦ ?_
  have happ : ((1 / (2 * Real.sqrt (‖φ x‖ ^ 2 + ε ^ 2))) •
      ((φ x).re • Complex.reCLM.comp (fderiv ℝ φ x) +
        (φ x).re • Complex.reCLM.comp (fderiv ℝ φ x) +
        ((φ x).im • Complex.imCLM.comp (fderiv ℝ φ x) +
          (φ x).im • Complex.imCLM.comp (fderiv ℝ φ x)))) v =
      ((φ x).re * (fderiv ℝ φ x v).re + (φ x).im * (fderiv ℝ φ x v).im) /
        Real.sqrt (‖φ x‖ ^ 2 + ε ^ 2) := by
    simp only [smul_apply, add_apply, ContinuousLinearMap.comp_apply, Complex.reCLM_apply,
      Complex.imCLM_apply, smul_eq_mul]; ring
  rw [happ, Real.norm_eq_abs, abs_div, abs_of_pos (Real.sqrt_pos.mpr hpos),
    div_le_iff₀ (Real.sqrt_pos.mpr hpos)]
  have hfv : fderiv ℝ φ x v =
      (v 0 : ℂ) * partialDeriv 0 φ x + (v 1 : ℂ) * partialDeriv 1 φ x := by
    rw [fderiv_euclideanSpace_two (fderiv ℝ φ x) v, partialDeriv_def, partialDeriv_def,
      Complex.real_smul, Complex.real_smul]
  have hcoord : ∀ j : Fin 2,
      (φ x).re * (partialDeriv j φ x).re + (φ x).im * (partialDeriv j φ x).im =
        (φ x).im * (magGrad B φ x j).re - (φ x).re * (magGrad B φ x j).im := fun j ↦ by
    rw [magGrad_apply]
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.neg_re,
      Complex.neg_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]; ring
  have hnum : (φ x).re * (fderiv ℝ φ x v).re + (φ x).im * (fderiv ℝ φ x v).im =
      v 0 * ((φ x).im * (magGrad B φ x 0).re - (φ x).re * (magGrad B φ x 0).im) +
        v 1 * ((φ x).im * (magGrad B φ x 1).re - (φ x).re * (magGrad B φ x 1).im) := by
    rw [hfv]
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]
    linear_combination v 0 * hcoord 0 + v 1 * hcoord 1
  set a0 := (φ x).im * (magGrad B φ x 0).re - (φ x).re * (magGrad B φ x 0).im
  set a1 := (φ x).im * (magGrad B φ x 1).re - (φ x).re * (magGrad B φ x 1).im
  have ha0 : a0 ^ 2 ≤ ‖φ x‖ ^ 2 * ‖magGrad B φ x 0‖ ^ 2 := by
    rw [norm_sq_complex_eq_re_im (φ x), norm_sq_complex_eq_re_im (magGrad B φ x 0)]
    nlinarith [sq_nonneg ((φ x).re * (magGrad B φ x 0).re + (φ x).im * (magGrad B φ x 0).im)]
  have ha1 : a1 ^ 2 ≤ ‖φ x‖ ^ 2 * ‖magGrad B φ x 1‖ ^ 2 := by
    rw [norm_sq_complex_eq_re_im (φ x), norm_sq_complex_eq_re_im (magGrad B φ x 1)]
    nlinarith [sq_nonneg ((φ x).re * (magGrad B φ x 1).re + (φ x).im * (magGrad B φ x 1).im)]
  have hv_sq : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
    simp only [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
  have hM_sq : ‖magGrad B φ x‖ ^ 2 = ‖magGrad B φ x 0‖ ^ 2 + ‖magGrad B φ x 1‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
  have hcs : (v 0 * a0 + v 1 * a1) ^ 2 ≤
      (‖magGrad B φ x‖ * ‖v‖ * Real.sqrt (‖φ x‖ ^ 2 + ε ^ 2)) ^ 2 := by
    have hsq_rt : Real.sqrt (‖φ x‖ ^ 2 + ε ^ 2) ^ 2 = ‖φ x‖ ^ 2 + ε ^ 2 :=
      Real.sq_sqrt hpos.le
    calc (v 0 * a0 + v 1 * a1) ^ 2
        ≤ (v 0 ^ 2 + v 1 ^ 2) * (a0 ^ 2 + a1 ^ 2) := by
          nlinarith [sq_nonneg (v 0 * a1 - v 1 * a0)]
      _ ≤ ‖v‖ ^ 2 * (‖φ x‖ ^ 2 * (‖magGrad B φ x 0‖ ^ 2 + ‖magGrad B φ x 1‖ ^ 2)) := by
          rw [← hv_sq]
          exact mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
      _ = ‖magGrad B φ x‖ ^ 2 * ‖v‖ ^ 2 * ‖φ x‖ ^ 2 := by rw [← hM_sq]; ring
      _ ≤ ‖magGrad B φ x‖ ^ 2 * ‖v‖ ^ 2 * (‖φ x‖ ^ 2 + ε ^ 2) :=
          mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg _)) (by positivity)
      _ = (‖magGrad B φ x‖ * ‖v‖ * Real.sqrt (‖φ x‖ ^ 2 + ε ^ 2)) ^ 2 := by
          rw [mul_pow, mul_pow, hsq_rt]
  rw [hnum]
  exact (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp (by rwa [sq_abs])

private theorem finrank_euclideanSpace_two :
    Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := by simp [finrank_euclideanSpace]

private theorem eLpNorm_diamagReg_le {Ω : Opens (EuclideanSpace ℝ (Fin 2))} (B : ℝ)
    {ε : ℝ} (hε : 0 < ε) {φ : EuclideanSpace ℝ (Fin 2) → ℂ} (hφ : IsTestFunOn Ω φ)
    {q : ℝ≥0} (hq : 2 ≤ q) {δ : ℝ} (hδ : (2 : ℝ)⁻¹ - (q : ℝ)⁻¹ = δ) (hδn : δ < (2 : ℝ)⁻¹) :
    eLpNorm (diamagReg ε φ) q volume ≤
      ENNReal.ofReal ((2 : ℝ)⁻¹ * (volume.real (ball (0 : EuclideanSpace ℝ (Fin 2)) 1)) ^
          (-(2 : ℝ)⁻¹) * ((1 - δ) / ((2 : ℝ)⁻¹ - δ)) ^ (1 - δ)) *
        (volume (Ω : Set (EuclideanSpace ℝ (Fin 2)))) ^ ((2 : ℝ)⁻¹ - δ) *
        ‖magGradCLM Ω B (ofTestFun B φ hφ)‖ₑ := by
  obtain ⟨hφ_cd, hφ_cs, hφ_ts⟩ := isTestFunOn_iff.mp hφ
  have hcd : ContDiff ℝ 1 (diamagReg ε φ) := (contDiff_diamagReg hε hφ_cd).of_le (by simp)
  have hcs : HasCompactSupport (diamagReg ε φ) := hasCompactSupport_diamagReg hε hφ_cs
  have hsupp : tsupport (diamagReg ε φ) ⊆ (Ω : Set (EuclideanSpace ℝ (Fin 2))) :=
    (tsupport_diamagReg_subset hε φ).trans hφ_ts
  have hsob := TauCeti.eLpNorm_le_mul_measure_rpow_mul_eLpNorm_fderiv_of_lt (μ := volume)
    hcd hcs hsupp (p := 2) (q := q) (by norm_num) hq hδ
    (by simpa [finrank_euclideanSpace_two] using hδn)
  simp only [finrank_euclideanSpace_two, Nat.cast_ofNat] at hsob
  refine hsob.trans ?_
  gcongr
  have hle : eLpNorm (fderiv ℝ (diamagReg ε φ)) 2 volume ≤ eLpNorm (magGrad B φ) 2 volume :=
    eLpNorm_mono ((hcd.fderiv_right (m := 0) le_rfl).continuous.aestronglyMeasurable)
      fun x ↦ norm_fderiv_diamagReg_le B hε hφ_cd x
  have hmg_supp : Function.support (magGrad B φ) ⊆ (Ω : Set (EuclideanSpace ℝ (Fin 2))) := by
    intro x hx; rw [mem_support] at hx; by_contra hxΩ; refine hx ?_; ext j
    have hnot : x ∉ tsupport φ := fun h ↦ hxΩ (hφ_ts h)
    rw [magGrad_apply, partialDeriv_def, (notMem_tsupport_iff_eventuallyEq.mp hnot).fderiv_eq,
      hφ.eq_zero_of_notMem hxΩ]; simp
  have hind : (Ω : Set (EuclideanSpace ℝ (Fin 2))).indicator (magGrad B φ) = magGrad B φ :=
    funext fun x ↦ by
      by_cases hx : x ∈ (Ω : Set (EuclideanSpace ℝ (Fin 2)))
      · simp [hx]
      · simp [hx, notMem_support.mp fun h ↦ hx (hmg_supp h)]
  have hmg_asm : AEStronglyMeasurable (magGrad B φ) volume :=
    hind ▸ (aestronglyMeasurable_indicator_iff Ω.isOpen.measurableSet).mpr
      (hφ.memLp_magGrad B 2).aestronglyMeasurable
  have hrest : eLpNorm (magGrad B φ) 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))) =
      eLpNorm (magGrad B φ) 2 volume :=
    eLpNorm_restrict_eq_of_support_subset hmg_asm hmg_supp
  have hnorm : ‖magGradCLM Ω B (ofTestFun B φ hφ)‖ₑ =
      eLpNorm (magGrad B φ) 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))) := by
    rw [magGradCLM_ofTestFun, Lp.eNorm_def]
    exact eLpNorm_congr_ae (hφ.memLp_magGrad B 2).coeFn_toLp
  rw [hnorm, hrest]; exact hle

private theorem eLpNorm_testFun_le_of_diamag {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    {φ : EuclideanSpace ℝ (Fin 2) → ℂ} (hφ : IsTestFunOn Ω φ) {q : ℝ≥0} (hq : 1 ≤ q)
    {M : ℝ≥0∞} (hM : ∀ ε > 0, eLpNorm (diamagReg ε φ) q volume ≤ M) :
    eLpNorm φ q (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))) ≤ M := by
  obtain ⟨hφ_cd, hφ_cs, _⟩ := isTestFunOn_iff.mp hφ
  have hq0 : (q : ℝ≥0∞) ≠ 0 := by positivity
  have hqtop : (q : ℝ≥0∞) ≠ ⊤ := ENNReal.coe_ne_top
  have hKfin : volume (tsupport φ) ≠ ⊤ := hφ_cs.measure_lt_top.ne
  refine ENNReal.le_of_forall_pos_le_add fun η hη _ ↦ ?_
  have hmeas_rpow : (volume (tsupport φ)) ^ (1 / (q : ℝ≥0∞).toReal) ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg (by positivity) hKfin
  set R := (volume (tsupport φ)) ^ (1 / (q : ℝ≥0∞).toReal) + 1
  have hR0 : R ≠ 0 := by positivity
  have hRtop : R ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨hmeas_rpow, ENNReal.one_ne_top⟩
  have hε_enn : 0 < (η : ℝ≥0∞) / R := ENNReal.div_pos (ENNReal.coe_pos.mpr hη).ne' hRtop
  have hε_fin : (η : ℝ≥0∞) / R ≠ ⊤ := ENNReal.div_ne_top ENNReal.coe_ne_top hR0
  set ε : ℝ := ((η : ℝ≥0∞) / R).toReal
  have hε_pos : 0 < ε := ENNReal.toReal_pos hε_enn.ne' hε_fin
  have hpt : ∀ x, ‖φ x‖ ≤ ‖diamagReg ε φ x + (tsupport φ).indicator (fun _ ↦ ε) x‖ := fun x ↦ by
    by_cases hx : x ∈ tsupport φ
    · rw [indicator_of_mem hx, Real.norm_eq_abs]
      have h1 := norm_sub_diamagReg_le hε_pos φ x
      have h2 := diamagReg_nonneg hε_pos φ x
      exact (by linarith : ‖φ x‖ ≤ diamagReg ε φ x + ε).trans (le_abs_self _)
    · simp [image_eq_zero_of_notMem_tsupport hx]
  calc eLpNorm φ q (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2))))
      ≤ eLpNorm φ q volume := eLpNorm_mono_measure φ Measure.restrict_le_self
    _ ≤ eLpNorm (fun x ↦ diamagReg ε φ x + (tsupport φ).indicator (fun _ ↦ ε) x) q volume :=
        eLpNorm_mono hφ_cd.continuous.aestronglyMeasurable hpt
    _ ≤ eLpNorm (diamagReg ε φ) q volume +
          eLpNorm ((tsupport φ).indicator (fun _ ↦ ε)) q volume :=
        eLpNorm_add_le (by exact_mod_cast hq)
    _ ≤ M + ENNReal.ofReal ε * (volume (tsupport φ)) ^ (1 / (q : ℝ≥0∞).toReal) := by
        gcongr
        · exact hM ε hε_pos
        · rw [eLpNorm_indicator_const (isClosed_tsupport φ).measurableSet.nullMeasurableSet
            hq0 hqtop, Real.eNorm_eq_ofReal hε_pos.le]
    _ ≤ M + ENNReal.ofReal ε * R := by gcongr; exact le_self_add
    _ = M + η := by rw [ENNReal.ofReal_toReal hε_fin, ENNReal.div_mul_cancel hR0 hRtop]

/-- Smooth test-function magnetic Poincaré inequality on finite-measure open subsets of `ℝ²`. -/
theorem norm_toLp_le_poincareConst_of_isTestFunOn
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (hΩ : volume (Ω : Set (EuclideanSpace ℝ (Fin 2))) ≠ ⊤) (B : ℝ)
    {φ : EuclideanSpace ℝ (Fin 2) → ℂ} (hφ : IsTestFunOn Ω φ) :
    ‖(hφ.memLp 2).toLp φ‖ ≤
      poincareConst * (volume.real (Ω : Set (EuclideanSpace ℝ (Fin 2)))) ^ ((1 : ℝ) / 2) *
        ‖magGradCLM Ω B (ofTestFun B φ hφ)‖ := by
  have henn : eLpNorm φ (2 : ℝ≥0) (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))) ≤
      ENNReal.ofReal poincareConst *
        (volume (Ω : Set (EuclideanSpace ℝ (Fin 2)))) ^ ((1 : ℝ) / 2) *
        ‖magGradCLM Ω B (ofTestFun B φ hφ)‖ₑ := by
    refine eLpNorm_testFun_le_of_diamag hφ (by norm_num) fun ε hε ↦ ?_
    have h := eLpNorm_diamagReg_le B hε hφ (q := 2) le_rfl (δ := 0) (by norm_num) (by norm_num)
    have hconst : (2 : ℝ)⁻¹ * (volume.real (ball (0 : EuclideanSpace ℝ (Fin 2)) 1)) ^
        (-(2 : ℝ)⁻¹) * ((1 - (0 : ℝ)) / ((2 : ℝ)⁻¹ - 0)) ^ (1 - (0 : ℝ)) = poincareConst := by
      rw [poincareConst_def, show (1 - (0 : ℝ)) / ((2 : ℝ)⁻¹ - 0) = 2 by norm_num, sub_zero,
        Real.rpow_one, show -((1 : ℝ) / 2) = -(2 : ℝ)⁻¹ by ring]; ring
    rwa [hconst, show (2 : ℝ)⁻¹ - 0 = (1 : ℝ) / 2 by ring] at h
  have hL : ‖(hφ.memLp 2).toLp φ‖ₑ =
      eLpNorm φ (2 : ℝ≥0) (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))) := by
    rw [Lp.eNorm_def]; exact eLpNorm_congr_ae (hφ.memLp 2).coeFn_toLp
  rw [← hL] at henn
  have hfin : ENNReal.ofReal poincareConst *
      (volume (Ω : Set (EuclideanSpace ℝ (Fin 2)))) ^ ((1 : ℝ) / 2) *
      ‖magGradCLM Ω B (ofTestFun B φ hφ)‖ₑ ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hΩ)) eNorm_ne_top
  have htr := ENNReal.toReal_mono hfin henn
  rwa [toReal_eNorm, ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal poincareConst_pos.le, ← ENNReal.toReal_rpow,
    ← Measure.real_def, toReal_eNorm] at htr

/-- Smooth test-function `L⁴` diamagnetic Sobolev inequality on open subsets of `ℝ²`. -/
theorem eLpNorm_four_le_sobolevFourConst_of_isTestFunOn
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))} (B : ℝ)
    {φ : EuclideanSpace ℝ (Fin 2) → ℂ} (hφ : IsTestFunOn Ω φ) :
    eLpNorm φ 4 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))) ≤
      ENNReal.ofReal sobolevFourConst *
        (volume (Ω : Set (EuclideanSpace ℝ (Fin 2)))) ^ ((1 : ℝ) / 4) *
        ‖magGradCLM Ω B (ofTestFun B φ hφ)‖ₑ := by
  rw [show (4 : ℝ≥0∞) = ((4 : ℝ≥0) : ℝ≥0∞) from rfl]
  refine eLpNorm_testFun_le_of_diamag hφ (by norm_num) fun ε hε ↦ ?_
  have h := eLpNorm_diamagReg_le B hε hφ (q := 4) (by norm_num) (δ := (4 : ℝ)⁻¹)
    (by norm_num) (by norm_num)
  have hconst : (2 : ℝ)⁻¹ * (volume.real (ball (0 : EuclideanSpace ℝ (Fin 2)) 1)) ^
      (-(2 : ℝ)⁻¹) * ((1 - (4 : ℝ)⁻¹) / ((2 : ℝ)⁻¹ - (4 : ℝ)⁻¹)) ^ (1 - (4 : ℝ)⁻¹) =
      sobolevFourConst := by
    rw [sobolevFourConst_def, show -((1 : ℝ) / 2) = -(2 : ℝ)⁻¹ by ring,
      show (1 - (4 : ℝ)⁻¹) / ((2 : ℝ)⁻¹ - (4 : ℝ)⁻¹) = 3 by norm_num,
      show (1 : ℝ) - (4 : ℝ)⁻¹ = (3 : ℝ) / 4 by ring]
  rwa [hconst, show (2 : ℝ)⁻¹ - (4 : ℝ)⁻¹ = (1 : ℝ) / 4 by ring] at h

/-- Field-uniform magnetic Dirichlet Poincaré inequality on open sets `Ω ⊆ ℝ²` of finite
Lebesgue measure. -/
theorem norm_valueCLM_le_of_volume_ne_top {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (hΩ : volume (Ω : Set (EuclideanSpace ℝ (Fin 2))) ≠ ⊤) (B : ℝ) (u : FormDomain Ω B) :
    ‖valueCLM Ω B u‖ ≤
      poincareConst * (volume.real (Ω : Set (EuclideanSpace ℝ (Fin 2)))) ^ ((1 : ℝ) / 2) *
        ‖magGradCLM Ω B u‖ := by
  obtain ⟨φ, hφ, hlim⟩ := exists_seq_ofTestFun_tendsto u
  have hL : Tendsto (fun k ↦ ‖valueCLM Ω B (ofTestFun B (φ k) (hφ k))‖) atTop
      (𝓝 ‖valueCLM Ω B u‖) :=
    (continuous_norm.comp (valueCLM Ω B).continuous).tendsto u |>.comp hlim
  have hR : Tendsto (fun k ↦
      poincareConst * (volume.real (Ω : Set (EuclideanSpace ℝ (Fin 2)))) ^ ((1 : ℝ) / 2) *
        ‖magGradCLM Ω B (ofTestFun B (φ k) (hφ k))‖) atTop
      (𝓝 (poincareConst * (volume.real (Ω : Set (EuclideanSpace ℝ (Fin 2)))) ^ ((1 : ℝ) / 2) *
        ‖magGradCLM Ω B u‖)) :=
    ((continuous_const.mul (continuous_norm.comp (magGradCLM Ω B).continuous)).tendsto u).comp
      hlim
  refine le_of_tendsto_of_tendsto hL hR (Eventually.of_forall fun k ↦ ?_)
  dsimp only; rw [valueCLM_ofTestFun]; exact norm_toLp_le_poincareConst_of_isTestFunOn hΩ B (hφ k)

/-- Existential form of the field-uniform magnetic Poincaré inequality on finite-measure open
subsets of `ℝ²`. -/
theorem exists_norm_valueCLM_le_of_volume_ne_top {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (hΩ : volume (Ω : Set (EuclideanSpace ℝ (Fin 2))) ≠ ⊤) :
    ∃ C > 0, ∀ B : ℝ, ∀ u : FormDomain Ω B,
      ‖valueCLM Ω B u‖ ≤
        C * (volume.real (Ω : Set (EuclideanSpace ℝ (Fin 2)))) ^ ((1 : ℝ) / 2) *
          ‖magGradCLM Ω B u‖ :=
  ⟨poincareConst, poincareConst_pos, norm_valueCLM_le_of_volume_ne_top hΩ⟩

private theorem eLpNorm_sub_restrict_le {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (ΩS : Set (EuclideanSpace ℝ (Fin 2))) (hsub : ΩS ⊆ (Ω : Set (EuclideanSpace ℝ (Fin 2))))
    (fu fk : Lp ℂ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2))))) :
    eLpNorm fu 2 (volume.restrict ΩS) ≤ ‖fu - fk‖ₑ + eLpNorm fk 2 (volume.restrict ΩS) := by
  have hm : volume.restrict ΩS ≤ volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2))) :=
    Measure.restrict_mono hsub le_rfl
  have h1 : eLpNorm fu 2 (volume.restrict ΩS) ≤
      eLpNorm (fun x ↦ (fu - fk) x + fk x) 2 (volume.restrict ΩS) := by
    refine eLpNorm_mono_ae ((Lp.aestronglyMeasurable fu).mono_measure hm) ?_
    filter_upwards [ae_mono hm (Lp.coeFn_sub fu fk)] with x hx
    change ‖(fu : EuclideanSpace ℝ (Fin 2) → ℂ) x‖ ≤ ‖(fu - fk) x + fk x‖
    rw [hx, Pi.sub_apply, sub_add_cancel]
  have h2 : eLpNorm (fun x ↦ (fu - fk) x + fk x) 2 (volume.restrict ΩS) ≤
      eLpNorm (fu - fk) 2 (volume.restrict ΩS) + eLpNorm fk 2 (volume.restrict ΩS) :=
    eLpNorm_add_le one_le_two
  have h3 : eLpNorm (fu - fk) 2 (volume.restrict ΩS) ≤ ‖fu - fk‖ₑ := by
    rw [Lp.eNorm_def]; exact eLpNorm_mono_measure _ hm
  exact h1.trans (h2.trans (add_le_add h3 le_rfl))

private def unitAnnulusBump : ContDiffBump (0 : EuclideanSpace ℝ (Fin 2)) :=
  ⟨1, 2, one_pos, one_lt_two⟩

private theorem unitAnnulusBump_rOut : unitAnnulusBump.rOut = 2 := rfl

private theorem unitAnnulusBump_fderiv_bound :
    ∃ K₁ : ℝ, 0 ≤ K₁ ∧ ∀ x, ‖fderiv ℝ unitAnnulusBump x‖ ≤ K₁ := by
  have hcs : HasCompactSupport (fun x ↦ fderiv ℝ unitAnnulusBump x) :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 2) fun x hx ↦ by
      by_contra hxB
      have hev : (unitAnnulusBump : EuclideanSpace ℝ (Fin 2) → ℝ) =ᶠ[𝓝 x] 0 := by
        filter_upwards [(isClosed_closedBall.isOpen_compl).mem_nhds hxB] with y hy
        exact unitAnnulusBump.zero_of_le_dist (by
          rw [unitAnnulusBump_rOut, dist_zero_right]
          exact le_of_not_gt fun hlt ↦ hy (mem_closedBall_zero_iff.mpr hlt.le))
      exact mem_support.mp hx (by rw [hev.fderiv_eq]; simp)
  obtain ⟨K₁, hK₁⟩ := hcs.exists_bound_of_continuous
    (((unitAnnulusBump.contDiff (n := ⊤)).fderiv_right (m := (∞ : ℕ∞ω)) (by simp)).continuous)
  exact ⟨K₁, (norm_nonneg _).trans (hK₁ 0), hK₁⟩

private theorem norm_magGrad_bump_mul_le (B R M : ℝ)
    {η : EuclideanSpace ℝ (Fin 2) → ℝ} (hη_cd : ContDiff ℝ (∞ : ℕ∞ω) η)
    (hη_nn : ∀ x, 0 ≤ η x) (hη_le : ∀ x, η x ≤ 1)
    (hη_zero : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) R, fderiv ℝ η x = 0)
    (hη_bd : ∀ x, ‖fderiv ℝ η x‖ ≤ M) (hM : 0 ≤ M)
    {φ : EuclideanSpace ℝ (Fin 2) → ℂ} (hφ_cd : ContDiff ℝ (∞ : ℕ∞ω) φ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    ‖magGrad B (fun y ↦ (η y : ℂ) * φ y) x‖ ≤
      ‖magGrad B φ x‖ +
        Real.sqrt 2 * M *
          ((ball (0 : EuclideanSpace ℝ (Fin 2)) R)ᶜ.indicator (fun y ↦ ‖φ y‖) x) := by
  have hdη : HasFDerivAt (fun y ↦ (η y : ℂ)) (Complex.ofRealCLM.comp (fderiv ℝ η x)) x :=
    Complex.ofRealCLM.hasFDerivAt.comp x ((hη_cd.differentiable (by simp) x).hasFDerivAt)
  have hdφ : HasFDerivAt φ (fderiv ℝ φ x) x := (hφ_cd.differentiable (by simp) x).hasFDerivAt
  have hdψ : HasFDerivAt (fun y ↦ (η y : ℂ) * φ y)
      ((η x : ℂ) • fderiv ℝ φ x + φ x • (Complex.ofRealCLM.comp (fderiv ℝ η x))) x := by
    simpa only [Pi.mul_def, add_comm] using hdη.mul hdφ
  have hmg_eq : ∀ j : Fin 2,
      magGrad B (fun y ↦ (η y : ℂ) * φ y) x j =
        (η x : ℂ) * magGrad B φ x j - Complex.I * partialDeriv j (fun y ↦ (η y : ℂ)) x * φ x :=
    fun j ↦ by
      rw [magGrad_apply, magGrad_apply, partialDeriv_def, partialDeriv_def, partialDeriv_def,
        hdψ.fderiv, hdη.fderiv]; simp only [add_apply, smul_apply, smul_eq_mul]; ring
  have hsum : magGrad B (fun y ↦ (η y : ℂ) * φ y) x =
      (η x : ℂ) • magGrad B φ x +
        WithLp.toLp 2 fun j : Fin 2 ↦ -Complex.I * partialDeriv j (fun y ↦ (η y : ℂ)) x * φ x := by
    ext j; rw [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hmg_eq j]
    change _ = _ + (-Complex.I * partialDeriv j (fun y ↦ (η y : ℂ)) x * φ x); ring
  have h1_le : ‖(η x : ℂ) • magGrad B φ x‖ ≤ ‖magGrad B φ x‖ := by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hη_nn x)]
    exact (mul_le_mul_of_nonneg_right (hη_le x) (norm_nonneg _)).trans_eq (one_mul _)
  have h2_le :
      ‖WithLp.toLp 2 fun j : Fin 2 ↦ -Complex.I * partialDeriv j (fun y ↦ (η y : ℂ)) x * φ x‖ ≤
        Real.sqrt 2 * M *
          ((ball (0 : EuclideanSpace ℝ (Fin 2)) R)ᶜ.indicator (fun y ↦ ‖φ y‖) x) := by
    by_cases hxB : x ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) R
    · rw [indicator_of_notMem (notMem_compl_iff.mpr hxB), mul_zero]
      have h0vec : (WithLp.toLp 2 fun j : Fin 2 ↦
          -Complex.I * partialDeriv j (fun y ↦ (η y : ℂ)) x * φ x) = 0 := by
        ext j; simp only [PiLp.zero_apply]
        rw [partialDeriv_def, hdη.fderiv, ContinuousLinearMap.comp_apply,
          hη_zero x hxB, zero_apply, map_zero, mul_zero, zero_mul]
      rw [h0vec, norm_zero]
    · rw [indicator_of_mem (mem_compl hxB)]
      have hc : ∀ j : Fin 2,
          ‖-Complex.I * partialDeriv j (fun y ↦ (η y : ℂ)) x * φ x‖ ≤ M * ‖φ x‖ := fun j ↦ by
        have hpj : ‖partialDeriv j (fun y ↦ (η y : ℂ)) x‖ ≤ M := by
          rw [partialDeriv_def, hdη.fderiv, ContinuousLinearMap.comp_apply,
            Complex.ofRealCLM_apply, Complex.norm_real]
          exact (ContinuousLinearMap.le_opNorm _ _).trans (by simpa using hη_bd x)
        calc ‖-Complex.I * partialDeriv j (fun y ↦ (η y : ℂ)) x * φ x‖
            = ‖partialDeriv j (fun y ↦ (η y : ℂ)) x‖ * ‖φ x‖ := by simp
          _ ≤ M * ‖φ x‖ := mul_le_mul_of_nonneg_right hpj (norm_nonneg _)
      have hsq_le : ‖WithLp.toLp 2 fun j : Fin 2 ↦
          -Complex.I * partialDeriv j (fun y ↦ (η y : ℂ)) x * φ x‖ ^ 2 ≤
          (Real.sqrt 2 * M * ‖φ x‖) ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, mul_pow, mul_pow, Real.sq_sqrt zero_le_two]
        have h0s := (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr (hc 0)
        have h1s := (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr (hc 1)
        linarith
      exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq_le
  exact (hsum ▸ norm_add_le _ _).trans (add_le_add h1_le h2_le)

private theorem eLpNorm_ball_le_of_testFun_annulus {Ω : Opens (EuclideanSpace ℝ (Fin 2))} (B : ℝ)
    {K₁ R : ℝ} (hK₁_nn : 0 ≤ K₁) (hK₁ : ∀ x, ‖fderiv ℝ unitAnnulusBump x‖ ≤ K₁)
    (hR : 1 ≤ R) {φ : EuclideanSpace ℝ (Fin 2) → ℂ} (hφ : IsTestFunOn Ω φ) :
    eLpNorm φ 2 (volume.restrict ((Ω : Set (EuclideanSpace ℝ (Fin 2))) ∩ ball 0 R)) ≤
      ENNReal.ofReal (poincareConst * (2 * R + 1) *
        (volume.real (ball (0 : EuclideanSpace ℝ (Fin 2)) 1)) ^ ((1 : ℝ) / 2)) *
        (‖magGradCLM Ω B (ofTestFun B φ hφ)‖ₑ +
          ENNReal.ofReal (Real.sqrt 2 * (K₁ / R)) *
            eLpNorm φ 2
              (volume.restrict ((Ω : Set (EuclideanSpace ℝ (Fin 2))) ∩ (ball 0 R)ᶜ))) := by
  have hRpos : 0 < R := zero_lt_one.trans_le hR
  let η : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ unitAnnulusBump (R⁻¹ • x)
  let ηC : EuclideanSpace ℝ (Fin 2) → ℂ := fun x ↦ (η x : ℂ)
  let ΩR : Opens (EuclideanSpace ℝ (Fin 2)) := Ω ⊓ ⟨ball 0 (2 * R + 1), isOpen_ball⟩
  have hΩR_fin : volume (ΩR : Set (EuclideanSpace ℝ (Fin 2))) ≠ ⊤ :=
    ((measure_mono inter_subset_right).trans_lt
      (measure_ball_lt_top : volume (ball (0 : EuclideanSpace ℝ (Fin 2)) (2 * R + 1)) < ⊤)).ne
  have hvolR : volume.real (ΩR : Set (EuclideanSpace ℝ (Fin 2))) ≤
      (2 * R + 1) ^ 2 * volume.real (ball (0 : EuclideanSpace ℝ (Fin 2)) 1) := by
    rw [Measure.real_def, Measure.real_def]
    refine (ENNReal.toReal_mono (measure_ball_lt_top (x := (0 : EuclideanSpace ℝ (Fin 2)))).ne
      (measure_mono inter_subset_right)).trans_eq ?_
    rw [Measure.addHaar_ball_of_pos volume 0 (by positivity), finrank_euclideanSpace_two,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
  have hη_cd : ContDiff ℝ (∞ : ℕ∞ω) η :=
    (unitAnnulusBump.contDiff (n := ⊤)).comp ((contDiff_const (c := R⁻¹)).smul contDiff_id)
  have hηC_cd : ContDiff ℝ (∞ : ℕ∞ω) ηC := Complex.ofRealCLM.contDiff.comp hη_cd
  have hη_one : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) R, η x = 1 := fun x hx ↦ by
    refine unitAnnulusBump.one_of_mem_closedBall ?_
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hRpos)]
    exact inv_mul_le_one_of_le₀ (mem_ball_zero_iff.mp hx).le hRpos.le
  have hη_zero : ∀ x ∉ ball (0 : EuclideanSpace ℝ (Fin 2)) (2 * R), η x = 0 := fun x hx ↦ by
    refine unitAnnulusBump.zero_of_le_dist ?_
    rw [unitAnnulusBump_rOut, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hRpos)]
    rw [mem_ball_zero_iff, not_lt] at hx
    exact (le_inv_mul_iff₀ hRpos).mpr (by linarith)
  have hη_fderiv_bound : ∀ x, ‖fderiv ℝ η x‖ ≤ K₁ / R := fun x ↦ by
    have hcomp : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ unitAnnulusBump (R⁻¹ • y))
        ((fderiv ℝ unitAnnulusBump (R⁻¹ • x)).comp (R⁻¹ • ContinuousLinearMap.id ℝ _)) x :=
      (((unitAnnulusBump.contDiff (n := ⊤)).differentiable (by simp) _).hasFDerivAt).comp x
        ((hasFDerivAt_id x).const_smul R⁻¹)
    dsimp only [η]; rw [hcomp.fderiv]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
    simp only [ContinuousLinearMap.comp_apply, smul_apply, ContinuousLinearMap.id_apply,
      map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hRpos)]
    refine (mul_le_mul_of_nonneg_left ((ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right (hK₁ _) (norm_nonneg _))) (by positivity)).trans_eq (by ring)
  have hη_fderiv_zero_ball : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) R, fderiv ℝ η x = 0 :=
    fun x hx ↦ by
      have hev : η =ᶠ[𝓝 x] fun _ ↦ (1 : ℝ) :=
        Filter.eventuallyEq_iff_exists_mem.mpr
          ⟨ball 0 R, isOpen_ball.mem_nhds hx, fun y hy ↦ hη_one y hy⟩
      rw [hev.fderiv_eq]; simp
  let ψ : EuclideanSpace ℝ (Fin 2) → ℂ := fun x ↦ ηC x * φ x
  have hψ_test : IsTestFunOn ΩR ψ := by
    obtain ⟨hφ_cd, hφ_cs, hφ_ts⟩ := isTestFunOn_iff.mp hφ
    refine isTestFunOn_iff.mpr ⟨hηC_cd.mul hφ_cd, hφ_cs.mul_left, fun x hx ↦ ?_⟩
    have hts_η : tsupport ηC ⊆ closedBall 0 (2 * R) := closure_minimal (fun y hy ↦ by
      by_contra hyB
      exact mem_support.mp hy (by
        simp [ηC, hη_zero y (fun h ↦ hyB (ball_subset_closedBall h))])) isClosed_closedBall
    exact ⟨hφ_ts ((tsupport_mul_subset_right (f := ηC) (g := φ)) hx),
      closedBall_subset_ball (by linarith)
        (hts_η ((tsupport_mul_subset_left (f := ηC) (g := φ)) hx))⟩
  let C₁R : ℝ := poincareConst * (2 * R + 1) *
    (volume.real (ball (0 : EuclideanSpace ℝ (Fin 2)) 1)) ^ ((1 : ℝ) / 2)
  have hC₁R_nn : 0 ≤ C₁R := mul_nonneg (mul_nonneg poincareConst_pos.le (by positivity))
    (Real.rpow_nonneg measureReal_nonneg _)
  have hp_le : ‖(hψ_test.memLp 2).toLp ψ‖ₑ ≤
      ENNReal.ofReal C₁R * ‖magGradCLM ΩR B (ofTestFun B ψ hψ_test)‖ₑ := by
    have hsqrt_le : (volume.real (ΩR : Set (EuclideanSpace ℝ (Fin 2)))) ^ ((1 : ℝ) / 2) ≤
        (2 * R + 1) * (volume.real (ball (0 : EuclideanSpace ℝ (Fin 2)) 1)) ^ ((1 : ℝ) / 2) := by
      refine (Real.rpow_le_rpow measureReal_nonneg hvolR (by norm_num)).trans_eq ?_
      rw [Real.mul_rpow (by positivity) measureReal_nonneg, ← Real.rpow_natCast,
        ← Real.rpow_mul (by positivity)]
      norm_num
    have hp' : ‖(hψ_test.memLp 2).toLp ψ‖ ≤
        C₁R * ‖magGradCLM ΩR B (ofTestFun B ψ hψ_test)‖ :=
      (norm_toLp_le_poincareConst_of_isTestFunOn hΩR_fin B hψ_test).trans
        (mul_le_mul_of_nonneg_right
          (by simpa [C₁R, mul_assoc] using mul_le_mul_of_nonneg_left hsqrt_le poincareConst_pos.le)
          (norm_nonneg _))
    rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul hC₁R_nn]
    exact ENNReal.ofReal_le_ofReal hp'
  have hL_le : eLpNorm φ 2 (volume.restrict ((Ω : Set (EuclideanSpace ℝ (Fin 2))) ∩ ball 0 R)) ≤
      ‖(hψ_test.memLp 2).toLp ψ‖ₑ := by
    rw [Lp.eNorm_def, eLpNorm_congr_ae (hψ_test.memLp 2).coeFn_toLp]
    have hsub : (Ω : Set (EuclideanSpace ℝ (Fin 2))) ∩ ball 0 R ⊆
        (ΩR : Set (EuclideanSpace ℝ (Fin 2))) := fun x ⟨hxΩ, hxB⟩ ↦
      ⟨hxΩ, ball_subset_ball (by linarith) hxB⟩
    refine le_trans ?_ (eLpNorm_mono_measure ψ (Measure.restrict_mono hsub le_rfl))
    refine (eLpNorm_congr_ae ?_).le
    exact (ae_restrict_iff' (Ω.isOpen.measurableSet.inter measurableSet_ball)).mpr
      (Eventually.of_forall fun x hx ↦ by simp [ψ, ηC, hη_one x hx.2])
  have hgrad_le : ‖magGradCLM ΩR B (ofTestFun B ψ hψ_test)‖ₑ ≤
      ‖magGradCLM Ω B (ofTestFun B φ hφ)‖ₑ +
        ENNReal.ofReal (Real.sqrt 2 * (K₁ / R)) *
          eLpNorm φ 2 (volume.restrict ((Ω : Set (EuclideanSpace ℝ (Fin 2))) ∩ (ball 0 R)ᶜ)) := by
    have hL_norm : ‖magGradCLM ΩR B (ofTestFun B ψ hψ_test)‖ₑ =
        eLpNorm (magGrad B ψ) 2 (volume.restrict (ΩR : Set (EuclideanSpace ℝ (Fin 2)))) := by
      rw [magGradCLM_ofTestFun, Lp.eNorm_def]
      exact eLpNorm_congr_ae (hψ_test.memLp_magGrad B 2).coeFn_toLp
    have hR_norm : ‖magGradCLM Ω B (ofTestFun B φ hφ)‖ₑ =
        eLpNorm (magGrad B φ) 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))) := by
      rw [magGradCLM_ofTestFun, Lp.eNorm_def]
      exact eLpNorm_congr_ae (hφ.memLp_magGrad B 2).coeFn_toLp
    rw [hL_norm, hR_norm]
    have hpt_grad := norm_magGrad_bump_mul_le B R (K₁ / R) hη_cd
      (fun _ ↦ unitAnnulusBump.nonneg) (fun _ ↦ unitAnnulusBump.le_one)
      hη_fderiv_zero_ball hη_fderiv_bound (div_nonneg hK₁_nn hRpos.le)
      (isTestFunOn_iff.mp hφ).1
    refine (eLpNorm_mono_real (hψ_test.memLp_magGrad B 2).aestronglyMeasurable hpt_grad).trans ?_
    refine (eLpNorm_add_le one_le_two).trans (add_le_add ?_ ?_)
    · refine (eLpNorm_mono_measure _ (Measure.restrict_mono inter_subset_left le_rfl)).trans_eq ?_
      exact eLpNorm_norm (magGrad B φ) (hφ.memLp_magGrad B 2).aestronglyMeasurable
    · have hsm : (fun x ↦ Real.sqrt 2 * (K₁ / R) *
          ((ball (0 : EuclideanSpace ℝ (Fin 2)) R)ᶜ.indicator (fun y ↦ ‖φ y‖) x)) =
          (Real.sqrt 2 * (K₁ / R)) •
            (ball (0 : EuclideanSpace ℝ (Fin 2)) R)ᶜ.indicator (fun y ↦ ‖φ y‖) := rfl
      rw [hsm, eLpNorm_const_smul, Real.eNorm_eq_ofReal (by positivity)]
      gcongr
      refine (eLpNorm_mono_measure _ (Measure.restrict_mono inter_subset_left le_rfl)).trans_eq ?_
      rw [eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_ball.compl.nullMeasurableSet,
        Measure.restrict_restrict measurableSet_ball.compl, inter_comm]
      exact eLpNorm_norm φ ((hφ.memLp 2).aestronglyMeasurable.mono_measure
        (Measure.restrict_mono inter_subset_left le_rfl))
  exact hL_le.trans (hp_le.trans (mul_le_mul_of_nonneg_left hgrad_le zero_le))

private theorem eLpNorm_ball_le_of_magGradCLM_eq_zero {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    {B : ℝ} {u : FormDomain Ω B} (hu : magGradCLM Ω B u = 0)
    {K₁ : ℝ} (hK₁_nn : 0 ≤ K₁) (hK₁ : ∀ x, ‖fderiv ℝ unitAnnulusBump x‖ ≤ K₁)
    {R : ℝ} (hR : 1 ≤ R) :
    eLpNorm (valueCLM Ω B u) 2
        (volume.restrict ((Ω : Set (EuclideanSpace ℝ (Fin 2))) ∩ ball 0 R)) ≤
      ENNReal.ofReal (3 * poincareConst *
          (volume.real (ball (0 : EuclideanSpace ℝ (Fin 2)) 1)) ^ ((1 : ℝ) / 2) *
          (Real.sqrt 2 * K₁)) *
        eLpNorm (valueCLM Ω B u) 2
          (volume.restrict ((Ω : Set (EuclideanSpace ℝ (Fin 2))) ∩ (ball 0 R)ᶜ)) := by
  have hRpos : 0 < R := zero_lt_one.trans_le hR
  let C₁R : ℝ := poincareConst * (2 * R + 1) *
    (volume.real (ball (0 : EuclideanSpace ℝ (Fin 2)) 1)) ^ ((1 : ℝ) / 2)
  have hC₁R_nn : 0 ≤ C₁R := mul_nonneg (mul_nonneg poincareConst_pos.le (by positivity))
    (Real.rpow_nonneg measureReal_nonneg _)
  obtain ⟨φ, hφ, hlim⟩ := exists_seq_ofTestFun_tendsto u
  have hv_lim : Tendsto (fun k ↦ valueCLM Ω B (ofTestFun B (φ k) (hφ k))) atTop
      (𝓝 (valueCLM Ω B u)) := ((valueCLM Ω B).continuous.tendsto u).comp hlim
  have htend_v1 : Tendsto (fun k ↦
      ‖valueCLM Ω B u - valueCLM Ω B (ofTestFun B (φ k) (hφ k))‖ₑ) atTop (𝓝 0) := by
    have hv := (tendsto_const_nhds (x := valueCLM Ω B u)).sub hv_lim
    rw [sub_self] at hv
    simpa only [eNorm_zero, Function.comp_def] using (continuous_eNorm.tendsto 0).comp hv
  have htend_v2 : Tendsto (fun k ↦
      ‖valueCLM Ω B (ofTestFun B (φ k) (hφ k)) - valueCLM Ω B u‖ₑ) atTop (𝓝 0) :=
    htend_v1.congr fun k ↦ eNorm_sub_rev _ _
  have htend_g : Tendsto (fun k ↦ ‖magGradCLM Ω B (ofTestFun B (φ k) (hφ k))‖ₑ) atTop (𝓝 0) := by
    have hg : Tendsto (fun k ↦ magGradCLM Ω B (ofTestFun B (φ k) (hφ k))) atTop (𝓝 0) := by
      simpa only [hu, Function.comp_def] using ((magGradCLM Ω B).continuous.tendsto u).comp hlim
    simpa only [eNorm_zero, Function.comp_def] using (continuous_eNorm.tendsto 0).comp hg
  have htend : Tendsto (fun k ↦
      ‖valueCLM Ω B u - valueCLM Ω B (ofTestFun B (φ k) (hφ k))‖ₑ +
        ENNReal.ofReal C₁R * (‖magGradCLM Ω B (ofTestFun B (φ k) (hφ k))‖ₑ +
          ENNReal.ofReal (Real.sqrt 2 * (K₁ / R)) *
            (‖valueCLM Ω B (ofTestFun B (φ k) (hφ k)) - valueCLM Ω B u‖ₑ +
              eLpNorm (valueCLM Ω B u) 2
                (volume.restrict ((Ω : Set (EuclideanSpace ℝ (Fin 2))) ∩ (ball 0 R)ᶜ)))))
      atTop (𝓝 (ENNReal.ofReal C₁R * (ENNReal.ofReal (Real.sqrt 2 * (K₁ / R)) *
        eLpNorm (valueCLM Ω B u) 2
          (volume.restrict ((Ω : Set (EuclideanSpace ℝ (Fin 2))) ∩ (ball 0 R)ᶜ))))) := by
    have h1 := htend_v2.add (tendsto_const_nhds (x := eLpNorm (valueCLM Ω B u) 2
      (volume.restrict ((Ω : Set (EuclideanSpace ℝ (Fin 2))) ∩ (ball 0 R)ᶜ))))
    rw [zero_add] at h1
    have h3 := htend_g.add (ENNReal.Tendsto.const_mul
      (a := ENNReal.ofReal (Real.sqrt 2 * (K₁ / R))) h1 (Or.inr ENNReal.ofReal_ne_top))
    rw [zero_add] at h3
    simpa only [zero_add] using
      htend_v1.add (ENNReal.Tendsto.const_mul (a := ENNReal.ofReal C₁R) h3
        (Or.inr ENNReal.ofReal_ne_top))
  have hle_R : eLpNorm (valueCLM Ω B u) 2
      (volume.restrict ((Ω : Set (EuclideanSpace ℝ (Fin 2))) ∩ ball 0 R)) ≤
      ENNReal.ofReal C₁R * (ENNReal.ofReal (Real.sqrt 2 * (K₁ / R)) *
        eLpNorm (valueCLM Ω B u) 2
          (volume.restrict ((Ω : Set (EuclideanSpace ℝ (Fin 2))) ∩ (ball 0 R)ᶜ))) := by
    refine ge_of_tendsto htend (Eventually.of_forall fun k ↦ ?_)
    have hsubL : eLpNorm (valueCLM Ω B u) 2
        (volume.restrict ((Ω : Set (EuclideanSpace ℝ (Fin 2))) ∩ ball 0 R)) ≤
        ‖valueCLM Ω B u - valueCLM Ω B (ofTestFun B (φ k) (hφ k))‖ₑ +
          eLpNorm (φ k) 2 (volume.restrict ((Ω : Set (EuclideanSpace ℝ (Fin 2))) ∩ ball 0 R)) := by
      refine (eLpNorm_sub_restrict_le ((Ω : Set _) ∩ ball 0 R) inter_subset_left
        (valueCLM Ω B u) (valueCLM Ω B (ofTestFun B (φ k) (hφ k)))).trans (add_le_add le_rfl ?_)
      rw [valueCLM_ofTestFun]
      have hae : ⇑(((hφ k).memLp 2).toLp (φ k)) =ᵐ[
          volume.restrict ((Ω : Set (EuclideanSpace ℝ (Fin 2))) ∩ ball 0 R)] φ k :=
        ae_mono (Measure.restrict_mono inter_subset_left le_rfl) ((hφ k).memLp 2).coeFn_toLp
      exact (eLpNorm_congr_ae hae).le
    have hae_k : (φ k : EuclideanSpace ℝ (Fin 2) → ℂ) =ᵐ[
        volume.restrict ((Ω : Set (EuclideanSpace ℝ (Fin 2))) ∩ (ball 0 R)ᶜ)]
        (valueCLM Ω B (ofTestFun B (φ k) (hφ k)) : EuclideanSpace ℝ (Fin 2) → ℂ) := by
      rw [valueCLM_ofTestFun]
      exact ae_mono (Measure.restrict_mono inter_subset_left le_rfl)
        ((hφ k).memLp 2).coeFn_toLp.symm
    have hsubR := (eLpNorm_congr_ae hae_k).trans_le
      (eLpNorm_sub_restrict_le ((Ω : Set _) ∩ (ball 0 R)ᶜ) inter_subset_left
        (valueCLM Ω B (ofTestFun B (φ k) (hφ k))) (valueCLM Ω B u))
    refine hsubL.trans (add_le_add le_rfl ?_)
    refine (eLpNorm_ball_le_of_testFun_annulus B hK₁_nn hK₁ hR (hφ k)).trans ?_
    gcongr
  have hC_le : C₁R * (Real.sqrt 2 * (K₁ / R)) ≤
      3 * poincareConst * (volume.real (ball (0 : EuclideanSpace ℝ (Fin 2)) 1)) ^ ((1 : ℝ) / 2) *
        (Real.sqrt 2 * K₁) := by
    have hfrac : (2 * R + 1) / R ≤ 3 := (div_le_iff₀ hRpos).mpr (by linarith)
    have hball_nn : 0 ≤ (volume.real (ball (0 : EuclideanSpace ℝ (Fin 2)) 1)) ^ ((1 : ℝ) / 2) :=
      Real.rpow_nonneg measureReal_nonneg _
    have hpc := poincareConst_pos.le
    calc C₁R * (Real.sqrt 2 * (K₁ / R))
        = poincareConst * ((2 * R + 1) / R) *
            (volume.real (ball (0 : EuclideanSpace ℝ (Fin 2)) 1)) ^ ((1 : ℝ) / 2) *
            (Real.sqrt 2 * K₁) := by simp only [C₁R]; ring
      _ ≤ poincareConst * 3 *
            (volume.real (ball (0 : EuclideanSpace ℝ (Fin 2)) 1)) ^ ((1 : ℝ) / 2) *
            (Real.sqrt 2 * K₁) := by gcongr
      _ = 3 * poincareConst *
            (volume.real (ball (0 : EuclideanSpace ℝ (Fin 2)) 1)) ^ ((1 : ℝ) / 2) *
            (Real.sqrt 2 * K₁) := by ring
  refine hle_R.trans ?_
  rw [← mul_assoc, ← ENNReal.ofReal_mul hC₁R_nn]
  gcongr

private theorem tendsto_eLpNorm_compl_ball_zero (Ω : Opens (EuclideanSpace ℝ (Fin 2)))
    (v : Lp ℂ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2))))) :
    Tendsto (fun n : ℕ ↦
      eLpNorm v 2 (volume.restrict ((Ω : Set (EuclideanSpace ℝ (Fin 2))) ∩
        (ball 0 ((n : ℝ) + 1))ᶜ))) atTop (𝓝 0) := by
  let μ : Measure (EuclideanSpace ℝ (Fin 2)) :=
    volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))
  let F : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ≥0∞ := fun n x ↦
    (ball (0 : EuclideanSpace ℝ (Fin 2)) ((n : ℝ) + 1))ᶜ.indicator (fun y ↦ ‖v y‖ₑ ^ (2 : ℝ)) x
  have hF_meas : ∀ n, AEMeasurable (F n) μ := fun n ↦
    (((Lp.aestronglyMeasurable v).aemeasurable.eNorm.pow_const 2).indicator
      measurableSet_ball.compl)
  have hF_anti : ∀ᵐ x ∂μ, Antitone (fun n ↦ F n x) := Eventually.of_forall fun x m n hmn ↦ by
    by_cases hx : x ∈ (ball (0 : EuclideanSpace ℝ (Fin 2)) ((n : ℝ) + 1))ᶜ
    · have hx' : x ∈ (ball (0 : EuclideanSpace ℝ (Fin 2)) ((m : ℝ) + 1))ᶜ :=
        compl_subset_compl.mpr (ball_subset_ball (by exact_mod_cast Nat.add_le_add_right hmn 1)) hx
      simp [F, hx, hx']
    · simp [F, hx]
  have hF_int : ∫⁻ x, F 0 x ∂μ ≠ ⊤ := by
    have hv_fin : ∫⁻ x, ‖v x‖ₑ ^ (2 : ℝ) ∂μ ≠ ⊤ := by
      have hv2 := Lp.eLpNorm_lt_top v
      rw [eLpNorm_eq_eLpNorm' (by norm_num) (by norm_num) (Lp.aestronglyMeasurable v),
        eLpNorm'_eq_lintegral_eNorm] at hv2
      simpa using (ENNReal.rpow_lt_top_iff_of_pos (by norm_num : (0 : ℝ) < 1 / 2)).mp
        (by simpa using hv2) |>.ne
    exact ne_top_of_le_ne_top hv_fin (lintegral_mono fun x ↦ indicator_le_self _ _ x)
  have hF_tend : ∀ᵐ x ∂μ, Tendsto (fun n ↦ F n x) atTop (𝓝 0) := Eventually.of_forall fun x ↦ by
    obtain ⟨N, hN⟩ := exists_nat_gt ‖x‖
    refine tendsto_atTop_of_eventually_const (i₀ := N) fun n hn ↦ ?_
    have hN' : (N : ℝ) ≤ n := by exact_mod_cast hn
    have hx : x ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) ((n : ℝ) + 1) :=
      mem_ball_zero_iff.mpr (by linarith)
    simp [F, hx]
  have hlin : Tendsto (fun n ↦ ∫⁻ x, F n x ∂μ) atTop (𝓝 0) := by
    simpa using lintegral_tendsto_of_tendsto_of_antitone hF_meas hF_anti hF_int hF_tend
  have hrpow : Tendsto (fun n ↦ (∫⁻ x, F n x ∂μ) ^ ((1 : ℝ) / 2)) atTop (𝓝 0) := by
    have h := (ENNReal.continuous_rpow_const (y := (1 : ℝ) / 2)).tendsto 0 |>.comp hlin
    rwa [ENNReal.zero_rpow_of_pos (by norm_num)] at h
  refine hrpow.congr fun n ↦ ?_
  have hasm : AEStronglyMeasurable v
      (volume.restrict ((Ω : Set (EuclideanSpace ℝ (Fin 2))) ∩
        (ball (0 : EuclideanSpace ℝ (Fin 2)) ((n : ℝ) + 1))ᶜ)) :=
    (Lp.aestronglyMeasurable v).mono_measure (Measure.restrict_mono inter_subset_left le_rfl)
  rw [eLpNorm_eq_eLpNorm' (by norm_num) (by norm_num) hasm, eLpNorm'_eq_lintegral_eNorm,
    show (2 : ℝ≥0∞).toReal = 2 by norm_num, one_div,
    show volume.restrict ((Ω : Set (EuclideanSpace ℝ (Fin 2))) ∩
      (ball (0 : EuclideanSpace ℝ (Fin 2)) ((n : ℝ) + 1))ᶜ) =
      μ.restrict (ball (0 : EuclideanSpace ℝ (Fin 2)) ((n : ℝ) + 1))ᶜ from by
      rw [Measure.restrict_restrict measurableSet_ball.compl, inter_comm],
    lintegral_indicator measurableSet_ball.compl]

private theorem valueCLM_eq_zero_of_magGradCLM_eq_zero
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))} {B : ℝ} {u : FormDomain Ω B}
    (hu : magGradCLM Ω B u = 0) : valueCLM Ω B u = 0 := by
  obtain ⟨K₁, hK₁_nn, hK₁⟩ := unitAnnulusBump_fderiv_bound
  let C₀ : ℝ := 3 * poincareConst *
    (volume.real (ball (0 : EuclideanSpace ℝ (Fin 2)) 1)) ^ ((1 : ℝ) / 2) *
    (Real.sqrt 2 * K₁)
  have htail := tendsto_eLpNorm_compl_ball_zero Ω (valueCLM Ω B u)
  have hball_zero : ∀ m : ℕ, eLpNorm (valueCLM Ω B u) 2
      (volume.restrict ((Ω : Set (EuclideanSpace ℝ (Fin 2))) ∩ ball 0 ((m : ℝ) + 1))) = 0 := by
    intro m
    have ht0 : Tendsto (fun n : ℕ ↦ ENNReal.ofReal C₀ * eLpNorm (valueCLM Ω B u) 2
        (volume.restrict ((Ω : Set (EuclideanSpace ℝ (Fin 2))) ∩
          (ball 0 ((n : ℝ) + 1))ᶜ))) atTop (𝓝 0) := by
      simpa only [mul_zero] using ENNReal.Tendsto.const_mul htail (Or.inr ENNReal.ofReal_ne_top)
    refine le_antisymm (le_of_tendsto_of_tendsto tendsto_const_nhds ht0 ?_) zero_le
    filter_upwards [eventually_ge_atTop m] with n hn
    have hsub : (Ω : Set (EuclideanSpace ℝ (Fin 2))) ∩ ball 0 ((m : ℝ) + 1) ⊆
        (Ω : Set (EuclideanSpace ℝ (Fin 2))) ∩ ball 0 ((n : ℝ) + 1) :=
      inter_subset_inter_right _ (ball_subset_ball (by exact_mod_cast Nat.add_le_add_right hn 1))
    exact (eLpNorm_mono_measure _ (Measure.restrict_mono hsub le_rfl)).trans
      (eLpNorm_ball_le_of_magGradCLM_eq_zero hu hK₁_nn hK₁ (by linarith))
  have hae0 : (valueCLM Ω B u : EuclideanSpace ℝ (Fin 2) → ℂ) =ᵐ[
      volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))] 0 := by
    have hball_ae : ∀ m : ℕ,
        ∀ᵐ x ∂(volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))),
          x ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) ((m : ℝ) + 1) → valueCLM Ω B u x = 0 := by
      intro m
      have hz := (eLpNorm_eq_zero_iff (by norm_num)).mp (hball_zero m)
      rw [show volume.restrict ((Ω : Set (EuclideanSpace ℝ (Fin 2))) ∩
          ball (0 : EuclideanSpace ℝ (Fin 2)) ((m : ℝ) + 1)) =
          (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))).restrict
            (ball (0 : EuclideanSpace ℝ (Fin 2)) ((m : ℝ) + 1)) from by
          rw [Measure.restrict_restrict measurableSet_ball, inter_comm]] at hz
      exact (ae_restrict_iff' measurableSet_ball).mp hz
    filter_upwards [ae_all_iff.mpr hball_ae] with x hx
    obtain ⟨m, hm⟩ := exists_nat_gt ‖x‖
    exact hx m (mem_ball_zero_iff.mpr (by linarith))
  exact Lp.ext (hae0.trans (Lp.coeFn_zero ℂ 2 _).symm)

private theorem eLpNorm_valueCLM_ofTestFun_restrict_le
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))} (B : ℝ) (S : Set (EuclideanSpace ℝ (Fin 2)))
    {φ : EuclideanSpace ℝ (Fin 2) → ℂ} (hφ : IsTestFunOn Ω φ) :
    eLpNorm (valueCLM Ω B (ofTestFun B φ hφ)) 2
        (volume.restrict ((Ω : Set (EuclideanSpace ℝ (Fin 2))) ∩ S)) ≤
      ENNReal.ofReal sobolevFourConst *
        (volume (Ω : Set (EuclideanSpace ℝ (Fin 2)))) ^ ((1 : ℝ) / 4) *
        (volume ((Ω : Set (EuclideanSpace ℝ (Fin 2))) ∩ S)) ^ ((1 : ℝ) / 4) *
        ‖magGradCLM Ω B (ofTestFun B φ hφ)‖ₑ := by
  let ΩS := (Ω : Set (EuclideanSpace ℝ (Fin 2))) ∩ S
  rw [valueCLM_ofTestFun]
  have hae : ⇑((hφ.memLp 2).toLp φ) =ᵐ[volume.restrict ΩS] φ :=
    ae_mono (Measure.restrict_mono inter_subset_left le_rfl) (hφ.memLp 2).coeFn_toLp
  rw [eLpNorm_congr_ae hae]
  have h1 := eLpNorm_le_eLpNorm_mul_rpow_measure_univ_of_pos (μ := volume.restrict ΩS)
    (f := φ) (p := 2) (q := 4) (by norm_num) (by positivity)
  rw [Measure.restrict_apply_univ,
    show 1 / (2 : ℝ≥0∞).toReal - 1 / (4 : ℝ≥0∞).toReal = (1 : ℝ) / 4 by norm_num] at h1
  have h2 : eLpNorm φ 4 (volume.restrict ΩS) ≤
      ENNReal.ofReal sobolevFourConst *
        (volume (Ω : Set (EuclideanSpace ℝ (Fin 2)))) ^ ((1 : ℝ) / 4) *
        ‖magGradCLM Ω B (ofTestFun B φ hφ)‖ₑ :=
    (eLpNorm_mono_measure φ (Measure.restrict_mono inter_subset_left le_rfl)).trans
      (eLpNorm_four_le_sobolevFourConst_of_isTestFunOn B hφ)
  refine h1.trans ((mul_le_mul_of_nonneg_right h2 zero_le).trans_eq (by ring))

private theorem tendsto_enorm_sub_zero_left {α E : Type*} [NormedAddCommGroup E]
    {l : Filter α} {f : α → E} {x : E} (hf : Tendsto f l (𝓝 x)) :
    Tendsto (fun k ↦ ‖x - f k‖ₑ) l (𝓝 0) := by
  have h1 := (ENNReal.continuous_ofReal.tendsto 0).comp (tendsto_iff_norm_sub_tendsto_zero.mp hf)
  rw [ENNReal.ofReal_zero] at h1
  exact h1.congr fun k ↦ by dsimp only [Function.comp_apply]; rw [norm_sub_rev, ofReal_norm]

private theorem tendsto_enorm_add_mul {α E F : Type*}
    [NormedAddCommGroup E] [NormedAddCommGroup F] {l : Filter α}
    {f : α → E} {x : E} (hf : Tendsto f l (𝓝 x))
    {g : α → F} {y : F} (hg : Tendsto g l (𝓝 y)) {C : ℝ≥0∞} (hC : C ≠ ⊤) :
    Tendsto (fun k ↦ ‖x - f k‖ₑ + C * ‖g k‖ₑ) l (𝓝 (C * ‖y‖ₑ)) := by
  have h := (tendsto_enorm_sub_zero_left hf).add
    (ENNReal.Tendsto.const_mul ((continuous_eNorm.tendsto y).comp hg) (Or.inr hC))
  simpa only [zero_add, Function.comp_def] using h

/-- Uniform `L²`-tail bound on `Ω ∩ S` for `u ∈ FormDomain Ω B`, derived from the `L⁴` diamagnetic
Sobolev inequality and Hölder's inequality. -/
theorem eLpNorm_valueCLM_restrict_le_of_volume_ne_top
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))} (B : ℝ) (u : FormDomain Ω B)
    {S : Set (EuclideanSpace ℝ (Fin 2))} (_hS : MeasurableSet S) :
    eLpNorm (valueCLM Ω B u) 2
        (volume.restrict ((Ω : Set (EuclideanSpace ℝ (Fin 2))) ∩ S)) ≤
      ENNReal.ofReal sobolevFourConst *
        (volume (Ω : Set (EuclideanSpace ℝ (Fin 2)))) ^ ((1 : ℝ) / 4) *
        (volume ((Ω : Set (EuclideanSpace ℝ (Fin 2))) ∩ S)) ^ ((1 : ℝ) / 4) *
        ‖magGradCLM Ω B u‖ₑ := by
  let ΩS := (Ω : Set (EuclideanSpace ℝ (Fin 2))) ∩ S
  by_cases hΩS0 : volume ΩS = 0
  · rw [Measure.restrict_eq_zero.mpr hΩS0, eLpNorm_measure_zero]; exact zero_le
  by_cases hmag0 : magGradCLM Ω B u = 0
  · rw [valueCLM_eq_zero_of_magGradCLM_eq_zero hmag0]
    have hae0 : ⇑(0 : Lp ℂ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2))))) =ᵐ[
        volume.restrict ΩS] 0 :=
      ae_mono (Measure.restrict_mono inter_subset_left le_rfl) (Lp.coeFn_zero ℂ 2 _)
    exact (eLpNorm_congr_ae hae0).trans_le (by simp)
  by_cases hΩ : volume (Ω : Set (EuclideanSpace ℝ (Fin 2))) = ⊤
  · have hpos1 : ENNReal.ofReal sobolevFourConst ≠ 0 :=
      (ENNReal.ofReal_pos.mpr sobolevFourConst_pos).ne'
    have hpos3 : (volume ΩS) ^ ((1 : ℝ) / 4) ≠ 0 := fun h0 ↦ by
      rw [ENNReal.rpow_eq_zero_iff] at h0
      rcases h0 with ⟨hzero, _⟩ | ⟨_, hneg⟩
      · exact hΩS0 hzero
      · norm_num at hneg
    have hpos4 : ‖magGradCLM Ω B u‖ₑ ≠ 0 := by simpa [eNorm_eq_zero] using hmag0
    rw [hΩ, ENNReal.top_rpow_of_pos (by norm_num), ENNReal.mul_top hpos1,
      ENNReal.top_mul hpos3, ENNReal.top_mul hpos4]
    exact le_top
  obtain ⟨φ, hφ, hlim⟩ := exists_seq_ofTestFun_tendsto u
  have hC_fin : ENNReal.ofReal sobolevFourConst *
      (volume (Ω : Set (EuclideanSpace ℝ (Fin 2)))) ^ ((1 : ℝ) / 4) *
      (volume ΩS) ^ ((1 : ℝ) / 4) ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hΩ))
      (ENNReal.rpow_ne_top_of_nonneg (by norm_num)
        (ne_top_of_le_ne_top hΩ (measure_mono inter_subset_left)))
  have htend := tendsto_enorm_add_mul
    (((valueCLM Ω B).continuous.tendsto u).comp hlim)
    (((magGradCLM Ω B).continuous.tendsto u).comp hlim) hC_fin
  exact ge_of_tendsto htend (Eventually.of_forall fun k ↦
    (eLpNorm_sub_restrict_le ΩS inter_subset_left (valueCLM Ω B u)
      (valueCLM Ω B (ofTestFun B (φ k) (hφ k)))).trans
      (add_le_add le_rfl (eLpNorm_valueCLM_ofTestFun_restrict_le B S (hφ k))))

/-- Coercivity of `sesqEnergyForm Ω B` on `FormDomain Ω B` when `volume (Ω : Set _) ≠ ⊤`. -/
theorem isSesqCoercive_sesqEnergyForm {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (hΩ : volume (Ω : Set (EuclideanSpace ℝ (Fin 2))) ≠ ⊤) (B : ℝ) :
    (sesqEnergyForm Ω B).IsSesqCoercive := by
  rw [ContinuousLinearMap.isSesqCoercive_iff]
  let K := poincareConst * (volume.real (Ω : Set (EuclideanSpace ℝ (Fin 2)))) ^ ((1 : ℝ) / 2)
  have hK : 0 ≤ K := mul_nonneg poincareConst_pos.le (Real.rpow_nonneg measureReal_nonneg _)
  refine ⟨(1 + K ^ 2)⁻¹, by positivity, fun u ↦ ?_⟩
  rw [sesqEnergyForm_apply, energyForm_self_eq_energy, RCLike.re_eq_complex_re,
    Complex.ofReal_re, energy_def]
  have hp := norm_valueCLM_le_of_volume_ne_top hΩ B u
  have hp_sq : ‖valueCLM Ω B u‖ ^ 2 ≤ K ^ 2 * ‖magGradCLM Ω B u‖ ^ 2 := by
    have h1 : ‖valueCLM Ω B u‖ ^ 2 ≤ (K * ‖magGradCLM Ω B u‖) ^ 2 :=
      sq_le_sq₀ (norm_nonneg _) (mul_nonneg hK (norm_nonneg _)) |>.mpr hp
    rwa [mul_pow] at h1
  have hnsq := norm_sq_formDomain u
  rw [inv_mul_le_iff₀ (by positivity)]
  linarith

/-! ### Section 2: Rellich–Kondrachov Compactness on Finite-Measure Open Sets -/

private def extendL2Univ (Ω : Opens (EuclideanSpace ℝ (Fin 2))) :
    Lp ℂ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))) →ₗᵢ[ℂ]
      Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 2))) :=
  (TauCeti.castLpₗᵢ Measure.restrict_univ).toLinearIsometry.comp
    (TauCeti.extendByZeroLpₗᵢ ℂ volume Ω.isOpen.measurableSet.nullMeasurableSet (subset_univ _))

private theorem coeFn_extendL2Univ (Ω : Opens (EuclideanSpace ℝ (Fin 2)))
    (f : Lp ℂ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2))))) :
    (extendL2Univ Ω f : EuclideanSpace ℝ (Fin 2) → ℂ) =ᵐ[volume]
      (Ω : Set (EuclideanSpace ℝ (Fin 2))).indicator f := by
  have h1 : (TauCeti.extendByZeroLpₗᵢ ℂ volume Ω.isOpen.measurableSet.nullMeasurableSet
      (subset_univ _) f : EuclideanSpace ℝ (Fin 2) → ℂ) =ᵐ[volume]
      (Ω : Set (EuclideanSpace ℝ (Fin 2))).indicator f := by
    simpa only [Measure.restrict_univ] using
      TauCeti.coeFn_extendByZeroLpₗᵢ (𝕜 := ℂ) (μ := volume)
        Ω.isOpen.measurableSet.nullMeasurableSet (subset_univ _) f
  filter_upwards [h1] with x hx
  exact (TauCeti.coeFn_castLpₗᵢ (𝕜 := ℂ) Measure.restrict_univ _ x).trans hx

private theorem extendL2Univ_toLp {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    {φ : EuclideanSpace ℝ (Fin 2) → ℂ} (hφ : IsTestFunOn Ω φ) :
    (extendL2Univ Ω ((hφ.memLp 2).toLp φ) : EuclideanSpace ℝ (Fin 2) → ℂ) =ᵐ[volume] φ := by
  refine (coeFn_extendL2Univ Ω _).trans ?_
  have hae : ∀ᵐ x ∂volume,
      x ∈ (Ω : Set (EuclideanSpace ℝ (Fin 2))) → (hφ.memLp 2).toLp φ x = φ x :=
    (ae_restrict_iff' Ω.isOpen.measurableSet).mp (hφ.memLp 2).coeFn_toLp
  filter_upwards [hae] with x hx
  by_cases hxΩ : x ∈ (Ω : Set (EuclideanSpace ℝ (Fin 2)))
  · rw [indicator_of_mem hxΩ, hx hxΩ]
  · rw [indicator_of_notMem hxΩ, hφ.eq_zero_of_notMem hxΩ]

private theorem memLp_mulUnit {μ : Measure (EuclideanSpace ℝ (Fin 2))}
    (g : EuclideanSpace ℝ (Fin 2) → ℂ) (hg : Continuous g) (hb : ∀ x, ‖g x‖ ≤ 1)
    (f : Lp ℂ 2 μ) : MemLp (fun x ↦ g x * f x) 2 μ :=
  (Lp.memLp f).mono (hg.aestronglyMeasurable.mul (Lp.aestronglyMeasurable f))
    (Eventually.of_forall fun x ↦ by
      calc ‖g x * f x‖ = ‖g x‖ * ‖f x‖ := norm_mul _ _
        _ ≤ 1 * ‖f x‖ := mul_le_mul_of_nonneg_right (hb x) (norm_nonneg _)
        _ = ‖f x‖ := one_mul _)

private def mulUnitCLM {μ : Measure (EuclideanSpace ℝ (Fin 2))}
    (g : EuclideanSpace ℝ (Fin 2) → ℂ) (hg : Continuous g) (hb : ∀ x, ‖g x‖ ≤ 1) :
    Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ (memLp_mulUnit g hg hb f).toLp (fun x ↦ g x * f x)
      map_add' := fun f₁ f₂ ↦ by
        apply Lp.ext
        filter_upwards [(memLp_mulUnit g hg hb (f₁ + f₂)).coeFn_toLp,
          Lp.coeFn_add ((memLp_mulUnit g hg hb f₁).toLp _)
            ((memLp_mulUnit g hg hb f₂).toLp _),
          (memLp_mulUnit g hg hb f₁).coeFn_toLp,
          (memLp_mulUnit g hg hb f₂).coeFn_toLp, Lp.coeFn_add f₁ f₂] with x h1 h2 h3 h4 h5
        rw [h1, h2, Pi.add_apply, h3, h4, h5, Pi.add_apply, mul_add]
      map_smul' := fun c f ↦ by
        apply Lp.ext
        filter_upwards [(memLp_mulUnit g hg hb (c • f)).coeFn_toLp,
          Lp.coeFn_smul c ((memLp_mulUnit g hg hb f).toLp _),
          (memLp_mulUnit g hg hb f).coeFn_toLp, Lp.coeFn_smul c f] with x h1 h2 h3 h4
        rw [RingHom.id_apply, h1, h2, Pi.smul_apply, h3, h4, Pi.smul_apply, smul_eq_mul,
          smul_eq_mul, mul_left_comm] }
    1
    fun f ↦ by
      rw [one_mul, Lp.norm_def, Lp.norm_def]
      refine ENNReal.toReal_mono (Lp.eLpNorm_ne_top f) ?_
      refine (eLpNorm_congr_ae (memLp_mulUnit g hg hb f).coeFn_toLp).trans_le
        (eLpNorm_mono (memLp_mulUnit g hg hb f).aestronglyMeasurable fun x ↦ ?_)
      simpa only [norm_mul, one_mul] using mul_le_mul_of_nonneg_right (hb x) (norm_nonneg (f x))

private theorem norm_mulUnitCLM_le {μ : Measure (EuclideanSpace ℝ (Fin 2))}
    (g : EuclideanSpace ℝ (Fin 2) → ℂ) (hg : Continuous g) (hb : ∀ x, ‖g x‖ ≤ 1)
    (f : Lp ℂ 2 μ) : ‖mulUnitCLM g hg hb f‖ ≤ ‖f‖ := by
  dsimp only [mulUnitCLM]
  exact (ContinuousLinearMap.le_opNorm _ f).trans
    (mul_le_of_le_one_left (norm_nonneg f) (LinearMap.mkContinuous_norm_le _ zero_le_one _))

private theorem coeFn_mulUnitCLM {μ : Measure (EuclideanSpace ℝ (Fin 2))}
    (g : EuclideanSpace ℝ (Fin 2) → ℂ) (hg : Continuous g) (hb : ∀ x, ‖g x‖ ≤ 1)
    (f : Lp ℂ 2 μ) :
    (mulUnitCLM g hg hb f : EuclideanSpace ℝ (Fin 2) → ℂ) =ᵐ[μ] fun x ↦ g x * f x :=
  (memLp_mulUnit g hg hb f).coeFn_toLp

private theorem isCompactOperator_of_comp_linearIsometry {V H H' : Type*}
    [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup H'] [NormedSpace ℂ H']
    (L : H →ₗᵢ[ℂ] H') {T : V →L[ℂ] H}
    (hcomp : IsCompactOperator (L.toContinuousLinearMap.comp T)) :
    IsCompactOperator T := by
  have h1 := (isCompactOperator_iff_isCompact_closure_image_ball
    ((L.toContinuousLinearMap.comp T : V →L[ℂ] H') : V →ₗ[ℂ] H') one_pos).mp hcomp
  refine (isCompactOperator_iff_isCompact_closure_image_ball (T : V →ₗ[ℂ] H) one_pos).mpr ?_
  have htbL : TotallyBounded (L '' (T '' ball 0 1)) := by
    rw [show L '' (T '' ball 0 1) =
        ((L.toContinuousLinearMap.comp T : V →L[ℂ] H') : V →ₗ[ℂ] H') '' ball 0 1 from by
      ext y; simp [Set.mem_image]]
    exact h1.totallyBounded.subset subset_closure
  have htb : TotallyBounded (T '' ball 0 1) := by
    rw [Metric.totallyBounded_iff]
    intro ε hε
    obtain ⟨t, ht_sub, ht_fin, ht_cov⟩ := Metric.finite_approx_of_totallyBounded htbL ε hε
    have ht_pre : ∀ y ∈ t, ∃ x ∈ T '' ball 0 1, L x = y := fun y hy ↦ ht_sub hy
    choose pre hpre_mem hpre_eq using ht_pre
    have : Finite t := ht_fin.to_subtype
    refine ⟨range (fun y : t ↦ pre y.val y.property), finite_range _, fun x hx ↦ ?_⟩
    have hLx : L x ∈ ⋃ y ∈ t, ball y ε := ht_cov (mem_image_of_mem L hx)
    simp only [mem_iUnion, mem_ball, mem_range, exists_prop, exists_exists_eq_and] at hLx ⊢
    obtain ⟨y, hy, hdist⟩ := hLx
    exact ⟨⟨y, hy⟩, by rwa [← L.isometry.dist_eq, hpre_eq y hy]⟩
  exact htb.closure.isCompact_of_isClosed isClosed_closure

private theorem norm_fderiv_testFun_le (B : ℝ) {φ : EuclideanSpace ℝ (Fin 2) → ℂ}
    (_hφ : ContDiff ℝ (∞ : ℕ∞ω) φ) (x : EuclideanSpace ℝ (Fin 2)) :
    ‖fderiv ℝ φ x‖ ≤ 2 * ‖magGrad B φ x‖ + |B| * ‖x‖ * ‖φ x‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  have hfv : fderiv ℝ φ x v =
      (v 0 : ℂ) * partialDeriv 0 φ x + (v 1 : ℂ) * partialDeriv 1 φ x := by
    rw [fderiv_euclideanSpace_two (fderiv ℝ φ x) v, partialDeriv_def, partialDeriv_def,
      Complex.real_smul, Complex.real_smul]
  have hp : ∀ j : Fin 2, ‖partialDeriv j φ x‖ ≤ ‖magGrad B φ x‖ + |B| / 2 * ‖x‖ * ‖φ x‖ := by
    intro j
    have hid : partialDeriv j φ x =
        Complex.I * magGrad B φ x j - Complex.I * (vecPotential B x j : ℂ) * φ x := by
      rw [magGrad_apply, show Complex.I * (-Complex.I * partialDeriv j φ x +
          (vecPotential B x j : ℂ) * φ x) - Complex.I * (vecPotential B x j : ℂ) * φ x =
        -(Complex.I ^ 2) * partialDeriv j φ x by ring, Complex.I_sq]; ring
    have hj_le := PiLp.norm_apply_le (magGrad B φ x) j
    have hA_le : |vecPotential B x j| ≤ |B| / 2 * ‖x‖ := by
      rw [← norm_vecPotential B x]; simpa using PiLp.norm_apply_le (vecPotential B x) j
    rw [hid]; refine (norm_sub_le _ _).trans ?_
    simp only [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]; gcongr
  have hv0 : |v 0| ≤ ‖v‖ := by simpa using PiLp.norm_apply_le v 0
  have hv1 : |v 1| ≤ ‖v‖ := by simpa using PiLp.norm_apply_le v 1
  rw [hfv]; refine (norm_add_le _ _).trans ?_
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  calc |v 0| * ‖partialDeriv 0 φ x‖ + |v 1| * ‖partialDeriv 1 φ x‖
      ≤ ‖v‖ * (‖magGrad B φ x‖ + |B| / 2 * ‖x‖ * ‖φ x‖) +
          ‖v‖ * (‖magGrad B φ x‖ + |B| / 2 * ‖x‖ * ‖φ x‖) := by
        gcongr <;> [exact hp 0; exact hp 1]
    _ = (2 * ‖magGrad B φ x‖ + |B| * ‖x‖ * ‖φ x‖) * ‖v‖ := by ring

private def radialBump (R : ℝ) (hR : 0 < R) : ContDiffBump (0 : EuclideanSpace ℝ (Fin 2)) :=
  ⟨R, R + 1, hR, by linarith⟩

private theorem radialBump_rOut (R : ℝ) (hR : 0 < R) : (radialBump R hR).rOut = R + 1 := rfl

private theorem radialBump_eq_zero_of_notMem_closedBall {R : ℝ} (_hR : 0 < R)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∉ closedBall (0 : EuclideanSpace ℝ (Fin 2)) (R + 1)) :
    radialBump R _hR x = 0 := by
  by_contra hne
  have hmem : x ∈ Function.support (radialBump R _hR) := mem_support.mpr hne
  rw [(radialBump R _hR).support_eq, radialBump_rOut] at hmem
  exact hx (ball_subset_closedBall hmem)

private def radialBumpFun (R : ℝ) (hR : 0 < R) (x : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  ((radialBump R hR x : ℝ) : ℂ)

private theorem contDiff_radialBumpFun (R : ℝ) (hR : 0 < R) :
    ContDiff ℝ (∞ : ℕ∞ω) (radialBumpFun R hR) :=
  Complex.ofRealCLM.contDiff.comp ((radialBump R hR).contDiff (n := ⊤))

private theorem norm_radialBumpFun_le (R : ℝ) (hR : 0 < R) (x : EuclideanSpace ℝ (Fin 2)) :
    ‖radialBumpFun R hR x‖ ≤ 1 := by
  rw [radialBumpFun, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (radialBump R hR).nonneg]
  exact (radialBump R hR).le_one

private def radialCutoffOp (Ω : Opens (EuclideanSpace ℝ (Fin 2))) (B R : ℝ) (hR : 0 < R) :
    FormDomain Ω B →L[ℂ] Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 2))) :=
  (mulUnitCLM (radialBumpFun R hR) (contDiff_radialBumpFun R hR).continuous
    (norm_radialBumpFun_le R hR)).comp
    ((extendL2Univ Ω).toContinuousLinearMap.comp (valueCLM Ω B))

private theorem norm_radialCutoffOp_le (Ω : Opens (EuclideanSpace ℝ (Fin 2))) (B R : ℝ)
    (hR : 0 < R) (u : FormDomain Ω B) :
    ‖radialCutoffOp Ω B R hR u‖ ≤ ‖u‖ := by
  dsimp only [radialCutoffOp, ContinuousLinearMap.comp_apply,
    LinearIsometry.coe_toContinuousLinearMap]
  calc ‖mulUnitCLM (radialBumpFun R hR) (contDiff_radialBumpFun R hR).continuous
          (norm_radialBumpFun_le R hR) (extendL2Univ Ω (valueCLM Ω B u))‖
      ≤ ‖extendL2Univ Ω (valueCLM Ω B u)‖ :=
        norm_mulUnitCLM_le (radialBumpFun R hR) (contDiff_radialBumpFun R hR).continuous
          (norm_radialBumpFun_le R hR) _
    _ = ‖valueCLM Ω B u‖ := (extendL2Univ Ω).norm_map _
    _ ≤ ‖u‖ := norm_valueCLM_le_norm u

private theorem radialCutoffOp_ofTestFun_ae (Ω : Opens (EuclideanSpace ℝ (Fin 2))) (B R : ℝ)
    (hR : 0 < R) {φ : EuclideanSpace ℝ (Fin 2) → ℂ} (hφ : IsTestFunOn Ω φ) :
    (radialCutoffOp Ω B R hR (ofTestFun B φ hφ) : EuclideanSpace ℝ (Fin 2) → ℂ) =ᵐ[volume]
      fun x ↦ radialBumpFun R hR x * φ x := by
  dsimp only [radialCutoffOp, ContinuousLinearMap.comp_apply,
    LinearIsometry.coe_toContinuousLinearMap]
  rw [valueCLM_ofTestFun]
  filter_upwards [coeFn_mulUnitCLM (radialBumpFun R hR) (contDiff_radialBumpFun R hR).continuous
    (norm_radialBumpFun_le R hR) _, extendL2Univ_toLp hφ] with x hx1 hx2
  rw [hx1, hx2]

private theorem hasCompactSupport_fderiv_radialBumpFun (R : ℝ) (hR : 0 < R) :
    HasCompactSupport (fun x ↦ fderiv ℝ (radialBumpFun R hR) x) :=
  HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) (R + 1)) fun x hx ↦ by
      rw [mem_support] at hx
      by_contra hxB
      have hev : radialBumpFun R hR =ᶠ[𝓝 x] 0 := by
        filter_upwards [(isClosed_closedBall.isOpen_compl).mem_nhds hxB] with y hy
        simp [radialBumpFun, radialBump_eq_zero_of_notMem_closedBall hR hy]
      exact hx (by rw [hev.fderiv_eq]; simp)

private theorem eLpNorm_fderiv_cutoff_mul_le {Ω : Opens (EuclideanSpace ℝ (Fin 2))} (B R : ℝ)
    (hR : 0 < R) {Kχ : ℝ} (hKχ : ∀ x, ‖fderiv ℝ (radialBumpFun R hR) x‖ ≤ Kχ)
    {φ : EuclideanSpace ℝ (Fin 2) → ℂ} (hφ : IsTestFunOn Ω φ)
    (hnorm : ‖ofTestFun B φ hφ‖ ≤ 2) :
    eLpNorm (fderiv ℝ (fun x ↦ radialBumpFun R hR x * φ x)) 2 volume ≤
      2 * ENNReal.ofReal (max 0 Kχ + |B| * (R + 1)) + 4 := by
  obtain ⟨hφ_cd, _, hφ_ts⟩ := isTestFunOn_iff.mp hφ
  let gC := radialBumpFun R hR
  have hgC_cd := contDiff_radialBumpFun R hR
  let ψ : EuclideanSpace ℝ (Fin 2) → ℂ := fun x ↦ gC x * φ x
  let K0 : ℝ := max 0 Kχ + |B| * (R + 1)
  have hK0 : 0 ≤ K0 := by positivity
  have hts_gC : tsupport gC ⊆ closedBall (0 : EuclideanSpace ℝ (Fin 2)) (R + 1) := by
    refine closure_minimal (fun y hy ↦ ?_) isClosed_closedBall
    by_contra hyB
    exact mem_support.mp hy (by
      simp [gC, radialBumpFun, radialBump_eq_zero_of_notMem_closedBall hR hyB])
  have hfderiv_pt : ∀ x,
      ‖fderiv ℝ ψ x‖ ≤ K0 * (Ω : Set _).indicator (fun y ↦ ‖φ y‖) x +
        2 * (Ω : Set _).indicator (fun y ↦ ‖magGrad B φ y‖) x := by
    intro x
    by_cases hxΩ : x ∈ (Ω : Set (EuclideanSpace ℝ (Fin 2)))
    · rw [indicator_of_mem hxΩ, indicator_of_mem hxΩ]
      by_cases hxB : x ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) (R + 1)
      · have hdψ : HasFDerivAt ψ (gC x • fderiv ℝ φ x + φ x • fderiv ℝ gC x) x := by
          simpa only [ψ, Pi.mul_def, add_comm] using
            (hgC_cd.differentiable (by simp) x).hasFDerivAt.mul
              ((hφ_cd.differentiable (by simp) x).hasFDerivAt)
        rw [hdψ.fderiv]
        have hg1 : ‖gC x‖ ≤ 1 := norm_radialBumpFun_le R hR x
        have hxr : ‖x‖ ≤ R + 1 := by simpa [mem_closedBall_zero_iff] using hxB
        calc ‖gC x • fderiv ℝ φ x + φ x • fderiv ℝ gC x‖
            ≤ ‖gC x‖ * ‖fderiv ℝ φ x‖ + ‖fderiv ℝ gC x‖ * ‖φ x‖ := by
              refine (norm_add_le _ _).trans (add_le_add (norm_smul_le _ _) ?_)
              rw [norm_smul, mul_comm]
          _ ≤ 1 * (2 * ‖magGrad B φ x‖ + |B| * (R + 1) * ‖φ x‖) + max 0 Kχ * ‖φ x‖ := by
              gcongr
              · exact (norm_fderiv_testFun_le B hφ_cd x).trans (by gcongr)
              · exact (hKχ x).trans (le_max_right 0 Kχ)
          _ = K0 * ‖φ x‖ + 2 * ‖magGrad B φ x‖ := by dsimp [K0]; ring
      · have hnot : x ∉ tsupport ψ :=
          fun hts ↦ hxB (hts_gC ((tsupport_mul_subset_left (f := gC) (g := φ)) hts))
        rw [(notMem_tsupport_iff_eventuallyEq.mp hnot).fderiv_eq]
        simp only [fderiv_zero, Pi.zero_apply, norm_zero]; positivity
    · have hnot : x ∉ tsupport ψ :=
        fun hts ↦ hxΩ (hφ_ts ((tsupport_mul_subset_right (f := gC) (g := φ)) hts))
      rw [(notMem_tsupport_iff_eventuallyEq.mp hnot).fderiv_eq,
        indicator_of_notMem hxΩ, indicator_of_notMem hxΩ]; simp
  have hfderiv_asm : AEStronglyMeasurable (fderiv ℝ ψ) volume :=
    ((hgC_cd.mul hφ_cd).fderiv_right (m := 0) (by simp)).continuous.aestronglyMeasurable
  calc eLpNorm (fderiv ℝ ψ) 2 volume
      ≤ eLpNorm (fun x ↦ K0 * (Ω : Set _).indicator (fun y ↦ ‖φ y‖) x +
          2 * (Ω : Set _).indicator (fun y ↦ ‖magGrad B φ y‖) x) 2 volume :=
        eLpNorm_mono_real hfderiv_asm hfderiv_pt
    _ ≤ eLpNorm (fun x ↦ K0 * (Ω : Set _).indicator (fun y ↦ ‖φ y‖) x) 2 volume +
          eLpNorm (fun x ↦ (2 : ℝ) *
            (Ω : Set _).indicator (fun y ↦ ‖magGrad B φ y‖) x) 2 volume :=
        eLpNorm_add_le one_le_two
    _ = ENNReal.ofReal K0 * eLpNorm φ 2 (volume.restrict (Ω : Set _)) +
          2 * eLpNorm (magGrad B φ) 2 (volume.restrict (Ω : Set _)) := by
        have hsm1 : (fun x ↦ K0 * (Ω : Set _).indicator (fun y ↦ ‖φ y‖) x) =
            K0 • (Ω : Set _).indicator (fun y ↦ ‖φ y‖) := rfl
        have hsm2 : (fun x ↦ (2 : ℝ) * (Ω : Set _).indicator (fun y ↦ ‖magGrad B φ y‖) x) =
            (2 : ℝ) • (Ω : Set _).indicator (fun y ↦ ‖magGrad B φ y‖) := rfl
        rw [hsm1, hsm2, eLpNorm_const_smul, eLpNorm_const_smul, Real.eNorm_eq_ofReal hK0,
          Real.eNorm_eq_ofReal zero_le_two, ENNReal.ofReal_ofNat,
          eLpNorm_indicator_eq_eLpNorm_restrict Ω.isOpen.measurableSet.nullMeasurableSet,
          eLpNorm_indicator_eq_eLpNorm_restrict Ω.isOpen.measurableSet.nullMeasurableSet,
          eLpNorm_norm _ (hφ.memLp 2).aestronglyMeasurable,
          eLpNorm_norm _ (hφ.memLp_magGrad B 2).aestronglyMeasurable]
    _ = ENNReal.ofReal K0 * ‖valueCLM Ω B (ofTestFun B φ hφ)‖ₑ +
          2 * ‖magGradCLM Ω B (ofTestFun B φ hφ)‖ₑ := by
        rw [valueCLM_ofTestFun, magGradCLM_ofTestFun, Lp.eNorm_def, Lp.eNorm_def,
          eLpNorm_congr_ae (hφ.memLp 2).coeFn_toLp,
          eLpNorm_congr_ae (hφ.memLp_magGrad B 2).coeFn_toLp]
    _ ≤ ENNReal.ofReal K0 * 2 + 2 * 2 := by
        have hv2 : ‖valueCLM Ω B (ofTestFun B φ hφ)‖ₑ ≤ 2 := by
          rw [← ofReal_norm]; exact (ENNReal.ofReal_le_ofReal
            ((norm_valueCLM_le_norm (ofTestFun B φ hφ)).trans hnorm)).trans (by norm_num)
        have hg2 : ‖magGradCLM Ω B (ofTestFun B φ hφ)‖ₑ ≤ 2 := by
          rw [← ofReal_norm]; exact (ENNReal.ofReal_le_ofReal
            ((norm_magGradCLM_le_norm (ofTestFun B φ hφ)).trans hnorm)).trans (by norm_num)
        gcongr
    _ = 2 * ENNReal.ofReal K0 + 4 := by ring

private theorem eLpNorm_radialCutoffOp_add_sub_le {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (B R : ℝ) (hR : 0 < R) {Kχ : ℝ} (hKχ : ∀ x, ‖fderiv ℝ (radialBumpFun R hR) x‖ ≤ Kχ)
    {φ : EuclideanSpace ℝ (Fin 2) → ℂ} (hφ : IsTestFunOn Ω φ)
    (hnorm : ‖ofTestFun B φ hφ‖ ≤ 2) {ε : ℝ≥0∞} {h : EuclideanSpace ℝ (Fin 2)}
    (hh : ‖h‖ < min 1 ((min ε 1) /
      ((2 * ENNReal.ofReal (max 0 Kχ + |B| * (R + 1)) + 4) + 1)).toReal) :
    eLpNorm (fun x ↦ radialCutoffOp Ω B R hR (ofTestFun B φ hφ) (x + h) -
        radialCutoffOp Ω B R hR (ofTestFun B φ hφ) x) 2 volume ≤ ε := by
  let Mgrad : ℝ≥0∞ := 2 * ENNReal.ofReal (max 0 Kχ + |B| * (R + 1)) + 4
  have hMgrad_fin : Mgrad ≠ ⊤ := by simp [Mgrad, ENNReal.mul_ne_top]
  obtain ⟨hφ_cd, _, _⟩ := isTestFunOn_iff.mp hφ
  let ψ : EuclideanSpace ℝ (Fin 2) → ℂ := fun x ↦ radialBumpFun R hR x * φ x
  have hψ_cd : ContDiff ℝ (∞ : ℕ∞ω) ψ := (contDiff_radialBumpFun R hR).mul hφ_cd
  have hae_ψ := radialCutoffOp_ofTestFun_ae Ω B R hR hφ
  have hae_tr : (fun x ↦ radialCutoffOp Ω B R hR (ofTestFun B φ hφ) (x + h) -
      radialCutoffOp Ω B R hR (ofTestFun B φ hφ) x) =ᵐ[volume] fun x ↦ ψ (x + h) - ψ x := by
    filter_upwards [(measurePreserving_add_right volume h).quasiMeasurePreserving.ae_eq_comp
      hae_ψ, hae_ψ] with x hx1 hx2
    dsimp only [Function.comp_apply] at hx1; rw [hx1, hx2]
  rw [eLpNorm_congr_ae hae_tr]
  have hinc := (hψ_cd.of_le (by simp)).eLpNorm_comp_add_sub_le_mul_eLpNorm_fderiv
    (mu := volume) (p := 2) one_le_two h
  have hdψ_bound := eLpNorm_fderiv_cutoff_mul_le B R hR hKχ hφ hnorm
  have hh_le : ‖h‖ₑ ≤ (min ε 1) / (Mgrad + 1) := by
    have hmin_ne : min ε 1 ≠ ⊤ := (lt_of_le_of_lt (min_le_right ε 1) ENNReal.one_lt_top).ne
    rw [← ofReal_norm]
    exact (ENNReal.ofReal_le_ofReal (hh.le.trans (min_le_right _ _))).trans_eq
      (ENNReal.ofReal_toReal (ENNReal.div_ne_top hmin_ne (by simp)))
  calc eLpNorm (fun x ↦ ψ (x + h) - ψ x) 2 volume
      ≤ ‖h‖ₑ * eLpNorm (fderiv ℝ ψ) 2 volume := hinc
    _ ≤ ((min ε 1) / (Mgrad + 1)) * (Mgrad + 1) :=
        mul_le_mul' hh_le (hdψ_bound.trans le_self_add)
    _ = min ε 1 := ENNReal.div_mul_cancel (by positivity)
        (ENNReal.add_ne_top.mpr ⟨hMgrad_fin, ENNReal.one_ne_top⟩)
    _ ≤ ε := min_le_left _ _

private theorem isCompactOperator_radialCutoffOp (Ω : Opens (EuclideanSpace ℝ (Fin 2)))
    (B R : ℝ) (hR : 0 < R) :
    IsCompactOperator (radialCutoffOp Ω B R hR) := by
  obtain ⟨Kχ, hKχ⟩ := (hasCompactSupport_fderiv_radialBumpFun R hR).exists_bound_of_continuous
    (((contDiff_radialBumpFun R hR).fderiv_right (m := (∞ : ℕ∞ω)) (by simp)).continuous)
  let Mgrad : ℝ≥0∞ := 2 * ENNReal.ofReal (max 0 Kχ + |B| * (R + 1)) + 4
  have hMgrad_fin : Mgrad ≠ ⊤ := by simp [Mgrad, ENNReal.mul_ne_top]
  let Stest : Set (Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 2)))) :=
    {f | ∃ (φ : EuclideanSpace ℝ (Fin 2) → ℂ) (hφ : IsTestFunOn Ω φ),
      ‖ofTestFun B φ hφ‖ ≤ 2 ∧ f = radialCutoffOp Ω B R hR (ofTestFun B φ hφ)}
  have hcomp_S : IsCompact (closure Stest) := by
    refine TauCeti.isCompact_closure_of_comp_add_sub_of_isBounded_of_ae_eq_zero_compl
      (p := 2) (by norm_num) (s := closedBall (0 : EuclideanSpace ℝ (Fin 2)) (R + 1))
      isBounded_closedBall ?_ (M := 2) (by norm_num) ?_ ?_
    · rintro f ⟨φ, hφ, -, rfl⟩
      filter_upwards [radialCutoffOp_ofTestFun_ae Ω B R hR hφ] with x hx hxnot
      rw [hx]; simp [radialBumpFun, radialBump_eq_zero_of_notMem_closedBall hR hxnot]
    · rintro f ⟨φ, hφ, hnorm, rfl⟩
      rw [← Lp.eNorm_def, ← ofReal_norm]
      exact (ENNReal.ofReal_le_ofReal ((norm_radialCutoffOp_le Ω B R hR _).trans hnorm)).trans
        (by norm_num)
    · intro ε hε
      have hmin_pos : 0 < min ε 1 := lt_min hε zero_lt_one
      have hmin_ne : min ε 1 ≠ ⊤ := (lt_of_le_of_lt (min_le_right ε 1) ENNReal.one_lt_top).ne
      have hδ_enn : 0 < (min ε 1) / (Mgrad + 1) :=
        ENNReal.div_pos hmin_pos.ne' (ENNReal.add_ne_top.mpr ⟨hMgrad_fin, ENNReal.one_ne_top⟩)
      refine ⟨min 1 ((min ε 1) / (Mgrad + 1)).toReal,
        lt_min one_pos (ENNReal.toReal_pos hδ_enn.ne' (ENNReal.div_ne_top hmin_ne (by simp))), ?_⟩
      rintro f ⟨φ, hφ, hnorm, rfl⟩ h hh
      exact eLpNorm_radialCutoffOp_add_sub_le B R hR hKχ hφ hnorm hh
  refine (isCompactOperator_iff_isCompact_closure_image_ball
    ((radialCutoffOp Ω B R hR : FormDomain Ω B →L[ℂ] _) :
      FormDomain Ω B →ₗ[ℂ] Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 2))))
    one_pos).mpr ?_
  refine hcomp_S.of_isClosed_subset isClosed_closure (closure_minimal ?_ isClosed_closure)
  rintro _ ⟨u, hu, rfl⟩
  rw [mem_ball_zero_iff] at hu
  obtain ⟨φ, hφ, hlim⟩ := exists_seq_ofTestFun_tendsto u
  have hev : ∀ᶠ k in atTop, ‖ofTestFun B (φ k) (hφ k)‖ ≤ 2 :=
    ((continuous_norm.tendsto u).comp hlim).eventually (ge_mem_nhds (by linarith))
  refine mem_closure_of_tendsto (((radialCutoffOp Ω B R hR).continuous.tendsto u).comp hlim) ?_
  filter_upwards [hev] with k hk
  exact ⟨φ k, hφ k, hk, rfl⟩

private theorem coeFn_radialCutoffOp_sub (Ω : Opens (EuclideanSpace ℝ (Fin 2))) (B R : ℝ)
    (hR : 0 < R) (u : FormDomain Ω B) :
    ((radialCutoffOp Ω B R hR -
        (extendL2Univ Ω).toContinuousLinearMap.comp (valueCLM Ω B)) u :
        EuclideanSpace ℝ (Fin 2) → ℂ) =ᵐ[volume]
      fun x ↦ (radialBumpFun R hR x - 1) *
        (Ω : Set (EuclideanSpace ℝ (Fin 2))).indicator (valueCLM Ω B u) x := by
  rw [sub_apply]
  dsimp only [radialCutoffOp, ContinuousLinearMap.comp_apply,
    LinearIsometry.coe_toContinuousLinearMap]
  filter_upwards [Lp.coeFn_sub
      (mulUnitCLM (radialBumpFun R hR) (contDiff_radialBumpFun R hR).continuous
        (norm_radialBumpFun_le R hR) (extendL2Univ Ω (valueCLM Ω B u)))
      (extendL2Univ Ω (valueCLM Ω B u)),
    coeFn_mulUnitCLM (radialBumpFun R hR) (contDiff_radialBumpFun R hR).continuous
      (norm_radialBumpFun_le R hR) (extendL2Univ Ω (valueCLM Ω B u)),
    coeFn_extendL2Univ Ω (valueCLM Ω B u)] with x hx1 hx2 hx3
  rw [hx1, Pi.sub_apply, hx2, hx3, sub_mul, one_mul]

private theorem opNorm_radialCutoffOp_sub_le {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (hΩ : volume (Ω : Set (EuclideanSpace ℝ (Fin 2))) ≠ ⊤) (B : ℝ) (n : ℕ) :
    ‖radialCutoffOp Ω B ((n : ℝ) + 1) (by positivity) -
        (extendL2Univ Ω).toContinuousLinearMap.comp (valueCLM Ω B)‖ ≤
      sobolevFourConst *
        (volume.real (Ω : Set (EuclideanSpace ℝ (Fin 2)))) ^ ((1 : ℝ) / 4) *
        (volume.real ((Ω : Set (EuclideanSpace ℝ (Fin 2))) ∩
          (ball 0 ((n : ℝ) + 1))ᶜ)) ^ ((1 : ℝ) / 4) := by
  let R : ℝ := (n : ℝ) + 1
  have hR : 0 < R := by positivity
  let S := (ball (0 : EuclideanSpace ℝ (Fin 2)) R)ᶜ
  have hSm : MeasurableSet S := measurableSet_ball.compl
  have hnonneg : 0 ≤ sobolevFourConst *
      (volume.real (Ω : Set (EuclideanSpace ℝ (Fin 2)))) ^ ((1 : ℝ) / 4) *
      (volume.real ((Ω : Set (EuclideanSpace ℝ (Fin 2))) ∩ S)) ^ ((1 : ℝ) / 4) :=
    mul_nonneg (mul_nonneg sobolevFourConst_pos.le (Real.rpow_nonneg measureReal_nonneg _))
      (Real.rpow_nonneg measureReal_nonneg _)
  refine ContinuousLinearMap.opNorm_le_bound _ hnonneg fun u ↦ ?_
  have henn : ‖(radialCutoffOp Ω B R hR -
      (extendL2Univ Ω).toContinuousLinearMap.comp (valueCLM Ω B)) u‖ₑ ≤
      eLpNorm (valueCLM Ω B u) 2
        (volume.restrict ((Ω : Set (EuclideanSpace ℝ (Fin 2))) ∩ S)) := by
    rw [Lp.eNorm_def]
    have hasm_ind : AEStronglyMeasurable
        ((Ω : Set (EuclideanSpace ℝ (Fin 2))).indicator (valueCLM Ω B u)) volume :=
      (Lp.aestronglyMeasurable (extendL2Univ Ω (valueCLM Ω B u))).congr
        (coeFn_extendL2Univ Ω (valueCLM Ω B u))
    have hle : eLpNorm ((radialCutoffOp Ω B R hR -
          (extendL2Univ Ω).toContinuousLinearMap.comp (valueCLM Ω B)) u) 2 volume ≤
        eLpNorm (((Ω : Set (EuclideanSpace ℝ (Fin 2))) ∩ S).indicator
          (valueCLM Ω B u)) 2 volume := by
      refine (eLpNorm_congr_ae (coeFn_radialCutoffOp_sub Ω B R hR u)).trans_le ?_
      refine eLpNorm_mono
        (((contDiff_radialBumpFun R hR).continuous.sub continuous_const).aestronglyMeasurable.mul
          hasm_ind) fun x ↦ ?_
      by_cases hxΩ : x ∈ (Ω : Set (EuclideanSpace ℝ (Fin 2)))
      · by_cases hxS : x ∈ S
        · rw [indicator_of_mem hxΩ, indicator_of_mem (And.intro hxΩ hxS), norm_mul]
          have hχ1 : ‖radialBumpFun R hR x - 1‖ ≤ 1 := by
            rw [radialBumpFun, ← Complex.ofReal_one, ← Complex.ofReal_sub,
              Complex.norm_real, Real.norm_eq_abs, abs_le]
            exact ⟨by linarith [(radialBump R hR).nonneg' x],
              by linarith [(radialBump R hR).le_one (x := x)]⟩
          exact (mul_le_mul_of_nonneg_right hχ1 (norm_nonneg _)).trans_eq (one_mul _)
        · have h1 : radialBump R hR x = 1 := (radialBump R hR).one_of_mem_closedBall
            (ball_subset_closedBall (notMem_compl_iff.mp hxS))
          rw [radialBumpFun, h1]; simp
      · rw [indicator_of_notMem hxΩ,
          indicator_of_notMem fun (h : x ∈ (Ω : Set _) ∩ S) ↦ hxΩ h.1, mul_zero, norm_zero]
    rwa [eLpNorm_indicator_eq_eLpNorm_restrict
      (Ω.isOpen.measurableSet.inter hSm).nullMeasurableSet] at hle
  have htail : ‖(radialCutoffOp Ω B R hR -
      (extendL2Univ Ω).toContinuousLinearMap.comp (valueCLM Ω B)) u‖ₑ ≤
      ENNReal.ofReal sobolevFourConst *
        (volume (Ω : Set (EuclideanSpace ℝ (Fin 2)))) ^ ((1 : ℝ) / 4) *
        (volume ((Ω : Set (EuclideanSpace ℝ (Fin 2))) ∩ S)) ^ ((1 : ℝ) / 4) * ‖u‖ₑ := by
    refine (henn.trans (eLpNorm_valueCLM_restrict_le_of_volume_ne_top B u hSm)).trans ?_
    gcongr
    rw [← ofReal_norm, ← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (norm_magGradCLM_le_norm u)
  have hfin : ENNReal.ofReal sobolevFourConst *
      (volume (Ω : Set (EuclideanSpace ℝ (Fin 2)))) ^ ((1 : ℝ) / 4) *
      (volume ((Ω : Set (EuclideanSpace ℝ (Fin 2))) ∩ S)) ^ ((1 : ℝ) / 4) * ‖u‖ₑ ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hΩ))
      (ENNReal.rpow_ne_top_of_nonneg (by norm_num)
        ((measure_mono inter_subset_left).trans_lt hΩ.lt_top).ne)) eNorm_ne_top
  simpa [ENNReal.toReal_mul, ENNReal.toReal_ofReal sobolevFourConst_pos.le,
    ← ENNReal.toReal_rpow, ← Measure.real_def, mul_assoc] using ENNReal.toReal_mono hfin htail

/-- Rellich–Kondrachov compactness of `valueCLM Ω B : FormDomain Ω B →L[ℂ] L²(Ω; ℂ)` on any open
set `Ω ⊆ ℝ²` of finite Lebesgue measure (`volume (Ω : Set _) ≠ ⊤`). -/
theorem isCompactOperator_valueCLM {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (hΩ : volume (Ω : Set (EuclideanSpace ℝ (Fin 2))) ≠ ⊤) (B : ℝ) :
    IsCompactOperator (valueCLM Ω B) := by
  refine isCompactOperator_of_comp_linearIsometry (extendL2Univ Ω) ?_
  have hpos : ∀ n : ℕ, 0 < (n : ℝ) + 1 := fun n ↦ by positivity
  refine isCompactOperator_of_tendsto
    (F := fun n : ℕ ↦ radialCutoffOp Ω B ((n : ℝ) + 1) (hpos n)) (l := atTop) ?_
    (Eventually.of_forall fun n ↦ isCompactOperator_radialCutoffOp Ω B ((n : ℝ) + 1) (hpos n))
  rw [Metric.tendsto_nhds]
  intro ε hε
  let Aseq : ℕ → Set (EuclideanSpace ℝ (Fin 2)) :=
    fun n ↦ (Ω : Set (EuclideanSpace ℝ (Fin 2))) ∩ (ball 0 ((n : ℝ) + 1))ᶜ
  have hanti : Antitone Aseq := fun m n hmn ↦ inter_subset_inter_right _
    (compl_subset_compl.mpr (ball_subset_ball (by exact_mod_cast Nat.add_le_add_right hmn 1)))
  have hiInter : (⋂ n, Aseq n) = ∅ := by
    ext x
    simp only [Aseq, mem_iInter, mem_inter_iff, mem_compl_iff, mem_ball_zero_iff, not_lt,
      mem_empty_iff_false, iff_false, not_forall]
    obtain ⟨n, hn⟩ := exists_nat_gt ‖x‖
    exact ⟨n, fun ⟨_, hle⟩ ↦ by linarith⟩
  have hmeas_tend : Tendsto (fun n ↦ volume (Aseq n)) atTop (𝓝 0) := by
    have h := tendsto_measure_iInter_atTop
      (fun n ↦ (Ω.isOpen.measurableSet.inter measurableSet_ball.compl).nullMeasurableSet)
      hanti ⟨0, ((measure_mono inter_subset_left).trans_lt hΩ.lt_top).ne⟩
    rwa [hiInter, measure_empty] at h
  have hreal_tend : Tendsto (fun n ↦ sobolevFourConst *
      (volume.real (Ω : Set (EuclideanSpace ℝ (Fin 2)))) ^ ((1 : ℝ) / 4) *
      (volume.real (Aseq n)) ^ ((1 : ℝ) / 4)) atTop (𝓝 0) := by
    have ht0 : Tendsto (fun n ↦ volume.real (Aseq n)) atTop (𝓝 0) := by
      simpa [Measure.real_def, Function.comp_def] using
        (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hmeas_tend
    have hrpow : Tendsto (fun n ↦ (volume.real (Aseq n)) ^ ((1 : ℝ) / 4)) atTop (𝓝 0) := by
      simpa [Function.comp_def, Real.zero_rpow (by norm_num : ((1 : ℝ) / 4) ≠ 0)] using
        (Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 1 / 4)).tendsto 0 |>.comp ht0
    simpa [mul_zero] using hrpow.const_mul
      (sobolevFourConst * (volume.real (Ω : Set (EuclideanSpace ℝ (Fin 2)))) ^ ((1 : ℝ) / 4))
  filter_upwards [hreal_tend.eventually (gt_mem_nhds hε)] with n hn
  rw [dist_eq_norm]
  exact (opNorm_radialCutoffOp_sub_le hΩ B n).trans_lt hn

end MagneticDirichlet

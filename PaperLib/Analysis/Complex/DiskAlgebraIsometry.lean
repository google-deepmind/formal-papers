/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.DiskAlgebra
public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Analysis.Normed.Module.Dual

import PaperLib.Topology.ContinuousMap.ExtremePoints
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Analysis.Convex.Strict.Extreme
import Mathlib.Analysis.InnerProductSpace.Convex
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.Normed.Module.WeakDual
import Mathlib.MeasureTheory.Group.Circle
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import TauCeti.Analysis.LocallyConvex.WeakDual.Basic
import TauCeti.MeasureTheory.Integral.ContinuousMap

/-!
# Boundary Representation for Linear Isometries of the Disc Algebra

This module develops the boundary dual extreme-point theory and the El-Gebeily--Wolfe
boundary representation theorem for (not necessarily surjective) $\mathbb{C}$-linear isometries
of the complex disc algebra `Complex.DiskAlgebra`:

1. **Boundary restriction and point evaluations**: `Complex.DiskAlgebra.toCircleContinuousMap`
   restricts elements of `Complex.DiskAlgebra` to `Circle` as a $\mathbb{C}$-linear isometry
   into `C(Circle, ℂ)` via the maximum modulus principle, and `Complex.DiskAlgebra.evalCLM`
   provides norm-one point-evaluation functionals across `Metric.closedBall (0 : ℂ) 1`.
2. **Peak-point extreme-point theorem**: for every $\xi \in \mathbb{T}$, evaluation at $\xi$
   is a real extreme point of the closed unit ball of `StrongDual ℂ Complex.DiskAlgebra`
   (`Complex.DiskAlgebra.evalCLM_mem_extremePoints_closedBall_one`), proved via Hahn--Banach
   extension to `C(Circle, ℂ)`, testing on the peak function $\frac{1 + \bar{\xi} z}{2}$,
   positivity and Riesz--Markov--Kakutani representation (`RealRMK.rieszMeasure`).
3. **El-Gebeily--Wolfe boundary representation**: every $\mathbb{C}$-linear isometry
   $S : A(\mathbb{D}) \to_{\ell i} A(\mathbb{D})$ admits a closed subset $K \subseteq \mathbb{T}$,
   a continuous weight $\rho : K \to \mathbb{T}$, and a continuous surjection
   $\varphi : K \to \mathbb{T}$ with $\rho(\xi) (Sf)(\xi) = f(\varphi(\xi))$ for all
   $f \in A(\mathbb{D})$ and $\xi \in K$
   (`Complex.DiskAlgebra.exists_boundary_weightedComp_of_linearIsometry`).
4. **Concrete witnesses**: non-surjective multiplication
   (`Complex.DiskAlgebra.mulDiskCoordIsometry`),
   non-surjective $2$-to-$1$ composition (`Complex.DiskAlgebra.compSqIsometry`), failure of
   boundary representation for the norm-one contraction `Complex.DiskAlgebra.evalZeroConstCLM`,
   and failure of the extreme-point property at the origin
   (`Complex.DiskAlgebra.evalCLM_zero_notMem_extremePoints_closedBall_one`).

## Main declarations

* `Complex.DiskAlgebra.toCircleContinuousMap`, `Complex.DiskAlgebra.toCircleContinuousMap_def`,
  `Complex.DiskAlgebra.toCircleContinuousMap_apply`,
  `Complex.DiskAlgebra.norm_toCircleContinuousMap`, `Complex.DiskAlgebra.evalCLM`,
  `Complex.DiskAlgebra.evalCLM_def`, `Complex.DiskAlgebra.evalCLM_apply`,
  `Complex.DiskAlgebra.norm_evalCLM`
* `Complex.DiskAlgebra.evalCLM_mem_extremePoints_closedBall_one`
* `Complex.DiskAlgebra.exists_boundary_weightedComp_of_linearIsometry`
* `Complex.DiskAlgebra.mulDiskCoordIsometry`,
  `Complex.DiskAlgebra.not_surjective_mulDiskCoordIsometry`,
  `Complex.DiskAlgebra.compSqIsometry`, `Complex.DiskAlgebra.not_surjective_compSqIsometry`,
  `Complex.DiskAlgebra.evalZeroConstCLM`,
  `Complex.DiskAlgebra.not_boundary_weightedComp_evalZeroConstCLM`,
  `Complex.DiskAlgebra.evalCLM_zero_notMem_extremePoints_closedBall_one`

## References

* I. Chalendar, L. Oger, J. R. Partington, *Linear isometries of Hol(D)*, arXiv:2402.14671
  (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Set Metric Filter
open scoped Topology CompactlySupported

namespace Complex

namespace DiskAlgebra

section BoundaryRestrictionAndEval

/-- Boundary restriction of `f : DiskAlgebra` to `Circle` as a $\mathbb{C}$-linear isometry
into `C(Circle, ℂ)`. -/
noncomputable def toCircleContinuousMap : DiskAlgebra →ₗᵢ[ℂ] C(Circle, ℂ) where
  toFun f :=
    { toFun := fun z ↦ f.val ⟨(z : ℂ), mem_closedBall_zero_iff.mpr (Circle.norm_coe z).le⟩
      continuous_toFun :=
        f.val.continuous.comp (continuous_subtypeVal.subtype_mk fun z ↦
          mem_closedBall_zero_iff.mpr (Circle.norm_coe z).le) }
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' f := by
    let g : C(Circle, ℂ) :=
      { toFun := fun z ↦ f.val ⟨(z : ℂ), mem_closedBall_zero_iff.mpr (Circle.norm_coe z).le⟩
        continuous_toFun :=
          f.val.continuous.comp (continuous_subtypeVal.subtype_mk fun z ↦
            mem_closedBall_zero_iff.mpr (Circle.norm_coe z).le) }
    change ‖g‖ = ‖f‖
    apply le_antisymm
    · refine (ContinuousMap.norm_le g (norm_nonneg f)).mpr fun z ↦ ?_
      exact norm_diskAlgebra_apply_le f _
    · refine norm_le_of_forall_sphere_norm_le_diskAlgebra (norm_nonneg g) fun z hz ↦ ?_
      let ξ : Circle := ⟨z.val, mem_sphere_zero_iff_norm.mpr hz⟩
      exact ContinuousMap.norm_coe_le_norm g ξ

/-- Explicit underlying function formula for `Complex.DiskAlgebra.toCircleContinuousMap`. -/
lemma toCircleContinuousMap_def (f : DiskAlgebra) :
    ⇑(toCircleContinuousMap f) =
      fun z : Circle ↦ f.val ⟨(z : ℂ), mem_closedBall_zero_iff.mpr (Circle.norm_coe z).le⟩ :=
  rfl

/-- Pointwise evaluation of `Complex.DiskAlgebra.toCircleContinuousMap`. -/
@[simp, grind =]
lemma toCircleContinuousMap_apply (f : DiskAlgebra) (z : Circle) :
    toCircleContinuousMap f z =
        f.val ⟨(z : ℂ), mem_closedBall_zero_iff.mpr (Circle.norm_coe z).le⟩ :=
  rfl

/-- `Complex.DiskAlgebra.toCircleContinuousMap` preserves the supremum norm. -/
theorem norm_toCircleContinuousMap (f : DiskAlgebra) :
    ‖toCircleContinuousMap f‖ = ‖f‖ :=
  toCircleContinuousMap.norm_map f

/-- Boundary restriction maps `1` to `1`. -/
@[simp]
lemma toCircleContinuousMap_one : toCircleContinuousMap (1 : DiskAlgebra) = 1 := by
  ext z; rfl

/-- Boundary restriction preserves multiplication. -/
@[simp]
lemma toCircleContinuousMap_mul (f g : DiskAlgebra) :
    toCircleContinuousMap (f * g) = toCircleContinuousMap f * toCircleContinuousMap g := by
  ext z; rfl

/-- Point evaluation on `Complex.DiskAlgebra` at `z ∈ closedBall (0 : ℂ) 1` as a continuous
$\mathbb{C}$-linear functional. -/
noncomputable def evalCLM (z : closedBall (0 : ℂ) 1) : StrongDual ℂ DiskAlgebra where
  toFun f := f.val z
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := (ContinuousMap.evalCLM ℂ z).continuous.comp continuous_subtypeVal

/-- Explicit underlying function formula for `Complex.DiskAlgebra.evalCLM`. -/
lemma evalCLM_def (z : closedBall (0 : ℂ) 1) :
    (evalCLM z : DiskAlgebra → ℂ) = fun f ↦ f.val z :=
  rfl

/-- Pointwise application of `Complex.DiskAlgebra.evalCLM`. -/
@[simp, grind =]
lemma evalCLM_apply (z : closedBall (0 : ℂ) 1) (f : DiskAlgebra) :
    evalCLM z f = f.val z :=
  rfl

/-- Every point evaluation `Complex.DiskAlgebra.evalCLM z` has operator norm `1`. -/
@[simp]
theorem norm_evalCLM (z : closedBall (0 : ℂ) 1) : ‖evalCLM z‖ = 1 := by
  apply le_antisymm
  · refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f ↦ ?_
    rw [one_mul, evalCLM_apply]
    exact norm_diskAlgebra_apply_le f z
  · have h := (evalCLM z).le_opNorm (1 : DiskAlgebra)
    simpa only [evalCLM_apply, norm_one_diskAlgebra, mul_one, OneMemClass.coe_one,
      one_apply, norm_one] using h

end BoundaryRestrictionAndEval

section PeakExtremePoints

private noncomputable def peakFun (ξ : Circle) : DiskAlgebra :=
  ((1 / 2 : ℂ)) • (1 + (starRingEnd ℂ (ξ : ℂ)) • diskCoord)

private lemma peakFun_apply (ξ : Circle) (z : closedBall (0 : ℂ) 1) :
    (peakFun ξ).val z = (1 / 2 : ℂ) * (1 + starRingEnd ℂ (ξ : ℂ) * z.val) :=
  rfl

private lemma norm_peakFun_le_one (ξ : Circle) : ‖peakFun ξ‖ ≤ 1 := by
  refine (ContinuousMap.norm_le _ zero_le_one).mpr fun z ↦ ?_
  change ‖(peakFun ξ).val z‖ ≤ 1
  rw [peakFun_apply, norm_mul, norm_div, norm_one, Complex.norm_ofNat]
  have h1 : ‖1 + starRingEnd ℂ (ξ : ℂ) * z.val‖ ≤ 2 := by
    calc ‖1 + starRingEnd ℂ (ξ : ℂ) * z.val‖
        ≤ ‖(1 : ℂ)‖ + ‖starRingEnd ℂ (ξ : ℂ) * z.val‖ := norm_add_le _ _
      _ = 1 + ‖(ξ : ℂ)‖ * ‖z.val‖ := by rw [norm_one, norm_mul, RingHomIsometric.norm_map]
      _ ≤ 1 + 1 * 1 := by
        rw [Circle.norm_coe]
        gcongr
        exact mem_closedBall_zero_iff.mp z.property
      _ = 2 := by norm_num
  linarith

private lemma peakFun_self (ξ : Circle) :
    (peakFun ξ).val ⟨(ξ : ℂ), mem_closedBall_zero_iff.mpr (Circle.norm_coe ξ).le⟩ = 1 := by
  rw [peakFun_apply, Complex.conj_mul', Circle.norm_coe, Complex.ofReal_one, one_pow]
  norm_num

private lemma one_sub_re_toCircle_peakFun (ξ z : Circle) :
    1 - (toCircleContinuousMap (peakFun ξ) z).re = ‖(z : ℂ) - (ξ : ℂ)‖ ^ 2 / 4 := by
  rw [toCircleContinuousMap_apply, peakFun_apply]
  have hz_sq : (z : ℂ).re ^ 2 + (z : ℂ).im ^ 2 = 1 := by
    have h := congrArg (fun x : ℝ ↦ x ^ 2) (Circle.norm_coe z)
    rw [Complex.sq_norm, Complex.normSq_apply, ← sq, ← sq] at h
    simpa using h
  have hξ_sq : (ξ : ℂ).re ^ 2 + (ξ : ℂ).im ^ 2 = 1 := by
    have h := congrArg (fun x : ℝ ↦ x ^ 2) (Circle.norm_coe ξ)
    rw [Complex.sq_norm, Complex.normSq_apply, ← sq, ← sq] at h
    simpa using h
  have hdist_sq : ‖(z : ℂ) - (ξ : ℂ)‖ ^ 2 =
      ((z : ℂ).re - (ξ : ℂ).re) ^ 2 + ((z : ℂ).im - (ξ : ℂ).im) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im, ← sq, ← sq]
  have hre : ((1 / 2 : ℂ) * (1 + starRingEnd ℂ (ξ : ℂ) * (z : ℂ))).re =
      (1 + ((ξ : ℂ).re * (z : ℂ).re + (ξ : ℂ).im * (z : ℂ).im)) / 2 := by
    simp [Complex.mul_re, Complex.conj_re, Complex.conj_im]
    ring
  rw [hre, hdist_sq]
  linarith

private lemma exists_extension_toCircle {S : DiskAlgebra →ₗᵢ[ℂ] C(Circle, ℂ)}
    (ψ : StrongDual ℂ DiskAlgebra) :
    ∃ ν : StrongDual ℂ C(Circle, ℂ), ‖ν‖ = ‖ψ‖ ∧ ∀ f : DiskAlgebra, ν (S f) = ψ f := by
  let e : DiskAlgebra ≃ₗᵢ[ℂ] LinearMap.range S.toLinearMap := S.equivRange
  let ψ' : StrongDual ℂ (LinearMap.range S.toLinearMap) :=
    ψ.comp (e.symm : LinearMap.range S.toLinearMap →L[ℂ] DiskAlgebra)
  obtain ⟨ν, hν_ext, hν_norm⟩ := exists_extension_norm_eq (LinearMap.range S.toLinearMap) ψ'
  refine ⟨ν, hν_norm.trans (ψ.opNorm_comp_linearIsometryEquiv e.symm), fun f ↦ ?_⟩
  have hf : (e f : C(Circle, ℂ)) = S f := rfl
  rw [← hf, hν_ext (e f)]
  exact congrArg ψ (e.symm_apply_apply f)

private lemma im_apply_realToRCLike_eq_zero_of_Icc {ν : StrongDual ℂ C(Circle, ℂ)}
    (hν : ‖ν‖ ≤ 1) (hν1 : ν 1 = 1) {u : C(Circle, ℝ)}
    (hu : ∀ z : Circle, u z ∈ Set.Icc (0 : ℝ) 1) :
    (ν (u.realToRCLike ℂ)).im = 0 := by
  set x : ℝ := (ν (u.realToRCLike ℂ)).re
  set y : ℝ := (ν (u.realToRCLike ℂ)).im
  let t : ℝ := -y
  let f : C(Circle, ℂ) := 1 + ((t : ℂ) * Complex.I) • u.realToRCLike ℂ
  have hf_norm : ‖f‖ ≤ Real.sqrt (1 + t ^ 2) := by
    refine (ContinuousMap.norm_le _ (Real.sqrt_nonneg _)).mpr fun z ↦ ?_
    refine Real.le_sqrt_of_sq_le ?_
    have hfz : f z = (1 : ℂ) + ((t * u z : ℝ) : ℂ) * Complex.I := by
      change (1 : ℂ) + ((t : ℂ) * Complex.I) * ((u z : ℝ) : ℂ) =
        1 + ((t * u z : ℝ) : ℂ) * Complex.I
      push_cast
      ring
    have hfz_sq : ‖f z‖ ^ 2 = 1 + t ^ 2 * (u z) ^ 2 := by
      rw [hfz, Complex.sq_norm, Complex.normSq_apply]
      simp [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im]
      ring
    have hu_sq : (u z) ^ 2 ≤ 1 := by nlinarith [(hu z).1, (hu z).2]
    rw [hfz_sq]
    nlinarith [sq_nonneg t]
  have hνf_val : ν f = (1 - t * y : ℝ) + ((t * x : ℝ) : ℂ) * Complex.I := by
    have hadd : ν f = ν 1 + ((t : ℂ) * Complex.I) * ν (u.realToRCLike ℂ) := by
      simp [f, map_add, map_smul, smul_eq_mul]
    rw [hadd, hν1]
    have hreim : ν (u.realToRCLike ℂ) = (x : ℂ) + (y : ℂ) * Complex.I :=
      (Complex.re_add_im _).symm
    rw [hreim]
    apply Complex.ext
    · simp [Complex.mul_re, Complex.add_re]
      ring
    · simp [Complex.mul_im]
  have hre_le : (1 + y ^ 2) ^ 2 ≤ ‖ν f‖ ^ 2 := by
    have hre : (ν f).re = 1 + y ^ 2 := by
      rw [hνf_val]
      simp [t]
      ring
    rw [← hre, Complex.sq_norm, Complex.normSq_apply, ← sq, ← sq]
    nlinarith [sq_nonneg (ν f).im]
  have hnorm_sq : ‖ν f‖ ^ 2 ≤ 1 + y ^ 2 := by
    have h1 : ‖ν f‖ ≤ 1 * Real.sqrt (1 + t ^ 2) :=
      (ν.le_opNorm f).trans (mul_le_mul hν hf_norm (norm_nonneg f) zero_le_one)
    rw [one_mul] at h1
    have h2 : ‖ν f‖ ^ 2 ≤ (Real.sqrt (1 + t ^ 2)) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) h1 2
    rwa [Real.sq_sqrt (by positivity), show t ^ 2 = y ^ 2 by dsimp [t]; ring] at h2
  have hineq : (1 + y ^ 2) ^ 2 ≤ 1 + y ^ 2 := hre_le.trans hnorm_sq
  nlinarith [sq_nonneg y]

private lemma re_apply_realToRCLike_nonneg_of_Icc {ν : StrongDual ℂ C(Circle, ℂ)}
    (hν : ‖ν‖ ≤ 1) (hν1 : ν 1 = 1) {u : C(Circle, ℝ)}
    (hu : ∀ z : Circle, u z ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ (ν (u.realToRCLike ℂ)).re := by
  let g : C(Circle, ℂ) := 1 - (2 : ℂ) • u.realToRCLike ℂ
  have hg_norm : ‖g‖ ≤ 1 := by
    refine (ContinuousMap.norm_le _ zero_le_one).mpr fun z ↦ ?_
    have hgz : g z = ((1 - 2 * u z : ℝ) : ℂ) := by
      simp [g, ContinuousMap.realToRCLike_apply]
    rw [hgz, Complex.norm_real, Real.norm_eq_abs, abs_le]
    exact ⟨by linarith [(hu z).2], by linarith [(hu z).1]⟩
  have hνg_norm : ‖ν g‖ ≤ 1 := by
    calc ‖ν g‖ ≤ ‖ν‖ * ‖g‖ := ν.le_opNorm g
      _ ≤ 1 * 1 := mul_le_mul hν hg_norm (norm_nonneg g) zero_le_one
      _ = 1 := one_mul 1
  have hre : (ν g).re = 1 - 2 * (ν (u.realToRCLike ℂ)).re := by
    have hval : ν g = 1 - 2 * ν (u.realToRCLike ℂ) := by
      simp [g, map_sub, map_smul, smul_eq_mul, hν1]
    rw [hval, Complex.sub_re, Complex.one_re, Complex.mul_re]
    simp
  have habs : |1 - 2 * (ν (u.realToRCLike ℂ)).re| ≤ 1 := by
    rw [← hre]
    exact (Complex.abs_re_le_norm (ν g)).trans hνg_norm
  linarith [(abs_le.mp habs).2]

private lemma apply_realToRCLike_nonneg_eq_re {ν : StrongDual ℂ C(Circle, ℂ)}
    (hν : ‖ν‖ ≤ 1) (hν1 : ν 1 = 1) {u : C(Circle, ℝ)} (hu : 0 ≤ u) :
    (ν (u.realToRCLike ℂ)).im = 0 ∧ 0 ≤ (ν (u.realToRCLike ℂ)).re := by
  by_cases hu0 : ‖u‖ = 0
  · have hu_zero : u = 0 := norm_eq_zero.mp hu0
    have h0 : (0 : C(Circle, ℝ)).realToRCLike ℂ = 0 := by ext z; simp
    rw [hu_zero, h0, map_zero]
    simp
  · have hu_pos : 0 < ‖u‖ := lt_of_le_of_ne (norm_nonneg u) (Ne.symm hu0)
    let u₀ : C(Circle, ℝ) := ‖u‖⁻¹ • u
    have hu₀_Icc : ∀ z : Circle, u₀ z ∈ Set.Icc (0 : ℝ) 1 := fun z ↦
      ⟨mul_nonneg (inv_nonneg.mpr hu_pos.le) (hu z),
        (mul_le_mul_of_nonneg_left (u.apply_le_norm z)
          (inv_nonneg.mpr hu_pos.le)).trans_eq (inv_mul_cancel₀ hu0)⟩
    have him := im_apply_realToRCLike_eq_zero_of_Icc hν hν1 hu₀_Icc
    have hre := re_apply_realToRCLike_nonneg_of_Icc hν hν1 hu₀_Icc
    have hscaled : u.realToRCLike ℂ = (‖u‖ : ℂ) • u₀.realToRCLike ℂ := by
      ext z
      change ((u z : ℝ) : ℂ) = (‖u‖ : ℂ) * ((‖u‖⁻¹ * u z : ℝ) : ℂ)
      push_cast
      rw [← mul_assoc, mul_inv_cancel₀ (by exact_mod_cast hu0), one_mul]
    rw [hscaled, map_smul, smul_eq_mul, Complex.im_ofReal_mul, him, mul_zero,
      Complex.re_ofReal_mul]
    exact ⟨rfl, mul_nonneg hu_pos.le hre⟩

private lemma exists_measure_integral_eq_of_norm_le_one_of_apply_one {ν : StrongDual ℂ C(Circle, ℂ)}
    (hν : ‖ν‖ ≤ 1) (hν1 : ν 1 = 1) :
    ∃ μ : MeasureTheory.Measure Circle,
      MeasureTheory.IsFiniteMeasure μ ∧ ∀ f : C(Circle, ℂ), ν f = ∫ z, f z ∂μ := by
  let Λ : C_c(Circle, ℝ) →ₚ[ℝ] ℝ := PositiveLinearMap.mk₀
    { toFun := fun g ↦ (ν (g.toContinuousMap.realToRCLike ℂ)).re
      map_add' := fun g h ↦ by
        have hsum : (g + h).toContinuousMap.realToRCLike ℂ =
            g.toContinuousMap.realToRCLike ℂ + h.toContinuousMap.realToRCLike ℂ := by
          ext z; simp
        rw [hsum, map_add, Complex.add_re]
      map_smul' := fun c g ↦ by
        have hsmul : (c • g).toContinuousMap.realToRCLike ℂ =
            (c : ℂ) • g.toContinuousMap.realToRCLike ℂ := by
          ext z; simp
        rw [hsmul, map_smul, smul_eq_mul, Complex.re_ofReal_mul, RingHom.id_apply, smul_eq_mul] }
    fun g hg ↦ (apply_realToRCLike_nonneg_eq_re hν hν1 (fun z ↦ hg z)).2
  let μ : MeasureTheory.Measure Circle := RealRMK.rieszMeasure Λ
  have hμ_fin : MeasureTheory.IsFiniteMeasure μ := inferInstance
  have him_zero : ∀ u : C(Circle, ℝ), (ν (u.realToRCLike ℂ)).im = 0 := fun u ↦ by
    let u₁ : C(Circle, ℝ) := u + ContinuousMap.const Circle ‖u‖
    let u₂ : C(Circle, ℝ) := ContinuousMap.const Circle ‖u‖
    have hu₁ : 0 ≤ u₁ := fun z ↦ by
      change 0 ≤ u z + ‖u‖
      linarith [u.neg_norm_le_apply z]
    have hu₂ : 0 ≤ u₂ := fun _ ↦ norm_nonneg u
    have hsplit : u.realToRCLike ℂ = u₁.realToRCLike ℂ - u₂.realToRCLike ℂ := by
      ext z; simp [u₁, u₂]
    rw [hsplit, map_sub, Complex.sub_im,
      (apply_realToRCLike_nonneg_eq_re hν hν1 hu₁).1,
      (apply_realToRCLike_nonneg_eq_re hν hν1 hu₂).1, sub_zero]
  have hreal : ∀ u : C(Circle, ℝ), ν (u.realToRCLike ℂ) = ((∫ z, u z ∂μ : ℝ) : ℂ) := fun u ↦ by
    have hint := RealRMK.integral_rieszMeasure Λ ⟨u, HasCompactSupport.of_compactSpace _⟩
    have hΛ : Λ ⟨u, HasCompactSupport.of_compactSpace _⟩ = (ν (u.realToRCLike ℂ)).re := rfl
    rw [hΛ] at hint
    exact Complex.ext (by simpa [μ] using hint.symm) (him_zero u)
  exact ⟨μ, hμ_fin, fun f ↦ ν.toLinearMap.apply_eq_integral_of_forall_realToRCLike hreal f⟩

/-- **Peak-point extreme-point theorem**: for every boundary point `ξ : Circle`, the evaluation
functional `Complex.DiskAlgebra.evalCLM` at `ξ` is a real extreme point of the closed unit ball
of `StrongDual ℂ Complex.DiskAlgebra`. -/
theorem evalCLM_mem_extremePoints_closedBall_one (ξ : Circle) :
    evalCLM ⟨(ξ : ℂ), mem_closedBall_zero_iff.mpr (Circle.norm_coe ξ).le⟩ ∈
      Set.extremePoints ℝ (Metric.closedBall (0 : StrongDual ℂ DiskAlgebra) 1) := by
  let ξ_ball : closedBall (0 : ℂ) 1 :=
    ⟨(ξ : ℂ), mem_closedBall_zero_iff.mpr (Circle.norm_coe ξ).le⟩
  refine mem_extremePoints_iff_left.mpr ⟨?_, ?_⟩
  · simp only [mem_closedBall_zero_iff, norm_evalCLM, le_rfl]
  · rintro ψ₁ hψ₁ ψ₂ hψ₂ ⟨a, b, ha, hb, hab, hcomb⟩
    simp only [mem_closedBall_zero_iff] at hψ₁ hψ₂
    have hone_ext : (1 : ℂ) ∈ Set.extremePoints ℝ (Metric.closedBall (0 : ℂ) 1) := by
      rw [StrictConvexSpace.extremePoints_closedBall_eq_sphere, mem_sphere_zero_iff_norm, norm_one]
    have hψ₁_apply_eq_one : ∀ g : DiskAlgebra, ‖g‖ ≤ 1 → g.val ξ_ball = 1 → ψ₁ g = 1 :=
      fun g hg hgξ ↦ by
        have hg1 : ψ₁ g ∈ Metric.closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.mpr <|
          (ψ₁.le_opNorm g).trans (by nlinarith [norm_nonneg g])
        have hg2 : ψ₂ g ∈ Metric.closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.mpr <|
          (ψ₂.le_opNorm g).trans (by nlinarith [norm_nonneg g])
        have hcg : a • ψ₁ g + b • ψ₂ g = 1 := by
          have hc := DFunLike.congr_fun hcomb g
          rw [add_apply, FunLike.coe_smul, Pi.smul_apply, FunLike.coe_smul, Pi.smul_apply,
            evalCLM_apply] at hc
          change a • ψ₁ g + b • ψ₂ g = g.val ξ_ball at hc
          rwa [hgξ] at hc
        exact hone_ext.2 hg1 hg2 ⟨a, b, ha, hb, hab, hcg⟩
    have hψ₁_one : ψ₁ 1 = 1 :=
      hψ₁_apply_eq_one 1 norm_one_diskAlgebra.le rfl
    have hψ₁_peak : ψ₁ (peakFun ξ) = 1 :=
      hψ₁_apply_eq_one (peakFun ξ) (norm_peakFun_le_one ξ) (peakFun_self ξ)
    obtain ⟨ν, hν_norm, hν_ext⟩ := exists_extension_toCircle (S := toCircleContinuousMap) ψ₁
    have hν_le : ‖ν‖ ≤ 1 := hν_norm.le.trans hψ₁
    have hν1 : ν 1 = 1 := by
      rw [← toCircleContinuousMap_one, hν_ext, hψ₁_one]
    have hν_peak : ν (toCircleContinuousMap (peakFun ξ)) = 1 := by
      rw [hν_ext, hψ₁_peak]
    obtain ⟨μ, hμ_fin, hμ_int⟩ := exists_measure_integral_eq_of_norm_le_one_of_apply_one hν_le hν1
    have hμ_univ : μ.real univ = 1 := by
      have h1 := hμ_int 1
      rw [hν1] at h1
      simp only [one_apply, MeasureTheory.integral_const, Complex.real_smul,
        mul_one] at h1
      exact Complex.ofReal_injective h1.symm
    let w : C(Circle, ℝ) :=
      ⟨fun z ↦ 1 - (toCircleContinuousMap (peakFun ξ) z).re,
        continuous_const.sub (Complex.continuous_re.comp
          (toCircleContinuousMap (peakFun ξ)).continuous)⟩
    have hw_eq : ∀ z : Circle, w z = ‖(z : ℂ) - (ξ : ℂ)‖ ^ 2 / 4 :=
      one_sub_re_toCircle_peakFun ξ
    have hw_nn : 0 ≤ (w : Circle → ℝ) := fun z ↦ by
      change 0 ≤ w z
      rw [hw_eq z]
      positivity
    have hw_int : MeasureTheory.Integrable (w : Circle → ℝ) μ := ContinuousMap.integrable w μ
    have hre_int : ∫ z, (toCircleContinuousMap (peakFun ξ) z).re ∂μ = 1 := by
      have hp := hμ_int (toCircleContinuousMap (peakFun ξ))
      rw [hν_peak] at hp
      have hre_part := congrArg Complex.re hp
      have hcomm : (∫ z, toCircleContinuousMap (peakFun ξ) z ∂μ).re =
          ∫ z, (toCircleContinuousMap (peakFun ξ) z).re ∂μ :=
        (Complex.reCLM.integral_comp_comm
          (ContinuousMap.integrable (toCircleContinuousMap (peakFun ξ)) μ)).symm
      rw [← hcomm, ← hre_part, Complex.one_re]
    have hw_zero : ∫ z, w z ∂μ = 0 := by
      have hsub : (fun z : Circle ↦ w z) =
          fun z : Circle ↦ (1 : ℝ) - (toCircleContinuousMap (peakFun ξ) z).re := rfl
      have hre_intg :
          MeasureTheory.Integrable (fun z : Circle ↦ (toCircleContinuousMap (peakFun ξ) z).re) μ :=
        (Complex.continuous_re.comp
          (toCircleContinuousMap (peakFun ξ)).continuous).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      rw [hsub, MeasureTheory.integral_sub (MeasureTheory.integrable_const 1) hre_intg]
      rw [MeasureTheory.integral_const, smul_eq_mul, mul_one, hμ_univ, hre_int, sub_self]
    have hae_w0 : (w : Circle → ℝ) =ᵐ[μ] 0 :=
      (MeasureTheory.integral_eq_zero_iff_of_nonneg hw_nn hw_int).mp hw_zero
    have hae_eq : ∀ᵐ z ∂μ, z = ξ := hae_w0.mono fun z hz ↦ by
      have hz0 : ‖(z : ℂ) - (ξ : ℂ)‖ ^ 2 / 4 = 0 := by rw [← hw_eq z]; exact hz
      have hsq : ‖(z : ℂ) - (ξ : ℂ)‖ ^ 2 = 0 := by linarith
      have hsub0 : (z : ℂ) - (ξ : ℂ) = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
      exact Circle.coe_inj.mp (sub_eq_zero.mp hsub0)
    ext f
    have hfa : (fun z : Circle ↦ toCircleContinuousMap f z) =ᵐ[μ]
        fun _ ↦ toCircleContinuousMap f ξ :=
      hae_eq.mono fun z hz ↦ by rw [hz]
    rw [evalCLM_apply, ← hν_ext f, hμ_int (toCircleContinuousMap f),
      MeasureTheory.integral_congr_ae hfa, MeasureTheory.integral_const, hμ_univ,
      Complex.real_smul, Complex.ofReal_one, one_mul, toCircleContinuousMap_apply]

end PeakExtremePoints

section BoundaryRepresentation

private lemma exists_boundary_fiber_pair_of_linearIsometry
    (S : DiskAlgebra →ₗᵢ[ℂ] DiskAlgebra) (p₀ : Circle) :
    ∃ ξ₀ r₀ : Circle, ∀ f : DiskAlgebra,
      (r₀ : ℂ) * (S f).val ⟨(ξ₀ : ℂ), mem_closedBall_zero_iff.mpr (Circle.norm_coe ξ₀).le⟩ =
        f.val ⟨(p₀ : ℂ), mem_closedBall_zero_iff.mpr (Circle.norm_coe p₀).le⟩ := by
  let cb : Circle → closedBall (0 : ℂ) 1 :=
    fun ξ ↦ ⟨(ξ : ℂ), mem_closedBall_zero_iff.mpr (Circle.norm_coe ξ).le⟩
  let S_T : DiskAlgebra →ₗᵢ[ℂ] C(Circle, ℂ) := toCircleContinuousMap.comp S
  let F : Set (WeakDual ℂ C(Circle, ℂ)) :=
    (WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℂ C(Circle, ℂ)) 1) ∩
      ⋂ f : DiskAlgebra, {μ : WeakDual ℂ C(Circle, ℂ) | μ (S_T f) = f.val (cb p₀)}
  have hF_compact : IsCompact F := by
    refine (WeakDual.isCompact_closedBall (0 : StrongDual ℂ C(Circle, ℂ)) 1).inter_right ?_
    exact isClosed_iInter fun f ↦
      isClosed_eq (WeakDual.continuous_eval continuous_id (S_T f)) continuous_const
  have hF_nonempty : F.Nonempty := by
    obtain ⟨ν₀, hν₀_norm, hν₀_ext⟩ := exists_extension_toCircle (S := S_T) (evalCLM (cb p₀))
    refine ⟨StrongDual.toWeakDual ν₀, ?_, ?_⟩
    · change ν₀ ∈ Metric.closedBall (0 : StrongDual ℂ C(Circle, ℂ)) 1
      simp only [mem_closedBall_zero_iff, hν₀_norm, norm_evalCLM, le_rfl]
    · simp only [mem_iInter, mem_ofPred_eq]
      exact hν₀_ext
  obtain ⟨μ₀, hμ₀⟩ := hF_compact.extremePoints_nonempty hF_nonempty
  let ν : StrongDual ℂ C(Circle, ℂ) := WeakDual.toStrongDual μ₀
  have hν_mem : ν ∈ Metric.closedBall (0 : StrongDual ℂ C(Circle, ℂ)) 1 := hμ₀.1.1
  have hν_eq : ∀ f : DiskAlgebra, ν (S_T f) = f.val (cb p₀) := fun f ↦ by
    have h := hμ₀.1.2
    simp only [mem_iInter, mem_ofPred_eq] at h
    exact h f
  have hν_ext :
      ν ∈ Set.extremePoints ℝ (Metric.closedBall (0 : StrongDual ℂ C(Circle, ℂ)) 1) := by
    refine mem_extremePoints_iff_left.mpr ⟨hν_mem, ?_⟩
    rintro ν₁ hν₁ ν₂ hν₂ ⟨a, b, ha, hb, hab, hcomb⟩
    let ψ₁ : StrongDual ℂ DiskAlgebra := ν₁.comp S_T.toContinuousLinearMap
    let ψ₂ : StrongDual ℂ DiskAlgebra := ν₂.comp S_T.toContinuousLinearMap
    have hbound : ∀ η : StrongDual ℂ C(Circle, ℂ),
        η ∈ Metric.closedBall (0 : StrongDual ℂ C(Circle, ℂ)) 1 →
        η.comp S_T.toContinuousLinearMap ∈ Metric.closedBall (0 : StrongDual ℂ DiskAlgebra) 1 :=
      fun η hη ↦ by
        simp only [mem_closedBall_zero_iff] at hη ⊢
        refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f ↦ ?_
        rw [one_mul]
        calc ‖(η.comp S_T.toContinuousLinearMap) f‖
            = ‖η (S_T f)‖ := rfl
          _ ≤ ‖η‖ * ‖S_T f‖ := η.le_opNorm (S_T f)
          _ ≤ 1 * ‖f‖ := by
            rw [S_T.norm_map]
            exact mul_le_mul_of_nonneg_right hη (norm_nonneg f)
          _ = ‖f‖ := one_mul _
    have hψ₁ : ψ₁ ∈ Metric.closedBall (0 : StrongDual ℂ DiskAlgebra) 1 := hbound ν₁ hν₁
    have hψ₂ : ψ₂ ∈ Metric.closedBall (0 : StrongDual ℂ DiskAlgebra) 1 := hbound ν₂ hν₂
    have hψ_comb : a • ψ₁ + b • ψ₂ = evalCLM (cb p₀) := by
      ext f
      have hc := DFunLike.congr_fun hcomb (S_T f)
      simpa only [add_apply, FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.comp_apply,
        LinearIsometry.coe_toContinuousLinearMap, ψ₁, ψ₂, hν_eq f, evalCLM_apply] using hc
    have heval_ext := evalCLM_mem_extremePoints_closedBall_one p₀
    have hψ₁_eq : ψ₁ = evalCLM (cb p₀) :=
      (mem_extremePoints_iff_left.mp heval_ext).2 ψ₁ hψ₁ ψ₂ hψ₂ ⟨a, b, ha, hb, hab, hψ_comb⟩
    have hψ₂_eq : ψ₂ = evalCLM (cb p₀) :=
      (mem_extremePoints_iff_left.mp heval_ext).2 ψ₂ hψ₂ ψ₁ hψ₁
        ⟨b, a, hb, ha, by linarith, by rw [add_comm]; exact hψ_comb⟩
    have hμ₁_mem : StrongDual.toWeakDual ν₁ ∈ F :=
      ⟨hν₁, by simp only [mem_iInter, mem_ofPred_eq]; exact fun f ↦ DFunLike.congr_fun hψ₁_eq f⟩
    have hμ₂_mem : StrongDual.toWeakDual ν₂ ∈ F :=
      ⟨hν₂, by simp only [mem_iInter, mem_ofPred_eq]; exact fun f ↦ DFunLike.congr_fun hψ₂_eq f⟩
    have hμ_comb : a • StrongDual.toWeakDual ν₁ + b • StrongDual.toWeakDual ν₂ = μ₀ :=
      DFunLike.coe_injective <| funext fun g ↦ DFunLike.congr_fun hcomb g
    exact StrongDual.toWeakDual.injective
      ((mem_extremePoints_iff_left.mp hμ₀).2 _ hμ₁_mem _ hμ₂_mem ⟨a, b, ha, hb, hab, hμ_comb⟩)
  obtain ⟨ξ₀, ζ, hζ_norm, hν_eval⟩ :=
    ContinuousMap.mem_extremePoints_dual_closedBall_one_iff.mp hν_ext
  let r₀ : Circle := ⟨ζ, mem_sphere_zero_iff_norm.mpr hζ_norm⟩
  refine ⟨ξ₀, r₀, fun f ↦ ?_⟩
  have h1 := DFunLike.congr_fun hν_eval (S_T f)
  rw [smul_apply, ContinuousMap.evalCLM_apply, smul_eq_mul] at h1
  change ν (S_T f) = (r₀ : ℂ) * (S f).val (cb ξ₀) at h1
  rw [← h1, hν_eq f]

/-- **El-Gebeily--Wolfe boundary representation theorem**: for every $\mathbb{C}$-linear isometry
$S : A(\mathbb{D}) \to_{\ell i} A(\mathbb{D})$ (not assumed surjective), there exist a closed
subset `K : Set Circle`, a continuous map `ρ : K → Circle`, and a continuous surjective map
`φ : K → Circle` such that
`(ρ ξ : ℂ) * (S f).1 ⟨(ξ.1 : ℂ), ...⟩ = f.1 ⟨(φ ξ : ℂ), ...⟩` for all `f : DiskAlgebra` and
`ξ : K`. -/
theorem exists_boundary_weightedComp_of_linearIsometry
    (S : DiskAlgebra →ₗᵢ[ℂ] DiskAlgebra) :
    ∃ (K : Set Circle) (ρ φ : K → Circle),
      IsClosed K ∧ Continuous ρ ∧ Continuous φ ∧ Function.Surjective φ ∧
        ∀ (f : DiskAlgebra) (ξ : K),
          (ρ ξ : ℂ) * (S f).val ⟨(ξ.val : ℂ), mem_closedBall_zero_iff.mpr
              (Circle.norm_coe ξ.val).le⟩ =
            f.val ⟨(φ ξ : ℂ), mem_closedBall_zero_iff.mpr (Circle.norm_coe (φ ξ)).le⟩ := by
  let cb : Circle → closedBall (0 : ℂ) 1 :=
    fun ξ ↦ ⟨(ξ : ℂ), mem_closedBall_zero_iff.mpr (Circle.norm_coe ξ).le⟩
  have hcb_cont : Continuous cb :=
    continuous_subtypeVal.subtype_mk fun ξ ↦ mem_closedBall_zero_iff.mpr (Circle.norm_coe ξ).le
  let M : Set (Circle × Circle × Circle) :=
    {x | ∀ f : DiskAlgebra, (x.2.1 : ℂ) * (S f).val (cb x.1) = f.val (cb x.2.2)}
  have hM_closed : IsClosed M := by
    have hM_eq : M = ⋂ f : DiskAlgebra,
        {x : Circle × Circle × Circle | (x.2.1 : ℂ) * (S f).val (cb x.1) = f.val (cb x.2.2)} := by
      ext x; simp [M]
    rw [hM_eq]
    refine isClosed_iInter fun f ↦ isClosed_eq ?_ ?_
    · exact (continuous_subtypeVal.comp (continuous_fst.comp continuous_snd)).mul
        ((S f).val.continuous.comp (hcb_cont.comp continuous_fst))
    · exact f.val.continuous.comp (hcb_cont.comp (continuous_snd.comp continuous_snd))
  let K : Set Circle := Prod.fst '' M
  have hK_closed : IsClosed K := (hM_closed.isCompact.image continuous_fst).isClosed
  have hK_iff : ∀ ξ : Circle, ξ ∈ K ↔
      ∃ r p : Circle, ∀ f : DiskAlgebra, (r : ℂ) * (S f).val (cb ξ) = f.val (cb p) := fun ξ ↦ by
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨ξ', r, p⟩, hxM, hfst⟩
      change ξ' = ξ at hfst
      subst hfst
      exact ⟨r, p, hxM⟩
    · rintro ⟨r, p, hrp⟩
      exact ⟨(ξ, r, p), hrp, rfl⟩
  have hS1_norm : ∀ ξ : K, ‖(S 1).val (cb ξ.val)‖ = 1 := fun ξ ↦ by
    obtain ⟨r, p, hrp⟩ := (hK_iff ξ.val).mp ξ.property
    have h1 := congrArg norm (hrp 1)
    rw [norm_mul, Circle.norm_coe, one_mul] at h1
    change ‖(S 1).val (cb ξ.val)‖ = ‖(1 : DiskAlgebra).val (cb p)‖ at h1
    simpa using h1
  let ρ : K → Circle := fun ξ ↦
    ⟨((S 1).val (cb ξ.val))⁻¹, mem_sphere_zero_iff_norm.mpr (by rw [norm_inv, hS1_norm ξ, inv_one])⟩
  have hρ_eq : ∀ (ξ : K) {r p : Circle},
      (∀ f : DiskAlgebra, (r : ℂ) * (S f).val (cb ξ.val) = f.val (cb p)) → ρ ξ = r := by
    intro ξ r p hrp
    apply Circle.coe_inj.mp
    have h1 := hrp 1
    change (r : ℂ) * (S 1).val (cb ξ.val) = 1 at h1
    have hne : (S 1).val (cb ξ.val) ≠ 0 :=
      norm_ne_zero_iff.mp (by rw [hS1_norm ξ]; exact one_ne_zero)
    calc ((S 1).val (cb ξ.val))⁻¹
        = ((r : ℂ) * (S 1).val (cb ξ.val)) * ((S 1).val (cb ξ.val))⁻¹ := by rw [h1, one_mul]
      _ = (r : ℂ) := by rw [mul_assoc, mul_inv_cancel₀ hne, mul_one]
  have hφ_norm : ∀ ξ : K, ‖(ρ ξ : ℂ) * (S diskCoord).val (cb ξ.val)‖ = 1 := fun ξ ↦ by
    obtain ⟨r, p, hrp⟩ := (hK_iff ξ.val).mp ξ.property
    have hρr : ρ ξ = r := hρ_eq ξ hrp
    have hz := hrp diskCoord
    rw [← hρr] at hz
    change (ρ ξ : ℂ) * (S diskCoord).val (cb ξ.val) = (p : ℂ) at hz
    rw [hz, Circle.norm_coe]
  let φ : K → Circle := fun ξ ↦
    ⟨(ρ ξ : ℂ) * (S diskCoord).val (cb ξ.val), mem_sphere_zero_iff_norm.mpr (hφ_norm ξ)⟩
  have hφ_eq : ∀ (ξ : K) {r p : Circle},
      (∀ f : DiskAlgebra, (r : ℂ) * (S f).val (cb ξ.val) = f.val (cb p)) → φ ξ = p := by
    intro ξ r p hrp
    apply Circle.coe_inj.mp
    have hρr : ρ ξ = r := hρ_eq ξ hrp
    have hz := hrp diskCoord
    rw [← hρr] at hz
    exact hz
  have hρ_cont : Continuous ρ := by
    refine Continuous.subtype_mk ?_ _
    refine Continuous.inv₀ ((S 1).val.continuous.comp (hcb_cont.comp continuous_subtypeVal)) ?_
    intro ξ
    exact norm_ne_zero_iff.mp (by rw [hS1_norm ξ]; exact one_ne_zero)
  have hφ_cont : Continuous φ := by
    refine Continuous.subtype_mk ?_ _
    exact (continuous_subtypeVal.comp hρ_cont).mul
      ((S diskCoord).val.continuous.comp (hcb_cont.comp continuous_subtypeVal))
  have hrep : ∀ (f : DiskAlgebra) (ξ : K), (ρ ξ : ℂ) * (S f).val (cb ξ.val) = f.val (cb (φ ξ)) := by
    intro f ξ
    obtain ⟨r, p, hrp⟩ := (hK_iff ξ.val).mp ξ.property
    rw [hρ_eq ξ hrp, hφ_eq ξ hrp]
    exact hrp f
  have hφ_surj : Function.Surjective φ := fun p₀ ↦ by
    obtain ⟨ξ₀, r₀, hr₀p₀⟩ := exists_boundary_fiber_pair_of_linearIsometry S p₀
    have hξ₀_mem : ξ₀ ∈ K := (hK_iff ξ₀).mpr ⟨r₀, p₀, hr₀p₀⟩
    exact ⟨⟨ξ₀, hξ₀_mem⟩, hφ_eq ⟨ξ₀, hξ₀_mem⟩ hr₀p₀⟩
  exact ⟨K, ρ, φ, hK_closed, hρ_cont, hφ_cont, hφ_surj, hrep⟩

end BoundaryRepresentation

section Witnesses

/-- Non-surjective multiplication isometry $f \mapsto z \cdot f$ on `Complex.DiskAlgebra`. -/
noncomputable def mulDiskCoordIsometry : DiskAlgebra →ₗᵢ[ℂ] DiskAlgebra where
  toFun f := diskCoord * f
  map_add' f g := mul_add diskCoord f g
  map_smul' c f := by
    apply Subtype.ext; ext z
    change z.val * (c * f.val z) = c * (z.val * f.val z)
    ring
  norm_map' f := by
    change ‖diskCoord * f‖ = ‖f‖
    apply le_antisymm
    · calc ‖diskCoord * f‖ ≤ ‖diskCoord‖ * ‖f‖ := norm_mul_le diskCoord f
        _ = 1 * ‖f‖ := by rw [norm_diskCoord]
        _ = ‖f‖ := one_mul ‖f‖
    · refine norm_le_of_forall_sphere_norm_le_diskAlgebra (norm_nonneg _) fun z hz ↦ ?_
      have hmul : ‖(diskCoord * f).val z‖ = ‖f.val z‖ := by
        change ‖z.val * f.val z‖ = ‖f.val z‖
        rw [norm_mul, hz, one_mul]
      rw [← hmul]
      exact norm_diskAlgebra_apply_le (diskCoord * f) z

/-- Explicit formula for `Complex.DiskAlgebra.mulDiskCoordIsometry`. -/
lemma mulDiskCoordIsometry_def (f : DiskAlgebra) :
    mulDiskCoordIsometry f = diskCoord * f :=
  rfl

/-- Pointwise evaluation of `Complex.DiskAlgebra.mulDiskCoordIsometry`. -/
@[simp, grind =]
lemma mulDiskCoordIsometry_apply (f : DiskAlgebra) (z : closedBall (0 : ℂ) 1) :
    (mulDiskCoordIsometry f).val z = z.val * f.val z :=
  rfl

/-- Positive witness: `Complex.DiskAlgebra.mulDiskCoordIsometry` is not surjective (since `1` is
not in its range), yet satisfies the El-Gebeily--Wolfe boundary representation with
`K = Set.univ`, `ρ(ξ) = ξ⁻¹`, and `φ(ξ) = ξ`. -/
theorem not_surjective_mulDiskCoordIsometry :
    ¬ Function.Surjective mulDiskCoordIsometry ∧
      ∀ (f : DiskAlgebra) (ξ : Circle),
        ((ξ⁻¹ : Circle) : ℂ) * (mulDiskCoordIsometry f).val
            ⟨(ξ : ℂ), mem_closedBall_zero_iff.mpr (Circle.norm_coe ξ).le⟩ =
          f.val ⟨(ξ : ℂ), mem_closedBall_zero_iff.mpr (Circle.norm_coe ξ).le⟩ := by
  refine ⟨fun hsurj ↦ ?_, fun f ξ ↦ ?_⟩
  · obtain ⟨f, hf⟩ := hsurj 1
    have h0 := congrArg (fun g : DiskAlgebra ↦ g.val ⟨0, mem_closedBall_self zero_le_one⟩) hf
    change (0 : ℂ) * f.val ⟨0, mem_closedBall_self zero_le_one⟩ = (1 : ℂ) at h0
    rw [zero_mul] at h0
    exact zero_ne_one h0
  · rw [mulDiskCoordIsometry_apply, Circle.coe_inv, ← mul_assoc,
      inv_mul_cancel₀ (Circle.coe_ne_zero ξ), one_mul]

/-- Non-surjective composition isometry $f \mapsto (z \mapsto f(z^2))$ on
`Complex.DiskAlgebra`. -/
noncomputable def compSqIsometry : DiskAlgebra →ₗᵢ[ℂ] DiskAlgebra where
  toFun f :=
    ⟨⟨fun z : closedBall (0 : ℂ) 1 ↦
        f.val ⟨z.val ^ 2, mem_closedBall_zero_iff.mpr (by
          rw [norm_pow]
          have hz1 : ‖z.val‖ ≤ 1 := mem_closedBall_zero_iff.mp z.property
          nlinarith [norm_nonneg z.val])⟩,
      f.val.continuous.comp (Continuous.subtype_mk
        (f := fun z : closedBall (0 : ℂ) 1 ↦ z.val ^ 2) (continuous_subtypeVal.pow 2) fun z ↦
          mem_closedBall_zero_iff.mpr (by
            rw [norm_pow]
            have hz1 : ‖z.val‖ ≤ 1 := mem_closedBall_zero_iff.mp z.property
            nlinarith [norm_nonneg z.val]))⟩, by
      rw [mem_diskAlgebra_iff]
      have hsq_ball : ∀ z ∈ ball (0 : ℂ) 1, z ^ 2 ∈ ball (0 : ℂ) 1 := fun z hz ↦ by
        rw [mem_ball_zero_iff, norm_pow]
        have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
        nlinarith [norm_nonneg z]
      have hcomp : DifferentiableOn ℂ (fun z : ℂ ↦ diskZeroExtend f.val (z ^ 2)) (ball (0 : ℂ) 1) :=
        f.property.comp (differentiableOn_id.pow 2) hsq_ball
      refine hcomp.congr fun z hz ↦ ?_
      have hzc : z ∈ closedBall (0 : ℂ) 1 := ball_subset_closedBall hz
      have hz2 : z ^ 2 ∈ closedBall (0 : ℂ) 1 := ball_subset_closedBall (hsq_ball z hz)
      rw [diskZeroExtend_of_mem _ hzc, diskZeroExtend_of_mem f.val hz2]
      rfl⟩
  map_add' _ _ := by apply Subtype.ext; ext z; rfl
  map_smul' _ _ := by apply Subtype.ext; ext z; rfl
  norm_map' f := by
    let g : DiskAlgebra :=
      ⟨⟨fun z : closedBall (0 : ℂ) 1 ↦
          f.val ⟨z.val ^ 2, mem_closedBall_zero_iff.mpr (by
            rw [norm_pow]
            have hz1 : ‖z.val‖ ≤ 1 := mem_closedBall_zero_iff.mp z.property
            nlinarith [norm_nonneg z.val])⟩,
        f.val.continuous.comp (Continuous.subtype_mk
          (f := fun z : closedBall (0 : ℂ) 1 ↦ z.val ^ 2) (continuous_subtypeVal.pow 2) fun z ↦
            mem_closedBall_zero_iff.mpr (by
              rw [norm_pow]
              have hz1 : ‖z.val‖ ≤ 1 := mem_closedBall_zero_iff.mp z.property
              nlinarith [norm_nonneg z.val]))⟩, by
        rw [mem_diskAlgebra_iff]
        have hsq_ball : ∀ z ∈ ball (0 : ℂ) 1, z ^ 2 ∈ ball (0 : ℂ) 1 := fun z hz ↦ by
          rw [mem_ball_zero_iff, norm_pow]
          have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
          nlinarith [norm_nonneg z]
        have hcomp :
            DifferentiableOn ℂ (fun z : ℂ ↦ diskZeroExtend f.val (z ^ 2)) (ball (0 : ℂ) 1) :=
          f.property.comp (differentiableOn_id.pow 2) hsq_ball
        refine hcomp.congr fun z hz ↦ ?_
        have hzc : z ∈ closedBall (0 : ℂ) 1 := ball_subset_closedBall hz
        have hz2 : z ^ 2 ∈ closedBall (0 : ℂ) 1 := ball_subset_closedBall (hsq_ball z hz)
        rw [diskZeroExtend_of_mem _ hzc, diskZeroExtend_of_mem f.val hz2]
        rfl⟩
    change ‖g‖ = ‖f‖
    apply le_antisymm
    · refine (ContinuousMap.norm_le g.val (norm_nonneg f)).mpr fun z ↦ ?_
      exact norm_diskAlgebra_apply_le f _
    · refine (ContinuousMap.norm_le f.val (norm_nonneg g)).mpr fun w ↦ ?_
      let z : ℂ :=
        (Real.sqrt ‖w.val‖ : ℂ) * Complex.exp ((Complex.arg w.val / 2 : ℝ) * Complex.I)
      have hz_norm : ‖z‖ = Real.sqrt ‖w.val‖ := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (Real.sqrt_nonneg _), Complex.norm_exp_ofReal_mul_I, mul_one]
      have hz_mem : z ∈ closedBall (0 : ℂ) 1 := by
        rw [mem_closedBall_zero_iff, hz_norm]
        refine Real.sqrt_le_iff.mpr ⟨zero_le_one, ?_⟩
        simpa using mem_closedBall_zero_iff.mp w.property
      have hz_sq : z ^ 2 = w.val := by
        have h1 : z ^ 2 = ((Real.sqrt ‖w.val‖ ^ 2 : ℝ) : ℂ) *
            Complex.exp ((Complex.arg w.val : ℝ) * Complex.I) := by
          dsimp [z]
          rw [mul_pow, ← Complex.ofReal_pow, ← exp_natCast_mul]
          congr 2
          push_cast
          ring
        rw [h1, Real.sq_sqrt (norm_nonneg w.val), Complex.norm_mul_exp_arg_mul_I]
      have hw_eq : f.val w = g.val ⟨z, hz_mem⟩ := by
        change f.val w = f.val ⟨z ^ 2, _⟩
        congr 1; exact Subtype.ext hz_sq.symm
      rw [hw_eq]
      exact norm_diskAlgebra_apply_le g ⟨z, hz_mem⟩

/-- Explicit underlying function formula for `Complex.DiskAlgebra.compSqIsometry`. -/
lemma compSqIsometry_def (f : DiskAlgebra) :
    ⇑(compSqIsometry f).val =
      fun z : closedBall (0 : ℂ) 1 ↦ f.val ⟨z.val ^ 2, mem_closedBall_zero_iff.mpr (by
        rw [norm_pow]
        have hz1 : ‖z.val‖ ≤ 1 := mem_closedBall_zero_iff.mp z.property
        nlinarith [norm_nonneg z.val])⟩ :=
  rfl

/-- Pointwise evaluation of `Complex.DiskAlgebra.compSqIsometry`. -/
@[simp, grind =]
lemma compSqIsometry_apply (f : DiskAlgebra) (z : closedBall (0 : ℂ) 1) :
    (compSqIsometry f).val z = f.val ⟨z.val ^ 2, mem_closedBall_zero_iff.mpr (by
      rw [norm_pow]
      have hz1 : ‖z.val‖ ≤ 1 := mem_closedBall_zero_iff.mp z.property
      nlinarith [norm_nonneg z.val])⟩ :=
  rfl

/-- Positive witness: `Complex.DiskAlgebra.compSqIsometry` is not surjective (since `diskCoord`
is not in its range), yet satisfies the El-Gebeily--Wolfe boundary representation with
`K = Set.univ`, `ρ(ξ) = 1`, and the non-injective surjection `φ(ξ) = ξ ^ 2`. -/
theorem not_surjective_compSqIsometry :
    ¬ Function.Surjective compSqIsometry ∧
      Function.Surjective (fun ξ : Circle ↦ ξ ^ 2) ∧
      ¬ Function.Injective (fun ξ : Circle ↦ ξ ^ 2) ∧
      ∀ (f : DiskAlgebra) (ξ : Circle),
        ((1 : Circle) : ℂ) *
            (compSqIsometry f).val ⟨(ξ : ℂ), mem_closedBall_zero_iff.mpr (Circle.norm_coe ξ).le⟩ =
          f.val ⟨((ξ ^ 2 : Circle) : ℂ),
            mem_closedBall_zero_iff.mpr (Circle.norm_coe (ξ ^ 2)).le⟩ := by
  refine ⟨fun hsurj ↦ ?_, fun η ↦ ?_, fun hinj ↦ ?_, fun f ξ ↦ ?_⟩
  · obtain ⟨f, hf⟩ := hsurj diskCoord
    have h1 := congrArg (fun g : DiskAlgebra ↦ g.val ⟨1, mem_closedBall_zero_iff.mpr (by simp)⟩) hf
    have hm1 :=
      congrArg (fun g : DiskAlgebra ↦ g.val ⟨-1, mem_closedBall_zero_iff.mpr (by simp)⟩) hf
    change f.val ⟨(1 : ℂ) ^ 2, _⟩ = (1 : ℂ) at h1
    change f.val ⟨(-1 : ℂ) ^ 2, _⟩ = (-1 : ℂ) at hm1
    have hpt : f.val ⟨(-1 : ℂ) ^ 2, by
          rw [mem_closedBall_zero_iff, norm_pow, norm_neg, norm_one, one_pow]⟩ =
        f.val ⟨(1 : ℂ) ^ 2, by
          rw [mem_closedBall_zero_iff, norm_pow, norm_one, one_pow]⟩ := by
      congr 1; apply Subtype.ext; norm_num
    rw [hpt, h1] at hm1
    norm_num at hm1
  · let z : ℂ := Complex.exp ((Complex.arg (η : ℂ) / 2 : ℝ) * Complex.I)
    have hz_norm : ‖z‖ = 1 := Complex.norm_exp_ofReal_mul_I _
    refine ⟨⟨z, mem_sphere_zero_iff_norm.mpr hz_norm⟩, Circle.ext ?_⟩
    change z ^ 2 = (η : ℂ)
    dsimp [z]
    rw [← exp_natCast_mul]
    have harg : (2 : ℕ) * (((Complex.arg (η : ℂ) / 2 : ℝ) : ℂ) * Complex.I) =
        (Complex.arg (η : ℂ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [harg]
    have hη := Complex.norm_mul_exp_arg_mul_I (η : ℂ)
    rwa [Circle.norm_coe, Complex.ofReal_one, one_mul] at hη
  · have h := hinj (a₁ := (1 : Circle)) (a₂ := (-1 : Circle)) (by ext; simp)
    exact (Circle.neg_ne_self (1 : Circle)).symm h
  · rw [Circle.coe_one, one_mul, compSqIsometry_apply]
    congr 2

/-- Rank-one origin-evaluation contraction $f \mapsto f(0)\mathbf{1}$ on
`Complex.DiskAlgebra`. -/
noncomputable def evalZeroConstCLM : DiskAlgebra →L[ℂ] DiskAlgebra where
  toFun f := (f.val ⟨0, mem_closedBall_self zero_le_one⟩) • 1
  map_add' f g := by simp [add_smul]
  map_smul' c f := by simp [smul_smul]
  cont :=
    ((ContinuousMap.evalCLM ℂ
      (⟨0, mem_closedBall_self zero_le_one⟩ : closedBall (0 : ℂ) 1)).continuous.comp
      continuous_subtypeVal).smul continuous_const

/-- Explicit formula for `Complex.DiskAlgebra.evalZeroConstCLM`. -/
lemma evalZeroConstCLM_def (f : DiskAlgebra) :
    evalZeroConstCLM f = (f.val ⟨0, mem_closedBall_self zero_le_one⟩) • 1 :=
  rfl

/-- Pointwise evaluation of `Complex.DiskAlgebra.evalZeroConstCLM`. -/
@[simp, grind =]
lemma evalZeroConstCLM_apply (f : DiskAlgebra) (z : closedBall (0 : ℂ) 1) :
    (evalZeroConstCLM f).val z = f.val ⟨0, mem_closedBall_self zero_le_one⟩ := by
  change ((f.val ⟨0, mem_closedBall_self zero_le_one⟩) • (1 : DiskAlgebra)).val z = _
  simp

/-- Negative witness: `Complex.DiskAlgebra.evalZeroConstCLM` has operator norm `1`, is not an
isometry, and fails the El-Gebeily--Wolfe boundary representation for every nonempty `K` and
any maps `ρ, φ : K → Circle`. -/
theorem not_boundary_weightedComp_evalZeroConstCLM :
    ‖evalZeroConstCLM‖ = 1 ∧
      ¬ Isometry evalZeroConstCLM ∧
      ¬ ∃ (K : Set Circle) (ρ φ : K → Circle),
          Function.Surjective φ ∧
            ∀ (f : DiskAlgebra) (ξ : K),
              (ρ ξ : ℂ) * (evalZeroConstCLM f).val
                  ⟨(ξ.val : ℂ), mem_closedBall_zero_iff.mpr (Circle.norm_coe ξ.val).le⟩ =
                f.val ⟨(φ ξ : ℂ), mem_closedBall_zero_iff.mpr (Circle.norm_coe (φ ξ)).le⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · apply le_antisymm
    · refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f ↦ ?_
      rw [one_mul]
      refine (ContinuousMap.norm_le _ (norm_nonneg f)).mpr fun z ↦ ?_
      change ‖(evalZeroConstCLM f).val z‖ ≤ ‖f‖
      rw [evalZeroConstCLM_apply]
      exact norm_diskAlgebra_apply_le f _
    · have h := evalZeroConstCLM.le_opNorm (1 : DiskAlgebra)
      have h1 : evalZeroConstCLM (1 : DiskAlgebra) = 1 := by
        apply Subtype.ext; ext z; simp
      rwa [h1, norm_one_diskAlgebra, mul_one] at h
  · intro hiso
    have hd := hiso.dist_eq diskCoord 0
    have h0 : evalZeroConstCLM diskCoord = 0 := by
      apply Subtype.ext; ext z; simp
    rw [h0, map_zero, dist_self, dist_zero_right, norm_diskCoord] at hd
    exact zero_ne_one hd
  · rintro ⟨K, ρ, φ, hφ_surj, hrep⟩
    obtain ⟨ξ, -⟩ := hφ_surj 1
    have h := hrep diskCoord ξ
    rw [evalZeroConstCLM_apply] at h
    change (ρ ξ : ℂ) * (0 : ℂ) = ((φ ξ : Circle) : ℂ) at h
    rw [mul_zero] at h
    exact (Circle.coe_ne_zero (φ ξ)) h.symm

private lemma continuous_diskZeroExtend_circleMap (f : DiskAlgebra) :
    Continuous fun θ : ℝ ↦ diskZeroExtend f.val (circleMap 0 1 θ) :=
  (continuousOn_diskZeroExtend f.val).comp_continuous (continuous_circleMap 0 1)
    fun θ ↦ circleMap_mem_closedBall 0 zero_le_one θ

private lemma norm_halfCircleIntegral_le (a b : ℝ) (hab : b - a = Real.pi) (f : DiskAlgebra) :
    ‖(Real.pi⁻¹ : ℂ) * ∫ θ in a..b, diskZeroExtend f.val (circleMap 0 1 θ)‖ ≤ 1 * ‖f‖ := by
  rw [one_mul, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
  have hbd : ‖∫ θ in a..b, diskZeroExtend f.val (circleMap 0 1 θ)‖ ≤ ‖f‖ * |b - a| :=
    intervalIntegral.norm_integral_le_of_norm_le_const fun θ _ ↦ norm_diskZeroExtend_le f.val _
  rw [hab, abs_of_pos Real.pi_pos] at hbd
  calc Real.pi⁻¹ * ‖∫ θ in a..b, diskZeroExtend f.val (circleMap 0 1 θ)‖
      ≤ Real.pi⁻¹ * (‖f‖ * Real.pi) := mul_le_mul_of_nonneg_left hbd (by positivity)
    _ = ‖f‖ := by field_simp [Real.pi_ne_zero]

private noncomputable def halfCircleDual (a b : ℝ) (hab : b - a = Real.pi) :
    StrongDual ℂ DiskAlgebra :=
  let lin : DiskAlgebra →ₗ[ℂ] ℂ :=
    { toFun := fun f ↦ (Real.pi⁻¹ : ℂ) * ∫ θ in a..b, diskZeroExtend f.val (circleMap 0 1 θ)
      map_add' := fun f g ↦ by
        have heq : (fun θ ↦ diskZeroExtend (f + g).val (circleMap 0 1 θ)) =
            fun θ ↦ diskZeroExtend f.val (circleMap 0 1 θ) +
              diskZeroExtend g.val (circleMap 0 1 θ) := funext fun θ ↦ by
          have hm := circleMap_mem_closedBall (0 : ℂ) zero_le_one θ
          rw [diskZeroExtend_of_mem _ hm, diskZeroExtend_of_mem _ hm, diskZeroExtend_of_mem _ hm]
          rfl
        rw [heq, intervalIntegral.integral_add
          ((continuous_diskZeroExtend_circleMap f).intervalIntegrable _ _)
          ((continuous_diskZeroExtend_circleMap g).intervalIntegrable _ _), mul_add]
      map_smul' := fun c f ↦ by
        have heq : (fun θ ↦ diskZeroExtend (c • f).val (circleMap 0 1 θ)) =
            fun θ ↦ c • diskZeroExtend f.val (circleMap 0 1 θ) := funext fun θ ↦ by
          have hm := circleMap_mem_closedBall (0 : ℂ) zero_le_one θ
          rw [diskZeroExtend_of_mem _ hm, diskZeroExtend_of_mem _ hm]
          rfl
        rw [heq, intervalIntegral.integral_smul, smul_eq_mul, smul_eq_mul]
        simp only [RingHom.id_apply]
        ring }
  lin.mkContinuous 1 (norm_halfCircleIntegral_le a b hab)

private lemma halfCircleDual_mem_closedBall (a b : ℝ) (hab : b - a = Real.pi) :
    halfCircleDual a b hab ∈ Metric.closedBall (0 : StrongDual ℂ DiskAlgebra) 1 := by
  simp only [mem_closedBall_zero_iff]
  exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one (norm_halfCircleIntegral_le a b hab)

/-- Negative extreme-point witness: evaluation at the interior point `0 ∈ ball (0 : ℂ) 1` is not
a real extreme point of the closed unit ball of `StrongDual ℂ Complex.DiskAlgebra`. -/
theorem evalCLM_zero_notMem_extremePoints_closedBall_one :
    evalCLM ⟨0, mem_closedBall_self zero_le_one⟩ ∉
      Set.extremePoints ℝ (Metric.closedBall (0 : StrongDual ℂ DiskAlgebra) 1) := by
  let ψ₁ := halfCircleDual 0 Real.pi (sub_zero Real.pi)
  let ψ₂ := halfCircleDual Real.pi (2 * Real.pi) (by ring)
  intro hext
  have hseg : evalCLM ⟨0, mem_closedBall_self zero_le_one⟩ ∈ openSegment ℝ ψ₁ ψ₂ := by
    refine ⟨1 / 2, 1 / 2, by positivity, by positivity, by norm_num, ?_⟩
    ext f
    rw [add_apply, FunLike.coe_smul, Pi.smul_apply, FunLike.coe_smul, Pi.smul_apply,
      evalCLM_apply]
    change (1 / 2 : ℝ) • ((Real.pi⁻¹ : ℂ) * ∫ θ in (0 : ℝ)..Real.pi,
        diskZeroExtend f.val (circleMap 0 1 θ)) +
      (1 / 2 : ℝ) • ((Real.pi⁻¹ : ℂ) * ∫ θ in Real.pi..(2 * Real.pi),
        diskZeroExtend f.val (circleMap 0 1 θ)) = f.val ⟨0, mem_closedBall_self zero_le_one⟩
    have hadd_int := intervalIntegral.integral_add_adjacent_intervals
      ((continuous_diskZeroExtend_circleMap f).intervalIntegrable (μ := MeasureTheory.volume)
        0 Real.pi)
      ((continuous_diskZeroExtend_circleMap f).intervalIntegrable (μ := MeasureTheory.volume)
        Real.pi (2 * Real.pi))
    have havg : Real.circleAverage (diskZeroExtend f.val) 0 1 =
        f.val ⟨0, mem_closedBall_self zero_le_one⟩ := by
      have hdiff : DiffContOnCl ℂ (diskZeroExtend f.val) (ball 0 |(1 : ℝ)|) := by
        rw [abs_one]
        refine ⟨f.property, ?_⟩
        rw [closure_ball _ one_ne_zero]
        exact continuousOn_diskZeroExtend f.val
      simpa [diskZeroExtend_of_mem f.val
          (mem_closedBall_self zero_le_one)] using hdiff.circleAverage
    rw [← havg, Real.circleAverage_def, Complex.real_smul, Complex.real_smul,
      Complex.real_smul]
    push_cast
    rw [← mul_add, ← mul_add, hadd_int]
    ring
  have heq : ψ₁ = evalCLM ⟨0, mem_closedBall_self zero_le_one⟩ :=
    (mem_extremePoints_iff_left.mp hext).2 ψ₁
      (halfCircleDual_mem_closedBall 0 Real.pi (sub_zero Real.pi))
      ψ₂ (halfCircleDual_mem_closedBall Real.pi (2 * Real.pi) (by ring)) hseg
  have hcoord := DFunLike.congr_fun heq diskCoord
  rw [evalCLM_apply, coe_diskCoord_apply] at hcoord
  have hint_coord : ∫ θ in (0 : ℝ)..Real.pi,
      diskZeroExtend diskCoord.val (circleMap 0 1 θ) = 2 * Complex.I := by
    have heq_integrand : (fun θ : ℝ ↦ diskZeroExtend diskCoord.val (circleMap 0 1 θ)) =
        fun θ : ℝ ↦ Complex.exp (θ * Complex.I) := funext fun θ ↦ by
      rw [diskZeroExtend_of_mem _ (circleMap_mem_closedBall 0 zero_le_one θ), coe_diskCoord_apply]
      dsimp only
      rw [circleMap_zero, Complex.ofReal_one, one_mul]
    rw [heq_integrand]
    have hderiv : ∀ θ ∈ uIcc (0 : ℝ) Real.pi,
        HasDerivAt (fun t : ℝ ↦ Complex.exp (t * Complex.I) / Complex.I)
          (Complex.exp (θ * Complex.I)) θ := fun θ _ ↦ by
      have h1 : HasDerivAt (fun t : ℝ ↦ (t : ℂ) * Complex.I) Complex.I θ := by
        simpa using (Complex.ofRealCLM.hasDerivAt).mul_const Complex.I
      have h2 := h1.cexp.div_const Complex.I
      simpa [mul_div_cancel_right₀ _ Complex.I_ne_zero] using h2
    have hint_cexp :
        IntervalIntegrable (fun θ : ℝ ↦ Complex.exp (θ * Complex.I))
          MeasureTheory.volume 0 Real.pi :=
      (Complex.continuous_exp.comp
        (Complex.continuous_ofReal.mul continuous_const)).intervalIntegrable 0 Real.pi
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_cexp]
    rw [Complex.ofReal_zero, zero_mul, Complex.exp_zero, Complex.exp_pi_mul_I]
    field_simp [Complex.I_ne_zero]
    rw [Complex.I_sq]
    ring
  change (Real.pi⁻¹ : ℂ) * ∫ θ in (0 : ℝ)..Real.pi,
      diskZeroExtend diskCoord.val (circleMap 0 1 θ) = 0 at hcoord
  rw [hint_coord] at hcoord
  have him := congrArg Complex.im hcoord
  simp [Real.pi_ne_zero] at him

end Witnesses

end DiskAlgebra

end Complex

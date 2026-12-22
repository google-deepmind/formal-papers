/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.EllipticBoundarySystems.BogovskiiKernel
public import PaperLib.Analysis.BoundedVariation.OperatorBV.SmithAveraging
public import Mathlib.Analysis.Calculus.LineDeriv.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Calculus.BumpFunction.Convolution
import TauCeti.MeasureTheory.Function.Lp.ApproximateIdentity.Basic
import TauCeti.MeasureTheory.Function.Lp.ApproximateIdentity.Bilinear
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Integral.CalderonZygmund.InnerProductSpace
import TauCeti.MeasureTheory.Integral.Dilation

/-!
# Calderón–Zygmund $L^p$ Gradient Estimates for the Smith Radial-Averaging Operator

Combining the global $L^2(\mathbb{R}^d)$ Fourier--Plancherel gradient bound for `smithAvgOp` (proved
in `PaperLib.Analysis.BoundedVariation.OperatorBV.SmithAveraging`) with standard
Calderón--Zygmund kernel estimates on $L^2(\mathbb{R}^d)$, this module proves $L^p(U)$ boundedness
of `smithAvgOp ψ f` and all its first-order partial derivatives for $1 < p < \infty$ on any bounded
open set $U \subset \mathbb{R}^d$ ($d > 0$) star-shaped with respect to an open ball containing the
support of $\psi$. All proofs rely only on standard Lean axioms.

## Main declarations

* `PaperLib.OperatorBV.exists_eLpNorm_lineDeriv_smithAvgOp_le`: $L^p(U)$ boundedness of `smithAvgOp
  ψ f` and all coordinate derivatives for $1 < p < \infty$ on bounded star-shaped open sets $U$.

## References

* Pascal Steinke, *Inequalities for $\mathrm{BV}^{\mathbb{A}} $-Functions*, arXiv:2112.06019
  (2021) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

namespace PaperLib.OperatorBV

open Bornology Filter MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff Convolution Distributions ENNReal InnerProductSpace Interval LineDeriv NNReal
  Pointwise Real RealInnerProductSpace Topology

private abbrev Euc (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-! ### 1. Localized `L²` operator and standard Calderón–Zygmund kernel estimates -/

section LocalizedOperatorAndKernel

variable {d : ℕ}

private lemma contDiff_lineDeriv_dir {g : Euc d → ℝ} (hg : ContDiff ℝ ∞ g) (v : Euc d) :
    ContDiff ℝ ∞ (fun x ↦ lineDeriv ℝ g x v) := by
  have heq : (fun x ↦ lineDeriv ℝ g x v) = fun x ↦ fderiv ℝ g x v :=
    funext fun x ↦ (hg.differentiable (by simp) x).lineDeriv_eq_fderiv
  rw [heq]; exact (hg.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

private lemma tsupport_lineDeriv_subset (g : Euc d → ℝ) (v : Euc d) :
    tsupport (fun x ↦ lineDeriv ℝ g x v) ⊆ tsupport g := by
  refine closure_minimal (fun x hx ↦ ?_) (isClosed_tsupport g)
  by_contra hnx
  have h0 : g =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := Filter.eventually_of_mem
    ((isOpen_compl_iff.2 (isClosed_tsupport g)).mem_nhds hnx)
    fun y hy ↦ image_eq_zero_of_notMem_tsupport hy
  have hzero : lineDeriv ℝ g x v = 0 := by
    rw [h0.lineDeriv_eq, (differentiableAt_const (0 : ℝ)).lineDeriv_eq_fderiv]; simp
  exact hx hzero

private lemma hasCompactSupport_lineDeriv {g : Euc d → ℝ} (hgc : HasCompactSupport g) (v : Euc d) :
    HasCompactSupport (fun x ↦ lineDeriv ℝ g x v) :=
  HasCompactSupport.of_support_subset_isCompact hgc
    ((subset_tsupport _).trans (tsupport_lineDeriv_subset g v))

private def lpTopEquiv :
    Lp ℝ 2 (volume.restrict ((⊤ : Opens (Euc d)) : Set (Euc d))) ≃ₗᵢ[ℝ]
      Lp ℝ 2 (volume : Measure (Euc d)) :=
  Lp.compMeasurePreservingₗᵢEquiv ℝ
    ⟨measurable_id, by simp⟩ ⟨measurable_id, by simp⟩ (.of_forall fun _ ↦ rfl)

private def testFunctionLpTop :
    𝓓((⊤ : Opens (Euc d)), ℝ) →ₗ[ℝ] Lp ℝ 2 (volume : Measure (Euc d)) :=
  lpTopEquiv.toLinearMap.comp
    (TauCeti.testFunctionLpₗ (volume : Measure (Euc d)) (⊤ : Opens (Euc d)) 2)

private lemma denseRange_testFunctionLpTop : DenseRange (testFunctionLpTop (d := d)) :=
  lpTopEquiv.surjective.denseRange.comp
    (TauCeti.PDE.denseRange_testFunctionLpₗ (⊤ : Opens (Euc d))) lpTopEquiv.continuous

private lemma testFunctionLpTop_eq_toLp (φ : 𝓓((⊤ : Opens (Euc d)), ℝ)) :
    testFunctionLpTop φ =
      (φ.continuous.memLp_of_hasCompactSupport φ.hasCompactSupport).toLp (φ : Euc d → ℝ) := by
  refine Lp.ext ?_
  have h1 := Lp.coeFn_compMeasurePreservingₗᵢEquiv (𝕜 := ℝ)
    (⟨measurable_id, by simp⟩ : MeasurePreserving id (volume : Measure (Euc d))
      (volume.restrict ((⊤ : Opens (Euc d)) : Set (Euc d))))
    ⟨measurable_id, by simp⟩ (.of_forall fun _ ↦ rfl)
    (TauCeti.testFunctionLpₗ (volume : Measure (Euc d)) (⊤ : Opens (Euc d)) 2 φ)
  have h2 : (TauCeti.testFunctionLpₗ (volume : Measure (Euc d)) (⊤ : Opens (Euc d)) 2 φ :
      Euc d → ℝ) =ᵐ[volume] (φ : Euc d → ℝ) := by
    rw [TauCeti.testFunctionLpₗ_apply]
    have h : ∀ᵐ x ∂(volume.restrict (Set.univ : Set (Euc d))),
        (TauCeti.testFunctionLp (mu := (volume : Measure (Euc d)))
          (Omega := (⊤ : Opens (Euc d))) 2 φ : Euc d → ℝ) x = (φ : Euc d → ℝ) x :=
      TauCeti.testFunctionLp_apply_ae (mu := (volume : Measure (Euc d)))
        (Omega := (⊤ : Opens (Euc d))) 2 φ
    rwa [Measure.restrict_univ] at h
  exact (h1.trans h2).trans
    (φ.continuous.memLp_of_hasCompactSupport φ.hasCompactSupport).coeFn_toLp.symm

private def smithLocalizedFun (η ψ : Euc d → ℝ) (j : Fin d) (g : Euc d → ℝ) (x : Euc d) : ℝ :=
  η x * lineDeriv ℝ (smithAvgOp ψ (fun y ↦ η y * g y)) x (EuclideanSpace.single j (1 : ℝ))

private lemma contDiff_smithLocalizedFun {η ψ g : Euc d → ℝ} {j : Fin d}
    (hη : ContDiff ℝ ∞ η) (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ) (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (smithLocalizedFun η ψ j g) :=
  hη.mul (contDiff_lineDeriv_dir (contDiff_smithAvgOp hψ hψc (hη.mul hg)) _)

private def smithLocalizedTestMap {η ψ : Euc d → ℝ}
    (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η)
    (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ) (j : Fin d) :
    𝓓((⊤ : Opens (Euc d)), ℝ) →ₗ[ℝ] Lp ℝ 2 (volume : Measure (Euc d)) where
  toFun φ :=
    ((contDiff_smithLocalizedFun hη hψ hψc φ.contDiff).continuous.memLp_of_hasCompactSupport
      (p := 2) (μ := volume) hηc.mul_right).toLp (smithLocalizedFun η ψ j φ)
  map_add' φ₁ φ₂ := by
    rw [← MemLp.toLp_add]
    refine MemLp.toLp_congr _ _ (Eventually.of_forall fun x ↦ ?_)
    have hfun : smithAvgOp ψ (fun y ↦ η y * (φ₁ y + φ₂ y)) =
        smithAvgOp ψ (fun y ↦ η y * φ₁ y) + smithAvgOp ψ (fun y ↦ η y * φ₂ y) :=
      funext fun z ↦ by
        simpa [mul_add] using smithAvgOp_add hψ.continuous hψc
          (hη.continuous.mul φ₁.continuous) (hη.continuous.mul φ₂.continuous) z
    have h1 := ((contDiff_smithAvgOp hψ hψc (hη.mul φ₁.contDiff)).differentiable (by simp) x)
    have h2 := ((contDiff_smithAvgOp hψ hψc (hη.mul φ₂.contDiff)).differentiable (by simp) x)
    simp only [Pi.add_apply, smithLocalizedFun, hfun, (h1.add h2).lineDeriv_eq_fderiv,
      h1.lineDeriv_eq_fderiv, h2.lineDeriv_eq_fderiv, fderiv_add h1 h2, add_apply]; ring
  map_smul' c φ := by
    rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
    refine MemLp.toLp_congr _ _ (Eventually.of_forall fun x ↦ ?_)
    have hfun : smithAvgOp ψ (fun y ↦ η y * (c * φ y)) = c • smithAvgOp ψ (fun y ↦ η y * φ y) :=
      funext fun z ↦ by
        simpa [mul_left_comm] using smithAvgOp_smul c z (ψ := ψ) (g := fun y ↦ η y * φ y)
    have h1 := ((contDiff_smithAvgOp hψ hψc (hη.mul φ.contDiff)).differentiable (by simp) x)
    simp only [Pi.smul_apply, smul_eq_mul, smithLocalizedFun, FunLike.coe_smul, hfun,
      (h1.const_smul c).lineDeriv_eq_fderiv, h1.lineDeriv_eq_fderiv, fderiv_const_smul h1]; ring

private lemma exists_norm_smithLocalizedTestMap_le {η ψ : Euc d → ℝ}
    (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η) (hη_bd : ∀ x, ‖η x‖ ≤ 1)
    (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ) (j : Fin d) :
    ∃ C : ℝ, ∀ φ : 𝓓((⊤ : Opens (Euc d)), ℝ),
      ‖smithLocalizedTestMap hη hηc hψ hψc j φ‖ ≤ C * ‖testFunctionLpTop φ‖ := by
  obtain ⟨C, hC_nn, hC⟩ := exists_integral_norm_sq_lineDeriv_smithAvgOp_le hψ hψc
  refine ⟨Real.sqrt C, fun φ ↦ ?_⟩
  refine le_of_sq_le_sq ?_ (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
  rw [mul_pow, Real.sq_sqrt hC_nn, testFunctionLpTop_eq_toLp,
    ← Lp.integral_norm_sq_eq_norm_sq, ← Lp.integral_norm_sq_eq_norm_sq]
  have hmemL : MemLp (smithLocalizedFun η ψ j φ) 2 volume :=
    (contDiff_smithLocalizedFun hη hψ hψc φ.contDiff).continuous.memLp_of_hasCompactSupport
      (p := 2) (μ := volume) hηc.mul_right
  have hL : ∫ x, ‖(smithLocalizedTestMap hη hηc hψ hψc j φ : Euc d → ℝ) x‖ ^ 2 =
      ∫ x, ‖smithLocalizedFun η ψ j φ x‖ ^ 2 :=
    integral_congr_ae (hmemL.coeFn_toLp.mono fun x hx ↦ by
      dsimp only [smithLocalizedTestMap, LinearMap.coe_mk, AddHom.coe_mk]; rw [hx])
  have hmemφ : MemLp (φ : Euc d → ℝ) 2 volume :=
    φ.continuous.memLp_of_hasCompactSupport (p := 2) (μ := volume) φ.hasCompactSupport
  have hR : ∫ x, ‖(hmemφ.toLp (φ : Euc d → ℝ) : Euc d → ℝ) x‖ ^ 2 =
      ∫ x, ‖(φ : Euc d → ℝ) x‖ ^ 2 :=
    integral_congr_ae (hmemφ.coeFn_toLp.mono fun x hx ↦ by dsimp only; rw [hx])
  rw [hL, hR]
  have hv : ‖EuclideanSpace.single j (1 : ℝ)‖ ≤ 1 := by
    rw [(EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin d)).1 j]
  have hbound := hC (hη.mul φ.contDiff) hηc.mul_right (EuclideanSpace.single j (1 : ℝ)) hv
  have hS_cd := contDiff_smithAvgOp hψ hψc (hη.mul φ.contDiff)
  have hS_cs : HasCompactSupport (smithAvgOp ψ (fun y ↦ η y * φ y)) :=
    hasCompactSupport_smithAvgOp hψc hηc.mul_right
  have hint_sq {g : Euc d → ℝ} (hg : Continuous g) (hgc : HasCompactSupport g) :
      Integrable (fun x ↦ ‖g x‖ ^ 2) volume :=
    ((continuous_pow 2).comp hg.norm).integrable_of_hasCompactSupport
      (hgc.comp_left (g := fun r : ℝ ↦ ‖r‖ ^ 2) (by simp))
  have hint1 := hint_sq (contDiff_smithLocalizedFun (j := j) hη hψ hψc φ.contDiff).continuous
    hηc.mul_right
  have hint2 := hint_sq (contDiff_lineDeriv_dir hS_cd (EuclideanSpace.single j (1 : ℝ))).continuous
    (hasCompactSupport_lineDeriv hS_cs _)
  have hint3 := hint_sq (hη.continuous.mul φ.continuous) hηc.mul_right
  have hint4 := hint_sq φ.continuous φ.hasCompactSupport
  calc ∫ x, ‖smithLocalizedFun η ψ j φ x‖ ^ 2
      ≤ ∫ x, ‖lineDeriv ℝ (smithAvgOp ψ (fun y ↦ η y * φ y)) x
          (EuclideanSpace.single j (1 : ℝ))‖ ^ 2 := by
        refine integral_mono hint1 hint2 fun x ↦ ?_
        dsimp only [smithLocalizedFun]; rw [norm_mul, mul_pow]
        have : ‖η x‖ ^ 2 ≤ 1 := by nlinarith [hη_bd x, norm_nonneg (η x)]
        nlinarith [sq_nonneg ‖lineDeriv ℝ (smithAvgOp ψ (fun y ↦ η y * φ y)) x
          (EuclideanSpace.single j (1 : ℝ))‖]
    _ ≤ C * ∫ x, ‖η x * φ x‖ ^ 2 := hbound
    _ ≤ C * ∫ x, ‖(φ : Euc d → ℝ) x‖ ^ 2 := by
        refine mul_le_mul_of_nonneg_left (integral_mono hint3 hint4 fun x ↦ ?_) hC_nn
        rw [norm_mul, mul_pow]
        have : ‖η x‖ ^ 2 ≤ 1 := by nlinarith [hη_bd x, norm_nonneg (η x)]
        nlinarith [sq_nonneg ‖(φ : Euc d → ℝ) x‖]

private def smithLocalizedOp {η ψ : Euc d → ℝ}
    (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η)
    (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ) (j : Fin d) :
    Lp ℝ 2 (volume : Measure (Euc d)) →L[ℝ] Lp ℝ 2 (volume : Measure (Euc d)) :=
  (smithLocalizedTestMap hη hηc hψ hψc j).extendOfNorm testFunctionLpTop

private lemma smithLocalizedOp_ae_eq_smooth {η ψ g : Euc d → ℝ}
    (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η) (hη_bd : ∀ x, ‖η x‖ ≤ 1)
    (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ) (j : Fin d)
    (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g) :
    (smithLocalizedOp hη hηc hψ hψc j
      ((hg.continuous.memLp_of_hasCompactSupport hgc).toLp g) : Euc d → ℝ) =ᵐ[volume]
      smithLocalizedFun η ψ j g := by
  let φ : 𝓓((⊤ : Opens (Euc d)), ℝ) := ⟨g, hg, hgc, subset_univ _⟩
  have hφ_eq : (hg.continuous.memLp_of_hasCompactSupport hgc).toLp g = testFunctionLpTop φ :=
    (testFunctionLpTop_eq_toLp φ).symm
  rw [hφ_eq, smithLocalizedOp,
    LinearMap.extendOfNorm_eq denseRange_testFunctionLpTop
      (exists_norm_smithLocalizedTestMap_le hη hηc hη_bd hψ hψc j) φ]
  exact ((contDiff_smithLocalizedFun hη hψ hψc hg).continuous.memLp_of_hasCompactSupport
    (p := 2) (μ := volume) hηc.mul_right).coeFn_toLp

private def smithKernelScalar (η ψ : Euc d → ℝ) (j : Fin d) (x z : Euc d) : ℝ :=
  if x = z then 0 else
    η x * η z * ∫ r in Set.Ioi (2 : ℝ),
      r ^ ((d : ℝ) - 2) * (1 - r) *
        lineDeriv ℝ ψ ((1 - r) • x + r • z) (EuclideanSpace.single j (1 : ℝ))

private def smithKernel (η ψ : Euc d → ℝ) (j : Fin d) (x z : Euc d) : ℝ →L[ℝ] ℝ :=
  smithKernelScalar η ψ j x z • ContinuousLinearMap.id ℝ ℝ

private lemma stronglyMeasurable_smithKernel {η ψ : Euc d → ℝ}
    (hη : Continuous η) (hψ : ContDiff ℝ ∞ ψ) (j : Fin d) :
    StronglyMeasurable (Function.uncurry (smithKernel η ψ j)) := by
  have hld := (contDiff_lineDeriv_dir hψ (EuclideanSpace.single j (1 : ℝ))).continuous
  have haff : Continuous (fun q : (Euc d × Euc d) × ℝ ↦ (1 - q.2) • q.1.1 + q.2 • q.1.2) := by
    fun_prop
  have hF : Measurable (fun q : (Euc d × Euc d) × ℝ ↦ q.2 ^ ((d : ℝ) - 2) * (1 - q.2) *
      lineDeriv ℝ ψ ((1 - q.2) • q.1.1 + q.2 • q.1.2) (EuclideanSpace.single j (1 : ℝ))) :=
    ((measurable_snd.pow_const _).mul (measurable_const.sub measurable_snd)).mul
      (hld.measurable.comp haff.measurable)
  have hsc : StronglyMeasurable (Function.uncurry (smithKernelScalar η ψ j)) :=
    StronglyMeasurable.ite (isClosed_diagonal.measurableSet) stronglyMeasurable_const
      ((((hη.comp continuous_fst).mul (hη.comp continuous_snd)).stronglyMeasurable).mul
        hF.stronglyMeasurable.integral_prod_right')
  exact hsc.smul stronglyMeasurable_const

private lemma exists_lipschitz_of_contDiff_compact {g : Euc d → ℝ}
    (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ x y : Euc d, ‖g x - g y‖ ≤ L * dist x y := by
  obtain ⟨M, hM⟩ :=
    (hgc.fderiv ℝ).exists_bound_of_continuousOn (hg.continuous_fderiv (by simp)).continuousOn
  refine ⟨max M 0, le_max_right _ _, fun x y ↦ ?_⟩
  have hbd (z : Euc d) (_ : z ∈ (Set.univ : Set (Euc d))) : ‖fderiv ℝ g z‖ ≤ max M 0 := by
    by_cases hz : z ∈ tsupport (fderiv ℝ g)
    · exact (hM z hz).trans (le_max_left _ _)
    · rw [image_eq_zero_of_notMem_tsupport hz, norm_zero]; exact le_max_right _ _
  have h := convex_univ.norm_image_sub_le_of_norm_fderiv_le
    (fun z _ ↦ hg.differentiable (by simp) z) hbd (mem_univ y) (mem_univ x)
  rwa [← dist_eq_norm] at h

private lemma abs_integral_Ioi_two_le {h : ℝ → ℝ} {K L : ℝ} {m : ℕ}
    (hm : 0 < m) (hK : 0 ≤ K) (hL : 0 ≤ L) (hc : ContinuousOn h (Ioi 2))
    (hsupp : ∀ r > (2 : ℝ), L < r → h r = 0)
    (hbd : ∀ r > (2 : ℝ), ‖h r‖ ≤ K * r ^ ((m : ℝ) - 1)) :
    ‖∫ r in Set.Ioi (2 : ℝ), h r‖ ≤ (K / m) * L ^ m := by
  by_cases h2L : L ≤ 2
  · rw [setIntegral_eq_zero_of_forall_eq_zero fun r hr ↦ hsupp r hr (h2L.trans_lt hr), norm_zero]
    positivity
  · push Not at h2L
    have heq : (∫ r in Set.Ioi (2 : ℝ), h r) = ∫ r in Ioc (2 : ℝ) L, h r := by
      rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioc]
      congr 1 with r
      by_cases hr2 : 2 < r
      · by_cases hrL : r ≤ L
        · simp [hr2, hrL]
        · push Not at hrL; simp [hr2, not_le.2 hrL, hsupp r hr2 hrL]
      · simp [hr2]
    rw [heq]
    have hpow_int : IntegrableOn (fun r : ℝ ↦ K * r ^ ((m : ℝ) - 1)) (Ioc 2 L) volume :=
      (continuousOn_const.mul (continuousOn_id.rpow_const fun r hr ↦
        Or.inl (by linarith [hr.1]
          : (0 : ℝ) < r).ne')).integrableOn_Icc.mono_set Ioc_subset_Icc_self
    have hh_int : IntegrableOn h (Ioc 2 L) volume :=
      hpow_int.mono' (hc.aestronglyMeasurable measurableSet_Ioi |>.mono_set Ioc_subset_Ioi_self)
        ((ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun r hr ↦ hbd r hr.1))
    calc ‖∫ r in Ioc (2 : ℝ) L, h r‖
        ≤ ∫ r in Ioc (2 : ℝ) L, K * r ^ ((m : ℝ) - 1) :=
          (norm_integral_le_integral_norm _).trans
            (setIntegral_mono_on hh_int.norm hpow_int measurableSet_Ioc fun r hr ↦ hbd r hr.1)
      _ = K * ∫ r in (2 : ℝ)..L, r ^ (m - 1) := by
          rw [← intervalIntegral.integral_of_le h2L.le, intervalIntegral.integral_const_mul]
          congr 1; refine intervalIntegral.integral_congr fun r _ ↦ ?_
          rw [show ((m : ℝ) - 1) = ((m - 1 : ℕ) : ℝ) by rw [Nat.cast_sub hm, Nat.cast_one],
            Real.rpow_natCast]
      _ = K * ((L ^ m - (2 : ℝ) ^ m) / m) := by
          have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
          have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (2 : ℝ)) (b := L)
            (f := fun r : ℝ ↦ r ^ m / m) (f' := fun r : ℝ ↦ r ^ (m - 1))
            (fun r _ ↦ by
              simpa [hm0] using ((hasDerivAt_pow m r).div_const (m : ℝ)))
            ((continuous_pow (m - 1)).intervalIntegrable 2 L)
          rw [hftc, sub_div]
      _ ≤ (K / m) * L ^ m := by
          have hmpos : (0 : ℝ) < m := Nat.cast_pos.2 hm
          have h2pos : 0 ≤ (2 : ℝ) ^ m := by positivity
          rw [div_mul_eq_mul_div, mul_div_assoc']
          exact div_le_div_of_nonneg_right (by nlinarith) hmpos.le

private lemma smithKernel_integrand_vanish {ψ : Euc d → ℝ} {R₀ R₁ : ℝ} (hR₀ : 0 ≤ R₀)
    (hψ_supp : tsupport ψ ⊆ closedBall 0 R₀) (j : Fin d) {x z : Euc d} (hxz : x ≠ z)
    (hb : ‖x‖ ≤ R₁ ∨ ‖z‖ ≤ R₁) {r : ℝ} (hr2 : 2 < r) (hrL : 2 * (R₀ + R₁) / dist x z < r) :
    lineDeriv ℝ ψ ((1 - r) • x + r • z) (EuclideanSpace.single j (1 : ℝ)) = 0 := by
  have hdpos : 0 < dist x z := dist_pos.2 hxz
  suffices hnot : (1 - r) • x + r • z ∉ closedBall (0 : Euc d) R₀ by
    by_contra hne
    exact hnot (hψ_supp (tsupport_lineDeriv_subset ψ _ (subset_tsupport _ hne)))
  rw [mem_closedBall_zero_iff, not_le]
  have hlt : 2 * (R₀ + R₁) < r * dist x z := (div_lt_iff₀ hdpos).1 hrL
  rcases hb with hx | hz
  · have h1 := norm_sub_norm_le (r • (z - x)) (-x)
    rw [sub_neg_eq_add, add_comm, norm_neg, norm_smul, Real.norm_of_nonneg (by linarith),
      ← dist_eq_norm, dist_comm, show x + r • (z - x) = (1 - r) • x + r • z by module] at h1
    have : 0 ≤ R₁ := (norm_nonneg x).trans hx; linarith
  · have h1 := norm_sub_norm_le ((r - 1) • (z - x)) (-z)
    rw [sub_neg_eq_add, add_comm, norm_neg, norm_smul, Real.norm_of_nonneg (by linarith),
      ← dist_eq_norm, dist_comm, show z + (r - 1) • (z - x) = (1 - r) • x + r • z by module] at h1
    have : r / 2 * dist x z ≤ (r - 1) * dist x z :=
      mul_le_mul_of_nonneg_right (by linarith) hdpos.le
    linarith

private lemma exists_smithKernel_bounds (hd : 0 < d) {η ψ : Euc d → ℝ}
    (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η) (hη_bd : ∀ x, ‖η x‖ ≤ 1)
    (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ) (j : Fin d) :
    ∃ C₀ C : ℝ≥0,
      (∀ x z : Euc d, x ≠ z → ‖smithKernel η ψ j x z‖ ≤ C₀ * dist x z ^ (-(d : ℝ))) ∧
      (∀ x z z' : Euc d, 2 * dist z z' < dist x z' →
        ‖smithKernel η ψ j x z - smithKernel η ψ j x z'‖ ≤
          C * (dist z z' ^ (1 : ℝ) * dist x z' ^ (-((d : ℝ) + 1)))) ∧
      (∀ x z z' : Euc d, 2 * dist z z' < dist x z' →
        ‖smithKernel η ψ j z x - smithKernel η ψ j z' x‖ ≤
          C * (dist z z' ^ (1 : ℝ) * dist x z' ^ (-((d : ℝ) + 1)))) := by
  obtain ⟨R₀', hR₀'⟩ := hψc.isBounded.subset_closedBall (0 : Euc d)
  obtain ⟨R₁', hR₁'⟩ := hηc.isBounded.subset_closedBall (0 : Euc d)
  let R₀ : ℝ := max R₀' 1; let R₁ : ℝ := max R₁' 1
  have hR₀_pos : 0 < R₀ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hR₁_pos : 0 < R₁ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hψ_supp : tsupport ψ ⊆ closedBall 0 R₀ :=
    hR₀'.trans (closedBall_subset_closedBall (le_max_left _ _))
  have hη_supp : tsupport η ⊆ closedBall 0 R₁ :=
    hR₁'.trans (closedBall_subset_closedBall (le_max_left _ _))
  let Dψ : Euc d → ℝ := fun w ↦ lineDeriv ℝ ψ w (EuclideanSpace.single j (1 : ℝ))
  have hDψ_cd : ContDiff ℝ ∞ Dψ := contDiff_lineDeriv_dir hψ _
  have hDψ_cs : HasCompactSupport Dψ := hasCompactSupport_lineDeriv hψc _
  obtain ⟨M₁', hM₁'⟩ := hDψ_cs.exists_bound_of_continuousOn hDψ_cd.continuous.continuousOn
  let M₁ : ℝ := max M₁' 0; have hM₁_nn : 0 ≤ M₁ := le_max_right _ _
  have hDψ_bd (w : Euc d) : ‖Dψ w‖ ≤ M₁ := by
    by_cases hw : w ∈ tsupport Dψ
    · exact (hM₁' w hw).trans (le_max_left _ _)
    · rw [image_eq_zero_of_notMem_tsupport hw, norm_zero]; exact hM₁_nn
  obtain ⟨Lη, hLη_nn, hLη⟩ := exists_lipschitz_of_contDiff_compact hη hηc
  obtain ⟨Lψ, hLψ_nn, hLψ⟩ := exists_lipschitz_of_contDiff_compact hDψ_cd hDψ_cs
  let A : ℝ := 2 * (R₀ + R₁); have hA_pos : 0 < A := by positivity
  let I : Euc d → Euc d → ℝ := fun x z ↦
    ∫ r in Set.Ioi (2 : ℝ), r ^ ((d : ℝ) - 2) * (1 - r) * Dψ ((1 - r) • x + r • z)
  have hI_int {x z : Euc d} (hxz : x ≠ z) (hb : ‖x‖ ≤ R₁ ∨ ‖z‖ ≤ R₁) :
      IntegrableOn (fun r : ℝ ↦ r ^ ((d : ℝ) - 2) * (1 - r) * Dψ ((1 - r) • x +
        r • z)) (Ioi 2) volume := by
    set L := A / dist x z
    have hc' : ContinuousOn (fun r : ℝ ↦ r ^ ((d : ℝ) - 2) * (1 - r) *
        Dψ ((1 - r) • x + r • z)) (Icc 2 (max 2 L)) :=
      ((continuousOn_id.rpow_const fun r hr ↦
          Or.inl (by linarith [hr.1] : (0 : ℝ) < r).ne').mul
        (continuousOn_const.sub continuousOn_id)).mul
        (hDψ_cd.continuous.comp (by fun_prop)).continuousOn
    rw [← integrable_indicator_iff measurableSet_Ioi]
    have heq : (Ioi (2 : ℝ)).indicator (fun r ↦ r ^ ((d : ℝ) - 2) * (1 - r) * Dψ ((1 - r) • x +
      r • z)) =
        (Ioc 2 (max 2 L)).indicator (fun r ↦ r ^ ((d : ℝ) - 2) * (1 - r) * Dψ ((1 - r) • x +
          r • z)) := by
      funext r; by_cases hr : r ∈ Ioi (2 : ℝ)
      · by_cases hrm : r ∈ Ioc 2 (max 2 L)
        · simp [hr, hrm]
        · have hrL : L < r := by
            by_contra hle; push Not at hle; exact hrm ⟨hr, hle.trans (le_max_right _ _)⟩
          simp [hr, hrm, show Dψ ((1 - r) • x + r • z) = 0 from
            smithKernel_integrand_vanish hR₀_pos.le hψ_supp j hxz hb hr hrL]
      · have hrm : r ∉ Ioc 2 (max 2 L) := fun h ↦ hr h.1; simp [hr, hrm]
    rw [heq, integrable_indicator_iff measurableSet_Ioc]
    exact hc'.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hI_bd {x z : Euc d} (hxz : x ≠ z) (hb : ‖x‖ ≤ R₁ ∨ ‖z‖ ≤ R₁) :
      ‖I x z‖ ≤ (M₁ * A ^ d / d) * dist x z ^ (-(d : ℝ)) := by
    have hdpos : 0 < dist x z := dist_pos.2 hxz
    have hc : ContinuousOn (fun r : ℝ ↦ r ^ ((d : ℝ) - 2) * (1 - r) * Dψ ((1 - r) • x +
      r • z)) (Ioi 2) :=
      ((continuousOn_id.rpow_const fun r hr ↦
          Or.inl (by linarith [mem_Ioi.1 hr] : (0 : ℝ) < r).ne').mul
        (continuousOn_const.sub continuousOn_id)).mul
        (hDψ_cd.continuous.comp (by fun_prop)).continuousOn
    refine (abs_integral_Ioi_two_le hd hM₁_nn (div_nonneg hA_pos.le hdpos.le) hc
      (fun r hr2 hrL ↦ by rw [show Dψ ((1 - r) • x + r • z) = 0 from
        smithKernel_integrand_vanish hR₀_pos.le hψ_supp j hxz hb hr2 hrL, mul_zero])
      (fun r hr2 ↦ by
        have hr0 : 0 < r := by linarith
        rw [norm_mul, norm_mul, Real.norm_of_nonneg (Real.rpow_nonneg hr0.le _),
          Real.norm_eq_abs, abs_of_neg (by linarith : 1 - r < 0)]
        have hpow : r ^ ((d : ℝ) - 2) * r = r ^ ((d : ℝ) - 1) := by
          nth_rw 2 [← Real.rpow_one r]; rw [← Real.rpow_add hr0]; congr 1; ring
        calc r ^ ((d : ℝ) - 2) * -(1 - r) * ‖Dψ ((1 - r) • x + r • z)‖
            ≤ r ^ ((d : ℝ) - 2) * r * M₁ := by
              gcongr
              · linarith
              · exact hDψ_bd _
          _ = M₁ * r ^ ((d : ℝ) - 1) := by rw [hpow, mul_comm])).trans_eq ?_
    rw [div_pow, Real.rpow_neg hdpos.le, Real.rpow_natCast]; ring
  have hnorm_clm (a : ℝ) : ‖a • ContinuousLinearMap.id ℝ ℝ‖ = ‖a‖ := by
    rw [norm_smul, ContinuousLinearMap.norm_id, mul_one]
  let C₀r : ℝ := M₁ * A ^ d / d
  let C1r : ℝ := Lη * C₀r * (2 : ℝ) ^ d * (4 * R₁) + Lψ * (2 * A) ^ (d + 1) / (d + 1 : ℕ)
  -- Unified smoothness bound for `b = false` (`k x z - k x z'`) and `b = true` (`k z x - k z' x`).
  have hsmooth (swap : Bool) (x z z' : Euc d) (hdist : 2 * dist z z' < dist x z') :
      ‖(if swap then smithKernelScalar η ψ j z x - smithKernelScalar η ψ j z' x
        else smithKernelScalar η ψ j x z - smithKernelScalar η ψ j x z')‖ ≤
        C1r * (dist z z' * dist x z' ^ (-((d : ℝ) + 1))) := by
    have hxz'_pos : 0 < dist x z' := lt_of_le_of_lt (by positivity) hdist
    have hxz_ge : dist x z' / 2 < dist x z := by
      have := dist_triangle x z z'; linarith
    have hxz'_ne : x ≠ z' := dist_pos.1 hxz'_pos
    have hxz_ne : x ≠ z := dist_pos.1 (by linarith)
    let J : Euc d → ℝ := fun w ↦ if swap then I w x else I x w
    have hEq : (if swap then smithKernelScalar η ψ j z x - smithKernelScalar η ψ j z' x
        else smithKernelScalar η ψ j x z - smithKernelScalar η ψ j x z') =
        η x * (η z - η z') * J z + η x * η z' * (J z - J z') := by
      cases swap <;> simp only [Bool.false_eq_true, ↓reduceIte, smithKernelScalar, J,
        ite_eq_right_iff.mpr (fun h ↦ absurd h hxz_ne),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hxz'_ne),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hxz_ne.symm),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hxz'_ne.symm)] <;> ring
    rw [hEq]
    by_cases hηx : η x = 0
    · simp only [hηx, zero_mul, add_zero, norm_zero]; positivity
    · by_cases hηzz' : η z = 0 ∧ η z' = 0
      · simp only [hηzz'.1, hηzz'.2, sub_self, mul_zero, zero_mul, add_zero, norm_zero]; positivity
      · have hxR : ‖x‖ ≤ R₁ := mem_closedBall_zero_iff.1 (hη_supp (subset_tsupport η hηx))
        have hdxz'_le : dist x z' ≤ 4 * R₁ := by
          rcases not_and_or.1 hηzz' with hnz | hnz'
          · have hzR : ‖z‖ ≤ R₁ := mem_closedBall_zero_iff.1 (hη_supp (subset_tsupport η hnz))
            have h1 : dist x z ≤ 2 * R₁ := (dist_triangle x 0 z).trans (by
              rw [dist_zero_right, dist_zero_left]; linarith)
            have h2 := dist_triangle x z z'; linarith
          · have hz'R : ‖z'‖ ≤ R₁ := mem_closedBall_zero_iff.1 (hη_supp (subset_tsupport η hnz'))
            exact (dist_triangle x 0 z').trans (by rw [dist_zero_right, dist_zero_left]; linarith)
        have hJ_bd : ‖J z‖ ≤ C₀r * dist x z ^ (-(d : ℝ)) := by
          cases swap
          · exact hI_bd hxz_ne (Or.inl hxR)
          · simpa [J, dist_comm] using hI_bd hxz_ne.symm (Or.inr hxR)
        have hT1 : ‖η x * (η z - η z') * J z‖ ≤
            Lη * C₀r * (2 : ℝ) ^ d * (4 * R₁) * (dist z z' * dist x z' ^ (-((d : ℝ) + 1))) := by
          rw [norm_mul, norm_mul]
          have hpow : dist x z ^ (-(d : ℝ)) ≤ (2 : ℝ) ^ d * dist x z' ^ (-(d : ℝ)) := by
            have h1 := Real.rpow_le_rpow_of_nonpos (by positivity) hxz_ge.le
              (neg_nonpos.2 (Nat.cast_nonneg d))
            rw [Real.div_rpow hxz'_pos.le zero_le_two, Real.rpow_neg zero_le_two,
              Real.rpow_natCast, div_inv_eq_mul, mul_comm] at h1; exact h1
          have h1_le : (1 : ℝ) ≤ 4 * R₁ * dist x z' ^ (-1 : ℝ) := by
            rw [Real.rpow_neg_one, ← div_eq_mul_inv, one_le_div hxz'_pos]; exact hdxz'_le
          have hexp : dist x z' ^ (-(d : ℝ)) * dist x z' ^ (-1 : ℝ) =
            dist x z' ^ (-((d : ℝ) + 1)) := by
            rw [← Real.rpow_add hxz'_pos]; congr 1; ring
          calc ‖η x‖ * ‖η z - η z'‖ * ‖J z‖
              ≤ 1 * (Lη * dist z z') * (C₀r * ((2 : ℝ) ^ d * dist x z' ^ (-(d : ℝ)))) := by
                gcongr
                · exact hη_bd x
                · exact hLη z z'
                · exact hJ_bd.trans (mul_le_mul_of_nonneg_left hpow (by positivity))
            _ ≤ (Lη * C₀r * (2 : ℝ) ^ d * dist z z' * dist x z' ^ (-(d : ℝ))) *
                  (4 * R₁ * dist x z' ^ (-1 : ℝ)) := by
                calc 1 * (Lη * dist z z') * (C₀r * ((2 : ℝ) ^ d * dist x z' ^ (-(d : ℝ))))
                    = (Lη * C₀r * (2 : ℝ) ^ d * dist z z' * dist x z' ^ (-(d : ℝ))) * 1 := by ring
                  _ ≤ _ := mul_le_mul_of_nonneg_left h1_le (by positivity)
            _ = _ := by rw [← hexp]; ring
        let arg : ℝ → Euc d → Euc d :=
          fun r w ↦ if swap then (1 - r) • w + r • x else (1 - r) • x + r • w
        have hJ_int (w : Euc d) (hxw : x ≠ w) : IntegrableOn
            (fun r : ℝ ↦ r ^ ((d : ℝ) - 2) * (1 - r) * Dψ (arg r w)) (Ioi 2) volume := by
          cases swap
          · exact hI_int hxw (Or.inl hxR)
          · exact hI_int hxw.symm (Or.inr hxR)
        have hJ_sub : J z - J z' = ∫ r in Ioi (2 : ℝ),
            r ^ ((d : ℝ) - 2) * (1 - r) * (Dψ (arg r z) - Dψ (arg r z')) := by
          have h1 : J z = ∫ r in Ioi (2 : ℝ), r ^ ((d : ℝ) - 2) * (1 - r) * Dψ (arg r z) := by
            cases swap <;> rfl
          have h2 : J z' = ∫ r in Ioi (2 : ℝ), r ^ ((d : ℝ) - 2) * (1 - r) * Dψ (arg r z') := by
            cases swap <;> rfl
          rw [h1, h2, ← integral_sub (hJ_int z hxz_ne) (hJ_int z' hxz'_ne)]
          congr 1 with r; ring
        have hT2 : ‖η x * η z' * (J z - J z')‖ ≤
            (Lψ * (2 * A) ^ (d + 1) / (d + 1 : ℕ)) * (dist z z' * dist x z' ^ (-((d : ℝ) +
              1))) := by
          have hc_arg (w : Euc d) : Continuous (fun r : ℝ ↦ arg r w) := by
            cases swap <;> simp only [arg, Bool.false_eq_true, ↓reduceIte] <;> fun_prop
          have hc_diff : ContinuousOn (fun r : ℝ ↦ r ^ ((d : ℝ) - 2) * (1 - r) *
              (Dψ (arg r z) - Dψ (arg r z'))) (Ioi 2) :=
            ((continuousOn_id.rpow_const fun r hr ↦
                Or.inl (by linarith [mem_Ioi.1 hr] : (0 : ℝ) < r).ne').mul
              (continuousOn_const.sub continuousOn_id)).mul
              ((hDψ_cd.continuous.comp (hc_arg z)).sub
                (hDψ_cd.continuous.comp (hc_arg z'))).continuousOn
          have hvan (w : Euc d) (hxw : x ≠ w) {r : ℝ} (hr2 : 2 < r) (hrL : A / dist x w < r) :
              Dψ (arg r w) = 0 := by
            cases swap
            · exact smithKernel_integrand_vanish hR₀_pos.le hψ_supp j hxw (Or.inl hxR) hr2 hrL
            · exact smithKernel_integrand_vanish hR₀_pos.le hψ_supp j hxw.symm (Or.inr hxR) hr2
                (by rwa [dist_comm])
          have hI_diff := abs_integral_Ioi_two_le (m := d + 1) (L := 2 * A / dist x z')
            (Nat.succ_pos d)
            (mul_nonneg hLψ_nn dist_nonneg) (div_nonneg (by positivity) hxz'_pos.le) hc_diff
            (fun r hr2 hrL ↦ by
              have hrL1 : A / dist x z < r :=
                ((div_le_div_iff₀ (by linarith) hxz'_pos).2 (by nlinarith)).trans_lt hrL
              have hrL2 : A / dist x z' < r :=
                (by gcongr; linarith : A / dist x z' ≤ 2 * A / dist x z').trans_lt hrL
              rw [hvan z hxz_ne hr2 hrL1, hvan z' hxz'_ne hr2 hrL2, sub_self, mul_zero])
            (fun r hr2 ↦ by
              have hr0 : 0 < r := by linarith
              rw [norm_mul, norm_mul, Real.norm_of_nonneg (Real.rpow_nonneg hr0.le _),
                Real.norm_eq_abs, abs_of_neg (by linarith : 1 - r < 0)]
              have hdiff_d : dist (arg r z) (arg r z') ≤ r * dist z z' := by
                cases swap <;> simp only [arg, Bool.false_eq_true, ↓reduceIte, dist_eq_norm]
                · rw [show ((1 - r) • x + r • z) - ((1 - r) • x + r • z') = r • (z - z') by module,
                    norm_smul, Real.norm_of_nonneg hr0.le]
                · rw [show ((1 - r) • z + r • x) - ((1 - r) • z' + r • x) =
                  (1 - r) • (z - z') by module,
                    norm_smul, Real.norm_eq_abs, abs_of_neg (by linarith : 1 - r < 0)]
                  nlinarith [norm_nonneg (z - z')]
              have hpow : r ^ ((d : ℝ) - 2) * r * r = r ^ (((d + 1 : ℕ) : ℝ) - 1) := by
                nth_rw 2 [← Real.rpow_one r]; nth_rw 3 [← Real.rpow_one r]
                rw [← Real.rpow_add hr0, ← Real.rpow_add hr0, Nat.cast_add,
                  Nat.cast_one]; congr 1; ring
              calc r ^ ((d : ℝ) - 2) * -(1 - r) * ‖Dψ (arg r z) - Dψ (arg r z')‖
                  ≤ r ^ ((d : ℝ) - 2) * r * (Lψ * (r * dist z z')) := by
                    refine mul_le_mul (by gcongr; linarith) ((hLψ _ _).trans (by gcongr))
                      (norm_nonneg _) (by positivity)
                _ = (Lψ * dist z z') * r ^ (((d + 1 : ℕ) : ℝ) - 1) := by rw [← hpow]; ring)
          rw [norm_mul, norm_mul, hJ_sub]
          calc ‖η x‖ * ‖η z'‖ * ‖∫ r in Ioi (2 : ℝ), _‖
              ≤ 1 * 1 * (Lψ * dist z z' / (d + 1 : ℕ) * (2 * A / dist x z') ^ (d + 1)) := by
                gcongr
                · exact hη_bd x
                · exact hη_bd z'
            _ = _ := by
                rw [div_pow, Real.rpow_neg hxz'_pos.le, ← Nat.cast_one, ← Nat.cast_add,
                  Real.rpow_natCast]; ring
        exact (norm_add_le _ _).trans ((add_le_add hT1 hT2).trans_eq (by ring))
  refine ⟨C₀r.toNNReal, C1r.toNNReal, ?_, ?_, ?_⟩
  · intro x z hxz
    rw [Real.coe_toNNReal _ (by positivity)]
    dsimp only [smithKernel, smithKernelScalar]
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hxz), hnorm_clm]
    by_cases hηx : η x = 0
    · simp only [hηx, zero_mul, norm_zero]; positivity
    · have hxR : ‖x‖ ≤ R₁ := mem_closedBall_zero_iff.1 (hη_supp (subset_tsupport η hηx))
      rw [norm_mul, norm_mul]
      calc ‖η x‖ * ‖η z‖ * ‖I x z‖ ≤ 1 * 1 * (C₀r * dist x z ^ (-(d : ℝ))) := by
            gcongr
            · exact hη_bd x
            · exact hη_bd z
            · exact hI_bd hxz (Or.inl hxR)
        _ = C₀r * dist x z ^ (-(d : ℝ)) := by ring
  · intro x z z' hdist
    rw [Real.coe_toNNReal _ (by positivity), Real.rpow_one]
    have hsub : smithKernel η ψ j x z - smithKernel η ψ j x z' =
        (smithKernelScalar η ψ j x z -
          smithKernelScalar η ψ j x z') • ContinuousLinearMap.id ℝ ℝ := by
      ext; simp [smithKernel]
    rw [hsub, hnorm_clm]; exact hsmooth false x z z' hdist
  · intro x z z' hdist
    rw [Real.coe_toNNReal _ (by positivity), Real.rpow_one]
    have hsub : smithKernel η ψ j z x - smithKernel η ψ j z' x =
        (smithKernelScalar η ψ j z x -
          smithKernelScalar η ψ j z' x) • ContinuousLinearMap.id ℝ ℝ := by
      ext; simp [smithKernel]
    rw [hsub, hnorm_clm]; exact hsmooth true x z z' hdist

end LocalizedOperatorAndKernel

/-! ### 5. Off-support kernel representation for `T_j` and `adjoint T_j` -/

section OffSupportRepresentation

variable {d : ℕ}

private lemma integral_mul_lineDeriv_eq_neg_smooth {u v : Euc d → ℝ}
    (hu : ContDiff ℝ ∞ u) (huc : HasCompactSupport u)
    (hv : ContDiff ℝ ∞ v) (_hvc : HasCompactSupport v) (w : Euc d) :
    ∫ x : Euc d, u x * lineDeriv ℝ v x w = -∫ x : Euc d, lineDeriv ℝ u x w * v x := by
  have hibp := integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable (μ := volume)
    (B := ContinuousLinearMap.lsmul ℝ ℝ (E := ℝ)) (f := u) (f' := fun x ↦ lineDeriv ℝ u x w)
    (g := v) (g' := fun x ↦ lineDeriv ℝ v x w) (v := w)
    (((contDiff_lineDeriv_dir hu w).continuous.smul hv.continuous).integrable_of_hasCompactSupport
      (hasCompactSupport_lineDeriv huc w).smul_right)
    ((hu.continuous.smul (contDiff_lineDeriv_dir hv w).continuous).integrable_of_hasCompactSupport
      huc.smul_right)
    ((hu.continuous.smul hv.continuous).integrable_of_hasCompactSupport huc.smul_right)
    (fun x _ ↦ by
      have h := (hu.differentiable (by simp) x).hasFDerivAt.hasLineDerivAt w
      rwa [← (hu.differentiable (by simp) x).lineDeriv_eq_fderiv] at h)
    (fun x _ ↦ by
      have h := (hv.differentiable (by simp) x).hasFDerivAt.hasLineDerivAt w
      rwa [← (hv.differentiable (by simp) x).lineDeriv_eq_fderiv] at h)
  simpa only [ContinuousLinearMap.lsmul_apply, smul_eq_mul] using hibp

private lemma exists_pos_dist_le_of_disjoint_isCompact {K₁ K₂ : Set (Euc d)}
    (hK₁ : IsCompact K₁) (hK₂ : IsCompact K₂) (hdj : Disjoint K₁ K₂) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ K₁, ∀ z ∈ K₂, δ ≤ dist x z := by
  obtain ⟨δ, hδ_pos, hδ⟩ := hK₁.exists_cthickening_subset_open (isOpen_compl_iff.2 hK₂.isClosed)
    (Set.disjoint_left.1 hdj)
  refine ⟨δ, hδ_pos, fun x hx z hz ↦ ?_⟩
  by_contra hlt; push Not at hlt
  exact hδ (mem_cthickening_of_dist_le _ x δ _ hx (by rw [dist_comm]; exact hlt.le)) hz

private lemma locallyIntegrableOn_kernelIntegral {K : Euc d → Euc d → ℝ →L[ℝ] ℝ} {C₀ : ℝ≥0}
    (hKm : StronglyMeasurable (Function.uncurry K))
    (hsize : ∀ x z : Euc d, x ≠ z → ‖K x z‖ ≤ C₀ * dist x z ^ (-(d : ℝ)))
    (g : Lp ℝ 2 (volume : Measure (Euc d))) {s : Set (Euc d)} (hs : IsCompact s)
    (hg : ∀ᵐ x, x ∉ s → g x = 0) :
    LocallyIntegrableOn (fun x ↦ ∫ z, K x z (g z)) sᶜ volume := by
  have hg_int : Integrable (s.indicator (g : Euc d → ℝ)) volume := by
    have : IsFiniteMeasure (volume.restrict s) := isFiniteMeasure_restrict.2 hs.measure_lt_top.ne
    exact (integrable_indicator_iff hs.measurableSet).2
      ((Lp.memLp g).restrict s |>.integrable one_le_two)
  intro x hx
  obtain ⟨r, hr_pos, hr⟩ := Metric.isOpen_iff.1 (isOpen_compl_iff.2 hs.isClosed) x hx
  have hcb_sub : closedBall x (r / 2) ⊆ sᶜ :=
    (closedBall_subset_ball (half_lt_self hr_pos)).trans hr
  obtain ⟨δ, hδ_pos, hδ⟩ :=
    exists_pos_dist_le_of_disjoint_isCompact (isCompact_closedBall x (r / 2)) hs
    (Set.subset_compl_iff_disjoint_right.mp hcb_sub)
  refine ⟨closedBall x (r / 2), nhdsWithin_le_nhds (closedBall_mem_nhds x (half_pos hr_pos)), ?_⟩
  have hmeas : AEStronglyMeasurable (fun y ↦ ∫ z,
    K y z (g z)) (volume.restrict (closedBall x (r / 2))) :=
    ((Continuous.comp_aestronglyMeasurable
      (isBoundedBilinearMap_apply (𝕜 := ℝ) (E := ℝ) (F := ℝ)).continuous
      (hKm.aestronglyMeasurable.prodMk (Lp.aestronglyMeasurable g).comp_snd))
      |>.integral_prod_right').mono_measure Measure.restrict_le_self
  have : IsFiniteMeasure (volume.restrict (closedBall x (r / 2))) :=
    isFiniteMeasure_restrict.2 measure_closedBall_lt_top.ne
  refine (integrable_const ((C₀ : ℝ) * δ ^ (-(d : ℝ)) * ∫ z, ‖s.indicator (g : Euc d → ℝ) z‖)).mono'
    hmeas ((ae_restrict_iff' measurableSet_closedBall).2 (Eventually.of_forall fun y hy ↦ ?_))
  have heq : (∫ z, K y z (g z)) = ∫ z, K y z (s.indicator (g : Euc d → ℝ) z) :=
    integral_congr_ae (hg.mono fun z hz ↦ by by_cases hzs : z ∈ s <;> simp [hzs, hz])
  rw [heq, ← integral_const_mul]
  refine (norm_integral_le_integral_norm _).trans (integral_mono_of_nonneg
    (Eventually.of_forall fun _ ↦ norm_nonneg _) (hg_int.norm.const_mul _)
      (Eventually.of_forall fun z ↦ ?_))
  by_cases hzs : z ∈ s
  · have hyz : y ≠ z := dist_pos.1 (hδ_pos.trans_le (hδ y hy z hzs))
    calc ‖K y z (s.indicator (g : Euc d → ℝ) z)‖ ≤ ‖K y z‖ * ‖s.indicator (g : Euc d → ℝ) z‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ ((C₀ : ℝ) * δ ^ (-(d : ℝ))) * ‖s.indicator (g : Euc d → ℝ) z‖ := by
          refine mul_le_mul_of_nonneg_right ((hsize y z hyz).trans ?_) (norm_nonneg _)
          exact mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_nonpos hδ_pos (hδ y hy z hzs)
              (neg_nonpos.mpr (Nat.cast_nonneg d)))
            C₀.coe_nonneg
  · simp [hzs]

private lemma smithLocalizedFun_eq_integral_kernel_smooth {η ψ g : Euc d → ℝ}
    (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η)
    (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ)
    (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g) (j : Fin d)
    {x : Euc d} (hx : x ∉ tsupport g) :
    smithLocalizedFun η ψ j g x = ∫ z : Euc d, smithKernelScalar η ψ j x z * g z := by
  by_cases hηx : η x = 0
  · simp [smithLocalizedFun, smithKernelScalar, hηx]
  obtain ⟨R₀', hR₀'⟩ := hψc.isBounded.subset_closedBall (0 : Euc d)
  let R₀ : ℝ := max R₀' 1; have hR₀_pos : 0 < R₀ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hψ_supp : tsupport ψ ⊆ closedBall 0 R₀ :=
    hR₀'.trans (closedBall_subset_closedBall (le_max_left _ _))
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.isOpen_iff.1 (isOpen_compl_iff.2 (isClosed_tsupport g)) x hx
  let R₁ : ℝ := ‖x‖ + 1; have hR₁_pos : 0 < R₁ := by positivity
  let t₀ : ℝ := min (1 / 4 : ℝ) (δ / (R₀ + R₁ + 1))
  have ht₀_pos : 0 < t₀ := lt_min (by norm_num) (div_pos hδ_pos (by positivity))
  have ht₀_lt : t₀ < 1 / 2 := (min_le_left _ _).trans_lt (by norm_num)
  let eⱼ : Euc d := EuclideanSpace.single j (1 : ℝ)
  let h : Euc d → ℝ := fun y ↦ η y * g y
  have hh_cd : ContDiff ℝ ∞ h := hη.mul hg
  have hh_cs : HasCompactSupport h := hηc.mul_right
  have hh_zero (w : Euc d) (hw : dist w x < δ) : lineDeriv ℝ h w eⱼ = 0 := by
    have h0 : h =ᶠ[𝓝 w] fun _ ↦ (0 : ℝ) :=
      Filter.eventually_of_mem (isOpen_ball.mem_nhds hw) fun u hu ↦ by
      dsimp only [h]; rw [image_eq_zero_of_notMem_tsupport (hδ hu), mul_zero]
    rw [h0.lineDeriv_eq, (differentiableAt_const (0 : ℝ)).lineDeriv_eq_fderiv]; simp
  rw [smithLocalizedFun, lineDeriv_smithAvgOp hψ hψc hh_cd]
  have htrunc :
      (∫ t in (0 : ℝ)..(1 / 2 : ℝ), (1 - t) * ∫ y : Euc d, ψ y * lineDeriv ℝ h ((1 - t) • x +
        t • y) eⱼ) =
        ∫ t in t₀..(1 / 2 : ℝ), (1 - t) * ∫ y : Euc d, ψ y * lineDeriv ℝ h ((1 - t) • x +
          t • y) eⱼ := by
    have hcont_t : Continuous (fun t : ℝ ↦ (1 - t) * ∫ y : Euc d, ψ y * lineDeriv ℝ h
        ((1 - t) • x + t • y) eⱼ) :=
      (continuous_const.sub continuous_id).mul
        (continuous_smithAvgOp_slice hψ.continuous hψc
          (contDiff_lineDeriv_dir hh_cd eⱼ).continuous x)
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hcont_t.intervalIntegrable 0 t₀) (hcont_t.intervalIntegrable t₀ (1 / 2))]
    suffices h0 : ∫ t in (0 : ℝ)..t₀, (1 - t) * ∫ y : Euc d, ψ y * lineDeriv ℝ h
        ((1 - t) • x + t • y) eⱼ = 0 by rw [h0, zero_add]
    rw [intervalIntegral.integral_of_le ht₀_pos.le]
    refine setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦ ?_
    suffices hy0 : ∀ y : Euc d, ψ y * lineDeriv ℝ h ((1 - t) • x + t • y) eⱼ = 0 by simp [hy0]
    intro y
    by_cases hy : y ∈ tsupport ψ
    · have hyR : ‖y‖ ≤ R₀ := mem_closedBall_zero_iff.1 (hψ_supp hy)
      have hd_lt : dist ((1 - t) • x + t • y) x < δ := by
        rw [dist_eq_norm, show ((1 - t) • x + t • y) - x = t • (y - x) by module,
          norm_smul, Real.norm_of_nonneg ht.1.le]
        have hnyx : ‖y - x‖ ≤ R₀ + R₁ := (norm_sub_le y x).trans (by dsimp only [R₁]; linarith)
        calc t * ‖y - x‖ ≤ (δ / (R₀ + R₁ + 1)) * (R₀ + R₁) :=
              mul_le_mul (ht.2.trans (min_le_right _ _)) hnyx (norm_nonneg _) (by positivity)
          _ < δ := by rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]; nlinarith
      rw [hh_zero _ hd_lt, mul_zero]
    · rw [image_eq_zero_of_notMem_tsupport hy, zero_mul]
  rw [htrunc]
  have hslice (t : ℝ) (ht : t ∈ Icc t₀ (1 / 2)) :
      (1 - t) * ∫ y : Euc d, ψ y * lineDeriv ℝ h ((1 - t) • x + t • y) eⱼ =
        ∫ z : Euc d, (-(1 - t) * t ^ (-((d : ℝ) + 1))) *
          lineDeriv ℝ ψ ((1 - t⁻¹) • x + t⁻¹ • z) eⱼ * h z := by
    have ht_pos : 0 < t := ht₀_pos.trans_le ht.1
    let h_aff : Euc d → ℝ := fun y ↦ h ((1 - t) • x + t • y)
    have hh_aff_cd : ContDiff ℝ ∞ h_aff :=
      hh_cd.comp (contDiff_const.add ((contDiff_const (c := t)).smul contDiff_id))
    have hh_aff_cs : HasCompactSupport h_aff :=
      HasCompactSupport.of_support_subset_isCompact
        (hh_cs.image (by fun_prop : Continuous fun z : Euc d ↦ t⁻¹ • (z - (1 - t) • x)))
        fun y hy ↦ ⟨(1 - t) • x + t • y, subset_tsupport h hy, by simp [ht_pos.ne']⟩
    have hchain (y : Euc d) : lineDeriv ℝ h_aff y eⱼ =
        t * lineDeriv ℝ h ((1 - t) • x + t • y) eⱼ := by
      have hφ : HasFDerivAt (fun y' : Euc d ↦ (1 - t) • x + t • y')
          (t • ContinuousLinearMap.id ℝ (Euc d)) y := by
        simpa using ((hasFDerivAt_id (𝕜 := ℝ) y).const_smul t).const_add ((1 - t) • x)
      have hc : HasFDerivAt h_aff ((fderiv ℝ h ((1 - t) • x + t • y)).comp
          (t • ContinuousLinearMap.id ℝ (Euc d))) y :=
        (hh_cd.differentiable (by simp) _).hasFDerivAt.comp y hφ
      rw [hc.differentiableAt.lineDeriv_eq_fderiv, hc.fderiv,
        (hh_cd.differentiable (by simp) _).lineDeriv_eq_fderiv]; simp [smul_eq_mul]
    have hibp : ∫ y : Euc d, ψ y * lineDeriv ℝ h ((1 - t) • x + t • y) eⱼ =
        -t⁻¹ * ∫ y : Euc d, lineDeriv ℝ ψ y eⱼ * h ((1 - t) • x + t • y) := by
      have heq : (fun y : Euc d ↦ ψ y * lineDeriv ℝ h ((1 - t) • x + t • y) eⱼ) =
          fun y ↦ t⁻¹ * (ψ y * lineDeriv ℝ h_aff y eⱼ) := funext fun y ↦ by
        rw [hchain y]; field_simp [ht_pos.ne']
      rw [heq, integral_const_mul,
        integral_mul_lineDeriv_eq_neg_smooth hψ hψc hh_aff_cd hh_aff_cs eⱼ]; ring
    rw [hibp]
    have hcov : ∫ y : Euc d, lineDeriv ℝ ψ y eⱼ * h ((1 - t) • x + t • y) =
        (t ^ d)⁻¹ * ∫ z : Euc d, lineDeriv ℝ ψ ((1 - t⁻¹) • x + t⁻¹ • z) eⱼ * h z := by
      have hshift := integral_add_right_eq_self (μ := (volume : Measure (Euc d)))
        (fun z : Euc d ↦ lineDeriv ℝ ψ ((1 - t⁻¹) • x + t⁻¹ • z) eⱼ * h z) ((1 - t) • x)
      have hdil := Measure.integral_comp_smul_of_nonneg (volume : Measure (Euc d))
        (fun z : Euc d ↦ lineDeriv ℝ ψ ((1 - t⁻¹) • x + t⁻¹ • (z + (1 - t) • x)) eⱼ *
          h (z + (1 - t) • x)) t (hR := ht_pos.le)
      simp only [finrank_euclideanSpace_fin, smul_eq_mul] at hdil
      rw [← hshift, ← hdil]; congr 1 with y
      have harg1 : (1 - t⁻¹) • x + t⁻¹ • (t • y + (1 - t) • x) = y := by
        have hcoef : t⁻¹ * (1 - t) = t⁻¹ - 1 := by field_simp [ht_pos.ne']
        rw [smul_add, smul_smul, inv_mul_cancel₀ ht_pos.ne', one_smul, smul_smul, hcoef]; module
      rw [harg1, add_comm (t • y)]
    rw [hcov, ← mul_assoc, ← mul_assoc, ← integral_const_mul]; congr 1 with z
    have hpow : (1 - t) * -t⁻¹ * (t ^ d)⁻¹ = -(1 - t) * t ^ (-((d : ℝ) + 1)) := by
      rw [Real.rpow_neg ht_pos.le, Real.rpow_add ht_pos, Real.rpow_natCast, Real.rpow_one,
        mul_inv]; ring
    rw [← mul_assoc, ← mul_assoc, hpow]; dsimp only [h]; ring
  rw [intervalIntegral.integral_congr fun t ht ↦ hslice t (by rwa [Set.uIcc_of_le ht₀_lt.le] at ht)]
  have hDψ_c := (contDiff_lineDeriv_dir hψ eⱼ).continuous
  let K : Set (Euc d) := tsupport g
  have hK : IsCompact K := hgc
  have hswap : (∫ t in t₀..(1 / 2 : ℝ), ∫ z : Euc d, (-(1 - t) * t ^ (-((d : ℝ) + 1))) *
        lineDeriv ℝ ψ ((1 - t⁻¹) • x + t⁻¹ • z) eⱼ * h z) =
      ∫ z in K, (∫ t in t₀..(1 / 2 : ℝ), (-(1 - t) * t ^ (-((d : ℝ) + 1))) *
        lineDeriv ℝ ψ ((1 - t⁻¹) • x + t⁻¹ • z) eⱼ) * h z := by
    rw [intervalIntegral.integral_of_le ht₀_lt.le]
    have hinner_K (t : ℝ) : (∫ z : Euc d, (-(1 - t) * t ^ (-((d : ℝ) + 1))) *
          lineDeriv ℝ ψ ((1 - t⁻¹) • x + t⁻¹ • z) eⱼ * h z) =
        ∫ z in K, (-(1 - t) * t ^ (-((d : ℝ) + 1))) *
          lineDeriv ℝ ψ ((1 - t⁻¹) • x + t⁻¹ • z) eⱼ * h z :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz ↦ by
        dsimp only [h]; rw [image_eq_zero_of_notMem_tsupport hz, mul_zero, mul_zero]).symm
    simp_rw [hinner_K]
    have hint_tz : Integrable (fun p : ℝ × Euc d ↦ (-(1 - p.1) * p.1 ^ (-((d : ℝ) + 1))) *
        lineDeriv ℝ ψ ((1 - p.1⁻¹) • x + p.1⁻¹ • p.2) eⱼ * h p.2)
        ((volume.restrict (Ioc t₀ (1 / 2))).prod (volume.restrict K)) := by
      rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
      have hp1_ne : ∀ p : ℝ × Euc d, p ∈ Icc t₀ (1 / 2) ×ˢ K → p.1 ≠ 0 :=
        fun p hp ↦ (ht₀_pos.trans_le hp.1.1).ne'
      have hc1 : ContinuousOn (fun p : ℝ × Euc d ↦ -(1 - p.1) * p.1 ^ (-((d : ℝ) + 1)))
          (Icc t₀ (1 / 2) ×ˢ K) := (continuousOn_const.sub continuousOn_fst).neg.mul
        (continuousOn_fst.rpow_const fun p hp ↦ Or.inl (hp1_ne p hp))
      have hc2 : ContinuousOn (fun p : ℝ × Euc d ↦ (1 - p.1⁻¹) • x + p.1⁻¹ • p.2)
          (Icc t₀ (1 / 2) ×ˢ K) :=
        ((continuousOn_const.sub (continuousOn_fst.inv₀ hp1_ne)).smul continuousOn_const).add
          ((continuousOn_fst.inv₀ hp1_ne).smul continuousOn_snd)
      exact (((hc1.mul (hDψ_c.comp_continuousOn hc2)).mul
        (hh_cd.continuous.comp continuous_snd).continuousOn).integrableOn_compact
          (isCompact_Icc.prod hK)).mono_set (Set.prod_mono Ioc_subset_Icc_self Subset.rfl)
    rw [integral_integral_swap hint_tz]; congr 1 with z
    rw [intervalIntegral.integral_of_le ht₀_lt.le, integral_mul_const]
  rw [hswap, ← integral_const_mul]
  conv_rhs =>
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := K)
      (fun z hz ↦ by rw [image_eq_zero_of_notMem_tsupport hz, mul_zero])]
  refine setIntegral_congr_fun hK.measurableSet fun z hz ↦ ?_
  have hxz : x ≠ z := fun heq ↦ hx (heq ▸ hz)
  have hdxz : δ ≤ dist x z := by
    by_contra hlt; push Not at hlt; exact hδ (by rwa [mem_ball, dist_comm]) hz
  dsimp only [smithKernelScalar, h]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hxz]
  have hsub_r : (∫ t in t₀..(1 / 2 : ℝ), (-(1 - t) * t ^ (-((d : ℝ) + 1))) *
        lineDeriv ℝ ψ ((1 - t⁻¹) • x + t⁻¹ • z) eⱼ) =
      ∫ r in (2 : ℝ)..t₀⁻¹, r ^ ((d : ℝ) - 2) * (1 - r) * lineDeriv ℝ ψ ((1 - r) • x +
        r • z) eⱼ := by
    let φr : ℝ → ℝ := fun r ↦ r ^ ((d : ℝ) - 2) * (1 - r) * lineDeriv ℝ ψ ((1 - r) • x + r • z) eⱼ
    have hcomp := intervalIntegral.integral_comp_mul_deriv' (a := t₀) (b := 1 / 2)
      (f := Inv.inv) (f' := fun t ↦ -(t ^ 2)⁻¹) (g := φr)
      (fun t ht ↦ hasDerivAt_inv (by
        rw [Set.uIcc_of_le ht₀_lt.le] at ht; exact (ht₀_pos.trans_le ht.1).ne'))
      (by rw [Set.uIcc_of_le ht₀_lt.le]
          exact ((continuousOn_id.pow 2).inv₀ fun t (ht : t ∈ Icc t₀ (1 / 2)) ↦
            pow_ne_zero 2 (ht₀_pos.trans_le ht.1).ne').neg)
      (by
        have hsub : Inv.inv '' uIcc t₀ (1 / 2 : ℝ) ⊆ Ioi (0 : ℝ) := by
          rintro r ⟨t, ht, rfl⟩; rw [Set.uIcc_of_le ht₀_lt.le] at ht
          exact inv_pos.2 (ht₀_pos.trans_le ht.1)
        exact (((continuousOn_id.rpow_const fun r hr ↦ Or.inl (mem_Ioi.1 hr).ne').mul
          (continuousOn_const.sub continuousOn_id)).mul
          (hDψ_c.comp (by fun_prop)).continuousOn).mono hsub)
    rw [one_div, inv_inv] at hcomp
    have hneg : ∫ t in t₀..(1 / 2 : ℝ), (-(1 - t) * t ^ (-((d : ℝ) + 1))) *
        lineDeriv ℝ ψ ((1 - t⁻¹) • x + t⁻¹ • z) eⱼ =
        -(∫ t in t₀..(1 / 2 : ℝ), (φr ∘ Inv.inv) t * -(t ^ 2)⁻¹) := by
      rw [← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [Set.uIcc_of_le ht₀_lt.le] at ht; have ht_pos : 0 < t := ht₀_pos.trans_le ht.1
      simp only [Function.comp_apply, φr]
      have hpow : (t⁻¹) ^ ((d : ℝ) - 2) * (1 - t⁻¹) * (t ^ 2)⁻¹ =
        -(1 - t) * t ^ (-((d : ℝ) + 1)) := by
        rw [Real.inv_rpow ht_pos.le, Real.rpow_neg ht_pos.le, Real.rpow_sub ht_pos,
          Real.rpow_add ht_pos, Real.rpow_natCast, Real.rpow_two, Real.rpow_one]
        field_simp [ht_pos.ne']; ring
      rw [← hpow]; ring
    rw [hneg, one_div, hcomp, intervalIntegral.integral_symm, neg_neg]
  have h2_le : (2 : ℝ) ≤ t₀⁻¹ := by
    rw [le_inv_comm₀ zero_lt_two ht₀_pos, ← one_div]; exact ht₀_lt.le
  have hext : (∫ r in (2 : ℝ)..t₀⁻¹, r ^ ((d : ℝ) - 2) * (1 - r) * lineDeriv ℝ ψ ((1 - r) • x +
    r • z) eⱼ) =
      ∫ r in Ioi (2 : ℝ), r ^ ((d : ℝ) - 2) * (1 - r) * lineDeriv ℝ ψ ((1 - r) • x + r • z) eⱼ := by
    rw [intervalIntegral.integral_of_le h2_le, ← integral_indicator measurableSet_Ioc,
      ← integral_indicator measurableSet_Ioi]
    congr 1 with r; by_cases hr2 : 2 < r
    · by_cases hrt : r ≤ t₀⁻¹
      · simp [hr2, hrt]
      · push Not at hrt
        have hr_gt : (R₀ + R₁ + 1) / dist x z < r := by
          have h1 : (R₀ + R₁ + 1) / δ ≤ t₀⁻¹ := by
            rw [← one_div, div_le_div_iff₀ hδ_pos ht₀_pos, one_mul, mul_comm]
            exact (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
          exact ((div_le_div_of_nonneg_left (by positivity) hδ_pos hdxz).trans h1).trans_lt hrt
        have hzero : lineDeriv ℝ ψ ((1 - r) • x + r • z) eⱼ = 0 := by
          by_contra hne
          have hmem := hψ_supp (tsupport_lineDeriv_subset ψ eⱼ (subset_tsupport _ hne))
          rw [mem_closedBall_zero_iff] at hmem
          have h1 := norm_sub_norm_le (r • (z - x)) (-x)
          rw [sub_neg_eq_add, add_comm, norm_neg, norm_smul, Real.norm_of_nonneg (by linarith),
            ← dist_eq_norm, dist_comm, show x + r • (z - x) = (1 - r) • x + r • z by module] at h1
          have hlt : R₀ + R₁ + 1 < r * dist x z := (div_lt_iff₀ (dist_pos.2 hxz)).1 hr_gt
          dsimp only [R₁] at hlt; linarith
        simp [hr2, not_le.2 hrt, hzero]
    · simp [hr2]
  rw [hsub_r, hext]; ring

private lemma smithLocalizedOp_ae_eq_integral_kernel (hd : 0 < d) {η ψ : Euc d → ℝ}
    (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η) (hη_bd : ∀ x, ‖η x‖ ≤ 1)
    (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ) (j : Fin d)
    (g : Lp ℝ 2 (volume : Measure (Euc d))) (s : Set (Euc d)) (hs : IsCompact s)
    (hg : ∀ᵐ x, x ∉ s → g x = 0) :
    ∀ᵐ x, x ∉ s → smithLocalizedOp hη hηc hψ hψc j g x = ∫ z, smithKernel η ψ j x z (g z) := by
  obtain ⟨C₀, _, hsize, _, _⟩ := exists_smithKernel_bounds hd hη hηc hη_bd hψ hψc j
  have hkm := stronglyMeasurable_smithKernel hη.continuous hψ j
  have hlocK := locallyIntegrableOn_kernelIntegral hkm hsize g hs hg
  have hloc : LocallyIntegrableOn
      (fun x ↦ smithLocalizedOp hη hηc hψ hψc j g x - ∫ z, smithKernel η ψ j x z (g z)) sᶜ volume :=
    ((Lp.memLp _).locallyIntegrable one_le_two).locallyIntegrableOn _ |>.sub hlocK
  refine ((isOpen_compl_iff.2 hs.isClosed).ae_eq_zero_of_integral_contDiff_smul_eq_zero hloc
    fun φ hφ hφc hφs ↦ ?_).mono fun x hx hxs ↦ sub_eq_zero.1 (hx hxs)
  obtain ⟨ε₀, hε₀_pos, hε₀⟩ := exists_pos_dist_le_of_disjoint_isCompact hφc hs
    (Set.subset_compl_iff_disjoint_right.mp hφs)
  let ρ : ℕ → ContDiffBump (0 : Euc d) := ContDiffBump.shrinking (half_pos hε₀_pos)
  let g₀ : Euc d → ℝ := s.indicator (g : Euc d → ℝ)
  have hg₀_ae : g₀ =ᵐ[volume] (g : Euc d → ℝ) := hg.mono fun z hz ↦ by
    by_cases hzs : z ∈ s <;> simp [g₀, hzs, hz]
  have hg₀_mem2 : MemLp g₀ 2 volume := (Lp.memLp g).ae_eq hg₀_ae.symm
  have hg₀_int : Integrable g₀ volume := by
    have : IsFiniteMeasure (volume.restrict s) := isFiniteMeasure_restrict.2 hs.measure_lt_top.ne
    exact (integrable_indicator_iff hs.measurableSet).2
      ((Lp.memLp g).restrict s |>.integrable one_le_two)
  have hg₀_toLp : hg₀_mem2.toLp g₀ = g := Lp.ext (hg₀_mem2.coeFn_toLp.trans hg₀_ae)
  let K_nbhd : Set (Euc d) := closedBall (0 : Euc d) (ε₀ / 2) + s
  have hK_nbhd : IsCompact K_nbhd := (isCompact_closedBall _ _).add hs
  let gn : ℕ → Euc d → ℝ := fun n ↦ (ρ n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g₀
  have hgn_cd (n : ℕ) : ContDiff ℝ ∞ (gn n) :=
    ((ρ n).hasCompactSupport_normed).contDiff_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ)
      (ρ n).contDiff_normed hg₀_int.locallyIntegrable
  have hgn_supp (n : ℕ) : tsupport (gn n) ⊆ K_nbhd := by
    refine (ContDiffBump.tsupport_normed_convolution_subset (μ := volume) (g := g₀) (ρ n)).trans
      (Set.add_subset_add (closedBall_subset_closedBall ?_)
        (closure_minimal (fun z hz ↦ by
          by_contra h; exact hz (Set.indicator_of_notMem h _)) hs.isClosed))
    dsimp only [ρ]; rw [ContDiffBump.rOut_shrinking]
    exact div_le_self (half_pos hε₀_pos).le (by linarith)
  have hgn_cs (n : ℕ) : HasCompactSupport (gn n) :=
    HasCompactSupport.of_support_subset_isCompact hK_nbhd ((subset_tsupport _).trans (hgn_supp n))
  have hgn_dist {x z : Euc d} (hx : x ∈ tsupport φ) (hz : z ∈ K_nbhd) : ε₀ / 2 ≤ dist x z := by
    rcases Set.mem_add.1 hz with ⟨u, hu, w, hw, rfl⟩
    have hu' : ‖u‖ ≤ ε₀ / 2 := mem_closedBall_zero_iff.1 hu
    have htri := dist_triangle x (u + w) w
    rw [dist_eq_norm (u + w) w, add_sub_cancel_right] at htri; linarith [hε₀ x hx w hw]
  have hgn_lp_tendsto : Tendsto (fun n ↦
      ((hgn_cd n).continuous.memLp_of_hasCompactSupport (hgn_cs n)).toLp (gn n)) atTop (𝓝 g) := by
    have h1 := TauCeti.tendsto_normedBumpLp (F := ℝ) (mu := (volume : Measure (Euc d)))
      (p := 2) (by simp) (ContDiffBump.tendsto_rOut_shrinking (c := (0 : Euc d))
        (half_pos hε₀_pos)) g
    refine h1.congr fun n ↦ Lp.ext ?_
    have h2 := TauCeti.normedBumpLp_ae_eq_convolution (F := ℝ) (mu := (volume : Measure (Euc d)))
      (p := 2) (by simp) (ρ n) hg₀_mem2
    rw [hg₀_toLp] at h2; exact h2.trans (MemLp.coeFn_toLp _).symm
  let B : ℝ := (C₀ : ℝ) * (ε₀ / 2) ^ (-(d : ℝ))
  have hsc_m : StronglyMeasurable (Function.uncurry (smithKernelScalar η ψ j)) := by
    have heq : Function.uncurry (smithKernelScalar η ψ j) =
        fun p : Euc d × Euc d ↦ Function.uncurry (smithKernel η ψ j) p (1 : ℝ) :=
      funext fun p ↦ by simp [smithKernel, Function.uncurry]
    rw [heq]; exact (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).continuous.comp_stronglyMeasurable hkm
  have hk_bd {x z : Euc d} (hx : x ∈ tsupport φ) (hz : z ∈ K_nbhd) :
      ‖smithKernelScalar η ψ j x z‖ ≤ B := by
    have hd := hgn_dist hx hz; have hxz : x ≠ z := dist_pos.1 ((half_pos hε₀_pos).trans_le hd)
    have h1 := hsize x z hxz
    have hclm : ‖smithKernel η ψ j x z‖ = ‖smithKernelScalar η ψ j x z‖ := by
      dsimp only [smithKernel]; rw [norm_smul, ContinuousLinearMap.norm_id, mul_one]
    rw [hclm] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos (half_pos hε₀_pos) hd (neg_nonpos.mpr (Nat.cast_nonneg d)))
      C₀.coe_nonneg)
  let a : Euc d → ℝ :=
    K_nbhd.indicator (fun z ↦ ∫ x in tsupport φ, φ x * smithKernelScalar η ψ j x z)
  have ha_mem2 : MemLp a 2 volume := by
    have hsm : StronglyMeasurable (fun z ↦ ∫ x in tsupport φ, φ x * smithKernelScalar η ψ j x z) :=
      ((hφ.continuous.comp continuous_snd).stronglyMeasurable.mul
        (hsc_m.comp_measurable measurable_swap)).integral_prod_right'
    have : IsFiniteMeasure (volume.restrict K_nbhd) :=
      isFiniteMeasure_restrict.2 hK_nbhd.measure_lt_top.ne
    refine (memLp_indicator_iff_restrict hK_nbhd.measurableSet.nullMeasurableSet).2 ?_
    refine MemLp.of_bound hsm.aestronglyMeasurable (B * ∫ x in tsupport φ, ‖φ x‖) ?_
    refine (ae_restrict_iff' hK_nbhd.measurableSet).2 (Eventually.of_forall fun z hz ↦ ?_)
    refine (norm_integral_le_integral_norm _).trans ?_
    rw [← integral_const_mul]
    have hφB := (hφ.continuous.norm.continuousOn.integrableOn_compact (μ := volume) hφc).const_mul B
    refine setIntegral_mono_on ?_ hφB hφc.measurableSet fun x hx ↦ by
      rw [norm_mul, mul_comm B]; exact mul_le_mul_of_nonneg_left (hk_bd hx hz) (norm_nonneg _)
    exact hφB.mono' ((hφ.continuous.aestronglyMeasurable.mul (hsc_m.comp_measurable
        (measurable_id.prodMk measurable_const)).aestronglyMeasurable).norm)
      ((ae_restrict_iff' hφc.measurableSet).2 (Eventually.of_forall fun x hx ↦ by
        rw [norm_norm, norm_mul, mul_comm B]
        exact mul_le_mul_of_nonneg_left (hk_bd hx hz) (norm_nonneg _)))
  let aLp : Lp ℝ 2 (volume : Measure (Euc d)) := ha_mem2.toLp a
  let φLp : Lp ℝ 2 (volume : Measure (Euc d)) :=
    (hφ.continuous.memLp_of_hasCompactSupport hφc).toLp φ
  have hfubini (h : Lp ℝ 2 (volume : Measure (Euc d))) (hh : ∀ᵐ z, z ∉ K_nbhd → h z = 0) :
      ∫ x, φ x * ∫ z, smithKernel η ψ j x z (h z) = ⟪aLp, h⟫_ℝ := by
    obtain ⟨Mφ, hMφ⟩ := hφc.exists_bound_of_continuousOn hφ.continuous.continuousOn
    have hint_prod : Integrable
        (fun p : Euc d × Euc d ↦ φ p.1 * (smithKernelScalar η ψ j p.1 p.2 * h p.2))
        ((volume.restrict (tsupport φ)).prod (volume.restrict K_nbhd)) := by
      have : IsFiniteMeasure (volume.restrict (tsupport φ)) :=
        isFiniteMeasure_restrict.2 hφc.measure_lt_top.ne
      have : IsFiniteMeasure (volume.restrict K_nbhd) :=
        isFiniteMeasure_restrict.2 hK_nbhd.measure_lt_top.ne
      have hh_int : Integrable (fun z ↦ ‖h z‖) (volume.restrict K_nbhd) :=
        ((Lp.memLp h).restrict K_nbhd |>.integrable one_le_two).norm
      have hdom : Integrable (fun p : Euc d × Euc d ↦ (max Mφ 0 * B) * ‖h p.2‖)
          ((volume.restrict (tsupport φ)).prod (volume.restrict K_nbhd)) :=
        (integrable_const (max Mφ 0 * B)).mul_prod hh_int
      refine hdom.mono' ((hφ.continuous.aestronglyMeasurable.comp_fst).mul
          (hsc_m.aestronglyMeasurable.mul
            ((Lp.aestronglyMeasurable h).mono_measure Measure.restrict_le_self).comp_snd)) ?_
      rw [Measure.prod_restrict]
      refine (ae_restrict_iff' (hφc.measurableSet.prod hK_nbhd.measurableSet)).2
        (Eventually.of_forall fun p hp ↦ ?_)
      rw [norm_mul, norm_mul, mul_assoc]
      exact mul_le_mul ((hMφ p.1 hp.1).trans (le_max_left _ _))
        (mul_le_mul_of_nonneg_right (hk_bd hp.1 hp.2) (norm_nonneg _)) (by positivity)
        (le_max_right _ _)
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := tsupport φ)
      (fun x hx ↦ by simp [image_eq_zero_of_notMem_tsupport hx])]
    have hinner : ∫ x in tsupport φ, φ x * ∫ z, smithKernel η ψ j x z (h z) =
        ∫ x in tsupport φ, ∫ z in K_nbhd, φ x * (smithKernelScalar η ψ j x z * h z) := by
      refine setIntegral_congr_fun hφc.measurableSet fun x _ ↦ ?_
      rw [← integral_const_mul, ← integral_indicator hK_nbhd.measurableSet]
      refine integral_congr_ae (hh.mono fun z hz ↦ ?_)
      by_cases hzm : z ∈ K_nbhd <;> simp [hzm, hz, smithKernel]
    rw [hinner, integral_integral_swap hint_prod, L2.inner_def,
      ← integral_indicator hK_nbhd.measurableSet]
    refine integral_congr_ae (ha_mem2.coeFn_toLp.mono fun z hz ↦ ?_)
    dsimp only [aLp]; simp only [RCLike.inner_apply, conj_trivial]; rw [hz]
    by_cases hzm : z ∈ K_nbhd
    · simp only [Set.indicator_of_mem hzm, a]
      rw [← integral_const_mul]; congr 1 with x; ring
    · simp [hzm, a]
  have hLHS : Tendsto (fun n ↦ ∫ x, φ x * smithLocalizedOp hη hηc hψ hψc j
      (((hgn_cd n).continuous.memLp_of_hasCompactSupport (hgn_cs n)).toLp (gn n)) x)
      atTop (𝓝 (∫ x, φ x * smithLocalizedOp hη hηc hψ hψc j g x)) := by
    have hlim := ((innerSL ℝ φLp).continuous.comp
      (smithLocalizedOp hη hηc hψ hψc j).continuous).tendsto g |>.comp hgn_lp_tendsto
    have hinner_eq (u : Lp ℝ 2 (volume : Measure (Euc d))) : ⟪φLp, u⟫_ℝ = ∫ x, φ x * u x := by
      rw [L2.inner_def]
      exact integral_congr_ae ((hφ.continuous.memLp_of_hasCompactSupport hφc).coeFn_toLp.mono
        fun x hx ↦ by
          dsimp only [φLp]; simp only [RCLike.inner_apply, conj_trivial]; rw [hx, mul_comm])
    simpa only [Function.comp_def, innerSL_apply_apply, hinner_eq] using hlim
  have hRHS : Tendsto (fun n ↦
      ⟪aLp, ((hgn_cd n).continuous.memLp_of_hasCompactSupport (hgn_cs n)).toLp (gn n)⟫_ℝ)
      atTop (𝓝 ⟪aLp, g⟫_ℝ) :=
    ((innerSL ℝ aLp).continuous.tendsto g).comp hgn_lp_tendsto
  have heq_seq (n : ℕ) :
      ∫ x, φ x * smithLocalizedOp hη hηc hψ hψc j
        (((hgn_cd n).continuous.memLp_of_hasCompactSupport (hgn_cs n)).toLp (gn n)) x =
      ⟪aLp, ((hgn_cd n).continuous.memLp_of_hasCompactSupport (hgn_cs n)).toLp (gn n)⟫_ℝ := by
    rw [← hfubini _ (MemLp.coeFn_toLp _ |>.mono fun z hz hzn ↦ by
      rw [hz]; exact image_eq_zero_of_notMem_tsupport fun hm ↦ hzn (hgn_supp n hm))]
    refine integral_congr_ae ((smithLocalizedOp_ae_eq_smooth hη hηc hη_bd hψ hψc j
      (hgn_cd n) (hgn_cs n)).mono fun x hx ↦ ?_)
    by_cases hxp : x ∈ tsupport φ
    · have hxn : x ∉ tsupport (gn n) := fun hm ↦
        not_le_of_gt (half_pos hε₀_pos) (by simpa using hgn_dist hxp (hgn_supp n hm))
      dsimp only
      rw [hx, smithLocalizedFun_eq_integral_kernel_smooth hη hηc hψ hψc (hgn_cd n) (hgn_cs n) j hxn]
      congr 1
      exact integral_congr_ae
        (((hgn_cd n).continuous.memLp_of_hasCompactSupport (hgn_cs n)).coeFn_toLp.mono fun z hz ↦ by
          simp only [smithKernel, smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul]; rw [hz])
    · simp [image_eq_zero_of_notMem_tsupport hxp]
  have heq_lim : ∫ x, φ x * smithLocalizedOp hη hηc hψ hψc j g x =
      ∫ x, φ x * ∫ z, smithKernel η ψ j x z (g z) := by
    rw [hfubini g (hg.mono fun z hz hzn ↦ hz fun hzs ↦ hzn (Set.mem_add.2
      ⟨0, mem_closedBall_self (half_pos hε₀_pos).le, z, hzs, zero_add z⟩))]
    exact tendsto_nhds_unique hLHS (hRHS.congr fun n ↦ (heq_seq n).symm)
  obtain ⟨Mφ, hMφ⟩ := hφc.exists_bound_of_continuousOn hφ.continuous.continuousOn
  have hint_L : Integrable (fun x ↦ φ x * smithLocalizedOp hη hηc hψ hψc j g x) volume :=
    (hφ.continuous.memLp_of_hasCompactSupport (p := 2) hφc).integrable_mul (Lp.memLp _)
  have hint_R : Integrable (fun x ↦ φ x * ∫ z, smithKernel η ψ j x z (g z)) := by
    have hI := hlocK.integrableOn_compact_subset hφs hφc
    refine IntegrableOn.integrable_of_forall_notMem_eq_zero
      (s := tsupport φ)
      ((hI.norm.const_mul (max Mφ 0)).mono'
        (hφ.continuous.aestronglyMeasurable.mul hI.aestronglyMeasurable)
        ((ae_restrict_iff' hφc.measurableSet).2 (Eventually.of_forall fun x hx ↦ by
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_right ((hMφ x hx).trans (le_max_left _ _)) (norm_nonneg _))))
      fun x hx ↦ by simp [image_eq_zero_of_notMem_tsupport hx]
  simp_rw [smul_eq_mul, mul_sub]; rw [integral_sub hint_L hint_R, heq_lim, sub_self]

private lemma adjoint_smithLocalizedOp_ae_eq_integral_kernel (hd : 0 < d) {η ψ : Euc d → ℝ}
    (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η) (hη_bd : ∀ x, ‖η x‖ ≤ 1)
    (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ) (j : Fin d)
    (g : Lp ℝ 2 (volume : Measure (Euc d))) (s : Set (Euc d)) (hs : IsCompact s)
    (hg : ∀ᵐ x, x ∉ s → g x = 0) :
    ∀ᵐ x, x ∉ s → ContinuousLinearMap.adjoint (smithLocalizedOp hη hηc hψ hψc j) g x =
      ∫ z, smithKernel η ψ j z x (g z) := by
  suffices hgen : ∀ (T : Lp ℝ 2 (volume : Measure (Euc d)) →L[ℝ] Lp ℝ 2 (volume : Measure (Euc d))),
      (∀ {φ : Euc d → ℝ} (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ),
        (T ((hφ.continuous.memLp_of_hasCompactSupport hφc).toLp φ) : Euc d → ℝ) =ᵐ[volume]
          smithLocalizedFun η ψ j φ) →
      ∀ᵐ x, x ∉ s → ContinuousLinearMap.adjoint T g x = ∫ z, smithKernel η ψ j z x (g z) from
    hgen (smithLocalizedOp hη hηc hψ hψc j)
      (fun hφ hφc ↦ smithLocalizedOp_ae_eq_smooth hη hηc hη_bd hψ hψc j hφ hφc)
  intro T hT_smooth
  let Tg : Lp ℝ 2 (volume : Measure (Euc d)) := ContinuousLinearMap.adjoint T g
  obtain ⟨C₀, _, hsize, _, _⟩ := exists_smithKernel_bounds hd hη hηc hη_bd hψ hψc j
  have hkm := stronglyMeasurable_smithKernel hη.continuous hψ j
  have hlocK := locallyIntegrableOn_kernelIntegral (K := fun x z ↦ smithKernel η ψ j z x)
    (hkm.comp_measurable measurable_swap)
    (fun x z hxz ↦ by rw [dist_comm]; exact hsize z x hxz.symm) g hs hg
  have hloc : LocallyIntegrableOn (fun x ↦ Tg x - ∫ z, smithKernel η ψ j z x (g z)) sᶜ volume :=
    ((Lp.memLp Tg).locallyIntegrable one_le_two).locallyIntegrableOn _ |>.sub hlocK
  refine ((isOpen_compl_iff.2 hs.isClosed).ae_eq_zero_of_integral_contDiff_smul_eq_zero hloc
    fun φ hφ hφc hφs ↦ ?_).mono fun x hx hxs ↦ sub_eq_zero.1 (hx hxs)
  let φLp : Lp ℝ 2 (volume : Measure (Euc d)) :=
    (hφ.continuous.memLp_of_hasCompactSupport hφc).toLp φ
  have h1 : ∫ x, φ x * Tg x = ∫ z, g z * T φLp z := by
    have hL : ⟪Tg, φLp⟫_ℝ = ∫ x, φ x * Tg x := by
      rw [L2.inner_def]
      exact integral_congr_ae ((hφ.continuous.memLp_of_hasCompactSupport hφc).coeFn_toLp.mono
        fun x hx ↦ by dsimp only [φLp]; simp only [RCLike.inner_apply, conj_trivial]; rw [hx])
    have hR : ⟪g, T φLp⟫_ℝ = ∫ z, g z * T φLp z := by
      rw [L2.inner_def]; congr 1 with z; simp only [RCLike.inner_apply, conj_trivial, mul_comm]
    rw [← hL, ← hR]; exact ContinuousLinearMap.adjoint_inner_left T φLp g
  have h2 : ∫ z, g z * T φLp z =
      ∫ z in s, ∫ x in tsupport φ, g z * (smithKernelScalar η ψ j z x * φ x) := by
    have hae : (fun z ↦ g z * T φLp z) =ᵐ[volume]
        s.indicator (fun z ↦ ∫ x in tsupport φ, g z * (smithKernelScalar η ψ j z x * φ x)) := by
      filter_upwards [hg, hT_smooth hφ hφc] with z hgz hT
      by_cases hzs : z ∈ s
      · dsimp only [φLp]
        rw [Set.indicator_of_mem hzs, hT,
          smithLocalizedFun_eq_integral_kernel_smooth hη hηc hψ hψc hφ hφc j (fun hm ↦ hφs hm hzs),
          ← integral_const_mul, ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := tsupport φ)
            (fun x hx ↦ by simp [image_eq_zero_of_notMem_tsupport hx])]
      · simp [hzs, hgz hzs]
    rw [integral_congr_ae hae, integral_indicator hs.measurableSet]
  obtain ⟨δ, hδ_pos, hδ⟩ := exists_pos_dist_le_of_disjoint_isCompact hs hφc
    (Set.subset_compl_iff_disjoint_left.mp hφs)
  obtain ⟨Mφ, hMφ⟩ := hφc.exists_bound_of_continuousOn hφ.continuous.continuousOn
  have hint_prod : Integrable
      (fun p : Euc d × Euc d ↦ g p.1 * (smithKernelScalar η ψ j p.1 p.2 * φ p.2))
      ((volume.restrict s).prod (volume.restrict (tsupport φ))) := by
    have hsc_m : StronglyMeasurable (Function.uncurry (smithKernelScalar η ψ j)) := by
      have heq : Function.uncurry (smithKernelScalar η ψ j) =
          fun p : Euc d × Euc d ↦ Function.uncurry (smithKernel η ψ j) p (1 : ℝ) :=
        funext fun p ↦ by simp [smithKernel, Function.uncurry]
      rw [heq]; exact (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).continuous.comp_stronglyMeasurable hkm
    have : IsFiniteMeasure (volume.restrict s) := isFiniteMeasure_restrict.2 hs.measure_lt_top.ne
    have : IsFiniteMeasure (volume.restrict (tsupport φ)) :=
      isFiniteMeasure_restrict.2 hφc.measure_lt_top.ne
    have hdom : Integrable
        (fun p : Euc d × Euc d ↦ ‖g p.1‖ * ((C₀ : ℝ) * δ ^ (-(d : ℝ)) * max Mφ 0))
        ((volume.restrict s).prod (volume.restrict (tsupport φ))) :=
      ((Lp.memLp g).restrict s |>.integrable one_le_two).norm.mul_prod (integrable_const _)
    refine hdom.mono'
      (((Lp.aestronglyMeasurable g).mono_measure Measure.restrict_le_self).comp_fst.mul
        (hsc_m.aestronglyMeasurable.mul (hφ.continuous.aestronglyMeasurable.comp_snd))) ?_
    rw [Measure.prod_restrict]
    refine (ae_restrict_iff' (hs.measurableSet.prod hφc.measurableSet)).2
      (Eventually.of_forall fun p hp ↦ ?_)
    have h1 := hsize p.1 p.2 (dist_pos.1 (hδ_pos.trans_le (hδ p.1 hp.1 p.2 hp.2)))
    have hclm : ‖smithKernel η ψ j p.1 p.2‖ = ‖smithKernelScalar η ψ j p.1 p.2‖ := by
      dsimp only [smithKernel]; rw [norm_smul, ContinuousLinearMap.norm_id, mul_one]
    rw [hclm] at h1; rw [norm_mul, norm_mul]
    have hbound1 : ‖smithKernelScalar η ψ j p.1 p.2‖ ≤ (C₀ : ℝ) * δ ^ (-(d : ℝ)) :=
      h1.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hδ_pos
        (hδ p.1 hp.1 p.2 hp.2) (neg_nonpos.mpr (Nat.cast_nonneg d))) C₀.coe_nonneg)
    exact mul_le_mul_of_nonneg_left (mul_le_mul hbound1
      ((hMφ p.2 hp.2).trans (le_max_left _ _)) (norm_nonneg _) (by positivity)) (norm_nonneg _)
  have h3 : ∫ z in s, ∫ x in tsupport φ, g z * (smithKernelScalar η ψ j z x * φ x) =
      ∫ x, φ x * ∫ z, smithKernel η ψ j z x (g z) := by
    rw [integral_integral_swap hint_prod]
    conv_rhs =>
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := tsupport φ)
        (fun x hx ↦ by simp [image_eq_zero_of_notMem_tsupport hx])]
    refine setIntegral_congr_fun hφc.measurableSet fun x _ ↦ ?_
    rw [← integral_const_mul, ← integral_indicator hs.measurableSet]
    refine integral_congr_ae (hg.mono fun z hz ↦ ?_)
    by_cases hzs : z ∈ s
    · simp only [Set.indicator_of_mem hzs, smithKernel, smul_apply,
        ContinuousLinearMap.id_apply, smul_eq_mul]; ring
    · simp [hzs, hz hzs]
  have hint_L : Integrable (fun x ↦ φ x * Tg x) volume :=
    (hφ.continuous.memLp_of_hasCompactSupport (p := 2) hφc).integrable_mul (Lp.memLp Tg)
  have hint_R : Integrable (fun x ↦ φ x * ∫ z, smithKernel η ψ j z x (g z)) := by
    have hI := hlocK.integrableOn_compact_subset hφs hφc
    refine IntegrableOn.integrable_of_forall_notMem_eq_zero
      (s := tsupport φ)
      ((hI.norm.const_mul (max Mφ 0)).mono'
        (hφ.continuous.aestronglyMeasurable.mul hI.aestronglyMeasurable)
        ((ae_restrict_iff' hφc.measurableSet).2 (Eventually.of_forall fun x hx ↦ by
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_right ((hMφ x hx).trans (le_max_left _ _)) (norm_nonneg _))))
      fun x hx ↦ by simp [image_eq_zero_of_notMem_tsupport hx]
  simp_rw [smul_eq_mul, mul_sub]; rw [integral_sub hint_L hint_R, h1, h2, h3, sub_self]

end OffSupportRepresentation

/-! ### 6. Main `L^p` (`1 < p < ∞`) estimate on bounded star-shaped open sets -/

section MainTheorem

variable {d : ℕ}

private lemma smithLocalizedOp_indicator_ae_eq_on_U {U : Opens (Euc d)}
    (hUb : Bornology.IsBounded (U : Set (Euc d)))
    {x₀ : Euc d} {r₀ : ℝ} (hstar : TauCeti.PDE.IsStarShapedWrtBall (U : Set (Euc d)) x₀ r₀)
    {η ψ f : Euc d → ℝ} (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η)
    (hη_bd : ∀ x, ‖η x‖ ≤ 1) (hη_one : ∀ x ∈ (U : Set (Euc d)), η x = 1)
    (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ) (hψsupp : tsupport ψ ⊆ ball x₀ r₀)
    (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f) (j : Fin d)
    (hf₀ : MemLp ((U : Set (Euc d)).indicator f) 2 volume) :
    (smithLocalizedOp hη hηc hψ hψc j (hf₀.toLp ((U : Set (Euc d)).indicator f)) : Euc d → ℝ)
      =ᵐ[volume.restrict (U : Set (Euc d))]
      fun x ↦ lineDeriv ℝ (smithAvgOp ψ f) x (EuclideanSpace.single j (1 : ℝ)) := by
  let eⱼ : Euc d := EuclideanSpace.single j (1 : ℝ)
  let f₀ : Euc d → ℝ := (U : Set (Euc d)).indicator f
  let f₀Lp : Lp ℝ 2 (volume : Measure (Euc d)) := hf₀.toLp f₀
  have hf₀_sm : StronglyMeasurable f₀ :=
    hf.continuous.stronglyMeasurable.indicator U.isOpen.measurableSet
  have hf₀_int : Integrable f₀ volume := by
    have : IsFiniteMeasure (volume.restrict (U : Set (Euc d))) :=
      isFiniteMeasure_restrict.2 hUb.measure_lt_top.ne
    exact (integrable_indicator_iff U.isOpen.measurableSet).2
      ((hf.continuous.memLp_of_hasCompactSupport hfc).restrict _ |>.integrable one_le_two)
  have hS_cd := contDiff_smithAvgOp hψ hψc hf
  have hS_cs := hasCompactSupport_smithAvgOp hψc hfc
  have hD_cont := (contDiff_lineDeriv_dir hS_cd eⱼ).continuous
  have hloc : LocallyIntegrableOn
      (fun x ↦ smithLocalizedOp hη hηc hψ hψc j f₀Lp x - lineDeriv ℝ (smithAvgOp ψ f) x eⱼ)
      (U : Set (Euc d)) volume :=
    (((Lp.memLp _).locallyIntegrable one_le_two).sub hD_cont.locallyIntegrable).locallyIntegrableOn
      _
  refine (ae_restrict_iff' U.isOpen.measurableSet).2
    ((U.isOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero hloc fun φ hφ hφc hφU ↦ ?_).mono
      fun x hx hxU ↦ sub_eq_zero.1 (hx hxU))
  let ρ : ℕ → ContDiffBump (0 : Euc d) := ContDiffBump.shrinking zero_lt_one
  let gn : ℕ → Euc d → ℝ := fun n ↦ (ρ n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f₀
  have hgn_cd (n : ℕ) : ContDiff ℝ ∞ (gn n) :=
    ((ρ n).hasCompactSupport_normed).contDiff_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ)
      (ρ n).contDiff_normed hf₀_int.locallyIntegrable
  have hgn_cs (n : ℕ) : HasCompactSupport (gn n) :=
    HasCompactSupport.of_support_subset_isCompact
      ((isCompact_closedBall (0 : Euc d) (ρ n).rOut).add hUb.isCompact_closure)
      ((subset_tsupport _).trans ((ContDiffBump.tsupport_normed_convolution_subset (μ := volume)
        (g := f₀) (ρ n)).trans (Set.add_subset_add Subset.rfl
          (closure_minimal (fun x hx ↦ subset_closure (by
            by_contra h; exact hx (Set.indicator_of_notMem h _))) isClosed_closure))))
  have hgn_lp_tendsto : Tendsto (fun n ↦
      ((hgn_cd n).continuous.memLp_of_hasCompactSupport (hgn_cs n)).toLp (gn n))
      atTop (𝓝 f₀Lp) := by
    refine (TauCeti.tendsto_normedBumpLp (F := ℝ) (mu := (volume : Measure (Euc d))) (p := 2)
      (by simp) (ContDiffBump.tendsto_rOut_shrinking (c := (0 : Euc d)) zero_lt_one) f₀Lp).congr
      fun n ↦ Lp.ext ((TauCeti.normedBumpLp_ae_eq_convolution (F := ℝ)
        (mu := (volume : Measure (Euc d))) (p := 2) (by simp) (ρ n) hf₀).trans
        (MemLp.coeFn_toLp _).symm)
  let φLp : Lp ℝ 2 (volume : Measure (Euc d)) :=
    (hφ.continuous.memLp_of_hasCompactSupport hφc).toLp φ
  have hLHS : Tendsto (fun n ↦ ∫ x, φ x * smithLocalizedOp hη hηc hψ hψc j
      (((hgn_cd n).continuous.memLp_of_hasCompactSupport (hgn_cs n)).toLp (gn n)) x)
      atTop (𝓝 (∫ x, φ x * smithLocalizedOp hη hηc hψ hψc j f₀Lp x)) := by
    have hlim := ((innerSL ℝ φLp).continuous.comp
      (smithLocalizedOp hη hηc hψ hψc j).continuous).tendsto f₀Lp |>.comp hgn_lp_tendsto
    have hinner_eq (u : Lp ℝ 2 (volume : Measure (Euc d))) : ⟪φLp, u⟫_ℝ = ∫ x, φ x * u x := by
      rw [L2.inner_def]
      exact integral_congr_ae ((hφ.continuous.memLp_of_hasCompactSupport hφc).coeFn_toLp.mono
        fun x hx ↦ by
          dsimp only [φLp]; simp only [RCLike.inner_apply, conj_trivial]; rw [hx, mul_comm])
    simpa only [Function.comp_def, innerSL_apply_apply, hinner_eq] using hlim
  have hseq_eq (n : ℕ) :
      ∫ x, φ x * smithLocalizedOp hη hηc hψ hψc j
        (((hgn_cd n).continuous.memLp_of_hasCompactSupport (hgn_cs n)).toLp (gn n)) x =
      -∫ x, lineDeriv ℝ φ x eⱼ * smithAvgOp ψ (fun y ↦ η y * gn n y) x := by
    have h1 : ∫ x, φ x * smithLocalizedOp hη hηc hψ hψc j
        (((hgn_cd n).continuous.memLp_of_hasCompactSupport (hgn_cs n)).toLp (gn n)) x =
        ∫ x, φ x * lineDeriv ℝ (smithAvgOp ψ (fun y ↦ η y * gn n y)) x eⱼ := by
      refine integral_congr_ae ((smithLocalizedOp_ae_eq_smooth hη hηc hη_bd hψ hψc j
        (hgn_cd n) (hgn_cs n)).mono fun x hx ↦ ?_)
      dsimp only; rw [hx, smithLocalizedFun]
      by_cases hxp : x ∈ tsupport φ
      · rw [hη_one x (hφU hxp), one_mul]
      · simp [image_eq_zero_of_notMem_tsupport hxp]
    rw [h1, integral_mul_lineDeriv_eq_neg_smooth hφ hφc
      (contDiff_smithAvgOp hψ hψc (hη.mul (hgn_cd n)))
      (hasCompactSupport_smithAvgOp hψc hηc.mul_right) eⱼ]
  have hDφ_mem2 : MemLp (fun x ↦ lineDeriv ℝ φ x eⱼ) 2 volume :=
    (contDiff_lineDeriv_dir hφ eⱼ).continuous.memLp_of_hasCompactSupport
      (hasCompactSupport_lineDeriv hφc eⱼ)
  have hηf₀ : (fun y ↦ η y * f₀ y) = f₀ := funext fun y ↦ by
    by_cases hy : y ∈ (U : Set (Euc d)) <;> simp [f₀, hy, hη_one]
  have hS_mem2 {h : Euc d → ℝ} (hm : StronglyMeasurable h) (h2 : MemLp h 2 volume) :
      MemLp (smithAvgOp ψ h) 2 volume :=
    (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2 <|
      (eLpNorm_smithAvgOp_le hψ.continuous hψc one_le_two (by simp) hm).trans_lt
        (ENNReal.mul_lt_top ENNReal.ofReal_lt_top h2.eLpNorm_lt_top)
  have hRHS_lim : Tendsto (fun n ↦ -∫ x, lineDeriv ℝ φ x eⱼ * smithAvgOp ψ (fun y ↦ η y * gn n y) x)
      atTop (𝓝 (-∫ x, lineDeriv ℝ φ x eⱼ * smithAvgOp ψ f₀ x)) := by
    refine Tendsto.neg ?_
    obtain ⟨Mf', hMf'⟩ := hfc.exists_bound_of_continuousOn hf.continuous.continuousOn
    let Mf : ℝ := max Mf' 0
    have hf₀_bd (w : Euc d) : ‖f₀ w‖ ≤ Mf := by
      by_cases hm : w ∈ (U : Set (Euc d))
      · simp only [f₀, Set.indicator_of_mem hm]
        by_cases hts : w ∈ tsupport f
        · exact (hMf' w hts).trans (le_max_left _ _)
        · rw [image_eq_zero_of_notMem_tsupport hts, norm_zero]; exact le_max_right _ _
      · simp only [f₀, Set.indicator_of_notMem hm, norm_zero]; exact le_max_right _ _
    have hS_sub_eq (n : ℕ) (x : Euc d) :
        smithAvgOp ψ (fun y ↦ η y * gn n y) x - smithAvgOp ψ f₀ x =
          smithAvgOp ψ (fun y ↦ η y * gn n y - f₀ y) x := by
      have h1 (t : ℝ) : Integrable (fun y ↦ ψ y * f₀ ((1 - t) • x + t • y)) volume :=
        ((hψ.continuous.norm.integrable_of_hasCompactSupport hψc.norm).const_mul Mf).mono'
          (hψ.continuous.stronglyMeasurable.mul
            (hf₀_sm.comp_measurable (by fun_prop))).aestronglyMeasurable
          (Eventually.of_forall fun y ↦ by
            rw [norm_mul, mul_comm ‖ψ y‖]
            exact mul_le_mul_of_nonneg_right (hf₀_bd _) (norm_nonneg _))
      have h2 (t : ℝ) :
          Integrable (fun y ↦ ψ y * (η ((1 - t) • x + t • y) * gn n ((1 - t) • x + t • y))) :=
        (by fun_prop : Continuous _).integrable_of_hasCompactSupport hψc.mul_right
      have hI2 : IntervalIntegrable (fun t ↦ ∫ y, ψ y * f₀ ((1 - t) • x + t • y)) volume 0 (1 / 2)
          := by
        rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)]
        have hsm_t : StronglyMeasurable (fun t : ℝ ↦ ∫ y, ψ y * f₀ ((1 - t) • x + t • y)) :=
          ((hψ.continuous.comp continuous_snd).stronglyMeasurable.mul
            (hf₀_sm.comp_measurable (by fun_prop : Continuous fun p : ℝ × Euc d ↦
              (1 - p.1) • x + p.1 • p.2).measurable)).integral_prod_right'
        refine (integrableOn_const (C := Mf * ∫ y, ‖ψ y‖) (hs := measure_Ioc_lt_top.ne)).mono'
          hsm_t.aestronglyMeasurable (Eventually.of_forall fun t ↦
            (norm_integral_le_integral_norm _).trans (by
              rw [← integral_const_mul]
              exact integral_mono (Integrable.norm (h1 t))
                ((hψ.continuous.norm.integrable_of_hasCompactSupport hψc.norm).const_mul Mf)
                fun y ↦ by
                  rw [norm_mul, mul_comm ‖ψ y‖]
                  exact mul_le_mul_of_nonneg_right (hf₀_bd _) (norm_nonneg _)))
      rw [smithAvgOp_apply, smithAvgOp_apply, smithAvgOp_apply, ← intervalIntegral.integral_sub
        ((continuous_smithAvgOp_slice hψ.continuous hψc (f := fun y ↦ η y * gn n y)
          (hη.continuous.mul (hgn_cd n).continuous) x).intervalIntegrable _ _) hI2]
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      rw [← integral_sub (h2 t) (h1 t)]; congr 1 with y; ring
    let hS_f₀_Lp := (hS_mem2 hf₀_sm hf₀).toLp (smithAvgOp ψ f₀)
    let hDφ_Lp := hDφ_mem2.toLp (fun x ↦ lineDeriv ℝ φ x eⱼ)
    have hSn_tendsto : Tendsto (fun n ↦
        ((contDiff_smithAvgOp hψ hψc (hη.mul (hgn_cd n))).continuous.memLp_of_hasCompactSupport
          (hasCompactSupport_smithAvgOp hψc hηc.mul_right)).toLp
          (smithAvgOp ψ (fun y ↦ η y * gn n y))) atTop (𝓝 hS_f₀_Lp) := by
      rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm']
      let K₀ : ℝ≥0∞ := ENNReal.ofReal ((2 : ℝ) ^ ((d : ℝ) / (2 : ℝ≥0∞).toReal - 1) * ∫ y, ‖ψ y‖)
      have hgn_sub0 := TauCeti.tendsto_eLpNorm_normed_convolution_sub (p := 2) (by simp)
        (ContDiffBump.tendsto_rOut_shrinking (c := (0 : Euc d)) zero_lt_one) hf₀
      have hup : Tendsto (fun n ↦ K₀ * eLpNorm ((ρ n).normed volume
            ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f₀ - f₀) 2 volume) atTop (𝓝 0) := by
        simpa [K₀] using ENNReal.Tendsto.const_mul (a := K₀) hgn_sub0
          (Or.inr ENNReal.ofReal_ne_top)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup (fun _ ↦ zero_le)
        fun n ↦ ?_
      let hmn := (contDiff_smithAvgOp hψ hψc (hη.mul (hgn_cd n))).continuous
        |>.memLp_of_hasCompactSupport (p := 2) (μ := volume)
          (hasCompactSupport_smithAvgOp hψc hηc.mul_right)
      have hae : ((hmn.toLp (smithAvgOp ψ (fun y ↦ η y * gn n y)) : Euc d → ℝ) -
            (hS_f₀_Lp : Euc d → ℝ)) =ᵐ[volume] smithAvgOp ψ (fun y ↦ η y * gn n y - f₀ y) := by
        filter_upwards [hmn.coeFn_toLp, (hS_mem2 hf₀_sm hf₀).coeFn_toLp] with x h2 h3
        dsimp only [hS_f₀_Lp]; rw [Pi.sub_apply, h2, h3, hS_sub_eq n x]
      rw [eLpNorm_congr_ae hae]
      have hsm := (hη.continuous.mul (hgn_cd n).continuous).stronglyMeasurable.sub hf₀_sm
      refine (eLpNorm_smithAvgOp_le hψ.continuous hψc one_le_two (by simp) hsm).trans
        (mul_le_mul_of_nonneg_left (eLpNorm_mono hsm.aestronglyMeasurable fun y ↦ ?_) zero_le)
      have heq_y : η y * gn n y - f₀ y = η y * (gn n y - f₀ y) := by
        have := congrFun hηf₀ y; linarith
      rw [Pi.sub_apply, Pi.mul_apply, heq_y, norm_mul, Pi.sub_apply]
      exact (mul_le_mul_of_nonneg_right (hη_bd y) (norm_nonneg _)).trans_eq (one_mul _)
    have hlim := ((innerSL ℝ hDφ_Lp).continuous.tendsto hS_f₀_Lp).comp hSn_tendsto
    have hinner_eq (u : Lp ℝ 2 (volume : Measure (Euc d))) (g' : Euc d → ℝ)
        (hgu : (u : Euc d → ℝ) =ᵐ[volume] g') : ⟪hDφ_Lp, u⟫_ℝ = ∫ x, lineDeriv ℝ φ x eⱼ * g' x := by
      rw [L2.inner_def]
      refine integral_congr_ae (hDφ_mem2.coeFn_toLp.and hgu |>.mono fun x ⟨h1, h2⟩ ↦ by
        dsimp only [hDφ_Lp]; simp only [RCLike.inner_apply, conj_trivial]; rw [h1, h2, mul_comm])
    have hlim' : Tendsto (fun n ↦ ∫ x, lineDeriv ℝ φ x eⱼ *
          smithAvgOp ψ (fun y ↦ η y * gn n y) x) atTop (𝓝 (⟪hDφ_Lp, hS_f₀_Lp⟫_ℝ)) :=
      hlim.congr fun n ↦ hinner_eq _ _ (MemLp.coeFn_toLp _)
    rwa [hinner_eq hS_f₀_Lp (smithAvgOp ψ f₀) ((hS_mem2 hf₀_sm hf₀).coeFn_toLp)] at hlim'
  have hRHS_eq : -∫ x, lineDeriv ℝ φ x eⱼ * smithAvgOp ψ f₀ x =
      ∫ x, φ x * lineDeriv ℝ (smithAvgOp ψ f) x eⱼ := by
    have hcongr : ∫ x, lineDeriv ℝ φ x eⱼ * smithAvgOp ψ f₀ x =
        ∫ x, lineDeriv ℝ φ x eⱼ * smithAvgOp ψ f x := by
      congr 1 with x
      by_cases hxp : x ∈ tsupport φ
      · rw [← smithAvgOp_eq_indicator_of_starShaped hstar hψsupp (hφU hxp)]
      · rw [image_eq_zero_of_notMem_tsupport (fun hm ↦ hxp (tsupport_lineDeriv_subset φ eⱼ hm)),
          zero_mul, zero_mul]
    rw [hcongr, integral_mul_lineDeriv_eq_neg_smooth hφ hφc hS_cd hS_cs eⱼ]
  have heq_lim := tendsto_nhds_unique hLHS ((hRHS_eq ▸ hRHS_lim).congr fun n ↦ (hseq_eq n).symm)
  have hint_L : Integrable (fun x ↦ φ x * smithLocalizedOp hη hηc hψ hψc j f₀Lp x) volume :=
    (hφ.continuous.memLp_of_hasCompactSupport (p := 2) hφc).integrable_mul (Lp.memLp _)
  have hint_R : Integrable (fun x ↦ φ x * lineDeriv ℝ (smithAvgOp ψ f) x eⱼ) volume :=
    (hφ.continuous.mul hD_cont).integrable_of_hasCompactSupport hφc.mul_right
  simp_rw [smul_eq_mul, mul_sub]; rw [integral_sub hint_L hint_R, heq_lim, sub_self]

/-- Main $L^p$ ($1 < p < \infty$) boundedness theorem for the Smith radial-averaging operator and
all its first-order partial derivatives on any bounded open set $U \subset \mathbb{R}^d$ ($d > 0$)
star-shaped with respect to an open ball containing the support of $\psi$. -/
theorem exists_eLpNorm_lineDeriv_smithAvgOp_le {d : ℕ} (hd : 0 < d)
    {U : Opens (EuclideanSpace ℝ (Fin d))}
    (hUb : Bornology.IsBounded (U : Set (EuclideanSpace ℝ (Fin d))))
    {x₀ : EuclideanSpace ℝ (Fin d)} {r₀ : ℝ}
    (hstar : TauCeti.PDE.IsStarShapedWrtBall (U : Set (EuclideanSpace ℝ (Fin d))) x₀ r₀)
    {ψ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ)
    (hψsupp : tsupport ψ ⊆ Metric.ball x₀ r₀)
    {p : ℝ≥0∞} (hp1 : 1 < p) (hptop : p ≠ (∞ : ℝ≥0∞)) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (f : EuclideanSpace ℝ (Fin d) → ℝ), ContDiff ℝ ∞ f → HasCompactSupport f →
        (eLpNorm (smithAvgOp ψ f) p (volume.restrict (U : Set (EuclideanSpace ℝ (Fin d)))) ≤
          ENNReal.ofReal C * eLpNorm f p (volume.restrict (U : Set (EuclideanSpace ℝ (Fin d))))) ∧
        ∀ j : Fin d,
          eLpNorm (fun x ↦ lineDeriv ℝ (smithAvgOp ψ f) x (EuclideanSpace.single j (1 : ℝ))) p
            (volume.restrict (U : Set (EuclideanSpace ℝ (Fin d)))) ≤
            ENNReal.ofReal C * eLpNorm f p (volume.restrict (U : Set (EuclideanSpace ℝ (Fin d))))
              := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have : Nontrivial (Euc d) := inferInstance
  obtain ⟨R', hR'⟩ := hUb.subset_closedBall (0 : Euc d)
  let R : ℝ := max R' 1
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let b : ContDiffBump (0 : Euc d) := ⟨R, R + 1, hR_pos, by linarith⟩
  let η : Euc d → ℝ := b
  have hη : ContDiff ℝ ∞ η := b.contDiff
  have hηc : HasCompactSupport η := b.hasCompactSupport
  have hη_bd (x : Euc d) : ‖η x‖ ≤ 1 := by rw [Real.norm_of_nonneg b.nonneg]; exact b.le_one
  have hη_one (x : Euc d) (hx : x ∈ (U : Set (Euc d))) : η x = 1 :=
    b.one_of_mem_closedBall (closedBall_subset_closedBall (le_max_left _ _) (hR' hx))
  have hCZ (j : Fin d) : ∃ Cj : ℝ≥0, ∀ h : Lp ℝ 2 (volume : Measure (Euc d)),
      eLpNorm (smithLocalizedOp hη hηc hψ hψc j h) p volume ≤ Cj * eLpNorm h p volume := by
    obtain ⟨C₀, C₁, hsize, hk, hk'⟩ := exists_smithKernel_bounds hd hη hηc hη_bd hψ hψc j
    have hfin : (Module.finrank ℝ (Euc d) : ℝ) = d := by rw [finrank_euclideanSpace_fin]
    have hkm := stronglyMeasurable_smithKernel hη.continuous hψ j
    exact (smithLocalizedOp hη hηc hψ hψc j).exists_eLpNorm_le_of_norm_sub_le_mul_rpow
      (k := smithKernel η ψ j) hkm (k' := fun x z ↦ smithKernel η ψ j z x)
      (hkm.comp_measurable measurable_swap) one_pos one_pos
      (fun x z hxz ↦ by rw [hfin]; exact hsize x z hxz)
      (fun x z hxz ↦ by rw [hfin, dist_comm]; exact hsize z x hxz.symm)
      (fun x z z' h ↦ by rw [hfin]; exact hk x z z' h)
      (fun x z z' h ↦ by rw [hfin]; exact hk' x z z' h)
      (smithLocalizedOp_ae_eq_integral_kernel hd hη hηc hη_bd hψ hψc j)
      (adjoint_smithLocalizedOp_ae_eq_integral_kernel hd hη hηc hη_bd hψ hψc j)
      hp1 hptop
  choose Cj hCj using hCZ
  let C₀_val : ℝ := (2 : ℝ) ^ ((d : ℝ) / p.toReal - 1) * ∫ y : Euc d, ‖ψ y‖
  let Cmax : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun j : Fin d ↦ (Cj j : ℝ))
  let C : ℝ := max C₀_val Cmax + 1
  have hC_pos : 0 < C := by
    have h1 : 0 ≤ C₀_val := mul_nonneg (by positivity) (integral_nonneg fun _ ↦ norm_nonneg _)
    linarith [le_max_left C₀_val Cmax]
  refine ⟨C, hC_pos, fun f hf hfc ↦ ?_⟩
  let f₀ : Euc d → ℝ := (U : Set (Euc d)).indicator f
  have hf₀_sm : StronglyMeasurable f₀ :=
    hf.continuous.stronglyMeasurable.indicator U.isOpen.measurableSet
  have hf₀_mem2 : MemLp f₀ 2 volume :=
    (hf.continuous.memLp_of_hasCompactSupport hfc).indicator
      U.isOpen.measurableSet.nullMeasurableSet
  have hf₀_eLp : eLpNorm f₀ p volume = eLpNorm f p (volume.restrict (U : Set (Euc d))) :=
    eLpNorm_indicator_eq_eLpNorm_restrict U.isOpen.measurableSet.nullMeasurableSet
  constructor
  · have hae : smithAvgOp ψ f =ᵐ[volume.restrict (U : Set (Euc d))] smithAvgOp ψ f₀ :=
      (ae_restrict_iff' U.isOpen.measurableSet).2 (Eventually.of_forall fun x hx ↦
        smithAvgOp_eq_indicator_of_starShaped hstar hψsupp hx)
    calc eLpNorm (smithAvgOp ψ f) p (volume.restrict (U : Set (Euc d)))
        = eLpNorm (smithAvgOp ψ f₀) p (volume.restrict (U : Set (Euc d))) := eLpNorm_congr_ae hae
      _ ≤ eLpNorm (smithAvgOp ψ f₀) p volume := eLpNorm_mono_measure _ Measure.restrict_le_self
      _ ≤ ENNReal.ofReal C₀_val * eLpNorm f₀ p volume :=
          eLpNorm_smithAvgOp_le hψ.continuous hψc hp1.le hptop hf₀_sm
      _ ≤ ENNReal.ofReal C * eLpNorm f p (volume.restrict (U : Set (Euc d))) := by
          rw [hf₀_eLp]
          refine mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal ?_) zero_le
          linarith [le_max_left C₀_val Cmax]
  · intro j
    have hae := smithLocalizedOp_indicator_ae_eq_on_U hUb hstar hη hηc hη_bd hη_one hψ hψc hψsupp
      hf hfc j hf₀_mem2
    calc eLpNorm (fun x ↦ lineDeriv ℝ (smithAvgOp ψ f) x (EuclideanSpace.single j (1 : ℝ))) p
            (volume.restrict (U : Set (EuclideanSpace ℝ (Fin d))))
        = eLpNorm (smithLocalizedOp hη hηc hψ hψc j (hf₀_mem2.toLp f₀)) p
            (volume.restrict (U : Set (Euc d))) := eLpNorm_congr_ae hae.symm
      _ ≤ eLpNorm (smithLocalizedOp hη hηc hψ hψc j (hf₀_mem2.toLp f₀)) p volume :=
          eLpNorm_mono_measure _ Measure.restrict_le_self
      _ ≤ (Cj j : ℝ≥0∞) * eLpNorm (hf₀_mem2.toLp f₀) p volume := hCj j (hf₀_mem2.toLp f₀)
      _ = ENNReal.ofReal (Cj j : ℝ) * eLpNorm f p (volume.restrict (U : Set (Euc d))) := by
          rw [ENNReal.ofReal_coe_nnreal, eLpNorm_congr_ae hf₀_mem2.coeFn_toLp, hf₀_eLp]
      _ ≤ ENNReal.ofReal C * eLpNorm f p (volume.restrict (U : Set (Euc d))) := by
          refine mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal ?_) zero_le
          have hle : (Cj j : ℝ) ≤ Cmax :=
            Finset.le_sup' (fun k : Fin d ↦ (Cj k : ℝ)) (Finset.mem_univ j)
          linarith [le_max_right C₀_val Cmax]

end MainTheorem

end PaperLib.OperatorBV

/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.CowenDouglasCurvature.Rigidity
public import PaperLib.Analysis.DeBrangesRovnyak.NonExtremeModel

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Analysis.Complex.Conformal.Reflection.Basic

/-!
# Cowen–Douglas Membership, Curvatures, and Unitary Rigidity in Non-Extreme $\mathcal{H}(b)$

Establishes Cowen–Douglas $B_1(B(0, 1))$ membership for both the backward shift $X_b$ and the
adjoint forward shift $S_b^\dagger$ on $\mathcal{H}(b)$ whenever $b \in H^\infty_1$ is
non-extreme, computes their explicit rank-one Cowen–Douglas curvatures on $B(0, 1)$, and deduces
their unitary classification via the rank-one Cowen–Douglas rigidity theorem.

## Main declarations

* `DeBrangesRovnyak.DeBrangesRovnyakSpace.isCowenDouglas_backwardShift_of_not_mem_extremePoints`:
  membership $(X_b) \in B_1(B(0, 1))$ for non-extreme $b \in H^\infty_1$.
* `DeBrangesRovnyak.DeBrangesRovnyakSpace.isCowenDouglas_adjoint_forwardShift`:
  membership $(S_b^\dagger) \in B_1(B(0, 1))$ for non-extreme $b \in H^\infty_1$.
* `DeBrangesRovnyak.DeBrangesRovnyakSpace.cowenDouglasCurvature_backwardShift`,
  `DeBrangesRovnyak.DeBrangesRovnyakSpace.areUnitarilyEquivalent_backwardShift_iff`: explicit
  curvature $\mathcal{K}_{X_b}(\omega) = -(1 - |\omega|^2)^{-2} -
  |a(\overline{\omega}) b'(\overline{\omega}) - b(\overline{\omega}) a'(\overline{\omega})|^2 /
  (|a(\overline{\omega})|^2 + |b(\overline{\omega})|^2)^2$ and unitary equivalence criterion for
  $X_b$.
* `DeBrangesRovnyak.DeBrangesRovnyakSpace.cowenDouglasCurvature_adjoint_forwardShift`,
  `DeBrangesRovnyak.DeBrangesRovnyakSpace.areUnitarilyEquivalent_forwardShift_iff`: explicit
  curvature $\mathcal{K}_{S_b^\dagger}(\omega) = |b'(\overline{\omega})|^2 /
  (1 - |b(\overline{\omega})|^2)^2 - (1 - |\omega|^2)^{-2}$ and unitary equivalence criterion for
  $S_b$.

## References

* Emmanuel Fricain, Jaydeb Sarkar, *The Cowen-Douglas class and de Branges-Rovnyak spaces*,
  arXiv:2504.04068 (2025) (source licensed under CC BY 4.0).
-/

public section
noncomputable section

open Complex ContinuousLinearMap Filter InnerProductSpace Metric Set Submodule Topology
open PaperLib.ContinuousLinearMap (IsCowenDouglas)
open scoped ComplexConjugate ENNReal InnerProduct InnerProductSpace NNReal lp

namespace DeBrangesRovnyak

open TauCeti
open scoped DeBrangesRovnyak

namespace DeBrangesRovnyakSpace

section CowenDouglasNonExtreme

private def hardyReproducingKernelConj (z : ℂ) : HardySpace :=
  ∑' n : ℕ, z ^ n • hardyBasis n

private lemma summable_hardyReproducingKernelConj {z : ℂ} (hz : ‖z‖ < 1) :
    Summable (fun n : ℕ ↦ z ^ n • hardyBasis n) := by
  refine Summable.of_norm_bounded (summable_geometric_of_lt_one (norm_nonneg z) hz) fun n ↦ ?_
  rw [norm_smul, norm_pow, hardyBasis.orthonormal.1 n, mul_one]

private lemma hasFPowerSeriesOnBall_hardyReproducingKernelConj :
    HasFPowerSeriesOnBall hardyReproducingKernelConj
      (fun n ↦ ContinuousMultilinearMap.mkPiRing ℂ (Fin n) (hardyBasis n)) 0 1 := by
  let p : FormalMultilinearSeries ℂ ℂ HardySpace :=
    fun n ↦ ContinuousMultilinearMap.mkPiRing ℂ (Fin n) (hardyBasis n)
  have hrad : ((1 : ℝ≥0) : ℝ≥0∞) ≤ p.radius := by
    refine p.le_radius_of_bound 1 fun n ↦ ?_
    simp [p, ContinuousMultilinearMap.norm_mkPiRing, hardyBasis.orthonormal.1 n]
  refine ⟨by simpa using hrad, zero_lt_one, fun {y} hy ↦ ?_⟩
  rw [Metric.mem_eball, edist_zero_right, ← ENNReal.coe_one, eNorm_lt_coe] at hy
  rw [zero_add]
  exact (summable_hardyReproducingKernelConj hy).hasSum.congr_fun fun n ↦ by
    simp [ContinuousMultilinearMap.mkPiRing_apply]

private lemma differentiableOn_hardyReproducingKernelConj :
    DifferentiableOn ℂ hardyReproducingKernelConj (ball (0 : ℂ) 1) := by
  have han := hasFPowerSeriesOnBall_hardyReproducingKernelConj.analyticOnNhd
  rw [show (1 : ℝ≥0∞) = ((1 : ℝ≥0) : ℝ≥0∞) by simp, Metric.eball_coe] at han
  simpa using han.differentiableOn

private lemma hardyReproducingKernelConj_eq {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    hardyReproducingKernelConj z =
      HardySpace.reproducingKernel
        ⟨starRingEnd ℂ z, mem_ball_zero_iff.mpr (by simpa using hz)⟩ := by
  have hz' : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  apply hardyBasis.repr.injective
  ext m
  let ev : HardySpace →L[ℂ] ℂ := innerSL ℂ (hardyBasis m)
  have hs := ((summable_hardyReproducingKernelConj hz').hasSum).map ev ev.continuous
  have hterm : (⇑ev ∘ fun n : ℕ ↦ z ^ n • hardyBasis n) =
      fun n : ℕ ↦ if n = m then z ^ m else 0 := by
    ext n
    change ⟪hardyBasis m, z ^ n • hardyBasis n⟫_ℂ = _
    rw [inner_smul_right, orthonormal_iff_ite.mp hardyBasis.orthonormal m n]
    by_cases hnm : n = m
    · subst hnm; simp
    · simp [hnm, Ne.symm hnm]
  rw [hterm] at hs
  rw [HilbertBasis.repr_apply_apply]
  change ev (hardyReproducingKernelConj z) = _
  rw [hardyReproducingKernelConj, hs.unique (hasSum_ite_eq m (z ^ m)),
    HardySpace.hardyBasis_repr_reproducingKernel, starRingEnd_self_apply]

private def conjBall (z : ℂ) (hz : z ∈ ball (0 : ℂ) 1) : ball (0 : ℂ) 1 :=
  ⟨starRingEnd ℂ z, mem_ball_zero_iff.mpr (by simpa using hz)⟩

private def conjBallFun {H : Type*} [Zero H] (f : ball (0 : ℂ) 1 → H) (z : ℂ) : H := by
  classical exact if hz : z ∈ ball (0 : ℂ) 1 then f (conjBall z hz) else 0

private lemma conjBallFun_of_mem {H : Type*} [Zero H] (f : ball (0 : ℂ) 1 → H) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) : conjBallFun f z = f (conjBall z hz) := by
  classical
  dsimp only [conjBallFun]
  exact dite_eq_left_of_eq_true (eq_true hz)

private def reflHInfty (c : Complex.HInftyBanachAlg (ball (0 : ℂ) 1)) (z : ℂ) : ℂ :=
  starRingEnd ℂ (Complex.evalHInftyDisc c (starRingEnd ℂ z))

private lemma differentiableOn_reflHInfty (c : Complex.HInftyBanachAlg (ball (0 : ℂ) 1)) :
    DifferentiableOn ℂ (reflHInfty c) (ball (0 : ℂ) 1) := by
  have himg : (starRingEnd ℂ) '' ball (0 : ℂ) 1 = ball (0 : ℂ) 1 := by
    ext z
    simp only [Set.mem_image, mem_ball_zero_iff]
    refine ⟨?_, fun hz ↦ ⟨starRingEnd ℂ z, by simpa using hz, starRingEnd_self_apply z⟩⟩
    rintro ⟨w, hw, rfl⟩
    simpa using hw
  have h := TauCeti.differentiableOn_conj_conj (Complex.differentiableOn_evalHInftyDisc c)
  rwa [himg] at h

private lemma deriv_reflHInfty (c : Complex.HInftyBanachAlg (ball (0 : ℂ) 1)) (ω : ℂ) :
    deriv (reflHInfty c) ω =
      starRingEnd ℂ (deriv (Complex.evalHInftyDisc c) (starRingEnd ℂ ω)) :=
  congrFun deriv_conj_conj ω

private lemma differentiableOn_sarasonPairEquiv_of_mem
    {a b : Complex.HInftyBanachAlg (ball (0 : ℂ) 1)} (hab : Complex.IsPythagoreanPair a b)
    {F₁ F₂ : ℂ → HardySpace}
    (hF₁ : DifferentiableOn ℂ F₁ (ball (0 : ℂ) 1))
    (hF₂ : DifferentiableOn ℂ F₂ (ball (0 : ℂ) 1))
    {g : ℂ → DeBrangesRovnyakSpace b}
    (hg : ∀ z ∈ ball (0 : ℂ) 1,
      ((sarasonPairEquiv hab).symm (g z)).val = WithLp.toLp 2 (F₁ z, F₂ z)) :
    DifferentiableOn ℂ g (ball (0 : ℂ) 1) := by
  let e := WithLp.prodContinuousLinearEquiv 2 ℂ HardySpace HardySpace
  let Φ : ℂ → WithLp 2 (HardySpace × HardySpace) := fun z ↦ e.symm (F₁ z, F₂ z)
  have hΦ : DifferentiableOn ℂ Φ (ball (0 : ℂ) 1) :=
    e.symm.differentiable.comp_differentiableOn (hF₁.prodMk hF₂)
  let G : ℂ → DeBrangesRovnyakSpace b := fun z ↦
    sarasonPairEquiv hab ((sarasonPairSubmodule a b).orthogonalProjectionOnto (Φ z))
  have hG : DifferentiableOn ℂ G (ball (0 : ℂ) 1) :=
    ((sarasonPairEquiv hab : SarasonPairSpace a b →L[ℂ] DeBrangesRovnyakSpace b) ∘L
      (sarasonPairSubmodule a b).orthogonalProjectionOnto).differentiable.comp_differentiableOn hΦ
  refine hG.congr fun z hz ↦ ?_
  have hΦ_eq : Φ z = ((sarasonPairEquiv hab).symm (g z)).val := by
    rw [hg z hz]
    rfl
  have hproj : (sarasonPairSubmodule a b).orthogonalProjectionOnto (Φ z) =
      (sarasonPairEquiv hab).symm (g z) := by
    rw [hΦ_eq]
    exact Submodule.orthogonalProjectionOnto_mem_subspace_eq_self
      ((sarasonPairEquiv hab).symm (g z))
  dsimp only [G]
  rw [hproj, LinearIsometryEquiv.apply_symm_apply]

private lemma differentiableOn_cauchyKernelConj
    (b : Complex.HInftyBanachAlg (ball (0 : ℂ) 1)) (hb : b ∈ closedBall 0 1)
    (hnon : b ∉ extremePoints ℝ (closedBall 0 1)) :
    DifferentiableOn ℂ (conjBallFun (cauchyKernel b hb hnon)) (ball (0 : ℂ) 1) := by
  have hab := Complex.isPythagoreanPair_pythagoreanMate hb hnon
  let a := Complex.pythagoreanMate b
  have ha_nz : ∀ z ∈ ball (0 : ℂ) 1, reflHInfty a z ≠ 0 := fun z hz h0 ↦
    hab.evalHInftyDisc_ne_zero (starRingEnd ℂ z) (mem_ball_zero_iff.mpr (by simpa using hz))
      (by simpa [reflHInfty] using congrArg (starRingEnd ℂ) h0)
  have hF₂ : DifferentiableOn ℂ
      (fun z ↦ -(reflHInfty b z / reflHInfty a z) • hardyReproducingKernelConj z)
      (ball (0 : ℂ) 1) :=
    (((differentiableOn_reflHInfty b).div (differentiableOn_reflHInfty a) ha_nz).neg).smul
      differentiableOn_hardyReproducingKernelConj
  refine differentiableOn_sarasonPairEquiv_of_mem hab
    differentiableOn_hardyReproducingKernelConj hF₂ fun z hz ↦ ?_
  rw [conjBallFun_of_mem _ hz, cauchyKernel_def, LinearIsometryEquiv.symm_apply_apply,
    SarasonPairSpace.szegoPair_def]
  exact congrArg (WithLp.toLp 2)
    (Prod.ext (hardyReproducingKernelConj_eq hz).symm
      (by simp only [reflHInfty, conjBall, hardyReproducingKernelConj_eq hz, a]))

private lemma differentiableOn_reproducingKernelConj
    (b : Complex.HInftyBanachAlg (ball (0 : ℂ) 1)) (hb : b ∈ closedBall 0 1)
    (hnon : b ∉ extremePoints ℝ (closedBall 0 1)) :
    DifferentiableOn ℂ (conjBallFun (reproducingKernel b)) (ball (0 : ℂ) 1) := by
  have hab := Complex.isPythagoreanPair_pythagoreanMate hb hnon
  let a := Complex.pythagoreanMate b
  have hF₁ : DifferentiableOn ℂ
      (fun z ↦ hardyReproducingKernelConj z -
        reflHInfty b z • analyticToeplitz b (hardyReproducingKernelConj z))
      (ball (0 : ℂ) 1) :=
    differentiableOn_hardyReproducingKernelConj.sub
      ((differentiableOn_reflHInfty b).smul
        ((analyticToeplitz b).differentiable.comp_differentiableOn
          differentiableOn_hardyReproducingKernelConj))
  have hF₂ : DifferentiableOn ℂ
      (fun z ↦ -(reflHInfty b z) • analyticToeplitz a (hardyReproducingKernelConj z))
      (ball (0 : ℂ) 1) :=
    (differentiableOn_reflHInfty b).neg.smul
      ((analyticToeplitz a).differentiable.comp_differentiableOn
        differentiableOn_hardyReproducingKernelConj)
  refine differentiableOn_sarasonPairEquiv_of_mem hab hF₁ hF₂ fun z hz ↦ ?_
  rw [conjBallFun_of_mem _ hz, sarasonPairEquiv_symm_reproducingKernel,
    SarasonPairSpace.reproducingKernel_def]
  exact congrArg (WithLp.toLp 2)
    (Prod.ext
      (by simp only [reflHInfty, conjBall, hardyReproducingKernelConj_eq hz])
      (by simp only [reflHInfty, conjBall, hardyReproducingKernelConj_eq hz, a]))

private lemma isHolomorphicEigensection_cauchyKernel
    (b : Complex.HInftyBanachAlg (ball (0 : ℂ) 1)) (hb : b ∈ closedBall 0 1)
    (hnon : b ∉ extremePoints ℝ (closedBall 0 1)) :
    (backwardShift b hb).IsHolomorphicEigensection (ball (0 : ℂ) 1)
      (conjBallFun (cauchyKernel b hb hnon)) := by
  refine isHolomorphicEigensection_iff.mpr
    ⟨isOpen_ball, differentiableOn_cauchyKernelConj b hb hnon, fun z hz ↦ ?_⟩
  have hval : conjBallFun (cauchyKernel b hb hnon) z =
      cauchyKernel b hb hnon (conjBall z hz) := conjBallFun_of_mem _ hz
  refine ⟨hval.symm ▸ cauchyKernel_ne_zero b hb hnon (conjBall z hz), ?_⟩
  have hconj : starRingEnd ℂ ((conjBall z hz : ball (0 : ℂ) 1) : ℂ) = z :=
    starRingEnd_self_apply z
  calc (ℂ ∙ conjBallFun (cauchyKernel b hb hnon) z)
      = (ℂ ∙ cauchyKernel b hb hnon (conjBall z hz)) :=
        congrArg (fun v ↦ (ℂ ∙ v)) hval
    _ = LinearMap.ker ((backwardShift b hb -
          starRingEnd ℂ ((conjBall z hz : ball (0 : ℂ) 1) : ℂ) •
            (1 : DeBrangesRovnyakSpace b →L[ℂ] DeBrangesRovnyakSpace b)) :
          DeBrangesRovnyakSpace b →ₗ[ℂ] DeBrangesRovnyakSpace b) :=
        (ker_backwardShift_sub_conj_smul b hb hnon (conjBall z hz)).symm
    _ = LinearMap.ker ((backwardShift b hb -
          z • (1 : DeBrangesRovnyakSpace b →L[ℂ] DeBrangesRovnyakSpace b)) :
          DeBrangesRovnyakSpace b →ₗ[ℂ] DeBrangesRovnyakSpace b) := by
        rw [hconj]

private lemma isHolomorphicEigensection_reproducingKernel
    (b : Complex.HInftyBanachAlg (ball (0 : ℂ) 1)) (hb : b ∈ closedBall 0 1)
    (hnon : b ∉ extremePoints ℝ (closedBall 0 1)) :
    ((forwardShift b hb hnon)†).IsHolomorphicEigensection (ball (0 : ℂ) 1)
      (conjBallFun (reproducingKernel b)) := by
  refine isHolomorphicEigensection_iff.mpr
    ⟨isOpen_ball, differentiableOn_reproducingKernelConj b hb hnon, fun z hz ↦ ?_⟩
  have hval : conjBallFun (reproducingKernel b) z =
      reproducingKernel b (conjBall z hz) := conjBallFun_of_mem _ hz
  refine ⟨hval.symm ▸ reproducingKernel_ne_zero hb hnon (conjBall z hz), ?_⟩
  have hconj : starRingEnd ℂ ((conjBall z hz : ball (0 : ℂ) 1) : ℂ) = z :=
    starRingEnd_self_apply z
  calc (ℂ ∙ conjBallFun (reproducingKernel b) z)
      = (ℂ ∙ reproducingKernel b (conjBall z hz)) :=
        congrArg (fun v ↦ (ℂ ∙ v)) hval
    _ = LinearMap.ker (((forwardShift b hb hnon)† -
          starRingEnd ℂ ((conjBall z hz : ball (0 : ℂ) 1) : ℂ) •
            (1 : DeBrangesRovnyakSpace b →L[ℂ] DeBrangesRovnyakSpace b)) :
          DeBrangesRovnyakSpace b →ₗ[ℂ] DeBrangesRovnyakSpace b) :=
        (ker_adjoint_forwardShift_sub_conj_smul b hb hnon (conjBall z hz)).symm
    _ = LinearMap.ker (((forwardShift b hb hnon)† -
          z • (1 : DeBrangesRovnyakSpace b →L[ℂ] DeBrangesRovnyakSpace b)) :
          DeBrangesRovnyakSpace b →ₗ[ℂ] DeBrangesRovnyakSpace b) :=
        congrArg (fun μ : ℂ ↦
          LinearMap.ker (((forwardShift b hb hnon)† -
            μ • (1 : DeBrangesRovnyakSpace b →L[ℂ] DeBrangesRovnyakSpace b)) :
            DeBrangesRovnyakSpace b →ₗ[ℂ] DeBrangesRovnyakSpace b)) hconj

private lemma exists_sarasonBackwardShift_sub_smul_eq
    {a b : Complex.HInftyBanachAlg (ball (0 : ℂ) 1)} (hab : Complex.IsPythagoreanPair a b)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) (q : SarasonPairSpace a b) :
    ∃ p : SarasonPairSpace a b, sarasonBackwardShift a b p - z • p = q := by
  have hS_norm : ‖hardyShift‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u ↦ by
    rw [one_mul, norm_hardyShift_apply]
  have hzS_lt : ‖z • hardyShift‖ < 1 := by
    rw [norm_smul]
    exact (mul_le_of_le_one_right (norm_nonneg z) hS_norm).trans_lt (mem_ball_zero_iff.mp hz)
  let U_inv : HardySpace →L[ℂ] HardySpace := (Units.oneSub (z • hardyShift) hzS_lt).inv
  let R : HardySpace →L[ℂ] HardySpace := hardyShift ∘L U_inv
  have hSR : (hardyBackwardShift - z • (1 : HardySpace →L[ℂ] HardySpace)) ∘L R = 1 := by
    have h1 : (hardyBackwardShift - z • (1 : HardySpace →L[ℂ] HardySpace)) ∘L hardyShift =
        1 - z • hardyShift := by
      rw [sub_comp, hardyBackwardShift_comp_hardyShift, smul_comp, ContinuousLinearMap.one_def,
        id_comp]
    rw [← comp_assoc, h1]
    exact (Units.oneSub (z • hardyShift) hzS_lt).mul_inv
  let f₀ : HardySpace := R q.val.fst
  let g₀ : HardySpace := R q.val.snd
  have hf₀ : hardyBackwardShift f₀ - z • f₀ = q.val.fst := by
    simpa only [comp_apply, sub_apply, smul_apply, one_apply_eq_self] using
      DFunLike.congr_fun hSR q.val.fst
  have hg₀ : hardyBackwardShift g₀ - z • g₀ = q.val.snd := by
    simpa only [comp_apply, sub_apply, smul_apply, one_apply_eq_self] using
      DFunLike.congr_fun hSR q.val.snd
  let v : HardySpace := ((analyticToeplitz b)†) f₀ + ((analyticToeplitz a)†) g₀
  have hv_ker : v ∈ LinearMap.ker ((hardyBackwardShift -
      z • (1 : HardySpace →L[ℂ] HardySpace)) : HardySpace →ₗ[ℂ] HardySpace) := by
    rw [LinearMap.mem_ker]
    change hardyBackwardShift v - z • v = 0
    have hb_comm : hardyBackwardShift (((analyticToeplitz b)†) f₀) =
        ((analyticToeplitz b)†) (hardyBackwardShift f₀) := by
      have h := congrArg ContinuousLinearMap.adjoint (analyticToeplitz_comp_hardyShift b)
      rw [adjoint_comp, adjoint_comp, ← hardyBackwardShift_def] at h
      exact DFunLike.congr_fun h f₀
    have ha_comm : hardyBackwardShift (((analyticToeplitz a)†) g₀) =
        ((analyticToeplitz a)†) (hardyBackwardShift g₀) := by
      have h := congrArg ContinuousLinearMap.adjoint (analyticToeplitz_comp_hardyShift a)
      rw [adjoint_comp, adjoint_comp, ← hardyBackwardShift_def] at h
      exact DFunLike.congr_fun h g₀
    calc hardyBackwardShift v - z • v
        = ((analyticToeplitz b)†) (hardyBackwardShift f₀ - z • f₀) +
            ((analyticToeplitz a)†) (hardyBackwardShift g₀ - z • g₀) := by
          dsimp only [v]
          rw [map_add, map_sub, map_sub, map_smul, map_smul, hb_comm, ha_comm, smul_add]
          abel
      _ = 0 := by rw [hf₀, hg₀, SarasonPairSpace.adjoint_analyticToeplitz_add_eq_zero q]
  rw [ker_hardyBackwardShift_sub_smul_of_lt_one (mem_ball_zero_iff.mp hz),
    mem_span_singleton] at hv_ker
  obtain ⟨γ, hγ⟩ := hv_ker
  let w₀ : ball (0 : ℂ) 1 := conjBall z hz
  have hγ' : γ • HardySpace.reproducingKernel w₀ = v := hγ
  have ha_nz : starRingEnd ℂ (Complex.evalHInftyDisc a w₀) ≠ 0 := fun h0 ↦
    hab.evalHInftyDisc_ne_zero w₀ w₀.property (by simpa using congrArg (starRingEnd ℂ) h0)
  let c : ℂ := γ / starRingEnd ℂ (Complex.evalHInftyDisc a w₀)
  let g₁ : HardySpace := g₀ - c • HardySpace.reproducingKernel w₀
  have hterm_a : ((analyticToeplitz a)†) (c • HardySpace.reproducingKernel w₀) =
      γ • HardySpace.reproducingKernel w₀ := by
    rw [map_smul, adjoint_analyticToeplitz_reproducingKernel a w₀, smul_smul]
    exact congrArg (· • HardySpace.reproducingKernel w₀) (div_mul_cancel₀ γ ha_nz)
  have hp_mem : WithLp.toLp 2 (f₀, g₁) ∈ sarasonPairSubmodule a b := by
    rw [mem_sarasonPairSubmodule_iff, WithLp.toLp_fst, WithLp.toLp_snd]
    dsimp only [g₁]
    rw [map_sub, hterm_a, ← add_sub_assoc]
    change v - γ • HardySpace.reproducingKernel w₀ = 0
    rw [hγ', sub_self]
  let p : SarasonPairSpace a b := ⟨WithLp.toLp 2 (f₀, g₁), hp_mem⟩
  have hp_fst : p.val.fst = f₀ := rfl
  have hp_snd : p.val.snd = g₁ := rfl
  refine ⟨p, SarasonPairSpace.ext ?_ ?_⟩
  · calc (sarasonBackwardShift a b p - z • p).val.fst
        = (sarasonBackwardShift a b p).val.fst - z • p.val.fst := rfl
      _ = hardyBackwardShift p.val.fst - z • p.val.fst :=
          congrArg (· - z • p.val.fst) (fst_sarasonBackwardShift p)
      _ = hardyBackwardShift f₀ - z • f₀ := by rw [hp_fst]
      _ = q.val.fst := hf₀
  · have hkw : hardyBackwardShift (HardySpace.reproducingKernel w₀) =
        z • HardySpace.reproducingKernel w₀ := by
      have h0 := hardyBackwardShift_genSzegoKernel_zero w₀
      rw [HardySpace.genSzegoKernel_zero] at h0
      simpa [w₀, conjBall] using h0
    have hg₁_eq : hardyBackwardShift g₁ - z • g₁ = hardyBackwardShift g₀ - z • g₀ := by
      have h1 : hardyBackwardShift (g₀ - c • HardySpace.reproducingKernel w₀) =
          hardyBackwardShift g₀ - c • (z • HardySpace.reproducingKernel w₀) :=
        calc hardyBackwardShift (g₀ - c • HardySpace.reproducingKernel w₀)
            = hardyBackwardShift.toLinearMap (g₀ - c • HardySpace.reproducingKernel w₀) := rfl
          _ = hardyBackwardShift.toLinearMap g₀ -
                hardyBackwardShift.toLinearMap (c • HardySpace.reproducingKernel w₀) :=
              LinearMap.map_sub _ _ _
          _ = hardyBackwardShift g₀ - c • hardyBackwardShift (HardySpace.reproducingKernel w₀) :=
              congrArg (hardyBackwardShift g₀ - ·)
                (hardyBackwardShift.toLinearMap.map_smul' c (HardySpace.reproducingKernel w₀))
          _ = hardyBackwardShift g₀ - c • (z • HardySpace.reproducingKernel w₀) :=
              congrArg (fun u ↦ hardyBackwardShift g₀ - c • u) hkw
      have h2 : z • (g₀ - c • HardySpace.reproducingKernel w₀) =
          z • g₀ - c • (z • HardySpace.reproducingKernel w₀) :=
        calc z • (g₀ - c • HardySpace.reproducingKernel w₀)
            = z • g₀ - z • (c • HardySpace.reproducingKernel w₀) :=
              smul_sub z g₀ (c • HardySpace.reproducingKernel w₀)
          _ = z • g₀ - c • (z • HardySpace.reproducingKernel w₀) :=
              congrArg (z • g₀ - ·) (smul_comm z c (HardySpace.reproducingKernel w₀))
      calc hardyBackwardShift g₁ - z • g₁
          = hardyBackwardShift (g₀ - c • HardySpace.reproducingKernel w₀) -
              z • (g₀ - c • HardySpace.reproducingKernel w₀) := rfl
        _ = (hardyBackwardShift g₀ - c • (z • HardySpace.reproducingKernel w₀)) -
              (z • g₀ - c • (z • HardySpace.reproducingKernel w₀)) :=
            congrArg₂ (· - ·) h1 h2
        _ = hardyBackwardShift g₀ - z • g₀ :=
            sub_sub_sub_cancel_right (hardyBackwardShift g₀) (z • g₀)
              (c • (z • HardySpace.reproducingKernel w₀))
    calc (sarasonBackwardShift a b p - z • p).val.snd
        = (sarasonBackwardShift a b p).val.snd - z • p.val.snd := rfl
      _ = hardyBackwardShift p.val.snd - z • p.val.snd :=
          congrArg (· - z • p.val.snd) (snd_sarasonBackwardShift p)
      _ = hardyBackwardShift g₁ - z • g₁ :=
          congrArg (fun u ↦ hardyBackwardShift u - z • u) hp_snd
      _ = hardyBackwardShift g₀ - z • g₀ := hg₁_eq
      _ = q.val.snd := hg₀

private lemma surjective_backwardShift_sub_smul_of_not_mem_extremePoints
    (b : Complex.HInftyBanachAlg (ball (0 : ℂ) 1)) (hb : b ∈ closedBall 0 1)
    (hnon : b ∉ extremePoints ℝ (closedBall 0 1)) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    LinearMap.range ((backwardShift b hb -
        z • (1 : DeBrangesRovnyakSpace b →L[ℂ] DeBrangesRovnyakSpace b)) :
      DeBrangesRovnyakSpace b →ₗ[ℂ] DeBrangesRovnyakSpace b) = ⊤ := by
  have hab := Complex.isPythagoreanPair_pythagoreanMate hb hnon
  rw [LinearMap.range_eq_top]
  intro g
  obtain ⟨p, hp⟩ := exists_sarasonBackwardShift_sub_smul_eq hab hz ((sarasonPairEquiv hab).symm g)
  refine ⟨sarasonPairEquiv hab p, ?_⟩
  change (backwardShift b hb -
    z • (1 : DeBrangesRovnyakSpace b →L[ℂ] DeBrangesRovnyakSpace b)) (sarasonPairEquiv hab p) = g
  rw [sub_apply, smul_apply, one_apply_eq_self, ← sarasonPairEquiv_sarasonBackwardShift hab hb p,
    ← map_smul, ← map_sub, hp, LinearIsometryEquiv.apply_symm_apply]

/-- **Cowen–Douglas $B_1(B(0, 1))$ membership of $X_b$ in the non-extreme case.** Whenever
`b ∈ closedBall 0 1` is not an extreme point of `closedBall 0 1`, `backwardShift b hb` belongs to
the Cowen–Douglas class `B_1(ball 0 1)`. -/
theorem isCowenDouglas_backwardShift_of_not_mem_extremePoints
    (b : Complex.HInftyBanachAlg (ball (0 : ℂ) 1)) (hb : b ∈ closedBall 0 1)
    (hnon : b ∉ extremePoints ℝ (closedBall 0 1)) :
    IsCowenDouglas 1 (ball (0 : ℂ) 1) (backwardShift b hb) := by
  have hγ := isHolomorphicEigensection_cauchyKernel b hb hnon
  rw [isCowenDouglas_iff_of_pos zero_lt_one]
  refine ⟨fun z hz ↦ ?_, ?_, fun z hz ↦
    surjective_backwardShift_sub_smul_of_not_mem_extremePoints b hb hnon hz⟩
  · rw [← hγ.span_eq_ker hz, ← Module.finrank_eq_rank,
      finrank_span_singleton (hγ.ne_zero hz), Nat.cast_one]
  · refine top_unique ?_
    calc (⊤ : Submodule ℂ (DeBrangesRovnyakSpace b))
        = (Submodule.span ℂ (Set.range (cauchyKernel b hb hnon))).topologicalClosure :=
          (topologicalClosure_span_cauchyKernel b hb hnon).symm
      _ ≤ (⨆ z ∈ ball (0 : ℂ) 1,
            LinearMap.ker ((backwardShift b hb -
              z • (1 : DeBrangesRovnyakSpace b →L[ℂ] DeBrangesRovnyakSpace b)) :
                DeBrangesRovnyakSpace b →ₗ[ℂ] DeBrangesRovnyakSpace b)).topologicalClosure :=
          Submodule.topologicalClosure_mono (Submodule.span_le.mpr ?_)
    rintro _ ⟨w, rfl⟩
    have hw_conj : starRingEnd ℂ (w : ℂ) ∈ ball (0 : ℂ) 1 :=
      mem_ball_zero_iff.mpr (by simpa using mem_ball_zero_iff.mp w.property)
    refine Submodule.mem_iSup_of_mem (starRingEnd ℂ (w : ℂ))
      (Submodule.mem_iSup_of_mem hw_conj ?_)
    rw [LinearMap.mem_ker]
    change backwardShift b hb (cauchyKernel b hb hnon w) -
      starRingEnd ℂ (w : ℂ) • cauchyKernel b hb hnon w = 0
    rw [backwardShift_cauchyKernel, sub_self]

/-- **Cowen–Douglas $B_1(B(0, 1))$ membership of $S_b^\dagger$ in the non-extreme case.** Whenever
`b ∈ closedBall 0 1` is not an extreme point of `closedBall 0 1`, `(forwardShift b hb hnon)†`
belongs to the Cowen–Douglas class `B_1(ball 0 1)`. -/
theorem isCowenDouglas_adjoint_forwardShift
    (b : Complex.HInftyBanachAlg (ball (0 : ℂ) 1)) (hb : b ∈ closedBall 0 1)
    (hnon : b ∉ extremePoints ℝ (closedBall 0 1)) :
    IsCowenDouglas 1 (ball (0 : ℂ) 1) ((forwardShift b hb hnon)†) := by
  have hη := isHolomorphicEigensection_reproducingKernel b hb hnon
  rw [isCowenDouglas_iff_of_pos zero_lt_one]
  refine ⟨fun z hz ↦ ?_, ?_, fun z hz ↦ ?_⟩
  · rw [← hη.span_eq_ker hz, ← Module.finrank_eq_rank,
      finrank_span_singleton (hη.ne_zero hz), Nat.cast_one]
  · refine top_unique ?_
    calc (⊤ : Submodule ℂ (DeBrangesRovnyakSpace b))
        = (Submodule.span ℂ (Set.range (reproducingKernel b))).topologicalClosure :=
          (topologicalClosure_span_reproducingKernel b).symm
      _ ≤ (⨆ z ∈ ball (0 : ℂ) 1,
            LinearMap.ker (((forwardShift b hb hnon)† -
              z • (1 : DeBrangesRovnyakSpace b →L[ℂ] DeBrangesRovnyakSpace b)) :
                DeBrangesRovnyakSpace b →ₗ[ℂ] DeBrangesRovnyakSpace b)).topologicalClosure :=
          Submodule.topologicalClosure_mono (Submodule.span_le.mpr ?_)
    rintro _ ⟨w, rfl⟩
    have hw_conj : starRingEnd ℂ (w : ℂ) ∈ ball (0 : ℂ) 1 :=
      mem_ball_zero_iff.mpr (by simpa using mem_ball_zero_iff.mp w.property)
    refine Submodule.mem_iSup_of_mem (starRingEnd ℂ (w : ℂ))
      (Submodule.mem_iSup_of_mem hw_conj ?_)
    rw [← hη.span_eq_ker hw_conj]
    have hkw : conjBallFun (reproducingKernel b) (starRingEnd ℂ (w : ℂ)) =
        reproducingKernel b w := by
      rw [conjBallFun_of_mem _ hw_conj]
      exact congrArg (reproducingKernel b) (Subtype.ext (starRingEnd_self_apply (w : ℂ)))
    rw [hkw]
    exact Submodule.mem_span_singleton_self _
  · rw [LinearMap.range_eq_top]
    intro y
    let w : ball (0 : ℂ) 1 := conjBall z hz
    have hwz : starRingEnd ℂ (w : ℂ) = z := starRingEnd_self_apply z
    have h1 := congrArg ContinuousLinearMap.adjoint
      (diffQuotient_comp_forwardShift_sub_smul b hb hnon w)
    have hadj_id : ((forwardShift b hb hnon)† -
        z • (1 : DeBrangesRovnyakSpace b →L[ℂ] DeBrangesRovnyakSpace b)) ∘L
          (diffQuotient b hb (w : ℂ))† =
        (1 : DeBrangesRovnyakSpace b →L[ℂ] DeBrangesRovnyakSpace b) := by
      calc ((forwardShift b hb hnon)† -
            z • (1 : DeBrangesRovnyakSpace b →L[ℂ] DeBrangesRovnyakSpace b)) ∘L
              (diffQuotient b hb (w : ℂ))†
          = ((forwardShift b hb hnon)† -
              starRingEnd ℂ (w : ℂ) •
                (1 : DeBrangesRovnyakSpace b →L[ℂ] DeBrangesRovnyakSpace b)) ∘L
              (diffQuotient b hb (w : ℂ))† :=
            congrArg (fun μ : ℂ ↦
              ((forwardShift b hb hnon)† -
                μ • (1 : DeBrangesRovnyakSpace b →L[ℂ] DeBrangesRovnyakSpace b)) ∘L
                (diffQuotient b hb (w : ℂ))†) hwz.symm
        _ = (forwardShift b hb hnon -
              (w : ℂ) • (1 : DeBrangesRovnyakSpace b →L[ℂ] DeBrangesRovnyakSpace b))† ∘L
              (diffQuotient b hb (w : ℂ))† :=
            congrArg (· ∘L (diffQuotient b hb (w : ℂ))†)
              (adjoint_forwardShift_sub_smul b hb hnon w).symm
        _ = (diffQuotient b hb (w : ℂ) ∘L
              (forwardShift b hb hnon -
                (w : ℂ) • (1 : DeBrangesRovnyakSpace b →L[ℂ] DeBrangesRovnyakSpace b)))† :=
            (adjoint_comp _ _).symm
        _ = (1 : DeBrangesRovnyakSpace b →L[ℂ] DeBrangesRovnyakSpace b)† :=
            congrArg ContinuousLinearMap.adjoint
              (diffQuotient_comp_forwardShift_sub_smul b hb hnon w)
        _ = 1 := adjoint_one
    refine ⟨((diffQuotient b hb (w : ℂ))†) y, ?_⟩
    exact DFunLike.congr_fun hadj_id y

/-- **Cowen–Douglas Curvature of $X_b$ in the non-extreme case.** For non-extreme
`b ∈ closedBall 0 1` with outer Pythagorean mate `a = Complex.pythagoreanMate b`, at every
`ω ∈ ball 0 1`,
`(backwardShift b hb).cowenDouglasCurvature ω = -((1 - ‖ω‖ ^ 2) ^ 2)⁻¹ -
  ‖a(conj ω) * b'(conj ω) - b(conj ω) * a'(conj ω)‖ ^ 2 / (‖a(conj ω)‖ ^ 2 + ‖b(conj ω)‖ ^ 2) ^ 2`.
-/
theorem cowenDouglasCurvature_backwardShift
    (b : Complex.HInftyBanachAlg (ball (0 : ℂ) 1)) (hb : b ∈ closedBall 0 1)
    (hnon : b ∉ extremePoints ℝ (closedBall 0 1)) {ω : ℂ} (hω : ω ∈ ball (0 : ℂ) 1) :
    (backwardShift b hb).cowenDouglasCurvature ω =
      -((1 - ‖ω‖ ^ 2) ^ 2)⁻¹ -
        ‖Complex.evalHInftyDisc (Complex.pythagoreanMate b) (starRingEnd ℂ ω) *
            deriv (Complex.evalHInftyDisc b) (starRingEnd ℂ ω) -
          Complex.evalHInftyDisc b (starRingEnd ℂ ω) *
            deriv (Complex.evalHInftyDisc (Complex.pythagoreanMate b)) (starRingEnd ℂ ω)‖ ^ 2 /
          (‖Complex.evalHInftyDisc (Complex.pythagoreanMate b) (starRingEnd ℂ ω)‖ ^ 2 +
            ‖Complex.evalHInftyDisc b (starRingEnd ℂ ω)‖ ^ 2) ^ 2 := by
  have hab := Complex.isPythagoreanPair_pythagoreanMate hb hnon
  let a := Complex.pythagoreanMate b
  rw [cowenDouglasCurvature_eq_of_isHolomorphicEigensection
    (isHolomorphicEigensection_cauchyKernel b hb hnon) hω]
  let ψ : ℂ → ℂ := fun z ↦ reflHInfty b z / reflHInfty a z
  let u₁ : ℂ → ℝ := fun z ↦ Real.log (‖conjBallFun (cauchyKernel b hb hnon) z‖ ^ 2)
  let u₂ : ℂ → ℝ := fun z ↦ Real.log (1 + ‖ψ z‖ ^ 2)
  let u₃ : ℂ → ℝ := fun z ↦ Real.log (1 - ‖z‖ ^ 2)
  have ha_nz : ∀ z ∈ ball (0 : ℂ) 1, reflHInfty a z ≠ 0 := fun z hz h0 ↦
    hab.evalHInftyDisc_ne_zero (starRingEnd ℂ z) (mem_ball_zero_iff.mpr (by simpa using hz))
      (by simpa [reflHInfty] using congrArg (starRingEnd ℂ) h0)
  have hψ_diff : DifferentiableOn ℂ ψ (ball (0 : ℂ) 1) :=
    (differentiableOn_reflHInfty b).div (differentiableOn_reflHInfty a) ha_nz
  have hω_lt : ‖ω‖ < 1 := mem_ball_zero_iff.mp hω
  have hu₂_cd : ContDiffAt ℝ 2 u₂ ω := by
    have hψC : ContDiffAt ℂ 2 ψ ω :=
      (hψ_diff.contDiffOn isOpen_ball).contDiffAt (isOpen_ball.mem_nhds hω)
    exact (Real.contDiffAt_log.mpr (by positivity)).comp ω
      (contDiffAt_const.add ((hψC.restrict_scalars ℝ).norm_sq ℂ))
  have hu₃_cd : ContDiffAt ℝ 2 u₃ ω := by
    have hpos : 1 - ‖ω‖ ^ 2 ≠ 0 := by nlinarith [norm_nonneg ω]
    exact (Real.contDiffAt_log.mpr hpos).comp ω
      (contDiffAt_const.sub ((contDiffAt_id (𝕜 := ℝ) (x := ω)).norm_sq ℂ))
  have hev : u₁ =ᶠ[𝓝 ω] u₂ - u₃ := by
    filter_upwards [isOpen_ball.mem_nhds hω] with z hz
    have h1 : 0 < 1 + ‖ψ z‖ ^ 2 := by positivity
    have h2 : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z, mem_ball_zero_iff.mp hz]
    change Real.log (‖conjBallFun (cauchyKernel b hb hnon) z‖ ^ 2) =
      Real.log (1 + ‖ψ z‖ ^ 2) - Real.log (1 - ‖z‖ ^ 2)
    have hnorm_eq :
        ‖conjBallFun (cauchyKernel b hb hnon) z‖ ^ 2 = (1 + ‖ψ z‖ ^ 2) * (1 - ‖z‖ ^ 2)⁻¹ := by
      rw [conjBallFun_of_mem _ hz, norm_cauchyKernel_sq]
      simp only [ψ, reflHInfty, conjBall, a, Complex.norm_conj, norm_div, div_pow]
    rw [hnorm_eq, Real.log_mul h1.ne' (inv_ne_zero h2.ne'), Real.log_inv, ← sub_eq_add_neg]
  have hu₁_cd : ContDiffAt ℝ 2 u₁ ω := (hu₂_cd.sub hu₃_cd).congr_of_eventuallyEq hev
  have hwirt : Complex.planarWirtingerDeriv
      (Complex.planarWirtingerDerivBar (fun z ↦ (u₁ z : ℂ))) ω =
      ((‖deriv ψ ω‖ ^ 2 / (1 + ‖ψ ω‖ ^ 2) ^ 2 + 1 / (1 - ‖ω‖ ^ 2) ^ 2 : ℝ) : ℂ) := by
    rw [Complex.planarWirtingerDeriv_planarWirtingerDerivBar_ofReal_eq_leviForm hu₁_cd,
      TauCeti.leviForm_congr_of_eventuallyEq hev]
    change TauCeti.leviForm (u₂ + fun x ↦ -u₃ x) ω 1 1 = _
    rw [TauCeti.leviForm_add hu₂_cd hu₃_cd.neg,
      show TauCeti.leviForm (fun x ↦ -u₃ x) ω = TauCeti.leviForm (-u₃) ω from rfl,
      TauCeti.leviForm_neg u₃ ω,
      LinearMap.add_apply, LinearMap.add_apply, LinearMap.neg_apply, LinearMap.neg_apply,
      ← Complex.planarWirtingerDeriv_planarWirtingerDerivBar_ofReal_eq_leviForm hu₂_cd,
      ← Complex.planarWirtingerDeriv_planarWirtingerDerivBar_ofReal_eq_leviForm hu₃_cd,
      Complex.planarWirtingerDeriv_planarWirtingerDerivBar_log_one_add_norm_sq
        isOpen_ball hψ_diff hω,
      Complex.planarWirtingerDeriv_planarWirtingerDerivBar_log_one_sub_norm_sq
        (φ := fun z : ℂ ↦ z) isOpen_ball differentiableOn_id hω (by simpa using hω_lt),
      (show deriv (fun z : ℂ ↦ z) ω = 1 from deriv_id ω), norm_one, one_pow]
    push_cast
    ring
  change -(Complex.planarWirtingerDeriv
    (Complex.planarWirtingerDerivBar (fun z ↦ (u₁ z : ℂ))) ω).re = _
  rw [hwirt, Complex.ofReal_re, neg_add, add_comm, ← sub_eq_add_neg, one_div]
  refine congrArg (fun x ↦ -((1 - ‖ω‖ ^ 2) ^ 2)⁻¹ - x) ?_
  have hda : DifferentiableAt ℂ (reflHInfty a) ω :=
    (differentiableOn_reflHInfty a).differentiableAt (isOpen_ball.mem_nhds hω)
  have hdb : DifferentiableAt ℂ (reflHInfty b) ω :=
    (differentiableOn_reflHInfty b).differentiableAt (isOpen_ball.mem_nhds hω)
  have hdψ : deriv ψ ω =
      (deriv (reflHInfty b) ω * reflHInfty a ω - reflHInfty b ω * deriv (reflHInfty a) ω) /
        reflHInfty a ω ^ 2 := deriv_div hdb hda (ha_nz ω hω)
  rw [hdψ, deriv_reflHInfty, deriv_reflHInfty]
  let w := starRingEnd ℂ ω
  have hnum : ‖starRingEnd ℂ (deriv (Complex.evalHInftyDisc b) w) * reflHInfty a ω -
      reflHInfty b ω * starRingEnd ℂ (deriv (Complex.evalHInftyDisc a) w)‖ =
      ‖Complex.evalHInftyDisc a w * deriv (Complex.evalHInftyDisc b) w -
        Complex.evalHInftyDisc b w * deriv (Complex.evalHInftyDisc a) w‖ := by
    have hconj : starRingEnd ℂ (Complex.evalHInftyDisc a w * deriv (Complex.evalHInftyDisc b) w -
        Complex.evalHInftyDisc b w * deriv (Complex.evalHInftyDisc a) w) =
        starRingEnd ℂ (deriv (Complex.evalHInftyDisc b) w) * reflHInfty a ω -
          reflHInfty b ω * starRingEnd ℂ (deriv (Complex.evalHInftyDisc a) w) := by
      simp only [map_sub, map_mul, reflHInfty, w]
      ring
    rw [← hconj, Complex.norm_conj]
  have ha_w : ‖Complex.evalHInftyDisc a w‖ ≠ 0 := norm_ne_zero_iff.mpr <|
    hab.evalHInftyDisc_ne_zero w (mem_ball_zero_iff.mpr (by simpa [w] using hω_lt))
  have ha_w' : ‖Complex.evalHInftyDisc (Complex.pythagoreanMate b) (starRingEnd ℂ ω)‖ ≠ 0 := ha_w
  dsimp only [ψ]
  rw [norm_div, norm_pow, hnum, norm_div, div_pow]
  simp only [reflHInfty, Complex.norm_conj, w, a]
  field_simp [ha_w']

/-- **Unitary classification of non-extreme backward shifts $X_b$.** For non-extreme
`b₁, b₂ ∈ closedBall 0 1`, `backwardShift b₁ hb₁` and `backwardShift b₂ hb₂` are unitarily
equivalent if and only if their Cowen–Douglas curvatures agree at every `ω ∈ ball 0 1`. -/
theorem areUnitarilyEquivalent_backwardShift_iff
    {b₁ b₂ : Complex.HInftyBanachAlg (ball (0 : ℂ) 1)}
    (hb₁ : b₁ ∈ closedBall 0 1) (hnon₁ : b₁ ∉ extremePoints ℝ (closedBall 0 1))
    (hb₂ : b₂ ∈ closedBall 0 1) (hnon₂ : b₂ ∉ extremePoints ℝ (closedBall 0 1)) :
    (backwardShift b₁ hb₁).AreUnitarilyEquivalent (backwardShift b₂ hb₂) ↔
      ∀ ω ∈ ball (0 : ℂ) 1,
        (backwardShift b₁ hb₁).cowenDouglasCurvature ω =
          (backwardShift b₂ hb₂).cowenDouglasCurvature ω :=
  areUnitarilyEquivalent_iff_cowenDouglasCurvature_eq isOpen_ball
    ⟨⟨0, mem_ball_self zero_lt_one⟩, (convex_ball (0 : ℂ) 1).isPreconnected⟩
    (isCowenDouglas_backwardShift_of_not_mem_extremePoints b₁ hb₁ hnon₁)
    (isCowenDouglas_backwardShift_of_not_mem_extremePoints b₂ hb₂ hnon₂)

/-- **Cowen–Douglas Curvature of $S_b^\dagger$ in the non-extreme case.** For non-extreme
`b ∈ closedBall 0 1` and `ω ∈ ball 0 1`,
`((forwardShift b hb hnon)†).cowenDouglasCurvature ω =
  ‖deriv (Complex.evalHInftyDisc b) (conj ω)‖ ^ 2 / (1 - ‖b(conj ω)‖ ^ 2) ^ 2 -
    ((1 - ‖ω‖ ^ 2) ^ 2)⁻¹`. -/
theorem cowenDouglasCurvature_adjoint_forwardShift
    (b : Complex.HInftyBanachAlg (ball (0 : ℂ) 1)) (hb : b ∈ closedBall 0 1)
    (hnon : b ∉ extremePoints ℝ (closedBall 0 1)) {ω : ℂ} (hω : ω ∈ ball (0 : ℂ) 1) :
    ((forwardShift b hb hnon)†).cowenDouglasCurvature ω =
      ‖deriv (Complex.evalHInftyDisc b) (starRingEnd ℂ ω)‖ ^ 2 /
          (1 - ‖Complex.evalHInftyDisc b (starRingEnd ℂ ω)‖ ^ 2) ^ 2 -
        ((1 - ‖ω‖ ^ 2) ^ 2)⁻¹ := by
  rw [cowenDouglasCurvature_eq_of_isHolomorphicEigensection
    (isHolomorphicEigensection_reproducingKernel b hb hnon) hω]
  let φ : ℂ → ℂ := reflHInfty b
  let u₁ : ℂ → ℝ := fun z ↦ Real.log (‖conjBallFun (reproducingKernel b) z‖ ^ 2)
  let u₂ : ℂ → ℝ := fun z ↦ Real.log (1 - ‖φ z‖ ^ 2)
  let u₃ : ℂ → ℝ := fun z ↦ Real.log (1 - ‖z‖ ^ 2)
  have hω_lt : ‖ω‖ < 1 := mem_ball_zero_iff.mp hω
  have hφ_lt : ∀ z ∈ ball (0 : ℂ) 1, ‖φ z‖ < 1 := fun z hz ↦ by
    simpa [φ, reflHInfty] using Complex.norm_evalHInftyDisc_lt_one_of_not_mem_extremePoints hb hnon
      (mem_ball_zero_iff.mpr (by simpa using hz))
  have hu₂_cd : ContDiffAt ℝ 2 u₂ ω := by
    have hpos : 1 - ‖φ ω‖ ^ 2 ≠ 0 := by nlinarith [norm_nonneg (φ ω), hφ_lt ω hω]
    have hφC : ContDiffAt ℂ 2 φ ω :=
      ((differentiableOn_reflHInfty b).contDiffOn isOpen_ball).contDiffAt (isOpen_ball.mem_nhds hω)
    exact (Real.contDiffAt_log.mpr hpos).comp ω
      (contDiffAt_const.sub ((hφC.restrict_scalars ℝ).norm_sq ℂ))
  have hu₃_cd : ContDiffAt ℝ 2 u₃ ω := by
    have hpos : 1 - ‖ω‖ ^ 2 ≠ 0 := by nlinarith [norm_nonneg ω]
    exact (Real.contDiffAt_log.mpr hpos).comp ω
      (contDiffAt_const.sub ((contDiffAt_id (𝕜 := ℝ) (x := ω)).norm_sq ℂ))
  have hev : u₁ =ᶠ[𝓝 ω] u₂ - u₃ := by
    filter_upwards [isOpen_ball.mem_nhds hω] with z hz
    have h1 : 0 < 1 - ‖φ z‖ ^ 2 := by nlinarith [norm_nonneg (φ z), hφ_lt z hz]
    have h2 : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z, mem_ball_zero_iff.mp hz]
    change Real.log (‖conjBallFun (reproducingKernel b) z‖ ^ 2) =
      Real.log (1 - ‖φ z‖ ^ 2) - Real.log (1 - ‖z‖ ^ 2)
    have hnorm_eq :
        ‖conjBallFun (reproducingKernel b) z‖ ^ 2 = (1 - ‖φ z‖ ^ 2) / (1 - ‖z‖ ^ 2) := by
      rw [conjBallFun_of_mem _ hz, norm_reproducingKernel_sq hb]
      simp [φ, reflHInfty, conjBall]
    rw [hnorm_eq, Real.log_div h1.ne' h2.ne']
  have hu₁_cd : ContDiffAt ℝ 2 u₁ ω := (hu₂_cd.sub hu₃_cd).congr_of_eventuallyEq hev
  have hwirt : Complex.planarWirtingerDeriv
      (Complex.planarWirtingerDerivBar (fun z ↦ (u₁ z : ℂ))) ω =
      ((-(‖deriv φ ω‖ ^ 2 / (1 - ‖φ ω‖ ^ 2) ^ 2) + 1 / (1 - ‖ω‖ ^ 2) ^ 2 : ℝ) : ℂ) := by
    rw [Complex.planarWirtingerDeriv_planarWirtingerDerivBar_ofReal_eq_leviForm hu₁_cd,
      TauCeti.leviForm_congr_of_eventuallyEq hev]
    change TauCeti.leviForm (u₂ + fun x ↦ -u₃ x) ω 1 1 = _
    rw [TauCeti.leviForm_add hu₂_cd hu₃_cd.neg,
      show TauCeti.leviForm (fun x ↦ -u₃ x) ω = TauCeti.leviForm (-u₃) ω from rfl,
      TauCeti.leviForm_neg u₃ ω,
      LinearMap.add_apply, LinearMap.add_apply, LinearMap.neg_apply, LinearMap.neg_apply,
      ← Complex.planarWirtingerDeriv_planarWirtingerDerivBar_ofReal_eq_leviForm hu₂_cd,
      ← Complex.planarWirtingerDeriv_planarWirtingerDerivBar_ofReal_eq_leviForm hu₃_cd,
      Complex.planarWirtingerDeriv_planarWirtingerDerivBar_log_one_sub_norm_sq
        isOpen_ball (differentiableOn_reflHInfty b) hω (hφ_lt ω hω),
      Complex.planarWirtingerDeriv_planarWirtingerDerivBar_log_one_sub_norm_sq
        (φ := fun z : ℂ ↦ z) isOpen_ball differentiableOn_id hω (by simpa using hω_lt),
      (show deriv (fun z : ℂ ↦ z) ω = 1 from deriv_id ω), norm_one, one_pow]
    push_cast
    ring
  change -(Complex.planarWirtingerDeriv
    (Complex.planarWirtingerDerivBar (fun z ↦ (u₁ z : ℂ))) ω).re = _
  rw [hwirt, Complex.ofReal_re]
  simp only [φ, deriv_reflHInfty, reflHInfty, Complex.norm_conj, one_div]
  ring

/-- **Unitary classification of non-extreme forward shifts $S_b$.** For non-extreme
`b₁, b₂ ∈ closedBall 0 1`, `forwardShift b₁ hb₁ hnon₁` and `forwardShift b₂ hb₂ hnon₂` are
unitarily equivalent if and only if the Cowen–Douglas curvatures of their adjoints agree at every
`ω ∈ ball 0 1`. -/
theorem areUnitarilyEquivalent_forwardShift_iff
    {b₁ b₂ : Complex.HInftyBanachAlg (ball (0 : ℂ) 1)}
    (hb₁ : b₁ ∈ closedBall 0 1) (hnon₁ : b₁ ∉ extremePoints ℝ (closedBall 0 1))
    (hb₂ : b₂ ∈ closedBall 0 1) (hnon₂ : b₂ ∉ extremePoints ℝ (closedBall 0 1)) :
    (forwardShift b₁ hb₁ hnon₁).AreUnitarilyEquivalent (forwardShift b₂ hb₂ hnon₂) ↔
      ∀ ω ∈ ball (0 : ℂ) 1,
        ((forwardShift b₁ hb₁ hnon₁)†).cowenDouglasCurvature ω =
          ((forwardShift b₂ hb₂ hnon₂)†).cowenDouglasCurvature ω :=
  (areUnitarilyEquivalent_adjoint_iff
    (T₁ := forwardShift b₁ hb₁ hnon₁) (T₂ := forwardShift b₂ hb₂ hnon₂)).symm.trans
    (areUnitarilyEquivalent_iff_cowenDouglasCurvature_eq isOpen_ball
      ⟨⟨0, mem_ball_self zero_lt_one⟩, (convex_ball (0 : ℂ) 1).isPreconnected⟩
      (isCowenDouglas_adjoint_forwardShift b₁ hb₁ hnon₁)
      (isCowenDouglas_adjoint_forwardShift b₂ hb₂ hnon₂))

end CowenDouglasNonExtreme

end DeBrangesRovnyakSpace

end DeBrangesRovnyak

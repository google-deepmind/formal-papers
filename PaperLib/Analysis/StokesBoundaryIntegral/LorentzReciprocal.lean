/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.StokesBoundaryIntegral.LayerPotentials

import Mathlib.Analysis.InnerProductSpace.Trace
import TauCeti.Analysis.Calculus.SecondDerivative
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Lorentz Reciprocal Divergence Identity and Cauchy Stress Regularity

This module establishes the $C^1$ regularity of the Newtonian Cauchy stress tensor and the
Lorentz reciprocal flux vector field $W_k = \sum_j (\sigma_{jk}(u, p) v_j - \sigma_{jk}(v, q) u_j)$,
continuity of the boundary traction $\sigma(u, p)\,\nu_\Omega$ on $\partial\Omega$, and the
Lorentz reciprocal divergence identity $\mathrm{div}\,W = 0$ for classical homogeneous Stokes
solutions with $C^1$ pressures on an open set $U \subseteq \mathbb{R}^3$.

## Main declarations

* `TauCeti.PDE.contDiffOn_newtonianCauchyStress`.
* `TauCeti.PDE.continuousOn_newtonianCauchyTraction_frontier`.
* `TauCeti.PDE.contDiffOn_lorentzReciprocalFlux`.
* `TauCeti.PDE.pointwiseDiv_lorentzReciprocalFlux_eq_zero`.

## References

* J. Thomas Beale, Christina Jones, Jillian Reale, Svetlana Tlupova, *A Novel Regularization for
  Higher Accuracy in the Solution of 3D Stokes Flow*, arXiv:2108.13330 (2021) (source licensed
  under CC BY 4.0).
-/

public section

noncomputable section

namespace TauCeti.PDE

open Filter InnerProductSpace Laplacian MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal Gradient NNReal RealInnerProductSpace

private lemma hasFDerivAt_ofLp_apply
    {f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {x : EuclideanSpace ℝ (Fin 3)} (hf : DifferentiableAt ℝ f x) (j : Fin 3) :
    HasFDerivAt (fun y ↦ (f y).ofLp j)
      ((EuclideanSpace.proj j : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).comp (fderiv ℝ f x)) x :=
  (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt.comp x hf.hasFDerivAt

private lemma pointwiseDiv_euclideanThree
    (F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (x : EuclideanSpace ℝ (Fin 3)) :
    pointwiseDiv F x = ∑ k : Fin 3, (fderiv ℝ F x (EuclideanSpace.single k 1)).ofLp k := by
  rw [pointwiseDiv_apply, LinearMap.trace_eq_sum_inner _ (EuclideanSpace.basisFun (Fin 3) ℝ)]
  exact Finset.sum_congr rfl fun k _ ↦ by simp [EuclideanSpace.inner_single_left]

private lemma laplacian_euclideanThree_ofLp
    {u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {x : EuclideanSpace ℝ (Fin 3)} (hu : ContDiffAt ℝ 2 u x) (j : Fin 3) :
    (Δ u x).ofLp j = ∑ k : Fin 3,
      fderiv ℝ (fun y ↦ (fderiv ℝ u y (EuclideanSpace.single k 1)).ofLp j) x
        (EuclideanSpace.single k 1) := by
  have hfd : DifferentiableAt ℝ (fderiv ℝ u) x :=
    (hu.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply (EuclideanSpace.basisFun (Fin 3) ℝ) hfd]
  simp only [EuclideanSpace.basisFun_apply]
  change (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)
    (∑ k : Fin 3, fderiv ℝ (fun y ↦ fderiv ℝ u y (EuclideanSpace.single k 1)) x
      (EuclideanSpace.single k 1)) = _
  rw [map_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [(hasFDerivAt_ofLp_apply (hfd.clm_apply (differentiableAt_const _)) j).fderiv]; rfl

private lemma fderiv_newtonianCauchyStress_apply {μ : ℝ}
    {u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} {p : EuclideanSpace ℝ (Fin 3) → ℝ}
    {x : EuclideanSpace ℝ (Fin 3)} (hu : ContDiffAt ℝ 2 u x) (hp : ContDiffAt ℝ 1 p x)
    (j k : Fin 3) (v : EuclideanSpace ℝ (Fin 3)) :
    fderiv ℝ (fun y ↦ newtonianCauchyStress μ u p y j k) x v =
      -fderiv ℝ p x v * (if j = k then 1 else 0) +
        μ * (fderiv ℝ (fun y ↦ (fderiv ℝ u y (EuclideanSpace.single k 1)).ofLp j) x v +
          fderiv ℝ (fun y ↦ (fderiv ℝ u y (EuclideanSpace.single j 1)).ofLp k) x v) := by
  have hfd : DifferentiableAt ℝ (fderiv ℝ u) x :=
    (hu.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  have hd1 := ((hp.differentiableAt one_ne_zero).hasFDerivAt.mul_const
    (if j = k then (1 : ℝ) else 0)).fun_neg
  have hd2a := hasFDerivAt_ofLp_apply
    (hfd.clm_apply (differentiableAt_const (EuclideanSpace.single k (1 : ℝ)))) j
  have hd2b := hasFDerivAt_ofLp_apply
    (hfd.clm_apply (differentiableAt_const (EuclideanSpace.single j (1 : ℝ)))) k
  have hfn : (fun y ↦ newtonianCauchyStress μ u p y j k) = fun y ↦
      -(p y * (if j = k then 1 else 0)) +
        (μ • fun w ↦ (fderiv ℝ u w (EuclideanSpace.single k 1)).ofLp j +
          (fderiv ℝ u w (EuclideanSpace.single j 1)).ofLp k) y :=
    funext fun y ↦ by rw [newtonianCauchyStress_def]; simp only [Pi.smul_apply, smul_eq_mul]; ring
  rw [hfn, (hd1.fun_add ((hd2a.fun_add hd2b).const_smul μ)).fderiv, ← hd2a.fderiv, ← hd2b.fderiv]
  simp only [add_apply, smul_apply, neg_apply, smul_eq_mul]; ring

/-- Componentwise $C^1$ regularity of the Newtonian Cauchy stress tensor $\sigma_{jk}(u, p)$
when $u \in C^2(U)$ and $p \in C^1(U)$ on an open set $U \subseteq \mathbb{R}^3$. -/
theorem contDiffOn_newtonianCauchyStress {U : Set (EuclideanSpace ℝ (Fin 3))} (hU : IsOpen U)
    (μ : ℝ) {u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {p : EuclideanSpace ℝ (Fin 3) → ℝ} (hu : ContDiffOn ℝ 2 u U) (hp : ContDiffOn ℝ 1 p U)
    (j k : Fin 3) : ContDiffOn ℝ 1 (fun y ↦ newtonianCauchyStress μ u p y j k) U := by
  have hu_fd : ContDiffOn ℝ 1 (fderiv ℝ u) U := hu.fderiv_of_isOpen hU (by norm_num)
  have hd : ∀ m l : Fin 3,
      ContDiffOn ℝ 1 (fun y ↦ (fderiv ℝ u y (EuclideanSpace.single l 1)).ofLp m) U := fun m l ↦
    (EuclideanSpace.proj m : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff.comp_contDiffOn
      (hu_fd.clm_apply contDiffOn_const)
  rw [show (fun y ↦ newtonianCauchyStress μ u p y j k) = fun y ↦
      -p y * (if j = k then 1 else 0) +
        μ * ((fderiv ℝ u y (EuclideanSpace.single k 1)).ofLp j +
          (fderiv ℝ u y (EuclideanSpace.single j 1)).ofLp k) from
    funext fun y ↦ newtonianCauchyStress_def μ u p y j k]
  exact (hp.neg.mul contDiffOn_const).add (contDiffOn_const.mul ((hd j k).add (hd k j)))

/-- Continuity of the boundary Cauchy traction $\sigma(u, p)\,\nu_\Omega$ along $\partial\Omega$
for a bounded $C^{2,0}$ domain $\Omega \subset \mathbb{R}^3$. -/
theorem continuousOn_newtonianCauchyTraction_frontier
    {Ω U : Set (EuclideanSpace ℝ (Fin 3))} (hΩ : IsBoundedCkHolderDomain 2 0 Ω)
    (hU : IsOpen U) (hU_sub : frontier Ω ⊆ U) (μ : ℝ)
    {u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {p : EuclideanSpace ℝ (Fin 3) → ℝ} (hu : ContDiffOn ℝ 2 u U) (hp : ContDiffOn ℝ 1 p U) :
    ContinuousOn (newtonianCauchyTraction μ u p (domainOutwardUnitNormal Ω)) (frontier Ω) := by
  have hterm : ∀ i k : Fin 3,
      ContinuousOn (fun x ↦ newtonianCauchyStress μ u p x i k *
        (domainOutwardUnitNormal Ω x).ofLp k) (frontier Ω) := fun i k ↦
    ((contDiffOn_newtonianCauchyStress hU μ hu hp i k).continuousOn.mono hU_sub).mul
      ((EuclideanSpace.proj k : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).continuous.comp_continuousOn
        hΩ.continuousOn_domainOutwardUnitNormal)
  refine (WithLp.linearEquiv 2 ℝ
    (Fin 3 → ℝ)).symm.toContinuousLinearMap.continuous.comp_continuousOn
    (continuousOn_pi.mpr fun i ↦ ?_)
  simp only [newtonianCauchyTraction_ofLp_apply, Fin.sum_univ_three]
  exact ((hterm i 0).add (hterm i 1)).add (hterm i 2)

/-- $C^1$ regularity of the Lorentz reciprocal flux on an open set $U \subseteq \mathbb{R}^3$
for $u, v \in C^2(U)$ and $p, q \in C^1(U)$. -/
theorem contDiffOn_lorentzReciprocalFlux {U : Set (EuclideanSpace ℝ (Fin 3))} (hU : IsOpen U)
    (μ : ℝ) {u v : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {p q : EuclideanSpace ℝ (Fin 3) → ℝ} (hu : ContDiffOn ℝ 2 u U) (hv : ContDiffOn ℝ 2 v U)
    (hp : ContDiffOn ℝ 1 p U) (hq : ContDiffOn ℝ 1 q U) :
    ContDiffOn ℝ 1 (lorentzReciprocalFlux μ u v p q) U := by
  refine ((WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm.toContinuousLinearMap.contDiff
    (𝕜 := ℝ)).comp_contDiffOn ?_
  rw [contDiffOn_pi]; intro k
  simp only [lorentzReciprocalFlux_ofLp_apply]
  refine ContDiffOn.sum fun j _ ↦ ?_
  exact ((contDiffOn_newtonianCauchyStress hU μ hu hp j k).mul
    ((EuclideanSpace.proj j : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff.comp_contDiffOn
      (hv.of_le (by norm_num)))).sub
    ((contDiffOn_newtonianCauchyStress hU μ hv hq j k).mul
      ((EuclideanSpace.proj j : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff.comp_contDiffOn
        (hu.of_le (by norm_num))))

private lemma sum_fderiv_newtonianCauchyStress_eq_zero
    {U : Set (EuclideanSpace ℝ (Fin 3))} (hU : IsOpen U)
    {μ : ℝ} {u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {p : EuclideanSpace ℝ (Fin 3) → ℝ} (hu : IsHomogeneousStokesOn U μ u p)
    (hp : ContDiffOn ℝ 1 p U) {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ U) (j : Fin 3) :
    ∑ k : Fin 3, fderiv ℝ (fun y ↦ newtonianCauchyStress μ u p y j k) x
      (EuclideanSpace.single k 1) = 0 := by
  have hu' : IsClassicalStokesSolutionOn U μ 0 u p := isHomogeneousStokesOn_iff.mp hu
  have hu_cd2 : ContDiffAt ℝ 2 u x := hu'.contDiffOn_vel.contDiffAt (hU.mem_nhds hx)
  have hfd : DifferentiableAt ℝ (fderiv ℝ u) x :=
    (hu_cd2.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  simp_rw [fderiv_newtonianCauchyStress_apply hu_cd2 (hp.contDiffAt (hU.mem_nhds hx)) j]
  have hp_sum : ∑ k : Fin 3, -fderiv ℝ p x (EuclideanSpace.single k 1) * (if j = k then 1 else 0) =
      -(∇ p x).ofLp j := by
    rw [Finset.sum_eq_single j]
    · simp only [↓reduceIte, mul_one, ← inner_gradient_left, EuclideanSpace.inner_single_right,
        RCLike.conj_to_real, one_mul]
    · intro k _ hk; simp [hk.symm]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  have hdiv_grad : ∑ k : Fin 3,
      fderiv ℝ (fun y ↦ (fderiv ℝ u y (EuclideanSpace.single j 1)).ofLp k) x
        (EuclideanSpace.single k 1) = 0 := by
    let L : Fin 3 → EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := fun k ↦
      (EuclideanSpace.proj k : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).comp
        (fderiv ℝ (fun y ↦ fderiv ℝ u y (EuclideanSpace.single k 1)) x)
    have hcomm : ∀ k : Fin 3,
        fderiv ℝ (fun y ↦ (fderiv ℝ u y (EuclideanSpace.single j 1)).ofLp k) x
          (EuclideanSpace.single k 1) = L k (EuclideanSpace.single j 1) := fun k ↦ by
      rw [(hasFDerivAt_ofLp_apply
        (hfd.clm_apply (differentiableAt_const (EuclideanSpace.single j (1 : ℝ)))) k).fderiv,
        ContinuousLinearMap.comp_apply]
      exact congrArg (EuclideanSpace.proj k : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)
        (TauCeti.fderiv_fderiv_apply_comm hu_cd2 (by simp)
          (EuclideanSpace.single j 1) (EuclideanSpace.single k 1))
    simp_rw [hcomm]
    have hsum_fd : HasFDerivAt (fun y ↦ ∑ k : Fin 3,
        (fderiv ℝ u y (EuclideanSpace.single k 1)).ofLp k) (∑ k : Fin 3, L k) x :=
      HasFDerivAt.fun_sum fun k _ ↦
        hasFDerivAt_ofLp_apply (hfd.clm_apply (differentiableAt_const _)) k
    have hdiv_ev : (fun y ↦ ∑ k : Fin 3, (fderiv ℝ u y (EuclideanSpace.single k 1)).ofLp k) =ᶠ[𝓝 x]
        0 := by
      filter_upwards [hU.mem_nhds hx] with y hy
      rw [← pointwiseDiv_euclideanThree, hu'.pointwiseDiv_eq_zero hy, Pi.zero_apply]
    have hfd0 : ∑ k : Fin 3, L k = 0 := by rw [← hsum_fd.fderiv, hdiv_ev.fderiv_eq]; simp
    rw [← sum_apply, hfd0, zero_apply]
  have hmom : -(∇ p x).ofLp j + μ * (Δ u x).ofLp j = 0 := by
    have hres := congrArg (fun w : EuclideanSpace ℝ (Fin 3) ↦ w.ofLp j) (hu'.stokesResidual_eq hx)
    simp only [stokesResidual_def, PiLp.add_apply, PiLp.neg_apply, PiLp.smul_apply,
      Pi.zero_apply, PiLp.zero_apply, smul_eq_mul] at hres; linarith
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hp_sum,
    ← laplacian_euclideanThree_ofLp hu_cd2 j, hdiv_grad, add_zero]; exact hmom

/-- **Lorentz reciprocal divergence identity.** On an open set $U \subseteq \mathbb{R}^3$, if
$(u, p)$ and $(v, q)$ are classical homogeneous Stokes solutions with viscosity $\mu$ and $C^1$
pressures on $U$, then the Lorentz reciprocal flux is divergence-free at every $x \in U$:
$$\mathrm{div}\,W(x) = 0.$$ -/
theorem pointwiseDiv_lorentzReciprocalFlux_eq_zero
    {U : Set (EuclideanSpace ℝ (Fin 3))} (hU : IsOpen U)
    {μ : ℝ} {u v : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {p q : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hu : IsHomogeneousStokesOn U μ u p) (hv : IsHomogeneousStokesOn U μ v q)
    (hp : ContDiffOn ℝ 1 p U) (hq : ContDiffOn ℝ 1 q U)
    {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ U) :
    pointwiseDiv (lorentzReciprocalFlux μ u v p q) x = 0 := by
  have hu' := isHomogeneousStokesOn_iff.mp hu
  have hv' := isHomogeneousStokesOn_iff.mp hv
  have hu_diff : DifferentiableAt ℝ u x :=
    ((hu'.contDiffOn_vel.contDiffAt (hU.mem_nhds hx)).of_le le_rfl).differentiableAt (by norm_num)
  have hv_diff : DifferentiableAt ℝ v x :=
    ((hv'.contDiffOn_vel.contDiffAt (hU.mem_nhds hx)).of_le le_rfl).differentiableAt (by norm_num)
  have hW_diff : DifferentiableAt ℝ (lorentzReciprocalFlux μ u v p q) x :=
    ((contDiffOn_lorentzReciprocalFlux hU μ hu'.contDiffOn_vel hv'.contDiffOn_vel hp hq).contDiffAt
      (hU.mem_nhds hx)).differentiableAt one_ne_zero
  have hσu_diff : ∀ j k : Fin 3, DifferentiableAt ℝ (fun y ↦ newtonianCauchyStress μ u p y j k) x :=
    fun j k ↦ ((contDiffOn_newtonianCauchyStress hU μ hu'.contDiffOn_vel hp j k).contDiffAt
      (hU.mem_nhds hx)).differentiableAt one_ne_zero
  have hσv_diff : ∀ j k : Fin 3, DifferentiableAt ℝ (fun y ↦ newtonianCauchyStress μ v q y j k) x :=
    fun j k ↦ ((contDiffOn_newtonianCauchyStress hU μ hv'.contDiffOn_vel hq j k).contDiffAt
      (hU.mem_nhds hx)).differentiableAt one_ne_zero
  have hterm_fd : ∀ k j : Fin 3,
      fderiv ℝ (fun y ↦ newtonianCauchyStress μ u p y j k * (v y).ofLp j -
        newtonianCauchyStress μ v q y j k * (u y).ofLp j) x (EuclideanSpace.single k 1) =
      fderiv ℝ (fun y ↦ newtonianCauchyStress μ u p y j k) x (EuclideanSpace.single k 1) *
          (v x).ofLp j +
        newtonianCauchyStress μ u p x j k * (fderiv ℝ v x (EuclideanSpace.single k 1)).ofLp j -
      (fderiv ℝ (fun y ↦ newtonianCauchyStress μ v q y j k) x (EuclideanSpace.single k 1) *
          (u x).ofLp j +
        newtonianCauchyStress μ v q x j k * (fderiv ℝ u x (EuclideanSpace.single k 1)).ofLp j) := by
    intro k j
    have hsub := ((hσu_diff j k).hasFDerivAt.fun_mul (hasFDerivAt_ofLp_apply hv_diff j)).fun_sub
      ((hσv_diff j k).hasFDerivAt.fun_mul (hasFDerivAt_ofLp_apply hu_diff j))
    simpa [smul_eq_mul, mul_comm, add_comm] using
      congrArg (fun L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ ↦ L (EuclideanSpace.single k 1))
        hsub.fderiv
  have hcomp_fd : ∀ k : Fin 3,
      (fderiv ℝ (lorentzReciprocalFlux μ u v p q) x (EuclideanSpace.single k 1)).ofLp k =
      ∑ j : Fin 3, fderiv ℝ (fun y ↦ newtonianCauchyStress μ u p y j k * (v y).ofLp j -
        newtonianCauchyStress μ v q y j k * (u y).ofLp j) x (EuclideanSpace.single k 1) := by
    intro k
    have hfn_k : (fun y ↦ (lorentzReciprocalFlux μ u v p q y).ofLp k) = fun y ↦ ∑ j : Fin 3,
        (newtonianCauchyStress μ u p y j k * (v y).ofLp j -
          newtonianCauchyStress μ v q y j k * (u y).ofLp j) := by
      funext y; exact lorentzReciprocalFlux_ofLp_apply μ u v p q y k
    have hsum : HasFDerivAt (fun y ↦ (lorentzReciprocalFlux μ u v p q y).ofLp k)
        (∑ j : Fin 3, fderiv ℝ (fun y ↦ newtonianCauchyStress μ u p y j k * (v y).ofLp j -
          newtonianCauchyStress μ v q y j k * (u y).ofLp j) x) x := by
      rw [hfn_k]
      exact HasFDerivAt.fun_sum fun j _ ↦
        (((hσu_diff j k).fun_mul (hasFDerivAt_ofLp_apply hv_diff j).differentiableAt).fun_sub
          ((hσv_diff j k).fun_mul (hasFDerivAt_ofLp_apply hu_diff j).differentiableAt)).hasFDerivAt
    simpa using congrArg (fun M : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ ↦
      M (EuclideanSpace.single k 1)) ((hasFDerivAt_ofLp_apply hW_diff k).unique hsum)
  rw [pointwiseDiv_euclideanThree]; simp_rw [hcomp_fd, hterm_fd]; rw [Finset.sum_comm]
  have hsum_j : ∀ j : Fin 3,
      ∑ k : Fin 3,
        (fderiv ℝ (fun y ↦ newtonianCauchyStress μ u p y j k) x (EuclideanSpace.single k 1) *
            (v x).ofLp j +
          newtonianCauchyStress μ u p x j k * (fderiv ℝ v x (EuclideanSpace.single k 1)).ofLp j -
        (fderiv ℝ (fun y ↦ newtonianCauchyStress μ v q y j k) x (EuclideanSpace.single k 1) *
            (u x).ofLp j +
          newtonianCauchyStress μ v q x j k * (fderiv ℝ u x (EuclideanSpace.single k 1)).ofLp j)) =
      ∑ k : Fin 3,
        (newtonianCauchyStress μ u p x j k * (fderiv ℝ v x (EuclideanSpace.single k 1)).ofLp j -
          newtonianCauchyStress μ v q x j k *
            (fderiv ℝ u x (EuclideanSpace.single k 1)).ofLp j) := by
    intro j
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul,
      sum_fderiv_newtonianCauchyStress_eq_zero hU hu hp hx j,
      sum_fderiv_newtonianCauchyStress_eq_zero hU hv hq hx j, zero_mul, zero_add]
  simp_rw [hsum_j]
  have hdiv_u : ∑ k : Fin 3, (fderiv ℝ u x (EuclideanSpace.single k 1)).ofLp k = 0 := by
    rw [← pointwiseDiv_euclideanThree, hu'.pointwiseDiv_eq_zero hx]
  have hdiv_v : ∑ k : Fin 3, (fderiv ℝ v x (EuclideanSpace.single k 1)).ofLp k = 0 := by
    rw [← pointwiseDiv_euclideanThree, hv'.pointwiseDiv_eq_zero hx]
  simp only [newtonianCauchyStress_def, Fin.sum_univ_three, ite_true, Fin.reduceEq, ite_false,
    mul_one, mul_zero] at hdiv_u hdiv_v ⊢
  linear_combination -p x * hdiv_v + q x * hdiv_u

end TauCeti.PDE
end

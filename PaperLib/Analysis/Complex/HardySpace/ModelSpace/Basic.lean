/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.HardySpace.CanonicalFactorization

/-!
# Hardy Model Spaces and Reproducing Kernels

This module defines Hardy model spaces
$K_\theta \coloneqq \mathrm{ran}(T_\theta)^\perp \subseteq H^2(\mathbb{T})$
and their reproducing kernels $k_w^\theta \coloneqq P_\theta k_w$, establishing their basic
geometry, orthogonal projections, triviality criterion, monomial model spaces, and sharp Szegő
pointwise evaluation bounds.

## Main declarations

- `HardyModelSpace.hardyModelSpace`: the model space
  $K_\theta \coloneqq \mathrm{ran}(T_\theta)^\perp$.
- `HardyModelSpace.modelReproducingKernel`: the reproducing kernel
  $k_w^\theta \coloneqq P_\theta k_w$.
- `HardyModelSpace.mem_hardyModelSpace_iff_toeplitz_star_eq_zero`,
  `HardyModelSpace.orthogonal_hardyModelSpace_of_isInnerMultiplier`,
  `HardyModelSpace.starProjection_hardyModelSpace_of_isInnerMultiplier`,
  `HardyModelSpace.hardyModelSpace_eq_bot_iff_exists_circle_smul_one`.
- `HardyModelSpace.hardyModelSpace_fourierLp_natCast`,
  `HardyModelSpace.finrank_hardyModelSpace_fourierLp_natCast`.
- `HardyModelSpace.inner_modelReproducingKernel`,
  `HardyModelSpace.coe_modelReproducingKernel_of_isInnerMultiplier`,
  `HardyModelSpace.diskFunction_modelReproducingKernel_of_isInnerMultiplier`,
  `HardyModelSpace.norm_modelReproducingKernel_sq_of_isInnerMultiplier`,
  `HardyModelSpace.norm_diskFunction_le_of_mem_hardyModelSpace`.

## References

* Rana Badreddine, *Traveling waves & finite gap potentials for the Calogero-Sutherland
  Derivative nonlinear Schr\"odinger equation*, arXiv:2307.01592 (2023) (source licensed under
  CC BY 4.0).
-/

public section
noncomputable section

open MeasureTheory Filter Metric
open scoped ENNReal InnerProductSpace ComplexConjugate Topology

namespace HardyModelSpace

open TauCeti

private abbrev μT : Measure UnitAddCircle := AddCircle.haarAddCircle (T := 1)

private abbrev L2T := Lp ℂ 2 μT

private abbrev LinfT := Lp ℂ ∞ μT

private lemma diskFunction_hardyBasis_zero (w : ℂ) :
    (hardyBasis 0).diskFunction w = 1 := by
  simp [HardySpace.diskFunction_hardyBasis]

private lemma reproducingKernel_zero_eq_hardyBasis_zero :
    HardySpace.reproducingKernel ⟨0, Metric.mem_ball_self zero_lt_one⟩ = hardyBasis 0 := by
  apply hardyBasis.repr.injective
  ext n
  rw [HardySpace.hardyBasis_repr_reproducingKernel, map_zero, HilbertBasis.repr_self,
    lp.coeFn_single, Pi.single_apply]
  rcases n with _ | k <;> simp

private lemma inner_hardyBasis_zero_hardyShift (f : HardySpace) :
    ⟪hardyBasis 0, hardyShift f⟫_ℂ = 0 := by
  rw [← HilbertBasis.repr_apply_apply, hardyBasis_repr, coe_hardyShift_apply,
    fourierCoeff_fourierLp_smul, Nat.cast_zero, zero_sub]
  exact (mem_hardySubmodule_iff (f : L2T)).mp f.property (-1) (by omega)

private lemma hardyBasis_repr_norm_sq_tsum (f : HardySpace) :
    ‖f‖ ^ 2 = ∑' n : ℕ, ‖hardyBasis.repr f n‖ ^ 2 := by
  have h := lp.norm_rpow_eq_tsum (p := 2) (by norm_num) (hardyBasis.repr f)
  rw [ENNReal.toReal_ofNat, Real.rpow_two, LinearIsometryEquiv.norm_map] at h
  simpa only [Real.rpow_two] using h

private lemma summable_hardyBasis_repr_norm_sq (f : HardySpace) :
    Summable (fun n : ℕ ↦ ‖hardyBasis.repr f n‖ ^ 2) := by
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
    (lp.memℓp (hardyBasis.repr f)).summable (by norm_num)

private lemma diskFunction_sub {x y : HardySpace} {w : ℂ} (hw : ‖w‖ < 1) :
    (x - y).diskFunction w = x.diskFunction w - y.diskFunction w := by
  rw [sub_eq_add_neg, ← neg_one_smul ℂ y, HardySpace.diskFunction_add _ _ hw,
    HardySpace.diskFunction_smul, neg_one_mul, sub_eq_add_neg]

/-! ### Hardy Model Spaces and Their Reproducing Kernels -/

section ModelSpaceAndKernel

/-- The *Hardy model space*
$K_\theta \coloneqq \mathrm{ran}(T_\theta)^\perp \subseteq H^2(\mathbb{T})$
associated to an essentially bounded symbol $\theta \in L^\infty(\mathbb{T})$. -/
@[expose]
def hardyModelSpace (θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) : Submodule ℂ HardySpace :=
  (toeplitz θ).rangeᗮ

/-- Definitional formula for `HardyModelSpace.hardyModelSpace`. -/
theorem hardyModelSpace_def (θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) :
    hardyModelSpace θ = (toeplitz θ).rangeᗮ := (rfl)

/-- Every Hardy model space $K_\theta$ is a closed subspace of `TauCeti.HardySpace`. -/
theorem isClosed_hardyModelSpace (θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) :
    IsClosed (hardyModelSpace θ : Set HardySpace) :=
  Submodule.isClosed_orthogonal _

/-- Every Hardy model space $K_\theta$ is a complete Hilbert space. -/
instance instCompleteSpaceHardyModelSpace (θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) :
    CompleteSpace (hardyModelSpace θ) :=
  (isClosed_hardyModelSpace θ).completeSpace_coe

/-- Membership in $K_\theta$ means orthogonality to $\mathrm{ran}(T_\theta)$. -/
@[simp, grind =]
theorem mem_hardyModelSpace_iff {θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))}
    {f : HardySpace} :
    f ∈ hardyModelSpace θ ↔ ∀ g : HardySpace, ⟪toeplitz θ g, f⟫_ℂ = 0 := by
  rw [hardyModelSpace_def, Submodule.mem_orthogonal]
  exact ⟨fun h g ↦ h _ ⟨g, rfl⟩, fun h _ ⟨g, hg⟩ ↦ hg ▸ h g⟩

/-- $f \in K_\theta$ if and only if $T_{\bar{\theta}} f = 0$. -/
theorem mem_hardyModelSpace_iff_toeplitz_star_eq_zero
    (θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) (f : HardySpace) :
    f ∈ hardyModelSpace θ ↔ toeplitz (star θ) f = 0 := by
  rw [mem_hardyModelSpace_iff]
  constructor
  · intro h
    exact ext_inner_left ℂ fun g ↦ by
      rw [← adjoint_toeplitz, ContinuousLinearMap.adjoint_inner_right, h g, inner_zero_right]
  · intro h g
    rw [← ContinuousLinearMap.adjoint_inner_right, adjoint_toeplitz, h, inner_zero_right]

/-- $K_\theta = \ker(T_{\bar{\theta}})$. -/
theorem hardyModelSpace_eq_ker_toeplitz_star
    (θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) :
    hardyModelSpace θ =
      LinearMap.ker ((toeplitz (star θ) : HardySpace →L[ℂ] HardySpace) :
        HardySpace →ₗ[ℂ] HardySpace) :=
  Submodule.ext fun f ↦ by
    rw [mem_hardyModelSpace_iff_toeplitz_star_eq_zero]
    rfl

/-- $f \in K_\theta$ if and only if $\bar{\theta} f \in H^2(\mathbb{T})^\perp$. -/
theorem mem_hardyModelSpace_iff_star_smul_mem_orthogonal
    (θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) (f : HardySpace) :
    f ∈ hardyModelSpace θ ↔
      (star θ • (f : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) :
        Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) ∈ hardySubmoduleᗮ := by
  rw [mem_hardyModelSpace_iff_toeplitz_star_eq_zero, toeplitz_apply_eq_zero_iff]

/-- Scaling $\theta$ by a unimodular constant $u \in S^1$ does not change $K_\theta$. -/
@[simp]
theorem hardyModelSpace_smul_circle (u : Circle)
    (θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) :
    hardyModelSpace ((u : ℂ) • θ) = hardyModelSpace θ :=
  Submodule.ext fun f ↦ by
    simp only [mem_hardyModelSpace_iff, map_smul]
    refine forall_congr' fun g ↦ ?_
    rw [smul_apply, inner_smul_left, mul_eq_zero, map_eq_zero,
      or_iff_right (Circle.coe_ne_zero u)]

/-- The model space of $1$ is trivial: $K_1 = \{0\}$. -/
@[simp]
theorem hardyModelSpace_one :
    hardyModelSpace (1 : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) = ⊥ :=
  Submodule.ext fun f ↦ by
    rw [mem_hardyModelSpace_iff_toeplitz_star_eq_zero, star_one,
      show (1 : LinfT) = algebraMap ℂ LinfT 1 from (map_one (algebraMap ℂ LinfT)).symm,
      toeplitz_algebraMap, one_smul, ContinuousLinearMap.id_apply, Submodule.mem_bot]

/-- The model space of $0$ is all of $H^2(\mathbb{T})$: $K_0 = \top$. -/
@[simp]
theorem hardyModelSpace_zero :
    hardyModelSpace (0 : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) = ⊤ :=
  Submodule.ext fun f ↦ by simp [mem_hardyModelSpace_iff]

/-- For an inner multiplier $\theta$, $K_\theta^\perp = \mathrm{ran}(T_\theta)$. -/
theorem orthogonal_hardyModelSpace_of_isInnerMultiplier
    {θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} (hθ : IsInnerMultiplier θ) :
    (hardyModelSpace θ)ᗮ = (toeplitz θ).range := by
  have : CompleteSpace ((toeplitz θ).range) :=
    (isClosed_range_toeplitz_of_isInnerMultiplier hθ).completeSpace_coe
  exact Submodule.orthogonal_orthogonal _

/-- For an inner multiplier $\theta$,
$H^2(\mathbb{T}) = \mathrm{ran}(T_\theta) \oplus K_\theta$. -/
theorem isCompl_range_toeplitz_hardyModelSpace
    {θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} (hθ : IsInnerMultiplier θ) :
    IsCompl (toeplitz θ).range (hardyModelSpace θ) := by
  have : CompleteSpace ((toeplitz θ).range) :=
    (isClosed_range_toeplitz_of_isInnerMultiplier hθ).completeSpace_coe
  exact (toeplitz θ).range.isCompl_orthogonal

/-- Left-inverse identity $T_{\bar{\theta}} T_\theta = I$ for an inner multiplier $\theta$. -/
theorem toeplitz_star_comp_toeplitz_of_isInnerMultiplier
    {θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} (hθ : IsInnerMultiplier θ) :
    toeplitz (star θ) ∘L toeplitz θ = ContinuousLinearMap.id ℂ HardySpace :=
  ContinuousLinearMap.ext fun f ↦ ext_inner_left ℂ fun g ↦ by
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, ← adjoint_toeplitz,
      ContinuousLinearMap.adjoint_inner_right]
    exact (LinearIsometry.mk (toeplitz θ).toLinearMap
      (norm_toeplitz_apply_eq_of_isInnerMultiplier hθ)).inner_map_map g f

/-- Projection onto $\mathrm{ran}(T_\theta)$ equals $T_\theta T_{\bar{\theta}}$ for inner
$\theta$. -/
theorem starProjection_range_toeplitz_of_isInnerMultiplier
    {θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} (hθ : IsInnerMultiplier θ)
    [CompleteSpace (toeplitz θ).range] :
    (toeplitz θ).range.starProjection = toeplitz θ ∘L toeplitz (star θ) := by
  refine ContinuousLinearMap.ext fun f ↦ ?_
  have hv : toeplitz θ (toeplitz (star θ) f) ∈ (toeplitz θ).range := ⟨toeplitz (star θ) f, rfl⟩
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero hv ?_
  rintro _ ⟨g, rfl⟩
  rw [inner_sub_left, ContinuousLinearMap.comp_apply]
  have hinner := (LinearIsometry.mk (toeplitz θ).toLinearMap
    (norm_toeplitz_apply_eq_of_isInnerMultiplier hθ)).inner_map_map (toeplitz (star θ) f) g
  change ⟪toeplitz θ (toeplitz (star θ) f), ((toeplitz θ : HardySpace →ₗ[ℂ] HardySpace) g)⟫_ℂ =
    ⟪toeplitz (star θ) f, g⟫_ℂ at hinner
  rw [hinner, ← adjoint_toeplitz, ContinuousLinearMap.adjoint_inner_left]
  exact sub_self _

/-- Orthogonal projection onto $K_\theta$ equals $I - T_\theta T_{\bar{\theta}}$ for
inner $\theta$. -/
theorem starProjection_hardyModelSpace_of_isInnerMultiplier
    {θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} (hθ : IsInnerMultiplier θ) :
    (hardyModelSpace θ).starProjection =
      ContinuousLinearMap.id ℂ HardySpace - toeplitz θ ∘L toeplitz (star θ) := by
  refine ContinuousLinearMap.ext fun f ↦ Submodule.eq_starProjection_of_mem_of_inner_eq_zero ?_ ?_
  · rw [mem_hardyModelSpace_iff]
    intro g
    rw [sub_apply, ContinuousLinearMap.id_apply, ContinuousLinearMap.comp_apply, inner_sub_right]
    have hinner := (LinearIsometry.mk (toeplitz θ).toLinearMap
      (norm_toeplitz_apply_eq_of_isInnerMultiplier hθ)).inner_map_map g (toeplitz (star θ) f)
    change ⟪toeplitz θ g, toeplitz θ (toeplitz (star θ) f)⟫_ℂ =
      ⟪g, toeplitz (star θ) f⟫_ℂ at hinner
    rw [hinner, ← adjoint_toeplitz, ContinuousLinearMap.adjoint_inner_right, sub_self]
  · intro w hw
    rw [sub_apply, ContinuousLinearMap.id_apply, ContinuousLinearMap.comp_apply, sub_sub_cancel]
    exact (mem_hardyModelSpace_iff.mp hw) (toeplitz (star θ) f)

/-- An inner multiplier has $K_\theta = \{0\}$ iff $\theta = u \cdot 1$ for some $u \in S^1$. -/
theorem hardyModelSpace_eq_bot_iff_exists_circle_smul_one
    {θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} (hθ : IsInnerMultiplier θ) :
    hardyModelSpace θ = ⊥ ↔ ∃ u : Circle, θ = (u : ℂ) • 1 := by
  constructor
  · intro hbot
    have hrange : (toeplitz θ).range = ⊤ := by
      rw [← orthogonal_hardyModelSpace_of_isInnerMultiplier hθ, hbot,
        Submodule.bot_orthogonal_eq_top]
    obtain ⟨g, hg⟩ := (LinearMap.mem_range).mp (hrange ▸ Submodule.mem_top)
    change toeplitz θ g = hardyBasis 0 at hg
    have hgnorm : ‖g‖ = 1 := by
      rw [← norm_toeplitz_apply_eq_of_isInnerMultiplier hθ g, hg,
        hardyBasis.orthonormal.norm_eq_one]
    have hmul : (toeplitz θ (hardyBasis 0)).diskFunction 0 * g.diskFunction 0 = 1 := by
      rw [← diskFunction_toeplitz_apply hθ.mem_hardyMultiplierAlgebra g (by norm_num),
        hg, diskFunction_hardyBasis_zero]
    have hFθ_le : ‖(toeplitz θ (hardyBasis 0)).diskFunction 0‖ ≤ 1 := by
      have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := Metric.mem_ball_self zero_lt_one
      simpa [hθ.norm_eq_one] using
        norm_diskFunction_toeplitz_hardyBasis_zero_le hθ.mem_hardyMultiplierAlgebra h0
    have hFg_le : ‖g.diskFunction 0‖ ≤ 1 := by
      simpa only [norm_zero, sq, mul_zero, sub_zero, Real.sqrt_one, div_one, hgnorm] using
        g.norm_diskFunction_le (w := 0) (by norm_num)
    have hFg_norm : ‖g.diskFunction 0‖ = 1 := by
      have h1 : (1 : ℝ) = ‖(toeplitz θ (hardyBasis 0)).diskFunction 0‖ * ‖g.diskFunction 0‖ := by
        simpa only [norm_one, norm_mul] using congrArg norm hmul.symm
      nlinarith [norm_nonneg (g.diskFunction 0),
        norm_nonneg ((toeplitz θ (hardyBasis 0)).diskFunction 0)]
    have hc0 : ‖hardyBasis.repr g 0‖ = 1 := by
      have hg0 : g.diskFunction 0 = hardyBasis.repr g 0 := by
        rw [← HardySpace.inner_reproducingKernel ⟨0, Metric.mem_ball_self zero_lt_one⟩ g,
          reproducingKernel_zero_eq_hardyBasis_zero]
        exact (HilbertBasis.repr_apply_apply hardyBasis g 0).symm
      rwa [hg0] at hFg_norm
    have hsum : ∑' n : ℕ, ‖hardyBasis.repr g n‖ ^ 2 = 1 := by
      rw [← hardyBasis_repr_norm_sq_tsum g, hgnorm, one_pow]
    have hg_eq : g = hardyBasis.repr g 0 • hardyBasis 0 := by
      apply hardyBasis.repr.injective
      ext n
      rcases n with _ | k
      · simp [HilbertBasis.repr_self]
      · have h0_le : ‖hardyBasis.repr g (k + 1)‖ ^ 2 ≤ 0 := by
          have hs := summable_hardyBasis_repr_norm_sq g
          have hpair : ‖hardyBasis.repr g 0‖ ^ 2 + ‖hardyBasis.repr g (k + 1)‖ ^ 2 ≤
              ∑' m : ℕ, ‖hardyBasis.repr g m‖ ^ 2 :=
            (hs.sum_le_tsum ({0, k + 1} : Finset ℕ) (fun _ _ ↦ sq_nonneg _)).trans_eq'
              (by simp [Finset.sum_pair (Nat.succ_ne_zero k).symm])
          rw [hc0, one_pow, hsum] at hpair
          linarith
        have hzero : hardyBasis.repr g (k + 1) = 0 :=
          norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm h0_le (sq_nonneg _)))
        simp [hzero, HilbertBasis.repr_self]
    have hcoeff_ne : hardyBasis.repr g 0 ≠ 0 := by
      intro hz; rw [hz, norm_zero] at hc0; norm_num at hc0
    let c : ℂ := (hardyBasis.repr g 0)⁻¹
    have hc_norm : ‖c‖ = 1 := by rw [norm_inv, hc0, inv_one]
    refine ⟨⟨c, mem_sphere_zero_iff_norm.mpr hc_norm⟩, ?_⟩
    have hTe0 : toeplitz θ (hardyBasis 0) = c • hardyBasis 0 := by
      calc toeplitz θ (hardyBasis 0)
          = c • (hardyBasis.repr g 0 • toeplitz θ (hardyBasis 0)) := by
            rw [← mul_smul, inv_mul_cancel₀ hcoeff_ne, one_smul]
        _ = c • toeplitz θ g := by rw [← map_smul, ← hg_eq]
        _ = c • hardyBasis 0 := by rw [hg]
    have h1 : toeplitz θ (hardyBasis 0) = toeplitz ((c : ℂ) • (1 : LinfT)) (hardyBasis 0) := by
      have h1' : (1 : LinfT) = algebraMap ℂ LinfT 1 := (map_one (algebraMap ℂ LinfT)).symm
      rw [hTe0, map_smul, smul_apply, h1', toeplitz_algebraMap,
        one_smul, ContinuousLinearMap.id_apply]
    have hdisk : Set.EqOn (toeplitz θ (hardyBasis 0)).diskFunction
        (toeplitz ((c : ℂ) • (1 : LinfT)) (hardyBasis 0)).diskFunction (Metric.ball 0 1) :=
      fun w _ ↦ congrArg (fun f : HardySpace ↦ f.diskFunction w) h1
    exact eq_of_eqOn_diskFunction_toeplitz hθ.mem_hardyMultiplierAlgebra
      (Subalgebra.smul_mem hardyMultiplierAlgebra (one_mem _) c) hdisk
  · rintro ⟨u, rfl⟩
    rw [hardyModelSpace_smul_circle, hardyModelSpace_one]

/-- Positive witness: $e_0 \in K_{e_1}$. -/
theorem hardyBasis_zero_mem_hardyModelSpace_fourierLp_one :
    hardyBasis 0 ∈ hardyModelSpace (AddCircle.fourierLp (T := 1) ∞ 1) := by
  rw [mem_hardyModelSpace_iff]
  intro g
  have h1 : (AddCircle.fourierLp (T := 1) ∞ (1 : ℤ)) = AddCircle.fourierLp (T :=
      1) ∞ ((1 : ℕ) : ℤ) := rfl
  rw [h1, toeplitz_fourierLp_natCast, pow_one, ← hardyShift_def]
  exact inner_eq_zero_symm.mpr (inner_hardyBasis_zero_hardyShift g)

/-- Negative witness: $e_1 \notin K_{e_1}$, so $K_{e_1} \ne \top$ and $K_{e_1} \ne \bot$. -/
theorem hardyBasis_one_notMem_hardyModelSpace_fourierLp_one :
    hardyBasis 1 ∉ hardyModelSpace (AddCircle.fourierLp (T := 1) ∞ 1) := by
  rw [mem_hardyModelSpace_iff]
  push Not
  refine ⟨hardyBasis 0, ?_⟩
  have h1 : (AddCircle.fourierLp (T := 1) ∞ (1 : ℤ)) = AddCircle.fourierLp (T :=
      1) ∞ ((1 : ℕ) : ℤ) := rfl
  rw [h1, toeplitz_fourierLp_natCast_hardyBasis, Nat.add_zero,
    orthonormal_iff_ite.mp hardyBasis.orthonormal 1 1]
  simp

/-- The monomial model space $K_{e_n}$ equals $\mathrm{span}\{e_0, \dots, e_{n-1}\}$. -/
theorem hardyModelSpace_fourierLp_natCast (n : ℕ) :
    hardyModelSpace (AddCircle.fourierLp (T := 1) ∞ (n : ℤ)) =
      Submodule.span ℂ (Set.range fun k : Fin n ↦ hardyBasis (k : ℕ)) := by
  refine Submodule.ext fun f ↦ ?_
  rw [mem_hardyModelSpace_iff]
  constructor
  · intro hf
    have hcoeff : ∀ m : ℕ, n ≤ m → hardyBasis.repr f m = 0 := by
      intro m hm
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
      rw [HilbertBasis.repr_apply_apply, ← toeplitz_fourierLp_natCast_hardyBasis n k,
        hf (hardyBasis k)]
    have hsum : f = ∑ k : Fin n, hardyBasis.repr f k • hardyBasis (k : ℕ) := by
      have hhas := hardyBasis.hasSum_repr f
      have hfin : ∑' k : ℕ, hardyBasis.repr f k • hardyBasis k =
          ∑ k : Fin n, hardyBasis.repr f k • hardyBasis (k : ℕ) := by
        calc ∑' k : ℕ, hardyBasis.repr f k • hardyBasis k
            = ∑ k ∈ Finset.range n, hardyBasis.repr f k • hardyBasis k := by
              refine tsum_eq_sum fun m hm ↦ ?_
              rw [Finset.mem_range, not_lt] at hm
              rw [hcoeff m hm, zero_smul]
          _ = ∑ k : Fin n, hardyBasis.repr f k • hardyBasis (k : ℕ) :=
              (Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ hardyBasis.repr f k • hardyBasis k) n).symm
      exact hhas.tsum_eq.symm.trans hfin
    have hmem : (∑ k : Fin n, hardyBasis.repr f k • hardyBasis (k : ℕ)) ∈
        Submodule.span ℂ (Set.range fun k : Fin n ↦ hardyBasis (k : ℕ)) :=
      Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
    rwa [← hsum] at hmem
  · intro hf g
    induction hf using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨k, rfl⟩ := hx
      dsimp only
      have hlt : (k : ℤ) - n < 0 := by omega
      rw [← inner_conj_symm, ← HilbertBasis.repr_apply_apply, hardyBasis_repr_toeplitz_apply,
        fourierCoeff_fourierLp_smul,
        (mem_hardySubmodule_iff (g : L2T)).mp g.property _ hlt, map_zero]
    | zero => rw [inner_zero_right]
    | add _ _ _ _ hx hy => rw [inner_add_right, hx, hy, add_zero]
    | smul c _ _ hx => rw [inner_smul_right, hx, mul_zero]

/-- For every $n \in \mathbb{N}$, $\dim_{\mathbb{C}} K_{e_n} = n$. -/
theorem finrank_hardyModelSpace_fourierLp_natCast (n : ℕ) :
    Module.finrank ℂ (hardyModelSpace (AddCircle.fourierLp (T := 1) ∞ (n : ℤ))) = n := by
  rw [hardyModelSpace_fourierLp_natCast n]
  have hli : LinearIndependent ℂ (fun k : Fin n ↦ hardyBasis (k : ℕ)) :=
    hardyBasis.orthonormal.linearIndependent.comp Fin.val Fin.val_injective
  rw [finrank_span_eq_card hli, Fintype.card_fin]

/-- The reproducing kernel $k_w^\theta \coloneqq P_\theta k_w$ of the model space $K_\theta$. -/
@[expose]
def modelReproducingKernel (θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))
    (w : Metric.ball (0 : ℂ) 1) : hardyModelSpace θ :=
  (hardyModelSpace θ).orthogonalProjectionOnto (HardySpace.reproducingKernel w)

/-- Definitional formula for `HardyModelSpace.modelReproducingKernel`. -/
theorem modelReproducingKernel_def (θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))
    (w : Metric.ball (0 : ℂ) 1) :
    modelReproducingKernel θ w =
      (hardyModelSpace θ).orthogonalProjectionOnto (HardySpace.reproducingKernel w) := (rfl)

/-- Ambient Hardy value of $k_w^\theta$. -/
theorem coe_modelReproducingKernel_eq (θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))
    (w : Metric.ball (0 : ℂ) 1) :
    (modelReproducingKernel θ w : HardySpace) =
      (hardyModelSpace θ).starProjection (HardySpace.reproducingKernel w) := (rfl)

/-- Pairing with $k_w^\theta$ reproduces $F_f(w)$ for all $f \in K_\theta$. -/
@[simp↓]
theorem inner_modelReproducingKernel (θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))
    (w : Metric.ball (0 : ℂ) 1) (f : hardyModelSpace θ) :
    ⟪modelReproducingKernel θ w, f⟫_ℂ = (f : HardySpace).diskFunction w := by
  rw [modelReproducingKernel_def, Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right]
  exact HardySpace.inner_reproducingKernel w (f : HardySpace)

/-- Uniqueness characterization of $k_w^\theta$. -/
theorem eq_modelReproducingKernel_iff {θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))}
    {w : Metric.ball (0 : ℂ) 1} (k : hardyModelSpace θ) :
    k = modelReproducingKernel θ w ↔
      ∀ f : hardyModelSpace θ, ⟪k, f⟫_ℂ = (f : HardySpace).diskFunction w := by
  refine ⟨fun h f ↦ h ▸ inner_modelReproducingKernel θ w f, fun h ↦ ?_⟩
  exact ext_inner_right ℂ fun f ↦ (h f).trans (inner_modelReproducingKernel θ w f).symm

/-- For $\theta \in H^\infty(\mathbb{T})$, $k_w \in K_\theta$ iff $F_{T_\theta e_0}(w) = 0$. -/
theorem reproducingKernel_mem_hardyModelSpace_iff
    {θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} (hθ : θ ∈ hardyMultiplierAlgebra)
    (w : Metric.ball (0 : ℂ) 1) :
    HardySpace.reproducingKernel w ∈ hardyModelSpace θ ↔
      (toeplitz θ (hardyBasis 0)).diskFunction w = 0 := by
  rw [mem_hardyModelSpace_iff]
  constructor
  · intro h
    have h0 := h (hardyBasis 0)
    rwa [← inner_conj_symm, HardySpace.inner_reproducingKernel, map_eq_zero] at h0
  · intro h g
    rw [← inner_conj_symm, HardySpace.inner_reproducingKernel,
      diskFunction_toeplitz_apply hθ g (mem_ball_zero_iff.mp w.property), h, zero_mul, map_zero]

/-- Explicit formula $k_w^\theta = k_w - \overline{F_{T_\theta e_0}(w)}\, T_\theta k_w$
when $\theta$ is inner. -/
theorem coe_modelReproducingKernel_of_isInnerMultiplier
    {θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} (hθ : IsInnerMultiplier θ)
    (w : Metric.ball (0 : ℂ) 1) :
    (modelReproducingKernel θ w : HardySpace) =
      HardySpace.reproducingKernel w -
        starRingEnd ℂ ((toeplitz θ (hardyBasis 0)).diskFunction w) •
          toeplitz θ (HardySpace.reproducingKernel w) := by
  rw [coe_modelReproducingKernel_eq, starProjection_hardyModelSpace_of_isInnerMultiplier hθ,
    sub_apply, ContinuousLinearMap.id_apply, ContinuousLinearMap.comp_apply,
    ← adjoint_toeplitz, adjoint_toeplitz_reproducingKernel hθ.mem_hardyMultiplierAlgebra w,
    map_smul]

/-- Explicit Szegő formula for $F_{k_w^\theta}(z)$ when $\theta$ is inner. -/
theorem diskFunction_modelReproducingKernel_of_isInnerMultiplier
    {θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} (hθ : IsInnerMultiplier θ)
    (w : Metric.ball (0 : ℂ) 1) {z : ℂ} (hz : ‖z‖ < 1) :
    (modelReproducingKernel θ w : HardySpace).diskFunction z =
      (1 - starRingEnd ℂ ((toeplitz θ (hardyBasis 0)).diskFunction w) *
        (toeplitz θ (hardyBasis 0)).diskFunction z) / (1 - starRingEnd ℂ (w : ℂ) * z) := by
  rw [coe_modelReproducingKernel_of_isInnerMultiplier hθ w, diskFunction_sub hz,
    HardySpace.diskFunction_smul, diskFunction_toeplitz_apply hθ.mem_hardyMultiplierAlgebra
      (HardySpace.reproducingKernel w) hz,
    HardySpace.diskFunction_reproducingKernel w hz]
  ring

/-- Squared norm formula $\|k_w^\theta\|^2 = (1 - |F_{T_\theta e_0}(w)|^2)/(1 - |w|^2)$. -/
theorem norm_modelReproducingKernel_sq_of_isInnerMultiplier
    {θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} (hθ : IsInnerMultiplier θ)
    (w : Metric.ball (0 : ℂ) 1) :
    ‖modelReproducingKernel θ w‖ ^ 2 =
      (1 - ‖(toeplitz θ (hardyBasis 0)).diskFunction w‖ ^ 2) / (1 - ‖(w : ℂ)‖ ^ 2) := by
  have hw : ‖(w : ℂ)‖ < 1 := mem_ball_zero_iff.mp w.property
  have h1 : ‖modelReproducingKernel θ w‖ ^ 2 =
      (⟪modelReproducingKernel θ w, modelReproducingKernel θ w⟫_ℂ).re := by
    simpa [RCLike.algebraMap_eq_ofReal, ← Complex.ofReal_pow, Complex.ofReal_re] using
      congrArg Complex.re (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (modelReproducingKernel θ w)).symm
  rw [h1, inner_modelReproducingKernel,
    diskFunction_modelReproducingKernel_of_isInnerMultiplier hθ w hw,
    Complex.conj_mul', Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.ofReal_pow,
    ← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_sub, ← Complex.ofReal_div,
    Complex.ofReal_re]

/-- Sharp pointwise evaluation bound on $K_\theta$ for an inner multiplier $\theta$. -/
theorem norm_diskFunction_le_of_mem_hardyModelSpace
    {θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} (hθ : IsInnerMultiplier θ)
    {f : HardySpace} (hf : f ∈ hardyModelSpace θ) {w : ℂ} (hw : w ∈ Metric.ball (0 : ℂ) 1) :
    ‖f.diskFunction w‖ ≤
      Real.sqrt ((1 - ‖(toeplitz θ (hardyBasis 0)).diskFunction w‖ ^ 2) / (1 - ‖w‖ ^ 2)) *
        ‖f‖ := by
  have hre : ‖f.diskFunction w‖ =
      ‖⟪modelReproducingKernel θ ⟨w, hw⟩, (⟨f, hf⟩ : hardyModelSpace θ)⟫_ℂ‖ := by
    rw [inner_modelReproducingKernel]
  calc ‖f.diskFunction w‖
      ≤ ‖modelReproducingKernel θ ⟨w, hw⟩‖ * ‖(⟨f, hf⟩ : hardyModelSpace θ)‖ := by
        rw [hre]; exact norm_inner_le_norm _ _
    _ = Real.sqrt ((1 - ‖(toeplitz θ (hardyBasis 0)).diskFunction w‖ ^ 2) /
          (1 - ‖w‖ ^ 2)) * ‖f‖ := by
        rw [← Real.sqrt_sq (norm_nonneg (modelReproducingKernel θ ⟨w, hw⟩)),
          norm_modelReproducingKernel_sq_of_isInnerMultiplier hθ ⟨w, hw⟩]; rfl

end ModelSpaceAndKernel

end HardyModelSpace

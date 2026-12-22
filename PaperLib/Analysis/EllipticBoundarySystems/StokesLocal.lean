/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.EllipticBoundarySystems.StokesNeumann
import TauCeti.Analysis.Sobolev.W1p.Localization
import TauCeti.Analysis.Sobolev.W1p.MeasurePreserving
import TauCeti.Analysis.Sobolev.W1p.Restriction
import TauCeti.Analysis.Sobolev.W1p.Zero
import TauCeti.Analysis.Sobolev.Wkp.Restriction
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Weak Laplacian, higher-order divergence, and chart Sobolev transport

This module develops the analytical building blocks for localized chart elliptic regularity:
1. Weak Laplacian operators `wkpLaplacianL`, `sobolevLaplacianL` with integration by parts against
   `W^{1,2}_0` test functions (`inner_sobolevGradL_eq_neg_laplacian_of_mem_w1p0`), and higher-order
   divergence `sobolevDivHkL` agreeing with `sobolevDivL`.
2. Higher-order forward chart localization (`exists_chart_forward_lift_wkp`) and backward chart
   pullback (`chartPullbackWkpL`) between a domain `Ω` and `normalHalfSpace 0`.
3. Exact gradient chain rules for `chartPullbackTestL` and `chartForwardLocalizeL`, together with
   smoothness and shear-gradient identity for flattened chart cutoffs.
-/

public section

noncomputable section

open MeasureTheory Metric Set TopologicalSpace Filter Topology
open scoped ContDiff Distributions Gradient ENNReal NNReal InnerProductSpace LineDeriv

namespace TauCeti.PDE

/-! ### Section 1: Weak Laplacian and higher-order divergence -/

section WeakLaplacianDiv

variable {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}

/-- Weak scalar Laplacian `Δ : W^{k+2,2}(Ω) →L[ℝ] W^{k,2}(Ω)` defined as the sum of iterated
coordinate weak derivatives. -/
def wkpLaplacianL (k : ℕ) :
    Wkp (volume : Measure (EuclideanSpace ℝ (Fin d))) Ω 2 (k + 2) →L[ℝ]
      Wkp (volume : Measure (EuclideanSpace ℝ (Fin d))) Ω 2 k :=
  ∑ i : Fin d,
    (wkpLineDerivL (Ω := Ω) k (EuclideanSpace.single i (1 : ℝ))).comp
      (wkpLineDerivL (Ω := Ω) (k + 1) (EuclideanSpace.single i (1 : ℝ)))

theorem wkpLaplacianL_apply (k : ℕ)
    (u : Wkp (volume : Measure (EuclideanSpace ℝ (Fin d))) Ω 2 (k + 2)) :
    wkpLaplacianL (Ω := Ω) k u =
      ∑ i : Fin d, wkpLineDerivL (Ω := Ω) k (EuclideanSpace.single i (1 : ℝ))
        (wkpLineDerivL (Ω := Ω) (k + 1) (EuclideanSpace.single i (1 : ℝ)) u) := by
  simp [wkpLaplacianL]

/-- Vector-valued weak Laplacian `Δ : H^{k+2}(Ω; ℝ^d) →L[ℝ] H^k(Ω; ℝ^d)`. -/
def sobolevLaplacianL (k : ℕ) : SobolevHkVec Ω (k + 2) →L[ℝ] SobolevHkVec Ω k :=
  (PiLp.continuousLinearEquiv 2 ℝ
      (fun _ : Fin d => Wkp volume Ω 2 k)).symm.toContinuousLinearMap.comp <|
    ContinuousLinearMap.pi fun i =>
      (wkpLaplacianL (Ω := Ω) k).comp
        (PiLp.proj 2 (fun _ : Fin d => Wkp volume Ω 2 (k + 2)) i)

@[simp]
theorem sobolevLaplacianL_apply (k : ℕ) (U : SobolevHkVec Ω (k + 2)) (i : Fin d) :
    sobolevLaplacianL (Ω := Ω) k U i = wkpLaplacianL (Ω := Ω) k (U i) := by
  simp [sobolevLaplacianL]

/-- The `L²` value of `wkpLineDerivL k v w` equals `⟪∇(firstOrder w), v⟫` a.e. -/
theorem value_wkpLineDerivL_eq_inner_grad_ae {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
    {U : Opens F} (k : ℕ) (v : F) (w : Wkp (volume : Measure F) U 2 (k + 1)) :
    (Wkp.value k (wkpLineDerivL (Ω := U) k v w) : F → ℝ) =ᵐ[volume.restrict (U : Set F)]
      fun x => ⟪W1p.gradient (Wkp.firstOrder k w) x, v⟫_ℝ := by
  have h1 := hasWeakLineDerivOn_wkpLineDerivL (Ω := U) k v w
  have h2 : HasWeakLineDerivOn (volume : Measure F) U (W1p.value (Wkp.firstOrder k w))
      (fun x => ⟪W1p.gradient (Wkp.firstOrder k w) x, v⟫_ℝ) v := by
    simpa only [innerSL_apply_apply] using
      (W1p.hasWeakFDerivOn (Wkp.firstOrder k w)).hasWeakLineDerivOn v
  have hval : (Wkp.value (k + 1) w : F → ℝ) =ᵐ[volume.restrict (U : Set F)]
      (W1p.value (Wkp.firstOrder k w) : F → ℝ) := by
    rw [Wkp.value_firstOrder]
  exact (h1.congr_ae hval).ae_eq h2

private theorem value_wkpLaplacianL_ae (k : ℕ)
    (w : Wkp (volume : Measure (EuclideanSpace ℝ (Fin d))) Ω 2 (k + 2)) :
    (Wkp.value k (wkpLaplacianL (Ω := Ω) k w) : EuclideanSpace ℝ (Fin d) → ℝ)
      =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))]
      fun x => ∑ i : Fin d, Wkp.value k
        (wkpLineDerivL (Ω := Ω) k (EuclideanSpace.single i (1 : ℝ))
          (wkpLineDerivL (Ω := Ω) (k + 1) (EuclideanSpace.single i (1 : ℝ)) w)) x := by
  have hval : Wkp.value k (wkpLaplacianL (Ω := Ω) k w) =
      ∑ i : Fin d, Wkp.value k
        (wkpLineDerivL (Ω := Ω) k (EuclideanSpace.single i (1 : ℝ))
          (wkpLineDerivL (Ω := Ω) (k + 1) (EuclideanSpace.single i (1 : ℝ)) w)) := by
    rw [wkpLaplacianL_apply, ← Wkp.valueL_apply, map_sum]
    simp only [Wkp.valueL_apply]
  rw [hval]
  filter_upwards [Lp.coeFn_finsetSum Finset.univ fun i : Fin d =>
    Wkp.value k (wkpLineDerivL (Ω := Ω) k (EuclideanSpace.single i (1 : ℝ))
      (wkpLineDerivL (Ω := Ω) (k + 1) (EuclideanSpace.single i (1 : ℝ)) w))] with x hx
  simpa only [Finset.sum_apply] using hx

private theorem lineDeriv_testFun_eq_inner_grad (ψ : 𝓓(Ω, ℝ))
    (v x : EuclideanSpace ℝ (Fin d)) :
    lineDeriv ℝ (ψ : _ → ℝ) x v = ⟪v, ∇ (ψ : _ → ℝ) x⟫_ℝ := by
  have hdiff : DifferentiableAt ℝ (ψ : _ → ℝ) x :=
    (ψ.contDiff.differentiable (by simp)).differentiableAt
  rw [hdiff.lineDeriv_eq_fderiv, ← inner_gradient_left, real_inner_comm]

private theorem hasCompactSupport_lineDeriv_testFun (ψ : 𝓓(Ω, ℝ))
    (v : EuclideanSpace ℝ (Fin d)) :
    HasCompactSupport (fun x => lineDeriv ℝ (ψ : _ → ℝ) x v) := by
  refine HasCompactSupport.of_support_subset_isCompact ψ.hasCompactSupport.isCompact
    fun x hx => ?_
  by_contra hnot
  have hnhds : (ψ : _ → ℝ) =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.1 hnot
  have h0 : lineDeriv ℝ (ψ : _ → ℝ) x v = 0 := by
    rw [hnhds.lineDeriv_eq]; simp
  exact hx h0

private theorem inner_gradient_ofTestFunction_eq_neg_laplacian (k : ℕ)
    (w : Wkp (volume : Measure (EuclideanSpace ℝ (Fin d))) Ω 2 (k + 2))
    (ψ : 𝓓(Ω, ℝ)) :
    ⟪W1p.gradient (Wkp.firstOrder (k + 1) w),
      W1p.gradient (W1p.ofTestFunctionₗ volume Ω 2 ψ)⟫_ℝ =
    -⟪Wkp.value k (wkpLaplacianL (Ω := Ω) k w),
      W1p.value (W1p.ofTestFunctionₗ volume Ω 2 ψ)⟫_ℝ := by
  let μ : Measure (EuclideanSpace ℝ (Fin d)) :=
    volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))
  let φ := W1p.ofTestFunctionₗ volume Ω 2 ψ
  have hgrad_φ : (W1p.gradient φ : _ → _) =ᵐ[μ] _root_.gradient (ψ : _ → ℝ) := by
    rw [show φ = W1p.ofTestFunctionₗ volume Ω 2 ψ from rfl, W1p.gradient_ofTestFunctionₗ]
    exact gradientTestFunctionLp_apply_ae 2 ψ
  have hdir_all : ∀ᵐ x ∂μ, ∀ i : Fin d,
      Wkp.value (k + 1) (wkpLineDerivL (Ω := Ω) (k + 1)
        (EuclideanSpace.single i (1 : ℝ)) w) x =
      ⟪W1p.gradient (Wkp.firstOrder (k + 1) w) x, EuclideanSpace.single i (1 : ℝ)⟫_ℝ :=
    ae_all_iff.2 fun i =>
      value_wkpLineDerivL_eq_inner_grad_ae (k + 1) (EuclideanSpace.single i 1) w
  have hLHS : ⟪W1p.gradient (Wkp.firstOrder (k + 1) w), W1p.gradient φ⟫_ℝ =
      ∑ i : Fin d, ∫ x, lineDeriv ℝ (ψ : _ → ℝ) x (EuclideanSpace.single i (1 : ℝ)) •
        Wkp.value (k + 1) (wkpLineDerivL (Ω := Ω) (k + 1)
          (EuclideanSpace.single i (1 : ℝ)) w) x ∂volume := by
    rw [L2.inner_def]
    have h1 : ∫ x, ⟪W1p.gradient (Wkp.firstOrder (k + 1) w) x, W1p.gradient φ x⟫_ℝ ∂μ =
        ∫ x, ∑ i : Fin d,
          lineDeriv ℝ (ψ : _ → ℝ) x (EuclideanSpace.single i (1 : ℝ)) •
            Wkp.value (k + 1) (wkpLineDerivL (Ω := Ω) (k + 1)
              (EuclideanSpace.single i (1 : ℝ)) w) x ∂μ := by
      refine integral_congr_ae ?_
      filter_upwards [hgrad_φ, hdir_all] with x hxφ hxd
      rw [hxφ, ← (EuclideanSpace.basisFun (Fin d) ℝ).sum_inner_mul_inner]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hbi : EuclideanSpace.basisFun (Fin d) ℝ i = EuclideanSpace.single i (1 : ℝ) := by
        ext j; simp [EuclideanSpace.basisFun_apply]
      rw [hbi, hxd i, smul_eq_mul, lineDeriv_testFun_eq_inner_grad, mul_comm]
    change ∫ x, ⟪W1p.gradient (Wkp.firstOrder (k + 1) w) x, W1p.gradient φ x⟫_ℝ ∂μ = _
    rw [h1, integral_finsetSum]
    · refine Finset.sum_congr rfl fun i _ => ?_
      refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_
      have hsupp : x ∉ tsupport (ψ : _ → ℝ) := fun hm => hx (ψ.tsupport_subset hm)
      have hnhds : (ψ : _ → ℝ) =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.1 hsupp
      rw [hnhds.lineDeriv_eq]; simp
    · intro i _
      have hcont : Continuous (fun x =>
          lineDeriv ℝ (ψ : _ → ℝ) x (EuclideanSpace.single i (1 : ℝ))) := by
        simp_rw [lineDeriv_testFun_eq_inner_grad]
        exact continuous_const.inner (ψ.contDiff.continuous_gradient (by simp))
      have hmem1 : MemLp (fun x =>
          lineDeriv ℝ (ψ : _ → ℝ) x (EuclideanSpace.single i (1 : ℝ))) 2 μ :=
        (hcont.memLp_of_hasCompactSupport (μ := volume) (p := 2)
          (hasCompactSupport_lineDeriv_testFun ψ (EuclideanSpace.single i 1))).restrict
          (Ω : Set _)
      simpa only [smul_eq_mul, Pi.mul_def] using hmem1.integrable_mul (Lp.memLp _)
  have hIBP : ∑ i : Fin d,
        ∫ x, lineDeriv ℝ (ψ : _ → ℝ) x (EuclideanSpace.single i (1 : ℝ)) •
          Wkp.value (k + 1) (wkpLineDerivL (Ω := Ω) (k + 1)
            (EuclideanSpace.single i (1 : ℝ)) w) x ∂volume =
      -∑ i : Fin d, ∫ x, (ψ : _ → ℝ) x •
        Wkp.value k (wkpLineDerivL (Ω := Ω) k (EuclideanSpace.single i (1 : ℝ))
          (wkpLineDerivL (Ω := Ω) (k + 1)
            (EuclideanSpace.single i (1 : ℝ)) w)) x ∂volume := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    exact (hasWeakLineDerivOn_wkpLineDerivL (Ω := Ω) k (EuclideanSpace.single i (1 : ℝ))
      (wkpLineDerivL (Ω := Ω) (k + 1) (EuclideanSpace.single i (1 : ℝ)) w))
      |>.integral_lineDeriv_smul_eq_neg_integral_smul ψ
  have hRHS : -⟪Wkp.value k (wkpLaplacianL (Ω := Ω) k w), W1p.value φ⟫_ℝ =
      -∑ i : Fin d, ∫ x, (ψ : _ → ℝ) x •
        Wkp.value k (wkpLineDerivL (Ω := Ω) k (EuclideanSpace.single i (1 : ℝ))
          (wkpLineDerivL (Ω := Ω) (k + 1)
            (EuclideanSpace.single i (1 : ℝ)) w)) x ∂volume := by
    congr 1
    rw [L2.inner_def]
    have hval_φ := W1p.value_ofTestFunctionₗ_ae (mu := volume) (Omega := Ω) (p := 2) ψ
    have h1 : ∫ x, ⟪Wkp.value k (wkpLaplacianL (Ω := Ω) k w) x, W1p.value φ x⟫_ℝ ∂μ =
        ∫ x, ∑ i : Fin d, (ψ : _ → ℝ) x •
          Wkp.value k (wkpLineDerivL (Ω := Ω) k (EuclideanSpace.single i (1 : ℝ))
            (wkpLineDerivL (Ω := Ω) (k + 1) (EuclideanSpace.single i (1 : ℝ)) w)) x ∂μ := by
      refine integral_congr_ae ?_
      filter_upwards [hval_φ, value_wkpLaplacianL_ae k w] with x hx1 hx2
      rw [hx1, hx2, RCLike.inner_apply, starRingEnd_apply, star_trivial, Finset.mul_sum]
      rfl
    change ∫ x, ⟪Wkp.value k (wkpLaplacianL (Ω := Ω) k w) x, W1p.value φ x⟫_ℝ ∂μ = _
    rw [h1, integral_finsetSum]
    · refine Finset.sum_congr rfl fun i _ => ?_
      refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_
      have h0 : (ψ : _ → ℝ) x = 0 :=
        image_eq_zero_of_notMem_tsupport fun hm => hx (ψ.tsupport_subset hm)
      rw [h0, zero_smul]
    · intro i _
      have hmem : MemLp (ψ : _ → ℝ) 2 μ :=
        (ψ.continuous.memLp_of_hasCompactSupport (μ := volume) (p := 2)
          ψ.hasCompactSupport).restrict (Ω : Set _)
      simpa only [smul_eq_mul, Pi.mul_def] using hmem.integrable_mul (Lp.memLp _)
  exact hLHS.trans (hIBP.trans hRHS.symm)

/-- Integration by parts for the weak scalar Laplacian against any `φ ∈ W^{1,2}_0(Ω)`. -/
theorem inner_gradient_eq_neg_laplacian_of_mem_w1p0 (k : ℕ)
    (w : Wkp (volume : Measure (EuclideanSpace ℝ (Fin d))) Ω 2 (k + 2))
    {φ : W1p (volume : Measure (EuclideanSpace ℝ (Fin d))) Ω 2}
    (hφ : φ ∈ w1p0Submodule volume Ω 2) :
    ⟪W1p.gradient (Wkp.firstOrder (k + 1) w), W1p.gradient φ⟫_ℝ =
    -⟪Wkp.value k (wkpLaplacianL (Ω := Ω) k w), W1p.value φ⟫_ℝ := by
  let L1 : W1p volume Ω 2 →L[ℝ] ℝ :=
    (innerSL ℝ (W1p.gradient (Wkp.firstOrder (k + 1) w))).comp
      (W1p.gradient (mu := volume) (Omega := Ω) (p := 2))
  let L2 : W1p volume Ω 2 →L[ℝ] ℝ :=
    -((innerSL ℝ (Wkp.value k (wkpLaplacianL (Ω := Ω) k w))).comp
      (W1p.value (mu := volume) (Omega := Ω) (p := 2)))
  have hsub : (w1p0Submodule volume Ω 2 : Set (W1p volume Ω 2)) ⊆ {u | L1 u = L2 u} :=
    w1p0Submodule_subset_of_isClosed (isClosed_eq L1.continuous L2.continuous) fun ψ => by
      simp only [Set.mem_ofPred_eq, L1, L2, ContinuousLinearMap.comp_apply,
        neg_apply, innerSL_apply_apply]
      exact inner_gradient_ofTestFunction_eq_neg_laplacian k w ψ
  have heq : L1 φ = L2 φ := hsub hφ
  simpa only [L1, L2, ContinuousLinearMap.comp_apply, neg_apply,
    innerSL_apply_apply] using heq

private theorem sum_inner_w1pPartialDerivL_eq (a b : W1p volume Ω 2) :
    ∑ j : Fin d, ⟪w1pPartialDerivL j a, w1pPartialDerivL j b⟫_ℝ =
      ⟪W1p.gradient a, W1p.gradient b⟫_ℝ := by
  rw [L2.inner_def]
  have hsum : ∑ j : Fin d, ⟪w1pPartialDerivL j a, w1pPartialDerivL j b⟫_ℝ =
      ∑ j : Fin d, ∫ x, ⟪w1pPartialDerivL j a x, w1pPartialDerivL j b x⟫_ℝ
        ∂volume.restrict (Ω : Set _) :=
    Finset.sum_congr rfl fun j _ => L2.inner_def _ _
  rw [hsum, ← integral_finsetSum]
  · refine integral_congr_ae ?_
    have ha := ae_all_iff.2 fun j => w1pPartialDerivL_apply_ae j a
    have hb := ae_all_iff.2 fun j => w1pPartialDerivL_apply_ae j b
    filter_upwards [ha, hb] with x hxa hxb
    rw [← (EuclideanSpace.basisFun (Fin d) ℝ).sum_inner_mul_inner]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hbj : EuclideanSpace.basisFun (Fin d) ℝ j = EuclideanSpace.single j (1 : ℝ) := by
      ext m; simp [EuclideanSpace.basisFun_apply]
    rw [hxa j, hxb j, hbj, RCLike.inner_apply, starRingEnd_apply, star_trivial,
      real_inner_comm (W1p.gradient b x), mul_comm]
  · intro j _
    exact L2.integrable_inner (w1pPartialDerivL j a) (w1pPartialDerivL j b)

/-- Integration by parts for the vector weak Laplacian against any `v ∈ H¹₀(Ω; ℝ^d)`. -/
theorem inner_sobolevGradL_eq_neg_laplacian_of_mem_w1p0 (k : ℕ)
    (U : SobolevHkVec Ω (k + 2)) {v : SobolevH1Vec Ω}
    (hv : ∀ i : Fin d, v i ∈ w1p0Submodule volume Ω 2) :
    ⟪sobolevGradL (sobolevHkVecCastLEL (show 1 ≤ k + 2 by omega) U), sobolevGradL v⟫_ℝ =
    -⟪sobolevHkVecCastLEL (Nat.zero_le k) (sobolevLaplacianL (Ω := Ω) k U),
      sobolevH1VecValueL v⟫_ℝ := by
  let u1 : SobolevH1Vec Ω := sobolevHkVecCastLEL (show 1 ≤ k + 2 by omega) U
  have hcast : ∀ i : Fin d, u1 i = Wkp.firstOrder (k + 1) (U i) := fun i => by
    change sobolevHkVecCastLEL (show 1 ≤ k + 2 by omega) U i = _
    rw [sobolevHkVecCastLEL_apply, wkpCastLEL_one_eq_firstOrderL (k + 1) (U i),
      Wkp.firstOrderL_apply]
  have hLHS : ⟪sobolevGradL u1, sobolevGradL v⟫_ℝ =
      ∑ i : Fin d, ⟪W1p.gradient (Wkp.firstOrder (k + 1) (U i)), W1p.gradient (v i)⟫_ℝ := by
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [PiLp.inner_apply]
    have hterm : ∑ j : Fin d, ⟪sobolevGradL u1 i j, sobolevGradL v i j⟫_ℝ =
        ∑ j : Fin d, ⟪w1pPartialDerivL j (Wkp.firstOrder (k + 1) (U i)),
          w1pPartialDerivL j (v i)⟫_ℝ :=
      Finset.sum_congr rfl fun j _ => by
        rw [sobolevGradL_apply, sobolevGradL_apply, hcast i]
    rw [hterm]
    exact sum_inner_w1pPartialDerivL_eq (Wkp.firstOrder (k + 1) (U i)) (v i)
  have hRHS : -⟪sobolevHkVecCastLEL (Nat.zero_le k) (sobolevLaplacianL (Ω := Ω) k U),
        sobolevH1VecValueL v⟫_ℝ =
      ∑ i : Fin d,
        -⟪Wkp.value k (wkpLaplacianL (Ω := Ω) k (U i)), W1p.value (v i)⟫_ℝ := by
    rw [PiLp.inner_apply, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [sobolevHkVecCastLEL_apply, sobolevLaplacianL_apply, sobolevH1VecValueL_apply]
    congr 1
    have hval : wkpCastLEL (Nat.zero_le k) (wkpLaplacianL (Ω := Ω) k (U i)) =
        Wkp.value k (wkpLaplacianL (Ω := Ω) k (U i)) := by
      have h := value_wkpCastLEL (Nat.zero_le k) (wkpLaplacianL (Ω := Ω) k (U i))
      rw [Wkp.value_zero] at h
      exact h
    rw [hval, real_inner_comm]
  change ⟪sobolevGradL u1, sobolevGradL v⟫_ℝ = _
  rw [hLHS, hRHS]
  exact Finset.sum_congr rfl fun i _ =>
    inner_gradient_eq_neg_laplacian_of_mem_w1p0 k (U i) (hv i)

/-- Higher-order weak divergence `div : H^{m+1}(Ω; ℝ^d) →L[ℝ] W^{m,2}(Ω)`. -/
def sobolevDivHkL (m : ℕ) :
    SobolevHkVec Ω (m + 1) →L[ℝ] Wkp (volume : Measure (EuclideanSpace ℝ (Fin d))) Ω 2 m :=
  ∑ i : Fin d,
    (wkpLineDerivL (Ω := Ω) m (EuclideanSpace.single i (1 : ℝ))).comp
      (PiLp.proj 2 (fun _ : Fin d =>
        Wkp (volume : Measure (EuclideanSpace ℝ (Fin d))) Ω 2 (m + 1)) i)

@[simp]
theorem sobolevDivHkL_apply (m : ℕ) (U : SobolevHkVec Ω (m + 1)) :
    sobolevDivHkL (Ω := Ω) m U =
      ∑ i : Fin d, wkpLineDerivL (Ω := Ω) m (EuclideanSpace.single i (1 : ℝ)) (U i) := by
  simp [sobolevDivHkL]

/-- The `L²` value of `sobolevDivHkL m U` agrees with `sobolevDivL` applied to the `H¹` cast of
`U`. -/
theorem value_sobolevDivHkL_eq_sobolevDivL (m : ℕ) (U : SobolevHkVec Ω (m + 1)) :
    wkpCastLEL (Nat.zero_le m) (sobolevDivHkL (Ω := Ω) m U) =
      sobolevDivL (sobolevHkVecCastLEL (show 1 ≤ m + 1 by omega) U) := by
  let u1 : SobolevH1Vec Ω := sobolevHkVecCastLEL (show 1 ≤ m + 1 by omega) U
  have hcast : ∀ i : Fin d, u1 i = Wkp.firstOrder m (U i) := fun i => by
    change sobolevHkVecCastLEL (show 1 ≤ m + 1 by omega) U i = _
    rw [sobolevHkVecCastLEL_apply, wkpCastLEL_one_eq_firstOrderL m (U i), Wkp.firstOrderL_apply]
  have hval : wkpCastLEL (Nat.zero_le m) (sobolevDivHkL (Ω := Ω) m U) =
      Wkp.value m (sobolevDivHkL (Ω := Ω) m U) := by
    have h := value_wkpCastLEL (Nat.zero_le m) (sobolevDivHkL (Ω := Ω) m U)
    rw [Wkp.value_zero] at h
    exact h
  change wkpCastLEL (Nat.zero_le m) (sobolevDivHkL (Ω := Ω) m U) = sobolevDivL u1
  rw [hval, sobolevDivHkL_apply, ← Wkp.valueL_apply, map_sum, sobolevDivL_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Wkp.valueL_apply, hcast i]
  refine Lp.ext ?_
  filter_upwards [value_wkpLineDerivL_eq_inner_grad_ae m (EuclideanSpace.single i 1) (U i),
    w1pPartialDerivL_apply_ae i (Wkp.firstOrder m (U i))] with x h1 h2
  rw [h1, h2]

end WeakLaplacianDiv

/-! ### Section 2: Chart Sobolev forward lift, backward pullback, and gradient chain rules -/

section ChartSobolevTransport

variable {d : ℕ}

/-- The inverse graph flattening preserves Lebesgue measure between `normalHalfSpace 0` and
`normalEpigraph ψ_loc`. -/
theorem measurePreserving_graphFlattening_symm_halfSpace {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {ψ_loc : E → ℝ} (hcont : Continuous ψ_loc) :
    MeasurePreserving (graphFlattening ψ_loc hcont).symm
      (volume.restrict (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E))))
      (volume.restrict (normalEpigraph ⟨ψ_loc, hcont⟩ : Set (WithLp 2 (ℝ × E)))) := by
  have hmp_symm : MeasurePreserving (graphFlattening ψ_loc hcont).symm volume volume :=
    (measurePreserving_graphFlattening ψ_loc hcont).symm
      (graphFlattening ψ_loc hcont).toMeasurableEquiv
  have hmp := hmp_symm.restrict_preimage_emb
    (graphFlattening ψ_loc hcont).symm.measurableEmbedding
    (normalEpigraph ⟨ψ_loc, hcont⟩ : Set (WithLp 2 (ℝ × E)))
  have hpre : (graphFlattening ψ_loc hcont).symm ⁻¹'
      (normalEpigraph ⟨ψ_loc, hcont⟩ : Set (WithLp 2 (ℝ × E))) =
      (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E))) := by
    ext z
    simp only [Set.mem_preimage, SetLike.mem_coe, mem_normalEpigraph, mem_normalHalfSpace,
      graphFlattening_symm_apply, ContinuousMap.coe_mk]
    change ψ_loc z.snd < z.fst + ψ_loc z.snd ↔ 0 < z.fst
    constructor <;> intro h <;> linarith
  rwa [hpre] at hmp

private theorem hasCompactSupport_of_subset_cyl
    {g_chart : EuclideanSpace ℝ (Fin d) ≃ᵃⁱ[ℝ]
      WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1)))}
    {a_c δ : ℝ} {η : EuclideanSpace ℝ (Fin d) → ℝ}
    (hη_supp : tsupport η ⊆ g_chart ⁻¹' normalCylinder a_c δ) :
    HasCompactSupport η := by
  let S : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1)))) :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ _).symm ''
      (Icc (-a_c) a_c ×ˢ closedBall (0 : EuclideanSpace ℝ (Fin (d - 1))) δ)
  have hS_cpt : IsCompact S :=
    (isCompact_Icc.prod (isCompact_closedBall 0 δ)).image
      (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ _).symm.continuous
  have hcyl_sub : normalCylinder (E := EuclideanSpace ℝ (Fin (d - 1))) a_c δ ⊆ S := by
    intro y hy
    rw [mem_normalCylinder] at hy
    refine ⟨(y.fst, y.snd),
      ⟨⟨hy.1.le, hy.2.1.le⟩, mem_closedBall_zero_iff.2 hy.2.2.le⟩, rfl⟩
  have hpre_cpt : IsCompact (g_chart ⁻¹' S) := by
    have hpre_eq : g_chart ⁻¹' S = g_chart.symm '' S := by
      ext x
      simp only [Set.mem_preimage, Set.mem_image, g_chart.symm_apply_eq]
      exact ⟨fun hx => ⟨g_chart x, hx, rfl⟩, fun ⟨y, hy, hyeq⟩ => hyeq ▸ hy⟩
    rw [hpre_eq]
    exact hS_cpt.image g_chart.symm.continuous
  exact HasCompactSupport.of_support_subset_isCompact hpre_cpt
    (subset_tsupport η |>.trans (hη_supp.trans (preimage_mono hcyl_sub)))

private theorem coe_chartEpigraph_preimage
    {g_chart : EuclideanSpace ℝ (Fin d) ≃ᵃⁱ[ℝ]
      WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1)))}
    {ψ_loc : EuclideanSpace ℝ (Fin (d - 1)) → ℝ} (hcont : Continuous ψ_loc) :
    (chartEpigraph g_chart hcont : Set (EuclideanSpace ℝ (Fin d))) =
      g_chart ⁻¹' (normalEpigraph ⟨ψ_loc, hcont⟩ :
        Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))))) :=
  Set.ext fun x => by simp [mem_chartEpigraph, mem_normalEpigraph]

private theorem coe_normalEpigraph_preimage
    {g_chart : EuclideanSpace ℝ (Fin d) ≃ᵃⁱ[ℝ]
      WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1)))}
    {ψ_loc : EuclideanSpace ℝ (Fin (d - 1)) → ℝ} (hcont : Continuous ψ_loc) :
    (normalEpigraph ⟨ψ_loc, hcont⟩ :
      Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))))) =
      g_chart.symm ⁻¹' (chartEpigraph g_chart hcont : Set (EuclideanSpace ℝ (Fin d))) := by
  ext y
  simp [mem_chartEpigraph, mem_normalEpigraph]

private theorem chartEpigraph_inter_tsupport_sub
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} {K : ℝ≥0}
    {g_chart : EuclideanSpace ℝ (Fin d) ≃ᵃⁱ[ℝ]
      WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1)))}
    {ψ_loc : EuclideanSpace ℝ (Fin (d - 1)) → ℝ} {a_c δ : ℝ}
    (hchart : (Ω : Set (EuclideanSpace ℝ (Fin d))).IsLipschitzChartWith K g_chart ψ_loc a_c δ)
    {η : EuclideanSpace ℝ (Fin d) → ℝ}
    (hη_supp : tsupport η ⊆ g_chart ⁻¹' normalCylinder a_c δ) :
    (chartEpigraph g_chart hchart.lipschitzWith.continuous : Set _) ∩ tsupport η ⊆
      (Ω : Set (EuclideanSpace ℝ (Fin d))) := by
  intro x ⟨hxU, hxη⟩
  have hcyl : g_chart x ∈ normalCylinder a_c δ := hη_supp hxη
  have hiff := hchart.mem_iff hcyl
  have hepi : ψ_loc (g_chart x).snd < (g_chart x).fst := by
    simpa [mem_chartEpigraph] using hxU
  simpa [g_chart.symm_apply_apply] using hiff.2 hepi

private theorem omega_inter_tsupport_sub_chartEpigraph
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} {K : ℝ≥0}
    {g_chart : EuclideanSpace ℝ (Fin d) ≃ᵃⁱ[ℝ]
      WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1)))}
    {ψ_loc : EuclideanSpace ℝ (Fin (d - 1)) → ℝ} {a_c δ : ℝ}
    (hchart : (Ω : Set (EuclideanSpace ℝ (Fin d))).IsLipschitzChartWith K g_chart ψ_loc a_c δ)
    {η : EuclideanSpace ℝ (Fin d) → ℝ}
    (hη_supp : tsupport η ⊆ g_chart ⁻¹' normalCylinder a_c δ) :
    (Ω : Set (EuclideanSpace ℝ (Fin d))) ∩ tsupport η ⊆
      (chartEpigraph g_chart hchart.lipschitzWith.continuous : Set _) := by
  intro x ⟨hxΩ, hxη⟩
  have hcyl : g_chart x ∈ normalCylinder a_c δ := hη_supp hxη
  have hiff := hchart.mem_iff hcyl
  have hepi : ψ_loc (g_chart x).snd < (g_chart x).fst :=
    hiff.1 (by simpa [g_chart.symm_apply_apply] using hxΩ)
  simpa [mem_chartEpigraph] using hepi

private theorem exists_chart_forward_lift_wkp_zero
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} {K : ℝ≥0}
    {g_chart : EuclideanSpace ℝ (Fin d) ≃ᵃⁱ[ℝ]
      WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1)))}
    {ψ_loc : EuclideanSpace ℝ (Fin (d - 1)) → ℝ} {a_c δ : ℝ}
    (hchart : (Ω : Set (EuclideanSpace ℝ (Fin d))).IsLipschitzChartWith K g_chart ψ_loc a_c δ)
    (η : EuclideanSpace ℝ (Fin d) → ℝ) (hη_cd : ContDiff ℝ ∞ η)
    (hη_supp : tsupport η ⊆ g_chart ⁻¹' normalCylinder a_c δ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ u : Wkp volume Ω 2 0,
        ∃ u_fl : Wkp volume (normalHalfSpace (E := EuclideanSpace ℝ (Fin (d - 1))) 0) 2 0,
          ‖u_fl‖ ≤ C * ‖u‖ ∧
          ∀ᵐ z ∂volume.restrict
            (normalHalfSpace (E := EuclideanSpace ℝ (Fin (d - 1))) 0 : Set _),
            Wkp.value 0 u_fl z =
              (Ω : Set _).indicator (fun x => η x * Wkp.value 0 u x)
                (g_chart.symm
                  ((graphFlattening ψ_loc hchart.lipschitzWith.continuous).symm z)) := by
  let E := EuclideanSpace ℝ (Fin (d - 1))
  let H := normalHalfSpace (E := E) 0
  let U_chart := chartEpigraph g_chart hchart.lipschitzWith.continuous
  let epi := normalEpigraph ⟨ψ_loc, hchart.lipschitzWith.continuous⟩
  have hη_cpt : HasCompactSupport η := hasCompactSupport_of_subset_cyl hη_supp
  obtain ⟨M, hM⟩ := hη_cd.continuous.bounded_above_of_compact_support hη_cpt
  have hM0 : 0 ≤ M := le_trans (norm_nonneg _) (hM 0)
  have hmp_fl := measurePreserving_graphFlattening_symm_halfSpace hchart.lipschitzWith.continuous
  have hmp_g : MeasurePreserving g_chart.symm (volume.restrict (epi : Set _))
      (volume.restrict (U_chart : Set _)) :=
    (coe_normalEpigraph_preimage hchart.lipschitzWith.continuous) ▸
      g_chart.symm.measurePreserving.restrict_preimage U_chart.isOpen.measurableSet
  have hmp := hmp_g.comp hmp_fl
  refine ⟨M + 1, by positivity, fun u => ?_⟩
  have hmem_ηu : MemLp ((Ω : Set _).indicator (fun y => η y * Wkp.value 0 u y)) 2
      (volume.restrict (U_chart : Set _)) := by
    have hmul : MemLp (fun x => η x * Wkp.value 0 u x) 2 (volume.restrict (Ω : Set _)) := by
      refine MemLp.of_le ((Lp.memLp (Wkp.value 0 u)).const_mul M)
        (hη_cd.continuous.aestronglyMeasurable.mul (Lp.aestronglyMeasurable _)) ?_
      filter_upwards with x
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hM0]
      exact mul_le_mul_of_nonneg_right (by simpa [Real.norm_eq_abs] using hM x) (abs_nonneg _)
    have hfull : MemLp ((Ω : Set _).indicator (fun y => η y * Wkp.value 0 u y)) 2 volume :=
      (memLp_indicator_iff_restrict Ω.isOpen.measurableSet.nullMeasurableSet).2 hmul
    exact hfull.restrict (U_chart : Set _)
  let g_U := hmem_ηu.toLp _
  let u_fl : Wkp volume H 2 0 :=
    Lp.compMeasurePreserving (g_chart.symm ∘
      (graphFlattening ψ_loc hchart.lipschitzWith.continuous).symm) hmp g_U
  refine ⟨u_fl, ?_, ?_⟩
  · have hnorm_fl : ‖u_fl‖ = ‖g_U‖ := Lp.norm_compMeasurePreserving g_U hmp
    have hnorm_U : ‖g_U‖ ≤ M * ‖Wkp.value 0 u‖ := by
      have h1 : eLpNorm ((Ω : Set _).indicator (fun y => η y * Wkp.value 0 u y)) 2
            (volume.restrict (U_chart : Set _)) ≤
          eLpNorm ((Ω : Set _).indicator (fun y => η y * Wkp.value 0 u y)) 2 volume :=
        eLpNorm_mono_measure _ Measure.restrict_le_self
      have h2 : eLpNorm ((Ω : Set _).indicator (fun y => η y * Wkp.value 0 u y)) 2 volume =
          eLpNorm (fun y => η y * Wkp.value 0 u y) 2 (volume.restrict (Ω : Set _)) :=
        eLpNorm_indicator_eq_eLpNorm_restrict Ω.isOpen.measurableSet.nullMeasurableSet
      have h3 : eLpNorm (fun y => η y * Wkp.value 0 u y) 2 (volume.restrict (Ω : Set _)) ≤
          eLpNorm (M • (Wkp.value 0 u : EuclideanSpace ℝ (Fin d) → ℝ)) 2
            (volume.restrict (Ω : Set _)) := by
        refine eLpNorm_mono_ae
          (hη_cd.continuous.aestronglyMeasurable.mul (Lp.aestronglyMeasurable _)) ?_
        filter_upwards with x
        rw [Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul,
          abs_of_nonneg hM0]
        exact mul_le_mul_of_nonneg_right (by simpa [Real.norm_eq_abs] using hM x) (abs_nonneg _)
      have h4 : eLpNorm (M • (Wkp.value 0 u : EuclideanSpace ℝ (Fin d) → ℝ)) 2
            (volume.restrict (Ω : Set _)) =
          ENNReal.ofReal M * eLpNorm (Wkp.value 0 u) 2 (volume.restrict (Ω : Set _)) := by
        rw [eLpNorm_const_smul, Real.eNorm_eq_ofReal hM0]
      have hle : eLpNorm g_U 2 (volume.restrict (U_chart : Set _)) ≤
          ENNReal.ofReal M * eLpNorm (Wkp.value 0 u) 2 (volume.restrict (Ω : Set _)) := by
        rw [eLpNorm_congr_ae hmem_ηu.coeFn_toLp]
        exact (h1.trans_eq h2).trans (h3.trans_eq h4)
      rw [Lp.norm_def, Lp.norm_def, ← ENNReal.toReal_ofReal hM0, ← ENNReal.toReal_mul]
      exact ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_ne_top _)) hle
    calc ‖(u_fl : Wkp volume H 2 0)‖ = ‖u_fl‖ := rfl
      _ = ‖g_U‖ := hnorm_fl
      _ ≤ M * ‖Wkp.value 0 u‖ := hnorm_U
      _ = M * ‖u‖ := by rw [Wkp.value_zero]
      _ ≤ (M + 1) * ‖u‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
  · have hc1 := Lp.coeFn_compMeasurePreserving g_U hmp
    have hc2 := hmp.quasiMeasurePreserving.ae hmem_ηu.coeFn_toLp
    filter_upwards [hc1, hc2] with z hz1 hz2
    rw [Wkp.value_zero, hz1]
    exact hz2

/-- Higher-order forward chart localization: lifts `u ∈ W^{m,2}(Ω)` (`m ≤ k + 2`) via a smooth
cutoff `η` supported in the chart cylinder to `u_fl ∈ W^{m,2}(H)` with a uniform linear norm
bound and exact a.e. value formula. -/
theorem exists_chart_forward_lift_wkp {k m : ℕ} (hm : m ≤ k + 2)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} {K : ℝ≥0} {L_fl : ℝ} (hL_fl : 0 ≤ L_fl)
    {g_chart : EuclideanSpace ℝ (Fin d) ≃ᵃⁱ[ℝ]
      WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1)))}
    {ψ_loc : EuclideanSpace ℝ (Fin (d - 1)) → ℝ} {a_c δ : ℝ}
    (hψ_cd : ContDiff ℝ (k + 2 : ℕ) ψ_loc)
    (hψ_bd : ∀ i, 1 ≤ i → i ≤ k + 2 →
      ∀ y, ‖iteratedFDeriv ℝ i ψ_loc y‖ ≤ L_fl)
    (hchart : (Ω : Set (EuclideanSpace ℝ (Fin d))).IsLipschitzChartWith K g_chart ψ_loc a_c δ)
    (η : EuclideanSpace ℝ (Fin d) → ℝ) (hη_cd : ContDiff ℝ ∞ η)
    (hη_supp : tsupport η ⊆ g_chart ⁻¹' normalCylinder a_c δ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ u : Wkp volume Ω 2 m,
        ∃ u_fl : Wkp volume (normalHalfSpace (E := EuclideanSpace ℝ (Fin (d - 1))) 0) 2 m,
          ‖u_fl‖ ≤ C * ‖u‖ ∧
          ∀ᵐ z ∂volume.restrict
            (normalHalfSpace (E := EuclideanSpace ℝ (Fin (d - 1))) 0 : Set _),
            Wkp.value m u_fl z =
              (Ω : Set _).indicator (fun x => η x * Wkp.value m u x)
                (g_chart.symm
                  ((graphFlattening ψ_loc hchart.lipschitzWith.continuous).symm z)) := by
  cases m with
  | zero => exact exists_chart_forward_lift_wkp_zero hchart η hη_cd hη_supp
  | succ n =>
    let E := EuclideanSpace ℝ (Fin (d - 1))
    let H := normalHalfSpace (E := E) 0
    let U_chart : Opens (EuclideanSpace ℝ (Fin d)) :=
      chartEpigraph g_chart hchart.lipschitzWith.continuous
    let epi := normalEpigraph ⟨ψ_loc, hψ_cd.continuous⟩
    have hη_cpt : HasCompactSupport η := hasCompactSupport_of_subset_cyl hη_supp
    have hη_bcd : IsBoundedContDiff (n + 1) η :=
      IsBoundedContDiff.of_hasCompactSupport (hη_cd.of_le (by simp)) hη_cpt
    have hcov : Wkp.IsChangeOfVariables (n + 1) H epi
        (graphFlattening ψ_loc hψ_cd.continuous).symm (1 + L_fl) 1 :=
      isChangeOfVariables_graphFlattening_symm (by omega) hL_fl
        (hψ_cd.of_le (by norm_cast)) (fun i hi1 him y => hψ_bd i hi1 (by omega) y)
    let M_ηL := wkpBoundedSMulL (Ω := Ω) (n + 1) hη_bcd
    let R_inL := Wkp.restrictL (mu := volume) (p := 2) (inf_le_left : Ω ⊓ U_chart ≤ Ω) (n + 1)
    let A_L := wkpCompAffineIsometryEquivL g_chart.symm
      (coe_normalEpigraph_preimage hψ_cd.continuous) (n + 1)
    let F_L := Wkp.compL (mu := volume) (p := 2) hcov
    let C_tot : ℝ := ‖F_L‖ * ‖A_L‖ * ‖R_inL‖ * ‖M_ηL‖ + 1
    refine ⟨C_tot, by positivity, fun u => ?_⟩
    let g1 : Wkp volume (Ω ⊓ U_chart) 2 (n + 1) := R_inL (M_ηL u)
    have hg1_ae : Wkp.value (n + 1) g1 =ᵐ[volume.restrict ((Ω ⊓ U_chart : Opens _) : Set _)]
        fun x => η x * Wkp.value (n + 1) u x := by
      have h1 := Wkp.value_restrictL_ae (inf_le_left : Ω ⊓ U_chart ≤ Ω) (n + 1) (M_ηL u)
      have h2 := ae_restrict_of_ae_restrict_of_subset
        (SetLike.coe_subset_coe.mpr (inf_le_left : Ω ⊓ U_chart ≤ Ω))
        (value_wkpBoundedSMulL_ae (Ω := Ω) (n + 1) hη_bcd u)
      filter_upwards [h1, h2] with x hx1 hx2
      rw [hx1, hx2]
    have hg1_zero : ∀ᵐ x ∂volume.restrict ((Ω ⊓ U_chart : Opens _) : Set _),
        x ∉ tsupport η → Wkp.value (n + 1) g1 x = 0 := by
      filter_upwards [hg1_ae] with x hx hnot
      rw [hx, image_eq_zero_of_notMem_tsupport hnot, zero_mul]
    have hsub_ext : (U_chart : Set _) ∩ tsupport η ⊆ (Ω ⊓ U_chart : Opens _) :=
      fun _ hx => ⟨chartEpigraph_inter_tsupport_sub hchart hη_supp hx, hx.1⟩
    have hex := exists_wkp_extendByZero_of_isClosed_norm_le
      (Ω := Ω ⊓ U_chart) (V := U_chart) (isClosed_tsupport η) hsub_ext (n + 1) g1 hg1_zero
    rcases hex with ⟨g2, hg2_ae, hg2_norm⟩
    let u_fl : Wkp volume H 2 (n + 1) := F_L (A_L g2)
    refine ⟨u_fl, ?_, ?_⟩
    · calc ‖u_fl‖
          ≤ ‖F_L‖ * ‖A_L g2‖ := F_L.le_opNorm _
        _ ≤ ‖F_L‖ * (‖A_L‖ * ‖g2‖) :=
            mul_le_mul_of_nonneg_left (A_L.le_opNorm _) (norm_nonneg _)
        _ ≤ ‖F_L‖ * (‖A_L‖ * ‖g1‖) := by gcongr
        _ ≤ ‖F_L‖ * (‖A_L‖ * (‖R_inL‖ * ‖M_ηL u‖)) := by
            gcongr; exact R_inL.le_opNorm _
        _ ≤ ‖F_L‖ * (‖A_L‖ * (‖R_inL‖ * (‖M_ηL‖ * ‖u‖))) := by
            gcongr; exact M_ηL.le_opNorm _
        _ = (‖F_L‖ * ‖A_L‖ * ‖R_inL‖ * ‖M_ηL‖) * ‖u‖ := by ring
        _ ≤ C_tot * ‖u‖ :=
            mul_le_mul_of_nonneg_right (by dsimp only [C_tot]; linarith) (norm_nonneg _)
    · have hmp_fl := measurePreserving_graphFlattening_symm_halfSpace hψ_cd.continuous
      have hmp_g : MeasurePreserving g_chart.symm (volume.restrict (epi : Set _))
          (volume.restrict (U_chart : Set _)) :=
        (coe_normalEpigraph_preimage hψ_cd.continuous) ▸
          g_chart.symm.measurePreserving.restrict_preimage U_chart.isOpen.measurableSet
      have hF_ae := Wkp.value_compL_ae hcov (A_L g2)
      have hA_ae := hmp_fl.quasiMeasurePreserving.ae
        (value_wkpCompAffineIsometryEquivL_ae g_chart.symm
          (coe_normalEpigraph_preimage hψ_cd.continuous) (n + 1) g2)
      have hg2_p := (hmp_g.comp hmp_fl).quasiMeasurePreserving.ae hg2_ae
      have hg1_p := (hmp_g.comp hmp_fl).quasiMeasurePreserving.ae
        (ae_restrict_of_ae ((ae_restrict_iff' (Ω ⊓ U_chart).isOpen.measurableSet).1 hg1_ae))
      filter_upwards [hF_ae, hA_ae, hg2_p, hg1_p,
        ae_restrict_mem H.isOpen.measurableSet] with z hz2 hz3 hz4 hz5 hzH
      dsimp only [Function.comp_apply] at hz4
      rw [hz2, hz3, hz4]
      let x := g_chart.symm ((graphFlattening ψ_loc hψ_cd.continuous).symm z)
      have hxU : x ∈ (U_chart : Set _) := by
        dsimp only [U_chart, x]
        rw [coe_chartEpigraph_preimage hψ_cd.continuous, Set.mem_preimage,
          g_chart.apply_symm_apply, SetLike.mem_coe, mem_normalEpigraph, graphFlattening_symm_apply]
        simp only [ContinuousMap.coe_mk]
        have hzH' : 0 < z.fst := by simpa [H, mem_normalHalfSpace] using hzH
        change ψ_loc z.snd < z.fst + ψ_loc z.snd
        linarith
      by_cases hxΩ : x ∈ (Ω : Set _)
      · have hxOU : x ∈ (Ω ⊓ U_chart : Opens _) := ⟨hxΩ, hxU⟩
        have hz5' : Wkp.value (n + 1) g1 x = η x * Wkp.value (n + 1) u x := by
          simpa only [Function.comp_apply] using hz5 hxOU
        rw [indicator_of_mem hxOU, indicator_of_mem hxΩ, hz5']
      · have hxOU : x ∉ (Ω ⊓ U_chart : Opens _) := fun h => hxΩ h.1
        rw [indicator_of_notMem hxOU, indicator_of_notMem hxΩ]

/-- Backward higher-order chart pullback from `normalHalfSpace 0` to `V ⊓ Ω`,
for `1 ≤ m ≤ k + 2`, provided `V ⊓ Ω` lies in `chartEpigraph g_chart`. -/
def chartPullbackWkpL {k m : ℕ} (hm1 : 1 ≤ m) (hmk : m ≤ k + 2)
    {Ω V : Opens (EuclideanSpace ℝ (Fin d))} {L_fl : ℝ} (hL_fl : 0 ≤ L_fl)
    {g_chart : EuclideanSpace ℝ (Fin d) ≃ᵃⁱ[ℝ]
      WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1)))}
    {ψ_loc : EuclideanSpace ℝ (Fin (d - 1)) → ℝ}
    (hψ_cd : ContDiff ℝ (k + 2 : ℕ) ψ_loc)
    (hψ_bd : ∀ i, 1 ≤ i → i ≤ k + 2 →
      ∀ y, ‖iteratedFDeriv ℝ i ψ_loc y‖ ≤ L_fl)
    (hVO_sub : V ⊓ Ω ≤ chartEpigraph g_chart hψ_cd.continuous) :
    Wkp volume (normalHalfSpace (E := EuclideanSpace ℝ (Fin (d - 1))) 0) 2 m →L[ℝ]
      Wkp volume (V ⊓ Ω) 2 m :=
  have hcov : Wkp.IsChangeOfVariables m (normalEpigraph ⟨ψ_loc, hψ_cd.continuous⟩)
      (normalHalfSpace (E := EuclideanSpace ℝ (Fin (d - 1))) 0)
      (graphFlattening ψ_loc hψ_cd.continuous) (1 + L_fl) 1 :=
    isChangeOfVariables_graphFlattening hm1 hL_fl (hψ_cd.of_le (by norm_cast))
      (fun i hi1 him y => hψ_bd i hi1 (by omega) y)
  (Wkp.restrictL (mu := volume) (p := 2) hVO_sub m).comp <|
    (wkpCompAffineIsometryEquivL g_chart (coe_chartEpigraph_preimage hψ_cd.continuous) m).comp
      (Wkp.compL (mu := volume) (p := 2) hcov)

/-- Pointwise a.e. value formula for `chartPullbackWkpL`. -/
theorem value_chartPullbackWkpL_ae {k m : ℕ} (hm1 : 1 ≤ m) (hmk : m ≤ k + 2)
    {Ω V : Opens (EuclideanSpace ℝ (Fin d))} {L_fl : ℝ} (hL_fl : 0 ≤ L_fl)
    {g_chart : EuclideanSpace ℝ (Fin d) ≃ᵃⁱ[ℝ]
      WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1)))}
    {ψ_loc : EuclideanSpace ℝ (Fin (d - 1)) → ℝ}
    (hψ_cd : ContDiff ℝ (k + 2 : ℕ) ψ_loc)
    (hψ_bd : ∀ i, 1 ≤ i → i ≤ k + 2 →
      ∀ y, ‖iteratedFDeriv ℝ i ψ_loc y‖ ≤ L_fl)
    (hVO_sub : V ⊓ Ω ≤ chartEpigraph g_chart hψ_cd.continuous)
    (u : Wkp volume (normalHalfSpace (E := EuclideanSpace ℝ (Fin (d - 1))) 0) 2 m) :
    ∀ᵐ x ∂volume.restrict ((V ⊓ Ω : Opens _) : Set (EuclideanSpace ℝ (Fin d))),
      Wkp.value m (chartPullbackWkpL hm1 hmk hL_fl hψ_cd hψ_bd hVO_sub u) x =
        Wkp.value m u (graphFlattening ψ_loc hψ_cd.continuous (g_chart x)) := by
  let U_chart := chartEpigraph g_chart hψ_cd.continuous
  let epi := normalEpigraph ⟨ψ_loc, hψ_cd.continuous⟩
  have hcov : Wkp.IsChangeOfVariables m epi
      (normalHalfSpace (E := EuclideanSpace ℝ (Fin (d - 1))) 0)
      (graphFlattening ψ_loc hψ_cd.continuous) (1 + L_fl) 1 :=
    isChangeOfVariables_graphFlattening hm1 hL_fl (hψ_cd.of_le (by norm_cast))
      (fun i hi1 him y => hψ_bd i hi1 (by omega) y)
  let u_epi := Wkp.compL (mu := volume) (p := 2) hcov u
  let u_U := wkpCompAffineIsometryEquivL g_chart (coe_chartEpigraph_preimage hψ_cd.continuous) m
    u_epi
  have h1 := Wkp.value_restrictL_ae hVO_sub m u_U
  have h2 := ae_restrict_of_ae_restrict_of_subset (SetLike.coe_subset_coe.mpr hVO_sub)
    (value_wkpCompAffineIsometryEquivL_ae g_chart
      (coe_chartEpigraph_preimage hψ_cd.continuous) m u_epi)
  have hmp_g : MeasurePreserving g_chart (volume.restrict (U_chart : Set _))
      (volume.restrict (epi : Set _)) :=
    (coe_chartEpigraph_preimage hψ_cd.continuous) ▸
      g_chart.measurePreserving.restrict_preimage epi.isOpen.measurableSet
  have h3 := ae_restrict_of_ae_restrict_of_subset (SetLike.coe_subset_coe.mpr hVO_sub)
    (hmp_g.quasiMeasurePreserving.ae (Wkp.value_compL_ae hcov u))
  filter_upwards [h1, h2, h3] with x hx1 hx2 hx3
  change Wkp.value m (Wkp.restrictL hVO_sub m u_U) x = _
  rw [hx1, hx2]
  exact hx3

private theorem graphFlattening_coe_eq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {ψ : E → ℝ} (hcont : Continuous ψ) :
    (⇑(graphFlattening ψ hcont) : WithLp 2 (ℝ × E) → WithLp 2 (ℝ × E)) =
      (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E).symm ∘
        fun p : WithLp 2 (ℝ × E) => (p.fst - ψ p.snd, WithLp.sndL 2 ℝ ℝ E p) := by
  funext p
  apply WithLp.ofLp_injective 2
  ext <;> simp [graphFlattening_apply]

private theorem graphFlattening_symm_coe_eq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {ψ : E → ℝ} (hcont : Continuous ψ) :
    (⇑(graphFlattening ψ hcont).symm : WithLp 2 (ℝ × E) → WithLp 2 (ℝ × E)) =
      (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E).symm ∘
        fun p : WithLp 2 (ℝ × E) => (p.fst + ψ p.snd, WithLp.sndL 2 ℝ ℝ E p) := by
  funext p
  apply WithLp.ofLp_injective 2
  ext <;> simp [graphFlattening_symm_apply]

private theorem shearGrad_adjoint_fderiv_symm {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {ψ : E → ℝ} (hcont : Continuous ψ) (z : WithLp 2 (ℝ × E))
    (hdψ : DifferentiableAt ℝ ψ z.snd) (v : WithLp 2 (ℝ × E)) :
    shearGrad (_root_.gradient ψ z.snd)
      (ContinuousLinearMap.adjoint (fderiv ℝ (graphFlattening ψ hcont).symm z) v) = v := by
  let y := (graphFlattening ψ hcont).symm z
  have hysnd : y.snd = z.snd := by simp [y]
  have hdψ_y : DifferentiableAt ℝ ψ y.snd := by rwa [hysnd]
  have hd_fl : DifferentiableAt ℝ (graphFlattening ψ hcont) y := by
    rw [graphFlattening_coe_eq hcont]
    have hfst : DifferentiableAt ℝ (fun p : WithLp 2 (ℝ × E) => p.fst - ψ p.snd) y :=
      (WithLp.fstL 2 ℝ ℝ E).differentiableAt.sub
        (hdψ_y.comp y (WithLp.sndL 2 ℝ ℝ E).differentiableAt)
    exact (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E).symm.differentiableAt.comp y
      (hfst.prodMk (WithLp.sndL 2 ℝ ℝ E).differentiableAt)
  have hd_symm : DifferentiableAt ℝ (graphFlattening ψ hcont).symm z := by
    rw [graphFlattening_symm_coe_eq hcont]
    have hfst : DifferentiableAt ℝ (fun p : WithLp 2 (ℝ × E) => p.fst + ψ p.snd) z :=
      (WithLp.fstL 2 ℝ ℝ E).differentiableAt.add
        (hdψ.comp z (WithLp.sndL 2 ℝ ℝ E).differentiableAt)
    exact (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E).symm.differentiableAt.comp z
      (hfst.prodMk (WithLp.sndL 2 ℝ ℝ E).differentiableAt)
  have hfy : graphFlattening ψ hcont y = z := Homeomorph.apply_symm_apply _ z
  have hcomp_id : (fderiv ℝ (graphFlattening ψ hcont).symm z).comp
      (fderiv ℝ (graphFlattening ψ hcont) y) =
      ContinuousLinearMap.id ℝ (WithLp 2 (ℝ × E)) := by
    have h1 : HasFDerivAt (graphFlattening ψ hcont).symm
        (fderiv ℝ (graphFlattening ψ hcont).symm z) (graphFlattening ψ hcont y) := by
      rw [hfy]; exact hd_symm.hasFDerivAt
    have h := (h1.comp y hd_fl.hasFDerivAt).fderiv
    have hid : (graphFlattening ψ hcont).symm ∘ (graphFlattening ψ hcont) = id := by
      funext p; exact Homeomorph.symm_apply_apply _ p
    rw [hid, fderiv_id] at h
    exact h.symm
  refine ext_inner_right ℝ fun w => ?_
  have hadj := adjoint_fderiv_graphFlattening_eq_shearGrad hcont hdψ_y
    (ContinuousLinearMap.adjoint (fderiv ℝ (graphFlattening ψ hcont).symm z) v)
  rw [← hysnd, ← hadj, ContinuousLinearMap.adjoint_inner_left,
    ContinuousLinearMap.adjoint_inner_left]
  have hact : (fderiv ℝ (graphFlattening ψ hcont).symm z)
      (fderiv ℝ (graphFlattening ψ hcont) y w) = w :=
    congrArg (fun L : WithLp 2 (ℝ × E) →L[ℝ] WithLp 2 (ℝ × E) => L w) hcomp_id
  rw [hact]

/-- Smoothness and shear-gradient identity for a flattened smooth chart cutoff
`η_fl z = η (g_chart.symm (fl.symm z))`. -/
theorem isBoundedContDiff_chartCutoff {k : ℕ}
    {g_chart : EuclideanSpace ℝ (Fin d) ≃ᵃⁱ[ℝ]
      WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1)))}
    {ψ_loc : EuclideanSpace ℝ (Fin (d - 1)) → ℝ} {a_c δ : ℝ}
    (hψ_cd : ContDiff ℝ (k + 2 : ℕ) ψ_loc)
    {η : EuclideanSpace ℝ (Fin d) → ℝ} (hη_cd : ContDiff ℝ ∞ η)
    (hη_supp : tsupport η ⊆ g_chart ⁻¹' normalCylinder a_c δ) :
    let η_fl : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))) → ℝ :=
      fun z => η (g_chart.symm ((graphFlattening ψ_loc hψ_cd.continuous).symm z))
    IsBoundedContDiff (k + 2) η_fl ∧
    ∀ z, g_chart.linearIsometryEquiv
      (_root_.gradient η (g_chart.symm ((graphFlattening ψ_loc hψ_cd.continuous).symm z))) =
      shearGrad (_root_.gradient ψ_loc z.snd) (_root_.gradient η_fl z) := by
  intro η_fl
  let fl := graphFlattening ψ_loc hψ_cd.continuous
  have hfl_symm_cd : ContDiff ℝ (k + 2 : ℕ) (⇑fl.symm) := by
    rw [graphFlattening_symm_coe_eq hψ_cd.continuous]
    have hfst : ContDiff ℝ (k + 2 : ℕ)
        (fun z : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))) => z.fst + ψ_loc z.snd) :=
      (WithLp.fstL 2 ℝ ℝ _).contDiff.add (hψ_cd.comp (WithLp.sndL 2 ℝ ℝ _).contDiff)
    have hprod := hfst.prodMk (WithLp.sndL 2 ℝ ℝ _).contDiff
    exact (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ _).symm.contDiff.comp hprod
  have hη_fl_cd : ContDiff ℝ (k + 2 : ℕ) η_fl :=
    (hη_cd.of_le (by simp)).comp
      (((contDiff_affineIsometryEquiv g_chart.symm).of_le (by simp)).comp hfl_symm_cd)
  have hη_cpt : HasCompactSupport η := hasCompactSupport_of_subset_cyl hη_supp
  have hη_fl_cpt : HasCompactSupport η_fl :=
    (hη_cpt.comp_homeomorph g_chart.symm.toHomeomorph).comp_homeomorph fl.symm
  refine ⟨IsBoundedContDiff.of_hasCompactSupport hη_fl_cd hη_fl_cpt, fun z => ?_⟩
  let x := g_chart.symm (fl.symm z)
  have hk2_ne : ((k + 2 : ℕ) : WithTop ℕ∞) ≠ 0 := by norm_cast
  have hdψ : DifferentiableAt ℝ ψ_loc z.snd :=
    (hψ_cd.differentiable hk2_ne).differentiableAt
  have hd_symm : DifferentiableAt ℝ (⇑fl.symm) z :=
    (hfl_symm_cd.differentiable hk2_ne).differentiableAt
  have hd_g : HasFDerivAt (⇑g_chart.symm)
      (g_chart.symm.linearIsometryEquiv.toLinearIsometry.toContinuousLinearMap) (fl.symm z) :=
    hasFDerivAt_affineIsometryEquiv g_chart.symm (fl.symm z)
  have hd_η : DifferentiableAt ℝ η x := (hη_cd.differentiable (by simp)).differentiableAt
  have hfderiv_fl : fderiv ℝ η_fl z =
      (fderiv ℝ η x).comp
        ((g_chart.symm.linearIsometryEquiv.toLinearIsometry.toContinuousLinearMap).comp
          (fderiv ℝ (⇑fl.symm) z)) :=
    (hd_η.hasFDerivAt.comp z (hd_g.comp z hd_symm.hasFDerivAt)).fderiv
  have hgrad_eq : _root_.gradient η_fl z =
      ContinuousLinearMap.adjoint (fderiv ℝ (⇑fl.symm) z)
        (g_chart.linearIsometryEquiv (_root_.gradient η x)) := by
    refine ext_inner_right ℝ fun v => ?_
    rw [inner_gradient_left, hfderiv_fl, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.comp_apply, ← inner_gradient_left,
      ContinuousLinearMap.adjoint_inner_left]
    change ⟪_root_.gradient η x,
      g_chart.linearIsometryEquiv.symm (fderiv ℝ (⇑fl.symm) z v)⟫_ℝ = _
    rw [← g_chart.linearIsometryEquiv.inner_map_map, LinearIsometryEquiv.apply_symm_apply]
  rw [hgrad_eq]
  exact (shearGrad_adjoint_fderiv_symm hψ_cd.continuous z hdψ _).symm

/-- Exact a.e. gradient formula for `chartPullbackTestL`: inside `chartEpigraph ⊓ Ω`,
`g_chart.linearIsometryEquiv` gives `η_Ω • shearGrad (∇ ψ_loc) (∇ w) + w • g_chart.lin (∇ η_Ω)`,
and outside it vanishes. -/
theorem gradient_chartPullbackTestL_ae {k : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} {K : ℝ≥0}
    {g_chart : EuclideanSpace ℝ (Fin d) ≃ᵃⁱ[ℝ]
      WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1)))}
    {ψ_loc : EuclideanSpace ℝ (Fin (d - 1)) → ℝ} {a_c δ M_η : ℝ}
    (hψ_cd : ContDiff ℝ (k + 2 : ℕ) ψ_loc)
    (hchart : (Ω : Set (EuclideanSpace ℝ (Fin d))).IsLipschitzChartWith K g_chart ψ_loc a_c δ)
    (η_Ω : EuclideanSpace ℝ (Fin d) → ℝ) (hη_cd : ContDiff ℝ ∞ η_Ω)
    (hM_η : 0 ≤ M_η) (hη_bd : ∀ x, |η_Ω x| ≤ M_η)
    (hη_grad : ∀ x, ‖∇ η_Ω x‖ ≤ M_η)
    (hη_supp : tsupport η_Ω ⊆ g_chart ⁻¹' normalCylinder a_c δ)
    (w : W1p volume (normalHalfSpace (E := EuclideanSpace ℝ (Fin (d - 1))) 0) 2) :
    ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
      g_chart.linearIsometryEquiv
        (W1p.gradient (chartPullbackTestL hchart η_Ω hη_cd hM_η hη_bd hη_grad hη_supp w) x) =
        (chartEpigraph g_chart hchart.lipschitzWith.continuous : Set _).indicator
          (fun y =>
            let z := graphFlattening ψ_loc hchart.lipschitzWith.continuous (g_chart y)
            η_Ω y • shearGrad (_root_.gradient ψ_loc z.snd) (W1p.gradient w z) +
              W1p.value w z • g_chart.linearIsometryEquiv (∇ η_Ω y)) x := by
  let U_chart : Opens (EuclideanSpace ℝ (Fin d)) :=
    chartEpigraph g_chart hchart.lipschitzWith.continuous
  let epi := normalEpigraph ⟨ψ_loc, hchart.lipschitzWith.continuous⟩
  have hU_eq : (U_chart : Set (EuclideanSpace ℝ (Fin d))) = g_chart ⁻¹' epi :=
    coe_chartEpigraph_preimage hchart.lipschitzWith.continuous
  have hsub : (Ω : Set (EuclideanSpace ℝ (Fin d))) ∩ tsupport η_Ω ⊆
      (U_chart ⊓ Ω : Opens _) :=
    fun _ hx => ⟨omega_inter_tsupport_sub_chartEpigraph hchart hη_supp hx, hx.1⟩
  let w_epi := (W1p.normalEpigraphEquivL (p := 2)
    (φ := ⟨ψ_loc, hchart.lipschitzWith.continuous⟩) hchart.lipschitzWith).symm w
  let w_U := W1p.compAffineIsometryEquivL g_chart hU_eq w_epi
  let w_in := W1p.restrictL (inf_le_left : U_chart ⊓ Ω ≤ U_chart) w_U
  let w_loc := W1p.localizeL (inf_le_right : U_chart ⊓ Ω ≤ Ω) η_Ω hη_cd hM_η
    (fun x _ => hη_bd x) (fun x _ => hη_grad x) hsub w_in
  have hmp_g : MeasurePreserving g_chart (volume.restrict (U_chart : Set _))
      (volume.restrict (epi : Set _)) :=
    hU_eq ▸ g_chart.measurePreserving.restrict_preimage epi.isOpen.measurableSet
  have heq : chartPullbackTestL hchart η_Ω hη_cd hM_η hη_bd hη_grad hη_supp w = w_loc := by
    refine W1p.ext_value (Lp.ext ?_)
    have hv1 := value_chartPullbackTestL_ae hchart η_Ω hη_cd hM_η hη_bd hη_grad hη_supp w
    have hv2 := W1p.value_localizeL_ae (inf_le_right : U_chart ⊓ Ω ≤ Ω) hη_cd hM_η
      (fun x _ => hη_bd x) (fun x _ => hη_grad x) hsub w_in
    have hvr := W1p.value_restrictL_ae (inf_le_left : U_chart ⊓ Ω ≤ U_chart) w_U
    have hvg := ae_restrict_of_ae_restrict_of_subset
      (SetLike.coe_subset_coe.mpr (inf_le_left : U_chart ⊓ Ω ≤ U_chart))
      (W1p.value_compAffineIsometryEquivL_ae g_chart hU_eq w_epi)
    have hvf := ae_restrict_of_ae_restrict_of_subset
      (SetLike.coe_subset_coe.mpr (inf_le_left : U_chart ⊓ Ω ≤ U_chart))
      (hmp_g.quasiMeasurePreserving.ae
        (W1p.value_normalEpigraphEquivL_symm_ae (p := 2)
          (φ := ⟨ψ_loc, hchart.lipschitzWith.continuous⟩) hchart.lipschitzWith w))
    have hwin_ae : ∀ᵐ x ∂volume.restrict (Ω : Set _), x ∈ (U_chart ⊓ Ω : Opens _) →
        W1p.value w_in x =
          W1p.value w (graphFlattening ψ_loc hchart.lipschitzWith.continuous (g_chart x)) := by
      have hall : ∀ᵐ x ∂volume.restrict ((U_chart ⊓ Ω : Opens _) : Set _),
          W1p.value w_in x =
            W1p.value w (graphFlattening ψ_loc hchart.lipschitzWith.continuous (g_chart x)) := by
        filter_upwards [hvr, hvg, hvf] with x h1 h2 h3
        rw [h1, h2]; exact h3
      exact (ae_restrict_iff' (U_chart ⊓ Ω).isOpen.measurableSet).1 hall
        |> ae_restrict_of_ae
    filter_upwards [hv1, hv2, hwin_ae, ae_restrict_mem Ω.isOpen.measurableSet]
      with x h1 h2 h3 hxΩ
    rw [h1, h2]
    by_cases hxU : x ∈ (U_chart : Set _)
    · have hxUΩ : x ∈ (U_chart ⊓ Ω : Opens _) := ⟨hxU, hxΩ⟩
      rw [indicator_of_mem hxU, indicator_of_mem hxUΩ, smul_eq_mul, h3 hxUΩ]
    · rw [indicator_of_notMem hxU,
        indicator_of_notMem (fun h : x ∈ (U_chart ⊓ Ω : Opens _) => hxU h.1)]
  rw [heq]
  have hgloc := W1p.gradient_localizeL_ae (inf_le_right : U_chart ⊓ Ω ≤ Ω) hη_cd hM_η
    (fun x _ => hη_bd x) (fun x _ => hη_grad x) hsub w_in
  have hvr := W1p.value_restrictL_ae (inf_le_left : U_chart ⊓ Ω ≤ U_chart) w_U
  have hvg := ae_restrict_of_ae_restrict_of_subset
    (SetLike.coe_subset_coe.mpr (inf_le_left : U_chart ⊓ Ω ≤ U_chart))
    (W1p.value_compAffineIsometryEquivL_ae g_chart hU_eq w_epi)
  have hvf := ae_restrict_of_ae_restrict_of_subset
    (SetLike.coe_subset_coe.mpr (inf_le_left : U_chart ⊓ Ω ≤ U_chart))
    (hmp_g.quasiMeasurePreserving.ae
      (W1p.value_normalEpigraphEquivL_symm_ae (p := 2)
        (φ := ⟨ψ_loc, hchart.lipschitzWith.continuous⟩) hchart.lipschitzWith w))
  have hgr := W1p.gradient_restrictL_ae (inf_le_left : U_chart ⊓ Ω ≤ U_chart) w_U
  have hgg := ae_restrict_of_ae_restrict_of_subset
    (SetLike.coe_subset_coe.mpr (inf_le_left : U_chart ⊓ Ω ≤ U_chart))
    (W1p.gradient_compAffineIsometryEquivL_ae g_chart hU_eq w_epi)
  have hgf := ae_restrict_of_ae_restrict_of_subset
    (SetLike.coe_subset_coe.mpr (inf_le_left : U_chart ⊓ Ω ≤ U_chart))
    (hmp_g.quasiMeasurePreserving.ae
      (W1p.gradient_normalEpigraphEquivL_symm_ae (p := 2)
        (φ := ⟨ψ_loc, hchart.lipschitzWith.continuous⟩) hchart.lipschitzWith w))
  have hk2_ne : ((k + 2 : ℕ) : WithTop ℕ∞) ≠ 0 := by norm_cast
  have hall_in : ∀ᵐ x ∂volume.restrict (Ω : Set _), x ∈ (U_chart ⊓ Ω : Opens _) →
      W1p.value w_in x =
        W1p.value w (graphFlattening ψ_loc hchart.lipschitzWith.continuous (g_chart x)) ∧
      g_chart.linearIsometryEquiv (W1p.gradient w_in x) =
        shearGrad (_root_.gradient ψ_loc
            (graphFlattening ψ_loc hchart.lipschitzWith.continuous (g_chart x)).snd)
          (W1p.gradient w
            (graphFlattening ψ_loc hchart.lipschitzWith.continuous (g_chart x))) := by
    have h0 : ∀ᵐ x ∂volume.restrict ((U_chart ⊓ Ω : Opens _) : Set _),
        W1p.value w_in x =
          W1p.value w (graphFlattening ψ_loc hchart.lipschitzWith.continuous (g_chart x)) ∧
        g_chart.linearIsometryEquiv (W1p.gradient w_in x) =
          shearGrad (_root_.gradient ψ_loc
              (graphFlattening ψ_loc hchart.lipschitzWith.continuous (g_chart x)).snd)
            (W1p.gradient w
              (graphFlattening ψ_loc hchart.lipschitzWith.continuous (g_chart x))) := by
      filter_upwards [hvr, hvg, hvf, hgr, hgg, hgf] with x h1 h2 h3 h4 h5 h6
      refine ⟨by rw [h1, h2]; exact h3, ?_⟩
      rw [h4, h5, LinearIsometryEquiv.apply_symm_apply]
      have h6' : W1p.gradient w_epi (g_chart x) =
          ContinuousLinearMap.adjoint
            (fderiv ℝ (graphFlattening ψ_loc hchart.lipschitzWith.continuous) (g_chart x))
            (W1p.gradient w
              (graphFlattening ψ_loc hchart.lipschitzWith.continuous (g_chart x))) := h6
      rw [h6']
      have hdψ : DifferentiableAt ℝ ψ_loc (g_chart x).snd :=
        (hψ_cd.differentiable hk2_ne).differentiableAt
      have hsh := adjoint_fderiv_graphFlattening_eq_shearGrad hchart.lipschitzWith.continuous hdψ
        (W1p.gradient w (graphFlattening ψ_loc hchart.lipschitzWith.continuous (g_chart x)))
      have hsnd : (graphFlattening ψ_loc hchart.lipschitzWith.continuous (g_chart x)).snd =
          (g_chart x).snd := by simp
      rw [hsnd]
      exact hsh
    exact ae_restrict_of_ae ((ae_restrict_iff' (U_chart ⊓ Ω).isOpen.measurableSet).1 h0)
  filter_upwards [hgloc, hall_in, ae_restrict_mem Ω.isOpen.measurableSet] with x hloc hin hxΩ
  rw [hloc]
  by_cases hxU : x ∈ (U_chart : Set _)
  · obtain ⟨hv_eq, hg_eq⟩ := hin ⟨hxU, hxΩ⟩
    rw [indicator_of_mem (⟨hxU, hxΩ⟩ : x ∈ (U_chart ⊓ Ω : Opens _)), indicator_of_mem hxU,
      map_add, map_smul, map_smul, hv_eq, hg_eq]
  · rw [indicator_of_notMem (fun h : x ∈ (U_chart ⊓ Ω : Opens _) => hxU h.1),
      indicator_of_notMem hxU, map_zero]

/-- On an open set `W₁` where the outer cutoff `η₂` is identically `1`, the sheared gradient of
`chartForwardLocalizeL ... η₂ u` agrees a.e. with `g_chart.lin (W1p.gradient u)`. -/
theorem gradient_chartForwardLocalizeL_on_ae {k : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} {K : ℝ≥0}
    {g_chart : EuclideanSpace ℝ (Fin d) ≃ᵃⁱ[ℝ]
      WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1)))}
    {ψ_loc : EuclideanSpace ℝ (Fin (d - 1)) → ℝ} {a_c δ M₂ : ℝ}
    (hψ_cd : ContDiff ℝ (k + 2 : ℕ) ψ_loc)
    (hchart : (Ω : Set (EuclideanSpace ℝ (Fin d))).IsLipschitzChartWith K g_chart ψ_loc a_c δ)
    (η₂ : EuclideanSpace ℝ (Fin d) → ℝ) (hη₂_cd : ContDiff ℝ ∞ η₂)
    (hM₂ : 0 ≤ M₂) (hη₂_bd : ∀ x, |η₂ x| ≤ M₂)
    (hη₂_grad : ∀ x, ‖∇ η₂ x‖ ≤ M₂)
    (hη₂_supp : tsupport η₂ ⊆ g_chart ⁻¹' normalCylinder a_c δ)
    {W₁ : Set (EuclideanSpace ℝ (Fin d))} (hW₁_open : IsOpen W₁)
    (hη₂_one : ∀ x ∈ W₁, η₂ x = 1)
    (u : W1p volume Ω 2) :
    ∀ᵐ z ∂volume.restrict
      (normalHalfSpace (E := EuclideanSpace ℝ (Fin (d - 1))) 0 : Set _),
      let x := g_chart.symm ((graphFlattening ψ_loc hchart.lipschitzWith.continuous).symm z)
      x ∈ W₁ →
        W1p.value (chartForwardLocalizeL hchart η₂ hη₂_cd hM₂ hη₂_bd hη₂_grad
          hη₂_supp u) z = W1p.value u x ∧
        shearGrad (_root_.gradient ψ_loc z.snd)
          (W1p.gradient (chartForwardLocalizeL hchart η₂ hη₂_cd hM₂ hη₂_bd hη₂_grad
            hη₂_supp u) z) =
          g_chart.linearIsometryEquiv (W1p.gradient u x) := by
  let E := EuclideanSpace ℝ (Fin (d - 1))
  let H := normalHalfSpace (E := E) 0
  let U_chart : Opens (EuclideanSpace ℝ (Fin d)) :=
    chartEpigraph g_chart hchart.lipschitzWith.continuous
  let epi := normalEpigraph ⟨ψ_loc, hchart.lipschitzWith.continuous⟩
  have hsub : (U_chart : Set _) ∩ tsupport η₂ ⊆ (Ω ⊓ U_chart : Opens _) :=
    fun _ hx => ⟨chartEpigraph_inter_tsupport_sub hchart hη₂_supp hx, hx.1⟩
  let u_in := W1p.restrictL (inf_le_left : Ω ⊓ U_chart ≤ Ω) u
  let u_U := W1p.localizeL (inf_le_right : Ω ⊓ U_chart ≤ U_chart) η₂ hη₂_cd hM₂
    (fun x _ => hη₂_bd x) (fun x _ => hη₂_grad x) hsub u_in
  let u_epi := W1p.compAffineIsometryEquivL g_chart.symm
    (coe_normalEpigraph_preimage hchart.lipschitzWith.continuous) u_U
  let u_H := W1p.normalEpigraphEquivL (p := 2)
    (φ := ⟨ψ_loc, hchart.lipschitzWith.continuous⟩) hchart.lipschitzWith u_epi
  have hmp_fl := measurePreserving_graphFlattening_symm_halfSpace hchart.lipschitzWith.continuous
  have hmp_g : MeasurePreserving g_chart.symm (volume.restrict (epi : Set _))
      (volume.restrict (U_chart : Set _)) :=
    (coe_normalEpigraph_preimage hchart.lipschitzWith.continuous) ▸
      g_chart.symm.measurePreserving.restrict_preimage U_chart.isOpen.measurableSet
  have hmp := hmp_g.comp hmp_fl
  have heq :
      chartForwardLocalizeL hchart η₂ hη₂_cd hM₂ hη₂_bd hη₂_grad
        hη₂_supp u = u_H := by
    refine W1p.ext_value (Lp.ext ?_)
    have hv0 :=
      value_chartForwardLocalizeL_ae hchart η₂ hη₂_cd hM₂ hη₂_bd
        hη₂_grad hη₂_supp u
    have hvf := W1p.value_normalEpigraphEquivL_ae (p := 2)
      (φ := ⟨ψ_loc, hchart.lipschitzWith.continuous⟩) hchart.lipschitzWith u_epi
    have hvg := hmp_fl.quasiMeasurePreserving.ae
      (W1p.value_compAffineIsometryEquivL_ae g_chart.symm
        (coe_normalEpigraph_preimage hchart.lipschitzWith.continuous) u_U)
    have hvloc := hmp.quasiMeasurePreserving.ae
      (W1p.value_localizeL_ae (inf_le_right : Ω ⊓ U_chart ≤ U_chart) hη₂_cd hM₂
        (fun x _ => hη₂_bd x) (fun x _ => hη₂_grad x) hsub u_in)
    have hvr := hmp.quasiMeasurePreserving.ae
      (ae_restrict_of_ae ((ae_restrict_iff' (Ω ⊓ U_chart).isOpen.measurableSet).1
        (W1p.value_restrictL_ae (inf_le_left : Ω ⊓ U_chart ≤ Ω) u)))
    filter_upwards [hv0, hvf, hvg, hvloc, hvr, ae_restrict_mem H.isOpen.measurableSet]
      with z h0 h1 h2 h3 h4 hzH
    dsimp only [ContinuousMap.coe_mk] at h1
    dsimp only [Function.comp_apply] at h2 h3 h4
    rw [h0, h1, h2, h3]
    let x := g_chart.symm ((graphFlattening ψ_loc hchart.lipschitzWith.continuous).symm z)
    have hxU : x ∈ (U_chart : Set _) := by
      dsimp only [U_chart, x]
      rw [coe_chartEpigraph_preimage hchart.lipschitzWith.continuous, Set.mem_preimage,
        g_chart.apply_symm_apply, SetLike.mem_coe, mem_normalEpigraph, graphFlattening_symm_apply]
      simp only [ContinuousMap.coe_mk]
      have hzH' : 0 < z.fst := by simpa [H, mem_normalHalfSpace] using hzH
      change ψ_loc z.snd < z.fst + ψ_loc z.snd
      linarith
    by_cases hxΩ : x ∈ (Ω : Set _)
    · have hxΩU : x ∈ (Ω ⊓ U_chart : Opens _) := ⟨hxΩ, hxU⟩
      rw [indicator_of_mem hxΩ, indicator_of_mem hxΩU, smul_eq_mul, h4 hxΩU]
    · rw [indicator_of_notMem hxΩ,
        indicator_of_notMem (fun h : x ∈ (Ω ⊓ U_chart : Opens _) => hxΩ h.1)]
  rw [heq]
  have hvf := W1p.value_normalEpigraphEquivL_ae (p := 2)
    (φ := ⟨ψ_loc, hchart.lipschitzWith.continuous⟩) hchart.lipschitzWith u_epi
  have hvg := hmp_fl.quasiMeasurePreserving.ae
    (W1p.value_compAffineIsometryEquivL_ae g_chart.symm
      (coe_normalEpigraph_preimage hchart.lipschitzWith.continuous) u_U)
  have hvloc := hmp.quasiMeasurePreserving.ae
    (W1p.value_localizeL_ae (inf_le_right : Ω ⊓ U_chart ≤ U_chart) hη₂_cd hM₂
      (fun x _ => hη₂_bd x) (fun x _ => hη₂_grad x) hsub u_in)
  have hvr := hmp.quasiMeasurePreserving.ae
    (ae_restrict_of_ae ((ae_restrict_iff' (Ω ⊓ U_chart).isOpen.measurableSet).1
      (W1p.value_restrictL_ae (inf_le_left : Ω ⊓ U_chart ≤ Ω) u)))
  have hgf := W1p.gradient_normalEpigraphEquivL_ae (p := 2)
    (φ := ⟨ψ_loc, hchart.lipschitzWith.continuous⟩) hchart.lipschitzWith u_epi
  have hgg := hmp_fl.quasiMeasurePreserving.ae
    (W1p.gradient_compAffineIsometryEquivL_ae g_chart.symm
      (coe_normalEpigraph_preimage hchart.lipschitzWith.continuous) u_U)
  have hgloc := hmp.quasiMeasurePreserving.ae
    (W1p.gradient_localizeL_ae (inf_le_right : Ω ⊓ U_chart ≤ U_chart) hη₂_cd hM₂
      (fun x _ => hη₂_bd x) (fun x _ => hη₂_grad x) hsub u_in)
  have hgr := hmp.quasiMeasurePreserving.ae
    (ae_restrict_of_ae ((ae_restrict_iff' (Ω ⊓ U_chart).isOpen.measurableSet).1
      (W1p.gradient_restrictL_ae (inf_le_left : Ω ⊓ U_chart ≤ Ω) u)))
  have hk2_ne : ((k + 2 : ℕ) : WithTop ℕ∞) ≠ 0 := by norm_cast
  filter_upwards [hvf, hvg, hvloc, hvr, hgf, hgg, hgloc, hgr,
    ae_restrict_mem H.isOpen.measurableSet] with z hv1 hv2 hv3 hv4 hg1 hg2 hg3 hg4 hzH
  intro x hxW
  dsimp only [ContinuousMap.coe_mk] at hv1 hg1
  dsimp only [Function.comp_apply] at hv2 hv3 hv4 hg2 hg3 hg4
  have hxU : x ∈ (U_chart : Set _) := by
    dsimp only [U_chart, x]
    rw [coe_chartEpigraph_preimage hchart.lipschitzWith.continuous, Set.mem_preimage,
      g_chart.apply_symm_apply, SetLike.mem_coe, mem_normalEpigraph, graphFlattening_symm_apply]
    simp only [ContinuousMap.coe_mk]
    have hzH' : 0 < z.fst := by simpa [H, mem_normalHalfSpace] using hzH
    change ψ_loc z.snd < z.fst + ψ_loc z.snd
    linarith
  have hxη₂ : x ∈ tsupport η₂ :=
    subset_tsupport η₂ (by rw [Function.mem_support, hη₂_one x hxW]; exact one_ne_zero)
  have hxΩ : x ∈ (Ω : Set _) :=
    chartEpigraph_inter_tsupport_sub hchart hη₂_supp ⟨hxU, hxη₂⟩
  have hxOU : x ∈ (Ω ⊓ U_chart : Opens _) := ⟨hxΩ, hxU⟩
  have hgrad_η₂_0 : ∇ η₂ x = 0 := by
    have hnhds : η₂ =ᶠ[𝓝 x] Function.const _ (1 : ℝ) :=
      Filter.eventually_of_mem (hW₁_open.mem_nhds hxW) hη₂_one
    rw [hnhds.gradient_eq, gradient_const]
  refine ⟨?_, ?_⟩
  · rw [hv1, hv2, hv3, indicator_of_mem hxOU, hη₂_one x hxW, one_smul, hv4 hxOU]
  · have hdψ : DifferentiableAt ℝ ψ_loc z.snd :=
      (hψ_cd.differentiable hk2_ne).differentiableAt
    rw [hg1, shearGrad_adjoint_fderiv_symm hchart.lipschitzWith.continuous z hdψ, hg2, hg3,
      indicator_of_mem hxOU, hη₂_one x hxW, one_smul, hgrad_η₂_0, smul_zero, add_zero,
      hg4 hxOU]
    rfl

end ChartSobolevTransport

end TauCeti.PDE

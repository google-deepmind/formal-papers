/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.ParabolicCauchyRegularity.CaloricInterior.Viscosity
public import PaperLib.Analysis.ParabolicCauchyRegularity.CaloricInterior.Weyl

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import PaperLib.Analysis.ParabolicCauchyRegularity.CaloricInterior.Distributional
import TauCeti.Analysis.Calculus.BumpFunction.Convolution
import TauCeti.Analysis.Calculus.IteratedFDeriv.Prod
import TauCeti.Analysis.Calculus.ParametricIntegral.Basic
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.InnerProductSpace.Laplacian.ParametricIntegral

/-!
# Weyl's Lemma and Quantitative Interior $C^{2,1}$ + Taylor Estimates for Caloric Functions

This module completes the interior regularity theory for continuous viscosity solutions of the heat
equation $\partial_t u - \Delta u = 0$ on open cylinders $\Omega \times I \subseteq \mathbb{R}^n
\times \mathbb{R}$ and establishes quantitative interior $C^{2,1}$ and caloric Taylor estimates up
to the top time slice $t = 0$.

## Proof overview

1. **Parametric differentiation of compact-box kernel integrals**:
   Using `TauCeti.contDiffOn_integral_smul_of_contDiffOn`,
   `TauCeti.hasFDerivAt_integral_smul_of_contDiffOn`, and
   `TauCeti.laplacian_integral_smul_of_contDiffOn` via `Measure.comap Subtype.val`, we establish
   smoothness and parametric differentiation for `(x, t) ↦ ∫ q in K, g q * F ((x, t), q)`.
2. **Space-time mollification and Weyl's lemma**:
   Convolving `u` locally on a compact box `K ⊆ Ω ×ˢ I` with a tensor-product shrinking smooth bump
   produces globally $C^\infty$ caloric functions `w k` converging uniformly to `u`; passing `k → ∞`
   yields the cutoff Duhamel formula for `u`, hence `ContDiffOn ℝ (⊤ : ℕ∞)` and
   $\partial_t u = \Delta u$.
3. **Cutoff extension across `t = 0` and quantitative $C^{2,1}$ + Taylor bounds**:
   For a bounded continuous viscosity solution on `ball 0 R ×ˢ Ioc (-R^2) 0`, the cutoff Duhamel
   integral `H` extends `u` smoothly across `t = 0` with uniform $C^{2,1}$ and Taylor bounds.

All results are proved without `sorry` under standard Lean axioms.

## Main declarations

* `PaperLib.PDE.caloric_eq_setIntegral_cutKernel_of_isHeatViscositySolutionOn`: cutoff Duhamel
  representation for continuous heat viscosity solutions on open cylinders.
* `PaperLib.PDE.contDiffOn_of_isHeatViscositySolutionOn`: Weyl regularity
  `ContDiffOn ℝ (⊤ : ℕ∞)`.
* `PaperLib.PDE.isClassicalHeatSolution_of_isHeatViscositySolutionOn`: classical heat equation
  `deriv (u x) t = Δ (fun y ↦ u y t) x` on `Ω ×ˢ I`.
* `PaperLib.PDE.isHeatViscositySolutionOn_iff_classical_of_continuousOn`: full `↔` characterization
  between continuous viscosity solutions and classical $C^\infty$ caloric functions.
* `PaperLib.PDE.isHeatViscositySolutionOn_of_smooth_tests`: upgrading a continuous function tested
  only against globally real-analytic (`ContDiff ℝ ω`) space-time test functions (for `u` and `-u`)
  to a full `IsHeatViscositySolutionOn`.
* `PaperLib.PDE.exists_caloric_interior_c21_taylor_estimate`: quantitative interior $C^{2,1}$ and
  caloric Taylor estimates up to `t = 0` for `0 < r < R`.

## References

* L. C. Evans, *Partial Differential Equations*, 2nd ed., Graduate Studies in Mathematics 19,
  AMS, 2010.
* N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Hölder Spaces*, Graduate Studies
  in Mathematics 12, AMS, 1996.
* H. Weyl, *The method of orthogonal projection in potential theory*, Duke Math. J. **7** (1940),
  411–444.
* M. G. Crandall, H. Ishii, and P.-L. Lions, *User's guide to viscosity solutions of second order
  partial differential equations*, Bull. Amer. Math. Soc. **27** (1992), 1–67.
* L. Wang, *On the regularity theory of fully nonlinear parabolic equations: I, II*, Comm. Pure
  Appl. Math. **45** (1992), 27–76 and 141–178.
* L. Simon, *Schauder estimates by scaling*, Calc. Var. Partial Differential Equations **5** (1997),
  391–407.
-/

public section

noncomputable section

open Filter InnerProductSpace Laplacian MeasureTheory Metric Real Set TauCeti.PDE Topology
open scoped ContDiff Gradient InnerProductSpace

namespace PaperLib.PDE

/-! ### Section 1: Parametric Differentiation of Compact-Box Kernel Integrals -/

section CompactKernelIntegral

variable {n : ℕ}

private lemma contDiffOn_setIntegral_kernel
    {K : Set (EuclideanSpace ℝ (Fin n) × ℝ)} (hK_cpt : IsCompact K)
    {g : EuclideanSpace ℝ (Fin n) × ℝ → ℝ} (hg : IntegrableOn g K volume)
    {F : (EuclideanSpace ℝ (Fin n) × ℝ) × (EuclideanSpace ℝ (Fin n) × ℝ) → ℝ}
    {U : Set (EuclideanSpace ℝ (Fin n) × ℝ)} (hU : IsOpen U)
    (hF : ContDiffOn ℝ (⊤ : ℕ∞) F (U ×ˢ univ)) :
    ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ ∫ q in K, g q * F (p, q)) U := by
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp hK_cpt
  have hK_meas : MeasurableSet K := hK_cpt.isClosed.measurableSet
  have hg_sub : Integrable (fun q : K ↦ g q.val) (volume.comap Subtype.val) :=
    (integrableOn_iff_comap_subtypeVal hK_meas).mp hg
  have hcd := TauCeti.contDiffOn_integral_smul_of_contDiffOn
    (μ := volume.comap (Subtype.val : K → EuclideanSpace ℝ (Fin n) × ℝ))
    (g := fun q : K ↦ g q.val) (ι := Subtype.val) (F := F) (W := U ×ˢ univ)
    hg_sub continuous_subtypeVal (hU.prod isOpen_univ) hF (fun p hp _ ↦ ⟨hp, mem_univ _⟩)
  refine hcd.congr fun p _ ↦ ?_
  simpa only [smul_eq_mul] using (integral_subtype_comap hK_meas (fun q ↦ g q * F (p, q))).symm

private lemma hasDerivAt_time_setIntegral_kernel
    {K : Set (EuclideanSpace ℝ (Fin n) × ℝ)} (hK_cpt : IsCompact K)
    {g : EuclideanSpace ℝ (Fin n) × ℝ → ℝ} (hg : IntegrableOn g K volume)
    {F : (EuclideanSpace ℝ (Fin n) × ℝ) × (EuclideanSpace ℝ (Fin n) × ℝ) → ℝ}
    {U : Set (EuclideanSpace ℝ (Fin n) × ℝ)} (hU : IsOpen U)
    (hF : ContDiffOn ℝ (⊤ : ℕ∞) F (U ×ˢ univ))
    {x : EuclideanSpace ℝ (Fin n)} {t : ℝ} (hxt : (x, t) ∈ U) :
    HasDerivAt (fun s : ℝ ↦ ∫ q in K, g q * F ((x, s), q))
      (∫ q in K, g q * deriv (fun s : ℝ ↦ F ((x, s), q)) t) t := by
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp hK_cpt
  have hK_meas : MeasurableSet K := hK_cpt.isClosed.measurableSet
  have hg_sub : Integrable (fun q : K ↦ g q.val) (volume.comap Subtype.val) :=
    (integrableOn_iff_comap_subtypeVal hK_meas).mp hg
  set Vt : Set ℝ := {s : ℝ | (x, s) ∈ U}
  have hVt_open : IsOpen Vt := hU.preimage (continuous_const.prodMk continuous_id)
  set Ft : ℝ × (EuclideanSpace ℝ (Fin n) × ℝ) → ℝ := fun sq ↦ F ((x, sq.1), sq.2)
  have hFt : ContDiffOn ℝ 1 Ft (Vt ×ˢ univ) :=
    (hF.comp ((contDiff_const.prodMk contDiff_fst).prodMk contDiff_snd).contDiffOn
      fun sq (hsq : sq ∈ Vt ×ˢ univ) ↦ ⟨hsq.1, mem_univ _⟩).of_le (by simp)
  have hfd := TauCeti.hasFDerivAt_integral_smul_of_contDiffOn
    (μ := volume.comap (Subtype.val : K → EuclideanSpace ℝ (Fin n) × ℝ))
    (g := fun q : K ↦ g q.val) (ι := Subtype.val) (F := Ft) (W := Vt ×ˢ univ)
    hg_sub continuous_subtypeVal (hVt_open.prod isOpen_univ) hFt (fun _ ↦ ⟨hxt, mem_univ _⟩)
  have hd_sub := hfd.hasDerivAt
  have hfun_eq : (fun s : ℝ ↦ ∫ q : K, g q.val • Ft (s, q.val) ∂volume.comap Subtype.val) =
      fun s : ℝ ↦ ∫ q in K, g q * F ((x, s), q) := funext fun s ↦ by
    simpa only [Ft, smul_eq_mul] using integral_subtype_comap hK_meas (fun q ↦ g q * F ((x, s), q))
  have hval_eq : (∫ q : K, g q.val • fderiv ℝ (fun s ↦ Ft
      (s, q.val)) t ∂volume.comap Subtype.val) 1 =
      ∫ q in K, g q * deriv (fun s : ℝ ↦ F ((x, s), q)) t := by
    have hD_cont := (ContDiffOn.fderiv_partial_of_isOpen (m := 0) (by simpa using hFt)
      (hVt_open.prod isOpen_univ)).continuousOn
    have hint_D := TauCeti.integrable_smul_of_continuousOn hg_sub continuous_subtypeVal hD_cont
      fun _ ↦ ⟨hxt, mem_univ _⟩
    rw [ContinuousLinearMap.integral_apply hint_D]
    have hpt : (fun q : K ↦ (g q.val • fderiv ℝ (fun s ↦ Ft (s, q.val)) t) 1) =
        fun q : K ↦ g q.val * deriv (fun s : ℝ ↦ F ((x, s), q.val)) t := funext fun q ↦ by
      simp [Ft]
    rw [hpt]
    exact integral_subtype_comap hK_meas (fun q ↦ g q * deriv (fun s : ℝ ↦ F ((x, s), q)) t)
  rwa [hfun_eq, hval_eq] at hd_sub

private lemma contDiffOn_spaceSlice
    {F : (EuclideanSpace ℝ (Fin n) × ℝ) × (EuclideanSpace ℝ (Fin n) × ℝ) → ℝ}
    {U : Set (EuclideanSpace ℝ (Fin n) × ℝ)} (hU : IsOpen U)
    (hF : ContDiffOn ℝ (⊤ : ℕ∞) F (U ×ˢ univ)) (t : ℝ) (m : ℕ) :
    IsOpen {y : EuclideanSpace ℝ (Fin n) | (y, t) ∈ U} ∧
      ContDiffOn ℝ m
        (fun yq : EuclideanSpace ℝ (Fin n) × (EuclideanSpace ℝ (Fin n) × ℝ) ↦
          F ((yq.1, t), yq.2))
        ({y : EuclideanSpace ℝ (Fin n) | (y, t) ∈ U} ×ˢ univ) :=
  ⟨hU.preimage (continuous_id.prodMk continuous_const),
    (hF.comp ((contDiff_fst.prodMk contDiff_const).prodMk contDiff_snd).contDiffOn
      fun yq (hyq : yq ∈ {y | (y, t) ∈ U} ×ˢ univ) ↦ ⟨hyq.1, mem_univ _⟩).of_le (by simp)⟩

private lemma hasFDerivAt_space_setIntegral_kernel
    {K : Set (EuclideanSpace ℝ (Fin n) × ℝ)} (hK_cpt : IsCompact K)
    {g : EuclideanSpace ℝ (Fin n) × ℝ → ℝ} (hg : IntegrableOn g K volume)
    {F : (EuclideanSpace ℝ (Fin n) × ℝ) × (EuclideanSpace ℝ (Fin n) × ℝ) → ℝ}
    {U : Set (EuclideanSpace ℝ (Fin n) × ℝ)} (hU : IsOpen U)
    (hF : ContDiffOn ℝ (⊤ : ℕ∞) F (U ×ˢ univ))
    {x : EuclideanSpace ℝ (Fin n)} {t : ℝ} (hxt : (x, t) ∈ U) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ ∫ q in K, g q * F ((y, t), q))
      (∫ q in K, g q • fderiv ℝ (fun y : EuclideanSpace ℝ (Fin n) ↦ F ((y, t), q)) x) x := by
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp hK_cpt
  have hK_meas : MeasurableSet K := hK_cpt.isClosed.measurableSet
  obtain ⟨hVx_open, hFx⟩ := contDiffOn_spaceSlice hU hF t 1
  have hfd := TauCeti.hasFDerivAt_integral_smul_of_contDiffOn
    (μ := volume.comap (Subtype.val : K → EuclideanSpace ℝ (Fin n) × ℝ))
    (g := fun q : K ↦ g q.val) (ι := Subtype.val)
    (F := fun yq : EuclideanSpace ℝ (Fin n) × (EuclideanSpace ℝ (Fin n) × ℝ) ↦ F ((yq.1, t), yq.2))
    ((integrableOn_iff_comap_subtypeVal hK_meas).mp hg) continuous_subtypeVal
    (hVx_open.prod isOpen_univ) hFx (fun _ ↦ ⟨hxt, mem_univ _⟩)
  have hfun_eq : (fun y : EuclideanSpace ℝ (Fin n) ↦
        ∫ q : K, g q.val • F ((y, t), q.val) ∂volume.comap Subtype.val) =
      fun y : EuclideanSpace ℝ (Fin n) ↦ ∫ q in K, g q * F ((y, t), q) := funext fun y ↦ by
    simpa only [smul_eq_mul] using integral_subtype_comap hK_meas (fun q ↦ g q * F ((y, t), q))
  have hval_eq :
      (∫ q : K, g q.val • fderiv ℝ (fun y ↦ F ((y, t), q.val)) x ∂volume.comap Subtype.val) =
      ∫ q in K, g q • fderiv ℝ (fun y : EuclideanSpace ℝ (Fin n) ↦ F ((y, t), q)) x :=
    integral_subtype_comap hK_meas
      (fun q ↦ g q • fderiv ℝ (fun y : EuclideanSpace ℝ (Fin n) ↦ F ((y, t), q)) x)
  rwa [hfun_eq, hval_eq] at hfd

private lemma gradient_space_setIntegral_kernel
    {K : Set (EuclideanSpace ℝ (Fin n) × ℝ)} (hK_cpt : IsCompact K)
    {g : EuclideanSpace ℝ (Fin n) × ℝ → ℝ} (hg : IntegrableOn g K volume)
    {F : (EuclideanSpace ℝ (Fin n) × ℝ) × (EuclideanSpace ℝ (Fin n) × ℝ) → ℝ}
    {U : Set (EuclideanSpace ℝ (Fin n) × ℝ)} (hU : IsOpen U)
    (hF : ContDiffOn ℝ (⊤ : ℕ∞) F (U ×ˢ univ))
    {x : EuclideanSpace ℝ (Fin n)} {t : ℝ} (hxt : (x, t) ∈ U) :
    ∇ (fun y : EuclideanSpace ℝ (Fin n) ↦ ∫ q in K, g q * F ((y, t), q)) x =
      ∫ q in K, g q • ∇ (fun y : EuclideanSpace ℝ (Fin n) ↦ F ((y, t), q)) x := by
  rw [_root_.gradient, (hasFDerivAt_space_setIntegral_kernel hK_cpt hg hU hF hxt).fderiv]
  have hcomm := ((toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.toLinearIsometry.integral_comp_comm
    (μ := volume.restrict K)
    (fun q ↦ g q • fderiv ℝ (fun y : EuclideanSpace ℝ (Fin n) ↦ F ((y, t), q)) x)).symm
  simpa only [LinearIsometryEquiv.coe_toLinearIsometry, map_smul, _root_.gradient] using hcomm

private lemma fderiv_gradient_space_setIntegral_kernel
    {K : Set (EuclideanSpace ℝ (Fin n) × ℝ)} (hK_cpt : IsCompact K)
    {g : EuclideanSpace ℝ (Fin n) × ℝ → ℝ} (hg : IntegrableOn g K volume)
    {F : (EuclideanSpace ℝ (Fin n) × ℝ) × (EuclideanSpace ℝ (Fin n) × ℝ) → ℝ}
    {U : Set (EuclideanSpace ℝ (Fin n) × ℝ)} (hU : IsOpen U)
    (hF : ContDiffOn ℝ (⊤ : ℕ∞) F (U ×ˢ univ))
    {x : EuclideanSpace ℝ (Fin n)} {t : ℝ} (hxt : (x, t) ∈ U) :
    fderiv ℝ (fun y : EuclideanSpace ℝ (Fin n) ↦
        ∇ (fun z : EuclideanSpace ℝ (Fin n) ↦ ∫ q in K, g q * F ((z, t), q)) y) x =
      ∫ q in K, g q • fderiv ℝ (fun y : EuclideanSpace ℝ (Fin n) ↦
        ∇ (fun z : EuclideanSpace ℝ (Fin n) ↦ F ((z, t), q)) y) x := by
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp hK_cpt
  have hK_meas : MeasurableSet K := hK_cpt.isClosed.measurableSet
  obtain ⟨hVx_open, hFx_cd⟩ := contDiffOn_spaceSlice hU hF t 2
  set Gx : EuclideanSpace ℝ (Fin n) × (EuclideanSpace ℝ (Fin n) × ℝ) →
      EuclideanSpace ℝ (Fin n) :=
    fun yq ↦ ∇ (fun z : EuclideanSpace ℝ (Fin n) ↦ F ((z, t), yq.2)) yq.1
  have hGx_cd : ContDiffOn ℝ 1 Gx ({y | (y, t) ∈ U} ×ˢ univ) :=
    (toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.contDiff.comp_contDiffOn
      (ContDiffOn.fderiv_partial_of_isOpen (m := 1) hFx_cd (hVx_open.prod isOpen_univ))
  have hfd := TauCeti.hasFDerivAt_integral_smul_of_contDiffOn
    (μ := volume.comap (Subtype.val : K → EuclideanSpace ℝ (Fin n) × ℝ))
    (g := fun q : K ↦ g q.val) (ι := Subtype.val) (F := Gx)
    ((integrableOn_iff_comap_subtypeVal hK_meas).mp hg) continuous_subtypeVal
    (hVx_open.prod isOpen_univ) hGx_cd (fun _ ↦ ⟨hxt, mem_univ _⟩)
  have hfd' : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦
        ∇ (fun z : EuclideanSpace ℝ (Fin n) ↦ ∫ q in K, g q * F ((z, t), q)) y)
      (∫ q : K, g q.val • fderiv ℝ (fun y ↦ Gx (y, q.val)) x ∂volume.comap Subtype.val) x := by
    refine hfd.congr_of_eventuallyEq ?_
    filter_upwards [hVx_open.mem_nhds hxt] with y hy
    rw [gradient_space_setIntegral_kernel hK_cpt hg hU hF hy]
    exact (integral_subtype_comap hK_meas (fun q ↦ g q • Gx (y, q))).symm
  rw [hfd'.fderiv]
  exact integral_subtype_comap hK_meas
    (fun q ↦ g q • fderiv ℝ (fun y ↦ ∇ (fun z ↦ F ((z, t), q)) y) x)

private lemma laplacian_space_setIntegral_kernel
    {K : Set (EuclideanSpace ℝ (Fin n) × ℝ)} (hK_cpt : IsCompact K)
    {g : EuclideanSpace ℝ (Fin n) × ℝ → ℝ} (hg : IntegrableOn g K volume)
    {F : (EuclideanSpace ℝ (Fin n) × ℝ) × (EuclideanSpace ℝ (Fin n) × ℝ) → ℝ}
    {U : Set (EuclideanSpace ℝ (Fin n) × ℝ)} (hU : IsOpen U)
    (hF : ContDiffOn ℝ (⊤ : ℕ∞) F (U ×ˢ univ))
    {x : EuclideanSpace ℝ (Fin n)} {t : ℝ} (hxt : (x, t) ∈ U) :
    Δ (fun y : EuclideanSpace ℝ (Fin n) ↦ ∫ q in K, g q * F ((y, t), q)) x =
      ∫ q in K, g q * Δ (fun y : EuclideanSpace ℝ (Fin n) ↦ F ((y, t), q)) x := by
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp hK_cpt
  have hK_meas : MeasurableSet K := hK_cpt.isClosed.measurableSet
  obtain ⟨hVx_open, hFx_cd⟩ := contDiffOn_spaceSlice hU hF t 2
  have hΔ := TauCeti.laplacian_integral_smul_of_contDiffOn
    (μ := volume.comap (Subtype.val : K → EuclideanSpace ℝ (Fin n) × ℝ))
    (g := fun q : K ↦ g q.val) (ι := Subtype.val)
    (F := fun yq : EuclideanSpace ℝ (Fin n) × (EuclideanSpace ℝ (Fin n) × ℝ) ↦ F ((yq.1, t), yq.2))
    ((integrableOn_iff_comap_subtypeVal hK_meas).mp hg) continuous_subtypeVal
    (hVx_open.prod isOpen_univ) hFx_cd (fun _ ↦ ⟨hxt, mem_univ _⟩)
  have hfun_eq : (fun y : EuclideanSpace ℝ (Fin n) ↦
        ∫ q : K, g q.val • F ((y, t), q.val) ∂volume.comap Subtype.val) =
      fun y : EuclideanSpace ℝ (Fin n) ↦ ∫ q in K, g q * F ((y, t), q) := funext fun y ↦ by
    simpa only [smul_eq_mul] using integral_subtype_comap hK_meas (fun q ↦ g q * F ((y, t), q))
  rw [hfun_eq] at hΔ
  rw [hΔ]
  simpa only [smul_eq_mul] using
    integral_subtype_comap hK_meas
      (fun q ↦ g q * Δ (fun y : EuclideanSpace ℝ (Fin n) ↦ F ((y, t), q)) x)

end CompactKernelIntegral

/-! ### Section 2: Space-Time Mollification and Weyl's Lemma -/

section WeylRegularity

variable {n : ℕ}

/-- Every closed ball `closedBall x₀ (r + δ)` lies in `cthickening δ (closedBall x₀ r)`. -/
private lemma closedBall_add_subset_cthickening {x₀ : EuclideanSpace ℝ (Fin n)} {r δ : ℝ}
    (hr : 0 ≤ r) :
    closedBall x₀ (r + δ) ⊆ cthickening δ (closedBall x₀ r) := by
  intro y hy
  rw [mem_closedBall, dist_eq_norm] at hy
  by_cases hyr : ‖y - x₀‖ ≤ r
  · exact self_subset_cthickening _ (mem_closedBall.mpr (by rwa [dist_eq_norm]))
  · push Not at hyr
    have hpos : 0 < ‖y - x₀‖ := hr.trans_lt hyr
    let z : EuclideanSpace ℝ (Fin n) := x₀ + (r / ‖y - x₀‖) • (y - x₀)
    have hz_mem : z ∈ closedBall x₀ r := by
      rw [mem_closedBall, dist_eq_norm, show z - x₀ = (r / ‖y - x₀‖) • (y - x₀) by simp [z],
        norm_smul, Real.norm_of_nonneg (div_nonneg hr hpos.le), div_mul_cancel₀ _ hpos.ne']
    have hdist : dist y z ≤ δ := by
      have hsub : y - z = (1 - r / ‖y - x₀‖) • (y - x₀) := by
        simp only [z, sub_smul, one_smul]; abel
      have hcoef : 0 ≤ 1 - r / ‖y - x₀‖ := by rw [sub_nonneg, div_le_one hpos]; exact hyr.le
      rw [dist_eq_norm, hsub, norm_smul, Real.norm_of_nonneg hcoef, sub_mul, one_mul,
        div_mul_cancel₀ _ hpos.ne']
      linarith
    exact mem_cthickening_of_dist_le y z δ _ hz_mem hdist

/-- Every expanded interval `Icc (a - δ) (b + δ)` lies in `cthickening δ (Icc a b)`. -/
private lemma Icc_expand_subset_cthickening {a b δ : ℝ} (hab : a ≤ b) :
    Icc (a - δ) (b + δ) ⊆ cthickening δ (Icc a b) := by
  intro s hs
  by_cases hsa : s < a
  · refine mem_cthickening_of_dist_le s a δ _ ⟨le_rfl, hab⟩ ?_
    rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hsa)]; linarith [hs.1]
  · by_cases hsb : b < s
    · refine mem_cthickening_of_dist_le s b δ _ ⟨hab, le_rfl⟩ ?_
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hsb)]; linarith [hs.2]
    · exact self_subset_cthickening _ ⟨not_lt.mp hsa, not_lt.mp hsb⟩

/-- Support radius bound for a normalized smooth bump function. -/
private lemma dist_le_rOut_of_normed_ne_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [HasContDiffBump E]
    (μ : Measure E) [μ.IsOpenPosMeasure] [IsFiniteMeasureOnCompacts μ]
    (ρ : ContDiffBump (0 : E)) {a b : E} (h : ρ.normed μ (a - b) ≠ 0) :
    dist a b ≤ ρ.rOut := by
  have hm : a - b ∈ closedBall 0 ρ.rOut := by
    rw [← ρ.tsupport_normed_eq (μ := μ)]; exact subset_tsupport _ h
  rwa [mem_closedBall, dist_zero_right, ← dist_eq_norm] at hm

/-- Tensor-product smooth shrinking mollifier kernel on `EuclideanSpace ℝ (Fin n) × ℝ`. -/
private def mollifyKernel {δ : ℝ} (hδ : 0 < δ) (k : ℕ) :
    (EuclideanSpace ℝ (Fin n) × ℝ) × (EuclideanSpace ℝ (Fin n) × ℝ) → ℝ :=
  fun pq ↦
    (ContDiffBump.shrinking (c := (0 : EuclideanSpace ℝ (Fin n))) (half_pos hδ) k).normed
      volume (pq.1.1 - pq.2.1) *
    (ContDiffBump.shrinking (c := (0 : ℝ)) (half_pos hδ) k).normed volume (pq.1.2 - pq.2.2)

private lemma contDiff_mollifyKernel {δ : ℝ} (hδ : 0 < δ) (k : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (mollifyKernel (n := n) hδ k) :=
  ((ContDiffBump.shrinking (c := (0 : EuclideanSpace ℝ (Fin n)))
      (half_pos hδ) k).contDiff_normed.comp (contDiff_fst.fst.sub contDiff_snd.fst)).mul
    ((ContDiffBump.shrinking (c := (0 : ℝ))
      (half_pos hδ) k).contDiff_normed.comp (contDiff_fst.snd.sub contDiff_snd.snd))

/-- Each tensor-product mollification of a continuous distributional heat solution solves the
classical heat equation on the interior box `closedBall x₀ r₂ ×ˢ Icc a' b₁`. -/
private lemma mollify_pde
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {I : Set ℝ}
    {u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hu : ContinuousOn (Function.uncurry u) (Ω ×ˢ I))
    (hdist : ∀ (φ : EuclideanSpace ℝ (Fin n) → ℝ → ℝ),
      ContDiff ℝ 2 (Function.uncurry φ) → HasCompactSupport (Function.uncurry φ) →
      tsupport (Function.uncurry φ) ⊆ Ω ×ˢ I → (∀ x t, 0 ≤ φ x t) →
      ∫ p : EuclideanSpace ℝ (Fin n) × ℝ,
        u p.1 p.2 * (-deriv (fun s ↦ φ p.1 s) p.2 - Δ (fun y ↦ φ y p.2) p.1) = 0)
    {x₀ : EuclideanSpace ℝ (Fin n)} {r₂ a' b₁ δ : ℝ} (hδ : 0 < δ)
    (hK_sub : closedBall x₀ (r₂ + δ) ×ˢ Icc (a' - δ) (b₁ + δ) ⊆ Ω ×ˢ I)
    (k : ℕ) {x : EuclideanSpace ℝ (Fin n)} {t : ℝ}
    (hx : x ∈ closedBall x₀ r₂) (ht : t ∈ Icc a' b₁) :
    deriv (fun r ↦ ∫ q in closedBall x₀ (r₂ + δ) ×ˢ Icc (a' - δ) (b₁ + δ),
        Function.uncurry u q * mollifyKernel hδ k ((x, r), q)) t =
      Δ (fun z ↦ ∫ q in closedBall x₀ (r₂ + δ) ×ˢ Icc (a' - δ) (b₁ + δ),
        Function.uncurry u q * mollifyKernel hδ k ((z, t), q)) x := by
  set K := closedBall x₀ (r₂ + δ) ×ˢ Icc (a' - δ) (b₁ + δ)
  have hK_cpt : IsCompact K := (isCompact_closedBall x₀ (r₂ + δ)).prod isCompact_Icc
  have hu_int : IntegrableOn (Function.uncurry u) K volume :=
    (hu.mono hK_sub).integrableOn_compact hK_cpt
  set ρx : ContDiffBump (0 : EuclideanSpace ℝ (Fin n)) := ContDiffBump.shrinking (half_pos hδ) k
  set ρt : ContDiffBump (0 : ℝ) := ContDiffBump.shrinking (half_pos hδ) k
  have hΦ_cd := contDiff_mollifyKernel (n := n) hδ k
  have hrOut_le : ρx.rOut ≤ δ / 2 := by
    simp only [ρx, ContDiffBump.rOut_shrinking]
    exact div_le_self (half_pos hδ).le (by linarith [Nat.cast_nonneg (α := ℝ) k])
  have hrOut_t_le : ρt.rOut ≤ δ / 2 := by
    simp only [ρt, ContDiffBump.rOut_shrinking]
    exact div_le_self (half_pos hδ).le (by linarith [Nat.cast_nonneg (α := ℝ) k])
  have hdt := (hasDerivAt_time_setIntegral_kernel hK_cpt hu_int isOpen_univ hΦ_cd.contDiffOn
    (mem_univ (x, t))).deriv
  have hΔx := laplacian_space_setIntegral_kernel hK_cpt hu_int isOpen_univ hΦ_cd.contDiffOn
    (mem_univ (x, t))
  let φ : EuclideanSpace ℝ (Fin n) → ℝ → ℝ :=
    fun y s ↦ ρx.normed volume (x - y) * ρt.normed volume (t - s)
  have hφ_cd : ContDiff ℝ 2 (Function.uncurry φ) :=
    ((ρx.contDiff_normed (n := 2)).comp (contDiff_const.sub contDiff_fst)).mul
      ((ρt.contDiff_normed (n := 2)).comp (contDiff_const.sub contDiff_snd))
  have hφ_box : tsupport (Function.uncurry φ) ⊆ closedBall x (δ / 2) ×ˢ closedBall t (δ / 2) := by
    refine closure_minimal (fun q hq ↦ ?_) (isClosed_closedBall.prod isClosed_closedBall)
    have hq' : φ q.1 q.2 ≠ 0 := hq
    have h1 := dist_le_rOut_of_normed_ne_zero volume ρx
      (a := x) (b := q.1) fun h0 ↦ hq' (by dsimp only [φ]; rw [h0, zero_mul])
    have h2 := dist_le_rOut_of_normed_ne_zero volume ρt
      (a := t) (b := q.2) fun h0 ↦ hq' (by dsimp only [φ]; rw [h0, mul_zero])
    rw [dist_comm] at h1 h2
    exact ⟨mem_closedBall.mpr (h1.trans hrOut_le), mem_closedBall.mpr (h2.trans hrOut_t_le)⟩
  have hbox_int_K : closedBall x (δ / 2) ×ˢ closedBall t (δ / 2) ⊆
      ball x₀ (r₂ + δ) ×ˢ Ioo (a' - δ) (b₁ + δ) := fun q hq ↦ by
    have hq2 := mem_closedBall.mp hq.2; rw [Real.dist_eq, abs_le] at hq2
    exact ⟨mem_ball.mpr ((dist_triangle q.1 x x₀).trans_lt
      (by linarith [mem_closedBall.mp hq.1, mem_closedBall.mp hx])),
      ⟨by linarith [ht.1, hq2.1], by linarith [ht.2, hq2.2]⟩⟩
  have hφ_sub_K : tsupport (Function.uncurry φ) ⊆ K :=
    hφ_box.trans (hbox_int_K.trans (Set.prod_mono ball_subset_closedBall Ioo_subset_Icc_self))
  have hdist_zero := hdist φ hφ_cd
    (HasCompactSupport.of_support_subset_isCompact hK_cpt ((subset_tsupport _).trans hφ_sub_K))
    (hφ_sub_K.trans hK_sub) (fun y s ↦ mul_nonneg (ρx.nonneg_normed _) (ρt.nonneg_normed _))
  have hdt_id : ∀ q : EuclideanSpace ℝ (Fin n) × ℝ,
      deriv (fun r ↦ mollifyKernel hδ k ((x, r), q)) t = -deriv (fun s ↦ φ q.1 s) q.2 := by
    intro q
    have hd := ((ρt.contDiff_normed (μ := volume) (n := 1)).differentiable one_ne_zero
      (t - q.2)).hasDerivAt
    have hsub1 : HasDerivAt (fun r : ℝ ↦ r - q.2) (1 - 0) t :=
      HasDerivAt.sub (hasDerivAt_id' t) (hasDerivAt_const t q.2)
    have hsub2 : HasDerivAt (fun s : ℝ ↦ t - s) (0 - 1) q.2 :=
      HasDerivAt.sub (hasDerivAt_const q.2 t) (hasDerivAt_id' q.2)
    have h1 : HasDerivAt (fun r ↦ ρt.normed volume (r - q.2)) (deriv (ρt.normed volume) (t - q.2))
        t := by
      simpa only [Function.comp_def, sub_zero, mul_one] using HasDerivAt.comp t hd hsub1
    have h2 : HasDerivAt (fun s ↦ ρt.normed volume (t - s)) (-deriv (ρt.normed volume) (t - q.2))
        q.2 := by
      simpa only [Function.comp_def, zero_sub, mul_neg, mul_one] using HasDerivAt.comp q.2 hd hsub2
    have hL := (h1.const_mul (ρx.normed volume (x - q.1))).deriv
    have hR := (h2.const_mul (ρx.normed volume (x - q.1))).deriv
    change deriv (fun r ↦ ρx.normed volume (x - q.1) * ρt.normed volume (r - q.2)) t =
      -deriv (fun s ↦ ρx.normed volume (x - q.1) * ρt.normed volume (t - s)) q.2
    rw [hL, hR]; ring
  have hΔ_left : ∀ q : EuclideanSpace ℝ (Fin n) × ℝ,
      Δ (fun z ↦ mollifyKernel hδ k ((z, t), q)) x =
        ρt.normed volume (t - q.2) * Δ (ρx.normed volume) (x - q.1) := by
    intro q
    let T := AffineIsometryEquiv.vaddConst ℝ (-q.1)
    have hT_eq : (T : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) = fun z ↦ z - q.1 :=
      funext fun z ↦ by simp [T, sub_eq_add_neg]
    have h1 : (fun z ↦ mollifyKernel hδ k ((z, t), q)) =
        ρt.normed volume (t - q.2) • ((ρx.normed volume) ∘ T) := funext fun z ↦ by
      simp [mollifyKernel, ρx, ρt, hT_eq, smul_eq_mul, mul_comm]
    have hcdT : ContDiffAt ℝ 2 ((ρx.normed volume) ∘ T) x := by
      rw [hT_eq]; exact ((ρx.contDiff_normed (μ := volume) (n := 2)).comp
        (contDiff_id.sub contDiff_const)).contDiffAt
    rw [h1, laplacian_smul _ hcdT, TauCeti.laplacian_comp_affineIsometryEquiv_right]
    simp [hT_eq, smul_eq_mul]
  have hΔ_id : ∀ q : EuclideanSpace ℝ (Fin n) × ℝ,
      Δ (fun z ↦ mollifyKernel hδ k ((z, t), q)) x = Δ (fun y ↦ φ y q.2) q.1 := by
    intro q
    let R := AffineIsometryEquiv.pointReflection ℝ ((2 : ℝ)⁻¹ • x)
    have hR_eq : (R : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) = fun y ↦ x - y :=
      funext fun y ↦ by
        simp only [R, AffineIsometryEquiv.pointReflection_apply, vsub_eq_sub, vadd_eq_add]; module
    have h2 : (fun y ↦ φ y q.2) = ρt.normed volume (t - q.2) • ((ρx.normed volume) ∘ R) :=
      funext fun y ↦ by simp [φ, hR_eq, smul_eq_mul, mul_comm]
    have hcdR : ContDiffAt ℝ 2 ((ρx.normed volume) ∘ R) q.1 := by
      rw [hR_eq]; exact ((ρx.contDiff_normed (μ := volume) (n := 2)).comp
        (contDiff_const.sub contDiff_id)).contDiffAt
    rw [hΔ_left q, h2, laplacian_smul _ hcdR, TauCeti.laplacian_comp_affineIsometryEquiv_right]
    simp [Function.comp_apply, hR_eq, smul_eq_mul]
  have hint_t : IntegrableOn (fun q ↦
      Function.uncurry u q * deriv (fun r ↦ mollifyKernel hδ k ((x, r), q)) t) K volume := by
    have hcont : ContinuousOn (fun q ↦ deriv (fun r ↦ mollifyKernel hδ k ((x, r), q)) t) K := by
      refine (((hΦ_cd.continuous_fderiv (by simp)).comp
        ((continuous_const (y := (x, t))).prodMk continuous_id)).clm_apply
        (continuous_const (y := (((0 : EuclideanSpace ℝ (Fin n)), (1 : ℝ)),
          ((0 : EuclideanSpace ℝ (Fin n)), (0 : ℝ)))))).continuousOn.congr
        fun q _ ↦ ?_
      have hdir : HasDerivAt (fun r : ℝ ↦ ((x, r), q)) ((0, 1), (0, 0)) t :=
        HasDerivAt.prodMk (HasDerivAt.prodMk (hasDerivAt_const t x) (hasDerivAt_id' t))
          (hasDerivAt_const t q)
      exact ((hΦ_cd.differentiable (by simp) ((x, t), q)).hasFDerivAt.comp_hasDerivAt t hdir).deriv
    exact ((hu.mono hK_sub).mul hcont).integrableOn_compact hK_cpt
  have hint_Δ : IntegrableOn (fun q ↦
      Function.uncurry u q * Δ (fun z ↦ mollifyKernel hδ k ((z, t), q)) x) K volume := by
    have hcont : ContinuousOn (fun q ↦ Δ (fun z ↦ mollifyKernel hδ k ((z, t), q)) x) K := by
      rw [show (fun q : EuclideanSpace ℝ (Fin n) × ℝ ↦
            Δ (fun z ↦ mollifyKernel hδ k ((z, t), q)) x) =
          fun q ↦ ρt.normed volume (t - q.2) * Δ (ρx.normed volume) (x - q.1) from funext hΔ_left]
      exact ((ρt.continuous_normed.comp (continuous_const.sub continuous_snd)).mul
        ((ρx.contDiff_normed (n := 2)).continuous_laplacian.comp
          (continuous_const.sub continuous_fst))).continuousOn
    exact ((hu.mono hK_sub).mul hcont).integrableOn_compact hK_cpt
  have hdiff_eq :
      deriv (fun r ↦ ∫ q in K, Function.uncurry u q * mollifyKernel hδ k ((x, r), q)) t -
      Δ (fun z ↦ ∫ q in K, Function.uncurry u q * mollifyKernel hδ k ((z, t), q)) x =
      ∫ q : EuclideanSpace ℝ (Fin n) × ℝ,
        u q.1 q.2 * (-deriv (fun s ↦ φ q.1 s) q.2 - Δ (fun y ↦ φ y q.2) q.1) := by
    rw [hdt, hΔx, ← integral_sub hint_t hint_Δ]
    have hset_eq : (∫ q in K, (Function.uncurry u q *
            deriv (fun r ↦ mollifyKernel hδ k ((x, r), q)) t -
          Function.uncurry u q * Δ (fun z ↦ mollifyKernel hδ k ((z, t), q)) x)) =
        ∫ q in K, u q.1 q.2 * (-deriv (fun s ↦ φ q.1 s) q.2 - Δ (fun y ↦ φ y q.2) q.1) :=
      setIntegral_congr_fun hK_cpt.isClosed.measurableSet fun q _ ↦ by
        rw [hdt_id q, hΔ_id q]; change u q.1 q.2 * _ - u q.1 q.2 * _ = _; ring
    rw [hset_eq]
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun q hqK ↦ ?_
    have hopen_compl : (closedBall x (δ / 2) ×ˢ closedBall t (δ / 2))ᶜ ∈ 𝓝 q :=
      (isClosed_closedBall.prod isClosed_closedBall).isOpen_compl.mem_nhds fun hm ↦
        hqK ⟨ball_subset_closedBall (hbox_int_K hm).1, Ioo_subset_Icc_self (hbox_int_K hm).2⟩
    have hφ0 : Function.uncurry φ =ᶠ[𝓝 q] fun _ ↦ (0 : ℝ) :=
      Filter.mem_of_superset hopen_compl fun z hz ↦
        image_eq_zero_of_notMem_tsupport fun hm ↦ hz (hφ_box hm)
    have hslice_t : (fun s ↦ φ q.1 s) =ᶠ[𝓝 q.2] fun _ ↦ (0 : ℝ) :=
      ((continuous_const.prodMk continuous_id).continuousAt.tendsto).eventually hφ0
    have hslice_x : (fun y ↦ φ y q.2) =ᶠ[𝓝 q.1] fun _ ↦ (0 : ℝ) :=
      ((continuous_id.prodMk continuous_const).continuousAt.tendsto).eventually hφ0
    have hd0 : deriv (fun s ↦ φ q.1 s) q.2 = 0 := by rw [hslice_t.deriv_eq, deriv_const]
    have hΔ0 : Δ (fun y ↦ φ y q.2) q.1 = 0 := by
      rw [(laplacian_congr_nhds hslice_x).self_of_nhds, laplacian_const, Pi.zero_apply]
    simp [hd0, hΔ0]
  linarith [hdiff_eq, hdist_zero]

/-- Uniform convergence of tensor-product mollifications to `u` on
`closedBall x₀ r₂ ×ˢ Icc a' b₁`. -/
private lemma mollify_tendstoUniformlyOn
    {u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin n)} {r₂ a' b₁ δ : ℝ} (hδ : 0 < δ)
    (hu : ContinuousOn (Function.uncurry u) (closedBall x₀ (r₂ + δ) ×ˢ Icc (a' - δ) (b₁ + δ))) :
    TendstoUniformlyOn
      (fun k p ↦ ∫ q in closedBall x₀ (r₂ + δ) ×ˢ Icc (a' - δ) (b₁ + δ),
        Function.uncurry u q * mollifyKernel hδ k (p, q))
      (Function.uncurry u) atTop (closedBall x₀ r₂ ×ˢ Icc a' b₁) := by
  set K := closedBall x₀ (r₂ + δ) ×ˢ Icc (a' - δ) (b₁ + δ)
  have hK_cpt : IsCompact K := (isCompact_closedBall x₀ (r₂ + δ)).prod isCompact_Icc
  let ρx : ℕ → ContDiffBump (0 : EuclideanSpace ℝ (Fin n)) := ContDiffBump.shrinking (half_pos hδ)
  let ρt : ℕ → ContDiffBump (0 : ℝ) := ContDiffBump.shrinking (half_pos hδ)
  have hrOut_le : ∀ k, (ρx k).rOut ≤ δ / 2 := fun k ↦ by
    simp only [ρx, ContDiffBump.rOut_shrinking]
    exact div_le_self (half_pos hδ).le (by linarith [Nat.cast_nonneg (α := ℝ) k])
  have hrOut_t_le : ∀ k, (ρt k).rOut ≤ δ / 2 := fun k ↦ by
    simp only [ρt, ContDiffBump.rOut_shrinking]
    exact div_le_self (half_pos hδ).le (by linarith [Nat.cast_nonneg (α := ℝ) k])
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  obtain ⟨η, hη, hη_uc⟩ := Metric.uniformContinuousOn_iff.mp
    (hK_cpt.uniformContinuousOn_of_continuous hu) (ε / 2) (half_pos hε)
  filter_upwards [(ContDiffBump.tendsto_rOut_shrinking (c := (0 : EuclideanSpace ℝ (Fin n)))
    (half_pos hδ)).eventually (gt_mem_nhds hη)] with k hk p hp
  have hK_p : p ∈ K :=
    ⟨closedBall_subset_closedBall (by linarith) hp.1,
      Icc_subset_Icc (by linarith) (by linarith) hp.2⟩
  have hΦ_nonneg : ∀ q, 0 ≤ mollifyKernel hδ k (p, q) := fun q ↦
    mul_nonneg ((ρx k).nonneg_normed _) ((ρt k).nonneg_normed _)
  have hΦ_supp_K : ∀ q ∉ K, mollifyKernel hδ k (p, q) = 0 := fun q hqK ↦ by
    by_contra hne
    have h1 := (dist_le_rOut_of_normed_ne_zero volume (ρx k) (a := p.1) (b := q.1)
      fun h0 ↦ hne (by change (ρx k).normed _ _ * (ρt k).normed _ _ = 0; rw [h0, zero_mul])).trans
        (hrOut_le k)
    have h2 := (dist_le_rOut_of_normed_ne_zero volume (ρt k) (a := p.2) (b := q.2)
      fun h0 ↦ hne (by change (ρx k).normed _ _ * (ρt k).normed _ _ = 0; rw [h0, mul_zero])).trans
        (hrOut_t_le k)
    rw [dist_comm] at h1; rw [dist_comm, Real.dist_eq, abs_le] at h2
    exact hqK ⟨mem_closedBall.mpr ((dist_triangle q.1 p.1 x₀).trans
      (by linarith [mem_closedBall.mp hp.1])),
      ⟨by linarith [hp.2.1, h2.1], by linarith [hp.2.2, h2.2]⟩⟩
  have hΦ_int_one : ∫ q in K, mollifyKernel hδ k (p, q) = 1 := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero hΦ_supp_K]
    have hprod : ∫ q : EuclideanSpace ℝ (Fin n) × ℝ, mollifyKernel hδ k (p, q) =
        (∫ y : EuclideanSpace ℝ (Fin n), (ρx k).normed volume (p.1 - y)) *
          (∫ s : ℝ, (ρt k).normed volume (p.2 - s)) := by
      rw [Measure.volume_eq_prod]
      exact integral_prod_mul (fun y ↦ (ρx k).normed volume (p.1 - y))
        (fun s ↦ (ρt k).normed volume (p.2 - s))
    rw [hprod, integral_sub_left_eq_self ((ρx k).normed volume) volume p.1,
      integral_sub_left_eq_self ((ρt k).normed volume) volume p.2,
      (ρx k).integral_normed, (ρt k).integral_normed, mul_one]
  have hΦ_p_cont : Continuous (fun q ↦ mollifyKernel hδ k (p, q)) :=
    (contDiff_mollifyKernel hδ k).continuous.comp (continuous_const.prodMk continuous_id)
  have hΦ_int : IntegrableOn (fun q ↦ mollifyKernel hδ k (p, q)) K volume :=
    hΦ_p_cont.continuousOn.integrableOn_compact hK_cpt
  have huΦ_int : IntegrableOn (fun q ↦ Function.uncurry u q * mollifyKernel hδ k (p, q)) K volume :=
    (hu.mul hΦ_p_cont.continuousOn).integrableOn_compact hK_cpt
  have hdiff : Function.uncurry u p - (∫ q in K, Function.uncurry u q * mollifyKernel hδ k (p, q)) =
      ∫ q in K, (Function.uncurry u p - Function.uncurry u q) * mollifyKernel hδ k (p, q) := by
    have h1 : Function.uncurry u p =
        ∫ q in K, Function.uncurry u p * mollifyKernel hδ k (p, q) := by
      rw [integral_const_mul, hΦ_int_one, mul_one]
    conv_lhs => rw [h1]
    rw [← integral_sub (hΦ_int.const_mul _) huΦ_int]
    exact setIntegral_congr_fun hK_cpt.isClosed.measurableSet fun q _ ↦ by ring
  rw [Real.dist_eq, hdiff]
  have hle : ‖∫ q in K, (Function.uncurry u p - Function.uncurry u q) *
      mollifyKernel hδ k (p, q)‖ ≤ ε / 2 := by
    calc ‖∫ q in K, (Function.uncurry u p - Function.uncurry u q) * mollifyKernel hδ k (p, q)‖
        ≤ ∫ q in K, (ε / 2) * mollifyKernel hδ k (p, q) := by
          refine norm_integral_le_of_norm_le (hΦ_int.const_mul (ε / 2)) ?_
          filter_upwards [ae_restrict_mem hK_cpt.isClosed.measurableSet] with q hqK
          by_cases h0 : mollifyKernel hδ k (p, q) = 0
          · simp [h0]
          · have h1 := dist_le_rOut_of_normed_ne_zero volume (ρx k) (a := p.1) (b := q.1)
              fun h ↦ h0 (by change (ρx k).normed _ _ * (ρt k).normed _ _ = 0; rw [h, zero_mul])
            have h2 : dist p.2 q.2 ≤ (ρx k).rOut := by
              simpa [ρx, ρt] using dist_le_rOut_of_normed_ne_zero volume (ρt k)
                (a := p.2) (b := q.2)
                fun h ↦ h0 (by change (ρx k).normed _ _ * (ρt k).normed _ _ = 0; rw [h, mul_zero])
            have hu_le : |Function.uncurry u p - Function.uncurry u q| ≤ ε / 2 := by
              have h := (hη_uc p hK_p q hqK
                (by rw [Prod.dist_eq]; exact (max_le h1 h2).trans_lt hk)).le
              rwa [Real.dist_eq] at h
            rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (hΦ_nonneg q)]
            exact mul_le_mul_of_nonneg_right hu_le (hΦ_nonneg q)
      _ = (ε / 2) * ∫ q in K, mollifyKernel hδ k (p, q) := integral_const_mul _ _
      _ = ε / 2 := by rw [hΦ_int_one, mul_one]
  exact (show |∫ q in K, (Function.uncurry u p - Function.uncurry u q) *
    mollifyKernel hδ k (p, q)| ≤ ε / 2 from hle).trans_lt (half_lt_self hε)

/-- Local smooth caloric approximation of a continuous distributional heat solution on a compact
box `closedBall x₀ r₂ ×ˢ Icc a' b₁ ⊆ Ω ×ˢ I`. -/
private lemma exists_smooth_caloric_approx
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {I : Set ℝ}
    {u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hΩ : IsOpen Ω) (hI : IsOpen I)
    (hu : ContinuousOn (Function.uncurry u) (Ω ×ˢ I))
    (hdist : ∀ (φ : EuclideanSpace ℝ (Fin n) → ℝ → ℝ),
      ContDiff ℝ 2 (Function.uncurry φ) → HasCompactSupport (Function.uncurry φ) →
      tsupport (Function.uncurry φ) ⊆ Ω ×ˢ I → (∀ x t, 0 ≤ φ x t) →
      ∫ p : EuclideanSpace ℝ (Fin n) × ℝ,
        u p.1 p.2 * (-deriv (fun s ↦ φ p.1 s) p.2 - Δ (fun y ↦ φ y p.2) p.1) = 0)
    {x₀ : EuclideanSpace ℝ (Fin n)} {r₂ a' b₁ : ℝ}
    (hr₂ : 0 ≤ r₂) (hab : a' ≤ b₁)
    (hsub : closedBall x₀ r₂ ×ˢ Icc a' b₁ ⊆ Ω ×ˢ I) :
    ∃ w : ℕ → EuclideanSpace ℝ (Fin n) → ℝ → ℝ,
      (∀ k, ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry (w k))) ∧
      (∀ k, ∀ y ∈ closedBall x₀ r₂, ∀ s ∈ Icc a' b₁,
        deriv (fun r ↦ w k y r) s = Δ (fun z ↦ w k z s) y) ∧
      TendstoUniformlyOn (fun k ↦ Function.uncurry (w k)) (Function.uncurry u) atTop
        (closedBall x₀ r₂ ×ˢ Icc a' b₁) := by
  have hball_sub : closedBall x₀ r₂ ⊆ Ω := fun y hy ↦
    (@hsub (y, a') ⟨hy, ⟨le_rfl, hab⟩⟩).1
  have hIcc_sub : Icc a' b₁ ⊆ I := fun s hs ↦
    (@hsub (x₀, s) ⟨mem_closedBall_self hr₂, hs⟩).2
  obtain ⟨δ₁, hδ₁, hδ₁_sub⟩ := (isCompact_closedBall x₀ r₂).exists_cthickening_subset_open hΩ
    hball_sub
  obtain ⟨δ₂, hδ₂, hδ₂_sub⟩ := isCompact_Icc.exists_cthickening_subset_open hI hIcc_sub
  let δ : ℝ := min δ₁ δ₂ / 2
  have hδ : 0 < δ := half_pos (lt_min hδ₁ hδ₂)
  set K := closedBall x₀ (r₂ + δ) ×ˢ Icc (a' - δ) (b₁ + δ)
  have hK_cpt : IsCompact K := (isCompact_closedBall x₀ (r₂ + δ)).prod isCompact_Icc
  have hK_sub : K ⊆ Ω ×ˢ I := fun q hq ↦
    ⟨hδ₁_sub (closedBall_add_subset_cthickening hr₂
      (closedBall_subset_closedBall (by dsimp [δ]; linarith [min_le_left δ₁ δ₂]) hq.1)),
      hδ₂_sub (Icc_expand_subset_cthickening hab
        (Icc_subset_Icc (by dsimp [δ]; linarith [min_le_right δ₁ δ₂])
          (by dsimp [δ]; linarith [min_le_right δ₁ δ₂]) hq.2))⟩
  have hu_int : IntegrableOn (Function.uncurry u) K volume :=
    (hu.mono hK_sub).integrableOn_compact hK_cpt
  let w : ℕ → EuclideanSpace ℝ (Fin n) → ℝ → ℝ := fun k x t ↦
    ∫ q in K, Function.uncurry u q * mollifyKernel hδ k ((x, t), q)
  refine ⟨w, fun k ↦ contDiffOn_univ.mp (contDiffOn_setIntegral_kernel hK_cpt hu_int isOpen_univ
      (contDiff_mollifyKernel hδ k).contDiffOn),
    fun k x hx t ht ↦ mollify_pde hu hdist hδ hK_sub k hx ht,
    mollify_tendstoUniformlyOn hδ (hu.mono hK_sub)⟩

/-- Uniform convergence on a compact box `B` implies convergence of weighted set integrals
`∫ z in B, f k z * G z → ∫ z in B, f₀ z * G z` for any continuous weight `G` on `B`. -/
private lemma tendsto_setIntegral_mul_of_tendstoUniformlyOn
    {B : Set (EuclideanSpace ℝ (Fin n) × ℝ)} (hB_cpt : IsCompact B)
    {f : ℕ → EuclideanSpace ℝ (Fin n) × ℝ → ℝ} {f₀ G : EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    (hf_cont : ∀ k, ContinuousOn (f k) B) (hf₀_cont : ContinuousOn f₀ B)
    (hG_cont : ContinuousOn G B) (hunif : TendstoUniformlyOn f f₀ atTop B) :
    Tendsto (fun k ↦ ∫ z in B, f k z * G z) atTop (𝓝 (∫ z in B, f₀ z * G z)) := by
  obtain ⟨MG, hMG⟩ := hB_cpt.exists_bound_of_continuousOn hG_cont
  rw [Metric.tendsto_nhds]; intro ε hε
  let D : ℝ := max MG 0 * volume.real B + 1
  have hD_pos : 0 < D := by
    have : 0 ≤ max MG 0 * volume.real B := mul_nonneg (le_max_right _ _) measureReal_nonneg
    dsimp [D]; linarith
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hunif (ε / D) (div_pos hε hD_pos)] with k hk
  rw [Real.dist_eq, ← integral_sub (f := fun z ↦ f k z * G z) (g := fun z ↦ f₀ z * G z)
    (((hf_cont k).mul hG_cont).integrableOn_compact hB_cpt)
    ((hf₀_cont.mul hG_cont).integrableOn_compact hB_cpt)]
  have hle : ‖∫ z in B, (f k z * G z - f₀ z * G z)‖ ≤ (max MG 0 * (ε / D)) * volume.real B := by
    calc ‖∫ z in B, (f k z * G z - f₀ z * G z)‖
        ≤ ∫ _ in B, max MG 0 * (ε / D) := by
          refine norm_integral_le_of_norm_le
            (integrableOn_const (hs := hB_cpt.measure_lt_top.ne)) ?_
          filter_upwards [ae_restrict_mem hB_cpt.isClosed.measurableSet] with z hzB
          rw [show f k z * G z - f₀ z * G z = G z * (f k z - f₀ z) by ring, norm_mul]
          have h2 : ‖f k z - f₀ z‖ ≤ ε / D := by
            have hd := hk z hzB; rw [Real.dist_eq, abs_sub_comm] at hd; exact hd.le
          exact mul_le_mul ((hMG z hzB).trans (le_max_left _ _)) h2 (norm_nonneg _)
            (le_max_right _ _)
      _ = (max MG 0 * (ε / D)) * volume.real B := by
          rw [setIntegral_const, smul_eq_mul, mul_comm]
  have hlt : (max MG 0 * (ε / D)) * volume.real B < ε := by
    rw [show (max MG 0 * (ε / D)) * volume.real B = (max MG 0 * volume.real B) * (ε / D) by ring,
      mul_div_assoc', div_lt_iff₀ hD_pos]
    have : max MG 0 * volume.real B < D := by dsimp [D]; linarith
    nlinarith
  exact (show |∫ z in B, (f k z * G z - f₀ z * G z)| ≤ _ from hle).trans_lt hlt

/-- Derivative-free cutoff Duhamel representation for continuous distributional heat solutions. -/
private lemma caloric_eq_setIntegral_cutKernel_of_distributional
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {I : Set ℝ}
    {u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hΩ : IsOpen Ω) (hI : IsOpen I)
    (hu : ContinuousOn (Function.uncurry u) (Ω ×ˢ I))
    (hdist : ∀ (φ : EuclideanSpace ℝ (Fin n) → ℝ → ℝ),
      ContDiff ℝ 2 (Function.uncurry φ) → HasCompactSupport (Function.uncurry φ) →
      tsupport (Function.uncurry φ) ⊆ Ω ×ˢ I → (∀ x t, 0 ≤ φ x t) →
      ∫ p : EuclideanSpace ℝ (Fin n) × ℝ,
        u p.1 p.2 * (-deriv (fun s ↦ φ p.1 s) p.2 - Δ (fun y ↦ φ y p.2) p.1) = 0)
    {x₀ : EuclideanSpace ℝ (Fin n)} {r₁ r₂ a' t₀ b₁ : ℝ}
    (hr₁ : 0 ≤ r₁) (hr₁₂ : r₁ < r₂) (hat₀ : a' < t₀)
    (hsub : closedBall x₀ r₂ ×ˢ Icc a' b₁ ⊆ Ω ×ˢ I)
    {x : EuclideanSpace ℝ (Fin n)} {t : ℝ}
    (hx : x ∈ ball x₀ r₁) (ht : t ∈ Ioo t₀ b₁) :
    u x t = ∫ q in (closedBall x₀ r₂ ×ˢ Icc a' b₁),
      caloricCutKernel (spatialRadialCutoff x₀ r₁ r₂) (temporalTransition a' t₀) (x, t) q *
        u q.1 q.2 := by
  have hr₂ : 0 ≤ r₂ := hr₁.trans hr₁₂.le
  have hab : a' ≤ b₁ := (hat₀.trans (ht.1.trans ht.2)).le
  obtain ⟨w, hw_cd, hw_pde, hw_unif⟩ :=
    exists_smooth_caloric_approx hΩ hI hu hdist hr₂ hab hsub
  set η := spatialRadialCutoff x₀ r₁ r₂
  set θ := temporalTransition a' t₀
  set B : Set (EuclideanSpace ℝ (Fin n) × ℝ) := closedBall x₀ r₂ ×ˢ Icc a' b₁
  have hB_cpt : IsCompact B := (isCompact_closedBall x₀ r₂).prod isCompact_Icc
  have hxt_B : (x, t) ∈ B :=
    ⟨closedBall_subset_closedBall hr₁₂.le (ball_subset_closedBall hx),
      ⟨(hat₀.trans ht.1).le, ht.2.le⟩⟩
  have hlim_L : Tendsto (fun k ↦ w k x t) atTop (𝓝 (u x t)) := hw_unif.tendsto_at hxt_B
  let r' : ℝ := (dist x x₀ + r₁) / 2; let t₁' : ℝ := (t₀ + t) / 2
  have hx_dist : dist x x₀ < r₁ := mem_ball.mp hx
  have hrr' : dist x x₀ < r' := by dsimp [r']; linarith
  have hr'r₁ : r' < r₁ := by dsimp [r']; linarith
  have hr'0 : 0 ≤ r' := by dsimp [r']; linarith [dist_nonneg (x := x) (y := x₀)]
  have ht₀t₁' : t₀ < t₁' := by dsimp [t₁']; linarith [ht.1]
  have ht₁'t : t₁' < t := by dsimp [t₁']; linarith [ht.1]
  have hK_q : Continuous (fun q : EuclideanSpace ℝ (Fin n) × ℝ ↦
      caloricCutKernel η θ (x, t) q) := by
    have hcomp : Continuous (fun q : EuclideanSpace ℝ (Fin n) × ℝ ↦
        Function.uncurry (caloricCutKernel η θ) ((x, t), q)) :=
      (contDiffOn_caloricCutKernel (b₂ := b₁ + 1) hr'0 hr'r₁ hr₁₂ hat₀ ht₀t₁').continuousOn
        |>.comp_continuous (continuous_const.prodMk continuous_id)
        fun q ↦ ⟨⟨mem_ball.mpr hrr', ⟨ht₁'t, by linarith [ht.2]⟩⟩, mem_univ q⟩
    simpa only [Function.uncurry_apply_pair] using hcomp
  have hlim_R : Tendsto (fun k ↦ ∫ q in B, caloricCutKernel η θ (x, t) q * w k q.1 q.2)
      atTop (𝓝 (∫ q in B, caloricCutKernel η θ (x, t) q * u q.1 q.2)) := by
    have h := tendsto_setIntegral_mul_of_tendstoUniformlyOn (f := fun k ↦ Function.uncurry (w k))
      (f₀ := Function.uncurry u) (G := caloricCutKernel η θ (x, t)) hB_cpt
      (fun k ↦ (hw_cd k).continuous.continuousOn) (hu.mono hsub) hK_q.continuousOn hw_unif
    have h1 : (∫ q in B, Function.uncurry u q * caloricCutKernel η θ (x, t) q) =
        ∫ q in B, caloricCutKernel η θ (x, t) q * u q.1 q.2 :=
      setIntegral_congr_fun hB_cpt.isClosed.measurableSet fun q _ ↦ mul_comm _ _
    rw [h1] at h
    exact h.congr fun k ↦
      setIntegral_congr_fun hB_cpt.isClosed.measurableSet fun q _ ↦ mul_comm _ _
  have hlim_L' : Tendsto (fun k ↦ ∫ q in B, caloricCutKernel η θ (x, t) q * w k q.1 q.2)
      atTop (𝓝 (u x t)) :=
    hlim_L.congr fun k ↦ caloric_eq_setIntegral_cutKernel_of_smooth hr₁ hr₁₂ hat₀ (hw_cd k)
      (hw_pde k) hx ht
  exact tendsto_nhds_unique hlim_L' hlim_R

/-- On a compact box `B`, if `wk → u` uniformly and `B ⊆ Ω ×ˢ I` with `u` and `wk` satisfying the
cutoff Duhamel representation with smooth kernel `F` on `U ×ˢ univ`, then `deriv (wk k x₀) t' →
deriv (u x₀) t'` and `Δ (wk k · t') x₀ → Δ (u · t') x₀`. -/
private lemma tendsto_deriv_and_laplacian_of_cutKernel
    {F : (EuclideanSpace ℝ (Fin n) × ℝ) × (EuclideanSpace ℝ (Fin n) × ℝ) → ℝ}
    {U B : Set (EuclideanSpace ℝ (Fin n) × ℝ)} (hU_open : IsOpen U) (hB_cpt : IsCompact B)
    (hF_cd : ContDiffOn ℝ (⊤ : ℕ∞) F (U ×ˢ univ))
    {x₀ : EuclideanSpace ℝ (Fin n)} {t' : ℝ} (hxt_U : (x₀, t') ∈ U)
    {u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ} {wk : ℕ → EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hu_cont : ContinuousOn (Function.uncurry u) B)
    (hwk_cont : ∀ k, ContinuousOn (Function.uncurry (wk k)) B)
    (hwk_unif : TendstoUniformlyOn (fun k ↦ Function.uncurry (wk k)) (Function.uncurry u) atTop B)
    (hu_eq : ∀ q ∈ U, u q.1 q.2 = ∫ z in B, Function.uncurry u z * F (q, z))
    (hwk_eq : ∀ k, ∀ q ∈ U, wk k q.1 q.2 = ∫ z in B, Function.uncurry (wk k) z * F (q, z)) :
    Tendsto (fun k ↦ deriv (wk k x₀) t') atTop (𝓝 (deriv (u x₀) t')) ∧
      Tendsto (fun k ↦ Δ (fun y ↦ wk k y t') x₀) atTop (𝓝 (Δ (fun y ↦ u y t') x₀)) := by
  have hGt_cont : ContinuousOn (fun z ↦ deriv (fun s ↦ F ((x₀, s), z)) t') B := by
    have hD1 := hF_cd.continuousOn_fderiv_of_isOpen (hU_open.prod isOpen_univ) (by simp)
    have hcomp : ContinuousOn (fun z : EuclideanSpace ℝ (Fin n) × ℝ ↦
        fderiv ℝ F ((x₀, t'), z) (((0 : EuclideanSpace ℝ (Fin n)), (1 : ℝ)),
          ((0 : EuclideanSpace ℝ (Fin n)), (0 : ℝ)))) B :=
      (hD1.comp ((continuous_const.prodMk continuous_id).continuousOn)
        (fun z _ ↦ ⟨hxt_U, mem_univ z⟩)).clm_apply continuousOn_const
    refine hcomp.congr fun z _ ↦ ?_
    have hF_at := (hF_cd.contDiffAt ((hU_open.prod isOpen_univ).mem_nhds
      (x := ((x₀, t'), z)) ⟨hxt_U, mem_univ z⟩)).differentiableAt (by simp)
    exact (hF_at.hasFDerivAt.comp_hasDerivAt t'
      (((hasDerivAt_const t' x₀).prodMk (hasDerivAt_id' t')).prodMk
        (hasDerivAt_const t' z))).deriv
  have hGΔ_cont : ContinuousOn (fun z ↦ Δ (fun y ↦ F ((y, t'), z)) x₀) B := by
    obtain ⟨hVx_open, hFx_cd⟩ := contDiffOn_spaceSlice hU_open hF_cd t' 2
    set Vx := {y : EuclideanSpace ℝ (Fin n) | (y, t') ∈ U}
    let b := EuclideanSpace.basisFun (Fin n) ℝ
    have hdir (i : Fin n) : ContinuousOn (fun z : EuclideanSpace ℝ (Fin n) × ℝ ↦
        fderiv ℝ (fun y ↦ fderiv ℝ (fun w ↦ F ((w, t'), z)) y (b i)) x₀ (b i)) B := by
      have hG1 : ContDiffOn ℝ 1
          (fun yz : EuclideanSpace ℝ (Fin n) × (EuclideanSpace ℝ (Fin n) × ℝ) ↦
            fderiv ℝ (fun w ↦ F ((w, t'), yz.2)) yz.1 (b i)) (Vx ×ˢ univ) :=
        (ContDiffOn.fderiv_partial_of_isOpen (m := 1) hFx_cd
          (hVx_open.prod isOpen_univ)).clm_apply contDiffOn_const
      have hG2 := (ContDiffOn.fderiv_partial_of_isOpen (m := 0) (by simpa using hG1)
        (hVx_open.prod isOpen_univ)).continuousOn
      exact (hG2.comp ((continuous_const.prodMk continuous_id).continuousOn)
        (fun z _ ↦ ⟨hxt_U, mem_univ z⟩)).clm_apply continuousOn_const
    refine (continuousOn_finsetSum Finset.univ fun i _ ↦ hdir i).congr fun z _ ↦ ?_
    have hFz : ContDiffAt ℝ 2 (fun y ↦ F ((y, t'), z)) x₀ :=
      ((hF_cd.contDiffAt ((hU_open.prod isOpen_univ).mem_nhds
        (x := ((x₀, t'), z)) ⟨hxt_U, mem_univ z⟩)).comp x₀
          ((contDiffAt_id.prodMk contDiffAt_const).prodMk contDiffAt_const)).of_le (by simp)
    exact TauCeti.laplacian_eq_sum_fderiv_fderiv_apply b
      ((hFz.fderiv_right (by norm_num)).differentiableAt one_ne_zero)
  have hdt_of : ∀ (v : EuclideanSpace ℝ (Fin n) → ℝ → ℝ), ContinuousOn (Function.uncurry v) B →
      (∀ q ∈ U, v q.1 q.2 = ∫ z in B, Function.uncurry v z * F (q, z)) →
      deriv (v x₀) t' = ∫ z in B, Function.uncurry v z * deriv (fun s ↦ F ((x₀, s), z)) t' :=
    fun v hv_cont hv_eq ↦ by
      have hslice : (fun s ↦ v x₀ s) =ᶠ[𝓝 t']
          fun s ↦ ∫ z in B, Function.uncurry v z * F ((x₀, s), z) :=
        (((continuous_const.prodMk continuous_id).continuousAt.tendsto).eventually
          (hU_open.mem_nhds hxt_U)).mono fun s hs ↦ hv_eq (x₀, s) hs
      rw [hslice.deriv_eq]
      exact (hasDerivAt_time_setIntegral_kernel hB_cpt (hv_cont.integrableOn_compact hB_cpt)
        hU_open hF_cd hxt_U).deriv
  have hΔ_of : ∀ (v : EuclideanSpace ℝ (Fin n) → ℝ → ℝ), ContinuousOn (Function.uncurry v) B →
      (∀ q ∈ U, v q.1 q.2 = ∫ z in B, Function.uncurry v z * F (q, z)) →
      Δ (fun y ↦ v y t') x₀ = ∫ z in B, Function.uncurry v z * Δ (fun y ↦ F ((y, t'), z)) x₀ :=
    fun v hv_cont hv_eq ↦ by
      rw [(laplacian_congr_nhds
        ((((continuous_id.prodMk continuous_const).continuousAt.tendsto).eventually
          (hU_open.mem_nhds hxt_U)).mono fun y hy ↦ hv_eq (y, t') hy)).self_of_nhds]
      exact laplacian_space_setIntegral_kernel hB_cpt (hv_cont.integrableOn_compact hB_cpt)
        hU_open hF_cd hxt_U
  exact ⟨by
      rw [hdt_of u hu_cont hu_eq]
      exact (tendsto_setIntegral_mul_of_tendstoUniformlyOn hB_cpt hwk_cont hu_cont hGt_cont
        hwk_unif).congr fun k ↦ (hdt_of (wk k) (hwk_cont k) (hwk_eq k)).symm,
    by
      rw [hΔ_of u hu_cont hu_eq]
      exact (tendsto_setIntegral_mul_of_tendstoUniformlyOn hB_cpt hwk_cont hu_cont hGΔ_cont
        hwk_unif).congr fun k ↦ (hΔ_of (wk k) (hwk_cont k) (hwk_eq k)).symm⟩

/-- Local smoothness and classical heat equation at `(x₀, t') ∈ Ω ×ˢ I` for a continuous
distributional heat solution. -/
private lemma contDiffAt_and_pde_of_distributional
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {I : Set ℝ}
    {u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hΩ : IsOpen Ω) (hI : IsOpen I)
    (hu : ContinuousOn (Function.uncurry u) (Ω ×ˢ I))
    (hdist : ∀ (φ : EuclideanSpace ℝ (Fin n) → ℝ → ℝ),
      ContDiff ℝ 2 (Function.uncurry φ) → HasCompactSupport (Function.uncurry φ) →
      tsupport (Function.uncurry φ) ⊆ Ω ×ˢ I → (∀ x t, 0 ≤ φ x t) →
      ∫ p : EuclideanSpace ℝ (Fin n) × ℝ,
        u p.1 p.2 * (-deriv (fun s ↦ φ p.1 s) p.2 - Δ (fun y ↦ φ y p.2) p.1) = 0)
    {x₀ : EuclideanSpace ℝ (Fin n)} {t' : ℝ} (hx₀ : x₀ ∈ Ω) (ht' : t' ∈ I) :
    ContDiffAt ℝ (⊤ : ℕ∞) (Function.uncurry u) (x₀, t') ∧
      deriv (u x₀) t' = Δ (fun y ↦ u y t') x₀ := by
  obtain ⟨r₂, hr₂_pos, hr₂_sub⟩ := Metric.isOpen_iff.mp hΩ x₀ hx₀
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp hI t' ht'
  let r₂' : ℝ := r₂ / 2; let r₁ : ℝ := r₂ / 4; let r' : ℝ := r₂ / 8
  have hr₂' : 0 ≤ r₂' := by dsimp [r₂']; linarith
  have hr'0 : 0 ≤ r' := by dsimp [r']; linarith
  have hrr₁ : r' < r₁ := by dsimp [r', r₁]; linarith
  have hr₁₂ : r₁ < r₂' := by dsimp [r₁, r₂']; linarith
  let a' : ℝ := t' - 3 * δ / 4; let t₀ : ℝ := t' - δ / 2
  let t₁ : ℝ := t' - δ / 4; let b₁ : ℝ := t' + δ / 2
  have hat₀ : a' < t₀ := by dsimp [a', t₀]; linarith
  have ht₀₁ : t₀ < t₁ := by dsimp [t₀, t₁]; linarith
  have hbox_sub : closedBall x₀ r₂' ×ˢ Icc a' b₁ ⊆ Ω ×ˢ I := fun q hq ↦
    ⟨hr₂_sub (mem_ball.mpr ((mem_closedBall.mp hq.1).trans_lt (by dsimp [r₂']; linarith))),
      hδ_sub (mem_ball.mpr (by
        rw [Real.dist_eq, abs_lt]
        exact ⟨by dsimp [a'] at hq; linarith [hq.2.1], by dsimp [b₁] at hq; linarith [hq.2.2]⟩))⟩
  set B := closedBall x₀ r₂' ×ˢ Icc a' b₁; set U := ball x₀ r' ×ˢ Ioo t₁ b₁
  have hB_cpt : IsCompact B := (isCompact_closedBall x₀ r₂').prod isCompact_Icc
  have hU_open : IsOpen U := isOpen_ball.prod isOpen_Ioo
  have hxt_U : (x₀, t') ∈ U :=
    ⟨mem_ball_self (by dsimp [r']; linarith), ⟨by dsimp [t₁]; linarith, by dsimp [b₁]; linarith⟩⟩
  set F := Function.uncurry
    (caloricCutKernel (spatialRadialCutoff x₀ r₁ r₂') (temporalTransition a' t₀))
  have hF_cd := contDiffOn_caloricCutKernel (x₀ := x₀) (b₂ := b₁) hr'0 hrr₁ hr₁₂ hat₀ ht₀₁
  have hu_eq : ∀ q ∈ U, u q.1 q.2 = ∫ z in B, Function.uncurry u z * F (q, z) := fun q hq ↦ by
    rw [caloric_eq_setIntegral_cutKernel_of_distributional hΩ hI hu hdist (hr'0.trans hrr₁.le)
      hr₁₂ hat₀ hbox_sub (ball_subset_ball hrr₁.le hq.1) ⟨ht₀₁.trans hq.2.1, hq.2.2⟩]
    exact setIntegral_congr_fun hB_cpt.isClosed.measurableSet fun z _ ↦ mul_comm _ _
  refine ⟨((contDiffOn_setIntegral_kernel hB_cpt ((hu.mono hbox_sub).integrableOn_compact hB_cpt)
      hU_open hF_cd).contDiffAt (hU_open.mem_nhds hxt_U)).congr_of_eventuallyEq
      (Filter.mem_of_superset (hU_open.mem_nhds hxt_U) fun q hq ↦ hu_eq q hq), ?_⟩
  obtain ⟨wk, hwk_cd, hwk_pde, hwk_unif⟩ :=
    exists_smooth_caloric_approx hΩ hI hu hdist hr₂' (by dsimp [a', b₁]; linarith) hbox_sub
  obtain ⟨hlim_dt, hlim_Δ⟩ := tendsto_deriv_and_laplacian_of_cutKernel hU_open hB_cpt hF_cd hxt_U
    (hu.mono hbox_sub) (fun k ↦ (hwk_cd k).continuous.continuousOn) hwk_unif hu_eq
    fun k q hq ↦ by
      rw [caloric_eq_setIntegral_cutKernel_of_smooth (hr'0.trans hrr₁.le) hr₁₂ hat₀ (hwk_cd k)
        (hwk_pde k) (ball_subset_ball hrr₁.le hq.1) ⟨ht₀₁.trans hq.2.1, hq.2.2⟩]
      exact setIntegral_congr_fun hB_cpt.isClosed.measurableSet fun z _ ↦ mul_comm _ _
  exact tendsto_nhds_unique hlim_dt (hlim_Δ.congr fun k ↦ (hwk_pde k x₀ (mem_closedBall_self hr₂')
    t' ⟨by dsimp [a']; linarith, by dsimp [b₁]; linarith⟩).symm)

/-- **Derivative-free cutoff Duhamel representation for continuous heat viscosity solutions**:
if `u` is continuous and a heat viscosity solution on an open cylinder `Ω ×ˢ I`, and
`closedBall x₀ r₂ ×ˢ Icc a' b₁ ⊆ Ω ×ˢ I` with `0 ≤ r₁ < r₂` and `a' < t₀ < b₁`, then for every
`(x, t) ∈ ball x₀ r₁ ×ˢ Ioo t₀ b₁`, `u x t` equals the integral of `caloricCutKernel η θ (x, t) q *
u q.1 q.2` over `closedBall x₀ r₂ ×ˢ Icc a' b₁`. -/
theorem caloric_eq_setIntegral_cutKernel_of_isHeatViscositySolutionOn
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {I : Set ℝ}
    {u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hΩ : IsOpen Ω) (hI : IsOpen I)
    (hu : ContinuousOn (Function.uncurry u) (Ω ×ˢ I))
    (hsol : IsHeatViscositySolutionOn Ω I u)
    {x₀ : EuclideanSpace ℝ (Fin n)} {r₁ r₂ a' t₀ b₁ : ℝ}
    (hr₁ : 0 ≤ r₁) (hr₁₂ : r₁ < r₂) (hat₀ : a' < t₀)
    (hsub : closedBall x₀ r₂ ×ˢ Icc a' b₁ ⊆ Ω ×ˢ I)
    {x : EuclideanSpace ℝ (Fin n)} {t : ℝ}
    (hx : x ∈ ball x₀ r₁) (ht : t ∈ Ioo t₀ b₁) :
    u x t = ∫ q in (closedBall x₀ r₂ ×ˢ Icc a' b₁),
      caloricCutKernel (spatialRadialCutoff x₀ r₁ r₂) (temporalTransition a' t₀) (x, t) q *
        u q.1 q.2 :=
  caloric_eq_setIntegral_cutKernel_of_distributional hΩ hI hu
    (fun _ hφ hφc hφs hφ0 ↦
      integral_heatAdjoint_mul_eq_zero_of_isHeatViscositySolutionOn
        hΩ hI hu hsol hφ hφc hφs hφ0)
    hr₁ hr₁₂ hat₀ hsub hx ht

/-- **Weyl's lemma for the heat equation ($C^\infty$ regularity)**:
every continuous heat viscosity solution on an open cylinder `Ω ×ˢ I` is jointly $C^\infty$ on
`Ω ×ˢ I`. -/
theorem contDiffOn_of_isHeatViscositySolutionOn
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {I : Set ℝ}
    {u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hΩ : IsOpen Ω) (hI : IsOpen I)
    (hu : ContinuousOn (Function.uncurry u) (Ω ×ˢ I))
    (hsol : IsHeatViscositySolutionOn Ω I u) :
    ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry u) (Ω ×ˢ I) := fun _ ⟨hx, ht⟩ ↦
  (contDiffAt_and_pde_of_distributional hΩ hI hu
    (fun _ hφ hφc hφs hφ0 ↦
      integral_heatAdjoint_mul_eq_zero_of_isHeatViscositySolutionOn
        hΩ hI hu hsol hφ hφc hφs hφ0) hx ht).1.contDiffWithinAt

/-- **Weyl's lemma for the heat equation (classical PDE)**:
every continuous heat viscosity solution on an open cylinder `Ω ×ˢ I` satisfies the classical
heat equation `deriv (u x) t = Δ (fun y ↦ u y t) x` everywhere on `Ω ×ˢ I`. -/
theorem isClassicalHeatSolution_of_isHeatViscositySolutionOn
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {I : Set ℝ}
    {u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hΩ : IsOpen Ω) (hI : IsOpen I)
    (hu : ContinuousOn (Function.uncurry u) (Ω ×ˢ I))
    (hsol : IsHeatViscositySolutionOn Ω I u)
    {x : EuclideanSpace ℝ (Fin n)} {t : ℝ} (hx : x ∈ Ω) (ht : t ∈ I) :
    deriv (u x) t = Δ (fun y ↦ u y t) x :=
  (contDiffAt_and_pde_of_distributional hΩ hI hu
    (fun _ hφ hφc hφs hφ0 ↦
      integral_heatAdjoint_mul_eq_zero_of_isHeatViscositySolutionOn
        hΩ hI hu hsol hφ hφc hφs hφ0) hx ht).2

/-- Full equivalence between continuous heat viscosity solutions and classical $C^\infty$ caloric
functions on an open cylinder `Ω ×ˢ I`. -/
theorem isHeatViscositySolutionOn_iff_classical_of_continuousOn
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {I : Set ℝ}
    {u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hΩ : IsOpen Ω) (hI : IsOpen I)
    (hu : ContinuousOn (Function.uncurry u) (Ω ×ˢ I)) :
    IsHeatViscositySolutionOn Ω I u ↔
      ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry u) (Ω ×ˢ I) ∧
        ∀ x ∈ Ω, ∀ t ∈ I, deriv (u x) t = Δ (fun y ↦ u y t) x := by
  constructor
  · intro hsol
    exact ⟨contDiffOn_of_isHeatViscositySolutionOn hΩ hI hu hsol,
      fun x hx t ht ↦ isClassicalHeatSolution_of_isHeatViscositySolutionOn hΩ hI hu hsol hx ht⟩
  · rintro ⟨hcd, hpde⟩
    refine isHeatViscositySolutionOn_of_classical hΩ hI ?_ ?_ hpde
    · intro x hx t ht
      exact ((hcd.contDiffAt ((hΩ.prod hI).mem_nhds ⟨hx, ht⟩)).comp t
        (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by simp)
    · intro x hx t ht
      exact ((hcd.contDiffAt ((hΩ.prod hI).mem_nhds ⟨hx, ht⟩)).comp x
        (contDiffAt_id.prodMk contDiffAt_const)).of_le (by simp)

/-- **Smooth-test Weyl upgrade for heat viscosity solutions**:
if `Ω ⊆ ℝⁿ` and `I ⊆ ℝ` are open, `u` is continuous on `Ω ×ˢ I`, and both `u` and `-u`
satisfy the heat viscosity subsolution inequality against all globally real-analytic
(`ContDiff ℝ ω`) space-time test functions touching from above on `Ω ×ˢ I`, then `u` is a full
`IsHeatViscositySolutionOn Ω I u`. -/
theorem isHeatViscositySolutionOn_of_smooth_tests
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {I : Set ℝ}
    (hΩ : IsOpen Ω) (hI : IsOpen I)
    {u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hu : ContinuousOn (Function.uncurry u) (Ω ×ˢ I))
    (hsub : ∀ (x₀ : EuclideanSpace ℝ (Fin n)) (t₀ : ℝ)
      (φ : EuclideanSpace ℝ (Fin n) → ℝ → ℝ),
      ContDiff ℝ ω (Function.uncurry φ) → TouchesSpaceTimeFromAbove Ω I u φ x₀ t₀ →
      deriv (fun t ↦ φ x₀ t) t₀ - Δ (fun x ↦ φ x t₀) x₀ ≤ 0)
    (hsup : ∀ (x₀ : EuclideanSpace ℝ (Fin n)) (t₀ : ℝ)
      (φ : EuclideanSpace ℝ (Fin n) → ℝ → ℝ),
      ContDiff ℝ ω (Function.uncurry φ) →
      TouchesSpaceTimeFromAbove Ω I (fun x t ↦ -u x t) φ x₀ t₀ →
      deriv (fun t ↦ φ x₀ t) t₀ - Δ (fun x ↦ φ x t₀) x₀ ≤ 0) :
    IsHeatViscositySolutionOn Ω I u := by
  have hdist : ∀ (φ : EuclideanSpace ℝ (Fin n) → ℝ → ℝ),
      ContDiff ℝ 2 (Function.uncurry φ) → HasCompactSupport (Function.uncurry φ) →
      tsupport (Function.uncurry φ) ⊆ Ω ×ˢ I → (∀ x t, 0 ≤ φ x t) →
      ∫ p : EuclideanSpace ℝ (Fin n) × ℝ,
        u p.1 p.2 * (-deriv (fun s ↦ φ p.1 s) p.2 - Δ (fun y ↦ φ y p.2) p.1) = 0 :=
    fun _ hφ hφc hφs hφ0 ↦
      integral_heatAdjoint_mul_eq_zero_of_smooth_tests hΩ hI hu hsub hsup hφ hφc hφs hφ0
  exact (isHeatViscositySolutionOn_iff_classical_of_continuousOn hΩ hI hu).mpr
    ⟨fun _ ⟨hx, ht⟩ ↦
        (contDiffAt_and_pde_of_distributional hΩ hI hu hdist hx ht).1.contDiffWithinAt,
      fun _ hx _ ht ↦ (contDiffAt_and_pde_of_distributional hΩ hI hu hdist hx ht).2⟩

end WeylRegularity

/-! ### Section 3: Cutoff Extension Across `t = 0` and Quantitative $C^{2,1}$ + Taylor Bounds -/

section QuantitativeEstimate

variable {n : ℕ}

/-- Compact norm estimate for a weighted set integral `∫ q in K, g q • v q`. -/
private lemma norm_setIntegral_smul_le_of_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set (EuclideanSpace ℝ (Fin n) × ℝ)} (hK_cpt : IsCompact K)
    {g : EuclideanSpace ℝ (Fin n) × ℝ → ℝ} {v : EuclideanSpace ℝ (Fin n) × ℝ → E}
    {M B : ℝ} (hM : 0 ≤ M)
    (hg : ∀ q ∈ K, |g q| ≤ M) (hv : ∀ q ∈ K, ‖v q‖ ≤ B) :
    ‖∫ q in K, g q • v q‖ ≤ (B * volume.real K) * M := by
  calc ‖∫ q in K, g q • v q‖
      ≤ ∫ _ in K, M * B := by
        refine norm_integral_le_of_norm_le (integrableOn_const (hs := hK_cpt.measure_lt_top.ne)) ?_
        filter_upwards [ae_restrict_mem hK_cpt.isClosed.measurableSet] with q hqK
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul (hg q hqK) (hv q hqK) (norm_nonneg _) hM
    _ = (B * volume.real K) * M := by rw [setIntegral_const, smul_eq_mul]; ring

/-- Uniform bounds on a smooth kernel `F` and its spatial/temporal derivatives on a compact product
`S ×ˢ K ⊆ U ×ˢ univ`. -/
private lemma exists_kernel_c21_bounds
    {F : (EuclideanSpace ℝ (Fin n) × ℝ) × (EuclideanSpace ℝ (Fin n) × ℝ) → ℝ}
    {U S K : Set (EuclideanSpace ℝ (Fin n) × ℝ)} (hU_open : IsOpen U)
    (hS_cpt : IsCompact S) (hK_cpt : IsCompact K) (hS_sub_U : S ⊆ U)
    (hF_cd : ContDiffOn ℝ (⊤ : ℕ∞) F (U ×ˢ univ)) :
    ∃ B₀ B₁ B₂ Bt : ℝ, 0 ≤ B₀ ∧ 0 ≤ B₁ ∧ 0 ≤ B₂ ∧ 0 ≤ Bt ∧
      (∀ p ∈ S, ∀ q ∈ K, ‖F (p, q)‖ ≤ B₀) ∧
      (∀ p ∈ S, ∀ q ∈ K, ‖∇ (fun y ↦ F ((y, p.2), q)) p.1‖ ≤ B₁) ∧
      (∀ p ∈ S, ∀ q ∈ K, ‖fderiv ℝ (fun y ↦ ∇ (fun z ↦ F ((z, p.2), q)) y) p.1‖ ≤ B₂) ∧
      (∀ p ∈ S, ∀ q ∈ K, ‖deriv (fun s ↦ F ((p.1, s), q)) p.2‖ ≤ Bt) := by
  set W : Set (EuclideanSpace ℝ (Fin n) × (ℝ × (EuclideanSpace ℝ (Fin n) × ℝ))) :=
    {xp | ((xp.1, xp.2.1), xp.2.2) ∈ U ×ˢ (univ : Set (EuclideanSpace ℝ (Fin n) × ℝ))}
  have hW_open : IsOpen W :=
    (hU_open.prod isOpen_univ).preimage
      ((continuous_fst.prodMk continuous_snd.fst).prodMk continuous_snd.snd)
  set F' : EuclideanSpace ℝ (Fin n) × (ℝ × (EuclideanSpace ℝ (Fin n) × ℝ)) → ℝ :=
    fun xp ↦ F ((xp.1, xp.2.1), xp.2.2)
  have hF'_cd : ContDiffOn ℝ 2 F' W :=
    (hF_cd.comp ((contDiff_fst.prodMk contDiff_snd.fst).prodMk contDiff_snd.snd).contDiffOn
      fun _ h ↦ h).of_le (by simp)
  set G1 : EuclideanSpace ℝ (Fin n) × (ℝ × (EuclideanSpace ℝ (Fin n) × ℝ)) →
      EuclideanSpace ℝ (Fin n) :=
    fun xp ↦ ∇ (fun y ↦ F' (y, xp.2)) xp.1
  have hG1_cd : ContDiffOn ℝ 1 G1 W :=
    (toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.contDiff.comp_contDiffOn
      (ContDiffOn.fderiv_partial_of_isOpen (m := 1) hF'_cd hW_open)
  have hG2_cont : ContinuousOn
      (fun xp : EuclideanSpace ℝ (Fin n) × (ℝ × (EuclideanSpace ℝ (Fin n) × ℝ)) ↦
        fderiv ℝ (fun y ↦ G1 (y, xp.2)) xp.1) W :=
    (ContDiffOn.fderiv_partial_of_isOpen (m := 0) (by simpa using hG1_cd) hW_open).continuousOn
  set re : (EuclideanSpace ℝ (Fin n) × ℝ) × (EuclideanSpace ℝ (Fin n) × ℝ) →
      EuclideanSpace ℝ (Fin n) × (ℝ × (EuclideanSpace ℝ (Fin n) × ℝ)) :=
    fun pq ↦ (pq.1.1, (pq.1.2, pq.2))
  have hre_cont : Continuous re :=
    continuous_fst.fst.prodMk (continuous_fst.snd.prodMk continuous_snd)
  have hre_mem : ∀ pq ∈ S ×ˢ K, re pq ∈ W := fun pq hpq ↦ ⟨hS_sub_U hpq.1, mem_univ _⟩
  have hF0_cont : ContinuousOn F (S ×ˢ K) :=
    hF_cd.continuousOn.mono (Set.prod_mono hS_sub_U (subset_univ K))
  have hF1_cont : ContinuousOn (fun pq : (EuclideanSpace ℝ (Fin n) × ℝ) ×
      (EuclideanSpace ℝ (Fin n) × ℝ) ↦ ∇ (fun y ↦ F ((y, pq.1.2), pq.2)) pq.1.1) (S ×ˢ K) :=
    hG1_cd.continuousOn.comp hre_cont.continuousOn hre_mem
  have hF2_cont : ContinuousOn (fun pq : (EuclideanSpace ℝ (Fin n) × ℝ) ×
      (EuclideanSpace ℝ (Fin n) × ℝ) ↦
      fderiv ℝ (fun y ↦ ∇ (fun z ↦ F ((z, pq.1.2), pq.2)) y) pq.1.1) (S ×ˢ K) :=
    hG2_cont.comp hre_cont.continuousOn hre_mem
  have hFt_cont : ContinuousOn (fun pq : (EuclideanSpace ℝ (Fin n) × ℝ) ×
      (EuclideanSpace ℝ (Fin n) × ℝ) ↦ deriv (fun s ↦ F ((pq.1.1, s), pq.2)) pq.1.2) (S ×ˢ K) := by
    refine (((hF_cd.continuousOn_fderiv_of_isOpen (hU_open.prod isOpen_univ) (by simp)).mono
      (Set.prod_mono hS_sub_U (subset_univ K))).clm_apply
      (continuousOn_const (c := (((0 : EuclideanSpace ℝ (Fin n)), (1 : ℝ)),
        ((0 : EuclideanSpace ℝ (Fin n)), (0 : ℝ)))))).congr fun pq hpq ↦ ?_
    have hF_at := (hF_cd.contDiffAt ((hU_open.prod isOpen_univ).mem_nhds
      ⟨hS_sub_U hpq.1, mem_univ _⟩)).differentiableAt (by simp)
    have hdir : HasDerivAt (fun s : ℝ ↦ ((pq.1.1, s), pq.2)) ((0, 1), (0, 0)) pq.1.2 :=
      HasDerivAt.prodMk (HasDerivAt.prodMk (hasDerivAt_const pq.1.2 pq.1.1) (hasDerivAt_id' pq.1.2))
        (hasDerivAt_const pq.1.2 pq.2)
    exact (hF_at.hasFDerivAt.comp_hasDerivAt pq.1.2 hdir).deriv
  obtain ⟨B₀, hB₀⟩ := (hS_cpt.prod hK_cpt).exists_bound_of_continuousOn hF0_cont
  obtain ⟨B₁, hB₁⟩ := (hS_cpt.prod hK_cpt).exists_bound_of_continuousOn hF1_cont
  obtain ⟨B₂, hB₂⟩ := (hS_cpt.prod hK_cpt).exists_bound_of_continuousOn hF2_cont
  obtain ⟨Bt, hBt⟩ := (hS_cpt.prod hK_cpt).exists_bound_of_continuousOn hFt_cont
  exact ⟨max B₀ 0, max B₁ 0, max B₂ 0, max Bt 0,
    le_max_right _ _, le_max_right _ _, le_max_right _ _, le_max_right _ _,
    fun p hp q hq ↦ (hB₀ (p, q) ⟨hp, hq⟩).trans (le_max_left _ _),
    fun p hp q hq ↦ (hB₁ (p, q) ⟨hp, hq⟩).trans (le_max_left _ _),
    fun p hp q hq ↦ (hB₂ (p, q) ⟨hp, hq⟩).trans (le_max_left _ _),
    fun p hp q hq ↦ (hBt (p, q) ⟨hp, hq⟩).trans (le_max_left _ _)⟩

/-- Parabolic Taylor inequality at `(0, 0)` from uniform $C^{2,1}$ bounds on
`closedBall 0 r ×ˢ Icc (-r ^ 2) 0`. -/
private lemma caloric_taylor_of_c21_bounds
    {r : ℝ} (hr : 0 < r) {H : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {r' t₁' : ℝ} (hrr' : r < r') (ht₁' : t₁' < -r ^ 2)
    (hH_cd : ContDiffOn ℝ 2 (Function.uncurry H) (ball 0 r' ×ˢ Ioo t₁' (1 : ℝ)))
    {K₂ Kt : ℝ} (hK₂_nn : 0 ≤ K₂)
    (hD2 : ∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) r,
      ‖fderiv ℝ (fun z ↦ ∇ (fun w ↦ H w 0) z) y‖ ≤ K₂)
    (hDt : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) r, ∀ s ∈ Icc (-r ^ 2) 0, |deriv (H x) s| ≤ Kt)
    {x : EuclideanSpace ℝ (Fin n)} {t : ℝ}
    (hx : x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) r) (ht : t ∈ Ioc (-r ^ 2) 0) :
    |H x t - H 0 0 - ⟪∇ (fun y ↦ H y 0) 0, x⟫_ℝ| ≤ max K₂ Kt * (‖x‖ ^ 2 + |t|) := by
  have hr_sub : closedBall (0 : EuclideanSpace ℝ (Fin n)) r ⊆ ball 0 r' :=
    closedBall_subset_ball hrr'
  have hx_norm_le : ‖x‖ ≤ r := (mem_ball_zero_iff.mp hx).le
  have htime : |H x t - H x 0| ≤ Kt * |t| := by
    have hHx_cd : ContDiffOn ℝ 2 (H x) (Ioo t₁' 1) :=
      hH_cd.comp (contDiff_const.prodMk contDiff_id).contDiffOn
        fun s hs ↦ ⟨ball_subset_ball hrr'.le hx, hs⟩
    have hdiff_t : ∀ s ∈ Icc (-r ^ 2) 0, DifferentiableAt ℝ (H x) s := fun s hs ↦
      (hHx_cd.contDiffAt (isOpen_Ioo.mem_nhds
        ⟨ht₁'.trans_le hs.1, hs.2.trans_lt one_pos⟩)).differentiableAt (by norm_num)
    simpa only [Real.norm_eq_abs, sub_zero] using Convex.norm_image_sub_le_of_norm_deriv_le
      (𝕜 := ℝ) (f := H x) (s := Icc (-r ^ 2) 0) (C := Kt) hdiff_t (fun s hs ↦ hDt x hx s hs)
      (convex_Icc _ _) ⟨by nlinarith, le_rfl⟩ ⟨ht.1.le, ht.2⟩
  have hspace : |H x 0 - H 0 0 - ⟪∇ (fun y ↦ H y 0) 0, x⟫_ℝ| ≤ K₂ * ‖x‖ ^ 2 := by
    have hH0_cd : ContDiffOn ℝ 2 (fun y ↦ H y 0) (ball 0 r') :=
      hH_cd.comp (contDiff_id.prodMk contDiff_const).contDiffOn
        fun y hy ↦ ⟨hy, ⟨ht₁'.trans (by nlinarith), one_pos⟩⟩
    have hgrad_diff : ∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) r,
        DifferentiableAt ℝ (fun z ↦ ∇ (fun w ↦ H w 0) z) y := fun y hy ↦
      ((toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.contDiff.contDiffAt.comp y
        ((hH0_cd.contDiffAt (isOpen_ball.mem_nhds (hr_sub hy))).fderiv_right
          (by norm_num))).differentiableAt one_ne_zero
    have hH0_diff : ∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) ‖x‖,
        DifferentiableAt ℝ (fun w ↦ H w 0) y := fun y hy ↦
      (hH0_cd.contDiffAt (isOpen_ball.mem_nhds
        (hr_sub (closedBall_subset_closedBall hx_norm_le hy)))).differentiableAt (by norm_num)
    have hfd_bound : ∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) ‖x‖,
        ‖fderiv ℝ (fun w ↦ H w 0) y - fderiv ℝ (fun w ↦ H w 0) 0‖ ≤ K₂ * ‖x‖ := fun y hy ↦ by
      have hnorm_eq : ‖fderiv ℝ (fun w ↦ H w 0) y - fderiv ℝ (fun w ↦ H w 0) 0‖ =
          ‖∇ (fun w ↦ H w 0) y - ∇ (fun w ↦ H w 0) 0‖ := by
        rw [_root_.gradient, _root_.gradient, ← map_sub]
        exact ((toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.norm_map _).symm
      have hlip := Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
        (f := fun z ↦ ∇ (fun w ↦ H w 0) z) (s := closedBall 0 r) (C := K₂)
        hgrad_diff hD2 (convex_closedBall 0 r) (mem_closedBall_self hr.le)
        (closedBall_subset_closedBall hx_norm_le hy)
      rw [sub_zero] at hlip
      have hyx : ‖y‖ ≤ ‖x‖ := by simpa [mem_closedBall, dist_zero_right] using hy
      exact hnorm_eq.trans_le (hlip.trans (mul_le_mul_of_nonneg_left hyx hK₂_nn))
    have hmvt2 := Convex.norm_image_sub_le_of_norm_fderiv_le' (𝕜 := ℝ)
      (f := fun w ↦ H w 0) (φ := fderiv ℝ (fun w ↦ H w 0) 0)
      (s := closedBall 0 ‖x‖) (C := K₂ * ‖x‖) hH0_diff hfd_bound (convex_closedBall 0 ‖x‖)
      (mem_closedBall_self (norm_nonneg x)) (mem_closedBall.mpr (by rw [dist_zero_right]))
    have hinner_eq : fderiv ℝ (fun w ↦ H w 0) 0 (x - 0) = ⟪∇ (fun y ↦ H y 0) 0, x⟫_ℝ := by
      rw [sub_zero, _root_.gradient]
      exact (congrArg (fun L ↦ L x)
        ((toDual ℝ (EuclideanSpace ℝ (Fin n))).apply_symm_apply _)).symm
    rw [hinner_eq, Real.norm_eq_abs, sub_zero] at hmvt2
    simpa only [sq, mul_assoc] using hmvt2
  rw [show H x t - H 0 0 - ⟪∇ (fun y ↦ H y 0) 0, x⟫_ℝ =
    (H x t - H x 0) + (H x 0 - H 0 0 - ⟪∇ (fun y ↦ H y 0) 0, x⟫_ℝ) by ring]
  calc |(H x t - H x 0) + (H x 0 - H 0 0 - ⟪∇ (fun y ↦ H y 0) 0, x⟫_ℝ)|
      ≤ |H x t - H x 0| + |H x 0 - H 0 0 - ⟪∇ (fun y ↦ H y 0) 0, x⟫_ℝ| := abs_add_le _ _
    _ ≤ Kt * |t| + K₂ * ‖x‖ ^ 2 := add_le_add htime hspace
    _ ≤ max K₂ Kt * |t| + max K₂ Kt * ‖x‖ ^ 2 :=
        add_le_add (mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _))
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))
    _ = max K₂ Kt * (‖x‖ ^ 2 + |t|) := by ring

/-- Left-continuity extension of agreement and the classical heat equation from `Ioo t₁' 0` to
`Ioc t₁' 0` for any $C^2$ extension `H` of `u` across `t = 0`. -/
private lemma smooth_caloric_extend_to_zero
    {r' R t₁' : ℝ} (hr'R : r' < R) (hR2 : -R ^ 2 < t₁') (ht₁'0 : t₁' < 0)
    {u H : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hu_cont : ContinuousOn (Function.uncurry u)
      (ball (0 : EuclideanSpace ℝ (Fin n)) R ×ˢ Ioc (-R ^ 2) 0))
    (hsol : IsHeatViscositySolutionOn (ball (0 : EuclideanSpace ℝ (Fin n)) R) (Ioo (-R ^ 2) 0) u)
    (hH_cd : ContDiffOn ℝ 2 (Function.uncurry H)
      (ball (0 : EuclideanSpace ℝ (Fin n)) r' ×ˢ Ioo t₁' (1 : ℝ)))
    (hH_open : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) r', ∀ t ∈ Ioo t₁' 0, H x t = u x t) :
    (∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) r', ∀ t ∈ Ioc t₁' 0, H x t = u x t) ∧
    (∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) r', ∀ t ∈ Ioc t₁' 0,
      deriv (H x) t = Δ (fun y ↦ H y t) x) := by
  set U : Set (EuclideanSpace ℝ (Fin n) × ℝ) := ball 0 r' ×ˢ Ioo t₁' (1 : ℝ)
  have hU_open : IsOpen U := isOpen_ball.prod isOpen_Ioo
  have hH_eq_top : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) r', ∀ t ∈ Ioc t₁' 0,
      H x t = u x t := by
    intro x hx t ht
    rcases lt_or_eq_of_le ht.2 with hlt | rfl
    · exact hH_open x hx t ⟨ht.1, hlt⟩
    · have hH_s : ContinuousOn (H x) (Ioo t₁' 1) :=
        hH_cd.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
          fun s hs ↦ ⟨hx, hs⟩
      have hH_lim : Tendsto (H x) (𝓝[<] 0) (𝓝 (H x 0)) :=
        (hH_s.continuousAt (isOpen_Ioo.mem_nhds ⟨ht₁'0, one_pos⟩)).tendsto.mono_left
          nhdsWithin_le_nhds
      have hu_lim : Tendsto (u x) (𝓝[<] 0) (𝓝 (u x 0)) := by
        have hmap : Tendsto (fun s : ℝ ↦ (x, s)) (𝓝[<] 0)
            (𝓝[ball (0 : EuclideanSpace ℝ (Fin n)) R ×ˢ Ioc (-R ^ 2) 0] (x, 0)) := by
          rw [tendsto_nhdsWithin_iff]
          refine ⟨(continuous_const.prodMk continuous_id).continuousAt.tendsto.mono_left
            nhdsWithin_le_nhds, ?_⟩
          filter_upwards [Ioo_mem_nhdsLT (hR2.trans ht₁'0)] with s hs
          exact ⟨ball_subset_ball hr'R.le hx, ⟨hs.1, hs.2.le⟩⟩
        exact (hu_cont (x, 0) ⟨ball_subset_ball hr'R.le hx,
          ⟨hR2.trans ht₁'0, le_rfl⟩⟩).tendsto.comp hmap
      have hev : H x =ᶠ[𝓝[<] 0] u x := by
        filter_upwards [Ioo_mem_nhdsLT ht₁'0] with s hs; exact hH_open x hx s hs
      exact tendsto_nhds_unique hH_lim (hu_lim.congr' hev.symm)
  have hH_pde : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) r', ∀ t ∈ Ioc t₁' 0,
      deriv (H x) t = Δ (fun y ↦ H y t) x := by
    have hH_sol : IsHeatViscositySolutionOn (ball (0 : EuclideanSpace ℝ (Fin n)) r')
        (Ioo t₁' 0) H :=
      (hsol.mono isOpen_ball isOpen_Ioo (ball_subset_ball hr'R.le)
        (Ioo_subset_Ioo_left hR2.le)).congr fun x hx t ht ↦ (hH_open x hx t ht).symm
    have hH_open_pde : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) r', ∀ t ∈ Ioo t₁' 0,
        deriv (H x) t = Δ (fun y ↦ H y t) x := fun x hx t ht ↦
      isClassicalHeatSolution_of_isHeatViscositySolutionOn isOpen_ball isOpen_Ioo
        (hH_cd.continuousOn.mono (Set.prod_mono Subset.rfl (Ioo_subset_Ioo_right zero_le_one)))
        hH_sol hx ht
    have hD1_cd : ContDiffOn ℝ 1
        (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ fderiv ℝ (fun y ↦ H y p.2) p.1) U :=
      ContDiffOn.fderiv_partial_of_isOpen (m := 1) hH_cd hU_open
    have hD2_cont : ContinuousOn
        (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦
          fderiv ℝ (fderiv ℝ (fun y ↦ H y p.2)) p.1) U :=
      (ContDiffOn.fderiv_partial_of_isOpen (m := 0) (by simpa using hD1_cd) hU_open).continuousOn
    have hΔH_cont : ContinuousOn
        (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ Δ (fun y ↦ H y p.2) p.1) U := by
      simpa only [Function.comp_def, TauCeti.laplacian_eq_traceL] using
        TauCeti.traceL.continuous.comp_continuousOn hD2_cont
    intro x hx t ht
    rcases lt_or_eq_of_le ht.2 with hlt | rfl
    · exact hH_open_pde x hx t ⟨ht.1, hlt⟩
    · have hH_t : ContDiffOn ℝ 2 (H x) (Ioo t₁' 1) :=
        hH_cd.comp (contDiff_const.prodMk contDiff_id).contDiffOn fun s hs ↦ ⟨hx, hs⟩
      have hdt_lim : Tendsto (deriv (H x)) (𝓝[<] 0) (𝓝 (deriv (H x) 0)) :=
        ((hH_t.continuousOn_deriv_of_isOpen isOpen_Ioo (by norm_num)).continuousAt
          (isOpen_Ioo.mem_nhds ⟨ht₁'0, one_pos⟩)).tendsto.mono_left nhdsWithin_le_nhds
      have hΔ_lim : Tendsto (fun s : ℝ ↦ Δ (fun y ↦ H y s) x) (𝓝[<] 0)
          (𝓝 (Δ (fun y ↦ H y 0) x)) :=
        (((hΔH_cont.comp (continuous_const.prodMk continuous_id).continuousOn
          fun s hs ↦ ⟨hx, hs⟩).continuousAt
          (isOpen_Ioo.mem_nhds ⟨ht₁'0, one_pos⟩)).tendsto).mono_left nhdsWithin_le_nhds
      have hev : deriv (H x) =ᶠ[𝓝[<] 0] fun s : ℝ ↦ Δ (fun y ↦ H y s) x := by
        filter_upwards [Ioo_mem_nhdsLT ht₁'0] with s hs; exact hH_open_pde x hx s hs
      exact tendsto_nhds_unique hdt_lim (hΔ_lim.congr' hev.symm)
  exact ⟨hH_eq_top, hH_pde⟩

/-- Cutoff Duhamel agreement on the open cylinder `ball 0 r' ×ˢ Ioo t₁' 0` with integration up to
`0` (using causality `caloricCutKernel = 0` for `t ≤ s`). -/
private lemma caloric_cut_extension_eq_open
    {r' r₁ r₂ R a' t₀ t₁' : ℝ}
    (hr'0 : 0 ≤ r') (hr'r₁ : r' < r₁) (hr₁r₂ : r₁ < r₂) (hr₂R : r₂ < R)
    (hRa' : -R ^ 2 < a') (hat₀ : a' < t₀) (ht₀t₁' : t₀ < t₁')
    {u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hu_cont : ContinuousOn (Function.uncurry u)
      (ball (0 : EuclideanSpace ℝ (Fin n)) R ×ˢ Ioc (-R ^ 2) 0))
    (hsol : IsHeatViscositySolutionOn (ball (0 : EuclideanSpace ℝ (Fin n)) R) (Ioo (-R ^ 2) 0) u)
    {x : EuclideanSpace ℝ (Fin n)} {t : ℝ}
    (hx : x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) r') (ht : t ∈ Ioo t₁' 0) :
    (∫ q in closedBall (0 : EuclideanSpace ℝ (Fin n)) r₂ ×ˢ Icc a' 0,
      Function.uncurry u q *
        caloricCutKernel (spatialRadialCutoff 0 r₁ r₂) (temporalTransition a' t₀) (x, t) q) =
      u x t := by
  let b₁ : ℝ := t / 2
  have htb₁ : t < b₁ := by dsimp [b₁]; linarith [ht.2]
  have hb₁0 : b₁ < 0 := by dsimp [b₁]; linarith [ht.2]
  have hbox_open : closedBall (0 : EuclideanSpace ℝ (Fin n)) r₂ ×ˢ Icc a' b₁ ⊆
      ball (0 : EuclideanSpace ℝ (Fin n)) R ×ˢ Ioo (-R ^ 2) 0 := fun q hq ↦
    ⟨closedBall_subset_ball hr₂R hq.1, ⟨hRa'.trans_le hq.2.1, hq.2.2.trans_lt hb₁0⟩⟩
  rw [caloric_eq_setIntegral_cutKernel_of_isHeatViscositySolutionOn isOpen_ball isOpen_Ioo
    (hu_cont.mono (Set.prod_mono Subset.rfl Ioo_subset_Ioc_self)) hsol (hr'0.trans hr'r₁.le)
    hr₁r₂ hat₀ hbox_open (ball_subset_ball hr'r₁.le hx) ⟨ht₀t₁'.trans ht.1, htb₁⟩]
  have hsub_box : closedBall (0 : EuclideanSpace ℝ (Fin n)) r₂ ×ˢ Icc a' b₁ ⊆
      closedBall (0 : EuclideanSpace ℝ (Fin n)) r₂ ×ˢ Icc a' 0 :=
    Set.prod_mono Subset.rfl (Icc_subset_Icc_right hb₁0.le)
  rw [← integral_indicator ((isClosed_closedBall.prod isClosed_Icc).measurableSet),
    ← integral_indicator ((isClosed_closedBall.prod isClosed_Icc).measurableSet)]
  refine integral_congr_ae (.of_forall fun q ↦ ?_)
  by_cases hq1 : q ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) r₂ ×ˢ Icc a' b₁
  · rw [indicator_of_mem hq1, indicator_of_mem (hsub_box hq1), mul_comm]; rfl
  · rw [indicator_of_notMem hq1]
    by_cases hq2 : q ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) r₂ ×ˢ Icc a' 0
    · rw [indicator_of_mem hq2]
      have hts : t ≤ q.2 := by
        by_contra hlt; exact hq1 ⟨hq2.1, ⟨hq2.2.1, (not_le.mp hlt).le.trans htb₁.le⟩⟩
      rw [caloricCutKernel_eq_zero_of_le _ _ (p := (x, t)) (q := q) hts, mul_zero]
    · rw [indicator_of_notMem hq2]

/-- **Quantitative interior $C^{2,1}$ and caloric Taylor estimate up to `t = 0`**:
for any `n : ℕ` and `0 < r < R`, there exist `C > 0` and intermediate scales `r < r' < R` and
`t₁' < -r ^ 2` (depending only on `n, r, R`) such that every continuous heat viscosity solution `u`
on `ball 0 R ×ˢ Ioo (-R ^ 2) 0` continuous and bounded by `M ≥ 0` on `ball 0 R ×ˢ Ioc (-R ^ 2) 0`
admits a smooth extension `H` on `ball 0 r' ×ˢ Ioo t₁' 1` agreeing with `u` on
`ball 0 r ×ˢ Ioc (-r ^ 2) 0` (including `t = 0`), solving `∂_t H = Δ H` on
`ball 0 r ×ˢ Ioc (-r ^ 2) 0`, satisfying uniform $C^{2,1}$ bounds `≤ C * M`, and obeying the
caloric Taylor estimate at `(0, 0)`. -/
theorem exists_caloric_interior_c21_taylor_estimate
    (n : ℕ) {r R : ℝ} (hr : 0 < r) (hrR : r < R) :
    ∃ (C : ℝ), 0 < C ∧ ∃ (r' t₁' : ℝ), r < r' ∧ r' < R ∧ t₁' < -r ^ 2 ∧
      ∀ (u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) (M : ℝ), 0 ≤ M →
        ContinuousOn (Function.uncurry u)
          (ball (0 : EuclideanSpace ℝ (Fin n)) R ×ˢ Ioc (-R ^ 2) 0) →
        IsHeatViscositySolutionOn (ball (0 : EuclideanSpace ℝ (Fin n)) R) (Ioo (-R ^ 2) 0) u →
        (∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) R, ∀ t ∈ Ioc (-R ^ 2) 0, |u x t| ≤ M) →
        ∃ H : EuclideanSpace ℝ (Fin n) → ℝ → ℝ,
          ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry H)
            (ball (0 : EuclideanSpace ℝ (Fin n)) r' ×ˢ Ioo t₁' (1 : ℝ)) ∧
          (∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) r, ∀ t ∈ Ioc (-r ^ 2) 0, H x t = u x t) ∧
          (∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) r, ∀ t ∈ Ioc (-r ^ 2) 0,
            deriv (H x) t = Δ (fun y ↦ H y t) x) ∧
          (∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) r, ∀ t ∈ Ioc (-r ^ 2) 0,
            |H x t| + ‖∇ (fun y ↦ H y t) x‖ +
              ‖fderiv ℝ (fun y ↦ ∇ (fun z ↦ H z t) y) x‖ + |deriv (H x) t| ≤ C * M) ∧
          (|u 0 0| + ‖∇ (fun y ↦ H y 0) 0‖ ≤ C * M) ∧
          (∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) r, ∀ t ∈ Ioc (-r ^ 2) 0,
            |u x t - u 0 0 - ⟪∇ (fun y ↦ H y 0) 0, x⟫_ℝ| ≤ C * M * (‖x‖ ^ 2 + |t|)) := by
  let r' : ℝ := (3 * r + R) / 4; let r₁ : ℝ := (r + R) / 2; let r₂ : ℝ := (r + 3 * R) / 4
  have hrr' : r < r' := by dsimp [r']; linarith
  have hr'r₁ : r' < r₁ := by dsimp [r', r₁]; linarith
  have hr₁r₂ : r₁ < r₂ := by dsimp [r₁, r₂]; linarith
  have hr₂R : r₂ < R := by dsimp [r₂]; linarith
  have hr'R : r' < R := hr'r₁.trans (hr₁r₂.trans hr₂R)
  have hr'0 : 0 ≤ r' := (hr.trans hrr').le
  let a' : ℝ := (3 * (-R ^ 2) + (-r ^ 2)) / 4; let t₀ : ℝ := ((-R ^ 2) + (-r ^ 2)) / 2
  let t₁' : ℝ := ((-R ^ 2) + 3 * (-r ^ 2)) / 4
  have hsq_lt : r ^ 2 < R ^ 2 := by nlinarith
  have hRa' : -R ^ 2 < a' := by dsimp [a']; linarith
  have hat₀ : a' < t₀ := by dsimp [a', t₀]; linarith
  have ht₀t₁' : t₀ < t₁' := by dsimp [t₀, t₁']; linarith
  have ht₁'r : t₁' < -r ^ 2 := by dsimp [t₁']; linarith
  have ht₁'0 : t₁' < 0 := ht₁'r.trans (by nlinarith)
  set U : Set (EuclideanSpace ℝ (Fin n) × ℝ) := ball 0 r' ×ˢ Ioo t₁' (1 : ℝ)
  set S : Set (EuclideanSpace ℝ (Fin n) × ℝ) := closedBall 0 r ×ˢ Icc (-r ^ 2) 0
  set K : Set (EuclideanSpace ℝ (Fin n) × ℝ) := closedBall 0 r₂ ×ˢ Icc a' 0
  have hU_open : IsOpen U := isOpen_ball.prod isOpen_Ioo
  have hS_cpt : IsCompact S := (isCompact_closedBall 0 r).prod isCompact_Icc
  have hK_cpt : IsCompact K := (isCompact_closedBall 0 r₂).prod isCompact_Icc
  have hS_sub_U : S ⊆ U := fun p hp ↦
    ⟨closedBall_subset_ball hrr' hp.1, ⟨ht₁'r.trans_le hp.2.1, hp.2.2.trans_lt one_pos⟩⟩
  have hK_sub_cyl : K ⊆ ball (0 : EuclideanSpace ℝ (Fin n)) R ×ˢ Ioc (-R ^ 2) 0 := fun q hq ↦
    ⟨closedBall_subset_ball hr₂R hq.1, ⟨hRa'.trans_le hq.2.1, hq.2.2⟩⟩
  set F : (EuclideanSpace ℝ (Fin n) × ℝ) × (EuclideanSpace ℝ (Fin n) × ℝ) → ℝ :=
    Function.uncurry (caloricCutKernel (spatialRadialCutoff 0 r₁ r₂) (temporalTransition a' t₀))
  have hF_cd : ContDiffOn ℝ (⊤ : ℕ∞) F (U ×ˢ univ) :=
    contDiffOn_caloricCutKernel hr'0 hr'r₁ hr₁r₂ hat₀ ht₀t₁'
  obtain ⟨B₀, B₁, B₂, Bt, hB₀_nn, hB₁_nn, hB₂_nn, hBt_nn, hB₀, hB₁, hB₂, hBt⟩ :=
    exists_kernel_c21_bounds hU_open hS_cpt hK_cpt hS_sub_U hF_cd
  let C : ℝ := (B₀ + B₁ + B₂ + Bt) * volume.real K + 1
  have hC_pos : 0 < C := by
    have : 0 ≤ (B₀ + B₁ + B₂ + Bt) * volume.real K := mul_nonneg (by linarith) measureReal_nonneg
    dsimp [C]; linarith
  refine ⟨C, hC_pos, r', t₁', hrr', hr'R, ht₁'r, ?_⟩
  intro u M hM hu_cont hsol hbound
  have hu_int : IntegrableOn (Function.uncurry u) K volume :=
    (hu_cont.mono hK_sub_cyl).integrableOn_compact hK_cpt
  have hu_K : ∀ q ∈ K, |Function.uncurry u q| ≤ M := fun q hq ↦
    hbound q.1 (hK_sub_cyl hq).1 q.2 (hK_sub_cyl hq).2
  let H : EuclideanSpace ℝ (Fin n) → ℝ → ℝ :=
    fun x t ↦ ∫ q in K, Function.uncurry u q * F ((x, t), q)
  have hH_cd : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry H) U :=
    contDiffOn_setIntegral_kernel hK_cpt hu_int hU_open hF_cd
  obtain ⟨hH_eq_top, hH_pde⟩ := smooth_caloric_extend_to_zero hr'R
    (hRa'.trans (hat₀.trans ht₀t₁')) ht₁'0 hu_cont hsol (hH_cd.of_le (by simp))
    (fun x hx t ht ↦ caloric_cut_extension_eq_open hr'0 hr'r₁ hr₁r₂ hr₂R hRa' hat₀ ht₀t₁'
      hu_cont hsol hx ht)
  have hH0_le : ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) r, ∀ t ∈ Icc (-r ^ 2) 0,
      |H x t| ≤ (B₀ * volume.real K) * M := fun x hx t ht ↦
    norm_setIntegral_smul_le_of_bound hK_cpt hM hu_K fun q hq ↦ hB₀ (x, t) ⟨hx, ht⟩ q hq
  have hH1_le : ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) r, ∀ t ∈ Icc (-r ^ 2) 0,
      ‖∇ (fun y ↦ H y t) x‖ ≤ (B₁ * volume.real K) * M := fun x hx t ht ↦ by
    rw [gradient_space_setIntegral_kernel hK_cpt hu_int hU_open hF_cd (hS_sub_U ⟨hx, ht⟩)]
    exact norm_setIntegral_smul_le_of_bound hK_cpt hM hu_K fun q hq ↦ hB₁ (x, t) ⟨hx, ht⟩ q hq
  have hH2_le : ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) r, ∀ t ∈ Icc (-r ^ 2) 0,
      ‖fderiv ℝ (fun y ↦ ∇ (fun z ↦ H z t) y) x‖ ≤ (B₂ * volume.real K) * M := fun x hx t ht ↦ by
    rw [fderiv_gradient_space_setIntegral_kernel hK_cpt hu_int hU_open hF_cd (hS_sub_U ⟨hx, ht⟩)]
    exact norm_setIntegral_smul_le_of_bound hK_cpt hM hu_K fun q hq ↦ hB₂ (x, t) ⟨hx, ht⟩ q hq
  have hHt_le : ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) r, ∀ t ∈ Icc (-r ^ 2) 0,
      |deriv (H x) t| ≤ (Bt * volume.real K) * M := fun x hx t ht ↦ by
    rw [(hasDerivAt_time_setIntegral_kernel hK_cpt hu_int hU_open hF_cd
      (hS_sub_U ⟨hx, ht⟩)).deriv]
    exact norm_setIntegral_smul_le_of_bound hK_cpt hM hu_K fun q hq ↦ hBt (x, t) ⟨hx, ht⟩ q hq
  refine ⟨H, hH_cd, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx t ht; exact hH_eq_top x (ball_subset_ball hrr'.le hx) t ⟨ht₁'r.trans ht.1, ht.2⟩
  · intro x hx t ht; exact hH_pde x (ball_subset_ball hrr'.le hx) t ⟨ht₁'r.trans ht.1, ht.2⟩
  · intro x hx t ht
    have hxc := ball_subset_closedBall hx; have htc : t ∈ Icc (-r ^ 2) 0 := ⟨ht.1.le, ht.2⟩
    have h0 := hH0_le x hxc t htc; have h1 := hH1_le x hxc t htc
    have h2 := hH2_le x hxc t htc; have ht' := hHt_le x hxc t htc
    dsimp [C]; nlinarith
  · have h00 : H 0 0 = u 0 0 := hH_eq_top 0 (mem_ball_self (hr.trans hrr')) 0 ⟨ht₁'0, le_rfl⟩
    have h0 := hH0_le 0 (mem_closedBall_self hr.le) 0 ⟨by nlinarith, le_rfl⟩
    have h1 := hH1_le 0 (mem_closedBall_self hr.le) 0 ⟨by nlinarith, le_rfl⟩
    rw [h00] at h0
    have h2nn : 0 ≤ (B₂ + Bt) * volume.real K := mul_nonneg (by linarith) measureReal_nonneg
    dsimp [C]; nlinarith
  · intro x hx t ht
    rw [← hH_eq_top x (ball_subset_ball hrr'.le hx) t ⟨ht₁'r.trans ht.1, ht.2⟩,
      ← hH_eq_top 0 (mem_ball_self (hr.trans hrr')) 0 ⟨ht₁'0, le_rfl⟩]
    have htay := caloric_taylor_of_c21_bounds hr hrr' ht₁'r (hH_cd.of_le (by simp))
      (mul_nonneg (mul_nonneg hB₂_nn measureReal_nonneg) hM)
      (fun y hy ↦ hH2_le y hy 0 ⟨by nlinarith, le_rfl⟩)
      (fun y hy s hs ↦ hHt_le y (ball_subset_closedBall hy) s hs) hx ht
    have hmax_le : max (B₂ * volume.real K * M) (Bt * volume.real K * M) ≤ C * M := by
      have hB01 : 0 ≤ (B₀ + B₁) * volume.real K := mul_nonneg (by linarith) measureReal_nonneg
      have hB2 : 0 ≤ B₂ * volume.real K := mul_nonneg hB₂_nn measureReal_nonneg
      have hBt' : 0 ≤ Bt * volume.real K := mul_nonneg hBt_nn measureReal_nonneg
      exact max_le (by dsimp [C]; nlinarith) (by dsimp [C]; nlinarith)
    exact htay.trans (mul_le_mul_of_nonneg_right hmax_le (add_nonneg (sq_nonneg _) (abs_nonneg _)))

/-- Non-vacuity check: $u(x, t) = \|x\|^2 + 4 t$ on `EuclideanSpace ℝ (Fin 2)` satisfies all
hypotheses of `exists_caloric_interior_c21_taylor_estimate` on `ball 0 1 ×ˢ Ioc (-1) 0` with
`M = 4`. -/
example :
    ∃ u : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ,
      u ≠ 0 ∧
      ContinuousOn (Function.uncurry u)
        (ball (0 : EuclideanSpace ℝ (Fin 2)) 1 ×ˢ Ioc (-(1 : ℝ) ^ 2) 0) ∧
      IsHeatViscositySolutionOn (ball (0 : EuclideanSpace ℝ (Fin 2)) 1)
        (Ioo (-(1 : ℝ) ^ 2) 0) u ∧
      (∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
        ∀ t ∈ Ioc (-(1 : ℝ) ^ 2) 0, |u x t| ≤ 4) := by
  refine ⟨fun x t ↦ ‖x‖ ^ 2 + 4 * t, ?_, ?_, ?_, ?_⟩
  · intro h; have h1 := congrFun (congrFun h 0) 1; norm_num at h1
  · exact ((continuous_fst.norm.pow 2).add (continuous_const.mul continuous_snd)).continuousOn
  · refine isHeatViscositySolutionOn_of_classical isOpen_ball isOpen_Ioo
      (fun x _ t _ ↦ by fun_prop)
      (fun x _ t _ ↦ ((contDiff_norm_sq ℝ).add contDiff_const).contDiffAt)
      fun x _ t _ ↦ ?_
    have hd : deriv (fun s : ℝ ↦ ‖x‖ ^ 2 + 4 * s) t = 4 := by
      have h : HasDerivAt (fun s : ℝ ↦ ‖x‖ ^ 2 + 4 * s) (0 + 4 * 1) t :=
        (hasDerivAt_const t (‖x‖ ^ 2)).add ((hasDerivAt_id t).const_mul 4)
      linarith [h.deriv]
    have hΔ : Δ (fun y : EuclideanSpace ℝ (Fin 2) ↦ (‖y‖ ^ 2 + 4 * t : ℝ)) x = 4 := by
      rw [← Pi.add_def, (contDiff_norm_sq ℝ).contDiffAt.laplacian_add contDiffAt_const,
        TauCeti.laplacian_norm_sq, laplacian_const, Pi.zero_apply, finrank_euclideanSpace_fin]
      norm_num
    rw [hd, hΔ]
  · intro x hx t ht
    rw [mem_ball, dist_zero_right] at hx; rw [abs_le]
    have hx2 : ‖x‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg x]
    exact ⟨by nlinarith [ht.1, norm_nonneg x], by nlinarith [ht.2, hx2]⟩

end QuantitativeEstimate

end PaperLib.PDE

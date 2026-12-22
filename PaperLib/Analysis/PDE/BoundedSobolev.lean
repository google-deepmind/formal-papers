/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.EllipticBoundarySystems.BoundaryTrace
public import PaperLib.Analysis.EllipticBoundarySystems.MixedPoincareTrace
public import PaperLib.Analysis.EllipticBoundarySystems.ShearChart
public import PaperLib.Analysis.Sobolev.Duality.Basic
public import PaperLib.Analysis.Sobolev.Stampacchia.Clamp

import Mathlib.Analysis.Distribution.TestFunction
import TauCeti.Analysis.Calculus.BumpFunction.Convolution
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Normed.Module.WeakSpace.Bounded
import TauCeti.Analysis.Sobolev.LipschitzDomain.GlobalExtension
import TauCeti.Analysis.Sobolev.W1p.CompactSupport
import TauCeti.Analysis.Sobolev.W1p.Mollification
import TauCeti.MeasureTheory.Function.Lp.DominatedConvergence
import TauCeti.MeasureTheory.Function.Lp.Holder
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Topology.Algebra.Module.WeakSpace.Basic
import TauCeti.Topology.Algebra.Module.WeakSpace.DiagonalNet
import TauCeti.Topology.Algebra.Module.WeakSpace.GammaConvergence
import TauCeti.Topology.Algebra.Module.WeakSpace.Semicontinuity

/-!
# Bounded Sobolev Operations: Extensions, Bounded Smooth Approximation, Trace Lattice, Products,
and Weak-to-Strong Compactness

Reusable Sobolev infrastructure on bounded Lipschitz domains $\Omega \subseteq \mathbb{R}^d$
($0 < d$) for bounded $H^1(\Omega)$ functions ($W^{1,2}(\Omega) \cap L^\infty(\Omega)$):

1. **Euclidean extension & bounded test-function approximation**:
   `EllipticPDE.exists_extensionL_of_isBoundedLipschitzDomain`,
   `EllipticPDE.exists_seq_testFunction_clamped_tendsto_W1p_of_isBoundedLipschitzDomain`, and
   `EllipticPDE.exists_seq_contDiff_bounded_tendsto_W1p_of_isBoundedLipschitzDomain`, and
   `EllipticPDE.exists_seq_testFunction_tendsto_W1p_of_isBoundedLipschitzDomain`.
2. **Trace compatibility with clamping, lattice parts, and comparisons**:
   `EllipticPDE.frontierTraceEuclidL_clamp_bounds_ae`,
   `EllipticPDE.abs_frontierTraceEuclidL_le_ae`,
   `EllipticPDE.frontierTraceEuclidL_nonneg_ae_of_nonneg_ae`,
   `EllipticPDE.frontierTraceEuclidL_mono_ae`,
   `EllipticPDE.frontierTraceEuclidL_posPart_ae`,
   `EllipticPDE.frontierTraceEuclidL_posPartAbove_ae`,
   `EllipticPDE.frontierTraceEuclidL_negPart_ae`,
   `EllipticPDE.frontierTraceEuclidL_clamp_ae`, and stability of
   `TauCeti.PDE.scalarMixedDirichletSubmodule` under lattice truncations and clamping.
3. **Algebra of $W^{1,2}(\Omega) \cap L^\infty(\Omega)$**:
   `EllipticPDE.w1pMul`, `EllipticPDE.value_w1pMul_ae`, `EllipticPDE.gradient_w1pMul_ae`,
   `EllipticPDE.frontierTraceEuclidL_w1pMul_ae`,
   `EllipticPDE.w1pMul_mem_scalarMixedDirichletSubmodule_left`, and
   `EllipticPDE.w1pMul_mem_scalarMixedDirichletSubmodule_right`.
4. **Weak compactness, Rellich strong $L^2$ convergence, and weighted gradient continuity**:
   `EllipticPDE.tendsto_toWeakSpace_of_bounded_of_tendsto_valueL`,
   `EllipticPDE.tendsto_valueL_of_tendsto_toWeakSpace`,
   `EllipticPDE.tendsto_integral_norm_smul_sq_of_bounded_of_tendsto_valueL`, and
   `EllipticPDE.tendsto_setIntegral_inner_smul_of_bounded_of_tendsto_valueL`.

## Main declarations

* `EllipticPDE.exists_extensionL_of_isBoundedLipschitzDomain`
* `EllipticPDE.exists_seq_testFunction_clamped_tendsto_W1p_of_isBoundedLipschitzDomain`
* `EllipticPDE.exists_seq_contDiff_bounded_tendsto_W1p_of_isBoundedLipschitzDomain`
* `EllipticPDE.exists_seq_testFunction_tendsto_W1p_of_isBoundedLipschitzDomain`
* `EllipticPDE.frontierTraceEuclidL_clamp_bounds_ae`
* `EllipticPDE.abs_frontierTraceEuclidL_le_ae`
* `EllipticPDE.frontierTraceEuclidL_nonneg_ae_of_nonneg_ae`
* `EllipticPDE.frontierTraceEuclidL_mono_ae`
* `EllipticPDE.frontierTraceEuclidL_posPart_ae`,
  `EllipticPDE.frontierTraceEuclidL_posPartAbove_ae`,
  `EllipticPDE.frontierTraceEuclidL_negPart_ae`, `EllipticPDE.frontierTraceEuclidL_clamp_ae`
* `EllipticPDE.posPart_mem_scalarMixedDirichletSubmodule`,
  `EllipticPDE.posPartAbove_mem_scalarMixedDirichletSubmodule`,
  `EllipticPDE.negPart_mem_scalarMixedDirichletSubmodule`,
  `EllipticPDE.clamp_mem_scalarMixedDirichletSubmodule`
* `EllipticPDE.w1pMul`, `EllipticPDE.value_w1pMul_ae`, `EllipticPDE.gradient_w1pMul_ae`,
  `EllipticPDE.frontierTraceEuclidL_w1pMul_ae`,
  `EllipticPDE.w1pMul_mem_scalarMixedDirichletSubmodule_left`,
  `EllipticPDE.w1pMul_mem_scalarMixedDirichletSubmodule_right`
* `EllipticPDE.tendsto_toWeakSpace_of_bounded_of_tendsto_valueL`,
  `EllipticPDE.tendsto_valueL_of_tendsto_toWeakSpace`,
  `EllipticPDE.tendsto_integral_norm_smul_sq_of_bounded_of_tendsto_valueL`,
  `EllipticPDE.tendsto_setIntegral_inner_smul_of_bounded_of_tendsto_valueL`

## References

* Jingzhi Li, Hongyu Liu, Lan Tang, Jiangwen Wang, *Boundary homogenization of a class of
  obstacle problems*, arXiv:2104.06877 (2021) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Bornology Filter MeasureTheory Metric Set TopologicalSpace Topology
open scoped ContDiff Convolution Distributions ENNReal Gradient InnerProductSpace NNReal

namespace EllipticPDE

open TauCeti TauCeti.PDE

/-! ### 1. Euclidean Extension and Clamped Smooth Approximation -/

section BoundedApproximation

variable {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}

private theorem splitOpens_eq_preimage_aux (hd : 0 < d)
    (Ω : Opens (EuclideanSpace ℝ (Fin d))) :
    ((⟨euclideanSplitEquiv hd '' (Ω : Set (EuclideanSpace ℝ (Fin d))),
      (euclideanSplitEquiv hd).toHomeomorph.isOpenMap _ Ω.isOpen⟩ :
      Opens (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))))) :
        Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))))) =
      (euclideanSplitEquiv hd).toAffineIsometryEquiv.symm ⁻¹'
        (Ω : Set (EuclideanSpace ℝ (Fin d))) :=
  (euclideanSplitEquiv hd).toEquiv.image_eq_preimage_symm _

private theorem top_eq_preimage_split (hd : 0 < d) :
    ((⊤ : Opens (EuclideanSpace ℝ (Fin d))) : Set (EuclideanSpace ℝ (Fin d))) =
      (euclideanSplitEquiv hd).toAffineIsometryEquiv ⁻¹'
        ((⊤ : Opens (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))))) :
          Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))))) := by
  ext x; simp

/-- Bounded linear Sobolev extension `T : W^{1,p}(Ω) →L[ℝ] W^{1,p}(ℝ^d)` (`1 ≤ p ≤ ∞`) for any
bounded Lipschitz domain `Ω ⊆ ℝ^d` (`0 < d`). -/
theorem exists_extensionL_of_isBoundedLipschitzDomain (hd : 0 < d)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    ∃ T : W1p volume Ω p →L[ℝ] W1p volume (⊤ : Opens (EuclideanSpace ℝ (Fin d))) p,
      (W1p.restrictL le_top).comp T = ContinuousLinearMap.id ℝ (W1p volume Ω p) := by
  let Ω' : Opens (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1)))) :=
    ⟨euclideanSplitEquiv hd '' (Ω : Set (EuclideanSpace ℝ (Fin d))),
      (euclideanSplitEquiv hd).toHomeomorph.isOpenMap _ Ω.isOpen⟩
  have hΩ'_pre : (Ω' : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))))) =
      (euclideanSplitEquiv hd).toAffineIsometryEquiv.symm ⁻¹'
        (Ω : Set (EuclideanSpace ℝ (Fin d))) :=
    splitOpens_eq_preimage_aux hd Ω
  have hΩ_pre : (Ω : Set (EuclideanSpace ℝ (Fin d))) =
      (euclideanSplitEquiv hd).toAffineIsometryEquiv ⁻¹'
        (Ω' : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))))) := by
    ext x
    change x ∈ (Ω : Set _) ↔
      (euclideanSplitEquiv hd).toAffineIsometryEquiv x ∈ (Ω' : Set _)
    rw [hΩ'_pre, mem_preimage, AffineIsometryEquiv.symm_apply_apply]
  obtain ⟨L, hLD, hbdd'⟩ := IsBoundedLipschitzDomain.exists_isLipschitzDomainWith_image hΩ hd
  obtain ⟨T', hT', -⟩ := W1p.exists_extensionL_of_isLipschitzDomainWith (Ω := Ω') (p := p) hLD hbdd'
  let e := (euclideanSplitEquiv hd).toAffineIsometryEquiv
  let pullΩ : W1p volume Ω p →L[ℝ] W1p volume Ω' p :=
    W1p.compAffineIsometryEquivL e.symm hΩ'_pre
  let pushTop : W1p volume (⊤ : Opens _) p →L[ℝ]
      W1p volume (⊤ : Opens (EuclideanSpace ℝ (Fin d))) p :=
    W1p.compAffineIsometryEquivL e (top_eq_preimage_split hd)
  refine ⟨pushTop.comp (T'.comp pullΩ), ?_⟩
  ext1 u
  refine W1p.ext_value (Lp.ext ?_)
  have hres : W1p.restrictL (le_top : Ω' ≤ ⊤) (T' (pullΩ u)) = pullΩ u :=
    DFunLike.congr_fun hT' (pullΩ u)
  have h1 : W1p.value (W1p.restrictL (le_top : Ω ≤ ⊤) (pushTop (T' (pullΩ u)))) =ᵐ[
      volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))]
      fun x ↦ W1p.value (T' (pullΩ u)) (e x) := by
    filter_upwards [W1p.value_restrictL_ae (le_top : Ω ≤ ⊤) (pushTop (T' (pullΩ u))),
      ae_restrict_of_ae_restrict_of_subset (Set.subset_univ _)
        (W1p.value_compAffineIsometryEquivL_ae e (top_eq_preimage_split hd) (T' (pullΩ u)))]
      with x hx1 hx2
    exact hx1.trans hx2
  have h2 : W1p.value (W1p.restrictL (le_top : Ω' ≤ ⊤) (T' (pullΩ u))) =ᵐ[
      volume.restrict (Ω' : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1)))))]
      W1p.value (T' (pullΩ u)) :=
    W1p.value_restrictL_ae (le_top : Ω' ≤ ⊤) (T' (pullΩ u))
  have h2' : W1p.value (T' (pullΩ u)) =ᵐ[
      volume.restrict (Ω' : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1)))))]
      fun y ↦ W1p.value u (e.symm y) := by
    refine h2.symm.trans ?_
    rw [hres]
    exact W1p.value_compAffineIsometryEquivL_ae e.symm hΩ'_pre u
  have hmp_Ω : MeasurePreserving e
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))
      (volume.restrict (Ω' : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1)))))) := by
    rw [hΩ_pre]
    exact e.measurePreserving.restrict_preimage Ω'.isOpen.measurableSet
  have h3 := (hmp_Ω.quasiMeasurePreserving.ae h2').mono fun x hx ↦ by
    simpa only [Function.comp_apply, e.symm_apply_apply] using hx
  exact h1.trans h3

private lemma testFunction_mem_Icc_of_normedBumpL {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : p ≠ (∞ : ℝ≥0∞)) (φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin d)))
    {w : W1p volume (⊤ : Opens (EuclideanSpace ℝ (Fin d))) p}
    {Φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin d))), ℝ)}
    (hΦ : W1p.ofTestFunctionₗ volume ⊤ p Φ = W1p.normedBumpL hp φ w)
    {a b : ℝ} (hab : a ≤ b)
    (hw_Icc : ∀ᵐ x ∂volume.restrict ((⊤ : Opens (EuclideanSpace ℝ (Fin d))) : Set _),
      W1p.value w x ∈ Icc a b) :
    ∀ x, Φ x ∈ Icc a b := by
  let E := EuclideanSpace ℝ (Fin d)
  let f : E → ℝ := fun x ↦ min (max (W1p.value w x) a) b
  have hf_ae : (W1p.value w : E → ℝ) =ᵐ[volume.restrict ((⊤ : Opens E) : Set E)] f := by
    filter_upwards [hw_Icc] with x hx
    dsimp [f]
    rw [max_eq_left hx.1, min_eq_left hx.2]
  have hf_mem : MemLp f p (volume.restrict ((⊤ : Opens E) : Set E)) :=
    (Lp.memLp (W1p.value w)).ae_eq hf_ae
  have hf_mem_vol : MemLp f p volume := by
    simpa only [Opens.coe_top, Measure.restrict_univ] using hf_mem
  have hf_toLp : hf_mem.toLp f = W1p.value w := by
    apply Lp.ext
    exact hf_mem.coeFn_toLp.trans hf_ae.symm
  have hΦ_conv : (Φ : E → ℝ) =ᵐ[volume]
      φ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f := by
    have hΦ_eq : W1p.value (W1p.ofTestFunctionₗ volume (⊤ : Opens E) p Φ) =
        normedBumpLp hp φ (volume.restrict ((⊤ : Opens E) : Set E)) (hf_mem.toLp f) := by
      rw [hΦ, W1p.value_normedBumpL, hf_toLp]
    have h1 := normedBumpLp_ae_eq_convolution hp φ hf_mem
    rw [← hΦ_eq] at h1
    have h1_vol : (W1p.value (W1p.ofTestFunctionₗ volume (⊤ : Opens E) p Φ) : E → ℝ) =ᵐ[volume]
        φ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f := by
      simpa only [Opens.coe_top, Measure.restrict_univ] using h1
    have h2 : (W1p.value (W1p.ofTestFunctionₗ volume (⊤ : Opens E) p Φ) : E → ℝ) =ᵐ[volume]
        (Φ : E → ℝ) := by
      rw [W1p.value_ofTestFunctionₗ]
      have h2a := testFunctionLp_apply_ae (mu := volume) p Φ
      have htop : volume ≤ volume.restrict ((⊤ : Opens E) : Set E) := by
        rw [Opens.coe_top, Measure.restrict_univ]
      exact h2a.filter_mono (ae_mono htop)
    exact h2.symm.trans h1_vol
  have hf_loc : LocallyIntegrable f volume := hf_mem_vol.locallyIntegrable Fact.out
  have hcont1 : Continuous (Φ : E → ℝ) := Φ.contDiff.continuous
  have hcont2 : Continuous (φ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f) :=
    φ.hasCompactSupport_normed.continuous_convolution_left _ φ.continuous_normed hf_loc
  have hfun_eq : (Φ : E → ℝ) = φ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f :=
    (Continuous.ae_eq_iff_eq volume hcont1 hcont2).mp hΦ_conv
  intro x
  rw [hfun_eq]
  exact φ.normed_convolution_mem_Icc hf_loc
    (Eventually.of_forall fun y ↦ ⟨le_min (le_max_right _ _) hab, min_le_right _ _⟩) x

/-- On a bounded Lipschitz domain `Ω ⊆ ℝ^d` (`0 < d`), if `v ∈ W^{1,p}(Ω)` (`1 ≤ p < ∞`)
satisfies `a ≤ v ≤ b` a.e. on `Ω` with `a ≤ 0 ≤ b`, there exists a sequence of whole-space smooth
compactly supported test functions `φ_n ∈ C_c^∞(ℝ^d)` taking values in `[a, b]` whose
restrictions to `Ω` converge to `v` in `W^{1,p}(Ω)`. -/
theorem exists_seq_testFunction_clamped_tendsto_W1p_of_isBoundedLipschitzDomain (hd : 0 < d)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ (∞ : ℝ≥0∞))
    {a b : ℝ} (ha : a ≤ 0) (hb : 0 ≤ b) (v : W1p volume Ω p)
    (hv_bounds : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
      a ≤ W1p.value v x ∧ W1p.value v x ≤ b) :
    ∃ φ : ℕ → 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin d))), ℝ),
      (∀ n x, φ n x ∈ Icc a b) ∧
      Tendsto (fun n ↦ W1p.restrictL (le_top : Ω ≤ ⊤)
        (W1p.ofTestFunctionₗ volume ⊤ p (φ n))) atTop (𝓝 v) := by
  obtain ⟨T, hT⟩ := exists_extensionL_of_isBoundedLipschitzDomain hd hΩ p
  have hΩ_bdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))) :=
    (isBoundedLipschitzDomain_iff.mp hΩ).1
  obtain ⟨χ, Mχ, hχ_cd, _, hχ_one, hχ_cpt, -, hMχ0, hχM, hχg⟩ :=
    hΩ_bdd.isCompact_closure.exists_contDiff_cutoff_with_bounds isOpen_univ (subset_univ _)
  let w0 : W1p volume (⊤ : Opens (EuclideanSpace ℝ (Fin d))) p :=
    W1p.contDiffSMul χ hχ_cd hMχ0 (fun x _ ↦ hχM x) (fun x _ ↦ hχg x) (T v)
  let w : W1p volume (⊤ : Opens (EuclideanSpace ℝ (Fin d))) p := W1p.clamp hp ha hb w0
  have hres_w : W1p.restrictL (le_top : Ω ≤ ⊤) w = v := by
    refine W1p.ext_value (Lp.ext ?_)
    have hTv : W1p.value (T v) =ᵐ[volume.restrict (Ω : Set _)] W1p.value v := by
      have heq := congrArg (fun S : W1p volume Ω p →L[ℝ] W1p volume Ω p ↦ S v) hT
      have hv_eq : W1p.value (W1p.restrictL (le_top : Ω ≤ ⊤) (T v)) = W1p.value v := by
        simpa using congrArg W1p.value heq
      exact (W1p.value_restrictL_ae (le_top : Ω ≤ ⊤) (T v)).symm.trans (by rw [hv_eq])
    have hw0_val : W1p.value w0 =ᵐ[volume.restrict ((⊤ : Opens (EuclideanSpace ℝ (Fin d))) : Set _)]
        fun x ↦ χ x * W1p.value (T v) x :=
      (W1p.value_contDiffSMul_ae hχ_cd hMχ0 (fun x _ ↦ hχM x) (fun x _ ↦ hχg x) (T v)).mono
        fun x hx ↦ hx.trans (smul_eq_mul _ _)
    have hmono : volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))) ≤
        volume.restrict ((⊤ : Opens (EuclideanSpace ℝ (Fin d))) : Set _) :=
      Measure.restrict_mono (Set.subset_univ _) le_rfl
    filter_upwards [W1p.value_restrictL_ae (le_top : Ω ≤ ⊤) w,
      ae_mono hmono (W1p.value_clamp_ae hp ha hb w0),
      ae_mono hmono hw0_val, hTv, ae_restrict_mem Ω.isOpen.measurableSet, hv_bounds]
      with x h1 h2 h3 h4 hxΩ hvb
    have hχx : χ x = 1 := interior_subset (hχ_one (subset_closure hxΩ))
    rw [h1, h2, h3, hχx, one_mul, h4, max_eq_left hvb.1, min_eq_left hvb.2]
  have hw_Icc :
      ∀ᵐ x ∂volume.restrict ((⊤ : Opens (EuclideanSpace ℝ (Fin d))) : Set _),
        W1p.value w x ∈ Icc a b := by
    filter_upwards [W1p.value_clamp_ae hp ha hb w0] with x hx
    rw [hx]
    exact ⟨le_min (le_max_right _ _) (ha.trans hb), min_le_right _ _⟩
  have hw_supp : ∀ᵐ x ∂volume.restrict ((⊤ : Opens (EuclideanSpace ℝ (Fin d))) : Set _),
      x ∉ tsupport χ → (w : Sobolev1JetLp volume ⊤ p) x = 0 := by
    have hnot : ∀ᵐ x ∂(volume.restrict ((⊤ : Opens (EuclideanSpace ℝ (Fin d))) : Set _)),
        x ∉ tsupport χ → W1p.value w x = 0 := by
      filter_upwards [W1p.value_clamp_ae hp ha hb w0,
        W1p.value_contDiffSMul_ae hχ_cd hMχ0 (fun x _ ↦ hχM x) (fun x _ ↦ hχg x) (T v)]
        with x h1 h2 hxK
      have hχ0 : χ x = 0 := image_eq_zero_of_notMem_tsupport hxK
      rw [h1, h2, hχ0, zero_smul, max_eq_left ha, min_eq_left hb]
    let V : Opens (EuclideanSpace ℝ (Fin d)) := ⟨(tsupport χ)ᶜ, (isClosed_tsupport χ).isOpen_compl⟩
    have hV_val : ∀ᵐ x ∂volume.restrict (V : Set _), W1p.value w x = 0 := by
      rw [ae_restrict_iff' V.isOpen.measurableSet]
      have hnot_vol : ∀ᵐ x ∂volume, x ∉ tsupport χ → W1p.value w x = 0 := by
        simpa only [Opens.coe_top, Measure.restrict_univ] using hnot
      exact Filter.Eventually.mono hnot_vol fun x hx hxV ↦ hx hxV
    have hV_jet := W1p.coe_ae_eq_zero_of_value_ae_eq_zero (le_top : V ≤ ⊤) hV_val
    rw [ae_restrict_iff' V.isOpen.measurableSet] at hV_jet
    exact (Filter.Eventually.mono hV_jet fun x hx hxnot ↦ hx hxnot).filter_mono
      (ae_mono (by simp only [Opens.coe_top, Measure.restrict_univ]; exact le_rfl))
  let ρ : ℕ → ContDiffBump (0 : EuclideanSpace ℝ (Fin d)) :=
    ContDiffBump.shrinking one_pos
  have hρ : Tendsto (fun n ↦ (ρ n).rOut) atTop (𝓝 0) :=
    ContDiffBump.tendsto_rOut_shrinking one_pos
  have hconv_w : Tendsto (fun n ↦ W1p.normedBumpL hp (ρ n) w) atTop (𝓝 w) :=
    W1p.tendsto_normedBumpL hp hρ w
  choose Φ hΦ using fun n ↦ W1p.normedBumpL_mem_range_of_ae_eq_zero hp (ρ n) hχ_cpt hw_supp
  refine ⟨Φ, fun n ↦ testFunction_mem_Icc_of_normedBumpL hp (ρ n) (hΦ n) (ha.trans hb) hw_Icc, ?_⟩
  have hlim := ((W1p.restrictL (le_top : Ω ≤ ⊤)).continuous.tendsto w).comp hconv_w
  rw [hres_w] at hlim
  simpa only [Function.comp_def, hΦ] using hlim


/-- Variant of bounded test-function approximation for symmetric $L^\infty$ bounds `|v| ≤ M`
(`0 ≤ M`) with `C_c^∞(ℝ^d)` test functions bounded pointwise by `M`. -/
theorem exists_seq_contDiff_bounded_tendsto_W1p_of_isBoundedLipschitzDomain (hd : 0 < d)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ (∞ : ℝ≥0∞)) {M : ℝ} (hM : 0 ≤ M) (v : W1p volume Ω p)
    (hv_bd : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), |W1p.value v x| ≤ M) :
    ∃ φ : ℕ → 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin d))), ℝ),
      (∀ n x, |φ n x| ≤ M) ∧
      Tendsto (fun n ↦ W1p.restrictL (le_top : Ω ≤ ⊤)
        (W1p.ofTestFunctionₗ volume ⊤ p (φ n))) atTop (𝓝 v) := by
  obtain ⟨φ, hIcc, hlim⟩ :=
    exists_seq_testFunction_clamped_tendsto_W1p_of_isBoundedLipschitzDomain hd hΩ hp
      (neg_nonpos.mpr hM) hM v (hv_bd.mono fun _ hx ↦ abs_le.mp hx)
  exact ⟨φ, fun n x ↦ abs_le.mpr (hIcc n x), hlim⟩


/-- On a bounded Lipschitz domain `Ω ⊆ ℝ^d` (`0 < d`), every `v ∈ W^{1,p}(Ω)` (`1 ≤ p < ∞`) is
the `W^{1,p}(Ω)`-limit of restrictions of smooth compactly supported test functions
`φ_n ∈ C_c^∞(ℝ^d)`. -/
theorem exists_seq_testFunction_tendsto_W1p_of_isBoundedLipschitzDomain (hd : 0 < d)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ (∞ : ℝ≥0∞)) (v : W1p volume Ω p) :
    ∃ φ : ℕ → 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin d))), ℝ),
      Tendsto (fun n ↦ W1p.restrictL (le_top : Ω ≤ ⊤)
        (W1p.ofTestFunctionₗ volume ⊤ p (φ n))) atTop (𝓝 v) := by
  obtain ⟨T, hT⟩ := exists_extensionL_of_isBoundedLipschitzDomain hd hΩ p
  have hΩ_bdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))) :=
    (isBoundedLipschitzDomain_iff.mp hΩ).1
  obtain ⟨χ, Mχ, hχ_cd, _, hχ_one, hχ_cpt, -, hMχ0, hχM, hχg⟩ :=
    hΩ_bdd.isCompact_closure.exists_contDiff_cutoff_with_bounds isOpen_univ (subset_univ _)
  let w : W1p volume (⊤ : Opens (EuclideanSpace ℝ (Fin d))) p :=
    W1p.contDiffSMul χ hχ_cd hMχ0 (fun x _ ↦ hχM x) (fun x _ ↦ hχg x) (T v)
  have hres_w : W1p.restrictL (le_top : Ω ≤ ⊤) w = v := by
    refine W1p.ext_value (Lp.ext ?_)
    have hTv : W1p.value (T v) =ᵐ[volume.restrict (Ω : Set _)] W1p.value v := by
      have heq := congrArg (fun S : W1p volume Ω p →L[ℝ] W1p volume Ω p ↦ S v) hT
      have hv_eq : W1p.value (W1p.restrictL (le_top : Ω ≤ ⊤) (T v)) = W1p.value v := by
        simpa using congrArg W1p.value heq
      exact (W1p.value_restrictL_ae (le_top : Ω ≤ ⊤) (T v)).symm.trans (by rw [hv_eq])
    have hw_val : W1p.value w =ᵐ[volume.restrict ((⊤ : Opens (EuclideanSpace ℝ (Fin d))) : Set _)]
        fun x ↦ χ x * W1p.value (T v) x :=
      (W1p.value_contDiffSMul_ae hχ_cd hMχ0 (fun x _ ↦ hχM x) (fun x _ ↦ hχg x) (T v)).mono
        fun x hx ↦ hx.trans (smul_eq_mul _ _)
    have hmono : volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))) ≤
        volume.restrict ((⊤ : Opens (EuclideanSpace ℝ (Fin d))) : Set _) :=
      Measure.restrict_mono (Set.subset_univ _) le_rfl
    filter_upwards [W1p.value_restrictL_ae (le_top : Ω ≤ ⊤) w, ae_mono hmono hw_val, hTv,
      ae_restrict_mem Ω.isOpen.measurableSet] with x h1 h2 h3 hxΩ
    have hχx : χ x = 1 := interior_subset (hχ_one (subset_closure hxΩ))
    rw [h1, h2, hχx, one_mul, h3]
  have hw_supp : ∀ᵐ x ∂volume.restrict ((⊤ : Opens (EuclideanSpace ℝ (Fin d))) : Set _),
      x ∉ tsupport χ → (w : Sobolev1JetLp volume ⊤ p) x = 0 := by
    have hnot : ∀ᵐ x ∂(volume.restrict ((⊤ : Opens (EuclideanSpace ℝ (Fin d))) : Set _)),
        x ∉ tsupport χ → W1p.value w x = 0 := by
      filter_upwards [W1p.value_contDiffSMul_ae hχ_cd hMχ0 (fun x _ ↦ hχM x) (fun x _ ↦ hχg x)
        (T v)] with x h1 hxK
      have hχ0 : χ x = 0 := image_eq_zero_of_notMem_tsupport hxK
      rw [h1, hχ0, zero_smul]
    let V : Opens (EuclideanSpace ℝ (Fin d)) := ⟨(tsupport χ)ᶜ, (isClosed_tsupport χ).isOpen_compl⟩
    have hV_val : ∀ᵐ x ∂volume.restrict (V : Set _), W1p.value w x = 0 := by
      rw [ae_restrict_iff' V.isOpen.measurableSet]
      have hnot_vol : ∀ᵐ x ∂volume, x ∉ tsupport χ → W1p.value w x = 0 := by
        simpa only [Opens.coe_top, Measure.restrict_univ] using hnot
      exact Filter.Eventually.mono hnot_vol fun x hx hxV ↦ hx hxV
    have hV_jet := W1p.coe_ae_eq_zero_of_value_ae_eq_zero (le_top : V ≤ ⊤) hV_val
    rw [ae_restrict_iff' V.isOpen.measurableSet] at hV_jet
    exact (Filter.Eventually.mono hV_jet fun x hx hxnot ↦ hx hxnot).filter_mono
      (ae_mono (by simp only [Opens.coe_top, Measure.restrict_univ]; exact le_rfl))
  let ρ : ℕ → ContDiffBump (0 : EuclideanSpace ℝ (Fin d)) := ContDiffBump.shrinking one_pos
  have hρ : Tendsto (fun n ↦ (ρ n).rOut) atTop (𝓝 0) :=
    ContDiffBump.tendsto_rOut_shrinking one_pos
  have hconv_w : Tendsto (fun n ↦ W1p.normedBumpL hp (ρ n) w) atTop (𝓝 w) :=
    W1p.tendsto_normedBumpL hp hρ w
  choose Φ hΦ using fun n ↦ W1p.normedBumpL_mem_range_of_ae_eq_zero hp (ρ n) hχ_cpt hw_supp
  refine ⟨Φ, ?_⟩
  have hlim := ((W1p.restrictL (le_top : Ω ≤ ⊤)).continuous.tendsto w).comp hconv_w
  rw [hres_w] at hlim
  simpa only [Function.comp_def, hΦ] using hlim

end BoundedApproximation

/-! ### 2. Frontier Trace Compatibility with Multipliers, Comparisons, and Lattice Operations -/

section TraceLattice

variable {d : ℕ} (hd : 0 < d) {Ω : Opens (EuclideanSpace ℝ (Fin d))}
  (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))

private lemma exists_subseq_frontierTraceEuclidL_tendsto_ae
    {u : ℕ → W1p volume Ω 2} {v : W1p volume Ω 2}
    (hu : Tendsto u atTop (𝓝 v)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ᵐ x ∂euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))),
        Tendsto (fun n ↦ frontierTraceEuclidL hd hΩ (u (φ n)) x) atTop
          (𝓝 (frontierTraceEuclidL hd hΩ v x)) := by
  have htr : Tendsto (fun n ↦ frontierTraceEuclidL hd hΩ (u n)) atTop
      (𝓝 (frontierTraceEuclidL hd hΩ v)) :=
    ((frontierTraceEuclidL hd hΩ).continuous.tendsto v).comp hu
  exact (tendstoInMeasure_of_tendsto_Lp htr).exists_seq_tendsto_ae

/-- Two-sided trace bounds: if `a ≤ u ≤ b` a.e. on `Ω` with `a ≤ 0 ≤ b`, then `a ≤ γ(u) ≤ b`
a.e. for `σ_∂`. -/
theorem frontierTraceEuclidL_clamp_bounds_ae {a b : ℝ} (ha : a ≤ 0) (hb : 0 ≤ b)
    (u : W1p volume Ω 2)
    (hu : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
      a ≤ W1p.value u x ∧ W1p.value u x ≤ b) :
    ∀ᵐ x ∂euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))),
      a ≤ frontierTraceEuclidL hd hΩ u x ∧ frontierTraceEuclidL hd hΩ u x ≤ b := by
  obtain ⟨φ, hφ_Icc, hφ_lim⟩ :=
    exists_seq_testFunction_clamped_tendsto_W1p_of_isBoundedLipschitzDomain hd hΩ
      ENNReal.ofNat_ne_top ha hb u hu
  obtain ⟨ψ, -, hψ_ae⟩ := exists_subseq_frontierTraceEuclidL_tendsto_ae hd hΩ hφ_lim
  have htr_eq (n : ℕ) :
      frontierTraceEuclidL hd hΩ (W1p.restrictL (le_top : Ω ≤ ⊤)
        (W1p.ofTestFunctionₗ volume ⊤ 2 (φ (ψ n)))) =ᵐ[
          euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))]
        fun x ↦ φ (ψ n) x :=
    frontierTraceEuclidL_ae_eq_of_continuousOn hd hΩ (φ (ψ n)).continuous.continuousOn
      (W1p.value_restrictL_ofTestFunctionₗ_ae le_top (φ (ψ n)))
  filter_upwards [hψ_ae, ae_all_iff.mpr htr_eq] with x hx_lim hx_eq
  have hIcc (n : ℕ) :
      frontierTraceEuclidL hd hΩ (W1p.restrictL (le_top : Ω ≤ ⊤)
        (W1p.ofTestFunctionₗ volume ⊤ 2 (φ (ψ n)))) x ∈ Icc a b := by
    rw [hx_eq n]
    exact hφ_Icc (ψ n) x
  exact isClosed_Icc.mem_of_tendsto hx_lim (Eventually.of_forall hIcc)

/-- Trace $L^\infty$ bound: if `|u| ≤ M` a.e. on `Ω` (`0 ≤ M`), then `|γ(u)| ≤ M` a.e. for `σ_∂`. -/
theorem abs_frontierTraceEuclidL_le_ae {M : ℝ} (hM : 0 ≤ M) (u : W1p volume Ω 2)
    (hu : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), |W1p.value u x| ≤ M) :
    ∀ᵐ x ∂euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))),
      |frontierTraceEuclidL hd hΩ u x| ≤ M :=
  (frontierTraceEuclidL_clamp_bounds_ae hd hΩ (neg_nonpos.mpr hM) hM u
    (hu.mono fun _ hx ↦ abs_le.mp hx)).mono fun _ hx ↦ abs_le.mpr hx

/-- Trace nonnegativity: if `0 ≤ u` a.e. on `Ω`, then `0 ≤ γ(u)` a.e. for `σ_∂`. -/
theorem frontierTraceEuclidL_nonneg_ae_of_nonneg_ae (u : W1p volume Ω 2)
    (hu : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), 0 ≤ W1p.value u x) :
    ∀ᵐ x ∂euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))),
      0 ≤ frontierTraceEuclidL hd hΩ u x := by
  let u_k : ℕ → W1p volume Ω 2 := fun k ↦
    W1p.clamp ENNReal.ofNat_ne_top (neg_nonpos.mpr (Nat.cast_nonneg k)) (Nat.cast_nonneg k) u
  have hu_lim : Tendsto u_k atTop (𝓝 u) :=
    W1p.tendsto_clamp_nat_atTop ENNReal.ofNat_ne_top u
  obtain ⟨ψ, -, hψ_ae⟩ := exists_subseq_frontierTraceEuclidL_tendsto_ae hd hΩ hu_lim
  have huk_nn (k : ℕ) :
      ∀ᵐ x ∂euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))),
        0 ≤ frontierTraceEuclidL hd hΩ (u_k k) x := by
    have hbnd := frontierTraceEuclidL_clamp_bounds_ae hd hΩ (le_refl (0 : ℝ))
      (Nat.cast_nonneg k) (u_k k) (by
        filter_upwards [W1p.value_clamp_ae ENNReal.ofNat_ne_top
          (neg_nonpos.mpr (Nat.cast_nonneg k)) (Nat.cast_nonneg k) u, hu] with x hv hx0
        rw [hv, max_eq_left (hx0.trans' (neg_nonpos.mpr (Nat.cast_nonneg k)))]
        exact ⟨le_min hx0 (Nat.cast_nonneg k), min_le_right _ _⟩)
    exact hbnd.mono fun _ hx ↦ hx.1
  filter_upwards [hψ_ae, ae_all_iff.mpr huk_nn] with x hx_lim hx_nn
  exact ge_of_tendsto hx_lim (Eventually.of_forall fun n ↦ hx_nn (ψ n))

/-- Trace monotonicity: if `u ≤ v` a.e. on `Ω`, then `γ(u) ≤ γ(v)` a.e. for `σ_∂`. -/
theorem frontierTraceEuclidL_mono_ae {u v : W1p volume Ω 2}
    (huv : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
      W1p.value u x ≤ W1p.value v x) :
    ∀ᵐ x ∂euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))),
      frontierTraceEuclidL hd hΩ u x ≤ frontierTraceEuclidL hd hΩ v x := by
  have hdiff : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
      0 ≤ W1p.value (v - u) x := by
    filter_upwards [W1p.value_sub_ae v u, huv] with x h1 h2
    rw [h1, Pi.sub_apply]
    exact sub_nonneg.mpr h2
  have htr := frontierTraceEuclidL_nonneg_ae_of_nonneg_ae hd hΩ (v - u) hdiff
  have hsub : frontierTraceEuclidL hd hΩ (v - u) =
      frontierTraceEuclidL hd hΩ v - frontierTraceEuclidL hd hΩ u :=
    map_sub (frontierTraceEuclidL hd hΩ) v u
  filter_upwards [htr, Lp.coeFn_sub (frontierTraceEuclidL hd hΩ v)
    (frontierTraceEuclidL hd hΩ u)] with x hx1 hx2
  rw [hsub, hx2, Pi.sub_apply, sub_nonneg] at hx1
  exact hx1

/-- Trace commutes with `W1p.posPart`: `γ(u⁺) = max (γ u) 0` a.e. for `σ_∂`. -/
theorem frontierTraceEuclidL_posPart_ae (u : W1p volume Ω 2) :
    frontierTraceEuclidL hd hΩ (W1p.posPart ENNReal.ofNat_ne_top u) =ᵐ[
      euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))]
      fun x ↦ max (frontierTraceEuclidL hd hΩ u x) 0 := by
  obtain ⟨T, hT⟩ := exists_extensionL_of_isBoundedLipschitzDomain hd hΩ 2
  have hsurj : Function.Surjective (W1p.restrictL (p := (2 : ℝ≥0∞)) (mu := volume)
      (le_top : Ω ≤ ⊤)) := fun v ↦ ⟨T v, DFunLike.congr_fun hT v⟩
  have hdense : DenseRange fun φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin d))), ℝ) ↦
      W1p.restrictL (le_top : Ω ≤ ⊤) (W1p.ofTestFunctionₗ volume ⊤ 2 φ) :=
    hsurj.denseRange.comp (W1p.denseRange_ofTestFunctionₗ_top ENNReal.ofNat_ne_top)
      (W1p.restrictL le_top).continuous
  obtain ⟨seq, hseq⟩ := mem_closure_iff_seq_limit.mp (hdense u)
  let σ := euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))
  choose φ hφ using fun n ↦ hseq.1 n
  have hu_seq : Tendsto (fun n ↦
      W1p.restrictL (le_top : Ω ≤ ⊤) (W1p.ofTestFunctionₗ volume ⊤ 2 (φ n))) atTop (𝓝 u) := by
    simpa only [Function.comp_def, hφ] using hseq.2
  have hpos_seq : Tendsto (fun n ↦
      W1p.posPart ENNReal.ofNat_ne_top
        (W1p.restrictL (le_top : Ω ≤ ⊤) (W1p.ofTestFunctionₗ volume ⊤ 2 (φ n))))
      atTop (𝓝 (W1p.posPart ENNReal.ofNat_ne_top u)) :=
    ((W1p.continuous_posPart (mu := volume) (Omega := Ω) (p := 2)
      ENNReal.ofNat_ne_top).tendsto u).comp hu_seq
  have htr_u : Tendsto (fun n ↦ frontierTraceEuclidL hd hΩ
      (W1p.restrictL (le_top : Ω ≤ ⊤) (W1p.ofTestFunctionₗ volume ⊤ 2 (φ n))))
      atTop (𝓝 (frontierTraceEuclidL hd hΩ u)) :=
    ((frontierTraceEuclidL hd hΩ).continuous.tendsto u).comp hu_seq
  have htr_pos : Tendsto (fun n ↦ frontierTraceEuclidL hd hΩ
      (W1p.posPart ENNReal.ofNat_ne_top
        (W1p.restrictL (le_top : Ω ≤ ⊤) (W1p.ofTestFunctionₗ volume ⊤ 2 (φ n)))))
      atTop (𝓝 (frontierTraceEuclidL hd hΩ (W1p.posPart ENNReal.ofNat_ne_top u))) :=
    ((frontierTraceEuclidL hd hΩ).continuous.tendsto _).comp hpos_seq
  obtain ⟨ns, hns, hns_u⟩ := (tendstoInMeasure_of_tendsto_Lp htr_u).exists_seq_tendsto_ae
  obtain ⟨ms, hms, hms_pos⟩ :=
    (tendstoInMeasure_of_tendsto_Lp (htr_pos.comp hns.tendsto_atTop)).exists_seq_tendsto_ae
  have hpos_val (n : ℕ) :
      W1p.value (W1p.posPart ENNReal.ofNat_ne_top
        (W1p.restrictL (le_top : Ω ≤ ⊤) (W1p.ofTestFunctionₗ volume ⊤ 2 (φ n)))) =ᵐ[
          volume.restrict (Ω : Set _)] fun x ↦ max (φ n x) 0 := by
    let v_n : W1p volume Ω 2 :=
      W1p.restrictL (le_top : Ω ≤ ⊤) (W1p.ofTestFunctionₗ volume ⊤ 2 (φ n))
    have hvp : W1p.value (W1p.posPart ENNReal.ofNat_ne_top v_n) =ᵐ[
        volume.restrict (Ω : Set _)] fun x ↦ max (W1p.value v_n x) 0 := by
      rw [W1p.value_posPart ENNReal.ofNat_ne_top v_n]
      exact Lp.coeFn_posPart (W1p.value v_n)
    filter_upwards [hvp,
      W1p.value_restrictL_ofTestFunctionₗ_ae (mu := volume) (p := 2) le_top (φ n)] with x h1 h2
    rw [h1, h2]
  have htr_u_eq (n : ℕ) :
      frontierTraceEuclidL hd hΩ
        (W1p.restrictL (le_top : Ω ≤ ⊤) (W1p.ofTestFunctionₗ volume ⊤ 2 (φ n))) =ᵐ[σ]
        fun x ↦ φ n x :=
    frontierTraceEuclidL_ae_eq_of_continuousOn hd hΩ (φ n).continuous.continuousOn
      (W1p.value_restrictL_ofTestFunctionₗ_ae le_top (φ n))
  have htr_pos_eq (n : ℕ) :
      frontierTraceEuclidL hd hΩ (W1p.posPart ENNReal.ofNat_ne_top
        (W1p.restrictL (le_top : Ω ≤ ⊤) (W1p.ofTestFunctionₗ volume ⊤ 2 (φ n)))) =ᵐ[σ]
        fun x ↦ max (φ n x) 0 :=
    frontierTraceEuclidL_ae_eq_of_continuousOn hd hΩ
      ((φ n).continuous.max continuous_const).continuousOn (hpos_val n)
  filter_upwards [hns_u, hms_pos, ae_all_iff.mpr htr_u_eq, ae_all_iff.mpr htr_pos_eq]
    with x hx_u hx_pos hx1 hx2
  have hx_max : Tendsto (fun m ↦ max (φ (ns (ms m)) x) 0) atTop
      (𝓝 (max (frontierTraceEuclidL hd hΩ u x) 0)) := by
    have h1 : Tendsto (fun m ↦ φ (ns (ms m)) x) atTop (𝓝 (frontierTraceEuclidL hd hΩ u x)) := by
      refine (hx_u.comp hms.tendsto_atTop).congr fun m ↦ ?_
      exact hx1 (ns (ms m))
    exact (continuous_id.max continuous_const).continuousAt.tendsto.comp h1
  have hx_lim2 : Tendsto (fun m ↦ max (φ (ns (ms m)) x) 0) atTop
      (𝓝 (frontierTraceEuclidL hd hΩ (W1p.posPart ENNReal.ofNat_ne_top u) x)) :=
    hx_pos.congr fun m ↦ hx2 (ns (ms m))
  exact tendsto_nhds_unique hx_lim2 hx_max

/-- Trace commutes with shifted truncation `(u - k)⁺` (`0 ≤ k`): `γ((u - k)⁺) = max (γ u - k) 0`
a.e. for `σ_∂`. -/
theorem frontierTraceEuclidL_posPartAbove_ae {k : ℝ} (hk : 0 ≤ k) (u : W1p volume Ω 2) :
    frontierTraceEuclidL hd hΩ (W1p.posPartAbove ENNReal.ofNat_ne_top hk u) =ᵐ[
      euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))]
      fun x ↦ max (frontierTraceEuclidL hd hΩ u x - k) 0 := by
  have hfin : volume (Ω : Set (EuclideanSpace ℝ (Fin d))) < ⊤ :=
    (isBoundedLipschitzDomain_iff.mp hΩ).1.measure_lt_top
  let w : W1p volume Ω 2 := u - constW1p hfin k
  have hpos_eq : W1p.posPartAbove ENNReal.ofNat_ne_top hk u =
      W1p.posPart ENNReal.ofNat_ne_top w := by
    refine W1p.ext_value (Lp.ext ?_)
    have hv_w : W1p.value w =ᵐ[volume.restrict (Ω : Set _)] fun x ↦ W1p.value u x - k := by
      filter_upwards [W1p.value_sub_ae u (constW1p hfin k), value_constW1p_ae hfin k]
        with x h1 h2
      rw [h1, Pi.sub_apply, h2]
    filter_upwards [W1p.value_posPartAbove_ae ENNReal.ofNat_ne_top hk u,
      W1p.value_posPart ENNReal.ofNat_ne_top w ▸ Lp.coeFn_posPart (W1p.value w), hv_w]
      with x h1 h2 h3
    rw [h1, h2, h3]
  rw [hpos_eq]
  have htr_w : frontierTraceEuclidL hd hΩ w =ᵐ[
      euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))]
      fun x ↦ frontierTraceEuclidL hd hΩ u x - k := by
    have hsub : frontierTraceEuclidL hd hΩ w =
        frontierTraceEuclidL hd hΩ u - frontierTraceEuclidL hd hΩ (constW1p hfin k) :=
      map_sub (frontierTraceEuclidL hd hΩ) u (constW1p hfin k)
    filter_upwards [Lp.coeFn_sub (frontierTraceEuclidL hd hΩ u)
        (frontierTraceEuclidL hd hΩ (constW1p hfin k)),
      frontierTraceEuclidL_constW1p_ae hd hΩ hfin k] with x hx1 hx2
    rw [hsub, hx1, Pi.sub_apply, hx2]
  filter_upwards [frontierTraceEuclidL_posPart_ae hd hΩ w, htr_w] with x hx1 hx2
  rw [hx1, hx2]

/-- Trace commutes with `W1p.negPart`: `γ(u⁻) = max (-γ u) 0` a.e. for `σ_∂`. -/
theorem frontierTraceEuclidL_negPart_ae (u : W1p volume Ω 2) :
    frontierTraceEuclidL hd hΩ (W1p.negPart ENNReal.ofNat_ne_top u) =ᵐ[
      euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))]
      fun x ↦ max (-frontierTraceEuclidL hd hΩ u x) 0 := by
  rw [W1p.negPart_def]
  filter_upwards [frontierTraceEuclidL_posPart_ae hd hΩ (-u),
    Lp.coeFn_neg (frontierTraceEuclidL hd hΩ u)] with x h1 h2
  rw [h1, map_neg, h2, Pi.neg_apply]

private lemma clamp_scalar_identity {a b : ℝ} (ha : a ≤ 0) (hb : 0 ≤ b) (t : ℝ) :
    max t 0 - max (t - b) 0 - (max (-t) 0 - max (-t - -a) 0) = min (max t a) b := by
  rcases lt_or_ge t a with hta | hta
  · rw [max_eq_right (hta.le.trans ha), max_eq_right (by linarith), max_eq_left (by linarith),
      max_eq_left (by linarith), max_eq_right hta.le, min_eq_left (ha.trans hb)]; ring
  · rcases lt_or_ge t 0 with ht0 | ht0
    · rw [max_eq_right ht0.le, max_eq_right (by linarith), max_eq_left (by linarith),
        max_eq_right (by linarith), max_eq_left hta, min_eq_left (ht0.le.trans hb)]; ring
    · rcases le_or_gt t b with htb | htb
      · rw [max_eq_left ht0, max_eq_right (by linarith), max_eq_right (by linarith),
          max_eq_right (by linarith), max_eq_left hta, min_eq_left htb]; ring
      · rw [max_eq_left ht0, max_eq_left (by linarith), max_eq_right (by linarith),
          max_eq_right (by linarith), max_eq_left hta, min_eq_right htb.le]; ring

/-- Trace commutes with two-sided Stampacchia clamping `W1p.clamp`:
`γ(T_{a,b}(u)) = min (max (γ u) a) b` a.e. for `σ_∂`. -/
theorem frontierTraceEuclidL_clamp_ae {a b : ℝ} (ha : a ≤ 0) (hb : 0 ≤ b)
    (u : W1p volume Ω 2) :
    frontierTraceEuclidL hd hΩ (W1p.clamp ENNReal.ofNat_ne_top ha hb u) =ᵐ[
      euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))]
      fun x ↦ min (max (frontierTraceEuclidL hd hΩ u x) a) b := by
  let T := frontierTraceEuclidL hd hΩ
  let A : Lp ℝ 2 (euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    T (W1p.posPart ENNReal.ofNat_ne_top u)
  let B : Lp ℝ 2 (euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    T (W1p.posPartAbove ENNReal.ofNat_ne_top hb u)
  let C : Lp ℝ 2 (euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    T (W1p.negPart ENNReal.ofNat_ne_top u)
  let D : Lp ℝ 2 (euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    T (W1p.posPartAbove ENNReal.ofNat_ne_top (neg_nonneg.mpr ha) (-u))
  have hcl : T (W1p.clamp ENNReal.ofNat_ne_top ha hb u) = (A - B) - (C - D) := by
    rw [W1p.clamp_def, map_sub, map_sub, map_sub]
  have hneg_ae : T (-u) =ᵐ[euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))]
      fun x ↦ -(T u x) := by
    rw [map_neg]
    exact Lp.coeFn_neg (T u)
  have hD_ae : D =ᵐ[euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))]
      fun x ↦ max (-(T u x) - -a) 0 := by
    filter_upwards [frontierTraceEuclidL_posPartAbove_ae hd hΩ (neg_nonneg.mpr ha) (-u), hneg_ae]
      with x h1 h2
    dsimp only [D, T] at h1 h2 ⊢
    rw [h1, h2]
  have hABCD := Lp.coeFn_sub (A - B) (C - D)
  have hAB := Lp.coeFn_sub A B
  have hCD := Lp.coeFn_sub C D
  have hA := frontierTraceEuclidL_posPart_ae hd hΩ u
  have hB := frontierTraceEuclidL_posPartAbove_ae hd hΩ hb u
  have hC := frontierTraceEuclidL_negPart_ae hd hΩ u
  change T (W1p.clamp ENNReal.ofNat_ne_top ha hb u) =ᵐ[_] fun x ↦ min (max (T u x) a) b
  rw [hcl]
  filter_upwards [hABCD, hAB, hCD, hA, hB, hC, hD_ae] with x e1 e2 e3 eA eB eC eD
  rw [e1, Pi.sub_apply, e2, Pi.sub_apply, e3, Pi.sub_apply]
  dsimp only [A, B, C, D, T] at eA eB eC eD ⊢
  rw [eA, eB, eC, eD]
  exact clamp_scalar_identity ha hb _

private theorem mem_scalarMixedDirichletSubmodule_of_ae_zero {Γ : Set (EuclideanSpace ℝ (Fin d))}
    {w : W1p volume Ω 2}
    (hw : frontierTraceEuclidL hd hΩ w =ᵐ[(euclideanSurfaceMeasure (Ω : Set _)).restrict Γ] 0) :
    w ∈ scalarMixedDirichletSubmodule hd hΩ Γ := by
  rw [mem_scalarMixedDirichletSubmodule_iff]
  refine Lp.eq_zero_iff_ae_eq_zero.mpr ?_
  filter_upwards [partialBoundaryTraceL_ae_eq hd hΩ Γ w, hw] with x hx1 hx2
  rw [hx1, hx2]

private theorem frontierTraceEuclidL_ae_eq_zero_of_mem_scalarMixedDirichletSubmodule
    {Γ : Set (EuclideanSpace ℝ (Fin d))} {w : W1p volume Ω 2}
    (hw : w ∈ scalarMixedDirichletSubmodule hd hΩ Γ) :
    frontierTraceEuclidL hd hΩ w =ᵐ[(euclideanSurfaceMeasure (Ω : Set _)).restrict Γ] 0 := by
  rw [mem_scalarMixedDirichletSubmodule_iff] at hw
  have hpart : (partialBoundaryTraceL hd hΩ Γ w : _ → ℝ) =ᵐ[
      (euclideanSurfaceMeasure (Ω : Set _)).restrict Γ] 0 := by
    rw [hw]
    exact Lp.coeFn_zero ℝ 2 _
  exact (partialBoundaryTraceL_ae_eq hd hΩ Γ w).symm.trans hpart

/-- Stability of the mixed-Dirichlet subspace `H¹(Ω, Γ)` under `W1p.posPart`. -/
theorem posPart_mem_scalarMixedDirichletSubmodule {Γ : Set (EuclideanSpace ℝ (Fin d))}
    {u : W1p volume Ω 2} (hu : u ∈ scalarMixedDirichletSubmodule hd hΩ Γ) :
    W1p.posPart ENNReal.ofNat_ne_top u ∈ scalarMixedDirichletSubmodule hd hΩ Γ := by
  refine mem_scalarMixedDirichletSubmodule_of_ae_zero hd hΩ ?_
  filter_upwards [ae_restrict_of_ae (frontierTraceEuclidL_posPart_ae hd hΩ u),
    frontierTraceEuclidL_ae_eq_zero_of_mem_scalarMixedDirichletSubmodule hd hΩ hu]
    with x h1 h2
  rw [h1, h2, Pi.zero_apply, max_self]

/-- Stability of the mixed-Dirichlet subspace `H¹(Ω, Γ)` under `(u - k)⁺` for `0 ≤ k`. -/
theorem posPartAbove_mem_scalarMixedDirichletSubmodule {Γ : Set (EuclideanSpace ℝ (Fin d))}
    {k : ℝ} (hk : 0 ≤ k) {u : W1p volume Ω 2} (hu : u ∈ scalarMixedDirichletSubmodule hd hΩ Γ) :
    W1p.posPartAbove ENNReal.ofNat_ne_top hk u ∈ scalarMixedDirichletSubmodule hd hΩ Γ := by
  refine mem_scalarMixedDirichletSubmodule_of_ae_zero hd hΩ ?_
  filter_upwards [ae_restrict_of_ae (frontierTraceEuclidL_posPartAbove_ae hd hΩ hk u),
    frontierTraceEuclidL_ae_eq_zero_of_mem_scalarMixedDirichletSubmodule hd hΩ hu]
    with x h1 h2
  rw [h1, h2, Pi.zero_apply, zero_sub, max_eq_right (neg_nonpos.mpr hk)]

/-- Stability of the mixed-Dirichlet subspace `H¹(Ω, Γ)` under `W1p.negPart`. -/
theorem negPart_mem_scalarMixedDirichletSubmodule {Γ : Set (EuclideanSpace ℝ (Fin d))}
    {u : W1p volume Ω 2} (hu : u ∈ scalarMixedDirichletSubmodule hd hΩ Γ) :
    W1p.negPart ENNReal.ofNat_ne_top u ∈ scalarMixedDirichletSubmodule hd hΩ Γ := by
  refine mem_scalarMixedDirichletSubmodule_of_ae_zero hd hΩ ?_
  filter_upwards [ae_restrict_of_ae (frontierTraceEuclidL_negPart_ae hd hΩ u),
    frontierTraceEuclidL_ae_eq_zero_of_mem_scalarMixedDirichletSubmodule hd hΩ hu]
    with x h1 h2
  rw [h1, h2, Pi.zero_apply, neg_zero, max_self]

/-- Stability of the mixed-Dirichlet subspace `H¹(Ω, Γ)` under two-sided Stampacchia clamping
`W1p.clamp` (`a ≤ 0 ≤ b`). -/
theorem clamp_mem_scalarMixedDirichletSubmodule {Γ : Set (EuclideanSpace ℝ (Fin d))}
    {a b : ℝ} (ha : a ≤ 0) (hb : 0 ≤ b) {u : W1p volume Ω 2}
    (hu : u ∈ scalarMixedDirichletSubmodule hd hΩ Γ) :
    W1p.clamp ENNReal.ofNat_ne_top ha hb u ∈ scalarMixedDirichletSubmodule hd hΩ Γ := by
  refine mem_scalarMixedDirichletSubmodule_of_ae_zero hd hΩ ?_
  filter_upwards [ae_restrict_of_ae (frontierTraceEuclidL_clamp_ae hd hΩ ha hb u),
    frontierTraceEuclidL_ae_eq_zero_of_mem_scalarMixedDirichletSubmodule hd hΩ hu]
    with x h1 h2
  rw [h1, h2, Pi.zero_apply, max_eq_left ha, min_eq_left hb]

end TraceLattice

/-! ### 3. Bounded $H^1 \cap L^\infty$ Algebra and Boundary Trace Multiplication -/

section BoundedW12Mul

variable {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}

private lemma memLp_mul_of_bdd {u : W1p volume Ω 2} (v : W1p volume Ω 2) {M₁ : ℝ} (hM₁ : 0 ≤ M₁)
    (hu : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), |W1p.value u x| ≤ M₁) :
    MemLp (fun x ↦ W1p.value u x * W1p.value v x) 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) := by
  refine MemLp.of_le ((Lp.memLp (W1p.value v)).const_mul M₁)
    ((Lp.aestronglyMeasurable _).mul (Lp.aestronglyMeasurable _)) ?_
  filter_upwards [hu] with x hxu
  rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, abs_mul, abs_of_nonneg hM₁]
  exact mul_le_mul_of_nonneg_right hxu (abs_nonneg _)

private lemma memLp_mul_gradient_of_bdd {u v : W1p volume Ω 2} {M₁ M₂ : ℝ}
    (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂)
    (hu : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), |W1p.value u x| ≤ M₁)
    (hv : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), |W1p.value v x| ≤ M₂) :
    MemLp (fun x ↦ W1p.value u x • W1p.gradient v x + W1p.value v x • W1p.gradient u x) 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) := by
  refine MemLp.add ?_ ?_
  · refine MemLp.of_le ((Lp.memLp (W1p.gradient v)).const_smul M₁)
      ((Lp.aestronglyMeasurable (W1p.value u)).smul (Lp.aestronglyMeasurable (W1p.gradient v))) ?_
    filter_upwards [hu] with x hxu
    rw [norm_smul, Real.norm_eq_abs, Pi.smul_apply, norm_smul, Real.norm_eq_abs, abs_of_nonneg hM₁]
    exact mul_le_mul_of_nonneg_right hxu (norm_nonneg _)
  · refine MemLp.of_le ((Lp.memLp (W1p.gradient u)).const_smul M₂)
      ((Lp.aestronglyMeasurable (W1p.value v)).smul (Lp.aestronglyMeasurable (W1p.gradient u))) ?_
    filter_upwards [hv] with x hxv
    rw [norm_smul, Real.norm_eq_abs, Pi.smul_apply, norm_smul, Real.norm_eq_abs, abs_of_nonneg hM₂]
    exact mul_le_mul_of_nonneg_right hxv (norm_nonneg _)

/-- Product `u * v ∈ W^{1,2}(Ω)` of two bounded Sobolev functions `u, v ∈ W^{1,2}(Ω) ∩ L^∞(Ω)`
on a bounded Lipschitz domain `Ω ⊆ ℝ^d` (`0 < d`), with value `u * v` and weak gradient
`u • ∇v + v • ∇u`. -/
def w1pMul (hd : 0 < d) (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (u v : W1p volume Ω 2) {M₁ M₂ : ℝ} (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂)
    (hu : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), |W1p.value u x| ≤ M₁)
    (hv : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), |W1p.value v x| ≤ M₂) :
    W1p volume Ω 2 :=
  W1p.mk (memLp_mul_of_bdd v hM₁ hu).toLp
    (memLp_mul_gradient_of_bdd hM₁ hM₂ hu hv).toLp <| by
    have hval := (memLp_mul_of_bdd v hM₁ hu).coeFn_toLp
    have hgrad := (memLp_mul_gradient_of_bdd hM₁ hM₂ hu hv).coeFn_toLp
    obtain ⟨φ, hφ_bd, hφ_lim⟩ :=
      exists_seq_contDiff_bounded_tendsto_W1p_of_isBoundedLipschitzDomain hd hΩ
        ENNReal.ofNat_ne_top hM₁ u hu
    let seq : ℕ → W1p volume Ω 2 := fun n ↦
      W1p.restrictL (le_top : Ω ≤ ⊤) (W1p.ofTestFunctionₗ volume ⊤ 2 (φ n))
    let F : ℕ → EuclideanSpace ℝ (Fin d) → ℝ := fun n x ↦
      φ n x * W1p.value v x
    let G : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := fun n x ↦
      innerSL ℝ (φ n x • W1p.gradient v x + W1p.value v x • ∇ (φ n : _ → ℝ) x)
    have hweak (n : ℕ) : HasWeakFDerivOn volume Ω (F n) (G n) :=
      (W1p.hasWeakFDerivOn v).contDiff_smul_gradient (φ n).contDiff
    have hVμ : volume (Ω : Set (EuclideanSpace ℝ (Fin d))) < ⊤ :=
      (isBoundedLipschitzDomain_iff.mp hΩ).1.measure_lt_top
    let μ := volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))
    have hμ_univ : μ univ < ⊤ := by
      simpa only [μ, Measure.restrict_apply_univ] using hVμ
    have hval_ae : Tendsto (fun n ↦ W1p.value (seq n)) atTop (𝓝 (W1p.value u)) :=
      (W1p.value.continuous.tendsto u).comp hφ_lim
    have hgrad_ae : Tendsto (fun n ↦ W1p.gradient (seq n)) atTop (𝓝 (W1p.gradient u)) :=
      (W1p.gradient.continuous.tendsto u).comp hφ_lim
    have hseq_val (n : ℕ) : (W1p.value (seq n) : _ → ℝ) =ᵐ[μ] (φ n : _ → ℝ) :=
      W1p.value_restrictL_ofTestFunctionₗ_ae (mu := volume) (p := 2) le_top (φ n)
    have hseq_grad (n : ℕ) : ⇑(W1p.gradient (seq n)) =ᵐ[μ] ∇ (φ n : _ → ℝ) := by
      refine (W1p.gradient_restrictL_ae (le_top : Ω ≤ ⊤) _).trans ?_
      rw [W1p.gradient_ofTestFunctionₗ]
      exact ae_restrict_of_ae_restrict_of_subset (Set.subset_univ _)
        (gradientTestFunctionLp_apply_ae (mu := volume) 2 (φ n))
    have hc : ENNReal.HolderTriple 2 2 1 := by
      refine ENNReal.HolderTriple.of_toReal ?_
      constructor <;> norm_num
    have hF_lim : Tendsto (fun n ↦ ∫⁻ x in (Ω : Set _),
        ‖F n x - (memLp_mul_of_bdd v hM₁ hu).toLp _ x‖ₑ ∂volume) atTop (𝓝 0) := by
      have h0 := TauCeti.tendsto_setLIntegral_enorm_bilin_sub (p := 2) (q := 2) (r := 1)
        (ContinuousLinearMap.mul ℝ ℝ) hμ_univ
        hval_ae (tendsto_const_nhds (x := W1p.value v))
        hseq_val EventuallyEq.rfl (fun _ ↦ EventuallyEq.rfl) EventuallyEq.rfl
      refine h0.congr fun n ↦ ?_
      rw [Measure.restrict_univ]
      refine lintegral_congr_ae ?_
      filter_upwards [hval] with x hx
      dsimp only [F]
      rw [hx]
      rfl
    have hG_lim : Tendsto (fun n ↦ ∫⁻ x in (Ω : Set _),
        ‖G n x - innerSL ℝ ((memLp_mul_gradient_of_bdd hM₁ hM₂ hu hv).toLp _ x)‖ₑ ∂volume)
        atTop (𝓝 0) := by
      have hdom_u : Tendsto (fun n ↦ ∫⁻ x in (Ω : Set _),
          ‖(φ n x - W1p.value u x) • W1p.gradient v x‖ₑ ∂volume) atTop (𝓝 0) := by
        have h0 := TauCeti.tendsto_setLIntegral_enorm_bilin_sub (p := 2) (q := 2) (r := 1)
          (ContinuousLinearMap.lsmul ℝ ℝ) hμ_univ
          hval_ae (tendsto_const_nhds (x := W1p.gradient v))
          hseq_val EventuallyEq.rfl (fun _ ↦ EventuallyEq.rfl) EventuallyEq.rfl
        refine h0.congr fun n ↦ ?_
        rw [Measure.restrict_univ]
        refine lintegral_congr_ae (Eventually.of_forall fun x ↦ ?_)
        simp only [ContinuousLinearMap.lsmul_apply, ← sub_smul]
      have hdom_g : Tendsto (fun n ↦ ∫⁻ x in (Ω : Set _),
          ‖W1p.value v x • (∇ (φ n : _ → ℝ) x - W1p.gradient u x)‖ₑ ∂volume) atTop (𝓝 0) := by
        have h0 := TauCeti.tendsto_setLIntegral_enorm_bilin_sub (p := 2) (q := 2) (r := 1)
          (ContinuousLinearMap.lsmul ℝ ℝ) hμ_univ
          (tendsto_const_nhds (x := W1p.value v)) hgrad_ae
          (fun _ ↦ EventuallyEq.rfl) EventuallyEq.rfl hseq_grad EventuallyEq.rfl
        refine h0.congr fun n ↦ ?_
        rw [Measure.restrict_univ]
        refine lintegral_congr_ae (Eventually.of_forall fun x ↦ ?_)
        simp only [ContinuousLinearMap.lsmul_apply, ← smul_sub]
      have hsum_lim : Tendsto (fun n ↦
          (∫⁻ x in (Ω : Set _), ‖(φ n x - W1p.value u x) • W1p.gradient v x‖ₑ ∂volume) +
          (∫⁻ x in (Ω : Set _),
            ‖W1p.value v x • (∇ (φ n : _ → ℝ) x - W1p.gradient u x)‖ₑ ∂volume)) atTop (𝓝 0) := by
        simpa only [add_zero] using hdom_u.add hdom_g
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum_lim
        (fun _ ↦ zero_le) fun n ↦ ?_
      have hmeas₁ : AEMeasurable (fun x ↦ ‖(φ n x - W1p.value u x) • W1p.gradient v x‖ₑ) μ :=
        (((φ n).contDiff.continuous.aestronglyMeasurable.sub
          (Lp.aestronglyMeasurable (W1p.value u))).smul
            (Lp.aestronglyMeasurable (W1p.gradient v))).eNorm
      rw [← lintegral_add_left' hmeas₁]
      refine lintegral_mono_ae ?_
      filter_upwards [hgrad] with x hx
      rw [hx]
      dsimp only [G]
      rw [← map_sub, ← ofReal_norm, innerSL_apply_norm, ofReal_norm]
      have hsplit : φ n x • W1p.gradient v x + W1p.value v x • ∇ (φ n : _ → ℝ) x -
          (W1p.value u x • W1p.gradient v x + W1p.value v x • W1p.gradient u x) =
          (φ n x - W1p.value u x) • W1p.gradient v x +
            W1p.value v x • (∇ (φ n : _ → ℝ) x - W1p.gradient u x) := by
        rw [sub_smul, smul_sub]
        abel
      rw [hsplit]
      exact eNorm_add_le _ _
    refine hasWeakFDerivOn_of_tendsto_lintegral_enorm_sub
      (Lp.locallyIntegrableOn _ Fact.out) (fun w ↦ ?_) hweak hF_lim hG_lim
    exact ((innerSL ℝ (E := EuclideanSpace ℝ (Fin d))).flip w).locallyIntegrableOn_comp
      (Lp.locallyIntegrableOn ((memLp_mul_gradient_of_bdd hM₁ hM₂ hu hv).toLp _) Fact.out)

/-- Almost-everywhere value formula for `w1pMul`: `(u * v)(x) = u(x) * v(x)` a.e. on `Ω`. -/
@[simp]
theorem value_w1pMul_ae (hd : 0 < d)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (u v : W1p volume Ω 2) {M₁ M₂ : ℝ} (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂)
    (hu : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), |W1p.value u x| ≤ M₁)
    (hv : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), |W1p.value v x| ≤ M₂) :
    W1p.value (w1pMul hd hΩ u v hM₁ hM₂ hu hv) =ᵐ[
      volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))]
      fun x ↦ W1p.value u x * W1p.value v x := by
  rw [w1pMul, W1p.value_mk]
  exact (memLp_mul_of_bdd v hM₁ hu).coeFn_toLp

/-- Almost-everywhere weak-gradient formula for `w1pMul`:
`∇(u * v) = u • ∇v + v • ∇u` a.e. on `Ω`. -/
@[simp]
theorem gradient_w1pMul_ae (hd : 0 < d)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (u v : W1p volume Ω 2) {M₁ M₂ : ℝ} (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂)
    (hu : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), |W1p.value u x| ≤ M₁)
    (hv : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), |W1p.value v x| ≤ M₂) :
    W1p.gradient (w1pMul hd hΩ u v hM₁ hM₂ hu hv) =ᵐ[
      volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))]
      fun x ↦ W1p.value u x • W1p.gradient v x + W1p.value v x • W1p.gradient u x := by
  rw [w1pMul, W1p.gradient_mk]
  exact (memLp_mul_gradient_of_bdd hM₁ hM₂ hu hv).coeFn_toLp

private lemma w1pMul_tendsto_left {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hd : 0 < d) (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {u : ℕ → W1p volume Ω 2} {u₀ v : W1p volume Ω 2} {M₁ M₂ : ℝ}
    (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂)
    (hu : ∀ n, ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), |W1p.value (u n) x| ≤ M₁)
    (hu₀ : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), |W1p.value u₀ x| ≤ M₁)
    (hv : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), |W1p.value v x| ≤ M₂)
    (hlim : Tendsto u atTop (𝓝 u₀)) :
    Tendsto (fun n ↦ w1pMul hd hΩ (u n) v hM₁ hM₂ (hu n) hv) atTop
      (𝓝 (w1pMul hd hΩ u₀ v hM₁ hM₂ hu₀ hv)) := by
  let μ := volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))
  rw [W1p.tendsto_iff_value_gradient]
  have hval_ae : Tendsto (fun n ↦ W1p.value (u n)) atTop (𝓝 (W1p.value u₀)) :=
    (W1p.value.continuous.tendsto u₀).comp hlim
  have hgrad_ae : Tendsto (fun n ↦ W1p.gradient (u n)) atTop (𝓝 (W1p.gradient u₀)) :=
    (W1p.gradient.continuous.tendsto u₀).comp hlim
  refine ⟨?_, ?_⟩
  · have hbound : Tendsto (fun n ↦ ENNReal.ofReal (M₂ * ‖W1p.value (u n) - W1p.value u₀‖))
        atTop (𝓝 0) := by
      have hmul0 : Tendsto (fun n ↦ M₂ * ‖W1p.value (u n) - W1p.value u₀‖) atTop (𝓝 0) := by
        simpa only [mul_zero] using (tendsto_iff_norm_sub_tendsto_zero.mp hval_ae).const_mul M₂
      simpa only [Function.comp_def, ENNReal.ofReal_zero] using
        (ENNReal.continuous_ofReal.tendsto 0).comp hmul0
    rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm']
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hbound
      (fun _ ↦ zero_le) fun n ↦ ?_
    have hae : ((W1p.value (w1pMul hd hΩ (u n) v hM₁ hM₂ (hu n) hv) : _ → ℝ) -
        (W1p.value (w1pMul hd hΩ u₀ v hM₁ hM₂ hu₀ hv) : _ → ℝ)) =ᵐ[μ]
        fun x ↦ (W1p.value (u n) x - W1p.value u₀ x) * W1p.value v x := by
      filter_upwards [value_w1pMul_ae hd hΩ (u n) v hM₁ hM₂ (hu n) hv,
        value_w1pMul_ae hd hΩ u₀ v hM₁ hM₂ hu₀ hv] with x h1 h2
      rw [Pi.sub_apply, h1, h2]
      ring
    calc eLpNorm ((W1p.value (w1pMul hd hΩ (u n) v hM₁ hM₂ (hu n) hv) : _ → ℝ) -
            (W1p.value (w1pMul hd hΩ u₀ v hM₁ hM₂ hu₀ hv) : _ → ℝ)) 2 μ
        = eLpNorm (fun x ↦ (W1p.value (u n) x - W1p.value u₀ x) * W1p.value v x) 2 μ :=
          eLpNorm_congr_ae hae
      _ ≤ eLpNorm (M₂ • fun x ↦ W1p.value (u n) x - W1p.value u₀ x) 2 μ := by
          refine eLpNorm_mono_ae
            (((Lp.aestronglyMeasurable _).sub (Lp.aestronglyMeasurable _)).mul
              (Lp.aestronglyMeasurable _)) ?_
          filter_upwards [hv] with x hxv
          rw [Real.norm_eq_abs, Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_mul,
            abs_of_nonneg hM₂, mul_comm M₂]
          exact mul_le_mul_of_nonneg_left hxv (abs_nonneg _)
      _ = ‖M₂‖ₑ * eLpNorm (fun x ↦ W1p.value (u n) x - W1p.value u₀ x) 2 μ :=
          eLpNorm_const_smul M₂ _ 2 μ
      _ = ENNReal.ofReal (M₂ * ‖W1p.value (u n) - W1p.value u₀‖) := by
          have heq : eLpNorm (fun x ↦ W1p.value (u n) x - W1p.value u₀ x) 2 μ =
              ‖W1p.value (u n) - W1p.value u₀‖ₑ := by
            rw [Lp.eNorm_def]
            exact eLpNorm_congr_ae (Lp.coeFn_sub _ _).symm
          rw [heq, Real.eNorm_eq_ofReal_abs, abs_of_nonneg hM₂, ← ofReal_norm,
            ENNReal.ofReal_mul hM₂]
  · refine tendsto_of_subseq_tendsto fun ns hns ↦ ?_
    have hval_sub := hval_ae.comp hns
    have hgrad_sub := hgrad_ae.comp hns
    obtain ⟨ms, hms, hval_ms⟩ := (tendstoInMeasure_of_tendsto_Lp hval_sub).exists_seq_tendsto_ae
    refine ⟨ms, ?_⟩
    have hterm1 : Tendsto (fun k ↦ eLpNorm (fun x ↦
        (W1p.value (u (ns (ms k))) x - W1p.value u₀ x) • W1p.gradient v x) 2 μ) atTop (𝓝 0) := by
      have hres := tendsto_eLpNorm_sub_of_ae_tendsto (m := μ) (q := (2 : ℝ≥0∞))
        (f := fun k x ↦ (W1p.value (u (ns (ms k))) x - W1p.value u₀ x) • W1p.gradient v x)
        (g := (0 : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)))
        ENNReal.ofNat_ne_top
        (Eventually.of_forall fun k ↦
          ((Lp.aestronglyMeasurable (W1p.value (u (ns (ms k))))).sub
            (Lp.aestronglyMeasurable (W1p.value u₀))).smul
            (Lp.aestronglyMeasurable (W1p.gradient v)))
        ((Lp.memLp (W1p.gradient v)).const_smul (M₁ + M₁)) (C := 1)
        (Eventually.of_forall fun k ↦ by
          filter_upwards [hu (ns (ms k)), hu₀] with x h1 h2
          rw [Pi.zero_apply, sub_zero, ENNReal.coe_one, one_mul,
            ← ofReal_norm, ← ofReal_norm, Pi.smul_apply, norm_smul, norm_smul,
            Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (add_nonneg hM₁ hM₁)]
          refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
          exact (abs_sub _ _).trans (add_le_add h1 h2))
        (by
          filter_upwards [hval_ms] with x hx
          rw [Pi.zero_apply]
          have hsub0 : Tendsto (fun k ↦ W1p.value (u (ns (ms k))) x - W1p.value u₀ x)
              atTop (𝓝 0) :=
            sub_self (W1p.value u₀ x) ▸ hx.sub tendsto_const_nhds
          simpa only [zero_smul] using hsub0.smul_const (W1p.gradient v x))
      simpa only [sub_zero] using hres
    have hterm2 : Tendsto (fun k ↦ eLpNorm (fun x ↦
        W1p.value v x • (W1p.gradient (u (ns (ms k))) x - W1p.gradient u₀ x)) 2 μ) atTop
        (𝓝 0) := by
      have hsub_en : Tendsto (fun k ↦
          ENNReal.ofReal (M₂ * ‖W1p.gradient (u (ns (ms k))) - W1p.gradient u₀‖))
          atTop (𝓝 0) := by
        have hmul0 : Tendsto (fun k ↦ M₂ * ‖W1p.gradient (u (ns (ms k))) - W1p.gradient u₀‖)
            atTop (𝓝 0) := by
          simpa only [Function.comp_def, mul_zero] using
            (tendsto_iff_norm_sub_tendsto_zero.mp (hgrad_sub.comp hms.tendsto_atTop)).const_mul M₂
        simpa only [Function.comp_def, ENNReal.ofReal_zero] using
          (ENNReal.continuous_ofReal.tendsto 0).comp hmul0
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        hsub_en (fun _ ↦ zero_le) fun k ↦ ?_
      calc eLpNorm (fun x ↦ W1p.value v x •
              (W1p.gradient (u (ns (ms k))) x - W1p.gradient u₀ x)) 2 μ
          ≤ eLpNorm (M₂ • fun x ↦ W1p.gradient (u (ns (ms k))) x - W1p.gradient u₀ x) 2 μ := by
            refine eLpNorm_mono_ae
              ((Lp.aestronglyMeasurable (W1p.value v)).smul
                ((Lp.aestronglyMeasurable (W1p.gradient (u (ns (ms k))))).sub
                  (Lp.aestronglyMeasurable (W1p.gradient u₀)))) ?_
            filter_upwards [hv] with x hxv
            rw [norm_smul, Real.norm_eq_abs, Pi.smul_apply, norm_smul, Real.norm_eq_abs,
              abs_of_nonneg hM₂]
            exact mul_le_mul_of_nonneg_right hxv (norm_nonneg _)
        _ = ‖M₂‖ₑ * eLpNorm (fun x ↦ W1p.gradient (u (ns (ms k))) x - W1p.gradient u₀ x) 2 μ :=
            eLpNorm_const_smul M₂ _ 2 μ
        _ = ENNReal.ofReal (M₂ * ‖W1p.gradient (u (ns (ms k))) - W1p.gradient u₀‖) := by
            have heq : eLpNorm (fun x ↦ W1p.gradient (u (ns (ms k))) x - W1p.gradient u₀ x) 2 μ =
                ‖W1p.gradient (u (ns (ms k))) - W1p.gradient u₀‖ₑ := by
              rw [Lp.eNorm_def]
              exact eLpNorm_congr_ae (Lp.coeFn_sub _ _).symm
            rw [heq, Real.eNorm_eq_ofReal_abs, abs_of_nonneg hM₂, ← ofReal_norm,
              ENNReal.ofReal_mul hM₂]
    rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm']
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa only [add_zero] using hterm1.add hterm2) (fun _ ↦ zero_le) fun k ↦ ?_
    have hae : ((W1p.gradient (w1pMul hd hΩ (u (ns (ms k))) v hM₁ hM₂ (hu (ns (ms k))) hv) :
          _ → EuclideanSpace ℝ (Fin d)) -
        (W1p.gradient (w1pMul hd hΩ u₀ v hM₁ hM₂ hu₀ hv) :
          _ → EuclideanSpace ℝ (Fin d))) =ᵐ[μ]
        (fun x ↦ (W1p.value (u (ns (ms k))) x - W1p.value u₀ x) • W1p.gradient v x) +
        (fun x ↦ W1p.value v x • (W1p.gradient (u (ns (ms k))) x - W1p.gradient u₀ x)) := by
      filter_upwards [gradient_w1pMul_ae hd hΩ (u (ns (ms k))) v hM₁ hM₂ (hu (ns (ms k))) hv,
        gradient_w1pMul_ae hd hΩ u₀ v hM₁ hM₂ hu₀ hv] with x h1 h2
      rw [Pi.sub_apply, h1, h2, Pi.add_apply, sub_smul, smul_sub]
      abel
    rw [eLpNorm_congr_ae hae]
    exact eLpNorm_add_le one_le_two

/-- Euclidean boundary trace of a product in `W^{1,2}(Ω) ∩ L^∞(Ω)` is the product of the
traces: `γ(u * v) = γ(u) * γ(v)` a.e. for `σ_∂`. -/
theorem frontierTraceEuclidL_w1pMul_ae (hd : 0 < d)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (u v : W1p volume Ω 2) {M₁ M₂ : ℝ} (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂)
    (hu : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), |W1p.value u x| ≤ M₁)
    (hv : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), |W1p.value v x| ≤ M₂) :
    frontierTraceEuclidL hd hΩ (w1pMul hd hΩ u v hM₁ hM₂ hu hv) =ᵐ[
      euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))]
      fun x ↦ frontierTraceEuclidL hd hΩ u x * frontierTraceEuclidL hd hΩ v x := by
  obtain ⟨φ, hφ_bd, hφ_lim⟩ :=
    exists_seq_contDiff_bounded_tendsto_W1p_of_isBoundedLipschitzDomain hd hΩ
      ENNReal.ofNat_ne_top hM₁ u hu
  let seq : ℕ → W1p volume Ω 2 := fun n ↦
    W1p.restrictL (le_top : Ω ≤ ⊤) (W1p.ofTestFunctionₗ volume ⊤ 2 (φ n))
  have hseq_bd (n : ℕ) :
      ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), |W1p.value (seq n) x| ≤ M₁ := by
    filter_upwards [W1p.value_restrictL_ofTestFunctionₗ_ae (mu := volume) (p := 2) le_top (φ n)]
      with x hx
    rw [hx]
    exact hφ_bd n x
  let seq_mul (n : ℕ) : W1p volume Ω 2 := w1pMul hd hΩ (seq n) v hM₁ hM₂ (hseq_bd n) hv
  have hmul_eq (n : ℕ) : ∃ (Mgrad : ℝ) (hM0 : 0 ≤ Mgrad)
      (hφM : ∀ x ∈ (Ω : Set _), |φ n x| ≤ Mgrad)
      (hgM : ∀ x ∈ (Ω : Set _), ‖∇ (φ n : _ → ℝ) x‖ ≤ Mgrad),
      seq_mul n = W1p.contDiffSMul (φ n : _ → ℝ) (φ n).contDiff hM0 hφM hgM v := by
    obtain ⟨Mgrad, hM0, hφM, hgM⟩ :=
      ((φ n).contDiff.of_le (by simp)).exists_abs_le_and_norm_gradient_le (φ n).hasCompactSupport
    refine ⟨Mgrad, hM0, fun x _ ↦ hφM x, fun x _ ↦ hgM x, ?_⟩
    refine W1p.ext_value (Lp.ext ?_)
    filter_upwards [value_w1pMul_ae hd hΩ (seq n) v hM₁ hM₂ (hseq_bd n) hv,
      W1p.value_contDiffSMul_ae (φ n).contDiff hM0 (fun x _ ↦ hφM x) (fun x _ ↦ hgM x) v,
      W1p.value_restrictL_ofTestFunctionₗ_ae (mu := volume) (p := 2) le_top (φ n)]
      with x h1 h2 h3
    rw [h1, h2, h3, smul_eq_mul]
  have hmul_tendsto : Tendsto seq_mul atTop (𝓝 (w1pMul hd hΩ u v hM₁ hM₂ hu hv)) :=
    w1pMul_tendsto_left hd hΩ hM₁ hM₂ hseq_bd hu hv hφ_lim
  have htr_lim : Tendsto (fun n ↦ frontierTraceEuclidL hd hΩ (seq_mul n)) atTop
      (𝓝 (frontierTraceEuclidL hd hΩ (w1pMul hd hΩ u v hM₁ hM₂ hu hv))) :=
    ((frontierTraceEuclidL hd hΩ).continuous.tendsto _).comp hmul_tendsto
  have htr_u : Tendsto (fun n ↦ frontierTraceEuclidL hd hΩ (seq n)) atTop
      (𝓝 (frontierTraceEuclidL hd hΩ u)) :=
    ((frontierTraceEuclidL hd hΩ).continuous.tendsto u).comp hφ_lim
  obtain ⟨ns, hns, hns_lim⟩ := (tendstoInMeasure_of_tendsto_Lp htr_lim).exists_seq_tendsto_ae
  obtain ⟨ms, hms, hms_u⟩ :=
    (tendstoInMeasure_of_tendsto_Lp (htr_u.comp hns.tendsto_atTop)).exists_seq_tendsto_ae
  let σ := euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))
  have htr_seq_eq (n : ℕ) : frontierTraceEuclidL hd hΩ (seq n) =ᵐ[σ] (φ n : _ → ℝ) :=
    frontierTraceEuclidL_ae_eq_of_continuousOn hd hΩ (φ n).continuous.continuousOn
      (W1p.value_restrictL_ofTestFunctionₗ_ae (mu := volume) (p := 2) le_top (φ n))
  have htr_mul_eq (n : ℕ) : frontierTraceEuclidL hd hΩ (seq_mul n) =ᵐ[σ]
      fun x ↦ φ n x * frontierTraceEuclidL hd hΩ v x := by
    obtain ⟨Mgrad, hM0, hφM, hgM, hseq_eq⟩ := hmul_eq n
    rw [hseq_eq]
    exact frontierTraceEuclidL_contDiffSMul_ae hd hΩ (φ n).contDiff hM0 hφM hgM v
  filter_upwards [hns_lim, hms_u, ae_all_iff.mpr htr_seq_eq, ae_all_iff.mpr htr_mul_eq]
    with x hx_lim hx_u hx_seq hx_mul
  have hx1 : Tendsto (fun k ↦ φ (ns (ms k)) x * frontierTraceEuclidL hd hΩ v x) atTop
      (𝓝 (frontierTraceEuclidL hd hΩ (w1pMul hd hΩ u v hM₁ hM₂ hu hv) x)) :=
    (hx_lim.comp hms.tendsto_atTop).congr fun k ↦ hx_mul (ns (ms k))
  have hx2 : Tendsto (fun k ↦ φ (ns (ms k)) x * frontierTraceEuclidL hd hΩ v x) atTop
      (𝓝 (frontierTraceEuclidL hd hΩ u x * frontierTraceEuclidL hd hΩ v x)) := by
    have hxu : Tendsto (fun k ↦ φ (ns (ms k)) x) atTop
        (𝓝 (frontierTraceEuclidL hd hΩ u x)) :=
      hx_u.congr fun k ↦ hx_seq (ns (ms k))
    exact hxu.mul_const (frontierTraceEuclidL hd hΩ v x)
  exact tendsto_nhds_unique hx1 hx2


/-- Stability of `H¹(Ω, Γ)` under multiplication by a bounded `H¹(Ω) ∩ L^∞(Ω)` function on the
left. -/
theorem w1pMul_mem_scalarMixedDirichletSubmodule_left (hd : 0 < d)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {Γ : Set (EuclideanSpace ℝ (Fin d))} {u v : W1p volume Ω 2} {M₁ M₂ : ℝ}
    (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂)
    (hu : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), |W1p.value u x| ≤ M₁)
    (hv : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), |W1p.value v x| ≤ M₂)
    (huΓ : u ∈ scalarMixedDirichletSubmodule hd hΩ Γ) :
    w1pMul hd hΩ u v hM₁ hM₂ hu hv ∈ scalarMixedDirichletSubmodule hd hΩ Γ := by
  refine mem_scalarMixedDirichletSubmodule_of_ae_zero hd hΩ ?_
  filter_upwards [ae_restrict_of_ae (frontierTraceEuclidL_w1pMul_ae hd hΩ u v hM₁ hM₂ hu hv),
    frontierTraceEuclidL_ae_eq_zero_of_mem_scalarMixedDirichletSubmodule hd hΩ huΓ]
    with x h1 h2
  rw [h1, h2, Pi.zero_apply, zero_mul]

/-- Stability of `H¹(Ω, Γ)` under multiplication by a bounded `H¹(Ω) ∩ L^∞(Ω)` function on the
right. -/
theorem w1pMul_mem_scalarMixedDirichletSubmodule_right (hd : 0 < d)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {Γ : Set (EuclideanSpace ℝ (Fin d))} {u v : W1p volume Ω 2} {M₁ M₂ : ℝ}
    (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂)
    (hu : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), |W1p.value u x| ≤ M₁)
    (hv : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), |W1p.value v x| ≤ M₂)
    (hvΓ : v ∈ scalarMixedDirichletSubmodule hd hΩ Γ) :
    w1pMul hd hΩ u v hM₁ hM₂ hu hv ∈ scalarMixedDirichletSubmodule hd hΩ Γ := by
  refine mem_scalarMixedDirichletSubmodule_of_ae_zero hd hΩ ?_
  filter_upwards [ae_restrict_of_ae (frontierTraceEuclidL_w1pMul_ae hd hΩ u v hM₁ hM₂ hu hv),
    frontierTraceEuclidL_ae_eq_zero_of_mem_scalarMixedDirichletSubmodule hd hΩ hvΓ]
    with x h1 h2
  rw [h1, h2, Pi.zero_apply, mul_zero]

end BoundedW12Mul

/-! ### 4. Weak Convergence, Strong $L^2$ Identification, and Weighted Gradient Continuity -/

section WeakCompactness

variable {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}

private lemma eq_of_tendsto_inner_L2 {μ : Measure (EuclideanSpace ℝ (Fin d))}
    {f : ℕ → Lp ℝ 2 μ} {a b : Lp ℝ 2 μ}
    (ha : ∀ g : Lp ℝ 2 μ, Tendsto (fun n ↦ ⟪g, f n⟫_ℝ) atTop (𝓝 ⟪g, a⟫_ℝ))
    (hb : ∀ g : Lp ℝ 2 μ, Tendsto (fun n ↦ ⟪g, f n⟫_ℝ) atTop (𝓝 ⟪g, b⟫_ℝ)) :
    a = b := by
  have hinner : ⟪a - b, a - b⟫_ℝ = 0 := by
    rw [inner_sub_right, sub_eq_zero]
    exact tendsto_nhds_unique (ha (a - b)) (hb (a - b))
  exact sub_eq_zero.mp (inner_self_eq_zero.mp hinner)

/-- Urysohn principle for `W^{1,2}(Ω)`: a norm-bounded sequence whose values converge in
`L²(Ω)` to the value of `v` converges weakly in `W^{1,2}(Ω)` to `v`. -/
theorem tendsto_toWeakSpace_of_bounded_of_tendsto_valueL
    {u : ℕ → W1p volume Ω 2} {v : W1p volume Ω 2}
    (hbdd : IsBounded (range u))
    (hval : Tendsto (fun n ↦ W1p.value (u n)) atTop (𝓝 (W1p.value v))) :
    Tendsto (fun n ↦ toWeakSpace ℝ (W1p volume Ω 2) (u n)) atTop
      (𝓝 (toWeakSpace ℝ (W1p volume Ω 2) v)) := by
  rw [TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto]
  intro ℓ
  refine tendsto_of_subseq_tendsto fun ns hns ↦ ?_
  have hbdd_sub : IsBounded (range (fun k ↦ u (ns k))) :=
    hbdd.subset (fun x ⟨k, hk⟩ ↦ hk ▸ mem_range_self (ns k))
  obtain ⟨w, ms, hms, hw⟩ :=
    W1p.exists_subseq_tendsto_toWeakSpace (mu := volume) (Omega := Ω) (p := 2)
      (by norm_num) ENNReal.ofNat_ne_top hbdd_sub
  have hvw_eq : W1p.value w = W1p.value v := by
    refine eq_of_tendsto_inner_L2 (f := fun j ↦ W1p.value (u (ns (ms j)))) (fun g ↦ ?_) (fun g ↦ ?_)
    · have hcomp := (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hw)
        ((innerSL ℝ g).comp (W1p.value (mu := volume) (Omega := Ω) (p := 2)))
      simpa only [ContinuousLinearMap.comp_apply, innerSL_apply_apply] using hcomp
    · exact ((innerSL ℝ g).continuous.tendsto _).comp ((hval.comp hns).comp hms.tendsto_atTop)
  have hwv : w = v := W1p.ext_value hvw_eq
  refine ⟨ms, ?_⟩
  rw [← hwv]
  exact (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hw) ℓ

/-- Rellich--Kondrachov upgrade: on any bounded Lipschitz domain `Ω ⊆ ℝ^d` (`0 < d`), if
`uₙ ⇀ v` weakly in `W^{1,2}(Ω)`, then `W1p.value (uₙ) → W1p.value v` strongly in `L²(Ω)`. -/
theorem tendsto_valueL_of_tendsto_toWeakSpace (hd : 0 < d)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {u : ℕ → W1p volume Ω 2} {v : W1p volume Ω 2}
    (hu : Tendsto (fun n ↦ toWeakSpace ℝ (W1p volume Ω 2) (u n)) atTop
      (𝓝 (toWeakSpace ℝ (W1p volume Ω 2) v))) :
    Tendsto (fun n ↦ W1p.value (u n)) atTop (𝓝 (W1p.value v)) := by
  have hbdd : IsBounded (range u) := hu.isBounded_range_of_toWeakSpace
  have hcomp : IsCompactOperator (W1p.value (mu := volume) (Omega := Ω) (p := 2)) :=
    isCompactOperator_w1pValueL_of_isBoundedLipschitzDomain hd hΩ
  refine tendsto_of_subseq_tendsto fun ns hns ↦ ?_
  have hbdd_sub : IsBounded (range (fun k ↦ u (ns k))) :=
    hbdd.subset (fun x ⟨k, hk⟩ ↦ hk ▸ mem_range_self (ns k))
  obtain ⟨K, hK_cpt, hsub⟩ := IsCompactOperator.image_subset_compact_of_bounded
    (f := (W1p.value (mu := volume) (Omega := Ω) (p := 2)).toLinearMap) hcomp hbdd_sub
  obtain ⟨f, _, ms, hms, hlim⟩ :=
    hK_cpt.tendsto_subseq (fun k ↦ hsub ⟨u (ns k), mem_range_self k, rfl⟩)
  have hfv : f = W1p.value v := by
    have hlim' : Tendsto (fun j ↦ W1p.value (u (ns (ms j)))) atTop (𝓝 f) := by
      simpa only [Function.comp_def, LinearMap.coe_toContinuousLinearMap',
        ContinuousLinearMap.coe_coe] using hlim
    refine eq_of_tendsto_inner_L2 (f := fun j ↦ W1p.value (u (ns (ms j)))) (fun g ↦ ?_) (fun g ↦ ?_)
    · exact ((innerSL ℝ g).continuous.tendsto f).comp hlim'
    · have hcomp := (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp
        ((hu.comp hns).comp hms.tendsto_atTop))
        ((innerSL ℝ g).comp (W1p.value (mu := volume) (Omega := Ω) (p := 2)))
      simpa only [ContinuousLinearMap.comp_apply, innerSL_apply_apply] using hcomp
  refine ⟨ms, ?_⟩
  rw [← hfv]
  simpa only [Function.comp_def, LinearMap.coe_toContinuousLinearMap',
    ContinuousLinearMap.coe_coe] using hlim

/-- If `wₙ` is bounded by `C` a.e. in `L^∞(Ω)` and `wₙ → w₀` strongly in `L²(Ω)`, then for any
fixed `L²(Ω)` vector field `g`, `∫_Ω ‖wₙ(x) • g(x)‖² → ∫_Ω ‖w₀(x) • g(x)‖²`. -/
theorem tendsto_integral_norm_smul_sq_of_bounded_of_tendsto_valueL
    {w : ℕ → EuclideanSpace ℝ (Fin d) → ℝ} {w₀ : EuclideanSpace ℝ (Fin d) → ℝ} {C : ℝ}
    (hC : 0 ≤ C)
    (hw_meas : ∀ n,
      AEStronglyMeasurable (w n) (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hw_bd : ∀ n, ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), |w n x| ≤ C)
    (hw_lim : Tendsto (fun n ↦ eLpNorm (fun x ↦ w n x - w₀ x) 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) atTop (𝓝 0))
    (g : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    Tendsto (fun n ↦ ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), ‖w n x • g x‖ ^ 2 ∂volume)
      atTop (𝓝 (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), ‖w₀ x • g x‖ ^ 2 ∂volume)) := by
  let μ := volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))
  refine tendsto_of_subseq_tendsto fun ns hns ↦ ?_
  have hmeas_sub : TendstoInMeasure μ (fun k ↦ w (ns k)) atTop w₀ :=
    tendstoInMeasure_of_tendsto_eLpNorm (p := 2) (by norm_num) (hw_lim.comp hns)
  obtain ⟨ms, -, hae⟩ := hmeas_sub.exists_seq_tendsto_ae
  refine ⟨ms, tendsto_integral_of_dominated_convergence (fun x ↦ C ^ 2 * ‖g x‖ ^ 2)
    (fun k ↦ (((hw_meas (ns (ms k))).smul (Lp.aestronglyMeasurable g)).norm.pow 2)) ?_ ?_ ?_⟩
  · exact ((memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable g)).mp
      (Lp.memLp g)).const_mul (C ^ 2)
  · intro k
    filter_upwards [hw_bd (ns (ms k))] with x hbd
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), norm_smul, Real.norm_eq_abs, mul_pow]
    exact mul_le_mul_of_nonneg_right ((sq_le_sq₀ (abs_nonneg _) hC).mpr hbd) (sq_nonneg _)
  · filter_upwards [hae] with x hx
    exact (((hx.smul tendsto_const_nhds).norm).pow 2)

/-- Weighted inner-product convergence: if `wₙ ∈ W^{1,2}(Ω)` is uniformly bounded by `C` a.e. and
converges strongly in `L²(Ω)` to `w₀`, `G` is fixed in `L²(Ω; ℝ^d)`, and `Fₙ ⇀ G` weakly in
`L²(Ω; ℝ^d)`, then `∫_Ω ⟪wₙ(x) • G(x), Fₙ(x)⟫ → ∫_Ω ⟪w₀(x) • G(x), G(x)⟫`. -/
theorem tendsto_setIntegral_inner_smul_of_bounded_of_tendsto_valueL
    {w : ℕ → W1p volume Ω 2} {w₀ : W1p volume Ω 2} {C : ℝ} (hC : 0 ≤ C)
    (hw_bd : ∀ n, ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
      |W1p.value (w n) x| ≤ C)
    (hw_lim : Tendsto (fun n ↦ W1p.value (w n)) atTop (𝓝 (W1p.value w₀)))
    {F : ℕ → Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    {M : ℝ} (hF_bd : ∀ n, ‖F n‖ ≤ M)
    (G : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hF_weak : Tendsto (fun n ↦ toWeakSpace ℝ _ (F n)) atTop (𝓝 (toWeakSpace ℝ _ G))) :
    Tendsto (fun n ↦
        ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
          ⟪W1p.value (w n) x • G x, F n x⟫_ℝ ∂volume) atTop
      (𝓝 (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
          ⟪W1p.value w₀ x • G x, G x⟫_ℝ ∂volume)) := by
  let μ := volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))
  have hw0_bd : ∀ᵐ x ∂μ, |W1p.value w₀ x| ≤ C := by
    obtain ⟨φ, -, hφ⟩ := (tendstoInMeasure_of_tendsto_Lp hw_lim).exists_seq_tendsto_ae
    filter_upwards [hφ, ae_all_iff.mpr fun n ↦ hw_bd (φ n)] with x hx hbd
    exact abs_le.mpr ⟨ge_of_tendsto hx (Eventually.of_forall fun k ↦ (abs_le.mp (hbd k)).1),
      le_of_tendsto hx (Eventually.of_forall fun k ↦ (abs_le.mp (hbd k)).2)⟩
  have hwg_mem (u : W1p volume Ω 2) (hu : ∀ᵐ x ∂μ, |W1p.value u x| ≤ C) :
      MemLp (fun x ↦ W1p.value u x • G x) 2 μ := by
    refine MemLp.of_le ((Lp.memLp G).const_smul C)
      ((Lp.aestronglyMeasurable (W1p.value u)).smul (Lp.aestronglyMeasurable G)) ?_
    filter_upwards [hu] with x hx
    rw [norm_smul, Real.norm_eq_abs, Pi.smul_apply, norm_smul, Real.norm_eq_abs, abs_of_nonneg hC]
    exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)
  let wg₀ : Lp (EuclideanSpace ℝ (Fin d)) 2 μ := (hwg_mem w₀ hw0_bd).toLp _
  have hwg₀_ae : wg₀ =ᵐ[μ] fun x ↦ W1p.value w₀ x • G x := (hwg_mem w₀ hw0_bd).coeFn_toLp
  let wg (n : ℕ) : Lp (EuclideanSpace ℝ (Fin d)) 2 μ := (hwg_mem (w n) (hw_bd n)).toLp _
  have hwg_ae (n : ℕ) : wg n =ᵐ[μ] fun x ↦ W1p.value (w n) x • G x :=
    (hwg_mem (w n) (hw_bd n)).coeFn_toLp
  have hwg_L2 : Tendsto wg atTop (𝓝 wg₀) := by
    rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm']
    have hwg_sub (n : ℕ) : eLpNorm ((wg n : _ → EuclideanSpace ℝ (Fin d)) -
        (wg₀ : _ → EuclideanSpace ℝ (Fin d))) 2 μ =
        eLpNorm (fun x ↦ (W1p.value (w n) x - W1p.value w₀ x) • G x) 2 μ := by
      refine eLpNorm_congr_ae ?_
      filter_upwards [hwg_ae n, hwg₀_ae] with x h2 h3
      rw [Pi.sub_apply, h2, h3, sub_smul]
    simp_rw [hwg_sub]
    refine tendsto_of_subseq_tendsto fun ns hns ↦ ?_
    obtain ⟨ms, -, hae⟩ :=
      (tendstoInMeasure_of_tendsto_Lp (hw_lim.comp hns)).exists_seq_tendsto_ae
    refine ⟨ms, ?_⟩
    have hres := tendsto_eLpNorm_sub_of_ae_tendsto (m := μ) (q := (2 : ℝ≥0∞))
      (f := fun k x ↦ (W1p.value (w (ns (ms k))) x - W1p.value w₀ x) • G x)
      (g := (0 : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)))
      ENNReal.ofNat_ne_top
      (Eventually.of_forall fun k ↦
        ((Lp.aestronglyMeasurable (W1p.value (w (ns (ms k))))).sub
          (Lp.aestronglyMeasurable (W1p.value w₀))).smul
          (Lp.aestronglyMeasurable G))
      ((Lp.memLp G).const_smul (C + C)) (C := 1)
      (Eventually.of_forall fun k ↦ by
        filter_upwards [hw_bd (ns (ms k)), hw0_bd] with x h1 h2
        rw [Pi.zero_apply, sub_zero, ENNReal.coe_one, one_mul, ← ofReal_norm, ← ofReal_norm,
          Pi.smul_apply, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_nonneg (add_nonneg hC hC)]
        refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
        exact (abs_sub _ _).trans (add_le_add h1 h2))
      (by
        filter_upwards [hae] with x hx
        rw [Pi.zero_apply]
        have h0 : Tendsto (fun k ↦ W1p.value (w (ns (ms k))) x - W1p.value w₀ x) atTop (𝓝 0) :=
          sub_self (W1p.value w₀ x) ▸ hx.sub tendsto_const_nhds
        simpa only [zero_smul] using h0.smul_const (G x))
    simpa only [sub_zero] using hres
  have h1 : Tendsto (fun n ↦ ⟪wg₀, F n⟫_ℝ) atTop (𝓝 ⟪wg₀, G⟫_ℝ) :=
    (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hF_weak) (innerSL ℝ wg₀)
  have hdiff : Tendsto (fun n ↦ ⟪wg n - wg₀, F n⟫_ℝ) atTop (𝓝 0) := by
    have hnorm0 : Tendsto (fun n ↦ ‖wg n - wg₀‖ * max M 0) atTop (𝓝 (0 * max M 0)) :=
      (tendsto_iff_norm_sub_tendsto_zero.mp hwg_L2).mul_const _
    rw [zero_mul] at hnorm0
    refine tendsto_zero_iff_norm_tendsto_zero.mpr <|
      squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hnorm0
    rw [Real.norm_eq_abs]
    exact (abs_real_inner_le_norm (wg n - wg₀) (F n)).trans
      (mul_le_mul_of_nonneg_left ((hF_bd n).trans (le_max_left M 0)) (norm_nonneg _))
  have hsum : Tendsto (fun n ↦ ⟪wg n, F n⟫_ℝ) atTop (𝓝 ⟪wg₀, G⟫_ℝ) := by
    have heq (n : ℕ) : ⟪wg n, F n⟫_ℝ = ⟪wg n - wg₀, F n⟫_ℝ + ⟪wg₀, F n⟫_ℝ := by
      rw [inner_sub_left, sub_add_cancel]
    simp_rw [heq]
    simpa only [zero_add] using hdiff.add h1
  have hL (n : ℕ) : ⟪wg n, F n⟫_ℝ =
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), ⟪W1p.value (w n) x • G x, F n x⟫_ℝ ∂volume := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hwg_ae n] with x hx
    rw [hx, real_inner_comm]
  have hR : ⟪wg₀, G⟫_ℝ =
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), ⟪W1p.value w₀ x • G x, G x⟫_ℝ ∂volume := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hwg₀_ae] with x hx
    rw [hx, real_inner_comm]
  simpa only [hL, hR] using hsum

end WeakCompactness

end EllipticPDE

end


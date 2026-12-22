/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Riemannian.HeatKernel.DomainResolvent
public import PaperLib.Geometry.Riemannian.HeatKernel.DomainSobolev
public import PaperLib.Geometry.Riemannian.HeatKernel.DomainSpectrum
public import PaperLib.Geometry.Riemannian.HeatKernel.LocalElliptic
public import Mathlib.Analysis.Calculus.Deriv.Basic

import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.InnerProductSpace.HilbertBasis.Diagonal
import TauCeti.Analysis.InnerProductSpace.Parseval
import TauCeti.Analysis.SpecialFunctions.ImproperIntegrals
import TauCeti.Geometry.Manifold.ContMDiff.ChartCutoff
import TauCeti.Geometry.Manifold.Riemannian.DivergenceTheorem.Basic
import TauCeti.Geometry.Manifold.Riemannian.DivergenceTheorem.Boundary
import TauCeti.Geometry.Manifold.Riemannian.DivergenceTheorem.Boundary.Chart
import TauCeti.Geometry.Manifold.Riemannian.DivergenceTheorem.Weak
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Support

/-!
# Smooth Dirichlet Eigenfunctions, Resolvent, and Spectral `L²(Ω)` Heat Semigroup

This module bridges the global variational Dirichlet space `DomainH10 I Ω` to the interior `C^∞`
elliptic regularity of `LocalElliptic`, constructs smooth Dirichlet eigenfunctions and the smooth
Dirichlet resolvent `w_Ω = (L_Ω + λ)⁻¹ 1` on precompact open domains `Ω : Opens M`, and develops
the spectral `L²(Ω)` Dirichlet heat semigroup `P_t^Ω` (Euler exponential formula, eigenbasis
independence, positivity, sub-Markovianity, order and domain monotonicity, self-adjointness,
semigroup law, contraction, strong continuity at `0⁺`, Laplace transform, `H¹₀(Ω)` lifting, and
time-derivative dissipation identity), under standard Lean axioms.

## References

* Luis J. Alias, Josue Melendez, Matias Navarro, Didier A. Solis, *Codimension two spacelike
  submanifolds into null hypersurfaces of generalized Robertson-Walker spacetimes*,
  arXiv:2508.13852 (2025) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Bundle Filter Function MeasureTheory Metric Module Riemannian.Tensor Set TauCeti
  TauCeti.Manifold TauCeti.PDE TopologicalSpace
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace Manifold Matrix NNReal Real
  Topology

namespace PaperLib.RiemannianGeometry

/-! ### Section 1: Weak-Form Elliptic Regularity Bridge and Smooth Eigenfunctions / Resolvent -/

section PointwiseOpen

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [SecondCountableTopology M]
  [ChartedSpace H M] [IsManifold I 1 M]
  [MeasurableSpace M] [BorelSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

private lemma le_of_ae_le_on_open {Ω : Opens M} {f g : M → ℝ}
    (hf : ContinuousOn f (Ω : Set M)) (hg : ContinuousOn g (Ω : Set M))
    (hle : f ≤ᵐ[(riemannianVolume I M).restrict (Ω : Set M)] g) :
    ∀ x ∈ (Ω : Set M), f x ≤ g x := by
  intro x hx; by_contra hlt; push Not at hlt
  let U : Set M := (Ω : Set M) ∩ {y | g y < f y}
  have hU_open : IsOpen U := by
    convert (hf.sub hg).isOpen_inter_preimage Ω.isOpen (isOpen_Ioi (a := (0 : ℝ))) using 1
    ext y; simp only [U, mem_inter_iff, mem_ofPred_eq, mem_preimage, mem_Ioi, Pi.sub_apply, sub_pos]
  have hpos : 0 < riemannianVolume I M U := hU_open.measure_pos (riemannianVolume I M) ⟨x, hx, hlt⟩
  have hnull : riemannianVolume I M U = 0 := by
    have hle' : (riemannianVolume I M).restrict (Ω : Set M) {y | ¬ f y ≤ g y} = 0 := by
      simpa only [Filter.EventuallyLE, MeasureTheory.ae_iff] using hle
    rw [Measure.restrict_apply' Ω.isOpen.measurableSet] at hle'
    exact measure_mono_null (show U ⊆ {y | ¬ f y ≤ g y} ∩ (Ω : Set M) from
      fun y hy ↦ ⟨not_le.mpr hy.2, hy.1⟩) hle'
  exact hpos.ne' hnull

/-- Pointwise domain monotonicity for continuous representatives of the Dirichlet resolvent applied
to `1` on precompact open subsets. -/
theorem smooth_dirichletResolvent_one_mono_opens {Ω₁ Ω₂ : Opens M} (h : Ω₁ ≤ Ω₂)
    (hΩ₁ : IsCompact (closure (Ω₁ : Set M))) (hΩ₂ : IsCompact (closure (Ω₂ : Set M)))
    {lam : ℝ} (hlam : 0 < lam) {w₁ w₂ : M → ℝ}
    (hw₁_cont : ContinuousOn w₁ (Ω₁ : Set M)) (hw₂_cont : ContinuousOn w₂ (Ω₂ : Set M))
    (hw₁_ae : (dirichletResolventL2 I Ω₁ hlam (oneLpOpens I Ω₁ hΩ₁) : M → ℝ)
      =ᵐ[(riemannianVolume I M).restrict (Ω₁ : Set M)] w₁)
    (hw₂_ae : (dirichletResolventL2 I Ω₂ hlam (oneLpOpens I Ω₂ hΩ₂) : M → ℝ)
      =ᵐ[(riemannianVolume I M).restrict (Ω₂ : Set M)] w₂) :
    ∀ x ∈ (Ω₁ : Set M), w₁ x ≤ w₂ x := by
  refine le_of_ae_le_on_open I hw₁_cont (hw₂_cont.mono h) ?_
  filter_upwards [hw₁_ae,
    extendZeroLpOpens_ae_eq_restrict I h (dirichletResolventL2 I Ω₁ hlam (oneLpOpens I Ω₁ hΩ₁)),
    ae_restrict_of_ae_restrict_of_subset h (dirichletResolventL2_one_mono_opens I h hΩ₁ hΩ₂ hlam),
    ae_restrict_of_ae_restrict_of_subset h hw₂_ae] with x h1 hExt hle h2
  linarith

end PointwiseOpen

section EllipticBridge

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
  [ChartedSpace H M] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

omit [I.Boundaryless] [T2Space M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] in
private lemma hkChartDivMatrix_isSymm {n : ℕ} (hdim : Module.finrank ℝ E = n + 1) (p : M)
    {ξ : EuclideanSpace ℝ (Fin (n + 1))} (hξ : ξ ∈ hkCoordTarget I hdim p) :
    (hkChartDivMatrix I hdim p ξ).IsSymm := by
  have hx : hkCoordFromEuc I hdim p ξ ∈ (trivializationAt E (TangentSpace I) p).baseSet := by
    simpa only [TangentBundle.trivializationAt_baseSet] using
      hkCoordFromEuc_mem_chart_source hdim hξ
  have hinv_herm : (chartInvGramMatrix (I := I) p (hkCoordFromEuc I hdim p ξ)).IsHermitian := by
    rw [chartInvGramMatrix_def]
    exact (posDef_chartGramMatrix (I := I) p hx).inv.isHermitian
  ext i j
  simp only [Matrix.transpose_apply, hkChartDivMatrix_apply, hkChartMetricInv_apply]
  congr 1
  have h := congrFun (congrFun hinv_herm.eq ((finCongr hdim).symm j)) ((finCongr hdim).symm i)
  simpa only [Matrix.conjTranspose_apply, star_trivial] using h.symm

omit [I.Boundaryless] [T2Space M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] in
private lemma energyFormH1_hkChartDivMatrix_ofTestFunction {n : ℕ}
    (hdim : Module.finrank ℝ E = n + 1) (p : M)
    {B : Opens (EuclideanSpace ℝ (Fin (n + 1)))} (hB : (B : Set _) ⊆ hkCoordTarget I hdim p)
    (wW : W1p (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))) B 2) (φ : 𝓓(B, ℝ)) :
    energyFormH1 (hkChartDivMatrix I hdim p) 0 0 wW (W1p.ofTestFunctionₗ volume B 2 φ) =
      -∫ ξ in (B : Set (EuclideanSpace ℝ (Fin (n + 1)))),
        W1p.value wW ξ * divMatrixGradient (hkChartDivMatrix I hdim p) φ ξ := by
  classical
  let a := hkChartDivMatrix I hdim p
  let b := EuclideanSpace.basisFun (Fin (n + 1)) ℝ
  have ha_cd : ∀ i j, ContDiffOn ℝ ∞ (fun ξ ↦ a ξ i j) (B : Set _) := fun i j ↦
    (contDiffOn_hkChartDivMatrix_entry hdim p i j).mono hB
  have hgrad_cd : ∀ j, ContDiff ℝ ∞ (fun ξ ↦ (∇ (φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) ξ) j) :=
    fun j ↦ by
      have hfun : (fun ξ ↦ (∇ (φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) ξ) j) =
          fun ξ ↦ fderiv ℝ (φ : _ → ℝ) ξ (EuclideanSpace.single j (1 : ℝ)) := funext fun ξ ↦ by
        rw [← EuclideanSpace.inner_basisFun_real, inner_gradient_left,
          EuclideanSpace.basisFun_apply]
      rw [hfun]
      exact (φ.contDiff.fderiv_right (m := (∞ : ℕ∞ω)) (by simp)).clm_apply contDiff_const
  let q : Fin (n + 1) → EuclideanSpace ℝ (Fin (n + 1)) → ℝ :=
    fun i ξ ↦ matrixBilinearForm (a ξ) (b i) (∇ (φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) ξ)
  have hq_eq : ∀ i ξ, q i ξ = ∑ j, a ξ i j * (∇ (φ : _ → ℝ) ξ) j := fun i ξ ↦ by
    dsimp only [q]
    rw [matrixBilinearForm_apply, EuclideanSpace.basisFun_apply]
    simp only [dotProduct, Matrix.mulVec]
    rw [Finset.sum_eq_single i]
    · simp
    · intro k _ hki; simp [hki]
    · intro hi; exact (hi (Finset.mem_univ i)).elim
  have hq_zero_out : ∀ i {ξ}, ξ ∉ tsupport (φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) → q i ξ = 0 :=
    fun i ξ hξ ↦ by
      have hφ_ev : (φ : _ → ℝ) =ᶠ[𝓝 ξ] (fun _ ↦ (0 : ℝ)) :=
        Filter.eventuallyEq_of_mem ((isOpen_compl_iff.mpr (isClosed_tsupport _)).mem_nhds hξ)
          (fun y hy ↦ image_eq_zero_of_notMem_tsupport hy)
      have hgrad0 : ∇ (φ : _ → ℝ) ξ = 0 := ext_inner_right ℝ fun v ↦ by
        rw [inner_gradient_left, hφ_ev.fderiv_eq, fderiv_const_apply, zero_apply, inner_zero_left]
      simp [q, hgrad0]
  have hq_tsupp : ∀ i, tsupport (q i) ⊆ tsupport (φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) :=
    fun i ↦ closure_minimal (fun ξ hξ ↦ by_contra fun hnot ↦ hξ (hq_zero_out i hnot))
      (isClosed_tsupport _)
  have hq_smooth : ∀ i, ContDiff ℝ ∞ (q i) := fun i ↦ by
    rw [contDiff_iff_contDiffAt]
    intro ξ
    by_cases hξ : ξ ∈ (B : Set _)
    · have hOn : ContDiffOn ℝ ∞ (q i) (B : Set _) := by
        have hfun : q i = fun z ↦ ∑ j, a z i j * (∇ (φ : _ → ℝ) z) j := funext (hq_eq i)
        rw [hfun]
        exact ContDiffOn.sum fun j _ ↦ (ha_cd i j).mul (hgrad_cd j).contDiffOn
      exact hOn.contDiffAt (B.isOpen.mem_nhds hξ)
    · have hnot : ξ ∉ tsupport (φ : _ → ℝ) := fun h ↦ hξ (φ.tsupport_subset h)
      exact contDiffAt_const.congr_of_eventuallyEq <|
        Filter.eventuallyEq_of_mem ((isOpen_compl_iff.mpr (isClosed_tsupport _)).mem_nhds hnot)
          fun y hy ↦ hq_zero_out i hy
  let ψ : Fin (n + 1) → 𝓓(B, ℝ) := fun i ↦
    TestFunction.mk (q i) (hq_smooth i)
      (φ.hasCompactSupport.of_isClosed_subset (isClosed_tsupport _) (hq_tsupp i))
      ((hq_tsupp i).trans φ.tsupport_subset)
  have hψ_fun : ∀ i, (ψ i : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) = q i := fun _ ↦ rfl
  have hbilin_expand : ∀ {ξ}, ξ ∈ (B : Set _) → ∀ ζ : EuclideanSpace ℝ (Fin (n + 1)),
      matrixBilinearForm (a ξ) (∇ (φ : _ → ℝ) ξ) ζ = ∑ i, q i ξ * ⟪ζ, b i⟫_ℝ := fun {ξ} hξ ζ ↦ by
    have hsym : (a ξ).IsSymm := hkChartDivMatrix_isSymm I hdim p (hB hξ)
    rw [matrixBilinearForm_apply]
    simp only [hq_eq, dotProduct, Matrix.mulVec, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    have hij : a ξ j i = a ξ i j := congrFun (congrFun hsym.eq i) j
    rw [hij, EuclideanSpace.inner_basisFun_real]; ring
  have hweak_i : ∀ i, HasWeakLineDerivOn volume B (W1p.value wW)
      (fun ξ ↦ ⟪W1p.gradient wW ξ, b i⟫_ℝ) (b i) := fun i ↦ by
    simpa only [innerSL_apply_apply] using (W1p.hasWeakFDerivOn wW).hasWeakLineDerivOn (b i)
  have hint_prod : ∀ i, Integrable
      (fun ξ ↦ q i ξ * ⟪W1p.gradient wW ξ, b i⟫_ℝ) (volume.restrict (B : Set _)) := fun i ↦ by
    simpa only [hψ_fun, smul_eq_mul] using
      ((ψ i).integrable_smul (hweak_i i).locallyIntegrableOn_deriv).restrict
  have hint_ld : ∀ i, Integrable
      (fun ξ ↦ lineDeriv ℝ (q i) ξ (b i) * W1p.value wW ξ) volume := fun i ↦ by
    have h1 := integrable_lineDeriv_smul_of_locallyIntegrableOn
      (hweak_i i).locallyIntegrableOn (ψ i) (b i)
    simpa only [hψ_fun, smul_eq_mul] using h1
  rw [energyFormH1_zero_zero_eq_setIntegral]
  calc ∫ ξ in (B : Set _),
        matrixBilinearForm (a ξ) (W1p.gradient (W1p.ofTestFunctionₗ volume B 2 φ) ξ)
          (W1p.gradient wW ξ)
      = ∫ ξ in (B : Set _), ∑ i, q i ξ * ⟪W1p.gradient wW ξ, b i⟫_ℝ := by
        refine integral_congr_ae ?_
        filter_upwards [gradientTestFunctionLp_apply_ae (mu := volume) 2 φ,
          ae_restrict_mem B.isOpen.measurableSet] with ξ hξg hξB
        rw [W1p.gradient_ofTestFunctionₗ, hξg, hbilin_expand hξB]
    _ = ∑ i, ∫ ξ in (B : Set _), q i ξ * ⟪W1p.gradient wW ξ, b i⟫_ℝ :=
        integral_finsetSum _ fun i _ ↦ hint_prod i
    _ = ∑ i, ∫ ξ, (ψ i : _ → ℝ) ξ • ⟪W1p.gradient wW ξ, b i⟫_ℝ := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hzero : ∀ ξ ∉ (B : Set _), (ψ i : _ → ℝ) ξ • ⟪W1p.gradient wW ξ, b i⟫_ℝ = 0 :=
          fun ξ hξ ↦ by
            have h0 : (ψ i : _ → ℝ) ξ = 0 :=
              image_eq_zero_of_notMem_tsupport fun h ↦ hξ ((ψ i).tsupport_subset h)
            simp [h0]
        simpa only [hψ_fun, smul_eq_mul] using
          setIntegral_eq_integral_of_forall_compl_eq_zero hzero
    _ = ∑ i, -(∫ ξ, lineDeriv ℝ (ψ i : _ → ℝ) ξ (b i) • W1p.value wW ξ) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        linarith [(hweak_i i).integral_lineDeriv_smul_eq_neg_integral_smul (ψ i)]
    _ = -∫ ξ, ∑ i, lineDeriv ℝ (q i) ξ (b i) * W1p.value wW ξ := by
        simp_rw [hψ_fun, smul_eq_mul]
        rw [Finset.sum_neg_distrib, ← integral_finsetSum _ fun i _ ↦ hint_ld i]
    _ = -∫ ξ in (B : Set _), W1p.value wW ξ * divMatrixGradient a φ ξ := by
        congr 1
        have hzero : ∀ ξ ∉ (B : Set _),
            (∑ i, lineDeriv ℝ (q i) ξ (b i) * W1p.value wW ξ) = 0 := fun ξ hξ ↦ by
          refine Finset.sum_eq_zero fun i _ ↦ ?_
          have hnot : ξ ∉ tsupport (q i) := fun h ↦ hξ (((hq_tsupp i).trans φ.tsupport_subset) h)
          have hev : q i =ᶠ[𝓝 ξ] (fun _ ↦ (0 : ℝ)) :=
            Filter.eventuallyEq_of_mem ((isOpen_compl_iff.mpr (isClosed_tsupport _)).mem_nhds hnot)
              fun y hy ↦ image_eq_zero_of_notMem_tsupport hy
          have hld : lineDeriv ℝ (q i) ξ (b i) = 0 := by
            rw [((hq_smooth i).differentiable (by simp) ξ).lineDeriv_eq_fderiv,
              hev.fderiv_eq, fderiv_const_apply]; rfl
          simp [hld]
        rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hzero]
        refine setIntegral_congr_fun B.isOpen.measurableSet fun ξ _ ↦ ?_
        rw [divMatrixGradient_def, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ by ring

private lemma domainH10_dirichletForm_ofSmoothCompact_eq_neg_integral {Ω : Opens M}
    (w : DomainH10 I Ω) (φM : DomainSmoothCompact I Ω) :
    DomainH10.dirichletForm w (DomainH10.ofSmoothCompact φM) =
      -∫ x in (Ω : Set M),
        DomainH10.toLpRestrict I Ω w x *
          laplaceBeltrami I (φM : M → ℝ) x ∂riemannianVolume I M := by
  let _ : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  have _ : LocallyCompactSpace H := I.locallyCompactSpace
  have _ : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  have hΔ_res : MemLp (fun x ↦ laplaceBeltrami I (φM : M → ℝ) x) 2
      ((riemannianVolume I M).restrict (Ω : Set M)) :=
    ((continuous_laplaceBeltrami (φM.contMDiff.of_le (by simp))).memLp_of_hasCompactSupport
      (φM.hasCompactSupport.laplaceBeltrami I)).restrict (Ω : Set M)
  let gLp := hΔ_res.toLp (fun x ↦ laplaceBeltrami I (φM : M → ℝ) x)
  have hrhs_eq : ∀ z : DomainH10 I Ω,
      -∫ x in (Ω : Set M), DomainH10.toLpRestrict I Ω z x *
          laplaceBeltrami I (φM : M → ℝ) x ∂riemannianVolume I M =
        -⟪DomainH10.toLpRestrict I Ω z, gLp⟫_ℝ := fun z ↦ by
    congr 1; rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hΔ_res.coeFn_toLp] with x hx
    rw [hx, RCLike.inner_apply, conj_trivial, mul_comm]
  rw [hrhs_eq w]
  refine DomainH10.induction_on w (isClosed_eq (by fun_prop) (by fun_prop)) fun u ↦ ?_
  rw [← hrhs_eq (DomainH10.ofSmoothCompact u), DomainH10.dirichletForm_ofSmoothCompact,
    show ∫ x, ⟪mgradient I (u : M → ℝ) x, mgradient I (φM : M → ℝ) x⟫_ℝ ∂riemannianVolume I M =
      -∫ x, u x * laplaceBeltrami I (φM : M → ℝ) x ∂riemannianVolume I M by
      rw [integral_mul_laplaceBeltrami (u.contMDiff.of_le (by simp)) u.hasCompactSupport
        (φM.contMDiff.of_le (by simp)), neg_neg]]
  congr 1
  have hset : ∫ x in (Ω : Set M), u x * laplaceBeltrami I (φM : M → ℝ) x ∂riemannianVolume I M =
      ∫ x, u x * laplaceBeltrami I (φM : M → ℝ) x ∂riemannianVolume I M :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by simp [u.eq_zero_of_notMem hx]
  rw [← hset]
  refine integral_congr_ae ?_
  filter_upwards [DomainH10.toLpRestrict_ofSmoothCompact_ae_eq u] with x hx
  rw [hx]

omit [I.Boundaryless] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] in
private lemma exists_transplant_testFunction {n : ℕ} (hdim : Module.finrank ℝ E = n + 1)
    {Ω : Opens M} (p : M) {B : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
    (hB_tgt : (B : Set _) ⊆ hkCoordTarget I hdim p)
    (hB_img_sub : hkCoordFromEuc I hdim p '' (B : Set _) ⊆ (Ω : Set M)) (φ : 𝓓(B, ℝ)) :
    ∃ φM : DomainSmoothCompact I Ω,
      (∀ ξ ∈ (B : Set _), φM (hkCoordFromEuc I hdim p ξ) = φ ξ) ∧
      (∀ x ∉ hkCoordFromEuc I hdim p '' (B : Set _), φM x = 0) ∧
      (∀ x ∉ hkCoordFromEuc I hdim p '' (B : Set _), laplaceBeltrami I (φM : M → ℝ) x = 0) := by
  let _ : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  let e : E ≃L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) := hkCoordModelEquiv hdim
  have hφ_tsupp_E : tsupport (fun z : E ↦ φ (e z)) ⊆ (extChartAt I p).target := by
    have hsub : tsupport (fun z : E ↦ φ (e z)) ⊆ e.symm '' tsupport (φ : _ → ℝ) :=
      closure_minimal (fun z hz ↦ ⟨e z, subset_tsupport _ hz, e.symm_apply_apply z⟩)
        (φ.hasCompactSupport.isCompact.image e.symm.continuous).isClosed
    refine hsub.trans ?_
    rintro _ ⟨y, hy, rfl⟩
    exact (mem_hkCoordTarget_iff hdim p y).mp (hB_tgt (φ.tsupport_subset hy))
  have hφ_comp_E : HasCompactSupport (fun z : E ↦ φ (e z)) :=
    HasCompactSupport.intro (φ.hasCompactSupport.isCompact.image e.symm.continuous) fun z hz ↦
      image_eq_zero_of_notMem_tsupport fun h ↦ hz ⟨e z, h, e.symm_apply_apply z⟩
  obtain ⟨φM_fun, hφM_sm, hφM_comp, hφM_tsupp, hφM_eq⟩ :=
    exists_contMDiff_comp_extChartAt_symm_eq (I := I) (c := p)
      (φ.contDiff.comp e.contDiff) hφ_comp_E hφ_tsupp_E
  have hφM_tsupp_img : tsupport φM_fun ⊆ hkCoordFromEuc I hdim p '' (B : Set _) := by
    intro x hx
    obtain ⟨z, hz, rfl⟩ := hφM_tsupp hx
    have hmem : e z ∈ tsupport (φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) :=
      closure_minimal (s := Function.support ((φ : _ → ℝ) ∘ e))
        (t := e ⁻¹' tsupport (φ : _ → ℝ)) (fun q hq ↦ subset_tsupport _ hq)
        ((isClosed_tsupport _).preimage e.continuous) hz
    exact ⟨e z, φ.tsupport_subset hmem, by rw [hkCoordFromEuc_apply, e.symm_apply_apply]⟩
  let φM : DomainSmoothCompact I Ω :=
    DomainSmoothCompact.mk ⟨φM_fun, hφM_sm⟩ hφM_comp (hφM_tsupp_img.trans hB_img_sub)
  have hφM_coe : (φM : M → ℝ) = φM_fun := DomainSmoothCompact.coe_mk _ _ _
  refine ⟨φM, fun ξ hξ ↦ ?_, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · rw [hφM_coe, hkCoordFromEuc_apply,
      hφM_eq (e.symm ξ) ((mem_hkCoordTarget_iff hdim p ξ).mp (hB_tgt hξ)),
      Function.comp_apply, e.apply_symm_apply]
  · rw [hφM_coe]; exact image_eq_zero_of_notMem_tsupport fun h ↦ hx (hφM_tsupp_img h)
  · have htsupp_Δ : tsupport (laplaceBeltrami I (φM : M → ℝ)) ⊆ tsupport (φM : M → ℝ) := by
      refine closure_minimal (fun y hy ↦ by_contra fun hnot ↦ hy ?_) (isClosed_tsupport _)
      have hev : (φM : M → ℝ) =ᶠ[𝓝 y] (fun _ ↦ (0 : ℝ)) :=
        Filter.eventuallyEq_of_mem ((isOpen_compl_iff.mpr (isClosed_tsupport _)).mem_nhds hnot)
          fun z hz ↦ image_eq_zero_of_notMem_tsupport hz
      rw [laplaceBeltrami_def]
      have hgrad_ev : mgradient I (φM : M → ℝ) =ᶠ[𝓝 y] 0 := by
        obtain ⟨U, hU_sub, hU_open, hyU⟩ := mem_nhds_iff.mp hev
        refine Filter.eventually_of_mem (hU_open.mem_nhds hyU) fun z hz ↦ ?_
        have hev_z : (φM : M → ℝ) =ᶠ[𝓝 z] (fun _ ↦ (0 : ℝ)) :=
          Filter.eventuallyEq_of_mem (hU_open.mem_nhds hz) hU_sub
        change mgradient I (φM : M → ℝ) z = (0 : TangentSpace I z)
        rw [mgradient_def, hev_z.mvfderiv_eq, mvfderiv_const]
        exact (rieszDual z).map_zero
      exact divergence_eq_zero_of_notMem_tsupport (I := I)
        (notMem_tsupport_iff_eventuallyEq.mpr hgrad_ev)
    exact image_eq_zero_of_notMem_tsupport fun h ↦ hx (hφM_tsupp_img (hφM_coe ▸ htsupp_Δ h))

private lemma setIntegral_eq_of_subset_of_compl_eq_zero {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {s t : Set α} (hst : s ⊆ t) {g : α → ℝ} (h0 : ∀ x ∉ s, g x = 0) :
    ∫ x in t, g x ∂μ = ∫ x in s, g x ∂μ :=
  (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ h0 x fun hs ↦ hx (hst hs)).trans
    (setIntegral_eq_integral_of_forall_compl_eq_zero h0).symm

private lemma energyFormH1_add_mass_ofTestFunction {n : ℕ}
    {B : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
    {a : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    {q : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (wW : W1p volume B 2) (φ : 𝓓(B, ℝ))
    (ha : MemLp (fun ξ ↦ TauCeti.PDE.energyIntegrand (a ξ) 0 0) ⊤ (volume.restrict (B : Set _)))
    (hq : Integrable (fun ξ ↦ q ξ * W1p.value wW ξ * φ ξ) (volume.restrict (B : Set _))) :
    energyFormH1 a 0 q wW (W1p.ofTestFunctionₗ volume B 2 φ) =
      energyFormH1 a 0 0 wW (W1p.ofTestFunctionₗ volume B 2 φ) +
        ∫ ξ in (B : Set _), q ξ * W1p.value wW ξ * φ ξ := by
  have hint1 := integrable_energyIntegrand_jetField ha wW (W1p.ofTestFunctionₗ volume B 2 φ)
  rw [energyFormH1_def, energyFormH1_def]
  simp only [Pi.zero_apply]
  rw [← integral_add hint1 hq]
  refine integral_congr_ae ?_
  filter_upwards [W1p.value_ofTestFunctionₗ_ae (mu := volume) (Omega := B) (p := 2) φ] with ξ hξ
  simp only [energyIntegrand_apply, jetField_apply, hξ, massForm_apply]
  ring

private lemma w1p0_weak_eq_of_testFunction {n : ℕ}
    {B : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
    {a : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    {q g : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hcoeff : MemLp (fun ξ ↦ TauCeti.PDE.energyIntegrand (a ξ) 0 (q ξ)) ⊤
      (volume.restrict (B : Set _)))
    (hg : MemLp g 2 (volume.restrict (B : Set _))) (wW : W1p volume B 2)
    (htest : ∀ φ : 𝓓(B, ℝ),
      energyFormH1 a 0 q wW (W1p.ofTestFunctionₗ volume B 2 φ) =
        ∫ ξ in (B : Set _), g ξ * W1p.value (W1p.ofTestFunctionₗ volume B 2 φ) ξ)
    (v : W1p0 volume B 2) :
    energyFormH1 a 0 q wW (v : W1p volume B 2) =
      ∫ ξ in (B : Set _), g ξ * W1p.value (v : W1p volume B 2) ξ := by
  have hLHS : Continuous (fun u : W1p volume B 2 ↦ energyFormH1 a 0 q wW u) := by
    have heq : (fun u : W1p volume B 2 ↦ energyFormH1 a 0 q wW u) =
        fun u ↦ energyFormH1L hcoeff wW u := funext fun u ↦ (energyFormH1L_apply hcoeff wW u).symm
    rw [heq]; exact (energyFormH1L hcoeff wW).continuous
  have hRHS : Continuous (fun u : W1p volume B 2 ↦ ∫ ξ in (B : Set _), g ξ * W1p.value u ξ) := by
    have heq : (fun u : W1p volume B 2 ↦ ∫ ξ in (B : Set _), g ξ * W1p.value u ξ) =
        fun u ↦ ⟪hg.toLp g, W1p.value u⟫_ℝ := funext fun u ↦ by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hg.coeFn_toLp] with ξ hξ
      rw [hξ, RCLike.inner_apply, conj_trivial, mul_comm]
    rw [heq]; exact continuous_const.inner W1p.value.continuous
  exact w1p0Submodule_subset_of_isClosed (isClosed_eq hLHS hRHS) htest v.property

private lemma local_weak_eq_ofTestFunction_of_domainH10 {n : ℕ}
    (hdim : Module.finrank ℝ E = n + 1) {Ω : Opens M} (w : DomainH10 I Ω) (c : ℝ)
    {f : M → ℝ} (p : M) {B : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
    (hB_cl_comp : IsCompact (closure (B : Set (EuclideanSpace ℝ (Fin (n + 1))))))
    (hcl_tgt : closure (B : Set _) ⊆ hkCoordTarget I hdim p)
    (hB_img_sub : hkCoordFromEuc I hdim p '' (B : Set _) ⊆ (Ω : Set M))
    (wW : W1p volume B 2)
    (hwW_val : W1p.value wW =ᵐ[volume.restrict (B : Set _)]
      ((DomainH10.toLpRestrict I Ω w : M → ℝ) ∘ hkCoordFromEuc I hdim p))
    (hweak : ∀ v : DomainSmoothCompact I Ω,
      DomainH10.dirichletForm w (DomainH10.ofSmoothCompact v) +
        c * ⟪DomainH10.toLpRestrict I Ω w,
          DomainH10.toLpRestrict I Ω (DomainH10.ofSmoothCompact v)⟫_ℝ =
        ∫ x in (Ω : Set M), f x * v x ∂riemannianVolume I M)
    (φ : 𝓓(B, ℝ)) :
    energyFormH1 (hkChartDivMatrix I hdim p) 0
        (fun ξ ↦ c * hkChartDensityCoord I hdim p ξ) wW (W1p.ofTestFunctionₗ volume B 2 φ) =
      ∫ ξ in (B : Set _),
        (hkChartDensityCoord I hdim p ξ * f (hkCoordFromEuc I hdim p ξ)) *
          W1p.value (W1p.ofTestFunctionₗ volume B 2 φ) ξ := by
  have hB_tgt : (B : Set _) ⊆ hkCoordTarget I hdim p := subset_closure.trans hcl_tgt
  have hB_fin : volume (B : Set (EuclideanSpace ℝ (Fin (n + 1)))) < ⊤ :=
    (measure_mono subset_closure).trans_lt hB_cl_comp.measure_lt_top
  have _ : IsFiniteMeasure (volume.restrict (B : Set (EuclideanSpace ℝ (Fin (n + 1))))) :=
    ⟨by simpa only [Measure.restrict_apply_univ] using hB_fin⟩
  have hcoeff0 : MemLp (fun ξ ↦ TauCeti.PDE.energyIntegrand (hkChartDivMatrix I hdim p ξ) 0 0) ⊤
      (volume.restrict (B : Set _)) :=
    TauCeti.PDE.memLp_energyIntegrand_of_continuousOn hB_cl_comp
      (continuousOn_pi.mpr fun i ↦ continuousOn_pi.mpr fun j ↦
        ((contDiffOn_hkChartDivMatrix_entry hdim p i j).mono hcl_tgt).continuousOn)
      continuousOn_const continuousOn_const
  obtain ⟨φM, hφM_apply, hφM_zero_out, hΔφM_zero_out⟩ :=
    exists_transplant_testFunction I hdim p hB_tgt hB_img_sub φ
  have hint_mass : Integrable
      (fun ξ ↦ (c * hkChartDensityCoord I hdim p ξ) * W1p.value wW ξ * φ ξ)
      (volume.restrict (B : Set _)) := by
    have hρ_cont : ContinuousOn (fun ξ ↦ c * hkChartDensityCoord I hdim p ξ * φ ξ)
        (closure (B : Set _)) :=
      (continuousOn_const.mul ((contDiffOn_hkChartDensityCoord hdim p).mono hcl_tgt).continuousOn
        ).mul φ.contDiff.continuous.continuousOn
    obtain ⟨Mρ, hMρ⟩ := hB_cl_comp.exists_bound_of_continuousOn hρ_cont
    have hmemρ : MemLp (fun ξ ↦ c * hkChartDensityCoord I hdim p ξ * φ ξ) 2
        (volume.restrict (B : Set _)) :=
      MemLp.of_bound ((hρ_cont.mono subset_closure).aestronglyMeasurable B.isOpen.measurableSet) Mρ
        (by filter_upwards [ae_restrict_mem B.isOpen.measurableSet] with ξ hξ
            exact hMρ ξ (subset_closure hξ))
    refine (hmemρ.integrable_mul (Lp.memLp (W1p.value wW))).congr ?_
    filter_upwards with ξ; rw [Pi.mul_apply]; ring
  have henergy_split := energyFormH1_add_mass_ofTestFunction wW φ hcoeff0 hint_mass
  have hprinc : energyFormH1 (hkChartDivMatrix I hdim p) 0 0 wW (W1p.ofTestFunctionₗ volume B 2 φ) =
      DomainH10.dirichletForm w (DomainH10.ofSmoothCompact φM) := by
    rw [energyFormH1_hkChartDivMatrix_ofTestFunction I hdim p hB_tgt wW φ,
      domainH10_dirichletForm_ofSmoothCompact_eq_neg_integral I w φM]
    congr 1
    rw [setIntegral_eq_of_subset_of_compl_eq_zero hB_img_sub fun x hx ↦ by
      simp [hΔφM_zero_out x hx], setIntegral_riemannianVolume_eq_hkCoord hdim p hB_tgt]
    refine integral_congr_ae ?_
    filter_upwards [hwW_val, ae_restrict_mem B.isOpen.measurableSet] with ξ hξw hξB
    rw [hξw, Function.comp_apply]
    have hsrc := hkCoordFromEuc_mem_chart_source hdim (hB_tgt hξB)
    have hlap := hkChartVolumeDensity_mul_laplaceBeltrami_eq_divMatrixGradient hdim p hsrc
      ((φM.contMDiff.of_le (by simp)).contMDiffAt)
    rw [hkCoordToEuc_hkCoordFromEuc hdim (hB_tgt hξB)] at hlap
    have hdiv_eq : divMatrixGradient (hkChartDivMatrix I hdim p)
        ((φM : M → ℝ) ∘ hkCoordFromEuc I hdim p) ξ =
        divMatrixGradient (hkChartDivMatrix I hdim p) (φ : _ → ℝ) ξ := by
      simp only [divMatrixGradient_def]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hev2 : (fun y ↦ matrixBilinearForm (hkChartDivMatrix I hdim p y)
            (EuclideanSpace.basisFun (Fin (n + 1)) ℝ i)
            (∇ ((φM : M → ℝ) ∘ hkCoordFromEuc I hdim p) y)) =ᶠ[𝓝 ξ]
          (fun y ↦ matrixBilinearForm (hkChartDivMatrix I hdim p y)
            (EuclideanSpace.basisFun (Fin (n + 1)) ℝ i) (∇ (φ : _ → ℝ) y)) := by
        refine Filter.eventually_of_mem (B.isOpen.mem_nhds hξB) fun y hy ↦ ?_
        have hy_ev : ((φM : M → ℝ) ∘ hkCoordFromEuc I hdim p) =ᶠ[𝓝 y] (φ : _ → ℝ) :=
          Filter.eventuallyEq_of_mem (B.isOpen.mem_nhds hy) fun z hz ↦ hφM_apply z hz
        have hg_eq : ∇ ((φM : M → ℝ) ∘ hkCoordFromEuc I hdim p) y = ∇ (φ : _ → ℝ) y :=
          ext_inner_right ℝ fun v ↦ by
            rw [inner_gradient_left, inner_gradient_left, hy_ev.fderiv_eq]
        dsimp only; rw [hg_eq]
      exact hev2.lineDeriv_eq
    rw [← hdiv_eq, ← hlap, hkChartDensityCoord_apply]; ring
  have hmass : ∫ ξ in (B : Set _),
        (c * hkChartDensityCoord I hdim p ξ) * W1p.value wW ξ * φ ξ =
      c * ⟪DomainH10.toLpRestrict I Ω w,
        DomainH10.toLpRestrict I Ω (DomainH10.ofSmoothCompact φM)⟫_ℝ := by
    have hpull : ∫ ξ in (B : Set _),
          (c * hkChartDensityCoord I hdim p ξ) * W1p.value wW ξ * φ ξ =
        c * ∫ ξ in (B : Set _), hkChartDensityCoord I hdim p ξ * W1p.value wW ξ * φ ξ := by
      rw [← integral_const_mul]
      exact integral_congr_ae (Eventually.of_forall fun ξ ↦ by ring)
    rw [hpull, L2.inner_def]; congr 1
    have h1 : ∫ x in (Ω : Set M),
          ⟪DomainH10.toLpRestrict I Ω w x,
            DomainH10.toLpRestrict I Ω (DomainH10.ofSmoothCompact φM) x⟫_ℝ ∂riemannianVolume I M =
        ∫ x in (Ω : Set M), DomainH10.toLpRestrict I Ω w x * φM x ∂riemannianVolume I M := by
      refine integral_congr_ae ?_
      filter_upwards [DomainH10.toLpRestrict_ofSmoothCompact_ae_eq φM] with x hx
      rw [hx, RCLike.inner_apply, conj_trivial, mul_comm]
    rw [h1, setIntegral_eq_of_subset_of_compl_eq_zero hB_img_sub fun x hx ↦ by
      simp [hφM_zero_out x hx], setIntegral_riemannianVolume_eq_hkCoord hdim p hB_tgt]
    refine integral_congr_ae ?_
    filter_upwards [hwW_val, ae_restrict_mem B.isOpen.measurableSet] with ξ hξw hξB
    rw [hξw, Function.comp_apply, hφM_apply ξ hξB]; ring
  have hrhs_match : ∫ ξ in (B : Set _),
        (hkChartDensityCoord I hdim p ξ * f (hkCoordFromEuc I hdim p ξ)) *
          W1p.value (W1p.ofTestFunctionₗ volume B 2 φ) ξ =
      ∫ x in (Ω : Set M), f x * φM x ∂riemannianVolume I M := by
    rw [setIntegral_eq_of_subset_of_compl_eq_zero hB_img_sub fun x hx ↦ by
      simp [hφM_zero_out x hx], setIntegral_riemannianVolume_eq_hkCoord hdim p hB_tgt]
    refine integral_congr_ae ?_
    filter_upwards [W1p.value_ofTestFunctionₗ_ae (mu := volume) (Omega := B) (p := 2) φ,
      ae_restrict_mem B.isOpen.measurableSet] with ξ hξ hξB
    rw [hξ, hφM_apply ξ hξB]; ring
  rw [henergy_split, hprinc, hmass, hrhs_match]
  exact hweak φM

omit [T2Space M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] in
private lemma exists_chartBall_in_opens {n : ℕ} (hdim : Module.finrank ℝ E = n + 1)
    {Ω : Opens M} {p : M} (hpΩ : p ∈ (Ω : Set M)) :
    ∃ r > 0,
      Metric.closedBall (hkCoordToEuc I hdim p p) r ⊆ hkCoordTarget I hdim p ∧
      hkCoordFromEuc I hdim p '' Metric.closedBall (hkCoordToEuc I hdim p p) r ⊆ (Ω : Set M) := by
  have hp_src : p ∈ (chartAt H p).source := mem_chart_source H p
  have hξ₀_tgt : hkCoordToEuc I hdim p p ∈ hkCoordTarget I hdim p :=
    hkCoordToEuc_mem_hkCoordTarget hdim hp_src
  have hξ₀_Ω : hkCoordFromEuc I hdim p (hkCoordToEuc I hdim p p) ∈ (Ω : Set M) := by
    rwa [hkCoordFromEuc_hkCoordToEuc hdim hp_src]
  have hopen : IsOpen (hkCoordTarget I hdim p ∩ hkCoordFromEuc I hdim p ⁻¹' (Ω : Set M)) :=
    (contMDiffOn_hkCoordFromEuc hdim p).continuousOn.isOpen_inter_preimage
      (isOpen_hkCoordTarget hdim p) Ω.isOpen
  obtain ⟨r₀, hr₀, hball⟩ := Metric.isOpen_iff.mp hopen _ ⟨hξ₀_tgt, hξ₀_Ω⟩
  have hcb : Metric.closedBall (hkCoordToEuc I hdim p p) (r₀ / 2) ⊆
      hkCoordTarget I hdim p ∩ hkCoordFromEuc I hdim p ⁻¹' (Ω : Set M) :=
    (Metric.closedBall_subset_ball (half_lt_self hr₀)).trans hball
  refine ⟨r₀ / 2, half_pos hr₀, hcb.trans inter_subset_left, ?_⟩
  rintro _ ⟨ξ, hξ, rfl⟩; exact (hcb hξ).2

omit [I.Boundaryless] [T2Space M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] in
private lemma memLp_hkChart_coeff_and_rhs {n : ℕ} (hdim : Module.finrank ℝ E = n + 1)
    {Ω : Opens M} (p : M) (c : ℝ) {f : M → ℝ} (hf : ContMDiffOn I 𝓘(ℝ) ∞ f (Ω : Set M))
    {B : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
    (hB_cl_comp : IsCompact (closure (B : Set (EuclideanSpace ℝ (Fin (n + 1))))))
    (hcl_tgt : closure (B : Set (EuclideanSpace ℝ (Fin (n + 1)))) ⊆ hkCoordTarget I hdim p)
    (hcl_Ω : hkCoordFromEuc I hdim p '' closure (B : Set (EuclideanSpace ℝ (Fin (n + 1)))) ⊆
      (Ω : Set M)) :
    MemLp (fun ξ ↦ TauCeti.PDE.energyIntegrand (hkChartDivMatrix I hdim p ξ) 0
        (c * hkChartDensityCoord I hdim p ξ)) ⊤ (volume.restrict (B : Set _)) ∧
      MemLp (fun ξ ↦ hkChartDensityCoord I hdim p ξ * f (hkCoordFromEuc I hdim p ξ)) 2
        (volume.restrict (B : Set _)) := by
  have hcoeff : MemLp (fun ξ ↦ TauCeti.PDE.energyIntegrand (hkChartDivMatrix I hdim p ξ) 0
      (c * hkChartDensityCoord I hdim p ξ)) ⊤ (volume.restrict (B : Set _)) :=
    TauCeti.PDE.memLp_energyIntegrand_of_continuousOn hB_cl_comp
      (continuousOn_pi.mpr fun i ↦ continuousOn_pi.mpr fun j ↦
        ((contDiffOn_hkChartDivMatrix_entry hdim p i j).mono hcl_tgt).continuousOn)
      continuousOn_const
      (continuousOn_const.mul ((contDiffOn_hkChartDensityCoord hdim p).mono hcl_tgt).continuousOn)
  have hrhs_cont : ContinuousOn
      (fun ξ ↦ hkChartDensityCoord I hdim p ξ * f (hkCoordFromEuc I hdim p ξ))
      (closure (B : Set (EuclideanSpace ℝ (Fin (n + 1))))) :=
    ((contDiffOn_hkChartDensityCoord hdim p).mono hcl_tgt).continuousOn.mul
      (hf.continuousOn.comp ((contMDiffOn_hkCoordFromEuc hdim p).continuousOn.mono hcl_tgt)
        (fun ξ hξ ↦ hcl_Ω (mem_image_of_mem _ hξ)))
  obtain ⟨Mf, hMf⟩ := hB_cl_comp.exists_bound_of_continuousOn hrhs_cont
  have _ : IsFiniteMeasure (volume.restrict (B : Set (EuclideanSpace ℝ (Fin (n + 1))))) :=
    ⟨by simpa only [Measure.restrict_apply_univ] using
      (measure_mono subset_closure).trans_lt hB_cl_comp.measure_lt_top⟩
  refine ⟨hcoeff, MemLp.of_bound
    ((hrhs_cont.mono subset_closure).aestronglyMeasurable B.isOpen.measurableSet) Mf ?_⟩
  filter_upwards [ae_restrict_mem B.isOpen.measurableSet] with ξ hξ
  exact hMf ξ (subset_closure hξ)

private lemma w1p0_weak_eq_of_domainH10 {n : ℕ} (hdim : Module.finrank ℝ E = n + 1)
    {Ω : Opens M} (w : DomainH10 I Ω) (c : ℝ) {f : M → ℝ}
    (hf : ContMDiffOn I 𝓘(ℝ) ∞ f (Ω : Set M)) (p : M)
    {B : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
    (hB_cl_comp : IsCompact (closure (B : Set (EuclideanSpace ℝ (Fin (n + 1))))))
    (hcl_tgt : closure (B : Set (EuclideanSpace ℝ (Fin (n + 1)))) ⊆ hkCoordTarget I hdim p)
    (hcl_Ω : hkCoordFromEuc I hdim p '' closure (B : Set (EuclideanSpace ℝ (Fin (n + 1)))) ⊆
      (Ω : Set M))
    (wW : W1p volume B 2)
    (hwW_val : W1p.value wW =ᵐ[volume.restrict (B : Set _)]
      ((DomainH10.toLpRestrict I Ω w : M → ℝ) ∘ hkCoordFromEuc I hdim p))
    (hweak : ∀ v : DomainSmoothCompact I Ω,
      DomainH10.dirichletForm w (DomainH10.ofSmoothCompact v) +
        c * ⟪DomainH10.toLpRestrict I Ω w,
          DomainH10.toLpRestrict I Ω (DomainH10.ofSmoothCompact v)⟫_ℝ =
        ∫ x in (Ω : Set M), f x * v x ∂riemannianVolume I M)
    (v : W1p0 volume B 2) :
    energyFormH1 (hkChartDivMatrix I hdim p) 0 (fun ξ ↦ c * hkChartDensityCoord I hdim p ξ) wW
        (v : W1p volume B 2) =
      ∫ ξ in (B : Set _),
        (hkChartDensityCoord I hdim p ξ * f (hkCoordFromEuc I hdim p ξ)) *
          W1p.value (v : W1p volume B 2) ξ := by
  obtain ⟨hcoeff, hrhs_memLp⟩ :=
    memLp_hkChart_coeff_and_rhs I hdim p c hf hB_cl_comp hcl_tgt hcl_Ω
  exact w1p0_weak_eq_of_testFunction hcoeff hrhs_memLp wW (fun φ ↦
    local_weak_eq_ofTestFunction_of_domainH10 I hdim w c p hB_cl_comp hcl_tgt
      ((image_mono subset_closure).trans hcl_Ω) wW hwW_val hweak φ) v

/-- **Interior `C^∞` elliptic regularity for `DomainH10` weak solutions**:
if `w ∈ DomainH10 I Ω` solves `D_Ω(w, v) + c ⟪w, v⟫_{L²(Ω)} = ∫_Ω f v` for all test functions
`v ∈ DomainSmoothCompact I Ω` with `f` smooth on `Ω`, then `w` agrees a.e. on `Ω` with a `C^∞`
function `g` satisfying `-Δ g + c g = f` pointwise on `Ω`. -/
theorem exists_contMDiffOn_top_of_domainH10_weak_eq {n : ℕ}
    (hdim : Module.finrank ℝ E = n + 1) {Ω : Opens M} (w : DomainH10 I Ω) (c : ℝ)
    {f : M → ℝ} (hf : ContMDiffOn I 𝓘(ℝ) ∞ f (Ω : Set M))
    (hweak : ∀ v : DomainSmoothCompact I Ω,
      DomainH10.dirichletForm w (DomainH10.ofSmoothCompact v) +
        c * ⟪DomainH10.toLpRestrict I Ω w,
          DomainH10.toLpRestrict I Ω (DomainH10.ofSmoothCompact v)⟫_ℝ =
        ∫ x in (Ω : Set M), f x * v x ∂riemannianVolume I M) :
    ∃ g : M → ℝ,
      ContMDiffOn I 𝓘(ℝ) ∞ g (Ω : Set M) ∧
      (DomainH10.toLpRestrict I Ω w : M → ℝ) =ᵐ[(riemannianVolume I M).restrict (Ω : Set M)] g ∧
      ∀ x ∈ (Ω : Set M), -laplaceBeltrami I g x + c * g x = f x := by
  refine exists_contMDiffOn_top_of_local_weak_laplace_eq hdim
    (DomainH10.toLpRestrict I Ω w : M → ℝ) f hf c fun p hpΩ ↦ ?_
  obtain ⟨r, hr, hcl_tgt, hcl_Ω⟩ := exists_chartBall_in_opens I hdim hpΩ
  have hB_tgt_e : Metric.closedBall (hkCoordToEuc I hdim p p) r ⊆
      (hkCoordModelEquiv hdim).symm ⁻¹' (extChartAt I p).target := fun y hy ↦
    (mem_hkCoordTarget_iff hdim p y).mp (hcl_tgt hy)
  have hB_Ω_e : ∀ y ∈ Metric.closedBall (hkCoordToEuc I hdim p p) r,
      (extChartAt I p).symm ((hkCoordModelEquiv hdim).symm y) ∈ (Ω : Set M) := fun y hy ↦ by
    simpa only [hkCoordFromEuc_apply] using hcl_Ω (mem_image_of_mem _ hy)
  obtain ⟨wW, hwW_val, _⟩ :=
    DomainH10.exists_w1p_on_chartBall w p (hkCoordModelEquiv hdim) hr hB_tgt_e hB_Ω_e
  have hwW_val' : W1p.value wW =ᵐ[volume.restrict (Metric.ball (hkCoordToEuc I hdim p p) r)]
      ((DomainH10.toLpRestrict I Ω w : M → ℝ) ∘ hkCoordFromEuc I hdim p) := by
    filter_upwards [hwW_val] with ξ hξ
    simpa only [Function.comp_apply, hkCoordFromEuc_apply] using hξ
  have hB_cl : closure (Metric.ball (hkCoordToEuc I hdim p p) r) =
      Metric.closedBall (hkCoordToEuc I hdim p p) r := closure_ball _ hr.ne'
  refine ⟨r, hr, hcl_tgt, hcl_Ω, wW, hwW_val', fun v ↦
    w1p0_weak_eq_of_domainH10 I hdim w c hf p
      (hB_cl.symm ▸ isCompact_closedBall _ r) (hB_cl.symm ▸ hcl_tgt) (hB_cl.symm ▸ hcl_Ω)
      wW hwW_val' hweak v⟩

/-- **Smooth Dirichlet eigenbasis on precompact domains**: extends
`exists_dirichlet_eigenbasis_of_isCompact_closure` with smooth eigenfunction representatives
`φ k ∈ C^∞(Ω)` agreeing a.e. with `b k` and solving `-Δ (φ k) = eig k * φ k` pointwise on `Ω`. -/
theorem exists_smooth_dirichlet_eigenbasis_of_isCompact_closure
    (hdim : 1 ≤ Module.finrank ℝ E) (Ω : Opens M) (hne : (Ω : Set M).Nonempty)
    (hΩ : IsCompact (closure (Ω : Set M))) :
    ∃ (b : HilbertBasis ℕ ℝ (Lp ℝ 2 ((riemannianVolume I M).restrict (Ω : Set M))))
      (eig : ℕ → ℝ) (u : ℕ → DomainH10 I Ω) (φ : ℕ → M → ℝ),
      Monotone eig ∧
      (∀ k, 0 ≤ eig k) ∧
      Tendsto eig atTop atTop ∧
      (∀ k, DomainH10.toLpRestrict I Ω (u k) = b k) ∧
      (∀ k (v : DomainH10 I Ω),
        DomainH10.dirichletForm (u k) v = eig k * ⟪b k, DomainH10.toLpRestrict I Ω v⟫_ℝ) ∧
      (∀ k {lam : ℝ} (hlam : 0 < lam),
        dirichletResolventL2 I Ω hlam (b k) = (eig k + lam)⁻¹ • b k) ∧
      (∀ k, ContMDiffOn I 𝓘(ℝ) ∞ (φ k) (Ω : Set M)) ∧
      (∀ k, (b k : M → ℝ) =ᵐ[(riemannianVolume I M).restrict (Ω : Set M)] φ k) ∧
      (∀ k, ∀ x ∈ (Ω : Set M), -laplaceBeltrami I (φ k) x = eig k * φ k x) := by
  obtain ⟨n, hdim'⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hdim)
  obtain ⟨b, eig, u, hmono, hnn, htend, hJu, heig_eq, hres⟩ :=
    exists_dirichlet_eigenbasis_of_isCompact_closure I hdim Ω hne hΩ
  have hex : ∀ k : ℕ, ∃ g : M → ℝ,
      ContMDiffOn I 𝓘(ℝ) ∞ g (Ω : Set M) ∧
      (b k : M → ℝ) =ᵐ[(riemannianVolume I M).restrict (Ω : Set M)] g ∧
      ∀ x ∈ (Ω : Set M), -laplaceBeltrami I g x = eig k * g x := fun k ↦ by
    obtain ⟨g, hg_sm, hg_ae, hg_pde⟩ :=
      exists_contMDiffOn_top_of_domainH10_weak_eq I hdim' (u k) (-eig k)
        (f := fun _ ↦ (0 : ℝ)) contMDiffOn_const fun v ↦ by
          rw [heig_eq k (DomainH10.ofSmoothCompact v), hJu k]
          simp only [zero_mul, integral_zero]; ring
    refine ⟨g, hg_sm, ?_, fun x hx ↦ by linarith [hg_pde x hx]⟩
    rwa [hJu k] at hg_ae
  choose φ hφ_sm hφ_ae hφ_pde using hex
  exact ⟨b, eig, u, φ, hmono, hnn, htend, hJu, heig_eq, hres, hφ_sm, hφ_ae, hφ_pde⟩

/-- **Smooth Dirichlet resolvent of `1`**: for every precompact open domain `Ω` and `λ > 0`,
`(L_Ω + λ)⁻¹ 1` has a `C^∞(Ω)` representative `w` solving `-Δ w + λ w = 1` pointwise on `Ω` with
`0 ≤ w ≤ 1 / λ` everywhere on `Ω`. -/
theorem exists_smooth_dirichletResolvent_one
    (hdim : 1 ≤ Module.finrank ℝ E) (Ω : Opens M) (hΩ : IsCompact (closure (Ω : Set M)))
    {lam : ℝ} (hlam : 0 < lam) :
    ∃ w : M → ℝ,
      ContMDiffOn I 𝓘(ℝ) ∞ w (Ω : Set M) ∧
      (dirichletResolventL2 I Ω hlam (oneLpOpens I Ω hΩ) : M → ℝ)
        =ᵐ[(riemannianVolume I M).restrict (Ω : Set M)] w ∧
      (∀ x ∈ (Ω : Set M), -laplaceBeltrami I w x + lam * w x = 1) ∧
      (∀ x ∈ (Ω : Set M), 0 ≤ w x ∧ lam * w x ≤ 1) := by
  obtain ⟨n, hdim'⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hdim)
  let wH := dirichletResolventH10 I Ω hlam (oneLpOpens I Ω hΩ)
  obtain ⟨w, hw_sm, hw_ae, hw_pde⟩ :=
    exists_contMDiffOn_top_of_domainH10_weak_eq I hdim' wH lam
      (f := fun _ ↦ (1 : ℝ)) contMDiffOn_const fun v ↦ by
        have h1 := dirichletForm_add_mul_massForm_dirichletResolventH10 I Ω hlam
          (oneLpOpens I Ω hΩ) (DomainH10.ofSmoothCompact v)
        rw [DomainH10.massForm_apply, ← DomainH10.inner_toLpRestrict] at h1
        rw [h1, L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [oneLpOpens_ae_eq I Ω hΩ,
          DomainH10.toLpRestrict_ofSmoothCompact_ae_eq v] with x h1x hvx
        rw [h1x, hvx, RCLike.inner_apply, conj_trivial, mul_one, one_mul]
  have hw_ae' : (dirichletResolventL2 I Ω hlam (oneLpOpens I Ω hΩ) : M → ℝ)
      =ᵐ[(riemannianVolume I M).restrict (Ω : Set M)] w := by rwa [dirichletResolventL2_apply]
  have hbd_ae := mul_dirichletResolventL2_one_le_one I Ω hΩ hlam
  have h0_ae : (fun _ : M ↦ (0 : ℝ)) ≤ᵐ[(riemannianVolume I M).restrict (Ω : Set M)] w := by
    filter_upwards [hw_ae', hbd_ae] with x hxw hb; rw [hxw] at hb; nlinarith [hb.1]
  have h1_ae : (fun x ↦ lam * w x) ≤ᵐ[(riemannianVolume I M).restrict (Ω : Set M)]
      fun _ ↦ (1 : ℝ) := by
    filter_upwards [hw_ae', hbd_ae] with x hxw hb; rw [hxw] at hb; exact hb.2
  exact ⟨w, hw_sm, hw_ae', hw_pde, fun x hx ↦
    ⟨le_of_ae_le_on_open I continuousOn_const hw_sm.continuousOn h0_ae x hx,
      le_of_ae_le_on_open I (continuousOn_const.mul hw_sm.continuousOn) continuousOn_const h1_ae
        x hx⟩⟩

end EllipticBridge

/-! ### Section 2: Bounded Spectral Multiplier Helpers on a Hilbert Basis -/

section SpectralDiag

private def lpInftyOfBdd (m : ℕ → ℝ) {M : ℝ} (hm : ∀ k, |m k| ≤ M) : lp (fun _ : ℕ ↦ ℝ) ⊤ :=
  ⟨m, memℓp_infty_iff.mpr ⟨M, by rintro _ ⟨k, rfl⟩; simpa only [Real.norm_eq_abs] using hm k⟩⟩

private lemma lpInftyOfBdd_apply (m : ℕ → ℝ) {M : ℝ} (hm : ∀ k, |m k| ≤ M) (k : ℕ) :
    lpInftyOfBdd m hm k = m k := rfl

private lemma norm_lpInftyOfBdd_le (m : ℕ → ℝ) {M : ℝ} (hM : 0 ≤ M) (hm : ∀ k, |m k| ≤ M) :
    ‖lpInftyOfBdd m hm‖ ≤ M :=
  lp.norm_le_of_forall_le hM fun k ↦ by
    simpa only [lpInftyOfBdd_apply, Real.norm_eq_abs] using hm k

private lemma inner_basis_diagonal {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (b : HilbertBasis ℕ ℝ H) (m : lp (fun _ : ℕ ↦ ℝ) ⊤) (f : H) (k : ℕ) :
    ⟪b k, b.diagonal m f⟫_ℝ = m k * ⟪b k, f⟫_ℝ := by
  rw [← b.repr_apply_apply, b.repr_diagonal, b.repr_apply_apply]

private lemma eq_of_forall_inner_basis_eq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (b : HilbertBasis ℕ ℝ H) {f g : H}
    (h : ∀ k, ⟪b k, f⟫_ℝ = ⟪b k, g⟫_ℝ) : f = g := by
  apply b.repr.injective; ext k; rw [b.repr_apply_apply, b.repr_apply_apply, h k]

end SpectralDiag

/-! ### Section 3: Spectral `L²(Ω)` Dirichlet Heat Semigroup and Euler Exponential Formula -/

section HeatSemigroup

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
  [ChartedSpace H M] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

private def chosenBasis (hdim : 1 ≤ Module.finrank ℝ E) (Ω : Opens M)
    (hne : (Ω : Set M).Nonempty) (hΩ : IsCompact (closure (Ω : Set M))) :
    HilbertBasis ℕ ℝ (Lp ℝ 2 ((riemannianVolume I M).restrict (Ω : Set M))) :=
  (exists_dirichlet_eigenbasis_of_isCompact_closure I hdim Ω hne hΩ).choose

private def chosenEig (hdim : 1 ≤ Module.finrank ℝ E) (Ω : Opens M)
    (hne : (Ω : Set M).Nonempty) (hΩ : IsCompact (closure (Ω : Set M))) : ℕ → ℝ :=
  (exists_dirichlet_eigenbasis_of_isCompact_closure I hdim Ω hne hΩ).choose_spec.choose

private lemma chosenEig_nonneg (hdim : 1 ≤ Module.finrank ℝ E) (Ω : Opens M)
    (hne : (Ω : Set M).Nonempty) (hΩ : IsCompact (closure (Ω : Set M))) (k : ℕ) :
    0 ≤ chosenEig I hdim Ω hne hΩ k :=
  (exists_dirichlet_eigenbasis_of_isCompact_closure I hdim Ω hne
    hΩ).choose_spec.choose_spec.choose_spec.2.1 k

private lemma chosenRes_eq (hdim : 1 ≤ Module.finrank ℝ E) (Ω : Opens M)
    (hne : (Ω : Set M).Nonempty) (hΩ : IsCompact (closure (Ω : Set M))) (k : ℕ)
    {lam : ℝ} (hlam : 0 < lam) :
    dirichletResolventL2 I Ω hlam (chosenBasis I hdim Ω hne hΩ k) =
      (chosenEig I hdim Ω hne hΩ k + lam)⁻¹ • chosenBasis I hdim Ω hne hΩ k :=
  (exists_dirichlet_eigenbasis_of_isCompact_closure I hdim Ω hne
    hΩ).choose_spec.choose_spec.choose_spec.2.2.2.2.2 k hlam

private lemma abs_exp_neg_mul_max_le_one {x : ℝ} (hx : 0 ≤ x) (t : ℝ) :
    |Real.exp (-x * max t 0)| ≤ 1 := by
  rw [abs_of_pos (Real.exp_pos _)]
  exact Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hx) (le_max_right t 0))

/-- **Spectral `L²(Ω)` Dirichlet heat semigroup** `P_t^Ω` on a nonempty precompact open domain
`Ω : Opens M`, defined by spectral multiplication by `exp (-eig_k * max t 0)` on a Dirichlet
eigenbasis (and shown below via the Euler exponential formula to be independent of the eigenbasis
choice). -/
def dirichletHeatSemigroup (hdim : 1 ≤ Module.finrank ℝ E) (Ω : Opens M)
    (hne : (Ω : Set M).Nonempty) (hΩ : IsCompact (closure (Ω : Set M))) (t : ℝ) :
    Lp ℝ 2 ((riemannianVolume I M).restrict (Ω : Set M)) →L[ℝ]
      Lp ℝ 2 ((riemannianVolume I M).restrict (Ω : Set M)) :=
  (chosenBasis I hdim Ω hne hΩ).diagonal <|
    lpInftyOfBdd (fun k ↦ Real.exp (-chosenEig I hdim Ω hne hΩ k * max t 0))
      fun k ↦ abs_exp_neg_mul_max_le_one (chosenEig_nonneg I hdim Ω hne hΩ k) t

/-- At `t = 0`, `dirichletHeatSemigroup` is the identity operator. -/
@[simp] theorem dirichletHeatSemigroup_zero (hdim : 1 ≤ Module.finrank ℝ E) (Ω : Opens M)
    (hne : (Ω : Set M).Nonempty) (hΩ : IsCompact (closure (Ω : Set M))) :
    dirichletHeatSemigroup I hdim Ω hne hΩ 0 = ContinuousLinearMap.id ℝ _ := by
  refine ContinuousLinearMap.ext fun f ↦
    eq_of_forall_inner_basis_eq (chosenBasis I hdim Ω hne hΩ) fun k ↦ ?_
  rw [dirichletHeatSemigroup, inner_basis_diagonal, lpInftyOfBdd_apply]; simp

/-- Self-adjointness of the Dirichlet heat semigroup `P_t^Ω` in `L²(Ω)`. -/
theorem dirichletHeatSemigroup_symm (hdim : 1 ≤ Module.finrank ℝ E) (Ω : Opens M)
    (hne : (Ω : Set M).Nonempty) (hΩ : IsCompact (closure (Ω : Set M))) (t : ℝ)
    (f g : Lp ℝ 2 ((riemannianVolume I M).restrict (Ω : Set M))) :
    ⟪dirichletHeatSemigroup I hdim Ω hne hΩ t f, g⟫_ℝ =
      ⟪f, dirichletHeatSemigroup I hdim Ω hne hΩ t g⟫_ℝ :=
  (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
    ((chosenBasis I hdim Ω hne hΩ).isSelfAdjoint_diagonal
      (lp.ext <| funext fun _ ↦ by simp))) f g

/-- Semigroup property `P_{s + t}^Ω f = P_s^Ω (P_t^Ω f)` for `s, t ≥ 0`. -/
theorem dirichletHeatSemigroup_add (hdim : 1 ≤ Module.finrank ℝ E) (Ω : Opens M)
    (hne : (Ω : Set M).Nonempty) (hΩ : IsCompact (closure (Ω : Set M)))
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    (f : Lp ℝ 2 ((riemannianVolume I M).restrict (Ω : Set M))) :
    dirichletHeatSemigroup I hdim Ω hne hΩ (s + t) f =
      dirichletHeatSemigroup I hdim Ω hne hΩ s (dirichletHeatSemigroup I hdim Ω hne hΩ t f) := by
  refine eq_of_forall_inner_basis_eq (chosenBasis I hdim Ω hne hΩ) fun k ↦ ?_
  simp only [dirichletHeatSemigroup, inner_basis_diagonal, lpInftyOfBdd_apply, max_eq_left hs,
    max_eq_left ht, max_eq_left (add_nonneg hs ht), mul_add, Real.exp_add, mul_assoc]

/-- Contraction bound `‖P_t^Ω‖ ≤ 1` in `L²(Ω)`. -/
theorem norm_dirichletHeatSemigroup_le_one (hdim : 1 ≤ Module.finrank ℝ E) (Ω : Opens M)
    (hne : (Ω : Set M).Nonempty) (hΩ : IsCompact (closure (Ω : Set M))) (t : ℝ) :
    ‖dirichletHeatSemigroup I hdim Ω hne hΩ t‖ ≤ 1 := by
  rw [dirichletHeatSemigroup, HilbertBasis.norm_diagonal]
  exact norm_lpInftyOfBdd_le _ zero_le_one _

/-- Strong continuity of `P_t^Ω` at `t = 0⁺`: `P_t^Ω f → f` in `L²(Ω)` as `t → 0⁺`. -/
theorem tendsto_dirichletHeatSemigroup_zero (hdim : 1 ≤ Module.finrank ℝ E) (Ω : Opens M)
    (hne : (Ω : Set M).Nonempty) (hΩ : IsCompact (closure (Ω : Set M)))
    (f : Lp ℝ 2 ((riemannianVolume I M).restrict (Ω : Set M))) :
    Tendsto (fun t ↦ dirichletHeatSemigroup I hdim Ω hne hΩ t f) (𝓝[≥] 0) (𝓝 f) := by
  have h1 : Tendsto (fun t ↦ dirichletHeatSemigroup I hdim Ω hne hΩ t f) (𝓝[≥] 0)
      (𝓝 (dirichletHeatSemigroup I hdim Ω hne hΩ 0 f)) :=
    (chosenBasis I hdim Ω hne hΩ).tendsto_diagonal_apply
      (Eventually.of_forall fun t ↦ norm_lpInftyOfBdd_le _ zero_le_one _)
      (fun _ ↦
        ((Real.continuous_exp.comp
          (continuous_const.mul (continuous_id.max continuous_const))).continuousAt.tendsto
          ).mono_left nhdsWithin_le_nhds) f
  simpa only [dirichletHeatSemigroup_zero, ContinuousLinearMap.id_apply] using h1

private lemma tendsto_euler_scalar (x : ℝ) :
    Tendsto (fun m : ℕ ↦ ((1 + x / ((m : ℝ) + 1))⁻¹) ^ (m + 1)) atTop (𝓝 (Real.exp (-x))) := by
  have h2 := ((Real.tendsto_one_add_div_pow_exp x).comp (tendsto_add_atTop_nat 1)).inv₀
    (Real.exp_pos x).ne'
  rw [← Real.exp_neg] at h2
  exact h2.congr fun m ↦ by simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one, inv_pow]

omit [I.Boundaryless] [T2Space M] in
private lemma euler_step_eigen {Ω : Opens M} {t ev : ℝ} (ht : 0 < t) (hev : 0 ≤ ev) (m : ℕ)
    {v : Lp ℝ 2 ((riemannianVolume I M).restrict (Ω : Set M))}
    (hv : ∀ {lam : ℝ} (hlam : 0 < lam), dirichletResolventL2 I Ω hlam v = (ev + lam)⁻¹ • v) :
    let lam : ℝ := ((m : ℝ) + 1) / t
    (lam • dirichletResolventL2 I Ω (by positivity : 0 < lam)) v =
      (1 + ev * t / ((m : ℝ) + 1))⁻¹ • v := by
  intro lam; have hlam : 0 < lam := by positivity
  rw [FunLike.coe_smul, Pi.smul_apply, hv hlam, smul_smul]; congr 1
  have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hpos : 0 < ev + lam := by linarith
  have hden : 0 < 1 + ev * t / ((m : ℝ) + 1) := by
    linarith [div_nonneg (mul_nonneg hev ht.le) hm1.le]
  dsimp only [lam] at hpos ⊢; field_simp [ht.ne', hm1.ne', hpos.ne', hden.ne']; ring

/-- **Euler exponential formula**: for `t > 0` and every `f ∈ L²(Ω)`,
`(((m + 1) / t) R_{(m + 1) / t}^Ω)^{m + 1} f → P_t^Ω f` in `L²(Ω)` as `m → ∞`. -/
theorem tendsto_eulerResolvent_dirichletHeatSemigroup (hdim : 1 ≤ Module.finrank ℝ E) (Ω : Opens M)
    (hne : (Ω : Set M).Nonempty) (hΩ : IsCompact (closure (Ω : Set M)))
    {t : ℝ} (ht : 0 < t) (f : Lp ℝ 2 ((riemannianVolume I M).restrict (Ω : Set M))) :
    Tendsto
      (fun m : ℕ ↦
        ((((m + 1 : ℝ) / t) •
          dirichletResolventL2 I Ω (by positivity : 0 < (m + 1 : ℝ) / t))^[m + 1]) f)
      atTop (𝓝 (dirichletHeatSemigroup I hdim Ω hne hΩ t f)) := by
  let b := chosenBasis I hdim Ω hne hΩ
  let eig := chosenEig I hdim Ω hne hΩ
  have hmul : ∀ m : ℕ, ∀ k, |((1 + eig k * t / ((m : ℝ) + 1))⁻¹) ^ (m + 1)| ≤ 1 := fun m k ↦ by
    have hge : 1 ≤ 1 + eig k * t / ((m : ℝ) + 1) := by
      have : 0 ≤ eig k * t / ((m : ℝ) + 1) :=
        div_nonneg (mul_nonneg (chosenEig_nonneg I hdim Ω hne hΩ k) ht.le) (by positivity)
      linarith
    have hinv_nn : 0 ≤ (1 + eig k * t / ((m : ℝ) + 1))⁻¹ := inv_nonneg.mpr (by linarith)
    rw [abs_of_nonneg (pow_nonneg hinv_nn _)]
    exact pow_le_one₀ hinv_nn (inv_le_one_of_one_le₀ hge)
  let mSeq : ℕ → lp (fun _ : ℕ ↦ ℝ) ⊤ := fun m ↦
    lpInftyOfBdd (fun k ↦ ((1 + eig k * t / ((m : ℝ) + 1))⁻¹) ^ (m + 1)) (hmul m)
  have hiter_eq : ∀ m : ℕ,
      ((((m + 1 : ℝ) / t) •
        dirichletResolventL2 I Ω (by positivity : 0 < (m + 1 : ℝ) / t))^[m + 1]) f =
        b.diagonal (mSeq m) f := fun m ↦ by
    let lam : ℝ := ((m : ℝ) + 1) / t
    have hlam : 0 < lam := by positivity
    let A := lam • dirichletResolventL2 I Ω hlam
    have hA_symm : ∀ x y, ⟪A x, y⟫_ℝ = ⟪x, A y⟫_ℝ := fun x y ↦ by
      simp only [A, FunLike.coe_smul, Pi.smul_apply, real_inner_smul_left,
        real_inner_smul_right, dirichletResolventL2_symm]
    have hA_bk : ∀ k, A (b k) = (1 + eig k * t / ((m : ℝ) + 1))⁻¹ • b k := fun k ↦
      euler_step_eigen I ht (chosenEig_nonneg I hdim Ω hne hΩ k) m
        (fun hlam' ↦ chosenRes_eq I hdim Ω hne hΩ k hlam')
    have hiter_inner : ∀ (j k : ℕ),
        ⟪b k, (A^[j]) f⟫_ℝ = ((1 + eig k * t / ((m : ℝ) + 1))⁻¹) ^ j * ⟪b k, f⟫_ℝ := by
      intro j; induction j with
      | zero => intro k; simp
      | succ j ih =>
        intro k
        rw [Function.iterate_succ_apply', ← hA_symm, hA_bk k, real_inner_smul_left, ih k, pow_succ']
        ring
    refine eq_of_forall_inner_basis_eq b fun k ↦ ?_
    rw [inner_basis_diagonal, lpInftyOfBdd_apply]; exact hiter_inner (m + 1) k
  simp_rw [hiter_eq]
  exact b.tendsto_diagonal_apply
    (Eventually.of_forall fun m ↦ norm_lpInftyOfBdd_le _ zero_le_one (hmul m))
    (fun k ↦ by
      change Tendsto (fun m : ℕ ↦ ((1 + eig k * t / ((m : ℝ) + 1))⁻¹) ^ (m + 1)) atTop
        (𝓝 (Real.exp (-eig k * max t 0)))
      rw [max_eq_left ht.le, neg_mul]; exact tendsto_euler_scalar (eig k * t)) f

/-- **Eigenbasis action and independence**: for ANY Dirichlet eigenbasis `(b, eig)` of `Ω` and any
`t ≥ 0`, `P_t^Ω (b k) = exp (-eig k * t) • b k`. -/
theorem dirichletHeatSemigroup_apply_eigenbasis (hdim : 1 ≤ Module.finrank ℝ E) (Ω : Opens M)
    (hne : (Ω : Set M).Nonempty) (hΩ : IsCompact (closure (Ω : Set M)))
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 ((riemannianVolume I M).restrict (Ω : Set M))))
    (eig : ℕ → ℝ) (heig_nn : ∀ k, 0 ≤ eig k)
    (hres : ∀ k {lam : ℝ} (hlam : 0 < lam),
      dirichletResolventL2 I Ω hlam (b k) = (eig k + lam)⁻¹ • b k)
    {t : ℝ} (ht : 0 ≤ t) (k : ℕ) :
    dirichletHeatSemigroup I hdim Ω hne hΩ t (b k) = Real.exp (-eig k * t) • b k := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · simp
  · have h1 := tendsto_eulerResolvent_dirichletHeatSemigroup I hdim Ω hne hΩ ht_pos (b k)
    have hiter : ∀ m : ℕ,
        ((((m + 1 : ℝ) / t) •
          dirichletResolventL2 I Ω (by positivity : 0 < (m + 1 : ℝ) / t))^[m + 1]) (b k) =
          ((1 + eig k * t / ((m : ℝ) + 1))⁻¹) ^ (m + 1) • b k := fun m ↦ by
      let lam : ℝ := ((m : ℝ) + 1) / t
      let A := lam • dirichletResolventL2 I Ω (by positivity : 0 < lam)
      have hA_bk : A (b k) = (1 + eig k * t / ((m : ℝ) + 1))⁻¹ • b k :=
        euler_step_eigen I ht_pos (heig_nn k) m (hres k)
      have hpow : ∀ j : ℕ, (A^[j]) (b k) = ((1 + eig k * t / ((m : ℝ) + 1))⁻¹) ^ j • b k := by
        intro j; induction j with
        | zero => simp
        | succ j ih =>
          rw [Function.iterate_succ_apply', ih, map_smul, hA_bk, smul_smul, pow_succ]
      exact hpow (m + 1)
    have h2 : Tendsto
        (fun m : ℕ ↦
          ((((m + 1 : ℝ) / t) •
            dirichletResolventL2 I Ω (by positivity : 0 < (m + 1 : ℝ) / t))^[m + 1]) (b k))
        atTop (𝓝 (Real.exp (-eig k * t) • b k)) := by
      simp_rw [hiter]
      have hsc := tendsto_euler_scalar (eig k * t)
      rw [← neg_mul] at hsc
      exact hsc.smul_const (b k)
    exact tendsto_nhds_unique h1 h2

/-- Spectral coefficient identity `⟪b k, P_t^Ω f⟫ = exp (-eig k * t) * ⟪b k, f⟫` for any Dirichlet
eigenbasis `(b, eig)` and `t ≥ 0`. -/
theorem inner_eigenbasis_dirichletHeatSemigroup (hdim : 1 ≤ Module.finrank ℝ E) (Ω : Opens M)
    (hne : (Ω : Set M).Nonempty) (hΩ : IsCompact (closure (Ω : Set M)))
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 ((riemannianVolume I M).restrict (Ω : Set M))))
    (eig : ℕ → ℝ) (heig_nn : ∀ k, 0 ≤ eig k)
    (hres : ∀ k {lam : ℝ} (hlam : 0 < lam),
      dirichletResolventL2 I Ω hlam (b k) = (eig k + lam)⁻¹ • b k)
    {t : ℝ} (ht : 0 ≤ t) (f : Lp ℝ 2 ((riemannianVolume I M).restrict (Ω : Set M))) (k : ℕ) :
    ⟪b k, dirichletHeatSemigroup I hdim Ω hne hΩ t f⟫_ℝ =
      Real.exp (-eig k * t) * ⟪b k, f⟫_ℝ := by
  rw [← dirichletHeatSemigroup_symm,
    dirichletHeatSemigroup_apply_eigenbasis I hdim Ω hne hΩ b eig heig_nn hres ht k,
    real_inner_smul_left]

/-! ### Section 4: Order Preservation, Sub-Markovianity, Domain Monotonicity,
  and Laplace Transform -/

private lemma ae_le_of_tendsto_Lp {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {u : ℕ → Lp ℝ 2 μ} {v : Lp ℝ 2 μ} (hu : Tendsto u atTop (𝓝 v))
    {c : α → ℝ} (hbd : ∀ m, ∀ᵐ x ∂μ, c x ≤ u m x) :
    ∀ᵐ x ∂μ, c x ≤ v x := by
  obtain ⟨ns, _, hns⟩ := (tendstoInMeasure_of_tendsto_Lp hu).exists_seq_tendsto_ae
  have hall : ∀ᵐ x ∂μ, ∀ i, c x ≤ u (ns i) x := ae_all_iff.mpr fun i ↦ hbd (ns i)
  filter_upwards [hns, hall] with x hx hle
  exact ge_of_tendsto' hx hle

omit [I.Boundaryless] [T2Space M] in
private lemma smul_dirichletResolventL2_nonneg (Ω : Opens M) {lam : ℝ} (hlam : 0 < lam)
    {f : Lp ℝ 2 ((riemannianVolume I M).restrict (Ω : Set M))}
    (hf : 0 ≤ᵐ[(riemannianVolume I M).restrict (Ω : Set M)] (f : M → ℝ)) :
    0 ≤ᵐ[(riemannianVolume I M).restrict (Ω : Set M)]
      ((lam • dirichletResolventL2 I Ω hlam) f : M → ℝ) := by
  have hr := dirichletResolventL2_nonneg I Ω hlam hf
  filter_upwards [Lp.coeFn_smul lam (dirichletResolventL2 I Ω hlam f), hr] with x hx h0
  change 0 ≤ (lam • dirichletResolventL2 I Ω hlam f : Lp ℝ 2 _) x
  rw [hx, Pi.smul_apply, smul_eq_mul]; exact mul_nonneg hlam.le h0

/-- **Positivity** of the Dirichlet heat semigroup: `f ≥ 0` a.e. implies `P_t^Ω f ≥ 0` a.e. for
`t ≥ 0`. -/
theorem dirichletHeatSemigroup_nonneg (hdim : 1 ≤ Module.finrank ℝ E) (Ω : Opens M)
    (hne : (Ω : Set M).Nonempty) (hΩ : IsCompact (closure (Ω : Set M)))
    {t : ℝ} (ht : 0 ≤ t) {f : Lp ℝ 2 ((riemannianVolume I M).restrict (Ω : Set M))}
    (hf : 0 ≤ᵐ[(riemannianVolume I M).restrict (Ω : Set M)] (f : M → ℝ)) :
    0 ≤ᵐ[(riemannianVolume I M).restrict (Ω : Set M)]
      (dirichletHeatSemigroup I hdim Ω hne hΩ t f : M → ℝ) := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · simpa only [dirichletHeatSemigroup_zero, ContinuousLinearMap.id_apply] using hf
  · refine ae_le_of_tendsto_Lp
      (tendsto_eulerResolvent_dirichletHeatSemigroup I hdim Ω hne hΩ ht_pos f) fun m ↦ ?_
    let lam : ℝ := ((m : ℝ) + 1) / t
    have hlam : 0 < lam := by positivity
    have hind : ∀ j : ℕ, 0 ≤ᵐ[(riemannianVolume I M).restrict (Ω : Set M)]
        (((lam • dirichletResolventL2 I Ω hlam)^[j]) f : M → ℝ) := by
      intro j; induction j with
      | zero => simpa using hf
      | succ j ih =>
        rw [Function.iterate_succ_apply']; exact smul_dirichletResolventL2_nonneg I Ω hlam ih
    exact hind (m + 1)

/-- **Sub-Markovianity** of the Dirichlet heat semigroup: `f ≤ c` a.e. (`c ≥ 0`) implies
`P_t^Ω f ≤ c` a.e. for `t ≥ 0`. -/
theorem dirichletHeatSemigroup_le_const (hdim : 1 ≤ Module.finrank ℝ E) (Ω : Opens M)
    (hne : (Ω : Set M).Nonempty) (hΩ : IsCompact (closure (Ω : Set M)))
    {t c : ℝ} (ht : 0 ≤ t) (hc : 0 ≤ c)
    {f : Lp ℝ 2 ((riemannianVolume I M).restrict (Ω : Set M))}
    (hf : ∀ᵐ x ∂(riemannianVolume I M).restrict (Ω : Set M), f x ≤ c) :
    ∀ᵐ x ∂(riemannianVolume I M).restrict (Ω : Set M),
      dirichletHeatSemigroup I hdim Ω hne hΩ t f x ≤ c := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · simpa only [dirichletHeatSemigroup_zero, ContinuousLinearMap.id_apply] using hf
  · obtain ⟨ns, _, hns⟩ := (tendstoInMeasure_of_tendsto_Lp
      (tendsto_eulerResolvent_dirichletHeatSemigroup I hdim Ω hne hΩ ht_pos f)
      ).exists_seq_tendsto_ae
    have hbd : ∀ m : ℕ, ∀ᵐ x ∂(riemannianVolume I M).restrict (Ω : Set M),
        (((((m + 1 : ℝ) / t) •
          dirichletResolventL2 I Ω (by positivity : 0 < (m + 1 : ℝ) / t))^[m + 1]) f) x ≤ c := by
      intro m
      let lam : ℝ := ((m : ℝ) + 1) / t
      have hlam : 0 < lam := by positivity
      let A := lam • dirichletResolventL2 I Ω hlam
      have hind : ∀ j : ℕ, ∀ᵐ x ∂(riemannianVolume I M).restrict (Ω : Set M), ((A^[j]) f) x ≤
        c := by
        intro j; induction j with
        | zero => simpa using hf
        | succ j ih =>
          rw [Function.iterate_succ_apply']
          have hr := dirichletResolventL2_le_const I Ω hlam (div_nonneg hc hlam.le)
            (by filter_upwards [ih] with x hx; rwa [mul_div_cancel₀ c hlam.ne'])
          filter_upwards [Lp.coeFn_smul lam (dirichletResolventL2 I Ω hlam ((A^[j]) f)), hr] with
            x hx hle
          change (lam • dirichletResolventL2 I Ω hlam ((A^[j]) f) : Lp ℝ 2 _) x ≤ c
          rw [hx, Pi.smul_apply, smul_eq_mul]
          exact (mul_le_mul_of_nonneg_left hle hlam.le).trans_eq (mul_div_cancel₀ c hlam.ne')
      exact hind (m + 1)
    filter_upwards [hns, ae_all_iff.mpr fun i ↦ hbd (ns i)] with x hx hle
    exact le_of_tendsto' hx hle

/-- **Order monotonicity** of the Dirichlet heat semigroup: `f ≤ g` a.e. implies
`P_t^Ω f ≤ P_t^Ω g` a.e. for `t ≥ 0`. -/
theorem dirichletHeatSemigroup_mono (hdim : 1 ≤ Module.finrank ℝ E) (Ω : Opens M)
    (hne : (Ω : Set M).Nonempty) (hΩ : IsCompact (closure (Ω : Set M)))
    {t : ℝ} (ht : 0 ≤ t)
    {f g : Lp ℝ 2 ((riemannianVolume I M).restrict (Ω : Set M))}
    (hfg : (f : M → ℝ) ≤ᵐ[(riemannianVolume I M).restrict (Ω : Set M)] (g : M → ℝ)) :
    (dirichletHeatSemigroup I hdim Ω hne hΩ t f : M → ℝ)
      ≤ᵐ[(riemannianVolume I M).restrict (Ω : Set M)]
      (dirichletHeatSemigroup I hdim Ω hne hΩ t g : M → ℝ) := by
  have hdiff : 0 ≤ᵐ[(riemannianVolume I M).restrict (Ω : Set M)] ((g - f : Lp ℝ 2 _) : M → ℝ) := by
    filter_upwards [hfg, Lp.coeFn_sub g f] with x hle hsub
    rw [hsub, Pi.sub_apply]; exact sub_nonneg.mpr hle
  have hres := dirichletHeatSemigroup_nonneg I hdim Ω hne hΩ ht hdiff
  rw [map_sub] at hres
  filter_upwards [hres, Lp.coeFn_sub (dirichletHeatSemigroup I hdim Ω hne hΩ t g)
    (dirichletHeatSemigroup I hdim Ω hne hΩ t f)] with x h0 hsub
  rw [hsub, Pi.sub_apply] at h0; exact sub_nonneg.mp h0

/-- **Domain monotonicity** of the Dirichlet heat semigroup: for precompact opens `Ω₁ ≤ Ω₂`,
`t ≥ 0`, and `f ≥ 0` a.e. on `Ω₁`, the zero-extension of `P_t^{Ω₁} f` is a.e. bounded above by
`P_t^{Ω₂} (extendZero f)` on `Ω₂`. -/
theorem dirichletHeatSemigroup_mono_opens (hdim : 1 ≤ Module.finrank ℝ E)
    {Ω₁ Ω₂ : Opens M} (h : Ω₁ ≤ Ω₂) (hne₁ : (Ω₁ : Set M).Nonempty)
    (hne₂ : (Ω₂ : Set M).Nonempty) (hΩ₁ : IsCompact (closure (Ω₁ : Set M)))
    (hΩ₂ : IsCompact (closure (Ω₂ : Set M))) {t : ℝ} (ht : 0 ≤ t)
    {f : Lp ℝ 2 ((riemannianVolume I M).restrict (Ω₁ : Set M))}
    (hf : 0 ≤ᵐ[(riemannianVolume I M).restrict (Ω₁ : Set M)] (f : M → ℝ)) :
    (extendZeroLpOpens I h (dirichletHeatSemigroup I hdim Ω₁ hne₁ hΩ₁ t f) : M → ℝ)
      ≤ᵐ[(riemannianVolume I M).restrict (Ω₂ : Set M)]
      (dirichletHeatSemigroup I hdim Ω₂ hne₂ hΩ₂ t (extendZeroLpOpens I h f) : M → ℝ) := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · simp only [dirichletHeatSemigroup_zero, ContinuousLinearMap.id_apply]; exact .rfl
  · let u₁ : ℕ → Lp ℝ 2 ((riemannianVolume I M).restrict (Ω₁ : Set M)) := fun m ↦
      ((((m + 1 : ℝ) / t) •
        dirichletResolventL2 I Ω₁ (by positivity : 0 < (m + 1 : ℝ) / t))^[m + 1]) f
    let u₂ : ℕ → Lp ℝ 2 ((riemannianVolume I M).restrict (Ω₂ : Set M)) := fun m ↦
      ((((m + 1 : ℝ) / t) •
        dirichletResolventL2 I Ω₂ (by positivity : 0 < (m + 1 : ℝ) / t))^[m + 1])
        (extendZeroLpOpens I h f)
    have hdiff_tend := (tendsto_eulerResolvent_dirichletHeatSemigroup I hdim Ω₂ hne₂ hΩ₂ ht_pos
        (extendZeroLpOpens I h f)).sub
      ((extendZeroLpOpens I h).continuous.continuousAt.tendsto.comp
        (tendsto_eulerResolvent_dirichletHeatSemigroup I hdim Ω₁ hne₁ hΩ₁ ht_pos f))
    have hdiff_nn : ∀ m : ℕ, 0 ≤ᵐ[(riemannianVolume I M).restrict (Ω₂ : Set M)]
        ((u₂ m - extendZeroLpOpens I h (u₁ m) : Lp ℝ 2 _) : M → ℝ) := fun m ↦ by
      let lam : ℝ := ((m : ℝ) + 1) / t
      have hlam : 0 < lam := by positivity
      let A₁ := lam • dirichletResolventL2 I Ω₁ hlam
      let A₂ := lam • dirichletResolventL2 I Ω₂ hlam
      have hind : ∀ j : ℕ,
          (0 ≤ᵐ[(riemannianVolume I M).restrict (Ω₁ : Set M)] ((A₁^[j]) f : M → ℝ)) ∧
          ((extendZeroLpOpens I h ((A₁^[j]) f) : M → ℝ)
            ≤ᵐ[(riemannianVolume I M).restrict (Ω₂ : Set M)]
            ((A₂^[j]) (extendZeroLpOpens I h f) : M → ℝ)) := by
        intro j; induction j with
        | zero => exact ⟨hf, .rfl⟩
        | succ j ih =>
          rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
          refine ⟨smul_dirichletResolventL2_nonneg I Ω₁ hlam ih.1, ?_⟩
          have hmono := dirichletResolventL2_mono_opens_le I h hlam ih.1 ih.2
          have h1 : A₁ ((A₁^[j]) f) = lam • dirichletResolventL2 I Ω₁ hlam ((A₁^[j]) f) := rfl
          have h2 : A₂ ((A₂^[j]) (extendZeroLpOpens I h f)) =
              lam • dirichletResolventL2 I Ω₂ hlam ((A₂^[j]) (extendZeroLpOpens I h f)) := rfl
          rw [h1, h2, map_smul]
          filter_upwards [Lp.coeFn_smul lam
              (extendZeroLpOpens I h (dirichletResolventL2 I Ω₁ hlam ((A₁^[j]) f))),
            Lp.coeFn_smul lam
              (dirichletResolventL2 I Ω₂ hlam ((A₂^[j]) (extendZeroLpOpens I h f))),
            hmono] with x hx1 hx2 hle
          rw [hx1, hx2, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
          exact mul_le_mul_of_nonneg_left hle hlam.le
      filter_upwards [Lp.coeFn_sub (u₂ m) (extendZeroLpOpens I h (u₁ m)), (hind (m + 1)).2] with
        x hsub hle
      rw [hsub, Pi.sub_apply]; exact sub_nonneg.mpr hle
    filter_upwards [ae_le_of_tendsto_Lp hdiff_tend hdiff_nn,
      Lp.coeFn_sub (dirichletHeatSemigroup I hdim Ω₂ hne₂ hΩ₂ t (extendZeroLpOpens I h f))
        (extendZeroLpOpens I h (dirichletHeatSemigroup I hdim Ω₁ hne₁ hΩ₁ t f))] with x h0 hsub
    rw [hsub, Pi.sub_apply] at h0; exact sub_nonneg.mp h0

/-- **Laplace transform of the Dirichlet heat semigroup**: for every `λ > 0` and `f, g ∈ L²(Ω)`,
`∫_{0}^{∞} e^{-λ t} ⟪P_t^Ω f, g⟫ dt = ⟪R_λ^Ω f, g⟫`. -/
theorem integral_exp_mul_inner_dirichletHeatSemigroup (hdim : 1 ≤ Module.finrank ℝ E) (Ω : Opens M)
    (hne : (Ω : Set M).Nonempty) (hΩ : IsCompact (closure (Ω : Set M)))
    {lam : ℝ} (hlam : 0 < lam)
    (f g : Lp ℝ 2 ((riemannianVolume I M).restrict (Ω : Set M))) :
    ∫ t in Ioi (0 : ℝ),
        Real.exp (-lam * t) * ⟪dirichletHeatSemigroup I hdim Ω hne hΩ t f, g⟫_ℝ =
      ⟪dirichletResolventL2 I Ω hlam f, g⟫_ℝ := by
  let b := chosenBasis I hdim Ω hne hΩ
  let eig := chosenEig I hdim Ω hne hΩ
  have hinner_t : ∀ t : ℝ, 0 < t →
      Real.exp (-lam * t) * ⟪dirichletHeatSemigroup I hdim Ω hne hΩ t f, g⟫_ℝ =
        ∑' k, Real.exp (-(eig k + lam) * t) * (b.repr f k * b.repr g k) := fun t ht ↦ by
    have hsum := b.hasSum_inner_mul_inner (dirichletHeatSemigroup I hdim Ω hne hΩ t f) g
    rw [← hsum.tsum_eq, ← tsum_mul_left]
    congr 1; ext k
    have hP : ⟪dirichletHeatSemigroup I hdim Ω hne hΩ t f, b k⟫_ℝ =
        Real.exp (-eig k * t) * b.repr f k := by
      rw [real_inner_comm, dirichletHeatSemigroup, inner_basis_diagonal, lpInftyOfBdd_apply,
        max_eq_left ht.le, b.repr_apply_apply]
    rw [hP, ← b.repr_apply_apply g k]
    have hexp : Real.exp (-lam * t) * Real.exp (-eig k * t) = Real.exp (-(eig k + lam) * t) := by
      rw [← Real.exp_add]; congr 1; ring
    calc Real.exp (-lam * t) * (Real.exp (-eig k * t) * b.repr f k * b.repr g k)
        = (Real.exp (-lam * t) * Real.exp (-eig k * t)) * (b.repr f k * b.repr g k) := by ring
      _ = Real.exp (-(eig k + lam) * t) * (b.repr f k * b.repr g k) := by rw [hexp]
  have hsum_abs_prod : Summable (fun k ↦ |b.repr f k * b.repr g k|) := by
    simpa only [Real.norm_eq_abs, real_inner_comm f, b.repr_apply_apply] using
      b.summable_norm_inner_mul_inner f g
  have hint_k : ∀ k : ℕ, IntegrableOn
      (fun t : ℝ ↦ Real.exp (-(eig k + lam) * t) * (b.repr f k * b.repr g k)) (Ioi 0) := fun k ↦
    (integrableOn_exp_mul_Ioi
      (neg_lt_zero.mpr (by linarith [chosenEig_nonneg I hdim Ω hne hΩ k])) 0).mul_const _
  have hnorm_k : ∀ k : ℕ,
      ∫ t in Ioi (0 : ℝ), ‖Real.exp (-(eig k + lam) * t) * (b.repr f k * b.repr g k)‖ =
        (eig k + lam)⁻¹ * |b.repr f k * b.repr g k| := fun k ↦ by
    have hpos : 0 < eig k + lam := by linarith [chosenEig_nonneg I hdim Ω hne hΩ k]
    have hfun : (fun t : ℝ ↦ ‖Real.exp (-(eig k + lam) * t) * (b.repr f k * b.repr g k)‖) =
        fun t ↦ Real.exp (-(eig k + lam) * t) * |b.repr f k * b.repr g k| := funext fun t ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    rw [hfun, integral_mul_const, integral_Ioi_exp_neg_mul hpos]
  have hsum_norm : Summable (fun k ↦
      ∫ t in Ioi (0 : ℝ), ‖Real.exp (-(eig k + lam) * t) * (b.repr f k * b.repr g k)‖) := by
    simp_rw [hnorm_k]
    refine Summable.of_nonneg_of_le
      (fun k ↦ mul_nonneg (inv_nonneg.mpr (by linarith [chosenEig_nonneg I hdim Ω hne hΩ k]))
        (abs_nonneg _))
      (fun k ↦ mul_le_mul_of_nonneg_right
        (inv_anti₀ hlam (by linarith [chosenEig_nonneg I hdim Ω hne hΩ k])) (abs_nonneg _))
      (hsum_abs_prod.mul_left lam⁻¹)
  rw [setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ hinner_t t ht,
    ← MeasureTheory.integral_tsum_of_summable_integral_norm hint_k hsum_norm]
  have hterm : ∀ k : ℕ,
      ∫ t in Ioi (0 : ℝ), Real.exp (-(eig k + lam) * t) * (b.repr f k * b.repr g k) =
        ⟪dirichletResolventL2 I Ω hlam f, b k⟫_ℝ * ⟪b k, g⟫_ℝ := fun k ↦ by
    have hpos : 0 < eig k + lam := by linarith [chosenEig_nonneg I hdim Ω hne hΩ k]
    have hR : ⟪dirichletResolventL2 I Ω hlam f, b k⟫_ℝ = (eig k + lam)⁻¹ * b.repr f k := by
      rw [dirichletResolventL2_symm, chosenRes_eq I hdim Ω hne hΩ k hlam,
        real_inner_smul_right, real_inner_comm, b.repr_apply_apply]
    rw [integral_mul_const, integral_Ioi_exp_neg_mul hpos, hR, b.repr_apply_apply g k]; ring
  simp_rw [hterm]
  exact (b.hasSum_inner_mul_inner (dirichletResolventL2 I Ω hlam f) g).tsum_eq

/-! ### Section 5: `H¹₀(Ω)` Lifting and Time-Derivative Dissipation Identity -/

private lemma mul_exp_neg_mul_le_inv {x t : ℝ} (ht : 0 < t) : x * Real.exp (-x * t) ≤ t⁻¹ := by
  have h2 : (x * t) * Real.exp (-x * t) ≤ 1 := by
    rw [neg_mul, Real.exp_neg]
    exact (mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (x * t)])
      (inv_nonneg.mpr (Real.exp_pos _).le)).trans_eq (mul_inv_cancel₀ (Real.exp_pos _).ne')
  calc x * Real.exp (-x * t) = ((x * t) * Real.exp (-x * t)) * t⁻¹ := by field_simp [ht.ne']
    _ ≤ 1 * t⁻¹ := mul_le_mul_of_nonneg_right h2 (inv_nonneg.mpr ht.le)
    _ = t⁻¹ := one_mul _

private lemma abs_neg_mul_exp_le {x t : ℝ} (hx : 0 ≤ x) (ht : 0 < t) :
    |-x * Real.exp (-x * t)| ≤ t⁻¹ := by
  rw [neg_mul, abs_neg, abs_of_nonneg (mul_nonneg hx (Real.exp_pos _).le)]
  exact mul_exp_neg_mul_le_inv ht

private lemma hasDerivAt_exp_neg_mul (x s : ℝ) :
    HasDerivAt (fun u ↦ Real.exp (-x * u)) (-x * Real.exp (-x * s)) s := by
  simpa only [id_eq, mul_one, mul_comm (Real.exp _)] using ((hasDerivAt_id s).const_mul (-x)).exp

private lemma abs_exp_slope_le {x t h : ℝ} (hx : 0 ≤ x) (ht : 0 < t) (hab : |h| ≤ t / 2)
    (hne0 : h ≠ 0) :
    |(Real.exp (-x * (t + h)) - Real.exp (-x * t)) / h| ≤ (t / 2)⁻¹ := by
  have hstep : ∀ {a b : ℝ}, a < b → t / 2 ≤ a →
      |(Real.exp (-x * b) - Real.exp (-x * a)) / (b - a)| ≤ (t / 2)⁻¹ := fun {a b} hlt ha ↦ by
    obtain ⟨ξ, hξ_mem, hξ_eq⟩ := exists_hasDerivAt_eq_slope (fun u ↦ Real.exp (-x * u))
      (fun u ↦ -x * Real.exp (-x * u)) hlt
      (fun u _ ↦ (hasDerivAt_exp_neg_mul x u).continuousAt.continuousWithinAt)
      (fun u _ ↦ hasDerivAt_exp_neg_mul x u)
    rw [← hξ_eq]
    have hξ_ge : t / 2 ≤ ξ := ha.trans hξ_mem.1.le
    exact (abs_neg_mul_exp_le hx (lt_of_lt_of_le (half_pos ht) hξ_ge)).trans
      (inv_anti₀ (half_pos ht) hξ_ge)
  rcases lt_or_gt_of_ne hne0 with hneg | hpos
  · rw [show (Real.exp (-x * (t + h)) - Real.exp (-x * t)) / h =
        (Real.exp (-x * t) - Real.exp (-x * (t + h))) / (t - (t + h)) by
      rw [show t - (t + h) = -h by ring]; field_simp [hne0]; ring]
    exact hstep (by linarith) (by linarith [(abs_le.mp hab).1])
  · rw [show (Real.exp (-x * (t + h)) - Real.exp (-x * t)) / h =
        (Real.exp (-x * (t + h)) - Real.exp (-x * t)) / (t + h - t) by
      rw [show t + h - t = h by ring]]
    exact hstep (by linarith) (by linarith)

private def dirichletHeatSemigroupDerivOp (hdim : 1 ≤ Module.finrank ℝ E) (Ω : Opens M)
    (hne : (Ω : Set M).Nonempty) (hΩ : IsCompact (closure (Ω : Set M)))
    (t : ℝ) (ht : 0 < t) :
    Lp ℝ 2 ((riemannianVolume I M).restrict (Ω : Set M)) →L[ℝ]
      Lp ℝ 2 ((riemannianVolume I M).restrict (Ω : Set M)) :=
  (chosenBasis I hdim Ω hne hΩ).diagonal <|
    lpInftyOfBdd
      (fun k ↦ -chosenEig I hdim Ω hne hΩ k * Real.exp (-chosenEig I hdim Ω hne hΩ k * t))
      fun k ↦ abs_neg_mul_exp_le (chosenEig_nonneg I hdim Ω hne hΩ k) ht

/-- **`H¹₀(Ω)` lifting of the Dirichlet heat semigroup** for `t > 0`:
defined as `R_1^Ω (P_t^Ω f - (d/dt) P_t^Ω f) ∈ DomainH10 I Ω`. -/
def dirichletHeatSemigroupH10 (hdim : 1 ≤ Module.finrank ℝ E) (Ω : Opens M)
    (hne : (Ω : Set M).Nonempty) (hΩ : IsCompact (closure (Ω : Set M)))
    (t : ℝ) (ht : 0 < t) :
    Lp ℝ 2 ((riemannianVolume I M).restrict (Ω : Set M)) →L[ℝ] DomainH10 I Ω :=
  (dirichletResolventH10 I Ω one_pos).comp
    (dirichletHeatSemigroup I hdim Ω hne hΩ t -
      dirichletHeatSemigroupDerivOp I hdim Ω hne hΩ t ht)

/-- `dirichletHeatSemigroupH10` lifts `dirichletHeatSemigroup` through `DomainH10.toLpRestrict`. -/
@[simp] theorem toLpRestrict_dirichletHeatSemigroupH10 (hdim : 1 ≤ Module.finrank ℝ E)
    (Ω : Opens M) (hne : (Ω : Set M).Nonempty) (hΩ : IsCompact (closure (Ω : Set M)))
    {t : ℝ} (ht : 0 < t) (f : Lp ℝ 2 ((riemannianVolume I M).restrict (Ω : Set M))) :
    DomainH10.toLpRestrict I Ω (dirichletHeatSemigroupH10 I hdim Ω hne hΩ t ht f) =
      dirichletHeatSemigroup I hdim Ω hne hΩ t f := by
  refine eq_of_forall_inner_basis_eq (chosenBasis I hdim Ω hne hΩ) fun k ↦ ?_
  rw [dirichletHeatSemigroupH10, ContinuousLinearMap.comp_apply, ← dirichletResolventL2_apply,
    ← dirichletResolventL2_symm, chosenRes_eq I hdim Ω hne hΩ k one_pos, real_inner_smul_left,
    sub_apply, inner_sub_right, dirichletHeatSemigroup, dirichletHeatSemigroupDerivOp,
    inner_basis_diagonal, inner_basis_diagonal, lpInftyOfBdd_apply, lpInftyOfBdd_apply,
    max_eq_left ht.le]
  have hpos : (chosenEig I hdim Ω hne hΩ k + 1 : ℝ) ≠ 0 := by
    linarith [chosenEig_nonneg I hdim Ω hne hΩ k]
  field_simp [hpos]; ring

private lemma hasDerivAt_dirichletHeatSemigroup_derivOp (hdim : 1 ≤ Module.finrank ℝ E)
    (Ω : Opens M) (hne : (Ω : Set M).Nonempty) (hΩ : IsCompact (closure (Ω : Set M)))
    {t : ℝ} (ht : 0 < t) (f : Lp ℝ 2 ((riemannianVolume I M).restrict (Ω : Set M))) :
    HasDerivAt (fun s ↦ dirichletHeatSemigroup I hdim Ω hne hΩ s f)
      (dirichletHeatSemigroupDerivOp I hdim Ω hne hΩ t ht f) t := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  let b := chosenBasis I hdim Ω hne hΩ
  let eig := chosenEig I hdim Ω hne hΩ
  let M₀ : ℝ := (t / 2)⁻¹
  have hM₀ : 0 ≤ M₀ := by positivity
  let m : ℝ → ℕ → ℝ := fun h k ↦
    if |h| ≤ t / 2 ∧ h ≠ 0 then (Real.exp (-eig k * (t + h)) - Real.exp (-eig k * t)) / h
    else -eig k * Real.exp (-eig k * t)
  have hm₀_bd : ∀ k, |-eig k * Real.exp (-eig k * t)| ≤ M₀ := fun k ↦
    (abs_neg_mul_exp_le (chosenEig_nonneg I hdim Ω hne hΩ k) ht).trans
      (inv_anti₀ (half_pos ht) (by linarith))
  have hm_bd : ∀ h k, |m h k| ≤ M₀ := fun h k ↦ by
    dsimp only [m]; split_ifs with hcond
    · exact abs_exp_slope_le (chosenEig_nonneg I hdim Ω hne hΩ k) ht hcond.1 hcond.2
    · exact hm₀_bd k
  have hm_tend : ∀ k, Tendsto (fun h ↦ m h k) (𝓝[≠] 0) (𝓝 (-eig k * Real.exp (-eig k * t))) :=
    fun k ↦ (hasDerivAt_iff_tendsto_slope_zero.mp (hasDerivAt_exp_neg_mul (eig k) t)).congr' <| by
      filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds 0 (half_pos ht)),
        self_mem_nhdsWithin] with h hab hne0
      have hle : |h| ≤ t / 2 := by rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hab; exact hab.le
      dsimp only [m]; split_ifs with hc
      · simp only [smul_eq_mul, inv_mul_eq_div]
      · exact (hc ⟨hle, hne0⟩).elim
  have htend : Tendsto (fun h ↦ b.diagonal (lpInftyOfBdd (m h) (hm_bd h)) f) (𝓝[≠] 0)
      (𝓝 (dirichletHeatSemigroupDerivOp I hdim Ω hne hΩ t ht f)) :=
    b.tendsto_diagonal_apply
      (m₀ := lpInftyOfBdd (fun k ↦ -eig k * Real.exp (-eig k * t))
        fun k ↦ abs_neg_mul_exp_le (chosenEig_nonneg I hdim Ω hne hΩ k) ht)
      (Eventually.of_forall fun h ↦ norm_lpInftyOfBdd_le _ hM₀ (hm_bd h)) hm_tend f
  refine htend.congr' ?_
  filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds 0 (half_pos ht)),
    self_mem_nhdsWithin] with h hab hne0
  have hle : |h| ≤ t / 2 := by rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hab; exact hab.le
  have hne0' : h ≠ 0 := hne0
  refine eq_of_forall_inner_basis_eq (chosenBasis I hdim Ω hne hΩ) fun k ↦ ?_
  dsimp only [b, eig, dirichletHeatSemigroup]
  rw [inner_basis_diagonal, lpInftyOfBdd_apply, inner_smul_right, inner_sub_right,
    inner_basis_diagonal, inner_basis_diagonal, lpInftyOfBdd_apply, lpInftyOfBdd_apply,
    max_eq_left (by linarith [(abs_le.mp hle).1] : 0 ≤ t + h), max_eq_left ht.le]
  dsimp only [m, eig]; split_ifs with hc
  · field_simp [hne0']
  · exact (hc ⟨hle, hne0'⟩).elim

/-- **Differentiability in `L²(Ω)`**: for `t > 0` and `f ∈ L²(Ω)`, the map `s ↦ P_s^Ω f` is
differentiable at `t` in `L²(Ω)`. -/
theorem hasDerivAt_dirichletHeatSemigroup (hdim : 1 ≤ Module.finrank ℝ E) (Ω : Opens M)
    (hne : (Ω : Set M).Nonempty) (hΩ : IsCompact (closure (Ω : Set M)))
    {t : ℝ} (ht : 0 < t) (f : Lp ℝ 2 ((riemannianVolume I M).restrict (Ω : Set M))) :
    HasDerivAt (fun s ↦ dirichletHeatSemigroup I hdim Ω hne hΩ s f)
      (deriv (fun s ↦ dirichletHeatSemigroup I hdim Ω hne hΩ s f) t) t := by
  have hd := hasDerivAt_dirichletHeatSemigroup_derivOp I hdim Ω hne hΩ ht f
  rwa [hd.deriv]

/-- **Time-derivative dissipation identity**: for `t > 0`, `f ∈ L²(Ω)`, and every
`v ∈ DomainH10 I Ω`, `⟪(d/dt) P_t^Ω f, v⟫_{L²(Ω)} = -D_Ω(P_t^{Ω, H¹₀} f, v)`. -/
theorem inner_deriv_dirichletHeatSemigroup_eq_neg_dirichletForm (hdim : 1 ≤ Module.finrank ℝ E)
    (Ω : Opens M) (hne : (Ω : Set M).Nonempty) (hΩ : IsCompact (closure (Ω : Set M)))
    {t : ℝ} (ht : 0 < t) (f : Lp ℝ 2 ((riemannianVolume I M).restrict (Ω : Set M)))
    (v : DomainH10 I Ω) :
    ⟪deriv (fun s ↦ dirichletHeatSemigroup I hdim Ω hne hΩ s f) t,
        DomainH10.toLpRestrict I Ω v⟫_ℝ =
      -DomainH10.dirichletForm (dirichletHeatSemigroupH10 I hdim Ω hne hΩ t ht f) v := by
  rw [(hasDerivAt_dirichletHeatSemigroup_derivOp I hdim Ω hne hΩ ht f).deriv]
  have h1 := dirichletForm_add_mul_massForm_dirichletResolventH10 I Ω one_pos
    (dirichletHeatSemigroup I hdim Ω hne hΩ t f -
      dirichletHeatSemigroupDerivOp I hdim Ω hne hΩ t ht f) v
  change DomainH10.dirichletForm (dirichletHeatSemigroupH10 I hdim Ω hne hΩ t ht f) v +
      1 * DomainH10.massForm (dirichletHeatSemigroupH10 I hdim Ω hne hΩ t ht f) v =
    ⟪dirichletHeatSemigroup I hdim Ω hne hΩ t f -
      dirichletHeatSemigroupDerivOp I hdim Ω hne hΩ t ht f,
      DomainH10.toLpRestrict I Ω v⟫_ℝ at h1
  rw [one_mul, DomainH10.massForm_apply, ← DomainH10.inner_toLpRestrict,
    toLpRestrict_dirichletHeatSemigroupH10, inner_sub_left] at h1
  linarith

end HeatSemigroup

end PaperLib.RiemannianGeometry

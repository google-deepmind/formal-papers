/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Lorentzian.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Distance
public import TauCeti.Geometry.Manifold.Riemannian.WithMetric.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Geometry.Manifold.Exhaustion
import TauCeti.Geometry.Manifold.Riemannian.Conformal
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.HopfRinow
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Minimizing
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Smoothness
import TauCeti.Geometry.Manifold.Riemannian.Pullback.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Existence
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Prod.Basic
import TauCeti.Geometry.Manifold.VectorField.Prod

/-!
# Nomizu--Ozeki Complete Metrics, Product Spacetimes, and Diffeomorphism Transport

This module constructs complete smooth Riemannian metrics on arbitrary finite-dimensional
second-countable Hausdorff smooth manifolds (the Nomizu--Ozeki theorem), analyzes the Lorentzian
product spacetime `(M × ℝ, g_M ⊕ (-dt²), ∂_t)` over a complete Riemannian manifold `(M, g_M)`,
and transports Lorentzian metrics, time orientations, causality, global hyperbolicity, and smooth
spacetime splittings along smooth diffeomorphisms.

## Main declarations

* `TauCeti.Manifold.exists_complete_contMDiffRiemannianMetric`: the **Nomizu--Ozeki theorem**:
  every preconnected Hausdorff second-countable smooth manifold modelled on a finite-dimensional
  space admits a smooth Riemannian metric whose induced Riemannian metric space `WithMetric g` is
  proper and complete.
* `TauCeti.Manifold.lorentzProdMetric` and `TauCeti.Manifold.lorentzProdTimeOrientation`: the
  Lorentzian product metric `g_M ⊕ (-dt²)` and future time orientation `∂_t = (0, 1)` on `M × ℝ`.
* `TauCeti.Manifold.isLorentzianMetric_lorentzProdMetric` and
  `TauCeti.Manifold.isCausalSpacetime_lorentzProdTimeOrientation`: signature `(dim M, 1)` and
  causality of `(M × ℝ, g_M ⊕ (-dt²), ∂_t)`.
* `TauCeti.Manifold.causalLe_lorentzProd_iff`: when `(M, g_M)` is complete,
  `(x, t₁) ≤ (y, t₂)` iff `dist_M(x, y) ≤ t₂ - t₁`.
* `TauCeti.Manifold.isGloballyHyperbolic_lorentzProd`,
  `TauCeti.Manifold.isCauchySurface_lorentzProd_slice`, and
  `TauCeti.Manifold.isSmoothSpacetimeSplitting_lorentzProd_refl`: global hyperbolicity, Cauchy
  slices `M × {t₀}`, and trivial splitting of a complete Lorentzian product spacetime.
* `TauCeti.Manifold.ContMDiffNondegenerateMetric.pullbackDiffeomorph`,
  `TauCeti.Manifold.TimeOrientation.pullbackDiffeomorph`, and
  `TauCeti.Manifold.exists_isGloballyHyperbolic_isSmoothSpacetimeSplitting`: diffeomorphism
  transport of Lorentzian spacetimes, yielding a globally hyperbolic structure on any manifold
  diffeomorphic to `M × ℝ`.

## References

* Marica Minucci, Juan Antonio Valiente Kroon, *On the non-linear stability of the Cosmological
  region of the Schwarzschild-de Sitter spacetime*, arXiv:2302.04004 (2023) (source licensed
  under CC BY 4.0).
-/

public section

open Bundle Manifold Metric Set Topology Filter
open scoped ContDiff ENNReal Manifold Topology

noncomputable section

namespace TauCeti.Manifold

/-! ### 0. Canonical Topological Instances on `WithMetric` -/

section WithMetricInstances

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {n : ℕ∞ω} {g : ContMDiffRiemannianMetric I n E (fun x : M ↦ TangentSpace I x)}

/-- `WithMetric g` inherits local compactness from `M` via `WithMetric.homeomorph g`. -/
instance [LocallyCompactSpace M] : LocallyCompactSpace (WithMetric g) :=
  (WithMetric.homeomorph g).locallyCompactSpace_iff.mpr inferInstance

/-- `WithMetric g` over a finite-dimensional Hausdorff manifold is `T3Space`. -/
instance [FiniteDimensional ℝ E] [T2Space M] : T3Space (WithMetric g) := by
  have : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional I
  have : LocallyCompactSpace (WithMetric g) :=
    (WithMetric.homeomorph g).locallyCompactSpace_iff.mpr this
  infer_instance

end WithMetricInstances

/-! ### 1. The Nomizu--Ozeki Theorem -/

section NomizuOzeki

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- Helper: for any smooth function `f : M → ℝ`, the conformally rescaled metric
`g = φ · g₀` with `1 + ‖∇_{g₀} f‖²_{g₀} ≤ φ` makes `f` 1-Lipschitz for `riemannianEDist`. -/
private theorem ofReal_abs_sub_le_riemannianEDist_rescale [IsManifold I ∞ M]
    (g₀ : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (f : M → ℝ) (hf : ContMDiff I 𝓘(ℝ) ∞ f)
    {φ : M → ℝ} (hφ : ContMDiff I 𝓘(ℝ) ∞ φ) (hφ_pos : ∀ x, 0 < φ x)
    (hφ_ge : ∀ x, 1 + ‖mgradient I (f ∘ WithMetric.ofWithMetric)
      (WithMetric.toWithMetric g₀ x)‖ ^ 2 ≤ φ x)
    (p q : M) :
    ENNReal.ofReal |f q - f p| ≤
      riemannianEDist I (WithMetric.toWithMetric (g₀.rescale φ hφ hφ_pos) p)
        (WithMetric.toWithMetric (g₀.rescale φ hφ hφ_pos) q) := by
  let g := g₀.rescale φ hφ hφ_pos
  refine le_riemannianEDist_of_forall_le_pathELength fun γ hγ0 hγ1 hγ ↦ ?_
  let u : ℝ → ℝ := (f ∘ WithMetric.ofWithMetric) ∘ γ
  have hf_with : ContMDiff I 𝓘(ℝ) ∞ (f ∘ WithMetric.ofWithMetric : WithMetric g → ℝ) :=
    hf.comp WithMetric.contMDiff_ofWithMetric
  have hu_sm : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) 1 u (Icc 0 1) :=
    (hf_with.of_le (by simp)).comp_contMDiffOn hγ
  have hu_cd : ContDiffOn ℝ 1 u (Icc 0 1) := contMDiffOn_iff_contDiffOn.mp hu_sm
  have hu_cont : ContinuousOn u (Icc 0 1) := hu_cd.continuousOn
  have hderiv_at : ∀ t ∈ Ioo (0 : ℝ) 1,
      HasDerivAt u (mvfderiv I (f ∘ WithMetric.ofWithMetric : WithMetric g → ℝ) (γ t)
        (curveVelocity I γ t)) t := by
    intro t ht
    have hγ_at : ContMDiffAt 𝓘(ℝ, ℝ) I 1 γ t := hγ.contMDiffAt (Icc_mem_nhds ht.1 ht.2)
    have hmd_γ : MDifferentiableAt 𝓘(ℝ, ℝ) I γ t := hγ_at.mdifferentiableAt one_ne_zero
    have hhas : HasMFDerivAt 𝓘(ℝ, ℝ) I γ t
        ((1 : ℝ →L[ℝ] ℝ).smulRight (curveVelocity I γ t)) := by
      have heq : (1 : ℝ →L[ℝ] ℝ).smulRight (curveVelocity I γ t) = mfderiv 𝓘(ℝ, ℝ) I γ t :=
        ContinuousLinearMap.ext_ring <| by
          change (1 : ℝ) • curveVelocity I γ t = mfderiv 𝓘(ℝ, ℝ) I γ t (1 : ℝ)
          rw [one_smul, curveVelocity_apply]
      rw [heq]
      exact hmd_γ.hasMFDerivAt
    exact hasDerivAt_comp_curve (hf_with.mdifferentiable (by simp) (γ t)) hhas
  have hbound : ∀ t ∈ Ioo (0 : ℝ) 1,
      ‖mvfderiv I (f ∘ WithMetric.ofWithMetric : WithMetric g → ℝ) (γ t)
        (curveVelocity I γ t)‖ ≤ ‖curveVelocity I γ t‖ := by
    intro t _
    set x : WithMetric g := γ t
    set v : TangentSpace I x := curveVelocity I γ t
    have hmvf : mvfderiv I (f ∘ WithMetric.ofWithMetric : WithMetric g → ℝ) x v =
        inner ℝ (mgradient I (f ∘ WithMetric.ofWithMetric : WithMetric g → ℝ) x) v :=
      (inner_mgradient (I := I) (f := (f ∘ WithMetric.ofWithMetric : WithMetric g → ℝ)) v).symm
    rw [hmvf, Real.norm_eq_abs]
    have hcs := abs_real_inner_le_norm
      (mgradient I (f ∘ WithMetric.ofWithMetric : WithMetric g → ℝ) x) v
    have hgrad_le : ‖mgradient I (f ∘ WithMetric.ofWithMetric : WithMetric g → ℝ) x‖ ≤ 1 := by
      have hsq : ‖mgradient I (f ∘ WithMetric.ofWithMetric : WithMetric g → ℝ) x‖ ^ 2 ≤ 1 := by
        rw [← real_inner_self_eq_norm_sq]
        have hx_eq : x = WithMetric.toWithMetric g x.ofWithMetric :=
          (WithMetric.toWithMetric_ofWithMetric g x).symm
        rw [hx_eq, WithMetric.inner_mgradient_rescale (g := g₀) (hf := hφ) (hf_pos := hφ_pos),
          real_inner_self_eq_norm_sq]
        have hpos : 0 < φ x.ofWithMetric := hφ_pos x.ofWithMetric
        have hge := hφ_ge x.ofWithMetric
        rw [inv_mul_le_iff₀ hpos, mul_one]
        linarith
      nlinarith [norm_nonneg (mgradient I (f ∘ WithMetric.ofWithMetric : WithMetric g → ℝ) x)]
    calc |inner ℝ (mgradient I (f ∘ WithMetric.ofWithMetric : WithMetric g → ℝ) x) v|
        ≤ ‖mgradient I (f ∘ WithMetric.ofWithMetric : WithMetric g → ℝ) x‖ * ‖v‖ := hcs
      _ ≤ 1 * ‖v‖ := mul_le_mul_of_nonneg_right hgrad_le (norm_nonneg v)
      _ = ‖v‖ := one_mul _
  have hu'_cont : ContinuousOn (derivWithin u (Icc 0 1)) (Icc 0 1) :=
    hu_cd.continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one) le_rfl
  have hint_u' : IntervalIntegrable (derivWithin u (Icc 0 1)) MeasureTheory.volume 0 1 :=
    hu'_cont.intervalIntegrable_of_Icc zero_le_one
  have hderiv_eq : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt u (derivWithin u (Icc 0 1) t) t := fun t ht ↦ by
    have h := hderiv_at t ht
    have heq : derivWithin u (Icc 0 1) t =
        mvfderiv I (f ∘ WithMetric.ofWithMetric : WithMetric g → ℝ) (γ t)
          (curveVelocity I γ t) := by
      rw [derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2)]; exact h.deriv
    rwa [heq]
  have hftc : ∫ t in (0 : ℝ)..1, derivWithin u (Icc 0 1) t = u 1 - u 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hu_cont hderiv_eq hint_u'
  have hu0 : u 0 = f p := by simp [u, hγ0]
  have hu1 : u 1 = f q := by simp [u, hγ1]
  have hdiff_le : |f q - f p| ≤ ∫ t in Ioo (0 : ℝ) 1, ‖derivWithin u (Icc 0 1) t‖ := by
    rw [← hu0, ← hu1, ← hftc, ← Real.norm_eq_abs]
    calc ‖∫ t in (0 : ℝ)..1, derivWithin u (Icc 0 1) t‖
        ≤ ∫ t in (0 : ℝ)..1, ‖derivWithin u (Icc 0 1) t‖ :=
          intervalIntegral.norm_integral_le_integral_norm zero_le_one
      _ = ∫ t in Ioc (0 : ℝ) 1, ‖derivWithin u (Icc 0 1) t‖ :=
          intervalIntegral.integral_of_le zero_le_one
      _ = ∫ t in Ioo (0 : ℝ) 1, ‖derivWithin u (Icc 0 1) t‖ :=
          MeasureTheory.integral_Ioc_eq_integral_Ioo
  calc ENNReal.ofReal |f q - f p|
      ≤ ENNReal.ofReal (∫ t in Ioo (0 : ℝ) 1, ‖derivWithin u (Icc 0 1) t‖) :=
        ENNReal.ofReal_le_ofReal hdiff_le
    _ = ∫⁻ t in Ioo (0 : ℝ) 1, ‖derivWithin u (Icc 0 1) t‖ₑ := by
        rw [← MeasureTheory.ofReal_integral_norm_eq_lintegral_eNorm
          ((hu'_cont.integrableOn_Icc).mono_set Ioo_subset_Icc_self)]
    _ ≤ ∫⁻ t in Ioo (0 : ℝ) 1, ‖mfderiv 𝓘(ℝ, ℝ) I γ t (1 : ℝ)‖ₑ := by
        refine MeasureTheory.setLIntegral_mono' measurableSet_Ioo fun t ht ↦ ?_
        have h := hderiv_at t ht
        have heq : derivWithin u (Icc 0 1) t =
            mvfderiv I (f ∘ WithMetric.ofWithMetric : WithMetric g → ℝ) (γ t)
              (curveVelocity I γ t) := by
          rw [derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2)]; exact h.deriv
        rw [heq, ← curveVelocity_apply, ← ofReal_norm, ← ofReal_norm]
        exact ENNReal.ofReal_le_ofReal (hbound t ht)
    _ = pathELength I γ 0 1 := pathELength_eq_lintegral_mfderiv_Ioo.symm

/-- **The Nomizu--Ozeki theorem.** Every preconnected Hausdorff second-countable smooth manifold
modelled on a finite-dimensional space admits a smooth Riemannian metric `g` whose induced
Riemannian metric space `WithMetric g` (equipped with `MetricSpace.ofRiemannianMetric`) is both
proper and complete. -/
theorem exists_complete_contMDiffRiemannianMetric
    [T2Space M] [SecondCountableTopology M] [PreconnectedSpace M] [IsManifold I ∞ M] :
    ∃ g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x),
      let _ : MetricSpace (WithMetric g) := MetricSpace.ofRiemannianMetric I (WithMetric g)
      ProperSpace (WithMetric g) ∧ CompleteSpace (WithMetric g) := by
  have : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional I
  have : SigmaCompactSpace M := inferInstance
  obtain ⟨g₀⟩ := TauCeti.nonempty_contMDiffRiemannianMetric (IB := I) (n := (⊤ : ℕ∞)) (B := M)
    (F := E) (E := fun x : M ↦ TangentSpace I x)
  obtain ⟨f, hf_proper, -⟩ := TauCeti.exists_contMDiffMap_isProperMap_nonneg (M := M) I
  have hf_sm : ContMDiff I 𝓘(ℝ) ∞ f := f.contMDiff
  have hgrad_sq_sm : ContMDiff I 𝓘(ℝ) ∞
      (fun x : M ↦ ‖mgradient I (f ∘ WithMetric.ofWithMetric : WithMetric g₀ → ℝ)
        (WithMetric.toWithMetric g₀ x)‖ ^ 2) := by
    have : IsManifold I ((∞ : ℕ∞ω) + 1) (WithMetric g₀) := by
      simpa using (inferInstance : IsManifold I ∞ (WithMetric g₀))
    have h1 : ContMDiff I 𝓘(ℝ) ∞
        (fun y : WithMetric g₀ ↦ ‖mgradient I (f ∘ WithMetric.ofWithMetric) y‖ ^ 2) :=
      contMDiff_norm_sq_mgradient (I := I) (n := ∞)
        (by simpa using hf_sm.comp WithMetric.contMDiff_ofWithMetric)
    exact h1.comp WithMetric.contMDiff_toWithMetric
  let φ : M → ℝ := fun x ↦
    1 + ‖mgradient I (f ∘ WithMetric.ofWithMetric : WithMetric g₀ → ℝ)
      (WithMetric.toWithMetric g₀ x)‖ ^ 2
  have hφ : ContMDiff I 𝓘(ℝ) ∞ φ := contMDiff_const.add hgrad_sq_sm
  have hφ_pos : ∀ x : M, 0 < φ x := fun x ↦ by positivity
  let g := g₀.rescale φ hφ hφ_pos
  refine ⟨g, ?_⟩
  let _ : MetricSpace (WithMetric g) := MetricSpace.ofRiemannianMetric I (WithMetric g)
  have hproper : ProperSpace (WithMetric g) := by
    refine ⟨fun x r ↦ ?_⟩
    have hsub : closedBall x r ⊆
        (f ∘ WithMetric.ofWithMetric) ⁻¹' Icc (f x.ofWithMetric - r) (f x.ofWithMetric + r) := by
      intro y hy
      rw [mem_closedBall, dist_comm] at hy
      have hlip : ENNReal.ofReal |f y.ofWithMetric - f x.ofWithMetric| ≤
          riemannianEDist I x y := by
        have h := ofReal_abs_sub_le_riemannianEDist_rescale g₀ f hf_sm hφ hφ_pos
          (fun _ ↦ le_rfl) x.ofWithMetric y.ofWithMetric
        simpa only [WithMetric.toWithMetric_ofWithMetric] using h
      have hdist : |f y.ofWithMetric - f x.ofWithMetric| ≤ dist x y := by
        rw [IsRiemannianManifold.dist_eq_toReal_riemannianEDist I x y]
        have h1 := ENNReal.toReal_mono (riemannianEDist_ne_top I x y) hlip
        rwa [ENNReal.toReal_ofReal (abs_nonneg _)] at h1
      have habs : |f y.ofWithMetric - f x.ofWithMetric| ≤ r := hdist.trans hy
      rw [abs_le] at habs
      simp only [mem_preimage, Function.comp_apply, mem_Icc]
      exact ⟨by linarith, by linarith⟩
    have hcomp_pre : IsCompact ((f ∘ WithMetric.ofWithMetric : WithMetric g → ℝ) ⁻¹'
        Icc (f x.ofWithMetric - r) (f x.ofWithMetric + r)) := by
      have hprop : IsProperMap (f ∘ WithMetric.ofWithMetric : WithMetric g → ℝ) := by
        rw [← WithMetric.coe_homeomorph (g := g)]
        exact hf_proper.comp (WithMetric.homeomorph g).isProperMap
      exact hprop.isCompact_preimage isCompact_Icc
    exact hcomp_pre.of_isClosed_subset isClosed_closedBall hsub
  exact ⟨hproper, complete_of_proper⟩

end NomizuOzeki

/-! ### 2. Lorentzian Product Spacetimes `(M × ℝ, g_M ⊕ (-dt²), ∂_t)` -/

section ProductSpacetime

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The pointwise Lorentzian product bilinear form `(v, w) ↦ g_M x v.1 w.1 - v.2 * w.2` on
`T_{(x, t)} (M × ℝ)`. -/
private def lorentzProdBilin
    (g_M : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (p : M × ℝ) :
    TangentSpace (I.prod 𝓘(ℝ, ℝ)) p →L[ℝ] TangentSpace (I.prod 𝓘(ℝ, ℝ)) p →L[ℝ] ℝ :=
  let e := tangentSpaceProdEquiv (I := I) (J := 𝓘(ℝ, ℝ)) p
  let fstL : (TangentSpace I p.1 × TangentSpace 𝓘(ℝ, ℝ) p.2) →L[ℝ] TangentSpace I p.1 :=
    ContinuousLinearMap.fst ℝ (TangentSpace I p.1) (TangentSpace 𝓘(ℝ, ℝ) p.2)
  let sndL : (TangentSpace I p.1 × TangentSpace 𝓘(ℝ, ℝ) p.2) →L[ℝ] ℝ :=
    (NormedSpace.fromTangentSpace p.2).toContinuousLinearMap.comp
      (ContinuousLinearMap.snd ℝ (TangentSpace I p.1) (TangentSpace 𝓘(ℝ, ℝ) p.2))
  let b₁ := (ContinuousLinearMap.precomp ℝ fstL).comp ((g_M.inner p.1).comp fstL)
  let b₂ := sndL.smulRight sndL
  (ContinuousLinearMap.precomp ℝ e.toContinuousLinearMap).comp
    ((b₁ - b₂).comp e.toContinuousLinearMap)

private theorem lorentzProdBilin_apply
    (g_M : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (p : M × ℝ) (v w : TangentSpace (I.prod 𝓘(ℝ, ℝ)) p) :
    lorentzProdBilin g_M p v w =
      g_M.inner p.1 (tangentSpaceProdEquiv (I := I) (J := 𝓘(ℝ, ℝ)) p v).1
          (tangentSpaceProdEquiv (I := I) (J := 𝓘(ℝ, ℝ)) p w).1 -
        NormedSpace.fromTangentSpace p.2
            (tangentSpaceProdEquiv (I := I) (J := 𝓘(ℝ, ℝ)) p v).2 *
          NormedSpace.fromTangentSpace p.2
            (tangentSpaceProdEquiv (I := I) (J := 𝓘(ℝ, ℝ)) p w).2 := by
  simp only [lorentzProdBilin, ContinuousLinearMap.comp_apply, ContinuousLinearMap.precomp_apply,
    sub_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    ContinuousLinearMap.smulRight_apply, smul_apply, smul_eq_mul, ContinuousLinearEquiv.coe_coe]

/-- Smoothness of the Lorentzian product bilinear form section on `M × ℝ`. -/
private theorem contMDiff_lorentzProdBilin
    (g_M : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)) :
    ContMDiff (I.prod 𝓘(ℝ, ℝ)) ((I.prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, E × ℝ →L[ℝ] E × ℝ →L[ℝ] ℝ)) ∞
      (fun p ↦ TotalSpace.mk' (E × ℝ →L[ℝ] E × ℝ →L[ℝ] ℝ) p (lorentzProdBilin g_M p)) := by
  intro p₀
  rw [contMDiffAt_section_iff]
  have h₁ := g_M.contMDiff p₀.1
  rw [contMDiffAt_section_iff] at h₁
  let negMul : ℝ →L[ℝ] ℝ →L[ℝ] ℝ :=
    -(ContinuousLinearMap.id ℝ ℝ).smulRight (ContinuousLinearMap.id ℝ ℝ)
  have hfst_sm : ContMDiffAt (I.prod 𝓘(ℝ, ℝ)) I ∞ (Prod.fst : M × ℝ → M) p₀ :=
    contMDiff_fst.contMDiffAt
  have h := contMDiffAt_const (c := (ContinuousLinearMap.coprodEquivL ℝ :
      ((E →L[ℝ] ℝ) × (ℝ →L[ℝ] ℝ)) ≃L[ℝ] (E × ℝ →L[ℝ] ℝ)).toContinuousLinearMap)
    |>.clm_comp ((h₁.comp p₀ hfst_sm).clm_prodMap (contMDiffAt_const (c := negMul)))
  apply h.congr_of_eventuallyEq
  filter_upwards [(trivializationAt (E × ℝ) (TangentSpace (I.prod 𝓘(ℝ, ℝ)) : M × ℝ → Type _)
    p₀).open_baseSet.mem_nhds (mem_baseSet_trivializationAt (E × ℝ)
      (TangentSpace (I.prod 𝓘(ℝ, ℝ)) : M × ℝ → Type _) p₀)] with q hq
  have hq₁ : q.1 ∈ (trivializationAt E (TangentSpace I : M → Type _) p₀.1).baseSet := by
    simp only [TangentBundle.trivializationAt_baseSet] at hq ⊢; exact hq.1
  have hq₂ : q.2 ∈ (trivializationAt ℝ (TangentSpace 𝓘(ℝ, ℝ) : ℝ → Type _) p₀.2).baseSet := by
    simp
  refine ContinuousLinearMap.ext fun v ↦ ContinuousLinearMap.ext fun w ↦ ?_
  simp only [hom_trivializationAt_apply]
  rw [inCoordinates_apply_eq₂ hq hq (by simp)]
  simp only [Function.comp_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_prodMap', ContinuousLinearEquiv.coe_coe, Prod.map_fst, Prod.map_snd,
    ContinuousLinearMap.coprodEquivL_apply_apply]
  rw [inCoordinates_apply_eq₂ hq₁ hq₁ (by simp)]
  simp only [Trivial.fiberBundle_trivializationAt', Trivial.linearMapAt_trivialization,
    LinearMap.id_apply, lorentzProdBilin_apply]
  rw [← Trivialization.symmL_apply (R := ℝ) _ hq, ← Trivialization.symmL_apply (R := ℝ) _ hq,
    ← Trivialization.symmL_apply (R := ℝ) _ hq₁, ← Trivialization.symmL_apply (R := ℝ) _ hq₁]
  have hq' : q ∈ (chartAt (ModelProd H ℝ) p₀).source := by simpa using hq
  rw [tangentSpaceProdEquiv_symmL_trivializationAt (I := I) (J := 𝓘(ℝ, ℝ)) hq',
    tangentSpaceProdEquiv_symmL_trivializationAt (I := I) (J := 𝓘(ℝ, ℝ)) hq']
  have hsymm₂ (r : ℝ) :
      NormedSpace.fromTangentSpace q.2
        ((trivializationAt ℝ (TangentSpace 𝓘(ℝ, ℝ)) p₀.2).symmL ℝ q.2 r) = r := by
    rw [Trivialization.symmL_apply _ hq₂]
    have hs := (trivializationAt ℝ (TangentSpace 𝓘(ℝ, ℝ)) p₀.2).symm_apply_apply_mk hq₂
      ((NormedSpace.fromTangentSpace q.2).symm r)
    rw [trivializationAt_model_space_apply] at hs
    exact congrArg (NormedSpace.fromTangentSpace q.2) hs
  rw [hsymm₂ v.2, hsymm₂ w.2]
  simp only [negMul, neg_apply, ContinuousLinearMap.smulRight_apply, smul_apply,
    ContinuousLinearMap.id_apply, smul_eq_mul]
  ring

/-- The **Lorentzian product metric** `g_M ⊕ (-dt²)` on `M × ℝ` associated to a smooth Riemannian
metric `g_M` on `M`. -/
def lorentzProdMetric
    (g_M : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)) :
    ContMDiffNondegenerateMetric (I := I.prod 𝓘(ℝ, ℝ)) (M := M × ℝ) where
  toContMDiffSection :=
    { toFun := lorentzProdBilin g_M
      contMDiff_toFun := contMDiff_lorentzProdBilin g_M }
  symm p := ⟨fun v w ↦ by
    change lorentzProdBilin g_M p v w = lorentzProdBilin g_M p w v
    rw [lorentzProdBilin_apply, lorentzProdBilin_apply, g_M.symm, mul_comm]⟩
  nondegenerate p := by
    refine ⟨fun v hv ↦ ?_, fun v hv ↦ ?_⟩
    · apply (tangentSpaceProdEquiv (I := I) (J := 𝓘(ℝ, ℝ)) p).injective
      rw [map_zero]
      have h1 : (tangentSpaceProdEquiv (I := I) (J := 𝓘(ℝ, ℝ)) p v).1 = 0 := by
        by_contra hne
        have h := hv ((tangentSpaceProdEquiv (I := I) (J := 𝓘(ℝ, ℝ)) p).symm
          ((tangentSpaceProdEquiv (I := I) (J := 𝓘(ℝ, ℝ)) p v).1, (0 : TangentSpace 𝓘(ℝ, ℝ) p.2)))
        change lorentzProdBilin g_M p v _ = 0 at h
        rw [lorentzProdBilin_apply, ContinuousLinearEquiv.apply_symm_apply] at h
        simp only [map_zero, mul_zero, sub_zero] at h
        exact (g_M.pos p.1 _ hne).ne' h
      have h2 : (tangentSpaceProdEquiv (I := I) (J := 𝓘(ℝ, ℝ)) p v).2 = 0 := by
        have h := hv ((tangentSpaceProdEquiv (I := I) (J := 𝓘(ℝ, ℝ)) p).symm
          (0, (NormedSpace.fromTangentSpace p.2).symm 1))
        change lorentzProdBilin g_M p v _ = 0 at h
        rw [lorentzProdBilin_apply, ContinuousLinearEquiv.apply_symm_apply,
          ContinuousLinearEquiv.apply_symm_apply] at h
        simp only [map_zero, zero_sub, mul_one, neg_eq_zero] at h
        exact (NormedSpace.fromTangentSpace p.2).injective (h.trans (map_zero _).symm)
      exact Prod.ext h1 h2
    · apply (tangentSpaceProdEquiv (I := I) (J := 𝓘(ℝ, ℝ)) p).injective
      rw [map_zero]
      have h1 : (tangentSpaceProdEquiv (I := I) (J := 𝓘(ℝ, ℝ)) p v).1 = 0 := by
        by_contra hne
        have h := hv ((tangentSpaceProdEquiv (I := I) (J := 𝓘(ℝ, ℝ)) p).symm
          ((tangentSpaceProdEquiv (I := I) (J := 𝓘(ℝ, ℝ)) p v).1, (0 : TangentSpace 𝓘(ℝ, ℝ) p.2)))
        change lorentzProdBilin g_M p _ v = 0 at h
        rw [lorentzProdBilin_apply, ContinuousLinearEquiv.apply_symm_apply] at h
        simp only [map_zero, zero_mul, sub_zero] at h
        exact (g_M.pos p.1 _ hne).ne' h
      have h2 : (tangentSpaceProdEquiv (I := I) (J := 𝓘(ℝ, ℝ)) p v).2 = 0 := by
        have h := hv ((tangentSpaceProdEquiv (I := I) (J := 𝓘(ℝ, ℝ)) p).symm
          (0, (NormedSpace.fromTangentSpace p.2).symm 1))
        change lorentzProdBilin g_M p _ v = 0 at h
        rw [lorentzProdBilin_apply, ContinuousLinearEquiv.apply_symm_apply,
          ContinuousLinearEquiv.apply_symm_apply] at h
        simp only [map_zero, zero_apply, zero_sub, one_mul, neg_eq_zero] at h
        exact (NormedSpace.fromTangentSpace p.2).injective (h.trans (map_zero _).symm)
      exact Prod.ext h1 h2

/-- Evaluation of `lorentzProdMetric g_M` on tangent vectors of `M × ℝ`. -/
@[simp]
theorem lorentzProdMetric_apply
    (g_M : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (p : M × ℝ) (v w : TangentSpace (I.prod 𝓘(ℝ, ℝ)) p) :
    lorentzProdMetric g_M p v w =
      g_M.inner p.1 (tangentSpaceProdEquiv (I := I) (J := 𝓘(ℝ, ℝ)) p v).1
          (tangentSpaceProdEquiv (I := I) (J := 𝓘(ℝ, ℝ)) p w).1 -
        NormedSpace.fromTangentSpace p.2
            (tangentSpaceProdEquiv (I := I) (J := 𝓘(ℝ, ℝ)) p v).2 *
          NormedSpace.fromTangentSpace p.2
            (tangentSpaceProdEquiv (I := I) (J := 𝓘(ℝ, ℝ)) p w).2 :=
  lorentzProdBilin_apply g_M p v w

/-- The standard future time orientation `∂_t = (0, 1)` on the Lorentzian product spacetime
`(M × ℝ, g_M ⊕ (-dt²))`. -/
def lorentzProdTimeOrientation
    (g_M : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)) :
    TimeOrientation (lorentzProdMetric g_M) where
  timeField :=
    { toFun := prodVectorField (I := I) (J := 𝓘(ℝ, ℝ))
        (fun x : M ↦ (0 : TangentSpace I x))
        (fun t : ℝ ↦ (NormedSpace.fromTangentSpace t).symm 1)
      contMDiff_toFun := by
        have hzero : ContMDiff I I.tangent ∞
            (fun x : M ↦ TotalSpace.mk' E x (0 : TangentSpace I x)) := fun x₀ ↦ by
          rw [contMDiffAt_section_iff]
          refine (contMDiffAt_const (c := (0 : E))).congr_of_eventuallyEq ?_
          filter_upwards
            [(trivializationAt E (TangentSpace I : M → Type _) x₀).open_baseSet.mem_nhds
              (mem_baseSet_trivializationAt E (TangentSpace I : M → Type _) x₀)] with y hy
          exact (trivializationAt E (TangentSpace I : M → Type _) x₀).linear ℝ hy |>.map_zero
        have hone : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ).tangent ∞
            (fun t : ℝ ↦ TotalSpace.mk' ℝ (E := TangentSpace 𝓘(ℝ, ℝ)) t
              ((NormedSpace.fromTangentSpace t).symm 1)) := fun t₀ ↦ by
          rw [contMDiffAt_section_iff]
          exact (contMDiffAt_const (c := (1 : ℝ))).congr_of_eventuallyEq
            (Filter.Eventually.of_forall fun t ↦ by
              change ((trivializationAt ℝ (TangentSpace 𝓘(ℝ, ℝ)) t₀)
                ⟨t, (NormedSpace.fromTangentSpace t).symm 1⟩).2 = (1 : ℝ)
              rw [trivializationAt_model_space_apply]; rfl)
        exact contMDiff_prodVectorField hzero hone }
  timelike p := by
    change lorentzProdMetric g_M p
      (prodVectorField (I := I) (J := 𝓘(ℝ, ℝ)) (fun x : M ↦ (0 : TangentSpace I x))
        (fun t : ℝ ↦ (NormedSpace.fromTangentSpace t).symm 1) p)
      (prodVectorField (I := I) (J := 𝓘(ℝ, ℝ)) (fun x : M ↦ (0 : TangentSpace I x))
        (fun t : ℝ ↦ (NormedSpace.fromTangentSpace t).symm 1) p) < 0
    rw [lorentzProdMetric_apply, tangentSpaceProdEquiv_prodVectorField]
    simp

/-- Components of `lorentzProdTimeOrientation g_M` under `tangentSpaceProdEquiv`. -/
theorem tangentSpaceProdEquiv_lorentzProdTimeOrientation
    (g_M : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)) (p : M × ℝ) :
    tangentSpaceProdEquiv (I := I) (J := 𝓘(ℝ, ℝ)) p (lorentzProdTimeOrientation g_M p) =
      (0, (NormedSpace.fromTangentSpace p.2).symm 1) :=
  tangentSpaceProdEquiv_prodVectorField _ _ p

/-- Pairing `lorentzProdTimeOrientation g_M` with a tangent vector `v` gives `-v.2`. -/
theorem lorentzProdMetric_timeOrientation_apply
    (g_M : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (p : M × ℝ) (v : TangentSpace (I.prod 𝓘(ℝ, ℝ)) p) :
    lorentzProdMetric g_M p (lorentzProdTimeOrientation g_M p) v =
      -(NormedSpace.fromTangentSpace p.2
        (tangentSpaceProdEquiv (I := I) (J := 𝓘(ℝ, ℝ)) p v).2) := by
  rw [lorentzProdMetric_apply, tangentSpaceProdEquiv_lorentzProdTimeOrientation]
  simp

/-- A tangent vector `v` on `M × ℝ` is future-causal for `lorentzProdTimeOrientation g_M` iff
`g_M(v.1, v.1) ≤ v.2 ^ 2` and `0 < v.2`. -/
theorem isFutureCausalVector_lorentzProd_iff
    (g_M : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (p : M × ℝ) (v : TangentSpace (I.prod 𝓘(ℝ, ℝ)) p) :
    IsFutureCausalVector (lorentzProdTimeOrientation g_M) p v ↔
      g_M.inner p.1 (tangentSpaceProdEquiv (I := I) (J := 𝓘(ℝ, ℝ)) p v).1
          (tangentSpaceProdEquiv (I := I) (J := 𝓘(ℝ, ℝ)) p v).1 ≤
        (NormedSpace.fromTangentSpace p.2
          (tangentSpaceProdEquiv (I := I) (J := 𝓘(ℝ, ℝ)) p v).2) ^ 2 ∧
      0 < NormedSpace.fromTangentSpace p.2
        (tangentSpaceProdEquiv (I := I) (J := 𝓘(ℝ, ℝ)) p v).2 := by
  rw [isFutureCausalVector_iff, lorentzProdMetric_apply, lorentzProdMetric_timeOrientation_apply]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨by nlinarith, by linarith⟩
  · rintro ⟨h1, h2⟩; exact ⟨by nlinarith, by linarith⟩

/-- **Signature of a Lorentzian product metric**: `(M × ℝ, g_M ⊕ (-dt²))` has Lorentzian signature
`(dim M, 1)` everywhere. -/
theorem isLorentzianMetric_lorentzProdMetric [FiniteDimensional ℝ E]
    (g_M : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)) :
    IsLorentzianMetric (Module.finrank ℝ E) (lorentzProdMetric g_M) := by
  rw [isLorentzianMetric_iff]
  intro p
  let Q₁ : QuadraticForm ℝ (TangentSpace I p.1) := (g_M.inner p.1).toBilinForm.toQuadraticMap
  let Qsq : QuadraticForm ℝ ℝ := QuadraticMap.sq (R := ℝ)
  let Q₂ : QuadraticForm ℝ ℝ := -Qsq
  let eL : TangentSpace (I.prod 𝓘(ℝ, ℝ)) p ≃ₗ[ℝ] (TangentSpace I p.1 × ℝ) :=
    (tangentSpaceProdEquiv (I := I) (J := 𝓘(ℝ, ℝ)) p).toLinearEquiv.trans
      ((LinearEquiv.refl ℝ (TangentSpace I p.1)).prodCongr
        (NormedSpace.fromTangentSpace p.2).toLinearEquiv)
  let e : ((lorentzProdMetric g_M p).toBilinForm.toQuadraticMap).IsometryEquiv (Q₁.prod Q₂) :=
    { toLinearEquiv := eL
      map_app' := fun v ↦ by
        change lorentzProdMetric g_M p v v =
          g_M.inner p.1 (tangentSpaceProdEquiv (I := I) (J := 𝓘(ℝ, ℝ)) p v).1
              (tangentSpaceProdEquiv (I := I) (J := 𝓘(ℝ, ℝ)) p v).1 +
            -(NormedSpace.fromTangentSpace p.2
                (tangentSpaceProdEquiv (I := I) (J := 𝓘(ℝ, ℝ)) p v).2 *
              NormedSpace.fromTangentSpace p.2
                (tangentSpaceProdEquiv (I := I) (J := 𝓘(ℝ, ℝ)) p v).2)
        rw [lorentzProdMetric_apply]; ring }
  have hpd₁ : Q₁.PosDef := fun v hv ↦ by
    change 0 < g_M.inner p.1 v v; exact g_M.pos p.1 v hv
  have hneg₁ : sigNeg Q₁ = 0 :=
    ((QuadraticForm.posDef_iff_sigNeg_eq_zero_and_radical_eq_bot Q₁).mp hpd₁).1
  have hpos₁ : sigPos Q₁ = Module.finrank ℝ E := by
    have hnd₁ : Q₁.Nondegenerate := QuadraticMap.nondegenerate_iff_radical_eq_bot.mpr
      ((QuadraticForm.posDef_iff_sigNeg_eq_zero_and_radical_eq_bot Q₁).mp hpd₁).2
    have hsum := QuadraticForm.sigPos_add_sigNeg_of_nondegenerate Q₁ hnd₁
    have hrank : Module.finrank ℝ (TangentSpace I p.1) = Module.finrank ℝ E := rfl
    rw [hneg₁, hrank] at hsum; omega
  have hpd₂ : Qsq.PosDef := fun r hr ↦ by
    change (0 : ℝ) < r * r; exact mul_self_pos.mpr hr
  have hneg₂ : sigNeg Qsq = 0 :=
    ((QuadraticForm.posDef_iff_sigNeg_eq_zero_and_radical_eq_bot Qsq).mp hpd₂).1
  have hpos₂ : sigPos Qsq = 1 := by
    have hnd₂ : Qsq.Nondegenerate := QuadraticMap.nondegenerate_iff_radical_eq_bot.mpr
      ((QuadraticForm.posDef_iff_sigNeg_eq_zero_and_radical_eq_bot Qsq).mp hpd₂).2
    have hsum := QuadraticForm.sigPos_add_sigNeg_of_nondegenerate Qsq hnd₂
    have hrank : Module.finrank ℝ ℝ = 1 := Module.finrank_self ℝ
    rw [hneg₂, hrank] at hsum; omega
  refine Prod.ext ?_ ?_
  · rw [ContMDiffNondegenerateMetric.signature_fst, QuadraticMap.Equivalent.sigPos_eq ⟨e⟩,
      QuadraticForm.sigPos_prod]
    change sigPos Q₁ + sigPos (-Qsq) = Module.finrank ℝ E
    rw [sigPos_neg, hpos₁, hneg₂, add_zero]
  · rw [ContMDiffNondegenerateMetric.signature_snd, QuadraticMap.Equivalent.sigNeg_eq ⟨e⟩,
      QuadraticForm.sigNeg_prod]
    change sigNeg Q₁ + sigNeg (-Qsq) = 1
    rw [sigNeg_neg, hneg₁, hpos₂, zero_add]

omit [IsManifold I ∞ M] in
/-- Helper: decomposing the velocity of a smooth curve `γ : ℝ → M × ℝ` within an interval `s`
into its `M`-component and `ℝ`-component. -/
private theorem tangentSpaceProdEquiv_curveVelocityWithin
    {γ : ℝ → M × ℝ} {s : Set ℝ} {t : ℝ}
    (hγ : MDifferentiableWithinAt 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, ℝ)) γ s t)
    (hs : UniqueDiffWithinAt ℝ s t) :
    tangentSpaceProdEquiv (I := I) (J := 𝓘(ℝ, ℝ)) (γ t)
        (curveVelocityWithin (I.prod 𝓘(ℝ, ℝ)) γ s t) =
      (curveVelocityWithin I (Prod.fst ∘ γ) s t,
        (NormedSpace.fromTangentSpace (γ t).2).symm (derivWithin (Prod.snd ∘ γ) s t)) := by
  have h1 : (tangentSpaceProdEquiv (I := I) (J := 𝓘(ℝ, ℝ)) (γ t)
      (curveVelocityWithin (I.prod 𝓘(ℝ, ℝ)) γ s t)).1 =
      curveVelocityWithin I (Prod.fst ∘ γ) s t := by
    rw [tangentSpaceProdEquiv_apply,
      curveVelocityWithin_map (hasMFDerivAt_fst (γ t)).mdifferentiableAt hs hγ, mfderiv_fst]
    rfl
  have h2 : (tangentSpaceProdEquiv (I := I) (J := 𝓘(ℝ, ℝ)) (γ t)
      (curveVelocityWithin (I.prod 𝓘(ℝ, ℝ)) γ s t)).2 =
      (NormedSpace.fromTangentSpace (γ t).2).symm (derivWithin (Prod.snd ∘ γ) s t) := by
    have hvel2 : curveVelocityWithin 𝓘(ℝ, ℝ) (Prod.snd ∘ γ) s t =
        (NormedSpace.fromTangentSpace (γ t).2).symm (derivWithin (Prod.snd ∘ γ) s t) :=
      curveVelocityWithin_eq_derivWithin
    rw [tangentSpaceProdEquiv_apply, ← hvel2,
      curveVelocityWithin_map (hasMFDerivAt_snd (γ t)).mdifferentiableAt hs hγ, mfderiv_snd]
    rfl
  exact Prod.ext h1 h2

/-- Along any future-pointing causal curve `γ : ℝ → M × ℝ` on `[a, b]` for
`lorentzProdTimeOrientation g_M`, the time coordinate strictly increases and the Riemannian
extended distance between the spatial endpoints is bounded by the elapsed time `γ(b).2 - γ(a).2`. -/
theorem time_lt_and_riemannianEDist_le_of_isFutureCausalCurveOn [FiniteDimensional ℝ E]
    (g_M : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    {γ : ℝ → M × ℝ} {a b : ℝ}
    (hγ : IsFutureCausalCurveOn (lorentzProdTimeOrientation g_M) γ a b) :
    (γ a).2 < (γ b).2 ∧
      riemannianEDist I (WithMetric.toWithMetric g_M (γ a).1)
        (WithMetric.toWithMetric g_M (γ b).1) ≤ ENNReal.ofReal ((γ b).2 - (γ a).2) := by
  refine hγ.induction_on
    (P := fun u v ↦ (γ u).2 < (γ v).2 ∧
      riemannianEDist I (WithMetric.toWithMetric g_M (γ u).1)
        (WithMetric.toWithMetric g_M (γ v).1) ≤ ENNReal.ofReal ((γ v).2 - (γ u).2)) ?_ ?_
  · intro u v huv hsm hvel
    have hsm₁ : ContMDiffOn 𝓘(ℝ, ℝ) I ∞ (Prod.fst ∘ γ) (Icc u v) :=
      contMDiff_fst.comp_contMDiffOn hsm
    have hsm₂ : ContDiffOn ℝ ∞ (Prod.snd ∘ γ) (Icc u v) :=
      contMDiffOn_iff_contDiffOn.mp (contMDiff_snd.comp_contMDiffOn hsm)
    have hvel_split : ∀ t ∈ Icc u v,
        g_M.inner (γ t).1 (curveVelocityWithin I (Prod.fst ∘ γ) (Icc u v) t)
          (curveVelocityWithin I (Prod.fst ∘ γ) (Icc u v) t) ≤
          (derivWithin (Prod.snd ∘ γ) (Icc u v) t) ^ 2 ∧
        0 < derivWithin (Prod.snd ∘ γ) (Icc u v) t := by
      intro t ht
      have h := (isFutureCausalVector_lorentzProd_iff g_M (γ t) _).mp (hvel t ht)
      rw [tangentSpaceProdEquiv_curveVelocityWithin (hsm.mdifferentiableOn (by simp) t ht)
        (uniqueDiffOn_Icc huv t ht), ContinuousLinearEquiv.apply_symm_apply] at h
      exact h
    have ht_lt : (γ u).2 < (γ v).2 := by
      have hmono := strictMonoOn_of_deriv_pos (convex_Icc u v) hsm₂.continuousOn fun t ht ↦ by
        rw [interior_Icc] at ht
        rw [← derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2)]
        exact (hvel_split t (Ioo_subset_Icc_self ht)).2
      exact hmono (left_mem_Icc.mpr huv.le) (right_mem_Icc.mpr huv.le) huv
    refine ⟨ht_lt, ?_⟩
    let α : ℝ → WithMetric g_M := WithMetric.toWithMetric g_M ∘ Prod.fst ∘ γ
    have hα_sm : ContMDiffOn 𝓘(ℝ, ℝ) I 1 α (Icc u v) :=
      (WithMetric.contMDiff_toWithMetric.comp_contMDiffOn hsm₁).of_le (by simp)
    have hlen : riemannianEDist I (α u) (α v) ≤ pathELength I α u v :=
      riemannianEDist_le_pathELength hα_sm rfl rfl huv.le
    refine hlen.trans ?_
    rw [pathELength_eq_lintegral_mfderiv_Ioo]
    have hβ'_cont : ContinuousOn (derivWithin (Prod.snd ∘ γ) (Icc u v)) (Icc u v) :=
      hsm₂.continuousOn_derivWithin (uniqueDiffOn_Icc huv) (by simp)
    have hftc : ∫ t in u..v, derivWithin (Prod.snd ∘ γ) (Icc u v) t = (γ v).2 - (γ u).2 := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le huv.le hsm₂.continuousOn ?_
        (hβ'_cont.intervalIntegrable_of_Icc huv.le)
      intro t ht
      have hda : DifferentiableAt ℝ (Prod.snd ∘ γ) t :=
        (hsm₂.differentiableOn (by simp) t (Ioo_subset_Icc_self ht)).differentiableAt
          (Icc_mem_nhds ht.1 ht.2)
      rw [derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2)]
      exact hda.hasDerivAt
    have hpos_int : ∫ t in Ioo u v, ‖derivWithin (Prod.snd ∘ γ) (Icc u v) t‖ =
        (γ v).2 - (γ u).2 := by
      rw [← hftc, intervalIntegral.integral_of_le huv.le,
        MeasureTheory.integral_Ioc_eq_integral_Ioo]
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
      rw [Real.norm_of_nonneg (hvel_split t (Ioo_subset_Icc_self ht)).2.le]
    have hint_eq : ENNReal.ofReal ((γ v).2 - (γ u).2) =
        ∫⁻ t in Ioo u v, ‖derivWithin (Prod.snd ∘ γ) (Icc u v) t‖ₑ := by
      rw [← hpos_int, MeasureTheory.ofReal_integral_norm_eq_lintegral_eNorm
        ((hβ'_cont.integrableOn_Icc).mono_set Ioo_subset_Icc_self)]
    rw [hint_eq]
    refine MeasureTheory.setLIntegral_mono' measurableSet_Ioo fun t ht ↦ ?_
    have hnorm_eq : ‖mfderiv 𝓘(ℝ, ℝ) I α t 1‖ₑ = ENNReal.ofReal ‖curveVelocity I α t‖ := by
      rw [ofReal_norm, curveVelocity_apply]; rfl
    rw [hnorm_eq, ← ofReal_norm]
    refine ENNReal.ofReal_le_ofReal ?_
    have hvel_with : mfderiv I I WithMetric.ofWithMetric (α t) (curveVelocity I α t) =
        curveVelocityWithin I (Prod.fst ∘ γ) (Icc u v) t := by
      have h1 : curveVelocity I α t = curveVelocityWithin I α (Icc u v) t :=
        (curveVelocityWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2)).symm
      have hfun : WithMetric.ofWithMetric ∘ α = Prod.fst ∘ γ := funext fun r ↦ by simp [α]
      rw [h1, ← hfun, curveVelocityWithin_map
        (WithMetric.contMDiff_ofWithMetric.mdifferentiable one_ne_zero _)
        (uniqueDiffOn_Icc huv t (Ioo_subset_Icc_self ht))
        (hα_sm.mdifferentiableOn one_ne_zero t (Ioo_subset_Icc_self ht))]
    have hnorm_sq : ‖curveVelocity I α t‖ ^ 2 =
        g_M.inner (γ t).1 (curveVelocityWithin I (Prod.fst ∘ γ) (Icc u v) t)
          (curveVelocityWithin I (Prod.fst ∘ γ) (Icc u v) t) := by
      rw [← real_inner_self_eq_norm_sq, WithMetric.inner_def, hvel_with]; rfl
    have hle := (hvel_split t (Ioo_subset_Icc_self ht)).1
    have hpos := (hvel_split t (Ioo_subset_Icc_self ht)).2
    rw [Real.norm_of_nonneg hpos.le]
    nlinarith [norm_nonneg (curveVelocity I α t)]
  · intro u v w _ _ ih₁ ih₂
    refine ⟨ih₁.1.trans ih₂.1, ?_⟩
    calc riemannianEDist I (WithMetric.toWithMetric g_M (γ u).1)
            (WithMetric.toWithMetric g_M (γ w).1)
        ≤ riemannianEDist I (WithMetric.toWithMetric g_M (γ u).1)
            (WithMetric.toWithMetric g_M (γ v).1) +
          riemannianEDist I (WithMetric.toWithMetric g_M (γ v).1)
            (WithMetric.toWithMetric g_M (γ w).1) := riemannianEDist_triangle
      _ ≤ ENNReal.ofReal ((γ v).2 - (γ u).2) + ENNReal.ofReal ((γ w).2 - (γ v).2) :=
          add_le_add ih₁.2 ih₂.2
      _ = ENNReal.ofReal ((γ w).2 - (γ u).2) := by
          rw [← ENNReal.ofReal_add (sub_nonneg.mpr ih₁.1.le) (sub_nonneg.mpr ih₂.1.le)]
          congr 1; ring

/-- Every Lorentzian product spacetime `(M × ℝ, g_M ⊕ (-dt²), ∂_t)` is causal. -/
theorem isCausalSpacetime_lorentzProdTimeOrientation [FiniteDimensional ℝ E]
    (g_M : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)) :
    IsCausalSpacetime (lorentzProdTimeOrientation g_M) := by
  rw [isCausalSpacetime_iff_no_closed_futureCausalCurve]
  intro γ a b hγ hab
  have hlt := (time_lt_and_riemannianEDist_le_of_isFutureCausalCurveOn g_M hγ).1
  exact hlt.ne (congrArg Prod.snd hab)

/-- **Causal relation on a complete Lorentzian product spacetime**: if `(M, g_M)` is a complete
connected Hausdorff finite-dimensional boundaryless Riemannian manifold, then `(x, t₁) ≤ (y, t₂)`
in `(M × ℝ, g_M ⊕ (-dt²), ∂_t)` if and only if `dist_{g_M}(x, y) ≤ t₂ - t₁`. -/
theorem causalLe_lorentzProd_iff
    [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] [PreconnectedSpace M]
    (g_M : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (hcomp :
      let _ : MetricSpace (WithMetric g_M) := MetricSpace.ofRiemannianMetric I (WithMetric g_M)
      CompleteSpace (WithMetric g_M))
    (x y : M) (t₁ t₂ : ℝ) :
    let _ : MetricSpace (WithMetric g_M) := MetricSpace.ofRiemannianMetric I (WithMetric g_M)
    CausalLe (lorentzProdTimeOrientation g_M) (x, t₁) (y, t₂) ↔
      dist (WithMetric.toWithMetric g_M x) (WithMetric.toWithMetric g_M y) ≤ t₂ - t₁ := by
  let _ : MetricSpace (WithMetric g_M) := MetricSpace.ofRiemannianMetric I (WithMetric g_M)
  have : CompleteSpace (WithMetric g_M) := hcomp
  constructor
  · intro hle
    rw [causalLe_iff] at hle
    rcases hle with heq | ⟨γ, a, b, hγ, ha, hb⟩
    · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩; simp
    · obtain ⟨hlt, hed⟩ := time_lt_and_riemannianEDist_le_of_isFutureCausalCurveOn g_M hγ
      rw [ha, hb] at hlt hed
      rw [IsRiemannianManifold.dist_eq_toReal_riemannianEDist I]
      have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hed
      rwa [ENNReal.toReal_ofReal (sub_nonneg.mpr hlt.le)] at h1
  · intro hle
    rw [causalLe_iff]
    have hdt_nonneg : 0 ≤ t₂ - t₁ :=
      (dist_nonneg (x := WithMetric.toWithMetric g_M x)
        (y := WithMetric.toWithMetric g_M y)).trans hle
    rcases hdt_nonneg.eq_or_lt with hdt | hdt
    · have hdist0 : dist (WithMetric.toWithMetric g_M x) (WithMetric.toWithMetric g_M y) = 0 :=
        le_antisymm (by linarith) dist_nonneg
      have hxy : x = y := WithMetric.toWithMetric_injective g_M (dist_eq_zero.mp hdist0)
      exact Or.inl (Prod.ext hxy (by linarith))
    · have hexp_univ := expDomain_eq_univ_of_completeSpace (I := I) (WithMetric.toWithMetric g_M x)
      obtain ⟨v, hv_exp, hv_norm⟩ := exists_riemannianExp_eq_and_norm_eq_dist hexp_univ
        (WithMetric.toWithMetric g_M y)
      have hgeod_univ : geodesicInterval I (WithMetric g_M) (WithMetric.toWithMetric g_M x) v =
          univ := by
        rw [geodesicInterval_eq_preimage_expDomain, hexp_univ, preimage_univ]
      let α_w : ℝ → WithMetric g_M :=
        maximalGeodesic I (WithMetric g_M) (WithMetric.toWithMetric g_M x) v
      have hα_geo := isGeodesicCurveOnFrom_maximalGeodesic (I := I)
        (WithMetric.toWithMetric g_M x) v
      have hα_sm : ContMDiff 𝓘(ℝ, ℝ) I ∞ α_w := by
        rw [← contMDiffOn_univ, ← hgeod_univ]
        exact hα_geo.isGeodesicCurveOn.contMDiffOn_infty
      let γ : ℝ → M × ℝ := fun s ↦ (WithMetric.ofWithMetric (α_w s), t₁ + s * (t₂ - t₁))
      have hγ_sm : ContMDiff 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, ℝ)) ∞ γ :=
        (WithMetric.contMDiff_ofWithMetric.comp hα_sm).prodMk
          (contMDiff_const.add (contMDiff_id.mul contMDiff_const))
      refine Or.inr ⟨γ, 0, 1, .of_contMDiffOn zero_lt_one hγ_sm.contMDiffOn fun s hs ↦ ?_,
        by simp [γ, α_w], ?_⟩
      · have hmd : MDifferentiableWithinAt 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, ℝ)) γ (Icc 0 1) s :=
          hγ_sm.contMDiffOn.mdifferentiableOn (by simp) s hs
        rw [isFutureCausalVector_lorentzProd_iff,
          tangentSpaceProdEquiv_curveVelocityWithin hmd (uniqueDiffOn_Icc zero_lt_one s hs),
          ContinuousLinearEquiv.apply_symm_apply]
        have hderiv₂ : derivWithin (Prod.snd ∘ γ) (Icc 0 1) s = t₂ - t₁ := by
          have hhd : HasDerivAt (fun r : ℝ ↦ t₁ + r * (t₂ - t₁)) (t₂ - t₁) s := by
            have h1 := ((hasDerivAt_id' s).mul_const (t₂ - t₁)).const_add t₁
            rwa [one_mul] at h1
          exact hhd.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc zero_lt_one s hs)
        rw [hderiv₂]
        refine ⟨?_, hdt⟩
        have hvel₁ : curveVelocityWithin I (Prod.fst ∘ γ) (Icc 0 1) s =
            mfderiv I I WithMetric.ofWithMetric (α_w s)
              (curveVelocityWithin I α_w (geodesicInterval I (WithMetric g_M)
                (WithMetric.toWithMetric g_M x) v) s) := by
          have hmd_α : MDifferentiableAt 𝓘(ℝ, ℝ) I α_w s := hα_sm.mdifferentiable (by simp) s
          have hmd_of : MDifferentiableAt I I (WithMetric.ofWithMetric : WithMetric g_M → M)
              (α_w s) := WithMetric.contMDiff_ofWithMetric.mdifferentiable one_ne_zero (α_w s)
          change curveVelocityWithin I (WithMetric.ofWithMetric ∘ α_w) (Icc 0 1) s = _
          rw [curveVelocityWithin_map hmd_of (uniqueDiffOn_Icc zero_lt_one s hs)
            hmd_α.mdifferentiableWithinAt, hgeod_univ,
            curveVelocityWithin_subset (subset_univ (Icc 0 1))
              (uniqueDiffOn_Icc zero_lt_one s hs) hmd_α.mdifferentiableWithinAt]
        rw [hvel₁]
        have hnorm_vel : g_M.inner (WithMetric.ofWithMetric (α_w s))
            (mfderiv I I WithMetric.ofWithMetric (α_w s)
              (curveVelocityWithin I α_w (geodesicInterval I (WithMetric g_M)
                (WithMetric.toWithMetric g_M x) v) s))
            (mfderiv I I WithMetric.ofWithMetric (α_w s)
              (curveVelocityWithin I α_w (geodesicInterval I (WithMetric g_M)
                (WithMetric.toWithMetric g_M x) v) s)) = ‖v‖ ^ 2 := by
          rw [← WithMetric.inner_def, real_inner_self_eq_norm_sq,
            norm_curveVelocityWithin_maximalGeodesic (hgeod_univ ▸ mem_univ s)]
        change g_M.inner (WithMetric.ofWithMetric (α_w s)) _ _ ≤ (t₂ - t₁) ^ 2
        rw [hnorm_vel, hv_norm]
        nlinarith [dist_nonneg (x := WithMetric.toWithMetric g_M x)
          (y := WithMetric.toWithMetric g_M y)]
      · refine Prod.ext ?_ (by simp [γ])
        change WithMetric.ofWithMetric (maximalGeodesic I (WithMetric g_M)
          (WithMetric.toWithMetric g_M x) v 1) = y
        rw [← riemannianExp_def, hv_exp, WithMetric.ofWithMetric_toWithMetric]

/-- **Global hyperbolicity of complete Lorentzian product spacetimes.** -/
theorem isGloballyHyperbolic_lorentzProd
    [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] [PreconnectedSpace M]
    (g_M : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (hcomp :
      let _ : MetricSpace (WithMetric g_M) := MetricSpace.ofRiemannianMetric I (WithMetric g_M)
      CompleteSpace (WithMetric g_M)) :
    IsGloballyHyperbolic (Module.finrank ℝ E) (lorentzProdMetric g_M)
      (lorentzProdTimeOrientation g_M) := by
  let _ : MetricSpace (WithMetric g_M) := MetricSpace.ofRiemannianMetric I (WithMetric g_M)
  have : CompleteSpace (WithMetric g_M) := hcomp
  have : ProperSpace (WithMetric g_M) := properSpace_of_completeSpace I
  rw [isGloballyHyperbolic_iff]
  refine ⟨isLorentzianMetric_lorentzProdMetric g_M,
    isCausalSpacetime_lorentzProdTimeOrientation g_M, fun p q ↦ ?_⟩
  have hseg_eq : causalSegment (lorentzProdTimeOrientation g_M) p q =
      {z : M × ℝ | dist (WithMetric.toWithMetric g_M p.1) (WithMetric.toWithMetric g_M z.1) ≤
          z.2 - p.2 ∧
        dist (WithMetric.toWithMetric g_M z.1) (WithMetric.toWithMetric g_M q.1) ≤ q.2 - z.2} := by
    ext z
    simp only [causalSegment_def, mem_ofPred_eq]
    have h1 := causalLe_lorentzProd_iff g_M hcomp p.1 z.1 p.2 z.2
    have h2 := causalLe_lorentzProd_iff g_M hcomp z.1 q.1 z.2 q.2
    dsimp only at h1 h2
    rw [h1, h2]
  rw [hseg_eq]
  have hclosed : IsClosed {z : M × ℝ |
      dist (WithMetric.toWithMetric g_M p.1) (WithMetric.toWithMetric g_M z.1) ≤ z.2 - p.2 ∧
      dist (WithMetric.toWithMetric g_M z.1) (WithMetric.toWithMetric g_M q.1) ≤ q.2 - z.2} :=
    (isClosed_le (continuous_const.dist (WithMetric.continuous_toWithMetric.comp continuous_fst))
      (continuous_snd.sub continuous_const)).inter
      (isClosed_le ((WithMetric.continuous_toWithMetric.comp continuous_fst).dist continuous_const)
        (continuous_const.sub continuous_snd))
  have hsub : {z : M × ℝ |
      dist (WithMetric.toWithMetric g_M p.1) (WithMetric.toWithMetric g_M z.1) ≤ z.2 - p.2 ∧
      dist (WithMetric.toWithMetric g_M z.1) (WithMetric.toWithMetric g_M q.1) ≤ q.2 - z.2} ⊆
      (WithMetric.toWithMetric g_M ⁻¹'
        closedBall (WithMetric.toWithMetric g_M p.1) (q.2 - p.2)) ×ˢ Icc p.2 q.2 := by
    intro z ⟨h1, h2⟩
    have hd1 : 0 ≤ dist (WithMetric.toWithMetric g_M p.1) (WithMetric.toWithMetric g_M z.1) :=
      dist_nonneg
    have hd2 : 0 ≤ dist (WithMetric.toWithMetric g_M z.1) (WithMetric.toWithMetric g_M q.1) :=
      dist_nonneg
    refine ⟨?_, by linarith, by linarith⟩
    rw [mem_preimage, mem_closedBall, dist_comm]
    linarith
  have hcomp_box : IsCompact ((WithMetric.toWithMetric g_M ⁻¹'
      closedBall (WithMetric.toWithMetric g_M p.1) (q.2 - p.2)) ×ˢ Icc p.2 q.2) := by
    have hcomp_ball : IsCompact (WithMetric.toWithMetric g_M ⁻¹'
        closedBall (WithMetric.toWithMetric g_M p.1) (q.2 - p.2)) := by
      rw [← WithMetric.coe_homeomorph_symm (g := g_M)]
      exact (WithMetric.homeomorph g_M).symm.isProperMap.isCompact_preimage
        (isCompact_closedBall _ _)
    exact hcomp_ball.prod isCompact_Icc
  exact hcomp_box.of_isClosed_subset hclosed hsub

/-- Every horizontal slice `M × {t₀}` in a Lorentzian product spacetime is a smooth spacelike
embedding. -/
theorem isSpacelikeEmbedding_lorentzProd_slice
    (g_M : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)) (t₀ : ℝ) :
    IsSpacelikeEmbedding (lorentzProdMetric g_M) (J := I) (fun x : M ↦ (x, t₀)) := by
  rw [isSpacelikeEmbedding_iff]
  refine ⟨contMDiff_id.prodMk contMDiff_const, ?_, fun x v hv ↦ ?_⟩
  · have hleft : Function.LeftInverse (Prod.fst : M × ℝ → M) (fun x : M ↦ (x, t₀)) :=
      fun _ ↦ rfl
    exact hleft.isEmbedding continuous_fst (continuous_id.prodMk continuous_const)
  · have h1 : (tangentSpaceProdEquiv (I := I) (J := 𝓘(ℝ, ℝ)) (x, t₀)
        (mfderiv I (I.prod 𝓘(ℝ, ℝ)) (fun y : M ↦ (y, t₀)) x v)).1 = v := by
      rw [tangentSpaceProdEquiv_apply, mfderiv_prod_left]; rfl
    have h2 : (tangentSpaceProdEquiv (I := I) (J := 𝓘(ℝ, ℝ)) (x, t₀)
        (mfderiv I (I.prod 𝓘(ℝ, ℝ)) (fun y : M ↦ (y, t₀)) x v)).2 = 0 := by
      rw [tangentSpaceProdEquiv_apply, mfderiv_prod_left]; rfl
    rw [lorentzProdMetric_apply (p := (x, t₀)), h1, h2]
    simpa only [map_zero, mul_zero, sub_zero] using g_M.pos x v hv

/-- Every horizontal slice `M × {t₀}` in a complete Lorentzian product spacetime is a Cauchy
surface. -/
theorem isCauchySurface_lorentzProd_slice
    [FiniteDimensional ℝ E] [T2Space M] [PreconnectedSpace M]
    (g_M : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (hcomp :
      let _ : MetricSpace (WithMetric g_M) := MetricSpace.ofRiemannianMetric I (WithMetric g_M)
      CompleteSpace (WithMetric g_M))
    (t₀ : ℝ) :
    IsCauchySurface (lorentzProdTimeOrientation g_M) (range fun x : M ↦ (x, t₀)) := by
  let _ : MetricSpace (WithMetric g_M) := MetricSpace.ofRiemannianMetric I (WithMetric g_M)
  have : CompleteSpace (WithMetric g_M) := hcomp
  rw [isCauchySurface_iff]
  intro γ hγ
  rw [isInextendibleFutureCausalCurve_iff] at hγ
  have hstrict : StrictMono (fun s : ℝ ↦ (γ s).2) := fun a b hab ↦
    (time_lt_and_riemannianEDist_le_of_isFutureCausalCurveOn g_M (hγ.1 a b hab)).1
  have hcont : Continuous (fun s : ℝ ↦ (γ s).2) :=
    continuous_snd.comp (continuous_iff_continuousAt.mpr fun s ↦ by
      have h := (hγ.1 (s - 1) (s + 1) (by linarith)).continuousOn
      exact h.continuousAt (Icc_mem_nhds (by linarith) (by linarith)))
  have hlip : ∀ a b : ℝ, a ≤ b →
      dist (WithMetric.toWithMetric g_M (γ a).1) (WithMetric.toWithMetric g_M (γ b).1) ≤
        (γ b).2 - (γ a).2 := by
    intro a b hab
    rcases hab.eq_or_lt with rfl | hlt
    · simp
    · obtain ⟨ht, hed⟩ :=
        time_lt_and_riemannianEDist_le_of_isFutureCausalCurveOn g_M (hγ.1 a b hlt)
      rw [IsRiemannianManifold.dist_eq_toReal_riemannianEDist I]
      have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hed
      rwa [ENNReal.toReal_ofReal (sub_nonneg.mpr ht.le)] at h1
  have htop : ∃ s₁ : ℝ, t₀ ≤ (γ s₁).2 := by
    by_contra h
    push Not at h
    have hbdd : BddAbove (range fun s : ℝ ↦ (γ s).2) := ⟨t₀, by rintro _ ⟨s, rfl⟩; exact (h s).le⟩
    set L := sSup (range fun s : ℝ ↦ (γ s).2)
    have htend₂ : Tendsto (fun s : ℝ ↦ (γ s).2) atTop (𝓝 L) :=
      tendsto_atTop_ciSup hstrict.monotone hbdd
    have hcauchy : CauchySeq (fun n : ℕ ↦ WithMetric.toWithMetric g_M (γ n).1) := by
      rw [Metric.cauchySeq_iff]
      intro ε hε
      obtain ⟨N, hN⟩ :=
        Metric.cauchySeq_iff.mp (htend₂.comp tendsto_natCast_atTop_atTop).cauchySeq ε hε
      refine ⟨N, fun m hm n hn ↦ ?_⟩
      rcases le_total m n with hmn | hnm
      · have hdist := hlip m n (Nat.cast_le.mpr hmn)
        have hlt := hN n hn m hm
        simp only [Function.comp_apply] at hlt
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (hstrict.monotone (Nat.cast_le.mpr hmn)))]
          at hlt
        exact hdist.trans_lt hlt
      · rw [dist_comm]
        have hdist := hlip n m (Nat.cast_le.mpr hnm)
        have hlt := hN m hm n hn
        simp only [Function.comp_apply] at hlt
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (hstrict.monotone (Nat.cast_le.mpr hnm)))]
          at hlt
        exact hdist.trans_lt hlt
    obtain ⟨x_w, hx_tend⟩ := cauchySeq_tendsto_of_complete hcauchy
    have hx_atTop : Tendsto (fun s : ℝ ↦ WithMetric.toWithMetric g_M (γ s).1) atTop (𝓝 x_w) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hx_tend (ε / 2) (half_pos hε)
      obtain ⟨M₁, hM₁⟩ := Metric.tendsto_atTop.mp htend₂ (ε / 2) (half_pos hε)
      refine ⟨max (N₁ : ℝ) M₁, fun s hs ↦ ?_⟩
      obtain ⟨n, hn⟩ := exists_nat_ge (max (N₁ : ℝ) (max s M₁))
      have hnN : N₁ ≤ n := Nat.cast_le.mp ((le_max_left _ _).trans hn)
      have hsn : s ≤ (n : ℝ) := (le_max_left _ _).trans ((le_max_right _ _).trans hn)
      have hds : dist (WithMetric.toWithMetric g_M (γ s).1)
          (WithMetric.toWithMetric g_M (γ n).1) ≤ (γ n).2 - (γ s).2 := hlip s n hsn
      have hγs_le : (γ s).2 ≤ L := le_ciSup hbdd s
      have hγn_le : (γ n).2 ≤ L := le_ciSup hbdd n
      have hs_dist : L - (γ s).2 < ε / 2 := by
        have h := hM₁ s ((le_max_right _ _).trans hs)
        rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hγs_le)] at h
        exact h
      calc dist (WithMetric.toWithMetric g_M (γ s).1) x_w
          ≤ dist (WithMetric.toWithMetric g_M (γ s).1) (WithMetric.toWithMetric g_M (γ n).1) +
            dist (WithMetric.toWithMetric g_M (γ n).1) x_w := dist_triangle _ _ _
        _ < (ε / 2) + (ε / 2) := add_lt_add (by linarith) (hN₁ n hnN)
        _ = ε := add_halves ε
    have h1 : Tendsto (fun s : ℝ ↦ (γ s).1) atTop (𝓝 x_w.ofWithMetric) := by
      simpa only [Function.comp_def, WithMetric.ofWithMetric_toWithMetric] using
        WithMetric.continuous_ofWithMetric.continuousAt.tendsto.comp hx_atTop
    exact hγ.2.1 ⟨(x_w.ofWithMetric, L), by
      simpa only [Prod.mk.eta] using h1.prodMk_nhds htend₂⟩
  have hbot : ∃ s₀ : ℝ, (γ s₀).2 ≤ t₀ := by
    by_contra h
    push Not at h
    have hbdd : BddBelow (range fun s : ℝ ↦ (γ s).2) := ⟨t₀, by rintro _ ⟨s, rfl⟩; exact (h s).le⟩
    set L := sInf (range fun s : ℝ ↦ (γ s).2)
    have htend₂ : Tendsto (fun s : ℝ ↦ (γ s).2) atBot (𝓝 L) :=
      tendsto_atBot_ciInf hstrict.monotone hbdd
    have hcauchy : CauchySeq (fun n : ℕ ↦ WithMetric.toWithMetric g_M (γ (-n : ℝ)).1) := by
      rw [Metric.cauchySeq_iff]
      intro ε hε
      have hneg : Tendsto (fun n : ℕ ↦ -(n : ℝ)) atTop atBot :=
        tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop
      obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp (htend₂.comp hneg).cauchySeq ε hε
      refine ⟨N, fun m hm n hn ↦ ?_⟩
      rcases le_total m n with hmn | hnm
      · rw [dist_comm]
        have hle : -(n : ℝ) ≤ -(m : ℝ) := neg_le_neg (Nat.cast_le.mpr hmn)
        have hdist := hlip (-n) (-m) hle
        have hlt := hN m hm n hn
        simp only [Function.comp_apply] at hlt
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (hstrict.monotone hle))] at hlt
        exact hdist.trans_lt hlt
      · have hle : -(m : ℝ) ≤ -(n : ℝ) := neg_le_neg (Nat.cast_le.mpr hnm)
        have hdist := hlip (-m) (-n) hle
        have hlt := hN n hn m hm
        simp only [Function.comp_apply] at hlt
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (hstrict.monotone hle))] at hlt
        exact hdist.trans_lt hlt
    obtain ⟨x_w, hx_tend⟩ := cauchySeq_tendsto_of_complete hcauchy
    have hx_atBot : Tendsto (fun s : ℝ ↦ WithMetric.toWithMetric g_M (γ s).1) atBot (𝓝 x_w) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hx_tend (ε / 2) (half_pos hε)
      obtain ⟨M₁, hM₁⟩ :=
        Filter.eventually_atBot.mp (Metric.tendsto_nhds.mp htend₂ (ε / 2) (half_pos hε))
      rw [Filter.eventually_atBot]
      refine ⟨min (-(N₁ : ℝ)) M₁, fun s hs ↦ ?_⟩
      obtain ⟨n, hn⟩ := exists_nat_ge (max (N₁ : ℝ) (max (-s) (-M₁)))
      have hnN : N₁ ≤ n := Nat.cast_le.mp ((le_max_left _ _).trans hn)
      have hns : -(n : ℝ) ≤ s := by
        have h1 : -s ≤ (n : ℝ) := (le_max_left _ _).trans ((le_max_right _ _).trans hn)
        linarith
      have hds : dist (WithMetric.toWithMetric g_M (γ (-n)).1)
          (WithMetric.toWithMetric g_M (γ s).1) ≤ (γ s).2 - (γ (-n)).2 := hlip (-n) s hns
      have hL_le_s : L ≤ (γ s).2 := ciInf_le hbdd s
      have hL_le_n : L ≤ (γ (-n)).2 := ciInf_le hbdd (-n)
      have hs_dist : (γ s).2 - L < ε / 2 := by
        have h := hM₁ s (hs.trans (min_le_right _ _))
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hL_le_s)] at h
        exact h
      calc dist (WithMetric.toWithMetric g_M (γ s).1) x_w
          ≤ dist (WithMetric.toWithMetric g_M (γ s).1) (WithMetric.toWithMetric g_M (γ (-n)).1) +
            dist (WithMetric.toWithMetric g_M (γ (-n)).1) x_w := dist_triangle _ _ _
        _ < (ε / 2) + (ε / 2) := by
            rw [dist_comm (WithMetric.toWithMetric g_M (γ s).1)]
            exact add_lt_add (by linarith) (hN₁ n hnN)
        _ = ε := add_halves ε
    have h1 : Tendsto (fun s : ℝ ↦ (γ s).1) atBot (𝓝 x_w.ofWithMetric) := by
      simpa only [Function.comp_def, WithMetric.ofWithMetric_toWithMetric] using
        WithMetric.continuous_ofWithMetric.continuousAt.tendsto.comp hx_atBot
    exact hγ.2.2 ⟨(x_w.ofWithMetric, L), by
      simpa only [Prod.mk.eta] using h1.prodMk_nhds htend₂⟩
  obtain ⟨s₀, hs₀⟩ := hbot
  obtain ⟨s₁, hs₁⟩ := htop
  have hs01 : s₀ ≤ s₁ := by
    by_contra hgt; push Not at hgt
    have := hstrict hgt; linarith
  have hmem : t₀ ∈ Icc (γ s₀).2 (γ s₁).2 := ⟨hs₀, hs₁⟩
  obtain ⟨s, -, hs_eq⟩ := intermediate_value_Icc hs01 hcont.continuousOn hmem
  refine ⟨s, ⟨(γ s).1, Prod.ext rfl hs_eq.symm⟩, ?_⟩
  rintro s' ⟨x', hx'⟩
  have h2 : (γ s').2 = t₀ := (congrArg Prod.snd hx').symm
  exact hstrict.injective (h2.trans hs_eq.symm)

/-- The identity diffeomorphism `M × ℝ ≃ₘ^∞ M × ℝ` is a smooth spacetime splitting of a complete
Lorentzian product spacetime `(M × ℝ, g_M ⊕ (-dt²), ∂_t)`. -/
theorem isSmoothSpacetimeSplitting_lorentzProd_refl
    [FiniteDimensional ℝ E] [T2Space M] [PreconnectedSpace M]
    (g_M : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (hcomp :
      let _ : MetricSpace (WithMetric g_M) := MetricSpace.ofRiemannianMetric I (WithMetric g_M)
      CompleteSpace (WithMetric g_M)) :
    IsSmoothSpacetimeSplitting (lorentzProdMetric g_M) (lorentzProdTimeOrientation g_M)
      (Diffeomorph.refl (I.prod 𝓘(ℝ, ℝ)) (M × ℝ) ∞) := by
  rw [isSmoothSpacetimeSplitting_iff]
  refine ⟨fun t ↦ ⟨isSpacelikeEmbedding_lorentzProd_slice g_M t,
      isCauchySurface_lorentzProd_slice g_M hcomp t⟩, fun x ↦ ?_⟩
  rw [isFutureTimelikeCurve_iff]
  refine ⟨contMDiff_const.prodMk contMDiff_id, fun t ↦ ?_⟩
  change IsFutureTimelikeVector (lorentzProdTimeOrientation g_M) (x, t)
    (curveVelocity (I.prod 𝓘(ℝ, ℝ)) (fun s : ℝ ↦ (x, s)) t)
  have hvel : curveVelocity (I.prod 𝓘(ℝ, ℝ)) (fun s : ℝ ↦ (x, s)) t =
      lorentzProdTimeOrientation g_M (x, t) := by
    rw [← curveVelocityWithin_univ]
    have hmd : MDifferentiableWithinAt 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, ℝ)) (fun s : ℝ ↦ (x, s)) univ t :=
      ((contMDiff_const.prodMk contMDiff_id).mdifferentiable one_ne_zero t).mdifferentiableWithinAt
    apply (tangentSpaceProdEquiv (I := I) (J := 𝓘(ℝ, ℝ)) (x, t)).injective
    rw [tangentSpaceProdEquiv_curveVelocityWithin hmd uniqueDiffWithinAt_univ,
      tangentSpaceProdEquiv_lorentzProdTimeOrientation]
    refine Prod.ext ?_ ?_
    · exact curveVelocityWithin_const x
    · simp only [derivWithin_univ, Function.comp_def, deriv_id'']
  rw [hvel]
  exact (lorentzProdTimeOrientation g_M).isFutureTimelikeVector_self (x, t)

end ProductSpacetime

/-! ### 3. Transport of Lorentzian Structures along Smooth Diffeomorphisms -/

section DiffeomorphTransport

variable
  {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
  {H₁ : Type*} [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ E₁ H₁}
  {X₁ : Type*} [TopologicalSpace X₁] [ChartedSpace H₁ X₁] [IsManifold I₁ ∞ X₁]
  {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
  {H₂ : Type*} [TopologicalSpace H₂] {I₂ : ModelWithCorners ℝ E₂ H₂}
  {X₂ : Type*} [TopologicalSpace X₂] [ChartedSpace H₂ X₂] [IsManifold I₂ ∞ X₂]

omit [IsManifold I₁ ∞ X₁] [IsManifold I₂ ∞ X₂] in
/-- Helper: `mfderiv I₁ I₂ Φ x` and `mfderiv I₂ I₁ Φ.symm (Φ x)` are mutually inverse. -/
private theorem mfderiv_diffeomorph_symm_left_inv (Φ : X₁ ≃ₘ^∞⟮I₁, I₂⟯ X₂) (x : X₁)
    (v : TangentSpace I₁ x) :
    mfderiv I₂ I₁ Φ.symm (Φ x) (mfderiv I₁ I₂ Φ x v) = v := by
  have h := mfderiv_comp_apply (I := I₁) (I' := I₂) (I'' := I₁) x
    (Φ.symm.contMDiff.mdifferentiable (by simp) (Φ x))
    (Φ.contMDiff.mdifferentiable (by simp) x) v
  have hid : Φ.symm ∘ Φ = id := funext fun y ↦ Φ.symm_apply_apply y
  rw [hid, mfderiv_id, ContinuousLinearMap.id_apply] at h
  exact h.symm

omit [IsManifold I₁ ∞ X₁] [IsManifold I₂ ∞ X₂] in
/-- Helper: `mfderiv I₁ I₂ Φ x ∘ mfderiv I₂ I₁ Φ.symm (Φ x) = id` (handling the `Φ.symm (Φ x) = x`
basepoint cast via `HEq`). -/
private theorem mfderiv_diffeomorph_right_inv (Φ : X₁ ≃ₘ^∞⟮I₁, I₂⟯ X₂) (x : X₁)
    (w : TangentSpace I₂ (Φ x)) :
    mfderiv I₁ I₂ Φ x (mfderiv I₂ I₁ Φ.symm (Φ x) w) = w := by
  have h := mfderiv_comp_apply (I := I₂) (I' := I₁) (I'' := I₂) (Φ x)
    (Φ.contMDiff.mdifferentiable (by simp) (Φ.symm (Φ x)))
    (Φ.symm.contMDiff.mdifferentiable (by simp) (Φ x)) w
  have hid : Φ ∘ Φ.symm = id := funext fun y ↦ Φ.apply_symm_apply y
  rw [hid, mfderiv_id, ContinuousLinearMap.id_apply] at h
  have hcast : ∀ (z : X₁) (hz : z = x) (u : TangentSpace I₁ z) (u' : TangentSpace I₁ x),
      HEq u u' → mfderiv I₁ I₂ Φ z u = mfderiv I₁ I₂ Φ x u' := by
    rintro _ rfl u u' hu; rw [eq_of_heq hu]
  have hbase : Φ.symm (Φ x) = x := Φ.symm_apply_apply x
  rw [← hcast (Φ.symm (Φ x)) hbase _ _ HEq.rfl]
  exact h.symm

/-- Pull back a smooth symmetric nondegenerate metric `g` along a smooth diffeomorphism
`Φ : X₁ ≃ₘ^∞ X₂`. -/
def ContMDiffNondegenerateMetric.pullbackDiffeomorph
    (g : ContMDiffNondegenerateMetric (I := I₂) (M := X₂))
    (Φ : X₁ ≃ₘ^∞⟮I₁, I₂⟯ X₂) :
    ContMDiffNondegenerateMetric (I := I₁) (M := X₁) where
  toContMDiffSection :=
    { toFun := fun x ↦
        (ContinuousLinearMap.precomp ℝ (mfderiv I₁ I₂ Φ x)).comp
          ((g (Φ x)).comp (mfderiv I₁ I₂ Φ x))
      contMDiff_toFun := fun x₀ ↦
        Bundle.contMDiffAt_bilinearForm_pullback (n := ∞)
          (g.toContMDiffSection.contMDiff (Φ x₀))
          (by simpa using Φ.contMDiff.contMDiffAt (x := x₀)) }
  symm x := ⟨fun v w ↦ by
    change g (Φ x) (mfderiv I₁ I₂ Φ x v) (mfderiv I₁ I₂ Φ x w) =
      g (Φ x) (mfderiv I₁ I₂ Φ x w) (mfderiv I₁ I₂ Φ x v)
    exact g.apply_comm (Φ x) _ _⟩
  nondegenerate x := by
    have hbij : Function.Bijective (mfderiv I₁ I₂ Φ x) :=
      ⟨fun u v huv ↦ by
        rw [← mfderiv_diffeomorph_symm_left_inv Φ x u, ← mfderiv_diffeomorph_symm_left_inv Φ x v,
          huv],
       fun w ↦ ⟨mfderiv I₂ I₁ Φ.symm (Φ x) w, mfderiv_diffeomorph_right_inv Φ x w⟩⟩
    refine ⟨fun v hv ↦ hbij.1 ?_, fun v hv ↦ hbij.1 ?_⟩
    · rw [map_zero]
      refine (g.nondegenerate (Φ x)).1 _ fun w ↦ ?_
      obtain ⟨u, rfl⟩ := hbij.2 w
      exact hv u
    · rw [map_zero]
      refine (g.nondegenerate (Φ x)).2 _ fun w ↦ ?_
      obtain ⟨u, rfl⟩ := hbij.2 w
      exact hv u

/-- Evaluation of `g.pullbackDiffeomorph Φ` on tangent vectors. -/
@[simp]
theorem ContMDiffNondegenerateMetric.pullbackDiffeomorph_apply
    (g : ContMDiffNondegenerateMetric (I := I₂) (M := X₂))
    (Φ : X₁ ≃ₘ^∞⟮I₁, I₂⟯ X₂) (x : X₁) (v w : TangentSpace I₁ x) :
    g.pullbackDiffeomorph Φ x v w =
      g (Φ x) (mfderiv I₁ I₂ Φ x v) (mfderiv I₁ I₂ Φ x w) := by
  rfl

/-- Pull back a time orientation `τ` along a smooth diffeomorphism `Φ : X₁ ≃ₘ^∞ X₂`. -/
def TimeOrientation.pullbackDiffeomorph
    {g : ContMDiffNondegenerateMetric (I := I₂) (M := X₂)}
    (τ : TimeOrientation g) (Φ : X₁ ≃ₘ^∞⟮I₁, I₂⟯ X₂) :
    TimeOrientation (g.pullbackDiffeomorph Φ) where
  timeField :=
    { toFun := fun x ↦ mfderiv I₂ I₁ Φ.symm (Φ x) (τ (Φ x))
      contMDiff_toFun := by
        have hcomp : ContMDiff I₁ I₁.tangent ∞
            (tangentMap I₂ I₁ Φ.symm ∘ (fun y ↦ TotalSpace.mk' E₂ y (τ y)) ∘ Φ) :=
          (Φ.symm.contMDiff.contMDiff_tangentMap (m := ∞) (by simp)).comp
            (τ.timeField.contMDiff.comp Φ.contMDiff)
        refine hcomp.congr fun x ↦ ?_
        refine TotalSpace.ext (Φ.symm_apply_apply x).symm ?_
        change HEq (mfderiv I₂ I₁ Φ.symm (Φ x) (τ (Φ x)))
          (tangentMap I₂ I₁ Φ.symm ⟨Φ x, τ (Φ x)⟩).snd
        simp only [tangentMap]
        rfl }
  timelike x := by
    rw [ContMDiffNondegenerateMetric.pullbackDiffeomorph_apply]
    change g (Φ x) (mfderiv I₁ I₂ Φ x (mfderiv I₂ I₁ Φ.symm (Φ x) (τ (Φ x))))
      (mfderiv I₁ I₂ Φ x (mfderiv I₂ I₁ Φ.symm (Φ x) (τ (Φ x)))) < 0
    rw [mfderiv_diffeomorph_right_inv]
    exact τ.timelike (Φ x)

/-- Evaluation of `τ.pullbackDiffeomorph Φ` pushed forward by `mfderiv I₁ I₂ Φ`. -/
@[simp]
theorem mfderiv_pullbackDiffeomorph_timeOrientation
    {g : ContMDiffNondegenerateMetric (I := I₂) (M := X₂)}
    (τ : TimeOrientation g) (Φ : X₁ ≃ₘ^∞⟮I₁, I₂⟯ X₂) (x : X₁) :
    mfderiv I₁ I₂ Φ x (τ.pullbackDiffeomorph Φ x) = τ (Φ x) :=
  mfderiv_diffeomorph_right_inv Φ x (τ (Φ x))

/-- Pulling back a Lorentzian metric along a smooth diffeomorphism preserves signature `(n, 1)`. -/
theorem isLorentzianMetric_pullbackDiffeomorph
    {g : ContMDiffNondegenerateMetric (I := I₂) (M := X₂)} {n : ℕ}
    (hg : IsLorentzianMetric n g) (Φ : X₁ ≃ₘ^∞⟮I₁, I₂⟯ X₂) :
    IsLorentzianMetric n (g.pullbackDiffeomorph Φ) := by
  rw [isLorentzianMetric_iff] at hg ⊢
  intro x
  let L : TangentSpace I₁ x ≃ₗ[ℝ] TangentSpace I₂ (Φ x) :=
    { toLinearMap := (mfderiv I₁ I₂ Φ x).toLinearMap
      invFun := mfderiv I₂ I₁ Φ.symm (Φ x)
      left_inv := mfderiv_diffeomorph_symm_left_inv Φ x
      right_inv := mfderiv_diffeomorph_right_inv Φ x }
  let e : ((g.pullbackDiffeomorph Φ x).toBilinForm.toQuadraticMap).IsometryEquiv
      ((g (Φ x)).toBilinForm.toQuadraticMap) :=
    { toLinearEquiv := L
      map_app' := fun _ ↦ rfl }
  refine Prod.ext ?_ ?_
  · rw [ContMDiffNondegenerateMetric.signature_fst, QuadraticMap.Equivalent.sigPos_eq ⟨e⟩,
      ← ContMDiffNondegenerateMetric.signature_fst, hg (Φ x)]
  · rw [ContMDiffNondegenerateMetric.signature_snd, QuadraticMap.Equivalent.sigNeg_eq ⟨e⟩,
      ← ContMDiffNondegenerateMetric.signature_snd, hg (Φ x)]

/-- A tangent vector is future-causal for `τ.pullbackDiffeomorph Φ` iff its differential under `Φ`
is future-causal for `τ`. -/
theorem isFutureCausalVector_pullbackDiffeomorph_iff
    {g : ContMDiffNondegenerateMetric (I := I₂) (M := X₂)}
    (τ : TimeOrientation g) (Φ : X₁ ≃ₘ^∞⟮I₁, I₂⟯ X₂) (x : X₁) (v : TangentSpace I₁ x) :
    IsFutureCausalVector (τ.pullbackDiffeomorph Φ) x v ↔
      IsFutureCausalVector τ (Φ x) (mfderiv I₁ I₂ Φ x v) := by
  simp only [isFutureCausalVector_iff, ContMDiffNondegenerateMetric.pullbackDiffeomorph_apply,
    mfderiv_pullbackDiffeomorph_timeOrientation]

/-- A tangent vector is future-timelike for `τ.pullbackDiffeomorph Φ` iff its differential under `Φ`
is future-timelike for `τ`. -/
theorem isFutureTimelikeVector_pullbackDiffeomorph_iff
    {g : ContMDiffNondegenerateMetric (I := I₂) (M := X₂)}
    (τ : TimeOrientation g) (Φ : X₁ ≃ₘ^∞⟮I₁, I₂⟯ X₂) (x : X₁) (v : TangentSpace I₁ x) :
    IsFutureTimelikeVector (τ.pullbackDiffeomorph Φ) x v ↔
      IsFutureTimelikeVector τ (Φ x) (mfderiv I₁ I₂ Φ x v) := by
  simp only [isFutureTimelikeVector_iff, ContMDiffNondegenerateMetric.pullbackDiffeomorph_apply,
    mfderiv_pullbackDiffeomorph_timeOrientation]

/-- A curve `γ : ℝ → X₁` is future-pointing causal for `τ.pullbackDiffeomorph Φ` iff `Φ ∘ γ` is
future-pointing causal for `τ`. -/
theorem isFutureCausalCurveOn_pullbackDiffeomorph_iff
    {g : ContMDiffNondegenerateMetric (I := I₂) (M := X₂)}
    (τ : TimeOrientation g) (Φ : X₁ ≃ₘ^∞⟮I₁, I₂⟯ X₂) (γ : ℝ → X₁) (a b : ℝ) :
    IsFutureCausalCurveOn (τ.pullbackDiffeomorph Φ) γ a b ↔
      IsFutureCausalCurveOn τ (Φ ∘ γ) a b := by
  constructor
  · intro h
    refine h.induction_on (P := fun u v ↦ IsFutureCausalCurveOn τ (Φ ∘ γ) u v)
      (fun u v huv hsm hvel ↦
        .of_contMDiffOn huv (Φ.contMDiff.comp_contMDiffOn hsm) fun t ht ↦ ?_)
      (fun _ _ _ _ _ ih₁ ih₂ ↦ ih₁.trans ih₂)
    rw [curveVelocityWithin_map (Φ.contMDiff.mdifferentiable (by simp) (γ t))
      (uniqueDiffOn_Icc huv t ht) (hsm.mdifferentiableOn (by simp) t ht)]
    exact (isFutureCausalVector_pullbackDiffeomorph_iff τ Φ (γ t) _).mp (hvel t ht)
  · intro h
    refine h.induction_on (P := fun u v ↦ IsFutureCausalCurveOn (τ.pullbackDiffeomorph Φ) γ u v)
      (fun u v huv hsm hvel ↦ ?_)
      (fun _ _ _ _ _ ih₁ ih₂ ↦ ih₁.trans ih₂)
    have hsm' : ContMDiffOn 𝓘(ℝ, ℝ) I₁ ∞ γ (Icc u v) :=
      (Φ.symm.contMDiff.comp_contMDiffOn hsm).congr fun t _ ↦ (Φ.symm_apply_apply (γ t)).symm
    refine .of_contMDiffOn huv hsm' fun t ht ↦ ?_
    rw [isFutureCausalVector_pullbackDiffeomorph_iff,
      ← curveVelocityWithin_map (Φ.contMDiff.mdifferentiable (by simp) (γ t))
        (uniqueDiffOn_Icc huv t ht) (hsm'.mdifferentiableOn (by simp) t ht)]
    exact hvel t ht

/-- The causal preorder pulls back along a smooth diffeomorphism:
`CausalLe (τ.pullbackDiffeomorph Φ) x y ↔ CausalLe τ (Φ x) (Φ y)`. -/
theorem causalLe_pullbackDiffeomorph_iff
    {g : ContMDiffNondegenerateMetric (I := I₂) (M := X₂)}
    (τ : TimeOrientation g) (Φ : X₁ ≃ₘ^∞⟮I₁, I₂⟯ X₂) (x y : X₁) :
    CausalLe (τ.pullbackDiffeomorph Φ) x y ↔ CausalLe τ (Φ x) (Φ y) := by
  rw [causalLe_iff, causalLe_iff]
  constructor
  · rintro (rfl | ⟨γ, a, b, hγ, rfl, rfl⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨Φ ∘ γ, a, b, (isFutureCausalCurveOn_pullbackDiffeomorph_iff τ Φ γ a b).mp hγ,
        rfl, rfl⟩
  · rintro (heq | ⟨γ, a, b, hγ, ha, hb⟩)
    · exact Or.inl (Φ.injective heq)
    · refine Or.inr ⟨Φ.symm ∘ γ, a, b, ?_, by simp [ha], by simp [hb]⟩
      rw [isFutureCausalCurveOn_pullbackDiffeomorph_iff]
      have hcomp : Φ ∘ (Φ.symm ∘ γ) = γ := funext fun t ↦ Φ.apply_symm_apply (γ t)
      rwa [hcomp]

/-- Global hyperbolicity pulls back along a smooth diffeomorphism. -/
theorem isGloballyHyperbolic_pullbackDiffeomorph
    {g : ContMDiffNondegenerateMetric (I := I₂) (M := X₂)} {τ : TimeOrientation g} {n : ℕ}
    (hgh : IsGloballyHyperbolic n g τ) (Φ : X₁ ≃ₘ^∞⟮I₁, I₂⟯ X₂) :
    IsGloballyHyperbolic n (g.pullbackDiffeomorph Φ) (τ.pullbackDiffeomorph Φ) := by
  rw [isGloballyHyperbolic_iff] at hgh ⊢
  refine ⟨isLorentzianMetric_pullbackDiffeomorph hgh.1 Φ, ?_, fun x y ↦ ?_⟩
  · rw [isCausalSpacetime_iff]
    intro x y hxy hyx
    exact Φ.injective ((isCausalSpacetime_iff τ).mp hgh.2.1 (Φ x) (Φ y)
      ((causalLe_pullbackDiffeomorph_iff τ Φ x y).mp hxy)
      ((causalLe_pullbackDiffeomorph_iff τ Φ y x).mp hyx))
  · have heq : causalSegment (τ.pullbackDiffeomorph Φ) x y =
        Φ ⁻¹' causalSegment τ (Φ x) (Φ y) := by
      ext z
      simp only [causalSegment_def, mem_ofPred_eq, mem_preimage, causalLe_pullbackDiffeomorph_iff]
    rw [heq]
    exact Φ.toHomeomorph.isProperMap.isCompact_preimage (hgh.2.2 (Φ x) (Φ y))

/-- Inextendible future-pointing causal curves correspond bijectively under a smooth
diffeomorphism. -/
theorem isInextendibleFutureCausalCurve_pullbackDiffeomorph_iff
    {g : ContMDiffNondegenerateMetric (I := I₂) (M := X₂)}
    (τ : TimeOrientation g) (Φ : X₁ ≃ₘ^∞⟮I₁, I₂⟯ X₂) (γ : ℝ → X₁) :
    IsInextendibleFutureCausalCurve (τ.pullbackDiffeomorph Φ) γ ↔
      IsInextendibleFutureCausalCurve τ (Φ ∘ γ) := by
  simp only [isInextendibleFutureCausalCurve_iff, isFutureCausalCurveOn_pullbackDiffeomorph_iff]
  refine and_congr Iff.rfl (and_congr ?_ ?_)
  · refine not_congr ⟨fun ⟨p, hp⟩ ↦ ⟨Φ p, Φ.continuous.continuousAt.tendsto.comp hp⟩,
      fun ⟨q, hq⟩ ↦ ⟨Φ.symm q, ?_⟩⟩
    simpa only [Function.comp_def, Φ.symm_apply_apply] using
      Φ.symm.continuous.continuousAt.tendsto.comp hq
  · refine not_congr ⟨fun ⟨p, hp⟩ ↦ ⟨Φ p, Φ.continuous.continuousAt.tendsto.comp hp⟩,
      fun ⟨q, hq⟩ ↦ ⟨Φ.symm q, ?_⟩⟩
    simpa only [Function.comp_def, Φ.symm_apply_apply] using
      Φ.symm.continuous.continuousAt.tendsto.comp hq

/-- Cauchy surfaces pull back along a smooth diffeomorphism. -/
theorem isCauchySurface_pullbackDiffeomorph_iff
    {g : ContMDiffNondegenerateMetric (I := I₂) (M := X₂)}
    (τ : TimeOrientation g) (Φ : X₁ ≃ₘ^∞⟮I₁, I₂⟯ X₂) (S : Set X₂) :
    IsCauchySurface (τ.pullbackDiffeomorph Φ) (Φ ⁻¹' S) ↔ IsCauchySurface τ S := by
  rw [isCauchySurface_iff, isCauchySurface_iff]
  constructor
  · intro h γ hγ
    have hγ' : IsInextendibleFutureCausalCurve (τ.pullbackDiffeomorph Φ) (Φ.symm ∘ γ) := by
      rw [isInextendibleFutureCausalCurve_pullbackDiffeomorph_iff]
      have hcomp : Φ ∘ (Φ.symm ∘ γ) = γ := funext fun t ↦ Φ.apply_symm_apply (γ t)
      rwa [hcomp]
    simpa only [mem_preimage, Function.comp_apply, Φ.apply_symm_apply] using h (Φ.symm ∘ γ) hγ'
  · intro h γ hγ
    exact h (Φ ∘ γ) ((isInextendibleFutureCausalCurve_pullbackDiffeomorph_iff τ Φ γ).mp hγ)

/-- **Globally hyperbolic spacetime structures on product-diffeomorphic manifolds.**
Given any preconnected Hausdorff second-countable smooth boundaryless manifold `M` modelled on a
finite-dimensional space `F`, and any smooth diffeomorphism `Φ : (M × ℝ) ≃ₘ^∞ X`, there exist a
smooth Lorentzian metric `g` and time orientation `τ` on `X` such that `(X, g, τ)` is globally
hyperbolic of signature `(dim M, 1)` and `Φ` is a smooth spacetime splitting of `(X, g, τ)`.
In particular, every slice `x ↦ Φ (x, t)` is a smooth spacelike embedding whose image is a Cauchy
surface. -/
theorem exists_isGloballyHyperbolic_isSmoothSpacetimeSplitting
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G} [J.Boundaryless]
    {M : Type*} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [PreconnectedSpace M]
    [ChartedSpace G M] [IsManifold J ∞ M]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {X : Type*} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
    (Φ : (M × ℝ) ≃ₘ^∞⟮J.prod 𝓘(ℝ, ℝ), I⟯ X) :
    ∃ (g : ContMDiffNondegenerateMetric (I := I) (M := X)) (τ : TimeOrientation g),
      IsGloballyHyperbolic (Module.finrank ℝ F) g τ ∧ IsSmoothSpacetimeSplitting g τ Φ := by
  obtain ⟨g_M, -, hcomp⟩ := exists_complete_contMDiffRiemannianMetric (I := J) (M := M)
  let g₀ := lorentzProdMetric g_M
  let τ₀ := lorentzProdTimeOrientation g_M
  let g := g₀.pullbackDiffeomorph Φ.symm
  let τ := τ₀.pullbackDiffeomorph Φ.symm
  refine ⟨g, τ, isGloballyHyperbolic_pullbackDiffeomorph
    (isGloballyHyperbolic_lorentzProd g_M hcomp) Φ.symm, ?_⟩
  have hsplit₀ := (isSmoothSpacetimeSplitting_iff _ _ _).mp
    (isSmoothSpacetimeSplitting_lorentzProd_refl g_M hcomp)
  rw [isSmoothSpacetimeSplitting_iff]
  refine ⟨fun t ↦ ⟨?_, ?_⟩, fun x ↦ ?_⟩
  · have hsp₀ := (isSpacelikeEmbedding_iff _ _).mp (hsplit₀.1 t).1
    rw [isSpacelikeEmbedding_iff]
    refine ⟨Φ.contMDiff.comp (contMDiff_id.prodMk contMDiff_const),
      Φ.toHomeomorph.isEmbedding.comp hsp₀.2.1, fun x v hv ↦ ?_⟩
    rw [ContMDiffNondegenerateMetric.pullbackDiffeomorph_apply]
    have hcomp_eq : Φ.symm ∘ (fun y : M ↦ Φ (y, t)) = fun y : M ↦ (y, t) :=
      funext fun y ↦ Φ.symm_apply_apply (y, t)
    have hdiff := mfderiv_comp_apply (I := J) (I' := I) (I'' := J.prod 𝓘(ℝ, ℝ)) x
      (Φ.symm.contMDiff.mdifferentiable (by simp) (Φ (x, t)))
      ((Φ.contMDiff.comp (contMDiff_id.prodMk contMDiff_const)).mdifferentiable (by simp) x) v
    have hpos := hsp₀.2.2 x v hv
    have heq_vel : mfderiv I (J.prod 𝓘(ℝ, ℝ)) Φ.symm (Φ (x, t))
        (mfderiv J I (fun y : M ↦ Φ (y, t)) x v) =
        mfderiv J (J.prod 𝓘(ℝ, ℝ)) (fun y : M ↦ (y, t)) x v := by
      have h1 : mfderiv J (J.prod 𝓘(ℝ, ℝ)) (Φ.symm ∘ fun y : M ↦ Φ (y, t)) x v =
          mfderiv J (J.prod 𝓘(ℝ, ℝ)) (fun y : M ↦ (y, t)) x v := by rw [hcomp_eq]
      exact hdiff.symm.trans h1
    change g₀ (Φ.symm (Φ (x, t))) _ _ > 0
    have hbase : Φ.symm (Φ (x, t)) = (x, t) := Φ.symm_apply_apply (x, t)
    have hcast : ∀ (p q : M × ℝ) (hpq : p = q) (u : TangentSpace (J.prod 𝓘(ℝ, ℝ)) p)
        (u' : TangentSpace (J.prod 𝓘(ℝ, ℝ)) q), HEq u u' → g₀ p u u = g₀ q u' u' := by
      rintro _ _ rfl u u' hu; rw [eq_of_heq hu]
    rw [hcast _ (x, t) hbase _ _ (heq_of_eq heq_vel)]
    exact hpos
  · have hrange : range (fun x : M ↦ Φ (x, t)) = Φ.symm ⁻¹' range (fun x : M ↦ (x, t)) := by
      ext y; simp only [mem_range, mem_preimage]
      constructor
      · rintro ⟨x, rfl⟩; exact ⟨x, (Φ.symm_apply_apply (x, t)).symm⟩
      · rintro ⟨x, hx⟩; exact ⟨x, by rw [hx, Φ.apply_symm_apply]⟩
    rw [hrange, isCauchySurface_pullbackDiffeomorph_iff]
    exact (hsplit₀.1 t).2
  · have htl₀ := (isFutureTimelikeCurve_iff _ _).mp (hsplit₀.2 x)
    rw [isFutureTimelikeCurve_iff]
    refine ⟨Φ.contMDiff.comp (contMDiff_const.prodMk contMDiff_id), fun t ↦ ?_⟩
    rw [isFutureTimelikeVector_pullbackDiffeomorph_iff]
    have hcomp_eq : Φ.symm ∘ (fun s : ℝ ↦ Φ (x, s)) = fun s : ℝ ↦ (x, s) :=
      funext fun s ↦ Φ.symm_apply_apply (x, s)
    have hdiff := mfderiv_comp_apply (I := 𝓘(ℝ, ℝ)) (I' := I) (I'' := J.prod 𝓘(ℝ, ℝ)) t
      (Φ.symm.contMDiff.mdifferentiable (by simp) (Φ (x, t)))
      ((Φ.contMDiff.comp (contMDiff_const.prodMk contMDiff_id)).mdifferentiable (by simp) t)
      (1 : ℝ)
    have heq_vel : mfderiv I (J.prod 𝓘(ℝ, ℝ)) Φ.symm (Φ (x, t))
        (curveVelocity I (fun s : ℝ ↦ Φ (x, s)) t) =
        curveVelocity (J.prod 𝓘(ℝ, ℝ)) (fun s : ℝ ↦ (x, s)) t := by
      rw [curveVelocity_apply, curveVelocity_apply]
      have h1 : mfderiv 𝓘(ℝ, ℝ) (J.prod 𝓘(ℝ, ℝ)) (Φ.symm ∘ fun s : ℝ ↦ Φ (x, s)) t (1 : ℝ) =
          mfderiv 𝓘(ℝ, ℝ) (J.prod 𝓘(ℝ, ℝ)) (fun s : ℝ ↦ (x, s)) t (1 : ℝ) := by rw [hcomp_eq]
      exact hdiff.symm.trans h1
    have hbase : Φ.symm (Φ (x, t)) = (x, t) := Φ.symm_apply_apply (x, t)
    have hcast : ∀ (p q : M × ℝ) (hpq : p = q) (u : TangentSpace (J.prod 𝓘(ℝ, ℝ)) p)
        (u' : TangentSpace (J.prod 𝓘(ℝ, ℝ)) q), HEq u u' →
        IsFutureTimelikeVector τ₀ q u' → IsFutureTimelikeVector τ₀ p u := by
      rintro _ _ rfl u u' hu h; rwa [eq_of_heq hu]
    exact hcast _ (x, t) hbase _ _ (heq_of_eq heq_vel) (htl₀.2 t)

end DiffeomorphTransport

end TauCeti.Manifold

end

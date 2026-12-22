/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Riemannian.HeatKernel.DomainSobolev
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import TauCeti.Analysis.PDE.EnergyForm.Sobolev
public import TauCeti.Analysis.Sobolev.W1p.Zero

import PaperLib.Geometry.Riemannian.HeatKernel.DomainRellich
import TauCeti.Analysis.Sobolev.W1p.ContDiff
import TauCeti.Geometry.Manifold.ContMDiff.ChartCutoff
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Basic
import TauCeti.Geometry.Manifold.Riemannian.Basic
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Support
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Function.Lp.Indicator
import TauCeti.MeasureTheory.Function.Lp.Precomposition
import TauCeti.Order.Northcott.Enumeration

/-!
# Chart `W^{1,2}` Representation, Compact Resolvent, and Dirichlet Eigenbases

This module defines the chartwise principal coefficient matrix `chartDirichletMatrix`, proves the
chart `W^{1,2}` representation `DomainH10.exists_w1p_on_chartBall`, establishes compactness of the
Dirichlet resolvent `isCompactOperator_dirichletResolventL2`, and proves the existence of a
complete orthonormal Dirichlet eigenbasis `exists_dirichlet_eigenbasis_of_isCompact_closure` on
nonempty precompact open domains, under standard Lean axioms.

## References

* Luis J. Alias, Josue Melendez, Matias Navarro, Didier A. Solis, *Codimension two spacelike
  submanifolds into null hypersurfaces of generalized Robertson-Walker spacetimes*,
  arXiv:2508.13852 (2025) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Bundle Filter Function MeasureTheory Metric Module Set TauCeti TauCeti.Manifold
  TopologicalSpace
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace Manifold NNReal Real Topology

namespace PaperLib.RiemannianGeometry

section ChartDirichletMatrix

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

/-- Chart-level principal coefficient matrix `a(y)_{i,j}` for the Riemannian Dirichlet form on a
coordinate chart `e ∘ extChartAt I p : M → EuclideanSpace ℝ (Fin (n + 1))`. -/
def chartDirichletMatrix {n : ℕ} (p : M)
    (e : E ≃L[ℝ] EuclideanSpace ℝ (Fin (n + 1))) (y : EuclideanSpace ℝ (Fin (n + 1))) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  let _ : MeasurableSpace E := borel E
  have _ : BorelSpace E := ⟨rfl⟩
  let cH : ℝ := ((volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).map e.symm).addHaarScalarFactor
    (Module.finBasis ℝ E).addHaar
  let x : M := (extChartAt I p).symm (e.symm y)
  Matrix.of fun i j ↦
    cH⁻¹ * chartVolumeDensity (I := I) p x *
      ⟪mgradient I (fun z ↦ (e (extChartAt I p z)) i) x,
        mgradient I (fun z ↦ (e (extChartAt I p z)) j) x⟫_ℝ

/-- Entrywise formula for `chartDirichletMatrix`. -/
theorem chartDirichletMatrix_apply {n : ℕ} (p : M)
    (e : E ≃L[ℝ] EuclideanSpace ℝ (Fin (n + 1))) (y : EuclideanSpace ℝ (Fin (n + 1)))
    (i j : Fin (n + 1)) :
    let _ : MeasurableSpace E := borel E
    have _ : BorelSpace E := ⟨rfl⟩
    chartDirichletMatrix I p e y i j =
      (((volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).map e.symm).addHaarScalarFactor
        (Module.finBasis ℝ E).addHaar : ℝ)⁻¹ *
        chartVolumeDensity (I := I) p ((extChartAt I p).symm (e.symm y)) *
        ⟪mgradient I (fun z ↦ (e (extChartAt I p z)) i) ((extChartAt I p).symm (e.symm y)),
          mgradient I (fun z ↦ (e (extChartAt I p z)) j) ((extChartAt I p).symm (e.symm y))⟫_ℝ := by
  dsimp only [chartDirichletMatrix]
  rfl

end ChartDirichletMatrix

section ChartRepresentation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
  [ChartedSpace H M] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

omit [T2Space M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
/-- Uniform coordinate derivative bound by the Riemannian gradient on a compact coordinate ball. -/
private lemma exists_fderiv_le_mul_norm_mgradient_on_closedBall
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [ProperSpace F] (p : M)
    (e : E ≃L[ℝ] F) {ξ₀ : F} {r : ℝ} (hr : 0 < r)
    (hB_tgt : closedBall ξ₀ r ⊆ e.symm ⁻¹' (extChartAt I p).target) :
    ∃ C₁ > 0, ∀ y ∈ closedBall ξ₀ r, ∀ f : M → ℝ,
      ‖fderiv ℝ (f ∘ (extChartAt I p).symm) (e.symm y)‖ ≤
        C₁ * ‖mgradient I f ((extChartAt I p).symm (e.symm y))‖ := by
  let φc := extChartAt I p
  let b := Module.finBasis ℝ E
  have hcont_basis : ∀ i : Fin (Module.finrank ℝ E),
      ContinuousOn (fun y ↦ ‖mfderiv 𝓘(ℝ, E) I φc.symm (e.symm y) (b i)‖) (closedBall ξ₀ r) := by
    intro i
    have h1 := (contMDiffOn_extChartAt_symm (I := I) (n := (∞ : ℕ∞ω)) p).continuousOn_norm_mfderiv
      (by simp) (isOpen_extChartAt_target p) (b i)
    exact h1.comp e.symm.continuous.continuousOn (fun y hy ↦ hB_tgt hy)
  have hcont_sum : ContinuousOn
      (fun y ↦ ∑ i : Fin (Module.finrank ℝ E), ‖mfderiv 𝓘(ℝ, E) I φc.symm (e.symm y) (b i)‖)
      (closedBall ξ₀ r) := by
    classical
    have hfin : ∀ s : Finset (Fin (Module.finrank ℝ E)), ContinuousOn
        (fun y ↦ ∑ i ∈ s, ‖mfderiv 𝓘(ℝ, E) I φc.symm (e.symm y) (b i)‖) (closedBall ξ₀ r) := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
        simp only [Finset.sum_empty]
        exact continuousOn_const
      | insert a t ha ih =>
        simp only [Finset.sum_insert ha]
        exact (hcont_basis a).add ih
    exact hfin Finset.univ
  obtain ⟨yMax, hyMax, hyMax_isMax⟩ :=
    (isCompact_closedBall ξ₀ r).exists_isMaxOn (nonempty_closedBall.mpr hr.le) hcont_sum
  let Msum : ℝ := ∑ i : Fin (Module.finrank ℝ E), ‖mfderiv 𝓘(ℝ, E) I φc.symm (e.symm yMax) (b i)‖
  have hMsum_nonneg : 0 ≤ Msum := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  let C₁ : ℝ := ‖b.equivFun.toContinuousLinearMap‖ * Msum + 1
  refine ⟨C₁, by positivity, fun y hy f ↦ ?_⟩
  by_cases hdiff : DifferentiableAt ℝ (f ∘ φc.symm) (e.symm y)
  · refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
    have hyt : e.symm y ∈ φc.target := hB_tgt hy
    have hxs : φc.symm (e.symm y) ∈ (chartAt H p).source := by
      rw [← extChartAt_source (I := I)]; exact φc.map_target hyt
    have hmf := TauCeti.mfderiv_eq_fderiv_comp_mfderiv_extChartAt
      (I := I) (x := p) (f := f) (y := φc.symm (e.symm y))
      (φc.map_target hyt) (by
        have hrw : extChartAt I p (φc.symm (e.symm y)) = e.symm y := φc.right_inv hyt
        rw [hrw]
        exact hdiff)
    rw [φc.right_inv hyt, ← TangentBundle.continuousLinearMapAt_trivializationAt hxs] at hmf
    have hw : fderiv ℝ (f ∘ φc.symm) (e.symm y) v =
        mvfderiv I f (φc.symm (e.symm y))
          ((trivializationAt E (TangentSpace I) p).symmL ℝ (φc.symm (e.symm y)) v) := by
      let wv : TangentSpace I (φc.symm (e.symm y)) :=
        (trivializationAt E (TangentSpace I) p).symmL ℝ (φc.symm (e.symm y)) v
      have hmf_v : (mfderiv I 𝓘(ℝ) f (φc.symm (e.symm y)) wv : ℝ) =
          fderiv ℝ (f ∘ φc.symm) (e.symm y)
            ((trivializationAt E (TangentSpace I) p).continuousLinearMapAt ℝ
              (φc.symm (e.symm y)) wv) :=
        congrArg (fun L ↦ L wv) hmf
      have hcancel : (trivializationAt E (TangentSpace I) p).continuousLinearMapAt ℝ
          (φc.symm (e.symm y)) wv = v :=
        (trivializationAt E (TangentSpace I) p).continuousLinearMapAt_symmL (by simpa using hxs) v
      exact (hmf_v.trans (congrArg (fderiv ℝ (f ∘ φc.symm) (e.symm y)) hcancel)).symm
    let dφ : E →L[ℝ] TangentSpace I (φc.symm (e.symm y)) :=
      mfderiv 𝓘(ℝ, E) I φc.symm (e.symm y)
    have hsymm_eq : (trivializationAt E (TangentSpace I) p).symmL ℝ (φc.symm (e.symm y)) v =
        dφ v := by
      rw [TangentBundle.symmL_trivializationAt hxs, φc.right_inv hyt, I.range_eq_univ,
        mfderivWithin_univ]
    have hv_decomp : v = ∑ i : Fin (Module.finrank ℝ E), (b.equivFun v i) • b i := by
      simp [Module.Basis.equivFun_apply]
    have hnorm_symm : ‖dφ v‖ ≤ C₁ * ‖v‖ := by
      have hlin : dφ v = ∑ i : Fin (Module.finrank ℝ E), (b.equivFun v i) • dφ (b i) := by
        conv_lhs => rw [hv_decomp]
        rw [map_sum]
        refine Finset.sum_congr rfl fun i _ ↦ map_smul dφ _ _
      rw [hlin]
      calc ‖∑ i, (b.equivFun v i) • dφ (b i)‖
          ≤ ∑ i, ‖(b.equivFun v i) • dφ (b i)‖ := norm_sum_le _ _
        _ = ∑ i, |b.equivFun v i| * ‖dφ (b i)‖ := by
            refine Finset.sum_congr rfl fun i _ ↦ by rw [norm_smul, Real.norm_eq_abs]
        _ ≤ ∑ i, (‖b.equivFun.toContinuousLinearMap‖ * ‖v‖) * ‖dφ (b i)‖ := by
            refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
            exact (norm_le_pi_norm (b.equivFun v) i).trans
              (b.equivFun.toContinuousLinearMap.le_opNorm v)
        _ = ‖b.equivFun.toContinuousLinearMap‖ * ‖v‖ * ∑ i, ‖dφ (b i)‖ := by rw [← Finset.mul_sum]
        _ ≤ ‖b.equivFun.toContinuousLinearMap‖ * ‖v‖ * Msum := by gcongr; exact hyMax_isMax hy
        _ ≤ C₁ * ‖v‖ := by dsimp only [C₁]; nlinarith [norm_nonneg v]
    rw [hw, hsymm_eq]
    calc ‖mvfderiv I f (φc.symm (e.symm y)) (dφ v)‖
        ≤ ‖mvfderiv I f (φc.symm (e.symm y))‖ * ‖dφ v‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ ‖mgradient I f (φc.symm (e.symm y))‖ * (C₁ * ‖v‖) := by
          rw [norm_mgradient_eq_norm_mvfderiv]; gcongr
      _ = C₁ * ‖mgradient I f (φc.symm (e.symm y))‖ * ‖v‖ := by ring
  · rw [fderiv_zero_of_not_differentiableAt hdiff, norm_zero]; positivity

omit [I.Boundaryless] [T2Space M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] in
/-- Continuity of `chartDirichletMatrix I p e` on any compact ball inside `e.symm ⁻¹' φc.target`. -/
private lemma continuousOn_chartDirichletMatrix {n : ℕ} (p : M)
    (e : E ≃L[ℝ] EuclideanSpace ℝ (Fin (n + 1)))
    {ξ₀ : EuclideanSpace ℝ (Fin (n + 1))} {r : ℝ}
    (hB_tgt : closedBall ξ₀ r ⊆ e.symm ⁻¹' (extChartAt I p).target) :
    ContinuousOn (chartDirichletMatrix I p e) (closedBall ξ₀ r) := by
  let φc := extChartAt I p
  have hinf : (∞ : ℕ∞ω) + 1 = (∞ : ℕ∞ω) := by simp
  have _ : IsManifold I 1 M := IsManifold.of_le (n := (∞ : ℕ∞ω)) (by simp)
  have _ : IsManifold I ((∞ : ℕ∞ω) + 1) M := by simpa only [hinf] using
    (inferInstance : IsManifold I (∞ : ℕ∞ω) M)
  have hmaps : MapsTo (fun y ↦ φc.symm (e.symm y)) (closedBall ξ₀ r) φc.source :=
    fun y hy ↦ φc.map_target (hB_tgt hy)
  have hsymm_cont : ContinuousOn (fun y ↦ φc.symm (e.symm y)) (closedBall ξ₀ r) :=
    (continuousOn_extChartAt_symm p).comp e.symm.continuous.continuousOn (fun y hy ↦ hB_tgt hy)
  have hρ_cont : ContinuousOn (fun y ↦ chartVolumeDensity (I := I) p (φc.symm (e.symm y)))
      (closedBall ξ₀ r) := by
    have h1 := (contMDiffOn_chartVolumeDensity (I := I) (n := (∞ : ℕ∞ω)) p).continuousOn
    refine h1.comp hsymm_cont fun y hy ↦ ?_
    have hs : φc.symm (e.symm y) ∈ (chartAt H p).source := by
      rw [← extChartAt_source (I := I)]; exact hmaps hy
    simpa using hs
  have hψ_cmd : ∀ (k : Fin (n + 1)) {x : M}, x ∈ φc.source →
      ContMDiffAt I 𝓘(ℝ) ((∞ : ℕ∞ω) + 1) (fun z ↦ (e (φc z)) k) x := fun k x hx ↦ by
    have h1 : ContMDiffOn I 𝓘(ℝ) (∞ : ℕ∞ω) (fun z ↦ (e (φc z)) k) (chartAt H p).source :=
      ((EuclideanSpace.proj k).contDiff.comp e.contDiff).contMDiff.comp_contMDiffOn
        (contMDiffOn_extChartAt (I := I) (x := p) (n := (∞ : ℕ∞ω)))
    rw [hinf]
    refine h1.contMDiffAt ?_
    rw [← extChartAt_source (I := I)]
    exact (isOpen_extChartAt_source p).mem_nhds hx
  refine continuousOn_pi.mpr fun i ↦ continuousOn_pi.mpr fun j ↦ ?_
  have hinner_cont : ContinuousOn
      (fun x ↦ ⟪mgradient I (fun z ↦ (e (φc z)) i) x,
        mgradient I (fun z ↦ (e (φc z)) j) x⟫_ℝ) φc.source := by
    intro x hx
    have hgi : ContMDiffAt I I.tangent (∞ : ℕ∞ω)
        (fun z ↦ (⟨z, mgradient I (fun w ↦ (e (φc w)) i) z⟩ : TangentBundle I M)) x :=
      contMDiffAt_mgradient (n := (∞ : ℕ∞ω)) (hψ_cmd i hx)
    have hgj : ContMDiffAt I I.tangent (∞ : ℕ∞ω)
        (fun z ↦ (⟨z, mgradient I (fun w ↦ (e (φc w)) j) z⟩ : TangentBundle I M)) x :=
      contMDiffAt_mgradient (n := (∞ : ℕ∞ω)) (hψ_cmd j hx)
    have hci : ContMDiffAt I 𝓘(ℝ) (∞ : ℕ∞ω)
        (fun z ↦ ⟪mgradient I (fun w ↦ (e (φc w)) i) z,
          mgradient I (fun w ↦ (e (φc w)) j) z⟫_ℝ) x :=
      ContMDiffAt.inner_bundle (IB := I) (F := E) (E := fun z : M ↦ TangentSpace I z)
        (b := id) hgi hgj
    exact hci.continuousAt.continuousWithinAt
  have hfun : (fun y ↦ chartDirichletMatrix I p e y i j) =
      let _ : MeasurableSpace E := borel E
      have _ : BorelSpace E := ⟨rfl⟩
      fun y ↦
        (((volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).map e.symm).addHaarScalarFactor
          (Module.finBasis ℝ E).addHaar : ℝ)⁻¹ *
          chartVolumeDensity (I := I) p (φc.symm (e.symm y)) *
          ⟪mgradient I (fun z ↦ (e (φc z)) i) (φc.symm (e.symm y)),
            mgradient I (fun z ↦ (e (φc z)) j) (φc.symm (e.symm y))⟫_ℝ :=
    funext fun y ↦ chartDirichletMatrix_apply I p e y i j
  rw [hfun]
  exact (continuousOn_const.mul hρ_cont).mul (hinner_cont.comp hsymm_cont hmaps)

omit [T2Space M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] in
/-- Coordinate chain rule for the Riemannian gradient. -/
private lemma mgradient_eq_sum_gradient_smul_coord {n : ℕ} (p : M)
    (e : E ≃L[ℝ] EuclideanSpace ℝ (Fin (n + 1)))
    {y : EuclideanSpace ℝ (Fin (n + 1))} (hy : e.symm y ∈ (extChartAt I p).target)
    {h : M → ℝ} (hh : ContMDiff I 𝓘(ℝ) ∞ h) :
    let φc := extChartAt I p
    let x := φc.symm (e.symm y)
    mgradient I h x = ∑ i : Fin (n + 1),
      (∇ (fun z ↦ h (φc.symm (e.symm z))) y) i •
        mgradient I (fun w ↦ (e (φc w)) i) x := by
  dsimp only
  let φc := extChartAt I p
  let x := φc.symm (e.symm y)
  have hx_src : x ∈ φc.source := φc.map_target hy
  have hx_chart : x ∈ (chartAt H p).source := by rwa [← extChartAt_source (I := I)]
  have hcoord_eq : e (φc x) = y := by
    change e (φc (φc.symm (e.symm y))) = y
    rw [φc.right_inv hy, e.apply_symm_apply]
  have hΦ_mdiff : MDifferentiableAt I 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) (fun w ↦ e (φc w)) x :=
    ((e.contDiff.contMDiff.comp_contMDiffOn (contMDiffOn_extChartAt (I := I) (x := p) (n := 1))
      ).mdifferentiableOn one_ne_zero x hx_chart).mdifferentiableAt
      (by rw [← extChartAt_source (I := I)]; exact (isOpen_extChartAt_source p).mem_nhds hx_src)
  have hhc_diff : DifferentiableAt ℝ (fun z ↦ h (φc.symm (e.symm z))) y := by
    have h1 : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ) 1 (fun w : E ↦ h (φc.symm w)) φc.target :=
      (hh.of_le (by simp)).comp_contMDiffOn (contMDiffOn_extChartAt_symm p)
    have h2 : ContDiffOn ℝ 1 (fun z ↦ h (φc.symm (e.symm z))) (e.symm ⁻¹' φc.target) :=
      (contMDiffOn_iff_contDiffOn.mp h1).comp e.symm.contDiff.contDiffOn (mapsTo_preimage _ _)
    exact (h2.contDiffAt (((isOpen_extChartAt_target p).preimage e.symm.continuous).mem_nhds hy)
      ).differentiableAt one_ne_zero
  symm
  refine (eq_mgradient_iff (I := I) (f := h) (x := x)).mpr fun v ↦ ?_
  rw [sum_inner]
  let df : TangentSpace I x →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
    mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) (fun w ↦ e (φc w)) x
  have hterm : ∀ i : Fin (n + 1),
      ⟪(∇ (fun z ↦ h (φc.symm (e.symm z))) y) i • mgradient I (fun w ↦ (e (φc w)) i) x, v⟫_ℝ =
        (∇ (fun z ↦ h (φc.symm (e.symm z))) y) i * (df v) i := by
    intro i
    have hcomp_i :
        mfderiv I 𝓘(ℝ) (fun w ↦ (e (φc w)) i) x =
          (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) 𝓘(ℝ) (EuclideanSpace.proj i) (e (φc x))
            ).comp (mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) (fun w ↦ e (φc w)) x) :=
      mfderiv_comp x (EuclideanSpace.proj i).differentiableAt.mdifferentiableAt hΦ_mdiff
    have hval : mvfderiv I (fun w ↦ (e (φc w)) i) x v = (df v) i := by
      have h1 : mvfderiv I (fun w ↦ (e (φc w)) i) x v =
          mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) 𝓘(ℝ) (EuclideanSpace.proj i) (e (φc x))
            (df v) := congrArg (fun L ↦ L v) hcomp_i
      rw [h1, mfderiv_eq_fderiv, ContinuousLinearMap.fderiv]
      rfl
    rw [real_inner_smul_left, inner_mgradient, hval]
  refine (Finset.sum_congr rfl fun i _ ↦ hterm i).trans ?_
  have hinner_eq : ∑ i : Fin (n + 1),
      (∇ (fun z ↦ h (φc.symm (e.symm z))) y) i * (df v) i =
      ⟪∇ (fun z ↦ h (φc.symm (e.symm z))) y, df v⟫_ℝ := by
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ ↦ by simp [RCLike.inner_apply, mul_comm]
  rw [hinner_eq, gradient, InnerProductSpace.toDual_symm_apply]
  have hev : ((fun z ↦ h (φc.symm (e.symm z))) ∘ fun w ↦ e (φc w)) =ᶠ[𝓝 x] h := by
    filter_upwards [(isOpen_extChartAt_source p).mem_nhds hx_src] with w hw
    simp only [Function.comp_apply, e.symm_apply_apply, φc.left_inv hw]
  have hev_mv : mvfderiv I h x v =
      mvfderiv I ((fun z ↦ h (φc.symm (e.symm z))) ∘ fun w ↦ e (φc w)) x v :=
    congrArg (fun L ↦ L v) (hev.mvfderiv_eq (I := I)).symm
  rw [hev_mv, mvfderiv_comp_apply x (by rw [hcoord_eq]; exact hhc_diff.mdifferentiableAt)
    hΦ_mdiff v, hcoord_eq, mvfderiv_eq_fderiv_apply]
  rfl

omit [T2Space M] in
/-- Change-of-variables identity matching `energyFormH1 (chartDirichletMatrix I p e) 0 0` on `B`
with `DomainH10.dirichletForm` for smooth compactly supported functions. -/
private lemma energyFormH1_chartDirichletMatrix_eq_dirichletForm {n : ℕ} {Ω : Opens M} (p : M)
    (e : E ≃L[ℝ] EuclideanSpace ℝ (Fin (n + 1)))
    {ξ₀ : EuclideanSpace ℝ (Fin (n + 1))} {r : ℝ}
    (hB_tgt : closedBall ξ₀ r ⊆ e.symm ⁻¹' (extChartAt I p).target)
    (u φM : DomainSmoothCompact I Ω)
    (φ : 𝓓(⟨ball ξ₀ r, isOpen_ball⟩, ℝ))
    (U : W1p (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))) ⟨ball ξ₀ r, isOpen_ball⟩ 2)
    (hUg : W1p.gradient U =ᵐ[volume.restrict (ball ξ₀ r)]
      ∇ fun y ↦ u ((extChartAt I p).symm (e.symm y)))
    (hφM_tsupp : tsupport (φM : M → ℝ) ⊆
      (extChartAt I p).source ∩ (extChartAt I p) ⁻¹' (e.symm '' ball ξ₀ r))
    (hφM_eq : ∀ y ∈ ball ξ₀ r, φM ((extChartAt I p).symm (e.symm y)) = φ y) :
    TauCeti.PDE.energyFormH1 (chartDirichletMatrix I p e) 0 0 U
      (W1p.ofTestFunctionₗ volume ⟨ball ξ₀ r, isOpen_ball⟩ 2 φ) =
      DomainH10.dirichletForm (DomainH10.ofSmoothCompact u) (DomainH10.ofSmoothCompact φM) := by
  let _ : MeasurableSpace E := borel E
  have _ : BorelSpace E := ⟨rfl⟩
  have hinf : (∞ : ℕ∞ω) + 1 = (∞ : ℕ∞ω) := by simp
  have _ : IsManifold I ((∞ : ℕ∞ω) + 1) M := by simpa only [hinf] using
    (inferInstance : IsManifold I (∞ : ℕ∞ω) M)
  let φc := extChartAt I p
  let B : Opens (EuclideanSpace ℝ (Fin (n + 1))) := ⟨ball ξ₀ r, isOpen_ball⟩
  let μE : Measure E := (Module.finBasis ℝ E).addHaar
  have _ : ((volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).map e.symm).IsAddHaarMeasure :=
    e.symm.isAddHaarMeasure_map volume
  let cH_nn : ℝ≥0 :=
    ((volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).map e.symm).addHaarScalarFactor μE
  have hcH_pos : (0 : ℝ) < (cH_nn : ℝ) := by
    exact_mod_cast Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure
      ((volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).map e.symm) μE
  have hcH_eq : (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).map e.symm = cH_nn • μE :=
    Measure.isAddLeftInvariant_eq_smul _ _
  rw [DomainH10.dirichletForm_ofSmoothCompact, TauCeti.PDE.energyFormH1_zero_zero_eq_setIntegral]
  have hφg : W1p.gradient (W1p.ofTestFunctionₗ volume B 2 φ) =ᵐ[volume.restrict (ball ξ₀ r)]
      ∇ (φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) := by
    rw [W1p.gradient_ofTestFunctionₗ]
    exact gradientTestFunctionLp_apply_ae 2 φ
  have hint_congr :
      ∫ y in (B : Set (EuclideanSpace ℝ (Fin (n + 1)))),
        TauCeti.PDE.matrixBilinearForm (chartDirichletMatrix I p e y)
          (W1p.gradient (W1p.ofTestFunctionₗ volume B 2 φ) y) (W1p.gradient U y) ∂volume =
      ∫ y in ball ξ₀ r,
        (cH_nn : ℝ)⁻¹ * (chartVolumeDensity (I := I) p (φc.symm (e.symm y)) *
          ⟪mgradient I (u : M → ℝ) (φc.symm (e.symm y)),
            mgradient I (φM : M → ℝ) (φc.symm (e.symm y))⟫_ℝ) ∂volume := by
    refine integral_congr_ae ?_
    filter_upwards [hφg, hUg, ae_restrict_mem isOpen_ball.measurableSet] with y hyφ hyu hyB
    have hy_tgt : e.symm y ∈ φc.target := hB_tgt (ball_subset_closedBall hyB)
    have hgrad_φ : ∇ (φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) y =
        ∇ (fun z ↦ φM (φc.symm (e.symm z))) y := by
      have hev : (φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) =ᶠ[𝓝 y]
          fun z ↦ φM (φc.symm (e.symm z)) := by
        filter_upwards [isOpen_ball.mem_nhds hyB] with z hz
        exact (hφM_eq z hz).symm
      rw [gradient, gradient, hev.fderiv_eq]
    rw [hyφ, hyu, hgrad_φ, TauCeti.PDE.matrixBilinearForm_apply]
    simp only [dotProduct, Matrix.mulVec, chartDirichletMatrix_apply]
    let x := φc.symm (e.symm y)
    let gφ := ∇ (fun z ↦ φM (φc.symm (e.symm z))) y
    let gu := ∇ (fun z ↦ u (φc.symm (e.symm z))) y
    have hsum_eq :
        ∑ i : Fin (n + 1), gφ i *
            ∑ j : Fin (n + 1),
              ((cH_nn : ℝ)⁻¹ * chartVolumeDensity (I := I) p x *
                ⟪mgradient I (fun z ↦ (e (φc z)) i) x,
                  mgradient I (fun z ↦ (e (φc z)) j) x⟫_ℝ) * gu j =
          (cH_nn : ℝ)⁻¹ * (chartVolumeDensity (I := I) p x *
            ⟪∑ i : Fin (n + 1), gφ i • mgradient I (fun z ↦ (e (φc z)) i) x,
              ∑ j : Fin (n + 1), gu j • mgradient I (fun z ↦ (e (φc z)) j) x⟫_ℝ) := by
      rw [sum_inner]
      simp_rw [inner_sum, real_inner_smul_left, real_inner_smul_right, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    change (∑ i : Fin (n + 1), gφ i * ∑ j : Fin (n + 1), _ * gu j) = _
    rw [hsum_eq, ← mgradient_eq_sum_gradient_smul_coord p e hy_tgt φM.contMDiff,
      ← mgradient_eq_sum_gradient_smul_coord p e hy_tgt u.contMDiff, real_inner_comm]
  change (∫ y in (B : Set (EuclideanSpace ℝ (Fin (n + 1)))),
    TauCeti.PDE.matrixBilinearForm (chartDirichletMatrix I p e y)
      (W1p.gradient (W1p.ofTestFunctionₗ volume B 2 φ) y) (W1p.gradient U y) ∂volume) = _
  rw [hint_congr, integral_const_mul]
  let V : Set E := e.symm '' ball ξ₀ r
  let s : Set M := φc.source ∩ φc ⁻¹' V
  have hV_open : IsOpen V := e.symm.toHomeomorph.isOpenMap _ isOpen_ball
  have hV_sub : V ⊆ φc.target := by
    rintro _ ⟨y, hy, rfl⟩; exact hB_tgt (ball_subset_closedBall hy)
  have hs_open : IsOpen s :=
    (continuousOn_extChartAt p).isOpen_inter_preimage (isOpen_extChartAt_source p) hV_open
  have hs_sub : s ⊆ (chartAt H p).source := fun x hx ↦ by
    rw [← extChartAt_source (I := I)]; exact hx.1
  have hφc_img : φc '' s = V := by
    ext z; constructor
    · rintro ⟨x, hx, rfl⟩; exact hx.2
    · intro hz; exact ⟨φc.symm z, ⟨φc.map_target (hV_sub hz), by
        simpa [φc.right_inv (hV_sub hz)] using hz⟩, φc.right_inv (hV_sub hz)⟩
  let F : E → ℝ := fun z ↦
    chartVolumeDensity (I := I) p (φc.symm z) *
      ⟪mgradient I (u : M → ℝ) (φc.symm z), mgradient I (φM : M → ℝ) (φc.symm z)⟫_ℝ
  have hF_cont : ContinuousOn F V := by
    have hρV : ContinuousOn (fun z ↦ chartVolumeDensity (I := I) p (φc.symm z)) V := by
      have h1 := (contMDiffOn_chartVolumeDensity (I := I) (n := (∞ : ℕ∞ω)) p).continuousOn
      refine h1.comp ((continuousOn_extChartAt_symm p).mono hV_sub) fun z hz ↦ ?_
      have hs' : φc.symm z ∈ (chartAt H p).source := by
        rw [← extChartAt_source (I := I)]; exact φc.map_target (hV_sub hz)
      simpa using hs'
    have hgV : ContinuousOn
        (fun z ↦ ⟪mgradient I (u : M → ℝ) (φc.symm z), mgradient I (φM : M → ℝ) (φc.symm z)⟫_ℝ)
        V :=
      (continuous_inner_mgradient (u.contMDiff.of_le (by simp))
        (φM.contMDiff.of_le (by simp))).comp_continuousOn
        ((continuousOn_extChartAt_symm p).mono hV_sub)
    exact hρV.mul hgV
  have hB_pre : ball ξ₀ r = e.symm ⁻¹' V := by
    ext y; simp only [V, mem_preimage, mem_image]
    exact ⟨fun hy ↦ ⟨y, hy, rfl⟩, by rintro ⟨z, hz, hzy⟩; exact e.symm.injective hzy ▸ hz⟩
  have hres : ((volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).restrict (ball ξ₀ r)).map
      e.symm = (cH_nn • μE).restrict V := by
    rw [hB_pre, ← hcH_eq]
    exact (e.symm.toHomeomorph.toMeasurableEquiv.restrict_map volume V).symm
  have hmap_int : ∫ y in ball ξ₀ r, F (e.symm y) ∂volume = (cH_nn : ℝ) * ∫ z in V, F z ∂μE := by
    have hmeas_F : AEStronglyMeasurable F (((volume : Measure _).restrict (ball ξ₀ r)).map e.symm)
      := by
      rw [hres, Measure.restrict_smul]
      exact (hF_cont.aestronglyMeasurable hV_open.measurableSet).smul_measure _
    rw [← integral_map e.symm.continuous.measurable.aemeasurable hmeas_F, hres,
      Measure.restrict_smul, integral_smul_nnreal_measure, NNReal.smul_def, smul_eq_mul]
  change (cH_nn : ℝ)⁻¹ * ∫ y in ball ξ₀ r, F (e.symm y) ∂volume = _
  rw [hmap_int, inv_mul_cancel_left₀ hcH_pos.ne']
  have hrhs_set : ∫ x, ⟪mgradient I (u : M → ℝ) x, mgradient I (φM : M → ℝ) x⟫_ℝ
        ∂riemannianVolume I M =
      ∫ x in s, ⟪mgradient I (u : M → ℝ) x, mgradient I (φM : M → ℝ) x⟫_ℝ
        ∂riemannianVolume I M := by
    symm
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ ?_
    have hx_not : x ∉ tsupport (φM : M → ℝ) := fun ht ↦ hx (hφM_tsupp ht)
    have h0 : mgradient I (φM : M → ℝ) x = 0 :=
      mgradient_eq_zero_iff.mpr ((notMem_tsupport_iff_eventuallyEq.mp hx_not).mvfderiv_eq.trans
        mvfderiv_zero)
    rw [h0, inner_zero_right]
  rw [hrhs_set, setIntegral_riemannianVolume_of_subset hs_sub hs_open.measurableSet, hφc_img]
  rfl

omit [I.Boundaryless] [T2Space M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
private lemma norm_toLp_ofSmoothCompact_le {Ω : Opens M} (u : DomainSmoothCompact I Ω) :
    ‖DomainH10.toLp (DomainH10.ofSmoothCompact u)‖ ≤ ‖DomainH10.ofSmoothCompact u‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
    DomainH10.inner_toLp_ofSmoothCompact, DomainH10.norm_ofSmoothCompact_sq]
  exact le_add_of_nonneg_right (integral_nonneg fun _ ↦ real_inner_self_nonneg)

omit [I.Boundaryless]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
private lemma norm_w1p_chartBall_le
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasureSpace F] [BorelSpace F] [(volume : Measure F).IsAddHaarMeasure]
    {Ω : Opens M} (p : M) (e : E ≃L[ℝ] F) {ξ₀ : F} {r C₁ : ℝ} (hC₁ : 0 < C₁)
    {B : Opens F} (hB_sub : (B : Set F) ⊆ closedBall ξ₀ r)
    (hcmp : ∀ y ∈ closedBall ξ₀ r, ∀ f : M → ℝ,
      ‖fderiv ℝ (f ∘ (extChartAt I p).symm) (e.symm y)‖ ≤
        C₁ * ‖mgradient I f ((extChartAt I p).symm (e.symm y))‖)
    (P : Lp ℝ 2 (riemannianVolume I M) →L[ℝ] Lp ℝ 2 (volume.restrict (B : Set F)))
    (hP_ae : ∀ {g : Lp ℝ 2 (riemannianVolume I M)} {G : M → ℝ},
      g =ᵐ[riemannianVolume I M] G →
      P g =ᵐ[volume.restrict (B : Set F)] fun y ↦ G ((extChartAt I p).symm (e.symm y)))
    (u : DomainSmoothCompact I Ω)
    (U : W1p (volume : Measure F) B 2)
    (hUv : W1p.value U = P (DomainH10.toLp (DomainH10.ofSmoothCompact u)))
    (hUg : W1p.gradient U =ᵐ[volume.restrict (B : Set F)]
      ∇ fun y ↦ u ((extChartAt I p).symm (e.symm y))) :
    ‖U‖ ≤ ‖P‖ * (1 + ‖(e.symm : F →L[ℝ] E)‖ * C₁) *
      ‖DomainH10.ofSmoothCompact u‖ := by
  let φc := extChartAt I p
  let cG : ℝ := ‖(e.symm : F →L[ℝ] E)‖ * C₁
  obtain ⟨ggu, hggu_ae, hnorm_gu_le⟩ := exists_toLp_norm_mgradient_le (I := I) u
  have hgrad : ‖W1p.gradient U‖ ≤ ‖P (cG • ggu)‖ := by
    refine Lp.norm_le_norm_of_ae_le ?_
    have hsm : ⇑(cG • ggu) =ᵐ[riemannianVolume I M]
        fun x ↦ cG * ‖mgradient I (u : M → ℝ) x‖ := by
      filter_upwards [Lp.coeFn_smul cG ggu, hggu_ae] with x h1 h2
      rw [h1, Pi.smul_apply, h2, smul_eq_mul]
    filter_upwards [hUg, hP_ae hsm, ae_restrict_mem B.isOpen.measurableSet] with y h1 h2 hy
    rw [h1, h2, Real.norm_of_nonneg (by positivity), gradient, LinearIsometryEquiv.norm_map]
    have hfcomp : (fun z ↦ u (φc.symm (e.symm z))) = ((u : M → ℝ) ∘ φc.symm) ∘ e.symm := rfl
    rw [hfcomp, e.symm.comp_right_fderiv]
    calc ‖(fderiv ℝ ((u : M → ℝ) ∘ φc.symm) (e.symm y)).comp (e.symm : F →L[ℝ] E)‖
        ≤ ‖fderiv ℝ ((u : M → ℝ) ∘ φc.symm) (e.symm y)‖ * ‖(e.symm : F →L[ℝ] E)‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ C₁ * ‖mgradient I (u : M → ℝ) (φc.symm (e.symm y))‖ * ‖(e.symm : F →L[ℝ] E)‖ := by
          gcongr; exact hcmp y (hB_sub hy) u
      _ = _ := by dsimp only [cG, φc]; ring
  have hval_le : ‖W1p.value U‖ ≤ ‖P‖ * ‖DomainH10.ofSmoothCompact u‖ := by
    rw [hUv]
    exact (P.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (norm_toLp_ofSmoothCompact_le (I := I) u) (norm_nonneg P))
  have hgrad_le : ‖W1p.gradient U‖ ≤ ‖P‖ * (cG * ‖DomainH10.ofSmoothCompact u‖) := by
    calc ‖W1p.gradient U‖ ≤ ‖P‖ * ‖cG • ggu‖ := hgrad.trans (P.le_opNorm _)
      _ = ‖P‖ * (cG * ‖ggu‖) := by rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      _ ≤ ‖P‖ * (cG * ‖DomainH10.ofSmoothCompact u‖) := by gcongr
  calc ‖U‖ ≤ ‖W1p.value U‖ + ‖W1p.gradient U‖ := W1p.norm_le_norm_value_add_norm_gradient U
    _ ≤ ‖P‖ * ‖DomainH10.ofSmoothCompact u‖ + ‖P‖ * (cG * ‖DomainH10.ofSmoothCompact u‖) :=
        add_le_add hval_le hgrad_le
    _ = ‖P‖ * (1 + cG) * ‖DomainH10.ofSmoothCompact u‖ := by ring

omit [I.Boundaryless] [T2Space M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] in
/-- Positive lower bound for `chartVolumeDensity` on a compact coordinate ball. -/
private lemma exists_pos_le_chartVolumeDensity_on_closedBall
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [ProperSpace F] (p : M)
    (e : E ≃L[ℝ] F) {ξ₀ : F} {r : ℝ} (hr : 0 < r)
    (hB_tgt : closedBall ξ₀ r ⊆ e.symm ⁻¹' (extChartAt I p).target) :
    ∃ m > 0, ∀ y ∈ closedBall ξ₀ r,
      m ≤ chartVolumeDensity (I := I) p ((extChartAt I p).symm (e.symm y)) := by
  let φc := extChartAt I p
  have hinf : (∞ : ℕ∞ω) + 1 = (∞ : ℕ∞ω) := by simp
  have _ : IsManifold I ((∞ : ℕ∞ω) + 1) M := by
    simpa only [hinf] using (inferInstance : IsManifold I (∞ : ℕ∞ω) M)
  have hρ_cont : ContinuousOn (fun y ↦ chartVolumeDensity (I := I) p (φc.symm (e.symm y)))
      (closedBall ξ₀ r) := by
    have h1 := (contMDiffOn_chartVolumeDensity (I := I) (n := (∞ : ℕ∞ω)) p).continuousOn
    refine h1.comp ((continuousOn_extChartAt_symm p).comp e.symm.continuous.continuousOn
      (fun y hy ↦ hB_tgt hy)) fun y hy ↦ ?_
    have hs : φc.symm (e.symm y) ∈ (chartAt H p).source := by
      rw [← extChartAt_source (I := I)]; exact φc.map_target (hB_tgt hy)
    simpa using hs
  obtain ⟨y₀, hy₀, hy₀_min⟩ :=
    (isCompact_closedBall ξ₀ r).exists_isMinOn (nonempty_closedBall.mpr hr.le) hρ_cont
  have hmρ : 0 < chartVolumeDensity (I := I) p (φc.symm (e.symm y₀)) := by
    have hs : φc.symm (e.symm y₀) ∈ (chartAt H p).source := by
      rw [← extChartAt_source (I := I)]; exact φc.map_target (hB_tgt hy₀)
    exact chartVolumeDensity_pos p (by simpa using hs)
  exact ⟨chartVolumeDensity (I := I) p (φc.symm (e.symm y₀)), hmρ, fun y hy ↦ hy₀_min hy⟩

omit [FiniteDimensional ℝ E] [T2Space M] [SecondCountableTopology M] [MeasurableSpace M]
  [BorelSpace M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] in
/-- Coordinate `W^{1,2}` representative of a smooth compactly supported function on a ball. -/
private lemma exists_w1p_smoothCompact_on_chartBall
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasureSpace F] [BorelSpace F] [(volume : Measure F).IsAddHaarMeasure]
    {Ω : Opens M} (p : M) (e : E ≃L[ℝ] F) {ξ₀ : F} {r : ℝ}
    {B : Opens F} (hB_sub : (B : Set F) ⊆ closedBall ξ₀ r)
    (hB_tgt : closedBall ξ₀ r ⊆ e.symm ⁻¹' (extChartAt I p).target)
    (u : DomainSmoothCompact I Ω) :
    ∃ U : W1p (volume : Measure F) B 2,
      W1p.value U =ᵐ[volume.restrict (B : Set F)]
        (fun y ↦ u ((extChartAt I p).symm (e.symm y))) ∧
      W1p.gradient U =ᵐ[volume.restrict (B : Set F)]
        ∇ fun y ↦ u ((extChartAt I p).symm (e.symm y)) := by
  have hu : ContDiffOn ℝ 1 (fun y ↦ u ((extChartAt I p).symm (e.symm y)))
      (e.symm ⁻¹' (extChartAt I p).target) :=
    (((u.contMDiff.of_le (by simp)).comp_contMDiffOn
      (contMDiffOn_extChartAt_symm p)).contDiffOn).comp e.symm.contDiff.contDiffOn
      (mapsTo_preimage _ _)
  exact W1p.exists_value_gradient_ae_eq_of_contDiffOn_of_isCompact
    ((isOpen_extChartAt_target p).preimage e.symm.continuous) hu
    (isCompact_closedBall ξ₀ r) hB_sub hB_tgt

omit [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
/-- Extend coordinate `W^{1,2}` representatives on `DomainSmoothCompact I Ω` to `DomainH10 I Ω`
given an `L²` precomposition operator `P`. -/
private lemma exists_chartBall_w1p_of_precomp
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasureSpace F] [BorelSpace F] [(volume : Measure F).IsAddHaarMeasure]
    {Ω : Opens M} (p : M) (e : E ≃L[ℝ] F) {ξ₀ : F} {r C₁ : ℝ} (hC₁ : 0 < C₁)
    {B : Opens F} (hB_sub : (B : Set F) ⊆ closedBall ξ₀ r)
    (hB_tgt : closedBall ξ₀ r ⊆ e.symm ⁻¹' (extChartAt I p).target)
    (hcmp : ∀ y ∈ closedBall ξ₀ r, ∀ f : M → ℝ,
      ‖fderiv ℝ (f ∘ (extChartAt I p).symm) (e.symm y)‖ ≤
        C₁ * ‖mgradient I f ((extChartAt I p).symm (e.symm y))‖)
    (P : Lp ℝ 2 (riemannianVolume I M) →L[ℝ] Lp ℝ 2 (volume.restrict (B : Set F)))
    (hP_ae : ∀ {g : Lp ℝ 2 (riemannianVolume I M)} {G : M → ℝ},
      g =ᵐ[riemannianVolume I M] G →
      P g =ᵐ[volume.restrict (B : Set F)] fun y ↦ G ((extChartAt I p).symm (e.symm y))) :
    ∃ T : DomainH10 I Ω →L[ℝ] W1p (volume : Measure F) B 2,
      (∀ w : DomainH10 I Ω, W1p.value (T w) = P (DomainH10.toLp w)) ∧
      ∀ u : DomainSmoothCompact I Ω,
        W1p.gradient (T (DomainH10.ofSmoothCompact u)) =ᵐ[volume.restrict (B : Set F)]
          ∇ fun y ↦ u ((extChartAt I p).symm (e.symm y)) := by
  choose T0 hT0v hT0g using fun u : DomainSmoothCompact I Ω ↦
    exists_w1p_smoothCompact_on_chartBall (I := I) p e hB_sub hB_tgt u
  have hval0 : ∀ u : DomainSmoothCompact I Ω,
      W1p.value (T0 u) = P (DomainH10.toLp (DomainH10.ofSmoothCompact u)) := fun u ↦
    Lp.ext ((hT0v u).trans (hP_ae (DomainH10.toLp_ofSmoothCompact_ae_eq u)).symm)
  let fT : DomainSmoothCompact I Ω →ₗ[ℝ] W1p (volume : Measure F) B 2 :=
    { toFun := T0
      map_add' := fun u₁ u₂ ↦ W1p.ext_value <| by
        rw [map_add, hval0 (u₁ + u₂), hval0 u₁, hval0 u₂, map_add, map_add, map_add]
      map_smul' := fun a u ↦ W1p.ext_value <| by
        rw [RingHom.id_apply, map_smul, hval0 (a • u), hval0 u, map_smul, map_smul,
          map_smul] }
  obtain ⟨T, hTu⟩ := DomainH10.exists_fromCompletion fT fun u ↦
    norm_w1p_chartBall_le p e hC₁ hB_sub hcmp P hP_ae u (T0 u) (hval0 u) (hT0g u)
  refine ⟨T, fun z ↦ ?_, fun u ↦ by rw [hTu u]; exact hT0g u⟩
  have hval_cont : Continuous fun w : DomainH10 I Ω ↦ W1p.value (T w) :=
    W1p.value.continuous.comp T.continuous
  refine DomainH10.induction_on z
    (isClosed_eq hval_cont (P.continuous.comp (DomainH10.toLp (I := I) (Ω := Ω)).continuous))
    fun u ↦ ?_
  rw [hTu u]
  exact hval0 u

/-- Continuous linear chart-restriction operator `DomainH10 I Ω →L[ℝ] W1p volume B 2` on a
compactly contained coordinate open set `B`. -/
private lemma exists_chartBall_w1p_operator
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasureSpace F] [BorelSpace F] [(volume : Measure F).IsAddHaarMeasure]
    {Ω : Opens M} (p : M) (e : E ≃L[ℝ] F) {ξ₀ : F} {r : ℝ} (hr : 0 < r)
    {B : Opens F} (hB_sub : (B : Set F) ⊆ closedBall ξ₀ r)
    (hB_tgt : closedBall ξ₀ r ⊆ e.symm ⁻¹' (extChartAt I p).target)
    (hB_Ω : ∀ y ∈ closedBall ξ₀ r, (extChartAt I p).symm (e.symm y) ∈ (Ω : Set M)) :
    ∃ T : DomainH10 I Ω →L[ℝ] W1p (volume : Measure F) B 2,
      (∀ w : DomainH10 I Ω,
        W1p.value (T w) =ᵐ[volume.restrict (B : Set F)]
          fun y ↦ DomainH10.toLpRestrict I Ω w ((extChartAt I p).symm (e.symm y))) ∧
      ∀ u : DomainSmoothCompact I Ω,
        W1p.gradient (T (DomainH10.ofSmoothCompact u)) =ᵐ[volume.restrict (B : Set F)]
          ∇ fun y ↦ u ((extChartAt I p).symm (e.symm y)) := by
  obtain ⟨mρ, hmρ, hmρ_le⟩ := exists_pos_le_chartVolumeDensity_on_closedBall p e hr hB_tgt
  obtain ⟨C₁, hC₁, hcmp⟩ := exists_fderiv_le_mul_norm_mgradient_on_closedBall p e hr hB_tgt
  obtain ⟨fInv, CInv, hfInv_meas, hCInv_ne, hfInv_eq, hfInv_map⟩ :=
    map_ball_symm_le_smul_riemannianVolume (I := I) e p (U := B)
      (fun y hy ↦ hB_tgt (hB_sub hy)) hmρ (fun y hy ↦ hmρ_le y (hB_sub hy))
  let P : Lp ℝ 2 (riemannianVolume I M) →L[ℝ] Lp ℝ 2 (volume.restrict (B : Set F)) :=
    Lp.compOfMapLeSmul ℝ hfInv_meas.aemeasurable hCInv_ne hfInv_map
  have hP_ae : ∀ {g : Lp ℝ 2 (riemannianVolume I M)} {G : M → ℝ},
      g =ᵐ[riemannianVolume I M] G →
      P g =ᵐ[volume.restrict (B : Set F)] fun y ↦ G ((extChartAt I p).symm (e.symm y)) := by
    intro g G hg
    filter_upwards [Lp.coeFn_compOfMapLeSmul (𝕜 := ℝ) hfInv_meas.aemeasurable hCInv_ne hfInv_map g,
      (QuasiMeasurePreserving.of_map_le_smul hfInv_meas.aemeasurable hfInv_map).ae_eq_comp hg,
      ae_restrict_mem B.isOpen.measurableSet] with y h1 h2 hy
    simp only [Function.comp_apply] at h1 h2
    rw [h1, h2, hfInv_eq y hy]
  obtain ⟨T, hTv, hTg⟩ := exists_chartBall_w1p_of_precomp (I := I) (Ω := Ω)
    p e hC₁ hB_sub hB_tgt hcmp P hP_ae
  refine ⟨T, fun w ↦ ?_, hTg⟩
  rw [hTv w]
  have hres_ae' : ∀ᵐ x ∂riemannianVolume I M, x ∈ (Ω : Set M) →
      DomainH10.toLpRestrict I Ω w x = DomainH10.toLp w x := by
    rw [DomainH10.toLpRestrict_def]
    exact (ae_restrict_iff' Ω.isOpen.measurableSet).mp
      (LpToLpRestrictCLM_coeFn ℝ (Ω : Set M) (DomainH10.toLp w))
  filter_upwards [hP_ae EventuallyEq.rfl,
    (QuasiMeasurePreserving.of_map_le_smul hfInv_meas.aemeasurable hfInv_map).ae hres_ae',
    ae_restrict_mem B.isOpen.measurableSet] with y hy1 hy2 hyB
  rw [hy1]
  have hmemΩ : fInv y ∈ (Ω : Set M) := by
    rw [hfInv_eq y hyB]; exact hB_Ω y (hB_sub hyB)
  have := hy2 hmemΩ
  rw [hfInv_eq y hyB] at this
  exact this.symm

/-- **Chart `W^{1,2}` representation of `DomainH10`**: on any coordinate ball `B` whose closure
maps into `(extChartAt I p).target` and into `Ω`, every `w : DomainH10 I Ω` restricts to an
element `wW : W1p volume B 2` whose value is `toLpRestrict w` in coordinates and whose divergence
energy against any test function `φ : 𝓓(B, ℝ)` matches `DomainH10.dirichletForm w` against the
transplanted smooth function `φM ∈ DomainSmoothCompact I Ω`. -/
theorem DomainH10.exists_w1p_on_chartBall {n : ℕ} {Ω : Opens M} (w : DomainH10 I Ω) (p : M)
    (e : E ≃L[ℝ] EuclideanSpace ℝ (Fin (n + 1)))
    {ξ₀ : EuclideanSpace ℝ (Fin (n + 1))} {r : ℝ} (hr : 0 < r)
    (hB_tgt : closedBall ξ₀ r ⊆ e.symm ⁻¹' (extChartAt I p).target)
    (hB_Ω : ∀ y ∈ closedBall ξ₀ r, (extChartAt I p).symm (e.symm y) ∈ (Ω : Set M)) :
    let B : Opens (EuclideanSpace ℝ (Fin (n + 1))) := ⟨ball ξ₀ r, isOpen_ball⟩
    ∃ wW : W1p (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))) B 2,
      (W1p.value wW =ᵐ[volume.restrict (B : Set (EuclideanSpace ℝ (Fin (n + 1))))]
        fun y ↦ DomainH10.toLpRestrict I Ω w ((extChartAt I p).symm (e.symm y))) ∧
      ∀ φ : 𝓓(B, ℝ), ∃ φM : DomainSmoothCompact I Ω,
        (∀ y ∈ (B : Set (EuclideanSpace ℝ (Fin (n + 1)))),
          φM ((extChartAt I p).symm (e.symm y)) = φ y) ∧
        TauCeti.PDE.energyFormH1 (chartDirichletMatrix I p e) 0 0 wW
          (W1p.ofTestFunctionₗ volume B 2 φ) =
          DomainH10.dirichletForm w (DomainH10.ofSmoothCompact φM) := by
  classical
  let φc := extChartAt I p
  let B : Opens (EuclideanSpace ℝ (Fin (n + 1))) := ⟨ball ξ₀ r, isOpen_ball⟩
  have hB_sub_cb : (B : Set (EuclideanSpace ℝ (Fin (n + 1)))) ⊆ closedBall ξ₀ r :=
    ball_subset_closedBall
  obtain ⟨T, hT_val, hT_grad⟩ :=
    exists_chartBall_w1p_operator (I := I) (Ω := Ω) p e hr (B := B) hB_sub_cb hB_tgt hB_Ω
  have hcoeff : MemLp (fun y ↦ TauCeti.PDE.energyIntegrand (chartDirichletMatrix I p e y) 0 0) ⊤
      (volume.restrict (B : Set (EuclideanSpace ℝ (Fin (n + 1))))) := by
    refine TauCeti.PDE.memLp_energyIntegrand_of_continuousOn
      (by simpa [B, closure_ball ξ₀ hr.ne'] using isCompact_closedBall ξ₀ r) ?_
      continuousOn_const continuousOn_const
    exact (continuousOn_chartDirichletMatrix p e hB_tgt).mono
      (closure_minimal ball_subset_closedBall isClosed_closedBall)
  refine ⟨T w, hT_val w, fun φ ↦ ?_⟩
  have hφ_tsupp_E : tsupport (fun z : E ↦ φ (e z)) ⊆ φc.target := by
    have hsub : tsupport (fun z : E ↦ φ (e z)) ⊆ e.symm '' tsupport (φ : _ → ℝ) := by
      refine closure_minimal (fun z hz ↦ ?_)
        (φ.hasCompactSupport.isCompact.image e.symm.continuous).isClosed
      exact ⟨e z, subset_tsupport _ hz, e.symm_apply_apply z⟩
    refine hsub.trans ?_
    rintro _ ⟨y, hy, rfl⟩
    exact hB_tgt (hB_sub_cb (φ.tsupport_subset hy))
  have hφ_comp_E : HasCompactSupport (fun z : E ↦ φ (e z)) := by
    refine HasCompactSupport.intro (φ.hasCompactSupport.isCompact.image e.symm.continuous)
      fun z hz ↦ ?_
    exact image_eq_zero_of_notMem_tsupport fun h ↦ hz ⟨e z, h, e.symm_apply_apply z⟩
  obtain ⟨φM_fun, hφM_sm, hφM_comp, hφM_tsupp, hφM_eq⟩ :=
    exists_contMDiff_comp_extChartAt_symm_eq (I := I) (c := p)
      (φ.contDiff.comp e.contDiff) hφ_comp_E hφ_tsupp_E
  have hφM_tsupp_B : tsupport φM_fun ⊆ φc.source ∩ φc ⁻¹' (e.symm '' ball ξ₀ r) := by
    intro x hx
    obtain ⟨z, hz, rfl⟩ := hφM_tsupp hx
    have hmem : e z ∈ tsupport (φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) :=
      closure_minimal
        (s := Function.support ((φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) ∘ e))
        (t := e ⁻¹' tsupport (φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ))
        (fun q hq ↦ subset_tsupport (φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) hq)
        ((isClosed_tsupport (φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ)).preimage e.continuous) hz
    have hzt : z ∈ φc.target := hφ_tsupp_E hz
    refine ⟨φc.map_target hzt, ?_⟩
    rw [mem_preimage, φc.right_inv hzt]
    exact ⟨e z, φ.tsupport_subset hmem, e.symm_apply_apply z⟩
  have hφM_Ω : tsupport φM_fun ⊆ (Ω : Set M) := by
    intro x hx
    obtain ⟨hx1, y, hyB, hxy⟩ := hφM_tsupp_B hx
    have hEq : φc.symm (e.symm y) = x := by rw [hxy, φc.left_inv hx1]
    rw [← hEq]
    exact hB_Ω y (hB_sub_cb hyB)
  let φM : DomainSmoothCompact I Ω := DomainSmoothCompact.mk ⟨φM_fun, hφM_sm⟩ hφM_comp hφM_Ω
  have hφM_coe : (φM : M → ℝ) = φM_fun := DomainSmoothCompact.coe_mk ⟨φM_fun, hφM_sm⟩ hφM_comp hφM_Ω
  have hφM_ball : ∀ y ∈ ball ξ₀ r, φM (φc.symm (e.symm y)) = φ y := fun y hy ↦ by
    rw [hφM_coe, hφM_eq (e.symm y) (hB_tgt (hB_sub_cb hy)), Function.comp_apply, e.apply_symm_apply]
  have hφM_tsupp_B' : tsupport (φM : M → ℝ) ⊆ φc.source ∩ φc ⁻¹' (e.symm '' ball ξ₀ r) := by
    rw [hφM_coe]; exact hφM_tsupp_B
  refine ⟨φM, hφM_ball, ?_⟩
  have hcontL : Continuous (fun z : DomainH10 I Ω ↦
      TauCeti.PDE.energyFormH1 (chartDirichletMatrix I p e) 0 0 (T z)
        (W1p.ofTestFunctionₗ volume B 2 φ)) := by
    have : (fun z : DomainH10 I Ω ↦
        TauCeti.PDE.energyFormH1 (chartDirichletMatrix I p e) 0 0 (T z)
          (W1p.ofTestFunctionₗ volume B 2 φ)) =
      fun z ↦ TauCeti.PDE.energyFormH1L hcoeff (T z) (W1p.ofTestFunctionₗ volume B 2 φ) :=
      funext fun z ↦ (TauCeti.PDE.energyFormH1L_apply hcoeff _ _).symm
    rw [this]; fun_prop
  refine DomainH10.induction_on w (isClosed_eq hcontL (by fun_prop)) fun u ↦ ?_
  exact energyFormH1_chartDirichletMatrix_eq_dirichletForm p e hB_tgt u φM φ
    (T (DomainH10.ofSmoothCompact u)) (hT_grad u) hφM_tsupp_B' hφM_ball

end ChartRepresentation

section CompactResolvent

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
  [ChartedSpace H M] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

/-- Compactness of the `L²(Ω)` Dirichlet resolvent on any open domain `Ω` with compact closure. -/
theorem isCompactOperator_dirichletResolventL2
    {Ω : Opens M} (hΩ : IsCompact (closure (Ω : Set M))) {lam : ℝ} (hlam : 0 < lam) :
    IsCompactOperator (dirichletResolventL2 I Ω hlam) := by
  have heq : dirichletResolventL2 I Ω hlam =
      (DomainH10.toLpRestrict I Ω).comp (dirichletResolventH10 I Ω hlam) :=
    ContinuousLinearMap.ext (dirichletResolventL2_apply I Ω hlam)
  rw [heq]
  exact (isCompactOperator_toLpRestrict_of_isCompact_closure hΩ).comp_clm _

end CompactResolvent

section DirichletEigenbasis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
  [ChartedSpace H M] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

omit [T2Space M] in
private lemma not_finiteDimensional_Lp_restrict (hdim : 1 ≤ Module.finrank ℝ E)
    {Ω : Opens M} (hne : (Ω : Set M).Nonempty) :
    ¬ FiniteDimensional ℝ (Lp ℝ 2 ((riemannianVolume I M).restrict (Ω : Set M))) := by
  obtain ⟨c, hcΩ⟩ := hne
  let φ := extChartAt I c
  have hneE : Nontrivial E := by
    by_contra hnot
    rw [not_nontrivial_iff_subsingleton] at hnot
    exact (lt_of_lt_of_le Nat.zero_lt_one hdim).ne' Module.finrank_zero_of_subsingleton
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  let u : E := ‖v‖⁻¹ • v
  have hu_norm : ‖u‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_pos_iff.mpr hv).ne']
  have hmem : (φ.target ∩ φ.symm ⁻¹' (Ω : Set M)) ∈ 𝓝 (φ c) :=
    inter_mem (extChartAt_target_mem_nhds c)
      (((continuousOn_extChartAt_symm c).continuousAt (extChartAt_target_mem_nhds c)
        ).preimage_mem_nhds
        (Ω.isOpen.mem_nhds (by simpa [φ.left_inv (mem_extChartAt_source c)] using hcΩ)))
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hmem
  let ballK : ℕ → Set E := fun k ↦
    ball (φ c + ((r / 2) / ((k : ℝ) + 1)) • u) ((r / 2) / (4 * ((k : ℝ) + 1) * ((k : ℝ) + 2)))
  let A : ℕ → Set M := fun k ↦ φ.source ∩ φ ⁻¹' ballK k
  have hballK_cb : ∀ k, ballK k ⊆ closedBall (φ c) (r / 2 + r / 4) := fun k z hz ↦ by
    have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    rw [mem_ball, dist_eq_norm] at hz
    rw [mem_closedBall, dist_eq_norm]
    have hrad : (r / 2) / (4 * ((k : ℝ) + 1) * ((k : ℝ) + 2)) ≤ r / 4 := by
      have h4 : (4 : ℝ) ≤ 4 * ((k : ℝ) + 1) * ((k : ℝ) + 2) := by nlinarith
      exact (div_le_div_of_nonneg_left (by positivity) (by norm_num) h4).trans (by linarith)
    have hstep : ‖z - φ c‖ ≤ ‖z - (φ c + ((r / 2) / ((k : ℝ) + 1)) • u)‖ +
        ‖((r / 2) / ((k : ℝ) + 1)) • u‖ := by
      simpa using norm_sub_le_norm_sub_add_norm_sub z
        (φ c + ((r / 2) / ((k : ℝ) + 1)) • u) (φ c)
    rw [norm_smul, hu_norm, mul_one, Real.norm_of_nonneg (by positivity)] at hstep
    have hdiv : (r / 2) / ((k : ℝ) + 1) ≤ r / 2 := div_le_self (by positivity) (by linarith)
    linarith
  have hcb_ball : closedBall (φ c) (r / 2 + r / 4) ⊆ ball (φ c) r :=
    closedBall_subset_ball (by linarith)
  have hballK_sub : ∀ k, ballK k ⊆ ball (φ c) r := fun k ↦ (hballK_cb k).trans hcb_ball
  have hA_open : ∀ k, IsOpen (A k) := fun k ↦
    (continuousOn_extChartAt c).isOpen_inter_preimage (isOpen_extChartAt_source c) isOpen_ball
  have hA_sub : ∀ k, A k ⊆ (Ω : Set M) := fun k x hx ↦ by
    have hΩx := (hball (hballK_sub k hx.2)).2
    rw [mem_preimage, φ.left_inv hx.1] at hΩx
    exact hΩx
  have hA_ne : ∀ k, (A k).Nonempty := fun k ↦ by
    let z := φ c + ((r / 2) / ((k : ℝ) + 1)) • u
    have hz : z ∈ ballK k := mem_ball_self (by positivity)
    have hzt : z ∈ φ.target := (hball (hballK_sub k hz)).1
    exact ⟨φ.symm z, φ.map_target hzt, by rw [mem_preimage, φ.right_inv hzt]; exact hz⟩
  have hA_disj : Pairwise (Disjoint on A) := by
    intro j k hjk
    wlog hlt : j < k generalizing j k
    · exact (this hjk.symm (lt_of_le_of_ne (not_lt.mp hlt) hjk.symm)).symm
    rw [Function.onFun, Set.disjoint_left]
    intro x hxj hxk
    have hj : φ x ∈ ballK j := hxj.2
    have hk : φ x ∈ ballK k := hxk.2
    rw [mem_ball] at hj hk
    have hdist : dist (φ c + ((r / 2) / ((j : ℝ) + 1)) • u)
        (φ c + ((r / 2) / ((k : ℝ) + 1)) • u) <
        (r / 2) / (4 * ((j : ℝ) + 1) * ((j : ℝ) + 2)) +
          (r / 2) / (4 * ((k : ℝ) + 1) * ((k : ℝ) + 2)) :=
      (dist_triangle_left _ _ (φ x)).trans_lt (add_lt_add hj hk)
    rw [dist_eq_norm, add_sub_add_left_eq_sub, ← sub_smul, norm_smul, hu_norm, mul_one] at hdist
    have hj1 : (0 : ℝ) < (j : ℝ) + 1 := by positivity
    have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hjkR : (j : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
    have hdiff_pos : 0 < (r / 2) / ((j : ℝ) + 1) - (r / 2) / ((k : ℝ) + 1) :=
      sub_pos.mpr (div_lt_div_of_pos_left (by positivity) hj1 (by linarith))
    rw [Real.norm_of_nonneg hdiff_pos.le] at hdist
    have h1 : (r / 2) / (((j : ℝ) + 1) * ((j : ℝ) + 2)) ≤
        (r / 2) / ((j : ℝ) + 1) - (r / 2) / ((k : ℝ) + 1) := by
      have hdiff_eq : (r / 2) / ((j : ℝ) + 1) - (r / 2) / ((k : ℝ) + 1) =
          (r / 2) * (((k : ℝ) - (j : ℝ)) / (((j : ℝ) + 1) * ((k : ℝ) + 1))) := by
        field_simp; ring
      rw [hdiff_eq]
      have h2 : (1 : ℝ) / (((j : ℝ) + 1) * ((j : ℝ) + 2)) ≤
          ((k : ℝ) - (j : ℝ)) / (((j : ℝ) + 1) * ((k : ℝ) + 1)) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have hgap : 0 ≤ ((k : ℝ) - (j : ℝ) - 1) * ((j : ℝ) + 1) :=
          mul_nonneg (by linarith) hj1.le
        nlinarith
      calc (r / 2) / (((j : ℝ) + 1) * ((j : ℝ) + 2))
          = (r / 2) * (1 / (((j : ℝ) + 1) * ((j : ℝ) + 2))) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left h2 (by positivity)
    have h2 : (r / 2) / (4 * ((k : ℝ) + 1) * ((k : ℝ) + 2)) ≤
        (r / 2) / (4 * ((j : ℝ) + 1) * ((j : ℝ) + 2)) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith)
    have h3 : (r / 2) / (4 * ((j : ℝ) + 1) * ((j : ℝ) + 2)) +
        (r / 2) / (4 * ((j : ℝ) + 1) * ((j : ℝ) + 2)) =
        ((r / 2) / (((j : ℝ) + 1) * ((j : ℝ) + 2))) / 2 := by field_simp; ring
    have hpos_term : 0 < (r / 2) / (((j : ℝ) + 1) * ((j : ℝ) + 2)) := by positivity
    linarith
  have hA_fin : ∀ k, (riemannianVolume I M).restrict (Ω : Set M) (A k) ≠ (∞ : ℝ≥0∞) := fun k ↦ by
    have hK : IsCompact (φ.symm '' closedBall (φ c) (r / 2 + r / 4)) :=
      (isCompact_closedBall (φ c) (r / 2 + r / 4)).image_of_continuousOn
        ((continuousOn_extChartAt_symm c).mono (hcb_ball.trans (fun z hz ↦ (hball hz).1)))
    have hsub : A k ⊆ φ.symm '' closedBall (φ c) (r / 2 + r / 4) := fun x hx ↦
      ⟨φ x, hballK_cb k hx.2, φ.left_inv hx.1⟩
    exact ((Measure.restrict_le_self (A k)).trans_lt
      ((measure_mono hsub).trans_lt hK.measure_lt_top)).ne
  refine TauCeti.not_finiteDimensional_Lp_of_pairwise_disjoint (fun k ↦ (hA_open k).measurableSet)
    hA_fin (fun k ↦ ?_) hA_disj
  rw [Measure.restrict_apply (hA_open k).measurableSet, inter_eq_left.mpr (hA_sub k)]
  exact ((hA_open k).measure_pos (riemannianVolume I M) (hA_ne k)).ne'

/-- **Complete orthonormal Dirichlet eigenbasis on precompact domains**: on any nonempty open
subset `Ω : Opens M` with compact closure in a positive-dimensional boundaryless smooth Riemannian
manifold `(M, g)`, `L²(Ω)` admits an `ℕ`-indexed orthonormal basis `(b k)` represented by
`u k ∈ DomainH10 I Ω` with monotone nonnegative eigenvalues `eig k → ∞` satisfying the weak
Dirichlet eigenvalue equation and diagonalizing every resolvent `dirichletResolventL2 I Ω hlam`. -/
theorem exists_dirichlet_eigenbasis_of_isCompact_closure
    (hdim : 1 ≤ Module.finrank ℝ E) (Ω : Opens M) (hne : (Ω : Set M).Nonempty)
    (hΩ : IsCompact (closure (Ω : Set M))) :
    ∃ (b : HilbertBasis ℕ ℝ (Lp ℝ 2 ((riemannianVolume I M).restrict (Ω : Set M))))
      (eig : ℕ → ℝ) (u : ℕ → DomainH10 I Ω),
      Monotone eig ∧
      (∀ k, 0 ≤ eig k) ∧
      Tendsto eig atTop atTop ∧
      (∀ k, DomainH10.toLpRestrict I Ω (u k) = b k) ∧
      (∀ k (v : DomainH10 I Ω),
        DomainH10.dirichletForm (u k) v = eig k * ⟪b k, DomainH10.toLpRestrict I Ω v⟫_ℝ) ∧
      (∀ k {lam : ℝ} (hlam : 0 < lam),
        dirichletResolventL2 I Ω hlam (b k) = (eig k + lam)⁻¹ • b k) := by
  classical
  have _ : LocallyCompactSpace H := I.locallyCompactSpace
  have _ : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  let H' := Lp ℝ 2 ((riemannianVolume I M).restrict (Ω : Set M))
  let J := DomainH10.toLpRestrict I Ω
  have hB1 : IsCoercive (dirichletResolventForm I Ω 1) :=
    isCoercive_dirichletResolventForm I Ω one_pos
  have hComp : IsCompactOperator J := isCompactOperator_toLpRestrict_of_isCompact_closure hΩ
  have hJ_dense : DenseRange J := DomainH10.denseRange_toLpRestrict Ω
  obtain ⟨s, b, kappa, u, hb, hkappa_pos, _, hJu, heq, hsum⟩ :=
    hB1.exists_hilbertBasis_forall_apply_eq_smul_inner hComp hJ_dense
      (dirichletResolventForm_symm I Ω 1)
  have hSx : ∀ x : s, hB1.formSolutionOperator J (b x) = (kappa x)⁻¹ • b x := fun x ↦ by
    have hs1 := hsum (b x)
    have hsing : ∀ y : s, (kappa y)⁻¹ • b.repr (b x) y • b y =
        if y = x then (kappa x)⁻¹ • b x else 0 := fun y ↦ by
      rw [b.repr_apply_apply, orthonormal_iff_ite.mp b.orthonormal y x]
      split_ifs with h
      · subst h; simp
      · simp
    simp_rw [hsing] at hs1
    exact hs1.unique (hasSum_ite_eq x ((kappa x)⁻¹ • b x))
  have hfin : ∀ R : ℝ, {x : s | kappa x ≤ R}.Finite := fun R ↦ by
    by_contra hinf
    have _ : Infinite {x : s | kappa x ≤ R} := Set.infinite_coe_iff.mpr hinf
    let emb : ℕ ↪ {x : s | kappa x ≤ R} := Infinite.natEmbedding _
    let seq : ℕ → s := fun k ↦ (emb k).val
    have hseq_inj : Function.Injective seq := fun j k hjk ↦ emb.injective (Subtype.ext hjk)
    have hseq_le : ∀ k, kappa (seq k) ≤ R := fun k ↦ (emb k).property
    let S := hB1.formSolutionOperator J
    have hS_comp : IsCompactOperator S := hB1.isCompactOperator_formSolutionOperator hComp
    have hK : IsCompact (closure (S '' closedBall (0 : H') 1)) :=
      hS_comp.isCompact_closure_image_closedBall 1
    have hmem : ∀ k, S (b (seq k)) ∈ closure (S '' closedBall (0 : H') 1) := fun k ↦
      subset_closure ⟨b (seq k), by rw [mem_closedBall_zero_iff, b.orthonormal.norm_eq_one], rfl⟩
    obtain ⟨y, _, φ, hφ_mono, hφ_tend⟩ := hK.tendsto_subseq hmem
    have hc_pos : 0 < (max R 1)⁻¹ := inv_pos.mpr (by positivity)
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hφ_tend) ((max R 1)⁻¹ / 2) (half_pos hc_pos)
    have hdist_lt : dist (S (b (seq (φ N)))) (S (b (seq (φ (N + 1))))) < (max R 1)⁻¹ := by
      calc dist (S (b (seq (φ N)))) (S (b (seq (φ (N + 1)))))
          ≤ dist (S (b (seq (φ N)))) y + dist y (S (b (seq (φ (N + 1))))) := dist_triangle _ _ _
        _ = dist (S (b (seq (φ N)))) y + dist (S (b (seq (φ (N + 1))))) y := by rw [dist_comm y]
        _ < (max R 1)⁻¹ / 2 + (max R 1)⁻¹ / 2 :=
            add_lt_add (hN N le_rfl) (hN (N + 1) (Nat.le_succ N))
        _ = (max R 1)⁻¹ := add_halves _
    have hne_idx : seq (φ N) ≠ seq (φ (N + 1)) := fun h ↦
      (Nat.lt_succ_self N).ne (hφ_mono.injective (hseq_inj h))
    have horth : ⟪b (seq (φ N)), b (seq (φ (N + 1)))⟫_ℝ = 0 := b.orthonormal.2 hne_idx
    have hnorm_sq : ‖S (b (seq (φ N))) - S (b (seq (φ (N + 1))))‖ ^ 2 =
        ((kappa (seq (φ N)))⁻¹) ^ 2 + ((kappa (seq (φ (N + 1))))⁻¹) ^ 2 := by
      rw [hSx, hSx, norm_sub_sq_real, norm_smul, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr (hkappa_pos _).le),
        Real.norm_of_nonneg (inv_nonneg.mpr (hkappa_pos _).le),
        b.orthonormal.norm_eq_one, b.orthonormal.norm_eq_one, mul_one, mul_one,
        real_inner_smul_left, real_inner_smul_right, horth]
      ring
    have hinv_ge : (max R 1)⁻¹ ≤ (kappa (seq (φ N)))⁻¹ :=
      inv_anti₀ (hkappa_pos _) ((hseq_le _).trans (le_max_left R 1))
    have hge : (max R 1)⁻¹ ≤ ‖S (b (seq (φ N))) - S (b (seq (φ (N + 1))))‖ := by
      rw [← sq_le_sq₀ hc_pos.le (norm_nonneg _), hnorm_sq]
      nlinarith [sq_nonneg (kappa (seq (φ (N + 1))))⁻¹]
    rw [dist_eq_norm] at hdist_lt
    linarith
  have _ : Infinite s := by
    by_contra hnot
    rw [not_infinite_iff_finite] at hnot
    have _ : Fintype s := Fintype.ofFinite s
    have _ : FiniteDimensional ℝ H' := Module.Finite.of_basis b.toOrthonormalBasis.toBasis
    exact not_finiteDimensional_Lp_restrict I hdim hne ‹_›
  obtain ⟨e, he_mono⟩ := exists_equiv_monotone_comp_of_finite_setOf_le kappa hfin
  have he_tend : Tendsto (kappa ∘ e) atTop atTop :=
    tendsto_comp_atTop_of_finite_setOf_le hfin e.injective
  let bNat : HilbertBasis ℕ ℝ H' :=
    HilbertBasis.mk (b.orthonormal.comp e e.injective) (by
      rw [Set.range_comp, e.range_eq_univ, Set.image_univ, b.dense_span])
  have hbNat_eq : ∀ k, bNat k = b (e k) := fun k ↦ by
    simp [bNat, HilbertBasis.coe_mk]
  let eig : ℕ → ℝ := fun k ↦ kappa (e k) - 1
  let uNat : ℕ → DomainH10 I Ω := fun k ↦ u (e k)
  have hJu_nat : ∀ k, J (uNat k) = bNat k := fun k ↦ by
    rw [hbNat_eq k, congrFun hb (e k), hJu (e k)]
  have heig_eq : ∀ k (v : DomainH10 I Ω),
      DomainH10.dirichletForm (uNat k) v = eig k * ⟪bNat k, J v⟫_ℝ := fun k v ↦ by
    have h1 := heq (e k) v
    rw [dirichletResolventForm_apply, one_mul, DomainH10.massForm_apply,
      ← DomainH10.inner_toLpRestrict] at h1
    change DomainH10.dirichletForm (uNat k) v + ⟪J (uNat k), J v⟫_ℝ =
      kappa (e k) * ⟪J (uNat k), J v⟫_ℝ at h1
    rw [hJu_nat k] at h1
    dsimp only [eig]
    linarith
  have heig_nonneg : ∀ k, 0 ≤ eig k := fun k ↦ by
    have hD := DomainH10.dirichletForm_self_nonneg (uNat k)
    rw [heig_eq k (uNat k), hJu_nat k, real_inner_self_eq_norm_sq,
      bNat.orthonormal.norm_eq_one k, one_pow, mul_one] at hD
    exact hD
  have heig_mono : Monotone eig := fun j k hjk ↦ sub_le_sub_right (he_mono hjk) 1
  have heig_tend : Tendsto eig atTop atTop :=
    Filter.tendsto_atTop_add_const_right atTop (-1 : ℝ) he_tend
  refine ⟨bNat, eig, uNat, heig_mono, heig_nonneg, heig_tend, hJu_nat, heig_eq, ?_⟩
  intro k lam hlam
  have hpos : 0 < eig k + lam := by linarith [heig_nonneg k]
  have hsol : (eig k + lam)⁻¹ • uNat k = dirichletResolventH10 I Ω hlam (bNat k) := by
    refine eq_dirichletResolventH10 I Ω hlam fun v ↦ ?_
    simp only [map_smul, smul_apply, smul_eq_mul, heig_eq k v,
      DomainH10.massForm_apply, ← DomainH10.inner_toLpRestrict]
    change (eig k + lam)⁻¹ * (eig k * ⟪bNat k, J v⟫_ℝ) +
        lam * ((eig k + lam)⁻¹ * ⟪J (uNat k), J v⟫_ℝ) = ⟪bNat k, J v⟫_ℝ
    rw [hJu_nat k]
    field_simp [hpos.ne']
  rw [dirichletResolventL2_apply, ← hsol, map_smul]
  exact congrArg ((eig k + lam)⁻¹ • ·) (hJu_nat k)

end DirichletEigenbasis

end PaperLib.RiemannianGeometry

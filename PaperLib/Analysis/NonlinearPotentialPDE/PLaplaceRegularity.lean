/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.NonlinearPotentialPDE.FrozenMetric
public import PaperLib.Analysis.NonlinearPotentialPDE.NeumannPLaplacian
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Distribution.TestFunction
public import Mathlib.Topology.MetricSpace.Holder
public import TauCeti.Geometry.Manifold.Riemannian.Basic

import PaperLib.Analysis.NonlinearPotentialPDE.PLaplaceCampanato
import PaperLib.Analysis.NonlinearPotentialPDE.PLaplaceCubic
import PaperLib.Analysis.NonlinearPotentialPDE.PLaplaceSchauder
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Analysis.Sobolev.W1p.Basic
import TauCeti.Analysis.Sobolev.W1p.ContDiff
import TauCeti.Geometry.Manifold.ContMDiff.ChartCutoff
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Divergence
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Support

/-!
# Interior `C^{1,α}`, `C^2`, and `C^3` Regularity for Weak Riemannian `p`-Laplace Equations

This module proves (under standard Lean axioms) interior elliptic regularity for `C^1` weak
solutions
of the
quasilinear `p`-Laplace equation `-Δ_p v = h(v)` (`1 < p`) on an open subset `Ω` of a
boundaryless smooth Riemannian manifold `(M, g)`:

1. **Weak solutions on open subsets** (`IsWeakPLaplaceSolOn`, `isWeakPLaplaceSolOn_iff`,
   `IsWeakPLaplaceSolOn.mono`, `isWeakPLaplaceSolOn_const_of_eq_zero`,
   `eq_zero_of_isWeakPLaplaceSolOn_const`).
2. **Coordinate pullback on boundaryless manifolds**
   (`exists_chart_weakMetricPLaplace_of_isWeakPLaplaceSolOn`): pulls a weak solution near `x₀ ∈ Ω`
   into a Euclidean ball in `EuclideanSpace ℝ (Fin (m + 1))` via a basis-aligned coordinate
   equivalence, producing a volume-preserving coordinate metric `p`-Laplace equation with smooth
   uniformly positive density and uniformly elliptic metric operator.
3. **Local `C^{1,α}`, `C^2`, and `C^3` interior regularity away from critical points**:
   * `exists_chart_contDiffOn_one_holder_grad_of_isWeakPLaplaceSolOn` (`C^{1,α}` gradient Hölder
     regularity for continuous `h`, via `PLaplaceCampanato`).
   * `contMDiffAt_two_and_pLaplaceBeltrami_eq_of_isWeakPLaplaceSolOn` (`C^2` regularity and
     pointwise `pLaplaceBeltrami I p v x₀ = -h (v x₀)` for `C^1` forcing `h`, via
     `PLaplaceSchauder` and the coordinate divergence bridge).
   * `contMDiffAt_three_and_pLaplaceBeltrami_eq_of_isWeakPLaplaceSolOn` (`C^3` regularity and
     pointwise `pLaplaceBeltrami I p v x₀ = -h (v x₀)` for `C^2` forcing `h`, via `PLaplaceCubic`).

## Main declarations

* `TauCeti.Manifold.IsWeakPLaplaceSolOn`, `TauCeti.Manifold.isWeakPLaplaceSolOn_iff`,
  `TauCeti.Manifold.IsWeakPLaplaceSolOn.mono`,
  `TauCeti.Manifold.isWeakPLaplaceSolOn_const_of_eq_zero`,
  `TauCeti.Manifold.eq_zero_of_isWeakPLaplaceSolOn_const`,
  `TauCeti.Manifold.exists_chart_weakMetricPLaplace_of_isWeakPLaplaceSolOn`,
  `TauCeti.Manifold.exists_chart_contDiffOn_one_holder_grad_of_isWeakPLaplaceSolOn`,
  `TauCeti.Manifold.contMDiffAt_two_and_pLaplaceBeltrami_eq_of_isWeakPLaplaceSolOn`,
  `TauCeti.Manifold.contMDiffAt_three_and_pLaplaceBeltrami_eq_of_isWeakPLaplaceSolOn`

## References

* Jie He, Youde Wang, Guodong Wei, *Gradient estimate for solutions of the equation $\Delta_p
  v+av^{q}=0$ on a complete Riemannian manifold*, arXiv:2304.08238 (2023) (source licensed under
  CC BY 4.0).
-/

public section
noncomputable section

open Bundle FiberBundle Filter MeasureTheory Metric Riemannian.Tensor Set Topology
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace Manifold Matrix NNReal

namespace TauCeti.Manifold

/-! ### 1. Weak `p`-Laplace Solutions on Open Subsets -/

section WeakPLaplaceSolOn

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

/-- A `C^1` function `v : M → ℝ` is a weak solution of `-Δ_p v = h(v)` on `Ω ⊆ M` if for every
compactly supported `C^1` test function `ψ` with `tsupport ψ ⊆ Ω`,
`∫ x in Ω, ⟪J_p(∇v(x)), ∇ψ(x)⟫ = ∫ x in Ω, h(v(x)) * ψ(x)` with respect to the Riemannian
volume measure. -/
def IsWeakPLaplaceSolOn (p : ℝ) (h : ℝ → ℝ) (Ω : Set M) (v : M → ℝ) : Prop :=
  ContMDiffOn I 𝓘(ℝ) 1 v Ω ∧
  ∀ ψ : M → ℝ, ContMDiff I 𝓘(ℝ) 1 ψ → HasCompactSupport ψ → tsupport ψ ⊆ Ω →
    ∫ x in Ω, inner ℝ (TauCeti.PDE.pLaplaceVec p (mgradient I v x)) (mgradient I ψ x)
        ∂(TauCeti.riemannianVolume I M) =
      ∫ x in Ω, h (v x) * ψ x ∂(TauCeti.riemannianVolume I M)

/-- Definitional characterization of `IsWeakPLaplaceSolOn`. -/
@[grind =]
theorem isWeakPLaplaceSolOn_iff (p : ℝ) (h : ℝ → ℝ) (Ω : Set M) (v : M → ℝ) :
    IsWeakPLaplaceSolOn I p h Ω v ↔
      ContMDiffOn I 𝓘(ℝ) 1 v Ω ∧
      ∀ ψ : M → ℝ, ContMDiff I 𝓘(ℝ) 1 ψ → HasCompactSupport ψ → tsupport ψ ⊆ Ω →
        ∫ x in Ω, inner ℝ (TauCeti.PDE.pLaplaceVec p (mgradient I v x)) (mgradient I ψ x)
            ∂(TauCeti.riemannianVolume I M) =
          ∫ x in Ω, h (v x) * ψ x ∂(TauCeti.riemannianVolume I M) := Iff.rfl

/-- Any constant function `c` with `h c = 0` is a weak solution of `-Δ_p v = h(v)` on `Ω ⊆ M`. -/
theorem isWeakPLaplaceSolOn_const_of_eq_zero {p c : ℝ} {h : ℝ → ℝ} {Ω : Set M} (hc : h c = 0) :
    IsWeakPLaplaceSolOn I p h Ω (Function.const M c) := by
  refine ⟨contMDiffOn_const, fun ψ _ _ _ ↦ ?_⟩
  rw [show Function.const M c = fun _ ↦ c from rfl]; simp [mgradient_const, hc]

/-- If a constant function `c` is a weak solution of `-Δ_p v = h(v)` on a nonempty open subset `Ω`
of a Hausdorff boundaryless Riemannian manifold, then `h c = 0`. -/
theorem eq_zero_of_isWeakPLaplaceSolOn_const [T2Space M] [I.Boundaryless]
    {p c : ℝ} {h : ℝ → ℝ} {Ω : Set M} (hΩ : IsOpen Ω) (hne : Ω.Nonempty)
    (hv : IsWeakPLaplaceSolOn I p h Ω (Function.const M c)) : h c = 0 := by
  obtain ⟨x₀, hx₀⟩ := hne
  let φ := extChartAt I x₀
  have hU_open : IsOpen (φ.target ∩ φ.symm ⁻¹' Ω) :=
    (continuousOn_extChartAt_symm x₀).isOpen_inter_preimage (isOpen_extChartAt_target x₀) hΩ
  have hy₀_mem : φ x₀ ∈ φ.target ∩ φ.symm ⁻¹' Ω :=
    ⟨mem_extChartAt_target x₀, by
      change φ.symm (φ x₀) ∈ Ω; rwa [φ.left_inv (mem_extChartAt_source x₀)]⟩
  obtain ⟨r, hr, hball_sub⟩ := Metric.isOpen_iff.mp hU_open (φ x₀) hy₀_mem
  let b : ContDiffBump (φ x₀) := ⟨r / 4, r / 2, by positivity, by linarith⟩
  have hb_tsupp : tsupport b ⊆ φ.target ∩ φ.symm ⁻¹' Ω := by
    rw [b.tsupport_eq]; exact (closedBall_subset_ball (by linarith : r / 2 < r)).trans hball_sub
  obtain ⟨ψ, hψ_cd, hψ_supp, hψ_tsupp, hψ_eq⟩ :=
    TauCeti.Manifold.exists_contMDiff_comp_extChartAt_symm_eq (I := I) (n := 1) (c := x₀)
      (b.contDiff (n := 1)) b.hasCompactSupport (hb_tsupp.trans inter_subset_left)
  have hψ_sub_Ω : tsupport ψ ⊆ Ω := fun x hx ↦ by
    obtain ⟨y, hy, rfl⟩ := hψ_tsupp hx; exact (hb_tsupp hy).2
  have hψ_nonneg : ∀ x, 0 ≤ ψ x := fun x ↦ by
    by_cases hx : x ∈ tsupport ψ
    · obtain ⟨y, hy, rfl⟩ := hψ_tsupp hx; rw [hψ_eq y (hb_tsupp hy).1]; exact b.nonneg
    · rw [image_eq_zero_of_notMem_tsupport hx]
  have hψ_x₀ : ψ x₀ = 1 := by
    have h1 := hψ_eq (φ x₀) (mem_extChartAt_target x₀)
    change ψ (φ.symm (φ x₀)) = b (φ x₀) at h1
    rw [φ.left_inv (mem_extChartAt_source x₀)] at h1
    exact h1.trans (b.one_of_mem_closedBall (mem_closedBall_self (by positivity)))
  have hpos : 0 < ∫ x in Ω, ψ x ∂(TauCeti.riemannianVolume I M) := by
    rw [integral_pos_iff_support_of_nonneg hψ_nonneg
      (hψ_cd.continuous.integrable_of_hasCompactSupport hψ_supp).integrableOn]
    have hV_pos : 0 < TauCeti.riemannianVolume I M (Ω ∩ {x | 0 < ψ x}) :=
      (Measure.IsOpenPosMeasure.open_pos _ (hΩ.inter (isOpen_lt continuous_const hψ_cd.continuous))
        ⟨x₀, hx₀, by change 0 < ψ x₀; rw [hψ_x₀]; exact zero_lt_one⟩).bot_lt
    rw [Measure.restrict_apply' hΩ.measurableSet]
    exact hV_pos.trans_le (measure_mono fun x ⟨hxΩ, hxpos⟩ ↦ ⟨hxpos.ne', hxΩ⟩)
  have hweak := hv.2 ψ hψ_cd hψ_supp hψ_sub_Ω
  have hL : ∫ x in Ω, inner ℝ (TauCeti.PDE.pLaplaceVec p
      (mgradient I (Function.const M c) x)) (mgradient I ψ x)
      ∂(TauCeti.riemannianVolume I M) = 0 := by
    rw [show Function.const M c = fun _ ↦ c from rfl]; simp [mgradient_const]
  rw [hL, show (fun x ↦ h (Function.const M c x) * ψ x) = fun x ↦ h c * ψ x from rfl,
    integral_const_mul] at hweak
  exact (mul_eq_zero.mp hweak.symm).resolve_right hpos.ne'

end WeakPLaplaceSolOn

/-- A weak solution on `Ω` restricts to a weak solution on any subset `Ω' ⊆ Ω`. -/
theorem IsWeakPLaplaceSolOn.mono {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    {p : ℝ} {h : ℝ → ℝ} {Ω Ω' : Set M} {v : M → ℝ}
    (hv : IsWeakPLaplaceSolOn I p h Ω v) (hsub : Ω' ⊆ Ω) :
    IsWeakPLaplaceSolOn I p h Ω' v := by
  refine ⟨hv.1.mono hsub, fun ψ hψ hψc hψs ↦ ?_⟩
  have hzero : ∀ x, x ∉ Ω' → ψ x = 0 ∧ mgradient I ψ x = 0 := fun x hx ↦ by
    have hnot : x ∉ tsupport ψ := fun hmem ↦ hx (hψs hmem)
    exact ⟨image_eq_zero_of_notMem_tsupport hnot,
      mgradient_eq_zero_iff.mpr ((notMem_tsupport_iff_eventuallyEq.mp hnot).mvfderiv_eq.trans
        mvfderiv_zero)⟩
  have h1 := hv.2 ψ hψ hψc (hψs.trans hsub)
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx ↦ by
        rw [(hzero x fun h' ↦ hx (hsub h')).2, inner_zero_right]),
      setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx ↦ by
        rw [(hzero x fun h' ↦ hx (hsub h')).1, mul_zero])] at h1
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx ↦ by
        rw [(hzero x hx).2, inner_zero_right]),
      setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx ↦ by
        rw [(hzero x hx).1, mul_zero])]
  exact h1

/-! ### 2. Basis-Aligned Coordinate Metric, Volume Bridge, and Divergence Bridge -/

section CoordMetric

private abbrev stdVec {m : ℕ} (i : Fin (m + 1)) : EuclideanSpace ℝ (Fin (m + 1)) :=
  EuclideanSpace.single i (1 : ℝ)

private def coordEquiv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {m : ℕ} (hm : Module.finrank ℝ E = m + 1) :
    E ≃L[ℝ] EuclideanSpace ℝ (Fin (m + 1)) :=
  (((Module.finBasis ℝ E).reindex (finCongr hm)).equivFun.trans
    (WithLp.linearEquiv 2 ℝ (Fin (m + 1) → ℝ)).symm).toContinuousLinearEquiv

private lemma coordEquiv_apply_eq_repr {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {m : ℕ} (hm : Module.finrank ℝ E = m + 1)
    (v : E) (k : Fin (Module.finrank ℝ E)) :
    coordEquiv hm v (finCongr hm k) = (Module.finBasis ℝ E).repr v k := by
  simp [coordEquiv]

private lemma coordEquiv_finBasis {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {m : ℕ} (hm : Module.finrank ℝ E = m + 1)
    (k : Fin (Module.finrank ℝ E)) :
    coordEquiv hm (Module.finBasis ℝ E k) = stdVec (finCongr hm k) := by
  ext j
  have hj : j = finCongr hm ((finCongr hm).symm j) := ((finCongr hm).apply_symm_apply j).symm
  conv_lhs => rw [hj]
  rw [coordEquiv_apply_eq_repr, Module.Basis.repr_self, Finsupp.single_apply,
    show stdVec (finCongr hm k) j = if j = finCongr hm k then 1 else 0 by simp [stdVec]]
  congr 1; exact propext ((finCongr hm).symm_apply_eq)

private lemma coordEquiv_symm_stdVec {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {m : ℕ} (hm : Module.finrank ℝ E = m + 1) (i : Fin (m + 1)) :
    (coordEquiv hm).symm (stdVec i) = Module.finBasis ℝ E ((finCongr hm).symm i) := by
  apply (coordEquiv hm).injective
  rw [(coordEquiv hm).apply_symm_apply, coordEquiv_finBasis, Equiv.apply_symm_apply]

private lemma map_finBasis_addHaar_coordEquiv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {m : ℕ} (hm : Module.finrank ℝ E = m + 1) :
    Measure.map (coordEquiv hm) (Module.finBasis ℝ E).addHaar =
      (volume : Measure (EuclideanSpace ℝ (Fin (m + 1)))) := by
  let b := (Module.finBasis ℝ E).reindex (finCongr hm)
  rw [← Module.Basis.addHaar_reindex (Module.finBasis ℝ E) (finCongr hm),
    Module.Basis.map_addHaar b (coordEquiv hm)]
  have hmap : b.map (coordEquiv hm).toLinearEquiv =
      (EuclideanSpace.basisFun (Fin (m + 1)) ℝ).toBasis := by
    refine Module.Basis.eq_of_apply_eq fun i ↦ ?_
    simp only [b, Module.Basis.map_apply, Module.Basis.reindex_apply,
      ContinuousLinearEquiv.coe_toLinearEquiv, OrthonormalBasis.coe_toBasis,
      EuclideanSpace.basisFun_apply]
    rw [coordEquiv_finBasis, Equiv.apply_symm_apply]
  rw [hmap, (EuclideanSpace.basisFun (Fin (m + 1)) ℝ).addHaar_eq_volume]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

local instance instManifoldOne_Interior : IsManifold I 1 M :=
  IsManifold.of_le (n := (∞ : ℕ∞ω)) (by simp)

local instance instManifoldTwo_Interior : IsManifold I 2 M :=
  IsManifold.of_le (n := (∞ : ℕ∞ω)) (by simp)

local instance instManifoldOneAddOne_Interior : IsManifold I (1 + 1) M :=
  IsManifold.of_le (n := (∞ : ℕ∞ω)) (by simp)

local instance instManifoldTopAddOne_Interior : IsManifold I ((∞ : ℕ∞ω) + 1) M :=
  IsManifold.of_le (n := (∞ : ℕ∞ω)) (by simp)

private lemma setIntegral_riemannianVolume_eq_volume_coord
    [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    {m : ℕ} (hm : Module.finrank ℝ E = m + 1)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {α : M} {s : Set M} (hs : s ⊆ (chartAt H α).source) (hs' : MeasurableSet s) (f : M → F) :
    ∫ x in s, f x ∂TauCeti.riemannianVolume I M =
      ∫ y in (coordEquiv hm) '' ((extChartAt I α) '' s),
        TauCeti.chartVolumeDensity (I := I) α ((extChartAt I α).symm ((coordEquiv hm).symm y)) •
          f ((extChartAt I α).symm ((coordEquiv hm).symm y)) := by
  let _ : MeasurableSpace E := TauCeti.extChartAtMeasurableSpaceE
  let _ : BorelSpace E := TauCeti.extChartAtBorelSpaceE
  let e := coordEquiv hm
  rw [TauCeti.setIntegral_riemannianVolume_of_subset hs hs',
    ← map_finBasis_addHaar_coordEquiv hm]
  have hmap := e.toHomeomorph.measurableEmbedding.setIntegral_map
    (μ := (Module.finBasis ℝ E).addHaar) (s := e '' ((extChartAt I α) '' s))
    (g := fun y ↦ TauCeti.chartVolumeDensity (I := I) α ((extChartAt I α).symm (e.symm y)) •
      f ((extChartAt I α).symm (e.symm y)))
  have hpre : e.toHomeomorph ⁻¹' (e '' ((extChartAt I α) '' s)) = (extChartAt I α) '' s := by
    ext z; simp [e]
  rw [hpre] at hmap
  simpa only [ContinuousLinearEquiv.coe_toHomeomorph, e.symm_apply_apply] using hmap.symm

section LocalFrame

variable {m : ℕ} (hm : Module.finrank ℝ E = m + 1)

private def localFrame (α : M) (i : Fin (m + 1)) (x : M) : TangentSpace I x :=
  chartLocalFrame (I := I) α ((finCongr hm).symm i) x

private def localGram (α : M) (x : M) : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
  Matrix.gram ℝ fun i ↦ localFrame (I := I) hm α i x

private def localInvGram (α : M) (x : M) : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
  (localGram (I := I) hm α x)⁻¹

omit [RiemannianBundle fun x : M ↦ TangentSpace I x] in
private lemma linearIndependent_localFrame (α : M) {x : M} (hx : x ∈ (extChartAt I α).source) :
    LinearIndependent ℝ fun i : Fin (m + 1) ↦ localFrame (I := I) hm α i x := by
  let T := trivializationAt E (TangentSpace I) α
  have hxb : x ∈ T.baseSet := by
    simpa only [T, TangentBundle.trivializationAt_baseSet, ← extChartAt_source (I := I)] using hx
  have hli : LinearIndependent ℝ
      (fun i : Fin (m + 1) ↦ Module.finBasis ℝ E ((finCongr hm).symm i)) := by
    convert ((Module.finBasis ℝ E).reindex (finCongr hm)).linearIndependent using 1
    funext i; simp
  have hinj : Function.Injective (T.symmL ℝ x) := fun u v huv ↦ by
    simpa only [T.continuousLinearMapAt_symmL hxb] using congrArg (T.continuousLinearMapAt ℝ x) huv
  have hmap := hli.map' (T.symmL ℝ x).toLinearMap (LinearMap.ker_eq_bot.mpr hinj)
  convert hmap using 1
  funext i; exact chartLocalFrame_eq_symmL (I := I) α x ((finCongr hm).symm i)

private lemma localGram_det_pos (α : M) {x : M} (hx : x ∈ (extChartAt I α).source) :
    0 < (localGram (I := I) hm α x).det := by
  have hpd : (localGram (I := I) hm α x).PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun c hc ↦ ?_
    · ext i j; simp [localGram, Matrix.gram_apply, real_inner_comm]
    · have hsum : dotProduct (star c) ((localGram (I := I) hm α x).mulVec c) =
          ‖∑ i, c i • localFrame (I := I) hm α i x‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, sum_inner]
        simp only [dotProduct, Matrix.mulVec, localGram, Matrix.gram_apply, star_trivial,
          inner_sum, real_inner_smul_left, real_inner_smul_right, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hsum]
      exact sq_pos_of_pos (norm_pos_iff.mpr fun h0 ↦
        hc (funext (Fintype.linearIndependent_iff.mp
          (linearIndependent_localFrame (I := I) hm α hx) c h0)))
  exact hpd.det_pos

private lemma localInvGram_mul (α : M) {x : M} (hx : x ∈ (extChartAt I α).source) :
    localInvGram (I := I) hm α x * localGram (I := I) hm α x = 1 :=
  Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (localGram_det_pos (I := I) hm α hx).ne')

private lemma localInvGram_transpose (α : M) (x : M) :
    (localInvGram (I := I) hm α x)ᵀ = localInvGram (I := I) hm α x := by
  dsimp only [localInvGram]; rw [Matrix.transpose_nonsing_inv]
  congr 1; ext i j; simp [localGram, Matrix.gram_apply, real_inner_comm]

private def localCovec (α x : M) (v : TangentSpace I x) : EuclideanSpace ℝ (Fin (m + 1)) :=
  WithLp.toLp 2 fun i ↦ inner ℝ v (localFrame (I := I) hm α i x)

private lemma localCovec_zero (α x : M) : localCovec (I := I) hm α x 0 = 0 := by
  ext i; simp [localCovec]

private lemma inner_localCovec_eq (α x : M) (v : TangentSpace I x)
    (w : EuclideanSpace ℝ (Fin (m + 1))) :
    ⟪localCovec (I := I) hm α x v, w⟫_ℝ =
      inner ℝ v ((trivializationAt E (TangentSpace I) α).symmL ℝ x ((coordEquiv hm).symm w)) := by
  have hw : w = ∑ i : Fin (m + 1), w i • stdVec i := by
    ext j; simp [stdVec, Finset.sum_apply, Pi.single_apply]
  conv_rhs => rw [hw, map_sum, map_sum, inner_sum]
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul, map_smul, real_inner_smul_right, star_trivial, coordEquiv_symm_stdVec]
  simp only [localCovec, localFrame, chartLocalFrame_eq_symmL]

omit [FiniteDimensional ℝ E] [RiemannianBundle fun x : M ↦ TangentSpace I x] in
private lemma mvfderiv_extChartAt_symmL_general (α : M) {x : M}
    (hx : x ∈ (extChartAt I α).source) (w : E) :
    mvfderiv I (extChartAt I α) x ((trivializationAt E (TangentSpace I) α).symmL ℝ x w) = w := by
  have hxs : x ∈ (chartAt H α).source := by rwa [← extChartAt_source (I := I)]
  have hxb : x ∈ (trivializationAt E (TangentSpace I) α).baseSet := by
    simpa only [TangentBundle.trivializationAt_baseSet] using hxs
  rw [mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply, NormedSpace.fromTangentSpace_apply]
  exact (congrArg (fun L : TangentSpace I x →L[ℝ] E ↦
      L ((trivializationAt E (TangentSpace I) α).symmL ℝ x w))
    (TangentBundle.continuousLinearMapAt_trivializationAt hxs).symm).trans
    ((trivializationAt E (TangentSpace I) α).continuousLinearMapAt_symmL hxb w)

private lemma localCovec_mgradient_eq_gradient (α : M) {x : M} (hx : x ∈ (extChartAt I α).source)
    {f : M → ℝ} {F : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    (hF : DifferentiableAt ℝ F (coordEquiv hm (extChartAt I α x)))
    (heq : f =ᶠ[𝓝 x] (F ∘ coordEquiv hm) ∘ extChartAt I α) :
    localCovec (I := I) hm α x (mgradient I f x) =
      ∇ F (coordEquiv hm (extChartAt I α x)) := by
  have hxs : x ∈ (chartAt H α).source := by rwa [← extChartAt_source (I := I)]
  have hφd : MDifferentiableAt I 𝓘(ℝ, E) (extChartAt I α) x :=
    (contMDiffAt_extChartAt' (I := I) (n := 1) hxs).mdifferentiableAt one_ne_zero
  have hFe : DifferentiableAt ℝ (F ∘ coordEquiv hm) (extChartAt I α x) :=
    hF.comp (extChartAt I α x) (coordEquiv hm).differentiableAt
  have hgr : fderiv ℝ F (coordEquiv hm (extChartAt I α x)) =
      innerSL ℝ (∇ F (coordEquiv hm (extChartAt I α x))) :=
    (hasGradientAt_iff_hasFDerivAt.mp hF.hasGradientAt).fderiv
  ext i
  change inner ℝ (mgradient I f x) (localFrame (I := I) hm α i x) = _
  rw [inner_mgradient, heq.mvfderiv_eq, localFrame, chartLocalFrame_eq_symmL,
    mvfderiv_comp_apply_of_differentiableAt hFe hφd, mvfderiv_extChartAt_symmL_general α hx,
    (hF.hasFDerivAt.comp (extChartAt I α x) (coordEquiv hm).hasFDerivAt).fderiv,
    ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, coordEquiv_finBasis,
    Equiv.apply_symm_apply, hgr, innerSL_apply_apply, EuclideanSpace.inner_single_right]
  simp

private def localMetricOp (α : M) (y : EuclideanSpace ℝ (Fin (m + 1))) :
    EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (m + 1)) :=
  ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
    localInvGram (I := I) hm α ((extChartAt I α).symm ((coordEquiv hm).symm y)) i j •
      (innerSL ℝ (stdVec j)).smulRight (stdVec i)

private lemma localMetricOp_apply (α : M) (y ξ : EuclideanSpace ℝ (Fin (m + 1))) (i : Fin (m + 1)) :
    localMetricOp (I := I) hm α y ξ i =
      ∑ j : Fin (m + 1),
        localInvGram (I := I) hm α ((extChartAt I α).symm ((coordEquiv hm).symm y)) i j * ξ j := by
  dsimp only [localMetricOp]
  simp only [FunLike.coe_sum, Finset.sum_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
    innerSL_apply_apply, WithLp.ofLp_sum, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
    stdVec, EuclideanSpace.inner_single_left, PiLp.ofLp_single, Pi.single_apply,
    starRingEnd_apply, star_one, one_mul, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [Finset.sum_ite_eq]; simp

private lemma localMetricOp_isSymmetric (α : M) (y : EuclideanSpace ℝ (Fin (m + 1))) :
    (localMetricOp (I := I) hm α y).toLinearMap.IsSymmetric := by
  intro ξ η
  rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
  simp only [dotProduct, ContinuousLinearMap.coe_coe, localMetricOp_apply,
    star_trivial, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  have hsym := congrFun (congrFun (localInvGram_transpose (I := I) hm α
    ((extChartAt I α).symm ((coordEquiv hm).symm y))) i) j
  simp only [Matrix.transpose_apply] at hsym; rw [hsym]; ring

private lemma localCovec_symmL_localMetricOp (α : M) {y : EuclideanSpace ℝ (Fin (m + 1))}
    (hy : (coordEquiv hm).symm y ∈ (extChartAt I α).target) (ξ : EuclideanSpace ℝ (Fin (m + 1))) :
    localCovec (I := I) hm α ((extChartAt I α).symm ((coordEquiv hm).symm y))
      ((trivializationAt E (TangentSpace I) α).symmL ℝ
        ((extChartAt I α).symm ((coordEquiv hm).symm y))
        ((coordEquiv hm).symm (localMetricOp (I := I) hm α y ξ))) = ξ := by
  let x := (extChartAt I α).symm ((coordEquiv hm).symm y)
  let T := trivializationAt E (TangentSpace I) α
  have hxs : x ∈ (extChartAt I α).source := (extChartAt I α).map_target hy
  ext j
  set η := localMetricOp (I := I) hm α y ξ
  have hη : η = ∑ i : Fin (m + 1), η i • stdVec i := by
    ext k; simp [stdVec, Finset.sum_apply, Pi.single_apply]
  change inner ℝ (T.symmL ℝ x ((coordEquiv hm).symm η)) (localFrame (I := I) hm α j x) = ξ j
  conv_lhs => rw [hη, map_sum, map_sum, sum_inner]
  have h1 : ∀ i, η i = ∑ k, localInvGram (I := I) hm α x k i * ξ k := fun i ↦ by
    simp only [η, localMetricOp_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hsym := congrFun (congrFun (localInvGram_transpose (I := I) hm α x) k) i
    simp only [Matrix.transpose_apply] at hsym; rw [hsym]
  have h2 := fun k ↦ congrFun (congrFun (localInvGram_mul (I := I) hm α hxs) k) j
  simp only [Matrix.mul_apply, Matrix.one_apply] at h2
  calc ∑ i, inner ℝ (T.symmL ℝ x ((coordEquiv hm).symm (η i • stdVec i)))
          (localFrame (I := I) hm α j x)
      = ∑ i, η i * localGram (I := I) hm α x i j :=
        Finset.sum_congr rfl fun i _ ↦ by
          rw [map_smul, map_smul, real_inner_smul_left, coordEquiv_symm_stdVec,
            ← chartLocalFrame_eq_symmL (I := I) α x ((finCongr hm).symm i)]; rfl
    _ = ∑ k, ξ k * (∑ i, localInvGram (I := I) hm α x k i * localGram (I := I) hm α x i j) := by
        simp_rw [h1, Finset.sum_mul]; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun k _ ↦ by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
    _ = ∑ k, ξ k * (if k = j then 1 else 0) := Finset.sum_congr rfl fun k _ ↦ by rw [h2 k]
    _ = ξ j := by simp

private lemma symmL_localMetricOp_localCovec (α : M) {x : M} (hx : x ∈ (extChartAt I α).source)
    (v : TangentSpace I x) :
    (trivializationAt E (TangentSpace I) α).symmL ℝ x
      ((coordEquiv hm).symm (localMetricOp (I := I) hm α (coordEquiv hm (extChartAt I α x))
        (localCovec (I := I) hm α x v))) = v := by
  let T := trivializationAt E (TangentSpace I) α
  have hxb : x ∈ T.baseSet := by
    simpa only [T, TangentBundle.trivializationAt_baseSet, ← extChartAt_source (I := I)] using hx
  let b := T.basisAt ((Module.finBasis ℝ E).reindex (finCongr hm)) hxb
  refine InnerProductSpace.ext_inner_right_basis b fun j ↦ ?_
  have hbj : b j = localFrame (I := I) hm α j x := by
    simp [b, T, localFrame, TauCeti.Manifold.basisAt_apply, chartLocalFrame_eq_symmL]
  rw [hbj]
  have hcov := localCovec_symmL_localMetricOp (I := I) hm α
    (y := coordEquiv hm (extChartAt I α x))
    (by rw [(coordEquiv hm).symm_apply_apply]; exact (extChartAt I α).map_source hx)
    (localCovec (I := I) hm α x v)
  rw [(coordEquiv hm).symm_apply_apply, (extChartAt I α).left_inv hx] at hcov
  simpa only [localCovec] using congrArg (fun ξ : EuclideanSpace ℝ (Fin (m + 1)) ↦ ξ j) hcov

private lemma inner_eq_localMetricOp (α : M) {x : M} (hx : x ∈ (extChartAt I α).source)
    (v w : TangentSpace I x) :
    inner ℝ v w =
      ⟪localMetricOp (I := I) hm α (coordEquiv hm (extChartAt I α x))
          (localCovec (I := I) hm α x v),
        localCovec (I := I) hm α x w⟫_ℝ := by
  symm
  rw [real_inner_comm, inner_localCovec_eq, symmL_localMetricOp_localCovec (I := I) hm α hx v,
    real_inner_comm]

private lemma localCovec_injective (α : M) {x : M} (hx : x ∈ (extChartAt I α).source) :
    Function.Injective (localCovec (I := I) hm α x) := fun v w hvw ↦ by
  rw [← symmL_localMetricOp_localCovec (I := I) hm α hx v,
    ← symmL_localMetricOp_localCovec (I := I) hm α hx w, hvw]

private lemma inner_pLaplaceVec_eq_localMetricOp (α : M) {x : M} (hx : x ∈ (extChartAt I α).source)
    (p : ℝ) (v w : TangentSpace I x) :
    inner ℝ (TauCeti.PDE.pLaplaceVec p v) w =
      ⟪TauCeti.PDE.metricPLaplaceVec p
          (localMetricOp (I := I) hm α (coordEquiv hm (extChartAt I α x)))
          (localCovec (I := I) hm α x v),
        localCovec (I := I) hm α x w⟫_ℝ := by
  have hrpow : ‖v‖ ^ (p - 2) =
      ⟪localMetricOp (I := I) hm α (coordEquiv hm (extChartAt I α x))
          (localCovec (I := I) hm α x v),
        localCovec (I := I) hm α x v⟫_ℝ ^ ((p - 2) / 2) := by
    rw [← inner_eq_localMetricOp (I := I) hm α hx v v, real_inner_self_eq_norm_sq,
      ← Real.rpow_natCast ‖v‖ 2, ← Real.rpow_mul (norm_nonneg v)]; congr 1; ring
  rw [TauCeti.PDE.pLaplaceVec_def, TauCeti.PDE.metricPLaplaceVec_def,
    real_inner_smul_left, real_inner_smul_left, inner_eq_localMetricOp (I := I) hm α hx v w, hrpow]

end LocalFrame

section SmoothLocalMetric

variable [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

local instance instContRiem_Interior :
    IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
    (F := E) (V := fun x : M ↦ TangentSpace I x)

local instance instContMDiffRiemOne_Interior :
    IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
  IsContMDiffRiemannianBundle.of_le (n := (∞ : ℕ∞ω)) (by simp)

omit [RiemannianBundle fun x : M ↦ TangentSpace I x]
  [IsContMDiffRiemannianBundle I ∞ E fun x : M ↦ TangentSpace I x] in
private lemma contMDiffOn_localFrame {m : ℕ} (hm : Module.finrank ℝ E = m + 1) (α : M)
    (i : Fin (m + 1)) :
    ContMDiffOn I I.tangent ∞
      (fun x ↦ (⟨x, localFrame (I := I) hm α i x⟩ : TangentBundle I M))
      (extChartAt I α).source := by
  have hbase : (trivializationAt E (TangentSpace I) α).baseSet = (extChartAt I α).source := by
    rw [TangentBundle.trivializationAt_baseSet, extChartAt_source]
  have h := contMDiffOn_chartLocalFrame (I := I) (n := (∞ : ℕ∞ω)) (M := M) α ((finCongr hm).symm i)
  rwa [hbase] at h

private lemma contMDiffOn_localGram_entry {m : ℕ} (hm : Module.finrank ℝ E = m + 1) (α : M)
    (i j : Fin (m + 1)) :
    ContMDiffOn I 𝓘(ℝ) ∞ (fun x ↦ localGram (I := I) hm α x i j) (extChartAt I α).source :=
  ContMDiffOn.inner_bundle (IB := I) (n := (∞ : ℕ∞ω)) (F := E)
    (E := fun x : M ↦ TangentSpace I x) (b := id)
    (contMDiffOn_localFrame (I := I) hm α i) (contMDiffOn_localFrame (I := I) hm α j)

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M]
  [RiemannianBundle fun x : M ↦ TangentSpace I x]
  [IsContMDiffRiemannianBundle I ∞ E fun x : M ↦ TangentSpace I x] in
private lemma contMDiffOn_matrix_det_general {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : M → Matrix ι ι ℝ} {s : Set M}
    (hA : ∀ i j, ContMDiffOn I 𝓘(ℝ) ∞ (fun x ↦ A x i j) s) :
    ContMDiffOn I 𝓘(ℝ) ∞ (fun x ↦ (A x).det) s := by
  rw [show (fun x ↦ (A x).det) =
      fun x ↦ ∑ σ : Equiv.Perm ι, ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i, A x (σ i) i from by
        funext x; rw [Matrix.det_apply]; simp [Units.smul_def]]
  exact contMDiffOn_finsetSum fun σ _ ↦
    ContMDiffOn.mul contMDiffOn_const (contMDiffOn_finsetProd fun i _ ↦ hA (σ i) i)

private lemma contMDiffOn_localInvGram_entry {m : ℕ} (hm : Module.finrank ℝ E = m + 1) (α : M)
    (i j : Fin (m + 1)) :
    ContMDiffOn I 𝓘(ℝ) ∞ (fun x ↦ localInvGram (I := I) hm α x i j) (extChartAt I α).source := by
  have hdet := contMDiffOn_matrix_det_general (I := I) (contMDiffOn_localGram_entry (I := I) hm α)
  have hadj : ContMDiffOn I 𝓘(ℝ) ∞
      (fun x ↦ (localGram (I := I) hm α x).adjugate i j) (extChartAt I α).source := by
    rw [show (fun x ↦ (localGram (I := I) hm α x).adjugate i j) =
        fun x ↦ ((localGram (I := I) hm α x).updateRow j (Pi.single i (1 : ℝ))).det from
          funext fun x ↦ Matrix.adjugate_apply _ _ _]
    refine contMDiffOn_matrix_det_general (I := I) fun k l ↦ ?_
    by_cases hkj : k = j
    · subst k; simp only [Matrix.updateRow_self]; exact contMDiffOn_const
    · simp only [Matrix.updateRow_apply, hkj, ite_false]
      exact contMDiffOn_localGram_entry (I := I) hm α k l
  refine (ContMDiffOn.mul (hdet.inv₀ fun x hx ↦ (localGram_det_pos (I := I) hm α hx).ne')
    hadj).congr fun x _ ↦ ?_
  dsimp only [localInvGram]; rw [Matrix.inv_def]
  simp only [Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv, Pi.mul_apply]

private lemma contDiffOn_localMetricOp {m : ℕ} (hm : Module.finrank ℝ E = m + 1) (α : M) :
    ContDiffOn ℝ ∞ (localMetricOp (I := I) hm α) ((coordEquiv hm) '' (extChartAt I α).target) := by
  have hmaps : MapsTo (coordEquiv hm).symm ((coordEquiv hm) '' (extChartAt I α).target)
      (extChartAt I α).target := by rintro _ ⟨z, hz, rfl⟩; simpa using hz
  refine ContDiffOn.sum fun i _ ↦ ContDiffOn.sum fun j _ ↦ ?_
  exact ((contMDiffOn_iff_contDiffOn.mp <|
    (contMDiffOn_localInvGram_entry (I := I) hm α i j).comp
      (contMDiffOn_extChartAt_symm (I := I) α) (extChartAt I α).mapsTo_symm).comp
    (coordEquiv hm).symm.contDiff.contDiffOn hmaps).smul contDiffOn_const

private lemma contDiffOn_chartVolumeDensity_coord {m : ℕ} (hm : Module.finrank ℝ E = m + 1)
    (α : M) :
    ContDiffOn ℝ ∞
      (fun y : EuclideanSpace ℝ (Fin (m + 1)) ↦
        TauCeti.chartVolumeDensity (I := I) α ((extChartAt I α).symm ((coordEquiv hm).symm y)))
      ((coordEquiv hm) '' (extChartAt I α).target) := by
  have hbase : (trivializationAt E (TangentSpace I) α).baseSet = (extChartAt I α).source := by
    rw [TangentBundle.trivializationAt_baseSet, extChartAt_source]
  have hmd := TauCeti.contMDiffOn_chartVolumeDensity (I := I) (n := (∞ : ℕ∞ω)) (M := M) α
  rw [hbase] at hmd
  exact (contMDiffOn_iff_contDiffOn.mp (hmd.comp (contMDiffOn_extChartAt_symm (I := I) α)
    (extChartAt I α).mapsTo_symm)).comp (coordEquiv hm).symm.contDiff.contDiffOn
    (by rintro _ ⟨z, hz, rfl⟩; simpa using hz)

private lemma exists_uniformBounds_localMetric {m : ℕ} (hm : Module.finrank ℝ E = m + 1) (α : M)
    {K : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hK : IsCompact K)
    (hKt : K ⊆ (coordEquiv hm) '' (extChartAt I α).target) :
    ∃ (m_ρ M_ρ m_G M_G : ℝ), 0 < m_ρ ∧ m_ρ ≤ M_ρ ∧ 0 < m_G ∧ m_G ≤ M_G ∧
      (∀ y ∈ K, m_ρ ≤ TauCeti.chartVolumeDensity (I := I) α
          ((extChartAt I α).symm ((coordEquiv hm).symm y)) ∧
        TauCeti.chartVolumeDensity (I := I) α
          ((extChartAt I α).symm ((coordEquiv hm).symm y)) ≤ M_ρ) ∧
      (∀ y ∈ K, ∀ ξ : EuclideanSpace ℝ (Fin (m + 1)),
        m_G * ‖ξ‖ ^ 2 ≤ ⟪localMetricOp (I := I) hm α y ξ, ξ⟫_ℝ ∧
        ⟪localMetricOp (I := I) hm α y ξ, ξ⟫_ℝ ≤ M_G * ‖ξ‖ ^ 2) := by
  let F := EuclideanSpace ℝ (Fin (m + 1))
  let ρ : F → ℝ := fun y ↦
    TauCeti.chartVolumeDensity (I := I) α ((extChartAt I α).symm ((coordEquiv hm).symm y))
  let G : F → (F →L[ℝ] F) := localMetricOp (I := I) hm α
  let q : F × F → ℝ := fun p ↦ ⟪G p.1 p.2, p.2⟫_ℝ
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · exact ⟨1, 1, 1, 1, one_pos, le_rfl, one_pos, le_rfl, fun _ h ↦ h.elim, fun _ h _ ↦ h.elim⟩
  have hρc : ContinuousOn ρ K :=
    (contDiffOn_chartVolumeDensity_coord (I := I) hm α).continuousOn.mono hKt
  obtain ⟨y_min, hy_min, hρ_min⟩ := hK.exists_isMinOn hKne hρc
  obtain ⟨y_max, hy_max, hρ_max⟩ := hK.exists_isMaxOn hKne hρc
  have hmem_t : ∀ {y : F}, y ∈ K → (coordEquiv hm).symm y ∈ (extChartAt I α).target := fun hy ↦ by
    obtain ⟨z, hz, rfl⟩ := hKt hy; simpa using hz
  have hmρ : 0 < ρ y_min := TauCeti.chartVolumeDensity_pos α <| by
    rw [TangentBundle.trivializationAt_baseSet, ← extChartAt_source (I := I)]
    exact (extChartAt I α).map_target (hmem_t hy_min)
  let S : Set F := sphere (0 : F) 1
  have hSne : S.Nonempty := ⟨stdVec 0, mem_sphere_zero_iff_norm.mpr <| by
    rw [show stdVec (m := m) 0 = PiLp.single 2 (0 : Fin (m + 1)) (1 : ℝ) from rfl, PiLp.norm_single]
    exact norm_one⟩
  have hGc : ContinuousOn (fun p : F × F ↦ G p.1) (K ×ˢ S) :=
    ((contDiffOn_localMetricOp (I := I) hm α).continuousOn.mono hKt).comp
      continuous_fst.continuousOn (fun _ hp ↦ hp.1)
  have hq_cont : ContinuousOn q (K ×ˢ S) :=
    (hGc.clm_apply continuous_snd.continuousOn).inner continuous_snd.continuousOn
  obtain ⟨⟨y₁, ξ₁⟩, ⟨hy₁, hξ₁⟩, hq_min⟩ :=
    (hK.prod (isCompact_sphere (0 : F) 1)).exists_isMinOn (hKne.prod hSne) hq_cont
  obtain ⟨⟨y₂, ξ₂⟩, ⟨hy₂, hξ₂⟩, hq_max⟩ :=
    (hK.prod (isCompact_sphere (0 : F) 1)).exists_isMaxOn (hKne.prod hSne) hq_cont
  have hmG : 0 < q (y₁, ξ₁) := by
    let φ := extChartAt I α
    let w : TangentSpace I (φ.symm ((coordEquiv hm).symm y₁)) :=
      (trivializationAt E (TangentSpace I) α).symmL ℝ (φ.symm ((coordEquiv hm).symm y₁))
        ((coordEquiv hm).symm (G y₁ ξ₁))
    have hcov_w : localCovec (I := I) hm α (φ.symm ((coordEquiv hm).symm y₁)) w = ξ₁ :=
      localCovec_symmL_localMetricOp (I := I) hm α (hmem_t hy₁) ξ₁
    have hw_ne : w ≠ 0 := fun hw0 ↦ by
      have h1 : ‖ξ₁‖ = 1 := mem_sphere_zero_iff_norm.mp hξ₁
      rw [← hcov_w, hw0, localCovec_zero, norm_zero] at h1; exact zero_ne_one h1
    have heq : q (y₁, ξ₁) = ‖w‖ ^ 2 := by
      dsimp only [q, G]
      rw [← real_inner_self_eq_norm_sq,
        inner_eq_localMetricOp (I := I) hm α (φ.map_target (hmem_t hy₁)) w w,
        φ.right_inv (hmem_t hy₁), (coordEquiv hm).apply_symm_apply, hcov_w]
    rw [heq]; exact sq_pos_of_pos (norm_pos_iff.mpr hw_ne)
  refine ⟨ρ y_min, ρ y_max, q (y₁, ξ₁), q (y₂, ξ₂), hmρ, hρ_min hy_max, hmG, hq_min ⟨hy₂, hξ₂⟩,
    fun y hy ↦ ⟨hρ_min hy, hρ_max hy⟩, fun y hy ξ ↦ ?_⟩
  change q (y₁, ξ₁) * ‖ξ‖ ^ 2 ≤ ⟪G y ξ, ξ⟫_ℝ ∧ ⟪G y ξ, ξ⟫_ℝ ≤ q (y₂, ξ₂) * ‖ξ‖ ^ 2
  rcases eq_or_ne ξ 0 with rfl | hξ
  · simp [map_zero]
  · have hpos : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
    have hunit : (‖ξ‖⁻¹ • ξ) ∈ S := mem_sphere_zero_iff_norm.mpr <| by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos), inv_mul_cancel₀ hpos.ne']
    have hscal : q (y, ‖ξ‖⁻¹ • ξ) * ‖ξ‖ ^ 2 = ⟪G y ξ, ξ⟫_ℝ := by
      dsimp only [q]; rw [map_smul, real_inner_smul_left, real_inner_smul_right]
      have hmul : ∀ a b : ℝ, a ≠ 0 → a⁻¹ * (a⁻¹ * b) * a ^ 2 = b := fun a b ha ↦ by field_simp [ha]
      exact hmul ‖ξ‖ ⟪G y ξ, ξ⟫_ℝ hpos.ne'
    have hlo : q (y₁, ξ₁) ≤ q (y, ‖ξ‖⁻¹ • ξ) := hq_min ⟨hy, hunit⟩
    have hhi : q (y, ‖ξ‖⁻¹ • ξ) ≤ q (y₂, ξ₂) := hq_max ⟨hy, hunit⟩
    exact ⟨(mul_le_mul_of_nonneg_right hlo (sq_nonneg ‖ξ‖)).trans_eq hscal,
      hscal.symm.trans_le (mul_le_mul_of_nonneg_right hhi (sq_nonneg ‖ξ‖))⟩

private lemma divergence_pLaplaceVec_mgradient_eq_pLaplaceBeltrami_general
    {p : ℝ} {v : M → ℝ} {x : M}
    (hv : ContMDiffAt I 𝓘(ℝ) 2 v x) (hg : mgradient I v x ≠ 0) :
    divergence I (fun z ↦ TauCeti.PDE.pLaplaceVec p (mgradient I v z)) x =
      pLaplaceBeltrami I p v x := by
  let g : (z : M) → TangentSpace I z := mgradient I v
  let s : M → ℝ := fun z ↦ inner ℝ (g z) (g z)
  let h : M → ℝ := fun z ↦ s z ^ ((p - 2) / 2)
  have hg_cd : ContMDiffAt I I.tangent 1 (fun z ↦ (⟨z, g z⟩ : TangentBundle I M)) x :=
    contMDiffAt_mgradient (I := I) (n := 1) (by simpa only [one_add_one_eq_two] using hv)
  have hg_md := hg_cd.mdifferentiableAt one_ne_zero
  have hs_pos : 0 < s x := by
    change 0 < inner ℝ (g x) (g x); rw [real_inner_self_eq_norm_sq]
    exact sq_pos_of_pos (norm_pos_iff.mpr hg)
  have hs_cd : ContMDiffAt I 𝓘(ℝ) 1 s x :=
    ContMDiffAt.inner_bundle (IB := I) (F := E) (E := fun z : M ↦ TangentSpace I z) (b := id)
      hg_cd hg_cd
  have hs_md := hs_cd.mdifferentiableAt one_ne_zero
  have hpow_d : HasDerivAt (fun t : ℝ ↦ t ^ ((p - 2) / 2))
      (((p - 2) / 2) * s x ^ ((p - 2) / 2 - 1)) (s x) := by
    simpa [mul_comm] using Real.hasDerivAt_rpow_const (x := s x) (p := (p - 2) / 2)
      (Or.inl hs_pos.ne')
  have h_eq : (fun z ↦ TauCeti.PDE.pLaplaceVec p (g z)) = (h • g) := by
    funext z; change TauCeti.PDE.pLaplaceVec p (g z) = h z • g z; dsimp only [h, s]
    rw [TauCeti.PDE.pLaplaceVec_def, real_inner_self_eq_norm_sq, ← Real.rpow_natCast ‖g z‖ 2,
      ← Real.rpow_mul (norm_nonneg (g z))]
    congr 1; congr 1; ring
  rw [h_eq, divergence_smul_function I h g x
    (hpow_d.differentiableAt.mdifferentiableAt.comp x hs_md) hg_md]
  have hds : mvfderiv I s x (g x) = 2 * hessian I v x (g x) (g x) := by
    have hmc := (CovariantDerivative.isLeviCivitaConnection_leviCivitaConnection
      I (M := M)).isMetricCompatible.mvfderiv_inner_eq (extend E (g x)) hg_md hg_md
    simp only [extend_apply_self] at hmc
    change mvfderiv I (fun z ↦ inner ℝ (g z) (g z)) x (g x) = _
    rw [hmc, real_inner_comm _ (g x), ← two_mul,
      I.hessian_eq_inner_leviCivitaConnection_mgradient]
  have hdh : mvfderiv I h x (g x) =
      ((p - 2) / 2) * s x ^ ((p - 2) / 2 - 1) * mvfderiv I s x (g x) := by
    have hcomp := mvfderiv_comp_apply_of_differentiableAt hpow_d.differentiableAt hs_md (g x)
    rwa [hpow_d.hasFDerivAt.fderiv, ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul,
      mul_comm] at hcomp
  rw [hdh, hds, ← laplaceBeltrami_def, pLaplaceBeltrami_def]
  have hnorm_pos : 0 < ‖g x‖ := norm_pos_iff.mpr hg
  have hsx : s x = ‖g x‖ ^ (2 : ℝ) := by
    change inner ℝ (g x) (g x) = _; rw [real_inner_self_eq_norm_sq, Real.rpow_two]
  have hpow1 : h x = ‖g x‖ ^ (p - 2) := by
    dsimp only [h]; rw [hsx, ← Real.rpow_mul hnorm_pos.le]; congr 1; ring
  have hpow2 : s x ^ ((p - 2) / 2 - 1) = ‖g x‖ ^ (p - 2) / ‖g x‖ ^ 2 := by
    rw [hsx, ← Real.rpow_mul hnorm_pos.le, ← Real.rpow_natCast ‖g x‖ 2, ← Real.rpow_sub hnorm_pos]
    congr 1; ring
  rw [hpow1, hpow2]
  change ‖g x‖ ^ (p - 2) * laplaceBeltrami I v x +
      (p - 2) / 2 * (‖g x‖ ^ (p - 2) / ‖g x‖ ^ 2) * (2 * hessian I v x (g x) (g x)) =
    ‖g x‖ ^ (p - 2) * (laplaceBeltrami I v x +
      (p - 2) * (hessian I v x (g x) (g x) / ‖g x‖ ^ 2))
  ring

private lemma pLaplaceBeltrami_eq_of_coord_div_eq [I.Boundaryless]
    {m : ℕ} (hm : Module.finrank ℝ E = m + 1) {p val : ℝ} (α : M) {x : M}
    (hx : x ∈ (extChartAt I α).source)
    {v : M → ℝ} {vE : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    (hv : ContMDiffAt I 𝓘(ℝ) 2 v x) (hg : mgradient I v x ≠ 0)
    (hv_eq : v =ᶠ[𝓝 x] (vE ∘ coordEquiv hm) ∘ extChartAt I α)
    (hvE_cd : ContDiffAt ℝ 2 vE (coordEquiv hm (extChartAt I α x)))
    (hdiv : ∑ i : Fin (m + 1),
        fderiv ℝ (fun y ↦
          ⟪TauCeti.chartVolumeDensity (I := I) α ((extChartAt I α).symm ((coordEquiv hm).symm y)) •
            TauCeti.PDE.metricPLaplaceVec p (localMetricOp (I := I) hm α y) (∇ vE y),
            stdVec i⟫_ℝ)
          (coordEquiv hm (extChartAt I α x)) (stdVec i) =
        TauCeti.chartVolumeDensity (I := I) α x * val) :
    pLaplaceBeltrami I p v x = val := by
  let φ := extChartAt I α
  let e := coordEquiv hm
  let T := trivializationAt E (TangentSpace I) α
  let F_sp := EuclideanSpace ℝ (Fin (m + 1))
  let b := Module.finBasis ℝ E
  have hxs : x ∈ (chartAt H α).source := by rwa [← extChartAt_source (I := I)]
  have hxb : x ∈ T.baseSet := by simpa only [T, TangentBundle.trivializationAt_baseSet] using hxs
  have hρ_pos : 0 < TauCeti.chartVolumeDensity (I := I) α x := TauCeti.chartVolumeDensity_pos α hxb
  let X : (z : M) → TangentSpace I z := fun z ↦ TauCeti.PDE.pLaplaceVec p (mgradient I v z)
  have hg_cd : ContMDiffAt I I.tangent 1 (fun z ↦ (⟨z, mgradient I v z⟩ : TangentBundle I M)) x :=
    contMDiffAt_mgradient (I := I) (n := 1) (by simpa only [one_add_one_eq_two] using hv)
  have hX_md : MDifferentiableAt I I.tangent (fun z ↦ (⟨z, X z⟩ : TangentBundle I M)) x := by
    have hs_pos : 0 < inner ℝ (mgradient I v x) (mgradient I v x) := by
      rw [real_inner_self_eq_norm_sq]; exact sq_pos_of_pos (norm_pos_iff.mpr hg)
    have hs_cd : ContMDiffAt I 𝓘(ℝ) 1
        (fun z ↦ inner ℝ (mgradient I v z) (mgradient I v z)) x :=
      ContMDiffAt.inner_bundle (IB := I) (F := E) (E := fun z : M ↦ TangentSpace I z) (b := id)
        hg_cd hg_cd
    have hh_cd : ContMDiffAt I 𝓘(ℝ) 1
        (fun z ↦ (inner ℝ (mgradient I v z) (mgradient I v z)) ^ ((p - 2) / 2)) x :=
      (Real.contDiffAt_rpow_const (n := 1) (p := (p - 2) / 2) (Or.inl hs_pos.ne')).contMDiffAt.comp
        x hs_cd
    have hX_eq : (fun z ↦ (⟨z, X z⟩ : TangentBundle I M)) =
        fun z ↦ TotalSpace.mk' E z
          ((inner ℝ (mgradient I v z) (mgradient I v z)) ^ ((p - 2) / 2) • mgradient I v z) := by
      funext z; refine congrArg (TotalSpace.mk' E z) ?_
      dsimp only [X]
      rw [TauCeti.PDE.pLaplaceVec_def, real_inner_self_eq_norm_sq,
        ← Real.rpow_natCast ‖mgradient I v z‖ 2, ← Real.rpow_mul (norm_nonneg _)]
      congr 1; congr 1; ring
    rw [hX_eq]; exact (hh_cd.smul_section hg_cd).mdifferentiableAt one_ne_zero
  let F : F_sp → F_sp := fun y ↦
    TauCeti.chartVolumeDensity (I := I) α (φ.symm (e.symm y)) •
      TauCeti.PDE.metricPLaplaceVec p (localMetricOp (I := I) hm α y) (∇ vE y)
  have ht_nhds : e '' φ.target ∈ 𝓝 (e (φ x)) :=
    (e.toHomeomorph.isOpenMap _ (isOpen_extChartAt_target α)).mem_nhds
      ⟨φ x, φ.map_source hx, rfl⟩
  have hF_diff : DifferentiableAt ℝ F (e (φ x)) := by
    have hρd := ((contDiffOn_chartVolumeDensity_coord (I := I) hm α).of_le
      (by simp : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω))).contDiffAt ht_nhds
    have hGd := ((contDiffOn_localMetricOp (I := I) hm α).of_le
      (by simp : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω))).contDiffAt ht_nhds
    have hgd : ContDiffAt ℝ 1 (∇ vE) (e (φ x)) :=
      ((InnerProductSpace.toDual ℝ F_sp).symm.contDiff.contDiffAt.comp (e (φ x))
        (hvE_cd.fderiv_right (m := 1) (by norm_num))).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl)
    have hq_pos : 0 < ⟪localMetricOp (I := I) hm α (e (φ x)) (∇ vE (e (φ x))),
        ∇ vE (e (φ x))⟫_ℝ := by
      rw [← localCovec_mgradient_eq_gradient (I := I) hm α hx
          (hvE_cd.differentiableAt (by norm_num)) hv_eq,
        ← inner_eq_localMetricOp (I := I) hm α hx, real_inner_self_eq_norm_sq]
      exact sq_pos_of_pos (norm_pos_iff.mpr hg)
    have hpowd := ContDiffAt.comp (e (φ x))
      (Real.contDiffAt_rpow_const (n := 1) (p := (p - 2) / 2) (Or.inl hq_pos.ne'))
      ((hGd.clm_apply hgd).inner ℝ hgd)
    exact (hρd.smul ((hpowd.smul (hGd.clm_apply hgd)).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ TauCeti.PDE.metricPLaplaceVec_def p _ _))).differentiableAt
      one_ne_zero
  have hev_F : ∀ᶠ z in 𝓝 x, ∀ k : Fin (Module.finrank ℝ E),
      TauCeti.chartVolumeDensity (I := I) α z * T.localFrameCoeff I b k z (X z) =
        ⟪F (e (φ z)), stdVec (finCongr hm k)⟫_ℝ := by
    have hvE_diff_ev : ∀ᶠ y in 𝓝 (e (φ x)), DifferentiableAt ℝ vE y :=
      (hvE_cd.eventually (by simp)).mono fun y hy ↦ hy.differentiableAt (by norm_num)
    have heφ_cont : ContinuousAt (fun z ↦ e (φ z)) x :=
      e.continuous.continuousAt.comp
        ((continuousOn_extChartAt α).continuousAt ((isOpen_extChartAt_source α).mem_nhds hx))
    filter_upwards [(isOpen_extChartAt_source α).mem_nhds hx,
      heφ_cont.eventually hvE_diff_ev, hv_eq.eventually_nhds] with z hzs hzd hzeq k
    have hzb : z ∈ T.baseSet := by
      simpa only [T, TangentBundle.trivializationAt_baseSet, ← extChartAt_source (I := I)] using hzs
    have hcov := localCovec_mgradient_eq_gradient (I := I) hm α hzs hzd hzeq
    have hX_coord : e (T.continuousLinearMapAt ℝ z (X z)) =
        TauCeti.PDE.metricPLaplaceVec p (localMetricOp (I := I) hm α (e (φ z)))
          (∇ vE (e (φ z))) := by
      have hmg : mgradient I v z =
          T.symmL ℝ z (e.symm (localMetricOp (I := I) hm α (e (φ z)) (∇ vE (e (φ z))))) := by
        rw [← hcov]; exact (symmL_localMetricOp_localCovec (I := I) hm α hzs _).symm
      have hnorm : ‖mgradient I v z‖ ^ (p - 2) =
          ⟪localMetricOp (I := I) hm α (e (φ z)) (∇ vE (e (φ z))),
            ∇ vE (e (φ z))⟫_ℝ ^ ((p - 2) / 2) := by
        rw [← hcov, ← inner_eq_localMetricOp (I := I) hm α hzs, real_inner_self_eq_norm_sq,
          ← Real.rpow_natCast ‖mgradient I v z‖ 2, ← Real.rpow_mul (norm_nonneg _)]
        congr 1; ring
      dsimp only [X]
      rw [TauCeti.PDE.pLaplaceVec_def, TauCeti.PDE.metricPLaplaceVec_def, hnorm, map_smul,
        map_smul, hmg, T.continuousLinearMapAt_symmL hzb, e.apply_symm_apply]
    have hrepr_eq : (T.basisAt b hzb).repr (X z) k =
        b.repr (T.continuousLinearMapAt ℝ z (X z)) k := by
      let v0 := T.continuousLinearMapAt ℝ z (X z)
      have hsum : X z = ∑ j, b.repr v0 j • T.basisAt b hzb j := by
        calc X z = T.symmL ℝ z v0 := (T.symmL_continuousLinearMapAt (R := ℝ) hzb (X z)).symm
          _ = T.symmL ℝ z (∑ j, b.repr v0 j • b j) := by rw [b.sum_repr v0]
          _ = ∑ j, b.repr v0 j • T.basisAt b hzb j := by
              rw [map_sum]; exact Finset.sum_congr rfl fun j _ ↦ by
                rw [map_smul, TauCeti.Manifold.basisAt_apply]
      conv_lhs => rw [hsum]
      simp [map_sum, map_smul, Module.Basis.repr_self, v0]
    rw [Trivialization.localFrameCoeff_apply_of_mem_baseSet T b hzb, hrepr_eq,
      ← coordEquiv_apply_eq_repr hm _ k, hX_coord]
    dsimp only [F, stdVec]
    rw [e.symm_apply_apply, φ.left_inv hzs, real_inner_smul_left,
      EuclideanSpace.inner_single_right, one_mul, starRingEnd_apply, star_trivial]
  have hφd : MDifferentiableAt I 𝓘(ℝ, E) φ x :=
    (contMDiffAt_extChartAt' (I := I) (n := 1) hxs).mdifferentiableAt one_ne_zero
  have hsum_eq : ∑ k : Fin (Module.finrank ℝ E),
      mvfderiv I (fun z ↦ TauCeti.chartVolumeDensity (I := I) α z *
        T.localFrameCoeff I b k z (X z)) x (chartLocalFrame (I := I) α k x) =
      ∑ i : Fin (m + 1), fderiv ℝ (fun y ↦ ⟪F y, stdVec i⟫_ℝ) (e (φ x)) (stdVec i) := by
    rw [← Equiv.sum_comp (finCongr hm)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    let g_k : F_sp → ℝ := fun y ↦ ⟪F y, stdVec (finCongr hm k)⟫_ℝ
    have hk_ev : (fun z ↦ TauCeti.chartVolumeDensity (I := I) α z *
        T.localFrameCoeff I b k z (X z)) =ᶠ[𝓝 x] (g_k ∘ e) ∘ φ :=
      hev_F.mono fun z hz ↦ hz k
    have hgk_d : DifferentiableAt ℝ g_k (e (φ x)) :=
      ((innerSL ℝ (stdVec (finCongr hm k))).differentiableAt.comp (e (φ x))
        hF_diff).congr_of_eventuallyEq (Eventually.of_forall fun y ↦ (real_inner_comm (F y) _).symm)
    rw [hk_ev.mvfderiv_eq, chartLocalFrame_eq_symmL,
      mvfderiv_comp_apply_of_differentiableAt (hgk_d.comp (φ x) e.differentiableAt) hφd,
      mvfderiv_extChartAt_symmL_general α hx,
      (hgk_d.hasFDerivAt.comp (φ x) e.hasFDerivAt).fderiv,
      ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, coordEquiv_finBasis]
  refine mul_left_cancel₀ hρ_pos.ne' ?_
  rw [← divergence_pLaplaceVec_mgradient_eq_pLaplaceBeltrami_general hv hg,
    TauCeti.chartVolumeDensity_mul_divergence (I := I) α hxb hX_md, hsum_eq]
  exact hdiv

end SmoothLocalMetric

end CoordMetric

/-! ### 3. Chart Pullback and Local `C^{1,α}`, `C^2`, and `C^3` Interior Regularity -/

section Regularity

private lemma exists_lip_of_c1_ball {m : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {x₀ : EuclideanSpace ℝ (Fin (m + 1))} {r R : ℝ} (hrR : r < R)
    {f : EuclideanSpace ℝ (Fin (m + 1)) → F} (hf : ContDiffOn ℝ 1 f (ball x₀ R)) :
    ∃ L : ℝ, 0 ≤ L ∧ (∀ x ∈ ball x₀ r, ‖fderiv ℝ f x‖ ≤ L) ∧
      (∀ x ∈ ball x₀ r, ∀ y ∈ ball x₀ r, ‖f x - f y‖ ≤ L * ‖x - y‖) := by
  obtain ⟨L₀, hL₀⟩ := (isCompact_closedBall x₀ r).exists_bound_of_continuousOn
    ((hf.continuousOn_fderiv_of_isOpen isOpen_ball le_rfl).mono (closedBall_subset_ball hrR))
  have hdb : ∀ x ∈ ball x₀ r, ‖fderiv ℝ f x‖ ≤ max L₀ 0 := fun x hx ↦
    (hL₀ x (ball_subset_closedBall hx)).trans (le_max_left _ _)
  refine ⟨max L₀ 0, le_max_right _ _, hdb, fun x hx y hy ↦
    (convex_ball x₀ r).norm_image_sub_le_of_norm_fderiv_le
      (fun z hz ↦ (hf.differentiableOn one_ne_zero z (ball_subset_ball hrR.le hz)).differentiableAt
        (isOpen_ball.mem_nhds (ball_subset_ball hrR.le hz))) hdb hy hx⟩

private lemma exists_holder_of_lip_ball {m : ℕ} {F : Type*} [NormedAddCommGroup F]
    {x₀ : EuclideanSpace ℝ (Fin (m + 1))} {R : ℝ} (hR : 0 < R) {L : ℝ} (hL : 0 ≤ L)
    {f : EuclideanSpace ℝ (Fin (m + 1)) → F}
    (hLip : ∀ x ∈ ball x₀ R, ∀ y ∈ ball x₀ R, ‖f x - f y‖ ≤ L * ‖x - y‖)
    {β : ℝ≥0} (hβ : β ≤ 1) :
    ∃ K : ℝ≥0, HolderOnWith K β f (ball x₀ R) := by
  have hM : 0 ≤ L * (2 * R) ^ (1 - (β : ℝ)) := mul_nonneg hL (Real.rpow_nonneg (by linarith) _)
  refine ⟨Real.toNNReal (L * (2 * R) ^ (1 - (β : ℝ))), fun x hx y hy ↦ ?_⟩
  by_cases hxy : x = y
  · subst hxy; simp
  have hpos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
  have hd : ‖x - y‖ ≤ 2 * R := by
    have hx1 := mem_ball.mp hx; have hy1 := mem_ball.mp hy; rw [dist_eq_norm] at hx1 hy1
    have htr := norm_sub_le (x - x₀) (y - x₀)
    rw [show (x - x₀) - (y - x₀) = x - y by abel] at htr; linarith
  have hpow : ‖x - y‖ ≤ (2 * R) ^ (1 - (β : ℝ)) * ‖x - y‖ ^ (β : ℝ) := by
    conv_lhs => rw [← Real.rpow_one ‖x - y‖, ← sub_add_cancel (1 : ℝ) β, Real.rpow_add hpos]
    exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow hpos.le hd (sub_nonneg.mpr (by exact_mod_cast hβ))) (by positivity)
  rw [edist_dist, edist_dist, dist_eq_norm, dist_eq_norm, ← ENNReal.ofReal_coe_nnreal,
    Real.coe_toNNReal _ hM, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) β.coe_nonneg,
    ← ENNReal.ofReal_mul hM]
  exact ENNReal.ofReal_le_ofReal
    ((hLip x hx y hy).trans ((mul_le_mul_of_nonneg_left hpow hL).trans_eq (by ring)))

private lemma finrank_pos_of_tangent_ne_zero
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    {x₀ : M} {w : TangentSpace I x₀} (hw : w ≠ 0) :
    ∃ m : ℕ, Module.finrank ℝ E = m + 1 :=
  Nat.exists_eq_succ_of_ne_zero fun h0 ↦
    hw (@Subsingleton.elim _ (Module.finrank_zero_iff.mp h0) _ _)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

local instance instManifoldOne_Reg : IsManifold I 1 M := IsManifold.of_le (n := (∞ : ℕ∞ω)) (by simp)

local instance instManifoldTwo_Reg : IsManifold I 2 M := IsManifold.of_le (n := (∞ : ℕ∞ω)) (by simp)

local instance instContRiem_Reg : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
    (F := E) (V := fun x : M ↦ TangentSpace I x)

local instance instContMDiffRiemOne_Reg :
    IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
  IsContMDiffRiemannianBundle.of_le (n := (∞ : ℕ∞ω)) (by simp)

private abbrev localPt {m : ℕ} (hm : Module.finrank ℝ E = m + 1) (α : M)
    (y : EuclideanSpace ℝ (Fin (m + 1))) : M :=
  (extChartAt I α).symm ((coordEquiv hm).symm y)

private abbrev localDensity {m : ℕ} (hm : Module.finrank ℝ E = m + 1) (α : M)
    (y : EuclideanSpace ℝ (Fin (m + 1))) : ℝ :=
  TauCeti.chartVolumeDensity (I := I) α (localPt I hm α y)

private abbrev localOrigin {m : ℕ} (hm : Module.finrank ℝ E = m + 1) (α : M) :
    EuclideanSpace ℝ (Fin (m + 1)) :=
  coordEquiv hm (extChartAt I α α)

private lemma exists_coord_weakMetricPLaplace
    {m : ℕ} (hm : Module.finrank ℝ E = m + 1)
    {p : ℝ} {h : ℝ → ℝ} {Ω : Set M} (hΩ : IsOpen Ω)
    {v : M → ℝ} (hv : IsWeakPLaplaceSolOn I p h Ω v) {x₀ : M} (hx₀ : x₀ ∈ Ω) :
    ∃ R₀ > 0,
      closedBall (localOrigin I hm x₀) R₀ ⊆ (coordEquiv hm) '' (extChartAt I x₀).target ∧
      (∀ y ∈ closedBall (localOrigin I hm x₀) R₀, localPt I hm x₀ y ∈ Ω) ∧
      ContDiffOn ℝ 1 (fun y ↦ v (localPt I hm x₀ y)) (ball (localOrigin I hm x₀) R₀) ∧
      ∀ {r : ℝ}, r ≤ R₀ →
        ∀ ψ : 𝓓(⟨ball (localOrigin I hm x₀) r, isOpen_ball⟩, ℝ),
          ∫ y in ball (localOrigin I hm x₀) r,
              ⟪localDensity I hm x₀ y •
                  TauCeti.PDE.metricPLaplaceVec p (localMetricOp (I := I) hm x₀ y)
                    (∇ (fun y ↦ v (localPt I hm x₀ y)) y),
                ∇ (ψ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) y⟫_ℝ =
          ∫ y in ball (localOrigin I hm x₀) r,
            (localDensity I hm x₀ y * h (v (localPt I hm x₀ y))) * ψ y := by
  let e := coordEquiv hm; let φ := extChartAt I x₀
  let y₀ := localOrigin I hm x₀; let vE := fun y ↦ v (localPt I hm x₀ y)
  have hU_open : IsOpen (e '' (φ.target ∩ φ.symm ⁻¹' Ω)) :=
    e.toHomeomorph.isOpenMap _
      ((continuousOn_extChartAt_symm x₀).isOpen_inter_preimage (isOpen_extChartAt_target x₀) hΩ)
  have hy₀_mem : y₀ ∈ e '' (φ.target ∩ φ.symm ⁻¹' Ω) :=
    ⟨φ x₀, ⟨mem_extChartAt_target x₀, by
      change φ.symm (φ x₀) ∈ Ω; rwa [φ.left_inv (mem_extChartAt_source x₀)]⟩, rfl⟩
  obtain ⟨r₁, hr₁, hball_sub⟩ := Metric.isOpen_iff.mp hU_open y₀ hy₀_mem
  let R₀ : ℝ := r₁ / 2
  have hcb_sub : closedBall y₀ R₀ ⊆ e '' (φ.target ∩ φ.symm ⁻¹' Ω) :=
    (closedBall_subset_ball (half_lt_self hr₁)).trans hball_sub
  have hcb_tgt : closedBall y₀ R₀ ⊆ e '' φ.target := hcb_sub.trans (image_mono inter_subset_left)
  have hcb_Ω : ∀ y ∈ closedBall y₀ R₀, φ.symm (e.symm y) ∈ Ω := fun y hy ↦ by
    obtain ⟨z, ⟨_, hzΩ⟩, hzy⟩ := hcb_sub hy
    rwa [show e.symm y = z by rw [← hzy, e.symm_apply_apply]]
  have hball_t : ∀ {y}, y ∈ closedBall y₀ R₀ → e.symm y ∈ φ.target := fun hy ↦ by
    obtain ⟨z, hz, hzy⟩ := hcb_tgt hy; rwa [← hzy, e.symm_apply_apply]
  have hvE_cd : ContDiffOn ℝ 1 vE (ball y₀ R₀) :=
    contMDiffOn_iff_contDiffOn.mp <| hv.1.comp
      ((contMDiffOn_extChartAt_symm (I := I) (n := 1) x₀).comp
        ((e.symm.contDiff (n := 1)).contMDiff.contMDiffOn)
        fun y hy ↦ hball_t (ball_subset_closedBall hy))
      fun y hy ↦ hcb_Ω y (ball_subset_closedBall hy)
  refine ⟨R₀, half_pos hr₁, hcb_tgt, hcb_Ω, hvE_cd, fun {r} hrR₀ ψ ↦ ?_⟩
  let w : E → ℝ := (ψ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) ∘ e
  have hw_tsupp : tsupport w = e.symm '' tsupport (ψ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) := by
    rw [show w = (ψ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) ∘ e.toHomeomorph from rfl,
      tsupport_comp_eq_preimage _ e.toHomeomorph]
    ext z; exact ⟨fun hz ↦ ⟨e z, hz, e.symm_apply_apply z⟩, fun ⟨y, hy, hyz⟩ ↦ by simpa [← hyz]⟩
  have hw_tgt : tsupport w ⊆ φ.target := by
    rw [hw_tsupp]; rintro _ ⟨y, hy, rfl⟩
    exact hball_t (ball_subset_closedBall (ball_subset_ball hrR₀ (ψ.tsupport_subset hy)))
  obtain ⟨ψM, hψM_cd, hψM_comp, hψM_tsupp, hψM_eq⟩ :=
    TauCeti.Manifold.exists_contMDiff_comp_extChartAt_symm_eq (I := I) (n := 1) (c := x₀)
      (w := w) ((ψ.contDiff.of_le (by simp)).comp e.contDiff)
      (ψ.hasCompactSupport.comp_homeomorph e.toHomeomorph) hw_tgt
  have hψM_sub_Ω : tsupport ψM ⊆ Ω := fun x hx ↦ by
    obtain ⟨z, hz, rfl⟩ := hψM_tsupp hx; rw [hw_tsupp] at hz; obtain ⟨y, hy, rfl⟩ := hz
    exact hcb_Ω y (ball_subset_closedBall (ball_subset_ball hrR₀ (ψ.tsupport_subset hy)))
  let U : Set M := φ.source ∩ φ ⁻¹' (e.symm '' ball y₀ r)
  have hU_sub : U ⊆ (chartAt H x₀).source := by
    rw [← extChartAt_source (I := I)]; exact inter_subset_left
  have hU_open' : IsOpen U :=
    isOpen_extChartAt_preimage' x₀ (e.symm.toHomeomorph.isOpenMap _ isOpen_ball)
  have hU_img : e '' (φ '' U) = ball y₀ r := by
    have hsub_t : e.symm '' ball y₀ r ⊆ φ.target := by
      rintro _ ⟨y, hy, rfl⟩; exact hball_t (ball_subset_closedBall (ball_subset_ball hrR₀ hy))
    rw [PartialEquiv.image_source_inter_eq', PartialEquiv.target_inter_inv_preimage_preimage,
      inter_eq_right.mpr hsub_t]
    ext y; simp
  have hsub_UΩ : U ⊆ Ω := fun x ⟨hxs, y, hy, hye⟩ ↦ by
    rw [show x = φ.symm (e.symm y) by rw [hye, φ.left_inv hxs]]
    exact hcb_Ω y (ball_subset_closedBall (ball_subset_ball hrR₀ hy))
  have hψM_zero_off : ∀ x, x ∉ U → ψM x = 0 ∧ mgradient I ψM x = 0 := fun x hxU ↦ by
    have hnot : x ∉ tsupport ψM := fun hx ↦ hxU <| by
      obtain ⟨z, hz, rfl⟩ := hψM_tsupp hx; rw [hw_tsupp] at hz; obtain ⟨y, hy, rfl⟩ := hz
      have hyr := ψ.tsupport_subset hy
      have hyt := hball_t (ball_subset_closedBall (ball_subset_ball hrR₀ hyr))
      exact ⟨φ.map_target hyt, by
        change φ (φ.symm (e.symm y)) ∈ e.symm '' ball y₀ r
        rw [φ.right_inv hyt]; exact ⟨y, hyr, rfl⟩⟩
    exact ⟨image_eq_zero_of_notMem_tsupport hnot,
      mgradient_eq_zero_iff.mpr ((notMem_tsupport_iff_eventuallyEq.mp hnot).mvfderiv_eq.trans
        mvfderiv_zero)⟩
  have hweak_U :
      ∫ x in U, inner ℝ (TauCeti.PDE.pLaplaceVec p (mgradient I v x)) (mgradient I ψM x)
          ∂TauCeti.riemannianVolume I M =
        ∫ x in U, h (v x) * ψM x ∂TauCeti.riemannianVolume I M := by
    let F_L : M → ℝ := fun x ↦
      inner ℝ (TauCeti.PDE.pLaplaceVec p (mgradient I v x)) (mgradient I ψM x)
    let F_R : M → ℝ := fun x ↦ h (v x) * ψM x
    have hL1 := setIntegral_eq_integral_of_forall_compl_eq_zero (μ := TauCeti.riemannianVolume I M)
      (s := U) (f := F_L) fun x hx ↦ by
        dsimp only [F_L]; rw [(hψM_zero_off x hx).2, inner_zero_right]
    have hL2 := setIntegral_eq_integral_of_forall_compl_eq_zero (μ := TauCeti.riemannianVolume I M)
      (s := Ω) (f := F_L) fun x hx ↦ by
        dsimp only [F_L]; rw [(hψM_zero_off x fun h' ↦ hx (hsub_UΩ h')).2, inner_zero_right]
    have hR1 := setIntegral_eq_integral_of_forall_compl_eq_zero (μ := TauCeti.riemannianVolume I M)
      (s := Ω) (f := F_R) fun x hx ↦ by
        dsimp only [F_R]; rw [(hψM_zero_off x fun h' ↦ hx (hsub_UΩ h')).1, mul_zero]
    have hR2 := setIntegral_eq_integral_of_forall_compl_eq_zero (μ := TauCeti.riemannianVolume I M)
      (s := U) (f := F_R) fun x hx ↦ by dsimp only [F_R]; rw [(hψM_zero_off x hx).1, mul_zero]
    exact hL1.trans (hL2.symm.trans ((hv.2 ψM hψM_cd hψM_comp hψM_sub_Ω).trans
      (hR1.trans hR2.symm)))
  rw [setIntegral_riemannianVolume_eq_volume_coord (I := I) hm hU_sub hU_open'.measurableSet,
      setIntegral_riemannianVolume_eq_volume_coord (I := I) hm hU_sub hU_open'.measurableSet,
      hU_img] at hweak_U
  have hgrad_vE : ∀ y ∈ ball y₀ r,
      localCovec (I := I) hm x₀ (localPt I hm x₀ y) (mgradient I v (localPt I hm x₀ y)) =
        ∇ vE y := fun y hy ↦ by
    have hyt := hball_t (ball_subset_closedBall (ball_subset_ball hrR₀ hy))
    have hxs := φ.map_target hyt
    have hright : e (φ (φ.symm (e.symm y))) = y := by rw [φ.right_inv hyt, e.apply_symm_apply]
    have hdiff : DifferentiableAt ℝ vE (e (φ (φ.symm (e.symm y)))) := by
      rw [hright]
      exact (hvE_cd.differentiableOn one_ne_zero y (ball_subset_ball hrR₀ hy)).differentiableAt
        (isOpen_ball.mem_nhds (ball_subset_ball hrR₀ hy))
    have hcg := localCovec_mgradient_eq_gradient (I := I) hm x₀ (f := v) hxs hdiff <| by
      filter_upwards [(isOpen_extChartAt_source x₀).mem_nhds hxs] with z hz
      change v z = v (φ.symm (e.symm (e (φ z)))); rw [e.symm_apply_apply, φ.left_inv hz]
    rwa [hright] at hcg
  have hgrad_ψM : ∀ y ∈ ball y₀ r,
      localCovec (I := I) hm x₀ (localPt I hm x₀ y) (mgradient I ψM (localPt I hm x₀ y)) =
        ∇ (ψ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) y := fun y hy ↦ by
    have hyt := hball_t (ball_subset_closedBall (ball_subset_ball hrR₀ hy))
    have hxs := φ.map_target hyt
    have hright : e (φ (φ.symm (e.symm y))) = y := by rw [φ.right_inv hyt, e.apply_symm_apply]
    have hcg := localCovec_mgradient_eq_gradient (I := I) hm x₀ (f := ψM) hxs
      ((ψ.contDiff.differentiable (by simp)).differentiableAt) <| by
        filter_upwards [(isOpen_extChartAt_source x₀).mem_nhds hxs] with z hz
        have h1 := hψM_eq (φ z) (φ.map_source hz)
        change ψM (φ.symm (φ z)) = ψ (e (φ z)) at h1; rwa [φ.left_inv hz] at h1
    rwa [hright] at hcg
  refine (setIntegral_congr_fun measurableSet_ball fun y hy ↦ ?_).trans
    (hweak_U.trans (setIntegral_congr_fun measurableSet_ball fun y hy ↦ ?_))
  · have hyt := hball_t (ball_subset_closedBall (ball_subset_ball hrR₀ hy))
    have h2 := inner_pLaplaceVec_eq_localMetricOp (I := I) hm x₀ (φ.map_target hyt) p
      (mgradient I v (localPt I hm x₀ y)) (mgradient I ψM (localPt I hm x₀ y))
    change inner ℝ _ _ = ⟪TauCeti.PDE.metricPLaplaceVec p
      (localMetricOp (I := I) hm x₀ (e (φ (φ.symm (e.symm y))))) _, _⟫_ℝ at h2
    rw [φ.right_inv hyt, e.apply_symm_apply, hgrad_vE y hy, hgrad_ψM y hy] at h2
    rw [real_inner_smul_left, smul_eq_mul, h2]
  · have h1 := hψM_eq (e.symm y) (hball_t (ball_subset_closedBall (ball_subset_ball hrR₀ hy)))
    change ψM (φ.symm (e.symm y)) = ψ (e (e.symm y)) at h1
    rw [e.apply_symm_apply] at h1
    rw [smul_eq_mul, h1]; ring

/-- **Chart pullback of a weak Riemannian `p`-Laplace solution**: around any point `x₀ ∈ Ω` of an
open set `Ω` in a boundaryless smooth Riemannian `(m + 1)`-manifold, a weak solution `v` of
`-Δ_p v = h(v)` pulls back to a `C¹` function `vE` on a Euclidean ball `ball y₀ R` satisfying a
smooth uniformly elliptic divergence-form metric `p`-Laplace equation
`-div(ρ A_G(∇vE)) = ρ * (h ∘ vE)` against all test functions `ψ ∈ 𝓓(ball y₀ R)`. -/
theorem exists_chart_weakMetricPLaplace_of_isWeakPLaplaceSolOn
    {m : ℕ} (hm : Module.finrank ℝ E = m + 1)
    {p : ℝ} {h : ℝ → ℝ} {Ω : Set M} (hΩ : IsOpen Ω)
    {v : M → ℝ} (hv : IsWeakPLaplaceSolOn I p h Ω v) {x₀ : M} (hx₀ : x₀ ∈ Ω) :
    ∃ (e : E ≃L[ℝ] EuclideanSpace ℝ (Fin (m + 1))) (R : ℝ)
      (ρ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ)
      (G : EuclideanSpace ℝ (Fin (m + 1)) →
        (EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (m + 1)))),
      let y₀ := e (extChartAt I x₀ x₀)
      let vE := fun y ↦ v ((extChartAt I x₀).symm (e.symm y))
      0 < R ∧
      closedBall y₀ R ⊆ e '' (extChartAt I x₀).target ∧
      (∀ y ∈ closedBall y₀ R, (extChartAt I x₀).symm (e.symm y) ∈ Ω) ∧
      ContDiffOn ℝ ∞ ρ (ball y₀ R) ∧
      ContDiffOn ℝ ∞ G (ball y₀ R) ∧
      (∀ y ∈ ball y₀ R, (G y).toLinearMap.IsSymmetric) ∧
      (∃ m_ρ M_ρ m_G M_G : ℝ, 0 < m_ρ ∧ m_ρ ≤ M_ρ ∧ 0 < m_G ∧ m_G ≤ M_G ∧
        (∀ y ∈ closedBall y₀ R, m_ρ ≤ ρ y ∧ ρ y ≤ M_ρ) ∧
        (∀ y ∈ closedBall y₀ R, ∀ ξ, m_G * ‖ξ‖ ^ 2 ≤ ⟪G y ξ, ξ⟫_ℝ ∧
          ⟪G y ξ, ξ⟫_ℝ ≤ M_G * ‖ξ‖ ^ 2)) ∧
      ContDiffOn ℝ 1 vE (ball y₀ R) ∧
      ∀ ψ : 𝓓(⟨ball y₀ R, isOpen_ball⟩, ℝ),
        ∫ y in ball y₀ R, ⟪ρ y • TauCeti.PDE.metricPLaplaceVec p (G y) (∇ vE y),
          ∇ (ψ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) y⟫_ℝ =
        ∫ y in ball y₀ R, (ρ y * h (vE y)) * ψ y := by
  obtain ⟨R₀, hR₀, hcb_tgt, hcb_Ω, hvE_cd, hweak⟩ :=
    exists_coord_weakMetricPLaplace I hm hΩ hv hx₀
  exact ⟨coordEquiv hm, R₀, localDensity I hm x₀, localMetricOp (I := I) hm x₀,
    hR₀, hcb_tgt, hcb_Ω,
    (contDiffOn_chartVolumeDensity_coord (I := I) hm x₀).mono
      (ball_subset_closedBall.trans hcb_tgt),
    (contDiffOn_localMetricOp (I := I) hm x₀).mono (ball_subset_closedBall.trans hcb_tgt),
    fun y _ ↦ localMetricOp_isSymmetric (I := I) hm x₀ y,
    exists_uniformBounds_localMetric (I := I) hm x₀ (isCompact_closedBall _ R₀) hcb_tgt,
    hvE_cd, hweak le_rfl⟩

private lemma exists_coord_c1alpha
    {m : ℕ} (hm : Module.finrank ℝ E = m + 1)
    {p : ℝ} (hp : 1 < p) {h : ℝ → ℝ} (hh : Continuous h)
    {Ω : Set M} (hΩ : IsOpen Ω) {v : M → ℝ} (hv : IsWeakPLaplaceSolOn I p h Ω v)
    {x₀ : M} (hx₀ : x₀ ∈ Ω) :
    ∃ (R₀ α m_ρ M_ρ m_G M_G : ℝ) (K : ℝ≥0),
      0 < R₀ ∧ 0 < α ∧ α < 1 ∧ 0 < m_ρ ∧ m_ρ ≤ M_ρ ∧ 0 < m_G ∧ m_G ≤ M_G ∧
      closedBall (localOrigin I hm x₀) R₀ ⊆ (coordEquiv hm) '' (extChartAt I x₀).target ∧
      (∀ y ∈ closedBall (localOrigin I hm x₀) R₀, localPt I hm x₀ y ∈ Ω) ∧
      (∀ y ∈ closedBall (localOrigin I hm x₀) (R₀ / 2),
        m_ρ ≤ localDensity I hm x₀ y ∧ localDensity I hm x₀ y ≤ M_ρ) ∧
      (∀ y ∈ closedBall (localOrigin I hm x₀) (R₀ / 2), ∀ ξ,
        m_G * ‖ξ‖ ^ 2 ≤ ⟪localMetricOp (I := I) hm x₀ y ξ, ξ⟫_ℝ ∧
        ⟪localMetricOp (I := I) hm x₀ y ξ, ξ⟫_ℝ ≤ M_G * ‖ξ‖ ^ 2) ∧
      ContDiffOn ℝ 1 (fun y ↦ v (localPt I hm x₀ y)) (ball (localOrigin I hm x₀) R₀) ∧
      HolderOnWith K (Real.toNNReal α)
        (∇ (fun y ↦ v (localPt I hm x₀ y))) (ball (localOrigin I hm x₀) (R₀ / 4)) ∧
      ∀ {r : ℝ}, r ≤ R₀ →
        ∀ ψ : 𝓓(⟨ball (localOrigin I hm x₀) r, isOpen_ball⟩, ℝ),
          ∫ y in ball (localOrigin I hm x₀) r,
              ⟪localDensity I hm x₀ y •
                  TauCeti.PDE.metricPLaplaceVec p (localMetricOp (I := I) hm x₀ y)
                    (∇ (fun y ↦ v (localPt I hm x₀ y)) y),
                ∇ (ψ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) y⟫_ℝ =
          ∫ y in ball (localOrigin I hm x₀) r,
            (localDensity I hm x₀ y * h (v (localPt I hm x₀ y))) * ψ y := by
  have : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp.le⟩
  obtain ⟨R₀, hR₀, hcb_tgt, hcb_Ω, hvE_cd, hweak⟩ :=
    exists_coord_weakMetricPLaplace I hm hΩ hv hx₀
  let y₀ := localOrigin I hm x₀
  let vE := fun y ↦ v (localPt I hm x₀ y)
  let ρ := localDensity I hm x₀
  let G := localMetricOp (I := I) hm x₀
  let R : ℝ := R₀ / 2
  have hR : 0 < R := half_pos hR₀
  have hR_lt : R < R₀ := half_lt_self hR₀
  have hball_R₀ : ball y₀ R₀ ⊆ (coordEquiv hm) '' (extChartAt I x₀).target :=
    ball_subset_closedBall.trans hcb_tgt
  obtain ⟨m_ρ, M_ρ, m_G, M_G, hmρ, hMρ, hmG, hMG, hρ_b, hG_e⟩ :=
    exists_uniformBounds_localMetric (I := I) hm x₀ (isCompact_closedBall y₀ R)
      ((closedBall_subset_closedBall hR_lt.le).trans hcb_tgt)
  have hρ_cd1 : ContDiffOn ℝ 1 ρ (ball y₀ R₀) :=
    ((contDiffOn_chartVolumeDensity_coord (I := I) hm x₀).mono hball_R₀).of_le (by simp)
  have hG_cd1 : ContDiffOn ℝ 1 G (ball y₀ R₀) :=
    ((contDiffOn_localMetricOp (I := I) hm x₀).mono hball_R₀).of_le (by simp)
  obtain ⟨L_ρ, hLρ, -, hρ_l⟩ := exists_lip_of_c1_ball hR_lt hρ_cd1
  obtain ⟨L_G, hLG, -, hG_l⟩ := exists_lip_of_c1_ball hR_lt hG_cd1
  let f : EuclideanSpace ℝ (Fin (m + 1)) → ℝ := fun y ↦ ρ y * h (vE y)
  have hf_cont : ContinuousOn f (closedBall y₀ R) :=
    (hρ_cd1.continuousOn.mono (closedBall_subset_ball hR_lt)).mul
      (hh.comp_continuousOn (hvE_cd.continuousOn.mono (closedBall_subset_ball hR_lt)))
  obtain ⟨M_f0, hMf0⟩ := (isCompact_closedBall y₀ R).exists_bound_of_continuousOn hf_cont
  obtain ⟨uW, huW_val, huW_grad⟩ :=
    W1p.exists_value_gradient_ae_eq_of_contDiffOn_of_isCompact (mu := volume)
      (Omega := ⟨ball y₀ R, isOpen_ball⟩) (p := ENNReal.ofReal p)
      isOpen_ball hvE_cd (isCompact_closedBall y₀ R) ball_subset_closedBall
      (closedBall_subset_ball hR_lt)
  have huW_sol : ∀ ψ : 𝓓(⟨ball y₀ R, isOpen_ball⟩, ℝ),
      ∫ y in ball y₀ R,
          ⟪ρ y • TauCeti.PDE.metricPLaplaceVec p (G y) (W1p.gradient uW y),
            ∇ (ψ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) y⟫_ℝ =
        ∫ y in ball y₀ R, f y * ψ y := fun ψ ↦ by
    rw [setIntegral_congr_ae measurableSet_ball <| by
      filter_upwards [(ae_restrict_iff' measurableSet_ball).mp huW_grad] with y hy hyB
      rw [hy hyB]]
    exact hweak hR_lt.le ψ
  obtain ⟨α, hα0, hα1, hcamp⟩ :=
    TauCeti.PDE.exists_contDiffOn_one_holder_grad_of_weakMetricPLaplace (n := m) hp
  obtain ⟨vRep, K_g, hvRep_cd, hvRep_ae, -, hgvRep_h⟩ :=
    hcamp hR hmρ hMρ hLρ hmG hMG hLG (le_max_right M_f0 0)
      ((hρ_cd1.continuousOn.mono (ball_subset_ball hR_lt.le)).aestronglyMeasurable
        measurableSet_ball)
      ((hG_cd1.continuousOn.mono (ball_subset_ball hR_lt.le)).aestronglyMeasurable
        measurableSet_ball)
      ((hf_cont.mono ball_subset_closedBall).aestronglyMeasurable measurableSet_ball)
      (fun y hy ↦ hρ_b y (ball_subset_closedBall hy))
      (fun y₁ hy₁ y₂ hy₂ ↦ by simpa only [Real.norm_eq_abs] using hρ_l y₁ hy₁ y₂ hy₂)
      (fun y _ ↦ localMetricOp_isSymmetric (I := I) hm x₀ y)
      (fun y hy ↦ hG_e y (ball_subset_closedBall hy)) hG_l
      (by filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
          simpa only [Real.norm_eq_abs] using (hMf0 y (ball_subset_closedBall hy)).trans
            (le_max_left _ _)) huW_sol
  have hvRep_eq : EqOn vRep vE (ball y₀ (R / 2)) :=
    Measure.eqOn_open_of_ae_eq
      (hvRep_ae.symm.trans (ae_restrict_of_ae_restrict_of_subset
        (ball_subset_ball (half_le_self hR.le)) huW_val))
      isOpen_ball hvRep_cd.continuousOn
      (hvE_cd.continuousOn.mono (ball_subset_ball (by linarith)))
  have hgrad_eq : EqOn (∇ vE) (∇ vRep) (ball y₀ (R / 2)) := fun y hy ↦ by
    have hev : vE =ᶠ[𝓝 y] vRep :=
      Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds hy) fun z hz ↦ (hvRep_eq hz).symm
    simp only [gradient, hev.fderiv_eq]
  have hgvE_h : HolderOnWith K_g (Real.toNNReal α) (∇ vE) (ball y₀ (R₀ / 4)) := by
    rw [show R₀ / 4 = R / 2 by dsimp only [R]; ring]
    exact fun y₁ hy₁ y₂ hy₂ ↦ by rw [hgrad_eq hy₁, hgrad_eq hy₂]; exact hgvRep_h y₁ hy₁ y₂ hy₂
  exact ⟨R₀, α, m_ρ, M_ρ, m_G, M_G, K_g, hR₀, hα0, hα1, hmρ, hMρ, hmG, hMG,
    hcb_tgt, hcb_Ω, hρ_b, hG_e, hvE_cd, hgvE_h, hweak⟩

/-- **Local `C^{1,α}` gradient Hölder regularity** for weak solutions of `-Δ_p v = h(v)` (`1 < p`)
with continuous nonlinearity `h` on an open subset `Ω` of a boundaryless smooth Riemannian
`(m + 1)`-manifold: around any `x₀ ∈ Ω`, the coordinate expression `vE` in a chart at `x₀` is `C¹`
with `α`-Hölder gradient on a Euclidean ball around `e(φ(x₀))`. -/
theorem exists_chart_contDiffOn_one_holder_grad_of_isWeakPLaplaceSolOn
    {m : ℕ} (hm : Module.finrank ℝ E = m + 1)
    {p : ℝ} (hp : 1 < p) {h : ℝ → ℝ} (hh : Continuous h)
    {Ω : Set M} (hΩ : IsOpen Ω) {v : M → ℝ} (hv : IsWeakPLaplaceSolOn I p h Ω v)
    {x₀ : M} (hx₀ : x₀ ∈ Ω) :
    ∃ (e : E ≃L[ℝ] EuclideanSpace ℝ (Fin (m + 1))) (r α : ℝ) (K : ℝ≥0),
      0 < r ∧ 0 < α ∧ α < 1 ∧
      closedBall (e (extChartAt I x₀ x₀)) r ⊆ e '' (extChartAt I x₀).target ∧
      (∀ y ∈ closedBall (e (extChartAt I x₀ x₀)) r,
        (extChartAt I x₀).symm (e.symm y) ∈ Ω) ∧
      ContDiffOn ℝ 1 (fun y ↦ v ((extChartAt I x₀).symm (e.symm y)))
        (ball (e (extChartAt I x₀ x₀)) r) ∧
      HolderOnWith K (Real.toNNReal α)
        (∇ (fun y ↦ v ((extChartAt I x₀).symm (e.symm y))))
        (ball (e (extChartAt I x₀ x₀)) r) := by
  obtain ⟨R₀, α, -, -, -, -, K, hR₀, hα0, hα1, -, -, -, -, hcb_tgt, hcb_Ω, -, -,
    hvE_cd, hgvE_h, -⟩ := exists_coord_c1alpha I hm hp hh hΩ hv hx₀
  have hsub : closedBall (localOrigin I hm x₀) (R₀ / 4) ⊆ closedBall (localOrigin I hm x₀) R₀ :=
    closedBall_subset_closedBall (by linarith)
  exact ⟨coordEquiv hm, R₀ / 4, α, K, by positivity, hα0, hα1, hsub.trans hcb_tgt,
    fun y hy ↦ hcb_Ω y (hsub hy), hvE_cd.mono (ball_subset_ball (by linarith)), hgvE_h⟩

private lemma exists_coord_c2_and_pLaplaceBeltrami
    {m : ℕ} (hm : Module.finrank ℝ E = m + 1)
    {p : ℝ} (hp : 1 < p) {h : ℝ → ℝ} (hh : ContDiff ℝ 1 h)
    {Ω : Set M} (hΩ : IsOpen Ω) {v : M → ℝ} (hv : IsWeakPLaplaceSolOn I p h Ω v)
    {x₀ : M} (hx₀ : x₀ ∈ Ω) (hgrad : mgradient I v x₀ ≠ 0) :
    ContMDiffAt I 𝓘(ℝ) 2 v x₀ ∧
    pLaplaceBeltrami I p v x₀ = -h (v x₀) ∧
    ∃ (r₁ : ℝ) (β K_Hv : ℝ≥0) (m_ρ M_ρ m_G M_G c₀ M_v : ℝ),
      0 < r₁ ∧ 0 < β ∧ β < 1 ∧ 0 < m_ρ ∧ m_ρ ≤ M_ρ ∧ 0 < m_G ∧ m_G ≤ M_G ∧
      0 < c₀ ∧ c₀ ≤ M_v ∧
      ContDiffOn ℝ 3 (localDensity I hm x₀) (ball (localOrigin I hm x₀) r₁) ∧
      ContDiffOn ℝ 3 (localMetricOp (I := I) hm x₀) (ball (localOrigin I hm x₀) r₁) ∧
      (∀ y ∈ ball (localOrigin I hm x₀) r₁,
        m_ρ ≤ localDensity I hm x₀ y ∧ localDensity I hm x₀ y ≤ M_ρ) ∧
      (∀ y ∈ ball (localOrigin I hm x₀) r₁, ∀ ξ,
        m_G * ‖ξ‖ ^ 2 ≤ ⟪localMetricOp (I := I) hm x₀ y ξ, ξ⟫_ℝ ∧
        ⟪localMetricOp (I := I) hm x₀ y ξ, ξ⟫_ℝ ≤ M_G * ‖ξ‖ ^ 2) ∧
      ContDiffOn ℝ 2 (fun y ↦ v (localPt I hm x₀ y)) (ball (localOrigin I hm x₀) r₁) ∧
      (∀ y ∈ ball (localOrigin I hm x₀) r₁,
        c₀ ≤ ‖∇ (fun y ↦ v (localPt I hm x₀ y)) y‖ ∧
        ‖∇ (fun y ↦ v (localPt I hm x₀ y)) y‖ ≤ M_v) ∧
      HolderOnWith K_Hv β (fderiv ℝ (∇ (fun y ↦ v (localPt I hm x₀ y))))
        (ball (localOrigin I hm x₀) r₁) ∧
      (v =ᶠ[𝓝 x₀] ((fun y ↦ v (localPt I hm x₀ y)) ∘ coordEquiv hm) ∘ extChartAt I x₀) ∧
      ∀ {r : ℝ}, r ≤ r₁ →
        ∀ ψ : 𝓓(⟨ball (localOrigin I hm x₀) r, isOpen_ball⟩, ℝ),
          ∫ y in ball (localOrigin I hm x₀) r,
              ⟪localDensity I hm x₀ y •
                  TauCeti.PDE.metricPLaplaceVec p (localMetricOp (I := I) hm x₀ y)
                    (∇ (fun y ↦ v (localPt I hm x₀ y)) y),
                ∇ (ψ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) y⟫_ℝ =
          ∫ y in ball (localOrigin I hm x₀) r,
            (localDensity I hm x₀ y * h (v (localPt I hm x₀ y))) * ψ y := by
  obtain ⟨R₀, α, m_ρ, M_ρ, m_G, M_G, K_g, hR₀, hα0, hα1, hmρ, hMρ, hmG, hMG,
    hcb_tgt, -, hρ_b, hG_e, hvE_cd, hgvE_h, hweak⟩ :=
    exists_coord_c1alpha I hm hp hh.continuous hΩ hv hx₀
  let e := coordEquiv hm; let φ := extChartAt I x₀
  let y₀ := localOrigin I hm x₀; let vE := fun y ↦ v (localPt I hm x₀ y)
  let ρ := localDensity I hm x₀; let G := localMetricOp (I := I) hm x₀
  let R : ℝ := R₀ / 2
  have hR_lt : R < R₀ := half_lt_self hR₀
  have hball_R₀ : ball y₀ R₀ ⊆ e '' φ.target := ball_subset_closedBall.trans hcb_tgt
  have hρ_cd3 : ContDiffOn ℝ 3 ρ (ball y₀ R₀) :=
    ((contDiffOn_chartVolumeDensity_coord (I := I) hm x₀).mono hball_R₀).of_le (by simp)
  have hG_cd3 : ContDiffOn ℝ 3 G (ball y₀ R₀) :=
    ((contDiffOn_localMetricOp (I := I) hm x₀).mono hball_R₀).of_le (by simp)
  obtain ⟨L_ρ, hLρ, hρ_db, -⟩ := exists_lip_of_c1_ball hR_lt (hρ_cd3.of_le (by norm_num))
  obtain ⟨L_G, hLG, hG_db, -⟩ := exists_lip_of_c1_ball hR_lt (hG_cd3.of_le (by norm_num))
  obtain ⟨L_dρ, hLdρ, -, hdρ_l⟩ := exists_lip_of_c1_ball hR_lt
    (hρ_cd3.fderiv_of_isOpen (m := 1) isOpen_ball
      (by change ((1 + 1 : ℕ) : WithTop ℕ∞) ≤ (3 : ℕ); exact_mod_cast (by decide : 1 + 1 ≤ 3)))
  obtain ⟨L_dG, hLdG, -, hdG_l⟩ := exists_lip_of_c1_ball hR_lt
    (hG_cd3.fderiv_of_isOpen (m := 1) isOpen_ball
      (by change ((1 + 1 : ℕ) : WithTop ℕ∞) ≤ (3 : ℕ); exact_mod_cast (by decide : 1 + 1 ≤ 3)))
  have hv_ev_x₀ : v =ᶠ[𝓝 x₀] (vE ∘ e) ∘ φ := by
    filter_upwards [(isOpen_extChartAt_source (I := I) x₀).mem_nhds (mem_extChartAt_source x₀)]
      with z hz
    change v z = v (φ.symm (e.symm (e (φ z)))); rw [e.symm_apply_apply, φ.left_inv hz]
  have hgvE_y₀_ne : ∇ vE y₀ ≠ 0 := fun h0 ↦ by
    have hcov := localCovec_mgradient_eq_gradient (I := I) hm x₀ (mem_extChartAt_source x₀)
      ((hvE_cd.differentiableOn one_ne_zero y₀ (mem_ball_self hR₀)).differentiableAt
        (isOpen_ball.mem_nhds (mem_ball_self hR₀))) hv_ev_x₀
    rw [h0] at hcov
    exact hgrad (localCovec_injective (I := I) hm x₀ (mem_extChartAt_source x₀)
      (hcov.trans (localCovec_zero (I := I) hm x₀ x₀).symm))
  have hc₀_pos : 0 < ‖∇ vE y₀‖ / 2 := half_pos (norm_pos_iff.mpr hgvE_y₀_ne)
  have hgvE_cont : ContinuousOn (∇ vE) (ball y₀ R₀) :=
    (InnerProductSpace.toDual ℝ _).symm.continuous.comp_continuousOn
      (hvE_cd.continuousOn_fderiv_of_isOpen isOpen_ball le_rfl)
  obtain ⟨r_nz, hr_nz, hr_nz_sub⟩ := Metric.mem_nhds_iff.mp <|
    (continuous_norm.continuousAt.comp (hgvE_cont.continuousAt
      (isOpen_ball.mem_nhds (mem_ball_self hR₀)))).preimage_mem_nhds
      (isOpen_Ioi.mem_nhds (half_lt_self (norm_pos_iff.mpr hgvE_y₀_ne)))
  let r₀ : ℝ := min (R₀ / 8) r_nz
  have hr₀ : 0 < r₀ := lt_min (by positivity) hr_nz
  have hr₀_lt4 : r₀ < R₀ / 4 := (min_le_left _ _).trans_lt (by linarith)
  have hr₀_leR : r₀ ≤ R := hr₀_lt4.le.trans (by dsimp only [R]; linarith)
  have hr₀_ltR₀ : r₀ < R₀ := hr₀_leR.trans_lt hR_lt
  obtain ⟨M_g0, hMg0⟩ := (isCompact_closedBall y₀ r₀).exists_bound_of_continuousOn
    (hgvE_cont.mono (closedBall_subset_ball hr₀_ltR₀))
  let c₀ : ℝ := ‖∇ vE y₀‖ / 2
  let M_v : ℝ := max M_g0 c₀
  have hgv_b : ∀ y ∈ ball y₀ r₀, c₀ ≤ ‖∇ vE y‖ ∧ ‖∇ vE y‖ ≤ M_v := fun y hy ↦
    ⟨(hr_nz_sub (ball_subset_ball (min_le_right _ _) hy)).le,
      (hMg0 y (ball_subset_closedBall hy)).trans (le_max_left _ _)⟩
  let β : ℝ≥0 := Real.toNNReal α
  have hβ0 : 0 < β := Real.toNNReal_pos.mpr hα0
  have hβ1 : β < 1 := by exact_mod_cast (by rwa [Real.coe_toNNReal α hα0.le] : (β : ℝ) < 1)
  obtain ⟨K_dρ, hK_dρ⟩ := exists_holder_of_lip_ball hr₀ hLdρ
    (fun y₁ hy₁ y₂ hy₂ ↦ hdρ_l y₁ (ball_subset_ball hr₀_leR hy₁) y₂ (ball_subset_ball hr₀_leR hy₂))
    hβ1.le
  obtain ⟨K_dG, hK_dG⟩ := exists_holder_of_lip_ball hr₀ hLdG
    (fun y₁ hy₁ y₂ hy₂ ↦ hdG_l y₁ (ball_subset_ball hr₀_leR hy₁) y₂ (ball_subset_ball hr₀_leR hy₂))
    hβ1.le
  let f : EuclideanSpace ℝ (Fin (m + 1)) → ℝ := fun y ↦ ρ y * h (vE y)
  have hf_cd1 : ContDiffOn ℝ 1 f (ball y₀ R₀) :=
    (hρ_cd3.of_le (by norm_num)).mul (hh.comp_contDiffOn hvE_cd)
  obtain ⟨L_f, hLf, -, hf_lip⟩ := exists_lip_of_c1_ball hr₀_ltR₀ hf_cd1
  obtain ⟨K_f, hK_f⟩ := exists_holder_of_lip_ball hr₀ hLf hf_lip hβ1.le
  obtain ⟨M_f0, hMf0⟩ := (isCompact_closedBall y₀ r₀).exists_bound_of_continuousOn
    (hf_cd1.continuousOn.mono (closedBall_subset_ball hr₀_ltR₀))
  obtain ⟨hvE_cd2, ⟨K_Hv, hHv_h⟩, hdiv_eq⟩ :=
    TauCeti.PDE.contDiffOn_two_and_div_eq_of_weakMetricPLaplace hp
      (half_pos hr₀) (half_lt_self hr₀) hβ0 hβ1 hmρ hMρ hLρ hmG hMG hLG hc₀_pos (le_max_right _ _)
      (le_max_right M_f0 0)
      ((hρ_cd3.mono (ball_subset_ball hr₀_ltR₀.le)).of_le (by norm_num))
      ((hG_cd3.mono (ball_subset_ball hr₀_ltR₀.le)).of_le (by norm_num))
      (fun y hy ↦ hρ_b y (ball_subset_closedBall (ball_subset_ball hr₀_leR hy)))
      (fun y _ ↦ localMetricOp_isSymmetric (I := I) hm x₀ y)
      (fun y hy ↦ hG_e y (ball_subset_closedBall (ball_subset_ball hr₀_leR hy)))
      (fun y hy ↦ hρ_db y (ball_subset_ball hr₀_leR hy))
      (fun y hy ↦ hG_db y (ball_subset_ball hr₀_leR hy))
      hK_dρ hK_dG
      (fun y hy ↦ by
        simpa only [Real.norm_eq_abs] using (hMf0 y (ball_subset_closedBall hy)).trans
          (le_max_left _ _))
      hK_f (hvE_cd.mono (ball_subset_ball hr₀_ltR₀.le)) hgv_b
      (hgvE_h.mono (ball_subset_ball hr₀_lt4.le)) (hweak hr₀_ltR₀.le)
  have hv_cd2 : ContMDiffAt I 𝓘(ℝ) 2 v x₀ :=
    (((hvE_cd2.contDiffAt (isOpen_ball.mem_nhds (mem_ball_self (half_pos hr₀)))).comp (φ x₀)
      e.contDiff.contDiffAt).contMDiffAt.comp x₀
      (contMDiffAt_extChartAt (I := I) (n := 2) (x := x₀))).congr_of_eventuallyEq hv_ev_x₀
  have hpde : pLaplaceBeltrami I p v x₀ = -h (v x₀) := by
    refine pLaplaceBeltrami_eq_of_coord_div_eq (I := I) hm x₀ (mem_extChartAt_source x₀) hv_cd2
      hgrad hv_ev_x₀ (hvE_cd2.contDiffAt (isOpen_ball.mem_nhds (mem_ball_self (half_pos hr₀)))) ?_
    have h1 := hdiv_eq y₀ (mem_ball_self (half_pos hr₀))
    dsimp only [f, ρ, G, vE, y₀, localPt, localDensity, localOrigin] at h1
    rw [e.symm_apply_apply, φ.left_inv (mem_extChartAt_source x₀)] at h1
    linarith
  have hr1_le_r0 : r₀ / 2 ≤ r₀ := half_le_self hr₀.le
  have hr1_leR : r₀ / 2 ≤ R := hr1_le_r0.trans hr₀_leR
  have hr1_leR₀ : r₀ / 2 ≤ R₀ := hr1_leR.trans hR_lt.le
  exact ⟨hv_cd2, hpde, r₀ / 2, β, K_Hv, m_ρ, M_ρ, m_G, M_G, c₀, M_v,
    half_pos hr₀, hβ0, hβ1, hmρ, hMρ, hmG, hMG, hc₀_pos, le_max_right _ _,
    hρ_cd3.mono (ball_subset_ball hr1_leR₀),
    hG_cd3.mono (ball_subset_ball hr1_leR₀),
    fun y hy ↦ hρ_b y (ball_subset_closedBall (ball_subset_ball hr1_leR hy)),
    fun y hy ↦ hG_e y (ball_subset_closedBall (ball_subset_ball hr1_leR hy)),
    hvE_cd2, fun y hy ↦ hgv_b y (ball_subset_ball hr1_le_r0 hy), hHv_h, hv_ev_x₀,
    fun hr ↦ hweak (hr.trans hr1_leR₀)⟩

/-- **Interior `C²` regularity and pointwise `p`-Laplace--Beltrami equation**: if `v` is a `C¹`
weak solution of `-Δ_p v = h(v)` (`1 < p`) with `C¹` nonlinearity `h` on an open subset `Ω` of a
boundaryless smooth Riemannian manifold, then at every noncritical point `x₀ ∈ Ω`
(`mgradient I v x₀ ≠ 0`), `v` is `C²` at `x₀` and solves `pLaplaceBeltrami I p v x₀ = -h (v x₀)`
pointwise. -/
theorem contMDiffAt_two_and_pLaplaceBeltrami_eq_of_isWeakPLaplaceSolOn
    {p : ℝ} (hp : 1 < p) {h : ℝ → ℝ} (hh : ContDiff ℝ 1 h)
    {Ω : Set M} (hΩ : IsOpen Ω) {v : M → ℝ} (hv : IsWeakPLaplaceSolOn I p h Ω v)
    {x₀ : M} (hx₀ : x₀ ∈ Ω) (hgrad : mgradient I v x₀ ≠ 0) :
    ContMDiffAt I 𝓘(ℝ) 2 v x₀ ∧ pLaplaceBeltrami I p v x₀ = -h (v x₀) := by
  obtain ⟨m, hm⟩ := finrank_pos_of_tangent_ne_zero (I := I) hgrad
  obtain ⟨hv_cd2, hpde, -⟩ := exists_coord_c2_and_pLaplaceBeltrami I hm hp hh hΩ hv hx₀ hgrad
  exact ⟨hv_cd2, hpde⟩

/-- **Interior `C³` regularity and pointwise `p`-Laplace--Beltrami equation**: if `v` is a `C¹`
weak solution of `-Δ_p v = h(v)` (`1 < p`) with `C²` nonlinearity `h` on an open subset `Ω` of a
boundaryless smooth Riemannian manifold, then at every noncritical point `x₀ ∈ Ω`
(`mgradient I v x₀ ≠ 0`), `v` is `C³` at `x₀` and solves `pLaplaceBeltrami I p v x₀ = -h (v x₀)`
pointwise. -/
theorem contMDiffAt_three_and_pLaplaceBeltrami_eq_of_isWeakPLaplaceSolOn
    {p : ℝ} (hp : 1 < p) {h : ℝ → ℝ} (hh : ContDiff ℝ 2 h)
    {Ω : Set M} (hΩ : IsOpen Ω) {v : M → ℝ} (hv : IsWeakPLaplaceSolOn I p h Ω v)
    {x₀ : M} (hx₀ : x₀ ∈ Ω) (hgrad : mgradient I v x₀ ≠ 0) :
    ContMDiffAt I 𝓘(ℝ) 3 v x₀ ∧ pLaplaceBeltrami I p v x₀ = -h (v x₀) := by
  obtain ⟨m, hm⟩ := finrank_pos_of_tangent_ne_zero (I := I) hgrad
  obtain ⟨-, hpde, r₁, β, K_Hv, m_ρ, M_ρ, m_G, M_G, c₀, M_v,
    hr₁, hβ0, hβ1, hmρ, hMρ, hmG, hMG, hc₀, hcM, hρ_cd3, hG_cd3, hρ_b, hG_e,
    hvE_cd2, hgv_b, hHv_h, hv_ev_x₀, hvE_sol⟩ :=
    exists_coord_c2_and_pLaplaceBeltrami I hm hp (hh.of_le (by norm_num)) hΩ hv hx₀ hgrad
  let y₀ := localOrigin I hm x₀; let vE := fun y ↦ v (localPt I hm x₀ y)
  let f := fun y ↦ localDensity I hm x₀ y * h (vE y)
  have hf_cd2 : ContDiffOn ℝ 2 f (ball y₀ r₁) :=
    (hρ_cd3.of_le (by norm_num)).mul (hh.comp_contDiffOn hvE_cd2)
  have hdf_cd1 : ContDiffOn ℝ 1 (fderiv ℝ f) (ball y₀ r₁) :=
    hf_cd2.fderiv_of_isOpen isOpen_ball
      (by change ((1 + 1 : ℕ) : WithTop ℕ∞) ≤ (2 : ℕ); exact_mod_cast (by decide : 1 + 1 ≤ 2))
  let r₂ : ℝ := r₁ / 2; have hr₂ : 0 < r₂ := half_pos hr₁; have hr₂_lt : r₂ < r₁ := half_lt_self hr₁
  obtain ⟨L_df, hLdf, -, hdf_lip⟩ := exists_lip_of_c1_ball hr₂_lt hdf_cd1
  obtain ⟨K_df, hK_df⟩ := exists_holder_of_lip_ball hr₂ hLdf hdf_lip hβ1.le
  have hvE_cd3 : ContDiffAt ℝ 3 vE y₀ :=
    TauCeti.PDE.contDiffAt_three_of_weakMetricPLaplace hp hr₂ hβ0 hβ1 hmρ hMρ hmG hMG hc₀ hcM
      (hρ_cd3.mono (ball_subset_ball hr₂_lt.le)) (hG_cd3.mono (ball_subset_ball hr₂_lt.le))
      (fun y hy ↦ hρ_b y (ball_subset_ball hr₂_lt.le hy))
      (fun y _ ↦ localMetricOp_isSymmetric (I := I) hm x₀ y)
      (fun y hy ↦ hG_e y (ball_subset_ball hr₂_lt.le hy))
      ((hf_cd2.mono (ball_subset_ball hr₂_lt.le)).of_le (by norm_num))
      hK_df (hvE_cd2.mono (ball_subset_ball hr₂_lt.le))
      (fun y hy ↦ hgv_b y (ball_subset_ball hr₂_lt.le hy))
      (hHv_h.mono (ball_subset_ball hr₂_lt.le)) (hvE_sol hr₂_lt.le)
  exact ⟨((hvE_cd3.comp (extChartAt I x₀ x₀) (coordEquiv hm).contDiff.contDiffAt).contMDiffAt.comp
    x₀ (contMDiffAt_extChartAt (I := I) (n := 3) (x := x₀))).congr_of_eventuallyEq hv_ev_x₀, hpde⟩

end Regularity

/-! ### 4. Non-Vacuity and Non-Tautology Witnesses -/

section Witnesses

/-- Non-vacuity and non-tautology witness on `ℝ`: the zero function is a weak `2`-Laplace
solution on `Set.univ` for `h = 0`, and fails to be one for `h = 1`. -/
theorem exists_isWeakPLaplaceSolOn_real :
    ∃ (g : RiemannianBundle (fun x : ℝ ↦ TangentSpace 𝓘(ℝ, ℝ) x))
      (hg : IsContinuousRiemannianBundle ℝ (fun x : ℝ ↦ TangentSpace 𝓘(ℝ, ℝ) x)),
      @IsWeakPLaplaceSolOn ℝ _ _ _ ℝ _ 𝓘(ℝ, ℝ) ℝ _ _ _ _ _ _ g hg
        2 (fun _ ↦ 0) (Set.univ : Set ℝ) (fun _ ↦ (0 : ℝ)) ∧
      ¬ @IsWeakPLaplaceSolOn ℝ _ _ _ ℝ _ 𝓘(ℝ, ℝ) ℝ _ _ _ _ _ _ g hg
        2 (fun _ ↦ 1) (Set.univ : Set ℝ) (fun _ ↦ (0 : ℝ)) := by
  let _ : RiemannianBundle (fun x : ℝ ↦ TangentSpace 𝓘(ℝ, ℝ) x) :=
    ⟨(riemannianMetricVectorSpace ℝ).toRiemannianMetric⟩
  let _ : IsContinuousRiemannianBundle ℝ (fun x : ℝ ↦ TangentSpace 𝓘(ℝ, ℝ) x) :=
    ⟨⟨_, (riemannianMetricVectorSpace ℝ).contMDiff.continuous, fun _ _ _ ↦ rfl⟩⟩
  exact ⟨inferInstance, inferInstance,
    isWeakPLaplaceSolOn_const_of_eq_zero 𝓘(ℝ, ℝ) rfl,
    fun hsol ↦ one_ne_zero (eq_zero_of_isWeakPLaplaceSolOn_const 𝓘(ℝ, ℝ)
      isOpen_univ Set.univ_nonempty hsol)⟩

end Witnesses

end TauCeti.Manifold

end

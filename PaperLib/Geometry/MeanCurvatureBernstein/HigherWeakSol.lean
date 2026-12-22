/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.MeanCurvatureBernstein.HigherIntegrand
public import PaperLib.Geometry.MeanCurvatureBernstein.GraphicalHypersurface
public import TauCeti.Analysis.Sobolev.W1p.DifferenceQuotient
public import TauCeti.Analysis.Sobolev.W1p.CompactSupport
public import TauCeti.Analysis.Sobolev.W1p.Extension
public import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
public import TauCeti.Analysis.Distribution.TestFunction.Approximation
public import TauCeti.MeasureTheory.Function.Lp.LocallyCompact
public import TauCeti.MeasureTheory.Function.Lp.Norm
public import TauCeti.MeasureTheory.Function.LpSeminorm.ContinuousOn

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Weak solutions and difference-quotient estimates for the truncated area equation

This module defines weak `H¹` solutions of the uniformly elliptic truncated area Euler--Lagrange
equation `-div(truncAreaGrad M (∇ u)) = 0` on open subsets of `ℝ⁸`, establishes their equivalence
with classical `C²` minimal graphs whose gradient is bounded by `M`, and proves the uniform `L²`
difference-quotient bound on concentric balls needed for interior `H²` regularity.

## Main results

* `TauCeti.IsTruncAreaWeakSol`: weak solution predicate for `-div(truncAreaGrad M (∇ u)) = 0`.
* `TauCeti.isTruncAreaWeakSol_iff_forall_testFunction`: equivalence with testing against `𝓓(Ω, ℝ)`.
* `TauCeti.isTruncAreaWeakSol_of_graphMeanCurvature_eq_zero` and
  `TauCeti.graphMeanCurvature_eq_zero_of_isTruncAreaWeakSol`: bridge between classical `C²`
  minimal graphs with bounded gradient and `IsTruncAreaWeakSol`.
* `TauCeti.exists_dq_gradient_l2_bound_on_ball`: uniform `L²` bound for tangential difference
  quotients of `∇ u` on concentric balls.
-/

public section

noncomputable section

open Filter InnerProductSpace MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace Matrix NNReal Topology

namespace TauCeti

/-! ### Elementary Hilbert-space and `L²` helpers -/

section Helpers

variable {n : ℕ}

/-- Inner product of a vector in `ℝⁿ` with the `j`-th standard orthonormal basis vector equals
its `j`-th coordinate. -/
theorem inner_basisFun_eq_apply (v : EuclideanSpace ℝ (Fin n)) (j : Fin n) :
    ⟪v, EuclideanSpace.basisFun (Fin n) ℝ j⟫_ℝ = v j := by
  rw [PiLp.inner_apply]
  simp only [EuclideanSpace.basisFun_apply, RCLike.inner_apply, RCLike.conj_to_real]
  rw [Finset.sum_eq_single j]
  · simp [EuclideanSpace.single]
  · intro i _ hij
    simp [EuclideanSpace.single, hij]
  · intro hj; exact absurd (Finset.mem_univ j) hj

/-- The pointwise real inner product of two `L²` vector-valued functions is integrable. -/
theorem integrable_inner_of_memLp {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → EuclideanSpace ℝ (Fin n)} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Integrable (fun x ↦ ⟪f x, g x⟫_ℝ) μ := by
  refine (hf.norm.integrable_mul hg.norm).mono'
    (hf.aestronglyMeasurable.inner hg.aestronglyMeasurable) ?_
  filter_upwards with x
  rw [Real.norm_eq_abs]
  exact abs_real_inner_le_norm (f x) (g x)

/-- Norm bound from testing real inner products against all vectors. -/
theorem norm_le_of_forall_abs_inner_le {v : EuclideanSpace ℝ (Fin n)} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ z : EuclideanSpace ℝ (Fin n), |⟪v, z⟫_ℝ| ≤ C * ‖z‖) : ‖v‖ ≤ C := by
  by_cases hv : v = 0
  · simpa [hv] using hC
  · have hpos : 0 < ‖v‖ := norm_pos_iff.mpr hv
    have h1 := h v
    rw [real_inner_self_eq_norm_sq, abs_of_nonneg (sq_nonneg _), sq] at h1
    exact le_of_mul_le_mul_right h1 hpos

end Helpers

/-! ### Weak solutions of the truncated area equation -/

section WeakSolDef

variable {n : ℕ}

/-- A Sobolev function `u ∈ H¹(Ω)` is a weak solution of the truncated area Euler--Lagrange
equation `-div(truncAreaGrad M (∇ u)) = 0` on `Ω ⊆ ℝⁿ`. -/
def IsTruncAreaWeakSol (M : ℝ) {Omega : Opens (EuclideanSpace ℝ (Fin n))}
    (u : W1p volume Omega 2) : Prop :=
  ∀ v : W1p0 volume Omega 2,
    ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin n))),
      ⟪truncAreaGrad M (W1p.gradient u x), W1p.gradient (v : W1p volume Omega 2) x⟫_ℝ = 0

@[simp]
theorem isTruncAreaWeakSol_iff (M : ℝ) {Omega : Opens (EuclideanSpace ℝ (Fin n))}
    (u : W1p volume Omega 2) :
    IsTruncAreaWeakSol M u ↔
      ∀ v : W1p0 volume Omega 2,
        ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin n))),
          ⟪truncAreaGrad M (W1p.gradient u x),
            W1p.gradient (v : W1p volume Omega 2) x⟫_ℝ = 0 :=
  Iff.rfl

/-- `truncAreaGrad M (∇ u)` lies in `L²(Ω)` whenever `u ∈ H¹(Ω)`. -/
theorem memLp_truncAreaGrad_gradient (M : ℝ) {Omega : Opens (EuclideanSpace ℝ (Fin n))}
    (u : W1p volume Omega 2) :
    MemLp (fun x ↦ truncAreaGrad M (W1p.gradient u x)) 2
      (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin n)))) := by
  have hcont : Continuous (truncAreaGrad (n := n) M) := (truncAreaGrad_contDiff M).continuous
  refine (Lp.memLp (W1p.gradient u)).of_le_mul (c := 1)
    (hcont.comp_aestronglyMeasurable (Lp.aestronglyMeasurable _)) ?_
  filter_upwards with x
  simpa using truncAreaGrad_norm_le M (W1p.gradient u x)

/-- Testing `-div(truncAreaGrad M (∇ u)) = 0` against `H¹₀(Ω)` is equivalent to testing against
smooth compactly supported test functions `𝓓(Ω, ℝ)`. -/
theorem isTruncAreaWeakSol_iff_forall_testFunction (M : ℝ)
    {Omega : Opens (EuclideanSpace ℝ (Fin n))} (u : W1p volume Omega 2) :
    IsTruncAreaWeakSol M u ↔
      ∀ φ : 𝓓(Omega, ℝ),
        ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin n))),
          ⟪truncAreaGrad M (W1p.gradient u x),
            ∇ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x⟫_ℝ = 0 := by
  let F : Lp (EuclideanSpace ℝ (Fin n)) 2
      (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin n)))) :=
    (memLp_truncAreaGrad_gradient M u).toLp _
  let L : W1p volume Omega 2 →L[ℝ] ℝ := (innerSL ℝ F).comp W1p.gradient
  have hL (v : W1p volume Omega 2) :
      L v = ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin n))),
        ⟪truncAreaGrad M (W1p.gradient u x), W1p.gradient v x⟫_ℝ := by
    simp only [L, ContinuousLinearMap.comp_apply, innerSL_apply_apply]
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [MemLp.coeFn_toLp (memLp_truncAreaGrad_gradient M u)] with x hx
    rw [hx, real_inner_comm]
  constructor
  · intro hu φ
    have h0 := hu ⟨W1p.ofTestFunctionₗ volume Omega 2 φ, W1p.ofTestFunctionₗ_mem_w1p0Submodule φ⟩
    rw [← h0]
    have hgrad_φ : (W1p.gradient (W1p.ofTestFunctionₗ volume Omega 2 φ) :
          EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
        =ᵐ[volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin n)))]
          fun x ↦ ∇ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x := by
      rw [W1p.gradient_ofTestFunctionₗ]
      exact gradientTestFunctionLp_apply_ae 2 φ
    refine integral_congr_ae ?_
    filter_upwards [hgrad_φ] with x hx
    rw [hx]
  · intro hφ v
    rw [← hL (v : W1p volume Omega 2)]
    have hclosed : IsClosed {w : W1p volume Omega 2 | L w = 0} :=
      isClosed_eq L.continuous continuous_const
    have hsub : (w1p0Submodule volume Omega 2 : Set (W1p volume Omega 2)) ⊆
        {w : W1p volume Omega 2 | L w = 0} :=
      w1p0Submodule_subset_of_isClosed hclosed fun φ ↦ by
        rw [mem_ofPred_eq, hL]
        have hgrad_φ : (W1p.gradient (W1p.ofTestFunctionₗ volume Omega 2 φ) :
              EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
            =ᵐ[volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin n)))]
              fun x ↦ ∇ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x := by
          rw [W1p.gradient_ofTestFunctionₗ]
          exact gradientTestFunctionLp_apply_ae 2 φ
        have h1 : ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin n))),
            ⟪truncAreaGrad M (W1p.gradient u x),
              W1p.gradient (W1p.ofTestFunctionₗ volume Omega 2 φ) x⟫_ℝ =
            ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin n))),
              ⟪truncAreaGrad M (W1p.gradient u x),
                ∇ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x⟫_ℝ := by
          refine integral_congr_ae ?_
          filter_upwards [hgrad_φ] with x hx
          rw [hx]
        rw [h1, hφ φ]
    exact hsub v.property

/-- Restricting a weak solution to a smaller open set preserves `IsTruncAreaWeakSol`. -/
theorem IsTruncAreaWeakSol.restrictL {M : ℝ}
    {Omega V : Opens (EuclideanSpace ℝ (Fin n))} (hV : V ≤ Omega)
    {u : W1p volume Omega 2} (hu : IsTruncAreaWeakSol M u) :
    IsTruncAreaWeakSol M (W1p.restrictL hV u) := by
  intro v
  have hVm := V.isOpen.measurableSet
  have hVO : (V : Set (EuclideanSpace ℝ (Fin n))) ⊆ Omega := SetLike.coe_subset_coe.mpr hV
  have h0 := hu (W1p0.extendByZeroL hV v)
  rw [← h0]
  calc ∫ x in (V : Set (EuclideanSpace ℝ (Fin n))),
          ⟪truncAreaGrad M (W1p.gradient (W1p.restrictL hV u) x),
            W1p.gradient (v : W1p volume V 2) x⟫_ℝ
      = ∫ x in (V : Set (EuclideanSpace ℝ (Fin n))),
          ⟪truncAreaGrad M (W1p.gradient u x), W1p.gradient (v : W1p volume V 2) x⟫_ℝ := by
        refine integral_congr_ae ?_
        filter_upwards [W1p.gradient_restrictL_ae hV u] with x hx
        rw [hx]
    _ = ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin n))),
          (V : Set (EuclideanSpace ℝ (Fin n))).indicator
            (fun x ↦ ⟪truncAreaGrad M (W1p.gradient u x),
              W1p.gradient (v : W1p volume V 2) x⟫_ℝ) x := by
        rw [integral_indicator hVm, Measure.restrict_restrict hVm, inter_eq_left.2 hVO]
    _ = ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin n))),
          ⟪truncAreaGrad M (W1p.gradient u x),
            W1p.gradient (W1p0.extendByZeroL hV v : W1p volume Omega 2) x⟫_ℝ := by
        refine integral_congr_ae ?_
        filter_upwards
          [coeFn_extendByZeroLpₗᵢ ℝ hVm.nullMeasurableSet hVO
            (W1p.gradient (v : W1p volume V 2))]
          with x hx
        rw [W1p0.gradient_extendByZeroL, hx]
        by_cases hxV : x ∈ (V : Set (EuclideanSpace ℝ (Fin n)))
        · rw [indicator_of_mem hxV, indicator_of_mem hxV]
        · rw [indicator_of_notMem hxV, indicator_of_notMem hxV, inner_zero_right]

end WeakSolDef

/-! ### Bridge between classical `C²` minimal graphs and `IsTruncAreaWeakSol` -/

section ClassicalBridge

variable {n : ℕ}

/-- Integration by parts for a `C²` function `g` with `‖∇ g‖ ≤ M`: testing
`truncAreaGrad M (∇ g)` against `∇ φ` equals `-∫ (graphMeanCurvature g) φ`. -/
private theorem integral_inner_truncAreaGrad_gradient_eq_neg_graphMeanCurvature
    {M : ℝ} {Omega : Opens (EuclideanSpace ℝ (Fin n))} {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg : ContDiffOn ℝ 2 g Omega)
    (hgradM : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ (Fin n))), ‖∇ g x‖ ≤ M)
    (φ : 𝓓(Omega, ℝ)) :
    ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin n))),
      ⟪truncAreaGrad M (∇ g x), ∇ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x⟫_ℝ =
      -∫ x in (Omega : Set (EuclideanSpace ℝ (Fin n))), graphMeanCurvature g x * φ x := by
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  have hgrad_cd : ContDiffOn ℝ 1 (∇ g) Omega :=
    (toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.contDiff.comp_contDiffOn
      (hg.fderiv_of_isOpen Omega.isOpen (m := 1) (by norm_num))
  have hflux_cd : ContDiffOn ℝ 1 (fun y ↦ truncAreaGrad M (∇ g y)) Omega :=
    ((truncAreaGrad_contDiff M).of_le (by simp)).comp_contDiffOn hgrad_cd
  have hcomp_cd (i : Fin n) : ContDiffOn ℝ 1 (fun y ↦ (truncAreaGrad M (∇ g y)) i) Omega :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp_contDiffOn hflux_cd
  have hcomp_weak (i : Fin n) :
      HasWeakLineDerivOn volume Omega (fun y ↦ (truncAreaGrad M (∇ g y)) i)
        (fun y ↦ fderiv ℝ (fun z ↦ (truncAreaGrad M (∇ g z)) i) y (b i)) (b i) := by
    have hcont := (hcomp_cd i).continuousOn
    have hderiv_cont : ContinuousOn
        (fun y ↦ fderiv ℝ (fun z ↦ (truncAreaGrad M (∇ g z)) i) y (b i)) Omega :=
      ((hcomp_cd i).continuousOn_fderiv_of_isOpen Omega.isOpen le_rfl).clm_apply continuousOn_const
    refine hasWeakLineDerivOn_of_hasLineDerivAt
      (hcont.locallyIntegrableOn Omega.isOpen.measurableSet)
      (hderiv_cont.locallyIntegrableOn Omega.isOpen.measurableSet) fun x hx ↦ ?_
    have hd := ((hcomp_cd i).differentiableOn one_ne_zero).differentiableAt
      (Omega.isOpen.mem_nhds hx)
    rw [← hd.lineDeriv_eq_fderiv]
    exact hd.lineDifferentiableAt.hasLineDerivAt
  have hflux_eq (x : EuclideanSpace ℝ (Fin n))
      (hx : x ∈ (Omega : Set (EuclideanSpace ℝ (Fin n)))) (i : Fin n) :
      (truncAreaGrad M (∇ g x)) i = (∇ g x) i / graphAreaElement g x := by
    have hsq : ‖∇ g x‖ ^ 2 ≤ M ^ 2 := by
      have h1 := hgradM x hx
      have hM0 : 0 ≤ M := (norm_nonneg _).trans h1
      exact (sq_le_sq₀ (norm_nonneg _) hM0).2 h1
    rw [truncAreaGrad_eq hsq, graphAreaElement_def, PiLp.smul_apply, smul_eq_mul, div_eq_inv_mul]
  have hH_eq (x : EuclideanSpace ℝ (Fin n))
      (hx : x ∈ (Omega : Set (EuclideanSpace ℝ (Fin n)))) :
      ∑ i : Fin n, fderiv ℝ (fun z ↦ (truncAreaGrad M (∇ g z)) i) x (b i) =
        graphMeanCurvature g x := by
    have hg2 : ContDiffAt ℝ 2 g x := hg.contDiffAt (Omega.isOpen.mem_nhds hx)
    rw [graphMeanCurvature_eq_sum_fderiv_div_graphAreaElement hg2]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hev : (fun z ↦ (truncAreaGrad M (∇ g z)) i) =ᶠ[𝓝 x]
        fun z ↦ (∇ g z) i / graphAreaElement g z := by
      filter_upwards [Omega.isOpen.mem_nhds hx] with z hz
      exact hflux_eq z hz i
    rw [hev.fderiv_eq, EuclideanSpace.basisFun_apply]
  have hint_lhs (i : Fin n) :
      Integrable (fun x ↦ lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x (b i) *
        (truncAreaGrad M (∇ g x)) i) volume := by
    simpa only [smul_eq_mul] using
      integrable_lineDeriv_smul_of_locallyIntegrableOn (hcomp_weak i).locallyIntegrableOn φ (b i)
  have hint_rhs (i : Fin n) :
      Integrable (fun x ↦ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x *
        fderiv ℝ (fun z ↦ (truncAreaGrad M (∇ g z)) i) x (b i)) volume := by
    simpa only [smul_eq_mul] using φ.integrable_smul (hcomp_weak i).locallyIntegrableOn_deriv
  have hstep1 :
      ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin n))),
        ⟪truncAreaGrad M (∇ g x), ∇ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x⟫_ℝ =
        ∑ i : Fin n, ∫ x, lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x (b i) *
          (truncAreaGrad M (∇ g x)) i := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
      have h0 : ∇ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x = 0 :=
        gradient_of_notMem_tsupport fun hmem ↦ hx (φ.tsupport_subset hmem)
      simp [h0]]
    rw [← integral_finsetSum _ fun i _ ↦ hint_lhs i]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hfd : lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x (b i) =
        (∇ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x) i := by
      rw [(φ.contDiff.differentiable (by simp) x).lineDeriv_eq_fderiv,
        EuclideanSpace.basisFun_apply, gradient_euclidean_apply]
    rw [hfd, RCLike.inner_apply, RCLike.conj_to_real]
  rw [hstep1]
  have hstep2 :
      ∑ i : Fin n, ∫ x, lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x (b i) *
          (truncAreaGrad M (∇ g x)) i =
        -∑ i : Fin n, ∫ x, (φ : EuclideanSpace ℝ (Fin n) → ℝ) x *
          fderiv ℝ (fun z ↦ (truncAreaGrad M (∇ g z)) i) x (b i) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simpa only [smul_eq_mul] using (hcomp_weak i).integral_lineDeriv_smul_eq_neg_integral_smul φ
  rw [hstep2, ← integral_finsetSum _ fun i _ ↦ hint_rhs i,
    ← setIntegral_eq_integral_of_forall_compl_eq_zero
      (s := (Omega : Set (EuclideanSpace ℝ (Fin n)))) fun x hx ↦ by
      have h0 : (φ : EuclideanSpace ℝ (Fin n) → ℝ) x = 0 :=
        image_eq_zero_of_notMem_tsupport fun hmem ↦ hx (φ.tsupport_subset hmem)
      simp [h0]]
  congr 1
  refine setIntegral_congr_fun Omega.isOpen.measurableSet fun x hx ↦ ?_
  rw [← Finset.mul_sum, hH_eq x hx, mul_comm]

/-- A classical `C²` minimal graph on `Ω` with gradient bounded by `M` restricts on any relatively
compact open subdomain `V ⋐ Ω` to a `W^{1,2}(V)` weak solution of `-div(truncAreaGrad M (∇ u)) = 0`.
-/
theorem isTruncAreaWeakSol_of_graphMeanCurvature_eq_zero {M : ℝ}
    {Omega V : Opens (EuclideanSpace ℝ (Fin n))} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : ContDiffOn ℝ 2 u Omega)
    (hH : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ (Fin n))), graphMeanCurvature u x = 0)
    (hgradM : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ (Fin n))), ‖∇ u x‖ ≤ M)
    (hVc : IsCompact (closure (V : Set (EuclideanSpace ℝ (Fin n)))))
    (hVO : closure (V : Set (EuclideanSpace ℝ (Fin n))) ⊆
      (Omega : Set (EuclideanSpace ℝ (Fin n)))) :
    ∃ uV : W1p volume V 2,
      (W1p.value uV : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[
        volume.restrict (V : Set (EuclideanSpace ℝ (Fin n)))] u ∧
      (W1p.gradient uV : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) =ᵐ[
        volume.restrict (V : Set (EuclideanSpace ℝ (Fin n)))] ∇ u ∧
      IsTruncAreaWeakSol M uV := by
  have hVsub : (V : Set (EuclideanSpace ℝ (Fin n))) ⊆ Omega := subset_closure.trans hVO
  have hu_cont : ContinuousOn u (closure (V : Set (EuclideanSpace ℝ (Fin n)))) :=
    hu.continuousOn.mono hVO
  have hgrad_cd : ContDiffOn ℝ 1 (∇ u) Omega :=
    (toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.contDiff.comp_contDiffOn
      (hu.fderiv_of_isOpen Omega.isOpen (m := 1) (by norm_num))
  have hgrad_cont : ContinuousOn (∇ u) (closure (V : Set (EuclideanSpace ℝ (Fin n)))) :=
    hgrad_cd.continuousOn.mono hVO
  let _ : IsFiniteMeasure (volume.restrict (V : Set (EuclideanSpace ℝ (Fin n)))) :=
    ⟨by
      rw [Measure.restrict_apply_univ]
      exact lt_of_le_of_lt (measure_mono subset_closure) hVc.measure_lt_top⟩
  have hmem_u : MemLp u 2 (volume.restrict (V : Set (EuclideanSpace ℝ (Fin n)))) :=
    (hu_cont.memLp_top_restrict_of_subset_isCompact hVc V.isOpen.measurableSet
      subset_closure).mono_exponent (by simp)
  have hmem_g : MemLp (∇ u) 2 (volume.restrict (V : Set (EuclideanSpace ℝ (Fin n)))) :=
    (hgrad_cont.memLp_top_restrict_of_subset_isCompact hVc V.isOpen.measurableSet
      subset_closure).mono_exponent (by simp)
  have hweak_u : HasWeakFDerivOn volume V u (fun x ↦ innerSL ℝ (∇ u x)) := by
    have h1 : HasWeakFDerivOn volume V u (fderiv ℝ u) := by
      refine hasWeakFDerivOn_of_differentiableOn
        ((hu.continuousOn_fderiv_of_isOpen Omega.isOpen (by norm_num)).mono hVsub
          |>.locallyIntegrableOn V.isOpen.measurableSet) fun x hx ↦ ?_
      exact ((hu.differentiableOn (by norm_num)).differentiableAt
        (Omega.isOpen.mem_nhds (hVsub hx)))
    refine h1.congr_ae_deriv (Eventually.of_forall fun x ↦ ?_)
    ext y; simp [inner_gradient_left]
  have hweak_lp : HasWeakFDerivOn volume V (hmem_u.toLp u)
      (fun x ↦ innerSL ℝ (hmem_g.toLp (∇ u) x)) :=
    (hweak_u.congr_ae hmem_u.coeFn_toLp.symm).congr_ae_deriv
      (hmem_g.coeFn_toLp.symm.fun_comp (innerSL ℝ))
  let uV : W1p volume V 2 := W1p.mk (hmem_u.toLp u) (hmem_g.toLp (∇ u)) hweak_lp
  have huV_val : (W1p.value uV : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[
      volume.restrict (V : Set (EuclideanSpace ℝ (Fin n)))] u := by
    rw [show uV = W1p.mk (hmem_u.toLp u) (hmem_g.toLp (∇ u)) hweak_lp from rfl, W1p.value_mk]
    exact hmem_u.coeFn_toLp
  have huV_grad : (W1p.gradient uV : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) =ᵐ[
      volume.restrict (V : Set (EuclideanSpace ℝ (Fin n)))] ∇ u := by
    rw [show uV = W1p.mk (hmem_u.toLp u) (hmem_g.toLp (∇ u)) hweak_lp from rfl, W1p.gradient_mk]
    exact hmem_g.coeFn_toLp
  refine ⟨uV, huV_val, huV_grad, ?_⟩
  rw [isTruncAreaWeakSol_iff_forall_testFunction]
  intro φ
  have hcongr : ∫ x in (V : Set (EuclideanSpace ℝ (Fin n))),
      ⟪truncAreaGrad M (W1p.gradient uV x), ∇ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x⟫_ℝ =
      ∫ x in (V : Set (EuclideanSpace ℝ (Fin n))),
        ⟪truncAreaGrad M (∇ u x), ∇ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x⟫_ℝ := by
    refine integral_congr_ae ?_
    filter_upwards [huV_grad] with x hx
    rw [hx]
  rw [hcongr, integral_inner_truncAreaGrad_gradient_eq_neg_graphMeanCurvature
    (hu.mono hVsub) (fun x hx ↦ hgradM x (hVsub hx)) φ]
  have hzero : ∫ x in (V : Set (EuclideanSpace ℝ (Fin n))), graphMeanCurvature u x * φ x = 0 := by
    rw [setIntegral_congr_fun V.isOpen.measurableSet fun x hx ↦ by
      rw [hH x (hVsub hx), zero_mul]]
    simp
  rw [hzero, neg_zero]

/-- Conversely, a `C²` representative of a weak solution of `-div(truncAreaGrad M (∇ u)) = 0`
whose gradient stays bounded by `M` satisfies `graphMeanCurvature g x = 0` pointwise on `Ω`. -/
theorem graphMeanCurvature_eq_zero_of_isTruncAreaWeakSol {M : ℝ}
    {Omega : Opens (EuclideanSpace ℝ (Fin n))} {u : W1p volume Omega 2}
    (hu : IsTruncAreaWeakSol M u) {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg : ContDiffOn ℝ 2 g Omega)
    (hug : (W1p.value u : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict Omega] g)
    (hgradM : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ (Fin n))), ‖∇ g x‖ ≤ M) :
    ∀ x ∈ (Omega : Set (EuclideanSpace ℝ (Fin n))), graphMeanCurvature g x = 0 := by
  have hgrad_ae : (W1p.gradient u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) =ᵐ[
      volume.restrict Omega] ∇ g := by
    have hweak_g : HasWeakFDerivOn volume Omega g (fun x ↦ innerSL ℝ (∇ g x)) := by
      have h1 : HasWeakFDerivOn volume Omega g (fderiv ℝ g) :=
        hasWeakFDerivOn_of_differentiableOn
          ((hg.continuousOn_fderiv_of_isOpen Omega.isOpen (by norm_num)).locallyIntegrableOn
            Omega.isOpen.measurableSet) fun x hx ↦
          (hg.differentiableOn (by norm_num)).differentiableAt (Omega.isOpen.mem_nhds hx)
      exact h1.congr_ae_deriv (Eventually.of_forall fun x ↦ by ext y; simp [inner_gradient_left])
    have hfd_ae := ((W1p.hasWeakFDerivOn u).congr_ae hug).ae_eq hweak_g
    filter_upwards [hfd_ae] with x hx
    exact (toDual ℝ (EuclideanSpace ℝ (Fin n))).injective hx
  have hint_zero : ∀ φ : 𝓓(Omega, ℝ),
      ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin n))), graphMeanCurvature g x * φ x = 0 := by
    intro φ
    have h0 := (isTruncAreaWeakSol_iff_forall_testFunction M u).1 hu φ
    have hcongr : ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin n))),
        ⟪truncAreaGrad M (W1p.gradient u x), ∇ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x⟫_ℝ =
        ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin n))),
          ⟪truncAreaGrad M (∇ g x), ∇ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x⟫_ℝ := by
      refine integral_congr_ae ?_
      filter_upwards [hgrad_ae] with x hx
      rw [hx]
    rw [hcongr, integral_inner_truncAreaGrad_gradient_eq_neg_graphMeanCurvature hg hgradM φ,
      neg_eq_zero] at h0
    exact h0
  have hH_cont : ContinuousOn (graphMeanCurvature g) Omega := by
    have hfd1 : ContDiffOn ℝ 1 (fderiv ℝ g) Omega :=
      hg.fderiv_of_isOpen Omega.isOpen (m := 1) (by norm_num)
    have hgrad_cont : ContinuousOn (∇ g) Omega :=
      ((toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.contDiff.comp_contDiffOn hfd1).continuousOn
    have hfd2_cont : ContinuousOn (fderiv ℝ (fderiv ℝ g)) Omega :=
      hfd1.continuousOn_fderiv_of_isOpen Omega.isOpen le_rfl
    have harea_cont : ContinuousOn (fun x ↦ (graphAreaElement g x)⁻¹) Omega := by
      refine ContinuousOn.inv₀ ?_ fun x _ ↦ graphAreaElement_ne_zero g x
      rw [graphAreaElement_def g]
      exact (continuous_const.add (continuous_norm.pow 2)).sqrt.comp_continuousOn hgrad_cont
    have hinv_cont (i j : Fin n) :
        ContinuousOn (fun x ↦ invGraphMetricMatrix (∇ g x) i j) Omega := by
      have hinv : Continuous (fun p : EuclideanSpace ℝ (Fin n) ↦ invGraphMetricMatrix p i j) := by
        have heq : (fun p : EuclideanSpace ℝ (Fin n) ↦ invGraphMetricMatrix p i j) =
            fun p ↦ (if i = j then (1 : ℝ) else 0) - p i * p j / (1 + ‖p‖ ^ 2) := by
          ext p; exact invGraphMetricMatrix_apply p i j
        rw [heq]
        refine continuous_const.sub (Continuous.div ?_ ?_ fun p ↦ by positivity)
        · exact (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.mul
            (EuclideanSpace.proj (𝕜 := ℝ) j).continuous
        · exact continuous_const.add (continuous_norm.pow 2)
      exact hinv.comp_continuousOn hgrad_cont
    have hsum_cont : ContinuousOn
        (fun x ↦ (graphAreaElement g x)⁻¹ *
          ∑ i : Fin n, ∑ j : Fin n, invGraphMetricMatrix (∇ g x) i j *
            fderiv ℝ (fderiv ℝ g) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1))
        Omega := by
      refine harea_cont.mul (continuousOn_finsetSum _ fun i _ ↦
        continuousOn_finsetSum _ fun j _ ↦ (hinv_cont i j).mul ?_)
      exact (hfd2_cont.clm_apply continuousOn_const).clm_apply continuousOn_const
    exact hsum_cont.congr fun x hx ↦
      graphMeanCurvature_eq_sum (hg.contDiffAt (Omega.isOpen.mem_nhds hx))
  obtain ⟨c_cut, _, hcut⟩ :=
    exists_forall_contDiff_cutoff_closedBall (E := EuclideanSpace ℝ (Fin n))
  intro x hx
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hopen : IsOpen {y ∈ (Omega : Set (EuclideanSpace ℝ (Fin n))) |
        graphMeanCurvature g y < 0} :=
      hH_cont.isOpen_inter_preimage Omega.isOpen isOpen_Iio
    obtain ⟨ρ, hρ, hρ_sub⟩ := Metric.isOpen_iff.1 hopen x ⟨hx, hlt⟩
    obtain ⟨χ, hχ_cd, hχ_range, hχ_one, hχ_ts, _, _⟩ :=
      hcut x (by linarith : 0 ≤ ρ / 4) (by linarith : ρ / 4 < ρ / 2)
    have hχ_sub : tsupport χ ⊆ (Omega : Set (EuclideanSpace ℝ (Fin n))) :=
      hχ_ts.trans ((closedBall_subset_ball (half_lt_self hρ)).trans fun y hy ↦ (hρ_sub hy).1)
    have hχ_cpt : HasCompactSupport χ :=
      (isCompact_closedBall x (ρ / 2)).of_isClosed_subset (isClosed_tsupport χ) hχ_ts
    let φ : 𝓓(Omega, ℝ) := ⟨χ, hχ_cd, hχ_cpt, hχ_sub⟩
    have h0 := hint_zero φ
    have hneg : ∫ y in (Omega : Set (EuclideanSpace ℝ (Fin n))),
        graphMeanCurvature g y * χ y < 0 := by
      have hint : IntegrableOn (fun y ↦ graphMeanCurvature g y * χ y)
          (Omega : Set (EuclideanSpace ℝ (Fin n))) volume := by
        have hcont_prod : ContinuousOn (fun y ↦ graphMeanCurvature g y * χ y) (tsupport χ) :=
          (hH_cont.mono hχ_sub).mul hχ_cd.continuous.continuousOn
        have hint_ts := hcont_prod.integrableOn_compact (μ := volume) hχ_cpt
        have hsupp_sub : Function.support (fun y ↦ graphMeanCurvature g y * χ y) ⊆ tsupport χ :=
          (Function.support_mul_subset_right _ _).trans (subset_tsupport χ)
        exact ((integrableOn_iff_integrable_of_support_subset hsupp_sub).1 hint_ts).integrableOn
      have hle : ∀ y ∈ (Omega : Set (EuclideanSpace ℝ (Fin n))),
          graphMeanCurvature g y * χ y ≤ 0 := by
        intro y _
        by_cases hy : y ∈ tsupport χ
        · have hyH : graphMeanCurvature g y < 0 :=
            (hρ_sub ((closedBall_subset_ball (half_lt_self hρ)) (hχ_ts hy))).2
          exact mul_nonpos_of_nonpos_of_nonneg hyH.le (hχ_range (mem_range_self y)).1
        · rw [image_eq_zero_of_notMem_tsupport hy, mul_zero]
      have hsub_ball : ball x (ρ / 4) ⊆ (Omega : Set (EuclideanSpace ℝ (Fin n))) :=
        (ball_subset_ball (by linarith)).trans fun y hy ↦ (hρ_sub hy).1
      have hneg_ball :
          ∫ y in ball x (ρ / 4), graphMeanCurvature g y * χ y < 0 := by
        have hlt_ball : ∀ y ∈ ball x (ρ / 4), graphMeanCurvature g y * χ y < 0 := by
          intro y hy
          rw [hχ_one (ball_subset_closedBall hy), Pi.one_apply, mul_one]
          exact (hρ_sub (ball_subset_ball (by linarith) hy)).2
        have hpos_int : 0 < ∫ y in ball x (ρ / 4), -(graphMeanCurvature g y * χ y) := by
          refine (setIntegral_pos_iff_support_of_nonneg_ae ?_ (hint.mono_set hsub_ball).neg).2 ?_
          · filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
            simp only [Pi.zero_apply, Pi.neg_apply]
            linarith [hlt_ball y hy]
          · have hsub_supp : ball x (ρ / 4) ⊆
                Function.support (fun y ↦ -(graphMeanCurvature g y * χ y)) ∩ ball x (ρ / 4) :=
              fun y hy ↦ ⟨by rw [Function.mem_support]; exact neg_ne_zero.2 (hlt_ball y hy).ne, hy⟩
            exact lt_of_lt_of_le (measure_ball_pos volume x (by linarith)) (measure_mono hsub_supp)
        rw [integral_neg] at hpos_int
        linarith
      have hmono : ∫ y in (Omega : Set (EuclideanSpace ℝ (Fin n))),
            graphMeanCurvature g y * χ y ≤
          ∫ y in ball x (ρ / 4), graphMeanCurvature g y * χ y := by
        have hneg_le : ∫ y in ball x (ρ / 4), -(graphMeanCurvature g y * χ y) ≤
            ∫ y in (Omega : Set (EuclideanSpace ℝ (Fin n))), -(graphMeanCurvature g y * χ y) :=
          setIntegral_mono_set hint.neg (ae_restrict_of_forall_mem Omega.isOpen.measurableSet
            fun y hy ↦ by simp only [Pi.zero_apply]; linarith [hle y hy])
            (Eventually.of_forall hsub_ball)
        rw [integral_neg, integral_neg] at hneg_le
        linarith
      exact lt_of_le_of_lt hmono hneg_ball
    exact hneg.ne h0
  · have hopen : IsOpen {y ∈ (Omega : Set (EuclideanSpace ℝ (Fin n))) |
        0 < graphMeanCurvature g y} :=
      hH_cont.isOpen_inter_preimage Omega.isOpen isOpen_Ioi
    obtain ⟨ρ, hρ, hρ_sub⟩ := Metric.isOpen_iff.1 hopen x ⟨hx, hgt⟩
    obtain ⟨χ, hχ_cd, hχ_range, hχ_one, hχ_ts, _, _⟩ :=
      hcut x (by linarith : 0 ≤ ρ / 4) (by linarith : ρ / 4 < ρ / 2)
    have hχ_sub : tsupport χ ⊆ (Omega : Set (EuclideanSpace ℝ (Fin n))) :=
      hχ_ts.trans ((closedBall_subset_ball (half_lt_self hρ)).trans fun y hy ↦ (hρ_sub hy).1)
    have hχ_cpt : HasCompactSupport χ :=
      (isCompact_closedBall x (ρ / 2)).of_isClosed_subset (isClosed_tsupport χ) hχ_ts
    let φ : 𝓓(Omega, ℝ) := ⟨χ, hχ_cd, hχ_cpt, hχ_sub⟩
    have h0 := hint_zero φ
    have hpos_int : 0 < ∫ y in (Omega : Set (EuclideanSpace ℝ (Fin n))),
        graphMeanCurvature g y * χ y := by
      have hint : IntegrableOn (fun y ↦ graphMeanCurvature g y * χ y)
          (Omega : Set (EuclideanSpace ℝ (Fin n))) volume := by
        have hcont_prod : ContinuousOn (fun y ↦ graphMeanCurvature g y * χ y) (tsupport χ) :=
          (hH_cont.mono hχ_sub).mul hχ_cd.continuous.continuousOn
        have hint_ts := hcont_prod.integrableOn_compact (μ := volume) hχ_cpt
        have hsupp_sub : Function.support (fun y ↦ graphMeanCurvature g y * χ y) ⊆ tsupport χ :=
          (Function.support_mul_subset_right _ _).trans (subset_tsupport χ)
        exact ((integrableOn_iff_integrable_of_support_subset hsupp_sub).1 hint_ts).integrableOn
      have hge : ∀ y ∈ (Omega : Set (EuclideanSpace ℝ (Fin n))),
          0 ≤ graphMeanCurvature g y * χ y := by
        intro y _
        by_cases hy : y ∈ tsupport χ
        · have hyH : 0 < graphMeanCurvature g y :=
            (hρ_sub ((closedBall_subset_ball (half_lt_self hρ)) (hχ_ts hy))).2
          exact mul_nonneg hyH.le (hχ_range (mem_range_self y)).1
        · rw [image_eq_zero_of_notMem_tsupport hy, mul_zero]
      have hsub_ball : ball x (ρ / 4) ⊆ (Omega : Set (EuclideanSpace ℝ (Fin n))) :=
        (ball_subset_ball (by linarith)).trans fun y hy ↦ (hρ_sub hy).1
      have hpos_ball : 0 < ∫ y in ball x (ρ / 4), graphMeanCurvature g y * χ y := by
        have hgt_ball : ∀ y ∈ ball x (ρ / 4), 0 < graphMeanCurvature g y * χ y := by
          intro y hy
          rw [hχ_one (ball_subset_closedBall hy), Pi.one_apply, mul_one]
          exact (hρ_sub (ball_subset_ball (by linarith) hy)).2
        refine (setIntegral_pos_iff_support_of_nonneg_ae
          (ae_restrict_of_forall_mem measurableSet_ball fun y hy ↦ (hgt_ball y hy).le)
          (hint.mono_set hsub_ball)).2 ?_
        have hsub_supp : ball x (ρ / 4) ⊆
            Function.support (fun y ↦ graphMeanCurvature g y * χ y) ∩ ball x (ρ / 4) :=
          fun y hy ↦ ⟨by rw [Function.mem_support]; exact (hgt_ball y hy).ne', hy⟩
        exact lt_of_lt_of_le (measure_ball_pos volume x (by linarith)) (measure_mono hsub_supp)
      exact lt_of_lt_of_le hpos_ball
        (setIntegral_mono_set hint
          (ae_restrict_of_forall_mem Omega.isOpen.measurableSet hge)
          (Eventually.of_forall hsub_ball))
    exact hpos_int.ne' h0

end ClassicalBridge

/-! ### Test-function approximation and averaged-Hessian FTC bounds -/

section TestApproxAndFTC

variable {n : ℕ}

/-- Smooth test functions on `Ω` approximate any `L²(ℝⁿ)` function supported inside a compact
subset `K ⊆ Ω`. -/
theorem exists_testFunction_eLpNorm_sub_le_of_compactSupport
    {Omega : Opens (EuclideanSpace ℝ (Fin n))} {K : Set (EuclideanSpace ℝ (Fin n))}
    (hK : IsCompact K) (hKO : K ⊆ (Omega : Set (EuclideanSpace ℝ (Fin n))))
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : MemLp f 2 volume)
    (hsupp : ∀ x, x ∉ K → f x = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ χ : 𝓓(Omega, ℝ), eLpNorm (fun x ↦ f x - χ x) 2 volume ≤ ENNReal.ofReal ε := by
  obtain ⟨η, hη_cd, hη_range, hη_one, hη_cpt, hη_sub⟩ := hK.exists_contDiff_cutoff Omega.isOpen hKO
  obtain ⟨δ, hδ, hδO⟩ := hη_cpt.exists_cthickening_subset_open Omega.isOpen hη_sub
  have hε2 : ENNReal.ofReal (ε / 2) ≠ 0 := by
    rw [ne_eq, ENNReal.ofReal_eq_zero]; linarith
  obtain ⟨g, hgc, hfg, hg_cont, _⟩ :=
    hf.exists_hasCompactSupport_eLpNorm_sub_le_of_locallyCompactSpace (by simp) hε2
  let h : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ η x * g x
  have hh_cont : Continuous h := hη_cd.continuous.mul hg_cont
  have hh_ts : tsupport h ⊆ tsupport η := tsupport_mul_subset_left
  have hfh : eLpNorm (fun x ↦ f x - h x) 2 volume ≤ ENNReal.ofReal (ε / 2) := by
    refine le_trans ?_ hfg
    refine eLpNorm_mono_ae (hf.aestronglyMeasurable.sub hh_cont.aestronglyMeasurable)
      (Eventually.of_forall fun x ↦ ?_)
    have hη01 := hη_range (mem_range_self x)
    by_cases hxK : x ∈ K
    · have hηx : η x = 1 := interior_subset (hη_one hxK)
      rw [Real.norm_eq_abs, Real.norm_eq_abs]
      simp only [Pi.sub_apply, h, hηx, one_mul, le_rfl]
    · simp only [Pi.sub_apply, h, hsupp x hxK, zero_sub, norm_neg, Real.norm_eq_abs, abs_mul,
        abs_of_nonneg hη01.1]
      exact mul_le_of_le_one_left (abs_nonneg _) hη01.2
  have hvol_lt : volume (cthickening δ (tsupport η)) < ⊤ := hη_cpt.cthickening.measure_lt_top
  let Mvol : ℝ := √(volume.real (cthickening δ (tsupport η))) + 1
  have hMvol_pos : 0 < Mvol := by positivity
  let ε' : ℝ := (ε / 2) / Mvol
  have hε'_pos : 0 < ε' := div_pos (half_pos hε) hMvol_pos
  obtain ⟨χ, hχ_ts, hχ_dist⟩ :=
    hh_cont.exists_testFunction_dist_le hη_cpt hh_ts hδ hδO hε'_pos
  have hhχ : eLpNorm (fun x ↦ h x - χ x) 2 volume ≤ ENNReal.ofReal (ε / 2) := by
    have hzero_out : ∀ x, x ∉ cthickening δ (tsupport η) → h x - χ x = 0 := by
      intro x hx
      have h1 : h x = 0 := image_eq_zero_of_notMem_tsupport fun hmem ↦
        hx (self_subset_cthickening _ (hh_ts hmem))
      have h2 : (χ : EuclideanSpace ℝ (Fin n) → ℝ) x = 0 :=
        image_eq_zero_of_notMem_tsupport fun hmem ↦ hx (hχ_ts hmem)
      rw [h1, h2, sub_self]
    have hle_ind : ∀ x, ‖h x - χ x‖ ≤
        (cthickening δ (tsupport η)).indicator (fun _ ↦ ε') x := by
      intro x
      by_cases hx : x ∈ cthickening δ (tsupport η)
      · rw [indicator_of_mem hx, ← dist_eq_norm, dist_comm]
        exact hχ_dist x
      · rw [indicator_of_notMem hx, hzero_out x hx, norm_zero]
    have hmeas : AEStronglyMeasurable (fun x ↦ h x - χ x) volume :=
      (hh_cont.sub χ.continuous).aestronglyMeasurable
    have hcth_meas : MeasurableSet (cthickening δ (tsupport η)) :=
      isClosed_cthickening.measurableSet
    calc eLpNorm (fun x ↦ h x - χ x) 2 volume
        ≤ eLpNorm ((cthickening δ (tsupport η)).indicator (fun _ ↦ ε')) 2 volume :=
          eLpNorm_mono_ae hmeas (Eventually.of_forall fun x ↦ by
            rw [Real.norm_of_nonneg (indicator_nonneg (fun _ _ ↦ hε'_pos.le) x)]
            exact hle_ind x)
      _ = ENNReal.ofReal ε' * volume (cthickening δ (tsupport η)) ^ (1 / (2 : ℝ)) := by
          rw [eLpNorm_indicator_const hcth_meas.nullMeasurableSet (by simp) (by simp)]
          simp [Real.eNorm_eq_ofReal hε'_pos.le]
      _ ≤ ENNReal.ofReal (ε / 2) := by
          rw [← ENNReal.ofReal_toReal (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hvol_lt.ne),
            ← ENNReal.ofReal_mul hε'_pos.le]
          refine ENNReal.ofReal_le_ofReal ?_
          rw [← ENNReal.toReal_rpow, ← Real.sqrt_eq_rpow]
          have hleM : √(volume.real (cthickening δ (tsupport η))) ≤ Mvol := by
            dsimp only [Mvol]; linarith
          calc ε' * √(volume.real (cthickening δ (tsupport η)))
              ≤ ε' * Mvol := mul_le_mul_of_nonneg_left hleM hε'_pos.le
            _ = ε / 2 := div_mul_cancel₀ _ hMvol_pos.ne'
  refine ⟨χ, ?_⟩
  have hsplit : (fun x ↦ f x - χ x) = (fun x ↦ f x - h x) + (fun x ↦ h x - χ x) := by
    ext x; simp
  rw [hsplit]
  calc eLpNorm ((fun x ↦ f x - h x) + (fun x ↦ h x - χ x)) 2 volume
      ≤ eLpNorm (fun x ↦ f x - h x) 2 volume + eLpNorm (fun x ↦ h x - χ x) 2 volume :=
        eLpNorm_add_le (by norm_num)
    _ ≤ ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) := add_le_add hfh hhχ
    _ = ENNReal.ofReal ε := by rw [← ENNReal.ofReal_add (by linarith) (by linarith)]; ring_nf

/-- FTC identity for `truncAreaGrad M`: the inner product of `truncAreaGrad M q - truncAreaGrad M p`
against `w` equals the inner product of `q - p` against the averaged Hessian acting on `w`. -/
theorem inner_truncAreaGrad_sub_eq_inner_integral (M : ℝ)
    (p q w : EuclideanSpace ℝ (Fin n)) :
    ⟪truncAreaGrad M q - truncAreaGrad M p, w⟫_ℝ =
      ⟪q - p, ∫ s in (0 : ℝ)..1,
        Matrix.toEuclideanCLM (𝕜 := ℝ) (truncAreaHessMatrix M (p + s • (q - p))) w⟫_ℝ := by
  let v : EuclideanSpace ℝ (Fin n) := q - p
  let γ : ℝ → EuclideanSpace ℝ (Fin n) := fun s ↦ p + s • v
  let F : ℝ → ℝ := fun s ↦ ⟪truncAreaGrad M (γ s), w⟫_ℝ
  let f : ℝ → EuclideanSpace ℝ (Fin n) := fun s ↦
    Matrix.toEuclideanCLM (𝕜 := ℝ) (truncAreaHessMatrix M (γ s)) w
  have hγ (s : ℝ) : HasDerivAt γ v s := by
    simpa [γ] using ((hasDerivAt_id s).smul_const v).const_add p
  have hF (s : ℝ) : HasDerivAt F ⟪v, f s⟫_ℝ s := by
    have hcomp := (hasFDerivAt_truncAreaGrad M (γ s)).comp_hasDerivAt s (hγ s)
    have hin := (innerSL ℝ w).hasFDerivAt.comp_hasDerivAt s hcomp
    dsimp only [Function.comp_def] at hin
    have heq : (fun t ↦ innerSL ℝ w (truncAreaGrad M (γ t))) = F := by
      ext t; exact real_inner_comm _ w
    rw [heq] at hin
    convert hin using 1
    rw [innerSL_apply_apply]
    have hsym : ⟪w, Matrix.toEuclideanCLM (𝕜 := ℝ) (truncAreaHessMatrix M (γ s)) v⟫_ℝ =
        ⟪v, Matrix.toEuclideanCLM (𝕜 := ℝ) (truncAreaHessMatrix M (γ s)) w⟫_ℝ := by
      rw [PiLp.inner_apply, PiLp.inner_apply]
      have h1 : ∑ i : Fin n, (Matrix.toEuclideanCLM (𝕜 := ℝ) (truncAreaHessMatrix M (γ s)) v) i *
          w i = w.ofLp ⬝ᵥ (truncAreaHessMatrix M (γ s) *ᵥ v.ofLp) := by
        rw [dotProduct]; refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [mul_comm]; rfl
      have h2 : ∑ i : Fin n, (Matrix.toEuclideanCLM (𝕜 := ℝ) (truncAreaHessMatrix M (γ s)) w) i *
          v i = v.ofLp ⬝ᵥ (truncAreaHessMatrix M (γ s) *ᵥ w.ofLp) := by
        rw [dotProduct]; refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [mul_comm]; rfl
      simp only [RCLike.inner_apply, RCLike.conj_to_real]
      rw [h1, h2, truncAreaHessMatrix_dot_mulVec, truncAreaHessMatrix_dot_mulVec,
        real_inner_comm w v]
      ring
    exact hsym.symm
  have hf_cont : Continuous f := by
    have hcont_mat : Continuous (fun s ↦ PDE.matrixBilinearForm (truncAreaHessMatrix M (γ s))) :=
      (matrixBilinearForm_truncAreaHessMatrix_contDiff M).continuous.comp
        (continuous_const.add (continuous_id.smul continuous_const))
    have heq : f = fun s ↦ (toDual ℝ (EuclideanSpace ℝ (Fin n))).symm
        (PDE.matrixBilinearForm (truncAreaHessMatrix M (γ s)) w) := by
      ext s i
      have hinner : ∀ z : EuclideanSpace ℝ (Fin n), ⟪f s, z⟫_ℝ =
          PDE.matrixBilinearForm (truncAreaHessMatrix M (γ s)) w z := by
        intro z
        rw [PDE.matrixBilinearForm_apply, truncAreaHessMatrix_dot_mulVec, PiLp.inner_apply]
        simp only [RCLike.inner_apply, RCLike.conj_to_real]
        have hdot : ∑ k : Fin n, z k * (f s) k =
            z.ofLp ⬝ᵥ (truncAreaHessMatrix M (γ s) *ᵥ w.ofLp) := by
          rw [dotProduct]; refine Finset.sum_congr rfl fun k _ ↦ rfl
        rw [hdot, truncAreaHessMatrix_dot_mulVec, real_inner_comm z w]
        ring
      have hdual : f s = (toDual ℝ (EuclideanSpace ℝ (Fin n))).symm
          (PDE.matrixBilinearForm (truncAreaHessMatrix M (γ s)) w) := by
        apply (toDual ℝ (EuclideanSpace ℝ (Fin n))).injective
        ext z
        simp only [toDual_apply_apply, LinearIsometryEquiv.apply_symm_apply]
        exact hinner z
      rw [hdual]
    rw [heq]
    exact (toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.continuous.comp
      (hcont_mat.clm_apply continuous_const)
  have hint_f : IntervalIntegrable f volume 0 1 := hf_cont.intervalIntegrable 0 1
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := F) (f' := fun s ↦ ⟪v, f s⟫_ℝ)
    (fun s _ ↦ hF s) ((innerSL ℝ v).continuous.comp hf_cont |>.intervalIntegrable 0 1)
  have hcomm : (innerSL ℝ v) (∫ s in (0 : ℝ)..1, f s) = ∫ s in (0 : ℝ)..1, (innerSL ℝ v) (f s) :=
    ((innerSL ℝ v).intervalIntegral_comp_comm hint_f).symm
  have hFdiff : F 1 - F 0 = ⟪truncAreaGrad M q - truncAreaGrad M p, w⟫_ℝ := by
    simp only [F, γ, v, one_smul, zero_smul, add_zero, add_sub_cancel, inner_sub_left]
  rw [← hFdiff, ← hftc]
  simpa [innerSL_apply_apply] using hcomm.symm

/-- Norm bound comparing the averaged Hessian vector to the pointwise Hessian vector, using the
global Lipschitz constant `L` of `p ↦ matrixBilinearForm (truncAreaHessMatrix M p)`. -/
theorem norm_integral_hess_sub_le (M : ℝ) {L : ℝ≥0}
    (hL : LipschitzWith L
      (fun p : EuclideanSpace ℝ (Fin n) ↦ PDE.matrixBilinearForm (truncAreaHessMatrix M p)))
    (p q w : EuclideanSpace ℝ (Fin n)) :
    ‖(∫ s in (0 : ℝ)..1,
        Matrix.toEuclideanCLM (𝕜 := ℝ) (truncAreaHessMatrix M (p + s • (q - p))) w) -
      Matrix.toEuclideanCLM (𝕜 := ℝ) (truncAreaHessMatrix M p) w‖ ≤
      (L : ℝ) * ‖q - p‖ * ‖w‖ := by
  let g : ℝ → EuclideanSpace ℝ (Fin n) := fun s ↦
    Matrix.toEuclideanCLM (𝕜 := ℝ) (truncAreaHessMatrix M (p + s • (q - p))) w -
      Matrix.toEuclideanCLM (𝕜 := ℝ) (truncAreaHessMatrix M p) w
  have hsub : (∫ s in (0 : ℝ)..1,
      Matrix.toEuclideanCLM (𝕜 := ℝ) (truncAreaHessMatrix M (p + s • (q - p))) w) -
      Matrix.toEuclideanCLM (𝕜 := ℝ) (truncAreaHessMatrix M p) w =
      ∫ s in (0 : ℝ)..1, g s := by
    have hconst : Matrix.toEuclideanCLM (𝕜 := ℝ) (truncAreaHessMatrix M p) w =
        ∫ _ in (0 : ℝ)..1, Matrix.toEuclideanCLM (𝕜 := ℝ) (truncAreaHessMatrix M p) w := by
      simp
    rw [hconst, ← intervalIntegral.integral_sub]
    · have hcont : Continuous (fun s : ℝ ↦
          Matrix.toEuclideanCLM (𝕜 := ℝ) (truncAreaHessMatrix M (p + s • (q - p))) w) := by
        have hcd := hasFDerivAt_truncAreaGrad (n := n) M
        have hc : Continuous (fun y : EuclideanSpace ℝ (Fin n) ↦
            fderiv ℝ (truncAreaGrad M) y w) :=
          (((truncAreaGrad_contDiff M).of_le (by simp)).continuous_fderiv one_ne_zero).clm_apply
            continuous_const
        have hc' : Continuous (fun y : EuclideanSpace ℝ (Fin n) ↦
            Matrix.toEuclideanCLM (𝕜 := ℝ) (truncAreaHessMatrix M y) w) :=
          hc.congr fun y ↦ by rw [(hcd y).fderiv]
        exact hc'.comp (continuous_const.add (continuous_id.smul continuous_const))
      exact hcont.intervalIntegrable 0 1
    · exact intervalIntegrable_const
  rw [hsub]
  have hpt : ∀ s ∈ uIoc (0 : ℝ) 1, ‖g s‖ ≤ (L : ℝ) * ‖q - p‖ * ‖w‖ := by
    intro s hs
    rw [uIoc_of_le zero_le_one] at hs
    have hnorm_le : ‖g s‖ ≤
        ‖PDE.matrixBilinearForm (truncAreaHessMatrix M (p + s • (q - p))) -
          PDE.matrixBilinearForm (truncAreaHessMatrix M p)‖ * ‖w‖ := by
      refine norm_le_of_forall_abs_inner_le (by positivity) fun z ↦ ?_
      have hinner_eq : ⟪z, g s⟫_ℝ =
          (PDE.matrixBilinearForm (truncAreaHessMatrix M (p + s • (q - p))) -
            PDE.matrixBilinearForm (truncAreaHessMatrix M p)) z w := by
        simp only [g, inner_sub_right, sub_apply, PDE.matrixBilinearForm_apply]
        have hdot (y : EuclideanSpace ℝ (Fin n)) :
            ⟪z, Matrix.toEuclideanCLM (𝕜 := ℝ) (truncAreaHessMatrix M y) w⟫_ℝ =
            z.ofLp ⬝ᵥ (truncAreaHessMatrix M y *ᵥ w.ofLp) := by
          rw [PiLp.inner_apply, dotProduct]
          simp only [RCLike.inner_apply, RCLike.conj_to_real]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [mul_comm]; rfl
        rw [hdot, hdot]
      rw [real_inner_comm, hinner_eq]
      have h1 := ContinuousLinearMap.le_opNorm₂
        (PDE.matrixBilinearForm (truncAreaHessMatrix M (p + s • (q - p))) -
          PDE.matrixBilinearForm (truncAreaHessMatrix M p)) z w
      rw [Real.norm_eq_abs] at h1
      have h2 : ‖PDE.matrixBilinearForm (truncAreaHessMatrix M (p + s • (q - p))) -
            PDE.matrixBilinearForm (truncAreaHessMatrix M p)‖ * ‖z‖ * ‖w‖ =
          ‖PDE.matrixBilinearForm (truncAreaHessMatrix M (p + s • (q - p))) -
            PDE.matrixBilinearForm (truncAreaHessMatrix M p)‖ * ‖w‖ * ‖z‖ := by ring
      linarith
    have hlip := hL.dist_le_mul (p + s • (q - p)) p
    rw [dist_eq_norm, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg hs.1.le] at hlip
    have hs_le : s * ‖q - p‖ ≤ ‖q - p‖ := mul_le_of_le_one_left (norm_nonneg _) hs.2
    calc ‖g s‖ ≤ ‖PDE.matrixBilinearForm (truncAreaHessMatrix M (p + s • (q - p))) -
            PDE.matrixBilinearForm (truncAreaHessMatrix M p)‖ * ‖w‖ := hnorm_le
      _ ≤ ((L : ℝ) * (s * ‖q - p‖)) * ‖w‖ := mul_le_mul_of_nonneg_right hlip (norm_nonneg w)
      _ ≤ ((L : ℝ) * ‖q - p‖) * ‖w‖ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs_le L.coe_nonneg) (norm_nonneg w)
  calc ‖∫ s in (0 : ℝ)..1, g s‖ ≤ ((L : ℝ) * ‖q - p‖ * ‖w‖) * |(1 : ℝ) - 0| :=
        intervalIntegral.norm_integral_le_of_norm_le_const hpt
    _ = (L : ℝ) * ‖q - p‖ * ‖w‖ := by simp

end TestApproxAndFTC

/-! ### Uniform `L²` difference-quotient bound on concentric balls -/

section DifferenceQuotientBound

/-- **Uniform `L²` difference-quotient bound for `∇ u` on concentric balls.**
For any weak solution `u` of `-div(truncAreaGrad M (∇ u)) = 0` on `B(x₀, r)` and any coordinate
direction `e_k`, the `L²(B(x₀, 3 r / 4))` norm of the difference quotient
`t⁻¹ • (∇ u (x + t e_k) - ∇ u x)` is uniformly bounded for `0 < |t| < r / 32` by
`C₀ / (truncEllipticityConst M * r) * ‖∇ u‖_{L²(B(x₀, r))}`. -/
theorem exists_dq_gradient_l2_bound_on_ball {n : ℕ} :
    ∃ C0 : ℝ, 0 < C0 ∧ ∀ (M : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) {r : ℝ}, 0 < r →
      ∀ (u : W1p volume ⟨ball x₀ r, isOpen_ball⟩ 2), IsTruncAreaWeakSol M u →
      ∀ k : Fin n, ∀ t : ℝ, t ≠ 0 → |t| < r / 32 →
        ∫ x in ball x₀ (3 * r / 4),
          ‖t⁻¹ • (W1p.gradient u (x + t • EuclideanSpace.basisFun (Fin n) ℝ k) -
            W1p.gradient u x)‖ ^ 2 ≤
          (C0 / (truncEllipticityConst M * r) * ‖W1p.gradient u‖) ^ 2 := by
  obtain ⟨c_cut, hc_cut0, hcut⟩ :=
    exists_forall_contDiff_cutoff_closedBall (E := EuclideanSpace ℝ (Fin n))
  let C0 : ℝ := 16 * (c_cut + 1)
  refine ⟨C0, by positivity, ?_⟩
  intro M x₀ r hr u hu k t ht htsmall
  let Omega : Opens (EuclideanSpace ℝ (Fin n)) := ⟨ball x₀ r, isOpen_ball⟩
  let B₁ : Opens (EuclideanSpace ℝ (Fin n)) := ⟨ball x₀ (3 * r / 4), isOpen_ball⟩
  let U₁ : Opens (EuclideanSpace ℝ (Fin n)) := ⟨ball x₀ (15 * r / 16), isOpen_ball⟩
  have hB1U1 : B₁ ≤ U₁ := ball_subset_ball (by linarith)
  have hU1O : U₁ ≤ Omega := ball_subset_ball (by linarith)
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  let ek : EuclideanSpace ℝ (Fin n) := b k
  have hek_norm : ‖ek‖ = 1 := (EuclideanSpace.basisFun (Fin n) ℝ).orthonormal.1 k
  have hlam_pos : 0 < truncEllipticityConst M := truncEllipticityConst_pos M
  obtain ⟨ψ, hψ_cd, hψ_range, hψ_one, hψ_ts, hψ_grad, _⟩ :=
    hcut x₀ (by linarith : 0 ≤ 3 * r / 4) (by linarith : 3 * r / 4 < 7 * r / 8)
  have hψ_grad_le : ∀ x, ‖∇ ψ x‖ ≤ 8 * (c_cut + 1) / r := fun x ↦ by
    have h1 := hψ_grad x
    rw [show (7 * r / 8 - 3 * r / 4 : ℝ) = r / 8 by ring] at h1
    rw [div_div_eq_mul_div] at h1
    refine h1.trans (div_le_div_of_nonneg_right ?_ hr.le)
    linarith
  have hψ_cpt : HasCompactSupport ψ :=
    (isCompact_closedBall x₀ (7 * r / 8)).of_isClosed_subset (isClosed_tsupport ψ) hψ_ts
  have hψ_tsU1 : tsupport ψ ⊆ (U₁ : Set (EuclideanSpace ℝ (Fin n))) :=
    hψ_ts.trans (closedBall_subset_ball (by linarith))
  have hU1_map : MapsTo (· + t • ek) (U₁ : Set (EuclideanSpace ℝ (Fin n)))
      (Omega : Set (EuclideanSpace ℝ (Fin n))) := by
    intro x hx
    change dist (x + t • ek) x₀ < r
    calc dist (x + t • ek) x₀ ≤ dist (x + t • ek) x + dist x x₀ := dist_triangle _ _ _
      _ = |t| + dist x x₀ := by
          rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, hek_norm, mul_one]
      _ < r / 32 + 15 * r / 16 := add_lt_add htsmall hx
      _ < r := by linarith
  let w_t : W1p volume U₁ 2 := W1p.differenceQuotient hU1O ek t hU1_map u
  let Mψ : ℝ := max 1 (8 * (c_cut + 1) / r)
  have hMψ0 : 0 ≤ Mψ := le_trans zero_le_one (le_max_left _ _)
  have hψM : ∀ x ∈ (U₁ : Set (EuclideanSpace ℝ (Fin n))), |ψ x| ≤ Mψ := fun x _ ↦ by
    have hr01 := hψ_range (mem_range_self x)
    rw [abs_of_nonneg hr01.1]
    exact hr01.2.trans (le_max_left _ _)
  have hgradM : ∀ x ∈ (U₁ : Set (EuclideanSpace ℝ (Fin n))), ‖∇ ψ x‖ ≤ Mψ := fun x _ ↦
    (hψ_grad_le x).trans (le_max_right _ _)
  let z_t : W1p volume U₁ 2 := W1p.contDiffSMul ψ hψ_cd hMψ0 hψM hgradM w_t
  let q_t : W1p volume U₁ 2 := W1p.contDiffSMul ψ hψ_cd hMψ0 hψM hgradM z_t
  have hq_mem : q_t ∈ w1p0Submodule volume U₁ 2 :=
    W1p.contDiffSMul_mem_w1p0Submodule_of_hasCompactSupport (by simp)
      hψ_cd hMψ0 hψM hgradM hψ_cpt hψ_tsU1 z_t
  let q_top : W1p volume (⊤ : Opens (EuclideanSpace ℝ (Fin n))) 2 :=
    (W1p0.extendByZeroL (le_top : U₁ ≤ ⊤) ⟨q_t, hq_mem⟩ : W1p volume ⊤ 2)
  let dq_top : W1p volume (⊤ : Opens (EuclideanSpace ℝ (Fin n))) 2 :=
    W1p.differenceQuotient le_rfl ek (-t) (mapsTo_univ _ _) q_top
  let v_t : W1p volume Omega 2 := W1p.restrictL (le_top : Omega ≤ ⊤) dq_top
  have hq_top_val : (W1p.value q_top : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume]
      (U₁ : Set (EuclideanSpace ℝ (Fin n))).indicator (W1p.value q_t) := by
    have h := coeFn_extendByZeroLpₗᵢ ℝ U₁.isOpen.measurableSet.nullMeasurableSet
      (subset_univ _) (W1p.value q_t)
    rw [show q_top = (W1p0.extendByZeroL (le_top : U₁ ≤ ⊤) ⟨q_t, hq_mem⟩ : W1p volume ⊤ 2) from rfl,
      W1p0.value_extendByZeroL]
    simpa only [Opens.coe_top, Measure.restrict_univ] using h
  have hq_top_grad :
      (W1p.gradient q_top : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) =ᵐ[volume]
      (U₁ : Set (EuclideanSpace ℝ (Fin n))).indicator (W1p.gradient q_t) := by
    have h := coeFn_extendByZeroLpₗᵢ ℝ U₁.isOpen.measurableSet.nullMeasurableSet
      (subset_univ _) (W1p.gradient q_t)
    rw [show q_top = (W1p0.extendByZeroL (le_top : U₁ ≤ ⊤) ⟨q_t, hq_mem⟩ : W1p volume ⊤ 2) from rfl,
      W1p0.gradient_extendByZeroL]
    simpa only [Opens.coe_top, Measure.restrict_univ] using h
  have hq_t_val : (W1p.value q_t : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[
      volume.restrict (U₁ : Set (EuclideanSpace ℝ (Fin n)))]
      fun x ↦ ψ x ^ 2 * W1p.value w_t x := by
    filter_upwards [W1p.value_contDiffSMul_ae hψ_cd hMψ0 hψM hgradM z_t,
      W1p.value_contDiffSMul_ae hψ_cd hMψ0 hψM hgradM w_t] with x h1 h2
    rw [h1, h2]; ring
  have hq_t_grad :
      (W1p.gradient q_t : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) =ᵐ[
        volume.restrict (U₁ : Set (EuclideanSpace ℝ (Fin n)))]
      fun x ↦ ψ x ^ 2 • W1p.gradient w_t x + (2 * ψ x * W1p.value w_t x) • ∇ ψ x := by
    filter_upwards [W1p.gradient_contDiffSMul_ae hψ_cd hMψ0 hψM hgradM z_t,
      W1p.gradient_contDiffSMul_ae hψ_cd hMψ0 hψM hgradM w_t,
      W1p.value_contDiffSMul_ae hψ_cd hMψ0 hψM hgradM w_t] with x h1 h2 h3
    rw [h1, h2, h3]
    simp only [smul_eq_mul, smul_add, smul_smul]
    rw [sq, add_assoc, ← add_smul]
    congr 2
    ring
  have hv_mem : v_t ∈ w1p0Submodule volume Omega 2 := by
    refine W1p.mem_w1p0Submodule_of_isCompact (by simp)
      (isCompact_closedBall x₀ (15 * r / 16)) (closedBall_subset_ball (by linarith)) ?_
    have htop_val : (W1p.value dq_top : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume]
        fun x ↦ (-t)⁻¹ * (W1p.value q_top (x + (-t) • ek) - W1p.value q_top x) := by
      simpa only [Opens.coe_top, Measure.restrict_univ] using
        W1p.value_differenceQuotient_ae (mu := volume) (p := 2) le_rfl ek (-t)
          (mapsTo_univ _ _) q_top
    have hq_zero_out : ∀ᵐ x ∂volume, x ∉ closedBall x₀ (7 * r / 8) →
        W1p.value q_top x = 0 := by
      have hq_u1 : ∀ᵐ x ∂volume, x ∈ (U₁ : Set (EuclideanSpace ℝ (Fin n))) →
          W1p.value q_t x = ψ x ^ 2 * W1p.value w_t x :=
        (ae_restrict_iff' U₁.isOpen.measurableSet).1 hq_t_val
      filter_upwards [hq_top_val, hq_u1] with x h1 h2 hx
      rw [h1]
      by_cases hxU : x ∈ (U₁ : Set (EuclideanSpace ℝ (Fin n)))
      · rw [indicator_of_mem hxU, h2 hxU,
          image_eq_zero_of_notMem_tsupport fun hm ↦ hx (hψ_ts hm)]
        simp
      · rw [indicator_of_notMem hxU]
    have hq_shift :=
      (measurePreserving_add_right volume ((-t) • ek)).quasiMeasurePreserving.tendsto_ae.eventually
        hq_zero_out
    filter_upwards [W1p.value_restrictL_ae (le_top : Omega ≤ ⊤) dq_top,
      ae_restrict_of_ae htop_val, ae_restrict_of_ae hq_zero_out,
      ae_restrict_of_ae hq_shift] with x h1 h2 h3 h4 hx
    rw [h1, h2]
    have hx1 : x ∉ closedBall x₀ (7 * r / 8) := fun hm ↦
      hx (closedBall_subset_closedBall (by linarith) hm)
    have hx2 : x + (-t) • ek ∉ closedBall x₀ (7 * r / 8) := by
      intro hm
      apply hx
      change dist x x₀ ≤ 15 * r / 16
      have htri : dist x x₀ ≤ dist x (x + (-t) • ek) + dist (x + (-t) • ek) x₀ :=
        dist_triangle _ _ _
      have hdist : dist x (x + (-t) • ek) = |t| := by
        rw [dist_eq_norm, sub_add_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs,
          abs_neg, hek_norm, mul_one]
      have hm' : dist (x + (-t) • ek) x₀ ≤ 7 * r / 8 := hm
      linarith
    rw [h3 hx1, h4 hx2, sub_self, mul_zero]
  have htest : ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin n))),
      ⟪truncAreaGrad M (W1p.gradient u x), W1p.gradient v_t x⟫_ℝ = 0 := hu ⟨v_t, hv_mem⟩
  let Aext : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    (Omega : Set (EuclideanSpace ℝ (Fin n))).indicator
      (fun x ↦ truncAreaGrad M (W1p.gradient u x))
  have hAext_mem : MemLp Aext 2 volume :=
    (memLp_indicator_iff_restrict Omega.isOpen.measurableSet.nullMeasurableSet).2
      (memLp_truncAreaGrad_gradient M u)
  have hq_top_grad_mem : MemLp
      (W1p.gradient q_top : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) 2 volume := by
    simpa only [Opens.coe_top, Measure.restrict_univ] using Lp.memLp (W1p.gradient q_top)
  have hshift_ibp :
      ∫ x in (U₁ : Set (EuclideanSpace ℝ (Fin n))),
        ⟪t⁻¹ • (truncAreaGrad M (W1p.gradient u (x + t • ek)) -
            truncAreaGrad M (W1p.gradient u x)), W1p.gradient q_t x⟫_ℝ = 0 := by
    have h1 : ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin n))),
        ⟪truncAreaGrad M (W1p.gradient u x), W1p.gradient v_t x⟫_ℝ =
        (-t)⁻¹ * ((∫ x, ⟪Aext x, W1p.gradient q_top (x + (-t) • ek)⟫_ℝ) -
          (∫ x, ⟪Aext x, W1p.gradient q_top x⟫_ℝ)) := by
      have htop_g :
          (W1p.gradient dq_top : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) =ᵐ[volume]
          fun x ↦ (-t)⁻¹ • (W1p.gradient q_top (x + (-t) • ek) - W1p.gradient q_top x) := by
        simpa only [Opens.coe_top, Measure.restrict_univ] using
          W1p.gradient_differenceQuotient_ae (mu := volume) (p := 2) le_rfl ek (-t)
            (mapsTo_univ _ _) q_top
      have hrew : ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin n))),
          ⟪truncAreaGrad M (W1p.gradient u x), W1p.gradient v_t x⟫_ℝ =
          ∫ x, ⟪Aext x, (-t)⁻¹ • (W1p.gradient q_top (x + (-t) • ek) -
            W1p.gradient q_top x)⟫_ℝ := by
        rw [← integral_indicator Omega.isOpen.measurableSet]
        refine integral_congr_ae ?_
        filter_upwards [(ae_restrict_iff' Omega.isOpen.measurableSet).1
          (W1p.gradient_restrictL_ae (le_top : Omega ≤ ⊤) dq_top), htop_g] with x hres hg
        by_cases hxO : x ∈ (Omega : Set (EuclideanSpace ℝ (Fin n)))
        · dsimp only [v_t]
          simp only [Aext, indicator_of_mem hxO, hres hxO, hg]
        · simp only [Aext, indicator_of_notMem hxO, inner_zero_left]
      rw [hrew]
      simp_rw [inner_smul_right, inner_sub_right]
      rw [integral_const_mul, integral_sub]
      · exact integrable_inner_of_memLp hAext_mem
          (hq_top_grad_mem.comp_measurePreserving (measurePreserving_add_right volume ((-t) • ek)))
      · exact integrable_inner_of_memLp hAext_mem hq_top_grad_mem
    have htrans_int : ∫ x, ⟪Aext x, W1p.gradient q_top (x + (-t) • ek)⟫_ℝ =
        ∫ x, ⟪Aext (x + t • ek), W1p.gradient q_top x⟫_ℝ := by
      have h := integral_add_right_eq_self (μ := volume)
        (fun x ↦ ⟪Aext x, W1p.gradient q_top (x + (-t) • ek)⟫_ℝ) (t • ek)
      rw [← h]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      dsimp only
      rw [add_assoc, ← add_smul, add_neg_cancel, zero_smul, add_zero]
    have hA_trans : MemLp (fun x ↦ Aext (x + t • ek)) 2 volume :=
      hAext_mem.comp_measurePreserving (measurePreserving_add_right volume (t • ek))
    rw [htrans_int, ← integral_sub (integrable_inner_of_memLp hA_trans hq_top_grad_mem)
      (integrable_inner_of_memLp hAext_mem hq_top_grad_mem)] at h1
    rw [h1, inv_neg, neg_mul, neg_eq_zero, mul_eq_zero] at htest
    have hzero_all : ∫ x, (⟪Aext (x + t • ek), W1p.gradient q_top x⟫_ℝ -
        ⟪Aext x, W1p.gradient q_top x⟫_ℝ) = 0 :=
      htest.resolve_left (inv_ne_zero ht)
    have hrew2 : ∫ x in (U₁ : Set (EuclideanSpace ℝ (Fin n))),
        ⟪t⁻¹ • (truncAreaGrad M (W1p.gradient u (x + t • ek)) -
            truncAreaGrad M (W1p.gradient u x)), W1p.gradient q_t x⟫_ℝ =
        t⁻¹ * ∫ x, (⟪Aext (x + t • ek), W1p.gradient q_top x⟫_ℝ -
          ⟪Aext x, W1p.gradient q_top x⟫_ℝ) := by
      rw [← integral_const_mul, ← integral_indicator U₁.isOpen.measurableSet]
      refine integral_congr_ae ?_
      filter_upwards [hq_top_grad] with x hqg
      by_cases hxU : x ∈ (U₁ : Set (EuclideanSpace ℝ (Fin n)))
      · rw [indicator_of_mem hxU, hqg, indicator_of_mem hxU]
        have hxO : x ∈ (Omega : Set (EuclideanSpace ℝ (Fin n))) := hU1O hxU
        have hxOt : x + t • ek ∈ (Omega : Set (EuclideanSpace ℝ (Fin n))) := hU1_map hxU
        simp only [Aext, indicator_of_mem hxO, indicator_of_mem hxOt,
          inner_smul_left, inner_sub_left, conj_trivial]
      · rw [indicator_of_notMem hxU, hqg, indicator_of_notMem hxU]
        simp
    rw [hrew2, hzero_all, mul_zero]
  let Δ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun x ↦ t⁻¹ • (W1p.gradient u (x + t • ek) - W1p.gradient u x)
  let δu : EuclideanSpace ℝ (Fin n) → ℝ :=
    fun x ↦ t⁻¹ * (W1p.value u (x + t • ek) - W1p.value u x)
  have hΔ_mem : MemLp Δ 2 (volume.restrict (U₁ : Set (EuclideanSpace ℝ (Fin n)))) :=
    (Lp.memLp (W1p.gradient w_t)).ae_eq (W1p.gradient_differenceQuotient_ae hU1O ek t hU1_map u)
  have hδu_mem : MemLp δu 2 (volume.restrict (U₁ : Set (EuclideanSpace ℝ (Fin n)))) :=
    (Lp.memLp (W1p.value w_t)).ae_eq (W1p.value_differenceQuotient_ae hU1O ek t hU1_map u)
  have hA_mem : MemLp (fun x ↦ t⁻¹ • (truncAreaGrad M (W1p.gradient u (x + t • ek)) -
      truncAreaGrad M (W1p.gradient u x))) 2
      (volume.restrict (U₁ : Set (EuclideanSpace ℝ (Fin n)))) := by
    refine hΔ_mem.of_le_mul (c := 1) ?_ ?_
    · have hcont : Continuous (truncAreaGrad (n := n) M) := (truncAreaGrad_contDiff M).continuous
      have hm1 : AEStronglyMeasurable (fun x ↦ W1p.gradient u (x + t • ek))
          (volume.restrict (U₁ : Set (EuclideanSpace ℝ (Fin n)))) :=
        (Lp.memLp (W1p.gradient (W1p.translate hU1_map u))).aestronglyMeasurable.congr
          (W1p.gradient_translate_ae hU1_map u)
      have hm2 : AEStronglyMeasurable (fun x ↦ W1p.gradient u x)
          (volume.restrict (U₁ : Set (EuclideanSpace ℝ (Fin n)))) :=
        (Lp.memLp (W1p.gradient (W1p.restrictL hU1O u))).aestronglyMeasurable.congr
          (W1p.gradient_restrictL_ae hU1O u)
      exact ((hcont.comp_aestronglyMeasurable hm1).sub
        (hcont.comp_aestronglyMeasurable hm2)).const_smul t⁻¹
    · filter_upwards with x
      rw [one_mul, norm_smul, norm_smul]
      exact mul_le_mul_of_nonneg_left (truncAreaGrad_lipschitz M _ _) (norm_nonneg _)
  have hpt_cacc : ∀ᵐ x ∂volume.restrict (U₁ : Set (EuclideanSpace ℝ (Fin n))),
      (truncEllipticityConst M / 2) * (ψ x ^ 2 * ‖Δ x‖ ^ 2) -
        (2 / truncEllipticityConst M) * (‖∇ ψ x‖ ^ 2 * δu x ^ 2) ≤
      ⟪t⁻¹ • (truncAreaGrad M (W1p.gradient u (x + t • ek)) -
          truncAreaGrad M (W1p.gradient u x)), W1p.gradient q_t x⟫_ℝ := by
    filter_upwards [hq_t_grad, W1p.gradient_differenceQuotient_ae hU1O ek t hU1_map u,
      W1p.value_differenceQuotient_ae hU1O ek t hU1_map u] with x hqg hwg hwv
    have hwg' : W1p.gradient w_t x = Δ x := hwg
    have hwv' : W1p.value w_t x = δu x := hwv
    rw [hqg, hwg', hwv', inner_add_right, inner_smul_right (y := Δ x),
      inner_smul_right (y := ∇ ψ x)]
    have hmono : truncEllipticityConst M * ‖Δ x‖ ^ 2 ≤
        ⟪t⁻¹ • (truncAreaGrad M (W1p.gradient u (x + t • ek)) -
          truncAreaGrad M (W1p.gradient u x)), Δ x⟫_ℝ := by
      have hm := truncAreaGrad_strong_monotone M (W1p.gradient u (x + t • ek)) (W1p.gradient u x)
      rw [inner_smul_left, inner_smul_right, conj_trivial, norm_smul, mul_pow,
        Real.norm_eq_abs, sq_abs]
      have hinv2 : 0 ≤ (t⁻¹) ^ 2 := sq_nonneg t⁻¹
      calc truncEllipticityConst M *
              ((t⁻¹) ^ 2 * ‖W1p.gradient u (x + t • ek) - W1p.gradient u x‖ ^ 2)
          = (t⁻¹) ^ 2 * (truncEllipticityConst M *
              ‖W1p.gradient u (x + t • ek) - W1p.gradient u x‖ ^ 2) := by ring
        _ ≤ (t⁻¹) ^ 2 * ⟪truncAreaGrad M (W1p.gradient u (x + t • ek)) -
              truncAreaGrad M (W1p.gradient u x),
              W1p.gradient u (x + t • ek) - W1p.gradient u x⟫_ℝ :=
            mul_le_mul_of_nonneg_left hm hinv2
        _ = t⁻¹ * (t⁻¹ * ⟪truncAreaGrad M (W1p.gradient u (x + t • ek)) -
              truncAreaGrad M (W1p.gradient u x),
              W1p.gradient u (x + t • ek) - W1p.gradient u x⟫_ℝ) := by ring
    have hterm1 : truncEllipticityConst M * (ψ x ^ 2 * ‖Δ x‖ ^ 2) ≤
        ψ x ^ 2 * ⟪t⁻¹ • (truncAreaGrad M (W1p.gradient u (x + t • ek)) -
          truncAreaGrad M (W1p.gradient u x)), Δ x⟫_ℝ := by
      have := mul_le_mul_of_nonneg_left hmono (sq_nonneg (ψ x))
      linarith
    have hlip_x : ‖t⁻¹ • (truncAreaGrad M (W1p.gradient u (x + t • ek)) -
        truncAreaGrad M (W1p.gradient u x))‖ ≤ ‖Δ x‖ := by
      rw [norm_smul, norm_smul]
      exact mul_le_mul_of_nonneg_left (truncAreaGrad_lipschitz M _ _) (norm_nonneg _)
    have hcs : |2 * ψ x * δu x * ⟪t⁻¹ • (truncAreaGrad M (W1p.gradient u (x + t • ek)) -
        truncAreaGrad M (W1p.gradient u x)), ∇ ψ x⟫_ℝ| ≤
        2 * (|ψ x| * ‖Δ x‖) * (‖∇ ψ x‖ * |δu x|) := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      have h1 := abs_real_inner_le_norm
        (t⁻¹ • (truncAreaGrad M (W1p.gradient u (x + t • ek)) -
          truncAreaGrad M (W1p.gradient u x))) (∇ ψ x)
      have h2 : |⟪t⁻¹ • (truncAreaGrad M (W1p.gradient u (x + t • ek)) -
          truncAreaGrad M (W1p.gradient u x)), ∇ ψ x⟫_ℝ| ≤ ‖Δ x‖ * ‖∇ ψ x‖ :=
        h1.trans (mul_le_mul_of_nonneg_right hlip_x (norm_nonneg _))
      have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 2 * |ψ x| * |δu x|)
      linarith
    have hyoung : 2 * (|ψ x| * ‖Δ x‖) * (‖∇ ψ x‖ * |δu x|) ≤
        (truncEllipticityConst M / 2) * (ψ x ^ 2 * ‖Δ x‖ ^ 2) +
        (2 / truncEllipticityConst M) * (‖∇ ψ x‖ ^ 2 * δu x ^ 2) := by
      have hsq : 0 ≤ (√(truncEllipticityConst M / 2) * (|ψ x| * ‖Δ x‖) -
          √(2 / truncEllipticityConst M) * (‖∇ ψ x‖ * |δu x|)) ^ 2 := sq_nonneg _
      have hprod : √(truncEllipticityConst M / 2) * √(2 / truncEllipticityConst M) = 1 := by
        rw [← Real.sqrt_mul (by positivity)]
        have : truncEllipticityConst M / 2 * (2 / truncEllipticityConst M) = 1 := by
          field_simp [hlam_pos.ne']
        rw [this, Real.sqrt_one]
      have hs1 : √(truncEllipticityConst M / 2) ^ 2 = truncEllipticityConst M / 2 :=
        Real.sq_sqrt (by positivity)
      have hs2 : √(2 / truncEllipticityConst M) ^ 2 = 2 / truncEllipticityConst M :=
        Real.sq_sqrt (by positivity)
      have h_exp : (√(truncEllipticityConst M / 2) * (|ψ x| * ‖Δ x‖) -
          √(2 / truncEllipticityConst M) * (‖∇ ψ x‖ * |δu x|)) ^ 2 =
          (truncEllipticityConst M / 2) * (ψ x ^ 2 * ‖Δ x‖ ^ 2) +
          (2 / truncEllipticityConst M) * (‖∇ ψ x‖ ^ 2 * δu x ^ 2) -
          2 * (|ψ x| * ‖Δ x‖) * (‖∇ ψ x‖ * |δu x|) := by
        have ha1 : (|ψ x| * ‖Δ x‖) ^ 2 = ψ x ^ 2 * ‖Δ x‖ ^ 2 := by rw [mul_pow, sq_abs]
        have ha2 : (‖∇ ψ x‖ * |δu x|) ^ 2 = ‖∇ ψ x‖ ^ 2 * δu x ^ 2 := by rw [mul_pow, sq_abs]
        calc _ = √(truncEllipticityConst M / 2) ^ 2 * (|ψ x| * ‖Δ x‖) ^ 2 +
              √(2 / truncEllipticityConst M) ^ 2 * (‖∇ ψ x‖ * |δu x|) ^ 2 -
              2 * (√(truncEllipticityConst M / 2) * √(2 / truncEllipticityConst M)) *
                (|ψ x| * ‖Δ x‖) * (‖∇ ψ x‖ * |δu x|) := by ring
          _ = _ := by rw [hs1, hs2, hprod, ha1, ha2]; ring
      linarith
    have hterm2 : -(2 * (|ψ x| * ‖Δ x‖) * (‖∇ ψ x‖ * |δu x|)) ≤
        2 * ψ x * δu x * ⟪t⁻¹ • (truncAreaGrad M (W1p.gradient u (x + t • ek)) -
          truncAreaGrad M (W1p.gradient u x)), ∇ ψ x⟫_ℝ := by
      linarith [neg_abs_le (2 * ψ x * δu x *
        ⟪t⁻¹ • (truncAreaGrad M (W1p.gradient u (x + t • ek)) -
          truncAreaGrad M (W1p.gradient u x)), ∇ ψ x⟫_ℝ)]
    linarith
  have hint1 : Integrable (fun x ↦ ψ x ^ 2 * ‖Δ x‖ ^ 2)
      (volume.restrict (U₁ : Set (EuclideanSpace ℝ (Fin n)))) :=
    hΔ_mem.norm.integrable_sq.bdd_mul (hψ_cd.continuous.pow 2).aestronglyMeasurable (c := 1)
      (Eventually.of_forall fun x ↦ by
        have hr01 := hψ_range (mem_range_self x)
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact pow_le_one₀ hr01.1 hr01.2)
  have hint2 : Integrable (fun x ↦ ‖∇ ψ x‖ ^ 2 * δu x ^ 2)
      (volume.restrict (U₁ : Set (EuclideanSpace ℝ (Fin n)))) := by
    have hgrad_cont : Continuous (fun x ↦ ‖∇ ψ x‖ ^ 2) :=
      (((toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.continuous.comp
        ((hψ_cd.of_le (by simp)).continuous_fderiv one_ne_zero)).norm).pow 2
    exact (hδu_mem.integrable_sq.congr (Eventually.of_forall fun x ↦ by simp)).bdd_mul
      hgrad_cont.aestronglyMeasurable (c := (8 * (c_cut + 1) / r) ^ 2)
      (Eventually.of_forall fun x ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (norm_nonneg _) (hψ_grad_le x) 2)
  have hint_rhs : Integrable (fun x ↦ ⟪t⁻¹ • (truncAreaGrad M (W1p.gradient u (x + t • ek)) -
      truncAreaGrad M (W1p.gradient u x)), W1p.gradient q_t x⟫_ℝ)
      (volume.restrict (U₁ : Set (EuclideanSpace ℝ (Fin n)))) :=
    integrable_inner_of_memLp hA_mem (Lp.memLp (W1p.gradient q_t))
  have hint_ineq := integral_mono_ae ((hint1.const_mul _).sub (hint2.const_mul _)) hint_rhs hpt_cacc
  dsimp only [Pi.sub_apply] at hint_ineq
  rw [integral_sub (hint1.const_mul _) (hint2.const_mul _), integral_const_mul,
    integral_const_mul, hshift_ibp] at hint_ineq
  have hlhs : ∫ x in (B₁ : Set (EuclideanSpace ℝ (Fin n))), ‖Δ x‖ ^ 2 ≤
      ∫ x in (U₁ : Set (EuclideanSpace ℝ (Fin n))), ψ x ^ 2 * ‖Δ x‖ ^ 2 := by
    have hsub : (B₁ : Set (EuclideanSpace ℝ (Fin n))) ⊆
        (U₁ : Set (EuclideanSpace ℝ (Fin n))) := hB1U1
    calc ∫ x in (B₁ : Set (EuclideanSpace ℝ (Fin n))), ‖Δ x‖ ^ 2
        = ∫ x in (B₁ : Set (EuclideanSpace ℝ (Fin n))), ψ x ^ 2 * ‖Δ x‖ ^ 2 := by
          refine setIntegral_congr_fun B₁.isOpen.measurableSet fun x hx ↦ ?_
          have h1 := hψ_one (ball_subset_closedBall hx)
          rw [Pi.one_apply] at h1; rw [h1]; ring
      _ ≤ ∫ x in (U₁ : Set (EuclideanSpace ℝ (Fin n))), ψ x ^ 2 * ‖Δ x‖ ^ 2 :=
          setIntegral_mono_set hint1
            (Eventually.of_forall fun x ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _))
            (Eventually.of_forall hsub)
  have hrhs_ball : ∫ x in (U₁ : Set (EuclideanSpace ℝ (Fin n))), ‖∇ ψ x‖ ^ 2 * δu x ^ 2 ≤
      (8 * (c_cut + 1) / r) ^ 2 * ∫ x in closedBall x₀ (7 * r / 8), δu x ^ 2 := by
    have hsubK : closedBall x₀ (7 * r / 8) ⊆ (U₁ : Set (EuclideanSpace ℝ (Fin n))) :=
      closedBall_subset_ball (by linarith)
    have hstep : ∫ x in (U₁ : Set (EuclideanSpace ℝ (Fin n))), ‖∇ ψ x‖ ^ 2 * δu x ^ 2 =
        ∫ x in closedBall x₀ (7 * r / 8), ‖∇ ψ x‖ ^ 2 * δu x ^ 2 := by
      symm
      rw [← inter_eq_right.2 hsubK, ← setIntegral_indicator measurableSet_closedBall]
      refine setIntegral_congr_fun U₁.isOpen.measurableSet fun x _ ↦ ?_
      by_cases hxK : x ∈ closedBall x₀ (7 * r / 8)
      · rw [indicator_of_mem hxK]
      · rw [indicator_of_notMem hxK,
          gradient_of_notMem_tsupport fun hm ↦ hxK (hψ_ts hm), norm_zero, zero_pow two_ne_zero,
          zero_mul]
    rw [hstep, ← integral_const_mul]
    refine integral_mono (hint2.mono_measure (Measure.restrict_mono hsubK le_rfl))
      ((hδu_mem.integrable_sq.mono_measure (Measure.restrict_mono hsubK le_rfl)).congr
        (Eventually.of_forall fun x ↦ by simp) |>.const_mul _) fun x ↦ ?_
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (norm_nonneg _) (hψ_grad_le x) 2) (sq_nonneg _)
  have hδu_le : ∫ x in closedBall x₀ (7 * r / 8), δu x ^ 2 ≤ ‖W1p.gradient u‖ ^ 2 := by
    have hseg : ∀ x ∈ closedBall x₀ (7 * r / 8), ∀ s ∈ Icc (0 : ℝ) 1,
        x + s • t • ek ∈ (Omega : Set (EuclideanSpace ℝ (Fin n))) := by
      intro x hx s hs
      change dist (x + s • t • ek) x₀ < r
      have htri : dist (x + s • t • ek) x₀ ≤ dist (x + s • t • ek) x + dist x x₀ :=
        dist_triangle _ _ _
      have hd : dist (x + s • t • ek) x = s * |t| := by
        rw [dist_eq_norm, add_sub_cancel_left, norm_smul, norm_smul, Real.norm_eq_abs,
          Real.norm_eq_abs, abs_of_nonneg hs.1, hek_norm, mul_one]
      have hx' : dist x x₀ ≤ 7 * r / 8 := hx
      have hst : s * |t| ≤ |t| := mul_le_of_le_one_left (abs_nonneg t) hs.2
      linarith
    have hlp := W1p.eLpNorm_inv_mul_value_comp_add_smul_sub_le (by simp) u ek t
      (isCompact_closedBall x₀ (7 * r / 8)) subset_rfl hseg
    have hinner_le :
        eLpNorm (fun x ↦ ⟪ek, W1p.gradient u x⟫_ℝ) 2
          (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin n)))) ≤
        eLpNorm (W1p.gradient u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) 2
          (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin n)))) := by
      refine eLpNorm_mono_ae
        (aestronglyMeasurable_const.inner (Lp.aestronglyMeasurable _))
        (Eventually.of_forall fun x ↦ ?_)
      rw [Real.norm_eq_abs]
      simpa [hek_norm] using abs_real_inner_le_norm ek (W1p.gradient u x)
    have hcomb := hlp.trans hinner_le
    have htoReal := ENNReal.toReal_mono (Lp.eLpNorm_ne_top (W1p.gradient u)) hcomb
    have hsq_le := pow_le_pow_left₀ ENNReal.toReal_nonneg htoReal 2
    have hlhs_eq : ((eLpNorm δu 2 (volume.restrict (closedBall x₀ (7 * r / 8)))).toReal) ^ 2 =
        ∫ x in closedBall x₀ (7 * r / 8), δu x ^ 2 := by
      have hmemK : MemLp δu 2 (volume.restrict (closedBall x₀ (7 * r / 8))) :=
        hδu_mem.mono_measure (Measure.restrict_mono (closedBall_subset_ball (by linarith)) le_rfl)
      have h1 := hmemK.norm_toLp_sq
      rw [Lp.norm_def, eLpNorm_congr_ae hmemK.coeFn_toLp] at h1
      simpa [Real.norm_eq_abs, sq_abs] using h1
    have hrhs_eq :
        ((eLpNorm (W1p.gradient u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) 2
          (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin n))))).toReal) ^ 2 =
        ‖W1p.gradient u‖ ^ 2 := by
      rw [Lp.norm_def]
    rw [← hlhs_eq, ← hrhs_eq]
    exact hsq_le
  have hfinal :
      (truncEllipticityConst M / 2) *
          ∫ x in (B₁ : Set (EuclideanSpace ℝ (Fin n))), ‖Δ x‖ ^ 2 ≤
      (2 / truncEllipticityConst M) * ((8 * (c_cut + 1) / r) ^ 2 * ‖W1p.gradient u‖ ^ 2) := by
    have h1 :
        (truncEllipticityConst M / 2) *
            ∫ x in (B₁ : Set (EuclideanSpace ℝ (Fin n))), ‖Δ x‖ ^ 2 ≤
        (truncEllipticityConst M / 2) *
            ∫ x in (U₁ : Set (EuclideanSpace ℝ (Fin n))), ψ x ^ 2 * ‖Δ x‖ ^ 2 :=
      mul_le_mul_of_nonneg_left hlhs (by positivity)
    have h2 :
        (2 / truncEllipticityConst M) *
            ∫ x in (U₁ : Set (EuclideanSpace ℝ (Fin n))), ‖∇ ψ x‖ ^ 2 * δu x ^ 2 ≤
        (2 / truncEllipticityConst M) * ((8 * (c_cut + 1) / r) ^ 2 * ‖W1p.gradient u‖ ^ 2) :=
      mul_le_mul_of_nonneg_left
        (hrhs_ball.trans (mul_le_mul_of_nonneg_left hδu_le (sq_nonneg _))) (by positivity)
    linarith
  have hdiv : ∫ x in (B₁ : Set (EuclideanSpace ℝ (Fin n))), ‖Δ x‖ ^ 2 ≤
      (4 / truncEllipticityConst M ^ 2) * ((8 * (c_cut + 1) / r) ^ 2 * ‖W1p.gradient u‖ ^ 2) := by
    have h2 : 0 < truncEllipticityConst M / 2 := half_pos hlam_pos
    have hmul := (le_div_iff₀' h2).2 hfinal
    refine hmul.trans_eq ?_
    field_simp [hlam_pos.ne']
    ring
  refine hdiv.trans_eq ?_
  dsimp only [C0]
  field_simp [hlam_pos.ne', hr.ne']
  ring

end DifferenceQuotientBound

end TauCeti

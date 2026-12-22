/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Riemannian.ClosedEigenbasis
public import PaperLib.Geometry.Riemannian.DirichletBuckling
public import Mathlib.Analysis.InnerProductSpace.l2Space

import PaperLib.Geometry.Riemannian.OrientationCoverEigenbasis
import Mathlib.Geometry.Manifold.Metrizable
import Mathlib.Geometry.Manifold.SmoothApprox
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
import TauCeti.Analysis.InnerProductSpace.Schmidt
import TauCeti.Analysis.InnerProductSpace.Variational.Spectrum
import TauCeti.Geometry.Manifold.Riemannian.DivergenceTheorem.Basic
import TauCeti.Geometry.Manifold.Riemannian.DivergenceTheorem.Boundary
import TauCeti.Geometry.Manifold.Riemannian.DivergenceTheorem.Boundary.Chart
import TauCeti.Geometry.Manifold.Riemannian.DivergenceTheorem.Weak
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.Order.Northcott.Enumeration

/-!
# Rellich Compactness, Poincaré Coercivity, and Dirichlet Eigenbases on Open Domains

This module develops the Dirichlet Laplace–Beltrami spectral theory on nonempty open subsets
`Ω : Opens M` of smooth Riemannian manifolds `(M, g)`: restricted `L²(Ω)` embedding
`SobolevH10.toLpRestrict`, Rellich–Kondrachov compactness (`SobolevH10.isCompactOperator_toLp`
and `SobolevH10.isCompactOperator_toLpRestrict`), Poincaré coercivity on proper domains of
connected closed manifolds (`exists_poincare_of_measure_compl_pos`,
`exists_poincare_of_closure_ne_univ`), and orthonormal Dirichlet eigenbases
(`exists_hilbertBasis_dirichlet_of_isCompactOperator`, `exists_hilbertBasis_dirichlet`,
`dirichletEigenvalue_eq_of_hilbertBasis`) under standard Lean axioms.

## References

* Yuval Zelig, Shai Dekel, *Numerical Methods For PDEs Over Manifolds Using Spectral Physics
  Informed Neural Networks*, arXiv:2302.05322 (2023) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Bundle Filter Function MeasureTheory Metric Module Set TauCeti TopologicalSpace
open LinearMap (BilinForm)
open scoped ContDiff ENNReal InnerProductSpace Manifold Real Topology

namespace TauCeti.Manifold

/-! ### Section 1: Restricted `L²(Ω)` Embedding and Density for `SobolevH10` -/

section RestrictedLp

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

variable (I) in
private def restrictLpCLM (Ω : Opens M) :
    Lp ℝ 2 (riemannianVolume I M) →L[ℝ] Lp ℝ 2 ((riemannianVolume I M).restrict (Ω : Set M)) :=
  Lp.LpToLpOfMeasureLeSMul (c := 1) ENNReal.one_ne_top
    (by simpa using Measure.restrict_le_self)

namespace SobolevH10

variable (I) in
/-- Canonical continuous linear restriction `SobolevH10 I Ω →L[ℝ] L²(Ω, dV_g|_Ω)`. -/
def toLpRestrict (Ω : Opens M) :
    SobolevH10 I Ω →L[ℝ] Lp ℝ 2 ((riemannianVolume I M).restrict (Ω : Set M)) :=
  (restrictLpCLM I Ω).comp (toLp (I := I) (Ω := Ω))

/-- Definitional expansion of `SobolevH10.toLpRestrict`. -/
theorem toLpRestrict_def (Ω : Opens M) :
    toLpRestrict I Ω =
      (Lp.LpToLpOfMeasureLeSMul (E := ℝ) (p := 2) (c := 1) ENNReal.one_ne_top
        (by simpa using Measure.restrict_le_self)).comp (toLp (I := I) (Ω := Ω)) := by rfl

theorem toLpRestrict_ofSmoothCompact_ae_eq {Ω : Opens M} (u : SmoothCompactSupport I Ω) :
    toLpRestrict I Ω (ofSmoothCompact u) =ᵐ[(riemannianVolume I M).restrict (Ω : Set M)]
      (u : M → ℝ) := by
  have h1 := Lp.coeFn_LpToLpOfMeasureLeSMul (E := ℝ) (p := 2) (c := 1) ENNReal.one_ne_top
    (by simpa using Measure.restrict_le_self (μ := riemannianVolume I M) (s := (Ω : Set M)))
    (toLp (ofSmoothCompact u))
  have h2 := ae_restrict_of_ae (s := (Ω : Set M)) (toLp_ofSmoothCompact_ae_eq u)
  exact h1.trans h2

@[simp]
theorem inner_toLpRestrict {Ω : Opens M} (w₁ w₂ : SobolevH10 I Ω) :
    ⟪toLpRestrict I Ω w₁, toLpRestrict I Ω w₂⟫_ℝ = ⟪toLp w₁, toLp w₂⟫_ℝ := by
  refine induction_on w₁ (isClosed_eq (by fun_prop) (by fun_prop)) fun u₁ ↦ ?_
  refine induction_on w₂ (isClosed_eq (by fun_prop) (by fun_prop)) fun u₂ ↦ ?_
  rw [inner_toLp_ofSmoothCompact, massBilinForm_apply, L2.inner_def]
  have h1 : ∫ x in (Ω : Set M),
        inner ℝ (toLpRestrict I Ω (ofSmoothCompact u₁) x)
          (toLpRestrict I Ω (ofSmoothCompact u₂) x) ∂riemannianVolume I M =
      ∫ x in (Ω : Set M), u₁ x * u₂ x ∂riemannianVolume I M := by
    refine integral_congr_ae ?_
    filter_upwards [toLpRestrict_ofSmoothCompact_ae_eq u₁,
      toLpRestrict_ofSmoothCompact_ae_eq u₂] with x hx1 hx2
    rw [hx1, hx2, RCLike.inner_apply, conj_trivial, mul_comm]
  rw [h1]
  refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ ?_
  simp [u₁.eq_zero_of_notMem hx]

@[simp]
theorem norm_toLpRestrict {Ω : Opens M} (w : SobolevH10 I Ω) :
    ‖toLpRestrict I Ω w‖ = ‖toLp w‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
    ← real_inner_self_eq_norm_sq, inner_toLpRestrict]

theorem toLpRestrict_injective [I.Boundaryless] [IsManifold I ∞ M] [T2Space M]
    [SigmaCompactSpace M] [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    {Ω : Opens M} :
    Function.Injective (toLpRestrict I Ω) := by
  rw [injective_iff_map_eq_zero]
  intro w hw
  have h0 : ‖toLp w‖ = 0 := by rw [← norm_toLpRestrict, hw, norm_zero]
  exact toLp_injective ((norm_eq_zero.mp h0).trans (map_zero toLp).symm)

/-- The image of `SobolevH10.toLpRestrict` is dense in
`Lp ℝ 2 ((riemannianVolume I M).restrict Ω)`. -/
theorem denseRange_toLpRestrict [T2Space M] [SigmaCompactSpace M] [IsManifold I ∞ M]
    (Ω : Opens M) :
    DenseRange (toLpRestrict I Ω) := by
  have _ : MetrizableSpace M := Manifold.metrizableSpace I M
  have _ : LocallyCompactSpace H := I.locallyCompactSpace
  have _ : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  let μ := riemannianVolume I M
  let μΩ := μ.restrict (Ω : Set M)
  have _ : μ.Regular := Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure μ
  have hsf_dense : DenseRange ((↑) : Lp.simpleFunc ℝ 2 μΩ → Lp ℝ 2 μΩ) :=
    Lp.simpleFunc.denseRange ENNReal.ofNat_ne_top
  rw [Metric.denseRange_iff]
  intro v ε hε
  obtain ⟨s, hs⟩ := Metric.denseRange_iff.mp hsf_dense v (ε / 2) (half_pos hε)
  have hsf_approx : ∀ (f : Lp.simpleFunc ℝ 2 μΩ) (δ : ℝ), 0 < δ →
      ∃ u : SmoothCompactSupport I Ω,
        ‖toLpRestrict I Ω (ofSmoothCompact u) - (f : Lp ℝ 2 μΩ)‖ < δ := by
    refine Lp.simpleFunc.induction (P := fun g : Lp.simpleFunc ℝ 2 μΩ ↦ ∀ δ > 0,
      ∃ u : SmoothCompactSupport I Ω,
        ‖toLpRestrict I Ω (ofSmoothCompact u) - (g : Lp ℝ 2 μΩ)‖ < δ)
      ENNReal.ofNat_ne_top ?_ ?_
    · intro c t ht hμt δ hδ
      let t' : Set M := t ∩ (Ω : Set M)
      have ht'_meas : MeasurableSet t' := ht.inter Ω.isOpen.measurableSet
      have hμt' : μ t' < (∞ : ℝ≥0∞) := by simpa only [μΩ, Measure.restrict_apply ht] using hμt
      have hind_eq : (indicatorConstLp 2 ht hμt.ne c : Lp ℝ 2 μΩ) =
          (restrictLpCLM I Ω) (indicatorConstLp 2 ht'_meas hμt'.ne c) := by
        apply Lp.ext
        have h1 : ⇑(indicatorConstLp 2 ht hμt.ne c) =ᵐ[μΩ] t.indicator (fun _ ↦ c) :=
          indicatorConstLp_coeFn
        have h2 := Lp.coeFn_LpToLpOfMeasureLeSMul (E := ℝ) (p := 2) (c := 1) ENNReal.one_ne_top
          (by simpa using Measure.restrict_le_self (μ := μ) (s := (Ω : Set M)))
          (indicatorConstLp 2 ht'_meas hμt'.ne c)
        have h3 := ae_restrict_of_ae (s := (Ω : Set M))
          (indicatorConstLp_coeFn :
            ⇑(indicatorConstLp 2 ht'_meas hμt'.ne c) =ᵐ[μ] t'.indicator (fun _ ↦ c))
        filter_upwards [h1, h2, h3, ae_restrict_mem Ω.isOpen.measurableSet] with x hx1 hx2 hx3 hxΩ
        dsimp only [restrictLpCLM]
        rw [hx1, hx2, hx3]
        by_cases hxt : x ∈ t <;> simp [t', hxt, hxΩ]
      let δ₂ : ℝ := δ / 2
      have hδ₂ : 0 < δ₂ := half_pos hδ
      let δ₃ : ℝ := δ₂ / 3
      have hδ₃ : 0 < δ₃ := by positivity
      obtain ⟨η, ηpos, hη⟩ := exists_eLpNorm_indicator_le (E := ℝ) (μ := μ) (p := 2)
        ENNReal.ofNat_ne_top c (ENNReal.ofReal_pos.mpr hδ₃).ne'
      obtain ⟨K, hKt', hK_comp, hK_closed, hdiff⟩ :=
        ht'_meas.exists_isCompact_isClosed_sdiff_lt hμt'.ne (ENNReal.coe_pos.mpr ηpos).ne'
      have hK_sub_Ω : K ⊆ (Ω : Set M) := hKt'.trans inter_subset_right
      have hμK : μ K < (∞ : ℝ≥0∞) := (measure_mono hKt').trans_lt hμt'
      obtain ⟨L₁, hL₁_comp, hKL₁, hL₁Ω⟩ := exists_compact_between hK_comp Ω.isOpen hK_sub_Ω
      obtain ⟨L₂, hL₂_comp, hL₁L₂, hL₂Ω⟩ := exists_compact_between hL₁_comp Ω.isOpen hL₁Ω
      obtain ⟨g, g_cont, hg_eLp, _, g_supp, _⟩ :=
        exists_continuous_eLpNorm_sub_le_of_closed (E := ℝ) (μ := μ) (p := 2)
          ENNReal.ofNat_ne_top hK_closed isOpen_interior hKL₁ hμK.ne c
          (ENNReal.ofReal_pos.mpr hδ₃).ne'
      have hμL₂ : μ L₂ < (∞ : ℝ≥0∞) := hL₂_comp.measure_lt_top
      let θ : ℝ := δ₃ / (Real.sqrt (μ L₂).toReal + 1)
      have hθ_pos : 0 < θ := div_pos hδ₃ (by positivity)
      have hS_closed : IsClosed (interior L₂)ᶜ := isOpen_interior.isClosed_compl
      have hU_open : IsOpen (L₁ᶜ) := hL₁_comp.isClosed.isOpen_compl
      have hSU : (interior L₂)ᶜ ⊆ L₁ᶜ := compl_subset_compl.mpr hL₁L₂
      have hgU : ContMDiffOn I 𝓘(ℝ) ∞ g L₁ᶜ := by
        refine (contMDiffOn_const (c := (0 : ℝ))).congr fun x hx ↦ ?_
        have hx_not_supp : x ∉ Function.support g := fun hmem ↦
          hx (interior_subset (g_supp hmem))
        exact Function.notMem_support.mp hx_not_supp
      obtain ⟨h, hh_approx, hh_eqOn, _⟩ :=
        g_cont.exists_contMDiff_approx_and_eqOn I (⊤ : ℕ∞) continuous_const (fun _ ↦ hθ_pos)
          hS_closed (hU_open.mem_nhdsSet.mpr hSU) hgU
      have hh_supp_sub : Function.support h ⊆ L₂ := by
        intro x hx
        by_contra hxL₂
        have hx_not_int : x ∈ (interior L₂)ᶜ := fun hmem ↦ hxL₂ (interior_subset hmem)
        have hxg : h x = g x := hh_eqOn hx_not_int
        have hxg0 : g x = 0 := Function.notMem_support.mp fun hmem ↦
          hxL₂ (interior_subset (hL₁L₂ (interior_subset (g_supp hmem))))
        exact hx (hxg.trans hxg0)
      have hh_tsupp_sub : _root_.tsupport (h : M → ℝ) ⊆ (Ω : Set M) :=
        (closure_minimal hh_supp_sub hL₂_comp.isClosed).trans hL₂Ω
      have hh_comp : HasCompactSupport (h : M → ℝ) :=
        HasCompactSupport.of_support_subset_isCompact hL₂_comp hh_supp_sub
      let u : SmoothCompactSupport I Ω := SmoothCompactSupport.mk h hh_comp hh_tsupp_sub
      have heLp_hg : eLpNorm ((h : M → ℝ) - g) 2 μ ≤ ENNReal.ofReal δ₃ := by
        have hpw : ∀ x, ‖((h : M → ℝ) - g) x‖ ≤ ‖L₂.indicator (fun _ ↦ θ) x‖ := fun x ↦ by
          by_cases hxL₂ : x ∈ L₂
          · rw [indicator_of_mem hxL₂, Real.norm_of_nonneg hθ_pos.le]
            exact (by simpa [Real.dist_eq, Pi.sub_apply] using (hh_approx x).le)
          · have hx_not_int : x ∈ (interior L₂)ᶜ := fun hmem ↦ hxL₂ (interior_subset hmem)
            rw [indicator_of_notMem hxL₂, Pi.sub_apply, hh_eqOn hx_not_int, sub_self, norm_zero]
        have h1 : eLpNorm ((h : M → ℝ) - g) 2 μ ≤
            eLpNorm (L₂.indicator (fun _ ↦ θ)) 2 μ :=
          eLpNorm_mono (h.contMDiff.continuous.sub g_cont).aestronglyMeasurable hpw
        have h2 : eLpNorm (L₂.indicator (fun _ ↦ θ)) 2 μ ≤
            ENNReal.ofReal θ * μ L₂ ^ (1 / 2 : ℝ) := by
          have hraw := eLpNorm_indicator_const_le (s := L₂) (c := θ) (p := 2) (μ := μ)
            hL₂_comp.measurableSet.nullMeasurableSet
          have hnorm_θ : ‖θ‖ₑ = ENNReal.ofReal θ := by
            rw [← ofReal_norm, Real.norm_of_nonneg hθ_pos.le]
          simpa [hnorm_θ] using hraw
        refine h1.trans (h2.trans ?_)
        have hpow : μ L₂ ^ (1 / 2 : ℝ) = ENNReal.ofReal ((μ L₂).toReal ^ (1 / 2 : ℝ)) := by
          rw [← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2),
            ENNReal.ofReal_toReal hμL₂.ne]
        rw [hpow, ← ENNReal.ofReal_mul hθ_pos.le]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [← Real.sqrt_eq_rpow]
        calc θ * Real.sqrt (μ L₂).toReal
            ≤ θ * (Real.sqrt (μ L₂).toReal + 1) :=
                mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) hθ_pos.le
          _ = δ₃ := by dsimp [θ]; field_simp
      have heLp_Kt : eLpNorm (K.indicator (fun _ ↦ c) - t'.indicator (fun _ ↦ c)) 2 μ ≤
          ENNReal.ofReal δ₃ := by
        rw [← eLpNorm_neg, neg_sub, ← indicator_sdiff hKt']
        exact hη _ hdiff.le (ht'_meas.diff hK_closed.measurableSet).nullMeasurableSet
      have heLp_tot : eLpNorm ((h : M → ℝ) - t'.indicator (fun _ ↦ c)) 2 μ ≤
          ENNReal.ofReal δ₂ := by
        have hdecomp : (h : M → ℝ) - t'.indicator (fun _ ↦ c) =
            ((h : M → ℝ) - g) + ((g - K.indicator (fun _ ↦ c)) +
              (K.indicator (fun _ ↦ c) - t'.indicator (fun _ ↦ c))) := by ext x; simp
        calc eLpNorm ((h : M → ℝ) - t'.indicator (fun _ ↦ c)) 2 μ
            ≤ eLpNorm ((h : M → ℝ) - g) 2 μ + eLpNorm ((g - K.indicator (fun _ ↦ c)) +
                (K.indicator (fun _ ↦ c) - t'.indicator (fun _ ↦ c))) 2 μ := by
                rw [hdecomp]; exact eLpNorm_add_le one_le_two
          _ ≤ eLpNorm ((h : M → ℝ) - g) 2 μ + (eLpNorm (g - K.indicator (fun _ ↦ c)) 2 μ +
                eLpNorm (K.indicator (fun _ ↦ c) - t'.indicator (fun _ ↦ c)) 2 μ) :=
                add_le_add le_rfl (eLpNorm_add_le one_le_two)
          _ ≤ ENNReal.ofReal δ₃ + (ENNReal.ofReal δ₃ + ENNReal.ofReal δ₃) :=
                add_le_add heLp_hg (add_le_add hg_eLp heLp_Kt)
          _ = ENNReal.ofReal δ₂ := by
                rw [← ENNReal.ofReal_add hδ₃.le hδ₃.le,
                  ← ENNReal.ofReal_add hδ₃.le (add_nonneg hδ₃.le hδ₃.le)]
                congr 1; dsimp [δ₃]; ring
      have hnorm_M : ‖toLp (ofSmoothCompact u) - indicatorConstLp 2 ht'_meas hμt'.ne c‖ ≤ δ₂ := by
        rw [Lp.norm_def, ← ENNReal.ofReal_le_ofReal_iff hδ₂.le,
          ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _)]
        refine (eLpNorm_congr_ae ?_).le.trans heLp_tot
        filter_upwards [Lp.coeFn_sub (toLp (ofSmoothCompact u))
          (indicatorConstLp 2 ht'_meas hμt'.ne c), toLp_ofSmoothCompact_ae_eq u,
          (indicatorConstLp_coeFn :
            ⇑(indicatorConstLp 2 ht'_meas hμt'.ne c) =ᵐ[μ] t'.indicator (fun _ ↦ c))] with
          x hx1 hx2 hx3
        rw [hx1, Pi.sub_apply, hx2, hx3, SmoothCompactSupport.coe_mk]; rfl
      refine ⟨u, ?_⟩
      change ‖toLpRestrict I Ω (ofSmoothCompact u) - indicatorConstLp 2 ht hμt.ne c‖ < δ
      rw [hind_eq]
      change ‖restrictLpCLM I Ω (toLp (ofSmoothCompact u)) -
          restrictLpCLM I Ω (indicatorConstLp 2 ht'_meas hμt'.ne c)‖ < δ
      rw [← map_sub]
      have hres_norm : ‖restrictLpCLM I Ω‖ ≤ 1 := by
        dsimp only [restrictLpCLM]
        simpa using Lp.norm_LpToLpOfMeasureLeSMul_le (E := ℝ) (p := 2) (c := 1)
          (μ := μΩ) (ν := μ) ENNReal.one_ne_top (by simpa using Measure.restrict_le_self)
      calc ‖restrictLpCLM I Ω (toLp (ofSmoothCompact u) - indicatorConstLp 2 ht'_meas hμt'.ne c)‖
          ≤ ‖restrictLpCLM I Ω‖ *
              ‖toLp (ofSmoothCompact u) - indicatorConstLp 2 ht'_meas hμt'.ne c‖ :=
            (restrictLpCLM I Ω).le_opNorm _
        _ ≤ 1 * δ₂ := mul_le_mul hres_norm hnorm_M (norm_nonneg _) zero_le_one
        _ < δ := by dsimp [δ₂]; linarith
    · intro f₁ f₂ hf₁ hf₂ _ ih₁ ih₂ δ hδ
      obtain ⟨u₁, hu₁⟩ := ih₁ (δ / 2) (half_pos hδ)
      obtain ⟨u₂, hu₂⟩ := ih₂ (δ / 2) (half_pos hδ)
      refine ⟨u₁ + u₂, ?_⟩
      change ‖toLpRestrict I Ω (ofSmoothCompact (u₁ + u₂)) - (f₁.toLp hf₁ + f₂.toLp hf₂)‖ < δ
      rw [map_add, map_add]
      calc ‖toLpRestrict I Ω (ofSmoothCompact u₁) + toLpRestrict I Ω (ofSmoothCompact u₂) -
              (f₁.toLp hf₁ + f₂.toLp hf₂)‖
          = ‖(toLpRestrict I Ω (ofSmoothCompact u₁) - f₁.toLp hf₁) +
              (toLpRestrict I Ω (ofSmoothCompact u₂) - f₂.toLp hf₂)‖ := by congr 1; abel
        _ ≤ ‖toLpRestrict I Ω (ofSmoothCompact u₁) - f₁.toLp hf₁‖ +
              ‖toLpRestrict I Ω (ofSmoothCompact u₂) - f₂.toLp hf₂‖ := norm_add_le _ _
        _ < δ / 2 + δ / 2 := add_lt_add hu₁ hu₂
        _ = δ := add_halves δ
  obtain ⟨u, hu⟩ := hsf_approx s (ε / 2) (half_pos hε)
  refine ⟨ofSmoothCompact u, ?_⟩
  rw [dist_eq_norm, norm_sub_rev]
  calc ‖toLpRestrict I Ω (ofSmoothCompact u) - v‖
      ≤ ‖toLpRestrict I Ω (ofSmoothCompact u) - (s : Lp ℝ 2 μΩ)‖ +
          ‖(s : Lp ℝ 2 μΩ) - v‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add hu (by simpa [dist_eq_norm, norm_sub_rev] using hs)
    _ = ε := add_halves ε

end SobolevH10

end RestrictedLp

/-! ### Section 2: Rellich–Kondrachov Compactness on Closed Manifolds -/

section RellichCompactness

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [T2Space M] [CompactSpace M] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

private def smoothCompactToZeroForm (Ω : Opens M) :
    SmoothCompactSupport I Ω →ₗ[ℝ] SmoothForm I M ℝ 0 where
  toFun u := SmoothForm.ofFunction u.val
  map_add' u v := by
    refine SmoothBundleForm.ext fun x w ↦ ?_
    rw [Subsingleton.elim w 0]
    have h1 := congrFun (SmoothForm.ofFunction_apply_zero (u + v).val) x
    have h2 := congrFun (SmoothForm.ofFunction_apply_zero u.val) x
    have h3 := congrFun (SmoothForm.ofFunction_apply_zero v.val) x
    change (SmoothForm.ofFunction (u + v).val).val x 0 =
      (SmoothForm.ofFunction u.val).val x 0 + (SmoothForm.ofFunction v.val).val x 0
    rw [h1, h2, h3]
    rfl
  map_smul' r u := by
    refine SmoothBundleForm.ext fun x w ↦ ?_
    rw [Subsingleton.elim w 0]
    have h1 := congrFun (SmoothForm.ofFunction_apply_zero (r • u).val) x
    have h2 := congrFun (SmoothForm.ofFunction_apply_zero u.val) x
    change (SmoothForm.ofFunction (r • u).val).val x 0 = r * (SmoothForm.ofFunction u.val).val x 0
    rw [h1, h2]
    rfl

private lemma norm_toV_smoothCompactToZeroForm [I.Boundaryless]
    {m : ℕ} [NeZero m] (o : Manifold.Orientation I M (Fin m)) (h0m : 0 + m = m)
    (Ω : Opens M) (u : SmoothCompactSupport I Ω) :
    ‖toV o h0m (smoothCompactToZeroForm Ω u)‖ = ‖SobolevH10.ofSmoothCompact u‖ := by
  let _ : LindelofSpace M := isLindelof_univ_iff.mp isCompact_univ.isLindelof
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_toV_sq, SobolevH10.norm_ofSmoothCompact_sq,
    hodgeInner_zero_eq_integral, hodgeInner_zero_eq_integral]
  have hval : ∀ x, (smoothCompactToZeroForm Ω u).val x 0 = u x := fun x ↦
    congrFun (SmoothForm.ofFunction_apply_zero u.val) x
  have hlap : ∀ x, (SmoothForm.hodgeLaplacian o h0m (smoothCompactToZeroForm Ω u)).val x 0 =
      -laplaceBeltrami I (u : M → ℝ) x := fun x ↦ by
    have h := congrFun (SmoothForm.hodgeLaplacian_eq_ofFunction_neg_laplaceBeltrami o h0m
      (smoothCompactToZeroForm Ω u)) x
    have h0 := congrFun (congrArg DFunLike.coe h) (0 : Fin 0 → TangentSpace I x)
    simpa only [RoughForm.ofFunction_apply, Pi.neg_apply, hval] using h0
  simp_rw [hval, hlap]
  rw [massBilinForm_apply, dirichletBilinForm_eq_neg_integral_mul_laplaceBeltrami]
  dsimp only
  congr 1
  rw [← integral_neg]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by ring)

/-- **Oriented Rellich compactness for `H¹₀(Ω)`**: on a compact oriented boundaryless Hausdorff
smooth Riemannian manifold, `SobolevH10.toLp : SobolevH10 I Ω →L[ℝ] Lp ℝ 2 (riemannianVolume I M)`
is a compact operator. -/
theorem SobolevH10.isCompactOperator_toLp_of_orientation [I.Boundaryless]
    {m : ℕ} [NeZero m] (o : Manifold.Orientation I M (Fin m)) (Ω : Opens M) :
    IsCompactOperator (SobolevH10.toLp (I := I) (Ω := Ω)) := by
  let _ : MeasurableSpace E := borel E
  let _ : BorelSpace E := ⟨rfl⟩
  let _ : LindelofSpace M := isLindelof_univ_iff.mp isCompact_univ.isLindelof
  have h0m : 0 + m = m := Nat.zero_add m
  let T : SmoothCompactSupport I Ω →ₗ[ℝ] HodgeH1 o h0m :=
    (toV o h0m).comp (smoothCompactToZeroForm Ω)
  have hT_norm : ∀ u, ‖T u‖ ≤ 1 * ‖SobolevH10.ofSmoothCompact u‖ := fun u ↦ by
    rw [one_mul]; exact (norm_toV_smoothCompactToZeroForm o h0m Ω u).le
  let extH1 : SobolevH10 I Ω →L[ℝ] HodgeH1 o h0m :=
    T.extendOfNorm (SobolevH10.ofSmoothCompact (I := I) (Ω := Ω))
  have hfac : ((hodgeL2ZeroEquivLp o h0m).toLinearIsometry.toContinuousLinearMap.comp
      ((hodgeInc o h0m).comp extH1) : SobolevH10 I Ω → Lp ℝ 2 (riemannianVolume I M)) =
      SobolevH10.toLp (I := I) (Ω := Ω) := by
    ext w : 1
    refine SobolevH10.induction_on w (isClosed_eq (by fun_prop) (by fun_prop)) fun u ↦ ?_
    change hodgeL2ZeroEquivLp o h0m (hodgeInc o h0m (extH1 (SobolevH10.ofSmoothCompact u))) =
      SobolevH10.toLp (SobolevH10.ofSmoothCompact u)
    have hext : extH1 (SobolevH10.ofSmoothCompact u) = toV o h0m (smoothCompactToZeroForm Ω u) :=
      LinearMap.extendOfNorm_eq SobolevH10.denseRange_ofSmoothCompact ⟨1, hT_norm⟩ u
    rw [hext, hodgeInc_toV]
    apply Lp.ext
    filter_upwards [hodgeL2ZeroEquivLp_ae_eq o h0m (smoothCompactToZeroForm Ω u),
      SobolevH10.toLp_ofSmoothCompact_ae_eq u] with x hx1 hx2
    have hval : (smoothCompactToZeroForm Ω u).val x 0 = u x :=
      congrFun (SmoothForm.ofFunction_apply_zero u.val) x
    exact (hx1.trans hval).trans hx2.symm
  rw [← hfac]
  exact ((isCompactOperator_hodgeInc o h0m).comp_clm extH1).clm_comp
    (hodgeL2ZeroEquivLp o h0m).toLinearIsometry.toContinuousLinearMap

private lemma isCompactOperator_of_comp_isometry_mul
    {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {T : X →L[ℝ] Y} {P : Y →L[ℝ] Z} {c : ℝ} (hc : 0 < c)
    (hP : ∀ y, ‖P y‖ = c * ‖y‖) (hPT : IsCompactOperator (P.comp T)) :
    IsCompactOperator T := by
  have hP_emb : Topology.IsClosedEmbedding P := by
    let Q : Y →ₗᵢ[ℝ] Z :=
      { toLinearMap := c⁻¹ • P.toLinearMap
        norm_map' := fun y ↦ by
          change ‖c⁻¹ • P y‖ = ‖y‖
          rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr hc).le, hP y, ← mul_assoc,
            inv_mul_cancel₀ hc.ne', one_mul] }
    have hPQ : (P : Y → Z) = (fun z : Z ↦ c • z) ∘ Q := by
      ext y; change P y = c • (c⁻¹ • P y); rw [smul_smul, mul_inv_cancel₀ hc.ne', one_smul]
    rw [hPQ]
    exact (Homeomorph.smulOfNeZero c hc.ne').isClosedEmbedding.comp Q.isometry.isClosedEmbedding
  refine (isCompactOperator_iff_isCompact_closure_image_closedBall T.toLinearMap zero_lt_one).mpr ?_
  have hc_img : IsCompact (closure ((P.comp T) '' Metric.closedBall 0 1)) :=
    (isCompactOperator_iff_isCompact_closure_image_closedBall
      (P.comp T).toLinearMap zero_lt_one).mp hPT
  have hsub : P '' closure (T '' Metric.closedBall 0 1) ⊆
      closure ((P.comp T) '' Metric.closedBall 0 1) := by
    refine (image_closure_subset_closure_image P.continuous).trans (closure_mono ?_)
    rintro _ ⟨y, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨x, hx, rfl⟩
  exact hP_emb.isInducing.isCompact_iff.mpr
    (hc_img.of_isClosed_subset (hP_emb.isClosedMap _ isClosed_closure) hsub)

/-- **Rellich–Kondrachov compactness for `H¹₀(Ω)` on closed manifolds**: on any compact
boundaryless Hausdorff smooth Riemannian manifold `(M, g)` (without assuming orientability),
`SobolevH10.toLp : SobolevH10 I Ω →L[ℝ] Lp ℝ 2 (riemannianVolume I M)` is a compact operator. -/
theorem SobolevH10.isCompactOperator_toLp [I.Boundaryless] (Ω : Opens M) :
    IsCompactOperator (SobolevH10.toLp (I := I) (Ω := Ω)) := by
  rcases Nat.eq_zero_or_pos (Module.finrank ℝ E) with h0 | hdim
  · have _ : FiniteDimensional ℝ (Lp ℝ 2 (riemannianVolume I M)) := by
      rcases isEmpty_or_nonempty M with hEM | hNEM
      · have _ : Subsingleton (Lp ℝ 2 (riemannianVolume I M)) := ⟨fun u v ↦
          Lp.ext <| Filter.Eventually.of_forall fun x ↦ (hEM.false x).elim⟩
        infer_instance
      · have _ : Subsingleton E := Module.finrank_zero_iff.mp h0
        have _ : Subsingleton H := ⟨fun a b ↦ I.injective (Subsingleton.elim _ _)⟩
        have _ : DiscreteTopology M := by
          rw [discreteTopology_iff_isOpen_singleton]
          intro x
          have hsrc : (chartAt H x).source = {x} := by
            ext y
            exact ⟨fun hy ↦ (chartAt H x).injOn hy (mem_chart_source H x)
              (Subsingleton.elim _ _),
              fun hy ↦ (Set.mem_singleton_iff.mp hy) ▸ mem_chart_source H x⟩
          exact hsrc ▸ (chartAt H x).open_source
        have _ : Finite M := finite_of_compact_of_discrete
        have hae_eq : ∀ {f g : M → ℝ}, f =ᵐ[riemannianVolume I M] g → f = g :=
          fun {f g} hfg ↦ funext fun x ↦ by
            by_contra hne
            have hopen : IsOpen {y : M | f y ≠ g y} := isOpen_discrete _
            have hpos : 0 < riemannianVolume I M {y : M | f y ≠ g y} :=
              hopen.measure_pos (riemannianVolume I M) ⟨x, hne⟩
            exact hpos.ne' (MeasureTheory.ae_iff.mp hfg)
        let eval : Lp ℝ 2 (riemannianVolume I M) →ₗ[ℝ] (M → ℝ) :=
          { toFun := fun u x ↦ u x
            map_add' := fun u v ↦ hae_eq (Lp.coeFn_add u v)
            map_smul' := fun c u ↦ hae_eq (Lp.coeFn_smul c u) }
        exact Module.Finite.of_injective eval fun u v huv ↦ Lp.ext <|
          Filter.Eventually.of_forall fun x ↦ congrFun huv x
    have _ : ProperSpace (Lp ℝ 2 (riemannianVolume I M)) :=
      FiniteDimensional.proper ℝ (Lp ℝ 2 (riemannianVolume I M))
    exact isCompactOperator_of_locallyCompactSpace_dom _
  · let _ : NeZero (Module.finrank ℝ E) := ⟨hdim.ne'⟩
    let W := OrientationCoverWithMetric I M
    let pMap := orientationCoverProj I M
    let ΩW : Opens W :=
      ⟨pMap ⁻¹' (Ω : Set M), Ω.isOpen.preimage (contMDiff_orientationCoverProj I M).continuous⟩
    let _ : LindelofSpace M := isLindelof_univ_iff.mp isCompact_univ.isLindelof
    let _ : LindelofSpace W := isLindelof_univ_iff.mp isCompact_univ.isLindelof
    let pullSCSFun : SmoothCompactSupport I Ω → SmoothCompactSupport I ΩW := fun u ↦
      SmoothCompactSupport.mk
        ⟨u.val ∘ pMap, u.val.contMDiff.comp (contMDiff_orientationCoverProj I M)⟩
        (HasCompactSupport.of_compactSpace _)
        (by
          have hsub : Function.support (fun y : W ↦ u (pMap y)) ⊆
              pMap ⁻¹' _root_.tsupport (u : M → ℝ) := fun y hy ↦
            subset_tsupport _ (Function.mem_support.mp hy)
          have hcl : IsClosed (pMap ⁻¹' _root_.tsupport (u : M → ℝ)) :=
            (_root_.isClosed_tsupport _).preimage (contMDiff_orientationCoverProj I M).continuous
          exact (closure_minimal hsub hcl).trans (preimage_mono u.tsupport_subset))
    have hpullSCS_coe : ∀ (u : SmoothCompactSupport I Ω),
        ((pullSCSFun u : SmoothCompactSupport I ΩW) : W → ℝ) = (u : M → ℝ) ∘ pMap := fun u ↦
      SmoothCompactSupport.coe_mk _ _ _
    let pullSCS : SmoothCompactSupport I Ω →ₗ[ℝ] SmoothCompactSupport I ΩW :=
      { toFun := pullSCSFun
        map_add' := fun u v ↦ SmoothCompactSupport.ext fun y ↦ by
          rw [SmoothCompactSupport.coe_add, Pi.add_apply, congrFun (hpullSCS_coe (u + v)) y,
            congrFun (hpullSCS_coe u) y, congrFun (hpullSCS_coe v) y]
          simp [Function.comp_apply]
        map_smul' := fun r u ↦ SmoothCompactSupport.ext fun y ↦ by
          rw [SmoothCompactSupport.coe_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
            congrFun (hpullSCS_coe (r • u)) y, congrFun (hpullSCS_coe u) y]
          simp [Function.comp_apply] }
    have hnorm_pullSCS : ∀ u : SmoothCompactSupport I Ω,
        ‖SobolevH10.ofSmoothCompact (pullSCS u)‖ =
          Real.sqrt 2 * ‖SobolevH10.ofSmoothCompact u‖ := fun u ↦ by
      rw [← sq_eq_sq₀ (norm_nonneg _) (by positivity), mul_pow, Real.sq_sqrt zero_le_two,
        SobolevH10.norm_ofSmoothCompact_sq, SobolevH10.norm_ofSmoothCompact_sq,
        massBilinForm_apply, massBilinForm_apply, dirichletBilinForm_apply,
        dirichletBilinForm_apply]
      have hmass : ∫ y : W, (pullSCS u) y * (pullSCS u) y ∂riemannianVolume I W =
          2 * ∫ x : M, u x * u x ∂riemannianVolume I M := by
        have h1 : ∀ y : W, (pullSCS u) y = u (pMap y) := congrFun (hpullSCS_coe u)
        simp_rw [h1]
        exact integral_comp_orientationCoverProj (I := I) (M := M) (fun x ↦ u x * u x)
          (u.continuous.mul u.continuous)
      have hdir : ∫ y : W, ⟪mgradient I ((pullSCS u : SmoothCompactSupport I ΩW) : W → ℝ) y,
            mgradient I ((pullSCS u : SmoothCompactSupport I ΩW) : W → ℝ) y⟫_ℝ
            ∂riemannianVolume I W =
          2 * ∫ x : M, ⟪mgradient I (u : M → ℝ) x, mgradient I (u : M → ℝ) x⟫_ℝ
            ∂riemannianVolume I M := by
        have hloc := isLocalRiemannianIsometry_orientationCoverProj I M
        have hpull_eq : ((pullSCS u : SmoothCompactSupport I ΩW) : W → ℝ) = (u : M → ℝ) ∘ pMap :=
          hpullSCS_coe u
        rw [hpull_eq]
        have hpt : ∀ y : W,
            ⟪mgradient I ((u : M → ℝ) ∘ pMap) y, mgradient I ((u : M → ℝ) ∘ pMap) y⟫_ℝ =
            ⟪mgradient I (u : M → ℝ) (pMap y), mgradient I (u : M → ℝ) (pMap y)⟫_ℝ := fun y ↦ by
          have hu_md : MDiffAt (u : M → ℝ) (pMap y) :=
            (u.contMDiff.mdifferentiable (by simp)) (pMap y)
          rw [← hloc.inner_mfderiv y (mgradient I ((u : M → ℝ) ∘ pMap) y)
            (mgradient I ((u : M → ℝ) ∘ pMap) y), hloc.mfderiv_mgradient_comp hu_md]
        rw [integral_congr_ae (Filter.Eventually.of_forall hpt)]
        exact integral_comp_orientationCoverProj (I := I) (M := M) _
          (continuous_inner_mgradient (u.contMDiff.of_le (by simp)) (u.contMDiff.of_le (by simp)))
      rw [hmass, hdir]; ring
    let T_H10 : SmoothCompactSupport I Ω →ₗ[ℝ] SobolevH10 I ΩW :=
      SobolevH10.ofSmoothCompact.comp pullSCS
    have hT_H10 : ∀ u, ‖T_H10 u‖ ≤ Real.sqrt 2 * ‖SobolevH10.ofSmoothCompact u‖ := fun u ↦
      (hnorm_pullSCS u).le
    let pullH10 : SobolevH10 I Ω →L[ℝ] SobolevH10 I ΩW :=
      T_H10.extendOfNorm (SobolevH10.ofSmoothCompact (I := I) (Ω := Ω))
    have _ : MetrizableSpace M := Manifold.metrizableSpace I M
    have hM_dense : DenseRange (ContinuousMap.toLp 2 (riemannianVolume I M) ℝ) :=
      ContinuousMap.toLp_denseRange ℝ (riemannianVolume I M) (p := 2) ℝ (by norm_num)
    let T₀ : C(M, ℝ) →ₗ[ℝ] Lp ℝ 2 (riemannianVolume I W) :=
      { toFun := fun f ↦ ContinuousMap.toLp 2 (riemannianVolume I W) ℝ
          ⟨f ∘ pMap, f.continuous.comp (contMDiff_orientationCoverProj I M).continuous⟩
        map_add' := fun f g ↦ by rw [← map_add]; congr 1
        map_smul' := fun r f ↦ by rw [← map_smul]; congr 1 }
    have hT₀_norm : ∀ f : C(M, ℝ),
        ‖T₀ f‖ ≤ Real.sqrt 2 * ‖ContinuousMap.toLp 2 (riemannianVolume I M) ℝ f‖ := fun f ↦ by
      rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), mul_pow, Real.sq_sqrt zero_le_two,
        ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
      simp only [T₀, LinearMap.coe_mk, AddHom.coe_mk, ContinuousMap.inner_toLp,
        ContinuousMap.coe_mk, Function.comp_apply, conj_trivial]
      exact (integral_comp_orientationCoverProj (fun x ↦ f x * f x)
        (f.continuous.mul f.continuous)).le
    let pullLp : Lp ℝ 2 (riemannianVolume I M) →L[ℝ] Lp ℝ 2 (riemannianVolume I W) :=
      T₀.extendOfNorm (ContinuousMap.toLp 2 (riemannianVolume I M) ℝ).toLinearMap
    have hpullLp_eq : ∀ f : C(M, ℝ),
        pullLp (ContinuousMap.toLp 2 (riemannianVolume I M) ℝ f) = T₀ f := fun f ↦
      LinearMap.extendOfNorm_eq hM_dense ⟨Real.sqrt 2, hT₀_norm⟩ f
    have hpullLp_norm : ∀ v, ‖pullLp v‖ = Real.sqrt 2 * ‖v‖ := fun v ↦ by
      refine hM_dense.induction_on v
        (isClosed_eq pullLp.continuous.norm (continuous_const.mul continuous_norm)) fun f ↦ ?_
      rw [hpullLp_eq f,
        ← sq_eq_sq₀ (norm_nonneg _) (by positivity), mul_pow, Real.sq_sqrt zero_le_two,
        ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
      simp only [T₀, LinearMap.coe_mk, AddHom.coe_mk, ContinuousMap.inner_toLp,
        ContinuousMap.coe_mk, Function.comp_apply, conj_trivial]
      exact integral_comp_orientationCoverProj (fun x ↦ f x * f x) (f.continuous.mul f.continuous)
    have hcomm : pullLp.comp (SobolevH10.toLp (I := I) (Ω := Ω)) =
        (SobolevH10.toLp (I := I) (Ω := ΩW)).comp pullH10 := by
      ext1 w
      refine SobolevH10.induction_on w (isClosed_eq (by fun_prop) (by fun_prop)) fun u ↦ ?_
      simp only [ContinuousLinearMap.comp_apply]
      have h1 : pullH10 (SobolevH10.ofSmoothCompact u) = SobolevH10.ofSmoothCompact (pullSCS u) :=
        LinearMap.extendOfNorm_eq SobolevH10.denseRange_ofSmoothCompact ⟨Real.sqrt 2, hT_H10⟩ u
      rw [h1]
      have h2 : SobolevH10.toLp (SobolevH10.ofSmoothCompact u) =
          ContinuousMap.toLp 2 (riemannianVolume I M) ℝ ⟨u, u.continuous⟩ := by
        apply Lp.ext
        filter_upwards [SobolevH10.toLp_ofSmoothCompact_ae_eq u,
          ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) (riemannianVolume I M) ⟨u, u.continuous⟩]
          with x hx1 hx2
        exact hx1.trans hx2.symm
      rw [h2, hpullLp_eq ⟨u, u.continuous⟩]
      apply Lp.ext
      let gW : C(W, ℝ) :=
        ⟨u ∘ pMap, u.continuous.comp (contMDiff_orientationCoverProj I M).continuous⟩
      filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) (riemannianVolume I W) gW,
        SobolevH10.toLp_ofSmoothCompact_ae_eq (pullSCS u)] with y hy1 hy2
      exact (hy1.trans (congrFun (hpullSCS_coe u) y).symm).trans hy2.symm
    have hW_comp : IsCompactOperator (SobolevH10.toLp (I := I) (Ω := ΩW)) :=
      SobolevH10.isCompactOperator_toLp_of_orientation (orientationCoverOrientation I M) ΩW
    refine isCompactOperator_of_comp_isometry_mul (Real.sqrt_pos.mpr zero_lt_two) hpullLp_norm ?_
    rw [hcomm]
    exact hW_comp.comp_clm pullH10

/-- **Rellich–Kondrachov compactness into `L²(Ω)`**: on any compact boundaryless Hausdorff
smooth Riemannian manifold `(M, g)`, `SobolevH10.toLpRestrict` is a compact operator. -/
theorem SobolevH10.isCompactOperator_toLpRestrict [I.Boundaryless] (Ω : Opens M) :
    IsCompactOperator (SobolevH10.toLpRestrict I Ω) := by
  let _ : LindelofSpace M := isLindelof_univ_iff.mp isCompact_univ.isLindelof
  exact (SobolevH10.isCompactOperator_toLp Ω).clm_comp (restrictLpCLM I Ω)

end RellichCompactness

/-! ### Section 3: Poincaré Coercivity on Proper Domains of Connected Closed Manifolds -/

section PoincareCoercivity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [T2Space M] [CompactSpace M] [ConnectedSpace M] [IsManifold I ∞ M] [I.Boundaryless]
  [MeasurableSpace M] [BorelSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

/-- Unoriented positivity of `firstLaplaceEigenvalue I M` on a connected closed Riemannian
manifold of positive dimension. -/
theorem firstLaplaceEigenvalue_pos_of_connected
    (hdim : 0 < Module.finrank ℝ E) :
    0 < firstLaplaceEigenvalue I M := by
  let _ : NeZero (Module.finrank ℝ E) := ⟨hdim.ne'⟩
  by_cases hor : TauCeti.Orientable I M
  · obtain ⟨o⟩ := hor.nonempty_orientation
    exact (exists_firstEigenfunction_laplaceBeltrami o).1
  · have hconn_cov : ConnectedSpace (OrientationCover I M) := by
      by_contra hnot
      exact hor (OrientationCover.orientable_iff_not_connectedSpace.mpr hnot)
    let W := OrientationCoverWithMetric I M
    let _ : ConnectedSpace W :=
      (WithMetric.homeomorph (orientationCoverMetric I M)).symm.connectedSpace_iff.mp hconn_cov
    exact (exists_firstEigenfunction_laplaceBeltrami (orientationCoverOrientation I M)).1.trans_le
      firstLaplaceEigenvalue_orientationCover_le

/-- **Poincaré inequality on domains with positive-measure complement**: on a connected compact
boundaryless Hausdorff smooth Riemannian manifold `(M, g)`, any open set `Ω : Opens M` with
`0 < riemannianVolume I M (Ω : Set M)ᶜ` satisfies `∫_Ω u² dV ≤ C_P ∫_Ω ‖∇u‖² dV` for some
`C_P > 0` and all `u : SmoothCompactSupport I Ω`. -/
theorem exists_poincare_of_measure_compl_pos (Ω : Opens M)
    (hΩ : 0 < riemannianVolume I M (Ω : Set M)ᶜ) :
    ∃ C_P > 0, ∀ u : SmoothCompactSupport I Ω,
      massBilinForm I Ω u u ≤ C_P * dirichletBilinForm I Ω u u := by
  let μ := riemannianVolume I M
  rcases Nat.eq_zero_or_pos (Module.finrank ℝ E) with h0 | hdim
  · refine ⟨1, one_pos, fun u ↦ ?_⟩
    have _ : Subsingleton E := Module.finrank_zero_iff.mp h0
    have _ : Subsingleton H := ⟨fun a b ↦ I.injective (Subsingleton.elim _ _)⟩
    have _ : DiscreteTopology M := by
      rw [discreteTopology_iff_isOpen_singleton]
      intro x
      have hsrc : (chartAt H x).source = {x} := by
        ext y
        exact ⟨fun hy ↦ (chartAt H x).injOn hy (mem_chart_source H x)
          (Subsingleton.elim _ _), fun hy ↦ (Set.mem_singleton_iff.mp hy) ▸ mem_chart_source H x⟩
      exact hsrc ▸ (chartAt H x).open_source
    have _ : Subsingleton M := subsingleton_of_preconnected_totallyDisconnected
    obtain ⟨x₀, hx₀⟩ : (Ω : Set M)ᶜ.Nonempty :=
      nonempty_of_measure_ne_zero hΩ.ne'
    have hu0 : ∀ x, u x = 0 := fun x ↦ by
      have hxx₀ : x = x₀ := Subsingleton.elim x x₀
      rw [hxx₀]
      exact u.eq_zero_of_notMem hx₀
    simp only [massBilinForm_apply, hu0, mul_zero, integral_zero]
    exact mul_nonneg zero_le_one (dirichletBilinForm_self_nonneg Ω u)
  · rcases isEmpty_or_nonempty M with hEM | hNEM
    · refine ⟨1, one_pos, fun u ↦ ?_⟩
      have hu0 : ∀ x, u x = 0 := fun x ↦ (hEM.false x).elim
      simp only [massBilinForm_apply, hu0, mul_zero, integral_zero]
      exact mul_nonneg zero_le_one (dirichletBilinForm_self_nonneg Ω u)
    let _ : Nonempty M := hNEM
    have hlam₁ : 0 < firstLaplaceEigenvalue I M := firstLaplaceEigenvalue_pos_of_connected hdim
    let V : ℝ := riemannianTotalVolume I M
    have hV_pos : 0 < V := riemannianTotalVolume_pos
    have hcompl_lt_top : μ (Ω : Set M)ᶜ ≠ (∞ : ℝ≥0∞) := measure_ne_top μ _
    have hVc_pos : 0 < μ.real (Ω : Set M)ᶜ :=
      ENNReal.toReal_pos hΩ.ne' hcompl_lt_top
    have hadd_meas : μ.real (Ω : Set M) + μ.real (Ω : Set M)ᶜ = V := by
      have h1 : μ (Ω : Set M) + μ (Ω : Set M)ᶜ = μ Set.univ :=
        measure_add_measure_compl Ω.isOpen.measurableSet
      rw [Measure.real_def, Measure.real_def,
        ← ENNReal.toReal_add (measure_ne_top μ _) hcompl_lt_top, h1, ← Measure.real_def]
      exact (riemannianTotalVolume_def (I := I) (M := M)).symm
    let C_P : ℝ := V / (firstLaplaceEigenvalue I M * μ.real (Ω : Set M)ᶜ)
    have hCP_pos : 0 < C_P := div_pos hV_pos (mul_pos hlam₁ hVc_pos)
    refine ⟨C_P, hCP_pos, fun u ↦ ?_⟩
    let m_u : ℝ := (∫ x, u x ∂μ) / V
    let g : M → ℝ := fun x ↦ u x - m_u
    have hg_sm : ContMDiff I 𝓘(ℝ) ∞ g := u.contMDiff.sub contMDiff_const
    have hint_u : Integrable (u : M → ℝ) μ :=
      u.continuous.integrable_of_hasCompactSupport u.hasCompactSupport
    have hint_const : Integrable (fun _ : M ↦ m_u) μ := integrable_const m_u
    have hg_mean : ∫ x, g x ∂μ = 0 := by
      change ∫ x, (u x - m_u) ∂μ = 0
      rw [integral_sub hint_u hint_const, integral_const, smul_eq_mul,
        ← riemannianTotalVolume_def]
      change (∫ x, u x ∂μ) - V * ((∫ x, u x ∂μ) / V) = 0
      rw [mul_div_cancel₀ _ hV_pos.ne', sub_self]
    have hP_g := firstLaplaceEigenvalue_mul_integral_sq_le hg_sm hg_mean
    have hgrad_eq : ∀ x, mgradient I g x = mgradient I (u : M → ℝ) x := fun x ↦ by
      have hg_fun : g = (u : M → ℝ) + (-1 : ℝ) • fun _ : M ↦ m_u :=
        funext fun z ↦ by dsimp only [g]; simp [sub_eq_add_neg]
      rw [hg_fun, mgradient_add ((u.contMDiff.of_le (by simp)).mdifferentiable one_ne_zero)
        ((contMDiff_const.mdifferentiable one_ne_zero).const_smul (-1)),
        mgradient_smul, mgradient_const]
      simp
    simp_rw [hgrad_eq] at hP_g
    have hcs : (∫ x, u x ∂μ) ^ 2 ≤ μ.real (Ω : Set M) * ∫ x, u x * u x ∂μ := by
      let ind : M → ℝ := (Ω : Set M).indicator (fun _ ↦ (1 : ℝ))
      have hind_mem : MemLp ind 2 μ :=
        memLp_indicator_const 2 Ω.isOpen.measurableSet.nullMeasurableSet 1
          (.inr (measure_ne_top μ _))
      have hu_mem : MemLp (u : M → ℝ) 2 μ :=
        u.continuous.memLp_of_hasCompactSupport u.hasCompactSupport
      have hprod : ∀ x, ind x * u x = u x := fun x ↦ by
        by_cases hx : x ∈ (Ω : Set M)
        · simp [ind, hx]
        · simp [ind, hx, u.eq_zero_of_notMem hx]
      have hind_sq : ∫ x, ind x * ind x ∂μ = μ.real (Ω : Set M) := by
        have hsq_eq : ∀ x, ind x * ind x = ind x := fun x ↦ by
          by_cases hx : x ∈ (Ω : Set M) <;> simp [ind, hx]
        simp_rw [hsq_eq, ind, integral_indicator Ω.isOpen.measurableSet, setIntegral_const,
          smul_eq_mul, mul_one]
      have hcs_raw := integral_sq_le_of_memLp hind_mem hu_mem
      simp_rw [hprod] at hcs_raw
      rwa [hind_sq] at hcs_raw
    have hint_u2 : Integrable (fun x ↦ u x ^ 2) μ :=
      (u.continuous.pow 2).integrable_of_hasCompactSupport
        (by simpa [sq] using u.hasCompactSupport.mul_right)
    have hint_2mu : Integrable (fun x ↦ 2 * m_u * u x) μ := hint_u.const_mul (2 * m_u)
    have hint_m2 : Integrable (fun _ : M ↦ m_u ^ 2) μ := integrable_const (m_u ^ 2)
    have hg_sq_eq : ∫ x, g x ^ 2 ∂μ = (∫ x, u x ^ 2 ∂μ) - V * m_u ^ 2 := by
      have hpt : ∀ x, g x ^ 2 = (u x ^ 2 - 2 * m_u * u x) + m_u ^ 2 := fun x ↦ by
        dsimp only [g]; ring
      simp_rw [hpt]
      rw [integral_add (f := fun x ↦ u x ^ 2 - 2 * m_u * u x) (g := fun _ ↦ m_u ^ 2)
          (hint_u2.sub hint_2mu) hint_m2,
        integral_sub (f := fun x ↦ u x ^ 2) (g := fun x ↦ 2 * m_u * u x) hint_u2 hint_2mu,
        integral_const_mul, integral_const, smul_eq_mul, ← riemannianTotalVolume_def]
      dsimp only [m_u, V]
      field_simp [hV_pos.ne']
      ring
    have hVm_le : V * m_u ^ 2 ≤ (μ.real (Ω : Set M) / V) * ∫ x, u x ^ 2 ∂μ := by
      have hmu_sq : V * m_u ^ 2 = (∫ x, u x ∂μ) ^ 2 / V := by
        dsimp only [m_u]; field_simp [hV_pos.ne']
      rw [hmu_sq, div_mul_eq_mul_div]
      refine div_le_div_of_nonneg_right ?_ hV_pos.le
      simpa only [← sq] using hcs
    have hg_sq_ge : (μ.real (Ω : Set M)ᶜ / V) * ∫ x, u x ^ 2 ∂μ ≤ ∫ x, g x ^ 2 ∂μ := by
      rw [hg_sq_eq]
      have hcoeff : μ.real (Ω : Set M)ᶜ / V = 1 - μ.real (Ω : Set M) / V := by
        field_simp [hV_pos.ne']; linarith
      rw [hcoeff, sub_mul, one_mul]
      linarith
    rw [massBilinForm_apply, dirichletBilinForm_apply]
    simp_rw [← sq, ← real_inner_self_eq_norm_sq] at hP_g ⊢
    have h1 : (firstLaplaceEigenvalue I M * (μ.real (Ω : Set M)ᶜ / V)) * ∫ x, u x ^ 2 ∂μ ≤
        ∫ x, ⟪mgradient I (u : M → ℝ) x, mgradient I (u : M → ℝ) x⟫_ℝ ∂μ := by
      calc (firstLaplaceEigenvalue I M * (μ.real (Ω : Set M)ᶜ / V)) * ∫ x, u x ^ 2 ∂μ
          = firstLaplaceEigenvalue I M * ((μ.real (Ω : Set M)ᶜ / V) * ∫ x, u x ^ 2 ∂μ) := by ring
        _ ≤ firstLaplaceEigenvalue I M * ∫ x, g x ^ 2 ∂μ :=
            mul_le_mul_of_nonneg_left hg_sq_ge hlam₁.le
        _ ≤ ∫ x, ⟪mgradient I (u : M → ℝ) x, mgradient I (u : M → ℝ) x⟫_ℝ ∂μ := hP_g
    have hcoeff_pos : 0 < firstLaplaceEigenvalue I M * (μ.real (Ω : Set M)ᶜ / V) :=
      mul_pos hlam₁ (div_pos hVc_pos hV_pos)
    have hCP_inv : C_P = (firstLaplaceEigenvalue I M * (μ.real (Ω : Set M)ᶜ / V))⁻¹ := by
      dsimp only [C_P]; field_simp [hV_pos.ne', hlam₁.ne', hVc_pos.ne']
    rw [hCP_inv]
    exact (le_inv_mul_iff₀' hcoeff_pos).mpr (by simpa only [mul_comm] using h1)

/-- **Poincaré inequality on non-dense domains**: on a connected compact boundaryless Hausdorff
smooth Riemannian manifold `(M, g)`, any open set `Ω : Opens M` with
`closure (Ω : Set M) ≠ Set.univ` satisfies `∫_Ω u² dV ≤ C_P ∫_Ω ‖∇u‖² dV` for some `C_P > 0` and
all `u : SmoothCompactSupport I Ω`. -/
theorem exists_poincare_of_closure_ne_univ (Ω : Opens M)
    (hΩ : closure (Ω : Set M) ≠ Set.univ) :
    ∃ C_P > 0, ∀ u : SmoothCompactSupport I Ω,
      massBilinForm I Ω u u ≤ C_P * dirichletBilinForm I Ω u u := by
  have hne : (closure (Ω : Set M))ᶜ.Nonempty := Set.nonempty_compl.mpr hΩ
  have hpos_cl : 0 < riemannianVolume I M (closure (Ω : Set M))ᶜ :=
    isClosed_closure.isOpen_compl.measure_pos (riemannianVolume I M) hne
  have hpos_compl : 0 < riemannianVolume I M (Ω : Set M)ᶜ :=
    hpos_cl.trans_le (measure_mono (compl_subset_compl.mpr subset_closure))
  exact exists_poincare_of_measure_compl_pos Ω hpos_compl

end PoincareCoercivity

/-! ### Section 4: Dirichlet Eigenbasis and Domain Monotonicity -/

section DirichletEigenbasisAndMonotonicity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [T2Space M] [IsManifold I ∞ M] [I.Boundaryless]
  [MeasurableSpace M] [BorelSpace M] [SigmaCompactSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

/-- **Variational characterization of Dirichlet eigenvalues from an orthonormal eigenbasis**:
any `ℕ`-indexed orthonormal basis `(b_k)` of `L²(Ω)` represented by `u_k ∈ H¹₀(Ω)` solving the
weak Dirichlet eigenvalue problem with a monotone nonnegative sequence `eig` satisfies
`dirichletEigenvalue I Ω k = eig k` for every `k : ℕ`. -/
theorem dirichletEigenvalue_eq_of_hilbertBasis (Ω : Opens M)
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 ((riemannianVolume I M).restrict (Ω : Set M))))
    (eig : ℕ → ℝ) (heig_mono : Monotone eig) (heig_nonneg : ∀ k, 0 ≤ eig k)
    (u : ℕ → SobolevH10 I Ω) (hJu : ∀ k, SobolevH10.toLpRestrict I Ω (u k) = b k)
    (heig_eq : ∀ k (v : SobolevH10 I Ω),
      SobolevH10.dirichletForm (u k) v = eig k * ⟪b k, SobolevH10.toLpRestrict I Ω v⟫_ℝ) (k : ℕ) :
    dirichletEigenvalue I Ω k = eig k := by
  let J := SobolevH10.toLpRestrict I Ω
  have hD_symm : ∀ x y : SobolevH10 I Ω,
      SobolevH10.dirichletForm x y = SobolevH10.dirichletForm y x := fun x y ↦ by
    simp only [SobolevH10.dirichletForm_apply, real_inner_comm]
  have hM_eq : ((innerSL ℝ).bilinearComp J J).toBilinForm =
      (SobolevH10.massForm (I := I) (Ω := Ω)).toBilinForm := by
    ext w v
    simp only [ContinuousLinearMap.toBilinForm_apply, ContinuousLinearMap.bilinearComp_apply,
      innerSL_apply_apply, SobolevH10.massForm_apply, J, SobolevH10.inner_toLpRestrict]
  rw [dirichletEigenvalue_def, ← hM_eq]
  exact bessel_dirichletForm_ineq (SobolevH10.dirichletForm (I := I) (Ω := Ω)) hD_symm
    SobolevH10.dirichletForm_self_nonneg J SobolevH10.toLpRestrict_injective b eig heig_mono
    heig_nonneg u hJu heig_eq k

/-- **General Dirichlet eigenbasis theorem on open domains**: on any boundaryless Hausdorff
σ-compact smooth Riemannian manifold `(M, g)` of positive dimension `0 < Module.finrank ℝ E`,
for any nonempty open subset `Ω : Opens M` such that `SobolevH10.toLpRestrict I Ω` is compact and
`Ω` satisfies a Poincaré inequality `∫_Ω u² ≤ C_P ∫_Ω ‖∇u‖²` (`C_P > 0`), `L²(Ω)` admits a
`ℕ`-indexed orthonormal basis `(b_k)` of weak Dirichlet eigenfunctions `u_k ∈ H¹₀(Ω)` with
`0 < dirichletEigenvalue I Ω 0`, `Monotone (dirichletEigenvalue I Ω)`, and
`Tendsto (dirichletEigenvalue I Ω) atTop atTop`. -/
theorem exists_hilbertBasis_dirichlet_of_isCompactOperator
    (hdim : 0 < Module.finrank ℝ E) (Ω : Opens M) (hne : (Ω : Set M).Nonempty)
    (hComp : IsCompactOperator (SobolevH10.toLpRestrict I Ω))
    {C_P : ℝ} (hCP : 0 < C_P)
    (hP : ∀ u : SmoothCompactSupport I Ω,
      massBilinForm I Ω u u ≤ C_P * dirichletBilinForm I Ω u u) :
    ∃ (b : HilbertBasis ℕ ℝ (Lp ℝ 2 ((riemannianVolume I M).restrict (Ω : Set M))))
      (u : ℕ → SobolevH10 I Ω),
      Monotone (dirichletEigenvalue I Ω) ∧
      C_P⁻¹ ≤ dirichletEigenvalue I Ω 0 ∧
      0 < dirichletEigenvalue I Ω 0 ∧
      Tendsto (dirichletEigenvalue I Ω) atTop atTop ∧
      (∀ k, SobolevH10.toLpRestrict I Ω (u k) = b k) ∧
      (∀ k (v : SobolevH10 I Ω),
        SobolevH10.dirichletForm (u k) v =
          dirichletEigenvalue I Ω k * ⟪b k, SobolevH10.toLpRestrict I Ω v⟫_ℝ) ∧
      (∀ k (φ : SmoothCompactSupport I Ω),
        ∫ x in (Ω : Set M), b k x * (-laplaceBeltrami I (φ : M → ℝ) x) ∂riemannianVolume I M =
          dirichletEigenvalue I Ω k * ∫ x in (Ω : Set M), b k x * φ x ∂riemannianVolume I M) := by
  classical
  let V := SobolevH10 I Ω
  let H' := Lp ℝ 2 ((riemannianVolume I M).restrict (Ω : Set M))
  let B := SobolevH10.dirichletForm (I := I) (Ω := Ω)
  let J := SobolevH10.toLpRestrict I Ω
  have hP_H10 : ∀ w : V, SobolevH10.massForm w w ≤ C_P * B w w := fun w ↦ by
    induction w using SobolevH10.induction_on with
    | hp => exact isClosed_le (by fun_prop) (by fun_prop)
    | h u =>
      dsimp only [B]
      rw [SobolevH10.massForm_ofSmoothCompact, SobolevH10.dirichletForm_ofSmoothCompact]
      exact hP u
  have hB : IsCoercive B := ⟨(C_P + 1)⁻¹, inv_pos.mpr (by positivity), fun w ↦ by
    have hnorm_sq : ‖w‖ ^ 2 = SobolevH10.massForm w w + B w w := by
      rw [← real_inner_self_eq_norm_sq, SobolevH10.dirichletForm_apply,
        SobolevH10.massForm_apply, add_sub_cancel]
    have hle : ‖w‖ ^ 2 ≤ (C_P + 1) * B w w := by nlinarith [hP_H10 w]
    change (C_P + 1)⁻¹ * ‖w‖ * ‖w‖ ≤ B w w
    rw [mul_assoc, ← sq, inv_mul_le_iff₀ (by positivity)]
    exact hle⟩
  have hB_symm : ∀ u v : V, B u v = B v u := fun u v ↦ by
    simp only [B, SobolevH10.dirichletForm_apply, real_inner_comm]
  have hJ_dense : DenseRange J := SobolevH10.denseRange_toLpRestrict Ω
  obtain ⟨s, b, kappa, u, hb, hkappa_pos, hu_ne, hJu, heq, hsum⟩ :=
    hB.exists_hilbertBasis_forall_apply_eq_smul_inner hComp hJ_dense hB_symm
  have hSx : ∀ x : s, hB.formSolutionOperator J (b x) = (kappa x)⁻¹ • b x := fun x ↦ by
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
    have hc_pos : 0 < (max R 1)⁻¹ := inv_pos.mpr (by positivity)
    have hsub : {x : s | kappa x ≤ R} ⊆
        {x : s | (max R 1)⁻¹ ≤ ‖hB.formSolutionOperator J (b x)‖} := by
      intro x hx
      rw [mem_ofPred_eq] at hx ⊢
      rw [hSx x, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hkappa_pos x).le),
        b.orthonormal.norm_eq_one x, mul_one]
      exact inv_anti₀ (hkappa_pos x) (hx.trans (le_max_left R 1))
    exact (b.orthonormal.finite_setOf_le_norm_apply
      (hB.isCompactOperator_formSolutionOperator hComp) hc_pos).subset hsub
  have _ : Infinite s := by
    by_contra hnot
    rw [not_infinite_iff_finite] at hnot
    have _ : Fintype s := Fintype.ofFinite s
    have _ : FiniteDimensional ℝ H' := Module.Finite.of_basis b.toOrthonormalBasis.toBasis
    exact not_finiteDimensional_Lp_restrict_riemannianVolume (I := I) hdim hne ‹_›
  obtain ⟨e, he_mono⟩ := exists_equiv_monotone_comp_of_finite_setOf_le kappa hfin
  have he_tend : Tendsto (kappa ∘ e) atTop atTop :=
    tendsto_comp_atTop_of_finite_setOf_le hfin e.injective
  obtain ⟨bNat, hbNat_eq⟩ :=
    hilbertBasis_nat_of_isometryEquiv b e (LinearIsometryEquiv.refl ℝ H')
  have hbNat_eq' : ∀ k, bNat k = b (e k) := hbNat_eq
  have hJu_nat : ∀ k, J (u (e k)) = bNat k := fun k ↦ by
    rw [hbNat_eq' k, congrFun hb (e k), hJu (e k)]
  have heig_nat : ∀ k (w : V), B (u (e k)) w = (kappa (e k)) * ⟪bNat k, J w⟫_ℝ := fun k w ↦ by
    rw [hbNat_eq' k, congrFun hb (e k), ← hJu (e k)]
    exact heq (e k) w
  have heig_eq_cf : ∀ k, dirichletEigenvalue I Ω k = kappa (e k) := fun k ↦
    dirichletEigenvalue_eq_of_hilbertBasis Ω bNat (kappa ∘ e) he_mono
      (fun j ↦ (hkappa_pos (e j)).le) (fun j ↦ u (e j)) hJu_nat heig_nat k
  have hCP_le0 : C_P⁻¹ ≤ dirichletEigenvalue I Ω 0 := by
    rw [heig_eq_cf 0]
    have hP0 := hP_H10 (u (e 0))
    have hmass0 : SobolevH10.massForm (u (e 0)) (u (e 0)) = 1 := by
      rw [SobolevH10.massForm_apply, ← SobolevH10.inner_toLpRestrict]
      change ⟪J (u (e 0)), J (u (e 0))⟫_ℝ = 1
      rw [hJu_nat 0, real_inner_self_eq_norm_sq, bNat.orthonormal.norm_eq_one 0, one_pow]
    have hB0 : B (u (e 0)) (u (e 0)) = kappa (e 0) := by
      rw [heig_nat 0 (u (e 0)), hJu_nat 0, real_inner_self_eq_norm_sq,
        bNat.orthonormal.norm_eq_one 0, one_pow, mul_one]
    rw [hmass0, hB0] at hP0
    exact (inv_le_iff_one_le_mul₀' hCP).mpr hP0
  have hpos0 : 0 < dirichletEigenvalue I Ω 0 := lt_of_lt_of_le (inv_pos.mpr hCP) hCP_le0
  have hmono : Monotone (dirichletEigenvalue I Ω) := fun j k hjk ↦ by
    rw [heig_eq_cf j, heig_eq_cf k]; exact he_mono hjk
  have htend : Tendsto (dirichletEigenvalue I Ω) atTop atTop :=
    (funext heig_eq_cf : dirichletEigenvalue I Ω = kappa ∘ e) ▸ he_tend
  refine ⟨bNat, fun k ↦ u (e k), hmono, hCP_le0, hpos0, htend, hJu_nat,
    fun k w ↦ by rw [heig_eq_cf k]; exact heig_nat k w, fun k φ ↦ ?_⟩
  have hweak := heig_nat k (SobolevH10.ofSmoothCompact φ)
  rw [← heig_eq_cf k] at hweak
  have hLHS : B (u (e k)) (SobolevH10.ofSmoothCompact φ) =
      ∫ x in (Ω : Set M), bNat k x * (-laplaceBeltrami I (φ : M → ℝ) x) ∂riemannianVolume I M := by
    have _ : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
      IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
    have hφ_mem : MemLp (fun x ↦ -laplaceBeltrami I (φ : M → ℝ) x) 2 (riemannianVolume I M) :=
      (continuous_laplaceBeltrami (φ.contMDiff.of_le (by simp))).neg.memLp_of_hasCompactSupport
        (φ.hasCompactSupport.laplaceBeltrami I).neg
    have h_ind : ∀ w : V, B w (SobolevH10.ofSmoothCompact φ) =
        ⟪SobolevH10.toLp w, hφ_mem.toLp _⟫_ℝ := fun w ↦ by
      refine SobolevH10.induction_on w (isClosed_eq (by fun_prop) (by fun_prop)) fun v ↦ ?_
      change SobolevH10.dirichletForm (SobolevH10.ofSmoothCompact v)
          (SobolevH10.ofSmoothCompact φ) = _
      rw [SobolevH10.dirichletForm_ofSmoothCompact,
        dirichletBilinForm_eq_neg_integral_mul_laplaceBeltrami]
      dsimp only
      rw [L2.inner_def, ← integral_neg]
      refine integral_congr_ae ?_
      filter_upwards [SobolevH10.toLp_ofSmoothCompact_ae_eq v, hφ_mem.coeFn_toLp] with x hx1 hx2
      rw [hx1, hx2, RCLike.inner_apply, conj_trivial]; ring
    rw [h_ind (u (e k))]
    have hres_eq : ⟪SobolevH10.toLp (u (e k)), hφ_mem.toLp _⟫_ℝ =
        ⟪bNat k, (restrictLpCLM I Ω) (hφ_mem.toLp _)⟫_ℝ := by
      rw [← hJu_nat k]
      change ⟪SobolevH10.toLp (u (e k)), hφ_mem.toLp _⟫_ℝ =
        ⟪(restrictLpCLM I Ω) (SobolevH10.toLp (u (e k))), (restrictLpCLM I Ω) (hφ_mem.toLp _)⟫_ℝ
      refine SobolevH10.induction_on (u (e k)) (isClosed_eq (by fun_prop) (by fun_prop)) fun v ↦ ?_
      have hv1 : (restrictLpCLM I Ω) (SobolevH10.toLp (SobolevH10.ofSmoothCompact v)) =
          SobolevH10.toLpRestrict I Ω (SobolevH10.ofSmoothCompact v) := rfl
      rw [hv1, L2.inner_def, L2.inner_def]
      have hL : ∫ x, inner ℝ (SobolevH10.toLp (SobolevH10.ofSmoothCompact v) x)
            (hφ_mem.toLp _ x) ∂riemannianVolume I M =
          ∫ x in (Ω : Set M), (-laplaceBeltrami I (φ : M → ℝ) x) * v x
            ∂riemannianVolume I M := by
        have hae : ∫ x, inner ℝ (SobolevH10.toLp (SobolevH10.ofSmoothCompact v) x)
              (hφ_mem.toLp _ x) ∂riemannianVolume I M =
            ∫ x, (-laplaceBeltrami I (φ : M → ℝ) x) * v x ∂riemannianVolume I M := by
          refine integral_congr_ae ?_
          filter_upwards [hφ_mem.coeFn_toLp, SobolevH10.toLp_ofSmoothCompact_ae_eq v] with
            x hx1 hx2
          rw [hx1, hx2, RCLike.inner_apply, conj_trivial]
        rw [hae]
        refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ ?_).symm
        simp [v.eq_zero_of_notMem hx]
      have hR : ∫ x in (Ω : Set M),
            inner ℝ (SobolevH10.toLpRestrict I Ω (SobolevH10.ofSmoothCompact v) x)
              ((restrictLpCLM I Ω) (hφ_mem.toLp _) x) ∂riemannianVolume I M =
          ∫ x in (Ω : Set M), (-laplaceBeltrami I (φ : M → ℝ) x) * v x
            ∂riemannianVolume I M := by
        refine integral_congr_ae ?_
        have ha1 := Lp.coeFn_LpToLpOfMeasureLeSMul (E := ℝ) (p := 2) (c := 1) ENNReal.one_ne_top
          (by simpa using Measure.restrict_le_self (μ := riemannianVolume I M) (s := (Ω : Set M)))
          (hφ_mem.toLp _)
        have ha2 := ae_restrict_of_ae (s := (Ω : Set M)) hφ_mem.coeFn_toLp
        filter_upwards [ha1, ha2, SobolevH10.toLpRestrict_ofSmoothCompact_ae_eq v] with
          x hx1 hx2 hx3
        dsimp only [restrictLpCLM]
        rw [hx1, hx2, hx3, RCLike.inner_apply, conj_trivial]
      exact hL.trans hR.symm
    rw [hres_eq, L2.inner_def]
    refine integral_congr_ae ?_
    have ha1 := Lp.coeFn_LpToLpOfMeasureLeSMul (E := ℝ) (p := 2) (c := 1) ENNReal.one_ne_top
      (by simpa using Measure.restrict_le_self (μ := riemannianVolume I M) (s := (Ω : Set M)))
      (hφ_mem.toLp _)
    have ha2 := ae_restrict_of_ae (s := (Ω : Set M)) hφ_mem.coeFn_toLp
    filter_upwards [ha1, ha2] with x hx1 hx2
    dsimp only [restrictLpCLM]
    rw [hx1, hx2, RCLike.inner_apply, conj_trivial, mul_comm]
  have hRHS : ⟪bNat k, J (SobolevH10.ofSmoothCompact φ)⟫_ℝ =
      ∫ x in (Ω : Set M), bNat k x * φ x ∂riemannianVolume I M := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [SobolevH10.toLpRestrict_ofSmoothCompact_ae_eq φ] with x hx
    rw [hx, RCLike.inner_apply, conj_trivial, mul_comm]
  rw [hLHS, hRHS] at hweak
  exact hweak

/-- **Unconditional Dirichlet eigenbasis on proper open domains of connected closed manifolds**:
on any compact connected boundaryless Hausdorff smooth Riemannian manifold `(M, g)` of positive
dimension `0 < Module.finrank ℝ E`, for any nonempty open subset `Ω : Opens M` with
`0 < riemannianVolume I M (Ω : Set M)ᶜ` (e.g. `closure (Ω : Set M) ≠ Set.univ`), `L²(Ω)` admits
a `ℕ`-indexed orthonormal Dirichlet eigenbasis with `0 < dirichletEigenvalue I Ω 0 ≤ ⋯ → ∞`. -/
theorem exists_hilbertBasis_dirichlet [CompactSpace M] [ConnectedSpace M]
    (hdim : 0 < Module.finrank ℝ E) (Ω : Opens M) (hne : (Ω : Set M).Nonempty)
    (hΩ : 0 < riemannianVolume I M (Ω : Set M)ᶜ) :
    ∃ (b : HilbertBasis ℕ ℝ (Lp ℝ 2 ((riemannianVolume I M).restrict (Ω : Set M))))
      (u : ℕ → SobolevH10 I Ω),
      Monotone (dirichletEigenvalue I Ω) ∧
      0 < dirichletEigenvalue I Ω 0 ∧
      Tendsto (dirichletEigenvalue I Ω) atTop atTop ∧
      (∀ k, SobolevH10.toLpRestrict I Ω (u k) = b k) ∧
      (∀ k (v : SobolevH10 I Ω),
        SobolevH10.dirichletForm (u k) v =
          dirichletEigenvalue I Ω k * ⟪b k, SobolevH10.toLpRestrict I Ω v⟫_ℝ) := by
  obtain ⟨C_P, hCP, hP⟩ := exists_poincare_of_measure_compl_pos Ω hΩ
  obtain ⟨b, u, hmono, _, hpos0, htend, hJu, heig, _⟩ :=
    exists_hilbertBasis_dirichlet_of_isCompactOperator hdim Ω hne
      (SobolevH10.isCompactOperator_toLpRestrict Ω) hCP hP
  exact ⟨b, u, hmono, hpos0, htend, hJu, heig⟩

end DirichletEigenbasisAndMonotonicity

end TauCeti.Manifold

/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.WithDensity
public import TauCeti.MeasureTheory.OptimalTransport.Cost.Basic
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Basic

import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Function.AEEqOfLIntegral
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Portmanteau
import PaperLib.MeasureTheory.OptimalTransport.StrictlyConvexCost
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Convex.Alexandrov
import TauCeti.Analysis.Convex.Hessian
import TauCeti.Analysis.Convex.MongeAmpere.Decomposition
import TauCeti.Analysis.Convex.StrictConvexSpace
import TauCeti.Analysis.Convex.Strong
import TauCeti.Analysis.Matrix.MinkowskiDeterminant
import TauCeti.MeasureTheory.OptimalTransport.Duality.Attainment
import TauCeti.MeasureTheory.OptimalTransport.Existence.Basic
import TauCeti.MeasureTheory.OptimalTransport.Stability
import TauCeti.MeasureTheory.OptimalTransport.Twist.StrictConvex

/-!
# Displacement Interpolation Density Bounds for Smooth Strongly Convex Costs

This module establishes two results on optimal transport with strictly convex displacement costs
for compactly supported probability measures:

* `PaperLib.MeasureTheory.eq_of_isOptimalCoupling_compact_strictConvexOn`: uniqueness of optimal
  couplings for nonnegative strictly convex displacement costs $c(x, y) = h(x - y)$ when the first
  marginal is absolutely continuous with respect to Lebesgue measure and both marginals are
  compactly supported.
* `PaperLib.MeasureTheory.smooth_strongConvex_displacement_density_le`: displacement interpolation
  $L^\infty$ density bounds on $\mathbb{R}^p$ ($1 \le p$) for nonnegative $C^2$ strongly convex
  displacement costs $c(x, y) = h(x - y)$ on compactly supported marginals, proved via
  semi-concavity of the $c$-concave Kantorovich potential, Alexandrov's second-order
  differentiability theorem, the smooth inverse of $\nabla h$, Minkowski's determinant inequality,
  and the change-of-variables formula.

## References

* W. Gangbo and R. J. McCann, *The geometry of optimal transportation*, Acta Math. **177** (1996),
  no. 2, 113–161, Theorems 1.2 and 4.4, doi:10.1007/BF02392620.
* S. Ohta, *Finsler interpolation inequalities*, Calc. Var. Partial Differential Equations **36**
  (2009), no. 2, 211–249, Theorem 1.1.
* C. Villani, *Optimal Transport: Old and New*, Springer (2008), Theorems 10.28 and 17.15.
* Edgar Dobriban, *Solving a Research Problem in Mathematical Statistics with AI Assistance*,
  arXiv:2511.18828 (2025) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology Gradient InnerProductSpace

namespace PaperLib.MeasureTheory

/-! ### Compact-Support Uniqueness and Smooth Strongly Convex Costs -/

section Helpers

private lemma hasGradientAt_sub' {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {f g : E → ℝ} {f' g' x : E}
    (hf : HasGradientAt f f' x) (hg : HasGradientAt g g' x) :
    HasGradientAt (fun z ↦ f z - g z) (f' - g') x := by
  rw [hasGradientAt_iff_hasFDerivAt, map_sub]
  exact hf.hasFDerivAt.sub hg.hasFDerivAt

private lemma hasGradientAt_add_const' {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {f : E → ℝ} {f' x : E} (c : ℝ) (hf : HasGradientAt f f' x) :
    HasGradientAt (fun z ↦ f z + c) f' x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have h1 := hf.hasFDerivAt.add (hasFDerivAt_const c x)
  rw [add_zero] at h1
  exact h1

private lemma hasGradientAt_sub_const_arg {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {h : E → ℝ} {x y : E}
    (hh : DifferentiableAt ℝ h (x - y)) :
    HasGradientAt (fun z ↦ h (z - y)) (∇ h (x - y)) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hf := hh.hasGradientAt.hasFDerivAt.comp x ((hasFDerivAt_id x).sub (hasFDerivAt_const y x))
  simpa [Function.comp_def] using hf

/-- Infimum of locally Lipschitz displacement costs over a compact set `K` is locally Lipschitz. -/
private lemma locallyLipschitz_iInf_sub {E : Type*} [NormedAddCommGroup E]
    {h : E → ℝ} (hh_loc : LocallyLipschitz h) {K : Set E} (hK_comp : IsCompact K)
    (hK_ne : K.Nonempty) {ψ₀ : E → ℝ}
    (hbb : ∀ x : E, BddBelow (range fun y : K ↦ h (x - y.val) - ψ₀ y.val)) :
    LocallyLipschitz fun x : E ↦ ⨅ y : K, (h (x - y.val) - ψ₀ y.val) := by
  have : Nonempty K := hK_ne.to_subtype
  intro x₀
  have hloc : ∀ y : E, ∃ r : ℝ, 0 < r ∧
      ∃ L : ℝ≥0, LipschitzOnWith L h (Metric.ball (x₀ - y) (2 * r)) := fun y ↦ by
    obtain ⟨L, t, ht, hL⟩ := hh_loc (x₀ - y)
    obtain ⟨δ, hδ0, hδt⟩ := Metric.mem_nhds_iff.1 ht
    exact ⟨δ / 2, half_pos hδ0, L, hL.mono (by simpa [two_mul, add_halves] using hδt)⟩
  choose r hr0 L hL using hloc
  obtain ⟨t, htcov⟩ := hK_comp.elim_finite_subcover (fun y ↦ Metric.ball y (r y))
    (fun _ ↦ Metric.isOpen_ball) fun y _ ↦ mem_iUnion.2 ⟨y, Metric.mem_ball_self (hr0 y)⟩
  have htne : t.Nonempty := by
    by_contra hte; rw [Finset.not_nonempty_iff_eq_empty] at hte
    obtain ⟨y₀, hy₀⟩ := hK_ne; have := htcov hy₀; simp [hte] at this
  let δ₀ : ℝ := t.inf' htne r
  have hδ₀ : 0 < δ₀ := (Finset.lt_inf'_iff htne).2 fun y _ ↦ hr0 y
  let L₀ : ℝ≥0 := t.sup' htne L
  refine ⟨L₀, Metric.ball x₀ δ₀, Metric.ball_mem_nhds x₀ hδ₀,
    lipschitzOnWith_iff_dist_le_mul.2 fun x₁ hx₁ x₂ hx₂ ↦ ?_⟩
  have hbd : ∀ y : K, |(h (x₁ - y.val) - ψ₀ y.val) - (h (x₂ - y.val) - ψ₀ y.val)| ≤
      (L₀ : ℝ) * dist x₁ x₂ := fun y ↦ by
    obtain ⟨yᵢ, hyᵢt, hyᵢ⟩ := mem_iUnion₂.1 (htcov y.property)
    have hδ_le : δ₀ ≤ r yᵢ := Finset.inf'_le r hyᵢt
    have hL_le : L yᵢ ≤ L₀ := Finset.le_sup' L hyᵢt
    have h1 : x₁ - y.val ∈ Metric.ball (x₀ - yᵢ) (2 * r yᵢ) := by
      rw [Metric.mem_ball] at hx₁ hyᵢ ⊢
      calc dist (x₁ - y.val) (x₀ - yᵢ) = ‖(x₁ - x₀) + (yᵢ - y.val)‖ := by
            rw [dist_eq_norm]; congr 1; abel
        _ ≤ dist x₁ x₀ + dist y.val yᵢ := (norm_add_le _ _).trans_eq (by
            rw [dist_eq_norm, dist_eq_norm, norm_sub_rev yᵢ y.val])
        _ < 2 * r yᵢ := by linarith
    have h2 : x₂ - y.val ∈ Metric.ball (x₀ - yᵢ) (2 * r yᵢ) := by
      rw [Metric.mem_ball] at hx₂ hyᵢ ⊢
      calc dist (x₂ - y.val) (x₀ - yᵢ) = ‖(x₂ - x₀) + (yᵢ - y.val)‖ := by
            rw [dist_eq_norm]; congr 1; abel
        _ ≤ dist x₂ x₀ + dist y.val yᵢ := (norm_add_le _ _).trans_eq (by
            rw [dist_eq_norm, dist_eq_norm, norm_sub_rev yᵢ y.val])
        _ < 2 * r yᵢ := by linarith
    have hlip := (hL yᵢ).dist_le_mul _ h1 _ h2
    calc |(h (x₁ - y.val) - ψ₀ y.val) - (h (x₂ - y.val) - ψ₀ y.val)|
        = dist (h (x₁ - y.val)) (h (x₂ - y.val)) := by rw [Real.dist_eq]; congr 1; ring
      _ ≤ (L yᵢ : ℝ) * dist (x₁ - y.val) (x₂ - y.val) := hlip
      _ ≤ (L₀ : ℝ) * dist x₁ x₂ := by
        rw [dist_sub_right]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hL_le) dist_nonneg
  rw [Real.dist_eq, abs_le]
  refine ⟨?_, ?_⟩
  · have : (⨅ y : K, (h (x₂ - y.val) - ψ₀ y.val)) - (L₀ : ℝ) * dist x₁ x₂ ≤
        ⨅ y : K, (h (x₁ - y.val) - ψ₀ y.val) := le_ciInf fun y ↦ by
      linarith [(abs_le.1 (hbd y)).1, ciInf_le (hbb x₂) y]
    linarith
  · have : (⨅ y : K, (h (x₁ - y.val) - ψ₀ y.val)) - (L₀ : ℝ) * dist x₁ x₂ ≤
        ⨅ y : K, (h (x₂ - y.val) - ψ₀ y.val) := le_ciInf fun y ↦ by
      linarith [(abs_le.1 (hbd y)).2, ciInf_le (hbb x₁) y]
    linarith

/-- Any infimum `y ↦ ⨅ x, (c (x, y) - φ x)` of continuous functions bounded below is Borel
measurable (in fact upper semicontinuous). -/
private lemma measurable_ciInf_continuous {X Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y]
    [OpensMeasurableSpace Y] [Nonempty X] {F : X → Y → ℝ}
    (hF_cont : ∀ x, Continuous (F x)) (hF_bb : ∀ y, BddBelow (range fun x ↦ F x y)) :
    Measurable fun y ↦ ⨅ x, F x y := by
  refine measurable_of_Iio fun a ↦ ?_
  have heq : (fun y ↦ ⨅ x, F x y) ⁻¹' Iio a = ⋃ x, {y | F x y < a} := by
    ext y
    simp only [mem_preimage, mem_Iio, mem_iUnion, mem_ofPred_eq]
    exact ⟨fun h ↦ exists_lt_of_ciInf_lt h, fun ⟨x, hx⟩ ↦ (ciInf_le (hF_bb y) x).trans_lt hx⟩
  rw [heq]
  exact (isOpen_iUnion fun x ↦ isOpen_lt (hF_cont x) continuous_const).measurableSet

/-- **Uniqueness of Optimal Couplings for Strictly Convex Costs on Compact Supports.**
If `μ ≪ volume` and `μ, ν` are compactly supported probability measures on a finite-dimensional
real inner product space `E`, and `h : E → ℝ` is nonnegative and strictly convex on `univ`, then
any two optimal couplings of `(μ, ν)` for `(x, y) ↦ ENNReal.ofReal (h (x - y))` are equal. -/
theorem eq_of_isOptimalCoupling_compact_strictConvexOn {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ ν : Measure E} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (hμ_ac : μ ≪ volume)
    {K : Set E} (hK_comp : IsCompact K) (hμK : μ Kᶜ = 0) (hνK : ν Kᶜ = 0)
    {h : E → ℝ} (hh₀ : ∀ z, 0 ≤ h z) (hh_strict : StrictConvexOn ℝ univ h)
    {π₁ π₂ : Measure (E × E)}
    (hπ₁ : TauCeti.IsOptimalCoupling (fun z ↦ ENNReal.ofReal (h (z.1 - z.2))) π₁ μ ν)
    (hπ₂ : TauCeti.IsOptimalCoupling (fun z ↦ ENNReal.ofReal (h (z.1 - z.2))) π₂ μ ν) :
    π₁ = π₂ := by
  classical
  have hK_ne : K.Nonempty := by
    by_contra hne
    rw [Set.not_nonempty_iff_eq_empty] at hne
    simp [hne] at hμK
  have : Nonempty K := hK_ne.to_subtype
  have hh_loc : LocallyLipschitz h := hh_strict.convexOn.locallyLipschitz
  have hh_cont : Continuous h := hh_loc.continuous
  let c₀ : E × E → ℝ := fun z ↦ h (z.1 - z.2)
  have hc₀_cont : Continuous c₀ := hh_cont.comp (continuous_fst.sub continuous_snd)
  obtain ⟨M₀, hM₀⟩ := ((hK_comp.prod hK_comp).image hc₀_cont).bddAbove
  let Cmax : ℝ := max M₀ 0 + 1
  have hCmax_nn : 0 ≤ Cmax := by positivity
  have hCmax_bd : ∀ z ∈ K ×ˢ K, c₀ z ≤ Cmax := fun z hz ↦ by
    linarith [hM₀ (mem_image_of_mem c₀ hz), le_max_left M₀ 0]
  let ctilde : E × E → ℝ := fun z ↦ min (c₀ z) Cmax
  have hct_cont : Continuous ctilde := hc₀_cont.min continuous_const
  have hct_nn : ∀ z, 0 ≤ ctilde z := fun z ↦ le_min (hh₀ _) hCmax_nn
  have hct_bdd : BddAbove (range ctilde) := ⟨Cmax, forall_mem_range.2 fun _ ↦ min_le_right _ _⟩
  obtain ⟨π₀, φ₀, ψ₀, hcert, -, -⟩ :=
    TauCeti.exists_isDualCertificate_of_continuous (μ := μ) (ν := ν) hct_cont hct_nn hct_bdd
  have hfeas₀ : ∀ x y, φ₀ x + ψ₀ y ≤ ctilde (x, y) :=
    (TauCeti.dualFeasible_ofReal_iff hct_nn φ₀ ψ₀).1 hcert.dualFeasible
  have hψ₀_bdd : BddAbove (range ψ₀) := ⟨Cmax - φ₀ 0, forall_mem_range.2 fun y ↦ by
    linarith [hfeas₀ 0 y, min_le_right (c₀ (0, y)) Cmax]⟩
  let ψ : E → EReal := fun y ↦ if y ∈ K then (ψ₀ y : EReal) else ⊥
  let φ : E → EReal := TauCeti.cTransformSymm c₀ ψ
  have hfeas : ∀ x y, φ x + ψ y ≤ (h (x - y) : EReal) :=
    fun x y ↦ TauCeti.cTransformSymm_add_le c₀ ψ x y
  let φr : E → ℝ := fun x ↦ ⨅ y : K, (h (x - y.val) - ψ₀ y.val)
  have hφr_bb : ∀ x, BddBelow (range fun y : K ↦ h (x - y.val) - ψ₀ y.val) := fun x ↦ by
    obtain ⟨Cψ, hCψ⟩ := hψ₀_bdd
    exact ⟨-Cψ, by rintro _ ⟨y, rfl⟩; linarith [hh₀ (x - y.val), hCψ ⟨y.val, rfl⟩]⟩
  have hφ_eq : ∀ x, φ x = (φr x : EReal) := fun x ↦ by
    dsimp only [φ]
    rw [TauCeti.cTransformSymm_apply]
    refine le_antisymm ?_ (le_iInf fun y ↦ ?_)
    · by_contra hlt
      push Not at hlt
      obtain ⟨r, hr1, hr2⟩ := EReal.exists_between_coe_real hlt
      obtain ⟨y, hy⟩ := exists_lt_of_ciInf_lt (EReal.coe_lt_coe_iff.1 hr1)
      have hle := iInf_le (fun y' : E ↦ ((c₀ (x, y') : EReal) - ψ y')) y.val
      simp only [ψ, y.property, ↓reduceIte, c₀, ← EReal.coe_sub] at hle
      exact not_lt_of_ge (hle.trans (EReal.coe_le_coe_iff.2 hy.le)) hr2
    · by_cases hy : y ∈ K
      · simp only [ψ, hy, ↓reduceIte, ← EReal.coe_sub, EReal.coe_le_coe_iff]
        exact ciInf_le (hφr_bb x) ⟨y, hy⟩
      · simp [ψ, hy]
  have hφr_loc : LocallyLipschitz φr := locallyLipschitz_iInf_sub hh_loc hK_comp hK_ne hφr_bb
  have hφ_diff : ∀ᵐ x ∂μ,
      (∀ᶠ x' in 𝓝 x, φ x' ≠ ⊥) ∧ DifferentiableAt ℝ (fun x' ↦ (φ x').toReal) x := by
    have haeμ : ∀ᵐ x ∂μ, DifferentiableAt ℝ φr x := hμ_ac (by
      filter_upwards [hφr_loc.locallyLipschitzOn.ae_differentiableAt_of_mem isOpen_univ
        (μ := (volume : Measure E))] with x hx; exact hx (mem_univ x))
    filter_upwards [haeμ] with x hx
    refine ⟨Eventually.of_forall fun x' ↦ by rw [hφ_eq x']; exact EReal.coe_ne_bot _, ?_⟩
    have hfun : (fun x' ↦ (φ x').toReal) = φr := funext fun x' ↦ by rw [hφ_eq, EReal.toReal_coe]
    rwa [hfun]
  have hsupp : ∀ {σ : Measure (E × E)}, TauCeti.IsCoupling σ μ ν → σ (K ×ˢ K)ᶜ = 0 := by
    intro σ hσ
    have hsub : (K ×ˢ K)ᶜ ⊆ (Kᶜ ×ˢ (univ : Set E)) ∪ ((univ : Set E) ×ˢ Kᶜ) := by
      rintro ⟨x, y⟩ hxy
      simp only [mem_compl_iff, mem_prod, not_and, mem_union, mem_univ, and_true, true_and] at hxy ⊢
      by_cases hx : x ∈ K
      · exact Or.inr (hxy hx)
      · exact Or.inl hx
    refine measure_mono_null hsub (measure_union_null ?_ ?_)
    · rw [Set.prod_univ, ← Measure.fst_apply hK_comp.isClosed.measurableSet.compl, hσ.fst_eq]
      exact hμK
    · rw [Set.univ_prod, ← Measure.snd_apply hK_comp.isClosed.measurableSet.compl, hσ.snd_eq]
      exact hνK
  have hcon : ∀ {σ : Measure (E × E)},
      TauCeti.IsOptimalCoupling (fun z ↦ ENNReal.ofReal (c₀ z)) σ μ ν →
      ∀ᵐ z ∂σ, z ∈ TauCeti.contactSet c₀ φ ψ := fun {σ} hσ ↦ by
    have hσ_supp : σ (K ×ˢ K)ᶜ = 0 := hsupp hσ.toIsCoupling
    have hcost_eq : ∀ {τ : Measure (E × E)}, τ (K ×ˢ K)ᶜ = 0 →
        ∫⁻ z, ENNReal.ofReal (c₀ z) ∂τ = ∫⁻ z, ENNReal.ofReal (ctilde z) ∂τ := fun {τ} hτ ↦
      lintegral_congr_ae ((ae_iff.2 hτ).mono fun z hz ↦ by
        simp only [ctilde, min_eq_left (hCmax_bd z hz)])
    have hσ_ct : TauCeti.IsOptimalCoupling (fun z ↦ ENNReal.ofReal (ctilde z)) σ μ ν := by
      refine ⟨hσ.toIsCoupling, le_antisymm ?_
        (TauCeti.transportCost_le_lintegral hσ.toIsCoupling _)⟩
      calc ∫⁻ z, ENNReal.ofReal (ctilde z) ∂σ
          = ∫⁻ z, ENNReal.ofReal (c₀ z) ∂σ := (hcost_eq hσ_supp).symm
        _ ≤ ∫⁻ z, ENNReal.ofReal (c₀ z) ∂π₀ := hσ.lintegral_le hcert.toIsCoupling
        _ = ∫⁻ z, ENNReal.ofReal (ctilde z) ∂π₀ := hcost_eq (hsupp hcert.toIsCoupling)
        _ = TauCeti.transportCost (fun z ↦ ENNReal.ofReal (ctilde z)) μ ν :=
          hcert.isOptimalCoupling.lintegral_eq
    have hσ_cert := hcert.of_isOptimalCoupling hct_cont.measurable.ennreal_ofReal.aemeasurable hσ_ct
    filter_upwards [ae_iff.2 hσ_supp, hσ_cert.ae_mem_dualContactSet] with z hzK hzcon
    have hzeq : φ₀ z.1 + ψ₀ z.2 = ctilde z := by
      have := TauCeti.toReal_eq_of_mem_dualContactSet hzcon
      rw [ENNReal.toReal_ofReal (hct_nn z)] at this; exact this.symm
    have hct_eq : ctilde z = c₀ z := min_eq_left (hCmax_bd z hzK)
    have hφ_le : φr z.1 ≤ φ₀ z.1 := by
      have := ciInf_le (hφr_bb z.1) ⟨z.2, hzK.2⟩; dsimp only [c₀] at hct_eq ⊢; linarith
    have hφ_ge : φ₀ z.1 ≤ φr z.1 := le_ciInf fun y ↦ by
      have := (hfeas₀ z.1 y.val).trans (min_le_left _ _); dsimp only [c₀] at this; linarith
    rw [TauCeti.mem_contactSet_iff, hφ_eq]
    simp only [ψ, hzK.2, ↓reduceIte, ← EReal.coe_add, EReal.coe_eq_coe_iff]
    linarith
  have : IsFiniteMeasure π₁ := hπ₁.toIsCoupling.isFiniteMeasure
  exact hπ₁.toIsCoupling.eq_of_ae_mem_contactSet_of_strictConvexOn hπ₂.toIsCoupling
    hh_strict hfeas hφ_diff (hcon hπ₁) (hcon hπ₂)

/-- Two-point no-crossing for any strictly convex displacement cost `h`: if `(x₁, y₁)` and
`(x₂, y₂)` satisfy `h (x₁ - y₁) + h (x₂ - y₂) ≤ h (x₁ - y₂) + h (x₂ - y₁)` and meet at time
`t ∈ (0, 1)`, then `x₁ = x₂` and `y₁ = y₂`. -/
private lemma eq_of_swap_le_of_smul_add_smul_eq {E : Type*} [AddCommGroup E] [Module ℝ E]
    {h : E → ℝ} (hh : StrictConvexOn ℝ univ h)
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) {x₁ y₁ x₂ y₂ : E}
    (hswap : h (x₁ - y₁) + h (x₂ - y₂) ≤ h (x₁ - y₂) + h (x₂ - y₁))
    (hmeet : (1 - t) • x₁ + t • y₁ = (1 - t) • x₂ + t • y₂) :
    x₁ = x₂ ∧ y₁ = y₂ := by
  have ht0 : 0 < t := ht.1
  have ht1 : 0 < 1 - t := sub_pos.2 ht.2
  have hsum : t + (1 - t) = 1 := by ring
  have h1 : x₁ - y₂ = t • (x₁ - y₁) + (1 - t) • (x₂ - y₂) := by
    have hsub : (1 - t) • x₂ - t • y₁ = (1 - t) • x₁ - t • y₂ := by
      have : (1 - t) • x₁ + t • y₁ - t • y₁ - t • y₂ =
          (1 - t) • x₂ + t • y₂ - t • y₁ - t • y₂ := by rw [hmeet]
      abel_nf at this ⊢; exact this.symm
    calc x₁ - y₂ = t • x₁ + (1 - t) • x₁ - t • y₂ - (1 - t) • y₂ := by module
      _ = t • x₁ + ((1 - t) • x₁ - t • y₂) - (1 - t) • y₂ := by abel
      _ = t • x₁ + ((1 - t) • x₂ - t • y₁) - (1 - t) • y₂ := by rw [hsub]
      _ = t • (x₁ - y₁) + (1 - t) • (x₂ - y₂) := by module
  have h2 : x₂ - y₁ = (1 - t) • (x₁ - y₁) + t • (x₂ - y₂) := by
    have hsub : (1 - t) • x₁ - t • y₂ = (1 - t) • x₂ - t • y₁ := by
      have : (1 - t) • x₁ + t • y₁ - t • y₁ - t • y₂ =
          (1 - t) • x₂ + t • y₂ - t • y₁ - t • y₂ := by rw [hmeet]
      abel_nf at this ⊢; exact this
    calc x₂ - y₁ = (1 - t) • x₂ + t • x₂ - (1 - t) • y₁ - t • y₁ := by module
      _ = ((1 - t) • x₂ - t • y₁) + t • x₂ - (1 - t) • y₁ := by abel
      _ = ((1 - t) • x₁ - t • y₂) + t • x₂ - (1 - t) • y₁ := by rw [hsub]
      _ = (1 - t) • (x₁ - y₁) + t • (x₂ - y₂) := by module
  have hdiff_eq : x₁ - y₁ = x₂ - y₂ := by
    by_contra hne
    have hs1 := hh.2 (mem_univ (x₁ - y₁)) (mem_univ (x₂ - y₂)) hne ht0 ht1 hsum
    have hs2 := hh.2 (mem_univ (x₁ - y₁)) (mem_univ (x₂ - y₂)) hne ht1 ht0 (by ring)
    simp only [smul_eq_mul] at hs1 hs2
    rw [← h1] at hs1; rw [← h2] at hs2
    linarith
  have hx : x₁ = x₂ := by
    have : x₁ - t • (x₁ - y₁) = x₂ - t • (x₂ - y₂) := by
      calc x₁ - t • (x₁ - y₁) = (1 - t) • x₁ + t • y₁ := by module
        _ = (1 - t) • x₂ + t • y₂ := hmeet
        _ = x₂ - t • (x₂ - y₂) := by module
    rw [hdiff_eq] at this
    exact sub_left_injective this
  refine ⟨hx, ?_⟩
  rw [hx] at hdiff_eq
  exact sub_right_injective hdiff_eq

end Helpers

section SmoothStrongConvex

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
private lemma norm_sq_convex_comb (x y : E) {a b : ℝ} (hab : a + b = 1) :
    ‖a • x + b • y‖ ^ 2 = a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 - (a * b) * ‖x - y‖ ^ 2 := by
  have ha1 : a = 1 - b := by linarith
  have hcomm : ⟪y, x⟫_ℝ = ⟪x, y⟫_ℝ := real_inner_comm x y
  rw [← real_inner_self_eq_norm_sq (a • x + b • y)]
  simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
    real_inner_self_eq_norm_sq, starRingEnd_apply, star_trivial, hcomm]
  have hsub : ‖x - y‖ ^ 2 = ‖x‖ ^ 2 - 2 * ⟪x, y⟫_ℝ + ‖y‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq (x - y), inner_sub_left, inner_sub_right, inner_sub_right,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hcomm]
    ring
  rw [hsub]; subst ha1; ring

omit [FiniteDimensional ℝ E] in
private lemma strictConvexOn_of_sub_quad_convexOn {h : E → ℝ} {lam : ℝ} (hlam : 0 < lam)
    (hconv : ConvexOn ℝ univ fun z ↦ h z - (lam / 2) * ‖z‖ ^ 2) :
    StrictConvexOn ℝ univ h := by
  refine ⟨convex_univ, fun x _ y _ hxy a b ha hb hab ↦ ?_⟩
  have hc := hconv.2 (mem_univ x) (mem_univ y) ha.le hb.le hab
  simp only [smul_eq_mul] at hc ⊢
  rw [norm_sq_convex_comb x y hab] at hc
  have hpos : 0 < (lam / 2) * (a * b) * ‖x - y‖ ^ 2 := by
    have hnorm : 0 < ‖x - y‖ := norm_sub_pos_iff.mpr hxy
    positivity
  linarith

omit [FiniteDimensional ℝ E] in
private lemma strongConvexOn_of_sub_quad_convexOn {h : E → ℝ} {lam : ℝ}
    (hconv : ConvexOn ℝ univ fun z ↦ h z - (lam / 2) * ‖z‖ ^ 2) :
    StrongConvexOn univ lam h := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have hc := hconv.2 (mem_univ x) (mem_univ y) ha hb hab
  simp only [smul_eq_mul] at hc ⊢
  rw [norm_sq_convex_comb x y hab] at hc
  linarith

/-- For a `C²` function `h : E → ℝ` whose quadratic shift `h z - (lam / 2) * ‖z‖²` is convex with
`lam > 0`, the Hessian `fderiv ℝ (∇ h) z` is symmetric and strictly positive (`lam`-coercive),
hence invertible, and `∇ h` has a global `C¹` inverse `G : E → E` with derivative
`(fderiv ℝ (∇ h) (G q))⁻¹`. -/
private lemma exists_inverse_gradient_hasFDerivAt {h : E → ℝ} {lam : ℝ} (hlam : 0 < lam)
    (hh_c2 : ContDiff ℝ 2 h) (hconv : ConvexOn ℝ univ fun z ↦ h z - (lam / 2) * ‖z‖ ^ 2) :
    ∃ G : E → E, Continuous G ∧ (∀ z, G (∇ h z) = z) ∧ (∀ q, ∇ h (G q) = q) ∧
      ∀ z : E, ∃ P : E ≃L[ℝ] E,
        (P : E →L[ℝ] E) = fderiv ℝ (∇ h) z ∧
        ((P : E →L[ℝ] E) : E →ₗ[ℝ] E).IsPositive ∧
        (∀ v : E, lam * ‖v‖ ^ 2 ≤ ⟪P v, v⟫_ℝ) ∧
        HasFDerivAt G (P.symm : E →L[ℝ] E) (∇ h z) := by
  have hh_diff : Differentiable ℝ h := hh_c2.differentiable (by norm_num)
  have hgrad_c1 : ContDiff ℝ 1 (∇ h) := hh_c2.gradient_right (by norm_num)
  have hgrad_diff : Differentiable ℝ (∇ h) := hgrad_c1.differentiable (by norm_num)
  have hstrong : StrongConvexOn univ lam h := strongConvexOn_of_sub_quad_convexOn hconv
  have hmono : ∀ z₁ z₂ : E, lam * ‖z₁ - z₂‖ ^ 2 ≤ ⟪∇ h z₁ - ∇ h z₂, z₁ - z₂⟫_ℝ := fun z₁ z₂ ↦ by
    have h1 := hstrong.add_add_le_of_hasFDerivWithinAt (mem_univ z₁) (mem_univ z₂)
      (hh_diff z₁).hasGradientAt.hasFDerivAt.hasFDerivWithinAt
    have h2 := hstrong.add_add_le_of_hasFDerivWithinAt (mem_univ z₂) (mem_univ z₁)
      (hh_diff z₂).hasGradientAt.hasFDerivAt.hasFDerivWithinAt
    simp only [InnerProductSpace.toDual_apply_apply] at h1 h2
    rw [norm_sub_rev z₂ z₁] at h1
    have h3 : ⟪∇ h z₁, z₂ - z₁⟫_ℝ + ⟪∇ h z₂, z₁ - z₂⟫_ℝ = -⟪∇ h z₁ - ∇ h z₂, z₁ - z₂⟫_ℝ := by
      rw [← neg_sub z₁ z₂, inner_neg_right, inner_sub_left]; ring
    linarith
  have hlip_lower : ∀ z₁ z₂ : E, lam * ‖z₁ - z₂‖ ≤ ‖∇ h z₁ - ∇ h z₂‖ := fun z₁ z₂ ↦ by
    by_cases hne : z₁ = z₂
    · simp [hne]
    have hpos : 0 < ‖z₁ - z₂‖ := norm_sub_pos_iff.mpr hne
    have hcs : ⟪∇ h z₁ - ∇ h z₂, z₁ - z₂⟫_ℝ ≤ ‖∇ h z₁ - ∇ h z₂‖ * ‖z₁ - z₂‖ :=
      real_inner_le_norm _ _
    have hle : lam * ‖z₁ - z₂‖ ^ 2 ≤ ‖∇ h z₁ - ∇ h z₂‖ * ‖z₁ - z₂‖ := (hmono z₁ z₂).trans hcs
    nlinarith
  have hsurj : Function.Surjective (∇ h) := fun q ↦ by
    let ψ : E → ℝ := fun z ↦ h z - ⟪q, z⟫_ℝ
    have hψ_cont : Continuous ψ :=
      hh_diff.continuous.sub ((InnerProductSpace.toDual ℝ E q).continuous)
    let R : ℝ := (2 / lam) * (‖∇ h 0 - q‖ + 1)
    have hR_pos : 0 < R := by positivity
    have hcoerc : ∀ z : E, R < ‖z‖ → ψ 0 < ψ z := fun z hz ↦ by
      have h1 := hstrong.add_add_le_of_hasFDerivWithinAt (mem_univ (0 : E)) (mem_univ z)
        (hh_diff 0).hasGradientAt.hasFDerivAt.hasFDerivWithinAt
      simp only [InnerProductSpace.toDual_apply_apply, sub_zero] at h1
      have hcs : -‖∇ h 0 - q‖ * ‖z‖ ≤ ⟪∇ h 0 - q, z⟫_ℝ := by
        have := neg_le_of_abs_le (abs_real_inner_le_norm (∇ h 0 - q) z)
        linarith
      have hdiff_eq : ⟪∇ h 0, z⟫_ℝ - ⟪q, z⟫_ℝ = ⟪∇ h 0 - q, z⟫_ℝ := (inner_sub_left _ _ _).symm
      have hquad : ‖∇ h 0 - q‖ * ‖z‖ < (lam / 2) * ‖z‖ ^ 2 := by
        have hnz : 0 < ‖z‖ := hR_pos.trans hz
        have hlt : ‖∇ h 0 - q‖ < (lam / 2) * ‖z‖ := by
          have : (lam / 2) * R = ‖∇ h 0 - q‖ + 1 := by
            dsimp only [R]; field_simp [hlam.ne']
          nlinarith
        nlinarith
      dsimp only [ψ]
      rw [inner_zero_right, sub_zero]
      linarith
    obtain ⟨z₀, _, hz₀_min⟩ :=
      (isCompact_closedBall (0 : E) R).exists_isMinOn
        ⟨0, Metric.mem_closedBall_self hR_pos.le⟩ hψ_cont.continuousOn
    have hglobal : IsMinOn ψ univ z₀ := fun z _ ↦ by
      by_cases hle : ‖z‖ ≤ R
      · exact hz₀_min (by simpa [Metric.mem_closedBall, dist_eq_norm] using hle)
      · have h0 := hz₀_min (Metric.mem_closedBall_self hR_pos.le)
        exact h0.trans (hcoerc z (lt_of_not_ge hle)).le
    have hgrad_ψ : HasGradientAt ψ (∇ h z₀ - q) z₀ :=
      hasGradientAt_sub' (hh_diff z₀).hasGradientAt
        (TauCeti.hasGradientAt_inner_const_left (𝕜 := ℝ) q z₀)
    have hfderiv_zero : fderiv ℝ ψ z₀ = 0 := (hglobal.isLocalMin Filter.univ_mem).fderiv_eq_zero
    have hgrad_zero : ∇ h z₀ - q = 0 := by
      have := hgrad_ψ.gradient
      rw [gradient, hfderiv_zero, map_zero] at this
      exact this.symm
    exact ⟨z₀, sub_eq_zero.1 hgrad_zero⟩
  choose G hG_right using hsurj
  have hG_left : ∀ z, G (∇ h z) = z := fun z ↦ by
    have h0 := hlip_lower (G (∇ h z)) z
    rw [hG_right, sub_self, norm_zero] at h0
    have hnorm0 : ‖G (∇ h z) - z‖ = 0 :=
      le_antisymm (nonpos_of_mul_nonpos_right h0 hlam) (norm_nonneg _)
    exact sub_eq_zero.1 (norm_eq_zero.1 hnorm0)
  have hG_lip : LipschitzWith ⟨lam⁻¹, inv_nonneg.2 hlam.le⟩ G :=
    LipschitzWith.of_dist_le_mul fun q₁ q₂ ↦ by
      rw [dist_eq_norm, dist_eq_norm]
      have h0 := hlip_lower (G q₁) (G q₂)
      rw [hG_right, hG_right] at h0
      exact (le_inv_mul_iff₀ hlam).2 h0
  refine ⟨G, hG_lip.continuous, hG_left, hG_right, fun z ↦ ?_⟩
  let P₀ : E →L[ℝ] E := fderiv ℝ (∇ h) z
  have hP₀_fderiv : HasFDerivAt (∇ h) P₀ z := (hgrad_diff z).hasFDerivAt
  have hP₀_symm : (P₀ : E →ₗ[ℝ] E).IsSymmetric :=
    TauCeti.isSymmetric_of_hasFDerivAt_gradient (Eventually.of_forall hh_diff) hP₀_fderiv
  have hP₀_coerc : ∀ v : E, lam * ‖v‖ ^ 2 ≤ ⟪P₀ v, v⟫_ℝ := fun v ↦ by
    have hline : HasDerivAt (fun t : ℝ ↦ z + t • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add z
    have hφ : HasDerivAt (fun t : ℝ ↦ ⟪∇ h (z + t • v), v⟫_ℝ) ⟪P₀ v, v⟫_ℝ 0 := by
      have h1 := ((innerSL ℝ v).hasFDerivAt.comp_hasDerivAt 0
        (hP₀_fderiv.comp_hasDerivAt_of_eq 0 hline (by simp)))
      simpa only [Function.comp_def, innerSL_apply_apply, real_inner_comm] using h1
    have hslope : ∀ᶠ t in 𝓝[>] (0 : ℝ),
        lam * ‖v‖ ^ 2 ≤ t⁻¹ • (⟪∇ h (z + (0 + t) • v), v⟫_ℝ - ⟪∇ h (z + (0 : ℝ) • v), v⟫_ℝ) := by
      filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      have hm := hmono (z + t • v) z
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.le,
        inner_smul_right, inner_sub_left] at hm
      simp only [zero_add, zero_smul, add_zero, smul_eq_mul]
      rw [le_inv_mul_iff₀ ht]
      nlinarith
    exact ge_of_tendsto hφ.tendsto_slope_zero_right hslope
  have hP₀_pos : (P₀ : E →ₗ[ℝ] E).IsPositive :=
    ⟨hP₀_symm, fun v ↦ (by positivity : (0 : ℝ) ≤ lam * ‖v‖ ^ 2).trans (hP₀_coerc v)⟩
  have hP₀_inj : Function.Injective P₀ := fun v₁ v₂ hv ↦ by
    have h0 := hP₀_coerc (v₁ - v₂)
    rw [map_sub, hv, sub_self, inner_zero_left] at h0
    have hsq : ‖v₁ - v₂‖ ^ 2 = 0 :=
      le_antisymm (nonpos_of_mul_nonpos_right h0 hlam) (sq_nonneg _)
    exact sub_eq_zero.1 (norm_eq_zero.1 (sq_eq_zero_iff.1 hsq))
  let P_lin : E ≃ₗ[ℝ] E :=
    LinearEquiv.ofBijective (P₀ : E →ₗ[ℝ] E)
      ⟨hP₀_inj, LinearMap.injective_iff_surjective.1 hP₀_inj⟩
  let P : E ≃L[ℝ] E := P_lin.toContinuousLinearEquiv
  have hP_coe : (P : E →L[ℝ] E) = P₀ := by ext v; rfl
  have hG_fderiv : HasFDerivAt G (P.symm : E →L[ℝ] E) (∇ h z) := by
    have hP_fderiv : HasFDerivAt (∇ h) (P : E →L[ℝ] E) (G (∇ h z)) := by
      rw [hG_left z, hP_coe]; exact hP₀_fderiv
    exact hP_fderiv.of_local_left_inverse hG_lip.continuous.continuousAt
      (Eventually.of_forall hG_right)
  exact ⟨P, hP_coe, hP_coe ▸ hP₀_pos, fun v ↦ by
    change lam * ‖v‖ ^ 2 ≤ ⟪(P : E →L[ℝ] E) v, v⟫_ℝ; rw [hP_coe]; exact hP₀_coerc v, hG_fderiv⟩

/-- Semi-concavity of the `c`-transform: if `h : E → ℝ` is `C²` with `‖fderiv ℝ (∇ h)‖ ≤ Λ` on
`closedBall 0 (2 * R + 2)`, and `K = closedBall 0 R`, then
`u x = (Λ / 2) * ‖x‖² - ⨅ y : K, (h (x - y) - ψ₀ y)` is convex on `ball 0 (R + 1)`. -/
private lemma convexOn_half_smul_norm_sq_sub_cTransform {h : E → ℝ} (hh_c2 : ContDiff ℝ 2 h)
    {R Λ : ℝ} (hR : 0 < R) (hΛ_bound : ∀ z ∈ Metric.closedBall (0 : E) (2 * R + 2),
      ‖fderiv ℝ (∇ h) z‖ ≤ Λ)
    {ψ₀ : E → ℝ} (hψ_bdd : BddAbove (range ψ₀)) :
    let K : Set E := Metric.closedBall 0 R
    ConvexOn ℝ (Metric.ball (0 : E) (R + 1))
      fun x ↦ (Λ / 2) * ‖x‖ ^ 2 - ⨅ y : K, (h (x - y) - ψ₀ y) := by
  intro K
  have hh_diff : Differentiable ℝ h := hh_c2.differentiable (by norm_num)
  have hgrad_c1 : ContDiff ℝ 1 (∇ h) := hh_c2.gradient_right (by norm_num)
  have hgrad_diff : Differentiable ℝ (∇ h) := hgrad_c1.differentiable (by norm_num)
  have hK_ne : K.Nonempty := ⟨0, Metric.mem_closedBall_self hR.le⟩
  have : Nonempty K := hK_ne.to_subtype
  have hK_comp : IsCompact K := isCompact_closedBall 0 R
  have hw_conv : ∀ y : K, ConvexOn ℝ (Metric.ball (0 : E) (R + 1))
      fun x ↦ (Λ / 2) * ‖x‖ ^ 2 - h (x - y.val) + ψ₀ y.val := fun y ↦ by
    have hw_diff : ∀ x ∈ Metric.ball (0 : E) (R + 1),
        DifferentiableAt ℝ (fun x' ↦ (Λ / 2) * ‖x'‖ ^ 2 - h (x' - y.val) + ψ₀ y.val) x := fun x _ ↦
      (((TauCeti.hasGradientAt_mul_norm_sq_add Λ (0 : ℝ) x).differentiableAt.congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ by simp)).sub
        ((hh_diff (x - y.val)).comp x ((differentiableAt_id).sub (differentiableAt_const _)))).add
        (differentiableAt_const _)
    have hw_grad : (∇ fun x' ↦ (Λ / 2) * ‖x'‖ ^ 2 - h (x' - y.val) + ψ₀ y.val) =
        fun x' ↦ Λ • x' - ∇ h (x' - y.val) := funext fun x' ↦ by
      have h1 : HasGradientAt (fun z ↦ (Λ / 2) * ‖z‖ ^ 2) (Λ • x') x' := by
        simpa using TauCeti.hasGradientAt_mul_norm_sq_add Λ (0 : ℝ) x'
      have h2 : HasGradientAt (fun z ↦ h (z - y.val)) (∇ h (x' - y.val)) x' :=
        hasGradientAt_sub_const_arg (hh_diff (x' - y.val))
      exact (hasGradientAt_add_const' (ψ₀ y.val) (hasGradientAt_sub' h1 h2)).gradient
    refine TauCeti.convexOn_of_hasFDerivAt_gradient (convex_ball 0 (R + 1)) Metric.isOpen_ball
      hw_diff (H := fun x ↦ Λ • ContinuousLinearMap.id ℝ E - fderiv ℝ (∇ h) (x - y.val))
      (fun x _ ↦ ?_) (fun x hx v ↦ ?_)
    · rw [hw_grad]
      have h1 : HasFDerivAt (fun x' : E ↦ Λ • x') (Λ • ContinuousLinearMap.id ℝ E) x :=
        (hasFDerivAt_id x).const_smul Λ
      have h2 : HasFDerivAt (fun x' : E ↦ ∇ h (x' - y.val)) (fderiv ℝ (∇ h) (x - y.val)) x := by
        have hf := (hgrad_diff (x - y.val)).hasFDerivAt.comp x
          ((hasFDerivAt_id x).sub (hasFDerivAt_const y.val x))
        simpa [Function.comp_def] using hf
      exact h1.sub h2
    · have hxy_mem : x - y.val ∈ Metric.closedBall (0 : E) (2 * R + 2) := by
        rw [Metric.mem_closedBall, dist_zero_right]
        have hx' : ‖x‖ < R + 1 := by simpa [Metric.mem_ball, dist_zero_right] using hx
        have hy' : ‖y.val‖ ≤ R := by
          have hyK : y.val ∈ Metric.closedBall (0 : E) R := y.property
          rwa [Metric.mem_closedBall, dist_zero_right] at hyK
        calc ‖x - y.val‖ ≤ ‖x‖ + ‖y.val‖ := norm_sub_le _ _
          _ ≤ 2 * R + 2 := by linarith
      have hnorm_le : ‖fderiv ℝ (∇ h) (x - y.val) v‖ ≤ Λ * ‖v‖ :=
        (ContinuousLinearMap.le_opNorm _ v).trans
          (mul_le_mul_of_nonneg_right (hΛ_bound _ hxy_mem) (norm_nonneg v))
      have hcs : ⟪fderiv ℝ (∇ h) (x - y.val) v, v⟫_ℝ ≤ Λ * ‖v‖ ^ 2 := by
        calc ⟪fderiv ℝ (∇ h) (x - y.val) v, v⟫_ℝ
            ≤ ‖fderiv ℝ (∇ h) (x - y.val) v‖ * ‖v‖ := real_inner_le_norm _ _
          _ ≤ (Λ * ‖v‖) * ‖v‖ := mul_le_mul_of_nonneg_right hnorm_le (norm_nonneg v)
          _ = Λ * ‖v‖ ^ 2 := by ring
      change 0 ≤ ⟪Λ • v - fderiv ℝ (∇ h) (x - y.val) v, v⟫_ℝ
      rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
      linarith
  obtain ⟨Cψ, hCψ⟩ := hψ_bdd
  have hrew : (fun x : E ↦ (Λ / 2) * ‖x‖ ^ 2 - ⨅ y : K, (h (x - y) - ψ₀ y)) =
      fun x ↦ ⨆ y : K, ((Λ / 2) * ‖x‖ ^ 2 - h (x - y.val) + ψ₀ y.val) := funext fun x ↦ by
    have hb : BddBelow (range fun y : K ↦ h (x - y.val) - ψ₀ y.val) := by
      have hcont : Continuous fun y : K ↦ h (x - y.val) :=
        hh_diff.continuous.comp (continuous_const.sub continuous_subtypeVal)
      have : CompactSpace K := isCompact_iff_compactSpace.1 hK_comp
      obtain ⟨m, hm⟩ := (isCompact_univ.image hcont).bddBelow
      exact ⟨m - Cψ, by rintro _ ⟨y, rfl⟩; linarith [hm ⟨y, mem_univ _, rfl⟩, hCψ ⟨y.val, rfl⟩]⟩
    have hbu : BddAbove (range fun y : K ↦ (Λ / 2) * ‖x‖ ^ 2 - h (x - y.val) + ψ₀ y.val) := by
      obtain ⟨m, hm⟩ := hb
      exact ⟨(Λ / 2) * ‖x‖ ^ 2 - m, by
        rintro _ ⟨y, rfl⟩; have := hm ⟨y, rfl⟩; dsimp only at this; linarith⟩
    refine le_antisymm ?_ ?_
    · rw [sub_le_iff_le_add, ← sub_le_iff_le_add']
      refine le_ciInf fun y ↦ ?_
      have := le_ciSup hbu y
      linarith
    · refine ciSup_le fun y ↦ ?_
      have := ciInf_le hb y
      linarith
  rw [hrew]
  refine ⟨convex_ball 0 (R + 1), fun x₁ hx₁ x₂ hx₂ a b ha hb hab ↦ ?_⟩
  have hbu (x : E) : BddAbove (range fun y : K ↦ (Λ / 2) * ‖x‖ ^ 2 - h (x - y.val) + ψ₀ y.val) := by
    have hcont : Continuous fun y : K ↦ h (x - y.val) :=
      hh_diff.continuous.comp (continuous_const.sub continuous_subtypeVal)
    have : CompactSpace K := isCompact_iff_compactSpace.1 hK_comp
    obtain ⟨m, hm⟩ := (isCompact_univ.image hcont).bddBelow
    exact ⟨(Λ / 2) * ‖x‖ ^ 2 - m + Cψ, by
      rintro _ ⟨y, rfl⟩; linarith [hm ⟨y, mem_univ _, rfl⟩, hCψ ⟨y.val, rfl⟩]⟩
  refine ciSup_le fun y ↦ ?_
  have h1 := (hw_conv y).2 hx₁ hx₂ ha hb hab
  simp only [smul_eq_mul] at h1 ⊢
  calc (Λ / 2) * ‖a • x₁ + b • x₂‖ ^ 2 - h (a • x₁ + b • x₂ - y.val) + ψ₀ y.val
      ≤ a * ((Λ / 2) * ‖x₁‖ ^ 2 - h (x₁ - y.val) + ψ₀ y.val) +
        b * ((Λ / 2) * ‖x₂‖ ^ 2 - h (x₂ - y.val) + ψ₀ y.val) := h1
    _ ≤ a * (⨆ y' : K, ((Λ / 2) * ‖x₁‖ ^ 2 - h (x₁ - y'.val) + ψ₀ y'.val)) +
        b * (⨆ y' : K, ((Λ / 2) * ‖x₂‖ ^ 2 - h (x₂ - y'.val) + ψ₀ y'.val)) :=
      add_le_add (mul_le_mul_of_nonneg_left (le_ciSup (hbu x₁) y) ha)
        (mul_le_mul_of_nonneg_left (le_ciSup (hbu x₂) y) hb)

/-- Second-order nonnegativity at a minimum of `x' ↦ h (x' - y) - φr x'`. -/
private lemma inner_hessian_sub_nonneg_of_min {h φr : E → ℝ} (hh_c2 : ContDiff ℝ 2 h)
    (hh_conv : ConvexOn ℝ univ h) {Λ : ℝ} {x y : E} {A : E →L[ℝ] E} {u_grad : E}
    (hmin : ∀ x' : E, h (x - y) - φr x ≤ h (x' - y) - φr x')
    (hgrad_eq : ∇ h (x - y) = Λ • x - u_grad)
    (hu_exp : (fun x' ↦ ((Λ / 2) * ‖x'‖ ^ 2 - φr x') - ((Λ / 2) * ‖x‖ ^ 2 - φr x) -
      ⟪u_grad, x' - x⟫_ℝ - ⟪A (x' - x), x' - x⟫_ℝ / 2) =o[𝓝 x] fun x' ↦ ‖x' - x‖ ^ 2)
    (v : E) :
    0 ≤ ⟪(fderiv ℝ (∇ h) (x - y) - (Λ • ContinuousLinearMap.id ℝ E - A)) v, v⟫_ℝ := by
  have hh_diff : Differentiable ℝ h := hh_c2.differentiable (by norm_num)
  have hgrad_c1 : ContDiff ℝ 1 (∇ h) := hh_c2.gradient_right (by norm_num)
  have hgrad_diff : Differentiable ℝ (∇ h) := hgrad_c1.differentiable (by norm_num)
  let P : E →L[ℝ] E := fderiv ℝ (∇ h) (x - y)
  have hh_subdiff : ∀ z : E, TauCeti.subdifferential (innerₗ E) (fun w ↦ (h w : EReal)) z =
      {∇ h z} := fun z ↦ by
    have hmem : ∇ h z ∈ TauCeti.subdifferential (innerₗ E) (fun w ↦ (h w : EReal)) z := by
      refine (TauCeti.mem_subdifferential_coe_iff (innerₗ E) h).2 fun w ↦ ?_
      rw [innerₗ_apply_apply, real_inner_comm]
      have hconv_s : StrongConvexOn univ 0 h :=
        ⟨convex_univ, fun x₁ _ x₂ _ a b ha hb hab ↦ by
          simpa using hh_conv.2 (mem_univ x₁) (mem_univ x₂) ha hb hab⟩
      have h1 := hconv_s.add_add_le_of_hasFDerivWithinAt (mem_univ z) (mem_univ w)
        (hh_diff z).hasGradientAt.hasFDerivAt.hasFDerivWithinAt
      simp only [InnerProductSpace.toDual_apply_apply, zero_div, zero_mul, add_zero] at h1
      exact h1
    refine Set.eq_singleton_iff_unique_mem.2 ⟨hmem, fun p hp ↦ ?_⟩
    have hle : ∀ w, h z + ⟪w - z, p⟫_ℝ ≤ h w := fun w ↦ by
      have hw := (TauCeti.mem_subdifferential_coe_iff (innerₗ E) h).1 hp w
      simpa only [innerₗ_apply_apply, ← EReal.coe_sub, ← EReal.coe_add, EReal.coe_le_coe_iff]
        using hw
    have hmin_p : IsMinOn (fun w ↦ h w - ⟪p, w⟫_ℝ) univ z := by
      rw [isMinOn_iff]
      intro w _
      have := hle w
      rw [inner_sub_left, real_inner_comm p w, real_inner_comm p z] at this
      linarith
    have hfd : fderiv ℝ (fun w ↦ h w - ⟪p, w⟫_ℝ) z = 0 :=
      (hmin_p.isLocalMin Filter.univ_mem).fderiv_eq_zero
    have hgr : HasGradientAt (fun w ↦ h w - ⟪p, w⟫_ℝ) (∇ h z - p) z :=
      hasGradientAt_sub' (hh_diff z).hasGradientAt
        (TauCeti.hasGradientAt_inner_const_left (𝕜 := ℝ) p z)
    have h0 : ∇ h z - p = 0 := by
      have := hgr.gradient; rw [gradient, hfd, map_zero] at this; exact this.symm
    exact (sub_eq_zero.1 h0).symm
  have hh_exp_z :
      (fun z' ↦ h z' - h (x - y) - ⟪∇ h (x - y), z' - (x - y)⟫_ℝ -
        ⟪P (z' - (x - y)), z' - (x - y)⟫_ℝ / 2) =o[𝓝 (x - y)] fun z' ↦ ‖z' - (x - y)‖ ^ 2 := by
    have h1 := TauCeti.isLittleO_of_isLittleO_subdifferentialNhds
      (f := fun w ↦ (h w : EReal)) (x := x - y) (y := ∇ h (x - y)) (A := P)
      (Eventually.of_forall fun z' ↦ by rw [hh_subdiff z']; exact singleton_nonempty _)
      (TauCeti.isLittleO_subdifferentialNhds_iff.2 fun ε hε ↦ by
        filter_upwards [(hgrad_diff (x - y)).hasFDerivAt.isLittleO.bound hε] with z' hz' y' hy'
        rw [hh_subdiff z', mem_singleton_iff] at hy'
        subst hy'
        simpa [P, sub_sub] using hz')
    simpa only [EReal.toReal_coe] using h1
  by_cases hv : v = 0
  · simp [hv]
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.2 hv
  have ht_x : Tendsto (fun t : ℝ ↦ x + t • v) (𝓝[>] (0 : ℝ)) (𝓝 x) :=
    (Continuous.tendsto' (by fun_prop) 0 x (by simp)).mono_left nhdsWithin_le_nhds
  have ht_z : Tendsto (fun t : ℝ ↦ x + t • v - y) (𝓝[>] (0 : ℝ)) (𝓝 (x - y)) :=
    (Continuous.tendsto' (by fun_prop) 0 (x - y) (by simp)).mono_left nhdsWithin_le_nhds
  have h1 : (fun t : ℝ ↦ h (x + t • v - y) - h (x - y) - ⟪∇ h (x - y), t • v⟫_ℝ -
      ⟪P (t • v), t • v⟫_ℝ / 2) =o[𝓝[>] (0 : ℝ)] fun t : ℝ ↦ ‖t • v‖ ^ 2 := by
    refine (hh_exp_z.comp_tendsto ht_z).congr (fun t ↦ ?_) (fun t ↦ ?_)
    · simp only [Function.comp_apply, show x + t • v - y - (x - y) = t • v by abel]
    · simp only [Function.comp_apply, show x + t • v - y - (x - y) = t • v by abel]
  have h2 : (fun t : ℝ ↦ ((Λ / 2) * ‖x + t • v‖ ^ 2 - φr (x + t • v)) -
      ((Λ / 2) * ‖x‖ ^ 2 - φr x) - ⟪u_grad, t • v⟫_ℝ -
      ⟪A (t • v), t • v⟫_ℝ / 2) =o[𝓝[>] (0 : ℝ)] fun t : ℝ ↦ ‖t • v‖ ^ 2 := by
    refine (hu_exp.comp_tendsto ht_x).congr (fun t ↦ ?_) (fun t ↦ ?_)
    · simp only [Function.comp_apply, add_sub_cancel_left]
    · simp only [Function.comp_apply, add_sub_cancel_left]
  have hsum := h1.add h2
  have hquad_id : ∀ t : ℝ,
      (Λ / 2) * ‖x + t • v‖ ^ 2 - (Λ / 2) * ‖x‖ ^ 2 =
        t * (Λ * ⟪x, v⟫_ℝ) + (Λ / 2) * t ^ 2 * ‖v‖ ^ 2 := fun t ↦ by
    rw [← real_inner_self_eq_norm_sq (x + t • v), inner_add_left, inner_add_right, inner_add_right,
      real_inner_smul_right, real_inner_smul_left, real_inner_smul_left, real_inner_smul_right,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, real_inner_comm x v]
    ring
  suffices hhalf : ∀ ε > 0, -(ε * ‖v‖ ^ 2) ≤
      ⟪(P - (Λ • ContinuousLinearMap.id ℝ E - A)) v, v⟫_ℝ / 2 by
    by_contra hlt
    push Not at hlt
    have hneg : 0 < -⟪(P - (Λ • ContinuousLinearMap.id ℝ E - A)) v, v⟫_ℝ := neg_pos.2 hlt
    have hε : 0 < (-⟪(P - (Λ • ContinuousLinearMap.id ℝ E - A)) v, v⟫_ℝ / 4) / ‖v‖ ^ 2 := by
      positivity
    have := hhalf _ hε
    rw [div_mul_cancel₀ _ (sq_pos_of_pos hv_pos).ne'] at this
    linarith
  intro ε hε
  obtain ⟨t, ht_bd, ht_pos⟩ := ((hsum.bound hε).and self_mem_nhdsWithin).exists
  have hnorm_tv : ‖t • v‖ ^ 2 = t ^ 2 * ‖v‖ ^ 2 := by
    rw [norm_smul, Real.norm_of_nonneg ht_pos.le, mul_pow]
  have hge0 : 0 ≤ (h (x + t • v - y) - φr (x + t • v)) - (h (x - y) - φr x) :=
    sub_nonneg.2 (hmin (x + t • v))
  have hinner_op : ⟪(P - (Λ • ContinuousLinearMap.id ℝ E - A)) v, v⟫_ℝ =
      ⟪P v, v⟫_ℝ - (Λ * ‖v‖ ^ 2 - ⟪A v, v⟫_ℝ) := by
    change ⟪P v - (Λ • v - A v), v⟫_ℝ = _
    rw [inner_sub_left, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
  have halg : (h (x + t • v - y) - h (x - y) - ⟪∇ h (x - y), t • v⟫_ℝ -
        ⟪P (t • v), t • v⟫_ℝ / 2) +
      (((Λ / 2) * ‖x + t • v‖ ^ 2 - φr (x + t • v)) - ((Λ / 2) * ‖x‖ ^ 2 - φr x) -
        ⟪u_grad, t • v⟫_ℝ - ⟪A (t • v), t • v⟫_ℝ / 2) =
      ((h (x + t • v - y) - φr (x + t • v)) - (h (x - y) - φr x)) -
        t ^ 2 * (⟪(P - (Λ • ContinuousLinearMap.id ℝ E - A)) v, v⟫_ℝ / 2) := by
    rw [hinner_op, hgrad_eq, map_smul, map_smul, inner_sub_left, real_inner_smul_right,
      real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_smul_left, real_inner_smul_right, real_inner_smul_left]
    have hq := hquad_id t
    linarith
  simp only [hnorm_tv, Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg (sq_nonneg t) (sq_nonneg ‖v‖))] at ht_bd
  rw [halg] at ht_bd
  have hle_abs := le_of_abs_le ht_bd
  have ht2_pos : 0 < t ^ 2 := sq_pos_of_pos ht_pos
  nlinarith

/-- **Smooth Strongly-Convex Compact-Support Displacement Density Bound.**
For compactly supported probability measures `μ, ν` on `E = EuclideanSpace ℝ (Fin p)` (`1 ≤ p`)
with `μ ≤ ENNReal.ofReal M • volume` and `ν ≤ ENNReal.ofReal M • volume`, and a nonnegative `C²`
`lam`-strongly convex cost `h : E → ℝ` (`lam > 0`), the optimal coupling `π` of `(μ, ν)` for
`(x, y) ↦ ENNReal.ofReal (h (x - y))` satisfies
`π.map (fun z ↦ (1 - t) • z.1 + t • z.2) ≤ ENNReal.ofReal M • volume` for every `t ∈ (0, 1)`. -/
theorem smooth_strongConvex_displacement_density_le {p : ℕ} (hp : 1 ≤ p)
    {M R lam : ℝ} (hM : 0 ≤ M) (hR : 0 < R) (hlam : 0 < lam)
    {μ ν : Measure (EuclideanSpace ℝ (Fin p))} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ_le : μ ≤ ENNReal.ofReal M • volume) (hν_le : ν ≤ ENNReal.ofReal M • volume)
    (hμK : μ (Metric.closedBall 0 R)ᶜ = 0) (hνK : ν (Metric.closedBall 0 R)ᶜ = 0)
    {h : EuclideanSpace ℝ (Fin p) → ℝ} (hh₀ : ∀ z, 0 ≤ h z) (hh_c2 : ContDiff ℝ 2 h)
    (hh_strong : ConvexOn ℝ univ fun z ↦ h z - (lam / 2) * ‖z‖ ^ 2)
    {π : Measure (EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin p))}
    (hπ : TauCeti.IsOptimalCoupling (fun z ↦ ENNReal.ofReal (h (z.1 - z.2))) π μ ν) :
    ∀ t ∈ Ioo (0 : ℝ) 1,
      π.map (fun z ↦ (1 - t) • z.1 + t • z.2) ≤ ENNReal.ofReal M • volume := by
  classical
  let E := EuclideanSpace ℝ (Fin p)
  let K : Set E := Metric.closedBall 0 R
  let B : Set E := Metric.ball 0 (R + 1)
  have hK_comp : IsCompact K := isCompact_closedBall 0 R
  have hK_sub_B : K ⊆ B := Metric.closedBall_subset_ball (by linarith)
  have hμ_ac : μ ≪ volume :=
    (Measure.absolutelyContinuous_of_le hμ_le).trans (Measure.AbsolutelyContinuous.smul_left
      Measure.AbsolutelyContinuous.rfl _)
  have hν_ac : ν ≪ volume :=
    (Measure.absolutelyContinuous_of_le hν_le).trans (Measure.AbsolutelyContinuous.smul_left
      Measure.AbsolutelyContinuous.rfl _)
  have hh_strict : StrictConvexOn ℝ univ h := strictConvexOn_of_sub_quad_convexOn hlam hh_strong
  have hh_diff : Differentiable ℝ h := hh_c2.differentiable (by norm_num)
  have hh_cont : Continuous h := hh_diff.continuous
  have hgrad_c1 : ContDiff ℝ 1 (∇ h) := hh_c2.gradient_right (by norm_num)
  have hgrad_cont : Continuous (fderiv ℝ (∇ h)) := hgrad_c1.continuous_fderiv (by norm_num)
  -- Step 1: Dual certificate and c-concave potential `φr` on `K`.
  let c₀ : E × E → ℝ := fun z ↦ h (z.1 - z.2)
  have hc₀_cont : Continuous c₀ := hh_cont.comp (continuous_fst.sub continuous_snd)
  obtain ⟨M₀, hM₀⟩ := ((hK_comp.prod hK_comp).image hc₀_cont).bddAbove
  let Cmax : ℝ := max M₀ 0 + 1
  have hCmax_nn : 0 ≤ Cmax := by positivity
  have hCmax_bd : ∀ z ∈ K ×ˢ K, c₀ z ≤ Cmax := fun z hz ↦ by
    linarith [hM₀ (mem_image_of_mem c₀ hz), le_max_left M₀ 0]
  let ctilde : E × E → ℝ := fun z ↦ min (c₀ z) Cmax
  have hct_cont : Continuous ctilde := hc₀_cont.min continuous_const
  have hct_nn : ∀ z, 0 ≤ ctilde z := fun z ↦ le_min (hh₀ _) hCmax_nn
  have hct_bdd : BddAbove (range ctilde) := ⟨Cmax, forall_mem_range.2 fun _ ↦ min_le_right _ _⟩
  obtain ⟨π₀, φ₀, ψ₀, hcert, -, hψ₀_inf⟩ :=
    TauCeti.exists_isDualCertificate_of_continuous (μ := μ) (ν := ν) hct_cont hct_nn hct_bdd
  have hfeas₀ : ∀ x y, φ₀ x + ψ₀ y ≤ ctilde (x, y) :=
    (TauCeti.dualFeasible_ofReal_iff hct_nn φ₀ ψ₀).1 hcert.dualFeasible
  have hψ₀_bdd : BddAbove (range ψ₀) := ⟨Cmax - φ₀ 0, forall_mem_range.2 fun y ↦ by
    linarith [hfeas₀ 0 y, min_le_right (c₀ (0, y)) Cmax]⟩
  have hψ₀_m : Measurable ψ₀ := by
    have hfun : ψ₀ = fun y ↦ ⨅ x : E, (ctilde (x, y) - φ₀ x) := funext hψ₀_inf
    rw [hfun]
    refine measurable_ciInf_continuous
      (fun x ↦ (hct_cont.comp (continuous_const.prodMk continuous_id)).sub continuous_const)
      fun y ↦ ⟨ψ₀ y, ?_⟩
    rintro _ ⟨x, rfl⟩
    linarith [hfeas₀ x y]
  have hK_ne : K.Nonempty := ⟨0, Metric.mem_closedBall_self hR.le⟩
  have : Nonempty K := hK_ne.to_subtype
  let φr : E → ℝ := fun x ↦ ⨅ y : K, (h (x - y) - ψ₀ y)
  have hφr_bddBelow : ∀ x : E, BddBelow (range fun y : K ↦ h (x - y.val) - ψ₀ y.val) := fun x ↦ by
    obtain ⟨Cψ, hCψ⟩ := hψ₀_bdd
    exact ⟨-Cψ, by rintro _ ⟨y, rfl⟩; linarith [hh₀ (x - y.val), hCψ ⟨y.val, rfl⟩]⟩
  have hφr_feas : ∀ x : E, ∀ y ∈ K, φr x + ψ₀ y ≤ h (x - y) := fun x y hy ↦ by
    have := ciInf_le (hφr_bddBelow x) ⟨y, hy⟩
    dsimp only at this; linarith
  have hsupp_prod : ∀ {σ : Measure (E × E)}, TauCeti.IsCoupling σ μ ν → σ (K ×ˢ K)ᶜ = 0 := by
    intro σ hσ
    have hsub : (K ×ˢ K)ᶜ ⊆ (Kᶜ ×ˢ (univ : Set E)) ∪ ((univ : Set E) ×ˢ Kᶜ) := by
      rintro ⟨x, y⟩ hxy
      simp only [mem_compl_iff, mem_prod, not_and, mem_union, mem_univ, and_true, true_and] at hxy ⊢
      by_cases hx : x ∈ K
      · exact Or.inr (hxy hx)
      · exact Or.inl hx
    refine measure_mono_null hsub (measure_union_null ?_ ?_)
    · rw [Set.prod_univ, ← Measure.fst_apply hK_comp.isClosed.measurableSet.compl, hσ.fst_eq]
      exact hμK
    · rw [Set.univ_prod, ← Measure.snd_apply hK_comp.isClosed.measurableSet.compl, hσ.snd_eq]
      exact hνK
  have hπ_supp : π (K ×ˢ K)ᶜ = 0 := hsupp_prod hπ.toIsCoupling
  have hπ_ct_opt : TauCeti.IsOptimalCoupling (fun z ↦ ENNReal.ofReal (ctilde z)) π μ ν := by
    have hcost_eq : ∀ {σ : Measure (E × E)}, σ (K ×ˢ K)ᶜ = 0 →
        ∫⁻ z, ENNReal.ofReal (h (z.1 - z.2)) ∂σ = ∫⁻ z, ENNReal.ofReal (ctilde z) ∂σ := by
      intro σ hσ
      refine lintegral_congr_ae ?_
      filter_upwards [ae_iff.2 hσ] with z hz
      simp only [ctilde, c₀, min_eq_left (hCmax_bd z hz)]
    refine ⟨hπ.toIsCoupling, le_antisymm ?_ (TauCeti.transportCost_le_lintegral hπ.toIsCoupling _)⟩
    calc ∫⁻ z, ENNReal.ofReal (ctilde z) ∂π
        = ∫⁻ z, ENNReal.ofReal (h (z.1 - z.2)) ∂π := (hcost_eq hπ_supp).symm
      _ ≤ ∫⁻ z, ENNReal.ofReal (h (z.1 - z.2)) ∂π₀ := hπ.lintegral_le hcert.toIsCoupling
      _ = ∫⁻ z, ENNReal.ofReal (ctilde z) ∂π₀ := hcost_eq (hsupp_prod hcert.toIsCoupling)
      _ = TauCeti.transportCost (fun z ↦ ENNReal.ofReal (ctilde z)) μ ν :=
        hcert.isOptimalCoupling.lintegral_eq
  have hπ_cert :=
    hcert.of_isOptimalCoupling hct_cont.measurable.ennreal_ofReal.aemeasurable hπ_ct_opt
  have hπ_con : ∀ᵐ z ∂π, z.1 ∈ K ∧ z.2 ∈ K ∧ φr z.1 + ψ₀ z.2 = h (z.1 - z.2) := by
    filter_upwards [ae_iff.2 hπ_supp, hπ_cert.ae_mem_dualContactSet] with z hzK hzcon
    refine ⟨hzK.1, hzK.2, ?_⟩
    have hzeq : φ₀ z.1 + ψ₀ z.2 = ctilde z := by
      have := TauCeti.toReal_eq_of_mem_dualContactSet hzcon
      rw [ENNReal.toReal_ofReal (hct_nn z)] at this; exact this.symm
    have hct_eq : ctilde z = h (z.1 - z.2) := min_eq_left (hCmax_bd z hzK)
    have hφ_le : φr z.1 ≤ φ₀ z.1 := by
      have := ciInf_le (hφr_bddBelow z.1) ⟨z.2, hzK.2⟩
      dsimp only at this; linarith
    have hφ_ge : φ₀ z.1 ≤ φr z.1 := le_ciInf fun y ↦ by
      have := (hfeas₀ z.1 y.val).trans (min_le_left _ _); dsimp only [c₀] at this; linarith
    linarith
  -- Step 2: Semi-concavity of `φr` on `B = ball 0 (R + 1)` and Alexandrov theorem on `u`.
  obtain ⟨Λ₀, hΛ₀⟩ := ((isCompact_closedBall (0 : E) (2 * R + 2)).image
    (continuous_norm.comp hgrad_cont)).bddAbove
  let Λ : ℝ := max Λ₀ 0
  have hΛ_bd : ∀ z ∈ Metric.closedBall (0 : E) (2 * R + 2), ‖fderiv ℝ (∇ h) z‖ ≤ Λ :=
    fun z hz ↦ (hΛ₀ ⟨z, hz, rfl⟩).trans (le_max_left _ _)
  let u : E → ℝ := fun x ↦ (Λ / 2) * ‖x‖ ^ 2 - φr x
  have hu_conv : ConvexOn ℝ B u := convexOn_half_smul_norm_sq_sub_cTransform hh_c2 hR hΛ_bd hψ₀_bdd
  let U : E → EReal := fun x ↦ if x ∈ B then (u x : EReal) else ⊤
  have hU_conv : Convex ℝ {q : E × ℝ | U q.1 ≤ q.2} :=
    (TauCeti.convexOn_iff_convex_epigraph_ite (u := u) (Ω := B)).1 hu_conv
  have hU_bot : ∀ x, U x ≠ ⊥ := fun x ↦ by dsimp only [U]; split_ifs <;> simp
  have hU_dom : interior {x | U x ≠ ⊤} = B := by
    have : {x | U x ≠ ⊤} = B := by ext x; simp [U]
    rw [this, Metric.isOpen_ball.interior_eq]
  have halex := TauCeti.ae_existsUnique_isPositive_isLittleO_subdifferentialNhds
    (μ := (volume : Measure E)) hU_conv hU_bot
  choose A hA using fun x ↦ (show ∃ H : E →L[ℝ] E,
    (∃! H' : E →L[ℝ] E, H'.IsPositive ∧
      (fun p : E × E ↦ p.2 - (∇ fun z ↦ (U z).toReal) x - H' (p.1 - x))
        =o[TauCeti.subdifferentialNhds (innerₗ E) U x] fun p ↦ p.1 - x) →
      H.IsPositive ∧
      (fun p : E × E ↦ p.2 - (∇ fun z ↦ (U z).toReal) x - H (p.1 - x))
        =o[TauCeti.subdifferentialNhds (innerₗ E) U x] fun p ↦ p.1 - x from
    if h' : ∃! H' : E →L[ℝ] E, H'.IsPositive ∧
      (fun p : E × E ↦ p.2 - (∇ fun z ↦ (U z).toReal) x - H' (p.1 - x))
        =o[TauCeti.subdifferentialNhds (innerₗ E) U x] fun p ↦ p.1 - x
    then ⟨h'.choose, fun _ ↦ h'.choose_spec.1⟩
    else ⟨0, fun hx' ↦ absurd hx' h'⟩)
  have hA_ae : ∀ᵐ x ∂(volume : Measure E), x ∈ interior {x | U x ≠ ⊤} →
      ∃ y, (fun p : E × E ↦ p.2 - y - A x (p.1 - x))
        =o[TauCeti.subdifferentialNhds (innerₗ E) U x] fun p ↦ p.1 - x := by
    filter_upwards [halex] with x hx hxD
    have hne_top : U x ≠ ⊤ := interior_subset hxD
    exact ⟨(∇ fun z ↦ (U z).toReal) x, (hA x (hx hne_top)).2⟩
  obtain ⟨S_alex, hSalex_m, hSalex_sub, hSalex_ae, hSalex_prop, -, -, -⟩ :=
    TauCeti.exists_measurableSet_ae_eq_interior_subdifferential_eq_gradient
      (μ := (volume : Measure E)) hU_conv hU_bot hA_ae
  -- Step 3: Smooth global inverse `G = (∇ h)⁻¹` and the optimal transport map `T`.
  obtain ⟨G, hG_cont, hG_left, hG_right, hG_deriv⟩ :=
    exists_inverse_gradient_hasFDerivAt hlam hh_c2 hh_strong
  let gU : E → E := ∇ fun x ↦ (U x).toReal
  let gφ : E → E := fun x ↦ Λ • x - gU x
  let T : E → E := fun x ↦ x - G (gφ x)
  have hgU_m : Measurable gU := TauCeti.measurable_gradient _
  have hgφ_m : Measurable gφ := (measurable_const (a := Λ) |>.smul measurable_id).sub hgU_m
  have hT_m : Measurable T := measurable_id.sub (hG_cont.measurable.comp hgφ_m)
  have hU_toReal_eq : ∀ x ∈ B, (fun x' ↦ (U x').toReal) =ᶠ[𝓝 x] u := fun x hx ↦
    eventually_of_mem (Metric.isOpen_ball.mem_nhds hx) fun x' (hx' : x' ∈ B) ↦ by
      simp [U, hx']
  have hU_ne_top : ∀ x ∈ B, ∀ᶠ x' in 𝓝 x, U x' ≠ ⊤ := fun x hx ↦
    eventually_of_mem (Metric.isOpen_ball.mem_nhds hx) fun x' (hx' : x' ∈ B) ↦ by
      simp [U, hx']
  have hφr_grad : ∀ x ∈ S_alex, HasGradientAt φr (gφ x) x := fun x hx ↦ by
    have hxB : x ∈ B := hU_dom ▸ hSalex_sub hx
    have hne := TauCeti.eventually_nonempty_subdifferential hU_conv hU_bot (hU_ne_top x hxB)
    have hu_gr := (TauCeti.hasGradientAt_toReal_of_isLittleO_subdifferentialNhds
      hne (hSalex_prop x hx).2.2).congr_of_eventuallyEq (hU_toReal_eq x hxB).symm
    have hq_gr : HasGradientAt (fun x' ↦ (Λ / 2) * ‖x'‖ ^ 2) (Λ • x) x := by
      simpa using TauCeti.hasGradientAt_mul_norm_sq_add Λ (0 : ℝ) x
    have hsub_eq : (fun x' ↦ (Λ / 2) * ‖x'‖ ^ 2 - u x') = φr := funext fun x' ↦ by
      dsimp only [u]; ring
    rw [← hsub_eq]
    exact hasGradientAt_sub' hq_gr hu_gr
  have hcontact_eq_T : ∀ x ∈ S_alex, ∀ y ∈ K, φr x + ψ₀ y = h (x - y) → y = T x :=
    fun x hx y hy hxy ↦ by
      have hmin : IsMinOn (fun x' ↦ h (x' - y) - φr x') univ x := by
        rw [isMinOn_iff]; intro x' _; linarith [hφr_feas x' y hy, hxy]
      have hgr := hasGradientAt_sub' (hasGradientAt_sub_const_arg (hh_diff (x - y)))
        (hφr_grad x hx)
      have hfd : fderiv ℝ (fun x' ↦ h (x' - y) - φr x') x = 0 :=
        (hmin.isLocalMin Filter.univ_mem).fderiv_eq_zero
      have h0 : ∇ h (x - y) - gφ x = 0 := by
        have := hgr.gradient; rw [gradient, hfd, map_zero] at this; exact this.symm
      have hge : ∇ h (x - y) = gφ x := sub_eq_zero.1 h0
      have hxy_eq : x - y = G (gφ x) := by rw [← hge, hG_left]
      dsimp only [T]; rw [← hxy_eq]; abel
  have hμ_Salex : μ S_alexᶜ = 0 := by
    have hvol_diff : volume (B \ S_alex) = 0 := by
      have h1 : B =ᵐ[volume] S_alex := hU_dom ▸ hSalex_ae
      exact measure_mono_null (fun x hx ↦ by
        exact fun hiff ↦ hx.2 (hiff.1 hx.1)) (ae_iff.1 h1.mem_iff)
    have hsub : S_alexᶜ ⊆ Kᶜ ∪ (B \ S_alex) := fun x hx ↦ by
      by_cases hxK : x ∈ K
      · exact Or.inr ⟨hK_sub_B hxK, hx⟩
      · exact Or.inl hxK
    exact measure_mono_null hsub (measure_union_null hμK (hμ_ac hvol_diff))
  have hπ_ae_T : ∀ᵐ z ∂π, z.2 = T z.1 := by
    have hπ_Salex : ∀ᵐ z ∂π, z.1 ∈ S_alex := by
      rw [ae_iff]
      change π (Prod.fst ⁻¹' S_alexᶜ) = 0
      rw [← Measure.fst_apply hSalex_m.compl, hπ.toIsCoupling.fst_eq]
      exact hμ_Salex
    filter_upwards [hπ_Salex, hπ_con] with z hzS ⟨_, hzK, hzcon⟩
    exact hcontact_eq_T z.1 hzS z.2 hzK hzcon
  have hπ_graph : π = TauCeti.graphPlan T μ := by
    have h1 : π.map (fun z : E × E ↦ (z.1, T z.1)) = π := by
      calc π.map (fun z : E × E ↦ (z.1, T z.1))
          = π.map id := Measure.map_congr (hπ_ae_T.mono fun z hz ↦ by ext <;> simp [hz])
        _ = π := Measure.map_id
    rw [← h1, TauCeti.graphPlan_def, ← hπ.toIsCoupling.fst_eq, Measure.fst]
    exact (Measure.map_map (measurable_id.prodMk hT_m) measurable_fst).symm
  have hT_map : μ.map T = ν := by
    have hmap : (μ.map (fun x ↦ (x, T x))).map Prod.snd = μ.map T :=
      Measure.map_map measurable_snd (measurable_id.prodMk hT_m)
    rw [← hmap, ← TauCeti.graphPlan_def, ← hπ_graph]
    exact hπ.toIsCoupling.snd_eq
  -- Step 4: Reverse optimal map `Rmap` for `π.map Prod.swap`, giving `Rmap (T x) = x` a.e.
  have hh_neg_strict : StrictConvexOn ℝ univ (fun z : E ↦ h (-z)) := by
    refine ⟨convex_univ, fun x _ y _ hxy a b ha hb hab ↦ ?_⟩
    have hne : -x ≠ -y := fun h' ↦ hxy (neg_injective h')
    have hs := hh_strict.2 (mem_univ (-x)) (mem_univ (-y)) hne ha hb hab
    have heq : -(a • x + b • y) = a • (-x) + b • (-y) := by module
    simpa only [heq] using hs
  obtain ⟨Rmap, hRm, hRopt, -⟩ :=
    MeasureTheory.exists_isKantorovichOptimalTransportMap_of_strictConvexOn
      (ρ := (volume : Measure E)) (μ := ν) (ν := μ)
      (by rw [measure_univ, measure_univ]) hν_ac hK_comp hK_comp hνK hμK hh_neg_strict
      (fun _ ↦ hh₀ _)
  have hπ_swap_opt : TauCeti.IsOptimalCoupling
      (fun z : E × E ↦ ENNReal.ofReal (h (-(z.1 - z.2)))) (π.map Prod.swap) ν μ := by
    have hsw := hπ.swap
    convert hsw using 1
    ext z; simp [neg_sub]
  have hRgraph : TauCeti.IsOptimalCoupling (fun z : E × E ↦ ENNReal.ofReal (h (-(z.1 - z.2))))
      (TauCeti.graphPlan Rmap ν) ν μ :=
    (TauCeti.isKantorovichOptimalTransportMap_iff_isOptimalCoupling_graphPlan hRopt.toHasLaw
      ((hh_cont.comp
        (continuous_fst.sub continuous_snd).neg).measurable.ennreal_ofReal.aemeasurable)).1
      hRopt
  have hπ_swap_eq : π.map Prod.swap = TauCeti.graphPlan Rmap ν :=
    eq_of_isOptimalCoupling_compact_strictConvexOn hν_ac hK_comp hνK hμK (fun _ ↦ hh₀ _)
      hh_neg_strict hπ_swap_opt hRgraph
  have hRT_ae : ∀ᵐ x ∂μ, Rmap (T x) = x := by
    have h1 : ∀ᵐ z ∂(π.map Prod.swap), z.2 = Rmap z.1 := by
      rw [hπ_swap_eq, TauCeti.graphPlan_def]
      exact (ae_map_iff (measurable_id.prodMk hRm).aemeasurable
        (measurableSet_eq_fun measurable_snd (hRm.comp measurable_fst))).2
        (Eventually.of_forall fun _ ↦ rfl)
    have h2 : ∀ᵐ z ∂π, z.1 = Rmap z.2 :=
      (ae_map_iff measurable_swap.aemeasurable
        (measurableSet_eq_fun measurable_snd (hRm.comp measurable_fst))).1 h1
    rw [hπ_graph] at h2
    exact (TauCeti.ae_of_ae_graphPlan hT_m.aemeasurable h2).mono fun _ h ↦ h.symm
  -- Step 5: Assemble the full `μ`-measure measurable set `S₁ ⊆ S_alex ∩ K`.
  let S₁ : Set E := S_alex ∩ K ∩ {x | T x ∈ K ∧ φr x + ψ₀ (T x) = h (x - T x) ∧ Rmap (T x) = x}
  have hS₁_m : MeasurableSet S₁ := by
    have hφr_m : Measurable φr :=
      (locallyLipschitz_iInf_sub hh_strict.convexOn.locallyLipschitz hK_comp hK_ne
        hφr_bddBelow).continuous.measurable
    exact (hSalex_m.inter hK_comp.isClosed.measurableSet).inter
      ((hK_comp.isClosed.measurableSet.preimage hT_m).inter
        ((measurableSet_eq_fun (hφr_m.add (hψ₀_m.comp hT_m))
          (hh_cont.measurable.comp (measurable_id.sub hT_m))).inter
          (measurableSet_eq_fun (hRm.comp hT_m) measurable_id)))
  have hμ_S₁ : μ S₁ᶜ = 0 := by
    have hcon_T : ∀ᵐ x ∂μ, T x ∈ K ∧ φr x + ψ₀ (T x) = h (x - T x) := by
      rw [hπ_graph] at hπ_con
      exact (TauCeti.ae_of_ae_graphPlan hT_m.aemeasurable hπ_con).mono fun _ h ↦ ⟨h.2.1, h.2.2⟩
    have hae : ∀ᵐ x ∂μ, x ∈ S₁ := by
      filter_upwards [ae_iff.2 hμ_Salex, ae_iff.2 hμK, hcon_T, hRT_ae] with x hxS hxK hxc hxr
      exact ⟨⟨hxS, hxK⟩, hxc.1, hxc.2, hxr⟩
    exact ae_iff.1 hae
  have hT_inj : InjOn T S₁ := fun x₁ hx₁ x₂ hx₂ heq ↦ by
    have h1 := hx₁.2.2.2; have h2 := hx₂.2.2.2; rw [heq] at h1; exact h1.symm.trans h2
  -- Derivative of `T` on `S₁` and factorization `DT x = P⁻¹ Q` with `Q x ⪰ 0`.
  choose P_eq hP_coe hP_pos hP_coerc hG_fderiv using hG_deriv
  let DT : E → E →L[ℝ] E := fun x ↦
    ContinuousLinearMap.id ℝ E -
      (P_eq (x - T x)).symm.toContinuousLinearMap.comp (Λ • ContinuousLinearMap.id ℝ E - A x)
  have hT_fderiv : ∀ x ∈ S₁, HasFDerivWithinAt T (DT x) S₁ x := fun x hx ↦ by
    have hxS : x ∈ S_alex := hx.1.1
    have hgU_fd : HasFDerivWithinAt gU (A x) S₁ x :=
      TauCeti.hasFDerivWithinAt_gradient_toReal_of_isLittleO_subdifferentialNhds
        (fun x' hx' ↦ by rw [(hSalex_prop x' hx'.1.1).1]; exact mem_singleton _)
        (hSalex_prop x hxS).2.2
    have hgφ_fd : HasFDerivWithinAt gφ (Λ • ContinuousLinearMap.id ℝ E - A x) S₁ x :=
      ((hasFDerivWithinAt_id x S₁).const_smul Λ).sub hgU_fd
    have hgrad_eq : ∇ h (x - T x) = gφ x := by
      have h1 : x - T x = G (gφ x) := by dsimp only [T]; abel
      rw [h1, hG_right]
    have hG_fd : HasFDerivAt G (P_eq (x - T x)).symm.toContinuousLinearMap (gφ x) :=
      hgrad_eq ▸ hG_fderiv (x - T x)
    exact (hasFDerivWithinAt_id x S₁).sub (hG_fd.comp_hasFDerivWithinAt x hgφ_fd)
  let Q : E → E →L[ℝ] E := fun x ↦
    (P_eq (x - T x) : E →L[ℝ] E) - (Λ • ContinuousLinearMap.id ℝ E - A x)
  have hDT_eq : ∀ x : E,
      DT x = (P_eq (x - T x)).symm.toContinuousLinearMap.comp (Q x) := fun x ↦ by
    refine ContinuousLinearMap.ext fun v ↦ ?_
    change v - (P_eq (x - T x)).symm ((Λ • ContinuousLinearMap.id ℝ E - A x) v) =
      (P_eq (x - T x)).symm ((P_eq (x - T x)) v - (Λ • ContinuousLinearMap.id ℝ E - A x) v)
    rw [map_sub, ContinuousLinearEquiv.symm_apply_apply]
  have hQ_pos : ∀ x ∈ S₁, ((Q x : E →L[ℝ] E) : E →ₗ[ℝ] E).IsPositive := fun x hx ↦ by
    have hxS : x ∈ S_alex := hx.1.1
    have hxB : x ∈ B := hU_dom ▸ hSalex_sub hxS
    have hP_symm : ((P_eq (x - T x) : E →L[ℝ] E) : E →ₗ[ℝ] E).IsSymmetric := (hP_pos (x - T x)).1
    have hA_symm : ((A x : E →L[ℝ] E) : E →ₗ[ℝ] E).IsSymmetric :=
      ((ContinuousLinearMap.isPositive_toLinearMap_iff _).2 (hSalex_prop x hxS).2.1).1
    have hQ_symm : ((Q x : E →L[ℝ] E) : E →ₗ[ℝ] E).IsSymmetric := fun v w ↦ by
      have h1 : ⟪P_eq (x - T x) v, w⟫_ℝ = ⟪v, P_eq (x - T x) w⟫_ℝ := hP_symm v w
      have h2 : ⟪A x v, w⟫_ℝ = ⟪v, A x w⟫_ℝ := hA_symm v w
      have h3 : ⟪v, w⟫_ℝ = ⟪w, v⟫_ℝ := real_inner_comm w v
      change ⟪P_eq (x - T x) v - (Λ • v - A x v), w⟫_ℝ =
        ⟪v, P_eq (x - T x) w - (Λ • w - A x w)⟫_ℝ
      rw [inner_sub_left, inner_sub_left, inner_sub_right, inner_sub_right,
        real_inner_smul_left, real_inner_smul_right]
      linarith
    refine ⟨hQ_symm, fun v ↦ ?_⟩
    have hmin_x : ∀ x' : E, h (x - T x) - φr x ≤ h (x' - T x) - φr x' := fun x' ↦ by
      linarith [hφr_feas x' (T x) hx.2.1, hx.2.2.1]
    have hgrad_eq : ∇ h (x - T x) = Λ • x - gU x := by
      have h1 : x - T x = G (gφ x) := by dsimp only [T]; abel
      rw [h1, hG_right]
    have hne := TauCeti.eventually_nonempty_subdifferential hU_conv hU_bot (hU_ne_top x hxB)
    have hu_exp_U := TauCeti.isLittleO_of_isLittleO_subdifferentialNhds hne
      (hSalex_prop x hxS).2.2
    have hu_exp : (fun x' ↦ ((Λ / 2) * ‖x'‖ ^ 2 - φr x') - ((Λ / 2) * ‖x‖ ^ 2 - φr x) -
        ⟪gU x, x' - x⟫_ℝ - ⟪A x (x' - x), x' - x⟫_ℝ / 2) =o[𝓝 x] fun x' ↦ ‖x' - x‖ ^ 2 := by
      refine hu_exp_U.congr' ?_ EventuallyEq.rfl
      filter_upwards [hU_toReal_eq x hxB] with x' hx'
      have hx0 : (U x).toReal = u x := by simp [U, hxB]
      rw [hx', hx0]
    have hnn := inner_hessian_sub_nonneg_of_min hh_c2 hh_strict.convexOn hmin_x hgrad_eq hu_exp v
    change 0 ≤ ⟪Q x v, v⟫_ℝ
    simpa only [Q, hP_coe] using hnn
  have hP_det_inv : ∀ x : E,
      ((P_eq (x - T x)).symm.toContinuousLinearMap : E →ₗ[ℝ] E).det *
        ((P_eq (x - T x) : E →L[ℝ] E) : E →ₗ[ℝ] E).det = 1 := fun x ↦ by
    rw [← LinearMap.det_comp]
    have hid : ((P_eq (x - T x)).symm.toContinuousLinearMap : E →ₗ[ℝ] E).comp
        ((P_eq (x - T x) : E →L[ℝ] E) : E →ₗ[ℝ] E) = LinearMap.id := by ext v; simp
    rw [hid, LinearMap.det_id]
  have hP_det_pos : ∀ x : E, 0 < (P_eq (x - T x) : E →L[ℝ] E).det := fun x ↦ by
    have hnn : 0 ≤ (P_eq (x - T x) : E →L[ℝ] E).det := (hP_pos (x - T x)).det_nonneg
    have hne : (P_eq (x - T x) : E →L[ℝ] E).det ≠ 0 :=
      right_ne_zero_of_mul_eq_one (hP_det_inv x)
    exact lt_of_le_of_ne hnn hne.symm
  have hDT_det_eq : ∀ x : E,
      (DT x).det = (P_eq (x - T x) : E →L[ℝ] E).det⁻¹ * (Q x).det := fun x ↦ by
    rw [hDT_eq x]
    change (((P_eq (x - T x)).symm.toContinuousLinearMap : E →ₗ[ℝ] E).comp
      (Q x : E →ₗ[ℝ] E)).det = _
    rw [LinearMap.det_comp, eq_inv_of_mul_eq_one_left (hP_det_inv x)]
  have hDT_det_nn : ∀ x ∈ S₁, 0 ≤ (DT x).det := fun x hx ↦ by
    rw [hDT_det_eq x]
    exact mul_nonneg (inv_nonneg.2 (hP_det_pos x).le) (hQ_pos x hx).det_nonneg
  -- Step 6: Prove `g₁ ≤ M` a.e. and `g₁ x ≤ M * det(DT x)` a.e. on `S₁`.
  let g₁ : E → ℝ≥0∞ := μ.rnDeriv volume
  have hg₁_le_M : ∀ᵐ x ∂(volume : Measure E), g₁ x ≤ ENNReal.ofReal M := by
    refine ae_le_of_forall_setLIntegral_le_of_sigmaFinite (Measure.measurable_rnDeriv _ _)
      fun s hs _ ↦ ?_
    rw [Measure.setLIntegral_rnDeriv hμ_ac s, setLIntegral_const]
    exact Measure.le_iff.1 hμ_le s hs
  have hDT_det_aem : AEMeasurable (fun x ↦ ENNReal.ofReal |(DT x).det|) (volume.restrict S₁) :=
    aemeasurable_ofReal_abs_det_fderivWithin volume hS₁_m hT_fderiv
  have hg₁_le_jac : ∀ᵐ x ∂(volume : Measure E), x ∈ S₁ →
      g₁ x ≤ ENNReal.ofReal M * ENNReal.ofReal (DT x).det := by
    have hle_rest : g₁ ≤ᵐ[volume.restrict S₁]
        fun x ↦ ENNReal.ofReal M * ENNReal.ofReal |(DT x).det| := by
      refine ae_le_of_forall_setLIntegral_le_of_sigmaFinite₀
        (Measure.measurable_rnDeriv _ _).aemeasurable fun s hs _ ↦ ?_
      rw [Measure.restrict_restrict hs]
      let Bset := s ∩ S₁
      have hBset_m : MeasurableSet Bset := hs.inter hS₁_m
      have hBset_sub : Bset ⊆ S₁ := inter_subset_right
      have hIm_m : MeasurableSet (T '' Bset) :=
        measurable_image_of_fderivWithin hBset_m
          (fun x hx ↦ (hT_fderiv x (hBset_sub hx)).mono hBset_sub) (hT_inj.mono hBset_sub)
      have hvol_eq : volume (T '' Bset) = ∫⁻ x in Bset, ENNReal.ofReal |(DT x).det| ∂volume := by
        have := lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hBset_m
          (fun x hx ↦ (hT_fderiv x (hBset_sub hx)).mono hBset_sub) (hT_inj.mono hBset_sub)
          (fun _ ↦ (1 : ℝ≥0∞))
        simpa only [setLIntegral_one, mul_one] using this
      calc ∫⁻ x in Bset, g₁ x ∂volume
          = μ Bset := Measure.setLIntegral_rnDeriv hμ_ac Bset
        _ ≤ μ (T ⁻¹' (T '' Bset)) := measure_mono (subset_preimage_image T Bset)
        _ = ν (T '' Bset) := by rw [← hT_map, Measure.map_apply hT_m hIm_m]
        _ ≤ ENNReal.ofReal M * volume (T '' Bset) := Measure.le_iff.1 hν_le _ hIm_m
        _ = ENNReal.ofReal M * ∫⁻ x in Bset, ENNReal.ofReal |(DT x).det| ∂volume := by
            rw [hvol_eq]
        _ = ∫⁻ x in Bset, ENNReal.ofReal M * ENNReal.ofReal |(DT x).det| ∂volume :=
            (lintegral_const_mul'' _ (hDT_det_aem.mono_measure
              (Measure.restrict_mono hBset_sub le_rfl))).symm
    filter_upwards [(ae_restrict_iff' hS₁_m).1 hle_rest] with x hx hxS
    have h1 := hx hxS
    rwa [abs_of_nonneg (hDT_det_nn x hxS)] at h1
  -- Step 7: For every `t ∈ Ioo 0 1`, apply Minkowski determinant inequality & change of variables.
  intro t ht
  let St : E → E := fun y ↦ (1 - t) • y + t • T y
  have hSt_m : Measurable St :=
    ((measurable_const (a := 1 - t)).smul measurable_id).add
      ((measurable_const (a := t)).smul hT_m)
  have hmap_eq : π.map (fun z : E × E ↦ (1 - t) • z.1 + t • z.2) = μ.map St := by
    rw [hπ_graph, TauCeti.graphPlan_def]
    exact Measure.map_map (((measurable_const (a := 1 - t)).smul measurable_fst).add
      ((measurable_const (a := t)).smul measurable_snd)) (measurable_id.prodMk hT_m)
  rw [hmap_eq]
  have hSt_inj : InjOn St S₁ := fun x₁ hx₁ x₂ hx₂ heq ↦ by
    have hswap : h (x₁ - T x₁) + h (x₂ - T x₂) ≤ h (x₁ - T x₂) + h (x₂ - T x₁) := by
      have h1 := hφr_feas x₁ (T x₂) hx₂.2.1
      have h2 := hφr_feas x₂ (T x₁) hx₁.2.1
      linarith [hx₁.2.2.1, hx₂.2.2.1]
    exact (eq_of_swap_le_of_smul_add_smul_eq hh_strict ht hswap heq).1
  let DSt : E → E →L[ℝ] E := fun x ↦ (1 - t) • ContinuousLinearMap.id ℝ E + t • DT x
  have hSt_fderiv : ∀ x ∈ S₁, HasFDerivWithinAt St (DSt x) S₁ x := fun x hx ↦
    ((hasFDerivWithinAt_id x S₁).const_smul (1 - t)).add ((hT_fderiv x hx).const_smul t)
  have hDSt_det_eq : ∀ x : E, (DSt x).det =
      (P_eq (x - T x) : E →L[ℝ] E).det⁻¹ *
        ((1 - t) • (P_eq (x - T x) : E →L[ℝ] E) + t • Q x).det := fun x ↦ by
    have hfac : DSt x = (P_eq (x - T x)).symm.toContinuousLinearMap.comp
        ((1 - t) • (P_eq (x - T x) : E →L[ℝ] E) + t • Q x) := by
      refine ContinuousLinearMap.ext fun v ↦ ?_
      change (1 - t) • v + t • DT x v =
        (P_eq (x - T x)).symm ((1 - t) • P_eq (x - T x) v + t • Q x v)
      rw [hDT_eq x, map_add, map_smul, map_smul, ContinuousLinearEquiv.symm_apply_apply]
      rfl
    rw [hfac]
    change (((P_eq (x - T x)).symm.toContinuousLinearMap : E →ₗ[ℝ] E).comp
      (((1 - t) • (P_eq (x - T x) : E →L[ℝ] E) + t • Q x : E →L[ℝ] E) : E →ₗ[ℝ] E)).det = _
    rw [LinearMap.det_comp, eq_inv_of_mul_eq_one_left (hP_det_inv x)]
  have hDSt_det_nn : ∀ x ∈ S₁, 0 ≤ (DSt x).det := fun x hx ↦ by
    rw [hDSt_det_eq x]
    have hpos_sum : (((1 - t) • (P_eq (x - T x) : E →L[ℝ] E) + t • Q x : E →L[ℝ] E) :
        E →ₗ[ℝ] E).IsPositive :=
      ((hP_pos (x - T x)).smul_of_nonneg (sub_nonneg.2 ht.2.le)).add
        ((hQ_pos x hx).smul_of_nonneg ht.1.le)
    exact mul_nonneg (inv_nonneg.2 (hP_det_pos x).le) hpos_sum.det_nonneg
  have hg₁_le_St : ∀ᵐ x ∂(volume : Measure E), x ∈ S₁ →
      g₁ x ≤ ENNReal.ofReal M * ENNReal.ofReal (DSt x).det := by
    filter_upwards [hg₁_le_M, hg₁_le_jac] with x hxM hxJ hxS
    by_cases hg0 : g₁ x = 0
    · simp [hg0]
    have hg_fin : g₁ x ≠ ∞ := ((hxM).trans_lt ENNReal.ofReal_lt_top).ne
    have hgx_pos : 0 < (g₁ x).toReal := ENNReal.toReal_pos hg0 hg_fin
    have hM_pos : 0 < M := by
      have h1 := (ENNReal.toReal_le_toReal hg_fin ENNReal.ofReal_ne_top).2 hxM
      rw [ENNReal.toReal_ofReal hM] at h1
      exact hgx_pos.trans_le h1
    have h1_le : (g₁ x).toReal ≤ M := by
      simpa [ENNReal.toReal_ofReal hM] using
        (ENNReal.toReal_le_toReal hg_fin ENNReal.ofReal_ne_top).2 hxM
    have h2_le : (g₁ x).toReal ≤ M * (DT x).det := by
      have h2 := hxJ hxS
      rw [← ENNReal.ofReal_mul hM] at h2
      have := (ENNReal.toReal_le_toReal hg_fin ENNReal.ofReal_ne_top).2 h2
      rwa [ENNReal.toReal_ofReal (mul_nonneg hM (hDT_det_nn x hxS))] at this
    set n := Module.finrank ℝ E
    have hn : n ≠ 0 := by
      dsimp only [n, E]; rw [finrank_euclideanSpace_fin]; omega
    have hconc := LinearMap.concaveOn_det_rpow.2
      (hP_pos (x - T x)) (hQ_pos x hxS)
      (sub_nonneg.2 ht.2.le) ht.1.le (sub_add_cancel 1 t)
    simp only [smul_eq_mul] at hconc
    have hP_pos' : 0 < (P_eq (x - T x) : E →L[ℝ] E).det := hP_det_pos x
    have hP_rpow_pos : 0 < (P_eq (x - T x) : E →L[ℝ] E).det ^ (n : ℝ)⁻¹ :=
      Real.rpow_pos_of_pos hP_pos' _
    have hsum_det_nn : 0 ≤ ((1 - t) • (P_eq (x - T x) : E →L[ℝ] E) + t • Q x).det :=
      (((hP_pos (x - T x)).smul_of_nonneg (sub_nonneg.2 ht.2.le)).add
        ((hQ_pos x hxS).smul_of_nonneg ht.1.le)).det_nonneg
    have hdet_rpow_le : (1 - t) + t * (DT x).det ^ (n : ℝ)⁻¹ ≤ (DSt x).det ^ (n : ℝ)⁻¹ := by
      rw [hDT_det_eq x, hDSt_det_eq x,
        Real.mul_rpow (inv_nonneg.2 hP_pos'.le) (hQ_pos x hxS).det_nonneg,
        Real.mul_rpow (inv_nonneg.2 hP_pos'.le) hsum_det_nn,
        Real.inv_rpow hP_pos'.le]
      have hdiv : (1 - t) * (P_eq (x - T x) : E →L[ℝ] E).det ^ (n : ℝ)⁻¹ +
          t * (Q x).det ^ (n : ℝ)⁻¹ ≤
          ((1 - t) • (P_eq (x - T x) : E →L[ℝ] E) + t • Q x).det ^ (n : ℝ)⁻¹ := hconc
      have := mul_le_mul_of_nonneg_left hdiv (inv_nonneg.2 hP_rpow_pos.le)
      rw [mul_add, mul_left_comm _ (1 - t), inv_mul_cancel₀ hP_rpow_pos.ne', mul_one,
        mul_left_comm _ t] at this
      exact this
    have hr1 : ((g₁ x).toReal / M) ^ (n : ℝ)⁻¹ ≤ 1 :=
      Real.rpow_le_one (div_nonneg hgx_pos.le hM_pos.le) ((div_le_one hM_pos).2 h1_le)
        (by positivity)
    have hr2 : ((g₁ x).toReal / M) ^ (n : ℝ)⁻¹ ≤ (DT x).det ^ (n : ℝ)⁻¹ :=
      Real.rpow_le_rpow (div_nonneg hgx_pos.le hM_pos.le) ((div_le_iff₀ hM_pos).2 (by linarith))
        (by positivity)
    have hr_comb : ((g₁ x).toReal / M) ^ (n : ℝ)⁻¹ ≤ (DSt x).det ^ (n : ℝ)⁻¹ := by
      calc ((g₁ x).toReal / M) ^ (n : ℝ)⁻¹
          = (1 - t) * ((g₁ x).toReal / M) ^ (n : ℝ)⁻¹ + t * ((g₁ x).toReal / M) ^ (n : ℝ)⁻¹ := by
            ring
        _ ≤ (1 - t) + t * (DT x).det ^ (n : ℝ)⁻¹ := by nlinarith [ht.1, sub_pos.2 ht.2]
        _ ≤ (DSt x).det ^ (n : ℝ)⁻¹ := hdet_rpow_le
    have hpow := pow_le_pow_left₀
      (Real.rpow_nonneg (div_nonneg hgx_pos.le hM_pos.le) _) hr_comb n
    rw [Real.rpow_inv_natCast_pow (div_nonneg hgx_pos.le hM_pos.le) hn,
      Real.rpow_inv_natCast_pow (hDSt_det_nn x hxS) hn] at hpow
    have hreal : (g₁ x).toReal ≤ M * (DSt x).det := by
      have := (div_le_iff₀ hM_pos).1 hpow; linarith
    rw [← ENNReal.ofReal_toReal hg_fin, ← ENNReal.ofReal_mul hM]
    exact ENNReal.ofReal_le_ofReal hreal
  refine Measure.le_iff.2 fun s hs ↦ ?_
  rw [Measure.map_apply hSt_m hs, smul_apply, smul_eq_mul]
  let Aset : Set E := S₁ ∩ St ⁻¹' s
  have hAset_m : MeasurableSet Aset := hS₁_m.inter (hSt_m hs)
  have hAset_sub : Aset ⊆ S₁ := inter_subset_left
  have hμ_eq : μ (St ⁻¹' s) = μ Aset := by
    have hsub : St ⁻¹' s ⊆ Aset ∪ S₁ᶜ := fun x hx ↦ by
      by_cases hxS : x ∈ S₁
      · exact Or.inl ⟨hxS, hx⟩
      · exact Or.inr hxS
    exact le_antisymm ((measure_mono hsub).trans ((measure_union_le _ _).trans (by
      rw [hμ_S₁, add_zero]))) (measure_mono inter_subset_right)
  have hDSt_aem : AEMeasurable (fun x ↦ ENNReal.ofReal |(DSt x).det|) (volume.restrict Aset) :=
    aemeasurable_ofReal_abs_det_fderivWithin volume hAset_m
      (fun x hx ↦ (hSt_fderiv x (hAset_sub hx)).mono hAset_sub)
  have hvol_St : volume (St '' Aset) =
      ∫⁻ x in Aset, ENNReal.ofReal |(DSt x).det| ∂volume := by
    have := lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hAset_m
      (fun x hx ↦ (hSt_fderiv x (hAset_sub hx)).mono hAset_sub) (hSt_inj.mono hAset_sub)
      (fun _ ↦ (1 : ℝ≥0∞))
    simpa only [setLIntegral_one, mul_one] using this
  calc μ (St ⁻¹' s)
      = μ Aset := hμ_eq
    _ = ∫⁻ x in Aset, g₁ x ∂volume := (Measure.setLIntegral_rnDeriv hμ_ac Aset).symm
    _ ≤ ∫⁻ x in Aset, ENNReal.ofReal M * ENNReal.ofReal |(DSt x).det| ∂volume := by
        refine setLIntegral_mono_ae' hAset_m ?_
        filter_upwards [hg₁_le_St] with x hx hxA
        rw [abs_of_nonneg (hDSt_det_nn x (hAset_sub hxA))]
        exact hx (hAset_sub hxA)
    _ = ENNReal.ofReal M * ∫⁻ x in Aset, ENNReal.ofReal |(DSt x).det| ∂volume :=
        lintegral_const_mul'' _ hDSt_aem
    _ = ENNReal.ofReal M * volume (St '' Aset) := by rw [hvol_St]
    _ ≤ ENNReal.ofReal M * volume s := by
        gcongr
        exact image_subset_iff.2 fun x (hx : x ∈ Aset) ↦ hx.2

end SmoothStrongConvex

end PaperLib.MeasureTheory

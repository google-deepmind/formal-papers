/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.NonlinearParabolicRegularity.NeumannSobolev.Trace

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.Prod
import PaperLib.Analysis.NonlinearParabolicRegularity.SmoothDomain
import TauCeti.Analysis.PDE.IntervalDomain
import TauCeti.Analysis.Sobolev.Wkp.Classical
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Homogeneous Neumann Compatibility and Weak/Strong Parabolic Solutions

Homogeneous Neumann compatibility `IsNeumannCompatibleW2p` for `W^{2,p}(Ω)` functions via Green's
identity against `C¹_c(ℝ^N)` test functions, constant `W^{2,p}(Ω)` elements `wkpConst`, weak and
strong parabolic homogeneous Neumann solution predicates and trajectory structures
(`IsWeakNeumannHeatSolution`, `StrongNeumannLpTrajectory`, `IsStrongNeumannLpSolution`),
strong trajectory uniqueness, Fubini factorization on parabolic cylinders, the Bochner
`H¹(0, T; L²(Ω))` variational bridge, and one-dimensional Neumann-compatibility witnesses and
sharpness counterexamples (`openUnitIntervalFin1`, `isNeumannCompatibleW2p_cosine_unitInterval`,
`not_isNeumannCompatibleW2p_coord`), proved under standard Lean axioms.

## Main declarations

* `PaperLib.PDE.IsNeumannCompatibleW2p`, `PaperLib.PDE.isNeumannCompatibleW2p_pairing_of_isBounded`,
  `PaperLib.PDE.isNeumannCompatibleW2p_zero`, `PaperLib.PDE.isNeumannCompatibleW2p_add`,
  `PaperLib.PDE.isNeumannCompatibleW2p_smul`, `PaperLib.PDE.exists_w1pGradPairingCLM`.
* `PaperLib.PDE.wkpConst`, `PaperLib.PDE.wkpConst_value_ae`,
  `PaperLib.PDE.wkpConst_iteratedGradient`, `PaperLib.PDE.wkpWeakLaplacian_wkpConst`,
  `PaperLib.PDE.norm_wkpConst_eq`, `PaperLib.PDE.isNeumannCompatibleW2p_const`.
* `PaperLib.PDE.IsWeakNeumannHeatSolution`,
  `PaperLib.PDE.isWeakNeumannHeatSolution_pairing_of_isBounded`,
  `PaperLib.PDE.StrongNeumannLpTrajectory`, `PaperLib.PDE.IsStrongNeumannLpSolution`,
  `PaperLib.PDE.eq_of_isStrongNeumannLpSolution_ae_eq`,
  `PaperLib.PDE.integrable_parabolicCylinder_test_mul`,
  `PaperLib.PDE.integral_parabolicCylinderMeasure_mul`,
  `PaperLib.PDE.isWeakNeumannHeatSolution_of_bochnerH1`.
* In `PaperLib.Analysis.NonlinearParabolicRegularity.NeumannSobolev`:
  `openUnitIntervalFin1`, `openUnitIntervalFin1_def`, `mem_openUnitIntervalFin1_iff`,
  `isNeumannCompatibleW2p_cosine_unitInterval`, `not_isNeumannCompatibleW2p_coord`.
-/

public section
noncomputable section
namespace PaperLib.PDE

open Filter MeasureTheory Set TopologicalSpace Topology TauCeti.PDE
open scoped ContDiff ENNReal InnerProductSpace Real

/-! ### Homogeneous Neumann compatibility in `W^{2,p}(Ω)` -/

/-- Homogeneous Neumann compatibility (`∂_n u₀ = 0` on `∂Ω`) for `u₀ ∈ W^{2,p}(Ω)` via Green's
identity `∫_Ω ⟪∇ u₀, ∇ ψ⟫ = - ∫_Ω (Δ_w u₀) * ψ` for all compactly supported `ψ ∈ C¹_c(ℝ^N)`. -/
@[expose]
def IsNeumannCompatibleW2p {N : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin N))) (p : ℝ≥0∞)
    [Fact (1 ≤ p)] (u₀ : TauCeti.Wkp volume Ω p 2) : Prop :=
  ∀ ψ : EuclideanSpace ℝ (Fin N) → ℝ, ContDiff ℝ 1 ψ → HasCompactSupport ψ →
    ∫ x in ↑Ω, inner ℝ (TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u₀) x) (gradient ψ x) =
      -∫ x in ↑Ω, (wkpWeakLaplacian u₀ : _ → ℝ) x * ψ x

private lemma isFiniteMeasure_restrict_Ioo_zero (T : ℝ) :
    IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) T)) :=
  ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩

private lemma ae_bound_continuous_on_bounded {N : ℕ} {E : Type*} [NormedAddCommGroup E]
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : Bornology.IsBounded Ω)
    {g : EuclideanSpace ℝ (Fin N) → E} (hg : Continuous g) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ᵐ x ∂volume.restrict Ω, ‖g x‖ ≤ M := by
  obtain ⟨B, hB⟩ := hΩ.isCompact_closure.exists_bound_of_continuousOn hg.continuousOn
  exact ⟨max B 0, le_max_right _ _, ae_mono (Measure.restrict_mono subset_closure le_rfl)
    ((ae_restrict_mem isClosed_closure.measurableSet).mono fun x hx ↦
      (hB x hx).trans (le_max_left _ _))⟩

private lemma integrable_inner_lp_continuous {N : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : Bornology.IsBounded Ω)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (v : Lp E p (volume.restrict Ω))
    {g : EuclideanSpace ℝ (Fin N) → E} (hg : Continuous g) :
    Integrable (fun x ↦ inner ℝ (v x) (g x)) (volume.restrict Ω) := by
  have := isFiniteMeasure_restrict_of_isBounded hΩ
  obtain ⟨M, _, hM⟩ := ae_bound_continuous_on_bounded hΩ hg
  refine (((Lp.memLp v).integrable Fact.out).norm.const_mul M).mono'
    ((Lp.aestronglyMeasurable v).inner hg.aestronglyMeasurable)
    (hM.mono fun x hx ↦ (norm_inner_le_norm _ _).trans
      ((mul_le_mul_of_nonneg_left hx (norm_nonneg _)).trans_eq (mul_comm _ _)))

private lemma integrable_inner_lp_continuous_of_hasCompactSupport {N : ℕ} {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {Ω : Set (EuclideanSpace ℝ (Fin N))}
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (v : Lp E p (volume.restrict Ω))
    {g : EuclideanSpace ℝ (Fin N) → E} (hg : Continuous g) (hg_cpt : HasCompactSupport g) :
    Integrable (fun x ↦ inner ℝ (v x) (g x)) (volume.restrict Ω) := by
  let K := tsupport g
  have hK_meas : MeasurableSet K := (isClosed_tsupport g).measurableSet
  have hK_bdd : Bornology.IsBounded (K ∩ Ω) :=
    hg_cpt.isCompact.isBounded.subset inter_subset_left
  have := isFiniteMeasure_restrict_of_isBounded hK_bdd
  obtain ⟨B, hB⟩ := hg_cpt.isCompact.exists_bound_of_continuousOn hg.continuousOn
  have hM : ∀ x, ‖g x‖ ≤ max B 0 := fun x ↦ by
    by_cases hx : x ∈ K
    · exact (hB x hx).trans (le_max_left _ _)
    · rw [image_eq_zero_of_notMem_tsupport hx, norm_zero]; exact le_max_right _ _
  have hv_mem : MemLp v p (volume.restrict (K ∩ Ω)) :=
    (Lp.memLp v).mono_measure (Measure.restrict_mono inter_subset_right le_rfl)
  have hint_K : Integrable (fun x ↦ inner ℝ (v x) (g x)) ((volume.restrict Ω).restrict K) := by
    rw [Measure.restrict_restrict hK_meas]
    refine ((hv_mem.integrable Fact.out).norm.const_mul (max B 0)).mono'
      ((hv_mem.aestronglyMeasurable).inner hg.aestronglyMeasurable)
      (ae_of_all _ fun x ↦ (norm_inner_le_norm _ _).trans
        ((mul_le_mul_of_nonneg_left (hM x) (norm_nonneg _)).trans_eq (mul_comm _ _)))
  have h_ind : (fun x ↦ inner ℝ (v x) (g x)) = K.indicator (fun x ↦ inner ℝ (v x) (g x)) := by
    ext x; by_cases hx : x ∈ K
    · simp [hx]
    · simp [hx, image_eq_zero_of_notMem_tsupport hx]
  rw [h_ind, integrable_indicator_iff hK_meas]
  exact hint_K

private lemma integrable_lp_mul_continuous_of_hasCompactSupport {N : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin N))} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (v : Lp ℝ p (volume.restrict Ω)) {g : EuclideanSpace ℝ (Fin N) → ℝ}
    (hg : Continuous g) (hg_cpt : HasCompactSupport g) :
    Integrable (fun x ↦ (v : _ → ℝ) x * g x) (volume.restrict Ω) := by
  simpa only [RCLike.inner_apply, conj_trivial, mul_comm] using
    integrable_inner_lp_continuous_of_hasCompactSupport v hg hg_cpt

private def lpInnerPairingCLM {N : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : Bornology.IsBounded Ω) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {g : EuclideanSpace ℝ (Fin N) → E} (hg : Continuous g) :
    Lp E p (volume.restrict Ω) →L[ℝ] ℝ := by
  have := isFiniteMeasure_restrict_of_isBounded hΩ; let μ := volume.restrict Ω
  let M := Classical.choose (ae_bound_continuous_on_bounded hΩ hg)
  have hM := Classical.choose_spec (ae_bound_continuous_on_bounded hΩ hg)
  exact LinearMap.mkContinuous
    { toFun := fun w ↦ ∫ x in Ω, inner ℝ (w x) (g x)
      map_add' := fun w₁ w₂ ↦ by
        rw [← integral_add (integrable_inner_lp_continuous hΩ w₁ hg)
          (integrable_inner_lp_continuous hΩ w₂ hg)]
        exact integral_congr_ae ((Lp.coeFn_add w₁ w₂).mono fun x hx ↦ by
          change inner ℝ ((w₁ + w₂ : Lp E p μ) x) (g x) = _; rw [hx, Pi.add_apply, inner_add_left])
      map_smul' := fun c w ↦ by
        rw [RingHom.id_apply, smul_eq_mul, ← integral_const_mul]
        exact integral_congr_ae ((Lp.coeFn_smul c w).mono fun x hx ↦ by
          change inner ℝ ((c • w : Lp E p μ) x) (g x) = _
          rw [hx, Pi.smul_apply, real_inner_smul_left]) }
    (M * (μ univ ^ (1 - 1 / p.toReal)).toReal) (fun w ↦ by
      calc ‖∫ x in Ω, inner ℝ (w x) (g x)‖ ≤ ∫ x, ‖inner ℝ (w x) (g x)‖ ∂μ :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ x, M * ‖w x‖ ∂μ := integral_mono_ae (integrable_inner_lp_continuous hΩ w hg).norm
            (((Lp.memLp w).integrable Fact.out).norm.const_mul M)
            (hM.2.mono fun x hx ↦ (norm_inner_le_norm _ _).trans
              ((mul_le_mul_of_nonneg_left hx (norm_nonneg _)).trans_eq (mul_comm _ _)))
        _ ≤ M * ((μ univ ^ (1 - 1 / p.toReal)).toReal * ‖w‖) := by
            rw [integral_const_mul]
            exact mul_le_mul_of_nonneg_left (Lp.integral_norm_le_mul_norm w) hM.1
        _ = M * (μ univ ^ (1 - 1 / p.toReal)).toReal * ‖w‖ := by ring)

private lemma exists_lpSpatialPairingCLM {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (hΩ : Bornology.IsBounded Ω) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {g : EuclideanSpace ℝ (Fin N) → ℝ} (hg : Continuous g) :
    ∃ L : Lp ℝ p (volume.restrict Ω) →L[ℝ] ℝ,
      ∀ w, L w = ∫ x in Ω, (w : EuclideanSpace ℝ (Fin N) → ℝ) x * g x :=
  ⟨lpInnerPairingCLM hΩ p hg, fun w ↦ by
    change ∫ x in Ω, inner ℝ ((w : _ → ℝ) x) (g x) = _
    simp only [RCLike.inner_apply, conj_trivial, mul_comm]⟩

/-- For any `ψ ∈ C¹(ℝ^N)` on a bounded open domain `Ω`, the gradient pairing
`z ↦ ∫_Ω ⟪∇ z, ∇ ψ⟫` is realized by a continuous linear functional on `W^{1,p}(Ω)`. -/
theorem exists_w1pGradPairingCLM {N : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin N)))) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {ψ : EuclideanSpace ℝ (Fin N) → ℝ} (hψ : ContDiff ℝ 1 ψ) :
    ∃ G : TauCeti.W1p volume Ω p →L[ℝ] ℝ,
      ∀ z, G z = ∫ x in ↑Ω, inner ℝ (TauCeti.W1p.gradient z x) (gradient ψ x) :=
  ⟨(lpInnerPairingCLM hΩ p ((InnerProductSpace.toDual ℝ _).symm.continuous.comp
      (hψ.continuous_fderiv one_ne_zero))).comp TauCeti.W1p.gradient,
    fun z ↦ by simp only [ContinuousLinearMap.comp_apply]; rfl⟩

private lemma exists_bounded_cutoff_contDiff {N : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin N))))
    {ψ : EuclideanSpace ℝ (Fin N) → ℝ} (hψ : ContDiff ℝ 1 ψ) :
    ∃ g : EuclideanSpace ℝ (Fin N) → ℝ, ContDiff ℝ 1 g ∧ HasCompactSupport g ∧
      ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin N))), g x = ψ x ∧ gradient g x = gradient ψ x := by
  obtain ⟨R, hR_sub⟩ := (Metric.isBounded_iff_subset_ball (0 : EuclideanSpace ℝ (Fin N))).1 hΩ
  let R' : ℝ := max R 1
  have hR'_pos : 0 < R' := lt_of_lt_of_le zero_lt_one (le_max_right R 1)
  have hΩ_ball : (Ω : Set (EuclideanSpace ℝ (Fin N))) ⊆ Metric.ball 0 R' :=
    hR_sub.trans (Metric.ball_subset_ball (le_max_left R 1))
  let θ : ContDiffBump (0 : EuclideanSpace ℝ (Fin N)) :=
    { rIn := R'
      rOut := 2 * R'
      rIn_pos := hR'_pos
      rIn_lt_rOut := by linarith }
  have hθ_sm : ContDiff ℝ ∞ (θ : EuclideanSpace ℝ (Fin N) → ℝ) := θ.contDiff
  have hθ_cpt : HasCompactSupport (θ : EuclideanSpace ℝ (Fin N) → ℝ) := θ.hasCompactSupport
  let g : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦ θ x * ψ x
  refine ⟨g, (hθ_sm.of_le (by simp)).mul hψ, hθ_cpt.mul_right, fun x hx ↦ ?_⟩
  have hev : g =ᶠ[𝓝 x] ψ := by
    filter_upwards [Metric.isOpen_ball.mem_nhds (hΩ_ball hx)] with z hz
    have hθ1 : θ z = 1 := θ.one_of_mem_closedBall (Metric.ball_subset_closedBall hz)
    simp only [g, hθ1, one_mul]
  exact ⟨hev.eq_of_nhds, by rw [gradient, gradient, hev.fderiv_eq]⟩

/-- On a bounded open domain `Ω`, homogeneous Neumann compatibility extends from compactly
supported test functions `ψ ∈ C¹_c(ℝ^N)` to all global `ψ ∈ C¹(ℝ^N)`. -/
theorem isNeumannCompatibleW2p_pairing_of_isBounded {N : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin N))))
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {u₀ : TauCeti.Wkp volume Ω p 2}
    (hcompat : IsNeumannCompatibleW2p Ω p u₀)
    {ψ : EuclideanSpace ℝ (Fin N) → ℝ} (hψ : ContDiff ℝ 1 ψ) :
    ∫ x in ↑Ω, inner ℝ (TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u₀) x) (gradient ψ x) =
      -∫ x in ↑Ω, (wkpWeakLaplacian u₀ : _ → ℝ) x * ψ x := by
  obtain ⟨g, hg_c1, hg_cpt, hg_eq⟩ := exists_bounded_cutoff_contDiff hΩ hψ
  have hibp := hcompat g hg_c1 hg_cpt
  have hlhs : ∫ x in ↑Ω, inner ℝ (TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u₀) x)
        (gradient g x) =
      ∫ x in ↑Ω, inner ℝ (TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u₀) x)
        (gradient ψ x) :=
    setIntegral_congr_fun Ω.isOpen.measurableSet fun x hx ↦ by rw [(hg_eq x hx).2]
  have hrhs : ∫ x in ↑Ω, (wkpWeakLaplacian u₀ : _ → ℝ) x * g x =
      ∫ x in ↑Ω, (wkpWeakLaplacian u₀ : _ → ℝ) x * ψ x :=
    setIntegral_congr_fun Ω.isOpen.measurableSet fun x hx ↦ by rw [(hg_eq x hx).1]
  rw [hlhs, hrhs] at hibp
  exact hibp

private lemma integral_lp_zero_inner {N : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {Ω : Set (EuclideanSpace ℝ (Fin N))} {p : ℝ≥0∞}
    (g : EuclideanSpace ℝ (Fin N) → E) :
    ∫ x in Ω, inner ℝ ((0 : Lp E p (volume.restrict Ω)) x) (g x) = 0 :=
  integral_eq_zero_of_ae ((Lp.coeFn_zero E p _).mono fun x hx ↦ by
    change inner ℝ ((0 : Lp E p _) x) (g x) = 0; rw [hx, Pi.zero_apply, inner_zero_left])

private lemma integral_lp_zero_mul {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))} {p : ℝ≥0∞}
    (g : EuclideanSpace ℝ (Fin N) → ℝ) :
    ∫ x in Ω, ((0 : Lp ℝ p (volume.restrict Ω)) : _ → ℝ) x * g x = 0 :=
  integral_eq_zero_of_ae ((Lp.coeFn_zero ℝ p _).mono fun x hx ↦ by
    change ((0 : Lp ℝ p _) : _ → ℝ) x * g x = 0; rw [hx, Pi.zero_apply, zero_mul])

/-- The zero function in `W^{2,p}(Ω)` is homogeneous Neumann compatible. -/
theorem isNeumannCompatibleW2p_zero {N : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin N))) (p : ℝ≥0∞)
    [Fact (1 ≤ p)] : IsNeumannCompatibleW2p Ω p 0 := fun ψ _ _ ↦ by
  have hg : TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 (0 : TauCeti.Wkp volume Ω p 2)) = 0 := by
    rw [← TauCeti.Wkp.firstOrderL_apply, map_zero, map_zero]
  rw [hg, wkpWeakLaplacian_zero, integral_lp_zero_inner, integral_lp_zero_mul, neg_zero]

/-- Addition closure of `IsNeumannCompatibleW2p`. -/
theorem isNeumannCompatibleW2p_add {N : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {u v : TauCeti.Wkp volume Ω p 2}
    (hu : IsNeumannCompatibleW2p Ω p u) (hv : IsNeumannCompatibleW2p Ω p v) :
    IsNeumannCompatibleW2p Ω p (u + v) := fun ψ hψ hψ_cpt ↦ by
  have hgrad_cont : Continuous (gradient ψ) :=
    (InnerProductSpace.toDual ℝ _).symm.continuous.comp (hψ.continuous_fderiv one_ne_zero)
  have hgrad_cpt : HasCompactSupport (gradient ψ) := by
    have hfd_cpt : HasCompactSupport (fderiv ℝ ψ) := hψ_cpt.fderiv ℝ
    exact hfd_cpt.comp_left (map_zero _)
  let gu := TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u)
  let gv := TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 v)
  have hguv : TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 (u + v)) = gu + gv := by
    rw [← TauCeti.Wkp.firstOrderL_apply, map_add, TauCeti.Wkp.firstOrderL_apply,
      TauCeti.Wkp.firstOrderL_apply, map_add]
  have hlhs : ∫ x in ↑Ω, inner ℝ (TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 (u + v)) x)
        (gradient ψ x) =
      (∫ x in ↑Ω, inner ℝ (gu x) (gradient ψ x)) +
        (∫ x in ↑Ω, inner ℝ (gv x) (gradient ψ x)) := by
    rw [hguv, ← integral_add
      (integrable_inner_lp_continuous_of_hasCompactSupport gu hgrad_cont hgrad_cpt)
      (integrable_inner_lp_continuous_of_hasCompactSupport gv hgrad_cont hgrad_cpt)]
    exact integral_congr_ae ((Lp.coeFn_add gu gv).mono fun x hx ↦ by
      change inner ℝ ((gu + gv) x) (gradient ψ x) = _
      rw [hx, Pi.add_apply, inner_add_left])
  have hrhs : ∫ x in ↑Ω, (wkpWeakLaplacian (u + v) : _ → ℝ) x * ψ x =
      (∫ x in ↑Ω, (wkpWeakLaplacian u : _ → ℝ) x * ψ x) +
        (∫ x in ↑Ω, (wkpWeakLaplacian v : _ → ℝ) x * ψ x) := by
    rw [wkpWeakLaplacian_add, ← integral_add
      (integrable_lp_mul_continuous_of_hasCompactSupport (wkpWeakLaplacian u) hψ.continuous hψ_cpt)
      (integrable_lp_mul_continuous_of_hasCompactSupport (wkpWeakLaplacian v) hψ.continuous hψ_cpt)]
    exact integral_congr_ae
      ((Lp.coeFn_add (wkpWeakLaplacian u) (wkpWeakLaplacian v)).mono fun x hx ↦ by
        change ((wkpWeakLaplacian u + wkpWeakLaplacian v : Lp ℝ p _) : _ → ℝ) x * ψ x = _
        rw [hx, Pi.add_apply, add_mul])
  rw [hlhs, hrhs, hu ψ hψ hψ_cpt, hv ψ hψ hψ_cpt]; ring

/-- Scalar multiplication closure of `IsNeumannCompatibleW2p`. -/
theorem isNeumannCompatibleW2p_smul {N : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (c : ℝ) {u : TauCeti.Wkp volume Ω p 2}
    (hu : IsNeumannCompatibleW2p Ω p u) : IsNeumannCompatibleW2p Ω p (c • u) :=
  fun ψ hψ hψ_cpt ↦ by
    have hsm : TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 (c • u)) =
        c • TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u) := by
      rw [← TauCeti.Wkp.firstOrderL_apply, map_smul, TauCeti.Wkp.firstOrderL_apply, map_smul]
    have hlhs : ∫ x in ↑Ω, inner ℝ (TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 (c • u)) x)
        (gradient ψ x) = c * ∫ x in ↑Ω, inner ℝ
          (TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u) x) (gradient ψ x) := by
      rw [hsm, ← integral_const_mul]
      exact integral_congr_ae ((Lp.coeFn_smul c _).mono fun x hx ↦ by
        change inner ℝ ((c • TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u)) x)
          (gradient ψ x) = _; rw [hx, Pi.smul_apply, real_inner_smul_left])
    have hrhs : ∫ x in ↑Ω, (wkpWeakLaplacian (c • u) : _ → ℝ) x * ψ x =
        c * ∫ x in ↑Ω, (wkpWeakLaplacian u : _ → ℝ) x * ψ x := by
      rw [wkpWeakLaplacian_smul, ← integral_const_mul]
      exact integral_congr_ae ((Lp.coeFn_smul c _).mono fun x hx ↦ by
        change ((c • wkpWeakLaplacian u : Lp ℝ p _) : _ → ℝ) x * ψ x = _
        rw [hx, Pi.smul_apply, smul_eq_mul, mul_assoc])
    rw [hlhs, hrhs, hu ψ hψ hψ_cpt, mul_neg]

/-! ### Constant `W^{2,p}(Ω)` elements -/

/-- Canonical constant element `x ↦ c` in `TauCeti.Wkp volume Ω p 2` on bounded open `Ω`. -/
def wkpConst {N : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin N)))) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (c : ℝ) : TauCeti.Wkp volume Ω p 2 :=
  have := isFiniteMeasure_restrict_of_isBounded hΩ
  TauCeti.Wkp.mk 0 (TauCeti.W1p.const (mu := volume) (Omega := Ω) (p := p) c) 0 (by
    have h0 : TauCeti.Wkp.iteratedGradient 0
        (TauCeti.W1p.const (mu := volume) (Omega := Ω) (p := p) c : TauCeti.Wkp volume Ω p 1) =
        TauCeti.W1p.gradient (TauCeti.W1p.const (mu := volume) (Omega := Ω) (p := p) c) :=
      TauCeti.Wkp.iteratedGradient_zero _
    rw [h0, TauCeti.W1p.gradient_const]
    exact (TauCeti.hasWeakFDerivOn_zero.congr_ae (Lp.coeFn_zero _ p _).symm).congr_ae_deriv
      (Lp.coeFn_zero _ p _).symm)

/-- Almost everywhere on `Ω`, the value of `wkpConst hΩ p c` equals `c`. -/
theorem wkpConst_value_ae {N : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin N)))) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (c : ℝ) :
    (TauCeti.Wkp.value 2 (wkpConst hΩ p c) : _ → ℝ) =ᵐ[volume.restrict ↑Ω] fun _ ↦ c := by
  have := isFiniteMeasure_restrict_of_isBounded hΩ
  have hv : TauCeti.Wkp.value 2 (wkpConst hΩ p c) =
      Lp.const p (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))) c := by
    refine Eq.trans ?_
      ((TauCeti.Wkp.value_one (TauCeti.W1p.const (mu := volume) (Omega := Ω) (p := p) c)).trans
        (TauCeti.W1p.value_const c))
    simpa only [wkpConst] using
      TauCeti.Wkp.value_mk (mu := volume) (Omega := Ω) (p := p) 0
        (TauCeti.W1p.const (mu := volume) (Omega := Ω) (p := p) c) 0 _
  rw [hv]
  exact Lp.coeFn_const p _ c

/-- The weak second-order Hessian (`iteratedGradient 1`) of `wkpConst hΩ p c` vanishes. -/
@[simp, grind =]
theorem wkpConst_iteratedGradient {N : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin N)))) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (c : ℝ) : TauCeti.Wkp.iteratedGradient 1 (wkpConst hΩ p c) = 0 := by
  have := isFiniteMeasure_restrict_of_isBounded hΩ
  simpa only [wkpConst] using
    TauCeti.Wkp.iteratedGradient_mk (mu := volume) (Omega := Ω) (p := p) 0 _ 0 _

/-- The weak Laplacian of the constant element `wkpConst hΩ p c` vanishes. -/
@[simp, grind =]
theorem wkpWeakLaplacian_wkpConst {N : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin N)))) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (c : ℝ) : wkpWeakLaplacian (wkpConst hΩ p c) = 0 := by
  rw [wkpWeakLaplacian_def, wkpConst_iteratedGradient, map_zero]

/-- Norm of the constant `W^{2,p}(Ω)` element equals the `L^p(Ω)` norm of its value. -/
theorem norm_wkpConst_eq {N : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin N)))) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (c : ℝ) : ‖wkpConst hΩ p c‖ = ‖TauCeti.Wkp.value 2 (wkpConst hΩ p c)‖ := by
  have := isFiniteMeasure_restrict_of_isBounded hΩ
  have hsq := TauCeti.Wkp.norm_sq_eq_norm_lowerOrder_sq_add_norm_iteratedGradient_sq_succ 0
    (wkpConst hΩ p c)
  rw [wkpConst_iteratedGradient, norm_zero, zero_pow two_ne_zero, add_zero] at hsq
  have h1 : ‖wkpConst hΩ p c‖ = ‖TauCeti.Wkp.lowerOrder 1 (wkpConst hΩ p c)‖ := by
    nlinarith [norm_nonneg (wkpConst hΩ p c),
      norm_nonneg (TauCeti.Wkp.lowerOrder 1 (wkpConst hΩ p c))]
  have hlow : TauCeti.Wkp.lowerOrder 1 (wkpConst hΩ p c) =
      (TauCeti.W1p.const (mu := volume) (Omega := Ω) (p := p) c :
        TauCeti.Wkp volume Ω p 1) := by
    simpa only [wkpConst] using
      TauCeti.Wkp.lowerOrder_mk (mu := volume) (Omega := Ω) (p := p) 0
        (TauCeti.W1p.const (mu := volume) (Omega := Ω) (p := p) c) 0 _
  have hval : TauCeti.Wkp.value 2 (wkpConst hΩ p c) =
      TauCeti.W1p.value (TauCeti.W1p.const (mu := volume) (Omega := Ω) (p := p) c) :=
    (TauCeti.Wkp.value_succ 1 (wkpConst hΩ p c)).trans
      ((congrArg (TauCeti.Wkp.value 1) hlow).trans (TauCeti.Wkp.value_one _))
  refine h1.trans (by
    rw [hlow, hval]
    refine le_antisymm ?_ (TauCeti.W1p.norm_value_le _)
    have hle := TauCeti.W1p.norm_le_norm_value_add_norm_gradient
      (TauCeti.W1p.const (mu := volume) (Omega := Ω) (p := p) c)
    rw [TauCeti.W1p.gradient_const, norm_zero, add_zero] at hle
    exact hle)

/-- Constant `W^{2,p}(Ω)` functions on bounded open domains are Neumann compatible. -/
theorem isNeumannCompatibleW2p_const {N : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin N)))) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (c : ℝ) : IsNeumannCompatibleW2p Ω p (wkpConst hΩ p c) := fun ψ _ _ ↦ by
  have := isFiniteMeasure_restrict_of_isBounded hΩ
  have h1 : TauCeti.Wkp.firstOrder 1 (wkpConst hΩ p c) =
      (TauCeti.W1p.const (mu := volume) (Omega := Ω) (p := p) c : ↥(TauCeti.W1p volume Ω p)) := by
    have hlow : TauCeti.Wkp.lowerOrder 1 (wkpConst hΩ p c) =
        (TauCeti.W1p.const (mu := volume) (Omega := Ω) (p := p) c :
          ↥(TauCeti.W1p volume Ω p)) := by
      simpa only [wkpConst] using
        TauCeti.Wkp.lowerOrder_mk (mu := volume) (Omega := Ω) (p := p) 0
          (TauCeti.W1p.const (mu := volume) (Omega := Ω) (p := p) c) 0 _
    exact (TauCeti.Wkp.firstOrder_one _).trans hlow
  have hgrad : TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 (wkpConst hΩ p c)) = 0 := by
    rw [h1, TauCeti.W1p.gradient_const]
  rw [hgrad, wkpWeakLaplacian_wkpConst, integral_lp_zero_inner, integral_lp_zero_mul, neg_zero]

/-! ### Weak and strong parabolic homogeneous Neumann solutions -/

/-- Weak homogeneous Neumann heat solution of `κ ∂_t u - Δ u = f` on `Ω × (0, T)` with
non-degenerate horizon `0 < T` and diffusivity `0 < κ`, tested against temporal `φ ∈ C¹(ℝ)` with
`φ(T) = 0` and compactly supported spatial test functions `ψ ∈ C¹_c(ℝ^N)`. -/
@[expose]
def IsWeakNeumannHeatSolution {N : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin N))) (T κ : ℝ)
    (u₀ : EuclideanSpace ℝ (Fin N) → ℝ) (f u : EuclideanSpace ℝ (Fin N) × ℝ → ℝ)
    (uH1 : Lp (TauCeti.W1p volume Ω 2) 2 (volume.restrict (Ioo (0 : ℝ) T))) : Prop :=
  0 < T ∧ 0 < κ ∧
  MemLp u 2 (parabolicCylinderMeasure ↑Ω T) ∧
  (∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) T),
    (TauCeti.W1p.value (uH1 t) : _ → ℝ) =ᵐ[volume.restrict ↑Ω] fun x ↦ u (x, t)) ∧
  Integrable u₀ (volume.restrict ↑Ω) ∧ Integrable f (parabolicCylinderMeasure ↑Ω T) ∧
  ∀ (φ : ℝ → ℝ), ContDiff ℝ 1 φ → φ T = 0 →
    ∀ (ψ : EuclideanSpace ℝ (Fin N) → ℝ), ContDiff ℝ 1 ψ → HasCompactSupport ψ →
      -κ * (∫ z, u z * ψ z.1 * deriv φ z.2 ∂parabolicCylinderMeasure ↑Ω T) -
        κ * φ 0 * (∫ x in ↑Ω, u₀ x * ψ x) + (∫ t in Ioo 0 T, φ t *
          ∫ x in ↑Ω, inner ℝ (TauCeti.W1p.gradient (uH1 t) x) (gradient ψ x)) =
      ∫ z, f z * ψ z.1 * φ z.2 ∂parabolicCylinderMeasure ↑Ω T

/-- On a bounded open domain `Ω`, the weak homogeneous Neumann heat variational identity extends
from compactly supported spatial test functions `ψ ∈ C¹_c(ℝ^N)` to all global `ψ ∈ C¹(ℝ^N)`. -/
theorem isWeakNeumannHeatSolution_pairing_of_isBounded {N : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin N))))
    {T κ : ℝ} {u₀ : EuclideanSpace ℝ (Fin N) → ℝ} {f u : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    {uH1 : Lp (TauCeti.W1p volume Ω 2) 2 (volume.restrict (Ioo (0 : ℝ) T))}
    (hw : IsWeakNeumannHeatSolution Ω T κ u₀ f u uH1)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) (hφT : φ T = 0)
    {ψ : EuclideanSpace ℝ (Fin N) → ℝ} (hψ : ContDiff ℝ 1 ψ) :
    -κ * (∫ z, u z * ψ z.1 * deriv φ z.2 ∂parabolicCylinderMeasure ↑Ω T) -
      κ * φ 0 * (∫ x in ↑Ω, u₀ x * ψ x) + (∫ t in Ioo 0 T, φ t *
        ∫ x in ↑Ω, inner ℝ (TauCeti.W1p.gradient (uH1 t) x) (gradient ψ x)) =
      ∫ z, f z * ψ z.1 * φ z.2 ∂parabolicCylinderMeasure ↑Ω T := by
  obtain ⟨_, _, _, _, _, _, hvar⟩ := hw
  obtain ⟨g, hg_c1, hg_cpt, hg_eq⟩ := exists_bounded_cutoff_contDiff hΩ hψ
  have hid := hvar φ hφ hφT g hg_c1 hg_cpt
  have hcyl_mem : ∀ᵐ z : EuclideanSpace ℝ (Fin N) × ℝ ∂parabolicCylinderMeasure ↑Ω T,
      z.1 ∈ (Ω : Set (EuclideanSpace ℝ (Fin N))) := by
    rw [parabolicCylinderMeasure_def]
    exact Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem Ω.isOpen.measurableSet)
  have hu_eq : ∫ z, u z * ψ z.1 * deriv φ z.2 ∂parabolicCylinderMeasure ↑Ω T =
      ∫ z, u z * g z.1 * deriv φ z.2 ∂parabolicCylinderMeasure ↑Ω T :=
    integral_congr_ae (hcyl_mem.mono fun z hz ↦ by dsimp only; rw [(hg_eq z.1 hz).1])
  have hf_eq : ∫ z, f z * g z.1 * φ z.2 ∂parabolicCylinderMeasure ↑Ω T =
      ∫ z, f z * ψ z.1 * φ z.2 ∂parabolicCylinderMeasure ↑Ω T :=
    integral_congr_ae (hcyl_mem.mono fun z hz ↦ by dsimp only; rw [(hg_eq z.1 hz).1])
  have hu₀_eq : ∫ x in ↑Ω, u₀ x * ψ x = ∫ x in ↑Ω, u₀ x * g x :=
    setIntegral_congr_fun Ω.isOpen.measurableSet fun x hx ↦ by rw [(hg_eq x hx).1]
  have hgrad_eq : (∫ t in Ioo 0 T, φ t *
        ∫ x in ↑Ω, inner ℝ (TauCeti.W1p.gradient (uH1 t) x) (gradient ψ x)) =
      ∫ t in Ioo 0 T, φ t *
        ∫ x in ↑Ω, inner ℝ (TauCeti.W1p.gradient (uH1 t) x) (gradient g x) :=
    setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ congrArg (φ t * ·)
      (setIntegral_congr_fun Ω.isOpen.measurableSet fun x hx ↦ by rw [(hg_eq x hx).2])
  have hstep (a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂ : ℝ)
      (ha : a₁ = a₂) (hb : b₁ = b₂) (hc : c₁ = c₂) (hd : d₂ = d₁)
      (h : -κ * a₂ - κ * φ 0 * b₂ + c₂ = d₂) :
      -κ * a₁ - κ * φ 0 * b₁ + c₁ = d₁ := by subst ha hb hc hd; exact h
  exact hstep _ _ _ _ _ _ _ _ hu_eq hu₀_eq hgrad_eq hf_eq hid

/-- Bundled spatial (`L^p(0, T; W^{2,p}(Ω))`), temporal (`W^{1,p}(0, T; L^p(Ω))`), and
space-time (`L^p(Ω × (0, T))`) solution carriers for strong parabolic homogeneous Neumann `L^p`
solutions on `Ω × (0, T)`. -/
@[ext]
structure StrongNeumannLpTrajectory {N : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin N))) (T : ℝ)
    (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (μ : Measure (EuclideanSpace ℝ (Fin N)) := volume)
    (μQ : Measure (EuclideanSpace ℝ (Fin N) × ℝ) := parabolicCylinderMeasure ↑Ω T) where
  /-- Spatial regularity trajectory `sp ∈ L^p(0, T; W^{2,p}(Ω))`. -/
  sp : Lp (TauCeti.Wkp volume Ω p 2) p (volume.restrict (Ioo (0 : ℝ) T))
  /-- Temporal Bochner–Sobolev trajectory `tm ∈ W^{1,p}(0, T; L^p(Ω))`. -/
  tm : BochnerW1p T p (Lp ℝ p (μ.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))))
  /-- Space-time cylinder class `cyl ∈ L^p(Ω × (0, T))`. -/
  cyl : Lp ℝ p μQ
  /-- Space-time weak time-derivative class `dt ∈ L^p(Ω × (0, T))`. -/
  dt : Lp ℝ p μQ

/-- Strong parabolic homogeneous Neumann `L^p` solution predicate on a bundled
`StrongNeumannLpTrajectory Ω T p`. -/
@[expose]
def IsStrongNeumannLpSolution {N : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin N))) (T κ : ℝ)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (u₀ : TauCeti.Wkp volume Ω p 2)
    (f : Lp ℝ p (parabolicCylinderMeasure (Ω : Set (EuclideanSpace ℝ (Fin N))) T))
    (S : StrongNeumannLpTrajectory Ω T p) : Prop :=
  (∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) T),
    (TauCeti.Wkp.value 2 (S.sp t) : _ → ℝ) =ᵐ[volume.restrict ↑Ω]
      fun x ↦ (S.cyl : _ → ℝ) (x, t)) ∧
  (∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) T),
    ((bochnerW1pValue S.tm : ℝ → Lp ℝ p (volume.restrict ↑Ω)) t : _ → ℝ)
      =ᵐ[volume.restrict ↑Ω] fun x ↦ (S.cyl : _ → ℝ) (x, t)) ∧
  (∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) T),
    ((bochnerW1pDeriv S.tm : ℝ → Lp ℝ p (volume.restrict ↑Ω)) t : _ → ℝ)
      =ᵐ[volume.restrict ↑Ω] fun x ↦ (S.dt : _ → ℝ) (x, t)) ∧
  bochnerW1pHasTraceZero S.tm (TauCeti.Wkp.value 2 u₀) ∧
  (∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) T), IsNeumannCompatibleW2p Ω p (S.sp t)) ∧
  ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) T),
    (((κ • (bochnerW1pDeriv S.tm : ℝ → Lp ℝ p (volume.restrict ↑Ω)) t -
        wkpWeakLaplacian (S.sp t)) : Lp ℝ p (volume.restrict ↑Ω)) : _ → ℝ)
      =ᵐ[volume.restrict ↑Ω] fun x ↦ (f : _ → ℝ) (x, t)

/-- Trajectory uniqueness: equal cylinder classes `S₁.cyl =ᵐ S₂.cyl` force identical bundled
trajectories `S₁ = S₂`. -/
theorem eq_of_isStrongNeumannLpSolution_ae_eq {N : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    {T κ : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {u₀₁ u₀₂ : TauCeti.Wkp volume Ω p 2}
    {f₁ f₂ : Lp ℝ p (parabolicCylinderMeasure (Ω : Set (EuclideanSpace ℝ (Fin N))) T)}
    {S₁ S₂ : StrongNeumannLpTrajectory Ω T p}
    (h₁ : IsStrongNeumannLpSolution Ω T κ p u₀₁ f₁ S₁)
    (h₂ : IsStrongNeumannLpSolution Ω T κ p u₀₂ f₂ S₂)
    (hcyl : (S₁.cyl : _ → ℝ) =ᵐ[parabolicCylinderMeasure ↑Ω T] S₂.cyl) :
    S₁ = S₂ := by
  rcases S₁ with ⟨sp₁, tm₁, cyl₁, dt₁⟩
  rcases S₂ with ⟨sp₂, tm₂, cyl₂, dt₂⟩
  dsimp only at hcyl
  have hu : cyl₁ = cyl₂ := Lp.ext hcyl
  subst hu
  have hsp : sp₁ = sp₂ := Lp.ext <| by
    filter_upwards [h₁.1, h₂.1] with t ht₁ ht₂
    exact TauCeti.Wkp.ext 2 (Lp.ext (ht₁.trans ht₂.symm))
  have htm : tm₁ = tm₂ := by
    have hval : bochnerW1pValue tm₁ = bochnerW1pValue tm₂ := Lp.ext <| by
      filter_upwards [h₁.2.1, h₂.2.1] with t ht₁ ht₂
      exact Lp.ext (ht₁.trans ht₂.symm)
    rw [bochnerW1pValue_def, bochnerW1pValue_def] at hval
    exact TauCeti.WeakDerivStep.ext hval
  have hdt : dt₁ = dt₂ := Lp.ext <| ae_eq_parabolicCylinderMeasure_of_slice_ae
    (Lp.aestronglyMeasurable dt₁) (Lp.aestronglyMeasurable dt₂) (by
      filter_upwards [h₁.2.2.1, h₂.2.2.1] with t ht₁ ht₂
      rw [htm] at ht₁; exact ht₁.symm.trans ht₂)
  exact StrongNeumannLpTrajectory.ext hsp htm rfl hdt

private lemma ae_bound_continuous_Ioo {T : ℝ} {g : ℝ → ℝ} (hg : Continuous g) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) T), ‖g t‖ ≤ M := by
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := T)).exists_bound_of_continuousOn
    hg.continuousOn
  exact ⟨max B 0, le_max_right _ _, ae_mono (Measure.restrict_mono Ioo_subset_Icc_self le_rfl)
    ((ae_restrict_mem isClosed_Icc.measurableSet).mono fun t ht ↦
      (hB t ht).trans (le_max_left _ _))⟩

/-- Multiplication of an integrable parabolic-cylinder function by separated continuous spatial and
temporal test functions remains integrable on `parabolicCylinderMeasure Ω T`. -/
theorem integrable_parabolicCylinder_test_mul {N : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : Bornology.IsBounded Ω) {T : ℝ}
    {f : EuclideanSpace ℝ (Fin N) × ℝ → ℝ} (hf : Integrable f (parabolicCylinderMeasure Ω T))
    {ψ : EuclideanSpace ℝ (Fin N) → ℝ} (hψ : Continuous ψ) {g : ℝ → ℝ} (hg : Continuous g) :
    Integrable (fun z : EuclideanSpace ℝ (Fin N) × ℝ ↦ f z * ψ z.1 * g z.2)
      (parabolicCylinderMeasure Ω T) := by
  obtain ⟨M₁, _, hM₁⟩ := ae_bound_continuous_on_bounded hΩ hψ
  obtain ⟨M₂, _, hM₂⟩ := ae_bound_continuous_Ioo (T := T) hg
  have hbd : ∀ᵐ z : EuclideanSpace ℝ (Fin N) × ℝ ∂parabolicCylinderMeasure Ω T,
      ‖ψ z.1 * g z.2‖ ≤ M₁ * M₂ := by
    rw [parabolicCylinderMeasure_def]
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hM₁,
      Measure.quasiMeasurePreserving_snd.ae hM₂] with z hz₁ hz₂
    rw [norm_mul]; exact mul_le_mul hz₁ hz₂ (norm_nonneg _) (by positivity)
  refine (hf.bdd_mul ((hψ.comp continuous_fst).mul (hg.comp continuous_snd)).aestronglyMeasurable
    hbd).congr (.of_forall fun z ↦ by simp only [Pi.mul_apply, Function.comp_apply]; ring)

/-- Fubini factorization of space-time integrals against separated continuous test functions. -/
theorem integral_parabolicCylinderMeasure_mul {N : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : Bornology.IsBounded Ω) {T : ℝ}
    {f : EuclideanSpace ℝ (Fin N) × ℝ → ℝ} (hf : Integrable f (parabolicCylinderMeasure Ω T))
    {ψ : EuclideanSpace ℝ (Fin N) → ℝ} (hψ : Continuous ψ) {g : ℝ → ℝ} (hg : Continuous g) :
    ∫ z, f z * ψ z.1 * g z.2 ∂parabolicCylinderMeasure Ω T =
      ∫ t in Ioo 0 T, g t * ∫ x in Ω, f (x, t) * ψ x := by
  have hint := integrable_parabolicCylinder_test_mul hΩ hf hψ hg
  rw [parabolicCylinderMeasure_def] at hint ⊢; rw [integral_prod_symm _ hint]
  refine setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ ?_
  simp_rw [← integral_const_mul]; exact integral_congr_ae (.of_forall fun _ ↦ by dsimp only; ring)

private lemma integrableOn_mul_continuous_Ioo {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {T : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (L : X →L[ℝ] ℝ)
    (U : Lp X p (volume.restrict (Ioo (0 : ℝ) T))) {g : ℝ → ℝ} (hg : Continuous g) :
    IntegrableOn (fun t ↦ g t * L (U t)) (Ioo 0 T) volume := by
  have := isFiniteMeasure_restrict_Ioo_zero T; obtain ⟨_, _, hg_bd⟩ := ae_bound_continuous_Ioo hg
  exact (L.integrable_comp ((Lp.memLp U).integrable Fact.out)).bdd_mul
    hg.aestronglyMeasurable hg_bd

/-- Bochner `H¹(0, T; L²(Ω))` variational bridge into `IsWeakNeumannHeatSolution`. -/
theorem isWeakNeumannHeatSolution_of_bochnerH1 {N : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin N)))) {T κ : ℝ} (hκ : 0 < κ)
    {u₀ : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))))}
    {f u : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    {U_tm : BochnerW1p T 2 (Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))))}
    {uH1 : Lp (TauCeti.W1p volume Ω 2) 2 (volume.restrict (Ioo (0 : ℝ) T))}
    (hu_l2 : MemLp u 2 (parabolicCylinderMeasure ↑Ω T))
    (hf_l1 : Integrable f (parabolicCylinderMeasure ↑Ω T))
    (htr0 : bochnerW1pHasTraceZero U_tm u₀)
    (hUtm_u : ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) T),
      (bochnerW1pValue U_tm t : _ → ℝ) =ᵐ[volume.restrict ↑Ω] fun x ↦ u (x, t))
    (huH1_u : ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) T),
      (TauCeti.W1p.value (uH1 t) : _ → ℝ) =ᵐ[volume.restrict ↑Ω] fun x ↦ u (x, t))
    (hslice : ∀ (ψ : EuclideanSpace ℝ (Fin N) → ℝ), ContDiff ℝ 1 ψ → HasCompactSupport ψ →
      ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) T),
        κ * (∫ x in ↑Ω, (bochnerW1pDeriv U_tm t : _ → ℝ) x * ψ x) +
          (∫ x in ↑Ω, inner ℝ (TauCeti.W1p.gradient (uH1 t) x) (gradient ψ x)) =
        ∫ x in ↑Ω, f (x, t) * ψ x) :
    IsWeakNeumannHeatSolution Ω T κ u₀ f u uH1 := by
  have := isFiniteMeasure_parabolicCylinderMeasure hΩ T
  have := isFiniteMeasure_restrict_of_isBounded hΩ
  have hT : 0 < T := (bochnerW1pHasTraceZero_iff.mp htr0).1
  refine ⟨hT, hκ, hu_l2, huH1_u, (Lp.memLp u₀).integrable one_le_two, hf_l1,
    fun φ hφ hφT ψ hψ hψ_cpt ↦ ?_⟩
  obtain ⟨Lψ, hL⟩ := exists_lpSpatialPairingCLM hΩ 2 hψ.continuous
  obtain ⟨Gψ, hG⟩ := exists_w1pGradPairingCLM hΩ 2 hψ
  have hu_cyl : ∫ z, u z * ψ z.1 * deriv φ z.2 ∂parabolicCylinderMeasure ↑Ω T =
      ∫ t in Ioo 0 T, deriv φ t * Lψ (bochnerW1pValue U_tm t) := by
    rw [integral_parabolicCylinderMeasure_mul hΩ (hu_l2.integrable one_le_two) hψ.continuous
      (hφ.continuous_deriv le_rfl)]
    exact integral_congr_ae (hUtm_u.mono fun t ht ↦ by
      dsimp only; rw [hL]; exact congrArg (deriv φ t * ·)
        (integral_congr_ae (ht.symm.mono fun x hx ↦ by dsimp only at hx ⊢; rw [hx])))
  have hdt_int : IntegrableOn (fun t ↦ φ t * (κ * Lψ (bochnerW1pDeriv U_tm t))) (Ioo 0 T)
      volume := ((integrableOn_mul_continuous_Ioo Lψ (bochnerW1pDeriv U_tm)
      hφ.continuous).const_mul κ).congr (.of_forall fun _ ↦ by ring)
  have hsum : (∫ t in Ioo 0 T, φ t * (κ * Lψ (bochnerW1pDeriv U_tm t))) +
      (∫ t in Ioo 0 T, φ t * Gψ (uH1 t)) = ∫ t in Ioo 0 T, φ t * ∫ x in ↑Ω, f (x, t) * ψ x := by
    rw [← integral_add hdt_int (integrableOn_mul_continuous_Ioo Gψ uH1 hφ.continuous)]
    exact integral_congr_ae ((hslice ψ hψ hψ_cpt).mono fun t ht ↦ by
      dsimp only at ht ⊢; rw [← mul_add, hL, hG]; exact congrArg (φ t * ·) ht)
  have hscale : ∫ t in Ioo 0 T, φ t * (κ * Lψ (bochnerW1pDeriv U_tm t)) =
      κ * ∫ t in Ioo 0 T, φ t * Lψ (bochnerW1pDeriv U_tm t) := by
    rw [← integral_const_mul]; exact integral_congr_ae (.of_forall fun _ ↦ by dsimp only; ring)
  have hgrad_eq : (∫ t in Ioo 0 T, φ t * ∫ x in ↑Ω,
      inner ℝ (TauCeti.W1p.gradient (uH1 t) x) (gradient ψ x)) =
      ∫ t in Ioo 0 T, φ t * Gψ (uH1 t) :=
    integral_congr_ae (.of_forall fun t ↦ by dsimp only; rw [← hG])
  have hstep (uC uI u0I u0L gI gG fC fI d1 d2 : ℝ) (h1 : uC = uI) (h2 : uI = -φ 0 * u0L - d2)
      (h3 : u0L = u0I) (h4 : gI = gG) (h5 : fC = fI) (h6 : d1 = κ * d2) (h7 : d1 + gG = fI) :
      -κ * uC - κ * φ 0 * u0I + gI = fC := by subst h1 h2 h3 h4 h5 h6; linarith
  exact hstep _ _ _ _ _ _ _ _ _ _ hu_cyl (bochnerW1p_ibp_clm Lψ htr0 hφ hφT) (hL u₀) hgrad_eq
    (integral_parabolicCylinderMeasure_mul hΩ hf_l1 hψ.continuous hφ.continuous) hscale hsum

end PaperLib.PDE

/-! ### One-dimensional Neumann-compatibility witness and counterexample -/

namespace PaperLib.Analysis.NonlinearParabolicRegularity.NeumannSobolev

open Filter MeasureTheory Set TopologicalSpace Topology PaperLib.PDE TauCeti.PDE
open scoped ContDiff ENNReal InnerProductSpace Real

/-- The open unit interval `(0, 1)` realized as an open subset of `EuclideanSpace ℝ (Fin 1)`. -/
def openUnitIntervalFin1 : Opens (EuclideanSpace ℝ (Fin 1)) :=
  ⟨{x | x 0 ∈ Ioo (0 : ℝ) 1}, isOpen_Ioo.preimage (EuclideanSpace.proj (0 : Fin 1)).continuous⟩

/-- Underlying set of `openUnitIntervalFin1` as `{x | x 0 ∈ Ioo (0 : ℝ) 1}`. -/
theorem openUnitIntervalFin1_def :
    (openUnitIntervalFin1 : Set (EuclideanSpace ℝ (Fin 1))) = {x | x 0 ∈ Ioo (0 : ℝ) 1} := by
  rfl

/-- Membership criterion `x ∈ openUnitIntervalFin1 ↔ x 0 ∈ Ioo (0 : ℝ) 1`. -/
@[simp, grind =]
theorem mem_openUnitIntervalFin1_iff (x : EuclideanSpace ℝ (Fin 1)) :
    x ∈ openUnitIntervalFin1 ↔ x 0 ∈ Ioo (0 : ℝ) 1 := by
  rfl

/-- Positive nontrivial witness for `IsNeumannCompatibleW2p`: `x ↦ cos (π x₀)` on `(0, 1)`
is Neumann compatible in `W^{2,p}` with nonzero weak gradient and nonzero weak Laplacian. -/
theorem isNeumannCompatibleW2p_cosine_unitInterval (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    ∃ u : TauCeti.Wkp volume openUnitIntervalFin1 p 2,
      (TauCeti.Wkp.value 2 u : _ → ℝ)
        =ᵐ[volume.restrict ↑openUnitIntervalFin1] (fun x ↦ Real.cos (π * x 0)) ∧
      IsNeumannCompatibleW2p openUnitIntervalFin1 p u ∧
      ¬ ((TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u) : _ → _)
        =ᵐ[volume.restrict ↑openUnitIntervalFin1] 0) ∧
      ¬ ((wkpWeakLaplacian u : _ → ℝ) =ᵐ[volume.restrict ↑openUnitIntervalFin1] 0) := by
  let Ω₁ := openUnitIntervalFin1; let e := lineEquiv
  let proj0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 1)
  let f : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ Real.cos (π * proj0 x)
  have hf_sm : ContDiff ℝ ∞ f := Real.contDiff_cos.comp (contDiff_const.mul proj0.contDiff)
  obtain ⟨u, hu_val⟩ := TauCeti.Wkp.exists_value_ae_eq_of_contDiffOn_of_isCompact
    (mu := volume) (Omega := Ω₁) (p := p) 2 isOpen_univ (hf_sm.of_le (by simp)).contDiffOn
    (isSmoothConnectedDomain_Ioo_oneDim zero_lt_one).isBounded.isCompact_closure subset_closure
    (subset_univ _)
  have hf' : fderiv ℝ f = fun y ↦ (-π * Real.sin (π * y 0)) • proj0 := by
    ext y v
    have hd : HasDerivAt (fun s : ℝ ↦ Real.cos (π * s)) (-π * Real.sin (π * y 0)) (y 0) :=
      ((Real.hasDerivAt_cos (π * y 0)).comp (y 0)
        ((hasDerivAt_id (y 0)).const_mul π)).congr_deriv (by ring)
    exact congrArg (· v) (hd.comp_hasFDerivAt y proj0.hasFDerivAt).fderiv
  have hgrad_f : ∀ x, gradient f x = e (-π * Real.sin (π * x 0)) := fun x ↦ by
    have hd : HasDerivAt (fun s : ℝ ↦ Real.cos (π * s)) (-π * Real.sin (π * x 0)) (x 0) :=
      ((Real.hasDerivAt_cos (π * x 0)).comp (x 0)
        ((hasDerivAt_id (x 0)).const_mul π)).congr_deriv (by ring)
    change gradient (fun y ↦ Real.cos (π * y 0)) x = _
    rw [gradient_comp_apply_zero (g := fun s ↦ Real.cos (π * s)), hd.deriv]
  have hlap_f : ∀ x, Laplacian.laplacian f x = -(π ^ 2) * Real.cos (π * x 0) := fun x ↦ by
    rw [← sum_diag_hessianMatrix_eq_laplacian, Fin.sum_univ_one, hessianMatrix_apply, hf']
    have hd2 : HasDerivAt (fun s : ℝ ↦ -π * Real.sin (π * s)) (-(π ^ 2) * Real.cos (π * x 0))
        (x 0) := (((Real.hasDerivAt_sin (π * x 0)).comp (x 0)
      ((hasDerivAt_id (x 0)).const_mul π)).const_mul (-π)).congr_deriv (by ring)
    change fderiv ℝ (fun y ↦ ((fun s ↦ -π * Real.sin (π * s)) ∘ proj0) y • proj0) x _ _ = _
    rw [((hd2.comp_hasFDerivAt x proj0.hasFDerivAt).smul_const proj0).fderiv]
    simp [proj0, EuclideanSpace.proj]
  have hu_grad : (TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u) : _ → _)
      =ᵐ[volume.restrict ↑Ω₁] fun x ↦ e (-π * Real.sin (π * x 0)) := by
    have h1 := TauCeti.Wkp.iteratedGradient_ae_eq_of_contDiffOn 0 (TauCeti.Wkp.lowerOrder 1 u)
      (hf_sm.of_le (by simp)).contDiffOn (by simpa only [TauCeti.Wkp.value_succ] using hu_val)
    rw [← TauCeti.Wkp.gradient_firstOrder_one] at h1
    exact h1.trans (.of_forall fun x ↦ by rw [TauCeti.iteratedGradientChain_zero, hgrad_f x])
  have hu_lap : (wkpWeakLaplacian u : _ → ℝ)
      =ᵐ[volume.restrict ↑Ω₁] fun x ↦ -(π ^ 2) * Real.cos (π * x 0) :=
    (wkpWeakLaplacian_ae_eq_of_contDiffOn u (hf_sm.of_le (by simp)).contDiffOn hu_val).trans
      (.of_forall hlap_f)
  have hpre : e ⁻¹' ↑Ω₁ = Ioo (0 : ℝ) 1 := by
    ext t; simp [Ω₁, openUnitIntervalFin1, e]
  refine ⟨u, hu_val, fun ψ hψ _hψ_cpt ↦ ?_, fun h0 ↦ ?_, fun h0 ↦ ?_⟩
  · have hlhs : ∫ x in ↑Ω₁, inner ℝ (TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u) x)
        (gradient ψ x) = ∫ t in Ioo (0 : ℝ) 1, (-π * Real.sin (π * t)) * deriv (ψ ∘ e) t := by
      rw [integral_congr_ae (hu_grad.mono fun x hx ↦ congrArg (inner ℝ · (gradient ψ x)) hx),
        ← e.measurePreserving.setIntegral_preimage_emb e.toHomeomorph.measurableEmbedding, hpre]
      refine setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ ?_
      have hd : deriv (ψ ∘ e) t = inner ℝ (e 1) (gradient ψ (e t)) := by
        have h1 : HasDerivAt (ψ ∘ e) (fderiv ℝ ψ (e t) (e 1)) t :=
          (hψ.differentiable one_ne_zero (e t)).hasFDerivAt.comp_hasDerivAt t
            (by simpa using (e.toContinuousLinearMap.hasFDerivAt (x := t)).hasDerivAt)
        rw [h1.deriv, gradient, real_inner_comm]; simp [InnerProductSpace.toDual_symm_apply]
      rw [show (e t) 0 = t by simp [e],
        show e (-π * Real.sin (π * t)) = (-π * Real.sin (π * t)) • e 1 by
          rw [← map_smul, smul_eq_mul, mul_one], real_inner_smul_left, hd]
    have hrhs : ∫ x in ↑Ω₁, (wkpWeakLaplacian u : _ → ℝ) x * ψ x =
        ∫ t in Ioo (0 : ℝ) 1, (-(π ^ 2) * Real.cos (π * t)) * ψ (e t) := by
      rw [integral_congr_ae (hu_lap.mono fun x hx ↦ congrArg (· * ψ x) hx),
        ← e.measurePreserving.setIntegral_preimage_emb e.toHomeomorph.measurableEmbedding, hpre]
      exact setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ by simp [e]
    rw [hlhs, hrhs]; have hψe : ContDiff ℝ 1 (ψ ∘ e) := hψ.comp e.contDiff
    have hint1 : IntervalIntegrable
        (fun t ↦ (-π * Real.sin (π * t)) * deriv (ψ ∘ e) t) volume 0 1 :=
      ((continuous_const.mul (Real.continuous_sin.comp
        (continuous_const.mul continuous_id))).mul (hψe.continuous_deriv le_rfl)).intervalIntegrable
        0 1
    have hint2 : IntervalIntegrable
        (fun t ↦ (-(π ^ 2) * Real.cos (π * t)) * ψ (e t)) volume 0 1 :=
      ((continuous_const.mul (Real.continuous_cos.comp
        (continuous_const.mul continuous_id))).mul hψe.continuous).intervalIntegrable 0 1
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t ↦ (-π * Real.sin (π * t)) * (ψ ∘ e) t)
      (f' := fun t ↦ (-(π ^ 2) * Real.cos (π * t)) * ψ (e t) +
        (-π * Real.sin (π * t)) * deriv (ψ ∘ e) t) (a := 0) (b := 1)
      (fun t _ ↦ ((((Real.hasDerivAt_sin (π * t)).comp t
        ((hasDerivAt_id t).const_mul π)).const_mul (-π)).mul
        (hψe.differentiable one_ne_zero t).hasDerivAt).congr_deriv
        (by dsimp only [Function.comp_apply]; ring)) (hint2.add hint1)
    rw [intervalIntegral.integral_add hint2 hint1] at hftc
    simp only [mul_zero, Real.sin_zero, mul_one, Real.sin_pi, zero_mul, sub_self] at hftc
    rw [← integral_Ioc_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le zero_le_one,
      ← intervalIntegral.integral_of_le zero_le_one]; linarith
  · have hcoord : -π * Real.sin (π * (1 / 2 : ℝ)) = 0 := by
      have h0' := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0)
        (Measure.eqOn_open_of_ae_eq (hu_grad.symm.trans h0) Ω₁.isOpen
          (e.continuous.comp (continuous_const.mul (Real.continuous_sin.comp
            (continuous_const.mul proj0.continuous)))).continuousOn continuousOn_const
          (by simp [Ω₁, openUnitIntervalFin1, e]; norm_num :
            e (1 / 2) ∈ (Ω₁ : Set (EuclideanSpace ℝ (Fin 1)))))
      simpa [e] using h0'
    rw [show π * (1 / 2 : ℝ) = π / 2 by ring, Real.sin_pi_div_two, mul_one, neg_eq_zero] at hcoord
    exact Real.pi_ne_zero hcoord
  · have hval : -(π ^ 2) * Real.cos (π * (1 / 4 : ℝ)) = 0 := by
      have h0' := Measure.eqOn_open_of_ae_eq (hu_lap.symm.trans h0) Ω₁.isOpen
        (continuous_const.mul hf_sm.continuous).continuousOn continuousOn_const
        (by simp [Ω₁, openUnitIntervalFin1, e]; norm_num :
          e (1 / 4) ∈ (Ω₁ : Set (EuclideanSpace ℝ (Fin 1))))
      simpa [e, f, proj0] using h0'
    rw [show π * (1 / 4 : ℝ) = π / 4 by ring, Real.cos_pi_div_four] at hval
    exact (mul_neg_of_neg_of_pos (neg_lt_zero.mpr (sq_pos_of_pos Real.pi_pos)) (by positivity)).ne
      hval

/-- Sharpness counterexample: `x ↦ x ⟨0, hN⟩` fails `IsNeumannCompatibleW2p` on any nonempty
bounded open domain `Ω ⊆ ℝ^N` (`N > 0`). -/
theorem not_isNeumannCompatibleW2p_coord {N : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hN : 0 < N) (hΩ_bdd : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin N))))
    (hΩ_ne : (Ω : Set (EuclideanSpace ℝ (Fin N))).Nonempty)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (u₀ : TauCeti.Wkp volume Ω p 2)
    (hu₀ : (TauCeti.Wkp.value 2 u₀ : _ → ℝ) =ᵐ[volume.restrict ↑Ω] fun x ↦ x ⟨0, hN⟩) :
    ¬ IsNeumannCompatibleW2p Ω p u₀ := by
  intro hcompat; let i₀ : Fin N := ⟨0, hN⟩
  let φ : EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ := EuclideanSpace.proj i₀
  have hgrad_φ : ∀ x, gradient (φ : _ → ℝ) x = EuclideanSpace.single i₀ 1 := fun x ↦
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin N))).injective <| by
      ext v; rw [gradient, LinearIsometryEquiv.apply_symm_apply, φ.hasFDerivAt.fderiv]
      simp [φ, EuclideanSpace.inner_single_left]
  have hu₀' : (TauCeti.Wkp.value 2 u₀ : _ → ℝ) =ᵐ[volume.restrict ↑Ω] φ := hu₀
  have hu_grad : (TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u₀) : _ → _)
      =ᵐ[volume.restrict ↑Ω] fun _ ↦ EuclideanSpace.single i₀ (1 : ℝ) := by
    have h1 := TauCeti.Wkp.iteratedGradient_ae_eq_of_contDiffOn 0 (TauCeti.Wkp.lowerOrder 1 u₀)
      (φ.contDiff (n := 1)).contDiffOn (by simpa only [TauCeti.Wkp.value_succ] using hu₀')
    rw [← TauCeti.Wkp.gradient_firstOrder_one] at h1
    exact h1.trans (.of_forall fun x ↦ by rw [TauCeti.iteratedGradientChain_zero, hgrad_φ x])
  have hu_lap : (wkpWeakLaplacian u₀ : _ → ℝ) =ᵐ[volume.restrict ↑Ω] 0 :=
    (wkpWeakLaplacian_ae_eq_of_contDiffOn u₀ (φ.contDiff (n := 2)).contDiffOn hu₀').trans
      (.of_forall fun x ↦ by
        rw [← sum_diag_hessianMatrix_eq_laplacian]; refine Finset.sum_eq_zero fun i _ ↦ ?_
        rw [hessianMatrix_apply,
          show fderiv ℝ (φ : _ → ℝ) = fun _ ↦ φ from funext fun _ ↦ φ.fderiv,
          fderiv_const_apply]; simp)
  have hibp := isNeumannCompatibleW2p_pairing_of_isBounded hΩ_bdd hcompat (φ.contDiff (n := 1))
  have hrhs : ∫ x in ↑Ω, (wkpWeakLaplacian u₀ : _ → ℝ) x * φ x = 0 :=
    integral_eq_zero_of_ae (hu_lap.mono fun x hx ↦ by
      dsimp only at hx ⊢; rw [hx, Pi.zero_apply, zero_mul])
  have hc : (fun x ↦ inner ℝ (TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u₀) x)
        (gradient (φ : _ → ℝ) x)) =ᵐ[volume.restrict ↑Ω] fun _ ↦ (1 : ℝ) :=
    hu_grad.mono fun x hx ↦ by
      dsimp only; rw [hx, hgrad_φ x, EuclideanSpace.inner_single_left]; simp
  rw [integral_congr_ae hc, setIntegral_const, smul_eq_mul, mul_one, Measure.real,
    hrhs, neg_zero] at hibp
  exact (ENNReal.toReal_pos (Ω.isOpen.measure_pos volume hΩ_ne).ne'
    hΩ_bdd.measure_lt_top.ne).ne' hibp

end PaperLib.Analysis.NonlinearParabolicRegularity.NeumannSobolev


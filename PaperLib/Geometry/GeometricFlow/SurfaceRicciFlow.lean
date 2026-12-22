module

public import PaperLib.Geometry.GeometricFlowsMinMax.GeneralMetricFlows
public import PaperLib.Meta.Megatheorem

import PaperLib.Geometry.GeometricFlow.SurfaceConformalFlow
import PaperLib.Geometry.Riemannian.EikonalDescent
import PaperLib.Geometry.Riemannian.ParametricPoisson
import PaperLib.Geometry.RiemannianMetric.DistanceVolume
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Geometry.Manifold.Riemannian.Bochner.Basic

/-!
# Normalized Ricci Flow and Curvature Uniformization on Closed Surfaces

Building on `PaperLib.Geometry.GeometricFlowsMinMax.GeneralMetricFlows`,
`PaperLib.Geometry.GeometricFlow.SurfaceConformalFlow`, and
`PaperLib.Geometry.Riemannian.ParametricPoisson`, this module develops surface normalized
Ricci flow infrastructure on compact boundaryless smooth `2`-manifolds:

1. **Unmarked theorems** (proved under standard Lean axioms):
   * `PaperLib.Manifold.metricRicciCLM_eq_half_scalarCurvature_mul_inner_of_finrank_two`: on any
     smooth `2`-manifold (`finrank ℝ E = 2`), `metricRicciCLM g x v w = (R_g(x) / 2) * g_x(v, w)`.
   * `PaperLib.Manifold.metricAverageScalarCurvature_eq_of_const`: if `R_g ≡ r₀` on compact
     nonempty `M`, then `metricAverageScalarCurvature I M g = r₀`.
   * `PaperLib.Manifold.tendsto_metricTotalVolume_of_metric_ratio_atTop` and
     `PaperLib.Manifold.metricTotalVolume_eq_of_metric_ratio_atTop`: uniform two-sided metric ratio
     convergence `g(t) → g_bar` as `t → ∞` implies `Vol(M, g(t)) → Vol(M, g_bar)`, hence preserves
     constant total volume in the limit.
   * `PaperLib.Manifold.isSmoothNormalizedRicciFlowOn_const_of_const_scalarCurvature_surface`: any
     metric of constant scalar curvature `r₀` on a compact nonempty boundaryless `2`-manifold
     generates a stationary smooth normalized Ricci flow satisfying uniform convergence and all
     three Chow–Knopf curvature bounds.
   * `PaperLib.Manifold.not_bounded_scalarCurvature_of_fast_shrinking_metric_surface`: on a compact
     nonempty boundaryless `2`-manifold of constant positive scalar curvature `R₀ > 0`, the fast
     homothetic family `g(t) = exp(-2 R₀ t) g₀` fails the normalized Ricci flow PDE and violates the
     exponential upper bound `r + C exp(r t)` for every `C > 0`.
   * `PaperLib.Manifold.chowKnopf_surface_normalizedRicciFlow_scalarCurvature_bounds` (Hamilton
     1988; Chow 1991; Chow–Knopf 2004, Proposition 5.18) and its `[0, ∞)` / `[0, T)` corollaries
     `PaperLib.Manifold.IsSmoothNormalizedRicciFlowOn.exists_surface_scalarCurvature_bounds_Ici` and
     `PaperLib.Manifold.IsSmoothNormalizedRicciFlowOn.exists_surface_scalarCurvature_bounds_Ico`,
     proved unconditionally under standard Lean axioms via the conformal curvature potential and
     Bochner's formula.
2. **Canonical published `megatheorem` pillar and `@[megatheorem_corollary]` consequence**:
   * `PaperLib.Manifold.hamilton_chow_surface_normalizedRicciFlow` (Hamilton 1988; Chow 1991;
     Chow–Knopf 2004, Theorem 5.1) and its oriented Gauss–Bonnet corollary
     `PaperLib.Manifold.hamilton_chow_surface_normalizedRicciFlow_oriented`.

## References

* Jia-Yong Wu, Er-Min Wang, Yu Zheng, *First eigenvalue of the $p$-Laplace operator along the
  Ricci flow*, arXiv:0912.4775 (2010) (source licensed under CC BY 3.0).
-/

public noncomputable section

open Bundle ContinuousLinearMap CovariantDerivative Filter Function Manifold MeasureTheory Metric
  Module Set TauCeti TauCeti.Manifold Topology
open scoped ContDiff InnerProductSpace Manifold RealInnerProductSpace TauCeti Topology

namespace PaperLib.Manifold

/-! ### 1. Volume Stability, Constant-Curvature Equilibria, and Sharpness (Standard Axioms) -/

section StandardAxioms

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- On a `2`-dimensional smooth manifold, the bundled Ricci bilinear form of any smooth Riemannian
metric `g` equals half its scalar curvature times `g`. -/
theorem metricRicciCLM_eq_half_scalarCurvature_mul_inner_of_finrank_two
    [T2Space M] (hdim : finrank ℝ E = 2)
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (x : M) (v w : TangentSpace I x) :
    metricRicciCLM g x v w = (metricScalarCurvature g x / 2) * g.inner x v w := by
  let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨g.toRiemannianMetric⟩
  let _ : IsContMDiffRiemannianBundle I ∞ E (fun y : M ↦ TangentSpace I y) :=
    Bundle.instIsContMDiffRiemannianBundle g
  rw [metricRicciCLM_eq_ricciTensorCLM g (fun _ _ _ ↦ rfl), ricciTensorCLM_apply,
    metricScalarCurvature_eq_scalarCurvature g (fun _ _ _ ↦ rfl) x]
  exact CovariantDerivative.ricciTensor_eq_half_scalarCurvature_mul_inner_of_finrank_two hdim x v w

/-- If a smooth Riemannian metric `g` on a compact nonempty manifold has constant scalar curvature
`r₀`, then `metricAverageScalarCurvature I M g = r₀`. -/
theorem metricAverageScalarCurvature_eq_of_const
    [T2Space M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [Nonempty M]
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    {r₀ : ℝ} (hR : ∀ x : M, metricScalarCurvature g x = r₀) :
    metricAverageScalarCurvature I M g = r₀ := by
  rw [metricAverageScalarCurvature_def, show (fun x ↦ metricScalarCurvature g x) = fun _ ↦ r₀ from
    funext hR, integral_const, smul_eq_mul, ← metricTotalVolume_def]
  exact mul_div_cancel_left₀ r₀ (metricTotalVolume_pos g).ne'

/-- Uniform two-sided metric ratio convergence `g(t) → g_bar` as `t → ∞` on a compact smooth
manifold implies `metricTotalVolume I M (g t) → metricTotalVolume I M g_bar`. -/
theorem tendsto_metricTotalVolume_of_metric_ratio_atTop
    [MeasurableSpace M] [BorelSpace M] [CompactSpace M]
    {g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    {g_bar : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    (hratio : ∀ ε > 0, ∀ᶠ t in atTop, ∀ (x : M) (v : TangentSpace I x),
      (1 + ε)⁻¹ * g_bar.inner x v v ≤ (g t).inner x v v ∧
        (g t).inner x v v ≤ (1 + ε) * g_bar.inner x v v) :
    Tendsto (fun t ↦ metricTotalVolume I M (g t)) atTop (𝓝 (metricTotalVolume I M g_bar)) := by
  let q : ℝ := (finrank ℝ E : ℝ) / 2
  let V_bar : ℝ := metricTotalVolume I M g_bar
  have hvol_eq (g' : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)) :
      metricTotalVolume I M g' = (g'.volume Set.univ).toReal := by
    rw [metricTotalVolume_def, Measure.real, metricRiemannianVolume_def,
      g'.volume_eq_riemannianVolume]
    rfl
  have hfin_bar : g_bar.volume Set.univ ≠ ⊤ := measure_ne_top g_bar.volume Set.univ
  have hcont_lo : ContinuousAt (fun δ : ℝ ↦ ((1 + δ)⁻¹) ^ q * V_bar) 0 := by
    refine (ContinuousAt.rpow ?_ continuousAt_const (Or.inl (by norm_num))).mul continuousAt_const
    exact (continuousAt_const.add continuousAt_id).inv₀ (by norm_num)
  have hcont_up : ContinuousAt (fun δ : ℝ ↦ (1 + δ) ^ q * V_bar) 0 :=
    ((continuousAt_const.add continuousAt_id).rpow continuousAt_const
      (Or.inl (by norm_num))).mul continuousAt_const
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hlo_nhds : ∀ᶠ δ : ℝ in 𝓝 0, V_bar - ε < ((1 + δ)⁻¹) ^ q * V_bar :=
    hcont_lo.tendsto.eventually (Ioi_mem_nhds (by
      change V_bar - ε < ((1 + (0 : ℝ))⁻¹) ^ q * V_bar
      rw [add_zero, inv_one, Real.one_rpow, one_mul]; linarith))
  have hup_nhds : ∀ᶠ δ : ℝ in 𝓝 0, (1 + δ) ^ q * V_bar < V_bar + ε :=
    hcont_up.tendsto.eventually (Iio_mem_nhds (by
      change (1 + (0 : ℝ)) ^ q * V_bar < V_bar + ε
      rw [add_zero, Real.one_rpow, one_mul]; linarith))
  obtain ⟨r₁, hr₁_pos, hb₁⟩ := Metric.eventually_nhds_iff_ball.mp (hlo_nhds.and hup_nhds)
  let δ : ℝ := r₁ / 2
  have hδ_pos : 0 < δ := half_pos hr₁_pos
  have h1δ_pos : 0 < 1 + δ := by linarith
  obtain ⟨hδ_lo, hδ_up⟩ := hb₁ δ (by
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_pos hδ_pos]
    exact half_lt_self hr₁_pos)
  filter_upwards [hratio δ hδ_pos] with t ht
  have hvr_lo (x : M) : ((1 + δ)⁻¹) ^ q ≤ g_bar.volumeRatio (g t) x :=
    g_bar.rpow_le_volumeRatio_of_forall_inner_le (inv_nonneg.mpr h1δ_pos.le)
      (fun z v ↦ (ht z v).1) x
  have hvr_up (x : M) : g_bar.volumeRatio (g t) x ≤ (1 + δ) ^ q :=
    g_bar.volumeRatio_le_rpow_of_forall_inner_le h1δ_pos (fun z v ↦ (ht z v).2) x
  have hgt_lint : (g t).volume Set.univ =
      ∫⁻ x : M, ENNReal.ofReal (g_bar.volumeRatio (g t) x) ∂g_bar.volume := by
    rw [← lintegral_one, g_bar.lintegral_volume_eq_lintegral_volumeRatio_mul (g t)]
    simp only [mul_one]
  have hle_lo_enn :
      ENNReal.ofReal (((1 + δ)⁻¹) ^ q) * g_bar.volume Set.univ ≤ (g t).volume Set.univ := by
    rw [hgt_lint, ← lintegral_const]
    exact lintegral_mono fun x ↦ ENNReal.ofReal_le_ofReal (hvr_lo x)
  have hle_up_enn :
      (g t).volume Set.univ ≤ ENNReal.ofReal ((1 + δ) ^ q) * g_bar.volume Set.univ := by
    rw [hgt_lint, ← lintegral_const]
    exact lintegral_mono fun x ↦ ENNReal.ofReal_le_ofReal (hvr_up x)
  have hlo_real : ((1 + δ)⁻¹) ^ q * V_bar ≤ metricTotalVolume I M (g t) := by
    have hm := ENNReal.toReal_mono (measure_ne_top (g t).volume Set.univ) hle_lo_enn
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.rpow_nonneg (inv_nonneg.mpr h1δ_pos.le) _),
      ← hvol_eq g_bar, ← hvol_eq (g t)] at hm
    exact hm
  have hup_real : metricTotalVolume I M (g t) ≤ (1 + δ) ^ q * V_bar := by
    have hm := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin_bar) hle_up_enn
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.rpow_nonneg h1δ_pos.le _),
      ← hvol_eq g_bar, ← hvol_eq (g t)] at hm
    exact hm
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

/-- If `g(t)` converges uniformly in metric ratio to `g_bar` as `t → ∞` and has eventually constant
total volume `V`, then `metricTotalVolume I M g_bar = V`. -/
theorem metricTotalVolume_eq_of_metric_ratio_atTop
    [MeasurableSpace M] [BorelSpace M] [CompactSpace M]
    {g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    {g_bar : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)} {V : ℝ}
    (hratio : ∀ ε > 0, ∀ᶠ t in atTop, ∀ (x : M) (v : TangentSpace I x),
      (1 + ε)⁻¹ * g_bar.inner x v v ≤ (g t).inner x v v ∧
        (g t).inner x v v ≤ (1 + ε) * g_bar.inner x v v)
    (hvol : ∀ᶠ t in atTop, metricTotalVolume I M (g t) = V) :
    metricTotalVolume I M g_bar = V :=
  tendsto_nhds_unique (tendsto_metricTotalVolume_of_metric_ratio_atTop hratio)
    (tendsto_const_nhds.congr' (hvol.mono fun _ ht ↦ ht.symm))

/-- **Stationary Constant-Curvature Base Case on Closed Surfaces**:
on any compact nonempty smooth `2`-manifold, a metric `g₀` of constant scalar
curvature `r₀` has `metricAverageScalarCurvature I M g₀ = r₀`, generates a stationary smooth
normalized Ricci flow `fun _ ↦ g₀` on `Set.univ` converging uniformly to `g₀`, and satisfies all
three Chow–Knopf scalar curvature bounds for every `C > 0` and every `t ≥ 0`. -/
theorem isSmoothNormalizedRicciFlowOn_const_of_const_scalarCurvature_surface
    [T2Space M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [Nonempty M]
    (hdim : finrank ℝ E = 2)
    (g₀ : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    {r₀ : ℝ} (hR : ∀ x : M, metricScalarCurvature g₀ x = r₀) :
    let g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x) := fun _ ↦ g₀
    let r := metricAverageScalarCurvature I M g₀
    r = r₀ ∧
    IsSmoothNormalizedRicciFlowOn g Set.univ ∧
    (∀ ε > 0, ∀ᶠ t in atTop, ∀ (x : M) (v : TangentSpace I x),
      (1 + ε)⁻¹ * g₀.inner x v v ≤ (g t).inner x v v ∧
        (g t).inner x v v ≤ (1 + ε) * g₀.inner x v v) ∧
    (∀ {C : ℝ}, 0 < C → ∀ {t : ℝ}, 0 ≤ t → ∀ x : M,
      (r < 0 → r - C * Real.exp (r * t) ≤ metricScalarCurvature (g t) x ∧
        metricScalarCurvature (g t) x ≤ r + C * Real.exp (r * t)) ∧
      (r = 0 → -C / (1 + C * t) ≤ metricScalarCurvature (g t) x ∧
        metricScalarCurvature (g t) x ≤ C) ∧
      (0 < r → -C * Real.exp (r * t) ≤ metricScalarCurvature (g t) x ∧
        metricScalarCurvature (g t) x ≤ r + C * Real.exp (r * t))) := by
  have hr : metricAverageScalarCurvature I M g₀ = r₀ :=
    metricAverageScalarCurvature_eq_of_const g₀ hR
  refine ⟨hr, ?_, ?_, ?_⟩
  · refine ⟨(g₀.contMDiff.comp (contMDiff_snd (I := 𝓘(ℝ)) (J := I))).contMDiffOn,
      fun t _ x v w ↦ ?_⟩
    have hRic := metricRicciCLM_eq_half_scalarCurvature_mul_inner_of_finrank_two hdim g₀ x v w
    rw [hRic, hR x, hr, hdim]
    push_cast
    have hzero : -2 * (r₀ / 2 * g₀.inner x v w) + 2 / 2 * r₀ * g₀.inner x v w = 0 := by ring
    rw [hzero]
    exact hasDerivAt_const t (g₀.inner x v w)
  · intro ε hε
    refine Filter.Eventually.of_forall fun _ x v ↦ ?_
    have hinv_le : (1 + ε)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
    have hnn : 0 ≤ g₀.inner x v v := by
      by_cases hv : v = 0
      · subst hv; simp
      · exact (g₀.pos x v hv).le
    exact ⟨by simpa using mul_le_mul_of_nonneg_right hinv_le hnn,
      by simpa using mul_le_mul_of_nonneg_right (by linarith : (1 : ℝ) ≤ 1 + ε) hnn⟩
  · intro C hC t ht x
    have hexp : 0 < C * Real.exp (metricAverageScalarCurvature I M g₀ * t) :=
      mul_pos hC (Real.exp_pos _)
    rw [hR x, hr]
    rw [hr] at hexp
    refine ⟨fun _ ↦ ⟨by linarith, by linarith⟩, fun hr0 ↦ ?_,
      fun hr_pos ↦ ⟨by linarith, by linarith⟩⟩
    rw [hr0, neg_div]
    have hden : 0 < 1 + C * t := by positivity
    have hdiv_pos : 0 < C / (1 + C * t) := div_pos hC hden
    exact ⟨by linarith, hC.le⟩

/-- **Hypothesis Sharpness for the Normalized Ricci Flow Equation on Surfaces**:
on any compact nonempty smooth `2`-manifold carrying a metric `g₀` of constant
positive scalar curvature `R₀ > 0`, the smooth fast-shrinking family `g(t) = exp(-2 R₀ t) • g₀`
starts at `g₀`, does not solve the normalized Ricci flow on `[0, ∞)`, and violates the Chow–Knopf
upper bound `r + C exp(r t)` for every `C > 0`. -/
theorem not_bounded_scalarCurvature_of_fast_shrinking_metric_surface
    [T2Space M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [Nonempty M]
    (hdim : finrank ℝ E = 2)
    (g₀ : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    {R₀ : ℝ} (hR₀_pos : 0 < R₀) (hR : ∀ x : M, metricScalarCurvature g₀ x = R₀) :
    let g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x) :=
      fun t ↦ g₀.rescale (fun _ ↦ Real.exp (-2 * R₀ * t)) contMDiff_const (fun _ ↦ Real.exp_pos _)
    let r := metricAverageScalarCurvature I M g₀
    g 0 = g₀ ∧
    r = R₀ ∧
    ¬ IsSmoothNormalizedRicciFlowOn g (Ici 0) ∧
    (∀ C : ℝ, 0 < C → ∃ t ∈ Ici (0 : ℝ), ∃ x : M,
      r + C * Real.exp (r * t) < metricScalarCurvature (g t) x) := by
  dsimp only
  let g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x) :=
    fun t ↦ g₀.rescale (fun _ ↦ Real.exp (-2 * R₀ * t)) contMDiff_const (fun _ ↦ Real.exp_pos _)
  have hr : metricAverageScalarCurvature I M g₀ = R₀ :=
    metricAverageScalarCurvature_eq_of_const g₀ hR
  have hg0 : g 0 = g₀ := by
    ext x v w
    simp [g]
  refine ⟨hg0, hr, ?_, ?_⟩
  · intro (hflow : IsSmoothNormalizedRicciFlowOn g (Ici 0))
    obtain ⟨x₀⟩ := (inferInstance : Nonempty M)
    have hrank_tx : finrank ℝ (TangentSpace I x₀) = 2 := hdim
    have hnt : Nontrivial (TangentSpace I x₀) :=
      Module.nontrivial_of_finrank_pos (by omega : 0 < finrank ℝ (TangentSpace I x₀))
    obtain ⟨v₀, hv₀⟩ := exists_ne (0 : TangentSpace I x₀)
    have hg_pos : 0 < g₀.inner x₀ v₀ v₀ := g₀.pos x₀ v₀ hv₀
    have hd_flow := hflow.flow 0 self_mem_Ici x₀ v₀ v₀
    rw [hg0, metricRicciCLM_eq_half_scalarCurvature_mul_inner_of_finrank_two hdim g₀ x₀ v₀ v₀,
      hR x₀, hr, hdim] at hd_flow
    push_cast at hd_flow
    have hrhs0 : -2 * (R₀ / 2 * g₀.inner x₀ v₀ v₀) + 2 / 2 * R₀ * g₀.inner x₀ v₀ v₀ = 0 := by ring
    rw [hrhs0] at hd_flow
    have hd_exp : HasDerivAt (fun τ : ℝ ↦ (g τ).inner x₀ v₀ v₀)
        ((-2 * R₀) * g₀.inner x₀ v₀ v₀) 0 := by
      have hexp0 : HasDerivAt (fun τ : ℝ ↦ Real.exp (-2 * R₀ * τ)) (-2 * R₀) 0 := by
        simpa using (((hasDerivAt_id (0 : ℝ)).const_mul (-2 * R₀)).exp)
      exact (hexp0.mul_const (g₀.inner x₀ v₀ v₀)).congr_of_eventuallyEq
        (Eventually.of_forall fun τ ↦
          ContMDiffRiemannianMetric.rescale_inner g₀ _ contMDiff_const _ x₀ v₀ v₀)
    have heq := hd_exp.unique hd_flow
    nlinarith
  · intro C hC
    obtain ⟨x₀⟩ := (inferInstance : Nonempty M)
    let K : ℝ := (R₀ + C + 1) / R₀
    have hK_gt : 1 < K := (one_lt_div hR₀_pos).mpr (by linarith)
    have hK_pos : 0 < K := lt_trans zero_lt_one hK_gt
    let t : ℝ := Real.log K / R₀
    have ht_nn : 0 ≤ t := div_nonneg (Real.log_nonneg hK_gt.le) hR₀_pos.le
    refine ⟨t, ht_nn, x₀, ?_⟩
    have hRt : R₀ * t = Real.log K := mul_div_cancel₀ _ hR₀_pos.ne'
    have hexp_Rt : Real.exp (R₀ * t) = K := by rw [hRt, Real.exp_log hK_pos]
    have hRK : R₀ * K = R₀ + C + 1 := mul_div_cancel₀ _ hR₀_pos.ne'
    have hscal_t : metricScalarCurvature (g t) x₀ = (R₀ + C + 1) * K := by
      dsimp only [g]
      rw [metricScalarCurvature_rescale_const g₀ (Real.exp_pos (-2 * R₀ * t)) x₀, hR x₀,
        ← Real.exp_neg, show -(-2 * R₀ * t) = R₀ * t + R₀ * t by ring, Real.exp_add, hexp_Rt]
      calc (K * K) * R₀ = (R₀ * K) * K := by ring
        _ = (R₀ + C + 1) * K := by rw [hRK]
    rw [hr, hexp_Rt, hscal_t]
    linarith

end StandardAxioms

/-! ### 2. Chow–Knopf Surface Scalar Curvature Bounds (Standard Axioms) -/

private lemma continuousOn_timeDeriv_of_contMDiffOn_open
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    {U : Set ℝ} (hU : IsOpen U) {F : ℝ → M → ℝ}
    (hF : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (uncurry F) (U ×ˢ Set.univ)) :
    ContinuousOn (fun q : ℝ × M ↦ deriv (fun τ ↦ F τ q.2) q.1) (U ×ˢ Set.univ) := by
  intro ⟨t₀, x₀⟩ ⟨ht₀, _⟩
  let e := extChartAt I x₀
  have hsrc : x₀ ∈ e.source := mem_extChartAt_source x₀
  have hopen_src : IsOpen e.source := isOpen_extChartAt_source x₀
  have hopen_tgt : IsOpen e.target := isOpen_extChartAt_target x₀
  let Floc : ℝ × E → ℝ := fun p ↦ F p.1 (e.symm p.2)
  have hFloc_cd : ContDiffOn ℝ 2 Floc (U ×ˢ e.target) := by
    have hcomp : ContMDiffOn (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ) ∞
        (fun p : ℝ × E ↦ uncurry F (p.1, e.symm p.2)) (U ×ˢ e.target) :=
      hF.comp (contMDiffOn_fst.prodMk
        ((contMDiffOn_extChartAt_symm x₀).comp contMDiffOn_snd fun _ hp ↦ hp.2))
        fun _ hp ↦ ⟨hp.1, mem_univ _⟩
    have hcomp2 : ContMDiffOn (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ) 2 Floc (U ×ˢ e.target) :=
      hcomp.of_le (by simp)
    simpa [extChartAt_prod, extChartAt_model_space_eq_id] using
      (contMDiffOn_iff.mp hcomp2).2 ((0 : ℝ), (0 : E)) (0 : ℝ)
  have hfd_cont : ContinuousOn (fun p : ℝ × E ↦ fderiv ℝ Floc p (1, 0)) (U ×ˢ e.target) :=
    ((hFloc_cd.continuousOn_fderiv_of_isOpen (hU.prod hopen_tgt) (by norm_num)).clm_apply
      continuousOn_const)
  have hchart_cont : ContinuousOn (fun q : ℝ × M ↦ (q.1, e q.2)) (U ×ˢ e.source) :=
    continuousOn_fst.prodMk ((continuousOn_extChartAt x₀).comp continuousOn_snd fun _ hq ↦ hq.2)
  have hloc_cont : ContinuousOn (fun q : ℝ × M ↦ fderiv ℝ Floc (q.1, e q.2) (1, 0))
      (U ×ˢ e.source) :=
    hfd_cont.comp hchart_cont fun q hq ↦ ⟨hq.1, e.map_source hq.2⟩
  have hloc_at : ContinuousAt (fun q : ℝ × M ↦ fderiv ℝ Floc (q.1, e q.2) (1, 0)) (t₀, x₀) :=
    hloc_cont.continuousAt ((hU.prod hopen_src).mem_nhds ⟨ht₀, hsrc⟩)
  refine (hloc_at.congr ?_).continuousWithinAt
  filter_upwards [(hU.prod hopen_src).mem_nhds ⟨ht₀, hsrc⟩] with ⟨t, x⟩ ⟨ht, hx⟩
  have hdiff_pt : DifferentiableAt ℝ Floc (t, e x) :=
    (hFloc_cd.contDiffAt ((hU.prod hopen_tgt).mem_nhds ⟨ht, e.map_source hx⟩)).differentiableAt
      (by norm_num)
  have hcurve : HasDerivAt (fun τ : ℝ ↦ (τ, e x)) (1, (0 : E)) t :=
    (hasDerivAt_id t).prodMk (hasDerivAt_const t (e x))
  have hd : HasDerivAt (Floc ∘ fun τ : ℝ ↦ (τ, e x)) (fderiv ℝ Floc (t, e x) (1, 0)) t :=
    hdiff_pt.hasFDerivAt.comp_hasDerivAt t hcurve
  have heq_fn : (Floc ∘ fun τ : ℝ ↦ (τ, e x)) = fun τ ↦ F τ x :=
    funext fun τ ↦ by simp only [Function.comp_apply, Floc, e.left_inv hx]
  rw [heq_fn] at hd
  exact hd.deriv.symm

private lemma contMDiff_norm_sq_mgradient_infty
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f) :
    ContMDiff I 𝓘(ℝ) ∞ (fun y : M ↦ ‖mgradient I f y‖ ^ 2) := by
  have : IsManifold I (∞ + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
  exact TauCeti.Manifold.contMDiff_norm_sq_mgradient (I := I) (n := ∞) (by simpa using hf)

private lemma surface_scalarCurvature_upper_bound_on_Icc
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [CompactSpace M]
    [ConnectedSpace M] [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M]
    (hdim : Module.finrank ℝ E = 2)
    (g0 : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    {f0 : M → ℝ} (hf0_sm : ContMDiff I 𝓘(ℝ) ∞ f0)
    (hf0_mean : let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g0.toRiemannianMetric⟩
      let _ : IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x) :=
        Bundle.instIsContMDiffRiemannianBundle g0
      let _ : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
        IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
      ∫ x, f0 x ∂riemannianVolume I M = 0)
    (hf0_lap : let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g0.toRiemannianMetric⟩
      let _ : IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x) :=
        Bundle.instIsContMDiffRiemannianBundle g0
      ∀ x : M, laplaceBeltrami I f0 x =
        metricScalarCurvature g0 x - metricAverageScalarCurvature I M g0)
    {C : ℝ}
    (hH0 : let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g0.toRiemannianMetric⟩
      ∀ x : M, metricScalarCurvature g0 x - metricAverageScalarCurvature I M g0 +
        ‖mgradient I f0 x‖ ^ 2 ≤ C)
    {b : ℝ} (hb : 0 ≤ b)
    {g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    (hg0 : g 0 = g0) (hg : IsSmoothNormalizedRicciFlowOn g (Icc 0 b)) :
    ∀ t ∈ Icc 0 b, ∀ x : M,
      metricScalarCurvature (g t) x ≤
        metricAverageScalarCurvature I M g0 +
          C * Real.exp (metricAverageScalarCurvature I M g0 * t) := by
  let r : ℝ := metricAverageScalarCurvature I M g0
  rcases eq_or_lt_of_le hb with rfl | hb_pos
  · intro t ht x
    have ht0 : t = 0 := le_antisymm ht.2 ht.1
    subst ht0
    rw [hg0, mul_zero, Real.exp_zero, mul_one]
    let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨g0.toRiemannianMetric⟩
    have h0 := hH0 x
    have hnn : 0 ≤ ‖mgradient I f0 x‖ ^ 2 := sq_nonneg _
    linarith
  · let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨g0.toRiemannianMetric⟩
    let _ : IsContMDiffRiemannianBundle I ∞ E (fun y : M ↦ TangentSpace I y) :=
      Bundle.instIsContMDiffRiemannianBundle g0
    let _ : IsContinuousRiemannianBundle E (fun y : M ↦ TangentSpace I y) :=
      IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
    obtain ⟨φ, hφ_sm, hφ_pos, hφ_zero, hφ_inner, hφ_deriv⟩ :=
      PaperLib.Manifold.IsSmoothNormalizedRicciFlowOn.exists_conformal_rescale_surface
        hdim hb_pos hg0 hg
    have hR_cont : ContinuousOn (fun q : ℝ × M ↦ metricScalarCurvature (g q.1) q.2)
        (Icc 0 b ×ˢ Set.univ) :=
      continuousOn_metricScalarCurvature_Icc_of_Icc hb_pos hg.smooth
    have hR_open_sm : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞
        (fun q : ℝ × M ↦ metricScalarCurvature (g q.1) q.2) (Ioo 0 b ×ˢ Set.univ) :=
      contMDiffOn_metricScalarCurvature_family isOpen_Ioo
        (hg.smooth.mono (prod_mono Ioo_subset_Icc_self Subset.rfl))
    have hφ_slice : ∀ t ∈ Icc 0 b, ContMDiff I 𝓘(ℝ) ∞ (φ t) := fun t ht ↦
      hφ_sm.comp_contMDiff (contMDiff_const.prodMk contMDiff_id) fun x ↦ ⟨ht, mem_univ x⟩
    have hR_slice : ∀ t, ContMDiff I 𝓘(ℝ) ∞ (fun y ↦ metricScalarCurvature (g t) y) := fun t ↦ by
      let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨(g t).toRiemannianMetric⟩
      let _ : IsContMDiffRiemannianBundle I ∞ E (fun y : M ↦ TangentSpace I y) :=
        Bundle.instIsContMDiffRiemannianBundle (g t)
      rw [show (fun y ↦ metricScalarCurvature (g t) y) = (leviCivitaConnection I M).scalarCurvature
        from funext fun y ↦ metricScalarCurvature_eq_scalarCurvature (g t) (fun _ _ _ ↦ rfl) y]
      exact (leviCivitaConnection I M).contMDiff_scalarCurvature
    let h : ℝ → M → ℝ := fun t x ↦ φ t x * (metricScalarCurvature (g t) x - r)
    let h' : ℝ → M → ℝ := fun t x ↦
      (r - metricScalarCurvature (g t) x) * φ t x * (metricScalarCurvature (g t) x - r) +
        φ t x * deriv (fun τ ↦ metricScalarCurvature (g τ) x) t
    have hh_cont : ContinuousOn (uncurry h) (Icc 0 b ×ˢ Set.univ) :=
      hφ_sm.continuousOn.mul (hR_cont.sub continuousOn_const)
    have hh_slice : ∀ t ∈ Icc 0 b, ContMDiff I 𝓘(ℝ) ∞ (h t) := fun t ht ↦
      (hφ_slice t ht).mul ((hR_slice t).sub contMDiff_const)
    have hR_dt_cont : ContinuousOn
        (fun q : ℝ × M ↦ deriv (fun τ ↦ metricScalarCurvature (g τ) q.2) q.1)
        (Ioo 0 b ×ˢ Set.univ) :=
      continuousOn_timeDeriv_of_contMDiffOn_open isOpen_Ioo hR_open_sm
    have hh'_cont : ContinuousOn (uncurry h') (Ioo 0 b ×ˢ Set.univ) := by
      have hφ_c := hφ_sm.continuousOn.mono (prod_mono Ioo_subset_Icc_self Subset.rfl)
      have hR_c := hR_cont.mono (prod_mono Ioo_subset_Icc_self Subset.rfl)
      exact (((continuousOn_const.sub hR_c).mul hφ_c).mul (hR_c.sub continuousOn_const)).add
        (hφ_c.mul hR_dt_cont)
    have hR_deriv : ∀ t ∈ Ioo 0 b, ∀ x : M,
        HasDerivAt (fun τ ↦ metricScalarCurvature (g τ) x)
          ((let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨(g t).toRiemannianMetric⟩
            let _ : IsContMDiffRiemannianBundle I ∞ E (fun y : M ↦ TangentSpace I y) :=
              Bundle.instIsContMDiffRiemannianBundle (g t)
            laplaceBeltrami I (fun y ↦ metricScalarCurvature (g t) y) x) +
            metricScalarCurvature (g t) x * (metricScalarCurvature (g t) x - r)) t := by
      intro t ht x
      let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨(g t).toRiemannianMetric⟩
      let _ : IsContMDiffRiemannianBundle I ∞ E (fun y : M ↦ TangentSpace I y) :=
        Bundle.instIsContMDiffRiemannianBundle (g t)
      have hr_t : metricAverageScalarCurvature I M (g t) = r := by
        rw [IsSmoothNormalizedRicciFlowOn.metricAverageScalarCurvature_eq_const_on_Icc
          hdim hg (Ioo_subset_Icc_self ht), hg0]
      refine ((hg.mono Ioo_subset_Icc_self).hasDerivAt_scalarCurvature_surface hdim isOpen_Ioo ht
        (fun _ _ _ ↦ rfl) x).congr_deriv ?_
      rw [show (leviCivitaConnection I M).scalarCurvature = fun y ↦ metricScalarCurvature (g t) y
        from funext fun y ↦
          (metricScalarCurvature_eq_scalarCurvature (g t) (fun _ _ _ ↦ rfl) y).symm, hr_t]
    have hh_deriv : ∀ t ∈ Ioo 0 b, ∀ x : M, HasDerivAt (fun τ ↦ h τ x) (h' t x) t := by
      intro t ht x
      have hRt := hR_deriv t ht x
      have hdt_eq : deriv (fun τ ↦ metricScalarCurvature (g τ) x) t =
          (let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨(g t).toRiemannianMetric⟩
            let _ : IsContMDiffRiemannianBundle I ∞ E (fun y : M ↦ TangentSpace I y) :=
              Bundle.instIsContMDiffRiemannianBundle (g t)
            laplaceBeltrami I (fun y ↦ metricScalarCurvature (g t) y) x) +
            metricScalarCurvature (g t) x * (metricScalarCurvature (g t) x - r) := hRt.deriv
      have hprod := (hφ_deriv t ht x).mul (hRt.sub_const r)
      refine hprod.congr_deriv ?_
      dsimp only [h']
      rw [hdt_eq]
    have hh_mean : ∀ t ∈ Icc 0 b, ∫ x, h t x ∂riemannianVolume I M = 0 := by
      intro t ht
      have hvol_eq : riemannianVolume I M = metricRiemannianVolume I M g0 :=
        (metricRiemannianVolume_eq_riemannianVolume g0 (fun _ _ _ ↦ rfl)).symm
      rw [hvol_eq]
      have hconf := integral_metricRiemannianVolume_eq_of_conformal_finrank_two hdim
        (hφ_slice t ht) (hφ_pos t ht) (hφ_inner t ht)
        (fun y ↦ metricScalarCurvature (g t) y - r)
      rw [← hconf]
      let _ := isFiniteMeasure_metricRiemannianVolume (I := I) (M := M) (g t)
      rw [integral_sub ((hR_slice t).continuous.integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)) (integrable_const r),
        integral_const, smul_eq_mul, ← metricTotalVolume_def]
      have hr_t : metricAverageScalarCurvature I M (g t) = r := by
        rw [IsSmoothNormalizedRicciFlowOn.metricAverageScalarCurvature_eq_const_on_Icc
          hdim hg ht, hg0]
      have hRint : ∫ x, metricScalarCurvature (g t) x ∂metricRiemannianVolume I M (g t) =
          r * metricTotalVolume I M (g t) := by
        rw [← hr_t, metricAverageScalarCurvature_def]
        exact (div_mul_cancel₀ _ (metricTotalVolume_pos (g t)).ne').symm
      rw [hRint]; ring
    obtain ⟨f, hf_sm, hf_mean, hf_lap, hf_grad_cont, hf_grad_deriv⟩ :=
      exists_parametric_poisson_family (I := I) hh_cont hh_slice hh'_cont hh_deriv hh_mean
    have hf0_eq : ∀ x : M, f 0 x = f0 x := by
      refine eq_of_laplaceBeltrami_eq_of_integral_eq
        ((hf_sm 0 (left_mem_Icc.mpr hb_pos.le)).of_le (by simp))
        (hf0_sm.of_le (by simp)) (fun x ↦ ?_)
        ((hf_mean 0 (left_mem_Icc.mpr hb_pos.le)).trans hf0_mean.symm)
      rw [hf_lap 0 (left_mem_Icc.mpr hb_pos.le) x, hf0_lap x]
      simp only [h, hφ_zero x, hg0, one_mul]; rfl
    have hgrad0_eq : ∀ x : M, mgradient I (f 0) x = mgradient I f0 x := fun x ↦ by
      rw [show f 0 = f0 from funext hf0_eq]
    let H : ℝ → M → ℝ := fun t x ↦
      metricScalarCurvature (g t) x - r + (φ t x)⁻¹ * ‖mgradient I (f t) x‖ ^ 2
    have hH_cont : ContinuousOn (fun q : ℝ × M ↦ H q.1 q.2) (Icc 0 b ×ˢ Set.univ) :=
      (hR_cont.sub continuousOn_const).add
        ((hφ_sm.continuousOn.inv₀ fun q hq ↦ (hφ_pos q.1 hq.1 q.2).ne').mul hf_grad_cont)
    have hH_le_on_Icc : ∀ {b' : ℝ}, 0 < b' → b' < b →
        ∀ t ∈ Icc 0 b', ∀ x : M, H t x ≤ C * Real.exp (r * t) := by
      intro b' hb'_pos hb'_lt
      have hsub_Icc : Icc 0 b' ⊆ Icc 0 b := Icc_subset_Icc_right hb'_lt.le
      have hsub_Ioc : Ioc 0 b' ⊆ Ioo 0 b := fun t ht ↦ ⟨ht.1, lt_of_le_of_lt ht.2 hb'_lt⟩
      let H_t : ℝ → M → ℝ := fun t x ↦
        (let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨(g t).toRiemannianMetric⟩
          let _ : IsContMDiffRiemannianBundle I ∞ E (fun y : M ↦ TangentSpace I y) :=
            Bundle.instIsContMDiffRiemannianBundle (g t)
          laplaceBeltrami I (fun y ↦ metricScalarCurvature (g t) y) x +
            metricScalarCurvature (g t) x * (metricScalarCurvature (g t) x - r) +
            (metricScalarCurvature (g t) x + r) * ‖mgradient I (f t) x‖ ^ 2 +
            2 * inner ℝ (mgradient I (f t) x)
              (mgradient I (fun y ↦ metricScalarCurvature (g t) y) x))
      refine parabolic_upper_bound_of_le_laplaceBeltrami (g := g) hb'_pos.le
        (u := H) (u_t := H_t) (X := fun _ _ ↦ 0)
        (φ := fun τ ↦ C * Real.exp (r * τ)) (φ' := fun τ ↦ r * (C * Real.exp (r * τ)))
        (F := fun _ s ↦ r * s)
        (hH_cont.mono (prod_mono hsub_Icc Subset.rfl))
        (fun t ht ↦ by
          have ht_Icc : t ∈ Icc 0 b := hsub_Icc (Ioc_subset_Icc_self ht)
          have hφ_t_sm : ContMDiff I 𝓘(ℝ) ∞ (φ t) := hφ_slice t ht_Icc
          have hφ_inv_sm : ContMDiff I 𝓘(ℝ) ∞ (fun y ↦ (φ t y)⁻¹) := fun y ↦
            (hφ_t_sm y).inv₀ (hφ_pos t ht_Icc y).ne'
          have hgrad_sm : ContMDiff I 𝓘(ℝ) ∞ (fun y ↦ ‖mgradient I (f t) y‖ ^ 2) :=
            contMDiff_norm_sq_mgradient_infty (hf_sm t ht_Icc)
          exact (((hR_slice t).sub contMDiff_const).add (hφ_inv_sm.mul hgrad_sm)).of_le (by simp))
        (fun t ht x ↦ by
          have ht_Ioo : t ∈ Ioo 0 b := hsub_Ioc ht
          have ht_Icc : t ∈ Icc 0 b := Ioo_subset_Icc_self ht_Ioo
          have hRt := hR_deriv t ht_Ioo x
          have hψ_sm : ContMDiff I 𝓘(ℝ) ∞ (fun y ↦ r * f t y + metricScalarCurvature (g t) y) :=
            (contMDiff_const.mul (hf_sm t ht_Icc)).add (hR_slice t)
          have hrf_sm : ContMDiff I 𝓘(ℝ) ∞ (r • f t) :=
            (contMDiff_const (c := r)).mul (hf_sm t ht_Icc)
          have hψ_lap : ∀ y : M,
              laplaceBeltrami I (fun z ↦ r * f t z + metricScalarCurvature (g t) z) y = h' t y := by
            intro y
            have hΔ_conf := laplaceBeltrami_eq_inv_mul_of_conformal_finrank_two hdim
              (hφ_slice t ht_Icc) (hφ_pos t ht_Icc) (hφ_inner t ht_Icc)
              ((hR_slice t).of_le (by simp) y)
            have hφ_ne : φ t y ≠ 0 := (hφ_pos t ht_Icc y).ne'
            have hΔ_R0 : laplaceBeltrami I (fun z ↦ metricScalarCurvature (g t) z) y =
                φ t y * (let _ : RiemannianBundle (fun z : M ↦ TangentSpace I z) :=
                    ⟨(g t).toRiemannianMetric⟩
                  let _ : IsContMDiffRiemannianBundle I ∞ E (fun z : M ↦ TangentSpace I z) :=
                    Bundle.instIsContMDiffRiemannianBundle (g t)
                  laplaceBeltrami I (fun z ↦ metricScalarCurvature (g t) z) y) := by
              rw [hΔ_conf]; field_simp [hφ_ne]
            have hdt_y : deriv (fun τ ↦ metricScalarCurvature (g τ) y) t =
                (let _ : RiemannianBundle (fun z : M ↦ TangentSpace I z) :=
                    ⟨(g t).toRiemannianMetric⟩
                  let _ : IsContMDiffRiemannianBundle I ∞ E (fun z : M ↦ TangentSpace I z) :=
                    Bundle.instIsContMDiffRiemannianBundle (g t)
                  laplaceBeltrami I (fun z ↦ metricScalarCurvature (g t) z) y) +
                  metricScalarCurvature (g t) y * (metricScalarCurvature (g t) y - r) :=
              (hR_deriv t ht_Ioo y).deriv
            rw [show (fun z ↦ r * f t z + metricScalarCurvature (g t) z) =
                  (r • f t) + (fun z ↦ metricScalarCurvature (g t) z) from rfl,
              laplaceBeltrami_add I (hrf_sm.of_le (by simp))
                ((hR_slice t).of_le (by simp)) y,
              laplaceBeltrami_smul I r ((hf_sm t ht_Icc).of_le (by simp)) y,
              hf_lap t ht_Icc y, hΔ_R0]
            dsimp only [h', h]
            rw [hdt_y]; ring
          have hg_d := hf_grad_deriv t ht_Ioo (fun y ↦ r * f t y + metricScalarCurvature (g t) y)
            hψ_sm hψ_lap x
          have hφ_inv_d : HasDerivAt (fun τ ↦ (φ τ x)⁻¹)
              ((metricScalarCurvature (g t) x - r) * (φ t x)⁻¹) t := by
            have hd := (hφ_deriv t ht_Ioo x).inv (hφ_pos t ht_Icc x).ne'
            refine hd.congr_deriv ?_
            have hne := (hφ_pos t ht_Icc x).ne'
            field_simp [hne]; ring
          have hprod_d := (hRt.sub_const r).add (hφ_inv_d.mul hg_d)
          refine (hprod_d.congr_deriv ?_).hasDerivWithinAt
          have hgrad_ψ : mgradient I (fun y ↦ r * f t y + metricScalarCurvature (g t) y) x =
              r • mgradient I (f t) x + mgradient I (fun y ↦ metricScalarCurvature (g t) y) x := by
            rw [show (fun y ↦ r * f t y + metricScalarCurvature (g t) y) =
                  (r • f t) + (fun y ↦ metricScalarCurvature (g t) y) from rfl,
              mgradient_add (I := I)
                (hrf_sm.mdifferentiable (by simp))
                ((hR_slice t).mdifferentiable (by simp)),
              Pi.add_apply, mgradient_smul (I := I) (f := f t) r, Pi.smul_apply]
          rw [hgrad_ψ, inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
          have hnsq := norm_sq_mgradient_eq_inv_mul_of_conformal (hφ_pos t ht_Icc)
            (hφ_inner t ht_Icc) (f t) x
          have hinn := inner_mgradient_eq_inv_mul_of_conformal (hφ_pos t ht_Icc)
            (hφ_inner t ht_Icc) (f t) (fun y ↦ metricScalarCurvature (g t) y) x
          dsimp only [H_t]
          rw [hnsq, hinn]; ring)
        ((continuousOn_const.mul (Real.continuous_exp.comp
          (continuous_const.mul continuous_id)).continuousOn))
        (fun t _ ↦ ((((hasDerivAt_id' t).const_mul r).exp.const_mul C).congr_deriv (by ring)
          ).hasDerivWithinAt)
        (fun x ↦ by
          simp only [H, hg0, hφ_zero x, inv_one, one_mul, mul_zero, Real.exp_zero, hgrad0_eq x,
            mul_one]
          exact hH0 x)
        (fun _ _ ↦ le_rfl)
        (fun t ht x ↦ by
          have ht_Icc : t ∈ Icc 0 b := hsub_Icc (Ioc_subset_Icc_self ht)
          have hHeq : H t = (fun y ↦ metricScalarCurvature (g t) y - r) +
              (fun y ↦ let _ : RiemannianBundle (fun z : M ↦ TangentSpace I z) :=
                  ⟨(g t).toRiemannianMetric⟩
                ‖mgradient I (f t) y‖ ^ 2) := funext fun y ↦ by
            simp only [H, Pi.add_apply,
              norm_sq_mgradient_eq_inv_mul_of_conformal (hφ_pos t ht_Icc) (hφ_inner t ht_Icc)]
          have hΔf_t : ∀ y : M,
              (let _ : RiemannianBundle (fun z : M ↦ TangentSpace I z) := ⟨(g t).toRiemannianMetric⟩
                let _ : IsContMDiffRiemannianBundle I ∞ E (fun z : M ↦ TangentSpace I z) :=
                  Bundle.instIsContMDiffRiemannianBundle (g t)
                laplaceBeltrami I (f t) y) = metricScalarCurvature (g t) y - r := fun y ↦ by
            rw [laplaceBeltrami_eq_inv_mul_of_conformal_finrank_two hdim (hφ_slice t ht_Icc)
              (hφ_pos t ht_Icc) (hφ_inner t ht_Icc) ((hf_sm t ht_Icc).of_le (by simp) y),
              hf_lap t ht_Icc y]
            dsimp only [h]
            have hne := (hφ_pos t ht_Icc y).ne'
            field_simp [hne]
          let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨(g t).toRiemannianMetric⟩
          let _ : IsContMDiffRiemannianBundle I ∞ E (fun y : M ↦ TangentSpace I y) :=
            Bundle.instIsContMDiffRiemannianBundle (g t)
          have hR_c2 : ContMDiff I 𝓘(ℝ) 2 (fun y ↦ metricScalarCurvature (g t) y - r) :=
            ((hR_slice t).sub contMDiff_const).of_le (by simp)
          have hgrad_c2 : ContMDiff I 𝓘(ℝ) 2 (fun y ↦ ‖mgradient I (f t) y‖ ^ 2) :=
            (contMDiff_norm_sq_mgradient_infty (hf_sm t ht_Icc)).of_le (by simp)
          have hlap_H : laplaceBeltrami I (H t) x =
              laplaceBeltrami I (fun y ↦ metricScalarCurvature (g t) y) x +
                laplaceBeltrami I (fun y ↦ ‖mgradient I (f t) y‖ ^ 2) x := by
            rw [hHeq, laplaceBeltrami_add I hR_c2 hgrad_c2 x,
              show (fun y ↦ metricScalarCurvature (g t) y - r) =
                (fun y ↦ metricScalarCurvature (g t) y) - fun _ ↦ r from rfl,
              laplaceBeltrami_sub I ((hR_slice t).of_le (by simp)) contMDiff_const x,
              laplaceBeltrami_const, sub_zero]
          let bt := stdOrthonormalBasis ℝ (TangentSpace I x)
          have hboch := laplaceBeltrami_norm_sq_mgradient (I := I) (hf_sm t ht_Icc) x bt
          have hΔf_fun : laplaceBeltrami I (f t) = fun y ↦ metricScalarCurvature (g t) y - r :=
            funext hΔf_t
          have hmvf : mvfderiv I (laplaceBeltrami I (f t)) x (mgradient I (f t) x) =
              inner ℝ (mgradient I (f t) x)
                (mgradient I (fun y ↦ metricScalarCurvature (g t) y) x) := by
            rw [hΔf_fun, show (fun y ↦ metricScalarCurvature (g t) y - r) =
                (fun y ↦ metricScalarCurvature (g t) y) + fun _ ↦ -r from
              funext fun _ ↦ sub_eq_add_neg _ _,
              ← inner_mgradient (I := I), mgradient_add (I := I)
                ((hR_slice t).mdifferentiable (by simp))
                ((contMDiff_const (n := ∞)).mdifferentiable (by simp)),
              Pi.add_apply, mgradient_const, Pi.zero_apply, add_zero, real_inner_comm]
          have hric : (leviCivitaConnection I M).ricciTensor x
              (mgradient I (f t) x) (mgradient I (f t) x) =
              (metricScalarCurvature (g t) x / 2) * ‖mgradient I (f t) x‖ ^ 2 := by
            rw [CovariantDerivative.ricciTensor_eq_half_scalarCurvature_mul_inner_of_finrank_two
                hdim x,
              ← metricScalarCurvature_eq_scalarCurvature (g t) (fun _ _ _ ↦ rfl) x,
              real_inner_self_eq_norm_sq]
          have hcs := laplaceBeltrami_sq_le_finrank_mul_sum_hessian_sq (I := I) (f t) x bt
          rw [hdim, hΔf_t x] at hcs
          have hH_val : H t x =
              metricScalarCurvature (g t) x - r + ‖mgradient I (f t) x‖ ^ 2 := by
            simp only [H, norm_sq_mgradient_eq_inv_mul_of_conformal (hφ_pos t ht_Icc)
              (hφ_inner t ht_Icc)]
          dsimp only [H_t]
          rw [hlap_H, hboch, hmvf, hric, hH_val, inner_zero_left, add_zero]
          push_cast at hcs
          nlinarith)
        ⟨r, fun _ _ _ _ ↦ by linarith⟩
    intro t ht x
    have hH_le : H t x ≤ C * Real.exp (r * t) := by
      rcases eq_or_lt_of_le ht.2 with htb_eq | htb
      · rw [htb_eq]
        have hcont_Ioo : ContinuousWithinAt (fun τ ↦ H τ x) (Ioo 0 b) b :=
          (hH_cont (b, x) ⟨right_mem_Icc.mpr hb_pos.le, mem_univ x⟩).comp
            (f := fun τ : ℝ ↦ (τ, x))
            (continuous_id.prodMk continuous_const).continuousWithinAt
            (fun τ hτ ↦ ⟨Ioo_subset_Icc_self hτ, mem_univ x⟩)
        have hrhs_cont : ContinuousWithinAt (fun τ ↦ C * Real.exp (r * τ)) (Ioo 0 b) b :=
          (continuous_const.mul (Real.continuous_exp.comp
            (continuous_const.mul continuous_id))).continuousWithinAt
        have hne : (𝓝[Ioo 0 b] b).NeBot := by
          rw [nhdsWithin_Ioo_eq_nhdsLT hb_pos]; infer_instance
        exact le_of_tendsto_of_tendsto hcont_Ioo hrhs_cont
          (eventually_nhdsWithin_of_forall fun τ hτ ↦
            hH_le_on_Icc hτ.1 hτ.2 τ (right_mem_Icc.mpr hτ.1.le) x)
      · exact hH_le_on_Icc (b' := (t + b) / 2) (by linarith [ht.1, hb_pos]) (by linarith)
          t ⟨ht.1, by linarith⟩ x
    have hnn : 0 ≤ (φ t x)⁻¹ * ‖mgradient I (f t) x‖ ^ 2 :=
      mul_nonneg (inv_nonneg.mpr (hφ_pos t ht x).le) (sq_nonneg _)
    dsimp only [H] at hH_le
    linarith

/-- **Chow–Knopf Scalar Curvature Bounds Along Surface Normalized Ricci Flow**
(R. S. Hamilton, *Contemp. Math.* 71 (1988), 237–262; B. Chow, *J. Differential Geom.* 33 (1991),
325–334; B. Chow and D. Knopf, *The Ricci Flow: An Introduction*, Mathematical Surveys and
Monographs 110, AMS (2004), Proposition 5.18): on any compact connected boundaryless smooth
`2`-manifold `(M, g₀)` with average scalar curvature `r = metricAverageScalarCurvature I M g₀`,
there exists a constant `C > 0` depending only on `(M, g₀)` such that along every smooth
normalized Ricci flow `g` on `[0, b]` (`b ≥ 0`) starting at `g(0) = g₀`, the scalar curvature
satisfies two-sided exponential decay to `r` when `r < 0`, `-C / (1 + C t) ≤ R ≤ C` when `r = 0`,
and `-C exp(r t) ≤ R ≤ r + C exp(r t)` when `r > 0`. -/
theorem chowKnopf_surface_normalizedRicciFlow_scalarCurvature_bounds
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [CompactSpace M]
    [ConnectedSpace M] [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M]
    (hdim : Module.finrank ℝ E = 2)
    (g0 : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {b : ℝ}, 0 ≤ b →
        ∀ {g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)},
          g 0 = g0 → IsSmoothNormalizedRicciFlowOn g (Icc 0 b) →
            let r := metricAverageScalarCurvature I M g0
            ∀ t ∈ Icc 0 b, ∀ x : M,
              (r < 0 →
                r - C * Real.exp (r * t) ≤ metricScalarCurvature (g t) x ∧
                  metricScalarCurvature (g t) x ≤ r + C * Real.exp (r * t)) ∧
              (r = 0 →
                -C / (1 + C * t) ≤ metricScalarCurvature (g t) x ∧
                  metricScalarCurvature (g t) x ≤ C) ∧
              (0 < r →
                -C * Real.exp (r * t) ≤ metricScalarCurvature (g t) x ∧
                  metricScalarCurvature (g t) x ≤ r + C * Real.exp (r * t)) := by
  let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g0.toRiemannianMetric⟩
  let _ : IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x) :=
    Bundle.instIsContMDiffRiemannianBundle g0
  let _ : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
  let r : ℝ := metricAverageScalarCurvature I M g0
  have hR0_sm : ContMDiff I 𝓘(ℝ) ∞ (fun x ↦ metricScalarCurvature g0 x) := by
    rw [show (fun x ↦ metricScalarCurvature g0 x) = (leviCivitaConnection I M).scalarCurvature from
      funext fun x ↦ metricScalarCurvature_eq_scalarCurvature g0 (fun _ _ _ ↦ rfl) x]
    exact (leviCivitaConnection I M).contMDiff_scalarCurvature
  have hh0_mean : ∫ x, (metricScalarCurvature g0 x - r) ∂riemannianVolume I M = 0 := by
    rw [(metricRiemannianVolume_eq_riemannianVolume g0 (fun _ _ _ ↦ rfl)).symm]
    let _ := isFiniteMeasure_metricRiemannianVolume (I := I) (M := M) g0
    rw [integral_sub (hR0_sm.continuous.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)) (integrable_const r),
      integral_const, smul_eq_mul, ← metricTotalVolume_def]
    dsimp only [r]
    rw [metricAverageScalarCurvature_def, mul_div_cancel₀ _ (metricTotalVolume_pos g0).ne',
      sub_self]
  obtain ⟨f0, ⟨hf0_sm, hf0_mean, hf0_lap⟩, _⟩ :=
    exists_unique_zeroMean_poisson_smooth (I := I) (hR0_sm.sub contMDiff_const) hh0_mean
  have hcont_1 : Continuous (fun x : M ↦ r - metricScalarCurvature g0 x) :=
    continuous_const.sub hR0_sm.continuous
  have hcont_2 : Continuous (fun x : M ↦ -metricScalarCurvature g0 x) := hR0_sm.continuous.neg
  have hcont_3 : Continuous (fun x : M ↦ metricScalarCurvature g0 x - r +
      ‖mgradient I f0 x‖ ^ 2) :=
    (hR0_sm.continuous.sub continuous_const).add
      (contMDiff_norm_sq_mgradient_infty hf0_sm).continuous
  obtain ⟨M1, hM1⟩ := isCompact_univ.exists_bound_of_continuousOn hcont_1.continuousOn
  obtain ⟨M2, hM2⟩ := isCompact_univ.exists_bound_of_continuousOn hcont_2.continuousOn
  obtain ⟨M3, hM3⟩ := isCompact_univ.exists_bound_of_continuousOn hcont_3.continuousOn
  let C : ℝ := 1 + max (max M1 M2) (max M3 0)
  have hC_pos : 0 < C := by
    have : 0 ≤ max (max M1 M2) (max M3 0) := le_trans (le_max_right M3 0) (le_max_right _ _)
    linarith
  have hinit_r : ∀ x : M, r - C ≤ metricScalarCurvature g0 x := fun x ↦ by
    have hx := le_trans (le_abs_self _) (hM1 x (mem_univ x))
    have hMC : M1 ≤ max (max M1 M2) (max M3 0) :=
      le_trans (le_max_left M1 M2) (le_max_left _ _)
    linarith
  have hinit_0 : ∀ x : M, -C ≤ metricScalarCurvature g0 x := fun x ↦ by
    have hx := le_trans (le_abs_self _) (hM2 x (mem_univ x))
    have hMC : M2 ≤ max (max M1 M2) (max M3 0) :=
      le_trans (le_max_right M1 M2) (le_max_left _ _)
    linarith
  have hH0 : ∀ x : M, metricScalarCurvature g0 x - r + ‖mgradient I f0 x‖ ^ 2 ≤ C := fun x ↦ by
    have hx := le_trans (le_abs_self _) (hM3 x (mem_univ x))
    have hMC : M3 ≤ max (max M1 M2) (max M3 0) :=
      le_trans (le_max_left M3 0) (le_max_right _ _)
    linarith
  refine ⟨C, hC_pos, fun {b} hb {g} hg0 hg t ht x ↦ ?_⟩
  have hlo :=
    PaperLib.Manifold.IsSmoothNormalizedRicciFlowOn.surface_scalarCurvature_lower_bounds_on_Icc
      hdim hb hg0 hg hC_pos hinit_r hinit_0 t ht x
  have hup := surface_scalarCurvature_upper_bound_on_Icc hdim g0 hf0_sm hf0_mean hf0_lap
    hH0 hb hg0 hg t ht x
  refine ⟨fun hr_neg ↦ ⟨hlo.1 hr_neg, hup⟩, fun hr_zero ↦ ⟨hlo.2.1 hr_zero, ?_⟩,
    fun hr_pos ↦ ⟨hlo.2.2 hr_pos, hup⟩⟩
  simpa only [hr_zero, zero_mul, Real.exp_zero, mul_one, zero_add] using hup

/-- Uniform Chow–Knopf scalar curvature bounds along a global smooth normalized Ricci flow on
`[0, ∞)` on a closed connected smooth `2`-surface. -/
theorem IsSmoothNormalizedRicciFlowOn.exists_surface_scalarCurvature_bounds_Ici
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [CompactSpace M]
    [ConnectedSpace M] [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M]
    (hdim : Module.finrank ℝ E = 2)
    {g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    (hg : IsSmoothNormalizedRicciFlowOn g (Ici 0)) :
    ∃ C : ℝ, 0 < C ∧
      let r := metricAverageScalarCurvature I M (g 0)
      ∀ t ∈ Ici (0 : ℝ), ∀ x : M,
        (r < 0 → r - C * Real.exp (r * t) ≤ metricScalarCurvature (g t) x ∧
          metricScalarCurvature (g t) x ≤ r + C * Real.exp (r * t)) ∧
        (r = 0 → -C / (1 + C * t) ≤ metricScalarCurvature (g t) x ∧
          metricScalarCurvature (g t) x ≤ C) ∧
        (0 < r → -C * Real.exp (r * t) ≤ metricScalarCurvature (g t) x ∧
          metricScalarCurvature (g t) x ≤ r + C * Real.exp (r * t)) := by
  obtain ⟨C, hC_pos, hC⟩ := chowKnopf_surface_normalizedRicciFlow_scalarCurvature_bounds hdim (g 0)
  exact ⟨C, hC_pos, fun t ht x ↦
    hC ht rfl (hg.mono Icc_subset_Ici_self) t (right_mem_Icc.mpr ht) x⟩

/-- Uniform Chow–Knopf scalar curvature bounds along a smooth normalized Ricci flow on a half-open
interval `[0, T)` on a closed connected smooth `2`-surface, with constant `C > 0` independent of
`t ∈ [0, T)`. -/
theorem IsSmoothNormalizedRicciFlowOn.exists_surface_scalarCurvature_bounds_Ico
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [CompactSpace M]
    [ConnectedSpace M] [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M]
    (hdim : Module.finrank ℝ E = 2) {T : ℝ}
    {g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    (hg : IsSmoothNormalizedRicciFlowOn g (Ico 0 T)) :
    ∃ C : ℝ, 0 < C ∧
      let r := metricAverageScalarCurvature I M (g 0)
      ∀ t ∈ Ico 0 T, ∀ x : M,
        (r < 0 →
          r - C * Real.exp (r * t) ≤ metricScalarCurvature (g t) x ∧
          metricScalarCurvature (g t) x ≤ r + C * Real.exp (r * t)) ∧
        (r = 0 →
          -C / (1 + C * t) ≤ metricScalarCurvature (g t) x ∧
          metricScalarCurvature (g t) x ≤ C) ∧
        (0 < r →
          -C * Real.exp (r * t) ≤ metricScalarCurvature (g t) x ∧
          metricScalarCurvature (g t) x ≤ r + C * Real.exp (r * t)) := by
  obtain ⟨C, hC_pos, hC⟩ := chowKnopf_surface_normalizedRicciFlow_scalarCurvature_bounds hdim (g 0)
  exact ⟨C, hC_pos, fun t ht x ↦
    hC ht.1 rfl (hg.mono (Icc_subset_Ico_right ht.2)) t (right_mem_Icc.mpr ht.1) x⟩

/-! ### 3. Canonical Hamilton–Chow Global Convergence Pillar and Oriented Corollary -/

/-- **Hamilton–Chow Global Existence and Constant-Curvature Convergence on Surfaces**
(R. S. Hamilton, *Contemp. Math.* 71 (1988), 237–262; B. Chow, *J. Differential Geom.* 33 (1991),
325–334; B. Chow and D. Knopf, *The Ricci Flow: An Introduction*, Mathematical Surveys and
Monographs 110, AMS (2004), Chapter 5, Theorem 5.1): for every smooth Riemannian metric `g₀` on a
compact connected boundaryless smooth `2`-manifold `M`, there exist a global smooth normalized
Ricci flow `g` on `[0, ∞)` with `g(0) = g₀` and a smooth limiting Riemannian metric `g_bar` of
constant scalar curvature `metricAverageScalarCurvature I M g₀` to which `g(t)` converges uniformly
in metric ratio as `t → ∞`. -/
megatheorem hamilton_chow_surface_normalizedRicciFlow
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [CompactSpace M]
    [ConnectedSpace M] [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M]
    (hdim : Module.finrank ℝ E = 2)
    (g0 : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)) :
    ∃ (g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
      (g_bar : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)),
      g 0 = g0 ∧
      IsSmoothNormalizedRicciFlowOn g (Ici 0) ∧
      (∀ x : M, metricScalarCurvature g_bar x = metricAverageScalarCurvature I M g0) ∧
      (∀ eps > 0, ∀ᶠ t in atTop, ∀ (x : M) (v : TangentSpace I x),
        (1 + eps)⁻¹ * g_bar.inner x v v ≤ (g t).inner x v v ∧
          (g t).inner x v v ≤ (1 + eps) * g_bar.inner x v v)

/-- **Oriented Hamilton–Chow Surface Uniformization with Gauss–Bonnet Limit Curvature**:
on a compact connected oriented boundaryless smooth `2`-surface `(M, o, g₀)`, the Hamilton–Chow
normalized Ricci flow `g(t)` converges as `t → ∞` to a smooth metric `g_bar` preserving total area
`Vol(M, g_bar) = Vol(M, g₀)` and having constant scalar curvature
`4 π χ_dR(M) / Vol(M, g₀)`. -/
@[megatheorem_corollary]
theorem hamilton_chow_surface_normalizedRicciFlow_oriented
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [CompactSpace M]
    [ConnectedSpace M] [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M]
    (hdim : Module.finrank ℝ E = 2) (o : Manifold.Orientation I M (Fin 2))
    (g₀ : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)) :
    ∃ (g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
      (g_bar : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)),
      g 0 = g₀ ∧
      IsSmoothNormalizedRicciFlowOn g (Ici 0) ∧
      metricTotalVolume I M g_bar = metricTotalVolume I M g₀ ∧
      (∀ x : M, metricScalarCurvature g_bar x =
        4 * Real.pi * (TauCeti.deRhamEulerChar I M : ℝ) / metricTotalVolume I M g₀) ∧
      (∀ ε > 0, ∀ᶠ t in atTop, ∀ (x : M) (v : TangentSpace I x),
        (1 + ε)⁻¹ * g_bar.inner x v v ≤ (g t).inner x v v ∧
          (g t).inner x v v ≤ (1 + ε) * g_bar.inner x v v) := by
  obtain ⟨g, g_bar, hg0, hg_flow, hR_bar, hratio⟩ :=
    hamilton_chow_surface_normalizedRicciFlow hdim g₀
  have hvol_ev : ∀ᶠ t in atTop, metricTotalVolume I M (g t) = metricTotalVolume I M g₀ :=
    eventually_atTop.mpr ⟨0, fun t ht ↦ by
      rw [hg_flow.metricTotalVolume_eq_const_on_Ici (by omega) ht, hg0]⟩
  have hvol_eq : metricTotalVolume I M g_bar = metricTotalVolume I M g₀ :=
    metricTotalVolume_eq_of_metric_ratio_atTop hratio hvol_ev
  have hgb := metricAverageScalarCurvature_surface_eq hdim o g₀
  exact ⟨g, g_bar, hg0, hg_flow, hvol_eq, fun x ↦ (hR_bar x).trans hgb, hratio⟩

end PaperLib.Manifold

end

/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Lorentzian.CauchyHorizon
public import PaperLib.Geometry.Lorentzian.NullCausalityEncoding

import PaperLib.Geometry.Lorentzian.ChronologyPushUp
import PaperLib.Geometry.Lorentzian.OpenSpacetime
import PaperLib.Geometry.Lorentzian.PiecewiseCausalCone
import PaperLib.Geometry.Lorentzian.ProductSpacetime
import PaperLib.Geometry.Lorentzian.ProperTimeFunction
import Mathlib.Topology.Connected.LocallyConnected
import TauCeti.Geometry.Manifold.Riemannian.MetricBridge
import TauCeti.Geometry.Manifold.Topology
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import TauCeti.Topology.UniformSpace.LocallyUniformConvergence

/-!
# Topology of Domains of Dependence, Cauchy Horizons, and Cauchy Slices
Develops the interior characterization of future domains of dependence, openness of two-sided
domains of dependence (`S ⊆ interior (D(S))` and `IsOpen (D(S))`), disjointness of `D⁺(S)` and
`H⁺(S)`, closedness of `D⁺(S)` when `H⁺(S) = ∅`, compactness of `J⁻(p) ∩ D⁺(S)` and `J⁻(p) ∩ S`
(Penrose Prop. 5.20), `D⁺(S) = J⁺(S)` for future Cauchy hypersurfaces, level-set characterizations
for global causality encoding and Lipschitz global hyperbolicity, and the characterization and
preconnectedness of Lipschitz Cauchy surfaces, under standard Lean axioms.

## Main declarations and source correspondence
:

*
  `Manifold.interior_futureCauchyDev_of_isClosed` (`interior (D⁺(S)) = I⁺(S) ∩ I⁻(D⁺(S))`),
  `Manifold.subset_interior_cauchyDev_of_isClosed` (`S ⊆ interior (D(S))`, O'Neill Lemma 14.51).
*
  `Manifold.disjoint_futureCauchyDev_futureCauchyHorizon_of_isClosed` (`Disjoint D⁺(S) H⁺(S)`),
  `Manifold.isClosed_futureCauchyDev_of_futureCauchyHorizon_eq_empty` (`H⁺(S) = ∅ → IsClosed D⁺`),
  `Manifold.futureCauchyHorizon_eq_closure_diff_of_isClosed` (`H⁺(S) = closure (D⁺(S)) \ D⁺(S)`),
  `Manifold.isOpen_cauchyDev_of_isClosed` (`IsOpen (D(S))`).
*
  `Manifold.isCompact_lipCausalPast_inter_futureCauchyDev_of_mem` (`IsCompact (J⁻(p) ∩ D⁺(S))`),
  `Manifold.isCompact_lipCausalPast_inter_of_mem_futureCauchyDev` (`IsCompact (J⁻(p) ∩ S)`),
  `Manifold.isCompact_lipCausalPast_inter_of_isFutureCauchy` (Penrose Prop. 5.20),
  `Manifold.futureCauchyDev_eq_lipCausalFutureSet_of_isFutureCauchy` (`D⁺(S) = J⁺(S)`).
*
  `Manifold.futureCauchyDev_levelSet_eq_of_isFutureCauchy` (`D⁺(τ ⁻¹' {a}) = {x | a ≤ τ x}`),
  `Manifold.encodesCausality_of_forall_isFutureCauchy` (`EncodesCausality τ_or τ`),
  `Manifold.isLipGloballyHyperbolic_of_forall_isFutureCauchy`
    (`IsLipGloballyHyperbolic n g τ_or`).
*
  `Manifold.isLipCauchySurface_iff_isFutureCauchy_and_isPastCauchy`,
  `Manifold.IsLipCauchySurface.isPreconnected`,
  `Manifold.isPreconnected_of_isFutureCauchy_and_isPastCauchy`.

## References
* Gregory J. Galloway, *A note on null distance and causality encoding*, arXiv:2306.17128 (2023)
  (source licensed under CC BY 4.0). -/

public section

open Bundle Filter MeasureTheory Metric Set Topology
open PaperLib.Geometry.Lorentzian
open scoped ContDiff ENNReal Manifold NNReal Topology

noncomputable section

namespace Manifold

open TauCeti TauCeti.Manifold

section CauchyHorizonSlice

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X] [PreconnectedSpace X]
  [ChartedSpace H X] [IsManifold I ∞ X]
  {n : ℕ} {g : ContMDiffNondegenerateMetric (I := I) (M := X)}

/-! ### 1. Internal Helpers: Time-Reversal, Chart Push-Out, and Sequence Extraction -/

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space X] [SecondCountableTopology X]
  [PreconnectedSpace X] in
private theorem isAcausalHypersurface_reverseTimeOrientation_iff (τ_or : TimeOrientation g)
    (S : Set X) :
    IsAcausalHypersurface (Lorentzian.reverseTimeOrientation τ_or) S ↔
      IsAcausalHypersurface τ_or S := by
  simp only [isAcausalHypersurface_iff, isAcausal_reverseTimeOrientation_iff,
    edgeSet_reverseTimeOrientation]

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space X] [SecondCountableTopology X]
  [PreconnectedSpace X] in
private theorem isFutureInextendibleLipCausalFrom_iff_reverseTimeOrientation
    (τ_or : TimeOrientation g) (p : X) (γ : ℝ → X) :
    IsFutureInextendibleLipCausalFrom τ_or p γ ↔
      IsPastInextendibleLipCausalFrom (Lorentzian.reverseTimeOrientation τ_or) p γ := by
  have h := isPastInextendibleLipCausalFrom_iff_reverseTimeOrientation
    (Lorentzian.reverseTimeOrientation τ_or) p γ
  rw [Lorentzian.reverseTimeOrientation_involutive] at h
  exact h.symm

omit [SecondCountableTopology X] in
private theorem isFutureInextendible_timelikeFlow_neg (τ_or : TimeOrientation g)
    (g_R : ContMDiffRiemannianMetric I ∞ E (fun x : X ↦ TangentSpace I x))
    (hcomp :
      let _ : MetricSpace (WithMetric g_R) := MetricSpace.ofRiemannianMetric I (WithMetric g_R);
      CompleteSpace (WithMetric g_R)) (x : X) :
    IsFutureInextendibleLipCausalFrom τ_or x (fun t ↦ timelikeFlow τ_or g_R (-t) x) := by
  rw [isFutureInextendibleLipCausalFrom_iff_reverseTimeOrientation]
  have heq : (fun t ↦ timelikeFlow τ_or g_R (-t) x) =
      fun t ↦ timelikeFlow (Lorentzian.reverseTimeOrientation τ_or) g_R t x :=
    funext fun t ↦ (timelikeFlow_reverseTimeOrientation τ_or g_R hcomp t x).symm
  rw [heq]
  exact isPastInextendible_timelikeFlow (Lorentzian.reverseTimeOrientation τ_or) g_R hcomp x

private theorem disjoint_futureCauchyDev_chronoPastSet_of_isAcausal (hg : IsLorentzianMetric n g)
    {τ_or : TimeOrientation g} {S : Set X} (hS : IsAcausal τ_or S) :
    Disjoint (futureCauchyDev τ_or S) (Lorentzian.chronoPastSet τ_or S) := by
  rw [disjoint_left]
  intro q hq hq_past
  obtain ⟨s', hs', hqs'⟩ := (Lorentzian.mem_chronoPastSet_iff τ_or S q).mp hq_past
  obtain ⟨g_R, -, hcomp⟩ := exists_complete_contMDiffRiemannianMetric (I := I) (M := X)
  have hflow := isPastInextendible_timelikeFlow τ_or g_R hcomp q
  obtain ⟨u, hu_nn, hu_S⟩ := (mem_futureCauchyDev_iff _ _ _).mp hq _ hflow
  have hle : LipCausalLe τ_or (timelikeFlow τ_or g_R u q) q := by
    simpa only [timelikeFlow_zero] using hflow.lipCausalLe le_rfl hu_nn
  obtain ⟨γ, a, b, hγ, ha, hb⟩ :=
    (Lorentzian.chronoLt_iff _ _ _).mp (Manifold.LipCausalLe.trans_chronoLt hg hle hqs')
  exact (isAcausal_iff _ _).mp hS γ a b hγ.isLipFutureCausalCurveOn (ha ▸ hu_S) (hb ▸ hs')

omit [T2Space X] [SecondCountableTopology X] [PreconnectedSpace X] in
private theorem chart_time_pos_of_isLipPastCausalCurveOn (_hg : IsLorentzianMetric n g)
    (τ_or : TimeOrientation g)
    (g_R : ContMDiffRiemannianMetric I ∞ E (fun x : X ↦ TangentSpace I x))
    {x₀ : X} {U : Set X} {c₁ : ℝ} (hc₁ : 0 < c₁) (hU_src : U ⊆ (chartAt H x₀).source)
    (hcone : ∀ y ∈ U, ∀ v : TangentSpace I y,
      IsFutureCausalVector (Lorentzian.reverseTimeOrientation τ_or) y v →
        let g₀ : E →L[ℝ] E →L[ℝ] ℝ := g.inCoordinates x₀ x₀
        let T₀ : E := (trivializationAt E (fun z : X ↦ TangentSpace I z) x₀
          ).continuousLinearMapAt ℝ x₀ (Lorentzian.reverseTimeOrientation τ_or x₀)
        let w : E := mfderiv I 𝓘(ℝ, E) (extChartAt I x₀) y v
        c₁ * Real.sqrt (g_R.inner y v v) ≤ -g₀ T₀ w)
    {η : ℝ → X} {a b : ℝ} (hη : IsLipPastCausalCurveOn τ_or η a b)
    (hmaps : MapsTo η (Icc a b) U) :
    η b ≠ η a := by
  have hab : a < b := hη.lt
  have hAC := isLocalLipschitzCurveOn_absCont_extChartAt hab.le hη.isLocalLipschitzCurveOn
    (hmaps.mono_right hU_src)
  have hint_deriv := hAC.intervalIntegrable_deriv_of_finiteDimensional
  let φ : ℝ → E := extChartAt I x₀ ∘ η
  have hftc : ∫ r in a..b, deriv φ r = φ b - φ a := hAC.integral_deriv_eq_sub_of_finiteDimensional
  let g₀ : E →L[ℝ] E →L[ℝ] ℝ := g.inCoordinates x₀ x₀
  let T₀ : E := (trivializationAt E (fun z : X ↦ TangentSpace I z) x₀
    ).continuousLinearMapAt ℝ x₀ (Lorentzian.reverseTimeOrientation τ_or x₀)
  let L_T : E →L[ℝ] ℝ := -(g₀ T₀)
  have hη_rev : IsLipFutureCausalCurveOn (Lorentzian.reverseTimeOrientation τ_or) η a b :=
    (isLipPastCausalCurveOn_iff_reverseTimeOrientation τ_or η a b).mp hη
  have hae_pos : ∀ᵐ r ∂(volume.restrict (Ioc a b)), 0 < L_T (deriv φ r) := by
    filter_upwards [ae_mono (Measure.restrict_mono Ioc_subset_Icc_self le_rfl)
        ((isLipFutureCausalCurveOn_iff _ _ _ _).mp hη_rev).2.2,
      ae_restrict_mem measurableSet_Ioc] with r ⟨hmd, hfc⟩ hr
    have hsrc : η r ∈ (chartAt H x₀).source := hU_src (hmaps (Ioc_subset_Icc_self hr))
    have hd := TauCeti.Manifold.hasDerivAt_comp_curve (mdifferentiableAt_extChartAt hsrc)
      (hasMFDerivAt_curveVelocity hmd)
    have hv_ne : curveVelocity I η r ≠ 0 := by
      intro hv0
      have hlt :=
        ((isFutureCausalVector_iff (Lorentzian.reverseTimeOrientation τ_or) _ _).mp hfc).2
      rw [hv0, map_zero] at hlt
      exact lt_irrefl 0 hlt
    have hsqrt_pos : 0 < Real.sqrt (g_R.inner (η r) (curveVelocity I η r)
        (curveVelocity I η r)) :=
      Real.sqrt_pos.mpr (g_R.pos (η r) _ hv_ne)
    rw [hd.deriv]
    exact (mul_pos hc₁ hsqrt_pos).trans_le
      (hcone (η r) (hmaps (Ioc_subset_Icc_self hr)) (curveVelocity I η r) hfc)
  have hint_Ioc : IntegrableOn (fun r ↦ L_T (deriv φ r)) (Ioc a b) volume :=
    L_T.integrable_comp ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab.le).mp hint_deriv)
  have hint_pos : 0 < ∫ r in Ioc a b, L_T (deriv φ r) := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae (hae_pos.mono fun _ h ↦ h.le) hint_Ioc]
    have hle : volume (Ioc a b) ≤
        volume (Function.support (fun r ↦ L_T (deriv φ r)) ∩ Ioc a b) :=
      measure_mono_ae (((ae_restrict_iff' measurableSet_Ioc).mp hae_pos).mono
        fun _ ht hm ↦ ⟨(ht hm).ne', hm⟩)
    exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)).trans_le (by rwa [Real.volume_Ioc] at hle)
  have hval : ∫ r in Ioc a b, L_T (deriv φ r) = L_T (φ b - φ a) := by
    rw [← intervalIntegral.integral_of_le hab.le, L_T.intervalIntegral_comp_comm hint_deriv, hftc]
  rw [hval] at hint_pos
  intro heq
  have hsub0 : φ b - φ a = 0 := by simp only [φ, Function.comp_apply, heq, sub_self]
  rw [hsub0, map_zero] at hint_pos
  exact lt_irrefl 0 hint_pos

omit [I.Boundaryless] [SecondCountableTopology X] in
private theorem dist_withMetric_lt_of_lip
    (g_R : ContMDiffRiemannianMetric I ∞ E (fun x : X ↦ TangentSpace I x))
    {α : ℝ → X} {r : X} {t δ : ℝ}
    (hlip :
      let _ : MetricSpace (WithMetric g_R) := MetricSpace.ofRiemannianMetric I (WithMetric g_R);
      LipschitzOnWith 1 (WithMetric.toWithMetric g_R ∘ α) (Ici 0))
    (ht0 : 0 ≤ t) (htδ : t ≤ δ / 4)
    (h0 :
      let _ : MetricSpace (WithMetric g_R) := MetricSpace.ofRiemannianMetric I (WithMetric g_R);
      dist (WithMetric.toWithMetric g_R (α 0)) (WithMetric.toWithMetric g_R r) < δ / 4) :
    let _ : MetricSpace (WithMetric g_R) := MetricSpace.ofRiemannianMetric I (WithMetric g_R);
    dist (WithMetric.toWithMetric g_R (α t)) (WithMetric.toWithMetric g_R r) < δ := by
  let _ : MetricSpace (WithMetric g_R) := MetricSpace.ofRiemannianMetric I (WithMetric g_R)
  have h1 := hlip self_mem_Ici ht0
  rw [Function.comp_apply, Function.comp_apply, edist_dist, edist_dist, ENNReal.coe_one, one_mul,
    Real.dist_eq, zero_sub, abs_neg, abs_of_nonneg ht0,
    ENNReal.ofReal_le_ofReal_iff ht0, dist_comm] at h1
  have htri := dist_triangle (WithMetric.toWithMetric g_R (α t))
    (WithMetric.toWithMetric g_R (α 0)) (WithMetric.toWithMetric g_R r)
  linarith

omit [SecondCountableTopology X] in
private theorem exists_unitSpeed_pastCausal_avoid (τ_or : TimeOrientation g)
    (g_R : ContMDiffRiemannianMetric I ∞ E (fun x : X ↦ TangentSpace I x))
    (hcomp :
      let _ : MetricSpace (WithMetric g_R) := MetricSpace.ofRiemannianMetric I (WithMetric g_R);
      CompleteSpace (WithMetric g_R))
    {S : Set X} {x : ℕ → X} (hx : ∀ k, x k ∉ futureCauchyDev τ_or S) :
    ∃ η_seq : ℕ → ℝ → X,
      (∀ k, IsPastInextendibleLipCausalFrom τ_or (x k) (η_seq k)) ∧
      (let _ : MetricSpace (WithMetric g_R) := MetricSpace.ofRiemannianMetric I (WithMetric g_R);
        ∀ k, LipschitzOnWith 1 (WithMetric.toWithMetric g_R ∘ η_seq k) (Ici 0)) ∧
      (∀ k T, 0 < T → ∀ᵐ t ∂(volume.restrict (Icc 0 T)),
        1 ≤ ‖curveVelocity I (WithMetric.toWithMetric g_R ∘ η_seq k) t‖) ∧
      (∀ k t, 0 ≤ t → η_seq k t ∉ S) := by
  let _ : MetricSpace (WithMetric g_R) := MetricSpace.ofRiemannianMetric I (WithMetric g_R)
  have hhex : ∀ k : ℕ, ∃ η : ℝ → X,
      IsPastInextendibleLipCausalFrom τ_or (x k) η ∧
      LipschitzOnWith 1 (WithMetric.toWithMetric g_R ∘ η) (Ici 0) ∧
      (∀ T > 0, ∀ᵐ t ∂(volume.restrict (Icc 0 T)),
        1 ≤ ‖curveVelocity I (WithMetric.toWithMetric g_R ∘ η) t‖) ∧
      (∀ t ≥ 0, η t ∉ S) := fun k ↦ by
    have hnot := hx k
    rw [mem_futureCauchyDev_iff] at hnot
    push Not at hnot
    obtain ⟨η₀, hη₀, hη₀_av⟩ := hnot
    obtain ⟨η, hη, hlip, hsp, -, himg⟩ :=
      exists_unitSpeed_reparam_isPastInextendibleLipCausalFrom τ_or g_R hcomp hη₀
    exact ⟨η, hη, hlip, hsp, fun t ht htS ↦
      let ⟨s, hs, hst⟩ := himg t ht; hη₀_av s hs (hst ▸ htS)⟩
  choose η_seq hη_inext hη_lip hη_sp hη_av using hhex
  exact ⟨η_seq, hη_inext, hη_lip, hη_sp, hη_av⟩

omit [I.Boundaryless] [SecondCountableTopology X] in
private theorem exists_subseq_eval_tendsto
    (g_R : ContMDiffRiemannianMetric I ∞ E (fun x : X ↦ TangentSpace I x))
    {β_seq : ℕ → ℝ → X} {L_seq : ℕ → ℝ} {β : ℝ → X} {φ : ℕ → ℕ} {M : ℝ} {K : ℕ}
    (hM : 0 < M) (hL_nn : ∀ k, 0 ≤ L_seq k) (hL_bd : ∀ k ≥ K, L_seq (φ k) < M)
    (hβ_lip :
      let _ : MetricSpace (WithMetric g_R) := MetricSpace.ofRiemannianMetric I (WithMetric g_R);
      LipschitzOnWith 1 (WithMetric.toWithMetric g_R ∘ β) (Ici 0))
    (hunif :
      let _ : MetricSpace (WithMetric g_R) := MetricSpace.ofRiemannianMetric I (WithMetric g_R);
      TendstoUniformlyOn (fun k ↦ WithMetric.toWithMetric g_R ∘ β_seq (φ k))
        (WithMetric.toWithMetric g_R ∘ β) atTop (Icc 0 M)) :
    ∃ (L_star : ℝ) (ψ : ℕ → ℕ), L_star ∈ Icc 0 M ∧ StrictMono ψ ∧
      Tendsto (fun k ↦ L_seq (φ (ψ k))) atTop (𝓝 L_star) ∧
      let _ : MetricSpace (WithMetric g_R) := MetricSpace.ofRiemannianMetric I (WithMetric g_R);
      Tendsto (fun k ↦ WithMetric.toWithMetric g_R (β_seq (φ (ψ k)) (L_seq (φ (ψ k)))))
        atTop (𝓝 (WithMetric.toWithMetric g_R (β L_star))) := by
  let _ : MetricSpace (WithMetric g_R) := MetricSpace.ofRiemannianMetric I (WithMetric g_R)
  let L_cl : ℕ → ℝ := fun k ↦ if K ≤ k then L_seq (φ k) else 0
  have hL_Icc : ∀ k, L_cl k ∈ Icc 0 M := fun k ↦ by
    dsimp only [L_cl]; split_ifs with hk
    · exact ⟨hL_nn (φ k), (hL_bd k hk).le⟩
    · exact ⟨le_rfl, hM.le⟩
  obtain ⟨L_star, hL_star_mem, ψ, hψ, hL_tend⟩ := isCompact_Icc.isSeqCompact hL_Icc
  have hL_sub_tend : Tendsto (fun k ↦ L_seq (φ (ψ k))) atTop (𝓝 L_star) :=
    hL_tend.congr' (eventually_atTop.mpr ⟨K, fun k hk ↦ by simp [L_cl, hk.trans (hψ.id_le k)]⟩)
  refine ⟨L_star, ψ, hL_star_mem, hψ, hL_sub_tend, ?_⟩
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (Metric.tendstoUniformlyOn_iff.mp
    (hunif.comp_tendsto hψ.tendsto_atTop) (ε / 2) (half_pos hε))
  have hcont_t : Tendsto (fun k ↦ WithMetric.toWithMetric g_R (β (L_seq (φ (ψ k))))) atTop
      (𝓝 (WithMetric.toWithMetric g_R (β L_star))) :=
    ((hβ_lip.continuousOn.mono Icc_subset_Ici_self).continuousWithinAt
      hL_star_mem).tendsto.comp <| tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        hL_sub_tend (eventually_atTop.mpr ⟨K, fun k hk ↦
          ⟨hL_nn _, (hL_bd (ψ k) (hk.trans (hψ.id_le k))).le⟩⟩)
  obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp hcont_t (ε / 2) (half_pos hε)
  refine ⟨max K (max N₁ N₂), fun k hk ↦ ?_⟩
  have hkK : K ≤ ψ k := ((le_max_left K _).trans hk).trans (hψ.id_le k)
  have hk1 := hN₁ k (le_trans (le_max_left N₁ N₂) ((le_max_right K _).trans hk))
    (L_seq (φ (ψ k))) ⟨hL_nn _, (hL_bd (ψ k) hkK).le⟩
  have hk2 := hN₂ k (le_trans (le_max_right N₁ N₂) ((le_max_right K _).trans hk))
  dsimp only [Function.comp_apply] at hk1; rw [dist_comm] at hk1
  exact (dist_triangle _ (WithMetric.toWithMetric g_R (β (L_seq (φ (ψ k))))) _).trans_lt
    (by linarith)

/-! ### 2. Interior of `D⁺(S)`, Openness of `D(S)`, and Horizon Disjointness -/

/-- For a closed acausal hypersurface `S`, the interior of `D⁺(S)` equals `I⁺(S) ∩ I⁻(D⁺(S))`. -/
theorem interior_futureCauchyDev_of_isClosed (hg : IsLorentzianMetric n g)
    {τ_or : TimeOrientation g} {S : Set X} (hS_cl : IsClosed S)
    (hS_ac : IsAcausalHypersurface τ_or S) :
    interior (futureCauchyDev τ_or S) =
      Lorentzian.chronoFutureSet τ_or S ∩
        Lorentzian.chronoPastSet τ_or (futureCauchyDev τ_or S) := by
  refine Subset.antisymm (fun q hq ↦ ?_) (fun q ⟨hq_fut, hq_past⟩ ↦ ?_)
  · obtain ⟨g_R, -, hcomp⟩ := exists_complete_contMDiffRiemannianMetric (I := I) (M := X)
    have hcont : Continuous (fun t : ℝ ↦ timelikeFlow τ_or g_R t q) :=
      (contMDiff_timelikeFlow_left τ_or g_R hcomp q).continuous
    have hnhds : interior (futureCauchyDev τ_or S) ∈ 𝓝 (timelikeFlow τ_or g_R 0 q) := by
      simpa only [timelikeFlow_zero] using isOpen_interior.mem_nhds hq
    obtain ⟨δ, hδ_pos, hδ_sub⟩ :=
      Metric.mem_nhds_iff.mp (hcont.continuousAt.preimage_mem_nhds hnhds)
    set t : ℝ := δ / 2; have ht_pos : 0 < t := half_pos hδ_pos
    have hneg_mem : timelikeFlow τ_or g_R (-t) q ∈ futureCauchyDev τ_or S :=
      interior_subset (hδ_sub (by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_neg, abs_of_pos ht_pos]
        exact half_lt_self hδ_pos))
    have hpos_mem : timelikeFlow τ_or g_R t q ∈ futureCauchyDev τ_or S :=
      interior_subset (hδ_sub (by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht_pos]
        exact half_lt_self hδ_pos))
    obtain ⟨s, hs_nn, hs_S⟩ := exists_timelikeFlow_mem_of_mem_closure_futureCauchyDev hS_cl
      hS_ac.isAcausal g_R hcomp (subset_closure hpos_mem)
    have hflow_S : timelikeFlow τ_or g_R (t + s) q ∈ S := by
      rw [add_comm t s, timelikeFlow_add τ_or g_R hcomp s t q]; exact hs_S
    refine ⟨(Lorentzian.mem_chronoFutureSet_iff τ_or S q).mpr
        ⟨timelikeFlow τ_or g_R (t + s) q, hflow_S, ?_⟩,
      (Lorentzian.mem_chronoPastSet_iff τ_or _ q).mpr ⟨timelikeFlow τ_or g_R (-t) q, hneg_mem, ?_⟩⟩
    · simpa only [timelikeFlow_zero] using
        chronoLt_timelikeFlow_of_lt τ_or g_R hcomp (add_pos_of_pos_of_nonneg ht_pos hs_nn) q
    · simpa only [timelikeFlow_zero] using
        chronoLt_timelikeFlow_of_lt τ_or g_R hcomp (neg_lt_zero.mpr ht_pos) q
  · obtain ⟨s, hs, hsq⟩ := (Lorentzian.mem_chronoFutureSet_iff τ_or S q).mp hq_fut
    obtain ⟨y, hy_dev, hqy⟩ := (Lorentzian.mem_chronoPastSet_iff τ_or _ q).mp hq_past
    let U : Set X := Lorentzian.chronoFuture τ_or s ∩ Lorentzian.chronoPast τ_or y
    refine mem_interior.mpr ⟨U, fun z ⟨hz_fut, hz_past⟩ ↦ ?_,
      (Lorentzian.isOpen_chronoFuture_of_boundaryless τ_or s).inter
        (Lorentzian.isOpen_chronoPast_of_boundaryless τ_or y),
      ⟨(Lorentzian.mem_chronoFuture_iff τ_or s q).mpr hsq,
        (Lorentzian.mem_chronoPast_iff τ_or y q).mpr hqy⟩⟩
    have hz_fset : z ∈ Lorentzian.chronoFutureSet τ_or S :=
      (Lorentzian.mem_chronoFutureSet_iff τ_or S z).mpr
        ⟨s, hs, (Lorentzian.mem_chronoFuture_iff τ_or s z).mp hz_fut⟩
    have hz_not_past : z ∉ Lorentzian.chronoPastSet τ_or S :=
      (disjoint_chronoFutureSet_chronoPastSet_of_isAcausal hS_ac.isAcausal).notMem_of_mem_left
        hz_fset
    exact mem_futureCauchyDev_of_lipCausalLe_not_mem_chronoPastSet hg hS_ac hy_dev
      ((Lorentzian.mem_chronoPast_iff τ_or y z).mp hz_past).lipCausalLe hz_not_past

omit [SecondCountableTopology X] in
private theorem edge_contradiction_of_past_and_future_limits (hg : IsLorentzianMetric n g)
    {τ_or : TimeOrientation g} {S : Set X} (hS_cl : IsClosed S)
    (hS_ac : IsAcausalHypersurface τ_or S)
    (g_R : ContMDiffRiemannianMetric I ∞ E (fun x : X ↦ TangentSpace I x))
    (hcomp :
      let _ : MetricSpace (WithMetric g_R) := MetricSpace.ofRiemannianMetric I (WithMetric g_R);
      CompleteSpace (WithMetric g_R))
    {r : X} (hrS : r ∈ S) {x : ℕ → X} (hx_tend : Tendsto x atTop (𝓝 r))
    {η_seq γ_seq : ℕ → ℝ → X} {η γ : ℝ → X} {φ : ℕ → ℕ} (hφ : StrictMono φ)
    (hη_inext : ∀ k, IsPastInextendibleLipCausalFrom τ_or (x k) (η_seq k))
    (hγ_inext : ∀ k,
      IsPastInextendibleLipCausalFrom (Lorentzian.reverseTimeOrientation τ_or) (x k) (γ_seq k))
    (hη_lip :
      let _ : MetricSpace (WithMetric g_R) := MetricSpace.ofRiemannianMetric I (WithMetric g_R);
      ∀ k, LipschitzOnWith 1 (WithMetric.toWithMetric g_R ∘ η_seq k) (Ici 0))
    (hγ_lip :
      let _ : MetricSpace (WithMetric g_R) := MetricSpace.ofRiemannianMetric I (WithMetric g_R);
      ∀ k, LipschitzOnWith 1 (WithMetric.toWithMetric g_R ∘ γ_seq k) (Ici 0))
    (hη_avoid : ∀ k t, 0 ≤ t → η_seq k t ∉ S) (hγ_avoid : ∀ k t, 0 ≤ t → γ_seq k t ∉ S)
    (hη_lim : IsPastInextendibleLipCausalFrom τ_or r η)
    (hγ_lim_rev : IsPastInextendibleLipCausalFrom (Lorentzian.reverseTimeOrientation τ_or) r γ)
    (hη_lim_lip :
      let _ : MetricSpace (WithMetric g_R) := MetricSpace.ofRiemannianMetric I (WithMetric g_R);
      LipschitzOnWith 1 (WithMetric.toWithMetric g_R ∘ η) (Ici 0))
    (hγ_lim_lip :
      let _ : MetricSpace (WithMetric g_R) := MetricSpace.ofRiemannianMetric I (WithMetric g_R);
      LipschitzOnWith 1 (WithMetric.toWithMetric g_R ∘ γ) (Ici 0))
    (hη_unif' : ∀ T > 0,
      let _ : MetricSpace (WithMetric g_R) := MetricSpace.ofRiemannianMetric I (WithMetric g_R);
      TendstoUniformlyOn (fun k ↦ WithMetric.toWithMetric g_R ∘ η_seq (φ k))
        (WithMetric.toWithMetric g_R ∘ η) atTop (Icc 0 T))
    (hγ_unif : ∀ T > 0,
      let _ : MetricSpace (WithMetric g_R) := MetricSpace.ofRiemannianMetric I (WithMetric g_R);
      TendstoUniformlyOn (fun k ↦ WithMetric.toWithMetric g_R ∘ γ_seq (φ k))
        (WithMetric.toWithMetric g_R ∘ γ) atTop (Icc 0 T)) :
    False := by
  let _ : MetricSpace (WithMetric g_R) := MetricSpace.ofRiemannianMetric I (WithMetric g_R)
  have hγ_lim : IsFutureInextendibleLipCausalFrom τ_or r γ :=
    (isFutureInextendibleLipCausalFrom_iff_reverseTimeOrientation τ_or r γ).mpr hγ_lim_rev
  have hr_not_edge : r ∉ edgeSet τ_or S := hS_ac.disjoint_edgeSet.notMem_of_mem_left hrS
  rw [mem_edgeSet_iff_open] at hr_not_edge; push Not at hr_not_edge
  obtain ⟨W₀, hW₀_open, hrW₀, hW₀_prop⟩ := hr_not_edge (subset_closure hrS)
  obtain ⟨U₁, c₁, hU₁_nhds, hU₁_src, hc₁, hcone₁⟩ :=
    exists_nhds_chart_cone_bounds hg (Lorentzian.reverseTimeOrientation τ_or) g_R r one_pos
  obtain ⟨U₂, c₂, hU₂_nhds, hU₂_src, hc₂, hcone₂⟩ :=
    exists_nhds_chart_cone_bounds hg τ_or g_R r one_pos
  let U₀ : Set X := W₀ ∩ (U₁ ∩ U₂)
  have hU₀_nhds : U₀ ∈ 𝓝 r := inter_mem (hW₀_open.mem_nhds hrW₀) (inter_mem hU₁_nhds hU₂_nhds)
  obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.mem_nhds_iff.mp <|
    (WithMetric.continuous_ofWithMetric (g := g_R)).continuousAt.preimage_mem_nhds
      (by simpa only [WithMetric.ofWithMetric_toWithMetric] using hU₀_nhds)
  have hball_U₀ : ∀ w : X,
      dist (WithMetric.toWithMetric g_R w) (WithMetric.toWithMetric g_R r) < δ → w ∈ U₀ :=
    fun w hw ↦ by
      have hball : WithMetric.toWithMetric g_R w ∈
          Metric.ball (WithMetric.toWithMetric g_R r) δ := Metric.mem_ball.mpr hw
      simpa only [mem_preimage, WithMetric.ofWithMetric_toWithMetric] using hδ_ball hball
  set ρ : ℝ := δ / 4; have hρ_pos : 0 < ρ := by positivity
  have hη_U₀ : ∀ t ∈ Icc 0 ρ, η t ∈ U₀ := fun t ht ↦ hball_U₀ (η t) <|
    dist_withMetric_lt_of_lip g_R hη_lim_lip ht.1 ht.2 (by simp [hη_lim.zero_eq, hδ_pos])
  have hγ_U₀ : ∀ t ∈ Icc 0 ρ, γ t ∈ U₀ := fun t ht ↦ hball_U₀ (γ t) <|
    dist_withMetric_lt_of_lip g_R hγ_lim_lip ht.1 ht.2 (by simp [hγ_lim_rev.zero_eq, hδ_pos])
  have hηρ_ne : η ρ ≠ r := by
    rw [← hη_lim.zero_eq]
    exact chart_time_pos_of_isLipPastCausalCurveOn hg τ_or g_R hc₁ hU₁_src
      (fun y hy v hv ↦ (hcone₁ y hy v hv).1) (hη_lim.isLipPastCausalCurveOn le_rfl hρ_pos)
      (fun t ht ↦ (hη_U₀ t ht).2.1)
  have hγρ_ne : γ ρ ≠ r := by
    rw [← hγ_lim.zero_eq]
    refine chart_time_pos_of_isLipPastCausalCurveOn hg (Lorentzian.reverseTimeOrientation τ_or) g_R
      hc₂ hU₂_src (fun y hy v hv ↦ ?_) (hγ_lim_rev.isLipPastCausalCurveOn le_rfl hρ_pos)
      (fun t ht ↦ (hγ_U₀ t ht).2.2)
    simpa only [Lorentzian.reverseTimeOrientation_involutive] using (hcone₂ y hy v (by
      rwa [Lorentzian.reverseTimeOrientation_involutive] at hv)).1
  have hηρ_notS : η ρ ∉ S := fun hmem ↦ hηρ_ne (hS_ac.isAcausal.eq_of_lipCausalLe hmem hrS
    (hη_lim.zero_eq ▸ hη_lim.lipCausalLe le_rfl hρ_pos.le))
  have hγρ_notS : γ ρ ∉ S := fun hmem ↦ hγρ_ne.symm (hS_ac.isAcausal.eq_of_lipCausalLe hrS hmem
    (hγ_lim.zero_eq ▸ hγ_lim.lipCausalLe le_rfl hρ_pos.le))
  let B : Set X := W₀ \ S
  have hB_open : IsOpen B := hW₀_open.sdiff hS_cl
  have hB_sub : B ⊆ W₀ := sdiff_subset
  have hηρ_B : η ρ ∈ B := ⟨(hη_U₀ ρ (right_mem_Icc.mpr hρ_pos.le)).1, hηρ_notS⟩
  have hγρ_B : γ ρ ∈ B := ⟨(hγ_U₀ ρ (right_mem_Icc.mpr hρ_pos.le)).1, hγρ_notS⟩
  obtain ⟨t₁, ht₁_pos, ht₁_sub⟩ := Metric.mem_nhds_iff.mp <|
    ((contMDiff_timelikeFlow_left τ_or g_R hcomp (η ρ)).continuous.continuousAt (x := 0)
      ).preimage_mem_nhds (by simpa only [timelikeFlow_zero] using hB_open.mem_nhds hηρ_B)
  set tPast : ℝ := t₁ / 2; have htPast_pos : 0 < tPast := half_pos ht₁_pos
  let pPast : X := timelikeFlow τ_or g_R tPast (η ρ)
  have hpPast_lt : ChronoLtIn τ_or B pPast (η ρ) := by
    simpa only [timelikeFlow_zero] using
      chronoLtIn_timelikeFlow_of_mapsTo τ_or g_R hcomp htPast_pos fun s hs ↦ ht₁_sub (by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hs.1]
        exact hs.2.trans_lt (half_lt_self ht₁_pos))
  obtain ⟨t₂, ht₂_pos, ht₂_sub⟩ := Metric.mem_nhds_iff.mp <|
    ((contMDiff_timelikeFlow_left τ_or g_R hcomp (γ ρ)).continuous.continuousAt (x := 0)
      ).preimage_mem_nhds (by simpa only [timelikeFlow_zero] using hB_open.mem_nhds hγρ_B)
  set tFut : ℝ := t₂ / 2; have htFut_pos : 0 < tFut := half_pos ht₂_pos
  let pFut : X := timelikeFlow τ_or g_R (-tFut) (γ ρ)
  have hpFut_lt : ChronoLtIn τ_or B (γ ρ) pFut := by
    simpa only [timelikeFlow_zero] using
      chronoLtIn_timelikeFlow_of_mapsTo τ_or g_R hcomp (neg_lt_zero.mpr htFut_pos)
        fun s hs ↦ ht₂_sub (by
          rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonpos hs.2, neg_lt]
          have : -tFut = -(t₂ / 2) := rfl; linarith [hs.1])
  have hpPast_r : pPast ∈ chronoPastIn τ_or W₀ r := by
    have hmaps : MapsTo (fun t ↦ η (ρ - t)) (Icc 0 ρ) W₀ := fun t ht ↦
      (hη_U₀ (ρ - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩).1
    have hrev : IsLipFutureCausalCurveOn τ_or (fun t ↦ η (ρ - t)) 0 ρ := by
      simpa only [zero_add] using (hη_lim.isLipPastCausalCurveOn le_rfl hρ_pos).reverse
    exact (mem_chronoPastIn_iff τ_or W₀ r pPast).mpr <|
      (hpPast_lt.mono_set hB_sub).trans_isLipFutureCausalCurveOn hg hW₀_open hrev hmaps
        (by simp) (by simpa only [sub_self] using hη_lim.zero_eq)
  have hpFut_r : pFut ∈ chronoFutureIn τ_or W₀ r :=
    (mem_chronoFutureIn_iff τ_or W₀ r pFut).mpr <|
      IsLipFutureCausalCurveOn.trans_chronoLtIn hg hW₀_open
        (hγ_lim.isLipFutureCausalCurveOn le_rfl hρ_pos) (fun t ht ↦ (hγ_U₀ t ht).1)
        hγ_lim.zero_eq rfl (hpFut_lt.mono_set hB_sub)
  have hηk_tend : Tendsto (fun k ↦ η_seq (φ k) ρ) atTop (𝓝 (η ρ)) :=
    (WithMetric.continuous_ofWithMetric.tendsto _).comp
      ((hη_unif' ρ hρ_pos).tendsto_at (right_mem_Icc.mpr hρ_pos.le))
  have hγk_tend : Tendsto (fun k ↦ γ_seq (φ k) ρ) atTop (𝓝 (γ ρ)) :=
    (WithMetric.continuous_ofWithMetric.tendsto _).comp
      ((hγ_unif ρ hρ_pos).tendsto_at (right_mem_Icc.mpr hρ_pos.le))
  obtain ⟨K₁, hK₁⟩ := eventually_atTop.mp (hηk_tend ((isOpen_chronoFutureIn τ_or hB_open pPast
    ).mem_nhds ((mem_chronoFutureIn_iff τ_or B pPast (η ρ)).mpr hpPast_lt)))
  obtain ⟨K₂, hK₂⟩ := eventually_atTop.mp (hγk_tend ((isOpen_chronoPastIn τ_or hB_open pFut
    ).mem_nhds ((mem_chronoPastIn_iff τ_or B pFut (γ ρ)).mpr hpFut_lt)))
  obtain ⟨K₃, hK₃⟩ := eventually_atTop.mp
    ((((WithMetric.continuous_toWithMetric (g := g_R)).tendsto r).comp
      (hx_tend.comp hφ.tendsto_atTop))
      (Metric.ball_mem_nhds _ (by positivity : (0 : ℝ) < δ / 4)))
  let k : ℕ := max (max K₁ K₂) K₃
  have hk_η_fut : ChronoLtIn τ_or B pPast (η_seq (φ k) ρ) := (mem_chronoFutureIn_iff τ_or B
    pPast _).mp (hK₁ k (le_trans (le_max_left _ _) (le_max_left _ _)))
  have hk_γ_past : ChronoLtIn τ_or B (γ_seq (φ k) ρ) pFut := (mem_chronoPastIn_iff τ_or B
    pFut _).mp (hK₂ k (le_trans (le_max_right _ _) (le_max_left _ _)))
  have hk_x_dist : dist (WithMetric.toWithMetric g_R (x (φ k))) (WithMetric.toWithMetric g_R r) <
      δ / 4 := Metric.mem_ball.mp (hK₃ k (le_max_right _ _))
  have hk_η_maps : MapsTo (fun t ↦ η_seq (φ k) (ρ - t)) (Icc 0 ρ) B := fun t ht ↦
    have hsub : ρ - t ∈ Icc 0 ρ := ⟨by linarith [ht.2], by linarith [ht.1]⟩
    ⟨(hball_U₀ _ (dist_withMetric_lt_of_lip g_R (hη_lip (φ k)) hsub.1 hsub.2
      (by simpa only [Function.comp_apply, (hη_inext (φ k)).zero_eq] using hk_x_dist))).1,
      hη_avoid (φ k) (ρ - t) hsub.1⟩
  have hk_γ_maps : MapsTo (γ_seq (φ k)) (Icc 0 ρ) B := fun t ht ↦
    ⟨(hball_U₀ _ (dist_withMetric_lt_of_lip g_R (hγ_lip (φ k)) ht.1 ht.2
      (by simpa only [Function.comp_apply, (hγ_inext (φ k)).zero_eq] using hk_x_dist))).1,
      hγ_avoid (φ k) t ht.1⟩
  have hk_rev : IsLipFutureCausalCurveOn τ_or (fun t ↦ η_seq (φ k) (ρ - t)) 0 ρ := by
    simpa only [zero_add] using ((hη_inext (φ k)).isLipPastCausalCurveOn le_rfl hρ_pos).reverse
  have hk_fc : IsLipFutureCausalCurveOn τ_or (γ_seq (φ k)) 0 ρ := by
    have h1 := (isLipPastCausalCurveOn_iff_reverseTimeOrientation
      (Lorentzian.reverseTimeOrientation τ_or) (γ_seq (φ k)) 0 ρ).mp
      ((hγ_inext (φ k)).isLipPastCausalCurveOn le_rfl hρ_pos)
    dsimp only [reverseTimeOrientation] at h1
    rwa [Lorentzian.reverseTimeOrientation_involutive] at h1
  have h1 : ChronoLtIn τ_or B pPast (x (φ k)) :=
    hk_η_fut.trans_isLipFutureCausalCurveOn hg hB_open hk_rev hk_η_maps
      (by simp) (by simpa only [sub_self] using (hη_inext (φ k)).zero_eq)
  have h2 : ChronoLtIn τ_or B pPast (γ_seq (φ k) ρ) :=
    h1.trans_isLipFutureCausalCurveOn hg hB_open hk_fc hk_γ_maps (hγ_inext (φ k)).zero_eq rfl
  obtain ⟨α, a, b, hα, ha, hb⟩ := (chronoLtIn_iff τ_or B pPast pFut).mp (h2.trans hk_γ_past)
  exact hW₀_prop α a b (hα.mono_set hB_sub) (ha ▸ hpPast_r) (hb ▸ hpFut_r)
    (disjoint_left.mpr fun _ ⟨t, ht, hteq⟩ ↦ (hteq ▸ (hα.mapsTo ht).2))

/-- **O'Neill Lemma 14.51**: every closed acausal hypersurface `S` lies in the interior of its
two-sided domain of dependence `D(S)`. -/
theorem subset_interior_cauchyDev_of_isClosed (hg : IsLorentzianMetric n g)
    {τ_or : TimeOrientation g} {S : Set X} (hS_cl : IsClosed S)
    (hS_ac : IsAcausalHypersurface τ_or S) :
    S ⊆ interior (cauchyDev τ_or S) := by
  intro r hrS
  by_contra hr_not
  obtain ⟨g_R, -, hcomp⟩ := exists_complete_contMDiffRiemannianMetric (I := I) (M := X)
  let _ : MetricSpace (WithMetric g_R) := MetricSpace.ofRiemannianMetric I (WithMetric g_R)
  have hx_ex : ∀ k : ℕ, ∃ x : X,
      dist (WithMetric.toWithMetric g_R x) (WithMetric.toWithMetric g_R r) < ((k : ℝ) + 1)⁻¹ ∧
      x ∉ cauchyDev τ_or S := fun k ↦ by
    let V : Set X := WithMetric.toWithMetric g_R ⁻¹'
      Metric.ball (WithMetric.toWithMetric g_R r) ((k : ℝ) + 1)⁻¹
    by_contra hnone; push Not at hnone
    exact hr_not (mem_interior.mpr ⟨V, hnone,
      isOpen_ball.preimage WithMetric.continuous_toWithMetric,
      Metric.mem_ball_self (by positivity)⟩)
  choose x hx_dist hx_not using hx_ex
  have hx_tend : Tendsto x atTop (𝓝 r) := by
    have hx_w : Tendsto (WithMetric.toWithMetric g_R ∘ x) atTop
        (𝓝 (WithMetric.toWithMetric g_R r)) := by
      rw [Metric.tendsto_atTop]; intro ε hε
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
      refine ⟨N, fun k hk ↦ (hx_dist k).trans_le ?_⟩
      have hk1 : ((k : ℝ) + 1)⁻¹ ≤ (1 : ℝ) / ((N : ℝ) + 1) := by
        rw [one_div]
        exact inv_anti₀ (by positivity) (by exact_mod_cast Nat.add_le_add_right hk 1)
      exact hk1.trans hN.le
    simpa only [Function.comp_def, WithMetric.ofWithMetric_toWithMetric] using
      (WithMetric.continuous_ofWithMetric.tendsto _).comp hx_w
  obtain ⟨η_seq, hη_inext, hη_lip, hη_sp, hη_avoid⟩ := exists_unitSpeed_pastCausal_avoid τ_or g_R
    hcomp (fun k hmem ↦ hx_not k ((mem_cauchyDev_iff τ_or S _).mpr (Or.inl hmem)))
  obtain ⟨γ_seq, hγ_inext, hγ_lip, hγ_sp, hγ_avoid⟩ :=
    exists_unitSpeed_pastCausal_avoid (Lorentzian.reverseTimeOrientation τ_or) g_R hcomp
      (fun k hmem ↦ hx_not k ((mem_cauchyDev_iff τ_or S _).mpr
        (Or.inr (by rwa [futureCauchyDev_reverseTimeOrientation] at hmem))))
  obtain ⟨η, φ₁, hφ₁, hη_lim, hη_lim_lip, hη_unif⟩ :=
    exists_pastCausal_seq_limit_of_unitSpeed hg τ_or g_R hcomp r
      (hx_tend.congr fun k ↦ (hη_inext k).zero_eq.symm)
      (fun k T hT ↦ (hη_inext k).isLipPastCausalCurveOn le_rfl hT) hη_lip hη_sp
  obtain ⟨γ, φ₂, hφ₂, hγ_lim_rev, hγ_lim_lip, hγ_unif⟩ :=
    exists_pastCausal_seq_limit_of_unitSpeed hg (Lorentzian.reverseTimeOrientation τ_or) g_R hcomp
      r ((hx_tend.comp hφ₁.tendsto_atTop).congr fun k ↦ (hγ_inext (φ₁ k)).zero_eq.symm)
      (fun k T hT ↦ (hγ_inext (φ₁ k)).isLipPastCausalCurveOn le_rfl hT)
      (fun k ↦ hγ_lip (φ₁ k)) (fun k T hT ↦ hγ_sp (φ₁ k) T hT)
  exact edge_contradiction_of_past_and_future_limits hg hS_cl hS_ac g_R hcomp hrS hx_tend
    (hφ₁.comp hφ₂) hη_inext hγ_inext hη_lip hγ_lip hη_avoid hγ_avoid hη_lim hγ_lim_rev
    hη_lim_lip hγ_lim_lip (fun T hT ↦ (hη_unif T hT).comp_tendsto hφ₂.tendsto_atTop) hγ_unif

/-- For a closed acausal hypersurface `S`, `D⁺(S)` and `H⁺(S)` are disjoint. -/
theorem disjoint_futureCauchyDev_futureCauchyHorizon_of_isClosed (hg : IsLorentzianMetric n g)
    {τ_or : TimeOrientation g} {S : Set X} (hS_cl : IsClosed S)
    (hS_ac : IsAcausalHypersurface τ_or S) :
    Disjoint (futureCauchyDev τ_or S) (futureCauchyHorizon τ_or S) := by
  rw [disjoint_left]
  intro q hq_dev hq_hor
  obtain ⟨-, hq_not_past⟩ := (mem_futureCauchyHorizon_iff τ_or S q).mp hq_hor
  obtain ⟨g_R, -, hcomp⟩ := exists_complete_contMDiffRiemannianMetric (I := I) (M := X)
  let _ : MetricSpace (WithMetric g_R) := MetricSpace.ofRiemannianMetric I (WithMetric g_R)
  let y : ℕ → X := fun k ↦ timelikeFlow τ_or g_R (-((k : ℝ) + 1)⁻¹) q
  have hy_lt : ∀ k : ℕ, Lorentzian.ChronoLt τ_or q (y k) := fun k ↦ by
    simpa only [timelikeFlow_zero] using
      chronoLt_timelikeFlow_of_lt τ_or g_R hcomp (neg_lt_zero.mpr (by positivity)) q
  have hy_not_fut : ∀ k : ℕ, y k ∉ futureCauchyDev τ_or S := fun k hk_dev ↦
    hq_not_past ((Lorentzian.mem_chronoPastSet_iff τ_or _ q).mpr ⟨y k, hk_dev, hy_lt k⟩)
  have hy_tend : Tendsto y atTop (𝓝 q) := by
    have ht_tend : Tendsto (fun k : ℕ ↦ -((k : ℝ) + 1)⁻¹) atTop (𝓝 (0 : ℝ)) := by
      simpa only [neg_zero, one_div] using
        (tendsto_one_div_add_atTop_nhds_zero_nat :
          Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (𝓝 0)).neg
    simpa only [Function.comp_def, timelikeFlow_zero] using
      ((contMDiff_timelikeFlow_left τ_or g_R hcomp q).continuous.tendsto 0).comp ht_tend
  by_cases hqS : q ∈ S
  · have hq_int : q ∈ interior (cauchyDev τ_or S) :=
      subset_interior_cauchyDev_of_isClosed hg hS_cl hS_ac hqS
    obtain ⟨k, hk_mem⟩ := eventually_atTop.mp (hy_tend (isOpen_interior.mem_nhds hq_int))
    have hk_past : y k ∈ pastCauchyDev τ_or S :=
      ((mem_cauchyDev_iff τ_or S _).mp (interior_subset (hk_mem k le_rfl))).resolve_left
        (hy_not_fut k)
    obtain ⟨s, hs_nn, hs_S⟩ := (mem_pastCauchyDev_iff _ _ _).mp hk_past _
      (isFutureInextendible_timelikeFlow_neg τ_or g_R hcomp (y k))
    have hlt_S : Lorentzian.ChronoLt τ_or q (timelikeFlow τ_or g_R (-s) (y k)) := by
      rcases hs_nn.eq_or_lt with rfl | hs_pos
      · simpa only [neg_zero, timelikeFlow_zero] using hy_lt k
      · exact (hy_lt k).trans (by
          simpa only [timelikeFlow_zero] using
            chronoLt_timelikeFlow_of_lt τ_or g_R hcomp (neg_lt_zero.mpr hs_pos) (y k))
    obtain ⟨γ, a, b, hγ, ha, hb⟩ := (Lorentzian.chronoLt_iff _ _ _).mp hlt_S
    exact (isAcausal_iff _ _).mp hS_ac.isAcausal γ a b hγ.isLipFutureCausalCurveOn
      (ha ▸ hqS) (hb ▸ hs_S)
  · obtain ⟨η_seq, hη_inext, hη_lip, hη_sp, hη_avoid⟩ :=
      exists_unitSpeed_pastCausal_avoid τ_or g_R hcomp hy_not_fut
    obtain ⟨η, φ, hφ, hη_lim, -, hη_unif⟩ :=
      exists_pastCausal_seq_limit_of_unitSpeed hg τ_or g_R hcomp q
        (hy_tend.congr fun k ↦ (hη_inext k).zero_eq.symm)
        (fun k T hT ↦ (hη_inext k).isLipPastCausalCurveOn le_rfl hT) hη_lip hη_sp
    obtain ⟨s₀, hs₀_nn, hs₀_S⟩ := (mem_futureCauchyDev_iff _ _ _).mp hq_dev η hη_lim
    have hs₀_pos : 0 < s₀ := hs₀_nn.eq_or_lt.elim (fun h0 ↦
      (hqS (by rw [← hη_lim.zero_eq, h0]; exact hs₀_S)).elim) id
    have hs₀_int : η s₀ ∈ interior (cauchyDev τ_or S) :=
      subset_interior_cauchyDev_of_isClosed hg hS_cl hS_ac hs₀_S
    have hηk_tend : Tendsto (fun k ↦ η_seq (φ k) s₀) atTop (𝓝 (η s₀)) :=
      (WithMetric.continuous_ofWithMetric.tendsto _).comp
        ((hη_unif s₀ hs₀_pos).tendsto_at (right_mem_Icc.mpr hs₀_pos.le))
    obtain ⟨k, hk_mem⟩ := eventually_atTop.mp (hηk_tend (isOpen_interior.mem_nhds hs₀_int))
    rcases (mem_cauchyDev_iff τ_or S _).mp (interior_subset (hk_mem k le_rfl)) with
      hk_fut | hk_past
    · obtain ⟨t, ht_nn, ht_S⟩ :=
        (mem_futureCauchyDev_iff _ _ _).mp hk_fut _ ((hη_inext (φ k)).shift hs₀_pos.le)
      exact hη_avoid (φ k) (s₀ + t) (add_nonneg hs₀_pos.le ht_nn) ht_S
    · have hrev_fc :
          IsLipFutureCausalCurveOn (Lorentzian.reverseTimeOrientation τ_or) (η_seq (φ k)) 0 s₀ :=
        (isLipPastCausalCurveOn_iff_reverseTimeOrientation τ_or _ 0 s₀).mp
          ((hη_inext (φ k)).isLipPastCausalCurveOn le_rfl hs₀_pos)
      have hconcat := isPastInextendible_concat_of_isLipFutureCausalCurveOn hrev_fc
        (hη_inext (φ k)).zero_eq rfl
        ((isFutureInextendibleLipCausalFrom_iff_reverseTimeOrientation τ_or (y (φ k)) _).mp
          (isFutureInextendible_timelikeFlow_neg τ_or g_R hcomp (y (φ k))))
      rw [← isFutureInextendibleLipCausalFrom_iff_reverseTimeOrientation] at hconcat
      obtain ⟨t, _, ht_S⟩ := (mem_pastCauchyDev_iff _ _ _).mp hk_past _ hconcat
      rcases le_or_gt t s₀ with hle | hgt
      · rw [ite_eq_left_iff.mpr fun hn ↦ (hn (by linarith)).elim] at ht_S
        exact hη_avoid (φ k) (s₀ - t) (sub_nonneg.mpr hle) ht_S
      · rw [ite_eq_right_iff.mpr fun hn ↦ (by linarith : False).elim] at ht_S
        have hlt_q :
            Lorentzian.ChronoLt τ_or q (timelikeFlow τ_or g_R (-(t - (s₀ - 0))) (y (φ k))) :=
          (hy_lt (φ k)).trans (by
            simpa only [timelikeFlow_zero] using chronoLt_timelikeFlow_of_lt τ_or g_R hcomp
              (neg_lt_zero.mpr (by linarith : 0 < t - (s₀ - 0))) (y (φ k)))
        exact (disjoint_futureCauchyDev_chronoPastSet_of_isAcausal hg
          hS_ac.isAcausal).notMem_of_mem_left hq_dev
            ((Lorentzian.mem_chronoPastSet_iff τ_or S q).mpr ⟨_, ht_S, hlt_q⟩)

private theorem not_mem_chronoPastSet_of_mem_closure_futureCauchyDev
    {τ_or : TimeOrientation g} {S : Set X} (hS_cl : IsClosed S) (hS_ac : IsAcausal τ_or S)
    {q : X} (hq_cl : q ∈ closure (futureCauchyDev τ_or S)) :
    q ∉ Lorentzian.chronoPastSet τ_or S := fun hq_past ↦ by
  have hq_cl_S : q ∈ closure S := closure_futureCauchyDev_inter_closure_chronoPastSet_subset
    hS_ac ⟨hq_cl, subset_closure hq_past⟩
  rw [hS_cl.closure_eq] at hq_cl_S
  exact (disjoint_self_chronoPastSet_of_isAcausal hS_ac).notMem_of_mem_left hq_cl_S hq_past

/-- Whenever an acausal hypersurface `S` has empty future Cauchy horizon (`H⁺(S) = ∅`),
its future domain of dependence `D⁺(S)` is closed. -/
theorem isClosed_futureCauchyDev_of_futureCauchyHorizon_eq_empty (hg : IsLorentzianMetric n g)
    {τ_or : TimeOrientation g} {S : Set X} (hS_ac : IsAcausalHypersurface τ_or S)
    (hH : futureCauchyHorizon τ_or S = ∅) :
    IsClosed (futureCauchyDev τ_or S) := by
  have hS_cl : IsClosed S := isClosed_of_futureCauchyHorizon_eq_empty hS_ac.isAcausal hH
  rw [← closure_subset_iff_isClosed]; intro q hq_cl
  have hq_past_dev : q ∈ Lorentzian.chronoPastSet τ_or (futureCauchyDev τ_or S) := by
    by_contra hnot
    have hmem : q ∈ futureCauchyHorizon τ_or S :=
      (mem_futureCauchyHorizon_iff τ_or S q).mpr ⟨hq_cl, hnot⟩
    rw [hH] at hmem; exact hmem
  obtain ⟨p, hp_dev, hqp⟩ := (Lorentzian.mem_chronoPastSet_iff τ_or _ q).mp hq_past_dev
  exact mem_futureCauchyDev_of_lipCausalLe_not_mem_chronoPastSet hg hS_ac hp_dev hqp.lipCausalLe
    (not_mem_chronoPastSet_of_mem_closure_futureCauchyDev hS_cl hS_ac.isAcausal hq_cl)

/-- For any closed acausal hypersurface `S`, `H⁺(S) = closure (D⁺(S)) \ D⁺(S)`. -/
theorem futureCauchyHorizon_eq_closure_diff_of_isClosed (hg : IsLorentzianMetric n g)
    {τ_or : TimeOrientation g} {S : Set X} (hS_cl : IsClosed S)
    (hS_ac : IsAcausalHypersurface τ_or S) :
    futureCauchyHorizon τ_or S = closure (futureCauchyDev τ_or S) \ futureCauchyDev τ_or S := by
  ext q
  simp only [mem_futureCauchyHorizon_iff, Set.mem_sdiff, and_congr_right_iff]
  intro hq_cl; constructor
  · intro hnot hdev
    exact (disjoint_futureCauchyDev_futureCauchyHorizon_of_isClosed hg hS_cl
      hS_ac).notMem_of_mem_left hdev ((mem_futureCauchyHorizon_iff τ_or S q).mpr ⟨hq_cl, hnot⟩)
  · intro hnot_dev hpast_dev
    obtain ⟨p, hp_dev, hqp⟩ := (Lorentzian.mem_chronoPastSet_iff τ_or _ q).mp hpast_dev
    exact hnot_dev (mem_futureCauchyDev_of_lipCausalLe_not_mem_chronoPastSet hg hS_ac hp_dev
      hqp.lipCausalLe
      (not_mem_chronoPastSet_of_mem_closure_futureCauchyDev hS_cl hS_ac.isAcausal hq_cl))

private theorem futureCauchyDev_diff_subset_interior (hg : IsLorentzianMetric n g)
    {τ_or : TimeOrientation g} {S : Set X} (hS_cl : IsClosed S)
    (hS_ac : IsAcausalHypersurface τ_or S) :
    futureCauchyDev τ_or S \ S ⊆ interior (futureCauchyDev τ_or S) := by
  intro q ⟨hq_dev, hq_notS⟩
  rw [interior_futureCauchyDev_of_isClosed hg hS_cl hS_ac]
  have hq_past : q ∈ Lorentzian.chronoPastSet τ_or (futureCauchyDev τ_or S) := by
    by_contra hnot
    exact (disjoint_futureCauchyDev_futureCauchyHorizon_of_isClosed hg hS_cl
      hS_ac).notMem_of_mem_left hq_dev
      ((mem_futureCauchyHorizon_iff τ_or S q).mpr ⟨subset_closure hq_dev, hnot⟩)
  obtain ⟨g_R, -, hcomp⟩ := exists_complete_contMDiffRiemannianMetric (I := I) (M := X)
  obtain ⟨t, ht_nn, ht_S⟩ := exists_timelikeFlow_mem_of_mem_closure_futureCauchyDev hS_cl
    hS_ac.isAcausal g_R hcomp (subset_closure hq_dev)
  have ht_pos : 0 < t := ht_nn.eq_or_lt.elim (fun h0 ↦
    (hq_notS (by simpa only [← h0, timelikeFlow_zero] using ht_S)).elim) id
  have hq_fut : q ∈ Lorentzian.chronoFutureSet τ_or S := by
    refine (Lorentzian.mem_chronoFutureSet_iff τ_or S q).mpr ⟨timelikeFlow τ_or g_R t q, ht_S, ?_⟩
    simpa only [timelikeFlow_zero] using chronoLt_timelikeFlow_of_lt τ_or g_R hcomp ht_pos q
  exact ⟨hq_fut, hq_past⟩

/-- The two-sided domain of dependence `D(S)` of any closed acausal hypersurface `S` is open. -/
theorem isOpen_cauchyDev_of_isClosed (hg : IsLorentzianMetric n g)
    {τ_or : TimeOrientation g} {S : Set X} (hS_cl : IsClosed S)
    (hS_ac : IsAcausalHypersurface τ_or S) :
    IsOpen (cauchyDev τ_or S) := by
  rw [← interior_eq_iff_isOpen]
  refine Subset.antisymm interior_subset fun q hq ↦ ?_
  by_cases hqS : q ∈ S
  · exact subset_interior_cauchyDev_of_isClosed hg hS_cl hS_ac hqS
  rw [cauchyDev_def]
  rcases (mem_cauchyDev_iff τ_or S q).mp hq with hq_fut | hq_past
  · exact interior_mono subset_union_left
      (futureCauchyDev_diff_subset_interior hg hS_cl hS_ac ⟨hq_fut, hqS⟩)
  · have hS_ac_rev : IsAcausalHypersurface (Lorentzian.reverseTimeOrientation τ_or) S :=
      (isAcausalHypersurface_reverseTimeOrientation_iff τ_or S).mpr hS_ac
    have hq_rev : q ∈ futureCauchyDev (Lorentzian.reverseTimeOrientation τ_or) S := by
      simpa only [futureCauchyDev_reverseTimeOrientation] using hq_past
    have hsub := futureCauchyDev_diff_subset_interior hg hS_cl hS_ac_rev ⟨hq_rev, hqS⟩
    rw [futureCauchyDev_reverseTimeOrientation] at hsub
    exact interior_mono subset_union_right hsub

/-! ### 3. Compactness of `J⁻(p) ∩ D⁺(S)` and `J⁻(p) ∩ S`, and `D⁺(S) = J⁺(S)` -/

/-- For a closed acausal hypersurface `S` and any `p ∈ D⁺(S)`, `J⁻(p) ∩ D⁺(S)` is compact. -/
theorem isCompact_lipCausalPast_inter_futureCauchyDev_of_mem (hg : IsLorentzianMetric n g)
    {τ_or : TimeOrientation g} {S : Set X} (hS_cl : IsClosed S)
    (hS_ac : IsAcausalHypersurface τ_or S) {p : X} (hp : p ∈ futureCauchyDev τ_or S) :
    IsCompact (lipCausalPast τ_or p ∩ futureCauchyDev τ_or S) := by
  by_cases hpS : p ∈ S
  · have heq : lipCausalPast τ_or p ∩ futureCauchyDev τ_or S = {p} := by
      refine Subset.antisymm (fun w ⟨hw_past, hw_dev⟩ ↦ ?_)
        (singleton_subset_iff.mpr ⟨mem_lipCausalPast_self τ_or p, hp⟩)
      obtain ⟨g_R, -, hcomp⟩ := exists_complete_contMDiffRiemannianMetric (I := I) (M := X)
      have hflow := isPastInextendible_timelikeFlow τ_or g_R hcomp w
      obtain ⟨s, hs_nn, hs_S⟩ := (mem_futureCauchyDev_iff _ _ _).mp hw_dev _ hflow
      have hw_le : LipCausalLe τ_or w p := (mem_lipCausalPast_iff _ _ _).mp hw_past
      rcases hs_nn.eq_or_lt with rfl | hs_pos
      · exact mem_singleton_iff.mpr (hS_ac.isAcausal.eq_of_lipCausalLe
          (by simpa only [timelikeFlow_zero] using hs_S) hpS hw_le)
      · have hlt_w : Lorentzian.ChronoLt τ_or (timelikeFlow τ_or g_R s w) w := by
          simpa only [timelikeFlow_zero] using chronoLt_timelikeFlow_of_lt τ_or g_R hcomp hs_pos w
        obtain ⟨γ, a, b, hγ, ha, hb⟩ :=
          (Lorentzian.chronoLt_iff _ _ _).mp (Manifold.ChronoLt.trans_lipCausalLe hg hlt_w hw_le)
        exact ((isAcausal_iff _ _).mp hS_ac.isAcausal γ a b hγ.isLipFutureCausalCurveOn
          (ha ▸ hs_S) (hb ▸ hpS)).elim
    rw [heq]; exact isCompact_singleton
  obtain ⟨g_R, -, hcomp⟩ := exists_complete_contMDiffRiemannianMetric (I := I) (M := X)
  let _ : MetricSpace (WithMetric g_R) := MetricSpace.ofRiemannianMetric I (WithMetric g_R)
  have hK_w : IsSeqCompact
      (WithMetric.toWithMetric g_R '' (lipCausalPast τ_or p ∩ futureCauchyDev τ_or S)) := by
    intro y_seq hy_seq
    let w : ℕ → X := fun k ↦ (y_seq k).ofWithMetric
    have hw_mem : ∀ k, w k ∈ lipCausalPast τ_or p ∩ futureCauchyDev τ_or S := fun k ↦ by
      obtain ⟨z, hz, hzy⟩ := hy_seq k; simpa only [w, ← hzy] using hz
    obtain ⟨β_seq, L_seq, β, φ, hL_nn, hβ0, hβL, hβ_le, -, -, hφ, hβ_inext, hβ_lip, hunif⟩ :=
      exists_unitSpeed_pastCausal_seq_limit hg τ_or g_R hcomp p
        (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ p) atTop (𝓝 p))
        fun k ↦ (mem_lipCausalPast_iff _ _ _).mp (hw_mem k).1
    obtain ⟨s₀, hs₀_nn, hs₀_S⟩ := (mem_futureCauchyDev_iff _ _ _).mp hp β hβ_inext
    have hs₀_pos : 0 < s₀ := hs₀_nn.eq_or_lt.elim (fun h0 ↦
      (hpS (by rw [← hβ_inext.zero_eq, h0]; exact hs₀_S)).elim) id
    obtain ⟨U₁, c₁, hU₁_nhds, hU₁_src, hc₁, hcone⟩ := exists_nhds_chart_cone_bounds hg
      (Lorentzian.reverseTimeOrientation τ_or) g_R (β s₀) one_pos
    obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.mem_nhdsWithin_iff.mp
      ((hβ_inext.continuousOn s₀ hs₀_nn).preimage_mem_nhdsWithin hU₁_nhds)
    have hδ_maps : MapsTo β (Icc s₀ (s₀ + δ / 2)) U₁ := fun t ht ↦ hδ_sub ⟨by
      rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.1)]
      linarith [ht.2, hδ_pos], hs₀_nn.trans ht.1⟩
    have hβ_ne : β (s₀ + δ / 2) ≠ β s₀ :=
      chart_time_pos_of_isLipPastCausalCurveOn hg τ_or g_R hc₁ hU₁_src
        (fun y hy v hv ↦ (hcone y hy v hv).1)
        (hβ_inext.isLipPastCausalCurveOn hs₀_nn (by linarith)) hδ_maps
    set s₁ : ℝ := s₀ + δ / 2; have hs₁_pos : 0 < s₁ := by positivity
    have hs₀_le : s₀ ≤ s₁ := by dsimp only [s₁]; linarith
    have hs₁_notS : β s₁ ∉ S := fun hmem ↦
      hβ_ne (hS_ac.isAcausal.eq_of_lipCausalLe hmem hs₀_S (hβ_inext.lipCausalLe hs₀_nn hs₀_le))
    have hs₁_past : β s₁ ∈ Lorentzian.chronoPastSet τ_or S :=
      lipCausalPastSet_diff_subset_chronoPastSet hg hS_ac
        ⟨(mem_lipCausalPastSet_iff τ_or S _).mpr
          ⟨β s₀, hs₀_S, hβ_inext.lipCausalLe hs₀_nn hs₀_le⟩, hs₁_notS⟩
    have hβk_tend : Tendsto (fun k ↦ β_seq (φ k) s₁) atTop (𝓝 (β s₁)) :=
      (WithMetric.continuous_ofWithMetric.tendsto _).comp
        ((hunif s₁ hs₁_pos).tendsto_at (right_mem_Icc.mpr hs₁_pos.le))
    obtain ⟨K, hK⟩ := eventually_atTop.mp
      (hβk_tend ((Lorentzian.isOpen_chronoPastSet τ_or S).mem_nhds hs₁_past))
    have hL_bd : ∀ k ≥ K, L_seq (φ k) < s₁ := fun k hk ↦ by
      by_contra! hs₁_le
      have hle := hβ_le (φ k) s₁ hs₁_pos.le hs₁_le
      obtain ⟨s', hs', hlt⟩ := (Lorentzian.mem_chronoPastSet_iff τ_or S _).mp (hK k hk)
      have hwk_past : w (φ k) ∈ Lorentzian.chronoPastSet τ_or S :=
        (Lorentzian.mem_chronoPastSet_iff τ_or S _).mpr
          ⟨s', hs', Manifold.LipCausalLe.trans_chronoLt hg hle hlt⟩
      exact (disjoint_futureCauchyDev_chronoPastSet_of_isAcausal hg
        hS_ac.isAcausal).notMem_of_mem_left (hw_mem (φ k)).2 hwk_past
    obtain ⟨L_star, ψ, hL_star_mem, hψ, -, hw_tend_w0⟩ :=
      exists_subseq_eval_tendsto g_R hs₁_pos hL_nn hL_bd hβ_lip (hunif s₁ hs₁_pos)
    let ρ : ℕ → ℕ := φ ∘ ψ
    have hw_tend_w : Tendsto (fun k ↦ WithMetric.toWithMetric g_R (w (ρ k))) atTop
        (𝓝 (WithMetric.toWithMetric g_R (β L_star))) :=
      hw_tend_w0.congr fun k ↦ congrArg _ (hβL (ρ k))
    have hw_tend : Tendsto (fun k ↦ w (ρ k)) atTop (𝓝 (β L_star)) := by
      simpa only [Function.comp_def, WithMetric.ofWithMetric_toWithMetric] using
        (WithMetric.continuous_ofWithMetric.tendsto _).comp hw_tend_w
    have hβL_past : β L_star ∈ lipCausalPast τ_or p :=
      (mem_lipCausalPast_iff _ _ _).mpr <| by
        simpa only [hβ_inext.zero_eq] using hβ_inext.lipCausalLe le_rfl hL_star_mem.1
    have hβL_cl : β L_star ∈ closure (futureCauchyDev τ_or S) :=
      mem_closure_of_tendsto hw_tend (Eventually.of_forall fun k ↦ (hw_mem (ρ k)).2)
    have hβL_dev : β L_star ∈ futureCauchyDev τ_or S :=
      mem_futureCauchyDev_of_lipCausalLe_not_mem_chronoPastSet hg hS_ac hp
        ((mem_lipCausalPast_iff _ _ _).mp hβL_past)
        (not_mem_chronoPastSet_of_mem_closure_futureCauchyDev hS_cl hS_ac.isAcausal hβL_cl)
    refine ⟨WithMetric.toWithMetric g_R (β L_star),
      mem_image_of_mem _ ⟨hβL_past, hβL_dev⟩, ρ, hφ.comp hψ, ?_⟩
    exact hw_tend_w.congr fun k ↦ by simp [w]
  have himg := hK_w.isCompact.image (WithMetric.continuous_ofWithMetric (g := g_R))
  simpa only [image_image, WithMetric.ofWithMetric_toWithMetric, image_id'] using himg

/-- For a closed acausal hypersurface `S` and any `p ∈ D⁺(S)`, `J⁻(p) ∩ S` is compact. -/
theorem isCompact_lipCausalPast_inter_of_mem_futureCauchyDev (hg : IsLorentzianMetric n g)
    {τ_or : TimeOrientation g} {S : Set X} (hS_cl : IsClosed S)
    (hS_ac : IsAcausalHypersurface τ_or S) {p : X} (hp : p ∈ futureCauchyDev τ_or S) :
    IsCompact (lipCausalPast τ_or p ∩ S) := by
  have heq : lipCausalPast τ_or p ∩ S = (lipCausalPast τ_or p ∩ futureCauchyDev τ_or S) ∩ S := by
    ext x; simp only [mem_inter_iff]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨⟨h1, subset_futureCauchyDev τ_or S h2⟩, h2⟩,
      fun ⟨⟨h1, _⟩, h2⟩ ↦ ⟨h1, h2⟩⟩
  rw [heq]
  exact (isCompact_lipCausalPast_inter_futureCauchyDev_of_mem hg hS_cl hS_ac hp).inter_right hS_cl

/-- For any future Cauchy hypersurface `S`, its future domain of dependence equals its causal
future (`D⁺(S) = J⁺(S)`). -/
theorem futureCauchyDev_eq_lipCausalFutureSet_of_isFutureCauchy (hg : IsLorentzianMetric n g)
    {τ_or : TimeOrientation g} {S : Set X} (hS : IsFutureCauchy τ_or S) :
    futureCauchyDev τ_or S = lipCausalFutureSet τ_or S := by
  refine Subset.antisymm (fun p hp ↦ ?_) (fun p hp ↦ ?_)
  · obtain ⟨g_R, -, hcomp⟩ := exists_complete_contMDiffRiemannianMetric (I := I) (M := X)
    have hflow := isPastInextendible_timelikeFlow τ_or g_R hcomp p
    obtain ⟨s, hs_nn, hs_S⟩ := (mem_futureCauchyDev_iff _ _ _).mp hp _ hflow
    exact (mem_lipCausalFutureSet_iff τ_or S p).mpr ⟨timelikeFlow τ_or g_R s p, hs_S,
      (by simpa only [timelikeFlow_zero] using hflow.lipCausalLe le_rfl hs_nn)⟩
  · obtain ⟨x, hxS, hxp⟩ := (mem_lipCausalFutureSet_iff τ_or S p).mp hp
    rcases (lipCausalLe_iff τ_or x p).mp hxp with rfl | ⟨γ, a, b, hγ, ha, hb⟩
    · exact subset_futureCauchyDev τ_or S hxS
    have hS_cl : IsClosed S := isClosed_of_futureCauchyHorizon_eq_empty
      hS.isAcausalHypersurface.isAcausal hS.futureCauchyHorizon_eq_empty
    have hD_cl : IsClosed (futureCauchyDev τ_or S) :=
      isClosed_futureCauchyDev_of_futureCauchyHorizon_eq_empty hg
        hS.isAcausalHypersurface hS.futureCauchyHorizon_eq_empty
    have hcont : Continuous (fun t : Icc a b ↦ γ t.val) :=
      continuousOn_iff_continuous_domRestrict.mp hγ.continuousOn
    let A : Set (Icc a b) := {t | γ t.val ∈ futureCauchyDev τ_or S}
    have hA_cl : IsClosed A := hD_cl.preimage hcont
    have hA_op : IsOpen A := by
      rw [isOpen_iff_mem_nhds]; intro t₀ ht₀
      rcases (t₀.property.1).eq_or_lt with hta | hta
      · have hU_mem : γ t₀.val ∈ interior (cauchyDev τ_or S) :=
          subset_interior_cauchyDev_of_isClosed hg hS_cl hS.isAcausalHypersurface
            (by rw [← hta, ha]; exact hxS)
        refine Filter.mem_of_superset
          (hcont.continuousAt.preimage_mem_nhds (isOpen_interior.mem_nhds hU_mem)) ?_
        intro t ht
        rcases (t.property.1).eq_or_lt with ht_a | ht_gt
        · exact subset_futureCauchyDev τ_or S (by rw [← ht_a, ha]; exact hxS)
        · refine ((mem_cauchyDev_iff τ_or S _).mp (interior_subset ht)).resolve_right
            fun ht_past ↦ ?_
          obtain ⟨g_R, -, hcomp⟩ := exists_complete_contMDiffRiemannianMetric (I := I) (M := X)
          obtain ⟨s, hs_nn, hs_S⟩ := (mem_pastCauchyDev_iff _ _ _).mp ht_past _
            (isFutureInextendible_timelikeFlow_neg τ_or g_R hcomp (γ t.val))
          have hle_xt : LipCausalLe τ_or x (γ t.val) := (lipCausalLe_iff τ_or _ _).mpr
            (Or.inr ⟨γ, a, t.val, hγ.mono le_rfl ht_gt t.property.2, ha, rfl⟩)
          rcases hs_nn.eq_or_lt with rfl | hs_pos
          · exact (isAcausal_iff _ _).mp hS.isAcausalHypersurface.isAcausal γ a t.val
              (hγ.mono le_rfl ht_gt t.property.2) (ha ▸ hxS)
              (by simpa only [neg_zero, timelikeFlow_zero] using hs_S)
          · have hlt2 : Lorentzian.ChronoLt τ_or (γ t.val) (timelikeFlow τ_or g_R (-s) (γ t.val)) :=
              by simpa only [timelikeFlow_zero] using
                chronoLt_timelikeFlow_of_lt τ_or g_R hcomp (neg_lt_zero.mpr hs_pos) (γ t.val)
            obtain ⟨δ, u, v, hδ, hu, hv⟩ := (Lorentzian.chronoLt_iff _ _ _).mp
              (Manifold.LipCausalLe.trans_chronoLt hg hle_xt hlt2)
            exact (isAcausal_iff _ _).mp hS.isAcausalHypersurface.isAcausal δ u v
              hδ.isLipFutureCausalCurveOn (hu ▸ hxS) (hv ▸ hs_S)
      · have ht₀_notS : γ t₀.val ∉ S := fun hmem ↦ (isAcausal_iff _ _).mp
          hS.isAcausalHypersurface.isAcausal γ a t₀.val (hγ.mono le_rfl hta t₀.property.2)
              (ha ▸ hxS) hmem
        have hmem_int : γ t₀.val ∈ interior (futureCauchyDev τ_or S) :=
          futureCauchyDev_diff_subset_interior hg hS_cl hS.isAcausalHypersurface ⟨ht₀, ht₀_notS⟩
        exact Filter.mem_of_superset
          (hcont.continuousAt.preimage_mem_nhds (isOpen_interior.mem_nhds hmem_int))
          fun _ ht ↦ interior_subset (s := futureCauchyDev τ_or S) ht
    have : PreconnectedSpace (Icc a b) := Subtype.preconnectedSpace isPreconnected_Icc
    rcases isClopen_iff.mp ⟨hA_cl, hA_op⟩ with hE | hU
    · have ha_mem : (⟨a, left_mem_Icc.mpr hγ.lt.le⟩ : Icc a b) ∈ A :=
        subset_futureCauchyDev τ_or S (ha ▸ hxS)
      rw [hE] at ha_mem; exact ha_mem.elim
    · have hb_mem : (⟨b, right_mem_Icc.mpr hγ.lt.le⟩ : Icc a b) ∈ A := by rw [hU]; trivial
      simpa only [A, mem_ofPred_eq, hb] using hb_mem

/-- **Penrose Proposition 5.20**: if `S` is a future Cauchy hypersurface and `p ∈ J⁺(S)`, then
`J⁻(p) ∩ S` is compact. -/
theorem isCompact_lipCausalPast_inter_of_isFutureCauchy (hg : IsLorentzianMetric n g)
    {τ_or : TimeOrientation g} {S : Set X} (hS : IsFutureCauchy τ_or S)
    {p : X} (hp : p ∈ lipCausalFutureSet τ_or S) :
    IsCompact (lipCausalPast τ_or p ∩ S) := by
  rw [← futureCauchyDev_eq_lipCausalFutureSet_of_isFutureCauchy hg hS] at hp
  exact isCompact_lipCausalPast_inter_of_mem_futureCauchyDev hg
    (isClosed_of_futureCauchyHorizon_eq_empty hS.isAcausalHypersurface.isAcausal
      hS.futureCauchyHorizon_eq_empty)
    hS.isAcausalHypersurface hp

/-! ### 4. Future Cauchy Level Sets, Causality Encoding, and Global Hyperbolicity -/

/-- If a level set `τ ⁻¹' {a}` (`a ∈ range τ`) of a time function `τ` is a future Cauchy
hypersurface, then its future domain of dependence equals the superlevel set `{x | a ≤ τ x}`. -/
theorem futureCauchyDev_levelSet_eq_of_isFutureCauchy (hg : IsLorentzianMetric n g)
    {τ_or : TimeOrientation g} {τ : X → ℝ} (hτ : IsTimeFunction τ_or τ)
    {a : ℝ} (ha : a ∈ range τ) (hS : IsFutureCauchy τ_or (τ ⁻¹' {a})) :
    futureCauchyDev τ_or (τ ⁻¹' {a}) = {x : X | a ≤ τ x} := by
  let S : Set X := τ ⁻¹' {a}
  refine Subset.antisymm (fun x hx ↦ ?_) (fun x hx ↦ ?_)
  · obtain ⟨g_R, -, hcomp⟩ := exists_complete_contMDiffRiemannianMetric (I := I) (M := X)
    have hflow := isPastInextendible_timelikeFlow τ_or g_R hcomp x
    obtain ⟨s, hs_nn, hs_S⟩ := (mem_futureCauchyDev_iff _ _ _).mp hx _ hflow
    have hle : LipCausalLe τ_or (timelikeFlow τ_or g_R s x) x := by
      simpa only [timelikeFlow_zero] using hflow.lipCausalLe le_rfl hs_nn
    have hτ_le := hτ.mono_of_lipCausalLe hle
    have hts : τ (timelikeFlow τ_or g_R s x) = a := hs_S
    rwa [hts] at hτ_le
  · rcases eq_or_lt_of_le (show a ≤ τ x from hx) with hax | hax
    · exact subset_futureCauchyDev τ_or S hax.symm
    let U : Set X := {y : X | a < τ y}
    have hU_open : IsOpen U := isOpen_Ioi.preimage hτ.continuous
    have := I.locallyPathConnectedSpace_of_chartedSpace X
    let C : Set X := connectedComponentIn U x
    have hC_open : IsOpen C := hU_open.connectedComponentIn
    have hxC : x ∈ C := mem_connectedComponentIn hax
    have hC_sub : C ⊆ U := connectedComponentIn_subset U x
    have hC_ne_univ : C ≠ univ := by
      obtain ⟨z, hz⟩ := ha; intro heq
      exact (show a < τ z from hC_sub (heq ▸ mem_univ z)).ne' hz
    have hfront : (frontier C).Nonempty := by
      by_contra hE
      rw [not_nonempty_iff_eq_empty, frontier_eq_closure_inter_closure] at hE
      have hC_cl : IsClosed C := by
        rw [← closure_subset_iff_isClosed]; intro w hwC; by_contra hw_notC
        have hw_mem : w ∈ closure C ∩ closure Cᶜ := ⟨hwC, subset_closure hw_notC⟩
        rw [hE] at hw_mem; exact hw_mem
      rcases isClopen_iff.mp ⟨hC_cl, hC_open⟩ with h0 | h1
      · rw [h0] at hxC; exact hxC
      · exact hC_ne_univ h1
    obtain ⟨r, hr_cl, hr_not_int⟩ := hfront
    have hr_not_C : r ∉ C := fun hmem ↦ hr_not_int (hC_open.interior_eq.symm ▸ hmem)
    have hr_ge : a ≤ τ r := (isClosed_Ici.preimage hτ.continuous).closure_subset_iff.mpr
      (fun y hy ↦ (hC_sub hy).le) hr_cl
    have hr_not_U : r ∉ U := fun hrU ↦ by
      obtain ⟨w, hw_Cr, hw_C⟩ := _root_.mem_closure_iff.mp hr_cl (connectedComponentIn U r)
        hU_open.connectedComponentIn (mem_connectedComponentIn hrU)
      have h1 : connectedComponentIn U r = connectedComponentIn U w :=
        connectedComponentIn_eq hw_Cr
      have h2 : connectedComponentIn U x = connectedComponentIn U w :=
        connectedComponentIn_eq hw_C
      have heq_C : connectedComponentIn U r = C := h1.trans h2.symm
      exact hr_not_C (heq_C ▸ mem_connectedComponentIn hrU)
    have hr_S : r ∈ S := le_antisymm (not_lt.mp hr_not_U) hr_ge
    have hS_cl : IsClosed S := isClosed_singleton.preimage hτ.continuous
    have hr_int : r ∈ interior (cauchyDev τ_or S) :=
      subset_interior_cauchyDev_of_isClosed hg hS_cl hS.isAcausalHypersurface hr_S
    obtain ⟨y, hy_int, hyC⟩ :=
      _root_.mem_closure_iff.mp hr_cl (interior (cauchyDev τ_or S)) isOpen_interior hr_int
    have hy_fut : y ∈ futureCauchyDev τ_or S := by
      refine ((mem_cauchyDev_iff τ_or S _).mp (interior_subset hy_int)).resolve_right
        fun hy_past ↦ ?_
      obtain ⟨g_R, -, hcomp⟩ := exists_complete_contMDiffRiemannianMetric (I := I) (M := X)
      have hflow := isFutureInextendible_timelikeFlow_neg τ_or g_R hcomp y
      obtain ⟨s, hs_nn, hs_S⟩ := (mem_pastCauchyDev_iff _ _ _).mp hy_past _ hflow
      have hle : LipCausalLe τ_or y (timelikeFlow τ_or g_R (-s) y) := by
        simpa only [neg_zero, timelikeFlow_zero] using hflow.lipCausalLe le_rfl hs_nn
      have hτ_le := hτ.mono_of_lipCausalLe hle
      have hya : a < τ y := hC_sub hyC
      have hts : τ (timelikeFlow τ_or g_R (-s) y) = a := hs_S
      linarith
    have hD_cl : IsClosed (futureCauchyDev τ_or S) :=
      isClosed_futureCauchyDev_of_futureCauchyHorizon_eq_empty hg
        hS.isAcausalHypersurface hS.futureCauchyHorizon_eq_empty
    let A : Set C := {z | z.val ∈ futureCauchyDev τ_or S}
    have hA_cl : IsClosed A := hD_cl.preimage continuous_subtypeVal
    have hA_op : IsOpen A := by
      rw [isOpen_iff_mem_nhds]; intro z hz
      have hz_notS : z.val ∉ S := fun hzS ↦ (show a < τ z.val from hC_sub z.property).ne' hzS
      have hz_int : z.val ∈ interior (futureCauchyDev τ_or S) :=
        futureCauchyDev_diff_subset_interior hg hS_cl hS.isAcausalHypersurface ⟨hz, hz_notS⟩
      exact Filter.mem_of_superset
        (continuous_subtypeVal.continuousAt.preimage_mem_nhds (isOpen_interior.mem_nhds hz_int))
        fun _ hw ↦ interior_subset (s := futureCauchyDev τ_or S) hw
    have : PreconnectedSpace C := Subtype.preconnectedSpace isPreconnected_connectedComponentIn
    rcases isClopen_iff.mp ⟨hA_cl, hA_op⟩ with hE | hU
    · have hyA : (⟨y, hyC⟩ : C) ∈ A := hy_fut
      rw [hE] at hyA; exact hyA.elim
    · have hxA : (⟨x, hxC⟩ : C) ∈ A := by rw [hU]; trivial
      exact hxA

/-- **Burtscher--García-Heveling (`[BuGH, Rem. 3.6]`)**: if `τ` is a locally anti-Lipschitz time
function every level set `τ ⁻¹' {a}` (`a ∈ range τ`) of which is a future Cauchy hypersurface,
then `τ` globally encodes causality. -/
theorem encodesCausality_of_forall_isFutureCauchy (hg : IsLorentzianMetric n g)
    {τ_or : TimeOrientation g}
    {h : ContMDiffRiemannianMetric I ∞ E (fun x : X ↦ TangentSpace I x)}
    {τ : X → ℝ} (hτ : IsLocallyAntiLipschitzTimeFunction τ_or h τ)
    (hS : ∀ a ∈ range τ, IsFutureCauchy τ_or (τ ⁻¹' {a})) :
    EncodesCausality τ_or τ := by
  refine encodesCausality_of_forall_pastInextendible_meets_levelSet hg hτ fun a ha q hqa η hη ↦ ?_
  have hq_dev : q ∈ futureCauchyDev τ_or (τ ⁻¹' {a}) := by
    rw [futureCauchyDev_levelSet_eq_of_isFutureCauchy hg hτ.isTimeFunction ha (hS a ha)]
    exact hqa
  exact (mem_futureCauchyDev_iff _ _ _).mp hq_dev η hη

/-- Any Lorentzian spacetime admitting a time function whose level sets `τ ⁻¹' {a}`
(`a ∈ range τ`) are all future Cauchy hypersurfaces is Lipschitz globally hyperbolic. -/
theorem isLipGloballyHyperbolic_of_forall_isFutureCauchy (hg : IsLorentzianMetric n g)
    {τ_or : TimeOrientation g} {τ : X → ℝ} (hτ : IsTimeFunction τ_or τ)
    (hS : ∀ a ∈ range τ, IsFutureCauchy τ_or (τ ⁻¹' {a})) :
    IsLipGloballyHyperbolic n g τ_or := by
  rw [isLipGloballyHyperbolic_iff]
  refine ⟨hg, isLipCausalSpacetime_of_isTimeFunction hτ, fun p q ↦ ?_⟩
  by_cases hpq : LipCausalLe τ_or p q
  · let a : ℝ := τ p; have ha : a ∈ range τ := mem_range_self p
    let S : Set X := τ ⁻¹' {a}; have hS_a : IsFutureCauchy τ_or S := hS a ha
    have hS_cl : IsClosed S := isClosed_singleton.preimage hτ.continuous
    have hq_dev : q ∈ futureCauchyDev τ_or S := by
      rw [futureCauchyDev_levelSet_eq_of_isFutureCauchy hg hτ ha hS_a]
      exact hτ.mono_of_lipCausalLe hpq
    have hK_cpct : IsCompact (lipCausalPast τ_or q ∩ futureCauchyDev τ_or S) :=
      isCompact_lipCausalPast_inter_futureCauchyDev_of_mem hg hS_cl hS_a.isAcausalHypersurface
        hq_dev
    have hsub_K : lipCausalSegment τ_or p q ⊆ lipCausalPast τ_or q ∩ futureCauchyDev τ_or S :=
      fun z hz ↦ by
        obtain ⟨hpz, hzq⟩ := (mem_lipCausalSegment_iff _ _ _ _).mp hz
        refine ⟨(mem_lipCausalPast_iff _ _ _).mpr hzq, ?_⟩
        rw [futureCauchyDev_levelSet_eq_of_isFutureCauchy hg hτ ha hS_a]
        exact hτ.mono_of_lipCausalLe hpz
    obtain ⟨g_R, -, hcomp⟩ := exists_complete_contMDiffRiemannianMetric (I := I) (M := X)
    let _ : MetricSpace (WithMetric g_R) := MetricSpace.ofRiemannianMetric I (WithMetric g_R)
    have hseg_w : IsSeqCompact
        (WithMetric.toWithMetric g_R '' lipCausalSegment τ_or p q) := by
      intro y_seq hy_seq
      let z : ℕ → X := fun k ↦ (y_seq k).ofWithMetric
      have hz_mem : ∀ k, z k ∈ lipCausalSegment τ_or p q := fun k ↦ by
        obtain ⟨u, hu, huy⟩ := hy_seq k; simpa only [z, ← huy] using hu
      have hz_w_K : ∀ k, WithMetric.toWithMetric g_R (z k) ∈
          WithMetric.toWithMetric g_R '' (lipCausalPast τ_or q ∩ futureCauchyDev τ_or S) :=
        fun k ↦ mem_image_of_mem _ (hsub_K (hz_mem k))
      obtain ⟨z_star_w, ⟨z_star, hz_star_K, hz_star_eq⟩, φ₀, hφ₀, hz_tend_w⟩ :=
        (hK_cpct.image WithMetric.continuous_toWithMetric).isSeqCompact hz_w_K
      have hz_tend : Tendsto (fun k ↦ z (φ₀ k)) atTop (𝓝 z_star) := by
        have hz_eq : z_star_w.ofWithMetric = z_star := by rw [← hz_star_eq]
        simpa only [Function.comp_def, WithMetric.ofWithMetric_toWithMetric, hz_eq] using
          (WithMetric.continuous_ofWithMetric.tendsto z_star_w).comp hz_tend_w
      obtain ⟨β_seq, L_seq, β, φ₁, hL_nn, -, hβL, hβ_le, -, -, hφ₁, hβ_inext, hβ_lip, hunif⟩ :=
        exists_unitSpeed_pastCausal_seq_limit hg τ_or g_R hcomp z_star hz_tend
          fun k ↦ ((mem_lipCausalSegment_iff _ _ _ _).mp (hz_mem (φ₀ k))).1
      obtain ⟨s₀, hs₀_nn, hs₀_S⟩ := (mem_futureCauchyDev_iff _ _ _).mp hz_star_K.2 β hβ_inext
      have hτ_s₀ : τ (β s₀) = a := hs₀_S
      have hτ_lt : τ (β (s₀ + 1)) < τ p := by
        have hrev_fc := (hβ_inext.isLipPastCausalCurveOn hs₀_nn (lt_add_one s₀)).reverse
        have hlt := hτ.strictMono_of_isLipFutureCausalCurveOn hrev_fc
          (left_mem_Icc.mpr (lt_add_one s₀).le) (right_mem_Icc.mpr (lt_add_one s₀).le)
          (lt_add_one s₀)
        dsimp only [Function.comp_apply] at hlt
        rwa [show s₀ + (s₀ + 1) - s₀ = s₀ + 1 by ring,
          show s₀ + (s₀ + 1) - (s₀ + 1) = s₀ by ring, hτ_s₀] at hlt
      have hβk_tend : Tendsto (fun k ↦ β_seq (φ₁ k) (s₀ + 1)) atTop (𝓝 (β (s₀ + 1))) :=
        (WithMetric.continuous_ofWithMetric.tendsto _).comp
          ((hunif (s₀ + 1) (by linarith)).tendsto_at (right_mem_Icc.mpr (by linarith)))
      obtain ⟨K, hK⟩ := eventually_atTop.mp
        (((hτ.continuous.tendsto _).comp hβk_tend) (Iio_mem_nhds hτ_lt))
      have hL_bd : ∀ k ≥ K, L_seq (φ₁ k) < s₀ + 1 := fun k hk ↦ by
        by_contra! hle
        exact (hτ.mono_of_lipCausalLe (hβ_le (φ₁ k) (s₀ + 1) (by linarith) hle)).not_gt (hK k hk)
      obtain ⟨L_star, ψ, hL_star_mem, hψ, -, hp_tend_w⟩ :=
        exists_subseq_eval_tendsto g_R (by linarith : 0 < s₀ + 1) hL_nn hL_bd hβ_lip
          (hunif (s₀ + 1) (by linarith))
      let ρ₁ : ℕ → ℕ := φ₁ ∘ ψ
      have hp_const : ∀ k, WithMetric.toWithMetric g_R (β_seq (ρ₁ k) (L_seq (ρ₁ k))) =
          WithMetric.toWithMetric g_R p := fun k ↦ congrArg _ (hβL (ρ₁ k))
      have hβL_eq_p : β L_star = p := WithMetric.toWithMetric_injective g_R <|
        tendsto_nhds_unique (hp_tend_w.congr fun k ↦ hp_const k) tendsto_const_nhds
      have hp_le_z : LipCausalLe τ_or p z_star := by
        simpa only [hβL_eq_p, hβ_inext.zero_eq] using hβ_inext.lipCausalLe le_rfl hL_star_mem.1
      refine ⟨z_star_w, hz_star_eq ▸ mem_image_of_mem _ ((mem_lipCausalSegment_iff _ _ _ _).mpr
        ⟨hp_le_z, (mem_lipCausalPast_iff _ _ _).mp hz_star_K.1⟩),
        φ₀ ∘ ρ₁, hφ₀.comp (hφ₁.comp hψ), ?_⟩
      exact (hz_tend_w.comp (hφ₁.comp hψ).tendsto_atTop).congr fun k ↦ by simp [z, ρ₁]
    have himg := hseg_w.isCompact.image (WithMetric.continuous_ofWithMetric (g := g_R))
    simpa only [image_image, WithMetric.ofWithMetric_toWithMetric, image_id'] using himg
  · have hE : lipCausalSegment τ_or p q = ∅ := eq_empty_of_forall_notMem fun _ hz ↦ by
      obtain ⟨hpz, hzq⟩ := (mem_lipCausalSegment_iff _ _ _ _).mp hz
      exact hpq (hpz.trans hzq)
    rw [hE]; exact isCompact_empty

/-! ### 5. Lipschitz Cauchy Surfaces: Characterization and Preconnectedness -/

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space X] [SecondCountableTopology X]
  [PreconnectedSpace X] in
private theorem isInextendibleLipFutureCausalCurve_neg_iff (τ_or : TimeOrientation g)
    (γ : ℝ → X) :
    IsInextendibleLipFutureCausalCurve (Lorentzian.reverseTimeOrientation τ_or) (fun t ↦ γ (-t)) ↔
      IsInextendibleLipFutureCausalCurve τ_or γ := by
  have hdir : ∀ (τ' : TimeOrientation g) (δ : ℝ → X), IsInextendibleLipFutureCausalCurve τ' δ →
      IsInextendibleLipFutureCausalCurve (Lorentzian.reverseTimeOrientation τ')
        (fun t ↦ δ (-t)) := by
    intro τ' δ hδ
    rw [isInextendibleLipFutureCausalCurve_iff] at hδ ⊢
    refine ⟨fun a b hab ↦ ?_, fun ⟨p, hp⟩ ↦ hδ.2.2 ⟨p, ?_⟩, fun ⟨q, hq⟩ ↦ hδ.2.1 ⟨q, ?_⟩⟩
    · have h2 := (hδ.1 (-b) (-a) (neg_lt_neg hab)).comp_sub_left 0
      rw [sub_neg_eq_add, zero_add, sub_neg_eq_add, zero_add] at h2
      exact (isLipPastCausalCurveOn_iff_reverseTimeOrientation _ _ _ _).mp
        (h2.congr fun t _ ↦ by dsimp only; rw [zero_sub])
    · simpa only [Function.comp_def, neg_neg] using hp.comp tendsto_neg_atBot_atTop
    · simpa only [Function.comp_def, neg_neg] using hq.comp tendsto_neg_atTop_atBot
  refine ⟨fun h ↦ ?_, hdir τ_or γ⟩
  have h1 := hdir (Lorentzian.reverseTimeOrientation τ_or) (fun t ↦ γ (-t)) h
  rw [Lorentzian.reverseTimeOrientation_involutive] at h1
  simpa only [neg_neg] using h1

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space X] [SecondCountableTopology X]
  [PreconnectedSpace X] in
private theorem isLipCauchySurface_reverseTimeOrientation_iff (τ_or : TimeOrientation g)
    (S : Set X) :
    IsLipCauchySurface (Lorentzian.reverseTimeOrientation τ_or) S ↔
      IsLipCauchySurface τ_or S := by
  have hdir : ∀ (τ' : TimeOrientation g),
      IsLipCauchySurface τ' S → IsLipCauchySurface (Lorentzian.reverseTimeOrientation τ') S := by
    intro τ' hS; rw [isLipCauchySurface_iff] at hS ⊢; intro γ hγ
    have hγ' : IsInextendibleLipFutureCausalCurve τ' (fun t ↦ γ (-t)) :=
      (isInextendibleLipFutureCausalCurve_neg_iff τ' (fun t ↦ γ (-t))).mp
        (by simpa only [neg_neg] using hγ)
    obtain ⟨t, ht, huniq⟩ := hS _ hγ'
    refine ⟨-t, by simpa only [neg_neg] using ht, fun s hs ↦ ?_⟩
    have hneg := huniq (-s) (by simpa only [neg_neg] using hs); linarith
  refine ⟨fun h ↦ ?_, hdir τ_or⟩
  have h1 := hdir (Lorentzian.reverseTimeOrientation τ_or) h
  rwa [Lorentzian.reverseTimeOrientation_involutive] at h1

omit [SecondCountableTopology X] in
private theorem exists_extend_isLipFutureCausalCurveOn {τ_or : TimeOrientation g}
    (g_R : ContMDiffRiemannianMetric I ∞ E (fun x : X ↦ TangentSpace I x))
    (hcomp :
      let _ : MetricSpace (WithMetric g_R) := MetricSpace.ofRiemannianMetric I (WithMetric g_R);
      CompleteSpace (WithMetric g_R))
    {γ : ℝ → X} {a b : ℝ} (hγ : IsLipFutureCausalCurveOn τ_or γ a b) :
    ∃ δ : ℝ → X, IsInextendibleLipFutureCausalCurve τ_or δ ∧
      (∀ t ∈ Icc a b, δ (t - a) = γ t) ∧
      (∀ t < 0, δ t = timelikeFlow τ_or g_R (-t) (γ a)) ∧
      (∀ t > b - a, δ t = timelikeFlow τ_or g_R (-(t - (b - a))) (γ b)) := by
  let L : ℝ := b - a; have hL : 0 < L := sub_pos.mpr hγ.lt
  let η : ℝ → X := fun s ↦ timelikeFlow τ_or g_R s (γ a)
  have hη : IsPastInextendibleLipCausalFrom τ_or (γ a) η :=
    isPastInextendible_timelikeFlow τ_or g_R hcomp (γ a)
  let γ_fut : ℝ → X := fun t ↦ if t ≤ L then γ (a + t) else timelikeFlow τ_or g_R (-(t - L)) (γ b)
  have hseg1 : IsLipFutureCausalCurveOn τ_or γ_fut 0 L := by
    have h1 : IsLipFutureCausalCurveOn τ_or (fun t ↦ γ (a + t)) 0 L := by
      have hc := hγ.comp_add_const (c := a); rw [sub_self] at hc
      exact hc.congr fun t _ ↦ by dsimp only; rw [add_comm]
    exact h1.congr fun t ht ↦ by simp only [γ_fut, ht.2, ↓reduceIte]
  have hseg2 : ∀ {c d : ℝ}, L ≤ c → c < d → IsLipFutureCausalCurveOn τ_or γ_fut c d := by
    intro c d hc hcd
    have h1 := (Lorentzian.IsFutureTimelikeCurve.isPiecewiseFutureTimelikeOn
      (isFutureTimelikeCurve_timelikeFlow_neg τ_or g_R hcomp (γ b))
      (sub_lt_sub_right hcd L)).isLipFutureCausalCurveOn.comp_add_const (c := -L)
    rw [sub_neg_eq_add, sub_add_cancel, sub_neg_eq_add, sub_add_cancel] at h1
    refine h1.congr fun t ht ↦ ?_
    rcases (hc.trans ht.1).eq_or_lt with heq | hlt
    · rw [← heq]
      simp only [γ_fut, le_rfl, ↓reduceIte, L, add_sub_cancel, add_neg_cancel, neg_zero,
        timelikeFlow_zero]
    · simp only [γ_fut, hlt.not_ge, ↓reduceIte, sub_eq_add_neg]
  have hγ_fut : IsFutureInextendibleLipCausalFrom τ_or (γ a) γ_fut := by
    rw [isFutureInextendibleLipCausalFrom_iff]
    refine ⟨by simp [γ_fut, hL.le], fun u v hu huv ↦ ?_, fun ⟨p, hp⟩ ↦ ?_⟩
    · rcases le_or_gt v L with hvL | hLv
      · exact hseg1.mono hu huv hvL
      · rcases le_or_gt L u with hLu | huL
        · exact hseg2 hLu huv
        · exact (hseg1.mono hu huL le_rfl).trans (hseg2 le_rfl hLv)
    · have hev : (fun s ↦ γ_fut (s + L)) =ᶠ[atTop] fun s ↦ timelikeFlow τ_or g_R (-s) (γ b) :=
        eventually_atTop.mpr ⟨1, fun s hs ↦ by
          simp only [γ_fut, show ¬ s + L ≤ L by linarith, ↓reduceIte, add_sub_cancel_right]⟩
      exact not_exists_tendsto_timelikeFlow_neg_atTop τ_or g_R hcomp (γ b)
        ⟨p, (hp.comp (tendsto_atTop_add_const_right atTop L tendsto_id)).congr' hev⟩
  let δ : ℝ → X := fun t ↦ if 0 ≤ t then γ_fut t else η (-t)
  refine ⟨δ, isInextendibleLipFutureCausalCurve_of_past_and_future hη hγ_fut, fun t ht ↦ ?_,
    fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · have ht2 : t - a ≤ L := sub_le_sub_right ht.2 a
    simp only [δ, sub_nonneg.mpr ht.1, ↓reduceIte, γ_fut, ht2, add_sub_cancel]
  · simp only [δ, ht.not_ge, ↓reduceIte, η]
  · simp only [δ, (hL.trans ht).le, ↓reduceIte, γ_fut, not_le.mpr ht, L]

/-- On a preconnected spacetime, a nonempty subset `S` is a Lipschitz Cauchy surface if and only
if it is both a future Cauchy hypersurface and a past Cauchy hypersurface. -/
theorem isLipCauchySurface_iff_isFutureCauchy_and_isPastCauchy (hg : IsLorentzianMetric n g)
    {τ_or : TimeOrientation g} {S : Set X} (hS_ne : S.Nonempty) :
    IsLipCauchySurface τ_or S ↔ IsFutureCauchy τ_or S ∧ IsPastCauchy τ_or S := by
  constructor
  · intro hS
    obtain ⟨g_R, -, hcomp⟩ := exists_complete_contMDiffRiemannianMetric (I := I) (M := X)
    have hS_ac : IsAcausal τ_or S := by
      rw [isAcausal_iff]; intro γ a b hγ ha hb
      obtain ⟨δ, hδ, hδ_eq, -, -⟩ := exists_extend_isLipFutureCausalCurveOn g_R hcomp hγ
      obtain ⟨_, _, huniq⟩ := (isLipCauchySurface_iff τ_or S).mp hS δ hδ
      have h0 : δ (a - a) ∈ S := by rw [hδ_eq a (left_mem_Icc.mpr hγ.lt.le)]; exact ha
      have hL : δ (b - a) ∈ S := by rw [hδ_eq b (right_mem_Icc.mpr hγ.lt.le)]; exact hb
      linarith [hγ.lt, (huniq (a - a) h0).trans (huniq (b - a) hL).symm]
    have hS_edge : Disjoint S (edgeSet τ_or S) := by
      rw [disjoint_left]; intro p hpS hp_edge
      obtain ⟨γ, a, b, hγ, ha, hb, hdisj⟩ :=
        ((mem_edgeSet_iff τ_or S p).mp hp_edge).2 univ univ_mem
      obtain ⟨δ, hδ, hδ_eq, hδ_neg, hδ_pos⟩ := exists_extend_isLipFutureCausalCurveOn g_R hcomp
        hγ.isFutureTimelikeCurveOn.isLipFutureCausalCurveOn
      obtain ⟨t, htS, -⟩ := (isLipCauchySurface_iff τ_or S).mp hS δ hδ
      by_cases ht0 : t < 0
      · rw [hδ_neg t ht0] at htS
        have hlt1 : Lorentzian.ChronoLt τ_or (timelikeFlow τ_or g_R (-t) (γ a)) (γ a) := by
          simpa only [timelikeFlow_zero] using
            chronoLt_timelikeFlow_of_lt τ_or g_R hcomp (neg_pos.mpr ht0) (γ a)
        have hlt2 : Lorentzian.ChronoLt τ_or (γ a) p :=
          (chronoLtIn_univ_iff τ_or (γ a) p).mp ((mem_chronoPastIn_iff τ_or univ p (γ a)).mp ha)
        obtain ⟨α, u, v, hα, hu, hv⟩ := (Lorentzian.chronoLt_iff _ _ _).mp (hlt1.trans hlt2)
        exact (isAcausal_iff _ _).mp hS_ac α u v hα.isLipFutureCausalCurveOn (hu ▸ htS) (hv ▸ hpS)
      · push Not at ht0
        by_cases htL : t ≤ b - a
        · have hmem : δ t = γ (t + a) := by
            simpa only [add_sub_cancel_right] using hδ_eq (t + a) ⟨by linarith, by linarith⟩
          rw [hmem] at htS
          exact hdisj.notMem_of_mem_left ⟨t + a, ⟨by linarith, by linarith⟩, rfl⟩ htS
        · push Not at htL; rw [hδ_pos t htL] at htS
          have hlt1 : Lorentzian.ChronoLt τ_or p (γ b) := (chronoLtIn_univ_iff τ_or p (γ b)).mp
            ((mem_chronoFutureIn_iff τ_or univ p (γ b)).mp hb)
          have hlt2 : Lorentzian.ChronoLt τ_or (γ b)
              (timelikeFlow τ_or g_R (-(t - (b - a))) (γ b)) := by
            simpa only [timelikeFlow_zero] using chronoLt_timelikeFlow_of_lt τ_or g_R hcomp
              (neg_lt_zero.mpr (sub_pos.mpr htL)) (γ b)
          obtain ⟨α, u, v, hα, hu, hv⟩ := (Lorentzian.chronoLt_iff _ _ _).mp (hlt1.trans hlt2)
          exact (isAcausal_iff _ _).mp hS_ac α u v hα.isLipFutureCausalCurveOn
            (hu ▸ hpS) (hv ▸ htS)
    have hS_hyp : IsAcausalHypersurface τ_or S :=
      (isAcausalHypersurface_iff τ_or S).mpr ⟨hS_ac, hS_edge⟩
    have hS_cl : IsClosed S := by
      rw [← closure_subset_iff_isClosed]; intro q hq_cl
      obtain ⟨t₀, ht₀, -⟩ := (isLipCauchySurface_iff τ_or S).mp hS _
        (isInextendibleLipFutureCausalCurve_timelikeFlow_neg τ_or g_R hcomp q)
      set s₀ : X := timelikeFlow τ_or g_R (-t₀) q
      rcases lt_trichotomy t₀ 0 with hlt | rfl | hgt
      · have hlt_q : Lorentzian.ChronoLt τ_or s₀ q := by
          simpa only [timelikeFlow_zero] using
            chronoLt_timelikeFlow_of_lt τ_or g_R hcomp (neg_pos.mpr hlt) q
        obtain ⟨s₁, hs₁_fut, hs₁_S⟩ := _root_.mem_closure_iff.mp hq_cl
          (Lorentzian.chronoFuture τ_or s₀) (Lorentzian.isOpen_chronoFuture_of_boundaryless τ_or s₀)
          ((Lorentzian.mem_chronoFuture_iff _ _ _).mpr hlt_q)
        obtain ⟨α, u, v, hα, hu, hv⟩ :=
          (Lorentzian.chronoLt_iff _ _ _).mp ((Lorentzian.mem_chronoFuture_iff _ _ _).mp hs₁_fut)
        exact ((isAcausal_iff _ _).mp hS_ac α u v hα.isLipFutureCausalCurveOn
          (hu ▸ ht₀) (hv ▸ hs₁_S)).elim
      · simpa only [s₀, neg_zero, timelikeFlow_zero] using ht₀
      · have hlt_q : Lorentzian.ChronoLt τ_or q s₀ := by
          simpa only [timelikeFlow_zero] using
            chronoLt_timelikeFlow_of_lt τ_or g_R hcomp (neg_lt_zero.mpr hgt) q
        obtain ⟨s₁, hs₁_past, hs₁_S⟩ := _root_.mem_closure_iff.mp hq_cl
          (Lorentzian.chronoPast τ_or s₀) (Lorentzian.isOpen_chronoPast_of_boundaryless τ_or s₀)
          ((Lorentzian.mem_chronoPast_iff _ _ _).mpr hlt_q)
        obtain ⟨α, u, v, hα, hu, hv⟩ :=
          (Lorentzian.chronoLt_iff _ _ _).mp ((Lorentzian.mem_chronoPast_iff _ _ _).mp hs₁_past)
        exact ((isAcausal_iff _ _).mp hS_ac α u v hα.isLipFutureCausalCurveOn
          (hu ▸ hs₁_S) (hv ▸ ht₀)).elim
    have hcauchy_univ : ∀ p : X, p ∈ cauchyDev τ_or S := fun p ↦ by
      by_contra hp_not
      have hp_fut : p ∉ futureCauchyDev τ_or S := fun h ↦
        hp_not ((mem_cauchyDev_iff _ _ _).mpr (Or.inl h))
      have hp_past : p ∉ pastCauchyDev τ_or S := fun h ↦
        hp_not ((mem_cauchyDev_iff _ _ _).mpr (Or.inr h))
      rw [mem_futureCauchyDev_iff] at hp_fut; rw [mem_pastCauchyDev_iff] at hp_past
      push Not at hp_fut hp_past
      obtain ⟨η, hη, hη_av⟩ := hp_fut; obtain ⟨γ, hγ, hγ_av⟩ := hp_past
      obtain ⟨t, htS, -⟩ := (isLipCauchySurface_iff τ_or S).mp hS _
        (isInextendibleLipFutureCausalCurve_of_past_and_future hη hγ)
      by_cases ht0 : 0 ≤ t
      · rw [ite_eq_left_iff.mpr fun hn ↦ (hn ht0).elim] at htS; exact hγ_av t ht0 htS
      · rw [ite_eq_right_iff.mpr fun hn ↦ (ht0 hn).elim] at htS
        exact hη_av (-t) (by linarith) htS
    have hH_fut : ∀ (τ' : TimeOrientation g), IsAcausalHypersurface τ' S → IsClosed S →
        (∀ p : X, p ∈ cauchyDev τ' S) → futureCauchyHorizon τ' S = ∅ :=
      fun τ' hτ'_ac hS'_cl hcov ↦ by
        rw [eq_empty_iff_forall_notMem]; intro q hq_hor
        obtain ⟨hq_cl, hq_not_past⟩ := (mem_futureCauchyHorizon_iff τ' S q).mp hq_hor
        obtain ⟨u, hu_nn, hu_S⟩ := exists_timelikeFlow_mem_of_mem_closure_futureCauchyDev hS'_cl
          hτ'_ac.isAcausal g_R hcomp hq_cl
        let y : X := timelikeFlow τ' g_R (-1) q
        have hqy : Lorentzian.ChronoLt τ' q y := by
          simpa only [timelikeFlow_zero] using
            chronoLt_timelikeFlow_of_lt τ' g_R hcomp (by norm_num : (-1 : ℝ) < 0) q
        have hy_past : y ∈ pastCauchyDev τ' S :=
          ((mem_cauchyDev_iff τ' S y).mp (hcov y)).resolve_left fun hy_dev ↦
            hq_not_past ((Lorentzian.mem_chronoPastSet_iff τ' _ q).mpr ⟨y, hy_dev, hqy⟩)
        obtain ⟨v, hv_nn, hv_S⟩ := (mem_pastCauchyDev_iff _ _ _).mp hy_past _
          (isFutureInextendible_timelikeFlow_neg τ' g_R hcomp y)
        have hle1 : LipCausalLe τ' (timelikeFlow τ' g_R u q) q := by
          simpa only [timelikeFlow_zero] using
            (isPastInextendible_timelikeFlow τ' g_R hcomp q).lipCausalLe le_rfl hu_nn
        have hle2 : LipCausalLe τ' y (timelikeFlow τ' g_R (-v) y) := by
          simpa only [neg_zero, timelikeFlow_zero] using
            (isFutureInextendible_timelikeFlow_neg τ' g_R hcomp y).lipCausalLe le_rfl hv_nn
        obtain ⟨α, a, b, hα, ha, hb⟩ := (Lorentzian.chronoLt_iff _ _ _).mp <|
          Manifold.ChronoLt.trans_lipCausalLe hg
            (Manifold.LipCausalLe.trans_chronoLt hg hle1 hqy) hle2
        exact (isAcausal_iff _ _).mp hτ'_ac.isAcausal α a b hα.isLipFutureCausalCurveOn
          (ha ▸ hu_S) (hb ▸ hv_S)
    refine ⟨(isFutureCauchy_iff _ _).mpr ⟨hS_hyp, hH_fut τ_or hS_hyp hS_cl hcauchy_univ⟩, ?_⟩
    rw [← isFutureCauchy_reverseTimeOrientation_iff]
    exact (isFutureCauchy_iff _ _).mpr
      ⟨(isAcausalHypersurface_reverseTimeOrientation_iff τ_or S).mpr hS_hyp,
        hH_fut (Lorentzian.reverseTimeOrientation τ_or)
          ((isAcausalHypersurface_reverseTimeOrientation_iff τ_or S).mpr hS_hyp) hS_cl
          fun p ↦ by rw [cauchyDev_reverseTimeOrientation]; exact hcauchy_univ p⟩
  · rintro ⟨hFut, hPast⟩
    have hS_ac := hFut.isAcausalHypersurface
    have hS_cl : IsClosed S := isClosed_of_futureCauchyHorizon_eq_empty
      hS_ac.isAcausal hFut.futureCauchyHorizon_eq_empty
    have hDf_cl : IsClosed (futureCauchyDev τ_or S) :=
      isClosed_futureCauchyDev_of_futureCauchyHorizon_eq_empty hg hS_ac
        hFut.futureCauchyHorizon_eq_empty
    have hDp_cl : IsClosed (pastCauchyDev τ_or S) := by
      have hFut_rev := (isFutureCauchy_reverseTimeOrientation_iff τ_or S).mpr hPast
      have h1 := isClosed_futureCauchyDev_of_futureCauchyHorizon_eq_empty hg
        hFut_rev.isAcausalHypersurface hFut_rev.futureCauchyHorizon_eq_empty
      rwa [futureCauchyDev_reverseTimeOrientation] at h1
    have hD_cl : IsClosed (cauchyDev τ_or S) := by rw [cauchyDev_def]; exact hDf_cl.union hDp_cl
    have hD_op : IsOpen (cauchyDev τ_or S) := isOpen_cauchyDev_of_isClosed hg hS_cl hS_ac
    have hD_univ : cauchyDev τ_or S = univ := (isClopen_iff.mp ⟨hD_cl, hD_op⟩).resolve_left
      (hS_ne.mono (subset_cauchyDev τ_or S)).ne_empty
    rw [isLipCauchySurface_iff]; intro γ hγ; rw [isInextendibleLipFutureCausalCurve_iff] at hγ
    have hex : ∃ t : ℝ, γ t ∈ S := by
      rcases (mem_cauchyDev_iff _ _ _).mp (hD_univ ▸ mem_univ (γ 0)) with h0_fut | h0_past
      · let η : ℝ → X := fun s ↦ γ (-s)
        have hη : IsPastInextendibleLipCausalFrom τ_or (γ 0) η := by
          rw [isPastInextendibleLipCausalFrom_iff]
          refine ⟨by simp [η], fun a b _ hab ↦ ?_, fun ⟨q, hq⟩ ↦ hγ.2.2 ⟨q, by
            simpa only [Function.comp_def, η, neg_neg] using hq.comp tendsto_neg_atBot_atTop⟩⟩
          have h1 := (hγ.1 (-b) (-a) (neg_lt_neg hab)).comp_sub_left 0
          rw [sub_neg_eq_add, zero_add, sub_neg_eq_add, zero_add] at h1
          exact h1.congr fun t _ ↦ by dsimp only [η]; rw [zero_sub]
        obtain ⟨s, -, hs_S⟩ := (mem_futureCauchyDev_iff _ _ _).mp h0_fut η hη
        exact ⟨-s, hs_S⟩
      · have hγf : IsFutureInextendibleLipCausalFrom τ_or (γ 0) γ :=
          (isFutureInextendibleLipCausalFrom_iff _ _ _).mpr
            ⟨rfl, fun a b _ hab ↦ hγ.1 a b hab, hγ.2.1⟩
        obtain ⟨s, -, hs_S⟩ := (mem_pastCauchyDev_iff _ _ _).mp h0_past γ hγf
        exact ⟨s, hs_S⟩
    obtain ⟨t, htS⟩ := hex
    refine ⟨t, htS, fun s hsS ↦ ?_⟩
    by_contra hne; rcases lt_or_gt_of_ne hne with hst | hts
    · exact (isAcausal_iff _ _).mp hS_ac.isAcausal γ s t (hγ.1 s t hst) hsS htS
    · exact (isAcausal_iff _ _).mp hS_ac.isAcausal γ t s (hγ.1 t s hts) htS hsS

/-- Every Lipschitz Cauchy surface is preconnected. -/
theorem IsLipCauchySurface.isPreconnected (hg : IsLorentzianMetric n g)
    {τ_or : TimeOrientation g} {S : Set X} (hS : IsLipCauchySurface τ_or S) :
    IsPreconnected S := by
  rcases S.eq_empty_or_nonempty with rfl | hS_ne
  · exact isPreconnected_empty
  have hS_ac := ((isLipCauchySurface_iff_isFutureCauchy_and_isPastCauchy hg hS_ne).mp
    hS).1.isAcausalHypersurface.isAcausal
  obtain ⟨g_R, -, hcomp⟩ := exists_complete_contMDiffRiemannianMetric (I := I) (M := X)
  have hex : ∀ x : X, ∃! t : ℝ, timelikeFlow τ_or g_R (-t) x ∈ S := fun x ↦
    (isLipCauchySurface_iff τ_or S).mp hS _
      (isInextendibleLipFutureCausalCurve_timelikeFlow_neg τ_or g_R hcomp x)
  let tHit : X → ℝ := fun x ↦ Classical.choose (hex x).exists
  have htHit_mem : ∀ x : X, timelikeFlow τ_or g_R (-tHit x) x ∈ S := fun x ↦
    Classical.choose_spec (hex x).exists
  let proj : X → X := fun x ↦ timelikeFlow τ_or g_R (-tHit x) x
  have hproj_img : proj '' univ = S := by
    refine Subset.antisymm (by rintro _ ⟨x, -, rfl⟩; exact htHit_mem x)
      fun x hxS ↦ ⟨x, mem_univ x, ?_⟩
    have h0 : tHit x = 0 := ((hex x).unique
      (by simpa only [neg_zero, timelikeFlow_zero] using hxS) (htHit_mem x)).symm
    simp [proj, h0]
  have htHit_cont : Continuous tHit := by
    rw [continuous_iff_continuousAt]; intro x₀; rw [Metric.continuousAt_iff']; intro ε hε
    have hpPast_past :
        timelikeFlow τ_or g_R (-(tHit x₀ - ε)) x₀ ∈ Lorentzian.chronoPastSet τ_or S :=
      (Lorentzian.mem_chronoPastSet_iff τ_or S _).mpr ⟨proj x₀, htHit_mem x₀, by
        simpa only [proj] using chronoLt_timelikeFlow_of_lt τ_or g_R hcomp
          (by linarith : -(tHit x₀) < -(tHit x₀ - ε)) x₀⟩
    have hpFut_fut :
        timelikeFlow τ_or g_R (-(tHit x₀ + ε)) x₀ ∈ Lorentzian.chronoFutureSet τ_or S :=
      (Lorentzian.mem_chronoFutureSet_iff τ_or S _).mpr ⟨proj x₀, htHit_mem x₀, by
        simpa only [proj] using chronoLt_timelikeFlow_of_lt τ_or g_R hcomp
          (by linarith : -(tHit x₀ + ε) < -(tHit x₀)) x₀⟩
    have hnhds :
        (fun x ↦ timelikeFlow τ_or g_R (-(tHit x₀ - ε)) x) ⁻¹' Lorentzian.chronoPastSet τ_or S ∩
        (fun x ↦ timelikeFlow τ_or g_R (-(tHit x₀ + ε)) x) ⁻¹' Lorentzian.chronoFutureSet τ_or S ∈
          𝓝 x₀ :=
      inter_mem
        ((contMDiff_timelikeFlow_right τ_or g_R hcomp _).continuous.continuousAt.preimage_mem_nhds
          ((Lorentzian.isOpen_chronoPastSet τ_or S).mem_nhds hpPast_past))
        ((contMDiff_timelikeFlow_right τ_or g_R hcomp _).continuous.continuousAt.preimage_mem_nhds
          ((Lorentzian.isOpen_chronoFutureSet τ_or S).mem_nhds hpFut_fut))
    filter_upwards [hnhds] with x ⟨hx_past, hx_fut⟩
    rw [Real.dist_eq, abs_lt]
    constructor
    · by_contra! hle
      rcases hle.eq_or_lt with heq | hlt
      · have heq_flow : timelikeFlow τ_or g_R (-(tHit x₀ - ε)) x = proj x :=
          congrArg (fun r ↦ timelikeFlow τ_or g_R r x) (by linarith)
        change timelikeFlow τ_or g_R (-(tHit x₀ - ε)) x ∈ Lorentzian.chronoPastSet τ_or S at hx_past
        rw [heq_flow] at hx_past
        exact (disjoint_self_chronoPastSet_of_isAcausal hS_ac).notMem_of_mem_left
          (htHit_mem x) hx_past
      · have hlt_flow : Lorentzian.ChronoLt τ_or (proj x)
            (timelikeFlow τ_or g_R (-(tHit x₀ - ε)) x) := by
          simpa only [proj] using chronoLt_timelikeFlow_of_lt τ_or g_R hcomp (by linarith) x
        obtain ⟨s, hs, hlt_s⟩ := (Lorentzian.mem_chronoPastSet_iff τ_or S _).mp hx_past
        obtain ⟨α, a, b, hα, ha, hb⟩ := (Lorentzian.chronoLt_iff _ _ _).mp (hlt_flow.trans hlt_s)
        exact (isAcausal_iff _ _).mp hS_ac α a b hα.isLipFutureCausalCurveOn
          (ha ▸ htHit_mem x) (hb ▸ hs)
    · by_contra! hle
      rcases hle.eq_or_lt with heq | hlt
      · have heq_flow : timelikeFlow τ_or g_R (-(tHit x₀ + ε)) x = proj x :=
          congrArg (fun r ↦ timelikeFlow τ_or g_R r x) (by linarith)
        change timelikeFlow τ_or g_R (-(tHit x₀ + ε)) x ∈
          Lorentzian.chronoFutureSet τ_or S at hx_fut
        rw [heq_flow] at hx_fut
        exact (disjoint_self_chronoFutureSet_of_isAcausal hS_ac).notMem_of_mem_left
          (htHit_mem x) hx_fut
      · have hlt_flow : Lorentzian.ChronoLt τ_or
            (timelikeFlow τ_or g_R (-(tHit x₀ + ε)) x) (proj x) := by
          simpa only [proj] using chronoLt_timelikeFlow_of_lt τ_or g_R hcomp (by linarith) x
        obtain ⟨s, hs, hlt_s⟩ := (Lorentzian.mem_chronoFutureSet_iff τ_or S _).mp hx_fut
        obtain ⟨α, a, b, hα, ha, hb⟩ := (Lorentzian.chronoLt_iff _ _ _).mp (hlt_s.trans hlt_flow)
        exact (isAcausal_iff _ _).mp hS_ac α a b hα.isLipFutureCausalCurveOn
          (ha ▸ hs) (hb ▸ htHit_mem x)
  have hproj_cont : Continuous proj :=
    (continuous_timelikeFlow_uncurry τ_or g_R hcomp).comp (htHit_cont.neg.prodMk continuous_id)
  rw [← hproj_img]
  exact isPreconnected_univ.image proj hproj_cont.continuousOn

/-- Any subset that is both a future Cauchy hypersurface and a past Cauchy hypersurface is
preconnected. -/
theorem isPreconnected_of_isFutureCauchy_and_isPastCauchy (hg : IsLorentzianMetric n g)
    {τ_or : TimeOrientation g} {S : Set X} (hFut : IsFutureCauchy τ_or S)
    (hPast : IsPastCauchy τ_or S) :
    IsPreconnected S := by
  rcases S.eq_empty_or_nonempty with rfl | hS_ne
  · exact isPreconnected_empty
  · exact IsLipCauchySurface.isPreconnected hg
      ((isLipCauchySurface_iff_isFutureCauchy_and_isPastCauchy hg hS_ne).mpr ⟨hFut, hPast⟩)

end CauchyHorizonSlice

end Manifold

end

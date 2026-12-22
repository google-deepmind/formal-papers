/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Lorentzian.CauchyHorizon
public import PaperLib.Geometry.Lorentzian.OpenSpacetime

import PaperLib.Geometry.Lorentzian.ChronologyPushUp
import PaperLib.Geometry.Lorentzian.WickMetric
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Normed.Module.Connected
import TauCeti.Geometry.Manifold.Riemannian.MetricBridge

/-!
# Generators of Cauchy Horizons

Establishes the closure push-down property along causal curves outside `closure (I⁻(S))`,
the non-crossing of closed acausal hypersurfaces by limit curves of past-causal sequences avoiding
`S`, openness of `D⁺(S)` along past-inextendible flow lines into the future
(`D⁺(S) ⊆ I⁻(D⁺(S))`), disjointness of `S` from `H⁺(S)`, Penrose's theorem on past-inextendible
causal generators of the future Cauchy horizon `H⁺(S)` (and its time-dual for `H⁻(S)`), and a
punctured `2`-dimensional Minkowski non-vacuity witness, under standard Lean axioms.

## Main declarations

* `Manifold.closure_futureCauchyDev_mem_of_lipCausalLe_not_mem_closure_chronoPastSet`: if `p ≤ q`
  with `q ∈ closure (D⁺(S))` and `p ∉ closure (I⁻(S))`, then `p ∈ closure (D⁺(S))`.
* `Manifold.not_exists_unitSpeed_pastCausal_limit_crossing_of_isClosed`: no sequence of locally
  Lipschitz past-causal curves avoiding a closed acausal hypersurface `S` converges uniformly to a
  past-causal curve meeting `S` at an interior parameter.
* `Manifold.exists_timelikeFlow_neg_mem_futureCauchyDev_of_mem`: small futureward timelike flow
  from any point of `D⁺(S)` remains in `D⁺(S)`.
* `Manifold.subset_chronoPastSet_futureCauchyDev_of_isClosed`: `D⁺(S) ⊆ I⁻(D⁺(S))` for any closed
  acausal hypersurface `S`.
* `Manifold.disjoint_self_futureCauchyHorizon_of_isClosed`: `Disjoint S (H⁺(S))` for any closed
  acausal hypersurface `S`.
* `Manifold.exists_pastInextendible_subset_futureCauchyHorizon`: Penrose's generator theorem:
  every point `q ∈ H⁺(S)` starts a past-inextendible locally Lipschitz causal curve in `H⁺(S)`.
* `Manifold.exists_futureInextendible_subset_pastCauchyHorizon`: time-dual generator theorem for
  `H⁻(S)`.
* `Manifold.exists_pastInextendible_futureCauchyHorizon_punctured_minkowski_witness`: non-vacuity
  witness on punctured `2`-dimensional Minkowski space `ℝ² \ {(0, 1)}`.

## References

* Gregory J. Galloway, *A note on null distance and causality encoding*, arXiv:2306.17128 (2023)
  (source licensed under CC BY 4.0).
-/

public section

open Bundle Filter MeasureTheory Metric Set TopologicalSpace Topology
open PaperLib.Geometry.Lorentzian
open scoped ContDiff ENNReal Manifold NNReal Topology

noncomputable section

namespace Manifold

open TauCeti TauCeti.Manifold

section Generators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X] [PreconnectedSpace X]
  [ChartedSpace H X] [IsManifold I ∞ X]
  {n : ℕ} {g : ContMDiffNondegenerateMetric (I := I) (M := X)}

/-- If `S` is an acausal hypersurface, `p ≤ q` with `q ∈ closure (D⁺(S))`, and
`p ∉ closure (I⁻(S))`, then `p ∈ closure (D⁺(S))`. -/
theorem closure_futureCauchyDev_mem_of_lipCausalLe_not_mem_closure_chronoPastSet
    (hg : IsLorentzianMetric n g) {τ_or : TimeOrientation g} {S : Set X}
    (hS : IsAcausalHypersurface τ_or S) {p q : X} (hpq : LipCausalLe τ_or p q)
    (hq : q ∈ closure (futureCauchyDev τ_or S))
    (hp : p ∉ closure (Lorentzian.chronoPastSet τ_or S)) :
    p ∈ closure (futureCauchyDev τ_or S) := by
  obtain ⟨g_R, -, hcomp⟩ := exists_complete_contMDiffRiemannianMetric (I := I) (M := X)
  rw [_root_.mem_closure_iff]
  intro U hU hpU
  let V : Set X := U ∩ (closure (Lorentzian.chronoPastSet τ_or S))ᶜ
  have hV : IsOpen V := hU.inter isClosed_closure.isOpen_compl
  have hpV : p ∈ V := ⟨hpU, hp⟩
  have hcont : Continuous (fun t : ℝ ↦ timelikeFlow τ_or g_R t p) :=
    (contMDiff_timelikeFlow_left τ_or g_R hcomp p).continuous
  have hV' : V ∈ 𝓝 (timelikeFlow τ_or g_R 0 p) := by
    simpa only [timelikeFlow_zero] using hV.mem_nhds hpV
  obtain ⟨δ₁, hδ₁_pos, hδ₁_sub⟩ :=
    Metric.mem_nhds_iff.mp (hcont.continuousAt.preimage_mem_nhds hV')
  let δ : ℝ := δ₁ / 2
  have hδ_pos : 0 < δ := half_pos hδ₁_pos
  let p' : X := timelikeFlow τ_or g_R δ p
  have hp'V : p' ∈ V := hδ₁_sub <| by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hδ_pos]
    exact half_lt_self hδ₁_pos
  have hp'_lt_p : Lorentzian.ChronoLt τ_or p' p := by
    simpa only [p', timelikeFlow_zero] using chronoLt_timelikeFlow_of_lt τ_or g_R hcomp hδ_pos p
  have hp'_lt_q : Lorentzian.ChronoLt τ_or p' q := ChronoLt.trans_lipCausalLe hg hp'_lt_p hpq
  obtain ⟨y, hy_fut, hy_dev⟩ := _root_.mem_closure_iff.mp hq (Lorentzian.chronoFuture τ_or p')
    (Lorentzian.isOpen_chronoFuture_of_boundaryless τ_or p')
    ((Lorentzian.mem_chronoFuture_iff τ_or p' q).mpr hp'_lt_q)
  have hp'y : LipCausalLe τ_or p' y :=
    ((Lorentzian.mem_chronoFuture_iff τ_or p' y).mp hy_fut).lipCausalLe
  have hp'_not : p' ∉ Lorentzian.chronoPastSet τ_or S := fun hmem ↦ hp'V.2 (subset_closure hmem)
  exact ⟨p', hp'V.1,
    mem_futureCauchyDev_of_lipCausalLe_not_mem_chronoPastSet hg hS hy_dev hp'y hp'_not⟩

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space X] [SecondCountableTopology X]
  [PreconnectedSpace X] in
private theorem not_mem_edgeSet_pushUp_contra
    {τ_or : TimeOrientation g} {S W₀ : Set X} {r pNeg' pPos' : X}
    (hnot : ∀ (γ : ℝ → X) (a b : ℝ), IsFutureTimelikeCurveOnIn τ_or W₀ γ a b →
      γ a ∈ chronoPastIn τ_or W₀ r → γ b ∈ chronoFutureIn τ_or W₀ r →
      ¬ Disjoint (γ '' Icc a b) S)
    (hpNeg' : pNeg' ∈ chronoPastIn τ_or W₀ r) (hpPos' : pPos' ∈ chronoFutureIn τ_or W₀ r)
    (hlink : ChronoLtIn τ_or (W₀ \ S) pNeg' pPos') : False := by
  obtain ⟨α, a, b, hα, ha, hb⟩ := (chronoLtIn_iff _ _ _ _).mp hlink
  refine hnot α a b (hα.mono_set sdiff_subset) (ha ▸ hpNeg') (hb ▸ hpPos') ?_
  rw [Set.disjoint_left]
  rintro _ ⟨t, ht, rfl⟩
  exact (hα.mapsTo ht).2

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space X] [SecondCountableTopology X]
  [PreconnectedSpace X] in
private theorem exists_open_nhds_not_mem_edgeSet_witness
    {τ_or : TimeOrientation g} {S : Set X} (hS_ac : IsAcausalHypersurface τ_or S)
    {r : X} (hrS : r ∈ S) :
    ∃ W₀ : Set X, IsOpen W₀ ∧ r ∈ W₀ ∧
      ∀ (γ : ℝ → X) (a b : ℝ), IsFutureTimelikeCurveOnIn τ_or W₀ γ a b →
        γ a ∈ chronoPastIn τ_or W₀ r → γ b ∈ chronoFutureIn τ_or W₀ r →
        ¬ Disjoint (γ '' Icc a b) S := by
  have hr_not : r ∉ edgeSet τ_or S := hS_ac.disjoint_edgeSet.notMem_of_mem_left hrS
  rw [mem_edgeSet_iff_open] at hr_not
  push Not at hr_not
  exact hr_not (subset_closure hrS)

omit [SecondCountableTopology X] in
private theorem exists_chronoFutureIn_push_down_of_mapsTo_W₀ (hg : IsLorentzianMetric n g)
    (τ_or : TimeOrientation g)
    (g_R : ContMDiffRiemannianMetric I ∞ E (fun x : X ↦ TangentSpace I x))
    (hcomp :
      let _ : MetricSpace (WithMetric g_R) := MetricSpace.ofRiemannianMetric I (WithMetric g_R);
      CompleteSpace (WithMetric g_R))
    {S W₀ : Set X} (hS_cl : IsClosed S) (hS_ac : IsAcausalHypersurface τ_or S)
    (hW₀ : IsOpen W₀) {r : X} (hrS : r ∈ S)
    {β : ℝ → X} {a b : ℝ} (hpast : IsLipPastCausalCurveOn τ_or β a b) (ha : β a = r)
    (hmaps : MapsTo β (Icc a b) W₀) :
    ∃ pNeg' : X, pNeg' ∈ chronoPastIn τ_or W₀ r ∧
      β b ∈ chronoFutureIn τ_or (W₀ \ S) pNeg' := by
  let pNeg : X := β b
  have hpNeg_not_S : pNeg ∉ S := fun hpNegS ↦ by
    have hrev := hpast.reverse
    exact (isAcausal_iff _ _).mp hS_ac.isAcausal _ a b hrev
      (by simpa [pNeg] using hpNegS) (by simpa [ha] using hrS)
  have hV : IsOpen (W₀ \ S) := hW₀.sdiff hS_cl
  have hpNegV : pNeg ∈ W₀ \ S := ⟨hmaps (right_mem_Icc.mpr hpast.lt.le), hpNeg_not_S⟩
  have hcont : Continuous (fun t : ℝ ↦ timelikeFlow τ_or g_R t pNeg) :=
    (contMDiff_timelikeFlow_left τ_or g_R hcomp pNeg).continuous
  have hV' : W₀ \ S ∈ 𝓝 (timelikeFlow τ_or g_R 0 pNeg) := by
    simpa only [timelikeFlow_zero] using hV.mem_nhds hpNegV
  obtain ⟨η, hη_pos, hη_sub⟩ := Metric.mem_nhds_iff.mp (hcont.continuousAt.preimage_mem_nhds hV')
  let d : ℝ := η / 2
  have hd_pos : 0 < d := half_pos hη_pos
  have hmaps_flow : MapsTo (fun t ↦ timelikeFlow τ_or g_R t pNeg) (Icc 0 d) (W₀ \ S) := fun t ht ↦
    hη_sub <| by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
      exact ht.2.trans_lt (half_lt_self hη_pos)
  let pNeg' : X := timelikeFlow τ_or g_R d pNeg
  have hlt_V : ChronoLtIn τ_or (W₀ \ S) pNeg' pNeg := by
    simpa only [pNeg', timelikeFlow_zero] using
      chronoLtIn_timelikeFlow_of_mapsTo τ_or g_R hcomp hd_pos hmaps_flow
  have hlt_W₀ : ChronoLtIn τ_or W₀ pNeg' pNeg := hlt_V.mono_set sdiff_subset
  have hrev_maps : MapsTo (fun t ↦ β (a + b - t)) (Icc a b) W₀ := fun t ht ↦
    hmaps ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hpNeg'_r : ChronoLtIn τ_or W₀ pNeg' r :=
    hlt_W₀.trans_isLipFutureCausalCurveOn hg hW₀ hpast.reverse hrev_maps
      (by simp [pNeg]) (by simp [ha])
  exact ⟨pNeg', (mem_chronoPastIn_iff _ _ _ _).mpr hpNeg'_r,
    (mem_chronoFutureIn_iff _ _ _ _).mpr hlt_V⟩

omit [I.Boundaryless] [SecondCountableTopology X] in
private theorem eventually_mapsTo_open_of_tendstoUniformlyOn
    (g_R : ContMDiffRiemannianMetric I ∞ E (fun x : X ↦ TangentSpace I x))
    {W₀ : Set X} (hW₀ : IsOpen W₀) {β_seq : ℕ → ℝ → X} {β : ℝ → X} {a b : ℝ} (hab : a ≤ b)
    (hcont : ContinuousOn β (Icc a b)) (hmaps : MapsTo β (Icc a b) W₀)
    (hunif :
      let _ : MetricSpace (WithMetric g_R) := MetricSpace.ofRiemannianMetric I (WithMetric g_R);
      TendstoUniformlyOn (fun k ↦ WithMetric.toWithMetric g_R ∘ β_seq k)
        (WithMetric.toWithMetric g_R ∘ β) atTop (Icc a b)) :
    ∀ᶠ k in atTop, MapsTo (β_seq k) (Icc a b) W₀ := by
  let _ : MetricSpace (WithMetric g_R) := MetricSpace.ofRiemannianMetric I (WithMetric g_R)
  let O : Set (WithMetric g_R) := WithMetric.ofWithMetric ⁻¹' W₀
  have hO : IsOpen O := hW₀.preimage WithMetric.continuous_ofWithMetric
  let f : ℝ → WithMetric g_R := WithMetric.toWithMetric g_R ∘ β
  have hf_cont : ContinuousOn f (Icc a b) :=
    WithMetric.continuous_toWithMetric.comp_continuousOn hcont
  have hf_maps : MapsTo f (Icc a b) O := fun t ht ↦ hmaps ht
  have hloc : ∀ t ∈ Icc a b, ∃ r > 0, Metric.ball (f t) (2 * r) ⊆ O := fun t ht ↦ by
    obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp (hO.mem_nhds (hf_maps ht))
    exact ⟨r / 2, half_pos hr, by simpa only [mul_div_cancel₀ r (two_ne_zero' ℝ)] using hsub⟩
  choose r hr_pos hr_sub using hloc
  have hcov : ∀ t : Icc a b, ∃ u : Set ℝ, IsOpen u ∧ t.val ∈ u ∧
      ∀ s ∈ Icc a b ∩ u, f s ∈ Metric.ball (f t.val) (r t.val t.property) := fun t ↦ by
    have hpre : f ⁻¹' Metric.ball (f t.val) (r t.val t.property) ∈ 𝓝[Icc a b] t.val :=
      (hf_cont t.val t.property).preimage_mem_nhdsWithin (Metric.ball_mem_nhds _
          (hr_pos t.val t.property))
    obtain ⟨u, hu_nhds, hu_sub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hpre
    obtain ⟨v, hv_sub, hv_open, ht_v⟩ := _root_.mem_nhds_iff.mp hu_nhds
    exact ⟨v, hv_open, ht_v, fun s hs ↦ hu_sub ⟨hv_sub hs.2, hs.1⟩⟩
  choose u hu_open ht_u hu_ball using hcov
  obtain ⟨F, hF_cov⟩ := isCompact_Icc.elim_finite_subcover
    (fun i : Icc a b ↦ u i) (fun i ↦ hu_open i) fun t ht ↦
      mem_iUnion.mpr ⟨⟨t, ht⟩, ht_u ⟨t, ht⟩⟩
  have hF_ne : F.Nonempty := by
    obtain ⟨i, hi, _⟩ := mem_iUnion₂.mp (hF_cov (left_mem_Icc.mpr hab))
    exact ⟨i, hi⟩
  let ε : ℝ := F.inf' hF_ne fun i ↦ r i.val i.property
  have hε_pos : 0 < ε := (Finset.lt_inf'_iff hF_ne).mpr fun i _ ↦ hr_pos i.val i.property
  obtain ⟨N, hN⟩ := eventually_atTop.mp (Metric.tendstoUniformlyOn_iff.mp hunif ε hε_pos)
  refine eventually_atTop.mpr ⟨N, fun k hk s hs ↦ ?_⟩
  obtain ⟨i, hiF, hsu⟩ := mem_iUnion₂.mp (hF_cov hs)
  have hs_ball : dist (f s) (f i.val) < r i.val i.property := by
    simpa only [Metric.mem_ball] using hu_ball i s ⟨hs, hsu⟩
  have hk_ball : dist (f s) (WithMetric.toWithMetric g_R (β_seq k s)) < ε := hN k hk s hs
  have hε_le : ε ≤ r i.val i.property := Finset.inf'_le _ hiF
  have h2r : dist (WithMetric.toWithMetric g_R (β_seq k s)) (f i.val) < 2 * r i.val i.property := by
    calc dist (WithMetric.toWithMetric g_R (β_seq k s)) (f i.val)
        ≤ dist (WithMetric.toWithMetric g_R (β_seq k s)) (f s) + dist (f s) (f i.val) :=
          dist_triangle _ _ _
      _ = dist (f s) (WithMetric.toWithMetric g_R (β_seq k s)) + dist (f s) (f i.val) := by
          rw [dist_comm]
      _ < ε + r i.val i.property := add_lt_add hk_ball hs_ball
      _ ≤ 2 * r i.val i.property := by linarith
  have hm := hr_sub i.val i.property h2r
  simpa only [O, mem_preimage, WithMetric.ofWithMetric_toWithMetric] using hm

omit [SecondCountableTopology X] in
/-- No sequence of locally Lipschitz past-causal curves avoiding a closed acausal hypersurface
`S` converges uniformly on `[0, T]` to a past-causal curve meeting `S` at an interior time
`s₀ ∈ (0, T)`. -/
theorem not_exists_unitSpeed_pastCausal_limit_crossing_of_isClosed
    (hg : IsLorentzianMetric n g) (τ_or : TimeOrientation g)
    (g_R : ContMDiffRiemannianMetric I ∞ E (fun x : X ↦ TangentSpace I x))
    (hcomp :
      let _ : MetricSpace (WithMetric g_R) := MetricSpace.ofRiemannianMetric I (WithMetric g_R);
      CompleteSpace (WithMetric g_R))
    {S : Set X} (hS_cl : IsClosed S) (hS_ac : IsAcausalHypersurface τ_or S)
    {β_seq : ℕ → ℝ → X} {β : ℝ → X} {T s₀ : ℝ} (_hT : 0 < T) (hs₀ : s₀ ∈ Ioo 0 T)
    (hpast_seq : ∀ k, IsLipPastCausalCurveOn τ_or (β_seq k) 0 T)
    (hdisj_seq : ∀ k, ∀ s ∈ Icc 0 T, β_seq k s ∉ S)
    (hpast : IsLipPastCausalCurveOn τ_or β 0 T)
    (hunif :
      let _ : MetricSpace (WithMetric g_R) := MetricSpace.ofRiemannianMetric I (WithMetric g_R);
      TendstoUniformlyOn (fun k ↦ WithMetric.toWithMetric g_R ∘ β_seq k)
        (WithMetric.toWithMetric g_R ∘ β) atTop (Icc 0 T))
    (hs₀S : β s₀ ∈ S) : False := by
  let _ : MetricSpace (WithMetric g_R) := MetricSpace.ofRiemannianMetric I (WithMetric g_R)
  let r : X := β s₀
  obtain ⟨W₀, hW₀, hrW₀, hW₀_not⟩ := exists_open_nhds_not_mem_edgeSet_witness hS_ac hs₀S
  have hpre_nhds : β ⁻¹' W₀ ∩ Ioo 0 T ∈ 𝓝 s₀ := inter_mem
    ((hpast.continuousOn s₀ (Ioo_subset_Icc_self hs₀)).continuousAt
      (Icc_mem_nhds hs₀.1 hs₀.2) |>.preimage_mem_nhds (hW₀.mem_nhds hrW₀))
    (isOpen_Ioo.mem_nhds hs₀)
  obtain ⟨δ₁, hδ₁_pos, hδ₁_sub⟩ := Metric.mem_nhds_iff.mp hpre_nhds
  let δ : ℝ := δ₁ / 2
  have hδ_pos : 0 < δ := half_pos hδ₁_pos
  have hδ_lt : δ < δ₁ := half_lt_self hδ₁_pos
  have hδ_sub : Icc (s₀ - δ) (s₀ + δ) ⊆ Ioo 0 T := fun t ht ↦
    (hδ₁_sub <| by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      exact ⟨by linarith [ht.1, hδ_lt], by linarith [ht.2, hδ_lt]⟩).2
  have hβ_maps : MapsTo β (Icc (s₀ - δ) (s₀ + δ)) W₀ := fun t ht ↦
    (hδ₁_sub <| by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      exact ⟨by linarith [ht.1, hδ_lt], by linarith [ht.2, hδ_lt]⟩).1
  have hpast_r : IsLipPastCausalCurveOn τ_or β s₀ (s₀ + δ) :=
    hpast.mono (hδ_sub ⟨by linarith, by linarith⟩).1.le (lt_add_of_pos_right s₀ hδ_pos)
      (hδ_sub (right_mem_Icc.mpr (by linarith))).2.le
  obtain ⟨pNeg', hpNeg'_r, hβ_fut⟩ :=
    exists_chronoFutureIn_push_down_of_mapsTo_W₀ hg τ_or g_R hcomp
      hS_cl hS_ac hW₀ hs₀S hpast_r rfl (hβ_maps.mono_left (Icc_subset_Icc_left (by linarith)))
  let hpast_l : IsLipPastCausalCurveOn τ_or β (s₀ - δ) s₀ :=
    hpast.mono (hδ_sub (left_mem_Icc.mpr (by linarith))).1.le (sub_lt_self s₀ hδ_pos)
      (hδ_sub ⟨by linarith, by linarith⟩).2.le
  have hβ_maps_rev : MapsTo (fun t ↦ β (2 * s₀ - δ - t)) (Icc (s₀ - δ) s₀) W₀ := fun t ht ↦
    hβ_maps ⟨by linarith [ht.2], by linarith [ht.1]⟩
  let τ_neg := Lorentzian.reverseTimeOrientation τ_or
  have hS_ac_rev : IsAcausalHypersurface τ_neg S :=
    (isAcausalHypersurface_iff τ_neg S).mpr
      ⟨(isAcausal_reverseTimeOrientation_iff τ_or S).mpr hS_ac.isAcausal, by
        rw [edgeSet_reverseTimeOrientation]; exact hS_ac.disjoint_edgeSet⟩
  have h_fut_l : IsLipPastCausalCurveOn τ_neg (fun t ↦ β (2 * s₀ - δ - t)) (s₀ - δ) s₀ :=
    (isLipPastCausalCurveOn_iff_reverseTimeOrientation τ_neg _ _ _).mpr <| by
      dsimp only [reverseTimeOrientation]
      rw [Lorentzian.reverseTimeOrientation_involutive]
      have hrev := hpast_l.reverse
      rwa [show s₀ - δ + s₀ = 2 * s₀ - δ by ring] at hrev
  have hcomp_rev :
      let _ : MetricSpace (WithMetric g_R) := MetricSpace.ofRiemannianMetric I (WithMetric g_R);
      CompleteSpace (WithMetric g_R) := hcomp
  obtain ⟨pPos', hpPos'_r_rev, hβ_fut_rev⟩ :=
    exists_chronoFutureIn_push_down_of_mapsTo_W₀ hg τ_neg g_R
      hcomp_rev hS_cl hS_ac_rev hW₀ hs₀S h_fut_l (by ring_nf) hβ_maps_rev
  have hpPos'_r : pPos' ∈ chronoFutureIn τ_or W₀ r := by
    rw [mem_chronoFutureIn_iff]
    rw [mem_chronoPastIn_iff] at hpPos'_r_rev
    exact (chronoLtIn_reverseTimeOrientation_iff τ_or W₀ pPos' r).mp hpPos'_r_rev
  have hpPos_past : β (s₀ - δ) ∈ chronoPastIn τ_or (W₀ \ S) pPos' := by
    have h1 : β (2 * s₀ - δ - s₀) = β (s₀ - δ) := by ring_nf
    rw [← h1, mem_chronoPastIn_iff]
    rw [mem_chronoFutureIn_iff] at hβ_fut_rev
    exact (chronoLtIn_reverseTimeOrientation_iff τ_or (W₀ \ S)
      pPos' (β (2 * s₀ - δ - s₀))).mp hβ_fut_rev
  have hV : IsOpen (W₀ \ S) := hW₀.sdiff hS_cl
  have htend_l : Tendsto (fun k ↦ β_seq k (s₀ - δ)) atTop (𝓝 (β (s₀ - δ))) := by
    have ht :=
      hunif.tendsto_at (Ioo_subset_Icc_self (hδ_sub (left_mem_Icc.mpr (by linarith))))
    exact (WithMetric.continuous_ofWithMetric.continuousAt.tendsto.comp ht).congr fun _ ↦ rfl
  have htend_r : Tendsto (fun k ↦ β_seq k (s₀ + δ)) atTop (𝓝 (β (s₀ + δ))) := by
    have ht :=
      hunif.tendsto_at (Ioo_subset_Icc_self (hδ_sub (right_mem_Icc.mpr (by linarith))))
    exact (WithMetric.continuous_ofWithMetric.continuousAt.tendsto.comp ht).congr fun _ ↦ rfl
  have hev_l : ∀ᶠ k in atTop, β_seq k (s₀ - δ) ∈ chronoPastIn τ_or (W₀ \ S) pPos' :=
    htend_l.eventually ((isOpen_chronoPastIn τ_or hV pPos').mem_nhds hpPos_past)
  have hev_r : ∀ᶠ k in atTop, β_seq k (s₀ + δ) ∈ chronoFutureIn τ_or (W₀ \ S) pNeg' :=
    htend_r.eventually ((isOpen_chronoFutureIn τ_or hV pNeg').mem_nhds hβ_fut)
  have hsub_icc : Icc (s₀ - δ) (s₀ + δ) ⊆ Icc 0 T := Ioo_subset_Icc_self.trans' hδ_sub
  have hev_maps : ∀ᶠ k in atTop, MapsTo (β_seq k) (Icc (s₀ - δ) (s₀ + δ)) W₀ :=
    eventually_mapsTo_open_of_tendstoUniformlyOn g_R hW₀ (by linarith)
      (hpast.continuousOn.mono hsub_icc) hβ_maps (hunif.mono hsub_icc)
  obtain ⟨k, hk_l, hk_r, hk_maps⟩ := (hev_l.and (hev_r.and hev_maps)).exists
  have hk_V : MapsTo (fun t ↦ β_seq k (2 * s₀ - t)) (Icc (s₀ - δ) (s₀ + δ)) (W₀ \ S) :=
    fun t ht ↦ ⟨hk_maps ⟨by linarith [ht.2], by linarith [ht.1]⟩,
      hdisj_seq k (2 * s₀ - t) (hsub_icc ⟨by linarith [ht.2], by linarith [ht.1]⟩)⟩
  have hk_fc : IsLipFutureCausalCurveOn τ_or (fun t ↦ β_seq k (2 * s₀ - t)) (s₀ - δ) (s₀ + δ) :=
    by
      have hsub := (hpast_seq k).mono (hsub_icc (left_mem_Icc.mpr (by linarith))).1
        (by linarith) (hsub_icc (right_mem_Icc.mpr (by linarith))).2
      have hrev := hsub.reverse
      rwa [show s₀ - δ + (s₀ + δ) = 2 * s₀ by ring] at hrev
  have hlink_mid : ChronoLtIn τ_or (W₀ \ S) pNeg' (β_seq k (s₀ - δ)) :=
    (mem_chronoFutureIn_iff τ_or (W₀ \ S) pNeg' _).mp hk_r |>.trans_isLipFutureCausalCurveOn
      hg hV hk_fc hk_V (by ring_nf) (by ring_nf)
  have hlink : ChronoLtIn τ_or (W₀ \ S) pNeg' pPos' :=
    hlink_mid.trans ((mem_chronoPastIn_iff τ_or (W₀ \ S) pPos' _).mp hk_l)
  exact not_mem_edgeSet_pushUp_contra hW₀_not hpNeg'_r hpPos'_r hlink

omit [SecondCountableTopology X] in
/-- For a closed acausal hypersurface `S` and any `q ∈ D⁺(S)`, flowing slightly toward the future
along `timelikeFlow` stays in `D⁺(S)`. -/
theorem exists_timelikeFlow_neg_mem_futureCauchyDev_of_mem
    (hg : IsLorentzianMetric n g) (τ_or : TimeOrientation g)
    (g_R : ContMDiffRiemannianMetric I ∞ E (fun x : X ↦ TangentSpace I x))
    (hcomp :
      let _ : MetricSpace (WithMetric g_R) := MetricSpace.ofRiemannianMetric I (WithMetric g_R);
      CompleteSpace (WithMetric g_R))
    {S : Set X} (hS_cl : IsClosed S) (hS_ac : IsAcausalHypersurface τ_or S)
    {q : X} (hq : q ∈ futureCauchyDev τ_or S) :
    ∃ δ > 0, ∀ t ∈ Ico 0 δ, timelikeFlow τ_or g_R (-t) q ∈ futureCauchyDev τ_or S := by
  let _ : MetricSpace (WithMetric g_R) := MetricSpace.ofRiemannianMetric I (WithMetric g_R)
  by_contra hnone
  push Not at hnone
  choose t_seq ht_mem ht_not using fun k : ℕ ↦ hnone (1 / ((k : ℝ) + 1)) (by positivity)
  let q_seq : ℕ → X := fun k ↦ timelikeFlow τ_or g_R (-t_seq k) q
  have ht_pos : ∀ k, 0 < t_seq k := fun k ↦ (ht_mem k).1.lt_of_ne' fun h0 ↦ by
    have hk := ht_not k
    rw [h0, neg_zero, timelikeFlow_zero] at hk
    exact hk hq
  have ht_tend : Tendsto t_seq atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      tendsto_one_div_add_atTop_nhds_zero_nat
      (fun k ↦ (ht_mem k).1) (fun k ↦ (ht_mem k).2.le)
  have hq_tend : Tendsto q_seq atTop (𝓝 q) := by
    have hcont : Continuous (fun t : ℝ ↦ timelikeFlow τ_or g_R (-t) q) :=
      (contMDiff_timelikeFlow_left τ_or g_R hcomp q).continuous.comp continuous_neg
    have h0 := hcont.continuousAt.tendsto.comp ht_tend
    change Tendsto q_seq atTop (𝓝 (timelikeFlow τ_or g_R (-0) q)) at h0
    rwa [neg_zero, timelikeFlow_zero] at h0
  have hη : ∀ k : ℕ, ∃ η : ℝ → X,
      IsPastInextendibleLipCausalFrom τ_or (q_seq k) η ∧ ∀ s ≥ 0, η s ∉ S := fun k ↦ by
    have hk := ht_not k
    rw [mem_futureCauchyDev_iff] at hk
    push Not at hk
    exact hk
  choose η_seq hη_inext hη_not using hη
  have hrep : ∀ k : ℕ, ∃ βk : ℝ → X,
      IsPastInextendibleLipCausalFrom τ_or (q_seq k) βk ∧
      LipschitzOnWith 1 (WithMetric.toWithMetric g_R ∘ βk) (Ici 0) ∧
      (∀ T > 0, ∀ᵐ t ∂(volume.restrict (Icc 0 T)),
        1 ≤ ‖curveVelocity I (WithMetric.toWithMetric g_R ∘ βk) t‖) ∧
      ∀ s ≥ 0, βk s ∉ S := fun k ↦ by
    obtain ⟨βk, hβk, hlip, hspeed, _, himg⟩ :=
      exists_unitSpeed_reparam_isPastInextendibleLipCausalFrom τ_or g_R hcomp (hη_inext k)
    refine ⟨βk, hβk, hlip, hspeed, fun s hs ↦ ?_⟩
    obtain ⟨r, hr, hr_eq⟩ := himg s hs
    exact hr_eq ▸ hη_not k r hr
  choose β_seq hβ_inext hβ_lip hβ_speed hβ_not using hrep
  obtain ⟨β, φ, hφ_mono, hβ_lim, _, hunif⟩ := exists_pastCausal_seq_limit_of_unitSpeed hg τ_or g_R
    hcomp q (hq_tend.congr fun k ↦ (hβ_inext k).zero_eq.symm)
    (fun k T hT ↦ (hβ_inext k).isLipPastCausalCurveOn le_rfl hT) hβ_lip hβ_speed
  obtain ⟨s₀, hs₀_nn, hs₀_S⟩ := (mem_futureCauchyDev_iff τ_or S q).mp hq β hβ_lim
  rcases hs₀_nn.eq_or_lt with rfl | hs₀_pos
  · have hqS : q ∈ S := by simpa only [hβ_lim.zero_eq] using hs₀_S
    obtain ⟨W₀, hW₀, hqW₀, hW₀_not⟩ := exists_open_nhds_not_mem_edgeSet_witness hS_ac hqS
    have hpre_nhds : β ⁻¹' W₀ ∈ 𝓝[Ici 0] 0 :=
      (hβ_lim.continuousOn 0 self_mem_Ici).preimage_mem_nhdsWithin
        (hW₀.mem_nhds (by rwa [hβ_lim.zero_eq]))
    obtain ⟨δ₁, hδ₁_pos, hδ₁_sub⟩ := Metric.mem_nhdsWithin_iff.mp hpre_nhds
    let δ : ℝ := δ₁ / 2
    have hδ_pos : 0 < δ := half_pos hδ₁_pos
    have hδ_lt : δ < δ₁ := half_lt_self hδ₁_pos
    have hβ_maps : MapsTo β (Icc 0 δ) W₀ := fun s hs ↦
      hδ₁_sub ⟨by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hs.1]
        exact hs.2.trans_lt hδ_lt, hs.1⟩
    have hpast_δ : IsLipPastCausalCurveOn τ_or β 0 δ :=
      hβ_lim.isLipPastCausalCurveOn le_rfl hδ_pos
    obtain ⟨pNeg', hpNeg'_q, hβ_fut⟩ :=
      exists_chronoFutureIn_push_down_of_mapsTo_W₀ hg τ_or g_R hcomp
        hS_cl hS_ac hW₀ hqS hpast_δ hβ_lim.zero_eq hβ_maps
    have hcont_flow : Continuous (fun t : ℝ ↦ timelikeFlow τ_or g_R t q) :=
      (contMDiff_timelikeFlow_left τ_or g_R hcomp q).continuous
    have hW₀' : W₀ ∈ 𝓝 (timelikeFlow τ_or g_R 0 q) := by
      simpa only [timelikeFlow_zero] using hW₀.mem_nhds hqW₀
    obtain ⟨η₁, hη₁_pos, hη₁_sub⟩ :=
      Metric.mem_nhds_iff.mp (hcont_flow.continuousAt.preimage_mem_nhds hW₀')
    let d₁ : ℝ := η₁ / 2
    have hd₁_pos : 0 < d₁ := half_pos hη₁_pos
    have hd₁_lt : d₁ < η₁ := half_lt_self hη₁_pos
    have hmaps_flow_W₀ : MapsTo (fun t ↦ timelikeFlow τ_or g_R t q) (Icc (-d₁) 0) W₀ :=
      fun t ht ↦ hη₁_sub <| by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonpos ht.2]
        linarith [ht.1, hd₁_lt]
    let pPos' : X := timelikeFlow τ_or g_R (-d₁) q
    have hpPos'_q : pPos' ∈ chronoFutureIn τ_or W₀ q := by
      simpa only [pPos', timelikeFlow_zero, mem_chronoFutureIn_iff] using
        chronoLtIn_timelikeFlow_of_mapsTo τ_or g_R hcomp (neg_lt_zero.mpr hd₁_pos) hmaps_flow_W₀
    have hflow_not_S : ∀ t < (0 : ℝ), timelikeFlow τ_or g_R t q ∉ S := fun t ht htS ↦ by
      have hlt : Lorentzian.ChronoLt τ_or q (timelikeFlow τ_or g_R t q) := by
        simpa only [timelikeFlow_zero] using chronoLt_timelikeFlow_of_lt τ_or g_R hcomp ht q
      exact (disjoint_self_chronoFutureSet_of_isAcausal hS_ac.isAcausal).notMem_of_mem_left htS
        ((Lorentzian.mem_chronoFutureSet_iff τ_or S _).mpr ⟨q, hqS, hlt⟩)
    have hV : IsOpen (W₀ \ S) := hW₀.sdiff hS_cl
    have hev_t : ∀ᶠ k in atTop, t_seq (φ k) < d₁ :=
      (ht_tend.comp hφ_mono.tendsto_atTop).eventually (Iio_mem_nhds hd₁_pos)
    have htend_δ : Tendsto (fun k ↦ β_seq (φ k) δ) atTop (𝓝 (β δ)) := by
      have ht := (hunif δ hδ_pos).tendsto_at (right_mem_Icc.mpr hδ_pos.le)
      exact (WithMetric.continuous_ofWithMetric.continuousAt.tendsto.comp ht).congr fun _ ↦ rfl
    have hev_δ : ∀ᶠ k in atTop, β_seq (φ k) δ ∈ chronoFutureIn τ_or (W₀ \ S) pNeg' :=
      htend_δ.eventually ((isOpen_chronoFutureIn τ_or hV pNeg').mem_nhds hβ_fut)
    have hev_maps : ∀ᶠ k in atTop, MapsTo (β_seq (φ k)) (Icc 0 δ) W₀ :=
      eventually_mapsTo_open_of_tendstoUniformlyOn g_R hW₀ hδ_pos.le hpast_δ.continuousOn
        hβ_maps (hunif δ hδ_pos)
    obtain ⟨k, hk_t, hk_δ, hk_maps⟩ := (hev_t.and (hev_δ.and hev_maps)).exists
    have hk_flow_V :
        MapsTo (fun t ↦ timelikeFlow τ_or g_R t q) (Icc (-d₁) (-t_seq (φ k))) (W₀ \ S) :=
      fun t ht ↦ ⟨hmaps_flow_W₀ ⟨ht.1, ht.2.trans (neg_nonpos.mpr (ht_pos (φ k)).le)⟩,
        hflow_not_S t (ht.2.trans_lt (neg_lt_zero.mpr (ht_pos (φ k))))⟩
    have hq_to_pPos' : ChronoLtIn τ_or (W₀ \ S) (q_seq (φ k)) pPos' :=
      chronoLtIn_timelikeFlow_of_mapsTo τ_or g_R hcomp (neg_lt_neg hk_t) hk_flow_V
    have hk_V : MapsTo (fun t ↦ β_seq (φ k) (δ - t)) (Icc 0 δ) (W₀ \ S) := fun t ht ↦
      ⟨hk_maps ⟨by linarith [ht.2], by linarith [ht.1]⟩,
        hβ_not (φ k) (δ - t) (by linarith [ht.2])⟩
    have hk_fc : IsLipFutureCausalCurveOn τ_or (fun t ↦ β_seq (φ k) (δ - t)) 0 δ := by
      have hrev := ((hβ_inext (φ k)).isLipPastCausalCurveOn le_rfl hδ_pos).reverse
      rwa [zero_add] at hrev
    have hlink_mid : ChronoLtIn τ_or (W₀ \ S) pNeg' (q_seq (φ k)) :=
      ((mem_chronoFutureIn_iff τ_or (W₀ \ S) pNeg' _).mp hk_δ).trans_isLipFutureCausalCurveOn
        hg hV hk_fc hk_V (by simp) (by simp [(hβ_inext (φ k)).zero_eq])
    exact not_mem_edgeSet_pushUp_contra hW₀_not hpNeg'_q hpPos'_q (hlink_mid.trans hq_to_pPos')
  · exact not_exists_unitSpeed_pastCausal_limit_crossing_of_isClosed hg τ_or g_R hcomp
      hS_cl hS_ac (by linarith : 0 < s₀ + 1) ⟨hs₀_pos, by linarith⟩
      (fun k ↦ (hβ_inext (φ k)).isLipPastCausalCurveOn le_rfl (by linarith))
      (fun k s hs ↦ hβ_not (φ k) s hs.1)
      (hβ_lim.isLipPastCausalCurveOn le_rfl (by linarith))
      (hunif (s₀ + 1) (by linarith)) hs₀_S

/-- For any closed acausal hypersurface `S`, `D⁺(S) ⊆ I⁻(D⁺(S))`. -/
theorem subset_chronoPastSet_futureCauchyDev_of_isClosed (hg : IsLorentzianMetric n g)
    {τ_or : TimeOrientation g} {S : Set X} (hS_cl : IsClosed S)
    (hS_ac : IsAcausalHypersurface τ_or S) :
    futureCauchyDev τ_or S ⊆ Lorentzian.chronoPastSet τ_or (futureCauchyDev τ_or S) := by
  intro q hq
  obtain ⟨g_R, -, hcomp⟩ := exists_complete_contMDiffRiemannianMetric (I := I) (M := X)
  obtain ⟨δ, hδ_pos, hδ⟩ :=
    exists_timelikeFlow_neg_mem_futureCauchyDev_of_mem hg τ_or g_R hcomp hS_cl hS_ac hq
  have hp_mem : timelikeFlow τ_or g_R (-(δ / 2)) q ∈ futureCauchyDev τ_or S :=
    hδ (δ / 2) ⟨(half_pos hδ_pos).le, half_lt_self hδ_pos⟩
  have hlt : Lorentzian.ChronoLt τ_or q (timelikeFlow τ_or g_R (-(δ / 2)) q) := by
    simpa only [timelikeFlow_zero] using
      chronoLt_timelikeFlow_of_lt τ_or g_R hcomp (neg_lt_zero.mpr (half_pos hδ_pos)) q
  exact (Lorentzian.mem_chronoPastSet_iff τ_or _ q).mpr ⟨_, hp_mem, hlt⟩

private theorem disjoint_futureCauchyDev_futureCauchyHorizon_of_isClosed
    (hg : IsLorentzianMetric n g) {τ_or : TimeOrientation g} {S : Set X} (hS_cl : IsClosed S)
    (hS_ac : IsAcausalHypersurface τ_or S) :
    Disjoint (futureCauchyDev τ_or S) (futureCauchyHorizon τ_or S) :=
  disjoint_left.mpr fun _ hx_dev hx_hor ↦
    ((mem_futureCauchyHorizon_iff τ_or S _).mp hx_hor).2
      (subset_chronoPastSet_futureCauchyDev_of_isClosed hg hS_cl hS_ac hx_dev)

/-- For any closed acausal hypersurface `S`, `S` is disjoint from its future Cauchy horizon
`H⁺(S)`. -/
theorem disjoint_self_futureCauchyHorizon_of_isClosed (hg : IsLorentzianMetric n g)
    {τ_or : TimeOrientation g} {S : Set X} (hS_cl : IsClosed S)
    (hS_ac : IsAcausalHypersurface τ_or S) :
    Disjoint S (futureCauchyHorizon τ_or S) :=
  (disjoint_futureCauchyDev_futureCauchyHorizon_of_isClosed hg hS_cl hS_ac).mono_left
    (subset_futureCauchyDev τ_or S)

/-- **Penrose's Cauchy horizon generator theorem (future)**: if `S` is a closed acausal
hypersurface and `q ∈ H⁺(S)`, then there exists a past-inextendible locally Lipschitz causal curve
`η` starting at `q` whose entire image `η([0, ∞))` lies in `H⁺(S)`. -/
theorem exists_pastInextendible_subset_futureCauchyHorizon (hg : IsLorentzianMetric n g)
    {τ_or : TimeOrientation g} {S : Set X} (hS_cl : IsClosed S)
    (hS_ac : IsAcausalHypersurface τ_or S) {q : X} (hq : q ∈ futureCauchyHorizon τ_or S) :
    ∃ η : ℝ → X, IsPastInextendibleLipCausalFrom τ_or q η ∧
      ∀ s ≥ 0, η s ∈ futureCauchyHorizon τ_or S := by
  have hq_mem := (mem_futureCauchyHorizon_iff τ_or S q).mp hq
  have hq_not_dev : q ∉ futureCauchyDev τ_or S :=
    (disjoint_futureCauchyDev_futureCauchyHorizon_of_isClosed hg hS_cl hS_ac).notMem_of_mem_right
      hq
  have hq_not_S : q ∉ S :=
    (disjoint_self_futureCauchyHorizon_of_isClosed hg hS_cl hS_ac).notMem_of_mem_right hq
  have hq_not_cl_past : q ∉ closure (Lorentzian.chronoPastSet τ_or S) := fun hmem ↦ hq_not_S <| by
    have hcl := closure_futureCauchyDev_inter_closure_chronoPastSet_subset hS_ac.isAcausal
      ⟨hq_mem.1, hmem⟩
    rwa [hS_cl.closure_eq] at hcl
  have hη_ex : ∃ η : ℝ → X, IsPastInextendibleLipCausalFrom τ_or q η ∧ ∀ s ≥ 0, η s ∉ S := by
    rw [mem_futureCauchyDev_iff] at hq_not_dev
    push Not at hq_not_dev
    exact hq_not_dev
  obtain ⟨η, hη, hη_not_S⟩ := hη_ex
  have hnot_cl_past : ∀ s ≥ 0, η s ∉ closure (Lorentzian.chronoPastSet τ_or S) := by
    by_contra hbad
    push Not at hbad
    let A : Set ℝ := {s : ℝ | s ∈ Ici 0 ∧ η s ∈ closure (Lorentzian.chronoPastSet τ_or S)}
    have hA_ne : A.Nonempty := hbad
    have hA_bdd : BddBelow A := ⟨0, fun _ hs ↦ hs.1⟩
    have hA_cl : IsClosed A :=
      hη.continuousOn.preimage_isClosed_of_isClosed isClosed_Ici isClosed_closure
    let s_star : ℝ := sInf A
    have hs_star_mem : s_star ∈ A := hA_cl.csInf_mem hA_ne hA_bdd
    have hs_star_pos : 0 < s_star := (mem_Ici.mp hs_star_mem.1).lt_of_ne' fun h0 ↦ by
      have hmem := hs_star_mem.2
      rw [h0, hη.zero_eq] at hmem
      exact hq_not_cl_past hmem
    have hIco_cl : ∀ s ∈ Ico 0 s_star, η s ∈ closure (futureCauchyDev τ_or S) := fun s hs ↦ by
      have hs_not_A : s ∉ A := notMem_of_lt_csInf hs.2 hA_bdd
      have hs_not_cl : η s ∉ closure (Lorentzian.chronoPastSet τ_or S) :=
        fun hmem ↦ hs_not_A ⟨hs.1, hmem⟩
      have hle : LipCausalLe τ_or (η s) q := hη.zero_eq ▸ hη.lipCausalLe le_rfl hs.1
      exact closure_futureCauchyDev_mem_of_lipCausalLe_not_mem_closure_chronoPastSet hg hS_ac
        hle hq_mem.1 hs_not_cl
    have hs_star_cl_dev : η s_star ∈ closure (futureCauchyDev τ_or S) := by
      have hs_star_in : s_star ∈ closure (Ico 0 s_star) := by
        rw [closure_Ico hs_star_pos.ne]
        exact right_mem_Icc.mpr hs_star_pos.le
      have hcont : ContinuousOn η (closure (Ico 0 s_star)) :=
        hη.continuousOn.mono (by rw [closure_Ico hs_star_pos.ne]; exact Icc_subset_Ici_self)
      have himg := hcont.image_closure (mem_image_of_mem η hs_star_in)
      have himg_sub : η '' Ico 0 s_star ⊆ closure (futureCauchyDev τ_or S) :=
        image_subset_iff.mpr hIco_cl
      exact (closure_mono himg_sub |>.trans_eq isClosed_closure.closure_eq) himg
    have hs_star_S : η s_star ∈ S := by
      have hcl := closure_futureCauchyDev_inter_closure_chronoPastSet_subset hS_ac.isAcausal
        ⟨hs_star_cl_dev, hs_star_mem.2⟩
      rwa [hS_cl.closure_eq] at hcl
    exact hη_not_S s_star hs_star_mem.1 hs_star_S
  refine ⟨η, hη, fun s hs ↦ (mem_futureCauchyHorizon_iff τ_or S (η s)).mpr ⟨?_, ?_⟩⟩
  · exact closure_futureCauchyDev_mem_of_lipCausalLe_not_mem_closure_chronoPastSet hg hS_ac
      (hη.zero_eq ▸ hη.lipCausalLe le_rfl hs) hq_mem.1 (hnot_cl_past s hs)
  · intro hmem
    obtain ⟨p, hp_dev, hsp⟩ := (Lorentzian.mem_chronoPastSet_iff τ_or _ _).mp hmem
    have hη_dev : η s ∈ futureCauchyDev τ_or S :=
      mem_futureCauchyDev_of_lipCausalLe_not_mem_chronoPastSet hg hS_ac hp_dev hsp.lipCausalLe
        (fun h ↦ hnot_cl_past s hs (subset_closure h))
    obtain ⟨t, ht_nn, ht_S⟩ :=
      (mem_futureCauchyDev_iff τ_or S (η s)).mp hη_dev (fun r ↦ η (s + r)) (hη.shift hs)
    exact hη_not_S (s + t) (add_nonneg hs ht_nn) ht_S

/-- **Penrose's Cauchy horizon generator theorem (past)**: if `S` is a closed acausal hypersurface
and `q ∈ H⁻(S)`, then there exists a future-inextendible locally Lipschitz causal curve `γ`
starting at `q` whose entire image `γ([0, ∞))` lies in `H⁻(S)`. -/
theorem exists_futureInextendible_subset_pastCauchyHorizon (hg : IsLorentzianMetric n g)
    {τ_or : TimeOrientation g} {S : Set X} (hS_cl : IsClosed S)
    (hS_ac : IsAcausalHypersurface τ_or S) {q : X} (hq : q ∈ pastCauchyHorizon τ_or S) :
    ∃ γ : ℝ → X, IsFutureInextendibleLipCausalFrom τ_or q γ ∧
      ∀ s ≥ 0, γ s ∈ pastCauchyHorizon τ_or S := by
  have hS_ac_rev : IsAcausalHypersurface (Lorentzian.reverseTimeOrientation τ_or) S :=
    (isAcausalHypersurface_iff (Lorentzian.reverseTimeOrientation τ_or) S).mpr
      ⟨(isAcausal_reverseTimeOrientation_iff τ_or S).mpr hS_ac.isAcausal, by
        rw [edgeSet_reverseTimeOrientation]; exact hS_ac.disjoint_edgeSet⟩
  have hq_rev : q ∈ futureCauchyHorizon (Lorentzian.reverseTimeOrientation τ_or) S := by
    rwa [futureCauchyHorizon_reverseTimeOrientation]
  obtain ⟨γ, hγ_past, hγ_sub⟩ :=
    exists_pastInextendible_subset_futureCauchyHorizon hg hS_cl hS_ac_rev hq_rev
  refine ⟨γ, ?_, fun s hs ↦ ?_⟩
  · have h := (isPastInextendibleLipCausalFrom_iff_reverseTimeOrientation
      (Lorentzian.reverseTimeOrientation τ_or) q γ).mp hγ_past
    rwa [Lorentzian.reverseTimeOrientation_involutive] at h
  · have hs_mem := hγ_sub s hs
    rwa [futureCauchyHorizon_reverseTimeOrientation] at hs_mem

end Generators

section MinkowskiWitness

private theorem minkowski_le_of_lipCausalLe {p₁ p₂ : ℝ × ℝ}
    (hp : LipCausalLe minkowskiTimeOrientation2 p₁ p₂) :
    p₁.2 - p₁.1 ≤ p₂.2 - p₂.1 ∧ p₁.2 + p₁.1 ≤ p₂.2 + p₂.1 := by
  rcases (lipCausalLe_iff minkowskiTimeOrientation2 p₁ p₂).mp hp with
    rfl | ⟨γ, a, b, hγ, rfl, rfl⟩
  · exact ⟨le_rfl, le_rfl⟩
  · have hbound : ∀ L : ℝ × ℝ →L[ℝ] ℝ,
        (∀ v : ℝ × ℝ, v.1 ^ 2 ≤ v.2 ^ 2 → 0 < v.2 → 0 ≤ L v) → L (γ a) ≤ L (γ b) := by
      intro L hL
      have hLm : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) 1 L := L.contDiff.contMDiff
      have hint := hγ.isLocalLipschitzCurveOn.integral_mfderiv_comp_eq_sub hγ.lt.le hLm
      have hmf : ∀ t,
          mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) L (γ t) (curveVelocity 𝓘(ℝ, ℝ × ℝ) γ t) =
            L (curveVelocity 𝓘(ℝ, ℝ × ℝ) γ t) := fun t ↦ by
        rw [mfderiv_eq_fderiv, L.hasFDerivAt.fderiv]; rfl
      have hint' : ∫ t in a..b, L (curveVelocity 𝓘(ℝ, ℝ × ℝ) γ t) = L (γ b) - L (γ a) := by
        simpa only [hmf] using hint
      have hle : 0 ≤ ∫ t in a..b, L (curveVelocity 𝓘(ℝ, ℝ × ℝ) γ t) := by
        rw [intervalIntegral.integral_of_le hγ.lt.le]
        refine setIntegral_nonneg_of_ae_restrict ?_
        filter_upwards [ae_mono (Measure.restrict_mono Ioc_subset_Icc_self le_rfl)
          ((isLipFutureCausalCurveOn_iff _ _ _ _).mp hγ).2.2] with t ⟨_, hfc⟩
        obtain ⟨h1, h2⟩ := (isFutureCausalVector_iff _ _ _).mp hfc
        rw [minkowskiMetric2_apply] at h1
        rw [minkowskiMetric2_apply, minkowskiTimeOrientation2_apply] at h2
        exact hL _ (by nlinarith) (by linarith)
      linarith
    refine ⟨hbound (ContinuousLinearMap.snd ℝ ℝ ℝ - ContinuousLinearMap.fst ℝ ℝ ℝ)
        fun v hsq hpos ↦ ?_,
      hbound (ContinuousLinearMap.snd ℝ ℝ ℝ + ContinuousLinearMap.fst ℝ ℝ ℝ)
        fun v hsq hpos ↦ ?_⟩
    · change 0 ≤ v.2 - v.1; nlinarith
    · change 0 ≤ v.2 + v.1; nlinarith

private theorem minkowski_lt_of_chronoLt {p₁ p₂ : ℝ × ℝ}
    (hp : Lorentzian.ChronoLt minkowskiTimeOrientation2 p₁ p₂) :
    p₁.2 - p₁.1 < p₂.2 - p₂.1 ∧ p₁.2 + p₁.1 < p₂.2 + p₂.1 := by
  obtain ⟨γ, a, b, hγ, rfl, rfl⟩ := (Lorentzian.chronoLt_iff _ _ _).mp hp
  have hbound : ∀ L : ℝ × ℝ →L[ℝ] ℝ,
      (∀ v : ℝ × ℝ, v.1 * v.1 - v.2 * v.2 < 0 → 0 * v.1 - 1 * v.2 < 0 → 0 < L v) →
      L (γ a) < L (γ b) := fun L hL ↦ by
    refine hγ.induction_on (P := fun u v ↦ L (γ u) < L (γ v)) (fun u v huv hsm hvel ↦ ?_)
      fun _ _ _ _ _ h₁ h₂ ↦ h₁.trans h₂
    have hcd : ContDiffOn ℝ ∞ γ (Icc u v) := contMDiffOn_iff_contDiffOn.mp hsm
    have hf_diff : DifferentiableOn ℝ (fun s ↦ L (γ s)) (Icc u v) :=
      (L.contDiff.comp_contDiffOn hcd).differentiableOn (by simp)
    refine strictMonoOn_of_deriv_pos (convex_Icc u v) hf_diff.continuousOn (fun t ht ↦ ?_)
      (left_mem_Icc.mpr huv.le) (right_mem_Icc.mpr huv.le) huv
    rw [interior_Icc] at ht
    have ht_cc : t ∈ Icc u v := Ioo_subset_Icc_self ht
    obtain ⟨h1, h2⟩ := (isFutureTimelikeVector_iff _ _ _).mp (hvel t ht_cc)
    rw [minkowskiMetric2_apply, curveVelocityWithin_eq_derivWithin] at h1
    rw [minkowskiMetric2_apply, minkowskiTimeOrientation2_apply,
      curveVelocityWithin_eq_derivWithin] at h2
    have hd_γ := (hcd.differentiableOn (by simp) t ht_cc).hasDerivWithinAt
    have hd_L : derivWithin (fun s ↦ L (γ s)) (Icc u v) t = L (derivWithin γ (Icc u v) t) :=
      (L.hasFDerivAt.comp_hasDerivWithinAt t hd_γ).derivWithin (uniqueDiffOn_Icc huv t ht_cc)
    rw [← derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2), hd_L]
    exact hL _ h1 h2
  exact ⟨hbound (ContinuousLinearMap.snd ℝ ℝ ℝ - ContinuousLinearMap.fst ℝ ℝ ℝ)
      fun v h1 h2 ↦ by change 0 < v.2 - v.1; nlinarith,
    hbound (ContinuousLinearMap.snd ℝ ℝ ℝ + ContinuousLinearMap.fst ℝ ℝ ℝ)
      fun v h1 h2 ↦ by change 0 < v.2 + v.1; nlinarith⟩

/-- Non-vacuity witness on punctured `2`-dimensional Minkowski space `U = ℝ² \ {(0, 1)}`:
the horizontal slice `S = {(x, 0) | x ∈ ℝ}` is a closed acausal hypersurface, `q = (1, 2)` lies on
its future Cauchy horizon `H⁺(S)`, and `q` starts a past-inextendible locally Lipschitz causal
curve contained entirely in `H⁺(S)`. -/
theorem exists_pastInextendible_futureCauchyHorizon_punctured_minkowski_witness :
    let U : Opens (ℝ × ℝ) :=
      ⟨({((0 : ℝ), (1 : ℝ))} : Set (ℝ × ℝ))ᶜ, isClosed_singleton.isOpen_compl⟩
    let S : Set U := {p : U | (p : ℝ × ℝ).2 = 0}
    let q : U := ⟨((1 : ℝ), (2 : ℝ)), by simp [U, Prod.ext_iff]⟩
    IsClosed S ∧
      IsAcausalHypersurface (restrictOpenTimeOrientation minkowskiTimeOrientation2 U) S ∧
      q ∈ futureCauchyHorizon (restrictOpenTimeOrientation minkowskiTimeOrientation2 U) S ∧
      ∃ η : ℝ → U,
        IsPastInextendibleLipCausalFrom (restrictOpenTimeOrientation minkowskiTimeOrientation2 U)
          q η ∧
        ∀ s ≥ 0,
          η s ∈ futureCauchyHorizon
            (restrictOpenTimeOrientation minkowskiTimeOrientation2 U) S := by
  intro U S q
  have hrank : 1 < Module.rank ℝ (ℝ × ℝ) := by
    rw [← Module.finrank_eq_rank]
    norm_num [Module.finrank_prod]
  let _ : PreconnectedSpace U := Subtype.preconnectedSpace
    (isConnected_compl_singleton_of_one_lt_rank hrank ((0 : ℝ), (1 : ℝ))).isPreconnected
  let τ_U := restrictOpenTimeOrientation minkowskiTimeOrientation2 U
  have hg_U : IsLorentzianMetric 1 (minkowskiMetric2.restrictOpenTangentSpace U) :=
    isLorentzianMetric_restrictOpenTangentSpace isLorentzianMetric_minkowskiMetric2 U
  obtain ⟨hτ, -, -⟩ := minkowski_snd_steepTemporal_and_wickMetric
  have htime : IsTimeFunction minkowskiTimeOrientation2 (Prod.snd : ℝ × ℝ → ℝ) :=
    IsTemporalFunction.isTimeFunction isLorentzianMetric_minkowskiMetric2 hτ.isTemporalFunction
  have htime_U : IsTimeFunction τ_U (Prod.snd ∘ Subtype.val : U → ℝ) :=
    isTimeFunction_restrictOpen_comp htime U
  have hS_cl : IsClosed S :=
    isClosed_singleton.preimage (continuous_snd.comp continuous_subtypeVal)
  have hS_ac : IsAcausalHypersurface τ_U S := isAcausalHypersurface_levelSet htime_U 0
  have hq_cl : q ∈ closure (futureCauchyDev τ_U S) := by
    rw [Metric.mem_closure_iff]
    intro δ hδ_pos
    let ε : ℝ := δ / 2
    have hε_pos : 0 < ε := half_pos hδ_pos
    let qε : U := ⟨(1 + ε, 2), by simp [U, Prod.ext_iff]⟩
    refine ⟨qε, ?_, ?_⟩
    · rw [mem_futureCauchyDev_iff]
      intro η hη
      by_contra hnone
      push Not at hnone
      have hη_le : ∀ s ≥ 0, LipCausalLe minkowskiTimeOrientation2 (η s : ℝ × ℝ) (1 + ε, 2) :=
        fun s hs ↦ lipCausalLe_subtypeVal (hη.zero_eq ▸ hη.lipCausalLe le_rfl hs)
      have hη_pos_t : ∀ s ≥ 0, 0 < (η s : ℝ × ℝ).2 := fun s hs ↦ by
        by_contra hle
        push Not at hle
        have hcont : ContinuousOn (fun r ↦ (η r : ℝ × ℝ).2) (Icc 0 s) :=
          continuous_snd.comp_continuousOn
            (continuous_subtypeVal.comp_continuousOn (hη.continuousOn.mono Icc_subset_Ici_self))
        have h0 : (η 0 : ℝ × ℝ).2 = 2 := by rw [hη.zero_eq]
        obtain ⟨r, hr, hr0⟩ :=
          intermediate_value_Icc' hs hcont ⟨hle, by linarith⟩
        exact hnone r hr.1 hr0
      let K₀ : Set (ℝ × ℝ) :=
        (Icc (-1 + ε) (3 + ε) ×ˢ Icc 0 2) ∩ {p : ℝ × ℝ | p.2 - p.1 ≤ 1 - ε}
      have hK₀ : IsCompact K₀ := (isCompact_Icc.prod isCompact_Icc).inter_right
        (isClosed_le (continuous_snd.sub continuous_fst) continuous_const)
      have h01_not : ((0 : ℝ), (1 : ℝ)) ∉ K₀ := fun hmem ↦ by
        have h1 : (1 : ℝ) - 0 ≤ 1 - ε := hmem.2
        linarith
      let K_U : Set U := Subtype.val ⁻¹' K₀
      have hK_U : IsCompact K_U := by
        rw [Topology.IsEmbedding.subtypeVal.isCompact_iff]
        have himg : (Subtype.val : U → ℝ × ℝ) '' K_U = K₀ :=
          Subtype.coe_image_of_subset fun p hp hp01 ↦ h01_not (hp01 ▸ hp)
        rwa [himg]
      have hmaps_K : MapsTo η (Ici 0) K_U := fun s hs ↦ by
        obtain ⟨hsub, hadd⟩ := minkowski_le_of_lipCausalLe (hη_le s hs)
        dsimp only at hsub hadd
        have ht_nn : 0 ≤ (η s : ℝ × ℝ).2 := (hη_pos_t s hs).le
        have ht_le : (η s : ℝ × ℝ).2 ≤ 2 := by linarith
        exact ⟨⟨⟨by linarith, by linarith⟩, ⟨ht_nn, ht_le⟩⟩, by
          change (η s : ℝ × ℝ).2 - (η s : ℝ × ℝ).1 ≤ 1 - ε
          linarith⟩
      exact not_mapsTo_isCompact_of_isPastInextendibleLipCausalFrom hg_U htime_U hK_U hη hmaps_K
    · show dist q qε < δ
      have hdist : dist q qε = ε := by
        change dist ((1 : ℝ), (2 : ℝ)) (1 + ε, 2) = ε
        rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_self, abs_zero,
          show (1 : ℝ) - (1 + ε) = -ε by ring, abs_neg, abs_of_pos hε_pos, max_eq_left hε_pos.le]
      rw [hdist]
      exact half_lt_self hδ_pos
  have hq_not_past : q ∉ Lorentzian.chronoPastSet τ_U (futureCauchyDev τ_U S) := by
    intro hmem
    obtain ⟨y, hy_dev, hqy⟩ := (Lorentzian.mem_chronoPastSet_iff τ_U _ _).mp hmem
    obtain ⟨hsub, hadd⟩ := minkowski_lt_of_chronoLt (chronoLt_subtypeVal hqy)
    have hq_eq : (q : ℝ × ℝ) = (1, 2) := rfl
    rw [hq_eq] at hsub hadd
    have hy_gt_2 : 2 < (y : ℝ × ℝ).2 := by linarith
    let η_X : ℝ → ℝ × ℝ :=
      fun r ↦ ((1 + r)⁻¹ * (y : ℝ × ℝ).1, 1 + (1 + r)⁻¹ * ((y : ℝ × ℝ).2 - 1))
    have hη_mem : ∀ r ≥ 0, η_X r ∈ (U : Set (ℝ × ℝ)) := fun r hr h01 ↦ by
      rw [mem_singleton_iff] at h01
      have h2 := congrArg Prod.snd h01
      have hpos1 : 0 < (1 + r)⁻¹ := inv_pos.mpr (by linarith)
      have hpos2 : 0 < (y : ℝ × ℝ).2 - 1 := by linarith
      dsimp only [η_X] at h2
      nlinarith
    let η : ℝ → U := fun r ↦ if hr : 0 ≤ r then ⟨η_X r, hη_mem r hr⟩ else y
    have hη_eq : EqOn (Subtype.val ∘ η) η_X (Ici 0) := fun r hr ↦ by
      simp only [Function.comp_apply, η, mem_Ici.mp hr, ↓reduceDIte]
    have hη_inext : IsPastInextendibleLipCausalFrom τ_U y η := by
      refine (isPastInextendibleLipCausalFrom_iff _ _ _).mpr ⟨?_, fun a b ha hab ↦ ?_, ?_⟩
      · exact Subtype.ext (by simp [η, η_X])
      · rw [isLipPastCausalCurveOn_restrictOpen_iff]
        have hX_past : IsLipPastCausalCurveOn minkowskiTimeOrientation2 η_X a b := by
          rw [isLipPastCausalCurveOn_iff_reverseTimeOrientation]
          have hsm : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ (fun t ↦ η_X (a + b - t)) (Icc a b) := by
            refine contMDiffOn_iff_contDiffOn.mpr ?_
            have hinv : ContDiffOn ℝ ∞ (fun t : ℝ ↦ (1 + (a + b - t))⁻¹) (Icc a b) :=
              (contDiff_const.add (contDiff_const.sub contDiff_id)).contDiffOn.inv
                fun t ht ↦ by simp only [id_eq]; linarith [ht.2]
            exact (hinv.mul contDiffOn_const).prodMk
              (contDiffOn_const.add (hinv.mul contDiffOn_const))
          have hfc : IsFutureCausalCurveOn minkowskiTimeOrientation2 (fun t ↦ η_X (a + b - t))
              a b := by
            refine .of_contMDiffOn hab hsm fun t ht ↦ ?_
            have hne : 1 + (a + b - t) ≠ 0 := by linarith [ht.2]
            have hlin : HasDerivAt (fun s : ℝ ↦ 1 + (a + b - s)) (-1) t := by
              simpa only [id_eq] using ((hasDerivAt_id t).const_sub (a + b)).const_add 1
            have hinv_d : HasDerivAt (fun s : ℝ ↦ (1 + (a + b - s))⁻¹)
                (-(-1) / (1 + (a + b - t)) ^ 2) t := hlin.inv hne
            have hinv_d' : HasDerivAt (fun s : ℝ ↦ (1 + (a + b - s))⁻¹)
                ((1 + (a + b - t)) ^ 2)⁻¹ t := by
              simpa only [neg_neg, div_eq_mul_inv, one_mul] using hinv_d
            have hd1 : HasDerivAt (fun s ↦ (1 + (a + b - s))⁻¹ * (y : ℝ × ℝ).1)
                (((1 + (a + b - t)) ^ 2)⁻¹ * (y : ℝ × ℝ).1) t := hinv_d'.mul_const _
            have hd2 : HasDerivAt (fun s ↦ 1 + (1 + (a + b - s))⁻¹ * ((y : ℝ × ℝ).2 - 1))
                (((1 + (a + b - t)) ^ 2)⁻¹ * ((y : ℝ × ℝ).2 - 1)) t := by
              simpa only [zero_add] using (hinv_d'.mul_const _).const_add 1
            have hd_pair : HasDerivWithinAt (fun s ↦ η_X (a + b - s))
                (((1 + (a + b - t)) ^ 2)⁻¹ * (y : ℝ × ℝ).1,
                  ((1 + (a + b - t)) ^ 2)⁻¹ * ((y : ℝ × ℝ).2 - 1)) (Icc a b) t :=
              (HasDerivAt.prodMk hd1 hd2).hasDerivWithinAt
            rw [isFutureCausalVector_iff, minkowskiMetric2_apply, minkowskiMetric2_apply,
              minkowskiTimeOrientation2_apply, curveVelocityWithin_eq_derivWithin,
              hd_pair.derivWithin (uniqueDiffOn_Icc hab t ht)]
            let c : ℝ := ((1 + (a + b - t)) ^ 2)⁻¹
            have hc_pos : 0 < c := inv_pos.mpr (sq_pos_of_pos (by linarith [ht.2]))
            have hdiff1 : 0 < ((y : ℝ × ℝ).2 - 1) - (y : ℝ × ℝ).1 := by linarith
            have hdiff2 : 0 < ((y : ℝ × ℝ).2 - 1) + (y : ℝ × ℝ).1 := by linarith
            refine ⟨?_, ?_⟩
            · change (c * (y : ℝ × ℝ).1) * (c * (y : ℝ × ℝ).1) -
                  (c * ((y : ℝ × ℝ).2 - 1)) * (c * ((y : ℝ × ℝ).2 - 1)) ≤ 0
              have hfac : (c * (y : ℝ × ℝ).1) * (c * (y : ℝ × ℝ).1) -
                    (c * ((y : ℝ × ℝ).2 - 1)) * (c * ((y : ℝ × ℝ).2 - 1)) =
                  -(c ^ 2 * ((((y : ℝ × ℝ).2 - 1) - (y : ℝ × ℝ).1) *
                    (((y : ℝ × ℝ).2 - 1) + (y : ℝ × ℝ).1))) := by ring
              rw [hfac]
              nlinarith [sq_pos_of_pos hc_pos, mul_pos hdiff1 hdiff2]
            · change 0 * (c * (y : ℝ × ℝ).1) - 1 * (c * ((y : ℝ × ℝ).2 - 1)) < 0
              nlinarith
          have hfc' := isLipFutureCausalCurveOn_reverse_reverseTimeOrientation
            hfc.isLipFutureCausalCurveOn
          exact hfc'.congr fun t _ ↦ by ring_nf
        exact hX_past.congr (hη_eq.mono fun t ht ↦ ha.trans ht.1)
      · rintro ⟨p, hp⟩
        have hp_X : Tendsto (Subtype.val ∘ η) atTop (𝓝 (p : ℝ × ℝ)) :=
          continuous_subtypeVal.continuousAt.tendsto.comp hp
        have h01_X : Tendsto η_X atTop (𝓝 ((0 : ℝ), (1 : ℝ))) := by
          have hinv : Tendsto (fun r : ℝ ↦ (1 + r)⁻¹) atTop (𝓝 0) :=
            tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_left atTop 1 tendsto_id)
          simpa only [nhds_prod_eq, zero_mul, add_zero] using
            (hinv.mul_const (y : ℝ × ℝ).1).prodMk
              ((tendsto_const_nhds (x := (1 : ℝ))).add (hinv.mul_const ((y : ℝ × ℝ).2 - 1)))
        have hp_eq : Tendsto (Subtype.val ∘ η) atTop (𝓝 ((0 : ℝ), (1 : ℝ))) :=
          h01_X.congr' (eventually_atTop.mpr ⟨0, fun r hr ↦ (hη_eq hr).symm⟩)
        have heq := tendsto_nhds_unique hp_X hp_eq
        exact p.property (by simp [U, heq])
    obtain ⟨s, hs_nn, hs_S⟩ := (mem_futureCauchyDev_iff τ_U S y).mp hy_dev η hη_inext
    have hs_eq : (η s : ℝ × ℝ).2 = 1 + (1 + s)⁻¹ * ((y : ℝ × ℝ).2 - 1) := by
      have h := congrArg Prod.snd (hη_eq hs_nn)
      simpa only [Function.comp_apply] using h
    have hs_zero : (η s : ℝ × ℝ).2 = 0 := hs_S
    have hpos1 : 0 < (1 + s)⁻¹ := inv_pos.mpr (by linarith)
    have hpos2 : 0 < (y : ℝ × ℝ).2 - 1 := by linarith
    nlinarith
  refine ⟨hS_cl, hS_ac, (mem_futureCauchyHorizon_iff τ_U S q).mpr ⟨hq_cl, hq_not_past⟩,
    exists_pastInextendible_subset_futureCauchyHorizon hg_U hS_cl hS_ac
      ((mem_futureCauchyHorizon_iff τ_U S q).mpr ⟨hq_cl, hq_not_past⟩)⟩

end MinkowskiWitness

end Manifold

end

/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Geometry.GeometricFlowsMinMax.FlowConvergence
public import PaperLib.Geometry.GeometricFlowsMinMax.FlowGluing

import Mathlib.Order.Zorn

/-!
# Bounded-Curvature Smooth Extension, Gluing, and Conditional Reduction of Hamilton (1982)

Completes the bounded-curvature smooth extension, smooth Ricci-flow gluing, and maximal-flow
conditional reduction for Hamilton's 1982 Positive-Ricci 3-Manifold Theorem:

1. `hamilton_bounded_ricci_shi_bounds_Ico`: uniform higher-derivative bounds
   `|∇^m Ric_{g(t)}|² ≤ M_m` on `Ico a b` under bounded Ricci curvature in dimension 3.
2. `exists_smooth_extension_and_glue_of_bounded_ricci`: on a compact boundaryless 3-manifold,
   any smooth Ricci flow `g₁` on `Ico a b` with uniformly bounded Ricci curvature extends smoothly
   as `t → b⁻` to a smooth Riemannian metric `g_b`, and glues smoothly to ANY smooth Ricci flow
   `g₂` on `Ico b c` with `g₂ b = g_b`.
3. `IsSmoothRicciFlowOn.time_shift` and `ricci_flow_finite_extinction_bound`: time translation and
   Riccati finite-extinction bound `T ≤ 3 / (2 * R_min)` under positive initial scalar curvature.
4. `hamilton_positive_ricci_of_short_time_existence`: assuming only short-time smooth Ricci flow
   existence from every smooth initial metric, Zorn's lemma produces a maximal smooth Ricci flow
   whose scalar curvature blows up in finite time, and
   `hamilton_ricci_flow_spherical_space_form_three` concludes that `M` carries a smooth spherical
   space form structure (matching `IsSmoothSphericalSpaceForm I M 3`).
-/

open Bundle CovariantDerivative FiberBundle Filter Manifold Metric Module Set
open scoped ContDiff RealInnerProductSpace Topology

public noncomputable section

namespace TauCeti.Manifold

/-! ### 1. Bounded-Curvature Smooth Extension and Gluing in Dimension 3 -/

private theorem clm_bilin_ext {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (b_E : Module.Basis (Fin (finrank ℝ E)) ℝ E)
    {f₁ f₂ : E →L[ℝ] E →L[ℝ] ℝ} (hf : ∀ i j, f₁ (b_E i) (b_E j) = f₂ (b_E i) (b_E j)) :
    f₁ = f₂ := by
  have h1 : ∀ i, f₁ (b_E i) = f₂ (b_E i) := fun i ↦
    ContinuousLinearMap.ext fun v ↦ LinearMap.congr_fun (b_E.ext fun j ↦ hf i j) v
  exact ContinuousLinearMap.ext fun u ↦ LinearMap.congr_fun (b_E.ext h1) u

private theorem dualBasis_sum_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (b_E : Module.Basis (Fin (finrank ℝ E)) ℝ E)
    (c : Fin (finrank ℝ E) → Fin (finrank ℝ E) → ℝ) (i₀ j₀ : Fin (finrank ℝ E)) :
    (∑ i, ∑ j, c i j • ((b_E.coord i).toContinuousLinearMap.smulRight
      (b_E.coord j).toContinuousLinearMap)) (b_E i₀) (b_E j₀) = c i₀ j₀ := by
  simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply,
    ContinuousLinearMap.smulRight_apply, LinearMap.coe_toContinuousLinearMap',
    Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply, smul_eq_mul]
  rw [Finset.sum_eq_single i₀, Finset.sum_eq_single j₀]
  · simp
  · intro j _ hj; simp [hj]
  · intro h; exact absurd (Finset.mem_univ j₀) h
  · intro i _ hi; exact Finset.sum_eq_zero fun j _ ↦ by simp [hi]
  · intro h; exact absurd (Finset.mem_univ i₀) h

private theorem tendstoUniformlyOn_sum {E W ι : Type*} [NormedAddCommGroup W]
    (s : Finset ι) {F : Filter ℝ} (f : ι → ℝ → E → W) (l : ι → E → W) (K : Set E)
    (hf : ∀ i ∈ s, TendstoUniformlyOn (f i) (l i) F K) :
    TendstoUniformlyOn (fun t w ↦ ∑ i ∈ s, f i t w) (fun w ↦ ∑ i ∈ s, l i w) F K := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simpa only [Finset.sum_empty] using
        (Metric.tendstoUniformlyOn_iff.mpr fun ε hε ↦
          Eventually.of_forall fun _ _ _ ↦ by simpa using hε :
            TendstoUniformlyOn (fun _ _ ↦ (0 : W)) (fun _ ↦ 0) F K)
  | insert a' s' ha' ih =>
      simp only [Finset.sum_insert ha']
      exact (hf a' (Finset.mem_insert_self a' s')).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

section BoundedCurvatureExtension

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless]

/-- **Uniform Shi bounds on `[a, b)` under bounded Ricci curvature**:
if `g` is a smooth 3D Ricci flow on `Ico a b` (`a < b`) with `|Ric_{g(t)}|² ≤ K²` on `Ico a b`,
then every `|∇^m Ric_{g(t)}|²` is uniformly bounded on `Ico a b × M`. -/
theorem hamilton_bounded_ricci_shi_bounds_Ico
    (hdim : finrank ℝ E = 3)
    {g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    {a b K : ℝ} (hab : a < b)
    (hg : IsSmoothRicciFlowOn g (Ico a b))
    (hRic : ∀ t ∈ Ico a b, ∀ x : M, metricRicciNormSq (g t) x ≤ K ^ 2) :
    ∀ m : ℕ, ∃ M_m > 0, ∀ t ∈ Ico a b, ∀ x : M,
      metricIteratedRicciNormSq (g t) m x ≤ M_m := by
  let t_mid : ℝ := (a + b) / 2
  have ha_mid : a ≤ t_mid := by dsimp only [t_mid]; linarith
  have hmid_b : t_mid < b := by dsimp only [t_mid]; linarith
  have hglob := hg.shi_global_estimate_dim_three ha_mid hmid_b hdim
    (fun t ht x ↦ hRic t ⟨ht.1, lt_of_le_of_lt ht.2 hmid_b⟩ x)
  let δ : ℝ := (b - a) / 2
  have hδ : 0 < δ := half_pos (sub_pos.mpr hab)
  intro m
  obtain ⟨C_lo, hClo_pos, hClo_bd⟩ := hglob m
  let C_hi : ℝ := shiInteriorBound K δ m / δ ^ m
  have hChi_pos : 0 < C_hi := div_pos (shiInteriorBound_pos K δ m) (pow_pos hδ m)
  refine ⟨max C_lo C_hi, lt_max_of_lt_left hClo_pos, fun t ht x ↦ ?_⟩
  by_cases hle : t ≤ t_mid
  · exact le_trans (hClo_bd t ⟨ht.1, hle⟩ x) (le_max_left _ _)
  · have hlt : t_mid < t := not_le.mp hle
    let a' : ℝ := t - δ
    have ha_le : a ≤ a' := by dsimp only [a', δ, t_mid] at hlt ⊢; linarith
    have ha'_lt : a' < t := by dsimp only [a']; linarith
    have hshift : IsSmoothRicciFlowOn g (Ico a' b) := hg.mono (Ico_subset_Ico ha_le le_rfl)
    have hshi := hshift.shi_interior_estimate_of_pos_dim_three ha'_lt.le ht.2 hdim
      (fun s hs y ↦ hRic s ⟨le_trans ha_le hs.1, lt_of_le_of_lt hs.2 ht.2⟩ y)
      m ⟨ha'_lt, le_rfl⟩ x
    have hdiff : t - a' = δ := by dsimp only [a']; ring
    rw [hdiff] at hshi
    exact le_trans hshi (le_max_right _ _)

omit [CompactSpace M] [I.Boundaryless] in
/-- Helper: continuity of `s ↦ metricRicciCLM (g s) x v w` on `Ico a c` for a jointly smooth
metric family on `Ico a c ×ˢ Set.univ`. -/
private theorem continuousOn_metricRicciCLM_apply_Ico
    {g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    {a c : ℝ} (hac : a < c)
    (hg : ContMDiffOn (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun q : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ)
        q.2 ((g q.1).inner q.2)) (Ico a c ×ˢ Set.univ))
    (x : M) (v w : TangentSpace I x) :
    ContinuousOn (fun s ↦ metricRicciCLM (g s) x v w) (Ico a c) := by
  let F := E →L[ℝ] E →L[ℝ] ℝ
  let V := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ
  have htot := continuousOn_metricRicciCLM_Ico hac hg
  have hslice : ContinuousOn (fun s : ℝ ↦ TotalSpace.mk' F (E := V) x (metricRicciCLM (g s) x))
      (Ico a c) :=
    htot.comp (continuous_id.prodMk continuous_const).continuousOn
      (fun s hs ↦ ⟨hs, mem_univ x⟩)
  let eB := trivializationAt F V x
  have hx_base : x ∈ eB.baseSet := mem_baseSet_trivializationAt F V x
  have htriv : ContinuousOn (fun s : ℝ ↦ (eB (TotalSpace.mk' F (E := V) x
      (metricRicciCLM (g s) x))).2) (Ico a c) := fun s hs ↦ by
    have hmem : TotalSpace.mk' F (E := V) x (metricRicciCLM (g s) x) ∈ eB.source := by
      rw [eB.mem_source]; exact hx_base
    have heB_at : ContinuousAt (fun p : TotalSpace F V ↦ (eB p).2)
        (TotalSpace.mk' F (E := V) x (metricRicciCLM (g s) x)) :=
      continuousAt_snd.comp (eB.continuousOn.continuousAt (eB.open_source.mem_nhds hmem))
    exact ContinuousAt.comp_continuousWithinAt
      (g := fun p : TotalSpace F V ↦ (eB p).2)
      (f := fun r : ℝ ↦ TotalSpace.mk' F (E := V) x (metricRicciCLM (g r) x))
      heB_at (hslice s hs)
  let e := trivializationAt E (TangentSpace I) x
  let vE : E := (e ⟨x, v⟩).2
  let wE : E := (e ⟨x, w⟩).2
  let ev : F →L[ℝ] ℝ :=
    (ContinuousLinearMap.apply ℝ ℝ wE).comp (ContinuousLinearMap.apply ℝ (E →L[ℝ] ℝ) vE)
  have hx_t : x ∈ e.baseSet := mem_baseSet_trivializationAt E (TangentSpace I) x
  have hsymm_eq (u : E) : tangentCoordChange I x x x u = e.symm x u := by
    rw [← e.symmL_apply (R := ℝ) hx_t,
      TangentBundle.symmL_trivializationAt_eq_core (mem_chart_source H x)]
    rfl
  exact (ev.continuous.comp_continuousOn htriv).congr fun s _ ↦ by
    symm
    change (eB ⟨x, metricRicciCLM (g s) x⟩).2 vE wE = metricRicciCLM (g s) x v w
    rw [Bundle.trivializationAt_bilinearForm_apply (mem_chart_source H x),
      hsymm_eq vE, hsymm_eq wE, e.symm_apply_apply_mk hx_t v, e.symm_apply_apply_mk hx_t w]

omit [CompactSpace M] [I.Boundaryless] in
/-- Congruence helper for the pointwise Ricci flow derivative equation. -/
private theorem hasDerivAt_ricciFlow_congr
    {g₁ g₂ : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    {t : ℝ} {x : M} {v w : TangentSpace I x}
    (hev : (fun s ↦ (g₁ s).inner x v w) =ᶠ[𝓝 t] fun s ↦ (g₂ s).inner x v w)
    (heq : g₁ t = g₂ t)
    (h : let _ : T2Space (WithMetric (g₂ t)) := (WithMetric.homeomorph (g₂ t)).symm.t2Space
      HasDerivAt (fun s ↦ (g₂ s).inner x v w)
        (-2 * (leviCivitaConnection I (WithMetric (g₂ t))).ricciTensor
          (WithMetric.toWithMetric (g₂ t) x)
          (mfderiv I I (WithMetric.toWithMetric (g₂ t)) x v)
          (mfderiv I I (WithMetric.toWithMetric (g₂ t)) x w)) t) :
    let _ : T2Space (WithMetric (g₁ t)) := (WithMetric.homeomorph (g₁ t)).symm.t2Space
    HasDerivAt (fun s ↦ (g₁ s).inner x v w)
      (-2 * (leviCivitaConnection I (WithMetric (g₁ t))).ricciTensor
        (WithMetric.toWithMetric (g₁ t) x)
        (mfderiv I I (WithMetric.toWithMetric (g₁ t)) x v)
        (mfderiv I I (WithMetric.toWithMetric (g₁ t)) x w)) t := by
  refine (h.congr_of_eventuallyEq hev).congr_deriv ?_
  simp only [← ricciTensor_toNondegenerateMetric_eq_withMetric,
    ← metricRicciCLM_eq_toNondegenerateMetric, heq]

omit [CompactSpace M] [I.Boundaryless] in
/-- Pointwise Ricci flow ODE `HasDerivAt` for the glued metric family across `t = b`. -/
private theorem glued_ricci_flow_hasDerivAt
    {g₁ g₂ : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    {g_b : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    {a b c : ℝ} (hab : a < b) (hbc : b < c)
    (hg₁ : IsSmoothRicciFlowOn g₁ (Ico a b))
    (hg₂ : IsSmoothRicciFlowOn g₂ (Ico b c)) (hg₂b : g₂ b = g_b)
    (hlim_g_b : ∀ (x : M) (u v : TangentSpace I x),
      Tendsto (fun t ↦ (g₁ t).inner x u v) (𝓝[<] b) (𝓝 (g_b.inner x u v)))
    (hlim_ric_b : ∀ (x : M) (u v : TangentSpace I x),
      Tendsto (fun t ↦ metricRicciCLM (g₁ t) x u v) (𝓝[<] b)
        (𝓝 (metricRicciCLM g_b x u v))) :
    ∀ t ∈ Ico a c, ∀ (x : M) (v w : TangentSpace I x),
      let g_glue (s : ℝ) := if s < b then g₁ s else g₂ s
      let _ : T2Space (WithMetric (g_glue t)) := (WithMetric.homeomorph (g_glue t)).symm.t2Space
      HasDerivAt (fun s ↦ (g_glue s).inner x v w)
        (-2 * (leviCivitaConnection I (WithMetric (g_glue t))).ricciTensor
          (WithMetric.toWithMetric (g_glue t) x)
          (mfderiv I I (WithMetric.toWithMetric (g_glue t)) x v)
          (mfderiv I I (WithMetric.toWithMetric (g_glue t)) x w)) t := by
  intro t ht x v w
  let g_glue (s : ℝ) := if s < b then g₁ s else g₂ s
  rcases lt_trichotomy t b with hlt | heq | hgt
  · exact hasDerivAt_ricciFlow_congr
      (by filter_upwards [isOpen_Iio.mem_nhds hlt] with s hs; simp [Set.mem_Iio.mp hs])
      (by simp [hlt]) (hg₁.flow t ⟨ht.1, hlt⟩ x v w)
  · subst t
    have hgb_eq : g_glue b = g_b := by simp only [g_glue, lt_self_iff_false, ↓reduceIte, hg₂b]
    dsimp only
    rw [← ricciTensor_toNondegenerateMetric_eq_withMetric,
      ← metricRicciCLM_eq_toNondegenerateMetric]
    change HasDerivAt (fun s ↦ (g_glue s).inner x v w)
      (-2 * metricRicciCLM (g_glue b) x v w) b
    have hcont_f : ContinuousOn (fun s ↦ (g_glue s).inner x v w) (Ioo a c) := by
      intro t₀ ht₀
      rcases lt_trichotomy t₀ b with hlt | heq₀ | hgt
      · have hev : (fun s ↦ (g_glue s).inner x v w) =ᶠ[𝓝 t₀]
            fun s ↦ (g₁ s).inner x v w := by
          filter_upwards [isOpen_Iio.mem_nhds hlt] with s hs
          simp [g_glue, Set.mem_Iio.mp hs]
        exact ((hg₁.flow t₀ ⟨ht₀.1.le, hlt⟩ x v w).continuousAt.congr hev.symm
          ).continuousWithinAt
      · subst t₀
        have hleft : Tendsto (fun s ↦ (g_glue s).inner x v w) (𝓝[<] b)
            (𝓝 ((g_glue b).inner x v w)) := by
          rw [hgb_eq]
          refine (hlim_g_b x v w).congr' ?_
          filter_upwards [self_mem_nhdsWithin] with s hs; simp [g_glue, Set.mem_Iio.mp hs]
        have hright : Tendsto (fun s ↦ (g_glue s).inner x v w) (𝓝[≥] b)
            (𝓝 ((g_glue b).inner x v w)) := by
          have hr : Tendsto (fun s ↦ (g₂ s).inner x v w) (𝓝[≥] b) (𝓝 ((g₂ b).inner x v w)) :=
            (hg₂.flow b (left_mem_Ico.mpr hbc) x v w).continuousAt.tendsto.mono_left
              nhdsWithin_le_nhds
          rw [hgb_eq, ← hg₂b]
          refine hr.congr' ?_
          filter_upwards [self_mem_nhdsWithin] with s hs; simp [g_glue, not_lt.mpr hs]
        have hboth : Tendsto (fun s ↦ (g_glue s).inner x v w) (𝓝 b)
            (𝓝 ((g_glue b).inner x v w)) := by
          rw [← nhdsLT_sup_nhdsGE b]; exact hleft.sup hright
        exact hboth.mono_left nhdsWithin_le_nhds
      · have hev : (fun s ↦ (g_glue s).inner x v w) =ᶠ[𝓝 t₀]
            fun s ↦ (g₂ s).inner x v w := by
          filter_upwards [isOpen_Ioi.mem_nhds hgt] with s hs
          simp [g_glue, not_lt.mpr (Set.mem_Ioi.mp hs).le]
        exact ((hg₂.flow t₀ ⟨hgt.le, ht₀.2⟩ x v w).continuousAt.congr hev.symm
          ).continuousWithinAt
    have hcont_f' : ContinuousOn (fun s ↦ -2 * metricRicciCLM (g_glue s) x v w) (Ioo a c) := by
      have hric1 : ContinuousOn (fun s ↦ metricRicciCLM (g₁ s) x v w) (Ico a b) :=
        continuousOn_metricRicciCLM_apply_Ico hab hg₁.smooth x v w
      have hric2 : ContinuousOn (fun s ↦ metricRicciCLM (g₂ s) x v w) (Ico b c) :=
        continuousOn_metricRicciCLM_apply_Ico hbc hg₂.smooth x v w
      refine continuousOn_const.mul fun t₀ ht₀ ↦ ?_
      rcases lt_trichotomy t₀ b with hlt | heq₀ | hgt
      · have hev : (fun s ↦ metricRicciCLM (g_glue s) x v w) =ᶠ[𝓝 t₀]
            fun s ↦ metricRicciCLM (g₁ s) x v w := by
          filter_upwards [isOpen_Iio.mem_nhds hlt] with s hs
          simp [g_glue, Set.mem_Iio.mp hs]
        have hmem := Filter.mem_of_superset (isOpen_Ioo.mem_nhds ⟨ht₀.1, hlt⟩)
          Ioo_subset_Ico_self
        exact ((hric1.continuousAt hmem).congr hev.symm).continuousWithinAt
      · subst t₀
        have hleft : Tendsto (fun s ↦ metricRicciCLM (g_glue s) x v w) (𝓝[<] b)
            (𝓝 (metricRicciCLM (g_glue b) x v w)) := by
          rw [hgb_eq]
          refine (hlim_ric_b x v w).congr' ?_
          filter_upwards [self_mem_nhdsWithin] with s hs; simp [g_glue, Set.mem_Iio.mp hs]
        have hright : Tendsto (fun s ↦ metricRicciCLM (g_glue s) x v w) (𝓝[≥] b)
            (𝓝 (metricRicciCLM (g_glue b) x v w)) := by
          have hr : Tendsto (fun s ↦ metricRicciCLM (g₂ s) x v w) (𝓝[≥] b)
              (𝓝 (metricRicciCLM (g₂ b) x v w)) :=
            (hric2 b (left_mem_Ico.mpr hbc)).mono_left
              (nhdsWithin_le_iff.mpr (Ico_mem_nhdsGE hbc))
          rw [hgb_eq, ← hg₂b]
          refine hr.congr' ?_
          filter_upwards [self_mem_nhdsWithin] with s hs; simp [g_glue, not_lt.mpr hs]
        have hboth : Tendsto (fun s ↦ metricRicciCLM (g_glue s) x v w) (𝓝 b)
            (𝓝 (metricRicciCLM (g_glue b) x v w)) := by
          rw [← nhdsLT_sup_nhdsGE b]; exact hleft.sup hright
        exact hboth.mono_left nhdsWithin_le_nhds
      · have hev : (fun s ↦ metricRicciCLM (g_glue s) x v w) =ᶠ[𝓝 t₀]
            fun s ↦ metricRicciCLM (g₂ s) x v w := by
          filter_upwards [isOpen_Ioi.mem_nhds hgt] with s hs
          simp [g_glue, not_lt.mpr (Set.mem_Ioi.mp hs).le]
        have hmem := Filter.mem_of_superset (isOpen_Ioo.mem_nhds ⟨hgt, ht₀.2⟩)
          Ioo_subset_Ico_self
        exact ((hric2.continuousAt hmem).congr hev.symm).continuousWithinAt
    refine hasDerivAt_of_continuousOn_off_point isOpen_Ioo ⟨hab, hbc⟩ hcont_f hcont_f' ?_
    intro s hs hne
    rw [metricRicciCLM_eq_toNondegenerateMetric,
      ricciTensor_toNondegenerateMetric_eq_withMetric]
    by_cases hlt : s < b
    · exact hasDerivAt_ricciFlow_congr
        (by filter_upwards [isOpen_Iio.mem_nhds hlt] with r hr
            simp [g_glue, Set.mem_Iio.mp hr])
        (by simp [g_glue, hlt]) (hg₁.flow s ⟨hs.1.le, hlt⟩ x v w)
    · have hgt : b < s := lt_of_le_of_ne (not_lt.mp hlt) hne.symm
      exact hasDerivAt_ricciFlow_congr
        (by filter_upwards [isOpen_Ioi.mem_nhds hgt] with r hr
            simp [g_glue, not_lt.mpr (Set.mem_Ioi.mp hr).le])
        (by simp [g_glue, not_lt.mpr hgt.le]) (hg₂.flow s ⟨hgt.le, hs.2⟩ x v w)
  · exact hasDerivAt_ricciFlow_congr
      (by filter_upwards [isOpen_Ioi.mem_nhds hgt] with s hs
          simp [not_lt.mpr (Set.mem_Ioi.mp hs).le])
      (by simp [not_lt.mpr hgt.le]) (hg₂.flow t ⟨hgt.le, ht.2⟩ x v w)

omit [T2Space M] [CompactSpace M] [I.Boundaryless] in
/-- Expand `gm.toNondegenerateMetric.chartMetric x₀ w` in the dual basis of `b_E`. -/
private theorem chartMetric_eq_sum_localFrame
    (gm : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (x₀ : M) (b_E : Module.Basis (Fin (finrank ℝ E)) ℝ E)
    {w : E} (hw : w ∈ (extChartAt I x₀).target) :
    gm.toNondegenerateMetric.chartMetric x₀ w =
      ∑ i : Fin (finrank ℝ E), ∑ j : Fin (finrank ℝ E),
        gm.inner ((extChartAt I x₀).symm w)
          ((trivializationAt E (TangentSpace I) x₀).localFrame b_E i ((extChartAt I x₀).symm w))
          ((trivializationAt E (TangentSpace I) x₀).localFrame b_E j ((extChartAt I x₀).symm w)) •
        ((b_E.coord i).toContinuousLinearMap.smulRight (b_E.coord j).toContinuousLinearMap) := by
  refine clm_bilin_ext b_E fun i₀ j₀ ↦ ?_
  have h1 := gm.toNondegenerateMetric.chartMetric_extChartAt_apply_basis b_E
    ((extChartAt I x₀).map_target hw) i₀ j₀
  rw [(extChartAt I x₀).right_inv hw] at h1
  rw [h1.trans (gm.toNondegenerateMetric_apply _ _ _), dualBasis_sum_apply]

omit [CompactSpace M] in
/-- Local uniform convergence of all spatial jets of `chartMetric x₀` as `t → b⁻`. -/
private theorem glued_chartMetric_tendstoUniformlyOn
    {g₁ : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    {g_b : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    {tmap τmap : ℝ → ℝ} {h_tilde : ℝ → (x : M) → CovForm I M 1 x} {b : ℝ}
    (hg_tilde_sm :
      ContMDiffOn (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
        (fun q : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
          (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
          q.2 ((g₁ (tmap q.1)).inner q.2)) (Ioi (0 : ℝ) ×ˢ Set.univ))
    (hderiv_tilde : ∀ τ > (0 : ℝ), ∀ (x : M) (u v : TangentSpace I x),
      HasDerivAt (fun s ↦ (g₁ (tmap s)).inner x u v) (h_tilde τ x u v) τ)
    (hh_sm : ∀ τ ≥ (1 : ℝ),
      ContMDiff I (I.prod 𝓘(ℝ, CovFormModel E 1)) ∞ (covFormSection I M 1 (h_tilde τ)))
    (hh_exp : ∀ k : ℕ, ∃ Ck > 0, ∃ δk > 0, ∀ τ ≥ (1 : ℝ), ∀ x : M,
      metricCovFormNormSq (g₁ (tmap τ)) (1 + k)
        (metricIteratedCovDeriv (g₁ (tmap τ)) 1 k (h_tilde τ)) x ≤ Ck * Real.exp (-δk * τ))
    (hlim_g : ∀ (x : M) (u v : TangentSpace I x),
      Tendsto (fun τ ↦ (g₁ (tmap τ)).inner x u v) atTop (𝓝 (g_b.inner x u v)))
    (hτmap_tendsto : Tendsto τmap (𝓝[<] b) atTop)
    (htmap_τmap : ∀ t < b, tmap (τmap t) = t)
    (x₀ : M) (q : ℕ) {z : E} (hz : z ∈ (extChartAt I x₀).target) :
    ∃ r > 0, Metric.closedBall z r ⊆ (extChartAt I x₀).target ∧
      TendstoUniformlyOn
        (fun t w ↦ iteratedFDeriv ℝ q ((g₁ t).toNondegenerateMetric.chartMetric x₀) w)
        (fun w ↦ iteratedFDeriv ℝ q (g_b.toNondegenerateMetric.chartMetric x₀) w)
        (𝓝[<] b) (Metric.closedBall z r) := by
  let b_E := Module.finBasis ℝ E
  let e := trivializationAt E (TangentSpace I) x₀
  let y : E → M := (extChartAt I x₀).symm
  let U : Set E := (extChartAt I x₀).target
  have hU_open : IsOpen U := isOpen_extChartAt_target x₀
  let G_of (gm : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)) :
      E → E →L[ℝ] E →L[ℝ] ℝ := gm.toNondegenerateMetric.chartMetric x₀
  have hG_decomp (gm : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
      {w : E} (hw : w ∈ U) := chartMetric_eq_sum_localFrame gm x₀ b_E hw
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU_open z hz
  refine ⟨r / 2, half_pos hr,
    Subset.trans (Metric.closedBall_subset_ball (half_lt_self hr)) hball, ?_⟩
  let K : Set E := Metric.closedBall z (r / 2)
  have hKU : K ⊆ U := Subset.trans (Metric.closedBall_subset_ball (half_lt_self hr)) hball
  have hcomp_unif (i j : Fin (finrank ℝ E)) :
      TendstoUniformlyOn
        (fun t w ↦ iteratedFDeriv ℝ q
          (fun w' ↦ (g₁ t).inner (y w') (e.localFrame b_E i (y w'))
            (e.localFrame b_E j (y w'))) w)
        (fun w ↦ iteratedFDeriv ℝ q
          (fun w' ↦ g_b.inner (y w') (e.localFrame b_E i (y w'))
            (e.localFrame b_E j (y w'))) w)
        (𝓝[<] b) K := by
    let K' : Set E := Metric.closedBall z (3 * r / 4)
    have hK' : IsCompact K' := isCompact_closedBall z (3 * r / 4)
    have hK'U : K' ⊆ U :=
      Subset.trans (Metric.closedBall_subset_ball (by linarith)) hball
    have hK_int : K ⊆ Metric.ball z (3 * r / 4) :=
      Metric.closedBall_subset_ball (by linarith)
    have hball_sub : Metric.ball z (3 * r / 4) ⊆ K' := Metric.ball_subset_closedBall
    have hfn_cd (τ : ℝ) (hτ : 1 ≤ τ) :
        ContDiffOn ℝ ∞ (fun w' ↦ (g₁ (tmap τ)).inner (y w') (e.localFrame b_E i (y w'))
          (e.localFrame b_E j (y w'))) (Metric.ball z (3 * r / 4)) :=
      (contDiffOn_chartMetric_joint (g := fun s ↦ g₁ (tmap s))
        isOpen_Ioi hg_tilde_sm b_E x₀ i j).comp
        (contDiff_const.prodMk contDiff_id).contDiffOn
        (fun w hw ↦ ⟨lt_of_lt_of_le zero_lt_one hτ, hK'U (hball_sub hw)⟩)
    have hlim_cd := contDiffOn_of_tendstoUniformlyOn_iteratedFDeriv
      Metric.isOpen_ball hfn_cd
      (fun w _ ↦ hlim_g (y w) (e.localFrame b_E i (y w)) (e.localFrame b_E j (y w)))
      (fun m K₁ hK₁V hK₁c ↦ chart_tendstoUniformlyOn_iteratedFDeriv (τ_open := 0) (τ₀ := 1)
        zero_lt_one hg_tilde_sm hderiv_tilde hh_sm hh_exp b_E x₀
        (Subset.trans hK₁V (Subset.trans hball_sub hK'U)) hK₁c m i j)
    obtain ⟨L, hL⟩ := chart_tendstoUniformlyOn_iteratedFDeriv (τ_open := 0) (τ₀ := 1)
      zero_lt_one hg_tilde_sm hderiv_tilde hh_sm hh_exp b_E x₀ hK'U hK' q i j
    have hcomp_t : TendstoUniformlyOn
        (fun t w ↦ iteratedFDeriv ℝ q (fun w' ↦ (g₁ (tmap (τmap t))).inner (y w')
          (e.localFrame b_E i (y w')) (e.localFrame b_E j (y w'))) w)
        L (𝓝[<] b) K :=
      fun u hu ↦ hτmap_tendsto.eventually ((hL.mono (Subset.trans hK_int hball_sub)) u hu)
    have hcongr_lim : TendstoUniformlyOn
        (fun t w ↦ iteratedFDeriv ℝ q (fun w' ↦ (g₁ t).inner (y w')
          (e.localFrame b_E i (y w')) (e.localFrame b_E j (y w'))) w)
        L (𝓝[<] b) K := by
      refine hcomp_t.congr ?_
      filter_upwards [mem_nhdsWithin.mpr
        ⟨Set.univ, isOpen_univ, mem_univ _, fun _ ht ↦ ht.2⟩] with t ht
      intro w _
      simp only [htmap_τmap t ht]
    exact hcongr_lim.congr_right fun w hw ↦
      tendsto_nhds_unique (hL.tendsto_at (hball_sub (hK_int hw))) (hlim_cd.2 q (hK_int hw))
  let e_ij (i j : Fin (finrank ℝ E)) : E →L[ℝ] E →L[ℝ] ℝ :=
    (b_E.coord i).toContinuousLinearMap.smulRight (b_E.coord j).toContinuousLinearMap
  let L_ij (i j : Fin (finrank ℝ E)) :
      (E [×q]→L[ℝ] ℝ) →L[ℝ] (E [×q]→L[ℝ] (E →L[ℝ] E →L[ℝ] ℝ)) :=
    postCompMultilinearL E q ((ContinuousLinearMap.id ℝ ℝ).smulRight (e_ij i j))
  have hsum_unif : TendstoUniformlyOn
      (fun t w ↦ ∑ i, ∑ j, L_ij i j (iteratedFDeriv ℝ q
        (fun w' ↦ (g₁ t).inner (y w') (e.localFrame b_E i (y w'))
          (e.localFrame b_E j (y w'))) w))
      (fun w ↦ ∑ i, ∑ j, L_ij i j (iteratedFDeriv ℝ q
        (fun w' ↦ g_b.inner (y w') (e.localFrame b_E i (y w'))
          (e.localFrame b_E j (y w'))) w))
      (𝓝[<] b) K :=
    tendstoUniformlyOn_sum Finset.univ _ _ K fun i _ ↦
      tendstoUniformlyOn_sum Finset.univ _ _ K fun j _ ↦
        (L_ij i j).uniformContinuous.comp_tendstoUniformlyOn (hcomp_unif i j)
  have hident (gm : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
      (w : E) (hw : w ∈ K) :
      iteratedFDeriv ℝ q (G_of gm) w = ∑ i, ∑ j, L_ij i j (iteratedFDeriv ℝ q
        (fun w' ↦ gm.inner (y w') (e.localFrame b_E i (y w'))
          (e.localFrame b_E j (y w'))) w) := by
    have hloc : G_of gm =ᶠ[𝓝 w] fun w' ↦ ∑ i, ∑ j,
        ((ContinuousLinearMap.id ℝ ℝ).smulRight (e_ij i j))
          (gm.inner (y w') (e.localFrame b_E i (y w')) (e.localFrame b_E j (y w'))) := by
      filter_upwards [hU_open.mem_nhds (hKU hw)] with w' hw'
      simpa only [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply,
        e_ij] using hG_decomp gm hw'
    rw [(hloc.iteratedFDeriv ℝ q).eq_of_nhds]
    have hconst :
        ContMDiffOn (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
          (fun q' : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
            (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
            q'.2 (gm.inner q'.2)) (Ioi (0 : ℝ) ×ˢ Set.univ) :=
      (gm.contMDiff.comp contMDiff_snd).contMDiffOn
    have hcomp_cd (i j : Fin (finrank ℝ E)) :
        ContDiffAt ℝ q (fun w' ↦ gm.inner (y w') (e.localFrame b_E i (y w'))
          (e.localFrame b_E j (y w'))) w := by
      have hcd_inf : ContDiffAt ℝ ∞ (fun w' ↦ gm.inner (y w') (e.localFrame b_E i (y w'))
          (e.localFrame b_E j (y w'))) w :=
        ((contDiffOn_chartMetric_joint (g := fun _ ↦ gm) isOpen_Ioi hconst b_E x₀ i j).comp
          ((contDiff_const (c := (1 : ℝ))).prodMk contDiff_id).contDiffOn
          (fun w' hw' ↦ ⟨zero_lt_one, hw'⟩)).contDiffAt (hU_open.mem_nhds (hKU hw))
      exact hcd_inf.of_le (WithTop.coe_le_coe.mpr le_top)
    have hterm_cd (i j : Fin (finrank ℝ E)) :
        ContDiffAt ℝ q (fun w' ↦ ((ContinuousLinearMap.id ℝ ℝ).smulRight (e_ij i j))
          (gm.inner (y w') (e.localFrame b_E i (y w')) (e.localFrame b_E j (y w')))) w :=
      ((ContinuousLinearMap.id ℝ ℝ).smulRight (e_ij i j)).contDiff.contDiffAt.comp w
        (hcomp_cd i j)
    rw [← iteratedFDerivWithin_univ,
      iteratedFDerivWithin_fun_sum_apply uniqueDiffOn_univ (mem_univ w)
        (fun i _ ↦ (ContDiffAt.sum fun j _ ↦ hterm_cd i j).contDiffWithinAt)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [iteratedFDerivWithin_fun_sum_apply uniqueDiffOn_univ (mem_univ w)
      (fun j _ ↦ (hterm_cd i j).contDiffWithinAt)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [iteratedFDerivWithin_univ, postCompMultilinearL_apply]
    exact ContinuousLinearMap.iteratedFDeriv_comp_left _ (hcomp_cd i j) le_rfl
  exact (hsum_unif.congr (Eventually.of_forall fun t w hw ↦ (hident (g₁ t) w hw).symm)
    ).congr_right fun w hw ↦ (hident g_b w hw).symm

/-- **Bounded-Curvature Smooth Extension and Gluing**:
on a compact boundaryless 3-manifold `M`, if `g₁` is a smooth Ricci flow on `[a, b)` (`a < b`)
with `|Ric_{g₁(t)}|² ≤ K²`, then `g₁(t)` converges smoothly as `t → b⁻` to a smooth metric
`g_b`, and for any `c > b` and smooth Ricci flow `g₂` on `[b, c)` with `g₂ b = g_b`, the glued
family `t ↦ if t < b then g₁ t else g₂ t` satisfies `IsSmoothRicciFlowOn` on `[a, c)`. -/
theorem exists_smooth_extension_and_glue_of_bounded_ricci
    (hdim : finrank ℝ E = 3)
    {g₁ : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    {a b K : ℝ} (hab : a < b)
    (hg₁ : IsSmoothRicciFlowOn g₁ (Ico a b))
    (hRic : ∀ t ∈ Ico a b, ∀ x : M, metricRicciNormSq (g₁ t) x ≤ K ^ 2) :
    ∃ g_b : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x),
      (∀ (x : M) (u v : TangentSpace I x),
        Tendsto (fun t ↦ (g₁ t).inner x u v) (𝓝[<] b) (𝓝 (g_b.inner x u v))) ∧
      (∀ (c : ℝ), b < c →
        ∀ (g₂ : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)),
          IsSmoothRicciFlowOn g₂ (Ico b c) → g₂ b = g_b →
          IsSmoothRicciFlowOn (fun t ↦ if t < b then g₁ t else g₂ t) (Ico a c)) := by
  have hshi := hamilton_bounded_ricci_shi_bounds_Ico hdim hab hg₁ hRic
  -- Step 1: Exponential time reparametrization `t(τ) = b - (b - a) e^{-τ}` on `(0, ∞)`.
  let tmap (τ : ℝ) : ℝ := b - (b - a) * Real.exp (-τ)
  have htmap_mem (τ : ℝ) (hτ : 0 < τ) : tmap τ ∈ Ioo a b := by
    have hlt1 : Real.exp (-τ) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hτ)
    exact ⟨by dsimp only [tmap]; nlinarith [sub_pos.mpr hab],
      by dsimp only [tmap]; nlinarith [sub_pos.mpr hab, Real.exp_pos (-τ)]⟩
  let g_tilde (τ : ℝ) : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x) :=
    g₁ (tmap τ)
  let h_tilde (τ : ℝ) (x : M) : CovForm I M 1 x :=
    (-2 * (b - a) * Real.exp (-τ)) • metricRicciCLM (g_tilde τ) x
  have hg_tilde_sm :
      ContMDiffOn (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
        (fun q : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
          (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
          q.2 ((g_tilde q.1).inner q.2))
        (Ioi (0 : ℝ) ×ˢ Set.univ) := by
    have hsm := contMDiffOn_metricRescaleConst_family hg₁.smooth
      (tmap := tmap) (smap := fun _ ↦ 1) (s₂ := Ioi (0 : ℝ))
      (contDiffOn_const.sub (contDiffOn_const.mul (Real.contDiff_exp.comp contDiff_neg).contDiffOn))
      (fun τ hτ ↦ ⟨(htmap_mem τ hτ).1.le, (htmap_mem τ hτ).2⟩)
      contDiffOn_const (fun _ ↦ one_pos)
    refine hsm.congr fun q _ ↦ ?_
    refine TotalSpace.ext rfl (heq_of_eq ?_)
    ext u v
    exact ((metricRescaleConst_inner (g_tilde q.1) one_pos q.2 u v).trans (one_mul _)).symm
  have hderiv_tilde (τ : ℝ) (hτ : 0 < τ) (x : M) (u v : TangentSpace I x) :
      HasDerivAt (fun s ↦ (g_tilde s).inner x u v) (h_tilde τ x u v) τ := by
    have htm := htmap_mem τ hτ
    let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) :=
      ⟨(g_tilde τ).toRiemannianMetric⟩
    have hd_g := hg₁.hasDerivAt_inner ⟨htm.1.le, htm.2⟩ (fun _ _ _ ↦ rfl) x u v
    have hd_neg : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-τ)) τ := by
      simpa only [Function.comp_def, mul_neg, mul_one] using
        (Real.hasDerivAt_exp (-τ)).comp τ (hasDerivAt_neg τ)
    have hd_t : HasDerivAt tmap ((b - a) * Real.exp (-τ)) τ :=
      ((hasDerivAt_const τ b).sub (hd_neg.const_mul (b - a))).congr_deriv (by ring)
    have hcomp : HasDerivAt (fun s ↦ (g_tilde s).inner x u v)
        (-2 * (leviCivitaConnection I M).ricciTensor x u v * ((b - a) * Real.exp (-τ))) τ := by
      simpa only [Function.comp_def] using hd_g.comp τ hd_t
    refine hcomp.congr_deriv ?_
    simp only [h_tilde, smul_apply, smul_eq_mul,
      metricRicciCLM_eq_ricciTensorCLM (g_tilde τ) (fun _ _ _ ↦ rfl) x]
    rw [ricciTensorCLM_apply]
    ring
  have hh_sm (τ : ℝ) (_ : τ ≥ 1) :
      ContMDiff I (I.prod 𝓘(ℝ, CovFormModel E 1)) ∞ (covFormSection I M 1 (h_tilde τ)) := by
    let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) :=
      ⟨(g_tilde τ).toRiemannianMetric⟩
    have heq : h_tilde τ = fun y ↦ (-2 * (b - a) * Real.exp (-τ)) • ricciTensorCLM I M y := by
      funext y
      simp only [h_tilde, metricRicciCLM_eq_ricciTensorCLM (g_tilde τ) (fun _ _ _ ↦ rfl) y]
    rw [heq]
    exact contMDiff_covForm_const_smul I M 1 _ (contMDiff_ricciTensorCLM I M)
  have hh_exp : ∀ k : ℕ, ∃ Ck > 0, ∃ δk > 0, ∀ τ ≥ (1 : ℝ), ∀ x : M,
      metricCovFormNormSq (g_tilde τ) (1 + k)
        (metricIteratedCovDeriv (g_tilde τ) 1 k (h_tilde τ)) x ≤ Ck * Real.exp (-δk * τ) := by
    intro k
    obtain ⟨Mk, hMk_pos, hMk_bd⟩ := hshi k
    refine ⟨4 * (b - a) ^ 2 * Mk, by have := sub_pos.mpr hab; positivity, 2, two_pos,
      fun τ hτ x ↦ ?_⟩
    let c_s : ℝ := -2 * (b - a) * Real.exp (-τ)
    let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) :=
      ⟨(g_tilde τ).toRiemannianMetric⟩
    have hiter_eq : ∀ m : ℕ, metricIteratedCovDeriv (g_tilde τ) 1 m (h_tilde τ) =
        fun y ↦ c_s • metricIteratedRicci (g_tilde τ) m y := by
      intro m
      induction m with
      | zero => funext y; rw [metricIteratedCovDeriv_zero, metricIteratedRicci_zero]
      | succ m ih =>
          funext y
          rw [metricIteratedCovDeriv_succ, ih]
          have hsm : ContMDiff I (I.prod 𝓘(ℝ, CovFormModel E (1 + m))) ∞
              (covFormSection I M (1 + m)
                (fun z ↦ c_s • metricIteratedRicci (g_tilde τ) m z)) :=
            contMDiff_covForm_const_smul I M (1 + m) c_s
              (contMDiff_metricIteratedRicci (g_tilde τ) m)
          rw [metricCovFormDeriv_eq_covFormDeriv (g_tilde τ) (fun _ _ _ ↦ rfl) (1 + m) hsm y,
            covFormDeriv_const_smul I M (1 + m) c_s
              (contMDiff_metricIteratedRicci (g_tilde τ) m) y,
            metricIteratedRicci_succ,
            metricCovFormDeriv_eq_covFormDeriv (g_tilde τ) (fun _ _ _ ↦ rfl) (1 + m)
              (contMDiff_metricIteratedRicci (g_tilde τ) m) y]
    rw [hiter_eq k, metricCovFormNormSq_eq (g_tilde τ) (1 + k),
      covFormNormSq_smul, metricIteratedRicci_eq_iteratedRicci (g_tilde τ) (fun _ _ _ ↦ rfl),
      ← metricIteratedRicciNormSq_eq_covFormNormSq (g_tilde τ) (fun _ _ _ ↦ rfl) k x]
    have hcs_sq : c_s ^ 2 = 4 * (b - a) ^ 2 * Real.exp (-(2 : ℝ) * τ) := by
      dsimp only [c_s]
      have hexp : Real.exp (-τ) ^ 2 = Real.exp (-(2 : ℝ) * τ) := by
        rw [sq, ← Real.exp_add]; congr 1; ring
      calc (-2 * (b - a) * Real.exp (-τ)) ^ 2 = 4 * (b - a) ^ 2 * Real.exp (-τ) ^ 2 := by ring
        _ = 4 * (b - a) ^ 2 * Real.exp (-(2 : ℝ) * τ) := by rw [hexp]
    rw [hcs_sq]
    have htm := htmap_mem τ (lt_of_lt_of_le zero_lt_one hτ)
    have hbd := hMk_bd (tmap τ) ⟨htm.1.le, htm.2⟩ x
    have h1 : 4 * (b - a) ^ 2 * Real.exp (-(2 : ℝ) * τ) *
        metricIteratedRicciNormSq (g_tilde τ) k x ≤
        4 * (b - a) ^ 2 * Real.exp (-(2 : ℝ) * τ) * Mk :=
      mul_le_mul_of_nonneg_left hbd (by positivity)
    linarith
  -- Step 2: Obtain smooth limit metric `g_b` via `exists_smooth_limit_metric_of_exp_decay`.
  obtain ⟨g_b, hlim_g, hlim_ric, _⟩ :=
    exists_smooth_limit_metric_of_exp_decay (τ_open := 0) (τ₀ := 1) zero_lt_one
      hg_tilde_sm hderiv_tilde hh_sm hh_exp
  let τmap (t : ℝ) : ℝ := -Real.log ((b - t) / (b - a))
  have hτmap_tendsto : Tendsto τmap (𝓝[<] b) atTop := by
    have h1 : Tendsto (fun t : ℝ ↦ (b - t) / (b - a)) (𝓝[<] b) (𝓝[>] 0) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · have : Tendsto (fun t : ℝ ↦ (b - t) / (b - a)) (𝓝 b) (𝓝 ((b - b) / (b - a))) :=
          (continuousAt_const.sub continuousAt_id).div_const (b - a)
        simpa only [sub_self, zero_div] using this.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with t ht
        exact div_pos (sub_pos.mpr ht) (sub_pos.mpr hab)
    exact tendsto_neg_atBot_atTop.comp (Real.tendsto_log_nhdsGT_zero.comp h1)
  have htmap_τmap (t : ℝ) (ht : t < b) : tmap (τmap t) = t := by
    dsimp only [tmap, τmap]
    rw [neg_neg, Real.exp_log (div_pos (sub_pos.mpr ht) (sub_pos.mpr hab)),
      mul_div_cancel₀ _ (sub_pos.mpr hab).ne']
    ring
  have hlim_g_b (x : M) (u v : TangentSpace I x) :
      Tendsto (fun t ↦ (g₁ t).inner x u v) (𝓝[<] b) (𝓝 (g_b.inner x u v)) := by
    refine ((hlim_g x u v).comp hτmap_tendsto).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    simp only [Function.comp_apply, g_tilde, htmap_τmap t ht]
  have hlim_ric_b (x : M) (u v : TangentSpace I x) :
      Tendsto (fun t ↦ metricRicciCLM (g₁ t) x u v) (𝓝[<] b)
        (𝓝 (metricRicciCLM g_b x u v)) := by
    refine ((hlim_ric x u v).comp hτmap_tendsto).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    simp only [Function.comp_apply, g_tilde, htmap_τmap t ht]
  refine ⟨g_b, hlim_g_b, fun c hbc g₂ hg₂ hg₂b ↦ ?_⟩
  let g_glue (t : ℝ) : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x) :=
    if t < b then g₁ t else g₂ t
  -- Step 3: Pointwise Ricci flow ODE `HasDerivAt` on `Ico a c` (including `t = b`).
  have hglue_flow := glued_ricci_flow_hasDerivAt hab hbc hg₁ hg₂ hg₂b hlim_g_b hlim_ric_b
  -- Step 4: Joint `C^∞` smoothness of `g_glue` on `Ico a c ×ˢ Set.univ`.
  refine ⟨?_, hglue_flow⟩
  intro ⟨t₀, x₀⟩ ⟨ht₀, _⟩
  rcases lt_trichotomy t₀ b with hlt | heq₀ | hgt
  · have hsub : Ico a b ×ˢ Set.univ ∈ 𝓝[Ico a c ×ˢ Set.univ] (t₀, x₀) := by
      rw [nhdsWithin_prod_eq, nhdsWithin_univ]
      exact Filter.prod_mem_prod (mem_nhdsWithin.mpr ⟨Iio b, isOpen_Iio, hlt,
        fun t ht ↦ ⟨ht.2.1, ht.1⟩⟩) Filter.univ_mem
    have hev : (fun q : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
          (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
          q.2 ((g_glue q.1).inner q.2)) =ᶠ[𝓝[Ico a c ×ˢ Set.univ] (t₀, x₀)]
        (fun q : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
          (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
          q.2 ((g₁ q.1).inner q.2)) := by
      filter_upwards [hsub] with q hq; simp [g_glue, hq.1.2]
    have hsm₁ := (hg₁.smooth (t₀, x₀) ⟨⟨ht₀.1, hlt⟩, mem_univ x₀⟩).mono_of_mem_nhdsWithin
      hsub
    exact hsm₁.congr_of_eventuallyEq hev (by simp [hlt])
  · subst t₀
    let b_E := Module.finBasis ℝ E
    let e := trivializationAt E (TangentSpace I) x₀
    let y : E → M := (extChartAt I x₀).symm
    let U : Set E := (extChartAt I x₀).target
    have hU_open : IsOpen U := isOpen_extChartAt_target x₀
    let G_of (gm : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)) :
        E → E →L[ℝ] E →L[ℝ] ℝ := gm.toNondegenerateMetric.chartMetric x₀
    let G (t : ℝ) (z : E) : E →L[ℝ] E →L[ℝ] ℝ := G_of (g_glue t) z
    let G₁ (t : ℝ) (z : E) : E →L[ℝ] E →L[ℝ] ℝ := G_of (g₁ t) z
    let G₂ (t : ℝ) (z : E) : E →L[ℝ] E →L[ℝ] ℝ := G_of (g₂ t) z
    have hG_basis (gm : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
        {z : E} (hz : z ∈ U) (i j : Fin (finrank ℝ E)) :
        G_of gm z (b_E i) (b_E j) = gm.inner (y z) (e.localFrame b_E i (y z))
          (e.localFrame b_E j (y z)) := by
      have hsrc : y z ∈ (extChartAt I x₀).source := (extChartAt I x₀).map_target hz
      have h1 := gm.toNondegenerateMetric.chartMetric_extChartAt_apply_basis b_E hsrc i j
      rw [(extChartAt I x₀).right_inv hz] at h1
      exact h1.trans (gm.toNondegenerateMetric_apply (y z) _ _)
    have hG_decomp (gm : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
        {z : E} (hz : z ∈ U) :
        G_of gm z = ∑ i : Fin (finrank ℝ E), ∑ j : Fin (finrank ℝ E),
          gm.inner (y z) (e.localFrame b_E i (y z)) (e.localFrame b_E j (y z)) •
          ((b_E.coord i).toContinuousLinearMap.smulRight (b_E.coord j).toContinuousLinearMap) :=
      chartMetric_eq_sum_localFrame gm x₀ b_E hz
    have hG_comp_Ico {a' b' : ℝ} {gf : ℝ → ContMDiffRiemannianMetric I ∞ E
          (fun x : M ↦ TangentSpace I x)}
        (hgf : ContMDiffOn (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
          (fun q : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
            (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
            q.2 ((gf q.1).inner q.2)) (Ico a' b' ×ˢ Set.univ)) :
        ContDiffOn ℝ ∞ (fun p : ℝ × E ↦ G_of (gf p.1) p.2) (Ico a' b' ×ˢ U) := by
      have hcomp_sm (i j : Fin (finrank ℝ E)) :
          ContDiffOn ℝ ∞ (fun p : ℝ × E ↦
            (gf p.1).inner (y p.2) (e.localFrame b_E i (y p.2)) (e.localFrame b_E j (y p.2)))
            (Ico a' b' ×ˢ U) := by
        rw [← contMDiffOn_iff_contDiffOn]
        intro p hp
        have hbase : y p.2 ∈ e.baseSet := by
          simpa [e, y] using (extChartAt I x₀).map_target hp.2
        have hy_at : ContMDiffAt 𝓘(ℝ, E) I ∞ y p.2 :=
          (contMDiffOn_extChartAt_symm (I := I) x₀ p.2 hp.2).contMDiffAt (hU_open.mem_nhds hp.2)
        have hmap : ContMDiffWithinAt 𝓘(ℝ, ℝ × E) (𝓘(ℝ).prod I) ∞
            (fun q : ℝ × E ↦ (q.1, y q.2)) (Ico a' b' ×ˢ U) p :=
          contDiff_fst.contDiffAt.contMDiffAt.contMDiffWithinAt.prodMk
            (hy_at.comp p contDiff_snd.contDiffAt.contMDiffAt).contMDiffWithinAt
        have hG_at := (hgf (p.1, y p.2) ⟨hp.1, mem_univ _⟩).comp
          (t := Ico a' b' ×ˢ Set.univ) p hmap (fun q hq ↦ ⟨hq.1, mem_univ _⟩)
        have hfr (idx : Fin (finrank ℝ E)) : ContMDiffWithinAt 𝓘(ℝ, ℝ × E) I.tangent ∞
            (fun q : ℝ × E ↦ TotalSpace.mk' E (y q.2) (e.localFrame b_E idx (y q.2)))
            (Ico a' b' ×ˢ U) p :=
          (((e.contMDiffOn_localFrame_baseSet ∞ b_E idx).contMDiffAt
            (e.open_baseSet.mem_nhds hbase)).comp p
            (hy_at.comp p contDiff_snd.contDiffAt.contMDiffAt)).contMDiffWithinAt
        have h1 := hG_at.clm_bundle_apply (F₁ := E) (F₂ := E →L[ℝ] ℝ)
          (E₂ := fun x : M ↦ TangentSpace I x →L[ℝ] ℝ) (hfr i)
        have h2 := h1.clm_bundle_apply (F₁ := E) (F₂ := ℝ)
          (E₂ := Bundle.Trivial M ℝ) (hfr j)
        have h3 := ((contMDiffWithinAt_totalSpace_iff (F := ℝ) (E := Bundle.Trivial M ℝ)).1 h2).2
        exact h3.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ by simp) (by simp)
      refine (ContDiffOn.sum fun i _ ↦ ContDiffOn.sum fun j _ ↦
        (hcomp_sm i j).smul contDiffOn_const).congr fun p hp ↦ hG_decomp (gf p.1) hp.2
    have hG₁_Ico : ContDiffOn ℝ ∞ (fun p : ℝ × E ↦ G₁ p.1 p.2) (Ico a b ×ˢ U) :=
      hG_comp_Ico hg₁.smooth
    have hG₂_Ico : ContDiffOn ℝ ∞ (fun p : ℝ × E ↦ G₂ p.1 p.2) (Ico b c ×ˢ U) :=
      hG_comp_Ico hg₂.smooth
    have hG_left : ContDiffOn ℝ ∞ (fun p : ℝ × E ↦ G p.1 p.2) (Ioo a b ×ˢ U) :=
      (hG₁_Ico.mono (prod_mono Ioo_subset_Ico_self subset_rfl)).congr
        fun p hp ↦ by simp [G, G₁, g_glue, hp.1.2]
    have hG_right : ContDiffOn ℝ ∞ (fun p : ℝ × E ↦ G p.1 p.2) (Ioo b c ×ˢ U) :=
      (hG₂_Ico.mono (prod_mono Ioo_subset_Ico_self subset_rfl)).congr
        fun p hp ↦ by simp [G, G₂, g_glue, not_lt.mpr hp.1.1.le]
    have hG_slice (t : ℝ) (_ : t ∈ Ioo a c) : ContDiffOn ℝ ∞ (G t) U := by
      have hconst :
          ContMDiffOn (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
            (fun q : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
              (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
              q.2 ((g_glue t).inner q.2)) (Ico (0 : ℝ) 1 ×ˢ Set.univ) :=
        ((g_glue t).contMDiff.comp contMDiff_snd).contMDiffOn
      exact (hG_comp_Ico (gf := fun _ ↦ g_glue t) hconst).comp
        ((contDiff_const (c := (0 : ℝ))).prodMk contDiff_id).contDiffOn
        (fun z hz ↦ ⟨left_mem_Ico.mpr zero_lt_one, hz⟩)
    have hdet (t : ℝ) (_ : t ∈ Ioo a c) (z : E) (hz : z ∈ U) :
        (coordGram b_E (G t z)).det ≠ 0 := by
      have heq : coordGram b_E (G t z) = LinearMap.toMatrix₂ b_E b_E (G t z).toBilinForm := by
        ext i j; simp [coordGram_apply, LinearMap.toMatrix₂_apply]
      rw [heq]
      exact (LinearMap.nondegenerate_iff_det_ne_zero b_E).1
        ((g_glue t).toNondegenerateMetric.nondegenerate_chartMetric hz)
    have hG_pde (t : ℝ) (ht : t ∈ Ioo a c) (_ : t ≠ b) (z : E) (hz : z ∈ U) :
        HasDerivAt (fun s ↦ G s z)
          (coordRicciJet b_E (G t z, fderiv ℝ (G t) z, fderiv ℝ (fderiv ℝ (G t)) z)) t := by
      have hsrc : y z ∈ (extChartAt I x₀).source := (extChartAt I x₀).map_target hz
      have hint : extChartAt I x₀ (y z) ∈ interior (range I) := by
        rw [I.range_eq_univ, interior_univ]; trivial
      have hcomp_d (i j : Fin (finrank ℝ E)) :
          HasDerivAt (fun s ↦ (g_glue s).inner (y z) (e.localFrame b_E i (y z))
            (e.localFrame b_E j (y z)))
            (-2 * metricRicciCLM (g_glue t) (y z) (e.localFrame b_E i (y z))
              (e.localFrame b_E j (y z))) t := by
        have h := hglue_flow t ⟨ht.1.le, ht.2⟩ (y z) (e.localFrame b_E i (y z))
          (e.localFrame b_E j (y z))
        dsimp only at h
        rwa [← ricciTensor_toNondegenerateMetric_eq_withMetric,
          ← metricRicciCLM_eq_toNondegenerateMetric] at h
      have hsum := HasDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) ↦
        HasDerivAt.fun_sum fun j (_ : j ∈ Finset.univ) ↦
          (hcomp_d i j).smul_const ((b_E.coord i).toContinuousLinearMap.smulRight
            (b_E.coord j).toContinuousLinearMap)
      have hfn_eq : (fun s ↦ G s z) = fun s ↦ ∑ i, ∑ j,
          (g_glue s).inner (y z) (e.localFrame b_E i (y z)) (e.localFrame b_E j (y z)) •
          ((b_E.coord i).toContinuousLinearMap.smulRight (b_E.coord j).toContinuousLinearMap) :=
        funext fun s ↦ hG_decomp (g_glue s) hz
      rw [hfn_eq]
      refine hsum.congr_deriv ?_
      refine clm_bilin_ext b_E fun j₀ k₀ ↦ ?_
      rw [coordRicciJet_apply_basis,
        dualBasis_sum_apply b_E (fun i j ↦ -2 * metricRicciCLM (g_glue t) (y z)
          (e.localFrame b_E i (y z)) (e.localFrame b_E j (y z))) j₀ k₀,
        metricRicciCLM_apply_localFrame_eq_sum_riemannOfJet (g_glue t) b_E hsrc hint j₀ k₀]
      have hz_eq : extChartAt I x₀ (y z) = z := (extChartAt I x₀).right_inv hz
      rw [hz_eq]
      congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hgm_eq : LinearMap.toMatrix₂ b_E b_E (G t z).toBilinForm = coordGram b_E (G t z) := by
        ext u v; simp [coordGram_apply, LinearMap.toMatrix₂_apply]
      have hd1_eq : (fun q u v ↦ fderiv ℝ (fun w ↦ G t w (b_E u) (b_E v)) z (b_E q)) =
          fun q u v ↦ fderiv ℝ (G t) z (b_E q) (b_E u) (b_E v) := by
        ext q u v
        let ev : (E →L[ℝ] E →L[ℝ] ℝ) →L[ℝ] ℝ :=
          (ContinuousLinearMap.apply ℝ ℝ (b_E v)).comp
            (ContinuousLinearMap.apply ℝ (E →L[ℝ] ℝ) (b_E u))
        have hfd := (ev.hasFDerivAt.comp z
          (((hG_slice t ht).contDiffAt (hU_open.mem_nhds hz)).differentiableAt (by simp)
            ).hasFDerivAt).fderiv
        exact congrArg (fun L : E →L[ℝ] ℝ ↦ L (b_E q)) hfd
      have hd2_eq :
          (fun r q u v ↦ fderiv ℝ
            (fun w ↦ fderiv ℝ (fun w' ↦ G t w' (b_E u) (b_E v)) w (b_E q)) z (b_E r)) =
          fun r q u v ↦ fderiv ℝ (fderiv ℝ (G t)) z (b_E r) (b_E q) (b_E u) (b_E v) := by
        ext r q u v
        let ev : (E →L[ℝ] E →L[ℝ] ℝ) →L[ℝ] ℝ :=
          (ContinuousLinearMap.apply ℝ ℝ (b_E v)).comp
            (ContinuousLinearMap.apply ℝ (E →L[ℝ] ℝ) (b_E u))
        let ev1 : (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) →L[ℝ] ℝ :=
          ev.comp (ContinuousLinearMap.apply ℝ (E →L[ℝ] E →L[ℝ] ℝ) (b_E q))
        have hloc :
            (fun w ↦ fderiv ℝ (fun w' ↦ G t w' (b_E u) (b_E v)) w (b_E q)) =ᶠ[𝓝 z]
            fun w ↦ ev1 (fderiv ℝ (G t) w) := by
          filter_upwards [hU_open.mem_nhds hz] with w hw
          have hfd := (ev.hasFDerivAt.comp w
            (((hG_slice t ht).contDiffAt (hU_open.mem_nhds hw)).differentiableAt (by simp)
              ).hasFDerivAt).fderiv
          exact congrArg (fun L : E →L[ℝ] ℝ ↦ L (b_E q)) hfd
        have hfd2 := ((ev1.hasFDerivAt.comp z
          ((((hG_slice t ht).fderiv_of_isOpen hU_open (m := (1 : ℕ∞ω)) (by simp)).contDiffAt
            (hU_open.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt).congr_of_eventuallyEq
            hloc).fderiv
        exact congrArg (fun L : E →L[ℝ] ℝ ↦ L (b_E r)) hfd2
      change riemannOfJet (LinearMap.toMatrix₂ b_E b_E (G t z).toBilinForm)
        (fun q u v ↦ fderiv ℝ (fun w ↦ G t w (b_E u) (b_E v)) z (b_E q))
        (fun r q u v ↦ fderiv ℝ
          (fun w ↦ fderiv ℝ (fun w' ↦ G t w' (b_E u) (b_E v)) w (b_E q)) z (b_E r))
        i j₀ k₀ i = _
      rw [hgm_eq, hd1_eq, hd2_eq]
    have hG_cont_jets (q : ℕ) :
        ContinuousOn (fun p : ℝ × E ↦ iteratedFDeriv ℝ q (G p.1) p.2) (Ioo a c ×ˢ U) := by
      have h1 : ContinuousOn (fun p : ℝ × E ↦ iteratedFDeriv ℝ q (G₁ p.1) p.2)
          (Ioo a b ×ˢ U) :=
        (continuousOn_iteratedFDeriv_slice_Ico hU_open hG₁_Ico q).mono
          (prod_mono Ioo_subset_Ico_self subset_rfl)
      have h2 : ContinuousOn (fun p : ℝ × E ↦ iteratedFDeriv ℝ q (G₂ p.1) p.2)
          (Ico b c ×ˢ U) :=
        continuousOn_iteratedFDeriv_slice_Ico hU_open hG₂_Ico q
      have hlim_unif (z : E) (hz : z ∈ U) : ∃ r > 0, Metric.closedBall z r ⊆ U ∧
          TendstoUniformlyOn (fun t w ↦ iteratedFDeriv ℝ q (G₁ t) w)
            (fun w ↦ iteratedFDeriv ℝ q (G₂ b) w) (𝓝[<] b) (Metric.closedBall z r) := by
        obtain ⟨r, hr, hsub, hunif⟩ := glued_chartMetric_tendstoUniformlyOn
          hg_tilde_sm hderiv_tilde hh_sm hh_exp hlim_g hτmap_tendsto htmap_τmap x₀ q hz
        exact ⟨r, hr, hsub,
          hunif.congr_right fun w _ ↦ by dsimp only [G₂, G_of]; rw [hg₂b]⟩
      exact (continuousOn_glue_of_tendstoUniformlyOn hab hbc hU_open h1 h2 hlim_unif).congr
        fun p _ ↦ by dsimp only [G, G₁, G₂, g_glue]; split_ifs <;> rfl
    have hG_smooth : ContDiffOn ℝ ∞ (fun p : ℝ × E ↦ G p.1 p.2) (Ioo a c ×ˢ U) :=
      contDiffOn_glued_chartMetric_bootstrap b_E hab hbc hU_open hG_left hG_right hG_slice hdet
        hG_pde hG_cont_jets
    have hinner_sm (i j : Fin (finrank ℝ E)) :
        ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞
          (fun q : ℝ × M ↦ (g_glue q.1).inner q.2 (e.localFrame b_E i q.2)
            (e.localFrame b_E j q.2))
          (Ioo a c ×ˢ e.baseSet) := by
      let ev : (E →L[ℝ] E →L[ℝ] ℝ) →L[ℝ] ℝ :=
        (ContinuousLinearMap.apply ℝ ℝ (b_E j)).comp
          (ContinuousLinearMap.apply ℝ (E →L[ℝ] ℝ) (b_E i))
      have hq_src (q : ℝ × M) (hq : q ∈ Ioo a c ×ˢ e.baseSet) :
          q.2 ∈ (extChartAt I x₀).source := by simpa [e] using hq.2
      have hchart_map : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ, ℝ × E) ∞
          (fun q : ℝ × M ↦ (q.1, extChartAt I x₀ q.2)) (Ioo a c ×ˢ e.baseSet) :=
        contMDiff_fst.contMDiffOn.prodMk_space
          ((contMDiffOn_extChartAt (I := I) (x := x₀)).comp contMDiff_snd.contMDiffOn
            (fun q hq ↦ by simpa [e] using hq.2))
      have hcomp := (contMDiffOn_iff_contDiffOn.mpr
        (ev.contDiff.comp_contDiffOn hG_smooth)).comp hchart_map
        (fun q hq ↦ ⟨hq.1, (extChartAt I x₀).map_source (hq_src q hq)⟩)
      refine hcomp.congr fun q hq ↦ ?_
      have h2 := hG_basis (g_glue q.1) ((extChartAt I x₀).map_source (hq_src q hq)) i j
      have hyq : y (extChartAt I x₀ q.2) = q.2 := (extChartAt I x₀).left_inv (hq_src q hq)
      dsimp only [Function.comp_apply, ev, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.apply_apply, G]
      revert h2; generalize y (extChartAt I x₀ q.2) = q' at hyq ⊢; subst hyq; exact Eq.symm
    have hrow_sm (i : Fin (finrank ℝ E)) :
        ContMDiffOn (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞
          (fun q : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] ℝ)
            (E := fun x : M ↦ TangentSpace I x →L[ℝ] ℝ)
            q.2 ((g_glue q.1).inner q.2 (e.localFrame b_E i q.2)))
          (Ioo a c ×ˢ e.baseSet) := by
      refine contMDiffOn_hom_of_localFrame (I := I) (e := e)
        (e' := trivializationAt ℝ (Bundle.Trivial M ℝ) x₀) b_E contMDiffOn_snd
        (fun (q : ℝ × M) (hq : q ∈ Ioo a c ×ˢ e.baseSet) ↦ ⟨hq.2, mem_univ q.2⟩) fun j q hq ↦ ?_
      rw [contMDiffWithinAt_totalSpace_iff]
      refine ⟨contMDiffWithinAt_snd, ?_⟩
      simpa [Bundle.Trivial.eq_trivialization] using hinner_sm i j q hq
    have hsm_on : ContMDiffOn (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
        (fun q : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
          (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
          q.2 ((g_glue q.1).inner q.2))
        (Ioo a c ×ˢ e.baseSet) :=
      contMDiffOn_hom_of_localFrame (I := I) (e := e)
        (e' := trivializationAt (E →L[ℝ] ℝ)
          (fun x : M ↦ TangentSpace I x →L[ℝ] ℝ) x₀)
        b_E contMDiffOn_snd
        (fun (q : ℝ × M) (hq : q ∈ Ioo a c ×ˢ e.baseSet) ↦ ⟨hq.2, by simpa [e] using hq.2⟩) hrow_sm
    exact (hsm_on.contMDiffAt ((isOpen_Ioo.prod e.open_baseSet).mem_nhds
      ⟨⟨hab, hbc⟩, mem_baseSet_trivializationAt _ _ x₀⟩)).contMDiffWithinAt
  · have hsub : Ico b c ×ˢ Set.univ ∈ 𝓝[Ico a c ×ˢ Set.univ] (t₀, x₀) := by
      rw [nhdsWithin_prod_eq, nhdsWithin_univ]
      exact Filter.prod_mem_prod (mem_nhdsWithin.mpr ⟨Ioi b, isOpen_Ioi, hgt,
        fun t ht ↦ ⟨ht.1.le, ht.2.2⟩⟩) Filter.univ_mem
    have hev : (fun q : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
          (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
          q.2 ((g_glue q.1).inner q.2)) =ᶠ[𝓝[Ico a c ×ˢ Set.univ] (t₀, x₀)]
        (fun q : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
          (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
          q.2 ((g₂ q.1).inner q.2)) := by
      filter_upwards [hsub] with q hq; simp [g_glue, not_lt.mpr hq.1.1]
    have hsm₂ := (hg₂.smooth (t₀, x₀) ⟨⟨hgt.le, ht₀.2⟩, mem_univ x₀⟩).mono_of_mem_nhdsWithin
      hsub
    exact hsm₂.congr_of_eventuallyEq hev (by simp [not_lt.mpr hgt.le])

end BoundedCurvatureExtension

/-! ### 2. Maximal Smooth Ricci Flow and Conditional Reduction of Hamilton (1982) -/

section MaximalFlowAndReduction

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless]

omit [CompactSpace M] [I.Boundaryless] in
/-- Time-shifting a smooth Ricci flow from `Ico 0 T` to `Ico t₀ (t₀ + T)`. -/
theorem IsSmoothRicciFlowOn.time_shift
    {g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    {t₀ T : ℝ} (hg : IsSmoothRicciFlowOn g (Ico 0 T)) :
    IsSmoothRicciFlowOn (fun t ↦ g (t - t₀)) (Ico t₀ (t₀ + T)) := by
  refine ⟨?_, fun t ht x v w ↦ ?_⟩
  · have hmap : ContMDiffOn (𝓘(ℝ).prod I) (𝓘(ℝ).prod I) ∞
        (fun q : ℝ × M ↦ (q.1 - t₀, q.2)) (Ico t₀ (t₀ + T) ×ˢ Set.univ) :=
      ((contDiff_id.sub contDiff_const).contMDiff.comp contMDiff_fst).contMDiffOn.prodMk
        contMDiff_snd.contMDiffOn
    exact hg.smooth.comp hmap fun q hq ↦
      ⟨⟨sub_nonneg.mpr hq.1.1, by linarith [hq.1.2]⟩, mem_univ _⟩
  · have hd := hg.flow (t - t₀) ⟨sub_nonneg.mpr ht.1, by linarith [ht.2]⟩ x v w
    have hshift : HasDerivAt (fun s : ℝ ↦ s - t₀) 1 t := (hasDerivAt_id t).sub_const t₀
    simpa only [Function.comp_def, mul_one] using hd.comp t hshift

/-- **Finite extinction time bound**: on a compact nonempty boundaryless 3-manifold, if `g` is a
smooth Ricci flow on `Ico 0 T` with `metricScalarCurvature (g 0) x ≥ R_min > 0` for all `x`, then
`T ≤ 3 / (2 * R_min)`. -/
theorem ricci_flow_finite_extinction_bound [Nonempty M]
    (hdim : finrank ℝ E = 3)
    {g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    {T R_min : ℝ} (hR_min : 0 < R_min)
    (hg : IsSmoothRicciFlowOn g (Ico 0 T))
    (hinit : ∀ x : M, R_min ≤ metricScalarCurvature (g 0) x) :
    T ≤ 3 / (2 * R_min) := by
  by_contra hgt
  push Not at hgt
  let t₁ : ℝ := 3 / (2 * R_min)
  have ht₁_pos : 0 < t₁ := by dsimp only [t₁]; positivity
  have hT_pos : 0 < T := lt_trans ht₁_pos hgt
  obtain ⟨x0⟩ := ‹Nonempty M›
  have hR_cont : ContinuousOn (fun p : ℝ × M ↦ metricScalarCurvature (g p.1) p.2)
      (Icc 0 t₁ ×ˢ Set.univ) :=
    (continuousOn_metricScalarCurvature_Ico hT_pos hg.smooth).mono
      (prod_mono (fun t ht ↦ ⟨ht.1, lt_of_le_of_lt ht.2 hgt⟩) subset_rfl)
  obtain ⟨⟨tM, xM⟩, _, hmax⟩ := (isCompact_Icc.prod isCompact_univ).exists_isMaxOn
    ⟨(0, x0), ⟨left_mem_Icc.mpr ht₁_pos.le, mem_univ x0⟩⟩ hR_cont
  let M_R : ℝ := max (metricScalarCurvature (g tM) xM) 0
  let θ : ℝ := min (1 / 2) (R_min / (2 * (M_R + 1)))
  have hθ_pos : 0 < θ := lt_min (by norm_num) (by positivity)
  have hθ_lt1 : θ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  let b : ℝ := (1 - θ) * t₁
  have hb_nn : 0 ≤ b := mul_nonneg (by linarith) ht₁_pos.le
  have hb_lt_t₁ : b < t₁ := by dsimp only [b]; nlinarith
  have hden : 1 - (2 / (finrank ℝ E : ℝ)) * R_min * (b - 0) = θ := by
    rw [hdim]; dsimp only [b, t₁]; field_simp [hR_min.ne']; ring
  have hricc := hg.scalarCurvature_ge_riccati_on_Ico (by omega) hb_nn (lt_trans hb_lt_t₁ hgt)
    hinit (by rw [hden]; exact hθ_pos) b (right_mem_Icc.mpr hb_nn) x0
  rw [hden] at hricc
  have hup : metricScalarCurvature (g b) x0 ≤ M_R :=
    le_trans (hmax (a := (b, x0)) ⟨⟨hb_nn, hb_lt_t₁.le⟩, mem_univ x0⟩) (le_max_left _ _)
  have hlow : 2 * (M_R + 1) ≤ R_min / θ := by
    rw [le_div_iff₀ hθ_pos]
    have h := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (M_R + 1))).mp
      (min_le_right (1 / 2) (R_min / (2 * (M_R + 1))))
    linarith
  linarith [le_max_right (metricScalarCurvature (g tM) xM) 0]

/-- Canonicalized smooth Ricci flows on `[0, T)` starting from `g_init` (with fixed pre-`0`
extension `g_neg`), ordered by time extension. -/
private structure FlowSol
    (g_init : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (g_neg : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)) where
  T : ℝ
  hT : 0 < T
  g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)
  hg0 : g 0 = g_init
  hg_neg : ∀ t < 0, g t = g_neg t
  hg_ge : ∀ t ≥ T, g t = g_init
  hflow : IsSmoothRicciFlowOn g (Ico 0 T)

omit [CompactSpace M] [I.Boundaryless] in
private theorem FlowSol.ext_iff
    {g_init : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    {g_neg : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    {s₁ s₂ : FlowSol g_init g_neg} :
    s₁ = s₂ ↔ s₁.T = s₂.T ∧ s₁.g = s₂.g := by
  cases s₁; cases s₂; simp

private def flowSolLE
    {g_init : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    {g_neg : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    (s₁ s₂ : FlowSol g_init g_neg) : Prop :=
  s₁.T ≤ s₂.T ∧ ∀ t ∈ Ico 0 s₁.T, s₁.g t = s₂.g t

/-- **Hamilton's 1982 Positive-Ricci 3-Manifold Theorem (Conditional on Short-Time Existence)**:
on a compact connected boundaryless Hausdorff smooth 3-manifold `M` with strictly positive Ricci
curvature (`∀ x v, v ≠ 0 → 0 < Ric(x)(v, v)`, definitionally `HasPositiveRicciCurvature I M`),
assuming only short-time smooth Ricci flow existence from every smooth initial metric, `M` carries
a smooth spherical space form structure (definitionally `IsSmoothSphericalSpaceForm I M 3`). -/
theorem hamilton_positive_ricci_of_short_time_existence [ConnectedSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    (hdim : finrank ℝ E = 3)
    (hRic : ∀ (x : M) (v : TangentSpace I x), v ≠ 0 →
      0 < (leviCivitaConnection I M).ricciTensor x v v)
    (hshort : ∀ g₀ : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x),
      ∃ T : ℝ, 0 < T ∧
        ∃ g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x),
          g 0 = g₀ ∧ IsSmoothRicciFlowOn g (Ico 0 T)) :
    ∃ (g₁ : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
      (Γ : Subgroup (Isom (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)))
      (p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M),
      g₁.IsConstantCurvatureTensor 1 ∧ Finite Γ ∧
      IsCancelSMul Γ (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∧
      IsCoveringMap p ∧ Function.Surjective p ∧
      (let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g₁.toRiemannianMetric⟩;
        IsLocalRiemannianIsometry (𝓡 3) I p) ∧
      (∀ x y, p x = p y ↔
        MulAction.orbitRel Γ (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) x y) := by
  classical
  -- Step 1: Extract the initial smooth Riemannian metric `g_init` from the bundle instance.
  obtain ⟨g_sec, hg_sec_sm, hg_sec_eq⟩ :=
    IsContMDiffRiemannianBundle.exists_contMDiff (IB := I) (n := ∞) (F := E)
      (E := fun x : M ↦ TangentSpace I x)
  have hg_sec_inner : ∀ y : M, g_sec y = innerSL ℝ := fun y ↦ by
    ext u w; exact (hg_sec_eq y u w).symm
  let g_init : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x) :=
    { inner := fun x ↦ (innerSL ℝ : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
      symm := fun _ u v ↦ real_inner_comm v u
      pos := fun _ v hv ↦ real_inner_self_pos.mpr hv
      isVonNBounded := fun x ↦
        (inferInstance : RiemannianBundle (fun y : M ↦ TangentSpace I y)).g.isVonNBounded x
      contMDiff := hg_sec_sm.congr fun y ↦
        congrArg (TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) y) (hg_sec_inner y).symm }
  have hRic0 : ∀ (x : M) (v : TangentSpace I x), v ≠ 0 → 0 < metricRicciCLM g_init x v v := by
    intro x v hv
    rw [metricRicciCLM_eq_ricciTensorCLM g_init (fun _ _ _ ↦ rfl) x, ricciTensorCLM_apply]
    exact hRic x v hv
  obtain ⟨x0⟩ := ‹ConnectedSpace M›.toNonempty
  have hR0_pos : ∀ x : M, 0 < metricScalarCurvature g_init x := fun x ↦ by
    rw [metricScalarCurvature_eq_scalarCurvature g_init (fun _ _ _ ↦ rfl) x]
    let b := stdOrthonormalBasis ℝ (TangentSpace I x)
    rw [(leviCivitaConnection I M).scalarCurvature_eq_sum x b]
    have hfin : 0 < finrank ℝ (TangentSpace I x) := by rw [finrank_tangentSpace, hdim]; omega
    refine Finset.sum_pos (fun i _ ↦ hRic x (b i) fun h0 ↦ ?_)
      (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hfin))
    have hn := b.orthonormal.1 i; rw [h0, norm_zero] at hn; exact zero_ne_one hn
  have hR0_cont : Continuous (fun x : M ↦ metricScalarCurvature g_init x) := by
    have heq : (fun x : M ↦ metricScalarCurvature g_init x) =
        (leviCivitaConnection I M).scalarCurvature :=
      funext fun x ↦ metricScalarCurvature_eq_scalarCurvature g_init (fun _ _ _ ↦ rfl) x
    rw [heq]; exact ((leviCivitaConnection I M).contMDiff_scalarCurvature (n := ⊤)).continuous
  obtain ⟨xm, _, hxm⟩ :=
    isCompact_univ.exists_isMinOn ⟨x0, mem_univ x0⟩ hR0_cont.continuousOn
  let R_min : ℝ := metricScalarCurvature g_init xm
  have hR_min_pos : 0 < R_min := hR0_pos xm
  -- Step 2: Obtain an initial short-time solution `s₀` and build the Zorn poset `FlowSol`.
  obtain ⟨T₀, hT₀, g₀_raw, hg₀_0, hg₀_flow⟩ := hshort g_init
  let g_neg := g₀_raw
  let canon (T : ℝ)
      (g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)) :
      ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x) :=
    fun t ↦ if t < T then g t else g_init
  have hcanon_flow {T : ℝ} (_ : 0 < T)
      {g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
      (hg : IsSmoothRicciFlowOn g (Ico 0 T)) :
      IsSmoothRicciFlowOn (canon T g) (Ico 0 T) := by
    refine ⟨?_, fun t ht x v w ↦ ?_⟩
    · exact hg.smooth.congr fun q hq ↦ by simp [canon, hq.1.2]
    · exact hasDerivAt_ricciFlow_congr
        (by filter_upwards [isOpen_Iio.mem_nhds ht.2] with s hs
            simp [canon, Set.mem_Iio.mp hs])
        (by simp [canon, ht.2]) (hg.flow t ht x v w)
  let s₀ : FlowSol g_init g_neg :=
    { T := T₀, hT := hT₀, g := canon T₀ g₀_raw, hg0 := by simp [canon, hT₀, hg₀_0]
      hg_neg := fun t ht ↦ by simp [canon, lt_trans ht hT₀, g_neg]
      hg_ge := fun t ht ↦ by simp [canon, not_lt.mpr ht], hflow := hcanon_flow hT₀ hg₀_flow }
  let _ : PartialOrder (FlowSol g_init g_neg) :=
    { le := flowSolLE
      le_refl := fun _ ↦ ⟨le_rfl, fun _ _ ↦ rfl⟩
      le_trans := fun _ _ _ h12 h23 ↦ ⟨le_trans h12.1 h23.1,
        fun t ht ↦ (h12.2 t ht).trans (h23.2 t ⟨ht.1, lt_of_lt_of_le ht.2 h12.1⟩)⟩
      le_antisymm := fun s₁ s₂ h12 h21 ↦ by
        rw [FlowSol.ext_iff]
        have hT_eq : s₁.T = s₂.T := le_antisymm h12.1 h21.1
        refine ⟨hT_eq, funext fun t ↦ ?_⟩
        by_cases hneg : t < 0
        · rw [s₁.hg_neg t hneg, s₂.hg_neg t hneg]
        · by_cases hlt : t < s₁.T
          · exact h12.2 t ⟨not_lt.mp hneg, hlt⟩
          · rw [s₁.hg_ge t (not_lt.mp hlt), s₂.hg_ge t (hT_eq ▸ not_lt.mp hlt)] }
  have _ : Nonempty (FlowSol g_init g_neg) := ⟨s₀⟩
  -- Step 3: Every nonempty chain in `FlowSol` has an upper bound in `FlowSol`.
  have hchain_ub : ∀ c : Set (FlowSol g_init g_neg), IsChain (· ≤ ·) c → c.Nonempty →
      ∃ ub : FlowSol g_init g_neg, ∀ s ∈ c, s ≤ ub := by
    intro c hc hne
    have hbdd : BddAbove (FlowSol.T '' c) := ⟨3 / (2 * R_min), by
      rintro _ ⟨s, _, rfl⟩
      exact ricci_flow_finite_extinction_bound hdim hR_min_pos s.hflow
        (fun x ↦ by rw [s.hg0]; exact hxm (mem_univ x))⟩
    obtain ⟨s_any, hs_any⟩ := hne
    let T_sup : ℝ := sSup (FlowSol.T '' c)
    have hT_le (s : FlowSol g_init g_neg) (hs : s ∈ c) : s.T ≤ T_sup :=
      le_csSup hbdd ⟨s, hs, rfl⟩
    have hT_sup_pos : 0 < T_sup := lt_of_lt_of_le s_any.hT (hT_le s_any hs_any)
    have hex_gt {t : ℝ} (ht : t < T_sup) : ∃ s ∈ c, t < s.T := by
      obtain ⟨_, ⟨s, hs, rfl⟩, hlt⟩ :=
        (lt_csSup_iff hbdd ⟨s_any.T, s_any, hs_any, rfl⟩).mp ht
      exact ⟨s, hs, hlt⟩
    let g_sup (t : ℝ) : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x) :=
      if t < 0 then g_neg t
      else if ht : t < T_sup then (Classical.choose (hex_gt ht)).g t
      else g_init
    have hagree (s : FlowSol g_init g_neg) (hs : s ∈ c) (t : ℝ) (ht : t < s.T) :
        g_sup t = s.g t := by
      by_cases hneg : t < 0
      · simp [g_sup, hneg, s.hg_neg t hneg]
      · have ht_sup : t < T_sup := lt_of_lt_of_le ht (hT_le s hs)
        simp only [g_sup, hneg, ht_sup, ite_false, dite_true]
        let s' := Classical.choose (hex_gt ht_sup)
        have hs' : s' ∈ c ∧ t < s'.T := Classical.choose_spec (hex_gt ht_sup)
        rcases hc.total hs'.1 hs with hle | hle
        · exact hle.2 t ⟨not_lt.mp hneg, hs'.2⟩
        · exact (hle.2 t ⟨not_lt.mp hneg, ht⟩).symm
    have hflow_sup : IsSmoothRicciFlowOn g_sup (Ico 0 T_sup) := by
      refine ⟨?_, fun t ht x v w ↦ ?_⟩
      · intro ⟨t, x⟩ ⟨ht, _⟩
        obtain ⟨s, hs, hlt⟩ := hex_gt ht.2
        have hsub : Ico 0 s.T ×ˢ Set.univ ∈ 𝓝[Ico 0 T_sup ×ˢ Set.univ] (t, x) := by
          rw [nhdsWithin_prod_eq, nhdsWithin_univ]
          exact Filter.prod_mem_prod (mem_nhdsWithin.mpr ⟨Iio s.T, isOpen_Iio, hlt,
            fun r hr ↦ ⟨hr.2.1, hr.1⟩⟩) Filter.univ_mem
        have hev : (fun q : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
              (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ)
              q.2 ((g_sup q.1).inner q.2)) =ᶠ[𝓝[Ico 0 T_sup ×ˢ Set.univ] (t, x)]
            (fun q : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
              (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ)
              q.2 ((s.g q.1).inner q.2)) := by
          filter_upwards [hsub] with q hq; rw [hagree s hs q.1 hq.1.2]
        exact ((s.hflow.smooth (t, x) ⟨⟨ht.1, hlt⟩, mem_univ x⟩).mono_of_mem_nhdsWithin hsub
          ).congr_of_eventuallyEq hev (by rw [hagree s hs t hlt])
      · obtain ⟨s, hs, hlt⟩ := hex_gt ht.2
        exact hasDerivAt_ricciFlow_congr
          (by filter_upwards [isOpen_Iio.mem_nhds hlt] with r hr; rw [hagree s hs r hr])
          (hagree s hs t hlt) (s.hflow.flow t ⟨ht.1, hlt⟩ x v w)
    refine ⟨{ T := T_sup, hT := hT_sup_pos, g := g_sup
              hg0 := by rw [hagree s_any hs_any 0 s_any.hT, s_any.hg0]
              hg_neg := fun t ht ↦ by simp [g_sup, ht]
              hg_ge := fun t ht ↦ by
                have hnn : ¬ t < 0 := not_lt.mpr (le_trans hT_sup_pos.le ht)
                simp [g_sup, hnn, not_lt.mpr ht]
              hflow := hflow_sup },
      fun s hs ↦ ⟨hT_le s hs, fun t ht ↦ (hagree s hs t ht.2).symm⟩⟩
  -- Step 4: Zorn's lemma produces a maximal flow `s_max`, which MUST blow up in scalar curvature.
  obtain ⟨s_max, hs_max⟩ := zorn_le_nonempty hchain_ub
  have hblowup : ∀ K : ℝ, ∃ t ∈ Ico 0 s_max.T, ∃ x : M,
      K < metricScalarCurvature (s_max.g t) x := by
    by_contra hnb
    push Not at hnb
    obtain ⟨B_raw, hB_raw⟩ := hnb
    let B : ℝ := max B_raw 1
    have hR_ub (t : ℝ) (ht : t ∈ Ico 0 s_max.T) (x : M) :
        metricScalarCurvature (s_max.g t) x ≤ B :=
      le_trans (hB_raw t ht x) (le_max_left _ _)
    have hRic_nn : ∀ t ∈ Ico 0 s_max.T, ∀ (x : M) (v : TangentSpace I x),
        0 ≤ metricRicciCLM (s_max.g t) x v v := by
      have hminR_cont : ContinuousOn (fun x : M ↦ minRayleigh g_init (metricRicciCLM g_init) x)
          Set.univ :=
        ((continuousOn_minRayleigh (I := I) (by omega) (g := s_max.g)
          (S := fun t ↦ metricRicciCLM (s_max.g t)) (s := Ico 0 s_max.T)
          s_max.hflow.smooth.continuousOn
          (continuousOn_metricRicciCLM_Ico s_max.hT s_max.hflow.smooth)).comp
          ((continuous_const (y := (0 : ℝ))).prodMk continuous_id).continuousOn
          (fun x _ ↦ ⟨left_mem_Ico.mpr s_max.hT, mem_univ x⟩)).congr
          fun x _ ↦ by simp [s_max.hg0]
      obtain ⟨x_r, _, hx_r⟩ := isCompact_univ.exists_isMinOn ⟨x0, mem_univ x0⟩ hminR_cont
      let m_Ric : ℝ := minRayleigh g_init (metricRicciCLM g_init) x_r
      have hm_pos : 0 < m_Ric := by
        obtain ⟨v, hv1, hveq⟩ :=
          exists_unit_apply_eq_minRayleigh (by omega) g_init (metricRicciCLM g_init) x_r
        have hv0 : v ≠ 0 := fun h0 ↦ by simp [h0] at hv1
        dsimp only [m_Ric]; rw [← hveq]; exact hRic0 x_r v hv0
      obtain ⟨xM, _, hxM⟩ :=
        isCompact_univ.exists_isMaxOn ⟨x0, mem_univ x0⟩ hR0_cont.continuousOn
      let ε_p : ℝ := min (1 / 3) (m_Ric / metricScalarCurvature g_init xM)
      have hε0 : 0 < ε_p := lt_min (by norm_num) (div_pos hm_pos (hR0_pos xM))
      have hε3 : ε_p ≤ 1 / 3 := min_le_left _ _
      have hpinch0 : ∀ x (v : TangentSpace I x),
          ε_p * metricScalarCurvature (s_max.g 0) x * (s_max.g 0).inner x v v ≤
            metricRicciCLM (s_max.g 0) x v v := by
        intro x v; rw [s_max.hg0]
        have hv_nn : 0 ≤ g_init.inner x v v := by
          let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) :=
            ⟨g_init.toRiemannianMetric⟩
          change 0 ≤ inner ℝ v v; rw [real_inner_self_eq_norm_sq]; positivity
        have hRxM : 0 < metricScalarCurvature g_init xM := hR0_pos xM
        have h1 : ε_p * metricScalarCurvature g_init x ≤ m_Ric := calc
          ε_p * metricScalarCurvature g_init x
              ≤ (m_Ric / metricScalarCurvature g_init xM) * metricScalarCurvature g_init xM :=
            mul_le_mul (min_le_right _ _) (hxM (mem_univ x)) (hR0_pos x).le (by positivity)
          _ = m_Ric := div_mul_cancel₀ m_Ric hRxM.ne'
        exact le_trans (mul_le_mul_of_nonneg_right h1 hv_nn)
          (le_trans (mul_le_mul_of_nonneg_right (hx_r (mem_univ x)) hv_nn)
            (minRayleigh_mul_inner_le (by omega) g_init (metricRicciCLM g_init) x v))
      intro t ht x v
      have hp := s_max.hflow.ricci_pinching_preserved_on_Ico hdim ht.1 ht.2 hε0 hε3
        (fun y ↦ by rw [s_max.hg0]; exact hR0_pos y) hpinch0 t ⟨ht.1, le_rfl⟩ x v
      have hRt_pos : 0 ≤ metricScalarCurvature (s_max.g t) x := by
        have hmin0 : ∀ y, (0 : ℝ) ≤ metricScalarCurvature (s_max.g 0) y := fun y ↦ by
          rw [s_max.hg0]; exact (hR0_pos y).le
        have h0 := s_max.hflow.scalarCurvature_ge_riccati_on_Ico (by omega) ht.1 ht.2 hmin0
          (by norm_num) t ⟨ht.1, le_rfl⟩ x
        simpa only [zero_div] using h0
      have hv_nn : 0 ≤ (s_max.g t).inner x v v := by
        let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) :=
          ⟨(s_max.g t).toRiemannianMetric⟩
        change 0 ≤ inner ℝ v v; rw [real_inner_self_eq_norm_sq]; positivity
      exact le_trans (mul_nonneg (mul_nonneg hε0.le hRt_pos) hv_nn) hp
    have hRic_bd : ∀ t ∈ Ico 0 s_max.T, ∀ x : M,
        metricRicciNormSq (s_max.g t) x ≤ B ^ 2 := by
      intro t ht x
      let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) :=
        ⟨(s_max.g t).toRiemannianMetric⟩
      let A : TangentSpace I x →ₗ[ℝ] TangentSpace I x :=
        (InnerProductSpace.toDual ℝ (TangentSpace I x)).symm.toLinearMap.comp
          (ricciTensorCLM I M x).toLinearMap
      have hA_inner (u w : TangentSpace I x) : inner ℝ (A u) w = ricciTensorCLM I M x u w := by
        simp [A]
      have hA_symm : A.IsSymmetric := fun u w ↦ by
        rw [hA_inner, real_inner_comm, hA_inner,
          ← metricRicciCLM_eq_ricciTensorCLM (s_max.g t) (fun _ _ _ ↦ rfl) x,
          metricRicciCLM_symm]
      have hfin3 : finrank ℝ (TangentSpace I x) = 3 := by rw [finrank_tangentSpace, hdim]
      let e := hA_symm.eigenvectorBasis hfin3
      let lam : Fin 3 → ℝ := hA_symm.eigenvalues hfin3
      have heig (i j : Fin 3) :
          ricciTensorCLM I M x (e i) (e j) = if i = j then lam i else 0 := by
        rw [← hA_inner, hA_symm.apply_eigenvectorBasis hfin3 i, real_inner_smul_left,
          orthonormal_iff_ite.mp e.orthonormal i j]
        change (lam i) * (if i = j then (1 : ℝ) else 0) = _
        split_ifs <;> ring
      have hlam_nn (i : Fin 3) : 0 ≤ lam i := by
        have h := hRic_nn t ht x (e i)
        rw [metricRicciCLM_eq_ricciTensorCLM (s_max.g t) (fun _ _ _ ↦ rfl) x, heig i i] at h
        simpa using h
      have hR : metricScalarCurvature (s_max.g t) x = lam 0 + lam 1 + lam 2 := by
        rw [metricScalarCurvature_eq_scalarCurvature (s_max.g t) (fun _ _ _ ↦ rfl) x,
          (leviCivitaConnection I M).scalarCurvature_eq_sum x e, Fin.sum_univ_three]
        have hdiag (i : Fin 3) : (leviCivitaConnection I M).ricciTensor x (e i) (e i) = lam i := by
          rw [← ricciTensorCLM_apply, heig i i]; simp
        rw [hdiag 0, hdiag 1, hdiag 2]
      have hN : metricRicciNormSq (s_max.g t) x = lam 0 ^ 2 + lam 1 ^ 2 + lam 2 ^ 2 := by
        rw [metricRicciNormSq_eq_bilinTensorNormSq (s_max.g t) (fun _ _ _ ↦ rfl) x,
          bilinTensorNormSq_def, bilinTensorInner_eq_sum I M e, Fin.sum_univ_three]
        simp [heig, sq]
      have hR_le := hR_ub t ht x
      rw [hR] at hR_le; rw [hN]
      nlinarith [hlam_nn 0, hlam_nn 1, hlam_nn 2]
    -- Extend `s_max.g` smoothly to `g_T`, restart via `hshort g_T`, glue to contradict maximality.
    obtain ⟨g_T, _, hglue⟩ :=
      exists_smooth_extension_and_glue_of_bounded_ricci hdim s_max.hT s_max.hflow hRic_bd
    obtain ⟨ε, hε_pos, g₂_raw, hg₂_0, hg₂_flow⟩ := hshort g_T
    have hg₂_shift : IsSmoothRicciFlowOn (fun t ↦ g₂_raw (t - s_max.T))
        (Ico s_max.T (s_max.T + ε)) := hg₂_flow.time_shift
    have hglued_flow := hglue (s_max.T + ε) (by linarith) (fun t ↦ g₂_raw (t - s_max.T))
      hg₂_shift (by simp [hg₂_0])
    have hT_ext_pos : (0 : ℝ) < s_max.T + ε := by linarith [s_max.hT]
    let s_ext : FlowSol g_init g_neg :=
      { T := s_max.T + ε, hT := hT_ext_pos
        g := canon (s_max.T + ε) (fun t ↦ if t < s_max.T then s_max.g t else g₂_raw (t - s_max.T))
        hg0 := by simp [canon, s_max.hT, hT_ext_pos, s_max.hg0]
        hg_neg := fun t ht ↦ by
          simp [canon, lt_trans ht s_max.hT, lt_trans ht hT_ext_pos, s_max.hg_neg t ht]
        hg_ge := fun t ht ↦ by simp [canon, not_lt.mpr ht]
        hflow := hcanon_flow hT_ext_pos hglued_flow }
    have hle : s_max ≤ s_ext := ⟨by linarith, fun t ht ↦ by
      simp [s_ext, canon, ht.2, lt_trans ht.2 (by linarith : s_max.T < s_max.T + ε)]⟩
    have hT_eq : s_max.T = s_max.T + ε := by
      simpa [s_ext] using congrArg FlowSol.T (le_antisymm hle (hs_max hle))
    linarith
  -- Step 5: Apply `hamilton_ricci_flow_spherical_space_form_three` to `s_max`.
  exact hamilton_ricci_flow_spherical_space_form_three hdim s_max.hT s_max.hflow
    (fun x v hv ↦ by rw [s_max.hg0]; exact hRic0 x v hv) hblowup

end MaximalFlowAndReduction

end TauCeti.Manifold

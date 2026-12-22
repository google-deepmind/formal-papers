module

public import PaperLib.Geometry.Riemannian.IndexForm
public import TauCeti.Geometry.Manifold.Riemannian.FirstVariation.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Exponential.Variation

import TauCeti.Analysis.Calculus.ContDiff.IntervalExtension
import TauCeti.Analysis.Calculus.DerivativeTest
import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.MFDeriv.Parametric.Basic
import TauCeti.Geometry.Manifold.Riemannian.ArcLength
import TauCeti.Geometry.Manifold.Riemannian.Distance
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Extension
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Length
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Metric
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Surface
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity

/-!
# Synge's Second Variation of Riemannian Energy and Minimizing Geodesics

Pointwise and integrated second variation formulas for the Riemannian energy functional
`TauCeti.Manifold.energy` in terms of `TauCeti.Manifold.geodesicIndexForm`, specializations to
fixed-endpoint, transverse-geodesic, and exponential variations, and nonnegativity of the index
form along distance-minimizing geodesic segments.

## Main declarations
* `TauCeti.Manifold.hasDerivAt_inner_alongCurve_curveVelocity_fst`,
  `TauCeti.Manifold.hasDerivAt_deriv_half_norm_sq_curveVelocity`: pointwise second transverse
  derivative of half the squared speed along a `C³` two-parameter family.
* `TauCeti.Manifold.hasDerivAt_deriv_energy`,
  `TauCeti.Manifold.hasDerivAt_deriv_energy_of_acceleration_eq_zero`,
  `TauCeti.Manifold.hasDerivAt_deriv_energy_of_isGeodesicCurveOn`,
  `TauCeti.Manifold.hasDerivAt_deriv_energy_of_isGeodesicCurveOn_curveVelocityWithin`: general and
  geodesic second variation formulas for Riemannian energy.
* `TauCeti.Manifold.IsFixedEndpointVariation.acceleration_left_eq_zero`,
  `TauCeti.Manifold.IsFixedEndpointVariation.acceleration_right_eq_zero`,
  `TauCeti.Manifold.hasDerivAt_deriv_energy_of_transverse_acceleration_eq_zero`,
  `TauCeti.Manifold.IsFixedEndpointVariation.hasDerivAt_deriv_energy`,
  `TauCeti.Manifold.hasDerivAt_deriv_energy_exponentialVariation`,
  `TauCeti.Manifold.hasDerivAt_deriv_energy_exponentialVariation_Icc`: fixed-endpoint,
  transverse-geodesic, and exponential-variation specializations.
* `TauCeti.Manifold.isLocalMin_energy_of_pathELength_eq_edist`,
  `TauCeti.Manifold.geodesicIndexForm_nonneg_of_pathELength_eq_edist`,
  `TauCeti.Manifold.geodesicIndexForm_nonneg_of_pathELength_eq_ofReal_dist`: energy local minimum
  and index-form nonnegativity along minimizing geodesics.

## References

* Zavier Li, *Optimization Geometrodynamics: Variational Reduction and Interaction Curvature*,
  arXiv:2607.06723 (2026) (source licensed under CC BY 4.0).
-/

public section

open Bundle CovariantDerivative Filter Manifold MeasureTheory Metric Module Set
open scoped ContDiff ENNReal Manifold Topology

noncomputable section

namespace TauCeti.Manifold

/-! ### 1. Smooth interval-extension helpers -/

section Helpers

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

private theorem contMDiffAt_symm_trivializationAt [IsManifold I ∞ M]
    {δ : ℝ → M} {c d p q x₀ : ℝ} (hδ : ContMDiffOn 𝓘(ℝ, ℝ) I ∞ δ (Ioo c d))
    {g : ℝ → E} (hg : ContDiff ℝ ∞ g)
    (hsub : Ioo p q ⊆ Ioo c d ∩ δ ⁻¹' (trivializationAt E (TangentSpace I) (δ x₀)).baseSet)
    {t : ℝ} (ht : t ∈ Ioo p q) :
    ContMDiffAt 𝓘(ℝ, ℝ) I.tangent ∞
      (fun s ↦ TotalSpace.mk' E (δ s)
        ((trivializationAt E (TangentSpace I) (δ x₀)).symm (δ s) (g s))) t := by
  let _ : IsManifold I ((⊤ : ℕ∞) + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
  let e := trivializationAt E (TangentSpace I) (δ x₀)
  have hδt : ContMDiffAt 𝓘(ℝ, ℝ) I (⊤ : ℕ∞) δ t := hδ.contMDiffAt (isOpen_Ioo.mem_nhds (hsub ht).1)
  rw [← contMDiffWithinAt_univ] at hδt ⊢
  refine (contDiffWithinAt_sectionCoord_iff δ (fun s ↦ e.symm (δ s) (g s)) hδt (hsub ht).2).mp ?_
  rw [contDiffWithinAt_univ]
  refine hg.contDiffAt.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
  rw [sectionCoord_apply, e.continuousLinearMapAt_apply_of_mem ℝ (hsub hs).2]
  exact congrArg Prod.snd (e.apply_mk_symm (hsub hs).2 (g s))

private theorem exists_contMDiffOn_openNhds_extension_Icc [FiniteDimensional ℝ E] [IsManifold I ∞ M]
    {δ : ℝ → M} {c d a b : ℝ} (hab : a < b) (hsub : Icc a b ⊆ Ioo c d)
    (hδ : ContMDiffOn 𝓘(ℝ, ℝ) I ∞ δ (Ioo c d)) {V : ∀ t, TangentSpace I (δ t)}
    (hV : ContMDiffOn 𝓘(ℝ, ℝ) I.tangent ∞ (fun t ↦ TotalSpace.mk' E (δ t) (V t)) (Icc a b)) :
    ∃ α β : ℝ, α < a ∧ b < β ∧ Ioo α β ⊆ Ioo c d ∧
      ∃ W : ∀ t, TangentSpace I (δ t),
        (∀ t ∈ Icc a b, W t = V t) ∧
        ContMDiffOn 𝓘(ℝ, ℝ) I.tangent ∞ (fun t ↦ TotalSpace.mk' E (δ t) (W t)) (Ioo α β) := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  let _ : IsManifold I ((⊤ : ℕ∞) + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
  let ea := trivializationAt E (TangentSpace I) (δ a)
  let eb := trivializationAt E (TangentSpace I) (δ b)
  obtain ⟨εa, hεa, hball_a⟩ := Metric.isOpen_iff.mp
    (hδ.continuousOn.isOpen_inter_preimage isOpen_Ioo ea.open_baseSet) a
    ⟨hsub ⟨le_rfl, hab.le⟩, FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) (δ a)⟩
  obtain ⟨εb, hεb, hball_b⟩ := Metric.isOpen_iff.mp
    (hδ.continuousOn.isOpen_inter_preimage isOpen_Ioo eb.open_baseSet) b
    ⟨hsub ⟨hab.le, le_rfl⟩, FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) (δ b)⟩
  set r := min ((b - a) / 3) (min (εa / 2) (εb / 2))
  have hr : 0 < r := lt_min (by linarith) (lt_min (half_pos hεa) (half_pos hεb))
  have hr_ba : r ≤ (b - a) / 3 := min_le_left _ _
  have hsub_a : Icc (a - r) (a + r) ⊆ Ioo c d ∩ δ ⁻¹' ea.baseSet := fun t ht ↦ hball_a <| by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    have : r ≤ εa / 2 := (min_le_right _ _).trans (min_le_left _ _)
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hsub_b : Icc (b - r) (b + r) ⊆ Ioo c d ∩ δ ⁻¹' eb.baseSet := fun t ht ↦ hball_b <| by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    have : r ≤ εb / 2 := (min_le_right _ _).trans (min_le_right _ _)
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hIcc_a : Icc a (a + r) ⊆ Icc (a - r) (a + r) := Icc_subset_Icc_left (by linarith)
  have hIcc_b : Icc (b - r) b ⊆ Icc (b - r) (b + r) := Icc_subset_Icc_right (by linarith)
  obtain ⟨ga, hga, hga_eq⟩ := TauCeti.exists_smooth_extension_Icc
    (sectionCoord ℝ (F := E) δ V (δ a)) fun t ht ↦
      (contDiffWithinAt_sectionCoord_iff (n := (⊤ : ℕ∞)) δ V
        ((hδ.mono fun s hs ↦ (hsub_a (hIcc_a hs)).1) t ht)
        (hsub_a (hIcc_a ht)).2).mpr ((hV.mono (Icc_subset_Icc_right (by linarith))) t ht)
  obtain ⟨gb, hgb, hgb_eq⟩ := TauCeti.exists_smooth_extension_Icc
    (sectionCoord ℝ (F := E) δ V (δ b)) fun t ht ↦
      (contDiffWithinAt_sectionCoord_iff (n := (⊤ : ℕ∞)) δ V
        ((hδ.mono fun s hs ↦ (hsub_b (hIcc_b hs)).1) t ht)
        (hsub_b (hIcc_b ht)).2).mpr ((hV.mono (Icc_subset_Icc_left (by linarith))) t ht)
  classical
  let W : ∀ t, TangentSpace I (δ t) := fun t ↦
    if t < a + r then ea.symm (δ t) (ga t) else if b - r < t then eb.symm (δ t) (gb t) else V t
  have hW_eq_V : ∀ t ∈ Icc a b, W t = V t := fun t ht ↦ by
    dsimp only [W]; split_ifs with h1 h2
    · rw [hga_eq ⟨ht.1, h1.le⟩, sectionCoord_apply,
        ← ea.symmL_apply (R := ℝ) (hsub_a (hIcc_a ⟨ht.1, h1.le⟩)).2]
      exact ea.symmL_continuousLinearMapAt (hsub_a (hIcc_a ⟨ht.1, h1.le⟩)).2 (V t)
    · rw [hgb_eq ⟨h2.le, ht.2⟩, sectionCoord_apply,
        ← eb.symmL_apply (R := ℝ) (hsub_b (hIcc_b ⟨h2.le, ht.2⟩)).2]
      exact eb.symmL_continuousLinearMapAt (hsub_b (hIcc_b ⟨h2.le, ht.2⟩)).2 (V t)
    · rfl
  refine ⟨a - r, b + r, by linarith, by linarith, fun t ht ↦ ?_, W, hW_eq_V, fun t ht ↦ ?_⟩
  · rcases lt_or_ge t a with hta | hat
    · exact (hsub_a ⟨ht.1.le, (hta.trans (by linarith)).le⟩).1
    · rcases le_or_gt t b with htb | hbt
      · exact hsub ⟨hat, htb⟩
      · exact (hsub_b ⟨by linarith, ht.2.le⟩).1
  · rcases lt_or_ge t (a + r) with h1 | h1
    · refine ((contMDiffAt_symm_trivializationAt hδ hga (Ioo_subset_Icc_self.trans hsub_a)
          ⟨ht.1, h1⟩).congr_of_eventuallyEq ?_).contMDiffWithinAt
      filter_upwards [isOpen_Ioo.mem_nhds ⟨ht.1, h1⟩] with s hs
      dsimp only [W]; rw [ite_eq_left hs.2]
    · rcases lt_or_ge (b - r) t with h2 | h2
      · refine ((contMDiffAt_symm_trivializationAt hδ hgb (Ioo_subset_Icc_self.trans hsub_b)
            ⟨h2, ht.2⟩).congr_of_eventuallyEq ?_).contMDiffWithinAt
        filter_upwards [isOpen_Ioo.mem_nhds ⟨h2, ht.2⟩] with s hs
        dsimp only [W]; rw [ite_eq_right (by linarith [hs.1]), ite_eq_left hs.1]
      · have hioo : t ∈ Ioo a b := ⟨by linarith, by linarith⟩
        refine (((hV t (Ioo_subset_Icc_self hioo)).contMDiffAt
            (Icc_mem_nhds hioo.1 hioo.2)).congr_of_eventuallyEq ?_).contMDiffWithinAt
        filter_upwards [isOpen_Ioo.mem_nhds hioo] with s hs
        rw [hW_eq_V s (Ioo_subset_Icc_self hs)]


end Helpers

/-! ### 2. Pointwise and integrated second variation of energy -/

section SecondVariation

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

private theorem contMDiffAt_acceleration_fst {F : ℝ → ℝ → M} {t : ℝ}
    (hf : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I 3 (fun z : ℝ × ℝ ↦ F z.1 z.2) (0, t)) :
    ContMDiffAt 𝓘(ℝ, ℝ) I.tangent 1
      (fun r ↦ TotalSpace.mk' E (F 0 r)
        (acceleration (leviCivitaConnection I M) (fun s ↦ F s r) 0)) t := by
  let cov := leviCivitaConnection I M
  let e := trivializationAt E (TangentSpace I) (F 0 t)
  have hcov := cov.isCovariantDerivativeOn (s := e.baseSet)
  let Γ := christoffelMap (finBasis ℝ E) hcov
  have : ContMDiffCovariantDerivativeOn E ∞ cov.toFun e.baseSet :=
    contMDiffCovariantDerivativeOn_of_isOpen (n := ∞) cov e.open_baseSet
  let _ : IsManifold I ((⊤ : ℕ∞) + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
  let _ : IsManifold I ((⊤ : ℕ∞) + 1 + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
  let _ : IsManifold I (1 + 1) M := IsManifold.of_le (n := ∞) (by simp)
  let _ : ContMDiffVectorBundle ((⊤ : ℕ∞) + 1) E (TangentSpace I : M → Type _) I :=
    TangentBundle.contMDiffVectorBundle
  let _ : ContMDiffVectorBundle 1 E (TangentSpace I : M → Type _) I :=
    TangentBundle.contMDiffVectorBundle
  have hbase : F 0 t ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) _
  have hF0 : ContMDiffAt 𝓘(ℝ, ℝ) I 3 (F 0) t :=
    hf.comp t (contMDiff_iff_contDiff.mpr (contDiff_prodMk_right (n := 3) (0 : ℝ))).contMDiffAt
  rw [← contMDiffWithinAt_univ]
  refine (contDiffWithinAt_sectionCoord_iff (F 0) _
    (hF0.of_le (by norm_num)).contMDiffWithinAt hbase).mp ?_
  rw [contDiffWithinAt_univ]
  set φ : ℝ × ℝ → E := fun z ↦ extChartAt I (F 0 t) (F z.1 z.2)
  have hφ3 : ContDiffAt ℝ 3 φ (0, t) := contMDiffAt_iff_contDiffAt.mp
    ((contMDiffAt_extChartAt' (mem_chart_source H (F 0 t))).comp (0, t) hf)
  have hφ_s : ContDiffAt ℝ 1 (fun r ↦ deriv (fun s ↦ φ (s, r)) 0) t :=
    TauCeti.contDiffAt_deriv_slice_left (n := 1) (hφ3.of_le (by norm_num))
  have hφ2_d1 : ContDiffAt ℝ 2 (fun z : ℝ × ℝ ↦ fderiv ℝ φ z (1, 0)) (0, t) :=
    (hφ3.fderiv_right (m := 2) (by norm_num)).clm_apply contDiffAt_const
  have hφ_ss : ContDiffAt ℝ 1 (fun r ↦ deriv (fun s ↦ fderiv ℝ φ (s, r) (1, 0)) 0) t :=
    TauCeti.contDiffAt_deriv_slice_left (n := 1) hφ2_d1
  have hΓ : ContMDiffAt I 𝓘(ℝ, E →L[ℝ] E →L[ℝ] E) ∞ Γ (F 0 t) :=
    (contMDiffOn_christoffelMap (n := (⊤ : ℕ∞)) (finBasis ℝ E) hcov).contMDiffAt
      (e.open_baseSet.mem_nhds hbase)
  have hΓ_r : ContDiffAt ℝ 1 (fun r ↦ Γ (F 0 r)) t :=
    contMDiffAt_iff_contDiffAt.mp ((hΓ.of_le (by simp)).comp t (hF0.of_le (by norm_num)))
  have hcoord_smooth : ContDiffAt ℝ 1
      (fun r ↦ deriv (fun s ↦ fderiv ℝ φ (s, r) (1, 0)) 0 +
        Γ (F 0 r) (deriv (fun s ↦ φ (s, r)) 0) (deriv (fun s ↦ φ (s, r)) 0)) t :=
    hφ_ss.add ((hΓ_r.clm_apply hφ_s).clm_apply hφ_s)
  refine hcoord_smooth.congr_of_eventuallyEq ?_
  have hWo : IsOpen {z : ℝ × ℝ | ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I 3 (fun z : ℝ × ℝ ↦ F z.1 z.2) z} :=
    TauCeti.isOpen_setOfPred_contMDiffAt (by simp)
  obtain ⟨w, hw, hφw⟩ := hφ3.contDiffOn (m := 1) (by norm_num) (by simp)
  have hφ_diff_ev : ∀ᶠ z in 𝓝 (0, t), DifferentiableAt ℝ φ z :=
    (hφw.differentiableOn one_ne_zero).eventually_differentiableAt hw
  obtain ⟨U, hU_nhds, V, hV_nhds, hUV⟩ :=
    mem_nhds_prod_iff.mp (Filter.inter_mem (hWo.mem_nhds hf) hφ_diff_ev)
  obtain ⟨Uo, hUo_sub, hUo_open, h0Uo⟩ := _root_.mem_nhds_iff.mp hU_nhds
  obtain ⟨Vo, hVo_sub, hVo_open, htVo⟩ := _root_.mem_nhds_iff.mp hV_nhds
  have hnear_base : ∀ᶠ r in 𝓝 t, F 0 r ∈ e.baseSet :=
    hF0.continuousAt.preimage_mem_nhds (e.open_baseSet.mem_nhds hbase)
  filter_upwards [hVo_open.mem_nhds htVo, hnear_base] with r hr hr_base
  have hcurve : ContMDiffOn 𝓘(ℝ, ℝ) I 2 (fun s ↦ F s r) Uo := fun s hs ↦
    (((hUV ⟨hUo_sub hs, hVo_sub hr⟩).1.of_le (by norm_num)).comp s
      (contMDiff_iff_contDiff.mpr (contDiff_prodMk_left (n := 2) r)).contMDiffAt).contMDiffWithinAt
  rw [sectionCoord_apply, ← accelerationWithin_of_mem_nhds cov (fun s ↦ F s r)
      (hUo_open.mem_nhds h0Uo),
    accelerationWithin_eq_symmL cov (fun s ↦ F s r) hUo_open.uniqueDiffOn hcurve h0Uo hr_base,
    e.continuousLinearMapAt_symmL (R := ℝ) hr_base]
  have hd1 : derivWithin (extChartAt I (F 0 t) ∘ fun q ↦ F q r) Uo =ᶠ[𝓝 0]
      fun s ↦ fderiv ℝ φ (s, r) (1, 0) := by
    filter_upwards [hUo_open.mem_nhds h0Uo] with s hs
    rw [derivWithin_of_mem_nhds (hUo_open.mem_nhds hs), Function.comp_def]
    exact (TauCeti.hasDerivAt_parameterCurve_uncurry (u := fun q p ↦ φ (q, p))
      (hUV ⟨hUo_sub hs, hVo_sub hr⟩).2).deriv
  have hd0 : derivWithin (extChartAt I (F 0 t) ∘ fun q ↦ F q r) Uo 0 =
      deriv (fun s ↦ φ (s, r)) 0 := by
    rw [derivWithin_of_mem_nhds (hUo_open.mem_nhds h0Uo), Function.comp_def]
  rw [derivWithin_of_mem_nhds (hUo_open.mem_nhds h0Uo), hd1.deriv_eq, hd0]

/-- Transverse derivative at `s = 0` of `s ↦ ⟪D_s ∂_t F(s, t), ∂_t F(s, t)⟫` for a two-parameter
family `F` that is `C³` at `(0, t)`. -/
theorem hasDerivAt_inner_alongCurve_curveVelocity_fst {F : ℝ → ℝ → M} {t : ℝ}
    (hf : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I 3 (fun z : ℝ × ℝ ↦ F z.1 z.2) (0, t)) :
    HasDerivAt
      (fun s ↦ inner ℝ
        (alongCurve (leviCivitaConnection I M) (fun q ↦ F q t) (fun q ↦ curveVelocity I (F q) t) s)
        (curveVelocity I (F s) t))
      (‖alongCurve (leviCivitaConnection I M) (F 0) (variationField I F) t‖ ^ 2 -
        inner ℝ ((leviCivitaConnection I M).curvatureTensor (F 0 t) (variationField I F t)
          (curveVelocity I (F 0) t) (curveVelocity I (F 0) t)) (variationField I F t) +
        deriv (fun r ↦ inner ℝ (acceleration (leviCivitaConnection I M) (fun s ↦ F s r) 0)
          (curveVelocity I (F 0) r)) t -
        inner ℝ (acceleration (leviCivitaConnection I M) (fun s ↦ F s t) 0)
          (acceleration (leviCivitaConnection I M) (F 0) t)) 0 := by
  let cov := leviCivitaConnection I M
  have htor : cov.IsTorsionFree :=
    (isTorsionFree_iff_torsion_eq_zero _).2 (torsion_leviCivitaConnection_eq_zero I)
  have hm := isMetricCompatible_leviCivitaConnection (I := I) (M := M)
  have : IsManifold I (minSmoothness ℝ 2) M := IsManifold.of_le (n := ∞) (by simp)
  have hWo : IsOpen {z : ℝ × ℝ | ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I 3 (fun z : ℝ × ℝ ↦ F z.1 z.2) z} :=
    TauCeti.isOpen_setOfPred_contMDiffAt (by simp)
  obtain ⟨U, V, hUo, hVo, h0U, htV, hUV⟩ := isOpen_prod_iff.mp hWo 0 t hf
  let Ws : ∀ s r : ℝ, TangentSpace I (F s r) := fun s r ↦ curveVelocity I (fun q ↦ F q r) s
  let T : ∀ s r : ℝ, TangentSpace I (F s r) := fun s r ↦ curveVelocity I (F s) r
  have hswap_s : ∀ s ∈ U,
      alongCurve cov (fun q ↦ F q t) (fun q ↦ T q t) s = alongCurve cov (F s) (Ws s) t :=
    fun s hs ↦ (alongCurve_curveVelocity_comm cov htor (f := F) (u := s) (v := t)
      ((hUV ⟨hs, htV⟩).of_le (by rw [minSmoothness_of_isRCLikeNormedField]; norm_num))).symm
  have hWs_lift : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I.tangent 2
      (fun z : ℝ × ℝ ↦ TotalSpace.mk' E (F z.1 z.2) (Ws z.1 z.2)) (0, t) := by
    have hswap3 : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) 3 (fun z : ℝ × ℝ ↦ (z.2, z.1)) :=
      contMDiff_iff_contDiff.mpr (by fun_prop)
    have hswap2 : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) 2 (fun z : ℝ × ℝ ↦ (z.2, z.1)) :=
      contMDiff_iff_contDiff.mpr (by fun_prop)
    have hswapF : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I 3 (fun z : ℝ × ℝ ↦ F z.2 z.1) (t, 0) :=
      ContMDiffAt.comp (g := fun z : ℝ × ℝ ↦ F z.1 z.2) (f := fun z : ℝ × ℝ ↦ (z.2, z.1)) (t, 0)
        hf hswap3.contMDiffAt
    exact (hswapF.contMDiffAt_curveVelocity_snd (f := fun a b ↦ F b a) (m := 2)
      (by norm_num)).comp (0, t) hswap2.contMDiffAt
  have hbase0 : F 0 t ∈ (trivializationAt E (TangentSpace I) (F 0 t)).baseSet :=
    FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) (F 0 t)
  have hT_slice_on : ContMDiffOn 𝓘(ℝ, ℝ) I.tangent 2
      (fun s ↦ TotalSpace.mk' E (F s t) (T s t)) U := fun s hs ↦
    (ContMDiffAt.comp (g := fun z : ℝ × ℝ ↦ TotalSpace.mk' E (F z.1 z.2) (T z.1 z.2))
      (f := fun q : ℝ ↦ (q, t)) s
      ((hUV ⟨hs, htV⟩).contMDiffAt_curveVelocity_snd (m := 2) (by norm_num))
      (contMDiff_iff_contDiff.mpr (contDiff_prodMk_left (n := 2) t)).contMDiffAt).contMDiffWithinAt
  have hDsT_coord : DifferentiableAt ℝ
      (sectionCoord ℝ (F := E) (fun s ↦ F s t)
        (alongCurve cov (fun q ↦ F q t) (fun q ↦ T q t)) (F 0 t)) 0 := by
    have hwithin := differentiableWithinAt_sectionCoord_alongCurveWithin_leviCivitaConnection
      hUo.uniqueDiffOn (hT_slice_on 0 h0U) h0U
    have hev : sectionCoord ℝ (F := E) (fun s ↦ F s t)
        (alongCurve cov (fun q ↦ F q t) (fun q ↦ T q t)) (F 0 t) =ᶠ[𝓝 0]
        sectionCoord ℝ (F := E) (fun s ↦ F s t)
          (alongCurveWithin cov (fun q ↦ F q t) (fun q ↦ T q t) U) (F 0 t) := by
      filter_upwards [hUo.mem_nhds h0U] with s hs
      rw [sectionCoord_apply, sectionCoord_apply,
        alongCurveWithin_of_mem_nhds _ _ _ (hUo.mem_nhds hs)]
    exact (hwithin.differentiableAt (hUo.mem_nhds h0U)).congr_of_eventuallyEq hev
  have hT0_coord : DifferentiableAt ℝ
      (sectionCoord ℝ (F := E) (fun s ↦ F s t) (fun s ↦ T s t) (F 0 t)) 0 :=
    (hf.of_le (by norm_num)).differentiableAt_sectionCoord_curveVelocity_snd hbase0
  have hcurve0 : MDifferentiableAt 𝓘(ℝ, ℝ) I (fun s ↦ F s t) 0 :=
    ((hf.of_le (by norm_num)).comp 0
      (contMDiff_iff_contDiff.mpr (contDiff_prodMk_left (n := 2) t)).contMDiffAt)
      |>.mdifferentiableAt two_ne_zero
  have hprod2 := hm.hasDerivAt_inner_alongCurve hcurve0 hDsT_coord hT0_coord
  have hDsT_eq_DtWs : alongCurve cov (fun s ↦ F s t)
      (alongCurve cov (fun q ↦ F q t) (fun q ↦ T q t)) 0 =
      alongCurve cov (fun s ↦ F s t) (fun s ↦ alongCurve cov (F s) (Ws s) t) 0 :=
    alongCurve_congr cov (fun s ↦ F s t) _
      (Filter.Eventually.mono (hUo.mem_nhds h0U) fun s hs ↦ hswap_s s hs)
  have hcomm := alongCurve_alongCurve_sub_alongCurve_alongCurve cov (f := F) (W := Ws)
    (u := 0) (v := t) hWs_lift
  have hAcc_eq : (fun r ↦ alongCurve cov (fun q ↦ F q r) (fun q ↦ Ws q r) 0) =
      fun r ↦ acceleration cov (fun s ↦ F s r) 0 :=
    funext fun r ↦ (acceleration_def cov (fun s ↦ F s r) 0).symm
  rw [hAcc_eq] at hcomm
  have hA_coord : DifferentiableAt ℝ
      (sectionCoord ℝ (F := E) (F 0) (fun r ↦ acceleration cov (fun s ↦ F s r) 0) (F 0 t)) t :=
    differentiableAt_sectionCoord (F 0) _
      ((contMDiffAt_acceleration_fst hf).mdifferentiableAt one_ne_zero) hbase0
  have hF0_on : ContMDiffOn 𝓘(ℝ, ℝ) I 2 (F 0) V := fun r hr ↦
    (((hUV ⟨h0U, hr⟩).of_le (by norm_num)).comp r
      (contMDiff_iff_contDiff.mpr (contDiff_prodMk_right (n := 2) (0 : ℝ))).contMDiffAt)
      |>.contMDiffWithinAt
  have hvel_coord : DifferentiableAt ℝ
      (sectionCoord ℝ (F := E) (F 0) (curveVelocity I (F 0)) (F 0 t)) t :=
    differentiableAt_sectionCoord_curveVelocity (I := I) (E := E) (γ := F 0) hF0_on hVo htV
  have hF0_mdiff : MDifferentiableAt 𝓘(ℝ, ℝ) I (F 0) t :=
    ((hF0_on t htV).contMDiffAt (hVo.mem_nhds htV)).mdifferentiableAt two_ne_zero
  have hA_prod := hm.hasDerivAt_inner_alongCurve hF0_mdiff hA_coord hvel_coord
  have hWs0 : Ws 0 = variationField I F := funext fun r ↦ (variationField_apply F r).symm
  have hnorm_term : inner ℝ (cov.alongCurve (fun q ↦ F q t) (fun q ↦ T q t) 0)
      (cov.alongCurve (fun s ↦ F s t) (fun s ↦ T s t) 0) =
      ‖cov.alongCurve (F 0) (variationField I F) t‖ ^ 2 := by
    rw [hswap_s 0 h0U, hWs0, real_inner_self_eq_norm_sq]
  have hcurv : inner ℝ (cov.curvatureTensor (F 0 t) (curveVelocity I (fun q ↦ F q t) 0)
      (curveVelocity I (F 0) t) (Ws 0 t)) (T 0 t) =
      -inner ℝ (cov.curvatureTensor (F 0 t) (variationField I F t)
        (curveVelocity I (F 0) t) (curveVelocity I (F 0) t)) (variationField I F t) := by
    dsimp only [T]
    rw [← variationField_apply F t, congrFun hWs0 t, hm.inner_curvatureTensor_eq_neg,
      real_inner_comm]
  refine hprod2.congr_deriv ?_
  rw [hDsT_eq_DtWs, sub_eq_iff_eq_add.mp hcomm, inner_add_left, hcurv, hnorm_term,
    hA_prod.deriv, ← acceleration_def cov (F 0) t]
  dsimp only [T]
  ring

/-- **Pointwise second transverse derivative of half the squared speed.** At any parameter `t` where
a two-parameter family `F` is `C³` at `(0, t)`, the function `s ↦ ‖∂_t F(s, t)‖² / 2` has second
derivative `‖D_t V(t)‖² - ⟪R(V(t), γ'(t))γ'(t), V(t)⟫ + d/dt ⟪A(t), γ'(t)⟫ - ⟪A(t), D_t γ'(t)⟫` at
`s = 0`, where `γ = F 0`, `V = variationField I F`, and `A(t) = acceleration ∇ (F · t) 0`. -/
theorem hasDerivAt_deriv_half_norm_sq_curveVelocity {F : ℝ → ℝ → M} {t : ℝ}
    (hf : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I 3 (fun z : ℝ × ℝ ↦ F z.1 z.2) (0, t)) :
    HasDerivAt (deriv (fun s ↦ ‖curveVelocity I (F s) t‖ ^ 2 / 2))
      (‖alongCurve (leviCivitaConnection I M) (F 0) (variationField I F) t‖ ^ 2 -
        inner ℝ ((leviCivitaConnection I M).curvatureTensor (F 0 t) (variationField I F t)
          (curveVelocity I (F 0) t) (curveVelocity I (F 0) t)) (variationField I F t) +
        deriv (fun r ↦ inner ℝ (acceleration (leviCivitaConnection I M) (fun s ↦ F s r) 0)
          (curveVelocity I (F 0) r)) t -
        inner ℝ (acceleration (leviCivitaConnection I M) (fun s ↦ F s t) 0)
          (acceleration (leviCivitaConnection I M) (F 0) t)) 0 := by
  have hWo : IsOpen {z : ℝ × ℝ | ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I 2 (fun z : ℝ × ℝ ↦ F z.1 z.2) z} :=
    TauCeti.isOpen_setOfPred_contMDiffAt (by simp)
  obtain ⟨U, _, hUo, _, h0U, htV, hUV⟩ := isOpen_prod_iff.mp hWo 0 t (hf.of_le (by norm_num))
  have hev : deriv (fun s ↦ ‖curveVelocity I (F s) t‖ ^ 2 / 2) =ᶠ[𝓝 0]
      fun s ↦ inner ℝ
        (alongCurve (leviCivitaConnection I M) (fun q ↦ F q t) (fun q ↦ curveVelocity I (F q) t) s)
        (curveVelocity I (F s) t) := by
    filter_upwards [hUo.mem_nhds h0U] with s hs
    have hsurf : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I 2 (fun z : ℝ × ℝ ↦ F z.1 z.2) (s, t) := hUV ⟨hs, htV⟩
    have hbase : F s t ∈ (trivializationAt E (TangentSpace I) (F s t)).baseSet :=
      FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) (F s t)
    have hTcoord : DifferentiableAt ℝ
        (sectionCoord ℝ (F := E) (fun q ↦ F q t) (fun q ↦ curveVelocity I (F q) t) (F s t)) s :=
      hsurf.differentiableAt_sectionCoord_curveVelocity_snd hbase
    have hcurve : MDifferentiableAt 𝓘(ℝ, ℝ) I (fun q ↦ F q t) s :=
      (hsurf.comp s
        (contMDiff_iff_contDiff.mpr (contDiff_prodMk_left (n := 2) t)).contMDiffAt)
        |>.mdifferentiableAt two_ne_zero
    have hprod := (isMetricCompatible_leviCivitaConnection I).hasDerivAt_inner_alongCurve
      hcurve hTcoord hTcoord
    have heq : (fun q ↦ ‖curveVelocity I (F q) t‖ ^ 2 / 2) =
        fun q ↦ inner ℝ (curveVelocity I (F q) t) (curveVelocity I (F q) t) / 2 :=
      funext fun q ↦ by rw [real_inner_self_eq_norm_sq]
    rw [heq, (hprod.div_const 2).deriv, real_inner_comm (curveVelocity I (F s) t)]
    ring
  exact (hasDerivAt_inner_alongCurve_curveVelocity_fst hf).congr_of_eventuallyEq hev

/-- **Synge's general second variation formula for Riemannian energy.** For any two-parameter family
`F` that is `C³` at every point of `{0} × uIcc a b`, the second derivative at `s = 0` of
`s ↦ energy I (F s) a b` is
`I_{a, b}^γ(V, V) + ⟪A(b), γ'(b)⟫ - ⟪A(a), γ'(a)⟫ - ∫_a^b ⟪A(t), D_t γ'(t)⟫ dt`,
where `γ = F 0`, `V = variationField I F`, and `A(t) = acceleration ∇ (F · t) 0`. -/
theorem hasDerivAt_deriv_energy {F : ℝ → ℝ → M} {a b : ℝ}
    (hF : ∀ t ∈ uIcc a b, ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I 3 (fun z : ℝ × ℝ ↦ F z.1 z.2) (0, t)) :
    HasDerivAt (deriv (fun s ↦ energy I (F s) a b))
      (geodesicIndexForm I (F 0) (variationField I F) (variationField I F) a b +
        inner ℝ (acceleration (leviCivitaConnection I M) (fun s ↦ F s b) 0)
          (curveVelocity I (F 0) b) -
        inner ℝ (acceleration (leviCivitaConnection I M) (fun s ↦ F s a) 0)
          (curveVelocity I (F 0) a) -
        ∫ t in a..b, inner ℝ (acceleration (leviCivitaConnection I M) (fun s ↦ F s t) 0)
          (acceleration (leviCivitaConnection I M) (F 0) t)) 0 := by
  obtain ⟨U, W, hUo, hWo, h0U, hW_sub, hfUW⟩ :=
    TauCeti.exists_isOpen_prod_contMDiffOn isCompact_uIcc (n := (3 : ℕ∞ω)) (by simp) hF
  have hUVo : IsOpen (U ×ˢ W) := hUo.prod hWo
  have hsurf : ∀ {s t : ℝ}, s ∈ U → t ∈ W →
      ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I 3 (fun z : ℝ × ℝ ↦ F z.1 z.2) (s, t) :=
    fun hs ht ↦ hfUW.contMDiffAt (hUVo.mem_nhds ⟨hs, ht⟩)
  set G : ℝ × ℝ → ℝ := fun z ↦
    inner ℝ (mfderiv 𝓘(ℝ, ℝ × ℝ) I (fun z : ℝ × ℝ ↦ F z.1 z.2) z ((0 : ℝ), (1 : ℝ)))
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I (fun z : ℝ × ℝ ↦ F z.1 z.2) z ((0 : ℝ), (1 : ℝ)))
  set G₁ : ℝ × ℝ → ℝ := fun z ↦ fderiv ℝ G z (1, 0) / 2
  have hG : ContDiffOn ℝ 2 G (U ×ˢ W) :=
    hfUW.contDiffOn_inner_mfderiv (by norm_num) hUVo _ _
  have hG₁ : ContDiffOn ℝ 1 G₁ (U ×ˢ W) :=
    ((hG.fderiv_of_isOpen hUVo (by norm_num)).clm_apply contDiffOn_const).div_const 2
  have hGeq : ∀ {s t : ℝ}, s ∈ U → t ∈ W → G (s, t) = ‖curveVelocity I (F s) t‖ ^ 2 := by
    intro s t hs ht
    rw [← real_inner_self_eq_norm_sq,
      curveVelocity_eq_mfderiv_snd ((hsurf hs ht).mdifferentiableAt (by norm_num))]
  have hderiv_energy : ∀ᶠ s in 𝓝 0,
      deriv (fun s ↦ energy I (F s) a b) s = ∫ t in a..b, G₁ (s, t) := by
    filter_upwards [hUo.mem_nhds h0U] with s₀ hs₀
    have henergy_ev : (fun s ↦ energy I (F s) a b) =ᶠ[𝓝 s₀]
        fun s ↦ (∫ t in a..b, G (s, t)) / 2 := by
      filter_upwards [hUo.mem_nhds hs₀] with s hs
      rw [energy_def]
      congr 1
      exact intervalIntegral.integral_congr fun t ht ↦ (hGeq hs (hW_sub ht)).symm
    obtain ⟨_, hGd⟩ := TauCeti.hasDerivAt_intervalIntegral_of_contDiffOn hUVo
      (hG.of_le (by norm_num)) (prod_mono (singleton_subset_iff.mpr hs₀) hW_sub)
    have hd := ((hGd.div_const 2).congr_of_eventuallyEq henergy_ev).deriv
    rwa [← intervalIntegral.integral_div] at hd
  obtain ⟨_, hG₁d⟩ := TauCeti.hasDerivAt_intervalIntegral_of_contDiffOn hUVo hG₁
    (prod_mono (singleton_subset_iff.mpr h0U) hW_sub)
  let cov := leviCivitaConnection I M
  let V := variationField I F
  let A : ∀ r, TangentSpace I (F 0 r) := fun r ↦ acceleration cov (fun s ↦ F s r) 0
  have hG₁_pt : ∀ t ∈ W, fderiv ℝ G₁ (0, t) (1, 0) =
      (‖alongCurve cov (F 0) V t‖ ^ 2 -
        inner ℝ (cov.curvatureTensor (F 0 t) (V t) (curveVelocity I (F 0) t)
          (curveVelocity I (F 0) t)) (V t)) +
        deriv (fun r ↦ inner ℝ (A r) (curveVelocity I (F 0) r)) t -
        inner ℝ (A t) (acceleration cov (F 0) t) := by
    intro t ht
    have hpath0 : HasDerivAt (fun s : ℝ ↦ (s, t)) (1, 0) 0 :=
      (hasDerivAt_id' (x := (0 : ℝ))).prodMk (hasDerivAt_const 0 t)
    have hG₁_deriv : HasDerivAt (fun s ↦ G₁ (s, t)) (fderiv ℝ G₁ (0, t) (1, 0)) 0 :=
      HasFDerivAt.comp_hasDerivAt (f := fun s : ℝ ↦ (s, t)) 0
        (((hG₁.differentiableOn one_ne_zero (0, t) ⟨h0U, ht⟩).differentiableAt
          (hUVo.mem_nhds ⟨h0U, ht⟩)).hasFDerivAt) hpath0
    have hG₁_ev : (fun s ↦ G₁ (s, t)) =ᶠ[𝓝 0]
        deriv (fun s ↦ ‖curveVelocity I (F s) t‖ ^ 2 / 2) := by
      filter_upwards [hUo.mem_nhds h0U] with s₀ hs₀
      have hpath : HasDerivAt (fun q : ℝ ↦ (q, t)) (1, 0) s₀ :=
        (hasDerivAt_id' (x := s₀)).prodMk (hasDerivAt_const s₀ t)
      have hGs : HasDerivAt (fun q ↦ G (q, t) / 2) (G₁ (s₀, t)) s₀ :=
        (HasFDerivAt.comp_hasDerivAt (f := fun q : ℝ ↦ (q, t)) s₀
          (((hG.differentiableOn (by norm_num) (s₀, t) ⟨hs₀, ht⟩).differentiableAt
            (hUVo.mem_nhds ⟨hs₀, ht⟩)).hasFDerivAt) hpath).div_const 2
      have hGeq_s : (fun q ↦ G (q, t) / 2) =ᶠ[𝓝 s₀] fun q ↦ ‖curveVelocity I (F q) t‖ ^ 2 / 2 := by
        filter_upwards [hUo.mem_nhds hs₀] with q hq
        rw [hGeq hq ht]
      exact (hGs.congr_of_eventuallyEq hGeq_s.symm).deriv.symm
    exact (hG₁_deriv.congr_of_eventuallyEq hG₁_ev.symm).unique
      (hasDerivAt_deriv_half_norm_sq_curveVelocity (hsurf h0U ht))
  have hV_on : ContMDiffOn 𝓘(ℝ, ℝ) I.tangent 2
      (fun r ↦ TotalSpace.mk' E (F 0 r) (V r)) W := by
    intro r hr
    have hswap3 : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) 3 (fun z : ℝ × ℝ ↦ (z.2, z.1)) :=
      contMDiff_iff_contDiff.mpr (by fun_prop)
    have hswapF : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I 3 (fun z : ℝ × ℝ ↦ F z.2 z.1) (r, 0) :=
      ContMDiffAt.comp (g := fun z : ℝ × ℝ ↦ F z.1 z.2) (f := fun z : ℝ × ℝ ↦ (z.2, z.1)) (r, 0)
        (hsurf h0U hr) hswap3.contMDiffAt
    have hcomp := (ContMDiffAt.comp
      (g := fun z : ℝ × ℝ ↦ TotalSpace.mk' E (F z.2 z.1) (curveVelocity I (fun q ↦ F q z.1) z.2))
      (f := fun q : ℝ ↦ (q, (0 : ℝ))) r
      (hswapF.contMDiffAt_curveVelocity_snd (f := fun a b ↦ F b a) (m := 2) (by norm_num))
      (contMDiff_iff_contDiff.mpr (contDiff_prodMk_left (n := 2) (0 : ℝ))).contMDiffAt)
      |>.contMDiffWithinAt (s := W)
    exact hcomp.congr_of_eventuallyEq
      (Eventually.of_forall fun q ↦ by simp [V, variationField_apply])
      (by simp [V, variationField_apply])
  have hF0_on : ContMDiffOn 𝓘(ℝ, ℝ) I 3 (F 0) W := fun r hr ↦
    ((hsurf h0U hr).comp r
      (contMDiff_iff_contDiff.mpr (contDiff_prodMk_right (n := 3) (0 : ℝ))).contMDiffAt)
      |>.contMDiffWithinAt
  have hvel_on : ContMDiffOn 𝓘(ℝ, ℝ) I.tangent 2
      (fun r ↦ TotalSpace.mk' E (F 0 r) (curveVelocity I (F 0) r)) W :=
    (hF0_on.contMDiffOn_curveVelocityLiftWithin (m := 2) (by norm_num) hWo.uniqueMDiffOn).congr
      fun r hr ↦ by
        rw [curveVelocityLiftWithin_apply, curveVelocityWithin_of_mem_nhds (hWo.mem_nhds hr)]
  have hA_on : ContMDiffOn 𝓘(ℝ, ℝ) I.tangent 1
      (fun r ↦ TotalSpace.mk' E (F 0 r) (A r)) W := fun r hr ↦
    (contMDiffAt_acceleration_fst (hsurf h0U hr)).contMDiffWithinAt
  have hDV_on : ContMDiffOn 𝓘(ℝ, ℝ) I.tangent 1
      (fun r ↦ TotalSpace.mk' E (F 0 r) (alongCurve cov (F 0) V r)) W :=
    (contMDiffOn_alongCurveWithin_leviCivitaConnection (m := ∞) (k := ∞) (by simp) (by simp)
      hWo.uniqueDiffOn hV_on).congr fun r hr ↦ by
      rw [alongCurveWithin_of_mem_nhds _ _ _ (hWo.mem_nhds hr)]
  have hacc0_on : ContMDiffOn 𝓘(ℝ, ℝ) I.tangent 1
      (fun r ↦ TotalSpace.mk' E (F 0 r) (acceleration cov (F 0) r)) W :=
    (contMDiffOn_alongCurveWithin_leviCivitaConnection (m := ∞) (k := ∞) (by simp) (by simp)
      hWo.uniqueDiffOn hvel_on).congr fun r hr ↦ by
      rw [alongCurveWithin_of_mem_nhds _ _ _ (hWo.mem_nhds hr), ← acceleration_def]
  have hR_on : ContMDiffOn 𝓘(ℝ, ℝ) I.tangent 1
      (fun r ↦ TotalSpace.mk' E (F 0 r)
        (cov.curvatureTensor (F 0 r) (V r) (curveVelocity I (F 0) r)
          (curveVelocity I (F 0) r))) W :=
    contMDiffOn_curvatureTensor_sectionAlong cov (hV_on.of_le (by norm_num))
      (hvel_on.of_le (by norm_num)) (hvel_on.of_le (by norm_num))
  have hint_idx : IntervalIntegrable
      (fun t ↦ ‖alongCurve cov (F 0) V t‖ ^ 2 -
        inner ℝ (cov.curvatureTensor (F 0 t) (V t) (curveVelocity I (F 0) t)
          (curveVelocity I (F 0) t)) (V t)) volume a b := by
    have hcont : ContinuousOn
        (fun t ↦ inner ℝ (alongCurve cov (F 0) V t) (alongCurve cov (F 0) V t) -
          inner ℝ (cov.curvatureTensor (F 0 t) (V t) (curveVelocity I (F 0) t)
            (curveVelocity I (F 0) t)) (V t)) W :=
      (continuousOn_inner_sectionAlong hDV_on.continuousOn hDV_on.continuousOn).sub
        (continuousOn_inner_sectionAlong hR_on.continuousOn hV_on.continuousOn)
    exact ((hcont.congr fun t _ ↦ by rw [real_inner_self_eq_norm_sq]).mono
      hW_sub).intervalIntegrable
  have hK_c1 : ContDiffOn ℝ 1 (fun r ↦ inner ℝ (A r) (curveVelocity I (F 0) r)) W := by
    have : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
      IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
    exact contMDiffOn_iff_contDiffOn.mp
      (ContMDiffOn.inner_bundle (IB := I) (F := E) (E := fun x : M ↦ TangentSpace I x)
        hA_on (hvel_on.of_le (by norm_num)))
  have hint_K' : IntervalIntegrable
      (deriv fun r ↦ inner ℝ (A r) (curveVelocity I (F 0) r)) volume a b :=
    ((hK_c1.continuousOn_deriv_of_isOpen hWo le_rfl).mono hW_sub).intervalIntegrable
  have hint_acc : IntervalIntegrable (fun t ↦ inner ℝ (A t) (acceleration cov (F 0) t))
      volume a b :=
    ((continuousOn_inner_sectionAlong hA_on.continuousOn hacc0_on.continuousOn).mono
      hW_sub).intervalIntegrable
  have hftc_K : (∫ t in a..b, deriv (fun r ↦ inner ℝ (A r) (curveVelocity I (F 0) r)) t) =
      inner ℝ (A b) (curveVelocity I (F 0) b) - inner ℝ (A a) (curveVelocity I (F 0) a) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t ht ↦ ((hK_c1.differentiableOn one_ne_zero t (hW_sub ht)).differentiableAt
        (hWo.mem_nhds (hW_sub ht))).hasDerivAt) hint_K'
  have hidx_eq : geodesicIndexForm I (F 0) V V a b =
      ∫ t in a..b, (‖alongCurve cov (F 0) V t‖ ^ 2 -
        inner ℝ (cov.curvatureTensor (F 0 t) (V t) (curveVelocity I (F 0) t)
          (curveVelocity I (F 0) t)) (V t)) := by
    rw [geodesicIndexForm_eq_integral_alongCurve hWo hW_sub (hV_on.of_le (by norm_num))
      (hV_on.of_le (by norm_num))]
    exact intervalIntegral.integral_congr fun t _ ↦ by rw [real_inner_self_eq_norm_sq]
  refine (hG₁d.congr_of_eventuallyEq hderiv_energy).congr_deriv ?_
  rw [intervalIntegral.integral_congr fun t ht ↦ hG₁_pt t (hW_sub ht),
    intervalIntegral.integral_sub (hint_idx.add hint_K') hint_acc,
    intervalIntegral.integral_add hint_idx hint_K', ← hidx_eq, hftc_K]
  ring

/-- Second variation of energy when the central curve `F 0` has vanishing unrestricted covariant
acceleration on `uIoo a b`. -/
theorem hasDerivAt_deriv_energy_of_acceleration_eq_zero {F : ℝ → ℝ → M} {a b : ℝ}
    (hF : ∀ t ∈ uIcc a b, ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I 3 (fun z : ℝ × ℝ ↦ F z.1 z.2) (0, t))
    (hacc : ∀ t ∈ uIoo a b, acceleration (leviCivitaConnection I M) (F 0) t = 0) :
    HasDerivAt (deriv (fun s ↦ energy I (F s) a b))
      (geodesicIndexForm I (F 0) (variationField I F) (variationField I F) a b +
        inner ℝ (acceleration (leviCivitaConnection I M) (fun s ↦ F s b) 0)
          (curveVelocity I (F 0) b) -
        inner ℝ (acceleration (leviCivitaConnection I M) (fun s ↦ F s a) 0)
          (curveVelocity I (F 0) a)) 0 := by
  refine (hasDerivAt_deriv_energy hF).congr_deriv ?_
  have hzero : (∫ t in a..b, inner ℝ (acceleration (leviCivitaConnection I M) (fun s ↦ F s t) 0)
      (acceleration (leviCivitaConnection I M) (F 0) t)) = 0 := by
    refine (intervalIntegral.integral_congr_uIoo (g := fun _ ↦ (0 : ℝ)) fun t ht ↦ ?_).trans
      intervalIntegral.integral_zero
    rw [hacc t ht, inner_zero_right]
  rw [hzero, sub_zero]

/-- **Second variation of energy along a geodesic**, with unrestricted endpoint velocities. -/
theorem hasDerivAt_deriv_energy_of_isGeodesicCurveOn {F : ℝ → ℝ → M} {a b : ℝ}
    (hF : ∀ t ∈ uIcc a b, ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I 3 (fun z : ℝ × ℝ ↦ F z.1 z.2) (0, t))
    (hγ : IsGeodesicCurveOn I (F 0) (uIoo a b)) :
    HasDerivAt (deriv (fun s ↦ energy I (F s) a b))
      (geodesicIndexForm I (F 0) (variationField I F) (variationField I F) a b +
        inner ℝ (acceleration (leviCivitaConnection I M) (fun s ↦ F s b) 0)
          (curveVelocity I (F 0) b) -
        inner ℝ (acceleration (leviCivitaConnection I M) (fun s ↦ F s a) 0)
          (curveVelocity I (F 0) a)) 0 :=
  hasDerivAt_deriv_energy_of_acceleration_eq_zero hF
    ((isGeodesicCurveOn_iff_of_isOpen isOpen_Ioo).mp hγ).2

/-- **Second variation of energy along a geodesic on `uIcc a b`**, written with within-interval
endpoint velocities `curveVelocityWithin I (F 0) (uIcc a b)`. -/
theorem hasDerivAt_deriv_energy_of_isGeodesicCurveOn_curveVelocityWithin {F : ℝ → ℝ → M} {a b : ℝ}
    (hF : ∀ t ∈ uIcc a b, ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I 3 (fun z : ℝ × ℝ ↦ F z.1 z.2) (0, t))
    (hγ : IsGeodesicCurveOn I (F 0) (uIcc a b)) :
    HasDerivAt (deriv (fun s ↦ energy I (F s) a b))
      (geodesicIndexForm I (F 0) (variationField I F) (variationField I F) a b +
        inner ℝ (acceleration (leviCivitaConnection I M) (fun s ↦ F s b) 0)
          (curveVelocityWithin I (F 0) (uIcc a b) b) -
        inner ℝ (acceleration (leviCivitaConnection I M) (fun s ↦ F s a) 0)
          (curveVelocityWithin I (F 0) (uIcc a b) a)) 0 := by
  have hγ_ioo : IsGeodesicCurveOn I (F 0) (uIoo a b) :=
    hγ.mono isOpen_Ioo.uniqueDiffOn uIoo_subset_uIcc_self
  refine (hasDerivAt_deriv_energy_of_isGeodesicCurveOn hF hγ_ioo).congr_deriv ?_
  have hvel : ∀ c ∈ uIcc a b,
      curveVelocity I (F 0) c = curveVelocityWithin I (F 0) (uIcc a b) c := fun c hc ↦ by
    have hdiff : MDifferentiableAt 𝓘(ℝ, ℝ) I (F 0) c :=
      ((hF c hc).comp c
        (contMDiff_iff_contDiff.mpr (contDiff_prodMk_right (n := 3) (0 : ℝ))).contMDiffAt)
        |>.mdifferentiableAt (by norm_num)
    rw [← curveVelocityWithin_univ,
      ← curveVelocityWithin_subset (subset_univ _) (hγ.uniqueDiffOn c hc)
        hdiff.mdifferentiableWithinAt]
  rw [hvel b right_mem_uIcc, hvel a left_mem_uIcc]

omit [T2Space M] in
private theorem acceleration_eq_zero_of_eventually_eq {γ : ℝ → M} {t : ℝ}
    (h : ∀ᶠ s in 𝓝 t, γ s = γ t) :
    acceleration (leviCivitaConnection I M) γ t = 0 := by
  have hvel : ∀ᶠ s in 𝓝 t,
      TotalSpace.mk' E (γ s) (curveVelocity I γ s) =
        TotalSpace.mk' E (γ t) (0 : TangentSpace I (γ t)) := by
    filter_upwards [interior_mem_nhds.mpr h] with s hs
    have hs_ev : γ =ᶠ[𝓝 s] fun _ ↦ γ t := mem_interior_iff_mem_nhds.mp hs
    have hlift : curveVelocityLiftWithin I γ univ s =
        curveVelocityLiftWithin I (fun _ ↦ γ t) univ s :=
      Filter.EventuallyEq.curveVelocityLiftWithin_eq (I := I)
        (by rwa [nhdsWithin_univ]) (mem_of_mem_nhds hs_ev)
    simpa only [curveVelocityLiftWithin_apply, curveVelocityWithin_univ, curveVelocity_const]
      using hlift
  obtain ⟨U, hU_sub, hUo, htU⟩ := _root_.mem_nhds_iff.mp hvel
  have htot := totalSpace_alongCurveWithin_eq_of_eqOn (leviCivitaConnection I M)
    (V₁ := curveVelocity I γ) (V₂ := fun _ : ℝ ↦ (0 : TangentSpace I (γ t)))
    (γ₂ := fun _ ↦ γ t) (s := U) (fun s hs ↦ hU_sub hs) htU
  rw [alongCurveWithin_of_mem_nhds _ _ _ (hUo.mem_nhds htU),
    alongCurveWithin_of_mem_nhds _ _ _ (hUo.mem_nhds htU),
    alongCurve_zero, ← acceleration_def] at htot
  exact TotalSpace.mk_inj.mp htot

omit [T2Space M] in
/-- For a fixed-endpoint variation on `[a, b]`, the transverse covariant acceleration at `a`
vanishes at `s = 0`. -/
theorem IsFixedEndpointVariation.acceleration_left_eq_zero {n : WithTop ℕ∞} {F : ℝ → ℝ → M}
    {a b : ℝ} (hF : IsFixedEndpointVariation I n F a b) :
    acceleration (leviCivitaConnection I M) (fun s ↦ F s a) 0 = 0 :=
  acceleration_eq_zero_of_eventually_eq hF.eventually_apply_left

omit [T2Space M] in
/-- For a fixed-endpoint variation on `[a, b]`, the transverse covariant acceleration at `b`
vanishes at `s = 0`. -/
theorem IsFixedEndpointVariation.acceleration_right_eq_zero {n : WithTop ℕ∞} {F : ℝ → ℝ → M}
    {a b : ℝ} (hF : IsFixedEndpointVariation I n F a b) :
    acceleration (leviCivitaConnection I M) (fun s ↦ F s b) 0 = 0 :=
  acceleration_eq_zero_of_eventually_eq hF.eventually_apply_right

/-- **Second variation of energy for transverse-geodesic variations.** If `F 0` is a geodesic on
`uIoo a b` and the endpoint transverse curves `s ↦ F s a` and `s ↦ F s b` have zero covariant
acceleration at `s = 0`, then `d²/ds²|_{s = 0} E_{a, b}(F_s) = I_{a, b}^γ(V, V)`. -/
theorem hasDerivAt_deriv_energy_of_transverse_acceleration_eq_zero {F : ℝ → ℝ → M} {a b : ℝ}
    (hF : ∀ t ∈ uIcc a b, ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I 3 (fun z : ℝ × ℝ ↦ F z.1 z.2) (0, t))
    (hγ : IsGeodesicCurveOn I (F 0) (uIoo a b))
    (ha : acceleration (leviCivitaConnection I M) (fun s ↦ F s a) 0 = 0)
    (hb : acceleration (leviCivitaConnection I M) (fun s ↦ F s b) 0 = 0) :
    HasDerivAt (deriv (fun s ↦ energy I (F s) a b))
      (geodesicIndexForm I (F 0) (variationField I F) (variationField I F) a b) 0 := by
  refine (hasDerivAt_deriv_energy_of_isGeodesicCurveOn hF hγ).congr_deriv ?_
  rw [ha, hb, inner_zero_left, inner_zero_left, add_zero, sub_zero]

/-- **Second variation of energy for fixed-endpoint variations.** If `F` is a `C³` fixed-endpoint
variation of a geodesic `F 0` on `uIoo a b`, then the second derivative at `s = 0` of
`s ↦ energy I (F s) a b` equals `geodesicIndexForm I (F 0) V V a b`. -/
theorem IsFixedEndpointVariation.hasDerivAt_deriv_energy {F : ℝ → ℝ → M} {a b : ℝ}
    (hF : IsFixedEndpointVariation I 3 F a b)
    (hγ : IsGeodesicCurveOn I (F 0) (uIoo a b)) :
    HasDerivAt (deriv (fun s ↦ energy I (F s) a b))
      (geodesicIndexForm I (F 0) (variationField I F) (variationField I F) a b) 0 :=
  hasDerivAt_deriv_energy_of_transverse_acceleration_eq_zero hF.contMDiffAt hγ
    hF.acceleration_left_eq_zero hF.acceleration_right_eq_zero

/-- **Second variation of energy for exponential variations** `F(s, t) = exp_{γ(t)}(s • V(t))` of a
geodesic `γ` on `uIoo a b` along a vector field `V` that is `C³` at every parameter of `uIcc a b`
(with no endpoint vanishing required). -/
theorem hasDerivAt_deriv_energy_exponentialVariation [I.Boundaryless]
    {γ : ℝ → M} {V : ∀ t, TangentSpace I (γ t)} {a b : ℝ}
    (hγ : IsGeodesicCurveOn I γ (uIoo a b))
    (hV : ∀ t ∈ uIcc a b,
      ContMDiffAt 𝓘(ℝ, ℝ) I.tangent 3 (fun r ↦ TotalSpace.mk' E (γ r) (V r)) t) :
    HasDerivAt (deriv (fun s ↦ energy I (exponentialVariation I γ V s) a b))
      (geodesicIndexForm I γ V V a b) 0 := by
  have hF : ∀ t ∈ uIcc a b,
      ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I 3
        (fun z : ℝ × ℝ ↦ exponentialVariation I γ V z.1 z.2) (0, t) :=
    fun t ht ↦ contMDiffAt_exponentialVariation_zero γ V (hV t ht)
  have hγ0 : IsGeodesicCurveOn I (exponentialVariation I γ V 0) (uIoo a b) := by
    rwa [exponentialVariation_zero]
  have hacc_zero : ∀ r : ℝ,
      acceleration (leviCivitaConnection I M) (fun s ↦ exponentialVariation I γ V s r) 0 = 0 := by
    intro r
    have hmax : (fun s ↦ exponentialVariation I γ V s r) = maximalGeodesic I M (γ r) (V r) :=
      funext fun s ↦ (exponentialVariation_apply γ V s r).trans
        (riemannianExp_smul (γ r) (V r) s)
    rw [hmax]
    exact acceleration_maximalGeodesic_eq_zero zero_mem_geodesicInterval
  have hmain := hasDerivAt_deriv_energy_of_transverse_acceleration_eq_zero hF hγ0
    (hacc_zero a) (hacc_zero b)
  refine hmain.congr_deriv ?_
  have htot : EqOn
      (fun t ↦ TotalSpace.mk' E (exponentialVariation I γ V 0 t)
        (variationField I (exponentialVariation I γ V) t))
      (fun t ↦ TotalSpace.mk' E (γ t) (V t)) (uIcc a b) := fun t _ ↦ by
    have h0 : exponentialVariation I γ V 0 t = γ t := congrFun (exponentialVariation_zero γ V) t
    exact TotalSpace.ext h0 (heq_of_eq (variationField_exponentialVariation γ V t))
  exact geodesicIndexForm_congr_totalSpace htot htot

private theorem exists_geodesic_section_extension_Icc [I.Boundaryless]
    {γ : ℝ → M} {V : ∀ t, TangentSpace I (γ t)} {a b : ℝ} (hab : a < b)
    (hγ : IsGeodesicCurveOn I γ (Icc a b))
    (hV : ContMDiffOn 𝓘(ℝ, ℝ) I.tangent ∞ (fun r ↦ TotalSpace.mk' E (γ r) (V r)) (Icc a b)) :
    ∃ (δ : ℝ → M) (W : ∀ t, TangentSpace I (δ t)),
      EqOn δ γ (Icc a b) ∧
      EqOn (fun t ↦ TotalSpace.mk' E (δ t) (W t))
        (fun t ↦ TotalSpace.mk' E (γ t) (V t)) (Icc a b) ∧
      IsGeodesicCurveOn I δ (uIoo a b) ∧
      (∀ t ∈ uIcc a b,
        ContMDiffAt 𝓘(ℝ, ℝ) I.tangent 3 (fun r ↦ TotalSpace.mk' E (δ r) (W r)) t) := by
  obtain ⟨c, hc, d, hd, δ, hδ, heq⟩ :=
    (hγ.mono isOpen_Ioo.uniqueDiffOn Ioo_subset_Icc_self)
      |>.exists_isGeodesicCurveOn_Ioo_of_continuousOn_Icc hab hγ.continuousOn
  have hsub : Icc a b ⊆ Ioo c d := fun t ht ↦ ⟨hc.trans_le ht.1, ht.2.trans_lt hd⟩
  let Vδ : ∀ t, TangentSpace I (δ t) := fun t ↦ tangentSpaceCast I (γ t) (δ t) (V t)
  have hVδ_tot : EqOn (fun t ↦ TotalSpace.mk' E (δ t) (Vδ t))
      (fun t ↦ TotalSpace.mk' E (γ t) (V t)) (Icc a b) := fun t ht ↦
    TotalSpace.ext (heq ht) (TauCeti.heq_tangentSpaceCast (heq ht).symm (V t))
  obtain ⟨α, β, hα, hβ, _, W, hW_eq, hW_smooth⟩ :=
    exists_contMDiffOn_openNhds_extension_Icc hab hsub hδ.contMDiffOn_infty (hV.congr hVδ_tot)
  have huIcc_sub : uIcc a b ⊆ Ioo α β := by
    rw [uIcc_of_le hab.le]; exact fun t ht ↦ ⟨hα.trans_le ht.1, ht.2.trans_lt hβ⟩
  refine ⟨δ, W, heq, fun t ht ↦ ?_, ?_, fun t ht ↦
      ((hW_smooth t (huIcc_sub ht)).contMDiffAt
        (isOpen_Ioo.mem_nhds (huIcc_sub ht))).of_le (by simp)⟩
  · change TotalSpace.mk' E (δ t) (W t) = TotalSpace.mk' E (γ t) (V t)
    rw [hW_eq t ht]; exact hVδ_tot ht
  · rw [uIoo_of_le hab.le]; exact hδ.mono isOpen_Ioo.uniqueDiffOn (Ioo_subset_Icc_self.trans hsub)

/-- **Second variation of energy for exponential variations on a closed interval `[a, b]`.** When
`γ` is a geodesic on `[a, b]` (`a ≤ b`) and `V` is smooth within `[a, b]` (without assuming anything
about `γ` or `V` outside `[a, b]`), the second derivative at `s = 0` of
`s ↦ energy I (exponentialVariation I γ V s) a b` equals `geodesicIndexForm I γ V V a b`. -/
theorem hasDerivAt_deriv_energy_exponentialVariation_Icc [I.Boundaryless]
    {γ : ℝ → M} {V : ∀ t, TangentSpace I (γ t)} {a b : ℝ} (hab : a ≤ b)
    (hγ : IsGeodesicCurveOn I γ (Icc a b))
    (hV : ContMDiffOn 𝓘(ℝ, ℝ) I.tangent ∞ (fun r ↦ TotalSpace.mk' E (γ r) (V r)) (Icc a b)) :
    HasDerivAt (deriv (fun s ↦ energy I (exponentialVariation I γ V s) a b))
      (geodesicIndexForm I γ V V a b) 0 := by
  rcases hab.eq_or_lt with rfl | hab_lt
  · simp [energy_self, geodesicIndexForm_same, hasDerivAt_const]
  · obtain ⟨δ, W, _, htot, hδ_uIoo, hW_at⟩ := exists_geodesic_section_extension_Icc hab_lt hγ hV
    have henergy_eq : ∀ s, energy I (exponentialVariation I γ V s) a b =
        energy I (exponentialVariation I δ W s) a b := fun s ↦ energy_congr fun t ht ↦ by
      have hsmul := congrArg (fun z : TangentBundle I M ↦ TotalSpace.mk' E z.proj (s • z.snd))
        (htot (Ioo_subset_Icc_self (uIoo_of_le hab ▸ ht)))
      simpa only [exponentialVariation_apply] using
        (congrArg (fun z : TangentBundle I M ↦ riemannianExp I M z.proj z.snd) hsmul).symm
    have htot_uIcc : EqOn (fun t ↦ TotalSpace.mk' E (δ t) (W t))
        (fun t ↦ TotalSpace.mk' E (γ t) (V t)) (uIcc a b) := uIcc_of_le hab ▸ htot
    simp_rw [henergy_eq]
    exact (hasDerivAt_deriv_energy_exponentialVariation hδ_uIoo hW_at).congr_deriv
      (geodesicIndexForm_congr_totalSpace htot_uIcc htot_uIcc)


end SecondVariation

/-! ### 3. Index-form nonnegativity along minimizing geodesics -/

section MinimizingGeodesic

/-- **Minimizing geodesics locally minimize energy among `C²` fixed-endpoint variations.** If `F` is
a `C²` fixed-endpoint variation of a geodesic `F 0` on `[a, b]` (`a ≤ b`) and `F 0` realizes the
extended Riemannian distance `edist (F 0 a) (F 0 b)`, then `s ↦ energy I (F s) a b` has a local
minimum at `s = 0`. -/
theorem isLocalMin_energy_of_pathELength_eq_edist
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [PseudoEMetricSpace M] [ChartedSpace H M] [IsManifold I 2 M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
    [IsRiemannianManifold I M]
    {F : ℝ → ℝ → M} {a b : ℝ} (hab : a ≤ b)
    (hF : IsFixedEndpointVariation I 2 F a b)
    (hγ : IsGeodesicCurveOn I (F 0) (Icc a b))
    (hmin : pathELength I (F 0) a b = edist (F 0 a) (F 0 b)) :
    IsLocalMin (fun s ↦ energy I (F s) a b) 0 := by
  have := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
    (IB := I) (n := 1) (F := E) (V := fun x : M ↦ TangentSpace I x)
  rcases hab.eq_or_lt with rfl | hab_lt
  · simp [IsLocalMin, IsMinFilter]
  · obtain ⟨U, V, hUo, hVo, h0U, hV_sub, hfUV⟩ :=
      TauCeti.exists_isOpen_prod_contMDiffOn isCompact_uIcc (n := (2 : ℕ∞ω)) (by simp)
        hF.contMDiffAt
    filter_upwards [hUo.mem_nhds h0U, hF.eventually_apply_left, hF.eventually_apply_right]
      with s hs hsa hsb
    have hV_Icc : Icc a b ⊆ V := by rwa [← uIcc_of_le hab]
    have hFs_C1 : ContMDiffOn 𝓘(ℝ, ℝ) I 1 (F s) V :=
      (hfUV.of_le (by norm_num)).comp
        (contMDiff_iff_contDiff.mpr (contDiff_prodMk_right s)).contMDiffOn
        (fun t ht ↦ ⟨hs, ht⟩)
    set C := ‖curveVelocityWithin I (F 0) (Icc a b) a‖
    have hC_nn : 0 ≤ C := norm_nonneg _
    have hba_pos : 0 < b - a := sub_pos.mpr hab_lt
    have hlen0 : pathELength I (F 0) a b = ENNReal.ofReal (C * (b - a)) := by
      rw [hγ.pathELength_eq isPreconnected_Icc ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ ⟨le_rfl, hab⟩,
        ← ofReal_norm, ← ENNReal.ofReal_mul hC_nn]
    have henergy0 : 2 * (b - a) * energy I (F 0) a b = (C * (b - a)) ^ 2 := by
      rw [hγ.energy_eq (by rw [uIcc_of_le hab])]
      ring
    have hle_len : ENNReal.ofReal (C * (b - a)) ≤
        ENNReal.ofReal √(2 * (b - a) * energy I (F s) a b) := by
      calc ENNReal.ofReal (C * (b - a))
          = edist (F 0 a) (F 0 b) := hlen0.symm.trans hmin
        _ = edist (F s a) (F s b) := by rw [hsa, hsb]
        _ ≤ pathELength I (F s) a b :=
            IsRiemannianManifold.edist_le_pathELength (hFs_C1.mono hV_Icc) hab
        _ ≤ ENNReal.ofReal √(2 * (b - a) * energy I (F s) a b) :=
            hFs_C1.pathELength_le_ofReal_sqrt_energy hV_Icc
    have hle_real : C * (b - a) ≤ √(2 * (b - a) * energy I (F s) a b) :=
      (ENNReal.ofReal_le_ofReal_iff (Real.sqrt_nonneg _)).mp hle_len
    have h2E_nn : 0 ≤ 2 * (b - a) * energy I (F s) a b :=
      mul_nonneg (by positivity) (energy_nonneg (F s) hab)
    have hsq : (C * (b - a)) ^ 2 ≤ 2 * (b - a) * energy I (F s) a b := by
      have h1 := pow_le_pow_left₀ (mul_nonneg hC_nn hba_pos.le) hle_real 2
      rwa [Real.sq_sqrt h2E_nn] at h1
    rw [← henergy0] at hsq
    exact le_of_mul_le_mul_left hsq (by positivity)

/-- **Nonnegativity of the geodesic index form along an `edist`-minimizing geodesic.** On a
boundaryless smooth Riemannian manifold `[EMetricSpace M] [IsRiemannianManifold I M]`, if `γ` is a
geodesic on `[a, b]` (`a ≤ b`) realizing `pathELength I γ a b = edist (γ a) (γ b)`, then
`0 ≤ geodesicIndexForm I γ V V a b` for every smooth vector field `V` along `γ` on `[a, b]` with
`V a = 0` and `V b = 0`. -/
theorem geodesicIndexForm_nonneg_of_pathELength_eq_edist
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [EMetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    [IsRiemannianManifold I M]
    {γ : ℝ → M} {V : ∀ t, TangentSpace I (γ t)} {a b : ℝ} (hab : a ≤ b)
    (hγ : IsGeodesicCurveOn I γ (Icc a b))
    (hmin : pathELength I γ a b = edist (γ a) (γ b))
    (hV : ContMDiffOn 𝓘(ℝ, ℝ) I.tangent ∞ (fun t ↦ TotalSpace.mk' E (γ t) (V t)) (Icc a b))
    (hVa : V a = 0) (hVb : V b = 0) :
    0 ≤ geodesicIndexForm I γ V V a b := by
  rcases hab.eq_or_lt with rfl | hab_lt
  · simp
  · obtain ⟨δ, W, heq, htot, hδ_uIoo, hW_at⟩ := exists_geodesic_section_extension_Icc hab_lt hγ hV
    have hWa : W a = 0 := TotalSpace.mk_inj.mp ((htot ⟨le_rfl, hab⟩).trans (by
      change TotalSpace.mk' E (γ a) (V a) = TotalSpace.mk' E (δ a) 0
      rw [hVa, heq ⟨le_rfl, hab⟩]))
    have hWb : W b = 0 := TotalSpace.mk_inj.mp ((htot ⟨hab, le_rfl⟩).trans (by
      change TotalSpace.mk' E (γ b) (V b) = TotalSpace.mk' E (δ b) 0
      rw [hVb, heq ⟨hab, le_rfl⟩]))
    let F := exponentialVariation I δ W
    have hF_c3 : ∀ t ∈ uIcc a b, ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I 3 (fun z : ℝ × ℝ ↦ F z.1 z.2) (0, t) :=
      fun t ht ↦ contMDiffAt_exponentialVariation_zero δ W (hW_at t ht)
    have hF_fixed : IsFixedEndpointVariation I 2 F a b :=
      { contMDiffAt := fun t ht ↦ (hF_c3 t ht).of_le (by norm_num)
        eventually_apply_left := Eventually.of_forall fun s ↦ by simp [F, hWa]
        eventually_apply_right := Eventually.of_forall fun s ↦ by simp [F, hWb] }
    have hδ_icc : IsGeodesicCurveOn I (F 0) (Icc a b) := by
      dsimp only [F]; rw [exponentialVariation_zero]; exact hγ.congr heq
    have hmin_δ : pathELength I (F 0) a b = edist (F 0 a) (F 0 b) := by
      dsimp only [F]; rw [exponentialVariation_zero, heq ⟨le_rfl, hab⟩, heq ⟨hab, le_rfl⟩, ← hmin]
      exact pathELength_congr (I := I) heq
    have hloc_min := isLocalMin_energy_of_pathELength_eq_edist hab hF_fixed hδ_icc hmin_δ
    have hcont0 : ContinuousAt (fun s ↦ energy I (F s) a b) 0 :=
      (hasDerivAt_energy fun t ht ↦ (hF_c3 t ht).of_le (by norm_num)).continuousAt
    have h2nd_W := hasDerivAt_deriv_energy_exponentialVariation hδ_uIoo hW_at
    have htot_uIcc : EqOn (fun t ↦ TotalSpace.mk' E (δ t) (W t))
        (fun t ↦ TotalSpace.mk' E (γ t) (V t)) (uIcc a b) := uIcc_of_le hab ▸ htot
    have hnn := TauCeti.deriv_deriv_nonneg_of_isLocalMin hcont0 hloc_min
    rwa [h2nd_W.deriv, geodesicIndexForm_congr_totalSpace htot_uIcc htot_uIcc] at hnn

/-- **Nonnegativity of the geodesic index form along a `dist`-minimizing geodesic.** Metric-space
specialization of `geodesicIndexForm_nonneg_of_pathELength_eq_edist` when
`pathELength I γ a b = ENNReal.ofReal (dist (γ a) (γ b))`. -/
theorem geodesicIndexForm_nonneg_of_pathELength_eq_ofReal_dist
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    [IsRiemannianManifold I M]
    {γ : ℝ → M} {V : ∀ t, TangentSpace I (γ t)} {a b : ℝ} (hab : a ≤ b)
    (hγ : IsGeodesicCurveOn I γ (Icc a b))
    (hmin : pathELength I γ a b = ENNReal.ofReal (dist (γ a) (γ b)))
    (hV : ContMDiffOn 𝓘(ℝ, ℝ) I.tangent ∞ (fun t ↦ TotalSpace.mk' E (γ t) (V t)) (Icc a b))
    (hVa : V a = 0) (hVb : V b = 0) :
    0 ≤ geodesicIndexForm I γ V V a b :=
  geodesicIndexForm_nonneg_of_pathELength_eq_edist hab hγ (hmin.trans (edist_dist _ _).symm)
    hV hVa hVb

end MinimizingGeodesic

end TauCeti.Manifold

end

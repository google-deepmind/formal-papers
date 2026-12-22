module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Topology.Covering.Basic
public import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Conformal
public import TauCeti.Geometry.Manifold.Riemannian.Distance
public import TauCeti.Geometry.Manifold.Riemannian.Isometry.Local
public import TauCeti.Topology.Homotopy.Covering

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import TauCeti.Geometry.Manifold.IntegralCurve.Maximal
import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.Riemannian.ArcLength
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Completeness
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Escape
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.HopfRinow
import TauCeti.Geometry.Manifold.Topology
import TauCeti.Topology.SeparatedMap

/-!
# Conformal Metric Completeness and the Kobayashi–Nomizu Covering Map Theorem

This module proves two classical completeness and global-invertibility theorems in Riemannian
geometry:

1. **Conformal metric completeness** (Aviles–McOwen 1988; Alías–Cánovas–Rigoli 2019): on a
   complete, preconnected, boundaryless smooth Riemannian manifold `(M, g)`, a conformally rescaled
   metric `f g` is complete whenever `√f` is bounded below either by a positive constant or,
   outside a ball around `o`, by `C / (dist o p * log (dist o p))`. We deduce the Yamabe-exponent
   completeness criterion (`n ≠ 2`) and prove sharpness on `ℝ` via `(√(t² + 1))⁻¹` (complete) versus
   `(t² + 1)⁻¹` (incomplete).
2. **The Kobayashi–Nomizu covering map theorem** (Kobayashi–Nomizu, Vol. II, Ch. VIII, Lemma 8.1):
   a smooth norm-expanding map `f : M → N` (`‖v‖ ≤ ‖df_p v‖`) from a complete boundaryless smooth
   Riemannian manifold `M` into an equidimensional Hausdorff boundaryless smooth Riemannian
   manifold `N` is a local diffeomorphism, lifts every `C¹` curve uniquely, is a covering map, is
   surjective when `M` is nonempty and `N` is preconnected, and forces `N` to be complete. When `M`
   is connected and `N` is simply connected, `f` upgrades to a global diffeomorphism, yielding
   global Riemannian isometry and global conformal diffeomorphism corollaries.

## Main declarations

* `RiemannianGeometry.withMetricMetricSpace`,
  `RiemannianGeometry.pathELength_toWithMetric_rescale`,
  `RiemannianGeometry.mul_pathELength_le_pathELength_toWithMetric_rescale`
* `RiemannianGeometry.completeSpace_withMetric_rescale_of_le_sqrt`,
  `RiemannianGeometry.completeSpace_withMetric_rescale_sq_of_le`
* `RiemannianGeometry.completeSpace_withMetric_rescale_of_inv_mul_log_le_sqrt`,
  `RiemannianGeometry.completeSpace_withMetric_rescale_sq_of_inv_mul_log_le`,
  `RiemannianGeometry.completeSpace_withMetric_rescale_yamabe_of_inv_mul_log_le`
* `RiemannianGeometry.completeSpace_withMetric_real_inv_sqrt_sq_add_one`,
  `RiemannianGeometry.not_completeSpace_withMetric_real_inv_sq_add_one`
* `RiemannianGeometry.isLocalDiffeomorph_of_norm_le_norm_mfderiv`,
  `RiemannianGeometry.existsUnique_lift_of_norm_le_norm_mfderiv`,
  `RiemannianGeometry.isCoveringMap_of_norm_le_norm_mfderiv`,
  `RiemannianGeometry.surjective_of_norm_le_norm_mfderiv`,
  `RiemannianGeometry.completeSpace_of_norm_le_norm_mfderiv`
* `RiemannianGeometry.diffeomorph_of_norm_le_norm_mfderiv`,
  `RiemannianGeometry.riemannianIsometry_of_isLocalRiemannianIsometry`,
  `RiemannianGeometry.conformalDiffeomorph_of_pullback_eq_sq`,
  `RiemannianGeometry.conformalDiffeomorph_of_pullback_eq_sq_of_le`,
  `RiemannianGeometry.completeSpace_of_pullback_eq_sq`,
  `RiemannianGeometry.completeSpace_of_pullback_eq_sq_of_le`

## References

* Luis J. Alias, Josue Melendez, Matias Navarro, Didier A. Solis, *Codimension two spacelike
  submanifolds into null hypersurfaces of generalized Robertson-Walker spacetimes*,
  arXiv:2508.13852 (2025) (source licensed under CC BY 4.0).
-/

public section

open Bundle Filter Manifold MeasureTheory Metric Set Topology TauCeti
open scoped ContDiff ENNReal Manifold NNReal Topology

noncomputable section

namespace RiemannianGeometry

/-! ### Part 1: Conformal Metric Completeness -/

private lemma div_mul_log_le_self_of_exp_one_le {c r : ℝ} (hc : 0 < c) (hr : Real.exp 1 ≤ r) :
    c / (r * Real.log r) ≤ c := by
  have h1 : (1 : ℝ) < Real.exp 1 := Real.one_lt_exp_iff.mpr one_pos
  have hlog : 1 ≤ Real.log r :=
    (Real.log_exp 1).symm.le.trans (Real.log_le_log (Real.exp_pos 1) hr)
  exact div_le_self hc.le (by nlinarith)

section ConformalLength

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

private lemma enorm_curveVelocity_toWithMetric_rescale
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hf_pos : ∀ x, 0 < f x) (γ : ℝ → M) (t : ℝ) :
    let g := ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle
      (IB := I) (n := ∞) (F := E) (V := fun x : M ↦ TangentSpace I x)
    let g_conf := g.rescale f hf hf_pos
    ‖mfderiv 𝓘(ℝ, ℝ) I (WithMetric.toWithMetric g_conf ∘ γ) t (1 : TangentSpace 𝓘(ℝ, ℝ) t)‖ₑ =
      ENNReal.ofReal (Real.sqrt (f (γ t))) *
        ‖mfderiv 𝓘(ℝ, ℝ) I γ t (1 : TangentSpace 𝓘(ℝ, ℝ) t)‖ₑ := by
  intro g g_conf
  rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
  congr 1
  by_cases hγ : MDifferentiableAt 𝓘(ℝ, ℝ) I γ t
  · set v : TangentSpace I (WithMetric.toWithMetric g_conf (γ t)) :=
      mfderiv 𝓘(ℝ, ℝ) I (WithMetric.toWithMetric g_conf ∘ γ) t (1 : TangentSpace 𝓘(ℝ, ℝ) t)
    have hv_eq : mfderiv I I WithMetric.ofWithMetric (WithMetric.toWithMetric g_conf (γ t)) v =
        mfderiv 𝓘(ℝ, ℝ) I γ t (1 : TangentSpace 𝓘(ℝ, ℝ) t) := by
      have hcomp := mfderiv_comp_apply t
        (WithMetric.hasMFDerivAt_toWithMetric (g := g_conf) (γ t)).mdifferentiableAt hγ
        (1 : TangentSpace 𝓘(ℝ, ℝ) t)
      simpa only [v, hcomp] using
        WithMetric.mfderiv_ofWithMetric_mfderiv_toWithMetric (g := g_conf) (γ t)
          (mfderiv 𝓘(ℝ, ℝ) I γ t (1 : TangentSpace 𝓘(ℝ, ℝ) t))
    rw [norm_eq_sqrt_real_inner, WithMetric.inner_rescale (g := g) (hf := hf) (hf_pos := hf_pos),
      WithMetric.ofWithMetric_toWithMetric, hv_eq,
      ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle_inner]
    change Real.sqrt (f (γ t) * inner ℝ (mfderiv 𝓘(ℝ, ℝ) I γ t 1) (mfderiv 𝓘(ℝ, ℝ) I γ t 1)) = _
    rw [Real.sqrt_mul (hf_pos (γ t)).le, ← norm_eq_sqrt_real_inner]
  · have hcomp : ¬ MDifferentiableAt 𝓘(ℝ, ℝ) I (WithMetric.toWithMetric g_conf ∘ γ) t := by
      intro hc
      have hid : WithMetric.ofWithMetric ∘ (WithMetric.toWithMetric g_conf ∘ γ) = γ :=
        funext fun s ↦ WithMetric.ofWithMetric_toWithMetric (g := g_conf) (γ s)
      exact hγ <| hid ▸ (WithMetric.hasMFDerivAt_ofWithMetric
        (g := g_conf) (WithMetric.toWithMetric g_conf (γ t))).mdifferentiableAt.comp t hc
    rw [mfderiv_zero_of_not_mdifferentiableAt hγ, mfderiv_zero_of_not_mdifferentiableAt hcomp]
    simp only [zero_apply, norm_zero, mul_zero]

/-- The Riemannian path length of a curve read in `WithMetric (g.rescale f hf hf_pos)` equals the
integral of `√(f (γ t))` times its speed in `M`. -/
theorem pathELength_toWithMetric_rescale
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hf_pos : ∀ x, 0 < f x) (γ : ℝ → M) (a b : ℝ) :
    let g := ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle
      (IB := I) (n := ∞) (F := E) (V := fun x : M ↦ TangentSpace I x)
    let g_conf := g.rescale f hf hf_pos
    Manifold.pathELength I (WithMetric.toWithMetric g_conf ∘ γ) a b =
      ∫⁻ t in Icc a b,
        ENNReal.ofReal (Real.sqrt (f (γ t))) *
          ‖mfderiv 𝓘(ℝ, ℝ) I γ t (1 : TangentSpace 𝓘(ℝ, ℝ) t)‖ₑ := by
  intro g g_conf
  rw [Manifold.pathELength_eq_lintegral_mfderiv_Icc]
  exact setLIntegral_congr_fun measurableSet_Icc fun t _ ↦
    enorm_curveVelocity_toWithMetric_rescale hf hf_pos γ t

/-- If `√(f (γ t)) ≥ c` along `(a, b)`, then the length of `γ` for the rescaled metric `f g` is at
least `c` times its length for `g`. -/
theorem mul_pathELength_le_pathELength_toWithMetric_rescale
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hf_pos : ∀ x, 0 < f x)
    {γ : ℝ → M} {a b c : ℝ} (hc : ∀ t ∈ Ioo a b, c ≤ Real.sqrt (f (γ t))) :
    let g := ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle
      (IB := I) (n := ∞) (F := E) (V := fun x : M ↦ TangentSpace I x)
    let g_conf := g.rescale f hf hf_pos
    ENNReal.ofReal c * Manifold.pathELength I γ a b ≤
      Manifold.pathELength I (WithMetric.toWithMetric g_conf ∘ γ) a b := by
  intro g g_conf
  rw [Manifold.pathELength_eq_lintegral_mfderiv_Ioo, pathELength_toWithMetric_rescale hf hf_pos,
    ← restrict_Ioo_eq_restrict_Icc, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact setLIntegral_mono' measurableSet_Ioo fun t ht ↦
    mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (hc t ht)) zero_le

end ConformalLength

/-- The intrinsic Riemannian metric space structure on `WithMetric g` induced by a smooth
Riemannian metric `g` on a preconnected, regular smooth manifold `M`. -/
@[expose, reducible] def withMetricMetricSpace
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [T3Space M] [PreconnectedSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M]
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)) :
    MetricSpace (WithMetric g) :=
  let _ : T3Space (WithMetric g) := (WithMetric.homeomorph g).symm.t3Space
  let _ : PreconnectedSpace (WithMetric g) :=
    ⟨(WithMetric.homeomorph g).symm.surjective.range_eq ▸
      isPreconnected_range (WithMetric.homeomorph g).symm.continuous⟩
  MetricSpace.ofRiemannianMetric I (WithMetric g)

section ConformalCompleteness

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M]

/-- Given a continuous function `h` on `[0, T]` with `h 0 = 0 < a < b ≤ h T`, extracts a
subinterval `[v, u] ⊆ [0, T]` with `h v = a`, `h u = b`, and `a ≤ h t ≤ b` on `[v, u]`. -/
private lemma exists_crossing_subinterval {h : ℝ → ℝ} {T a b : ℝ}
    (hT : 0 ≤ T) (hcont : ContinuousOn h (Icc 0 T)) (h0 : h 0 = 0)
    (ha : 0 < a) (hab : a < b) (hbT : b ≤ h T) :
    ∃ v u : ℝ, 0 ≤ v ∧ v ≤ u ∧ u ≤ T ∧ h v = a ∧ h u = b ∧
      ∀ t ∈ Icc v u, a ≤ h t ∧ h t ≤ b := by
  let Su : Set ℝ := Icc 0 T ∩ h ⁻¹' Ici b
  have hSu_cl : IsClosed Su := hcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  have hSu_bdd : BddBelow Su := ⟨0, fun _ ht ↦ ht.1.1⟩
  let u := sInf Su
  have hu_mem : u ∈ Su := hSu_cl.csInf_mem ⟨T, ⟨hT, le_rfl⟩, hbT⟩ hSu_bdd
  have hu0 : 0 < u := lt_of_le_of_ne hu_mem.1.1 fun h0u ↦ by
    have : b ≤ h 0 := h0u ▸ hu_mem.2; linarith
  have hu_lt : ∀ t ∈ Ico 0 u, h t < b := fun t ht ↦ by
    by_contra hge; push Not at hge
    exact not_le_of_gt ht.2 (csInf_le hSu_bdd ⟨⟨ht.1, ht.2.le.trans hu_mem.1.2⟩, hge⟩)
  have hhu : h u = b := le_antisymm (by
    by_contra hgt; push Not at hgt
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.mp
      ((hcont u hu_mem.1).preimage_mem_nhdsWithin (isOpen_Ioi.mem_nhds hgt))
    let t := max 0 (u - δ / 2)
    have ht_lt : t < u := max_lt hu0 (by linarith)
    have ht_mem : t ∈ Metric.ball u δ ∩ Icc 0 T := ⟨by
      rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (sub_neg.mpr ht_lt)]
      linarith [le_max_right (0 : ℝ) (u - δ / 2)], ⟨le_max_left _ _, ht_lt.le.trans hu_mem.1.2⟩⟩
    exact not_lt_of_ge (hu_lt t ⟨le_max_left _ _, ht_lt⟩).le (hball ht_mem)) hu_mem.2
  let Sv : Set ℝ := Icc 0 u ∩ h ⁻¹' Iic a
  have hcont_u : ContinuousOn h (Icc 0 u) := hcont.mono (Icc_subset_Icc_right hu_mem.1.2)
  have hSv_cl : IsClosed Sv := hcont_u.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  have hSv_bdd : BddAbove Sv := ⟨u, fun _ ht ↦ ht.1.2⟩
  let v := sSup Sv
  have hv_mem : v ∈ Sv := hSv_cl.csSup_mem ⟨0, ⟨le_rfl, hu0.le⟩, by simp [h0, ha.le]⟩ hSv_bdd
  have hvu : v < u := lt_of_le_of_ne hv_mem.1.2 fun hveq ↦ by
    have : h u ≤ a := hveq ▸ hv_mem.2; linarith
  have hv_gt : ∀ t ∈ Ioc v u, a < h t := fun t ht ↦ by
    by_contra hle; push Not at hle
    exact not_le_of_gt ht.1 (le_csSup hSv_bdd ⟨⟨hv_mem.1.1.trans ht.1.le, ht.2⟩, hle⟩)
  have hhv : h v = a := le_antisymm hv_mem.2 (by
    by_contra hlt; push Not at hlt
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.mp
      ((hcont_u v hv_mem.1).preimage_mem_nhdsWithin (isOpen_Iio.mem_nhds hlt))
    let t := min u (v + δ / 2)
    have ht_gt : v < t := lt_min hvu (by linarith)
    have ht_mem : t ∈ Metric.ball v δ ∩ Icc 0 u := ⟨by
      rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr ht_gt)]
      linarith [min_le_right u (v + δ / 2)], ⟨hv_mem.1.1.trans ht_gt.le, min_le_left _ _⟩⟩
    exact not_lt_of_ge (hv_gt t ⟨ht_gt, min_le_left _ _⟩).le (hball ht_mem))
  refine ⟨v, u, hv_mem.1.1, hvu.le, hu_mem.1.2, hhv, hhu, fun t ht ↦ ⟨?_, ?_⟩⟩
  · rcases eq_or_lt_of_le ht.1 with rfl | hvt
    · exact hhv.ge
    · exact (hv_gt t ⟨hvt, ht.2⟩).le
  · rcases eq_or_lt_of_le ht.2 with rfl | htu
    · exact hhu.le
    · exact (hu_lt t ⟨hv_mem.1.1.trans ht.1, htu⟩).le

omit [I.Boundaryless] in
/-- Inductive geometric-annuli lower bound on conformal path length for a `C¹` curve starting at
`o`. -/
private lemma sum_inv_log_le_pathELength_rescale
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hf_pos : ∀ x, 0 < f x)
    {o : M} {C R₀ : ℝ} (hC : 0 < C) (hR₀ : 1 < R₀)
    (hbound : ∀ p : M, R₀ ≤ dist o p → C / (dist o p * Real.log (dist o p)) ≤ Real.sqrt (f p))
    {γ : ℝ → M} (hγ : CMDiff[Icc 0 1] 1 γ) (hγ0 : γ 0 = o) (m : ℕ) :
    let g := ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle
      (IB := I) (n := ∞) (F := E) (V := fun x : M ↦ TangentSpace I x)
    let g_conf := g.rescale f hf hf_pos
    ∀ T ∈ Icc (0 : ℝ) 1, R₀ * (2 : ℝ) ^ m ≤ dist o (γ T) →
      ENNReal.ofReal (∑ j ∈ Finset.range m, C / (2 * Real.log (R₀ * (2 : ℝ) ^ (j + 1)))) ≤
        Manifold.pathELength I (WithMetric.toWithMetric g_conf ∘ γ) 0 T := by
  intro g g_conf
  induction m with
  | zero => intro T _ _; simp
  | succ m ih =>
    intro T hT hdistT
    let h : ℝ → ℝ := fun t ↦ dist o (γ t)
    have hcont : ContinuousOn h (Icc 0 T) :=
      ((continuous_const.dist continuous_id).comp_continuousOn hγ.continuousOn).mono
        (Icc_subset_Icc_right hT.2)
    let a := R₀ * (2 : ℝ) ^ m
    let b := R₀ * (2 : ℝ) ^ (m + 1)
    have ha_ge : R₀ ≤ a := by
      have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ m := one_le_pow₀ (by norm_num)
      dsimp only [a]; nlinarith
    have ha_pos : 0 < a := by linarith
    have hab : a < b := by dsimp only [a, b]; rw [pow_succ]; nlinarith
    obtain ⟨v, u, hv0, hvu, huT, hhv, hhu, hvu_bounds⟩ :=
      exists_crossing_subinterval hT.1 hcont (by simp [h, hγ0]) ha_pos hab hdistT
    have hprev := ih v ⟨hv0, hvu.trans (huT.trans hT.2)⟩ hhv.ge
    have hlog_b_pos : 0 < Real.log b := Real.log_pos (by linarith)
    have hb_pos : 0 < b := by linarith
    have h_step : ENNReal.ofReal (C / (2 * Real.log b)) ≤
        Manifold.pathELength I (WithMetric.toWithMetric g_conf ∘ γ) v u := by
      have hmin : ∀ t ∈ Ioo v u, C / (b * Real.log b) ≤ Real.sqrt (f (γ t)) := fun t ht ↦ by
        have ht_bd := hvu_bounds t ⟨ht.1.le, ht.2.le⟩
        have hht_pos : 0 < h t := by linarith
        have hlog_pos : 0 < Real.log (h t) := Real.log_pos (by linarith)
        have hmul_le : h t * Real.log (h t) ≤ b * Real.log b :=
          mul_le_mul ht_bd.2 (Real.log_le_log hht_pos ht_bd.2) hlog_pos.le hb_pos.le
        exact (div_le_div_of_nonneg_left hC.le (mul_pos hht_pos hlog_pos) hmul_le).trans
          (hbound (γ t) (ha_ge.trans ht_bd.1))
      have hed_le : ENNReal.ofReal (b - a) ≤ Manifold.pathELength I γ v u := by
        have htri : b - a ≤ dist (γ v) (γ u) := by
          dsimp only [h] at hhv hhu; linarith [dist_triangle o (γ v) (γ u)]
        calc ENNReal.ofReal (b - a) ≤ edist (γ v) (γ u) := by
              rw [edist_dist]; exact ENNReal.ofReal_le_ofReal htri
          _ ≤ Manifold.pathELength I γ v u :=
              IsRiemannianManifold.edist_le_pathELength
                (hγ.mono (Icc_subset_Icc hv0 (huT.trans hT.2))) hvu
      have hprod_eq : C / (b * Real.log b) * (b - a) = C / (2 * Real.log b) := by
        have hba : b - a = b / 2 := by dsimp only [a, b]; rw [pow_succ]; ring
        rw [hba]; have := hb_pos.ne'; have := hlog_b_pos.ne'; field_simp
      calc ENNReal.ofReal (C / (2 * Real.log b))
          = ENNReal.ofReal (C / (b * Real.log b)) * ENNReal.ofReal (b - a) := by
            rw [← ENNReal.ofReal_mul (by positivity), hprod_eq]
        _ ≤ ENNReal.ofReal (C / (b * Real.log b)) * Manifold.pathELength I γ v u :=
            mul_le_mul_of_nonneg_left hed_le zero_le
        _ ≤ Manifold.pathELength I (WithMetric.toWithMetric g_conf ∘ γ) v u :=
            mul_pathELength_le_pathELength_toWithMetric_rescale hf hf_pos hmin
    have hsum_nonneg :
        0 ≤ ∑ j ∈ Finset.range m, C / (2 * Real.log (R₀ * (2 : ℝ) ^ (j + 1))) :=
      Finset.sum_nonneg fun j _ ↦ by
        have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (j + 1) := one_le_pow₀ (by norm_num)
        exact div_nonneg hC.le (mul_nonneg (by norm_num) (Real.log_pos (by nlinarith)).le)
    calc ENNReal.ofReal (∑ j ∈ Finset.range (m + 1),
            C / (2 * Real.log (R₀ * (2 : ℝ) ^ (j + 1))))
        = ENNReal.ofReal (∑ j ∈ Finset.range m,
            C / (2 * Real.log (R₀ * (2 : ℝ) ^ (j + 1)))) +
          ENNReal.ofReal (C / (2 * Real.log b)) := by
          rw [Finset.sum_range_succ, ENNReal.ofReal_add hsum_nonneg (by positivity)]
      _ ≤ Manifold.pathELength I (WithMetric.toWithMetric g_conf ∘ γ) 0 v +
          Manifold.pathELength I (WithMetric.toWithMetric g_conf ∘ γ) v u :=
          add_le_add hprev h_step
      _ = Manifold.pathELength I (WithMetric.toWithMetric g_conf ∘ γ) 0 u :=
          Manifold.pathELength_add hv0 hvu
      _ ≤ Manifold.pathELength I (WithMetric.toWithMetric g_conf ∘ γ) 0 T :=
          Manifold.pathELength_mono le_rfl huT

/-- Divergence of the logarithmic harmonic series arising from geometric annuli. -/
private lemma tendsto_sum_inv_two_mul_log_atTop {C R₀ : ℝ} (hC : 0 < C) (hR₀ : 1 < R₀) :
    Tendsto (fun m : ℕ ↦
      ∑ j ∈ Finset.range m, C / (2 * Real.log (R₀ * (2 : ℝ) ^ (j + 1)))) atTop atTop := by
  have hlogR : 0 < Real.log R₀ := Real.log_pos hR₀
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let A := Real.log R₀ + Real.log 2
  have hA : 0 < A := by positivity
  refine tendsto_atTop_mono (fun m ↦ ?_)
    (Real.tendsto_sum_range_one_div_nat_succ_atTop.const_mul_atTop (show 0 < C / (2 * A) by
      positivity))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  have hj1 : (1 : ℝ) ≤ (j : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) j]
  have hlog_eq : Real.log (R₀ * (2 : ℝ) ^ (j + 1)) =
      Real.log R₀ + ((j : ℝ) + 1) * Real.log 2 := by
    rw [Real.log_mul (by linarith) (pow_ne_zero _ (by norm_num)), Real.log_pow]; push_cast; rfl
  have hlog_pos : 0 < Real.log (R₀ * (2 : ℝ) ^ (j + 1)) := by rw [hlog_eq]; positivity
  have hlog_le : Real.log (R₀ * (2 : ℝ) ^ (j + 1)) ≤ ((j : ℝ) + 1) * A := by
    rw [hlog_eq]; dsimp only [A]; nlinarith
  have hA_ne : A ≠ 0 := hA.ne'
  have hj_ne : ((j : ℝ) + 1) ≠ 0 := by positivity
  calc C / (2 * A) * (1 / ((j : ℝ) + 1))
      = C / (2 * (((j : ℝ) + 1) * A)) := by field_simp
    _ ≤ C / (2 * Real.log (R₀ * (2 : ℝ) ^ (j + 1))) :=
        div_le_div_of_nonneg_left hC.le (by positivity) (by linarith)

/-- **Aviles–McOwen / Alías–Cánovas–Rigoli conformal completeness theorem.** On a complete,
preconnected, boundaryless smooth Riemannian manifold `(M, g)`, a conformally rescaled metric `f g`
is complete whenever `√(f p) ≥ C / (dist o p * log (dist o p))` for all points `p` outside a closed
ball of radius `R₀ > 1` around a basepoint `o`. -/
theorem completeSpace_withMetric_rescale_of_inv_mul_log_le_sqrt
    [PreconnectedSpace M] [CompleteSpace M]
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hf_pos : ∀ x, 0 < f x)
    (o : M) {C R₀ : ℝ} (hC : 0 < C) (hR₀ : 1 < R₀)
    (hbound : ∀ p : M, R₀ ≤ dist o p → C / (dist o p * Real.log (dist o p)) ≤ Real.sqrt (f p)) :
    let g := ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle
      (IB := I) (n := ∞) (F := E) (V := fun x : M ↦ TangentSpace I x)
    let g_conf := g.rescale f hf hf_pos
    let _ : MetricSpace (WithMetric g_conf) := withMetricMetricSpace (I := I) g_conf
    CompleteSpace (WithMetric g_conf) := by
  intro g g_conf _
  have _ : IsRiemannianManifold I (WithMetric g_conf) := ⟨fun _ _ ↦ rfl⟩
  have hproperM : ProperSpace M :=
    ((TauCeti.Manifold.tfae_expDomain_eq_univ (I := I) o).out 3 2).mp ‹CompleteSpace M›
  let e : M ≃ₜ WithMetric g_conf := (WithMetric.homeomorph g_conf).symm
  have hdist_lower : ∀ (m : ℕ) (p : M), R₀ * (2 : ℝ) ^ m ≤ dist o p →
      ∑ j ∈ Finset.range m, C / (2 * Real.log (R₀ * (2 : ℝ) ^ (j + 1))) ≤
        dist (e o) (e p) := fun m p hp ↦ by
    have hed : ENNReal.ofReal
        (∑ j ∈ Finset.range m, C / (2 * Real.log (R₀ * (2 : ℝ) ^ (j + 1)))) ≤
        edist (e o) (e p) := by
      rw [IsRiemannianManifold.out (I := I) (e o) (e p)]
      refine TauCeti.Manifold.le_riemannianEDist_of_forall_le_pathELength fun γ' h0 h1 hγ' ↦ ?_
      let γ : ℝ → M := WithMetric.ofWithMetric ∘ γ'
      have hγ : CMDiff[Icc 0 1] 1 γ :=
        (WithMetric.contMDiff_ofWithMetric (g := g_conf) (k := 1)).comp_contMDiffOn hγ'
      have hγ_eq : WithMetric.toWithMetric g_conf ∘ γ = γ' :=
        funext fun t ↦ WithMetric.toWithMetric_ofWithMetric g_conf (γ' t)
      have h0' : γ 0 = o := by simp [γ, h0, e, WithMetric.coe_homeomorph_symm]
      have h1' : γ 1 = p := by simp [γ, h1, e, WithMetric.coe_homeomorph_symm]
      dsimp only [g, g_conf] at hγ_eq
      rw [← hγ_eq]
      exact sum_inv_log_le_pathELength_rescale hf hf_pos hC hR₀ hbound hγ h0' m 1
        (right_mem_Icc.mpr zero_le_one) (h1'.symm ▸ hp)
    rw [edist_dist] at hed
    exact (ENNReal.ofReal_le_ofReal_iff dist_nonneg).mp hed
  have hproper : ProperSpace (WithMetric g_conf) := by
    refine TauCeti.properSpace_of_isCompact_of_tendsto_dist (p := e o)
      (K := fun n ↦ e '' Metric.closedBall o n)
      (fun n ↦ (isCompact_closedBall o n).image e.continuous) fun q hq ↦ ?_
    rw [tendsto_atTop_atTop]
    intro B
    obtain ⟨m, hm⟩ := tendsto_atTop_atTop.mp (tendsto_sum_inv_two_mul_log_atTop hC hR₀) B
    obtain ⟨N, hN⟩ := exists_nat_ge (R₀ * (2 : ℝ) ^ m)
    refine ⟨N, fun n hn ↦ ?_⟩
    have hgt : (n : ℝ) < dist o (e.symm (q n)) := by
      by_contra hle; push Not at hle
      exact hq n ⟨e.symm (q n), mem_closedBall'.mpr hle, e.apply_symm_apply (q n)⟩
    calc B ≤ ∑ j ∈ Finset.range m, C / (2 * Real.log (R₀ * (2 : ℝ) ^ (j + 1))) := hm m le_rfl
      _ ≤ dist (e o) (e (e.symm (q n))) :=
          hdist_lower m (e.symm (q n)) (hN.trans ((Nat.cast_le.mpr hn).trans hgt.le))
      _ = dist (e o) (q n) := by rw [e.apply_symm_apply]
  exact complete_of_proper

/-- **Conformal completeness under a uniform positive lower bound.** If `(M, g)` is complete and
preconnected and `f : M → ℝ` is smooth with `0 < c ≤ √(f x)` everywhere, then `M` equipped with the
conformally rescaled metric `f g` is complete. -/
theorem completeSpace_withMetric_rescale_of_le_sqrt
    [PreconnectedSpace M] [CompleteSpace M]
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hf_pos : ∀ x, 0 < f x)
    {c : ℝ} (hc_pos : 0 < c) (hc : ∀ x, c ≤ Real.sqrt (f x)) :
    let g := ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle
      (IB := I) (n := ∞) (F := E) (V := fun x : M ↦ TangentSpace I x)
    let g_conf := g.rescale f hf hf_pos
    let _ : MetricSpace (WithMetric g_conf) := withMetricMetricSpace (I := I) g_conf
    CompleteSpace (WithMetric g_conf) := by
  intro g g_conf _
  by_cases hM : Nonempty M
  · obtain ⟨o⟩ := hM
    exact completeSpace_withMetric_rescale_of_inv_mul_log_le_sqrt hf hf_pos o hc_pos
      (Real.one_lt_exp_iff.mpr one_pos) fun p hp ↦
      (div_mul_log_le_self_of_exp_one_le hc_pos hp).trans (hc p)
  · have : IsEmpty M := not_nonempty_iff.mp hM
    have : IsEmpty (WithMetric g_conf) := (WithMetric.equiv g_conf).isEmpty
    infer_instance

/-- **Conformal completeness under a uniform positive lower bound on `ρ`.** Specialization of
`completeSpace_withMetric_rescale_of_le_sqrt` to `g_conf = ρ ^ 2 g`. -/
theorem completeSpace_withMetric_rescale_sq_of_le
    [PreconnectedSpace M] [CompleteSpace M]
    {ρ : M → ℝ} (hρ : ContMDiff I 𝓘(ℝ) ∞ ρ) (hρ_pos : ∀ x, 0 < ρ x)
    {c : ℝ} (hc_pos : 0 < c) (hc : ∀ x, c ≤ ρ x) :
    let g := ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle
      (IB := I) (n := ∞) (F := E) (V := fun x : M ↦ TangentSpace I x)
    let g_conf := g.rescale (fun x ↦ ρ x ^ 2) (hρ.pow 2) (fun x ↦ sq_pos_of_pos (hρ_pos x))
    let _ : MetricSpace (WithMetric g_conf) := withMetricMetricSpace (I := I) g_conf
    CompleteSpace (WithMetric g_conf) :=
  completeSpace_withMetric_rescale_of_le_sqrt (hρ.pow 2) (fun x ↦ sq_pos_of_pos (hρ_pos x)) hc_pos
    fun x ↦ by simpa only [Real.sqrt_sq (hρ_pos x).le] using hc x

/-- **Aviles–McOwen / Alías–Cánovas–Rigoli completeness for `ρ ^ 2 g`.** Specialization of
`completeSpace_withMetric_rescale_of_inv_mul_log_le_sqrt` to `f = ρ ^ 2`. -/
theorem completeSpace_withMetric_rescale_sq_of_inv_mul_log_le
    [PreconnectedSpace M] [CompleteSpace M]
    {ρ : M → ℝ} (hρ : ContMDiff I 𝓘(ℝ) ∞ ρ) (hρ_pos : ∀ x, 0 < ρ x)
    (o : M) {C R₀ : ℝ} (hC : 0 < C) (hR₀ : 1 < R₀)
    (hbound : ∀ p : M, R₀ ≤ dist o p → C / (dist o p * Real.log (dist o p)) ≤ ρ p) :
    let g := ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle
      (IB := I) (n := ∞) (F := E) (V := fun x : M ↦ TangentSpace I x)
    let g_conf := g.rescale (fun x ↦ ρ x ^ 2) (hρ.pow 2) (fun x ↦ sq_pos_of_pos (hρ_pos x))
    let _ : MetricSpace (WithMetric g_conf) := withMetricMetricSpace (I := I) g_conf
    CompleteSpace (WithMetric g_conf) :=
  completeSpace_withMetric_rescale_of_inv_mul_log_le_sqrt
    (hρ.pow 2) (fun x ↦ sq_pos_of_pos (hρ_pos x)) o hC hR₀
    fun p hp ↦ by simpa only [Real.sqrt_sq (hρ_pos p).le] using hbound p hp

/-- **Yamabe-exponent conformal completeness corollary.** In dimension `n = finrank ℝ E ≠ 2`, if
`u : M → ℝ` is smooth positive and satisfies `u p ^ (2 / (n - 2)) ≥ C / (dist o p * log (dist o p))`
outside a ball of radius `R₀ > 1`, then the Yamabe rescaling `u ^ (4 / (n - 2)) g` is complete. -/
theorem completeSpace_withMetric_rescale_yamabe_of_inv_mul_log_le
    [PreconnectedSpace M] [CompleteSpace M]
    (hn : Module.finrank ℝ E ≠ 2)
    {u : M → ℝ} (hu : ContMDiff I 𝓘(ℝ) ∞ u) (hu_pos : ∀ x, 0 < u x)
    (o : M) {C R₀ : ℝ} (hC : 0 < C) (hR₀ : 1 < R₀)
    (hbound : ∀ p : M, R₀ ≤ dist o p →
      C / (dist o p * Real.log (dist o p)) ≤ u p ^ (2 / ((Module.finrank ℝ E : ℝ) - 2))) :
    let n : ℝ := Module.finrank ℝ E
    let g := ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle
      (IB := I) (n := ∞) (F := E) (V := fun x : M ↦ TangentSpace I x)
    let g_conf := g.rescale (fun x ↦ u x ^ (4 / (n - 2)))
      (hu.rpow_const_of_ne (fun x ↦ (hu_pos x).ne') _)
      (fun x ↦ Real.rpow_pos_of_pos (hu_pos x) _)
    let _ : MetricSpace (WithMetric g_conf) := withMetricMetricSpace (I := I) g_conf
    CompleteSpace (WithMetric g_conf) := by
  intro n g g_conf _
  have hn_sub : n - 2 ≠ 0 := sub_ne_zero.mpr (by dsimp only [n]; exact_mod_cast hn)
  refine completeSpace_withMetric_rescale_of_inv_mul_log_le_sqrt
    (hu.rpow_const_of_ne (fun x ↦ (hu_pos x).ne') (4 / (n - 2)))
    (fun x ↦ Real.rpow_pos_of_pos (hu_pos x) _) o hC hR₀ fun p hp ↦ ?_
  have hsqrt : Real.sqrt (u p ^ (4 / (n - 2))) = u p ^ (2 / (n - 2)) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (hu_pos p).le]; congr 1; field_simp; norm_num
  rw [hsqrt]; exact hbound p hp

end ConformalCompleteness

section SharpnessReal

/-- **Positive non-uniform sharpness witness on `ℝ`.** The decaying conformal factor
`ρ(t) = (√(t² + 1))⁻¹` satisfies the Aviles–McOwen logarithmic bound (even though `inf ρ = 0`),
so `ρ(t)² dt²` is a complete Riemannian metric on `ℝ`. -/
theorem completeSpace_withMetric_real_inv_sqrt_sq_add_one :
    let ρ : ℝ → ℝ := fun t ↦ (Real.sqrt (t ^ 2 + 1))⁻¹
    have hρ_pos : ∀ t : ℝ, 0 < ρ t := fun t ↦ inv_pos.mpr (Real.sqrt_pos.mpr (by positivity))
    have hρ : ContMDiff 𝓘(ℝ) 𝓘(ℝ) ∞ ρ := by
      have hbase : ContMDiff 𝓘(ℝ) 𝓘(ℝ) ∞ (fun t : ℝ ↦ t ^ 2 + 1) :=
        contMDiff_iff_contDiff.mpr ((contDiff_id.pow 2).add contDiff_const)
      refine (hbase.rpow_const_of_ne (fun t ↦ by positivity) (-(1 / 2 : ℝ))).congr fun t ↦ ?_
      rw [Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow]
    let g := ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle
      (IB := 𝓘(ℝ)) (n := ∞) (F := ℝ) (V := fun x : ℝ ↦ TangentSpace 𝓘(ℝ) x)
    let g_conf := g.rescale (fun t ↦ ρ t ^ 2) (hρ.pow 2) (fun t ↦ sq_pos_of_pos (hρ_pos t))
    let _ : MetricSpace (WithMetric g_conf) := withMetricMetricSpace (I := 𝓘(ℝ)) g_conf
    CompleteSpace (WithMetric g_conf) := by
  intro ρ hρ_pos hρ g g_conf _
  refine completeSpace_withMetric_rescale_sq_of_inv_mul_log_le hρ hρ_pos (0 : ℝ)
    (C := 1 / 2) (R₀ := Real.exp 1) (by norm_num) (Real.one_lt_exp_iff.mpr one_pos) fun t ht ↦ ?_
  have ht_abs : Real.exp 1 ≤ |t| := by simpa [Real.dist_eq] using ht
  have h1_lt_e : (1 : ℝ) < Real.exp 1 := Real.one_lt_exp_iff.mpr one_pos
  have hlog : 1 ≤ Real.log |t| :=
    (Real.log_exp 1).symm.le.trans (Real.log_le_log (Real.exp_pos 1) ht_abs)
  have hsqrt_le : Real.sqrt (t ^ 2 + 1) ≤ 2 * |t| := by
    have hsq : t ^ 2 + 1 ≤ (2 * |t|) ^ 2 := by
      rw [mul_pow, sq_abs]; have : (1 : ℝ) ≤ |t| := by linarith
      nlinarith [sq_abs t]
    exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by positivity))
  rw [show dist (0 : ℝ) t = |t| by simp [Real.dist_eq], div_div, one_div]
  refine inv_anti₀ (Real.sqrt_pos.mpr (by positivity)) ?_
  calc Real.sqrt (t ^ 2 + 1) ≤ 2 * |t| := hsqrt_le
    _ = 2 * |t| * 1 := (mul_one _).symm
    _ ≤ 2 * |t| * Real.log |t| := mul_le_mul_of_nonneg_left hlog (by positivity)
    _ = 2 * (|t| * Real.log |t|) := by ring

/-- **Sharpness counterexample on `ℝ`.** For the quadratic decay factor `ρ(t) = (t² + 1)⁻¹`, the
conformally rescaled metric `ρ(t)² dt²` on `ℝ` has finite diameter (bounded by `π`) on the
noncompact space `ℝ`, and is therefore NOT complete. -/
theorem not_completeSpace_withMetric_real_inv_sq_add_one :
    let ρ : ℝ → ℝ := fun t ↦ (t ^ 2 + 1)⁻¹
    have hρ_pos : ∀ t : ℝ, 0 < ρ t := fun t ↦ inv_pos.mpr (by positivity)
    have hρ : ContMDiff 𝓘(ℝ) 𝓘(ℝ) ∞ ρ :=
      contMDiff_iff_contDiff.mpr (((contDiff_id.pow 2).add contDiff_const).inv fun t ↦ by
        positivity)
    let g := ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle
      (IB := 𝓘(ℝ)) (n := ∞) (F := ℝ) (V := fun x : ℝ ↦ TangentSpace 𝓘(ℝ) x)
    let g_conf := g.rescale (fun t ↦ ρ t ^ 2) (hρ.pow 2) (fun t ↦ sq_pos_of_pos (hρ_pos t))
    let _ : MetricSpace (WithMetric g_conf) := withMetricMetricSpace (I := 𝓘(ℝ)) g_conf
    ¬ CompleteSpace (WithMetric g_conf) := by
  intro ρ hρ_pos hρ g g_conf _ hcomp
  have _ : IsRiemannianManifold 𝓘(ℝ) (WithMetric g_conf) := ⟨fun _ _ ↦ rfl⟩
  have hproper : ProperSpace (WithMetric g_conf) :=
    ((TauCeti.Manifold.tfae_expDomain_eq_univ
      (I := 𝓘(ℝ)) (WithMetric.toWithMetric g_conf (0 : ℝ))).out 3 2).mp hcomp
  have hpath_le : ∀ a b : ℝ, a ≤ b →
      Manifold.pathELength 𝓘(ℝ) (WithMetric.toWithMetric g_conf ∘ (id : ℝ → ℝ)) a b ≤
        ENNReal.ofReal (Real.arctan b - Real.arctan a) := fun a b hab ↦ by
    rw [pathELength_toWithMetric_rescale (hρ.pow 2) (fun t ↦ sq_pos_of_pos (hρ_pos t))]
    have hcongr : ∀ t ∈ Icc a b,
        ENNReal.ofReal (Real.sqrt (ρ (id t) ^ 2)) *
            ‖mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ) (id : ℝ → ℝ) t (1 : TangentSpace 𝓘(ℝ, ℝ) t)‖ₑ =
          ENNReal.ofReal ((1 + t ^ 2)⁻¹) := fun t _ ↦ by
      have hid : ‖mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ) (id : ℝ → ℝ) t (1 : TangentSpace 𝓘(ℝ, ℝ) t)‖ₑ = 1 := by
        rw [mfderiv_id, ContinuousLinearMap.id_apply, eNorm_tangentSpace_vectorSpace]
        exact eNorm_one
      rw [hid, mul_one, id_eq, Real.sqrt_sq (hρ_pos t).le]; simp [ρ, add_comm]
    rw [setLIntegral_congr_fun measurableSet_Icc hcongr, ← restrict_Ioc_eq_restrict_Icc]
    have hcont : Continuous (fun t : ℝ ↦ (1 + t ^ 2)⁻¹) :=
      (continuous_const.add (continuous_id.pow 2)).inv₀ fun t ↦ by dsimp; positivity
    have hint : IntegrableOn (fun t : ℝ ↦ (1 + t ^ 2)⁻¹) (Ioc a b) :=
      (hcont.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
    rw [← ofReal_integral_eq_lintegral_ofReal hint
        (Eventually.of_forall fun t ↦ inv_nonneg.mpr (by positivity)),
      ← intervalIntegral.integral_of_le hab, integral_inv_one_add_sq]
  have hball_univ :
      Metric.closedBall (WithMetric.toWithMetric g_conf (0 : ℝ)) (Real.pi / 2) = Set.univ := by
    refine eq_univ_of_forall fun x ↦ ?_
    rw [mem_closedBall, dist_comm]
    have hid_sm : ContMDiff 𝓘(ℝ) 𝓘(ℝ) 1 (WithMetric.toWithMetric g_conf ∘ (id : ℝ → ℝ)) :=
      (WithMetric.contMDiff_toWithMetric (g := g_conf) (k := 1)).comp contMDiff_id
    have hed : edist (WithMetric.toWithMetric g_conf (0 : ℝ)) x ≤ ENNReal.ofReal (Real.pi / 2) := by
      rcases le_total (0 : ℝ) x.ofWithMetric with hx | hx
      · have hstep := (IsRiemannianManifold.edist_le_pathELength hid_sm.contMDiffOn hx).trans
          (hpath_le 0 x.ofWithMetric hx)
        simpa only [Function.comp_apply, id_eq, WithMetric.toWithMetric_ofWithMetric] using
          hstep.trans (by
            rw [Real.arctan_zero, sub_zero]
            exact ENNReal.ofReal_le_ofReal (Real.arctan_lt_pi_div_two _).le)
      · rw [edist_comm]
        have hstep := (IsRiemannianManifold.edist_le_pathELength hid_sm.contMDiffOn hx).trans
          (hpath_le x.ofWithMetric 0 hx)
        simpa only [Function.comp_apply, id_eq, WithMetric.toWithMetric_ofWithMetric] using
          hstep.trans (by
            rw [Real.arctan_zero, zero_sub]
            exact ENNReal.ofReal_le_ofReal
              (by linarith [Real.neg_pi_div_two_lt_arctan x.ofWithMetric]))
    rw [edist_dist] at hed
    exact (ENNReal.ofReal_le_ofReal_iff Real.pi_div_two_pos.le).mp hed
  have : CompactSpace (WithMetric g_conf) := ⟨hball_univ ▸ isCompact_closedBall _ _⟩
  exact noncompact_univ ℝ ((WithMetric.homeomorph g_conf).compactSpace).isCompact_univ

end SharpnessReal

/-! ### Part 2: Kobayashi–Nomizu Covering Map Theorem -/

section KobayashiNomizu

section LocalDiffeomorph

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)]

/-- A smooth norm-expanding map between finite-dimensional smooth Riemannian manifolds of the same
dimension, with boundaryless source, is a smooth local diffeomorphism. -/
theorem isLocalDiffeomorph_of_norm_le_norm_mfderiv
    (hdim : Module.finrank ℝ E = Module.finrank ℝ F)
    {f : M → N} (hf : ContMDiff I J ∞ f)
    (hnorm : ∀ (p : M) (v : TangentSpace I p), ‖v‖ ≤ ‖mfderiv I J f p v‖) :
    IsLocalDiffeomorph I J ∞ f := fun p ↦ by
  have hinj : Function.Injective (mfderiv I J f p) := fun v w hvw ↦ by
    have hle := hnorm p (v - w)
    rw [map_sub, hvw, sub_self, norm_zero] at hle
    exact sub_eq_zero.mp (norm_le_zero_iff.mp hle)
  exact TauCeti.isLocalDiffeomorphAt_of_injective_mfderiv hf.contMDiffOn isOpen_univ (mem_univ p)
    BoundarylessManifold.isInteriorPoint (by simp) hinj hdim

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M]
  [FiniteDimensional ℝ F] [IsManifold J ∞ N] in
/-- Speed comparison for a differentiable lift `γ` whose image `f ∘ γ` agrees with `c` near `t`. -/
private lemma norm_curveVelocity_le_of_eventuallyEq_comp
    {f : M → N} (hf : ContMDiff I J ∞ f)
    (hnorm : ∀ (p : M) (v : TangentSpace I p), ‖v‖ ≤ ‖mfderiv I J f p v‖)
    {γ : ℝ → M} {c : ℝ → N} {U : Set ℝ} {t : ℝ}
    (hγ : MDifferentiableAt 𝓘(ℝ, ℝ) I γ t) (hfg : (f ∘ γ) =ᶠ[𝓝 t] c) (hU : U ∈ 𝓝 t) :
    ‖TauCeti.Manifold.curveVelocity I γ t‖ ≤
      ‖TauCeti.Manifold.curveVelocityWithin J c U t‖ := by
  have hmk : TotalSpace.mk' F (f (γ t))
      (mfderiv I J f (γ t) (TauCeti.Manifold.curveVelocity I γ t)) =
      TotalSpace.mk' F (c t) (TauCeti.Manifold.curveVelocityWithin J c U t) :=
    calc TotalSpace.mk' F (f (γ t)) (mfderiv I J f (γ t) (TauCeti.Manifold.curveVelocity I γ t))
        = tangentMap I J f (TauCeti.Manifold.curveVelocityLift I γ t) := by
          rw [TauCeti.Manifold.curveVelocityLift_apply]; rfl
      _ = TauCeti.Manifold.curveVelocityLift J (f ∘ γ) t :=
          TauCeti.Manifold.tangentMap_curveVelocityLift (hf.mdifferentiableAt (by simp)) hγ
      _ = TauCeti.Manifold.curveVelocityLiftWithin J (f ∘ γ) Set.univ t :=
          congrFun (TauCeti.Manifold.curveVelocityLiftWithin_univ (I := J) (f ∘ γ)).symm t
      _ = TauCeti.Manifold.curveVelocityLiftWithin J c Set.univ t :=
          (hfg.filter_mono nhdsWithin_le_nhds).curveVelocityLiftWithin_eq hfg.self_of_nhds
      _ = TotalSpace.mk' F (c t) (TauCeti.Manifold.curveVelocityWithin J c U t) := by
          rw [TauCeti.Manifold.curveVelocityLiftWithin_apply,
            TauCeti.Manifold.curveVelocityWithin_univ,
            TauCeti.Manifold.curveVelocityWithin_of_mem_nhds hU]
  exact (hnorm (γ t) _).trans_eq (congrArg (fun z : TangentBundle J N ↦ ‖z.snd‖) hmk)

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [FiniteDimensional ℝ F]
  [IsManifold J ∞ N] [RiemannianBundle (fun y : N ↦ TangentSpace J y)] in
/-- Uniqueness of continuous lifts on any preconnected subset for a local diffeomorphism out of a
Hausdorff manifold. -/
private lemma eqOn_lift_of_isLocalDiffeomorph [T2Space M]
    {f : M → N} (hloc : IsLocalDiffeomorph I J ∞ f) {s : Set ℝ} (hs : IsPreconnected s)
    {γ₁ γ₂ : ℝ → M} {c : ℝ → N} (hγ₁ : ContinuousOn γ₁ s) (hγ₂ : ContinuousOn γ₂ s)
    {t₀ : ℝ} (ht₀ : t₀ ∈ s) (heq0 : γ₁ t₀ = γ₂ t₀)
    (hf₁ : ∀ t ∈ s, f (γ₁ t) = c t) (hf₂ : ∀ t ∈ s, f (γ₂ t) = c t) :
    EqOn γ₁ γ₂ s :=
  (T2Space.isSeparatedMap f).eqOn_of_comp_eqOn hloc.isLocalHomeomorph.isLocallyInjective hs
    hγ₁ hγ₂ (fun t ht ↦ (hf₁ t ht).trans (hf₂ t ht).symm) ht₀ heq0

end LocalDiffeomorph

section LiftingAndCovering

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [IsRiemannianManifold I M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N] [T2Space N]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
  [IsContMDiffRiemannianBundle J ∞ F (fun y : N ↦ TangentSpace J y)]

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] [FiniteDimensional ℝ F]
  [IsManifold J ∞ N] [T2Space N]
  [IsContMDiffRiemannianBundle J ∞ F (fun y : N ↦ TangentSpace J y)] in
/-- A `C¹` lift on `[0, T]` (`T ≤ 1`) of a `C¹` curve `c` on `[0, 1]` whose speed is bounded by `K`
is `K`-Lipschitz on `[0, T]`. -/
private lemma lipschitzOnWith_lift_of_norm_le_norm_mfderiv
    {f : M → N} (hf : ContMDiff I J ∞ f)
    (hnorm : ∀ (p : M) (v : TangentSpace I p), ‖v‖ ≤ ‖mfderiv I J f p v‖)
    {c : ℝ → N} {K : ℝ≥0}
    (hK : ∀ t ∈ Icc (0 : ℝ) 1, ‖TauCeti.Manifold.curveVelocityWithin J c (Icc 0 1) t‖ ≤ K)
    {T : ℝ} (hT0 : 0 ≤ T) (hT1 : T ≤ 1) {γ : ℝ → M}
    (hγ : ContMDiffOn 𝓘(ℝ) I 1 γ (Icc 0 T)) (hproj : ∀ t ∈ Icc 0 T, f (γ t) = c t) :
    LipschitzOnWith K γ (Icc 0 T) := by
  rcases eq_or_lt_of_le hT0 with rfl | hTpos
  · intro s hs t ht
    simp [show s = 0 by simpa using hs, show t = 0 by simpa using ht]
  · have hlip_open : LipschitzOnWith K γ (Ioo 0 T) := by
      refine IsRiemannianManifold.lipschitzOnWith_of_norm_curveVelocity_le ordConnected_Ioo
        (fun t ht ↦ hγ.contMDiffAt (Icc_mem_nhds ht.1 ht.2)) fun t ht ↦ ?_
      have hfg : (f ∘ γ) =ᶠ[𝓝 t] c :=
        Filter.eventually_of_mem (Ioo_mem_nhds ht.1 ht.2) fun s hs ↦ hproj s ⟨hs.1.le, hs.2.le⟩
      exact (norm_curveVelocity_le_of_eventuallyEq_comp hf hnorm
        ((hγ.contMDiffAt (Icc_mem_nhds ht.1 ht.2)).mdifferentiableAt one_ne_zero) hfg
        (Icc_mem_nhds ht.1 (ht.2.trans_le hT1))).trans (hK t ⟨ht.1.le, ht.2.le.trans hT1⟩)
    have hcl : closure (Ioo (0 : ℝ) T) = Icc 0 T := closure_Ioo hTpos.ne
    simpa only [hcl] using hlip_open.closure (hcl.symm ▸ hγ.continuousOn)

/-- **Unique `C¹` curve lifting.** For a smooth norm-expanding map `f : M → N` from a complete
Riemannian manifold `M` into an equidimensional Hausdorff manifold `N`, every `C¹` curve `c` on
`[0, 1]` starting at `f p₀` has a `C¹` lift `γ` on `[0, 1]` starting at `p₀`, and any two
continuous lifts starting at `p₀` agree on `[0, 1]`. -/
theorem existsUnique_lift_of_norm_le_norm_mfderiv [CompleteSpace M]
    (hdim : Module.finrank ℝ E = Module.finrank ℝ F)
    {f : M → N} (hf : ContMDiff I J ∞ f)
    (hnorm : ∀ (p : M) (v : TangentSpace I p), ‖v‖ ≤ ‖mfderiv I J f p v‖)
    {c : ℝ → N} {p₀ : M} (hc : ContMDiffOn 𝓘(ℝ) J 1 c (Icc 0 1)) (h0 : c 0 = f p₀) :
    (∃ γ : ℝ → M, ContMDiffOn 𝓘(ℝ) I 1 γ (Icc 0 1) ∧ γ 0 = p₀ ∧
      ∀ t ∈ Icc (0 : ℝ) 1, f (γ t) = c t) ∧
    (∀ γ₁ γ₂ : ℝ → M, ContinuousOn γ₁ (Icc 0 1) → ContinuousOn γ₂ (Icc 0 1) →
      γ₁ 0 = p₀ → γ₂ 0 = p₀ →
      (∀ t ∈ Icc (0 : ℝ) 1, f (γ₁ t) = c t) →
      (∀ t ∈ Icc (0 : ℝ) 1, f (γ₂ t) = c t) →
      EqOn γ₁ γ₂ (Icc 0 1)) := by
  have hloc := isLocalDiffeomorph_of_norm_le_norm_mfderiv hdim hf hnorm
  refine ⟨?_, fun γ₁ γ₂ h₁ h₂ h10 h20 hf₁ hf₂ ↦
    eqOn_lift_of_isLocalDiffeomorph hloc isPreconnected_Icc h₁ h₂
      (left_mem_Icc.mpr zero_le_one) (h10.trans h20.symm) hf₁ hf₂⟩
  have : IsContinuousRiemannianBundle F (fun y : N ↦ TangentSpace J y) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := J) (n := ∞) (F := F)
      (V := fun y : N ↦ TangentSpace J y)
  obtain ⟨K_real, hK_real⟩ := (isCompact_Icc.image_of_continuousOn
    (hc.continuousOn_norm_curveVelocityWithin
      (uniqueMDiffOn_iff_uniqueDiffOn.mpr (uniqueDiffOn_Icc zero_lt_one)))).bddAbove
  let K : ℝ≥0 := ⟨max K_real 0, le_max_right _ _⟩
  have hK : ∀ t ∈ Icc (0 : ℝ) 1, ‖TauCeti.Manifold.curveVelocityWithin J c (Icc 0 1) t‖ ≤ K :=
    fun t ht ↦ (hK_real ⟨t, ht, rfl⟩).trans (le_max_left _ _)
  let S : Set ℝ := {T ∈ Icc (0 : ℝ) 1 | ∃ γ : ℝ → M,
    ContMDiffOn 𝓘(ℝ) I 1 γ (Icc 0 T) ∧ γ 0 = p₀ ∧ ∀ t ∈ Icc 0 T, f (γ t) = c t}
  have h0S : (0 : ℝ) ∈ S := ⟨left_mem_Icc.mpr zero_le_one, fun _ ↦ p₀, contMDiffOn_const, rfl,
    fun t ht ↦ by rw [show t = 0 by simpa using ht, h0]⟩
  have hS_bdd : BddAbove S := ⟨1, fun _ hT ↦ hT.1.2⟩
  let T₀ := sSup S
  have hT0_le : T₀ ≤ 1 := csSup_le ⟨0, h0S⟩ fun _ hT ↦ hT.1.2
  have hT0_pos : 0 < T₀ := by
    let ψ₀ := (hloc p₀).localInverse
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.mp
      ((hc.continuousOn 0 (left_mem_Icc.mpr zero_le_one)).preimage_mem_nhdsWithin
        (ψ₀.open_source.mem_nhds (h0 ▸ (hloc p₀).localInverse_mem_source)))
    let ε := min 1 (δ / 2)
    have hε_pos : 0 < ε := lt_min zero_lt_one (half_pos hδ)
    have hmaps : MapsTo c (Icc 0 ε) ψ₀.source := fun t ht ↦ hball ⟨by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
      exact ht.2.trans_lt (lt_of_le_of_lt (min_le_right _ _) (half_lt_self hδ)),
      ⟨ht.1, ht.2.trans (min_le_left _ _)⟩⟩
    exact hε_pos.trans_le (le_csSup hS_bdd ⟨⟨hε_pos.le, min_le_left _ _⟩, ψ₀ ∘ c,
      ((hloc p₀).contMDiffOn_localInverse.of_le (by simp)).comp
        (hc.mono (Icc_subset_Icc_right (min_le_left _ _))) hmaps,
      by simp [ψ₀, h0, (hloc p₀).localInverse_left_inv (hloc p₀).localInverse_mem_target],
      fun t ht ↦ (hloc p₀).localInverse_right_inv (hmaps ht)⟩)
  have hex_lift : ∀ t ∈ Ico (0 : ℝ) T₀, ∃ T ∈ S, t < T :=
    fun _ ht ↦ exists_lt_of_lt_csSup ⟨0, h0S⟩ ht.2
  classical
  let Γ : ℝ → M := fun t ↦
    if ht : t ∈ Ico (0 : ℝ) T₀ then (hex_lift t ht).choose_spec.1.2.choose t else p₀
  have hΓ_eq : ∀ {T : ℝ} {γ : ℝ → M}, T ∈ S →
      ContMDiffOn 𝓘(ℝ) I 1 γ (Icc 0 T) → γ 0 = p₀ → (∀ t ∈ Icc 0 T, f (γ t) = c t) →
      ∀ t ∈ Ico (0 : ℝ) T₀, t ≤ T → Γ t = γ t := fun {T γ} hTS hγ hγ0 hγf t ht htT ↦ by
    simp only [Γ, ht, ↓reduceDIte]
    have hT'S : (hex_lift t ht).choose ∈ S := (hex_lift t ht).choose_spec.1
    have hγ'_spec := hT'S.2.choose_spec
    exact eqOn_lift_of_isLocalDiffeomorph hloc isPreconnected_Icc
      (hγ'_spec.1.continuousOn.mono (Icc_subset_Icc_right (min_le_right _ _)))
      (hγ.continuousOn.mono (Icc_subset_Icc_right (min_le_left _ _)))
      (left_mem_Icc.mpr (le_min hTS.1.1 hT'S.1.1)) (hγ'_spec.2.1.trans hγ0.symm)
      (fun s hs ↦ hγ'_spec.2.2 s ⟨hs.1, hs.2.trans (min_le_right _ _)⟩)
      (fun s hs ↦ hγf s ⟨hs.1, hs.2.trans (min_le_left _ _)⟩)
      ⟨ht.1, le_min htT (hex_lift t ht).choose_spec.2.le⟩
  have hΓ_proj : ∀ t ∈ Ico (0 : ℝ) T₀, f (Γ t) = c t := fun t ht ↦ by
    obtain ⟨T, hTS, htT⟩ := hex_lift t ht; obtain ⟨γ, hγ, hγ0, hγf⟩ := hTS.2
    rw [hΓ_eq hTS hγ hγ0 hγf t ht htT.le]; exact hγf t ⟨ht.1, htT.le⟩
  have hΓ_lip : LipschitzOnWith K Γ (Ico 0 T₀) := fun s hs t ht ↦ by
    obtain ⟨T, hTS, hmaxT⟩ := exists_lt_of_lt_csSup ⟨0, h0S⟩ (max_lt hs.2 ht.2)
    obtain ⟨γ, hγ, hγ0, hγf⟩ := hTS.2
    have hsT : s ≤ T := (le_max_left _ _).trans hmaxT.le
    have htT : t ≤ T := (le_max_right _ _).trans hmaxT.le
    rw [hΓ_eq hTS hγ hγ0 hγf s hs hsT, hΓ_eq hTS hγ hγ0 hγf t ht htT]
    exact lipschitzOnWith_lift_of_norm_le_norm_mfderiv hf hnorm hK hTS.1.1 hTS.1.2 hγ hγf
      ⟨hs.1, hsT⟩ ⟨ht.1, htT⟩
  have hcauchy : Cauchy (Filter.map Γ (𝓝[<] T₀)) := by
    rw [Metric.cauchy_iff]
    refine ⟨(nhdsLT_neBot T₀).map Γ, fun ε hε ↦ ?_⟩
    let δ : ℝ := ε / ((K : ℝ) + 1)
    have hδ : 0 < δ := div_pos hε (by positivity)
    let a : ℝ := max 0 (T₀ - δ / 2)
    refine ⟨Γ '' Ioo a T₀, Filter.image_mem_map (Ioo_mem_nhdsLT (max_lt hT0_pos (by linarith))), ?_⟩
    rintro _ ⟨s, hs, rfl⟩ _ ⟨t, ht, rfl⟩
    have hdist_st : dist s t ≤ δ / 2 := by
      rw [Real.dist_eq, abs_le]
      constructor <;> linarith [hs.1, hs.2, ht.1, ht.2, le_max_right (0 : ℝ) (T₀ - δ / 2)]
    have hK_lt : (K : ℝ) * (δ / 2) < ε := by
      calc (K : ℝ) * (δ / 2) ≤ (K : ℝ) * δ :=
            mul_le_mul_of_nonneg_left (half_le_self hδ.le) K.coe_nonneg
        _ < ((K : ℝ) + 1) * δ := by nlinarith
        _ = ε := mul_div_cancel₀ ε (by positivity)
    exact ((hΓ_lip.dist_le_mul s ⟨(le_max_left _ _).trans hs.1.le, hs.2⟩ t
      ⟨(le_max_left _ _).trans ht.1.le, ht.2⟩).trans
      (mul_le_mul_of_nonneg_left hdist_st K.coe_nonneg)).trans_lt hK_lt
  obtain ⟨p₁, hp₁⟩ := CompleteSpace.complete hcauchy
  have hfp₁ : f p₁ = c T₀ := by
    have hle : 𝓝[<] T₀ ≤ 𝓝[Icc (0 : ℝ) 1] T₀ := by
      rw [← nhdsWithin_Ico_eq_nhdsLT hT0_pos]
      exact nhdsWithin_mono T₀ fun t ht ↦ ⟨ht.1, ht.2.le.trans hT0_le⟩
    have hfeq : (f ∘ Γ) =ᶠ[𝓝[<] T₀] c :=
      Filter.eventually_of_mem (Ioo_mem_nhdsLT hT0_pos) fun t ht ↦ hΓ_proj t ⟨ht.1.le, ht.2⟩
    exact tendsto_nhds_unique ((hf.continuous.tendsto p₁).comp hp₁)
      (((hc.continuousOn T₀ ⟨hT0_pos.le, hT0_le⟩).mono_left hle).congr' hfeq.symm)
  let ψ := (hloc p₁).localInverse
  obtain ⟨δ₁, hδ₁, hball_c⟩ := Metric.mem_nhdsWithin_iff.mp
    ((hc.continuousOn T₀ ⟨hT0_pos.le, hT0_le⟩).preimage_mem_nhdsWithin
      (ψ.open_source.mem_nhds (hfp₁ ▸ (hloc p₁).localInverse_mem_source)))
  obtain ⟨a₀, ha₀_lt, ha₀_sub⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp
    (hp₁ (ψ.open_target.mem_nhds (hloc p₁).localInverse_mem_target))
  let δ := min δ₁ (min (T₀ - a₀) T₀)
  have hδ_pos : 0 < δ := lt_min hδ₁ (lt_min (sub_pos.mpr ha₀_lt) hT0_pos)
  have hδT₀ : δ ≤ T₀ :=
    (min_le_right δ₁ (min (T₀ - a₀) T₀)).trans (min_le_right (T₀ - a₀) T₀)
  have hδa₀ : δ ≤ T₀ - a₀ :=
    (min_le_right δ₁ (min (T₀ - a₀) T₀)).trans (min_le_left (T₀ - a₀) T₀)
  let t₁ := T₀ - δ / 2
  let t₂ := T₀ - δ / 4
  have ht₁_pos : 0 < t₁ := by dsimp only [t₁]; linarith
  have ht₁_lt_t₂ : t₁ < t₂ := by dsimp only [t₁, t₂]; linarith
  have ht₂_lt_T₀ : t₂ < T₀ := by dsimp only [t₂]; linarith
  have ha₀_lt_t₁ : a₀ < t₁ := by dsimp only [t₁]; linarith
  obtain ⟨T_star, hT_starS, ht₂_lt_Tstar⟩ := exists_lt_of_lt_csSup ⟨0, h0S⟩ ht₂_lt_T₀
  obtain ⟨γ_star, hγ_star, hγ_star0, hγ_starf⟩ := hT_starS.2
  let T₁ := min 1 (T₀ + δ / 2)
  have ht₂_lt_T₁ : t₂ < T₁ := lt_min (ht₂_lt_T₀.trans_le hT0_le) (by dsimp only [t₂]; linarith)
  have hT₁_le : T₁ ≤ 1 := min_le_left _ _
  have hmaps_c : MapsTo c (Icc t₁ T₁) ψ.source := fun t ht ↦ hball_c ⟨by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    have hδ_le : δ ≤ δ₁ := min_le_left _ _
    have ht_hi : t ≤ T₀ + δ / 2 := ht.2.trans (min_le_right _ _)
    have ht_lo : t₁ ≤ t := ht.1; dsimp only [t₁] at ht_lo
    constructor <;> linarith, ⟨ht₁_pos.le.trans ht.1, ht.2.trans hT₁_le⟩⟩
  have hψ_agree : ∀ s ∈ Ioo t₁ t₂, ψ (c s) = γ_star s := fun s hs ↦ by
    have hs_mem : s ∈ Ico (0 : ℝ) T₀ := ⟨ht₁_pos.le.trans hs.1.le, hs.2.trans ht₂_lt_T₀⟩
    rw [← hΓ_proj s hs_mem,
      (hloc p₁).localInverse_left_inv (ha₀_sub ⟨ha₀_lt_t₁.trans hs.1, hs.2.trans ht₂_lt_T₀⟩)]
    exact hΓ_eq hT_starS hγ_star hγ_star0 hγ_starf s hs_mem (hs.2.le.trans ht₂_lt_Tstar.le)
  let η : ℝ → M := fun t ↦ if t ≤ t₁ then γ_star t else ψ (c t)
  have hη_sm : ContMDiffOn 𝓘(ℝ) I 1 η (Icc 0 T₁) := fun t ht ↦ by
    by_cases ht_left : t < t₂
    · have heq : η =ᶠ[𝓝[Icc 0 T₁] t] γ_star :=
        Filter.eventually_of_mem (nhdsWithin_le_nhds (isOpen_Iio.mem_nhds ht_left)) fun s hs ↦ by
          dsimp only [η]; split_ifs with hs1
          · rfl
          · exact hψ_agree s ⟨lt_of_not_ge hs1, hs⟩
      have hsub_mem : Icc 0 T_star ∈ 𝓝[Icc 0 T₁] t := by
        filter_upwards [self_mem_nhdsWithin,
          nhdsWithin_le_nhds (isOpen_Iio.mem_nhds ht_left)] with s hs1 hs2
        exact ⟨hs1.1, hs2.le.trans ht₂_lt_Tstar.le⟩
      exact ((hγ_star t ⟨ht.1, ht_left.le.trans ht₂_lt_Tstar.le⟩).mono_of_mem_nhdsWithin
        hsub_mem).congr_of_eventuallyEq heq (heq.self_of_nhdsWithin ht)
    · have ht_gt : t₁ < t := ht₁_lt_t₂.trans_le (le_of_not_gt ht_left)
      have heq : η =ᶠ[𝓝[Icc 0 T₁] t] (ψ ∘ c) :=
        Filter.eventually_of_mem (nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds ht_gt)) fun s hs ↦ by
          simp only [η, Function.comp_apply, not_le_of_gt hs, ↓reduceIte]
      have hψc : ContMDiffOn 𝓘(ℝ) I 1 (ψ ∘ c) (Icc t₁ T₁) :=
        ((hloc p₁).contMDiffOn_localInverse.of_le (by simp)).comp
          (hc.mono (Icc_subset_Icc ht₁_pos.le hT₁_le)) hmaps_c
      have hsub_mem : Icc t₁ T₁ ∈ 𝓝[Icc 0 T₁] t := by
        filter_upwards [self_mem_nhdsWithin,
          nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds ht_gt)] with s hs1 hs2
        exact ⟨hs2.le, hs1.2⟩
      exact ((hψc t ⟨ht_gt.le, ht.2⟩).mono_of_mem_nhdsWithin hsub_mem).congr_of_eventuallyEq
        heq (heq.self_of_nhdsWithin ht)
  have hη0 : η 0 = p₀ := by simp only [η, ht₁_pos.le, ↓reduceIte, hγ_star0]
  have hηf : ∀ t ∈ Icc 0 T₁, f (η t) = c t := fun t ht ↦ by
    dsimp only [η]; split_ifs with ht1
    · exact hγ_starf t ⟨ht.1, ht1.trans (ht₁_lt_t₂.le.trans ht₂_lt_Tstar.le)⟩
    · exact (hloc p₁).localInverse_right_inv (hmaps_c ⟨le_of_not_ge ht1, ht.2⟩)
  have hT₁_eq_one : T₁ = 1 := by
    have hle : T₁ ≤ T₀ := le_csSup hS_bdd
      ⟨⟨ht₁_pos.le.trans (ht₁_lt_t₂.le.trans ht₂_lt_T₁.le), hT₁_le⟩, η, hη_sm, hη0, hηf⟩
    dsimp only [T₁] at hle ⊢
    exact min_eq_left (by by_contra h; rw [min_eq_right (le_of_not_ge h)] at hle; linarith)
  exact ⟨η, hT₁_eq_one ▸ hη_sm, hη0, hT₁_eq_one ▸ hηf⟩

/-- Auxiliary lifting of a `C¹` curve on any compact interval `[a, b]` (`a ≤ b`). -/
private lemma exists_lift_Icc_of_norm_le_norm_mfderiv [CompleteSpace M]
    (hdim : Module.finrank ℝ E = Module.finrank ℝ F)
    {f : M → N} (hf : ContMDiff I J ∞ f)
    (hnorm : ∀ (p : M) (v : TangentSpace I p), ‖v‖ ≤ ‖mfderiv I J f p v‖)
    {c : ℝ → N} {a b : ℝ} (hab : a ≤ b) {p₀ : M}
    (hc : ContMDiffOn 𝓘(ℝ) J 1 c (Icc a b)) (ha : c a = f p₀) :
    ∃ γ : ℝ → M, ContMDiffOn 𝓘(ℝ) I 1 γ (Icc a b) ∧ γ a = p₀ ∧
      ∀ t ∈ Icc a b, f (γ t) = c t := by
  rcases eq_or_lt_of_le hab with rfl | hab_lt
  · exact ⟨fun _ ↦ p₀, contMDiffOn_const, rfl, fun t ht ↦ by rw [show t = a by simpa using ht, ha]⟩
  · let L : ℝ → ℝ := fun s ↦ a + s * (b - a)
    have hL_maps : MapsTo L (Icc 0 1) (Icc a b) := fun s hs ↦ by
      dsimp only [L]; constructor <;> nlinarith [hs.1, hs.2]
    have hcL : ContMDiffOn 𝓘(ℝ) J 1 (c ∘ L) (Icc 0 1) :=
      hc.comp (contMDiff_iff_contDiff.mpr
        (contDiff_const.add (contDiff_id.mul contDiff_const))).contMDiffOn hL_maps
    obtain ⟨⟨γ₀, hγ₀, hγ₀0, hγ₀f⟩, -⟩ :=
      existsUnique_lift_of_norm_le_norm_mfderiv hdim hf hnorm hcL (by simpa [L] using ha)
    let R : ℝ → ℝ := fun t ↦ (t - a) / (b - a)
    have hba : 0 < b - a := sub_pos.mpr hab_lt
    have hR_maps : MapsTo R (Icc a b) (Icc 0 1) := fun t ht ↦
      ⟨div_nonneg (sub_nonneg.mpr ht.1) hba.le, (div_le_one hba).mpr (sub_le_sub_right ht.2 a)⟩
    refine ⟨γ₀ ∘ R, hγ₀.comp (contMDiff_iff_contDiff.mpr
      ((contDiff_id.sub contDiff_const).div_const _)).contMDiffOn hR_maps,
      by simp [R, hγ₀0], fun t ht ↦ ?_⟩
    have hLR : L (R t) = t := by dsimp only [L, R]; rw [div_mul_cancel₀ _ hba.ne', add_sub_cancel]
    simpa only [Function.comp_apply, hLR] using hγ₀f (R t) (hR_maps ht)

/-- **Kobayashi–Nomizu covering map theorem** (Vol. II, Ch. VIII, Lemma 8.1). A smooth
norm-expanding map `f : M → N` from a complete boundaryless smooth Riemannian manifold `M` into an
equidimensional Hausdorff boundaryless smooth Riemannian manifold `N` is a covering map. -/
theorem isCoveringMap_of_norm_le_norm_mfderiv [CompleteSpace M] [J.Boundaryless]
    (hdim : Module.finrank ℝ E = Module.finrank ℝ F)
    {f : M → N} (hf : ContMDiff I J ∞ f)
    (hnorm : ∀ (p : M) (v : TangentSpace I p), ‖v‖ ≤ ‖mfderiv I J f p v‖) :
    IsCoveringMap f := by
  have hloc := isLocalDiffeomorph_of_norm_le_norm_mfderiv hdim hf hnorm
  have hinj : IsLocallyInjective f := hloc.isLocalHomeomorph.isLocallyInjective
  intro y₀
  let φ := extChartAt J y₀
  obtain ⟨r, hr_pos, hr_sub⟩ :=
    Metric.mem_nhds_iff.mp (extChartAt_target_mem_nhds (I := J) y₀)
  let U : Set N := φ.source ∩ φ ⁻¹' Metric.ball (φ y₀) r
  have hUo : IsOpen U := isOpen_extChartAt_preimage' (I := J) y₀ isOpen_ball
  have hy₀U : y₀ ∈ U := ⟨mem_extChartAt_source y₀, mem_ball_self hr_pos⟩
  let rad : N → ℝ → N := fun y t ↦ φ.symm (φ y₀ + t • (φ y - φ y₀))
  have hrad_ball : ∀ y ∈ U, ∀ t ∈ Icc (0 : ℝ) 1,
      φ y₀ + t • (φ y - φ y₀) ∈ Metric.ball (φ y₀) r := fun y hy t ht ↦ by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg ht.1]
    have hyb : ‖φ y - φ y₀‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using hy.2
    exact (mul_le_mul_of_nonneg_right ht.2 (norm_nonneg _)).trans_lt (by linarith)
  have hrad_C1 : ∀ y ∈ U, ContMDiffOn 𝓘(ℝ) J 1 (rad y) (Icc 0 1) := fun y hy ↦
    (contMDiffOn_extChartAt_symm (I := J) (n := 1) y₀).comp
      (contMDiff_iff_contDiff.mpr
        (contDiff_const.add (contDiff_id.smul contDiff_const))).contMDiffOn
      fun t ht ↦ hr_sub (hrad_ball y hy t ht)
  have hrad0 : ∀ y : N, rad y 0 = y₀ := fun y ↦ by simp [rad, φ]
  have hrad1 : ∀ y ∈ U, rad y 1 = y := fun y hy ↦ by simp [rad, φ.left_inv hy.1]
  have hH_cont : Continuous (fun p : U × Icc (0 : ℝ) 1 ↦ rad p.1.val p.2.val) := by
    have hφU : Continuous (fun y : U ↦ φ y.val) :=
      ((continuousOn_extChartAt (I := J) y₀).mono inter_subset_left).domRestrict
    have hlin : Continuous (fun p : U × Icc (0 : ℝ) 1 ↦ φ y₀ + p.2.val • (φ p.1.val - φ y₀)) :=
      continuous_const.add
        ((continuous_subtypeVal.comp continuous_snd).smul
          ((hφU.comp continuous_fst).sub continuous_const))
    exact (continuousOn_extChartAt_symm (I := J) y₀).comp_continuous hlin
      fun p ↦ hr_sub (hrad_ball p.1.val p.1.property p.2.val p.2.property)
  have hex_rad : ∀ (x : f ⁻¹' {y₀}) (y : U),
      ∃ γ : ℝ → M, ContMDiffOn 𝓘(ℝ) I 1 γ (Icc 0 1) ∧ γ 0 = x.val ∧
        ∀ t ∈ Icc (0 : ℝ) 1, f (γ t) = rad y.val t := fun x y ↦
    (existsUnique_lift_of_norm_le_norm_mfderiv hdim hf hnorm (hrad_C1 y.val y.property)
      ((hrad0 y.val).trans (Set.mem_singleton_iff.mp x.property).symm)).1
  classical
  let lift : f ⁻¹' {y₀} → U → ℝ → M := fun x y ↦ (hex_rad x y).choose
  have hlift_C1 : ∀ x y, ContMDiffOn 𝓘(ℝ) I 1 (lift x y) (Icc 0 1) :=
    fun x y ↦ (hex_rad x y).choose_spec.1
  have hlift_0 : ∀ x y, lift x y 0 = x.val := fun x y ↦ (hex_rad x y).choose_spec.2.1
  have hlift_f : ∀ x y, ∀ t ∈ Icc (0 : ℝ) 1, f (lift x y t) = rad y.val t :=
    fun x y ↦ (hex_rad x y).choose_spec.2.2
  let sec : f ⁻¹' {y₀} → N → M := fun x y ↦ if hy : y ∈ U then lift x ⟨y, hy⟩ 1 else x.val
  have hsec_proj : ∀ x, ∀ y ∈ U, f (sec x y) = y := fun x y hy ↦ by
    simp only [sec, hy, ↓reduceDIte]
    rw [hlift_f x ⟨y, hy⟩ 1 (right_mem_Icc.mpr zero_le_one), hrad1 y hy]
  have hexh : ∀ p ∈ f ⁻¹' U, ∃ x : f ⁻¹' {y₀}, p = sec x (f p) := fun p hp ↦ by
    let rev : ℝ → N := fun t ↦ rad (f p) (1 - t)
    have hrev_maps : MapsTo (fun t : ℝ ↦ 1 - t) (Icc 0 1) (Icc 0 1) := fun t ht ↦
      ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have hrev_C1 : ContMDiffOn 𝓘(ℝ) J 1 rev (Icc 0 1) :=
      (hrad_C1 (f p) hp).comp
        (contMDiff_iff_contDiff.mpr (contDiff_const.sub contDiff_id)).contMDiffOn hrev_maps
    obtain ⟨⟨β, hβ_C1, hβ0, hβf⟩, -⟩ :=
      existsUnique_lift_of_norm_le_norm_mfderiv hdim hf hnorm (p₀ := p) hrev_C1
        (by simp [rev, hrad1 (f p) hp])
    let x : f ⁻¹' {y₀} := ⟨β 1, by simpa [rev, hrad0] using hβf 1 (right_mem_Icc.mpr zero_le_one)⟩
    refine ⟨x, ?_⟩
    simp only [sec, show f p ∈ U from hp, ↓reduceDIte]
    have hβrev_cont : ContinuousOn (fun t : ℝ ↦ β (1 - t)) (Icc 0 1) :=
      hβ_C1.continuousOn.comp (continuous_const.sub continuous_id).continuousOn hrev_maps
    simpa [hβ0] using eqOn_lift_of_isLocalDiffeomorph hloc isPreconnected_Icc hβrev_cont
      (hlift_C1 x ⟨f p, hp⟩).continuousOn (left_mem_Icc.mpr zero_le_one)
      (by simp [x, hlift_0])
      (fun t ht ↦ by simpa [rev] using hβf (1 - t) (hrev_maps ht))
      (hlift_f x ⟨f p, hp⟩) (right_mem_Icc.mpr zero_le_one)
  by_cases hF : (f ⁻¹' {y₀}).Nonempty
  swap
  · have : IsEmpty (f ⁻¹' {y₀}) := isEmpty_coe_sort.mpr (not_nonempty_iff_eq_empty.mp hF)
    exact IsEvenlyCovered.of_preimage_eq_empty _ (hUo.mem_nhds hy₀U)
      (eq_empty_of_forall_notMem fun p hp ↦ by
        obtain ⟨x, -⟩ := hexh p hp
        exact hF ⟨x.val, x.property⟩)
  have hsec_local : ∀ (x : f ⁻¹' {y₀}) (y₁ : U),
      ∃ (ψ : PartialDiffeomorph J I N M ∞),
        y₁.val ∈ ψ.source ∧ sec x y₁.val ∈ ψ.target ∧
        (∀ y ∈ ψ.source, f (ψ y) = y) ∧
        ∀ᶠ y in 𝓝 y₁.val, y ∈ U ∧ y ∈ ψ.source ∧ sec x y = ψ y := fun x y₁ ↦ by
    let γ := lift x y₁
    have hγ_cont : Continuous (fun s : Icc (0 : ℝ) 1 ↦ γ s.val) :=
      (hlift_C1 x y₁).continuousOn.domRestrict
    obtain ⟨δ, hδ_pos, hleb⟩ := lebesgue_number_lemma_of_metric isCompact_univ
      (fun s : Icc (0 : ℝ) 1 ↦ ((hloc (γ s.val)).localInverse.open_target).preimage hγ_cont)
      (fun s _ ↦ mem_iUnion.mpr ⟨s, mem_preimage.mpr (hloc (γ s.val)).localInverse_mem_target⟩)
    obtain ⟨n, hn⟩ := exists_nat_gt (1 / δ)
    let m : ℕ := n + 1
    have hm_posR : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.succ_pos n)
    have hstep_lt : (1 : ℝ) / m < δ := (div_lt_iff₀ hm_posR).mpr <| by
      have h1 : 1 / δ < (m : ℝ) := hn.trans (by exact_mod_cast Nat.lt_succ_self n)
      linarith [(div_lt_iff₀ hδ_pos).mp h1]
    let τ : ℕ → ℝ := fun k ↦ (k : ℝ) / m
    have hτ_mem : ∀ k ≤ m, τ k ∈ Icc (0 : ℝ) 1 := fun k hk ↦
      ⟨div_nonneg (Nat.cast_nonneg k) hm_posR.le, (div_le_one hm_posR).mpr (Nat.cast_le.mpr hk)⟩
    have hex_chart : ∀ k < m, ∃ s : Icc (0 : ℝ) 1,
        ∀ t ∈ Icc (τ k) (τ (k + 1)), γ t ∈ (hloc (γ s.val)).localInverse.target := fun k hk ↦ by
      obtain ⟨s, hs⟩ := hleb ⟨τ k, hτ_mem k hk.le⟩ (mem_univ _)
      refine ⟨s, fun t ht ↦ ?_⟩
      have ht_mem : t ∈ Icc (0 : ℝ) 1 :=
        ⟨(hτ_mem k hk.le).1.trans ht.1, ht.2.trans (hτ_mem (k + 1) hk).2⟩
      exact hs (show (⟨t, ht_mem⟩ : Icc (0 : ℝ) 1) ∈ Metric.ball ⟨τ k, hτ_mem k hk.le⟩ δ from by
        change dist t (τ k) < δ
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.1)]
        have hdiff : τ (k + 1) - τ k = 1 / (m : ℝ) := by dsimp only [τ]; push_cast; ring
        exact (sub_le_sub_right ht.2 (τ k)).trans_lt (hdiff ▸ hstep_lt))
    let center : ∀ k < m, Icc (0 : ℝ) 1 := fun k hk ↦ (hex_chart k hk).choose
    have hcenter_spec : ∀ (k : ℕ) (hk : k < m),
        ∀ t ∈ Icc (τ k) (τ (k + 1)), γ t ∈ (hloc (γ (center k hk).val)).localInverse.target :=
      fun k hk ↦ (hex_chart k hk).choose_spec
    let ψk : ∀ k < m, PartialDiffeomorph J I N M ∞ :=
      fun k hk ↦ (hloc (γ (center k hk).val)).localInverse
    have hslab : ∀ (k : ℕ) (hk : k < m), ∀ᶠ y in 𝓝 y₁.val,
        y ∈ U ∧ ∀ t ∈ Icc (τ k) (τ (k + 1)), rad y t ∈ (ψk k hk).source := fun k hk ↦ by
      let Ksub : Set (Icc (0 : ℝ) 1) := Subtype.val ⁻¹' Icc (τ k) (τ (k + 1))
      have hsub : ({y₁} : Set U) ×ˢ Ksub ⊆
          (fun p : U × Icc (0 : ℝ) 1 ↦ rad p.1.val p.2.val) ⁻¹' (ψk k hk).source := by
        rintro ⟨y, t⟩ ⟨hy, ht⟩
        rw [mem_preimage, show y = y₁ from hy, ← hlift_f x y₁ t.val t.property]
        have hγt : γ t.val ∈ (ψk k hk).target := hcenter_spec k hk t.val ht
        have hsym : (ψk k hk).toPartialEquiv.symm (γ t.val) ∈ (ψk k hk).source :=
          (ψk k hk).map_target hγt
        have hfeq : f (γ t.val) = (ψk k hk).toPartialEquiv.symm (γ t.val) := by
          have h1 := (hloc (γ (center k hk).val)).localInverse_right_inv hsym
          rwa [(ψk k hk).right_inv hγt] at h1
        exact hfeq ▸ hsym
      obtain ⟨V, _, hVo, _, hy₁V, hKV, hVW⟩ := generalized_tube_lemma isCompact_singleton
        (isClosed_Icc.preimage continuous_subtypeVal).isCompact
        ((ψk k hk).open_source.preimage hH_cont) hsub
      filter_upwards [(hUo.isOpenMap_subtypeVal V hVo).mem_nhds ⟨y₁, hy₁V rfl, rfl⟩] with y hy
      rcases hy with ⟨⟨y', hy'U⟩, hy'V, rfl⟩
      refine ⟨hy'U, fun t ht ↦ ?_⟩
      let t' : Icc (0 : ℝ) 1 := ⟨t, (hτ_mem k hk.le).1.trans ht.1, ht.2.trans (hτ_mem (k + 1) hk).2⟩
      exact hVW (a := (⟨y', hy'U⟩, t')) ⟨hy'V, hKV (show t' ∈ Ksub from ht)⟩
    have hind : ∀ (k : ℕ) (hk : 1 ≤ k) (hkm : k ≤ m),
        ∀ᶠ y in 𝓝 y₁.val,
          ∃ hyU : y ∈ U, rad y (τ k) ∈ (ψk (k - 1) (by omega)).source ∧
            lift x ⟨y, hyU⟩ (τ k) = (ψk (k - 1) (by omega)) (rad y (τ k)) := by
      intro k hk hkm
      induction k with
      | zero => exact absurd hk (by decide)
      | succ j ih =>
        have hjm : j < m := hkm
        have hprev_in_tgt : ∀ᶠ y in 𝓝 y₁.val,
            ∃ hyU : y ∈ U, lift x ⟨y, hyU⟩ (τ j) ∈ (ψk j hjm).target := by
          rcases Nat.eq_zero_or_pos j with rfl | hjpos
          · filter_upwards [hUo.mem_nhds y₁.property] with y hyU
            refine ⟨hyU, ?_⟩
            rw [show τ 0 = 0 by simp [τ], hlift_0]
            simpa only [γ, hlift_0] using hcenter_spec 0 hjm 0 (by simp [τ, hm_posR.le])
          · let ψprev := ψk (j - 1) (by omega)
            have hrad_cont : ContinuousAt (fun y : N ↦ rad y (τ j)) y₁.val := by
              have hcomp : Continuous (fun y : U ↦ rad y.val (τ j)) :=
                hH_cont.comp (continuous_id.prodMk
                  (continuous_const (y := (⟨τ j, hτ_mem j hjm.le⟩ : Icc (0 : ℝ) 1))))
              exact (continuousOn_iff_continuous_domRestrict.mpr hcomp).continuousAt
                (hUo.mem_nhds y₁.property)
            have hτ_end : τ j ∈ Icc (τ (j - 1)) (τ (j - 1 + 1)) :=
              ⟨div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le j 1)) hm_posR.le,
                le_of_eq (congrArg τ (Nat.sub_add_cancel hjpos).symm)⟩
            have hval_y1 : ψprev (rad y₁.val (τ j)) = γ (τ j) := by
              rw [← hlift_f x y₁ (τ j) (hτ_mem j hjm.le)]
              exact (hloc (γ (center (j - 1) (by omega)).val)).localInverse_left_inv
                (hcenter_spec (j - 1) (by omega) (τ j) hτ_end)
            have hcont_comp : ContinuousAt (fun y : N ↦ ψprev (rad y (τ j))) y₁.val :=
              ContinuousAt.comp (g := ⇑ψprev) (f := fun y : N ↦ rad y (τ j))
                ((ψprev.contMDiffOn_toFun.continuousOn).continuousAt
                  (ψprev.open_source.mem_nhds
                    ((hslab (j - 1) (by omega)).self_of_nhds.2 (τ j) hτ_end))) hrad_cont
            have hmem_tgt : ∀ᶠ y in 𝓝 y₁.val, ψprev (rad y (τ j)) ∈ (ψk j hjm).target :=
              hcont_comp.preimage_mem_nhds ((ψk j hjm).open_target.mem_nhds (by
                rw [hval_y1]
                exact hcenter_spec j hjm (τ j) ⟨le_rfl,
                  div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.le_succ j)) hm_posR.le⟩))
            filter_upwards [ih hjpos hjm.le, hmem_tgt] with y ⟨hyU, _, heq⟩ htgt
            exact ⟨hyU, heq.symm ▸ htgt⟩
        filter_upwards [hprev_in_tgt, hslab j hjm] with y ⟨hyU, htgt⟩ ⟨_, hrad_slab⟩
        have hstep : τ j ≤ τ (j + 1) :=
          div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.le_succ j)) hm_posR.le
        have hτ_sub : Icc (τ j) (τ (j + 1)) ⊆ Icc (0 : ℝ) 1 :=
          Icc_subset_Icc (hτ_mem j hjm.le).1 (hτ_mem (j + 1) hkm).2
        refine ⟨hyU, hrad_slab (τ (j + 1)) ⟨hstep, le_rfl⟩,
          eqOn_lift_of_isLocalDiffeomorph hloc isPreconnected_Icc
            ((hlift_C1 x ⟨y, hyU⟩).continuousOn.mono hτ_sub)
            ((ψk j hjm).contMDiffOn_toFun.continuousOn.comp
              ((hrad_C1 y hyU).continuousOn.mono hτ_sub) hrad_slab)
            ⟨le_rfl, hstep⟩ (by
              simp only [Function.comp_apply]
              rw [← hlift_f x ⟨y, hyU⟩ (τ j) (hτ_mem j hjm.le)]
              exact ((hloc (γ (center j hjm).val)).localInverse_left_inv htgt).symm)
            (fun t ht ↦ hlift_f x ⟨y, hyU⟩ t (hτ_sub ht))
            (fun t ht ↦ (hloc (γ (center j hjm).val)).localInverse_right_inv (hrad_slab t ht))
            ⟨hstep, le_rfl⟩⟩
    let ψ_last := ψk (m - 1) (by omega)
    have hsec_eq : ∀ᶠ y in 𝓝 y₁.val, y ∈ U ∧ y ∈ ψ_last.source ∧ sec x y = ψ_last y := by
      filter_upwards [hind m (Nat.succ_le_succ (Nat.zero_le n)) le_rfl] with y ⟨hyU, hsrc, heq⟩
      rw [show τ m = 1 from div_self hm_posR.ne', hrad1 y hyU] at hsrc heq
      exact ⟨hyU, hsrc, by simp only [sec, hyU, ↓reduceDIte]; exact heq⟩
    have hy1_spec := hsec_eq.self_of_nhds
    exact ⟨ψ_last, hy1_spec.2.1, hy1_spec.2.2 ▸ ψ_last.map_source hy1_spec.2.1,
      fun y hy ↦ (hloc (γ (center (m - 1) (by omega)).val)).localInverse_right_inv hy, hsec_eq⟩
  have hsec_cont : ∀ x : f ⁻¹' {y₀}, ContinuousOn (sec x) U := fun x y₁ hy₁ ↦ by
    obtain ⟨ψ, hy₁_src, _, _, hev⟩ := hsec_local x ⟨y₁, hy₁⟩
    exact (((ψ.contMDiffOn_toFun.continuousOn).continuousAt
      (ψ.open_source.mem_nhds hy₁_src)).congr (hev.mono fun _ hy ↦ hy.2.2.symm)).continuousWithinAt
  have hsec_open : ∀ x : f ⁻¹' {y₀}, IsOpen (sec x '' U) := fun x ↦ by
    rw [isOpen_iff_mem_nhds]
    rintro _ ⟨y₁, hy₁, rfl⟩
    obtain ⟨ψ, _, _, _, hev⟩ := hsec_local x ⟨y₁, hy₁⟩
    obtain ⟨W, hW_sub, hWo, hy₁W⟩ := mem_nhds_iff.mp hev
    refine mem_nhds_iff.mpr ⟨ψ '' W, ?_,
      ψ.toOpenPartialHomeomorph.isOpen_image_of_subset_source hWo fun y hy ↦ (hW_sub hy).2.1,
      ⟨y₁, hy₁W, (hW_sub hy₁W).2.2.symm⟩⟩
    rintro _ ⟨y, hyW, rfl⟩; exact ⟨y, (hW_sub hyW).1, (hW_sub hyW).2.2⟩
  have : DiscreteTopology (f ⁻¹' {y₀}) := (hinj.isDiscrete_preimage_singleton y₀).to_subtype
  have : Nonempty (N → M) := ⟨fun _ ↦ hF.some⟩
  have : Nonempty (f ⁻¹' {y₀}) := hF.to_subtype
  refine IsEvenlyCovered.of_trivialization
    (t := hUo.trivializationDiscrete (fun x : f ⁻¹' {y₀} ↦ sec x '' U) U
      (fun x W hWV ↦ ⟨fun hW ↦ (hf.continuous.isOpen_preimage W hW).inter (hsec_open x),
        fun hW ↦ ?_⟩)
      (fun x ↦ (LeftInvOn.rightInvOn_image (hsec_proj x)).injOn)
      (fun x y hy ↦ ⟨sec x y, mem_image_of_mem _ hy, hsec_proj x y hy⟩) ?_ ?_) hy₀U
  · convert (hsec_cont x).isOpen_inter_preimage hUo hW using 1
    ext y; constructor
    · intro hy; exact ⟨hWV hy, by rwa [mem_preimage, hsec_proj x y (hWV hy)],
        mem_image_of_mem _ (hWV hy)⟩
    · rintro ⟨hyU, hyW, -⟩; rwa [mem_preimage, hsec_proj x y hyU] at hyW
  · intro x₁ x₂ hx
    refine disjoint_left.mpr ?_
    rintro p ⟨y, hyU, rfl⟩ ⟨z, hzU, hzy⟩
    obtain rfl : z = y := by rw [← hsec_proj x₂ z hzU, hzy, hsec_proj x₁ y hyU]
    refine hx (Subtype.ext ?_)
    have heq1 : lift x₁ ⟨z, hzU⟩ 1 = lift x₂ ⟨z, hzU⟩ 1 := by
      simpa only [sec, hzU, ↓reduceDIte] using hzy.symm
    simpa only [hlift_0] using eqOn_lift_of_isLocalDiffeomorph hloc isPreconnected_Icc
      (hlift_C1 x₁ ⟨z, hzU⟩).continuousOn (hlift_C1 x₂ ⟨z, hzU⟩).continuousOn
      (right_mem_Icc.mpr zero_le_one) heq1 (hlift_f x₁ ⟨z, hzU⟩) (hlift_f x₂ ⟨z, hzU⟩)
      (left_mem_Icc.mpr zero_le_one)
  · intro p hp; obtain ⟨x, hx⟩ := hexh p hp; exact mem_iUnion.mpr ⟨x, f p, hp, hx.symm⟩

/-- **Surjectivity of norm-expanding maps.** A smooth norm-expanding map from a nonempty complete
boundaryless smooth Riemannian manifold `M` into an equidimensional preconnected Hausdorff
boundaryless smooth Riemannian manifold `N` is surjective. -/
theorem surjective_of_norm_le_norm_mfderiv
    [Nonempty M] [CompleteSpace M] [J.Boundaryless] [PreconnectedSpace N]
    (hdim : Module.finrank ℝ E = Module.finrank ℝ F)
    {f : M → N} (hf : ContMDiff I J ∞ f)
    (hnorm : ∀ (p : M) (v : TangentSpace I p), ‖v‖ ≤ ‖mfderiv I J f p v‖) :
    Function.Surjective f := by
  have hcov := isCoveringMap_of_norm_le_norm_mfderiv hdim hf hnorm
  have hclosed : IsClosed (Set.range f) := by
    rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
    intro y hy
    obtain ⟨_, U, hyU, hUo, _, H, _⟩ := hcov y
    refine mem_nhds_iff.mpr ⟨U, fun z hz ↦ ?_, hUo, hyU⟩
    rintro ⟨x, rfl⟩
    exact hy ⟨(H ⟨x, hz⟩).2.val, (H ⟨x, hz⟩).2.property⟩
  exact Set.range_eq_univ.mp <|
    (isClopen_iff.mp ⟨hclosed, hcov.isOpenMap.isOpen_range⟩).resolve_left
      (Set.Nonempty.ne_empty ⟨f (Classical.arbitrary M), mem_range_self _⟩)

/-- **Global diffeomorphism over a simply connected target.** A smooth norm-expanding map from a
connected complete boundaryless smooth Riemannian manifold `M` into an equidimensional simply
connected Hausdorff boundaryless smooth Riemannian manifold `N` upgrades to a global `C^∞`
diffeomorphism. -/
theorem diffeomorph_of_norm_le_norm_mfderiv
    [ConnectedSpace M] [CompleteSpace M] [J.Boundaryless] [SimplyConnectedSpace N]
    (hdim : Module.finrank ℝ E = Module.finrank ℝ F)
    {f : M → N} (hf : ContMDiff I J ∞ f)
    (hnorm : ∀ (p : M) (v : TangentSpace I p), ‖v‖ ≤ ‖mfderiv I J f p v‖) :
    ∃ Φ : M ≃ₘ^∞⟮I, J⟯ N, ⇑Φ = f := by
  have : LocallyPathConnectedSpace M := I.locallyPathConnectedSpace_of_chartedSpace M
  have : PathConnectedSpace M := PathConnectedSpace.of_locallyPathConnectedSpace
  have hloc := isLocalDiffeomorph_of_norm_le_norm_mfderiv hdim hf hnorm
  have hbij : Function.Bijective f :=
    ⟨(isCoveringMap_of_norm_le_norm_mfderiv hdim hf hnorm).injective,
      surjective_of_norm_le_norm_mfderiv hdim hf hnorm⟩
  exact ⟨hloc.diffeomorphOfBijective hbij, hloc.coe_diffeomorphOfBijective hbij⟩

/-- **Global Riemannian isometry from a local Riemannian isometry.** Every local Riemannian
isometry from a connected complete boundaryless smooth Riemannian manifold `M` into a simply
connected Hausdorff boundaryless smooth Riemannian manifold `N` is a global smooth Riemannian
isometry. -/
theorem riemannianIsometry_of_isLocalRiemannianIsometry
    [ConnectedSpace M] [CompleteSpace M] [J.Boundaryless] [SimplyConnectedSpace N]
    {f : M → N} (hf : IsLocalRiemannianIsometry I J f) :
    ∃ Φ : TauCeti.RiemannianIsometry I J M N, ⇑Φ = f := by
  let x₀ : M := Classical.arbitrary M
  obtain ⟨e, -⟩ := hf.isInvertible_mfderiv x₀
  have hdim : Module.finrank ℝ E = Module.finrank ℝ F := by
    rw [← TauCeti.finrank_tangentSpace (I := I) x₀, ← TauCeti.finrank_tangentSpace (I := J) (f x₀)]
    exact e.toLinearEquiv.finrank_eq
  have hnorm : ∀ (p : M) (v : TangentSpace I p), ‖v‖ ≤ ‖mfderiv I J f p v‖ := fun p v ↦ by
    rw [norm_eq_sqrt_real_inner, norm_eq_sqrt_real_inner, hf.inner_mfderiv]
  obtain ⟨Φ, hΦ⟩ := diffeomorph_of_norm_le_norm_mfderiv hdim hf.contMDiff hnorm
  have hinner : ∀ (g : M → N), g = f → ∀ (x : M) (v w : TangentSpace I x),
      inner ℝ (mfderiv I J g x v) (mfderiv I J g x w) = inner ℝ v w := by
    rintro g rfl; exact hf.inner_mfderiv
  exact ⟨⟨Φ, hinner Φ hΦ⟩, hΦ⟩

omit [IsRiemannianManifold I M] [T2Space N]
  [IsContMDiffRiemannianBundle J ∞ F (fun y : N ↦ TangentSpace J y)] in
/-- Helper turning a smooth conformal map `Ψ : M → N` with pullback `ρ² g_M` into a local
Riemannian isometry out of `WithMetric (ρ² g_M)`. -/
private lemma isLocalRiemannianIsometry_comp_ofWithMetric_of_pullback_eq_sq
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    (hdim : Module.finrank ℝ E = Module.finrank ℝ F)
    {Ψ : M → N} (hΨ : ContMDiff I J ∞ Ψ)
    {ρ : M → ℝ} (hρ : ContMDiff I 𝓘(ℝ) ∞ ρ) (hρ_pos : ∀ x, 0 < ρ x)
    (hconf : ∀ (x : M) (v w : TangentSpace I x),
      inner ℝ (mfderiv I J Ψ x v) (mfderiv I J Ψ x w) = ρ x ^ 2 * inner ℝ v w) :
    let g := ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle
      (IB := I) (n := ∞) (F := E) (V := fun x : M ↦ TangentSpace I x)
    let g_conf := g.rescale (fun x ↦ ρ x ^ 2) (hρ.pow 2) (fun x ↦ sq_pos_of_pos (hρ_pos x))
    IsLocalRiemannianIsometry I J (Ψ ∘ (WithMetric.ofWithMetric : WithMetric g_conf → M)) := by
  intro g g_conf
  have hsm : ContMDiff I J ∞ (Ψ ∘ (WithMetric.ofWithMetric : WithMetric g_conf → M)) :=
    hΨ.comp WithMetric.contMDiff_ofWithMetric
  have hinner : ∀ (x : WithMetric g_conf) (v w : TangentSpace I x),
      inner ℝ (mfderiv I J (Ψ ∘ WithMetric.ofWithMetric) x v)
        (mfderiv I J (Ψ ∘ WithMetric.ofWithMetric) x w) = inner ℝ v w := fun x v w ↦ by
    rw [WithMetric.mfderiv_comp_ofWithMetric, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.comp_apply, hconf, WithMetric.inner_rescale (g := g),
      ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle_inner]
    rfl
  refine ⟨hsm, fun x ↦ ?_, hinner⟩
  have hnorm : ∀ (p : WithMetric g_conf) (v : TangentSpace I p),
      ‖v‖ ≤ ‖mfderiv I J (Ψ ∘ WithMetric.ofWithMetric) p v‖ := fun p v ↦ by
    rw [norm_eq_sqrt_real_inner, norm_eq_sqrt_real_inner, hinner]
  exact ((isLocalDiffeomorph_of_norm_le_norm_mfderiv hdim hsm hnorm) x).isInvertible_mfderiv
    (by simp)

/-- **Global conformal diffeomorphism under the Aviles–McOwen decay bound.** Combining Parts 1 and
2, if `(M, g_M)` is connected and complete, `N` is simply connected, `Ψ : M → N` satisfies
`⟪dΨ v, dΨ w⟫ = ρ(x)² ⟪v, w⟫`, and `ρ(p) ≥ C / (dist o p * log (dist o p))` outside a ball around
`o`, then `Ψ` is a global `C^∞` diffeomorphism. -/
theorem conformalDiffeomorph_of_pullback_eq_sq
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    [ConnectedSpace M] [CompleteSpace M] [J.Boundaryless] [SimplyConnectedSpace N]
    (hdim : Module.finrank ℝ E = Module.finrank ℝ F)
    {Ψ : M → N} (hΨ : ContMDiff I J ∞ Ψ)
    {ρ : M → ℝ} (hρ : ContMDiff I 𝓘(ℝ) ∞ ρ) (hρ_pos : ∀ x, 0 < ρ x)
    (hconf : ∀ (x : M) (v w : TangentSpace I x),
      inner ℝ (mfderiv I J Ψ x v) (mfderiv I J Ψ x w) = ρ x ^ 2 * inner ℝ v w)
    (o : M) {C R₀ : ℝ} (hC : 0 < C) (hR₀ : 1 < R₀)
    (hbound : ∀ p : M, R₀ ≤ dist o p → C / (dist o p * Real.log (dist o p)) ≤ ρ p) :
    ∃ Φ : M ≃ₘ^∞⟮I, J⟯ N, ⇑Φ = Ψ := by
  let g := ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle
    (IB := I) (n := ∞) (F := E) (V := fun x : M ↦ TangentSpace I x)
  let g_conf := g.rescale (fun x ↦ ρ x ^ 2) (hρ.pow 2) (fun x ↦ sq_pos_of_pos (hρ_pos x))
  let _ : MetricSpace (WithMetric g_conf) := withMetricMetricSpace (I := I) g_conf
  have _ : IsRiemannianManifold I (WithMetric g_conf) := ⟨fun _ _ ↦ rfl⟩
  have : ConnectedSpace (WithMetric g_conf) :=
    { isPreconnected_univ := (WithMetric.homeomorph g_conf).symm.surjective.range_eq ▸
        isPreconnected_range (WithMetric.homeomorph g_conf).symm.continuous
      toNonempty := ⟨WithMetric.toWithMetric g_conf o⟩ }
  have _ : CompleteSpace (WithMetric g_conf) :=
    completeSpace_withMetric_rescale_sq_of_inv_mul_log_le hρ hρ_pos o hC hR₀ hbound
  obtain ⟨Φ, hΦ⟩ := riemannianIsometry_of_isLocalRiemannianIsometry
    (isLocalRiemannianIsometry_comp_ofWithMetric_of_pullback_eq_sq hdim hΨ hρ hρ_pos hconf)
  refine ⟨(WithMetric.diffeomorph g_conf ∞).symm.trans Φ.toDiffeomorph, funext fun x ↦ ?_⟩
  rw [Diffeomorph.coe_trans, Function.comp_apply, WithMetric.coe_diffeomorph_symm]
  exact (congrFun hΦ (WithMetric.toWithMetric g_conf x)).trans (by simp)

/-- **Global conformal diffeomorphism under a uniform positive lower bound.** Combining Parts 1 and
2, if `(M, g_M)` is connected and complete, `N` is simply connected, `Ψ : M → N` satisfies
`⟪dΨ v, dΨ w⟫ = ρ(x)² ⟪v, w⟫`, and `ρ ≥ c > 0` everywhere, then `Ψ` is a global `C^∞`
diffeomorphism. -/
theorem conformalDiffeomorph_of_pullback_eq_sq_of_le
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    [ConnectedSpace M] [CompleteSpace M] [J.Boundaryless] [SimplyConnectedSpace N]
    (hdim : Module.finrank ℝ E = Module.finrank ℝ F)
    {Ψ : M → N} (hΨ : ContMDiff I J ∞ Ψ)
    {ρ : M → ℝ} (hρ : ContMDiff I 𝓘(ℝ) ∞ ρ) (hρ_pos : ∀ x, 0 < ρ x)
    (hconf : ∀ (x : M) (v w : TangentSpace I x),
      inner ℝ (mfderiv I J Ψ x v) (mfderiv I J Ψ x w) = ρ x ^ 2 * inner ℝ v w)
    {c : ℝ} (hc_pos : 0 < c) (hc : ∀ x, c ≤ ρ x) :
    ∃ Φ : M ≃ₘ^∞⟮I, J⟯ N, ⇑Φ = Ψ :=
  conformalDiffeomorph_of_pullback_eq_sq hdim hΨ hρ hρ_pos hconf (Classical.arbitrary M) hc_pos
    (Real.one_lt_exp_iff.mpr one_pos) fun p hp ↦
    (div_mul_log_le_self_of_exp_one_le hc_pos hp).trans (hc p)

end LiftingAndCovering

section TargetCompleteness

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [IsRiemannianManifold I M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'} [J.Boundaryless]
  {N : Type*} [MetricSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
  [IsContMDiffRiemannianBundle J ∞ F (fun y : N ↦ TangentSpace J y)]
  [IsRiemannianManifold J N]

/-- **Completeness of the target under a norm-expanding map** (Kobayashi–Nomizu). If `M` is
nonempty and complete and `f : M → N` is a smooth norm-expanding map into an equidimensional
boundaryless smooth Riemannian manifold `N`, then `N` is complete. -/
theorem completeSpace_of_norm_le_norm_mfderiv [Nonempty M] [CompleteSpace M]
    (hdim : Module.finrank ℝ E = Module.finrank ℝ F)
    {f : M → N} (hf : ContMDiff I J ∞ f)
    (hnorm : ∀ (p : M) (v : TangentSpace I p), ‖v‖ ≤ ‖mfderiv I J f p v‖) :
    CompleteSpace N := by
  have hloc := isLocalDiffeomorph_of_norm_le_norm_mfderiv hdim hf hnorm
  obtain ⟨p₀⟩ := ‹Nonempty M›
  let q₀ : N := f p₀
  rw [TauCeti.Manifold.completeSpace_iff_isGeodesicallyCompleteAt (I := J) q₀,
    ← TauCeti.Manifold.expDomain_eq_univ_iff]
  apply eq_univ_of_forall; intro v
  rw [TauCeti.Manifold.mem_expDomain_iff]
  have hnot_bddAbove : ∀ w : TangentSpace J q₀,
      ¬ BddAbove (TauCeti.Manifold.geodesicInterval J N q₀ w) := fun w hbdd ↦ by
    let γ := TauCeti.Manifold.maximalGeodesic J N q₀ w
    let D := TauCeti.Manifold.geodesicInterval J N q₀ w
    have h0D : (0 : ℝ) ∈ D := TauCeti.Manifold.zero_mem_geodesicInterval
    have hlub : IsLUB D (sSup D) := isLUB_csSup ⟨0, h0D⟩ hbdd
    let b := sSup D
    have hb_pos : 0 < b := by
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp TauCeti.Manifold.isOpen_geodesicInterval 0 h0D
      have hmem : ε / 2 ∈ D := hball (by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hε)]
        exact half_lt_self hε)
      exact (half_pos hε).trans_le (le_csSup hbdd hmem)
    have hIco_sub : Ico 0 b ⊆ D := fun t ht ↦ by
      obtain ⟨t', ht'D, htt'⟩ := exists_lt_of_lt_csSup ⟨0, h0D⟩ ht.2
      exact TauCeti.Manifold.ordConnected_geodesicInterval.out h0D ht'D ⟨ht.1, htt'.le⟩
    have hgeo := TauCeti.Manifold.isGeodesicCurveOnFrom_maximalGeodesic (I := J) (M := N) q₀ w
    have hex_lift : ∀ t ∈ Ico (0 : ℝ) b, ∃ η : ℝ → M,
        ContMDiffOn 𝓘(ℝ) I 1 η (Icc 0 t) ∧ η 0 = p₀ ∧ ∀ s ∈ Icc 0 t, f (η s) = γ s :=
      fun t ht ↦ exists_lift_Icc_of_norm_le_norm_mfderiv hdim hf hnorm ht.1
        ((hgeo.isGeodesicCurveOn.contMDiffOn.mono
          (fun (s : ℝ) (hs : s ∈ Icc 0 t) ↦ hIco_sub ⟨hs.1, hs.2.trans_lt ht.2⟩)).of_le
          (by norm_num)) hgeo.base_eq
    classical
    let Γ : ℝ → M := fun t ↦ if ht : t ∈ Ico (0 : ℝ) b then (hex_lift t ht).choose t else p₀
    have hΓ_eq : ∀ {t : ℝ} (ht : t ∈ Ico (0 : ℝ) b) {η : ℝ → M},
        ContMDiffOn 𝓘(ℝ) I 1 η (Icc 0 t) → η 0 = p₀ → (∀ s ∈ Icc 0 t, f (η s) = γ s) →
        EqOn Γ η (Icc 0 t) := fun {t} ht η hη hη0 hηf s hs ↦ by
      have hs_mem : s ∈ Ico (0 : ℝ) b := ⟨hs.1, hs.2.trans_lt ht.2⟩
      simp only [Γ, hs_mem, ↓reduceDIte]
      have hspec := (hex_lift s hs_mem).choose_spec
      exact eqOn_lift_of_isLocalDiffeomorph hloc isPreconnected_Icc hspec.1.continuousOn
        (hη.continuousOn.mono (Icc_subset_Icc_right hs.2))
        (left_mem_Icc.mpr hs.1) (hspec.2.1.trans hη0.symm) hspec.2.2
        (fun r hr ↦ hηf r ⟨hr.1, hr.2.trans hs.2⟩) (right_mem_Icc.mpr hs.1)
    have hΓ_sm : ∀ t ∈ Ioo (0 : ℝ) b, ContMDiffAt 𝓘(ℝ) I 1 Γ t := fun t ht ↦ by
      let t' := (t + b) / 2
      have htt' : t < t' := by dsimp only [t']; linarith [ht.2]
      have ht'_mem : t' ∈ Ico (0 : ℝ) b :=
        ⟨by dsimp only [t']; linarith [ht.1, ht.2], by dsimp only [t']; linarith [ht.2]⟩
      obtain ⟨η, hη, hη0, hηf⟩ := hex_lift t' ht'_mem
      exact (hη.contMDiffAt (Icc_mem_nhds ht.1 htt')).congr_of_eventuallyEq <|
        Filter.eventually_of_mem (Ioo_mem_nhds ht.1 htt') fun s hs ↦
          hΓ_eq ht'_mem hη hη0 hηf ⟨hs.1.le, hs.2.le⟩
    have hΓ_proj : ∀ t ∈ Ico (0 : ℝ) b, f (Γ t) = γ t := fun t ht ↦ by
      obtain ⟨η, hη, hη0, hηf⟩ := hex_lift t ht
      rw [hΓ_eq ht hη hη0 hηf (right_mem_Icc.mpr ht.1)]
      exact hηf t (right_mem_Icc.mpr ht.1)
    have hΓ_lip : LipschitzOnWith ‖w‖₊ Γ (Ioo 0 b) := by
      refine IsRiemannianManifold.lipschitzOnWith_of_norm_curveVelocity_le ordConnected_Ioo
        hΓ_sm fun t ht ↦ ?_
      have hfg : (f ∘ Γ) =ᶠ[𝓝 t] γ :=
        Filter.eventually_of_mem (Ioo_mem_nhds ht.1 ht.2) fun s hs ↦ hΓ_proj s ⟨hs.1.le, hs.2⟩
      have hspeed : ‖TauCeti.Manifold.curveVelocityWithin J γ D t‖ = ‖w‖ := by
        rw [hgeo.isGeodesicCurveOn.norm_curveVelocityWithin_eq
          TauCeti.Manifold.isPreconnected_geodesicInterval (hIco_sub ⟨ht.1.le, ht.2⟩) h0D]
        exact congrArg (fun z : TangentBundle J N ↦ ‖z.snd‖) hgeo.initial_eq
      exact (norm_curveVelocity_le_of_eventuallyEq_comp hf hnorm
        ((hΓ_sm t ht).mdifferentiableAt one_ne_zero) hfg
        (TauCeti.Manifold.isOpen_geodesicInterval.mem_nhds (hIco_sub ⟨ht.1.le, ht.2⟩))).trans_eq
        hspeed
    have htb : TotallyBounded (Γ '' Ioo 0 b) := by
      have huniv : TotallyBounded (univ : Set (Ioo (0 : ℝ) b)) := by
        simpa using totallyBounded_preimage
          (f := (Subtype.val : Ioo (0 : ℝ) b → ℝ)) isUniformEmbedding_subtypeVal.isUniformInducing
          ((isCompact_Icc (a := (0 : ℝ)) (b := b)).totallyBounded.subset Ioo_subset_Icc_self)
      simpa using huniv.image hΓ_lip.to_restrict.uniformContinuous
    have hKN : IsCompact (f '' closure (Γ '' Ioo 0 b)) :=
      (isCompact_iff_totallyBounded_isComplete.mpr ⟨htb.closure, isClosed_closure.isComplete⟩).image
        hf.continuous
    obtain ⟨t, ht_not, ht_mem⟩ :=
      ((TauCeti.Manifold.eventually_notMem_nhdsLT_maximalGeodesic hlub hKN).and
        (Filter.eventually_iff.mpr (Ioo_mem_nhdsLT hb_pos))).exists
    exact ht_not ⟨Γ t, subset_closure (mem_image_of_mem Γ ht_mem),
      hΓ_proj t ⟨ht_mem.1.le, ht_mem.2⟩⟩
  have hup : ¬ BddAbove (TauCeti.Manifold.geodesicInterval J N q₀ v) := hnot_bddAbove v
  have hlow : ¬ BddBelow (TauCeti.Manifold.geodesicInterval J N q₀ v) := fun ⟨a, ha⟩ ↦
    hnot_bddAbove (-v) ⟨-a, fun t ht ↦ by
      rw [← neg_one_smul ℝ v] at ht
      have hneg := (TauCeti.Manifold.mem_geodesicInterval_smul_iff (I := J) (M := N)
        (p := q₀) (v := v) (a := (-1 : ℝ)) (by norm_num) (t := t)).mp ht
      rw [neg_one_mul] at hneg; linarith [ha hneg]⟩
  rw [← TauCeti.Manifold.maximalIntegralCurveInterval_geodesicSpray] at hup hlow ⊢
  rw [maximalIntegralCurveInterval_eq_univ_of_not_bddAbove_not_bddBelow hup hlow]
  exact mem_univ 1

/-- **Completeness of the target under a conformal map with Aviles–McOwen decay.** If `(M, g_M)`
is preconnected and complete, `Ψ : M → N` satisfies `⟪dΨ v, dΨ w⟫ = ρ(x)² ⟪v, w⟫`, and
`ρ(p) ≥ C / (dist o p * log (dist o p))` outside a ball around `o`, then `N` is complete. -/
theorem completeSpace_of_pullback_eq_sq
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    [PreconnectedSpace M] [CompleteSpace M]
    (hdim : Module.finrank ℝ E = Module.finrank ℝ F)
    {Ψ : M → N} (hΨ : ContMDiff I J ∞ Ψ)
    {ρ : M → ℝ} (hρ : ContMDiff I 𝓘(ℝ) ∞ ρ) (hρ_pos : ∀ x, 0 < ρ x)
    (hconf : ∀ (x : M) (v w : TangentSpace I x),
      inner ℝ (mfderiv I J Ψ x v) (mfderiv I J Ψ x w) = ρ x ^ 2 * inner ℝ v w)
    (o : M) {C R₀ : ℝ} (hC : 0 < C) (hR₀ : 1 < R₀)
    (hbound : ∀ p : M, R₀ ≤ dist o p → C / (dist o p * Real.log (dist o p)) ≤ ρ p) :
    CompleteSpace N := by
  let g := ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle
    (IB := I) (n := ∞) (F := E) (V := fun x : M ↦ TangentSpace I x)
  let g_conf := g.rescale (fun x ↦ ρ x ^ 2) (hρ.pow 2) (fun x ↦ sq_pos_of_pos (hρ_pos x))
  let _ : MetricSpace (WithMetric g_conf) := withMetricMetricSpace (I := I) g_conf
  have _ : IsRiemannianManifold I (WithMetric g_conf) := ⟨fun _ _ ↦ rfl⟩
  have : Nonempty (WithMetric g_conf) := ⟨WithMetric.toWithMetric g_conf o⟩
  have _ : CompleteSpace (WithMetric g_conf) :=
    completeSpace_withMetric_rescale_sq_of_inv_mul_log_le hρ hρ_pos o hC hR₀ hbound
  have hiso := isLocalRiemannianIsometry_comp_ofWithMetric_of_pullback_eq_sq hdim hΨ hρ hρ_pos hconf
  refine completeSpace_of_norm_le_norm_mfderiv hdim hiso.contMDiff fun p v ↦ ?_
  rw [norm_eq_sqrt_real_inner, norm_eq_sqrt_real_inner, hiso.inner_mfderiv]

/-- **Completeness of the target under a conformal map with uniform positive lower bound.** If
`(M, g_M)` is nonempty, preconnected, and complete, `Ψ : M → N` satisfies
`⟪dΨ v, dΨ w⟫ = ρ(x)² ⟪v, w⟫`, and `ρ ≥ c > 0`, then `N` is complete. -/
theorem completeSpace_of_pullback_eq_sq_of_le
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    [Nonempty M] [PreconnectedSpace M] [CompleteSpace M]
    (hdim : Module.finrank ℝ E = Module.finrank ℝ F)
    {Ψ : M → N} (hΨ : ContMDiff I J ∞ Ψ)
    {ρ : M → ℝ} (hρ : ContMDiff I 𝓘(ℝ) ∞ ρ) (hρ_pos : ∀ x, 0 < ρ x)
    (hconf : ∀ (x : M) (v w : TangentSpace I x),
      inner ℝ (mfderiv I J Ψ x v) (mfderiv I J Ψ x w) = ρ x ^ 2 * inner ℝ v w)
    {c : ℝ} (hc_pos : 0 < c) (hc : ∀ x, c ≤ ρ x) :
    CompleteSpace N :=
  completeSpace_of_pullback_eq_sq hdim hΨ hρ hρ_pos hconf (Classical.arbitrary M) hc_pos
    (Real.one_lt_exp_iff.mpr one_pos) fun p hp ↦
    (div_mul_log_le_self_of_exp_one_le hc_pos hp).trans (hc p)

end TargetCompleteness

end KobayashiNomizu

end RiemannianGeometry

end

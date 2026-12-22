module

public import PaperLib.Geometry.Convex.MixedVolume.SupportCalculus
public import TauCeti.MeasureTheory.Constructions.HaarToSphere

import Mathlib.Analysis.Convex.Measure
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.Calculus.ParametricIntegral.Basic
import TauCeti.Analysis.SpecialFunctions.SmoothTransition

/-!
# Smooth (`C²_+`) Mollification Density and $n$-Dimensional Radial Volume

Hausdorff-metric density of `C²_+` convex bodies via homogeneous radial mollification and the
$n$-dimensional radial volume integral formula on `EuclideanSpace ℝ (Fin n)`. Re-exports the
support-function calculus and `C²_+` API from
`PaperLib.Geometry.Convex.MixedVolume.SupportCalculus`.

## Main declarations

- `ConvexBody.exists_isC2Plus_dist_lt`: density of `C²_+` convex bodies in the Hausdorff metric on
  `EuclideanSpace ℝ (Fin n)`.
- `ConvexBody.IsC2Plus.volume_real_eq_integral_det_tangentialHessian`: $n$-dimensional radial
  volume integral formula (any `C²_+` body translates via `(-x₀) +ᵥ K` to contain `0` in its
  interior).
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal Gradient Matrix Pointwise RealInnerProductSpace

namespace ConvexBody

/-! ### Section 1: Density of `C²_+` convex bodies via homogeneous radial mollification -/

section Density

private abbrev En (n : ℕ) := EuclideanSpace ℝ (Fin n)

private lemma sphere_val_ne_zero {E : Type*} [NormedAddCommGroup E] (u : Metric.sphere (0 : E) 1) :
    (u : E) ≠ 0 := fun h0 ↦ by
  have := norm_eq_of_mem_sphere u; rw [h0, norm_zero] at this; norm_num at this

private lemma norm_inv_smul_eq_one {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E}
    (hx : x ≠ 0) : ‖‖x‖⁻¹ • x‖ = 1 := by
  rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ (norm_pos_iff.mpr hx).ne']

private def unitDir {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E} (hx : x ≠ 0) :
    Metric.sphere (0 : E) 1 := ⟨‖x‖⁻¹ • x, mem_sphere_zero_iff_norm.mpr (norm_inv_smul_eq_one hx)⟩

private lemma norm_smul_unitDir {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E}
    (hx : x ≠ 0) : ‖x‖ • (unitDir hx : E) = x := by
  simp [unitDir, smul_smul, mul_inv_cancel₀ (norm_pos_iff.mpr hx).ne']

private def radialBump {n : ℕ} (ε : ℝ) (y : En n) : ℝ := Real.smoothTransition (1 - ‖y‖ ^ 2 / ε ^ 2)

private lemma contDiff_radialBump {n : ℕ} {ε : ℝ} : ContDiff ℝ (⊤ : ℕ∞) (radialBump (n := n) ε) :=
  (Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).comp
    (contDiff_const.sub ((contDiff_norm_sq ℝ).div_const (ε ^ 2)))

private lemma radialBump_nonneg {n : ℕ} (ε : ℝ) (y : En n) : 0 ≤ radialBump ε y :=
  Real.smoothTransition.nonneg _

private lemma radialBump_zero_of_le_norm {n : ℕ} {ε : ℝ} (hε : 0 < ε) {y : En n} (hy : ε ≤ ‖y‖) :
    radialBump ε y = 0 := by
  apply Real.smoothTransition.zero_of_nonpos; rw [sub_nonpos, le_div_iff₀ (sq_pos_of_pos hε)]
  nlinarith [sq_le_sq' (by linarith [norm_nonneg y]) hy]

private lemma hasCompactSupport_radialBump {n : ℕ} {ε : ℝ} (hε : 0 < ε) :
    HasCompactSupport (radialBump (n := n) ε) :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 ε) fun y hy ↦ by
    by_contra hnot; rw [mem_closedBall_zero_iff, not_le] at hnot
    exact Function.mem_support.mp hy (radialBump_zero_of_le_norm hε hnot.le)

private lemma integrable_mul_radialBump {n : ℕ} {g : En n → ℝ} (hg : Continuous g) {ε : ℝ}
    (hε : 0 < ε) : Integrable (fun y : En n ↦ g y * radialBump ε y) volume :=
  (hg.mul contDiff_radialBump.continuous).integrable_of_hasCompactSupport
    (hasCompactSupport_radialBump hε).mul_left

private lemma integral_radialBump_pos {n : ℕ} {ε : ℝ} (hε : 0 < ε) :
    0 < ∫ y : En n, radialBump ε y := (integral_pos_iff_support_of_nonneg (radialBump_nonneg ε)
    (contDiff_radialBump.continuous.integrable_of_hasCompactSupport
      (hasCompactSupport_radialBump hε))).mpr <|
    (isOpen_ne.preimage contDiff_radialBump.continuous).measure_pos volume
      ⟨0, by simp [radialBump]⟩

private def radialMollify {n : ℕ} (h : En n → ℝ) (ε : ℝ) (x : En n) : ℝ :=
  (∫ y : En n, radialBump ε y)⁻¹ * ∫ y : En n, h (x + ‖x‖ • y) * radialBump ε y

private lemma radialMollify_smul_of_nonneg {n : ℕ} {h : En n → ℝ}
    (hhom : ∀ x (c : ℝ), 0 ≤ c → h (c • x) = c * h x) (ε : ℝ) (x : En n) {c : ℝ} (hc : 0 ≤ c) :
    radialMollify h ε (c • x) = c * radialMollify h ε x := by
  unfold radialMollify
  rw [show (fun y : En n ↦ h (c • x + ‖c • x‖ • y) * radialBump ε y) =
      fun y ↦ c * (h (x + ‖x‖ • y) * radialBump ε y) from funext fun y ↦ by
        rw [norm_smul, Real.norm_of_nonneg hc, mul_smul, ← smul_add, hhom _ c hc]; ring,
    integral_const_mul]; ring

private lemma radialMollify_add_le {n : ℕ} {h : En n → ℝ} (hcont : Continuous h)
    (hhom : ∀ x (c : ℝ), 0 ≤ c → h (c • x) = c * h x) (hsub : ∀ x y, h (x + y) ≤ h x + h y)
    {ε : ℝ} (hε : 0 < ε) (x₁ x₂ : En n) :
    radialMollify h ε (x₁ + x₂) ≤ radialMollify h ε x₁ + radialMollify h ε x₂ := by
  have h0 : h 0 = 0 := by simpa using hhom 0 0 le_rfl
  by_cases h1 : x₁ = 0; · subst h1; simp [radialMollify, h0]
  by_cases h2 : x₂ = 0; · subst h2; simp [radialMollify, h0]
  have hpos_sum : 0 < ‖x₁‖ + ‖x₂‖ := add_pos (norm_pos_iff.mpr h1) (norm_pos_iff.mpr h2)
  set t : ℝ := ‖x₁ + x₂‖ / (‖x₁‖ + ‖x₂‖); have ht0 : 0 ≤ t := div_nonneg (norm_nonneg _) hpos_sum.le
  have ht1 : t ≤ 1 := (div_le_one hpos_sum).mpr (norm_add_le x₁ x₂)
  have hscale : ‖x₁ + x₂‖ = t * ‖x₁‖ + t * ‖x₂‖ := by simp only [t]; field_simp [hpos_sum.ne']
  have hint (x : En n) (a : ℝ) :
      Integrable (fun y : En n ↦ h (x + a • y) * radialBump ε y) volume :=
    integrable_mul_radialBump (hcont.comp (by fun_prop)) hε
  have hshrink (x : En n) :
      ∫ y, h (x + (t * ‖x‖) • y) * radialBump ε y ≤ ∫ y, h (x + ‖x‖ • y) * radialBump ε y := by
    have hneg_eq : ∫ y, h (x + (-‖x‖) • y) * radialBump ε y =
        ∫ y, h (x + ‖x‖ • y) * radialBump ε y := by
      rw [← integral_neg_eq_self (fun y ↦ h (x + ‖x‖ • y) * radialBump ε y) volume]
      exact integral_congr_ae (ae_of_all _ fun y ↦ by simp [smul_neg, neg_smul, radialBump])
    calc ∫ y, h (x + (t * ‖x‖) • y) * radialBump ε y
        ≤ ∫ y, ((1 + t) / 2 * (h (x + ‖x‖ • y) * radialBump ε y) +
            (1 - t) / 2 * (h (x + (-‖x‖) • y) * radialBump ε y)) := by
          refine integral_mono (hint x _) (((hint x _).const_mul _).add ((hint x _).const_mul _))
            fun y ↦ ?_
          have hle : h (x + (t * ‖x‖) • y) ≤
              (1 + t) / 2 * h (x + ‖x‖ • y) + (1 - t) / 2 * h (x + (-‖x‖) • y) := by
            rw [show x + (t * ‖x‖) • y = ((1 + t) / 2) • (x + ‖x‖ • y) +
                ((1 - t) / 2) • (x + (-‖x‖) • y) by module]
            exact (hsub _ _).trans (by rw [hhom _ _ (by linarith), hhom _ _ (by linarith)])
          linarith [mul_le_mul_of_nonneg_right hle (radialBump_nonneg ε y)]
      _ = (1 + t) / 2 * (∫ y, h (x + ‖x‖ • y) * radialBump ε y) +
          (1 - t) / 2 * (∫ y, h (x + (-‖x‖) • y) * radialBump ε y) := by
          rw [integral_add ((hint x _).const_mul _) ((hint x _).const_mul _),
            integral_const_mul, integral_const_mul]
      _ = ∫ y, h (x + ‖x‖ • y) * radialBump ε y := by rw [hneg_eq]; ring
  have hmain : ∫ y, h (x₁ + x₂ + ‖x₁ + x₂‖ • y) * radialBump ε y ≤
      (∫ y, h (x₁ + (t * ‖x₁‖) • y) * radialBump ε y) +
      (∫ y, h (x₂ + (t * ‖x₂‖) • y) * radialBump ε y) := by
    rw [← integral_add (hint x₁ _) (hint x₂ _)]
    refine integral_mono (hint (x₁ + x₂) _) ((hint x₁ _).add (hint x₂ _)) fun y ↦ ?_
    rw [show x₁ + x₂ + ‖x₁ + x₂‖ • y = (x₁ + (t * ‖x₁‖) • y) + (x₂ + (t * ‖x₂‖) • y) by
      rw [hscale, add_smul]; abel, ← add_mul]
    exact mul_le_mul_of_nonneg_right (hsub _ _) (radialBump_nonneg ε y)
  unfold radialMollify; rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (hmain.trans (add_le_add (hshrink x₁) (hshrink x₂)))
    (inv_nonneg.mpr (integral_radialBump_pos hε).le)

private lemma contDiffOn_radialMollify {n : ℕ} {h : En n → ℝ} (hcont : Continuous h) {ε : ℝ}
    (hε : 0 < ε) : ContDiffOn ℝ (⊤ : ℕ∞) (radialMollify h ε) ({0}ᶜ : Set (En n)) := by
  intro x₀ hx₀; have hr₀ : 0 < ‖x₀‖ := norm_pos_iff.mpr hx₀
  set δ : ℝ := ‖x₀‖ / 2; set R₀ : ℝ := (3 / 2 : ℝ) * (1 + ε) * ‖x₀‖
  let U : Set (En n) := Metric.ball x₀ δ
  have hU_sub : U ⊆ ({0}ᶜ : Set (En n)) := fun x hx h0 ↦ by
    rw [Set.mem_singleton_iff.mp h0, Metric.mem_ball, dist_zero_left] at hx
    linarith [show δ = ‖x₀‖ / 2 from rfl]
  let α := Metric.closedBall (0 : En n) R₀
  have : CompactSpace α := isCompact_iff_compactSpace.mp (isCompact_closedBall 0 R₀)
  let μ : Measure α := volume.comap Subtype.val
  have hg_int : Integrable (fun z : α ↦ h z.val) μ :=
    (integrableOn_iff_comap_subtypeVal measurableSet_closedBall).mp
      (hcont.continuousOn.integrableOn_compact (isCompact_closedBall 0 R₀))
  let W : Set (En n × En n) := ({0}ᶜ : Set (En n)) ×ˢ Set.univ
  let F : En n × En n → ℝ := fun p ↦ radialBump ε (‖p.1‖⁻¹ • (p.2 - p.1))
  have hnorm : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : En n × En n ↦ ‖p.1‖) W := fun p hp ↦
    ((contDiffAt_norm ℝ hp.1).comp p contDiffAt_fst).contDiffWithinAt
  have hF_smooth : ContDiffOn ℝ (⊤ : ℕ∞) F W := contDiff_radialBump.comp_contDiffOn
    ((hnorm.inv fun _ hp ↦ norm_ne_zero_iff.mpr hp.1).smul (contDiffOn_snd.sub contDiffOn_fst))
  have hint_smooth := TauCeti.contDiffOn_integral_smul_of_contDiffOn hg_int continuous_subtypeVal
    (isClosed_singleton.isOpen_compl.prod isOpen_univ) hF_smooth
    (fun _ hx _ ↦ ⟨hU_sub hx, mem_univ _⟩)
  have hpref : ContDiffOn ℝ (⊤ : ℕ∞) (fun x : En n ↦
      (∫ y : En n, radialBump ε y)⁻¹ * ‖x‖⁻¹ ^ n) U := contDiffOn_const.mul ((ContDiffOn.inv
      (fun _ hx ↦ (contDiffAt_norm ℝ (hU_sub hx)).contDiffWithinAt)
      (fun _ hx ↦ norm_ne_zero_iff.mpr (hU_sub hx))).pow n)
  have heq (x : En n) (hx : x ∈ U) : radialMollify h ε x =
      ((∫ y : En n, radialBump ε y)⁻¹ * ‖x‖⁻¹ ^ n) * ∫ z : α, (h z.val) • F (x, z.val) ∂μ := by
    have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr (hU_sub hx)
    let f : En n → ℝ := fun z ↦ h z * radialBump ε (‖x‖⁻¹ • (z - x))
    have hchg : radialMollify h ε x = (∫ y : En n, radialBump ε y)⁻¹ * ‖x‖⁻¹ ^ n * ∫ z, f z := by
      unfold radialMollify
      have h1 : ∫ y, h (x + ‖x‖ • y) * radialBump ε y = ∫ y, f (x + ‖x‖ • y) :=
        integral_congr_ae (ae_of_all _ fun y ↦ by
          simp [f, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hxpos.ne'])
      rw [h1, (volume : Measure (En n)).integral_comp_smul_of_nonneg (hR := hxpos.le)
        (fun z ↦ f (x + z)) ‖x‖, integral_add_left_eq_self (μ := (volume : Measure (En n))) f x,
        finrank_euclideanSpace_fin, smul_eq_mul, inv_pow]; ring
    rw [hchg]; congr 1
    have hsub_supp (z : En n) (hz : z ∉ Metric.closedBall 0 R₀) : f z = 0 := by
      rw [mem_closedBall_zero_iff, not_le] at hz
      have hxnorm : ‖x‖ ≤ (3 / 2 : ℝ) * ‖x₀‖ := by
        have htri := norm_add_le (x - x₀) x₀; rw [sub_add_cancel] at htri
        have hdx : ‖x - x₀‖ < δ := by simpa [U, dist_eq_norm] using hx
        linarith [show δ = ‖x₀‖ / 2 from rfl]
      have hzx : ε * ‖x‖ < ‖z - x‖ := by
        have := norm_add_le (z - x) x; rw [sub_add_cancel] at this
        have : (1 + ε) * ‖x‖ ≤ R₀ := by
          change (1 + ε) * ‖x‖ ≤ (3 / 2 : ℝ) * (1 + ε) * ‖x₀‖; nlinarith
        linarith
      have hscaled : ε ≤ ‖‖x‖⁻¹ • (z - x)‖ := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hxpos.le),
          le_inv_mul_iff₀ hxpos, mul_comm]; exact hzx.le
      simp only [f, radialBump_zero_of_le_norm hε hscaled, mul_zero]
    rw [← MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero hsub_supp,
      ← MeasureTheory.integral_subtype_comap measurableSet_closedBall f]; rfl
  exact (((hpref.mul hint_smooth).congr heq).contDiffAt
    (isOpen_ball.mem_nhds (Metric.mem_ball_self (half_pos hr₀)))).contDiffWithinAt

private lemma abs_radialMollify_sub_le {n : ℕ} {h : En n → ℝ} (hcont : Continuous h) {L : ℝ}
    (hL : 0 ≤ L) (hlip : ∀ x y, |h x - h y| ≤ L * ‖x - y‖) {ε : ℝ} (hε : 0 < ε) {u : En n}
    (hu : ‖u‖ = 1) : |radialMollify h ε u - h u| ≤ L * ε := by
  set I : ℝ := ∫ y : En n, radialBump ε y; have hI : 0 < I := integral_radialBump_pos hε
  have hint_ψ : Integrable (radialBump (n := n) ε) volume :=
    contDiff_radialBump.continuous.integrable_of_hasCompactSupport (hasCompactSupport_radialBump hε)
  have hint_u : Integrable (fun y : En n ↦ h (u + y) * radialBump ε y) volume :=
    integrable_mul_radialBump (hcont.comp (by fun_prop)) hε
  have hrew : radialMollify h ε u - h u = I⁻¹ * ∫ y, (h (u + y) - h u) * radialBump ε y := by
    have hsub : (∫ y, h (u + ‖u‖ • y) * radialBump ε y) - h u * I =
        ∫ y, (h (u + y) - h u) * radialBump ε y := by
      simp only [I, hu, one_smul, ← integral_const_mul]
      rw [← integral_sub hint_u (hint_ψ.const_mul (h u))]
      exact integral_congr_ae (ae_of_all _ fun y ↦ by ring)
    change I⁻¹ * (∫ y, h (u + ‖u‖ • y) * radialBump ε y) - h u = _; rw [← hsub]; field_simp [hI.ne']
  rw [hrew, abs_mul, abs_inv, abs_of_pos hI]
  have hbound : |∫ y, (h (u + y) - h u) * radialBump ε y| ≤ L * ε * I :=
    calc |∫ y, (h (u + y) - h u) * radialBump ε y|
        ≤ ∫ y, |(h (u + y) - h u) * radialBump ε y| := abs_integral_le_integral_abs
      _ ≤ ∫ y, (L * ε) * radialBump ε y := by
          refine integral_mono
            (integrable_mul_radialBump ((hcont.comp (by fun_prop)).sub continuous_const) hε).abs
            (hint_ψ.const_mul _) fun y ↦ ?_
          by_cases hy : ‖y‖ ≤ ε
          · have hhy : |h (u + y) - h u| ≤ L * ε := by
              have := hlip (u + y) u; rw [add_sub_cancel_left] at this
              exact this.trans (mul_le_mul_of_nonneg_left hy hL)
            rw [abs_mul, abs_of_nonneg (radialBump_nonneg ε y)]
            exact mul_le_mul_of_nonneg_right hhy (radialBump_nonneg ε y)
          · rw [radialBump_zero_of_le_norm hε (not_le.mp hy).le, mul_zero, abs_zero, mul_zero]
      _ = L * ε * I := integral_const_mul _ _
  calc I⁻¹ * |∫ y, (h (u + y) - h u) * radialBump ε y|
      ≤ I⁻¹ * (L * ε * I) := mul_le_mul_of_nonneg_left hbound (inv_nonneg.mpr hI.le)
    _ = L * ε := by field_simp [hI.ne']

/-- **Density of `C²_+` convex bodies in the Hausdorff metric**: every convex body in
`EuclideanSpace ℝ (Fin n)` can be approximated arbitrarily closely in Hausdorff distance by a
`C²_+` convex body. -/
theorem exists_isC2Plus_dist_lt {n : ℕ} (K : ConvexBody (EuclideanSpace ℝ (Fin n)))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ K' : ConvexBody (EuclideanSpace ℝ (Fin n)), K'.IsC2Plus ∧ dist K' K < ε := by
  let h : En n → ℝ := K.innerSupportFun
  set L : ℝ := sSup ((‖·‖) '' (K : Set (En n))); have hL : 0 ≤ L := K.sSup_norm_image_nonneg
  have hlip (x y : En n) : |h x - h y| ≤ L * ‖x - y‖ := by
    simp only [h, innerSupportFun_eq_supportFun_toDual]
    have h1 := K.abs_supportFun_sub_le (InnerProductSpace.toDual ℝ (En n) x)
      (InnerProductSpace.toDual ℝ (En n) y)
    rwa [← map_sub, LinearIsometryEquiv.norm_map] at h1
  have hcont : Continuous h := (LipschitzWith.of_dist_le_mul (K := ⟨L, hL⟩) fun x y ↦ by
    rw [Real.dist_eq, dist_eq_norm]; exact hlip x y).continuous
  have hhom : ∀ x (c : ℝ), 0 ≤ c → h (c • x) = c * h x := fun x _ hc ↦
    K.innerSupportFun_smul_of_nonneg x hc
  set α : ℝ := ε / 2; have hα : 0 < α := half_pos hε
  set η : ℝ := ε / (4 * (L + 1)); have hη : 0 < η := by positivity
  let h₀ : En n → ℝ := radialMollify h η
  have hh₀_diff : ContDiffOn ℝ 2 h₀ ({0}ᶜ : Set (En n)) :=
    (contDiffOn_radialMollify hcont hη).of_le (by simp)
  have hh₀_hom : ∀ x (c : ℝ), 0 ≤ c → h₀ (c • x) = c * h₀ x := fun x _ hc ↦
    radialMollify_smul_of_nonneg hhom η x hc
  have hh₀_sub := radialMollify_add_le hcont hhom K.innerSupportFun_add_le hη
  let K₀ : ConvexBody (En n) := ofInnerSupportFun h₀ hh₀_hom hh₀_sub
  let K' : ConvexBody (En n) := K₀ + ConvexBody.closedBall (0 : En n) _ hα.le
  have hK₀_supp : K₀.innerSupportFun = h₀ := innerSupportFun_ofInnerSupportFun h₀ hh₀_hom hh₀_sub
  have hK'_supp (x : En n) : K'.innerSupportFun x = h₀ x + α * ‖x‖ := by
    rw [innerSupportFun_eq_supportFun_toDual, supportFun_add, supportFun_closedBall,
      ← innerSupportFun_eq_supportFun_toDual, hK₀_supp, InnerProductSpace.toDual_apply_apply,
      inner_zero_right, zero_add, LinearIsometryEquiv.norm_map]
  refine ⟨K', IsC2Plus.add_closedBall_of_contDiffOn (hK₀_supp.symm ▸ hh₀_diff) 0 hα, ?_⟩
  rw [dist_eq_sSup_closedBall_abs_supportFun_sub]
  refine lt_of_le_of_lt (csSup_le ((Metric.nonempty_closedBall.mpr zero_le_one).image _) ?_)
    (show (3 / 4 : ℝ) * ε < ε by linarith)
  rintro _ ⟨f, hf, rfl⟩; dsimp only
  let x : En n := (InnerProductSpace.toDual ℝ (En n)).symm f
  have hx_norm : ‖x‖ ≤ 1 := by simpa [x] using mem_closedBall_zero_iff.mp hf
  rw [show f = InnerProductSpace.toDual ℝ (En n) x from
      ((InnerProductSpace.toDual ℝ (En n)).apply_symm_apply f).symm,
    ← K'.innerSupportFun_eq_supportFun_toDual x, ← K.innerSupportFun_eq_supportFun_toDual x]
  by_cases hx0 : x = 0
  · rw [hx0, K'.innerSupportFun_zero, K.innerSupportFun_zero, sub_self, abs_zero]; positivity
  have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
  set u : En n := (unitDir hx0 : En n); have hu : ‖u‖ = 1 := norm_eq_of_mem_sphere (unitDir hx0)
  have hdiff_u : |K'.innerSupportFun u - h u| ≤ (3 / 4 : ℝ) * ε := by
    have h1 : |h₀ u - h u| ≤ L * η := abs_radialMollify_sub_le hcont hL hlip hη hu
    have hLη : L * η ≤ ε / 4 := by
      simp only [η]; rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    rw [show K'.innerSupportFun u - h u = (h₀ u - h u) + α by
      rw [hK'_supp, hu, mul_one]; ring]
    exact (abs_add_le _ _).trans (by rw [abs_of_pos hα]; simp only [α]; linarith)
  rw [← norm_smul_unitDir hx0, K'.innerSupportFun_smul_of_nonneg u hxpos.le,
    K.innerSupportFun_smul_of_nonneg u hxpos.le, ← mul_sub, abs_mul, abs_of_pos hxpos]
  exact (mul_le_mul hx_norm hdiff_u (abs_nonneg _) zero_le_one).trans_eq (one_mul _)

end Density

/-! ### Section 2: $n$-dimensional radial volume integral formula for `C²_+` bodies -/

section RadialVolume

private lemma hasFDerivAt_norm_hilbert {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {x : E} (hx : x ≠ 0) : HasFDerivAt (fun y : E ↦ ‖y‖) (‖x‖⁻¹ • innerSL ℝ x) x := by
  have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hcomp := (Real.hasDerivAt_sqrt (pow_pos hpos 2).ne').comp_hasFDerivAt x
    (hasStrictFDerivAt_norm_sq x).hasFDerivAt
  change HasFDerivAt (fun y : E ↦ Real.sqrt (‖y‖ ^ 2)) _ x at hcomp
  rw [show (fun y : E ↦ Real.sqrt (‖y‖ ^ 2)) = fun y : E ↦ ‖y‖ from
    funext fun y ↦ Real.sqrt_sq (norm_nonneg y), Real.sqrt_sq hpos.le] at hcomp
  convert hcomp using 1; ext v
  simp only [smul_apply, innerSL_apply_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]
  field_simp [hpos.ne']

private lemma det_smulRight_add_eq_inner_mul_det_tangentialHessian
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {u : E} (hu : ‖u‖ = 1) (g : E) (T : E →L[ℝ] E)
    (hsym : ∀ x y : E, ⟪T x, y⟫ = ⟪x, T y⟫) (hTu : T u = 0) :
    LinearMap.det ((innerSL ℝ u).smulRight g + T).toLinearMap = ⟪u, g⟫ * LinearMap.det
      ((((ℝ ∙ u)ᗮ.orthogonalProjectionOnto.comp T).comp (ℝ ∙ u)ᗮ.subtypeL).toLinearMap) := by
  let W : Submodule ℝ E := (ℝ ∙ u)ᗮ
  let L : E →ₗ[ℝ] E := ((innerSL ℝ u).smulRight g + T).toLinearMap
  have hTw_mem (x : E) : T x ∈ W := by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right, ← hsym, hTu, inner_zero_left]
  have hW_inv : W ≤ W.comap L := fun w hw ↦ by
    change ⟪u, w⟫ • g + T w ∈ W
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right.mp hw, zero_smul, zero_add]
    exact hTw_mem w
  rw [LinearMap.det_eq_det_mul_det W L hW_inv]
  have hrest : L.restrict hW_inv =
      (((W.orthogonalProjectionOnto.comp T).comp W.subtypeL).toLinearMap) := by
    ext w; change ⟪u, (w : E)⟫ • g + T (w : E) = W.starProjection (T (w : E))
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right.mp w.property, zero_smul, zero_add,
      W.starProjection_eq_self_iff.mpr (hTw_mem w)]
  have hquot : W.mapQ W L hW_inv = ⟪u, g⟫ • LinearMap.id := by
    refine Submodule.linearMap_qext W ?_; ext x; change W.mkQ (L x) = ⟪u, g⟫ • W.mkQ x
    rw [← map_smul, Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
    rw [show L x = ⟪u, x⟫ • g + T x from rfl, Submodule.mem_orthogonal_singleton_iff_inner_right,
      inner_sub_right, inner_add_right, real_inner_smul_right, real_inner_smul_right, ← hsym, hTu,
      inner_zero_left, add_zero, real_inner_comm g u]; ring
  have hfinrank : Module.finrank ℝ (E ⧸ W) = 1 := by
    have h1 : Module.finrank ℝ (E ⧸ W) + Module.finrank ℝ (ℝ ∙ u)ᗮ = Module.finrank ℝ E :=
      Submodule.finrank_quotient_add_finrank W
    have h2 := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ u)
    rw [finrank_span_singleton (fun h0 ↦ by rw [h0, norm_zero] at hu; norm_num at hu)] at h2; omega
  rw [hrest, hquot, LinearMap.det_smul, hfinrank, pow_one, LinearMap.det_id, mul_one, mul_comm]

private lemma continuous_det_tangentialHessian {n : ℕ} {h : EuclideanSpace ℝ (Fin n) → ℝ}
    (hh_diff : ContDiffOn ℝ 2 h ({0}ᶜ : Set (EuclideanSpace ℝ (Fin n))))
    (hh_hom : ∀ x (c : ℝ), 0 ≤ c → h (c • x) = c * h x) :
    Continuous (fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
      LinearMap.det (tangentialHessian h (u : EuclideanSpace ℝ (Fin n)))) := by
  let E := EuclideanSpace ℝ (Fin n); let S := Metric.sphere (0 : E) 1
  have hdet_clm : Continuous (fun T : E →L[ℝ] E ↦ LinearMap.det T.toLinearMap) := by
    let b := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
    rw [show (fun T : E →L[ℝ] E ↦ LinearMap.det T.toLinearMap) =
        fun T ↦ ∑ σ : Equiv.Perm (Fin n), Equiv.Perm.sign σ • ∏ i : Fin n,
          ⟪EuclideanSpace.single (σ i) (1 : ℝ), T (EuclideanSpace.single i (1 : ℝ))⟫ from
        funext fun T ↦ by
          rw [← LinearMap.det_toMatrix b, Matrix.det_apply]
          refine Finset.sum_congr rfl fun σ _ ↦ congrArg _ (Finset.prod_congr rfl fun i _ ↦ ?_)
          simp [LinearMap.toMatrix_apply, b, EuclideanSpace.inner_single_left]]
    fun_prop
  rw [show (fun u : S ↦ LinearMap.det (tangentialHessian h (u : E))) = fun u : S ↦ LinearMap.det
      ((innerSL ℝ (u : E)).smulRight (u : E) + fderiv ℝ (gradient h) (u : E)).toLinearMap from
      funext fun u ↦ by
        have hdet := det_smulRight_add_eq_inner_mul_det_tangentialHessian (norm_eq_of_mem_sphere u)
          (u : E) (fderiv ℝ (gradient h) (u : E))
          (inner_fderiv_gradient_symm hh_diff (sphere_val_ne_zero u))
          (fderiv_gradient_self hh_diff hh_hom (sphere_val_ne_zero u))
        rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere u, one_pow, one_mul,
          ← tangentialHessian_def] at hdet
        exact hdet.symm]
  have hfderiv_cont : ContinuousOn (fun x : E ↦ fderiv ℝ (gradient h) x) ({0}ᶜ : Set E) :=
    ((InnerProductSpace.toDual ℝ E).symm.toContinuousLinearEquiv.contDiff.comp_contDiffOn
      (fun _ hx ↦ ((hh_diff.contDiffAt (isClosed_singleton.isOpen_compl.mem_nhds hx)).fderiv_right
        le_rfl).contDiffWithinAt)).continuousOn_fderiv_of_isOpen isClosed_singleton.isOpen_compl
      le_rfl
  exact hdet_clm.comp (((((ContinuousLinearMap.smulRightL ℝ ℝ ℝ E E).continuous₂).comp
      (((innerSL ℝ (E := E)).continuous).prodMk continuous_id)).comp continuous_subtypeVal).add
    (hfderiv_cont.comp_continuous continuous_subtypeVal sphere_val_ne_zero))

private lemma unique_attainment_of_contDiffOn {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {h : E → ℝ}
    (hh_diff : ContDiffOn ℝ 2 h ({0}ᶜ : Set E)) {y u : E} (hu : u ≠ 0)
    (hy : ∀ v : E, ⟪y, v⟫ ≤ h v) (hatt : ⟪y, u⟫ = h u) : y = gradient h u := by
  have hfd : DifferentiableAt ℝ h u :=
    (hh_diff.contDiffAt (isClosed_singleton.isOpen_compl.mem_nhds hu)).differentiableAt (by simp)
  have hmin : IsLocalMin (fun v : E ↦ h v - ⟪y, v⟫) u :=
    Filter.Eventually.of_forall fun v ↦ by dsimp only; linarith [hy v, hatt]
  have hzero := hmin.fderiv_eq_zero
  have hsub_fd : HasFDerivAt (fun v : E ↦ h v - ⟪y, v⟫) (fderiv ℝ h u - innerSL ℝ y) u :=
    hfd.hasFDerivAt.sub (innerSL ℝ y).hasFDerivAt
  rw [hsub_fd.fderiv] at hzero
  have heq : fderiv ℝ h u = InnerProductSpace.toDual ℝ E y := by
    ext v; simpa [InnerProductSpace.toDual_apply_apply] using
      DFunLike.congr_fun (sub_eq_zero.mp hzero) v
  simpa [gradient] using (congrArg (InnerProductSpace.toDual ℝ E).symm heq).symm

private lemma support_lower_bound_of_zero_mem_interior {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {K : ConvexBody E} (h0 : (0 : E) ∈ interior (K : Set E)) :
    ∃ r₀ > 0, Metric.closedBall (0 : E) r₀ ⊆ (K : Set E) ∧
      ∀ u : E, ‖u‖ = 1 → r₀ ≤ K.innerSupportFun u := by
  obtain ⟨m, hm_pos, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp h0)
  have hcl : Metric.closedBall (0 : E) (m / 2) ⊆ (K : Set E) :=
    (Metric.closedBall_subset_ball (half_lt_self hm_pos)).trans hball
  refine ⟨m / 2, half_pos hm_pos, hcl, fun u hu ↦ ?_⟩
  have hmem : (m / 2) • u ∈ Metric.closedBall (0 : E) (m / 2) := by
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (half_pos hm_pos).le, hu, mul_one]
  simpa [real_inner_smul_left, real_inner_self_eq_norm_sq, hu] using
    K.inner_le_innerSupportFun u (hcl hmem)

private lemma radialMap_image {n : ℕ} {K : ConvexBody (En n)} (hK : K.IsC2Plus)
    (h0 : (0 : En n) ∈ interior (K : Set (En n))) :
    (fun x : En n ↦ ‖x‖ • gradient K.innerSupportFun x) '' (Metric.ball (0 : En n) 1 \ {0}) =
      interior (K : Set (En n)) \ {0} := by
  let S := Metric.sphere (0 : En n) 1; let h := K.innerSupportFun
  have hK_diff : ContDiffOn ℝ 2 h ({0}ᶜ : Set (En n)) := (isC2Plus_iff.mp hK).1
  have hh_hom : ∀ x (c : ℝ), 0 ≤ c → h (c • x) = c * h x := fun x _ hc ↦
    K.innerSupportFun_smul_of_nonneg x hc
  have hK_eq := K.coe_eq_halfspaces
  obtain ⟨r₀, hr₀_pos, hcl_sub, hm⟩ := support_lower_bound_of_zero_mem_interior h0
  ext y; constructor
  · rintro ⟨x, ⟨hx_ball, hx_ne⟩, rfl⟩
    have hr_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx_ne
    have hr_lt : ‖x‖ < 1 := mem_ball_zero_iff.mp hx_ball; let u := unitDir hx_ne
    have hg : gradient h x = gradient h (u : En n) := by
      conv_lhs => rw [← norm_smul_unitDir hx_ne]
      exact gradient_smul_of_pos hK_diff hh_hom (sphere_val_ne_zero u) hr_pos
    refine ⟨?_, fun hzero ↦ ?_⟩
    · rw [mem_interior_iff_mem_nhds]
      refine Filter.mem_of_superset (Metric.closedBall_mem_nhds (‖x‖ • gradient h x)
        (mul_pos (sub_pos.mpr hr_lt) hr₀_pos)) fun z hz ↦ ?_
      have hw_mem : ((1 - ‖x‖)⁻¹ • (z - ‖x‖ • gradient h x)) ∈ (K : Set (En n)) := hcl_sub (by
        rw [mem_closedBall_zero_iff, norm_smul,
          Real.norm_of_nonneg (inv_nonneg.mpr (sub_pos.mpr hr_lt).le),
          inv_mul_le_iff₀ (sub_pos.mpr hr_lt)]; simpa [dist_eq_norm] using hz)
      have hgx_mem : gradient h x ∈ (K : Set (En n)) := by
        rw [hK_eq]
        exact fun v ↦ inner_gradient_le_of_subadd hK_diff hh_hom K.innerSupportFun_add_le hx_ne v
      rw [show z = ‖x‖ • gradient h x + (1 - ‖x‖) • ((1 - ‖x‖)⁻¹ • (z - ‖x‖ • gradient h x)) by
        rw [smul_smul, mul_inv_cancel₀ (sub_pos.mpr hr_lt).ne', one_smul, add_sub_cancel]]
      exact K.convex hgx_mem hw_mem hr_pos.le (sub_pos.mpr hr_lt).le (by ring)
    · have hin : ⟪‖x‖ • gradient h x, (u : En n)⟫ = 0 := by
        rw [show ‖x‖ • gradient h x = 0 from hzero, inner_zero_left]
      rw [hg, real_inner_smul_left,
        inner_gradient_self_eq hK_diff hh_hom (sphere_val_ne_zero u)] at hin
      linarith [mul_pos hr_pos (lt_of_lt_of_le hr₀_pos (hm u (norm_eq_of_mem_sphere u)))]
  · rintro ⟨hy_int, hy_ne⟩
    obtain ⟨δ, hδ, hδsub⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hy_int)
    set T : Set ℝ := {t : ℝ | 0 ≤ t ∧ t • y ∈ (K : Set (En n))}
    obtain ⟨M, hM_sub⟩ := (Metric.isBounded_iff_subset_closedBall 0).mp K.isCompact.isBounded
    have hT_bdd : BddAbove T := ⟨M / ‖y‖, fun t ⟨ht0, hty⟩ ↦ by
      rw [le_div_iff₀ (norm_pos_iff.mpr hy_ne)]
      have hty_norm : ‖t • y‖ ≤ M := mem_closedBall_zero_iff.mp (hM_sub hty)
      rwa [norm_smul, Real.norm_of_nonneg ht0] at hty_norm⟩
    set t₀ : ℝ := sSup T
    have ht0_gt : 1 < t₀ := by
      have hypos : 0 < ‖y‖ := norm_pos_iff.mpr hy_ne
      set ε : ℝ := δ / (2 * ‖y‖); have hε : 0 < ε := by positivity
      exact lt_of_lt_of_le (lt_add_of_pos_right 1 hε) (le_csSup hT_bdd (a := 1 + ε)
        ⟨by linarith, hδsub (by
          rw [mem_ball, dist_eq_norm, show (1 + ε) • y - y = ε • y by module, norm_smul,
            Real.norm_of_nonneg hε.le]; simp only [ε]; field_simp [hypos.ne']; linarith)⟩)
    have ht0_pos : 0 < t₀ := lt_trans zero_lt_one ht0_gt
    have ht0_mem : t₀ • y ∈ (K : Set (En n)) :=
      ((isClosed_Ici.inter (K.isCompact.isClosed.preimage
        (continuous_id.smul continuous_const))).csSup_mem
        ⟨1, zero_le_one, by simpa using interior_subset hy_int⟩ hT_bdd).2
    have hmin_cont : Continuous (fun u : S ↦ h (u : En n) - ⟪t₀ • y, (u : En n)⟫) :=
      (hK_diff.continuousOn.comp_continuous continuous_subtypeVal sphere_val_ne_zero).sub
        (continuous_const.inner continuous_subtypeVal)
    have : CompactSpace S := isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)
    obtain ⟨u₀, _, hu₀_min⟩ := isCompact_univ.exists_isMinOn ⟨unitDir hy_ne, mem_univ _⟩
      hmin_cont.continuousOn
    have hval0 : h (u₀ : En n) - ⟪t₀ • y, (u₀ : En n)⟫ = 0 := by
      have hge := sub_nonneg.mpr (K.inner_le_innerSupportFun (u₀ : En n) ht0_mem); by_contra hne0
      have hpos_gap : 0 < h (u₀ : En n) - ⟪t₀ • y, (u₀ : En n)⟫ := lt_of_le_of_ne hge (Ne.symm hne0)
      set η : ℝ := (h (u₀ : En n) - ⟪t₀ • y, (u₀ : En n)⟫) / (‖y‖ + 1)
      have hη : 0 < η := by positivity
      have hmem : (t₀ + η) • y ∈ (K : Set (En n)) := by
        rw [hK_eq]; intro v
        by_cases hv : v = 0; · subst hv; simp [K.innerSupportFun_zero]
        have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr hv; let u := unitDir hv
        have hgap_u : h (u₀ : En n) - ⟪t₀ • y, (u₀ : En n)⟫ ≤
            h (u : En n) - ⟪t₀ • y, (u : En n)⟫ := hu₀_min (mem_univ u)
        have hyu : ⟪y, (u : En n)⟫ ≤ ‖y‖ := (le_abs_self _).trans
          ((abs_real_inner_le_norm _ _).trans_eq (by rw [norm_eq_of_mem_sphere u, mul_one]))
        have hstep : ⟪(t₀ + η) • y, (u : En n)⟫ ≤ h (u : En n) := by
          rw [add_smul, inner_add_left, real_inner_smul_left, real_inner_smul_left]
          have hηy : η * ‖y‖ ≤ h (u₀ : En n) - ⟪t₀ • y, (u₀ : En n)⟫ := by
            simp only [η]; rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
            nlinarith [norm_nonneg y]
          have hηin := mul_le_mul_of_nonneg_left hyu hη.le
          simp only [real_inner_smul_left] at hgap_u hηy; linarith
        rw [← norm_smul_unitDir hv, K.innerSupportFun_smul_of_nonneg _ hvpos.le,
          real_inner_smul_right]
        exact mul_le_mul_of_nonneg_left hstep hvpos.le
      linarith [le_csSup hT_bdd ⟨by linarith, hmem⟩]
    have ht0y_eq : t₀ • y = gradient h (u₀ : En n) := unique_attainment_of_contDiffOn hK_diff
      (sphere_val_ne_zero u₀) (by rw [hK_eq] at ht0_mem; exact ht0_mem) (sub_eq_zero.mp hval0).symm
    refine ⟨t₀⁻¹ • (u₀ : En n),
      ⟨?_, smul_ne_zero (inv_ne_zero ht0_pos.ne') (sphere_val_ne_zero u₀)⟩, ?_⟩
    · rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ht0_pos.le),
        norm_eq_of_mem_sphere u₀, mul_one, inv_lt_one_iff₀]; exact Or.inr ht0_gt
    · dsimp only
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ht0_pos.le), norm_eq_of_mem_sphere u₀,
        mul_one, gradient_smul_of_pos hK_diff hh_hom (sphere_val_ne_zero u₀) (inv_pos.mpr ht0_pos),
        ← ht0y_eq, inv_smul_smul₀ ht0_pos.ne']

/-- **$n$-dimensional radial volume integral formula**: for `n ≥ 1` and a `C²_+` convex body `K`
in `EuclideanSpace ℝ (Fin n)` with `0 ∈ interior K`,
`volume.real K = (1 / n) * ∫ u : S^{n-1}, h_K(u) * det (tangentialHessian h_K u) dσ(u)`.
Any `C²_+` body with `x₀ ∈ interior K` translates via `(-x₀) +ᵥ K` to satisfy `0 ∈ interior K`. -/
theorem IsC2Plus.volume_real_eq_integral_det_tangentialHessian {n : ℕ}
    (hn : 1 ≤ n) {K : ConvexBody (EuclideanSpace ℝ (Fin n))} (hK : K.IsC2Plus)
    (h0 : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (K : Set (EuclideanSpace ℝ (Fin n)))) :
    volume.real (K : Set (EuclideanSpace ℝ (Fin n))) =
      (1 / (n : ℝ)) *
        ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
          K.innerSupportFun (u : EuclideanSpace ℝ (Fin n)) *
            LinearMap.det (tangentialHessian K.innerSupportFun (u : EuclideanSpace ℝ (Fin n)))
          ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere := by
  have : NeZero n := ⟨by omega⟩; let S := Metric.sphere (0 : En n) 1; let h := K.innerSupportFun
  have hK_diff : ContDiffOn ℝ 2 h ({0}ᶜ : Set (En n)) := (isC2Plus_iff.mp hK).1
  let H : En n → En n →L[ℝ] En n := fun x ↦ fderiv ℝ (gradient h) x
  have hh_hom : ∀ x (c : ℝ), 0 ≤ c → h (c • x) = c * h x := fun x _ hc ↦
    K.innerSupportFun_smul_of_nonneg x hc
  obtain ⟨r₀, hr₀_pos, _, hm⟩ := support_lower_bound_of_zero_mem_interior h0
  let F : En n → En n := fun x ↦ ‖x‖ • gradient h x
  let DF : En n → En n →L[ℝ] En n := fun x ↦
    (innerSL ℝ (‖x‖⁻¹ • x)).smulRight (gradient h (‖x‖⁻¹ • x)) + H (‖x‖⁻¹ • x)
  have hgrad_unit {x : En n} (hx : x ≠ 0) : gradient h x = gradient h (‖x‖⁻¹ • x) := by
    conv_lhs => rw [← norm_smul_unitDir hx]
    exact gradient_smul_of_pos hK_diff hh_hom (sphere_val_ne_zero (unitDir hx))
      (norm_pos_iff.mpr hx)
  have hF_deriv (x : En n) (hx : x ∈ Metric.ball (0 : En n) 1 \ {0}) : HasFDerivAt F (DF x) x := by
    have hp : 0 < ‖x‖ := norm_pos_iff.mpr hx.2; set u : En n := ‖x‖⁻¹ • x
    have hH_x : H x = ‖x‖⁻¹ • H u := by
      change fderiv ℝ (gradient h) x = _; conv_lhs => rw [← norm_smul_unitDir hx.2]
      exact fderiv_gradient_smul_of_pos hK_diff hh_hom (sphere_val_ne_zero (unitDir hx.2)) hp
    have hgrad_diff : DifferentiableAt ℝ (gradient h) x :=
      ((InnerProductSpace.toDual ℝ (En n)).symm.toContinuousLinearEquiv.differentiableAt).comp x
        (((hK_diff.contDiffAt (isClosed_singleton.isOpen_compl.mem_nhds hx.2)).fderiv_right
          le_rfl).differentiableAt one_ne_zero)
    convert (hasFDerivAt_norm_hilbert hx.2).smul hgrad_diff.hasFDerivAt using 1
    refine ContinuousLinearMap.ext fun v ↦ ?_
    change ⟪u, v⟫ • gradient h u + H u v = ‖x‖ • H x v + (‖x‖⁻¹ * ⟪x, v⟫) • gradient h x
    rw [hgrad_unit hx.2, hH_x, smul_apply, smul_smul, mul_inv_cancel₀ hp.ne', one_smul, add_comm]
    congr 1; simp [u, real_inner_smul_left]
  have hDF_det {x : En n} (hx : x ≠ 0) :
      |(DF x).toLinearMap.det| =
        h (‖x‖⁻¹ • x) * LinearMap.det (tangentialHessian h (‖x‖⁻¹ • x)) := by
    let u := unitDir hx; have hu_ne := sphere_val_ne_zero u
    have hdet := det_smulRight_add_eq_inner_mul_det_tangentialHessian (norm_eq_of_mem_sphere u)
      (gradient h u) (H u) (inner_fderiv_gradient_symm hK_diff hu_ne)
      (fderiv_gradient_self hK_diff hh_hom hu_ne)
    change |((innerSL ℝ (u : En n)).smulRight (gradient h u) + H u).toLinearMap.det| = _
    rw [hdet, ← tangentialHessian_def, real_inner_comm (gradient h u) u,
      inner_gradient_self_eq hK_diff hh_hom hu_ne]
    exact abs_of_pos (mul_pos (lt_of_lt_of_le hr₀_pos (hm u (norm_eq_of_mem_sphere u)))
      (hK.det_tangentialHessian_pos u))
  have hF_inj : InjOn F (Metric.ball (0 : En n) 1 \ {0}) := fun x₁ hx₁ x₂ hx₂ heq ↦ by
    have r1_pos : 0 < ‖x₁‖ := norm_pos_iff.mpr hx₁.2
    have r2_pos : 0 < ‖x₂‖ := norm_pos_iff.mpr hx₂.2
    let u₁ := unitDir hx₁.2; let u₂ := unitDir hx₂.2
    have hF_eq : ‖x₁‖ • gradient h (u₁ : En n) = ‖x₂‖ • gradient h (u₂ : En n) := by
      simpa [F, u₁, u₂, unitDir, hgrad_unit hx₁.2, hgrad_unit hx₂.2] using heq
    have hle (a b : ℝ) (ha : 0 < a) (va vb : S)
        (he : a • gradient h (va : En n) = b • gradient h (vb : En n)) : b ≤ a := by
      have hin := congrArg (fun z ↦ ⟪z, (vb : En n)⟫) he; simp only [real_inner_smul_left] at hin
      have hself := inner_gradient_self_eq hK_diff hh_hom (sphere_val_ne_zero vb)
      have hsub_le := inner_gradient_le_of_subadd hK_diff hh_hom K.innerSupportFun_add_le
        (sphere_val_ne_zero va) (vb : En n)
      have hpos_b : 0 < h vb := lt_of_lt_of_le hr₀_pos (hm vb (norm_eq_of_mem_sphere vb)); nlinarith
    have hr_eq : ‖x₁‖ = ‖x₂‖ := le_antisymm
      (hle _ _ r2_pos u₂ u₁ hF_eq.symm) (hle _ _ r1_pos u₁ u₂ hF_eq)
    have hu_eq : (u₁ : En n) = (u₂ : En n) := hK.gradient_injOn_sphere
      (fun u hu ↦ lt_of_lt_of_le hr₀_pos (hm u hu)) (norm_eq_of_mem_sphere u₁)
      (norm_eq_of_mem_sphere u₂) (smul_right_injective (En n) r1_pos.ne' (hr_eq ▸ hF_eq))
    rw [← norm_smul_unitDir hx₁.2, ← norm_smul_unitDir hx₂.2, hr_eq, hu_eq]
  have hs_meas : MeasurableSet (Metric.ball (0 : En n) 1 \ {0}) :=
    measurableSet_ball.diff (measurableSet_singleton 0)
  have hcov := MeasureTheory.lintegral_abs_det_fderiv_eq_addHaar_image (μ := volume) hs_meas
    (f := F) (f' := DF) (fun x hx ↦ (hF_deriv x hx).hasFDerivWithinAt) hF_inj
  rw [radialMap_image hK h0] at hcov
  have hvol_eq : volume (interior (K : Set (En n)) \ {0}) = volume (K : Set (En n)) := by
    have hdiff1 : volume ((K : Set (En n)) \ interior (K : Set (En n))) = 0 :=
      measure_mono_null (Set.sdiff_subset_sdiff_left subset_closure)
        (K.convex.addHaar_frontier volume)
    exact measure_congr (ae_eq_set.mpr ⟨by rw [sdiff_eq_empty.mpr (sdiff_subset.trans
      interior_subset), measure_empty], measure_mono_null (fun x ⟨hxK, hxn⟩ ↦ by
        by_cases hx0 : x = 0; · exact Or.inr hx0
        exact Or.inl ⟨hxK, fun hxi ↦ hxn ⟨hxi, hx0⟩⟩)
      (measure_union_null hdiff1 (measure_singleton 0))⟩)
  rw [hvol_eq] at hcov
  let φ : En n → ℝ := fun x ↦ h (‖x‖⁻¹ • x) * LinearMap.det (tangentialHessian h (‖x‖⁻¹ • x))
  have hball_ae :
      (Metric.ball (0 : En n) 1 \ {0} : Set (En n)) =ᵐ[volume] Metric.ball (0 : En n) 1 :=
    sdiff_ae_eq_self.mpr (measure_mono_null inter_subset_right (measure_singleton 0))
  have h_sphere_cont : Continuous (fun u : S ↦ h (u : En n)) :=
    hK_diff.continuousOn.comp_continuous continuous_subtypeVal sphere_val_ne_zero
  have hdet_cont := continuous_det_tangentialHessian hK_diff hh_hom
  have hφ_int : IntegrableOn φ (Metric.ball (0 : En n) 1) volume := by
    have : CompactSpace S := isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)
    obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn
      (h_sphere_cont.mul hdet_cont).continuousOn
    refine Integrable.mono' (integrableOn_const (C := max B 0) measure_ball_lt_top.ne) ?_ ?_
    · let projS : ({0}ᶜ : Set (En n)) → S := fun x ↦ unitDir x.property
      have hprojS : Continuous projS := Continuous.subtype_mk
        (((continuous_norm.comp continuous_subtypeVal).inv₀
          fun x ↦ norm_ne_zero_iff.mpr x.property).smul continuous_subtypeVal) _
      have hφ_cont : ContinuousOn φ ({0}ᶜ : Set (En n)) :=
        continuousOn_iff_continuous_domRestrict.mpr ((h_sphere_cont.mul hdet_cont).comp hprojS)
      have hae : AEStronglyMeasurable φ (volume.restrict (Metric.ball (0 : En n) 1 \ {0})) :=
        (hφ_cont.mono (show Metric.ball (0 : En n) 1 \ {0} ⊆ ({0}ᶜ : Set (En n)) from
          fun _ hx ↦ hx.2)).aestronglyMeasurable hs_meas
      rwa [Measure.restrict_congr_set hball_ae] at hae
    · filter_upwards [ae_restrict_mem measurableSet_ball,
        ae_restrict_of_ae (compl_mem_ae_iff.mpr (measure_singleton (0 : En n)))] with x _ hx0
      exact (hB (unitDir hx0) (mem_univ _)).trans (le_max_left _ _)
  have hreal : volume.real (K : Set (En n)) = ∫ x in Metric.ball (0 : En n) 1, φ x := by
    have hl : ∫⁻ x in Metric.ball (0 : En n) 1, ENNReal.ofReal (φ x) = volume (K : Set (En n)) := by
      rw [← hcov, ← Measure.restrict_congr_set hball_ae]
      exact setLIntegral_congr_fun hs_meas fun x hx ↦ by dsimp only [φ]; rw [← hDF_det hx.2]
    have hae_nonneg : ∀ᵐ x ∂volume.restrict (Metric.ball (0 : En n) 1), 0 ≤ φ x :=
      ae_restrict_of_ae (by
        filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : En n))] with x hx using
          mul_nonneg (lt_of_lt_of_le hr₀_pos (hm _ (norm_inv_smul_eq_one hx))).le
            (hK.det_tangentialHessian_pos (unitDir hx)).le)
    rw [measureReal_def, ← hl, ← ofReal_integral_eq_lintegral_ofReal hφ_int hae_nonneg,
      ENNReal.toReal_ofReal (integral_nonneg_of_ae hae_nonneg)]
  rw [hreal, TauCeti.setIntegral_ball_zero_eq_integral_Ioo hφ_int, finrank_euclideanSpace_fin]
  have hinner (s : ℝ) (hs : s ∈ Ioo (0 : ℝ) 1) :
      (∫ u : S, φ (s • (u : En n)) ∂(volume : Measure (En n)).toSphere) =
        ∫ u : S, h (u : En n) * LinearMap.det (tangentialHessian h (u : En n))
          ∂(volume : Measure (En n)).toSphere := integral_congr_ae (ae_of_all _ fun u ↦ by
      dsimp only [φ]; rw [show ‖s • (u : En n)‖⁻¹ • (s • (u : En n)) = (u : En n) by
        rw [norm_smul, Real.norm_of_nonneg hs.1.le, norm_eq_of_mem_sphere u, mul_one,
          inv_smul_smul₀ hs.1.ne']])
  rw [setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ by rw [smul_eq_mul, hinner s hs],
    integral_mul_const, show ∫ s in Ioo (0 : ℝ) 1, s ^ (n - 1) = 1 / (n : ℝ) by
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
        integral_pow, ← Nat.cast_add_one, show n - 1 + 1 = n by omega, one_pow,
        zero_pow (by omega), sub_zero]]

end RadialVolume

end ConvexBody

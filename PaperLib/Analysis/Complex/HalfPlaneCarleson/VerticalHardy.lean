module

public import PaperLib.Analysis.Complex.HardySpace.PaleyWiener

import PaperLib.Analysis.Complex.HalfPlaneHardy.HardySpace
import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# Intrinsic Vertical-`L²` Characterization of the Right Half-Plane Hardy Space

Develops the intrinsic vertical-`L²` Paley–Wiener characterization `HasHalfPlaneVerticalL2Bound`
and `exists_memLp_halfPlaneLaplace_of_vertical_bound` on `Complex.openRightHalfPlane`, closure
under addition, scalar multiplication, and bounded holomorphic multipliers, and almost-everywhere
boundary identification on `Complex.imagAxisMeasure`.

## Main declarations

- Boundary and `L²(imagAxisMeasure)` bridge: `Complex.ae_imagAxisMeasure_iff`,
  `Complex.isInHalfPlaneHardy_ae_eq_of_eqOn`, `Complex.memLp_of_isInHalfPlaneHardy`.
- Vertical-`L²` characterization & multipliers:
  `Complex.HasHalfPlaneVerticalL2Bound`, `Complex.hasHalfPlaneVerticalL2Bound_def`,
  `Complex.hasHalfPlaneVerticalL2Bound_iff`, `Complex.hasHalfPlaneVerticalL2Bound_zero`,
  `Complex.HasHalfPlaneVerticalL2Bound.congr`,
  `Complex.HasHalfPlaneVerticalL2Bound.mul_of_norm_le`,
  `Complex.HasHalfPlaneVerticalL2Bound.smul`, `Complex.HasHalfPlaneVerticalL2Bound.neg`,
  `Complex.HasHalfPlaneVerticalL2Bound.add`, `Complex.HasHalfPlaneVerticalL2Bound.sub`,
  `Complex.IsInHalfPlaneHardy.hasHalfPlaneVerticalL2Bound`,
  `Complex.exists_memLp_halfPlaneLaplace_of_vertical_bound`.

## References

* I. Chalendar, J.R. Partington, *Boundedness and compactness of weighted composition operators
  and monomial operators*, arXiv:2212.02172 (2022) (source licensed under CC BY 4.0).
-/

public section
noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal InnerProductSpace

namespace Complex

section Helpers

private lemma vertical_mem_openRightHalfPlane {x : ℝ} (hx : 0 < x) (ω : ℝ) :
    (x : ℂ) + I * (ω : ℂ) ∈ openRightHalfPlane := by
  rw [mem_openRightHalfPlane_iff]; simp [hx]

private lemma continuous_vertical_slice {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F openRightHalfPlane)
    {x : ℝ} (hx : 0 < x) : Continuous (fun ω : ℝ ↦ F ((x : ℂ) + I * (ω : ℂ))) :=
  hF.continuousOn.comp_continuous (continuous_const.add (continuous_const.mul continuous_ofReal))
    (vertical_mem_openRightHalfPlane hx)

private lemma norm_add_sq_le_two {u v : ℂ} : ‖u + v‖ ^ 2 ≤ 2 * ‖u‖ ^ 2 + 2 * ‖v‖ ^ 2 := by
  have := norm_add_le u v; nlinarith [sq_nonneg (‖u‖ - ‖v‖), norm_nonneg (u + v)]

private lemma integral_norm_sq_Lp_eq {α : Type*} {m : MeasurableSpace α} {μ : Measure α}
    (f : Lp ℂ 2 μ) : ∫ a : α, ‖f a‖ ^ 2 ∂μ = ‖f‖ ^ 2 := by
  have h := L2.inner_def (𝕜 := ℂ) f f
  rw [inner_self_eq_norm_sq_to_K, show (fun a : α ↦ ⟪f a, f a⟫_ℂ) =
      fun a : α ↦ ((‖f a‖ ^ 2 : ℝ) : ℂ) by ext a; simp [inner_self_eq_norm_sq_to_K],
    integral_complex_ofReal] at h
  simpa [← Complex.ofReal_pow] using congrArg Complex.re h.symm

private lemma integral_norm_sq_toLp_eq {α : Type*} {m : MeasurableSpace α} {μ : Measure α}
    {f : α → ℂ} (hf : MemLp f 2 μ) : ∫ a : α, ‖f a‖ ^ 2 ∂μ = ‖hf.toLp f‖ ^ 2 := by
  rw [← integral_norm_sq_Lp_eq (hf.toLp f)]
  exact integral_congr_ae (hf.coeFn_toLp.mono fun _ h ↦ by dsimp only; rw [h])

/-- Almost-everywhere equality on `imagAxisMeasure` is equivalent to almost-everywhere equality
along the parameterization `ω ↦ I * ω` with respect to Lebesgue measure on `ℝ`. -/
theorem ae_imagAxisMeasure_iff {f g : ℂ → ℂ} :
    f =ᵐ[imagAxisMeasure] g ↔ ∀ᵐ ω : ℝ, f (I * (ω : ℂ)) = g (I * (ω : ℂ)) := by
  have hc₀ : ENNReal.ofReal (2 * Real.pi)⁻¹ ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (inv_pos.mpr Real.two_pi_pos)).ne'
  rw [imagAxisMeasure_def, EventuallyEq, Filter.Eventually, Measure.ae_ennreal_smul_measure_eq hc₀]
  refine ⟨fun h ↦ by
      simpa only [imagAxisParam_def] using
        (measurableEmbedding_imagAxisParam.ae_map_iff (p := fun s ↦ f s = g s)).mp h,
    fun h ↦ ?_⟩
  obtain ⟨S, hS_sub, hS_meas, hS_zero⟩ := exists_measurable_superset_of_null
    (show volume {ω : ℝ | f (imagAxisParam ω) ≠ g (imagAxisParam ω)} = 0 by
      simpa [ae_iff, imagAxisParam_def] using h)
  have hsub : {s : ℂ | f s ≠ g s} ⊆ imagAxisParam '' S ∪ (range imagAxisParam)ᶜ := fun s hs ↦ by
    by_cases hrange : s ∈ range imagAxisParam
    · obtain ⟨ω, rfl⟩ := hrange; exact Or.inl ⟨ω, hS_sub hs, rfl⟩
    · exact Or.inr hrange
  refine measure_mono_null hsub (measure_union_null ?_ ?_)
  · rw [Measure.map_apply measurableEmbedding_imagAxisParam.measurable
        (measurableEmbedding_imagAxisParam.measurableSet_image.mpr hS_meas),
      measurableEmbedding_imagAxisParam.injective.preimage_image]
    exact hS_zero
  · rw [Measure.map_apply measurableEmbedding_imagAxisParam.measurable
        measurableEmbedding_imagAxisParam.measurableSet_range.compl]; simp

/-- Two functions in `H²(ℂ_+)` agreeing on `openRightHalfPlane` agree `imagAxisMeasure`-a.e. -/
theorem isInHalfPlaneHardy_ae_eq_of_eqOn {F G : ℂ → ℂ}
    (hF : IsInHalfPlaneHardy F) (hG : IsInHalfPlaneHardy G)
    (heq : ∀ z ∈ openRightHalfPlane, F z = G z) : F =ᵐ[imagAxisMeasure] G := by
  obtain ⟨τ, hτ, hrep, hnorm, -, -⟩ := paleyWiener_converse (hF.sub hG)
  have hτ0 : τ =ᵐ[volume.restrict (Ioi (0 : ℝ))] 0 :=
    ae_eq_zero_Ioi_of_forall_halfPlaneLaplace_eq_zero hτ fun w hw ↦ by
      have hw' : (w : ℂ) ∈ openRightHalfPlane := by rw [mem_openRightHalfPlane_iff]; simpa using hw
      rw [← hrep _ hw', heq _ hw', sub_self]
  have hnorm0 : halfPlaneHardyNormSq (fun s ↦ F s - G s) = 0 := by
    rw [hnorm]; exact integral_eq_zero_of_ae (hτ0.mono fun _ ht ↦ by simp [ht])
  rw [halfPlaneHardyNormSq_def] at hnorm0
  exact ((integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _)
    (hF.sub hG).integrable_sq_imagAxisMeasure).mp hnorm0).mono fun _ hs ↦
      sub_eq_zero.mp (by simpa using hs)

/-- Every `IsInHalfPlaneHardy` function belongs to `L²(imagAxisMeasure)`. -/
theorem memLp_of_isInHalfPlaneHardy {F : ℂ → ℂ} (hF : IsInHalfPlaneHardy F) :
    MemLp F 2 imagAxisMeasure := by
  have hbm : AEStronglyMeasurable (F ∘ imagAxisParam) volume := by
    convert hF.aestronglyMeasurable_boundary using 1; ext ω; simp [imagAxisParam_def]
  have haes : AEStronglyMeasurable F imagAxisMeasure := by
    rw [imagAxisMeasure_def]
    exact (measurableEmbedding_imagAxisParam.aestronglyMeasurable_map_iff.mpr hbm).smul_measure _
  exact (memLp_two_iff_integrable_sq_norm haes).mpr hF.integrable_sq_imagAxisMeasure

end Helpers

/-! ### Intrinsic Vertical-`L²` Paley–Wiener Theorem and Bounded Multipliers -/

section VerticalHardy

/-- The intrinsic vertical-`L²` Hardy condition on `openRightHalfPlane`: `F₀` is holomorphic on
`openRightHalfPlane` and has uniformly bounded vertical `L²` integrals on `{x + iω : ω ∈ ℝ}` for
all `x > 0`. -/
def HasHalfPlaneVerticalL2Bound (F₀ : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ F₀ openRightHalfPlane ∧
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x : ℝ, 0 < x →
      Integrable (fun ω : ℝ ↦ ‖F₀ ((x : ℂ) + I * (ω : ℂ))‖ ^ 2) volume ∧
        (∫ ω : ℝ, ‖F₀ ((x : ℂ) + I * (ω : ℂ))‖ ^ 2) ≤ M

/-- Definitional expansion of `Complex.HasHalfPlaneVerticalL2Bound`. -/
theorem hasHalfPlaneVerticalL2Bound_def (F₀ : ℂ → ℂ) :
    HasHalfPlaneVerticalL2Bound F₀ =
      (DifferentiableOn ℂ F₀ openRightHalfPlane ∧
        ∃ M : ℝ, 0 ≤ M ∧ ∀ x : ℝ, 0 < x →
          Integrable (fun ω : ℝ ↦ ‖F₀ ((x : ℂ) + I * (ω : ℂ))‖ ^ 2) volume ∧
            (∫ ω : ℝ, ‖F₀ ((x : ℂ) + I * (ω : ℂ))‖ ^ 2) ≤ M) := by
  rw [HasHalfPlaneVerticalL2Bound]

/-- Characterization of `Complex.HasHalfPlaneVerticalL2Bound` via holomorphicity on
`openRightHalfPlane` and uniformly bounded vertical `L²` integrals. -/
theorem hasHalfPlaneVerticalL2Bound_iff {F₀ : ℂ → ℂ} :
    HasHalfPlaneVerticalL2Bound F₀ ↔
      DifferentiableOn ℂ F₀ openRightHalfPlane ∧
        ∃ M : ℝ, 0 ≤ M ∧ ∀ x : ℝ, 0 < x →
          Integrable (fun ω : ℝ ↦ ‖F₀ ((x : ℂ) + I * (ω : ℂ))‖ ^ 2) volume ∧
            (∫ ω : ℝ, ‖F₀ ((x : ℂ) + I * (ω : ℂ))‖ ^ 2) ≤ M := by
  rw [HasHalfPlaneVerticalL2Bound]

/-- The zero function satisfies `HasHalfPlaneVerticalL2Bound`. -/
theorem hasHalfPlaneVerticalL2Bound_zero : HasHalfPlaneVerticalL2Bound (fun _ : ℂ ↦ (0 : ℂ)) :=
  ⟨differentiableOn_const _, ⟨0, le_rfl, fun _ _ ↦ ⟨by simp, by simp⟩⟩⟩

/-- `HasHalfPlaneVerticalL2Bound` depends only on the values on `openRightHalfPlane`. -/
theorem HasHalfPlaneVerticalL2Bound.congr {F₀ G₀ : ℂ → ℂ} (hF : HasHalfPlaneVerticalL2Bound F₀)
    (heq : EqOn F₀ G₀ openRightHalfPlane) : HasHalfPlaneVerticalL2Bound G₀ := by
  obtain ⟨hdiff, M, hM0, hM⟩ := hF
  refine ⟨hdiff.congr fun z hz ↦ (heq hz).symm, M, hM0, fun x hx ↦ ?_⟩
  rw [show (fun ω : ℝ ↦ ‖G₀ ((x : ℂ) + I * (ω : ℂ))‖ ^ 2) =
      fun ω : ℝ ↦ ‖F₀ ((x : ℂ) + I * (ω : ℂ))‖ ^ 2 from
    funext fun ω ↦ by rw [heq (vertical_mem_openRightHalfPlane hx ω)]]
  exact hM x hx

/-- Bounded holomorphic multipliers on `openRightHalfPlane` preserve
`HasHalfPlaneVerticalL2Bound`. -/
theorem HasHalfPlaneVerticalL2Bound.mul_of_norm_le {m F₀ : ℂ → ℂ} {B : ℝ}
    (hm_diff : DifferentiableOn ℂ m openRightHalfPlane)
    (hm_le : ∀ s ∈ openRightHalfPlane, ‖m s‖ ≤ B) (hF : HasHalfPlaneVerticalL2Bound F₀) :
    HasHalfPlaneVerticalL2Bound (fun s ↦ m s * F₀ s) := by
  obtain ⟨hdiff, M, hM0, hM⟩ := hF
  have hB : 0 ≤ B := (norm_nonneg (m 1)).trans (hm_le 1 (by simp))
  refine ⟨hm_diff.mul hdiff, B ^ 2 * M, by positivity, fun x hx ↦ ?_⟩
  have hpt : ∀ ω : ℝ, ‖m ((x : ℂ) + I * (ω : ℂ)) * F₀ ((x : ℂ) + I * (ω : ℂ))‖ ^ 2 ≤
      B ^ 2 * ‖F₀ ((x : ℂ) + I * (ω : ℂ))‖ ^ 2 := fun ω ↦ by
    rw [norm_mul, mul_pow]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (norm_nonneg _) (hm_le _ (vertical_mem_openRightHalfPlane hx ω)) 2)
      (sq_nonneg _)
  have hint : Integrable (fun ω : ℝ ↦ ‖m ((x : ℂ) + I * (ω : ℂ)) *
      F₀ ((x : ℂ) + I * (ω : ℂ))‖ ^ 2) volume :=
    ((hM x hx).1.const_mul (B ^ 2)).mono'
      ((continuous_vertical_slice (hm_diff.mul hdiff) hx).norm.pow 2).aestronglyMeasurable
      (ae_of_all _ fun ω ↦ by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hpt ω)
  exact ⟨hint, (integral_mono hint ((hM x hx).1.const_mul (B ^ 2)) hpt).trans
    (by rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left (hM x hx).2 (sq_nonneg B))⟩

/-- `HasHalfPlaneVerticalL2Bound` is closed under complex scalar multiplication. -/
theorem HasHalfPlaneVerticalL2Bound.smul (c : ℂ) {F₀ : ℂ → ℂ}
    (hF : HasHalfPlaneVerticalL2Bound F₀) : HasHalfPlaneVerticalL2Bound (fun s ↦ c * F₀ s) :=
  hF.mul_of_norm_le (differentiableOn_const c) (fun _ _ ↦ le_rfl)

/-- `HasHalfPlaneVerticalL2Bound` is closed under negation. -/
theorem HasHalfPlaneVerticalL2Bound.neg {F₀ : ℂ → ℂ} (hF : HasHalfPlaneVerticalL2Bound F₀) :
    HasHalfPlaneVerticalL2Bound (fun s ↦ -F₀ s) := by
  simpa using hF.smul (-1 : ℂ)

/-- `HasHalfPlaneVerticalL2Bound` is closed under addition. -/
theorem HasHalfPlaneVerticalL2Bound.add {F₀ G₀ : ℂ → ℂ}
    (hF : HasHalfPlaneVerticalL2Bound F₀) (hG : HasHalfPlaneVerticalL2Bound G₀) :
    HasHalfPlaneVerticalL2Bound (fun s ↦ F₀ s + G₀ s) := by
  obtain ⟨hF_diff, MF, hMF0, hMF⟩ := hF; obtain ⟨hG_diff, MG, hMG0, hMG⟩ := hG
  refine ⟨hF_diff.add hG_diff, 2 * MF + 2 * MG, by positivity, fun x hx ↦ ?_⟩
  have hdom : Integrable (fun ω : ℝ ↦
      2 * ‖F₀ ((x : ℂ) + I * (ω : ℂ))‖ ^ 2 + 2 * ‖G₀ ((x : ℂ) + I * (ω : ℂ))‖ ^ 2) volume :=
    ((hMF x hx).1.const_mul 2).add ((hMG x hx).1.const_mul 2)
  have hint : Integrable (fun ω : ℝ ↦
      ‖F₀ ((x : ℂ) + I * (ω : ℂ)) + G₀ ((x : ℂ) + I * (ω : ℂ))‖ ^ 2) volume :=
    hdom.mono'
      ((continuous_vertical_slice (hF_diff.add hG_diff) hx).norm.pow 2).aestronglyMeasurable
      (ae_of_all _ fun ω ↦ by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact norm_add_sq_le_two)
  refine ⟨hint, (integral_mono hint hdom fun _ ↦ norm_add_sq_le_two).trans ?_⟩
  rw [integral_add ((hMF x hx).1.const_mul 2) ((hMG x hx).1.const_mul 2),
    integral_const_mul, integral_const_mul]
  linarith [(hMF x hx).2, (hMG x hx).2]

/-- `HasHalfPlaneVerticalL2Bound` is closed under subtraction. -/
theorem HasHalfPlaneVerticalL2Bound.sub {F₀ G₀ : ℂ → ℂ}
    (hF : HasHalfPlaneVerticalL2Bound F₀) (hG : HasHalfPlaneVerticalL2Bound G₀) :
    HasHalfPlaneVerticalL2Bound (fun s ↦ F₀ s - G₀ s) := by
  simpa [sub_eq_add_neg] using hF.add hG.neg

/-- Every `F ∈ H²(ℂ_+)` satisfies `HasHalfPlaneVerticalL2Bound`. -/
theorem IsInHalfPlaneHardy.hasHalfPlaneVerticalL2Bound {F : ℂ → ℂ} (hF : IsInHalfPlaneHardy F) :
    HasHalfPlaneVerticalL2Bound F := by
  obtain ⟨M, hM⟩ := hF.exists_uniform_bound
  exact ⟨hF.differentiableOn, max M 0, le_max_right _ _,
    fun x hx ↦ ⟨(hM x hx).1, (hM x hx).2.trans (le_max_left _ _)⟩⟩

private lemma exists_norm_le_re_ge_of_vertical_bound {F₀ : ℂ → ℂ}
    (hdiff : DifferentiableOn ℂ F₀ openRightHalfPlane) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ x : ℝ, 0 < x →
      Integrable (fun ω : ℝ ↦ ‖F₀ ((x : ℂ) + I * (ω : ℂ))‖ ^ 2) volume ∧
        (∫ ω : ℝ, ‖F₀ ((x : ℂ) + I * (ω : ℂ))‖ ^ 2) ≤ M)
    {ε : ℝ} (hε : 0 < ε) : ∃ B : ℝ, 0 ≤ B ∧ ∀ s : ℂ, ε ≤ s.re → ‖F₀ s‖ ≤ B := by
  set σ₀ : ℝ := ε / 2; have hσ₀ : 0 < σ₀ := half_pos hε
  let f : ℝ → ℂ := fun t ↦ F₀ ((σ₀ : ℂ) + (t : ℂ) * I)
  have hcont_f : Continuous f := by
    simpa only [f, mul_comm _ I] using continuous_vertical_slice hdiff hσ₀
  have hunit : ∀ x : ℝ, 0 < x → ∀ a : ℝ,
      ∫ t in a..(a + 1), ‖F₀ ((x : ℂ) + (t : ℂ) * I)‖ ^ 2 ≤ M := fun x hx a ↦ by
    have hint_x : Integrable (fun t : ℝ ↦ ‖F₀ ((x : ℂ) + (t : ℂ) * I)‖ ^ 2) volume := by
      simpa only [mul_comm _ I] using (hM x hx).1
    rw [intervalIntegral.integral_of_le (by linarith)]
    exact (setIntegral_le_integral hint_x (ae_of_all _ fun _ ↦ sq_nonneg _)).trans
      (by simpa only [mul_comm _ I] using (hM x hx).2)
  have hhardy : IsRightHalfPlaneHardy F₀ f σ₀ := by
    rw [isRightHalfPlaneHardy_iff]
    refine ⟨(hdiff.analyticOnNhd isOpen_openRightHalfPlane).mono fun s hs ↦ by
        rw [mem_openRightHalfPlane_iff]; exact hσ₀.trans hs,
      hcont_f.aestronglyMeasurable, fun a b hab ↦ ?_, M, hM0,
      fun a ↦ ⟨(hcont_f.norm.pow 2).continuousOn.integrableOn_Icc, hunit σ₀ hσ₀ a⟩,
      fun η hη a ↦ hunit (σ₀ + η) (by linarith) a⟩
    let G : ℝ → ℝ → ℝ := fun η t ↦ ‖F₀ (((σ₀ + η : ℝ) : ℂ) + (t : ℂ) * I) - f t‖ ^ 2
    have hcomp : ContinuousOn (fun p : ℝ × ℝ ↦ (((σ₀ + p.1 : ℝ) : ℂ) + (p.2 : ℂ) * I))
        (Icc 0 1 ×ˢ Icc a b) :=
      (Continuous.continuousOn (by fun_prop))
    have hG_joint : ContinuousOn (fun p : ℝ × ℝ ↦ G p.1 p.2) (Icc 0 1 ×ˢ Icc a b) :=
      ((hdiff.continuousOn.comp hcomp fun p hp ↦ by
        rw [mem_openRightHalfPlane_iff]; simp; linarith [hp.1.1]).sub
        (hcont_f.comp continuous_snd).continuousOn).norm.pow 2
    obtain ⟨K, hK⟩ := (isCompact_Icc.prod isCompact_Icc).bddAbove_image hG_joint
    simpa only [intervalIntegral.integral_zero] using
      intervalIntegral.tendsto_integral_filter_of_dominated_convergence (μ := volume)
        (a := a) (b := b) (l := 𝓝[>] (0 : ℝ)) (F := G) (f := fun _ ↦ 0) (bound := fun _ ↦ K)
        (eventually_nhdsWithin_of_forall fun η (hη : 0 < η) ↦
          (((hdiff.continuousOn.comp_continuous (by fun_prop) fun t ↦ by
            rw [mem_openRightHalfPlane_iff]; simp; linarith).sub hcont_f).norm.pow 2
            |>.aestronglyMeasurable.restrict))
        (by
          filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with η ⟨hη0, hη1⟩
          refine ae_of_all _ fun t ht ↦ ?_
          rw [uIoc_of_le hab] at ht; rw [Real.norm_of_nonneg (sq_nonneg _)]
          exact hK ⟨(η, t), ⟨⟨hη0.le, hη1.le⟩, Ioc_subset_Icc_self ht⟩, rfl⟩)
        intervalIntegrable_const
        (ae_of_all _ fun t _ ↦ by
          have hc1 : ContinuousAt (fun η : ℝ ↦ (((σ₀ + η : ℝ) : ℂ) + (t : ℂ) * I)) 0 := by fun_prop
          have hc2 : ContinuousAt F₀ ((σ₀ : ℂ) + (t : ℂ) * I) :=
            hdiff.continuousOn.continuousAt (isOpen_openRightHalfPlane.mem_nhds
              (by rw [mem_openRightHalfPlane_iff]; simp [hσ₀]))
          have hlim : Tendsto (fun η : ℝ ↦ G η t) (𝓝 (0 : ℝ)) (𝓝 0) := by
            simpa [G, f] using
              (((hc2.comp_of_eq hc1 (by simp)).sub
                (continuousAt_const : ContinuousAt (fun _ : ℝ ↦ f t) 0)).norm.tendsto.pow 2)
          exact hlim.mono_left nhdsWithin_le_nhds)
  simpa [σ₀, add_halves] using hhardy.exists_norm_le_on_re_ge (half_pos hε)

private lemma exists_sigma_shift_of_vertical_bound {F₀ : ℂ → ℂ}
    (hdiff : DifferentiableOn ℂ F₀ openRightHalfPlane) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ x : ℝ, 0 < x →
      Integrable (fun ω : ℝ ↦ ‖F₀ ((x : ℂ) + I * (ω : ℂ))‖ ^ 2) volume ∧
        (∫ ω : ℝ, ‖F₀ ((x : ℂ) + I * (ω : ℂ))‖ ^ 2) ≤ M)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ σ : ℝ → ℂ, MemLp σ 2 (volume.restrict (Ioi (0 : ℝ))) ∧
      (∀ s ∈ openRightHalfPlane, F₀ (s + (ε : ℂ)) = halfPlaneLaplace σ s) ∧
      ∫ t in Ioi (0 : ℝ), ‖σ t‖ ^ 2 ≤ M / (2 * Real.pi) := by
  obtain ⟨B, -, hB⟩ := exists_norm_le_re_ge_of_vertical_bound hdiff hM0 hM hε
  let δ : ℕ → ℝ := fun k ↦ ((k : ℝ) + 1)⁻¹
  have hδ_pos : ∀ k : ℕ, 0 < δ k := fun k ↦ inv_pos.mpr (by positivity)
  have hδ_lim : Tendsto δ atTop (𝓝 (0 : ℝ)) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  let G : ℕ → ℂ → ℂ := fun k s ↦ (1 + (δ k : ℂ) * s)⁻¹ * F₀ (s + (ε : ℂ))
  have hshift_diff : DifferentiableOn ℂ (fun s ↦ F₀ (s + (ε : ℂ))) {s : ℂ | -(ε / 2) < s.re} :=
    hdiff.comp (differentiable_id.add_const (ε : ℂ)).differentiableOn fun s hs ↦ by
      rw [mem_openRightHalfPlane_iff]; simp only [add_re, ofReal_re]
      linarith [show -(ε / 2) < s.re from hs]
  have hG_hardy : ∀ k : ℕ, IsInHalfPlaneHardy (G k) := fun k ↦ by
    have hne : ∀ s ∈ closedRightHalfPlane, 1 + (δ k : ℂ) * s ≠ 0 := fun s hs h0 ↦ by
      have hre := congrArg Complex.re h0
      simp only [add_re, one_re, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero, zero_re] at hre
      linarith [mul_nonneg (hδ_pos k).le (mem_closedRightHalfPlane_iff.mp hs)]
    refine isInHalfPlaneHardy_of_norm_le_div
      (((continuousOn_const.add (continuousOn_const.mul continuousOn_id)).inv₀ hne).mul
        (hshift_diff.continuousOn.mono fun s hs ↦ by
          change -(ε / 2) < s.re; linarith [mem_closedRightHalfPlane_iff.mp hs]))
      (((differentiableOn_const 1 |>.add ((differentiableOn_const (δ k : ℂ)).mul
        differentiableOn_id)).inv fun s hs ↦
          hne s (openRightHalfPlane_subset_closedRightHalfPlane hs)).mul
        (hshift_diff.mono fun s hs ↦ by
          change -(ε / 2) < s.re; linarith [mem_openRightHalfPlane_iff.mp hs]))
      ⟨3 * B / min 1 (δ k), fun s hs ↦ ?_⟩
    have hden_ge1 : 1 ≤ ‖1 + (δ k : ℂ) * s‖ :=
      (by simp only [add_re, one_re, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]
          linarith [mul_nonneg (hδ_pos k).le (mem_closedRightHalfPlane_iff.mp hs)] :
        1 ≤ (1 + (δ k : ℂ) * s).re).trans (Complex.re_le_norm _)
    have htri := norm_sub_le (1 + (δ k : ℂ) * s) 1
    rw [add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hδ_pos k).le,
      norm_one] at htri
    have hmin_pos : 0 < min 1 (δ k) := lt_min one_pos (hδ_pos k)
    have hden_low : min 1 (δ k) * (1 + ‖s‖) ≤ 3 * ‖1 + (δ k : ℂ) * s‖ := by
      calc min 1 (δ k) * (1 + ‖s‖) = min 1 (δ k) + min 1 (δ k) * ‖s‖ := by ring
        _ ≤ 1 + δ k * ‖s‖ := add_le_add (min_le_left _ _)
            (mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg _))
        _ ≤ 3 * ‖1 + (δ k : ℂ) * s‖ := by linarith
    have hinv_le : ‖1 + (δ k : ℂ) * s‖⁻¹ ≤ 3 / min 1 (δ k) / (1 + ‖s‖) := by
      rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
      calc 1 + ‖s‖ = (min 1 (δ k))⁻¹ * (min 1 (δ k) * (1 + ‖s‖)) := by field_simp [hmin_pos.ne']
        _ ≤ (min 1 (δ k))⁻¹ * (3 * ‖1 + (δ k : ℂ) * s‖) := by gcongr
        _ = 3 / min 1 (δ k) * ‖1 + (δ k : ℂ) * s‖ := by ring
    rw [norm_mul, norm_inv]
    exact (mul_le_mul hinv_le (hB _ (by
      simp only [add_re, ofReal_re]; linarith [mem_closedRightHalfPlane_iff.mp hs]))
      (norm_nonneg _) (by positivity)).trans_eq (by ring)
  choose σ hσ_mem hσ_rep hσ_norm _ _ using fun k ↦ paleyWiener_converse (hG_hardy k)
  let S : ℕ → Lp ℂ 2 (volume.restrict (Ioi (0 : ℝ))) := fun k ↦ (hσ_mem k).toLp (σ k)
  let fε : ℝ → ℂ := fun ω ↦ F₀ ((ε : ℂ) + I * (ω : ℂ))
  have hfε_int : Integrable (fun ω : ℝ ↦ ‖fε ω‖ ^ 2) volume := (hM ε hε).1
  have hfε_mem : MemLp fε 2 volume :=
    (memLp_two_iff_integrable_sq_norm (continuous_vertical_slice hdiff hε).aestronglyMeasurable).mpr
      hfε_int
  have hGk_dom : ∀ k : ℕ, ∀ ω : ℝ, ‖(1 + (δ k : ℂ) * (I * (ω : ℂ)))⁻¹‖ ≤ 1 := fun k ω ↦ by
    rw [norm_inv]; exact inv_le_one_of_one_le₀
      ((by simp : (1 : ℝ) ≤ (1 + (δ k : ℂ) * (I * (ω : ℂ))).re).trans (Complex.re_le_norm _))
  have hGk_eq : ∀ k : ℕ, ∀ ω : ℝ, G k (I * (ω : ℂ)) = (1 + (δ k : ℂ) * (I * (ω : ℂ)))⁻¹ * fε ω :=
    fun k ω ↦ by simp [G, fε, add_comm]
  have hGk_mem : ∀ k : ℕ, MemLp (fun ω : ℝ ↦ G k (I * (ω : ℂ))) 2 volume := fun k ↦
    (memLp_two_iff_integrable_sq_norm (hG_hardy k).aestronglyMeasurable_boundary).mpr
      (hG_hardy k).integrable_sq_boundary
  let gLp : ℕ → Lp ℂ 2 (volume : Measure ℝ) := fun k ↦ (hGk_mem k).toLp (fun ω ↦ G k (I * (ω : ℂ)))
  let fLp : Lp ℂ 2 (volume : Measure ℝ) := hfε_mem.toLp fε
  have hgLp_tend : Tendsto gLp atTop (𝓝 fLp) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hnorm_sq : Tendsto (fun k : ℕ ↦ ‖gLp k - fLp‖ ^ 2) atTop (𝓝 0) := by
      have heq : (fun k : ℕ ↦ ‖gLp k - fLp‖ ^ 2) =
          fun k : ℕ ↦ ∫ ω : ℝ, ‖G k (I * (ω : ℂ)) - fε ω‖ ^ 2 := funext fun k ↦ by
        rw [← integral_norm_sq_Lp_eq (gLp k - fLp)]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_sub (gLp k) fLp, (hGk_mem k).coeFn_toLp, hfε_mem.coeFn_toLp]
          with ω h1 h2 h3; rw [h1, Pi.sub_apply, h2, h3]
      rw [heq]
      simpa using tendsto_integral_of_dominated_convergence
        (F := fun k (ω : ℝ) ↦ ‖G k (I * (ω : ℂ)) - fε ω‖ ^ 2) (f := fun _ ↦ 0)
        (bound := fun ω ↦ 4 * ‖fε ω‖ ^ 2)
        (fun k ↦ (((hG_hardy k).aestronglyMeasurable_boundary.sub
          (continuous_vertical_slice hdiff hε).aestronglyMeasurable).norm.pow 2))
        (hfε_int.const_mul 4)
        (fun k ↦ ae_of_all _ fun ω ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _), hGk_eq]
          have h1 : ‖((1 + (δ k : ℂ) * (I * (ω : ℂ)))⁻¹ - 1) * fε ω‖ ≤ 2 * ‖fε ω‖ := by
            rw [norm_mul]
            exact mul_le_mul_of_nonneg_right
              ((norm_sub_le _ _).trans (by linarith [hGk_dom k ω, norm_one (α := ℂ)]))
              (norm_nonneg _)
          calc ‖(1 + (δ k : ℂ) * (I * (ω : ℂ)))⁻¹ * fε ω - fε ω‖ ^ 2
              = ‖((1 + (δ k : ℂ) * (I * (ω : ℂ)))⁻¹ - 1) * fε ω‖ ^ 2 := by ring_nf
            _ ≤ (2 * ‖fε ω‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
            _ = 4 * ‖fε ω‖ ^ 2 := by ring)
        (ae_of_all _ fun ω : ℝ ↦ by
          rw [show (fun k ↦ ‖G k (I * (ω : ℂ)) - fε ω‖ ^ 2) =
              fun k ↦ ‖(1 + (δ k : ℂ) * (I * (ω : ℂ)))⁻¹ * fε ω - fε ω‖ ^ 2 from
            funext fun k ↦ by rw [hGk_eq]]
          have h1 : Tendsto (fun k : ℕ ↦ 1 + (δ k : ℂ) * (I * (ω : ℂ))) atTop (𝓝 1) := by
            simpa using tendsto_const_nhds.add
              ((Complex.continuous_ofReal.tendsto 0 |>.comp hδ_lim).mul_const (I * (ω : ℂ)))
          simpa using (((((by simpa using h1.inv₀ one_ne_zero :
            Tendsto (fun k : ℕ ↦ (1 + (δ k : ℂ) * (I * (ω : ℂ)))⁻¹) atTop (𝓝 1)).mul_const
              (fε ω)).sub (tendsto_const_nhds (x := fε ω))).norm.pow 2)))
    simpa [Real.sqrt_sq (norm_nonneg _)] using hnorm_sq.sqrt
  have hS_dist : ∀ k m : ℕ,
      ‖S k - S m‖ = (Real.sqrt (2 * Real.pi))⁻¹ * ‖gLp k - gLp m‖ := fun k m ↦ by
    obtain ⟨τ, hτ, hτ_rep, hτ_norm, -, -⟩ := paleyWiener_converse ((hG_hardy k).sub (hG_hardy m))
    have hτ_eq : τ =ᵐ[volume.restrict (Ioi (0 : ℝ))] σ k - σ m :=
      ae_eq_Ioi_of_halfPlaneLaplace_eq hτ ((hσ_mem k).sub (hσ_mem m)) fun z hz ↦ by
        rw [← hτ_rep z hz, halfPlaneLaplace_sub (hσ_mem k) (hσ_mem m) hz,
          ← hσ_rep k z hz, ← hσ_rep m z hz]
    have hsub_S : ⇑(S k - S m) =ᵐ[volume.restrict (Ioi (0 : ℝ))] σ k - σ m := by
      filter_upwards [Lp.coeFn_sub (S k) (S m), (hσ_mem k).coeFn_toLp,
        (hσ_mem m).coeFn_toLp] with t ht h1 h2; rw [ht, Pi.sub_apply, h1, h2, Pi.sub_apply]
    have hsub_g : ⇑(gLp k - gLp m) =ᵐ[volume] fun ω ↦ G k (I * (ω : ℂ)) - G m (I * (ω : ℂ)) := by
      filter_upwards [Lp.coeFn_sub (gLp k) (gLp m), (hGk_mem k).coeFn_toLp,
        (hGk_mem m).coeFn_toLp] with ω h1 h2 h3; rw [h1, Pi.sub_apply, h2, h3]
    have hsq : ‖S k - S m‖ ^ 2 = ((Real.sqrt (2 * Real.pi))⁻¹ * ‖gLp k - gLp m‖) ^ 2 := by
      rw [mul_pow, inv_pow, Real.sq_sqrt Real.two_pi_pos.le, ← integral_norm_sq_Lp_eq (S k - S m),
        integral_congr_ae (hsub_S.mono fun _ ht ↦ congrArg (fun z : ℂ ↦ ‖z‖ ^ 2) ht),
        ← integral_congr_ae (hτ_eq.mono fun _ ht ↦ congrArg (fun z : ℂ ↦ ‖z‖ ^ 2) ht),
        ← hτ_norm, halfPlaneHardyNormSq_eq_integral, ← integral_norm_sq_Lp_eq (gLp k - gLp m),
        integral_congr_ae (hsub_g.mono fun _ hω ↦ congrArg (fun z : ℂ ↦ ‖z‖ ^ 2) hω)]
    rw [← Real.sqrt_sq (norm_nonneg (S k - S m)), hsq, Real.sqrt_sq (by positivity)]
  have hS_cauchy : CauchySeq S := by
    rw [Metric.cauchySeq_iff]; intro η hη
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hgLp_tend.cauchySeq
      (η * Real.sqrt (2 * Real.pi)) (by positivity)
    refine ⟨N, fun k hk m hm ↦ ?_⟩
    rw [dist_eq_norm, hS_dist k m]
    have h1 : ‖gLp k - gLp m‖ < η * Real.sqrt (2 * Real.pi) := by
      simpa [dist_eq_norm] using hN k hk m hm
    calc (Real.sqrt (2 * Real.pi))⁻¹ * ‖gLp k - gLp m‖
        < (Real.sqrt (2 * Real.pi))⁻¹ * (η * Real.sqrt (2 * Real.pi)) :=
          mul_lt_mul_of_pos_left h1 (inv_pos.mpr (Real.sqrt_pos.mpr Real.two_pi_pos))
      _ = η := by field_simp [(Real.sqrt_pos.mpr Real.two_pi_pos).ne']
  obtain ⟨S_lim, hS_lim⟩ := cauchySeq_tendsto_of_complete hS_cauchy
  refine ⟨S_lim, Lp.memLp S_lim, fun s hs ↦ ?_, ?_⟩
  · have hlim_lhs : Tendsto (fun k : ℕ ↦ G k s) atTop (𝓝 (F₀ (s + (ε : ℂ)))) := by
      have h1 : Tendsto (fun k : ℕ ↦ 1 + (δ k : ℂ) * s) atTop (𝓝 1) := by
        simpa using tendsto_const_nhds.add
          ((Complex.continuous_ofReal.tendsto 0 |>.comp hδ_lim).mul_const s)
      simpa [G] using (by simpa using h1.inv₀ one_ne_zero :
        Tendsto (fun k : ℕ ↦ (1 + (δ k : ℂ) * s)⁻¹) atTop (𝓝 1)).mul_const (F₀ (s + (ε : ℂ)))
    have hlim_rhs : Tendsto (fun k : ℕ ↦ G k s) atTop (𝓝 (halfPlaneLaplace (S_lim : ℝ → ℂ) s)) := by
      rw [show (fun k : ℕ ↦ G k s) = fun k : ℕ ↦ halfPlaneLaplace (S k : ℝ → ℂ) s from
          funext fun k ↦ by
            rw [hσ_rep k s hs]
            exact congrFun (halfPlaneLaplace_congr_ae (hσ_mem k).coeFn_toLp.symm) s,
        tendsto_iff_norm_sub_tendsto_zero]
      have hmul_lim : Tendsto (fun k : ℕ ↦ (2 * s.re) ^ (-(1 / 2 : ℝ)) * ‖S k - S_lim‖)
          atTop (𝓝 0) := by
        simpa using (tendsto_const_nhds :
          Tendsto (fun _ : ℕ ↦ (2 * s.re) ^ (-(1 / 2 : ℝ))) atTop (𝓝 _)).mul
          (tendsto_iff_norm_sub_tendsto_zero.mp hS_lim)
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hmul_lim
      rw [← halfPlaneLaplace_sub (Lp.memLp (S k)) (Lp.memLp S_lim) hs]
      have hcs := norm_halfPlaneLaplace_le (Lp.memLp (S k - S_lim)) hs
      rwa [congrFun (halfPlaneLaplace_congr_ae (Lp.coeFn_sub (S k) S_lim)) s,
        integral_norm_sq_Lp_eq (S k - S_lim), ← Real.sqrt_eq_rpow,
        Real.sqrt_sq (norm_nonneg _)] at hcs
    exact tendsto_nhds_unique hlim_lhs hlim_rhs
  · have hSk_le : ∀ k : ℕ, ‖S k‖ ^ 2 ≤ M / (2 * Real.pi) := fun k ↦ by
      rw [← integral_norm_sq_toLp_eq (hσ_mem k), ← hσ_norm k, halfPlaneHardyNormSq_eq_integral]
      have hle_int : ∫ ω : ℝ, ‖G k (I * (ω : ℂ))‖ ^ 2 ≤ ∫ ω : ℝ, ‖fε ω‖ ^ 2 :=
        integral_mono (hG_hardy k).integrable_sq_boundary hfε_int fun ω ↦ by
          rw [hGk_eq, norm_mul, mul_pow]
          exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ (norm_nonneg _) (hGk_dom k ω))
      calc (2 * Real.pi)⁻¹ * ∫ ω : ℝ, ‖G k (I * (ω : ℂ))‖ ^ 2
          ≤ (2 * Real.pi)⁻¹ * ∫ ω : ℝ, ‖fε ω‖ ^ 2 := by gcongr
        _ ≤ (2 * Real.pi)⁻¹ * M := by gcongr; exact (hM ε hε).2
        _ = M / (2 * Real.pi) := by ring
    rw [integral_norm_sq_Lp_eq S_lim]
    exact le_of_tendsto (hS_lim.norm.pow 2) (Eventually.of_forall hSk_le)

/-- **Intrinsic Vertical-`L²` Paley–Wiener Theorem**:
every holomorphic function `F₀` on `openRightHalfPlane` with uniform vertical `L²` bound `M` is
the unilateral Laplace transform of a unique `σ ∈ L²(0, ∞)` satisfying `∫₀^∞ |σ(t)|² dt ≤ M/(2π)`
and the exact vertical supremum norm identity. -/
theorem exists_memLp_halfPlaneLaplace_of_vertical_bound {F₀ : ℂ → ℂ}
    (hdiff : DifferentiableOn ℂ F₀ openRightHalfPlane) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ x : ℝ, 0 < x →
      Integrable (fun ω : ℝ ↦ ‖F₀ ((x : ℂ) + I * (ω : ℂ))‖ ^ 2) volume ∧
        (∫ ω : ℝ, ‖F₀ ((x : ℂ) + I * (ω : ℂ))‖ ^ 2) ≤ M) :
    ∃ σ : ℝ → ℂ,
      MemLp σ 2 (volume.restrict (Ioi (0 : ℝ))) ∧
        (∀ z ∈ openRightHalfPlane, F₀ z = halfPlaneLaplace σ z) ∧
        IsInHalfPlaneHardy (halfPlaneLaplaceExt σ) ∧
        halfPlaneHardyNormSq (halfPlaneLaplaceExt σ) = ∫ t in Ioi (0 : ℝ), ‖σ t‖ ^ 2 ∧
        ∫ t in Ioi (0 : ℝ), ‖σ t‖ ^ 2 ≤ M / (2 * Real.pi) ∧
        ∫ t in Ioi (0 : ℝ), ‖σ t‖ ^ 2 =
          ⨆ x : Ioi (0 : ℝ), (2 * Real.pi)⁻¹ * ∫ ω : ℝ, ‖F₀ (((x : ℝ) : ℂ) + I * (ω : ℂ))‖ ^ 2 ∧
        (∀ μ : ℝ → ℂ, MemLp μ 2 (volume.restrict (Ioi (0 : ℝ))) →
          (∀ z ∈ openRightHalfPlane, F₀ z = halfPlaneLaplace μ z) →
          μ =ᵐ[volume.restrict (Ioi (0 : ℝ))] σ) := by
  let ε : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1)⁻¹
  have hε_pos : ∀ n : ℕ, 0 < ε n := fun n ↦ inv_pos.mpr (by positivity)
  have hε_lim : Tendsto ε atTop (𝓝 (0 : ℝ)) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  choose σn hσn_mem hσn_rep hσn_bound using
    fun n : ℕ ↦ exists_sigma_shift_of_vertical_bound hdiff hM0 hM (hε_pos n)
  let σ : ℝ → ℂ := fun t ↦ (Real.exp t : ℂ) * σn 0 t
  have hcompat : ∀ n : ℕ, σ =ᵐ[volume.restrict (Ioi (0 : ℝ))]
      fun t ↦ (Real.exp (ε n * t) : ℂ) * σn n t := fun n ↦ by
    let d : ℝ := 1 - ε n
    have hd0 : 0 ≤ d := by
      have : ε n ≤ 1 := inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
      linarith
    let μn : ℝ → ℂ := fun t ↦ (Real.exp (-d * t) : ℂ) * σn n t
    have hμn_mem : MemLp μn 2 (volume.restrict (Ioi (0 : ℝ))) := by
      refine (hσn_mem n).mono
        ((Continuous.aestronglyMeasurable (by fun_prop)).mul (hσn_mem n).aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
      exact mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.mpr (by nlinarith))
    have hlap_eq : ∀ s ∈ openRightHalfPlane,
        halfPlaneLaplace (σn 0) s = halfPlaneLaplace μn s := fun s hs ↦ by
      have hsd : s + (d : ℂ) ∈ openRightHalfPlane := by
        rw [mem_openRightHalfPlane_iff]; simp only [add_re, ofReal_re]
        linarith [mem_openRightHalfPlane_iff.mp hs]
      have h1 : halfPlaneLaplace (σn 0) s = F₀ (s + (1 : ℂ)) := by
        have := hσn_rep 0 s hs; simpa [ε] using this.symm
      rw [h1, show s + (1 : ℂ) = (s + (d : ℂ)) + (ε n : ℂ) by dsimp [d]; push_cast; ring,
        hσn_rep n _ hsd, halfPlaneLaplace_def, halfPlaneLaplace_def]
      refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
      dsimp only [μn]
      rw [Complex.ofReal_exp, mul_right_comm (cexp ↑(-d * t)) (σn n t), ← Complex.exp_add,
        mul_comm (σn n t)]
      congr 2; push_cast; ring
    filter_upwards [ae_eq_Ioi_of_halfPlaneLaplace_eq (hσn_mem 0) hμn_mem hlap_eq] with t ht
    dsimp only [σ, μn] at ht ⊢
    rw [ht, ← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add,
      show t + (-d * t) = ε n * t by dsimp [d]; ring]
  have hσ_meas : AEStronglyMeasurable σ (volume.restrict (Ioi (0 : ℝ))) :=
    (Continuous.aestronglyMeasurable (by fun_prop)).mul (hσn_mem 0).aestronglyMeasurable
  let σm : ℝ → ℂ := hσ_meas.mk σ
  have hσ_ae : σ =ᵐ[volume.restrict (Ioi (0 : ℝ))] σm := hσ_meas.ae_eq_mk
  have hσ_lint : ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (‖σ t‖ ^ 2) ≤
      ENNReal.ofReal (M / (2 * Real.pi)) := by
    let g : ℕ → ℝ → ℝ≥0∞ := fun k t ↦ (Ioc (0 : ℝ) (k : ℝ)).indicator
      (fun t ↦ ENNReal.ofReal (‖σm t‖ ^ 2)) t
    have hg_meas : ∀ k : ℕ, Measurable (g k) := fun k ↦
      (ENNReal.continuous_ofReal.measurable.comp
        ((hσ_meas.stronglyMeasurable_mk.measurable.norm).pow_const 2)).indicator measurableSet_Ioc
    have hg_mono : Monotone g := fun k₁ k₂ hle t ↦ by
      by_cases ht : t ∈ Ioc (0 : ℝ) (k₁ : ℝ)
      · simp [g, ht, show t ∈ Ioc (0 : ℝ) (k₂ : ℝ) from ⟨ht.1, ht.2.trans (Nat.cast_le.mpr hle)⟩]
      · simp [g, ht]
    have hg_sup : ∀ t ∈ Ioi (0 : ℝ), ENNReal.ofReal (‖σm t‖ ^ 2) = ⨆ k : ℕ, g k t := fun t ht ↦ by
      obtain ⟨k, hk⟩ := exists_nat_ge t
      exact le_antisymm (calc ENNReal.ofReal (‖σm t‖ ^ 2) = g k t := by simp [g, mem_Ioi.mp ht, hk]
          _ ≤ ⨆ j : ℕ, g j t := le_iSup (fun j ↦ g j t) k)
        (iSup_le fun j ↦ indicator_le' (fun _ _ ↦ le_rfl) (fun _ _ ↦ bot_le) t)
    have hg_bound : ∀ k : ℕ, ∫⁻ t in Ioi (0 : ℝ), g k t ≤ ENNReal.ofReal (M / (2 * Real.pi)) :=
      fun k ↦ by
      have hn_bound : ∀ n : ℕ, ∫⁻ t in Ioi (0 : ℝ), g k t ≤
          ENNReal.ofReal (Real.exp (2 * ε n * k)) * ENNReal.ofReal (M / (2 * Real.pi)) := fun n ↦ by
        have hle_pt : ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))), g k t ≤
            ENNReal.ofReal (Real.exp (2 * ε n * k)) * ENNReal.ofReal (‖σn n t‖ ^ 2) := by
          filter_upwards [hσ_ae, hcompat n, ae_restrict_mem measurableSet_Ioi] with t ht1 ht2 _
          by_cases htk : t ∈ Ioc (0 : ℝ) (k : ℝ)
          · simp only [g, indicator_of_mem htk]
            rw [← ht1, ht2, norm_mul, mul_pow, Complex.norm_real,
              Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_natCast_mul, Nat.cast_ofNat,
              ← ENNReal.ofReal_mul (Real.exp_pos _).le]
            exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
              (by have := mul_le_mul_of_nonneg_left htk.2 (mul_nonneg zero_le_two (hε_pos n).le)
                  linarith)) (sq_nonneg _))
          · simp [g, htk]
        have hint_n : ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (‖σn n t‖ ^ 2) ≤
            ENNReal.ofReal (M / (2 * Real.pi)) := by
          rw [← ofReal_integral_eq_lintegral_ofReal
            ((memLp_two_iff_integrable_sq_norm (hσn_mem n).aestronglyMeasurable).mp (hσn_mem n))
            (ae_of_all _ fun _ ↦ sq_nonneg _)]
          exact ENNReal.ofReal_le_ofReal (hσn_bound n)
        calc ∫⁻ t in Ioi (0 : ℝ), g k t
            ≤ ∫⁻ t in Ioi (0 : ℝ),
                ENNReal.ofReal (Real.exp (2 * ε n * k)) * ENNReal.ofReal (‖σn n t‖ ^ 2) :=
              lintegral_mono_ae hle_pt
          _ = ENNReal.ofReal (Real.exp (2 * ε n * k)) *
                ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (‖σn n t‖ ^ 2) :=
              lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
          _ ≤ ENNReal.ofReal (Real.exp (2 * ε n * k)) * ENNReal.ofReal (M / (2 * Real.pi)) := by
              gcongr
      have h1 : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (Real.exp (2 * ε n * k))) atTop (𝓝 1) := by
        have hexp : Tendsto (fun n : ℕ ↦ Real.exp (2 * ε n * k)) atTop (𝓝 (Real.exp 0)) :=
          (Real.continuous_exp.tendsto 0).comp
            (by simpa using (hε_lim.const_mul 2).mul_const (k : ℝ))
        simpa only [Function.comp_def, Real.exp_zero, ENNReal.ofReal_one] using
          (ENNReal.continuous_ofReal.tendsto (Real.exp 0)).comp hexp
      exact le_of_tendsto_of_tendsto tendsto_const_nhds
        (by simpa only [one_mul] using ENNReal.Tendsto.mul_const h1 (Or.inr ENNReal.ofReal_ne_top))
        (Eventually.of_forall hn_bound)
    refine (lintegral_congr_ae (hσ_ae.mono fun _ ht ↦
      congrArg (fun z : ℂ ↦ ENNReal.ofReal (‖z‖ ^ 2)) ht)).trans_le ?_
    calc ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (‖σm t‖ ^ 2)
        = ∫⁻ t in Ioi (0 : ℝ), ⨆ k : ℕ, g k t := setLIntegral_congr_fun measurableSet_Ioi hg_sup
      _ = ⨆ k : ℕ, ∫⁻ t in Ioi (0 : ℝ), g k t := lintegral_iSup hg_meas hg_mono
      _ ≤ ENNReal.ofReal (M / (2 * Real.pi)) := iSup_le hg_bound
  have hσ_mem : MemLp σ 2 (volume.restrict (Ioi (0 : ℝ))) := by
    rw [memLp_two_iff_integrable_sq_norm hσ_meas]
    exact ⟨hσ_meas.norm.pow 2, (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ ↦ sq_nonneg _)).mpr
      (hσ_lint.trans_lt ENNReal.ofReal_lt_top)⟩
  have hσ_bound : ∫ t in Ioi (0 : ℝ), ‖σ t‖ ^ 2 ≤ M / (2 * Real.pi) := by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ sq_nonneg _)
      (hσ_meas.norm.pow 2), ← ENNReal.toReal_ofReal (div_nonneg hM0 Real.two_pi_pos.le)]
    exact ENNReal.toReal_mono ENNReal.ofReal_ne_top hσ_lint
  have hσ_rep : ∀ z ∈ openRightHalfPlane, F₀ z = halfPlaneLaplace σ z := fun z hz ↦ by
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (mem_openRightHalfPlane_iff.mp hz)
    let s : ℂ := z - (ε n : ℂ)
    have hs : s ∈ openRightHalfPlane := by
      rw [mem_openRightHalfPlane_iff]; simp only [s, sub_re, ofReal_re]
      linarith [show ε n < z.re by simpa [ε, one_div] using hn]
    have hrep_n := hσn_rep n s hs
    rw [show s + (ε n : ℂ) = z by simp [s]] at hrep_n
    rw [hrep_n, halfPlaneLaplace_def, halfPlaneLaplace_def]
    refine setIntegral_congr_ae measurableSet_Ioi ?_
    filter_upwards [(ae_restrict_iff' measurableSet_Ioi).mp (hcompat n)] with t ht hmem
    rw [ht hmem, Complex.ofReal_exp, mul_right_comm (cexp ↑(ε n * t)) (σn n t), ← Complex.exp_add,
      mul_comm (σn n t)]
    congr 2; dsimp only [s]; push_cast; ring
  have hσ_sup : ∫ t in Ioi (0 : ℝ), ‖σ t‖ ^ 2 =
      ⨆ x : Ioi (0 : ℝ), (2 * Real.pi)⁻¹ * ∫ ω : ℝ, ‖F₀ (((x : ℝ) : ℂ) + I * (ω : ℂ))‖ ^ 2 := by
    let I_fn : Ioi (0 : ℝ) → ℝ := fun x ↦
      (2 * Real.pi)⁻¹ * ∫ ω : ℝ, ‖F₀ (((x : ℝ) : ℂ) + I * (ω : ℂ))‖ ^ 2
    have hI_le : ∀ x : Ioi (0 : ℝ), I_fn x ≤ ∫ t in Ioi (0 : ℝ), ‖σ t‖ ^ 2 := fun x ↦ by
      change (2 * Real.pi)⁻¹ * ∫ ω : ℝ, ‖F₀ (((x : ℝ) : ℂ) + I * (ω : ℂ))‖ ^ 2 ≤ _
      rw [show (fun ω : ℝ ↦ ‖F₀ (((x : ℝ) : ℂ) + I * (ω : ℂ))‖ ^ 2) =
          fun ω : ℝ ↦ ‖halfPlaneLaplace σ (((x : ℝ) : ℂ) + I * (ω : ℂ))‖ ^ 2 from
        funext fun ω ↦ by rw [hσ_rep _ (vertical_mem_openRightHalfPlane x.property ω)]]
      exact integral_norm_halfPlaneLaplace_sq_le hσ_mem x.property
    have hBdd : BddAbove (range I_fn) :=
      ⟨∫ t in Ioi (0 : ℝ), ‖σ t‖ ^ 2, by rintro _ ⟨x, rfl⟩; exact hI_le x⟩
    refine le_antisymm (le_of_forall_pos_le_add fun η hη ↦ ?_) (ciSup_le hI_le)
    have hev : ∀ᶠ x : ℝ in 𝓝[>] (0 : ℝ), (∫ t in Ioi (0 : ℝ), ‖σ t‖ ^ 2) - η <
        (2 * Real.pi)⁻¹ * ∫ ω : ℝ, ‖halfPlaneLaplace σ ((x : ℂ) + I * (ω : ℂ))‖ ^ 2 :=
      (tendsto_integral_norm_halfPlaneLaplace_sq hσ_mem).eventually
        (lt_mem_nhds (sub_lt_self (∫ t in Ioi (0 : ℝ), ‖σ t‖ ^ 2) hη))
    obtain ⟨x, hlt, hx0⟩ := (hev.and self_mem_nhdsWithin).exists
    have heq : (2 * Real.pi)⁻¹ * ∫ ω : ℝ, ‖halfPlaneLaplace σ ((x : ℂ) + I * (ω : ℂ))‖ ^ 2 =
        I_fn ⟨x, hx0⟩ := by
      dsimp only [I_fn]; congr 2; ext ω; rw [hσ_rep _ (vertical_mem_openRightHalfPlane hx0 ω)]
    linarith [heq ▸ hlt, le_ciSup hBdd ⟨x, hx0⟩]
  exact ⟨σ, hσ_mem, hσ_rep, isInHalfPlaneHardy_halfPlaneLaplaceExt hσ_mem,
    halfPlaneHardyNormSq_halfPlaneLaplaceExt hσ_mem, hσ_bound, hσ_sup,
    fun μ hμ hμ_eq ↦ ae_eq_Ioi_of_halfPlaneLaplace_eq hμ hσ_mem
      fun z hz ↦ (hμ_eq z hz).symm.trans (hσ_rep z hz)⟩

end VerticalHardy

end Complex

end

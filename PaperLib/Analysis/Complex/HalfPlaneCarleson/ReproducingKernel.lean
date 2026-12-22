module

public import PaperLib.Analysis.Complex.HalfPlaneCarleson.HilbertSpace

import Mathlib.Analysis.InnerProductSpace.Dual

/-!
# Cauchy Reproducing Kernels and Weak Boundary Vanishing on `HalfPlaneH2Space`

Defines the Cauchy reproducing kernels `k_w(s) = (s + conj w)⁻¹` (`reproducingKernel w`), the
evaluation continuous linear functional `evalCLM w`, proves norm density of the linear span of
reproducing kernels, continuity of `canonicalExt` on finite spans, and weak boundary vanishing of
normalized reproducing kernels `normalizedReproducingKernel w` near `iℝ` and `∞`.

## Main declarations

- Reproducing kernels & density:
  `Complex.HalfPlaneH2Space.reproducingKernel`,
  `Complex.HalfPlaneH2Space.reproducingKernel_def`,
  `Complex.HalfPlaneH2Space.reproducingKernel_canonicalExt`,
  `Complex.HalfPlaneH2Space.inner_reproducingKernel_left`,
  `Complex.HalfPlaneH2Space.inner_reproducingKernel_right`,
  `Complex.HalfPlaneH2Space.norm_reproducingKernel_sq`,
  `Complex.HalfPlaneH2Space.norm_reproducingKernel`,
  `Complex.HalfPlaneH2Space.reproducingKernel_ne_zero`,
  `Complex.HalfPlaneH2Space.evalCLM`, `Complex.HalfPlaneH2Space.evalCLM_def`,
  `Complex.HalfPlaneH2Space.norm_evalCLM`,
  `Complex.HalfPlaneH2Space.topologicalClosure_span_reproducingKernel`,
  `Complex.HalfPlaneH2Space.continuousOn_canonicalExt_of_mem_span_reproducingKernel`,
  `Complex.HalfPlaneH2Space.normalizedReproducingKernel`,
  `Complex.HalfPlaneH2Space.normalizedReproducingKernel_def`,
  `Complex.HalfPlaneH2Space.norm_normalizedReproducingKernel`,
  `Complex.HalfPlaneH2Space.exists_norm_inner_normalizedReproducingKernel_lt`.

## References

* I. Chalendar, J.R. Partington, *Boundedness and compactness of weighted composition operators
  and monomial operators*, arXiv:2212.02172 (2022) (source licensed under CC BY 4.0).
-/

public section
noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal InnerProductSpace

namespace Complex

/-! ### Cauchy Reproducing Kernels, Span Density, and Weak Boundary Vanishing -/

namespace HalfPlaneH2Space

/-- The Cauchy reproducing kernel `k_w(s) = (s + conj w)⁻¹` in `HalfPlaneH2Space` for
`w ∈ openRightHalfPlane` (totalized to `0` when `w ∉ openRightHalfPlane`). -/
def reproducingKernel (w : ℂ) : HalfPlaneH2Space :=
  let _ := Classical.propDecidable
  if hw : w ∈ openRightHalfPlane then
    mkOfIsInHalfPlaneHardy (isInHalfPlaneHardy_inv_sub (lam := -star w)
      (by simpa [mem_openLeftHalfPlane_iff, mem_openRightHalfPlane_iff] using hw))
  else 0

/-- Definitional formula for `Complex.HalfPlaneH2Space.reproducingKernel`. -/
theorem reproducingKernel_def (w : ℂ) :
    reproducingKernel w =
      let _ := Classical.propDecidable
      if hw : w ∈ openRightHalfPlane then
        mkOfIsInHalfPlaneHardy (isInHalfPlaneHardy_inv_sub (lam := -star w)
          (by simpa [mem_openLeftHalfPlane_iff, mem_openRightHalfPlane_iff] using hw))
      else 0 := by
  rw [reproducingKernel]

@[simp]
theorem reproducingKernel_of_notMem {w : ℂ} (hw : w ∉ openRightHalfPlane) :
    reproducingKernel w = 0 := by
  classical simp [reproducingKernel, hw]

@[simp]
theorem reproducingKernel_eval {w s : ℂ} (hw : w ∈ openRightHalfPlane)
    (hs : s ∈ openRightHalfPlane) : eval (reproducingKernel w) s = (s + star w)⁻¹ := by
  classical
  simp only [reproducingKernel, hw, ↓reduceDIte, mkOfIsInHalfPlaneHardy_eval _ hs, sub_neg_eq_add]

/-- Every Cauchy reproducing kernel `k_w` (`w ∈ openRightHalfPlane`) satisfies
`canonicalExt (k_w) s = (s + conj w)⁻¹` everywhere on `closedRightHalfPlane`. -/
theorem reproducingKernel_canonicalExt {w s : ℂ} (hw : w ∈ openRightHalfPlane)
    (hs : s ∈ closedRightHalfPlane) : canonicalExt (reproducingKernel w) s = (s + star w)⁻¹ := by
  have hne : ∀ z ∈ closedRightHalfPlane, z + star w ≠ 0 := fun z hz h0 ↦ by
    have hre := congrArg Complex.re h0
    simp only [add_re, Complex.star_def, Complex.conj_re, zero_re] at hre
    linarith [mem_closedRightHalfPlane_iff.mp hz, mem_openRightHalfPlane_iff.mp hw]
  exact canonicalExt_eq_of_continuousOn (reproducingKernel w)
    ((continuousOn_id.add continuousOn_const).inv₀ hne)
    (fun z hz ↦ reproducingKernel_eval hw hz) hs

/-- Left reproducing identity `⟪k_w, F⟫_ℂ = eval F w` for `w ∈ openRightHalfPlane`. -/
theorem inner_reproducingKernel_left {w : ℂ} (hw : w ∈ openRightHalfPlane)
    (F : HalfPlaneH2Space) : ⟪reproducingKernel w, F⟫_ℂ = eval F w := by
  classical
  let σ := laplaceToHardyEquiv.symm F
  have hlam : -star w ∈ openLeftHalfPlane := by
    rw [mem_openLeftHalfPlane_iff]
    simp only [neg_re, Complex.star_def, Complex.conj_re, Left.neg_neg_iff]
    exact mem_openRightHalfPlane_iff.mp hw
  have hrep := integral_inv_star_sub_smul_imagAxisMeasure
    (isInHalfPlaneHardy_halfPlaneLaplaceExt (Lp.memLp σ)) hlam
  rw [show -star (-star w) = w by simp, halfPlaneLaplaceExt_of_mem_openRightHalfPlane _ hw,
    ← eval_def] at hrep
  change ⟪(reproducingKernel w : Lp ℂ 2 imagAxisMeasure), (F : Lp ℂ 2 imagAxisMeasure)⟫_ℂ = _
  rw [L2.inner_def]
  have hk_ae : ((reproducingKernel w : Lp ℂ 2 imagAxisMeasure) : ℂ → ℂ) =ᵐ[imagAxisMeasure]
      fun s : ℂ ↦ (s - (-star w))⁻¹ := by
    simp only [reproducingKernel, hw, ↓reduceDIte]
    exact mkOfIsInHalfPlaneHardy_coeLp _
  have hF_ae : ((F : Lp ℂ 2 imagAxisMeasure) : ℂ → ℂ) =ᵐ[imagAxisMeasure]
      halfPlaneLaplaceExt (σ : ℝ → ℂ) := by simpa [σ] using coe_laplaceToHardyEquiv_ae σ
  have hae : (fun s : ℂ ↦ ⟪(reproducingKernel w : Lp ℂ 2 imagAxisMeasure) s,
      (F : Lp ℂ 2 imagAxisMeasure) s⟫_ℂ) =ᵐ[imagAxisMeasure]
      fun s : ℂ ↦ (star (s - (-star w)))⁻¹ • halfPlaneLaplaceExt (σ : ℝ → ℂ) s := by
    filter_upwards [hk_ae, hF_ae] with s hks hFs
    rw [hks, hFs]
    simp only [RCLike.inner_apply, RCLike.star_def, smul_eq_mul, map_inv₀, mul_comm]
  rw [integral_congr_ae hae, hrep]

/-- Right reproducing identity `⟪F, k_w⟫_ℂ = conj (eval F w)` for `w ∈ openRightHalfPlane`. -/
theorem inner_reproducingKernel_right (F : HalfPlaneH2Space) {w : ℂ}
    (hw : w ∈ openRightHalfPlane) : ⟪F, reproducingKernel w⟫_ℂ = star (eval F w) := by
  rw [← inner_conj_symm, inner_reproducingKernel_left hw F]; simp

/-- Squared norm identity `‖k_w‖ ^ 2 = (2 * w.re)⁻¹` for `w ∈ openRightHalfPlane`. -/
theorem norm_reproducingKernel_sq {w : ℂ} (hw : w ∈ openRightHalfPlane) :
    ‖reproducingKernel w‖ ^ 2 = (2 * w.re)⁻¹ := by
  have h1 : ((‖reproducingKernel w‖ ^ 2 : ℝ) : ℂ) =
      ⟪reproducingKernel w, reproducingKernel w⟫_ℂ := by
    simp [← Complex.ofReal_pow, inner_self_eq_norm_sq_to_K]
  rw [inner_reproducingKernel_left hw, reproducingKernel_eval hw hw,
    show w + star w = ((2 * w.re : ℝ) : ℂ) by apply Complex.ext <;> simp [two_mul],
    ← Complex.ofReal_inv] at h1
  exact Complex.ofReal_injective h1

/-- Norm formula `‖k_w‖ = (√(2 * w.re))⁻¹` for `w ∈ openRightHalfPlane`. -/
theorem norm_reproducingKernel {w : ℂ} (hw : w ∈ openRightHalfPlane) :
    ‖reproducingKernel w‖ = (Real.sqrt (2 * w.re))⁻¹ := by
  rw [← Real.sqrt_sq (norm_nonneg (reproducingKernel w)), norm_reproducingKernel_sq hw,
    Real.sqrt_inv]

/-- Nonvanishing of `reproducingKernel w` for `w ∈ openRightHalfPlane`. -/
theorem reproducingKernel_ne_zero {w : ℂ} (hw : w ∈ openRightHalfPlane) :
    reproducingKernel w ≠ 0 := by
  rw [← norm_pos_iff, norm_reproducingKernel hw]
  exact inv_pos.mpr (Real.sqrt_pos.mpr (by linarith [mem_openRightHalfPlane_iff.mp hw]))

/-- Continuous linear evaluation functional `F ↦ eval F w` on `HalfPlaneH2Space` (totalized
to `0` when `w ∉ openRightHalfPlane`). -/
def evalCLM (w : ℂ) : HalfPlaneH2Space →L[ℂ] ℂ :=
  innerSL ℂ (reproducingKernel w)

/-- Definitional formula for `Complex.HalfPlaneH2Space.evalCLM`. -/
theorem evalCLM_def (w : ℂ) : evalCLM w = innerSL ℂ (reproducingKernel w) := by rw [evalCLM]

@[simp]
theorem evalCLM_apply {w : ℂ} (hw : w ∈ openRightHalfPlane) (F : HalfPlaneH2Space) :
    evalCLM w F = eval F w := by
  change ⟪reproducingKernel w, F⟫_ℂ = eval F w
  exact inner_reproducingKernel_left hw F

/-- Evaluation functional vanishes when `w ∉ openRightHalfPlane`. -/
theorem evalCLM_of_notMem {w : ℂ} (hw : w ∉ openRightHalfPlane) : evalCLM w = 0 := by
  simp [evalCLM, hw]

/-- Operator norm `‖evalCLM w‖ = (√(2 * w.re))⁻¹` for `w ∈ openRightHalfPlane`. -/
theorem norm_evalCLM {w : ℂ} (hw : w ∈ openRightHalfPlane) :
    ‖evalCLM w‖ = (Real.sqrt (2 * w.re))⁻¹ := by
  change ‖InnerProductSpace.toDual ℂ HalfPlaneH2Space (reproducingKernel w)‖ = _
  rw [(InnerProductSpace.toDual ℂ HalfPlaneH2Space).norm_map, norm_reproducingKernel hw]

/-- Density of the reproducing kernels: the closed linear span of
`{reproducingKernel w : w ∈ openRightHalfPlane}` is all of `HalfPlaneH2Space`. -/
theorem topologicalClosure_span_reproducingKernel :
    (Submodule.span ℂ (reproducingKernel '' openRightHalfPlane)).topologicalClosure = ⊤ := by
  rw [Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff]
  intro F hF; rw [eq_zero_iff_forall_eval_eq_zero]; intro w hw
  rw [← inner_reproducingKernel_left hw F]
  exact ((Submodule.mem_orthogonal _ _).mp hF) (reproducingKernel w)
    (Submodule.subset_span ⟨w, hw, rfl⟩)

/-- Every finite linear combination of Cauchy reproducing kernels has a continuous canonical
extension on `closedRightHalfPlane`. -/
theorem continuousOn_canonicalExt_of_mem_span_reproducingKernel {F : HalfPlaneH2Space}
    (hF : F ∈ Submodule.span ℂ (reproducingKernel '' openRightHalfPlane)) :
    ContinuousOn (canonicalExt F) closedRightHalfPlane := by
  have hex : ∃ G : ℂ → ℂ, ContinuousOn G closedRightHalfPlane ∧
      ∀ s ∈ openRightHalfPlane, eval F s = G s := by
    induction hF using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨w, hw, rfl⟩ := hx
      have hne : ∀ z ∈ closedRightHalfPlane, z + star w ≠ 0 := fun z hz h0 ↦ by
        have hre := congrArg Complex.re h0
        simp only [add_re, Complex.star_def, Complex.conj_re, zero_re] at hre
        linarith [mem_closedRightHalfPlane_iff.mp hz, mem_openRightHalfPlane_iff.mp hw]
      exact ⟨fun z ↦ (z + star w)⁻¹, (continuousOn_id.add continuousOn_const).inv₀ hne,
        fun z hz ↦ reproducingKernel_eval hw hz⟩
    | zero => exact ⟨0, continuousOn_const, fun _ _ ↦ eval_zero _⟩
    | add _ _ _ _ ih₁ ih₂ =>
      obtain ⟨G₁, hc₁, he₁⟩ := ih₁; obtain ⟨G₂, hc₂, he₂⟩ := ih₂
      exact ⟨G₁ + G₂, hc₁.add hc₂, fun s hs ↦ by simp [eval_add _ _ hs, he₁ s hs, he₂ s hs]⟩
    | smul c _ _ ih =>
      obtain ⟨G₁, hc₁, he₁⟩ := ih
      exact ⟨fun s ↦ c * G₁ s, continuousOn_const.mul hc₁, fun s hs ↦ by simp [eval_smul, he₁ s hs]⟩
  obtain ⟨G, hG_cont, hG_eval⟩ := hex
  exact hG_cont.congr fun s hs ↦ canonicalExt_eq_of_continuousOn F hG_cont hG_eval hs

/-- The `L²`-normalized Cauchy reproducing kernel `k̂_w = √(2 Re w) · k_w`. -/
def normalizedReproducingKernel (w : ℂ) : HalfPlaneH2Space :=
  ((Real.sqrt (2 * w.re) : ℝ) : ℂ) • reproducingKernel w

/-- Definitional formula for `Complex.HalfPlaneH2Space.normalizedReproducingKernel`. -/
theorem normalizedReproducingKernel_def (w : ℂ) :
    normalizedReproducingKernel w =
      ((Real.sqrt (2 * w.re) : ℝ) : ℂ) • reproducingKernel w := by
  rw [normalizedReproducingKernel]

/-- Unit norm identity `‖normalizedReproducingKernel w‖ = 1` for `w ∈ openRightHalfPlane`. -/
theorem norm_normalizedReproducingKernel {w : ℂ} (hw : w ∈ openRightHalfPlane) :
    ‖normalizedReproducingKernel w‖ = 1 := by
  have hs0 : 0 < Real.sqrt (2 * w.re) :=
    Real.sqrt_pos.mpr (by linarith [mem_openRightHalfPlane_iff.mp hw])
  rw [normalizedReproducingKernel, norm_smul, Complex.norm_real, Real.norm_of_nonneg hs0.le,
    norm_reproducingKernel hw, mul_inv_cancel₀ hs0.ne']

/-- Left inner product formula `⟪k̂_w, G⟫_ℂ = √(2 * w.re) * eval G w`. -/
theorem inner_normalizedReproducingKernel_left {w : ℂ} (hw : w ∈ openRightHalfPlane)
    (G : HalfPlaneH2Space) :
    ⟪normalizedReproducingKernel w, G⟫_ℂ = (Real.sqrt (2 * w.re) : ℂ) * eval G w := by
  rw [normalizedReproducingKernel, inner_smul_left, Complex.conj_ofReal,
    inner_reproducingKernel_left hw]

private lemma exists_norm_inner_normalizedReproducingKernel_lt_of_kernel
    {z : ℂ} (hz : z ∈ openRightHalfPlane) {ε : ℝ} (hε : 0 < ε) :
    ∃ r ∈ Ioo (0 : ℝ) 1, ∀ w ∈ openRightHalfPlane, (w.re < r ∨ 1 / r < ‖w‖) →
      ‖⟪normalizedReproducingKernel w, reproducingKernel z⟫_ℂ‖ < ε := by
  have hz0 : 0 < z.re := mem_openRightHalfPlane_iff.mp hz
  let r₀ : ℝ := min (1 / 2) (min ((ε * z.re) ^ 2 / 4) (min ((2 * ‖z‖ + 1)⁻¹) (ε ^ 2 / 16)))
  have hr₀_pos : 0 < r₀ := by positivity
  refine ⟨r₀, ⟨hr₀_pos, (min_le_left _ _).trans_lt (by norm_num)⟩, fun w hw hS ↦ ?_⟩
  rw [inner_normalizedReproducingKernel_left hw, reproducingKernel_eval hz hw, norm_mul,
    Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), norm_inv, ← div_eq_mul_inv]
  rcases hS with hre | hnorm
  · have hden_gt : z.re ≤ ‖w + star z‖ := by
      have h1 : z.re < (w + star z).re := by
        simp only [RCLike.star_def, add_re, conj_re, lt_add_iff_pos_left]
        exact mem_openRightHalfPlane_iff.mp hw
      exact h1.le.trans (Complex.re_le_norm _)
    have hnum_lt : Real.sqrt (2 * w.re) < ε * z.re := by
      rw [Real.sqrt_lt' (by positivity)]
      have hr1 : r₀ ≤ (ε * z.re) ^ 2 / 4 := (min_le_right _ _).trans (min_le_left _ _)
      linarith
    calc Real.sqrt (2 * w.re) / ‖w + star z‖
        ≤ Real.sqrt (2 * w.re) / z.re := div_le_div_of_nonneg_left (Real.sqrt_nonneg _) hz0 hden_gt
      _ < (ε * z.re) / z.re := div_lt_div_of_pos_right hnum_lt hz0
      _ = ε := mul_div_cancel_right₀ ε hz0.ne'
  · have hr_inv : 2 * ‖z‖ + 1 < ‖w‖ := by
      have hr2 : r₀ ≤ (2 * ‖z‖ + 1)⁻¹ :=
        (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
      exact (show 2 * ‖z‖ + 1 ≤ 1 / r₀ by
        rw [one_div, le_inv_comm₀ (by positivity) hr₀_pos]; exact hr2).trans_lt hnorm
    have hw_norm_pos : 0 < ‖w‖ := by linarith [norm_nonneg z]
    have hden_ge : ‖w‖ / 2 ≤ ‖w + star z‖ := by
      have htri := norm_sub_le (w + star z) (star z)
      rw [add_sub_cancel_right, norm_star] at htri; linarith
    have hnum_le : Real.sqrt (2 * w.re) ≤ Real.sqrt 2 * Real.sqrt ‖w‖ := by
      rw [← Real.sqrt_mul zero_le_two]
      exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (Complex.re_le_norm w) zero_le_two)
    have hsqrt_r : (Real.sqrt ‖w‖)⁻¹ < Real.sqrt r₀ := by
      rw [← Real.sqrt_inv]
      exact Real.sqrt_lt_sqrt (by positivity) (by simpa [one_div] using
        (inv_lt_inv₀ hw_norm_pos (inv_pos.mpr hr₀_pos)).mpr (by simpa [one_div] using hnorm))
    have hsqrt_eps : 2 * Real.sqrt 2 * Real.sqrt r₀ ≤ ε := by
      have hr3 : r₀ ≤ ε ^ 2 / 16 :=
        (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
      have hsq : (2 * Real.sqrt 2 * Real.sqrt r₀) ^ 2 ≤ ε ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt zero_le_two, Real.sq_sqrt hr₀_pos.le]; nlinarith
      nlinarith [Real.sqrt_nonneg 2, Real.sqrt_nonneg r₀]
    calc Real.sqrt (2 * w.re) / ‖w + star z‖
        ≤ (Real.sqrt 2 * Real.sqrt ‖w‖) / (‖w‖ / 2) :=
          div_le_div₀ (by positivity) hnum_le (by positivity) hden_ge
      _ = 2 * Real.sqrt 2 * (Real.sqrt ‖w‖)⁻¹ := by
          have hs : Real.sqrt ‖w‖ ^ 2 = ‖w‖ := Real.sq_sqrt hw_norm_pos.le
          field_simp [(Real.sqrt_pos.mpr hw_norm_pos).ne']; nlinarith [hs]
      _ < 2 * Real.sqrt 2 * Real.sqrt r₀ := by gcongr
      _ ≤ ε := hsqrt_eps

/-- **Weak boundary vanishing of normalized reproducing kernels**: for every
`G : HalfPlaneH2Space` and `ε > 0`, there is `r ∈ (0, 1)` such that
`‖⟪normalizedReproducingKernel w, G⟫_ℂ‖ < ε` whenever `w ∈ openRightHalfPlane` satisfies
`w.re < r` or `1 / r < ‖w‖`. -/
theorem exists_norm_inner_normalizedReproducingKernel_lt (G : HalfPlaneH2Space)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ r ∈ Ioo (0 : ℝ) 1, ∀ w ∈ openRightHalfPlane, (w.re < r ∨ 1 / r < ‖w‖) →
      ‖⟪normalizedReproducingKernel w, G⟫_ℂ‖ < ε := by
  have hspan : ∀ F ∈ Submodule.span ℂ (reproducingKernel '' openRightHalfPlane),
      ∀ {δ : ℝ}, 0 < δ → ∃ r ∈ Ioo (0 : ℝ) 1, ∀ w ∈ openRightHalfPlane,
        (w.re < r ∨ 1 / r < ‖w‖) → ‖⟪normalizedReproducingKernel w, F⟫_ℂ‖ < δ := by
    intro F hF
    induction hF using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨z, hz, rfl⟩ := hx
      exact fun hδ ↦ exists_norm_inner_normalizedReproducingKernel_lt_of_kernel hz hδ
    | zero => exact fun hδ ↦ ⟨1 / 2, ⟨by norm_num, by norm_num⟩, fun _ _ _ ↦ by simpa using hδ⟩
    | add F₁ F₂ _ _ ih₁ ih₂ =>
      intro δ hδ
      obtain ⟨r₁, ⟨hr₁0, hr₁1⟩, h₁⟩ := ih₁ (half_pos hδ)
      obtain ⟨r₂, ⟨hr₂0, hr₂1⟩, h₂⟩ := ih₂ (half_pos hδ)
      refine ⟨min r₁ r₂, ⟨lt_min hr₁0 hr₂0, (min_le_left _ _).trans_lt hr₁1⟩, fun w hw hS ↦ ?_⟩
      have hS1 : w.re < r₁ ∨ 1 / r₁ < ‖w‖ := hS.imp (fun h ↦ h.trans_le (min_le_left _ _))
        (fun h ↦ (one_div_le_one_div_of_le (lt_min hr₁0 hr₂0) (min_le_left _ _)).trans_lt h)
      have hS2 : w.re < r₂ ∨ 1 / r₂ < ‖w‖ := hS.imp (fun h ↦ h.trans_le (min_le_right _ _))
        (fun h ↦ (one_div_le_one_div_of_le (lt_min hr₁0 hr₂0) (min_le_right _ _)).trans_lt h)
      rw [inner_add_right]
      exact (norm_add_le _ _).trans_lt (by linarith [h₁ w hw hS1, h₂ w hw hS2])
    | smul c F₁ _ ih =>
      intro δ hδ
      by_cases hc : c = 0
      · subst hc; exact ⟨1 / 2, ⟨by norm_num, by norm_num⟩, fun _ _ _ ↦ by simpa using hδ⟩
      · obtain ⟨r, hr, h₁⟩ := ih (div_pos hδ (norm_pos_iff.mpr hc))
        refine ⟨r, hr, fun w hw hS ↦ ?_⟩
        rw [inner_smul_right, norm_mul]
        calc ‖c‖ * ‖⟪normalizedReproducingKernel w, F₁⟫_ℂ‖
            < ‖c‖ * (δ / ‖c‖) := mul_lt_mul_of_pos_left (h₁ w hw hS) (norm_pos_iff.mpr hc)
          _ = δ := mul_div_cancel₀ _ (norm_ne_zero_iff.mpr hc)
  have hG_mem : G ∈ closure (Submodule.span ℂ (reproducingKernel '' openRightHalfPlane) :
      Set HalfPlaneH2Space) := by
    rw [← Submodule.topologicalClosure_coe, topologicalClosure_span_reproducingKernel]; trivial
  obtain ⟨G₀, hG₀_mem, hG₀_dist⟩ := Metric.mem_closure_iff.mp hG_mem (ε / 2) (half_pos hε)
  obtain ⟨r, hr, hG₀_lt⟩ := hspan G₀ hG₀_mem (half_pos hε)
  refine ⟨r, hr, fun w hw hS ↦ ?_⟩
  have hsplit : ⟪normalizedReproducingKernel w, G⟫_ℂ =
      ⟪normalizedReproducingKernel w, G - G₀⟫_ℂ + ⟪normalizedReproducingKernel w, G₀⟫_ℂ := by
    rw [← inner_add_right, sub_add_cancel]
  have hcs : ‖⟪normalizedReproducingKernel w, G - G₀⟫_ℂ‖ < ε / 2 := by
    calc ‖⟪normalizedReproducingKernel w, G - G₀⟫_ℂ‖
        ≤ ‖normalizedReproducingKernel w‖ * ‖G - G₀‖ := norm_inner_le_norm _ _
      _ = ‖G - G₀‖ := by rw [norm_normalizedReproducingKernel hw, one_mul]
      _ < ε / 2 := by simpa [dist_eq_norm] using hG₀_dist
  rw [hsplit]; exact (norm_add_le _ _).trans_lt (by linarith [hG₀_lt w hw hS])

end HalfPlaneH2Space

end Complex

end

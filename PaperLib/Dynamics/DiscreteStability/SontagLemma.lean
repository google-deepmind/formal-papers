module

public import PaperLib.Analysis.ODE.OptimalDecayBarrier
public import PaperLib.Dynamics.DifferenceEquation.Comparison
public import PaperLib.Dynamics.DiscreteStability.InputToState

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Sontag Strict $\mathcal{KL}$ Domination, Restricted Inverses, and Khalil Envelopes

Reusable comparison-function theory and positive-definite envelope bounds for nonlinear and
discrete-time stability analysis under standard Lean axioms:

1. **Restricted-domain class $\mathcal{K}$ inverses (`Dynamics.invClassKOn`)**:
   domain restriction and global restriction lemmas (`Dynamics.isClassKOn_mono_domain`,
   `Dynamics.isClassKOn_of_isClassK`) for `ODE.IsClassKOn α a` (`a : EReal`), together with the
   partial inverse `Dynamics.invClassKOn α a` on `α '' ODE.classKInterval a` and on compact
   subintervals `[0, α s₀]` (`invClassKOn_top_eq_invClassKInf` at `a = ⊤`).
2. **Strict $\mathcal{KL}$ domination via Sontag's factorization
   (`Dynamics.isStrictClassKL_sontag`, `Dynamics.exists_isStrictClassKL_ge_of_isClassKL`)**:
   every composite `(s, t) ↦ θ₁ (θ₂ s * Real.exp (-t))` formed from `ODE.IsClassKInf` functions
   belongs to `Dynamics.IsStrictClassKL`, and applying `ODE.IsClassKL.exists_isClassKInf_exp_bound`
   shows every `ODE.IsClassKL` function is dominated on `[0, ∞) × [0, ∞)` by a
   `Dynamics.IsStrictClassKL` function.
3. **Positive-definite functions and Khalil's radial envelope sandwich bounds
   (`Dynamics.IsPosDefOn`, `Dynamics.posDefLowerEnvelope`, `Dynamics.posDefUpperEnvelope`,
   `Dynamics.exists_isClassK_sandwich_of_isPosDefOn`,
   `Dynamics.exists_isClassKOn_sandwich_of_isPosDefOn`,
   `Dynamics.exists_isClassKInf_sandwich_of_isPosDefOn_univ`)**:
   raw spherical-shell lower envelopes $\inf_{s \le \|x\| \le r} f(x)$ and closed-ball upper
   envelopes $\sup_{\|x\| \le s} f(x)$, their monotonicity and continuity at the origin, and
   integral-smoothed strictly increasing comparison-function sandwich bounds both locally on
   closed balls and globally under radial unboundedness.
4. **Planar plateau sharpness witness (`Dynamics.exists_posDefEnvelope_not_strictMonoOn_fin2`)**:
   concrete radially unbounded continuous positive-definite function on `EuclideanSpace ℝ (Fin 2)`
   whose raw lower and upper envelopes fail `StrictMonoOn` on a radial plateau while admitting
   global `ODE.IsClassKInf` sandwich bounds.

## Main declarations

* `Dynamics.isClassKOn_mono_domain`, `Dynamics.isClassKOn_of_isClassK`,
  `Dynamics.invClassKOn`, `Dynamics.invClassKOn_def`, `Dynamics.apply_invClassKOn`,
  `Dynamics.invClassKOn_apply`, `Dynamics.invClassKOn_zero`,
  `Dynamics.strictMonoOn_invClassKOn`, `Dynamics.continuousOn_invClassKOn`,
  `Dynamics.isClassKOn_invClassKOn`, `Dynamics.invClassKOn_top_eq_invClassKInf`.
* `Dynamics.isStrictClassKL_sontag`, `Dynamics.exists_isStrictClassKL_ge_of_isClassKL`.
* `Dynamics.IsPosDefOn`, `Dynamics.isPosDefOn_def`, `Dynamics.isPosDefOn_iff`,
  `Dynamics.posDefLowerEnvelope`, `Dynamics.posDefUpperEnvelope`,
  `Dynamics.posDefEnvelope_sandwich`, `Dynamics.exists_isClassK_sandwich_of_isPosDefOn`,
  `Dynamics.exists_isClassKOn_sandwich_of_isPosDefOn`,
  `Dynamics.exists_isClassKInf_sandwich_of_isPosDefOn_univ`.
* `Dynamics.exists_posDefEnvelope_not_strictMonoOn_fin2`.

## References

* E. D. Sontag (1998), *Comments on integral variants of ISS*, Systems & Control Letters 34(1),
  93–100, Proposition 7.
* H. K. Khalil (2002), *Nonlinear Systems*, 3rd ed., Prentice Hall, Section 4.4, Lemma 4.3.
* Assalé Adjé, *$\mathcal{KL}$ and Lyapunov Approaches for Discrete-time Peak Computation
  Problems*, arXiv:2509.24689 (2025) (source licensed under CC BY 4.0).
-/

public section

open Filter Metric Set
open scoped Topology

namespace Dynamics

/-! ### Section 1: Restricted-domain class $\mathcal{K}$ helpers and partial inverses -/

section InvClassKOn

/-- Domain restriction of `ODE.IsClassKOn α a` to `ODE.classKInterval b` for `0 < b ≤ a`. -/
lemma isClassKOn_mono_domain {a b : EReal} {α : ℝ → ℝ} (h : ODE.IsClassKOn α a)
    (hb : 0 < b) (hba : b ≤ a) : ODE.IsClassKOn α b := by
  have hsub : ODE.classKInterval b ⊆ ODE.classKInterval a := fun _ hs ↦
    ⟨hs.1, hs.2.trans_le hba⟩
  exact ⟨hb, h.continuousOn.mono hsub, h.map_zero, h.strictMonoOn.mono hsub⟩

/-- Every global `ODE.IsClassK` function restricts to `ODE.IsClassKOn α a` for `0 < a`. -/
lemma isClassKOn_of_isClassK {a : EReal} {α : ℝ → ℝ} (h : ODE.IsClassK α) (ha : 0 < a) :
    ODE.IsClassKOn α a :=
  isClassKOn_mono_domain (ODE.isClassKOn_top_iff_isClassK.mpr h) ha le_top

/-- Partial inverse of a restricted class-$\mathcal{K}$ function `α` on `ODE.classKInterval a`
(`a : EReal`), selecting the unique preimage in `ODE.classKInterval a` when
`y ∈ α '' ODE.classKInterval a` and returning `0` outside the image. -/
noncomputable def invClassKOn (α : ℝ → ℝ) (a : EReal) (y : ℝ) : ℝ := by
  classical
  exact if h : ∃ x ∈ ODE.classKInterval a, α x = y then h.choose else 0

/-- Definitional equality for `Dynamics.invClassKOn`. -/
lemma invClassKOn_def (α : ℝ → ℝ) (a : EReal) :
    invClassKOn α a = fun y ↦ by
      classical
      exact if h : ∃ x ∈ ODE.classKInterval a, α x = y then h.choose else 0 := by
  rfl

/-- Intermediate-value existence on `[0, s₀]` for `ODE.IsClassKOn α a`. -/
lemma exists_mem_Icc_eq_of_isClassKOn {a : EReal} {α : ℝ → ℝ} (hα : ODE.IsClassKOn α a)
    {s₀ y : ℝ} (hs₀ : s₀ ∈ ODE.classKInterval a) (hy₀ : 0 ≤ y) (hys₀ : y ≤ α s₀) :
    ∃ x ∈ Set.Icc 0 s₀, α x = y := by
  have hsub : Set.Icc 0 s₀ ⊆ ODE.classKInterval a := fun x hx ↦
    ⟨hx.1, (EReal.coe_le_coe_iff.mpr hx.2).trans_lt hs₀.2⟩
  exact intermediate_value_Icc hs₀.1 (hα.continuousOn.mono hsub)
    ⟨by simpa [hα.map_zero] using hy₀, hys₀⟩

/-- Every `y ∈ [0, α s₀]` (`s₀ ∈ ODE.classKInterval a`) lies in `α '' ODE.classKInterval a`. -/
lemma mem_image_classKInterval_of_isClassKOn {a : EReal} {α : ℝ → ℝ} (hα : ODE.IsClassKOn α a)
    {s₀ y : ℝ} (hs₀ : s₀ ∈ ODE.classKInterval a) (hy₀ : 0 ≤ y) (hys₀ : y ≤ α s₀) :
    y ∈ α '' ODE.classKInterval a := by
  obtain ⟨x, hx, hxeq⟩ := exists_mem_Icc_eq_of_isClassKOn hα hs₀ hy₀ hys₀
  exact ⟨x, ⟨hx.1, (EReal.coe_le_coe_iff.mpr hx.2).trans_lt hs₀.2⟩, hxeq⟩

/-- Preimage membership in `ODE.classKInterval a` for any `y ∈ α '' ODE.classKInterval a`. -/
lemma invClassKOn_mem_classKInterval_of_mem_image {a : EReal} {α : ℝ → ℝ} {y : ℝ}
    (hy : y ∈ α '' ODE.classKInterval a) : invClassKOn α a y ∈ ODE.classKInterval a := by
  classical
  have hex : ∃ x ∈ ODE.classKInterval a, α x = y := by simpa [Set.mem_image] using hy
  rw [invClassKOn_def]
  dsimp only
  simp only [hex, ↓reduceDIte]
  exact hex.choose_spec.1

/-- Right-inverse identity on `α '' ODE.classKInterval a`. -/
lemma apply_invClassKOn_of_mem_image {a : EReal} {α : ℝ → ℝ} {y : ℝ}
    (hy : y ∈ α '' ODE.classKInterval a) : α (invClassKOn α a y) = y := by
  classical
  have hex : ∃ x ∈ ODE.classKInterval a, α x = y := by simpa [Set.mem_image] using hy
  rw [invClassKOn_def]
  dsimp only
  simp only [hex, ↓reduceDIte]
  exact hex.choose_spec.2

/-- Preimage membership in `ODE.classKInterval a` when `0 ≤ y ≤ α s₀`. -/
lemma invClassKOn_mem_classKInterval {a : EReal} {α : ℝ → ℝ} (hα : ODE.IsClassKOn α a)
    {s₀ y : ℝ} (hs₀ : s₀ ∈ ODE.classKInterval a) (hy₀ : 0 ≤ y) (hys₀ : y ≤ α s₀) :
    invClassKOn α a y ∈ ODE.classKInterval a :=
  invClassKOn_mem_classKInterval_of_mem_image
    (mem_image_classKInterval_of_isClassKOn hα hs₀ hy₀ hys₀)

/-- Right-inverse identity `α (invClassKOn α a y) = y` when `0 ≤ y ≤ α s₀`. -/
lemma apply_invClassKOn {a : EReal} {α : ℝ → ℝ} (hα : ODE.IsClassKOn α a)
    {s₀ y : ℝ} (hs₀ : s₀ ∈ ODE.classKInterval a) (hy₀ : 0 ≤ y) (hys₀ : y ≤ α s₀) :
    α (invClassKOn α a y) = y :=
  apply_invClassKOn_of_mem_image (mem_image_classKInterval_of_isClassKOn hα hs₀ hy₀ hys₀)

/-- Left-inverse identity `invClassKOn α a (α x) = x` for all `x ∈ ODE.classKInterval a`. -/
lemma invClassKOn_apply {a : EReal} {α : ℝ → ℝ} (hα : ODE.IsClassKOn α a)
    {x : ℝ} (hx : x ∈ ODE.classKInterval a) : invClassKOn α a (α x) = x := by
  have hy : α x ∈ α '' ODE.classKInterval a := ⟨x, hx, rfl⟩
  exact hα.strictMonoOn.injOn (invClassKOn_mem_classKInterval_of_mem_image hy) hx
    (apply_invClassKOn_of_mem_image hy)

/-- Vanishing at zero for `Dynamics.invClassKOn`. -/
lemma invClassKOn_zero {a : EReal} {α : ℝ → ℝ} (hα : ODE.IsClassKOn α a) :
    invClassKOn α a 0 = 0 := by
  simpa [hα.map_zero] using invClassKOn_apply hα (ODE.zero_mem_classKInterval hα.pos)

/-- Upper bound `invClassKOn α a y ≤ s₀` whenever `0 ≤ y ≤ α s₀` (`s₀ ∈ ODE.classKInterval a`). -/
lemma invClassKOn_le_of_le {a : EReal} {α : ℝ → ℝ} (hα : ODE.IsClassKOn α a)
    {s₀ y : ℝ} (hs₀ : s₀ ∈ ODE.classKInterval a) (hy₀ : 0 ≤ y) (hys₀ : y ≤ α s₀) :
    invClassKOn α a y ≤ s₀ :=
  hα.le_of_apply_le (invClassKOn_mem_classKInterval hα hs₀ hy₀ hys₀) hs₀
    (by rwa [apply_invClassKOn hα hs₀ hy₀ hys₀])

/-- Strict upper bound `invClassKOn α a y < s₀` whenever `0 ≤ y < α s₀`. -/
lemma invClassKOn_lt_of_lt {a : EReal} {α : ℝ → ℝ} (hα : ODE.IsClassKOn α a)
    {s₀ y : ℝ} (hs₀ : s₀ ∈ ODE.classKInterval a) (hy₀ : 0 ≤ y) (hys₀ : y < α s₀) :
    invClassKOn α a y < s₀ :=
  hα.lt_of_apply_lt (invClassKOn_mem_classKInterval hα hs₀ hy₀ hys₀.le) hs₀
    (by rwa [apply_invClassKOn hα hs₀ hy₀ hys₀.le])

/-- Lower bound `x ≤ invClassKOn α a y` whenever `α x ≤ y ≤ α s₀`. -/
lemma le_invClassKOn_of_le {a : EReal} {α : ℝ → ℝ} (hα : ODE.IsClassKOn α a)
    {x s₀ y : ℝ} (hx : x ∈ ODE.classKInterval a) (hs₀ : s₀ ∈ ODE.classKInterval a)
    (hxy : α x ≤ y) (hys₀ : y ≤ α s₀) : x ≤ invClassKOn α a y := by
  have hy₀ : 0 ≤ y := (hα.nonneg hx).trans hxy
  exact hα.le_of_apply_le hx (invClassKOn_mem_classKInterval hα hs₀ hy₀ hys₀)
    (by rwa [apply_invClassKOn hα hs₀ hy₀ hys₀])

/-- Strict monotonicity of `invClassKOn α a` on the full image `α '' ODE.classKInterval a`. -/
lemma strictMonoOn_invClassKOn_image {a : EReal} {α : ℝ → ℝ} (hα : ODE.IsClassKOn α a) :
    StrictMonoOn (invClassKOn α a) (α '' ODE.classKInterval a) := by
  intro y₁ hy₁ y₂ hy₂ hlt
  exact hα.lt_of_apply_lt (invClassKOn_mem_classKInterval_of_mem_image hy₁)
    (invClassKOn_mem_classKInterval_of_mem_image hy₂)
    (by rwa [apply_invClassKOn_of_mem_image hy₁, apply_invClassKOn_of_mem_image hy₂])

/-- Strict monotonicity of `invClassKOn α a` on `[0, α s₀]` for any
`s₀ ∈ ODE.classKInterval a`. -/
lemma strictMonoOn_invClassKOn {a : EReal} {α : ℝ → ℝ} (hα : ODE.IsClassKOn α a)
    {s₀ : ℝ} (hs₀ : s₀ ∈ ODE.classKInterval a) :
    StrictMonoOn (invClassKOn α a) (Set.Icc 0 (α s₀)) :=
  (strictMonoOn_invClassKOn_image hα).mono fun _ hy ↦
    mem_image_classKInterval_of_isClassKOn hα hs₀ hy.1 hy.2

/-- Continuity of `invClassKOn α a` on the full image `α '' ODE.classKInterval a`. -/
lemma continuousOn_invClassKOn_image {a : EReal} {α : ℝ → ℝ} (hα : ODE.IsClassKOn α a) :
    ContinuousOn (invClassKOn α a) (α '' ODE.classKInterval a) := by
  intro y₀ hy₀
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  let x₀ : ℝ := invClassKOn α a y₀
  have hx₀ : x₀ ∈ ODE.classKInterval a := invClassKOn_mem_classKInterval_of_mem_image hy₀
  have hx₀_app : α x₀ = y₀ := apply_invClassKOn_of_mem_image hy₀
  obtain ⟨s₁, hs₁_gt_coe, hs₁_lt_a⟩ := EReal.exists_between_coe_real hx₀.2
  have hs₁_gt : x₀ < s₁ := EReal.coe_lt_coe_iff.mp hs₁_gt_coe
  rcases eq_or_lt_of_le hx₀.1 with hx₀_zero | hx₀_pos
  · have hy₀_zero : y₀ = 0 := by rw [← hx₀_app, ← hx₀_zero, hα.map_zero]
    let x_hi : ℝ := min (ε / 2) s₁
    have hx_hi_pos : 0 < x_hi := lt_min (half_pos hε) (by linarith)
    have hx_hi_mem : x_hi ∈ ODE.classKInterval a :=
      ⟨hx_hi_pos.le, (EReal.coe_le_coe_iff.mpr (min_le_right _ _)).trans_lt hs₁_lt_a⟩
    refine ⟨α x_hi, hα.pos_of_pos hx_hi_mem hx_hi_pos, fun y hy hdist ↦ ?_⟩
    obtain ⟨x_y, hx_y, rfl⟩ := hy
    have hy_nonneg : 0 ≤ α x_y := hα.nonneg hx_y
    have hy_lt : α x_y < α x_hi := by
      rw [hy₀_zero, Real.dist_eq, sub_zero, abs_of_nonneg hy_nonneg] at hdist
      exact hdist
    have hx_lt : x_y < x_hi := hα.lt_of_apply_lt hx_y hx_hi_mem hy_lt
    rw [invClassKOn_apply hα hx_y, hy₀_zero, invClassKOn_zero hα, Real.dist_eq, sub_zero,
      abs_of_nonneg hx_y.1]
    exact hx_lt.trans_le ((min_le_left (ε / 2) s₁).trans (by linarith))
  · let x_lo : ℝ := max 0 (x₀ - ε / 2)
    let x_hi : ℝ := min s₁ (x₀ + ε / 2)
    have hx_lo_mem : x_lo ∈ ODE.classKInterval a :=
      ⟨le_max_left _ _,
        (EReal.coe_lt_coe_iff.mpr (max_lt hx₀_pos (by linarith))).trans hx₀.2⟩
    have hx_hi_mem : x_hi ∈ ODE.classKInterval a :=
      ⟨(hx₀_pos.trans (lt_min hs₁_gt (by linarith))).le,
        (EReal.coe_le_coe_iff.mpr (min_le_left _ _)).trans_lt hs₁_lt_a⟩
    have hα_lo : α x_lo < y₀ := by
      rw [← hx₀_app]
      exact hα.strictMonoOn hx_lo_mem hx₀ (max_lt hx₀_pos (by linarith))
    have hα_hi : y₀ < α x_hi := by
      rw [← hx₀_app]
      exact hα.strictMonoOn hx₀ hx_hi_mem (lt_min hs₁_gt (by linarith))
    refine ⟨min (y₀ - α x_lo) (α x_hi - y₀), lt_min (sub_pos.mpr hα_lo) (sub_pos.mpr hα_hi),
      fun y hy hdist ↦ ?_⟩
    obtain ⟨x_y, hx_y, rfl⟩ := hy
    rw [Real.dist_eq, abs_lt] at hdist
    have hy_lo : α x_lo < α x_y := by
      linarith [min_le_left (y₀ - α x_lo) (α x_hi - y₀)]
    have hy_hi : α x_y < α x_hi := by
      linarith [min_le_right (y₀ - α x_lo) (α x_hi - y₀)]
    have hx_gt : x_lo < x_y := hα.lt_of_apply_lt hx_lo_mem hx_y hy_lo
    have hx_lt : x_y < x_hi := hα.lt_of_apply_lt hx_y hx_hi_mem hy_hi
    rw [invClassKOn_apply hα hx_y, Real.dist_eq, abs_lt]
    exact ⟨by linarith [le_max_right 0 (x₀ - ε / 2)],
      by linarith [min_le_right s₁ (x₀ + ε / 2)]⟩

/-- Continuity of `invClassKOn α a` on `[0, α s₀]` for any `s₀ ∈ ODE.classKInterval a`. -/
lemma continuousOn_invClassKOn {a : EReal} {α : ℝ → ℝ} (hα : ODE.IsClassKOn α a)
    {s₀ : ℝ} (hs₀ : s₀ ∈ ODE.classKInterval a) :
    ContinuousOn (invClassKOn α a) (Set.Icc 0 (α s₀)) :=
  (continuousOn_invClassKOn_image hα).mono fun _ hy ↦
    mem_image_classKInterval_of_isClassKOn hα hs₀ hy.1 hy.2

/-- On `[0, α s₀)` for any `s₀ ∈ ODE.classKInterval a` with `0 < s₀`, `invClassKOn α a`
belongs to `ODE.IsClassKOn _ (α s₀ : EReal)`. -/
lemma isClassKOn_invClassKOn {a : EReal} {α : ℝ → ℝ} (hα : ODE.IsClassKOn α a)
    {s₀ : ℝ} (hs₀_pos : 0 < s₀) (hs₀ : s₀ ∈ ODE.classKInterval a) :
    ODE.IsClassKOn (invClassKOn α a) (α s₀ : EReal) := by
  have hsub : ODE.classKInterval (α s₀ : EReal) ⊆ Set.Icc 0 (α s₀) := fun _ hy ↦
    ⟨hy.1, (EReal.coe_lt_coe_iff.mp hy.2).le⟩
  exact ⟨EReal.coe_pos.mpr (hα.pos_of_pos hs₀ hs₀_pos),
    (continuousOn_invClassKOn hα hs₀).mono hsub,
    invClassKOn_zero hα, (strictMonoOn_invClassKOn hα hs₀).mono hsub⟩

/-- At `a = ⊤` (`ODE.IsClassKInf α`) and `y ≥ 0`, `invClassKOn α ⊤ y` agrees with
`Dynamics.invClassKInf α hα y`. -/
lemma invClassKOn_top_eq_invClassKInf {α : ℝ → ℝ} (hα : ODE.IsClassKInf α) {y : ℝ} (hy : 0 ≤ y) :
    invClassKOn α ⊤ y = invClassKInf α hα y := by
  have hK : ODE.IsClassKOn α ⊤ := ODE.isClassKOn_top_iff_isClassK.mpr hα.isClassK
  have hx₂ : invClassKInf α hα y ∈ ODE.classKInterval ⊤ := by
    rw [ODE.classKInterval_top]
    exact invClassKInf_mem_Ici hα hy
  calc invClassKOn α ⊤ y
      = invClassKOn α ⊤ (α (invClassKInf α hα y)) := by rw [apply_invClassKInf hα hy]
    _ = invClassKInf α hα y := invClassKOn_apply hK hx₂

end InvClassKOn

/-! ### Section 2: Strict $\mathcal{KL}$ domination via Sontag's factorization -/

section SontagFactorization

/-- Any Sontag composite `(s, t) ↦ θ₁ (θ₂ s * Real.exp (-t))` formed from
`ODE.IsClassKInf` functions `θ₁, θ₂` belongs to `Dynamics.IsStrictClassKL`. -/
theorem isStrictClassKL_sontag {θ₁ θ₂ : ℝ → ℝ}
    (hθ₁ : ODE.IsClassKInf θ₁) (hθ₂ : ODE.IsClassKInf θ₂) :
    IsStrictClassKL (fun s t ↦ θ₁ (θ₂ s * Real.exp (-t))) := by
  have hlin : IsStrictClassKL (fun r t ↦ r * Real.exp (-t)) := by
    simpa [one_mul, neg_one_mul] using isStrictClassKL_mul_exp zero_lt_one zero_lt_one
  exact (hlin.comp_left hθ₂.isClassK).comp_outer hθ₁.isClassK

/-- Every `ODE.IsClassKL` function is majorized on `[0, ∞) × [0, ∞)` by a
`Dynamics.IsStrictClassKL` comparison function (combining
`ODE.IsClassKL.exists_isClassKInf_exp_bound` with `isStrictClassKL_sontag`). -/
theorem exists_isStrictClassKL_ge_of_isClassKL {β : ℝ → ℝ → ℝ} (hβ : ODE.IsClassKL β) :
    ∃ β_strict : ℝ → ℝ → ℝ, IsStrictClassKL β_strict ∧
      ∀ s ≥ 0, ∀ t ≥ 0, β s t ≤ β_strict s t := by
  obtain ⟨θ₁, θ₂, hθ₁, hθ₂, hle⟩ := hβ.exists_isClassKInf_exp_bound
  exact ⟨fun s t ↦ θ₁ (θ₂ s * Real.exp (-t)), isStrictClassKL_sontag hθ₁ hθ₂, hle⟩

end SontagFactorization

/-! ### Section 3: Positive-definite functions, raw envelopes, and Khalil's sandwich bounds -/

section PosDefAndEnvelopes

/-- A real-valued function `f : E → ℝ` is positive definite on `X : Set E` (relative to `0 ∈ X`)
if `f` is nonnegative on `X` and vanishes on `X` if and only if `x = 0`. -/
def IsPosDefOn {E : Type*} [Zero E] (X : Set E) (f : E → ℝ) : Prop :=
  (0 : E) ∈ X ∧ (∀ x ∈ X, 0 ≤ f x) ∧ ∀ x ∈ X, f x = 0 ↔ x = 0

/-- Definitional equality for `Dynamics.IsPosDefOn`. -/
lemma isPosDefOn_def {E : Type*} [Zero E] (X : Set E) (f : E → ℝ) :
    IsPosDefOn X f =
      ((0 : E) ∈ X ∧ (∀ x ∈ X, 0 ≤ f x) ∧ ∀ x ∈ X, f x = 0 ↔ x = 0) := by
  rfl

/-- Characterization of `Dynamics.IsPosDefOn`. -/
@[simp, grind =] lemma isPosDefOn_iff {E : Type*} [Zero E] {X : Set E} {f : E → ℝ} :
    IsPosDefOn X f ↔
      (0 : E) ∈ X ∧ (∀ x ∈ X, 0 ≤ f x) ∧ ∀ x ∈ X, f x = 0 ↔ x = 0 := by
  rfl

namespace IsPosDefOn

variable {E : Type*} [Zero E] {X : Set E} {f : E → ℝ}

/-- Membership of the origin `0 ∈ X`. -/
lemma zero_mem (h : IsPosDefOn X f) : (0 : E) ∈ X := h.1

/-- Nonnegativity of `f` on `X`. -/
lemma nonneg (h : IsPosDefOn X f) {x : E} (hx : x ∈ X) : 0 ≤ f x := h.2.1 x hx

/-- Zero-set characterization on `X`. -/
lemma eq_zero_iff (h : IsPosDefOn X f) {x : E} (hx : x ∈ X) : f x = 0 ↔ x = 0 := h.2.2 x hx

/-- Vanishing at the origin `f 0 = 0`. -/
lemma map_zero (h : IsPosDefOn X f) : f 0 = 0 := (h.eq_zero_iff h.zero_mem).mpr rfl

/-- Strict positivity `0 < f x` for all nonzero `x ∈ X`. -/
lemma pos_of_ne_zero (h : IsPosDefOn X f) {x : E} (hx : x ∈ X) (hx0 : x ≠ 0) : 0 < f x :=
  lt_of_le_of_ne (h.nonneg hx) fun heq ↦ hx0 ((h.eq_zero_iff hx).mp heq.symm)

/-- Restriction of `Dynamics.IsPosDefOn` to a subset `X₁ ⊆ X` containing `0`. -/
lemma mono {X₁ : Set E} (h : IsPosDefOn X f) (hsub : X₁ ⊆ X) (h0 : (0 : E) ∈ X₁) :
    IsPosDefOn X₁ f :=
  ⟨h0, fun _ hx ↦ h.nonneg (hsub hx), fun _ hx ↦ h.eq_zero_iff (hsub hx)⟩

end IsPosDefOn

/-- Khalil's raw radial lower envelope `L_r(s) = inf {f x | s ≤ ‖x‖ ≤ r}` on the closed
spherical shell `{x : E | s ≤ ‖x‖ ∧ ‖x‖ ≤ r}`. -/
noncomputable def posDefLowerEnvelope {E : Type*} [SeminormedAddCommGroup E]
    (f : E → ℝ) (r s : ℝ) : ℝ :=
  sInf (f '' {x : E | s ≤ ‖x‖ ∧ ‖x‖ ≤ r})

/-- Definitional equality for `Dynamics.posDefLowerEnvelope`. -/
lemma posDefLowerEnvelope_def {E : Type*} [SeminormedAddCommGroup E] (f : E → ℝ) :
    posDefLowerEnvelope f = fun r s ↦ sInf (f '' {x : E | s ≤ ‖x‖ ∧ ‖x‖ ≤ r}) := by
  rfl

/-- Pointwise evaluation of `Dynamics.posDefLowerEnvelope`. -/
@[simp, grind =] lemma posDefLowerEnvelope_apply {E : Type*} [SeminormedAddCommGroup E]
    (f : E → ℝ) (r s : ℝ) :
    posDefLowerEnvelope f r s = sInf (f '' {x : E | s ≤ ‖x‖ ∧ ‖x‖ ≤ r}) := by
  rfl

/-- Khalil's raw radial upper envelope `U(s) = sup {f x | ‖x‖ ≤ s}` on `Metric.closedBall 0 s`. -/
noncomputable def posDefUpperEnvelope {E : Type*} [SeminormedAddCommGroup E]
    (f : E → ℝ) (s : ℝ) : ℝ :=
  sSup (f '' Metric.closedBall (0 : E) s)

/-- Definitional equality for `Dynamics.posDefUpperEnvelope`. -/
lemma posDefUpperEnvelope_def {E : Type*} [SeminormedAddCommGroup E] (f : E → ℝ) :
    posDefUpperEnvelope f = fun s ↦ sSup (f '' Metric.closedBall (0 : E) s) := by
  rfl

/-- Pointwise evaluation of `Dynamics.posDefUpperEnvelope`. -/
@[simp, grind =] lemma posDefUpperEnvelope_apply {E : Type*} [SeminormedAddCommGroup E]
    (f : E → ℝ) (s : ℝ) :
    posDefUpperEnvelope f s = sSup (f '' Metric.closedBall (0 : E) s) := by
  rfl

private lemma isCompact_shell {E : Type*} [SeminormedAddCommGroup E] [ProperSpace E]
    (r s : ℝ) : IsCompact {x : E | s ≤ ‖x‖ ∧ ‖x‖ ≤ r} := by
  have heq : {x : E | s ≤ ‖x‖ ∧ ‖x‖ ≤ r} = Metric.closedBall (0 : E) r ∩ {x : E | s ≤ ‖x‖} := by
    ext x
    simp [Metric.mem_closedBall, dist_zero_right, and_comm]
  rw [heq]
  exact (isCompact_closedBall (0 : E) r).inter_right (isClosed_le continuous_const continuous_norm)

private lemma shell_subset_closedBall {E : Type*} [SeminormedAddCommGroup E] (r s : ℝ) :
    {x : E | s ≤ ‖x‖ ∧ ‖x‖ ≤ r} ⊆ Metric.closedBall (0 : E) r := fun _ hx ↦ by
  simpa [Metric.mem_closedBall, dist_zero_right] using hx.2

private lemma exists_norm_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Nontrivial E]
    {s : ℝ} (hs : 0 ≤ s) : ∃ x : E, ‖x‖ = s := by
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  refine ⟨(s / ‖v‖) • v, ?_⟩
  rw [norm_smul, Real.norm_of_nonneg (div_nonneg hs (norm_nonneg v)),
    div_mul_cancel₀ s (norm_ne_zero_iff.mpr hv)]

/-- Evaluation of `posDefUpperEnvelope` at `0` on a normed group. -/
lemma posDefUpperEnvelope_zero_apply {E : Type*} [NormedAddCommGroup E] (f : E → ℝ) :
    posDefUpperEnvelope f 0 = f 0 := by
  simp

/-- `posDefUpperEnvelope f 0 = 0` for any `IsPosDefOn X f`. -/
lemma IsPosDefOn.posDefUpperEnvelope_zero {E : Type*} [NormedAddCommGroup E]
    {X : Set E} {f : E → ℝ} (hpd : IsPosDefOn X f) :
    posDefUpperEnvelope f 0 = 0 := by
  rw [posDefUpperEnvelope_zero_apply, hpd.map_zero]

/-- `posDefLowerEnvelope f r 0 = 0` whenever `Metric.closedBall 0 r ⊆ X` (`0 ≤ r`). -/
lemma IsPosDefOn.posDefLowerEnvelope_zero {E : Type*} [NormedAddCommGroup E]
    {X : Set E} {f : E → ℝ} (hpd : IsPosDefOn X f) {r : ℝ} (hr : 0 ≤ r)
    (hball : Metric.closedBall (0 : E) r ⊆ X) :
    posDefLowerEnvelope f r 0 = 0 := by
  rw [posDefLowerEnvelope_apply]
  have hmem : (0 : ℝ) ∈ f '' {x : E | 0 ≤ ‖x‖ ∧ ‖x‖ ≤ r} :=
    ⟨0, ⟨norm_nonneg 0, by simpa using hr⟩, hpd.map_zero⟩
  have hbdd : BddBelow (f '' {x : E | 0 ≤ ‖x‖ ∧ ‖x‖ ≤ r}) := ⟨0, fun _ hy ↦ by
    obtain ⟨x, hx, rfl⟩ := hy
    exact hpd.nonneg (hball (shell_subset_closedBall r 0 hx))⟩
  exact le_antisymm (csInf_le hbdd hmem) (le_csInf ⟨0, hmem⟩ hbdd.choose_spec |> fun _ ↦
    le_csInf ⟨0, hmem⟩ fun _ hy ↦ by
      obtain ⟨x, hx, rfl⟩ := hy
      exact hpd.nonneg (hball (shell_subset_closedBall r 0 hx)))

/-- Raw envelope sandwich `posDefLowerEnvelope f r ‖x‖ ≤ f x ≤ posDefUpperEnvelope f ‖x‖`
for every `x ∈ Metric.closedBall 0 r`. -/
theorem posDefEnvelope_sandwich {E : Type*} [SeminormedAddCommGroup E] [ProperSpace E]
    {f : E → ℝ} {r : ℝ} (hcont : ContinuousOn f (Metric.closedBall (0 : E) r))
    {x : E} (hx : x ∈ Metric.closedBall (0 : E) r) :
    posDefLowerEnvelope f r ‖x‖ ≤ f x ∧ f x ≤ posDefUpperEnvelope f ‖x‖ := by
  have hx_norm : ‖x‖ ≤ r := by simpa [Metric.mem_closedBall, dist_zero_right] using hx
  have hlow_comp : IsCompact (f '' {y : E | ‖x‖ ≤ ‖y‖ ∧ ‖y‖ ≤ r}) :=
    (isCompact_shell r ‖x‖).image_of_continuousOn (hcont.mono (shell_subset_closedBall r ‖x‖))
  have hupp_comp : IsCompact (f '' Metric.closedBall (0 : E) ‖x‖) :=
    (isCompact_closedBall (0 : E) ‖x‖).image_of_continuousOn
      (hcont.mono (Metric.closedBall_subset_closedBall hx_norm))
  refine ⟨?_, ?_⟩
  · rw [posDefLowerEnvelope_apply]
    exact csInf_le hlow_comp.bddBelow ⟨x, ⟨le_rfl, hx_norm⟩, rfl⟩
  · rw [posDefUpperEnvelope_apply]
    exact le_csSup hupp_comp.bddAbove ⟨x, by simp [Metric.mem_closedBall, dist_zero_right], rfl⟩

/-- Monotonicity of `posDefUpperEnvelope f` on `[0, r]`. -/
theorem monotoneOn_posDefUpperEnvelope {E : Type*} [SeminormedAddCommGroup E] [ProperSpace E]
    {f : E → ℝ} {r : ℝ} (hcont : ContinuousOn f (Metric.closedBall (0 : E) r)) :
    MonotoneOn (posDefUpperEnvelope f) (Set.Icc 0 r) := by
  intro s₁ hs₁ s₂ hs₂ hle
  rw [posDefUpperEnvelope_apply, posDefUpperEnvelope_apply]
  have hcomp₂ : IsCompact (f '' Metric.closedBall (0 : E) s₂) :=
    (isCompact_closedBall (0 : E) s₂).image_of_continuousOn
      (hcont.mono (Metric.closedBall_subset_closedBall hs₂.2))
  have hne₁ : (f '' Metric.closedBall (0 : E) s₁).Nonempty :=
    ⟨f 0, 0, Metric.mem_closedBall_self hs₁.1, rfl⟩
  exact csSup_le_csSup hcomp₂.bddAbove hne₁
    (Set.image_mono (Metric.closedBall_subset_closedBall hle))

/-- Right-continuity at `0` of `posDefUpperEnvelope f` on `[0, r]`. -/
theorem tendsto_posDefUpperEnvelope_zero {E : Type*} [NormedAddCommGroup E] [ProperSpace E]
    {X : Set E} {f : E → ℝ} {r : ℝ} (hr : 0 < r)
    (hball : Metric.closedBall (0 : E) r ⊆ X) (hpd : IsPosDefOn X f)
    (hcont : ContinuousOn f (Metric.closedBall (0 : E) r)) :
    Filter.Tendsto (posDefUpperEnvelope f) (𝓝[Set.Icc 0 r] 0) (𝓝 0) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  have hcont0 : ContinuousAt f 0 :=
    hcont.continuousAt (Metric.closedBall_mem_nhds (0 : E) hr)
  obtain ⟨δ, hδ, hball_δ⟩ := Metric.continuousAt_iff.mp hcont0 (ε / 2) (half_pos hε)
  refine ⟨δ, hδ, fun s hs hdist ↦ ?_⟩
  have hs_lt : s < δ := by simpa [Real.dist_eq, abs_of_nonneg hs.1] using hdist
  have hne : (f '' Metric.closedBall (0 : E) s).Nonempty :=
    ⟨f 0, 0, Metric.mem_closedBall_self hs.1, rfl⟩
  have hcomp : IsCompact (f '' Metric.closedBall (0 : E) s) :=
    (isCompact_closedBall (0 : E) s).image_of_continuousOn
      (hcont.mono (Metric.closedBall_subset_closedBall hs.2))
  have hnn : 0 ≤ posDefUpperEnvelope f s := by
    rw [posDefUpperEnvelope_apply, ← hpd.map_zero]
    exact le_csSup hcomp.bddAbove ⟨0, Metric.mem_closedBall_self hs.1, rfl⟩
  have hle : posDefUpperEnvelope f s ≤ ε / 2 := by
    rw [posDefUpperEnvelope_apply]
    refine csSup_le hne fun _ hy ↦ ?_
    obtain ⟨x, hx, rfl⟩ := hy
    have hfx := hball_δ (lt_of_le_of_lt hx hs_lt)
    rw [hpd.map_zero, Real.dist_eq, sub_zero,
      abs_of_nonneg (hpd.nonneg (hball (Metric.closedBall_subset_closedBall hs.2 hx)))] at hfx
    exact hfx.le
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
  linarith

/-- Strict positivity of `posDefLowerEnvelope f r s` for `s ∈ (0, r]` on a nontrivial proper
real normed space. -/
theorem posDefLowerEnvelope_pos {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ProperSpace E] [Nontrivial E] {X : Set E} {f : E → ℝ} {r : ℝ}
    (hball : Metric.closedBall (0 : E) r ⊆ X) (hpd : IsPosDefOn X f)
    (hcont : ContinuousOn f (Metric.closedBall (0 : E) r))
    {s : ℝ} (hs : s ∈ Set.Ioc 0 r) :
    0 < posDefLowerEnvelope f r s := by
  obtain ⟨x₀, hx₀_norm⟩ := exists_norm_eq (E := E) hs.1.le
  have hne : {x : E | s ≤ ‖x‖ ∧ ‖x‖ ≤ r}.Nonempty :=
    ⟨x₀, hx₀_norm.symm.le, hx₀_norm.le.trans hs.2⟩
  obtain ⟨xmin, hxmin, hmin⟩ := (isCompact_shell r s).exists_isMinOn hne
    (hcont.mono (shell_subset_closedBall r s))
  have hxmin_ne : xmin ≠ 0 := by
    intro h0
    simp only [Set.mem_ofPred_eq, h0, norm_zero] at hxmin
    linarith [hs.1, hxmin.1]
  have hpos : 0 < f xmin :=
    hpd.pos_of_ne_zero (hball (shell_subset_closedBall r s hxmin)) hxmin_ne
  rw [posDefLowerEnvelope_apply]
  refine lt_of_lt_of_le hpos (le_csInf (hne.image f) fun _ hy ↦ ?_)
  obtain ⟨y, hy_mem, rfl⟩ := hy
  exact hmin hy_mem

/-- Monotonicity of `posDefLowerEnvelope f r` on `[0, r]` on a nontrivial proper real normed
space. -/
theorem monotoneOn_posDefLowerEnvelope {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ProperSpace E] [Nontrivial E] {f : E → ℝ} {r : ℝ}
    (hcont : ContinuousOn f (Metric.closedBall (0 : E) r)) :
    MonotoneOn (posDefLowerEnvelope f r) (Set.Icc 0 r) := by
  intro s₁ hs₁ s₂ hs₂ hle
  rw [posDefLowerEnvelope_apply, posDefLowerEnvelope_apply]
  obtain ⟨x₂, hx₂_norm⟩ := exists_norm_eq (E := E) hs₂.1
  have hne₂ : (f '' {x : E | s₂ ≤ ‖x‖ ∧ ‖x‖ ≤ r}).Nonempty :=
    ⟨f x₂, x₂, ⟨hx₂_norm.symm.le, hx₂_norm.le.trans hs₂.2⟩, rfl⟩
  have hcomp₁ : IsCompact (f '' {x : E | s₁ ≤ ‖x‖ ∧ ‖x‖ ≤ r}) :=
    (isCompact_shell r s₁).image_of_continuousOn (hcont.mono (shell_subset_closedBall r s₁))
  exact csInf_le_csInf hcomp₁.bddBelow hne₂
    (Set.image_mono fun _ hx ↦ ⟨hle.trans hx.1, hx.2⟩)

/-- Right-continuity at `0` of `posDefLowerEnvelope f r` on `[0, r]`. -/
theorem tendsto_posDefLowerEnvelope_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ProperSpace E] [Nontrivial E] {X : Set E} {f : E → ℝ} {r : ℝ} (hr : 0 < r)
    (hball : Metric.closedBall (0 : E) r ⊆ X) (hpd : IsPosDefOn X f)
    (hcont : ContinuousOn f (Metric.closedBall (0 : E) r)) :
    Filter.Tendsto (posDefLowerEnvelope f r) (𝓝[Set.Icc 0 r] 0) (𝓝 0) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨δ, hδ, hball_δ⟩ := Metric.continuousAt_iff.mp
    (hcont.continuousAt (Metric.closedBall_mem_nhds (0 : E) hr)) ε hε
  refine ⟨δ, hδ, fun s hs hdist ↦ ?_⟩
  have hs_lt : s < δ := by simpa [Real.dist_eq, abs_of_nonneg hs.1] using hdist
  obtain ⟨xs, hxs_norm⟩ := exists_norm_eq (E := E) hs.1
  have hxs_ball : xs ∈ Metric.closedBall (0 : E) r := by
    simpa [Metric.mem_closedBall, dist_zero_right, hxs_norm] using hs.2
  have hlow_le : posDefLowerEnvelope f r s ≤ f xs := by
    simpa [hxs_norm] using (posDefEnvelope_sandwich hcont hxs_ball).1
  have hnn : 0 ≤ posDefLowerEnvelope f r s := by
    simpa only [hpd.posDefLowerEnvelope_zero hr.le hball] using
      monotoneOn_posDefLowerEnvelope hcont ⟨le_rfl, hr.le⟩ hs hs.1
  have hxs_dist : dist xs 0 < δ := by
    simpa [dist_zero_right, hxs_norm] using hs_lt
  have hfxs_lt : f xs < ε := by
    have h1 := hball_δ hxs_dist
    rwa [hpd.map_zero, Real.dist_eq, sub_zero, abs_of_nonneg (hpd.nonneg (hball hxs_ball))] at h1
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
  exact hlow_le.trans_lt hfxs_lt

/-- Integral-smoothing minorant helper: any monotone function `L : ℝ → ℝ` on `[0, ∞)` with
`L 0 = 0` and `L s > 0` for all `s > 0` admits a minorant `α₁(s) = (∫_0^s L) / (s + 1)` in
`ODE.IsClassK` (which moreover belongs to `ODE.IsClassKInf` whenever `L` tends to `+∞`). -/
private theorem exists_smoothed_lower_classK {L : ℝ → ℝ}
    (hL0 : L 0 = 0) (hL_pos : ∀ s, 0 < s → 0 < L s) (hL_mono : MonotoneOn L (Set.Ici 0)) :
    ∃ α₁ : ℝ → ℝ, ODE.IsClassK α₁ ∧ (∀ s, 0 ≤ s → α₁ s ≤ L s) ∧
      (Filter.Tendsto L Filter.atTop Filter.atTop → ODE.IsClassKInf α₁) := by
  let F : ℝ → ℝ := fun s ↦ ∫ v in (0 : ℝ)..s, L v
  let α₁ : ℝ → ℝ := fun s ↦ if s < 0 then 0 else F s / (s + 1)
  have hL_nn : ∀ s, 0 ≤ s → 0 ≤ L s := fun s hs ↦ by
    rcases eq_or_lt_of_le hs with rfl | hs_pos
    · exact hL0.symm.le
    · exact (hL_pos s hs_pos).le
  have hint : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b → IntervalIntegrable L MeasureTheory.volume a b :=
    fun ha hab ↦ (hL_mono.mono fun _ hx ↦ ha.trans (Set.uIcc_of_le hab ▸ hx).1).intervalIntegrable
  have hα₁_nonneg_eq : ∀ {s : ℝ}, 0 ≤ s → α₁ s = F s / (s + 1) := fun hs ↦ by
    simp [α₁, not_lt.mpr hs]
  have hα₁_zero : α₁ 0 = 0 := by simp [α₁, F]
  have hF_cont : ContinuousOn F (Set.Ici 0) := fun x₀ hx₀ ↦ by
    have h0x : (0 : ℝ) ≤ x₀ + 1 := by change (0 : ℝ) ≤ x₀ at hx₀; linarith
    have hint_uIcc : MeasureTheory.IntegrableOn L (Set.uIcc 0 (x₀ + 1)) MeasureTheory.volume :=
      (hL_mono.mono fun _ hx ↦ le_rfl.trans (Set.uIcc_of_le h0x ▸ hx).1).integrableOn_isCompact
        isCompact_uIcc
    have hcont : ContinuousOn F (Set.Icc 0 (x₀ + 1)) := by
      simpa [Set.uIcc_of_le h0x] using intervalIntegral.continuousOn_primitive_interval hint_uIcc
    exact (hcont x₀ ⟨hx₀, by linarith⟩).mono_of_mem_nhdsWithin
      (mem_nhdsWithin.mpr ⟨Set.Iio (x₀ + 1), isOpen_Iio, by change x₀ < x₀ + 1; linarith,
        fun _ hy ↦ ⟨hy.2, (Set.mem_Iio.mp hy.1).le⟩⟩)
  have hα₁_cont : ContinuousOn α₁ (Set.Ici 0) :=
    (hF_cont.div (continuousOn_id.add continuousOn_const) fun x hx ↦ by
      change 0 ≤ x at hx
      simp only [Pi.add_apply, id_eq]
      linarith).congr fun x hx ↦ hα₁_nonneg_eq hx
  have hF_upper : ∀ {s : ℝ}, 0 ≤ s → F s ≤ s * L s := fun {s} hs ↦ by
    calc F s = ∫ v in (0 : ℝ)..s, L v := rfl
      _ ≤ ∫ _ in (0 : ℝ)..s, L s := intervalIntegral.integral_mono_on hs
          (hint le_rfl hs) intervalIntegrable_const fun _ hv ↦ hL_mono hv.1 hs hv.2
      _ = s * L s := by rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero]
  have hF_lower : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b → (b - a) * L a ≤ ∫ v in a..b, L v :=
    fun {a b} ha hab ↦ by
      calc (b - a) * L a = ∫ _ in a..b, L a := by
              rw [intervalIntegral.integral_const, smul_eq_mul]
        _ ≤ ∫ v in a..b, L v := intervalIntegral.integral_mono_on hab
              intervalIntegrable_const (hint ha hab) fun _ hv ↦
                hL_mono ha (ha.trans hv.1) hv.1
  have hα₁_le : ∀ s, 0 ≤ s → α₁ s ≤ L s := fun s hs ↦ by
    rw [hα₁_nonneg_eq hs, div_le_iff₀ (by linarith)]
    nlinarith [hF_upper hs, hL_nn s hs]
  have hα₁_strict : StrictMonoOn α₁ (Set.Ici 0) := fun s₁ hs₁ s₂ hs₂ hlt ↦ by
    change 0 ≤ s₁ at hs₁
    change 0 ≤ s₂ at hs₂
    rcases eq_or_lt_of_le hs₁ with rfl | hs₁_pos
    · rw [hα₁_zero, hα₁_nonneg_eq hs₂]
      have hhalf_le : s₂ / 2 ≤ s₂ := by linarith
      have hsplit := (intervalIntegral.integral_add_adjacent_intervals
        (hint le_rfl (half_pos hlt).le) (hint (half_pos hlt).le hhalf_le)).symm
      have h1 : 0 ≤ ∫ v in (0 : ℝ)..(s₂ / 2), L v :=
        intervalIntegral.integral_nonneg (half_pos hlt).le fun v hv ↦ hL_nn v hv.1
      have h2 : (s₂ - s₂ / 2) * L (s₂ / 2) ≤ ∫ v in (s₂ / 2)..s₂, L v :=
        hF_lower (half_pos hlt).le hhalf_le
      have hpos_int : 0 < F s₂ := by
        dsimp [F]
        rw [hsplit]
        nlinarith [hL_pos (s₂ / 2) (half_pos hlt)]
      exact div_pos hpos_int (by linarith)
    · rw [hα₁_nonneg_eq hs₁, hα₁_nonneg_eq hs₂, div_lt_div_iff₀ (by linarith) (by linarith)]
      have hsplit : F s₂ = F s₁ + ∫ v in s₁..s₂, L v :=
        (intervalIntegral.integral_add_adjacent_intervals
          (hint le_rfl hs₁) (hint hs₁ hlt.le)).symm
      have hlow : (s₂ - s₁) * L s₁ ≤ ∫ v in s₁..s₂, L v := hF_lower hs₁ hlt.le
      have hup : F s₁ ≤ s₁ * L s₁ := hF_upper hs₁
      have hLs₁ : 0 < L s₁ := hL_pos s₁ hs₁_pos
      rw [hsplit]
      nlinarith
  have hK : ODE.IsClassK α₁ := ⟨hα₁_cont, hα₁_zero, hα₁_strict⟩
  refine ⟨α₁, hK, hα₁_le, fun htop ↦ ⟨hK, Filter.tendsto_atTop_atTop.mpr fun B ↦ ?_⟩⟩
  let B' : ℝ := max B 1
  have hB'_pos : 0 < B' := lt_of_lt_of_le zero_lt_one (le_max_right B 1)
  obtain ⟨R₀, hR₀⟩ := Filter.eventually_atTop.mp (htop.eventually_ge_atTop (2 * B'))
  let R : ℝ := max R₀ 0
  have hR_nn : 0 ≤ R := le_max_right R₀ 0
  refine ⟨2 * R + 1, fun s hs ↦ ?_⟩
  have hs_nn : 0 ≤ s := by linarith
  have hRs : R ≤ s := by linarith
  have hsplit : F s = F R + ∫ v in R..s, L v :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hint le_rfl hR_nn) (hint hR_nn hRs)).symm
  have hFR_nn : 0 ≤ F R :=
    intervalIntegral.integral_nonneg hR_nn fun v hv ↦ hL_nn v hv.1
  have htail_ge : (s - R) * (2 * B') ≤ ∫ v in R..s, L v :=
    (mul_le_mul_of_nonneg_left (hR₀ R (le_max_left R₀ 0)) (by linarith)).trans
      (hF_lower hR_nn hRs)
  have hB_le : B ≤ B' := le_max_left B 1
  rw [hα₁_nonneg_eq hs_nn, le_div_iff₀ (by linarith)]
  rw [hsplit]
  nlinarith

/-- **Khalil's Local Comparison-Function Sandwich Lemma** (`ODE.IsClassK` form, Khalil 2002,
Lemma 4.3): if `f : E → ℝ` is positive definite on `X` (`Metric.closedBall 0 r ⊆ X`, `0 < r`)
and continuous on `Metric.closedBall 0 r` in a proper real normed space, there exist
`α₁, α₂ : ℝ → ℝ` in `ODE.IsClassK` such that `α₁ ‖x‖ ≤ f x ≤ α₂ ‖x‖` for all
`x ∈ Metric.closedBall 0 r`. -/
theorem exists_isClassK_sandwich_of_isPosDefOn
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    {X : Set E} {f : E → ℝ} {r : ℝ} (hr : 0 < r)
    (hball : Metric.closedBall (0 : E) r ⊆ X)
    (hpd : IsPosDefOn X f) (hcont : ContinuousOn f (Metric.closedBall (0 : E) r)) :
    ∃ α₁ α₂ : ℝ → ℝ, ODE.IsClassK α₁ ∧ ODE.IsClassK α₂ ∧
      ∀ x ∈ Metric.closedBall (0 : E) r, α₁ ‖x‖ ≤ f x ∧ f x ≤ α₂ ‖x‖ := by
  rcases subsingleton_or_nontrivial E with hsub | hnt
  · refine ⟨id, id, ODE.isClassK_id, ODE.isClassK_id, fun x _ ↦ ?_⟩
    rw [Subsingleton.elim x 0, norm_zero, hpd.map_zero]
    exact ⟨le_rfl, le_rfl⟩
  · have h0_int : (0 : E) ∈ interior (Metric.closedBall (0 : E) r) :=
      mem_interior_iff_mem_nhds.mpr (Metric.closedBall_mem_nhds 0 hr)
    obtain ⟨α₂, hα₂, hα₂_ge⟩ := exists_isClassKInf_ge_of_continuousOn_compact
      (isCompact_closedBall 0 r) h0_int hcont hpd.map_zero fun x hx ↦ hpd.nonneg (hball hx)
    let L : ℝ → ℝ := fun s ↦
      if s ≤ 0 then 0 else if s ≤ r then posDefLowerEnvelope f r s else posDefLowerEnvelope f r r
    have hL0 : L 0 = 0 := by simp [L]
    have hL_pos : ∀ s, 0 < s → 0 < L s := fun s hs ↦ by
      simp only [L, not_le.mpr hs, ↓reduceIte]
      split_ifs with hsr
      · exact posDefLowerEnvelope_pos hball hpd hcont ⟨hs, hsr⟩
      · exact posDefLowerEnvelope_pos hball hpd hcont ⟨hr, le_rfl⟩
    have hL_mono : MonotoneOn L (Set.Ici 0) := fun s₁ hs₁ s₂ hs₂ hle ↦ by
      change 0 ≤ s₁ at hs₁
      change 0 ≤ s₂ at hs₂
      rcases eq_or_lt_of_le hs₁ with rfl | hs₁_pos
      · rw [hL0]
        rcases eq_or_lt_of_le hs₂ with rfl | hs₂_pos
        · exact hL0.symm.le
        · exact (hL_pos s₂ hs₂_pos).le
      · have hs₂_pos : 0 < s₂ := hs₁_pos.trans_le hle
        simp only [L, not_le.mpr hs₁_pos, not_le.mpr hs₂_pos, ↓reduceIte]
        have hmono_env := monotoneOn_posDefLowerEnvelope hcont
        split_ifs with h₁ h₂
        · exact hmono_env ⟨hs₁_pos.le, h₁⟩ ⟨hs₂_pos.le, h₂⟩ hle
        · exact hmono_env ⟨hs₁_pos.le, h₁⟩ ⟨hr.le, le_rfl⟩ h₁
        · exfalso; linarith
        · exact le_rfl
    obtain ⟨α₁, hα₁, hα₁_le, _⟩ := exists_smoothed_lower_classK hL0 hL_pos hL_mono
    refine ⟨α₁, α₂, hα₁, hα₂.isClassK, fun x hx ↦ ⟨?_, hα₂_ge x hx⟩⟩
    have hx_norm : ‖x‖ ≤ r := by simpa [Metric.mem_closedBall, dist_zero_right] using hx
    rcases eq_or_lt_of_le (norm_nonneg x) with h0 | hpos
    · rw [← h0, hα₁.map_zero]
      exact hpd.nonneg (hball hx)
    · calc α₁ ‖x‖ ≤ L ‖x‖ := hα₁_le ‖x‖ hpos.le
        _ = posDefLowerEnvelope f r ‖x‖ := by simp [L, not_le.mpr hpos, hx_norm]
        _ ≤ f x := (posDefEnvelope_sandwich hcont hx).1

/-- **Khalil's Local Comparison-Function Sandwich Lemma** (`ODE.IsClassKOn` form, Khalil 2002,
Lemma 4.3): under the same hypotheses on `Metric.closedBall 0 r ⊆ X` (`0 < r`), there exist
`α₁, α₂` in `ODE.IsClassKOn _ (r : EReal)` satisfying `α₁ ‖x‖ ≤ f x ≤ α₂ ‖x‖` for all
`x ∈ Metric.closedBall 0 r`. -/
theorem exists_isClassKOn_sandwich_of_isPosDefOn
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    {X : Set E} {f : E → ℝ} {r : ℝ} (hr : 0 < r)
    (hball : Metric.closedBall (0 : E) r ⊆ X)
    (hpd : IsPosDefOn X f) (hcont : ContinuousOn f (Metric.closedBall (0 : E) r)) :
    ∃ α₁ α₂ : ℝ → ℝ, ODE.IsClassKOn α₁ (r : EReal) ∧ ODE.IsClassKOn α₂ (r : EReal) ∧
      ∀ x ∈ Metric.closedBall (0 : E) r, α₁ ‖x‖ ≤ f x ∧ f x ≤ α₂ ‖x‖ := by
  obtain ⟨α₁, α₂, hα₁, hα₂, hsand⟩ :=
    exists_isClassK_sandwich_of_isPosDefOn hr hball hpd hcont
  have hrE : (0 : EReal) < (r : EReal) := EReal.coe_pos.mpr hr
  exact ⟨α₁, α₂, isClassKOn_of_isClassK hα₁ hrE, isClassKOn_of_isClassK hα₂ hrE, hsand⟩

/-- **Khalil's Global Radially Unbounded Comparison-Function Sandwich Lemma** (Khalil 2002,
Lemma 4.3): if `f : E → ℝ` is continuous on a proper real normed space `E`, positive definite
on `Set.univ`, and radially unbounded (`Tendsto f (Bornology.cobounded E) atTop`), then there
exist `α₁, α₂ : ℝ → ℝ` in `ODE.IsClassKInf` such that `α₁ ‖x‖ ≤ f x ≤ α₂ ‖x‖` for all `x : E`. -/
theorem exists_isClassKInf_sandwich_of_isPosDefOn_univ
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    {f : E → ℝ} (hpd : IsPosDefOn Set.univ f) (hcont : Continuous f)
    (hcoercive : Filter.Tendsto f (Bornology.cobounded E) Filter.atTop) :
    ∃ α₁ α₂ : ℝ → ℝ, ODE.IsClassKInf α₁ ∧ ODE.IsClassKInf α₂ ∧
      ∀ x : E, α₁ ‖x‖ ≤ f x ∧ f x ≤ α₂ ‖x‖ := by
  rcases subsingleton_or_nontrivial E with hsub | hnt
  · refine ⟨id, id, ODE.isClassKInf_id, ODE.isClassKInf_id, fun x ↦ ?_⟩
    rw [Subsingleton.elim x 0, norm_zero, hpd.map_zero]
    exact ⟨le_rfl, le_rfl⟩
  · let U : ℝ → ℝ := fun s ↦ if 0 ≤ s then posDefUpperEnvelope f s else 0
    have hU_nn : ∀ s, 0 ≤ s → 0 ≤ U s := fun s hs ↦ by
      simp only [U, hs, ↓reduceIte, posDefUpperEnvelope_apply]
      have hcomp : IsCompact (f '' Metric.closedBall (0 : E) s) :=
        (isCompact_closedBall (0 : E) s).image hcont
      simpa [hpd.map_zero] using le_csSup hcomp.bddAbove ⟨0, Metric.mem_closedBall_self hs, rfl⟩
    have hU_mono : MonotoneOn U (Set.Ici 0) := fun s₁ hs₁ s₂ hs₂ hle ↦ by
      change 0 ≤ s₁ at hs₁
      change 0 ≤ s₂ at hs₂
      simp only [U, hs₁, hs₂, ↓reduceIte, posDefUpperEnvelope_apply]
      exact csSup_le_csSup ((isCompact_closedBall (0 : E) s₂).image hcont).bddAbove
        ⟨f 0, 0, Metric.mem_closedBall_self hs₁, rfl⟩
        (Set.image_mono (Metric.closedBall_subset_closedBall hle))
    have hU_zero : Filter.Tendsto U (𝓝[>] 0) (𝓝 0) := by
      have hlim := tendsto_posDefUpperEnvelope_zero zero_lt_one (Set.subset_univ _) hpd
        hcont.continuousOn
      rw [Metric.tendsto_nhdsWithin_nhds] at hlim ⊢
      intro ε hε
      obtain ⟨δ, hδ, hball_δ⟩ := hlim ε hε
      refine ⟨min δ 1, lt_min hδ zero_lt_one, fun s hs hdist ↦ ?_⟩
      have hs_pos : 0 < s := Set.mem_Ioi.mp hs
      have hs_lt : s < min δ 1 := by simpa [Real.dist_eq, abs_of_pos hs_pos] using hdist
      have hs_mem : s ∈ Set.Icc (0 : ℝ) 1 := ⟨hs_pos.le, (hs_lt.trans_le (min_le_right _ _)).le⟩
      have hd : dist s 0 < δ := by
        rw [Real.dist_eq, sub_zero, abs_of_pos hs_pos]
        exact hs_lt.trans_le (min_le_left _ _)
      simpa [U, hs_pos.le] using hball_δ hs_mem hd
    obtain ⟨α₂, hα₂, hα₂_ge⟩ := exists_isClassKInf_ge hU_nn hU_mono hU_zero
    have hcobound_norm : ∀ B : ℝ, ∃ R : ℝ, 0 ≤ R ∧ ∀ x : E, R ≤ ‖x‖ → B ≤ f x := fun B ↦ by
      obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : E)).mp
        (Bornology.isBounded_compl_iff.mpr (hcoercive.eventually_ge_atTop B))
      refine ⟨max R 0 + 1, by positivity, fun x hx ↦ ?_⟩
      by_contra hlt
      have hx_mem : x ∈ Metric.closedBall (0 : E) R := hR (by simpa using not_le.mp hlt)
      rw [Metric.mem_closedBall, dist_zero_right] at hx_mem
      linarith [le_max_left R 0]
    let L : ℝ → ℝ := fun s ↦ if s ≤ 0 then 0 else sInf (f '' {x : E | s ≤ ‖x‖})
    have hL0 : L 0 = 0 := by simp [L]
    have hL_bdd : ∀ s : ℝ, BddBelow (f '' {x : E | s ≤ ‖x‖}) := fun _ ↦ ⟨0, fun _ hy ↦ by
      obtain ⟨x, _, rfl⟩ := hy
      exact hpd.nonneg trivial⟩
    have hL_ne : ∀ {s : ℝ}, 0 ≤ s → (f '' {x : E | s ≤ ‖x‖}).Nonempty := fun {s} hs ↦ by
      obtain ⟨xs, hxs⟩ := exists_norm_eq (E := E) hs
      exact ⟨f xs, xs, hxs.symm.le, rfl⟩
    have hL_pos : ∀ s, 0 < s → 0 < L s := fun s hs ↦ by
      simp only [L, not_le.mpr hs, ↓reduceIte]
      obtain ⟨xs, hxs⟩ := exists_norm_eq (E := E) hs.le
      obtain ⟨R₀, _, hR₀⟩ := hcobound_norm (f xs)
      let R : ℝ := max R₀ s
      have hsR : s ≤ R := le_max_right R₀ s
      have hshell_ne : {x : E | s ≤ ‖x‖ ∧ ‖x‖ ≤ R}.Nonempty :=
        ⟨xs, hxs.symm.le, hxs.le.trans hsR⟩
      obtain ⟨xmin, hxmin, hmin⟩ := (isCompact_shell R s).exists_isMinOn hshell_ne
        hcont.continuousOn
      have hxmin_ne : xmin ≠ 0 := by
        intro h0
        simp only [Set.mem_ofPred_eq, h0, norm_zero] at hxmin
        linarith [hs, hxmin.1]
      have hfmin_pos : 0 < f xmin := hpd.pos_of_ne_zero trivial hxmin_ne
      have hfmin_le_xs : f xmin ≤ f xs := hmin ⟨hxs.symm.le, hxs.le.trans hsR⟩
      refine lt_of_lt_of_le hfmin_pos (le_csInf (hL_ne hs.le) fun _ hy ↦ ?_)
      obtain ⟨y, hy_norm, rfl⟩ := hy
      rcases le_or_gt ‖y‖ R with hyR | hyR
      · exact hmin ⟨hy_norm, hyR⟩
      · exact hfmin_le_xs.trans (hR₀ y ((le_max_left R₀ s).trans hyR.le))
    have hL_mono : MonotoneOn L (Set.Ici 0) := fun s₁ hs₁ s₂ hs₂ hle ↦ by
      change 0 ≤ s₁ at hs₁
      change 0 ≤ s₂ at hs₂
      rcases eq_or_lt_of_le hs₁ with rfl | hs₁_pos
      · rw [hL0]
        rcases eq_or_lt_of_le hs₂ with rfl | hs₂_pos
        · exact hL0.symm.le
        · exact (hL_pos s₂ hs₂_pos).le
      · have hs₂_pos : 0 < s₂ := hs₁_pos.trans_le hle
        simp only [L, not_le.mpr hs₁_pos, not_le.mpr hs₂_pos, ↓reduceIte]
        exact csInf_le_csInf (hL_bdd s₁) (hL_ne hs₂_pos.le)
          (Set.image_mono fun _ hx ↦ hle.trans hx)
    have hL_top : Filter.Tendsto L Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop_atTop.mpr fun B ↦ by
        obtain ⟨R, hR_nn, hR⟩ := hcobound_norm B
        refine ⟨R + 1, fun s hs ↦ ?_⟩
        have hs_pos : 0 < s := by linarith
        simp only [L, not_le.mpr hs_pos, ↓reduceIte]
        refine le_csInf (hL_ne hs_pos.le) fun _ hy ↦ ?_
        obtain ⟨x, hx_norm, rfl⟩ := hy
        have hxs : s ≤ ‖x‖ := hx_norm
        exact hR x (by linarith)
    obtain ⟨α₁, hα₁_K, hα₁_le, hα₁_inf⟩ := exists_smoothed_lower_classK hL0 hL_pos hL_mono
    refine ⟨α₁, α₂, hα₁_inf hL_top, hα₂, fun x ↦ ⟨?_, ?_⟩⟩
    · rcases eq_or_lt_of_le (norm_nonneg x) with h0 | hpos
      · rw [← h0, hα₁_K.map_zero]
        exact hpd.nonneg trivial
      · calc α₁ ‖x‖ ≤ L ‖x‖ := hα₁_le ‖x‖ hpos.le
          _ = sInf (f '' {y : E | ‖x‖ ≤ ‖y‖}) := by simp [L, not_le.mpr hpos]
          _ ≤ f x := csInf_le (hL_bdd ‖x‖) ⟨x, show ‖x‖ ≤ ‖x‖ from le_rfl, rfl⟩
    · calc f x ≤ posDefUpperEnvelope f ‖x‖ :=
            (posDefEnvelope_sandwich (r := ‖x‖) hcont.continuousOn
              (by simp [Metric.mem_closedBall, dist_zero_right])).2
        _ = U ‖x‖ := by simp [U, norm_nonneg x]
        _ ≤ α₂ ‖x‖ := hα₂_ge ‖x‖ (norm_nonneg x)

end PosDefAndEnvelopes

/-! ### Section 4: Planar plateau sharpness witness on `EuclideanSpace ℝ (Fin 2)` -/

section PlanarPlateauWitness

/-- **Plateau sharpness witness on `EuclideanSpace ℝ (Fin 2)`**: the radial plateau function
`f x = min ‖x‖ 1 + max (‖x‖ - 2) 0` is positive definite on `Set.univ`, continuous, and
radially unbounded, yet its raw Khalil envelopes `posDefLowerEnvelope f 3` and
`posDefUpperEnvelope f` are constant equal to `1` on `[1, 2]` (hence fail `StrictMonoOn`),
whereas `exists_isClassKInf_sandwich_of_isPosDefOn_univ` supplies strictly increasing
`ODE.IsClassKInf` sandwich bounds. -/
theorem exists_posDefEnvelope_not_strictMonoOn_fin2 :
    ∃ f : EuclideanSpace ℝ (Fin 2) → ℝ,
      IsPosDefOn Set.univ f ∧ Continuous f ∧
        Filter.Tendsto f (Bornology.cobounded (EuclideanSpace ℝ (Fin 2))) Filter.atTop ∧
        ¬ StrictMonoOn (posDefLowerEnvelope f 3) (Set.Ico 0 3) ∧
        ¬ StrictMonoOn (posDefUpperEnvelope f) (Set.Ici 0) ∧
        ∃ α₁ α₂ : ℝ → ℝ, ODE.IsClassKInf α₁ ∧ ODE.IsClassKInf α₂ ∧
          ∀ x : EuclideanSpace ℝ (Fin 2), α₁ ‖x‖ ≤ f x ∧ f x ≤ α₂ ‖x‖ := by
  let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ min ‖x‖ 1 + max (‖x‖ - 2) 0
  have hf_cont : Continuous f :=
    (continuous_norm.min continuous_const).add
      ((continuous_norm.sub continuous_const).max continuous_const)
  have hf_pd : IsPosDefOn Set.univ f := by
    refine ⟨trivial, fun x _ ↦ add_nonneg (le_min (norm_nonneg x) zero_le_one)
      (le_max_right _ _), fun x _ ↦ ⟨fun h0 ↦ ?_, fun hx0 ↦ ?_⟩⟩
    · by_contra hx_ne
      have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx_ne
      have hmin_pos : 0 < min ‖x‖ 1 := lt_min hx_pos zero_lt_one
      have hmax_nn : 0 ≤ max (‖x‖ - 2) 0 := le_max_right _ _
      linarith
    · rw [hx0]
      simp [f]
  have hf_coercive :
      Filter.Tendsto f (Bornology.cobounded (EuclideanSpace ℝ (Fin 2))) Filter.atTop := by
    rw [Filter.tendsto_atTop]
    intro B
    have hset : {x : EuclideanSpace ℝ (Fin 2) | max (B + 1) 2 < ‖x‖} ∈
        Bornology.cobounded (EuclideanSpace ℝ (Fin 2)) :=
      Bornology.isBounded_compl_iff.mp
        ((Metric.isBounded_closedBall (x := (0 : EuclideanSpace ℝ (Fin 2)))
          (r := max (B + 1) 2)).subset fun x hx ↦ by
            rw [Metric.mem_closedBall, dist_zero_right]
            exact not_lt.mp hx)
    filter_upwards [hset] with x hx
    have hx2 : 2 ≤ ‖x‖ := (le_max_right (B + 1) 2).trans hx.le
    have hxB : B + 1 ≤ ‖x‖ := (le_max_left (B + 1) 2).trans hx.le
    have hfx : f x = ‖x‖ - 1 := by
      simp only [f, min_eq_right (by linarith : (1 : ℝ) ≤ ‖x‖),
        max_eq_left (by linarith : (0 : ℝ) ≤ ‖x‖ - 2)]
      ring
    linarith
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  have hlow_eq : ∀ {s : ℝ}, 1 ≤ s → s ≤ 2 → posDefLowerEnvelope f 3 s = 1 := fun {s} hs1 hs2 ↦ by
    rw [posDefLowerEnvelope_apply]
    let xs : EuclideanSpace ℝ (Fin 2) := s • e₀
    have hxs_norm : ‖xs‖ = s := by
      rw [norm_smul, Real.norm_of_nonneg (by linarith), he₀_norm, mul_one]
    have hxs_mem : xs ∈ {x : EuclideanSpace ℝ (Fin 2) | s ≤ ‖x‖ ∧ ‖x‖ ≤ 3} :=
      ⟨hxs_norm.symm.le, hxs_norm.le.trans (by linarith)⟩
    have hfxs : f xs = 1 := by
      simp only [f, hxs_norm, min_eq_right hs1, max_eq_right (by linarith : s - 2 ≤ 0), add_zero]
    refine le_antisymm ?_ ?_
    · rw [← hfxs]
      exact csInf_le ⟨0, fun _ hy ↦ by obtain ⟨x, _, rfl⟩ := hy; exact hf_pd.nonneg trivial⟩
        ⟨xs, hxs_mem, rfl⟩
    · refine le_csInf ⟨f xs, xs, hxs_mem, rfl⟩ fun _ hy ↦ ?_
      obtain ⟨x, hx, rfl⟩ := hy
      have h1 : 1 ≤ min ‖x‖ 1 := le_min (hs1.trans hx.1) le_rfl
      have h2 : 0 ≤ max (‖x‖ - 2) 0 := le_max_right _ _
      dsimp [f]
      linarith
  have hupp_eq : ∀ {s : ℝ}, 1 ≤ s → s ≤ 2 → posDefUpperEnvelope f s = 1 := fun {s} hs1 hs2 ↦ by
    rw [posDefUpperEnvelope_apply]
    have he₀_mem : e₀ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) s := by
      rw [Metric.mem_closedBall, dist_zero_right, he₀_norm]
      exact hs1
    have hfe₀ : f e₀ = 1 := by
      simp only [f, he₀_norm, min_self, max_eq_right (by norm_num : (1 : ℝ) - 2 ≤ 0), add_zero]
    have hupp_le : posDefUpperEnvelope f s ≤ 1 := by
      rw [posDefUpperEnvelope_apply]
      refine csSup_le ⟨f e₀, e₀, he₀_mem, rfl⟩ fun _ hy ↦ ?_
      obtain ⟨x, hx, rfl⟩ := hy
      rw [Metric.mem_closedBall, dist_zero_right] at hx
      have h1 : min ‖x‖ 1 ≤ 1 := min_le_right _ _
      have h2 : max (‖x‖ - 2) 0 = 0 := max_eq_right (by linarith)
      dsimp [f]
      linarith
    exact le_antisymm hupp_le (hfe₀ ▸ le_csSup ⟨1, fun _ hy ↦ by
      obtain ⟨x, hx, rfl⟩ := hy
      rw [Metric.mem_closedBall, dist_zero_right] at hx
      have h1 : min ‖x‖ 1 ≤ 1 := min_le_right _ _
      have h2 : max (‖x‖ - 2) 0 = 0 := max_eq_right (by linarith)
      dsimp [f]
      linarith⟩ ⟨e₀, he₀_mem, rfl⟩)
  have hnot_low : ¬ StrictMonoOn (posDefLowerEnvelope f 3) (Set.Ico 0 3) := fun hsm ↦ by
    have hlt := hsm ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
      (by norm_num : (1 : ℝ) < 2)
    rw [hlow_eq le_rfl (by norm_num), hlow_eq (by norm_num) le_rfl] at hlt
    exact lt_irrefl 1 hlt
  have hnot_upp : ¬ StrictMonoOn (posDefUpperEnvelope f) (Set.Ici 0) := fun hsm ↦ by
    have hlt := hsm (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : (0 : ℝ) ≤ 2)
      (by norm_num : (1 : ℝ) < 2)
    rw [hupp_eq le_rfl (by norm_num), hupp_eq (by norm_num) le_rfl] at hlt
    exact lt_irrefl 1 hlt
  exact ⟨f, hf_pd, hf_cont, hf_coercive, hnot_low, hnot_upp,
    exists_isClassKInf_sandwich_of_isPosDefOn_univ hf_pd hf_cont hf_coercive⟩

end PlanarPlateauWitness

end Dynamics

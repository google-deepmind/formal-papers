module

public import PaperLib.Analysis.ODE.CompactExit
public import PaperLib.Analysis.Real.DiniDeriv

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Analysis.ODE.Gronwall

/-!
# Comparison Functions, Lyapunov Stability, and Vector Control Barrier Functions

Reusable control-theoretic comparison, Lyapunov stability, and vector control barrier function
(VCBF) theory for autonomous ODEs $\dot{x} = v(x)$ on real normed spaces, built on
`ODE.IsGlobalForwardODESol`, `TauCeti.le_mul_exp_of_hasDerivWithinAt_le_neg_mul`,
`ODE.le_affine_exp_of_hasDerivWithinAt_le_nonneg`, `ODE.quadraticLyapunov_exp_decay`, and
`Real.lowerRightDini` / `Real.antitoneOn_of_lowerRightDini_nonpos_off_countable`:

1. **Class $\mathcal{K}$, $\mathcal{K}_\infty$, and $\mathcal{KL}$ comparison functions**:
   `ODE.IsClassK`, `ODE.IsClassKInf`, `ODE.IsClassKL` with `_def`/`_iff` APIs, closure laws,
   canonical linear/power/exponential families, and separation witnesses.
2. **Forward invariance, point stability, and closed-set stability**:
   `ODE.IsForwardInvariantOn`, `ODE.IsForwardInvariant`, `ODE.IsLyapunovStableOn`,
   `ODE.IsAsympStableOn`, `ODE.IsExpStableOn`, `ODE.IsSetLyapunovStableOn`,
   `ODE.IsSetAsympStableOn`, `ODE.IsSetExpStableOn`, singleton bridges, forward-invariance
   consequences, and Dini / strict / quadratic Lyapunov stability theorems.
3. **Vector Control Barrier Functions (VCBFs), exponential decay, set stability, and ISSf**:
   `ODE.controlAffineField`, `ODE.barrierSafeSet`, `ODE.barrierThickening`, `ODE.barrierViolation`,
   `ODE.cbfInputSet`, `ODE.IsVectorControlBarrier`, exponential barrier decay, forward invariance,
   set stability via local Hoffman metric regularity and compact/proper-bounded sublevels, and
   Input-to-State Safety (ISSf).
4. **Concrete `EuclideanSpace ℝ (Fin 2)` active and sharpness witnesses**:
   actuated planar VCBF invariance/stability/ISSf witness, sharpness of `0 < α` for attraction,
   and sharpness of `D / α ≤ ε` for ISSf thickening invariance.

## References

* Dominic Liao-McPherson, Terrence Skibik, Torbjørn Cunis, Ilya Kolmanovsky, Marco M. Nicotra,
  *A Feasibility Governor for Enlarging the Region of Attraction of Linear Model Predictive
  Controllers*, arXiv:2011.01924 (2020) (source licensed under CC BY 4.0).
-/

public section

open Filter Metric Set Topology

namespace ODE

private lemma tendsto_mul_exp_neg_atTop (a : ℝ) {c : ℝ} (hc : 0 < c) :
    Tendsto (fun t : ℝ ↦ a * Real.exp (-c * t)) atTop (𝓝 0) := by
  have hneg : Tendsto (fun t : ℝ ↦ -c * t) atTop atBot :=
    Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hc) tendsto_id
  simpa only [Function.comp_def, mul_zero] using (Real.tendsto_exp_atBot.comp hneg).const_mul a

/-! ## 1. Class $\mathcal{K}$, $\mathcal{K}_\infty$, and $\mathcal{KL}$ Comparison Functions -/

section ComparisonFunctions

/-- Class $\mathcal{K}$: continuous on `[0, ∞)`, vanishing at `0`, strictly increasing on
`[0, ∞)`. -/
@[expose] def IsClassK (γ : ℝ → ℝ) : Prop :=
  ContinuousOn γ (Ici 0) ∧ γ 0 = 0 ∧ StrictMonoOn γ (Ici 0)

theorem isClassK_def (γ : ℝ → ℝ) :
    IsClassK γ = (ContinuousOn γ (Ici 0) ∧ γ 0 = 0 ∧ StrictMonoOn γ (Ici 0)) := rfl

@[simp, grind =] theorem isClassK_iff {γ : ℝ → ℝ} :
    IsClassK γ ↔ ContinuousOn γ (Ici 0) ∧ γ 0 = 0 ∧ StrictMonoOn γ (Ici 0) := Iff.rfl

/-- Class $\mathcal{K}_\infty$: class $\mathcal{K}$ and diverging to `+∞`. -/
@[expose] def IsClassKInf (γ : ℝ → ℝ) : Prop := IsClassK γ ∧ Tendsto γ atTop atTop

theorem isClassKInf_def (γ : ℝ → ℝ) : IsClassKInf γ = (IsClassK γ ∧ Tendsto γ atTop atTop) := rfl

@[simp, grind =] theorem isClassKInf_iff {γ : ℝ → ℝ} :
    IsClassKInf γ ↔
      (ContinuousOn γ (Ici 0) ∧ γ 0 = 0 ∧ StrictMonoOn γ (Ici 0)) ∧ Tendsto γ atTop atTop := Iff.rfl

/-- Class $\mathcal{KL}$: class $\mathcal{K}$ in `r` for each `0 ≤ t`, and antitone tending to `0`
as `t → +∞` for each `0 ≤ r`. -/
@[expose] def IsClassKL (β : ℝ → ℝ → ℝ) : Prop :=
  (∀ t, 0 ≤ t → IsClassK (fun r ↦ β r t)) ∧
    (∀ r, 0 ≤ r → AntitoneOn (fun t ↦ β r t) (Ici 0) ∧ Tendsto (fun t ↦ β r t) atTop (𝓝 0))

theorem isClassKL_def (β : ℝ → ℝ → ℝ) :
    IsClassKL β = ((∀ t, 0 ≤ t → IsClassK (fun r ↦ β r t)) ∧
      (∀ r, 0 ≤ r → AntitoneOn (fun t ↦ β r t) (Ici 0) ∧ Tendsto (fun t ↦ β r t) atTop (𝓝 0))) :=
  rfl

@[simp, grind =] theorem isClassKL_iff {β : ℝ → ℝ → ℝ} :
    IsClassKL β ↔
      (∀ t, 0 ≤ t → ContinuousOn (fun r ↦ β r t) (Ici 0) ∧ β 0 t = 0 ∧
        StrictMonoOn (fun r ↦ β r t) (Ici 0)) ∧
      (∀ r, 0 ≤ r → AntitoneOn (fun t ↦ β r t) (Ici 0) ∧ Tendsto (fun t ↦ β r t) atTop (𝓝 0)) :=
  Iff.rfl

namespace IsClassK
variable {γ γ₁ γ₂ : ℝ → ℝ}
theorem continuousOn (h : IsClassK γ) : ContinuousOn γ (Ici 0) := h.1

theorem map_zero (h : IsClassK γ) : γ 0 = 0 := h.2.1

theorem strictMonoOn (h : IsClassK γ) : StrictMonoOn γ (Ici 0) := h.2.2

theorem monotoneOn (h : IsClassK γ) : MonotoneOn γ (Ici 0) := h.strictMonoOn.monotoneOn

theorem nonneg (h : IsClassK γ) {r : ℝ} (hr : 0 ≤ r) : 0 ≤ γ r :=
  h.map_zero ▸ h.monotoneOn le_rfl hr hr

theorem pos (h : IsClassK γ) {r : ℝ} (hr : 0 < r) : 0 < γ r :=
  h.map_zero ▸ h.strictMonoOn le_rfl hr.le hr

theorem lt_of_apply_lt (h : IsClassK γ) {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂)
    (hlt : γ r₁ < γ r₂) : r₁ < r₂ :=
  by_contra fun hle ↦ not_le_of_gt hlt (h.monotoneOn hr₂ hr₁ (not_lt.mp hle))

theorem le_of_apply_le (h : IsClassK γ) {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂)
    (hle : γ r₁ ≤ γ r₂) : r₁ ≤ r₂ :=
  by_contra fun hlt ↦ not_lt_of_ge hle (h.strictMonoOn hr₂ hr₁ (not_le.mp hlt))

/-- Every class-$\mathcal{K}$ function is arbitrarily small on a right neighborhood of `0`. -/
theorem exists_pos_forall_lt (h : IsClassK γ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > (0 : ℝ), ∀ r ∈ Ico (0 : ℝ) δ, γ r < ε := by
  have ht : Tendsto γ (𝓝[Ici 0] 0) (𝓝 0) := by
    simpa only [h.map_zero] using (h.continuousOn 0 le_rfl).tendsto
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.mp (ht (Iio_mem_nhds hε))
  refine ⟨δ, hδ, fun r hr ↦ hball ⟨?_, hr.1⟩⟩
  rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hr.1]; exact hr.2

/-- Class $\mathcal{K}$ is closed under composition. -/
theorem comp (h₁ : IsClassK γ₁) (h₂ : IsClassK γ₂) : IsClassK (γ₁ ∘ γ₂) :=
  ⟨h₁.continuousOn.comp h₂.continuousOn fun _ hr ↦ h₂.nonneg hr,
    by simp [h₂.map_zero, h₁.map_zero],
    fun _ ha _ hb hab ↦ h₁.strictMonoOn (h₂.nonneg ha) (h₂.nonneg hb) (h₂.strictMonoOn ha hb hab)⟩

/-- Class $\mathcal{K}$ is closed under positive scalar multiplication. -/
theorem const_mul (h : IsClassK γ) {c : ℝ} (hc : 0 < c) : IsClassK (fun r ↦ c * γ r) :=
  ⟨continuousOn_const.mul h.continuousOn, by simp [h.map_zero],
    fun _ ha _ hb hab ↦ mul_lt_mul_of_pos_left (h.strictMonoOn ha hb hab) hc⟩

/-- Class $\mathcal{K}$ is closed under pointwise addition. -/
theorem add (h₁ : IsClassK γ₁) (h₂ : IsClassK γ₂) : IsClassK (fun r ↦ γ₁ r + γ₂ r) :=
  ⟨h₁.continuousOn.add h₂.continuousOn, by simp [h₁.map_zero, h₂.map_zero],
    fun _ ha _ hb hab ↦ add_lt_add (h₁.strictMonoOn ha hb hab) (h₂.strictMonoOn ha hb hab)⟩
end IsClassK

/-- The identity belongs to class $\mathcal{K}$. -/
theorem isClassK_id : IsClassK (id : ℝ → ℝ) := ⟨continuousOn_id, rfl, fun _ _ _ _ hab ↦ hab⟩

/-- Positive linear gains `r ↦ c * r` (`0 < c`) belong to class $\mathcal{K}$. -/
theorem isClassK_mul_left {c : ℝ} (hc : 0 < c) : IsClassK (fun r ↦ c * r) :=
  isClassK_id.const_mul hc

/-- Positive powers `r ↦ r ^ n` (`n ≠ 0`) belong to class $\mathcal{K}$. -/
theorem isClassK_pow {n : ℕ} (hn : n ≠ 0) : IsClassK (fun r : ℝ ↦ r ^ n) :=
  ⟨continuousOn_id.pow n, zero_pow hn, fun _ ha _ _ hab ↦ pow_lt_pow_left₀ hab ha hn⟩

namespace IsClassKInf
variable {γ γ₁ γ₂ : ℝ → ℝ}
theorem isClassK (h : IsClassKInf γ) : IsClassK γ := h.1

theorem tendsto_atTop (h : IsClassKInf γ) : Tendsto γ atTop atTop := h.2

/-- Class $\mathcal{K}_\infty$ is closed under composition. -/
theorem comp (h₁ : IsClassKInf γ₁) (h₂ : IsClassKInf γ₂) : IsClassKInf (γ₁ ∘ γ₂) :=
  ⟨h₁.isClassK.comp h₂.isClassK, h₁.tendsto_atTop.comp h₂.tendsto_atTop⟩

/-- Class $\mathcal{K}_\infty$ is closed under positive scalar multiplication. -/
theorem const_mul (h : IsClassKInf γ) {c : ℝ} (hc : 0 < c) : IsClassKInf (fun r ↦ c * γ r) :=
  ⟨h.isClassK.const_mul hc, Tendsto.const_mul_atTop hc h.tendsto_atTop⟩

/-- Class $\mathcal{K}_\infty$ is closed under pointwise addition. -/
theorem add (h₁ : IsClassKInf γ₁) (h₂ : IsClassKInf γ₂) : IsClassKInf (fun r ↦ γ₁ r + γ₂ r) :=
  ⟨h₁.isClassK.add h₂.isClassK, Filter.tendsto_atTop.mpr fun b ↦ by
    filter_upwards [h₁.tendsto_atTop.eventually_ge_atTop b,
      h₂.tendsto_atTop.eventually_ge_atTop 0] with r h1 h2; linarith⟩
end IsClassKInf

/-- The identity belongs to class $\mathcal{K}_\infty$. -/
theorem isClassKInf_id : IsClassKInf (id : ℝ → ℝ) := ⟨isClassK_id, tendsto_id⟩

/-- Positive linear gains `r ↦ c * r` (`0 < c`) belong to class $\mathcal{K}_\infty$. -/
theorem isClassKInf_mul_left {c : ℝ} (hc : 0 < c) : IsClassKInf (fun r ↦ c * r) :=
  isClassKInf_id.const_mul hc

/-- Positive powers `r ↦ r ^ n` (`n ≠ 0`) belong to class $\mathcal{K}_\infty$. -/
theorem isClassKInf_pow {n : ℕ} (hn : n ≠ 0) : IsClassKInf (fun r : ℝ ↦ r ^ n) :=
  ⟨isClassK_pow hn, tendsto_pow_atTop hn⟩

namespace IsClassKL
variable {β : ℝ → ℝ → ℝ}
theorem isClassK_left (h : IsClassKL β) {t : ℝ} (ht : 0 ≤ t) : IsClassK (fun r ↦ β r t) := h.1 t ht

theorem antitoneOn_right (h : IsClassKL β) {r : ℝ} (hr : 0 ≤ r) :
    AntitoneOn (fun t ↦ β r t) (Ici 0) := (h.2 r hr).1

theorem tendsto_right (h : IsClassKL β) {r : ℝ} (hr : 0 ≤ r) :
    Tendsto (fun t ↦ β r t) atTop (𝓝 0) := (h.2 r hr).2

theorem map_zero_left (h : IsClassKL β) {t : ℝ} (ht : 0 ≤ t) : β 0 t = 0 :=
  (h.isClassK_left ht).map_zero

theorem nonneg (h : IsClassKL β) {r t : ℝ} (hr : 0 ≤ r) (ht : 0 ≤ t) : 0 ≤ β r t :=
  (h.isClassK_left ht).nonneg hr

/-- Class $\mathcal{KL}$ is closed under positive scalar multiplication. -/
theorem const_mul (h : IsClassKL β) {c : ℝ} (hc : 0 < c) : IsClassKL (fun r t ↦ c * β r t) :=
  ⟨fun _ ht ↦ (h.isClassK_left ht).const_mul hc,
    fun _ hr ↦ ⟨fun _ ha _ hb hab ↦ mul_le_mul_of_nonneg_left (h.antitoneOn_right hr ha hb hab)
      hc.le, by simpa only [mul_zero] using (h.tendsto_right hr).const_mul c⟩⟩

/-- Precomposition in the spatial argument by class $\mathcal{K}$ preserves class $\mathcal{KL}$. -/
theorem comp_left (h : IsClassKL β) {γ : ℝ → ℝ} (hγ : IsClassK γ) :
    IsClassKL (fun r t ↦ β (γ r) t) :=
  ⟨fun _ ht ↦ (h.isClassK_left ht).comp hγ,
    fun _ hr ↦ ⟨h.antitoneOn_right (hγ.nonneg hr), h.tendsto_right (hγ.nonneg hr)⟩⟩

/-- Postcomposition by class $\mathcal{K}$ preserves class $\mathcal{KL}$. -/
theorem comp_outer {γ : ℝ → ℝ} (hγ : IsClassK γ) (h : IsClassKL β) :
    IsClassKL (fun r t ↦ γ (β r t)) := by
  refine ⟨fun _ ht ↦ hγ.comp (h.isClassK_left ht), fun r hr ↦ ⟨fun _ ht₁ _ ht₂ hle ↦
    hγ.monotoneOn (h.nonneg hr ht₂) (h.nonneg hr ht₁) (h.antitoneOn_right hr ht₁ ht₂ hle), ?_⟩⟩
  have hlim : Tendsto (fun t ↦ β r t) atTop (𝓝[Ici 0] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (h.tendsto_right hr)
      (by filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht; exact h.nonneg hr ht)
  simpa only [Function.comp_def, hγ.map_zero] using (hγ.continuousOn 0 le_rfl).tendsto.comp hlim
end IsClassKL

/-- Exponentially damped linear gains `(r, t) ↦ C * r * exp (-c * t)` (`0 < C`, `0 < c`) belong to
class $\mathcal{KL}$. -/
theorem isClassKL_mul_exp {C c : ℝ} (hC : 0 < C) (hc : 0 < c) :
    IsClassKL (fun r t ↦ C * r * Real.exp (-c * t)) := by
  refine ⟨fun t _ ↦ ?_, fun r hr ↦ ⟨fun _ _ _ _ hle ↦
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) (mul_nonneg hC.le hr),
    tendsto_mul_exp_neg_atTop (C * r) hc⟩⟩
  convert isClassK_mul_left (mul_pos hC (Real.exp_pos (-c * t))) using 1; ext r; ring

end ComparisonFunctions

/-! ## 2. Forward Invariance, Lyapunov Stability, and Set Asymptotic Stability -/

section InvarianceAndStability

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Domain-relative forward invariance of `S` for $\dot{x} = v(x)$ on `X`. -/
@[expose] def IsForwardInvariantOn (v : E → E) (X S : Set E) : Prop :=
  ∀ x₀ ∈ S, ∀ x : ℝ → E, IsGlobalForwardODESol v X x₀ x → ∀ t, 0 ≤ t → x t ∈ S

/-- Global forward invariance of `S` for $\dot{x} = v(x)$ on `Set.univ`. -/
@[expose] def IsForwardInvariant (v : E → E) (S : Set E) : Prop := IsForwardInvariantOn v univ S

/-- Point Lyapunov stability on `X` at `xStar`. -/
@[expose] def IsLyapunovStableOn (v : E → E) (X : Set E) (xStar : E) : Prop :=
  ∀ ε, 0 < ε → ∃ δ > (0 : ℝ), ∀ x₀ ∈ X, dist x₀ xStar < δ →
    ∀ x : ℝ → E, IsGlobalForwardODESol v X x₀ x → ∀ t, 0 ≤ t → dist (x t) xStar < ε

/-- Point asymptotic stability on `X` at `xStar`. -/
@[expose] def IsAsympStableOn (v : E → E) (X : Set E) (xStar : E) : Prop :=
  IsLyapunovStableOn v X xStar ∧
    ∃ δ₀ > (0 : ℝ), ∀ x₀ ∈ X, dist x₀ xStar < δ₀ →
      ∀ x : ℝ → E, IsGlobalForwardODESol v X x₀ x → Tendsto x atTop (𝓝 xStar)

/-- Point exponential stability on `X` at `xStar`. -/
@[expose] def IsExpStableOn (v : E → E) (X : Set E) (xStar : E) : Prop :=
  ∃ δ₀ > (0 : ℝ), ∃ C > (0 : ℝ), ∃ c > (0 : ℝ), ∀ x₀ ∈ X, dist x₀ xStar < δ₀ →
    ∀ x : ℝ → E, IsGlobalForwardODESol v X x₀ x →
      ∀ t, 0 ≤ t → dist (x t) xStar ≤ C * dist x₀ xStar * Real.exp (-c * t)

/-- Set Lyapunov stability on `X` of `S` via `Metric.infDist`. -/
@[expose] def IsSetLyapunovStableOn (v : E → E) (X S : Set E) : Prop :=
  ∀ ε, 0 < ε → ∃ δ > (0 : ℝ), ∀ x₀ ∈ X, infDist x₀ S < δ →
    ∀ x : ℝ → E, IsGlobalForwardODESol v X x₀ x → ∀ t, 0 ≤ t → infDist (x t) S < ε

/-- Set asymptotic stability on `X` of `S` via `Metric.infDist`. -/
@[expose] def IsSetAsympStableOn (v : E → E) (X S : Set E) : Prop :=
  IsSetLyapunovStableOn v X S ∧
    ∃ δ₀ > (0 : ℝ), ∀ x₀ ∈ X, infDist x₀ S < δ₀ →
      ∀ x : ℝ → E, IsGlobalForwardODESol v X x₀ x → Tendsto (fun t ↦ infDist (x t) S) atTop (𝓝 0)

/-- Set exponential stability on `X` of `S` via `Metric.infDist`. -/
@[expose] def IsSetExpStableOn (v : E → E) (X S : Set E) : Prop :=
  ∃ δ₀ > (0 : ℝ), ∃ C > (0 : ℝ), ∃ c > (0 : ℝ), ∀ x₀ ∈ X, infDist x₀ S < δ₀ →
    ∀ x : ℝ → E, IsGlobalForwardODESol v X x₀ x →
      ∀ t, 0 ≤ t → infDist (x t) S ≤ C * infDist x₀ S * Real.exp (-c * t)

theorem isForwardInvariantOn_def (v : E → E) (X S : Set E) :
    IsForwardInvariantOn v X S =
      (∀ x₀ ∈ S, ∀ x : ℝ → E, IsGlobalForwardODESol v X x₀ x → ∀ t, 0 ≤ t → x t ∈ S) := rfl

theorem isForwardInvariant_def (v : E → E) (S : Set E) :
    IsForwardInvariant v S = IsForwardInvariantOn v univ S := rfl

theorem isLyapunovStableOn_def (v : E → E) (X : Set E) (xStar : E) :
    IsLyapunovStableOn v X xStar =
      (∀ ε, 0 < ε → ∃ δ > (0 : ℝ), ∀ x₀ ∈ X, dist x₀ xStar < δ →
        ∀ x : ℝ → E, IsGlobalForwardODESol v X x₀ x → ∀ t, 0 ≤ t → dist (x t) xStar < ε) := rfl

theorem isAsympStableOn_def (v : E → E) (X : Set E) (xStar : E) :
    IsAsympStableOn v X xStar = (IsLyapunovStableOn v X xStar ∧
      ∃ δ₀ > (0 : ℝ), ∀ x₀ ∈ X, dist x₀ xStar < δ₀ →
        ∀ x : ℝ → E, IsGlobalForwardODESol v X x₀ x → Tendsto x atTop (𝓝 xStar)) := rfl

theorem isExpStableOn_def (v : E → E) (X : Set E) (xStar : E) :
    IsExpStableOn v X xStar = (∃ δ₀ > (0 : ℝ), ∃ C > (0 : ℝ), ∃ c > (0 : ℝ),
      ∀ x₀ ∈ X, dist x₀ xStar < δ₀ → ∀ x : ℝ → E, IsGlobalForwardODESol v X x₀ x →
        ∀ t, 0 ≤ t → dist (x t) xStar ≤ C * dist x₀ xStar * Real.exp (-c * t)) := rfl

theorem isSetLyapunovStableOn_def (v : E → E) (X S : Set E) :
    IsSetLyapunovStableOn v X S =
      (∀ ε, 0 < ε → ∃ δ > (0 : ℝ), ∀ x₀ ∈ X, infDist x₀ S < δ →
        ∀ x : ℝ → E, IsGlobalForwardODESol v X x₀ x → ∀ t, 0 ≤ t → infDist (x t) S < ε) := rfl

theorem isSetAsympStableOn_def (v : E → E) (X S : Set E) :
    IsSetAsympStableOn v X S = (IsSetLyapunovStableOn v X S ∧
      ∃ δ₀ > (0 : ℝ), ∀ x₀ ∈ X, infDist x₀ S < δ₀ →
        ∀ x : ℝ → E, IsGlobalForwardODESol v X x₀ x →
          Tendsto (fun t ↦ infDist (x t) S) atTop (𝓝 0)) := rfl

theorem isSetExpStableOn_def (v : E → E) (X S : Set E) :
    IsSetExpStableOn v X S = (∃ δ₀ > (0 : ℝ), ∃ C > (0 : ℝ), ∃ c > (0 : ℝ),
      ∀ x₀ ∈ X, infDist x₀ S < δ₀ → ∀ x : ℝ → E, IsGlobalForwardODESol v X x₀ x →
        ∀ t, 0 ≤ t → infDist (x t) S ≤ C * infDist x₀ S * Real.exp (-c * t)) := rfl

section StabilityAPI
variable {v : E → E} {X S : Set E} {xStar : E}

@[grind =] theorem isForwardInvariantOn_iff : IsForwardInvariantOn v X S ↔
    ∀ x₀ ∈ S, ∀ x : ℝ → E, IsGlobalForwardODESol v X x₀ x → ∀ t, 0 ≤ t → x t ∈ S := Iff.rfl

@[grind =] theorem isForwardInvariant_iff : IsForwardInvariant v S ↔
    ∀ x₀ ∈ S, ∀ x : ℝ → E, IsGlobalForwardODESol v univ x₀ x → ∀ t, 0 ≤ t → x t ∈ S := Iff.rfl

@[grind =] theorem isLyapunovStableOn_iff : IsLyapunovStableOn v X xStar ↔
    ∀ ε, 0 < ε → ∃ δ > (0 : ℝ), ∀ x₀ ∈ X, dist x₀ xStar < δ →
      ∀ x : ℝ → E, IsGlobalForwardODESol v X x₀ x → ∀ t, 0 ≤ t → dist (x t) xStar < ε := Iff.rfl

@[grind =] theorem isAsympStableOn_iff : IsAsympStableOn v X xStar ↔
    IsLyapunovStableOn v X xStar ∧ ∃ δ₀ > (0 : ℝ), ∀ x₀ ∈ X, dist x₀ xStar < δ₀ →
      ∀ x : ℝ → E, IsGlobalForwardODESol v X x₀ x → Tendsto x atTop (𝓝 xStar) := Iff.rfl

@[grind =] theorem isExpStableOn_iff : IsExpStableOn v X xStar ↔
    ∃ δ₀ > (0 : ℝ), ∃ C > (0 : ℝ), ∃ c > (0 : ℝ), ∀ x₀ ∈ X, dist x₀ xStar < δ₀ →
      ∀ x : ℝ → E, IsGlobalForwardODESol v X x₀ x →
        ∀ t, 0 ≤ t → dist (x t) xStar ≤ C * dist x₀ xStar * Real.exp (-c * t) := Iff.rfl

@[grind =] theorem isSetLyapunovStableOn_iff : IsSetLyapunovStableOn v X S ↔
    ∀ ε, 0 < ε → ∃ δ > (0 : ℝ), ∀ x₀ ∈ X, infDist x₀ S < δ →
      ∀ x : ℝ → E, IsGlobalForwardODESol v X x₀ x → ∀ t, 0 ≤ t → infDist (x t) S < ε := Iff.rfl

@[grind =] theorem isSetAsympStableOn_iff : IsSetAsympStableOn v X S ↔
    IsSetLyapunovStableOn v X S ∧ ∃ δ₀ > (0 : ℝ), ∀ x₀ ∈ X, infDist x₀ S < δ₀ →
      ∀ x : ℝ → E, IsGlobalForwardODESol v X x₀ x →
        Tendsto (fun t ↦ infDist (x t) S) atTop (𝓝 0) := Iff.rfl

@[grind =] theorem isSetExpStableOn_iff : IsSetExpStableOn v X S ↔
    ∃ δ₀ > (0 : ℝ), ∃ C > (0 : ℝ), ∃ c > (0 : ℝ), ∀ x₀ ∈ X, infDist x₀ S < δ₀ →
      ∀ x : ℝ → E, IsGlobalForwardODESol v X x₀ x →
        ∀ t, 0 ≤ t → infDist (x t) S ≤ C * infDist x₀ S * Real.exp (-c * t) := Iff.rfl

/-- Domain restriction preserves `ODE.IsForwardInvariantOn`. -/
theorem IsForwardInvariantOn.mono_domain {X₁ X₂ : Set E}
    (h : IsForwardInvariantOn v X₂ S) (hX : X₁ ⊆ X₂) : IsForwardInvariantOn v X₁ S :=
  fun x₀ hx₀ x hx t ht ↦ h x₀ hx₀ x (hx.mono_domain hX) t ht

/-- Finite intersections of forward-invariant sets are forward invariant. -/
theorem isForwardInvariantOn_inter {S₁ S₂ : Set E}
    (h₁ : IsForwardInvariantOn v X S₁) (h₂ : IsForwardInvariantOn v X S₂) :
    IsForwardInvariantOn v X (S₁ ∩ S₂) :=
  fun x₀ hx₀ x hx t ht ↦ ⟨h₁ x₀ hx₀.1 x hx t ht, h₂ x₀ hx₀.2 x hx t ht⟩

/-- Arbitrary intersections of forward-invariant sets are forward invariant. -/
theorem isForwardInvariantOn_iInter {ι : Sort*} {S : ι → Set E}
    (h : ∀ i, IsForwardInvariantOn v X (S i)) : IsForwardInvariantOn v X (⋂ i, S i) :=
  fun x₀ hx₀ x hx t ht ↦ mem_iInter.mpr fun i ↦ h i x₀ (mem_iInter.mp hx₀ i) x hx t ht

/-- Set Lyapunov stability for `{xStar}` is equivalent to point Lyapunov stability. -/
theorem isSetLyapunovStableOn_singleton_iff :
    IsSetLyapunovStableOn v X {xStar} ↔ IsLyapunovStableOn v X xStar := by
  simp only [isSetLyapunovStableOn_iff, isLyapunovStableOn_iff, infDist_singleton]

/-- Set asymptotic stability for `{xStar}` is equivalent to point asymptotic stability. -/
theorem isSetAsympStableOn_singleton_iff :
    IsSetAsympStableOn v X {xStar} ↔ IsAsympStableOn v X xStar := by
  rw [isSetAsympStableOn_iff, isAsympStableOn_iff, isSetLyapunovStableOn_singleton_iff]
  simp_rw [infDist_singleton, ← tendsto_iff_dist_tendsto_zero]

/-- Set exponential stability for `{xStar}` is equivalent to point exponential stability. -/
theorem isSetExpStableOn_singleton_iff :
    IsSetExpStableOn v X {xStar} ↔ IsExpStableOn v X xStar := by
  simp only [isSetExpStableOn_iff, isExpStableOn_iff, infDist_singleton]

/-- Set Lyapunov stability of a nonempty closed set `S` implies forward invariance of `S` on `X`. -/
theorem IsSetLyapunovStableOn.isForwardInvariantOn (hstab : IsSetLyapunovStableOn v X S)
    (hS_closed : IsClosed S) (hS_ne : S.Nonempty) : IsForwardInvariantOn v X S := fun x₀ hx₀ x hx
    t ht ↦ (hS_closed.mem_iff_infDist_zero hS_ne).mpr <| le_antisymm
      (le_of_forall_pos_le_add fun ε hε ↦ by
        obtain ⟨δ, hδ, hbound⟩ := hstab ε hε
        linarith [hbound x₀ (hx.apply_zero ▸ hx.mem_domain le_rfl)
          (by rwa [infDist_zero_of_mem hx₀]) x hx t ht]) infDist_nonneg

/-- Set exponential stability implies set asymptotic stability. -/
theorem IsSetExpStableOn.isSetAsympStableOn (hexp : IsSetExpStableOn v X S) :
    IsSetAsympStableOn v X S := by
  obtain ⟨δ₀, hδ₀, C, hC, c, hc, hbound⟩ := hexp
  refine ⟨fun ε hε ↦ ⟨min δ₀ (ε / C), lt_min hδ₀ (div_pos hε hC),
    fun x₀ hx₀ hdist x hx t ht ↦ ?_⟩, δ₀, hδ₀, fun x₀ hx₀ hdist x hx ↦ ?_⟩
  · have hexp1 : Real.exp (-c * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    have h1 := hbound x₀ hx₀ (hdist.trans_le (min_le_left _ _)) x hx t ht
    have h2 : C * infDist x₀ S * Real.exp (-c * t) ≤ C * infDist x₀ S := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hexp1 (mul_nonneg hC.le infDist_nonneg)
    have h3 : C * infDist x₀ S < ε :=
      (mul_lt_mul_of_pos_left (hdist.trans_le (min_le_right _ _)) hC).trans_eq
        (mul_div_cancel₀ ε hC.ne')
    exact h1.trans_lt (h2.trans_lt h3)
  · exact squeeze_zero' (Eventually.of_forall fun _ ↦ infDist_nonneg)
      (by filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
          exact hbound x₀ hx₀ hdist x hx t ht)
      (tendsto_mul_exp_neg_atTop (C * infDist x₀ S) hc)

/-- Point exponential stability implies point asymptotic stability. -/
theorem IsExpStableOn.isAsympStableOn (hexp : IsExpStableOn v X xStar) :
    IsAsympStableOn v X xStar :=
  isSetAsympStableOn_singleton_iff.mp (isSetExpStableOn_singleton_iff.mpr hexp).isSetAsympStableOn

/-! ### Lyapunov and Dini Stability Criteria -/

private lemma exists_first_exit_of_continuousOn {φ : ℝ → ℝ} {T r : ℝ} (hT : 0 ≤ T)
    (hφ : ContinuousOn φ (Icc 0 T)) (h0 : φ 0 < r) (hT_ge : r ≤ φ T) :
    ∃ tstar ∈ Ioc 0 T, φ tstar = r ∧ ∀ s ∈ Ico 0 tstar, φ s < r := by
  let A : Set ℝ := {s ∈ Icc 0 T | r ≤ φ s}
  let tstar := sInf A
  have hmem : tstar ∈ A := (hφ.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici).csInf_mem
    ⟨T, ⟨hT, le_rfl⟩, hT_ge⟩ ⟨0, fun _ hs ↦ hs.1.1⟩
  have hpos : 0 < tstar := lt_of_le_of_ne hmem.1.1 fun h ↦ by linarith [h ▸ hmem.2]
  have hlt : ∀ s ∈ Ico 0 tstar, φ s < r := fun s hs ↦ by_contra fun hnot ↦
    not_le_of_gt hs.2 (csInf_le ⟨0, fun _ h ↦ h.1.1⟩
      ⟨⟨hs.1, hs.2.le.trans hmem.1.2⟩, not_lt.mp hnot⟩)
  have hle : φ tstar ≤ r := by
    have hne : (𝓝[Ico 0 tstar] tstar).NeBot := by rw [nhdsWithin_Ico_eq_nhdsLT hpos]; infer_instance
    exact le_of_tendsto
      ((hφ tstar hmem.1).mono fun s (hs : s ∈ Ico 0 tstar) ↦ ⟨hs.1, hs.2.le.trans hmem.1.2⟩)
      (eventually_nhdsWithin_of_forall fun s hs ↦ (hlt s hs).le)
  exact ⟨tstar, ⟨hpos, hmem.1.2⟩, le_antisymm hle hmem.2, hlt⟩

private lemma lowerRightDini_le_of_hasDerivWithinAt {f : ℝ → ℝ} {d t c : ℝ}
    (hd : HasDerivWithinAt f d (Ici t) t) (hle : d ≤ c) :
    Real.lowerRightDini f t ≤ (c : EReal) := by
  rw [(Real.hasDerivWithinAt_Ioi_iff_dini.mp (hd.mono Ioi_subset_Ici_self)).2]
  exact EReal.coe_le_coe_iff.mpr hle

/-- **Dini–Lyapunov set stability theorem**: continuous `V` sandwiched by class-$\mathcal{K}$
bounds `γ₁ ≤ V ≤ γ₂` on `{z ∈ X | infDist z S ≤ r₀}` with `Real.lowerRightDini (V ∘ x) t ≤ 0`
implies set Lyapunov stability of `S` on `X`. -/
theorem isSetLyapunovStableOn_of_dini_nonpos {V : E → ℝ} {γ₁ γ₂ : ℝ → ℝ} {r₀ : ℝ}
    (hr₀ : 0 < r₀) (hV : ContinuousOn V X) (hγ₁ : IsClassK γ₁) (hγ₂ : IsClassK γ₂)
    (hbounds : ∀ z ∈ X, infDist z S ≤ r₀ → γ₁ (infDist z S) ≤ V z ∧ V z ≤ γ₂ (infDist z S))
    (hdini : ∀ x₀ ∈ X, ∀ x : ℝ → E, IsGlobalForwardODESol v X x₀ x →
      ∀ t, 0 ≤ t → infDist (x t) S < r₀ → Real.lowerRightDini (V ∘ x) t ≤ 0) :
    IsSetLyapunovStableOn v X S := fun ε hε ↦ by
  let ε' : ℝ := min ε r₀
  have hε'_pos : 0 < ε' := lt_min hε hr₀
  have hε'_le_r₀ : ε' ≤ r₀ := min_le_right _ _
  obtain ⟨δ₁, hδ₁, hγ₂_lt⟩ := hγ₂.exists_pos_forall_lt (hγ₁.pos hε'_pos)
  refine ⟨min δ₁ ε', lt_min hδ₁ hε'_pos, fun x₀ hx₀ hdist x hx T hT ↦ ?_⟩
  suffices hlt : infDist (x T) S < ε' from hlt.trans_le (min_le_left _ _)
  by_contra hnot
  obtain ⟨tstar, htstar, htstar_eq, hbefore⟩ :=
    exists_first_exit_of_continuousOn (φ := fun s ↦ infDist (x s) S) hT
      ((Metric.continuous_infDist_pt S).comp_continuousOn
        (hx.continuousOn.mono Icc_subset_Ici_self))
      (by rw [hx.apply_zero]; exact hdist.trans_le (min_le_right _ _)) (not_lt.mp hnot)
  have hanti : AntitoneOn (V ∘ x) (Icc 0 tstar) :=
    Real.antitoneOn_of_lowerRightDini_nonpos_off_countable (convex_Icc 0 tstar)
      (hV.comp (hx.continuousOn.mono Icc_subset_Ici_self) fun _ hs ↦ hx.mem_domain hs.1)
      (countable_singleton tstar) fun s hs ↦ hdini x₀ hx₀ x hx s hs.1.1
        ((hbefore s ⟨hs.1.1, lt_of_le_of_ne hs.1.2 (by simpa using hs.2)⟩).trans_le hε'_le_r₀)
  have hV_le : V (x tstar) ≤ V x₀ := by
    simpa only [Function.comp_def, hx.apply_zero] using
      hanti ⟨le_rfl, htstar.1.le⟩ ⟨htstar.1.le, le_rfl⟩ htstar.1.le
  have hlow : γ₁ ε' ≤ V (x tstar) := by
    simpa only [htstar_eq] using
      (hbounds (x tstar) (hx.mem_domain htstar.1.le) (htstar_eq ▸ hε'_le_r₀)).1
  have hup : V x₀ < γ₁ ε' :=
    (hbounds x₀ hx₀ ((hdist.trans_le (min_le_right _ _)).le.trans hε'_le_r₀)).2.trans_lt
      (hγ₂_lt (infDist x₀ S) ⟨infDist_nonneg, hdist.trans_le (min_le_left _ _)⟩)
  linarith

/-- **Dini–Lyapunov point stability theorem**: specialization to an equilibrium `xStar`. -/
theorem isLyapunovStableOn_of_dini_nonpos {V : E → ℝ} {γ₁ γ₂ : ℝ → ℝ} {r₀ : ℝ}
    (hr₀ : 0 < r₀) (hV : ContinuousOn V X) (hγ₁ : IsClassK γ₁) (hγ₂ : IsClassK γ₂)
    (hbounds : ∀ z ∈ X, dist z xStar ≤ r₀ → γ₁ (dist z xStar) ≤ V z ∧ V z ≤ γ₂ (dist z xStar))
    (hdini : ∀ x₀ ∈ X, ∀ x : ℝ → E, IsGlobalForwardODESol v X x₀ x →
      ∀ t, 0 ≤ t → dist (x t) xStar < r₀ → Real.lowerRightDini (V ∘ x) t ≤ 0) :
    IsLyapunovStableOn v X xStar :=
  isSetLyapunovStableOn_singleton_iff.mp <|
    isSetLyapunovStableOn_of_dini_nonpos (S := {xStar}) hr₀ hV hγ₁ hγ₂
      (by simpa only [infDist_singleton] using hbounds)
      (by simpa only [infDist_singleton] using hdini)

/-- **Strict Lyapunov set asymptotic stability theorem**: class-$\mathcal{K}$ sandwich plus
right-derivative decay `d ≤ -γ₃ (infDist (x t) S)` yields set asymptotic stability on `X`. -/
theorem isSetAsympStableOn_of_strict_lyapunov {V : E → ℝ} {γ₁ γ₂ γ₃ : ℝ → ℝ} {r₀ : ℝ}
    (hr₀ : 0 < r₀) (hV : ContinuousOn V X)
    (hγ₁ : IsClassK γ₁) (hγ₂ : IsClassK γ₂) (hγ₃ : IsClassK γ₃)
    (hbounds : ∀ z ∈ X, infDist z S ≤ r₀ → γ₁ (infDist z S) ≤ V z ∧ V z ≤ γ₂ (infDist z S))
    (hdec : ∀ x₀ ∈ X, ∀ x : ℝ → E, IsGlobalForwardODESol v X x₀ x →
      ∀ t, 0 ≤ t → infDist (x t) S < r₀ →
        ∃ d : ℝ, HasDerivWithinAt (V ∘ x) d (Ici t) t ∧ d ≤ -γ₃ (infDist (x t) S)) :
    IsSetAsympStableOn v X S := by
  have hlyap : IsSetLyapunovStableOn v X S :=
    isSetLyapunovStableOn_of_dini_nonpos hr₀ hV hγ₁ hγ₂ hbounds fun x₀ hx₀ x hx t ht hlt ↦ by
      obtain ⟨d, hd, hdle⟩ := hdec x₀ hx₀ x hx t ht hlt
      exact lowerRightDini_le_of_hasDerivWithinAt hd
        (hdle.trans (neg_nonpos.mpr (hγ₃.nonneg infDist_nonneg)))
  obtain ⟨δ₀, hδ₀, htrap⟩ := hlyap r₀ hr₀
  refine ⟨hlyap, δ₀, hδ₀, fun x₀ hx₀ hdist x hx ↦ ?_⟩
  have hstay : ∀ t, 0 ≤ t → infDist (x t) S < r₀ := htrap x₀ hx₀ hdist x hx
  have hVx_cont : ContinuousOn (V ∘ x) (Ici 0) :=
    hV.comp hx.continuousOn fun _ ht ↦ hx.mem_domain ht
  have hVx_nonneg : ∀ t, 0 ≤ t → 0 ≤ V (x t) := fun t ht ↦
    (hγ₁.nonneg infDist_nonneg).trans (hbounds (x t) (hx.mem_domain ht) (hstay t ht).le).1
  have hVx_anti : AntitoneOn (V ∘ x) (Ici 0) :=
    Real.antitoneOn_of_lowerRightDini_nonpos_off_countable (convex_Ici 0) hVx_cont
      countable_empty fun t ht ↦ by
        obtain ⟨d, hd, hdle⟩ := hdec x₀ hx₀ x hx t ht.1 (hstay t ht.1)
        exact lowerRightDini_le_of_hasDerivWithinAt hd
          (hdle.trans (neg_nonpos.mpr (hγ₃.nonneg infDist_nonneg)))
  have hVx_zero : Tendsto (V ∘ x) atTop (𝓝 0) := Metric.tendsto_atTop.mpr fun ε hε ↦ by
    have hV_small : ∃ T ≥ (0 : ℝ), V (x T) < ε := by
      by_contra hnot; push Not at hnot
      obtain ⟨η, hη, hγ₂_lt⟩ := hγ₂.exists_pos_forall_lt hε
      have hge_η : ∀ t, 0 ≤ t → η ≤ infDist (x t) S := fun t ht ↦ by_contra fun hlt_η ↦ by
        linarith [(hbounds (x t) (hx.mem_domain ht) (hstay t ht).le).2,
          hγ₂_lt (infDist (x t) S) ⟨infDist_nonneg, not_le.mp hlt_η⟩, hnot t ht]
      let c : ℝ := γ₃ η; have hc_pos : 0 < c := hγ₃.pos hη
      have hshift_anti : AntitoneOn (fun t ↦ V (x t) + (c * t + 0)) (Ici 0) :=
        Real.antitoneOn_of_lowerRightDini_nonpos_off_countable (convex_Ici 0)
          (hVx_cont.add ((continuousOn_const.mul continuousOn_id).add continuousOn_const))
          countable_empty fun t ht ↦ by
            rw [Real.lowerRightDini_add_linear]
            obtain ⟨d, hd, hdle⟩ := hdec x₀ hx₀ x hx t ht.1 (hstay t ht.1)
            have hdini := lowerRightDini_le_of_hasDerivWithinAt hd
              (hdle.trans (neg_le_neg (hγ₃.monotoneOn hη.le infDist_nonneg (hge_η t ht.1))))
            have hzero : (-c : EReal) + (c : EReal) = 0 := by
              rw [← EReal.coe_neg, ← EReal.coe_add, neg_add_cancel, EReal.coe_zero]
            exact (add_le_add_left hdini (c : EReal)).trans_eq hzero
      let T₁ : ℝ := max 0 ((V x₀ + 1) / c)
      have hT₁ : 0 ≤ T₁ := le_max_left _ _
      have h1 := hshift_anti le_rfl hT₁ hT₁
      simp only [hx.apply_zero, mul_zero, add_zero] at h1
      have h2 : V x₀ + 1 ≤ c * T₁ := (mul_div_cancel₀ (V x₀ + 1) hc_pos.ne').symm.trans_le
        (mul_le_mul_of_nonneg_left (le_max_right _ _) hc_pos.le)
      linarith [hVx_nonneg T₁ hT₁]
    obtain ⟨T, hT0, hVT⟩ := hV_small
    exact ⟨T, fun t ht ↦ by
      rw [Real.dist_eq, sub_zero, Function.comp_def, abs_of_nonneg (hVx_nonneg t (hT0.trans ht))]
      exact (hVx_anti hT0 (hT0.trans ht) ht).trans_lt hVT⟩
  refine Metric.tendsto_atTop.mpr fun ε hε ↦ ?_
  obtain ⟨T, hT⟩ := Metric.tendsto_atTop.mp hVx_zero (γ₁ ε) (hγ₁.pos hε)
  refine ⟨max T 0, fun t ht ↦ ?_⟩
  have ht0 : 0 ≤ t := (le_max_right T 0).trans ht
  have hVt : V (x t) < γ₁ ε := by
    have h1 := hT t ((le_max_left T 0).trans ht)
    rwa [Function.comp_def, Real.dist_eq, sub_zero, abs_of_nonneg (hVx_nonneg t ht0)] at h1
  rw [Real.dist_eq, sub_zero, abs_of_nonneg infDist_nonneg]
  exact hγ₁.lt_of_apply_lt infDist_nonneg hε.le
    ((hbounds (x t) (hx.mem_domain ht0) (hstay t ht0).le).1.trans_lt hVt)

/-- **Strict Lyapunov point asymptotic stability theorem**: specialization to `xStar`. -/
theorem isAsympStableOn_of_strict_lyapunov {V : E → ℝ} {γ₁ γ₂ γ₃ : ℝ → ℝ} {r₀ : ℝ}
    (hr₀ : 0 < r₀) (hV : ContinuousOn V X)
    (hγ₁ : IsClassK γ₁) (hγ₂ : IsClassK γ₂) (hγ₃ : IsClassK γ₃)
    (hbounds : ∀ z ∈ X, dist z xStar ≤ r₀ → γ₁ (dist z xStar) ≤ V z ∧ V z ≤ γ₂ (dist z xStar))
    (hdec : ∀ x₀ ∈ X, ∀ x : ℝ → E, IsGlobalForwardODESol v X x₀ x →
      ∀ t, 0 ≤ t → dist (x t) xStar < r₀ →
        ∃ d : ℝ, HasDerivWithinAt (V ∘ x) d (Ici t) t ∧ d ≤ -γ₃ (dist (x t) xStar)) :
    IsAsympStableOn v X xStar :=
  isSetAsympStableOn_singleton_iff.mp <|
    isSetAsympStableOn_of_strict_lyapunov (S := {xStar}) hr₀ hV hγ₁ hγ₂ hγ₃
      (by simpa only [infDist_singleton] using hbounds)
      (by simpa only [infDist_singleton] using hdec)

/-- **Quadratic Lyapunov set exponential stability theorem**: quadratic bounds plus quadratic
decay on `{z ∈ X | infDist z S ≤ r₀}` yield set exponential stability on `X`. -/
theorem isSetExpStableOn_of_quadratic_lyapunov {V : E → ℝ} {r₀ c₁ c₂ c₃ : ℝ}
    (hr₀ : 0 < r₀) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hc₃ : 0 < c₃) (hV : ContinuousOn V X)
    (hbounds : ∀ z ∈ X, infDist z S ≤ r₀ →
      c₁ * infDist z S ^ 2 ≤ V z ∧ V z ≤ c₂ * infDist z S ^ 2)
    (hdec : ∀ x₀ ∈ X, ∀ x : ℝ → E, IsGlobalForwardODESol v X x₀ x →
      ∀ t, 0 ≤ t → infDist (x t) S < r₀ →
        ∃ d : ℝ, HasDerivWithinAt (V ∘ x) d (Ici t) t ∧ d ≤ -c₃ * infDist (x t) S ^ 2) :
    IsSetExpStableOn v X S := by
  have hlyap : IsSetLyapunovStableOn v X S :=
    isSetLyapunovStableOn_of_dini_nonpos hr₀ hV ((isClassK_pow two_ne_zero).const_mul hc₁)
      ((isClassK_pow two_ne_zero).const_mul hc₂) hbounds fun x₀ hx₀ x hx t ht hlt ↦ by
        obtain ⟨d, hd, hdle⟩ := hdec x₀ hx₀ x hx t ht hlt
        exact lowerRightDini_le_of_hasDerivWithinAt hd (by nlinarith [sq_nonneg (infDist (x t) S)])
  obtain ⟨δ₀, hδ₀, htrap⟩ := hlyap r₀ hr₀
  refine ⟨δ₀, hδ₀, Real.sqrt (c₂ / c₁), Real.sqrt_pos.mpr (div_pos hc₂ hc₁),
    c₃ / (2 * c₂), by positivity, fun x₀ hx₀ hdist x hx t ht ↦ ?_⟩
  classical
  have hstay : ∀ s, 0 ≤ s → infDist (x s) S < r₀ := htrap x₀ hx₀ hdist x hx
  choose V' hV' using fun s : Ici (0 : ℝ) ↦ hdec x₀ hx₀ x hx s.val s.property
      (hstay s.val s.property)
  let V'ext : ℝ → ℝ := fun s ↦ if hs : s ∈ Ici (0 : ℝ) then V' ⟨s, hs⟩ else 0
  have hq := (quadraticLyapunov_exp_decay (p := fun s ↦ infDist (x s) S) (V := fun s ↦ V (x s))
    (V' := V'ext) hc₁ hc₂ hc₃.le (hV.comp hx.continuousOn fun _ hs ↦ hx.mem_domain hs)
    (fun s hs ↦ by dsimp only [V'ext]; rw [dite_eq_left hs]; exact (hV' ⟨s, hs⟩).1)
    (fun s hs ↦ by simpa only [Real.norm_of_nonneg infDist_nonneg] using
      (hbounds (x s) (hx.mem_domain hs) (hstay s hs).le).1)
    (fun s hs ↦ by simpa only [Real.norm_of_nonneg infDist_nonneg] using
      (hbounds (x s) (hx.mem_domain hs) (hstay s hs).le).2)
    (fun s hs ↦ by
      dsimp only [V'ext]; rw [dite_eq_left hs, Real.norm_of_nonneg infDist_nonneg]
      exact (hV' ⟨s, hs⟩).2) ht).2
  simpa only [Real.norm_of_nonneg infDist_nonneg, hx.apply_zero, sub_zero] using hq

/-- **Quadratic Lyapunov point exponential stability theorem**: specialization to `xStar`. -/
theorem isExpStableOn_of_quadratic_lyapunov {V : E → ℝ} {r₀ c₁ c₂ c₃ : ℝ}
    (hr₀ : 0 < r₀) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hc₃ : 0 < c₃) (hV : ContinuousOn V X)
    (hbounds : ∀ z ∈ X, dist z xStar ≤ r₀ →
      c₁ * dist z xStar ^ 2 ≤ V z ∧ V z ≤ c₂ * dist z xStar ^ 2)
    (hdec : ∀ x₀ ∈ X, ∀ x : ℝ → E, IsGlobalForwardODESol v X x₀ x →
      ∀ t, 0 ≤ t → dist (x t) xStar < r₀ →
        ∃ d : ℝ, HasDerivWithinAt (V ∘ x) d (Ici t) t ∧ d ≤ -c₃ * dist (x t) xStar ^ 2) :
    IsExpStableOn v X xStar :=
  isSetExpStableOn_singleton_iff.mp <|
    isSetExpStableOn_of_quadratic_lyapunov (S := {xStar}) hr₀ hc₁ hc₂ hc₃ hV
      (by simpa only [infDist_singleton] using hbounds)
      (by simpa only [infDist_singleton] using hdec)

end StabilityAPI
end InvarianceAndStability

/-! ## 3. Vector Control Barrier Functions, Exponential Decay, Set Stability, and ISSf -/

section BarrierSets

variable {E ιIneq ιEq : Type*}

/-- Barrier safe set `{x | (∀ i, g i x ≤ 0) ∧ (∀ j, h j x = 0)}`. -/
@[expose] def barrierSafeSet (g : ιIneq → E → ℝ) (h : ιEq → E → ℝ) : Set E :=
  {x | (∀ i, g i x ≤ 0) ∧ (∀ j, h j x = 0)}

/-- `ε`-thickened barrier set `{x | (∀ i, g i x ≤ ε) ∧ (∀ j, |h j x| ≤ ε)}`. -/
@[expose] def barrierThickening (g : ιIneq → E → ℝ) (h : ιEq → E → ℝ) (ε : ℝ) : Set E :=
  {x | (∀ i, g i x ≤ ε) ∧ (∀ j, |h j x| ≤ ε)}

/-- Total constraint violation `∑ i, max (g i x) 0 + ∑ j, |h j x|`. -/
@[expose] def barrierViolation [Fintype ιIneq] [Fintype ιEq] (g : ιIneq → E → ℝ) (h : ιEq → E → ℝ)
    (x : E) : ℝ := ∑ i, max (g i x) 0 + ∑ j, |h j x|

theorem barrierSafeSet_def (g : ιIneq → E → ℝ) (h : ιEq → E → ℝ) :
    barrierSafeSet g h = {x | (∀ i, g i x ≤ 0) ∧ (∀ j, h j x = 0)} := rfl

theorem barrierThickening_def (g : ιIneq → E → ℝ) (h : ιEq → E → ℝ) (ε : ℝ) :
    barrierThickening g h ε = {x | (∀ i, g i x ≤ ε) ∧ (∀ j, |h j x| ≤ ε)} := rfl

theorem barrierViolation_def [Fintype ιIneq] [Fintype ιEq] (g : ιIneq → E → ℝ) (h : ιEq → E → ℝ)
    (x : E) : barrierViolation g h x = ∑ i, max (g i x) 0 + ∑ j, |h j x| := rfl

@[simp, grind =] theorem barrierViolation_apply [Fintype ιIneq] [Fintype ιEq] (g : ιIneq → E → ℝ)
    (h : ιEq → E → ℝ) (x : E) : barrierViolation g h x = ∑ i, max (g i x) 0 + ∑ j, |h j x| := rfl

section BarrierSetsAPI
variable {g : ιIneq → E → ℝ} {h : ιEq → E → ℝ}

@[simp, grind =] theorem mem_barrierSafeSet_iff {x : E} :
    x ∈ barrierSafeSet g h ↔ (∀ i, g i x ≤ 0) ∧ (∀ j, h j x = 0) := Iff.rfl

@[simp, grind =] theorem mem_barrierThickening_iff {ε : ℝ} {x : E} :
    x ∈ barrierThickening g h ε ↔ (∀ i, g i x ≤ ε) ∧ (∀ j, |h j x| ≤ ε) := Iff.rfl

/-- At `ε = 0`, `ODE.barrierThickening g h 0` coincides with `ODE.barrierSafeSet g h`. -/
theorem barrierThickening_zero (g : ιIneq → E → ℝ) (h : ιEq → E → ℝ) :
    barrierThickening g h 0 = barrierSafeSet g h := by ext x; simp

/-- For `0 ≤ ε`, `ODE.barrierSafeSet g h ⊆ ODE.barrierThickening g h ε`. -/
theorem barrierSafeSet_subset_barrierThickening {ε : ℝ} (hε : 0 ≤ ε) :
    barrierSafeSet g h ⊆ barrierThickening g h ε := fun _ hx ↦
  ⟨fun i ↦ (hx.1 i).trans hε, fun j ↦ by simp [hx.2 j, hε]⟩

/-- `ODE.barrierViolation` is everywhere nonnegative. -/
theorem barrierViolation_nonneg [Fintype ιIneq] [Fintype ιEq] (g : ιIneq → E → ℝ)
    (h : ιEq → E → ℝ) (x : E) : 0 ≤ barrierViolation g h x :=
  add_nonneg (Finset.sum_nonneg fun _ _ ↦ le_max_right _ _)
    (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)

/-- `ODE.barrierViolation g h x = 0` if and only if `x ∈ ODE.barrierSafeSet g h`. -/
theorem barrierViolation_eq_zero_iff [Fintype ιIneq] [Fintype ιEq] {x : E} :
    barrierViolation g h x = 0 ↔ x ∈ barrierSafeSet g h := by
  rw [barrierViolation_apply, add_eq_zero_iff_of_nonneg
    (Finset.sum_nonneg fun _ _ ↦ le_max_right _ _) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _),
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ le_max_right _ _),
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ abs_nonneg _), mem_barrierSafeSet_iff]; simp

/-- When all barrier functions are continuous on `E`, `ODE.barrierSafeSet g h` is closed. -/
theorem isClosed_barrierSafeSet [TopologicalSpace E] (hg : ∀ i, Continuous (g i))
    (hh : ∀ j, Continuous (h j)) : IsClosed (barrierSafeSet g h) := by
  have heq : barrierSafeSet g h = (⋂ i, g i ⁻¹' Iic 0) ∩ (⋂ j, h j ⁻¹' {0}) := by ext x; simp
  rw [heq]; exact (isClosed_iInter fun i ↦ isClosed_Iic.preimage (hg i)).inter
    (isClosed_iInter fun j ↦ isClosed_singleton.preimage (hh j))

/-- Continuity of `ODE.barrierViolation` on `X` from continuity of each `g i` and `h j`. -/
theorem continuousOn_barrierViolation [TopologicalSpace E] [Fintype ιIneq] [Fintype ιEq]
    {X : Set E} (hg : ∀ i, ContinuousOn (g i) X) (hh : ∀ j, ContinuousOn (h j) X) :
    ContinuousOn (barrierViolation g h) X := by
  change ContinuousOn (fun x ↦ ∑ i, max (g i x) 0 + ∑ j, |h j x|) X; fun_prop

end BarrierSetsAPI
end BarrierSets

section ControlBarrierDefs

variable {E ιCtrl ιIneq ιEq : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ιCtrl]

/-- Control-affine vector field `F₀ x + ∑ ℓ, u ℓ • B ℓ x`. -/
@[expose] def controlAffineField (F₀ : E → E) (B : ιCtrl → E → E) (u : ιCtrl → ℝ) (x : E) : E :=
  F₀ x + ∑ ℓ, u ℓ • B ℓ x

/-- Admissible CBF input set at `x` for `F₀ + ∑ u_ℓ B_ℓ`, barriers `(g, h)`, rate `α`, and input
constraint set `U`. -/
@[expose] noncomputable def cbfInputSet (F₀ : E → E) (B : ιCtrl → E → E) (g : ιIneq → E → ℝ)
    (h : ιEq → E → ℝ) (α : ℝ) (U : Set (ιCtrl → ℝ)) (x : E) : Set (ιCtrl → ℝ) :=
  {u ∈ U | (∀ i, fderiv ℝ (g i) x (controlAffineField F₀ B u x) ≤ -α * g i x) ∧
    (∀ j, fderiv ℝ (h j) x (controlAffineField F₀ B u x) = -α * h j x)}

/-- **Vector Control Barrier Function (VCBF)** predicate on `X` with rate `α > 0` and input set
`U`: differentiability of all `g i`, `h j` on `X` plus nonemptiness of `ODE.cbfInputSet`. -/
@[expose] def IsVectorControlBarrier (F₀ : E → E) (B : ιCtrl → E → E) (g : ιIneq → E → ℝ)
    (h : ιEq → E → ℝ) (α : ℝ) (U : Set (ιCtrl → ℝ)) (X : Set E) : Prop :=
  0 < α ∧ (∀ x ∈ X, (∀ i, DifferentiableAt ℝ (g i) x) ∧ (∀ j, DifferentiableAt ℝ (h j) x)) ∧
    ∀ x ∈ X, (cbfInputSet F₀ B g h α U x).Nonempty

theorem controlAffineField_def (F₀ : E → E) (B : ιCtrl → E → E) (u : ιCtrl → ℝ) (x : E) :
    controlAffineField F₀ B u x = F₀ x + ∑ ℓ, u ℓ • B ℓ x := rfl

@[simp, grind =] theorem controlAffineField_apply (F₀ : E → E) (B : ιCtrl → E → E)
    (u : ιCtrl → ℝ) (x : E) : controlAffineField F₀ B u x = F₀ x + ∑ ℓ, u ℓ • B ℓ x := rfl

theorem cbfInputSet_def (F₀ : E → E) (B : ιCtrl → E → E) (g : ιIneq → E → ℝ) (h : ιEq → E → ℝ)
    (α : ℝ) (U : Set (ιCtrl → ℝ)) (x : E) :
    cbfInputSet F₀ B g h α U x = {u ∈ U |
      (∀ i, fderiv ℝ (g i) x (controlAffineField F₀ B u x) ≤ -α * g i x) ∧
      (∀ j, fderiv ℝ (h j) x (controlAffineField F₀ B u x) = -α * h j x)} := rfl

theorem isVectorControlBarrier_def (F₀ : E → E) (B : ιCtrl → E → E) (g : ιIneq → E → ℝ)
    (h : ιEq → E → ℝ) (α : ℝ) (U : Set (ιCtrl → ℝ)) (X : Set E) :
    IsVectorControlBarrier F₀ B g h α U X = (0 < α ∧
      (∀ x ∈ X, (∀ i, DifferentiableAt ℝ (g i) x) ∧ (∀ j, DifferentiableAt ℝ (h j) x)) ∧
      ∀ x ∈ X, (cbfInputSet F₀ B g h α U x).Nonempty) := rfl

section ControlBarrierAPI
variable {F₀ : E → E} {B : ιCtrl → E → E} {g : ιIneq → E → ℝ} {h : ιEq → E → ℝ}
  {α : ℝ} {U : Set (ιCtrl → ℝ)} {X : Set E}

@[simp, grind =] theorem mem_cbfInputSet_iff {x : E} {u : ιCtrl → ℝ} :
    u ∈ cbfInputSet F₀ B g h α U x ↔ u ∈ U ∧
      (∀ i, fderiv ℝ (g i) x (controlAffineField F₀ B u x) ≤ -α * g i x) ∧
      (∀ j, fderiv ℝ (h j) x (controlAffineField F₀ B u x) = -α * h j x) := Iff.rfl

@[grind =] theorem isVectorControlBarrier_iff :
    IsVectorControlBarrier F₀ B g h α U X ↔ 0 < α ∧
      (∀ x ∈ X, (∀ i, DifferentiableAt ℝ (g i) x) ∧ (∀ j, DifferentiableAt ℝ (h j) x)) ∧
      ∀ x ∈ X, (cbfInputSet F₀ B g h α U x).Nonempty := Iff.rfl

/-- `ODE.cbfInputSet` is convex whenever `U` is convex. -/
theorem convex_cbfInputSet (hU : Convex ℝ U) (x : E) :
    Convex ℝ (cbfInputSet F₀ B g h α U x) := fun u₁ hu₁ u₂ hu₂ a b ha hb hab ↦ by
  have hvec : controlAffineField F₀ B (a • u₁ + b • u₂) x =
      a • controlAffineField F₀ B u₁ x + b • controlAffineField F₀ B u₂ x := by
    simp only [controlAffineField_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_smul,
      Finset.sum_add_distrib, smul_add, Finset.smul_sum, mul_smul]
    calc F₀ x + (∑ ℓ, a • u₁ ℓ • B ℓ x + ∑ ℓ, b • u₂ ℓ • B ℓ x)
        = (a + b) • F₀ x + (∑ ℓ, a • u₁ ℓ • B ℓ x + ∑ ℓ, b • u₂ ℓ • B ℓ x) := by rw [hab, one_smul]
      _ = (a • F₀ x + ∑ ℓ, a • u₁ ℓ • B ℓ x) + (b • F₀ x + ∑ ℓ, b • u₂ ℓ • B ℓ x) := by
          rw [add_smul]; abel
  have haff : ∀ L : E →L[ℝ] ℝ, L (controlAffineField F₀ B (a • u₁ + b • u₂) x) =
      a * L (controlAffineField F₀ B u₁ x) + b * L (controlAffineField F₀ B u₂ x) := fun L ↦ by
    rw [hvec, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  refine ⟨hU hu₁.1 hu₂.1 ha hb hab, fun i ↦ ?_, fun j ↦ ?_⟩
  · rw [haff]
    have h1 := mul_le_mul_of_nonneg_left (hu₁.2.1 i) ha
    have h2 := mul_le_mul_of_nonneg_left (hu₂.2.1 i) hb
    have h3 : a * (-α * g i x) + b * (-α * g i x) = -α * g i x := by rw [← add_mul, hab, one_mul]
    linarith
  · rw [haff, hu₁.2.2 j, hu₂.2.2 j, ← add_mul, hab, one_mul]

/-- `ODE.cbfInputSet` is closed whenever `U` is closed. -/
theorem isClosed_cbfInputSet (hU : IsClosed U) (x : E) :
    IsClosed (cbfInputSet F₀ B g h α U x) := by
  have hcont : Continuous (fun u : ιCtrl → ℝ ↦ controlAffineField F₀ B u x) := by
    change Continuous (fun u : ιCtrl → ℝ ↦ F₀ x + ∑ ℓ, u ℓ • B ℓ x); fun_prop
  have heq : cbfInputSet F₀ B g h α U x = U ∩
      (⋂ i, (fun u ↦ fderiv ℝ (g i) x (controlAffineField F₀ B u x)) ⁻¹' Iic (-α * g i x)) ∩
      (⋂ j, (fun u ↦ fderiv ℝ (h j) x (controlAffineField F₀ B u x)) ⁻¹' {-α * h j x}) := by
    ext u; simp [and_assoc]
  rw [heq]
  exact (hU.inter (isClosed_iInter fun i ↦
      isClosed_Iic.preimage ((fderiv ℝ (g i) x).continuous.comp hcont))).inter
    (isClosed_iInter fun j ↦ isClosed_singleton.preimage ((fderiv ℝ (h j) x).continuous.comp hcont))

end ControlBarrierAPI
end ControlBarrierDefs

/-! ### Exponential Barrier Decay, Forward Invariance, and Constraint Violations -/

section BarrierDecayScalar

variable {E : Type*}

/-- **Exponential Barrier Decay Theorem (inequality barrier, trajectory form)**. -/
theorem barrier_le_mul_exp_of_hasDerivWithinAt {g : E → ℝ} {x : ℝ → E} {g' : ℝ → ℝ} {α : ℝ}
    (hg_cont : ContinuousOn (g ∘ x) (Ici 0))
    (hg_deriv : ∀ s, 0 ≤ s → HasDerivWithinAt (g ∘ x) (g' s) (Ici s) s)
    (hg_le : ∀ s, 0 ≤ s → g' s ≤ -α * g (x s)) {t : ℝ} (ht : 0 ≤ t) :
    g (x t) ≤ g (x 0) * Real.exp (-α * t) ∧
      max (g (x t)) 0 ≤ max (g (x 0)) 0 * Real.exp (-α * t) := by
  have h1 : g (x t) ≤ g (x 0) * Real.exp (-α * t) := by
    simpa only [Function.comp_def, sub_zero, neg_mul] using
      TauCeti.le_mul_exp_of_hasDerivWithinAt_le_neg_mul hg_cont (fun s hs ↦ hg_deriv s hs)
        (fun s hs ↦ hg_le s hs) ht
  exact ⟨h1, max_le (h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le))
    (mul_nonneg (le_max_right _ _) (Real.exp_pos _).le)⟩

/-- **Exponential Barrier Decay Theorem (equality barrier, trajectory form)**. -/
theorem eqBarrier_eq_mul_exp_of_hasDerivWithinAt {h : E → ℝ} {x : ℝ → E} {α : ℝ}
    (hh_cont : ContinuousOn (h ∘ x) (Ici 0))
    (hh_deriv : ∀ s, 0 ≤ s → HasDerivWithinAt (h ∘ x) (-α * h (x s)) (Ici s) s)
    {t : ℝ} (ht : 0 ≤ t) :
    h (x t) = h (x 0) * Real.exp (-α * t) ∧ |h (x t)| = |h (x 0)| * Real.exp (-α * t) := by
  have hup : h (x t) ≤ h (x 0) * Real.exp (-α * t) := by
    simpa only [Function.comp_def, sub_zero, neg_mul] using
      TauCeti.le_mul_exp_of_hasDerivWithinAt_le_neg_mul hh_cont (fun s hs ↦ hh_deriv s hs)
        (fun _ _ ↦ le_rfl) ht
  have hlow : -h (x t) ≤ -h (x 0) * Real.exp (-α * t) := by
    simpa only [sub_zero, neg_mul] using TauCeti.le_mul_exp_of_hasDerivWithinAt_le_neg_mul
      (g := fun u ↦ -h (x u)) (g' := fun s ↦ -(-α * h (x s))) (lam := α) hh_cont.neg
      (fun s hs ↦ (hh_deriv s hs).neg) (fun s _ ↦ by linarith) ht
  have heq : h (x t) = h (x 0) * Real.exp (-α * t) := by linarith
  exact ⟨heq, by rw [heq, abs_mul, abs_of_pos (Real.exp_pos _)]⟩

end BarrierDecayScalar

section BarrierDecayODE

variable {E ιCtrl ιIneq ιEq : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {v : E → E} {X : Set E} {x₀ : E} {x : ℝ → E} {α : ℝ}

/-- **Exponential Barrier Decay (inequality barrier along a global ODE solution)**. -/
theorem barrier_le_mul_exp_of_isGlobalForwardODESol {g : E → ℝ}
    (hx : IsGlobalForwardODESol v X x₀ x) (hg_diff : ∀ z ∈ X, DifferentiableAt ℝ g z)
    (hg_lie : ∀ z ∈ X, fderiv ℝ g z (v z) ≤ -α * g z) {t : ℝ} (ht : 0 ≤ t) :
    g (x t) ≤ g x₀ * Real.exp (-α * t) ∧
      max (g (x t)) 0 ≤ max (g x₀) 0 * Real.exp (-α * t) := by
  have hd : ∀ s ∈ Ici (0 : ℝ),
      HasDerivWithinAt (g ∘ x) (fderiv ℝ g (x s) (v (x s))) (Ici 0) s := fun s hs ↦
    (hg_diff (x s) (hx.mem_domain hs)).hasFDerivAt.comp_hasDerivWithinAt s (hx.hasDerivWithinAt hs)
  simpa only [hx.apply_zero] using barrier_le_mul_exp_of_hasDerivWithinAt
    (fun s hs ↦ (hd s hs).continuousWithinAt) (fun s hs ↦ (hd s hs).mono (Ici_subset_Ici.mpr hs))
    (fun s hs ↦ hg_lie (x s) (hx.mem_domain hs)) ht

/-- **Exponential Barrier Decay (equality barrier along a global ODE solution)**. -/
theorem eqBarrier_eq_mul_exp_of_isGlobalForwardODESol {h : E → ℝ}
    (hx : IsGlobalForwardODESol v X x₀ x) (hh_diff : ∀ z ∈ X, DifferentiableAt ℝ h z)
    (hh_lie : ∀ z ∈ X, fderiv ℝ h z (v z) = -α * h z) {t : ℝ} (ht : 0 ≤ t) :
    h (x t) = h x₀ * Real.exp (-α * t) ∧ |h (x t)| = |h x₀| * Real.exp (-α * t) := by
  have hd : ∀ s ∈ Ici (0 : ℝ), HasDerivWithinAt (h ∘ x) (-α * h (x s)) (Ici 0) s := fun s hs ↦ by
    rw [← hh_lie (x s) (hx.mem_domain hs)]
    exact (hh_diff (x s) (hx.mem_domain hs)).hasFDerivAt.comp_hasDerivWithinAt s
      (hx.hasDerivWithinAt hs)
  simpa only [hx.apply_zero] using eqBarrier_eq_mul_exp_of_hasDerivWithinAt
    (fun s hs ↦ (hd s hs).continuousWithinAt) (fun s hs ↦ (hd s hs).mono (Ici_subset_Ici.mpr hs)) ht

/-- **Barrier forward invariance** for any real rate `α : ℝ`. -/
theorem isForwardInvariantOn_barrierSafeSet_of_fderiv {g : ιIneq → E → ℝ} {h : ιEq → E → ℝ}
    (hg_diff : ∀ z ∈ X, ∀ i, DifferentiableAt ℝ (g i) z)
    (hh_diff : ∀ z ∈ X, ∀ j, DifferentiableAt ℝ (h j) z)
    (hg_lie : ∀ z ∈ X, ∀ i, fderiv ℝ (g i) z (v z) ≤ -α * g i z)
    (hh_lie : ∀ z ∈ X, ∀ j, fderiv ℝ (h j) z (v z) = -α * h j z) :
    IsForwardInvariantOn v X (barrierSafeSet g h) := fun x₀ hx₀ x hx t ht ↦
  ⟨fun i ↦ (barrier_le_mul_exp_of_isGlobalForwardODESol hx (fun z hz ↦ hg_diff z hz i)
      (fun z hz ↦ hg_lie z hz i) ht).1.trans
      (mul_nonpos_of_nonpos_of_nonneg (hx₀.1 i) (Real.exp_pos _).le),
    fun j ↦ by rw [(eqBarrier_eq_mul_exp_of_isGlobalForwardODESol hx (fun z hz ↦ hh_diff z hz j)
      (fun z hz ↦ hh_lie z hz j) ht).1, hx₀.2 j, zero_mul]⟩

/-- **VCBF closed-loop forward invariance** for any admissible feedback law `k`. -/
theorem isForwardInvariantOn_barrierSafeSet_of_cbf [Fintype ιCtrl] {F₀ : E → E}
    {B : ιCtrl → E → E} {g : ιIneq → E → ℝ} {h : ιEq → E → ℝ} {U : Set (ιCtrl → ℝ)}
    (hvcbf : IsVectorControlBarrier F₀ B g h α U X) {k : E → ιCtrl → ℝ}
    (hk : ∀ z ∈ X, k z ∈ cbfInputSet F₀ B g h α U z) :
    IsForwardInvariantOn (fun z ↦ controlAffineField F₀ B (k z) z) X (barrierSafeSet g h) :=
  isForwardInvariantOn_barrierSafeSet_of_fderiv (α := α)
    (fun z hz i ↦ (hvcbf.2.1 z hz).1 i) (fun z hz j ↦ (hvcbf.2.1 z hz).2 j)
    (fun z hz i ↦ (hk z hz).2.1 i) (fun z hz j ↦ (hk z hz).2.2 j)

/-- **Exponential decay of total constraint violation** along global ODE solutions in `X`. -/
theorem barrierViolation_le_mul_exp [Fintype ιIneq] [Fintype ιEq] {g : ιIneq → E → ℝ}
    {h : ιEq → E → ℝ} (hx : IsGlobalForwardODESol v X x₀ x)
    (hg_diff : ∀ z ∈ X, ∀ i, DifferentiableAt ℝ (g i) z)
    (hh_diff : ∀ z ∈ X, ∀ j, DifferentiableAt ℝ (h j) z)
    (hg_lie : ∀ z ∈ X, ∀ i, fderiv ℝ (g i) z (v z) ≤ -α * g i z)
    (hh_lie : ∀ z ∈ X, ∀ j, fderiv ℝ (h j) z (v z) = -α * h j z) {t : ℝ} (ht : 0 ≤ t) :
    barrierViolation g h (x t) ≤ barrierViolation g h x₀ * Real.exp (-α * t) := by
  simp only [barrierViolation_apply, add_mul, Finset.sum_mul]
  exact add_le_add (Finset.sum_le_sum fun i _ ↦ (barrier_le_mul_exp_of_isGlobalForwardODESol hx
      (fun z hz ↦ hg_diff z hz i) (fun z hz ↦ hg_lie z hz i) ht).2)
    (Finset.sum_le_sum fun j _ ↦ (eqBarrier_eq_mul_exp_of_isGlobalForwardODESol hx
      (fun z hz ↦ hh_diff z hz j) (fun z hz ↦ hh_lie z hz j) ht).2.le)

end BarrierDecayODE

/-! ### Set Stability of the Barrier Safe Set (Hoffman Regularity and Compact Sublevels) -/

section BarrierSetStability

variable {E ιIneq ιEq : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Fintype ιIneq] [Fintype ιEq] {v : E → E} {X : Set E} {g : ιIneq → E → ℝ} {h : ιEq → E → ℝ}
  {α r₀ : ℝ}

/-- **Set exponential stability under a local Hoffman / metric-regularity bound**: if `0 < α` and
`infDist z C ≤ L * barrierViolation g h z` and `barrierViolation g h z ≤ M * infDist z C` hold on
`{z ∈ X | infDist z C ≤ r₀}`, then `barrierSafeSet g h` is set exponentially stable on `X`. -/
theorem isSetExpStableOn_barrierSafeSet_of_hoffman {L M : ℝ}
    (hα : 0 < α) (hr₀ : 0 < r₀) (hL : 0 < L) (hM : 0 < M)
    (hg_diff : ∀ z ∈ X, ∀ i, DifferentiableAt ℝ (g i) z)
    (hh_diff : ∀ z ∈ X, ∀ j, DifferentiableAt ℝ (h j) z)
    (hg_lie : ∀ z ∈ X, ∀ i, fderiv ℝ (g i) z (v z) ≤ -α * g i z)
    (hh_lie : ∀ z ∈ X, ∀ j, fderiv ℝ (h j) z (v z) = -α * h j z)
    (hhoff : ∀ z ∈ X, infDist z (barrierSafeSet g h) ≤ r₀ →
      infDist z (barrierSafeSet g h) ≤ L * barrierViolation g h z)
    (hupper : ∀ z ∈ X, infDist z (barrierSafeSet g h) ≤ r₀ →
      barrierViolation g h z ≤ M * infDist z (barrierSafeSet g h)) :
    IsSetExpStableOn v X (barrierSafeSet g h) := by
  let C := barrierSafeSet g h
  refine ⟨min r₀ (r₀ / (L * M)), lt_min hr₀ (div_pos hr₀ (mul_pos hL hM)), L * M, mul_pos hL hM,
    α, hα, fun x₀ hx₀ hdist x hx t ht ↦ ?_⟩
  have hviol : ∀ s, 0 ≤ s → barrierViolation g h (x s) ≤
      barrierViolation g h x₀ * Real.exp (-α * s) := fun s hs ↦
    barrierViolation_le_mul_exp hx hg_diff hh_diff hg_lie hh_lie hs
  have hx₀_le_r₀ : infDist x₀ C ≤ r₀ := (hdist.trans_le (min_le_left _ _)).le
  have hstay : ∀ T, 0 ≤ T → infDist (x T) C < r₀ := fun T hT ↦ by_contra fun hnot ↦ by
    obtain ⟨tstar, htstar, htstar_eq, _⟩ :=
      exists_first_exit_of_continuousOn (φ := fun s ↦ infDist (x s) C) hT
        ((Metric.continuous_infDist_pt C).comp_continuousOn
          (hx.continuousOn.mono Icc_subset_Ici_self))
        (by rw [hx.apply_zero]; exact hdist.trans_le (min_le_left _ _)) (not_lt.mp hnot)
    have hexp1 : Real.exp (-α * tstar) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [htstar.1])
    have hbd : r₀ ≤ L * (M * infDist x₀ C) := by
      have h1 := hhoff (x tstar) (hx.mem_domain htstar.1.le) htstar_eq.le
      have h2 := mul_le_mul_of_nonneg_left (hviol tstar htstar.1.le) hL.le
      have h3 := mul_le_mul_of_nonneg_left hexp1 (barrierViolation_nonneg g h x₀)
      have h4 := hupper x₀ hx₀ hx₀_le_r₀
      nlinarith
    have hlt : L * (M * infDist x₀ C) < r₀ :=
      (by ring : L * (M * infDist x₀ C) = (L * M) * infDist x₀ C).trans_lt <|
        (mul_lt_mul_of_pos_left (hdist.trans_le (min_le_right _ _)) (mul_pos hL hM)).trans_eq
          (mul_div_cancel₀ r₀ (mul_pos hL hM).ne')
    linarith
  calc infDist (x t) C ≤ L * barrierViolation g h (x t) :=
        hhoff (x t) (hx.mem_domain ht) (hstay t ht).le
    _ ≤ L * (barrierViolation g h x₀ * Real.exp (-α * t)) :=
        mul_le_mul_of_nonneg_left (hviol t ht) hL.le
    _ ≤ L * ((M * infDist x₀ C) * Real.exp (-α * t)) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (hupper x₀ hx₀ hx₀_le_r₀) (Real.exp_pos _).le) hL.le
    _ = L * M * infDist x₀ C * Real.exp (-α * t) := by ring

/-- **Set asymptotic stability under compact sublevel trapping**: if `0 < α, η₀, r₀`,
`C = barrierSafeSet g h` is nonempty and contained in `X`, and
`K = {z ∈ X | barrierViolation g h z ≤ η₀}` is compact and contains `{z ∈ X | infDist z C < r₀}`,
then `C` is set asymptotically stable on `X`. -/
theorem isSetAsympStableOn_barrierSafeSet_of_compact_sublevel {η₀ : ℝ}
    (hα : 0 < α) (hη₀ : 0 < η₀) (hr₀ : 0 < r₀)
    (hC_ne : (barrierSafeSet g h).Nonempty) (hC_sub : barrierSafeSet g h ⊆ X)
    (hg_diff : ∀ z ∈ X, ∀ i, DifferentiableAt ℝ (g i) z)
    (hh_diff : ∀ z ∈ X, ∀ j, DifferentiableAt ℝ (h j) z)
    (hg_lie : ∀ z ∈ X, ∀ i, fderiv ℝ (g i) z (v z) ≤ -α * g i z)
    (hh_lie : ∀ z ∈ X, ∀ j, fderiv ℝ (h j) z (v z) = -α * h j z)
    (hK_comp : IsCompact {z ∈ X | barrierViolation g h z ≤ η₀})
    (hnhds : ∀ z ∈ X, infDist z (barrierSafeSet g h) < r₀ → barrierViolation g h z ≤ η₀) :
    IsSetAsympStableOn v X (barrierSafeSet g h) := by
  let C := barrierSafeSet g h; let K : Set E := {z ∈ X | barrierViolation g h z ≤ η₀}
  have hV_contK : ContinuousOn (barrierViolation g h) K :=
    (continuousOn_barrierViolation
      (fun i z hz ↦ (hg_diff z hz i).continuousAt.continuousWithinAt)
      (fun j z hz ↦ (hh_diff z hz j).continuousAt.continuousWithinAt)).mono fun _ hz ↦ hz.1
  have hC_closed : IsClosed C := by
    have hC_eq : C = K ∩ barrierViolation g h ⁻¹' {0} := by
      ext z; simp only [C, K, mem_inter_iff, mem_ofPred_eq, mem_preimage, mem_singleton_iff,
        barrierViolation_eq_zero_iff]
      exact ⟨fun hz ↦ ⟨⟨hC_sub hz, by rw [barrierViolation_eq_zero_iff.mpr hz]; exact hη₀.le⟩, hz⟩,
        fun hz ↦ hz.2⟩
    rw [hC_eq]; exact hV_contK.preimage_isClosed_of_isClosed hK_comp.isClosed isClosed_singleton
  have hpos_on_K : ∀ ε > (0 : ℝ), ∃ c > (0 : ℝ),
      ∀ z ∈ K, ε ≤ infDist z C → c ≤ barrierViolation g h z := fun ε hε ↦ by
    let Kε : Set E := {z ∈ K | ε ≤ infDist z C}
    have hKε_comp : IsCompact Kε := hK_comp.of_isClosed_subset
      (hK_comp.isClosed.inter (isClosed_Ici.preimage (Metric.continuous_infDist_pt C)))
      fun _ h ↦ h.1
    rcases Kε.eq_empty_or_nonempty with hemp | hne
    · exact ⟨1, zero_lt_one, fun z hz hge ↦
        False.elim ((Set.eq_empty_iff_forall_notMem.mp hemp z) ⟨hz, hge⟩)⟩
    · obtain ⟨zstar, hzstar, hmin⟩ := hKε_comp.exists_isMinOn hne (hV_contK.mono fun _ hz ↦ hz.1)
      have hz_pos : 0 < barrierViolation g h zstar := lt_of_le_of_ne
        (barrierViolation_nonneg g h zstar) (Ne.symm fun h0 ↦ by
          linarith [infDist_zero_of_mem (barrierViolation_eq_zero_iff.mp h0), hzstar.2])
      exact ⟨barrierViolation g h zstar, hz_pos, fun z hz hge ↦ hmin ⟨hz, hge⟩⟩
  have hsmall_near_C : ∀ c > (0 : ℝ), ∃ δ > (0 : ℝ),
      ∀ z ∈ X, infDist z C < δ → barrierViolation g h z < c := fun c hc ↦ by
    by_contra hnot; push Not at hnot
    choose z hzX hzdist hzc using fun n : ℕ ↦
      hnot (min r₀ (1 / (n + 1 : ℝ))) (lt_min hr₀ (by positivity))
    have hzK : ∀ n, z n ∈ K := fun n ↦ ⟨hzX n, hnhds (z n) (hzX n)
      ((hzdist n).trans_le (min_le_left _ _))⟩
    obtain ⟨zstar, hzstarK, φ, hφ_mono, hφ_lim⟩ := hK_comp.tendsto_subseq hzK
    have hdist0 : infDist zstar C = 0 := tendsto_nhds_unique
      ((Metric.continuous_infDist_pt C).continuousAt.tendsto.comp hφ_lim)
      (squeeze_zero (fun _ ↦ infDist_nonneg) (fun n ↦ ((hzdist (φ n)).trans_le
        (min_le_right _ _)).le) (tendsto_one_div_add_atTop_nhds_zero_nat.comp
          hφ_mono.tendsto_atTop))
    have hV_ge : c ≤ barrierViolation g h zstar := ge_of_tendsto
      ((hV_contK zstar hzstarK).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hφ_lim
          (Eventually.of_forall fun n ↦ hzK (φ n)))) (Eventually.of_forall fun n ↦ hzc (φ n))
    rw [barrierViolation_eq_zero_iff.mpr ((hC_closed.mem_iff_infDist_zero hC_ne).mpr hdist0)]
      at hV_ge
    linarith
  have hviol_le : ∀ {x₀ : E} {x : ℝ → E}, IsGlobalForwardODESol v X x₀ x →
      ∀ t, 0 ≤ t → barrierViolation g h (x t) ≤ barrierViolation g h x₀ * Real.exp (-α * t) :=
    fun hx t ht ↦ barrierViolation_le_mul_exp hx hg_diff hh_diff hg_lie hh_lie ht
  refine ⟨fun ε hε ↦ ?_, r₀, hr₀, fun x₀ hx₀ hdist x hx ↦ ?_⟩
  · obtain ⟨c, hc, hc_lb⟩ := hpos_on_K ε hε
    obtain ⟨δ, hδ, hδ_small⟩ := hsmall_near_C (min c η₀) (lt_min hc hη₀)
    refine ⟨δ, hδ, fun x₀ hx₀ hdist x hx t ht ↦ ?_⟩
    have hexp1 : Real.exp (-α * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    have hVxt : barrierViolation g h (x t) < min c η₀ := by
      linarith [hviol_le hx t ht, mul_le_mul_of_nonneg_left hexp1 (barrierViolation_nonneg g h x₀),
        hδ_small x₀ hx₀ hdist]
    by_contra hnot
    linarith [hc_lb (x t) ⟨hx.mem_domain ht, (hVxt.trans_le (min_le_right _ _)).le⟩
      (not_lt.mp hnot), hVxt.trans_le (min_le_left _ _)]
  · have hV_zero : Tendsto (fun t ↦ barrierViolation g h (x t)) atTop (𝓝 0) :=
      squeeze_zero' (Eventually.of_forall fun _ ↦ barrierViolation_nonneg g h _)
        (by filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht; exact hviol_le hx t ht)
        (tendsto_mul_exp_neg_atTop (barrierViolation g h x₀) hα)
    refine Metric.tendsto_atTop.mpr fun ε hε ↦ ?_
    obtain ⟨c, hc, hc_lb⟩ := hpos_on_K ε hε
    obtain ⟨T, hT⟩ := Metric.tendsto_atTop.mp hV_zero c hc
    refine ⟨max T 0, fun t ht ↦ ?_⟩
    have ht0 : 0 ≤ t := (le_max_right T 0).trans ht
    have hVxt_lt : barrierViolation g h (x t) < c := by
      have h1 := hT t ((le_max_left T 0).trans ht)
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg (barrierViolation_nonneg g h _)] at h1
    have hxtK : x t ∈ K := by
      have hexp1 : Real.exp (-α * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
      refine ⟨hx.mem_domain ht0, (hviol_le hx t ht0).trans ?_⟩
      linarith [mul_le_mul_of_nonneg_left hexp1 (barrierViolation_nonneg g h x₀),
        hnhds x₀ hx₀ hdist]
    rw [Real.dist_eq, sub_zero, abs_of_nonneg infDist_nonneg]
    by_contra hnot; linarith [hc_lb (x t) hxtK (not_lt.mp hnot)]

/-- **Set asymptotic stability in a proper normed space (`[ProperSpace E]`)**: closed `X` and
bounded `{z ∈ X | barrierViolation g h z ≤ η₀}` yield set asymptotic stability of
`barrierSafeSet g h` on `X`. -/
theorem isSetAsympStableOn_barrierSafeSet_of_proper_bounded_sublevel [ProperSpace E] {η₀ : ℝ}
    (hα : 0 < α) (hη₀ : 0 < η₀) (hr₀ : 0 < r₀) (hX_closed : IsClosed X)
    (hC_ne : (barrierSafeSet g h).Nonempty) (hC_sub : barrierSafeSet g h ⊆ X)
    (hg_diff : ∀ z ∈ X, ∀ i, DifferentiableAt ℝ (g i) z)
    (hh_diff : ∀ z ∈ X, ∀ j, DifferentiableAt ℝ (h j) z)
    (hg_lie : ∀ z ∈ X, ∀ i, fderiv ℝ (g i) z (v z) ≤ -α * g i z)
    (hh_lie : ∀ z ∈ X, ∀ j, fderiv ℝ (h j) z (v z) = -α * h j z)
    (hK_bdd : Bornology.IsBounded {z ∈ X | barrierViolation g h z ≤ η₀})
    (hnhds : ∀ z ∈ X, infDist z (barrierSafeSet g h) < r₀ → barrierViolation g h z ≤ η₀) :
    IsSetAsympStableOn v X (barrierSafeSet g h) := by
  have hcont : ContinuousOn (barrierViolation g h) X := continuousOn_barrierViolation
    (fun i z hz ↦ (hg_diff z hz i).continuousAt.continuousWithinAt)
    (fun j z hz ↦ (hh_diff z hz j).continuousAt.continuousWithinAt)
  exact isSetAsympStableOn_barrierSafeSet_of_compact_sublevel hα hη₀ hr₀ hC_ne hC_sub hg_diff
    hh_diff hg_lie hh_lie (Metric.isCompact_of_isClosed_isBounded
      (hcont.preimage_isClosed_of_isClosed hX_closed isClosed_Iic) hK_bdd) hnhds

end BarrierSetStability

/-! ### Input-to-State Safety (ISSf) -/

section ISSf

variable {E ιIneq ιEq : Type*} {x : ℝ → E} {α D : ℝ}

/-- **Input-to-State Safety (ISSf) inequality barrier bound**. -/
theorem issf_barrier_bound {g : E → ℝ} {g' d : ℝ → ℝ}
    (hα : 0 < α) (hg_cont : ContinuousOn (g ∘ x) (Ici 0))
    (hg_deriv : ∀ s, 0 ≤ s → HasDerivWithinAt (g ∘ x) (g' s) (Ici s) s)
    (hg_le : ∀ s, 0 ≤ s → g' s ≤ -α * g (x s) + d s)
    (hd_le : ∀ s, 0 ≤ s → |d s| ≤ D) {t : ℝ} (ht : 0 ≤ t) :
    g (x t) ≤ max (g (x 0)) 0 * Real.exp (-α * t) + (D / α) * (1 - Real.exp (-α * t)) := by
  have haff : g (x t) ≤ g (x 0) * Real.exp (-α * t) + (D / α) * (1 - Real.exp (-α * t)) := by
    simpa only [Function.comp_def] using le_affine_exp_of_hasDerivWithinAt_le_nonneg hα hg_cont
      (fun s hs ↦ hg_deriv s hs)
      (fun s hs ↦ (hg_le s hs).trans (add_le_add_right ((abs_le.mp (hd_le s hs)).2) _)) ht
  exact haff.trans (add_le_add_left
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le) _)

/-- **Input-to-State Safety (ISSf) equality barrier bound**. -/
theorem issf_eqBarrier_bound {h : E → ℝ} {d : ℝ → ℝ}
    (hα : 0 < α) (hh_cont : ContinuousOn (h ∘ x) (Ici 0))
    (hh_deriv : ∀ s, 0 ≤ s → HasDerivWithinAt (h ∘ x) (-α * h (x s) + d s) (Ici s) s)
    (hd_le : ∀ s, 0 ≤ s → |d s| ≤ D) {t : ℝ} (ht : 0 ≤ t) :
    |h (x t)| ≤ |h (x 0)| * Real.exp (-α * t) + (D / α) * (1 - Real.exp (-α * t)) := by
  have hup : h (x t) ≤ h (x 0) * Real.exp (-α * t) + (D / α) * (1 - Real.exp (-α * t)) := by
    simpa only [Function.comp_def] using le_affine_exp_of_hasDerivWithinAt_le_nonneg hα hh_cont
      (fun s hs ↦ hh_deriv s hs)
      (fun s hs ↦ add_le_add_right ((abs_le.mp (hd_le s hs)).2) _) ht
  have hlow : -h (x t) ≤ -h (x 0) * Real.exp (-α * t) + (D / α) * (1 - Real.exp (-α * t)) :=
    le_affine_exp_of_hasDerivWithinAt_le_nonneg (V := fun u ↦ -h (x u))
      (V' := fun s ↦ -(-α * h (x s) + d s)) hα hh_cont.neg (fun s hs ↦ (hh_deriv s hs).neg)
      (fun s hs ↦ by linarith [(abs_le.mp (hd_le s hs)).1]) ht
  refine abs_le.mpr ⟨?_, ?_⟩
  · linarith [mul_le_mul_of_nonneg_right (neg_le_abs (h (x 0))) (Real.exp_pos (-α * t)).le]
  · linarith [mul_le_mul_of_nonneg_right (le_abs_self (h (x 0))) (Real.exp_pos (-α * t)).le]

/-- **ISSf thickening forward invariance** for `x 0 ∈ barrierThickening g h ε` and `D / α ≤ ε`. -/
theorem mem_barrierThickening_of_issf_of_mem_thickening {g : ιIneq → E → ℝ} {h : ιEq → E → ℝ}
    {g' : ιIneq → ℝ → ℝ} {dIneq : ιIneq → ℝ → ℝ} {dEq : ιEq → ℝ → ℝ} {ε : ℝ}
    (hα : 0 < α) (hε : D / α ≤ ε) (hx₀ : x 0 ∈ barrierThickening g h ε)
    (hg_cont : ∀ i, ContinuousOn (g i ∘ x) (Ici 0))
    (hg_deriv : ∀ i s, 0 ≤ s → HasDerivWithinAt (g i ∘ x) (g' i s) (Ici s) s)
    (hg_le : ∀ i s, 0 ≤ s → g' i s ≤ -α * g i (x s) + dIneq i s)
    (hdIneq : ∀ i s, 0 ≤ s → |dIneq i s| ≤ D)
    (hh_cont : ∀ j, ContinuousOn (h j ∘ x) (Ici 0))
    (hh_deriv : ∀ j s, 0 ≤ s → HasDerivWithinAt (h j ∘ x) (-α * h j (x s) + dEq j s) (Ici s) s)
    (hdEq : ∀ j s, 0 ≤ s → |dEq j s| ≤ D) {t : ℝ} (ht : 0 ≤ t) :
    x t ∈ barrierThickening g h ε := by
  have h1m : 0 ≤ 1 - Real.exp (-α * t) := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith))
  refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
  · have hε0 : 0 ≤ ε := (div_nonneg ((abs_nonneg _).trans (hdIneq i 0 le_rfl)) hα.le).trans hε
    have hbound := issf_barrier_bound hα (hg_cont i) (hg_deriv i) (hg_le i) (hdIneq i) ht
    have h1 := mul_le_mul_of_nonneg_right (max_le (hx₀.1 i) hε0) (Real.exp_pos (-α * t)).le
    linarith [mul_le_mul_of_nonneg_right hε h1m]
  · have hbound := issf_eqBarrier_bound hα (hh_cont j) (hh_deriv j) (hdEq j) ht
    have h1 := mul_le_mul_of_nonneg_right (hx₀.2 j) (Real.exp_pos (-α * t)).le
    linarith [mul_le_mul_of_nonneg_right hε h1m]

/-- **ISSf safety from the nominal safe set**: if `x 0 ∈ barrierSafeSet g h`, `0 < α`, and
`D / α ≤ ε`, then `x t ∈ barrierThickening g h ε` for all `0 ≤ t`. -/
theorem mem_barrierThickening_of_issf {g : ιIneq → E → ℝ} {h : ιEq → E → ℝ}
    {g' : ιIneq → ℝ → ℝ} {dIneq : ιIneq → ℝ → ℝ} {dEq : ιEq → ℝ → ℝ} {ε : ℝ}
    (hα : 0 < α) (hε : D / α ≤ ε) (hx₀ : x 0 ∈ barrierSafeSet g h)
    (hg_cont : ∀ i, ContinuousOn (g i ∘ x) (Ici 0))
    (hg_deriv : ∀ i s, 0 ≤ s → HasDerivWithinAt (g i ∘ x) (g' i s) (Ici s) s)
    (hg_le : ∀ i s, 0 ≤ s → g' i s ≤ -α * g i (x s) + dIneq i s)
    (hdIneq : ∀ i s, 0 ≤ s → |dIneq i s| ≤ D)
    (hh_cont : ∀ j, ContinuousOn (h j ∘ x) (Ici 0))
    (hh_deriv : ∀ j s, 0 ≤ s → HasDerivWithinAt (h j ∘ x) (-α * h j (x s) + dEq j s) (Ici s) s)
    (hdEq : ∀ j s, 0 ≤ s → |dEq j s| ≤ D) {t : ℝ} (ht : 0 ≤ t) :
    x t ∈ barrierThickening g h ε :=
  mem_barrierThickening_of_issf_of_mem_thickening hα hε
    ⟨fun i ↦ (hx₀.1 i).trans ((div_nonneg ((abs_nonneg _).trans (hdIneq i 0 le_rfl)) hα.le).trans
      hε), fun j ↦ by simp [hx₀.2 j, (div_nonneg ((abs_nonneg _).trans (hdEq j 0 le_rfl))
        hα.le).trans hε]⟩
    hg_cont hg_deriv hg_le hdIneq hh_cont hh_deriv hdEq ht

end ISSf

/-! ## 4. Concrete `[Nontrivial]` and `EuclideanSpace ℝ (Fin 2)` Witnesses -/

section Witnesses

/-- Positive witness separating class $\mathcal{K}$ from $\mathcal{K}_\infty$:
`r ↦ r / (1 + r)` belongs to `ODE.IsClassK`. -/
theorem isClassK_div_one_add : IsClassK (fun r : ℝ ↦ r / (1 + r)) := by
  refine ⟨continuousOn_id.div (continuousOn_const.add continuousOn_id)
    (fun _ hr ↦ by linarith [Set.mem_Ici.mp hr]), by norm_num, fun a ha b hb hab ↦ ?_⟩
  rw [div_lt_div_iff₀ (by linarith [Set.mem_Ici.mp ha]) (by linarith [Set.mem_Ici.mp hb])]
  nlinarith

/-- Negative witness separating class $\mathcal{K}$ from $\mathcal{K}_\infty$:
`r ↦ r / (1 + r)` is bounded by `1`, hence not in `ODE.IsClassKInf`. -/
theorem not_isClassKInf_div_one_add : ¬ IsClassKInf (fun r : ℝ ↦ r / (1 + r)) := fun h ↦ by
  obtain ⟨R, hR⟩ := Filter.eventually_atTop.mp (h.tendsto_atTop.eventually_ge_atTop (2 : ℝ))
  let x : ℝ := max R 0
  linarith [hR x (le_max_left R 0),
    (div_lt_one (show 0 < 1 + x by linarith [le_max_right R 0])).mpr
      (by linarith [le_max_right R 0])]

/-- Negative witness for `ODE.IsClassKL`: `(r, t) ↦ r` does not decay as `t → +∞`. -/
theorem not_isClassKL_const_time : ¬ IsClassKL (fun r _ : ℝ ↦ r) := fun h ↦ by
  have h0 : (1 : ℝ) = 0 := tendsto_nhds_unique tendsto_const_nhds (h.tendsto_right zero_le_one)
  norm_num at h0

private abbrev E2 := EuclideanSpace ℝ (Fin 2)

private noncomputable def p₀ : E2 →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 2)

private noncomputable def p₁ : E2 →L[ℝ] ℝ := EuclideanSpace.proj (1 : Fin 2)

private noncomputable def g2 : Unit → E2 → ℝ := fun _ ↦ p₀

private noncomputable def h2 : Unit → E2 → ℝ := fun _ ↦ p₁

private noncomputable def planarStepCurve (α D : ℝ) (t : ℝ) : E2 :=
  ((D / α) * (1 - Real.exp (-α * t))) •
    (EuclideanSpace.single (0 : Fin 2) (1 : ℝ) + EuclideanSpace.single (1 : Fin 2) (1 : ℝ))

private lemma zero_mem_barrierSafeSet_g2_h2 : (0 : E2) ∈ barrierSafeSet g2 h2 :=
  ⟨fun _ ↦ by simp [g2, p₀], fun _ ↦ by simp [h2, p₁]⟩

private lemma planarStepCurve_apply (α D : ℝ) (i : Fin 2) (t : ℝ) :
    planarStepCurve α D t i = (D / α) * (1 - Real.exp (-α * t)) := by
  fin_cases i <;> simp [planarStepCurve]

private lemma planarStepCurve_zero_mem (α D : ℝ) :
    planarStepCurve α D 0 ∈ barrierSafeSet g2 h2 := by
  have h0 : planarStepCurve α D 0 = 0 := by simp [planarStepCurve]
  rw [h0]; exact zero_mem_barrierSafeSet_g2_h2

private lemma hasDerivWithinAt_stepScalar {α D : ℝ} (hα : 0 < α) (s : ℝ) :
    HasDerivWithinAt (fun t : ℝ ↦ (D / α) * (1 - Real.exp (-α * t)))
      (-α * ((D / α) * (1 - Real.exp (-α * s))) + D) (Ici s) s := by
  have h1 : HasDerivAt (fun t : ℝ ↦ Real.exp (-α * t)) ((-α) * Real.exp (-α * s)) s := by
    simpa [mul_comm] using ((hasDerivAt_id s).const_mul (-α)).exp
  exact (((h1.const_sub (1 : ℝ)).const_mul (D / α)).hasDerivWithinAt).congr_deriv
    (by field_simp [hα.ne']; ring)

/-- **Active `EuclideanSpace ℝ (Fin 2)` VCBF, exponential set-stability, and ISSf witness**. -/
private theorem exists_vcbf_invariance_and_issf_witness_fin_two :
    ∃ (F₀ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (B : Fin 2 → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (g : Unit → EuclideanSpace ℝ (Fin 2) → ℝ) (h : Unit → EuclideanSpace ℝ (Fin 2) → ℝ)
      (k : EuclideanSpace ℝ (Fin 2) → Fin 2 → ℝ),
      IsVectorControlBarrier F₀ B g h 1 univ univ ∧
      (∀ z, k z ∈ cbfInputSet F₀ B g h 1 univ z) ∧
      IsForwardInvariant (fun z ↦ controlAffineField F₀ B (k z) z) (barrierSafeSet g h) ∧
      IsSetExpStableOn (fun z ↦ controlAffineField F₀ B (k z) z) univ (barrierSafeSet g h) ∧
      ∀ ε > (0 : ℝ), ∃ x : ℝ → EuclideanSpace ℝ (Fin 2),
        x 0 ∈ barrierSafeSet g h ∧ ∀ t, 0 ≤ t → x t ∈ barrierThickening g h ε := by
  let F₀ : E2 → E2 := fun _ ↦ 0
  let B : Fin 2 → E2 → E2 := fun ℓ _ ↦ EuclideanSpace.single ℓ (1 : ℝ)
  let k : E2 → Fin 2 → ℝ := fun z ℓ ↦ -z ℓ
  have hclosed : ∀ z : E2, controlAffineField F₀ B (k z) z = -z := fun z ↦ by
    ext i
    change (0 + ∑ ℓ : Fin 2, (-z.ofLp ℓ) • EuclideanSpace.single ℓ (1 : ℝ)).ofLp i = -z.ofLp i
    rw [zero_add, Fin.sum_univ_two]
    change (-z.ofLp 0) * (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)).ofLp i +
      (-z.ofLp 1) * (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)).ofLp i = -z.ofLp i
    fin_cases i <;> simp
  have hk_mem : ∀ z : E2, k z ∈ cbfInputSet F₀ B g2 h2 1 univ z := fun z ↦
    ⟨mem_univ _, fun _ ↦ by
      rw [show g2 () = ⇑p₀ from rfl, p₀.hasFDerivAt.fderiv, hclosed]; change -(z 0) ≤ -1 * z 0
      linarith,
    fun _ ↦ by
      rw [show h2 () = ⇑p₁ from rfl, p₁.hasFDerivAt.fderiv, hclosed]; change -(z 1) = -1 * z 1
      linarith⟩
  have hvcbf : IsVectorControlBarrier F₀ B g2 h2 1 univ univ :=
    ⟨zero_lt_one, fun _ _ ↦ ⟨fun _ ↦ p₀.differentiableAt, fun _ ↦ p₁.differentiableAt⟩,
      fun z _ ↦ ⟨k z, hk_mem z⟩⟩
  have hhoff : ∀ z : E2, infDist z (barrierSafeSet g2 h2) ≤ barrierViolation g2 h2 z := fun z ↦ by
    let p : E2 := (min (z 0) 0) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
    have hp_mem : p ∈ barrierSafeSet g2 h2 :=
      ⟨fun _ ↦ by change p 0 ≤ 0; simp [p], fun _ ↦ by change p 1 = 0; simp [p]⟩
    have h0 : |z.ofLp 0 - p.ofLp 0| = max (z.ofLp 0) 0 := by
      have hp0 : p.ofLp 0 = min (z.ofLp 0) 0 := by simp [p]
      rw [hp0]; rcases le_total (z.ofLp 0) 0 with hle | hge
      · rw [min_eq_left hle, max_eq_right hle, sub_self, abs_zero]
      · rw [min_eq_right hge, max_eq_left hge, sub_zero, abs_of_nonneg hge]
    have hdist_le : dist z p ≤ max (z.ofLp 0) 0 + |z.ofLp 1| := by
      rw [dist_eq_norm]
      refine le_of_sq_le_sq ?_ (add_nonneg (le_max_right _ _) (abs_nonneg _))
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      change |z.ofLp 0 - p.ofLp 0| ^ 2 + |z.ofLp 1 - p.ofLp 1| ^ 2 ≤ _
      rw [h0, show |z.ofLp 1 - p.ofLp 1| = |z.ofLp 1| by simp [p]]
      nlinarith [le_max_right (z.ofLp 0) 0, abs_nonneg (z.ofLp 1)]
    exact (infDist_le_dist_of_mem hp_mem).trans (hdist_le.trans_eq <| by
      rw [barrierViolation_apply]; simp only [Fintype.sum_unique]; rfl)
  have hupper : ∀ z : E2, barrierViolation g2 h2 z ≤ 2 * infDist z (barrierSafeSet g2 h2) :=
    fun z ↦ by
      have hdiv : barrierViolation g2 h2 z / 2 ≤ infDist z (barrierSafeSet g2 h2) :=
        (le_infDist ⟨0, zero_mem_barrierSafeSet_g2_h2⟩).mpr fun p hp ↦ by
          have hp0 : p.ofLp 0 ≤ 0 := hp.1 (); have hp1 : p.ofLp 1 = 0 := hp.2 ()
          have hcoord0 : max (z.ofLp 0) 0 ≤ ‖z - p‖ := max_le (by
            have hle : |z.ofLp 0 - p.ofLp 0| ≤ ‖z - p‖ := PiLp.norm_apply_le (z - p) (0 : Fin 2)
            linarith [(abs_le.mp hle).2]) (norm_nonneg _)
          have hcoord1 : |z.ofLp 1| ≤ ‖z - p‖ := by
            have hle : |z.ofLp 1 - p.ofLp 1| ≤ ‖z - p‖ := PiLp.norm_apply_le (z - p) (1 : Fin 2)
            rwa [hp1, sub_zero] at hle
          have hveq : barrierViolation g2 h2 z = max (z.ofLp 0) 0 + |z.ofLp 1| := by
            rw [barrierViolation_apply]; simp only [Fintype.sum_unique]; rfl
          rw [hveq, dist_eq_norm]; linarith
      linarith
  refine ⟨F₀, B, g2, h2, k, hvcbf, hk_mem,
    isForwardInvariantOn_barrierSafeSet_of_cbf hvcbf fun z _ ↦ hk_mem z,
    isSetExpStableOn_barrierSafeSet_of_hoffman (r₀ := 1) (L := 1) (M := 2) zero_lt_one zero_lt_one
      zero_lt_one zero_lt_two (fun _ _ _ ↦ p₀.differentiableAt) (fun _ _ _ ↦ p₁.differentiableAt)
      (fun z _ i ↦ (hk_mem z).2.1 i) (fun z _ j ↦ (hk_mem z).2.2 j)
      (fun z _ _ ↦ by simpa using hhoff z) (fun z _ _ ↦ hupper z), fun ε hε ↦ ?_⟩
  refine ⟨planarStepCurve 1 ε, planarStepCurve_zero_mem 1 ε, fun t ht ↦
    mem_barrierThickening_of_issf (α := 1) (D := ε)
      (g' := fun _ s ↦ -1 * ((ε / 1) * (1 - Real.exp (-1 * s))) + ε)
      (dIneq := fun _ _ ↦ ε) (dEq := fun _ _ ↦ ε) zero_lt_one (by simp)
      (planarStepCurve_zero_mem 1 ε)
      (fun _ ↦ by
        rw [show g2 () ∘ planarStepCurve 1 ε = _ from funext (planarStepCurve_apply 1 ε 0)]
        exact Continuous.continuousOn (by fun_prop))
      (fun _ s _ ↦ by
        rw [show g2 () ∘ planarStepCurve 1 ε = _ from funext (planarStepCurve_apply 1 ε 0)]
        exact hasDerivWithinAt_stepScalar zero_lt_one s)
      (fun _ s _ ↦ by
        rw [show g2 () (planarStepCurve 1 ε s) = _ from planarStepCurve_apply 1 ε 0 s])
      (fun _ _ _ ↦ by simp [abs_of_pos hε])
      (fun _ ↦ by
        rw [show h2 () ∘ planarStepCurve 1 ε = _ from funext (planarStepCurve_apply 1 ε 1)]
        exact Continuous.continuousOn (by fun_prop))
      (fun _ s _ ↦ by
        rw [show h2 () ∘ planarStepCurve 1 ε = _ from funext (planarStepCurve_apply 1 ε 1),
          show h2 () (planarStepCurve 1 ε s) = _ from planarStepCurve_apply 1 ε 1 s]
        exact hasDerivWithinAt_stepScalar zero_lt_one s)
      (fun _ _ _ ↦ by simp [abs_of_pos hε]) ht⟩

/-- **Sharpness witness for `0 < α` in barrier attraction**: at `α = 0`, `v = 0` preserves forward
invariance of `barrierSafeSet g h` on `EuclideanSpace ℝ (Fin 2)` yet fails set asymptotic
stability. -/
theorem not_isSetAsympStableOn_barrierSafeSet_of_nonpos_alpha :
    ∃ (v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (g : Unit → EuclideanSpace ℝ (Fin 2) → ℝ) (h : Unit → EuclideanSpace ℝ (Fin 2) → ℝ),
      (∀ z, fderiv ℝ (g ()) z (v z) ≤ -(0 : ℝ) * g () z) ∧
      (∀ z, fderiv ℝ (h ()) z (v z) = -(0 : ℝ) * h () z) ∧
      IsForwardInvariant v (barrierSafeSet g h) ∧
      ¬ IsSetAsympStableOn v univ (barrierSafeSet g h) := by
  let v : E2 → E2 := fun _ ↦ 0
  refine ⟨v, g2, h2, fun _ ↦ by simp [v], fun _ ↦ by simp [v],
    isForwardInvariantOn_barrierSafeSet_of_fderiv (α := 0)
      (fun _ _ _ ↦ p₀.differentiableAt) (fun _ _ _ ↦ p₁.differentiableAt)
      (fun _ _ _ ↦ by simp [v]) (fun _ _ _ ↦ by simp [v]), fun hasymp ↦ ?_⟩
  obtain ⟨_, δ₀, hδ₀, hattr⟩ := hasymp
  let x₀ : E2 := (δ₀ / 2) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  have hdist_lt : infDist x₀ (barrierSafeSet g2 h2) < δ₀ := by
    calc infDist x₀ (barrierSafeSet g2 h2) ≤ dist x₀ 0 :=
          infDist_le_dist_of_mem zero_mem_barrierSafeSet_g2_h2
      _ = δ₀ / 2 := by
          rw [dist_zero_right, norm_smul, Real.norm_of_nonneg (half_pos hδ₀).le,
            PiLp.norm_single, norm_one, mul_one]
      _ < δ₀ := half_lt_self hδ₀
  have hdist_ge : δ₀ / 2 ≤ infDist x₀ (barrierSafeSet g2 h2) :=
    (le_infDist ⟨0, zero_mem_barrierSafeSet_g2_h2⟩).mpr fun p hp ↦ by
      have hp0 : p.ofLp 0 ≤ 0 := hp.1 ()
      have hle : |x₀.ofLp 0 - p.ofLp 0| ≤ ‖x₀ - p‖ := PiLp.norm_apply_le (x₀ - p) (0 : Fin 2)
      have hx₀0 : x₀.ofLp 0 = δ₀ / 2 := by simp [x₀]
      rw [dist_eq_norm]; linarith [(abs_le.mp hle).2]
  have hsol : IsGlobalForwardODESol v univ x₀ (fun _ ↦ x₀) :=
    ⟨rfl, fun _ _ ↦ mem_univ _, fun t _ ↦ hasDerivWithinAt_const t (Ici 0) x₀⟩
  linarith [tendsto_nhds_unique tendsto_const_nhds
    (hattr x₀ (mem_univ _) hdist_lt (fun _ ↦ x₀) hsol)]

/-- **Sharpness witness for the ISSf threshold `D / α ≤ ε`**: for any `0 < α` and `D > α * ε`, a
disturbed trajectory on `EuclideanSpace ℝ (Fin 2)` exits `barrierThickening g h ε` in finite
time. -/
theorem exists_exit_barrierThickening_of_disturbance_gt {α D ε : ℝ}
    (hα : 0 < α) (hgt : α * ε < D) :
    ∃ (g : Unit → EuclideanSpace ℝ (Fin 2) → ℝ) (h : Unit → EuclideanSpace ℝ (Fin 2) → ℝ)
      (x : ℝ → EuclideanSpace ℝ (Fin 2)),
      x 0 ∈ barrierSafeSet g h ∧
      (∀ s, 0 ≤ s → HasDerivWithinAt (g () ∘ x) (-α * g () (x s) + D) (Ici s) s) ∧
      (∀ s, 0 ≤ s → HasDerivWithinAt (h () ∘ x) (-α * h () (x s) + D) (Ici s) s) ∧
      ∃ t ≥ (0 : ℝ), x t ∉ barrierThickening g h ε := by
  have hexp : Tendsto (fun t : ℝ ↦ Real.exp (-α * t)) atTop (𝓝 0) := by
    simpa only [one_mul] using tendsto_mul_exp_neg_atTop 1 hα
  have hlim : Tendsto (fun t : ℝ ↦ (D / α) * (1 - Real.exp (-α * t))) atTop (𝓝 (D / α)) := by
    simpa only [sub_zero, mul_one] using
      ((tendsto_const_nhds (x := (1 : ℝ))).sub hexp).const_mul (D / α)
  have hDα_gt : ε < D / α := (lt_div_iff₀ hα).mpr (by linarith)
  obtain ⟨T, hT⟩ := Filter.eventually_atTop.mp (hlim.eventually (Ioi_mem_nhds hDα_gt))
  refine ⟨g2, h2, planarStepCurve α D, planarStepCurve_zero_mem α D, fun s _ ↦ ?_, fun s _ ↦ ?_,
    max T 0, le_max_right T 0, fun hmem ↦ ?_⟩
  · rw [show g2 () ∘ planarStepCurve α D = _ from funext (planarStepCurve_apply α D 0),
      show g2 () (planarStepCurve α D s) = _ from planarStepCurve_apply α D 0 s]
    exact hasDerivWithinAt_stepScalar hα s
  · rw [show h2 () ∘ planarStepCurve α D = _ from funext (planarStepCurve_apply α D 1),
      show h2 () (planarStepCurve α D s) = _ from planarStepCurve_apply α D 1 s]
    exact hasDerivWithinAt_stepScalar hα s
  · have hle : g2 () (planarStepCurve α D (max T 0)) ≤ ε := hmem.1 ()
    rw [show g2 () (planarStepCurve α D (max T 0)) = _ from planarStepCurve_apply α D 0 (max T 0)]
      at hle
    linarith [hT (max T 0) (le_max_left T 0)]

end Witnesses

end ODE

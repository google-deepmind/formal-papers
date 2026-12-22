module

public import PaperLib.Analysis.TimeScales.DynamicCalculus
public import Mathlib.Analysis.SpecialFunctions.Complex.Log

import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Regressive Functions and Generalized Exponential on Time Scales

Foundational development of regressive calculus, the Hilger circle group, the cylinder
transformation, the generalized exponential function $e_p(t, s)$, exponential decay bounds, and
canonical specializations on `TimeScale.real` and `TimeScale.int`:

1. **Regressive & positively regressive functions**: `TimeScale.IsRegressive`,
   `TimeScale.IsPosRegressive`, Hilger circle operations `circlePlus`, `circleNeg`, `circleMinus`,
   and group/closure properties on `IsRegressive` and `IsPosRegressive`.
2. **Cylinder transformation & generalized exponential**: `TimeScale.cylinderTransform`,
   `TimeScale.cylinderTransformC`, `TimeScale.timeScaleExp`, `TimeScale.timeScaleExpC`, IVP
   characterization `hasDeltaDerivAt_timeScaleExp`, uniqueness, semigroup law, `circleNeg`
   inversion, decay bounds for `α > 0`, and $\Delta$-integral evaluation of $e_{\ominus\alpha}$.
3. **Canonical specializations**: explicit reductions to `Real.exp` on `TimeScale.real`
   (`TimeScale.timeScaleExp_real_eq`, `TimeScale.timeScaleExp_real_const`) and discrete products /
   powers on `TimeScale.int` (`TimeScale.timeScaleExp_int_eq`, `TimeScale.timeScaleExp_int_const`).

## References

* Abdul Awal Hadi Ahmed, Bipan Hazarika, *On Abstract Nonlinear Integro-Dynamic Equations in
  Time Scale*, arXiv:2404.11616 (2024) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Set Metric
open scoped Topology

namespace TimeScale

/-! ### 1. Regressive Functions and Hilger Circle Operations -/

section Regressive

/-- A function `p : ℝ → ℝ` is *regressive* on `𝕋` (`p ∈ ℛ(𝕋)`) if it is `rd`-continuous on `𝕋`
and satisfies `1 + 𝕋.mu t * p t ≠ 0` at every `t ∈ 𝕋.kappaTop`. -/
@[expose] def IsRegressive (𝕋 : TimeScale) (p : ℝ → ℝ) : Prop :=
  𝕋.IsRdContinuous p ∧ ∀ t ∈ 𝕋.kappaTop, 1 + 𝕋.mu t * p t ≠ 0

/-- A function `p : ℝ → ℝ` is *positively regressive* on `𝕋` (`p ∈ ℛ⁺(𝕋)`) if it is
`rd`-continuous on `𝕋` and satisfies `0 < 1 + 𝕋.mu t * p t` at every `t ∈ 𝕋.kappaTop`. -/
@[expose] def IsPosRegressive (𝕋 : TimeScale) (p : ℝ → ℝ) : Prop :=
  𝕋.IsRdContinuous p ∧ ∀ t ∈ 𝕋.kappaTop, 0 < 1 + 𝕋.mu t * p t

/-- Definitional expansion of `TimeScale.IsRegressive`. -/
theorem isRegressive_def (𝕋 : TimeScale) (p : ℝ → ℝ) :
    𝕋.IsRegressive p = (𝕋.IsRdContinuous p ∧ ∀ t ∈ 𝕋.kappaTop, 1 + 𝕋.mu t * p t ≠ 0) :=
  rfl

/-- Definitional expansion of `TimeScale.IsPosRegressive`. -/
theorem isPosRegressive_def (𝕋 : TimeScale) (p : ℝ → ℝ) :
    𝕋.IsPosRegressive p = (𝕋.IsRdContinuous p ∧ ∀ t ∈ 𝕋.kappaTop, 0 < 1 + 𝕋.mu t * p t) :=
  rfl

@[simp]
theorem isRegressive_iff {𝕋 : TimeScale} {p : ℝ → ℝ} :
    𝕋.IsRegressive p ↔ 𝕋.IsRdContinuous p ∧ ∀ t ∈ 𝕋.kappaTop, 1 + 𝕋.mu t * p t ≠ 0 :=
  Iff.rfl

@[simp]
theorem isPosRegressive_iff {𝕋 : TimeScale} {p : ℝ → ℝ} :
    𝕋.IsPosRegressive p ↔ 𝕋.IsRdContinuous p ∧ ∀ t ∈ 𝕋.kappaTop, 0 < 1 + 𝕋.mu t * p t :=
  Iff.rfl

theorem IsPosRegressive.isRegressive {𝕋 : TimeScale} {p : ℝ → ℝ} (hp : 𝕋.IsPosRegressive p) :
    𝕋.IsRegressive p :=
  ⟨hp.1, fun t ht ↦ (hp.2 t ht).ne'⟩

theorem IsPosRegressive.isRdContinuous {𝕋 : TimeScale} {p : ℝ → ℝ} (hp : 𝕋.IsPosRegressive p) :
    𝕋.IsRdContinuous p :=
  hp.1

theorem IsRegressive.isRdContinuous {𝕋 : TimeScale} {p : ℝ → ℝ} (hp : 𝕋.IsRegressive p) :
    𝕋.IsRdContinuous p :=
  hp.1

/-- On all of `𝕋`, `1 + 𝕋.mu t * p t ≠ 0` whenever `p` is regressive on `𝕋`. -/
theorem IsRegressive.one_add_mu_mul_ne_zero {𝕋 : TimeScale} {p : ℝ → ℝ}
    (hp : 𝕋.IsRegressive p) {t : ℝ} (ht : t ∈ 𝕋) : 1 + 𝕋.mu t * p t ≠ 0 := by
  by_cases hkt : t ∈ 𝕋.kappaTop
  · exact hp.2 t hkt
  · have hmu : 𝕋.mu t = 0 := by
      rw [mu_def, sigma_eq_self_of_not_exists (fun ⟨s, hs, hts⟩ ↦ hkt ⟨ht, Or.inl ⟨s, hs, hts⟩⟩),
        sub_self]
    simp [hmu]

/-- On all of `𝕋`, `0 < 1 + 𝕋.mu t * p t` whenever `p` is positively regressive on `𝕋`. -/
theorem IsPosRegressive.one_add_mu_mul_pos {𝕋 : TimeScale} {p : ℝ → ℝ}
    (hp : 𝕋.IsPosRegressive p) {t : ℝ} (ht : t ∈ 𝕋) : 0 < 1 + 𝕋.mu t * p t := by
  by_cases hkt : t ∈ 𝕋.kappaTop
  · exact hp.2 t hkt
  · have hmu : 𝕋.mu t = 0 := by
      rw [mu_def, sigma_eq_self_of_not_exists (fun ⟨s, hs, hts⟩ ↦ hkt ⟨ht, Or.inl ⟨s, hs, hts⟩⟩),
        sub_self]
    simp [hmu]

/-- Every nonnegative `rd`-continuous function on `𝕋` is positively regressive. -/
theorem isPosRegressive_of_nonneg {𝕋 : TimeScale} {p : ℝ → ℝ}
    (hp : 𝕋.IsRdContinuous p) (hnn : ∀ t ∈ 𝕋, 0 ≤ p t) : 𝕋.IsPosRegressive p :=
  ⟨hp, fun t ht ↦ by linarith [mul_nonneg (𝕋.mu_nonneg t) (hnn t ht.1)]⟩

/-- Every nonnegative constant is positively regressive on any time scale. -/
theorem isPosRegressive_const_nonneg (𝕋 : TimeScale) {c : ℝ} (hc : 0 ≤ c) :
    𝕋.IsPosRegressive (fun _ ↦ c) :=
  isPosRegressive_of_nonneg (isRdContinuous_const 𝕋 c) fun _ _ ↦ hc

/-- Hilger circle addition `(p ⊕ q)(t) = p(t) + q(t) + μ(t) p(t) q(t)`. -/
@[expose] noncomputable def circlePlus (𝕋 : TimeScale) (p q : ℝ → ℝ) (t : ℝ) : ℝ :=
  p t + q t + 𝕋.mu t * p t * q t

/-- Hilger circle negation `(⊖p)(t) = -p(t) / (1 + μ(t) p(t))`. -/
@[expose] noncomputable def circleNeg (𝕋 : TimeScale) (p : ℝ → ℝ) (t : ℝ) : ℝ :=
  -(p t) / (1 + 𝕋.mu t * p t)

/-- Hilger circle subtraction `(p ⊖ q)(t) = (p(t) - q(t)) / (1 + μ(t) q(t))`. -/
@[expose] noncomputable def circleMinus (𝕋 : TimeScale) (p q : ℝ → ℝ) (t : ℝ) : ℝ :=
  (p t - q t) / (1 + 𝕋.mu t * q t)

theorem circlePlus_def (𝕋 : TimeScale) (p q : ℝ → ℝ) (t : ℝ) :
    𝕋.circlePlus p q t = p t + q t + 𝕋.mu t * p t * q t := rfl

theorem circleNeg_def (𝕋 : TimeScale) (p : ℝ → ℝ) (t : ℝ) :
    𝕋.circleNeg p t = -(p t) / (1 + 𝕋.mu t * p t) := rfl

theorem circleMinus_def (𝕋 : TimeScale) (p q : ℝ → ℝ) (t : ℝ) :
    𝕋.circleMinus p q t = (p t - q t) / (1 + 𝕋.mu t * q t) := rfl

theorem circlePlus_comm (𝕋 : TimeScale) (p q : ℝ → ℝ) (t : ℝ) :
    𝕋.circlePlus p q t = 𝕋.circlePlus q p t := by
  simp only [circlePlus_def]; ring

theorem circlePlus_zero (𝕋 : TimeScale) (p : ℝ → ℝ) (t : ℝ) :
    𝕋.circlePlus p (fun _ ↦ 0) t = p t := by
  simp [circlePlus_def]

theorem zero_circlePlus (𝕋 : TimeScale) (p : ℝ → ℝ) (t : ℝ) :
    𝕋.circlePlus (fun _ ↦ 0) p t = p t := by
  simp [circlePlus_def]

theorem circlePlus_assoc (𝕋 : TimeScale) (p q r : ℝ → ℝ) (t : ℝ) :
    𝕋.circlePlus (𝕋.circlePlus p q) r t = 𝕋.circlePlus p (𝕋.circlePlus q r) t := by
  simp only [circlePlus_def]; ring

theorem one_add_mu_mul_circlePlus (𝕋 : TimeScale) (p q : ℝ → ℝ) (t : ℝ) :
    1 + 𝕋.mu t * 𝕋.circlePlus p q t = (1 + 𝕋.mu t * p t) * (1 + 𝕋.mu t * q t) := by
  simp only [circlePlus_def]; ring

theorem one_add_mu_mul_circleNeg {𝕋 : TimeScale} {p : ℝ → ℝ} {t : ℝ}
    (h : 1 + 𝕋.mu t * p t ≠ 0) :
    1 + 𝕋.mu t * 𝕋.circleNeg p t = (1 + 𝕋.mu t * p t)⁻¹ := by
  rw [circleNeg_def]
  field_simp [h]
  ring

theorem circlePlus_circleNeg {𝕋 : TimeScale} {p : ℝ → ℝ} {t : ℝ}
    (h : 1 + 𝕋.mu t * p t ≠ 0) :
    𝕋.circlePlus p (𝕋.circleNeg p) t = 0 := by
  rw [circlePlus_def, circleNeg_def, div_eq_mul_inv]
  calc p t + (-p t) * (1 + 𝕋.mu t * p t)⁻¹ + 𝕋.mu t * p t * ((-p t) * (1 + 𝕋.mu t * p t)⁻¹)
      = p t * (1 - (1 + 𝕋.mu t * p t) * (1 + 𝕋.mu t * p t)⁻¹) := by ring
    _ = 0 := by rw [mul_inv_cancel₀ h, sub_self, mul_zero]

theorem circleNeg_circleNeg {𝕋 : TimeScale} {p : ℝ → ℝ} {t : ℝ}
    (h : 1 + 𝕋.mu t * p t ≠ 0) :
    𝕋.circleNeg (𝕋.circleNeg p) t = p t := by
  rw [circleNeg_def, one_add_mu_mul_circleNeg h, circleNeg_def, div_inv_eq_mul, neg_div, neg_neg,
    div_mul_cancel₀ _ h]

theorem circleMinus_eq_circlePlus_circleNeg {𝕋 : TimeScale} {p q : ℝ → ℝ} {t : ℝ}
    (h : 1 + 𝕋.mu t * q t ≠ 0) :
    𝕋.circleMinus p q t = 𝕋.circlePlus p (𝕋.circleNeg q) t := by
  rw [circleMinus_def, circlePlus_def, circleNeg_def, div_eq_mul_inv, div_eq_mul_inv]
  have hc : (1 + 𝕋.mu t * q t) * (1 + 𝕋.mu t * q t)⁻¹ = 1 := mul_inv_cancel₀ h
  linear_combination p t * hc

theorem IsRegressive.circlePlus {𝕋 : TimeScale} {p q : ℝ → ℝ}
    (hp : 𝕋.IsRegressive p) (hq : 𝕋.IsRegressive q) :
    𝕋.IsRegressive (𝕋.circlePlus p q) := by
  refine ⟨?_, fun t ht ↦ ?_⟩
  · exact (hp.1.add hq.1).add (((𝕋.isRdContinuous_mu).mul hp.1).mul hq.1)
  · rw [one_add_mu_mul_circlePlus]
    exact mul_ne_zero (hp.2 t ht) (hq.2 t ht)

theorem IsPosRegressive.circlePlus {𝕋 : TimeScale} {p q : ℝ → ℝ}
    (hp : 𝕋.IsPosRegressive p) (hq : 𝕋.IsPosRegressive q) :
    𝕋.IsPosRegressive (𝕋.circlePlus p q) := by
  refine ⟨?_, fun t ht ↦ ?_⟩
  · exact (hp.1.add hq.1).add (((𝕋.isRdContinuous_mu).mul hp.1).mul hq.1)
  · rw [one_add_mu_mul_circlePlus]
    exact mul_pos (hp.2 t ht) (hq.2 t ht)

theorem IsRegressive.circleNeg {𝕋 : TimeScale} {p : ℝ → ℝ} (hp : 𝕋.IsRegressive p) :
    𝕋.IsRegressive (𝕋.circleNeg p) := by
  refine ⟨?_, fun t ht ↦ ?_⟩
  · have hden : 𝕋.IsRdContinuous (fun s ↦ 1 + 𝕋.mu s * p s) :=
      (isRdContinuous_const 𝕋 1).add (𝕋.isRdContinuous_mu.mul hp.1)
    refine hp.1.neg.div hden (fun t ht ↦ hp.one_add_mu_mul_ne_zero ht) fun t ht ↦ ?_
    obtain ⟨l, hl⟩ := hp.1.2 t ht
    refine ⟨1, one_ne_zero, ?_⟩
    simpa using tendsto_const_nhds.add ((mu_tendsto_zero_of_isLeftDense ht).mul hl)
  · rw [one_add_mu_mul_circleNeg (hp.2 t ht)]
    exact inv_ne_zero (hp.2 t ht)

theorem IsPosRegressive.circleNeg {𝕋 : TimeScale} {p : ℝ → ℝ} (hp : 𝕋.IsPosRegressive p) :
    𝕋.IsPosRegressive (𝕋.circleNeg p) := by
  refine ⟨hp.isRegressive.circleNeg.1, fun t ht ↦ ?_⟩
  rw [one_add_mu_mul_circleNeg (hp.2 t ht).ne']
  exact inv_pos.mpr (hp.2 t ht)

theorem IsRegressive.circleMinus {𝕋 : TimeScale} {p q : ℝ → ℝ}
    (hp : 𝕋.IsRegressive p) (hq : 𝕋.IsRegressive q) :
    𝕋.IsRegressive (𝕋.circleMinus p q) := by
  refine ⟨?_, fun t ht ↦ ?_⟩
  · have hden : 𝕋.IsRdContinuous (fun s ↦ 1 + 𝕋.mu s * q s) :=
      (isRdContinuous_const 𝕋 1).add (𝕋.isRdContinuous_mu.mul hq.1)
    refine (hp.1.sub hq.1).div hden (fun t ht ↦ hq.one_add_mu_mul_ne_zero ht) fun t ht ↦ ?_
    obtain ⟨l, hl⟩ := hq.1.2 t ht
    refine ⟨1, one_ne_zero, ?_⟩
    simpa using tendsto_const_nhds.add ((mu_tendsto_zero_of_isLeftDense ht).mul hl)
  · rw [circleMinus_eq_circlePlus_circleNeg (hq.2 t ht), one_add_mu_mul_circlePlus,
      one_add_mu_mul_circleNeg (hq.2 t ht)]
    exact mul_ne_zero (hp.2 t ht) (inv_ne_zero (hq.2 t ht))

theorem IsPosRegressive.circleMinus {𝕋 : TimeScale} {p q : ℝ → ℝ}
    (hp : 𝕋.IsPosRegressive p) (hq : 𝕋.IsPosRegressive q) :
    𝕋.IsPosRegressive (𝕋.circleMinus p q) := by
  refine ⟨(hp.isRegressive.circleMinus hq.isRegressive).1, fun t ht ↦ ?_⟩
  rw [circleMinus_eq_circlePlus_circleNeg (hq.2 t ht).ne', one_add_mu_mul_circlePlus,
    one_add_mu_mul_circleNeg (hq.2 t ht).ne']
  exact mul_pos (hp.2 t ht) (inv_pos.mpr (hq.2 t ht))

end Regressive

/-! ### 2. Cylinder Transformation and Generalized Exponential -/

section GeneralizedExponential

/-- Real-valued cylinder transformation $\xi_h(x) = \frac{1}{h} \log(1 + h x)$ for `h ≠ 0` and
$\xi_0(x) = x$. -/
@[expose] noncomputable def cylinderTransform (h x : ℝ) : ℝ :=
  if h = 0 then x else (1 / h) * Real.log (1 + h * x)

/-- Complex-valued Hilger cylinder transformation
$\xi_h(z) = \frac{1}{h} \mathrm{Log}(1 + h z)$ for `h ≠ 0` and $\xi_0(z) = z$. -/
@[expose] noncomputable def cylinderTransformC (h : ℝ) (z : ℂ) : ℂ :=
  if h = 0 then z else (1 / (h : ℂ)) * Complex.log (1 + (h : ℂ) * z)

theorem cylinderTransform_def (h x : ℝ) :
    cylinderTransform h x = if h = 0 then x else (1 / h) * Real.log (1 + h * x) :=
  rfl

theorem cylinderTransformC_def (h : ℝ) (z : ℂ) :
    cylinderTransformC h z =
      if h = 0 then z else (1 / (h : ℂ)) * Complex.log (1 + (h : ℂ) * z) :=
  rfl

@[simp]
theorem cylinderTransform_zero (x : ℝ) : cylinderTransform 0 x = x := by
  simp [cylinderTransform_def]

theorem cylinderTransform_of_ne_zero {h : ℝ} (hh : h ≠ 0) (x : ℝ) :
    cylinderTransform h x = (1 / h) * Real.log (1 + h * x) := by
  simp [cylinderTransform_def, hh]

@[simp]
theorem cylinderTransformC_zero (z : ℂ) : cylinderTransformC 0 z = z := by
  simp [cylinderTransformC_def]

theorem cylinderTransformC_of_ne_zero {h : ℝ} (hh : h ≠ 0) (z : ℂ) :
    cylinderTransformC h z = (1 / (h : ℂ)) * Complex.log (1 + (h : ℂ) * z) := by
  simp [cylinderTransformC_def, hh]

theorem cylinderTransformC_re (h x : ℝ) :
    (cylinderTransformC h (x : ℂ)).re = cylinderTransform h x := by
  by_cases hh : h = 0
  · subst hh; simp
  · rw [cylinderTransformC_of_ne_zero hh, cylinderTransform_of_ne_zero hh]
    have h1 : (1 / (h : ℂ)) = ((1 / h : ℝ) : ℂ) := by push_cast; rfl
    have h2 : 1 + (h : ℂ) * (x : ℂ) = ((1 + h * x : ℝ) : ℂ) := by push_cast; rfl
    rw [h1, h2, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      Complex.log_ofReal_re]

theorem cylinderTransformC_ofReal_of_nonneg {h x : ℝ} (hx : 0 ≤ 1 + h * x) :
    cylinderTransformC h (x : ℂ) = (cylinderTransform h x : ℂ) := by
  by_cases hh : h = 0
  · subst hh; simp
  · rw [cylinderTransformC_of_ne_zero hh, cylinderTransform_of_ne_zero hh]
    have h1 : (1 / (h : ℂ)) = ((1 / h : ℝ) : ℂ) := by push_cast; rfl
    have h2 : 1 + (h : ℂ) * (x : ℂ) = ((1 + h * x : ℝ) : ℂ) := by push_cast; rfl
    rw [h1, h2, ← Complex.ofReal_log hx, ← Complex.ofReal_mul]

private lemma abs_div_log_one_add_sub_le {h x : ℝ} (hh : 0 < h) (hx : |h * x| ≤ 1 / 2) :
    |(1 / h) * Real.log (1 + h * x) - x| ≤ 2 * h * x ^ 2 := by
  set u := h * x
  have hu1 : 1 / 2 ≤ 1 + u := by linarith [(abs_le.mp hx).1]
  have hu0 : 0 < 1 + u := by linarith
  have hle : Real.log (1 + u) ≤ u := by linarith [Real.log_le_sub_one_of_pos hu0]
  have hge : u - 2 * u ^ 2 ≤ Real.log (1 + u) := by
    have hinv := Real.log_le_sub_one_of_pos (inv_pos.mpr hu0)
    rw [Real.log_inv] at hinv
    have h2 : (1 + u)⁻¹ ≤ 2 := inv_le_of_inv_le₀ (by norm_num) (by linarith)
    have h3 : u ^ 2 / (1 + u) ≤ 2 * u ^ 2 := by
      rw [div_eq_mul_inv]
      exact (mul_le_mul_of_nonneg_left h2 (sq_nonneg u)).trans_eq (mul_comm _ _)
    have hid : 1 - (1 + u)⁻¹ = u / (1 + u) := by field_simp [hu0.ne']; ring
    have hid2 : u - u / (1 + u) = u ^ 2 / (1 + u) := by field_simp [hu0.ne']; ring
    linarith
  have habs : |Real.log (1 + u) - u| ≤ 2 * u ^ 2 :=
    abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
  rw [show (1 / h) * Real.log (1 + h * x) - x = (Real.log (1 + u) - u) / h by
      field_simp [hh.ne']; dsimp [u],
    abs_div, abs_of_pos hh, div_le_iff₀ hh]
  calc |Real.log (1 + u) - u| ≤ 2 * u ^ 2 := habs
    _ = 2 * h * x ^ 2 * h := by dsimp [u]; ring

private lemma norm_cylinderTransformC_sub_ofReal_le {h x : ℝ} (hh : 0 ≤ h) (hx : |h * x| ≤ 1 / 2) :
    ‖cylinderTransformC h (x : ℂ) - (x : ℂ)‖ ≤ 2 * h * x ^ 2 := by
  by_cases h0 : h = 0
  · subst h0; simp
  · have hhpos : 0 < h := lt_of_le_of_ne hh (Ne.symm h0)
    have hnn : 0 ≤ 1 + h * x := by linarith [(abs_le.mp hx).1]
    rw [cylinderTransformC_ofReal_of_nonneg hnn, cylinderTransform_of_ne_zero h0,
      ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    exact abs_div_log_one_add_sub_le hhpos hx

private lemma tendsto_cylinderTransformC {𝕋 : TimeScale} {p : ℝ → ℝ} {F : Filter ℝ} {l : ℝ}
    (hpF : Tendsto p F (𝓝 l)) (hmuF : Tendsto 𝕋.mu F (𝓝 0)) :
    Tendsto (fun s ↦ cylinderTransformC (𝕋.mu s) (p s)) F (𝓝 (l : ℂ)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have h1 : ∀ᶠ s in F, |𝕋.mu s * p s| < 1 / 2 := by
    have hmul : Tendsto (fun s ↦ 𝕋.mu s * p s) F (𝓝 (0 * l)) := hmuF.mul hpF
    rw [zero_mul, Metric.tendsto_nhds] at hmul
    filter_upwards [hmul (1 / 2) (by norm_num)] with s hs
    simpa [Real.dist_eq] using hs
  have h2 : ∀ᶠ s in F, |2 * 𝕋.mu s * (p s) ^ 2| < ε / 2 := by
    have hsq : Tendsto (fun s ↦ 2 * 𝕋.mu s * (p s) ^ 2) F (𝓝 (2 * 0 * l ^ 2)) :=
      ((tendsto_const_nhds.mul hmuF).mul (hpF.pow 2))
    rw [mul_zero, zero_mul, Metric.tendsto_nhds] at hsq
    filter_upwards [hsq (ε / 2) (half_pos hε)] with s hs
    simpa [Real.dist_eq] using hs
  have h3 : ∀ᶠ s in F, |p s - l| < ε / 2 := by
    rw [Metric.tendsto_nhds] at hpF
    filter_upwards [hpF (ε / 2) (half_pos hε)] with s hs
    simpa [Real.dist_eq] using hs
  filter_upwards [h1, h2, h3] with s hs1 hs2 hs3
  have hnorm1 : ‖cylinderTransformC (𝕋.mu s) (p s) - (p s : ℂ)‖ ≤ 2 * 𝕋.mu s * (p s) ^ 2 :=
    norm_cylinderTransformC_sub_ofReal_le (𝕋.mu_nonneg s) hs1.le
  have hnorm2 : ‖(p s : ℂ) - (l : ℂ)‖ < ε / 2 := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    exact hs3
  have hle2 : 2 * 𝕋.mu s * (p s) ^ 2 < ε / 2 := (le_abs_self _).trans_lt hs2
  calc dist (cylinderTransformC (𝕋.mu s) (p s)) (l : ℂ)
      = ‖(cylinderTransformC (𝕋.mu s) (p s) - (p s : ℂ)) + ((p s : ℂ) - (l : ℂ))‖ := by
        rw [dist_eq_norm, show cylinderTransformC (𝕋.mu s) (p s) - (l : ℂ) =
          (cylinderTransformC (𝕋.mu s) (p s) - (p s : ℂ)) + ((p s : ℂ) - (l : ℂ)) from by ring]
    _ ≤ ‖cylinderTransformC (𝕋.mu s) (p s) - (p s : ℂ)‖ + ‖(p s : ℂ) - (l : ℂ)‖ :=
        norm_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add (hnorm1.trans_lt hle2) hnorm2
    _ = ε := add_halves ε

private lemma mu_tendsto_zero_of_sigma_eq {𝕋 : TimeScale} {t : ℝ} (ht : t ∈ 𝕋)
    (hsig : 𝕋.sigma t = t) :
    Tendsto 𝕋.mu (nhdsWithin t (𝕋 : Set ℝ)) (𝓝 0) := by
  by_cases hgt : ∃ u ∈ 𝕋, t < u
  · exact mu_tendsto_zero_of_isRightDense ⟨ht, hgt, hsig⟩
  · rw [Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    refine ⟨ε, hε, fun s hs hst ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (𝕋.mu_nonneg s)]
    rw [Real.dist_eq] at hst
    rcases lt_trichotomy s t with hlt | rfl | hgt_s
    · have hsig_s : 𝕋.sigma s ≤ t := sigma_le_of_mem_of_lt ht hlt
      rw [abs_of_neg (sub_neg.mpr hlt), neg_sub] at hst
      rw [mu_def]; linarith
    · rw [mu_def, hsig, sub_self]; exact hε
    · exact absurd ⟨s, hs, hgt_s⟩ hgt

/-- If `p : ℝ → ℝ` is `rd`-continuous on `𝕋`, then `τ ↦ cylinderTransformC (𝕋.mu τ) (p τ)` is
`rd`-continuous on `𝕋`. -/
theorem IsRdContinuous.cylinderTransformC {𝕋 : TimeScale} {p : ℝ → ℝ} (hp : 𝕋.IsRdContinuous p) :
    𝕋.IsRdContinuous (fun τ ↦ cylinderTransformC (𝕋.mu τ) (p τ)) := by
  refine ⟨fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · rw [ContinuousWithinAt, ht.mu_eq_zero, cylinderTransformC_zero]
    exact tendsto_cylinderTransformC (hp.1 t ht) (mu_tendsto_zero_of_isRightDense ht)
  · obtain ⟨l, hl⟩ := hp.2 t ht
    exact ⟨(l : ℂ), tendsto_cylinderTransformC hl (mu_tendsto_zero_of_isLeftDense ht)⟩

/-- If `p : ℝ → ℝ` is `rd`-continuous on `𝕋`, then `τ ↦ cylinderTransform (𝕋.mu τ) (p τ)` is
`rd`-continuous on `𝕋`. -/
theorem IsRdContinuous.cylinderTransform {𝕋 : TimeScale} {p : ℝ → ℝ} (hp : 𝕋.IsRdContinuous p) :
    𝕋.IsRdContinuous (fun τ ↦ cylinderTransform (𝕋.mu τ) (p τ)) := by
  simpa only [← cylinderTransformC_re] using
    hp.cylinderTransformC.comp_continuous Complex.continuous_re

/-- Complex-valued time-scale generalized exponential
$e_p(t, s) = \exp\!\left(\int_s^t \xi_{\mu(\tau)}(p(\tau))\,\Delta\tau\right)$. -/
@[expose] noncomputable def timeScaleExpC (𝕋 : TimeScale) (p : ℝ → ℝ) (t s : ℝ) : ℂ :=
  Complex.exp (𝕋.signedDeltaIntegral s t fun τ ↦ cylinderTransformC (𝕋.mu τ) (p τ))

/-- Real-valued time-scale generalized exponential `e_p(t, s)` on `𝕋`. For any regressive `p`,
`𝕋.timeScaleExpC p t s` is real-valued and equals `(𝕋.timeScaleExp p t s : ℂ)`. -/
@[expose] noncomputable def timeScaleExp (𝕋 : TimeScale) (p : ℝ → ℝ) (t s : ℝ) : ℝ :=
  (𝕋.timeScaleExpC p t s).re

theorem timeScaleExpC_def (𝕋 : TimeScale) (p : ℝ → ℝ) (t s : ℝ) :
    𝕋.timeScaleExpC p t s =
      Complex.exp (𝕋.signedDeltaIntegral s t fun τ ↦ cylinderTransformC (𝕋.mu τ) (p τ)) :=
  rfl

theorem timeScaleExp_def (𝕋 : TimeScale) (p : ℝ → ℝ) (t s : ℝ) :
    𝕋.timeScaleExp p t s = (𝕋.timeScaleExpC p t s).re :=
  rfl

@[simp]
theorem timeScaleExpC_self (𝕋 : TimeScale) (p : ℝ → ℝ) (s : ℝ) :
    𝕋.timeScaleExpC p s s = 1 := by
  simp [timeScaleExpC_def]

theorem timeScaleExpC_ne_zero (𝕋 : TimeScale) (p : ℝ → ℝ) (t s : ℝ) :
    𝕋.timeScaleExpC p t s ≠ 0 :=
  Complex.exp_ne_zero _

@[simp]
theorem timeScaleExp_self (𝕋 : TimeScale) (p : ℝ → ℝ) (s : ℝ) :
    𝕋.timeScaleExp p s s = 1 := by
  simp [timeScaleExp_def]

private lemma finite_one_add_mu_mul_neg {𝕋 : TimeScale} {p : ℝ → ℝ}
    (hp : 𝕋.IsRdContinuous p) {a b : ℝ} (ha : a ∈ 𝕋) (hb : b ∈ 𝕋) :
    {τ ∈ 𝕋.Ico a b | 1 + 𝕋.mu τ * p τ < 0}.Finite := by
  by_cases hab : a ≤ b
  · obtain ⟨C₀, hC₀⟩ := hp.exists_bound_on_Icc ha hb
    let C : ℝ := max C₀ 1
    have hC : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    by_contra hinf
    have hSinf : {τ ∈ 𝕋.Ico a b | 1 + 𝕋.mu τ * p τ < 0}.Infinite := hinf
    obtain ⟨n, hn⟩ := exists_nat_gt ((b - a) * C)
    obtain ⟨F, hFS, hcard⟩ := hSinf.exists_subset_card_eq n
    have hmeas : ∀ τ ∈ F, MeasurableSet ({τ} : Set ℝ) := fun _ _ ↦ measurableSet_singleton _
    have hdisj : (F : Set ℝ).PairwiseDisjoint (fun τ ↦ ({τ} : Set ℝ)) :=
      fun x _ y _ hxy ↦ Set.disjoint_singleton.mpr hxy
    have hsum_eq : 𝕋.deltaMeasure (F : Set ℝ) = ∑ τ ∈ F, 𝕋.deltaMeasure {τ} := by
      rw [show (F : Set ℝ) = ⋃ τ ∈ F, ({τ} : Set ℝ) by ext x; simp]
      exact measure_biUnion_finset hdisj hmeas
    have hterm : ∀ τ ∈ F, ENNReal.ofReal (1 / C) ≤ 𝕋.deltaMeasure {τ} := by
      intro τ hτ
      have hτS := hFS hτ
      have hτIco : τ ∈ 𝕋.Ico a b := hτS.1
      have hτIcc : τ ∈ 𝕋.Icc a b :=
        mem_Icc.mpr ⟨(mem_Ico.mp hτIco).1, (mem_Ico.mp hτIco).2.1.le, (mem_Ico.mp hτIco).2.2⟩
      have hp_bound : |p τ| ≤ C := (hC₀ τ hτIcc).trans (le_max_left _ _)
      have hneg : 1 + 𝕋.mu τ * p τ < 0 := hτS.2
      have hmu_C : 1 < 𝕋.mu τ * C := by
        have h1 : -(𝕋.mu τ * p τ) ≤ 𝕋.mu τ * |p τ| := by
          rw [neg_mul_eq_mul_neg]
          exact mul_le_mul_of_nonneg_left (neg_le_abs _) (𝕋.mu_nonneg τ)
        have h2 : 𝕋.mu τ * |p τ| ≤ 𝕋.mu τ * C :=
          mul_le_mul_of_nonneg_left hp_bound (𝕋.mu_nonneg τ)
        linarith
      have hmu_ge : 1 / C ≤ 𝕋.mu τ := (div_le_iff₀ hC).mpr hmu_C.le
      have hmu_pos : 0 < 𝕋.mu τ := lt_of_lt_of_le (one_div_pos.mpr hC) hmu_ge
      have hrs : 𝕋.IsRightScattered τ :=
        ⟨(mem_Ico.mp hτIco).2.2, by rw [mu_def] at hmu_pos; linarith⟩
      rw [deltaMeasure_singleton_of_isRightScattered hrs]
      exact ENNReal.ofReal_le_ofReal hmu_ge
    have hle_meas : F.card • ENNReal.ofReal (1 / C) ≤ 𝕋.deltaMeasure (𝕋.Ico a b) := by
      calc F.card • ENNReal.ofReal (1 / C)
          = ∑ _ ∈ F, ENNReal.ofReal (1 / C) := by simp [Finset.sum_const]
        _ ≤ ∑ τ ∈ F, 𝕋.deltaMeasure {τ} := Finset.sum_le_sum hterm
        _ = 𝕋.deltaMeasure (F : Set ℝ) := hsum_eq.symm
        _ ≤ 𝕋.deltaMeasure (𝕋.Ico a b) := measure_mono fun τ hτ ↦ (hFS hτ).1
    rw [deltaMeasure_Ico_eq ha hb, nsmul_eq_mul, hcard, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg n)] at hle_meas
    have hreal := (ENNReal.ofReal_le_ofReal_iff (sub_nonneg.mpr hab)).mp hle_meas
    have hlt : b - a < (n : ℝ) * (1 / C) := by
      rw [← mul_div_assoc, mul_one, lt_div_iff₀ hC]
      exact hn
    linarith
  · have hemp : {τ ∈ 𝕋.Ico a b | 1 + 𝕋.mu τ * p τ < 0} = ∅ := by
      ext τ
      simp only [mem_ofPred_eq, mem_Ico, mem_empty_iff_false, iff_false]
      rintro ⟨⟨h1, h2, -⟩, -⟩
      exact hab (h1.trans h2.le)
    rw [hemp]
    exact Set.finite_empty

private lemma signedDeltaIntegral_cylinderTransformC_im_of_le {𝕋 : TimeScale} {p : ℝ → ℝ}
    (hp : 𝕋.IsRegressive p) {a b : ℝ} (ha : a ∈ 𝕋) (hb : b ∈ 𝕋) (hab : a ≤ b) :
    ∃ k : ℕ,
      (𝕋.signedDeltaIntegral a b (fun τ ↦ cylinderTransformC (𝕋.mu τ) (p τ))).im =
        (k : ℝ) * Real.pi := by
  let g : ℝ → ℂ := fun τ ↦ cylinderTransformC (𝕋.mu τ) (p τ)
  have hint : IntegrableOn g (𝕋.Ico a b) 𝕋.deltaMeasure :=
    hp.1.cylinderTransformC.integrableOn_deltaMeasure_Ico ha hb
  have him_comm : (∫ τ in 𝕋.Ico a b, g τ ∂𝕋.deltaMeasure).im =
      ∫ τ in 𝕋.Ico a b, (g τ).im ∂𝕋.deltaMeasure := by
    change Complex.imCLM (∫ τ in 𝕋.Ico a b, g τ ∂𝕋.deltaMeasure) = _
    rw [← Complex.imCLM.integral_comp_comm hint]
    rfl
  have hSfin := finite_one_add_mu_mul_neg hp.1 ha hb
  let F : Finset ℝ := hSfin.toFinset
  refine ⟨F.card, ?_⟩
  rw [signedDeltaIntegral_of_le hab, him_comm]
  have hFsub : (F : Set ℝ) ⊆ 𝕋.Ico a b := fun τ hτ ↦ ((hSfin.mem_toFinset).mp hτ).1
  have hsplit : 𝕋.Ico a b = (F : Set ℝ) ∪ (𝕋.Ico a b \ (F : Set ℝ)) :=
    (Set.union_sdiff_cancel hFsub).symm
  have hint_im : IntegrableOn (fun τ ↦ (g τ).im) (𝕋.Ico a b) 𝕋.deltaMeasure :=
    Complex.imCLM.integrable_comp hint
  have hint_F : IntegrableOn (fun τ ↦ (g τ).im) (F : Set ℝ) 𝕋.deltaMeasure :=
    hint_im.mono_set hFsub
  have hint_diff : IntegrableOn (fun τ ↦ (g τ).im) (𝕋.Ico a b \ (F : Set ℝ)) 𝕋.deltaMeasure :=
    hint_im.mono_set Set.sdiff_subset
  rw [hsplit, setIntegral_union disjoint_sdiff_self_right
    ((𝕋.measurableSet_Ico a b).diff F.measurableSet) hint_F hint_diff]
  have hzero : ∫ τ in 𝕋.Ico a b \ (F : Set ℝ), (g τ).im ∂𝕋.deltaMeasure = 0 := by
    refine setIntegral_eq_zero_of_forall_eq_zero fun τ hτ ↦ ?_
    have hτIco : τ ∈ 𝕋.Ico a b := hτ.1
    have hnot : ¬ (1 + 𝕋.mu τ * p τ < 0) := fun hneg ↦
      hτ.2 ((hSfin.mem_toFinset).mpr ⟨hτIco, hneg⟩)
    have hne : 1 + 𝕋.mu τ * p τ ≠ 0 := hp.one_add_mu_mul_ne_zero (mem_Ico.mp hτIco).2.2
    have hpos : 0 ≤ 1 + 𝕋.mu τ * p τ := le_of_not_gt hnot
    dsimp [g]
    rw [cylinderTransformC_ofReal_of_nonneg hpos, Complex.ofReal_im]
  have hF_eq : ∫ τ in (F : Set ℝ), (g τ).im ∂𝕋.deltaMeasure = (F.card : ℝ) * Real.pi := by
    rw [show (F : Set ℝ) = ⋃ τ ∈ F, ({τ} : Set ℝ) by ext x; simp]
    rw [integral_biUnion_finset F (fun _ _ ↦ measurableSet_singleton _)
      (fun x _ y _ hxy ↦ Set.disjoint_singleton.mpr hxy)
      (fun τ hτ ↦ hint_im.mono_set (Set.singleton_subset_iff.mpr (hFsub hτ)))]
    have hterm : ∀ τ ∈ F, ∫ x in ({τ} : Set ℝ), (g x).im ∂𝕋.deltaMeasure = Real.pi := by
      intro τ hτ
      have hτS := (hSfin.mem_toFinset).mp hτ
      have hτIco : τ ∈ 𝕋.Ico a b := hτS.1
      have hneg : 1 + 𝕋.mu τ * p τ < 0 := hτS.2
      have hmu_ne : 𝕋.mu τ ≠ 0 := by
        intro h0
        rw [h0, zero_mul, add_zero] at hneg
        linarith
      have hmu_pos : 0 < 𝕋.mu τ := lt_of_le_of_ne (𝕋.mu_nonneg τ) (Ne.symm hmu_ne)
      have hrs : 𝕋.IsRightScattered τ :=
        ⟨(mem_Ico.mp hτIco).2.2, by rw [mu_def] at hmu_pos; linarith⟩
      have gim_eq : (g τ).im = Real.pi / 𝕋.mu τ := by
        dsimp [g]
        rw [cylinderTransformC_of_ne_zero hmu_ne]
        have h1 : (1 / (𝕋.mu τ : ℂ)) = ((1 / 𝕋.mu τ : ℝ) : ℂ) := by push_cast; rfl
        have h2 : 1 + (𝕋.mu τ : ℂ) * (p τ : ℂ) = ((1 + 𝕋.mu τ * p τ : ℝ) : ℂ) := by
          push_cast; rfl
        rw [h1, h2, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
          Complex.log_im, Complex.arg_ofReal_of_neg hneg]
        ring
      rw [MeasureTheory.integral_singleton, smul_eq_mul, Measure.real_def,
        deltaMeasure_singleton_of_isRightScattered hrs, ENNReal.toReal_ofReal hmu_pos.le,
        gim_eq, mul_div_cancel₀ _ hmu_ne]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
  rw [hF_eq, hzero, add_zero]

/-- For any regressive `p` and `t, s ∈ 𝕋`, `𝕋.timeScaleExpC p t s` has zero imaginary part. -/
theorem timeScaleExpC_im_eq_zero {𝕋 : TimeScale} {p : ℝ → ℝ} (hp : 𝕋.IsRegressive p)
    {t s : ℝ} (ht : t ∈ 𝕋) (hs : s ∈ 𝕋) :
    (𝕋.timeScaleExpC p t s).im = 0 := by
  have him_int : ∃ k : ℤ,
      (𝕋.signedDeltaIntegral s t (fun τ ↦ cylinderTransformC (𝕋.mu τ) (p τ))).im =
        (k : ℝ) * Real.pi := by
    rcases le_total s t with hst | hts
    · obtain ⟨k, hk⟩ := signedDeltaIntegral_cylinderTransformC_im_of_le hp hs ht hst
      exact ⟨k, by simpa using hk⟩
    · obtain ⟨k, hk⟩ := signedDeltaIntegral_cylinderTransformC_im_of_le hp ht hs hts
      rw [signedDeltaIntegral_swap, Complex.neg_im, hk]
      exact ⟨-(k : ℤ), by push_cast; ring⟩
  obtain ⟨k, hk⟩ := him_int
  rw [timeScaleExpC_def, Complex.exp_im, hk, Real.sin_int_mul_pi, mul_zero]

theorem ofReal_timeScaleExp {𝕋 : TimeScale} {p : ℝ → ℝ} (hp : 𝕋.IsRegressive p)
    {t s : ℝ} (ht : t ∈ 𝕋) (hs : s ∈ 𝕋) :
    (𝕋.timeScaleExp p t s : ℂ) = 𝕋.timeScaleExpC p t s := by
  apply Complex.ext
  · rfl
  · simp [timeScaleExpC_im_eq_zero hp ht hs]

theorem timeScaleExp_ne_zero {𝕋 : TimeScale} {p : ℝ → ℝ} (hp : 𝕋.IsRegressive p)
    {t s : ℝ} (ht : t ∈ 𝕋) (hs : s ∈ 𝕋) :
    𝕋.timeScaleExp p t s ≠ 0 := by
  intro h0
  have hc := ofReal_timeScaleExp hp ht hs
  rw [h0, Complex.ofReal_zero] at hc
  exact 𝕋.timeScaleExpC_ne_zero p t s hc.symm

theorem timeScaleExp_congr_Ico {𝕋 : TimeScale} {p₁ p₂ : ℝ → ℝ} {t s : ℝ}
    (hcongr : ∀ τ ∈ 𝕋.Ico (min s t) (max s t), p₁ τ = p₂ τ) :
    𝕋.timeScaleExp p₁ t s = 𝕋.timeScaleExp p₂ t s := by
  have hint : 𝕋.signedDeltaIntegral s t (fun τ ↦ cylinderTransformC (𝕋.mu τ) (p₁ τ)) =
      𝕋.signedDeltaIntegral s t (fun τ ↦ cylinderTransformC (𝕋.mu τ) (p₂ τ)) := by
    by_cases hst : s ≤ t
    · rw [min_eq_left hst, max_eq_right hst] at hcongr
      rw [signedDeltaIntegral_of_le hst, signedDeltaIntegral_of_le hst]
      exact setIntegral_congr_fun (𝕋.measurableSet_Ico s t) fun τ hτ ↦ by rw [hcongr τ hτ]
    · have hts : t < s := lt_of_not_ge hst
      rw [min_eq_right hts.le, max_eq_left hts.le] at hcongr
      rw [signedDeltaIntegral_of_lt hts, signedDeltaIntegral_of_lt hts]
      congr 1
      exact setIntegral_congr_fun (𝕋.measurableSet_Ico t s) fun τ hτ ↦ by rw [hcongr τ hτ]
  simp [timeScaleExp_def, timeScaleExpC_def, hint]

/-- Semigroup law for the generalized exponential: `e_p(t, u) * e_p(u, s) = e_p(t, s)`. -/
theorem timeScaleExp_mul_timeScaleExp {𝕋 : TimeScale} {p : ℝ → ℝ} (hp : 𝕋.IsRegressive p)
    {t u s : ℝ} (ht : t ∈ 𝕋) (hu : u ∈ 𝕋) (hs : s ∈ 𝕋) :
    𝕋.timeScaleExp p t u * 𝕋.timeScaleExp p u s = 𝕋.timeScaleExp p t s := by
  apply Complex.ofReal_injective
  push_cast
  rw [ofReal_timeScaleExp hp ht hu, ofReal_timeScaleExp hp hu hs, ofReal_timeScaleExp hp ht hs]
  simp only [timeScaleExpC_def, ← Complex.exp_add]
  congr 1
  rw [add_comm, hp.1.cylinderTransformC.signedDeltaIntegral_add hs hu ht]

/-- Argument swap inversion: `e_p(s, t) = (e_p(t, s))⁻¹`. -/
theorem timeScaleExp_symm {𝕋 : TimeScale} {p : ℝ → ℝ} (hp : 𝕋.IsRegressive p)
    {t s : ℝ} (ht : t ∈ 𝕋) (hs : s ∈ 𝕋) :
    𝕋.timeScaleExp p s t = (𝕋.timeScaleExp p t s)⁻¹ := by
  have hmul := timeScaleExp_mul_timeScaleExp hp hs ht hs
  rw [timeScaleExp_self] at hmul
  exact eq_inv_of_mul_eq_one_left hmul

theorem timeScaleExp_eq_exp_of_isPosRegressive {𝕋 : TimeScale} {p : ℝ → ℝ}
    (hp : 𝕋.IsPosRegressive p) {t s : ℝ} (ht : t ∈ 𝕋) (hs : s ∈ 𝕋) :
    𝕋.timeScaleExp p t s =
      Real.exp (𝕋.signedDeltaIntegral s t fun τ ↦ cylinderTransform (𝕋.mu τ) (p τ)) := by
  let g : ℝ → ℝ := fun τ ↦ cylinderTransform (𝕋.mu τ) (p τ)
  have hcongr_le : ∀ {a b : ℝ}, a ∈ 𝕋 → b ∈ 𝕋 → a ≤ b →
      ∫ τ in 𝕋.Ico a b, cylinderTransformC (𝕋.mu τ) (p τ) ∂𝕋.deltaMeasure =
        ((∫ τ in 𝕋.Ico a b, g τ ∂𝕋.deltaMeasure : ℝ) : ℂ) := fun {a b} ha hb hab ↦ by
    have h1 : IntegrableOn g (𝕋.Ico a b) 𝕋.deltaMeasure :=
      hp.isRegressive.1.cylinderTransform.integrableOn_deltaMeasure_Ico ha hb
    have hfun : ∀ τ ∈ 𝕋.Ico a b,
        cylinderTransformC (𝕋.mu τ) (p τ) = Complex.ofRealCLM (g τ) := fun τ hτ ↦ by
      have hpos := (hp.one_add_mu_mul_pos (mem_Ico.mp hτ).2.2).le
      exact cylinderTransformC_ofReal_of_nonneg hpos
    rw [setIntegral_congr_fun (𝕋.measurableSet_Ico a b) hfun]
    exact (Complex.ofRealCLM.integral_comp_comm h1).trans rfl
  have hint_eq : 𝕋.signedDeltaIntegral s t (fun τ ↦ cylinderTransformC (𝕋.mu τ) (p τ)) =
      ((𝕋.signedDeltaIntegral s t g : ℝ) : ℂ) := by
    by_cases hst : s ≤ t
    · rw [signedDeltaIntegral_of_le hst, signedDeltaIntegral_of_le hst]
      exact hcongr_le hs ht hst
    · have hts : t < s := lt_of_not_ge hst
      rw [signedDeltaIntegral_of_lt hts, signedDeltaIntegral_of_lt hts, hcongr_le ht hs hts.le,
        Complex.ofReal_neg]
  rw [timeScaleExp_def, timeScaleExpC_def, hint_eq, ← Complex.ofReal_exp, Complex.ofReal_re]

theorem timeScaleExp_pos_of_isPosRegressive {𝕋 : TimeScale} {p : ℝ → ℝ}
    (hp : 𝕋.IsPosRegressive p) {t s : ℝ} (ht : t ∈ 𝕋) (hs : s ∈ 𝕋) :
    0 < 𝕋.timeScaleExp p t s := by
  rw [timeScaleExp_eq_exp_of_isPosRegressive hp ht hs]
  exact Real.exp_pos _

private lemma hasDeltaDerivAt_timeScaleExp_aux {𝕋 : TimeScale} {p : ℝ → ℝ}
    (hp : 𝕋.IsRegressive p) {s t : ℝ} (hs : s ∈ 𝕋) (ht : t ∈ 𝕋.kappaTop)
    (hcase : 𝕋.IsRightScattered t ∨ ContinuousWithinAt p (𝕋 : Set ℝ) t) :
    𝕋.HasDeltaDerivAt (fun u ↦ 𝕋.timeScaleExp p u s) (p t * 𝕋.timeScaleExp p t s) t := by
  let g : ℝ → ℂ := fun τ ↦ cylinderTransformC (𝕋.mu τ) (p τ)
  have hg : 𝕋.IsRdContinuous g := hp.1.cylinderTransformC
  by_cases hrs : 𝕋.IsRightScattered t
  · rw [hasDeltaDerivAt_iff_of_isRightScattered hrs]
    refine ⟨?_, ?_⟩
    · have hcI := hg.continuousWithinAt_signedDeltaIntegral hs ht.1
      have hcC : ContinuousWithinAt (fun u ↦ 𝕋.timeScaleExpC p u s) (𝕋 : Set ℝ) t :=
        (Complex.continuous_exp.continuousAt.comp_continuousWithinAt hcI)
      exact Complex.continuous_re.continuousAt.comp_continuousWithinAt hcC
    · have hsig_mem : 𝕋.sigma t ∈ 𝕋 := sigma_mem ht.1
      have hI_add : 𝕋.signedDeltaIntegral s (𝕋.sigma t) g =
          𝕋.signedDeltaIntegral s t g + 𝕋.signedDeltaIntegral t (𝕋.sigma t) g :=
        (hg.signedDeltaIntegral_add hs ht.1 hsig_mem).symm
      have hI_step : 𝕋.signedDeltaIntegral t (𝕋.sigma t) g =
          Complex.log (1 + (𝕋.mu t : ℂ) * (p t : ℂ)) := by
        have hIco : 𝕋.Ico t (𝕋.sigma t) = {t} := by
          ext u; simp only [mem_Ico, mem_singleton_iff]
          refine ⟨fun ⟨htu, hus, hu⟩ ↦ le_antisymm ?_ htu, ?_⟩
          · by_contra! hut; exact 𝕋.notMem_of_lt_lt_sigma hut hus hu
          · rintro rfl; exact ⟨le_rfl, hrs.2, ht.1⟩
        rw [signedDeltaIntegral_of_le (𝕋.le_sigma t), hIco, MeasureTheory.integral_singleton,
          Measure.real_def, deltaMeasure_singleton_of_isRightScattered hrs,
          ENNReal.toReal_ofReal hrs.mu_pos.le, Complex.real_smul]
        dsimp [g]
        rw [cylinderTransformC_of_ne_zero hrs.mu_pos.ne']
        have hmuC : (𝕋.mu t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hrs.mu_pos.ne'
        field_simp [hmuC]
      have hne_c : 1 + (𝕋.mu t : ℂ) * (p t : ℂ) ≠ 0 := by
        have hne := hp.one_add_mu_mul_ne_zero ht.1
        rw [show (1 + (𝕋.mu t : ℂ) * (p t : ℂ)) = ((1 + 𝕋.mu t * p t : ℝ) : ℂ) by push_cast; rfl]
        exact Complex.ofReal_ne_zero.mpr hne
      have hExpC : 𝕋.timeScaleExpC p (𝕋.sigma t) s =
          𝕋.timeScaleExpC p t s * (1 + (𝕋.mu t : ℂ) * (p t : ℂ)) := by
        rw [timeScaleExpC_def, hI_add, Complex.exp_add, ← timeScaleExpC_def, hI_step,
          Complex.exp_log hne_c]
      have hExpR : 𝕋.timeScaleExp p (𝕋.sigma t) s =
          𝕋.timeScaleExp p t s * (1 + 𝕋.mu t * p t) := by
        apply Complex.ofReal_injective
        push_cast
        rw [ofReal_timeScaleExp hp hsig_mem hs, ofReal_timeScaleExp hp ht.1 hs]
        exact hExpC
      rw [hExpR]
      have hmu_ne := hrs.mu_pos.ne'
      field_simp [hmu_ne]
      ring
  · have hcont_p : ContinuousWithinAt p (𝕋 : Set ℝ) t :=
      hcase.elim (fun hrs' ↦ absurd hrs' hrs) id
    have hsig : 𝕋.sigma t = t :=
      le_antisymm (not_lt.mp fun hlt ↦ hrs ⟨ht.1, hlt⟩) (𝕋.le_sigma t)
    have hmu0 : 𝕋.mu t = 0 := by rw [mu_def, hsig, sub_self]
    have hgcont : ContinuousWithinAt g (𝕋 : Set ℝ) t := by
      rw [ContinuousWithinAt]
      dsimp [g]
      rw [hmu0, cylinderTransformC_zero]
      exact tendsto_cylinderTransformC hcont_p (mu_tendsto_zero_of_sigma_eq ht.1 hsig)
    have hderivI := hasDerivWithinAt_signedDeltaIntegral_of_continuousWithinAt hg hs ht.1 hgcont
    have hgt_eq : g t = (p t : ℂ) := by simp [g, hmu0]
    rw [hgt_eq] at hderivI
    have hderivExpC : HasDerivWithinAt (fun u ↦ 𝕋.timeScaleExpC p u s)
        (𝕋.timeScaleExpC p t s * (p t : ℂ)) (𝕋 : Set ℝ) t :=
      hderivI.cexp
    have hderivExpR := Complex.reCLM.hasFDerivAt.comp_hasDerivWithinAt t hderivExpC
    have hre_eq : Complex.reCLM (𝕋.timeScaleExpC p t s * (p t : ℂ)) =
        p t * 𝕋.timeScaleExp p t s := by
      rw [← ofReal_timeScaleExp hp ht.1 hs]
      change (((𝕋.timeScaleExp p t s : ℝ) : ℂ) * (p t : ℂ)).re = _
      rw [← Complex.ofReal_mul, Complex.ofReal_re, mul_comm]
    rw [hre_eq] at hderivExpR
    exact (hasDeltaDerivAt_iff_hasDerivWithinAt ht hsig).mpr hderivExpR

/-- Dynamic derivative of `e_p(·, s)` at any `t ∈ 𝕋` with `∃ u ∈ 𝕋, t < u`. -/
theorem hasDeltaDerivAt_timeScaleExp {𝕋 : TimeScale} {p : ℝ → ℝ} (hp : 𝕋.IsRegressive p)
    {s t : ℝ} (hs : s ∈ 𝕋) (ht : t ∈ 𝕋) (hgt : ∃ u ∈ 𝕋, t < u) :
    𝕋.HasDeltaDerivAt (fun u ↦ 𝕋.timeScaleExp p u s) (p t * 𝕋.timeScaleExp p t s) t := by
  by_cases hrs : 𝕋.IsRightScattered t
  · exact hasDeltaDerivAt_timeScaleExp_aux hp hs hrs.mem_kappaTop (Or.inl hrs)
  · have hrd : 𝕋.IsRightDense t := by
      refine ⟨ht, hgt, le_antisymm ?_ (𝕋.le_sigma t)⟩
      by_contra! hlt; exact hrs ⟨ht, hlt⟩
    exact hasDeltaDerivAt_timeScaleExp_aux hp hs hrd.mem_kappaTop (Or.inr (hp.1.1 t hrd))

/-- Dynamic derivative of `e_p(·, s)` at any point `t ∈ 𝕋.kappaTop` where `p` is continuous
within `𝕋`. -/
theorem hasDeltaDerivAt_timeScaleExp_of_continuousWithinAt {𝕋 : TimeScale} {p : ℝ → ℝ}
    (hp : 𝕋.IsRegressive p) {s t : ℝ} (hs : s ∈ 𝕋) (ht : t ∈ 𝕋.kappaTop)
    (hcont : ContinuousWithinAt p (𝕋 : Set ℝ) t) :
    𝕋.HasDeltaDerivAt (fun u ↦ 𝕋.timeScaleExp p u s) (p t * 𝕋.timeScaleExp p t s) t :=
  hasDeltaDerivAt_timeScaleExp_aux hp hs ht (Or.inr hcont)

/-- IVP uniqueness for $y^\Delta = p(t) y$: if `y` vanishes at `a ∈ 𝕋` and solves $y^\Delta = p y$
on `[min a b, max a b)_𝕋`, then `y b = 0`. -/
theorem eq_zero_of_hasDeltaDerivAt_eq_mul {𝕋 : TimeScale} {p y : ℝ → ℝ} (hp : 𝕋.IsRegressive p)
    {a b : ℝ} (ha : a ∈ 𝕋) (hb : b ∈ 𝕋)
    (hy_cont : ContinuousOn y (𝕋.Icc (min a b) (max a b)))
    (hy0 : y a = 0)
    (hy_deriv : ∀ t ∈ 𝕋.Ico (min a b) (max a b), 𝕋.HasDeltaDerivAt y (p t * y t) t) :
    y b = 0 := by
  let q := 𝕋.circleNeg p
  have hq : 𝕋.IsRegressive q := hp.circleNeg
  let z : ℝ → ℝ := fun u ↦ y u * 𝕋.timeScaleExp q u a
  have hmin : min a b ∈ 𝕋 := by simp only [min_def]; split_ifs <;> assumption
  have hmax : max a b ∈ 𝕋 := by simp only [max_def]; split_ifs <;> assumption
  have hz_cont : ContinuousOn z (𝕋.Icc (min a b) (max a b)) := by
    refine hy_cont.mul fun u hu ↦ ?_
    have hcI := hq.1.cylinderTransformC.continuousWithinAt_signedDeltaIntegral ha
      (mem_Icc.mp hu).2.2
    have hcC := Complex.continuous_exp.continuousAt.comp_continuousWithinAt hcI
    exact (Complex.continuous_re.continuousAt.comp_continuousWithinAt hcC).mono
      (𝕋.Icc_subset_carrier _ _)
  have hz_deriv : ∀ t ∈ 𝕋.Ico (min a b) (max a b), 𝕋.HasDeltaDerivAt z 0 t := fun t ht ↦ by
    have htm := (mem_Ico.mp ht).2.2
    have hgt : ∃ v ∈ 𝕋, t < v := ⟨max a b, hmax, (mem_Ico.mp ht).2.1⟩
    have hdy := hy_deriv t ht
    have hdeq := hasDeltaDerivAt_timeScaleExp hq ha htm hgt
    have hprod := hasDeltaDerivAt_mul hdy hdeq
    have hsig_eq := hdeq.sigma_eq_add_mu_mul
    have hid : p t * y t * 𝕋.timeScaleExp q (𝕋.sigma t) a + y t * (q t * 𝕋.timeScaleExp q t a) =
        0 := by
      rw [hsig_eq]
      have hq1 : 1 + 𝕋.mu t * q t = (1 + 𝕋.mu t * p t)⁻¹ :=
        one_add_mu_mul_circleNeg (hp.one_add_mu_mul_ne_zero htm)
      have hq_val : q t = -(p t) / (1 + 𝕋.mu t * p t) := circleNeg_def 𝕋 p t
      have hne := hp.one_add_mu_mul_ne_zero htm
      have hcalc : p t * (1 + 𝕋.mu t * q t) + q t = 0 := by
        rw [show 1 + 𝕋.mu t * q t = (1 + 𝕋.mu t * p t)⁻¹ from hq1, hq_val]
        field_simp [hne]
        ring
      calc p t * y t * (𝕋.timeScaleExp q t a + 𝕋.mu t * (q t * 𝕋.timeScaleExp q t a)) +
            y t * (q t * 𝕋.timeScaleExp q t a)
          = y t * 𝕋.timeScaleExp q t a * (p t * (1 + 𝕋.mu t * q t) + q t) := by ring
        _ = 0 := by rw [hcalc, mul_zero]
    simpa [z, hid] using hprod
  have hz_eq := HasDeltaDerivAt.eq_const_of_Ico hmin hmax (min_le_max) hz_cont hz_deriv
  have hza_zb : z a = z b := by
    rcases le_total a b with hab | hba
    · rw [min_eq_left hab, max_eq_right hab] at hz_eq; exact hz_eq.symm
    · rw [min_eq_right hba, max_eq_left hba] at hz_eq; exact hz_eq
  have hzb : y b * 𝕋.timeScaleExp q b a = 0 := by
    change z b = 0
    rw [← hza_zb]; simp [z, hy0]
  exact (mul_eq_zero.mp hzb).resolve_right (timeScaleExp_ne_zero hq hb ha)

/-- General IVP uniqueness: if $y^\Delta = p(t) y$ on `[min a b, max a b)_𝕋`, then
`y b = y a * e_p(b, a)`. -/
theorem eq_mul_timeScaleExp_of_hasDeltaDerivAt {𝕋 : TimeScale} {p y : ℝ → ℝ}
    (hp : 𝕋.IsRegressive p) {a b : ℝ} (ha : a ∈ 𝕋) (hb : b ∈ 𝕋)
    (hy_cont : ContinuousOn y (𝕋.Icc (min a b) (max a b)))
    (hy_deriv : ∀ t ∈ 𝕋.Ico (min a b) (max a b), 𝕋.HasDeltaDerivAt y (p t * y t) t) :
    y b = y a * 𝕋.timeScaleExp p b a := by
  let w : ℝ → ℝ := fun u ↦ y u - y a * 𝕋.timeScaleExp p u a
  have hmin : min a b ∈ 𝕋 := by simp only [min_def]; split_ifs <;> assumption
  have hmax : max a b ∈ 𝕋 := by simp only [max_def]; split_ifs <;> assumption
  have hw_cont : ContinuousOn w (𝕋.Icc (min a b) (max a b)) := by
    refine hy_cont.sub (continuousOn_const.mul fun u hu ↦ ?_)
    have hcI := hp.1.cylinderTransformC.continuousWithinAt_signedDeltaIntegral ha
      (mem_Icc.mp hu).2.2
    have hcC := Complex.continuous_exp.continuousAt.comp_continuousWithinAt hcI
    exact (Complex.continuous_re.continuousAt.comp_continuousWithinAt hcC).mono
      (𝕋.Icc_subset_carrier _ _)
  have hw0 : w a = 0 := by simp [w]
  have hw_deriv : ∀ t ∈ 𝕋.Ico (min a b) (max a b), 𝕋.HasDeltaDerivAt w (p t * w t) t :=
    fun t ht ↦ by
      have hgt : ∃ v ∈ 𝕋, t < v := ⟨max a b, hmax, (mem_Ico.mp ht).2.1⟩
      have hde := hasDeltaDerivAt_const_mul (y a)
        (hasDeltaDerivAt_timeScaleExp hp ha (mem_Ico.mp ht).2.2 hgt)
      have hsub := hasDeltaDerivAt_sub (hy_deriv t ht) hde
      simpa [w, mul_sub, mul_left_comm] using hsub
  have hwb := eq_zero_of_hasDeltaDerivAt_eq_mul hp ha hb hw_cont hw0 hw_deriv
  dsimp [w] at hwb
  linarith

/-- Circle negation law: `e_{⊖p}(t, s) = (e_p(t, s))⁻¹ = e_p(s, t)`. -/
theorem timeScaleExp_circleNeg {𝕋 : TimeScale} {p : ℝ → ℝ} (hp : 𝕋.IsRegressive p)
    {t s : ℝ} (ht : t ∈ 𝕋) (hs : s ∈ 𝕋) :
    𝕋.timeScaleExp (𝕋.circleNeg p) t s = (𝕋.timeScaleExp p t s)⁻¹ := by
  let q := 𝕋.circleNeg p
  have hq : 𝕋.IsRegressive q := hp.circleNeg
  let z : ℝ → ℝ := fun u ↦ 𝕋.timeScaleExp p u s * 𝕋.timeScaleExp q u s
  have hmin : min s t ∈ 𝕋 := by simp only [min_def]; split_ifs <;> assumption
  have hmax : max s t ∈ 𝕋 := by simp only [max_def]; split_ifs <;> assumption
  have hc_fun : ∀ {r : ℝ → ℝ}, 𝕋.IsRdContinuous r →
      ContinuousOn (fun u ↦ 𝕋.timeScaleExp r u s) (𝕋.Icc (min s t) (max s t)) :=
    fun hr u hu ↦
      ((Complex.continuous_re.continuousAt.comp_continuousWithinAt
        (Complex.continuous_exp.continuousAt.comp_continuousWithinAt
          (hr.cylinderTransformC.continuousWithinAt_signedDeltaIntegral hs
            (mem_Icc.mp hu).2.2)))).mono (𝕋.Icc_subset_carrier _ _)
  have hz_cont := (hc_fun hp.1).mul (hc_fun hq.1)
  have hz_deriv : ∀ u ∈ 𝕋.Ico (min s t) (max s t), 𝕋.HasDeltaDerivAt z 0 u := fun u hu ↦ by
    have hum := (mem_Ico.mp hu).2.2
    have hgt : ∃ v ∈ 𝕋, u < v := ⟨max s t, hmax, (mem_Ico.mp hu).2.1⟩
    have hdp := hasDeltaDerivAt_timeScaleExp hp hs hum hgt
    have hdq := hasDeltaDerivAt_timeScaleExp hq hs hum hgt
    have hprod := hasDeltaDerivAt_mul hdp hdq
    have hsig_eq := hdq.sigma_eq_add_mu_mul
    have hid : p u * 𝕋.timeScaleExp p u s * 𝕋.timeScaleExp q (𝕋.sigma u) s +
        𝕋.timeScaleExp p u s * (q u * 𝕋.timeScaleExp q u s) = 0 := by
      rw [hsig_eq]
      have hne := hp.one_add_mu_mul_ne_zero hum
      have hq1 : 1 + 𝕋.mu u * q u = (1 + 𝕋.mu u * p u)⁻¹ := one_add_mu_mul_circleNeg hne
      have hq_val : q u = -(p u) / (1 + 𝕋.mu u * p u) := circleNeg_def 𝕋 p u
      have hcalc : p u * (1 + 𝕋.mu u * q u) + q u = 0 := by
        rw [show 1 + 𝕋.mu u * q u = (1 + 𝕋.mu u * p u)⁻¹ from hq1, hq_val]
        field_simp [hne]
        ring
      calc p u * 𝕋.timeScaleExp p u s *
            (𝕋.timeScaleExp q u s + 𝕋.mu u * (q u * 𝕋.timeScaleExp q u s)) +
            𝕋.timeScaleExp p u s * (q u * 𝕋.timeScaleExp q u s)
          = 𝕋.timeScaleExp p u s * 𝕋.timeScaleExp q u s *
              (p u * (1 + 𝕋.mu u * q u) + q u) := by ring
        _ = 0 := by rw [hcalc, mul_zero]
    simpa [z, hid] using hprod
  have hz_eq := HasDeltaDerivAt.eq_const_of_Ico hmin hmax min_le_max hz_cont hz_deriv
  have hzt_zs : z t = z s := by
    rcases le_total s t with hst | hts
    · rw [min_eq_left hst, max_eq_right hst] at hz_eq; exact hz_eq
    · rw [min_eq_right hts, max_eq_left hts] at hz_eq; exact hz_eq.symm
  have hzs : z s = 1 := by simp [z]
  rw [hzs] at hzt_zs
  exact eq_inv_of_mul_eq_one_right hzt_zs

/-- Circle addition law: `e_{p ⊕ q}(t, s) = e_p(t, s) * e_q(t, s)`. -/
theorem timeScaleExp_circlePlus {𝕋 : TimeScale} {p q : ℝ → ℝ}
    (hp : 𝕋.IsRegressive p) (hq : 𝕋.IsRegressive q) {t s : ℝ} (ht : t ∈ 𝕋) (hs : s ∈ 𝕋) :
    𝕋.timeScaleExp (𝕋.circlePlus p q) t s = 𝕋.timeScaleExp p t s * 𝕋.timeScaleExp q t s := by
  let y : ℝ → ℝ := fun u ↦ 𝕋.timeScaleExp p u s * 𝕋.timeScaleExp q u s
  have hmin : min s t ∈ 𝕋 := by simp only [min_def]; split_ifs <;> assumption
  have hmax : max s t ∈ 𝕋 := by simp only [max_def]; split_ifs <;> assumption
  have hc_fun : ∀ {r : ℝ → ℝ}, 𝕋.IsRdContinuous r →
      ContinuousOn (fun u ↦ 𝕋.timeScaleExp r u s) (𝕋.Icc (min s t) (max s t)) :=
    fun hr u hu ↦
      ((Complex.continuous_re.continuousAt.comp_continuousWithinAt
        (Complex.continuous_exp.continuousAt.comp_continuousWithinAt
          (hr.cylinderTransformC.continuousWithinAt_signedDeltaIntegral hs
            (mem_Icc.mp hu).2.2)))).mono (𝕋.Icc_subset_carrier _ _)
  have hy_cont := (hc_fun hp.1).mul (hc_fun hq.1)
  have hy_deriv : ∀ u ∈ 𝕋.Ico (min s t) (max s t),
      𝕋.HasDeltaDerivAt y (𝕋.circlePlus p q u * y u) u := fun u hu ↦ by
    have hum := (mem_Ico.mp hu).2.2
    have hgt : ∃ v ∈ 𝕋, u < v := ⟨max s t, hmax, (mem_Ico.mp hu).2.1⟩
    have hdp := hasDeltaDerivAt_timeScaleExp hp hs hum hgt
    have hdq := hasDeltaDerivAt_timeScaleExp hq hs hum hgt
    have hprod := hasDeltaDerivAt_mul hdp hdq
    have hsig_eq := hdq.sigma_eq_add_mu_mul
    have hid : p u * 𝕋.timeScaleExp p u s * 𝕋.timeScaleExp q (𝕋.sigma u) s +
        𝕋.timeScaleExp p u s * (q u * 𝕋.timeScaleExp q u s) =
        𝕋.circlePlus p q u * y u := by
      rw [hsig_eq, circlePlus_def]
      dsimp [y]
      ring
    simpa [hid] using hprod
  have heq := eq_mul_timeScaleExp_of_hasDeltaDerivAt (hp.circlePlus hq) hs ht hy_cont hy_deriv
  simpa [y] using heq.symm

/-- Circle subtraction law: `e_{p ⊖ q}(t, s) = e_p(t, s) / e_q(t, s)`. -/
theorem timeScaleExp_circleMinus {𝕋 : TimeScale} {p q : ℝ → ℝ}
    (hp : 𝕋.IsRegressive p) (hq : 𝕋.IsRegressive q) {t s : ℝ} (ht : t ∈ 𝕋) (hs : s ∈ 𝕋) :
    𝕋.timeScaleExp (𝕋.circleMinus p q) t s = 𝕋.timeScaleExp p t s / 𝕋.timeScaleExp q t s := by
  have hcongr : 𝕋.timeScaleExp (𝕋.circleMinus p q) t s =
      𝕋.timeScaleExp (𝕋.circlePlus p (𝕋.circleNeg q)) t s :=
    timeScaleExp_congr_Ico fun τ hτ ↦
      circleMinus_eq_circlePlus_circleNeg (hq.one_add_mu_mul_ne_zero (mem_Ico.mp hτ).2.2)
  rw [hcongr, timeScaleExp_circlePlus hp hq.circleNeg ht hs, timeScaleExp_circleNeg hq ht hs,
    div_eq_mul_inv]

theorem timeScaleExp_ge_one_of_nonneg {𝕋 : TimeScale} {p : ℝ → ℝ}
    (hp : 𝕋.IsRdContinuous p) (hnn : ∀ τ ∈ 𝕋, 0 ≤ p τ)
    {t s : ℝ} (ht : t ∈ 𝕋) (hs : s ∈ 𝕋) (hst : s ≤ t) :
    1 ≤ 𝕋.timeScaleExp p t s := by
  have hpr := isPosRegressive_of_nonneg hp hnn
  rw [timeScaleExp_eq_exp_of_isPosRegressive hpr ht hs, Real.one_le_exp_iff,
    signedDeltaIntegral_of_le hst]
  refine setIntegral_nonneg (𝕋.measurableSet_Ico s t) fun τ hτ ↦ ?_
  have hτm := (mem_Ico.mp hτ).2.2
  by_cases hmu : 𝕋.mu τ = 0
  · simp [hmu, hnn τ hτm]
  · have hmu_pos : 0 < 𝕋.mu τ := lt_of_le_of_ne (𝕋.mu_nonneg τ) (Ne.symm hmu)
    rw [cylinderTransform_of_ne_zero hmu]
    exact mul_nonneg (one_div_nonneg.mpr hmu_pos.le)
      (Real.log_nonneg (by linarith [mul_nonneg hmu_pos.le (hnn τ hτm)]))

/-- Time-scale Bernoulli inequality: `1 + α * (t - s) ≤ e_α(t, s)` for `α ≥ 0` and `s ≤ t`. -/
theorem one_add_mul_le_timeScaleExp {𝕋 : TimeScale} {α : ℝ} (hα : 0 ≤ α)
    {t s : ℝ} (ht : t ∈ 𝕋) (hs : s ∈ 𝕋) (hst : s ≤ t) :
    1 + α * (t - s) ≤ 𝕋.timeScaleExp (fun _ ↦ α) t s := by
  have hpr := isPosRegressive_const_nonneg 𝕋 hα
  let hfun : ℝ → ℝ := fun u ↦ 𝕋.timeScaleExp (fun _ ↦ α) u s - (1 + α * (u - s))
  have hcont : ContinuousOn hfun (𝕋.Icc s t) := by
    refine ContinuousOn.sub (fun u hu ↦ ?_)
      (continuousOn_const.add (continuousOn_const.mul (continuousOn_id.sub continuousOn_const)))
    have hcI := hpr.1.cylinderTransformC.continuousWithinAt_signedDeltaIntegral hs
      (mem_Icc.mp hu).2.2
    have hcC := Complex.continuous_exp.continuousAt.comp_continuousWithinAt hcI
    exact (Complex.continuous_re.continuousAt.comp_continuousWithinAt hcC).mono
      (𝕋.Icc_subset_carrier _ _)
  have hderiv : ∀ u ∈ 𝕋.Ico s t, ∃ f' ≥ 0, 𝕋.HasDeltaDerivAt hfun f' u := fun u hu ↦ by
    have hum := (mem_Ico.mp hu).2.2
    have hus := (mem_Ico.mp hu).1
    have hgt : ∃ v ∈ 𝕋, u < v := ⟨t, ht, (mem_Ico.mp hu).2.1⟩
    have hde := hasDeltaDerivAt_timeScaleExp hpr.isRegressive hs hum hgt
    have hd_lin : 𝕋.HasDeltaDerivAt (fun x ↦ 1 + α * (x - s)) α u := by
      have hid := hasDeltaDerivAt_id 𝕋 hde.mem_kappaTop
      have hsub := hasDeltaDerivAt_sub hid (hasDeltaDerivAt_const 𝕋 s hde.mem_kappaTop)
      have hmul := hasDeltaDerivAt_const_mul α hsub
      simpa using hasDeltaDerivAt_add (hasDeltaDerivAt_const 𝕋 1 hde.mem_kappaTop) hmul
    have hge1 : 1 ≤ 𝕋.timeScaleExp (fun _ ↦ α) u s :=
      timeScaleExp_ge_one_of_nonneg (isRdContinuous_const 𝕋 α) (fun _ _ ↦ hα) hum hs hus
    refine ⟨α * 𝕋.timeScaleExp (fun _ ↦ α) u s - α, by nlinarith, ?_⟩
    simpa [hfun] using hasDeltaDerivAt_sub hde hd_lin
  have hnn := HasDeltaDerivAt.nonneg_of_Ico hs ht hst hcont hderiv
  dsimp [hfun] at hnn
  simp only [timeScaleExp_self, sub_self, mul_zero, add_zero, sub_nonneg] at hnn
  linarith

/-- For `α ≥ 0` and `s ≤ t` in `𝕋`, `e_{⊖α}(t, s) ≤ 1`. -/
theorem timeScaleExp_circleNeg_le_one {𝕋 : TimeScale} {α : ℝ} (hα : 0 ≤ α)
    {t s : ℝ} (ht : t ∈ 𝕋) (hs : s ∈ 𝕋) (hst : s ≤ t) :
    𝕋.timeScaleExp (𝕋.circleNeg (fun _ ↦ α)) t s ≤ 1 := by
  have hpr := isPosRegressive_const_nonneg 𝕋 hα
  rw [timeScaleExp_circleNeg hpr.isRegressive ht hs]
  exact inv_le_one_of_one_le₀
    (timeScaleExp_ge_one_of_nonneg (isRdContinuous_const 𝕋 α) (fun _ _ ↦ hα) ht hs hst)

/-- Decay bound `e_{⊖α}(t, s) ≤ (1 + α * (t - s))⁻¹` for `α ≥ 0` and `s ≤ t` in `𝕋`. -/
theorem timeScaleExp_circleNeg_le_inv {𝕋 : TimeScale} {α : ℝ} (hα : 0 ≤ α)
    {t s : ℝ} (ht : t ∈ 𝕋) (hs : s ∈ 𝕋) (hst : s ≤ t) :
    𝕋.timeScaleExp (𝕋.circleNeg (fun _ ↦ α)) t s ≤ (1 + α * (t - s))⁻¹ := by
  have hpr := isPosRegressive_const_nonneg 𝕋 hα
  rw [timeScaleExp_circleNeg hpr.isRegressive ht hs]
  have hpos : 0 < 1 + α * (t - s) := by nlinarith [sub_nonneg.mpr hst]
  exact inv_anti₀ hpos (one_add_mul_le_timeScaleExp hα ht hs hst)

/-- For fixed `α > 0` and `s ∈ 𝕋`,
$\lim_{t \to +\infty,\, t \in \mathbb{T}} e_{\ominus\alpha}(t, s) = 0$. -/
theorem tendsto_timeScaleExp_circleNeg_atTop {𝕋 : TimeScale} {α : ℝ} (hα : 0 < α)
    {s : ℝ} (hs : s ∈ 𝕋) :
    Tendsto (fun t ↦ 𝕋.timeScaleExp (𝕋.circleNeg (fun _ ↦ α)) t s)
      (atTop ⊓ 𝓟 (𝕋 : Set ℝ)) (𝓝 0) := by
  have hpr := (isPosRegressive_const_nonneg 𝕋 hα.le).circleNeg
  have hnonneg : ∀ᶠ t in atTop ⊓ 𝓟 (𝕋 : Set ℝ),
      0 ≤ 𝕋.timeScaleExp (𝕋.circleNeg (fun _ ↦ α)) t s := by
    rw [eventually_inf_principal]
    filter_upwards [eventually_ge_atTop s] with t _ ht
    exact (timeScaleExp_pos_of_isPosRegressive hpr ht hs).le
  have hupper : ∀ᶠ t in atTop ⊓ 𝓟 (𝕋 : Set ℝ),
      𝕋.timeScaleExp (𝕋.circleNeg (fun _ ↦ α)) t s ≤ (1 + α * (t - s))⁻¹ := by
    rw [eventually_inf_principal]
    filter_upwards [eventually_ge_atTop s] with t hst ht
    exact timeScaleExp_circleNeg_le_inv hα.le ht hs hst
  have hlim : Tendsto (fun t : ℝ ↦ (1 + α * (t - s))⁻¹) (atTop ⊓ 𝓟 (𝕋 : Set ℝ)) (𝓝 0) := by
    refine (tendsto_inv_atTop_zero.comp ?_).mono_left inf_le_left
    refine Filter.tendsto_atTop.mpr fun B ↦ Filter.eventually_atTop.mpr ⟨s + (B - 1) / α, ?_⟩
    intro t ht
    have h1 : B - 1 ≤ (t - s) * α := (div_le_iff₀ hα).mp (by linarith)
    linarith
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim hnonneg hupper

/-- For fixed `α > 0` and `t ∈ 𝕋`,
$\lim_{s \to -\infty,\, s \in \mathbb{T}} e_{\ominus\alpha}(t, s) = 0$. -/
theorem tendsto_timeScaleExp_circleNeg_atBot {𝕋 : TimeScale} {α : ℝ} (hα : 0 < α)
    {t : ℝ} (ht : t ∈ 𝕋) :
    Tendsto (fun s ↦ 𝕋.timeScaleExp (𝕋.circleNeg (fun _ ↦ α)) t s)
      (atBot ⊓ 𝓟 (𝕋 : Set ℝ)) (𝓝 0) := by
  have hpr := (isPosRegressive_const_nonneg 𝕋 hα.le).circleNeg
  have hnonneg : ∀ᶠ s in atBot ⊓ 𝓟 (𝕋 : Set ℝ),
      0 ≤ 𝕋.timeScaleExp (𝕋.circleNeg (fun _ ↦ α)) t s := by
    rw [eventually_inf_principal]
    filter_upwards [eventually_le_atBot t] with s _ hs
    exact (timeScaleExp_pos_of_isPosRegressive hpr ht hs).le
  have hupper : ∀ᶠ s in atBot ⊓ 𝓟 (𝕋 : Set ℝ),
      𝕋.timeScaleExp (𝕋.circleNeg (fun _ ↦ α)) t s ≤ (1 + α * (t - s))⁻¹ := by
    rw [eventually_inf_principal]
    filter_upwards [eventually_le_atBot t] with s hst hs
    exact timeScaleExp_circleNeg_le_inv hα.le ht hs hst
  have hlim : Tendsto (fun s : ℝ ↦ (1 + α * (t - s))⁻¹) (atBot ⊓ 𝓟 (𝕋 : Set ℝ)) (𝓝 0) := by
    refine (tendsto_inv_atTop_zero.comp ?_).mono_left inf_le_left
    refine Filter.tendsto_atTop.mpr fun B ↦ Filter.eventually_atBot.mpr ⟨t - (B - 1) / α, ?_⟩
    intro s hs
    have h1 : B - 1 ≤ (t - s) * α := (div_le_iff₀ hα).mp (by linarith)
    linarith
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim hnonneg hupper

private lemma timeScaleExp_sigma {𝕋 : TimeScale} {p : ℝ → ℝ} (hp : 𝕋.IsRegressive p)
    {τ s : ℝ} (hτ : τ ∈ 𝕋) (hs : s ∈ 𝕋) :
    𝕋.timeScaleExp p (𝕋.sigma τ) s = (1 + 𝕋.mu τ * p τ) * 𝕋.timeScaleExp p τ s := by
  by_cases hgt : ∃ v ∈ 𝕋, τ < v
  · have hde := hasDeltaDerivAt_timeScaleExp hp hs hτ hgt
    rw [hde.sigma_eq_add_mu_mul]
    ring
  · have hsig : 𝕋.sigma τ = τ := sigma_eq_self_of_not_exists hgt
    have hmu : 𝕋.mu τ = 0 := by rw [mu_def, hsig, sub_self]
    rw [hsig, hmu, zero_mul, add_zero, one_mul]

private lemma isRdContinuous_timeScaleExp_left {𝕋 : TimeScale} {p : ℝ → ℝ}
    (hp : 𝕋.IsRdContinuous p) {s : ℝ} (hs : s ∈ 𝕋) :
    𝕋.IsRdContinuous (fun τ ↦ 𝕋.timeScaleExp p τ s) := by
  refine continuousOn_isRdContinuous fun u hu ↦ ?_
  have hcI := hp.cylinderTransformC.continuousWithinAt_signedDeltaIntegral hs hu
  have hcC := Complex.continuous_exp.continuousAt.comp_continuousWithinAt hcI
  exact Complex.continuous_re.continuousAt.comp_continuousWithinAt hcC

/-- Forward jump identity for the negated exponential:
$e_{\ominus p}(s, \sigma(\tau)) = (1 + \mu(\tau) p(\tau)) e_{\ominus p}(s, \tau)$. -/
theorem timeScaleExp_circleNeg_sigma {𝕋 : TimeScale} {p : ℝ → ℝ} (hp : 𝕋.IsRegressive p)
    {s τ : ℝ} (hs : s ∈ 𝕋) (hτ : τ ∈ 𝕋) :
    𝕋.timeScaleExp (𝕋.circleNeg p) s (𝕋.sigma τ) =
      (1 + 𝕋.mu τ * p τ) * 𝕋.timeScaleExp (𝕋.circleNeg p) s τ := by
  have hsig : 𝕋.sigma τ ∈ 𝕋 := sigma_mem hτ
  rw [timeScaleExp_circleNeg hp hs hsig, timeScaleExp_symm hp hsig hs, inv_inv,
    timeScaleExp_circleNeg hp hs hτ, timeScaleExp_symm hp hτ hs, inv_inv]
  exact timeScaleExp_sigma hp hτ hs

/-- Exact evaluation of
$\int_a^b (-(\ominus p)(\tau)) e_{\ominus p}(s, \sigma(\tau))\,\Delta\tau =
e_{\ominus p}(s, b) - e_{\ominus p}(s, a)$. -/
theorem deltaIntegral_neg_circleNeg_mul_timeScaleExp_sigma {𝕋 : TimeScale} {p : ℝ → ℝ}
    (hp : 𝕋.IsRegressive p) {a b s : ℝ} (ha : a ∈ 𝕋) (hb : b ∈ 𝕋) (hs : s ∈ 𝕋)
    (hab : a ≤ b) :
    𝕋.deltaIntegral a b
        (fun τ ↦ -(𝕋.circleNeg p τ) * 𝕋.timeScaleExp (𝕋.circleNeg p) s (𝕋.sigma τ)) =
      𝕋.timeScaleExp (𝕋.circleNeg p) s b - 𝕋.timeScaleExp (𝕋.circleNeg p) s a := by
  let F : ℝ → ℝ := fun τ ↦ 𝕋.timeScaleExp p τ s
  have hF_eq : ∀ τ ∈ 𝕋, 𝕋.timeScaleExp (𝕋.circleNeg p) s τ = F τ := fun τ hτ ↦ by
    rw [timeScaleExp_circleNeg hp hs hτ, timeScaleExp_symm hp hτ hs, inv_inv]
  have hF_rd : 𝕋.IsRdContinuous F := isRdContinuous_timeScaleExp_left hp.1 hs
  have hF_cont : ContinuousOn F (𝕋.Icc a b) := fun u hu ↦
    (Complex.continuous_re.continuousAt.comp_continuousWithinAt
      (Complex.continuous_exp.continuousAt.comp_continuousWithinAt
        (hp.1.cylinderTransformC.continuousWithinAt_signedDeltaIntegral hs
          (mem_Icc.mp hu).2.2))).mono (𝕋.Icc_subset_carrier _ _)
  have hcongr_fun : ∀ τ ∈ 𝕋.Ico a b,
      -(𝕋.circleNeg p τ) * 𝕋.timeScaleExp (𝕋.circleNeg p) s (𝕋.sigma τ) = p τ * F τ :=
    fun τ hτ ↦ by
      have hτm := (mem_Ico.mp hτ).2.2
      have hne : 1 + p τ * 𝕋.mu τ ≠ 0 := by
        rw [mul_comm]
        exact hp.one_add_mu_mul_ne_zero hτm
      rw [timeScaleExp_circleNeg_sigma hp hs hτm, hF_eq τ hτm, circleNeg_def]
      field_simp [hne]
  have hint_eq : 𝕋.deltaIntegral a b
        (fun τ ↦ -(𝕋.circleNeg p τ) * 𝕋.timeScaleExp (𝕋.circleNeg p) s (𝕋.sigma τ)) =
      𝕋.deltaIntegral a b (fun τ ↦ p τ * F τ) := by
    rw [deltaIntegral_def, deltaIntegral_def]
    exact setIntegral_congr_fun (𝕋.measurableSet_Ico a b) hcongr_fun
  have hderiv : ∀ τ ∈ 𝕋.Ico a b, 𝕋.HasDeltaDerivAt F (p τ * F τ) τ := fun τ hτ ↦
    hasDeltaDerivAt_timeScaleExp hp hs (mem_Ico.mp hτ).2.2 ⟨b, hb, (mem_Ico.mp hτ).2.1⟩
  rw [hint_eq, hF_eq b hb, hF_eq a ha]
  exact (deltaIntegral_eq_sub_of_hasDeltaDerivAt ha hb hab hF_cont (hp.1.mul hF_rd) hderiv).symm

/-- Upper bound on the $\Delta$-integral of $e_{\ominus\alpha}(s, \sigma(\tau))$ on
`𝕋.Ico a b` with graininess bound `𝕋.mu τ ≤ μtilde`. -/
theorem deltaIntegral_timeScaleExp_circleNeg_sigma_le {𝕋 : TimeScale} {α μtilde a b s : ℝ}
    (hα : 0 < α) (ha : a ∈ 𝕋) (hb : b ∈ 𝕋) (hs : s ∈ 𝕋) (hab : a ≤ b)
    (hmu : ∀ τ ∈ 𝕋.Ico a b, 𝕋.mu τ ≤ μtilde) :
    𝕋.deltaIntegral a b
        (fun τ ↦ 𝕋.timeScaleExp (𝕋.circleNeg (fun _ ↦ α)) s (𝕋.sigma τ)) ≤
      ((1 + μtilde * α) / α) *
        (𝕋.timeScaleExp (𝕋.circleNeg (fun _ ↦ α)) s b -
          𝕋.timeScaleExp (𝕋.circleNeg (fun _ ↦ α)) s a) := by
  let p : ℝ → ℝ := fun _ ↦ α
  have hpr := isPosRegressive_const_nonneg 𝕋 hα.le
  let F : ℝ → ℝ := fun τ ↦ 𝕋.timeScaleExp p τ s
  have hF_rd : 𝕋.IsRdContinuous F := isRdContinuous_timeScaleExp_left hpr.1 hs
  let f : ℝ → ℝ := fun τ ↦ 𝕋.timeScaleExp (𝕋.circleNeg p) s (𝕋.sigma τ)
  let g : ℝ → ℝ := fun τ ↦ ((1 + μtilde * α) / α) * (-(𝕋.circleNeg p τ) * f τ)
  have hf_eq : ∀ τ ∈ 𝕋, (1 + 𝕋.mu τ * α) * F τ = f τ := fun τ hτ ↦ by
    dsimp [f, F]
    rw [timeScaleExp_circleNeg_sigma hpr.isRegressive hs hτ,
      timeScaleExp_circleNeg hpr.isRegressive hs hτ,
      timeScaleExp_symm hpr.isRegressive hτ hs, inv_inv]
  have hf_rd : 𝕋.IsRdContinuous f :=
    (((isRdContinuous_const 𝕋 1).add (𝕋.isRdContinuous_mu.mul (isRdContinuous_const 𝕋 α))).mul
      hF_rd).congr_carrier hf_eq
  have hg_rd : 𝕋.IsRdContinuous g :=
    (isRdContinuous_const 𝕋 ((1 + μtilde * α) / α)).mul
      (hpr.isRegressive.circleNeg.1.neg.mul hf_rd)
  have hfg : ∀ τ ∈ 𝕋.Ico a b, f τ ≤ g τ := fun τ hτ ↦ by
    have hτm := (mem_Ico.mp hτ).2.2
    have hF_pos : 0 < F τ := timeScaleExp_pos_of_isPosRegressive hpr hτm hs
    have hne : 1 + α * 𝕋.mu τ ≠ 0 := by
      rw [mul_comm]
      exact (hpr.one_add_mu_mul_pos hτm).ne'
    have hf_val : f τ = (1 + 𝕋.mu τ * α) * F τ := (hf_eq τ hτm).symm
    have hg_val : g τ = (1 + μtilde * α) * F τ := by
      dsimp [g, p]
      rw [hf_val, circleNeg_def]
      field_simp [hne, hα.ne']
    rw [hf_val, hg_val]
    exact mul_le_mul_of_nonneg_right (by nlinarith [hmu τ hτ]) hF_pos.le
  have hmono := deltaIntegral_mono (hf_rd.integrableOn_deltaMeasure_Ico ha hb)
    (hg_rd.integrableOn_deltaMeasure_Ico ha hb) hfg
  have hg_int : 𝕋.deltaIntegral a b g =
      ((1 + μtilde * α) / α) *
        (𝕋.timeScaleExp (𝕋.circleNeg p) s b - 𝕋.timeScaleExp (𝕋.circleNeg p) s a) := by
    dsimp [g]
    rw [deltaIntegral_def, integral_const_mul, ← deltaIntegral_def,
      deltaIntegral_neg_circleNeg_mul_timeScaleExp_sigma hpr.isRegressive ha hb hs hab]
  exact hmono.trans_eq hg_int

/-- Uniform upper bound $\int_a^b e_{\ominus\alpha}(s, \sigma(\tau))\,\Delta\tau \le
\frac{1 + \tilde{\mu}\alpha}{\alpha}$ when `0 < α`, `0 ≤ μtilde`, `a ≤ b ≤ s`, and
`𝕋.mu τ ≤ μtilde` on `𝕋.Ico a b`. -/
theorem deltaIntegral_timeScaleExp_circleNeg_sigma_le_div {𝕋 : TimeScale} {α μtilde a b s : ℝ}
    (hα : 0 < α) (hmu_nn : 0 ≤ μtilde) (ha : a ∈ 𝕋) (hb : b ∈ 𝕋) (hs : s ∈ 𝕋)
    (hab : a ≤ b) (hbs : b ≤ s) (hmu : ∀ τ ∈ 𝕋.Ico a b, 𝕋.mu τ ≤ μtilde) :
    𝕋.deltaIntegral a b
        (fun τ ↦ 𝕋.timeScaleExp (𝕋.circleNeg (fun _ ↦ α)) s (𝕋.sigma τ)) ≤
      (1 + μtilde * α) / α := by
  have h1 := deltaIntegral_timeScaleExp_circleNeg_sigma_le hα ha hb hs hab hmu
  have h2 : 𝕋.timeScaleExp (𝕋.circleNeg (fun _ ↦ α)) s b ≤ 1 :=
    timeScaleExp_circleNeg_le_one hα.le hs hb hbs
  have h3 : 0 ≤ 𝕋.timeScaleExp (𝕋.circleNeg (fun _ ↦ α)) s a :=
    (timeScaleExp_pos_of_isPosRegressive (isPosRegressive_const_nonneg 𝕋 hα.le).circleNeg
      hs ha).le
  have hcoef : 0 ≤ (1 + μtilde * α) / α := by positivity
  exact h1.trans (by nlinarith)

end GeneralizedExponential

/-! ### 3. Canonical Time-Scale Exponential Specializations -/

section Specializations

/-- On `TimeScale.real`, `e_p(t, s)` equals `Real.exp (∫ τ in s..t, p τ)`. -/
theorem timeScaleExp_real_eq {p : ℝ → ℝ} (hp : TimeScale.real.IsRdContinuous p) (t s : ℝ) :
    TimeScale.real.timeScaleExp p t s = Real.exp (∫ τ in s..t, p τ) := by
  have hpr : TimeScale.real.IsPosRegressive p := ⟨hp, fun τ _ ↦ by simp⟩
  rw [timeScaleExp_eq_exp_of_isPosRegressive hpr (mem_real t) (mem_real s)]
  congr 1
  have hcongr : ∀ a b : ℝ, a ≤ b →
      ∫ τ in TimeScale.real.Ico a b, cylinderTransform (TimeScale.real.mu τ) (p τ)
        ∂TimeScale.real.deltaMeasure =
      ∫ τ in a..b, p τ := fun a b hab ↦ by
    have hIco : TimeScale.real.Ico a b = Set.Ico a b := by
      rw [Ico_def, coe_real, Set.inter_univ]
    rw [deltaMeasure_real, hIco, setIntegral_congr_fun _root_.measurableSet_Ico (g := p)
        (fun τ _ ↦ by simp [real_mu]),
      MeasureTheory.integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab]
  by_cases hst : s ≤ t
  · rw [signedDeltaIntegral_of_le hst]
    exact hcongr s t hst
  · have hts : t < s := lt_of_not_ge hst
    rw [signedDeltaIntegral_of_lt hts, hcongr t s hts.le, intervalIntegral.integral_symm, neg_neg]

/-- On `TimeScale.real`, `e_α(t, s)` equals `Real.exp (α * (t - s))`. -/
theorem timeScaleExp_real_const (α t s : ℝ) :
    TimeScale.real.timeScaleExp (fun _ ↦ α) t s = Real.exp (α * (t - s)) := by
  rw [timeScaleExp_real_eq (isRdContinuous_const TimeScale.real α), intervalIntegral.integral_const,
    smul_eq_mul, mul_comm]

private lemma int_not_isRightDense (t : ℝ) : ¬ TimeScale.int.IsRightDense t := by
  rintro ⟨ht, -, hsig⟩
  rcases mem_int_iff.mp ht with ⟨k, rfl⟩
  rw [int_sigma] at hsig
  linarith

private lemma int_not_isLeftDense (t : ℝ) : ¬ TimeScale.int.IsLeftDense t := by
  rintro ⟨ht, -, hrho⟩
  rcases mem_int_iff.mp ht with ⟨k, rfl⟩
  rw [int_rho] at hrho
  linarith

private lemma int_isRdContinuous {Y : Type*} [TopologicalSpace Y] (f : ℝ → Y) :
    TimeScale.int.IsRdContinuous f :=
  ⟨fun _ ht ↦ absurd ht (int_not_isRightDense _),
    fun _ ht ↦ absurd ht (int_not_isLeftDense _)⟩

/-- On `TimeScale.int`, `e_p(n, m)` equals the finite product `∏ k ∈ Finset.Ico m n, (1 + p k)`
for `m ≤ n`. -/
theorem timeScaleExp_int_eq {p : ℝ → ℝ} {m n : ℤ} (hmn : m ≤ n)
    (hp : ∀ k ∈ Finset.Ico m n, 1 + p (k : ℝ) ≠ 0) :
    TimeScale.int.timeScaleExp p (n : ℝ) (m : ℝ) = ∏ k ∈ Finset.Ico m n, (1 + p (k : ℝ)) := by
  let g : ℝ → ℂ := fun τ ↦ cylinderTransformC (TimeScale.int.mu τ) (p τ)
  have hint : IntegrableOn g (TimeScale.int.Ico (m : ℝ) (n : ℝ)) TimeScale.int.deltaMeasure :=
    (int_isRdContinuous g).integrableOn_deltaMeasure_Ico (intCast_mem_int m) (intCast_mem_int n)
  have hsum : (∫ τ in TimeScale.int.Ico (m : ℝ) (n : ℝ), g τ ∂TimeScale.int.deltaMeasure) =
      ∑ k ∈ Finset.Ico m n, g (k : ℝ) := by
    apply Complex.ext
    · have hre : (∫ τ in TimeScale.int.Ico (m : ℝ) (n : ℝ), g τ ∂TimeScale.int.deltaMeasure).re =
          TimeScale.int.deltaIntegral (m : ℝ) (n : ℝ) (fun τ ↦ (g τ).re) := by
        change Complex.reCLM
            (∫ τ in TimeScale.int.Ico (m : ℝ) (n : ℝ), g τ ∂TimeScale.int.deltaMeasure) = _
        rw [← Complex.reCLM.integral_comp_comm hint, deltaIntegral_def]
        rfl
      rw [hre, deltaIntegral_int_eq, Complex.re_sum]
    · have him : (∫ τ in TimeScale.int.Ico (m : ℝ) (n : ℝ), g τ ∂TimeScale.int.deltaMeasure).im =
          TimeScale.int.deltaIntegral (m : ℝ) (n : ℝ) (fun τ ↦ (g τ).im) := by
        change Complex.imCLM
            (∫ τ in TimeScale.int.Ico (m : ℝ) (n : ℝ), g τ ∂TimeScale.int.deltaMeasure) = _
        rw [← Complex.imCLM.integral_comp_comm hint, deltaIntegral_def]
        rfl
      rw [him, deltaIntegral_int_eq, Complex.im_sum]
  have hmn_real : (m : ℝ) ≤ (n : ℝ) := Int.cast_le.mpr hmn
  have hprod : TimeScale.int.timeScaleExpC p (n : ℝ) (m : ℝ) =
      ((∏ k ∈ Finset.Ico m n, (1 + p (k : ℝ)) : ℝ) : ℂ) := by
    rw [timeScaleExpC_def, signedDeltaIntegral_of_le hmn_real]
    change Complex.exp (∫ τ in TimeScale.int.Ico (m : ℝ) (n : ℝ), g τ ∂TimeScale.int.deltaMeasure) =
      _
    rw [hsum, Complex.exp_sum]
    push_cast
    refine Finset.prod_congr rfl fun k hk ↦ ?_
    dsimp [g]
    rw [int_mu k, cylinderTransformC_of_ne_zero one_ne_zero]
    simp only [Complex.ofReal_one, div_one, one_mul]
    have hne : (1 + (p (k : ℝ) : ℂ)) ≠ 0 := by
      rw [show (1 + (p (k : ℝ) : ℂ)) = ((1 + p (k : ℝ) : ℝ) : ℂ) by push_cast; rfl]
      exact Complex.ofReal_ne_zero.mpr (hp k hk)
    exact Complex.exp_log hne
  rw [timeScaleExp_def, hprod, Complex.ofReal_re]

/-- On `TimeScale.int`, `e_α(n, m) = (1 + α) ^ (n - m).toNat` whenever `1 + α ≠ 0` and
`m ≤ n`. -/
theorem timeScaleExp_int_const {α : ℝ} (hα : 1 + α ≠ 0) {m n : ℤ} (hmn : m ≤ n) :
    TimeScale.int.timeScaleExp (fun _ ↦ α) (n : ℝ) (m : ℝ) = (1 + α) ^ (n - m).toNat := by
  rw [timeScaleExp_int_eq hmn (fun _ _ ↦ hα), Finset.prod_const, Int.card_Ico]

end Specializations

end TimeScale

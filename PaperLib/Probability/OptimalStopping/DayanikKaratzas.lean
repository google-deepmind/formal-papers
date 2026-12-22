module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Slope
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Dayanik–Karatzas Geometric Framework for Brownian Optimal Stopping

One-dimensional Dayanik–Karatzas scale transformation and greatest non-positive convex minorant
framework for discounted Brownian optimal stopping ($\alpha > 0$): generator $\mathcal{G}$,
resolvent $\mathcal{G} - \alpha$, fundamental solutions $\phi_\alpha, \psi_\alpha$, scale ratio
$F_\alpha = \psi_\alpha/\phi_\alpha$, order isomorphism $\mathbb{R} \simeq_o (0, \infty)$,
forward/inverse transforms, first/second-derivative formulas, convexity transfer, horizontal-ray and
double-tangency greatest non-positive convex minorants, quadratic running-cost potential, and
positive/negative non-vacuity witnesses.

## Main declarations

* `brownianGenerator`, `brownianResolvent`, `brownianDecayRate`, `brownianPhi`, `brownianPsi`,
  `brownianResolvent_brownianPhi`, `brownianResolvent_brownianPsi`.
* `brownianScaleRatio`, `brownianScaleRatioInv`, `brownianScaleOrderIso`, `dayanikTransform`,
  `dayanikInverseTransform`.
* `hasDerivAt_dayanikTransform`, `hasDerivAt_deriv_dayanikTransform`,
  `deriv_deriv_dayanikTransform_{pos,neg,eq_zero,nonneg,nonpos}_iff`,
  `{convex,concave,strictConvex,strictConcave}On_dayanikTransform_of_resolvent_*`,
  `hasDerivAt_dayanikInverseTransform`, `brownianResolvent_dayanikInverseTransform`,
  `brownianResolvent_dayanikInverseTransform_affine`.
* `IsNonposConvexMinorantOn`, `IsGreatestNonposConvexMinorantOn`,
  `antitoneOn_Ici_of_convexOn_bddAbove`, `horizontalRayMinorant`, `chordLine`,
  `doubleTangencyMinorant`, `quadraticRunningCostPotential`.
-/

@[expose] public section

namespace ProbabilityTheory

open Filter Set
open scoped Topology

section BrownianGeneratorAndSolutions

/-- The Brownian infinitesimal generator $\mathcal{G} u(x) = \frac{1}{2} u''(x)$. -/
noncomputable def brownianGenerator (u : ℝ → ℝ) (x : ℝ) : ℝ := (1 / 2 : ℝ) * deriv (deriv u) x

lemma brownianGenerator_def (u : ℝ → ℝ) (x : ℝ) :
    brownianGenerator u x = (1 / 2 : ℝ) * deriv (deriv u) x := rfl

/-- The $\alpha$-resolvent $(\mathcal{G} - \alpha) u(x) = \frac{1}{2} u''(x) - \alpha u(x)$. -/
noncomputable def brownianResolvent (α : ℝ) (u : ℝ → ℝ) (x : ℝ) : ℝ :=
  brownianGenerator u x - α * u x

lemma brownianResolvent_def (α : ℝ) (u : ℝ → ℝ) (x : ℝ) :
    brownianResolvent α u x = brownianGenerator u x - α * u x := rfl

/-- The characteristic decay rate $\sqrt{2\alpha}$ associated with discount rate $\alpha$. -/
noncomputable def brownianDecayRate (α : ℝ) : ℝ := Real.sqrt (2 * α)

lemma brownianDecayRate_def (α : ℝ) : brownianDecayRate α = Real.sqrt (2 * α) := rfl

theorem brownianDecayRate_pos {α : ℝ} (hα : 0 < α) : 0 < brownianDecayRate α :=
  Real.sqrt_pos.mpr (by linarith)

theorem brownianDecayRate_ne_zero {α : ℝ} (hα : 0 < α) : brownianDecayRate α ≠ 0 :=
  (brownianDecayRate_pos hα).ne'

theorem brownianDecayRate_sq {α : ℝ} (hα : 0 ≤ α) : brownianDecayRate α ^ 2 = 2 * α :=
  Real.sq_sqrt (by linarith)

/-- Decreasing fundamental solution $\phi_\alpha(x) = e^{-\sqrt{2\alpha}\,x}$. -/
noncomputable def brownianPhi (α x : ℝ) : ℝ := Real.exp (-Real.sqrt (2 * α) * x)

lemma brownianPhi_def (α x : ℝ) : brownianPhi α x = Real.exp (-Real.sqrt (2 * α) * x) := rfl

/-- Increasing fundamental solution $\psi_\alpha(x) = e^{\sqrt{2\alpha}\,x}$. -/
noncomputable def brownianPsi (α x : ℝ) : ℝ := Real.exp (Real.sqrt (2 * α) * x)

lemma brownianPsi_def (α x : ℝ) : brownianPsi α x = Real.exp (Real.sqrt (2 * α) * x) := rfl

theorem brownianPhi_pos (α x : ℝ) : 0 < brownianPhi α x := Real.exp_pos _

theorem brownianPhi_ne_zero (α x : ℝ) : brownianPhi α x ≠ 0 := (brownianPhi_pos α x).ne'

theorem brownianPsi_pos (α x : ℝ) : 0 < brownianPsi α x := Real.exp_pos _

theorem brownianPsi_ne_zero (α x : ℝ) : brownianPsi α x ≠ 0 := (brownianPsi_pos α x).ne'

@[simp] theorem brownianPhi_zero (α : ℝ) : brownianPhi α 0 = 1 := by simp [brownianPhi_def]

@[simp] theorem brownianPsi_zero (α : ℝ) : brownianPsi α 0 = 1 := by simp [brownianPsi_def]

@[simp] theorem brownianPhi_mul_psi (α x : ℝ) : brownianPhi α x * brownianPsi α x = 1 := by
  rw [brownianPhi_def, brownianPsi_def, ← Real.exp_add,
    show -Real.sqrt (2 * α) * x + Real.sqrt (2 * α) * x = 0 by ring, Real.exp_zero]

@[simp] theorem inv_brownianPhi (α x : ℝ) : (brownianPhi α x)⁻¹ = brownianPsi α x := by
  rw [brownianPhi_def, brownianPsi_def, ← Real.exp_neg]; congr 1; ring

@[simp] theorem inv_brownianPsi (α x : ℝ) : (brownianPsi α x)⁻¹ = brownianPhi α x := by
  rw [brownianPsi_def, brownianPhi_def, ← Real.exp_neg]; congr 1; ring

theorem strictAnti_brownianPhi {α : ℝ} (hα : 0 < α) : StrictAnti (brownianPhi α) := fun _ _ h ↦ by
  have := Real.sqrt_pos.mpr (by linarith : 0 < 2 * α)
  rw [brownianPhi_def, brownianPhi_def, Real.exp_lt_exp]; nlinarith

theorem strictMono_brownianPsi {α : ℝ} (hα : 0 < α) : StrictMono (brownianPsi α) := fun _ _ h ↦ by
  have := Real.sqrt_pos.mpr (by linarith : 0 < 2 * α)
  rw [brownianPsi_def, brownianPsi_def, Real.exp_lt_exp]; nlinarith

theorem continuous_brownianPhi (α : ℝ) : Continuous (brownianPhi α) :=
  Real.continuous_exp.comp (continuous_const.mul continuous_id)

theorem continuous_brownianPsi (α : ℝ) : Continuous (brownianPsi α) :=
  Real.continuous_exp.comp (continuous_const.mul continuous_id)

theorem hasDerivAt_brownianPhi (α x : ℝ) :
    HasDerivAt (brownianPhi α) (-Real.sqrt (2 * α) * brownianPhi α x) x := by
  change HasDerivAt (fun z ↦ Real.exp (-Real.sqrt (2 * α) * z)) _ x
  convert (by simpa using (hasDerivAt_id x).const_mul (-Real.sqrt (2 * α)) :
    HasDerivAt (fun z ↦ -Real.sqrt (2 * α) * z) (-Real.sqrt (2 * α)) x).exp using 1
  rw [brownianPhi_def]; ring

theorem hasDerivAt_brownianPsi (α x : ℝ) :
    HasDerivAt (brownianPsi α) (Real.sqrt (2 * α) * brownianPsi α x) x := by
  change HasDerivAt (fun z ↦ Real.exp (Real.sqrt (2 * α) * z)) _ x
  convert (by simpa using (hasDerivAt_id x).const_mul (Real.sqrt (2 * α)) :
    HasDerivAt (fun z ↦ Real.sqrt (2 * α) * z) (Real.sqrt (2 * α)) x).exp using 1
  rw [brownianPsi_def]; ring

/-- `brownianPhi α` solves $(\mathcal{G} - \alpha)\phi_\alpha = 0$ for every $\alpha \ge 0$. -/
theorem brownianResolvent_brownianPhi {α : ℝ} (hα : 0 ≤ α) (x : ℝ) :
    brownianResolvent α (brownianPhi α) x = 0 := by
  have hd2 : HasDerivAt (deriv (brownianPhi α)) (Real.sqrt (2 * α) ^ 2 * brownianPhi α x) x := by
    rw [show deriv (brownianPhi α) = fun z ↦ -Real.sqrt (2 * α) * brownianPhi α z from
      funext fun z ↦ (hasDerivAt_brownianPhi α z).deriv]
    convert (hasDerivAt_brownianPhi α x).const_mul (-Real.sqrt (2 * α)) using 1; ring
  rw [brownianResolvent_def, brownianGenerator_def, hd2.deriv, Real.sq_sqrt (by linarith)]; ring

/-- `brownianPsi α` solves $(\mathcal{G} - \alpha)\psi_\alpha = 0$ for every $\alpha \ge 0$. -/
theorem brownianResolvent_brownianPsi {α : ℝ} (hα : 0 ≤ α) (x : ℝ) :
    brownianResolvent α (brownianPsi α) x = 0 := by
  have hd2 : HasDerivAt (deriv (brownianPsi α)) (Real.sqrt (2 * α) ^ 2 * brownianPsi α x) x := by
    rw [show deriv (brownianPsi α) = fun z ↦ Real.sqrt (2 * α) * brownianPsi α z from
      funext fun z ↦ (hasDerivAt_brownianPsi α z).deriv]
    convert (hasDerivAt_brownianPsi α x).const_mul (Real.sqrt (2 * α)) using 1; ring
  rw [brownianResolvent_def, brownianGenerator_def, hd2.deriv, Real.sq_sqrt (by linarith)]; ring

end BrownianGeneratorAndSolutions

section ScaleRatioAndTransform

/-- The scale ratio $F_\alpha(x) = \psi_\alpha(x)/\phi_\alpha(x) = e^{2\sqrt{2\alpha}\,x}$. -/
noncomputable def brownianScaleRatio (α x : ℝ) : ℝ := brownianPsi α x / brownianPhi α x

lemma brownianScaleRatio_def (α x : ℝ) :
    brownianScaleRatio α x = brownianPsi α x / brownianPhi α x := rfl

theorem brownianScaleRatio_eq_exp (α x : ℝ) :
    brownianScaleRatio α x = Real.exp (2 * Real.sqrt (2 * α) * x) := by
  rw [brownianScaleRatio_def, brownianPsi_def, brownianPhi_def, ← Real.exp_sub]; congr 1; ring

theorem brownianScaleRatio_eq_psi_sq (α x : ℝ) : brownianScaleRatio α x = brownianPsi α x ^ 2 := by
  rw [brownianScaleRatio_def, div_eq_mul_inv, inv_brownianPhi, sq]

theorem brownianScaleRatio_pos (α x : ℝ) : 0 < brownianScaleRatio α x :=
  div_pos (brownianPsi_pos α x) (brownianPhi_pos α x)

theorem brownianScaleRatio_ne_zero (α x : ℝ) : brownianScaleRatio α x ≠ 0 :=
  (brownianScaleRatio_pos α x).ne'

@[simp] theorem brownianScaleRatio_zero (α : ℝ) : brownianScaleRatio α 0 = 1 := by
  simp [brownianScaleRatio_def]

@[simp] theorem brownianPhi_mul_scaleRatio (α x : ℝ) :
    brownianPhi α x * brownianScaleRatio α x = brownianPsi α x :=
  mul_div_cancel₀ _ (brownianPhi_ne_zero α x)

theorem continuous_brownianScaleRatio (α : ℝ) : Continuous (brownianScaleRatio α) :=
  (continuous_brownianPsi α).div (continuous_brownianPhi α) (brownianPhi_ne_zero α)

theorem strictMono_brownianScaleRatio {α : ℝ} (hα : 0 < α) :
    StrictMono (brownianScaleRatio α) := fun _ _ hxy ↦ by
  have := Real.sqrt_pos.mpr (by linarith : 0 < 2 * α)
  rw [brownianScaleRatio_eq_exp, brownianScaleRatio_eq_exp, Real.exp_lt_exp]; nlinarith

theorem hasDerivAt_brownianScaleRatio (α x : ℝ) :
    HasDerivAt (brownianScaleRatio α) (2 * Real.sqrt (2 * α) * brownianScaleRatio α x) x := by
  rw [show brownianScaleRatio α = fun z ↦ Real.exp (2 * Real.sqrt (2 * α) * z) from
    funext (brownianScaleRatio_eq_exp α)]
  convert (by simpa using (hasDerivAt_id x).const_mul (2 * Real.sqrt (2 * α)) :
    HasDerivAt (fun z ↦ 2 * Real.sqrt (2 * α) * z) (2 * Real.sqrt (2 * α)) x).exp using 1; ring

/-- The inverse scale ratio $F_\alpha^{-1}(y) = \log y / (2\sqrt{2\alpha})$ on $(0, \infty)$. -/
noncomputable def brownianScaleRatioInv (α y : ℝ) : ℝ := Real.log y / (2 * Real.sqrt (2 * α))

lemma brownianScaleRatioInv_def (α y : ℝ) :
    brownianScaleRatioInv α y = Real.log y / (2 * Real.sqrt (2 * α)) := rfl

@[simp] theorem brownianScaleRatioInv_one (α : ℝ) : brownianScaleRatioInv α 1 = 0 := by
  simp [brownianScaleRatioInv_def]

theorem brownianScaleRatioInv_brownianScaleRatio {α : ℝ} (hα : 0 < α) (x : ℝ) :
    brownianScaleRatioInv α (brownianScaleRatio α x) = x := by
  have : Real.sqrt (2 * α) ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
  rw [brownianScaleRatioInv_def, brownianScaleRatio_eq_exp, Real.log_exp]; field_simp

theorem brownianScaleRatio_brownianScaleRatioInv {α y : ℝ} (hα : 0 < α) (hy : 0 < y) :
    brownianScaleRatio α (brownianScaleRatioInv α y) = y := by
  have : Real.sqrt (2 * α) ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
  rw [brownianScaleRatio_eq_exp, brownianScaleRatioInv_def,
    show 2 * Real.sqrt (2 * α) * (Real.log y / (2 * Real.sqrt (2 * α))) = Real.log y by field_simp,
    Real.exp_log hy]

theorem strictMonoOn_brownianScaleRatioInv {α : ℝ} (hα : 0 < α) :
    StrictMonoOn (brownianScaleRatioInv α) (Ioi 0) := fun _ hy₁ _ _ hlt ↦
  div_lt_div_of_pos_right (Real.log_lt_log hy₁ hlt)
    (by linarith [Real.sqrt_pos.mpr (by linarith : 0 < 2 * α)])

theorem continuousOn_brownianScaleRatioInv (α : ℝ) :
    ContinuousOn (brownianScaleRatioInv α) (Ioi 0) :=
  (Real.continuousOn_log.mono fun _ hy ↦ ne_of_gt hy).div_const _

theorem hasDerivAt_brownianScaleRatioInv {α y : ℝ} (hα : 0 < α) (hy : 0 < y) :
    HasDerivAt (brownianScaleRatioInv α) (1 / (2 * Real.sqrt (2 * α) * y)) y := by
  change HasDerivAt (fun z ↦ Real.log z / (2 * Real.sqrt (2 * α))) _ y
  have : Real.sqrt (2 * α) ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
  convert (Real.hasDerivAt_log hy.ne').div_const (2 * Real.sqrt (2 * α)) using 1; field_simp

/-- The exact order isomorphism $F_\alpha : \mathbb{R} \simeq_o (0, \infty)$ for $\alpha > 0$. -/
noncomputable def brownianScaleOrderIso (α : ℝ) (hα : 0 < α) : ℝ ≃o Ioi (0 : ℝ) where
  toFun x := ⟨brownianScaleRatio α x, brownianScaleRatio_pos α x⟩
  invFun y := brownianScaleRatioInv α y.val
  left_inv x := brownianScaleRatioInv_brownianScaleRatio hα x
  right_inv y := Subtype.ext (brownianScaleRatio_brownianScaleRatioInv hα y.property)
  map_rel_iff' := (strictMono_brownianScaleRatio hα).le_iff_le

@[simp] theorem brownianScaleOrderIso_apply (α : ℝ) (hα : 0 < α) (x : ℝ) :
    (brownianScaleOrderIso α hα x : ℝ) = brownianScaleRatio α x := rfl

@[simp] theorem brownianScaleOrderIso_symm_apply (α : ℝ) (hα : 0 < α) (y : Ioi (0 : ℝ)) :
    (brownianScaleOrderIso α hα).symm y = brownianScaleRatioInv α y.val := rfl

/-- Forward transform $H(y) = h(F_\alpha^{-1}(y)) / \phi_\alpha(F_\alpha^{-1}(y))$. -/
noncomputable def dayanikTransform (α : ℝ) (h : ℝ → ℝ) (y : ℝ) : ℝ :=
  h (brownianScaleRatioInv α y) / brownianPhi α (brownianScaleRatioInv α y)

lemma dayanikTransform_def (α : ℝ) (h : ℝ → ℝ) (y : ℝ) :
    dayanikTransform α h y =
      h (brownianScaleRatioInv α y) / brownianPhi α (brownianScaleRatioInv α y) := rfl

/-- Inverse Dayanik–Karatzas transform $u(x) = \phi_\alpha(x)\,W(F_\alpha(x))$. -/
noncomputable def dayanikInverseTransform (α : ℝ) (W : ℝ → ℝ) (x : ℝ) : ℝ :=
  brownianPhi α x * W (brownianScaleRatio α x)

lemma dayanikInverseTransform_def (α : ℝ) (W : ℝ → ℝ) (x : ℝ) :
    dayanikInverseTransform α W x = brownianPhi α x * W (brownianScaleRatio α x) := rfl

theorem dayanikTransform_comp_scaleRatio {α : ℝ} (hα : 0 < α) (h : ℝ → ℝ) (x : ℝ) :
    dayanikTransform α h (brownianScaleRatio α x) = h x / brownianPhi α x := by
  rw [dayanikTransform_def, brownianScaleRatioInv_brownianScaleRatio hα]

theorem dayanikInverseTransform_dayanikTransform {α : ℝ} (hα : 0 < α) (h : ℝ → ℝ) (x : ℝ) :
    dayanikInverseTransform α (dayanikTransform α h) x = h x := by
  rw [dayanikInverseTransform_def, dayanikTransform_comp_scaleRatio hα,
    mul_div_cancel₀ _ (brownianPhi_ne_zero α x)]

theorem dayanikTransform_dayanikInverseTransform {α y : ℝ} (hα : 0 < α) (W : ℝ → ℝ)
    (hy : 0 < y) : dayanikTransform α (dayanikInverseTransform α W) y = W y := by
  rw [dayanikTransform_def, dayanikInverseTransform_def,
    brownianScaleRatio_brownianScaleRatioInv hα hy,
    mul_div_cancel_left₀ _ (brownianPhi_ne_zero α _)]

@[simp] theorem dayanikTransform_zero (α y : ℝ) : dayanikTransform α (fun _ ↦ 0) y = 0 := by
  simp [dayanikTransform_def]

theorem dayanikTransform_add (α : ℝ) (h₁ h₂ : ℝ → ℝ) (y : ℝ) :
    dayanikTransform α (fun x ↦ h₁ x + h₂ x) y =
      dayanikTransform α h₁ y + dayanikTransform α h₂ y := add_div _ _ _

theorem dayanikTransform_sub (α : ℝ) (h₁ h₂ : ℝ → ℝ) (y : ℝ) :
    dayanikTransform α (fun x ↦ h₁ x - h₂ x) y =
      dayanikTransform α h₁ y - dayanikTransform α h₂ y := sub_div _ _ _

theorem dayanikTransform_const_mul (α c : ℝ) (h : ℝ → ℝ) (y : ℝ) :
    dayanikTransform α (fun x ↦ c * h x) y = c * dayanikTransform α h y := mul_div_assoc _ _ _

theorem dayanikTransform_le_iff (α : ℝ) (h₁ h₂ : ℝ → ℝ) (y : ℝ) :
    dayanikTransform α h₁ y ≤ dayanikTransform α h₂ y ↔
      h₁ (brownianScaleRatioInv α y) ≤ h₂ (brownianScaleRatioInv α y) :=
  div_le_div_iff_of_pos_right (brownianPhi_pos α _)

theorem dayanikTransform_mono {α : ℝ} {h₁ h₂ : ℝ → ℝ} (h : ∀ x, h₁ x ≤ h₂ x) (y : ℝ) :
    dayanikTransform α h₁ y ≤ dayanikTransform α h₂ y := (dayanikTransform_le_iff ..).mpr (h _)

theorem dayanikTransform_nonpos_iff (α : ℝ) (h : ℝ → ℝ) (y : ℝ) :
    dayanikTransform α h y ≤ 0 ↔ h (brownianScaleRatioInv α y) ≤ 0 := by
  simpa [dayanikTransform_zero] using dayanikTransform_le_iff α h (fun _ ↦ 0) y

theorem dayanikTransform_eq_zero_iff (α : ℝ) (h : ℝ → ℝ) (y : ℝ) :
    dayanikTransform α h y = 0 ↔ h (brownianScaleRatioInv α y) = 0 := by
  rw [dayanikTransform_def, div_eq_zero_iff]; simp [brownianPhi_ne_zero]

theorem dayanikTransform_min (α : ℝ) (h₁ h₂ : ℝ → ℝ) (y : ℝ) :
    dayanikTransform α (fun x ↦ min (h₁ x) (h₂ x)) y =
      min (dayanikTransform α h₁ y) (dayanikTransform α h₂ y) := by
  simp only [dayanikTransform_def, div_eq_mul_inv, inv_brownianPhi]
  exact min_mul_of_nonneg _ _ (brownianPsi_pos α _).le

@[simp] theorem dayanikInverseTransform_zero (α x : ℝ) :
    dayanikInverseTransform α (fun _ ↦ 0) x = 0 := by simp [dayanikInverseTransform_def]

theorem dayanikInverseTransform_add (α : ℝ) (W₁ W₂ : ℝ → ℝ) (x : ℝ) :
    dayanikInverseTransform α (fun y ↦ W₁ y + W₂ y) x =
      dayanikInverseTransform α W₁ x + dayanikInverseTransform α W₂ x := mul_add _ _ _

theorem dayanikInverseTransform_sub (α : ℝ) (W₁ W₂ : ℝ → ℝ) (x : ℝ) :
    dayanikInverseTransform α (fun y ↦ W₁ y - W₂ y) x =
      dayanikInverseTransform α W₁ x - dayanikInverseTransform α W₂ x := mul_sub _ _ _

theorem dayanikInverseTransform_const_mul (α c : ℝ) (W : ℝ → ℝ) (x : ℝ) :
    dayanikInverseTransform α (fun y ↦ c * W y) x = c * dayanikInverseTransform α W x := by
  simp only [dayanikInverseTransform_def]; ring

theorem dayanikInverseTransform_le_iff (α : ℝ) (W₁ W₂ : ℝ → ℝ) (x : ℝ) :
    dayanikInverseTransform α W₁ x ≤ dayanikInverseTransform α W₂ x ↔
      W₁ (brownianScaleRatio α x) ≤ W₂ (brownianScaleRatio α x) :=
  mul_le_mul_iff_right₀ (brownianPhi_pos α x)

theorem dayanikInverseTransform_mono {α : ℝ} {W₁ W₂ : ℝ → ℝ} (h : ∀ y, W₁ y ≤ W₂ y) (x : ℝ) :
    dayanikInverseTransform α W₁ x ≤ dayanikInverseTransform α W₂ x :=
  (dayanikInverseTransform_le_iff ..).mpr (h _)

theorem dayanikInverseTransform_nonpos_iff (α : ℝ) (W : ℝ → ℝ) (x : ℝ) :
    dayanikInverseTransform α W x ≤ 0 ↔ W (brownianScaleRatio α x) ≤ 0 := by
  simpa [dayanikInverseTransform_zero] using dayanikInverseTransform_le_iff α W (fun _ ↦ 0) x

theorem dayanikInverseTransform_eq_zero_iff (α : ℝ) (W : ℝ → ℝ) (x : ℝ) :
    dayanikInverseTransform α W x = 0 ↔ W (brownianScaleRatio α x) = 0 := by
  rw [dayanikInverseTransform_def, mul_eq_zero]; simp [brownianPhi_ne_zero]

theorem dayanikInverseTransform_min (α : ℝ) (W₁ W₂ : ℝ → ℝ) (x : ℝ) :
    dayanikInverseTransform α (fun y ↦ min (W₁ y) (W₂ y)) x =
      min (dayanikInverseTransform α W₁ x) (dayanikInverseTransform α W₂ x) :=
  mul_min_of_nonneg _ _ (brownianPhi_pos α x).le

/-- Image of an affine function $W(y) = A + B y$ is $A\,\phi_\alpha(x) + B\,\psi_\alpha(x)$. -/
theorem dayanikInverseTransform_affine (α A B x : ℝ) :
    dayanikInverseTransform α (fun y ↦ A + B * y) x =
      A * brownianPhi α x + B * brownianPsi α x := by
  rw [dayanikInverseTransform_def, mul_add, mul_left_comm (brownianPhi α x) B,
    brownianPhi_mul_scaleRatio, mul_comm (brownianPhi α x) A]

theorem continuousOn_dayanikTransform {α : ℝ} {h : ℝ → ℝ} {D : Set ℝ}
    (hD_pos : D ⊆ Ioi 0) (hc : ContinuousOn h (brownianScaleRatioInv α '' D)) :
    ContinuousOn (dayanikTransform α h) D := by
  have hinv := (continuousOn_brownianScaleRatioInv α).mono hD_pos
  exact (hc.comp hinv fun _ hy ↦ mem_image_of_mem _ hy).div
    ((continuous_brownianPhi α).continuousOn.comp hinv fun _ _ ↦ mem_univ _)
    fun _ _ ↦ brownianPhi_ne_zero α _
end ScaleRatioAndTransform

section DerivativeFormulasAndConvexity
/-- Exact first derivative of `dayanikTransform α h` at $y = F_\alpha(x)$. -/
theorem hasDerivAt_dayanikTransform {α x h' : ℝ} {h : ℝ → ℝ} (hα : 0 < α) (hh : HasDerivAt h h' x) :
    HasDerivAt (dayanikTransform α h)
      ((h' + Real.sqrt (2 * α) * h x) / (2 * Real.sqrt (2 * α) * brownianPsi α x))
      (brownianScaleRatio α x) := by
  rw [show dayanikTransform α h = (fun z ↦ h z * brownianPsi α z) ∘ brownianScaleRatioInv α by
    ext y; simp [dayanikTransform_def, div_eq_mul_inv]]
  have hprod : HasDerivAt (fun z ↦ h z * brownianPsi α z)
      (h' * brownianPsi α x + h x * (Real.sqrt (2 * α) * brownianPsi α x))
      (brownianScaleRatioInv α (brownianScaleRatio α x)) := by
    rw [brownianScaleRatioInv_brownianScaleRatio hα]; exact hh.mul (hasDerivAt_brownianPsi α x)
  have : Real.sqrt (2 * α) ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
  have : brownianPsi α x ≠ 0 := brownianPsi_ne_zero α x
  convert hprod.comp (brownianScaleRatio α x)
    (hasDerivAt_brownianScaleRatioInv hα (brownianScaleRatio_pos α x)) using 1
  rw [brownianScaleRatio_eq_psi_sq]; field_simp

/-- Exact second derivative of `dayanikTransform α h` at $y = F_\alpha(x)$. -/
theorem hasDerivAt_deriv_dayanikTransform {α x h'' : ℝ} {h : ℝ → ℝ}
    (hα : 0 < α) (h_nhds : ∀ᶠ z in 𝓝 x, DifferentiableAt ℝ h z)
    (hh2 : HasDerivAt (deriv h) h'' x) :
    HasDerivAt (deriv (dayanikTransform α h))
      (((1 / 2 : ℝ) * h'' - α * h x) / (4 * α * brownianPsi α x * brownianScaleRatio α x))
      (brownianScaleRatio α x) := by
  set γ : ℝ := Real.sqrt (2 * α) with hγ_def
  let g : ℝ → ℝ := fun z ↦ (deriv h z + γ * h z) * brownianPhi α z / (2 * γ)
  have hγ_ne : γ ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
  have htend : Tendsto (brownianScaleRatioInv α) (𝓝 (brownianScaleRatio α x)) (𝓝 x) := by
    simpa [brownianScaleRatioInv_brownianScaleRatio hα] using
      ((continuousOn_brownianScaleRatioInv α).continuousAt
        (isOpen_Ioi.mem_nhds (brownianScaleRatio_pos α x))).tendsto
  have h_ev : deriv (dayanikTransform α h) =ᶠ[𝓝 (brownianScaleRatio α x)]
      g ∘ brownianScaleRatioInv α := by
    filter_upwards [isOpen_Ioi.mem_nhds (brownianScaleRatio_pos α x), htend.eventually h_nhds]
      with y hy hdiff
    have hd := (hasDerivAt_dayanikTransform hα hdiff.hasDerivAt).deriv
    rw [brownianScaleRatio_brownianScaleRatioInv hα hy] at hd
    rw [hd]; simp only [Function.comp_apply, g, div_eq_mul_inv, mul_inv_rev, inv_brownianPsi,
      ← hγ_def]; ring
  have hsum := hh2.add (h_nhds.self_of_nhds.hasDerivAt.const_mul γ)
  have hg : HasDerivAt g (((h'' + γ * deriv h x) * brownianPhi α x +
        (deriv h x + γ * h x) * (-γ * brownianPhi α x)) / (2 * γ))
      (brownianScaleRatioInv α (brownianScaleRatio α x)) := by
    rw [brownianScaleRatioInv_brownianScaleRatio hα]
    have hφ := hasDerivAt_brownianPhi α x; rw [← hγ_def] at hφ
    exact (hsum.mul hφ).div_const (2 * γ)
  have hinv := hasDerivAt_brownianScaleRatioInv hα (brownianScaleRatio_pos α x)
  rw [← hγ_def] at hinv
  convert (hg.comp (brownianScaleRatio α x) hinv).congr_of_eventuallyEq h_ev using 1
  have := brownianPsi_ne_zero α x; have := brownianScaleRatio_ne_zero α x; have := hα.ne'
  rw [← inv_brownianPsi]; field_simp; ring_nf; rw [Real.sq_sqrt (by linarith : 0 ≤ 2 * α)]; ring
section SecondDerivSignEquiv
variable {α x : ℝ} {h : ℝ → ℝ}
private lemma dk_denom_pos (hα : 0 < α) (x : ℝ) :
    0 < 4 * α * brownianPsi α x * brownianScaleRatio α x :=
  mul_pos (mul_pos (mul_pos (by norm_num) hα) (brownianPsi_pos α x)) (brownianScaleRatio_pos α x)
section SignIff
variable (hα : 0 < α) (h_nhds : ∀ᶠ z in 𝓝 x, DifferentiableAt ℝ h z)
  (hh2 : DifferentiableAt ℝ (deriv h) x)
include hα h_nhds hh2
theorem deriv_deriv_dayanikTransform :
    deriv (deriv (dayanikTransform α h)) (brownianScaleRatio α x) =
      brownianResolvent α h x / (4 * α * brownianPsi α x * brownianScaleRatio α x) := by
  simpa [brownianResolvent_def, brownianGenerator_def] using
    (hasDerivAt_deriv_dayanikTransform hα h_nhds hh2.hasDerivAt).deriv

theorem deriv_deriv_dayanikTransform_pos_iff :
    0 < deriv (deriv (dayanikTransform α h)) (brownianScaleRatio α x) ↔
      0 < brownianResolvent α h x := by
  rw [deriv_deriv_dayanikTransform hα h_nhds hh2, div_pos_iff_of_pos_right (dk_denom_pos hα x)]

theorem deriv_deriv_dayanikTransform_neg_iff :
    deriv (deriv (dayanikTransform α h)) (brownianScaleRatio α x) < 0 ↔
      brownianResolvent α h x < 0 := by
  rw [deriv_deriv_dayanikTransform hα h_nhds hh2, div_lt_iff₀ (dk_denom_pos hα x), zero_mul]

theorem deriv_deriv_dayanikTransform_eq_zero_iff :
    deriv (deriv (dayanikTransform α h)) (brownianScaleRatio α x) = 0 ↔
      brownianResolvent α h x = 0 := by
  rw [deriv_deriv_dayanikTransform hα h_nhds hh2, div_eq_zero_iff]; simp [(dk_denom_pos hα x).ne']

theorem deriv_deriv_dayanikTransform_nonneg_iff :
    0 ≤ deriv (deriv (dayanikTransform α h)) (brownianScaleRatio α x) ↔
      0 ≤ brownianResolvent α h x := by
  rw [deriv_deriv_dayanikTransform hα h_nhds hh2, le_div_iff₀ (dk_denom_pos hα x), zero_mul]

theorem deriv_deriv_dayanikTransform_nonpos_iff :
    deriv (deriv (dayanikTransform α h)) (brownianScaleRatio α x) ≤ 0 ↔
      brownianResolvent α h x ≤ 0 := by
  rw [deriv_deriv_dayanikTransform hα h_nhds hh2, div_le_iff₀ (dk_denom_pos hα x), zero_mul]
end SignIff
end SecondDerivSignEquiv
section ConvexityTransfer
variable {α : ℝ} {h : ℝ → ℝ} {D : Set ℝ}
  (hα : 0 < α) (hD_pos : D ⊆ Ioi 0)
  (h_diff : ∀ x, brownianScaleRatio α x ∈ interior D → DifferentiableAt ℝ h x)
  (h_diff2 : ∀ x, brownianScaleRatio α x ∈ interior D → DifferentiableAt ℝ (deriv h) x)
include hα hD_pos h_diff h_diff2
private lemma dk_interior_setup {y : ℝ} (hy : y ∈ interior D) :
    brownianScaleRatio α (brownianScaleRatioInv α y) = y ∧
      brownianScaleRatio α (brownianScaleRatioInv α y) ∈ interior D ∧
      (∀ᶠ z in 𝓝 (brownianScaleRatioInv α y), DifferentiableAt ℝ h z) ∧
      DifferentiableAt ℝ (deriv h) (brownianScaleRatioInv α y) := by
  have heq := brownianScaleRatio_brownianScaleRatioInv hα (hD_pos (interior_subset hy))
  have hmem : brownianScaleRatio α (brownianScaleRatioInv α y) ∈ interior D := heq.symm ▸ hy
  refine ⟨heq, hmem, ?_, h_diff2 _ hmem⟩
  filter_upwards [(isOpen_interior.preimage (continuous_brownianScaleRatio α)).mem_nhds hmem]
    with z hz using h_diff z hz

private lemma diffOn_dayanikTransform_interior :
    DifferentiableOn ℝ (dayanikTransform α h) (interior D) ∧
      DifferentiableOn ℝ (deriv (dayanikTransform α h)) (interior D) := by
  refine ⟨fun y hy ↦ ?_, fun y hy ↦ ?_⟩
  · obtain ⟨heq, hmem, _, _⟩ := dk_interior_setup hα hD_pos h_diff h_diff2 hy
    exact (heq ▸ (hasDerivAt_dayanikTransform hα (h_diff _ hmem).hasDerivAt).differentiableAt)
      |>.differentiableWithinAt
  · obtain ⟨heq, _, hnhds, hd2⟩ := dk_interior_setup hα hD_pos h_diff h_diff2 hy
    exact (heq ▸ (hasDerivAt_deriv_dayanikTransform hα hnhds hd2.hasDerivAt).differentiableAt)
      |>.differentiableWithinAt

/-- Convexity transfer on convex $D \subseteq (0, \infty)$ when $(\mathcal{G} - \alpha) h \ge 0$. -/
theorem convexOn_dayanikTransform_of_resolvent_nonneg
    (hD : Convex ℝ D) (h_cont : ContinuousOn h (brownianScaleRatioInv α '' D))
    (h_res : ∀ x, brownianScaleRatio α x ∈ interior D → 0 ≤ brownianResolvent α h x) :
    ConvexOn ℝ D (dayanikTransform α h) := by
  have ⟨hd1, hd2⟩ := diffOn_dayanikTransform_interior hα hD_pos h_diff h_diff2
  refine convexOn_of_deriv2_nonneg hD (continuousOn_dayanikTransform hD_pos h_cont) hd1 hd2
    fun y hy ↦ ?_
  obtain ⟨heq, hmem, hnhds, hh2⟩ := dk_interior_setup hα hD_pos h_diff h_diff2 hy
  exact heq ▸ (deriv_deriv_dayanikTransform_nonneg_iff hα hnhds hh2).mpr (h_res _ hmem)

/-- Concavity transfer on convex $D \subseteq (0, \infty)$ when $(\mathcal{G} - \alpha) h \le 0$. -/
theorem concaveOn_dayanikTransform_of_resolvent_nonpos
    (hD : Convex ℝ D) (h_cont : ContinuousOn h (brownianScaleRatioInv α '' D))
    (h_res : ∀ x, brownianScaleRatio α x ∈ interior D → brownianResolvent α h x ≤ 0) :
    ConcaveOn ℝ D (dayanikTransform α h) := by
  have ⟨hd1, hd2⟩ := diffOn_dayanikTransform_interior hα hD_pos h_diff h_diff2
  refine concaveOn_of_deriv2_nonpos hD (continuousOn_dayanikTransform hD_pos h_cont) hd1 hd2
    fun y hy ↦ ?_
  obtain ⟨heq, hmem, hnhds, hh2⟩ := dk_interior_setup hα hD_pos h_diff h_diff2 hy
  exact heq ▸ (deriv_deriv_dayanikTransform_nonpos_iff hα hnhds hh2).mpr (h_res _ hmem)

/-- Strict convexity on convex $D \subseteq (0, \infty)$ when $(\mathcal{G} - \alpha) h > 0$. -/
theorem strictConvexOn_dayanikTransform_of_resolvent_pos
    (hD : Convex ℝ D) (h_cont : ContinuousOn h (brownianScaleRatioInv α '' D))
    (h_res : ∀ x, brownianScaleRatio α x ∈ interior D → 0 < brownianResolvent α h x) :
    StrictConvexOn ℝ D (dayanikTransform α h) := by
  refine strictConvexOn_of_deriv2_pos hD (continuousOn_dayanikTransform hD_pos h_cont)
    fun y hy ↦ ?_
  obtain ⟨heq, hmem, hnhds, hh2⟩ := dk_interior_setup hα hD_pos h_diff h_diff2 hy
  exact heq ▸ (deriv_deriv_dayanikTransform_pos_iff hα hnhds hh2).mpr (h_res _ hmem)

/-- Strict concavity on convex $D \subseteq (0, \infty)$ when $(\mathcal{G} - \alpha) h < 0$. -/
theorem strictConcaveOn_dayanikTransform_of_resolvent_neg
    (hD : Convex ℝ D) (h_cont : ContinuousOn h (brownianScaleRatioInv α '' D))
    (h_res : ∀ x, brownianScaleRatio α x ∈ interior D → brownianResolvent α h x < 0) :
    StrictConcaveOn ℝ D (dayanikTransform α h) := by
  refine strictConcaveOn_of_deriv2_neg hD (continuousOn_dayanikTransform hD_pos h_cont)
    fun y hy ↦ ?_
  obtain ⟨heq, hmem, hnhds, hh2⟩ := dk_interior_setup hα hD_pos h_diff h_diff2 hy
  exact heq ▸ (deriv_deriv_dayanikTransform_neg_iff hα hnhds hh2).mpr (h_res _ hmem)
end ConvexityTransfer
/-- Exact first derivative of `dayanikInverseTransform α W` at `x`. -/
theorem hasDerivAt_dayanikInverseTransform {α x W' : ℝ} {W : ℝ → ℝ}
    (hW : HasDerivAt W W' (brownianScaleRatio α x)) :
    HasDerivAt (dayanikInverseTransform α W)
      (-Real.sqrt (2 * α) * dayanikInverseTransform α W x +
        2 * Real.sqrt (2 * α) * brownianPsi α x * W') x := by
  change HasDerivAt (fun z ↦ brownianPhi α z * W (brownianScaleRatio α z)) _ x
  have hprod : HasDerivAt (fun z ↦ brownianPhi α z * W (brownianScaleRatio α z))
      ((-Real.sqrt (2 * α) * brownianPhi α x) * W (brownianScaleRatio α x) +
        brownianPhi α x * (W' * (2 * Real.sqrt (2 * α) * brownianScaleRatio α x))) x :=
    (hasDerivAt_brownianPhi α x).mul (hW.comp x (hasDerivAt_brownianScaleRatio α x))
  convert hprod using 1; rw [dayanikInverseTransform_def, ← brownianPhi_mul_scaleRatio α x]; ring

/-- Exact resolvent identity for `dayanikInverseTransform α W` when $\alpha \ge 0$. -/
theorem brownianResolvent_dayanikInverseTransform {α x W'' : ℝ} {W : ℝ → ℝ} (hα : 0 ≤ α)
    (hW_nhds : ∀ᶠ y in 𝓝 (brownianScaleRatio α x), DifferentiableAt ℝ W y)
    (hW2 : HasDerivAt (deriv W) W'' (brownianScaleRatio α x)) :
    brownianResolvent α (dayanikInverseTransform α W) x =
      4 * α * brownianPsi α x * brownianScaleRatio α x * W'' := by
  set γ : ℝ := Real.sqrt (2 * α) with hγ_def
  have h_ev : deriv (dayanikInverseTransform α W) =ᶠ[𝓝 x]
      fun z ↦ -γ * dayanikInverseTransform α W z +
        2 * γ * brownianPsi α z * deriv W (brownianScaleRatio α z) := by
    filter_upwards [(continuous_brownianScaleRatio α).continuousAt.tendsto.eventually hW_nhds]
      with z hz using (hasDerivAt_dayanikInverseTransform hz.hasDerivAt).deriv
  have ht1 := (hasDerivAt_dayanikInverseTransform hW_nhds.self_of_nhds.hasDerivAt).const_mul (-γ)
  rw [← hγ_def] at ht1
  have hψd := hasDerivAt_brownianPsi α x; rw [← hγ_def] at hψd
  have hFd := hasDerivAt_brownianScaleRatio α x; rw [← hγ_def] at hFd
  have hd2 := (ht1.add ((hψd.const_mul (2 * γ)).mul (hW2.comp x hFd))).congr_of_eventuallyEq h_ev
  rw [brownianResolvent_def, brownianGenerator_def, hd2.deriv]; dsimp only [Function.comp_apply]
  have hsq : γ ^ 2 = 2 * α := Real.sq_sqrt (by linarith); ring_nf; rw [hsq]; ring

/-- Any affine $W(y) = A + B y$ transforms to a solution of $(\mathcal{G} - \alpha) u = 0$
for all $\alpha \ge 0$. -/
theorem brownianResolvent_dayanikInverseTransform_affine {α : ℝ} (hα : 0 ≤ α) (A B x : ℝ) :
    brownianResolvent α (dayanikInverseTransform α (fun y ↦ A + B * y)) x = 0 := by
  have hW_nhds : ∀ᶠ y in 𝓝 (brownianScaleRatio α x), DifferentiableAt ℝ (fun t ↦ A + B * t) y :=
    Eventually.of_forall fun y ↦ (((hasDerivAt_id y).const_mul B).const_add A).differentiableAt
  have hW2 : HasDerivAt (deriv (fun t : ℝ ↦ A + B * t)) 0 (brownianScaleRatio α x) := by
    rw [show deriv (fun t : ℝ ↦ A + B * t) = fun _ ↦ B from funext fun y ↦
      (by simpa using (((hasDerivAt_id y).const_mul B).const_add A) :
        HasDerivAt (fun t : ℝ ↦ A + B * t) B y).deriv]
    exact hasDerivAt_const _ _
  rw [brownianResolvent_dayanikInverseTransform hα hW_nhds hW2]; ring
end DerivativeFormulasAndConvexity

section ConvexMinorants
/-- `W` is a non-positive convex minorant of `H` on `s`. -/
def IsNonposConvexMinorantOn (s : Set ℝ) (H W : ℝ → ℝ) : Prop :=
  ConvexOn ℝ s W ∧ (∀ y ∈ s, W y ≤ 0) ∧ (∀ y ∈ s, W y ≤ H y)

lemma isNonposConvexMinorantOn_def (s : Set ℝ) (H W : ℝ → ℝ) :
    IsNonposConvexMinorantOn s H W =
      (ConvexOn ℝ s W ∧ (∀ y ∈ s, W y ≤ 0) ∧ (∀ y ∈ s, W y ≤ H y)) := rfl

@[simp] theorem isNonposConvexMinorantOn_iff {s : Set ℝ} {H W : ℝ → ℝ} :
    IsNonposConvexMinorantOn s H W ↔
      ConvexOn ℝ s W ∧ (∀ y ∈ s, W y ≤ 0) ∧ (∀ y ∈ s, W y ≤ H y) := Iff.rfl

/-- `W` is the greatest non-positive convex minorant of `H` on `s`. -/
def IsGreatestNonposConvexMinorantOn (s : Set ℝ) (H W : ℝ → ℝ) : Prop :=
  IsNonposConvexMinorantOn s H W ∧ ∀ U, IsNonposConvexMinorantOn s H U → ∀ y ∈ s, U y ≤ W y

lemma isGreatestNonposConvexMinorantOn_def (s : Set ℝ) (H W : ℝ → ℝ) :
    IsGreatestNonposConvexMinorantOn s H W = (IsNonposConvexMinorantOn s H W ∧
      ∀ U, IsNonposConvexMinorantOn s H U → ∀ y ∈ s, U y ≤ W y) := rfl

theorem isGreatestNonposConvexMinorantOn_iff {s : Set ℝ} {H W : ℝ → ℝ} :
    IsGreatestNonposConvexMinorantOn s H W ↔ IsNonposConvexMinorantOn s H W ∧
      ∀ U, IsNonposConvexMinorantOn s H U → ∀ y ∈ s, U y ≤ W y := Iff.rfl

/-- Uniqueness of the greatest non-positive convex minorant on `s`. -/
theorem IsGreatestNonposConvexMinorantOn.eqOn {s : Set ℝ} {H W₁ W₂ : ℝ → ℝ}
    (h₁ : IsGreatestNonposConvexMinorantOn s H W₁)
    (h₂ : IsGreatestNonposConvexMinorantOn s H W₂) : EqOn W₁ W₂ s :=
  fun y hy ↦ le_antisymm (h₂.2 W₁ h₁.1 y hy) (h₁.2 W₂ h₂.1 y hy)

/-- Any convex function on $[a, \infty)$ bounded above by $M$ is antitone on $[a, \infty)$. -/
theorem antitoneOn_Ici_of_convexOn_bddAbove {a M : ℝ} {U : ℝ → ℝ}
    (hU : ConvexOn ℝ (Ici a) U) (hM : ∀ y ∈ Ici a, U y ≤ M) : AntitoneOn U (Ici a) := by
  intro x hx y hy hxy
  rcases hxy.eq_or_lt with rfl | hlt; · exact le_rfl
  by_contra hnot; push Not at hnot
  have hpos : 0 < U y - U x := by linarith
  let z : ℝ := y + (y - x) * (M - U y) / (U y - U x) + 1
  have hyz : y < z := by
    have : 0 ≤ (y - x) * (M - U y) / (U y - U x) :=
      div_nonneg (mul_nonneg (by linarith) (sub_nonneg.mpr (hM y hy))) hpos.le
    linarith
  have hsl := le_trans (ConvexOn.slope_mono_adjacent hU hx (le_trans hy hyz.le) hlt hyz)
    (div_le_div_of_nonneg_right (sub_le_sub_right (hM z (le_trans hy hyz.le)) _) (by linarith))
  have h1 := (div_le_div_iff₀ (by linarith : 0 < y - x) (by linarith : 0 < z - y)).mp hsl
  have h2 : (U y - U x) * (z - y) = (y - x) * (M - U y) + (U y - U x) := by
    rw [show z - y = (y - x) * (M - U y) / (U y - U x) + 1 by ring]
    have : U y - U x ≠ 0 := hpos.ne'; field_simp
  linarith

/-- Piecewise horizontal-ray extension of `H` starting at `y₀`: `H y` for `y ≤ y₀`, else `H y₀`. -/
noncomputable def horizontalRayMinorant (H : ℝ → ℝ) (y₀ y : ℝ) : ℝ := if y ≤ y₀ then H y else H y₀

lemma horizontalRayMinorant_def (H : ℝ → ℝ) (y₀ y : ℝ) :
    horizontalRayMinorant H y₀ y = if y ≤ y₀ then H y else H y₀ := rfl

theorem horizontalRayMinorant_of_le (H : ℝ → ℝ) {y₀ y : ℝ} (hy : y ≤ y₀) :
    horizontalRayMinorant H y₀ y = H y := by simp [horizontalRayMinorant_def, hy]

theorem horizontalRayMinorant_of_ge (H : ℝ → ℝ) {y₀ y : ℝ} (hy : y₀ ≤ y) :
    horizontalRayMinorant H y₀ y = H y₀ := by
  rcases hy.eq_or_lt with h | hlt; · subst h; simp [horizontalRayMinorant_def]
  · simp [horizontalRayMinorant_def, not_le.mpr hlt]

@[simp] theorem horizontalRayMinorant_self (H : ℝ → ℝ) (y₀ : ℝ) :
    horizontalRayMinorant H y₀ y₀ = H y₀ := by simp [horizontalRayMinorant_def]

/-- Convexity of `horizontalRayMinorant H y₀` on `Ici a`. -/
theorem convexOn_horizontalRayMinorant {a y₀ : ℝ} {H : ℝ → ℝ}
    (ha : a ≤ y₀) (hconv : ConvexOn ℝ (Icc a y₀) H) (hanti : AntitoneOn H (Icc a y₀)) :
    ConvexOn ℝ (Ici a) (horizontalRayMinorant H y₀) := by
  refine convexOn_of_slope_mono_adjacent (convex_Ici a) fun {x w z} hx _ hxw hwz ↦ ?_
  by_cases hw : y₀ ≤ w
  · rw [horizontalRayMinorant_of_ge H hw, horizontalRayMinorant_of_ge H (le_trans hw hwz.le),
      sub_self, zero_div]
    refine div_nonpos_of_nonpos_of_nonneg ?_ (by linarith)
    by_cases hx0 : x ≤ y₀
    · rw [horizontalRayMinorant_of_le H hx0]
      exact sub_nonpos.mpr (hanti ⟨hx, hx0⟩ ⟨ha, le_rfl⟩ hx0)
    · push Not at hx0; rw [horizontalRayMinorant_of_ge H hx0.le, sub_self]
  · push Not at hw
    rw [horizontalRayMinorant_of_le H hw.le, horizontalRayMinorant_of_le H (le_trans hxw.le hw.le)]
    by_cases hz : z ≤ y₀
    · rw [horizontalRayMinorant_of_le H hz]
      exact ConvexOn.slope_mono_adjacent hconv ⟨hx, le_trans hxw.le hw.le⟩
        ⟨le_trans hx (hxw.trans hwz).le, hz⟩ hxw hwz
    · push Not at hz; rw [horizontalRayMinorant_of_ge H hz.le]
      have h1 := ConvexOn.slope_mono_adjacent hconv ⟨hx, le_trans hxw.le hw.le⟩ ⟨ha, le_rfl⟩ hxw hw
      have hnp := sub_nonpos.mpr (hanti ⟨le_trans hx hxw.le, hw.le⟩ ⟨ha, le_rfl⟩ hw.le)
      exact le_trans h1 ((div_le_div_iff₀ (by linarith) (by linarith)).mpr (by nlinarith))

/-- Single-tangency horizontal-ray minorant theorem on `[a, ∞)` (`H a ≤ 0` is sharp because
`H y₀ ≤ 0` alone does not guarantee `H ≤ 0` on `[a, y₀]`). -/
theorem isGreatestNonposConvexMinorantOn_horizontalRayMinorant {a y₀ : ℝ} {H : ℝ → ℝ}
    (ha : a ≤ y₀) (hconv : ConvexOn ℝ (Icc a y₀) H) (hanti : AntitoneOn H (Icc a y₀))
    (hHa : H a ≤ 0) (hright : ∀ y ≥ y₀, H y₀ ≤ H y) :
    IsGreatestNonposConvexMinorantOn (Ici a) H (horizontalRayMinorant H y₀) := by
  refine ⟨⟨convexOn_horizontalRayMinorant ha hconv hanti, fun y hy ↦ ?_, fun y _ ↦ ?_⟩,
    fun U hU y hy ↦ ?_⟩
  · by_cases hle : y ≤ y₀
    · rw [horizontalRayMinorant_of_le H hle]; exact le_trans (hanti ⟨le_rfl, ha⟩ ⟨hy, hle⟩ hy) hHa
    · push Not at hle; rw [horizontalRayMinorant_of_ge H hle.le]
      exact le_trans (hanti ⟨le_rfl, ha⟩ ⟨ha, le_rfl⟩ ha) hHa
  · by_cases hle : y ≤ y₀; · rw [horizontalRayMinorant_of_le H hle]
    · push Not at hle; rw [horizontalRayMinorant_of_ge H hle.le]; exact hright y hle.le
  · by_cases hle : y ≤ y₀; · rw [horizontalRayMinorant_of_le H hle]; exact hU.2.2 y hy
    · push Not at hle; rw [horizontalRayMinorant_of_ge H hle.le]
      exact le_trans (antitoneOn_Ici_of_convexOn_bddAbove hU.1 hU.2.1 ha hy hle.le) (hU.2.2 y₀ ha)

/-- A convex function on `[a, y₀]` with zero derivative at `y₀` is antitone on `[a, y₀]`. -/
theorem antitoneOn_Icc_of_convexOn_hasDerivAt_zero {a y₀ : ℝ} {H : ℝ → ℝ}
    (hconv : ConvexOn ℝ (Icc a y₀) H) (hH : HasDerivAt H 0 y₀) : AntitoneOn H (Icc a y₀) := by
  intro x hx y hy hxy
  rcases hxy.eq_or_lt with rfl | hlt; · exact le_rfl
  have hy₀_mem : y₀ ∈ Icc a y₀ := ⟨le_trans hx.1 hx.2, le_rfl⟩
  have hsl : (H y - H x) / (y - x) ≤ 0 := by
    rcases hy.2.eq_or_lt with rfl | hylt
    · simpa [slope_def_field] using hconv.slope_le_of_hasDerivAt hx hy₀_mem hlt hH
    · exact le_trans (ConvexOn.slope_mono_adjacent hconv hx hy₀_mem hlt hylt)
        (by simpa [slope_def_field] using hconv.slope_le_of_hasDerivAt hy hy₀_mem hylt hH)
  linarith [(div_le_iff₀ (by linarith : 0 < y - x)).mp hsl]

/-- Smooth fit at the horizontal tangency point `y₀`. -/
theorem hasDerivAt_horizontalRayMinorant {y₀ : ℝ} {H : ℝ → ℝ} (hH : HasDerivAt H 0 y₀) :
    HasDerivAt (horizontalRayMinorant H y₀) 0 y₀ := by
  have hl : HasDerivWithinAt (horizontalRayMinorant H y₀) 0 (Iic y₀) y₀ :=
    hH.hasDerivWithinAt.congr (fun _ hy ↦ horizontalRayMinorant_of_le H hy)
      (horizontalRayMinorant_self H y₀)
  have hr : HasDerivWithinAt (horizontalRayMinorant H y₀) 0 (Ici y₀) y₀ :=
    (hasDerivWithinAt_const y₀ (Ici y₀) (H y₀)).congr
      (fun _ hy ↦ horizontalRayMinorant_of_ge H hy) (horizontalRayMinorant_self H y₀)
  exact hasDerivWithinAt_univ.mp (by simpa [Iic_union_Ici] using hl.union hr)

/-- Smooth-fit single-tangency horizontal-ray minorant theorem. -/
theorem isGreatestNonposConvexMinorantOn_horizontalRayMinorant_of_hasDerivAt_zero
    {a y₀ : ℝ} {H : ℝ → ℝ} (ha : a ≤ y₀) (hconv : ConvexOn ℝ (Icc a y₀) H)
    (hderiv : HasDerivAt H 0 y₀) (hHa : H a ≤ 0) (hright : ∀ y ≥ y₀, H y₀ ≤ H y) :
    IsGreatestNonposConvexMinorantOn (Ici a) H (horizontalRayMinorant H y₀) ∧
      HasDerivAt (horizontalRayMinorant H y₀) 0 y₀ :=
  ⟨isGreatestNonposConvexMinorantOn_horizontalRayMinorant ha hconv
      (antitoneOn_Icc_of_convexOn_hasDerivAt_zero hconv hderiv) hHa hright,
    hasDerivAt_horizontalRayMinorant hderiv⟩

/-- The affine chord (secant line) joining `(y₁, H y₁)` and `(y₂, H y₂)`. -/
noncomputable def chordLine (H : ℝ → ℝ) (y₁ y₂ y : ℝ) : ℝ :=
  H y₁ + (H y₂ - H y₁) / (y₂ - y₁) * (y - y₁)

lemma chordLine_def (H : ℝ → ℝ) (y₁ y₂ y : ℝ) :
    chordLine H y₁ y₂ y = H y₁ + (H y₂ - H y₁) / (y₂ - y₁) * (y - y₁) := rfl

@[simp] theorem chordLine_left (H : ℝ → ℝ) (y₁ y₂ : ℝ) : chordLine H y₁ y₂ y₁ = H y₁ := by
  simp [chordLine_def]

theorem chordLine_right (H : ℝ → ℝ) {y₁ y₂ : ℝ} (hne : y₁ ≠ y₂) :
    chordLine H y₁ y₂ y₂ = H y₂ := by
  have : y₂ - y₁ ≠ 0 := sub_ne_zero.mpr hne.symm; rw [chordLine_def]; field_simp; ring

theorem chordLine_eq_convexCombo (H : ℝ → ℝ) {y₁ y₂ : ℝ} (hne : y₁ ≠ y₂) (y : ℝ) :
    chordLine H y₁ y₂ y = (y₂ - y) / (y₂ - y₁) * H y₁ + (y - y₁) / (y₂ - y₁) * H y₂ := by
  have : y₂ - y₁ ≠ 0 := sub_ne_zero.mpr hne.symm; rw [chordLine_def]; field_simp; ring

theorem hasDerivAt_chordLine (H : ℝ → ℝ) (y₁ y₂ y : ℝ) :
    HasDerivAt (chordLine H y₁ y₂) ((H y₂ - H y₁) / (y₂ - y₁)) y := by
  have h := (((hasDerivAt_id' y).sub_const y₁).const_mul
    ((H y₂ - H y₁) / (y₂ - y₁))).const_add (H y₁)
  rw [mul_one] at h; exact h

private lemma chord_weights {y₁ y₂ y : ℝ} (hlt : y₁ < y₂) (hy : y ∈ Icc y₁ y₂) :
    0 ≤ (y₂ - y) / (y₂ - y₁) ∧ 0 ≤ (y - y₁) / (y₂ - y₁) ∧
      (y₂ - y) / (y₂ - y₁) + (y - y₁) / (y₂ - y₁) = 1 ∧
      ((y₂ - y) / (y₂ - y₁)) • y₁ + ((y - y₁) / (y₂ - y₁)) • y₂ = y := by
  have hsub : 0 < y₂ - y₁ := by linarith
  have : y₂ - y₁ ≠ 0 := hsub.ne'
  refine ⟨div_nonneg (by linarith [hy.2]) hsub.le, div_nonneg (by linarith [hy.1]) hsub.le,
    by field_simp; ring, by simp only [smul_eq_mul]; field_simp; ring⟩

/-- Any convex function `U` on `[y₁, y₂]` bounded by `H` at `y₁, y₂` lies below `chordLine`. -/
theorem le_chordLine_of_convexOn {y₁ y₂ : ℝ} {H U : ℝ → ℝ}
    (hlt : y₁ < y₂) (hU : ConvexOn ℝ (Icc y₁ y₂) U) (h₁ : U y₁ ≤ H y₁) (h₂ : U y₂ ≤ H y₂)
    {y : ℝ} (hy : y ∈ Icc y₁ y₂) : U y ≤ chordLine H y₁ y₂ y := by
  obtain ⟨ha, hb, hsum, hcomb⟩ := chord_weights hlt hy
  have hc := hU.2 ⟨le_rfl, hlt.le⟩ ⟨hlt.le, le_rfl⟩ ha hb hsum
  rw [hcomb] at hc; simp only [smul_eq_mul] at hc; rw [chordLine_eq_convexCombo H hlt.ne]; nlinarith

theorem le_chordLine_of_convexOn_Ici {a y₁ y₂ : ℝ} {H U : ℝ → ℝ}
    (ha : a ≤ y₁) (hlt : y₁ < y₂) (hU : ConvexOn ℝ (Ici a) U)
    (hle : ∀ y ∈ Ici a, U y ≤ H y) {y : ℝ} (hy : y ∈ Icc y₁ y₂) :
    U y ≤ chordLine H y₁ y₂ y :=
  le_chordLine_of_convexOn hlt (hU.subset (fun _ hz ↦ le_trans ha hz.1) (convex_Icc y₁ y₂))
    (hle y₁ ha) (hle y₂ (le_trans ha hlt.le)) hy

theorem chordLine_le_of_convexOn_hasDerivAt_left {a y₁ y₂ : ℝ} {H : ℝ → ℝ}
    (hconv : ConvexOn ℝ (Icc a y₁) H)
    (hderiv : HasDerivAt H ((H y₂ - H y₁) / (y₂ - y₁)) y₁)
    {y : ℝ} (hy : y ∈ Icc a y₁) : chordLine H y₁ y₂ y ≤ H y := by
  rcases hy.2.eq_or_lt with rfl | hlt; · simp
  have hsl := hconv.slope_le_of_hasDerivAt hy ⟨le_trans hy.1 hy.2, le_rfl⟩ hlt hderiv
  rw [slope_def_field, div_le_iff₀ (by linarith : 0 < y₁ - y)] at hsl; rw [chordLine_def]; linarith

theorem chordLine_le_of_convexOn_hasDerivAt_right {y₁ y₂ : ℝ} {H : ℝ → ℝ}
    (hlt : y₁ < y₂) (hconv : ConvexOn ℝ (Ici y₂) H)
    (hderiv : HasDerivAt H ((H y₂ - H y₁) / (y₂ - y₁)) y₂)
    {y : ℝ} (hy : y ∈ Ici y₂) : chordLine H y₁ y₂ y ≤ H y := by
  rcases hy.eq_or_lt with rfl | hgt; · rw [chordLine_right H hlt.ne]
  have hsl := hconv.le_slope_of_hasDerivAt (le_rfl : y₂ ∈ Ici y₂) hy hgt hderiv
  rw [slope_def_field, le_div_iff₀ (by linarith : 0 < y - y₂)] at hsl
  have : y₂ - y₁ ≠ 0 := by linarith
  have : chordLine H y₁ y₂ y = H y₂ + (H y₂ - H y₁) / (y₂ - y₁) * (y - y₂) := by
    rw [chordLine_def]; field_simp; ring
  linarith

/-- Piecewise double-tangency chord minorant: `chordLine H y₁ y₂` on `[y₁, y₂]`, else `H`. -/
noncomputable def doubleTangencyMinorant (H : ℝ → ℝ) (y₁ y₂ y : ℝ) : ℝ :=
  if y₁ ≤ y ∧ y ≤ y₂ then chordLine H y₁ y₂ y else H y

lemma doubleTangencyMinorant_def (H : ℝ → ℝ) (y₁ y₂ y : ℝ) :
    doubleTangencyMinorant H y₁ y₂ y =
      if y₁ ≤ y ∧ y ≤ y₂ then chordLine H y₁ y₂ y else H y := rfl

theorem doubleTangencyMinorant_of_mem_Icc (H : ℝ → ℝ) {y₁ y₂ y : ℝ} (hy : y ∈ Icc y₁ y₂) :
    doubleTangencyMinorant H y₁ y₂ y = chordLine H y₁ y₂ y := by
  simp [doubleTangencyMinorant_def, hy.1, hy.2]

theorem doubleTangencyMinorant_of_le (H : ℝ → ℝ) {y₁ y₂ y : ℝ} (hy : y ≤ y₁) :
    doubleTangencyMinorant H y₁ y₂ y = H y := by
  rcases hy.eq_or_lt with h | hlt; · subst h; simp [doubleTangencyMinorant_def]
  · simp [doubleTangencyMinorant_def, not_le.mpr hlt]

theorem doubleTangencyMinorant_of_ge (H : ℝ → ℝ) {y₁ y₂ y : ℝ} (hlt : y₁ < y₂) (hy : y₂ ≤ y) :
    doubleTangencyMinorant H y₁ y₂ y = H y := by
  rcases hy.eq_or_lt with h | hgt
  · subst h; rw [doubleTangencyMinorant_of_mem_Icc H ⟨hlt.le, le_rfl⟩, chordLine_right H hlt.ne]
  · simp [doubleTangencyMinorant_def, not_le.mpr hgt]

/-- Convexity of `doubleTangencyMinorant H y₁ y₂` on `Ici a`. -/
theorem convexOn_doubleTangencyMinorant {a y₁ y₂ : ℝ} {H : ℝ → ℝ}
    (ha : a ≤ y₁) (hlt : y₁ < y₂)
    (hconv_left : ConvexOn ℝ (Icc a y₁) H) (hconv_right : ConvexOn ℝ (Ici y₂) H)
    (hL_left : ∀ y ∈ Icc a y₁, chordLine H y₁ y₂ y ≤ H y)
    (hL_right : ∀ y ∈ Ici y₂, chordLine H y₁ y₂ y ≤ H y) :
    ConvexOn ℝ (Ici a) (doubleTangencyMinorant H y₁ y₂) := by
  let W := doubleTangencyMinorant H y₁ y₂; let L := chordLine H y₁ y₂
  let m : ℝ := (H y₂ - H y₁) / (y₂ - y₁)
  have hL_le_W : ∀ u ∈ Ici a, L u ≤ W u := fun u hu ↦ by
    by_cases h1 : u ≤ y₁
    · rw [show W u = H u from doubleTangencyMinorant_of_le H h1]; exact hL_left u ⟨hu, h1⟩
    · push Not at h1; by_cases h2 : u ≤ y₂
      · rw [show W u = L u from doubleTangencyMinorant_of_mem_Icc H ⟨h1.le, h2⟩]
      · push Not at h2
        rw [show W u = H u from doubleTangencyMinorant_of_ge H hlt h2.le]; exact hL_right u h2.le
  have hL_slope : ∀ {u v : ℝ}, u ≠ v → (L v - L u) / (v - u) = m := fun {u v} huv ↦ by
    have : v - u ≠ 0 := sub_ne_zero.mpr huv.symm; simp only [L, m, chordLine_def]; field_simp; ring
  have h_le_m : ∀ {u v : ℝ}, u ∈ Ici a → u < v → W v = L v → (W v - W u) / (v - u) ≤ m :=
    fun hu huv hv ↦ by
      rw [hv, ← hL_slope huv.ne]
      exact div_le_div_of_nonneg_right (sub_le_sub_left (hL_le_W _ hu) _) (by linarith)
  have hm_le : ∀ {u v : ℝ}, v ∈ Ici a → u < v → W u = L u → m ≤ (W v - W u) / (v - u) :=
    fun hv huv hu ↦ by
      rw [hu, ← hL_slope huv.ne]
      exact div_le_div_of_nonneg_right (sub_le_sub_right (hL_le_W _ hv) _) (by linarith)
  refine convexOn_of_slope_mono_adjacent (convex_Ici a) fun {x w z} hx hz hxw hwz ↦ ?_
  by_cases hw_mid : y₁ ≤ w ∧ w ≤ y₂
  · have hWw : W w = L w := doubleTangencyMinorant_of_mem_Icc H hw_mid
    exact le_trans (h_le_m hx hxw hWw) (hm_le hz hwz hWw)
  · by_cases hw1 : w < y₁
    · by_cases hz1 : z ≤ y₁
      · rw [doubleTangencyMinorant_of_le H (le_trans hxw.le hw1.le),
          doubleTangencyMinorant_of_le H hw1.le, doubleTangencyMinorant_of_le H hz1]
        exact ConvexOn.slope_mono_adjacent hconv_left ⟨hx, le_trans hxw.le hw1.le⟩ ⟨hz, hz1⟩ hxw hwz
      · push Not at hz1
        have hW1 : W y₁ = L y₁ := doubleTangencyMinorant_of_mem_Icc H ⟨le_rfl, hlt.le⟩
        have hsl := le_trans (h_le_m (le_trans hx hxw.le) hw1 hW1) (hm_le hz hz1 hW1)
        rw [div_le_div_iff₀ (by linarith) (by linarith)] at hsl
        change (W w - W x) / (w - x) ≤ (W z - W w) / (z - w)
        refine le_trans ?_ ((div_le_div_iff₀ (by linarith) (by linarith)).mpr (by nlinarith) :
          (W y₁ - W w) / (y₁ - w) ≤ (W z - W w) / (z - w))
        rw [show W w = H w from doubleTangencyMinorant_of_le H hw1.le,
          show W x = H x from doubleTangencyMinorant_of_le H (le_trans hxw.le hw1.le),
          show W y₁ = H y₁ by rw [hW1]; exact chordLine_left H y₁ y₂]
        exact ConvexOn.slope_mono_adjacent hconv_left
          ⟨hx, le_trans hxw.le hw1.le⟩ ⟨ha, le_rfl⟩ hxw hw1
    · push Not at hw1
      have hw2 : y₂ < w := by by_contra hc; push Not at hc; exact hw_mid ⟨hw1, hc⟩
      by_cases hx2 : y₂ ≤ x
      · rw [doubleTangencyMinorant_of_ge H hlt hx2, doubleTangencyMinorant_of_ge H hlt hw2.le,
          doubleTangencyMinorant_of_ge H hlt (le_trans hw2.le hwz.le)]
        exact ConvexOn.slope_mono_adjacent hconv_right hx2 (le_trans hw2.le hwz.le) hxw hwz
      · push Not at hx2
        have hW2 : W y₂ = L y₂ := doubleTangencyMinorant_of_mem_Icc H ⟨hlt.le, le_rfl⟩
        have hsl := le_trans (h_le_m hx hx2 hW2) (hm_le (le_trans hx hxw.le) hw2 hW2)
        rw [div_le_div_iff₀ (by linarith) (by linarith)] at hsl
        change (W w - W x) / (w - x) ≤ (W z - W w) / (z - w)
        refine le_trans ((div_le_div_iff₀ (by linarith) (by linarith)).mpr (by nlinarith) :
          (W w - W x) / (w - x) ≤ (W w - W y₂) / (w - y₂)) ?_
        rw [show W w = H w from doubleTangencyMinorant_of_ge H hlt hw2.le,
          show W z = H z from doubleTangencyMinorant_of_ge H hlt (le_trans hw2.le hwz.le),
          show W y₂ = H y₂ by rw [hW2]; exact chordLine_right H hlt.ne]
        exact ConvexOn.slope_mono_adjacent hconv_right
          (le_rfl : y₂ ∈ Ici y₂) (le_trans hw2.le hwz.le) hw2 hwz

/-- Smooth fit of `doubleTangencyMinorant H y₁ y₂` at `y₁`. -/
theorem hasDerivAt_doubleTangencyMinorant_left {y₁ y₂ : ℝ} {H : ℝ → ℝ}
    (hlt : y₁ < y₂) (hderiv : HasDerivAt H ((H y₂ - H y₁) / (y₂ - y₁)) y₁) :
    HasDerivAt (doubleTangencyMinorant H y₁ y₂) ((H y₂ - H y₁) / (y₂ - y₁)) y₁ := by
  have hval := doubleTangencyMinorant_of_le H (y₂ := y₂) (le_rfl : y₁ ≤ y₁)
  have hl : HasDerivWithinAt (doubleTangencyMinorant H y₁ y₂) ((H y₂ - H y₁) / (y₂ - y₁))
      (Iic y₁) y₁ :=
    hderiv.hasDerivWithinAt.congr (fun _ hy ↦ doubleTangencyMinorant_of_le H hy) hval
  have hev : doubleTangencyMinorant H y₁ y₂ =ᶠ[𝓝[Ici y₁] y₁] chordLine H y₁ y₂ := by
    filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hlt), self_mem_nhdsWithin] with y hy2 hy1
    exact doubleTangencyMinorant_of_mem_Icc H ⟨hy1, hy2.le⟩
  have hr := (hasDerivAt_chordLine H y₁ y₂ y₁).hasDerivWithinAt.congr_of_eventuallyEq hev
    (by rw [hval, chordLine_left])
  exact hasDerivWithinAt_univ.mp (by simpa [Iic_union_Ici] using hl.union hr)

/-- Smooth fit of `doubleTangencyMinorant H y₁ y₂` at `y₂`. -/
theorem hasDerivAt_doubleTangencyMinorant_right {y₁ y₂ : ℝ} {H : ℝ → ℝ}
    (hlt : y₁ < y₂) (hderiv : HasDerivAt H ((H y₂ - H y₁) / (y₂ - y₁)) y₂) :
    HasDerivAt (doubleTangencyMinorant H y₁ y₂) ((H y₂ - H y₁) / (y₂ - y₁)) y₂ := by
  have hval := doubleTangencyMinorant_of_ge H hlt (le_rfl : y₂ ≤ y₂)
  have hr : HasDerivWithinAt (doubleTangencyMinorant H y₁ y₂) ((H y₂ - H y₁) / (y₂ - y₁))
      (Ici y₂) y₂ :=
    hderiv.hasDerivWithinAt.congr (fun _ hy ↦ doubleTangencyMinorant_of_ge H hlt hy) hval
  have hev : doubleTangencyMinorant H y₁ y₂ =ᶠ[𝓝[Iic y₂] y₂] chordLine H y₁ y₂ := by
    filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hlt), self_mem_nhdsWithin] with y hy1 hy2
    exact doubleTangencyMinorant_of_mem_Icc H ⟨hy1.le, hy2⟩
  have hl := (hasDerivAt_chordLine H y₁ y₂ y₂).hasDerivWithinAt.congr_of_eventuallyEq hev
    (by rw [hval, chordLine_right H hlt.ne])
  exact hasDerivWithinAt_univ.mp (by simpa [Iic_union_Ici] using hl.union hr)

/-- Double-tangency chord minorant theorem on `[a, ∞)`. -/
theorem isGreatestNonposConvexMinorantOn_doubleTangencyMinorant {a y₁ y₂ : ℝ} {H : ℝ → ℝ}
    (ha : a ≤ y₁) (hlt : y₁ < y₂)
    (hconv_left : ConvexOn ℝ (Icc a y₁) H) (hconv_right : ConvexOn ℝ (Ici y₂) H)
    (hchord_le : ∀ y ∈ Ici a, chordLine H y₁ y₂ y ≤ H y)
    (hnonpos_left : ∀ y ∈ Icc a y₁, H y ≤ 0) (hnonpos_right : ∀ y ∈ Ici y₂, H y ≤ 0) :
    IsGreatestNonposConvexMinorantOn (Ici a) H (doubleTangencyMinorant H y₁ y₂) := by
  refine ⟨⟨convexOn_doubleTangencyMinorant ha hlt hconv_left hconv_right
    (fun y hy ↦ hchord_le y hy.1) (fun y hy ↦ hchord_le y (le_trans ha (le_trans hlt.le hy))),
    fun y hy ↦ ?_, fun y hy ↦ ?_⟩, fun U hU y hy ↦ ?_⟩
  · by_cases h1 : y ≤ y₁
    · rw [doubleTangencyMinorant_of_le H h1]; exact hnonpos_left y ⟨hy, h1⟩
    · push Not at h1; by_cases h2 : y ≤ y₂
      · rw [doubleTangencyMinorant_of_mem_Icc H ⟨h1.le, h2⟩, chordLine_eq_convexCombo H hlt.ne]
        obtain ⟨_, _, _, _⟩ := chord_weights hlt ⟨h1.le, h2⟩
        have := hnonpos_left y₁ ⟨ha, le_rfl⟩; have := hnonpos_right y₂ le_rfl; nlinarith
      · push Not at h2; rw [doubleTangencyMinorant_of_ge H hlt h2.le]; exact hnonpos_right y h2.le
  · by_cases hmid : y₁ ≤ y ∧ y ≤ y₂
    · rw [doubleTangencyMinorant_of_mem_Icc H hmid]; exact hchord_le y hy
    · simp only [doubleTangencyMinorant_def, hmid, ↓reduceIte, le_rfl]
  · by_cases hmid : y₁ ≤ y ∧ y ≤ y₂
    · rw [doubleTangencyMinorant_of_mem_Icc H hmid]
      exact le_chordLine_of_convexOn_Ici ha hlt hU.1 hU.2.2 hmid
    · simp only [doubleTangencyMinorant_def, hmid, ↓reduceIte]; exact hU.2.2 y hy

/-- Smooth double-tangency chord minorant theorem with smooth fit at both knots `y₁` and `y₂`. -/
theorem isGreatestNonposConvexMinorantOn_doubleTangencyMinorant_of_hasDerivAt
    {a y₁ y₂ : ℝ} {H : ℝ → ℝ} (ha : a ≤ y₁) (hlt : y₁ < y₂)
    (hconv_left : ConvexOn ℝ (Icc a y₁) H) (hconv_right : ConvexOn ℝ (Ici y₂) H)
    (hderiv₁ : HasDerivAt H ((H y₂ - H y₁) / (y₂ - y₁)) y₁)
    (hderiv₂ : HasDerivAt H ((H y₂ - H y₁) / (y₂ - y₁)) y₂)
    (hchord_mid : ∀ y ∈ Icc y₁ y₂, chordLine H y₁ y₂ y ≤ H y)
    (hnonpos_left : ∀ y ∈ Icc a y₁, H y ≤ 0) (hnonpos_right : ∀ y ∈ Ici y₂, H y ≤ 0) :
    IsGreatestNonposConvexMinorantOn (Ici a) H (doubleTangencyMinorant H y₁ y₂) ∧
      HasDerivAt (doubleTangencyMinorant H y₁ y₂) ((H y₂ - H y₁) / (y₂ - y₁)) y₁ ∧
      HasDerivAt (doubleTangencyMinorant H y₁ y₂) ((H y₂ - H y₁) / (y₂ - y₁)) y₂ := by
  have hchord_le : ∀ y ∈ Ici a, chordLine H y₁ y₂ y ≤ H y := fun y hy ↦ by
    by_cases h1 : y ≤ y₁
    · exact chordLine_le_of_convexOn_hasDerivAt_left hconv_left hderiv₁ ⟨hy, h1⟩
    · push Not at h1; by_cases h2 : y ≤ y₂; · exact hchord_mid y ⟨h1.le, h2⟩
      · push Not at h2
        exact chordLine_le_of_convexOn_hasDerivAt_right hlt hconv_right hderiv₂ h2.le
  exact ⟨isGreatestNonposConvexMinorantOn_doubleTangencyMinorant ha hlt hconv_left hconv_right
      hchord_le hnonpos_left hnonpos_right,
    hasDerivAt_doubleTangencyMinorant_left hlt hderiv₁,
    hasDerivAt_doubleTangencyMinorant_right hlt hderiv₂⟩

/-- Quadratic running-cost potential $u(x) = \frac{\lambda}{\alpha^2} + \frac{\lambda}{\alpha} x^2$
solving $(\mathcal{G} - \alpha) u(x) = -\lambda x^2$ for $\alpha \ne 0$. -/
noncomputable def quadraticRunningCostPotential (α lam x : ℝ) : ℝ :=
  lam / α ^ 2 + lam / α * x ^ 2

lemma quadraticRunningCostPotential_def (α lam x : ℝ) :
    quadraticRunningCostPotential α lam x = lam / α ^ 2 + lam / α * x ^ 2 := rfl

theorem hasDerivAt_quadraticRunningCostPotential (α lam x : ℝ) :
    HasDerivAt (quadraticRunningCostPotential α lam) (2 * (lam / α) * x) x := by
  change HasDerivAt (fun z ↦ lam / α ^ 2 + lam / α * z ^ 2) _ x
  convert ((by simpa using hasDerivAt_pow 2 x :
    HasDerivAt (fun z : ℝ ↦ z ^ 2) (2 * x) x).const_mul (lam / α)).const_add (lam / α ^ 2)
    using 1; ring

theorem hasDerivAt_deriv_quadraticRunningCostPotential (α lam x : ℝ) :
    HasDerivAt (deriv (quadraticRunningCostPotential α lam)) (2 * (lam / α)) x := by
  rw [show deriv (quadraticRunningCostPotential α lam) = fun z ↦ 2 * (lam / α) * z from
    funext fun z ↦ (hasDerivAt_quadraticRunningCostPotential α lam z).deriv]
  simpa using (hasDerivAt_id x).const_mul (2 * (lam / α))

/-- Resolvent identity $(\mathcal{G} - \alpha) u(x) = -\lambda x^2$ whenever $\alpha \ne 0$. -/
theorem brownianResolvent_quadraticRunningCostPotential {α : ℝ} (hα : α ≠ 0) (lam x : ℝ) :
    brownianResolvent α (quadraticRunningCostPotential α lam) x = -(lam * x ^ 2) := by
  rw [brownianResolvent_def, brownianGenerator_def,
    (hasDerivAt_deriv_quadraticRunningCostPotential α lam x).deriv,
    quadraticRunningCostPotential_def]; field_simp; ring
end ConvexMinorants

section Witnesses
private def witnessQuad (y : ℝ) : ℝ := (y - 1) ^ 2 - 2

private lemma convexOn_witnessQuad : ConvexOn ℝ (Icc (0 : ℝ) 1) witnessQuad := by
  refine ⟨convex_Icc 0 1, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul, witnessQuad]
  have hid : a * ((x - 1) ^ 2 - 2) + b * ((y - 1) ^ 2 - 2) - ((a * x + b * y - 1) ^ 2 - 2) =
      a * b * (x - y) ^ 2 := by rw [show b = 1 - a by linarith]; ring
  nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (x - y))]

private lemma witnessQuad_greatest :
    IsGreatestNonposConvexMinorantOn (Ici (0 : ℝ)) witnessQuad
        (horizontalRayMinorant witnessQuad 1) ∧
      HasDerivAt (horizontalRayMinorant witnessQuad 1) 0 1 := by
  have hd : HasDerivAt witnessQuad 0 1 := by
    change HasDerivAt (fun z : ℝ ↦ (z - 1) ^ 2 - 2) 0 1
    convert (((hasDerivAt_id' (1 : ℝ)).sub_const 1).pow 2).sub_const 2 using 1; norm_num
  exact isGreatestNonposConvexMinorantOn_horizontalRayMinorant_of_hasDerivAt_zero
    (a := 0) (y₀ := 1) (by norm_num) convexOn_witnessQuad hd (by norm_num [witnessQuad])
    (fun y _ ↦ by dsimp only [witnessQuad]; nlinarith [sq_nonneg (y - 1)])

/-- Positive witness for `IsGreatestNonposConvexMinorantOn`: non-constant `W`, `W'(1) = 0`. -/
theorem exists_isGreatestNonposConvexMinorantOn_witness :
    ∃ H W : ℝ → ℝ, IsGreatestNonposConvexMinorantOn (Ici (0 : ℝ)) H W ∧
      HasDerivAt W 0 1 ∧ W 0 ≠ W 1 ∧ W 2 < H 2 := by
  refine ⟨witnessQuad, horizontalRayMinorant witnessQuad 1,
    witnessQuad_greatest.1, witnessQuad_greatest.2, ?_, ?_⟩
  · simp [witnessQuad, horizontalRayMinorant_def]
  · rw [horizontalRayMinorant_of_ge witnessQuad (by norm_num : (1 : ℝ) ≤ 2)]; norm_num [witnessQuad]

/-- Positive witness for `IsNonposConvexMinorantOn` with non-constant `W`. -/
theorem exists_isNonposConvexMinorantOn_witness :
    ∃ H W : ℝ → ℝ, IsNonposConvexMinorantOn (Ici (0 : ℝ)) H W ∧ W 0 ≠ W 1 := by
  obtain ⟨H, W, hG, _, hne, _⟩ := exists_isGreatestNonposConvexMinorantOn_witness
  exact ⟨H, W, hG.1, hne⟩

/-- Negative witness for `IsNonposConvexMinorantOn`: `witnessQuad 3 = 2 > 0`. -/
theorem exists_not_isNonposConvexMinorantOn_witness :
    ∃ H W : ℝ → ℝ, ¬ IsNonposConvexMinorantOn (Ici (0 : ℝ)) H W :=
  ⟨witnessQuad, witnessQuad, fun h ↦ by
    have h3 := h.2.1 3 (by norm_num : (3 : ℝ) ∈ Ici 0); norm_num [witnessQuad] at h3⟩

/-- Negative witness for `IsGreatestNonposConvexMinorantOn`: `U ≡ -3` is strictly smaller. -/
theorem exists_not_isGreatestNonposConvexMinorantOn_witness :
    ∃ H U : ℝ → ℝ, IsNonposConvexMinorantOn (Ici (0 : ℝ)) H U ∧
      ¬ IsGreatestNonposConvexMinorantOn (Ici (0 : ℝ)) H U := by
  refine ⟨witnessQuad, fun _ ↦ -3, ⟨convexOn_const (-3) (convex_Ici 0), fun _ _ ↦ by norm_num,
    fun y _ ↦ by dsimp only [witnessQuad]; nlinarith [sq_nonneg (y - 1)]⟩, fun hgr ↦ ?_⟩
  have hle := hgr.2 (horizontalRayMinorant witnessQuad 1) witnessQuad_greatest.1.1 0
    (by norm_num : (0 : ℝ) ∈ Ici 0)
  rw [horizontalRayMinorant_of_le witnessQuad (by norm_num : (0 : ℝ) ≤ 1)] at hle
  norm_num [witnessQuad] at hle

/-- Nontrivial double-tangency witness on $[0, \infty)$ with knots $y_1 = 1 < y_2 = 3$. -/
theorem exists_doubleTangencyMinorant_witness :
    ∃ H : ℝ → ℝ, IsGreatestNonposConvexMinorantOn (Ici (0 : ℝ)) H (doubleTangencyMinorant H 1 3) ∧
      doubleTangencyMinorant H 1 3 0 ≠ doubleTangencyMinorant H 1 3 1 ∧
      doubleTangencyMinorant H 1 3 2 < H 2 := by
  let H : ℝ → ℝ := fun y ↦
    if y ≤ 1 then witnessQuad y else if y ≤ 3 then -2 + (y - 1) * (3 - y) else -2
  have hchord : ∀ y, chordLine H 1 3 y = -2 := fun y ↦ by
    rw [chordLine_def]; norm_num [H, witnessQuad]
  have hcl : ConvexOn ℝ (Icc (0 : ℝ) 1) H := convexOn_witnessQuad.congr fun y hy ↦ by simp [H, hy.2]
  have hcr : ConvexOn ℝ (Ici (3 : ℝ)) H := (convexOn_const (-2) (convex_Ici 3)).congr fun y hy ↦ by
    rcases hy.eq_or_lt with rfl | hgt; · norm_num [H]
    · simp [H, not_le.mpr hgt, not_le.mpr (by linarith : 1 < y)]
  refine ⟨H, isGreatestNonposConvexMinorantOn_doubleTangencyMinorant (by norm_num) (by norm_num)
    hcl hcr (fun y _ ↦ ?_) (fun y hy ↦ ?_) (fun y hy ↦ ?_), ?_, ?_⟩
  · rw [hchord]; by_cases h1 : y ≤ 1
    · simp only [H, h1, ↓reduceIte, witnessQuad]; nlinarith [sq_nonneg (y - 1)]
    · push Not at h1; by_cases h3 : y ≤ 3
      · simp only [H, not_le.mpr h1, h3, ↓reduceIte]; nlinarith
      · simp only [H, not_le.mpr h1, h3, ↓reduceIte, le_rfl]
  · simp only [H, hy.2, ↓reduceIte, witnessQuad]; nlinarith [hy.1, hy.2]
  · rcases hy.eq_or_lt with rfl | hgt; · norm_num [H]
    · simp only [H, not_le.mpr hgt, not_le.mpr (by linarith : 1 < y), ↓reduceIte]; norm_num
  · rw [doubleTangencyMinorant_of_le H (by norm_num : (0 : ℝ) ≤ 1),
      doubleTangencyMinorant_of_le H (le_rfl : (1 : ℝ) ≤ 1)]; norm_num [H, witnessQuad]
  · rw [doubleTangencyMinorant_of_mem_Icc H (by norm_num : (2 : ℝ) ∈ Icc 1 3), hchord]; norm_num [H]
end Witnesses

end ProbabilityTheory

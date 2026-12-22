/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PDE.TorusHeatKernel
public import PaperLib.Geometry.Riemannian.FlatTorus

import TauCeti.Analysis.Calculus.Gradient
import TauCeti.MeasureTheory.Measure.AddCircle

/-!
# The Mean-Zero Green Kernel on the Unit Flat Torus

Constructs the mean-zero Green kernel `G_n` (`torusGreenKernel`) and its spatial gradient kernel
`∇ G_n` (`torusGreenKernelGrad`) of `-Δ` on `UnitAddTorus (Fin n) = (ℝ / ℤ)^n` by improper time
integration of `torusHeatKernel n t z - 1` and `torusHeatKernelGrad n t z` over `(0, ∞)`, and
establishes joint `(0, ∞) × 𝕋ⁿ` integrability, `L¹` integrability, zero mean, even/odd symmetry,
uniform off-diagonal boundedness, Green representation formulas (both for Euclidean lifts and for
intrinsic `FlatTorus` Riemannian `laplaceBeltrami` / `mgradient` operators), and non-vacuity
witnesses on `UnitAddTorus (Fin 1)`.

## Main declarations

* `UnitAddTorus.torusGreenKernel`, `UnitAddTorus.torusGreenKernel_def`: the mean-zero Green kernel
  `G_n(z) = ∫_{t > 0} (p_t(z) - 1) dt`.
* `UnitAddTorus.torusGreenKernelGrad`, `UnitAddTorus.torusGreenKernelGrad_def`: the gradient Green
  kernel `∇ G_n(z) = ∫_{t > 0} ∇ p_t(z) dt`.
* `UnitAddTorus.measurable_torusHeatKernel_sub_one`,
  `UnitAddTorus.measurable_torusHeatKernelGrad`,
  `UnitAddTorus.integrable_prod_torusHeatKernel_sub_one`,
  `UnitAddTorus.integrable_prod_torusHeatKernelGrad`: joint measurability and product integrability
  on `(0, ∞) × 𝕋ⁿ`.
* `UnitAddTorus.integrable_torusGreenKernel`, `UnitAddTorus.integral_torusGreenKernel`,
  `UnitAddTorus.integrable_torusGreenKernelGrad`,
  `UnitAddTorus.integrable_torusGreenKernel_sub_left`,
  `UnitAddTorus.integral_abs_torusGreenKernel_sub_left`,
  `UnitAddTorus.integrable_torusGreenKernelGrad_sub_left`,
  `UnitAddTorus.integral_norm_torusGreenKernelGrad_sub_left`: `L¹` integrability, zero mean, and
  translation-invariant `L¹` corollaries on `UnitAddTorus (Fin n)`.
* `UnitAddTorus.torusGreenKernel_neg`, `UnitAddTorus.torusGreenKernelGrad_neg`: even/odd symmetry.
* `UnitAddTorus.exists_bound_torusGreenKernel_off_ball`,
  `UnitAddTorus.exists_bound_torusGreenKernel_compl_torusBall`: uniform off-diagonal boundedness in
  centered Euclidean coordinates and outside `torusBall 0 δ`.
* `UnitAddTorus.sub_integral_eq_integral_torusGreenKernel`,
  `UnitAddTorus.gradient_eq_integral_torusGreenKernelGrad`,
  `UnitAddTorus.sub_integral_eq_integral_torusGreenKernel_laplaceBeltrami`,
  `UnitAddTorus.mgradient_eq_integral_torusGreenKernelGrad`,
  `UnitAddTorus.norm_mgradient_eq_norm_integral_torusGreenKernelGrad`: Green representation
  formulas on `UnitAddTorus (Fin n)`.
* `UnitAddTorus.torusGreenKernelGrad_one_zero`, `UnitAddTorus.integral_torusGreenKernel_one`,
  `UnitAddTorus.integral_torusGreenKernel_cos_witness`, `UnitAddTorus.torusGreenKernel_one_ne_zero`:
  non-vacuity witnesses on `UnitAddTorus (Fin 1)`.
-/

@[expose] public section

noncomputable section

open Bundle Complex Filter Function InnerProductSpace Laplacian MeasureTheory Metric Real Set
  TauCeti TauCeti.Manifold Topology WithLp
open scoped ContDiff Gradient Manifold RealInnerProductSpace

namespace UnitAddTorus

/-! ### Private measurability, integration, and calculus helpers -/

private lemma measurable_repShift (n : ℕ) (m : Fin n → ℤ) :
    Measurable fun z : UnitAddTorus (Fin n) ↦
      toLp 2 (fun i ↦ (AddCircle.equivIco 1 0 (z i) : ℝ) + (m i : ℝ)) :=
  (EuclideanSpace.equiv (Fin n) ℝ).symm.continuous.measurable.comp <|
    measurable_pi_iff.2 fun i ↦
      ((measurable_subtypeVal.comp (AddCircle.measurableEquivIco 1 0).measurable).comp
        (measurable_pi_apply i)).add measurable_const

private lemma measurable_heatKernel_uncurry (n : ℕ) :
    Measurable fun q : ℝ × EuclideanSpace ℝ (Fin n) ↦ TauCeti.heatKernel q.1 q.2 := by
  have hfun : (fun q : ℝ × EuclideanSpace ℝ (Fin n) ↦ TauCeti.heatKernel q.1 q.2) =
      fun q ↦ (4 * π * q.1) ^ (-(Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) : ℝ) / 2) *
        Real.exp (-‖q.2‖ ^ 2 / (4 * q.1)) :=
    funext fun q ↦ TauCeti.heatKernel_apply q.1 q.2
  rw [hfun]
  exact (((measurable_const.mul measurable_fst).pow measurable_const).mul <|
    Real.measurable_exp.comp <|
      ((continuous_norm.pow 2).neg.measurable.comp measurable_snd).div
        (measurable_const.mul measurable_fst))

private lemma gradient_heatKernel_eq_formula (n : ℕ) (t : ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    ∇ (TauCeti.heatKernel t : EuclideanSpace ℝ (Fin n) → ℝ) y =
      (-(2 * t)⁻¹ * TauCeti.heatKernel t y) • y := by
  set c : ℝ := (4 * π * t) ^ (-(Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) : ℝ) / 2)
  have hfun : (TauCeti.heatKernel t : EuclideanSpace ℝ (Fin n) → ℝ) =
      c • (Real.exp ∘ fun w : EuclideanSpace ℝ (Fin n) ↦ (-(2 * t)⁻¹) / 2 * ‖w‖ ^ 2 + 0) := by
    funext w
    rw [Pi.smul_apply, Function.comp_apply, smul_eq_mul, TauCeti.heatKernel_apply]
    congr 2
    ring
  have hexp := (Real.hasDerivAt_exp _).comp_hasGradientAt
    (TauCeti.hasGradientAt_mul_norm_sq_add (E := EuclideanSpace ℝ (Fin n)) (-(2 * t)⁻¹) 0 y)
  calc ∇ (TauCeti.heatKernel t : EuclideanSpace ℝ (Fin n) → ℝ) y
      = ∇ (c • (Real.exp ∘ fun w : EuclideanSpace ℝ (Fin n) ↦
          (-(2 * t)⁻¹) / 2 * ‖w‖ ^ 2 + 0)) y := by rw [hfun]
    _ = (c * Real.exp (-(2 * t)⁻¹ / 2 * ‖y‖ ^ 2 + 0) * -(2 * t)⁻¹) • y := by
        rw [TauCeti.gradient_const_smul, conj_trivial, hexp.gradient]
        simp only [smul_smul]
        congr 1
        ring
    _ = (-(2 * t)⁻¹ * TauCeti.heatKernel t y) • y := by
        rw [TauCeti.heatKernel_apply]
        congr 1
        have hexp_eq : Real.exp (-(2 * t)⁻¹ / 2 * ‖y‖ ^ 2 + 0) =
            Real.exp (-‖y‖ ^ 2 / (4 * t)) := by congr 1; ring
        rw [hexp_eq]
        ring

private lemma measurable_grad_heatKernel_uncurry (n : ℕ) :
    Measurable fun q : ℝ × EuclideanSpace ℝ (Fin n) ↦
      ∇ (TauCeti.heatKernel q.1 : EuclideanSpace ℝ (Fin n) → ℝ) q.2 := by
  have hfun : (fun q : ℝ × EuclideanSpace ℝ (Fin n) ↦
      ∇ (TauCeti.heatKernel q.1 : EuclideanSpace ℝ (Fin n) → ℝ) q.2) =
      fun q ↦ (-(2 * q.1)⁻¹ * TauCeti.heatKernel q.1 q.2) • q.2 :=
    funext fun q ↦ gradient_heatKernel_eq_formula n q.1 q.2
  rw [hfun]
  exact (((measurable_const.mul measurable_fst).inv.neg.mul
    (measurable_heatKernel_uncurry n)).smul measurable_snd)

private lemma integrableOn_Ioi_of_norm_bounds {E : Type*} [NormedAddCommGroup E] {g : ℝ → E}
    (hg_meas : AEStronglyMeasurable g (volume.restrict (Ioi (0 : ℝ))))
    {A B r : ℝ} (hr : -1 < r)
    (h1 : ∀ t ∈ Ioc (0 : ℝ) 1, ‖g t‖ ≤ A * t ^ r)
    (h2 : ∀ t ∈ Ioi (1 : ℝ), ‖g t‖ ≤ B * Real.exp (-2 * π ^ 2 * t)) :
    IntegrableOn g (Ioi 0) := by
  rw [← Ioc_union_Ioi_eq_Ioi zero_le_one]
  refine IntegrableOn.union ?_ ?_
  · refine (((intervalIntegral.intervalIntegrable_rpow' hr).1).const_mul A).mono'
      (hg_meas.mono_set Ioc_subset_Ioi_self)
      ((ae_restrict_mem measurableSet_Ioc).mono h1)
  · refine ((integrableOn_exp_mul_Ioi (a := -2 * π ^ 2) (by nlinarith [Real.pi_pos]) 1).const_mul
      B).mono' (hg_meas.mono_set (Ioi_subset_Ioi zero_le_one))
      ((ae_restrict_mem measurableSet_Ioi).mono h2)

private lemma exists_bound_continuous_torus {n : ℕ} {g : UnitAddTorus (Fin n) → ℝ}
    (hg : Continuous g) : ∃ M, 0 ≤ M ∧ ∀ z, |g z| ≤ M :=
  ⟨‖(⟨g, hg⟩ : C(UnitAddTorus (Fin n), ℝ))‖, norm_nonneg _,
    fun z ↦ (ContinuousMap.mk g hg).norm_coe_le_norm z⟩

private lemma continuous_of_contDiff_ofEuclidean {n : ℕ} {u : UnitAddTorus (Fin n) → ℝ}
    (hu : ContDiff ℝ ∞ (u ∘ ofEuclidean n)) : Continuous u :=
  (contMDiff_iff_contDiff_comp_ofEuclidean.2 hu).continuous

private lemma measurePreserving_sub_left_torus {n : ℕ} (z : UnitAddTorus (Fin n)) :
    MeasurePreserving (fun y : UnitAddTorus (Fin n) ↦ z - y) volume volume :=
  Measure.measurePreserving_sub_left (volume : Measure (UnitAddTorus (Fin n))) z

/-! ### 1. Definitions of the Mean-Zero Green Kernel and its Gradient -/

/-- The **mean-zero Green kernel** `G_n` on the unit flat torus `UnitAddTorus (Fin n)`, defined by
improper time integration `∫_{t > 0} (p_t(z) - 1) dt` of the periodic heat kernel. -/
def torusGreenKernel (n : ℕ) (z : UnitAddTorus (Fin n)) : ℝ :=
  ∫ t in Set.Ioi (0 : ℝ), (torusHeatKernel n t z - 1)

/-- Definition unfolding lemma for `UnitAddTorus.torusGreenKernel`. -/
theorem torusGreenKernel_def (n : ℕ) (z : UnitAddTorus (Fin n)) :
    torusGreenKernel n z = ∫ t in Set.Ioi (0 : ℝ), (torusHeatKernel n t z - 1) :=
  rfl

/-- The **gradient of the mean-zero Green kernel** `∇ G_n` on `UnitAddTorus (Fin n)`, defined by
improper time integration `∫_{t > 0} ∇ p_t(z) dt` of the periodic heat kernel gradient. -/
def torusGreenKernelGrad (n : ℕ) (z : UnitAddTorus (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  ∫ t in Set.Ioi (0 : ℝ), torusHeatKernelGrad n t z

/-- Definition unfolding lemma for `UnitAddTorus.torusGreenKernelGrad`. -/
theorem torusGreenKernelGrad_def (n : ℕ) (z : UnitAddTorus (Fin n)) :
    torusGreenKernelGrad n z = ∫ t in Set.Ioi (0 : ℝ), torusHeatKernelGrad n t z :=
  rfl

/-! ### 2. Joint Measurability, Integrability, Zero Mean, Symmetry, and Off-Diagonal Bounds -/

/-- Joint Borel measurability of `(t, z) ↦ torusHeatKernel n t z - 1` on
`ℝ × UnitAddTorus (Fin n)` (in particular on `Set.Ioi (0 : ℝ) ×ˢ Set.univ`). -/
theorem measurable_torusHeatKernel_sub_one (n : ℕ) :
    Measurable (fun p : ℝ × UnitAddTorus (Fin n) ↦ torusHeatKernel n p.1 p.2 - 1) := by
  have hm : Measurable (fun p : ℝ × UnitAddTorus (Fin n) ↦ torusHeatKernel n p.1 p.2) := by
    simp_rw [torusHeatKernel_def]
    exact Measurable.tsum fun m ↦
      (measurable_heatKernel_uncurry n).comp
        (measurable_fst.prodMk ((measurable_repShift n m).comp measurable_snd))
  exact hm.sub measurable_const

/-- Joint Borel measurability of `(t, z) ↦ torusHeatKernelGrad n t z` on
`ℝ × UnitAddTorus (Fin n)` (in particular on `Set.Ioi (0 : ℝ) ×ˢ Set.univ`). -/
theorem measurable_torusHeatKernelGrad (n : ℕ) :
    Measurable (fun p : ℝ × UnitAddTorus (Fin n) ↦ torusHeatKernelGrad n p.1 p.2) := by
  simp_rw [torusHeatKernelGrad_def]
  exact Measurable.tsum fun m ↦
    (measurable_grad_heatKernel_uncurry n).comp
      (measurable_fst.prodMk ((measurable_repShift n m).comp measurable_snd))

/-- Joint product integrability of `(t, z) ↦ torusHeatKernel n t z - 1` on
`(0, ∞) × UnitAddTorus (Fin n)`. -/
theorem integrable_prod_torusHeatKernel_sub_one (n : ℕ) :
    Integrable (fun p : ℝ × UnitAddTorus (Fin n) ↦ torusHeatKernel n p.1 p.2 - 1)
      ((volume.restrict (Set.Ioi (0 : ℝ))).prod volume) := by
  have hmeas : AEStronglyMeasurable
      (fun p : ℝ × UnitAddTorus (Fin n) ↦ torusHeatKernel n p.1 p.2 - 1)
      ((volume.restrict (Set.Ioi (0 : ℝ))).prod volume) :=
    (measurable_torusHeatKernel_sub_one n).aestronglyMeasurable
  rw [integrable_prod_iff hmeas]
  refine ⟨(ae_restrict_mem measurableSet_Ioi).mono fun t ht ↦
      ((continuous_torusHeatKernel ht).sub continuous_const).integrable_of_hasCompactSupport
        (.of_compactSpace _), ?_⟩
  obtain ⟨C, _, hC⟩ := exists_bound_torusHeatKernel_sub_one_ge_one n
  exact integrableOn_Ioi_of_norm_bounds hmeas.norm.integral_prod_right'
    (A := 2) (B := C) (r := 0) (by norm_num)
    (fun t ⟨ht0, _⟩ ↦ by
      rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _), Real.rpow_zero, mul_one]
      simpa only [Real.norm_eq_abs] using integral_abs_torusHeatKernel_sub_one_le (n := n) ht0)
    (fun t ht1 ↦ by
      rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
      calc ∫ z : UnitAddTorus (Fin n), ‖torusHeatKernel n t z - 1‖
          ≤ ∫ _z : UnitAddTorus (Fin n), C * Real.exp (-2 * π ^ 2 * t) :=
            integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _) (integrable_const _)
              (ae_of_all _ fun z ↦ by
                dsimp only; rw [Real.norm_eq_abs]; exact hC t (le_of_lt ht1) z)
        _ = C * Real.exp (-2 * π ^ 2 * t) := by simp [probReal_univ])

/-- Joint product integrability of `(t, z) ↦ torusHeatKernelGrad n t z` on
`(0, ∞) × UnitAddTorus (Fin n)`. -/
theorem integrable_prod_torusHeatKernelGrad (n : ℕ) :
    Integrable (fun p : ℝ × UnitAddTorus (Fin n) ↦ torusHeatKernelGrad n p.1 p.2)
      ((volume.restrict (Set.Ioi (0 : ℝ))).prod volume) := by
  have hmeas : AEStronglyMeasurable
      (fun p : ℝ × UnitAddTorus (Fin n) ↦ torusHeatKernelGrad n p.1 p.2)
      ((volume.restrict (Set.Ioi (0 : ℝ))).prod volume) :=
    (measurable_torusHeatKernelGrad n).aestronglyMeasurable
  rw [integrable_prod_iff hmeas]
  refine ⟨(ae_restrict_mem measurableSet_Ioi).mono fun t ht ↦
      (continuous_torusHeatKernelGrad ht).integrable_of_hasCompactSupport (.of_compactSpace _), ?_⟩
  obtain ⟨C₁, _, hC₁⟩ := exists_integral_norm_torusHeatKernelGrad_le n
  obtain ⟨C₂, _, hC₂⟩ := exists_bound_torusHeatKernelGrad_ge_one n
  exact integrableOn_Ioi_of_norm_bounds hmeas.norm.integral_prod_right'
    (A := C₁) (B := C₂) (r := -(1 / 2 : ℝ)) (by norm_num)
    (fun t ⟨ht0, _⟩ ↦ by
      rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
      exact hC₁ t ht0)
    (fun t ht1 ↦ by
      rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
      calc ∫ z : UnitAddTorus (Fin n), ‖torusHeatKernelGrad n t z‖
          ≤ ∫ _z : UnitAddTorus (Fin n), C₂ * Real.exp (-2 * π ^ 2 * t) :=
            integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _) (integrable_const _)
              (ae_of_all _ fun z ↦ hC₂ t (le_of_lt ht1) z)
        _ = C₂ * Real.exp (-2 * π ^ 2 * t) := by simp [probReal_univ])

/-- The mean-zero Green kernel `torusGreenKernel n` is `L¹`-integrable on `UnitAddTorus (Fin n)`. -/
theorem integrable_torusGreenKernel (n : ℕ) :
    Integrable (torusGreenKernel n) (volume : Measure (UnitAddTorus (Fin n))) :=
  (integrable_prod_torusHeatKernel_sub_one n).integral_prod_right

/-- The mean-zero Green kernel `torusGreenKernel n` has Haar integral `0` on
`UnitAddTorus (Fin n)`. -/
theorem integral_torusGreenKernel (n : ℕ) :
    ∫ z : UnitAddTorus (Fin n), torusGreenKernel n z = 0 := by
  simp_rw [torusGreenKernel_def]
  rw [← integral_integral_swap (integrable_prod_torusHeatKernel_sub_one n)]
  refine (setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_).trans
    (integral_zero ℝ ℝ)
  have hp : Integrable (torusHeatKernel n t) :=
    (continuous_torusHeatKernel ht).integrable_of_hasCompactSupport (.of_compactSpace _)
  rw [integral_sub hp (integrable_const 1), integral_torusHeatKernel ht]
  simp [probReal_univ]

/-- The Green kernel gradient `torusGreenKernelGrad n` is `L¹`-integrable on
`UnitAddTorus (Fin n)`. -/
theorem integrable_torusGreenKernelGrad (n : ℕ) :
    Integrable (torusGreenKernelGrad n) (volume : Measure (UnitAddTorus (Fin n))) :=
  (integrable_prod_torusHeatKernelGrad n).integral_prod_right

/-- Translation-invariant `L¹` integrability of `y ↦ torusGreenKernel n (x - y)` on
`UnitAddTorus (Fin n)`. -/
theorem integrable_torusGreenKernel_sub_left (n : ℕ) (x : UnitAddTorus (Fin n)) :
    Integrable (fun y : UnitAddTorus (Fin n) ↦ torusGreenKernel n (x - y)) volume :=
  (integrable_torusGreenKernel n).comp_sub_left x

/-- Translation invariance of the `L¹` norm of `torusGreenKernel n`. -/
theorem integral_abs_torusGreenKernel_sub_left (n : ℕ) (x : UnitAddTorus (Fin n)) :
    ∫ y : UnitAddTorus (Fin n), |torusGreenKernel n (x - y)| =
      ∫ z : UnitAddTorus (Fin n), |torusGreenKernel n z| :=
  integral_sub_left_eq_self (fun z ↦ |torusGreenKernel n z|) volume x

/-- Translation-invariant `L¹` integrability of `y ↦ torusGreenKernelGrad n (x - y)` on
`UnitAddTorus (Fin n)`. -/
theorem integrable_torusGreenKernelGrad_sub_left (n : ℕ) (x : UnitAddTorus (Fin n)) :
    Integrable (fun y : UnitAddTorus (Fin n) ↦ torusGreenKernelGrad n (x - y)) volume :=
  (integrable_torusGreenKernelGrad n).comp_sub_left x

/-- Translation invariance of the `L¹` norm of `torusGreenKernelGrad n`. -/
theorem integral_norm_torusGreenKernelGrad_sub_left (n : ℕ) (x : UnitAddTorus (Fin n)) :
    ∫ y : UnitAddTorus (Fin n), ‖torusGreenKernelGrad n (x - y)‖ =
      ∫ z : UnitAddTorus (Fin n), ‖torusGreenKernelGrad n z‖ :=
  integral_sub_left_eq_self (fun z ↦ ‖torusGreenKernelGrad n z‖) volume x

/-- The mean-zero Green kernel is even: `G_n(-z) = G_n(z)`. -/
@[simp]
theorem torusGreenKernel_neg {n : ℕ} (z : UnitAddTorus (Fin n)) :
    torusGreenKernel n (-z) = torusGreenKernel n z := by
  simp [torusGreenKernel_def]

/-- The Green kernel gradient is odd: `∇ G_n(-z) = -∇ G_n(z)`. -/
@[simp]
theorem torusGreenKernelGrad_neg {n : ℕ} (z : UnitAddTorus (Fin n)) :
    torusGreenKernelGrad n (-z) = -torusGreenKernelGrad n z := by
  simp [torusGreenKernelGrad_def, integral_neg]

/-- Uniform off-diagonal boundedness of `torusGreenKernel` and `torusGreenKernelGrad` in centered
Euclidean coordinates: for every `δ > 0`, there exists `C > 0` such that
`|G_n(π(x))| ≤ C` and `‖∇ G_n(π(x))‖ ≤ C` for all `x ∈ [-1/2, 1/2]ⁿ` with `δ ≤ ‖x‖`. -/
theorem exists_bound_torusGreenKernel_off_ball (n : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C > 0, ∀ x : EuclideanSpace ℝ (Fin n), (∀ i, |x.ofLp i| ≤ 1 / 2) → δ ≤ ‖x‖ →
      |torusGreenKernel n (ofEuclidean n x)| ≤ C ∧
        ‖torusGreenKernelGrad n (ofEuclidean n x)‖ ≤ C := by
  obtain ⟨C₁, hC₁0, hC₁⟩ := exists_bound_torusHeatKernel_off_ball n hδ
  obtain ⟨C₂, _, hC₂⟩ := exists_bound_torusHeatKernelGrad_off_ball n hδ
  obtain ⟨D₁, hD₁0, hD₁⟩ := exists_bound_torusHeatKernel_sub_one_ge_one n
  obtain ⟨D₂, _, hD₂⟩ := exists_bound_torusHeatKernelGrad_ge_one n
  set A : ℝ := max (C₁ + 1) C₂
  set B : ℝ := max D₁ D₂
  have hA : 0 < A := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hB : 0 < B := lt_of_lt_of_le hD₁0 (le_max_left _ _)
  set I_exp : ℝ := ∫ t in Ioi (1 : ℝ), Real.exp (-2 * π ^ 2 * t)
  have h_exp_int : IntegrableOn (fun t : ℝ ↦ Real.exp (-2 * π ^ 2 * t)) (Ioi 1) :=
    integrableOn_exp_mul_Ioi (a := -2 * π ^ 2) (by nlinarith [Real.pi_pos]) 1
  have hI_nonneg : 0 ≤ I_exp := setIntegral_nonneg measurableSet_Ioi fun _ _ ↦ (Real.exp_pos _).le
  refine ⟨A + B * I_exp, by positivity, fun x hx_box hxδ ↦ ?_⟩
  set z : UnitAddTorus (Fin n) := ofEuclidean n x
  have hz_eq : z = fun i ↦ (x.ofLp i : UnitAddCircle) := ofEuclidean_def n x
  have hbd1_small : ∀ t ∈ Ioc (0 : ℝ) 1, ‖torusHeatKernel n t z - 1‖ ≤ A := fun t ht ↦ by
    rw [Real.norm_eq_abs]
    have h1 := hC₁ t ht x hx_box hxδ
    rw [← hz_eq] at h1
    calc |torusHeatKernel n t z - 1|
        ≤ |torusHeatKernel n t z| + 1 := by simpa using abs_sub (torusHeatKernel n t z) 1
      _ ≤ C₁ + 1 := by linarith
      _ ≤ A := le_max_left _ _
  have hbd1_large : ∀ t ∈ Ioi (1 : ℝ),
      ‖torusHeatKernel n t z - 1‖ ≤ B * Real.exp (-2 * π ^ 2 * t) := fun t ht ↦ by
    rw [Real.norm_eq_abs]
    exact (hD₁ t (le_of_lt ht) z).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
  have hbd2_small : ∀ t ∈ Ioc (0 : ℝ) 1, ‖torusHeatKernelGrad n t z‖ ≤ A := fun t ht ↦ by
    rw [hz_eq]
    exact (hC₂ t ht x hx_box hxδ).trans (le_max_right _ _)
  have hbd2_large : ∀ t ∈ Ioi (1 : ℝ),
      ‖torusHeatKernelGrad n t z‖ ≤ B * Real.exp (-2 * π ^ 2 * t) := fun t ht ↦
    (hD₂ t (le_of_lt ht) z).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le)
  have hint_small : IntegrableOn
      (fun t : ℝ ↦ if t ≤ 1 then A else B * Real.exp (-2 * π ^ 2 * t)) (Ioc 0 1) :=
    (integrableOn_const (hs := by simp) : IntegrableOn (fun _ : ℝ ↦ A) (Ioc 0 1)).congr_fun
      (fun _ ht ↦ (ite_eq_left_iff.2 fun h ↦ (h ht.2).elim).symm) measurableSet_Ioc
  have hint_large : IntegrableOn
      (fun t : ℝ ↦ if t ≤ 1 then A else B * Real.exp (-2 * π ^ 2 * t)) (Ioi 1) :=
    IntegrableOn.congr_fun (h_exp_int.const_mul B)
      (fun _ (ht : 1 < _) ↦ (ite_eq_right_iff.2 fun h ↦ (not_le.2 ht h).elim).symm)
      measurableSet_Ioi
  have hint_dom : IntegrableOn
      (fun t : ℝ ↦ if t ≤ 1 then A else B * Real.exp (-2 * π ^ 2 * t)) (Ioi 0) := by
    rw [← Ioc_union_Ioi_eq_Ioi zero_le_one]
    exact hint_small.union hint_large
  have hdom_val : ∫ t in Ioi (0 : ℝ),
      (if t ≤ 1 then A else B * Real.exp (-2 * π ^ 2 * t)) = A + B * I_exp := by
    rw [← Ioc_union_Ioi_eq_Ioi zero_le_one,
      setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi hint_small hint_large,
      setIntegral_congr_fun measurableSet_Ioc
        (fun _ ht ↦ ite_eq_left_iff.2 fun h ↦ (h ht.2).elim),
      setIntegral_congr_fun measurableSet_Ioi
        (fun _ (ht : 1 < _) ↦ ite_eq_right_iff.2 fun h ↦ (not_le.2 ht h).elim),
      setIntegral_const, Real.volume_real_Ioc_of_le zero_le_one, sub_zero, one_smul,
      integral_const_mul]
  constructor
  · rw [← Real.norm_eq_abs, torusGreenKernel_def]
    exact (norm_integral_le_integral_norm _).trans <|
      (integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _) hint_dom
        ((ae_restrict_mem measurableSet_Ioi).mono fun t (ht0 : 0 < t) ↦ by
          dsimp only
          split_ifs with ht1
          · exact hbd1_small t ⟨ht0, ht1⟩
          · exact hbd1_large t (not_le.1 ht1))).trans_eq hdom_val
  · rw [torusGreenKernelGrad_def]
    exact (norm_integral_le_integral_norm _).trans <|
      (integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _) hint_dom
        ((ae_restrict_mem measurableSet_Ioi).mono fun t (ht0 : 0 < t) ↦ by
          dsimp only
          split_ifs with ht1
          · exact hbd2_small t ⟨ht0, ht1⟩
          · exact hbd2_large t (not_le.1 ht1))).trans_eq hdom_val

/-- Uniform off-diagonal boundedness of `torusGreenKernel` and `torusGreenKernelGrad` outside
`torusBall 0 δ`: for every `δ > 0`, there exists `C > 0` such that `|G_n(z)| ≤ C` and
`‖∇ G_n(z)‖ ≤ C` for all `z ∉ torusBall 0 δ`. -/
theorem exists_bound_torusGreenKernel_compl_torusBall (n : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C > 0, ∀ z ∉ torusBall (0 : UnitAddTorus (Fin n)) δ,
      |torusGreenKernel n z| ≤ C ∧ ‖torusGreenKernelGrad n z‖ ≤ C := by
  obtain ⟨C, hC0, hC⟩ := exists_bound_torusGreenKernel_off_ball n hδ
  refine ⟨C, hC0, fun z hz ↦ ?_⟩
  let x : EuclideanSpace ℝ (Fin n) :=
    toLp 2 (fun i ↦ (AddCircle.equivIco 1 (-(1 / 2 : ℝ)) (z i) : ℝ))
  have hx_proj : ofEuclidean n x = z := by
    ext i
    rw [ofEuclidean_apply]
    exact AddCircle.coe_equivIco (p := (1 : ℝ)) (a := -(1 / 2 : ℝ)) (y := z i)
  have hx_box : ∀ i, |x.ofLp i| ≤ 1 / 2 := fun i ↦ by
    obtain ⟨h1, h2⟩ := (AddCircle.equivIco 1 (-(1 / 2 : ℝ)) (z i)).property
    exact abs_le.2 ⟨h1, by linarith⟩
  have hxδ : δ ≤ ‖x‖ := by
    by_contra hlt
    exact hz (mem_torusBall_iff.2 ⟨x, not_le.1 hlt, by rw [zero_add, hx_proj]⟩)
  rw [← hx_proj]
  exact hC x hx_box hxδ

/-! ### 3. Green Representation Formulas on `UnitAddTorus (Fin n)` -/

/-- **Green representation formula on `UnitAddTorus (Fin n)` (Euclidean lift form)**:
for smooth periodic `u` with `F ∘ ofEuclidean n = -Δ (u ∘ ofEuclidean n)`,
`u(z) - ∫ u = ∫ y, G_n(z - y) F(y)`. -/
theorem sub_integral_eq_integral_torusGreenKernel {n : ℕ} {u F : UnitAddTorus (Fin n) → ℝ}
    (hu : ContDiff ℝ ∞ (u ∘ ofEuclidean n))
    (hF : ∀ x : EuclideanSpace ℝ (Fin n),
      F (ofEuclidean n x) = -Δ (u ∘ ofEuclidean n) x)
    (z : UnitAddTorus (Fin n)) :
    u z - ∫ y : UnitAddTorus (Fin n), u y =
      ∫ y : UnitAddTorus (Fin n), torusGreenKernel n (z - y) * F y := by
  have hF_cd : ContDiff ℝ ∞ (F ∘ ofEuclidean n) := by
    rw [show F ∘ ofEuclidean n = fun x ↦ -Δ (u ∘ ofEuclidean n) x from funext hF]
    exact (hu.laplacian (by simp)).neg
  have hF_cont : Continuous F := continuous_of_contDiff_ofEuclidean hF_cd
  obtain ⟨M, _, hM⟩ := exists_bound_continuous_torus hF_cont
  have hprod_shift : Integrable
      (fun p : ℝ × UnitAddTorus (Fin n) ↦ torusHeatKernel n p.1 (z - p.2) - 1)
      ((volume.restrict (Ioi (0 : ℝ))).prod volume) := by
    have hmp : MeasurePreserving (fun p : ℝ × UnitAddTorus (Fin n) ↦ (p.1, z - p.2))
        ((volume.restrict (Ioi (0 : ℝ))).prod volume)
        ((volume.restrict (Ioi (0 : ℝ))).prod volume) :=
      (MeasurePreserving.id _).prod (measurePreserving_sub_left_torus z)
    exact (hmp.integrable_comp (integrable_prod_torusHeatKernel_sub_one n).aestronglyMeasurable).2
      (integrable_prod_torusHeatKernel_sub_one n)
  have hprod_mul : Integrable
      (fun p : ℝ × UnitAddTorus (Fin n) ↦ (torusHeatKernel n p.1 (z - p.2) - 1) * F p.2)
      ((volume.restrict (Ioi (0 : ℝ))).prod volume) :=
    (hprod_shift.norm.mul_const M).mono'
      (hprod_shift.aestronglyMeasurable.mul
        (hF_cont.comp continuous_snd).aestronglyMeasurable)
      (ae_of_all _ fun p ↦ by
        change ‖(torusHeatKernel n p.1 (z - p.2) - 1) * F p.2‖ ≤
          ‖torusHeatKernel n p.1 (z - p.2) - 1‖ * M
        rw [norm_mul, Real.norm_eq_abs (F p.2)]
        exact mul_le_mul_of_nonneg_left (hM p.2) (norm_nonneg _))
  have hcomp_eq : u ∘ ofEuclidean n =
      fun y : EuclideanSpace ℝ (Fin n) ↦ u (fun i ↦ (y.ofLp i : UnitAddCircle)) :=
    funext fun y ↦ congrArg u (ofEuclidean_def n y)
  have hu' : ContDiff ℝ ∞
      (fun y : EuclideanSpace ℝ (Fin n) ↦ u (fun i ↦ (y.ofLp i : UnitAddCircle))) := by
    rwa [← hcomp_eq]
  have hF' : ∀ w : EuclideanSpace ℝ (Fin n),
      F (fun i ↦ (w.ofLp i : UnitAddCircle)) =
        -Δ (fun y : EuclideanSpace ℝ (Fin n) ↦ u (fun i ↦ (y.ofLp i : UnitAddCircle))) w := by
    intro w
    rw [← ofEuclidean_def n w, ← hcomp_eq]
    exact hF w
  rw [sub_integral_eq_integral_torusHeatKernel hu' hF' z, integral_integral_swap hprod_mul]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  change (∫ t in Ioi (0 : ℝ), (torusHeatKernel n t (z - y) - 1) * F y) =
    torusGreenKernel n (z - y) * F y
  rw [integral_mul_const, torusGreenKernel_def]

/-- **Gradient Green representation formula on `UnitAddTorus (Fin n)` (Euclidean lift form)**:
for smooth periodic `u` with `F ∘ ofEuclidean n = -Δ (u ∘ ofEuclidean n)`,
`∇ (u ∘ ofEuclidean n) x = ∫ y, F(y) • ∇ G_n(ofEuclidean n x - y)`. -/
theorem gradient_eq_integral_torusGreenKernelGrad {n : ℕ} {u F : UnitAddTorus (Fin n) → ℝ}
    (hu : ContDiff ℝ ∞ (u ∘ ofEuclidean n))
    (hF : ∀ x : EuclideanSpace ℝ (Fin n),
      F (ofEuclidean n x) = -Δ (u ∘ ofEuclidean n) x)
    (x : EuclideanSpace ℝ (Fin n)) :
    ∇ (u ∘ ofEuclidean n) x =
      ∫ y : UnitAddTorus (Fin n),
        F y • torusGreenKernelGrad n (ofEuclidean n x - y) := by
  have hF_cd : ContDiff ℝ ∞ (F ∘ ofEuclidean n) := by
    rw [show F ∘ ofEuclidean n = fun w ↦ -Δ (u ∘ ofEuclidean n) w from funext hF]
    exact (hu.laplacian (by simp)).neg
  have hF_cont : Continuous F := continuous_of_contDiff_ofEuclidean hF_cd
  obtain ⟨M, _, hM⟩ := exists_bound_continuous_torus hF_cont
  set z : UnitAddTorus (Fin n) := ofEuclidean n x
  have hprod_shift : Integrable
      (fun p : ℝ × UnitAddTorus (Fin n) ↦ torusHeatKernelGrad n p.1 (z - p.2))
      ((volume.restrict (Ioi (0 : ℝ))).prod volume) := by
    have hmp : MeasurePreserving (fun p : ℝ × UnitAddTorus (Fin n) ↦ (p.1, z - p.2))
        ((volume.restrict (Ioi (0 : ℝ))).prod volume)
        ((volume.restrict (Ioi (0 : ℝ))).prod volume) :=
      (MeasurePreserving.id _).prod (measurePreserving_sub_left_torus z)
    exact (hmp.integrable_comp (integrable_prod_torusHeatKernelGrad n).aestronglyMeasurable).2
      (integrable_prod_torusHeatKernelGrad n)
  have hprod_smul : Integrable
      (fun p : ℝ × UnitAddTorus (Fin n) ↦ F p.2 • torusHeatKernelGrad n p.1 (z - p.2))
      ((volume.restrict (Ioi (0 : ℝ))).prod volume) :=
    (hprod_shift.norm.const_mul M).mono'
      ((hF_cont.comp continuous_snd).aestronglyMeasurable.smul
        hprod_shift.aestronglyMeasurable)
      (ae_of_all _ fun p ↦ by
        change ‖F p.2 • torusHeatKernelGrad n p.1 (z - p.2)‖ ≤
          M * ‖torusHeatKernelGrad n p.1 (z - p.2)‖
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (hM p.2) (norm_nonneg _))
  have hcomp_eq : u ∘ ofEuclidean n =
      fun y : EuclideanSpace ℝ (Fin n) ↦ u (fun i ↦ (y.ofLp i : UnitAddCircle)) :=
    funext fun y ↦ congrArg u (ofEuclidean_def n y)
  have hu' : ContDiff ℝ ∞
      (fun y : EuclideanSpace ℝ (Fin n) ↦ u (fun i ↦ (y.ofLp i : UnitAddCircle))) := by
    rwa [← hcomp_eq]
  have hF' : ∀ w : EuclideanSpace ℝ (Fin n),
      F (fun i ↦ (w.ofLp i : UnitAddCircle)) =
        -Δ (fun y : EuclideanSpace ℝ (Fin n) ↦ u (fun i ↦ (y.ofLp i : UnitAddCircle))) w := by
    intro w
    rw [← ofEuclidean_def n w, ← hcomp_eq]
    exact hF w
  have hgrad := gradient_eq_integral_torusHeatKernelGrad hu' hF' x
  rw [← hcomp_eq, ← ofEuclidean_def n x] at hgrad
  rw [hgrad, integral_integral_swap hprod_smul]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  change (∫ t in Ioi (0 : ℝ), F y • torusHeatKernelGrad n t (z - y)) =
    F y • torusGreenKernelGrad n (z - y)
  rw [integral_smul, torusGreenKernelGrad_def]

section IntrinsicFlatTorus

open scoped FlatTorus

/-- **Intrinsic Green representation formula on `UnitAddTorus (Fin n)`**:
for `u ∈ C^∞(𝕋ⁿ)`, `u(z) - ∫ u = ∫ y, G_n(z - y) (-Δ_{𝕋ⁿ} u(y))`. -/
theorem sub_integral_eq_integral_torusGreenKernel_laplaceBeltrami {n : ℕ}
    {u : UnitAddTorus (Fin n) → ℝ}
    (hu : ContMDiff (ModelWithCorners.pi fun _ : Fin n ↦ 𝓘(ℝ)) 𝓘(ℝ) ∞ u)
    (z : UnitAddTorus (Fin n)) :
    u z - ∫ y : UnitAddTorus (Fin n), u y =
      ∫ y : UnitAddTorus (Fin n),
        torusGreenKernel n (z - y) *
          (-TauCeti.Manifold.laplaceBeltrami
            (ModelWithCorners.pi fun _ : Fin n ↦ 𝓘(ℝ)) u y) :=
  sub_integral_eq_integral_torusGreenKernel
    (contMDiff_iff_contDiff_comp_ofEuclidean.1 hu)
    (fun x ↦ congrArg Neg.neg
      (laplaceBeltrami_ofEuclidean (x := x) ((hu.of_le (by simp)).contMDiffAt)))
    z

/-- **Intrinsic gradient Green representation formula on `UnitAddTorus (Fin n)`**:
for `u ∈ C^∞(𝕋ⁿ)`, the Riemannian gradient `mgradient _ u z` equals the coordinate tuple of
`∫ y, (-Δ_{𝕋ⁿ} u(y)) • ∇ G_n(z - y)`. -/
theorem mgradient_eq_integral_torusGreenKernelGrad {n : ℕ}
    {u : UnitAddTorus (Fin n) → ℝ}
    (hu : ContMDiff (ModelWithCorners.pi fun _ : Fin n ↦ 𝓘(ℝ)) 𝓘(ℝ) ∞ u)
    (z : UnitAddTorus (Fin n)) :
    TauCeti.Manifold.mgradient (ModelWithCorners.pi fun _ : Fin n ↦ 𝓘(ℝ)) u z =
      (EuclideanSpace.equiv (Fin n) ℝ)
        (∫ y : UnitAddTorus (Fin n),
          (-TauCeti.Manifold.laplaceBeltrami
              (ModelWithCorners.pi fun _ : Fin n ↦ 𝓘(ℝ)) u y) •
            torusGreenKernelGrad n (z - y)) := by
  obtain ⟨x, rfl⟩ := surjective_ofEuclidean n z
  rw [mgradient_ofEuclidean (hu.mdifferentiableAt (by simp)),
    gradient_eq_integral_torusGreenKernelGrad
      (F := fun y ↦ -TauCeti.Manifold.laplaceBeltrami
        (ModelWithCorners.pi fun _ : Fin n ↦ 𝓘(ℝ)) u y)
      (contMDiff_iff_contDiff_comp_ofEuclidean.1 hu)
      (fun w ↦ congrArg Neg.neg
        (laplaceBeltrami_ofEuclidean (x := w) ((hu.of_le (by simp)).contMDiffAt))) x]

/-- **Intrinsic gradient norm Green representation formula on `UnitAddTorus (Fin n)`**:
for `u ∈ C^∞(𝕋ⁿ)`, `‖mgradient _ u z‖ = ‖∫ y, (-Δ_{𝕋ⁿ} u(y)) • ∇ G_n(z - y)‖`. -/
theorem norm_mgradient_eq_norm_integral_torusGreenKernelGrad {n : ℕ}
    {u : UnitAddTorus (Fin n) → ℝ}
    (hu : ContMDiff (ModelWithCorners.pi fun _ : Fin n ↦ 𝓘(ℝ)) 𝓘(ℝ) ∞ u)
    (z : UnitAddTorus (Fin n)) :
    ‖TauCeti.Manifold.mgradient (ModelWithCorners.pi fun _ : Fin n ↦ 𝓘(ℝ)) u z‖ =
      ‖∫ y : UnitAddTorus (Fin n),
        (-TauCeti.Manifold.laplaceBeltrami
            (ModelWithCorners.pi fun _ : Fin n ↦ 𝓘(ℝ)) u y) •
          torusGreenKernelGrad n (z - y)‖ := by
  obtain ⟨x, rfl⟩ := surjective_ofEuclidean n z
  rw [norm_mgradient_ofEuclidean (hu.mdifferentiableAt (by simp)),
    gradient_eq_integral_torusGreenKernelGrad
      (F := fun y ↦ -TauCeti.Manifold.laplaceBeltrami
        (ModelWithCorners.pi fun _ : Fin n ↦ 𝓘(ℝ)) u y)
      (contMDiff_iff_contDiff_comp_ofEuclidean.1 hu)
      (fun w ↦ congrArg Neg.neg
        (laplaceBeltrami_ofEuclidean (x := w) ((hu.of_le (by simp)).contMDiffAt))) x]

end IntrinsicFlatTorus

/-! ### 4. Non-Vacuity Witnesses on `UnitAddTorus (Fin 1)` -/

section Witnesses

open scoped FlatTorus

/-- Non-vacuity witness: `torusGreenKernelGrad 1 0 = 0` by oddness. -/
theorem torusGreenKernelGrad_one_zero : torusGreenKernelGrad 1 0 = 0 := by
  have h := torusGreenKernelGrad_neg (0 : UnitAddTorus (Fin 1))
  rw [neg_zero] at h
  exact (smul_eq_zero.1 (show (2 : ℝ) • torusGreenKernelGrad 1 0 = 0 by
    rw [two_smul]; exact add_eq_zero_iff_eq_neg.2 h)).resolve_left two_ne_zero

/-- Non-vacuity witness: `∫ z, torusGreenKernel 1 z = 0`. -/
theorem integral_torusGreenKernel_one :
    ∫ z : UnitAddTorus (Fin 1), torusGreenKernel 1 z = 0 :=
  integral_torusGreenKernel 1

/-- Non-vacuity witness for the Green representation formula on `UnitAddTorus (Fin 1)`:
for `u(z) = (mFourier (Pi.single 0 1) z).re` (`cos(2π z)`),
`∫ y, torusGreenKernel 1 (0 - y) * (-laplaceBeltrami _ u y) = 1 ≠ 0`. -/
theorem integral_torusGreenKernel_cos_witness :
    let u : UnitAddTorus (Fin 1) → ℝ :=
      fun z ↦ (UnitAddTorus.mFourier (Pi.single (0 : Fin 1) (1 : ℤ)) z).re
    ∫ y : UnitAddTorus (Fin 1),
        torusGreenKernel 1 (0 - y) *
          (-TauCeti.Manifold.laplaceBeltrami
            (ModelWithCorners.pi fun _ : Fin 1 ↦ 𝓘(ℝ)) u y) = 1 := by
  intro u
  let k₀ : Fin 1 → ℤ := Pi.single (0 : Fin 1) (1 : ℤ)
  have hu_comp : ∀ x : EuclideanSpace ℝ (Fin 1),
      u (ofEuclidean 1 x) = Real.cos (2 * π * x.ofLp 0) := fun x ↦ by
    have hprod : ∏ i : Fin 1, AddCircle.fourier (k₀ i) (ofEuclidean 1 x i) =
        AddCircle.fourier (1 : ℤ) (ofEuclidean 1 x 0) := by
      rw [Finset.prod_eq_single (0 : Fin 1)]
      · simp [k₀]
      · intro i _ hi; exact (hi (Subsingleton.elim i 0)).elim
      · simp
    change (∏ i : Fin 1, AddCircle.fourier (k₀ i) (ofEuclidean 1 x i)).re = _
    rw [hprod]
    simp only [ofEuclidean_apply, AddCircle.fourier_coe_apply, Int.cast_one]
    rw [show (2 * ↑π * Complex.I * 1 * ↑(x.ofLp 0) / ↑(1 : ℝ) : ℂ) =
        ↑(2 * π * x.ofLp 0) * Complex.I by push_cast; ring,
      Complex.exp_mul_I, Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin, Complex.ofReal_re, Complex.ofReal_im]
    ring
  let L : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (0 : Fin 1)).comp
      (EuclideanSpace.equiv (Fin 1) ℝ).toContinuousLinearMap
  have hfun : u ∘ ofEuclidean 1 =
      fun x : EuclideanSpace ℝ (Fin 1) ↦ Real.cos (2 * π * L x) := funext hu_comp
  have hu_smooth : ContMDiff (ModelWithCorners.pi fun _ : Fin 1 ↦ 𝓘(ℝ)) 𝓘(ℝ) ∞ u := by
    rw [contMDiff_iff_contDiff_comp_ofEuclidean, hfun]
    exact Real.contDiff_cos.comp (contDiff_const.mul L.contDiff)
  have hint_zero : ∫ y : UnitAddTorus (Fin 1), u y = 0 := by
    let half : UnitAddTorus (Fin 1) := ofEuclidean 1 (toLp 2 fun _ ↦ (1 / 2 : ℝ))
    have hshift : ∀ y : UnitAddTorus (Fin 1), u (y + half) = -u y := fun y ↦ by
      obtain ⟨x, rfl⟩ := surjective_ofEuclidean 1 y
      rw [← ofEuclidean_add, hu_comp, hu_comp]
      change Real.cos (2 * π * (x.ofLp 0 + (1 / 2 : ℝ))) = -Real.cos (2 * π * x.ofLp 0)
      rw [show 2 * π * (x.ofLp 0 + (1 / 2 : ℝ)) = 2 * π * x.ofLp 0 + π by ring, Real.cos_add_pi]
    have hadd := integral_add_right_eq_self (μ := volume) u half
    simp_rw [hshift, integral_neg] at hadd
    linarith
  have hu0 : u 0 = 1 := by
    rw [← ofEuclidean_zero (n := 1), hu_comp 0]
    simp
  rw [← sub_integral_eq_integral_torusGreenKernel_laplaceBeltrami hu_smooth 0, hu0, hint_zero,
    sub_zero]

/-- Non-vacuity witness: `torusGreenKernel 1 ≠ 0` as a function on `UnitAddTorus (Fin 1)`. -/
theorem torusGreenKernel_one_ne_zero : torusGreenKernel 1 ≠ 0 := by
  intro hzero
  have hw := integral_torusGreenKernel_cos_witness
  simp only [hzero, Pi.zero_apply, zero_mul, integral_zero] at hw
  exact zero_ne_one hw

end Witnesses

end UnitAddTorus

end

/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.IntegralOperator.RegularKernel

import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Forward, Adjoint, and Iterated Kernel Calculus and Harris Positivity

Develops the pointwise forward and adjoint integral operators `MeasureTheory.kernelOp` and
`MeasureTheory.kernelAdjointOp`, the iterated-kernel calculus for bounded nonnegative measurable
kernels on finite-measure spaces (measurability, uniform bounds, monotonicity, Fubini duality,
operator-power representations, Chapman–Kolmogorov composition, and reversal symmetry), and
Harris's uniform iterated positivity predicate `MeasureTheory.IsHarrisKernel`.

## Main declarations

- `MeasureTheory.kernelOp`, `MeasureTheory.kernelOp_def`, `MeasureTheory.kernelOp_apply`,
  `MeasureTheory.kernelAdjointOp`, `MeasureTheory.kernelAdjointOp_def`,
  `MeasureTheory.kernelAdjointOp_apply`, `MeasureTheory.kernelAdjointOp_eq_kernelOp_flip`,
  `MeasureTheory.kernelOp_zero`, `MeasureTheory.kernelAdjointOp_zero`,
  `MeasureTheory.kernelOp_const_mul`, `MeasureTheory.kernelAdjointOp_const_mul`,
  `MeasureTheory.kernelOp_add`, `MeasureTheory.kernelOp_sub`, `MeasureTheory.kernelOp_nonneg`,
  `MeasureTheory.kernelOp_mono`, `MeasureTheory.kernelAdjointOp_add`,
  `MeasureTheory.kernelAdjointOp_sub`, `MeasureTheory.kernelAdjointOp_nonneg`,
  `MeasureTheory.kernelAdjointOp_mono`.
- `MeasureTheory.measurable_iteratedKernel`, `MeasureTheory.iteratedKernel_nonneg`,
  `MeasureTheory.iteratedKernel_le`, `MeasureTheory.iteratedKernel_mono`,
  `MeasureTheory.integral_mul_kernelOp`, `MeasureTheory.kernelOp_iterate_succ`,
  `MeasureTheory.kernelOp_iterate_iteratedKernel`, `MeasureTheory.iteratedKernel_add`,
  `MeasureTheory.iteratedKernel_succ_right`, `MeasureTheory.iteratedKernel_flip`,
  `MeasureTheory.kernelAdjointOp_iterate_succ`.
- `MeasureTheory.IsHarrisKernel`, `MeasureTheory.isHarrisKernel_iff`,
  `MeasureTheory.IsHarrisKernel.measurable`, `MeasureTheory.IsHarrisKernel.nonneg`,
  `MeasureTheory.IsHarrisKernel.bdd`, `MeasureTheory.IsHarrisKernel.exists_pos_iteratedKernel`,
  `MeasureTheory.IsHarrisKernel.flip`, `MeasureTheory.IsHarrisKernel.mono`,
  `MeasureTheory.isHarrisKernel_of_pos_bdd`.

## References

* Michel Dekking, Karoly Simon, Balazs Szekely, Nora Szekeres, *The interior of randomly
  perturbed self-similar sets on the line*, arXiv:2305.00246 (2023) (source licensed under CC BY
  4.0).
-/

public section

noncomputable section

open Function

namespace MeasureTheory

/-! ### Section 1: Forward and adjoint kernel operators -/

section KernelOps

variable {T : Type*} [MeasurableSpace T]

/-- Forward integral operator `(kernelOp μ m h) x = ∫ y, m x y * h y ∂μ`. -/
def kernelOp (μ : Measure T) (m : T → T → ℝ) (h : T → ℝ) (x : T) : ℝ := ∫ y, m x y * h y ∂μ

/-- Definitional unfolding of `MeasureTheory.kernelOp`. -/
theorem kernelOp_def (μ : Measure T) (m : T → T → ℝ) (h : T → ℝ) :
    kernelOp μ m h = fun x ↦ ∫ y, m x y * h y ∂μ := by rfl

@[simp, grind =]
theorem kernelOp_apply (μ : Measure T) (m : T → T → ℝ) (h : T → ℝ) (x : T) :
    kernelOp μ m h x = ∫ y, m x y * h y ∂μ := by rfl

/-- Adjoint integral operator `(kernelAdjointOp μ m h) y = ∫ x, h x * m x y ∂μ`. -/
def kernelAdjointOp (μ : Measure T) (m : T → T → ℝ) (h : T → ℝ) (y : T) : ℝ := ∫ x, h x * m x y ∂μ

/-- Definitional unfolding of `MeasureTheory.kernelAdjointOp`. -/
theorem kernelAdjointOp_def (μ : Measure T) (m : T → T → ℝ) (h : T → ℝ) :
    kernelAdjointOp μ m h = fun y ↦ ∫ x, h x * m x y ∂μ := by rfl

@[simp, grind =]
theorem kernelAdjointOp_apply (μ : Measure T) (m : T → T → ℝ) (h : T → ℝ) (y : T) :
    kernelAdjointOp μ m h y = ∫ x, h x * m x y ∂μ := by rfl

/-- `kernelAdjointOp μ m` coincides with `kernelOp μ (flip m)`. -/
theorem kernelAdjointOp_eq_kernelOp_flip (μ : Measure T) (m : T → T → ℝ) (h : T → ℝ) :
    kernelAdjointOp μ m h = kernelOp μ (flip m) h := by
  ext y; simp only [kernelAdjointOp_apply, kernelOp_apply, flip, mul_comm]

@[simp, grind =]
theorem kernelOp_zero (μ : Measure T) (m : T → T → ℝ) :
    kernelOp μ m (fun _ ↦ 0) = fun _ ↦ 0 := by ext x; simp

@[simp, grind =]
theorem kernelAdjointOp_zero (μ : Measure T) (m : T → T → ℝ) :
    kernelAdjointOp μ m (fun _ ↦ 0) = fun _ ↦ 0 := by ext y; simp

/-- Homogeneity of `kernelOp` under scalar multiplication. -/
theorem kernelOp_const_mul (μ : Measure T) (m : T → T → ℝ) (c : ℝ) (h : T → ℝ) (x : T) :
    kernelOp μ m (fun y ↦ c * h y) x = c * kernelOp μ m h x := by
  simp only [kernelOp_apply]; rw [← integral_const_mul]; congr 1; ext y; ring

/-- Homogeneity of `kernelAdjointOp` under scalar multiplication. -/
theorem kernelAdjointOp_const_mul (μ : Measure T) (m : T → T → ℝ) (c : ℝ) (h : T → ℝ) (y : T) :
    kernelAdjointOp μ m (fun x ↦ c * h x) y = c * kernelAdjointOp μ m h y := by
  simp only [kernelAdjointOp_eq_kernelOp_flip]; exact kernelOp_const_mul μ (flip m) c h y

section ImplicitOps
variable {μ : Measure T} {m : T → T → ℝ} {h h₁ h₂ : T → ℝ} {x y : T}

/-- Additivity of `kernelOp` at `x` under slice integrability. -/
theorem kernelOp_add (h1 : Integrable (fun y ↦ m x y * h₁ y) μ)
    (h2 : Integrable (fun y ↦ m x y * h₂ y) μ) :
    kernelOp μ m (fun y ↦ h₁ y + h₂ y) x = kernelOp μ m h₁ x + kernelOp μ m h₂ x := by
  simp only [kernelOp_apply, mul_add]; exact integral_add h1 h2

/-- Subtractivity of `kernelOp` at `x` under slice integrability. -/
theorem kernelOp_sub (h1 : Integrable (fun y ↦ m x y * h₁ y) μ)
    (h2 : Integrable (fun y ↦ m x y * h₂ y) μ) :
    kernelOp μ m (fun y ↦ h₁ y - h₂ y) x = kernelOp μ m h₁ x - kernelOp μ m h₂ x := by
  simp only [kernelOp_apply, mul_sub]; exact integral_sub h1 h2

/-- Nonnegativity preservation for `kernelOp`. -/
theorem kernelOp_nonneg (hm : ∀ y, 0 ≤ m x y) (hh : ∀ y, 0 ≤ h y) : 0 ≤ kernelOp μ m h x :=
  integral_nonneg fun y ↦ mul_nonneg (hm y) (hh y)

/-- Monotonicity of `kernelOp` for nonnegative kernels. -/
theorem kernelOp_mono (hm : ∀ y, 0 ≤ m x y) (h1 : Integrable (fun y ↦ m x y * h₁ y) μ)
    (h2 : Integrable (fun y ↦ m x y * h₂ y) μ) (hle : ∀ y, h₁ y ≤ h₂ y) :
    kernelOp μ m h₁ x ≤ kernelOp μ m h₂ x :=
  integral_mono h1 h2 fun y ↦ mul_le_mul_of_nonneg_left (hle y) (hm y)

/-- Additivity of `kernelAdjointOp` at `y` under slice integrability. -/
theorem kernelAdjointOp_add (h1 : Integrable (fun x ↦ h₁ x * m x y) μ)
    (h2 : Integrable (fun x ↦ h₂ x * m x y) μ) :
    kernelAdjointOp μ m (fun x ↦ h₁ x + h₂ x) y =
      kernelAdjointOp μ m h₁ y + kernelAdjointOp μ m h₂ y := by
  simp only [kernelAdjointOp_apply, add_mul]; exact integral_add h1 h2

/-- Subtractivity of `kernelAdjointOp` at `y` under slice integrability. -/
theorem kernelAdjointOp_sub (h1 : Integrable (fun x ↦ h₁ x * m x y) μ)
    (h2 : Integrable (fun x ↦ h₂ x * m x y) μ) :
    kernelAdjointOp μ m (fun x ↦ h₁ x - h₂ x) y =
      kernelAdjointOp μ m h₁ y - kernelAdjointOp μ m h₂ y := by
  simp only [kernelAdjointOp_apply, sub_mul]; exact integral_sub h1 h2

/-- Nonnegativity preservation for `kernelAdjointOp`. -/
theorem kernelAdjointOp_nonneg (hm : ∀ x, 0 ≤ m x y) (hh : ∀ x, 0 ≤ h x) :
    0 ≤ kernelAdjointOp μ m h y := integral_nonneg fun x ↦ mul_nonneg (hh x) (hm x)

/-- Monotonicity of `kernelAdjointOp` for nonnegative kernels. -/
theorem kernelAdjointOp_mono (hm : ∀ x, 0 ≤ m x y) (h1 : Integrable (fun x ↦ h₁ x * m x y) μ)
    (h2 : Integrable (fun x ↦ h₂ x * m x y) μ) (hle : ∀ x, h₁ x ≤ h₂ x) :
    kernelAdjointOp μ m h₁ y ≤ kernelAdjointOp μ m h₂ y :=
  integral_mono h1 h2 fun x ↦ mul_le_mul_of_nonneg_right (hle x) (hm x)

end ImplicitOps
end KernelOps

/-! ### Section 2: Iterated kernel calculus and Fubini duality -/

section IteratedCalculus

variable {T : Type*} [MeasurableSpace T] {μ : Measure T}

private theorem int_of_abs [IsFiniteMeasure μ] {f : T → ℝ} (hf : Measurable f) {B : ℝ}
    (hB : ∀ x, |f x| ≤ B) : Integrable f μ :=
  Integrable.of_bound hf.aestronglyMeasurable B (.of_forall hB)

private theorem int_of_nonneg [IsFiniteMeasure μ] {f : T → ℝ} (hf : Measurable f)
    (hnn : ∀ x, 0 ≤ f x) {B : ℝ} (hB : ∀ x, f x ≤ B) : Integrable f μ :=
  int_of_abs hf fun x ↦ by rw [abs_of_nonneg (hnn x)]; exact hB x

private theorem int_bdd_mul {K h : T → ℝ} (hK : Measurable K) {B : ℝ}
    (hB : ∀ y, |K y| ≤ B) (hh : Integrable h μ) : Integrable (fun y ↦ K y * h y) μ :=
  (hh.norm.const_mul (max B 0)).mono' (hK.aestronglyMeasurable.mul hh.aestronglyMeasurable)
    (.of_forall fun y ↦ by
      rw [norm_mul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right ((hB y).trans (le_max_left _ _)) (norm_nonneg _))

private theorem int_slice_mul {m : T → T → ℝ} (hm_m : Measurable (uncurry m))
    (hm_nn : ∀ x y, 0 ≤ m x y) {M : ℝ} (hM : ∀ x y, m x y ≤ M) {h : T → ℝ} (hh : Integrable h μ)
    (x : T) : Integrable (fun y ↦ m x y * h y) μ :=
  int_bdd_mul (hm_m.comp measurable_prodMk_left)
    (fun y ↦ by rw [abs_of_nonneg (hm_nn x y)]; exact hM x y) hh

/-- Joint measurability of `iteratedKernel μ m n` on a finite-measure space. -/
theorem measurable_iteratedKernel [IsFiniteMeasure μ] {m : T → T → ℝ}
    (hm_meas : Measurable (uncurry m)) (n : ℕ) : Measurable (uncurry (iteratedKernel μ m n)) := by
  induction n with
  | zero => exact hm_meas
  | succ n ih =>
    exact ((hm_meas.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).mul
      (ih.comp (measurable_snd.prodMk
        (measurable_snd.comp measurable_fst)))).stronglyMeasurable.integral_prod_right'.measurable

/-- Pointwise nonnegativity of `iteratedKernel μ m n` for nonnegative kernels. -/
theorem iteratedKernel_nonneg (μ : Measure T) {m : T → T → ℝ}
    (hm_nonneg : ∀ x y, 0 ≤ m x y) (n : ℕ) (x y : T) : 0 ≤ iteratedKernel μ m n x y := by
  induction n generalizing x y with
  | zero => exact hm_nonneg x y
  | succ n ih => exact integral_nonneg fun τ ↦ mul_nonneg (hm_nonneg x τ) (ih τ y)

/-- Explicit uniform upper bound `iteratedKernel μ m n x y ≤ M * (M * μ.real Set.univ) ^ n`. -/
theorem iteratedKernel_le [IsFiniteMeasure μ] {m : T → T → ℝ}
    (hm_meas : Measurable (uncurry m)) (hm_nonneg : ∀ x y, 0 ≤ m x y)
    {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ x y, m x y ≤ M) (n : ℕ) (x y : T) :
    iteratedKernel μ m n x y ≤ M * (M * μ.real Set.univ) ^ n := by
  induction n generalizing x y with
  | zero => simpa using hM x y
  | succ n ih =>
    have hKn := int_of_nonneg (μ := μ) ((measurable_iteratedKernel hm_meas n).comp
      measurable_prodMk_right) (fun τ ↦ iteratedKernel_nonneg μ hm_nonneg n τ y) (fun τ ↦ ih τ y)
    have hle := integral_mono (int_slice_mul hm_meas hm_nonneg hM hKn x) (integrable_const _)
      fun τ ↦ mul_le_mul (hM x τ) (ih τ y) (iteratedKernel_nonneg μ hm_nonneg n τ y) hM0
    simpa [iteratedKernel_succ, integral_const, smul_eq_mul, pow_succ] using
      hle.trans_eq (by rw [integral_const, smul_eq_mul]; ring)

private theorem int_iterated_right [IsFiniteMeasure μ] {m : T → T → ℝ}
    (hm_m : Measurable (uncurry m)) (hm_nn : ∀ x y, 0 ≤ m x y)
    {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ x y, m x y ≤ M) (n : ℕ) (y : T) :
    Integrable (fun τ ↦ iteratedKernel μ m n τ y) μ :=
  int_of_nonneg ((measurable_iteratedKernel hm_m n).comp measurable_prodMk_right)
    (fun τ ↦ iteratedKernel_nonneg μ hm_nn n τ y)
    (fun τ ↦ iteratedKernel_le hm_m hm_nn hM0 hM n τ y)

/-- Monotonicity of `iteratedKernel` for bounded nonnegative measurable kernels. -/
theorem iteratedKernel_mono [IsFiniteMeasure μ] {m₁ m₂ : T → T → ℝ}
    (hm₁_meas : Measurable (uncurry m₁)) (hm₁_nonneg : ∀ x y, 0 ≤ m₁ x y)
    (hm₂_meas : Measurable (uncurry m₂)) (hm₂_bdd : ∃ M₂, ∀ x y, m₂ x y ≤ M₂)
    (hle : ∀ x y, m₁ x y ≤ m₂ x y) (n : ℕ) (x y : T) :
    iteratedKernel μ m₁ n x y ≤ iteratedKernel μ m₂ n x y := by
  obtain ⟨M₂, hM₂⟩ := hm₂_bdd; let M : ℝ := max M₂ 0; have hM0 : 0 ≤ M := le_max_right _ _
  have hm₂_nn : ∀ a b, 0 ≤ m₂ a b := fun a b ↦ (hm₁_nonneg a b).trans (hle a b)
  have hM₂' : ∀ a b, m₂ a b ≤ M := fun a b ↦ (hM₂ a b).trans (le_max_left _ _)
  have hM₁' : ∀ a b, m₁ a b ≤ M := fun a b ↦ (hle a b).trans (hM₂' a b)
  induction n generalizing x y with
  | zero => exact hle x y
  | succ n ih =>
    have h1 := int_iterated_right (μ := μ) hm₁_meas hm₁_nonneg hM0 hM₁' n y
    have h2 := int_iterated_right (μ := μ) hm₂_meas hm₂_nn hM0 hM₂' n y
    exact integral_mono (int_slice_mul hm₁_meas hm₁_nonneg hM₁' h1 x)
      (int_slice_mul hm₂_meas hm₂_nn hM₂' h2 x) fun τ ↦
        mul_le_mul (hle x τ) (ih τ y) (iteratedKernel_nonneg μ hm₁_nonneg n τ y) (hm₂_nn x τ)

/-- Fubini duality `∫ x, h₁ x * kernelOp μ m h₂ x ∂μ = ∫ y, kernelAdjointOp μ m h₁ y * h₂ y ∂μ`
when `h₁` is bounded measurable and `h₂` is integrable. -/
theorem integral_mul_kernelOp [IsFiniteMeasure μ] {m : T → T → ℝ}
    (hm_meas : Measurable (uncurry m)) (hm_nonneg : ∀ x y, 0 ≤ m x y)
    (hm_bdd : ∃ M, ∀ x y, m x y ≤ M) {h₁ h₂ : T → ℝ}
    (hh₁_meas : Measurable h₁) (hh₁_bdd : ∃ B, ∀ x, |h₁ x| ≤ B) (hh₂ : Integrable h₂ μ) :
    ∫ x, h₁ x * kernelOp μ m h₂ x ∂μ = ∫ y, kernelAdjointOp μ m h₁ y * h₂ y ∂μ := by
  obtain ⟨M₀, hM₀⟩ := hm_bdd; obtain ⟨B₀, hB₀⟩ := hh₁_bdd
  have hF_int : Integrable (uncurry fun x y ↦ h₁ x * (m x y * h₂ y)) (μ.prod μ) := by
    refine ((integrable_const (max B₀ 0 * max M₀ 0)).mul_prod hh₂.norm).mono'
      (((hh₁_meas.comp measurable_fst).aestronglyMeasurable).mul
        (hm_meas.aestronglyMeasurable.mul hh₂.aestronglyMeasurable.comp_snd))
      (.of_forall fun ⟨x, y⟩ ↦ ?_)
    rw [uncurry, norm_mul, norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (hm_nonneg x y),
      ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul ((hB₀ x).trans (le_max_left _ _))
      ((hM₀ x y).trans (le_max_left _ _)) (hm_nonneg x y) (le_max_right _ _)) (norm_nonneg _)
  calc ∫ x, h₁ x * kernelOp μ m h₂ x ∂μ
      = ∫ x, ∫ y, h₁ x * (m x y * h₂ y) ∂μ ∂μ := by simp_rw [kernelOp_apply, integral_const_mul]
    _ = ∫ y, ∫ x, h₁ x * (m x y * h₂ y) ∂μ ∂μ := integral_integral_swap hF_int
    _ = ∫ y, kernelAdjointOp μ m h₁ y * h₂ y ∂μ := by
        simp_rw [← mul_assoc, kernelAdjointOp_apply, integral_mul_const]

/-- Power identity `((kernelOp μ m)^[n + 1] h) x = ∫ y, iteratedKernel μ m n x y * h y ∂μ`
for every integrable `h` on a finite-measure space. -/
theorem kernelOp_iterate_succ [IsFiniteMeasure μ] {m : T → T → ℝ}
    (hm_meas : Measurable (uncurry m)) (hm_nonneg : ∀ x y, 0 ≤ m x y)
    (hm_bdd : ∃ M, ∀ x y, m x y ≤ M) {h : T → ℝ} (hh : Integrable h μ) (n : ℕ) (x : T) :
    ((kernelOp μ m)^[n + 1] h) x = ∫ y, iteratedKernel μ m n x y * h y ∂μ := by
  obtain ⟨M₀, hM₀⟩ := hm_bdd; let M : ℝ := max M₀ 0; have hM0 : 0 ≤ M := le_max_right _ _
  have hM : ∀ a b, m a b ≤ M := fun a b ↦ (hM₀ a b).trans (le_max_left _ _)
  induction n generalizing x with
  | zero => simp [kernelOp_apply, iteratedKernel_zero]
  | succ n ih =>
    rw [Function.iterate_succ_apply', kernelOp_apply]; simp_rw [ih]
    exact integral_mul_kernelOp (measurable_iteratedKernel hm_meas n)
      (iteratedKernel_nonneg μ hm_nonneg n) ⟨_, iteratedKernel_le hm_meas hm_nonneg hM0 hM n⟩
      (hm_meas.comp measurable_prodMk_left)
      ⟨M, fun τ ↦ by rw [abs_of_nonneg (hm_nonneg x τ)]; exact hM x τ⟩ hh

/-- Iterating `kernelOp μ m` `r` times on a vertical slice `z ↦ iteratedKernel μ m j z y` shifts
the iteration index to `r + j`. -/
theorem kernelOp_iterate_iteratedKernel {m : T → T → ℝ} (r j : ℕ) (x y : T) :
    ((kernelOp μ m)^[r] (fun z ↦ iteratedKernel μ m j z y)) x = iteratedKernel μ m (r + j) x y := by
  induction r generalizing x with
  | zero => simp
  | succ r ih =>
    rw [Function.iterate_succ_apply', kernelOp_apply, show r + 1 + j = (r + j) + 1 by omega]
    simp_rw [ih]; rfl

/-- Chapman–Kolmogorov composition identity for iterated kernels of a bounded nonnegative
measurable kernel on a finite-measure space. -/
theorem iteratedKernel_add [IsFiniteMeasure μ] {m : T → T → ℝ}
    (hm_meas : Measurable (uncurry m)) (hm_nonneg : ∀ x y, 0 ≤ m x y)
    (hm_bdd : ∃ M, ∀ x y, m x y ≤ M) (i j : ℕ) (x y : T) :
    iteratedKernel μ m (i + j + 1) x y =
      ∫ τ, iteratedKernel μ m i x τ * iteratedKernel μ m j τ y ∂μ := by
  obtain ⟨M₀, hM₀⟩ := hm_bdd
  have hI := int_iterated_right (μ := μ) hm_meas hm_nonneg (le_max_right M₀ 0)
    (fun a b ↦ (hM₀ a b).trans (le_max_left _ _)) j y
  rw [show i + j + 1 = (i + 1) + j by omega, ← kernelOp_iterate_iteratedKernel (i + 1) j x y,
    kernelOp_iterate_succ hm_meas hm_nonneg ⟨M₀, hM₀⟩ hI i x]

/-- Right-recursion identity `iteratedKernel μ m (n + 1) x y = ∫ τ, K_n x τ * m τ y ∂μ`. -/
theorem iteratedKernel_succ_right [IsFiniteMeasure μ] {m : T → T → ℝ}
    (hm_meas : Measurable (uncurry m)) (hm_nonneg : ∀ x y, 0 ≤ m x y)
    (hm_bdd : ∃ M, ∀ x y, m x y ≤ M) (n : ℕ) (x y : T) :
    iteratedKernel μ m (n + 1) x y = ∫ τ, iteratedKernel μ m n x τ * m τ y ∂μ := by
  simpa only [add_zero, iteratedKernel_zero] using
    iteratedKernel_add hm_meas hm_nonneg hm_bdd n 0 x y

/-- Reversal symmetry of `iteratedKernel` under `flip m`. -/
theorem iteratedKernel_flip [IsFiniteMeasure μ] {m : T → T → ℝ}
    (hm_meas : Measurable (uncurry m)) (hm_nonneg : ∀ x y, 0 ≤ m x y)
    (hm_bdd : ∃ M, ∀ x y, m x y ≤ M) (n : ℕ) (y x : T) :
    iteratedKernel μ (flip m) n y x = iteratedKernel μ m n x y := by
  induction n generalizing x y with
  | zero => rfl
  | succ n ih =>
    rw [iteratedKernel_succ, iteratedKernel_succ_right hm_meas hm_nonneg hm_bdd]
    congr 1; ext τ; rw [ih, flip, mul_comm]

/-- Adjoint power identity
`((kernelAdjointOp μ m)^[n + 1] h) y = ∫ x, h x * iteratedKernel μ m n x y ∂μ`. -/
theorem kernelAdjointOp_iterate_succ [IsFiniteMeasure μ] {m : T → T → ℝ}
    (hm_meas : Measurable (uncurry m)) (hm_nonneg : ∀ x y, 0 ≤ m x y)
    (hm_bdd : ∃ M, ∀ x y, m x y ≤ M) {h : T → ℝ} (hh : Integrable h μ) (n : ℕ) (y : T) :
    ((kernelAdjointOp μ m)^[n + 1] h) y = ∫ x, h x * iteratedKernel μ m n x y ∂μ := by
  have heq : kernelAdjointOp μ m = kernelOp μ (flip m) :=
    funext fun f ↦ kernelAdjointOp_eq_kernelOp_flip μ m f
  rw [heq, kernelOp_iterate_succ (m := flip m) (hm_meas.comp measurable_swap)
    (fun a b ↦ hm_nonneg b a) (hm_bdd.imp fun M hM a b ↦ hM b a) hh]
  congr 1; ext x; rw [iteratedKernel_flip hm_meas hm_nonneg hm_bdd, mul_comm]

end IteratedCalculus

/-! ### Section 3: Harris's positivity predicate -/

section HarrisPredicate

variable {T : Type*} [MeasurableSpace T] {μ : Measure T}

/-- A kernel `m : T → T → ℝ` satisfies **Harris's positivity condition** (`IsHarrisKernel μ m`)
if it is jointly measurable, nonnegative, uniformly bounded above, and some iterate
`iteratedKernel μ m k₀` is uniformly bounded above and below by positive constants. -/
def IsHarrisKernel (μ : Measure T) (m : T → T → ℝ) : Prop :=
  Measurable (uncurry m) ∧ (∀ x y, 0 ≤ m x y) ∧ (∃ M, ∀ x y, m x y ≤ M) ∧
    (∃ (k₀ : ℕ) (aMin aMax : ℝ), 0 < aMin ∧
      ∀ x y, aMin ≤ iteratedKernel μ m k₀ x y ∧ iteratedKernel μ m k₀ x y ≤ aMax)

@[simp, grind =]
theorem isHarrisKernel_iff {m : T → T → ℝ} :
    IsHarrisKernel μ m ↔
      Measurable (uncurry m) ∧ (∀ x y, 0 ≤ m x y) ∧ (∃ M, ∀ x y, m x y ≤ M) ∧
        (∃ (k₀ : ℕ) (aMin aMax : ℝ), 0 < aMin ∧
          ∀ x y, aMin ≤ iteratedKernel μ m k₀ x y ∧ iteratedKernel μ m k₀ x y ≤ aMax) := by rfl

/-- Projection extracting joint measurability from `IsHarrisKernel`. -/
theorem IsHarrisKernel.measurable {m : T → T → ℝ} (hm : IsHarrisKernel μ m) :
    Measurable (uncurry m) := hm.1

/-- Projection extracting pointwise nonnegativity from `IsHarrisKernel`. -/
theorem IsHarrisKernel.nonneg {m : T → T → ℝ} (hm : IsHarrisKernel μ m) :
    ∀ x y, 0 ≤ m x y := hm.2.1

/-- Projection extracting uniform boundedness from `IsHarrisKernel`. -/
theorem IsHarrisKernel.bdd {m : T → T → ℝ} (hm : IsHarrisKernel μ m) :
    ∃ M, ∀ x y, m x y ≤ M := hm.2.2.1

/-- Projection extracting the uniformly positive bounded iterate from `IsHarrisKernel`. -/
theorem IsHarrisKernel.exists_pos_iteratedKernel {m : T → T → ℝ} (hm : IsHarrisKernel μ m) :
    ∃ (k₀ : ℕ) (aMin aMax : ℝ), 0 < aMin ∧
      ∀ x y, aMin ≤ iteratedKernel μ m k₀ x y ∧ iteratedKernel μ m k₀ x y ≤ aMax := hm.2.2.2

/-- A jointly measurable kernel bounded below by `aMin > 0` and above by `aMax` is a Harris kernel
(with `k₀ = 0`). -/
theorem isHarrisKernel_of_pos_bdd {m : T → T → ℝ} (hm_meas : Measurable (uncurry m))
    {aMin aMax : ℝ} (haMin : 0 < aMin) (hbounds : ∀ x y, aMin ≤ m x y ∧ m x y ≤ aMax) :
    IsHarrisKernel μ m :=
  ⟨hm_meas, fun x y ↦ haMin.le.trans (hbounds x y).1, ⟨aMax, fun x y ↦ (hbounds x y).2⟩,
    0, aMin, aMax, haMin, hbounds⟩

/-- Reversal symmetry: if `m` is a Harris kernel on a finite-measure space, so is `flip m`. -/
theorem IsHarrisKernel.flip [IsFiniteMeasure μ] {m : T → T → ℝ} (hm : IsHarrisKernel μ m) :
    IsHarrisKernel μ (flip m) := by
  obtain ⟨hmeas, hnn, hbdd, k₀, aMin, aMax, haMin, hpos⟩ := hm
  exact ⟨hmeas.comp measurable_swap, fun x y ↦ hnn y x, hbdd.imp fun M hM x y ↦ hM y x,
    k₀, aMin, aMax, haMin, fun x y ↦ by rw [iteratedKernel_flip hmeas hnn hbdd]; exact hpos y x⟩

/-- Dominance permanence: any bounded measurable kernel `m₂ ≥ m₁` above a Harris kernel `m₁` on a
finite-measure space is also a Harris kernel. -/
theorem IsHarrisKernel.mono [IsFiniteMeasure μ] {m₁ m₂ : T → T → ℝ} (hm₁ : IsHarrisKernel μ m₁)
    (hm₂_meas : Measurable (uncurry m₂)) (hm₂_bdd : ∃ M₂, ∀ x y, m₂ x y ≤ M₂)
    (hle : ∀ x y, m₁ x y ≤ m₂ x y) : IsHarrisKernel μ m₂ := by
  obtain ⟨h1_meas, h1_nn, _, k₀, aMin, _, haMin, h1_pos⟩ := hm₁; obtain ⟨M₂, hM₂⟩ := hm₂_bdd
  have h2_nn : ∀ x y, 0 ≤ m₂ x y := fun x y ↦ (h1_nn x y).trans (hle x y)
  exact ⟨hm₂_meas, h2_nn, ⟨M₂, hM₂⟩, k₀, aMin, max M₂ 0 * (max M₂ 0 * μ.real Set.univ) ^ k₀, haMin,
    fun x y ↦ ⟨(h1_pos x y).1.trans
        (iteratedKernel_mono h1_meas h1_nn hm₂_meas ⟨M₂, hM₂⟩ hle k₀ x y),
      iteratedKernel_le hm₂_meas h2_nn (le_max_right _ _)
        (fun a b ↦ (hM₂ a b).trans (le_max_left _ _)) k₀ x y⟩⟩

end HarrisPredicate

end MeasureTheory

end

module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Topology.CompactOpen
public import Mathlib.Topology.UnitInterval
public import TauCeti.Analysis.Contour.Winding.Number.Basic
public import TauCeti.Topology.Circle.Degree

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Topology.Order.OrderClosed
import TauCeti.AlgebraicTopology.Sphere.SimplyConnected
import TauCeti.Analysis.Calculus.ContDiff.PiecewiseC1On
import TauCeti.Analysis.Calculus.ContDiff.PiecewiseC1On.AbsolutelyContinuous
import TauCeti.Analysis.Contour.Winding.Number.Degree
import TauCeti.Analysis.Contour.Winding.Number.Reparam

/-!
# Continuous Loop Winding Numbers and $\mathrm{GL}_k(\mathbb{C})$ Loop Homotopy

This module develops the topological winding-number API for continuous nowhere-vanishing scalar
loops on `UnitAddCircle` (`ℝ / ℤ`) together with homotopy classification of continuous scalar and
invertible matrix loops `C(UnitAddCircle, Matrix (Fin k) (Fin k) ℂ)`:

- **Continuous argument lift and winding number on `UnitAddCircle`**:
  `Toeplitz.unitCircleDirPath` and `Toeplitz.unitCircleWinding` assign an integer winding number to
  every nowhere-vanishing continuous function `φ : C(UnitAddCircle, ℂ)` via the degree of its
  unit-circle direction loop, uniquely characterized by continuous real argument lifts on `[0, 1]`
  (`Toeplitz.exists_argLift_unitCircle`, `Toeplitz.unitCircleWinding_eq_of_argLift`).
- **Algebraic, homotopy, contour-integral, and Laurent-quadratic formulas**:
  Additivity under pointwise multiplication and finite products, negation under inversion,
  conjugation, and argument reversal, invariance under nonzero scalar multiplication and free
  nowhere-vanishing homotopies (`Toeplitz.unitCircleWinding_eq_of_homotopy`), agreement with the
  analytic contour winding number (`Toeplitz.unitCircleWinding_eq_contour_windingNumber`), and the
  root-counting winding formula for quadratic Laurent polynomials on `|z| = R`
  (`Toeplitz.unitCircleWinding_laurentQuad`).
- **Scalar and $\mathrm{GL}_k(\mathbb{C})$ loop homotopy reduction**:
  Every nowhere-vanishing scalar loop `φ` is homotopic through nowhere-vanishing loops to the
  Fourier monomial `fourier (unitCircleWinding φ hφ)`
  (`Toeplitz.exists_homotopy_fourier_of_unitCircleWinding`), and every continuous invertible
  matrix loop `f : C(UnitAddCircle, Matrix (Fin k) (Fin k) ℂ)` (`0 < k`) is homotopic inside
  $\mathrm{GL}_k(\mathbb{C})$ to `diag(1, …, 1, fourier w)` where `w` is the winding number of
  `t ↦ (f t).det` (`Toeplitz.exists_gl_homotopy_diagonal_fourier`,
  `Toeplitz.exists_gl_homotopy_diagonal_det`).

## Main declarations

- `Toeplitz.unitCircleDirPath`, `Toeplitz.coe_unitCircleDirPath_apply`,
  `Toeplitz.unitCircleWinding`, `Toeplitz.unitCircleWinding_def`.
- `Toeplitz.exists_argLift_unitCircle`, `Toeplitz.unitCircleWinding_eq_of_argLift`,
  `Toeplitz.unitCircleWinding_congr`, `Toeplitz.unitCircleWinding_const`,
  `Toeplitz.unitCircleWinding_fourier`, `Toeplitz.unitCircleWinding_mul`,
  `Toeplitz.unitCircleWinding_prod`, `Toeplitz.unitCircleWinding_inv`,
  `Toeplitz.unitCircleWinding_conj`, `Toeplitz.unitCircleWinding_comp_neg`,
  `Toeplitz.unitCircleWinding_smul`.
- `Toeplitz.unitCircleWinding_eq_of_homotopy`,
  `Toeplitz.unitCircleWinding_eq_contour_windingNumber`,
  `Toeplitz.unitCircleWinding_mul_fourier_one_sub`, `Toeplitz.unitCircleWinding_laurentQuad`.
- `Toeplitz.exists_homotopy_fourier_of_unitCircleWinding`,
  `Toeplitz.exists_gl_homotopy_diagonal_fourier`, `Toeplitz.exists_gl_homotopy_diagonal_det`.

## References

* Habib Ammari, Silvio Barandun, Yannick De Bruijn, Ping Liu, Clemens Thalhammer, *Spectra and
  pseudo-spectra of tridiagonal $k$-Toeplitz matrices and the topological origin of the
  non-Hermitian skin effect*, arXiv:2401.12626 (2024) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Complex Metric Set
open scoped unitInterval Matrix InnerProductSpace

namespace Toeplitz

/-! ### 1. Continuous Argument Lift and Winding Number on `UnitAddCircle` -/

private lemma coe_one_unitAddCircle : ((1 : ℝ) : UnitAddCircle) = 0 :=
  AddCircle.coe_period (1 : ℝ)

private lemma exists_mem_Ico_zero_one (t : UnitAddCircle) :
    ∃ x ∈ Set.Ico (0 : ℝ) 1, (x : UnitAddCircle) = t := by
  obtain ⟨x, hx, rfl⟩ := by
    simpa only [Set.mem_image] using AddCircle.coe_image_Ico_eq (1 : ℝ) 0 ▸ Set.mem_univ t
  rw [zero_add] at hx
  exact ⟨x, hx, rfl⟩

private lemma div_norm_mem_circle {z : ℂ} (hz : z ≠ 0) :
    z / (‖z‖ : ℂ) ∈ Metric.sphere (0 : ℂ) 1 := by
  rw [mem_sphere_zero_iff_norm, norm_div, Complex.norm_real,
    Real.norm_of_nonneg (norm_nonneg z), div_self (norm_ne_zero_iff.mpr hz)]

private lemma div_norm_eq_exp_arg_mul_I {z : ℂ} (hz : z ≠ 0) :
    z / (‖z‖ : ℂ) = Complex.exp ((Complex.arg z : ℂ) * Complex.I) := by
  rw [div_eq_iff (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)), mul_comm,
    Complex.norm_mul_exp_arg_mul_I]

/-- The unit-circle direction loop `t ↦ φ t / ‖φ t‖` (`t ∈ [0, 1]`) associated with a
nowhere-vanishing continuous function `φ : C(UnitAddCircle, ℂ)`. -/
def unitCircleDirPath (φ : C(UnitAddCircle, ℂ)) (hφ : ∀ t, φ t ≠ 0) :
    Path (Circle.exp (Complex.arg (φ 0))) (Circle.exp (Complex.arg (φ 0))) where
  toFun t := ⟨φ ((t : ℝ) : UnitAddCircle) / (‖φ ((t : ℝ) : UnitAddCircle)‖ : ℂ),
    div_norm_mem_circle (hφ ((t : ℝ) : UnitAddCircle))⟩
  continuous_toFun := by
    have hcont : Continuous (fun t : I ↦ φ ((t : ℝ) : UnitAddCircle)) :=
      φ.continuous.comp ((AddCircle.continuous_mk' 1).comp continuous_subtypeVal)
    exact Continuous.subtype_mk
      (hcont.div (Complex.continuous_ofReal.comp hcont.norm) fun t ↦
        Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (hφ ((t : ℝ) : UnitAddCircle)))) _
  source' := Circle.ext (by simp [div_norm_eq_exp_arg_mul_I (hφ 0)])
  target' := Circle.ext (by simp [coe_one_unitAddCircle, div_norm_eq_exp_arg_mul_I (hφ 0)])

@[simp]
theorem coe_unitCircleDirPath_apply (φ : C(UnitAddCircle, ℂ)) (hφ : ∀ t, φ t ≠ 0) (t : I) :
    ((unitCircleDirPath φ hφ t : Circle) : ℂ) =
      φ ((t : ℝ) : UnitAddCircle) / (‖φ ((t : ℝ) : UnitAddCircle)‖ : ℂ) := by
  rfl

/-- The integer **winding number** of a nowhere-vanishing continuous function
`φ : C(UnitAddCircle, ℂ)`, defined as the topological degree of its normalized direction loop
`unitCircleDirPath φ hφ` on the unit circle. -/
def unitCircleWinding (φ : C(UnitAddCircle, ℂ)) (hφ : ∀ t, φ t ≠ 0) : ℤ :=
  Circle.degree (unitCircleDirPath φ hφ)

/-- Definitional expansion of `Toeplitz.unitCircleWinding` in terms of `Circle.degree`. -/
theorem unitCircleWinding_def (φ : C(UnitAddCircle, ℂ)) (hφ : ∀ t, φ t ≠ 0) :
    unitCircleWinding φ hφ = Circle.degree (unitCircleDirPath φ hφ) := by
  rfl

/-- Every nowhere-vanishing continuous loop `φ : C(UnitAddCircle, ℂ)` admits a continuous real
argument lift `θ` on `[0, 1]` whose total increment `θ 1 - θ 0` equals
`2 * π * unitCircleWinding φ hφ`. -/
theorem exists_argLift_unitCircle (φ : C(UnitAddCircle, ℂ)) (hφ : ∀ t, φ t ≠ 0) :
    ∃ θ : ℝ → ℝ, ContinuousOn θ (Set.Icc (0 : ℝ) 1) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1,
        φ (t : UnitAddCircle) =
          (‖φ (t : UnitAddCircle)‖ : ℂ) * Complex.exp ((θ t : ℂ) * Complex.I)) ∧
      θ 1 - θ 0 = 2 * Real.pi * (unitCircleWinding φ hφ) := by
  obtain ⟨Θ, hΘ⟩ := Circle.exists_lift (unitCircleDirPath φ hφ)
  let Θp : Path (Θ 0) (Θ 1) := ⟨Θ, rfl, rfl⟩
  refine ⟨Θp.extend, Θp.continuous_extend.continuousOn, ?_, ?_⟩
  · intro t ht
    have h1 : Θp.extend t = Θ ⟨t, ht⟩ := Path.extend_apply Θp ht
    have h2 : ((Circle.exp (Θ ⟨t, ht⟩) : Circle) : ℂ) =
        ((unitCircleDirPath φ hφ ⟨t, ht⟩ : Circle) : ℂ) := congrArg Subtype.val (hΘ ⟨t, ht⟩)
    rw [Circle.coe_exp, coe_unitCircleDirPath_apply] at h2
    dsimp only at h2
    have hnorm : (‖φ (t : UnitAddCircle)‖ : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (hφ (t : UnitAddCircle)))
    rw [h1, h2, mul_div_cancel₀ _ hnorm]
  · rw [Path.extend_zero, Path.extend_one,
      Circle.sub_eq_degree_mul (unitCircleDirPath φ hφ) Θ.continuous hΘ, ← unitCircleWinding_def]
    ring

/-- Uniqueness of the continuous argument lift increment: if a continuous function `θ : ℝ → ℝ` on
`[0, 1]` satisfies `φ t = ‖φ t‖ * exp (i θ t)` and `θ 1 - θ 0 = 2 * π * n`, then
`unitCircleWinding φ hφ = n`. -/
theorem unitCircleWinding_eq_of_argLift (φ : C(UnitAddCircle, ℂ)) (hφ : ∀ t, φ t ≠ 0)
    {θ : ℝ → ℝ} (hθ : ContinuousOn θ (Set.Icc (0 : ℝ) 1))
    (hlift : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      φ (t : UnitAddCircle) =
        (‖φ (t : UnitAddCircle)‖ : ℂ) * Complex.exp ((θ t : ℂ) * Complex.I))
    {n : ℤ} (hn : θ 1 - θ 0 = 2 * Real.pi * n) :
    unitCircleWinding φ hφ = n := by
  rw [unitCircleWinding_def]
  refine Circle.degree_eq_of_sub_eq (unitCircleDirPath φ hφ)
    (θ := fun t : I ↦ θ t) (hθ.comp_continuous continuous_subtypeVal fun t ↦ t.property)
      (fun t ↦ ?_)
    (by simpa [mul_comm] using hn)
  apply Circle.ext
  rw [Circle.coe_exp, coe_unitCircleDirPath_apply]
  have hnorm : (‖φ ((t : ℝ) : UnitAddCircle)‖ : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (hφ ((t : ℝ) : UnitAddCircle)))
  rw [eq_div_iff hnorm, mul_comm]
  exact (hlift t t.property).symm

/-- Pointwise equal nowhere-vanishing continuous loops have equal winding numbers. -/
theorem unitCircleWinding_congr {φ ψ : C(UnitAddCircle, ℂ)}
    (hφ : ∀ t, φ t ≠ 0) (hψ : ∀ t, ψ t ≠ 0) (h : ∀ t, φ t = ψ t) :
    unitCircleWinding φ hφ = unitCircleWinding ψ hψ := by
  have h_eq : φ = ψ := DFunLike.ext φ ψ h
  subst h_eq
  rfl

/-- A nonzero constant function on `UnitAddCircle` has winding number `0`. -/
theorem unitCircleWinding_const {c : ℂ} (hc : c ≠ 0) :
    unitCircleWinding (ContinuousMap.const UnitAddCircle c) (fun _ ↦ hc) = 0 := by
  refine unitCircleWinding_eq_of_argLift _ _ (θ := fun _ ↦ Complex.arg c) continuousOn_const
    (fun _ _ ↦ ?_) (by simp)
  simp [ContinuousMap.const_apply]

private lemma fourier_unitAddCircle_ne_zero (n : ℤ) (t : UnitAddCircle) :
    AddCircle.fourier (T := 1) n t ≠ 0 := by
  obtain ⟨x, -, rfl⟩ := exists_mem_Ico_zero_one t
  rw [AddCircle.fourier_coe_apply]
  exact Complex.exp_ne_zero _

/-- The `n`-th Fourier character `t ↦ e^{2π i n t}` on `UnitAddCircle` has winding number `n`. -/
@[simp]
theorem unitCircleWinding_fourier (n : ℤ)
    (hn : ∀ t : UnitAddCircle, AddCircle.fourier (T := 1) n t ≠ 0) :
    unitCircleWinding (AddCircle.fourier (T := 1) n) hn = n := by
  refine unitCircleWinding_eq_of_argLift _ _
    (θ := fun t : ℝ ↦ 2 * Real.pi * (n : ℝ) * t) (by fun_prop) (fun t _ ↦ ?_) (by ring)
  rw [AddCircle.fourier_coe_apply]
  have h_arg : 2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (t : ℂ) / (1 : ℝ) =
      ((2 * Real.pi * (n : ℝ) * t : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [h_arg, Complex.norm_exp_ofReal_mul_I, Complex.ofReal_one, one_mul]

/-- The winding number of a pointwise product of nowhere-vanishing loops is the sum of their
winding numbers. -/
theorem unitCircleWinding_mul {φ ψ : C(UnitAddCircle, ℂ)}
    (hφ : ∀ t, φ t ≠ 0) (hψ : ∀ t, ψ t ≠ 0) :
    unitCircleWinding (φ * ψ) (fun t ↦ mul_ne_zero (hφ t) (hψ t)) =
      unitCircleWinding φ hφ + unitCircleWinding ψ hψ := by
  obtain ⟨θ₁, hθ₁_cont, hθ₁_lift, hθ₁_end⟩ := exists_argLift_unitCircle φ hφ
  obtain ⟨θ₂, hθ₂_cont, hθ₂_lift, hθ₂_end⟩ := exists_argLift_unitCircle ψ hψ
  refine unitCircleWinding_eq_of_argLift _ _ (θ := fun t ↦ θ₁ t + θ₂ t) (hθ₁_cont.add hθ₂_cont)
    (fun t ht ↦ ?_) (by push_cast; linarith)
  simp only [mul_apply, norm_mul, Complex.ofReal_mul, Complex.ofReal_add, add_mul,
    Complex.exp_add]
  linear_combination (hθ₁_lift t ht) * ψ (t : UnitAddCircle) +
    ((‖φ (t : UnitAddCircle)‖ : ℂ) * Complex.exp ((θ₁ t : ℂ) * Complex.I)) * (hθ₂_lift t ht)

private lemma prod_continuousMap_apply {ι : Type*} (s : Finset ι)
    (φ : ι → C(UnitAddCircle, ℂ)) (t : UnitAddCircle) :
    (∏ i ∈ s, φ i) t = ∏ i ∈ s, φ i t := by
  classical
  induction s using Finset.induction with
  | empty => rfl
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, mul_apply, ih, Finset.prod_insert ha]

/-- The winding number of a finite pointwise product of nowhere-vanishing loops is the sum of
their winding numbers. -/
theorem unitCircleWinding_prod {ι : Type*} (s : Finset ι) (φ : ι → C(UnitAddCircle, ℂ))
    (hφ : ∀ i t, φ i t ≠ 0)
    (hp : ∀ t : UnitAddCircle, (∏ i ∈ s, φ i) t ≠ 0) :
    unitCircleWinding (∏ i ∈ s, φ i) hp = ∑ i ∈ s, unitCircleWinding (φ i) (hφ i) := by
  classical
  induction s using Finset.induction with
  | empty =>
    simpa [Finset.prod_empty, Finset.sum_empty] using unitCircleWinding_const one_ne_zero
  | insert a s ha ih =>
    have hs_ne (t : UnitAddCircle) : (∏ i ∈ s, φ i) t ≠ 0 := by
      rw [prod_continuousMap_apply]
      exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ hφ i t
    have hcongr : unitCircleWinding (∏ i ∈ insert a s, φ i) hp =
        unitCircleWinding (φ a * ∏ i ∈ s, φ i)
          (fun t ↦ mul_ne_zero (hφ a t) (hs_ne t)) :=
      unitCircleWinding_congr _ _ fun t ↦ by rw [Finset.prod_insert ha]
    rw [hcongr, unitCircleWinding_mul (hφ a) hs_ne, ih hs_ne, Finset.sum_insert ha]

/-- Pointwise inversion negates the winding number on `UnitAddCircle`. -/
theorem unitCircleWinding_inv {φ : C(UnitAddCircle, ℂ)} (hφ : ∀ t, φ t ≠ 0) :
    unitCircleWinding ⟨fun t ↦ (φ t)⁻¹, φ.continuous.inv₀ hφ⟩ (fun t ↦ inv_ne_zero (hφ t)) =
      -unitCircleWinding φ hφ := by
  obtain ⟨θ, hθ_cont, hθ_lift, hθ_end⟩ := exists_argLift_unitCircle φ hφ
  refine unitCircleWinding_eq_of_argLift _ _ (θ := fun t ↦ -θ t) hθ_cont.neg (fun t ht ↦ ?_)
    (by push_cast; linarith)
  change (φ (t : UnitAddCircle))⁻¹ =
    (‖(φ (t : UnitAddCircle))⁻¹‖ : ℂ) * Complex.exp (((-θ t : ℝ) : ℂ) * Complex.I)
  rw [norm_inv, Complex.ofReal_inv, Complex.ofReal_neg, neg_mul, Complex.exp_neg, ← mul_inv]
  exact congrArg Inv.inv (hθ_lift t ht)

/-- Pointwise complex conjugation negates the winding number on `UnitAddCircle`. -/
theorem unitCircleWinding_conj {φ : C(UnitAddCircle, ℂ)} (hφ : ∀ t, φ t ≠ 0) :
    unitCircleWinding (star φ) (fun t ↦ star_ne_zero.mpr (hφ t)) = -unitCircleWinding φ hφ := by
  obtain ⟨θ, hθ_cont, hθ_lift, hθ_end⟩ := exists_argLift_unitCircle φ hφ
  refine unitCircleWinding_eq_of_argLift _ _ (θ := fun t ↦ -θ t) hθ_cont.neg (fun t ht ↦ ?_)
    (by push_cast; linarith)
  change (starRingEnd ℂ) (φ (t : UnitAddCircle)) =
    (‖star (φ (t : UnitAddCircle))‖ : ℂ) * Complex.exp (((-θ t : ℝ) : ℂ) * Complex.I)
  rw [norm_star]
  have hconj := congrArg (starRingEnd ℂ) (hθ_lift t ht)
  rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj] at hconj
  have harg : (starRingEnd ℂ) ((θ t : ℂ) * Complex.I) = ((-θ t : ℝ) : ℂ) * Complex.I := by
    simp
  rwa [harg] at hconj

/-- Reversing orientation (`t ↦ φ (-t)`) negates the winding number on `UnitAddCircle`. -/
theorem unitCircleWinding_comp_neg {φ : C(UnitAddCircle, ℂ)} (hφ : ∀ t, φ t ≠ 0) :
    unitCircleWinding ⟨fun t ↦ φ (-t), φ.continuous.comp continuous_neg⟩ (fun t ↦ hφ (-t)) =
      -unitCircleWinding φ hφ := by
  obtain ⟨θ, hθ_cont, hθ_lift, hθ_end⟩ := exists_argLift_unitCircle φ hφ
  refine unitCircleWinding_eq_of_argLift _ _ (θ := fun t ↦ θ (1 - t))
    (hθ_cont.comp (continuousOn_const.sub continuousOn_id) fun t ht ↦ ⟨by linarith [ht.2],
      by linarith [ht.1]⟩)
    (fun t ht ↦ ?_) (by norm_num; linarith)
  have hneg : -((t : ℝ) : UnitAddCircle) = (((1 - t : ℝ) : ℝ) : UnitAddCircle) := by
    rw [AddCircle.coe_sub, coe_one_unitAddCircle, zero_sub]
  change φ (-((t : ℝ) : UnitAddCircle)) =
    (‖φ (-((t : ℝ) : UnitAddCircle))‖ : ℂ) * Complex.exp ((θ (1 - t) : ℂ) * Complex.I)
  rw [hneg]
  exact hθ_lift (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩

/-- Scaling by a nonzero complex constant leaves `unitCircleWinding` unchanged. -/
theorem unitCircleWinding_smul {c : ℂ} (hc : c ≠ 0) {φ : C(UnitAddCircle, ℂ)}
    (hφ : ∀ t, φ t ≠ 0) :
    unitCircleWinding (c • φ) (fun t ↦ mul_ne_zero hc (hφ t)) = unitCircleWinding φ hφ := by
  have hcongr : unitCircleWinding (c • φ) (fun t ↦ mul_ne_zero hc (hφ t)) =
      unitCircleWinding (ContinuousMap.const UnitAddCircle c * φ)
        (fun t ↦ mul_ne_zero hc (hφ t)) :=
    unitCircleWinding_congr _ _ fun _ ↦ rfl
  rw [hcongr, unitCircleWinding_mul (fun _ ↦ hc) hφ, unitCircleWinding_const hc, zero_add]

/-! ### 2. Homotopy Invariance, Contour Bridge, and Quadratic Laurent Winding -/

/-- **Homotopy invariance of `unitCircleWinding`.** Along a continuous nowhere-vanishing homotopy
`H : C(unitInterval × UnitAddCircle, ℂ)`, the slices at `0` and `1` have the same winding
number. -/
theorem unitCircleWinding_eq_of_homotopy (H : C(unitInterval × UnitAddCircle, ℂ))
    (hH : ∀ p, H p ≠ 0) :
    unitCircleWinding (H.curry 0) (fun t ↦ by simpa using hH (0, t)) =
      unitCircleWinding (H.curry 1) (fun t ↦ by simpa using hH (1, t)) := by
  rw [unitCircleWinding_def, unitCircleWinding_def]
  have hcont : Continuous (fun st : I × I ↦ H (st.1, ((st.2 : ℝ) : UnitAddCircle))) :=
    H.continuous.comp (continuous_fst.prodMk
      ((AddCircle.continuous_mk' 1).comp (continuous_subtypeVal.comp continuous_snd)))
  have hmem (st : I × I) :
      H (st.1, ((st.2 : ℝ) : UnitAddCircle)) /
        (‖H (st.1, ((st.2 : ℝ) : UnitAddCircle))‖ : ℂ) ∈ Submonoid.unitSphere ℂ :=
    div_norm_mem_circle (hH (st.1, ((st.2 : ℝ) : UnitAddCircle)))
  let F : C(I × I, Circle) :=
    { toFun := fun st ↦
        ⟨H (st.1, ((st.2 : ℝ) : UnitAddCircle)) /
            (‖H (st.1, ((st.2 : ℝ) : UnitAddCircle))‖ : ℂ), hmem st⟩
      continuous_toFun := Continuous.subtype_mk
        (hcont.div (Complex.continuous_ofReal.comp hcont.norm) fun st ↦
          Complex.ofReal_ne_zero.mpr
            (norm_ne_zero_iff.mpr (hH (st.1, ((st.2 : ℝ) : UnitAddCircle))))) hmem }
  refine Circle.degree_eq_of_homotopy _ _ F (fun t ↦ ?_) (fun t ↦ ?_) fun s ↦ ?_
  · apply Circle.ext
    rw [coe_unitCircleDirPath_apply, ContinuousMap.curry_apply]
    rfl
  · apply Circle.ext
    rw [coe_unitCircleDirPath_apply, ContinuousMap.curry_apply]
    rfl
  · apply Circle.ext
    change H (s, (((0 : I) : ℝ) : UnitAddCircle)) /
        (‖H (s, (((0 : I) : ℝ) : UnitAddCircle))‖ : ℂ) =
      H (s, (((1 : I) : ℝ) : UnitAddCircle)) /
        (‖H (s, (((1 : I) : ℝ) : UnitAddCircle))‖ : ℂ)
    simp [coe_one_unitAddCircle]

/-- **Bridge to `TauCeti.Contour.windingNumber`.** If `γ : ℝ → ℂ` is `C¹` and satisfies
`φ (t : UnitAddCircle) = γ (2 * π * t) - w` for all `t : ℝ`, then `unitCircleWinding φ hφ` agrees
with `TauCeti.Contour.windingNumber γ 0 (2 * π) w`. -/
theorem unitCircleWinding_eq_contour_windingNumber (φ : C(UnitAddCircle, ℂ))
    (hφ : ∀ t, φ t ≠ 0) {γ : ℝ → ℂ} {w : ℂ} (hγ : ContDiff ℝ 1 γ)
    (hφγ : ∀ t : ℝ, φ (t : UnitAddCircle) = γ (2 * Real.pi * t) - w) :
    (unitCircleWinding φ hφ : ℂ) = TauCeti.Contour.windingNumber γ 0 (2 * Real.pi) w := by
  have hclosed : γ (2 * Real.pi) = γ 0 := by
    have h0 := hφγ 0
    have h1 := hφγ 1
    rw [coe_one_unitAddCircle, mul_one] at h1
    rw [mul_zero, AddCircle.coe_zero] at h0
    linear_combination h0 - h1
  have havoid_all : ∀ u : ℝ, γ u ≠ w := by
    intro u hu
    have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
    have h := hφγ (u / (2 * Real.pi))
    rw [mul_div_cancel₀ u hpi, hu, sub_self] at h
    exact hφ _ h
  let γ₀ : ℝ → ℂ := fun t ↦ γ (2 * Real.pi * t)
  have hγ₀_diff : ContDiff ℝ 1 γ₀ := hγ.comp (contDiff_const.mul contDiff_id)
  let Γ : Path (γ 0) (γ 0) :=
    { toFun := fun t : I ↦ γ₀ t
      continuous_toFun := hγ₀_diff.continuous.comp continuous_subtypeVal
      source' := by simp [γ₀]
      target' := by simpa [γ₀] using hclosed }
  have hΓ_eqOn : Set.EqOn Γ.extend γ₀ (Set.Icc 0 1) := fun t ht ↦ Path.extend_apply Γ ht
  have hΓ_pw : TauCeti.IsPiecewiseC1On Γ.extend 0 1 :=
    (TauCeti.IsPiecewiseC1On.of_contDiffOn hγ₀_diff.contDiffOn).congr
      (by rw [Set.uIcc_of_le zero_le_one]; exact hΓ_eqOn)
  have hdeg := TauCeti.Contour.windingNumber_eq_degree_of_eq_div_norm Γ
    (unitCircleDirPath φ hφ) hΓ_pw.absolutelyContinuousOnInterval fun t ↦ by
      rw [coe_unitCircleDirPath_apply, hφγ t]
      rfl
  have hcongr : TauCeti.Contour.windingNumber Γ.extend 0 1 w =
      TauCeti.Contour.windingNumber γ₀ 0 1 w := by
    refine TauCeti.Contour.windingNumber_congr_curve fun t ht ↦ ?_
    rw [Set.uIoo_of_le zero_le_one] at ht
    exact hΓ_eqOn ⟨ht.1.le, ht.2.le⟩
  have hreparam : TauCeti.Contour.windingNumber γ₀ 0 1 w =
      TauCeti.Contour.windingNumber γ 0 (2 * Real.pi) w := by
    have h := TauCeti.Contour.windingNumber_comp_mul_add (γ := γ) (a := 0) (b := 1) (z₀ := w)
      (r := 2 * Real.pi) (s := 0)
    simp only [add_zero, mul_zero, mul_one] at h
    exact h
  rw [unitCircleWinding_def, ← hdeg, hcongr, hreparam]

/-- Winding number of the linear factor `t ↦ R * e^{2π i t} - z₀` on `|z| = R` (`0 < R`,
`‖z₀‖ ≠ R`): equals `1` if `‖z₀‖ < R` and `0` if `R < ‖z₀‖`. -/
theorem unitCircleWinding_mul_fourier_one_sub {R : ℝ} {z₀ : ℂ} (hR : 0 < R)
    (hz₀ : ‖z₀‖ ≠ R)
    (h : ∀ t : UnitAddCircle, (R : ℂ) * AddCircle.fourier (T := 1) 1 t - z₀ ≠ 0) :
    unitCircleWinding
      ⟨fun t ↦ (R : ℂ) * AddCircle.fourier (T := 1) 1 t - z₀, by fun_prop⟩ h =
      if ‖z₀‖ < R then 1 else 0 := by
  have hnorm_fourier (t : UnitAddCircle) : ‖(R : ℂ) * AddCircle.fourier (T := 1) 1 t‖ = R := by
    obtain ⟨x, -, rfl⟩ := exists_mem_Ico_zero_one t
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hR.le, AddCircle.fourier_coe_apply]
    have h_arg : 2 * (Real.pi : ℂ) * Complex.I * ((1 : ℤ) : ℂ) * (x : ℂ) / (1 : ℝ) =
        ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [h_arg, Complex.norm_exp_ofReal_mul_I, mul_one]
  rcases lt_or_gt_of_ne hz₀ with hlt | hgt
  · simp only [hlt, ↓reduceIte]
    let H : C(I × UnitAddCircle, ℂ) :=
      ⟨fun p ↦ (R : ℂ) * AddCircle.fourier (T :=
        1) 1 p.2 - ((1 - (p.1 : ℝ) : ℝ) : ℂ) * z₀, by fun_prop⟩
    have hH : ∀ p, H p ≠ 0 := by
      intro p hp
      have heq : (R : ℂ) * AddCircle.fourier (T := 1) 1 p.2 = ((1 - (p.1 : ℝ) : ℝ) : ℂ) * z₀ :=
        sub_eq_zero.mp hp
      have hn := congrArg Norm.norm heq
      rw [hnorm_fourier p.2, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (sub_nonneg.mpr p.1.property.2)] at hn
      have hle : (1 - (p.1 : ℝ)) * ‖z₀‖ ≤ 1 * ‖z₀‖ :=
        mul_le_mul_of_nonneg_right (by linarith [p.1.property.1]) (norm_nonneg z₀)
      linarith
    have hhom := unitCircleWinding_eq_of_homotopy H hH
    have h0 : unitCircleWinding ⟨fun t ↦ (R : ℂ) * AddCircle.fourier (T :=
      1) 1 t - z₀, by fun_prop⟩ h =
        unitCircleWinding (H.curry 0) (fun t ↦ by simpa using hH (0, t)) :=
      unitCircleWinding_congr _ _ fun t ↦ by simp [H]
    have h1 : unitCircleWinding (H.curry 1) (fun t ↦ by simpa using hH (1, t)) =
        unitCircleWinding ((R : ℂ) • AddCircle.fourier (T := 1) 1)
          (fun t ↦ mul_ne_zero (Complex.ofReal_ne_zero.mpr hR.ne')
            (fourier_unitAddCircle_ne_zero 1 t)) :=
      unitCircleWinding_congr _ _ fun t ↦ by simp [H]
    rw [h0, hhom, h1,
      unitCircleWinding_smul (Complex.ofReal_ne_zero.mpr hR.ne') (fourier_unitAddCircle_ne_zero 1),
      unitCircleWinding_fourier 1 (fourier_unitAddCircle_ne_zero 1)]
  · simp only [not_lt.mpr hgt.le, ↓reduceIte]
    have hz₀_ne : -z₀ ≠ 0 := neg_ne_zero.mpr (norm_pos_iff.mp (hR.trans hgt))
    let H : C(I × UnitAddCircle, ℂ) :=
      ⟨fun p ↦ ((1 - (p.1 : ℝ) : ℝ) : ℂ) * ((R : ℂ) * AddCircle.fourier (T := 1) 1 p.2) - z₀,
        by fun_prop⟩
    have hH : ∀ p, H p ≠ 0 := by
      intro p hp
      have heq : z₀ = ((1 - (p.1 : ℝ) : ℝ) : ℂ) * ((R : ℂ) * AddCircle.fourier (T := 1) 1 p.2) :=
        (sub_eq_zero.mp hp).symm
      have hn := congrArg Norm.norm heq
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr p.1.property.2),
        hnorm_fourier p.2] at hn
      have hle : (1 - (p.1 : ℝ)) * R ≤ 1 * R :=
        mul_le_mul_of_nonneg_right (by linarith [p.1.property.1]) hR.le
      linarith
    have hhom := unitCircleWinding_eq_of_homotopy H hH
    have h0 : unitCircleWinding ⟨fun t ↦ (R : ℂ) * AddCircle.fourier (T :=
      1) 1 t - z₀, by fun_prop⟩ h =
        unitCircleWinding (H.curry 0) (fun t ↦ by simpa using hH (0, t)) :=
      unitCircleWinding_congr _ _ fun t ↦ by simp [H]
    have h1 : unitCircleWinding (H.curry 1) (fun t ↦ by simpa using hH (1, t)) =
        unitCircleWinding (ContinuousMap.const UnitAddCircle (-z₀)) (fun _ ↦ hz₀_ne) :=
      unitCircleWinding_congr _ _ fun t ↦ by simp [H]
    rw [h0, hhom, h1, unitCircleWinding_const hz₀_ne]

/-- **Winding number of a quadratic Laurent polynomial on the circle `|z| = R`.** If
`A * z + B * z⁻¹ + c = A * z⁻¹ * (z - z₁) * (z - z₂)` for all `z ≠ 0` with `0 < R`, `A ≠ 0`,
`‖z₁‖ ≠ R`, and `‖z₂‖ ≠ R`, then `ψ(t) = A (R e^{2π i t}) + B (R e^{2π i t})⁻¹ + c` has winding
number `(if ‖z₁‖ < R then 1 else 0) + (if ‖z₂‖ < R then 1 else 0) - 1`. -/
theorem unitCircleWinding_laurentQuad {A B c z₁ z₂ : ℂ} {R : ℝ} (hR : 0 < R)
    (hA : A ≠ 0)
    (hfac : ∀ z : ℂ, z ≠ 0 → A * z + B * z⁻¹ + c = A * z⁻¹ * (z - z₁) * (z - z₂))
    (hz₁ : ‖z₁‖ ≠ R) (hz₂ : ‖z₂‖ ≠ R)
    (ψ : C(UnitAddCircle, ℂ))
    (hψ_eq : ∀ t : UnitAddCircle,
      ψ t = A * ((R : ℂ) * AddCircle.fourier (T := 1) 1 t) +
        B * ((R : ℂ) * AddCircle.fourier (T := 1) 1 t)⁻¹ + c)
    (hψ : ∀ t, ψ t ≠ 0) :
    unitCircleWinding ψ hψ =
      (if ‖z₁‖ < R then (1 : ℤ) else 0) + (if ‖z₂‖ < R then 1 else 0) - 1 := by
  have hRc : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
  have hAR : A * (R : ℂ)⁻¹ ≠ 0 := mul_ne_zero hA (inv_ne_zero hRc)
  have hfourier_inv (t : UnitAddCircle) :
      (AddCircle.fourier (T := 1) 1 t)⁻¹ = AddCircle.fourier (T := 1) (-1) t := by
    obtain ⟨x, -, rfl⟩ := exists_mem_Ico_zero_one t
    rw [AddCircle.fourier_coe_apply, AddCircle.fourier_coe_apply, ← Complex.exp_neg]
    congr 1; push_cast; ring
  have hψ_prod (t : UnitAddCircle) :
      ψ t = (A * (R : ℂ)⁻¹) * AddCircle.fourier (T := 1) (-1) t *
        ((R : ℂ) * AddCircle.fourier (T := 1) 1 t - z₁) *
        ((R : ℂ) * AddCircle.fourier (T := 1) 1 t - z₂) := by
    have hz : (R : ℂ) * AddCircle.fourier (T := 1) 1 t ≠ 0 :=
      mul_ne_zero hRc (fourier_unitAddCircle_ne_zero 1 t)
    rw [hψ_eq t, hfac _ hz, mul_inv, hfourier_inv t]
    ring
  let φ₁ : C(UnitAddCircle, ℂ) := ⟨fun t ↦ (R : ℂ) * AddCircle.fourier (T :=
    1) 1 t - z₁, by fun_prop⟩
  let φ₂ : C(UnitAddCircle, ℂ) := ⟨fun t ↦ (R : ℂ) * AddCircle.fourier (T :=
    1) 1 t - z₂, by fun_prop⟩
  have hφ₁ : ∀ t, φ₁ t ≠ 0 := fun t ht ↦ by
    have h0 := hψ_prod t
    change (R : ℂ) * AddCircle.fourier (T := 1) 1 t - z₁ = 0 at ht
    rw [ht, mul_zero, zero_mul] at h0
    exact hψ t h0
  have hφ₂ : ∀ t, φ₂ t ≠ 0 := fun t ht ↦ by
    have h0 := hψ_prod t
    change (R : ℂ) * AddCircle.fourier (T := 1) 1 t - z₂ = 0 at ht
    rw [ht, mul_zero] at h0
    exact hψ t h0
  have hprod_ne (t : UnitAddCircle) : (AddCircle.fourier (T := 1) (-1) * φ₁ * φ₂) t ≠ 0 :=
    mul_ne_zero (mul_ne_zero (fourier_unitAddCircle_ne_zero (-1) t) (hφ₁ t)) (hφ₂ t)
  have hcongr : unitCircleWinding ψ hψ =
      unitCircleWinding ((A * (R : ℂ)⁻¹) • (AddCircle.fourier (T := 1) (-1) * φ₁ * φ₂))
        (fun t ↦ mul_ne_zero hAR (hprod_ne t)) :=
    unitCircleWinding_congr _ _ fun t ↦ by
      rw [hψ_prod t]
      simp [φ₁, φ₂, mul_assoc]
  rw [hcongr, unitCircleWinding_smul hAR hprod_ne,
    unitCircleWinding_mul (fun t ↦ mul_ne_zero (fourier_unitAddCircle_ne_zero (-1) t) (hφ₁ t)) hφ₂,
    unitCircleWinding_mul (fourier_unitAddCircle_ne_zero (-1)) hφ₁,
    unitCircleWinding_fourier (-1) (fourier_unitAddCircle_ne_zero (-1)),
    unitCircleWinding_mul_fourier_one_sub hR hz₁ hφ₁,
    unitCircleWinding_mul_fourier_one_sub hR hz₂ hφ₂]
  omega

/-! ### 3. Scalar and $\mathrm{GL}_k(\mathbb{C})$ Loop Homotopy Reduction -/

/-- **Scalar loop homotopy classification on `UnitAddCircle`.** Every nowhere-vanishing continuous
loop `φ : C(UnitAddCircle, ℂ)` is homotopic through nowhere-vanishing loops to the Fourier
monomial `fourier (unitCircleWinding φ hφ)`. -/
theorem exists_homotopy_fourier_of_unitCircleWinding (φ : C(UnitAddCircle, ℂ))
    (hφ : ∀ t, φ t ≠ 0) :
    ∃ H : C(unitInterval × UnitAddCircle, ℂ),
      (∀ p, H p ≠ 0) ∧
      (∀ t, H (0, t) = φ t) ∧
      (∀ t, H (1, t) = AddCircle.fourier (T := 1) (unitCircleWinding φ hφ) t) := by
  set w : ℤ := unitCircleWinding φ hφ
  obtain ⟨θ, hθ_cont, hθ_lift, hθ_end⟩ := exists_argLift_unitCircle φ hφ
  let α₀ : ℝ → ℝ := fun x ↦ θ x - 2 * Real.pi * (w : ℝ) * x
  have hα₀_end : α₀ 0 = α₀ 1 := by simp only [α₀]; linarith
  have hα₀_cont : ContinuousOn α₀ (Set.Icc 0 1) :=
    hθ_cont.sub (continuousOn_const.mul continuousOn_id)
  let α : UnitAddCircle → ℝ := AddCircle.liftIco (1 : ℝ) 0 α₀
  have hα_cont : Continuous α := AddCircle.liftIco_zero_continuous hα₀_end hα₀_cont
  have hlog_cont : Continuous (fun t : UnitAddCircle ↦ Real.log ‖φ t‖) :=
    φ.continuous.norm.log fun t ↦ norm_ne_zero_iff.mpr (hφ t)
  let L : UnitAddCircle → ℂ := fun t ↦ (Real.log ‖φ t‖ : ℂ) + (α t : ℂ) * Complex.I
  have hL_cont : Continuous L := by unfold L; fun_prop
  let H : C(I × UnitAddCircle, ℂ) :=
    ⟨fun p ↦ Complex.exp (((1 - (p.1 : ℝ) : ℝ) : ℂ) * L p.2) * AddCircle.fourier (T := 1) w p.2,
      by fun_prop⟩
  refine ⟨H, fun p ↦ mul_ne_zero (Complex.exp_ne_zero _) (fourier_unitAddCircle_ne_zero w p.2),
    ?_, fun t ↦ by simp [H]⟩
  intro t
  obtain ⟨x, hx, rfl⟩ := exists_mem_Ico_zero_one t
  have hx_icc : x ∈ Set.Icc (0 : ℝ) 1 := ⟨hx.1, hx.2.le⟩
  have hα_apply : α (x : UnitAddCircle) = θ x - 2 * Real.pi * (w : ℝ) * x :=
    AddCircle.liftIco_zero_coe_apply (p := (1 : ℝ)) hx
  have hnorm_pos : 0 < ‖φ (x : UnitAddCircle)‖ := norm_pos_iff.mpr (hφ _)
  change Complex.exp (((1 - (0 : ℝ) : ℝ) : ℂ) * L (x : UnitAddCircle)) *
      AddCircle.fourier (T := 1) w (x : UnitAddCircle) = φ (x : UnitAddCircle)
  simp only [sub_zero, Complex.ofReal_one, one_mul, L, hα_apply, Complex.exp_add]
  rw [← Complex.ofReal_exp, Real.exp_log hnorm_pos, AddCircle.fourier_coe_apply, mul_assoc,
    ← Complex.exp_add]
  have h_exp : ((θ x - 2 * Real.pi * (w : ℝ) * x : ℝ) : ℂ) * Complex.I +
      2 * (Real.pi : ℂ) * Complex.I * (w : ℂ) * (x : ℂ) / 1 =
      (θ x : ℂ) * Complex.I := by
    push_cast; ring
  rw [Complex.ofReal_one, h_exp, ← hθ_lift x hx_icc]

/-! #### Internal $\mathrm{GL}_k(\mathbb{C})$ loop homotopy infrastructure -/

private def GlLoopHomotopic {k : ℕ}
    (f g : C(UnitAddCircle, Matrix (Fin k) (Fin k) ℂ)) : Prop :=
  ∃ H : C(unitInterval × UnitAddCircle, Matrix (Fin k) (Fin k) ℂ),
    (∀ p, (H p).det ≠ 0) ∧ (∀ t, H (0, t) = f t) ∧ (∀ t, H (1, t) = g t)

private lemma glLoopHomotopic_refl {k : ℕ}
    (f : C(UnitAddCircle, Matrix (Fin k) (Fin k) ℂ)) (hf : ∀ t, (f t).det ≠ 0) :
    GlLoopHomotopic f f :=
  ⟨⟨fun p ↦ f p.2, f.continuous.comp continuous_snd⟩, fun p ↦ hf p.2, fun _ ↦ rfl, fun _ ↦ rfl⟩

private lemma glLoopHomotopic_symm {k : ℕ}
    {f g : C(UnitAddCircle, Matrix (Fin k) (Fin k) ℂ)} (h : GlLoopHomotopic f g) :
    GlLoopHomotopic g f := by
  obtain ⟨H, hdet, h0, h1⟩ := h
  exact ⟨⟨fun p ↦ H (unitInterval.symm p.1, p.2), by fun_prop⟩, fun p ↦ hdet _,
    fun t ↦ by simpa using h1 t, fun t ↦ by simpa using h0 t⟩

private lemma glLoopHomotopic_trans {k : ℕ}
    {f g h : C(UnitAddCircle, Matrix (Fin k) (Fin k) ℂ)}
    (hfg : GlLoopHomotopic f g) (hgh : GlLoopHomotopic g h) :
    GlLoopHomotopic f h := by
  obtain ⟨H₁, hdet₁, h₁0, h₁1⟩ := hfg
  obtain ⟨H₂, hdet₂, h₂0, h₂1⟩ := hgh
  let leftI : I → I := fun s ↦ Set.projIcc 0 1 zero_le_one (2 * (s : ℝ))
  let rightI : I → I := fun s ↦ Set.projIcc 0 1 zero_le_one (2 * (s : ℝ) - 1)
  have hleft_cont : Continuous leftI :=
    continuous_projIcc.comp (by fun_prop : Continuous fun s : I ↦ 2 * (s : ℝ))
  have hright_cont : Continuous rightI :=
    continuous_projIcc.comp (by fun_prop : Continuous fun s : I ↦ 2 * (s : ℝ) - 1)
  have hcont : Continuous (fun p : I × UnitAddCircle ↦
      if (p.1 : ℝ) ≤ 1 / 2 then H₁ (leftI p.1, p.2) else H₂ (rightI p.1, p.2)) := by
    refine Continuous.if_le
      (H₁.continuous.comp ((hleft_cont.comp continuous_fst).prodMk continuous_snd))
      (H₂.continuous.comp ((hright_cont.comp continuous_fst).prodMk continuous_snd))
      (continuous_subtypeVal.comp continuous_fst) continuous_const fun p hp ↦ ?_
    have h_l : leftI p.1 = 1 := Subtype.ext (by simp [leftI, hp])
    have h_r : rightI p.1 = 0 := Subtype.ext (by simp [rightI, hp])
    rw [h_l, h_r, h₁1 p.2, h₂0 p.2]
  refine ⟨⟨_, hcont⟩, fun p ↦ ?_, fun t ↦ ?_, fun t ↦ ?_⟩
  · change (if (p.1 : ℝ) ≤ 1 / 2 then H₁ (leftI p.1, p.2) else H₂ (rightI p.1, p.2)).det ≠ 0
    split_ifs
    · exact hdet₁ _
    · exact hdet₂ _
  · change (if ((0 : I) : ℝ) ≤ 1 / 2 then H₁ (leftI 0, t) else H₂ (rightI 0, t)) = f t
    split_ifs with hle
    · have h0 : leftI 0 = 0 := Subtype.ext (by simp [leftI])
      rw [h0, h₁0 t]
    · exfalso; norm_num at hle
  · change (if ((1 : I) : ℝ) ≤ 1 / 2 then H₁ (leftI 1, t) else H₂ (rightI 1, t)) = h t
    split_ifs with hle
    · exfalso; norm_num at hle
    · have h1 : rightI 1 = 1 := Subtype.ext (by norm_num [rightI])
      rw [h1, h₂1 t]

private lemma unitCircleWinding_det_eq_of_glLoopHomotopic {k : ℕ}
    {f g : C(UnitAddCircle, Matrix (Fin k) (Fin k) ℂ)}
    (hf : ∀ t, (f t).det ≠ 0) (hg : ∀ t, (g t).det ≠ 0) (h : GlLoopHomotopic f g) :
    unitCircleWinding ⟨fun t ↦ (f t).det, f.continuous.matrix_det⟩ hf =
      unitCircleWinding ⟨fun t ↦ (g t).det, g.continuous.matrix_det⟩ hg := by
  obtain ⟨H, hdet, h0, h1⟩ := h
  let Hd : C(I × UnitAddCircle, ℂ) := ⟨fun p ↦ (H p).det, H.continuous.matrix_det⟩
  have hhom := unitCircleWinding_eq_of_homotopy Hd hdet
  have hc0 : unitCircleWinding ⟨fun t ↦ (f t).det, f.continuous.matrix_det⟩ hf =
      unitCircleWinding (Hd.curry 0) (fun t ↦ by simpa [Hd] using hdet (0, t)) :=
    unitCircleWinding_congr _ _ fun t ↦ by simp [Hd, h0 t]
  have hc1 : unitCircleWinding (Hd.curry 1) (fun t ↦ by simpa [Hd] using hdet (1, t)) =
      unitCircleWinding ⟨fun t ↦ (g t).det, g.continuous.matrix_det⟩ hg :=
    unitCircleWinding_congr _ _ fun t ↦ by simp [Hd, h1 t]
  exact hc0.trans (hhom.trans hc1)

private lemma det_one_add_vecMulVec {m : Type*} [Fintype m] [DecidableEq m] (u v : m → ℂ) :
    (1 + Matrix.vecMulVec u v).det = 1 + v ⬝ᵥ u := by
  have hrep : Matrix.replicateCol (Fin 1) u * Matrix.replicateRow (Fin 1) v =
      Matrix.vecMulVec u v := by
    ext i j; simp [Matrix.mul_apply, Matrix.vecMulVec_apply]
  rw [← hrep]
  exact Matrix.det_one_add_replicateCol_mul_replicateRow u v

private def rankOneShear {m : ℕ} (x y : EuclideanSpace ℂ (Fin m)) (s : ℝ) :
    Matrix (Fin m) (Fin m) ℂ :=
  1 + (s : ℂ) • Matrix.vecMulVec (y.ofLp - x.ofLp) (star x.ofLp)

private lemma rankOneShear_zero {m : ℕ} (x y : EuclideanSpace ℂ (Fin m)) :
    rankOneShear x y 0 = 1 := by
  simp [rankOneShear]

private lemma continuous_rankOneShear {m : ℕ} {X : Type*} [TopologicalSpace X]
    {fx fy : X → EuclideanSpace ℂ (Fin m)} {fs : X → ℝ}
    (hfx : Continuous fx) (hfy : Continuous fy) (hfs : Continuous fs) :
    Continuous (fun p ↦ rankOneShear (fx p) (fy p) (fs p)) := by
  refine continuous_matrix fun i j ↦ ?_
  simp only [rankOneShear, Matrix.add_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
    Pi.sub_apply, Pi.star_apply, smul_eq_mul]
  have hxi : Continuous (fun p ↦ (fx p).ofLp i) :=
    (continuous_apply i).comp ((PiLp.continuous_ofLp 2 _).comp hfx)
  have hyi : Continuous (fun p ↦ (fy p).ofLp i) :=
    (continuous_apply i).comp ((PiLp.continuous_ofLp 2 _).comp hfy)
  have hxj : Continuous (fun p ↦ (fx p).ofLp j) :=
    (continuous_apply j).comp ((PiLp.continuous_ofLp 2 _).comp hfx)
  exact continuous_const.add
    ((Complex.continuous_ofReal.comp hfs).mul ((hyi.sub hxi).mul hxj.star))

private lemma star_dotProduct_self_of_norm_eq_one {m : ℕ} {x : EuclideanSpace ℂ (Fin m)}
    (hx : ‖x‖ = 1) : star x.ofLp ⬝ᵥ x.ofLp = 1 := by
  have h_norm : ⟪x, x⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, hx]; norm_num
  rwa [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] at h_norm

private lemma rankOneShear_one_mulVec {m : ℕ} {x y : EuclideanSpace ℂ (Fin m)} (hx : ‖x‖ = 1) :
    rankOneShear x y 1 *ᵥ x.ofLp = y.ofLp := by
  have hdot : star x.ofLp ⬝ᵥ x.ofLp = 1 := star_dotProduct_self_of_norm_eq_one hx
  rw [rankOneShear, Complex.ofReal_one, one_smul, Matrix.add_mulVec, Matrix.one_mulVec]
  ext i
  simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.sub_apply]
  calc x.ofLp i + ∑ j, (y.ofLp i - x.ofLp i) * star (x.ofLp j) * x.ofLp j
      = x.ofLp i + (y.ofLp i - x.ofLp i) * ∑ j, star (x.ofLp j) * x.ofLp j := by
        congr 1; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
    _ = x.ofLp i + (y.ofLp i - x.ofLp i) * 1 := by
        rw [show (∑ j, star (x.ofLp j) * x.ofLp j) = star x.ofLp ⬝ᵥ x.ofLp from rfl, hdot]
    _ = y.ofLp i := by ring

private lemma det_rankOneShear_ne_zero {m : ℕ} {x y : EuclideanSpace ℂ (Fin m)}
    (hx : ‖x‖ = 1) (hxy : ‖y - x‖ < 1) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    (rankOneShear x y s).det ≠ 0 := by
  have h_smul : (s : ℂ) • Matrix.vecMulVec (y.ofLp - x.ofLp) (star x.ofLp) =
      Matrix.vecMulVec ((s : ℂ) • (y.ofLp - x.ofLp)) (star x.ofLp) := by
    ext i j; simp [Matrix.vecMulVec_apply, mul_assoc]
  rw [rankOneShear, h_smul, det_one_add_vecMulVec, dotProduct_smul, smul_eq_mul]
  have h_inner : star x.ofLp ⬝ᵥ (y.ofLp - x.ofLp) = ⟪x, y - x⟫_ℂ := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, WithLp.ofLp_sub, dotProduct_comm]
  rw [h_inner]
  have hnorm_lt : ‖(s : ℂ) * ⟪x, y - x⟫_ℂ‖ < 1 := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs0]
    calc s * ‖⟪x, y - x⟫_ℂ‖ ≤ 1 * (‖x‖ * ‖y - x‖) :=
          mul_le_mul hs1 (norm_inner_le_norm x (y - x)) (norm_nonneg _) zero_le_one
      _ = ‖y - x‖ := by rw [hx, one_mul, one_mul]
      _ < 1 := hxy
  intro hzero
  have hz : (s : ℂ) * ⟪x, y - x⟫_ℂ = -1 := eq_neg_iff_add_eq_zero.mpr (by linear_combination hzero)
  rw [hz, norm_neg, norm_one] at hnorm_lt
  exact lt_irrefl 1 hnorm_lt

private lemma exists_sphere_loop_homotopy_const {n : ℕ} (hn : 1 ≤ n)
    (u : C(UnitAddCircle, Metric.sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1))
    (e₀ : Metric.sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1) :
    ∃ G : C(unitInterval × UnitAddCircle, Metric.sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1),
      (∀ t, G (0, t) = u t) ∧ (∀ t, G (1, t) = e₀) := by
  have hsc := TauCeti.simplyConnectedSpace_sphere_euclideanSpace_complex hn
  obtain ⟨hpc, hloops⟩ := simply_connected_iff_loops_nullhomotopic.mp hsc
  let γ : Path (u 0) (u 0) :=
    { toFun := fun x : I ↦ u ((x : ℝ) : UnitAddCircle)
      continuous_toFun := u.continuous.comp ((AddCircle.continuous_mk' 1).comp
        continuous_subtypeVal)
      source' := by simp
      target' := by simp [coe_one_unitAddCircle] }
  obtain ⟨F₁⟩ := hloops (u 0) γ
  let Fswap : C(I × I, Metric.sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1) :=
    F₁.toContinuousMap.comp ⟨Prod.swap, continuous_swap⟩
  let sliceMap : ℝ → C(I, Metric.sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1) :=
    fun x ↦ Fswap.curry (Set.projIcc 0 1 zero_le_one x)
  have hslice_cont : Continuous sliceMap := Fswap.curry.continuous.comp continuous_projIcc
  have hslice_end : sliceMap 0 = sliceMap 1 := by
    refine DFunLike.ext _ _ fun s ↦ ?_
    have hp0 : Set.projIcc (0 : ℝ) 1 zero_le_one 0 = 0 := Subtype.ext (by simp)
    have hp1 : Set.projIcc (0 : ℝ) 1 zero_le_one 1 = 1 := Subtype.ext (by simp)
    change F₁ (s, Set.projIcc 0 1 zero_le_one 0) = F₁ (s, Set.projIcc 0 1 zero_le_one 1)
    rw [hp0, hp1]
    simp
  let desc : UnitAddCircle → C(I, Metric.sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1) :=
    AddCircle.liftIco (1 : ℝ) 0 sliceMap
  have hdesc_cont : Continuous desc :=
    AddCircle.liftIco_zero_continuous hslice_end hslice_cont.continuousOn
  let G₁ : C(I × UnitAddCircle, Metric.sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1) :=
    ⟨fun p ↦ desc p.2 p.1, continuous_eval.comp ((hdesc_cont.comp continuous_snd).prodMk
      continuous_fst)⟩
  have hG₁0 (t : UnitAddCircle) : G₁ (0, t) = u t := by
    obtain ⟨x, hx, rfl⟩ := exists_mem_Ico_zero_one t
    have hx_icc : x ∈ Set.Icc (0 : ℝ) 1 := ⟨hx.1, hx.2.le⟩
    have hproj : Set.projIcc (0 : ℝ) 1 zero_le_one x = ⟨x, hx_icc⟩ :=
      Set.projIcc_of_mem zero_le_one hx_icc
    change AddCircle.liftIco (1 : ℝ) 0 sliceMap (x : UnitAddCircle) 0 = u (x : UnitAddCircle)
    rw [AddCircle.liftIco_zero_coe_apply (p := (1 : ℝ)) hx]
    simp [sliceMap, Fswap, hproj, γ]
  have hG₁1 (t : UnitAddCircle) : G₁ (1, t) = u 0 := by
    obtain ⟨x, hx, rfl⟩ := exists_mem_Ico_zero_one t
    change AddCircle.liftIco (1 : ℝ) 0 sliceMap (x : UnitAddCircle) 1 = u 0
    rw [AddCircle.liftIco_zero_coe_apply (p := (1 : ℝ)) hx]
    simp [sliceMap, Fswap]
  let ppath : Path (u 0) e₀ := PathConnectedSpace.somePath (u 0) e₀
  let leftI : I → I := fun s ↦ Set.projIcc 0 1 zero_le_one (2 * (s : ℝ))
  let rightI : I → I := fun s ↦ Set.projIcc 0 1 zero_le_one (2 * (s : ℝ) - 1)
  have hleft_cont : Continuous leftI :=
    continuous_projIcc.comp (by fun_prop : Continuous fun s : I ↦ 2 * (s : ℝ))
  have hright_cont : Continuous rightI :=
    continuous_projIcc.comp (by fun_prop : Continuous fun s : I ↦ 2 * (s : ℝ) - 1)
  have hcont : Continuous (fun p : I × UnitAddCircle ↦
      if (p.1 : ℝ) ≤ 1 / 2 then G₁ (leftI p.1, p.2) else ppath (rightI p.1)) := by
    refine Continuous.if_le
      (G₁.continuous.comp ((hleft_cont.comp continuous_fst).prodMk continuous_snd))
      (ppath.continuous.comp (hright_cont.comp continuous_fst))
      (continuous_subtypeVal.comp continuous_fst) continuous_const fun p hp ↦ ?_
    have hl : leftI p.1 = 1 := Subtype.ext (by simp [leftI, hp])
    have hr : rightI p.1 = 0 := Subtype.ext (by simp [rightI, hp])
    rw [hl, hr, hG₁1 p.2, ppath.source]
  refine ⟨⟨_, hcont⟩, fun t ↦ ?_, fun t ↦ ?_⟩
  · change (if ((0 : I) : ℝ) ≤ 1 / 2 then G₁ (leftI 0, t) else ppath (rightI 0)) = u t
    split_ifs with hle
    · have h0 : leftI 0 = 0 := Subtype.ext (by simp [leftI])
      rw [h0, hG₁0 t]
    · exfalso; norm_num at hle
  · change (if ((1 : I) : ℝ) ≤ 1 / 2 then G₁ (leftI 1, t) else ppath (rightI 1)) = e₀
    split_ifs with hle
    · exfalso; norm_num at hle
    · have h1 : rightI 1 = 1 := Subtype.ext (by norm_num [rightI])
      rw [h1, ppath.target]

private lemma exists_gl_homotopy_transport_sphere {n : ℕ} (hn : 1 ≤ n)
    (u : C(UnitAddCircle, Metric.sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1))
    (e₀ : Metric.sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1) :
    ∃ P : C(UnitAddCircle, Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ),
      GlLoopHomotopic (ContinuousMap.const UnitAddCircle 1) P ∧
      ∀ t, P t *ᵥ (u t).val.ofLp = e₀.val.ofLp := by
  obtain ⟨G, hG0, hG1⟩ := exists_sphere_loop_homotopy_const hn u e₀
  have hG_cont : Continuous (fun p : I × UnitAddCircle ↦ (G p : EuclideanSpace ℂ (Fin (n + 1)))) :=
    continuous_subtypeVal.comp G.continuous
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous hG_cont) 1 one_pos
  obtain ⟨M₀, hM₀⟩ := exists_nat_one_div_lt hδ_pos
  let M : ℕ := M₀ + 1
  have hM_pos : (0 : ℝ) < M := by positivity
  let node : ℕ → I := fun j ↦ Set.projIcc 0 1 zero_le_one ((j : ℝ) / (M : ℝ))
  have hstep_close (j : ℕ) (hj : j < M) (t : UnitAddCircle) :
      ‖(G (node (j + 1), t) : EuclideanSpace ℂ (Fin (n + 1))) -
        (G (node j, t) : EuclideanSpace ℂ (Fin (n + 1)))‖ < 1 := by
    have hj0 : 0 ≤ (j : ℝ) / (M : ℝ) := by positivity
    have hj1 : ((j + 1 : ℕ) : ℝ) / (M : ℝ) ≤ 1 :=
      (div_le_one hM_pos).mpr (by exact_mod_cast Nat.succ_le_of_lt hj)
    have hnj : (node j : ℝ) = (j : ℝ) / (M : ℝ) :=
      congrArg Subtype.val (Set.projIcc_of_mem zero_le_one ⟨hj0,
        (div_le_one hM_pos).mpr (by exact_mod_cast hj.le)⟩)
    have hnj1 : (node (j + 1) : ℝ) = ((j + 1 : ℕ) : ℝ) / (M : ℝ) :=
      congrArg Subtype.val (Set.projIcc_of_mem zero_le_one ⟨by positivity, hj1⟩)
    have hdist : dist (node (j + 1), t) (node j, t) < δ := by
      rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, Subtype.dist_eq, Real.dist_eq,
        hnj1, hnj]
      have hsub : ((j + 1 : ℕ) : ℝ) / (M : ℝ) - (j : ℝ) / (M : ℝ) = 1 / (M : ℝ) := by
        push_cast; ring
      rw [hsub, abs_of_pos (by positivity)]
      simpa [M] using hM₀
    simpa [dist_eq_norm] using hδ hdist
  have hchain : ∀ j ≤ M,
      ∃ P : C(UnitAddCircle, Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ),
        GlLoopHomotopic (ContinuousMap.const UnitAddCircle 1) P ∧
        ∀ t, P t *ᵥ (u t).val.ofLp = (G (node j, t)).val.ofLp := by
    intro j
    induction j with
    | zero =>
      intro _
      refine ⟨ContinuousMap.const UnitAddCircle 1,
        glLoopHomotopic_refl _ (fun _ ↦ by simp), fun t ↦ ?_⟩
      have hn0 : node 0 = 0 := Subtype.ext (by simp [node])
      simp [hn0, hG0 t]
    | succ j ih =>
      intro hjM
      have hj_lt : j < M := Nat.lt_of_succ_le hjM
      obtain ⟨P, hP_hom, hP_act⟩ := ih hj_lt.le
      have ⟨HP, hHP_det, _, hHP_1⟩ := hP_hom
      have hP_det (t : UnitAddCircle) : (P t).det ≠ 0 := by
        rw [← hHP_1 t]; exact hHP_det (1, t)
      let S : C(I × UnitAddCircle, Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) :=
        ⟨fun p ↦ rankOneShear (G (node j, p.2)).val (G (node (j + 1), p.2)).val (p.1 : ℝ) * P p.2,
          (continuous_rankOneShear
            (continuous_subtypeVal.comp
              (G.continuous.comp (continuous_const.prodMk continuous_snd)))
            (continuous_subtypeVal.comp
              (G.continuous.comp (continuous_const.prodMk continuous_snd)))
            (continuous_subtypeVal.comp continuous_fst)).mul
            (P.continuous.comp continuous_snd)⟩
      let P' : C(UnitAddCircle, Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) := S.curry 1
      have hPP' : GlLoopHomotopic P P' := by
        refine ⟨S, fun p ↦ ?_, fun t ↦ ?_, fun t ↦ by simp [P']⟩
        · change (rankOneShear (G (node j, p.2)).val (G (node (j + 1), p.2)).val (p.1 : ℝ) *
              P p.2).det ≠ 0
          rw [Matrix.det_mul]
          exact mul_ne_zero
            (det_rankOneShear_ne_zero
              (mem_sphere_zero_iff_norm.mp (G (node j, p.2)).property)
              (hstep_close j hj_lt p.2) p.1.property.1 p.1.property.2)
            (hP_det p.2)
        · simp [S, rankOneShear_zero]
      refine ⟨P', glLoopHomotopic_trans hP_hom hPP', fun t ↦ ?_⟩
      have hP't : P' t = rankOneShear (G (node j, t)).val (G (node (j + 1), t)).val 1 * P t := by
        simp [P', S]
      rw [hP't, ← Matrix.mulVec_mulVec, hP_act t,
        rankOneShear_one_mulVec (mem_sphere_zero_iff_norm.mp (G (node j, t)).property)]
  obtain ⟨P, hP_hom, hP_act⟩ := hchain M le_rfl
  have hnM : node M = 1 := Subtype.ext (by simp [node, hM_pos.ne'])
  refine ⟨P, hP_hom, fun t ↦ ?_⟩
  rw [hP_act t, hnM, hG1 t]

private def liftBlockOne {n : ℕ} (B : Matrix (Fin n) (Fin n) ℂ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
  Matrix.of (Fin.cases (Fin.cases 1 (fun _ ↦ 0)) (fun i ↦ Fin.cases 0 (fun j ↦ B i j)))

private lemma det_liftBlockOne {n : ℕ} (B : Matrix (Fin n) (Fin n) ℂ) :
    (liftBlockOne B).det = B.det := by
  rw [Matrix.det_succ_column_zero, Fin.sum_univ_succ]
  have h0 : (liftBlockOne B).submatrix (Fin.succAbove 0) Fin.succ = B := by
    ext i j; simp [liftBlockOne]
  have hrest : ∑ i : Fin n, (-1 : ℂ) ^ (i.succ : ℕ) * liftBlockOne B i.succ 0 *
      ((liftBlockOne B).submatrix i.succ.succAbove Fin.succ).det = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by simp [liftBlockOne]
  rw [hrest, add_zero, h0]
  simp [liftBlockOne]

private lemma continuous_liftBlockOne {n : ℕ} :
    Continuous
      (liftBlockOne : Matrix (Fin n) (Fin n) ℂ → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) := by
  refine continuous_matrix fun a b ↦ ?_
  refine Fin.cases ?_ ?_ a
  · refine Fin.cases ?_ ?_ b
    · exact (continuous_const : Continuous fun _ : Matrix (Fin n) (Fin n) ℂ ↦ (1 : ℂ))
    · intro _
      exact (continuous_const : Continuous fun _ : Matrix (Fin n) (Fin n) ℂ ↦ (0 : ℂ))
  · intro i
    refine Fin.cases ?_ ?_ b
    · exact (continuous_const : Continuous fun _ : Matrix (Fin n) (Fin n) ℂ ↦ (0 : ℂ))
    · intro j
      exact (continuous_apply j).comp (continuous_apply i)

private lemma liftBlockOne_diagonal_last {n : ℕ} (hn : 0 < n) (z : ℂ) :
    liftBlockOne (Matrix.diagonal (fun i : Fin n ↦
      if i = ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ then z else 1)) =
    Matrix.diagonal (fun a : Fin (n + 1) ↦ if a = ⟨n, Nat.lt_succ_self n⟩ then z else 1) := by
  ext a b
  refine Fin.cases ?_ ?_ a
  · refine Fin.cases ?_ ?_ b
    · have hne : (0 : Fin (n + 1)) ≠ ⟨n, Nat.lt_succ_self n⟩ := by
        intro h; exact hn.ne' (congrArg Fin.val h).symm
      simp [liftBlockOne, hne]
    · intro j
      have hne : (0 : Fin (n + 1)) ≠ j.succ := (Fin.succ_ne_zero j).symm
      simp [liftBlockOne, Matrix.diagonal_apply_ne _ hne]
  · intro i
    refine Fin.cases ?_ ?_ b
    · simp [liftBlockOne]
    · intro j
      by_cases hij : i = j
      · subst hij
        have heq : (i = ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩) ↔
            (i.succ = ⟨n, Nat.lt_succ_self n⟩) := by
          simp only [Fin.ext_iff, Fin.val_succ]; omega
        simp [liftBlockOne, heq]
      · have hs : i.succ ≠ j.succ := fun h ↦ hij (Fin.succ_injective _ h)
        simp [liftBlockOne, hij, hs]

private def diagLastLoop (m : ℕ) (φ : C(UnitAddCircle, ℂ)) :
    C(UnitAddCircle, Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) :=
  ⟨fun t ↦ Matrix.diagonal (fun i : Fin (m + 1) ↦
    if i = ⟨m, Nat.lt_succ_self m⟩ then φ t else 1), by
    refine continuous_matrix fun a b ↦ ?_
    by_cases hab : a = b
    · subst hab
      by_cases hm : a = ⟨m, Nat.lt_succ_self m⟩
      · simpa [hm] using φ.continuous
      · simp only [Matrix.diagonal_apply_eq, hm, ↓reduceIte]
        exact continuous_const
    · simp only [Matrix.diagonal_apply_ne _ hab]
      exact continuous_const⟩

private lemma glLoopHomotopic_diagonal_fourier_aux (m : ℕ) :
    ∀ (f : C(UnitAddCircle, Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ))
      (hf : ∀ t, (f t).det ≠ 0),
      GlLoopHomotopic f
        (diagLastLoop m
          (AddCircle.fourier (T := 1)
            (unitCircleWinding ⟨fun s ↦ (f s).det, f.continuous.matrix_det⟩ hf))) := by
  induction m with
  | zero =>
    intro f hf
    obtain ⟨h, hh_ne, hh0, hh1⟩ := exists_homotopy_fourier_of_unitCircleWinding
      ⟨fun s ↦ (f s).det, f.continuous.matrix_det⟩ hf
    let H : C(I × UnitAddCircle, Matrix (Fin 1) (Fin 1) ℂ) :=
      ⟨fun p ↦ Matrix.diagonal (fun _ : Fin 1 ↦ h p), by
        refine continuous_matrix fun a b ↦ ?_
        fin_cases a; fin_cases b; simpa using h.continuous⟩
    refine ⟨H, fun p ↦ ?_, fun t ↦ ?_, fun t ↦ ?_⟩
    · simpa [H] using hh_ne p
    · ext a b; fin_cases a; fin_cases b; simpa [H, Matrix.det_fin_one] using hh0 t
    · ext a b; fin_cases a; fin_cases b; simpa [H, diagLastLoop] using hh1 t
  | succ m ih =>
    intro f hf
    let n : ℕ := m + 1
    have hn : 1 ≤ n := Nat.succ_pos m
    let col0E : UnitAddCircle → EuclideanSpace ℂ (Fin (n + 1)) :=
      fun t ↦ WithLp.toLp 2 (fun i : Fin (n + 1) ↦ f t i 0)
    have hcol0_cont : Continuous col0E :=
      (PiLp.continuous_toLp 2 _).comp
        (continuous_pi fun i ↦ (continuous_apply 0).comp ((continuous_apply i).comp f.continuous))
    have hcol0_ne (t : UnitAddCircle) : col0E t ≠ 0 := by
      intro h0
      have hmat0 : ∀ i, f t i 0 = 0 := fun i ↦ congrFun (congrArg WithLp.ofLp h0) i
      have hdet0 : (f t).det = 0 := by
        rw [Matrix.det_succ_column_zero]
        exact Finset.sum_eq_zero fun i _ ↦ by simp [hmat0 i]
      exact hf t hdet0
    have hu_mem (t : UnitAddCircle) :
        (‖col0E t‖)⁻¹ • col0E t ∈ Metric.sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1 := by
      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr
        (norm_nonneg _)), inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hcol0_ne t))]
    let u : C(UnitAddCircle, Metric.sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1) :=
      ⟨fun t ↦ ⟨(‖col0E t‖)⁻¹ • col0E t, hu_mem t⟩,
        Continuous.subtype_mk ((hcol0_cont.norm.inv₀ fun t ↦
          norm_ne_zero_iff.mpr (hcol0_ne t)).smul hcol0_cont) hu_mem⟩
    let e₀ : Metric.sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1 :=
      ⟨EuclideanSpace.single 0 1, by simp⟩
    obtain ⟨P, hP_hom, hP_act⟩ := exists_gl_homotopy_transport_sphere hn u e₀
    obtain ⟨HP, hHP_det, hHP0, hHP1⟩ := hP_hom
    let f₁ : C(UnitAddCircle, Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) :=
      ⟨fun t ↦ P t * f t, P.continuous.mul f.continuous⟩
    have hff₁ : GlLoopHomotopic f f₁ := by
      refine ⟨⟨fun p ↦ HP p * f p.2, HP.continuous.mul (f.continuous.comp continuous_snd)⟩,
        fun p ↦ ?_, fun t ↦ by simp [hHP0 t], fun t ↦ by simp [f₁, hHP1 t]⟩
      change (HP p * f p.2).det ≠ 0
      rw [Matrix.det_mul]
      exact mul_ne_zero (hHP_det p) (hf p.2)
    have hf₁_col0 (t : UnitAddCircle) (i : Fin (n + 1)) :
        f₁ t i 0 = if i = 0 then (‖col0E t‖ : ℂ) else 0 := by
      have hv : (fun a : Fin (n + 1) ↦ f t a 0) = (‖col0E t‖ : ℂ) • (u t).val.ofLp := by
        ext a
        have hpos : (‖col0E t‖ : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (hcol0_ne t))
        change f t a 0 = (‖col0E t‖ : ℂ) * (((‖col0E t‖)⁻¹ : ℝ) * f t a 0)
        rw [Complex.ofReal_inv, ← mul_assoc, mul_inv_cancel₀ hpos, one_mul]
      have hmul : (P t *ᵥ fun a : Fin (n + 1) ↦ f t a 0) i = f₁ t i 0 := by
        simp [f₁, Matrix.mul_apply, Matrix.mulVec, dotProduct]
      rw [← hmul, hv, Matrix.mulVec_smul, hP_act t]
      simp [e₀, Pi.single_apply]
    let g : C(UnitAddCircle, Matrix (Fin n) (Fin n) ℂ) :=
      ⟨fun t ↦ Matrix.of fun i j : Fin n ↦ f₁ t i.succ j.succ, by
        refine continuous_matrix fun i j ↦ ?_
        exact (continuous_apply j.succ).comp ((continuous_apply i.succ).comp f₁.continuous)⟩
    let f₂ : C(UnitAddCircle, Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) :=
      ⟨fun t ↦ liftBlockOne (g t), continuous_liftBlockOne.comp g.continuous⟩
    have hf₁_det_eq (t : UnitAddCircle) : (f₁ t).det = (‖col0E t‖ : ℂ) * (g t).det := by
      rw [Matrix.det_succ_column_zero, Fin.sum_univ_succ]
      have hsub : (f₁ t).submatrix (Fin.succAbove 0) Fin.succ = g t := by
        ext i j; simp [g]
      have hrest : ∑ i : Fin n, (-1 : ℂ) ^ (i.succ : ℕ) * f₁ t i.succ 0 *
          ((f₁ t).submatrix i.succ.succAbove Fin.succ).det = 0 :=
        Finset.sum_eq_zero fun i _ ↦ by simp [hf₁_col0 t i.succ]
      rw [hrest, add_zero, hsub, hf₁_col0 t 0]
      simp
    have hg_det (t : UnitAddCircle) : (g t).det ≠ 0 := by
      have hf₁_det : (f₁ t).det ≠ 0 := by
        change (P t * f t).det ≠ 0
        rw [Matrix.det_mul, ← hHP1 t]
        exact mul_ne_zero (hHP_det (1, t)) (hf t)
      rw [hf₁_det_eq t] at hf₁_det
      exact right_ne_zero_of_mul hf₁_det
    have hf₁f₂ : GlLoopHomotopic f₁ f₂ := by
      let H₂ : C(I × UnitAddCircle, Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) :=
        ⟨fun p ↦ ((1 - (p.1 : ℝ) : ℝ) : ℂ) • f₁ p.2 + ((p.1 : ℝ) : ℂ) • f₂ p.2, by fun_prop⟩
      refine ⟨H₂, fun p ↦ ?_, fun t ↦ by simp [H₂], fun t ↦ by simp [H₂]⟩
      rw [Matrix.det_succ_column_zero, Fin.sum_univ_succ]
      have hsub : (H₂ p).submatrix (Fin.succAbove 0) Fin.succ = g p.2 := by
        ext i j
        change ((1 - (p.1 : ℝ) : ℝ) : ℂ) * f₁ p.2 i.succ j.succ +
            ((p.1 : ℝ) : ℂ) * f₁ p.2 i.succ j.succ = f₁ p.2 i.succ j.succ
        push_cast; ring
      have hrest : ∑ i : Fin n, (-1 : ℂ) ^ (i.succ : ℕ) * H₂ p i.succ 0 *
          ((H₂ p).submatrix i.succ.succAbove Fin.succ).det = 0 :=
        Finset.sum_eq_zero fun i _ ↦ by
          have hc0 : H₂ p i.succ 0 = 0 := by
            change ((1 - (p.1 : ℝ) : ℝ) : ℂ) * f₁ p.2 i.succ 0 +
              ((p.1 : ℝ) : ℂ) * liftBlockOne (g p.2) i.succ 0 = 0
            simp [hf₁_col0 p.2 i.succ, liftBlockOne]
          simp [hc0]
      rw [hrest, add_zero, hsub]
      have h00_pos : 0 < (1 - (p.1 : ℝ)) * ‖col0E p.2‖ + (p.1 : ℝ) := by
        have hpos : 0 < ‖col0E p.2‖ := norm_pos_iff.mpr (hcol0_ne p.2)
        rcases p.1.property.1.eq_or_lt with hs0 | hs0
        · simpa [← hs0] using hpos
        · linarith [mul_nonneg (sub_nonneg.mpr p.1.property.2) hpos.le]
      have h00 : H₂ p 0 0 = (((1 - (p.1 : ℝ)) * ‖col0E p.2‖ + (p.1 : ℝ) : ℝ) : ℂ) := by
        change ((1 - (p.1 : ℝ) : ℝ) : ℂ) * f₁ p.2 0 0 +
          ((p.1 : ℝ) : ℂ) * liftBlockOne (g p.2) 0 0 = _
        rw [hf₁_col0 p.2 0]
        simp [liftBlockOne]
      rw [h00]
      simpa using mul_ne_zero (Complex.ofReal_ne_zero.mpr h00_pos.ne') (hg_det p.2)
    obtain ⟨Hg, hHg_det, hHg0, hHg1⟩ := ih g hg_det
    have hwind_eq : unitCircleWinding ⟨fun s ↦ (g s).det, g.continuous.matrix_det⟩ hg_det =
        unitCircleWinding ⟨fun s ↦ (f s).det, f.continuous.matrix_det⟩ hf := by
      have hf₂_det (t : UnitAddCircle) : (f₂ t).det ≠ 0 := by
        simpa [f₂, det_liftBlockOne] using hg_det t
      have hff₂ := glLoopHomotopic_trans hff₁ hf₁f₂
      have hw := unitCircleWinding_det_eq_of_glLoopHomotopic hf hf₂_det hff₂
      refine (unitCircleWinding_congr _ hf₂_det fun t ↦ ?_).trans hw.symm
      simp [f₂, det_liftBlockOne]
    let H₃ : C(I × UnitAddCircle, Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) :=
      ⟨fun p ↦ liftBlockOne (Hg p), continuous_liftBlockOne.comp Hg.continuous⟩
    have hf₂_end : GlLoopHomotopic f₂
        (diagLastLoop n
          (AddCircle.fourier (T := 1)
            (unitCircleWinding ⟨fun s ↦ (f s).det, f.continuous.matrix_det⟩ hf))) := by
      refine ⟨H₃, fun p ↦ ?_, fun t ↦ ?_, fun t ↦ ?_⟩
      · simpa [H₃, det_liftBlockOne] using hHg_det p
      · simp [H₃, f₂, hHg0 t]
      · change liftBlockOne (Hg (1, t)) = _
        rw [hHg1 t]
        dsimp only [diagLastLoop, ContinuousMap.coe_mk]
        rw [hwind_eq]
        exact liftBlockOne_diagonal_last hn _
    exact glLoopHomotopic_trans (glLoopHomotopic_trans hff₁ hf₁f₂) hf₂_end

/-- **$\mathrm{GL}_k(\mathbb{C})$ loop homotopy reduction to a diagonal Fourier character.** For
`0 < k`, every continuous loop `f : C(UnitAddCircle, Matrix (Fin k) (Fin k) ℂ)` of invertible
complex matrices is homotopic inside $\mathrm{GL}_k(\mathbb{C})$ to the diagonal loop
`diag(1, …, 1, fourier w)`, where `w` is the winding number of `t ↦ (f t).det`. -/
theorem exists_gl_homotopy_diagonal_fourier {k : ℕ} (hk : 0 < k)
    (f : C(UnitAddCircle, Matrix (Fin k) (Fin k) ℂ)) (hf : ∀ t, (f t).det ≠ 0) :
    ∃ H : C(unitInterval × UnitAddCircle, Matrix (Fin k) (Fin k) ℂ),
      (∀ p, (H p).det ≠ 0) ∧
      (∀ t, H (0, t) = f t) ∧
      (∀ t, H (1, t) = Matrix.diagonal (fun i : Fin k ↦
        if i = ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩ then
          AddCircle.fourier (T := 1)
            (unitCircleWinding ⟨fun s ↦ (f s).det, f.continuous.matrix_det⟩ hf) t
        else 1)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  obtain ⟨H, hdet, h0, h1⟩ := glLoopHomotopic_diagonal_fourier_aux m f hf
  exact ⟨H, hdet, h0, h1⟩

/-- **$\mathrm{GL}_k(\mathbb{C})$ loop homotopy reduction to `diag(1, …, 1, det f)`.** For `0 < k`,
every continuous loop `f : C(UnitAddCircle, Matrix (Fin k) (Fin k) ℂ)` of invertible complex
matrices is homotopic inside $\mathrm{GL}_k(\mathbb{C})$ to `diag(1, …, 1, (f t).det)`. -/
theorem exists_gl_homotopy_diagonal_det {k : ℕ} (hk : 0 < k)
    (f : C(UnitAddCircle, Matrix (Fin k) (Fin k) ℂ)) (hf : ∀ t, (f t).det ≠ 0) :
    ∃ H : C(unitInterval × UnitAddCircle, Matrix (Fin k) (Fin k) ℂ),
      (∀ p, (H p).det ≠ 0) ∧
      (∀ t, H (0, t) = f t) ∧
      (∀ t, H (1, t) = Matrix.diagonal (fun i : Fin k ↦
        if i = ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩ then (f t).det else 1)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  let fdet : C(UnitAddCircle, ℂ) := ⟨fun s ↦ (f s).det, f.continuous.matrix_det⟩
  have hhom₁ := glLoopHomotopic_diagonal_fourier_aux m f hf
  obtain ⟨h, hh_ne, hh0, hh1⟩ := exists_homotopy_fourier_of_unitCircleWinding fdet hf
  have hhom₂ : GlLoopHomotopic (diagLastLoop m fdet)
      (diagLastLoop m (AddCircle.fourier (T := 1) (unitCircleWinding fdet hf))) := by
    let lastIdx : Fin (m + 1) := ⟨m, Nat.lt_succ_self m⟩
    let Hd : C(I × UnitAddCircle, Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) :=
      ⟨fun p ↦ Matrix.diagonal (fun i : Fin (m + 1) ↦ if i = lastIdx then h p else 1), by
        refine continuous_matrix fun a b ↦ ?_
        by_cases hab : a = b
        · subst hab
          by_cases hm : a = lastIdx
          · simpa [hm] using h.continuous
          · simp only [Matrix.diagonal_apply_eq, hm, ↓reduceIte]
            exact continuous_const
        · simp only [Matrix.diagonal_apply_ne _ hab]
          exact continuous_const⟩
    refine ⟨Hd, fun p ↦ ?_, fun t ↦ ?_, fun t ↦ ?_⟩
    · change (Matrix.diagonal (fun i : Fin (m + 1) ↦ if i = lastIdx then h p else 1)).det ≠ 0
      rw [Matrix.det_diagonal]
      refine Finset.prod_ne_zero_iff.mpr fun i _ ↦ ?_
      by_cases hi : i = lastIdx
      · simpa [hi] using hh_ne p
      · simp [hi]
    · ext a b
      by_cases hab : a = b
      · subst hab; simp [Hd, diagLastLoop, hh0 t, lastIdx]
      · simp [Hd, diagLastLoop, hab]
    · ext a b
      by_cases hab : a = b
      · subst hab; simp [Hd, diagLastLoop, hh1 t, lastIdx]
      · simp [Hd, diagLastLoop, hab]
  obtain ⟨H, hdet, h0, h1⟩ := glLoopHomotopic_trans hhom₁ (glLoopHomotopic_symm hhom₂)
  exact ⟨H, hdet, h0, h1⟩

end Toeplitz

end

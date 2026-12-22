/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.RingTheory.Polynomial.Pochhammer
public import TauCeti.Analysis.Matrix.EuclideanLin
public import TauCeti.Probability.Distributions.Dirichlet.Basic
public import TauCeti.Probability.Distributions.Uniform.Sphere.Basic

import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Data.Nat.Factorial.BigOperators
import TauCeti.Probability.Distributions.Dirichlet.Aggregation
import TauCeti.Probability.Distributions.Dirichlet.MixedMoments
import TauCeti.Probability.Distributions.Uniform.Sphere.Dirichlet

/-!
# Complex Unit Sphere Moments, Phase Invariance, and Unitary Invariance

This module develops the reusable probability toolkit on the complex unit sphere
`Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1` equipped with the uniform sphere measure
`TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℂ (Fin n))`.

Splitting each complex coordinate into its real and imaginary parts gives an `ℝ`-linear isometric
equivalence `ProbabilityTheory.complexToRealIso` onto `EuclideanSpace ℝ (Fin n × Fin 2)`.
Combining this isometry with the real squared-coordinate Dirichlet law and fibrewise Dirichlet
aggregation along `Prod.fst` shows that the coordinatewise squared moduli of a uniform complex
unit vector follow the symmetric Dirichlet law `Dir(1, ..., 1)`. Coordinatewise phase rotations and
unitary matrices (`Matrix.UnitaryGroup.toLinearIsometryEquiv`) act as `ℂ`-linear isometric
equivalences (whose scalar restrictions to `ℝ` preserve `uniformSphereMeasure`), yielding exact
complex sphere monomial moments and almost-sure coordinate bounds.

## Main declarations

* `LinearIsometryEquiv.restrictScalars`: scalar restriction of a linear isometric equivalence.
* `ProbabilityTheory.complexToRealIso`: realification isometry
  `EuclideanSpace ℂ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n × Fin 2)`.
* `ProbabilityTheory.map_normSq_uniformSphereMeasure_complex`: the coordinatewise squared moduli
  of a uniform complex sphere vector follow `dirichletMeasure (fun _ : Fin n ↦ (1 : ℝ))`.
* `ProbabilityTheory.phaseRotationLinearIsometryEquiv`,
  `ProbabilityTheory.map_phaseRotation_uniformSphereMeasure`: coordinatewise phase rotations and
  phase invariance of `uniformSphereMeasure`.
* `ProbabilityTheory.map_unitary_uniformSphereMeasure`: invariance of `uniformSphereMeasure` under
  the unitary group action `Matrix.UnitaryGroup.toLinearIsometryEquiv`.
* `ProbabilityTheory.integral_prod_norm_sq_pow_uniformSphereMeasure_complex`: real monomial
  moments of squared moduli in rising-factorial, `Nat.ascFactorial`, range-product, and complex
  cast forms.
* `ProbabilityTheory.integral_prod_pow_mul_conj_pow_uniformSphereMeasure_complex`: general
  complex sphere monomial moments.
* `ProbabilityTheory.nullSingletonClass_uniformSphereMeasure_complex`,
  `ProbabilityTheory.ae_norm_apply_lt_one_uniformSphereMeasure_complex`,
  `ProbabilityTheory.ae_apply_ne_one_uniformSphereMeasure_complex`: null-singleton theorem and
  almost-sure coordinate bounds.

## References

* Benoît Collins, Sho Matsumoto, *Weingarten Calculus with Virtual Isometries*, arXiv:2510.21186
  (2025) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory Metric Set TauCeti.Probability
open scoped BigOperators ENNReal Matrix

namespace LinearIsometryEquiv

variable (R : Type*) {S E F : Type*} [Semiring R] [Semiring S]
  [SeminormedAddCommGroup E] [SeminormedAddCommGroup F]
  [Module R E] [Module R F] [Module S E] [Module S F]
  [LinearMap.CompatibleSMul E F R S]

/-- Restrict the scalar ring of a linear isometric equivalence from `S` to `R`. -/
def restrictScalars (f : E ≃ₗᵢ[S] F) : E ≃ₗᵢ[R] F where
  toLinearEquiv := f.toLinearEquiv.restrictScalars R
  norm_map' := f.norm_map

/-- Definitional expansion of `LinearIsometryEquiv.restrictScalars`. -/
theorem restrictScalars_def (f : E ≃ₗᵢ[S] F) (x : E) :
    f.restrictScalars R x = f x := by
  rw [restrictScalars]
  rfl

@[simp, grind =]
theorem restrictScalars_apply (f : E ≃ₗᵢ[S] F) (x : E) :
    f.restrictScalars R x = f x := by
  rw [restrictScalars_def]

@[simp, grind =]
theorem restrictScalars_symm_apply (f : E ≃ₗᵢ[S] F) (y : F) :
    (f.restrictScalars R).symm y = f.symm y := by
  rw [restrictScalars]
  rfl

end LinearIsometryEquiv

namespace ProbabilityTheory

/-! ### Realification Isometry and Squared-Modulus Dirichlet Law -/

/-- The `ℝ`-linear isometric equivalence identifying `EuclideanSpace ℂ (Fin n)` with
`EuclideanSpace ℝ (Fin n × Fin 2)` by sending coordinate `i` to its real part at `(i, 0)` and
imaginary part at `(i, 1)`. -/
def complexToRealIso (n : ℕ) :
    EuclideanSpace ℂ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n × Fin 2) where
  toFun x := WithLp.toLp 2 fun p : Fin n × Fin 2 ↦ if p.2 = 0 then (x p.1).re else (x p.1).im
  invFun y := WithLp.toLp 2 fun i : Fin n ↦ ⟨y (i, 0), y (i, 1)⟩
  map_add' x y := by
    ext ⟨i, b⟩
    fin_cases b <;> simp
  map_smul' r x := by
    ext ⟨i, b⟩
    fin_cases b <;> simp
  left_inv x := by
    ext i
    simp
  right_inv y := by
    ext ⟨i, b⟩
    fin_cases b <;> simp
  norm_map' x := by
    change ‖WithLp.toLp 2 (fun p : Fin n × Fin 2 ↦ if p.2 = 0 then (x p.1).re else (x p.1).im)‖ =
      ‖x‖
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    congr 1
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Fin.sum_univ_two]
    simp only [Fin.isValue, ↓reduceIte, one_ne_zero, Real.norm_eq_abs, sq_abs]
    simp only [sq, ← Complex.normSq_apply, Complex.normSq_eq_norm_sq]

/-- Definitional expansion of `complexToRealIso`. -/
theorem complexToRealIso_def (n : ℕ) (x : EuclideanSpace ℂ (Fin n)) :
    complexToRealIso n x =
      WithLp.toLp 2 fun p : Fin n × Fin 2 ↦ if p.2 = 0 then (x p.1).re else (x p.1).im := by
  rw [complexToRealIso]
  rfl

@[simp, grind =]
theorem complexToRealIso_apply (n : ℕ) (x : EuclideanSpace ℂ (Fin n)) (p : Fin n × Fin 2) :
    complexToRealIso n x p = if p.2 = 0 then (x p.1).re else (x p.1).im := by
  rw [complexToRealIso_def]

/-- Evaluating `complexToRealIso` at `(i, 0)` extracts the real part of the `i`-th coordinate. -/
theorem complexToRealIso_apply_zero (n : ℕ) (x : EuclideanSpace ℂ (Fin n)) (i : Fin n) :
    complexToRealIso n x (i, 0) = (x i).re := by
  simp

/-- Evaluating `complexToRealIso` at `(i, 1)` extracts the imaginary part of the `i`-th
coordinate. -/
theorem complexToRealIso_apply_one (n : ℕ) (x : EuclideanSpace ℂ (Fin n)) (i : Fin n) :
    complexToRealIso n x (i, 1) = (x i).im := by
  simp

@[simp, grind =]
theorem complexToRealIso_symm_apply (n : ℕ) (y : EuclideanSpace ℝ (Fin n × Fin 2)) (i : Fin n) :
    (complexToRealIso n).symm y i = ⟨y (i, 0), y (i, 1)⟩ := by
  rw [complexToRealIso]
  rfl

/-- The coordinatewise squared moduli of a uniform point on the unit sphere of
`EuclideanSpace ℂ (Fin n)` have the symmetric Dirichlet law `dirichletMeasure (fun _ ↦ 1)`. For
`n = 0`, both sides are the zero measure. -/
theorem map_normSq_uniformSphereMeasure_complex (n : ℕ) :
    (uniformSphereMeasure (EuclideanSpace ℂ (Fin n))).map
        (fun u : sphere (0 : EuclideanSpace ℂ (Fin n)) 1 ↦
          WithLp.toLp 2 (fun i : Fin n ↦ ‖(u : EuclideanSpace ℂ (Fin n)) i‖ ^ 2)) =
      dirichletMeasure (fun _ : Fin n ↦ (1 : ℝ)) := by
  let f₁ : sphere (0 : EuclideanSpace ℂ (Fin n)) 1 →
      sphere (0 : EuclideanSpace ℝ (Fin n × Fin 2)) 1 :=
    Subtype.map (complexToRealIso n) fun x hx ↦ by simpa using hx
  let f₂ : sphere (0 : EuclideanSpace ℝ (Fin n × Fin 2)) 1 → EuclideanSpace ℝ (Fin n × Fin 2) :=
    fun u ↦ WithLp.toLp 2 fun p ↦ (u.val p) ^ 2
  let f₃ : EuclideanSpace ℝ (Fin n × Fin 2) → EuclideanSpace ℝ (Fin n) :=
    TauCeti.euclideanFiberSum Prod.fst
  have hf₁ : Measurable f₁ := (complexToRealIso n).continuous.measurable.subtype_map _
  have hf₂ : Measurable f₂ := by fun_prop
  have hf₃ : Measurable f₃ := TauCeti.measurable_euclideanFiberSum Prod.fst
  have hcomp : f₃ ∘ f₂ ∘ f₁ =
      fun u : sphere (0 : EuclideanSpace ℂ (Fin n)) 1 ↦
        WithLp.toLp 2 (fun i : Fin n ↦ ‖(u : EuclideanSpace ℂ (Fin n)) i‖ ^ 2) := by
    ext u i
    simp only [Function.comp_apply, f₃, f₂, f₁, TauCeti.euclideanFiberSum_apply,
      Subtype.map_coe, complexToRealIso_apply]
    rw [Finset.sum_filter, Fintype.sum_prod_type]
    simp only [Fin.sum_univ_two, Fin.isValue, ↓reduceIte, one_ne_zero]
    rw [Finset.sum_add_distrib]
    simp [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, sq]
  have hsurj : Function.Surjective (Prod.fst : Fin n × Fin 2 → Fin n) := fun i ↦ ⟨(i, 0), rfl⟩
  have hparam : (fun j : Fin n ↦ ∑ p : Fin n × Fin 2 with p.1 = j, (1 / 2 : ℝ)) =
      fun _ ↦ (1 : ℝ) := by
    ext j
    rw [Finset.sum_filter, Fintype.sum_prod_type]
    simp
  rw [← hcomp, ← Measure.map_map hf₃ (hf₂.comp hf₁), ← Measure.map_map hf₂ hf₁]
  have h1 : (uniformSphereMeasure (EuclideanSpace ℂ (Fin n))).map f₁ =
      uniformSphereMeasure (EuclideanSpace ℝ (Fin n × Fin 2)) :=
    (complexToRealIso n).map_uniformSphereMeasure
  have h2 : (uniformSphereMeasure (EuclideanSpace ℝ (Fin n × Fin 2))).map f₂ =
      dirichletMeasure (fun _ : Fin n × Fin 2 ↦ (1 / 2 : ℝ)) :=
    map_sq_uniformSphereMeasure
  have h3 : (dirichletMeasure (fun _ : Fin n × Fin 2 ↦ (1 / 2 : ℝ))).map f₃ =
      dirichletMeasure (fun _ : Fin n ↦ (1 : ℝ)) := by
    rw [← hparam]
    exact map_euclideanFiberSum_dirichletMeasure hsurj fun _ ↦ by norm_num
  rw [h1, h2, h3]

/-! ### Phase Rotation and Unitary Invariance -/

/-- Coordinatewise phase rotation on `EuclideanSpace ℂ (Fin n)` multiplying the `i`-th
coordinate by `exp (I * θ i)`, as a `ℂ`-linear isometric equivalence. -/
def phaseRotationLinearIsometryEquiv {n : ℕ} (θ : Fin n → ℝ) :
    EuclideanSpace ℂ (Fin n) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin n) where
  toFun x := WithLp.toLp 2 fun i ↦ Complex.exp (Complex.I * (θ i : ℂ)) * x i
  invFun x := WithLp.toLp 2 fun i ↦ Complex.exp (-Complex.I * (θ i : ℂ)) * x i
  map_add' x y := by
    ext i
    simp [mul_add]
  map_smul' c x := by
    ext i
    simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring
  left_inv x := by
    ext i
    simp [← mul_assoc, ← Complex.exp_add]
  right_inv x := by
    ext i
    simp [← mul_assoc, ← Complex.exp_add]
  norm_map' x := by
    change ‖WithLp.toLp 2 (fun i ↦ Complex.exp (Complex.I * (θ i : ℂ)) * x i)‖ = ‖x‖
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [norm_mul, Complex.norm_exp_I_mul_ofReal, one_mul]

/-- Definitional expansion of `phaseRotationLinearIsometryEquiv`. -/
theorem phaseRotationLinearIsometryEquiv_def {n : ℕ} (θ : Fin n → ℝ)
    (x : EuclideanSpace ℂ (Fin n)) :
    phaseRotationLinearIsometryEquiv θ x =
      WithLp.toLp 2 fun i ↦ Complex.exp (Complex.I * (θ i : ℂ)) * x i := by
  rw [phaseRotationLinearIsometryEquiv]
  rfl

@[simp, grind =]
theorem phaseRotationLinearIsometryEquiv_apply {n : ℕ} (θ : Fin n → ℝ)
    (x : EuclideanSpace ℂ (Fin n)) (i : Fin n) :
    phaseRotationLinearIsometryEquiv θ x i = Complex.exp (Complex.I * (θ i : ℂ)) * x i := by
  rw [phaseRotationLinearIsometryEquiv_def]

@[simp, grind =]
theorem phaseRotationLinearIsometryEquiv_symm_apply {n : ℕ} (θ : Fin n → ℝ)
    (x : EuclideanSpace ℂ (Fin n)) (i : Fin n) :
    (phaseRotationLinearIsometryEquiv θ).symm x i =
      Complex.exp (-Complex.I * (θ i : ℂ)) * x i := by
  rw [phaseRotationLinearIsometryEquiv]
  rfl

/-- Rotating by zero angles is the identity linear isometric equivalence. -/
@[simp]
theorem phaseRotationLinearIsometryEquiv_zero (n : ℕ) :
    phaseRotationLinearIsometryEquiv (0 : Fin n → ℝ) =
      LinearIsometryEquiv.refl ℂ (EuclideanSpace ℂ (Fin n)) := by
  ext x i
  simp

/-- The inverse of a phase rotation negates the rotation angles. -/
theorem phaseRotationLinearIsometryEquiv_symm {n : ℕ} (θ : Fin n → ℝ) :
    (phaseRotationLinearIsometryEquiv θ).symm = phaseRotationLinearIsometryEquiv (-θ) := by
  ext x i
  simp [neg_mul]

/-- Composing two coordinatewise phase rotations adds their angles. -/
@[simp]
theorem phaseRotationLinearIsometryEquiv_trans {n : ℕ} (θ₁ θ₂ : Fin n → ℝ) :
    (phaseRotationLinearIsometryEquiv θ₁).trans (phaseRotationLinearIsometryEquiv θ₂) =
      phaseRotationLinearIsometryEquiv (θ₁ + θ₂) := by
  ext x i
  simp [← mul_assoc, ← Complex.exp_add, mul_add, add_comm]

/-- The uniform sphere measure on `EuclideanSpace ℂ (Fin n)` is invariant under coordinatewise
phase rotations. -/
theorem map_phaseRotation_uniformSphereMeasure {n : ℕ} (θ : Fin n → ℝ) :
    (uniformSphereMeasure (EuclideanSpace ℂ (Fin n))).map
        (Subtype.map (phaseRotationLinearIsometryEquiv θ) fun x hx ↦ by simpa using hx) =
      uniformSphereMeasure (EuclideanSpace ℂ (Fin n)) := by
  have h := ((phaseRotationLinearIsometryEquiv θ).restrictScalars ℝ).map_uniformSphereMeasure
  exact h

/-- The uniform sphere measure on `EuclideanSpace ℂ (Fin n)` is invariant under the action of
`Matrix.unitaryGroup (Fin n) ℂ` via `Matrix.UnitaryGroup.toLinearIsometryEquiv`. -/
theorem map_unitary_uniformSphereMeasure {n : ℕ} (U : Matrix.unitaryGroup (Fin n) ℂ) :
    (uniformSphereMeasure (EuclideanSpace ℂ (Fin n))).map
        (fun x : sphere (0 : EuclideanSpace ℂ (Fin n)) 1 ↦
          Matrix.UnitaryGroup.toLinearIsometryEquiv U • x) =
      uniformSphereMeasure (EuclideanSpace ℂ (Fin n)) := by
  have h :=
    ((Matrix.UnitaryGroup.toLinearIsometryEquiv U).restrictScalars ℝ).map_uniformSphereMeasure
  have hfn :
      (fun x : sphere (0 : EuclideanSpace ℂ (Fin n)) 1 ↦
          Matrix.UnitaryGroup.toLinearIsometryEquiv U • x) =
        Subtype.map ((Matrix.UnitaryGroup.toLinearIsometryEquiv U).restrictScalars ℝ)
          fun x hx ↦ by
            simpa only [mem_sphere_zero_iff_norm, LinearIsometryEquiv.restrictScalars_apply,
              LinearIsometryEquiv.norm_map] using hx := by
    ext x i
    simp [LinearIsometryEquiv.coe_smul_unitSphere]
  rw [hfn]
  exact h

/-! ### Complex Unit-Sphere Monomial Moments -/

/-- Every product of squared-modulus powers is integrable with respect to the uniform complex
sphere measure. -/
theorem integrable_prod_norm_sq_pow_uniformSphereMeasure_complex {n : ℕ} (m : Fin n → ℕ) :
    Integrable
      (fun u : sphere (0 : EuclideanSpace ℂ (Fin n)) 1 ↦
        ∏ i : Fin n, ‖(u : EuclideanSpace ℂ (Fin n)) i‖ ^ (2 * m i))
      (uniformSphereMeasure (EuclideanSpace ℂ (Fin n))) := by
  refine Integrable.of_bound (by fun_prop) 1 (Filter.Eventually.of_forall fun u ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (Finset.prod_nonneg fun i _ ↦ by positivity)]
  refine Finset.prod_le_one₀ (fun i _ ↦ by positivity) fun i _ ↦ ?_
  have hi : ‖(u : EuclideanSpace ℂ (Fin n)) i‖ ≤ 1 := by
    calc
      ‖(u : EuclideanSpace ℂ (Fin n)) i‖ ≤ ‖(u : EuclideanSpace ℂ (Fin n))‖ :=
        PiLp.norm_apply_le _ i
      _ = 1 := mem_sphere_zero_iff_norm.mp u.property
  exact pow_le_one₀ (norm_nonneg _) hi

private lemma gamma_nat_div_gamma_add_nat_eq_inv_ascFactorial {n : ℕ} (hn : 0 < n) (M : ℕ) :
    Real.Gamma (n : ℝ) / Real.Gamma ((n : ℝ) + M) = 1 / (n.ascFactorial M : ℝ) := by
  have hn1 : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by
    rw [← Nat.cast_one (R := ℝ), ← Nat.cast_add, Nat.sub_add_cancel hn]
  have hnM1 : ((n + M - 1 : ℕ) : ℝ) + 1 = (n : ℝ) + M := by
    rw [← Nat.cast_one (R := ℝ), ← Nat.cast_add, Nat.sub_add_cancel (by omega), Nat.cast_add]
  nth_rw 1 [← hn1]
  rw [Real.Gamma_nat_eq_factorial (n - 1), ← hnM1,
    Real.Gamma_nat_eq_factorial (n + M - 1), ← Nat.factorial_mul_ascFactorial' n M hn,
    Nat.cast_mul]
  have hfac : ((n - 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (n - 1).factorial_ne_zero
  have hasc : (n.ascFactorial M : ℝ) ≠ 0 := by
    have : 0 < n.ascFactorial M := by
      rw [Nat.ascFactorial_eq_prod_range]
      exact Finset.prod_pos fun j _ ↦ by omega
    exact Nat.cast_ne_zero.mpr this.ne'
  field_simp

/-- **Complex sphere squared-modulus monomial moments (rising-factorial form)**: for `n > 0` and
`m : Fin n → ℕ`,
`∫ u, ∏ i, ‖u i‖ ^ (2 * m i) = (∏ i, (m i)!) / (ascPochhammer ℝ (∑ i, m i)).eval n`. -/
theorem integral_prod_norm_sq_pow_uniformSphereMeasure_complex {n : ℕ} (hn : 0 < n)
    (m : Fin n → ℕ) :
    ∫ u : sphere (0 : EuclideanSpace ℂ (Fin n)) 1,
        (∏ i : Fin n, ‖(u : EuclideanSpace ℂ (Fin n)) i‖ ^ (2 * m i))
      ∂uniformSphereMeasure (EuclideanSpace ℂ (Fin n)) =
      (∏ i : Fin n, ((m i).factorial : ℝ)) /
        ((ascPochhammer ℝ (∑ i, m i)).eval (n : ℝ)) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let f : sphere (0 : EuclideanSpace ℂ (Fin n)) 1 → EuclideanSpace ℝ (Fin n) :=
    fun u ↦ WithLp.toLp 2 (fun i : Fin n ↦ ‖(u : EuclideanSpace ℂ (Fin n)) i‖ ^ 2)
  let g : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ ∏ i : Fin n, (x i) ^ m i
  have hcomp : (fun u : sphere (0 : EuclideanSpace ℂ (Fin n)) 1 ↦
      ∏ i : Fin n, ‖(u : EuclideanSpace ℂ (Fin n)) i‖ ^ (2 * m i)) = g ∘ f := by
    ext u
    simp only [Function.comp_apply, g, f, pow_mul]
  have him : ∫ x, g x ∂((uniformSphereMeasure (EuclideanSpace ℂ (Fin n))).map f) =
      ∫ u, (g ∘ f) u ∂uniformSphereMeasure (EuclideanSpace ℂ (Fin n)) :=
    integral_map (by fun_prop) (by fun_prop)
  rw [hcomp, ← him, map_normSq_uniformSphereMeasure_complex n,
    integral_prod_pow_dirichletMeasure (fun _ ↦ zero_lt_one) m]
  have hsum1 : ∑ _i : Fin n, (1 : ℝ) = (n : ℝ) := by simp
  have hsum_m : ∑ i : Fin n, (m i : ℝ) = ((∑ i : Fin n, m i : ℕ) : ℝ) := by
    push_cast
    rfl
  have hprod_gamma :
      ∏ i : Fin n, Real.Gamma (1 + (m i : ℝ)) / Real.Gamma 1 =
        ∏ i : Fin n, ((m i).factorial : ℝ) := by
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [add_comm, Real.Gamma_nat_eq_factorial, Real.Gamma_one, div_one]
  rw [hsum1, hsum_m, hprod_gamma, gamma_nat_div_gamma_add_nat_eq_inv_ascFactorial hn,
    ascPochhammer_nat_eq_natCast_ascFactorial ℝ n (∑ i, m i), one_div_mul_eq_div]

/-- **Complex sphere squared-modulus monomial moments (`Nat.ascFactorial` form)**: for `n > 0`
and `m : Fin n → ℕ`,
`∫ u, ∏ i, ‖u i‖ ^ (2 * m i) = (∏ i, (m i)!) / n.ascFactorial (∑ i, m i)`. -/
theorem integral_prod_norm_sq_pow_uniformSphereMeasure_complex_eq_div_ascFactorial {n : ℕ}
    (hn : 0 < n) (m : Fin n → ℕ) :
    ∫ u : sphere (0 : EuclideanSpace ℂ (Fin n)) 1,
        (∏ i : Fin n, ‖(u : EuclideanSpace ℂ (Fin n)) i‖ ^ (2 * m i))
      ∂uniformSphereMeasure (EuclideanSpace ℂ (Fin n)) =
      (∏ i : Fin n, ((m i).factorial : ℝ)) / (n.ascFactorial (∑ i, m i) : ℝ) := by
  rw [integral_prod_norm_sq_pow_uniformSphereMeasure_complex hn m,
    ascPochhammer_nat_eq_natCast_ascFactorial ℝ n (∑ i, m i)]

/-- **Complex sphere squared-modulus monomial moments (range-product form)**: for `n > 0` and
`m : Fin n → ℕ`,
`∫ u, ∏ i, ‖u i‖ ^ (2 * m i) = (∏ i, (m i)!) / ∏ j ∈ Finset.range (∑ i, m i), (n + j)`. -/
theorem integral_prod_norm_sq_pow_uniformSphereMeasure_complex_eq_div_prod {n : ℕ}
    (hn : 0 < n) (m : Fin n → ℕ) :
    ∫ u : sphere (0 : EuclideanSpace ℂ (Fin n)) 1,
        (∏ i : Fin n, ‖(u : EuclideanSpace ℂ (Fin n)) i‖ ^ (2 * m i))
      ∂uniformSphereMeasure (EuclideanSpace ℂ (Fin n)) =
      (∏ i : Fin n, ((m i).factorial : ℝ)) /
        (∏ j ∈ Finset.range (∑ i, m i), ((n : ℝ) + j)) := by
  rw [integral_prod_norm_sq_pow_uniformSphereMeasure_complex_eq_div_ascFactorial hn m,
    Nat.ascFactorial_eq_prod_range]
  push_cast
  rfl

/-- Complex-valued integral of squared-modulus monomials on the complex unit sphere. -/
theorem integral_ofReal_prod_norm_sq_pow_uniformSphereMeasure_complex {n : ℕ} (hn : 0 < n)
    (m : Fin n → ℕ) :
    ∫ u : sphere (0 : EuclideanSpace ℂ (Fin n)) 1,
        ((∏ i : Fin n, ‖(u : EuclideanSpace ℂ (Fin n)) i‖ ^ (2 * m i) : ℝ) : ℂ)
      ∂uniformSphereMeasure (EuclideanSpace ℂ (Fin n)) =
      (∏ i : Fin n, ((m i).factorial : ℂ)) /
        ((ascPochhammer ℂ (∑ i, m i)).eval (n : ℂ)) := by
  rw [integral_complex_ofReal,
    integral_prod_norm_sq_pow_uniformSphereMeasure_complex_eq_div_ascFactorial hn m,
    ascPochhammer_nat_eq_natCast_ascFactorial ℂ n (∑ i, m i)]
  push_cast
  rfl

/-- Every complex sphere monomial `∏ i, (u i) ^ m i * conj ((u i) ^ l i)` is integrable against
`uniformSphereMeasure`. -/
theorem integrable_prod_pow_mul_conj_pow_uniformSphereMeasure_complex {n : ℕ} (m l : Fin n → ℕ) :
    Integrable
      (fun u : sphere (0 : EuclideanSpace ℂ (Fin n)) 1 ↦
        ∏ i : Fin n,
          ((u : EuclideanSpace ℂ (Fin n)) i) ^ m i *
            starRingEnd ℂ (((u : EuclideanSpace ℂ (Fin n)) i) ^ l i))
      (uniformSphereMeasure (EuclideanSpace ℂ (Fin n))) := by
  refine Integrable.of_bound (by fun_prop) 1 (Filter.Eventually.of_forall fun u ↦ ?_)
  rw [norm_prod]
  refine Finset.prod_le_one₀ (fun i _ ↦ norm_nonneg _) fun i _ ↦ ?_
  rw [norm_mul, Complex.norm_conj, norm_pow, norm_pow]
  have hi : ‖(u : EuclideanSpace ℂ (Fin n)) i‖ ≤ 1 := by
    calc
      ‖(u : EuclideanSpace ℂ (Fin n)) i‖ ≤ ‖(u : EuclideanSpace ℂ (Fin n))‖ :=
        PiLp.norm_apply_le _ i
      _ = 1 := mem_sphere_zero_iff_norm.mp u.property
  have h1 : ‖(u : EuclideanSpace ℂ (Fin n)) i‖ ^ m i ≤ 1 := pow_le_one₀ (norm_nonneg _) hi
  have h2 : ‖(u : EuclideanSpace ℂ (Fin n)) i‖ ^ l i ≤ 1 := pow_le_one₀ (norm_nonneg _) hi
  calc
    ‖(u : EuclideanSpace ℂ (Fin n)) i‖ ^ m i * ‖(u : EuclideanSpace ℂ (Fin n)) i‖ ^ l i ≤
        1 * 1 := mul_le_mul h1 h2 (pow_nonneg (norm_nonneg _) _) zero_le_one
    _ = 1 := one_mul 1

/-- **General complex sphere monomial moments (Collins–Matsumoto)**: for `n > 0` and
`m, l : Fin n → ℕ`,
`∫ u, ∏ i, (u i) ^ m i * conj ((u i) ^ l i) =`
`if m = l then (∏ i, (m i)!) / n^(↑∑ i, m i) else 0`. -/
theorem integral_prod_pow_mul_conj_pow_uniformSphereMeasure_complex {n : ℕ} (hn : 0 < n)
    (m l : Fin n → ℕ) :
    ∫ u : sphere (0 : EuclideanSpace ℂ (Fin n)) 1,
        (∏ i : Fin n,
          ((u : EuclideanSpace ℂ (Fin n)) i) ^ m i *
            starRingEnd ℂ (((u : EuclideanSpace ℂ (Fin n)) i) ^ l i))
      ∂uniformSphereMeasure (EuclideanSpace ℂ (Fin n)) =
      if m = l then
        (∏ i : Fin n, ((m i).factorial : ℂ)) /
          ((ascPochhammer ℂ (∑ i, m i)).eval (n : ℂ))
      else 0 := by
  classical
  by_cases hml : m = l
  · subst hml
    simp only [↓reduceIte]
    have heq :
        (fun u : sphere (0 : EuclideanSpace ℂ (Fin n)) 1 ↦
          ∏ i : Fin n,
            ((u : EuclideanSpace ℂ (Fin n)) i) ^ m i *
              starRingEnd ℂ (((u : EuclideanSpace ℂ (Fin n)) i) ^ m i)) =
          fun u : sphere (0 : EuclideanSpace ℂ (Fin n)) 1 ↦
            ((∏ i : Fin n, ‖(u : EuclideanSpace ℂ (Fin n)) i‖ ^ (2 * m i) : ℝ) : ℂ) := by
      ext u
      rw [Complex.ofReal_prod]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [map_pow, ← mul_pow, Complex.mul_conj, Complex.normSq_eq_norm_sq, ← Complex.ofReal_pow,
        ← pow_mul]
    rw [heq]
    exact integral_ofReal_prod_norm_sq_pow_uniformSphereMeasure_complex hn m
  · rw [ite_eq_right hml]
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hml
    let θ : Fin n → ℝ := Pi.single i₀ (Real.pi / ((m i₀ : ℝ) - (l i₀ : ℝ)))
    let g : sphere (0 : EuclideanSpace ℂ (Fin n)) 1 → sphere (0 : EuclideanSpace ℂ (Fin n)) 1 :=
      Subtype.map (phaseRotationLinearIsometryEquiv θ) fun x hx ↦ by simpa using hx
    let F : sphere (0 : EuclideanSpace ℂ (Fin n)) 1 → ℂ := fun u ↦
      ∏ i : Fin n,
        ((u : EuclideanSpace ℂ (Fin n)) i) ^ m i *
          starRingEnd ℂ (((u : EuclideanSpace ℂ (Fin n)) i) ^ l i)
    have hdiff : ((m i₀ : ℝ) - (l i₀ : ℝ)) ≠ 0 := by
      intro h0
      exact hi₀ (Nat.cast_injective (sub_eq_zero.mp h0))
    have hphase_i₀ :
        Complex.exp (Complex.I * (θ i₀ : ℂ)) ^ m i₀ *
          (starRingEnd ℂ (Complex.exp (Complex.I * (θ i₀ : ℂ)))) ^ l i₀ = -1 := by
      have hconj :
          starRingEnd ℂ (Complex.exp (Complex.I * (θ i₀ : ℂ))) =
            Complex.exp (-Complex.I * (θ i₀ : ℂ)) := by
        rw [← Complex.exp_conj]
        simp
      rw [hconj, ← Complex.exp_natCast_mul, ← Complex.exp_natCast_mul, ← Complex.exp_add]
      have harg :
          (m i₀ : ℂ) * (Complex.I * (θ i₀ : ℂ)) + (l i₀ : ℂ) * (-Complex.I * (θ i₀ : ℂ)) =
            (Real.pi : ℂ) * Complex.I := by
        simp only [θ, Pi.single_eq_same, Complex.ofReal_div, Complex.ofReal_sub,
          Complex.ofReal_natCast]
        have hdiffC : ((m i₀ : ℂ) - (l i₀ : ℂ)) ≠ 0 := by
          exact_mod_cast hdiff
        field_simp
        ring
      rw [harg, Complex.exp_pi_mul_I]
    have hFg : ∀ u : sphere (0 : EuclideanSpace ℂ (Fin n)) 1, F (g u) = -F u := by
      intro u
      have hterm : ∀ i : Fin n,
          ((g u : EuclideanSpace ℂ (Fin n)) i) ^ m i *
              starRingEnd ℂ (((g u : EuclideanSpace ℂ (Fin n)) i) ^ l i) =
            (if i = i₀ then -1 else 1) *
              (((u : EuclideanSpace ℂ (Fin n)) i) ^ m i *
                starRingEnd ℂ (((u : EuclideanSpace ℂ (Fin n)) i) ^ l i)) := by
        intro i
        by_cases hi : i = i₀
        · subst hi
          simp only [g, Subtype.map_coe, phaseRotationLinearIsometryEquiv_apply, ↓reduceIte]
          rw [mul_pow, mul_pow, map_mul]
          nth_rw 1 [map_pow]
          calc
            Complex.exp (Complex.I * (θ i : ℂ)) ^ m i *
                ((u : EuclideanSpace ℂ (Fin n)) i) ^ m i *
                ((starRingEnd ℂ (Complex.exp (Complex.I * (θ i : ℂ)))) ^ l i *
                  starRingEnd ℂ (((u : EuclideanSpace ℂ (Fin n)) i) ^ l i)) =
                (Complex.exp (Complex.I * (θ i : ℂ)) ^ m i *
                  (starRingEnd ℂ (Complex.exp (Complex.I * (θ i : ℂ)))) ^ l i) *
                  (((u : EuclideanSpace ℂ (Fin n)) i) ^ m i *
                    starRingEnd ℂ (((u : EuclideanSpace ℂ (Fin n)) i) ^ l i)) := by ring
            _ = -1 * (((u : EuclideanSpace ℂ (Fin n)) i) ^ m i *
                  starRingEnd ℂ (((u : EuclideanSpace ℂ (Fin n)) i) ^ l i)) := by
                rw [hphase_i₀]
        · simp [g, θ, hi]
      calc
        F (g u) = ∏ i : Fin n, (if i = i₀ then (-1 : ℂ) else 1) *
            (((u : EuclideanSpace ℂ (Fin n)) i) ^ m i *
              starRingEnd ℂ (((u : EuclideanSpace ℂ (Fin n)) i) ^ l i)) :=
          Finset.prod_congr rfl fun i _ ↦ hterm i
        _ = (∏ i : Fin n, if i = i₀ then (-1 : ℂ) else 1) * F u := by
          rw [Finset.prod_mul_distrib]
        _ = -F u := by
          simp
    have hmap : (uniformSphereMeasure (EuclideanSpace ℂ (Fin n))).map g =
        uniformSphereMeasure (EuclideanSpace ℂ (Fin n)) :=
      map_phaseRotation_uniformSphereMeasure θ
    have hint : ∫ u, F u ∂uniformSphereMeasure (EuclideanSpace ℂ (Fin n)) =
        ∫ u, F (g u) ∂uniformSphereMeasure (EuclideanSpace ℂ (Fin n)) := by
      nth_rw 1 [← hmap]
      exact integral_map ((phaseRotationLinearIsometryEquiv θ).continuous.measurable.subtype_map
        _).aemeasurable (by fun_prop)
    have hneg : ∫ u, F (g u) ∂uniformSphereMeasure (EuclideanSpace ℂ (Fin n)) =
        -∫ u, F u ∂uniformSphereMeasure (EuclideanSpace ℂ (Fin n)) := by
      simp_rw [hFg, integral_neg]
    have hsum0 : (∫ u, F u ∂uniformSphereMeasure (EuclideanSpace ℂ (Fin n))) +
        ∫ u, F u ∂uniformSphereMeasure (EuclideanSpace ℂ (Fin n)) = 0 := by
      nth_rw 1 [hint, hneg]
      exact neg_add_cancel _
    rw [← two_mul, mul_eq_zero] at hsum0
    exact hsum0.resolve_left two_ne_zero

/-- General complex sphere monomial moments expressed with `Nat.ascFactorial`. -/
theorem integral_prod_pow_mul_conj_pow_uniformSphereMeasure_complex_eq_div_ascFactorial {n : ℕ}
    (hn : 0 < n) (m l : Fin n → ℕ) :
    ∫ u : sphere (0 : EuclideanSpace ℂ (Fin n)) 1,
        (∏ i : Fin n,
          ((u : EuclideanSpace ℂ (Fin n)) i) ^ m i *
            starRingEnd ℂ (((u : EuclideanSpace ℂ (Fin n)) i) ^ l i))
      ∂uniformSphereMeasure (EuclideanSpace ℂ (Fin n)) =
      if m = l then
        (∏ i : Fin n, ((m i).factorial : ℂ)) / (n.ascFactorial (∑ i, m i) : ℂ)
      else 0 := by
  rw [integral_prod_pow_mul_conj_pow_uniformSphereMeasure_complex hn m l,
    ascPochhammer_nat_eq_natCast_ascFactorial ℂ n (∑ i, m i)]

/-- General complex sphere monomial moments expressed as a range product. -/
theorem integral_prod_pow_mul_conj_pow_uniformSphereMeasure_complex_eq_div_prod {n : ℕ}
    (hn : 0 < n) (m l : Fin n → ℕ) :
    ∫ u : sphere (0 : EuclideanSpace ℂ (Fin n)) 1,
        (∏ i : Fin n,
          ((u : EuclideanSpace ℂ (Fin n)) i) ^ m i *
            starRingEnd ℂ (((u : EuclideanSpace ℂ (Fin n)) i) ^ l i))
      ∂uniformSphereMeasure (EuclideanSpace ℂ (Fin n)) =
      if m = l then
        (∏ i : Fin n, ((m i).factorial : ℂ)) /
          (∏ j ∈ Finset.range (∑ i, m i), ((n : ℂ) + j))
      else 0 := by
  rw [integral_prod_pow_mul_conj_pow_uniformSphereMeasure_complex_eq_div_ascFactorial hn m l,
    Nat.ascFactorial_eq_prod_range]
  push_cast
  rfl

/-! ### Almost-Sure Coordinate Bounds and Null-Singleton Property -/

private lemma measure_singleton_uniformSphereMeasure_complex {n : ℕ} (hn : 1 ≤ n)
    (p : sphere (0 : EuclideanSpace ℂ (Fin n)) 1) :
    uniformSphereMeasure (EuclideanSpace ℂ (Fin n)) {p} = 0 := by
  have hp0 : (p : EuclideanSpace ℂ (Fin n)) ≠ 0 := ne_zero_of_mem_sphere one_ne_zero p
  have _ : Nontrivial (EuclideanSpace ℂ (Fin n)) := ⟨⟨p.val, 0, hp0⟩⟩
  have hpi : IsProbabilityMeasure (uniformSphereMeasure (EuclideanSpace ℂ (Fin n))) :=
    inferInstance
  have _ : NeZero n := ⟨Nat.pos_iff_ne_zero.mp hn⟩
  let μ := uniformSphereMeasure (EuclideanSpace ℂ (Fin n))
  have hbound : ∀ N : ℕ, ((N + 1 : ℕ) : ℝ≥0∞) * μ {p} ≤ 1 := by
    intro N
    let θ : ℕ → Fin n → ℝ := fun k _ ↦ 2 * Real.pi * k / (N + 1 : ℝ)
    let rot : ℕ → sphere (0 : EuclideanSpace ℂ (Fin n)) 1 →
        sphere (0 : EuclideanSpace ℂ (Fin n)) 1 :=
      fun k ↦ Subtype.map (phaseRotationLinearIsometryEquiv (θ k)) fun x hx ↦ by simpa using hx
    let pts : ℕ → sphere (0 : EuclideanSpace ℂ (Fin n)) 1 := fun k ↦ rot k p
    have hinj : Set.InjOn pts ↑(Finset.range (N + 1)) := by
      intro a ha b hb hab
      rw [Finset.coe_range, Set.mem_Iio] at ha hb
      have hcoe : (pts a : EuclideanSpace ℂ (Fin n)) = (pts b : EuclideanSpace ℂ (Fin n)) :=
        congrArg Subtype.val hab
      have hsmul : ∀ k, (pts k : EuclideanSpace ℂ (Fin n)) =
          Complex.exp (Complex.I * (2 * Real.pi * k / (N + 1 : ℝ) : ℝ)) •
            (p : EuclideanSpace ℂ (Fin n)) := by
        intro k
        ext i
        simp [pts, rot, θ]
      rw [hsmul a, hsmul b] at hcoe
      have hexp := smul_left_injective ℂ hp0 hcoe
      rw [Complex.exp_eq_exp_iff_exists_int] at hexp
      obtain ⟨z, hz⟩ := hexp
      have him := congrArg Complex.im hz
      simp only [Complex.add_im, Complex.mul_im, Complex.mul_re, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.intCast_re, Complex.intCast_im,
        Complex.re_ofNat, Complex.im_ofNat, zero_mul, add_zero, one_mul, mul_zero,
        mul_one, sub_zero] at him
      have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
      have hN1R : (N : ℝ) + 1 ≠ 0 := by positivity
      have hre : (a : ℝ) / (N + 1 : ℝ) = (b : ℝ) / (N + 1 : ℝ) + z := by
        have him' : (2 * Real.pi) * ((a : ℝ) / (N + 1 : ℝ)) =
            (2 * Real.pi) * ((b : ℝ) / (N + 1 : ℝ) + z) := by
          linear_combination him
        exact mul_left_cancel₀ h2pi him'
      have hZ : (a : ℤ) = (b : ℤ) + z * ((N : ℤ) + 1) := by
        have hR : (a : ℝ) = (b : ℝ) + (z : ℝ) * ((N : ℝ) + 1) := by
          have := congrArg (fun t : ℝ ↦ t * ((N : ℝ) + 1)) hre
          field_simp [hN1R] at this
          linarith
        exact_mod_cast hR
      have haZ : (a : ℤ) < (N : ℤ) + 1 := by omega
      have hbZ : (b : ℤ) < (N : ℤ) + 1 := by omega
      have hz0 : z = 0 := by
        by_contra hzne
        rcases lt_or_gt_of_ne hzne with hlt | hgt
        · have : z ≤ -1 := by omega
          nlinarith
        · have : 1 ≤ z := by omega
          nlinarith
      rw [hz0, zero_mul, add_zero] at hZ
      exact Nat.cast_injective hZ
    have hmass : ∀ k, μ {pts k} = μ {p} := by
      intro k
      have hinv : (Subtype.map (phaseRotationLinearIsometryEquiv (-θ k))
            fun x hx ↦ by simpa using hx) ⁻¹' {p} = {pts k} := by
        ext x
        simp only [mem_preimage, mem_singleton_iff, Subtype.ext_iff, Subtype.map_coe]
        constructor
        · intro hx
          have happly := congrArg (phaseRotationLinearIsometryEquiv (θ k)) hx
          simpa [pts, rot, ← phaseRotationLinearIsometryEquiv_symm] using happly
        · intro hx
          rw [hx]
          simp [pts, rot, ← phaseRotationLinearIsometryEquiv_symm]
      rw [← hinv, ← Measure.map_apply
        ((phaseRotationLinearIsometryEquiv (-θ k)).continuous.measurable.subtype_map _)
        (measurableSet_singleton p), map_phaseRotation_uniformSphereMeasure]
    have hdisj :
        (Finset.range (N + 1) : Set ℕ).PairwiseDisjoint fun k ↦ ({pts k} : Set _) := by
      intro a ha b hb hab
      rw [Function.onFun, Set.disjoint_singleton]
      exact fun h ↦ hab (hinj ha hb h)
    calc
      ((N + 1 : ℕ) : ℝ≥0∞) * μ {p} = ∑ _k ∈ Finset.range (N + 1), μ {p} := by
        simp [Finset.sum_const, nsmul_eq_mul]
      _ = ∑ k ∈ Finset.range (N + 1), μ {pts k} := Finset.sum_congr rfl fun k _ ↦ (hmass k).symm
      _ = μ (⋃ k ∈ Finset.range (N + 1), {pts k}) := by
        rw [measure_biUnion_finset hdisj fun k _ ↦ measurableSet_singleton _]
      _ ≤ μ univ := measure_mono (subset_univ _)
      _ = 1 := hpi.measure_univ
  by_contra hne
  have hle : μ {p} ≤ 1 := (measure_mono (subset_univ _)).trans_eq hpi.measure_univ
  have hne_top : μ {p} ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hle
  have hpos : 0 < (μ {p}).toReal := ENNReal.toReal_pos hne hne_top
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / (μ {p}).toReal)
  have hN' : ((N + 1 : ℕ) : ℝ) * (μ {p}).toReal ≤ 1 := by
    have hb := ENNReal.toReal_mono ENNReal.one_ne_top (hbound N)
    rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_one] at hb
    exact hb
  have hlt : 1 < (N : ℝ) * (μ {p}).toReal := (div_lt_iff₀ hpos).mp hN
  have hNle : (N : ℝ) * (μ {p}).toReal ≤ ((N + 1 : ℕ) : ℝ) * (μ {p}).toReal := by
    gcongr
    simp
  linarith

/-- Every singleton on the complex unit sphere has uniform measure zero. -/
theorem nullSingletonClass_uniformSphereMeasure_complex (n : ℕ) :
    NullSingletonClass (uniformSphereMeasure (EuclideanSpace ℂ (Fin n))) where
  measure_singleton p := by
    rcases eq_or_ne n 0 with rfl | hn
    · exact isEmptyElim p
    · exact measure_singleton_uniformSphereMeasure_complex (Nat.pos_of_ne_zero hn) p

/-- For `2 ≤ n`, every coordinate of a uniform point on the unit sphere of
`EuclideanSpace ℂ (Fin n)` almost surely has norm strictly less than `1`. -/
theorem ae_norm_apply_lt_one_uniformSphereMeasure_complex {n : ℕ} (hn : 2 ≤ n) (i : Fin n) :
    ∀ᵐ (u : sphere (0 : EuclideanSpace ℂ (Fin n)) 1)
        ∂uniformSphereMeasure (EuclideanSpace ℂ (Fin n)),
      ‖(u : EuclideanSpace ℂ (Fin n)) i‖ < 1 := by
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
  obtain ⟨j, hj⟩ := exists_ne i
  let f : sphere (0 : EuclideanSpace ℂ (Fin n)) 1 → EuclideanSpace ℝ (Fin n) :=
    fun u ↦ WithLp.toLp 2 (fun k : Fin n ↦ ‖(u : EuclideanSpace ℂ (Fin n)) k‖ ^ 2)
  have hmap : (uniformSphereMeasure (EuclideanSpace ℂ (Fin n))).map f =
      dirichletMeasure (fun _ : Fin n ↦ (1 : ℝ)) :=
    map_normSq_uniformSphereMeasure_complex n
  have hae_dir : ∀ᵐ x ∂dirichletMeasure (fun _ : Fin n ↦ (1 : ℝ)), x i < 1 := by
    filter_upwards [ae_pos_dirichletMeasure (a := fun _ : Fin n ↦ (1 : ℝ)),
      ae_sum_eq_one_dirichletMeasure (a := fun _ : Fin n ↦ (1 : ℝ))] with x hx hsum
    have hnonneg : ∀ k ∈ Finset.univ, 0 ≤ x k := fun k _ ↦ (hx k).le
    have hij : x i + x j ≤ ∑ k : Fin n, x k :=
      Finset.add_le_sum hnonneg (Finset.mem_univ i) (Finset.mem_univ j) hj.symm
    linarith [hx j]
  have hae_sq : ∀ᵐ (u : sphere (0 : EuclideanSpace ℂ (Fin n)) 1)
      ∂uniformSphereMeasure (EuclideanSpace ℂ (Fin n)),
      ‖(u : EuclideanSpace ℂ (Fin n)) i‖ ^ 2 < 1 := by
    rw [← hmap] at hae_dir
    have hm : MeasurableSet {x : EuclideanSpace ℝ (Fin n) | x i < 1} :=
      measurableSet_lt (by fun_prop) measurable_const
    filter_upwards [(ae_map_iff (by fun_prop) hm).mp hae_dir] with u hu
    simpa [f] using hu
  filter_upwards [hae_sq] with u hu
  have hnonneg : 0 ≤ ‖(u : EuclideanSpace ℂ (Fin n)) i‖ := norm_nonneg _
  nlinarith

/-- For `1 ≤ n`, a uniform point on the unit sphere of `EuclideanSpace ℂ (Fin n)` is almost
surely not equal to the `i`-th standard basis vector `EuclideanSpace.single i 1`. -/
theorem ae_apply_ne_one_uniformSphereMeasure_complex {n : ℕ} (hn : 1 ≤ n) (i : Fin n) :
    ∀ᵐ (u : sphere (0 : EuclideanSpace ℂ (Fin n)) 1)
        ∂uniformSphereMeasure (EuclideanSpace ℂ (Fin n)),
      (u : EuclideanSpace ℂ (Fin n)) ≠ EuclideanSpace.single i (1 : ℂ) := by
  let e : sphere (0 : EuclideanSpace ℂ (Fin n)) 1 := ⟨EuclideanSpace.single i (1 : ℂ), by simp⟩
  have hnull : uniformSphereMeasure (EuclideanSpace ℂ (Fin n)) {e} = 0 :=
    measure_singleton_uniformSphereMeasure_complex hn e
  rw [ae_iff]
  have hsub : {u : sphere (0 : EuclideanSpace ℂ (Fin n)) 1 |
      ¬((u : EuclideanSpace ℂ (Fin n)) ≠ EuclideanSpace.single i (1 : ℂ))} = {e} := by
    ext u
    simp [Subtype.ext_iff, e]
  rw [hsub, hnull]

end ProbabilityTheory

end

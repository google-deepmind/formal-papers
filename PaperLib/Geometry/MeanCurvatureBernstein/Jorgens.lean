module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.CurveIntegral.Poincare
import TauCeti.Analysis.Calculus.FDeriv.ContinuousLinearMap
import TauCeti.Analysis.Calculus.SecondDerivative

/-!
# Lewy–Heinz–Nitsche Isothermal Coordinates and Jörgens' Monge–Ampère Theorem

This module formalizes the global Lewy–Heinz–Nitsche isothermal coordinate transformation on the
Euclidean plane `EuclideanSpace ℝ (Fin 2)` and deduces Jörgens' 1954 rigidity theorem for entire
convex solutions of the two-dimensional Monge–Ampère equation `det D²Ω = 1`:

1. **Curl-free unit-determinant positive-definite planar metrics**
   (`TauCeti.IsCurlFreeUnitDetMetric`),
   their algebraic positivity consequences (`TauCeti.IsCurlFreeUnitDetMetric.c_pos`,
   `TauCeti.IsCurlFreeUnitDetMetric.two_le_add`,
   `TauCeti.IsCurlFreeUnitDetMetric.quadForm_nonneg`), and the Lewy–Heinz forward and conjugate
   maps (`TauCeti.lewyHeinzMap`, `TauCeti.lewyHeinzConjMap`).
2. **Global Poincaré primitives and Hadamard–Lewy diffeomorphism**
   (`TauCeti.IsCurlFreeUnitDetMetric.exists_centered_primitives`,
   `TauCeti.IsCurlFreeUnitDetMetric.norm_lewyHeinzConjMap_le`,
   `TauCeti.IsCurlFreeUnitDetMetric.antilipschitzWith_lewyHeinzMap`,
   `TauCeti.IsCurlFreeUnitDetMetric.lewyHeinzDerivEquiv`,
   `TauCeti.IsCurlFreeUnitDetMetric.hasStrictFDerivAt_lewyHeinzMap`,
   `TauCeti.IsCurlFreeUnitDetMetric.bijective_lewyHeinzMap`).
3. **Complex holomorphicity, Liouville constancy, and Jörgens' theorem**
   (`TauCeti.complexEuclideanEquiv`, `TauCeti.lewyHeinzComplexCoeff`,
   `TauCeti.IsCurlFreeUnitDetMetric.eq_origin`, `TauCeti.hessianDet2D`,
   `TauCeti.fderiv_fderiv_eq_origin_of_hessianDet2D_eq_one`,
   `TauCeti.eq_quadratic_taylor_of_hessianDet2D_eq_one`), together with non-vacuity and sharpness
   witnesses (`TauCeti.exists_isCurlFreeUnitDetMetric`,
   `TauCeti.exists_not_isCurlFreeUnitDetMetric`, `TauCeti.coshParaboloid2D`).

## Main declarations
- `TauCeti.IsCurlFreeUnitDetMetric`, `TauCeti.isCurlFreeUnitDetMetric_def`,
  `TauCeti.isCurlFreeUnitDetMetric_iff`.
- `TauCeti.lewyHeinzMap`, `TauCeti.lewyHeinzConjMap`.
- `TauCeti.IsCurlFreeUnitDetMetric.exists_centered_primitives`,
  `TauCeti.IsCurlFreeUnitDetMetric.norm_lewyHeinzConjMap_le`,
  `TauCeti.IsCurlFreeUnitDetMetric.antilipschitzWith_lewyHeinzMap`,
  `TauCeti.IsCurlFreeUnitDetMetric.lewyHeinzDerivEquiv`,
  `TauCeti.IsCurlFreeUnitDetMetric.hasStrictFDerivAt_lewyHeinzMap`,
  `TauCeti.IsCurlFreeUnitDetMetric.bijective_lewyHeinzMap`.
- `TauCeti.complexEuclideanEquiv`, `TauCeti.lewyHeinzComplexCoeff`,
  `TauCeti.lewyHeinzComplexCoeff_eq_div`, `TauCeti.IsCurlFreeUnitDetMetric.eq_origin`.
- `TauCeti.hessianDet2D`, `TauCeti.isCurlFreeUnitDetMetric_of_hessianDet2D_eq_one`,
  `TauCeti.fderiv_fderiv_eq_origin_of_hessianDet2D_eq_one`,
  `TauCeti.eq_quadratic_taylor_of_hessianDet2D_eq_one`.
- `TauCeti.exists_isCurlFreeUnitDetMetric`, `TauCeti.exists_not_isCurlFreeUnitDetMetric`,
  `TauCeti.exists_contDiff_hessianDet2D_eq_one`, `TauCeti.coshParaboloid2D`.

## References

* Shintaro Akamine, Wonjoo Lee, Seong-Deog Yang, *Bernstein-type theorem for constant mean
  curvature surfaces in the isotropic 3-space*, arXiv:2505.24109 (2025) (source licensed under
  CC BY 4.0).
-/

public section

open Asymptotics Bornology Filter Function InnerProductSpace Metric Polynomial Set Topology
open scoped ContDiff NNReal RealInnerProductSpace

noncomputable section

namespace TauCeti
/-! ### Part 1: Curl-free unit-determinant planar metrics and Lewy–Heinz maps -/
/-- A planar coefficient triple `(a, b, c)` on `EuclideanSpace ℝ (Fin 2)` forms a **curl-free
unit-determinant positive-definite metric** when `a, b, c` are `C¹`, `a > 0`, `a c - b² = 1`
pointwise, and both row fields `(a, b)` and `(b, c)` satisfy the planar curl-free compatibility
identities `∂₁ a = ∂₀ b` and `∂₁ b = ∂₀ c`. -/
def IsCurlFreeUnitDetMetric (a b c : EuclideanSpace ℝ (Fin 2) → ℝ) : Prop :=
  ContDiff ℝ 1 a ∧ ContDiff ℝ 1 b ∧ ContDiff ℝ 1 c ∧
    (∀ x, 0 < a x) ∧ (∀ x, a x * c x - b x ^ 2 = 1) ∧
    (∀ x, fderiv ℝ a x (EuclideanSpace.single 1 1) =
      fderiv ℝ b x (EuclideanSpace.single 0 1)) ∧
    (∀ x, fderiv ℝ b x (EuclideanSpace.single 1 1) =
      fderiv ℝ c x (EuclideanSpace.single 0 1))

/-- Unfolding identity for `TauCeti.IsCurlFreeUnitDetMetric`. -/
theorem isCurlFreeUnitDetMetric_def (a b c : EuclideanSpace ℝ (Fin 2) → ℝ) :
    IsCurlFreeUnitDetMetric a b c =
      (ContDiff ℝ 1 a ∧ ContDiff ℝ 1 b ∧ ContDiff ℝ 1 c ∧
        (∀ x, 0 < a x) ∧ (∀ x, a x * c x - b x ^ 2 = 1) ∧
        (∀ x, fderiv ℝ a x (EuclideanSpace.single 1 1) =
          fderiv ℝ b x (EuclideanSpace.single 0 1)) ∧
        (∀ x, fderiv ℝ b x (EuclideanSpace.single 1 1) =
          fderiv ℝ c x (EuclideanSpace.single 0 1))) := by rfl

/-- Definitional equivalence for `TauCeti.IsCurlFreeUnitDetMetric`. -/
@[simp, grind =] theorem isCurlFreeUnitDetMetric_iff {a b c : EuclideanSpace ℝ (Fin 2) → ℝ} :
    IsCurlFreeUnitDetMetric a b c ↔
      ContDiff ℝ 1 a ∧ ContDiff ℝ 1 b ∧ ContDiff ℝ 1 c ∧
        (∀ x, 0 < a x) ∧ (∀ x, a x * c x - b x ^ 2 = 1) ∧
        (∀ x, fderiv ℝ a x (EuclideanSpace.single 1 1) =
          fderiv ℝ b x (EuclideanSpace.single 0 1)) ∧
        (∀ x, fderiv ℝ b x (EuclideanSpace.single 1 1) =
          fderiv ℝ c x (EuclideanSpace.single 0 1)) := by rfl

/-- First-coefficient `C¹` regularity of a curl-free unit-determinant planar metric. -/
theorem IsCurlFreeUnitDetMetric.contDiff_a {a b c : EuclideanSpace ℝ (Fin 2) → ℝ}
    (h : IsCurlFreeUnitDetMetric a b c) : ContDiff ℝ 1 a := h.1

/-- Off-diagonal `C¹` regularity of a curl-free unit-determinant planar metric. -/
theorem IsCurlFreeUnitDetMetric.contDiff_b {a b c : EuclideanSpace ℝ (Fin 2) → ℝ}
    (h : IsCurlFreeUnitDetMetric a b c) : ContDiff ℝ 1 b := h.2.1

/-- Second-diagonal `C¹` regularity of a curl-free unit-determinant planar metric. -/
theorem IsCurlFreeUnitDetMetric.contDiff_c {a b c : EuclideanSpace ℝ (Fin 2) → ℝ}
    (h : IsCurlFreeUnitDetMetric a b c) : ContDiff ℝ 1 c := h.2.2.1

/-- Positivity `0 < a x` of the first diagonal entry. -/
theorem IsCurlFreeUnitDetMetric.a_pos {a b c : EuclideanSpace ℝ (Fin 2) → ℝ}
    (h : IsCurlFreeUnitDetMetric a b c) (x : EuclideanSpace ℝ (Fin 2)) : 0 < a x := h.2.2.2.1 x

/-- Unit-determinant identity `a x * c x - b x ^ 2 = 1`. -/
theorem IsCurlFreeUnitDetMetric.det_eq_one {a b c : EuclideanSpace ℝ (Fin 2) → ℝ}
    (h : IsCurlFreeUnitDetMetric a b c) (x : EuclideanSpace ℝ (Fin 2)) :
    a x * c x - b x ^ 2 = 1 := h.2.2.2.2.1 x

/-- First planar curl-free compatibility `∂₁ a = ∂₀ b`. -/
theorem IsCurlFreeUnitDetMetric.curl_ab {a b c : EuclideanSpace ℝ (Fin 2) → ℝ}
    (h : IsCurlFreeUnitDetMetric a b c) (x : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ a x (EuclideanSpace.single 1 1) = fderiv ℝ b x (EuclideanSpace.single 0 1) :=
  h.2.2.2.2.2.1 x

/-- Second planar curl-free compatibility `∂₁ b = ∂₀ c`. -/
theorem IsCurlFreeUnitDetMetric.curl_bc {a b c : EuclideanSpace ℝ (Fin 2) → ℝ}
    (h : IsCurlFreeUnitDetMetric a b c) (x : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ b x (EuclideanSpace.single 1 1) = fderiv ℝ c x (EuclideanSpace.single 0 1) :=
  h.2.2.2.2.2.2 x

/-- Positivity `0 < c x` of the second diagonal entry, forced by `0 < a x` and
`a x * c x = 1 + b x ^ 2 ≥ 1`. -/
theorem IsCurlFreeUnitDetMetric.c_pos {a b c : EuclideanSpace ℝ (Fin 2) → ℝ}
    (h : IsCurlFreeUnitDetMetric a b c) (x : EuclideanSpace ℝ (Fin 2)) : 0 < c x := by
  nlinarith [h.a_pos x, h.det_eq_one x, sq_nonneg (b x)]

/-- Trace lower bound `2 ≤ a x + c x` for any unit-determinant positive-definite planar metric. -/
theorem IsCurlFreeUnitDetMetric.two_le_add {a b c : EuclideanSpace ℝ (Fin 2) → ℝ}
    (h : IsCurlFreeUnitDetMetric a b c) (x : EuclideanSpace ℝ (Fin 2)) :
    2 ≤ a x + c x := by
  nlinarith [h.a_pos x, h.c_pos x, h.det_eq_one x, sq_nonneg (a x - c x), sq_nonneg (b x)]

/-- Positivity `0 < 2 + a x + c x` of the Jacobian determinant of `TauCeti.lewyHeinzMap`. -/
theorem IsCurlFreeUnitDetMetric.two_add_pos {a b c : EuclideanSpace ℝ (Fin 2) → ℝ}
    (h : IsCurlFreeUnitDetMetric a b c) (x : EuclideanSpace ℝ (Fin 2)) :
    0 < 2 + a x + c x := by linarith [h.two_le_add x]

/-- Nonvanishing `2 + a x + c x ≠ 0` of the Jacobian determinant of `TauCeti.lewyHeinzMap`. -/
theorem IsCurlFreeUnitDetMetric.two_add_ne_zero {a b c : EuclideanSpace ℝ (Fin 2) → ℝ}
    (h : IsCurlFreeUnitDetMetric a b c) (x : EuclideanSpace ℝ (Fin 2)) :
    2 + a x + c x ≠ 0 := (h.two_add_pos x).ne'

/-- Nonnegativity of the quadratic form `a x * v₀² + 2 * b x * v₀ * v₁ + c x * v₁²`. -/
theorem IsCurlFreeUnitDetMetric.quadForm_nonneg {a b c : EuclideanSpace ℝ (Fin 2) → ℝ}
    (h : IsCurlFreeUnitDetMetric a b c) (x v : EuclideanSpace ℝ (Fin 2)) :
    0 ≤ a x * v 0 ^ 2 + 2 * b x * v 0 * v 1 + c x * v 1 ^ 2 := by
  have hid : a x * (a x * v 0 ^ 2 + 2 * b x * v 0 * v 1 + c x * v 1 ^ 2) =
      (a x * v 0 + b x * v 1) ^ 2 + (a x * c x - b x ^ 2) * v 1 ^ 2 := by ring
  nlinarith [h.a_pos x, h.det_eq_one x, sq_nonneg (a x * v 0 + b x * v 1), sq_nonneg (v 1)]

/-- Every constant positive-definite unit-determinant matrix `(a₀, b₀, c₀)` defines a curl-free
unit-determinant planar metric. -/
theorem isCurlFreeUnitDetMetric_const {a₀ b₀ c₀ : ℝ} (ha₀ : 0 < a₀)
    (hdet : a₀ * c₀ - b₀ ^ 2 = 1) :
    IsCurlFreeUnitDetMetric (fun _ ↦ a₀) (fun _ ↦ b₀) (fun _ ↦ c₀) := by
  refine ⟨contDiff_const, contDiff_const, contDiff_const, fun _ ↦ ha₀, fun _ ↦ hdet,
    fun x ↦ ?_, fun x ↦ ?_⟩ <;> simp

/-- Non-vacuity witness: there exists a curl-free unit-determinant positive-definite planar metric
on `EuclideanSpace ℝ (Fin 2)`. -/
theorem exists_isCurlFreeUnitDetMetric :
    ∃ a b c : EuclideanSpace ℝ (Fin 2) → ℝ, IsCurlFreeUnitDetMetric a b c :=
  ⟨fun _ ↦ 2, fun _ ↦ 1, fun _ ↦ 1, isCurlFreeUnitDetMetric_const (by positivity) (by norm_num)⟩

/-- Non-tautology witness: there exist `C¹` positive planar coefficient fields on
`EuclideanSpace ℝ (Fin 2)` failing `TauCeti.IsCurlFreeUnitDetMetric`. -/
theorem exists_not_isCurlFreeUnitDetMetric :
    ∃ a b c : EuclideanSpace ℝ (Fin 2) → ℝ, ¬ IsCurlFreeUnitDetMetric a b c := by
  refine ⟨fun x ↦ 1 + x 0 ^ 2, fun _ ↦ 0, fun _ ↦ 1, fun h ↦ ?_⟩
  have hdet := h.det_eq_one (EuclideanSpace.single 0 1)
  simp at hdet

/-- The **Lewy–Heinz isothermal coordinate map** `Φ(x) = (x₀ + α(x), x₁ + β(x))` on
`EuclideanSpace ℝ (Fin 2)` associated with scalar primitives `α, β`. -/
def lewyHeinzMap (α β : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![x 0 + α x, x 1 + β x]

/-- Unfolding identity for `TauCeti.lewyHeinzMap` at `x : ℝ²`. -/
theorem lewyHeinzMap_def (α β : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    lewyHeinzMap α β x = WithLp.toLp 2 ![x 0 + α x, x 1 + β x] := by rfl

/-- First coordinate evaluation of `TauCeti.lewyHeinzMap`. -/
@[simp, grind =] theorem lewyHeinzMap_zero (α β : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : lewyHeinzMap α β x 0 = x 0 + α x := by rfl

/-- Second coordinate evaluation of `TauCeti.lewyHeinzMap`. -/
@[simp, grind =] theorem lewyHeinzMap_one (α β : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : lewyHeinzMap α β x 1 = x 1 + β x := by rfl

/-- When `α 0 = 0` and `β 0 = 0`, `TauCeti.lewyHeinzMap α β` fixes the origin. -/
theorem lewyHeinzMap_origin_of_eq_zero {α β : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hα0 : α 0 = 0) (hβ0 : β 0 = 0) : lewyHeinzMap α β 0 = 0 := by
  ext i; fin_cases i <;> simp [hα0, hβ0]

/-- The **Lewy–Heinz conjugate map** `Ψ(x) = (x₀ - α(x), β(x) - x₁)` on
`EuclideanSpace ℝ (Fin 2)` associated with scalar primitives `α, β`. -/
def lewyHeinzConjMap (α β : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![x 0 - α x, β x - x 1]

/-- Unfolding identity for `TauCeti.lewyHeinzConjMap` at `x : ℝ²`. -/
theorem lewyHeinzConjMap_def (α β : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    lewyHeinzConjMap α β x = WithLp.toLp 2 ![x 0 - α x, β x - x 1] := by rfl

/-- First coordinate evaluation of `TauCeti.lewyHeinzConjMap`. -/
@[simp, grind =] theorem lewyHeinzConjMap_zero (α β : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : lewyHeinzConjMap α β x 0 = x 0 - α x := by rfl

/-- Second coordinate evaluation of `TauCeti.lewyHeinzConjMap`. -/
@[simp, grind =] theorem lewyHeinzConjMap_one (α β : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : lewyHeinzConjMap α β x 1 = β x - x 1 := by rfl

/-- When `α 0 = 0` and `β 0 = 0`, `TauCeti.lewyHeinzConjMap α β` fixes the origin. -/
theorem lewyHeinzConjMap_origin_of_eq_zero {α β : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hα0 : α 0 = 0) (hβ0 : β 0 = 0) : lewyHeinzConjMap α β 0 = 0 := by
  ext i; fin_cases i <;> simp [hα0, hβ0]

/-! ### Part 2: Poincaré primitives, chord monotonicity, and global diffeomorphism -/
private lemma euclideanSpace2_eq_sum_single (v : EuclideanSpace ℝ (Fin 2)) :
    v = v 0 • EuclideanSpace.single 0 1 + v 1 • EuclideanSpace.single 1 1 := by
  ext i; fin_cases i <;> simp

private lemma inner_toLp_pair (p q : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    ⟪WithLp.toLp 2 ![p, q], v⟫_ℝ = p * v 0 + q * v 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [mul_comm]

private lemma innerSL_toLp_pair_eq (p q : ℝ) :
    innerSL ℝ (WithLp.toLp 2 ![p, q]) =
      p • (EuclideanSpace.proj 0 : StrongDual ℝ (EuclideanSpace ℝ (Fin 2))) +
        q • (EuclideanSpace.proj 1 : StrongDual ℝ (EuclideanSpace ℝ (Fin 2))) := by
  ext v
  rw [innerSL_apply_apply, inner_toLp_pair]
  simp only [add_apply, smul_apply, EuclideanSpace.coe_proj, smul_eq_mul]

private lemma exists_centered_primitive_of_curl_free
    {p q : EuclideanSpace ℝ (Fin 2) → ℝ} (hp : ContDiff ℝ 1 p) (hq : ContDiff ℝ 1 q)
    (hcurl : ∀ x, fderiv ℝ p x (EuclideanSpace.single 1 1) =
      fderiv ℝ q x (EuclideanSpace.single 0 1)) :
    ∃ α : EuclideanSpace ℝ (Fin 2) → ℝ,
      ContDiff ℝ 2 α ∧ α 0 = 0 ∧
      ∀ x, HasFDerivAt α (innerSL ℝ (WithLp.toLp 2 ![p x, q x])) x := by
  let L₀ : StrongDual ℝ (EuclideanSpace ℝ (Fin 2)) := EuclideanSpace.proj 0
  let L₁ : StrongDual ℝ (EuclideanSpace ℝ (Fin 2)) := EuclideanSpace.proj 1
  let η : EuclideanSpace ℝ (Fin 2) → StrongDual ℝ (EuclideanSpace ℝ (Fin 2)) :=
    fun x ↦ p x • L₀ + q x • L₁
  have hη_eq : ∀ x, η x = innerSL ℝ (WithLp.toLp 2 ![p x, q x]) := fun x ↦
    (innerSL_toLp_pair_eq (p x) (q x)).symm
  have hη_cd : ContDiff ℝ 1 η := (hp.smul contDiff_const).add (hq.smul contDiff_const)
  have hη_fderiv : ∀ x, HasFDerivAt η
      ((fderiv ℝ p x).smulRight L₀ + (fderiv ℝ q x).smulRight L₁) x := fun x ↦
    ((hp.differentiable one_ne_zero x).hasFDerivAt.smul_const L₀).add
      ((hq.differentiable one_ne_zero x).hasFDerivAt.smul_const L₁)
  have hη_symm : ∀ a ∈ (univ : Set (EuclideanSpace ℝ (Fin 2))), ∀ u v,
      fderiv ℝ η a u v = fderiv ℝ η a v u := by
    intro x _ u v
    rw [(hη_fderiv x).fderiv]
    simp only [add_apply, ContinuousLinearMap.smulRight_apply, smul_apply, L₀, L₁,
      EuclideanSpace.coe_proj, smul_eq_mul]
    conv_lhs => rw [euclideanSpace2_eq_sum_single u]
    conv_rhs => rw [euclideanSpace2_eq_sum_single v]
    simp only [map_add, map_smul, smul_eq_mul, hcurl x]; ring
  obtain ⟨f₀, hf₀⟩ := convex_univ.exists_forall_hasFDerivAt_of_fderiv_symmetric isOpen_univ
    (hη_cd.differentiable one_ne_zero).differentiableOn hη_symm
  refine ⟨fun x ↦ f₀ x - f₀ 0, ?_, sub_self (f₀ 0), fun x ↦ ?_⟩
  · have hα_fderiv : ∀ x, HasFDerivAt (fun y ↦ f₀ y - f₀ 0) (η x) x :=
      fun x ↦ (hf₀ x (mem_univ x)).sub_const (f₀ 0)
    have hα_diff : Differentiable ℝ (fun y ↦ f₀ y - f₀ 0) :=
      fun x ↦ (hα_fderiv x).differentiableAt
    have hfderiv_eq : fderiv ℝ (fun y ↦ f₀ y - f₀ 0) = η := funext fun x ↦ (hα_fderiv x).fderiv
    exact contDiff_succ_iff_fderiv.mpr ⟨hα_diff, by simp, hfderiv_eq ▸ hη_cd⟩
  · rw [← hη_eq x]; exact (hf₀ x (mem_univ x)).sub_const (f₀ 0)

/-- **Existence of centered Poincaré primitives.** Every curl-free unit-determinant planar metric
`(a, b, c)` admits `C²` primitives `α, β : EuclideanSpace ℝ (Fin 2) → ℝ` vanishing at the origin
with `Dα(x) = ⟪(a x, b x), ·⟫` and `Dβ(x) = ⟪(b x, c x), ·⟫`. -/
theorem IsCurlFreeUnitDetMetric.exists_centered_primitives
    {a b c : EuclideanSpace ℝ (Fin 2) → ℝ} (h : IsCurlFreeUnitDetMetric a b c) :
    ∃ α β : EuclideanSpace ℝ (Fin 2) → ℝ,
      ContDiff ℝ 2 α ∧ ContDiff ℝ 2 β ∧ α 0 = 0 ∧ β 0 = 0 ∧
      (∀ x, HasFDerivAt α (innerSL ℝ (WithLp.toLp 2 ![a x, b x])) x) ∧
      (∀ x, HasFDerivAt β (innerSL ℝ (WithLp.toLp 2 ![b x, c x])) x) := by
  obtain ⟨α, hα_cd, hα0, hα⟩ :=
    exists_centered_primitive_of_curl_free h.contDiff_a h.contDiff_b h.curl_ab
  obtain ⟨β, hβ_cd, hβ0, hβ⟩ :=
    exists_centered_primitive_of_curl_free h.contDiff_b h.contDiff_c h.curl_bc
  exact ⟨α, β, hα_cd, hβ_cd, hα0, hβ0, hα, hβ⟩

/-- **Chord monotonicity of Poincaré primitives.** Along every segment in `ℝ²`, the primitive pair
`(α, β)` of a curl-free unit-determinant positive-definite metric is monotone:
`0 ≤ (p 0 - q 0) * (α p - α q) + (p 1 - q 1) * (β p - β q)`. -/
theorem IsCurlFreeUnitDetMetric.chord_primitives_nonneg
    {a b c α β : EuclideanSpace ℝ (Fin 2) → ℝ} (h : IsCurlFreeUnitDetMetric a b c)
    (hα : ∀ x, HasFDerivAt α (innerSL ℝ (WithLp.toLp 2 ![a x, b x])) x)
    (hβ : ∀ x, HasFDerivAt β (innerSL ℝ (WithLp.toLp 2 ![b x, c x])) x)
    (p q : EuclideanSpace ℝ (Fin 2)) :
    0 ≤ (p 0 - q 0) * (α p - α q) + (p 1 - q 1) * (β p - β q) := by
  let v : EuclideanSpace ℝ (Fin 2) := p - q
  let γ : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ q + t • v
  let g : ℝ → ℝ := fun t ↦ v 0 * α (γ t) + v 1 * β (γ t)
  let g' : ℝ → ℝ := fun t ↦ a (γ t) * v 0 ^ 2 + 2 * b (γ t) * v 0 * v 1 + c (γ t) * v 1 ^ 2
  have hγ : ∀ t : ℝ, HasDerivAt γ v t := fun t ↦
    (((hasDerivAt_id t).smul_const v).const_add q).congr_deriv (one_smul ℝ v)
  have hg : ∀ t : ℝ, HasDerivAt g (g' t) t := fun t ↦ by
    have hαt := ((hα (γ t)).comp_hasDerivAt t (hγ t)).const_mul (v 0)
    have hβt := ((hβ (γ t)).comp_hasDerivAt t (hγ t)).const_mul (v 1)
    refine (hαt.add hβt).congr_deriv ?_
    rw [innerSL_apply_apply, innerSL_apply_apply, inner_toLp_pair, inner_toLp_pair]
    dsimp only [g']; ring
  have h01 : g 0 ≤ g 1 :=
    (monotone_of_hasDerivAt_nonneg hg fun t ↦ h.quadForm_nonneg (γ t) v) zero_le_one
  have hγ0 : γ 0 = q := by simp [γ]
  have hγ1 : γ 1 = p := by simp [γ, v]
  dsimp only [g] at h01
  rw [hγ0, hγ1] at h01
  have hv0 : v 0 = p 0 - q 0 := rfl
  have hv1 : v 1 = p 1 - q 1 := rfl
  rw [hv0, hv1] at h01; linarith

/-- Centered primitives satisfy `0 ≤ x 0 * α x + x 1 * β x` for all `x`. -/
theorem IsCurlFreeUnitDetMetric.mul_primitives_nonneg
    {a b c α β : EuclideanSpace ℝ (Fin 2) → ℝ} (h : IsCurlFreeUnitDetMetric a b c)
    (hα0 : α 0 = 0) (hβ0 : β 0 = 0)
    (hα : ∀ x, HasFDerivAt α (innerSL ℝ (WithLp.toLp 2 ![a x, b x])) x)
    (hβ : ∀ x, HasFDerivAt β (innerSL ℝ (WithLp.toLp 2 ![b x, c x])) x)
    (x : EuclideanSpace ℝ (Fin 2)) : 0 ≤ x 0 * α x + x 1 * β x := by
  simpa [hα0, hβ0] using h.chord_primitives_nonneg hα hβ x 0

/-- **Pointwise norm domination `‖Ψ(x)‖ ≤ ‖Φ(x)‖`.** For centered primitives `α, β` of a curl-free
unit-determinant positive-definite metric, the Lewy–Heinz conjugate map is norm-dominated by the
Lewy–Heinz isothermal map everywhere on `ℝ²`. -/
theorem IsCurlFreeUnitDetMetric.norm_lewyHeinzConjMap_le
    {a b c α β : EuclideanSpace ℝ (Fin 2) → ℝ} (h : IsCurlFreeUnitDetMetric a b c)
    (hα0 : α 0 = 0) (hβ0 : β 0 = 0)
    (hα : ∀ x, HasFDerivAt α (innerSL ℝ (WithLp.toLp 2 ![a x, b x])) x)
    (hβ : ∀ x, HasFDerivAt β (innerSL ℝ (WithLp.toLp 2 ![b x, c x])) x)
    (x : EuclideanSpace ℝ (Fin 2)) :
    ‖lewyHeinzConjMap α β x‖ ≤ ‖lewyHeinzMap α β x‖ := by
  have hprod := h.mul_primitives_nonneg hα0 hβ0 hα hβ x
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
    Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [lewyHeinzConjMap_zero, lewyHeinzConjMap_one, lewyHeinzMap_zero, lewyHeinzMap_one]
  linarith

/-- Strong monotonicity `‖p - q‖² ≤ ⟪Φ p - Φ q, p - q⟫` of `TauCeti.lewyHeinzMap`. -/
theorem IsCurlFreeUnitDetMetric.norm_sub_sq_le_inner_lewyHeinzMap_sub
    {a b c α β : EuclideanSpace ℝ (Fin 2) → ℝ} (h : IsCurlFreeUnitDetMetric a b c)
    (hα : ∀ x, HasFDerivAt α (innerSL ℝ (WithLp.toLp 2 ![a x, b x])) x)
    (hβ : ∀ x, HasFDerivAt β (innerSL ℝ (WithLp.toLp 2 ![b x, c x])) x)
    (p q : EuclideanSpace ℝ (Fin 2)) :
    ‖p - q‖ ^ 2 ≤ ⟪lewyHeinzMap α β p - lewyHeinzMap α β q, p - q⟫_ℝ := by
  have hchord := h.chord_primitives_nonneg hα hβ p q
  rw [EuclideanSpace.real_norm_sq_eq, PiLp.inner_apply, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [PiLp.sub_apply, lewyHeinzMap_zero, lewyHeinzMap_one, RCLike.inner_apply,
    conj_trivial]; linarith

/-- **Global `1`-antilipschitz expansion of `TauCeti.lewyHeinzMap`.** -/
theorem IsCurlFreeUnitDetMetric.antilipschitzWith_lewyHeinzMap
    {a b c α β : EuclideanSpace ℝ (Fin 2) → ℝ} (h : IsCurlFreeUnitDetMetric a b c)
    (hα : ∀ x, HasFDerivAt α (innerSL ℝ (WithLp.toLp 2 ![a x, b x])) x)
    (hβ : ∀ x, HasFDerivAt β (innerSL ℝ (WithLp.toLp 2 ![b x, c x])) x) :
    AntilipschitzWith 1 (lewyHeinzMap α β) := by
  refine AntilipschitzWith.of_le_mul_dist fun p q ↦ ?_
  simp only [NNReal.coe_one, one_mul, dist_eq_norm]
  by_cases hpq : p = q
  · subst hpq; simp
  · have hpos : 0 < ‖p - q‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hpq)
    have hinner := (h.norm_sub_sq_le_inner_lewyHeinzMap_sub hα hβ p q).trans
      (real_inner_le_norm (lewyHeinzMap α β p - lewyHeinzMap α β q) (p - q))
    nlinarith

private def planarMatrixCLM (m₀₀ m₀₁ m₁₀ m₁₁ : ℝ) :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  let p₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 0
  let p₁ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 1
  (m₀₀ • p₀ + m₀₁ • p₁).smulRight (EuclideanSpace.single 0 1) +
    (m₁₀ • p₀ + m₁₁ • p₁).smulRight (EuclideanSpace.single 1 1)

private lemma planarMatrixCLM_apply_zero (m₀₀ m₀₁ m₁₀ m₁₁ : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    planarMatrixCLM m₀₀ m₀₁ m₁₀ m₁₁ v 0 = m₀₀ * v 0 + m₀₁ * v 1 := by
  simp only [planarMatrixCLM, add_apply, ContinuousLinearMap.smulRight_apply, smul_apply,
    EuclideanSpace.coe_proj, smul_eq_mul, PiLp.add_apply, PiLp.smul_apply, PiLp.single_apply,
    zero_ne_one, ↓reduceIte]
  ring

private lemma planarMatrixCLM_apply_one (m₀₀ m₀₁ m₁₀ m₁₁ : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    planarMatrixCLM m₀₀ m₀₁ m₁₀ m₁₁ v 1 = m₁₀ * v 0 + m₁₁ * v 1 := by
  simp only [planarMatrixCLM, add_apply, ContinuousLinearMap.smulRight_apply, smul_apply,
    EuclideanSpace.coe_proj, smul_eq_mul, PiLp.add_apply, PiLp.smul_apply, PiLp.single_apply,
    one_ne_zero, ↓reduceIte]
  ring

/-- Explicit continuous linear equivalence `[[1 + a x, b x], [b x, 1 + c x]]` representing the
Fréchet derivative of `TauCeti.lewyHeinzMap` at `x`, constructed directly with explicit inverse
matrix `(2 + a x + c x)⁻¹ • [[1 + c x, -b x], [-b x, 1 + a x]]` and without choice. -/
def IsCurlFreeUnitDetMetric.lewyHeinzDerivEquiv
    {a b c : EuclideanSpace ℝ (Fin 2) → ℝ} (h : IsCurlFreeUnitDetMetric a b c)
    (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  ContinuousLinearEquiv.ofContinuousLinearMap
    (planarMatrixCLM (1 + a x) (b x) (b x) (1 + c x))
    (planarMatrixCLM ((1 + c x) / (2 + a x + c x)) (-b x / (2 + a x + c x))
      (-b x / (2 + a x + c x)) ((1 + a x) / (2 + a x + c x)))
    (by
      have hdet := h.det_eq_one x
      have hne := h.two_add_ne_zero x
      ext w i; fin_cases i
      · simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
          Fin.zero_eta, planarMatrixCLM_apply_zero, planarMatrixCLM_apply_one]
        field_simp [hne]; linear_combination w 0 * hdet
      · simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
          Fin.mk_one, planarMatrixCLM_apply_zero, planarMatrixCLM_apply_one]
        field_simp [hne]; linear_combination w 1 * hdet)
    (by
      have hdet := h.det_eq_one x
      have hne := h.two_add_ne_zero x
      ext v i; fin_cases i
      · simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
          Fin.zero_eta, planarMatrixCLM_apply_zero, planarMatrixCLM_apply_one]
        field_simp [hne]; linear_combination v 0 * hdet
      · simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
          Fin.mk_one, planarMatrixCLM_apply_zero, planarMatrixCLM_apply_one]
        field_simp [hne]; linear_combination v 1 * hdet)

/-- First coordinate of the Lewy–Heinz Jacobian equivalence `h.lewyHeinzDerivEquiv x`. -/
@[simp, grind =]
theorem IsCurlFreeUnitDetMetric.lewyHeinzDerivEquiv_apply_zero
    {a b c : EuclideanSpace ℝ (Fin 2) → ℝ} (h : IsCurlFreeUnitDetMetric a b c)
    (x v : EuclideanSpace ℝ (Fin 2)) :
    h.lewyHeinzDerivEquiv x v 0 = (1 + a x) * v 0 + b x * v 1 :=
  planarMatrixCLM_apply_zero (1 + a x) (b x) (b x) (1 + c x) v

/-- Second coordinate of the Lewy–Heinz Jacobian equivalence `h.lewyHeinzDerivEquiv x`. -/
@[simp, grind =]
theorem IsCurlFreeUnitDetMetric.lewyHeinzDerivEquiv_apply_one
    {a b c : EuclideanSpace ℝ (Fin 2) → ℝ} (h : IsCurlFreeUnitDetMetric a b c)
    (x v : EuclideanSpace ℝ (Fin 2)) :
    h.lewyHeinzDerivEquiv x v 1 = b x * v 0 + (1 + c x) * v 1 :=
  planarMatrixCLM_apply_one (1 + a x) (b x) (b x) (1 + c x) v

/-- First coordinate of the inverse Lewy–Heinz Jacobian equivalence
`(h.lewyHeinzDerivEquiv x).symm`. -/
@[simp, grind =]
theorem IsCurlFreeUnitDetMetric.lewyHeinzDerivEquiv_symm_apply_zero
    {a b c : EuclideanSpace ℝ (Fin 2) → ℝ} (h : IsCurlFreeUnitDetMetric a b c)
    (x w : EuclideanSpace ℝ (Fin 2)) :
    (h.lewyHeinzDerivEquiv x).symm w 0 =
      ((1 + c x) * w 0 - b x * w 1) / (2 + a x + c x) := by
  change planarMatrixCLM ((1 + c x) / (2 + a x + c x)) (-b x / (2 + a x + c x))
    (-b x / (2 + a x + c x)) ((1 + a x) / (2 + a x + c x)) w 0 = _
  rw [planarMatrixCLM_apply_zero]; ring

/-- Second coordinate of the inverse Lewy–Heinz Jacobian equivalence
`(h.lewyHeinzDerivEquiv x).symm`. -/
@[simp, grind =]
theorem IsCurlFreeUnitDetMetric.lewyHeinzDerivEquiv_symm_apply_one
    {a b c : EuclideanSpace ℝ (Fin 2) → ℝ} (h : IsCurlFreeUnitDetMetric a b c)
    (x w : EuclideanSpace ℝ (Fin 2)) :
    (h.lewyHeinzDerivEquiv x).symm w 1 =
      (-b x * w 0 + (1 + a x) * w 1) / (2 + a x + c x) := by
  change planarMatrixCLM ((1 + c x) / (2 + a x + c x)) (-b x / (2 + a x + c x))
    (-b x / (2 + a x + c x)) ((1 + a x) / (2 + a x + c x)) w 1 = _
  rw [planarMatrixCLM_apply_one]; ring

private lemma lewyHeinzMap_eq_add_single (α β : EuclideanSpace ℝ (Fin 2) → ℝ) :
    lewyHeinzMap α β = fun x ↦
      x + α x • EuclideanSpace.single 0 1 + β x • EuclideanSpace.single 1 1 := by
  funext x; ext i; fin_cases i <;> simp

/-- **Strict Fréchet derivative of `TauCeti.lewyHeinzMap`.** At every `x`, `lewyHeinzMap α β` has
strict derivative `h.lewyHeinzDerivEquiv x`. -/
theorem IsCurlFreeUnitDetMetric.hasStrictFDerivAt_lewyHeinzMap
    {a b c α β : EuclideanSpace ℝ (Fin 2) → ℝ} (h : IsCurlFreeUnitDetMetric a b c)
    (hα_cd : ContDiff ℝ 1 α) (hβ_cd : ContDiff ℝ 1 β)
    (hα : ∀ x, HasFDerivAt α (innerSL ℝ (WithLp.toLp 2 ![a x, b x])) x)
    (hβ : ∀ x, HasFDerivAt β (innerSL ℝ (WithLp.toLp 2 ![b x, c x])) x)
    (x : EuclideanSpace ℝ (Fin 2)) :
    HasStrictFDerivAt (lewyHeinzMap α β)
      (h.lewyHeinzDerivEquiv x : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) x := by
  have hΦ_cd : ContDiff ℝ 1 (lewyHeinzMap α β) := by
    rw [lewyHeinzMap_eq_add_single]
    exact (contDiff_id.add (hα_cd.smul contDiff_const)).add (hβ_cd.smul contDiff_const)
  have hΦ_fderiv : HasFDerivAt (lewyHeinzMap α β)
      (h.lewyHeinzDerivEquiv x : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) x := by
    rw [lewyHeinzMap_eq_add_single]
    refine (((hasFDerivAt_id x).add ((hα x).smul_const (EuclideanSpace.single 0 1))).add
      ((hβ x).smul_const (EuclideanSpace.single 1 1))).congr_fderiv ?_
    ext v i; fin_cases i
    · simp only [Fin.zero_eta, add_apply, ContinuousLinearMap.id_apply,
        ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, inner_toLp_pair, PiLp.add_apply,
        PiLp.smul_apply, PiLp.single_apply, zero_ne_one, ↓reduceIte,
        smul_eq_mul, ContinuousLinearEquiv.coe_coe, lewyHeinzDerivEquiv_apply_zero]
      ring
    · simp only [Fin.mk_one, add_apply, ContinuousLinearMap.id_apply,
        ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, inner_toLp_pair, PiLp.add_apply,
        PiLp.smul_apply, PiLp.single_apply, one_ne_zero, ↓reduceIte,
        smul_eq_mul, ContinuousLinearEquiv.coe_coe, lewyHeinzDerivEquiv_apply_one]
      ring
  exact hΦ_cd.contDiffAt.hasStrictFDerivAt hΦ_fderiv one_ne_zero

private lemma isClosed_range_of_antilipschitzWith_of_continuous
    {E F : Type*} [MetricSpace E] [CompleteSpace E] [MetricSpace F]
    {K : ℝ≥0} {f : E → F} (hf : AntilipschitzWith K f) (hfc : Continuous f) :
    IsClosed (range f) := by
  rw [← isSeqClosed_iff_isClosed]
  intro u y hu hlim
  choose x hx using hu
  have hfx_lim : Tendsto (fun n ↦ f (x n)) atTop (𝓝 y) := by simpa [hx] using hlim
  have hx_cauchy : CauchySeq x := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have hKε : 0 < ((K : ℝ) + 1)⁻¹ * ε := by positivity
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hfx_lim.cauchySeq (((K : ℝ) + 1)⁻¹ * ε) hKε
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    have hdist : dist (x m) (x n) ≤ (K : ℝ) * dist (f (x m)) (f (x n)) := hf.le_mul_dist (x m) (x n)
    have hlt := hN m hm n hn
    have hKpos : (0 : ℝ) < (K : ℝ) + 1 := by positivity
    have hstep : ((K : ℝ) + 1) * (((K : ℝ) + 1)⁻¹ * ε) = ε := mul_inv_cancel_left₀ hKpos.ne' ε
    nlinarith [dist_nonneg (x := f (x m)) (y := f (x n)), NNReal.coe_nonneg K]
  obtain ⟨x₀, hx₀⟩ := cauchySeq_tendsto_of_complete hx_cauchy
  have hy : y = f x₀ := tendsto_nhds_unique hfx_lim ((hfc.tendsto x₀).comp hx₀)
  exact hy ▸ mem_range_self x₀

/-- **Global bijectivity of `TauCeti.lewyHeinzMap` (Lewy–Heinz–Hadamard diffeomorphism).** -/
theorem IsCurlFreeUnitDetMetric.bijective_lewyHeinzMap
    {a b c α β : EuclideanSpace ℝ (Fin 2) → ℝ} (h : IsCurlFreeUnitDetMetric a b c)
    (hα_cd : ContDiff ℝ 1 α) (hβ_cd : ContDiff ℝ 1 β)
    (hα : ∀ x, HasFDerivAt α (innerSL ℝ (WithLp.toLp 2 ![a x, b x])) x)
    (hβ : ∀ x, HasFDerivAt β (innerSL ℝ (WithLp.toLp 2 ![b x, c x])) x) :
    Bijective (lewyHeinzMap α β) := by
  have hanti := h.antilipschitzWith_lewyHeinzMap hα hβ
  have hstrict := h.hasStrictFDerivAt_lewyHeinzMap hα_cd hβ_cd hα hβ
  have hcont : Continuous (lewyHeinzMap α β) :=
    continuous_iff_continuousAt.mpr fun x ↦ (hstrict x).hasFDerivAt.continuousAt
  have hopen : IsOpen (range (lewyHeinzMap α β)) :=
    (isOpenMap_of_hasStrictFDerivAt_equiv hstrict).isOpen_range
  have hclosed : IsClosed (range (lewyHeinzMap α β)) :=
    isClosed_range_of_antilipschitzWith_of_continuous hanti hcont
  have huniv : range (lewyHeinzMap α β) = univ :=
    IsClopen.eq_univ ⟨hclosed, hopen⟩ ⟨lewyHeinzMap α β 0, 0, rfl⟩
  exact ⟨hanti.injective, range_eq_univ.mp huniv⟩

/-! ### Part 3: Complex holomorphicity, Liouville constancy, and Jörgens' theorem -/
/-- Explicit `ℝ`-linear isometry equivalence `ℂ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2)` sending `z` to
`![z.re, z.im]` and inverse `v ↦ ⟨v 0, v 1⟩`. -/
def complexEuclideanEquiv : ℂ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) :=
  Complex.orthonormalBasisOneI.repr

/-- Explicit coordinate formula for `TauCeti.complexEuclideanEquiv`. -/
theorem complexEuclideanEquiv_def (z : ℂ) :
    complexEuclideanEquiv z = WithLp.toLp 2 ![z.re, z.im] := by
  ext i; fin_cases i <;> simp [complexEuclideanEquiv]

/-- First coordinate of `TauCeti.complexEuclideanEquiv z` is `z.re`. -/
@[simp, grind =] theorem complexEuclideanEquiv_apply_zero (z : ℂ) :
    complexEuclideanEquiv z 0 = z.re := by simp [complexEuclideanEquiv]

/-- Second coordinate of `TauCeti.complexEuclideanEquiv z` is `z.im`. -/
@[simp, grind =] theorem complexEuclideanEquiv_apply_one (z : ℂ) :
    complexEuclideanEquiv z 1 = z.im := by simp [complexEuclideanEquiv]

/-- Inverse evaluation formula for `TauCeti.complexEuclideanEquiv.symm`. -/
@[simp, grind =] theorem complexEuclideanEquiv_symm_apply (v : EuclideanSpace ℝ (Fin 2)) :
    complexEuclideanEquiv.symm v = ⟨v 0, v 1⟩ := by
  apply Complex.ext <;> simp [complexEuclideanEquiv]

/-- Complex derivative `((c x - a x) + 2 i b x) / (2 + a x + c x)` of the composite Lewy–Heinz
map `Ψ ∘ Φ⁻¹` at `Φ(x)`. -/
def lewyHeinzComplexCoeff (a b c : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  ⟨(c x - a x) / (2 + a x + c x), (2 * b x) / (2 + a x + c x)⟩

/-- Unfolding identity for `TauCeti.lewyHeinzComplexCoeff`. -/
theorem lewyHeinzComplexCoeff_def (a b c : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    lewyHeinzComplexCoeff a b c x =
      ⟨(c x - a x) / (2 + a x + c x), (2 * b x) / (2 + a x + c x)⟩ := by rfl

/-- Real part of `TauCeti.lewyHeinzComplexCoeff`. -/
@[simp, grind =] theorem lewyHeinzComplexCoeff_re (a b c : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    (lewyHeinzComplexCoeff a b c x).re = (c x - a x) / (2 + a x + c x) := by rfl

/-- Imaginary part of `TauCeti.lewyHeinzComplexCoeff`. -/
@[simp, grind =] theorem lewyHeinzComplexCoeff_im (a b c : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    (lewyHeinzComplexCoeff a b c x).im = (2 * b x) / (2 + a x + c x) := by rfl

/-- Complex-quotient representation `((c x - a x) + 2 i b x) / (2 + a x + c x)` of
`TauCeti.lewyHeinzComplexCoeff`. -/
theorem lewyHeinzComplexCoeff_eq_div (a b c : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    lewyHeinzComplexCoeff a b c x =
      ((c x - a x : ℂ) + 2 * Complex.I * b x) / ((2 + a x + c x : ℝ) : ℂ) := by
  apply Complex.ext
  · rw [Complex.div_ofReal_re]; simp
  · rw [Complex.div_ofReal_im]; simp [mul_comm]

/-- Exact modulus-squared identity
`Complex.normSq (lewyHeinzComplexCoeff a b c x) = (a x + c x - 2) / (a x + c x + 2)`. -/
theorem IsCurlFreeUnitDetMetric.normSq_lewyHeinzComplexCoeff
    {a b c : EuclideanSpace ℝ (Fin 2) → ℝ} (h : IsCurlFreeUnitDetMetric a b c)
    (x : EuclideanSpace ℝ (Fin 2)) :
    Complex.normSq (lewyHeinzComplexCoeff a b c x) =
      (a x + c x - 2) / (a x + c x + 2) := by
  have hdet := h.det_eq_one x
  have hne := h.two_add_ne_zero x
  have hne' : a x + c x + 2 ≠ 0 := by linarith [h.two_add_pos x]
  rw [Complex.normSq_apply, lewyHeinzComplexCoeff_re, lewyHeinzComplexCoeff_im]
  field_simp [hne, hne']
  linear_combination -4 * (2 + a x + c x) * hdet

private lemma lewyHeinzConjMap_eq_sub_single (α β : EuclideanSpace ℝ (Fin 2) → ℝ) :
    lewyHeinzConjMap α β = fun x ↦
      (x 0 - α x) • EuclideanSpace.single 0 1 + (β x - x 1) • EuclideanSpace.single 1 1 := by
  funext x; ext i; fin_cases i <;> simp

private lemma hasFDerivAt_lewyHeinzConjMap
    {a b c α β : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hα : ∀ x, HasFDerivAt α (innerSL ℝ (WithLp.toLp 2 ![a x, b x])) x)
    (hβ : ∀ x, HasFDerivAt β (innerSL ℝ (WithLp.toLp 2 ![b x, c x])) x)
    (x : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (lewyHeinzConjMap α β)
      (planarMatrixCLM (1 - a x) (-b x) (b x) (c x - 1)) x := by
  rw [lewyHeinzConjMap_eq_sub_single]
  let p₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 0
  let p₁ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 1
  have hp0 : HasFDerivAt p₀ p₀ x := p₀.hasFDerivAt
  have hp1 : HasFDerivAt p₁ p₁ x := p₁.hasFDerivAt
  refine (((hp0.sub (hα x)).smul_const (EuclideanSpace.single 0 1)).add
    (((hβ x).sub hp1).smul_const (EuclideanSpace.single 1 1))).congr_fderiv ?_
  ext v i; fin_cases i
  · simp only [Fin.zero_eta, add_apply, sub_apply, ContinuousLinearMap.smulRight_apply,
      innerSL_apply_apply, inner_toLp_pair, p₀, EuclideanSpace.coe_proj, PiLp.add_apply,
      PiLp.smul_apply, PiLp.single_apply, zero_ne_one, ↓reduceIte,
      smul_eq_mul, planarMatrixCLM_apply_zero]
    ring
  · simp only [Fin.mk_one, add_apply, sub_apply, ContinuousLinearMap.smulRight_apply,
      innerSL_apply_apply, inner_toLp_pair, p₁, EuclideanSpace.coe_proj, PiLp.add_apply,
      PiLp.smul_apply, PiLp.single_apply, one_ne_zero, ↓reduceIte,
      smul_eq_mul, planarMatrixCLM_apply_one]
    ring

private lemma hasDerivAt_lewyHeinzHolomorphic
    {a b c α β : EuclideanSpace ℝ (Fin 2) → ℝ} (h : IsCurlFreeUnitDetMetric a b c)
    (hα_cd : ContDiff ℝ 1 α) (hβ_cd : ContDiff ℝ 1 β)
    (hα : ∀ x, HasFDerivAt α (innerSL ℝ (WithLp.toLp 2 ![a x, b x])) x)
    (hβ : ∀ x, HasFDerivAt β (innerSL ℝ (WithLp.toLp 2 ![b x, c x])) x)
    (z : ℂ) :
    let eΦ := Equiv.ofBijective (lewyHeinzMap α β)
      (h.bijective_lewyHeinzMap hα_cd hβ_cd hα hβ)
    HasDerivAt
      (fun w : ℂ ↦
        complexEuclideanEquiv.symm (lewyHeinzConjMap α β (eΦ.symm (complexEuclideanEquiv w))))
      (lewyHeinzComplexCoeff a b c (eΦ.symm (complexEuclideanEquiv z))) z := by
  intro eΦ
  let x : EuclideanSpace ℝ (Fin 2) := eΦ.symm (complexEuclideanEquiv z)
  have hΦx : lewyHeinzMap α β x = complexEuclideanEquiv z := eΦ.apply_symm_apply _
  have hstrict_x := h.hasStrictFDerivAt_lewyHeinzMap hα_cd hβ_cd hα hβ x
  have hinv : HasFDerivAt eΦ.symm
      ((h.lewyHeinzDerivEquiv x).symm :
        EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))
      (complexEuclideanEquiv z) := by
    rw [← hΦx]
    exact (hstrict_x.to_local_left_inverse (.of_forall eΦ.symm_apply_apply)).hasFDerivAt
  have hΨ := hasFDerivAt_lewyHeinzConjMap hα hβ x
  have heC : HasFDerivAt complexEuclideanEquiv
      (complexEuclideanEquiv.toContinuousLinearEquiv : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 2)) z :=
    complexEuclideanEquiv.toContinuousLinearEquiv.hasFDerivAt
  have heCsym : HasFDerivAt complexEuclideanEquiv.symm
      (complexEuclideanEquiv.symm.toContinuousLinearEquiv : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ)
      (lewyHeinzConjMap α β x) :=
    complexEuclideanEquiv.symm.toContinuousLinearEquiv.hasFDerivAt
  have hcomp_real : HasFDerivAt
      (fun w : ℂ ↦
        complexEuclideanEquiv.symm (lewyHeinzConjMap α β (eΦ.symm (complexEuclideanEquiv w))))
      (((ContinuousLinearMap.id ℂ ℂ).smulRight (lewyHeinzComplexCoeff a b c x)).restrictScalars ℝ)
      z := by
    refine (heCsym.comp z (hΨ.comp z (hinv.comp z heC))).congr_fderiv ?_
    ext w
    have hdet := h.det_eq_one x
    have hne := h.two_add_ne_zero x
    apply Complex.ext
    · simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
        LinearIsometryEquiv.coe_toContinuousLinearEquiv, complexEuclideanEquiv_symm_apply,
        planarMatrixCLM_apply_zero, IsCurlFreeUnitDetMetric.lewyHeinzDerivEquiv_symm_apply_zero,
        IsCurlFreeUnitDetMetric.lewyHeinzDerivEquiv_symm_apply_one,
        complexEuclideanEquiv_apply_zero, complexEuclideanEquiv_apply_one,
        ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.smulRight_apply,
        ContinuousLinearMap.id_apply, smul_eq_mul, Complex.mul_re,
        lewyHeinzComplexCoeff_re, lewyHeinzComplexCoeff_im]
      field_simp [hne]; linear_combination -w.re * hdet
    · simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
        LinearIsometryEquiv.coe_toContinuousLinearEquiv, complexEuclideanEquiv_symm_apply,
        planarMatrixCLM_apply_one, IsCurlFreeUnitDetMetric.lewyHeinzDerivEquiv_symm_apply_zero,
        IsCurlFreeUnitDetMetric.lewyHeinzDerivEquiv_symm_apply_one,
        complexEuclideanEquiv_apply_zero, complexEuclideanEquiv_apply_one,
        ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.smulRight_apply,
        ContinuousLinearMap.id_apply, smul_eq_mul, Complex.mul_im,
        lewyHeinzComplexCoeff_re, lewyHeinzComplexCoeff_im]
      field_simp [hne]; linear_combination w.im * hdet
  have hcomp_complex : HasFDerivAt
      (fun w : ℂ ↦
        complexEuclideanEquiv.symm (lewyHeinzConjMap α β (eΦ.symm (complexEuclideanEquiv w))))
      ((ContinuousLinearMap.id ℂ ℂ).smulRight (lewyHeinzComplexCoeff a b c x)) z := by
    rw [hasFDerivAt_iff_isLittleO] at hcomp_real ⊢; exact hcomp_real
  simpa using hcomp_complex.hasDerivAt

/-- **Constancy of curl-free unit-determinant positive-definite planar metrics.** Every `C¹`
curl-free positive-definite unit-determinant coefficient triple `(a, b, c)` on
`EuclideanSpace ℝ (Fin 2)` is globally constant. -/
theorem IsCurlFreeUnitDetMetric.eq_origin
    {a b c : EuclideanSpace ℝ (Fin 2) → ℝ} (h : IsCurlFreeUnitDetMetric a b c)
    (x : EuclideanSpace ℝ (Fin 2)) :
    a x = a 0 ∧ b x = b 0 ∧ c x = c 0 := by
  obtain ⟨α, β, hα2, hβ2, hα0, hβ0, hα, hβ⟩ := h.exists_centered_primitives
  have hα1 : ContDiff ℝ 1 α := hα2.of_le one_le_two
  have hβ1 : ContDiff ℝ 1 β := hβ2.of_le one_le_two
  let eΦ := Equiv.ofBijective (lewyHeinzMap α β) (h.bijective_lewyHeinzMap hα1 hβ1 hα hβ)
  let H : ℂ → ℂ := fun z ↦
    complexEuclideanEquiv.symm (lewyHeinzConjMap α β (eΦ.symm (complexEuclideanEquiv z)))
  have hH_deriv : ∀ z : ℂ,
      HasDerivAt H (lewyHeinzComplexCoeff a b c (eΦ.symm (complexEuclideanEquiv z))) z :=
    hasDerivAt_lewyHeinzHolomorphic h hα1 hβ1 hα hβ
  have hH_diff : Differentiable ℂ H := fun z ↦ (hH_deriv z).differentiableAt
  have hH_norm : ∀ z : ℂ, ‖H z‖ ≤ ‖z‖ := fun z ↦ by
    dsimp only [H]
    rw [LinearIsometryEquiv.norm_map]
    refine (h.norm_lewyHeinzConjMap_le hα0 hβ0 hα hβ _).trans ?_
    have hΦe : lewyHeinzMap α β (eΦ.symm (complexEuclideanEquiv z)) = complexEuclideanEquiv z :=
      eΦ.apply_symm_apply _
    rw [hΦe, LinearIsometryEquiv.norm_map]
  have hH_bigO : H =O[cobounded ℂ] (fun z : ℂ ↦ z ^ 1) :=
    isBigO_of_le (cobounded ℂ) fun z ↦ by simpa using hH_norm z
  obtain ⟨p, hp_deg, hp_eq⟩ := hH_diff.exists_eq_polynomial_eval_of_isBigO_pow hH_bigO
  obtain ⟨μ₀, c₀, rfl⟩ := exists_eq_X_add_C_of_natDegree_le_one hp_deg
  have hH_eval : ∀ z : ℂ, H z = μ₀ * z + c₀ := fun z ↦ by rw [hp_eq]; simp
  have hH_deriv_const : ∀ z : ℂ, HasDerivAt H μ₀ z := fun z ↦ by
    have hlin : HasDerivAt (fun w : ℂ ↦ μ₀ * w + c₀) μ₀ z := by
      simpa using ((hasDerivAt_id z).const_mul μ₀).add_const c₀
    exact hlin.congr_of_eventuallyEq (.of_forall hH_eval)
  have hμ_const : ∀ y : EuclideanSpace ℝ (Fin 2), lewyHeinzComplexCoeff a b c y = μ₀ := fun y ↦ by
    let z : ℂ := complexEuclideanEquiv.symm (lewyHeinzMap α β y)
    have hz : eΦ.symm (complexEuclideanEquiv z) = y := by
      simp only [z, LinearIsometryEquiv.apply_symm_apply]; exact eΦ.symm_apply_apply y
    have hu := (hH_deriv z).unique (hH_deriv_const z)
    rwa [hz] at hu
  have hμ_eq : lewyHeinzComplexCoeff a b c x = lewyHeinzComplexCoeff a b c 0 :=
    (hμ_const x).trans (hμ_const 0).symm
  have hnormSq := congrArg Complex.normSq hμ_eq
  rw [h.normSq_lewyHeinzComplexCoeff x, h.normSq_lewyHeinzComplexCoeff 0] at hnormSq
  have hdx : 0 < a x + c x + 2 := by linarith [h.two_le_add x]
  have hd0 : 0 < a 0 + c 0 + 2 := by linarith [h.two_le_add 0]
  have htrace : a x + c x = a 0 + c 0 := by
    rw [div_eq_div_iff hdx.ne' hd0.ne'] at hnormSq; linarith
  have hD_eq : 2 + a x + c x = 2 + a 0 + c 0 := by linarith
  have hD_ne : 2 + a 0 + c 0 ≠ 0 := h.two_add_ne_zero 0
  have hre := congrArg Complex.re hμ_eq
  rw [lewyHeinzComplexCoeff_re, lewyHeinzComplexCoeff_re, hD_eq, div_left_inj₀ hD_ne] at hre
  have him := congrArg Complex.im hμ_eq
  rw [lewyHeinzComplexCoeff_im, lewyHeinzComplexCoeff_im, hD_eq, div_left_inj₀ hD_ne] at him
  exact ⟨by linarith, by linarith, by linarith⟩

/-- Any two points have identical values under a curl-free unit-determinant positive-definite
planar metric. -/
theorem IsCurlFreeUnitDetMetric.apply_eq
    {a b c : EuclideanSpace ℝ (Fin 2) → ℝ} (h : IsCurlFreeUnitDetMetric a b c)
    (x y : EuclideanSpace ℝ (Fin 2)) :
    a x = a y ∧ b x = b y ∧ c x = c y := by
  obtain ⟨ha₁, hb₁, hc₁⟩ := h.eq_origin x
  obtain ⟨ha₂, hb₂, hc₂⟩ := h.eq_origin y
  exact ⟨ha₁.trans ha₂.symm, hb₁.trans hb₂.symm, hc₁.trans hc₂.symm⟩

/-! ### Part 4: Jörgens' 1954 Monge–Ampère theorem on `ℝ²` and sharpness witnesses -/
/-- The **two-dimensional Hessian determinant** `det D²Ω(x)` of a scalar function
`Ω : EuclideanSpace ℝ (Fin 2) → ℝ` in the standard orthonormal basis of `ℝ²`. -/
def hessianDet2D (Ω : EuclideanSpace ℝ (Fin 2) → ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (Matrix.of fun i j : Fin 2 ↦
    fderiv ℝ (fderiv ℝ Ω) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)).det

/-- Unfolding identity for `TauCeti.hessianDet2D` as a `2 × 2` matrix determinant. -/
theorem hessianDet2D_def (Ω : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    hessianDet2D Ω x =
      (Matrix.of fun i j : Fin 2 ↦
        fderiv ℝ (fderiv ℝ Ω) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)).det := by
  rfl

/-- Expanded coordinate formula `Ω₀₀ Ω₁₁ - Ω₀₁ Ω₁₀` for `TauCeti.hessianDet2D`. -/
@[simp, grind =] theorem hessianDet2D_apply (Ω : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    hessianDet2D Ω x =
      fderiv ℝ (fderiv ℝ Ω) x (EuclideanSpace.single 0 1) (EuclideanSpace.single 0 1) *
        fderiv ℝ (fderiv ℝ Ω) x (EuclideanSpace.single 1 1) (EuclideanSpace.single 1 1) -
      fderiv ℝ (fderiv ℝ Ω) x (EuclideanSpace.single 0 1) (EuclideanSpace.single 1 1) *
        fderiv ℝ (fderiv ℝ Ω) x (EuclideanSpace.single 1 1) (EuclideanSpace.single 0 1) := by
  rw [hessianDet2D_def, Matrix.det_fin_two]; rfl

/-- At a `C²` point `x`, Schwarz symmetry simplifies `TauCeti.hessianDet2D Ω x` to
`Ω₀₀(x) Ω₁₁(x) - Ω₀₁(x)²`. -/
theorem hessianDet2D_eq_of_contDiffAt {Ω : EuclideanSpace ℝ (Fin 2) → ℝ}
    {x : EuclideanSpace ℝ (Fin 2)} (hΩ : ContDiffAt ℝ 2 Ω x) :
    hessianDet2D Ω x =
      fderiv ℝ (fderiv ℝ Ω) x (EuclideanSpace.single 0 1) (EuclideanSpace.single 0 1) *
        fderiv ℝ (fderiv ℝ Ω) x (EuclideanSpace.single 1 1) (EuclideanSpace.single 1 1) -
      fderiv ℝ (fderiv ℝ Ω) x (EuclideanSpace.single 0 1) (EuclideanSpace.single 1 1) ^ 2 := by
  have hsymm := (hΩ.isSymmSndFDerivAt (by simp)).eq
    (EuclideanSpace.single 1 1) (EuclideanSpace.single 0 1)
  rw [hessianDet2D_apply, hsymm, sq]

/-- For an entire `C³` solution of `det D²Ω = 1` on `ℝ²` with `Ω₀₀ > 0`, the second-partial
triple `(Ω₀₀, Ω₀₁, Ω₁₁)` forms a curl-free unit-determinant positive-definite planar metric. -/
theorem isCurlFreeUnitDetMetric_of_hessianDet2D_eq_one
    {Ω : EuclideanSpace ℝ (Fin 2) → ℝ} (hΩ : ContDiff ℝ 3 Ω)
    (hpos : ∀ x, 0 < fderiv ℝ (fderiv ℝ Ω) x (EuclideanSpace.single 0 1)
      (EuclideanSpace.single 0 1))
    (hdet : ∀ x, hessianDet2D Ω x = 1) :
    IsCurlFreeUnitDetMetric
      (fun x ↦ fderiv ℝ (fderiv ℝ Ω) x (EuclideanSpace.single 0 1) (EuclideanSpace.single 0 1))
      (fun x ↦ fderiv ℝ (fderiv ℝ Ω) x (EuclideanSpace.single 0 1) (EuclideanSpace.single 1 1))
      (fun x ↦
        fderiv ℝ (fderiv ℝ Ω) x (EuclideanSpace.single 1 1) (EuclideanSpace.single 1 1)) := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  have hΩ1 : ContDiff ℝ 2 (fderiv ℝ Ω) := hΩ.fderiv_right (m := 2) (by norm_num)
  have hΩ2 : ContDiff ℝ 1 (fderiv ℝ (fderiv ℝ Ω)) := hΩ1.fderiv_right (m := 1) (by norm_num)
  have ha_cd : ContDiff ℝ 1 (fun x ↦ fderiv ℝ (fderiv ℝ Ω) x e₀ e₀) :=
    (hΩ2.clm_apply contDiff_const).clm_apply contDiff_const
  have hb_cd : ContDiff ℝ 1 (fun x ↦ fderiv ℝ (fderiv ℝ Ω) x e₀ e₁) :=
    (hΩ2.clm_apply contDiff_const).clm_apply contDiff_const
  have hc_cd : ContDiff ℝ 1 (fun x ↦ fderiv ℝ (fderiv ℝ Ω) x e₁ e₁) :=
    (hΩ2.clm_apply contDiff_const).clm_apply contDiff_const
  have hsymm : ∀ y u v, fderiv ℝ (fderiv ℝ Ω) y u v = fderiv ℝ (fderiv ℝ Ω) y v u := fun y u v ↦
    ((hΩ.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 3)).contDiffAt.isSymmSndFDerivAt (by simp)).eq u v
  refine ⟨ha_cd, hb_cd, hc_cd, hpos, fun x ↦ ?_, fun x ↦ ?_, fun x ↦ ?_⟩
  · rw [← hessianDet2D_eq_of_contDiffAt (hΩ.of_le (by norm_num)).contDiffAt, hdet x]
  · have hg : ContDiff ℝ 2 (fun y ↦ fderiv ℝ Ω y e₀) := hΩ1.clm_apply contDiff_const
    have h1 : (fun y ↦ fderiv ℝ (fun z ↦ fderiv ℝ Ω z e₀) y e₀) =
        fun y ↦ fderiv ℝ (fderiv ℝ Ω) y e₀ e₀ :=
      funext fun y ↦ fderiv_clm_apply_const_apply (hΩ1.differentiable (by norm_num) y) e₀ e₀
    have h2 : (fun y ↦ fderiv ℝ (fun z ↦ fderiv ℝ Ω z e₀) y e₁) =
        fun y ↦ fderiv ℝ (fderiv ℝ Ω) y e₀ e₁ :=
      funext fun y ↦ (fderiv_clm_apply_const_apply (hΩ1.differentiable (by norm_num) y) e₀ e₁).trans
        (hsymm y e₁ e₀)
    have hcomm := fderiv_fderiv_apply_comm hg.contDiffAt (by simp) e₀ e₁ (x := x)
    rwa [h1, h2] at hcomm
  · have hg : ContDiff ℝ 2 (fun y ↦ fderiv ℝ Ω y e₁) := hΩ1.clm_apply contDiff_const
    have h1 : (fun y ↦ fderiv ℝ (fun z ↦ fderiv ℝ Ω z e₁) y e₀) =
        fun y ↦ fderiv ℝ (fderiv ℝ Ω) y e₀ e₁ :=
      funext fun y ↦ fderiv_clm_apply_const_apply (hΩ1.differentiable (by norm_num) y) e₁ e₀
    have h2 : (fun y ↦ fderiv ℝ (fun z ↦ fderiv ℝ Ω z e₁) y e₁) =
        fun y ↦ fderiv ℝ (fderiv ℝ Ω) y e₁ e₁ :=
      funext fun y ↦ fderiv_clm_apply_const_apply (hΩ1.differentiable (by norm_num) y) e₁ e₁
    have hcomm := fderiv_fderiv_apply_comm hg.contDiffAt (by simp) e₀ e₁ (x := x)
    rwa [h1, h2] at hcomm

/-- **Jörgens' Theorem (1954), Hessian form.** Every entire `C³` function
`Ω : EuclideanSpace ℝ (Fin 2) → ℝ` with `Ω₀₀ > 0` and `hessianDet2D Ω = 1` on `ℝ²` has constant
second Fréchet derivative `D²Ω(x) = D²Ω(0)`. -/
theorem fderiv_fderiv_eq_origin_of_hessianDet2D_eq_one
    {Ω : EuclideanSpace ℝ (Fin 2) → ℝ} (hΩ : ContDiff ℝ 3 Ω)
    (hpos : ∀ x, 0 < fderiv ℝ (fderiv ℝ Ω) x (EuclideanSpace.single 0 1)
      (EuclideanSpace.single 0 1))
    (hdet : ∀ x, hessianDet2D Ω x = 1) (x : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ (fderiv ℝ Ω) x = fderiv ℝ (fderiv ℝ Ω) 0 := by
  have hmetric := isCurlFreeUnitDetMetric_of_hessianDet2D_eq_one hΩ hpos hdet
  obtain ⟨h00, h01, h11⟩ := hmetric.eq_origin x
  have hsymm : ∀ y u v, fderiv ℝ (fderiv ℝ Ω) y u v = fderiv ℝ (fderiv ℝ Ω) y v u := fun y u v ↦
    ((hΩ.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 3)).contDiffAt.isSymmSndFDerivAt (by simp)).eq u v
  have h10 :
      fderiv ℝ (fderiv ℝ Ω) x (EuclideanSpace.single 1 1) (EuclideanSpace.single 0 1) =
        fderiv ℝ (fderiv ℝ Ω) 0 (EuclideanSpace.single 1 1) (EuclideanSpace.single 0 1) := by
    rw [hsymm x, hsymm 0, h01]
  ext u v
  conv_lhs => rw [euclideanSpace2_eq_sum_single u, euclideanSpace2_eq_sum_single v]
  conv_rhs => rw [euclideanSpace2_eq_sum_single u, euclideanSpace2_eq_sum_single v]
  simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, h00, h01, h10, h11]

/-- **Jörgens' Theorem (1954), quadratic polynomial form.** Every entire `C³` convex solution of
`hessianDet2D Ω = 1` on `EuclideanSpace ℝ (Fin 2)` is a quadratic polynomial equal to its
second-order Taylor polynomial at the origin. -/
theorem eq_quadratic_taylor_of_hessianDet2D_eq_one
    {Ω : EuclideanSpace ℝ (Fin 2) → ℝ} (hΩ : ContDiff ℝ 3 Ω)
    (hpos : ∀ x, 0 < fderiv ℝ (fderiv ℝ Ω) x (EuclideanSpace.single 0 1)
      (EuclideanSpace.single 0 1))
    (hdet : ∀ x, hessianDet2D Ω x = 1) (x : EuclideanSpace ℝ (Fin 2)) :
    Ω x = Ω 0 + fderiv ℝ Ω 0 x + (1 / 2) * fderiv ℝ (fderiv ℝ Ω) 0 x x := by
  let Q := fderiv ℝ (fderiv ℝ Ω) 0
  have hQ_const : ∀ y, fderiv ℝ (fderiv ℝ Ω) y = Q :=
    fderiv_fderiv_eq_origin_of_hessianDet2D_eq_one hΩ hpos hdet
  have hQ_symm : ∀ u v, Q u v = Q v u :=
    ((hΩ.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 3)).contDiffAt.isSymmSndFDerivAt (by simp)).eq
  have hDΩ_lin : ∀ y, fderiv ℝ Ω y = fderiv ℝ Ω 0 + Q y := by
    let F : EuclideanSpace ℝ (Fin 2) → StrongDual ℝ (EuclideanSpace ℝ (Fin 2)) :=
      fun y ↦ fderiv ℝ Ω y - fderiv ℝ Ω 0 - Q y
    have hF_deriv : ∀ y,
        HasFDerivAt F (0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] StrongDual ℝ (EuclideanSpace ℝ (Fin 2)))
          y := fun y ↦ by
      have hd1 : HasFDerivAt (fderiv ℝ Ω) Q y := by
        rw [← hQ_const y]; exact hΩ.contDiffAt.hasFDerivAt_fderiv (by norm_num)
      exact (((hd1.sub_const (fderiv ℝ Ω 0)).sub Q.hasFDerivAt)).congr_fderiv (by simp)
    intro y
    have hF0 : F y = F 0 := is_const_of_fderiv_eq_zero
      (fun z ↦ (hF_deriv z).differentiableAt) (fun z ↦ (hF_deriv z).fderiv) y 0
    simp only [F, map_zero, sub_self] at hF0
    rwa [sub_sub, sub_eq_zero] at hF0
  let R : EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun y ↦ Ω y - (Ω 0 + fderiv ℝ Ω 0 y + (1 / 2) * Q y y)
  have hR_deriv : ∀ y, HasFDerivAt R (0 : StrongDual ℝ (EuclideanSpace ℝ (Fin 2))) y := fun y ↦ by
    have hΩy : HasFDerivAt Ω (fderiv ℝ Ω 0 + Q y) y := by
      rw [← hDΩ_lin y]; exact (hΩ.differentiable (by norm_num) y).hasFDerivAt
    have hquad : HasFDerivAt (fun z ↦ (1 / 2) * Q z z) (Q y) y := by
      have hself : HasFDerivAt (fun z ↦ Q z z) (Q y + Q.flip y) y :=
        (Q.hasFDerivAt.clm_apply (hasFDerivAt_id y)).congr_fderiv (by ext v; simp)
      refine (hself.const_mul (1 / 2)).congr_fderiv ?_
      ext v
      simp only [smul_apply, add_apply, ContinuousLinearMap.flip_apply, smul_eq_mul, hQ_symm v y]
      ring
    have hpoly : HasFDerivAt (fun z ↦ Ω 0 + fderiv ℝ Ω 0 z + (1 / 2) * Q z z)
        (fderiv ℝ Ω 0 + Q y) y :=
      ((fderiv ℝ Ω 0).hasFDerivAt.const_add (Ω 0)).add hquad
    exact (hΩy.sub hpoly).congr_fderiv (sub_self _)
  have hR0 : R x = R 0 := is_const_of_fderiv_eq_zero
    (fun z ↦ (hR_deriv z).differentiableAt) (fun z ↦ (hR_deriv z).fderiv) x 0
  simp only [R, map_zero, mul_zero, add_zero, sub_self] at hR0
  exact sub_eq_zero.mp hR0

/-- Active positive witness for Jörgens' theorem: the standard rotational paraboloid
`Ω(x) = (x₀² + x₁²) / 2` is `C³`, strictly convex (`Ω₀₀ = 1 > 0`), and satisfies
`hessianDet2D Ω x = 1` everywhere on `ℝ²`. -/
theorem exists_contDiff_hessianDet2D_eq_one :
    ∃ Ω : EuclideanSpace ℝ (Fin 2) → ℝ,
      ContDiff ℝ 3 Ω ∧
      (∀ x, 0 < fderiv ℝ (fderiv ℝ Ω) x (EuclideanSpace.single 0 1)
        (EuclideanSpace.single 0 1)) ∧
      (∀ x, hessianDet2D Ω x = 1) := by
  let L₀ : StrongDual ℝ (EuclideanSpace ℝ (Fin 2)) := EuclideanSpace.proj 0
  let L₁ : StrongDual ℝ (EuclideanSpace ℝ (Fin 2)) := EuclideanSpace.proj 1
  let Ω : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ (1 / 2 : ℝ) * (L₀ x ^ 2 + L₁ x ^ 2)
  have hΩ_cd : ContDiff ℝ 3 Ω :=
    contDiff_const.mul ((L₀.contDiff.pow 2).add (L₁.contDiff.pow 2))
  have hΩ_d1 : ∀ x, fderiv ℝ Ω x = x 0 • L₀ + x 1 • L₁ := fun x ↦ by
    refine ((((L₀.hasFDerivAt.pow 2).add (L₁.hasFDerivAt.pow 2)).const_mul
      (1 / 2 : ℝ)).congr_fderiv ?_).fderiv
    ext v; simp only [smul_apply, add_apply, L₀, L₁, EuclideanSpace.coe_proj, smul_eq_mul]; ring
  have hΩ_d2 : ∀ x, fderiv ℝ (fderiv ℝ Ω) x = L₀.smulRight L₀ + L₁.smulRight L₁ := fun x ↦ by
    rw [funext hΩ_d1]
    exact ((L₀.hasFDerivAt.smul_const L₀).add (L₁.hasFDerivAt.smul_const L₁)).fderiv
  refine ⟨Ω, hΩ_cd, fun x ↦ ?_, fun x ↦ ?_⟩
  · rw [hΩ_d2 x]; simp [L₀, L₁]
  · rw [hessianDet2D_apply, hΩ_d2 x]; simp [L₀, L₁]

/-- Sharpness witness `Ω(x) = cosh(x₀) + x₁² / 2` on `EuclideanSpace ℝ (Fin 2)`: an entire `C³`
strictly convex function whose Hessian determinant `cosh(x₀)` is strictly positive everywhere,
demonstrating that positive-definiteness without unit determinant does not force a constant
second derivative. -/
def coshParaboloid2D (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Real.cosh (x 0) + (1 / 2) * x 1 ^ 2

/-- Unfolding identity for `TauCeti.coshParaboloid2D`. -/
theorem coshParaboloid2D_def :
    coshParaboloid2D = fun x ↦ Real.cosh (x 0) + (1 / 2) * x 1 ^ 2 := by rfl

/-- Pointwise evaluation formula for `TauCeti.coshParaboloid2D`. -/
@[simp, grind =] theorem coshParaboloid2D_apply (x : EuclideanSpace ℝ (Fin 2)) :
    coshParaboloid2D x = Real.cosh (x 0) + (1 / 2) * x 1 ^ 2 := by rfl

/-- `TauCeti.coshParaboloid2D` is `C³`, satisfies `Ω₀₀(x) = cosh(x₀) > 0` and
`hessianDet2D coshParaboloid2D x = cosh(x₀)` for all `x`, yet its second Fréchet derivative is not
constant on `EuclideanSpace ℝ (Fin 2)`. -/
theorem contDiff_and_hessianDet2D_coshParaboloid2D :
    ContDiff ℝ 3 coshParaboloid2D ∧
      (∀ x, 0 < fderiv ℝ (fderiv ℝ coshParaboloid2D) x
        (EuclideanSpace.single 0 1) (EuclideanSpace.single 0 1)) ∧
      (∀ x, hessianDet2D coshParaboloid2D x = Real.cosh (x 0)) ∧
      fderiv ℝ (fderiv ℝ coshParaboloid2D) (EuclideanSpace.single 0 1) ≠
        fderiv ℝ (fderiv ℝ coshParaboloid2D) 0 := by
  let L₀ : StrongDual ℝ (EuclideanSpace ℝ (Fin 2)) := EuclideanSpace.proj 0
  let L₁ : StrongDual ℝ (EuclideanSpace ℝ (Fin 2)) := EuclideanSpace.proj 1
  have h_eq : coshParaboloid2D = fun x ↦ Real.cosh (L₀ x) + (1 / 2 : ℝ) * L₁ x ^ 2 := rfl
  have h_cd : ContDiff ℝ 3 coshParaboloid2D := by
    rw [h_eq]
    exact (Real.contDiff_cosh.comp L₀.contDiff).add (contDiff_const.mul (L₁.contDiff.pow 2))
  have h_d1 : ∀ x, fderiv ℝ coshParaboloid2D x = Real.sinh (x 0) • L₀ + x 1 • L₁ := fun x ↦ by
    rw [h_eq]
    have hd0 : HasFDerivAt (fun y ↦ Real.cosh (L₀ y)) (Real.sinh (x 0) • L₀) x :=
      (Real.hasDerivAt_cosh (L₀ x)).comp_hasFDerivAt x L₀.hasFDerivAt
    have hd1 : HasFDerivAt (fun y ↦ (1 / 2 : ℝ) * L₁ y ^ 2) (x 1 • L₁) x := by
      refine ((L₁.hasFDerivAt.pow 2).const_mul (1 / 2 : ℝ)).congr_fderiv ?_
      ext v; simp only [smul_apply, L₁, EuclideanSpace.coe_proj, smul_eq_mul]; ring
    exact (hd0.add hd1).fderiv
  have h_d2 : ∀ x, fderiv ℝ (fderiv ℝ coshParaboloid2D) x =
      (Real.cosh (x 0) • L₀).smulRight L₀ + L₁.smulRight L₁ := fun x ↦ by
    rw [funext h_d1]
    have hs0 : HasFDerivAt (fun y ↦ Real.sinh (L₀ y)) (Real.cosh (x 0) • L₀) x :=
      (Real.hasDerivAt_sinh (L₀ x)).comp_hasFDerivAt x L₀.hasFDerivAt
    exact ((hs0.smul_const L₀).add (L₁.hasFDerivAt.smul_const L₁)).fderiv
  refine ⟨h_cd, fun x ↦ ?_, fun x ↦ ?_, fun hconst ↦ ?_⟩
  · rw [h_d2 x]; simpa [L₀, L₁] using Real.cosh_pos (x 0)
  · rw [hessianDet2D_apply, h_d2 x]; simp [L₀, L₁]
  · have heval := congr($hconst (EuclideanSpace.single 0 1) (EuclideanSpace.single 0 1))
    rw [h_d2 (EuclideanSpace.single 0 1), h_d2 0] at heval
    simp only [add_apply, ContinuousLinearMap.smulRight_apply, smul_apply, L₀, L₁,
      EuclideanSpace.coe_proj, PiLp.single_apply, ↓reduceIte, one_ne_zero, smul_eq_mul,
      mul_one, PiLp.zero_apply, Real.cosh_zero] at heval
    have hgt : Real.cosh 0 < Real.cosh 1 :=
      Real.cosh_strictMonoOn (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr zero_le_one) zero_lt_one
    rw [Real.cosh_zero] at hgt; linarith

end TauCeti

end

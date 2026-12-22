module

public import PaperLib.Analysis.InnerProductSpace.PositivePerturbation
public import PaperLib.Analysis.InnerProductSpace.WeightedNorm

import PaperLib.Analysis.InnerProductSpace.BlockOperator
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Operator-Difference Schemes on Hilbert Spaces

Reusable theory of two-level and three-level operator-difference schemes on real inner product
and finite-dimensional Hilbert spaces, following Samarskii and Vabishchevich:
1. Positive-definite operators (`IsPosDefOp`), quadratic-form Loewner ordering (`FormLe`, `FormLt`)
   accommodating non-self-adjoint preconditioners, and energy inner products and norms
   (`ContinuousLinearMap.deformedInner`, `ContinuousLinearMap.deformedNorm`).
2. Canonical two-level schemes `τ⁻¹ • B (y^{n+1} - y^n) + A y^n = 0`: Samarskii's stability
   criterion `FormLe ((τ / 2) • A) B`, step-operator invertibility, and weighted two-level schemes
   `τ⁻¹ • B (y^{n+1} - y^n) + A (σ y^{n+1} + (1 - σ) y^n) = 0` for `σ ≥ 1 / 2`.
3. Canonical three-level schemes `(2τ)⁻¹ • B (y^{n+1} - y^{n-1}) + R (y^{n+1} - 2y^n + y^{n-1}) +
   A y^n = 0`: the three-level energy functional `threeLevelEnergy R A`, exact energy identities,
   and Samarskii's stability criterion `FormLe 0 B`, `IsPosDefOp A`, `FormLt ((1 / 4) • A) R`.

## Main declarations

- `NumericalAnalysis.IsPosDefOp`, `NumericalAnalysis.FormLe`, `NumericalAnalysis.FormLt`
- `NumericalAnalysis.IsTwoLevelStep`, `NumericalAnalysis.IsTwoLevelScheme`,
  `NumericalAnalysis.twoLevelStep_deformedNorm_le`, `NumericalAnalysis.twoLevelScheme_stability`,
  `NumericalAnalysis.isUnit_of_formLe_smul`
- `NumericalAnalysis.IsWeightedTwoLevelStep`, `NumericalAnalysis.IsWeightedTwoLevelScheme`,
  `NumericalAnalysis.isWeightedTwoLevelStep_iff_isTwoLevelStep`,
  `NumericalAnalysis.weightedTwoLevelScheme_stability`
- `NumericalAnalysis.threeLevelEnergy`, `NumericalAnalysis.IsThreeLevelStep`,
  `NumericalAnalysis.IsThreeLevelScheme`, `NumericalAnalysis.threeLevelStep_energy_eq`,
  `NumericalAnalysis.threeLevelScheme_stability`

## References

* Petr N. Vabishchevich, *Decoupling technology for systems of evolutionary equations*,
  arXiv:2408.13553 (2024) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open ContinuousLinearMap
open scoped InnerProductSpace

namespace NumericalAnalysis

/-! ### Positive-Definite Operators and Quadratic-Form Ordering -/

section PosDefAndOrder

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- A bounded real linear operator `A : H →L[ℝ] H` is self-adjoint and strictly positive
(`A = A^* > 0`) if it is symmetric and `⟪A x, x⟫_ℝ > 0` for every nonzero `x : H`. -/
@[expose]
def IsPosDefOp (A : H →L[ℝ] H) : Prop :=
  A.IsSymmetric ∧ ∀ x : H, x ≠ 0 → 0 < ⟪A x, x⟫_ℝ

theorem isPosDefOp_def {A : H →L[ℝ] H} :
    IsPosDefOp A ↔ A.IsSymmetric ∧ ∀ x : H, x ≠ 0 → 0 < ⟪A x, x⟫_ℝ := Iff.rfl

theorem isPosDefOp_iff {A : H →L[ℝ] H} :
    IsPosDefOp A ↔ A.IsSymmetric ∧ ∀ x : H, x ≠ 0 → 0 < ⟪A x, x⟫_ℝ := Iff.rfl

theorem IsPosDefOp.isSymmetric {A : H →L[ℝ] H} (hA : IsPosDefOp A) : A.IsSymmetric := hA.1

theorem IsPosDefOp.inner_pos {A : H →L[ℝ] H} (hA : IsPosDefOp A) {x : H} (hx : x ≠ 0) :
    0 < ⟪A x, x⟫_ℝ := hA.2 x hx

theorem IsPosDefOp.inner_nonneg {A : H →L[ℝ] H} (hA : IsPosDefOp A) (x : H) :
    0 ≤ ⟪A x, x⟫_ℝ := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · exact (hA.inner_pos hx).le

theorem IsPosDefOp.isPositive {A : H →L[ℝ] H} (hA : IsPosDefOp A) : A.IsPositive :=
  (ContinuousLinearMap.isPositive_iff A).mpr ⟨hA.isSymmetric, hA.inner_nonneg⟩

theorem IsPosDefOp.nonneg {A : H →L[ℝ] H} (hA : IsPosDefOp A) : 0 ≤ A :=
  ContinuousLinearMap.nonneg_iff_isPositive.mpr hA.isPositive

theorem IsPosDefOp.injective {A : H →L[ℝ] H} (hA : IsPosDefOp A) : Function.Injective A := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  by_contra hx0
  have hpos := hA.inner_pos hx0
  rw [hx, inner_zero_left] at hpos
  exact lt_irrefl 0 hpos

/-- For a symmetric positive operator `0 ≤ A`, `A.deformedNorm x ^ 2 = ⟪A x, x⟫_ℝ`. -/
theorem deformedNorm_sq_eq_inner {A : H →L[ℝ] H} (hA : 0 ≤ A) (x : H) :
    A.deformedNorm x ^ 2 = ⟪A x, x⟫_ℝ := by
  have hpos : A.IsPositive := ContinuousLinearMap.nonneg_iff_isPositive.mp hA
  rw [deformedNorm_def, deformedInner_apply, RCLike.re_to_real, ← hpos.inner_left_eq_inner_right]
  exact Real.sq_sqrt (hpos.inner_nonneg_left x)

/-- Monotonicity of squared energy norm equals monotonicity of the quadratic form. -/
theorem deformedNorm_le_iff_inner_le {A : H →L[ℝ] H} (hA : 0 ≤ A) (x y : H) :
    A.deformedNorm x ≤ A.deformedNorm y ↔ ⟪A x, x⟫_ℝ ≤ ⟪A y, y⟫_ℝ := by
  rw [← sq_le_sq₀ (deformedNorm_nonneg A x) (deformedNorm_nonneg A y),
    deformedNorm_sq_eq_inner hA x, deformedNorm_sq_eq_inner hA y]

/-- Quadratic-form Loewner order `FormLe C B` (`C ≤ B` in Samarskii's energy sense, i.e.,
`⟪C x, x⟫_ℝ ≤ ⟪B x, x⟫_ℝ` for all `x : H`), allowing non-self-adjoint `B` or `C`. -/
@[expose]
def FormLe (C B : H →L[ℝ] H) : Prop :=
  ∀ x : H, ⟪C x, x⟫_ℝ ≤ ⟪B x, x⟫_ℝ

theorem formLe_def {C B : H →L[ℝ] H} :
    FormLe C B ↔ ∀ x : H, ⟪C x, x⟫_ℝ ≤ ⟪B x, x⟫_ℝ := Iff.rfl

theorem formLe_iff {C B : H →L[ℝ] H} :
    FormLe C B ↔ ∀ x : H, ⟪C x, x⟫_ℝ ≤ ⟪B x, x⟫_ℝ := Iff.rfl

/-- Mathlib's Loewner order `C ≤ B` implies `FormLe C B`. -/
theorem formLe_of_le {C B : H →L[ℝ] H} (hCB : C ≤ B) : FormLe C B := fun x ↦ by
  have hpos := (ContinuousLinearMap.le_def.mp hCB).re_inner_nonneg_left x
  simpa [sub_apply, inner_sub_left, sub_nonneg] using hpos

/-- For self-adjoint operators, `FormLe C B` coincides with Mathlib's Loewner order `C ≤ B`. -/
theorem formLe_iff_le_of_isSymmetric {C B : H →L[ℝ] H}
    (hC : C.IsSymmetric) (hB : B.IsSymmetric) : FormLe C B ↔ C ≤ B := by
  refine ⟨fun h ↦ ContinuousLinearMap.le_def.mpr ?_, formLe_of_le⟩
  refine (ContinuousLinearMap.isPositive_iff (B - C)).mpr ⟨hB.sub hC, fun x ↦ ?_⟩
  simpa [sub_apply, inner_sub_left, sub_nonneg] using h x

theorem formLe_refl (B : H →L[ℝ] H) : FormLe B B := fun _ ↦ le_rfl

theorem FormLe.trans {A B C : H →L[ℝ] H} (hAB : FormLe A B) (hBC : FormLe B C) :
    FormLe A C := fun x ↦ (hAB x).trans (hBC x)

/-- Strict quadratic-form order `FormLt C B` (`C < B` in Samarskii's sense, i.e.,
`⟪C x, x⟫_ℝ < ⟪B x, x⟫_ℝ` for all nonzero `x : H`). -/
@[expose]
def FormLt (C B : H →L[ℝ] H) : Prop :=
  ∀ x : H, x ≠ 0 → ⟪C x, x⟫_ℝ < ⟪B x, x⟫_ℝ

theorem formLt_def {C B : H →L[ℝ] H} :
    FormLt C B ↔ ∀ x : H, x ≠ 0 → ⟪C x, x⟫_ℝ < ⟪B x, x⟫_ℝ := Iff.rfl

theorem formLt_iff {C B : H →L[ℝ] H} :
    FormLt C B ↔ ∀ x : H, x ≠ 0 → ⟪C x, x⟫_ℝ < ⟪B x, x⟫_ℝ := Iff.rfl

theorem FormLt.formLe {C B : H →L[ℝ] H} (hCB : FormLt C B) : FormLe C B := fun x ↦ by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · exact (hCB x hx).le

theorem injective_of_formLt_zero {B : H →L[ℝ] H} (hB : FormLt 0 B) :
    Function.Injective B := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  by_contra hx0
  have hlt := hB x hx0
  simp [hx] at hlt

theorem IsPosDefOp.formLt_smul {A : H →L[ℝ] H} (hA : IsPosDefOp A) {c : ℝ} (hc : 0 < c) :
    FormLt 0 (c • A) := fun x hx ↦ by
  simp only [zero_apply, inner_zero_left, smul_apply, inner_smul_left, RCLike.conj_to_real]
  exact mul_pos hc (hA.inner_pos hx)

theorem IsPosDefOp.formLt_zero {A : H →L[ℝ] H} (hA : IsPosDefOp A) : FormLt 0 A :=
  fun x hx ↦ by simpa using hA.inner_pos hx

theorem FormLe.trans_formLt {D C B : H →L[ℝ] H} (hDC : FormLe D C) (hCB : FormLt C B) :
    FormLt D B := fun x hx ↦ (hDC x).trans_lt (hCB x hx)

theorem FormLt.trans_formLe {D C B : H →L[ℝ] H} (hDC : FormLt D C) (hCB : FormLe C B) :
    FormLt D B := fun x hx ↦ (hDC x hx).trans_le (hCB x)

theorem isPosDefOp_iff_formLt_zero {A : H →L[ℝ] H} (hAsym : A.IsSymmetric) :
    IsPosDefOp A ↔ FormLt 0 A := by
  simp [isPosDefOp_iff, formLt_iff, hAsym]

theorem isPosDefOp_one : IsPosDefOp (1 : H →L[ℝ] H) :=
  ⟨ContinuousLinearMap.isPositive_one.isSymmetric, fun x hx ↦ by
    simpa [real_inner_self_eq_norm_sq] using sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hx)⟩

theorem IsPosDefOp.smul {A : H →L[ℝ] H} (hA : IsPosDefOp A) {c : ℝ} (hc : 0 < c) :
    IsPosDefOp (c • A) :=
  ⟨(hA.isPositive.smul_of_nonneg hc.le).isSymmetric, fun x hx ↦ by
    simpa [inner_smul_left] using mul_pos hc (hA.inner_pos hx)⟩

theorem IsPosDefOp.add_nonneg {A B : H →L[ℝ] H} (hA : IsPosDefOp A) (hB : 0 ≤ B) :
    IsPosDefOp (A + B) := by
  have hBpos := ContinuousLinearMap.nonneg_iff_isPositive.mp hB
  refine ⟨hA.isSymmetric.add hBpos.isSymmetric, fun x hx ↦ ?_⟩
  rw [add_apply, inner_add_left]
  exact add_pos_of_pos_of_nonneg (hA.inner_pos hx) (hBpos.inner_nonneg_left x)

section FiniteDimPosDef

variable [FiniteDimensional ℝ H]

private lemma isUnit_of_injective {B : H →L[ℝ] H}
    (hB : Function.Injective B) : IsUnit B := by
  let e : H ≃ₗ[ℝ] H := LinearEquiv.ofBijective (B : H →ₗ[ℝ] H)
    ⟨hB, LinearMap.injective_iff_surjective.mp hB⟩
  exact isUnit_iff_exists.mpr ⟨(e.symm : H →ₗ[ℝ] H).toContinuousLinearMap,
    by ext x; exact e.apply_symm_apply x,
    by ext x; exact e.symm_apply_apply x⟩

/-- On a finite-dimensional real Hilbert space, `IsPosDefOp A` is equivalent to
`IsStrictlyPositive A`. -/
theorem isPosDefOp_iff_isStrictlyPositive {A : H →L[ℝ] H} :
    IsPosDefOp A ↔ IsStrictlyPositive A := by
  have : CompleteSpace H := FiniteDimensional.completeSpace ℝ H
  constructor
  · intro hA
    exact IsStrictlyPositive.iff_of_unital.mpr ⟨hA.nonneg, isUnit_of_injective hA.injective⟩
  · intro hsp
    obtain ⟨hsa, c, hc, hcoer⟩ :=
      ContinuousLinearMap.isStrictlyPositive_iff_exists_coercive.mp hsp
    refine ⟨ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hsa, fun x hx ↦ ?_⟩
    rw [hsa.isSymmetric.apply_clm x x]
    exact lt_of_lt_of_le (mul_pos hc (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hx))) (hcoer x)

theorem IsPosDefOp.isStrictlyPositive {A : H →L[ℝ] H} (hA : IsPosDefOp A) :
    IsStrictlyPositive A :=
  isPosDefOp_iff_isStrictlyPositive.mp hA

theorem IsPosDefOp.isUnit {A : H →L[ℝ] H} (hA : IsPosDefOp A) : IsUnit A :=
  hA.isStrictlyPositive.isUnit

theorem IsPosDefOp.isSelfAdjoint {A : H →L[ℝ] H} (hA : IsPosDefOp A) : IsSelfAdjoint A :=
  hA.isStrictlyPositive.isSelfAdjoint

/-- Any operator `B : H →L[ℝ] H` satisfying `FormLt 0 B` on a finite-dimensional real Hilbert
space is invertible (`IsUnit B`), even when `B` is non-self-adjoint. -/
theorem isUnit_of_formLt_zero {B : H →L[ℝ] H} (hB : FormLt 0 B) : IsUnit B :=
  isUnit_of_injective (injective_of_formLt_zero hB)

/-- On a finite-dimensional real Hilbert space, if `IsPosDefOp A`, `0 < c`, and
`FormLe (c • A) B`, then `B` is invertible (`IsUnit B`). -/
theorem isUnit_of_formLe_smul {A B : H →L[ℝ] H} (hA : IsPosDefOp A) {c : ℝ} (hc : 0 < c)
    (hAB : FormLe (c • A) B) : IsUnit B :=
  isUnit_of_formLt_zero ((hA.formLt_smul hc).trans_formLe hAB)

/-- The inverse operator `(↑hA.isUnit.unit⁻¹ : H →L[ℝ] H)` of a positive-definite operator `A`. -/
@[expose]
def IsPosDefOp.inv {A : H →L[ℝ] H} (hA : IsPosDefOp A) : H →L[ℝ] H :=
  (↑hA.isUnit.unit⁻¹ : H →L[ℝ] H)

@[simp, grind =]
theorem IsPosDefOp.comp_inv {A : H →L[ℝ] H} (hA : IsPosDefOp A) : A ∘L hA.inv = 1 :=
  hA.isUnit.unit.mul_inv

@[simp, grind =]
theorem IsPosDefOp.inv_comp {A : H →L[ℝ] H} (hA : IsPosDefOp A) : hA.inv ∘L A = 1 :=
  hA.isUnit.unit.inv_mul

@[simp, grind =]
theorem IsPosDefOp.apply_inv {A : H →L[ℝ] H} (hA : IsPosDefOp A) (x : H) :
    A (hA.inv x) = x :=
  DFunLike.congr_fun hA.comp_inv x

@[simp, grind =]
theorem IsPosDefOp.inv_apply {A : H →L[ℝ] H} (hA : IsPosDefOp A) (x : H) :
    hA.inv (A x) = x :=
  DFunLike.congr_fun hA.inv_comp x

theorem IsPosDefOp.inv_isPosDefOp {A : H →L[ℝ] H} (hA : IsPosDefOp A) :
    IsPosDefOp hA.inv := by
  have : CompleteSpace H := FiniteDimensional.completeSpace ℝ H
  exact isPosDefOp_iff_isStrictlyPositive.mpr (Units.isStrictlyPositive_inv hA.isStrictlyPositive)

theorem IsPosDefOp.cfcSqrt_isPosDefOp {A : H →L[ℝ] H} (hA : IsPosDefOp A) :
    IsPosDefOp (CFC.sqrt A) := by
  have : CompleteSpace H := FiniteDimensional.completeSpace ℝ H
  exact isPosDefOp_iff_isStrictlyPositive.mpr
    (ContinuousLinearMap.isStrictlyPositive_cfcSqrt hA.isStrictlyPositive)

theorem IsPosDefOp.invSqrt_isPosDefOp {A : H →L[ℝ] H} (hA : IsPosDefOp A) :
    IsPosDefOp A.invSqrt := by
  have : CompleteSpace H := FiniteDimensional.completeSpace ℝ H
  exact isPosDefOp_iff_isStrictlyPositive.mpr
    (ContinuousLinearMap.isStrictlyPositive_invSqrt hA.isStrictlyPositive)

theorem IsPosDefOp.deformedNorm_eq_norm_cfcSqrt {A : H →L[ℝ] H} (hA : IsPosDefOp A) (x : H) :
    A.deformedNorm x = ‖CFC.sqrt A x‖ := by
  have : CompleteSpace H := FiniteDimensional.completeSpace ℝ H
  rw [deformedNorm_def, deformedInner_apply, RCLike.re_to_real,
    ContinuousLinearMap.inner_apply_eq_inner_cfcSqrt hA.nonneg x,
    real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]

theorem IsPosDefOp.inv_deformedNorm_eq_norm_invSqrt {A : H →L[ℝ] H} (hA : IsPosDefOp A) (x : H) :
    hA.inv.deformedNorm x = ‖A.invSqrt x‖ := by
  have : CompleteSpace H := FiniteDimensional.completeSpace ℝ H
  have hsq : A.invSqrt ∘L A.invSqrt = hA.inv := by
    have h1 : A.invSqrt ∘L A.invSqrt = Ring.inverse A :=
      ContinuousLinearMap.invSqrt_comp_invSqrt_eq_inv hA.isStrictlyPositive
    have h2 : Ring.inverse A = hA.inv := Ring.inverse_unit hA.isUnit.unit
    exact h1.trans h2
  have hnorm2 : hA.inv.deformedNorm x ^ 2 = ‖A.invSqrt x‖ ^ 2 := by
    rw [deformedNorm_sq_eq_inner hA.inv_isPosDefOp.nonneg x, ← hsq, comp_apply,
      (ContinuousLinearMap.isSelfAdjoint_invSqrt A).isSymmetric.apply_clm (A.invSqrt x) x,
      real_inner_self_eq_norm_sq]
  exact (sq_eq_sq₀ (deformedNorm_nonneg _ _) (norm_nonneg _)).mp hnorm2

end FiniteDimPosDef

end PosDefAndOrder

/-! ### Two-Level and Weighted Two-Level Operator-Difference Schemes -/

section TwoLevelSchemes

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Single step of the canonical two-level operator-difference scheme
`τ⁻¹ • B (yNext - yPrev) + A yPrev = 0`. -/
@[expose]
def IsTwoLevelStep (B A : H →L[ℝ] H) (τ : ℝ) (yPrev yNext : H) : Prop :=
  τ⁻¹ • B (yNext - yPrev) + A yPrev = 0

theorem isTwoLevelStep_def {B A : H →L[ℝ] H} {τ : ℝ} {yPrev yNext : H} :
    IsTwoLevelStep B A τ yPrev yNext ↔ τ⁻¹ • B (yNext - yPrev) + A yPrev = 0 := Iff.rfl

@[simp, grind =]
theorem isTwoLevelStep_iff {B A : H →L[ℝ] H} {τ : ℝ} {yPrev yNext : H} :
    IsTwoLevelStep B A τ yPrev yNext ↔ τ⁻¹ • B (yNext - yPrev) + A yPrev = 0 := Iff.rfl

/-- Trajectory predicate for the canonical two-level operator-difference scheme
`τ⁻¹ • B (y (n + 1) - y n) + A (y n) = 0` for all `n : ℕ`. -/
@[expose]
def IsTwoLevelScheme (B A : H →L[ℝ] H) (τ : ℝ) (y : ℕ → H) : Prop :=
  ∀ n : ℕ, IsTwoLevelStep B A τ (y n) (y (n + 1))

theorem isTwoLevelScheme_def {B A : H →L[ℝ] H} {τ : ℝ} {y : ℕ → H} :
    IsTwoLevelScheme B A τ y ↔ ∀ n : ℕ, IsTwoLevelStep B A τ (y n) (y (n + 1)) := Iff.rfl

private lemma twoLevel_rewrite {B A : H →L[ℝ] H} {τ : ℝ} (hτ : τ ≠ 0) (yPrev yNext : H) :
    τ⁻¹ • B (yNext - yPrev) + A yPrev =
      τ⁻¹ • (B - (τ / 2) • A) (yNext - yPrev) + (1 / 2 : ℝ) • A (yNext + yPrev) := by
  have h1 : τ⁻¹ * (τ / 2) = (1 / 2 : ℝ) := by field_simp
  simp only [sub_apply, smul_apply, smul_sub, smul_smul, h1, map_sub, map_add]
  module

/-- Single-step quadratic-form monotonicity for the canonical two-level scheme: if `0 < τ`,
`A.IsSymmetric`, and `FormLe ((τ / 2) • A) B`, then `⟪A yNext, yNext⟫_ℝ ≤ ⟪A yPrev, yPrev⟫_ℝ`. -/
theorem twoLevelStep_inner_le {B A : H →L[ℝ] H} {τ : ℝ} (hτ : 0 < τ)
    (hAsym : A.IsSymmetric) (hBA : FormLe ((τ / 2) • A) B)
    {yPrev yNext : H} (hstep : IsTwoLevelStep B A τ yPrev yNext) :
    ⟪A yNext, yNext⟫_ℝ ≤ ⟪A yPrev, yPrev⟫_ℝ := by
  set d : H := yNext - yPrev
  have hrew : τ⁻¹ • (B - (τ / 2) • A) d + (1 / 2 : ℝ) • A (yNext + yPrev) = 0 := by
    rw [← twoLevel_rewrite hτ.ne' yPrev yNext]
    exact isTwoLevelStep_iff.mp hstep
  have hinner :
      ⟪τ⁻¹ • (B - (τ / 2) • A) d + (1 / 2 : ℝ) • A (yNext + yPrev), d⟫_ℝ = 0 := by
    rw [hrew, inner_zero_left]
  have hsym : ⟪A (yNext + yPrev), d⟫_ℝ = ⟪A yNext, yNext⟫_ℝ - ⟪A yPrev, yPrev⟫_ℝ := by
    have hcross : ⟪A yPrev, yNext⟫_ℝ = ⟪A yNext, yPrev⟫_ℝ := by
      rw [hAsym.apply_clm yPrev yNext, real_inner_comm]
    simp only [d, map_add, inner_add_left, inner_sub_right]
    linarith
  have hd_nonneg : 0 ≤ ⟪(B - (τ / 2) • A) d, d⟫_ℝ := by
    have hle := hBA d
    simpa [sub_apply, inner_sub_left, sub_nonneg] using hle
  rw [inner_add_left, inner_smul_left, inner_smul_left, RCLike.conj_to_real,
    RCLike.conj_to_real, hsym] at hinner
  have hτinv : 0 < τ⁻¹ := inv_pos.mpr hτ
  have hfirst : 0 ≤ τ⁻¹ * ⟪(B - (τ / 2) • A) d, d⟫_ℝ := mul_nonneg hτinv.le hd_nonneg
  linarith

/-- Single-step energy-norm monotonicity for the canonical two-level scheme. -/
theorem twoLevelStep_deformedNorm_le {B A : H →L[ℝ] H} {τ : ℝ} (hτ : 0 < τ)
    (hA : 0 ≤ A) (hBA : FormLe ((τ / 2) • A) B)
    {yPrev yNext : H} (hstep : IsTwoLevelStep B A τ yPrev yNext) :
    A.deformedNorm yNext ≤ A.deformedNorm yPrev := by
  have hAsym := (ContinuousLinearMap.nonneg_iff_isPositive.mp hA).isSymmetric
  exact (deformedNorm_le_iff_inner_le hA yNext yPrev).mpr
    (twoLevelStep_inner_le hτ hAsym hBA hstep)

/-- **Samarskii's Canonical Two-Level Stability Theorem**: under `0 < τ`, `IsPosDefOp A`, and
`FormLe ((τ / 2) • A) B`, any trajectory `y : ℕ → H` of `IsTwoLevelScheme B A τ y` satisfies
`A.deformedNorm (y n) ≤ A.deformedNorm (y 0)` for all `n : ℕ`. -/
theorem twoLevelScheme_stability {B A : H →L[ℝ] H} {τ : ℝ} (hτ : 0 < τ)
    (hA : IsPosDefOp A) (hBA : FormLe ((τ / 2) • A) B)
    {y : ℕ → H} (hy : IsTwoLevelScheme B A τ y) (n : ℕ) :
    A.deformedNorm (y n) ≤ A.deformedNorm (y 0) := by
  induction n with
  | zero => exact le_rfl
  | succ k ih =>
    exact (twoLevelStep_deformedNorm_le hτ hA.nonneg hBA (hy k)).trans ih

/-- Unique solvability of a canonical two-level step on a finite-dimensional real Hilbert space
when `0 < τ`, `IsPosDefOp A`, and `FormLe ((τ / 2) • A) B`. -/
theorem existsUnique_twoLevelStep [FiniteDimensional ℝ H] {B A : H →L[ℝ] H} {τ : ℝ}
    (hτ : 0 < τ) (hA : IsPosDefOp A) (hBA : FormLe ((τ / 2) • A) B) (yPrev : H) :
    ∃! yNext : H, IsTwoLevelStep B A τ yPrev yNext := by
  have hBunit : IsUnit B := isUnit_of_formLe_smul hA (half_pos hτ) hBA
  set Binv : H →L[ℝ] H := (↑hBunit.unit⁻¹ : H →L[ℝ] H)
  have hBB : ∀ z : H, B (Binv z) = z := DFunLike.congr_fun hBunit.unit.mul_inv
  refine ⟨yPrev - τ • Binv (A yPrev), ?_, fun yNext hyNext ↦ ?_⟩
  · dsimp only
    rw [isTwoLevelStep_iff, sub_sub_cancel_left, map_neg, map_smul, hBB, smul_neg, smul_smul,
      inv_mul_cancel₀ hτ.ne', one_smul, neg_add_cancel]
  · dsimp only at hyNext
    rw [isTwoLevelStep_iff] at hyNext
    have hinj := (isUnit_iff_bijective.mp hBunit).injective
    have hsub1 : B (yNext - yPrev) = - (τ • A yPrev) := by
      have h0 : τ • (τ⁻¹ • B (yNext - yPrev) + A yPrev) = τ • (0 : H) := congrArg (τ • ·) hyNext
      rw [smul_add, smul_smul, mul_inv_cancel₀ hτ.ne', one_smul, smul_zero] at h0
      exact eq_neg_of_add_eq_zero_left h0
    have hsub2 : B (- (τ • Binv (A yPrev))) = - (τ • A yPrev) := by
      rw [map_neg, map_smul, hBB]
    have h2 := hinj (hsub1.trans hsub2.symm)
    rw [sub_eq_iff_eq_add.mp h2, neg_add_eq_sub]

/-- Single step of the weighted two-level operator-difference scheme
`τ⁻¹ • B (yNext - yPrev) + A (σ • yNext + (1 - σ) • yPrev) = 0`. -/
@[expose]
def IsWeightedTwoLevelStep (B A : H →L[ℝ] H) (τ σ : ℝ) (yPrev yNext : H) : Prop :=
  τ⁻¹ • B (yNext - yPrev) + A (σ • yNext + (1 - σ) • yPrev) = 0

theorem isWeightedTwoLevelStep_def {B A : H →L[ℝ] H} {τ σ : ℝ} {yPrev yNext : H} :
    IsWeightedTwoLevelStep B A τ σ yPrev yNext ↔
      τ⁻¹ • B (yNext - yPrev) + A (σ • yNext + (1 - σ) • yPrev) = 0 := Iff.rfl

@[simp, grind =]
theorem isWeightedTwoLevelStep_iff {B A : H →L[ℝ] H} {τ σ : ℝ} {yPrev yNext : H} :
    IsWeightedTwoLevelStep B A τ σ yPrev yNext ↔
      τ⁻¹ • B (yNext - yPrev) + A (σ • yNext + (1 - σ) • yPrev) = 0 := Iff.rfl

/-- Trajectory predicate for the weighted two-level operator-difference scheme
`τ⁻¹ • B (y (n + 1) - y n) + A (σ • y (n + 1) + (1 - σ) • y n) = 0` for all `n : ℕ`. -/
@[expose]
def IsWeightedTwoLevelScheme (B A : H →L[ℝ] H) (τ σ : ℝ) (y : ℕ → H) : Prop :=
  ∀ n : ℕ, IsWeightedTwoLevelStep B A τ σ (y n) (y (n + 1))

theorem isWeightedTwoLevelScheme_def {B A : H →L[ℝ] H} {τ σ : ℝ} {y : ℕ → H} :
    IsWeightedTwoLevelScheme B A τ σ y ↔
      ∀ n : ℕ, IsWeightedTwoLevelStep B A τ σ (y n) (y (n + 1)) := Iff.rfl

/-- Algebraic equivalence between the weighted two-level scheme with preconditioner `B` and the
canonical two-level scheme with preconditioner `B + (σ * τ) • A`. -/
theorem isWeightedTwoLevelStep_iff_isTwoLevelStep {B A : H →L[ℝ] H} {τ : ℝ} (hτ : τ ≠ 0)
    (σ : ℝ) (yPrev yNext : H) :
    IsWeightedTwoLevelStep B A τ σ yPrev yNext ↔
      IsTwoLevelStep (B + (σ * τ) • A) A τ yPrev yNext := by
  rw [isWeightedTwoLevelStep_iff, isTwoLevelStep_iff]
  have h1 : τ⁻¹ * (σ * τ) = σ := by field_simp
  have hlhs :
      τ⁻¹ • B (yNext - yPrev) + A (σ • yNext + (1 - σ) • yPrev) =
        τ⁻¹ • (B + (σ * τ) • A) (yNext - yPrev) + A yPrev := by
    simp only [add_apply, smul_apply, map_add, map_sub, map_smul, smul_sub, smul_add, smul_smul, h1]
    module
  rw [hlhs]

/-- Quadratic-form bound `FormLe ((τ / 2) • A) (B + (σ * τ) • A)` for `0 < τ`, `0 ≤ B`, `0 ≤ A`,
and `1 / 2 ≤ σ`. -/
theorem formLe_weighted_preconditioner {B A : H →L[ℝ] H} {τ σ : ℝ} (hτ : 0 < τ)
    (hB : 0 ≤ B) (hA : 0 ≤ A) (hσ : 1 / 2 ≤ σ) :
    FormLe ((τ / 2) • A) (B + (σ * τ) • A) := by
  have hBpos := ContinuousLinearMap.nonneg_iff_isPositive.mp hB
  have hApos := ContinuousLinearMap.nonneg_iff_isPositive.mp hA
  intro x
  simp only [smul_apply, add_apply, inner_add_left, inner_smul_left, RCLike.conj_to_real]
  have hBx : 0 ≤ ⟪B x, x⟫_ℝ := hBpos.inner_nonneg_left x
  have hAx : 0 ≤ ⟪A x, x⟫_ℝ := hApos.inner_nonneg_left x
  have hτAx : 0 ≤ τ * ⟪A x, x⟫_ℝ := mul_nonneg hτ.le hAx
  have h1 : (τ / 2) * ⟪A x, x⟫_ℝ ≤ (σ * τ) * ⟪A x, x⟫_ℝ := by
    rw [show (τ / 2) * ⟪A x, x⟫_ℝ = (1 / 2 : ℝ) * (τ * ⟪A x, x⟫_ℝ) by ring,
      show (σ * τ) * ⟪A x, x⟫_ℝ = σ * (τ * ⟪A x, x⟫_ℝ) by ring]
    exact mul_le_mul_of_nonneg_right hσ hτAx
  linarith

/-- Single-step energy monotonicity for the weighted two-level scheme with `IsPosDefOp B`,
`0 ≤ A`, `0 < τ`, and `1 / 2 ≤ σ`. -/
theorem weightedTwoLevelStep_deformedNorm_le {B A : H →L[ℝ] H} {τ σ : ℝ} (hτ : 0 < τ)
    (hB : IsPosDefOp B) (hA : 0 ≤ A) (hσ : 1 / 2 ≤ σ)
    {yPrev yNext : H} (hstep : IsWeightedTwoLevelStep B A τ σ yPrev yNext) :
    B.deformedNorm yNext ≤ B.deformedNorm yPrev := by
  have hApos := ContinuousLinearMap.nonneg_iff_isPositive.mp hA
  set ySigma : H := σ • yNext + (1 - σ) • yPrev
  have hySigma_eq : ySigma = (σ - 1 / 2) • (yNext - yPrev) + (1 / 2 : ℝ) • (yNext + yPrev) := by
    simp only [ySigma]
    module
  have h0 : ⟪τ⁻¹ • B (yNext - yPrev) + A ySigma, ySigma⟫_ℝ = 0 := by
    rw [isWeightedTwoLevelStep_iff.mp hstep, inner_zero_left]
  have hsymB : ⟪B (yNext - yPrev), (1 / 2 : ℝ) • (yNext + yPrev)⟫_ℝ =
      (1 / 2 : ℝ) * (⟪B yNext, yNext⟫_ℝ - ⟪B yPrev, yPrev⟫_ℝ) := by
    have hcross : ⟪B yPrev, yNext⟫_ℝ = ⟪B yNext, yPrev⟫_ℝ := by
      rw [hB.isSymmetric.apply_clm yPrev yNext, real_inner_comm]
    simp only [map_sub, inner_sub_left, inner_add_right, inner_smul_right]
    linarith
  have hBdiff :
      ⟪B (yNext - yPrev), ySigma⟫_ℝ =
        (σ - 1 / 2) * ⟪B (yNext - yPrev), yNext - yPrev⟫_ℝ +
          (1 / 2 : ℝ) * (⟪B yNext, yNext⟫_ℝ - ⟪B yPrev, yPrev⟫_ℝ) := by
    rw [hySigma_eq, inner_add_right, inner_smul_right, hsymB]
  rw [inner_add_left, inner_smul_left, RCLike.conj_to_real, hBdiff] at h0
  have h1 : 0 ≤ τ⁻¹ * ((σ - 1 / 2) * ⟪B (yNext - yPrev), yNext - yPrev⟫_ℝ) :=
    mul_nonneg (inv_pos.mpr hτ).le (mul_nonneg (sub_nonneg.mpr hσ) (hB.inner_nonneg _))
  have h2 : 0 ≤ ⟪A ySigma, ySigma⟫_ℝ := hApos.inner_nonneg_left ySigma
  have hτinv : 0 < τ⁻¹ := inv_pos.mpr hτ
  have hinner_le : ⟪B yNext, yNext⟫_ℝ ≤ ⟪B yPrev, yPrev⟫_ℝ := by
    have hmul : τ⁻¹ * ((1 / 2 : ℝ) * (⟪B yNext, yNext⟫_ℝ - ⟪B yPrev, yPrev⟫_ℝ)) ≤ 0 := by
      linarith
    have hsub : ⟪B yNext, yNext⟫_ℝ - ⟪B yPrev, yPrev⟫_ℝ ≤ 0 := by nlinarith
    linarith
  exact (deformedNorm_le_iff_inner_le hB.nonneg yNext yPrev).mpr hinner_le

/-- **Samarskii's Weighted Two-Level Stability Theorem**: under `0 < τ`, `IsPosDefOp B`,
`0 ≤ A`, and `1 / 2 ≤ σ`, any trajectory `y : ℕ → H` of `IsWeightedTwoLevelScheme B A τ σ y`
satisfies `B.deformedNorm (y n) ≤ B.deformedNorm (y 0)` for all `n : ℕ`. -/
theorem weightedTwoLevelScheme_stability {B A : H →L[ℝ] H} {τ σ : ℝ} (hτ : 0 < τ)
    (hB : IsPosDefOp B) (hA : 0 ≤ A) (hσ : 1 / 2 ≤ σ)
    {y : ℕ → H} (hy : IsWeightedTwoLevelScheme B A τ σ y) (n : ℕ) :
    B.deformedNorm (y n) ≤ B.deformedNorm (y 0) := by
  induction n with
  | zero => exact le_rfl
  | succ k ih =>
    exact (weightedTwoLevelStep_deformedNorm_le hτ hB hA hσ (hy k)).trans ih

/-- Unique solvability of a weighted two-level step on a finite-dimensional real Hilbert space
when `0 < τ`, `IsPosDefOp B`, `0 ≤ A`, and `0 ≤ σ`. -/
theorem existsUnique_weightedTwoLevelStep [FiniteDimensional ℝ H] {B A : H →L[ℝ] H}
    {τ σ : ℝ} (hτ : 0 < τ) (hB : IsPosDefOp B) (hA : 0 ≤ A) (hσ : 0 ≤ σ) (yPrev : H) :
    ∃! yNext : H, IsWeightedTwoLevelStep B A τ σ yPrev yNext := by
  have hApos := ContinuousLinearMap.nonneg_iff_isPositive.mp hA
  have hBA : IsPosDefOp (B + (σ * τ) • A) :=
    hB.add_nonneg (ContinuousLinearMap.nonneg_iff_isPositive.mpr
      (hApos.smul_of_nonneg (mul_nonneg hσ hτ.le)))
  have hunit := hBA.isUnit
  set M : H →L[ℝ] H := B + (σ * τ) • A
  set Minv : H →L[ℝ] H := (↑hunit.unit⁻¹ : H →L[ℝ] H)
  have hMM : ∀ z : H, M (Minv z) = z := DFunLike.congr_fun hunit.unit.mul_inv
  have hStep : ∀ z : H,
      IsWeightedTwoLevelStep B A τ σ yPrev z ↔ M (z - yPrev) = - (τ • A yPrev) := by
    intro z
    rw [isWeightedTwoLevelStep_iff_isTwoLevelStep hτ.ne' σ yPrev z, isTwoLevelStep_iff]
    constructor
    · intro h
      have h0 : τ • (τ⁻¹ • M (z - yPrev) + A yPrev) = τ • (0 : H) := congrArg (τ • ·) h
      rw [smul_add, smul_smul, mul_inv_cancel₀ hτ.ne', one_smul, smul_zero] at h0
      exact eq_neg_of_add_eq_zero_left h0
    · intro h
      rw [h, smul_neg, smul_smul, inv_mul_cancel₀ hτ.ne', one_smul, neg_add_cancel]
  refine ⟨yPrev - τ • Minv (A yPrev), ?_, fun z hz ↦ ?_⟩
  · dsimp only
    rw [hStep, sub_sub_cancel_left, map_neg, map_smul, hMM]
  · dsimp only at hz
    have hEq : M (z - yPrev) = M (- (τ • Minv (A yPrev))) := by
      rw [(hStep z).mp hz, map_neg, map_smul, hMM]
    rw [sub_eq_iff_eq_add.mp (hBA.injective hEq), neg_add_eq_sub]

end TwoLevelSchemes

/-! ### Three-Level Operator-Difference Schemes and Energy Stability -/

section ThreeLevelSchemes

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Three-level energy functional `ℰ^{n+1}` associated with operators `R` and `A` at consecutive
states `u = y^n` and `v = y^{n+1}`:
`ℰ(u, v) = (1 / 4) ⟪A (v + u), v + u⟫ + ⟪R (v - u), v - u⟫ - (1 / 4) ⟪A (v - u), v - u⟫`. -/
@[expose]
def threeLevelEnergy (R A : H →L[ℝ] H) (u v : H) : ℝ :=
  (1 / 4 : ℝ) * ⟪A (v + u), v + u⟫_ℝ + ⟪R (v - u), v - u⟫_ℝ -
    (1 / 4 : ℝ) * ⟪A (v - u), v - u⟫_ℝ

theorem threeLevelEnergy_def {R A : H →L[ℝ] H} {u v : H} :
    threeLevelEnergy R A u v =
      (1 / 4 : ℝ) * ⟪A (v + u), v + u⟫_ℝ + ⟪R (v - u), v - u⟫_ℝ -
        (1 / 4 : ℝ) * ⟪A (v - u), v - u⟫_ℝ := rfl

/-- Decomposition of `threeLevelEnergy R A u v` into the `A`-norm of `(v + u) / 2` plus the
`(R - (1 / 4) • A)`-quadratic form of `v - u`. -/
theorem threeLevelEnergy_eq (R A : H →L[ℝ] H) (u v : H) :
    threeLevelEnergy R A u v =
      ⟪A ((1 / 2 : ℝ) • (v + u)), (1 / 2 : ℝ) • (v + u)⟫_ℝ +
        ⟪(R - (1 / 4 : ℝ) • A) (v - u), v - u⟫_ℝ := by
  simp only [threeLevelEnergy_def, map_smul, inner_smul_left, inner_smul_right,
    RCLike.conj_to_real, sub_apply, smul_apply, inner_sub_left]
  ring

theorem threeLevelEnergy_nonneg {R A : H →L[ℝ] H} (hA : 0 ≤ A)
    (hRA : FormLe ((1 / 4 : ℝ) • A) R) (u v : H) :
    0 ≤ threeLevelEnergy R A u v := by
  rw [threeLevelEnergy_eq]
  have hApos := ContinuousLinearMap.nonneg_iff_isPositive.mp hA
  have h1 : 0 ≤ ⟪A ((1 / 2 : ℝ) • (v + u)), (1 / 2 : ℝ) • (v + u)⟫_ℝ :=
    hApos.inner_nonneg_left _
  have h2 : 0 ≤ ⟪(R - (1 / 4 : ℝ) • A) (v - u), v - u⟫_ℝ := by
    have hle := hRA (v - u)
    simpa [sub_apply, smul_apply, inner_sub_left, inner_smul_left, sub_nonneg] using hle
  exact add_nonneg h1 h2

theorem threeLevelEnergy_eq_zero_iff {R A : H →L[ℝ] H} (hA : IsPosDefOp A)
    (hRA : FormLt ((1 / 4 : ℝ) • A) R) (u v : H) :
    threeLevelEnergy R A u v = 0 ↔ u = 0 ∧ v = 0 := by
  refine ⟨fun h0 ↦ ?_, ?_⟩
  · rw [threeLevelEnergy_eq] at h0
    have h1 : 0 ≤ ⟪A ((1 / 2 : ℝ) • (v + u)), (1 / 2 : ℝ) • (v + u)⟫_ℝ := hA.inner_nonneg _
    have h2 : 0 ≤ ⟪(R - (1 / 4 : ℝ) • A) (v - u), v - u⟫_ℝ := by
      have hle := hRA.formLe (v - u)
      simpa [sub_apply, smul_apply, inner_sub_left, inner_smul_left, sub_nonneg] using hle
    have h1z : ⟪A ((1 / 2 : ℝ) • (v + u)), (1 / 2 : ℝ) • (v + u)⟫_ℝ = 0 := by linarith
    have h2z : ⟪(R - (1 / 4 : ℝ) • A) (v - u), v - u⟫_ℝ = 0 := by linarith
    have hsum0 : (1 / 2 : ℝ) • (v + u) = 0 := by
      by_contra hne
      exact (hA.inner_pos hne).ne' h1z
    have hdiff0 : v - u = 0 := by
      by_contra hne
      have hlt := hRA (v - u) hne
      simp only [sub_apply, smul_apply, inner_sub_left, inner_smul_left,
        RCLike.conj_to_real] at h2z hlt
      linarith
    have hvu : v = u := sub_eq_zero.mp hdiff0
    have hu0 : u = 0 := by
      have h2u : (1 / 2 : ℝ) • (u + u) = 0 := hvu ▸ hsum0
      have hu1 : (1 : ℝ) • u = 0 := by convert h2u using 1; module
      simpa using hu1
    exact ⟨hu0, hvu.trans hu0⟩
  · rintro ⟨rfl, rfl⟩
    simp [threeLevelEnergy_def]

/-- Single step of the canonical three-level operator-difference scheme
`(2 * τ)⁻¹ • B (yNext - yPrev2) + R (yNext - 2 • yPrev1 + yPrev2) + A yPrev1 = 0`. -/
@[expose]
def IsThreeLevelStep (B R A : H →L[ℝ] H) (τ : ℝ) (yPrev2 yPrev1 yNext : H) : Prop :=
  (2 * τ)⁻¹ • B (yNext - yPrev2) + R (yNext - (2 : ℝ) • yPrev1 + yPrev2) + A yPrev1 = 0

theorem isThreeLevelStep_def {B R A : H →L[ℝ] H} {τ : ℝ} {yPrev2 yPrev1 yNext : H} :
    IsThreeLevelStep B R A τ yPrev2 yPrev1 yNext ↔
      (2 * τ)⁻¹ • B (yNext - yPrev2) + R (yNext - (2 : ℝ) • yPrev1 + yPrev2) + A yPrev1 = 0 :=
  Iff.rfl

@[simp, grind =]
theorem isThreeLevelStep_iff {B R A : H →L[ℝ] H} {τ : ℝ} {yPrev2 yPrev1 yNext : H} :
    IsThreeLevelStep B R A τ yPrev2 yPrev1 yNext ↔
      (2 * τ)⁻¹ • B (yNext - yPrev2) + R (yNext - (2 : ℝ) • yPrev1 + yPrev2) + A yPrev1 = 0 :=
  Iff.rfl

/-- Trajectory predicate for the canonical three-level operator-difference scheme:
`(2 * τ)⁻¹ • B (y (n + 2) - y n) + R (y (n + 2) - 2 • y (n + 1) + y n) + A (y (n + 1)) = 0`
for all `n : ℕ`. -/
def IsThreeLevelScheme (B R A : H →L[ℝ] H) (τ : ℝ) (y : ℕ → H) : Prop :=
  ∀ n : ℕ, IsThreeLevelStep B R A τ (y n) (y (n + 1)) (y (n + 2))

theorem isThreeLevelScheme_def {B R A : H →L[ℝ] H} {τ : ℝ} {y : ℕ → H} :
    IsThreeLevelScheme B R A τ y ↔
      ∀ n : ℕ, IsThreeLevelStep B R A τ (y n) (y (n + 1)) (y (n + 2)) := Iff.rfl

/-- Exact single-step energy identity for the canonical three-level scheme when `R.IsSymmetric`
and `A.IsSymmetric`:
`threeLevelEnergy R A y₁ y₂ + (2 * τ)⁻¹ * ⟪B (y₂ - y₀), y₂ - y₀⟫_ℝ = threeLevelEnergy R A y₀ y₁`. -/
theorem threeLevelStep_energy_eq {B R A : H →L[ℝ] H} (τ : ℝ)
    (hRsym : R.IsSymmetric) (hAsym : A.IsSymmetric)
    {y₀ y₁ y₂ : H} (hstep : IsThreeLevelStep B R A τ y₀ y₁ y₂) :
    threeLevelEnergy R A y₁ y₂ + (2 * τ)⁻¹ * ⟪B (y₂ - y₀), y₂ - y₀⟫_ℝ =
      threeLevelEnergy R A y₀ y₁ := by
  set s₀ : H := (1 / 2 : ℝ) • (y₁ + y₀)
  set s₁ : H := (1 / 2 : ℝ) • (y₂ + y₁)
  set r₀ : H := y₁ - y₀
  set r₁ : H := y₂ - y₁
  have hr_add : r₁ + r₀ = y₂ - y₀ := by simp only [r₀, r₁]; abel
  have hr_sub : r₁ - r₀ = y₂ - (2 : ℝ) • y₁ + y₀ := by simp only [r₀, r₁]; module
  have hs_sub : (2 : ℝ) • (s₁ - s₀) = r₁ + r₀ := by simp only [s₀, s₁, r₀, r₁]; module
  have hy₁_eq : y₁ = (1 / 2 : ℝ) • (s₁ + s₀) - (1 / 4 : ℝ) • (r₁ - r₀) := by
    simp only [s₀, s₁, r₀, r₁]; module
  have hstep' :
      (2 * τ)⁻¹ • B (r₁ + r₀) + (R - (1 / 4 : ℝ) • A) (r₁ - r₀) +
        A ((1 / 2 : ℝ) • (s₁ + s₀)) = 0 := by
    have hA_eq :
        (R - (1 / 4 : ℝ) • A) (r₁ - r₀) + A ((1 / 2 : ℝ) • (s₁ + s₀)) =
          R (y₂ - (2 : ℝ) • y₁ + y₀) + A y₁ := by
      rw [← hr_sub, hy₁_eq]
      simp only [sub_apply, smul_apply, map_sub, map_smul, smul_add, smul_sub]
      abel
    rw [hr_add, add_assoc, hA_eq, ← add_assoc]
    exact isThreeLevelStep_iff.mp hstep
  have h0 :
      ⟪(2 * τ)⁻¹ • B (r₁ + r₀) + (R - (1 / 4 : ℝ) • A) (r₁ - r₀) +
        A ((1 / 2 : ℝ) • (s₁ + s₀)), r₁ + r₀⟫_ℝ = 0 := by
    rw [hstep', inner_zero_left]
  have hRAsym : (R - (1 / 4 : ℝ) • A).IsSymmetric :=
    hRsym.sub (hAsym.smul (by simp : starRingEnd ℝ (1 / 4 : ℝ) = (1 / 4 : ℝ)))
  have htermR :
      ⟪(R - (1 / 4 : ℝ) • A) (r₁ - r₀), r₁ + r₀⟫_ℝ =
        ⟪(R - (1 / 4 : ℝ) • A) r₁, r₁⟫_ℝ - ⟪(R - (1 / 4 : ℝ) • A) r₀, r₀⟫_ℝ := by
    have hcross : ⟪(R - (1 / 4 : ℝ) • A) r₀, r₁⟫_ℝ = ⟪(R - (1 / 4 : ℝ) • A) r₁, r₀⟫_ℝ := by
      rw [hRAsym.apply_clm r₀ r₁, real_inner_comm]
    simp only [map_sub, inner_sub_left, inner_add_right]
    linarith
  have htermA :
      ⟪A ((1 / 2 : ℝ) • (s₁ + s₀)), r₁ + r₀⟫_ℝ = ⟪A s₁, s₁⟫_ℝ - ⟪A s₀, s₀⟫_ℝ := by
    rw [← hs_sub]
    have hcross : ⟪A s₀, s₁⟫_ℝ = ⟪A s₁, s₀⟫_ℝ := by
      rw [hAsym.apply_clm s₀ s₁, real_inner_comm]
    simp only [map_smul, map_add, inner_smul_left, inner_smul_right, inner_add_left,
      inner_sub_right, RCLike.conj_to_real]
    linarith
  rw [inner_add_left, inner_add_left, inner_smul_left, RCLike.conj_to_real, htermR, htermA,
    hr_add] at h0
  have hE1 : threeLevelEnergy R A y₁ y₂ =
      ⟪A s₁, s₁⟫_ℝ + ⟪(R - (1 / 4 : ℝ) • A) r₁, r₁⟫_ℝ :=
    threeLevelEnergy_eq R A y₁ y₂
  have hE0 : threeLevelEnergy R A y₀ y₁ =
      ⟪A s₀, s₀⟫_ℝ + ⟪(R - (1 / 4 : ℝ) • A) r₀, r₀⟫_ℝ :=
    threeLevelEnergy_eq R A y₀ y₁
  linarith

theorem threeLevelStep_energy_le {B R A : H →L[ℝ] H} {τ : ℝ} (hτ : 0 < τ)
    (hB : FormLe 0 B) (hRsym : R.IsSymmetric) (hAsym : A.IsSymmetric)
    {y₀ y₁ y₂ : H} (hstep : IsThreeLevelStep B R A τ y₀ y₁ y₂) :
    threeLevelEnergy R A y₁ y₂ ≤ threeLevelEnergy R A y₀ y₁ := by
  have heq := threeLevelStep_energy_eq τ hRsym hAsym hstep
  have hBnn : 0 ≤ ⟪B (y₂ - y₀), y₂ - y₀⟫_ℝ := by simpa using hB (y₂ - y₀)
  have hterm : 0 ≤ (2 * τ)⁻¹ * ⟪B (y₂ - y₀), y₂ - y₀⟫_ℝ :=
    mul_nonneg (inv_pos.mpr (by positivity)).le hBnn
  linarith

/-- **Samarskii's Canonical Three-Level Stability Theorem**: under `0 < τ`, `FormLe 0 B`,
`IsPosDefOp A`, `R.IsSymmetric`, and `FormLt ((1 / 4 : ℝ) • A) R`, any trajectory `y : ℕ → H`
of `IsThreeLevelScheme B R A τ y` satisfies `0 ≤ threeLevelEnergy R A (y n) (y (n + 1))` and
`threeLevelEnergy R A (y n) (y (n + 1)) ≤ threeLevelEnergy R A (y 0) (y 1)` for all `n : ℕ`. -/
theorem threeLevelScheme_stability {B R A : H →L[ℝ] H} {τ : ℝ} (hτ : 0 < τ)
    (hB : FormLe 0 B) (hA : IsPosDefOp A) (hRsym : R.IsSymmetric)
    (hRA : FormLt ((1 / 4 : ℝ) • A) R)
    {y : ℕ → H} (hy : IsThreeLevelScheme B R A τ y) (n : ℕ) :
    0 ≤ threeLevelEnergy R A (y n) (y (n + 1)) ∧
      threeLevelEnergy R A (y n) (y (n + 1)) ≤ threeLevelEnergy R A (y 0) (y 1) := by
  refine ⟨threeLevelEnergy_nonneg hA.nonneg hRA.formLe (y n) (y (n + 1)), ?_⟩
  induction n with
  | zero => exact le_rfl
  | succ k ih =>
    exact (threeLevelStep_energy_le hτ hB hRsym hA.isSymmetric (hy k)).trans ih

/-- Unique solvability of a canonical three-level step on a finite-dimensional real Hilbert space
when `0 < τ`, `FormLe 0 B`, `IsPosDefOp A`, and `FormLt ((1 / 4 : ℝ) • A) R`. -/
theorem existsUnique_threeLevelStep [FiniteDimensional ℝ H] {B R A : H →L[ℝ] H} {τ : ℝ}
    (hτ : 0 < τ) (hB : FormLe 0 B) (hA : IsPosDefOp A) (hRA : FormLt ((1 / 4 : ℝ) • A) R)
    (y₀ y₁ : H) :
    ∃! y₂ : H, IsThreeLevelStep B R A τ y₀ y₁ y₂ := by
  set M : H →L[ℝ] H := (2 * τ)⁻¹ • B + R
  have hMlt : FormLt 0 M := fun x hx ↦ by
    simp only [M, zero_apply, inner_zero_left, add_apply, smul_apply, inner_add_left,
      inner_smul_left, RCLike.conj_to_real]
    have hB0 : 0 ≤ (2 * τ)⁻¹ * ⟪B x, x⟫_ℝ :=
      mul_nonneg (inv_pos.mpr (by positivity)).le (by simpa using hB x)
    have hR0 : 0 < ⟪R x, x⟫_ℝ := by
      have h1 : 0 < (1 / 4 : ℝ) * ⟪A x, x⟫_ℝ := mul_pos (by norm_num) (hA.inner_pos hx)
      have h2 := hRA x hx
      rw [smul_apply, inner_smul_left, RCLike.conj_to_real] at h2
      linarith
    linarith
  have hMunit : IsUnit M := isUnit_of_formLt_zero hMlt
  set Minv : H →L[ℝ] H := (↑hMunit.unit⁻¹ : H →L[ℝ] H)
  set rhs : H := (2 * τ)⁻¹ • B y₀ - R (y₀ - (2 : ℝ) • y₁) - A y₁
  have hrewrite : ∀ z : H, IsThreeLevelStep B R A τ y₀ y₁ z ↔ M z = rhs := by
    intro z
    rw [isThreeLevelStep_iff]
    have hlhs :
        (2 * τ)⁻¹ • B (z - y₀) + R (z - (2 : ℝ) • y₁ + y₀) + A y₁ = M z - rhs := by
      rw [show z - (2 : ℝ) • y₁ + y₀ = z + (y₀ - (2 : ℝ) • y₁) by abel]
      simp only [M, rhs, add_apply, smul_apply, map_sub, map_add, smul_sub]
      abel
    rw [hlhs, sub_eq_zero]
  refine ⟨Minv rhs, (hrewrite _).mpr (DFunLike.congr_fun hMunit.unit.mul_inv rhs), fun z hz ↦ ?_⟩
  exact (isUnit_iff_bijective.mp hMunit).injective
    (((hrewrite z).mp hz).trans (DFunLike.congr_fun hMunit.unit.mul_inv rhs).symm)

end ThreeLevelSchemes

end NumericalAnalysis

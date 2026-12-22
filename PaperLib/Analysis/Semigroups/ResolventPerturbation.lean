module

public import TauCeti.Analysis.Semigroups.BoundedGenerator.Basic
public import TauCeti.Analysis.Semigroups.Identity
public import TauCeti.Analysis.Semigroups.Multiplication.Lp.Basic
public import TauCeti.Analysis.Semigroups.Resolvent.Complex
public import TauCeti.Data.EReal.Operations

import PaperLib.Analysis.Semigroups.Approximation
import PaperLib.Analysis.Semigroups.Spectral
import TauCeti.Analysis.Normed.Algebra.Exponential
import TauCeti.Analysis.Normed.Operator.Exponential
import TauCeti.Analysis.Semigroups.Generation.HilleYosida.Contraction
import TauCeti.Analysis.Semigroups.Generator.Similarity
import TauCeti.Topology.Algebra.Module.LinearPMap.Resolvent.RestrictScalars

/-!
# Unbounded Resolvent-Bounded Perturbations and the Yosida Distance

This module develops perturbation and comparison results for unbounded linear operators and
strongly continuous one-parameter semigroups (`StronglyContinuousSemigroup`) controlled after
precomposition with the resolvent or through quadratic high-frequency resolvent asymptotics:

1. **Resolvent-composed perturbations and Neumann series**:
   For `A, C : X →ₗ.[𝕜] X` with `A.domain ≤ C.domain` and `μ ∈ A.continuousResolventSet`,
   `LinearPMap.compResolvent hAC hμ : X →ₗ[𝕜] X` evaluates `C` on `A.resolvent μ x`. When
   continuous, `A.continuousCompResolvent C μ hμ hAC hc : X →L[𝕜] X` satisfies Neumann
   invertibility (`‖C R(μ, A)‖ < 1` implies `μ ∈ (A + C).continuousResolventSet`),
   `(A + C).resolvent μ = R(μ, A) (1 - C R(μ, A))⁻¹`, `‖R(μ, A + C)‖ ≤ ‖R(μ, A)‖ / (1 - r)`, and
   the one- and two-perturbation second resolvent identities.
2. **Hille–Yosida generation under resolvent-bounded unbounded perturbations**:
   Following Bui, Huy, Luong, and Minh, if `S` has generator `A` and growth bound `(ω, M)` on a
   real or complex Banach space and `‖C (R(μ, A) x)‖ ≤ (K / (μ - ω)) * ‖x‖` for all real `μ > ω`
   (`K ≥ 0`), then `A + C` generates a unique (respectively, complex-linear) `C₀`-semigroup `T`
   with growth bound `(ω + M * K, M)`.
3. **Extended-real Yosida distance and sharp semigroup comparison**:
   `LinearPMap.yosidaDistance A B : EReal` is `limsup_{μ → +∞} μ ^ 2 * ‖R(μ, A) - R(μ, B)‖`,
   obeying the `EReal` pseudometric laws, scalar-restriction invariance, and the comparison bound
   `‖S₁ t - S₂ t‖ ≤ t * M₁ * M₂ * Real.exp (ω₀ * t) * D` whenever `yosidaDistance A₁ A₂ ≤ D`.
4. **Domain-authentic witnesses**:
   Scalar generators `a • 1` and `b • 1` on nontrivial normed spaces have Yosida distance `|a - b|`,
   whereas on `lp (fun _ : ℕ ↦ ℝ) 2` the contraction generators `0` and `u_n ↦ -(n + 1) u_n` sit at
   infinite Yosida distance `⊤`.

## Main declarations

* `LinearPMap.add_domain_eq_left`, `LinearPMap.subScalar_add_left`, `LinearPMap.restrictScalars_add`
* `LinearPMap.continuousCompResolvent`, `LinearPMap.continuous_compResolvent_of_bound`,
  `LinearPMap.continuous_compResolvent_iff_exists_bound`,
  `LinearPMap.norm_continuousCompResolvent_le`
* `LinearPMap.norm_ringInverse_one_sub_le`,
  `LinearPMap.isResolventAt_add_of_norm_continuousCompResolvent_lt_one`,
  `LinearPMap.mem_continuousResolventSet_add_of_norm_continuousCompResolvent_lt_one`,
  `LinearPMap.resolvent_add_eq_resolvent_mul_ringInverse`, `LinearPMap.norm_resolvent_add_le`,
  `LinearPMap.resolvent_add_sub_resolvent`, `LinearPMap.resolvent_add_sub_resolvent_add`
* `TauCeti.Semigroups.existsUnique_generator_eq_add_and_hasGrowthBound_one`,
  `TauCeti.Semigroups.existsUnique_generator_eq_add_of_norm_compResolvent_le`,
  `TauCeti.Semigroups.exists_generator_eq_add_of_norm_compResolvent_le`,
  `TauCeti.Semigroups.existsUnique_complexGenerator_eq_add_of_norm_compResolvent_le`,
  `TauCeti.Semigroups.exists_complexGenerator_eq_add_of_norm_compResolvent_le`
* `LinearPMap.yosidaDistance`, `LinearPMap.yosidaDistance_eq_iInf_iSup`,
  `LinearPMap.yosidaDistance_triangle`, `LinearPMap.yosidaDistance_restrictScalars`,
  `TauCeti.Semigroups.norm_sub_le_of_yosidaDistance_le`,
  `TauCeti.Semigroups.norm_realOperator_sub_le_of_yosidaDistance_le`,
  `TauCeti.Semigroups.norm_sub_le_of_yosidaDistance_complexGenerator_le`,
  `TauCeti.Semigroups.norm_complexLinearOperator_sub_le_of_yosidaDistance_le`
* `TauCeti.Semigroups.yosidaDistance_smul_one_toPMap`,
  `TauCeti.Semigroups.yosidaDistance_ofBounded_smul_one`,
  `TauCeti.Semigroups.mem_resolventSet_id_generator_add_one`,
  `TauCeti.Semigroups.yosidaDistance_id_ofLpMultiplication_nat_eq_top`

## References

* Xuan-Quang Bui, Nguyen Duc Huy, Vu Trong Luong, Nguyen Van Minh, *A generation theorem for the
  perturbation of strongly continuous semigroups by unbounded operators*, arXiv:2405.06812
  (2024) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Set
open scoped NNReal ENNReal Topology

/-! ### Section 1: Resolvent-composed perturbations and Neumann perturbation series -/

namespace LinearPMap

section Algebraic

/-- When `A.domain ≤ C.domain`, the sum `A + C` of two partial linear maps has domain `A.domain`. -/
theorem add_domain_eq_left {𝕜 X : Type*} [Ring 𝕜] [AddCommGroup X] [Module 𝕜 X]
    {A C : X →ₗ.[𝕜] X} (hAC : A.domain ≤ C.domain) :
    (A + C).domain = A.domain :=
  inf_eq_left.mpr hAC

/-- Subtracting a scalar multiple of the identity from `A + C` shifts `A` and leaves `C` fixed. -/
theorem subScalar_add_left {𝕜 X : Type*} [CommRing 𝕜] [AddCommGroup X] [Module 𝕜 X]
    (A C : X →ₗ.[𝕜] X) (ω : 𝕜) :
    subScalar (A + C) ω = subScalar A ω + C := by
  refine LinearPMap.ext (by simp [add_domain]) fun x hx hy ↦ ?_
  rw [subScalar_apply, add_apply, add_apply, subScalar_apply]
  abel

/-- Restriction of scalars commutes with addition of partial linear maps. -/
@[simp]
theorem restrictScalars_add (S : Type*) {R E F : Type*} [Ring R] [Ring S]
    [AddCommGroup E] [AddCommGroup F] [Module R E] [Module R F] [Module S E] [Module S F]
    [SMul S R] [IsScalarTower S R E] [IsScalarTower S R F] (A C : E →ₗ.[R] F) :
    (A + C).restrictScalars S = A.restrictScalars S + C.restrictScalars S := by
  refine LinearPMap.ext ?_ fun x hx hy ↦ ?_
  · ext x
    simp only [mem_restrictScalars_domain, add_domain, Submodule.mem_inf]
  · rw [restrictScalars_apply, add_apply, add_apply, restrictScalars_apply, restrictScalars_apply]

end Algebraic

section Topological

variable {𝕜 X : Type*} [Ring 𝕜] [AddCommGroup X] [TopologicalSpace X] [Module 𝕜 X]

/-- The bundled continuous linear operator `C R(μ, A) : X →L[𝕜] X` formed from a continuous
`LinearPMap.compResolvent`. -/
def continuousCompResolvent (A C : X →ₗ.[𝕜] X) (μ : 𝕜) (hμ : μ ∈ A.continuousResolventSet)
    (hAC : A.domain ≤ C.domain) (hc : Continuous (LinearPMap.compResolvent hAC hμ)) :
    X →L[𝕜] X :=
  ⟨LinearPMap.compResolvent hAC hμ, hc⟩

/-- Unfolding equation for `LinearPMap.continuousCompResolvent`. -/
theorem continuousCompResolvent_def (A C : X →ₗ.[𝕜] X) (μ : 𝕜)
    (hμ : μ ∈ A.continuousResolventSet) (hAC : A.domain ≤ C.domain)
    (hc : Continuous (LinearPMap.compResolvent hAC hμ)) :
    A.continuousCompResolvent C μ hμ hAC hc = ⟨LinearPMap.compResolvent hAC hμ, hc⟩ :=
  (rfl)

@[simp, grind =]
theorem continuousCompResolvent_apply (A C : X →ₗ.[𝕜] X) (μ : 𝕜)
    (hμ : μ ∈ A.continuousResolventSet) (hAC : A.domain ≤ C.domain)
    (hc : Continuous (LinearPMap.compResolvent hAC hμ)) (x : X) :
    A.continuousCompResolvent C μ hμ hAC hc x =
      C ⟨A.resolvent μ x, hAC (A.resolvent_mem_domain hμ x)⟩ :=
  LinearPMap.compResolvent_apply hAC hμ x

/-- The resolvent-composed perturbation of `0 : X →ₗ.[𝕜] X` is `0 : X →L[𝕜] X`. -/
@[simp]
theorem continuousCompResolvent_zero (A : X →ₗ.[𝕜] X) (μ : 𝕜) (hμ : μ ∈ A.continuousResolventSet)
    (hc : Continuous (LinearPMap.compResolvent (A := A) (V := (0 : X →ₗ.[𝕜] X)) le_top hμ)) :
    A.continuousCompResolvent 0 μ hμ le_top hc = 0 := by
  ext x; simp

/-- When `C` restricts a bounded operator `B : X →L[𝕜] X` to `A.domain`, `C R(μ, A) = B R(μ, A)`. -/
@[simp]
theorem continuousCompResolvent_toPMap (A : X →ₗ.[𝕜] X) (B : X →L[𝕜] X) (μ : 𝕜)
    (hμ : μ ∈ A.continuousResolventSet)
    (hc : Continuous (LinearPMap.compResolvent (A := A) (V := B.toLinearMap.toPMap A.domain)
      le_rfl hμ)) :
    A.continuousCompResolvent (B.toLinearMap.toPMap A.domain) μ hμ le_rfl hc =
      B * A.resolvent μ := by
  ext x; rw [continuousCompResolvent_apply]; rfl

/-- When `C` is `B : X →L[𝕜] X` viewed on `⊤`, `C R(μ, A) = B R(μ, A)`. -/
@[simp]
theorem continuousCompResolvent_toPMap_top (A : X →ₗ.[𝕜] X) (B : X →L[𝕜] X) (μ : 𝕜)
    (hμ : μ ∈ A.continuousResolventSet)
    (hc : Continuous (LinearPMap.compResolvent (A := A) (V := B.toLinearMap.toPMap ⊤) le_top hμ)) :
    A.continuousCompResolvent (B.toLinearMap.toPMap ⊤) μ hμ le_top hc = B * A.resolvent μ := by
  ext x; rw [continuousCompResolvent_apply]; rfl

end Topological

section TopologicalAddGroup

variable {𝕜 X : Type*} [Ring 𝕜] [AddCommGroup X] [TopologicalSpace X] [IsTopologicalAddGroup X]
  [Module 𝕜 X]

/-- Resolvent-composed perturbations add in the perturbation argument `C`. -/
theorem continuousCompResolvent_add (A C₁ C₂ : X →ₗ.[𝕜] X) (μ : 𝕜)
    (hμ : μ ∈ A.continuousResolventSet) (hAC₁ : A.domain ≤ C₁.domain)
    (hAC₂ : A.domain ≤ C₂.domain) (hc₁ : Continuous (LinearPMap.compResolvent hAC₁ hμ))
    (hc₂ : Continuous (LinearPMap.compResolvent hAC₂ hμ))
    (hc : Continuous (LinearPMap.compResolvent (V := C₁ + C₂) (le_inf hAC₁ hAC₂) hμ)) :
    A.continuousCompResolvent (C₁ + C₂) μ hμ (le_inf hAC₁ hAC₂) hc =
      A.continuousCompResolvent C₁ μ hμ hAC₁ hc₁ + A.continuousCompResolvent C₂ μ hμ hAC₂ hc₂ := by
  ext x; simp [add_apply]

/-- Resolvent-composed perturbations respect subtraction in the perturbation argument `C`. -/
theorem continuousCompResolvent_sub (A C₁ C₂ : X →ₗ.[𝕜] X) (μ : 𝕜)
    (hμ : μ ∈ A.continuousResolventSet) (hAC₁ : A.domain ≤ C₁.domain)
    (hAC₂ : A.domain ≤ C₂.domain) (hc₁ : Continuous (LinearPMap.compResolvent hAC₁ hμ))
    (hc₂ : Continuous (LinearPMap.compResolvent hAC₂ hμ))
    (hc : Continuous (LinearPMap.compResolvent (V := C₁ - C₂) (le_inf hAC₁ hAC₂) hμ)) :
    A.continuousCompResolvent (C₁ - C₂) μ hμ (le_inf hAC₁ hAC₂) hc =
      A.continuousCompResolvent C₁ μ hμ hAC₁ hc₁ - A.continuousCompResolvent C₂ μ hμ hAC₂ hc₂ := by
  ext x; simp [sub_apply]

end TopologicalAddGroup

section ContinuousSMul

variable {𝕜 X : Type*} [CommRing 𝕜] [AddCommGroup X] [TopologicalSpace X] [Module 𝕜 X]
  [ContinuousConstSMul 𝕜 X]

/-- Resolvent-composed perturbations commute with scalar multiplication of `C`. -/
theorem continuousCompResolvent_smul (A C : X →ₗ.[𝕜] X) (a : 𝕜) (μ : 𝕜)
    (hμ : μ ∈ A.continuousResolventSet) (hAC : A.domain ≤ C.domain)
    (hc : Continuous (LinearPMap.compResolvent hAC hμ))
    (hca : Continuous (LinearPMap.compResolvent (V := a • C) hAC hμ)) :
    A.continuousCompResolvent (a • C) μ hμ hAC hca =
      a • A.continuousCompResolvent C μ hμ hAC hc := by
  ext x; simp

end ContinuousSMul

section Normed

variable {𝕜 X : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- A linear norm bound `‖C (R(μ, A) x)‖ ≤ c * ‖x‖` implies continuity of
`LinearPMap.compResolvent hAC hμ`. -/
theorem continuous_compResolvent_of_bound (A C : X →ₗ.[𝕜] X) (μ : 𝕜)
    (hμ : μ ∈ A.continuousResolventSet) (hAC : A.domain ≤ C.domain) {c : ℝ}
    (hb : ∀ x : X, ‖LinearPMap.compResolvent hAC hμ x‖ ≤ c * ‖x‖) :
    Continuous (LinearPMap.compResolvent hAC hμ) :=
  (LinearPMap.compResolvent hAC hμ).mkContinuous c hb |>.continuous

/-- Over a nontrivially normed field, `LinearPMap.compResolvent hAC hμ` is continuous if and only
if it admits a nonnegative linear norm bound `‖C (R(μ, A) x)‖ ≤ c * ‖x‖` on `X`. -/
theorem continuous_compResolvent_iff_exists_bound (A C : X →ₗ.[𝕜] X) (μ : 𝕜)
    (hμ : μ ∈ A.continuousResolventSet) (hAC : A.domain ≤ C.domain) :
    Continuous (LinearPMap.compResolvent hAC hμ) ↔
      ∃ c : ℝ, 0 ≤ c ∧ ∀ x : X, ‖LinearPMap.compResolvent hAC hμ x‖ ≤ c * ‖x‖ :=
  ⟨fun hc ↦
    let L : X →L[𝕜] X := A.continuousCompResolvent C μ hμ hAC hc
    ⟨‖L‖, norm_nonneg L, L.le_opNorm⟩,
    fun ⟨_, _, hb⟩ ↦ A.continuous_compResolvent_of_bound C μ hμ hAC hb⟩

/-- Operator-norm bound `‖A.continuousCompResolvent C μ hμ hAC hc‖ ≤ c` from
`‖C (R(μ, A) x)‖ ≤ c * ‖x‖` with `0 ≤ c`. -/
theorem norm_continuousCompResolvent_le (A C : X →ₗ.[𝕜] X) (μ : 𝕜)
    (hμ : μ ∈ A.continuousResolventSet) (hAC : A.domain ≤ C.domain)
    (hc : Continuous (LinearPMap.compResolvent hAC hμ)) {c : ℝ}
    (hc0 : 0 ≤ c) (hb : ∀ x : X, ‖LinearPMap.compResolvent hAC hμ x‖ ≤ c * ‖x‖) :
    ‖A.continuousCompResolvent C μ hμ hAC hc‖ ≤ c :=
  ContinuousLinearMap.opNorm_le_bound _ hc0 hb

end Normed

section Neumann

variable {𝕜 X : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  [HasSummableGeomSeries (X →L[𝕜] X)]

/-- In `X →L[𝕜] X` with summable geometric series, if `‖B‖ ≤ r < 1`, then `Ring.inverse (1 - B)`
has operator norm at most `(1 - r)⁻¹`. -/
theorem norm_ringInverse_one_sub_le {B : X →L[𝕜] X} {r : ℝ} (hr : ‖B‖ ≤ r) (hr1 : r < 1) :
    ‖Ring.inverse (1 - B)‖ ≤ (1 - r)⁻¹ := by
  have hunit : IsUnit (1 - B) := isUnit_one_sub_of_norm_lt_one (hr.trans_lt hr1)
  set U : X →L[𝕜] X := Ring.inverse (1 - B)
  have hU : U = 1 + B * U := by
    have hmul : (1 - B) * U = 1 := Ring.mul_inverse_cancel (1 - B) hunit
    rw [sub_mul, one_mul] at hmul
    exact sub_eq_iff_eq_add.mp hmul
  have hstep : ‖U‖ ≤ 1 + r * ‖U‖ := by
    calc ‖U‖ = ‖1 + B * U‖ := congrArg norm hU
      _ ≤ ‖(1 : X →L[𝕜] X)‖ + ‖B * U‖ := norm_add_le _ _
      _ ≤ 1 + ‖B‖ * ‖U‖ := add_le_add ContinuousLinearMap.norm_id_le (norm_mul_le B U)
      _ ≤ 1 + r * ‖U‖ := add_le_add le_rfl (mul_le_mul_of_nonneg_right hr (norm_nonneg U))
  rw [← one_div, le_div_iff₀' (sub_pos.mpr hr1)]
  linarith

/-- **Neumann-series resolvent perturbation (`IsResolventAt` witness).** If `A.domain ≤ C.domain`,
`μ ∈ A.continuousResolventSet`, and `‖C R(μ, A)‖ < 1`, then `R(μ, A) (I - C R(μ, A))⁻¹` inverts
`μ • I - (A + C)`. -/
theorem isResolventAt_add_of_norm_continuousCompResolvent_lt_one {A C : X →ₗ.[𝕜] X} {μ : 𝕜}
    (hμ : μ ∈ A.continuousResolventSet) (hAC : A.domain ≤ C.domain)
    (hc : Continuous (LinearPMap.compResolvent hAC hμ))
    (hnorm : ‖A.continuousCompResolvent C μ hμ hAC hc‖ < 1) :
    IsResolventAt (A + C) μ
      (A.resolvent μ * Ring.inverse (1 - A.continuousCompResolvent C μ hμ hAC hc)) := by
  set B : X →L[𝕜] X := A.continuousCompResolvent C μ hμ hAC hc
  set R : X →L[𝕜] X := A.resolvent μ
  set U : X →L[𝕜] X := Ring.inverse (1 - B)
  have hunit : IsUnit (1 - B) := isUnit_one_sub_of_norm_lt_one hnorm
  have hcancel (y : X) : U y - B (U y) = y := by
    simpa using DFunLike.congr_fun (Ring.mul_inverse_cancel (1 - B) hunit) y
  have hsolve (y : X) : U (y - B y) = y := by
    simpa using DFunLike.congr_fun (Ring.inverse_mul_cancel (1 - B) hunit) y
  refine ⟨fun y ↦ ⟨A.resolvent_mem_domain hμ (U y), hAC (A.resolvent_mem_domain hμ (U y))⟩,
    fun y ↦ ?_, fun x ↦ ?_⟩
  · have hadd : (A + C) ⟨(R * U) y,
        ⟨A.resolvent_mem_domain hμ (U y), hAC (A.resolvent_mem_domain hμ (U y))⟩⟩ =
        A ⟨R (U y), A.resolvent_mem_domain hμ (U y)⟩ + B (U y) := by
      rw [add_apply, continuousCompResolvent_apply]; rfl
    rw [hadd, mul_apply_eq_comp, sub_add_eq_sub_sub,
      A.smul_sub_apply_resolvent hμ (U y), hcancel y]
  · let xA : A.domain := ⟨x.val, x.property.1⟩
    let xC : C.domain := ⟨x.val, x.property.2⟩
    set z : X := μ • (x : X) - A xA
    have hRz : R z = (x : X) := A.resolvent_smul_sub_apply hμ xA
    have hBz : B z = C xC := by
      rw [continuousCompResolvent_apply]
      exact congrArg C (Subtype.ext hRz)
    have hdiff : μ • (x : X) - (A + C) x = z - B z := by
      rw [add_apply]
      change μ • (x : X) - (A xA + C xC) = z - B z
      rw [← hBz, sub_add_eq_sub_sub]
    rw [hdiff, mul_apply_eq_comp, hsolve z, hRz]

/-- If `A.domain ≤ C.domain`, `μ ∈ A.continuousResolventSet`, and `‖C R(μ, A)‖ < 1`, then
`μ ∈ (A + C).continuousResolventSet`. -/
theorem mem_continuousResolventSet_add_of_norm_continuousCompResolvent_lt_one
    {A C : X →ₗ.[𝕜] X} {μ : 𝕜} (hμ : μ ∈ A.continuousResolventSet) (hAC : A.domain ≤ C.domain)
    (hc : Continuous (LinearPMap.compResolvent hAC hμ))
    (hnorm : ‖A.continuousCompResolvent C μ hμ hAC hc‖ < 1) :
    μ ∈ (A + C).continuousResolventSet :=
  (isResolventAt_add_of_norm_continuousCompResolvent_lt_one hμ hAC hc hnorm)
    |>.mem_continuousResolventSet

/-- Closed-form Neumann formula `(A + C).resolvent μ = R(μ, A) (I - C R(μ, A))⁻¹` when
`‖C R(μ, A)‖ < 1`. -/
theorem resolvent_add_eq_resolvent_mul_ringInverse {A C : X →ₗ.[𝕜] X} {μ : 𝕜}
    (hμ : μ ∈ A.continuousResolventSet) (hAC : A.domain ≤ C.domain)
    (hc : Continuous (LinearPMap.compResolvent hAC hμ))
    (hnorm : ‖A.continuousCompResolvent C μ hμ hAC hc‖ < 1) :
    (A + C).resolvent μ =
      A.resolvent μ * Ring.inverse (1 - A.continuousCompResolvent C μ hμ hAC hc) :=
  resolvent_eq_of_isResolventAt
    (isResolventAt_add_of_norm_continuousCompResolvent_lt_one hμ hAC hc hnorm)

/-- Perturbed resolvent norm estimate `‖R(μ, A + C)‖ ≤ ‖R(μ, A)‖ / (1 - r)` whenever
`‖C R(μ, A)‖ ≤ r < 1`. -/
theorem norm_resolvent_add_le {A C : X →ₗ.[𝕜] X} {μ : 𝕜} (hμ : μ ∈ A.continuousResolventSet)
    (hAC : A.domain ≤ C.domain) (hc : Continuous (LinearPMap.compResolvent hAC hμ)) {r : ℝ}
    (hr : ‖A.continuousCompResolvent C μ hμ hAC hc‖ ≤ r) (hr1 : r < 1) :
    ‖(A + C).resolvent μ‖ ≤ ‖A.resolvent μ‖ / (1 - r) := by
  rw [resolvent_add_eq_resolvent_mul_ringInverse hμ hAC hc (hr.trans_lt hr1), div_eq_mul_inv]
  exact (norm_mul_le _ _).trans
    (mul_le_mul_of_nonneg_left (norm_ringInverse_one_sub_le hr hr1) (norm_nonneg _))

/-- Perturbed resolvent norm estimate `‖R(μ, A + C)‖ ≤ ‖R(μ, A)‖ / (1 - ‖C R(μ, A)‖)` when
`‖C R(μ, A)‖ < 1`. -/
theorem norm_resolvent_add_le_of_norm_lt_one {A C : X →ₗ.[𝕜] X} {μ : 𝕜}
    (hμ : μ ∈ A.continuousResolventSet) (hAC : A.domain ≤ C.domain)
    (hc : Continuous (LinearPMap.compResolvent hAC hμ))
    (hnorm : ‖A.continuousCompResolvent C μ hμ hAC hc‖ < 1) :
    ‖(A + C).resolvent μ‖ ≤ ‖A.resolvent μ‖ / (1 - ‖A.continuousCompResolvent C μ hμ hAC hc‖) :=
  norm_resolvent_add_le hμ hAC hc le_rfl hnorm

/-- **Second resolvent identity for a resolvent-small perturbation**:
`R(μ, A + C) - R(μ, A) = R(μ, A + C) C R(μ, A)`. -/
theorem resolvent_add_sub_resolvent {A C : X →ₗ.[𝕜] X} {μ : 𝕜}
    (hμ : μ ∈ A.continuousResolventSet) (hAC : A.domain ≤ C.domain)
    (hc : Continuous (LinearPMap.compResolvent hAC hμ))
    (hnorm : ‖A.continuousCompResolvent C μ hμ hAC hc‖ < 1) :
    (A + C).resolvent μ - A.resolvent μ =
      (A + C).resolvent μ * A.continuousCompResolvent C μ hμ hAC hc := by
  ext y
  exact resolvent_add_sub_apply hAC hμ
    (mem_continuousResolventSet_add_of_norm_continuousCompResolvent_lt_one hμ hAC hc hnorm) y

/-- **Two-perturbation second resolvent identity**: if `C₁` and `C₂` both have resolvent-composed
norm `< 1` at `μ ∈ A.continuousResolventSet`, then
`R(μ, A + C₁) - R(μ, A + C₂) = R(μ, A + C₁) C₁ R(μ, A) - R(μ, A + C₂) C₂ R(μ, A)`. -/
theorem resolvent_add_sub_resolvent_add {A C₁ C₂ : X →ₗ.[𝕜] X} {μ : 𝕜}
    (hμ : μ ∈ A.continuousResolventSet) (hAC₁ : A.domain ≤ C₁.domain)
    (hAC₂ : A.domain ≤ C₂.domain) (hc₁ : Continuous (LinearPMap.compResolvent hAC₁ hμ))
    (hc₂ : Continuous (LinearPMap.compResolvent hAC₂ hμ))
    (hnorm₁ : ‖A.continuousCompResolvent C₁ μ hμ hAC₁ hc₁‖ < 1)
    (hnorm₂ : ‖A.continuousCompResolvent C₂ μ hμ hAC₂ hc₂‖ < 1) :
    (A + C₁).resolvent μ - (A + C₂).resolvent μ =
      (A + C₁).resolvent μ * A.continuousCompResolvent C₁ μ hμ hAC₁ hc₁ -
        (A + C₂).resolvent μ * A.continuousCompResolvent C₂ μ hμ hAC₂ hc₂ := by
  rw [← sub_sub_sub_cancel_right ((A + C₁).resolvent μ) ((A + C₂).resolvent μ) (A.resolvent μ),
    resolvent_add_sub_resolvent hμ hAC₁ hc₁ hnorm₁,
    resolvent_add_sub_resolvent hμ hAC₂ hc₂ hnorm₂]

end Neumann

end LinearPMap

/-! ### Section 2: Generation under unbounded resolvent-bounded perturbations -/

namespace TauCeti.Semigroups

section RealGeneration

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

/-- **Quasi-contractive (`M = 1`) unbounded resolvent-bounded perturbation theorem**: if `S` has
growth bound `(ω, 1)` on a real Banach space `X`, `S.generator.domain ≤ C.domain`, `0 ≤ K`, and
`‖C (R(μ, S.generator) x)‖ ≤ (K / (μ - ω)) * ‖x‖` for every `μ > ω` and `x : X`, then
`S.generator + C` generates a unique `C₀`-semigroup `T` with growth bound `(ω + K, 1)`. -/
theorem existsUnique_generator_eq_add_and_hasGrowthBound_one
    {S : StronglyContinuousSemigroup X} {C : X →ₗ.[ℝ] X} {ω K : ℝ}
    (hb : S.HasGrowthBound ω 1) (hAC : S.generator.domain ≤ C.domain) (hK : 0 ≤ K)
    (hCK : ∀ (μ : ℝ) (hμ : ω < μ) (x : X),
      ‖C ⟨LinearPMap.resolvent S.generator μ x,
        hAC (LinearPMap.resolvent_mem_domain
          (S.mem_continuousResolventSet_generator hb hμ) x)⟩‖ ≤
          K / (μ - ω) * ‖x‖) :
    ∃! T : StronglyContinuousSemigroup X,
      T.generator = S.generator + C ∧ T.HasGrowthBound (ω + K) 1 := by
  have hstep (μ : ℝ) (hμK : ω + K < μ) :
      μ ∈ (S.generator + C).continuousResolventSet ∧
        ‖LinearPMap.resolvent (S.generator + C) μ‖ ≤ (μ - (ω + K))⁻¹ := by
    have hμ : ω < μ := by linarith
    have hmem := S.mem_continuousResolventSet_generator hb hμ
    have hr_nn : 0 ≤ K / (μ - ω) := div_nonneg hK (sub_pos.mpr hμ).le
    have hr1 : K / (μ - ω) < 1 := (div_lt_one (sub_pos.mpr hμ)).mpr (by linarith)
    have hCK' (x : X) :
        ‖LinearPMap.compResolvent hAC hmem x‖ ≤ K / (μ - ω) * ‖x‖ := by
      rw [LinearPMap.compResolvent_apply]
      exact hCK μ hμ x
    have hc := S.generator.continuous_compResolvent_of_bound C μ hmem hAC hCK'
    have hr := S.generator.norm_continuousCompResolvent_le C μ hmem hAC hc hr_nn hCK'
    refine ⟨S.generator.mem_continuousResolventSet_add_of_norm_continuousCompResolvent_lt_one
      hmem hAC hc (hr.trans_lt hr1), ?_⟩
    have hR : ‖LinearPMap.resolvent S.generator μ‖ ≤ 1 / (μ - ω) :=
      S.norm_generator_resolvent_le hb hμ
    calc ‖LinearPMap.resolvent (S.generator + C) μ‖
        ≤ ‖LinearPMap.resolvent S.generator μ‖ / (1 - K / (μ - ω)) :=
          S.generator.norm_resolvent_add_le hmem hAC hc hr hr1
      _ ≤ (1 / (μ - ω)) / (1 - K / (μ - ω)) := by gcongr
      _ = (μ - (ω + K))⁻¹ := by
          have h1 : μ - ω ≠ 0 := (sub_pos.mpr hμ).ne'
          have h2 : μ - ω - K ≠ 0 := by linarith
          field_simp
          ring
  obtain ⟨T, hT⟩ :=
    (exists_generator_eq_and_hasGrowthBound_one_iff_forall_norm_resolvent_le
      (S.generator + C) (ω + K)).mpr
      ⟨by rw [LinearPMap.add_domain_eq_left hAC, S.generator_domain]; exact S.dense_domain,
        fun μ hμK ↦ (hstep μ hμK).1, fun μ hμK ↦ (hstep μ hμK).2⟩
  exact ⟨T, hT, fun T' hT' ↦ StronglyContinuousSemigroup.eq_of_generator_eq (hT'.1.trans hT.1.symm)⟩

private structure FellerSpace {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {S : StronglyContinuousSemigroup Y} {M : ℝ} (hb : S.HasGrowthBound 0 M) where
  val : Y

namespace FellerSpace

section Renorm

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {S : StronglyContinuousSemigroup Y} {M : ℝ} (hb : S.HasGrowthBound 0 M)

private def equiv : FellerSpace hb ≃ Y := ⟨val, fun y ↦ ⟨y⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩

private instance : AddCommGroup (FellerSpace hb) := (equiv hb).addCommGroup

private instance : SMul ℝ (FellerSpace hb) := (equiv hb).smul ℝ

private def addEquiv : FellerSpace hb ≃+ Y := { equiv hb with map_add' := fun _ _ ↦ rfl }

private instance : Module ℝ (FellerSpace hb) := (addEquiv hb).module ℝ

private def linearEquiv : FellerSpace hb ≃ₗ[ℝ] Y :=
  { addEquiv hb with map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }

private instance : Norm (FellerSpace hb) := ⟨fun x ↦ hb.fellerNorm x.val⟩

private lemma norm_def (x : FellerSpace hb) : ‖x‖ = hb.fellerNorm x.val := rfl

private lemma core : NormedSpace.Core ℝ (FellerSpace hb) where
  norm_nonneg x := hb.fellerNorm_nonneg x.val
  norm_smul c x := by
    change hb.fellerNorm (c • x.val) = ‖c‖ * hb.fellerNorm x.val
    rw [hb.fellerNorm_smul, Real.norm_eq_abs]
  norm_triangle x y := hb.fellerNorm_add_le x.val y.val
  norm_eq_zero_iff x := by
    rw [norm_def, hb.fellerNorm_eq_zero_iff]
    exact ⟨fun h ↦ (equiv hb).injective h, congrArg val⟩

private instance : NormedAddCommGroup (FellerSpace hb) := NormedAddCommGroup.ofCore (core hb)

private instance : NormedSpace ℝ (FellerSpace hb) := NormedSpace.ofCore (core hb)

private def toOriginal : FellerSpace hb ≃L[ℝ] Y :=
  (linearEquiv hb).toContinuousLinearEquivOfBounds 1 M
    (fun x ↦ by rw [one_mul, norm_def]; exact hb.norm_le_fellerNorm x.val)
    (fun y ↦ by rw [norm_def]; exact hb.fellerNorm_le_mul_norm y)

@[simp] private lemma toOriginal_apply (x : FellerSpace hb) : toOriginal hb x = x.val := rfl

@[simp] private lemma toOriginal_symm_apply (y : Y) : (toOriginal hb).symm y = ⟨y⟩ := rfl

private instance [CompleteSpace Y] : CompleteSpace (FellerSpace hb) :=
  Metric.complete_of_cauchySeq_tendsto fun u hu ↦ by
    let e := toOriginal hb
    obtain ⟨y, hy⟩ :=
      cauchySeq_tendsto_of_complete (e.toContinuousLinearMap.uniformContinuous.comp_cauchySeq hu)
    exact ⟨e.symm y, (e.symm.continuous.continuousAt.tendsto.comp hy).congr'
      (Eventually.of_forall fun n ↦ e.symm_apply_apply (u n))⟩

private def liftPMap (A : Y →ₗ.[ℝ] Y) : FellerSpace hb →ₗ.[ℝ] FellerSpace hb where
  domain := A.domain.comap (linearEquiv hb).toLinearMap
  toFun :=
    { toFun x := ⟨A ⟨x.val.val, x.property⟩⟩
      map_add' x y :=
          (equiv hb).injective (A.map_add ⟨x.val.val, x.property⟩ ⟨y.val.val, y.property⟩)
      map_smul' c x := (equiv hb).injective (A.map_smul c ⟨x.val.val, x.property⟩) }

private def unliftPMap (A : FellerSpace hb →ₗ.[ℝ] FellerSpace hb) : Y →ₗ.[ℝ] Y where
  domain := A.domain.comap (linearEquiv hb).symm.toLinearMap
  toFun :=
    { toFun y := (A ⟨⟨y.val⟩, y.property⟩).val
      map_add' x y := congrArg val (A.map_add ⟨⟨x.val⟩, x.property⟩ ⟨⟨y.val⟩, y.property⟩)
      map_smul' c x := congrArg val (A.map_smul c ⟨⟨x.val⟩, x.property⟩) }

private lemma liftPMap_unliftPMap (A : FellerSpace hb →ₗ.[ℝ] FellerSpace hb) :
    liftPMap hb (unliftPMap hb A) = A :=
  LinearPMap.ext (by ext; rfl) fun _ _ _ ↦ (equiv hb).injective rfl

private lemma unliftPMap_liftPMap (A : Y →ₗ.[ℝ] Y) : unliftPMap hb (liftPMap hb A) = A :=
  LinearPMap.ext (by ext; rfl) fun _ _ _ ↦ rfl

private lemma unliftPMap_add (A B : FellerSpace hb →ₗ.[ℝ] FellerSpace hb) :
    unliftPMap hb (A + B) = unliftPMap hb A + unliftPMap hb B :=
  LinearPMap.ext (by ext; rfl) fun _ _ _ ↦ rfl

private lemma liftPMap_resolvent_val {A : Y →ₗ.[ℝ] Y} {μ : ℝ}
    (hμ : μ ∈ A.continuousResolventSet) (x : FellerSpace hb) :
    ((liftPMap hb A).resolvent μ x).val = A.resolvent μ x.val := by
  let R' : FellerSpace hb →L[ℝ] FellerSpace hb :=
    (toOriginal hb).symm.toContinuousLinearMap ∘L A.resolvent μ ∘L
      (toOriginal hb).toContinuousLinearMap
  have hR' : LinearPMap.IsResolventAt (liftPMap hb A) μ R' :=
    ⟨fun z ↦ A.resolvent_mem_domain hμ z.val,
      fun z ↦ (equiv hb).injective (A.smul_sub_apply_resolvent hμ z.val),
      fun z ↦ (equiv hb).injective (A.resolvent_smul_sub_apply hμ ⟨z.val.val, z.property⟩)⟩
  rw [LinearPMap.resolvent_eq_of_isResolventAt hR']; rfl

private def liftedSemigroup : StronglyContinuousSemigroup (FellerSpace hb) :=
  S.similar (toOriginal hb).symm

private lemma liftedSemigroup_hasGrowthBound : (liftedSemigroup hb).HasGrowthBound 0 1 := by
  refine StronglyContinuousSemigroup.hasGrowthBound_of_bound le_rfl fun t ht ↦ ?_
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_
  rw [one_mul, zero_mul, Real.exp_zero, one_mul, liftedSemigroup,
    StronglyContinuousSemigroup.similar_realOperator_apply, ContinuousLinearEquiv.symm_symm,
    toOriginal_apply, toOriginal_symm_apply, norm_def, norm_def]
  simpa only [zero_mul, Real.exp_zero, one_mul] using hb.fellerNorm_realOperator_apply_le ht x.val

private lemma unliftSemigroup_generator (T : StronglyContinuousSemigroup (FellerSpace hb)) :
    (T.similar (toOriginal hb)).generator = unliftPMap hb T.generator := by
  refine LinearPMap.ext ?_ fun y hy _ ↦ ?_
  · ext y
    rw [(T.similar (toOriginal hb)).generator_domain, T.mem_similar_domain_iff,
      ← T.generator_domain]
    rfl
  · have hy₂ : y ∈ (T.similar (toOriginal hb)).domain := by
      rwa [(T.similar (toOriginal hb)).generator_domain] at hy
    rw [T.similar_generator_apply (toOriginal hb) hy₂]; rfl

private lemma liftedSemigroup_generator :
    (liftedSemigroup hb).generator = liftPMap hb S.generator := by
  have hsem : (liftedSemigroup hb).similar (toOriginal hb) = S := by ext t y; simp [liftedSemigroup]
  have hun : unliftPMap hb (liftedSemigroup hb).generator = S.generator := by
    rw [← unliftSemigroup_generator hb (liftedSemigroup hb), hsem]
  rw [← liftPMap_unliftPMap hb (liftedSemigroup hb).generator, hun]

private lemma similar_toOriginal_hasGrowthBound (T : StronglyContinuousSemigroup (FellerSpace hb))
    {α : ℝ} (hT : T.HasGrowthBound α 1) : (T.similar (toOriginal hb)).HasGrowthBound α M := by
  refine StronglyContinuousSemigroup.hasGrowthBound_of_bound hb.one_le fun t ht ↦ ?_
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity [hb.one_le]) fun y ↦ ?_
  calc ‖(T.similar (toOriginal hb)).realOperator t y‖
      = ‖(T.realOperator t ⟨y⟩).val‖ := by
        rw [StronglyContinuousSemigroup.similar_realOperator_apply, toOriginal_apply,
          toOriginal_symm_apply]
    _ ≤ ‖T.realOperator t ⟨y⟩‖ := hb.norm_le_fellerNorm _
    _ ≤ ‖T.realOperator t‖ * ‖(⟨y⟩ : FellerSpace hb)‖ := (T.realOperator t).le_opNorm ⟨y⟩
    _ ≤ Real.exp (α * t) * hb.fellerNorm y := by
        have h := hT.bound t ht
        rw [one_mul] at h
        exact mul_le_mul_of_nonneg_right h (hb.fellerNorm_nonneg y)
    _ ≤ Real.exp (α * t) * (M * ‖y‖) :=
        mul_le_mul_of_nonneg_left (hb.fellerNorm_le_mul_norm y) (Real.exp_nonneg _)
    _ = M * Real.exp (α * t) * ‖y‖ := by ring

end Renorm

end FellerSpace

private theorem exists_generator_eq_add_of_hasGrowthBound_zero
    {S : StronglyContinuousSemigroup X} {C : X →ₗ.[ℝ] X} {M K : ℝ}
    (hb : S.HasGrowthBound 0 M) (hAC : S.generator.domain ≤ C.domain) (hK : 0 ≤ K)
    (hCK : ∀ (μ : ℝ) (hμ : 0 < μ) (x : X),
      ‖C ⟨LinearPMap.resolvent S.generator μ x,
        hAC (LinearPMap.resolvent_mem_domain
          (S.mem_continuousResolventSet_generator hb hμ) x)⟩‖ ≤
          K / (μ - 0) * ‖x‖) :
    ∃ T : StronglyContinuousSemigroup X,
      T.generator = S.generator + C ∧ T.HasGrowthBound (M * K) M := by
  let S' := FellerSpace.liftedSemigroup hb
  have hb' : S'.HasGrowthBound 0 1 := FellerSpace.liftedSemigroup_hasGrowthBound hb
  let C' := FellerSpace.liftPMap hb C
  have hgen' : S'.generator = FellerSpace.liftPMap hb S.generator :=
    FellerSpace.liftedSemigroup_generator hb
  have hAC' : S'.generator.domain ≤ C'.domain := by rw [hgen']; exact fun _ hx ↦ hAC hx
  have hM0 : 0 ≤ M := zero_le_one.trans hb.one_le
  have hMK : 0 ≤ M * K := mul_nonneg hM0 hK
  have hCK' : ∀ (μ : ℝ) (hμ : 0 < μ) (x : FellerSpace hb),
      ‖C' ⟨LinearPMap.resolvent S'.generator μ x,
        hAC' (LinearPMap.resolvent_mem_domain
          (S'.mem_continuousResolventSet_generator hb' hμ) x)⟩‖ ≤
          (M * K) / (μ - 0) * ‖x‖ := by
    intro μ hμ x
    have hmemS := S.mem_continuousResolventSet_generator hb hμ
    have hval : (LinearPMap.resolvent S'.generator μ x).val =
        LinearPMap.resolvent S.generator μ x.val := by
      rw [hgen']; exact FellerSpace.liftPMap_resolvent_val hb hmemS x
    have hCval : (C' ⟨LinearPMap.resolvent S'.generator μ x,
        hAC' (LinearPMap.resolvent_mem_domain
          (S'.mem_continuousResolventSet_generator hb' hμ) x)⟩).val =
        C ⟨LinearPMap.resolvent S.generator μ x.val,
          hAC (LinearPMap.resolvent_mem_domain hmemS x.val)⟩ := by
      change C ⟨(LinearPMap.resolvent S'.generator μ x).val, _⟩ = _
      exact congrArg C (Subtype.ext hval)
    change hb.fellerNorm (C' ⟨LinearPMap.resolvent S'.generator μ x, _⟩).val ≤
      (M * K) / (μ - 0) * hb.fellerNorm x.val
    rw [hCval]
    calc hb.fellerNorm (C ⟨LinearPMap.resolvent S.generator μ x.val, _⟩)
        ≤ M * ‖C ⟨LinearPMap.resolvent S.generator μ x.val, _⟩‖ := hb.fellerNorm_le_mul_norm _
      _ ≤ M * (K / (μ - 0) * ‖x.val‖) := mul_le_mul_of_nonneg_left (hCK μ hμ x.val) hM0
      _ = (M * K) / (μ - 0) * ‖x.val‖ := by ring
      _ ≤ (M * K) / (μ - 0) * hb.fellerNorm x.val :=
          mul_le_mul_of_nonneg_left (hb.norm_le_fellerNorm x.val)
            (div_nonneg hMK (sub_pos.mpr hμ).le)
  obtain ⟨T', ⟨hT'gen, hT'b⟩, -⟩ :=
    existsUnique_generator_eq_add_and_hasGrowthBound_one hb' hAC' hMK hCK'
  rw [zero_add] at hT'b
  refine ⟨T'.similar (FellerSpace.toOriginal hb), ?_,
    FellerSpace.similar_toOriginal_hasGrowthBound hb T' hT'b⟩
  rw [FellerSpace.unliftSemigroup_generator hb T', hT'gen, FellerSpace.unliftPMap_add,
    hgen', FellerSpace.unliftPMap_liftPMap, FellerSpace.unliftPMap_liftPMap]

/-- **Generation under unbounded resolvent-bounded perturbations (real Banach spaces)**: if `S` is a
`C₀`-semigroup on a real Banach space `X` with growth bound `(ω, M)`, `C : X →ₗ.[ℝ] X` satisfies
`S.generator.domain ≤ C.domain`, and `‖C (R(μ, S.generator) x)‖ ≤ (K / (μ - ω)) * ‖x‖` for all
`μ > ω` (`0 ≤ K`), then `S.generator + C` generates a unique `C₀`-semigroup `T` on `X`, and `T`
satisfies `T.HasGrowthBound (ω + M * K) M`. -/
theorem existsUnique_generator_eq_add_of_norm_compResolvent_le
    {S : StronglyContinuousSemigroup X} {C : X →ₗ.[ℝ] X} {ω M K : ℝ}
    (hb : S.HasGrowthBound ω M) (hAC : S.generator.domain ≤ C.domain) (hK : 0 ≤ K)
    (hCK : ∀ (μ : ℝ) (hμ : ω < μ) (x : X),
      ‖C ⟨LinearPMap.resolvent S.generator μ x,
        hAC (LinearPMap.resolvent_mem_domain
          (S.mem_continuousResolventSet_generator hb hμ) x)⟩‖ ≤
          K / (μ - ω) * ‖x‖) :
    ∃! T : StronglyContinuousSemigroup X,
      T.generator = S.generator + C ∧ T.HasGrowthBound (ω + M * K) M := by
  let Sω := S.expShift ω
  have hb0 : Sω.HasGrowthBound 0 M := by simpa only [sub_self] using hb.expShift (lambda := ω)
  have hACω : Sω.generator.domain ≤ C.domain := by
    rw [S.generator_expShift, LinearPMap.subScalar_domain]; exact hAC
  have hCKω : ∀ (ν : ℝ) (hν : 0 < ν) (x : X),
      ‖C ⟨LinearPMap.resolvent Sω.generator ν x,
        hACω (LinearPMap.resolvent_mem_domain
          (Sω.mem_continuousResolventSet_generator hb0 hν) x)⟩‖ ≤
          K / (ν - 0) * ‖x‖ := by
    intro ν hν x
    have hμ : ω < ν + ω := by linarith
    have hmem : ν + ω ∈ S.generator.continuousResolventSet :=
      S.mem_continuousResolventSet_generator hb hμ
    have hres : LinearPMap.resolvent Sω.generator ν = LinearPMap.resolvent S.generator (ν + ω) := by
      rw [S.generator_expShift, TauCeti.LinearPMap.resolvent_subScalar hmem]
    have hsub : (⟨LinearPMap.resolvent Sω.generator ν x,
        hACω (LinearPMap.resolvent_mem_domain
          (Sω.mem_continuousResolventSet_generator hb0 hν) x)⟩ :
          C.domain) =
        ⟨LinearPMap.resolvent S.generator (ν + ω) x,
          hAC (LinearPMap.resolvent_mem_domain hmem x)⟩ :=
      Subtype.ext (DFunLike.congr_fun hres x)
    rw [hsub, sub_zero]
    simpa only [add_sub_cancel_right] using hCK (ν + ω) hμ x
  obtain ⟨Tω, hTω_gen, hTω_b⟩ :=
    exists_generator_eq_add_of_hasGrowthBound_zero hb0 hACω hK hCKω
  let T := Tω.expShift (-ω)
  have hT_gen : T.generator = S.generator + C := by
    rw [Tω.generator_expShift, hTω_gen, S.generator_expShift, LinearPMap.subScalar_add_left,
      LinearPMap.subScalar_subScalar, add_neg_cancel, LinearPMap.subScalar_zero]
  have hT_b : T.HasGrowthBound (ω + M * K) M := by
    simpa only [sub_neg_eq_add, add_comm (M * K) ω] using hTω_b.expShift (lambda := -ω)
  exact ⟨T, ⟨hT_gen, hT_b⟩,
    fun T' hT' ↦ StronglyContinuousSemigroup.eq_of_generator_eq (hT'.1.trans hT_gen.symm)⟩

/-- Convenience existence form of `existsUnique_generator_eq_add_of_norm_compResolvent_le`. -/
theorem exists_generator_eq_add_of_norm_compResolvent_le
    {S : StronglyContinuousSemigroup X} {C : X →ₗ.[ℝ] X} {ω M K : ℝ}
    (hb : S.HasGrowthBound ω M) (hAC : S.generator.domain ≤ C.domain) (hK : 0 ≤ K)
    (hCK : ∀ (μ : ℝ) (hμ : ω < μ) (x : X),
      ‖C ⟨LinearPMap.resolvent S.generator μ x,
        hAC (LinearPMap.resolvent_mem_domain
          (S.mem_continuousResolventSet_generator hb hμ) x)⟩‖ ≤
          K / (μ - ω) * ‖x‖) :
    ∃ T : StronglyContinuousSemigroup X,
      T.generator = S.generator + C ∧ T.HasGrowthBound (ω + M * K) M :=
  (existsUnique_generator_eq_add_of_norm_compResolvent_le hb hAC hK hCK).exists

end RealGeneration

section ComplexGeneration

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]

/-- **Generation under unbounded resolvent-bounded perturbations (complex Banach spaces)**: if `S`
is a complex-linear `C₀`-semigroup on a complex Banach space `X` with growth bound `(ω, M)`,
`C : X →ₗ.[ℂ] X` satisfies `(S.complexGenerator hS).domain ≤ C.domain`, and
`‖C (R(μ, S.complexGenerator hS) x)‖ ≤ (K / (μ - ω)) * ‖x‖` for every real `μ > ω` (`0 ≤ K`), then
`S.complexGenerator hS + C` generates a unique complex-linear `C₀`-semigroup `T` on `X`, with
growth bound `(ω + M * K, M)`. -/
theorem existsUnique_complexGenerator_eq_add_of_norm_compResolvent_le
    {S : StronglyContinuousSemigroup X} {C : X →ₗ.[ℂ] X} {ω M K : ℝ}
    (hS : S.IsComplexLinear) (hb : S.HasGrowthBound ω M)
    (hAC : (S.complexGenerator hS).domain ≤ C.domain) (hK : 0 ≤ K)
    (hCK : ∀ (μ : ℝ) (hμ : ω < μ) (x : X),
      ‖C ⟨LinearPMap.resolvent (S.complexGenerator hS) (μ : ℂ) x,
        hAC (LinearPMap.resolvent_mem_domain
          (S.mem_continuousResolventSet_complexGenerator hS hb (by simpa using hμ)) x)⟩‖ ≤
            K / (μ - ω) * ‖x‖) :
    ∃! T : StronglyContinuousSemigroup X,
      (∃ hT : T.IsComplexLinear, T.complexGenerator hT = S.complexGenerator hS + C) ∧
        T.HasGrowthBound (ω + M * K) M := by
  let A := S.complexGenerator hS
  have hA_rest : A.restrictScalars ℝ = S.generator := S.complexGenerator_restrictScalars hS
  have hAC_real : S.generator.domain ≤ (C.restrictScalars ℝ).domain := by
    rw [← hA_rest]
    exact fun _ hx ↦
      (C.mem_restrictScalars_domain ℝ).mpr (hAC ((A.mem_restrictScalars_domain ℝ).mp hx))
  have hCK_real : ∀ (μ : ℝ) (hμ : ω < μ) (x : X),
      ‖(C.restrictScalars ℝ) ⟨LinearPMap.resolvent S.generator μ x,
        hAC_real (LinearPMap.resolvent_mem_domain
          (S.mem_continuousResolventSet_generator hb hμ) x)⟩‖ ≤
          K / (μ - ω) * ‖x‖ := by
    intro μ hμ x
    have hmemR : μ ∈ (A.restrictScalars ℝ).continuousResolventSet := by
      rw [hA_rest]; exact S.mem_continuousResolventSet_generator hb hμ
    have hres_eq : LinearPMap.resolvent S.generator μ x = LinearPMap.resolvent A (μ : ℂ) x := by
      have h1 := DFunLike.congr_fun (LinearPMap.restrictScalars_resolvent hmemR) x
      rw [Complex.coe_algebraMap, hA_rest, ContinuousLinearMap.coe_restrictScalars'] at h1
      exact h1.symm
    have hval : (C.restrictScalars ℝ) ⟨LinearPMap.resolvent S.generator μ x,
        hAC_real (LinearPMap.resolvent_mem_domain
          (S.mem_continuousResolventSet_generator hb hμ) x)⟩ =
        C ⟨LinearPMap.resolvent A (μ : ℂ) x,
          hAC (LinearPMap.resolvent_mem_domain
            (S.mem_continuousResolventSet_complexGenerator hS hb (by simpa using hμ)) x)⟩ := by
      rw [LinearPMap.restrictScalars_apply]
      exact congrArg C (Subtype.ext hres_eq)
    rw [hval]
    exact hCK μ hμ x
  obtain ⟨T, ⟨hT_gen, hT_b⟩, -⟩ :=
    existsUnique_generator_eq_add_of_norm_compResolvent_le hb hAC_real hK hCK_real
  have hT_rest : T.generator = (A + C).restrictScalars ℝ := by
    rw [hT_gen, LinearPMap.restrictScalars_add, hA_rest]
  have hT_cl : T.IsComplexLinear := T.isComplexLinear_of_generator_eq_restrictScalars hT_rest
  have hT_cgen : T.complexGenerator hT_cl = A + C :=
    T.complexGenerator_eq_of_generator_eq_restrictScalars hT_cl hT_rest
  refine ⟨T, ⟨⟨hT_cl, hT_cgen⟩, hT_b⟩, ?_⟩
  rintro T' ⟨⟨hT'_cl, hT'_cgen⟩, -⟩
  apply StronglyContinuousSemigroup.eq_of_generator_eq
  rw [← T'.complexGenerator_restrictScalars hT'_cl, hT'_cgen, hT_rest]

/-- Convenience existence form of
`existsUnique_complexGenerator_eq_add_of_norm_compResolvent_le`. -/
theorem exists_complexGenerator_eq_add_of_norm_compResolvent_le
    {S : StronglyContinuousSemigroup X} {C : X →ₗ.[ℂ] X} {ω M K : ℝ}
    (hS : S.IsComplexLinear) (hb : S.HasGrowthBound ω M)
    (hAC : (S.complexGenerator hS).domain ≤ C.domain) (hK : 0 ≤ K)
    (hCK : ∀ (μ : ℝ) (hμ : ω < μ) (x : X),
      ‖C ⟨LinearPMap.resolvent (S.complexGenerator hS) (μ : ℂ) x,
        hAC (LinearPMap.resolvent_mem_domain
          (S.mem_continuousResolventSet_complexGenerator hS hb (by simpa using hμ)) x)⟩‖ ≤
            K / (μ - ω) * ‖x‖) :
    ∃ T : StronglyContinuousSemigroup X,
      (∃ hT : T.IsComplexLinear, T.complexGenerator hT = S.complexGenerator hS + C) ∧
        T.HasGrowthBound (ω + M * K) M :=
  (existsUnique_complexGenerator_eq_add_of_norm_compResolvent_le hS hb hAC hK hCK).exists

end ComplexGeneration

end TauCeti.Semigroups

/-! ### Section 3: Extended-real Yosida distance and semigroup comparison bound -/

namespace LinearPMap

section YosidaDistance

variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- The extended-real **Yosida distance** between two unbounded `𝕜`-linear operators `A` and `B`:
`d_Y(A, B) = limsup_{μ → +∞} μ ^ 2 * ‖R(μ, A) - R(μ, B)‖ ∈ [0, ∞]`. -/
def yosidaDistance (A B : X →ₗ.[𝕜] X) : EReal :=
  Filter.limsup
    (fun μ : ℝ ↦
      (((μ ^ 2 * ‖A.resolvent (algebraMap ℝ 𝕜 μ) - B.resolvent (algebraMap ℝ 𝕜 μ)‖ : ℝ) : EReal)))
    Filter.atTop

/-- Unfolding equation for `LinearPMap.yosidaDistance`. -/
theorem yosidaDistance_def (A B : X →ₗ.[𝕜] X) :
    A.yosidaDistance B =
      Filter.limsup
        (fun μ : ℝ ↦
          (((μ ^ 2 *
            ‖A.resolvent (algebraMap ℝ 𝕜 μ) - B.resolvent (algebraMap ℝ 𝕜 μ)‖ : ℝ) : EReal)))
        Filter.atTop :=
  (rfl)

/-- Tail `inf`-`sup` formula for `LinearPMap.yosidaDistance` above any threshold `ω₀ : ℝ`. -/
theorem yosidaDistance_eq_iInf_iSup (A B : X →ₗ.[𝕜] X) (ω₀ : ℝ) :
    A.yosidaDistance B =
      ⨅ Λ ≥ ω₀, ⨆ μ ≥ Λ,
        (((μ ^ 2 *
          ‖A.resolvent (algebraMap ℝ 𝕜 μ) - B.resolvent (algebraMap ℝ 𝕜 μ)‖ : ℝ) : EReal)) := by
  let f : ℝ → EReal := fun μ ↦
    (((μ ^ 2 * ‖A.resolvent (algebraMap ℝ 𝕜 μ) - B.resolvent (algebraMap ℝ 𝕜 μ)‖ : ℝ) : EReal))
  rw [yosidaDistance_def]
  change Filter.limsup f Filter.atTop = ⨅ Λ ≥ ω₀, ⨆ μ ≥ Λ, f μ
  refine le_antisymm ?_ ?_
  · refine le_iInf₂ fun Λ _ ↦ Filter.limsup_le_of_le (h := ?_)
    filter_upwards [eventually_ge_atTop Λ] with μ hμ
    exact le_iSup₂ (f := fun (μ : ℝ) (_ : μ ≥ Λ) ↦ f μ) μ hμ
  · rw [Filter.limsup_eq]
    refine le_sInf fun a ha ↦ ?_
    obtain ⟨Λ₀, hΛ₀⟩ := eventually_atTop.mp ha
    let Λ := max Λ₀ ω₀
    have hle : (⨆ μ ≥ Λ, f μ) ≤ a :=
      iSup₂_le fun μ hμ ↦ hΛ₀ μ ((le_max_left Λ₀ ω₀).trans hμ)
    exact (iInf₂_le (f := fun (Λ : ℝ) (_ : Λ ≥ ω₀) ↦ ⨆ μ ≥ Λ, f μ) Λ (le_max_right Λ₀ ω₀)).trans hle

/-- The Yosida distance is nonnegative (`0 ≤ d_Y(A, B)`). -/
theorem yosidaDistance_nonneg (A B : X →ₗ.[𝕜] X) : 0 ≤ A.yosidaDistance B := by
  rw [yosidaDistance_eq_iInf_iSup A B 0]
  refine le_iInf₂ fun Λ _ ↦ le_trans (EReal.coe_nonneg.mpr (by positivity))
    (le_iSup₂ (f := fun (μ : ℝ) (_ : μ ≥ Λ) ↦
      (((μ ^ 2 * ‖A.resolvent (algebraMap ℝ 𝕜 μ) - B.resolvent (algebraMap ℝ 𝕜 μ)‖ : ℝ) : EReal)))
      Λ le_rfl)

/-- Reflexivity of the Yosida distance (`d_Y(A, A) = 0`). -/
@[simp]
theorem yosidaDistance_self (A : X →ₗ.[𝕜] X) : A.yosidaDistance A = 0 := by
  simp [yosidaDistance_def]

/-- Symmetry of the Yosida distance (`d_Y(A, B) = d_Y(B, A)`). -/
theorem yosidaDistance_comm (A B : X →ₗ.[𝕜] X) : A.yosidaDistance B = B.yosidaDistance A := by
  simp only [yosidaDistance_def, norm_sub_rev]

/-- Eventual upper bound criterion for `LinearPMap.yosidaDistance`. -/
theorem yosidaDistance_le_of_eventually {A B : X →ₗ.[𝕜] X} {D : ℝ}
    (h : ∀ᶠ μ : ℝ in Filter.atTop,
      μ ^ 2 * ‖A.resolvent (algebraMap ℝ 𝕜 μ) - B.resolvent (algebraMap ℝ 𝕜 μ)‖ ≤ D) :
    A.yosidaDistance B ≤ (D : EReal) := by
  rw [yosidaDistance_def]
  exact Filter.limsup_le_of_le (h := h.mono fun _ hμ ↦ EReal.coe_le_coe_iff.mpr hμ)

/-- Strict upper bounds on `A.yosidaDistance B` yield eventual quadratic resolvent-difference
estimates. -/
theorem eventually_norm_resolvent_sub_le_of_yosidaDistance_lt {A B : X →ₗ.[𝕜] X} {D : ℝ}
    (h : A.yosidaDistance B < (D : EReal)) :
    ∀ᶠ μ : ℝ in Filter.atTop,
      μ ^ 2 * ‖A.resolvent (algebraMap ℝ 𝕜 μ) - B.resolvent (algebraMap ℝ 𝕜 μ)‖ ≤ D :=
  (Filter.eventually_lt_of_limsup_lt h).mono fun _ hμ ↦ (EReal.coe_lt_coe_iff.mp hμ).le

/-- Triangle inequality for the extended-real Yosida distance:
`d_Y(A, C) ≤ d_Y(A, B) + d_Y(B, C)`. -/
theorem yosidaDistance_triangle (A B C : X →ₗ.[𝕜] X) :
    A.yosidaDistance C ≤ A.yosidaDistance B + B.yosidaDistance C := by
  have hAB_nb : A.yosidaDistance B ≠ ⊥ :=
    ne_of_gt ((EReal.bot_lt_coe 0).trans_le (A.yosidaDistance_nonneg B))
  have hBC_nb : B.yosidaDistance C ≠ ⊥ :=
    ne_of_gt ((EReal.bot_lt_coe 0).trans_le (B.yosidaDistance_nonneg C))
  rcases eq_or_ne (A.yosidaDistance B) ⊤ with hAB_top | hAB_fin
  · rw [hAB_top, EReal.top_add_of_ne_bot hBC_nb]; exact le_top
  rcases eq_or_ne (B.yosidaDistance C) ⊤ with hBC_top | hBC_fin
  · rw [hBC_top, EReal.add_top_of_ne_bot hAB_nb]; exact le_top
  set a : ℝ := (A.yosidaDistance B).toReal
  set b : ℝ := (B.yosidaDistance C).toReal
  have ha : (a : EReal) = A.yosidaDistance B := EReal.coe_toReal hAB_fin hAB_nb
  have hb : (b : EReal) = B.yosidaDistance C := EReal.coe_toReal hBC_fin hBC_nb
  rw [← ha, ← hb, ← EReal.coe_add]
  have hall : ∀ ε : ℝ, 0 < ε → A.yosidaDistance C ≤ ((a + b + 2 * ε : ℝ) : EReal) := by
    intro ε hε
    have h1 : A.yosidaDistance B < ((a + ε : ℝ) : EReal) := by
      rw [← ha, EReal.coe_lt_coe_iff]; linarith
    have h2 : B.yosidaDistance C < ((b + ε : ℝ) : EReal) := by
      rw [← hb, EReal.coe_lt_coe_iff]; linarith
    refine yosidaDistance_le_of_eventually ?_
    filter_upwards [eventually_norm_resolvent_sub_le_of_yosidaDistance_lt h1,
      eventually_norm_resolvent_sub_le_of_yosidaDistance_lt h2] with μ hμ1 hμ2
    have htri : ‖A.resolvent (algebraMap ℝ 𝕜 μ) - C.resolvent (algebraMap ℝ 𝕜 μ)‖ ≤
        ‖A.resolvent (algebraMap ℝ 𝕜 μ) - B.resolvent (algebraMap ℝ 𝕜 μ)‖ +
          ‖B.resolvent (algebraMap ℝ 𝕜 μ) - C.resolvent (algebraMap ℝ 𝕜 μ)‖ := by
      simpa only [sub_add_sub_cancel] using norm_add_le
        (A.resolvent (algebraMap ℝ 𝕜 μ) - B.resolvent (algebraMap ℝ 𝕜 μ))
        (B.resolvent (algebraMap ℝ 𝕜 μ) - C.resolvent (algebraMap ℝ 𝕜 μ))
    calc μ ^ 2 * ‖A.resolvent (algebraMap ℝ 𝕜 μ) - C.resolvent (algebraMap ℝ 𝕜 μ)‖
        ≤ μ ^ 2 * (‖A.resolvent (algebraMap ℝ 𝕜 μ) - B.resolvent (algebraMap ℝ 𝕜 μ)‖ +
            ‖B.resolvent (algebraMap ℝ 𝕜 μ) - C.resolvent (algebraMap ℝ 𝕜 μ)‖) :=
          mul_le_mul_of_nonneg_left htri (sq_nonneg μ)
      _ ≤ a + b + 2 * ε := by linarith
  rcases eq_or_ne (A.yosidaDistance C) ⊤ with hAC_top | hAC_fin
  · exfalso
    have h1 := hall 1 zero_lt_one
    rw [hAC_top] at h1
    exact EReal.coe_ne_top _ (top_le_iff.mp h1)
  have hAC_nb : A.yosidaDistance C ≠ ⊥ :=
    ne_of_gt ((EReal.bot_lt_coe 0).trans_le (A.yosidaDistance_nonneg C))
  rw [← EReal.coe_toReal hAC_fin hAC_nb, EReal.coe_le_coe_iff]
  by_contra! hgt
  set ε : ℝ := ((A.yosidaDistance C).toReal - (a + b)) / 4
  have hle := hall ε (by dsimp only [ε]; linarith)
  rw [← EReal.coe_toReal hAC_fin hAC_nb, EReal.coe_le_coe_iff] at hle
  dsimp only [ε] at hle
  linarith

/-- On a subsingleton normed space, any two partial operators have Yosida distance `0`. -/
@[simp]
theorem yosidaDistance_subsingleton [Subsingleton X] (A B : X →ₗ.[𝕜] X) :
    A.yosidaDistance B = 0 := by
  rw [yosidaDistance_def]
  have hzero : (fun μ : ℝ ↦
      (((μ ^ 2 *
        ‖A.resolvent (algebraMap ℝ 𝕜 μ) - B.resolvent (algebraMap ℝ 𝕜 μ)‖ : ℝ) : EReal))) =
      fun _ ↦ 0 := by
    ext μ
    rw [Subsingleton.elim (A.resolvent (algebraMap ℝ 𝕜 μ) - B.resolvent (algebraMap ℝ 𝕜 μ)) 0,
      norm_zero, mul_zero, EReal.coe_zero]
  rw [hzero, Filter.limsup_const]

end YosidaDistance

section RestrictScalarsYosida

/-- For complex partial linear operators `A, B : X →ₗ.[ℂ] X` whose resolvent sets eventually
contain positive real rays, restricting scalars to `ℝ` preserves the Yosida distance. -/
theorem yosidaDistance_restrictScalars {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {A B : X →ₗ.[ℂ] X}
    (hA : ∀ᶠ μ : ℝ in Filter.atTop, (μ : ℂ) ∈ A.continuousResolventSet)
    (hB : ∀ᶠ μ : ℝ in Filter.atTop, (μ : ℂ) ∈ B.continuousResolventSet) :
    (A.restrictScalars ℝ).yosidaDistance (B.restrictScalars ℝ) = A.yosidaDistance B := by
  rw [yosidaDistance_def, yosidaDistance_def]
  refine Filter.limsup_congr ?_
  filter_upwards [hA, hB] with μ hμA hμB
  have hμA' : μ ∈ (A.restrictScalars ℝ).continuousResolventSet :=
    mem_continuousResolventSet_restrictScalars_iff.mpr
      (by simpa only [Complex.coe_algebraMap] using hμA)
  have hμB' : μ ∈ (B.restrictScalars ℝ).continuousResolventSet :=
    mem_continuousResolventSet_restrictScalars_iff.mpr
      (by simpa only [Complex.coe_algebraMap] using hμB)
  have hsub : (A.restrictScalars ℝ).resolvent (algebraMap ℝ ℝ μ) -
      (B.restrictScalars ℝ).resolvent (algebraMap ℝ ℝ μ) =
      (A.resolvent (algebraMap ℝ ℂ μ) - B.resolvent (algebraMap ℝ ℂ μ)).restrictScalars ℝ := by
    rw [Algebra.algebraMap_self, RingHom.id_apply, ← restrictScalars_resolvent hμA',
      ← restrictScalars_resolvent hμB']
    rfl
  rw [hsub, ContinuousLinearMap.norm_restrictScalars]

end RestrictScalarsYosida

end LinearPMap

namespace TauCeti.Semigroups

section YosidaComparisonReal

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

private lemma norm_exp_yosida_sub_apply_le
    {S₁ S₂ : StronglyContinuousSemigroup X} {ω₀ M₁ M₂ μ t D' : ℝ}
    (hb₁ : S₁.HasGrowthBound ω₀ M₁) (hb₂ : S₂.HasGrowthBound ω₀ M₂)
    (hμ0 : 0 < μ) (hμω : ω₀ < μ) (ht : 0 ≤ t)
    (hdiff : μ ^ 2 *
      ‖LinearPMap.resolvent S₁.generator μ - LinearPMap.resolvent S₂.generator μ‖ ≤ D')
    (x : X) :
    ‖NormedSpace.exp (t • LinearPMap.yosidaApproximation S₁.generator μ) x -
      NormedSpace.exp (t • LinearPMap.yosidaApproximation S₂.generator μ) x‖ ≤
        t * M₁ * M₂ * Real.exp (t * μ * ω₀ / (μ - ω₀)) * D' * ‖x‖ := by
  let B₁ : X →L[ℝ] X := LinearPMap.yosidaApproximation S₁.generator μ
  let B₂ : X →L[ℝ] X := LinearPMap.yosidaApproximation S₂.generator μ
  have hB_diff : B₁ - B₂ =
      μ ^ 2 • (LinearPMap.resolvent S₁.generator μ - LinearPMap.resolvent S₂.generator μ) := by
    dsimp only [B₁, B₂]
    rw [LinearPMap.yosidaApproximation_def, LinearPMap.yosidaApproximation_def, smul_sub]
    abel
  have hB_norm : ‖B₂ - B₁‖ ≤ D' := by
    rw [norm_sub_rev, hB_diff, norm_smul, Real.norm_eq_abs, abs_of_pos (pow_pos hμ0 2)]
    exact hdiff
  let φ : ℝ → X := fun s ↦ NormedSpace.exp ((t - s) • B₁) (NormedSpace.exp (s • B₂) x)
  let φ' : ℝ → X := fun s ↦
    NormedSpace.exp ((t - s) • B₁) ((B₂ - B₁) (NormedSpace.exp (s • B₂) x))
  have hderiv (s : ℝ) : HasDerivAt φ (φ' s) s := by
    have h1 := (hasDerivAt_exp_smul_const B₁ (t - s)).comp_const_sub t s
    have h2 : HasDerivAt (fun u : ℝ ↦ NormedSpace.exp (u • B₂) x)
        ((B₂ * NormedSpace.exp (s • B₂)) x) s := by
      simpa only [ContinuousLinearMap.map_zero, add_zero] using
        (hasDerivAt_exp_smul_const' B₂ s).clm_apply (hasDerivAt_const s x)
    refine (h1.clm_apply h2).congr_deriv ?_
    simp only [φ', neg_apply, mul_apply_eq_comp, sub_apply, map_sub]
    abel
  let K : ℝ := M₁ * M₂ * Real.exp (t * μ * ω₀ / (μ - ω₀)) * D' * ‖x‖
  have hK_bound : ∀ s ∈ Icc (0 : ℝ) t, ‖φ' s‖ ≤ K := fun s hs ↦ by
    have hs1 : 0 ≤ t - s := sub_nonneg.mpr hs.2
    have he1 := norm_exp_smul_yosidaApproximation_generator_le hb₁ hμ0 hμω hs1
    have he2 := norm_exp_smul_yosidaApproximation_generator_le hb₂ hμ0 hμω hs.1
    have hM1_nn : 0 ≤ M₁ := zero_le_one.trans hb₁.one_le
    have hM2_nn : 0 ≤ M₂ := zero_le_one.trans hb₂.one_le
    have hexp_prod :
        (M₁ * Real.exp ((t - s) * μ * ω₀ / (μ - ω₀))) *
          (M₂ * Real.exp (s * μ * ω₀ / (μ - ω₀))) =
        M₁ * M₂ * Real.exp (t * μ * ω₀ / (μ - ω₀)) := by
      calc (M₁ * Real.exp ((t - s) * μ * ω₀ / (μ - ω₀))) *
            (M₂ * Real.exp (s * μ * ω₀ / (μ - ω₀)))
          = M₁ * M₂ * (Real.exp ((t - s) * μ * ω₀ / (μ - ω₀)) *
              Real.exp (s * μ * ω₀ / (μ - ω₀))) := by ring
        _ = M₁ * M₂ * Real.exp (t * μ * ω₀ / (μ - ω₀)) := by
            rw [← Real.exp_add]; congr 2; ring
    calc ‖φ' s‖
        ≤ ‖NormedSpace.exp ((t - s) • B₁)‖ *
            ‖(B₂ - B₁) (NormedSpace.exp (s • B₂) x)‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ ‖NormedSpace.exp ((t - s) • B₁)‖ *
            (‖B₂ - B₁‖ * (‖NormedSpace.exp (s • B₂)‖ * ‖x‖)) := by
          gcongr
          exact ((B₂ - B₁).le_opNorm _).trans
            (mul_le_mul_of_nonneg_left ((NormedSpace.exp (s • B₂)).le_opNorm x) (norm_nonneg _))
      _ = (‖NormedSpace.exp ((t - s) • B₁)‖ * ‖NormedSpace.exp (s • B₂)‖) *
            ‖B₂ - B₁‖ * ‖x‖ := by ring
      _ ≤ ((M₁ * Real.exp ((t - s) * μ * ω₀ / (μ - ω₀))) *
            (M₂ * Real.exp (s * μ * ω₀ / (μ - ω₀)))) * D' * ‖x‖ := by gcongr
      _ = K := by rw [hexp_prod]
  have hmvt := (convex_Icc (0 : ℝ) t).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s _ ↦ (hderiv s).hasDerivWithinAt) hK_bound
    (left_mem_Icc.mpr ht) (right_mem_Icc.mpr ht)
  have hφ0 : φ 0 = NormedSpace.exp (t • B₁) x := by simp [φ]
  have hφt : φ t = NormedSpace.exp (t • B₂) x := by simp [φ]
  rw [hφt, hφ0, norm_sub_rev, sub_zero, Real.norm_of_nonneg ht] at hmvt
  exact hmvt.trans_eq (by dsimp only [K]; ring)

private lemma tendsto_mul_div_sub_atTop (t ω₀ : ℝ) :
    Tendsto (fun μ : ℝ ↦ t * μ * ω₀ / (μ - ω₀)) atTop (𝓝 (ω₀ * t)) := by
  have hinv : Tendsto (fun μ : ℝ ↦ 1 - ω₀ * μ⁻¹) atTop (𝓝 (1 - ω₀ * 0)) :=
    tendsto_const_nhds.sub (tendsto_const_nhds.mul tendsto_inv_atTop_zero)
  rw [mul_zero, sub_zero] at hinv
  have hquot : Tendsto (fun μ : ℝ ↦ (ω₀ * t) / (1 - ω₀ * μ⁻¹)) atTop (𝓝 ((ω₀ * t) / 1)) :=
    tendsto_const_nhds.div hinv one_ne_zero
  rw [div_one] at hquot
  refine hquot.congr' ?_
  filter_upwards [eventually_gt_atTop (max (|ω₀| + 1) 1)] with μ hμ
  have hμ0 : μ ≠ 0 := by linarith [abs_nonneg ω₀, le_max_right (|ω₀| + 1) 1]
  have hsub : μ - ω₀ ≠ 0 := by linarith [le_abs_self ω₀, le_max_left (|ω₀| + 1) 1]
  have hden : 1 - ω₀ * μ⁻¹ ≠ 0 := fun h0 ↦ hsub <| by
    have := congrArg (· * μ) h0
    rw [sub_mul, one_mul, mul_assoc, inv_mul_cancel₀ hμ0, mul_one, zero_mul] at this
    exact this
  field_simp [hμ0, hsub, hden]

/-- **Semigroup comparison bound via Yosida distance (nonnegative time `t : ℝ≥0`)**: if `S₁, S₂`
are `C₀`-semigroups on a real Banach space `X` with growth bounds `(ω₀, M₁)` and `(ω₀, M₂)` and
`LinearPMap.yosidaDistance S₁.generator S₂.generator ≤ (D : EReal)`, then
`‖S₁ t - S₂ t‖ ≤ (t : ℝ) * M₁ * M₂ * Real.exp (ω₀ * (t : ℝ)) * D` for every `t : ℝ≥0`. -/
theorem norm_sub_le_of_yosidaDistance_le
    {S₁ S₂ : StronglyContinuousSemigroup X} {ω₀ M₁ M₂ D : ℝ}
    (hb₁ : S₁.HasGrowthBound ω₀ M₁) (hb₂ : S₂.HasGrowthBound ω₀ M₂)
    (hdY : LinearPMap.yosidaDistance S₁.generator S₂.generator ≤ (D : EReal)) (t : ℝ≥0) :
    ‖S₁ t - S₂ t‖ ≤ (t : ℝ) * M₁ * M₂ * Real.exp (ω₀ * (t : ℝ)) * D := by
  have hD_nn : 0 ≤ D := EReal.coe_nonneg.mp ((LinearPMap.yosidaDistance_nonneg _ _).trans hdY)
  have hM1 : 0 ≤ M₁ := zero_le_one.trans hb₁.one_le
  have hM2 : 0 ≤ M₂ := zero_le_one.trans hb₂.one_le
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_
  have hfor_gt (ε : ℝ) (hε : 0 < ε) :
      ‖(S₁ t - S₂ t) x‖ ≤
        ((t : ℝ) * M₁ * M₂ * Real.exp (ω₀ * (t : ℝ)) * (D + ε)) * ‖x‖ := by
    set D' : ℝ := D + ε
    have hlt : LinearPMap.yosidaDistance S₁.generator S₂.generator < (D' : EReal) :=
      hdY.trans_lt (EReal.coe_lt_coe_iff.mpr (by dsimp only [D']; linarith))
    have h_ev := LinearPMap.eventually_norm_resolvent_sub_le_of_yosidaDistance_lt hlt
    have hlhs :=
      ((S₁.tendsto_exp_yosidaApproximation_generator t x).sub
        (S₂.tendsto_exp_yosidaApproximation_generator t x)).norm
    have hrhs : Tendsto
        (fun μ : ℝ ↦ (t : ℝ) * M₁ * M₂ * Real.exp ((t : ℝ) * μ * ω₀ / (μ - ω₀)) * D' * ‖x‖)
        atTop (𝓝 (((t : ℝ) * M₁ * M₂ * Real.exp (ω₀ * (t : ℝ)) * D') * ‖x‖)) := by
      have hexp := Real.continuous_exp.continuousAt.tendsto.comp
        (tendsto_mul_div_sub_atTop (t : ℝ) ω₀)
      exact ((hexp.const_mul ((t : ℝ) * M₁ * M₂)).mul_const D').mul_const ‖x‖
    refine le_of_tendsto_of_tendsto hlhs hrhs ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ), eventually_gt_atTop ω₀, h_ev]
      with μ hμ0 hμω hdiff
    rw [Algebra.algebraMap_self, RingHom.id_apply] at hdiff
    exact norm_exp_yosida_sub_apply_le hb₁ hb₂ hμ0 hμω t.coe_nonneg hdiff x
  by_contra! hgt
  set C : ℝ := (t : ℝ) * M₁ * M₂ * Real.exp (ω₀ * (t : ℝ)) * ‖x‖
  have hC_nn : 0 ≤ C := by dsimp only [C]; positivity
  rcases eq_or_lt_of_le hC_nn with hC0 | hC_pos
  · have h1 := hfor_gt 1 zero_lt_one
    have hrhs0 : ((t : ℝ) * M₁ * M₂ * Real.exp (ω₀ * (t : ℝ)) * (D + 1)) * ‖x‖ = 0 := by
      calc ((t : ℝ) * M₁ * M₂ * Real.exp (ω₀ * (t : ℝ)) * (D + 1)) * ‖x‖
          = C * (D + 1) := by dsimp only [C]; ring
        _ = 0 := by rw [← hC0, zero_mul]
    have hlhs0 : ((t : ℝ) * M₁ * M₂ * Real.exp (ω₀ * (t : ℝ)) * D) * ‖x‖ = 0 := by
      calc ((t : ℝ) * M₁ * M₂ * Real.exp (ω₀ * (t : ℝ)) * D) * ‖x‖
          = C * D := by dsimp only [C]; ring
        _ = 0 := by rw [← hC0, zero_mul]
    linarith
  · set δ : ℝ := ‖(S₁ t - S₂ t) x‖ -
      ((t : ℝ) * M₁ * M₂ * Real.exp (ω₀ * (t : ℝ)) * D) * ‖x‖
    have hδ : 0 < δ := sub_pos.mpr hgt
    have h1 := hfor_gt (δ / (2 * C)) (div_pos hδ (mul_pos zero_lt_two hC_pos))
    have hexpand : ((t : ℝ) * M₁ * M₂ * Real.exp (ω₀ * (t : ℝ)) * (D + δ / (2 * C))) * ‖x‖ =
        ((t : ℝ) * M₁ * M₂ * Real.exp (ω₀ * (t : ℝ)) * D) * ‖x‖ + δ / 2 := by
      calc ((t : ℝ) * M₁ * M₂ * Real.exp (ω₀ * (t : ℝ)) * (D + δ / (2 * C))) * ‖x‖
          = ((t : ℝ) * M₁ * M₂ * Real.exp (ω₀ * (t : ℝ)) * D) * ‖x‖ +
              C * (δ / (2 * C)) := by dsimp only [C]; ring
        _ = ((t : ℝ) * M₁ * M₂ * Real.exp (ω₀ * (t : ℝ)) * D) * ‖x‖ + δ / 2 := by
            congr 1; field_simp [hC_pos.ne']
    linarith

/-- Real-time (`0 ≤ t`) version of `norm_sub_le_of_yosidaDistance_le`. -/
theorem norm_realOperator_sub_le_of_yosidaDistance_le
    {S₁ S₂ : StronglyContinuousSemigroup X} {ω₀ M₁ M₂ D t : ℝ}
    (hb₁ : S₁.HasGrowthBound ω₀ M₁) (hb₂ : S₂.HasGrowthBound ω₀ M₂)
    (hdY : LinearPMap.yosidaDistance S₁.generator S₂.generator ≤ (D : EReal)) (ht : 0 ≤ t) :
    ‖S₁.realOperator t - S₂.realOperator t‖ ≤ t * M₁ * M₂ * Real.exp (ω₀ * t) * D := by
  rw [← Real.coe_toNNReal t ht, S₁.realOperator_coe, S₂.realOperator_coe]
  exact norm_sub_le_of_yosidaDistance_le hb₁ hb₂ hdY t.toNNReal

end YosidaComparisonReal

section YosidaComparisonComplex

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]

/-- Complex-generator version of `norm_sub_le_of_yosidaDistance_le` on a complex Banach space. -/
theorem norm_sub_le_of_yosidaDistance_complexGenerator_le
    {S₁ S₂ : StronglyContinuousSemigroup X} {ω₀ M₁ M₂ D : ℝ}
    (hS₁ : S₁.IsComplexLinear) (hS₂ : S₂.IsComplexLinear)
    (hb₁ : S₁.HasGrowthBound ω₀ M₁) (hb₂ : S₂.HasGrowthBound ω₀ M₂)
    (hdY : LinearPMap.yosidaDistance (S₁.complexGenerator hS₁) (S₂.complexGenerator hS₂) ≤
      (D : EReal)) (t : ℝ≥0) :
    ‖S₁ t - S₂ t‖ ≤ (t : ℝ) * M₁ * M₂ * Real.exp (ω₀ * (t : ℝ)) * D := by
  have hdY_real : LinearPMap.yosidaDistance S₁.generator S₂.generator ≤ (D : EReal) := by
    rw [← S₁.complexGenerator_restrictScalars hS₁, ← S₂.complexGenerator_restrictScalars hS₂,
      LinearPMap.yosidaDistance_restrictScalars
        ((eventually_gt_atTop ω₀).mono fun μ hμ ↦
          S₁.mem_continuousResolventSet_complexGenerator hS₁ hb₁ (by simpa using hμ))
        ((eventually_gt_atTop ω₀).mono fun μ hμ ↦
          S₂.mem_continuousResolventSet_complexGenerator hS₂ hb₂ (by simpa using hμ))]
    exact hdY
  exact norm_sub_le_of_yosidaDistance_le hb₁ hb₂ hdY_real t

/-- Bundled `X →L[ℂ] X` version of `norm_sub_le_of_yosidaDistance_complexGenerator_le`. -/
theorem norm_complexLinearOperator_sub_le_of_yosidaDistance_le
    {S₁ S₂ : StronglyContinuousSemigroup X} {ω₀ M₁ M₂ D : ℝ}
    (hS₁ : S₁.IsComplexLinear) (hS₂ : S₂.IsComplexLinear)
    (hb₁ : S₁.HasGrowthBound ω₀ M₁) (hb₂ : S₂.HasGrowthBound ω₀ M₂)
    (hdY : LinearPMap.yosidaDistance (S₁.complexGenerator hS₁) (S₂.complexGenerator hS₂) ≤
      (D : EReal)) (t : ℝ≥0) :
    ‖S₁.complexLinearOperator hS₁ t - S₂.complexLinearOperator hS₂ t‖ ≤
      (t : ℝ) * M₁ * M₂ * Real.exp (ω₀ * (t : ℝ)) * D := by
  have hrest : (S₁.complexLinearOperator hS₁ t - S₂.complexLinearOperator hS₂ t).restrictScalars ℝ =
      S₁ t - S₂ t := by ext x; simp
  rw [← ContinuousLinearMap.norm_restrictScalars (𝕜' := ℝ), hrest]
  exact norm_sub_le_of_yosidaDistance_complexGenerator_le hS₁ hS₂ hb₁ hb₂ hdY t

end YosidaComparisonComplex

/-! ### Section 4: Concrete nontrivial witnesses -/

section Witnesses

private lemma isResolventAt_smul_one_toPMap {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (a : ℝ) {μ : ℝ} (hμ : μ ≠ a) :
    LinearPMap.IsResolventAt (((a • (1 : X →L[ℝ] X) : X →L[ℝ] X) : X →ₗ[ℝ] X).toPMap ⊤) μ
      ((μ - a)⁻¹ • (1 : X →L[ℝ] X)) := by
  have hsub : μ - a ≠ 0 := sub_ne_zero.mpr hμ
  refine ⟨fun _ ↦ Submodule.mem_top, fun y ↦ ?_, fun x ↦ ?_⟩
  · change μ • ((μ - a)⁻¹ • y) - a • ((μ - a)⁻¹ • y) = y
    rw [← sub_smul, smul_smul, mul_inv_cancel₀ hsub, one_smul]
  · change (μ - a)⁻¹ • (μ • (x : X) - a • (x : X)) = (x : X)
    rw [← sub_smul, smul_smul, inv_mul_cancel₀ hsub, one_smul]

private lemma resolvent_id_generator {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {μ : ℝ} (hμ : μ ≠ 0) :
    LinearPMap.resolvent (StronglyContinuousSemigroup.id X).generator μ =
      μ⁻¹ • (1 : X →L[ℝ] X) := by
  have h0 : (StronglyContinuousSemigroup.id X).generator =
      (((0 : ℝ) • (1 : X →L[ℝ] X) : X →L[ℝ] X) : X →ₗ[ℝ] X).toPMap ⊤ := by
    rw [StronglyContinuousSemigroup.id_generator_eq_zero, zero_smul]
    exact LinearPMap.ext rfl fun _ _ _ ↦ rfl
  rw [h0, LinearPMap.resolvent_eq_of_isResolventAt (isResolventAt_smul_one_toPMap 0 hμ), sub_zero]

/-- On any nontrivial real normed space `X`, the scalar operators `a • 1` and `b • 1` have exact
Yosida distance `|a - b|`. -/
theorem yosidaDistance_smul_one_toPMap {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [Nontrivial X] (a b : ℝ) :
    LinearPMap.yosidaDistance
      (((a • (1 : X →L[ℝ] X) : X →L[ℝ] X) : X →ₗ[ℝ] X).toPMap ⊤)
      (((b • (1 : X →L[ℝ] X) : X →L[ℝ] X) : X →ₗ[ℝ] X).toPMap ⊤) =
        ((|a - b| : ℝ) : EReal) := by
  let Aa := (((a • (1 : X →L[ℝ] X) : X →L[ℝ] X) : X →ₗ[ℝ] X).toPMap ⊤)
  let Ab := (((b • (1 : X →L[ℝ] X) : X →L[ℝ] X) : X →ₗ[ℝ] X).toPMap ⊤)
  have htend_real : Tendsto
      (fun μ : ℝ ↦ μ ^ 2 * ‖Aa.resolvent (algebraMap ℝ ℝ μ) - Ab.resolvent (algebraMap ℝ ℝ μ)‖)
      atTop (𝓝 |a - b|) := by
    have hlim : Tendsto (fun μ : ℝ ↦ |a - b| / ((1 - a * μ⁻¹) * (1 - b * μ⁻¹)))
        atTop (𝓝 (|a - b| / ((1 - a * 0) * (1 - b * 0)))) :=
      tendsto_const_nhds.div
        ((tendsto_const_nhds.sub (tendsto_const_nhds.mul tendsto_inv_atTop_zero)).mul
          (tendsto_const_nhds.sub (tendsto_const_nhds.mul tendsto_inv_atTop_zero)))
        (by norm_num)
    simp only [mul_zero, sub_zero, mul_one, div_one] at hlim
    refine hlim.congr' ?_
    filter_upwards [eventually_gt_atTop (max (max |a| |b| + 1) 1)] with μ hμ
    have hmax1 : max |a| |b| + 1 < μ := (le_max_left _ _).trans_lt hμ
    have hμ_pos : 0 < μ := zero_lt_one.trans ((le_max_right _ _).trans_lt hμ)
    have hμa : 0 < μ - a := by linarith [le_abs_self a, le_max_left |a| |b|]
    have hμb : 0 < μ - b := by linarith [le_abs_self b, le_max_right |a| |b|]
    rw [Algebra.algebraMap_self, RingHom.id_apply,
      LinearPMap.resolvent_eq_of_isResolventAt
        (isResolventAt_smul_one_toPMap a (sub_ne_zero.mp hμa.ne')),
      LinearPMap.resolvent_eq_of_isResolventAt
        (isResolventAt_smul_one_toPMap b (sub_ne_zero.mp hμb.ne')),
      ← sub_smul, norm_smul, ContinuousLinearMap.one_def, ContinuousLinearMap.norm_id, mul_one,
      Real.norm_eq_abs]
    have hinv_diff : (μ - a)⁻¹ - (μ - b)⁻¹ = (a - b) / ((μ - a) * (μ - b)) := by
      have := hμa.ne'; have := hμb.ne'; field_simp; ring
    rw [hinv_diff, abs_div, abs_of_pos (mul_pos hμa hμb)]
    have h1a : 1 - a * μ⁻¹ ≠ 0 := fun h0 ↦ hμa.ne' <| by
      have := congrArg (· * μ) h0
      rw [sub_mul, one_mul, mul_assoc, inv_mul_cancel₀ hμ_pos.ne', mul_one, zero_mul] at this
      exact this
    have h1b : 1 - b * μ⁻¹ ≠ 0 := fun h0 ↦ hμb.ne' <| by
      have := congrArg (· * μ) h0
      rw [sub_mul, one_mul, mul_assoc, inv_mul_cancel₀ hμ_pos.ne', mul_one, zero_mul] at this
      exact this
    have := hμ_pos.ne'; have := hμa.ne'; have := hμb.ne'
    field_simp
  rw [LinearPMap.yosidaDistance_def]
  exact (continuous_coe_real_ereal.continuousAt.tendsto.comp htend_real).limsup_eq

/-- On any nontrivial real Banach space `X`, the generators of `ofBounded (a • 1)` and
`ofBounded (b • 1)` have exact Yosida distance `|a - b|`. -/
theorem yosidaDistance_ofBounded_smul_one {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] [Nontrivial X] (a b : ℝ) :
    LinearPMap.yosidaDistance
      (StronglyContinuousSemigroup.ofBounded (a • (1 : X →L[ℝ] X))).generator
      (StronglyContinuousSemigroup.ofBounded (b • (1 : X →L[ℝ] X))).generator =
        ((|a - b| : ℝ) : EReal) := by
  rw [StronglyContinuousSemigroup.ofBounded_generator,
    StronglyContinuousSemigroup.ofBounded_generator]
  exact yosidaDistance_smul_one_toPMap a b

/-- Active non-vacuity witness on `ℝ` for `LinearPMap.continuousCompResolvent` and
`LinearPMap.mem_continuousResolventSet_add_of_norm_continuousCompResolvent_lt_one`: perturbing the
generator of `StronglyContinuousSemigroup.id ℝ` by `1` keeps `2` in the continuous resolvent set. -/
theorem mem_resolventSet_id_generator_add_one :
    (2 : ℝ) ∈
      ((StronglyContinuousSemigroup.id ℝ).generator +
        ((1 : ℝ →L[ℝ] ℝ).toLinearMap.toPMap ⊤)).continuousResolventSet := by
  let A := (StronglyContinuousSemigroup.id ℝ).generator
  let C := (1 : ℝ →L[ℝ] ℝ).toLinearMap.toPMap ⊤
  have h2 : (2 : ℝ) ∈ A.continuousResolventSet :=
    (StronglyContinuousSemigroup.id ℝ).mem_continuousResolventSet_generator
      StronglyContinuousSemigroup.id_hasGrowthBound (by norm_num)
  have hR : A.resolvent 2 = (2⁻¹ : ℝ) • (1 : ℝ →L[ℝ] ℝ) :=
    resolvent_id_generator (by norm_num : (2 : ℝ) ≠ 0)
  have hAC : A.domain ≤ C.domain := le_top
  have hbound (x : ℝ) : ‖LinearPMap.compResolvent (V := C) hAC h2 x‖ ≤ (1 / 2) * ‖x‖ := by
    rw [LinearPMap.compResolvent_apply]
    change ‖(A.resolvent 2) x‖ ≤ (1 / 2) * ‖x‖
    rw [hR, smul_apply, one_apply_eq_self, norm_smul, Real.norm_eq_abs,
      abs_of_pos (by norm_num : (0 : ℝ) < 2⁻¹), one_div]
  have hc := A.continuous_compResolvent_of_bound C 2 h2 hAC hbound
  have hlt : ‖A.continuousCompResolvent C 2 h2 hAC hc‖ < 1 :=
    (A.norm_continuousCompResolvent_le C 2 h2 hAC hc (by norm_num) hbound).trans_lt (by norm_num)
  exact A.mem_continuousResolventSet_add_of_norm_continuousCompResolvent_lt_one h2 hAC hc hlt

/-- Infinite-Yosida-distance witness on `lp (fun _ : ℕ ↦ ℝ) 2`: the generator `0` of the identity
semigroup and the unbounded multiplication contraction generator `u_n ↦ -(n + 1) u_n` satisfy
`yosidaDistance = ⊤`. -/
theorem yosidaDistance_id_ofLpMultiplication_nat_eq_top :
    LinearPMap.yosidaDistance
      (StronglyContinuousSemigroup.id (lp (fun _ : ℕ ↦ ℝ) 2)).generator
      (ContractionSemigroup.ofLpMultiplication (p := 2) (by norm_num)
        (fun n : ℕ ↦ (n : ℝ≥0) + 1)).toStronglyContinuousSemigroup.generator = ⊤ := by
  let E := lp (fun _ : ℕ ↦ ℝ) 2
  let S₀ := StronglyContinuousSemigroup.id E
  let Sm := ContractionSemigroup.ofLpMultiplication (p := 2) (by norm_num)
    (fun n : ℕ ↦ (n : ℝ≥0) + 1)
  rw [EReal.eq_top_iff_forall_lt]
  intro M
  by_contra! hle
  have hlt : LinearPMap.yosidaDistance S₀.generator
      Sm.toStronglyContinuousSemigroup.generator < ((M + 1 : ℝ) : EReal) :=
    hle.trans_lt (EReal.coe_lt_coe_iff.mpr (lt_add_one M))
  obtain ⟨μ₀, hμ₀⟩ :=
    eventually_atTop.mp (LinearPMap.eventually_norm_resolvent_sub_le_of_yosidaDistance_lt hlt)
  let μ : ℝ := max μ₀ (max 1 (2 * |M + 1| + 2))
  have hμ1 : 1 ≤ μ := (le_max_left _ _).trans (le_max_right _ _)
  have hμM : 2 * |M + 1| + 2 ≤ μ := (le_max_right _ _).trans (le_max_right _ _)
  have hμ_pos : 0 < μ := zero_lt_one.trans_le hμ1
  have hbound := hμ₀ μ (le_max_left _ _)
  rw [Algebra.algebraMap_self, RingHom.id_apply] at hbound
  let n : ℕ := ⌈μ⌉₊
  have hn_ge : μ ≤ (n : ℝ) + 1 := by linarith [Nat.le_ceil μ]
  let e : E := lp.single 2 n (1 : ℝ)
  have he_norm : ‖e‖ = 1 := by
    dsimp only [e]
    rw [lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2), norm_one]
  have hRm_eval : (LinearPMap.resolvent Sm.toStronglyContinuousSemigroup.generator μ e) n =
      (μ + ((n : ℝ) + 1))⁻¹ := by
    rw [Sm.generator_resolvent_eq hμ_pos,
      ContractionSemigroup.ofLpMultiplication_resolvent_apply_apply (by norm_num) _ hμ_pos e n]
    simp [e]
  have hR0_eval : (LinearPMap.resolvent S₀.generator μ e) n = μ⁻¹ := by
    rw [resolvent_id_generator hμ_pos.ne', smul_apply, one_apply_eq_self, FunLike.coe_smul]
    simp [e, E]
  let D_op := LinearPMap.resolvent S₀.generator μ -
    LinearPMap.resolvent Sm.toStronglyContinuousSemigroup.generator μ
  have hcoord : μ⁻¹ - (μ + ((n : ℝ) + 1))⁻¹ ≤ ‖D_op‖ := by
    have h1 : ‖(D_op e) n‖ ≤ ‖D_op‖ := by
      calc ‖(D_op e) n‖ ≤ ‖D_op e‖ := lp.norm_apply_le_norm (by norm_num) (D_op e) n
        _ ≤ ‖D_op‖ * ‖e‖ := D_op.le_opNorm e
        _ = ‖D_op‖ := by rw [he_norm, mul_one]
    have hval : (D_op e) n = μ⁻¹ - (μ + ((n : ℝ) + 1))⁻¹ := by
      change (LinearPMap.resolvent S₀.generator μ e) n -
        (LinearPMap.resolvent Sm.toStronglyContinuousSemigroup.generator μ e) n = _
      rw [hR0_eval, hRm_eval]
    rwa [hval, Real.norm_of_nonneg (sub_nonneg.mpr (inv_anti₀ hμ_pos (by linarith)))] at h1
  have hlow : μ / 2 ≤ μ ^ 2 * ‖D_op‖ := by
    have hdiff_eq : μ ^ 2 * (μ⁻¹ - (μ + ((n : ℝ) + 1))⁻¹) =
        μ * (((n : ℝ) + 1) / (μ + ((n : ℝ) + 1))) := by
      have h1 : μ ≠ 0 := hμ_pos.ne'
      have h2 : μ + ((n : ℝ) + 1) ≠ 0 := by positivity
      field_simp; ring
    have hrat : (1 : ℝ) / 2 ≤ ((n : ℝ) + 1) / (μ + ((n : ℝ) + 1)) := by
      rw [div_le_div_iff₀ zero_lt_two (by positivity)]; linarith
    calc μ / 2 = μ * (1 / 2) := by ring
      _ ≤ μ * (((n : ℝ) + 1) / (μ + ((n : ℝ) + 1))) :=
          mul_le_mul_of_nonneg_left hrat hμ_pos.le
      _ = μ ^ 2 * (μ⁻¹ - (μ + ((n : ℝ) + 1))⁻¹) := hdiff_eq.symm
      _ ≤ μ ^ 2 * ‖D_op‖ := mul_le_mul_of_nonneg_left hcoord (sq_nonneg μ)
  linarith [le_abs_self (M + 1)]

end Witnesses

end TauCeti.Semigroups

end

end

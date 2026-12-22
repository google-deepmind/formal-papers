/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.ADMM.SgsDecomposition
public import PaperLib.Optimization.VariationalAnalysis.InfimalConvolution
public import PaperLib.Optimization.Conic.DualProjection

/-!
# Symmetric Two-Step Conic ADMM: Duality, Augmented Lagrangian, and Closed-Form Steps

This module establishes the foundational dual conic optimization theory and closed-form operator
updates for symmetric two-step ADMM (`sPADMM`, Sun–Toh–Yang 2015) solving
$\min_{y \in Y,\, S \in X} \{ \delta_K^*(-S) - \langle b, y \rangle : A^* y + S = c \}$
with `K : ProperCone ℝ X` and `A : X →L[ℝ] Y`:

1. **Support-conjugate, dual conic equality problem, augmented Lagrangian, and KKT theory**:
   `ProperCone.conicDualSupport` and its identification with `ι_{K°}(-S)` and `ι_{K*}(S)`,
   `ProperCone.conicDualEqFeasible`, `ProperCone.conicDualEqObj`,
   `ProperCone.conicAugLagSmooth`, `ProperCone.conicAugLag`, `ProperCone.IsConicAdmmKKT`,
   `ProperCone.IsConicAugLagSaddle`, equivalence with conic LP optimality, and augmented Lagrangian
   saddle-point equivalence `ProperCone.isConicAugLagSaddle_iff_isConicAdmmKKT`.
2. **Closed-form symmetric ADMM updates and subproblem optimality**:
   SPD characterization `ProperCone.isSPD_comp_adjoint_iff_surjective`, normal projection
   `ProperCone.rangeAdjointProj` onto `range A.adjoint`, closed-form updates
   `ProperCone.symAdmmStepY`, `ProperCone.symAdmmStepS`, `ProperCone.symAdmmStepX`,
   `ProperCone.symAdmmStep`, Moreau primal shadow `ProperCone.symAdmmShadowX`,
   iterate sequences `ProperCone.symAdmmIter`, `ProperCone.symAdmmYHatIter`,
   `ProperCone.symAdmmShadowXIter`, subproblem optimality characterizations, and fixed-point
   equivalence `ProperCone.symAdmmStep_eq_self_iff_isConicAdmmKKT`.

## Main declarations

* `ProperCone.conicDualSupport`, `ProperCone.conicDualEqFeasible`, `ProperCone.conicDualEqObj`,
  `ProperCone.conicAugLagSmooth`, `ProperCone.conicAugLag`, `ProperCone.IsConicAdmmKKT`,
  `ProperCone.IsConicAugLagSaddle`, `ProperCone.conicDualSupport_eq_charIndicator_polar`,
  `ProperCone.conicDualSupport_eq_charIndicator_innerDual`,
  `ProperCone.neg_mem_subdifferential_conicDualSupport_iff`,
  `ProperCone.isConicAdmmKKT_iff_optimal`, `ProperCone.isDualOptimal_iff_isMinOn_conicDualEqObj`,
  `ProperCone.isConicAugLagSaddle_iff_isConicAdmmKKT`.
* `ProperCone.rangeAdjointProj`, `ProperCone.symAdmmStepY`, `ProperCone.symAdmmStepS`,
  `ProperCone.symAdmmShadowX`, `ProperCone.symAdmmStepX`, `ProperCone.symAdmmStep`,
  `ProperCone.symAdmmIter`, `ProperCone.symAdmmYHatIter`, `ProperCone.symAdmmShadowXIter`,
  `ProperCone.isSPD_comp_adjoint_iff_surjective`, `ProperCone.isMinOn_conicAugLag_y_iff`,
  `ProperCone.isMinOn_conicAugLag_S_iff`, `ProperCone.symAdmmStep_eq_self_iff_isConicAdmmKKT`.

## References

* Heng Yang, Ling Liang, Luca Carlone, Kim-Chuan Toh, *An inexact projected gradient method with
  rounding and lifting by nonlinear programming for solving rank-one semidefinite relaxation of
  polynomial optimization*, arXiv:2105.14033 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter Set Topology
open scoped RealInnerProductSpace

namespace ProperCone

/-! ### 1. Support-conjugate, dual conic problem, augmented Lagrangian, and KKT theory -/

section DualSupportBasic

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

/-- Dual conic support-conjugate functional `S ↦ δ_K*(-S)`. -/
def conicDualSupport (K : ProperCone ℝ X) (S : X) : EReal :=
  TauCeti.fenchelConjugate (innerₗ X) (VariationalAnalysis.charIndicator (K : Set X)) (-S)

/-- Definitional formula for `ProperCone.conicDualSupport`. -/
theorem conicDualSupport_def (K : ProperCone ℝ X) (S : X) :
    K.conicDualSupport S =
      TauCeti.fenchelConjugate (innerₗ X)
        (VariationalAnalysis.charIndicator (K : Set X)) (-S) := rfl

/-- Evaluation formula for `ProperCone.conicDualSupport`. -/
theorem conicDualSupport_apply (K : ProperCone ℝ X) (S : X) :
    K.conicDualSupport S =
      ⨆ x : X, ((inner ℝ x (-S) : EReal) -
        VariationalAnalysis.charIndicator (K : Set X) x) := by
  rw [conicDualSupport_def, TauCeti.fenchelConjugate_apply]
  exact iSup_congr fun x ↦ by rw [innerₗ_apply_apply]

end DualSupportBasic

section DualSupportComplete

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]

/-- Identification `δ_K*(-S) = ι_{K°}(-S)`. -/
theorem conicDualSupport_eq_charIndicator_polar (K : ProperCone ℝ X) (S : X) :
    K.conicDualSupport S = VariationalAnalysis.charIndicator (K.polar : Set X) (-S) := by
  rw [conicDualSupport_def, TauCeti.fenchelConjugate_apply]
  by_cases hS : -S ∈ K.polar
  · rw [VariationalAnalysis.charIndicator_of_mem hS]
    refine le_antisymm (iSup_le fun x ↦ ?_) (le_iSup_of_le 0 ?_)
    · by_cases hx : x ∈ (K : Set X)
      · rw [VariationalAnalysis.charIndicator_of_mem hx, sub_zero, innerₗ_apply_apply]
        exact EReal.coe_nonpos.mpr (mem_polar_iff.mp hS x hx)
      · rw [VariationalAnalysis.charIndicator_of_notMem hx, EReal.sub_top]; exact bot_le
    · have h0 : (0 : X) ∈ (K : Set X) := K.zero_mem
      rw [VariationalAnalysis.charIndicator_of_mem h0, innerₗ_apply_apply, inner_zero_left,
        sub_zero, EReal.coe_zero]
  · rw [VariationalAnalysis.charIndicator_of_notMem hS, mem_polar_iff] at *; push Not at hS
    obtain ⟨x₀, hx₀, hpos⟩ := hS
    refine iSup_eq_top.mpr fun b hb ↦ ?_
    induction b with
    | bot =>
      have hx₀' : x₀ ∈ (K : Set X) := hx₀
      exact ⟨x₀, by
        rw [VariationalAnalysis.charIndicator_of_mem hx₀', sub_zero]
        exact EReal.bot_lt_coe _⟩
    | coe r =>
      let R : ℝ := max (r + 1) 1
      have hR : 0 < R := by positivity
      refine ⟨(R / inner ℝ x₀ (-S)) • x₀, ?_⟩
      rw [VariationalAnalysis.charIndicator_of_mem (K.smul_mem hx₀ (div_pos hR hpos).le),
        sub_zero, innerₗ_apply_apply, inner_smul_left, RCLike.conj_to_real,
        div_mul_cancel₀ R hpos.ne', EReal.coe_lt_coe_iff]
      exact (lt_add_one r).trans_le (le_max_left _ _)
    | top => exact False.elim (lt_irrefl (⊤ : EReal) hb)

/-- Identification `δ_K*(-S) = ι_{K*}(S)`. -/
@[simp, grind =]
theorem conicDualSupport_eq_charIndicator_innerDual (K : ProperCone ℝ X) (S : X) :
    K.conicDualSupport S =
      VariationalAnalysis.charIndicator (ProperCone.innerDual (K : Set X) : Set X) S := by
  rw [conicDualSupport_eq_charIndicator_polar]
  by_cases hS : S ∈ ProperCone.innerDual (K : Set X)
  · rw [VariationalAnalysis.charIndicator_of_mem (neg_mem_polar_iff_mem_innerDual.mpr hS),
      VariationalAnalysis.charIndicator_of_mem hS]
  · rw [VariationalAnalysis.charIndicator_of_notMem (mt neg_mem_polar_iff_mem_innerDual.mp hS),
      VariationalAnalysis.charIndicator_of_notMem hS]

/-- When `K` is self-dual, `δ_K*(-S) = ι_K(S)`. -/
theorem conicDualSupport_eq_charIndicator_self {K : ProperCone ℝ X} (hK : K.IsSelfDual) (S : X) :
    K.conicDualSupport S = VariationalAnalysis.charIndicator (K : Set X) S := by
  rw [conicDualSupport_eq_charIndicator_innerDual, hK.innerDual_eq]

/-- On `ProperCone.innerDual (K : Set X)`, `K.conicDualSupport S` vanishes. -/
theorem conicDualSupport_of_mem {K : ProperCone ℝ X} {S : X}
    (hS : S ∈ ProperCone.innerDual (K : Set X)) : K.conicDualSupport S = 0 := by
  rw [conicDualSupport_eq_charIndicator_innerDual, VariationalAnalysis.charIndicator_of_mem hS]

/-- Outside `ProperCone.innerDual (K : Set X)`, `K.conicDualSupport S = ⊤`. -/
theorem conicDualSupport_of_notMem {K : ProperCone ℝ X} {S : X}
    (hS : S ∉ ProperCone.innerDual (K : Set X)) : K.conicDualSupport S = ⊤ := by
  rw [conicDualSupport_eq_charIndicator_innerDual,
    VariationalAnalysis.charIndicator_of_notMem hS]

/-- `ProperCone.conicDualSupport` never takes the value `⊥`. -/
theorem conicDualSupport_ne_bot (K : ProperCone ℝ X) (S : X) : K.conicDualSupport S ≠ ⊥ := by
  rw [conicDualSupport_eq_charIndicator_innerDual]
  exact VariationalAnalysis.charIndicator_ne_bot _ S

private lemma conicDualSupport_eq_fun_innerDual (K : ProperCone ℝ X) :
    K.conicDualSupport =
      VariationalAnalysis.charIndicator (ProperCone.innerDual (K : Set X) : Set X) :=
  funext (conicDualSupport_eq_charIndicator_innerDual K)

/-- `ProperCone.conicDualSupport` is proper (`TauCeti.IsProper`). -/
theorem isProper_conicDualSupport (K : ProperCone ℝ X) : TauCeti.IsProper K.conicDualSupport := by
  rw [conicDualSupport_eq_fun_innerDual, TauCeti.isProper_iff]
  refine ⟨fun _ ↦ VariationalAnalysis.charIndicator_ne_bot _ _, 0, ?_⟩
  have h0 : (0 : X) ∈ (ProperCone.innerDual (K : Set X) : Set X) :=
    (ProperCone.innerDual (K : Set X)).zero_mem
  rw [VariationalAnalysis.charIndicator_of_mem h0]
  exact EReal.zero_ne_top

/-- `ProperCone.conicDualSupport` has a convex real epigraph. -/
theorem convex_epigraph_conicDualSupport (K : ProperCone ℝ X) :
    Convex ℝ {p : X × ℝ | K.conicDualSupport p.1 ≤ p.2} := by
  rw [conicDualSupport_eq_fun_innerDual]
  exact VariationalAnalysis.convex_epigraph_charIndicator_iff.mpr
    (ProperCone.innerDual (K : Set X)).convex

/-- `ProperCone.conicDualSupport` is lower semicontinuous. -/
theorem lowerSemicontinuous_conicDualSupport (K : ProperCone ℝ X) :
    LowerSemicontinuous K.conicDualSupport := by
  rw [conicDualSupport_eq_fun_innerDual]
  exact VariationalAnalysis.lowerSemicontinuous_charIndicator_iff.mpr
    (ProperCone.innerDual (K : Set X)).isClosed

/-- Subdifferential characterization: `-x ∈ ∂ (K.conicDualSupport)(S)` iff
`x ∈ K ∧ S ∈ K* ∧ ⟪x, S⟫ = 0`. -/
theorem neg_mem_subdifferential_conicDualSupport_iff {K : ProperCone ℝ X} {x S : X} :
    -x ∈ TauCeti.subdifferential (innerₗ X) K.conicDualSupport S ↔
      x ∈ K ∧ S ∈ ProperCone.innerDual (K : Set X) ∧ inner ℝ x S = 0 := by
  rw [conicDualSupport_eq_fun_innerDual]
  constructor
  · intro h
    have hS : S ∈ ProperCone.innerDual (K : Set X) := by
      by_contra hnot
      have htop := TauCeti.ne_top_of_mem_subdifferential (innerₗ X) h
      rw [VariationalAnalysis.charIndicator_of_notMem hnot] at htop; exact htop rfl
    have hle : ∀ S' ∈ ProperCone.innerDual (K : Set X), 0 ≤ inner ℝ x (S' - S) := fun S' hS' ↦ by
      have had := TauCeti.add_le_of_mem_subdifferential (innerₗ X) h S'
      rw [VariationalAnalysis.charIndicator_of_mem hS,
        VariationalAnalysis.charIndicator_of_mem hS', zero_add,
        innerₗ_apply_apply, inner_neg_right, real_inner_comm, EReal.coe_nonpos] at had; linarith
    have h0 := hle 0 (ProperCone.innerDual (K : Set X)).zero_mem
    have h2 := hle ((2 : ℝ) • S) ((ProperCone.innerDual (K : Set X)).smul_mem hS zero_le_two)
    rw [zero_sub, inner_neg_right] at h0; rw [two_smul, add_sub_cancel_right] at h2
    refine ⟨?_, hS, le_antisymm (by linarith) h2⟩
    rw [← K.innerDual_innerDual, mem_innerDual]; intro w hw
    have hw' := hle (S + w) ((ProperCone.innerDual (K : Set X)).add_mem hS hw)
    rwa [add_sub_cancel_left, real_inner_comm] at hw'
  · rintro ⟨hxK, hS, hcomp⟩; rw [TauCeti.mem_subdifferential_iff]
    refine ⟨VariationalAnalysis.charIndicator_ne_bot _ S,
      by rw [VariationalAnalysis.charIndicator_of_mem hS]; exact EReal.zero_ne_top, fun S' ↦ ?_⟩
    by_cases hS' : S' ∈ ProperCone.innerDual (K : Set X)
    · rw [VariationalAnalysis.charIndicator_of_mem hS,
        VariationalAnalysis.charIndicator_of_mem hS', zero_add,
        innerₗ_apply_apply, inner_neg_right, real_inner_comm, inner_sub_right, hcomp, sub_zero,
        EReal.coe_nonpos, neg_nonpos]; exact hS' hxK
    · rw [VariationalAnalysis.charIndicator_of_notMem hS']; exact le_top

end DualSupportComplete

section DualObjCompleteX

variable {X Y : Type*}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

/-- Dual conic equality-constrained objective `(y, S) ↦ δ_K*(-S) - ⟨b, y⟩` in `EReal`. -/
def conicDualEqObj (K : ProperCone ℝ X) (b : Y) (y : Y) (S : X) : EReal :=
  K.conicDualSupport S - ((inner ℝ b y : ℝ) : EReal)

/-- Definitional formula for `ProperCone.conicDualEqObj`. -/
theorem conicDualEqObj_def (K : ProperCone ℝ X) (b : Y) (y : Y) (S : X) :
    K.conicDualEqObj b y S = K.conicDualSupport S - ((inner ℝ b y : ℝ) : EReal) := rfl

end DualObjCompleteX

section DualObjCompleteX2

variable {X Y : Type*}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

/-- Unfolding formula for `ProperCone.conicDualEqObj`. -/
@[simp, grind =]
theorem conicDualEqObj_apply (K : ProperCone ℝ X) (b : Y) (y : Y) (S : X) :
    K.conicDualEqObj b y S =
      VariationalAnalysis.charIndicator (ProperCone.innerDual (K : Set X) : Set X) S -
        ((inner ℝ b y : ℝ) : EReal) := by
  rw [conicDualEqObj_def, conicDualSupport_eq_charIndicator_innerDual]

/-- On `ProperCone.innerDual (K : Set X)`, `conicDualEqObj` evaluates to `-⟨b, y⟩`. -/
theorem conicDualEqObj_eq_coe_of_mem {K : ProperCone ℝ X} (b : Y) (y : Y) {S : X}
    (hS : S ∈ ProperCone.innerDual (K : Set X)) :
    K.conicDualEqObj b y S = ((-inner ℝ b y : ℝ) : EReal) := by
  rw [conicDualEqObj_def, conicDualSupport_of_mem hS, zero_sub, EReal.coe_neg]

/-- Outside `ProperCone.innerDual (K : Set X)`, `conicDualEqObj` equals `⊤`. -/
theorem conicDualEqObj_eq_top_of_notMem {K : ProperCone ℝ X} (b : Y) (y : Y) {S : X}
    (hS : S ∉ ProperCone.innerDual (K : Set X)) : K.conicDualEqObj b y S = ⊤ := by
  rw [conicDualEqObj_def, conicDualSupport_of_notMem hS, EReal.top_sub_coe]

end DualObjCompleteX2

section DualSupportAndKKT

variable {X Y : Type*}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

/-- Dual conic equality feasible set `{(y, S) : Y × X | A* y + S = c}`. -/
def conicDualEqFeasible (A : X →L[ℝ] Y) (c : X) : Set (Y × X) :=
  {p : Y × X | A.adjoint p.1 + p.2 = c}

/-- Definitional formula for `ProperCone.conicDualEqFeasible`. -/
theorem conicDualEqFeasible_def (A : X →L[ℝ] Y) (c : X) :
    conicDualEqFeasible A c = {p : Y × X | A.adjoint p.1 + p.2 = c} := rfl

/-- Membership characterization for `ProperCone.conicDualEqFeasible`. -/
@[simp, grind =]
theorem mem_conicDualEqFeasible_iff {A : X →L[ℝ] Y} {c : X} {p : Y × X} :
    p ∈ conicDualEqFeasible A c ↔ A.adjoint p.1 + p.2 = c := Iff.rfl

/-- Smooth part of the `σ`-augmented Lagrangian:
`ℓ_σ(y, S; x) = -⟨b, y⟩ + ⟨x, A* y + S - c⟩ + (σ / 2) ‖A* y + S - c‖²`. -/
def conicAugLagSmooth (A : X →L[ℝ] Y) (b : Y) (c : X) (σ : ℝ) (y : Y) (S x : X) : ℝ :=
  -inner ℝ b y + inner ℝ x (A.adjoint y + S - c) + (σ / 2) * ‖A.adjoint y + S - c‖ ^ 2

/-- Definitional formula for `ProperCone.conicAugLagSmooth`. -/
theorem conicAugLagSmooth_def (A : X →L[ℝ] Y) (b : Y) (c : X) (σ : ℝ) (y : Y) (S x : X) :
    conicAugLagSmooth A b c σ y S x =
      -inner ℝ b y + inner ℝ x (A.adjoint y + S - c) + (σ / 2) * ‖A.adjoint y + S - c‖ ^ 2 := rfl

/-- Evaluation formula for `ProperCone.conicAugLagSmooth`. -/
@[simp, grind =]
theorem conicAugLagSmooth_apply (A : X →L[ℝ] Y) (b : Y) (c : X) (σ : ℝ) (y : Y) (S x : X) :
    conicAugLagSmooth A b c σ y S x =
      -inner ℝ b y + inner ℝ x (A.adjoint y + S - c) + (σ / 2) * ‖A.adjoint y + S - c‖ ^ 2 := rfl

/-- Extended-real `σ`-augmented Lagrangian `ℒ_σ(y, S; x) = δ_K*(-S) + ℓ_σ(y, S; x)`. -/
def conicAugLag (K : ProperCone ℝ X) (A : X →L[ℝ] Y) (b : Y) (c : X) (σ : ℝ)
    (y : Y) (S x : X) : EReal :=
  K.conicDualSupport S + (conicAugLagSmooth A b c σ y S x : EReal)

/-- Definitional formula for `ProperCone.conicAugLag`. -/
theorem conicAugLag_def (K : ProperCone ℝ X) (A : X →L[ℝ] Y) (b : Y) (c : X) (σ : ℝ)
    (y : Y) (S x : X) :
    K.conicAugLag A b c σ y S x =
      K.conicDualSupport S + (conicAugLagSmooth A b c σ y S x : EReal) := rfl

/-- Unfolding formula for `ProperCone.conicAugLag` via `ProperCone.innerDual`. -/
@[simp, grind =]
theorem conicAugLag_apply (K : ProperCone ℝ X) (A : X →L[ℝ] Y) (b : Y) (c : X) (σ : ℝ)
    (y : Y) (S x : X) :
    K.conicAugLag A b c σ y S x =
      VariationalAnalysis.charIndicator (ProperCone.innerDual (K : Set X) : Set X) S +
        (conicAugLagSmooth A b c σ y S x : EReal) := by
  rw [conicAugLag_def, conicDualSupport_eq_charIndicator_innerDual]

/-- On `ProperCone.innerDual (K : Set X)`, `K.conicAugLag` reduces to `conicAugLagSmooth`. -/
theorem conicAugLag_eq_coe_of_mem {K : ProperCone ℝ X} (A : X →L[ℝ] Y) (b : Y) (c : X) (σ : ℝ)
    (y : Y) {S : X} (hS : S ∈ ProperCone.innerDual (K : Set X)) (x : X) :
    K.conicAugLag A b c σ y S x = (conicAugLagSmooth A b c σ y S x : EReal) := by
  rw [conicAugLag_def, conicDualSupport_of_mem hS, zero_add]

/-- Outside `ProperCone.innerDual (K : Set X)`, `K.conicAugLag` equals `⊤`. -/
theorem conicAugLag_eq_top_of_notMem {K : ProperCone ℝ X} (A : X →L[ℝ] Y) (b : Y) (c : X) (σ : ℝ)
    (y : Y) {S : X} (hS : S ∉ ProperCone.innerDual (K : Set X)) (x : X) :
    K.conicAugLag A b c σ y S x = ⊤ := by
  rw [conicAugLag_def, conicDualSupport_of_notMem hS, EReal.top_add_coe]

/-- Conic KKT optimality predicate: `x ∈ K`, `A x = b`, `S ∈ K*`, `A* y + S = c`, `⟨x, S⟩ = 0`. -/
def IsConicAdmmKKT (K : ProperCone ℝ X) (A : X →L[ℝ] Y) (b : Y) (c : X)
    (x : X) (y : Y) (S : X) : Prop :=
  x ∈ K ∧ A x = b ∧ S ∈ ProperCone.innerDual (K : Set X) ∧ A.adjoint y + S = c ∧ inner ℝ x S = 0

/-- Definitional formula for `ProperCone.IsConicAdmmKKT`. -/
theorem isConicAdmmKKT_def (K : ProperCone ℝ X) (A : X →L[ℝ] Y) (b : Y) (c : X)
    (x : X) (y : Y) (S : X) :
    K.IsConicAdmmKKT A b c x y S =
      (x ∈ K ∧ A x = b ∧ S ∈ ProperCone.innerDual (K : Set X) ∧
        A.adjoint y + S = c ∧ inner ℝ x S = 0) := rfl

/-- Logical characterization of `ProperCone.IsConicAdmmKKT`. -/
@[simp, grind =]
theorem isConicAdmmKKT_iff {K : ProperCone ℝ X} {A : X →L[ℝ] Y} {b : Y} {c x : X}
    {y : Y} {S : X} :
    K.IsConicAdmmKKT A b c x y S ↔
      x ∈ K ∧ A x = b ∧ S ∈ ProperCone.innerDual (K : Set X) ∧
        A.adjoint y + S = c ∧ inner ℝ x S = 0 := Iff.rfl

/-- Equivalence between `ProperCone.IsConicAdmmKKT` and primal–dual conic LP optimality with
zero duality gap. -/
theorem isConicAdmmKKT_iff_optimal {K : ProperCone ℝ X} {A : X →L[ℝ] Y} {b : Y} {c x : X}
    {y : Y} {S : X} :
    K.IsConicAdmmKKT A b c x y S ↔
      A.adjoint y + S = c ∧ K.IsPrimalOptimal A b c x ∧ K.IsDualOptimal A b c y ∧
        K.primalOptVal A b c = K.dualOptVal A b c := by
  rw [isConicAdmmKKT_iff, isPrimalOptimal_and_isDualOptimal_and_eq_iff, mem_primalFeasible_iff,
    mem_dualFeasible_iff]
  constructor
  · rintro ⟨hxK, hAx, hS, hAd, hcomp⟩
    have hsub : c - A.adjoint y = S := sub_eq_iff_eq_add'.mpr hAd.symm
    exact ⟨hAd, ⟨hxK, hAx⟩, by rwa [hsub], by rwa [hsub]⟩
  · rintro ⟨hAd, ⟨hxK, hAx⟩, hdual, hcomp⟩
    have hsub : c - A.adjoint y = S := sub_eq_iff_eq_add'.mpr hAd.symm
    exact ⟨hxK, hAx, by rwa [← hsub], hAd, by rwa [← hsub]⟩

/-- Any KKT triple `(x, y, S)` yields a primal optimal solution `x`. -/
theorem IsConicAdmmKKT.primalOptimal {K : ProperCone ℝ X} {A : X →L[ℝ] Y} {b : Y} {c x : X}
    {y : Y} {S : X} (h : K.IsConicAdmmKKT A b c x y S) : K.IsPrimalOptimal A b c x :=
  (isConicAdmmKKT_iff_optimal.mp h).2.1

/-- Any KKT triple `(x, y, S)` yields a dual optimal solution `y`. -/
theorem IsConicAdmmKKT.dualOptimal {K : ProperCone ℝ X} {A : X →L[ℝ] Y} {b : Y} {c x : X}
    {y : Y} {S : X} (h : K.IsConicAdmmKKT A b c x y S) : K.IsDualOptimal A b c y :=
  (isConicAdmmKKT_iff_optimal.mp h).2.2.1

/-- Any KKT triple `(x, y, S)` yields zero conic LP duality gap. -/
theorem IsConicAdmmKKT.strong_duality {K : ProperCone ℝ X} {A : X →L[ℝ] Y} {b : Y} {c x : X}
    {y : Y} {S : X} (h : K.IsConicAdmmKKT A b c x y S) :
    K.primalOptVal A b c = K.dualOptVal A b c :=
  (isConicAdmmKKT_iff_optimal.mp h).2.2.2

/-- Weak duality for `K.conicDualEqObj`. -/
theorem neg_conicDualEqObj_le_of_feasible {K : ProperCone ℝ X} {A : X →L[ℝ] Y} {b : Y} {c : X}
    {x : X} (hx : x ∈ K.primalFeasible A b) {y : Y} {S : X}
    (hfeas : (y, S) ∈ conicDualEqFeasible A c) :
    -K.conicDualEqObj b y S ≤ (inner ℝ c x : EReal) := by
  by_cases hS : S ∈ ProperCone.innerDual (K : Set X)
  · rw [conicDualEqObj_eq_coe_of_mem b y hS, ← EReal.coe_neg, neg_neg, EReal.coe_le_coe_iff]
    exact weak_duality_of_mem hx
      (mem_dualFeasible_iff.mpr ((sub_eq_iff_eq_add'.mpr hfeas.symm) ▸ hS))
  · rw [conicDualEqObj_eq_top_of_notMem b y hS]; simp

/-- Dual optimality `K.IsDualOptimal A b c y` iff `c - A* y ∈ K*` and `(y, c - A* y)` minimizes
`K.conicDualEqObj b` over `conicDualEqFeasible A c`. -/
theorem isDualOptimal_iff_isMinOn_conicDualEqObj {K : ProperCone ℝ X} {A : X →L[ℝ] Y}
    {b : Y} {c : X} {y : Y} :
    K.IsDualOptimal A b c y ↔
      c - A.adjoint y ∈ ProperCone.innerDual (K : Set X) ∧
        ∀ y' : Y, ∀ S' : X, (y', S') ∈ conicDualEqFeasible A c →
          K.conicDualEqObj b y (c - A.adjoint y) ≤ K.conicDualEqObj b y' S' := by
  rw [isDualOptimal_iff, mem_dualFeasible_iff]
  constructor
  · rintro ⟨hyS, hmax⟩; refine ⟨hyS, fun y' S' hfeas' ↦ ?_⟩
    by_cases hS' : S' ∈ ProperCone.innerDual (K : Set X)
    · rw [conicDualEqObj_eq_coe_of_mem b y hyS, conicDualEqObj_eq_coe_of_mem b y' hS',
        EReal.coe_le_coe_iff, neg_le_neg_iff]
      exact hmax y' (mem_dualFeasible_iff.mpr ((sub_eq_iff_eq_add'.mpr hfeas'.symm) ▸ hS'))
    · rw [conicDualEqObj_eq_top_of_notMem b y' hS']; exact le_top
  · rintro ⟨hyS, hmin⟩; refine ⟨hyS, fun y' hy' ↦ ?_⟩
    have hle := hmin y' (c - A.adjoint y') (by simp)
    rwa [conicDualEqObj_eq_coe_of_mem b y hyS, conicDualEqObj_eq_coe_of_mem b y' hy',
      EReal.coe_le_coe_iff, neg_le_neg_iff] at hle

/-- Saddle-point condition for `ProperCone.conicAugLag`. -/
def IsConicAugLagSaddle (K : ProperCone ℝ X) (A : X →L[ℝ] Y) (b : Y) (c : X) (σ : ℝ)
    (x : X) (y : Y) (S : X) : Prop :=
  (∀ x' : X, K.conicAugLag A b c σ y S x' ≤ K.conicAugLag A b c σ y S x) ∧
    (∀ y' : Y, ∀ S' : X, K.conicAugLag A b c σ y S x ≤ K.conicAugLag A b c σ y' S' x)

/-- Definitional formula for `ProperCone.IsConicAugLagSaddle`. -/
theorem isConicAugLagSaddle_def (K : ProperCone ℝ X) (A : X →L[ℝ] Y) (b : Y) (c : X) (σ : ℝ)
    (x : X) (y : Y) (S : X) :
    K.IsConicAugLagSaddle A b c σ x y S =
      ((∀ x' : X, K.conicAugLag A b c σ y S x' ≤ K.conicAugLag A b c σ y S x) ∧
        (∀ y' : Y, ∀ S' : X, K.conicAugLag A b c σ y S x ≤ K.conicAugLag A b c σ y' S' x)) := rfl

/-- Logical characterization of `ProperCone.IsConicAugLagSaddle`. -/
@[simp, grind =]
theorem isConicAugLagSaddle_iff {K : ProperCone ℝ X} {A : X →L[ℝ] Y} {b : Y} {c : X} {σ : ℝ}
    {x : X} {y : Y} {S : X} :
    K.IsConicAugLagSaddle A b c σ x y S ↔
      (∀ x' : X, K.conicAugLag A b c σ y S x' ≤ K.conicAugLag A b c σ y S x) ∧
        (∀ y' : Y, ∀ S' : X, K.conicAugLag A b c σ y S x ≤ K.conicAugLag A b c σ y' S' x) :=
  Iff.rfl

private lemma nonneg_of_forall_pos_lt_one_mul_add_sq_nonneg {a b : ℝ}
    (h : ∀ t : ℝ, 0 < t → t < 1 → 0 ≤ t * a + t ^ 2 * b) : 0 ≤ a := by
  by_contra ha; push Not at ha
  have hb1 : 0 < |b| + 1 := by positivity
  let t : ℝ := min ((-a / 2) / (|b| + 1)) (1 / 2)
  have ht : 0 < t := lt_min (div_pos (by linarith) hb1) (by norm_num)
  have hdiv : 0 ≤ a + t * b := (mul_nonneg_iff_of_pos_left ht).mp
    (by linarith [h t ht ((min_le_right _ _).trans_lt (by norm_num))])
  have hle : t * b ≤ t * |b| := mul_le_mul_of_nonneg_left (le_abs_self b) ht.le
  have htb : t * (|b| + 1) ≤ -a / 2 := (mul_le_mul_of_nonneg_right (min_le_left _ _)
    hb1.le).trans_eq (div_mul_cancel₀ (-a / 2) hb1.ne')
  nlinarith [abs_nonneg b]

/-- **Augmented Lagrangian saddle-point equivalence**: for `0 ≤ σ`, `(x, y, S)` is a saddle point
of `K.conicAugLag A b c σ` iff `K.IsConicAdmmKKT A b c x y S`. -/
theorem isConicAugLagSaddle_iff_isConicAdmmKKT {K : ProperCone ℝ X} {A : X →L[ℝ] Y} {b : Y}
    {c : X} {σ : ℝ} (hσ : 0 ≤ σ) {x : X} {y : Y} {S : X} :
    K.IsConicAugLagSaddle A b c σ x y S ↔ K.IsConicAdmmKKT A b c x y S := by
  constructor
  · rintro ⟨hmax, hmin⟩
    have hS : S ∈ ProperCone.innerDual (K : Set X) := by
      by_contra hnot; have h0 := hmin 0 0
      rw [conicAugLag_eq_top_of_notMem A b c σ y hnot x,
        conicAugLag_eq_coe_of_mem A b c σ 0 (ProperCone.innerDual (K : Set X)).zero_mem x] at h0
      exact EReal.coe_ne_top _ (top_le_iff.mp h0)
    have hAd : A.adjoint y + S = c := by
      set r : X := A.adjoint y + S - c
      have hle := hmax (x + r)
      rw [conicAugLag_eq_coe_of_mem A b c σ y hS (x + r),
        conicAugLag_eq_coe_of_mem A b c σ y hS x, EReal.coe_le_coe_iff,
        conicAugLagSmooth_def, conicAugLagSmooth_def, inner_add_left] at hle
      have hr0 : inner ℝ r r ≤ 0 := by dsimp [r] at hle ⊢; linarith
      exact sub_eq_zero.mp (real_inner_self_nonpos.mp hr0)
    have hmin_diff : ∀ (y' : Y) (S' : X), S' ∈ ProperCone.innerDual (K : Set X) →
        0 ≤ -inner ℝ b (y' - y) + inner ℝ x (A.adjoint (y' - y) + (S' - S)) +
          (σ / 2) * ‖A.adjoint (y' - y) + (S' - S)‖ ^ 2 := fun y' S' hS' ↦ by
      have hle := hmin y' S'
      rw [conicAugLag_eq_coe_of_mem A b c σ y hS x, conicAugLag_eq_coe_of_mem A b c σ y' hS' x,
        EReal.coe_le_coe_iff, conicAugLagSmooth_def, conicAugLagSmooth_def, hAd, sub_self,
        inner_zero_right, norm_zero, zero_pow two_ne_zero, mul_zero, add_zero, add_zero] at hle
      have hsplit : A.adjoint y' + S' - c = A.adjoint (y' - y) + (S' - S) := by
        rw [map_sub, ← hAd]; abel
      have hby : -inner ℝ b y' - -inner ℝ b y = -inner ℝ b (y' - y) := by rw [inner_sub_right]; ring
      rw [hsplit] at hle; linarith
    have hAx : A x = b := by
      set w : Y := A x - b
      have hw0 : 0 ≤ -(‖w‖ ^ 2) := nonneg_of_forall_pos_lt_one_mul_add_sq_nonneg
          (b := (σ / 2) * ‖A.adjoint w‖ ^ 2) fun t ht _ ↦ by
        have hm := hmin_diff (y - t • w) S hS
        rw [sub_sub_cancel_left, sub_self, add_zero, inner_neg_right, map_neg, inner_neg_right,
          norm_neg, map_smul, norm_smul, Real.norm_of_nonneg ht.le, mul_pow, inner_smul_right,
          inner_smul_right, A.adjoint_inner_right] at hm
        have hlin : -(-(t * inner ℝ b w)) + -(t * inner ℝ (A x) w) = -(t * ‖w‖ ^ 2) := by
          rw [← real_inner_self_eq_norm_sq, inner_sub_left]; ring
        linarith
      exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm (by linarith)
        (sq_nonneg _))))
    have hcomp_ge : 0 ≤ inner ℝ x S := nonneg_of_forall_pos_lt_one_mul_add_sq_nonneg
        (b := (σ / 2) * ‖S‖ ^ 2) fun t ht _ ↦ by
      have hm := hmin_diff y ((1 + t) • S) ((ProperCone.innerDual (K : Set X)).smul_mem hS
        (by linarith))
      rw [sub_self, map_zero, zero_add, add_smul, one_smul, add_sub_cancel_left, inner_zero_right,
        neg_zero, zero_add, inner_smul_right, norm_smul, Real.norm_of_nonneg ht.le, mul_pow] at hm
      linarith
    have hcomp_le : 0 ≤ -inner ℝ x S := nonneg_of_forall_pos_lt_one_mul_add_sq_nonneg
        (b := (σ / 2) * ‖S‖ ^ 2) fun t ht _ ↦ by
      have hm := hmin_diff y ((1 - t) • S) ((ProperCone.innerDual (K : Set X)).smul_mem hS
        (by linarith))
      rw [sub_self, map_zero, zero_add, sub_smul, one_smul, sub_sub_cancel_left, inner_zero_right,
        neg_zero, zero_add, inner_neg_right, norm_neg, inner_smul_right, norm_smul,
        Real.norm_of_nonneg ht.le, mul_pow] at hm; linarith
    have hxK : x ∈ K := by
      rw [← K.innerDual_innerDual, mem_innerDual]; intro w hw; rw [real_inner_comm]
      exact nonneg_of_forall_pos_lt_one_mul_add_sq_nonneg (b := (σ / 2) * ‖w‖ ^ 2) fun t ht _ ↦ by
        have hm := hmin_diff y (S + t • w) ((ProperCone.innerDual (K : Set X)).add_mem hS
          ((ProperCone.innerDual (K : Set X)).smul_mem hw ht.le))
        rw [sub_self, map_zero, zero_add, add_sub_cancel_left, inner_zero_right, neg_zero,
          zero_add, inner_smul_right, norm_smul, Real.norm_of_nonneg ht.le, mul_pow] at hm; linarith
    exact ⟨hxK, hAx, hS, hAd, le_antisymm (by linarith) hcomp_ge⟩
  · rintro ⟨hxK, hAx, hS, hAd, hcomp⟩
    refine ⟨fun x' ↦ ?_, fun y' S' ↦ ?_⟩
    · rw [conicAugLag_eq_coe_of_mem A b c σ y hS x', conicAugLag_eq_coe_of_mem A b c σ y hS x,
        EReal.coe_le_coe_iff, conicAugLagSmooth_def, conicAugLagSmooth_def, hAd, sub_self,
        inner_zero_right, inner_zero_right]
    · by_cases hS' : S' ∈ ProperCone.innerDual (K : Set X)
      · rw [conicAugLag_eq_coe_of_mem A b c σ y hS x, conicAugLag_eq_coe_of_mem A b c σ y' hS' x,
          EReal.coe_le_coe_iff, conicAugLagSmooth_def, conicAugLagSmooth_def, hAd, sub_self,
          inner_zero_right, norm_zero, zero_pow two_ne_zero, mul_zero, add_zero, add_zero]
        have hsplit : A.adjoint y' + S' - c = A.adjoint (y' - y) + (S' - S) := by
          rw [map_sub, ← hAd]; abel
        have hip : inner ℝ x (A.adjoint y' + S' - c) = inner ℝ b (y' - y) + inner ℝ x S' := by
          rw [hsplit, inner_add_right, inner_sub_right, hcomp, sub_zero, A.adjoint_inner_right, hAx]
        have hsub : -inner ℝ b y' + inner ℝ b (y' - y) = -inner ℝ b y := by
          rw [inner_sub_right]; ring
        have h0 : 0 ≤ inner ℝ x S' := hS' hxK
        have h1 : 0 ≤ (σ / 2) * ‖A.adjoint y' + S' - c‖ ^ 2 := by positivity
        linarith
      · rw [conicAugLag_eq_top_of_notMem A b c σ y' hS' x]; exact le_top

end DualSupportAndKKT

/-! ### 2. Closed-form symmetric ADMM updates and subproblem optimality -/

section ConeSUpdate

variable {X Y : Type*}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

/-- Closed-form `S`-subproblem update. -/
def symAdmmStepS (K : ProperCone ℝ X) (A : X →L[ℝ] Y) (c : X) (σ : ℝ) (x : X) (yHat : Y) : X :=
  σ⁻¹ • (K.proj (x + σ • (A.adjoint yHat - c)) - (x + σ • (A.adjoint yHat - c)))

/-- Definitional formula for `ProperCone.symAdmmStepS`. -/
theorem symAdmmStepS_def (K : ProperCone ℝ X) (A : X →L[ℝ] Y) (c : X) (σ : ℝ)
    (x : X) (yHat : Y) :
    K.symAdmmStepS A c σ x yHat =
      σ⁻¹ • (K.proj (x + σ • (A.adjoint yHat - c)) - (x + σ • (A.adjoint yHat - c))) := rfl

/-- Evaluation formula for `ProperCone.symAdmmStepS`. -/
@[simp, grind =]
theorem symAdmmStepS_apply (K : ProperCone ℝ X) (A : X →L[ℝ] Y) (c : X) (σ : ℝ)
    (x : X) (yHat : Y) :
    K.symAdmmStepS A c σ x yHat =
      σ⁻¹ • (K.proj (x + σ • (A.adjoint yHat - c)) - (x + σ • (A.adjoint yHat - c))) := rfl

/-- Primal Moreau shadow `xHat = K.proj (x + σ • (A* yHat - c))`. -/
def symAdmmShadowX (K : ProperCone ℝ X) (A : X →L[ℝ] Y) (c : X) (σ : ℝ) (x : X) (yHat : Y) : X :=
  K.proj (x + σ • (A.adjoint yHat - c))

/-- Definitional formula for `ProperCone.symAdmmShadowX`. -/
theorem symAdmmShadowX_def (K : ProperCone ℝ X) (A : X →L[ℝ] Y) (c : X) (σ : ℝ)
    (x : X) (yHat : Y) :
    K.symAdmmShadowX A c σ x yHat = K.proj (x + σ • (A.adjoint yHat - c)) := rfl

/-- Evaluation formula for `ProperCone.symAdmmShadowX`. -/
@[simp, grind =]
theorem symAdmmShadowX_apply (K : ProperCone ℝ X) (A : X →L[ℝ] Y) (c : X) (σ : ℝ)
    (x : X) (yHat : Y) :
    K.symAdmmShadowX A c σ x yHat = K.proj (x + σ • (A.adjoint yHat - c)) := rfl

/-- `K.symAdmmShadowX A c σ x yHat` belongs to `K`. -/
theorem symAdmmShadowX_mem (K : ProperCone ℝ X) (A : X →L[ℝ] Y) (c : X) (σ : ℝ)
    (x : X) (yHat : Y) : K.symAdmmShadowX A c σ x yHat ∈ K := K.proj_mem _

/-- Moreau dual cone representation `S⁺ = σ⁻¹ • (K*).proj (-(x + σ • (A* yHat - c)))`. -/
theorem symAdmmStepS_eq_proj_innerDual (K : ProperCone ℝ X) (A : X →L[ℝ] Y) (c : X) (σ : ℝ)
    (x : X) (yHat : Y) :
    K.symAdmmStepS A c σ x yHat =
      σ⁻¹ • (ProperCone.innerDual (K : Set X)).proj (-(x + σ • (A.adjoint yHat - c))) := by
  set u := x + σ • (A.adjoint yHat - c)
  have h1 : K.proj u - u = -(K.polar.proj u) := by
    calc K.proj u - u = K.proj u - (K.proj u + K.polar.proj u) := by rw [K.add_polar_proj_eq_self]
      _ = -(K.polar.proj u) := by abel
  rw [symAdmmStepS_def, h1, K.polar_proj_eq_neg_innerDual_proj_neg u, neg_neg]

/-- For `0 ≤ σ`, `K.symAdmmStepS A c σ x yHat` lies in `ProperCone.innerDual (K : Set X)`. -/
theorem symAdmmStepS_mem_innerDual (K : ProperCone ℝ X) (A : X →L[ℝ] Y) (c : X) {σ : ℝ}
    (hσ : 0 ≤ σ) (x : X) (yHat : Y) :
    K.symAdmmStepS A c σ x yHat ∈ ProperCone.innerDual (K : Set X) := by
  rw [symAdmmStepS_eq_proj_innerDual]
  exact (ProperCone.innerDual (K : Set X)).smul_mem
    ((ProperCone.innerDual (K : Set X)).proj_mem _) (inv_nonneg.mpr hσ)

/-- Complementarity orthogonality between `K.symAdmmShadowX` and `K.symAdmmStepS`. -/
theorem inner_symAdmmShadowX_symAdmmStepS (K : ProperCone ℝ X) (A : X →L[ℝ] Y) (c : X) (σ : ℝ)
    (x : X) (yHat : Y) :
    inner ℝ (K.symAdmmShadowX A c σ x yHat) (K.symAdmmStepS A c σ x yHat) = 0 := by
  set u := x + σ • (A.adjoint yHat - c)
  have hsub : K.proj u - u = -(K.polar.proj u) := by
    calc K.proj u - u = K.proj u - (K.proj u + K.polar.proj u) := by rw [K.add_polar_proj_eq_self]
      _ = -(K.polar.proj u) := by abel
  rw [symAdmmShadowX_def, symAdmmStepS_def, hsub, smul_neg, inner_neg_right, inner_smul_right,
    K.inner_proj_polar_proj u, mul_zero, neg_zero]

/-- Multiplier recovery identity `xHat = x + σ • (A* yHat + S⁺ - c)` when `σ ≠ 0`. -/
theorem symAdmmShadowX_eq (K : ProperCone ℝ X) (A : X →L[ℝ] Y) (c : X) {σ : ℝ} (hσ : σ ≠ 0)
    (x : X) (yHat : Y) :
    K.symAdmmShadowX A c σ x yHat =
      x + σ • (A.adjoint yHat + K.symAdmmStepS A c σ x yHat - c) := by
  set u := x + σ • (A.adjoint yHat - c)
  have hsplit : A.adjoint yHat + K.symAdmmStepS A c σ x yHat - c =
      (A.adjoint yHat - c) + K.symAdmmStepS A c σ x yHat := by abel
  rw [hsplit, smul_add, symAdmmStepS_def, smul_inv_smul₀ hσ, ← add_assoc, symAdmmShadowX_def]
  change K.proj u = u + (K.proj u - u); abel

/-- Exact quadratic excess inequality for the `S`-subproblem of `K.conicAugLag`. -/
theorem conicAugLag_S_sub_le (K : ProperCone ℝ X) (A : X →L[ℝ] Y) (b : Y) (c : X) {σ : ℝ}
    (hσ : 0 < σ) (x : X) (yHat : Y) {S' : X} (hS' : S' ∈ ProperCone.innerDual (K : Set X)) :
    K.conicAugLag A b c σ yHat (K.symAdmmStepS A c σ x yHat) x +
        (((σ / 2) * ‖S' - K.symAdmmStepS A c σ x yHat‖ ^ 2 : ℝ) : EReal) ≤
      K.conicAugLag A b c σ yHat S' x := by
  set SNext := K.symAdmmStepS A c σ x yHat; set xHat := K.symAdmmShadowX A c σ x yHat
  have hSNext := K.symAdmmStepS_mem_innerDual A c hσ.le x yHat
  rw [conicAugLag_eq_coe_of_mem A b c σ yHat hSNext x,
    conicAugLag_eq_coe_of_mem A b c σ yHat hS' x, ← EReal.coe_add, EReal.coe_le_coe_iff]
  set r := A.adjoint yHat + SNext - c
  have hsplit : A.adjoint yHat + S' - c = r + (S' - SNext) := by dsimp [r]; abel
  have hdiff : conicAugLagSmooth A b c σ yHat S' x - conicAugLagSmooth A b c σ yHat SNext x =
      inner ℝ (x + σ • r) (S' - SNext) + (σ / 2) * ‖S' - SNext‖ ^ 2 := by
    rw [conicAugLagSmooth_def, conicAugLagSmooth_def, hsplit, inner_add_right, norm_add_sq_real,
      inner_add_left, inner_smul_left, RCLike.conj_to_real]; dsimp [r]; ring
  have hinner : inner ℝ xHat (S' - SNext) = inner ℝ xHat S' := by
    rw [inner_sub_right, K.inner_symAdmmShadowX_symAdmmStepS A c σ x yHat, sub_zero]
  have hnonneg : 0 ≤ inner ℝ xHat S' := hS' (K.symAdmmShadowX_mem A c σ x yHat)
  rw [(K.symAdmmShadowX_eq A c hσ.ne' x yHat).symm, hinner] at hdiff; linarith

/-- Global optimality characterization for the `S`-subproblem of `K.conicAugLag`. -/
theorem isMinOn_conicAugLag_S_iff (K : ProperCone ℝ X) (A : X →L[ℝ] Y) (b : Y) (c : X) {σ : ℝ}
    (hσ : 0 < σ) (x : X) (yHat : Y) (S : X) :
    IsMinOn (fun S' : X ↦ K.conicAugLag A b c σ yHat S' x) Set.univ S ↔
      S = K.symAdmmStepS A c σ x yHat := by
  set SNext := K.symAdmmStepS A c σ x yHat
  have hSNext := K.symAdmmStepS_mem_innerDual A c hσ.le x yHat
  constructor
  · intro hmin
    have hS : S ∈ ProperCone.innerDual (K : Set X) := by
      by_contra hnot
      have hle : K.conicAugLag A b c σ yHat S x ≤ K.conicAugLag A b c σ yHat SNext x :=
        hmin (Set.mem_univ SNext)
      rw [conicAugLag_eq_top_of_notMem A b c σ yHat hnot x,
        conicAugLag_eq_coe_of_mem A b c σ yHat hSNext x] at hle
      exact EReal.coe_ne_top _ (top_le_iff.mp hle)
    have hsum : K.conicAugLag A b c σ yHat SNext x +
        (((σ / 2) * ‖S - SNext‖ ^ 2 : ℝ) : EReal) ≤ K.conicAugLag A b c σ yHat SNext x :=
      (K.conicAugLag_S_sub_le A b c hσ x yHat hS).trans (hmin (Set.mem_univ SNext))
    rw [conicAugLag_eq_coe_of_mem A b c σ yHat hSNext x, ← EReal.coe_add,
      EReal.coe_le_coe_iff] at hsum
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm (by nlinarith)
      (sq_nonneg _))))
  · rintro rfl S' _
    by_cases hS' : S' ∈ ProperCone.innerDual (K : Set X)
    · have h0 : (0 : EReal) ≤ (((σ / 2) * ‖S' - SNext‖ ^ 2 : ℝ) : EReal) :=
        EReal.coe_nonneg.mpr (by positivity)
      have hle := add_le_add (le_refl (K.conicAugLag A b c σ yHat SNext x)) h0
      rw [add_zero] at hle; exact hle.trans (K.conicAugLag_S_sub_le A b c hσ x yHat hS')
    · change K.conicAugLag A b c σ yHat SNext x ≤ K.conicAugLag A b c σ yHat S' x
      rw [conicAugLag_eq_top_of_notMem A b c σ yHat hS' x]; exact le_top

/-- Multiplier update `x⁺ = x + (γ * σ) • (SNext + A* yNext - c)`. -/
def symAdmmStepX (A : X →L[ℝ] Y) (c : X) (σ γ : ℝ) (x : X) (yNext : Y) (SNext : X) : X :=
  x + (γ * σ) • (SNext + A.adjoint yNext - c)

/-- Definitional formula for `ProperCone.symAdmmStepX`. -/
theorem symAdmmStepX_def (A : X →L[ℝ] Y) (c : X) (σ γ : ℝ) (x : X) (yNext : Y) (SNext : X) :
    symAdmmStepX A c σ γ x yNext SNext = x + (γ * σ) • (SNext + A.adjoint yNext - c) := rfl

/-- Evaluation formula for `ProperCone.symAdmmStepX`. -/
@[simp, grind =]
theorem symAdmmStepX_apply (A : X →L[ℝ] Y) (c : X) (σ γ : ℝ) (x : X) (yNext : Y) (SNext : X) :
    symAdmmStepX A c σ γ x yNext SNext = x + (γ * σ) • (SNext + A.adjoint yNext - c) := rfl

end ConeSUpdate

section NormalOperator

variable {X Y : Type*}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]

/-- When `Y` is finite-dimensional, `A.comp A.adjoint : Y →L[ℝ] Y` is SPD iff `A` is surjective. -/
theorem isSPD_comp_adjoint_iff_surjective {A : X →L[ℝ] Y} :
    Optimization.IsSPD (A.comp A.adjoint) ↔ Function.Surjective A := by
  constructor
  · intro hSPD; rw [surjective_iff_injective_adjoint, injective_iff_map_eq_zero]
    intro y hy; exact hSPD.injective (by simp only [ContinuousLinearMap.comp_apply, hy, map_zero])
  · intro hsurj; refine ⟨?_, fun y hy ↦ ?_⟩
    · rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]; intro u v
      change inner ℝ (A (A.adjoint u)) v = inner ℝ u (A (A.adjoint v))
      rw [← A.adjoint_inner_right, A.adjoint_inner_left]
    · change 0 < inner ℝ y (A (A.adjoint y))
      rw [← A.adjoint_inner_left, real_inner_self_eq_norm_sq]
      exact sq_pos_of_pos (norm_pos_iff.mpr fun h0 ↦
        hy (surjective_iff_injective_adjoint.mp hsurj (h0.trans (map_zero A.adjoint).symm)))

/-- Orthogonal projection `P = A* (A A*)⁻¹ A : X →L[ℝ] X` onto `range A.adjoint`. -/
def rangeAdjointProj (A : X →L[ℝ] Y) : X →L[ℝ] X :=
  A.adjoint.comp ((Optimization.spdInv (A.comp A.adjoint)).comp A)

/-- Definitional formula for `ProperCone.rangeAdjointProj`. -/
theorem rangeAdjointProj_def (A : X →L[ℝ] Y) :
    rangeAdjointProj A = A.adjoint.comp ((Optimization.spdInv (A.comp A.adjoint)).comp A) := rfl

/-- Evaluation formula for `ProperCone.rangeAdjointProj`. -/
theorem rangeAdjointProj_apply (A : X →L[ℝ] Y) (x : X) :
    rangeAdjointProj A x = A.adjoint (Optimization.spdInv (A.comp A.adjoint) (A x)) := rfl

/-- `rangeAdjointProj A` is self-adjoint when `A` is surjective. -/
theorem isSelfAdjoint_rangeAdjointProj {A : X →L[ℝ] Y} (hsurj : Function.Surjective A) :
    IsSelfAdjoint (rangeAdjointProj A) := by
  have hInv := Optimization.isSPD_spdInv (isSPD_comp_adjoint_iff_surjective.mpr hsurj)
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]; intro u v
  change inner ℝ (rangeAdjointProj A u) v = inner ℝ u (rangeAdjointProj A v)
  rw [rangeAdjointProj_apply, rangeAdjointProj_apply, A.adjoint_inner_left, A.adjoint_inner_right]
  exact (hInv.inner_symm (A u) (A v)).symm

/-- Pointwise idempotence of `rangeAdjointProj A` when `A` is surjective. -/
theorem rangeAdjointProj_idem {A : X →L[ℝ] Y} (hsurj : Function.Surjective A) (x : X) :
    rangeAdjointProj A (rangeAdjointProj A x) = rangeAdjointProj A x := by
  have hSPD := isSPD_comp_adjoint_iff_surjective.mpr hsurj
  rw [rangeAdjointProj_apply, rangeAdjointProj_apply]
  change A.adjoint (Optimization.spdInv (A.comp A.adjoint)
      ((A.comp A.adjoint) (Optimization.spdInv (A.comp A.adjoint) (A x)))) =
    A.adjoint (Optimization.spdInv (A.comp A.adjoint) (A x))
  rw [Optimization.apply_spdInv hSPD]

/-- `rangeAdjointProj A` fixes `range A.adjoint` pointwise when `A` is surjective. -/
theorem rangeAdjointProj_adjoint {A : X →L[ℝ] Y} (hsurj : Function.Surjective A) (y : Y) :
    rangeAdjointProj A (A.adjoint y) = A.adjoint y := by
  have hSPD := isSPD_comp_adjoint_iff_surjective.mpr hsurj
  rw [rangeAdjointProj_apply]
  change A.adjoint (Optimization.spdInv (A.comp A.adjoint) ((A.comp A.adjoint) y)) = A.adjoint y
  rw [Optimization.spdInv_apply hSPD]

/-- `A` intertwines `rangeAdjointProj A` identically when `A` is surjective. -/
theorem comp_rangeAdjointProj {A : X →L[ℝ] Y} (hsurj : Function.Surjective A) (x : X) :
    A (rangeAdjointProj A x) = A x := by
  have hSPD := isSPD_comp_adjoint_iff_surjective.mpr hsurj
  rw [rangeAdjointProj_apply]
  change (A.comp A.adjoint) (Optimization.spdInv (A.comp A.adjoint) (A x)) = A x
  exact Optimization.apply_spdInv hSPD (A x)

/-- Orthogonality of `rangeAdjointProj A u` and `v - rangeAdjointProj A v`. -/
theorem inner_rangeAdjointProj_sub {A : X →L[ℝ] Y} (hsurj : Function.Surjective A) (u v : X) :
    inner ℝ (rangeAdjointProj A u) (v - rangeAdjointProj A v) = 0 := by
  have hsym := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
    (isSelfAdjoint_rangeAdjointProj hsurj)
  have h1 : inner ℝ (rangeAdjointProj A u) (v - rangeAdjointProj A v) =
      inner ℝ u (rangeAdjointProj A (v - rangeAdjointProj A v)) := hsym u _
  rw [h1, map_sub, rangeAdjointProj_idem hsurj, sub_self, inner_zero_right]

/-- Pythagorean decomposition `‖v‖² = ‖P v‖² + ‖v - P v‖²` for `P = rangeAdjointProj A`. -/
theorem norm_sq_eq_norm_rangeAdjointProj_sq_add {A : X →L[ℝ] Y}
    (hsurj : Function.Surjective A) (v : X) :
    ‖v‖ ^ 2 = ‖rangeAdjointProj A v‖ ^ 2 + ‖v - rangeAdjointProj A v‖ ^ 2 := by
  conv_lhs => rw [show v = rangeAdjointProj A v + (v - rangeAdjointProj A v) by abel]
  rw [norm_add_sq_real, inner_rangeAdjointProj_sub hsurj v v, mul_zero, add_zero]

/-- Nonexpansiveness `‖rangeAdjointProj A v‖ ≤ ‖v‖` when `A` is surjective. -/
theorem norm_rangeAdjointProj_le {A : X →L[ℝ] Y} (hsurj : Function.Surjective A) (v : X) :
    ‖rangeAdjointProj A v‖ ≤ ‖v‖ := by
  have hsq : ‖rangeAdjointProj A v‖ ^ 2 ≤ ‖v‖ ^ 2 := by
    linarith [norm_sq_eq_norm_rangeAdjointProj_sq_add hsurj v,
      sq_nonneg ‖v - rangeAdjointProj A v‖]
  nlinarith [norm_nonneg (rangeAdjointProj A v), norm_nonneg v]

/-- Complementary nonexpansiveness `‖v - rangeAdjointProj A v‖ ≤ ‖v‖` when `A` is surjective. -/
theorem norm_sub_rangeAdjointProj_le {A : X →L[ℝ] Y} (hsurj : Function.Surjective A) (v : X) :
    ‖v - rangeAdjointProj A v‖ ≤ ‖v‖ := by
  have hsq : ‖v - rangeAdjointProj A v‖ ^ 2 ≤ ‖v‖ ^ 2 := by
    linarith [norm_sq_eq_norm_rangeAdjointProj_sq_add hsurj v, sq_nonneg ‖rangeAdjointProj A v‖]
  nlinarith [norm_nonneg (v - rangeAdjointProj A v), norm_nonneg v]

end NormalOperator

section SymAdmmSteps

variable {X Y : Type*}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]

/-- Closed-form `y`-subproblem update `(A A*)⁻¹ (σ⁻¹ b - A (σ⁻¹ x + S - c))`. -/
def symAdmmStepY (A : X →L[ℝ] Y) (b : Y) (c : X) (σ : ℝ) (x S : X) : Y :=
  Optimization.spdInv (A.comp A.adjoint) (σ⁻¹ • b - A (σ⁻¹ • x + S - c))

/-- Definitional formula for `ProperCone.symAdmmStepY`. -/
theorem symAdmmStepY_def (A : X →L[ℝ] Y) (b : Y) (c : X) (σ : ℝ) (x S : X) :
    symAdmmStepY A b c σ x S =
      Optimization.spdInv (A.comp A.adjoint) (σ⁻¹ • b - A (σ⁻¹ • x + S - c)) := rfl

/-- Evaluation formula for `ProperCone.symAdmmStepY`. -/
theorem symAdmmStepY_apply (A : X →L[ℝ] Y) (b : Y) (c : X) (σ : ℝ) (x S : X) :
    symAdmmStepY A b c σ x S =
      Optimization.spdInv (A.comp A.adjoint) (σ⁻¹ • b - A (σ⁻¹ • x + S - c)) := rfl

/-- Normal equation identity for `ProperCone.symAdmmStepY`. -/
theorem symAdmmStepY_comp_adjoint {A : X →L[ℝ] Y} (hsurj : Function.Surjective A)
    (b : Y) (c : X) (σ : ℝ) (x S : X) :
    A (A.adjoint (symAdmmStepY A b c σ x S)) = σ⁻¹ • b - A (σ⁻¹ • x + S - c) := by
  have hSPD := isSPD_comp_adjoint_iff_surjective.mpr hsurj
  change (A.comp A.adjoint) (Optimization.spdInv (A.comp A.adjoint) _) = _
  exact Optimization.apply_spdInv hSPD _

/-- Primal feasibility of the unrelaxed shadow `x + σ (A* y⁺ + S - c)` for `y⁺ = symAdmmStepY`. -/
theorem apply_add_smul_symAdmmStepY {A : X →L[ℝ] Y} (hsurj : Function.Surjective A)
    (b : Y) (c : X) {σ : ℝ} (hσ : σ ≠ 0) (x S : X) :
    A (x + σ • (A.adjoint (symAdmmStepY A b c σ x S) + S - c)) = b := by
  rw [map_add, map_smul, map_sub, map_add, symAdmmStepY_comp_adjoint hsurj]
  have hlin : A (σ⁻¹ • x + S - c) = σ⁻¹ • A x + A S - A c := by rw [map_sub, map_add, map_smul]
  rw [hlin, show σ • (σ⁻¹ • b - (σ⁻¹ • A x + A S - A c) + A S - A c) =
    σ • (σ⁻¹ • b) - σ • (σ⁻¹ • A x) by simp only [smul_sub, smul_add]; abel,
    smul_inv_smul₀ hσ, smul_inv_smul₀ hσ]; abel

/-- Exact quadratic excess identity for the `y`-subproblem of `conicAugLagSmooth`. -/
theorem conicAugLagSmooth_y_sub_eq {A : X →L[ℝ] Y} (hsurj : Function.Surjective A)
    (b : Y) (c : X) {σ : ℝ} (hσ : σ ≠ 0) (x S : X) (y' : Y) :
    conicAugLagSmooth A b c σ y' S x -
        conicAugLagSmooth A b c σ (symAdmmStepY A b c σ x S) S x =
      (σ / 2) * ‖A.adjoint (y' - symAdmmStepY A b c σ x S)‖ ^ 2 := by
  set y₀ := symAdmmStepY A b c σ x S; set r := A.adjoint y₀ + S - c
  have hsplit : A.adjoint y' + S - c = r + A.adjoint (y' - y₀) := by rw [map_sub]; dsimp [r]; abel
  have hA := apply_add_smul_symAdmmStepY hsurj b c hσ x S
  have hpair : inner ℝ (x + σ • r) (A.adjoint (y' - y₀)) = inner ℝ b (y' - y₀) := by
    rw [A.adjoint_inner_right, hA]
  rw [conicAugLagSmooth_def, conicAugLagSmooth_def, hsplit, inner_add_right, norm_add_sq_real]
  rw [inner_add_left, inner_smul_left, RCLike.conj_to_real] at hpair
  have hby : -inner ℝ b y' - -inner ℝ b y₀ = -inner ℝ b (y' - y₀) := by rw [inner_sub_right]; ring
  linarith

/-- Global optimality characterization for the `y`-subproblem of `conicAugLagSmooth`. -/
theorem isMinOn_conicAugLagSmooth_y_iff {A : X →L[ℝ] Y} (hsurj : Function.Surjective A)
    (b : Y) (c : X) {σ : ℝ} (hσ : 0 < σ) (x S : X) (y : Y) :
    IsMinOn (fun y' : Y ↦ conicAugLagSmooth A b c σ y' S x) Set.univ y ↔
      y = symAdmmStepY A b c σ x S := by
  set y₀ := symAdmmStepY A b c σ x S
  constructor
  · intro hmin
    have hle : conicAugLagSmooth A b c σ y S x ≤ conicAugLagSmooth A b c σ y₀ S x :=
      hmin (Set.mem_univ y₀)
    have hex := conicAugLagSmooth_y_sub_eq hsurj b c hσ.ne' x S y
    have hsq : ‖A.adjoint (y - y₀)‖ ^ 2 ≤ 0 := by nlinarith
    have hzero : A.adjoint (y - y₀) = 0 :=
      norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _)))
    exact sub_eq_zero.mp (surjective_iff_injective_adjoint.mp hsurj
      (hzero.trans (map_zero A.adjoint).symm))
  · rintro rfl y' _
    have hex := conicAugLagSmooth_y_sub_eq hsurj b c hσ.ne' x S y'
    have hnn : 0 ≤ (σ / 2) * ‖A.adjoint (y' - y₀)‖ ^ 2 := by positivity
    change conicAugLagSmooth A b c σ y₀ S x ≤ conicAugLagSmooth A b c σ y' S x; linarith

/-- Global optimality characterization for the `y`-subproblem of `K.conicAugLag`. -/
theorem isMinOn_conicAugLag_y_iff {K : ProperCone ℝ X} {A : X →L[ℝ] Y}
    (hsurj : Function.Surjective A) (b : Y) (c : X) {σ : ℝ} (hσ : 0 < σ) (x : X)
    {S : X} (hS : S ∈ ProperCone.innerDual (K : Set X)) (y : Y) :
    IsMinOn (fun y' : Y ↦ K.conicAugLag A b c σ y' S x) Set.univ y ↔
      y = symAdmmStepY A b c σ x S := by
  have hiff : IsMinOn (fun y' : Y ↦ K.conicAugLag A b c σ y' S x) Set.univ y ↔
      IsMinOn (fun y' : Y ↦ conicAugLagSmooth A b c σ y' S x) Set.univ y :=
    ⟨fun h y' hy' ↦ by
      have h1 : K.conicAugLag A b c σ y S x ≤ K.conicAugLag A b c σ y' S x := h hy'
      rwa [conicAugLag_eq_coe_of_mem _ _ _ _ _ hS, conicAugLag_eq_coe_of_mem _ _ _ _ _ hS,
        EReal.coe_le_coe_iff] at h1,
     fun h y' hy' ↦ by
      change K.conicAugLag A b c σ y S x ≤ K.conicAugLag A b c σ y' S x
      rw [conicAugLag_eq_coe_of_mem _ _ _ _ _ hS, conicAugLag_eq_coe_of_mem _ _ _ _ _ hS,
        EReal.coe_le_coe_iff]; exact h hy'⟩
  exact hiff.trans (isMinOn_conicAugLagSmooth_y_iff hsurj b c hσ x S y)

/-- One full iteration step of symmetric two-step conic ADMM on `(x, y, S) : X × Y × X`. -/
def symAdmmStep (K : ProperCone ℝ X) (A : X →L[ℝ] Y) (b : Y) (c : X) (σ γ : ℝ)
    (s : X × Y × X) : X × Y × X :=
  let yHat := symAdmmStepY A b c σ s.1 s.2.2
  let SNext := K.symAdmmStepS A c σ s.1 yHat
  let yNext := symAdmmStepY A b c σ s.1 SNext
  (symAdmmStepX A c σ γ s.1 yNext SNext, yNext, SNext)

/-- Definitional formula for `ProperCone.symAdmmStep`. -/
theorem symAdmmStep_def (K : ProperCone ℝ X) (A : X →L[ℝ] Y) (b : Y) (c : X) (σ γ : ℝ)
    (s : X × Y × X) :
    K.symAdmmStep A b c σ γ s =
      let yHat := symAdmmStepY A b c σ s.1 s.2.2
      let SNext := K.symAdmmStepS A c σ s.1 yHat
      let yNext := symAdmmStepY A b c σ s.1 SNext
      (symAdmmStepX A c σ γ s.1 yNext SNext, yNext, SNext) := rfl

/-- Componentwise expansion of `ProperCone.symAdmmStep`. -/
theorem symAdmmStep_apply (K : ProperCone ℝ X) (A : X →L[ℝ] Y) (b : Y) (c : X) (σ γ : ℝ)
    (s : X × Y × X) :
    K.symAdmmStep A b c σ γ s =
      (symAdmmStepX A c σ γ s.1
          (symAdmmStepY A b c σ s.1 (K.symAdmmStepS A c σ s.1 (symAdmmStepY A b c σ s.1 s.2.2)))
          (K.symAdmmStepS A c σ s.1 (symAdmmStepY A b c σ s.1 s.2.2)),
        symAdmmStepY A b c σ s.1 (K.symAdmmStepS A c σ s.1 (symAdmmStepY A b c σ s.1 s.2.2)),
        K.symAdmmStepS A c σ s.1 (symAdmmStepY A b c σ s.1 s.2.2)) := rfl

/-- Sequence of symmetric two-step conic ADMM iterates starting from `s₀ : X × Y × X`. -/
def symAdmmIter (K : ProperCone ℝ X) (A : X →L[ℝ] Y) (b : Y) (c : X) (σ γ : ℝ)
    (s₀ : X × Y × X) (k : ℕ) : X × Y × X := (K.symAdmmStep A b c σ γ)^[k] s₀

/-- Definitional formula for `ProperCone.symAdmmIter`. -/
theorem symAdmmIter_def (K : ProperCone ℝ X) (A : X →L[ℝ] Y) (b : Y) (c : X) (σ γ : ℝ)
    (s₀ : X × Y × X) (k : ℕ) :
    K.symAdmmIter A b c σ γ s₀ k = (K.symAdmmStep A b c σ γ)^[k] s₀ := rfl

/-- Initial iterate `symAdmmIter ... 0 = s₀`. -/
@[simp, grind =]
theorem symAdmmIter_zero (K : ProperCone ℝ X) (A : X →L[ℝ] Y) (b : Y) (c : X) (σ γ : ℝ)
    (s₀ : X × Y × X) : K.symAdmmIter A b c σ γ s₀ 0 = s₀ := rfl

/-- Successor recurrence `symAdmmIter ... (k + 1) = symAdmmStep ... (symAdmmIter ... k)`. -/
theorem symAdmmIter_succ (K : ProperCone ℝ X) (A : X →L[ℝ] Y) (b : Y) (c : X) (σ γ : ℝ)
    (s₀ : X × Y × X) (k : ℕ) :
    K.symAdmmIter A b c σ γ s₀ (k + 1) =
      K.symAdmmStep A b c σ γ (K.symAdmmIter A b c σ γ s₀ k) :=
  Function.iterate_succ_apply' _ k s₀

/-- Intermediate `yHat^{k+1}` sequence produced in Step 1 of `symAdmmIter`. -/
def symAdmmYHatIter (K : ProperCone ℝ X) (A : X →L[ℝ] Y) (b : Y) (c : X) (σ γ : ℝ)
    (s₀ : X × Y × X) (k : ℕ) : Y :=
  symAdmmStepY A b c σ (K.symAdmmIter A b c σ γ s₀ k).1 (K.symAdmmIter A b c σ γ s₀ k).2.2

/-- Definitional formula for `ProperCone.symAdmmYHatIter`. -/
theorem symAdmmYHatIter_def (K : ProperCone ℝ X) (A : X →L[ℝ] Y) (b : Y) (c : X) (σ γ : ℝ)
    (s₀ : X × Y × X) (k : ℕ) :
    K.symAdmmYHatIter A b c σ γ s₀ k = symAdmmStepY A b c σ
      (K.symAdmmIter A b c σ γ s₀ k).1 (K.symAdmmIter A b c σ γ s₀ k).2.2 := rfl

/-- Evaluation formula for `ProperCone.symAdmmYHatIter`. -/
@[simp, grind =]
theorem symAdmmYHatIter_apply (K : ProperCone ℝ X) (A : X →L[ℝ] Y) (b : Y) (c : X) (σ γ : ℝ)
    (s₀ : X × Y × X) (k : ℕ) :
    K.symAdmmYHatIter A b c σ γ s₀ k = symAdmmStepY A b c σ
      (K.symAdmmIter A b c σ γ s₀ k).1 (K.symAdmmIter A b c σ γ s₀ k).2.2 := rfl

/-- Primal Moreau shadow sequence `xHat^{k+1}`. -/
def symAdmmShadowXIter (K : ProperCone ℝ X) (A : X →L[ℝ] Y) (b : Y) (c : X) (σ γ : ℝ)
    (s₀ : X × Y × X) (k : ℕ) : X :=
  K.symAdmmShadowX A c σ (K.symAdmmIter A b c σ γ s₀ k).1 (K.symAdmmYHatIter A b c σ γ s₀ k)

/-- Definitional formula for `ProperCone.symAdmmShadowXIter`. -/
theorem symAdmmShadowXIter_def (K : ProperCone ℝ X) (A : X →L[ℝ] Y) (b : Y) (c : X) (σ γ : ℝ)
    (s₀ : X × Y × X) (k : ℕ) :
    K.symAdmmShadowXIter A b c σ γ s₀ k = K.symAdmmShadowX A c σ
      (K.symAdmmIter A b c σ γ s₀ k).1 (K.symAdmmYHatIter A b c σ γ s₀ k) := rfl

/-- Evaluation formula for `ProperCone.symAdmmShadowXIter`. -/
@[simp, grind =]
theorem symAdmmShadowXIter_apply (K : ProperCone ℝ X) (A : X →L[ℝ] Y) (b : Y) (c : X) (σ γ : ℝ)
    (s₀ : X × Y × X) (k : ℕ) :
    K.symAdmmShadowXIter A b c σ γ s₀ k = K.symAdmmShadowX A c σ
      (K.symAdmmIter A b c σ γ s₀ k).1 (K.symAdmmYHatIter A b c σ γ s₀ k) := rfl

/-- **Fixed-point characterization**: `s` is a fixed point of `K.symAdmmStep A b c σ γ` iff
`K.IsConicAdmmKKT A b c s.1 s.2.1 s.2.2`. -/
theorem symAdmmStep_eq_self_iff_isConicAdmmKKT {K : ProperCone ℝ X} {A : X →L[ℝ] Y}
    (hsurj : Function.Surjective A) (b : Y) (c : X) {σ γ : ℝ} (hσ : 0 < σ) (hγ : γ ≠ 0)
    (s : X × Y × X) :
    K.symAdmmStep A b c σ γ s = s ↔ K.IsConicAdmmKKT A b c s.1 s.2.1 s.2.2 := by
  rcases s with ⟨x, y, S⟩; dsimp only; constructor
  · intro hfix; rw [symAdmmStep_apply] at hfix
    have hS_eq : K.symAdmmStepS A c σ x (symAdmmStepY A b c σ x S) = S :=
      congrArg (fun p : X × Y × X ↦ p.2.2) hfix
    have hy_eq : symAdmmStepY A b c σ x (K.symAdmmStepS A c σ x (symAdmmStepY A b c σ x S)) = y :=
      congrArg (fun p : X × Y × X ↦ p.2.1) hfix
    have hx_eq : symAdmmStepX A c σ γ x
        (symAdmmStepY A b c σ x (K.symAdmmStepS A c σ x (symAdmmStepY A b c σ x S)))
        (K.symAdmmStepS A c σ x (symAdmmStepY A b c σ x S)) = x :=
      congrArg (fun p : X × Y × X ↦ p.1) hfix
    have hyHat_eq : symAdmmStepY A b c σ x S = y := by rw [hS_eq] at hy_eq; exact hy_eq
    have hS' : K.symAdmmStepS A c σ x y = S := by rw [← hyHat_eq, hS_eq]
    rw [hS_eq, hyHat_eq, symAdmmStepX_apply, add_eq_left, smul_eq_zero] at hx_eq
    have hres : S + A.adjoint y - c = 0 := hx_eq.resolve_left (mul_ne_zero hγ hσ.ne')
    have hAd : A.adjoint y + S = c := by rw [add_comm (A.adjoint y) S]; exact sub_eq_zero.mp hres
    have hxHat_eq : K.symAdmmShadowX A c σ x y = x := by
      rw [K.symAdmmShadowX_eq A c hσ.ne' x y, hS', add_comm (A.adjoint y) S, hres, smul_zero,
        add_zero]
    have hcomp : inner ℝ x S = 0 := by
      have h0 := K.inner_symAdmmShadowX_symAdmmStepS A c σ x y
      rwa [hxHat_eq, hS'] at h0
    have hAx : A x = b := by
      have hA0 := apply_add_smul_symAdmmStepY hsurj b c hσ.ne' x S
      rwa [hyHat_eq, add_comm (A.adjoint y) S, hres, smul_zero, add_zero] at hA0
    exact ⟨hxHat_eq ▸ K.symAdmmShadowX_mem A c σ x y, hAx,
      hS_eq ▸ K.symAdmmStepS_mem_innerDual A c hσ.le x _, hAd, hcomp⟩
  · rintro ⟨hxK, hAx, hS, hAd, hcomp⟩
    have hSPD := isSPD_comp_adjoint_iff_surjective.mpr hsurj
    have hyHat_eq : symAdmmStepY A b c σ x S = y := by
      rw [symAdmmStepY_def]
      have hrhs : σ⁻¹ • b - A (σ⁻¹ • x + S - c) = (A.comp A.adjoint) y := by
        have hSc : A.adjoint y = c - S := eq_sub_of_add_eq hAd
        change σ⁻¹ • b - A (σ⁻¹ • x + S - c) = A (A.adjoint y)
        rw [← hAx, hSc, map_sub, map_add, map_smul, map_sub]; abel
      rw [hrhs, Optimization.spdInv_apply hSPD]
    have hproj_eq : K.proj (x + σ • (A.adjoint y - c)) = x := by
      symm; rw [K.eq_proj_iff]
      have hdiff : x + σ • (A.adjoint y - c) - x = -(σ • S) := by
        have hcy : A.adjoint y - c = -S := by rw [← hAd]; abel
        rw [hcy, smul_neg]; abel
      refine ⟨hxK, ?_, ?_⟩
      · rw [hdiff, inner_neg_left, inner_smul_left, RCLike.conj_to_real, real_inner_comm, hcomp,
          mul_zero, neg_zero]
      · rw [hdiff, neg_mem_polar_iff_mem_innerDual]
        exact (ProperCone.innerDual (K : Set X)).smul_mem hS hσ.le
    have hSNext_eq : K.symAdmmStepS A c σ x (symAdmmStepY A b c σ x S) = S := by
      rw [hyHat_eq, symAdmmStepS_def, hproj_eq]
      have hcy : A.adjoint y - c = -S := by rw [← hAd]; abel
      rw [hcy, smul_neg, sub_add_cancel_left, neg_neg, inv_smul_smul₀ hσ.ne']
    rw [symAdmmStep_apply, hSNext_eq, hyHat_eq, symAdmmStepX_apply,
      add_comm S (A.adjoint y), hAd, sub_self, smul_zero, add_zero]

end SymAdmmSteps

end ProperCone

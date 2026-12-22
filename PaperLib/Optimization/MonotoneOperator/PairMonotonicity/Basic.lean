module

public import PaperLib.Optimization.MonotoneOperator.Yosida

import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Pair Monotonicity, Pair Lipschitz Continuity, and Pair Cocoercivity

This module develops generalized monotonicity and regularity notions for pairs of operators on
real inner product spaces:

1. **Set-valued and single-valued pair monotonicity**:
   `PaperLib.MonotoneOperator.IsSetPairMonotone`, `PaperLib.MonotoneOperator.IsPairMonotone`,
   `PaperLib.MonotoneOperator.IsSetPairStronglyMonotone`, and
   `PaperLib.MonotoneOperator.IsPairStronglyMonotone`, together with symmetry, scaling,
   identity-reduction bridges to `MonotoneOperator.IsSetMonotone`, `IsMonotoneOperator`,
   `MonotoneOperator.IsSetStronglyMonotone`, and `IsStronglyMonotoneOperator`, and zero-set
   uniqueness for sums `A + B` when one pair is monotone and the other is strongly monotone.
2. **Pair Lipschitz continuity and pair cocoercivity**:
   `PaperLib.MonotoneOperator.IsPairLipschitz` and `PaperLib.MonotoneOperator.IsPairCocoercive`,
   including symmetry, nonnegativity/Cauchy–Schwarz bounds, constant-value uniqueness on the
   zero set of `A + B`, and bridges to `LipschitzWith` and `IsCocoercive` when the auxiliary map
   is `id`.
3. **Nontrivial separation witnesses**: explicit linear operators on `EuclideanSpace ℝ (Fin 2)`
   witnessing `IsPairMonotone`, `IsPairStronglyMonotone`, and `IsSetPairMonotone` in settings
   where ordinary monotonicity fails.

## Main declarations

- `PaperLib.MonotoneOperator.IsSetPairMonotone`,
  `PaperLib.MonotoneOperator.isSetPairMonotone_def`,
  `PaperLib.MonotoneOperator.isSetPairMonotone_iff`
- `PaperLib.MonotoneOperator.IsPairMonotone`,
  `PaperLib.MonotoneOperator.isPairMonotone_def`,
  `PaperLib.MonotoneOperator.isPairMonotone_iff`
- `PaperLib.MonotoneOperator.IsSetPairStronglyMonotone`,
  `PaperLib.MonotoneOperator.isSetPairStronglyMonotone_def`,
  `PaperLib.MonotoneOperator.isSetPairStronglyMonotone_iff`
- `PaperLib.MonotoneOperator.IsPairStronglyMonotone`,
  `PaperLib.MonotoneOperator.isPairStronglyMonotone_def`,
  `PaperLib.MonotoneOperator.isPairStronglyMonotone_iff`
- `PaperLib.MonotoneOperator.IsPairLipschitz`,
  `PaperLib.MonotoneOperator.isPairLipschitz_def`,
  `PaperLib.MonotoneOperator.isPairLipschitz_iff`
- `PaperLib.MonotoneOperator.IsPairCocoercive`,
  `PaperLib.MonotoneOperator.isPairCocoercive_def`,
  `PaperLib.MonotoneOperator.isPairCocoercive_iff`
- `PaperLib.MonotoneOperator.isSetPairMonotone_id_iff`,
  `PaperLib.MonotoneOperator.isPairMonotone_id_iff`,
  `PaperLib.MonotoneOperator.isPairStronglyMonotone_id_iff`,
  `PaperLib.MonotoneOperator.isPairCocoercive_id_iff`,
  `PaperLib.MonotoneOperator.isPairLipschitz_id_iff`,
  `PaperLib.MonotoneOperator.IsPairStronglyMonotone.le_mul_of_nontrivial`,
  `PaperLib.MonotoneOperator.IsPairCocoercive.le_of_isPairLipschitz`,
  `PaperLib.MonotoneOperator.subsingleton_zeroSet_of_isPairStronglyMonotone`,
  `PaperLib.MonotoneOperator.subsingleton_zeroSet_of_isSetPairStronglyMonotone`,
  `PaperLib.MonotoneOperator.eq_of_mem_zeroSet_of_isPairCocoercive`,
  `PaperLib.MonotoneOperator.eq_apply_of_mem_zeroSet_of_isPairCocoercive_symm`
- `PaperLib.MonotoneOperator.exists_isPairStronglyMonotone_not_isMonotoneOperator`,
  `PaperLib.MonotoneOperator.exists_isSetPairMonotone_not_isSetMonotone`

## References

* Ba Khiet Le, Zakaria Mazgouri, Michel Théra, *Splitting Algorithms Using Pairs Monotonicity to
  Solve the Sum of Two Non-monotone Operators Problem*, arXiv:2609.27974 (2026) (source licensed
  under CC BY 4.0).
-/

open _root_.MonotoneOperator
open scoped InnerProductSpace

public section

namespace PaperLib.MonotoneOperator

section PairMonotoneDefs

variable {α H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- A pair of set-valued operators `(F₁, F₂)` with common domain `α` and values in a real inner
product space `H` is *monotone* if `0 ≤ ⟪x₁ - y₁, x₂ - y₂⟫_ℝ` whenever `x₁ ∈ F₁ x`, `y₁ ∈ F₁ y`,
`x₂ ∈ F₂ x`, and `y₂ ∈ F₂ y`. -/
@[expose] def IsSetPairMonotone (F₁ F₂ : α → Set H) : Prop :=
  ∀ ⦃x y : α⦄ ⦃x₁ y₁ x₂ y₂ : H⦄,
    x₁ ∈ F₁ x → y₁ ∈ F₁ y → x₂ ∈ F₂ x → y₂ ∈ F₂ y → 0 ≤ ⟪x₁ - y₁, x₂ - y₂⟫_ℝ

/-- Definitional unfolding of `PaperLib.MonotoneOperator.IsSetPairMonotone`. -/
theorem isSetPairMonotone_def (F₁ F₂ : α → Set H) :
    IsSetPairMonotone F₁ F₂ =
      (∀ ⦃x y : α⦄ ⦃x₁ y₁ x₂ y₂ : H⦄,
        x₁ ∈ F₁ x → y₁ ∈ F₁ y → x₂ ∈ F₂ x → y₂ ∈ F₂ y → 0 ≤ ⟪x₁ - y₁, x₂ - y₂⟫_ℝ) := rfl

/-- Characterization of `PaperLib.MonotoneOperator.IsSetPairMonotone`. -/
@[grind =]
theorem isSetPairMonotone_iff {F₁ F₂ : α → Set H} :
    IsSetPairMonotone F₁ F₂ ↔
      ∀ ⦃x y : α⦄ ⦃x₁ y₁ x₂ y₂ : H⦄,
        x₁ ∈ F₁ x → y₁ ∈ F₁ y → x₂ ∈ F₂ x → y₂ ∈ F₂ y → 0 ≤ ⟪x₁ - y₁, x₂ - y₂⟫_ℝ := Iff.rfl

/-- A pair of single-valued operators `(F₁, F₂)` with common domain `α` and values in a real inner
product space `H` is *monotone* if `0 ≤ ⟪F₁ x - F₁ y, F₂ x - F₂ y⟫_ℝ` for all `x, y : α`. -/
@[expose] def IsPairMonotone (F₁ F₂ : α → H) : Prop :=
  ∀ x y : α, 0 ≤ ⟪F₁ x - F₁ y, F₂ x - F₂ y⟫_ℝ

/-- Definitional unfolding of `PaperLib.MonotoneOperator.IsPairMonotone`. -/
theorem isPairMonotone_def (F₁ F₂ : α → H) :
    IsPairMonotone F₁ F₂ = (∀ x y : α, 0 ≤ ⟪F₁ x - F₁ y, F₂ x - F₂ y⟫_ℝ) := rfl

/-- Characterization of `PaperLib.MonotoneOperator.IsPairMonotone`. -/
@[grind =]
theorem isPairMonotone_iff {F₁ F₂ : α → H} :
    IsPairMonotone F₁ F₂ ↔ ∀ x y : α, 0 ≤ ⟪F₁ x - F₁ y, F₂ x - F₂ y⟫_ℝ := Iff.rfl

/-- A pair of set-valued operators `(F₁, F₂)` on a real inner product space `H` is
*`α`-strongly monotone* if `α * ‖x - y‖ ^ 2 ≤ ⟪x₁ - y₁, x₂ - y₂⟫_ℝ` whenever `x₁ ∈ F₁ x`,
`y₁ ∈ F₁ y`, `x₂ ∈ F₂ x`, and `y₂ ∈ F₂ y`. -/
@[expose] def IsSetPairStronglyMonotone (α : ℝ) (F₁ F₂ : H → Set H) : Prop :=
  ∀ ⦃x y x₁ y₁ x₂ y₂ : H⦄,
    x₁ ∈ F₁ x → y₁ ∈ F₁ y → x₂ ∈ F₂ x → y₂ ∈ F₂ y → α * ‖x - y‖ ^ 2 ≤ ⟪x₁ - y₁, x₂ - y₂⟫_ℝ

/-- Definitional unfolding of `PaperLib.MonotoneOperator.IsSetPairStronglyMonotone`. -/
theorem isSetPairStronglyMonotone_def (α : ℝ) (F₁ F₂ : H → Set H) :
    IsSetPairStronglyMonotone α F₁ F₂ =
      (∀ ⦃x y x₁ y₁ x₂ y₂ : H⦄,
        x₁ ∈ F₁ x → y₁ ∈ F₁ y → x₂ ∈ F₂ x → y₂ ∈ F₂ y →
          α * ‖x - y‖ ^ 2 ≤ ⟪x₁ - y₁, x₂ - y₂⟫_ℝ) := rfl

/-- Characterization of `PaperLib.MonotoneOperator.IsSetPairStronglyMonotone`. -/
@[grind =]
theorem isSetPairStronglyMonotone_iff {α : ℝ} {F₁ F₂ : H → Set H} :
    IsSetPairStronglyMonotone α F₁ F₂ ↔
      ∀ ⦃x y x₁ y₁ x₂ y₂ : H⦄,
        x₁ ∈ F₁ x → y₁ ∈ F₁ y → x₂ ∈ F₂ x → y₂ ∈ F₂ y →
          α * ‖x - y‖ ^ 2 ≤ ⟪x₁ - y₁, x₂ - y₂⟫_ℝ := Iff.rfl

/-- A pair of single-valued operators `(F₁, F₂)` on a real inner product space `H` is
*`α`-strongly monotone* if `α * ‖x - y‖ ^ 2 ≤ ⟪F₁ x - F₁ y, F₂ x - F₂ y⟫_ℝ` for all `x, y : H`. -/
@[expose] def IsPairStronglyMonotone (α : ℝ) (F₁ F₂ : H → H) : Prop :=
  ∀ x y : H, α * ‖x - y‖ ^ 2 ≤ ⟪F₁ x - F₁ y, F₂ x - F₂ y⟫_ℝ

/-- Definitional unfolding of `PaperLib.MonotoneOperator.IsPairStronglyMonotone`. -/
theorem isPairStronglyMonotone_def (α : ℝ) (F₁ F₂ : H → H) :
    IsPairStronglyMonotone α F₁ F₂ =
      (∀ x y : H, α * ‖x - y‖ ^ 2 ≤ ⟪F₁ x - F₁ y, F₂ x - F₂ y⟫_ℝ) := rfl

/-- Characterization of `PaperLib.MonotoneOperator.IsPairStronglyMonotone`. -/
@[grind =]
theorem isPairStronglyMonotone_iff {α : ℝ} {F₁ F₂ : H → H} :
    IsPairStronglyMonotone α F₁ F₂ ↔
      ∀ x y : H, α * ‖x - y‖ ^ 2 ≤ ⟪F₁ x - F₁ y, F₂ x - F₂ y⟫_ℝ := Iff.rfl

/-- A pair of single-valued operators `(A, v)` on `α` into real normed additive commutative groups
is *`L`-Lipschitz continuous* if `‖A x - A y‖ ≤ L * ‖v x - v y‖` for all `x, y : α`. -/
@[expose]
def IsPairLipschitz {E₁ E₂ : Type*} [SeminormedAddCommGroup E₁] [SeminormedAddCommGroup E₂]
    (L : ℝ) (A : α → E₁) (v : α → E₂) : Prop :=
  ∀ x y : α, ‖A x - A y‖ ≤ L * ‖v x - v y‖

/-- Definitional unfolding of `PaperLib.MonotoneOperator.IsPairLipschitz`. -/
theorem isPairLipschitz_def {E₁ E₂ : Type*} [SeminormedAddCommGroup E₁]
    [SeminormedAddCommGroup E₂] (L : ℝ) (A : α → E₁) (v : α → E₂) :
    IsPairLipschitz L A v = (∀ x y : α, ‖A x - A y‖ ≤ L * ‖v x - v y‖) := rfl

/-- Characterization of `PaperLib.MonotoneOperator.IsPairLipschitz`. -/
@[grind =]
theorem isPairLipschitz_iff {E₁ E₂ : Type*} [SeminormedAddCommGroup E₁]
    [SeminormedAddCommGroup E₂] {L : ℝ} {A : α → E₁} {v : α → E₂} :
    IsPairLipschitz L A v ↔ ∀ x y : α, ‖A x - A y‖ ≤ L * ‖v x - v y‖ := Iff.rfl

/-- A pair of single-valued operators `(A, v)` from `α` into a real inner product space `H` is
*`c`-cocoercive* if `c * ‖A x - A y‖ ^ 2 ≤ ⟪A x - A y, v x - v y⟫_ℝ` for all `x, y : α`. -/
@[expose] def IsPairCocoercive (c : ℝ) (A v : α → H) : Prop :=
  ∀ x y : α, c * ‖A x - A y‖ ^ 2 ≤ ⟪A x - A y, v x - v y⟫_ℝ

/-- Definitional unfolding of `PaperLib.MonotoneOperator.IsPairCocoercive`. -/
theorem isPairCocoercive_def (c : ℝ) (A v : α → H) :
    IsPairCocoercive c A v = (∀ x y : α, c * ‖A x - A y‖ ^ 2 ≤ ⟪A x - A y, v x - v y⟫_ℝ) := rfl

/-- Characterization of `PaperLib.MonotoneOperator.IsPairCocoercive`. -/
@[grind =]
theorem isPairCocoercive_iff {c : ℝ} {A v : α → H} :
    IsPairCocoercive c A v ↔ ∀ x y : α, c * ‖A x - A y‖ ^ 2 ≤ ⟪A x - A y, v x - v y⟫_ℝ := Iff.rfl

end PairMonotoneDefs

section Bridges

section LipschitzBridge

/-- `(A, id)` is `L`-pair Lipschitz with `0 ≤ L` iff `A` is `L.toNNReal`-Lipschitz. -/
theorem isPairLipschitz_id_iff {H : Type*} [SeminormedAddCommGroup H] {L : ℝ} (hL : 0 ≤ L)
    {A : H → H} : IsPairLipschitz L A id ↔ LipschitzWith L.toNNReal A := by
  rw [isPairLipschitz_iff, lipschitzWith_iff_dist_le_mul]
  simp only [id_eq, Real.coe_toNNReal L hL, dist_eq_norm]

end LipschitzBridge

variable {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Lifting single-valued maps to `ofFun` preserves pair monotonicity. -/
theorem isSetPairMonotone_ofFun_iff {F₁ F₂ : ι → H} :
    IsSetPairMonotone (ofFun F₁) (ofFun F₂) ↔ IsPairMonotone F₁ F₂ := by
  simp only [isSetPairMonotone_iff, mem_ofFun_iff, isPairMonotone_iff]
  exact ⟨fun h x y ↦ h rfl rfl rfl rfl,
    fun h x y x₁ y₁ x₂ y₂ h₁ h₂ h₃ h₄ ↦ by subst h₁; subst h₂; subst h₃; subst h₄; exact h x y⟩

/-- `IsSetPairMonotone (ofFun A) B` unfolds to pointwise inner products against `B`. -/
theorem isSetPairMonotone_ofFun_left_iff {A : ι → H} {B : ι → Set H} :
    IsSetPairMonotone (ofFun A) B ↔
      ∀ ⦃x y : ι⦄ ⦃u v : H⦄, u ∈ B x → v ∈ B y → 0 ≤ ⟪A x - A y, u - v⟫_ℝ := by
  simp only [isSetPairMonotone_iff, mem_ofFun_iff]
  exact ⟨fun h x y u v hu hv ↦ h rfl rfl hu hv,
    fun h x y _ _ u v h₁ h₂ hu hv ↦ by subst h₁; subst h₂; exact h hu hv⟩

/-- `IsSetPairMonotone A (ofFun v)` unfolds to pointwise inner products against `v`. -/
theorem isSetPairMonotone_ofFun_right_iff {A : ι → Set H} {v : ι → H} :
    IsSetPairMonotone A (ofFun v) ↔
      ∀ ⦃x y : ι⦄ ⦃u w : H⦄, u ∈ A x → w ∈ A y → 0 ≤ ⟪u - w, v x - v y⟫_ℝ := by
  simp only [isSetPairMonotone_iff, mem_ofFun_iff]
  exact ⟨fun h x y u w hu hw ↦ h hu hw rfl rfl,
    fun h x y u w _ _ hu hw h₁ h₂ ↦ by subst h₁; subst h₂; exact h hu hw⟩

/-- `IsSetPairStronglyMonotone α (ofFun F₁) (ofFun F₂)` reduces to `IsPairStronglyMonotone`. -/
theorem isSetPairStronglyMonotone_ofFun_iff {α : ℝ} {F₁ F₂ : H → H} :
    IsSetPairStronglyMonotone α (ofFun F₁) (ofFun F₂) ↔ IsPairStronglyMonotone α F₁ F₂ := by
  simp only [isSetPairStronglyMonotone_iff, mem_ofFun_iff, isPairStronglyMonotone_iff]
  exact ⟨fun h x y ↦ h rfl rfl rfl rfl,
    fun h x y _ _ _ _ h₁ h₂ h₃ h₄ ↦ by subst h₁; subst h₂; subst h₃; subst h₄; exact h x y⟩

/-- `IsSetPairStronglyMonotone α A (ofFun v)` unfolds to inner products against `v`. -/
theorem isSetPairStronglyMonotone_ofFun_right_iff {α : ℝ} {A : H → Set H} {v : H → H} :
    IsSetPairStronglyMonotone α A (ofFun v) ↔
      ∀ ⦃x y u w : H⦄, u ∈ A x → w ∈ A y → α * ‖x - y‖ ^ 2 ≤ ⟪u - w, v x - v y⟫_ℝ := by
  simp only [isSetPairStronglyMonotone_iff, mem_ofFun_iff]
  exact ⟨fun h x y u w hu hw ↦ h hu hw rfl rfl,
    fun h x y u w _ _ hu hw h₁ h₂ ↦ by subst h₁; subst h₂; exact h hu hw⟩

/-- Symmetry of set-valued pair monotonicity. -/
theorem IsSetPairMonotone.symm {F₁ F₂ : ι → Set H} (h : IsSetPairMonotone F₁ F₂) :
    IsSetPairMonotone F₂ F₁ := fun _ _ _ _ _ _ hx₂ hy₂ hx₁ hy₁ ↦ by
  rw [real_inner_comm]
  exact h hx₁ hy₁ hx₂ hy₂

/-- Symmetry of single-valued pair monotonicity. -/
theorem IsPairMonotone.symm {F₁ F₂ : ι → H} (h : IsPairMonotone F₁ F₂) :
    IsPairMonotone F₂ F₁ := fun x y ↦ by
  rw [real_inner_comm]
  exact h x y

/-- Symmetry of set-valued pair strong monotonicity. -/
theorem IsSetPairStronglyMonotone.symm {α : ℝ} {F₁ F₂ : H → Set H}
    (h : IsSetPairStronglyMonotone α F₁ F₂) : IsSetPairStronglyMonotone α F₂ F₁ :=
  fun _ _ _ _ _ _ hx₂ hy₂ hx₁ hy₁ ↦ by
    rw [real_inner_comm]
    exact h hx₁ hy₁ hx₂ hy₂

/-- Symmetry of single-valued pair strong monotonicity. -/
theorem IsPairStronglyMonotone.symm {α : ℝ} {F₁ F₂ : H → H}
    (h : IsPairStronglyMonotone α F₁ F₂) : IsPairStronglyMonotone α F₂ F₁ := fun x y ↦ by
  rw [real_inner_comm]
  exact h x y

/-- `(A, id)` is set-valued pair monotone iff `A` is monotone. -/
theorem isSetPairMonotone_id_iff {A : H → Set H} :
    IsSetPairMonotone A (ofFun id) ↔ IsSetMonotone A := by
  rw [isSetPairMonotone_ofFun_right_iff, isSetMonotone_iff]
  refine ⟨fun h x y u v hu hv ↦ ?_, fun h x y u v hu hv ↦ ?_⟩ <;> rw [real_inner_comm]
  · exact h hu hv
  · exact h hu hv

/-- `(A, id)` is pair monotone iff `A` is a monotone operator. -/
theorem isPairMonotone_id_iff {A : H → H} :
    IsPairMonotone A id ↔ IsMonotoneOperator A :=
  Iff.rfl

/-- `(A, id)` is `α`-pair strongly monotone iff `A` is `α`-strongly monotone. -/
theorem isPairStronglyMonotone_id_iff {α : ℝ} {A : H → H} :
    IsPairStronglyMonotone α A id ↔ IsStronglyMonotoneOperator α A :=
  Iff.rfl

/-- `(A, id)` is `α`-pair cocoercive iff `A` is `α`-cocoercive. -/
theorem isPairCocoercive_id_iff {α : ℝ} {A : H → H} :
    IsPairCocoercive α A id ↔ IsCocoercive α A :=
  Iff.rfl

/-- Nonnegative scaling of the first operator preserves `IsSetPairMonotone`. -/
theorem IsSetPairMonotone.opSmul_left {F₁ F₂ : ι → Set H} (h : IsSetPairMonotone F₁ F₂)
    {c : ℝ} (hc : 0 ≤ c) : IsSetPairMonotone (opSmul c F₁) F₂ := by
  rintro x y _ _ x₂ y₂ ⟨u, hu, rfl⟩ ⟨v, hv, rfl⟩ hx₂ hy₂
  rw [← smul_sub, real_inner_smul_left]
  exact mul_nonneg hc (h hu hv hx₂ hy₂)

/-- Nonnegative scaling of the second operator preserves `IsSetPairMonotone`. -/
theorem IsSetPairMonotone.opSmul_right {F₁ F₂ : ι → Set H} (h : IsSetPairMonotone F₁ F₂)
    {c : ℝ} (hc : 0 ≤ c) : IsSetPairMonotone F₁ (opSmul c F₂) :=
  (h.symm.opSmul_left hc).symm

/-- Pointwise sum in the first slot preserves `IsSetPairMonotone`. -/
theorem IsSetPairMonotone.opAdd_left {F₁ G₁ F₂ : ι → Set H}
    (hF : IsSetPairMonotone F₁ F₂) (hG : IsSetPairMonotone G₁ F₂) :
    IsSetPairMonotone (opAdd F₁ G₁) F₂ := by
  rintro x y _ _ x₂ y₂ ⟨u₁, hu₁, v₁, hv₁, rfl⟩ ⟨u₂, hu₂, v₂, hv₂, rfl⟩ hx₂ hy₂
  rw [show (u₁ + v₁) - (u₂ + v₂) = (u₁ - u₂) + (v₁ - v₂) by abel, inner_add_left]
  exact add_nonneg (hF hu₁ hu₂ hx₂ hy₂) (hG hv₁ hv₂ hx₂ hy₂)

/-- Nonnegative scaling of the first operator scales the strong monotonicity modulus. -/
theorem IsSetPairStronglyMonotone.opSmul_left {α c : ℝ} {F₁ F₂ : H → Set H}
    (h : IsSetPairStronglyMonotone α F₁ F₂) (hc : 0 ≤ c) :
    IsSetPairStronglyMonotone (c * α) (opSmul c F₁) F₂ := by
  rintro x y _ _ x₂ y₂ ⟨u, hu, rfl⟩ ⟨v, hv, rfl⟩ hx₂ hy₂
  rw [← smul_sub, real_inner_smul_left, mul_assoc]
  exact mul_le_mul_of_nonneg_left (h hu hv hx₂ hy₂) hc

/-- Every `α`-strongly monotone set-valued pair with `0 ≤ α` is monotone. -/
theorem IsSetPairStronglyMonotone.isSetPairMonotone {α : ℝ} {F₁ F₂ : H → Set H}
    (h : IsSetPairStronglyMonotone α F₁ F₂) (hα : 0 ≤ α) : IsSetPairMonotone F₁ F₂ :=
  fun _ _ _ _ _ _ hx₁ hy₁ hx₂ hy₂ ↦ (mul_nonneg hα (sq_nonneg _)).trans (h hx₁ hy₁ hx₂ hy₂)

/-- Every `α`-strongly monotone pair with `0 ≤ α` is pair monotone. -/
theorem IsPairStronglyMonotone.isPairMonotone {α : ℝ} {F₁ F₂ : H → H}
    (h : IsPairStronglyMonotone α F₁ F₂) (hα : 0 ≤ α) : IsPairMonotone F₁ F₂ :=
  fun x y ↦ (mul_nonneg hα (sq_nonneg _)).trans (h x y)

/-- Every `c`-cocoercive pair with `0 ≤ c` is pair monotone. -/
theorem IsPairCocoercive.isPairMonotone {c : ℝ} {A v : ι → H}
    (h : IsPairCocoercive c A v) (hc : 0 ≤ c) : IsPairMonotone A v :=
  fun x y ↦ (mul_nonneg hc (sq_nonneg _)).trans (h x y)

/-- Every `c`-cocoercive pair `(A, v)` with `0 < c` is `c⁻¹`-pair Lipschitz. -/
theorem IsPairCocoercive.isPairLipschitz {c : ℝ} {A v : ι → H}
    (h : IsPairCocoercive c A v) (hc : 0 < c) : IsPairLipschitz c⁻¹ A v := by
  intro x y
  rcases eq_or_ne (A x) (A y) with heq | hne
  · rw [heq, sub_self, norm_zero]
    exact mul_nonneg (inv_nonneg.mpr hc.le) (norm_nonneg _)
  · have hpos : 0 < ‖A x - A y‖ := norm_sub_pos_iff.mpr hne
    have hcs : c * ‖A x - A y‖ ^ 2 ≤ ‖A x - A y‖ * ‖v x - v y‖ :=
      (h x y).trans (real_inner_le_norm (A x - A y) (v x - v y))
    have hmul : c * ‖A x - A y‖ ≤ ‖v x - v y‖ := le_of_mul_le_mul_right (by linarith) hpos
    exact (le_inv_mul_iff₀ hc).mpr hmul

/-- If `(A, v)` is `α`-strongly monotone, `A` is `L`-Lipschitz, and `v` is `L_v`-Lipschitz on `H`,
then `α ≤ L * L_v` whenever `H` is nontrivial. -/
theorem IsPairStronglyMonotone.le_mul_of_nontrivial [Nontrivial H] {α L L_v : ℝ}
    {A v : H → H} (hA_sm : IsPairStronglyMonotone α A v)
    (hA_lip : ∀ x y, ‖A x - A y‖ ≤ L * ‖x - y‖)
    (hv_lip : ∀ x y, ‖v x - v y‖ ≤ L_v * ‖x - y‖)
    (hL : 0 ≤ L) : α ≤ L * L_v := by
  obtain ⟨x, y, hxy⟩ := exists_pair_ne H
  have hnorm_pos : 0 < ‖x - y‖ := norm_sub_pos_iff.mpr hxy
  have h1 : α * ‖x - y‖ ^ 2 ≤ ‖A x - A y‖ * ‖v x - v y‖ :=
    (hA_sm x y).trans (real_inner_le_norm _ _)
  have h2 : ‖A x - A y‖ * ‖v x - v y‖ ≤ L * L_v * ‖x - y‖ ^ 2 := by
    calc ‖A x - A y‖ * ‖v x - v y‖
        ≤ (L * ‖x - y‖) * (L_v * ‖x - y‖) :=
          mul_le_mul (hA_lip x y) (hv_lip x y) (norm_nonneg _) (mul_nonneg hL (norm_nonneg _))
      _ = L * L_v * ‖x - y‖ ^ 2 := by ring
  exact le_of_mul_le_mul_right (h1.trans h2) (sq_pos_of_pos hnorm_pos)

/-- If `(v, A)` is `α`-cocoercive and `(A, v)` is `L`-Lipschitz, then `α ≤ L` whenever `v` is not
constant. -/
theorem IsPairCocoercive.le_of_isPairLipschitz {α L : ℝ} {A v : ι → H}
    (hco : IsPairCocoercive α v A) (hlip : IsPairLipschitz L A v)
    (hnc : ∃ x y : ι, v x ≠ v y) : α ≤ L := by
  obtain ⟨x, y, hxy⟩ := hnc
  have hpos : 0 < ‖v x - v y‖ := norm_sub_pos_iff.mpr hxy
  have h1 : α * ‖v x - v y‖ ^ 2 ≤ ‖v x - v y‖ * ‖A x - A y‖ :=
    (hco x y).trans (real_inner_le_norm _ _)
  have h2 : ‖v x - v y‖ * ‖A x - A y‖ ≤ L * ‖v x - v y‖ ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left (hlip x y) (norm_nonneg (v x - v y))
    nlinarith [sq_nonneg ‖v x - v y‖]
  exact le_of_mul_le_mul_right (h1.trans h2) (sq_pos_of_pos hpos)

omit [InnerProductSpace ℝ H] in
private lemma neg_apply_mem_of_mem_zeroSet {A : H → H} {B : H → Set H} {x : H}
    (hx : x ∈ zeroSet (opAdd (ofFun A) B)) : -A x ∈ B x := by
  simp only [mem_zeroSet_iff, mem_opAdd_iff, mem_ofFun_iff] at hx
  rcases hx with ⟨_, rfl, bx, hbx, hAx⟩
  exact (eq_neg_of_add_eq_zero_right hAx) ▸ hbx

private lemma inner_sub_nonpos_of_mem_zeroSet {A v : H → H} {B : H → Set H}
    (hB : IsSetPairMonotone B (ofFun v)) {x y : H}
    (hx : x ∈ zeroSet (opAdd (ofFun A) B)) (hy : y ∈ zeroSet (opAdd (ofFun A) B)) :
    ⟪A x - A y, v x - v y⟫_ℝ ≤ 0 := by
  have hBmono := isSetPairMonotone_ofFun_right_iff.mp hB
    (neg_apply_mem_of_mem_zeroSet hx) (neg_apply_mem_of_mem_zeroSet hy)
  rw [show (-A x) - (-A y) = -(A x - A y) by abel, inner_neg_left, neg_nonneg] at hBmono
  exact hBmono

/-- Uniqueness of zeros for `A + B`: if `(B, v)` is monotone and `(A, v)` is `α`-strongly monotone
(`α > 0`), then `zeroSet (opAdd (ofFun A) B)` is a subsingleton. -/
theorem subsingleton_zeroSet_of_isPairStronglyMonotone {α : ℝ} (hα : 0 < α)
    {A v : H → H} {B : H → Set H}
    (hA : IsPairStronglyMonotone α A v) (hB : IsSetPairMonotone B (ofFun v)) :
    (zeroSet (opAdd (ofFun A) B)).Subsingleton := by
  intro x hx y hy
  have hsq : α * ‖x - y‖ ^ 2 ≤ 0 := (hA x y).trans (inner_sub_nonpos_of_mem_zeroSet hB hx hy)
  have hzero : ‖x - y‖ ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right hsq hα
  exact sub_eq_zero.mp (norm_le_zero_iff.mp (by nlinarith [norm_nonneg (x - y)]))

/-- Uniqueness of zeros for `A + B`: if `(A, v)` is monotone and `(B, v)` is `α`-strongly monotone
(`α > 0`), then `zeroSet (opAdd (ofFun A) B)` is a subsingleton. -/
theorem subsingleton_zeroSet_of_isSetPairStronglyMonotone {α : ℝ} (hα : 0 < α)
    {A v : H → H} {B : H → Set H}
    (hA : IsPairMonotone A v) (hB : IsSetPairStronglyMonotone α B (ofFun v)) :
    (zeroSet (opAdd (ofFun A) B)).Subsingleton := by
  intro x hx y hy
  have hBsm : α * ‖x - y‖ ^ 2 ≤ ⟪(-A x) - (-A y), v x - v y⟫_ℝ :=
    isSetPairStronglyMonotone_ofFun_right_iff.mp hB
      (neg_apply_mem_of_mem_zeroSet hx) (neg_apply_mem_of_mem_zeroSet hy)
  rw [show (-A x) - (-A y) = -(A x - A y) by abel, inner_neg_left] at hBsm
  have hAmono : 0 ≤ ⟪A x - A y, v x - v y⟫_ℝ := hA x y
  have hzero : ‖x - y‖ ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right (by linarith) hα
  exact sub_eq_zero.mp (norm_le_zero_iff.mp (by nlinarith [norm_nonneg (x - y)]))

/-- Constancy of `A` on `zeroSet (opAdd (ofFun A) B)` when `(B, v)` is monotone and `(A, v)` is
`α`-cocoercive (`α > 0`). -/
theorem eq_of_mem_zeroSet_of_isPairCocoercive {α : ℝ} (hα : 0 < α)
    {A v : H → H} {B : H → Set H}
    (hA : IsPairCocoercive α A v) (hB : IsSetPairMonotone B (ofFun v))
    {x y : H} (hx : x ∈ zeroSet (opAdd (ofFun A) B)) (hy : y ∈ zeroSet (opAdd (ofFun A) B)) :
    A x = A y := by
  have hzero : ‖A x - A y‖ ^ 2 ≤ 0 :=
    nonpos_of_mul_nonpos_right ((hA x y).trans (inner_sub_nonpos_of_mem_zeroSet hB hx hy)) hα
  exact sub_eq_zero.mp (norm_le_zero_iff.mp (by nlinarith [norm_nonneg (A x - A y)]))

/-- Constancy of `v` on `zeroSet (opAdd (ofFun A) B)` when `(B, v)` is monotone and `(v, A)` is
`α`-cocoercive (`α > 0`). -/
theorem eq_apply_of_mem_zeroSet_of_isPairCocoercive_symm {α : ℝ} (hα : 0 < α)
    {A v : H → H} {B : H → Set H}
    (hA : IsPairCocoercive α v A) (hB : IsSetPairMonotone B (ofFun v))
    {x y : H} (hx : x ∈ zeroSet (opAdd (ofFun A) B)) (hy : y ∈ zeroSet (opAdd (ofFun A) B)) :
    v x = v y := by
  have hle : ⟪v x - v y, A x - A y⟫_ℝ ≤ 0 := by
    rw [real_inner_comm]
    exact inner_sub_nonpos_of_mem_zeroSet hB hx hy
  have hzero : ‖v x - v y‖ ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right ((hA x y).trans hle) hα
  exact sub_eq_zero.mp (norm_le_zero_iff.mp (by nlinarith [norm_nonneg (v x - v y)]))

end Bridges

section Witnesses

private noncomputable def witnessPairA :
    EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
  fun x ↦ WithLp.toLp 2 ![x 0 - 3 * x 1, 2 * x 1]

private noncomputable def witnessPairV :
    EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
  fun x ↦ WithLp.toLp 2 ![x 0, 3 * x 1]

private lemma witnessPairA_inner (x y : EuclideanSpace ℝ (Fin 2)) :
    ⟪witnessPairA x - witnessPairA y, witnessPairV x - witnessPairV y⟫_ℝ =
      (x 0 - y 0) ^ 2 - 3 * (x 0 - y 0) * (x 1 - y 1) + 6 * (x 1 - y 1) ^ 2 := by
  rw [PiLp.inner_apply]
  simp only [Fin.sum_univ_two, witnessPairA, witnessPairV, PiLp.sub_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, RCLike.inner_apply, conj_trivial]
  ring

private lemma witnessPair_norm_sq (x y : EuclideanSpace ℝ (Fin 2)) :
    ‖x - y‖ ^ 2 = (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp only [Fin.sum_univ_two, PiLp.sub_apply, Real.norm_eq_abs, sq_abs]

/-- On `EuclideanSpace ℝ (Fin 2)`, there exist operators `A` and `v` such that `(A, v)` is
`(1/2)`-strongly monotone while `A` is not monotone. -/
theorem exists_isPairStronglyMonotone_not_isMonotoneOperator :
    ∃ A v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2),
      IsPairStronglyMonotone (1 / 2 : ℝ) A v ∧ ¬ IsMonotoneOperator A := by
  refine ⟨witnessPairA, witnessPairV, ?_, ?_⟩
  · intro x y
    rw [witnessPairA_inner, witnessPair_norm_sq]
    nlinarith [sq_nonneg ((x 0 - y 0) - 3 * (x 1 - y 1)), sq_nonneg (x 1 - y 1)]
  · intro hmono
    let e : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![3, 2]
    have h0 := hmono e 0
    rw [PiLp.inner_apply] at h0
    simp only [Fin.sum_univ_two, witnessPairA, PiLp.sub_apply, sub_zero,
      PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      RCLike.inner_apply, conj_trivial, e] at h0
    norm_num at h0

/-- On `EuclideanSpace ℝ (Fin 2)`, there exist a set-valued operator `B` and a map `v` such that
`(B, v)` is pair monotone while `B` is not set-valued monotone. -/
theorem exists_isSetPairMonotone_not_isSetMonotone :
    ∃ (B : EuclideanSpace ℝ (Fin 2) → Set (EuclideanSpace ℝ (Fin 2)))
      (v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)),
      IsSetPairMonotone B (ofFun v) ∧ ¬ IsSetMonotone B := by
  let B : EuclideanSpace ℝ (Fin 2) → Set (EuclideanSpace ℝ (Fin 2)) :=
    fun x ↦ {WithLp.toLp 2 ![x 0, -x 1]}
  let v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun x ↦ WithLp.toLp 2 ![x 0, -x 1]
  refine ⟨B, v, ?_, ?_⟩
  · rw [isSetPairMonotone_ofFun_right_iff]
    rintro x y u w rfl rfl
    exact real_inner_self_nonneg
  · intro hmono
    let e₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
    have h0 : 0 ≤ ⟪e₁ - 0, WithLp.toLp 2 ![0, -1] - WithLp.toLp 2 ![0, 0]⟫_ℝ :=
      hmono (x := e₁) (y := 0) (u := WithLp.toLp 2 ![0, -1]) (v := WithLp.toLp 2 ![0, 0])
        (by simp [B, e₁]) (by simp [B])
    rw [PiLp.inner_apply] at h0
    simp only [Fin.sum_univ_two, PiLp.sub_apply, sub_zero, PiLp.toLp_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, RCLike.inner_apply, conj_trivial, e₁] at h0
    norm_num at h0

end Witnesses

end PaperLib.MonotoneOperator

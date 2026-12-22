/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.UnboundedOperator.Deficiency
public import PaperLib.Analysis.UnboundedOperator.Friedrichs
public import TauCeti.Analysis.InnerProductSpace.LinearPMap.Reducing
public import TauCeti.Analysis.InnerProductSpace.LinearPMap.Resolvent

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# Accretive, Sectorial, and Dissipative Unbounded Operators and Krein–von Neumann Extensions

This module develops Hilbert-space accretivity, sectoriality (with exact sectorial angle and
extremal accretivity), upper-half-plane dissipativity, quasi-self-adjoint extensions, paired
deficiency-index predicates, prime symmetric operators via reducing subspaces, and the
resolvent-order characterization of the Krein–von Neumann extension of a nonnegative symmetric
operator.

## Inner-product convention

Mathlib's inner product `⟪x, y⟫_𝕜` is conjugate-linear in the first argument `x` and linear in the
second argument `y`. Consequently, the quadratic form written `(T f, f)` in physics and operator
theory corresponds here to `⟪(x : H), T x⟫_𝕜`, with real part `RCLike.re ⟪(x : H), T x⟫_𝕜` and
imaginary part `RCLike.im ⟪(x : H), T x⟫_𝕜`.

## Main declarations

* `LinearPMap.IsAccretive`, `LinearPMap.isAccretive_def`, `LinearPMap.isAccretive_iff`,
  `LinearPMap.isAccretive_iff_isNonnegative`, `LinearPMap.IsAccretive.closure`,
  `LinearPMap.IsAccretive.add`, `LinearPMap.IsAccretive.of_le`: accretive partial linear maps.
* `LinearPMap.IsDissipativeIm`, `LinearPMap.isDissipativeIm_def`,
  `LinearPMap.isDissipativeIm_iff`, `LinearPMap.IsFormalAdjoint.isDissipativeIm`,
  `LinearPMap.IsDissipativeIm.of_le`: upper-half-plane dissipative operators
  (`0 ≤ (⟪x, T x⟫_ℂ).im`).
* `LinearPMap.IsSectorialWithAngle`, `LinearPMap.isSectorialWithAngle_def`,
  `LinearPMap.isSectorialWithAngle_iff`, `LinearPMap.IsSectorialWithAngle.angle_mem_Ioo`,
  `LinearPMap.IsSectorialWithAngle.isAccretive`, `LinearPMap.IsSectorialWithAngle.mono`,
  `LinearPMap.isSectorialWithAngle_iff_abs_im_le_tan_mul_re`,
  `LinearPMap.IsSectorialWithAngle.of_le`, `LinearPMap.IsSectorial`, `LinearPMap.isSectorial_def`,
  `LinearPMap.isSectorial_iff`, `LinearPMap.IsSectorial.isAccretive`,
  `LinearPMap.IsExtremalAccretive`, `LinearPMap.isExtremalAccretive_def`,
  `LinearPMap.isExtremalAccretive_iff`, `LinearPMap.IsAccretive.isSectorial_or_isExtremalAccretive`,
  `LinearPMap.HasExactSectorialAngle`, `LinearPMap.hasExactSectorialAngle_def`,
  `LinearPMap.hasExactSectorialAngle_iff`, `LinearPMap.HasExactSectorialAngle.unique`,
  `LinearPMap.hasExactSectorialAngle_iff_tan_eq_sSup`,
  `LinearPMap.HasExactSectorialAngle.iSup_abs_im_div_re_eq_tan`: sectoriality, extremal
  accretivity, and exact sectorial angle characterizations.
* `LinearPMap.IsQuasiSelfAdjointExtension`, `LinearPMap.isQuasiSelfAdjointExtension_def`,
  `LinearPMap.isQuasiSelfAdjointExtension_iff`,
  `LinearPMap.IsQuasiSelfAdjointExtension.dense_domain`,
  `LinearPMap.IsQuasiSelfAdjointExtension.le_adjoint_and_adjoint_le`: quasi-self-adjoint extensions.
* `LinearPMap.HasDeficiencyIndices`, `LinearPMap.hasDeficiencyIndices_def`,
  `LinearPMap.hasDeficiencyIndices_iff`, `LinearPMap.HasDeficiencyIndicesOneOne`,
  `LinearPMap.hasDeficiencyIndicesOneOne_iff_finrank`: paired deficiency-index predicates built on
  `LinearPMap.deficiencyIndexPlus` and `LinearPMap.deficiencyIndexMinus`.
* `LinearPMap.IsPrime`, `LinearPMap.isPrime_def`, `LinearPMap.isPrime_iff`: prime operators.
* `IsSelfAdjoint.neg_ofReal_mem_resolventSet_of_isNonnegative`,
  `IsSelfAdjoint.re_inner_neg_resolvent_nonneg`,
  `LinearPMap.IsKreinVonNeumannExtension`, `LinearPMap.isKreinVonNeumannExtension_def`,
  `LinearPMap.isKreinVonNeumannExtension_iff`, `LinearPMap.IsKreinVonNeumannExtension.unique`,
  `LinearPMap.re_inner_neg_resolvent_friedrichsExtension_le`,
  `LinearPMap.IsKreinVonNeumannExtension.eq_friedrichsExtension_iff_unique_nonnegative_extension`:
  negative real resolvents, Friedrichs minimality, and Krein–von Neumann characterization.
* `LinearPMap.hasExactSectorialAngle_one_add_I_smul_id`,
  `LinearPMap.isDissipativeIm_one_add_I_smul_id`,
  `LinearPMap.isExtremalAccretive_I_smul_id`, `LinearPMap.isDissipativeIm_I_smul_id`,
  `LinearPMap.not_isPrime_zero_complex`: concrete nontrivial witnesses on `ℂ`.

## References

* T. Kato, *Perturbation Theory for Linear Operators*, Springer (1995), Chapter V, Section 3.10.
* M. G. Krein, *The theory of self-adjoint extensions of semi-bounded Hermitian transformations
  and its applications*, Mat. Sb. (N.S.) 20(62) (1947), 431–495.
* Yu. M. Arlinskiĭ and E. R. Tsekanovskiĭ, *Quasi-selfadjoint contractive extensions of Hermitian
  contractions*, Teor. Funktsii Funktsional. Anal. i Prilozhen. 50 (1988), 9–16.
* K. Schmüdgen, *Unbounded Self-adjoint Operators on Hilbert Space*, Springer (2012), Chapters 3,
  10, and 13.
-/

public section

noncomputable section

open scoped InnerProductSpace LinearPMap

namespace LinearPMap

/-! ### Accretive, dissipative, sectorial, and extremal accretive operators -/

section AccretiveSectorial

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- A partial linear map `T` on an inner-product space over `𝕜` is *accretive* if
`0 ≤ RCLike.re ⟪(x : H), T x⟫_𝕜` for every `x ∈ T.domain` (using Mathlib's convention where
`⟪x, y⟫_𝕜` is conjugate-linear in `x` and linear in `y`, so `⟪x, T x⟫_𝕜` is `(T f, f)`). -/
def IsAccretive (T : H →ₗ.[𝕜] H) : Prop := ∀ x : T.domain, 0 ≤ RCLike.re ⟪(x : H), T x⟫_𝕜

theorem isAccretive_def (T : H →ₗ.[𝕜] H) :
    T.IsAccretive ↔ ∀ x : T.domain, 0 ≤ RCLike.re ⟪(x : H), T x⟫_𝕜 := Iff.rfl

@[simp, grind =] theorem isAccretive_iff (T : H →ₗ.[𝕜] H) :
    T.IsAccretive ↔ ∀ x : T.domain, 0 ≤ RCLike.re ⟪(x : H), T x⟫_𝕜 := Iff.rfl

/-- Accretivity coincides with `LinearPMap.IsNonnegative` (lower bound `0`). -/
theorem isAccretive_iff_isNonnegative (T : H →ₗ.[𝕜] H) : T.IsAccretive ↔ T.IsNonnegative :=
  (isNonnegative_iff T).symm

/-- Accretivity is preserved under taking the closure of an operator. -/
theorem IsAccretive.closure {T : H →ₗ.[𝕜] H} (hT : T.IsAccretive) : T.closure.IsAccretive :=
  (isAccretive_iff_isNonnegative _).mpr ((isAccretive_iff_isNonnegative T).mp hT).closure

/-- Sums of accretive partial linear maps are accretive. -/
theorem IsAccretive.add {T S : H →ₗ.[𝕜] H} (hT : T.IsAccretive) (hS : S.IsAccretive) :
    (T + S).IsAccretive :=
  (isAccretive_iff_isNonnegative _).mpr
    (((isAccretive_iff_isNonnegative T).mp hT).add ((isAccretive_iff_isNonnegative S).mp hS))

/-- Accretivity is inherited by restrictions to smaller partial linear maps. -/
theorem IsAccretive.of_le {T S : H →ₗ.[𝕜] H} (hS : S.IsAccretive) (hTS : T ≤ S) : T.IsAccretive :=
  (isAccretive_iff_isNonnegative T).mpr (((isAccretive_iff_isNonnegative S).mp hS).of_le hTS)

/-- A partial linear map `T` on a complex inner-product space is *dissipative* (in the
upper-half-plane operator-theoretic convention) if `0 ≤ (⟪(x : E), T x⟫_ℂ).im` for every
`x ∈ T.domain`. Here `⟪(x : E), T x⟫_ℂ` represents `(T f, f)` since Mathlib's inner product is
conjugate-linear in the first slot and linear in the second. -/
def IsDissipativeIm {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (T : E →ₗ.[ℂ] E) : Prop := ∀ x : T.domain, 0 ≤ (⟪(x : E), T x⟫_ℂ).im

theorem isDissipativeIm_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (T : E →ₗ.[ℂ] E) : T.IsDissipativeIm ↔ ∀ x : T.domain, 0 ≤ (⟪(x : E), T x⟫_ℂ).im := Iff.rfl

@[simp, grind =] theorem isDissipativeIm_iff {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (T : E →ₗ.[ℂ] E) :
    T.IsDissipativeIm ↔ ∀ x : T.domain, 0 ≤ (⟪(x : E), T x⟫_ℂ).im := Iff.rfl

/-- Every symmetric operator on a complex inner-product space has real quadratic form and is
therefore dissipative in the upper-half-plane sense. -/
theorem IsFormalAdjoint.isDissipativeIm {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] {T : E →ₗ.[ℂ] E} (hT : T.IsFormalAdjoint T) :
    T.IsDissipativeIm := fun x ↦ by
  have him : (⟪(x : E), T x⟫_ℂ).im = 0 := hT.im_inner_self_apply x
  rw [him]

/-- Upper-half-plane dissipativity is inherited by restrictions to smaller operators. -/
theorem IsDissipativeIm.of_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {T S : E →ₗ.[ℂ] E} (hS : S.IsDissipativeIm) (hTS : T ≤ S) :
    T.IsDissipativeIm := fun x ↦ by
  rw [hTS.2 (y := ⟨x, hTS.1 x.property⟩) rfl]; exact hS ⟨x, hTS.1 x.property⟩

/-- A partial linear map `T` is *sectorial with semi-angle* `β ∈ (0, π / 2)` if
`Real.cot β * |RCLike.im ⟪(x : H), T x⟫_𝕜| ≤ RCLike.re ⟪(x : H), T x⟫_𝕜` for every `x ∈ T.domain`
(using Mathlib's convention where `⟪(x : H), T x⟫_𝕜` is the quadratic form `(T f, f)`). -/
def IsSectorialWithAngle (T : H →ₗ.[𝕜] H) (β : ℝ) : Prop :=
  β ∈ Set.Ioo 0 (Real.pi / 2) ∧
    ∀ x : T.domain, Real.cot β * |RCLike.im ⟪(x : H), T x⟫_𝕜| ≤ RCLike.re ⟪(x : H), T x⟫_𝕜

theorem isSectorialWithAngle_def (T : H →ₗ.[𝕜] H) (β : ℝ) :
    T.IsSectorialWithAngle β ↔ β ∈ Set.Ioo 0 (Real.pi / 2) ∧
      ∀ x : T.domain, Real.cot β * |RCLike.im ⟪(x : H), T x⟫_𝕜| ≤ RCLike.re ⟪(x : H), T x⟫_𝕜 :=
  Iff.rfl

@[simp, grind =] theorem isSectorialWithAngle_iff (T : H →ₗ.[𝕜] H) (β : ℝ) :
    T.IsSectorialWithAngle β ↔ β ∈ Set.Ioo 0 (Real.pi / 2) ∧
      ∀ x : T.domain, Real.cot β * |RCLike.im ⟪(x : H), T x⟫_𝕜| ≤ RCLike.re ⟪(x : H), T x⟫_𝕜 :=
  Iff.rfl

private theorem cot_eq_inv_tan {β : ℝ} : Real.cot β = (Real.tan β)⁻¹ := by
  rw [Real.cot_eq_cos_div_sin, Real.tan_eq_sin_div_cos, inv_div]

/-- The semi-angle of a sectorial operator lies in `(0, π / 2)`. -/
theorem IsSectorialWithAngle.angle_mem_Ioo {T : H →ₗ.[𝕜] H} {β : ℝ}
    (hT : T.IsSectorialWithAngle β) : β ∈ Set.Ioo 0 (Real.pi / 2) := hT.1

/-- Every operator that is sectorial with semi-angle `β` is accretive. -/
theorem IsSectorialWithAngle.isAccretive {T : H →ₗ.[𝕜] H} {β : ℝ}
    (hT : T.IsSectorialWithAngle β) : T.IsAccretive := fun x ↦ by
  have hcot : 0 < Real.cot β := by
    rw [cot_eq_inv_tan]; exact inv_pos.mpr (Real.tan_pos_of_pos_of_lt_pi_div_two hT.1.1 hT.1.2)
  exact (mul_nonneg hcot.le (abs_nonneg _)).trans (hT.2 x)

/-- Sectoriality is monotone in the semi-angle: widening `β₁` to `β₂ < π / 2` preserves
sectoriality. -/
theorem IsSectorialWithAngle.mono {T : H →ₗ.[𝕜] H} {β₁ β₂ : ℝ}
    (h12 : β₁ ≤ β₂) (h2 : β₂ < Real.pi / 2) (hT : T.IsSectorialWithAngle β₁) :
    T.IsSectorialWithAngle β₂ := by
  have hβ₂ : β₂ ∈ Set.Ioo 0 (Real.pi / 2) := ⟨lt_of_lt_of_le hT.1.1 h12, h2⟩
  have hcot : Real.cot β₂ ≤ Real.cot β₁ := by
    rw [cot_eq_inv_tan, cot_eq_inv_tan]
    refine (inv_le_inv₀ (Real.tan_pos_of_pos_of_lt_pi_div_two hβ₂.1 hβ₂.2)
      (Real.tan_pos_of_pos_of_lt_pi_div_two hT.1.1 hT.1.2)).mpr ?_
    exact Real.strictMonoOn_tan.monotoneOn ⟨by linarith [hT.1.1, Real.pi_pos], hT.1.2⟩
      ⟨by linarith [hβ₂.1, Real.pi_pos], hβ₂.2⟩ h12
  exact ⟨hβ₂, fun x ↦ (mul_le_mul_of_nonneg_right hcot (abs_nonneg _)).trans (hT.2 x)⟩

/-- Equivalent tangent form of sectoriality: for `β ∈ (0, π / 2)`, `T` is sectorial with
semi-angle `β` if and only if `|Im ⟪x, T x⟫| ≤ tan β * Re ⟪x, T x⟫` for all `x ∈ T.domain`. -/
theorem isSectorialWithAngle_iff_abs_im_le_tan_mul_re (T : H →ₗ.[𝕜] H) (β : ℝ) :
    T.IsSectorialWithAngle β ↔
      β ∈ Set.Ioo 0 (Real.pi / 2) ∧
        ∀ x : T.domain, |RCLike.im ⟪(x : H), T x⟫_𝕜| ≤ Real.tan β * RCLike.re ⟪(x : H), T x⟫_𝕜 := by
  rw [isSectorialWithAngle_iff]
  refine and_congr_right fun hβ ↦ forall_congr' fun _ ↦ ?_
  rw [cot_eq_inv_tan, inv_mul_le_iff₀ (Real.tan_pos_of_pos_of_lt_pi_div_two hβ.1 hβ.2)]

/-- Sectoriality with semi-angle `β` is inherited by restrictions to smaller operators. -/
theorem IsSectorialWithAngle.of_le {T S : H →ₗ.[𝕜] H} {β : ℝ}
    (hS : S.IsSectorialWithAngle β) (hTS : T ≤ S) : T.IsSectorialWithAngle β :=
  ⟨hS.1, fun x ↦ by rw [hTS.2 (y := ⟨x, hTS.1 x.property⟩) rfl]; exact hS.2 ⟨x, hTS.1 x.property⟩⟩

/-- A partial linear map `T` is *sectorial* if it is sectorial with some semi-angle
`β ∈ (0, π / 2)`. -/
def IsSectorial (T : H →ₗ.[𝕜] H) : Prop := ∃ β : ℝ, T.IsSectorialWithAngle β

theorem isSectorial_def (T : H →ₗ.[𝕜] H) :
    T.IsSectorial ↔ ∃ β : ℝ, T.IsSectorialWithAngle β := Iff.rfl

@[simp, grind =] theorem isSectorial_iff (T : H →ₗ.[𝕜] H) :
    T.IsSectorial ↔ ∃ β : ℝ, T.IsSectorialWithAngle β := Iff.rfl

/-- Every sectorial operator is accretive. -/
theorem IsSectorial.isAccretive {T : H →ₗ.[𝕜] H} (hT : T.IsSectorial) : T.IsAccretive :=
  let ⟨_, hβ⟩ := hT; hβ.isAccretive

/-- An accretive partial linear map `T` is *extremal accretive* (non-sectorial accretive) if it is
accretive but not sectorial with any semi-angle `β ∈ (0, π / 2)`. -/
def IsExtremalAccretive (T : H →ₗ.[𝕜] H) : Prop := T.IsAccretive ∧ ¬ T.IsSectorial

theorem isExtremalAccretive_def (T : H →ₗ.[𝕜] H) :
    T.IsExtremalAccretive ↔ T.IsAccretive ∧ ¬ T.IsSectorial := Iff.rfl

@[simp, grind =] theorem isExtremalAccretive_iff (T : H →ₗ.[𝕜] H) :
    T.IsExtremalAccretive ↔ T.IsAccretive ∧ ¬ T.IsSectorial := Iff.rfl

/-- Dichotomy for accretive operators: every accretive operator is either sectorial or extremal
accretive. -/
theorem IsAccretive.isSectorial_or_isExtremalAccretive {T : H →ₗ.[𝕜] H} (hT : T.IsAccretive) :
    T.IsSectorial ∨ T.IsExtremalAccretive :=
  (em T.IsSectorial).imp_right fun hnot ↦ ⟨hT, hnot⟩

/-- A partial linear map `T` has *exact sectorial semi-angle* `β` if `T` is sectorial with
semi-angle `β` and `β` is the smallest such semi-angle in `(0, π / 2)`. -/
def HasExactSectorialAngle (T : H →ₗ.[𝕜] H) (β : ℝ) : Prop :=
  T.IsSectorialWithAngle β ∧ ∀ β' : ℝ, T.IsSectorialWithAngle β' → β ≤ β'

theorem hasExactSectorialAngle_def (T : H →ₗ.[𝕜] H) (β : ℝ) :
    T.HasExactSectorialAngle β ↔
      T.IsSectorialWithAngle β ∧ ∀ β' : ℝ, T.IsSectorialWithAngle β' → β ≤ β' := Iff.rfl

@[simp, grind =] theorem hasExactSectorialAngle_iff (T : H →ₗ.[𝕜] H) (β : ℝ) :
    T.HasExactSectorialAngle β ↔
      T.IsSectorialWithAngle β ∧ ∀ β' : ℝ, T.IsSectorialWithAngle β' → β ≤ β' := Iff.rfl

/-- The exact sectorial semi-angle of an operator is unique when it exists. -/
theorem HasExactSectorialAngle.unique {T : H →ₗ.[𝕜] H} {β₁ β₂ : ℝ}
    (h₁ : T.HasExactSectorialAngle β₁) (h₂ : T.HasExactSectorialAngle β₂) : β₁ = β₂ :=
  le_antisymm (h₁.2 β₂ h₂.1) (h₂.2 β₁ h₁.1)

/-- For a sectorial operator with semi-angle `β`, vanishing of `Re ⟪x, T x⟫` forces `Im ⟪x, T x⟫`
to vanish as well. -/
theorem IsSectorialWithAngle.im_eq_zero_of_re_eq_zero {T : H →ₗ.[𝕜] H} {β : ℝ}
    (hT : T.IsSectorialWithAngle β) {x : T.domain}
    (hre : RCLike.re ⟪(x : H), T x⟫_𝕜 = 0) : RCLike.im ⟪(x : H), T x⟫_𝕜 = 0 := by
  have hle := ((isSectorialWithAngle_iff_abs_im_le_tan_mul_re T β).mp hT).2 x
  rw [hre, mul_zero] at hle
  exact abs_eq_zero.mp (le_antisymm hle (abs_nonneg _))

/-- **Supremum characterization of the exact sectorial semi-angle.** If `T` has a domain vector
with `Im ⟪x, T x⟫ ≠ 0`, then `T` has exact sectorial semi-angle `β` if and only if `T` is sectorial
with angle `β` and `tan β` equals the supremum of `|Im ⟪x, T x⟫| / Re ⟪x, T x⟫` over all
`x ∈ T.domain` with `0 < Re ⟪x, T x⟫`. The hypothesis `∃ x, Im ⟪x, T x⟫ ≠ 0` ensures the supremum
is strictly positive and (together with sectoriality) forces `0 < Re ⟪x, T x⟫` at that vector. -/
theorem hasExactSectorialAngle_iff_tan_eq_sSup {T : H →ₗ.[𝕜] H} {β : ℝ}
    (him : ∃ x : T.domain, RCLike.im ⟪(x : H), T x⟫_𝕜 ≠ 0) :
    T.HasExactSectorialAngle β ↔
      T.IsSectorialWithAngle β ∧
        Real.tan β =
          sSup {r : ℝ | ∃ x : T.domain, 0 < RCLike.re ⟪(x : H), T x⟫_𝕜 ∧
            r = |RCLike.im ⟪(x : H), T x⟫_𝕜| / RCLike.re ⟪(x : H), T x⟫_𝕜} := by
  set S : Set ℝ :=
    {r : ℝ | ∃ x : T.domain, 0 < RCLike.re ⟪(x : H), T x⟫_𝕜 ∧
      r = |RCLike.im ⟪(x : H), T x⟫_𝕜| / RCLike.re ⟪(x : H), T x⟫_𝕜}
  rw [hasExactSectorialAngle_iff]
  refine and_congr_right fun hβ ↦ ?_
  obtain ⟨x₀, hx₀⟩ := him
  have hre₀ : 0 < RCLike.re ⟪(x₀ : H), T x₀⟫_𝕜 :=
    lt_of_le_of_ne (hβ.isAccretive x₀) fun heq ↦ hx₀ (hβ.im_eq_zero_of_re_eq_zero heq.symm)
  have hSne : S.Nonempty := ⟨_, x₀, hre₀, rfl⟩
  have hSub : ∀ r ∈ S, r ≤ Real.tan β := by
    rintro r ⟨x, hre, rfl⟩
    exact (div_le_iff₀ hre).mpr (((isSectorialWithAngle_iff_abs_im_le_tan_mul_re T β).mp hβ).2 x)
  have hSbdd : BddAbove S := ⟨Real.tan β, hSub⟩
  have hS_pos : 0 < sSup S :=
    lt_of_lt_of_le (div_pos (abs_pos.mpr hx₀) hre₀) (le_csSup hSbdd ⟨x₀, hre₀, rfl⟩)
  constructor
  · intro hmin
    refine le_antisymm ?_ (csSup_le hSne hSub)
    let β' : ℝ := Real.arctan (sSup S)
    have hβ'_mem : β' ∈ Set.Ioo 0 (Real.pi / 2) :=
      ⟨Real.arctan_pos.mpr hS_pos, Real.arctan_lt_pi_div_two _⟩
    have hβ'_sec : T.IsSectorialWithAngle β' := by
      rw [isSectorialWithAngle_iff_abs_im_le_tan_mul_re]
      refine ⟨hβ'_mem, fun x ↦ ?_⟩
      rw [Real.tan_arctan]
      by_cases hre : RCLike.re ⟪(x : H), T x⟫_𝕜 = 0
      · rw [hβ.im_eq_zero_of_re_eq_zero hre, abs_zero, hre, mul_zero]
      · have hre_pos : 0 < RCLike.re ⟪(x : H), T x⟫_𝕜 :=
          lt_of_le_of_ne (hβ.isAccretive x) (Ne.symm hre)
        exact (div_le_iff₀ hre_pos).mp (le_csSup hSbdd ⟨x, hre_pos, rfl⟩)
    have htan_le : Real.tan β ≤ Real.tan β' :=
      Real.strictMonoOn_tan.monotoneOn ⟨by linarith [hβ.1.1, Real.pi_pos], hβ.1.2⟩
        ⟨by linarith [hβ'_mem.1, Real.pi_pos], hβ'_mem.2⟩ (hmin β' hβ'_sec)
    rwa [Real.tan_arctan] at htan_le
  · intro htan_eq β' hβ'
    have hS_le : sSup S ≤ Real.tan β' := csSup_le hSne fun r ⟨x, hre, hr⟩ ↦ hr ▸
      (div_le_iff₀ hre).mpr (((isSectorialWithAngle_iff_abs_im_le_tan_mul_re T β').mp hβ').2 x)
    rw [← htan_eq] at hS_le
    by_contra hlt; push Not at hlt
    have hlt_tan : Real.tan β' < Real.tan β :=
      Real.strictMonoOn_tan ⟨by linarith [hβ'.1.1, Real.pi_pos], hβ'.1.2⟩
        ⟨by linarith [hβ.1.1, Real.pi_pos], hβ.1.2⟩ hlt
    linarith

/-- Indexed-supremum form of the exact sectorial semi-angle formula: when `T` has exact sectorial
semi-angle `β` and some domain vector has `Im ⟪x, T x⟫ ≠ 0`,
`⨆ x : T.domain, |Im ⟪x, T x⟫| / Re ⟪x, T x⟫ = tan β`.
Because `T.IsSectorialWithAngle β` forces `Im ⟪x, T x⟫ = 0` whenever `Re ⟪x, T x⟫ = 0`, the ratio
evaluates to `0` at zero-real-part vectors (via `0 / 0 = 0`), while `Im ⟪x₀, T x₀⟫ ≠ 0` ensures a
strictly positive supremum matching the positive-real-part set supremum. -/
theorem HasExactSectorialAngle.iSup_abs_im_div_re_eq_tan {T : H →ₗ.[𝕜] H} {β : ℝ}
    (hT : T.HasExactSectorialAngle β)
    (him : ∃ x : T.domain, RCLike.im ⟪(x : H), T x⟫_𝕜 ≠ 0) :
    (⨆ x : T.domain, |RCLike.im ⟪(x : H), T x⟫_𝕜| / RCLike.re ⟪(x : H), T x⟫_𝕜) = Real.tan β := by
  have htan := ((hasExactSectorialAngle_iff_tan_eq_sSup him).mp hT).2
  let f : T.domain → ℝ := fun x ↦ |RCLike.im ⟪(x : H), T x⟫_𝕜| / RCLike.re ⟪(x : H), T x⟫_𝕜
  have hle_tan : ∀ x : T.domain, f x ≤ Real.tan β := fun x ↦ by
    by_cases hre : RCLike.re ⟪(x : H), T x⟫_𝕜 = 0
    · simp only [f, hre, div_zero]
      exact (Real.tan_pos_of_pos_of_lt_pi_div_two hT.1.1.1 hT.1.1.2).le
    · have hre_pos : 0 < RCLike.re ⟪(x : H), T x⟫_𝕜 :=
        lt_of_le_of_ne (hT.1.isAccretive x) (Ne.symm hre)
      exact (div_le_iff₀ hre_pos).mpr
        (((isSectorialWithAngle_iff_abs_im_le_tan_mul_re T β).mp hT.1).2 x)
  have hbdd : BddAbove (Set.range f) := ⟨Real.tan β, by rintro _ ⟨x, rfl⟩; exact hle_tan x⟩
  refine le_antisymm (ciSup_le hle_tan) ?_
  rw [htan]
  obtain ⟨x₀, hx₀⟩ := him
  have hre₀ : 0 < RCLike.re ⟪(x₀ : H), T x₀⟫_𝕜 :=
    lt_of_le_of_ne (hT.1.isAccretive x₀) fun heq ↦ hx₀ (hT.1.im_eq_zero_of_re_eq_zero heq.symm)
  exact csSup_le ⟨f x₀, x₀, hre₀, rfl⟩ fun _ ⟨x, _, hx⟩ ↦ hx ▸ le_ciSup hbdd x

end AccretiveSectorial

/-! ### Quasi-self-adjoint extensions, paired deficiency indices, and prime operators -/

section ExtensionsDeficiencyPrime

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- An operator `T` is a *quasi-self-adjoint extension* of `A` if `A` is densely defined, closed,
and symmetric, `A ≤ T ≤ A†`, and `T` is not symmetric (`¬ T.IsFormalAdjoint T`). -/
def IsQuasiSelfAdjointExtension [CompleteSpace H] (A T : H →ₗ.[𝕜] H) : Prop :=
  Dense (A.domain : Set H) ∧ A.IsClosed ∧ A.IsFormalAdjoint A ∧ A ≤ T ∧ T ≤ A† ∧
    ¬ T.IsFormalAdjoint T

theorem isQuasiSelfAdjointExtension_def [CompleteSpace H] (A T : H →ₗ.[𝕜] H) :
    IsQuasiSelfAdjointExtension A T ↔ Dense (A.domain : Set H) ∧ A.IsClosed ∧
      A.IsFormalAdjoint A ∧ A ≤ T ∧ T ≤ A† ∧ ¬ T.IsFormalAdjoint T := Iff.rfl

@[simp, grind =]
theorem isQuasiSelfAdjointExtension_iff [CompleteSpace H] (A T : H →ₗ.[𝕜] H) :
    IsQuasiSelfAdjointExtension A T ↔ Dense (A.domain : Set H) ∧ A.IsClosed ∧
      A.IsFormalAdjoint A ∧ A ≤ T ∧ T ≤ A† ∧ ¬ T.IsFormalAdjoint T := Iff.rfl

/-- Every quasi-self-adjoint extension `T` of `A` is densely defined. -/
theorem IsQuasiSelfAdjointExtension.dense_domain [CompleteSpace H] {A T : H →ₗ.[𝕜] H}
    (h : IsQuasiSelfAdjointExtension A T) : Dense (T.domain : Set H) := h.1.mono h.2.2.2.1.1

/-- If `T` is a quasi-self-adjoint extension of `A`, then `T†` also satisfies `A ≤ T† ∧ T† ≤ A†`. -/
theorem IsQuasiSelfAdjointExtension.le_adjoint_and_adjoint_le [CompleteSpace H]
    {A T : H →ₗ.[𝕜] H} (h : IsQuasiSelfAdjointExtension A T) : A ≤ T† ∧ T† ≤ A† := by
  obtain ⟨hd, hcl, _, hAT, hTadj, _⟩ := h
  exact ⟨(adjoint_adjoint hcl hd).symm.trans_le (adjoint_anti hTadj (hd.mono hAT.1)),
    adjoint_anti hAT hd⟩

/-- A complex Hilbert-space operator `A` has *deficiency indices* `(nPos, nNeg)` if
`Module.rank ℂ (A.deficiencySubspace Complex.I) = nPos` and
`Module.rank ℂ (A.deficiencySubspace (-Complex.I)) = nNeg`. -/
def HasDeficiencyIndices {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] (A : E →ₗ.[ℂ] E) (nPos nNeg : Cardinal) : Prop :=
  Module.rank ℂ (A.deficiencySubspace Complex.I) = nPos ∧
    Module.rank ℂ (A.deficiencySubspace (-Complex.I)) = nNeg

theorem hasDeficiencyIndices_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] (A : E →ₗ.[ℂ] E) (nPos nNeg : Cardinal) :
    A.HasDeficiencyIndices nPos nNeg ↔ Module.rank ℂ (A.deficiencySubspace Complex.I) = nPos ∧
      Module.rank ℂ (A.deficiencySubspace (-Complex.I)) = nNeg := Iff.rfl

@[simp, grind =]
theorem hasDeficiencyIndices_iff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] (A : E →ₗ.[ℂ] E) (nPos nNeg : Cardinal) :
    A.HasDeficiencyIndices nPos nNeg ↔ Module.rank ℂ (A.deficiencySubspace Complex.I) = nPos ∧
      Module.rank ℂ (A.deficiencySubspace (-Complex.I)) = nNeg := Iff.rfl

/-- An operator on a complex Hilbert space has deficiency indices `(1, 1)`. -/
abbrev HasDeficiencyIndicesOneOne {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] (A : E →ₗ.[ℂ] E) : Prop := A.HasDeficiencyIndices 1 1

/-- Deficiency indices `(1, 1)` expressed via `Module.finrank`: because `finrank = 1` automatically
rules out both zero-dimensional and infinite-dimensional spaces, `A.HasDeficiencyIndicesOneOne`
holds if and only if both `N_i(A)` and `N_{-i}(A)` have `Module.finrank ℂ = 1`. -/
theorem hasDeficiencyIndicesOneOne_iff_finrank {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] (A : E →ₗ.[ℂ] E) :
    A.HasDeficiencyIndicesOneOne ↔
      Module.finrank ℂ (A.deficiencySubspace Complex.I) = 1 ∧
        Module.finrank ℂ (A.deficiencySubspace (-Complex.I)) = 1 := by
  rw [HasDeficiencyIndicesOneOne, hasDeficiencyIndices_iff]
  have hrank : ∀ V : Submodule ℂ E, Module.rank ℂ V = 1 ↔ Module.finrank ℂ V = 1 := fun V ↦ by
    rw [Module.finrank, Cardinal.toNat_eq_one]
  rw [hrank, hrank]

/-- A partial linear map `A` on a Hilbert space `H` is *prime* (completely non-self-adjoint) if
there is no nonzero closed reducing subspace `K` (`K ≠ ⊥`, `[CompleteSpace K]`) on which the
reduced part `A.restrict hR.isInvariant.apply_mem : K →ₗ.[𝕜] K` is self-adjoint. -/
def IsPrime (A : H →ₗ.[𝕜] H) : Prop :=
  ∀ (K : Submodule 𝕜 H) [CompleteSpace K] (hR : A.IsReducing K),
    IsSelfAdjoint (A.restrict hR.isInvariant.apply_mem) → K = ⊥

theorem isPrime_def (A : H →ₗ.[𝕜] H) :
    A.IsPrime ↔ ∀ (K : Submodule 𝕜 H) [CompleteSpace K] (hR : A.IsReducing K),
      IsSelfAdjoint (A.restrict hR.isInvariant.apply_mem) → K = ⊥ := Iff.rfl

@[simp, grind =]
theorem isPrime_iff (A : H →ₗ.[𝕜] H) :
    A.IsPrime ↔ ∀ (K : Submodule 𝕜 H) [CompleteSpace K] (hR : A.IsReducing K),
      IsSelfAdjoint (A.restrict hR.isInvariant.apply_mem) → K = ⊥ := Iff.rfl

end ExtensionsDeficiencyPrime

/-! ### Negative real resolvents and the Krein–von Neumann extension -/

section KreinVonNeumann

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]

/-- Every strictly negative real scalar `-c` (`c > 0`) lies in the continuous resolvent set of a
nonnegative self-adjoint operator `B`. -/
theorem _root_.IsSelfAdjoint.neg_ofReal_mem_resolventSet_of_isNonnegative {B : H →ₗ.[𝕜] H}
    (hB : IsSelfAdjoint B) (hpos : B.IsNonnegative) {c : ℝ} (hc : 0 < c) :
    (-(c : 𝕜)) ∈ B.continuousResolventSet :=
  hB.mem_continuousResolventSet_of_norm_le hc fun x ↦ by
    have h1 : c * ‖(x : H)‖ ≤ ‖B x - ((-c : ℝ) : 𝕜) • (x : H)‖ := by
      simpa only [zero_sub, neg_neg] using hpos.mul_norm_le_norm_sub_smul (-c) x
    simpa only [RCLike.ofReal_neg, norm_sub_rev] using h1

omit [CompleteSpace H] in
private theorem apply_add_smul_neg_resolvent {B : H →ₗ.[𝕜] H} {c : ℝ}
    (hmem : -(c : 𝕜) ∈ B.continuousResolventSet) (x : H) :
    let u : B.domain := -⟨B.resolvent (-(c : 𝕜)) x, resolvent_mem_domain hmem x⟩
    B u + (c : 𝕜) • (u : H) = x := by
  intro u
  let r : B.domain := ⟨B.resolvent (-(c : 𝕜)) x, resolvent_mem_domain hmem x⟩
  have h0 : -(c : 𝕜) • (r : H) - B r = x := smul_sub_apply_resolvent hmem x
  have hBu : B u = -B r := map_neg B r
  have hcoe : (u : H) = -(r : H) := rfl
  rw [hBu, hcoe, _root_.smul_neg, ← _root_.neg_smul, ← h0]; abel

/-- In `TauCeti`, `B.resolvent z` inverts `z • I - B`, so `- B.resolvent (-c : 𝕜)` inverts
`B + c • I`. For a nonnegative self-adjoint operator `B` and `c > 0`, `- B.resolvent (-c : 𝕜)` has
nonnegative real quadratic form `0 ≤ RCLike.re ⟪x, - B.resolvent (-c : 𝕜) x⟫_𝕜`. -/
theorem _root_.IsSelfAdjoint.re_inner_neg_resolvent_nonneg {B : H →ₗ.[𝕜] H}
    (hB : IsSelfAdjoint B) (hpos : B.IsNonnegative) {c : ℝ} (hc : 0 < c) (x : H) :
    0 ≤ RCLike.re ⟪x, -(B.resolvent (-(c : 𝕜)) x)⟫_𝕜 := by
  have hmem : -(c : 𝕜) ∈ B.continuousResolventSet :=
    hB.neg_ofReal_mem_resolventSet_of_isNonnegative hpos hc
  let y : B.domain := -⟨B.resolvent (-(c : 𝕜)) x, resolvent_mem_domain hmem x⟩
  have hx : B y + (c : 𝕜) • (y : H) = x := apply_add_smul_neg_resolvent hmem x
  have hy_val : (y : H) = -(B.resolvent (-(c : 𝕜)) x) := rfl
  rw [← hy_val, ← hx, inner_add_left, inner_smul_left, RCLike.conj_ofReal, _root_.map_add,
    RCLike.re_ofReal_mul, ← InnerProductSpace.norm_sq_eq_re_inner, hB.isFormalAdjoint y y]
  exact add_nonneg (hpos.re_inner_nonneg y) (mul_nonneg hc.le (sq_nonneg _))

private theorem eq_of_re_inner_eq_of_isSelfAdjoint {R₁ R₂ : H →L[𝕜] H}
    (h₁ : IsSelfAdjoint R₁) (h₂ : IsSelfAdjoint R₂)
    (heq : ∀ x : H, RCLike.re ⟪x, R₁ x⟫_𝕜 = RCLike.re ⟪x, R₂ x⟫_𝕜) : R₁ = R₂ := by
  let D : H →L[𝕜] H := R₁ - R₂
  have hD_adj : D.adjoint = D := ContinuousLinearMap.isSelfAdjoint_iff'.mp (h₁.sub h₂)
  have hD_sym : ∀ u v : H, ⟪D u, v⟫_𝕜 = ⟪u, D v⟫_𝕜 := fun u v ↦ by
    rw [← ContinuousLinearMap.adjoint_inner_right, hD_adj]
  have hD_quad : ∀ u : H, ⟪u, D u⟫_𝕜 = 0 := fun u ↦ by
    apply RCLike.ext
    · simp only [D, _root_.sub_apply, inner_sub_right, _root_.map_sub, heq u, sub_self,
        _root_.map_zero]
    · rw [_root_.map_zero]
      exact RCLike.conj_eq_iff_im.mp (by rw [inner_conj_symm, hD_sym])
  have hD_zero : D = 0 := by
    ext x
    have hpol : ∀ u v : H, RCLike.re ⟪u, D v⟫_𝕜 = 0 := fun u v ↦ by
      have h1 : ⟪u + v, D (u + v)⟫_𝕜 = 0 := hD_quad (u + v)
      rw [D.map_add, inner_add_left, inner_add_right, inner_add_right, hD_quad u, hD_quad v,
        zero_add, add_zero] at h1
      have hsym_re : RCLike.re ⟪v, D u⟫_𝕜 = RCLike.re ⟪u, D v⟫_𝕜 := by
        rw [← hD_sym v u, ← inner_conj_symm (D v) u, RCLike.conj_re]
      have hre := congrArg RCLike.re h1
      rw [_root_.map_add, _root_.map_zero, hsym_re] at hre
      linarith
    have hnorm : RCLike.re ⟪D x, D x⟫_𝕜 = 0 := hpol (D x) x
    rw [← InnerProductSpace.norm_sq_eq_re_inner] at hnorm
    exact norm_eq_zero.mp (by nlinarith [norm_nonneg (D x)])
  exact sub_eq_zero.mp hD_zero

omit [CompleteSpace H] in
private theorem eq_of_resolvent_eq {B₁ B₂ : H →ₗ.[𝕜] H} {z : 𝕜}
    (h₁ : z ∈ B₁.continuousResolventSet) (h₂ : z ∈ B₂.continuousResolventSet)
    (heq : B₁.resolvent z = B₂.resolvent z) : B₁ = B₂ := by
  refine LinearPMap.ext ?_ ?_
  · ext x
    constructor
    · intro hx
      have hval : B₁.resolvent z (z • x - B₁ ⟨x, hx⟩) = x := resolvent_smul_sub_apply h₁ ⟨x, hx⟩
      rw [heq] at hval; rw [← hval]; exact resolvent_mem_domain h₂ _
    · intro hx
      have hval : B₂.resolvent z (z • x - B₂ ⟨x, hx⟩) = x := resolvent_smul_sub_apply h₂ ⟨x, hx⟩
      rw [← heq] at hval; rw [← hval]; exact resolvent_mem_domain h₁ _
  · intro x hx₁ hx₂
    let u₁ : B₁.domain := ⟨x, hx₁⟩; let u₂ : B₂.domain := ⟨x, hx₂⟩
    let w : H := z • x - B₁ u₁
    have h1x : x = B₁.resolvent z w := (resolvent_smul_sub_apply h₁ u₁).symm
    have h2x : x = B₂.resolvent z w := h1x.trans (congrArg (fun R ↦ R w) heq)
    have hB₁ : B₁ u₁ = z • B₁.resolvent z w - w := by
      rw [show u₁ = ⟨B₁.resolvent z w, resolvent_mem_domain h₁ w⟩ from Subtype.ext h1x,
        apply_resolvent h₁ w]
    have hB₂ : B₂ u₂ = z • B₂.resolvent z w - w := by
      rw [show u₂ = ⟨B₂.resolvent z w, resolvent_mem_domain h₂ w⟩ from Subtype.ext h2x,
        apply_resolvent h₂ w]
    change B₁ u₁ = B₂ u₂; rw [hB₁, hB₂, heq]

/-- **Krein–von Neumann extension (resolvent-order characterization).** For a partial linear map
`A`, an operator `AK` is a *Krein–von Neumann extension* of `A` if `AK` is a nonnegative
self-adjoint extension of `A` maximizing `RCLike.re ⟪x, - B.resolvent (-c : 𝕜) x⟫_𝕜` over all
nonnegative self-adjoint extensions `B` of `A`, all `c > 0`, and all `x : H`.

Since `TauCeti`'s `B.resolvent z` inverts `z • I - B`, `- B.resolvent (-c : 𝕜)` equals
`(B + c • I)⁻¹`. -/
def IsKreinVonNeumannExtension (A AK : H →ₗ.[𝕜] H) : Prop :=
  A ≤ AK ∧ IsSelfAdjoint AK ∧ AK.IsNonnegative ∧
    ∀ (B : H →ₗ.[𝕜] H), A ≤ B → IsSelfAdjoint B → B.IsNonnegative →
      ∀ (c : ℝ), 0 < c → ∀ x : H,
        RCLike.re ⟪x, -(B.resolvent (-(c : 𝕜)) x)⟫_𝕜 ≤
          RCLike.re ⟪x, -(AK.resolvent (-(c : 𝕜)) x)⟫_𝕜

theorem isKreinVonNeumannExtension_def (A AK : H →ₗ.[𝕜] H) :
    A.IsKreinVonNeumannExtension AK ↔
      A ≤ AK ∧ IsSelfAdjoint AK ∧ AK.IsNonnegative ∧
        ∀ (B : H →ₗ.[𝕜] H), A ≤ B → IsSelfAdjoint B → B.IsNonnegative →
          ∀ (c : ℝ), 0 < c → ∀ x : H,
            RCLike.re ⟪x, -(B.resolvent (-(c : 𝕜)) x)⟫_𝕜 ≤
              RCLike.re ⟪x, -(AK.resolvent (-(c : 𝕜)) x)⟫_𝕜 := Iff.rfl

@[simp, grind =]
theorem isKreinVonNeumannExtension_iff (A AK : H →ₗ.[𝕜] H) :
    A.IsKreinVonNeumannExtension AK ↔
      A ≤ AK ∧ IsSelfAdjoint AK ∧ AK.IsNonnegative ∧
        ∀ (B : H →ₗ.[𝕜] H), A ≤ B → IsSelfAdjoint B → B.IsNonnegative →
          ∀ (c : ℝ), 0 < c → ∀ x : H,
            RCLike.re ⟪x, -(B.resolvent (-(c : 𝕜)) x)⟫_𝕜 ≤
              RCLike.re ⟪x, -(AK.resolvent (-(c : 𝕜)) x)⟫_𝕜 := Iff.rfl

/-- **Uniqueness of the Krein–von Neumann extension.** If both `AK₁` and `AK₂` satisfy the
Krein–von Neumann resolvent maximality property for `A`, then `AK₁ = AK₂`. -/
theorem IsKreinVonNeumannExtension.unique {A AK₁ AK₂ : H →ₗ.[𝕜] H}
    (h₁ : A.IsKreinVonNeumannExtension AK₁) (h₂ : A.IsKreinVonNeumannExtension AK₂) :
    AK₁ = AK₂ := by
  have hmem₁ : -(1 : 𝕜) ∈ AK₁.continuousResolventSet := by
    simpa only [map_one] using
      h₁.2.1.neg_ofReal_mem_resolventSet_of_isNonnegative h₁.2.2.1 zero_lt_one
  have hmem₂ : -(1 : 𝕜) ∈ AK₂.continuousResolventSet := by
    simpa only [map_one] using
      h₂.2.1.neg_ofReal_mem_resolventSet_of_isNonnegative h₂.2.2.1 zero_lt_one
  have hquad : ∀ x : H,
      RCLike.re ⟪x, AK₁.resolvent (-(1 : 𝕜)) x⟫_𝕜 =
        RCLike.re ⟪x, AK₂.resolvent (-(1 : 𝕜)) x⟫_𝕜 := fun x ↦ by
    have hle₁ := h₁.2.2.2 AK₂ h₂.1 h₂.2.1 h₂.2.2.1 1 zero_lt_one x
    have hle₂ := h₂.2.2.2 AK₁ h₁.1 h₁.2.1 h₁.2.2.1 1 zero_lt_one x
    simp only [map_one, inner_neg_right, _root_.map_neg, neg_le_neg_iff] at hle₁ hle₂
    exact le_antisymm hle₁ hle₂
  exact eq_of_resolvent_eq hmem₁ hmem₂
    (eq_of_re_inner_eq_of_isSelfAdjoint (h₁.2.1.isSelfAdjoint_resolvent hmem₁ (by simp))
      (h₂.2.1.isSelfAdjoint_resolvent hmem₂ (by simp)) hquad)

/-- **Friedrichs resolvent minimality.** Let `A` be a densely defined symmetric operator with
lower bound `γ`, let `AF = friedrichsExtension A hsym hbound` be its Friedrichs extension, and let
`B` be any self-adjoint extension of `A` with lower bound `γ`. Then for every `c : ℝ` with
`-c < γ` and every `x : H`,
`RCLike.re ⟪x, -(AF.resolvent (-c : 𝕜) x)⟫_𝕜 ≤ RCLike.re ⟪x, -(B.resolvent (-c : 𝕜) x)⟫_𝕜`,
i.e., `(AF + c I)⁻¹ ≤ (B + c I)⁻¹` in quadratic-form order. -/
theorem re_inner_neg_resolvent_friedrichsExtension_le {A B : H →ₗ.[𝕜] H} {γ c : ℝ}
    (hd : Dense (A.domain : Set H)) (hsym : A.IsFormalAdjoint A) (hbound : A.HasLowerBound γ)
    (hAB : A ≤ B) (hBsa : IsSelfAdjoint B) (hBbound : B.HasLowerBound γ) (hc : -c < γ) (x : H) :
    RCLike.re ⟪x, -((friedrichsExtension A hsym hbound).resolvent (-(c : 𝕜)) x)⟫_𝕜 ≤
      RCLike.re ⟪x, -(B.resolvent (-(c : 𝕜)) x)⟫_𝕜 := by
  let AF := friedrichsExtension A hsym hbound
  have hAF_sa : IsSelfAdjoint AF := isSelfAdjoint_friedrichsExtension A hd hsym hbound
  have hAF_bound : AF.HasLowerBound γ := hasLowerBound_friedrichsExtension A hd hsym hbound
  have hpos_shift : 0 < γ + c := by linarith
  have hmemF : -(c : 𝕜) ∈ AF.continuousResolventSet :=
    hAF_sa.mem_continuousResolventSet_of_norm_le hpos_shift fun u ↦ by
      simpa only [sub_neg_eq_add, RCLike.ofReal_neg, norm_sub_rev] using
        hAF_bound.mul_norm_le_norm_sub_smul (-c) u
  have hmemB : -(c : 𝕜) ∈ B.continuousResolventSet :=
    hBsa.mem_continuousResolventSet_of_norm_le hpos_shift fun u ↦ by
      simpa only [sub_neg_eq_add, RCLike.ofReal_neg, norm_sub_rev] using
        hBbound.mul_norm_le_norm_sub_smul (-c) u
  let uF : AF.domain := -⟨AF.resolvent (-(c : 𝕜)) x, resolvent_mem_domain hmemF x⟩
  let uB : B.domain := -⟨B.resolvent (-(c : 𝕜)) x, resolvent_mem_domain hmemB x⟩
  have hAFuF : AF uF + (c : 𝕜) • (uF : H) = x := apply_add_smul_neg_resolvent hmemF x
  have hBuB : B uB + (c : 𝕜) • (uB : H) = x := apply_add_smul_neg_resolvent hmemB x
  have hvar : ∀ u : A.domain,
      2 * RCLike.re ⟪(u : H), x⟫_𝕜 - (RCLike.re ⟪(u : H), A u⟫_𝕜 + c * ‖(u : H)‖ ^ 2) ≤
        RCLike.re ⟪x, (uB : H)⟫_𝕜 := fun u ↦ by
    let u' : B.domain := ⟨(u : H), hAB.1 u.property⟩
    have hBu' : B u' = A u := (hAB.2 (x := u) (y := u') rfl).symm
    let w : B.domain := u' - uB
    have hw_nonneg : 0 ≤ RCLike.re ⟪(w : H), B w + (c : 𝕜) • (w : H)⟫_𝕜 := by
      rw [inner_add_right, inner_smul_right, _root_.map_add, RCLike.re_ofReal_mul,
        ← InnerProductSpace.norm_sq_eq_re_inner]
      nlinarith [hBbound w, sq_nonneg ‖(w : H)‖]
    have hBw : B w + (c : 𝕜) • (w : H) = (A u + (c : 𝕜) • (u : H)) - x := by
      have hsub : B w = B u' - B uB := map_sub B u' uB
      have hcoe : (w : H) = (u : H) - (uB : H) := rfl
      rw [hsub, hcoe, hBu', smul_sub, ← hBuB]; abel
    have hsym_cross : RCLike.re ⟪(uB : H), A u + (c : 𝕜) • (u : H)⟫_𝕜 =
        RCLike.re ⟪(u : H), x⟫_𝕜 := by
      have h1 : ⟪(uB : H), B u' + (c : 𝕜) • (u' : H)⟫_𝕜 =
          ⟪B uB + (c : 𝕜) • (uB : H), (u' : H)⟫_𝕜 := by
        rw [inner_add_right, inner_add_left, inner_smul_right, inner_smul_left,
          RCLike.conj_ofReal, hBsa.isFormalAdjoint uB u']
      rw [hBu', hBuB] at h1
      have h2 := congrArg RCLike.re h1
      change RCLike.re ⟪(uB : H), A u + (c : 𝕜) • (u : H)⟫_𝕜 = RCLike.re ⟪x, (u : H)⟫_𝕜 at h2
      rw [h2, ← inner_conj_symm (u : H) x, RCLike.conj_re]
    have hsym_uBx : RCLike.re ⟪(uB : H), x⟫_𝕜 = RCLike.re ⟪x, (uB : H)⟫_𝕜 := by
      rw [← inner_conj_symm x (uB : H), RCLike.conj_re]
    rw [hBw] at hw_nonneg
    have hcoe_w : (w : H) = (u : H) - (uB : H) := rfl
    rw [hcoe_w, inner_sub_left, inner_sub_right, inner_sub_right, _root_.map_sub, _root_.map_sub,
      _root_.map_sub, hsym_cross, hsym_uBx, inner_add_right, inner_smul_right, _root_.map_add,
      RCLike.re_ofReal_mul, ← InnerProductSpace.norm_sq_eq_re_inner] at hw_nonneg
    linarith
  obtain ⟨seq, hseq_H, hseq_form, _⟩ :=
    exists_seq_tendsto_energy_friedrichsExtension A hd hsym hbound uF
  have hlim_lhs : Filter.Tendsto
      (fun n ↦ 2 * RCLike.re ⟪(seq n : H), x⟫_𝕜 -
        (RCLike.re ⟪(seq n : H), A (seq n)⟫_𝕜 + c * ‖(seq n : H)‖ ^ 2))
      Filter.atTop (nhds (2 * RCLike.re ⟪(uF : H), x⟫_𝕜 -
        (RCLike.re ⟪(uF : H), AF uF⟫_𝕜 + c * ‖(uF : H)‖ ^ 2))) := by
    have h1 : Filter.Tendsto (fun n ↦ RCLike.re ⟪(seq n : H), x⟫_𝕜) Filter.atTop
        (nhds (RCLike.re ⟪(uF : H), x⟫_𝕜)) :=
      (RCLike.continuous_re.comp (continuous_id.inner continuous_const)).continuousAt.tendsto.comp
        hseq_H
    exact (h1.const_mul 2).sub (hseq_form.add (((hseq_H.norm).pow 2).const_mul c))
  have hle_lim := le_of_tendsto hlim_lhs (Filter.Eventually.of_forall fun n ↦ hvar (seq n))
  have hF_id : RCLike.re ⟪(uF : H), AF uF⟫_𝕜 + c * ‖(uF : H)‖ ^ 2 = RCLike.re ⟪(uF : H), x⟫_𝕜 := by
    rw [← hAFuF, inner_add_right, inner_smul_right, _root_.map_add, RCLike.re_ofReal_mul,
      ← InnerProductSpace.norm_sq_eq_re_inner]
  have hsym_uFx : RCLike.re ⟪(uF : H), x⟫_𝕜 = RCLike.re ⟪x, (uF : H)⟫_𝕜 := by
    rw [← inner_conj_symm x (uF : H), RCLike.conj_re]
  change RCLike.re ⟪x, (uF : H)⟫_𝕜 ≤ RCLike.re ⟪x, (uB : H)⟫_𝕜
  linarith

/-- **Coincidence of Friedrichs and Krein–von Neumann extensions.** Let `A` be a densely defined
nonnegative symmetric operator with Krein–von Neumann extension `AK`. Then `AK` coincides with the
Friedrichs extension `friedrichsExtension A hsym hpos` if and only if every nonnegative self-adjoint
extension `B` of `A` equals the Friedrichs extension. -/
theorem IsKreinVonNeumannExtension.eq_friedrichsExtension_iff_unique_nonnegative_extension
    {A AK : H →ₗ.[𝕜] H} (hd : Dense (A.domain : Set H)) (hsym : A.IsFormalAdjoint A)
    (hpos : A.IsNonnegative) (hAK : A.IsKreinVonNeumannExtension AK) :
    AK = friedrichsExtension A hsym hpos ↔
      ∀ B : H →ₗ.[𝕜] H, A ≤ B → IsSelfAdjoint B → B.IsNonnegative →
        B = friedrichsExtension A hsym hpos := by
  have hpos0 : A.HasLowerBound 0 := (isNonnegative_def A).mp hpos
  let AF := friedrichsExtension A hsym hpos0
  have hAF_sa : IsSelfAdjoint AF := isSelfAdjoint_friedrichsExtension A hd hsym hpos0
  have hAF_pos : AF.IsNonnegative := hasLowerBound_friedrichsExtension A hd hsym hpos0
  constructor
  · intro heq B hAB hBsa hBpos
    have hupper : ∀ x : H, RCLike.re ⟪x, -(B.resolvent (-(1 : 𝕜)) x)⟫_𝕜 ≤
        RCLike.re ⟪x, -(AF.resolvent (-(1 : 𝕜)) x)⟫_𝕜 := fun x ↦ by
      have h := hAK.2.2.2 B hAB hBsa hBpos 1 zero_lt_one x
      rw [heq] at h; simpa only [RCLike.ofReal_one] using h
    have hlower : ∀ x : H, RCLike.re ⟪x, -(AF.resolvent (-(1 : 𝕜)) x)⟫_𝕜 ≤
        RCLike.re ⟪x, -(B.resolvent (-(1 : 𝕜)) x)⟫_𝕜 := fun x ↦ by
      simpa only [RCLike.ofReal_one] using re_inner_neg_resolvent_friedrichsExtension_le (c := 1)
        hd hsym hpos0 hAB hBsa ((isNonnegative_def B).mp hBpos) (by norm_num) x
    have hmemF : -(1 : 𝕜) ∈ AF.continuousResolventSet := by
      simpa only [map_one] using
        hAF_sa.neg_ofReal_mem_resolventSet_of_isNonnegative hAF_pos zero_lt_one
    have hmemB : -(1 : 𝕜) ∈ B.continuousResolventSet := by
      simpa only [map_one] using
        hBsa.neg_ofReal_mem_resolventSet_of_isNonnegative hBpos zero_lt_one
    have hquad : ∀ x : H, RCLike.re ⟪x, B.resolvent (-(1 : 𝕜)) x⟫_𝕜 =
        RCLike.re ⟪x, AF.resolvent (-(1 : 𝕜)) x⟫_𝕜 := fun x ↦ by
      have h1 := hupper x; have h2 := hlower x
      simp only [inner_neg_right, _root_.map_neg, neg_le_neg_iff] at h1 h2
      exact le_antisymm h2 h1
    exact eq_of_resolvent_eq hmemB hmemF
      (eq_of_re_inner_eq_of_isSelfAdjoint (hBsa.isSelfAdjoint_resolvent hmemB (by simp))
        (hAF_sa.isSelfAdjoint_resolvent hmemF (by simp)) hquad)
  · intro huniq
    exact huniq AK hAK.1 hAK.2.1 hAK.2.2.1

end KreinVonNeumann

/-! ### Concrete nontrivial witnesses -/

section Witnesses

private theorem inner_smul_id_complex (c x : ℂ) : ⟪x, c • x⟫_ℂ = c * ((‖x‖ ^ 2 : ℝ) : ℂ) := by
  rw [inner_smul_right, inner_self_eq_norm_sq_to_K, Complex.ofReal_pow]; rfl

/-- On `ℂ`, multiplication by `1 + i` has exact sectorial semi-angle `π / 4`. -/
theorem hasExactSectorialAngle_one_add_I_smul_id :
    (((1 + Complex.I) • LinearMap.id : ℂ →ₗ[ℂ] ℂ).toPMap ⊤).HasExactSectorialAngle
      (Real.pi / 4) := by
  let T : ℂ →ₗ.[ℂ] ℂ := ((1 + Complex.I) • LinearMap.id : ℂ →ₗ[ℂ] ℂ).toPMap ⊤
  have hpi4 : Real.pi / 4 ∈ Set.Ioo 0 (Real.pi / 2) := ⟨by positivity, by linarith [Real.pi_pos]⟩
  have hre : ∀ x : ℂ, ((1 + Complex.I) * ((‖x‖ ^ 2 : ℝ) : ℂ)).re = ‖x‖ ^ 2 := fun x ↦ by
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]; simp
  have him : ∀ x : ℂ, ((1 + Complex.I) * ((‖x‖ ^ 2 : ℝ) : ℂ)).im = ‖x‖ ^ 2 := fun x ↦ by
    rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]; simp
  rw [hasExactSectorialAngle_iff]
  refine ⟨?_, ?_⟩
  · rw [isSectorialWithAngle_iff_abs_im_le_tan_mul_re]
    refine ⟨hpi4, fun x ↦ ?_⟩
    rw [Real.tan_pi_div_four, one_mul]
    change |(⟪(x : ℂ), (1 + Complex.I) • (x : ℂ)⟫_ℂ).im| ≤
      (⟪(x : ℂ), (1 + Complex.I) • (x : ℂ)⟫_ℂ).re
    rw [inner_smul_id_complex, hre, him, abs_of_nonneg (sq_nonneg _)]
  · intro β' hβ'
    have h1 := ((isSectorialWithAngle_iff_abs_im_le_tan_mul_re T β').mp hβ').2 ⟨1, trivial⟩
    change |(⟪(1 : ℂ), (1 + Complex.I) • (1 : ℂ)⟫_ℂ).im| ≤
      Real.tan β' * (⟪(1 : ℂ), (1 + Complex.I) • (1 : ℂ)⟫_ℂ).re at h1
    rw [inner_smul_id_complex, hre, him, norm_one, one_pow, abs_one, mul_one] at h1
    by_contra hlt; push Not at hlt
    have hlt_tan : Real.tan β' < Real.tan (Real.pi / 4) :=
      Real.strictMonoOn_tan ⟨by linarith [hβ'.1.1, Real.pi_pos], hβ'.1.2⟩
        ⟨by linarith [Real.pi_pos], hpi4.2⟩ hlt
    rw [Real.tan_pi_div_four] at hlt_tan; linarith

/-- On `ℂ`, multiplication by `1 + i` is dissipative in the upper-half-plane convention. -/
theorem isDissipativeIm_one_add_I_smul_id :
    (((1 + Complex.I) • LinearMap.id : ℂ →ₗ[ℂ] ℂ).toPMap ⊤).IsDissipativeIm := fun x ↦ by
  change 0 ≤ (⟪(x : ℂ), (1 + Complex.I) • (x : ℂ)⟫_ℂ).im
  rw [inner_smul_id_complex, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
  simp only [Complex.add_re, Complex.one_re, Complex.I_re, add_zero, mul_zero,
    Complex.add_im, Complex.one_im, Complex.I_im, zero_add, one_mul]
  exact sq_nonneg _

/-- On `ℂ`, multiplication by `i` is extremal accretive (accretive, with `Re ⟪x, i x⟫ = 0`, yet
not sectorial for any angle `β ∈ (0, π / 2)`). -/
theorem isExtremalAccretive_I_smul_id :
    (((Complex.I • LinearMap.id : ℂ →ₗ[ℂ] ℂ).toPMap ⊤)).IsExtremalAccretive := by
  let T : ℂ →ₗ.[ℂ] ℂ := (Complex.I • LinearMap.id : ℂ →ₗ[ℂ] ℂ).toPMap ⊤
  rw [isExtremalAccretive_iff]
  refine ⟨fun x ↦ ?_, fun ⟨β, hβ⟩ ↦ ?_⟩
  · change 0 ≤ (⟪(x : ℂ), Complex.I • (x : ℂ)⟫_ℂ).re
    rw [inner_smul_id_complex, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]; simp
  · have h1 := ((isSectorialWithAngle_iff_abs_im_le_tan_mul_re T β).mp hβ).2 ⟨1, trivial⟩
    change |((⟪(1 : ℂ), Complex.I • (1 : ℂ)⟫_ℂ)).im| ≤
      Real.tan β * (⟪(1 : ℂ), Complex.I • (1 : ℂ)⟫_ℂ).re at h1
    simp at h1; linarith

/-- On `ℂ`, multiplication by `i` is dissipative in the upper-half-plane convention. -/
theorem isDissipativeIm_I_smul_id :
    (((Complex.I • LinearMap.id : ℂ →ₗ[ℂ] ℂ).toPMap ⊤)).IsDissipativeIm := fun x ↦ by
  change 0 ≤ (⟪(x : ℂ), Complex.I • (x : ℂ)⟫_ℂ).im
  rw [inner_smul_id_complex, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
  simp only [Complex.I_re, mul_zero, Complex.I_im, one_mul, zero_add]
  exact sq_nonneg _

/-- Non-tautology witness for `IsPrime`: the zero operator on `ℂ` is self-adjoint on the nonzero
closed reducing subspace `⊤`, hence not prime. -/
theorem not_isPrime_zero_complex : ¬ (0 : ℂ →ₗ.[ℂ] ℂ).IsPrime := by
  rw [isPrime_iff]; push Not
  have hR : (0 : ℂ →ₗ.[ℂ] ℂ).IsReducing ⊤ :=
    { starProjection_mem_domain := fun _ ↦ Submodule.mem_top
      isInvariant := isInvariant_iff.mpr fun _ _ ↦ Submodule.mem_top
      isInvariant_orthogonal := isInvariant_iff.mpr fun _ _ ↦ by
        simp only [zero_apply, Submodule.zero_mem] }
  exact ⟨⊤, inferInstance, hR, hR.isSelfAdjoint_restrict isSelfAdjoint_zero, top_ne_bot⟩

end Witnesses

end LinearPMap

end

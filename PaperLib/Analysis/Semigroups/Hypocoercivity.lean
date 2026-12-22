module

public import PaperLib.Analysis.Semigroups.ExponentialDichotomy
public import PaperLib.Analysis.Semigroups.LogarithmicNorm
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.InnerProductSpace.StarOrder
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic

import PaperLib.Analysis.Spectral.HolomorphicCalculus
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.Order.Floor
import TauCeti.Analysis.InnerProductSpace.Coercive
import TauCeti.Analysis.InnerProductSpace.OperatorIdentities
import TauCeti.Analysis.InnerProductSpace.QuadraticForm.Bounds
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Hypocoercivity, Semi-Dissipativity, and Short-Time Propagator Bounds

Theory of hypocoercive and semi-dissipative bounded linear operators `B : H →L[ℂ] H` on a Hilbert
space `H`, connecting the hypocoercivity index (`m_{HC}`), spectral abscissa in the open left
half-plane, and energy dissipation identities for `‖exp (-t B)‖`:

1. **Hermitian part and semi-dissipativity**: algebraic identities for
   `ContinuousLinearMap.hermitianPart` (from `PaperLib.Analysis.Semigroups.LogarithmicNorm`)
   and `ContinuousLinearMap.IsSemiDissipative` (`A.hermitianPart ≤ 0`), with complete algebraic
   and quadratic-form characterizations.
2. **Hypocoercivity and HC-index**: `ContinuousLinearMap.IsHypocoercive` (exponential decay of
   `t ↦ exp (-t B)`), `ContinuousLinearMap.hcGram` (`∑_{j=0}^m (B†)^j B_H B^j`), and
   `ContinuousLinearMap.HasHCIndex`, together with equivalence to
   `TauCeti.Semigroups.StronglyContinuousSemigroup.IsUniformlyExponentiallyStable` and the
   spectral characterization `B.IsHypocoercive ↔ spectrum ℂ (-B) ⊆ {z | z.re < 0}`.
3. **Energy dissipation identity and finite HC-index**: the fundamental theorem of calculus
   identity `‖x‖^2 - ‖exp (-t B) x‖^2 = 2 ∫_0^t ‖√B_H exp (-s B) x‖^2 ds`, contractivity of
   semi-dissipative propagators, Taylor remainder bounds, and existence of the finite HC-index
   for hypocoercive semi-dissipative operators, together with sharpness witnesses on `ℂ` and
   `EuclideanSpace ℂ (Fin 0)`.

## Main declarations

* `ContinuousLinearMap.isSymmetric_hermitianPart`,
  `ContinuousLinearMap.re_inner_hermitianPart_apply_self`,
  `ContinuousLinearMap.IsSemiDissipative`
* `ContinuousLinearMap.IsHypocoercive`, `ContinuousLinearMap.hcGram`,
  `ContinuousLinearMap.HasHCIndex`
* `ContinuousLinearMap.isHypocoercive_iff_isUniformlyExponentiallyStable`,
  `ContinuousLinearMap.isHypocoercive_iff_spectrum_neg_subset_leftHalfPlane`,
  `ContinuousLinearMap.IsHypocoercive.isUnit`
* `ContinuousLinearMap.norm_sq_sub_norm_exp_sq_eq_integral`,
  `ContinuousLinearMap.norm_exp_le_one_of_isSemiDissipative`,
  `ContinuousLinearMap.norm_exp_neg_smul_sub_taylor_le`
* `ContinuousLinearMap.exists_hasHCIndex_of_isHypocoercive`,
  `ContinuousLinearMap.exists_unit_norm_re_inner_hcGram_lt`,
  `ContinuousLinearMap.norm_taylor_apply_sq_le`

## References

* Anton Arnold, Stefan Egger, *Connection of hypocoercivity and hypocontractivity via the
  $θ$-methods*, arXiv:2605.30197 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Complex Filter MeasureTheory Metric Set Topology NormedSpace TauCeti.Semigroups
open scoped InnerProductSpace NNReal ENNReal Polynomial

namespace ContinuousLinearMap

/-! ### Hermitian part and semi-dissipativity -/

section HermitianPart

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- `A.hermitianPart` is symmetric as a linear map. -/
theorem isSymmetric_hermitianPart (A : H →L[ℂ] H) :
    (A.hermitianPart : H →ₗ[ℂ] H).IsSymmetric :=
  A.isSelfAdjoint_hermitianPart.isSymmetric

/-- Real quadratic form of `A.hermitianPart` equals the real part of the quadratic form of `A`. -/
@[grind =]
theorem re_inner_hermitianPart_apply_self (A : H →L[ℂ] H) (x : H) :
    (⟪A.hermitianPart x, x⟫_ℂ).re = (⟪A x, x⟫_ℂ).re := by
  rw [← inner_conj_symm (𝕜 := ℂ) (A.hermitianPart x) x, Complex.conj_re,
    re_inner_hermitianPart, ← inner_conj_symm (𝕜 := ℂ) (A x) x, Complex.conj_re]

@[simp]
theorem hermitianPart_neg (A : H →L[ℂ] H) : (-A).hermitianPart = -A.hermitianPart := by
  ext x; simp [hermitianPart_apply]; module

@[simp]
theorem hermitianPart_sub (A B : H →L[ℂ] H) :
    (A - B).hermitianPart = A.hermitianPart - B.hermitianPart := by
  ext x; simp [hermitianPart_apply]; module

theorem hermitianPart_ofReal_smul (r : ℝ) (A : H →L[ℂ] H) :
    ((r : ℂ) • A).hermitianPart = (r : ℂ) • A.hermitianPart := by
  ext x
  simp only [hermitianPart_apply, smul_apply, ← star_eq_adjoint, star_smul,
    Complex.star_def, Complex.conj_ofReal]
  rw [← smul_add, smul_comm]

theorem IsSelfAdjoint.hermitianPart_eq {A : H →L[ℂ] H} (hA : IsSelfAdjoint A) :
    A.hermitianPart = A := by
  rw [hermitianPart_def, ← star_eq_adjoint, hA.star_eq]
  ext x
  rw [smul_apply, add_apply, ← two_smul ℂ (A x), smul_smul]
  norm_num

end HermitianPart

section SemiDissipative

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- A bounded operator `A : H →L[ℂ] H` is *semi-dissipative* if its Hermitian part satisfies
`A_H ≤ 0` in the Loewner partial order (equivalently `Re ⟪A x, x⟫ ≤ 0` for all `x`). -/
def IsSemiDissipative (A : H →L[ℂ] H) : Prop := A.hermitianPart ≤ 0

/-- Definitional expansion of `ContinuousLinearMap.IsSemiDissipative`. -/
theorem isSemiDissipative_def (A : H →L[ℂ] H) :
    A.IsSemiDissipative = (A.hermitianPart ≤ 0) := by
  rw [IsSemiDissipative]

/-- Quadratic-form characterization of `IsSemiDissipative`. -/
@[simp]
theorem isSemiDissipative_iff (A : H →L[ℂ] H) :
    A.IsSemiDissipative ↔ ∀ x : H, (⟪A x, x⟫_ℂ).re ≤ 0 := by
  rw [isSemiDissipative_def, ← sub_nonneg, zero_sub]
  constructor
  · intro h x
    have hp := (nonneg_iff_isPositive.mp h).re_inner_nonneg_left x
    rw [neg_apply, inner_neg_left, RCLike.re_to_complex, Complex.neg_re,
      re_inner_hermitianPart_apply_self, neg_nonneg] at hp
    exact hp
  · intro h
    refine nonneg_iff_isPositive.mpr (isPositive_of_lowerFormBoundOn_top
      A.isSelfAdjoint_hermitianPart.neg.isSymmetric ?_)
    rw [lowerFormBoundOn_iff]
    intro x _
    rw [zero_mul, neg_apply, inner_neg_left, RCLike.re_to_complex, Complex.neg_re,
      re_inner_hermitianPart_apply_self, neg_nonneg]
    exact h x

/-- `-B` is semi-dissipative if and only if `0 ≤ B.hermitianPart`. -/
theorem isSemiDissipative_neg_iff (B : H →L[ℂ] H) :
    (-B).IsSemiDissipative ↔ 0 ≤ B.hermitianPart := by
  rw [isSemiDissipative_def, hermitianPart_neg, ← sub_nonneg, zero_sub, neg_neg,
    ← sub_nonneg, sub_zero]

/-- `0 ≤ B.hermitianPart` holds if and only if `0 ≤ (⟪B x, x⟫_ℂ).re` for all `x`. -/
theorem hermitianPart_nonneg_iff (B : H →L[ℂ] H) :
    0 ≤ B.hermitianPart ↔ ∀ x : H, 0 ≤ (⟪B x, x⟫_ℂ).re := by
  rw [← isSemiDissipative_neg_iff, isSemiDissipative_iff]
  simp only [neg_apply, inner_neg_left, Complex.neg_re, neg_nonpos]

end SemiDissipative

/-! ### Hypocoercivity, HC-Gram operators, and HC-index -/

section HypocoerciveDefs

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- A bounded operator `B : H →L[ℂ] H` is *hypocoercive* if the solution operator `exp (-t B)`
decays uniformly exponentially as `t → ∞`: there exist `C ≥ 1` and `λ > 0` such that
`‖exp (-t B) x‖ ≤ C * exp (-λ t) * ‖x‖` for all `t ≥ 0` and `x ∈ H`. -/
def IsHypocoercive (B : H →L[ℂ] H) : Prop :=
  ∃ C : ℝ, 1 ≤ C ∧ ∃ lam : ℝ, 0 < lam ∧
    ∀ t : ℝ, 0 ≤ t → ∀ x : H, ‖NormedSpace.exp (-(t : ℂ) • B) x‖ ≤ C * Real.exp (-lam * t) * ‖x‖

/-- Definitional expansion of `ContinuousLinearMap.IsHypocoercive`. -/
theorem isHypocoercive_def (B : H →L[ℂ] H) :
    B.IsHypocoercive =
      (∃ C : ℝ, 1 ≤ C ∧ ∃ lam : ℝ, 0 < lam ∧
        ∀ t : ℝ, 0 ≤ t → ∀ x : H,
          ‖NormedSpace.exp (-(t : ℂ) • B) x‖ ≤ C * Real.exp (-lam * t) * ‖x‖) := by
  rw [IsHypocoercive]

/-- Vector-norm characterization of `IsHypocoercive`. -/
theorem isHypocoercive_iff (B : H →L[ℂ] H) :
    B.IsHypocoercive ↔
      ∃ C : ℝ, 1 ≤ C ∧ ∃ lam : ℝ, 0 < lam ∧
        ∀ t : ℝ, 0 ≤ t → ∀ x : H,
          ‖NormedSpace.exp (-(t : ℂ) • B) x‖ ≤ C * Real.exp (-lam * t) * ‖x‖ := by
  rw [isHypocoercive_def]

/-- Operator-norm characterization of `IsHypocoercive`. -/
theorem isHypocoercive_iff_norm_exp_le (B : H →L[ℂ] H) :
    B.IsHypocoercive ↔
      ∃ C : ℝ, 1 ≤ C ∧ ∃ lam : ℝ, 0 < lam ∧
        ∀ t : ℝ, 0 ≤ t → ‖NormedSpace.exp (-(t : ℂ) • B)‖ ≤ C * Real.exp (-lam * t) := by
  rw [isHypocoercive_iff]
  constructor
  · rintro ⟨C, hC, lam, hlam, h⟩
    refine ⟨C, hC, lam, hlam, fun t ht ↦ ?_⟩
    exact opNorm_le_bound _ (mul_nonneg (zero_le_one.trans hC) (Real.exp_pos _).le) (h t ht)
  · rintro ⟨C, hC, lam, hlam, h⟩
    refine ⟨C, hC, lam, hlam, fun t ht x ↦ ?_⟩
    exact (le_opNorm _ x).trans (mul_le_mul_of_nonneg_right (h t ht) (norm_nonneg x))

/-- The `m`-th hypocoercivity Gram operator $\sum_{j=0}^{m} (B^*)^j B_H B^j$. -/
def hcGram (B : H →L[ℂ] H) (m : ℕ) : H →L[ℂ] H :=
  ∑ j ∈ Finset.range (m + 1), (B.adjoint ^ j) ∘L B.hermitianPart ∘L (B ^ j)

/-- Definitional expansion of `ContinuousLinearMap.hcGram`. -/
theorem hcGram_def (B : H →L[ℂ] H) (m : ℕ) :
    B.hcGram m = ∑ j ∈ Finset.range (m + 1), (B.adjoint ^ j) ∘L B.hermitianPart ∘L (B ^ j) := by
  rw [hcGram]

@[simp]
theorem hcGram_zero (B : H →L[ℂ] H) : B.hcGram 0 = B.hermitianPart := by
  rw [hcGram_def]
  simp [one_def]

@[simp]
theorem hcGram_succ (B : H →L[ℂ] H) (m : ℕ) :
    B.hcGram (m + 1) = B.hcGram m + (B.adjoint ^ (m + 1)) ∘L B.hermitianPart ∘L (B ^ (m + 1)) := by
  rw [hcGram_def, hcGram_def, Finset.sum_range_succ]

theorem isSelfAdjoint_hcGram (B : H →L[ℂ] H) (m : ℕ) : IsSelfAdjoint (B.hcGram m) := by
  rw [hcGram_def, IsSelfAdjoint, star_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hmul : (B.adjoint ^ j) ∘L B.hermitianPart ∘L (B ^ j) =
      (star B ^ j) * B.hermitianPart * (B ^ j) := by
    rw [← star_eq_adjoint, mul_def, mul_def, comp_assoc]
  rw [hmul, star_mul, star_mul, star_pow, B.isSelfAdjoint_hermitianPart.star_eq,
    star_pow, star_star, mul_assoc]

@[simp]
theorem re_inner_hcGram_apply_self (B : H →L[ℂ] H) (m : ℕ) (x : H) :
    (⟪B.hcGram m x, x⟫_ℂ).re =
      ∑ j ∈ Finset.range (m + 1), (⟪B.hermitianPart ((B ^ j) x), (B ^ j) x⟫_ℂ).re := by
  rw [hcGram_def, sum_apply, sum_inner, Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hpow : (B ^ j).adjoint = B.adjoint ^ j := by
    rw [← star_eq_adjoint, ← star_eq_adjoint, star_pow]
  rw [comp_apply, comp_apply, ← hpow, adjoint_inner_left]

theorem hcGram_nonneg {B : H →L[ℂ] H} (hB : 0 ≤ B.hermitianPart) (m : ℕ) : 0 ≤ B.hcGram m := by
  refine nonneg_iff_isPositive.mpr (isPositive_of_lowerFormBoundOn_top
    (B.isSelfAdjoint_hcGram m).isSymmetric ?_)
  rw [lowerFormBoundOn_iff]
  intro x _
  rw [zero_mul, RCLike.re_to_complex, re_inner_hcGram_apply_self]
  exact Finset.sum_nonneg fun j _ ↦ by
    simpa using (nonneg_iff_isPositive.mp hB).re_inner_nonneg_left ((B ^ j) x)

theorem hcGram_mono {B : H →L[ℂ] H} (hB : 0 ≤ B.hermitianPart) {k m : ℕ} (hkm : k ≤ m) :
    B.hcGram k ≤ B.hcGram m := by
  rw [← sub_nonneg]
  refine nonneg_iff_isPositive.mpr (isPositive_of_lowerFormBoundOn_top
    ((B.isSelfAdjoint_hcGram m).sub (B.isSelfAdjoint_hcGram k)).isSymmetric ?_)
  rw [lowerFormBoundOn_iff]
  intro x _
  rw [zero_mul, RCLike.re_to_complex, sub_apply, inner_sub_left, Complex.sub_re,
    re_inner_hcGram_apply_self, re_inner_hcGram_apply_self, sub_nonneg]
  refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.add_le_add_right hkm 1)) ?_
  intro j _ _
  simpa using (nonneg_iff_isPositive.mp hB).re_inner_nonneg_left ((B ^ j) x)

/-- Quadratic-form characterization of uniform coercivity `κ • 1 ≤ A` for a self-adjoint
operator `A`. -/
theorem smul_one_le_iff_of_isSelfAdjoint {A : H →L[ℂ] H} (hA : IsSelfAdjoint A) (κ : ℝ) :
    (κ : ℂ) • (1 : H →L[ℂ] H) ≤ A ↔ ∀ x : H, κ * ‖x‖ ^ 2 ≤ (⟪A x, x⟫_ℂ).re := by
  have hsa : IsSelfAdjoint ((κ : ℂ) • (1 : H →L[ℂ] H)) := by
    rw [IsSelfAdjoint, star_smul, star_one, Complex.star_def, Complex.conj_ofReal]
  have heval : ∀ x : H,
      (⟪(A - (κ : ℂ) • (1 : H →L[ℂ] H)) x, x⟫_ℂ).re = (⟪A x, x⟫_ℂ).re - κ * ‖x‖ ^ 2 := fun x ↦ by
    have hx : (⟪x, x⟫_ℂ).re = ‖x‖ ^ 2 := by
      rw [← RCLike.re_to_complex, inner_self_eq_norm_sq (𝕜 := ℂ)]
    rw [sub_apply, inner_sub_left, smul_apply, one_apply_eq_self, inner_smul_left,
      Complex.conj_ofReal, Complex.sub_re, Complex.re_ofReal_mul, hx]
  constructor
  · intro h x
    rw [← sub_nonneg] at h
    have hp := (nonneg_iff_isPositive.mp h).re_inner_nonneg_left x
    rw [RCLike.re_to_complex, heval x, sub_nonneg] at hp
    exact hp
  · intro h
    rw [← sub_nonneg]
    refine nonneg_iff_isPositive.mpr
      (isPositive_of_lowerFormBoundOn_top (hA.sub hsa).isSymmetric ?_)
    rw [lowerFormBoundOn_iff]
    intro x _
    rw [zero_mul, RCLike.re_to_complex, heval x, sub_nonneg]
    exact h x

private lemma nonneg_ofReal_smul_one {κ : ℝ} (hκ : 0 ≤ κ) :
    (0 : H →L[ℂ] H) ≤ (κ : ℂ) • (1 : H →L[ℂ] H) := by
  have hsa : IsSelfAdjoint ((κ : ℂ) • (1 : H →L[ℂ] H)) := by
    rw [IsSelfAdjoint, star_smul, star_one, Complex.star_def, Complex.conj_ofReal]
  refine nonneg_iff_isPositive.mpr (isPositive_of_lowerFormBoundOn_top hsa.isSymmetric ?_)
  rw [lowerFormBoundOn_iff]
  intro x _
  rw [zero_mul, RCLike.re_to_complex, smul_apply, one_apply_eq_self, inner_smul_left,
    Complex.conj_ofReal, Complex.re_ofReal_mul, ← RCLike.re_to_complex,
    inner_self_eq_norm_sq (𝕜 := ℂ)]
  exact mul_nonneg hκ (sq_nonneg _)

/-- `m` is the *hypocoercivity index (HC-index)* of `B` if `-B` is semi-dissipative (`0 ≤ B_H`)
and `m` is the smallest integer such that `hcGram B m ≥ κ • 1` for some `κ > 0`. -/
def HasHCIndex (B : H →L[ℂ] H) (m : ℕ) : Prop :=
  (-B).IsSemiDissipative ∧
    (∃ κ : ℝ, 0 < κ ∧ (κ : ℂ) • (1 : H →L[ℂ] H) ≤ B.hcGram m) ∧
    (∀ k < m, ¬ ∃ κ : ℝ, 0 < κ ∧ (κ : ℂ) • (1 : H →L[ℂ] H) ≤ B.hcGram k)

/-- Definitional expansion of `ContinuousLinearMap.HasHCIndex`. -/
theorem hasHCIndex_def (B : H →L[ℂ] H) (m : ℕ) :
    B.HasHCIndex m =
      ((-B).IsSemiDissipative ∧
        (∃ κ : ℝ, 0 < κ ∧ (κ : ℂ) • (1 : H →L[ℂ] H) ≤ B.hcGram m) ∧
        (∀ k < m, ¬ ∃ κ : ℝ, 0 < κ ∧ (κ : ℂ) • (1 : H →L[ℂ] H) ≤ B.hcGram k)) := by
  rw [HasHCIndex]

@[simp]
theorem hasHCIndex_iff (B : H →L[ℂ] H) (m : ℕ) :
    B.HasHCIndex m ↔
      0 ≤ B.hermitianPart ∧
        (∃ κ : ℝ, 0 < κ ∧ (κ : ℂ) • (1 : H →L[ℂ] H) ≤ B.hcGram m) ∧
        (∀ k < m, ¬ ∃ κ : ℝ, 0 < κ ∧ (κ : ℂ) • (1 : H →L[ℂ] H) ≤ B.hcGram k) := by
  rw [hasHCIndex_def, isSemiDissipative_neg_iff]

theorem HasHCIndex.isSemiDissipative_neg {B : H →L[ℂ] H} {m : ℕ} (hm : B.HasHCIndex m) :
    (-B).IsSemiDissipative :=
  ((hasHCIndex_def B m) ▸ hm).1

theorem HasHCIndex.hermitianPart_nonneg {B : H →L[ℂ] H} {m : ℕ} (hm : B.HasHCIndex m) :
    0 ≤ B.hermitianPart :=
  (isSemiDissipative_neg_iff B).mp hm.isSemiDissipative_neg

theorem HasHCIndex.unique {B : H →L[ℂ] H} {m₁ m₂ : ℕ}
    (h₁ : B.HasHCIndex m₁) (h₂ : B.HasHCIndex m₂) : m₁ = m₂ := by
  rw [hasHCIndex_def] at h₁ h₂
  rcases lt_trichotomy m₁ m₂ with hlt | rfl | hgt
  · exact absurd h₁.2.1 (h₂.2.2 m₁ hlt)
  · rfl
  · exact absurd h₂.2.1 (h₁.2.2 m₂ hgt)

theorem HasHCIndex.nontrivial_of_pos {B : H →L[ℂ] H} {m : ℕ} (hm : B.HasHCIndex m) (hpos : 0 < m) :
    Nontrivial H := by
  by_contra hsub
  rw [not_nontrivial_iff_subsingleton] at hsub
  rw [hasHCIndex_def] at hm
  refine hm.2.2 0 hpos ⟨1, zero_lt_one, ?_⟩
  rw [smul_one_le_iff_of_isSelfAdjoint (B.isSelfAdjoint_hcGram 0)]
  intro x
  rw [Subsingleton.elim x 0]
  simp

theorem hasHCIndex_zero_iff (B : H →L[ℂ] H) :
    B.HasHCIndex 0 ↔ ∃ κ : ℝ, 0 < κ ∧ (κ : ℂ) • (1 : H →L[ℂ] H) ≤ B.hermitianPart := by
  rw [hasHCIndex_iff, hcGram_zero]
  constructor
  · rintro ⟨_, hκ, _⟩; exact hκ
  · rintro ⟨κ, hκ_pos, hκ⟩
    exact ⟨(nonneg_ofReal_smul_one hκ_pos.le).trans hκ, ⟨κ, hκ_pos, hκ⟩,
      fun k hk ↦ (Nat.not_lt_zero k hk).elim⟩

theorem exists_hasHCIndex_iff_exists_coercive {B : H →L[ℂ] H} (hB : (-B).IsSemiDissipative) :
    (∃ m : ℕ, B.HasHCIndex m) ↔
      ∃ m : ℕ, ∃ κ : ℝ, 0 < κ ∧ (κ : ℂ) • (1 : H →L[ℂ] H) ≤ B.hcGram m := by
  classical
  constructor
  · rintro ⟨m, hm⟩
    rw [hasHCIndex_def] at hm
    exact ⟨m, hm.2.1⟩
  · intro h
    let m := Nat.find h
    refine ⟨m, ?_⟩
    rw [hasHCIndex_def]
    exact ⟨hB, Nat.find_spec h, fun k hk ↦ Nat.find_min h hk⟩

end HypocoerciveDefs

/-! ### Semigroup and spectral characterizations -/

section SpectralCharacterization

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma restrictScalars_exp_real (A : H →L[ℂ] H) (t : ℝ) :
    NormedSpace.exp (t • A.restrictScalars ℝ) =
      (NormedSpace.exp ((t : ℂ) • A)).restrictScalars ℝ := by
  let _i : Module ℚ H := Module.compHom H (algebraMap ℚ ℂ)
  let +nondep : NormedAlgebra ℚ (H →L[ℂ] H) := .restrictScalars ℚ ℂ _
  let +nondep : NormedAlgebra ℚ (H →L[ℝ] H) := .restrictScalars ℚ ℝ _
  let φ : (H →L[ℂ] H) →+* (H →L[ℝ] H) :=
    { toFun := fun C ↦ C.restrictScalars ℝ
      map_one' := by ext x; rfl
      map_mul' := by intro C D; ext x; rfl
      map_zero' := by ext x; rfl
      map_add' := by intro C D; ext x; rfl }
  have hφ : Continuous φ := by
    change Continuous (fun C : H →L[ℂ] H ↦ C.restrictScalars ℝ)
    exact (ContinuousLinearMap.restrictScalarsIsometry ℂ H H ℝ ℝ).continuous
  have h := NormedSpace.map_exp φ hφ ((t : ℂ) • A)
  have hsmul : φ ((t : ℂ) • A) = t • φ A := by ext x; rfl
  rw [hsmul] at h
  exact h.symm

private lemma ofBounded_neg_isComplexLinear (B : H →L[ℂ] H) :
    (StronglyContinuousSemigroup.ofBounded ((-B).restrictScalars ℝ)).IsComplexLinear := by
  rw [StronglyContinuousSemigroup.isComplexLinear_iff]
  intro t c x
  rw [StronglyContinuousSemigroup.ofBounded_apply, restrictScalars_exp_real]
  exact (NormedSpace.exp (((t : ℝ) : ℂ) • (-B))).map_smul c x

private lemma ofBounded_neg_complexLinearOperator (B : H →L[ℂ] H) (t : ℝ≥0) :
    (StronglyContinuousSemigroup.ofBounded ((-B).restrictScalars ℝ)).complexLinearOperator
      (ofBounded_neg_isComplexLinear B) t = NormedSpace.exp (-((t : ℝ) : ℂ) • B) := by
  ext x
  rw [StronglyContinuousSemigroup.complexLinearOperator_apply,
    StronglyContinuousSemigroup.ofBounded_apply, restrictScalars_exp_real]
  simp only [coe_restrictScalars', smul_neg, ← neg_smul]

/-- `B` is hypocoercive if and only if the `C₀`-semigroup generated by `-B` is uniformly
exponentially stable. -/
theorem isHypocoercive_iff_isUniformlyExponentiallyStable (B : H →L[ℂ] H) :
    B.IsHypocoercive ↔
      (StronglyContinuousSemigroup.ofBounded
        ((-B).restrictScalars ℝ)).IsUniformlyExponentiallyStable := by
  set S := StronglyContinuousSemigroup.ofBounded ((-B).restrictScalars ℝ)
  rw [StronglyContinuousSemigroup.isUniformlyExponentiallyStable_iff, isHypocoercive_iff]
  constructor
  · rintro ⟨C, hC, lam, hlam, h⟩
    refine ⟨lam, hlam, C, StronglyContinuousSemigroup.hasGrowthBound_of_bound hC fun t ht ↦ ?_⟩
    rw [StronglyContinuousSemigroup.ofBounded_realOperator_of_nonneg _ ht, restrictScalars_exp_real]
    refine opNorm_le_bound _ (mul_nonneg (zero_le_one.trans hC) (Real.exp_pos _).le) fun x ↦ ?_
    simpa only [coe_restrictScalars', smul_neg, ← neg_smul] using h t ht x
  · rintro ⟨lam, hlam, C, hb⟩
    refine ⟨max C 1, le_max_right C 1, lam, hlam, fun t ht x ↦ ?_⟩
    have h1 := hb.bound t ht
    rw [StronglyContinuousSemigroup.ofBounded_realOperator_of_nonneg _ ht,
      restrictScalars_exp_real, smul_neg, ← neg_smul] at h1
    have h2 : ‖NormedSpace.exp (-(t : ℂ) • B)‖ ≤ C * Real.exp (-lam * t) := by
      refine opNorm_le_bound _ ((norm_nonneg _).trans h1) fun y ↦ ?_
      have hy := ContinuousLinearMap.le_opNorm
        ((NormedSpace.exp ((t : ℂ) • (-B))).restrictScalars ℝ) y
      simp only [coe_restrictScalars', smul_neg, ← neg_smul] at hy
      exact hy.trans (mul_le_mul_of_nonneg_right h1 (norm_nonneg y))
    exact (ContinuousLinearMap.le_opNorm _ x).trans <|
      mul_le_mul_of_nonneg_right (h2.trans <|
        mul_le_mul_of_nonneg_right (le_max_left C 1) (Real.exp_pos _).le) (norm_nonneg x)

/-- If `‖exp (-t₀ B)‖ < 1` for some `t₀ > 0`, then `B` is hypocoercive. -/
theorem isHypocoercive_of_exists_norm_exp_lt_one {B : H →L[ℂ] H}
    (h : ∃ t₀ : ℝ, 0 < t₀ ∧ ‖NormedSpace.exp (-(t₀ : ℂ) • B)‖ < 1) : B.IsHypocoercive := by
  obtain ⟨t₀, ht₀, hlt⟩ := h
  rw [isHypocoercive_iff_isUniformlyExponentiallyStable]
  let t' : ℝ≥0 := ⟨t₀, ht₀.le⟩
  refine StronglyContinuousSemigroup.isUniformlyExponentiallyStable_of_exists_norm_lt_one
    ⟨t', ht₀, ?_⟩
  rw [StronglyContinuousSemigroup.ofBounded_apply, restrictScalars_exp_real]
  refine (opNorm_le_bound _ (norm_nonneg (NormedSpace.exp (-(t₀ : ℂ) • B))) fun x ↦ ?_).trans_lt hlt
  have hcoe : ((t' : ℝ) : ℂ) = (t₀ : ℂ) := rfl
  simpa only [coe_restrictScalars', smul_neg, ← neg_smul, hcoe] using
    (NormedSpace.exp (-(t₀ : ℂ) • B)).le_opNorm x

private lemma holoCalc_univ_exp_eq (T : H →L[ℂ] H) :
    holoCalc Set.univ Complex.exp T = NormedSpace.exp T := by
  have hhas : HasSum (fun n : ℕ ↦ ((Nat.factorial n : ℂ)⁻¹) • T ^ n) (NormedSpace.exp T) := by
    let +nondep : NormedAlgebra ℚ (H →L[ℂ] H) := .restrictScalars ℚ ℂ _
    have h := NormedSpace.expSeries_hasSum_exp_of_mem_ball (𝕂 := ℂ) T
      ((NormedSpace.expSeries_radius_eq_top ℂ (H →L[ℂ] H)).symm ▸ edist_lt_top T 0)
    simpa only [NormedSpace.expSeries_apply_eq] using h
  have hTR : spectrum ℂ T ⊆ Metric.ball (0 : ℂ) (‖T‖ + 1) := by
    intro z hz
    rw [Metric.mem_ball, dist_zero_right]
    exact (_root_.spectrum.norm_le_norm_of_mem hz).trans_lt (lt_add_one ‖T‖)
  have hholo := holoCalc_hasSum_pow (U := Set.univ) (R := ‖T‖ + 1) (φ := Complex.exp)
    (c := fun n ↦ (Nat.factorial n : ℂ)⁻¹) (T := T) isOpen_univ (Set.subset_univ _)
    hTR Complex.differentiable_exp.differentiableOn
    fun z _ ↦ by
      have hz := NormedSpace.expSeries_hasSum_exp_of_mem_ball (𝕂 := ℂ) z
        ((NormedSpace.expSeries_radius_eq_top ℂ ℂ).symm ▸ edist_lt_top z 0)
      simpa only [NormedSpace.expSeries_apply_eq, smul_eq_mul, Complex.exp_eq_exp_ℂ] using hz
  exact hholo.unique hhas

/-- **Spectral characterization of hypocoercivity**: `B : H →L[ℂ] H` is hypocoercive if and only
if `spectrum ℂ (-B)` lies in the open left half-plane `{z : ℂ | z.re < 0}`. -/
theorem isHypocoercive_iff_spectrum_neg_subset_leftHalfPlane (B : H →L[ℂ] H) :
    B.IsHypocoercive ↔ ∀ z ∈ spectrum ℂ (-B), z.re < 0 := by
  set S := StronglyContinuousSemigroup.ofBounded ((-B).restrictScalars ℝ)
  have hS := ofBounded_neg_isComplexLinear B
  rw [isHypocoercive_iff_isUniformlyExponentiallyStable,
    S.isUniformlyExponentiallyStable_iff_spectralRadius_lt_one hS,
    ofBounded_neg_complexLinearOperator]
  simp only [NNReal.coe_one, Complex.ofReal_one, one_smul, neg_smul]
  have hspec : spectrum ℂ (NormedSpace.exp (-B)) = Complex.exp '' spectrum ℂ (-B) := by
    rw [← holoCalc_univ_exp_eq (-B)]
    exact spectrum_holoCalc isOpen_univ (Set.subset_univ _)
      Complex.differentiable_exp.differentiableOn
  rcases subsingleton_or_nontrivial H with hsub | hnt
  · have hemp : spectrum ℂ (-B) = ∅ := _root_.spectrum.of_subsingleton (a := -B)
    have hrad : spectralRadius ℂ (NormedSpace.exp (-B)) = 0 := by
      rw [_root_.spectralRadius_eq_of_unital, _root_.spectrum.of_subsingleton]
      simp
    rw [hemp, hrad]
    simp
  · constructor
    · intro hlt z hz
      have hexp : Complex.exp z ∈ spectrum ℂ (NormedSpace.exp (-B)) := by
        rw [hspec]; exact ⟨z, hz, rfl⟩
      have hle : (‖Complex.exp z‖₊ : ℝ≥0∞) ≤ spectralRadius ℂ (NormedSpace.exp (-B)) := by
        by_contra hnot
        exact hexp (_root_.spectrum.mem_resolventSet_of_spectralRadius_lt (not_le.mp hnot))
      have hnorm_lt : ‖Complex.exp z‖ < 1 := by
        have hlt' : (‖Complex.exp z‖₊ : ℝ≥0∞) < (1 : ℝ≥0∞) := hle.trans_lt hlt
        exact_mod_cast hlt'
      rwa [Complex.norm_exp, Real.exp_lt_one_iff] at hnorm_lt
    · intro hre
      obtain ⟨w, hw, hw_rad⟩ :=
        spectrum.exists_eNorm_eq_spectralRadius (NormedSpace.exp (-B))
      rw [← hw_rad]
      rw [hspec] at hw
      obtain ⟨z, hz, rfl⟩ := hw
      have hnorm_lt : ‖Complex.exp z‖ < 1 := by
        rw [Complex.norm_exp, Real.exp_lt_one_iff]
        exact hre z hz
      rw [← ENNReal.coe_one, eNorm_lt_coe]
      exact_mod_cast hnorm_lt

/-- Every hypocoercive operator `B : H →L[ℂ] H` is invertible (`IsUnit B`). -/
theorem IsHypocoercive.isUnit {B : H →L[ℂ] H} (hB : B.IsHypocoercive) : IsUnit B := by
  have hnot : (0 : ℂ) ∉ spectrum ℂ (-B) := fun h0 ↦ by
    have hre := (isHypocoercive_iff_spectrum_neg_subset_leftHalfPlane B).mp hB 0 h0
    simp at hre
  rw [_root_.spectrum.notMem_iff, Algebra.algebraMap_eq_smul_one, zero_smul, zero_sub] at hnot
  simpa using hnot

end SpectralCharacterization

/-! ### Energy dissipation identity, contractivity, and finite HC-index -/

section EnergyIdentity

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma hasDerivAt_exp_neg_smul_apply (B : H →L[ℂ] H) (x : H) (s : ℝ) :
    HasDerivAt (fun u : ℝ ↦ NormedSpace.exp (-(u : ℂ) • B) x)
      (-B (NormedSpace.exp (-(s : ℂ) • B) x)) s := by
  let _i : Module ℚ H := Module.compHom H (algebraMap ℚ ℂ)
  let +nondep : NormedAlgebra ℚ (H →L[ℂ] H) := .restrictScalars ℚ ℂ _
  let +nondep : NormedAlgebra ℚ (H →L[ℝ] H) := .restrictScalars ℚ ℝ _
  have h1 := _root_.hasDerivAt_exp_smul_const ((-B).restrictScalars ℝ) s
  have h2 := h1.clm_apply (hasDerivAt_const s x)
  have hcomm : NormedSpace.exp (s • (-B).restrictScalars ℝ) * (-B).restrictScalars ℝ =
      (-B).restrictScalars ℝ * NormedSpace.exp (s • (-B).restrictScalars ℝ) :=
    ((Commute.refl ((-B).restrictScalars ℝ)).smul_left s).exp_left
  have heq : (fun u : ℝ ↦ NormedSpace.exp (u • (-B).restrictScalars ℝ) x) =
      fun u : ℝ ↦ NormedSpace.exp (-(u : ℂ) • B) x := by
    ext u
    rw [restrictScalars_exp_real]
    simp only [coe_restrictScalars', smul_neg, ← neg_smul]
  have hval : (NormedSpace.exp (s • (-B).restrictScalars ℝ) * (-B).restrictScalars ℝ) x +
        NormedSpace.exp (s • (-B).restrictScalars ℝ) 0 =
      -B (NormedSpace.exp (-(s : ℂ) • B) x) := by
    rw [map_zero, add_zero, hcomm]
    change (-B) ((NormedSpace.exp (s • (-B).restrictScalars ℝ)) x) = _
    rw [restrictScalars_exp_real, coe_restrictScalars', smul_neg, ← neg_smul, neg_apply]
  rw [heq, hval] at h2
  exact h2

/-- Derivative of `s ↦ ‖exp (-s B) x‖ ^ 2` at `s : ℝ` is
`-2 * (⟪B.hermitianPart (exp (-s B) x), exp (-s B) x⟫_ℂ).re`. -/
theorem hasDerivAt_norm_exp_neg_smul_sq (B : H →L[ℂ] H) (x : H) (s : ℝ) :
    HasDerivAt (fun u : ℝ ↦ ‖NormedSpace.exp (-(u : ℂ) • B) x‖ ^ 2)
      (-2 * (⟪B.hermitianPart (NormedSpace.exp (-(s : ℂ) • B) x),
        NormedSpace.exp (-(s : ℂ) • B) x⟫_ℂ).re) s := by
  let y : ℝ → H := fun u ↦ NormedSpace.exp (-(u : ℂ) • B) x
  have hy := hasDerivAt_exp_neg_smul_apply B x s
  have hin := hy.inner ℂ hy
  have hre := Complex.reCLM.hasFDerivAt.comp_hasDerivAt s hin
  have hfn : (Complex.reCLM ∘ fun u : ℝ ↦ ⟪y u, y u⟫_ℂ) = fun u : ℝ ↦ ‖y u‖ ^ 2 := by
    ext u
    exact inner_self_eq_norm_sq (𝕜 := ℂ) (y u)
  have hd : Complex.reCLM (⟪y s, -B (y s)⟫_ℂ + ⟪-B (y s), y s⟫_ℂ) =
      -2 * (⟪B.hermitianPart (y s), y s⟫_ℂ).re := by
    rw [Complex.reCLM_apply, Complex.add_re, inner_neg_right, inner_neg_left,
      Complex.neg_re, Complex.neg_re]
    have hre1 : (⟪B (y s), y s⟫_ℂ).re = (⟪B.hermitianPart (y s), y s⟫_ℂ).re := by
      simpa only [RCLike.re_to_complex] using (re_inner_hermitianPart_apply_self B (y s)).symm
    have hre2 : (⟪y s, B (y s)⟫_ℂ).re = (⟪B (y s), y s⟫_ℂ).re := by
      rw [← inner_conj_symm (𝕜 := ℂ) (B (y s)) (y s), Complex.conj_re]
    rw [hre2, hre1]
    ring
  rw [hfn, hd] at hre
  exact hre

/-- Continuity of `u ↦ exp (-u B) x` for `u : ℝ`. -/
theorem continuous_exp_neg_smul_apply (B : H →L[ℂ] H) (x : H) :
    Continuous fun u : ℝ ↦ NormedSpace.exp (-(u : ℂ) • B) x :=
  continuous_iff_continuousAt.mpr fun u ↦ (hasDerivAt_exp_neg_smul_apply B x u).continuousAt

/-- When `0 ≤ B.hermitianPart` (i.e. `-B` is semi-dissipative), `CFC.sqrt B.hermitianPart`
computes the quadratic form `‖√B_H v‖ ^ 2 = Re ⟪B_H v, v⟫`. -/
theorem norm_sqrt_hermitianPart_sq {B : H →L[ℂ] H} (hB : 0 ≤ B.hermitianPart) (v : H) :
    ‖CFC.sqrt B.hermitianPart v‖ ^ 2 = (⟪B.hermitianPart v, v⟫_ℂ).re := by
  set R := CFC.sqrt B.hermitianPart
  have hR_sa : IsSelfAdjoint R := (CFC.sqrt_nonneg B.hermitianPart).isSelfAdjoint
  have hRR : R ∘L R = B.hermitianPart := by
    rw [← mul_def]
    exact CFC.sqrt_mul_sqrt_self B.hermitianPart hB
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ) (R v)]
  have h2 : ⟪R v, R v⟫_ℂ = ⟪B.hermitianPart v, v⟫_ℂ := by
    calc ⟪R v, R v⟫_ℂ
        = ⟪R.adjoint (R v), v⟫_ℂ := (adjoint_inner_left R v (R v)).symm
      _ = ⟪(R ∘L R) v, v⟫_ℂ := by rw [← star_eq_adjoint, hR_sa.star_eq]; rfl
      _ = ⟪B.hermitianPart v, v⟫_ℂ := by rw [hRR]
  rw [h2, RCLike.re_to_complex]

/-- **Energy dissipation identity**: if `-B` is semi-dissipative (`0 ≤ B_H`), then for all
`t : ℝ` and `x : H`,
`‖x‖ ^ 2 - ‖exp (-t B) x‖ ^ 2 = 2 * ∫ s in 0..t, ‖CFC.sqrt B.hermitianPart (exp (-s B) x)‖ ^ 2`. -/
theorem norm_sq_sub_norm_exp_sq_eq_integral {B : H →L[ℂ] H} (hB : 0 ≤ B.hermitianPart)
    (t : ℝ) (x : H) :
    ‖x‖ ^ 2 - ‖NormedSpace.exp (-(t : ℂ) • B) x‖ ^ 2 =
      2 * ∫ s in (0 : ℝ)..t,
        ‖CFC.sqrt B.hermitianPart (NormedSpace.exp (-(s : ℂ) • B) x)‖ ^ 2 := by
  have hcont : Continuous fun s : ℝ ↦
      -2 * ‖CFC.sqrt B.hermitianPart (NormedSpace.exp (-(s : ℂ) • B) x)‖ ^ 2 :=
    continuous_const.mul
      (((CFC.sqrt B.hermitianPart).continuous.comp (continuous_exp_neg_smul_apply B x)).norm.pow 2)
  have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) t,
      HasDerivAt (fun u : ℝ ↦ ‖NormedSpace.exp (-(u : ℂ) • B) x‖ ^ 2)
        (-2 * ‖CFC.sqrt B.hermitianPart (NormedSpace.exp (-(s : ℂ) • B) x)‖ ^ 2) s := fun s _ ↦ by
    rw [norm_sqrt_hermitianPart_sq hB]
    exact hasDerivAt_norm_exp_neg_smul_sq B x s
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 t)
  simp only [Complex.ofReal_zero, neg_zero, zero_smul, NormedSpace.exp_zero,
    ContinuousLinearMap.one_def, id_apply] at hint
  rw [intervalIntegral.integral_const_mul] at hint
  linarith

/-- Every semi-dissipative operator generates a contraction semigroup: `‖exp (-t B)‖ ≤ 1` for
`t ≥ 0` when `(-B).IsSemiDissipative`. -/
theorem norm_exp_le_one_of_isSemiDissipative {B : H →L[ℂ] H} (hB : (-B).IsSemiDissipative)
    {t : ℝ} (ht : 0 ≤ t) :
    ‖NormedSpace.exp (-(t : ℂ) • B)‖ ≤ 1 := by
  have hB0 : 0 ≤ B.hermitianPart := (isSemiDissipative_neg_iff B).mp hB
  refine opNorm_le_bound _ zero_le_one fun x ↦ ?_
  rw [one_mul]
  have hid := norm_sq_sub_norm_exp_sq_eq_integral hB0 t x
  have hint_nn : 0 ≤ ∫ s in (0 : ℝ)..t,
      ‖CFC.sqrt B.hermitianPart (NormedSpace.exp (-(s : ℂ) • B) x)‖ ^ 2 :=
    intervalIntegral.integral_nonneg ht fun s _ ↦ sq_nonneg _
  have hsq : ‖NormedSpace.exp (-(t : ℂ) • B) x‖ ^ 2 ≤ ‖x‖ ^ 2 := by linarith
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Taylor remainder norm bound for `NormedSpace.exp (-(s : ℂ) • B)`. -/
theorem norm_exp_neg_smul_sub_taylor_le (B : H →L[ℂ] H) (m : ℕ) (s : ℝ) :
    ‖NormedSpace.exp (-(s : ℂ) • B) -
        ∑ k ∈ Finset.range m, (((-(s : ℂ)) ^ k / (Nat.factorial k : ℂ)) • B ^ k)‖ ≤
      (|s| * ‖B‖) ^ m / (Nat.factorial m : ℝ) * Real.exp (|s| * ‖B‖) := by
  let _i : Module ℚ H := Module.compHom H (algebraMap ℚ ℂ)
  let +nondep : NormedAlgebra ℚ (H →L[ℂ] H) := .restrictScalars ℚ ℂ _
  set T : H →L[ℂ] H := -(s : ℂ) • B
  set f : ℕ → H →L[ℂ] H := fun k ↦ ((Nat.factorial k : ℂ)⁻¹) • T ^ k
  have hf_eq : ∀ k : ℕ, f k = (((-(s : ℂ)) ^ k / (Nat.factorial k : ℂ)) • B ^ k) := fun k ↦ by
    simp only [f, T, smul_pow, smul_smul, div_eq_mul_inv, mul_comm]
  have hsum : Summable f := by
    have hs := NormedSpace.expSeries_summable_of_mem_ball (𝕂 := ℂ) T
      ((NormedSpace.expSeries_radius_eq_top ℂ (H →L[ℂ] H)).symm ▸ edist_lt_top T 0)
    simpa only [NormedSpace.expSeries_apply_eq] using hs
  have hexp : NormedSpace.exp T = ∑' k : ℕ, f k := by
    have hh := NormedSpace.expSeries_hasSum_exp_of_mem_ball (𝕂 := ℂ) T
      ((NormedSpace.expSeries_radius_eq_top ℂ (H →L[ℂ] H)).symm ▸ edist_lt_top T 0)
    simpa only [NormedSpace.expSeries_apply_eq] using hh.tsum_eq.symm
  have hsplit := hsum.sum_add_tsum_nat_add m
  have hdiff : NormedSpace.exp T - ∑ k ∈ Finset.range m, f k = ∑' k : ℕ, f (m + k) := by
    rw [hexp, ← hsplit, add_sub_cancel_left]
    refine tsum_congr fun k ↦ ?_
    rw [add_comm]
  have hT_norm : ‖T‖ ≤ |s| * ‖B‖ := by
    rw [show T = (-(s : ℂ)) • B from rfl, norm_smul, norm_neg, Complex.norm_real,
      Real.norm_eq_abs]
  have hbound : ∀ k : ℕ, ‖f (m + k)‖ ≤
      ((|s| * ‖B‖) ^ m / (Nat.factorial m : ℝ)) * ((|s| * ‖B‖) ^ k / (Nat.factorial k : ℝ)) :=
    fun k ↦ by
      have hfac : (Nat.factorial m : ℝ) * (Nat.factorial k : ℝ) ≤
          (Nat.factorial (m + k) : ℝ) := by
        have hch : Nat.factorial m * Nat.factorial k ≤ Nat.factorial (m + k) := by
          calc Nat.factorial m * Nat.factorial k
              = 1 * (Nat.factorial m * Nat.factorial k) := (one_mul _).symm
            _ ≤ (m + k).choose k * (Nat.factorial m * Nat.factorial k) :=
                Nat.mul_le_mul_right _ (Nat.choose_pos (Nat.le_add_left k m))
            _ = Nat.factorial (m + k) := by
                rw [← mul_assoc, Nat.add_choose_mul_factorial_mul_factorial]
        exact_mod_cast hch
      have hterm : ‖f (m + k)‖ ≤ (|s| * ‖B‖) ^ (m + k) / (Nat.factorial (m + k) : ℝ) := by
        rw [show f (m + k) = ((Nat.factorial (m + k) : ℂ)⁻¹) • T ^ (m + k) from rfl, norm_smul,
          norm_inv, Complex.norm_natCast, inv_mul_eq_div]
        refine div_le_div_of_nonneg_right ?_ (by positivity)
        rcases Nat.eq_zero_or_pos (m + k) with h0 | hpos
        · rw [h0, pow_zero, pow_zero, ContinuousLinearMap.one_def]
          exact ContinuousLinearMap.norm_id_le
        · exact (norm_pow_le' T hpos).trans (pow_le_pow_left₀ (norm_nonneg T) hT_norm (m + k))
      refine hterm.trans ?_
      have halg : (|s| * ‖B‖) ^ (m + k) / (Nat.factorial (m + k) : ℝ) ≤
          (|s| * ‖B‖) ^ m * (|s| * ‖B‖) ^ k /
            ((Nat.factorial m : ℝ) * (Nat.factorial k : ℝ)) := by
        rw [pow_add]
        exact div_le_div_of_nonneg_left (by positivity) (by positivity) hfac
      exact halg.trans_eq (mul_div_mul_comm _ _ _ _)
  have hreal_exp : HasSum (fun k : ℕ ↦ (|s| * ‖B‖) ^ k / (Nat.factorial k : ℝ))
      (Real.exp (|s| * ‖B‖)) := by
    have hre := NormedSpace.expSeries_hasSum_exp_of_mem_ball (𝕂 := ℝ) (|s| * ‖B‖)
      ((NormedSpace.expSeries_radius_eq_top ℝ ℝ).symm ▸ edist_lt_top _ 0)
    rw [← Real.exp_eq_exp_ℝ] at hre
    simpa only [NormedSpace.expSeries_apply_eq, smul_eq_mul, inv_mul_eq_div] using hre
  have hrhs_sum : Summable fun k : ℕ ↦
      ((|s| * ‖B‖) ^ m / (Nat.factorial m : ℝ)) * ((|s| * ‖B‖) ^ k / (Nat.factorial k : ℝ)) :=
    hreal_exp.summable.mul_left _
  have hnorm_sum : Summable fun k : ℕ ↦ ‖f (m + k)‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hbound hrhs_sum
  have hfinal : ‖NormedSpace.exp T - ∑ k ∈ Finset.range m, f k‖ ≤
      (|s| * ‖B‖) ^ m / (Nat.factorial m : ℝ) * Real.exp (|s| * ‖B‖) := by
    rw [hdiff]
    calc ‖∑' k : ℕ, f (m + k)‖
        ≤ ∑' k : ℕ, ‖f (m + k)‖ := norm_tsum_le_tsum_norm hnorm_sum
      _ ≤ ∑' k : ℕ,
            ((|s| * ‖B‖) ^ m / (Nat.factorial m : ℝ)) *
              ((|s| * ‖B‖) ^ k / (Nat.factorial k : ℝ)) :=
          hnorm_sum.tsum_le_tsum hbound hrhs_sum
      _ = (|s| * ‖B‖) ^ m / (Nat.factorial m : ℝ) * Real.exp (|s| * ‖B‖) := by
          rw [tsum_mul_left, hreal_exp.tsum_eq]
  simpa only [hf_eq] using hfinal

end EnergyIdentity

/-! ### Finite HC-index existence -/

section FiniteIndex

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma norm_add_sq_le_two_mul {E : Type*} [SeminormedAddCommGroup E] (u v : E) :
    ‖u + v‖ ^ 2 ≤ 2 * ‖u‖ ^ 2 + 2 * ‖v‖ ^ 2 := by
  have h1 := norm_add_le u v
  have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
  nlinarith [sq_nonneg (‖u‖ - ‖v‖)]

/-- If `hcGram B m` is not coercive for a semi-dissipative `-B`, then for every `ε > 0` there
exists a unit vector `x` with `∑_{j=0}^m ‖√B_H B^j x‖^2 < ε`. -/
theorem exists_unit_norm_re_inner_hcGram_lt {B : H →L[ℂ] H}
    (hB : 0 ≤ B.hermitianPart) {m : ℕ}
    (hnot : ¬ ∃ κ : ℝ, 0 < κ ∧ (κ : ℂ) • (1 : H →L[ℂ] H) ≤ B.hcGram m)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ x : H, ‖x‖ = 1 ∧
      ∑ j ∈ Finset.range (m + 1),
        ‖CFC.sqrt B.hermitianPart ((B ^ j) x)‖ ^ 2 < ε := by
  have hnot_eps : ¬ ((ε : ℂ) • (1 : H →L[ℂ] H) ≤ B.hcGram m) := fun hle ↦
    hnot ⟨ε, hε, hle⟩
  rw [smul_one_le_iff_of_isSelfAdjoint (B.isSelfAdjoint_hcGram m)] at hnot_eps
  push Not at hnot_eps
  obtain ⟨x₀, hx₀⟩ := hnot_eps
  have hnn : 0 ≤ (⟪B.hcGram m x₀, x₀⟫_ℂ).re := by
    simpa only [RCLike.re_to_complex] using
      (nonneg_iff_isPositive.mp (hcGram_nonneg hB m)).re_inner_nonneg_left x₀
  have hnorm_pos : 0 < ‖x₀‖ := by
    have hmul_pos : 0 < ε * ‖x₀‖ ^ 2 := hnn.trans_lt hx₀
    have hne : ‖x₀‖ ≠ 0 := by
      intro h0
      simp [h0] at hmul_pos
    exact lt_of_le_of_ne (norm_nonneg x₀) hne.symm
  set x : H := ((‖x₀‖⁻¹ : ℝ) : ℂ) • x₀
  have hx_norm : ‖x‖ = 1 := by
    rw [show x = ((‖x₀‖⁻¹ : ℝ) : ℂ) • x₀ from rfl, norm_smul, Complex.norm_real,
      Real.norm_of_nonneg (inv_nonneg.mpr hnorm_pos.le), inv_mul_cancel₀ hnorm_pos.ne']
  have hx_sum : ∑ j ∈ Finset.range (m + 1),
      ‖CFC.sqrt B.hermitianPart ((B ^ j) x)‖ ^ 2 < ε := by
    have hinner : (⟪B.hcGram m x, x⟫_ℂ).re =
        (‖x₀‖ ^ 2)⁻¹ * (⟪B.hcGram m x₀, x₀⟫_ℂ).re := by
      have hsc : B.hcGram m x = ((‖x₀‖⁻¹ : ℝ) : ℂ) • B.hcGram m x₀ := (B.hcGram m).map_smul _ _
      rw [hsc, inner_smul_left, inner_smul_right, Complex.conj_ofReal, ← mul_assoc,
        ← Complex.ofReal_mul, Complex.re_ofReal_mul]
      have hsq : ‖x₀‖⁻¹ * ‖x₀‖⁻¹ = (‖x₀‖ ^ 2)⁻¹ := by field_simp [hnorm_pos.ne']
      rw [hsq]
    have hlt : (⟪B.hcGram m x, x⟫_ℂ).re < ε := by
      rw [hinner, inv_mul_lt_iff₀ (sq_pos_iff.mpr hnorm_pos.ne')]
      simpa [mul_comm] using hx₀
    have hsum_eq : ∑ j ∈ Finset.range (m + 1),
        ‖CFC.sqrt B.hermitianPart ((B ^ j) x)‖ ^ 2 = (⟪B.hcGram m x, x⟫_ℂ).re := by
      rw [re_inner_hcGram_apply_self]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      exact norm_sqrt_hermitianPart_sq hB ((B ^ j) x)
    exact hsum_eq ▸ hlt
  exact ⟨x, hx_norm, hx_sum⟩

/-- Cauchy–Schwarz bound on `‖√B_H (P_n(-s B) x)‖^2` for the `n`-term Taylor polynomial of
`exp (-s B)` when `|s| ≤ T`. -/
theorem norm_taylor_apply_sq_le (B : H →L[ℂ] H)
    (n : ℕ) {s T : ℝ} (hs : |s| ≤ T) (x : H) :
    ‖CFC.sqrt B.hermitianPart
        ((∑ k ∈ Finset.range n, (((-(s : ℂ)) ^ k / (Nat.factorial k : ℂ)) • B ^ k)) x)‖ ^ 2 ≤
      (n : ℝ) * (∑ k ∈ Finset.range n, (T ^ k / (Nat.factorial k : ℝ)) ^ 2) *
        ∑ k ∈ Finset.range n, ‖CFC.sqrt B.hermitianPart ((B ^ k) x)‖ ^ 2 := by
  set R := CFC.sqrt B.hermitianPart
  have hrew : R ((∑ k ∈ Finset.range n, (((-(s : ℂ)) ^ k / (Nat.factorial k : ℂ)) • B ^ k)) x) =
      ∑ k ∈ Finset.range n, (((-(s : ℂ)) ^ k / (Nat.factorial k : ℂ)) • R ((B ^ k) x)) := by
    rw [sum_apply, map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [smul_apply, map_smul]
  have hnorm : ‖R ((∑ k ∈ Finset.range n,
      (((-(s : ℂ)) ^ k / (Nat.factorial k : ℂ)) • B ^ k)) x)‖ ≤
      ∑ k ∈ Finset.range n, (T ^ k / (Nat.factorial k : ℝ)) * ‖R ((B ^ k) x)‖ := by
    rw [hrew]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
    rw [norm_smul, norm_div, norm_pow, norm_neg, Complex.norm_real, Real.norm_eq_abs,
      Complex.norm_natCast]
    exact mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg s) hs k) (by positivity))
      (norm_nonneg _)
  have hsq : ‖R ((∑ k ∈ Finset.range n,
      (((-(s : ℂ)) ^ k / (Nat.factorial k : ℂ)) • B ^ k)) x)‖ ^ 2 ≤
      (n : ℝ) * ∑ k ∈ Finset.range n,
        (T ^ k / (Nat.factorial k : ℝ)) ^ 2 * ‖R ((B ^ k) x)‖ ^ 2 := by
    calc _ ≤ (∑ k ∈ Finset.range n,
          (T ^ k / (Nat.factorial k : ℝ)) * ‖R ((B ^ k) x)‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hnorm 2
      _ ≤ ((Finset.range n).card : ℝ) * ∑ k ∈ Finset.range n,
            ((T ^ k / (Nat.factorial k : ℝ)) * ‖R ((B ^ k) x)‖) ^ 2 :=
          sq_sum_le_card_mul_sum_sq
      _ = (n : ℝ) * ∑ k ∈ Finset.range n,
            (T ^ k / (Nat.factorial k : ℝ)) ^ 2 * ‖R ((B ^ k) x)‖ ^ 2 := by
          simp only [Finset.card_range, mul_pow]
  refine hsq.trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg n)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun k hk ↦ ?_
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  exact Finset.single_le_sum (f := fun j ↦ (T ^ j / (Nat.factorial j : ℝ)) ^ 2)
    (fun _ _ ↦ sq_nonneg _) hk

/-- Every semi-dissipative hypocoercive operator `-B` has a finite hypocoercivity index. -/
theorem exists_hasHCIndex_of_isHypocoercive {B : H →L[ℂ] H} (hB : (-B).IsSemiDissipative)
    (hhyp : B.IsHypocoercive) : ∃ m : ℕ, B.HasHCIndex m := by
  have hB0 : 0 ≤ B.hermitianPart := (isSemiDissipative_neg_iff B).mp hB
  rw [exists_hasHCIndex_iff_exists_coercive hB]
  obtain ⟨C, hC, lam, hlam, hbound⟩ := (isHypocoercive_iff_norm_exp_le B).mp hhyp
  set t₀ : ℝ := Real.log (2 * C) / lam
  have ht0_pos : 0 < t₀ := by
    have h2C : 2 ≤ 2 * C := by linarith
    have hlog : 0 < Real.log (2 * C) :=
      (Real.log_pos one_lt_two).trans_le (Real.log_le_log zero_lt_two h2C)
    exact div_pos hlog hlam
  have hnorm_t0 : ‖NormedSpace.exp (-(t₀ : ℂ) • B)‖ ≤ 1 / 2 := by
    have hle := hbound t₀ ht0_pos.le
    have hpow : -lam * t₀ = -Real.log (2 * C) := by
      dsimp only [t₀]; field_simp [hlam.ne']
    rw [hpow, Real.exp_neg, Real.exp_log (by linarith)] at hle
    have h12 : C * (2 * C)⁻¹ = 1 / 2 := by
      have hC0 : C ≠ 0 := by linarith
      field_simp
    exact h12 ▸ hle
  set R := CFC.sqrt B.hermitianPart
  set K : ℝ := ‖R‖ * Real.exp (t₀ * ‖B‖)
  have htend : Filter.Tendsto (fun m : ℕ ↦ 4 * t₀ *
      (K * ((t₀ * ‖B‖) ^ (m + 1) / (Nat.factorial (m + 1) : ℝ))) ^ 2) Filter.atTop (𝓝 0) := by
    have h0 := (FloorSemiring.tendsto_pow_div_factorial_atTop (t₀ * ‖B‖)).comp
      (Filter.tendsto_add_atTop_nat 1)
    have h1 : Filter.Tendsto (fun m : ℕ ↦ 4 * t₀ *
        (K * ((t₀ * ‖B‖) ^ (m + 1) / (Nat.factorial (m + 1) : ℝ))) ^ 2) Filter.atTop
        (𝓝 (4 * t₀ * (K * 0) ^ 2)) :=
      ((h0.const_mul K).pow 2).const_mul (4 * t₀)
    simpa only [mul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] using h1
  obtain ⟨m, hm_lt⟩ := (htend.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))).exists
  refine ⟨m, ?_⟩
  by_contra hnot
  set Cm : ℝ := ((m + 1 : ℕ) : ℝ) *
    ∑ j ∈ Finset.range (m + 1), (t₀ ^ j / (Nat.factorial j : ℝ)) ^ 2
  have hCm_nn : 0 ≤ Cm := by positivity
  set ε : ℝ := (1 / 4) / (1 + 4 * t₀ * Cm)
  have hε_pos : 0 < ε := by positivity
  obtain ⟨x, hx_norm, hx_sum⟩ := exists_unit_norm_re_inner_hcGram_lt hB0 hnot hε_pos
  have hid := norm_sq_sub_norm_exp_sq_eq_integral hB0 t₀ x
  rw [hx_norm, one_pow] at hid
  have hstep : ∀ s ∈ Set.Icc (0 : ℝ) t₀,
      ‖R (NormedSpace.exp (-(s : ℂ) • B) x)‖ ^ 2 ≤
        2 * (Cm * ε) + 2 * (K * ((t₀ * ‖B‖) ^ (m + 1) / (Nat.factorial (m + 1) : ℝ))) ^ 2 := by
    intro s hs
    set P : H →L[ℂ] H :=
      ∑ j ∈ Finset.range (m + 1), (((-(s : ℂ)) ^ j / (Nat.factorial j : ℂ)) • B ^ j)
    set rem : H := (NormedSpace.exp (-(s : ℂ) • B) - P) x
    have hx_split : NormedSpace.exp (-(s : ℂ) • B) x = P x + rem := by
      simp only [rem, sub_apply, add_sub_cancel]
    have htri : ‖R (NormedSpace.exp (-(s : ℂ) • B) x)‖ ^ 2 ≤
        2 * ‖R (P x)‖ ^ 2 + 2 * ‖R rem‖ ^ 2 := by
      rw [hx_split, map_add]
      exact norm_add_sq_le_two_mul (R (P x)) (R rem)
    have hP_le : ‖R (P x)‖ ^ 2 ≤ Cm * ε := by
      have hs_abs : |s| ≤ t₀ := by rw [abs_of_nonneg hs.1]; exact hs.2
      refine (norm_taylor_apply_sq_le B (m + 1) hs_abs x).trans ?_
      exact mul_le_mul_of_nonneg_left hx_sum.le hCm_nn
    have hrem_le : ‖R rem‖ ^ 2 ≤
        (K * ((t₀ * ‖B‖) ^ (m + 1) / (Nat.factorial (m + 1) : ℝ))) ^ 2 := by
      have hrem1 : ‖rem‖ ≤ (|s| * ‖B‖) ^ (m + 1) / (Nat.factorial (m + 1) : ℝ) *
          Real.exp (|s| * ‖B‖) := by
        calc ‖rem‖ ≤ ‖NormedSpace.exp (-(s : ℂ) • B) - P‖ * ‖x‖ :=
              (NormedSpace.exp (-(s : ℂ) • B) - P).le_opNorm x
          _ = ‖NormedSpace.exp (-(s : ℂ) • B) - P‖ := by rw [hx_norm, mul_one]
          _ ≤ (|s| * ‖B‖) ^ (m + 1) / (Nat.factorial (m + 1) : ℝ) * Real.exp (|s| * ‖B‖) :=
              norm_exp_neg_smul_sub_taylor_le B (m + 1) s
      have hs_mul : |s| * ‖B‖ ≤ t₀ * ‖B‖ := by
        rw [abs_of_nonneg hs.1]
        exact mul_le_mul_of_nonneg_right hs.2 (norm_nonneg B)
      have hrem2 : ‖rem‖ ≤ ((t₀ * ‖B‖) ^ (m + 1) / (Nat.factorial (m + 1) : ℝ)) *
          Real.exp (t₀ * ‖B‖) := hrem1.trans <| mul_le_mul
        (div_le_div_of_nonneg_right
          (pow_le_pow_left₀ (by positivity) hs_mul _) (by positivity))
        (Real.exp_le_exp.mpr hs_mul) (Real.exp_nonneg _) (by positivity)
      have hRrem : ‖R rem‖ ≤ K * ((t₀ * ‖B‖) ^ (m + 1) / (Nat.factorial (m + 1) : ℝ)) := by
        calc ‖R rem‖ ≤ ‖R‖ * ‖rem‖ := R.le_opNorm rem
          _ ≤ ‖R‖ * (((t₀ * ‖B‖) ^ (m + 1) / (Nat.factorial (m + 1) : ℝ)) *
                Real.exp (t₀ * ‖B‖)) := mul_le_mul_of_nonneg_left hrem2 (norm_nonneg R)
          _ = K * ((t₀ * ‖B‖) ^ (m + 1) / (Nat.factorial (m + 1) : ℝ)) := by dsimp only [K]; ring
      exact pow_le_pow_left₀ (norm_nonneg _) hRrem 2
    linarith
  have hcont : Continuous fun s : ℝ ↦ ‖R (NormedSpace.exp (-(s : ℂ) • B) x)‖ ^ 2 :=
    ((R.continuous.comp (continuous_exp_neg_smul_apply B x)).norm.pow 2)
  have hint_le : ∫ s in (0 : ℝ)..t₀, ‖R (NormedSpace.exp (-(s : ℂ) • B) x)‖ ^ 2 ≤
      t₀ * (2 * (Cm * ε) +
        2 * (K * ((t₀ * ‖B‖) ^ (m + 1) / (Nat.factorial (m + 1) : ℝ))) ^ 2) := by
    have hm := intervalIntegral.integral_mono_on ht0_pos.le (hcont.intervalIntegrable 0 t₀)
      (continuous_const.intervalIntegrable (μ := volume) 0 t₀) hstep
    simpa only [intervalIntegral.integral_const, sub_zero, smul_eq_mul] using hm
  have hCm_eps : 4 * t₀ * (Cm * ε) < 1 / 4 := by
    have hlt1 : 4 * t₀ * Cm < 1 + 4 * t₀ * Cm := by linarith
    calc 4 * t₀ * (Cm * ε) = (4 * t₀ * Cm) * ((1 / 4) / (1 + 4 * t₀ * Cm)) := by ring
      _ < (1 + 4 * t₀ * Cm) * ((1 / 4) / (1 + 4 * t₀ * Cm)) :=
          mul_lt_mul_of_pos_right hlt1 (by positivity)
      _ = 1 / 4 := mul_div_cancel₀ _ (by positivity)
  have hbig : 1 / 2 < ‖NormedSpace.exp (-(t₀ : ℂ) • B) x‖ ^ 2 := by
    have h2 : 2 * ∫ s in (0 : ℝ)..t₀, ‖R (NormedSpace.exp (-(s : ℂ) • B) x)‖ ^ 2 < 1 / 2 := by
      linarith
    linarith
  have hle_op : ‖NormedSpace.exp (-(t₀ : ℂ) • B) x‖ ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
    have h1 : ‖NormedSpace.exp (-(t₀ : ℂ) • B) x‖ ≤ 1 / 2 := by
      calc ‖NormedSpace.exp (-(t₀ : ℂ) • B) x‖
          ≤ ‖NormedSpace.exp (-(t₀ : ℂ) • B)‖ * ‖x‖ :=
            (NormedSpace.exp (-(t₀ : ℂ) • B)).le_opNorm x
        _ = ‖NormedSpace.exp (-(t₀ : ℂ) • B)‖ := by rw [hx_norm, mul_one]
        _ ≤ 1 / 2 := hnorm_t0
    exact pow_le_pow_left₀ (norm_nonneg _) h1 2
  linarith

end FiniteIndex

/-! ### Non-vacuity and sharpness witnesses -/

section SharpnessWitnesses

/-- Positive witness: `1 : ℂ →L[ℂ] ℂ` is coercive with `-1` semi-dissipative, `HasHCIndex 1 0`,
and `IsHypocoercive 1`. -/
theorem hasHCIndex_one_id : (1 : ℂ →L[ℂ] ℂ).HasHCIndex 0 := by
  rw [hasHCIndex_zero_iff, hermitianPart_one]
  exact ⟨1, zero_lt_one, by rw [Complex.ofReal_one, one_smul]⟩

/-- Negative sharpness witness: `0 : ℂ →L[ℂ] ℂ` has `-0` semi-dissipative (`0 ≤ 0`) yet is not
hypocoercive (so semi-dissipativity alone does not imply hypocoercivity or a finite HC-index). -/
theorem not_isHypocoercive_zero : ¬ (0 : ℂ →L[ℂ] ℂ).IsHypocoercive := by
  intro hhyp
  obtain ⟨u, hu⟩ := hhyp.isUnit
  have h1 : ((u⁻¹ : (ℂ →L[ℂ] ℂ)ˣ) : ℂ →L[ℂ] ℂ) * (u : ℂ →L[ℂ] ℂ) = 1 := u.inv_mul
  rw [hu, mul_zero] at h1
  exact zero_ne_one (congrArg (fun T : ℂ →L[ℂ] ℂ ↦ T 1) h1)

/-- Sharpness witness for semi-dissipativity: `-1 : ℂ →L[ℂ] ℂ` is neither semi-dissipative on `-B`
nor contractive (`‖exp (-1 • (-1))‖ = exp 1 > 1`). -/
theorem not_isSemiDissipative_neg_one : ¬ (-(-1 : ℂ →L[ℂ] ℂ)).IsSemiDissipative := by
  rw [neg_neg, isSemiDissipative_iff]
  push Not
  refine ⟨1, ?_⟩
  simp

/-- Dimensional non-degeneracy witness: on `EuclideanSpace ℂ (Fin 0)`, `0` has `HasHCIndex 0` and
is hypocoercive, yet `‖exp (-t • 0)‖ = 0` for all `t`, demonstrating why `[Nontrivial H]` is
necessary for short-time lower bounds and `1 - c t^a + o(t^a)` asymptotics. -/
theorem norm_exp_zero_fin0 (t : ℝ) :
    ‖NormedSpace.exp (-(t : ℂ) • (0 : EuclideanSpace ℂ (Fin 0) →L[ℂ] EuclideanSpace ℂ (Fin 0)))‖ =
      0 := by
  simp only [smul_zero, NormedSpace.exp_zero]
  rw [Subsingleton.elim (1 : EuclideanSpace ℂ (Fin 0) →L[ℂ] EuclideanSpace ℂ (Fin 0)) 0,
    norm_zero]

end SharpnessWitnesses

end ContinuousLinearMap

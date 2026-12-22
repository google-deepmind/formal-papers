/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.OperatorDilation.BrehmerDilation
public import Mathlib.Algebra.Group.ForwardDiff

import TauCeti.Analysis.InnerProductSpace.Positive.Basic

/-!
# Concave, $m$-Isometric, and Expansive Operators with Single-Operator Dilations

This module develops the single-operator theory of expansive, $m$-concave, $m$-isometric, and
strictly $m$-isometric bounded linear operators on Hilbert spaces over an arbitrary `RCLike 𝕜`,
together with single-operator dilations, minimality, and dilation isomorphism:

1. **Iterated defect operators $\beta_m(T)$ and forward differences**:
   `ContinuousLinearMap.betaOp`, self-adjointness, binomial expansion `betaOp_eq_sum`, quadratic
   forms `re_inner_betaOp_apply`, the forward-difference identity
   `fwdDiff_iter_norm_sq_eq_re_inner_betaOp`, isometric conjugation invariance `betaOp_conj`, and
   quadratic-form order/vanishing characterizations.
2. **Expansive, $m$-concave, $m$-isometric, and strictly $m$-isometric operators**:
   `ContinuousLinearMap.IsExpansive`, `ContinuousLinearMap.IsMConcave`,
   `ContinuousLinearMap.IsMIsometric`, and `ContinuousLinearMap.IsStrictMIsometric`, forward
   difference characterizations `isMConcave_iff_fwdDiff` and
   `isMIsometric_iff_fwdDiff_iter_eq_zero`, Gu's theorem
   (`ContinuousLinearMap.IsMConcave.betaOp_pred_nonneg`) proved unconditionally via downward
   induction on iterated forward differences, and its consequences
   (`ContinuousLinearMap.IsMConcave.betaOp_pred_conj_le`,
   `ContinuousLinearMap.IsMConcave.isExpansive_of_two`,
   `ContinuousLinearMap.isMIsometric_one_iff_isometry`, `ContinuousLinearMap.IsMIsometric.mono`,
   `ContinuousLinearMap.isStrictMIsometric_one_iff`,
   `ContinuousLinearMap.isStrictMIsometric_iff_not_pred`).
3. **Strict positivity criteria**: quadratic-form positivity
   `IsStrictlyPositive.pos_re_inner_of_ne_zero`, unit-shifted strict positivity
   `ContinuousLinearMap.isStrictlyPositive_of_one_le` and `isStrictlyPositive_one_sub_of_nonpos`,
   and the complex characterization `ContinuousLinearMap.isStrictlyPositive_iff_complex`.
4. **Single-operator dilations and isomorphism**: `OperatorDilation.IsDilation`,
   `OperatorDilation.IsMinimalSingleDilation`, and `OperatorDilation.AreDilationsIsomorphic`,
   with equivalence-relation laws, transport of dilation/minimality/expansivity/$m$-concavity/
   $m$-isometricity, and concrete witnesses on `EuclideanSpace 𝕜 (Fin 2)` (Jordan shear $1 + N$,
   scalar $2 I$, and identity $I$).

## Main declarations

* `ContinuousLinearMap.betaOp`, `ContinuousLinearMap.betaOp_def`,
  `ContinuousLinearMap.betaOp_zero`, `ContinuousLinearMap.betaOp_succ`,
  `ContinuousLinearMap.betaOp_one`, `ContinuousLinearMap.isSelfAdjoint_betaOp`,
  `ContinuousLinearMap.adjoint_betaOp`, `ContinuousLinearMap.betaOp_eq_sum`,
  `ContinuousLinearMap.re_inner_betaOp_apply`,
  `ContinuousLinearMap.fwdDiff_iter_norm_sq_eq_re_inner_betaOp`,
  `ContinuousLinearMap.betaOp_conj`, `ContinuousLinearMap.betaOp_nonneg_iff`,
  `ContinuousLinearMap.betaOp_le_zero_iff`, `ContinuousLinearMap.betaOp_eq_zero_iff`.
* `ContinuousLinearMap.IsExpansive`, `ContinuousLinearMap.isExpansive_def`,
  `ContinuousLinearMap.isExpansive_iff`, `ContinuousLinearMap.IsExpansive.norm_le`,
  `ContinuousLinearMap.IsExpansive.pow`, `ContinuousLinearMap.IsExpansive.comp`,
  `ContinuousLinearMap.IsExpansive.conj`,
  `ContinuousLinearMap.isExpansive_iff_one_le_adjoint_comp_self`,
  `ContinuousLinearMap.isExpansive_iff_betaOp_one_nonneg`.
* `ContinuousLinearMap.IsMConcave`, `ContinuousLinearMap.isMConcave_def`,
  `ContinuousLinearMap.isMConcave_iff`, `ContinuousLinearMap.IsMConcave.one_le`,
  `ContinuousLinearMap.IsMConcave.betaOp_le_zero`, `ContinuousLinearMap.IsMConcave.conj`,
  `ContinuousLinearMap.isMConcave_iff_fwdDiff`,
  `ContinuousLinearMap.IsMConcave.betaOp_pred_nonneg`,
  `ContinuousLinearMap.IsMConcave.betaOp_pred_conj_le`,
  `ContinuousLinearMap.IsMConcave.isExpansive_of_two`.
* `ContinuousLinearMap.IsMIsometric`, `ContinuousLinearMap.isMIsometric_def`,
  `ContinuousLinearMap.isMIsometric_iff`, `ContinuousLinearMap.IsMIsometric.one_le`,
  `ContinuousLinearMap.IsMIsometric.betaOp_eq_zero`,
  `ContinuousLinearMap.IsMIsometric.isMConcave`,
  `ContinuousLinearMap.isMIsometric_iff_fwdDiff_iter_eq_zero`,
  `ContinuousLinearMap.isMIsometric_one_iff_isometry`, `ContinuousLinearMap.IsMIsometric.mono`,
  `ContinuousLinearMap.IsMIsometric.conj`.
* `ContinuousLinearMap.IsStrictMIsometric`, `ContinuousLinearMap.isStrictMIsometric_def`,
  `ContinuousLinearMap.isStrictMIsometric_iff`,
  `ContinuousLinearMap.isStrictMIsometric_iff_not_pred`,
  `ContinuousLinearMap.isStrictMIsometric_one_iff`,
  `ContinuousLinearMap.IsStrictMIsometric.isMIsometric`,
  `ContinuousLinearMap.IsStrictMIsometric.betaOp_pred_ne_zero`,
  `ContinuousLinearMap.IsStrictMIsometric.not_pred_isMIsometric`,
  `ContinuousLinearMap.IsStrictMIsometric.conj`.
* `IsStrictlyPositive.pos_re_inner_of_ne_zero`,
  `ContinuousLinearMap.isStrictlyPositive_of_one_le`,
  `ContinuousLinearMap.isStrictlyPositive_one_sub_of_nonpos`,
  `IsStrictlyPositive.pos_inner_complex_of_ne_zero`,
  `ContinuousLinearMap.isStrictlyPositive_iff_complex`.
* `OperatorDilation.IsDilation`, `OperatorDilation.isDilation_def`,
  `OperatorDilation.isDilation_iff`, `OperatorDilation.IsDilation.compression_pow`,
  `OperatorDilation.isDilation_iff_starProjection`,
  `OperatorDilation.IsMinimalSingleDilation`, `OperatorDilation.isMinimalSingleDilation_def`,
  `OperatorDilation.isMinimalSingleDilation_iff`,
  `OperatorDilation.isMinimalSingleDilation_iff_isMinimalDilation`,
  `OperatorDilation.isMinimalSingleDilation_iff_orthogonal_eq_bot`,
  `OperatorDilation.isMinimalSingleDilation_iff_forall_inner_eq_zero`,
  `OperatorDilation.AreDilationsIsomorphic`, `OperatorDilation.areDilationsIsomorphic_def`,
  `OperatorDilation.areDilationsIsomorphic_iff`, `OperatorDilation.AreDilationsIsomorphic.refl`,
  `OperatorDilation.AreDilationsIsomorphic.symm`, `OperatorDilation.AreDilationsIsomorphic.trans`,
  `OperatorDilation.AreDilationsIsomorphic.isDilation`,
  `OperatorDilation.AreDilationsIsomorphic.isMinimalSingleDilation`,
  `OperatorDilation.AreDilationsIsomorphic.isExpansive`,
  `OperatorDilation.AreDilationsIsomorphic.isMConcave`,
  `OperatorDilation.AreDilationsIsomorphic.isMIsometric`,
  `OperatorDilation.AreDilationsIsomorphic.isStrictMIsometric`.
* Concrete witnesses: `OperatorDilation.jordanNilpotent`,
  `OperatorDilation.jordanNilpotent_def`, `OperatorDilation.jordanNilpotent_apply`,
  `OperatorDilation.isStrictMIsometric_one_add_jordanNilpotent`,
  `OperatorDilation.isMConcave_one_add_jordanNilpotent`,
  `OperatorDilation.not_isExpansive_one_add_jordanNilpotent`,
  `OperatorDilation.isExpansive_two_smul_one`, `OperatorDilation.not_isMConcave_two_smul_one`,
  `OperatorDilation.isMIsometric_one_euclideanTwo`,
  `OperatorDilation.isMinimalSingleDilation_id_one_euclideanTwo`,
  `OperatorDilation.isDilation_one_id_euclideanTwo`.

## References

* Michał Buchała, *Every expansive $ m $-concave operator has $ m $-isometric dilation*,
  arXiv:2507.07252 (2025) (source licensed under CC BY 4.0).
-/

public section

open Filter Finset
open scoped InnerProductSpace InnerProduct fwdDiff

namespace ContinuousLinearMap

section BetaAndConcave

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-! ### Iterated defect operators `betaOp` -/

section BetaOp

variable [CompleteSpace H]

/-- The $m$-th defect operator $\beta_m(T) = \sum_{k=0}^m (-1)^{m-k} \binom{m}{k} T^{\dagger k}
T^k$ of a bounded Hilbert-space operator `T`, defined recursively by $\beta_0(T) = 1$ and
$\beta_{n+1}(T) = T^\dagger \beta_n(T) T - \beta_n(T)$. -/
noncomputable def betaOp (T : H →L[𝕜] H) : ℕ → H →L[𝕜] H
  | 0 => 1
  | n + 1 => T† ∘L betaOp T n ∘L T - betaOp T n

@[simp]
theorem betaOp_zero (T : H →L[𝕜] H) : T.betaOp 0 = 1 := by rfl

/-- One-step recursion for `ContinuousLinearMap.betaOp`. -/
theorem betaOp_succ (T : H →L[𝕜] H) (n : ℕ) :
    T.betaOp (n + 1) = T† ∘L T.betaOp n ∘L T - T.betaOp n := by rfl

/-- Definitional recursion formula for `ContinuousLinearMap.betaOp`. -/
theorem betaOp_def (T : H →L[𝕜] H) :
    T.betaOp = Nat.rec 1 (fun _ A ↦ T† ∘L A ∘L T - A) := by
  funext n
  induction n with
  | zero => rw [betaOp_zero]; rfl
  | succ n ih =>
    rw [betaOp_succ]
    change T† ∘L T.betaOp n ∘L T - T.betaOp n =
      T† ∘L Nat.rec 1 (fun _ A ↦ T† ∘L A ∘L T - A) n ∘L T -
        Nat.rec 1 (fun _ A ↦ T† ∘L A ∘L T - A) n
    rw [ih]

@[simp]
theorem betaOp_one (T : H →L[𝕜] H) : T.betaOp 1 = T† ∘L T - 1 := by
  rw [betaOp_succ, betaOp_zero, one_def, id_comp]

/-- Every iterated defect operator `T.betaOp n` is self-adjoint. -/
theorem isSelfAdjoint_betaOp (T : H →L[𝕜] H) (n : ℕ) : IsSelfAdjoint (T.betaOp n) := by
  induction n with
  | zero => rw [betaOp_zero]; exact IsSelfAdjoint.one _
  | succ n ih =>
    rw [betaOp_succ, IsSelfAdjoint, star_sub, ← ContinuousLinearMap.mul_def,
      ← ContinuousLinearMap.mul_def, star_mul, star_mul, star_eq_adjoint, star_eq_adjoint,
      star_eq_adjoint, adjoint_adjoint, ih.adjoint_eq]
    simp only [ContinuousLinearMap.mul_def, comp_assoc]

@[simp, grind =]
theorem adjoint_betaOp (T : H →L[𝕜] H) (n : ℕ) : (T.betaOp n)† = T.betaOp n :=
  (isSelfAdjoint_betaOp T n).adjoint_eq

/-- Explicit alternating binomial expansion
`T.betaOp m = ∑ k ∈ Finset.range (m + 1), (-1)^(m - k) * C(m, k) • (((T†)^k) ∘L (T^k))`. -/
theorem betaOp_eq_sum (T : H →L[𝕜] H) (m : ℕ) :
    T.betaOp m = ∑ k ∈ Finset.range (m + 1),
      (((-1 : ℤ) ^ (m - k) * (m.choose k : ℤ) : ℤ) : 𝕜) • (((T†) ^ k) ∘L (T ^ k)) := by
  let coeff (r k : ℕ) : 𝕜 := (((-1 : ℤ) ^ (r - k) * (r.choose k : ℤ) : ℤ) : 𝕜)
  let term (k : ℕ) : H →L[𝕜] H := ((T†) ^ k) ∘L (T ^ k)
  change T.betaOp m = ∑ k ∈ Finset.range (m + 1), coeff m k • term k
  induction m with
  | zero => simp [coeff, term, one_def]
  | succ m ih =>
    have hstep (k : ℕ) : T† ∘L term k ∘L T = term (k + 1) := by
      simp only [term, ← ContinuousLinearMap.mul_def]
      rw [← mul_assoc, ← mul_assoc, ← pow_succ', mul_assoc, ← pow_succ]
    have hconj : T† ∘L T.betaOp m ∘L T =
        ∑ k ∈ Finset.range (m + 1), coeff m k • term (k + 1) := by
      rw [ih]
      change T† * (∑ k ∈ Finset.range (m + 1), coeff m k • term k) * T = _
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [mul_smul_comm, smul_mul_assoc, ContinuousLinearMap.mul_def, ContinuousLinearMap.mul_def,
        comp_assoc, hstep k]
    rw [betaOp_succ, hconj, ih, Finset.sum_range_succ, Finset.sum_range_succ' _ m,
      Finset.sum_range_succ, Finset.sum_range_succ' _ m]
    have hmid :
        (∑ k ∈ Finset.range m, coeff m k • term (k + 1)) -
          (∑ k ∈ Finset.range m, coeff m (k + 1) • term (k + 1)) =
        ∑ k ∈ Finset.range m, coeff (m + 1) (k + 1) • term (k + 1) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkm : k < m := Finset.mem_range.mp hk
      rw [← sub_smul]
      congr 1
      have hsub : m - k = (m - (k + 1)) + 1 := by omega
      have hch : ((m + 1).choose (k + 1) : ℤ) = (m.choose k : ℤ) + (m.choose (k + 1) : ℤ) := by
        exact_mod_cast Nat.choose_succ_succ' m k
      simp only [coeff, Nat.succ_sub_succ, hch, hsub, pow_succ, mul_neg, mul_one]
      push_cast
      ring
    have htop : coeff (m + 1) (m + 1) = coeff m m := by simp [coeff]
    have hbot : coeff (m + 1) 0 = -coeff m 0 := by
      simp only [coeff, tsub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one, pow_succ,
        mul_neg, mul_one, Int.cast_neg]
    rw [htop, hbot]
    calc
      ((∑ k ∈ Finset.range m, coeff m k • term (k + 1)) + coeff m m • term (m + 1)) -
          ((∑ k ∈ Finset.range m, coeff m (k + 1) • term (k + 1)) + coeff m 0 • term 0)
        = ((∑ k ∈ Finset.range m, coeff m k • term (k + 1)) -
            (∑ k ∈ Finset.range m, coeff m (k + 1) • term (k + 1))) +
            (-coeff m 0) • term 0 + coeff m m • term (m + 1) := by
          simp only [neg_smul]; abel
      _ = (∑ k ∈ Finset.range m, coeff (m + 1) (k + 1) • term (k + 1)) +
            (-coeff m 0) • term 0 + coeff m m • term (m + 1) := by rw [hmid]

/-- Iterated forward differences of `k ↦ ‖(T ^ k) x‖ ^ 2` equal the quadratic form of `T.betaOp`.
-/
theorem fwdDiff_iter_norm_sq_eq_re_inner_betaOp (T : H →L[𝕜] H) (x : H) (m n : ℕ) :
    Δ_[1]^[m] (fun k ↦ ‖(T ^ k) x‖ ^ 2) n =
      RCLike.re ⟪T.betaOp m ((T ^ n) x), (T ^ n) x⟫_𝕜 := by
  induction m generalizing n with
  | zero =>
    simp only [Function.iterate_zero, id_eq, betaOp_zero, one_apply_eq_self,
      InnerProductSpace.norm_sq_eq_re_inner (𝕜 := 𝕜)]
  | succ m ih =>
    rw [Function.iterate_succ_apply', fwdDiff, ih (n + 1), ih n, betaOp_succ, sub_apply,
      comp_apply, comp_apply, inner_sub_left, map_sub, adjoint_inner_left,
      pow_succ', ContinuousLinearMap.mul_def, comp_apply]

/-- Quadratic-form expansion of `RCLike.re ⟪T.betaOp m x, x⟫_𝕜`. -/
theorem re_inner_betaOp_apply (T : H →L[𝕜] H) (m : ℕ) (x : H) :
    RCLike.re ⟪T.betaOp m x, x⟫_𝕜 =
      ∑ k ∈ Finset.range (m + 1),
        ((-1 : ℝ) ^ (m - k) * (m.choose k : ℝ)) * ‖(T ^ k) x‖ ^ 2 := by
  have h := (fwdDiff_iter_norm_sq_eq_re_inner_betaOp T x m 0).symm
  simp only [pow_zero, one_apply_eq_self] at h
  rw [h, fwdDiff_iter_eq_sum_shift]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [zero_add, smul_eq_mul, mul_one, zsmul_eq_mul, Int.cast_mul, Int.cast_pow,
    Int.cast_neg, Int.cast_one, Int.cast_natCast]

/-- Unitary/isometric conjugation commutes with `ContinuousLinearMap.betaOp`. -/
theorem betaOp_conj {H' : Type*} [NormedAddCommGroup H'] [InnerProductSpace 𝕜 H']
    [CompleteSpace H'] (e : H ≃ₗᵢ[𝕜] H') (T : H →L[𝕜] H) (n : ℕ) :
    (e.conjStarAlgEquiv T).betaOp n = e.conjStarAlgEquiv (T.betaOp n) := by
  induction n with
  | zero => simp only [betaOp_zero, map_one]
  | succ n ih =>
    rw [betaOp_succ, betaOp_succ, ih]
    change (star (e.conjStarAlgEquiv T)) * e.conjStarAlgEquiv (T.betaOp n) *
        e.conjStarAlgEquiv T - e.conjStarAlgEquiv (T.betaOp n) =
      e.conjStarAlgEquiv (star T * T.betaOp n * T - T.betaOp n)
    rw [← map_star, ← map_mul, ← map_mul, ← map_sub]

/-- Loewner nonnegativity of `T.betaOp m` in terms of its real quadratic form. -/
theorem betaOp_nonneg_iff (T : H →L[𝕜] H) (m : ℕ) :
    0 ≤ T.betaOp m ↔ ∀ x : H, 0 ≤ RCLike.re ⟪T.betaOp m x, x⟫_𝕜 := by
  rw [nonneg_iff_isPositive, isPositive_def', and_iff_right (isSelfAdjoint_betaOp T m)]
  rfl

/-- Loewner nonpositivity of `T.betaOp m` in terms of its real quadratic form. -/
theorem betaOp_le_zero_iff (T : H →L[𝕜] H) (m : ℕ) :
    T.betaOp m ≤ 0 ↔ ∀ x : H, RCLike.re ⟪T.betaOp m x, x⟫_𝕜 ≤ 0 := by
  rw [le_def, zero_sub, isPositive_def', and_iff_right (isSelfAdjoint_betaOp T m).neg]
  simp only [reApplyInnerSelf_apply, neg_apply, inner_neg_left, map_neg, neg_nonneg]

/-- Vanishing of `T.betaOp m` in terms of its real quadratic form. -/
theorem betaOp_eq_zero_iff (T : H →L[𝕜] H) (m : ℕ) :
    T.betaOp m = 0 ↔ ∀ x : H, RCLike.re ⟪T.betaOp m x, x⟫_𝕜 = 0 := by
  rw [le_antisymm_iff, betaOp_le_zero_iff, betaOp_nonneg_iff, ← forall_and]
  refine forall_congr' fun x ↦ ?_
  rw [le_antisymm_iff, and_comm]

end BetaOp

/-! ### Expansive operators -/

section Expansive

/-- An operator `T : H →L[𝕜] H` is **expansive** if `‖x‖ ≤ ‖T x‖` for all `x : H`. -/
def IsExpansive (T : H →L[𝕜] H) : Prop := ∀ x : H, ‖x‖ ≤ ‖T x‖

/-- Definitional characterization of `ContinuousLinearMap.IsExpansive`. -/
theorem isExpansive_def (T : H →L[𝕜] H) : T.IsExpansive ↔ ∀ x : H, ‖x‖ ≤ ‖T x‖ := Iff.rfl

@[simp, grind =]
theorem isExpansive_iff {T : H →L[𝕜] H} : T.IsExpansive ↔ ∀ x : H, ‖x‖ ≤ ‖T x‖ := Iff.rfl

theorem IsExpansive.norm_le {T : H →L[𝕜] H} (hT : T.IsExpansive) (x : H) : ‖x‖ ≤ ‖T x‖ :=
  hT x

/-- Every power of an expansive operator is expansive. -/
theorem IsExpansive.pow {T : H →L[𝕜] H} (hT : T.IsExpansive) (n : ℕ) : (T ^ n).IsExpansive := by
  intro x
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', ContinuousLinearMap.mul_def, comp_apply]
    exact ih.trans (hT ((T ^ n) x))

/-- The composition of two expansive operators is expansive. -/
theorem IsExpansive.comp {S T : H →L[𝕜] H} (hS : S.IsExpansive) (hT : T.IsExpansive) :
    (S ∘L T).IsExpansive := fun x ↦
  (hT x).trans (hS (T x))

/-- Isometric conjugation preserves `ContinuousLinearMap.IsExpansive`. -/
theorem IsExpansive.conj {H' : Type*} [NormedAddCommGroup H'] [InnerProductSpace 𝕜 H']
    {T : H →L[𝕜] H} (hT : T.IsExpansive) (e : H ≃ₗᵢ[𝕜] H') :
    ((e : H →L[𝕜] H') ∘L T ∘L (e.symm : H' →L[𝕜] H)).IsExpansive := fun x ↦ by
  have h := hT (e.symm x)
  rw [e.symm.norm_map] at h
  change ‖x‖ ≤ ‖e (T (e.symm x))‖
  rwa [e.norm_map]

/-- On a Hilbert space, `T` is expansive if and only if `1 ≤ T† ∘L T`. -/
theorem isExpansive_iff_one_le_adjoint_comp_self [CompleteSpace H] (T : H →L[𝕜] H) :
    T.IsExpansive ↔ 1 ≤ T† ∘L T := by
  rw [le_def, isPositive_def', and_iff_right
    ((isPositive_adjoint_comp_self T).isSelfAdjoint.sub (IsSelfAdjoint.one _)), isExpansive_iff]
  refine forall_congr' fun x ↦ ?_
  have hre : (T† ∘L T - 1).reApplyInnerSelf x = ‖T x‖ ^ 2 - ‖x‖ ^ 2 := by
    simp only [reApplyInnerSelf_apply, sub_apply, comp_apply, one_apply_eq_self, inner_sub_left,
      adjoint_inner_left, map_sub, InnerProductSpace.norm_sq_eq_re_inner (𝕜 := 𝕜)]
  rw [hre, sub_nonneg, sq_le_sq₀ (norm_nonneg x) (norm_nonneg (T x))]

/-- On a Hilbert space, `T` is expansive if and only if `0 ≤ T.betaOp 1`. -/
theorem isExpansive_iff_betaOp_one_nonneg [CompleteSpace H] (T : H →L[𝕜] H) :
    T.IsExpansive ↔ 0 ≤ T.betaOp 1 := by
  rw [betaOp_one, sub_nonneg, isExpansive_iff_one_le_adjoint_comp_self]

end Expansive

/-! ### Concave operators and Gu's theorem -/

section Concave

variable [CompleteSpace H]

private lemma conjStarAlgEquiv_nonneg {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]
    (u : E ≃ₗᵢ[𝕜] F) {B : E →L[𝕜] E} (hB : 0 ≤ B) : 0 ≤ u.conjStarAlgEquiv B := by
  rw [LinearIsometryEquiv.conjStarAlgEquiv_apply, nonneg_iff_isPositive]
  simpa only [LinearIsometryEquiv.adjoint_eq_symm] using
    (nonneg_iff_isPositive.mp hB).conj_adjoint (u : E →L[𝕜] F)

private lemma conjStarAlgEquiv_nonneg_iff {H' : Type*} [NormedAddCommGroup H']
    [InnerProductSpace 𝕜 H'] [CompleteSpace H'] (e : H ≃ₗᵢ[𝕜] H') {A : H →L[𝕜] H} :
    0 ≤ e.conjStarAlgEquiv A ↔ 0 ≤ A :=
  ⟨fun h ↦ by
    have h' := conjStarAlgEquiv_nonneg e.symm h
    rwa [← LinearIsometryEquiv.symm_conjStarAlgEquiv, StarAlgEquiv.symm_apply_apply] at h',
   conjStarAlgEquiv_nonneg e⟩

private lemma conjStarAlgEquiv_le_zero_iff {H' : Type*} [NormedAddCommGroup H']
    [InnerProductSpace 𝕜 H'] [CompleteSpace H'] (e : H ≃ₗᵢ[𝕜] H') {A : H →L[𝕜] H} :
    e.conjStarAlgEquiv A ≤ 0 ↔ A ≤ 0 := by
  rw [← neg_nonneg, ← map_neg, conjStarAlgEquiv_nonneg_iff, neg_nonneg]

/-- An operator `T : H →L[𝕜] H` is **$m$-concave** if `1 ≤ m` and `T.betaOp m ≤ 0`. -/
def IsMConcave (T : H →L[𝕜] H) (m : ℕ) : Prop :=
  1 ≤ m ∧ T.betaOp m ≤ 0

/-- Definitional characterization of `ContinuousLinearMap.IsMConcave`. -/
theorem isMConcave_def (T : H →L[𝕜] H) (m : ℕ) :
    T.IsMConcave m ↔ 1 ≤ m ∧ T.betaOp m ≤ 0 := Iff.rfl

@[simp, grind =]
theorem isMConcave_iff {T : H →L[𝕜] H} {m : ℕ} :
    T.IsMConcave m ↔ 1 ≤ m ∧ T.betaOp m ≤ 0 := Iff.rfl

theorem IsMConcave.one_le {T : H →L[𝕜] H} {m : ℕ} (hT : T.IsMConcave m) : 1 ≤ m := hT.1

theorem IsMConcave.betaOp_le_zero {T : H →L[𝕜] H} {m : ℕ} (hT : T.IsMConcave m) :
    T.betaOp m ≤ 0 := hT.2

/-- Isometric conjugation preserves `ContinuousLinearMap.IsMConcave`. -/
theorem IsMConcave.conj {H' : Type*} [NormedAddCommGroup H'] [InnerProductSpace 𝕜 H']
    [CompleteSpace H'] {T : H →L[𝕜] H} {m : ℕ} (hT : T.IsMConcave m) (e : H ≃ₗᵢ[𝕜] H') :
    (e.conjStarAlgEquiv T).IsMConcave m :=
  ⟨hT.1, by rw [betaOp_conj, conjStarAlgEquiv_le_zero_iff]; exact hT.2⟩

/-- Forward-difference characterization of $m$-concavity: `T` is $m$-concave iff `1 ≤ m` and
`Δ_[1]^[m] (k ↦ ‖(T ^ k) x‖ ^ 2) n ≤ 0` for all `x` and `n`. -/
theorem isMConcave_iff_fwdDiff (T : H →L[𝕜] H) (m : ℕ) :
    T.IsMConcave m ↔
      1 ≤ m ∧ ∀ (x : H) (n : ℕ), Δ_[1]^[m] (fun k ↦ ‖(T ^ k) x‖ ^ 2) n ≤ 0 := by
  rw [isMConcave_iff, betaOp_le_zero_iff]
  refine and_congr_right fun _ ↦ ⟨fun h x n ↦ ?_, fun h x ↦ ?_⟩
  · rw [fwdDiff_iter_norm_sq_eq_re_inner_betaOp]; exact h ((T ^ n) x)
  · have h0 := h x 0
    rwa [fwdDiff_iter_norm_sq_eq_re_inner_betaOp, pow_zero, one_apply_eq_self] at h0

private lemma exists_lt_zero_of_fwdDiff_iter_eventually_le {f : ℕ → ℝ} :
    ∀ j : ℕ, (∃ N : ℕ, ∃ c : ℝ, 0 < c ∧ ∀ n ≥ N, Δ_[1]^[j] f n ≤ -c) →
      ∃ N₀ : ℕ, f N₀ < 0
  | 0, ⟨N, c, hc, hle⟩ => ⟨N, by
      have h := hle N le_rfl
      simp only [Function.iterate_zero, id_eq] at h
      linarith⟩
  | j + 1, ⟨N, c, hc, hle⟩ => by
    have hstep (k : ℕ) : Δ_[1]^[j] f (N + k) ≤ Δ_[1]^[j] f N - (k : ℝ) * c := by
      induction k with
      | zero => simp
      | succ k ihk =>
        have hk := hle (N + k) (Nat.le_add_right N k)
        rw [Function.iterate_succ_apply', fwdDiff] at hk
        have hadd : N + (k + 1) = (N + k) + 1 := by omega
        rw [hadd]
        push_cast
        linarith
    obtain ⟨k₀, hk₀⟩ := exists_nat_gt ((Δ_[1]^[j] f N + 1) / c)
    have hk₀_mul : Δ_[1]^[j] f N + 1 < (k₀ : ℝ) * c := (div_lt_iff₀ hc).mp hk₀
    refine exists_lt_zero_of_fwdDiff_iter_eventually_le j ⟨N + k₀, 1, one_pos, fun n hn ↦ ?_⟩
    have hkn : (k₀ : ℝ) ≤ ((n - N : ℕ) : ℝ) := by exact_mod_cast (by omega : k₀ ≤ n - N)
    have hmul : (k₀ : ℝ) * c ≤ ((n - N : ℕ) : ℝ) * c := mul_le_mul_of_nonneg_right hkn hc.le
    have hsplit : N + (n - N) = n := by omega
    have hbound := hstep (n - N)
    rw [hsplit] at hbound
    linarith

/-- **Gu's theorem**: every $m$-concave operator (`1 ≤ m`, `T.betaOp m ≤ 0`) satisfies
`0 ≤ T.betaOp (m - 1)` without any expansivity assumption. -/
theorem IsMConcave.betaOp_pred_nonneg {T : H →L[𝕜] H} {m : ℕ} (hT : T.IsMConcave m) :
    0 ≤ T.betaOp (m - 1) := by
  rw [betaOp_nonneg_iff]
  by_contra! hneg
  obtain ⟨x, hx⟩ := hneg
  let f : ℕ → ℝ := fun k ↦ ‖(T ^ k) x‖ ^ 2
  set c : ℝ := -RCLike.re ⟪T.betaOp (m - 1) x, x⟫_𝕜
  have hc : 0 < c := neg_pos.mpr hx
  have hf0 : Δ_[1]^[m - 1] f 0 = -c := by
    have h := fwdDiff_iter_norm_sq_eq_re_inner_betaOp T x (m - 1) 0
    simpa only [pow_zero, one_apply_eq_self, neg_neg, f, c] using h
  have hanti (n : ℕ) : Δ_[1]^[m - 1] f (n + 1) ≤ Δ_[1]^[m - 1] f n := by
    have hstep : Δ_[1] (Δ_[1]^[m - 1] f) n = Δ_[1]^[m] f n := by
      rw [← Function.iterate_succ_apply' Δ_[1] (m - 1) f, Nat.succ_eq_add_one,
        Nat.sub_add_cancel hT.1]
    rw [fwdDiff] at hstep
    have hle := (betaOp_le_zero_iff T m).mp hT.2 ((T ^ n) x)
    rw [← fwdDiff_iter_norm_sq_eq_re_inner_betaOp T x m n] at hle
    linarith
  have hle_all (n : ℕ) : Δ_[1]^[m - 1] f n ≤ -c := by
    induction n with
    | zero => exact hf0.le
    | succ n ihn => exact (hanti n).trans ihn
  obtain ⟨N₀, hN₀⟩ :=
    exists_lt_zero_of_fwdDiff_iter_eventually_le (m - 1) ⟨0, c, hc, fun n _ ↦ hle_all n⟩
  exact (not_lt_of_ge (sq_nonneg ‖(T ^ N₀) x‖)) hN₀

/-- For an $m$-concave operator `T`, `T† ∘L T.betaOp (m - 1) ∘L T ≤ T.betaOp (m - 1)`. -/
theorem IsMConcave.betaOp_pred_conj_le {T : H →L[𝕜] H} {m : ℕ} (hT : T.IsMConcave m) :
    T† ∘L T.betaOp (m - 1) ∘L T ≤ T.betaOp (m - 1) := by
  have hle := hT.betaOp_le_zero
  conv_lhs at hle => rw [← Nat.sub_add_cancel hT.1, betaOp_succ]
  exact sub_nonpos.mp hle

/-- Every $2$-concave operator on a Hilbert space is expansive. -/
theorem IsMConcave.isExpansive_of_two {T : H →L[𝕜] H} (hT : T.IsMConcave 2) : T.IsExpansive :=
  (isExpansive_iff_betaOp_one_nonneg T).mpr hT.betaOp_pred_nonneg

end Concave

/-! ### $m$-isometric and strictly $m$-isometric operators -/

section MIsometric

variable [CompleteSpace H]

/-- An operator `T : H →L[𝕜] H` is **$m$-isometric** if `1 ≤ m` and `T.betaOp m = 0`. -/
def IsMIsometric (T : H →L[𝕜] H) (m : ℕ) : Prop :=
  1 ≤ m ∧ T.betaOp m = 0

/-- Definitional characterization of `ContinuousLinearMap.IsMIsometric`. -/
theorem isMIsometric_def (T : H →L[𝕜] H) (m : ℕ) :
    T.IsMIsometric m ↔ 1 ≤ m ∧ T.betaOp m = 0 := Iff.rfl

@[simp, grind =]
theorem isMIsometric_iff {T : H →L[𝕜] H} {m : ℕ} :
    T.IsMIsometric m ↔ 1 ≤ m ∧ T.betaOp m = 0 := Iff.rfl

theorem IsMIsometric.one_le {T : H →L[𝕜] H} {m : ℕ} (hT : T.IsMIsometric m) : 1 ≤ m := hT.1

theorem IsMIsometric.betaOp_eq_zero {T : H →L[𝕜] H} {m : ℕ} (hT : T.IsMIsometric m) :
    T.betaOp m = 0 := hT.2

/-- Every $m$-isometric operator is $m$-concave. -/
theorem IsMIsometric.isMConcave {T : H →L[𝕜] H} {m : ℕ} (hT : T.IsMIsometric m) :
    T.IsMConcave m :=
  ⟨hT.1, hT.2.le⟩

/-- Forward-difference characterization of $m$-isometricity: `T` is $m$-isometric iff `1 ≤ m` and
`Δ_[1]^[m] (k ↦ ‖(T ^ k) x‖ ^ 2) n = 0` for all `x` and `n`. -/
theorem isMIsometric_iff_fwdDiff_iter_eq_zero (T : H →L[𝕜] H) (m : ℕ) :
    T.IsMIsometric m ↔
      1 ≤ m ∧ ∀ (x : H) (n : ℕ), Δ_[1]^[m] (fun k ↦ ‖(T ^ k) x‖ ^ 2) n = 0 := by
  rw [isMIsometric_iff, betaOp_eq_zero_iff]
  refine and_congr_right fun _ ↦ ⟨fun h x n ↦ ?_, fun h x ↦ ?_⟩
  · rw [fwdDiff_iter_norm_sq_eq_re_inner_betaOp]; exact h ((T ^ n) x)
  · have h0 := h x 0
    rwa [fwdDiff_iter_norm_sq_eq_re_inner_betaOp, pow_zero, one_apply_eq_self] at h0

/-- A bounded operator is `1`-isometric if and only if it is an isometry. -/
theorem isMIsometric_one_iff_isometry {T : H →L[𝕜] H} : T.IsMIsometric 1 ↔ Isometry T := by
  rw [isMIsometric_iff, betaOp_one, sub_eq_zero, isometry_iff_adjoint_comp_self]
  exact and_iff_right le_rfl

/-- Every $m$-isometry is an $n$-isometry for all `n ≥ m`. -/
theorem IsMIsometric.mono {T : H →L[𝕜] H} {m n : ℕ} (hT : T.IsMIsometric m) (hmn : m ≤ n) :
    T.IsMIsometric n := by
  refine ⟨hT.1.trans hmn, ?_⟩
  induction hmn with
  | refl => exact hT.2
  | @step k _ ih => rw [betaOp_succ, ih, zero_comp, comp_zero, sub_zero]

/-- Isometric conjugation preserves `ContinuousLinearMap.IsMIsometric`. -/
theorem IsMIsometric.conj {H' : Type*} [NormedAddCommGroup H'] [InnerProductSpace 𝕜 H']
    [CompleteSpace H'] {T : H →L[𝕜] H} {m : ℕ} (hT : T.IsMIsometric m) (e : H ≃ₗᵢ[𝕜] H') :
    (e.conjStarAlgEquiv T).IsMIsometric m :=
  ⟨hT.1, by rw [betaOp_conj, hT.2, map_zero]⟩

/-- An operator `T : H →L[𝕜] H` is **strictly $m$-isometric** if it is $m$-isometric and
`T.betaOp (m - 1) ≠ 0`. -/
def IsStrictMIsometric (T : H →L[𝕜] H) (m : ℕ) : Prop :=
  T.IsMIsometric m ∧ T.betaOp (m - 1) ≠ 0

/-- Definitional characterization of `ContinuousLinearMap.IsStrictMIsometric`. -/
theorem isStrictMIsometric_def (T : H →L[𝕜] H) (m : ℕ) :
    T.IsStrictMIsometric m ↔ T.IsMIsometric m ∧ T.betaOp (m - 1) ≠ 0 := Iff.rfl

/-- Characterization of `ContinuousLinearMap.IsStrictMIsometric`. -/
theorem isStrictMIsometric_iff {T : H →L[𝕜] H} {m : ℕ} :
    T.IsStrictMIsometric m ↔ T.IsMIsometric m ∧ T.betaOp (m - 1) ≠ 0 := Iff.rfl

theorem IsStrictMIsometric.isMIsometric {T : H →L[𝕜] H} {m : ℕ} (hT : T.IsStrictMIsometric m) :
    T.IsMIsometric m := hT.1

theorem IsStrictMIsometric.betaOp_pred_ne_zero {T : H →L[𝕜] H} {m : ℕ}
    (hT : T.IsStrictMIsometric m) : T.betaOp (m - 1) ≠ 0 := hT.2

/-- For `2 ≤ m`, strict $m$-isometricity is equivalent to being $m$-isometric and not
`(m - 1)`-isometric. -/
theorem isStrictMIsometric_iff_not_pred {T : H →L[𝕜] H} {m : ℕ} (hm : 2 ≤ m) :
    T.IsStrictMIsometric m ↔ T.IsMIsometric m ∧ ¬ T.IsMIsometric (m - 1) := by
  have hm1 : 1 ≤ m - 1 := by omega
  rw [isStrictMIsometric_iff, isMIsometric_iff]
  exact and_congr_right fun _ ↦ ⟨fun hne ⟨_, h0⟩ ↦ hne h0, fun hnot h0 ↦ hnot ⟨hm1, h0⟩⟩

theorem IsStrictMIsometric.not_pred_isMIsometric {T : H →L[𝕜] H} {m : ℕ}
    (hT : T.IsStrictMIsometric m) (hm : 2 ≤ m) : ¬ T.IsMIsometric (m - 1) :=
  ((isStrictMIsometric_iff_not_pred hm).mp hT).2

/-- A bounded operator is strictly `1`-isometric iff it is an isometry on a nontrivial Hilbert
space. -/
theorem isStrictMIsometric_one_iff {T : H →L[𝕜] H} :
    T.IsStrictMIsometric 1 ↔ Isometry T ∧ Nontrivial H := by
  rw [isStrictMIsometric_iff, isMIsometric_one_iff_isometry, Nat.sub_self, betaOp_zero]
  refine and_congr_right fun _ ↦ ⟨fun h ↦ nontrivial_iff_exists_ne 0 |>.mpr ?_, fun _ h ↦ ?_⟩
  · by_contra! hsub
    apply h
    ext x
    simp [hsub x]
  · obtain ⟨x, hx⟩ := exists_ne (0 : H)
    have h0 := DFunLike.congr_fun h x
    simp only [one_apply_eq_self, zero_apply] at h0
    exact hx h0

/-- Isometric conjugation preserves `ContinuousLinearMap.IsStrictMIsometric`. -/
theorem IsStrictMIsometric.conj {H' : Type*} [NormedAddCommGroup H'] [InnerProductSpace 𝕜 H']
    [CompleteSpace H'] {T : H →L[𝕜] H} {m : ℕ} (hT : T.IsStrictMIsometric m)
    (e : H ≃ₗᵢ[𝕜] H') : (e.conjStarAlgEquiv T).IsStrictMIsometric m :=
  ⟨hT.1.conj e, fun h ↦ hT.2 (e.conjStarAlgEquiv.injective (by simpa [betaOp_conj] using h))⟩

end MIsometric

end BetaAndConcave

end ContinuousLinearMap

/-! ### Strict positivity helpers -/

section StrictPositivity

open ContinuousLinearMap

namespace IsStrictlyPositive

open scoped ComplexOrder

/-- A strictly positive Hilbert-space operator has strictly positive real quadratic form on every
nonzero vector. -/
theorem pos_re_inner_of_ne_zero {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] {B : H →L[𝕜] H}
    (hB : IsStrictlyPositive B) {x : H} (hx : x ≠ 0) : 0 < RCLike.re ⟪B x, x⟫_𝕜 := by
  have hpos : B.IsPositive := nonneg_iff_isPositive.mp hB.nonneg
  refine lt_of_le_of_ne (hpos.re_inner_nonneg_left x) fun h0 ↦ hx ?_
  have hbound (y : H) : RCLike.re ⟪B y, y⟫_𝕜 ≤ ‖B‖ * ‖y‖ ^ 2 := by
    calc RCLike.re ⟪B y, y⟫_𝕜 ≤ ‖B y‖ * ‖y‖ := re_inner_le_norm (B y) y
      _ ≤ (‖B‖ * ‖y‖) * ‖y‖ := mul_le_mul_of_nonneg_right (B.le_opNorm y) (norm_nonneg y)
      _ = ‖B‖ * ‖y‖ ^ 2 := by ring
  have hsq := hpos.norm_apply_sq_le_mul_re_inner hbound x
  rw [← h0, mul_zero] at hsq
  have hBx : B x = 0 :=
    norm_eq_zero.mp ((pow_eq_zero_iff two_ne_zero).mp (le_antisymm hsq (sq_nonneg _)))
  obtain ⟨u, hu⟩ := hB.isUnit
  have huBx : ((u⁻¹ : (H →L[𝕜] H)ˣ) : H →L[𝕜] H) (B x) = 0 := by rw [hBx, map_zero]
  rw [← hu] at huBx
  change ((u⁻¹ * u : (H →L[𝕜] H)ˣ) : H →L[𝕜] H) x = 0 at huBx
  simpa using huBx

/-- On a complex inner product space, a strictly positive operator satisfies `0 < ⟪B x, x⟫_ℂ`
for all nonzero vectors `x`. -/
theorem pos_inner_complex_of_ne_zero {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] {B : E →L[ℂ] E} (hB : IsStrictlyPositive B)
    {x : E} (hx : x ≠ 0) : 0 < ⟪B x, x⟫_ℂ := by
  have hreal := ((isPositive_iff_complex B).mp (nonneg_iff_isPositive.mp hB.nonneg) x).1
  rw [← hreal, Complex.zero_lt_real]
  exact hB.pos_re_inner_of_ne_zero hx

end IsStrictlyPositive

namespace ContinuousLinearMap

open scoped ComplexOrder

/-- Any operator `B ≥ 1` on a Hilbert space is strictly positive. -/
theorem isStrictlyPositive_of_one_le {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [CompleteSpace H] {B : H →L[𝕜] H} (hB : 1 ≤ B) :
    IsStrictlyPositive B := by
  have hsub_pos : (B - 1).IsPositive := nonneg_iff_isPositive.mp (sub_nonneg.mpr hB)
  refine IsStrictlyPositive.iff_of_unital.mpr
    ⟨(nonneg_iff_isPositive.mpr isPositive_one).trans hB, ?_⟩
  rw [← add_sub_cancel 1 B]
  exact hsub_pos.isUnit_one_add

/-- If `A ≤ 0` on a Hilbert space, then `1 - A` is strictly positive. -/
theorem isStrictlyPositive_one_sub_of_nonpos {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [CompleteSpace H] {A : H →L[𝕜] H} (hA : A ≤ 0) :
    IsStrictlyPositive (1 - A) :=
  isStrictlyPositive_of_one_le (sub_eq_add_neg 1 A ▸ le_add_of_nonneg_right (neg_nonneg.mpr hA))

/-- Characterization of `IsStrictlyPositive` on a complex inner product space via invertibility
and strictly positive inner products on nonzero vectors. -/
theorem isStrictlyPositive_iff_complex {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (B : E →L[ℂ] E) :
    IsStrictlyPositive B ↔ IsUnit B ∧ ∀ x : E, x ≠ 0 → 0 < ⟪B x, x⟫_ℂ := by
  refine ⟨fun hB ↦ ⟨hB.isUnit, fun x hx ↦ hB.pos_inner_complex_of_ne_zero hx⟩,
    fun ⟨hunit, hpos⟩ ↦ IsStrictlyPositive.iff_of_unital.mpr ⟨nonneg_iff_isPositive.mpr ?_, hunit⟩⟩
  rw [isPositive_iff_complex]
  intro x
  by_cases hx : x = 0
  · subst hx; simp
  · obtain ⟨hre, him⟩ := Complex.pos_iff.mp (hpos x hx)
    refine ⟨Complex.ext ?_ ?_, hre.le⟩
    · simp
    · simpa [Complex.ofReal_im] using him

end ContinuousLinearMap

end StrictPositivity

namespace OperatorDilation

open ContinuousLinearMap

section SingleDilation

variable {𝕜 H K : Type*} [RCLike 𝕜]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [NormedAddCommGroup K] [InnerProductSpace 𝕜 K]

/-- An operator `S : K →L[𝕜] K` together with an isometric embedding `j : H →ₗᵢ[𝕜] K` is a
**dilation** of `T : H →L[𝕜] H` if `j† ∘L S^n ∘L j = T^n` for all `n : ℕ`. -/
def IsDilation [CompleteSpace H] [CompleteSpace K] (T : H →L[𝕜] H) (j : H →ₗᵢ[𝕜] K)
    (S : K →L[𝕜] K) : Prop :=
  ∀ n : ℕ, (S ^ n).compression j.toContinuousLinearMap = T ^ n

/-- Definitional characterization of `OperatorDilation.IsDilation`. -/
theorem isDilation_def [CompleteSpace H] [CompleteSpace K] (T : H →L[𝕜] H) (j : H →ₗᵢ[𝕜] K)
    (S : K →L[𝕜] K) :
    IsDilation T j S ↔ ∀ n : ℕ, (S ^ n).compression j.toContinuousLinearMap = T ^ n :=
  Iff.rfl

@[simp, grind =]
theorem isDilation_iff [CompleteSpace H] [CompleteSpace K] {T : H →L[𝕜] H} {j : H →ₗᵢ[𝕜] K}
    {S : K →L[𝕜] K} :
    IsDilation T j S ↔ ∀ n : ℕ, (S ^ n).compression j.toContinuousLinearMap = T ^ n :=
  Iff.rfl

theorem IsDilation.compression_pow [CompleteSpace H] [CompleteSpace K] {T : H →L[𝕜] H}
    {j : H →ₗᵢ[𝕜] K} {S : K →L[𝕜] K} (h : IsDilation T j S) (n : ℕ) :
    (S ^ n).compression j.toContinuousLinearMap = T ^ n :=
  h n

private lemma linearIsometry_comp_adjoint_eq_starProjection [CompleteSpace H] [CompleteSpace K]
    (j : H →ₗᵢ[𝕜] K) [(LinearMap.range j.toLinearMap).HasOrthogonalProjection] :
    j.toContinuousLinearMap ∘L j.toContinuousLinearMap† =
      (LinearMap.range j.toLinearMap).starProjection := by
  ext k
  refine eq_comm.mp (Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    ⟨(j.toContinuousLinearMap†) k, rfl⟩ fun w hw ↦ ?_)
  obtain ⟨u, rfl⟩ := hw
  change ⟪k - j ((j.toContinuousLinearMap†) k), j u⟫_𝕜 = 0
  rw [inner_sub_left, j.inner_map_map]
  change ⟪k, j.toContinuousLinearMap u⟫_𝕜 - ⟪(j.toContinuousLinearMap†) k, u⟫_𝕜 = 0
  rw [adjoint_inner_left, sub_self]

/-- Compression formulation of `IsDilation` in terms of the orthogonal projection onto `range j`.
-/
theorem isDilation_iff_starProjection [CompleteSpace H] [CompleteSpace K] {T : H →L[𝕜] H}
    {j : H →ₗᵢ[𝕜] K} {S : K →L[𝕜] K} [(LinearMap.range j.toLinearMap).HasOrthogonalProjection] :
    IsDilation T j S ↔
      ∀ (n : ℕ) (h : H),
        (LinearMap.range j.toLinearMap).starProjection ((S ^ n) (j h)) = j ((T ^ n) h) := by
  have hproj := linearIsometry_comp_adjoint_eq_starProjection j
  refine ⟨fun h n x ↦ ?_, fun h n ↦ ?_⟩
  · have hcomp := congrArg (fun A : H →L[𝕜] H ↦ j (A x)) (h n)
    have hlhs : j (((S ^ n).compression j.toContinuousLinearMap) x) =
        (LinearMap.range j.toLinearMap).starProjection ((S ^ n) (j x)) := by
      rw [compression_apply]
      change (j.toContinuousLinearMap ∘L j.toContinuousLinearMap†) ((S ^ n) (j x)) = _
      rw [hproj]
    exact hlhs.symm.trans hcomp
  · ext x
    apply j.injective
    have hlhs : j (((S ^ n).compression j.toContinuousLinearMap) x) =
        (LinearMap.range j.toLinearMap).starProjection ((S ^ n) (j x)) := by
      rw [compression_apply]
      change (j.toContinuousLinearMap ∘L j.toContinuousLinearMap†) ((S ^ n) (j x)) = _
      rw [hproj]
    exact hlhs.trans (h n x)

/-- A dilation `(j, S)` is **minimal** if the closed linear span of `{(S^n) (j h) | n, h}` is `⊤`.
-/
def IsMinimalSingleDilation (j : H →ₗᵢ[𝕜] K) (S : K →L[𝕜] K) : Prop :=
  (Submodule.span 𝕜 {k : K | ∃ (n : ℕ) (h : H), (S ^ n) (j h) = k}).topologicalClosure = ⊤

/-- Definitional characterization of `OperatorDilation.IsMinimalSingleDilation`. -/
theorem isMinimalSingleDilation_def (j : H →ₗᵢ[𝕜] K) (S : K →L[𝕜] K) :
    IsMinimalSingleDilation j S ↔
      (Submodule.span 𝕜 {k : K | ∃ (n : ℕ) (h : H), (S ^ n) (j h) = k}).topologicalClosure = ⊤ :=
  Iff.rfl

@[simp, grind =]
theorem isMinimalSingleDilation_iff {j : H →ₗᵢ[𝕜] K} {S : K →L[𝕜] K} :
    IsMinimalSingleDilation j S ↔
      (Submodule.span 𝕜 {k : K | ∃ (n : ℕ) (h : H), (S ^ n) (j h) = k}).topologicalClosure = ⊤ :=
  Iff.rfl

/-- Bridge between single-operator minimality `IsMinimalSingleDilation` and the multivariable
`IsMinimalDilation` indexed by `Unit`. -/
theorem isMinimalSingleDilation_iff_isMinimalDilation (j : H →ₗᵢ[𝕜] K) (S : K →L[𝕜] K) :
    IsMinimalSingleDilation j S ↔ IsMinimalDilation j (fun _ : Unit ↦ S) := by
  rw [isMinimalSingleDilation_iff, isMinimalDilation_iff]
  have hset :
      {k : K | ∃ (n : ℕ) (h : H), (S ^ n) (j h) = k} =
        {k : K | ∃ (α : Unit →₀ ℕ) (h : H), monomialOp (fun _ : Unit ↦ S) α (j h) = k} := by
    ext k
    constructor
    · rintro ⟨n, h, rfl⟩
      exact ⟨Finsupp.single () n, h, by rw [monomialOp_single]⟩
    · rintro ⟨α, h, rfl⟩
      refine ⟨α (), h, ?_⟩
      have hα : α = Finsupp.single () (α ()) := Finsupp.unique_single α
      conv_rhs => rw [hα, monomialOp_single]
  rw [hset]

/-- Orthogonal-complement characterization of minimal single-operator dilations. -/
theorem isMinimalSingleDilation_iff_orthogonal_eq_bot [CompleteSpace K]
    (j : H →ₗᵢ[𝕜] K) (S : K →L[𝕜] K) :
    IsMinimalSingleDilation j S ↔
      (Submodule.span 𝕜 {k : K | ∃ (n : ℕ) (h : H), (S ^ n) (j h) = k})ᗮ = ⊥ :=
  Submodule.topologicalClosure_eq_top_iff

/-- Inner-product orthogonality criterion for minimal single-operator dilations. -/
theorem isMinimalSingleDilation_iff_forall_inner_eq_zero [CompleteSpace K]
    (j : H →ₗᵢ[𝕜] K) (S : K →L[𝕜] K) :
    IsMinimalSingleDilation j S ↔
      ∀ k : K, (∀ (n : ℕ) (h : H), ⟪k, (S ^ n) (j h)⟫_𝕜 = 0) → k = 0 := by
  rw [isMinimalSingleDilation_iff_orthogonal_eq_bot, Submodule.eq_bot_iff]
  refine ⟨fun horth k hk ↦ horth k ?_, fun h k hk ↦ h k fun n h₀ ↦ ?_⟩
  · rw [Submodule.mem_orthogonal]
    intro v hv
    refine Submodule.span_induction (fun _ hz ↦ ?_) (by simp)
      (fun u v _ _ hu hv ↦ by
        change ⟪u, k⟫_𝕜 = 0 at hu; change ⟪v, k⟫_𝕜 = 0 at hv
        rw [inner_add_left, hu, hv, add_zero])
      (fun c u _ hu ↦ by
        change ⟪u, k⟫_𝕜 = 0 at hu
        rw [inner_smul_left, hu, mul_zero]) hv
    rcases hz with ⟨n, h₀, rfl⟩
    rw [inner_eq_zero_symm]
    exact hk n h₀
  · rw [inner_eq_zero_symm]
    exact hk _ (Submodule.subset_span ⟨n, h₀, rfl⟩)

section DilationIsomorphism

variable {K₁ K₂ K₃ : Type*}
  [NormedAddCommGroup K₁] [InnerProductSpace 𝕜 K₁]
  [NormedAddCommGroup K₂] [InnerProductSpace 𝕜 K₂]
  [NormedAddCommGroup K₃] [InnerProductSpace 𝕜 K₃]

/-- Two dilations `(j₁, S₁)` and `(j₂, S₂)` of operators on `H` are **isomorphic** if there is a
unitary operator (linear isometric equivalence) `V : K₁ ≃ₗᵢ[𝕜] K₂` satisfying `V (j₁ h) = j₂ h`
for all `h : H` and `V ∘L S₁ = S₂ ∘L V`. -/
def AreDilationsIsomorphic (j₁ : H →ₗᵢ[𝕜] K₁) (S₁ : K₁ →L[𝕜] K₁)
    (j₂ : H →ₗᵢ[𝕜] K₂) (S₂ : K₂ →L[𝕜] K₂) : Prop :=
  ∃ V : K₁ ≃ₗᵢ[𝕜] K₂,
    (∀ h : H, V (j₁ h) = j₂ h) ∧ (V : K₁ →L[𝕜] K₂) ∘L S₁ = S₂ ∘L (V : K₁ →L[𝕜] K₂)

/-- Definitional characterization of `OperatorDilation.AreDilationsIsomorphic`. -/
theorem areDilationsIsomorphic_def (j₁ : H →ₗᵢ[𝕜] K₁) (S₁ : K₁ →L[𝕜] K₁)
    (j₂ : H →ₗᵢ[𝕜] K₂) (S₂ : K₂ →L[𝕜] K₂) :
    AreDilationsIsomorphic j₁ S₁ j₂ S₂ ↔
      ∃ V : K₁ ≃ₗᵢ[𝕜] K₂,
        (∀ h : H, V (j₁ h) = j₂ h) ∧ (V : K₁ →L[𝕜] K₂) ∘L S₁ = S₂ ∘L (V : K₁ →L[𝕜] K₂) :=
  Iff.rfl

/-- Characterization of `OperatorDilation.AreDilationsIsomorphic`. -/
theorem areDilationsIsomorphic_iff {j₁ : H →ₗᵢ[𝕜] K₁} {S₁ : K₁ →L[𝕜] K₁}
    {j₂ : H →ₗᵢ[𝕜] K₂} {S₂ : K₂ →L[𝕜] K₂} :
    AreDilationsIsomorphic j₁ S₁ j₂ S₂ ↔
      ∃ V : K₁ ≃ₗᵢ[𝕜] K₂,
        (∀ h : H, V (j₁ h) = j₂ h) ∧ (V : K₁ →L[𝕜] K₂) ∘L S₁ = S₂ ∘L (V : K₁ →L[𝕜] K₂) :=
  Iff.rfl

/-- Reflexivity of `OperatorDilation.AreDilationsIsomorphic`. -/
theorem AreDilationsIsomorphic.refl (j : H →ₗᵢ[𝕜] K) (S : K →L[𝕜] K) :
    AreDilationsIsomorphic j S j S :=
  ⟨.refl 𝕜 K, fun _ ↦ rfl, rfl⟩

/-- Symmetry of `OperatorDilation.AreDilationsIsomorphic`. -/
theorem AreDilationsIsomorphic.symm {j₁ : H →ₗᵢ[𝕜] K₁} {S₁ : K₁ →L[𝕜] K₁}
    {j₂ : H →ₗᵢ[𝕜] K₂} {S₂ : K₂ →L[𝕜] K₂} (hiso : AreDilationsIsomorphic j₁ S₁ j₂ S₂) :
    AreDilationsIsomorphic j₂ S₂ j₁ S₁ := by
  obtain ⟨V, hj, hS⟩ := hiso
  refine ⟨V.symm, fun h ↦ V.symm_apply_eq.mpr (hj h).symm, ?_⟩
  ext x
  have hpt := congrArg V.symm (DFunLike.congr_fun hS (V.symm x))
  change V.symm (V (S₁ (V.symm x))) = V.symm (S₂ (V (V.symm x))) at hpt
  rw [V.symm_apply_apply, V.apply_symm_apply] at hpt
  exact hpt.symm

/-- Transitivity of `OperatorDilation.AreDilationsIsomorphic`. -/
theorem AreDilationsIsomorphic.trans {j₁ : H →ₗᵢ[𝕜] K₁} {S₁ : K₁ →L[𝕜] K₁}
    {j₂ : H →ₗᵢ[𝕜] K₂} {S₂ : K₂ →L[𝕜] K₂} {j₃ : H →ₗᵢ[𝕜] K₃} {S₃ : K₃ →L[𝕜] K₃}
    (h₁₂ : AreDilationsIsomorphic j₁ S₁ j₂ S₂) (h₂₃ : AreDilationsIsomorphic j₂ S₂ j₃ S₃) :
    AreDilationsIsomorphic j₁ S₁ j₃ S₃ := by
  obtain ⟨V₁, hj₁, hS₁⟩ := h₁₂
  obtain ⟨V₂, hj₂, hS₂⟩ := h₂₃
  refine ⟨V₁.trans V₂, fun h ↦ by simp only [LinearIsometryEquiv.trans_apply, hj₁, hj₂], ?_⟩
  ext x
  have p1 : V₁ (S₁ x) = S₂ (V₁ x) := DFunLike.congr_fun hS₁ x
  have p2 : V₂ (S₂ (V₁ x)) = S₃ (V₂ (V₁ x)) := DFunLike.congr_fun hS₂ (V₁ x)
  change V₂ (V₁ (S₁ x)) = S₃ (V₂ (V₁ x))
  rw [p1, p2]

/-- Isomorphic pairs preserve the property of being a dilation of `T`. -/
theorem AreDilationsIsomorphic.isDilation [CompleteSpace H] [CompleteSpace K₁] [CompleteSpace K₂]
    {T : H →L[𝕜] H} {j₁ : H →ₗᵢ[𝕜] K₁} {S₁ : K₁ →L[𝕜] K₁} {j₂ : H →ₗᵢ[𝕜] K₂}
    {S₂ : K₂ →L[𝕜] K₂} (hiso : AreDilationsIsomorphic j₁ S₁ j₂ S₂) (h₁ : IsDilation T j₁ S₁) :
    IsDilation T j₂ S₂ := by
  obtain ⟨V, hj, hS⟩ := hiso
  have hpow (n : ℕ) : (V : K₁ →L[𝕜] K₂) ∘L (S₁ ^ n) = (S₂ ^ n) ∘L (V : K₁ →L[𝕜] K₂) := by
    induction n with
    | zero => simp [one_def]
    | succ n ihn =>
      rw [pow_succ', pow_succ']
      change (V : K₁ →L[𝕜] K₂) ∘L (S₁ ∘L S₁ ^ n) = (S₂ ∘L S₂ ^ n) ∘L (V : K₁ →L[𝕜] K₂)
      rw [← comp_assoc, hS, comp_assoc, ihn, ← comp_assoc]
  have hjcomp : (V : K₁ →L[𝕜] K₂) ∘L j₁.toContinuousLinearMap = j₂.toContinuousLinearMap := by
    ext h; exact hj h
  intro n
  have hVV : (V.symm : K₂ →L[𝕜] K₁) ∘L (V : K₁ →L[𝕜] K₂) = 1 := by ext x; simp
  calc (S₂ ^ n).compression j₂.toContinuousLinearMap
      = j₁.toContinuousLinearMap† ∘L ((V : K₁ →L[𝕜] K₂)† ∘L
          (((S₂ ^ n) ∘L (V : K₁ →L[𝕜] K₂)) ∘L j₁.toContinuousLinearMap)) := by
        rw [compression_def, ← hjcomp, adjoint_comp]
        simp only [comp_assoc]
    _ = j₁.toContinuousLinearMap† ∘L (((V.symm : K₂ →L[𝕜] K₁) ∘L (V : K₁ →L[𝕜] K₂)) ∘L
          ((S₁ ^ n) ∘L j₁.toContinuousLinearMap)) := by
        rw [← hpow n, V.adjoint_eq_symm]
        simp only [comp_assoc]
    _ = (S₁ ^ n).compression j₁.toContinuousLinearMap := by
        rw [hVV, one_def, id_comp, compression_def]
    _ = T ^ n := h₁ n

/-- Isomorphic dilations preserve minimality. -/
theorem AreDilationsIsomorphic.isMinimalSingleDilation {j₁ : H →ₗᵢ[𝕜] K₁} {S₁ : K₁ →L[𝕜] K₁}
    {j₂ : H →ₗᵢ[𝕜] K₂} {S₂ : K₂ →L[𝕜] K₂} (hiso : AreDilationsIsomorphic j₁ S₁ j₂ S₂)
    (hmin : IsMinimalSingleDilation j₁ S₁) : IsMinimalSingleDilation j₂ S₂ := by
  obtain ⟨V, hj, hS⟩ := hiso
  have hpow (n : ℕ) (h : H) : V ((S₁ ^ n) (j₁ h)) = (S₂ ^ n) (j₂ h) := by
    induction n with
    | zero => simpa only [pow_zero, one_apply_eq_self] using hj h
    | succ n ihn =>
      rw [pow_succ', ContinuousLinearMap.mul_def, comp_apply, pow_succ',
        ContinuousLinearMap.mul_def, comp_apply, ← ihn]
      exact DFunLike.congr_fun hS ((S₁ ^ n) (j₁ h))
  let A₁ := Submodule.span 𝕜 {k : K₁ | ∃ (n : ℕ) (h : H), (S₁ ^ n) (j₁ h) = k}
  let A₂ := Submodule.span 𝕜 {k : K₂ | ∃ (n : ℕ) (h : H), (S₂ ^ n) (j₂ h) = k}
  have himg : A₁.map V.toLinearMap ≤ A₂ := by
    rw [Submodule.map_le_iff_le_comap, Submodule.span_le]
    rintro _ ⟨n, h, rfl⟩
    change V ((S₁ ^ n) (j₁ h)) ∈ A₂
    rw [hpow n h]
    exact Submodule.subset_span ⟨n, h, rfl⟩
  rw [isMinimalSingleDilation_iff, eq_top_iff]
  intro y _
  have hmem : V.symm y ∈ closure (A₁ : Set K₁) := by
    change V.symm y ∈ A₁.topologicalClosure
    rw [hmin]
    trivial
  have hy : y ∈ V '' closure (A₁ : Set K₁) := ⟨V.symm y, hmem, V.apply_symm_apply y⟩
  have hcl : V '' closure (A₁ : Set K₁) = closure (V '' (A₁ : Set K₁)) :=
    V.toHomeomorph.image_closure (A₁ : Set K₁)
  rw [hcl] at hy
  exact closure_mono (fun z hz ↦ by
    rcases hz with ⟨w, hw, rfl⟩
    exact himg (Submodule.mem_map_of_mem hw)) hy

/-- Isomorphic operators preserve `ContinuousLinearMap.IsExpansive`. -/
theorem AreDilationsIsomorphic.isExpansive {j₁ : H →ₗᵢ[𝕜] K₁} {S₁ : K₁ →L[𝕜] K₁}
    {j₂ : H →ₗᵢ[𝕜] K₂} {S₂ : K₂ →L[𝕜] K₂} (hiso : AreDilationsIsomorphic j₁ S₁ j₂ S₂)
    (h₁ : S₁.IsExpansive) : S₂.IsExpansive := by
  obtain ⟨V, _, hS⟩ := hiso
  have hconj : S₂ = (V : K₁ →L[𝕜] K₂) ∘L S₁ ∘L (V.symm : K₂ →L[𝕜] K₁) := by
    ext x
    have hpt := DFunLike.congr_fun hS (V.symm x)
    change V (S₁ (V.symm x)) = S₂ (V (V.symm x)) at hpt
    rw [V.apply_symm_apply] at hpt
    exact hpt.symm
  rw [hconj]
  exact h₁.conj V

private lemma conjStarAlgEquiv_eq_of_intertwine [CompleteSpace K₁] [CompleteSpace K₂]
    {S₁ : K₁ →L[𝕜] K₁} {S₂ : K₂ →L[𝕜] K₂} (V : K₁ ≃ₗᵢ[𝕜] K₂)
    (hS : (V : K₁ →L[𝕜] K₂) ∘L S₁ = S₂ ∘L (V : K₁ →L[𝕜] K₂)) :
    S₂ = V.conjStarAlgEquiv S₁ := by
  ext x
  have hpt := DFunLike.congr_fun hS (V.symm x)
  change V (S₁ (V.symm x)) = S₂ (V (V.symm x)) at hpt
  rw [V.apply_symm_apply] at hpt
  exact hpt.symm

/-- Isomorphic operators preserve `ContinuousLinearMap.IsMConcave`. -/
theorem AreDilationsIsomorphic.isMConcave [CompleteSpace K₁] [CompleteSpace K₂]
    {j₁ : H →ₗᵢ[𝕜] K₁} {S₁ : K₁ →L[𝕜] K₁} {j₂ : H →ₗᵢ[𝕜] K₂} {S₂ : K₂ →L[𝕜] K₂}
    (hiso : AreDilationsIsomorphic j₁ S₁ j₂ S₂) {m : ℕ} (h₁ : S₁.IsMConcave m) :
    S₂.IsMConcave m := by
  obtain ⟨V, _, hS⟩ := hiso
  rw [conjStarAlgEquiv_eq_of_intertwine V hS]
  exact h₁.conj V

/-- Isomorphic operators preserve `ContinuousLinearMap.IsMIsometric`. -/
theorem AreDilationsIsomorphic.isMIsometric [CompleteSpace K₁] [CompleteSpace K₂]
    {j₁ : H →ₗᵢ[𝕜] K₁} {S₁ : K₁ →L[𝕜] K₁} {j₂ : H →ₗᵢ[𝕜] K₂} {S₂ : K₂ →L[𝕜] K₂}
    (hiso : AreDilationsIsomorphic j₁ S₁ j₂ S₂) {m : ℕ} (h₁ : S₁.IsMIsometric m) :
    S₂.IsMIsometric m := by
  obtain ⟨V, _, hS⟩ := hiso
  rw [conjStarAlgEquiv_eq_of_intertwine V hS]
  exact h₁.conj V

/-- Isomorphic operators preserve `ContinuousLinearMap.IsStrictMIsometric`. -/
theorem AreDilationsIsomorphic.isStrictMIsometric [CompleteSpace K₁] [CompleteSpace K₂]
    {j₁ : H →ₗᵢ[𝕜] K₁} {S₁ : K₁ →L[𝕜] K₁} {j₂ : H →ₗᵢ[𝕜] K₂} {S₂ : K₂ →L[𝕜] K₂}
    (hiso : AreDilationsIsomorphic j₁ S₁ j₂ S₂) {m : ℕ} (h₁ : S₁.IsStrictMIsometric m) :
    S₂.IsStrictMIsometric m := by
  obtain ⟨V, _, hS⟩ := hiso
  rw [conjStarAlgEquiv_eq_of_intertwine V hS]
  exact h₁.conj V

end DilationIsomorphism

end SingleDilation

/-! ### Concrete witnesses on `EuclideanSpace 𝕜 (Fin 2)` -/

section Witnesses

/-- The rank-one nilpotent Jordan shift `x ↦ ⟪e₁, x⟫ • e₀` on `EuclideanSpace 𝕜 (Fin 2)`. -/
noncomputable def jordanNilpotent (𝕜 : Type*) [RCLike 𝕜] :
    EuclideanSpace 𝕜 (Fin 2) →L[𝕜] EuclideanSpace 𝕜 (Fin 2) :=
  (innerSL 𝕜 (EuclideanSpace.single (1 : Fin 2) (1 : 𝕜))).smulRight
    (EuclideanSpace.single (0 : Fin 2) (1 : 𝕜))

/-- Definitional formula for `OperatorDilation.jordanNilpotent`. -/
theorem jordanNilpotent_def (𝕜 : Type*) [RCLike 𝕜] :
    jordanNilpotent 𝕜 =
      (innerSL 𝕜 (EuclideanSpace.single (1 : Fin 2) (1 : 𝕜))).smulRight
        (EuclideanSpace.single (0 : Fin 2) (1 : 𝕜)) := by rfl

/-- Coordinate action of `OperatorDilation.jordanNilpotent`. -/
@[simp, grind =]
theorem jordanNilpotent_apply {𝕜 : Type*} [RCLike 𝕜] (x : EuclideanSpace 𝕜 (Fin 2)) :
    jordanNilpotent 𝕜 x = x 1 • EuclideanSpace.single (0 : Fin 2) (1 : 𝕜) := by
  rw [jordanNilpotent, smulRight_apply, innerSL_apply_apply, EuclideanSpace.inner_single_left]
  simp

private lemma jordanNilpotent_comp_self {𝕜 : Type*} [RCLike 𝕜] :
    jordanNilpotent 𝕜 ∘L jordanNilpotent 𝕜 = 0 := by
  ext x i
  simp only [comp_apply, jordanNilpotent_apply, zero_apply, PiLp.zero_apply, PiLp.smul_apply,
    PiLp.single_apply, smul_eq_mul]
  fin_cases i <;> simp

private lemma one_add_jordanNilpotent_pow_apply {𝕜 : Type*} [RCLike 𝕜] (k : ℕ)
    (x : EuclideanSpace 𝕜 (Fin 2)) :
    ((1 + jordanNilpotent 𝕜) ^ k) x = x + (k : 𝕜) • jordanNilpotent 𝕜 x := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', ContinuousLinearMap.mul_def, comp_apply, ih, add_apply,
      one_apply_eq_self, map_add, map_smul, ← comp_apply (jordanNilpotent 𝕜),
      jordanNilpotent_comp_self, zero_apply, smul_zero, add_zero]
    push_cast
    rw [add_smul, one_smul]
    abel

private lemma norm_sq_one_add_jordanNilpotent_pow {𝕜 : Type*} [RCLike 𝕜] (k : ℕ)
    (x : EuclideanSpace 𝕜 (Fin 2)) :
    ‖((1 + jordanNilpotent 𝕜) ^ k) x‖ ^ 2 =
      ‖x 0‖ ^ 2 + ‖x 1‖ ^ 2 + RCLike.re (star (x 0) * x 1 + star (x 1) * x 0) * (k : ℝ) +
        ‖x 1‖ ^ 2 * (k : ℝ) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, one_add_jordanNilpotent_pow_apply]
  have h0 : (x + (k : 𝕜) • jordanNilpotent 𝕜 x) 0 = x 0 + (k : 𝕜) * x 1 := by simp
  have h1 : (x + (k : 𝕜) • jordanNilpotent 𝕜 x) 1 = x 1 := by simp
  rw [h0, h1]
  have hsq : ‖x 0 + (k : 𝕜) * x 1‖ ^ 2 =
      ‖x 0‖ ^ 2 + RCLike.re (star (x 0) * x 1 + star (x 1) * x 0) * (k : ℝ) +
        ‖x 1‖ ^ 2 * (k : ℝ) ^ 2 := by
    have hprod :
        star (x 0 + (k : 𝕜) * x 1) * (x 0 + (k : 𝕜) * x 1) =
          star (x 0) * x 0 + ((k : ℝ) : 𝕜) * (star (x 0) * x 1 + star (x 1) * x 0) +
            (((k : ℝ) ^ 2 : ℝ) : 𝕜) * (star (x 1) * x 1) := by
      simp only [star_add, star_mul, star_natCast, RCLike.ofReal_natCast, RCLike.ofReal_pow]
      ring
    have hre := congrArg RCLike.re hprod
    have hnorm (z : 𝕜) : RCLike.re (star z * z) = ‖z‖ ^ 2 := by
      rw [RCLike.star_def, RCLike.conj_mul, ← RCLike.ofReal_pow, RCLike.ofReal_re]
    simp only [map_add, RCLike.re_ofReal_mul, hnorm] at hre
    rw [map_add]
    linarith
  linarith

private lemma fwdDiff_iter_comp_natCast (g : ℝ → ℝ) (m n : ℕ) :
    Δ_[1]^[m] (fun k : ℕ ↦ g (k : ℝ)) n = Δ_[1]^[m] g (n : ℝ) := by
  induction m generalizing n with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply', fwdDiff, ih (n + 1), ih n, Function.iterate_succ_apply',
      fwdDiff, Nat.cast_add, Nat.cast_one]

/-- The Jordan shear `1 + jordanNilpotent 𝕜` on `EuclideanSpace 𝕜 (Fin 2)` is strictly
`3`-isometric. -/
theorem isStrictMIsometric_one_add_jordanNilpotent {𝕜 : Type*} [RCLike 𝕜] :
    (1 + jordanNilpotent 𝕜).IsStrictMIsometric 3 := by
  let T : EuclideanSpace 𝕜 (Fin 2) →L[𝕜] EuclideanSpace 𝕜 (Fin 2) := 1 + jordanNilpotent 𝕜
  refine (isStrictMIsometric_iff_not_pred (by decide)).mpr ⟨⟨by decide, ?_⟩, fun h2 ↦ ?_⟩
  · rw [betaOp_eq_zero_iff]
    intro x
    have h := (fwdDiff_iter_norm_sq_eq_re_inner_betaOp T x 3 0).symm
    simp only [pow_zero, one_apply_eq_self] at h
    rw [h]
    let P : ℕ → ℝ := fun
      | 0 => ‖x 0‖ ^ 2 + ‖x 1‖ ^ 2
      | 1 => RCLike.re (star (x 0) * x 1 + star (x 1) * x 0)
      | _ => ‖x 1‖ ^ 2
    have hpoly : (fun k : ℕ ↦ ‖(T ^ k) x‖ ^ 2) =
        fun k : ℕ ↦ ∑ j ∈ Finset.range 3, P j * (k : ℝ) ^ j := by
      ext k
      rw [norm_sq_one_add_jordanNilpotent_pow, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_one]
      simp only [P, pow_zero, pow_one, mul_one]
    rw [hpoly, fwdDiff_iter_comp_natCast (fun r : ℝ ↦ ∑ j ∈ Finset.range 3, P j * r ^ j) 3 0,
      fwdDiff_iter_sum_mul_pow_eq_zero, Pi.zero_apply]
  · let e₁ : EuclideanSpace 𝕜 (Fin 2) := EuclideanSpace.single (1 : Fin 2) (1 : 𝕜)
    have hre := re_inner_betaOp_apply T 2 e₁
    rw [h2.betaOp_eq_zero, zero_apply, inner_zero_left, map_zero] at hre
    have he0 : e₁ 0 = 0 := by simp [e₁]
    have he1 : e₁ 1 = 1 := by simp [e₁]
    have hnorm (k : ℕ) : ‖(T ^ k) e₁‖ ^ 2 = 1 + (k : ℝ) ^ 2 := by
      rw [norm_sq_one_add_jordanNilpotent_pow, he0, he1]
      simp
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at hre
    simp only [hnorm] at hre
    norm_num at hre

/-- The Jordan shear `1 + jordanNilpotent 𝕜` is `3`-concave. -/
theorem isMConcave_one_add_jordanNilpotent {𝕜 : Type*} [RCLike 𝕜] :
    (1 + jordanNilpotent 𝕜).IsMConcave 3 :=
  (isStrictMIsometric_one_add_jordanNilpotent (𝕜 := 𝕜)).isMIsometric.isMConcave

/-- The Jordan shear `1 + jordanNilpotent 𝕜` is not expansive. -/
theorem not_isExpansive_one_add_jordanNilpotent {𝕜 : Type*} [RCLike 𝕜] :
    ¬ (1 + jordanNilpotent 𝕜).IsExpansive := by
  intro hexp
  let e₀ : EuclideanSpace 𝕜 (Fin 2) := EuclideanSpace.single (0 : Fin 2) (1 : 𝕜)
  let e₁ : EuclideanSpace 𝕜 (Fin 2) := EuclideanSpace.single (1 : Fin 2) (1 : 𝕜)
  let x : EuclideanSpace 𝕜 (Fin 2) := e₀ - e₁
  have hx0 : x 0 = 1 := by simp [x, e₀, e₁]
  have hx1 : x 1 = -1 := by simp [x, e₀, e₁]
  have hx_norm : ‖x‖ ^ 2 = 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, hx0, hx1]
    norm_num
  have hTx : (1 + jordanNilpotent 𝕜) x = -e₁ := by
    ext i
    fin_cases i
    · simp [hx0, hx1, e₁]
    · simp [hx1, e₁]
  have hTx_norm : ‖(1 + jordanNilpotent 𝕜) x‖ ^ 2 = 1 := by
    rw [hTx, norm_neg, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [e₁]
  have hle := sq_le_sq₀ (norm_nonneg x) (norm_nonneg _) |>.mpr (hexp.norm_le x)
  linarith

/-- The scalar operator `2 • 1` on `EuclideanSpace 𝕜 (Fin 2)` is expansive. -/
theorem isExpansive_two_smul_one {𝕜 : Type*} [RCLike 𝕜] :
    (((2 : ℝ) : 𝕜) •
      (1 : EuclideanSpace 𝕜 (Fin 2) →L[𝕜] EuclideanSpace 𝕜 (Fin 2))).IsExpansive := by
  intro x
  rw [smul_apply, one_apply_eq_self, norm_smul, RCLike.norm_ofReal, abs_of_nonneg (by norm_num)]
  linarith [norm_nonneg x]

/-- The scalar operator `2 • 1` on `EuclideanSpace 𝕜 (Fin 2)` is not `2`-concave. -/
theorem not_isMConcave_two_smul_one {𝕜 : Type*} [RCLike 𝕜] :
    ¬ (((2 : ℝ) : 𝕜) •
      (1 : EuclideanSpace 𝕜 (Fin 2) →L[𝕜] EuclideanSpace 𝕜 (Fin 2))).IsMConcave 2 := by
  intro hcon
  let T : EuclideanSpace 𝕜 (Fin 2) →L[𝕜] EuclideanSpace 𝕜 (Fin 2) := ((2 : ℝ) : 𝕜) • 1
  let e₀ : EuclideanSpace 𝕜 (Fin 2) := EuclideanSpace.single (0 : Fin 2) (1 : 𝕜)
  have he₀ : ‖e₀‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [e₀]
  have hpow (k : ℕ) : ‖(T ^ k) e₀‖ ^ 2 = ((2 : ℝ) ^ k) ^ 2 := by
    have hTk : (T ^ k) e₀ = (((2 : ℝ) ^ k : ℝ) : 𝕜) • e₀ := by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ', ContinuousLinearMap.mul_def, comp_apply, ih]
        simp only [T, smul_apply, one_apply_eq_self, smul_smul, pow_succ']
        push_cast
        rfl
    rw [hTk, norm_smul, RCLike.norm_ofReal, abs_of_nonneg (by positivity), mul_pow, he₀, mul_one]
  have hle := (betaOp_le_zero_iff T 2).mp hcon.betaOp_le_zero e₀
  rw [re_inner_betaOp_apply, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    at hle
  simp only [hpow] at hle
  norm_num at hle

/-- The identity operator on `EuclideanSpace 𝕜 (Fin 2)` is `1`-isometric. -/
theorem isMIsometric_one_euclideanTwo {𝕜 : Type*} [RCLike 𝕜] :
    (1 : EuclideanSpace 𝕜 (Fin 2) →L[𝕜] EuclideanSpace 𝕜 (Fin 2)).IsMIsometric 1 :=
  isMIsometric_one_iff_isometry.mpr isometry_id

/-- The identity embedding and identity operator on `EuclideanSpace 𝕜 (Fin 2)` form a minimal
single-operator dilation. -/
theorem isMinimalSingleDilation_id_one_euclideanTwo {𝕜 : Type*} [RCLike 𝕜] :
    IsMinimalSingleDilation (LinearIsometry.id :
      EuclideanSpace 𝕜 (Fin 2) →ₗᵢ[𝕜] EuclideanSpace 𝕜 (Fin 2)) 1 := by
  rw [isMinimalSingleDilation_iff, eq_top_iff]
  intro x _
  apply Submodule.le_topologicalClosure
  exact Submodule.subset_span ⟨0, x, by simp⟩

/-- The identity operator on `EuclideanSpace 𝕜 (Fin 2)` is a dilation of itself along `id`. -/
theorem isDilation_one_id_euclideanTwo {𝕜 : Type*} [RCLike 𝕜] :
    IsDilation (1 : EuclideanSpace 𝕜 (Fin 2) →L[𝕜] EuclideanSpace 𝕜 (Fin 2))
      (LinearIsometry.id : EuclideanSpace 𝕜 (Fin 2) →ₗᵢ[𝕜] EuclideanSpace 𝕜 (Fin 2)) 1 := by
  intro n
  ext x
  rw [compression_apply]
  have hid : (LinearIsometry.id :
      EuclideanSpace 𝕜 (Fin 2) →ₗᵢ[𝕜] EuclideanSpace 𝕜 (Fin 2)).toContinuousLinearMap = 1 := rfl
  rw [hid, adjoint_one, one_pow]
  simp

end Witnesses

end OperatorDilation

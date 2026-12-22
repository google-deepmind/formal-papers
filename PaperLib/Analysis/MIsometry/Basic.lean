module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.InnerProductSpace.l2Space

import Mathlib.Algebra.Group.ForwardDiff

/-!
# Agler–Stankus Defect Operators, $m$-Isometries, and Quasi-$m$-Isometries

This module develops the foundational operator-theoretic and discrete finite-difference calculus of
Agler–Stankus hereditary defect operators, $m$-isometries, quasi-$m$-isometries, and
quasi-isometries on Hilbert spaces over `RCLike` scalar fields (`ℝ` or `ℂ`).

For a bounded linear operator `T : H →L[𝕜] H` and `m : ℕ`, the Agler–Stankus defect operator is
`ContinuousLinearMap.aglerDefect m T = ∑ k ∈ Finset.range (m + 1), (-1)^... • C(m,k) • (T†)^k T^k`.
An operator `T` is an $m$-isometry (`ContinuousLinearMap.IsMIsometry m T`) when
`aglerDefect m T = 0`, a quasi-$m$-isometry (`ContinuousLinearMap.IsQuasiMIsometry m T`) when
`T.adjoint ∘L aglerDefect m T ∘L T = 0`, and a quasi-isometry
(`ContinuousLinearMap.IsQuasiIsometryOp T`) when `(T.adjoint ^ 2) ∘L (T ^ 2) = T.adjoint ∘L T`.

Using symmetric-operator polarization (`LinearMap.IsSymmetric.inner_map_self_eq_zero`), all
norm-squared quadratic-form characterizations hold uniformly over arbitrary `[RCLike 𝕜]` without
restricting to complex scalars. Combining this with the Gregory–Newton forward-difference calculus,
we characterize $m$-isometries and quasi-$m$-isometries of order `1 ≤ m` by real polynomials of
degree strictly less than `m` interpolating `k ↦ ‖(T ^ k) x‖ ^ 2` (respectively
`k ↦ ‖(T ^ (k + 1)) x‖ ^ 2`), deduce closure under operator powers, prove injectivity of all
$m$-isometries and linear norm-squared growth / expansivity of $2$-isometries, and construct
explicit separation witnesses on `lp (fun _ : ℕ ↦ ℂ) 2` and `WithLp 2` products.

## Main declarations

* `ContinuousLinearMap.adjoint_pow`: `(T ^ k).adjoint = T.adjoint ^ k`.
* `ContinuousLinearMap.aglerDefect`: the Agler–Stankus hereditary defect operator $B_m(T)$, with
  self-adjointness (`isSelfAdjoint_aglerDefect`), low-order formulas (`aglerDefect_zero`,
  `aglerDefect_one`, `aglerDefect_two`), Pascal recurrence (`aglerDefect_succ`), and inner-product
  quadratic forms (`inner_aglerDefect_self`, `re_inner_aglerDefect_self`,
  `aglerDefect_eq_zero_iff_forall_norm_sq`).
* `ContinuousLinearMap.IsMIsometry`, `ContinuousLinearMap.IsQuasiMIsometry`,
  `ContinuousLinearMap.IsQuasiIsometryOp`: operator class predicates and characterizations
  (`isQuasiMIsometry_iff_sum`, `isQuasiMIsometry_two_iff`,
  `isQuasiIsometryOp_iff_isQuasiMIsometry_one`, `isMIsometry_one_iff_isometry`,
  `isMIsometry_iff_forall_norm_sq`, `isQuasiMIsometry_iff_forall_norm_sq`,
  `isQuasiIsometryOp_iff_forall_norm_sq`).
* Hierarchy, injectivity, expansivity, polynomials, and power closure: `IsMIsometry.succ`,
  `IsMIsometry.mono`, `Isometry.isMIsometry_one`, `Isometry.isMIsometry_two`,
  `Isometry.isMIsometry`, `IsQuasiMIsometry.succ`, `IsQuasiMIsometry.mono`,
  `IsMIsometry.isQuasiMIsometry`, `IsQuasiIsometryOp.isQuasiMIsometry_two`,
  `IsMIsometry.injective`, `IsMIsometry.norm_sq_pow_two`, `IsMIsometry.norm_le_norm_apply`,
  `isMIsometry_iff_exists_polynomial`, `isQuasiMIsometry_iff_exists_polynomial`,
  `IsMIsometry.pow`, `IsQuasiMIsometry.pow`.
* Concrete separation witnesses: `ContinuousLinearMap.dirichletShift`,
  `ContinuousLinearMap.quasiDirichletShift`, `ContinuousLinearMap.fstProj2Op`, and their separation
  theorems (`isMIsometry_two_dirichletShift`, `not_isometry_dirichletShift`,
  `not_isQuasiIsometryOp_dirichletShift`, `isQuasiMIsometry_two_quasiDirichletShift`,
  `not_isQuasiIsometryOp_quasiDirichletShift`, `not_isMIsometry_quasiDirichletShift`,
  `isQuasiIsometryOp_fstProj2Op`, `not_isMIsometry_fstProj2Op`).

## References

* M. S. Al Ghafri, Y. Estaremi, M. Z. Gashti, *Isometric and Quasi-isometric weighted
  composition operators*, arXiv:2509.16969 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped InnerProductSpace ENNReal

namespace ContinuousLinearMap

/-! ### Section 1: Self-Adjoint Polarization and the Agler–Stankus Defect Operator -/

section DefectCalculus

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]

/-- Over any `RCLike` scalar field (`ℝ` or `ℂ`), a self-adjoint bounded operator vanishes if and
only if its diagonal inner-product form `x ↦ ⟪S x, x⟫_𝕜` vanishes identically. -/
theorem _root_.IsSelfAdjoint.eq_zero_iff_inner_self_eq_zero {S : H →L[𝕜] H} (hS : IsSelfAdjoint S) :
    S = 0 ↔ ∀ x : H, ⟪S x, x⟫_𝕜 = 0 := by
  rw [← ContinuousLinearMap.coe_inj, ContinuousLinearMap.toLinearMap_zero,
    ← hS.isSymmetric.inner_map_self_eq_zero]
  rfl

/-- Over any `RCLike` scalar field (`ℝ` or `ℂ`), a self-adjoint bounded operator vanishes if and
only if the real quadratic form `x ↦ RCLike.re ⟪S x, x⟫_𝕜` vanishes identically. -/
theorem _root_.IsSelfAdjoint.eq_zero_iff_re_inner_self_eq_zero {S : H →L[𝕜] H}
    (hS : IsSelfAdjoint S) : S = 0 ↔ ∀ x : H, RCLike.re ⟪S x, x⟫_𝕜 = 0 := by
  rw [hS.eq_zero_iff_inner_self_eq_zero]
  refine forall_congr' fun x ↦ ?_
  have hre : (RCLike.re ⟪S x, x⟫_𝕜 : 𝕜) = ⟪S x, x⟫_𝕜 := hS.isSymmetric.coe_re_inner_apply_self x
  exact ⟨fun h ↦ by rw [← hre, RCLike.ofReal_re]; rw [← hre, RCLike.ofReal_eq_zero] at h; exact h,
    fun h ↦ by rw [← hre, h, RCLike.ofReal_zero]⟩

/-- The Hilbert-space adjoint commutes with natural-number operator powers:
`(T ^ k).adjoint = T.adjoint ^ k`. -/
theorem adjoint_pow (T : H →L[𝕜] H) (k : ℕ) : (T ^ k).adjoint = T.adjoint ^ k := by
  rw [← star_eq_adjoint, star_pow, star_eq_adjoint]

/-- The *Agler–Stankus hereditary defect operator* of order `m` associated with `T : H →L[𝕜] H`:
`B_m(T) = ∑_{k = 0}^m (-1)^{m - k} C(m, k) (T†)^k T^k`. -/
noncomputable def aglerDefect (m : ℕ) (T : H →L[𝕜] H) : H →L[𝕜] H :=
  ∑ k ∈ Finset.range (m + 1), (-1 : ℤ) ^ (m - k) • (m.choose k : ℤ) • ((T.adjoint ^ k) ∘L (T ^ k))

/-- Explicit defining binomial sum of `aglerDefect m T`. -/
theorem aglerDefect_def (m : ℕ) (T : H →L[𝕜] H) :
    aglerDefect m T = ∑ k ∈ Finset.range (m + 1),
      (-1 : ℤ) ^ (m - k) • (m.choose k : ℤ) • ((T.adjoint ^ k) ∘L (T ^ k)) := rfl

/-- Pointwise evaluation of `aglerDefect m T` at a vector `x : H`. -/
theorem aglerDefect_apply (m : ℕ) (T : H →L[𝕜] H) (x : H) :
    aglerDefect m T x = ∑ k ∈ Finset.range (m + 1),
      (-1 : ℤ) ^ (m - k) • (m.choose k : ℤ) • ((T.adjoint ^ k) ((T ^ k) x)) := by
  simp only [aglerDefect, sum_apply, smul_apply, comp_apply]

/-- Every Agler–Stankus defect operator `aglerDefect m T` is self-adjoint. -/
theorem isSelfAdjoint_aglerDefect (m : ℕ) (T : H →L[𝕜] H) : IsSelfAdjoint (aglerDefect m T) := by
  rw [isSelfAdjoint_iff', aglerDefect_def, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_zsmul, map_zsmul, ← adjoint_pow, adjoint_comp, adjoint_adjoint]

/-- Compressing `aglerDefect m T` on the left by `T.adjoint` and on the right by `T` shifts every
power index `(T.adjoint ^ k) ∘L (T ^ k)` to `(T.adjoint ^ (k + 1)) ∘L (T ^ (k + 1))`. -/
theorem adjoint_comp_aglerDefect_comp (m : ℕ) (T : H →L[𝕜] H) :
    T.adjoint ∘L aglerDefect m T ∘L T = ∑ k ∈ Finset.range (m + 1),
      (-1 : ℤ) ^ (m - k) • (m.choose k : ℤ) • ((T.adjoint ^ (k + 1)) ∘L (T ^ (k + 1))) := by
  rw [aglerDefect_def]; simp_rw [← mul_def]; rw [Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [smul_mul_assoc, smul_mul_assoc, mul_smul_comm, mul_smul_comm]
  congr 2
  calc T.adjoint * (T.adjoint ^ k * T ^ k * T)
      = (T.adjoint * T.adjoint ^ k) * (T ^ k * T) := by simp only [mul_assoc]
    _ = T.adjoint ^ (k + 1) * T ^ (k + 1) := by rw [← pow_succ', ← pow_succ]

/-- The order-`0` Agler–Stankus defect operator is the identity `1`. -/
@[simp]
theorem aglerDefect_zero (T : H →L[𝕜] H) : aglerDefect 0 T = 1 := by
  rw [aglerDefect_def, Finset.range_one, Finset.sum_singleton]
  simp only [Nat.sub_zero, pow_zero, Nat.choose_self, Nat.cast_one, one_zsmul]
  exact mul_one 1

/-- The order-`1` Agler–Stankus defect operator is `T.adjoint ∘L T - 1`. -/
theorem aglerDefect_one (T : H →L[𝕜] H) : aglerDefect 1 T = T.adjoint ∘L T - 1 := by
  rw [aglerDefect_def, Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton]
  simp only [Nat.sub_zero, pow_one, Nat.choose_zero_right, Nat.cast_one, one_zsmul, neg_smul,
    Nat.sub_self, pow_zero, Nat.choose_self]
  change -(1 * 1 : H →L[𝕜] H) + T.adjoint ∘L T = T.adjoint ∘L T - 1
  rw [mul_one]; abel

/-- The order-`2` Agler–Stankus defect operator is
`(T.adjoint ^ 2) ∘L (T ^ 2) - 2 • (T.adjoint ∘L T) + 1`. -/
theorem aglerDefect_two (T : H →L[𝕜] H) :
    aglerDefect 2 T = (T.adjoint ^ 2) ∘L (T ^ 2) - 2 • (T.adjoint ∘L T) + 1 := by
  rw [aglerDefect_def, Finset.sum_range_succ, Finset.sum_range_succ, Finset.range_one,
    Finset.sum_singleton]
  have h0 : (-1 : ℤ) ^ (2 - 0) • ((Nat.choose 2 0 : ℕ) : ℤ) • ((T.adjoint ^ 0) ∘L (T ^ 0)) = 1 := by
    change (1 : ℤ) • (1 : ℤ) • (1 * 1 : H →L[𝕜] H) = 1; simp only [one_zsmul, mul_one]
  have h1 : (-1 : ℤ) ^ (2 - 1) • ((Nat.choose 2 1 : ℕ) : ℤ) •
      ((T.adjoint ^ 1) ∘L (T ^ 1)) = -(2 • (T.adjoint ∘L T)) := by
    have hc : Nat.choose 2 1 = 2 := by decide
    rw [hc]; simp only [Nat.reduceSub, pow_one, neg_smul, one_zsmul]; norm_cast
  have h2 : (-1 : ℤ) ^ (2 - 2) • ((Nat.choose 2 2 : ℕ) : ℤ) •
      ((T.adjoint ^ 2) ∘L (T ^ 2)) = (T.adjoint ^ 2) ∘L (T ^ 2) := by
    simp only [Nat.sub_self, pow_zero, Nat.choose_self, Nat.cast_one, one_zsmul]
  rw [h0, h1, h2]; abel

/-- Hereditary Pascal recurrence for the Agler–Stankus defect operators:
`aglerDefect (m + 1) T = T.adjoint ∘L aglerDefect m T ∘L T - aglerDefect m T`. -/
theorem aglerDefect_succ (m : ℕ) (T : H →L[𝕜] H) :
    aglerDefect (m + 1) T = T.adjoint ∘L aglerDefect m T ∘L T - aglerDefect m T := by
  rw [aglerDefect_def, Finset.sum_range_succ']
  have hchoose : ∑ k ∈ Finset.range (m + 1),
        (-1 : ℤ) ^ (m + 1 - (k + 1)) • ((m + 1).choose (k + 1) : ℤ) •
          ((T.adjoint ^ (k + 1)) ∘L (T ^ (k + 1))) =
      (T.adjoint ∘L aglerDefect m T ∘L T) + ∑ k ∈ Finset.range (m + 1),
        (-1 : ℤ) ^ (m - k) • (m.choose (k + 1) : ℤ) • ((T.adjoint ^ (k + 1)) ∘L (T ^ (k + 1))) := by
    rw [adjoint_comp_aglerDefect_comp, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Nat.succ_sub_succ, Nat.choose_succ_succ, Nat.cast_add, add_smul, smul_add]
  have htail : (∑ k ∈ Finset.range (m + 1),
        (-1 : ℤ) ^ (m - k) • (m.choose (k + 1) : ℤ) • ((T.adjoint ^ (k + 1)) ∘L (T ^ (k + 1)))) +
      (-1 : ℤ) ^ (m + 1 - 0) • ((m + 1).choose 0 : ℤ) • ((T.adjoint ^ 0) ∘L (T ^ 0)) =
      -aglerDefect m T := by
    rw [Finset.sum_range_succ, Nat.choose_succ_self, Nat.cast_zero, zero_smul, smul_zero, add_zero]
    symm; rw [aglerDefect_def, Finset.sum_range_succ', neg_add]
    congr 1
    · rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkm : k + 1 ≤ m := Finset.mem_range.mp hk
      have hsub : m - k = m - (k + 1) + 1 := by omega
      simp only [hsub, pow_succ, mul_neg, mul_one, neg_smul]
    · simp only [Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, one_zsmul, pow_succ,
        mul_neg, mul_one, neg_smul]
  rw [hchoose, add_assoc, htail, sub_eq_add_neg]

/-- Diagonal inner product of `aglerDefect m T` in `𝕜` in terms of iterate norms squared. -/
theorem inner_aglerDefect_self (m : ℕ) (T : H →L[𝕜] H) (x : H) :
    ⟪aglerDefect m T x, x⟫_𝕜 = ∑ k ∈ Finset.range (m + 1),
      (-1 : 𝕜) ^ (m - k) * (m.choose k : 𝕜) * (‖(T ^ k) x‖ : 𝕜) ^ 2 := by
  rw [aglerDefect_apply, sum_inner]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← Int.cast_smul_eq_zsmul 𝕜, ← Int.cast_smul_eq_zsmul 𝕜, inner_smul_left, inner_smul_left,
    ← adjoint_pow, adjoint_inner_left, inner_self_eq_norm_sq_to_K, map_intCast, map_intCast]
  push_cast; ring

/-- Real quadratic form of `aglerDefect m T` in terms of iterate norms squared. -/
theorem re_inner_aglerDefect_self (m : ℕ) (T : H →L[𝕜] H) (x : H) :
    RCLike.re ⟪aglerDefect m T x, x⟫_𝕜 = ∑ k ∈ Finset.range (m + 1),
      (-1 : ℝ) ^ (m - k) * (m.choose k : ℝ) * ‖(T ^ k) x‖ ^ 2 := by
  have hcast : ⟪aglerDefect m T x, x⟫_𝕜 = ((∑ k ∈ Finset.range (m + 1),
      (-1 : ℝ) ^ (m - k) * (m.choose k : ℝ) * ‖(T ^ k) x‖ ^ 2 : ℝ) : 𝕜) := by
    rw [inner_aglerDefect_self]; push_cast; rfl
  rw [hcast, RCLike.ofReal_re]

/-- Over any `RCLike` scalar field (`ℝ` or `ℂ`), `aglerDefect m T = 0` if and only if the
order-`m` binomial norm-squared sum vanishes at every vector `x : H`. -/
theorem aglerDefect_eq_zero_iff_forall_norm_sq (m : ℕ) (T : H →L[𝕜] H) :
    aglerDefect m T = 0 ↔ ∀ x : H,
      ∑ k ∈ Finset.range (m + 1), (-1 : ℝ) ^ (m - k) * (m.choose k : ℝ) * ‖(T ^ k) x‖ ^ 2 = 0 := by
  rw [(isSelfAdjoint_aglerDefect m T).eq_zero_iff_re_inner_self_eq_zero]
  exact forall_congr' fun x ↦ by rw [re_inner_aglerDefect_self]

end DefectCalculus

/-! ### Section 2: $m$-Isometries, Quasi-$m$-Isometries, and Quasi-Isometries -/

section OperatorClasses

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]

/-- A bounded operator `T : H →L[𝕜] H` is an *$m$-isometry* if its order-`m` Agler–Stankus defect
operator vanishes (`aglerDefect m T = 0`). -/
def IsMIsometry (m : ℕ) (T : H →L[𝕜] H) : Prop := aglerDefect m T = 0

theorem isMIsometry_def (m : ℕ) (T : H →L[𝕜] H) : IsMIsometry m T = (aglerDefect m T = 0) := rfl

@[simp, grind =]
theorem isMIsometry_iff (m : ℕ) (T : H →L[𝕜] H) : IsMIsometry m T ↔ aglerDefect m T = 0 := Iff.rfl

/-- A bounded operator `T : H →L[𝕜] H` is a *quasi-$m$-isometry* if the compressed defect operator
`T.adjoint ∘L aglerDefect m T ∘L T` vanishes. -/
def IsQuasiMIsometry (m : ℕ) (T : H →L[𝕜] H) : Prop := T.adjoint ∘L aglerDefect m T ∘L T = 0

theorem isQuasiMIsometry_def (m : ℕ) (T : H →L[𝕜] H) :
    IsQuasiMIsometry m T = (T.adjoint ∘L aglerDefect m T ∘L T = 0) := rfl

@[simp, grind =]
theorem isQuasiMIsometry_iff (m : ℕ) (T : H →L[𝕜] H) :
    IsQuasiMIsometry m T ↔ T.adjoint ∘L aglerDefect m T ∘L T = 0 := Iff.rfl

/-- A bounded operator `T : H →L[𝕜] H` is a *quasi-isometry* if
`(T.adjoint ^ 2) ∘L (T ^ 2) = T.adjoint ∘L T`. -/
def IsQuasiIsometryOp (T : H →L[𝕜] H) : Prop := (T.adjoint ^ 2) ∘L (T ^ 2) = T.adjoint ∘L T

theorem isQuasiIsometryOp_def (T : H →L[𝕜] H) :
    IsQuasiIsometryOp T = ((T.adjoint ^ 2) ∘L (T ^ 2) = T.adjoint ∘L T) := rfl

@[simp, grind =]
theorem isQuasiIsometryOp_iff (T : H →L[𝕜] H) :
    IsQuasiIsometryOp T ↔ (T.adjoint ^ 2) ∘L (T ^ 2) = T.adjoint ∘L T := Iff.rfl

/-- Explicit shifted-power sum characterization of quasi-$m$-isometries:
`∑_{k = 0}^m (-1)^{m - k} C(m, k) (T†)^{k + 1} T^{k + 1} = 0`. -/
theorem isQuasiMIsometry_iff_sum (m : ℕ) (T : H →L[𝕜] H) :
    IsQuasiMIsometry m T ↔ ∑ k ∈ Finset.range (m + 1),
      (-1 : ℤ) ^ (m - k) • (m.choose k : ℤ) • ((T.adjoint ^ (k + 1)) ∘L (T ^ (k + 1))) = 0 := by
  rw [isQuasiMIsometry_iff, adjoint_comp_aglerDefect_comp]

/-- Explicit three-term operator equation characterizing quasi-$2$-isometries:
`(T.adjoint ^ 3) ∘L (T ^ 3) - 2 • ((T.adjoint ^ 2) ∘L (T ^ 2)) + (T.adjoint ∘L T) = 0`. -/
theorem isQuasiMIsometry_two_iff (T : H →L[𝕜] H) :
    IsQuasiMIsometry 2 T ↔
      (T.adjoint ^ 3) ∘L (T ^ 3) - 2 • ((T.adjoint ^ 2) ∘L (T ^ 2)) + (T.adjoint ∘L T) = 0 := by
  rw [isQuasiMIsometry_iff, aglerDefect_two]
  have hexpand :
      T.adjoint ∘L ((T.adjoint ^ 2) ∘L (T ^ 2) - 2 • (T.adjoint ∘L T) + 1) ∘L T =
        (T.adjoint ^ 3) ∘L (T ^ 3) - 2 • ((T.adjoint ^ 2) ∘L (T ^ 2)) + (T.adjoint ∘L T) := by
    simp only [← mul_def, add_mul, mul_add, sub_mul, mul_sub, one_mul]
    have h3 : T.adjoint * (T.adjoint ^ 2 * T ^ 2 * T) = T.adjoint ^ 3 * T ^ 3 := by
      calc
        T.adjoint * (T.adjoint ^ 2 * T ^ 2 * T)
          = (T.adjoint * T.adjoint ^ 2) * (T ^ 2 * T) := by simp only [mul_assoc]
        _ = T.adjoint ^ 3 * T ^ 3 := by rw [← pow_succ', ← pow_succ]
    have h2 : T.adjoint * (2 • (T.adjoint * T) * T) = 2 • (T.adjoint ^ 2 * T ^ 2) := by
      rw [smul_mul_assoc, mul_smul_comm]
      congr 1
    rw [h3, h2]
  rw [hexpand]

/-- An operator is a quasi-isometry if and only if it is a quasi-$1$-isometry. -/
theorem isQuasiIsometryOp_iff_isQuasiMIsometry_one (T : H →L[𝕜] H) :
    IsQuasiIsometryOp T ↔ IsQuasiMIsometry 1 T := by
  rw [isQuasiIsometryOp_iff, isQuasiMIsometry_iff, aglerDefect_one]
  have hexpand :
      T.adjoint ∘L (T.adjoint ∘L T - 1) ∘L T = (T.adjoint ^ 2) ∘L (T ^ 2) - T.adjoint ∘L T := by
    simp only [← mul_def, sub_mul, mul_sub, one_mul]
    calc
      T.adjoint * (T.adjoint * T * T) - T.adjoint * T
        = (T.adjoint * T.adjoint) * (T * T) - T.adjoint * T := by simp only [mul_assoc]
      _ = T.adjoint ^ 2 * T ^ 2 - T.adjoint * T := by rw [← sq, ← sq]
  rw [hexpand, sub_eq_zero]

/-- Norm-squared quadratic-form characterization of $m$-isometries over any `RCLike` scalar
field. -/
theorem isMIsometry_iff_forall_norm_sq (m : ℕ) (T : H →L[𝕜] H) :
    IsMIsometry m T ↔
      ∀ x : H,
        ∑ k ∈ Finset.range (m + 1),
          (-1 : ℝ) ^ (m - k) * (m.choose k : ℝ) * ‖(T ^ k) x‖ ^ 2 = 0 := by
  rw [isMIsometry_iff, aglerDefect_eq_zero_iff_forall_norm_sq]

/-- Norm-squared quadratic-form characterization of quasi-$m$-isometries over any `RCLike` scalar
field. -/
theorem isQuasiMIsometry_iff_forall_norm_sq (m : ℕ) (T : H →L[𝕜] H) :
    IsQuasiMIsometry m T ↔
      ∀ x : H,
        ∑ k ∈ Finset.range (m + 1),
          (-1 : ℝ) ^ (m - k) * (m.choose k : ℝ) * ‖(T ^ (k + 1)) x‖ ^ 2 = 0 := by
  have hsa : IsSelfAdjoint (T.adjoint ∘L aglerDefect m T ∘L T) := by
    simpa only [comp_assoc] using (isSelfAdjoint_aglerDefect m T).adjoint_conj T
  rw [isQuasiMIsometry_iff, hsa.eq_zero_iff_re_inner_self_eq_zero]
  refine forall_congr' fun x ↦ ?_
  have hinner :
      ⟪(T.adjoint ∘L aglerDefect m T ∘L T) x, x⟫_𝕜 = ⟪aglerDefect m T (T x), T x⟫_𝕜 := by
    rw [comp_apply, adjoint_inner_left, comp_apply]
  rw [hinner, re_inner_aglerDefect_self]
  have hsum :
      (∑ k ∈ Finset.range (m + 1),
        (-1 : ℝ) ^ (m - k) * (m.choose k : ℝ) * ‖(T ^ k) (T x)‖ ^ 2) =
      ∑ k ∈ Finset.range (m + 1),
        (-1 : ℝ) ^ (m - k) * (m.choose k : ℝ) * ‖(T ^ (k + 1)) x‖ ^ 2 := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← comp_apply, ← mul_def, ← pow_succ]
  rw [hsum]

/-- A bounded operator `T : H →L[𝕜] H` is a $1$-isometry if and only if it is an `Isometry`. -/
theorem isMIsometry_one_iff_isometry (T : H →L[𝕜] H) :
    IsMIsometry 1 T ↔ Isometry T := by
  rw [isMIsometry_iff_forall_norm_sq, AddMonoidHomClass.isometry_iff_norm]
  refine forall_congr' fun x ↦ ?_
  rw [Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton]
  simp only [Nat.sub_zero, pow_one, Nat.choose_zero_right, Nat.cast_one, mul_one, pow_zero,
    one_apply_eq_self, Nat.sub_self, Nat.choose_self]
  constructor
  · intro h
    have hsq : ‖T x‖ ^ 2 = ‖x‖ ^ 2 := by linarith
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  · intro h
    rw [h]
    ring

/-- Norm characterization of quasi-isometries: `‖(T ^ 2) x‖ = ‖T x‖` for all `x : H`. -/
theorem isQuasiIsometryOp_iff_forall_norm_sq (T : H →L[𝕜] H) :
    IsQuasiIsometryOp T ↔ ∀ x : H, ‖(T ^ 2) x‖ = ‖T x‖ := by
  rw [isQuasiIsometryOp_iff_isQuasiMIsometry_one, isQuasiMIsometry_iff_forall_norm_sq]
  refine forall_congr' fun x ↦ ?_
  rw [Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton]
  simp only [Nat.sub_zero, pow_one, Nat.choose_zero_right, Nat.cast_one, mul_one, zero_add,
    Nat.sub_self, pow_zero, Nat.choose_self, Nat.reduceAdd]
  constructor
  · intro h
    have hsq : ‖(T ^ 2) x‖ ^ 2 = ‖T x‖ ^ 2 := by linarith
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  · intro h
    rw [h]
    ring

end OperatorClasses

/-! ### Section 3: Hierarchy Inclusions, Injectivity, Expansivity, Polynomials, and Powers -/

section PolynomialDifference

open fwdDiff Polynomial

/-- Falling-factorial polynomial `t (t - 1) ⋯ (t - (j - 1))` over `ℝ`. -/
private noncomputable def descPoly : ℕ → ℝ[X]
  | 0 => 1
  | j + 1 => descPoly j * (X - C (j : ℝ))

private lemma natDegree_descPoly_le : ∀ j : ℕ, (descPoly j).natDegree ≤ j
  | 0 => by simp only [descPoly, natDegree_one, le_refl]
  | j + 1 => by
      rw [descPoly]
      refine natDegree_mul_le.trans ?_
      have hX : (X - C (j : ℝ)).natDegree ≤ 1 := by
        rw [sub_eq_add_neg, ← map_neg]
        exact (natDegree_add_C (p := (X : ℝ[X])) (a := -(j : ℝ))).le.trans natDegree_X_le
      exact Nat.add_le_add (natDegree_descPoly_le j) hX

private lemma eval_descPoly_natCast (j k : ℕ) :
    (descPoly j).eval (k : ℝ) = (k.descFactorial j : ℝ) := by
  induction j with
  | zero => simp only [descPoly, eval_one, Nat.descFactorial_zero, Nat.cast_one]
  | succ j ih =>
      rw [descPoly, eval_mul, eval_sub, eval_X, eval_C, ih, Nat.descFactorial_succ]
      by_cases hjk : j ≤ k
      · rw [← Nat.cast_sub hjk, mul_comm, Nat.cast_mul]
      · have hzero : k.descFactorial j = 0 := Nat.descFactorial_of_lt (lt_of_not_ge hjk)
        simp only [hzero, Nat.cast_zero, zero_mul, mul_zero]

private lemma fwdDiff_iter_real_eq_sum (a : ℕ → ℝ) (m n : ℕ) :
    (Δ_[1]^[m] a) n = ∑ k ∈ Finset.range (m + 1),
      (-1 : ℝ) ^ (m - k) * (m.choose k : ℝ) * a (n + k) := by
  rw [fwdDiff_iter_eq_sum_shift]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [smul_eq_mul, mul_one, zsmul_eq_mul]
  push_cast; rfl

/-- Discrete Gregory–Newton polynomial characterization: for `1 ≤ m`, a sequence `a : ℕ → ℝ` has
vanishing `m`-th forward difference everywhere on `ℕ` if and only if it is interpolated on `ℕ` by a
real polynomial of `natDegree < m`. -/
private lemma forall_fwdDiff_iter_eq_zero_iff_exists_polynomial {m : ℕ} (hm : 1 ≤ m) (a : ℕ → ℝ) :
    (∀ n : ℕ, (Δ_[1]^[m] a) n = 0) ↔
      ∃ P : ℝ[X], P.natDegree < m ∧ ∀ k : ℕ, P.eval (k : ℝ) = a k := by
  constructor
  · intro hdiff
    have hdiff_ge : ∀ j : ℕ, m ≤ j → (Δ_[1]^[j] a) 0 = 0 := fun j hj ↦ by
      obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hj
      rw [add_comm, Function.iterate_add_apply, show Δ_[1]^[m] a = 0 from funext hdiff,
        fwdDiff_iter_eq_sum_shift]
      simp only [Pi.zero_apply, zsmul_zero, Finset.sum_const_zero]
    let P : ℝ[X] := ∑ j ∈ Finset.range m, C ((Δ_[1]^[j] a) 0 / (j.factorial : ℝ)) * descPoly j
    refine ⟨P, (natDegree_sum_le (Finset.range m) _).trans_lt ?_, fun k ↦ ?_⟩
    · rw [Finset.fold_max_lt]
      exact ⟨hm, fun j hj ↦ (natDegree_C_mul_le _ _).trans_lt
        ((natDegree_descPoly_le j).trans_lt (Finset.mem_range.mp hj))⟩
    · have hnewton := shift_eq_sum_fwdDiff_iter 1 a k 0
      rw [zero_add, smul_eq_mul, mul_one] at hnewton
      have hsum_eq : (∑ j ∈ Finset.range (k + 1), k.choose j • (Δ_[1]^[j] a) 0) =
          ∑ j ∈ Finset.range m, k.choose j • (Δ_[1]^[j] a) 0 := by
        rcases le_or_gt (k + 1) m with hkm | hmk
        · exact Finset.sum_subset (Finset.range_mono hkm) fun j _ hjk ↦ by
            rw [Finset.mem_range, not_lt] at hjk
            rw [Nat.choose_eq_zero_of_lt (by omega), zero_smul]
        · symm
          exact Finset.sum_subset (Finset.range_mono hmk.le) fun j _ hjm ↦ by
            rw [Finset.mem_range, not_lt] at hjm; rw [hdiff_ge j hjm, smul_zero]
      rw [hnewton, hsum_eq, ← Polynomial.coe_evalRingHom, map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Polynomial.coe_evalRingHom, eval_mul, eval_C, eval_descPoly_natCast,
        Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul, nsmul_eq_mul]
      have hfac : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
      field_simp [hfac]
  · rintro ⟨P, hPdeg, hPeval⟩ n
    have hPzero := congr_fun (Polynomial.fwdDiff_iter_eq_zero_of_degree_lt hPdeg) (n : ℝ)
    rw [Pi.zero_apply, fwdDiff_iter_eq_sum_shift] at hPzero
    rw [fwdDiff_iter_eq_sum_shift, ← hPzero]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    congr 1
    have hnk : n + k • (1 : ℕ) = n + k := by simp only [smul_eq_mul, mul_one]
    have hcast : ((n : ℝ) + k • (1 : ℝ)) = ((n + k : ℕ) : ℝ) := by
      simp only [nsmul_eq_mul, mul_one, Nat.cast_add]
    rw [hnk, hcast, hPeval]

end PolynomialDifference

section HierarchyAndPowers

open fwdDiff Polynomial

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]

/-- Every $m$-isometry is also an `(m + 1)`-isometry. -/
theorem IsMIsometry.succ {m : ℕ} {T : H →L[𝕜] H} (h : IsMIsometry m T) :
    IsMIsometry (m + 1) T := by
  rw [isMIsometry_iff] at h ⊢; rw [aglerDefect_succ]
  simp only [← mul_def, h, mul_zero, zero_mul, sub_self]

/-- Monotonicity of the $m$-isometry hierarchy: if `m ≤ n`, every $m$-isometry is an
$n$-isometry. -/
theorem IsMIsometry.mono {m n : ℕ} {T : H →L[𝕜] H} (hmn : m ≤ n) (h : IsMIsometry m T) :
    IsMIsometry n T := Nat.le_induction h (fun _ _ ih ↦ ih.succ) n hmn

end HierarchyAndPowers

end ContinuousLinearMap

namespace Isometry

open ContinuousLinearMap

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]

/-- Every `Isometry` is a $1$-isometry. -/
theorem isMIsometry_one {T : H →L[𝕜] H} (h : Isometry T) : IsMIsometry 1 T :=
  (isMIsometry_one_iff_isometry T).mpr h

/-- Every `Isometry` is a $2$-isometry. -/
theorem isMIsometry_two {T : H →L[𝕜] H} (h : Isometry T) : IsMIsometry 2 T :=
  h.isMIsometry_one.succ

/-- Every `Isometry` is an $m$-isometry for every `1 ≤ m`. -/
theorem isMIsometry {m : ℕ} {T : H →L[𝕜] H} (hm : 1 ≤ m) (h : Isometry T) :
    IsMIsometry m T := h.isMIsometry_one.mono hm

end Isometry

namespace ContinuousLinearMap

section HierarchyAndPowers

open fwdDiff Polynomial

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]

/-- Every quasi-$m$-isometry is also a quasi-`(m + 1)`-isometry. -/
theorem IsQuasiMIsometry.succ {m : ℕ} {T : H →L[𝕜] H} (h : IsQuasiMIsometry m T) :
    IsQuasiMIsometry (m + 1) T := by
  rw [isQuasiMIsometry_iff] at h ⊢; rw [aglerDefect_succ]
  simp only [← mul_def] at h ⊢; rw [h, zero_sub, neg_mul, mul_neg, h, neg_zero]

/-- Monotonicity of the quasi-$m$-isometry hierarchy: if `m ≤ n`, every quasi-$m$-isometry is a
quasi-$n$-isometry (in particular, every quasi-$2$-isometry is a quasi-$n$-isometry for `2 ≤ n`). -/
theorem IsQuasiMIsometry.mono {m n : ℕ} {T : H →L[𝕜] H} (hmn : m ≤ n) (h : IsQuasiMIsometry m T) :
    IsQuasiMIsometry n T := Nat.le_induction h (fun _ _ ih ↦ ih.succ) n hmn

/-- Every $m$-isometry is a quasi-$m$-isometry. -/
theorem IsMIsometry.isQuasiMIsometry {m : ℕ} {T : H →L[𝕜] H} (h : IsMIsometry m T) :
    IsQuasiMIsometry m T := by
  rw [isMIsometry_iff] at h; rw [isQuasiMIsometry_iff]; simp only [← mul_def, h, mul_zero, zero_mul]

/-- Every quasi-isometry is a quasi-$1$-isometry. -/
theorem IsQuasiIsometryOp.isQuasiMIsometry_one {T : H →L[𝕜] H} (h : IsQuasiIsometryOp T) :
    IsQuasiMIsometry 1 T := (isQuasiIsometryOp_iff_isQuasiMIsometry_one T).mp h

/-- Every quasi-isometry is a quasi-$2$-isometry. -/
theorem IsQuasiIsometryOp.isQuasiMIsometry_two {T : H →L[𝕜] H} (h : IsQuasiIsometryOp T) :
    IsQuasiMIsometry 2 T := h.isQuasiMIsometry_one.succ

/-- Every quasi-isometry is a quasi-$m$-isometry for all `1 ≤ m`. -/
theorem IsQuasiIsometryOp.isQuasiMIsometry {m : ℕ} {T : H →L[𝕜] H} (hm : 1 ≤ m)
    (h : IsQuasiIsometryOp T) : IsQuasiMIsometry m T := h.isQuasiMIsometry_one.mono hm

/-- Every $m$-isometry (for any `m : ℕ`) is injective. -/
theorem IsMIsometry.injective {m : ℕ} {T : H →L[𝕜] H} (h : IsMIsometry m T) :
    Function.Injective T := by
  intro x y hxy; rw [← sub_eq_zero]
  set z : H := x - y
  have hz0 : T z = 0 := by rw [map_sub, hxy, sub_self]
  have hsum := (isMIsometry_iff_forall_norm_sq m T).mp h z
  rw [Finset.sum_range_succ'] at hsum
  have hvanish : (∑ k ∈ Finset.range m,
      (-1 : ℝ) ^ (m - (k + 1)) * (m.choose (k + 1) : ℝ) * ‖(T ^ (k + 1)) z‖ ^ 2) = 0 :=
    Finset.sum_eq_zero fun k _ ↦ by
      rw [pow_succ T k, mul_def, comp_apply, hz0, map_zero, norm_zero, sq, zero_mul, mul_zero]
  rw [hvanish, zero_add] at hsum
  simp only [Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one, pow_zero,
    one_apply_eq_self] at hsum
  have hnz : ‖z‖ ^ 2 = 0 := (mul_eq_zero.mp hsum).resolve_left (pow_ne_zero m (by norm_num))
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hnz)

/-- Agler–Stankus linear norm-squared growth formula for $2$-isometries: for every `x : H` and
`k : ℕ`, `‖(T ^ k) x‖ ^ 2 = ‖x‖ ^ 2 + k * (‖T x‖ ^ 2 - ‖x‖ ^ 2)`. -/
theorem IsMIsometry.norm_sq_pow_two {T : H →L[𝕜] H} (h : IsMIsometry 2 T) (x : H) (k : ℕ) :
    ‖(T ^ k) x‖ ^ 2 = ‖x‖ ^ 2 + (k : ℝ) * (‖T x‖ ^ 2 - ‖x‖ ^ 2) := by
  have hstep : ∀ y : H, ‖(T ^ 2) y‖ ^ 2 = 2 * ‖T y‖ ^ 2 - ‖y‖ ^ 2 := fun y ↦ by
    have hy := (isMIsometry_iff_forall_norm_sq 2 T).mp h y
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton] at hy
    have hc1 : Nat.choose 2 1 = 2 := by decide
    rw [hc1] at hy
    simp only [Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one, pow_zero,
      one_apply_eq_self, Nat.reduceSub, pow_one, Nat.cast_ofNat, Nat.sub_self,
      Nat.choose_self] at hy
    norm_num at hy; linarith
  suffices hpair : ∀ n : ℕ, ‖(T ^ n) x‖ ^ 2 = ‖x‖ ^ 2 + (n : ℝ) * (‖T x‖ ^ 2 - ‖x‖ ^ 2) ∧
      ‖(T ^ (n + 1)) x‖ ^ 2 = ‖x‖ ^ 2 + ((n + 1 : ℕ) : ℝ) * (‖T x‖ ^ 2 - ‖x‖ ^ 2) from (hpair k).1
  intro n; induction n with
  | zero =>
      refine ⟨by simp only [pow_zero, one_apply_eq_self, Nat.cast_zero, zero_mul, add_zero], ?_⟩
      simp only [zero_add, pow_one, Nat.cast_one, one_mul]; ring
  | succ n ih =>
      refine ⟨ih.2, ?_⟩
      have hrec := hstep ((T ^ n) x)
      have hp2 : (T ^ 2) ((T ^ n) x) = (T ^ (n + 2)) x := by
        rw [← comp_apply, ← mul_def, ← pow_add, add_comm]
      have hp1 : T ((T ^ n) x) = (T ^ (n + 1)) x := by rw [← comp_apply, ← mul_def, ← pow_succ']
      rw [hp2, hp1, ih.1, ih.2] at hrec; push_cast at hrec ⊢; linarith

/-- Agler–Stankus expansivity of $2$-isometries: `‖x‖ ≤ ‖T x‖` for every `x : H`. -/
theorem IsMIsometry.norm_le_norm_apply {T : H →L[𝕜] H} (h : IsMIsometry 2 T) (x : H) :
    ‖x‖ ≤ ‖T x‖ := by
  by_contra! hlt
  have hsq : ‖T x‖ ^ 2 < ‖x‖ ^ 2 := by nlinarith [norm_nonneg (T x)]
  set d : ℝ := ‖x‖ ^ 2 - ‖T x‖ ^ 2
  have hd : 0 < d := sub_pos.mpr hsq
  obtain ⟨k, hk⟩ := exists_nat_gt (‖x‖ ^ 2 / d)
  have hkd : ‖x‖ ^ 2 < (k : ℝ) * d := (div_lt_iff₀ hd).mp hk
  have hnonneg : 0 ≤ ‖(T ^ k) x‖ ^ 2 := sq_nonneg _
  have hform := h.norm_sq_pow_two x k
  linarith

/-- Finite-difference polynomial characterization of $m$-isometries (`1 ≤ m`): `T` is an
$m$-isometry if and only if for every vector `x : H`, the orbit norm-squared sequence
`k ↦ ‖(T ^ k) x‖ ^ 2` agrees on `ℕ` with a real polynomial of `natDegree < m`. -/
theorem isMIsometry_iff_exists_polynomial {m : ℕ} (hm : 1 ≤ m) (T : H →L[𝕜] H) :
    IsMIsometry m T ↔
      ∀ x : H, ∃ P : ℝ[X], P.natDegree < m ∧ ∀ k : ℕ, P.eval (k : ℝ) = ‖(T ^ k) x‖ ^ 2 := by
  rw [isMIsometry_iff_forall_norm_sq]
  constructor
  · intro h x
    refine (forall_fwdDiff_iter_eq_zero_iff_exists_polynomial hm
      (fun k ↦ ‖(T ^ k) x‖ ^ 2)).mp fun n ↦ ?_
    rw [fwdDiff_iter_real_eq_sum]
    convert h ((T ^ n) x) using 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [add_comm n k, pow_add, mul_def, comp_apply]
  · intro h x
    obtain ⟨P, hPdeg, hPeval⟩ := h x
    have h0 := (forall_fwdDiff_iter_eq_zero_iff_exists_polynomial hm
      (fun k ↦ ‖(T ^ k) x‖ ^ 2)).mpr ⟨P, hPdeg, hPeval⟩ 0
    rw [fwdDiff_iter_real_eq_sum] at h0
    simpa only [zero_add] using h0

/-- Finite-difference polynomial characterization of quasi-$m$-isometries (`1 ≤ m`): `T` is a
quasi-$m$-isometry if and only if for every vector `x : H`, the shifted orbit norm-squared sequence
`k ↦ ‖(T ^ (k + 1)) x‖ ^ 2` agrees on `ℕ` with a real polynomial of `natDegree < m`. -/
theorem isQuasiMIsometry_iff_exists_polynomial {m : ℕ} (hm : 1 ≤ m) (T : H →L[𝕜] H) :
    IsQuasiMIsometry m T ↔
      ∀ x : H, ∃ P : ℝ[X], P.natDegree < m ∧ ∀ k : ℕ, P.eval (k : ℝ) = ‖(T ^ (k + 1)) x‖ ^ 2 := by
  rw [isQuasiMIsometry_iff_forall_norm_sq]
  constructor
  · intro h x
    refine (forall_fwdDiff_iter_eq_zero_iff_exists_polynomial hm
      (fun k ↦ ‖(T ^ (k + 1)) x‖ ^ 2)).mp fun n ↦ ?_
    rw [fwdDiff_iter_real_eq_sum]
    convert h ((T ^ n) x) using 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hexp : n + k + 1 = k + 1 + n := by omega
    rw [hexp, pow_add, mul_def, comp_apply]
  · intro h x
    obtain ⟨P, hPdeg, hPeval⟩ := h x
    have h0 := (forall_fwdDiff_iter_eq_zero_iff_exists_polynomial hm
      (fun k ↦ ‖(T ^ (k + 1)) x‖ ^ 2)).mpr ⟨P, hPdeg, hPeval⟩ 0
    rw [fwdDiff_iter_real_eq_sum] at h0
    simpa only [zero_add] using h0

/-- Power closure of $m$-isometries: if `1 ≤ m` and `T` is an $m$-isometry, then `T ^ n` is an
$m$-isometry for every `n : ℕ`. -/
theorem IsMIsometry.pow {m : ℕ} {T : H →L[𝕜] H} (h : IsMIsometry m T) (hm : 1 ≤ m) (n : ℕ) :
    IsMIsometry m (T ^ n) := by
  rw [isMIsometry_iff_exists_polynomial hm] at h ⊢
  intro x
  obtain ⟨P, hPdeg, hPeval⟩ := h x
  refine ⟨P.comp (C (n : ℝ) * X), ?_, fun k ↦ ?_⟩
  · rw [natDegree_comp]
    have hlin : (C (n : ℝ) * X).natDegree ≤ 1 :=
      (natDegree_C_mul_le (n : ℝ) X).trans natDegree_X_le
    exact (Nat.mul_le_mul_left P.natDegree hlin).trans_lt (by simpa only [mul_one] using hPdeg)
  · rw [eval_comp, eval_mul, eval_C, eval_X, ← Nat.cast_mul, hPeval (n * k), pow_mul]

/-- Power closure of quasi-$m$-isometries: if `1 ≤ m`, `1 ≤ n`, and `T` is a quasi-$m$-isometry,
then `T ^ n` is a quasi-$m$-isometry. -/
theorem IsQuasiMIsometry.pow {m : ℕ} {T : H →L[𝕜] H} (h : IsQuasiMIsometry m T) (hm : 1 ≤ m)
    {n : ℕ} (hn : 1 ≤ n) :
    IsQuasiMIsometry m (T ^ n) := by
  rw [isQuasiMIsometry_iff_exists_polynomial hm] at h ⊢
  intro x
  obtain ⟨P, hPdeg, hPeval⟩ := h x
  let L : ℝ[X] := C (n : ℝ) * X + C ((n - 1 : ℕ) : ℝ)
  refine ⟨P.comp L, ?_, fun k ↦ ?_⟩
  · rw [natDegree_comp]
    have hL : L.natDegree ≤ 1 := by
      refine (natDegree_add_C (p := C (n : ℝ) * X) (a := ((n - 1 : ℕ) : ℝ))).le.trans ?_
      exact (natDegree_C_mul_le (n : ℝ) X).trans natDegree_X_le
    exact (Nat.mul_le_mul_left P.natDegree hL).trans_lt (by simpa only [mul_one] using hPdeg)
  · rw [eval_comp, show L.eval (k : ℝ) = ((n * k + (n - 1) : ℕ) : ℝ) by
      simp only [L, eval_add, eval_mul, eval_C, eval_X, Nat.cast_add, Nat.cast_mul],
      hPeval (n * k + (n - 1))]
    have hexp : n * k + (n - 1) + 1 = n * (k + 1) := by
      rw [add_assoc, Nat.sub_add_cancel hn, mul_add, mul_one]
    rw [hexp, pow_mul]

end HierarchyAndPowers

end ContinuousLinearMap

end

public section

open scoped InnerProductSpace ENNReal

namespace ContinuousLinearMap

/-! ### Section 4: Concrete Separation Witnesses -/

section SeparationWitnesses

private noncomputable def dirichletShiftSeq (f : ℕ → ℂ) : ℕ → ℂ
  | 0 => 0
  | n + 1 => (Real.sqrt ((n + 2 : ℝ) / (n + 1 : ℝ)) : ℂ) * f n

private lemma dirichletWeight_nonneg (n : ℕ) : 0 ≤ (n + 2 : ℝ) / (n + 1 : ℝ) :=
  div_nonneg (by positivity) (by positivity)

private lemma dirichletWeight_le_two (n : ℕ) : (n + 2 : ℝ) / (n + 1 : ℝ) ≤ 2 := by
  rw [div_le_iff₀ (by positivity : (0 : ℝ) < n + 1)]
  linarith

private lemma norm_sq_dirichletShiftSeq_succ (f : ℕ → ℂ) (n : ℕ) :
    ‖dirichletShiftSeq f (n + 1)‖ ^ 2 = ((n + 2 : ℝ) / (n + 1 : ℝ)) * ‖f n‖ ^ 2 := by
  rw [dirichletShiftSeq, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
    Real.sq_sqrt (dirichletWeight_nonneg n)]

private lemma summable_norm_sq_l2 (f : lp (fun _ : ℕ ↦ ℂ) 2) :
    Summable (fun n : ℕ ↦ ‖f n‖ ^ 2) := by
  have h := (lp.memℓp f).summable (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using h

private lemma norm_sq_l2_eq_tsum (f : lp (fun _ : ℕ ↦ ℂ) 2) :
    ‖f‖ ^ 2 = ∑' n : ℕ, ‖f n‖ ^ 2 := by
  have h := lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal) f
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using h

private lemma memℓp_dirichletShiftSeq (f : lp (fun _ : ℕ ↦ ℂ) 2) :
    Memℓp (dirichletShiftSeq f) 2 := by
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two]
  rw [← summable_nat_add_iff 1]
  refine Summable.of_nonneg_of_le (fun n ↦ sq_nonneg _) (fun n ↦ ?_)
    ((summable_norm_sq_l2 f).mul_left 2)
  rw [norm_sq_dirichletShiftSeq_succ]
  exact mul_le_mul_of_nonneg_right (dirichletWeight_le_two n) (sq_nonneg _)

private noncomputable def dirichletShiftLM :
    lp (fun _ : ℕ ↦ ℂ) 2 →ₗ[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 where
  toFun f := ⟨dirichletShiftSeq f, memℓp_dirichletShiftSeq f⟩
  map_add' f g := by
    ext k; cases k with
    | zero =>
        change dirichletShiftSeq (f + g) 0 = dirichletShiftSeq f 0 + dirichletShiftSeq g 0
        simp only [dirichletShiftSeq, add_zero]
    | succ n =>
        change dirichletShiftSeq (f + g) (n + 1) =
          dirichletShiftSeq f (n + 1) + dirichletShiftSeq g (n + 1)
        simp only [dirichletShiftSeq, Pi.add_apply, mul_add]
  map_smul' c f := by
    ext k; cases k with
    | zero =>
        change dirichletShiftSeq (c • f) 0 = c * dirichletShiftSeq f 0
        simp only [dirichletShiftSeq, mul_zero]
    | succ n =>
        change dirichletShiftSeq (c • f) (n + 1) = c * dirichletShiftSeq f (n + 1)
        simp only [dirichletShiftSeq, Pi.smul_apply, smul_eq_mul]; ring

/-- The *Dirichlet unilateral shift* on `ℓ²(ℕ, ℂ) = lp (fun _ : ℕ ↦ ℂ) 2`, sending a sequence
`f` to `(0, √2 f₀, √(3/2) f₁, √(4/3) f₂, …)` with `(D f)_{n + 1} = √((n + 2) / (n + 1)) f_n`. -/
noncomputable def dirichletShift : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 :=
  dirichletShiftLM.mkContinuous (Real.sqrt 2) fun f ↦ by
    have hsum : Summable (fun k : ℕ ↦ ‖(dirichletShiftLM f) k‖ ^ 2) := summable_norm_sq_l2 _
    have htsum_le : ‖dirichletShiftLM f‖ * ‖dirichletShiftLM f‖ ≤
        (Real.sqrt 2 * ‖f‖) * (Real.sqrt 2 * ‖f‖) := by
      rw [← sq, ← sq, norm_sq_l2_eq_tsum, hsum.tsum_eq_zero_add]
      change ‖dirichletShiftSeq f 0‖ ^ 2 + ∑' n : ℕ, ‖dirichletShiftSeq f (n + 1)‖ ^ 2 ≤
        (Real.sqrt 2 * ‖f‖) ^ 2
      simp only [dirichletShiftSeq, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, zero_add]
      have h1 : Summable (fun n : ℕ ↦ ‖dirichletShiftSeq f (n + 1)‖ ^ 2) :=
        (summable_nat_add_iff 1).mpr hsum
      have h2 : Summable (fun n : ℕ ↦ 2 * ‖f n‖ ^ 2) := (summable_norm_sq_l2 f).mul_left 2
      calc ∑' n : ℕ, ‖dirichletShiftSeq f (n + 1)‖ ^ 2
          ≤ ∑' n : ℕ, 2 * ‖f n‖ ^ 2 := h1.tsum_le_tsum (fun n ↦ by
              rw [norm_sq_dirichletShiftSeq_succ]
              exact mul_le_mul_of_nonneg_right (dirichletWeight_le_two n) (sq_nonneg _)) h2
        _ = 2 * ∑' n : ℕ, ‖f n‖ ^ 2 := tsum_mul_left
        _ = (Real.sqrt 2 * ‖f‖) ^ 2 := by
            rw [← norm_sq_l2_eq_tsum, mul_pow, Real.sq_sqrt (by norm_num)]
    exact nonneg_le_nonneg_of_sq_le_sq (by positivity) htsum_le

@[simp]
theorem dirichletShift_apply_zero (f : lp (fun _ : ℕ ↦ ℂ) 2) : dirichletShift f 0 = 0 := by
  simp only [dirichletShift, dirichletShiftLM, LinearMap.mkContinuous_apply, LinearMap.coe_mk,
    AddHom.coe_mk, lp.coe_mk, dirichletShiftSeq]

@[simp]
theorem dirichletShift_apply_succ (f : lp (fun _ : ℕ ↦ ℂ) 2) (n : ℕ) :
    dirichletShift f (n + 1) = (Real.sqrt ((n + 2 : ℝ) / (n + 1 : ℝ)) : ℂ) * f n := by
  simp only [dirichletShift, dirichletShiftLM, LinearMap.mkContinuous_apply, LinearMap.coe_mk,
    AddHom.coe_mk, lp.coe_mk, dirichletShiftSeq]

private lemma norm_sq_dirichletShift (f : lp (fun _ : ℕ ↦ ℂ) 2) :
    ‖dirichletShift f‖ ^ 2 = ∑' n : ℕ, ((n + 2 : ℝ) / (n + 1 : ℝ)) * ‖f n‖ ^ 2 := by
  rw [norm_sq_l2_eq_tsum, (summable_norm_sq_l2 (dirichletShift f)).tsum_eq_zero_add]
  simp only [dirichletShift_apply_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, zero_add]
  exact tsum_congr fun n ↦ by
    rw [dirichletShift_apply_succ, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt (dirichletWeight_nonneg n)]

private lemma norm_sq_dirichletShift_sq (f : lp (fun _ : ℕ ↦ ℂ) 2) :
    ‖(dirichletShift ^ 2) f‖ ^ 2 = ∑' n : ℕ, ((n + 3 : ℝ) / (n + 1 : ℝ)) * ‖f n‖ ^ 2 := by
  have hpow : (dirichletShift ^ 2) f = dirichletShift (dirichletShift f) := by
    rw [sq, mul_def, comp_apply]
  rw [hpow, norm_sq_dirichletShift]
  have hsum : Summable (fun k : ℕ ↦ ((k + 2 : ℝ) / (k + 1 : ℝ)) * ‖dirichletShift f k‖ ^ 2) :=
    Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (dirichletWeight_nonneg k) (sq_nonneg _))
      (fun k ↦ mul_le_mul_of_nonneg_right (dirichletWeight_le_two k) (sq_nonneg _))
      ((summable_norm_sq_l2 (dirichletShift f)).mul_left 2)
  rw [hsum.tsum_eq_zero_add]
  simp only [dirichletShift_apply_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, mul_zero, zero_add]
  refine tsum_congr fun n ↦ ?_
  rw [dirichletShift_apply_succ, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt (dirichletWeight_nonneg n)]
  have hn2 : (n + 1 + 1 : ℝ) ≠ 0 := by positivity
  push_cast; field_simp [hn2]; ring

/-- The Dirichlet unilateral shift on `ℓ²(ℕ, ℂ)` is a $2$-isometry. -/
theorem isMIsometry_two_dirichletShift : IsMIsometry 2 dirichletShift := by
  rw [isMIsometry_iff_forall_norm_sq]; intro f
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton]
  have hc1 : Nat.choose 2 1 = 2 := by decide
  rw [hc1]
  simp only [Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one, pow_zero,
    one_apply_eq_self, Nat.reduceSub, pow_one, Nat.cast_ofNat, Nat.sub_self, Nat.choose_self]
  rw [norm_sq_dirichletShift, norm_sq_dirichletShift_sq, norm_sq_l2_eq_tsum]
  have hs0 : Summable (fun n : ℕ ↦ ‖f n‖ ^ 2) := summable_norm_sq_l2 f
  have hs1 : Summable (fun n : ℕ ↦ ((n + 2 : ℝ) / (n + 1 : ℝ)) * ‖f n‖ ^ 2) :=
    Summable.of_nonneg_of_le (fun n ↦ mul_nonneg (dirichletWeight_nonneg n) (sq_nonneg _))
      (fun n ↦ mul_le_mul_of_nonneg_right (dirichletWeight_le_two n) (sq_nonneg _))
      (hs0.mul_left 2)
  have hs2 : Summable (fun n : ℕ ↦ ((n + 3 : ℝ) / (n + 1 : ℝ)) * ‖f n‖ ^ 2) := by
    refine Summable.of_nonneg_of_le
      (fun n ↦ mul_nonneg (div_nonneg (by positivity) (by positivity)) (sq_nonneg _))
      (fun n ↦ mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)) (hs0.mul_left 3)
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < n + 1)]; linarith
  have hlin : (-1 : ℝ) ^ 2 * (∑' n : ℕ, ‖f n‖ ^ 2) +
        -1 * 2 * (∑' n : ℕ, ((n + 2 : ℝ) / (n + 1 : ℝ)) * ‖f n‖ ^ 2) +
        1 * (∑' n : ℕ, ((n + 3 : ℝ) / (n + 1 : ℝ)) * ‖f n‖ ^ 2) =
      (∑' n : ℕ, ((n + 3 : ℝ) / (n + 1 : ℝ)) * ‖f n‖ ^ 2) -
        (∑' n : ℕ, 2 * (((n + 2 : ℝ) / (n + 1 : ℝ)) * ‖f n‖ ^ 2)) + ∑' n : ℕ, ‖f n‖ ^ 2 := by
    rw [tsum_mul_left]; ring
  rw [hlin, ← hs2.tsum_sub (hs1.mul_left 2), ← (hs2.sub (hs1.mul_left 2)).tsum_add hs0]
  convert tsum_zero with n
  have hn1 : (n + 1 : ℝ) ≠ 0 := by positivity
  field_simp [hn1]; ring

private lemma norm_sq_dirichletShift_single_zero :
    ‖dirichletShift (lp.single (E := fun _ : ℕ ↦ ℂ) 2 0 (1 : ℂ))‖ ^ 2 = 2 := by
  rw [norm_sq_dirichletShift, tsum_eq_single 0 fun n hn ↦ by
    simp only [lp.single_apply, Pi.single_eq_of_ne hn, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, mul_zero]]
  simp only [Nat.cast_zero, zero_add, div_one, lp.single_apply, Pi.single_eq_same, norm_one,
    one_pow, mul_one]

/-- The Dirichlet unilateral shift on `ℓ²(ℕ, ℂ)` is not an `Isometry` (and hence not a
$1$-isometry). -/
theorem not_isometry_dirichletShift : ¬ Isometry dirichletShift := fun hiso ↦ by
  let e0 : lp (fun _ : ℕ ↦ ℂ) 2 := lp.single 2 0 (1 : ℂ)
  have he0 : ‖e0‖ = 1 := by rw [lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2), norm_one]
  have h1 : ‖dirichletShift e0‖ ^ 2 = 1 := by
    rw [hiso.norm_map_of_map_zero (map_zero _), he0, one_pow]
  linarith [norm_sq_dirichletShift_single_zero]

/-- The Dirichlet unilateral shift on `ℓ²(ℕ, ℂ)` is not a quasi-isometry, although it is a
$2$-isometry (and hence a quasi-$2$-isometry). -/
theorem not_isQuasiIsometryOp_dirichletShift : ¬ IsQuasiIsometryOp dirichletShift := fun hq ↦ by
  let e0 : lp (fun _ : ℕ ↦ ℂ) 2 := lp.single 2 0 (1 : ℂ)
  have he0 : ‖e0‖ = 1 := by rw [lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2), norm_one]
  have hD2e0 : ‖(dirichletShift ^ 2) e0‖ ^ 2 = 3 := by
    rw [isMIsometry_two_dirichletShift.norm_sq_pow_two e0 2, he0,
      norm_sq_dirichletShift_single_zero]
    norm_num
  have heq := (isQuasiIsometryOp_iff_forall_norm_sq dirichletShift).mp hq e0
  have hsq : ‖(dirichletShift ^ 2) e0‖ ^ 2 = ‖dirichletShift e0‖ ^ 2 := by rw [heq]
  linarith [norm_sq_dirichletShift_single_zero]

/-- The zero-augmented Dirichlet shift `(c, f) ↦ (0, dirichletShift f)` on the orthogonal direct
sum `WithLp 2 (ℂ × lp (fun _ : ℕ ↦ ℂ) 2)`. -/
noncomputable def quasiDirichletShift :
    WithLp 2 (ℂ × lp (fun _ : ℕ ↦ ℂ) 2) →L[ℂ] WithLp 2 (ℂ × lp (fun _ : ℕ ↦ ℂ) 2) :=
  (WithLp.prodContinuousLinearEquiv 2 ℂ ℂ (lp (fun _ : ℕ ↦ ℂ) 2)).symm.toContinuousLinearMap ∘L
    ((0 : ℂ →L[ℂ] ℂ).prodMap dirichletShift) ∘L
    (WithLp.prodContinuousLinearEquiv 2 ℂ ℂ (lp (fun _ : ℕ ↦ ℂ) 2)).toContinuousLinearMap

@[simp]
theorem quasiDirichletShift_apply (x : WithLp 2 (ℂ × lp (fun _ : ℕ ↦ ℂ) 2)) :
    quasiDirichletShift x = WithLp.toLp 2 (0, dirichletShift (WithLp.ofLp x).2) := by
  change WithLp.toLp 2 (0, dirichletShift (WithLp.ofLp x).2) = _; rfl

private lemma quasiDirichletShift_pow_succ_apply (k : ℕ)
    (x : WithLp 2 (ℂ × lp (fun _ : ℕ ↦ ℂ) 2)) :
    (quasiDirichletShift ^ (k + 1)) x =
      WithLp.toLp 2 (0, (dirichletShift ^ (k + 1)) (WithLp.ofLp x).2) := by
  induction k with
  | zero => simp only [zero_add, pow_one, quasiDirichletShift_apply]
  | succ k ih =>
      rw [pow_succ', mul_def, comp_apply, ih, quasiDirichletShift_apply, WithLp.ofLp_toLp]
      dsimp only; rw [pow_succ' dirichletShift (k + 1), mul_def, comp_apply]

private lemma norm_sq_toLp_zero_left (g : lp (fun _ : ℕ ↦ ℂ) 2) :
    ‖(WithLp.toLp 2 ((0 : ℂ), g) : WithLp 2 (ℂ × lp (fun _ : ℕ ↦ ℂ) 2))‖ ^ 2 = ‖g‖ ^ 2 := by
  rw [WithLp.prod_norm_sq_eq_of_L2]; dsimp only [WithLp.toLp_fst, WithLp.toLp_snd]
  simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add]

/-- `quasiDirichletShift` is a quasi-$2$-isometry. -/
theorem isQuasiMIsometry_two_quasiDirichletShift : IsQuasiMIsometry 2 quasiDirichletShift := by
  rw [isQuasiMIsometry_iff_forall_norm_sq]; intro x
  convert (isQuasiMIsometry_iff_forall_norm_sq 2 dirichletShift).mp
    isMIsometry_two_dirichletShift.isQuasiMIsometry (WithLp.ofLp x).2 using 1
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [quasiDirichletShift_pow_succ_apply, norm_sq_toLp_zero_left]

/-- `quasiDirichletShift` is not a quasi-isometry. -/
theorem not_isQuasiIsometryOp_quasiDirichletShift :
    ¬ IsQuasiIsometryOp quasiDirichletShift := fun hq ↦ by
  let e0 : lp (fun _ : ℕ ↦ ℂ) 2 := lp.single 2 0 (1 : ℂ)
  let x0 : WithLp 2 (ℂ × lp (fun _ : ℕ ↦ ℂ) 2) := WithLp.toLp 2 (0, e0)
  have he0 : ‖e0‖ = 1 := by rw [lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2), norm_one]
  have heq := (isQuasiIsometryOp_iff_forall_norm_sq quasiDirichletShift).mp hq x0
  have hsq : ‖(quasiDirichletShift ^ 2) x0‖ ^ 2 = ‖quasiDirichletShift x0‖ ^ 2 := by rw [heq]
  have h1 : ‖quasiDirichletShift x0‖ ^ 2 = 2 := by
    rw [quasiDirichletShift_apply, norm_sq_toLp_zero_left, WithLp.ofLp_toLp]
    exact norm_sq_dirichletShift_single_zero
  have h2 : ‖(quasiDirichletShift ^ 2) x0‖ ^ 2 = 3 := by
    rw [quasiDirichletShift_pow_succ_apply 1 x0, norm_sq_toLp_zero_left, WithLp.ofLp_toLp,
      isMIsometry_two_dirichletShift.norm_sq_pow_two e0 2, norm_sq_dirichletShift_single_zero, he0]
    norm_num
  linarith

/-- `quasiDirichletShift` is not an $m$-isometry for any `m : ℕ`. -/
theorem not_isMIsometry_quasiDirichletShift (m : ℕ) :
    ¬ IsMIsometry m quasiDirichletShift := fun hm ↦ by
  let v : WithLp 2 (ℂ × lp (fun _ : ℕ ↦ ℂ) 2) := WithLp.toLp 2 ((1 : ℂ), 0)
  have hv0 : quasiDirichletShift v = 0 := by
    rw [quasiDirichletShift_apply, WithLp.ofLp_toLp, map_zero]; rfl
  exact one_ne_zero (congr_arg (fun z ↦ (WithLp.ofLp z).1)
    (hm.injective (hv0.trans (map_zero _).symm)))

/-- Orthogonal projection `(z, w) ↦ (z, 0)` onto the first coordinate of `WithLp 2 (ℂ × ℂ)`. -/
noncomputable def fstProj2Op : WithLp 2 (ℂ × ℂ) →L[ℂ] WithLp 2 (ℂ × ℂ) :=
  (WithLp.prodContinuousLinearEquiv 2 ℂ ℂ ℂ).symm.toContinuousLinearMap ∘L
    ((ContinuousLinearMap.id ℂ ℂ).prodMap (0 : ℂ →L[ℂ] ℂ)) ∘L
    (WithLp.prodContinuousLinearEquiv 2 ℂ ℂ ℂ).toContinuousLinearMap

@[simp]
theorem fstProj2Op_apply (x : WithLp 2 (ℂ × ℂ)) :
    fstProj2Op x = WithLp.toLp 2 ((WithLp.ofLp x).1, 0) := by
  change WithLp.toLp 2 ((WithLp.ofLp x).1, 0) = _; rfl

/-- The coordinate projection `fstProj2Op` on `WithLp 2 (ℂ × ℂ)` is a quasi-isometry. -/
theorem isQuasiIsometryOp_fstProj2Op : IsQuasiIsometryOp fstProj2Op := by
  rw [isQuasiIsometryOp_iff_forall_norm_sq]; intro x
  rw [show (fstProj2Op ^ 2) x = fstProj2Op x by
    rw [sq, mul_def, comp_apply, fstProj2Op_apply, fstProj2Op_apply, WithLp.ofLp_toLp]]

/-- The coordinate projection `fstProj2Op` on `WithLp 2 (ℂ × ℂ)` is not an $m$-isometry for any
`m : ℕ`. -/
theorem not_isMIsometry_fstProj2Op (m : ℕ) : ¬ IsMIsometry m fstProj2Op := fun hm ↦ by
  let v : WithLp 2 (ℂ × ℂ) := WithLp.toLp 2 ((0 : ℂ), (1 : ℂ))
  have hv0 : fstProj2Op v = 0 := by rw [fstProj2Op_apply, WithLp.ofLp_toLp]; rfl
  exact one_ne_zero (congr_arg (fun z ↦ (WithLp.ofLp z).2)
    (hm.injective (hv0.trans (map_zero _).symm)))

/-- Existence of a genuine bounded $2$-isometry on `ℓ²(ℕ, ℂ)` that is neither an `Isometry` nor a
quasi-isometry. -/
theorem exists_isMIsometry_two_not_isometry :
    ∃ T : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2,
      IsMIsometry 2 T ∧ ¬ Isometry T ∧ ¬ IsQuasiIsometryOp T :=
  ⟨dirichletShift, isMIsometry_two_dirichletShift, not_isometry_dirichletShift,
    not_isQuasiIsometryOp_dirichletShift⟩

/-- Existence of a genuine bounded quasi-$2$-isometry that is neither a quasi-isometry nor an
$m$-isometry for any `m : ℕ`. -/
theorem exists_isQuasiMIsometry_two_not_isQuasiIsometryOp_not_isMIsometry :
    ∃ S : WithLp 2 (ℂ × lp (fun _ : ℕ ↦ ℂ) 2) →L[ℂ] WithLp 2 (ℂ × lp (fun _ : ℕ ↦ ℂ) 2),
      IsQuasiMIsometry 2 S ∧ ¬ IsQuasiIsometryOp S ∧ ∀ m : ℕ, ¬ IsMIsometry m S :=
  ⟨quasiDirichletShift, isQuasiMIsometry_two_quasiDirichletShift,
    not_isQuasiIsometryOp_quasiDirichletShift, not_isMIsometry_quasiDirichletShift⟩

/-- Existence of a genuine bounded quasi-isometry on `WithLp 2 (ℂ × ℂ)` that is not an
$m$-isometry for any `m : ℕ`. -/
theorem exists_isQuasiIsometryOp_not_isMIsometry :
    ∃ P : WithLp 2 (ℂ × ℂ) →L[ℂ] WithLp 2 (ℂ × ℂ),
      IsQuasiIsometryOp P ∧ ∀ m : ℕ, ¬ IsMIsometry m P :=
  ⟨fstProj2Op, isQuasiIsometryOp_fstProj2Op, not_isMIsometry_fstProj2Op⟩

end SeparationWitnesses

end ContinuousLinearMap

end

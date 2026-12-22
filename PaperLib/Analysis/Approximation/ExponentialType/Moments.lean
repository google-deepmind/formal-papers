module

public import PaperLib.Analysis.Approximation.ExponentialType.PolyGrowth
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Operators of Exponential Type, Central Moment Recurrences, and Bernstein Moments

This module formalizes the Ismail–May / Volkov differential theory of positive linear operators of
exponential type on subsets `I ⊆ ℝ`:

1. **Operators of exponential type (`PositiveLinearMap.IsExpTypeSeq`)**: sequences `(S n)_{n ≥ 1}`
   of positive linear operators `ContinuousMap.polyGrowthSubalgebra (closure I) →ₚ[ℝ] C(I, ℝ)`
   preserving constants (`S n 1 = 1`) and satisfying `((S n) f)'(x) = (n / φ(x)) * (S n (ψ_x f))(x)`
   within `I` for a `C^∞` nonvanishing variance profile `φ`.
2. **Smoothness, affine preservation, moment recurrence, and low-order moments**: automatic `C^∞`
   regularity of `(S n).evalOn f` and `(S n).polyCentralMomentFun s` on `I`, affine reproduction,
   positivity `0 < φ x`, the shifted-product derivative identity, the central-moment recurrence,
   and explicit central moments of orders `0` through `6`.
3. **Reciprocal-power moment expansion (`PositiveLinearMap.expTypeMomentCoeff`)**: recursive smooth
   coefficients `g_{s, j}` representing `(S n).polyCentralMomentFun s x` in powers `(n ^ j)⁻¹` for
   `(s + 1) / 2 ≤ j ≤ s`, coefficient uniqueness, `O(n ^ (-⌊(s + 1) / 2⌋))` decay of all iterated
   derivatives of central moments, closed-form leading coefficients `g_{2m, m}` and
   `g_{2m + 1, m + 1}`, and polynomial degree bounds `≤ s` for quadratic profiles `φ`.
4. **Classical Bernstein instantiation (`PositiveLinearMap.isExpTypeSeq_bernsteinExpTypeOp`)**:
   verification that `PositiveLinearMap.bernsteinExpTypeOp` is of exponential type on
   `Set.Ioo (0 : ℝ) 1` with profile `x ↦ x * (1 - x)`, with variance, decay, and degree corollaries.

## Main declarations

* `PositiveLinearMap.IsExpTypeSeq`, `PositiveLinearMap.isExpTypeSeq_iff`,
  `PositiveLinearMap.IsExpTypeSeq.of_hasDerivAt`, `PositiveLinearMap.isExpTypeSeq_iff_of_isOpen`.
* `PositiveLinearMap.IsExpTypeSeq.contDiffOn_evalOn`,
  `PositiveLinearMap.IsExpTypeSeq.contDiffOn_polyCentralMomentFun`,
  `PositiveLinearMap.IsExpTypeSeq.derivWithin_centerShift_pow_mul`,
  `PositiveLinearMap.IsExpTypeSeq.centralMoment_recurrence`,
  `PositiveLinearMap.IsExpTypeSeq.profile_pos`, and explicit moments through order `6`.
* `PositiveLinearMap.expTypeMomentCoeff`, `PositiveLinearMap.contDiffOn_expTypeMomentCoeff`,
  `PositiveLinearMap.IsExpTypeSeq.polyCentralMomentFun_eq_sum_coeff`,
  `PositiveLinearMap.eq_expTypeMomentCoeff_of_forall_sum_eq`,
  `PositiveLinearMap.IsExpTypeSeq.iteratedDerivWithin_polyCentralMomentFun_isBigO`,
  `PositiveLinearMap.expTypeMomentCoeff_two_mul_self`,
  `PositiveLinearMap.expTypeMomentCoeff_two_mul_add_one`, and quadratic-profile degree bounds.
* `PositiveLinearMap.isExpTypeSeq_bernsteinExpTypeOp` and Bernstein moment corollaries.

## References

* Ulrich Abel, *Simultaneous approximation by operators of exponential type*, arXiv:2309.09099
  (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Set Asymptotics
open scoped ContDiff Nat Topology Polynomial

namespace PositiveLinearMap

/-! ### 1. Operators of Exponential Type -/

/-- `PositiveLinearMap.IsExpTypeSeq I φ S` states that `(S n)_{n ≥ 1}` is a sequence of
positive linear operators of exponential type on `I` with smooth nonvanishing variance profile `φ`:
each `S n` (`n ≥ 1`) preserves constant functions (`S n 1 = 1`), `φ` is `C^∞` and nonvanishing on
`I`, and `((S n) f)'(x) = (n / φ(x)) * (S n (ψ_x f))(x)` within `I` for all `x ∈ I`. -/
structure IsExpTypeSeq (I : Set ℝ) (φ : ℝ → ℝ)
    (S : ℕ → ContinuousMap.polyGrowthSubalgebra (closure I) →ₚ[ℝ] C(I, ℝ)) : Prop where
  /-- Constant preservation for `n ≥ 1`. -/
  map_one : ∀ ⦃n : ℕ⦄, 1 ≤ n → S n 1 = 1
  /-- Infinite smoothness of the variance profile `φ` on `I`. -/
  contDiffOn_profile : ContDiffOn ℝ ∞ φ I
  /-- Nonvanishing of `φ` on `I`. -/
  profile_ne_zero : ∀ ⦃x : ℝ⦄, x ∈ I → φ x ≠ 0
  /-- Ismail–May / Volkov differential equation on `I` for `n ≥ 1`. -/
  hasDerivWithinAt_evalOn : ∀ ⦃n : ℕ⦄, 1 ≤ n →
    ∀ (f : ContinuousMap.polyGrowthSubalgebra (closure I)) ⦃x : ℝ⦄, x ∈ I →
      HasDerivWithinAt ((S n).evalOn f)
        (((n : ℝ) / φ x) *
          (S n).evalOn (ContinuousMap.polyGrowthCenterShift (closure I) x * f) x) I x

/-- Explicit conjunction characterization of `PositiveLinearMap.IsExpTypeSeq`. -/
@[grind =] theorem isExpTypeSeq_iff {I : Set ℝ} {φ : ℝ → ℝ}
    {S : ℕ → ContinuousMap.polyGrowthSubalgebra (closure I) →ₚ[ℝ] C(I, ℝ)} :
    IsExpTypeSeq I φ S ↔
      (∀ ⦃n : ℕ⦄, 1 ≤ n → S n 1 = 1) ∧ ContDiffOn ℝ ∞ φ I ∧ (∀ ⦃x : ℝ⦄, x ∈ I → φ x ≠ 0) ∧
      (∀ ⦃n : ℕ⦄, 1 ≤ n →
        ∀ (f : ContinuousMap.polyGrowthSubalgebra (closure I)) ⦃x : ℝ⦄, x ∈ I →
          HasDerivWithinAt ((S n).evalOn f)
            (((n : ℝ) / φ x) *
              (S n).evalOn (ContinuousMap.polyGrowthCenterShift (closure I) x * f) x) I x) :=
  ⟨fun h ↦ ⟨h.map_one, h.contDiffOn_profile, h.profile_ne_zero, h.hasDerivWithinAt_evalOn⟩, fun
      ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2, h3, h4⟩⟩

/-- Construct `PositiveLinearMap.IsExpTypeSeq` from whole-line `HasDerivAt` identities on `I`. -/
theorem IsExpTypeSeq.of_hasDerivAt {I : Set ℝ} {φ : ℝ → ℝ}
    {S : ℕ → ContinuousMap.polyGrowthSubalgebra (closure I) →ₚ[ℝ] C(I, ℝ)}
    (hone : ∀ ⦃n : ℕ⦄, 1 ≤ n → S n 1 = 1) (hφ : ContDiffOn ℝ ∞ φ I)
    (hφ0 : ∀ ⦃x : ℝ⦄, x ∈ I → φ x ≠ 0)
    (hderiv : ∀ ⦃n : ℕ⦄, 1 ≤ n →
      ∀ (f : ContinuousMap.polyGrowthSubalgebra (closure I)) ⦃x : ℝ⦄, x ∈ I →
        HasDerivAt ((S n).evalOn f)
          (((n : ℝ) / φ x) *
            (S n).evalOn (ContinuousMap.polyGrowthCenterShift (closure I) x * f) x) x) :
    IsExpTypeSeq I φ S :=
  ⟨hone, hφ, hφ0, fun _ hn f _ hx ↦ (hderiv hn f hx).hasDerivWithinAt⟩

/-- On an open set `I`, `PositiveLinearMap.IsExpTypeSeq` is equivalent to the whole-line
`HasDerivAt` formulation at points of `I`. -/
theorem isExpTypeSeq_iff_of_isOpen {I : Set ℝ} (hI : IsOpen I) {φ : ℝ → ℝ}
    {S : ℕ → ContinuousMap.polyGrowthSubalgebra (closure I) →ₚ[ℝ] C(I, ℝ)} :
    IsExpTypeSeq I φ S ↔
      (∀ ⦃n : ℕ⦄, 1 ≤ n → S n 1 = 1) ∧ ContDiffOn ℝ ∞ φ I ∧ (∀ ⦃x : ℝ⦄, x ∈ I → φ x ≠ 0) ∧
      (∀ ⦃n : ℕ⦄, 1 ≤ n →
        ∀ (f : ContinuousMap.polyGrowthSubalgebra (closure I)) ⦃x : ℝ⦄, x ∈ I →
          HasDerivAt ((S n).evalOn f)
            (((n : ℝ) / φ x) *
              (S n).evalOn (ContinuousMap.polyGrowthCenterShift (closure I) x * f) x) x) :=
  ⟨fun h ↦ ⟨h.map_one, h.contDiffOn_profile, h.profile_ne_zero, fun _ hn f _ hx ↦
      (h.hasDerivWithinAt_evalOn hn f hx).hasDerivAt (hI.mem_nhds hx)⟩,
   fun ⟨h1, h2, h3, h4⟩ ↦ IsExpTypeSeq.of_hasDerivAt h1 h2 h3 h4⟩

section MomentsTheory

variable {I : Set ℝ} {φ : ℝ → ℝ}
  {S : ℕ → ContinuousMap.polyGrowthSubalgebra (closure I) →ₚ[ℝ] C(I, ℝ)}

/-- Within-`I` derivative formula for `(S n).evalOn f` under `UniqueDiffOn ℝ I`. -/
theorem IsExpTypeSeq.derivWithin_evalOn (hS : IsExpTypeSeq I φ S) (hu : UniqueDiffOn ℝ I)
    {n : ℕ} (hn : 1 ≤ n) (f : ContinuousMap.polyGrowthSubalgebra (closure I))
    {x : ℝ} (hx : x ∈ I) :
    derivWithin ((S n).evalOn f) I x =
      ((n : ℝ) / φ x) * (S n).evalOn (ContinuousMap.polyGrowthCenterShift (closure I) x * f) x :=
  (hS.hasDerivWithinAt_evalOn hn f hx).derivWithin (hu x hx)

/-- Whole-line `HasDerivAt` formula for `(S n).evalOn f` at `x ∈ I` when `I` is open. -/
theorem IsExpTypeSeq.hasDerivAt_evalOn (hS : IsExpTypeSeq I φ S) (hI : IsOpen I)
    {n : ℕ} (hn : 1 ≤ n) (f : ContinuousMap.polyGrowthSubalgebra (closure I))
    {x : ℝ} (hx : x ∈ I) :
    HasDerivAt ((S n).evalOn f) (((n : ℝ) / φ x) *
      (S n).evalOn (ContinuousMap.polyGrowthCenterShift (closure I) x * f) x) x :=
  (hS.hasDerivWithinAt_evalOn hn f hx).hasDerivAt (hI.mem_nhds hx)

/-- Whole-line `deriv` formula for `(S n).evalOn f` at `x ∈ I` when `I` is open. -/
theorem IsExpTypeSeq.deriv_evalOn (hS : IsExpTypeSeq I φ S) (hI : IsOpen I)
    {n : ℕ} (hn : 1 ≤ n) (f : ContinuousMap.polyGrowthSubalgebra (closure I))
    {x : ℝ} (hx : x ∈ I) :
    deriv ((S n).evalOn f) x =
      ((n : ℝ) / φ x) * (S n).evalOn (ContinuousMap.polyGrowthCenterShift (closure I) x * f) x :=
  (hS.hasDerivAt_evalOn hI hn f hx).deriv

/-! ### 2. Smoothness, Affine Preservation, Moment Recurrence, and Low-Order Moments -/

private lemma evalOn_centerShift_mul_eq_sub
    (L : ContinuousMap.polyGrowthSubalgebra (closure I) →ₚ[ℝ] C(I, ℝ))
    (f : ContinuousMap.polyGrowthSubalgebra (closure I)) (x : ℝ) :
    L.evalOn (ContinuousMap.polyGrowthCenterShift (closure I) x * f) x =
      L.evalOn (ContinuousMap.polyGrowthMonomial (closure I) 1 * f) x - x * L.evalOn f x := by
  rw [ContinuousMap.polyGrowthCenterShift_mul_eq_sub, L.evalOn_sub, L.evalOn_smul]

/-- Automatic `C^∞` smoothness: for any sequence of operators of exponential type on `I` with
`UniqueDiffOn ℝ I` and any `n ≥ 1`, `(S n).evalOn f` is `C^∞` on `I`. -/
theorem IsExpTypeSeq.contDiffOn_evalOn (hS : IsExpTypeSeq I φ S) (hu : UniqueDiffOn ℝ I)
    {n : ℕ} (hn : 1 ≤ n) (f : ContinuousMap.polyGrowthSubalgebra (closure I)) :
    ContDiffOn ℝ ∞ ((S n).evalOn f) I := by
  have hdiff : ∀ g : ContinuousMap.polyGrowthSubalgebra (closure I),
      DifferentiableOn ℝ ((S n).evalOn g) I :=
    fun g _ hx ↦ (hS.hasDerivWithinAt_evalOn hn g hx).differentiableWithinAt
  have hnat : ∀ (k : ℕ) (g : ContinuousMap.polyGrowthSubalgebra (closure I)),
      ContDiffOn ℝ k ((S n).evalOn g) I := fun k ↦ by
    induction k with
    | zero => exact fun g ↦ contDiffOn_zero.mpr (hdiff g).continuousOn
    | succ k ih =>
      intro g
      rw [show ((k + 1 : ℕ) : WithTop ℕ∞) = (k : WithTop ℕ∞) + 1 by norm_cast,
        contDiffOn_succ_iff_derivWithin hu]
      refine ⟨hdiff g, fun hω ↦ by simp at hω, ?_⟩
      have hrhs : ContDiffOn ℝ k (fun x ↦ ((n : ℝ) / φ x) *
          ((S n).evalOn (ContinuousMap.polyGrowthMonomial (closure I) 1 * g) x -
            x * (S n).evalOn g x)) I :=
        (contDiffOn_const.div (hS.contDiffOn_profile.of_le (by simp))
          fun _ hx ↦ hS.profile_ne_zero hx).mul
          ((ih (ContinuousMap.polyGrowthMonomial (closure I) 1 * g)).sub (contDiffOn_id.mul (ih g)))
      exact hrhs.congr fun x hx ↦ by
        rw [hS.derivWithin_evalOn hu hn g hx, evalOn_centerShift_mul_eq_sub]
  exact contDiffOn_infty.mpr fun k ↦ hnat k f

/-- Smoothness of the shifted-product map `x ↦ (S n).evalOn (ψ_x ^ m * f) x` on `I`. -/
theorem IsExpTypeSeq.contDiffOn_centerShift_pow_mul (hS : IsExpTypeSeq I φ S)
    (hu : UniqueDiffOn ℝ I) {n : ℕ} (hn : 1 ≤ n) (m : ℕ)
    (f : ContinuousMap.polyGrowthSubalgebra (closure I)) :
    ContDiffOn ℝ ∞
      (fun x ↦ (S n).evalOn (ContinuousMap.polyGrowthCenterShift (closure I) x ^ m * f) x) I := by
  rw [show (fun x ↦ (S n).evalOn
        (ContinuousMap.polyGrowthCenterShift (closure I) x ^ m * f) x) =
      fun x ↦ ∑ k ∈ Finset.range (m + 1), (m.choose k : ℝ) * (-x) ^ (m - k) *
        (S n).evalOn (ContinuousMap.polyGrowthMonomial (closure I) k * f) x from
    funext fun x ↦ (S n).evalOn_centerShift_pow_mul_eq_sum f m x]
  exact ContDiffOn.sum fun k _ ↦
    (contDiffOn_const.mul (contDiffOn_id.neg.pow (m - k))).mul (hS.contDiffOn_evalOn hu hn _)

/-- Every central-moment function `(S n).polyCentralMomentFun s` (`n ≥ 1`) is `C^∞` on `I`. -/
theorem IsExpTypeSeq.contDiffOn_polyCentralMomentFun (hS : IsExpTypeSeq I φ S)
    (hu : UniqueDiffOn ℝ I) {n : ℕ} (hn : 1 ≤ n) (s : ℕ) :
    ContDiffOn ℝ ∞ ((S n).polyCentralMomentFun s) I := by
  rw [show (S n).polyCentralMomentFun s =
      fun x ↦ (S n).evalOn (ContinuousMap.polyGrowthCenterShift (closure I) x ^ s * 1) x from
    funext fun x ↦ by rw [mul_one, ← (S n).polyCentralMomentFun_def]]
  exact hS.contDiffOn_centerShift_pow_mul hu hn s 1

/-- Zeroth central moment of an operator of exponential type (`n ≥ 1`) equals `1` on `I`. -/
theorem IsExpTypeSeq.polyCentralMomentFun_zero (hS : IsExpTypeSeq I φ S)
    {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : x ∈ I) :
    (S n).polyCentralMomentFun 0 x = 1 :=
  (S n).polyCentralMomentFun_zero hx (hS.map_one hn)

/-- First central moment of an operator of exponential type (`n ≥ 1`) vanishes on `I`. -/
theorem IsExpTypeSeq.polyCentralMomentFun_one (hS : IsExpTypeSeq I φ S) (hu : UniqueDiffOn ℝ I)
    {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : x ∈ I) :
    (S n).polyCentralMomentFun 1 x = 0 := by
  have hconst : Set.EqOn ((S n).evalOn 1) (fun _ ↦ (1 : ℝ)) I := fun y hy ↦ by
    simpa using (S n).evalOn_algebraMap_of_map_one (c := 1) (hS.map_one hn) hy
  have hd0 := ((hasDerivWithinAt_const x I (1 : ℝ)).congr hconst (hconst hx)).derivWithin (hu x hx)
  have hd1 := hS.derivWithin_evalOn hu hn 1 hx
  rw [mul_one, ← pow_one (ContinuousMap.polyGrowthCenterShift (closure I) x),
    ← (S n).polyCentralMomentFun_def, hd0] at hd1
  exact (mul_eq_zero.mp hd1.symm).resolve_left
    (div_ne_zero (Nat.cast_ne_zero.mpr (by omega)) (hS.profile_ne_zero hx))

/-- Operators of exponential type (`n ≥ 1`) reproduce the linear monomial `e_1(t) = t` on `I`. -/
theorem IsExpTypeSeq.evalOn_monomial_one (hS : IsExpTypeSeq I φ S) (hu : UniqueDiffOn ℝ I)
    {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : x ∈ I) :
    (S n).evalOn (ContinuousMap.polyGrowthMonomial (closure I) 1) x = x := by
  have h := (S n).polyCentralMomentFun_one_eq (hS.map_one hn) hx
  rw [hS.polyCentralMomentFun_one hu hn hx] at h; linarith

private lemma choose_mul_sub_eq (r k : ℕ) :
    (r + 1).choose k * (r + 1 - k) = (r + 1) * r.choose k := by
  induction r generalizing k with
  | zero => rcases k with _ | _ | k <;> simp
  | succ r ih =>
    rcases k with _ | k
    · simp
    · rw [Nat.choose_succ_succ (r + 1) k, Nat.succ_sub_succ_eq_sub, Nat.add_mul, ih k]
      rcases le_or_gt k r with hle | hgt
      · rw [show r + 1 - k = (r - k) + 1 by omega, Nat.mul_add, mul_one,
          show r - k = r + 1 - (k + 1) by omega, ih (k + 1), Nat.choose_succ_succ r k]; ring
      · rw [Nat.sub_eq_zero_of_le (by omega : r + 1 ≤ k), mul_zero, add_zero,
          Nat.choose_eq_zero_of_lt hgt, Nat.choose_eq_zero_of_lt (by omega : r + 1 < k + 1)]; simp

/-- `HasDerivWithinAt` form of the shifted-product derivative identity for all `m : ℕ` (including
`m = 0`). -/
theorem IsExpTypeSeq.hasDerivWithinAt_centerShift_pow_mul (hS : IsExpTypeSeq I φ S)
    {n : ℕ} (hn : 1 ≤ n) (m : ℕ) (f : ContinuousMap.polyGrowthSubalgebra (closure I))
    {x : ℝ} (hx : x ∈ I) :
    HasDerivWithinAt
      (fun y ↦ (S n).evalOn (ContinuousMap.polyGrowthCenterShift (closure I) y ^ m * f) y)
      (((n : ℝ) / φ x) *
          (S n).evalOn (ContinuousMap.polyGrowthCenterShift (closure I) x ^ (m + 1) * f) x -
        (m : ℝ) *
          (S n).evalOn
            (ContinuousMap.polyGrowthCenterShift (closure I) x ^ (m - 1) * f) x) I x := by
  cases m with
  | zero =>
    simpa [pow_zero, pow_one, one_mul, zero_mul, sub_zero] using hS.hasDerivWithinAt_evalOn hn f hx
  | succ r =>
    rw [show (fun y ↦ (S n).evalOn
          (ContinuousMap.polyGrowthCenterShift (closure I) y ^ (r + 1) * f) y) =
        fun y ↦ ∑ k ∈ Finset.range (r + 2), (((r + 1).choose k : ℝ) * (-y) ^ (r + 1 - k)) *
          (S n).evalOn (ContinuousMap.polyGrowthMonomial (closure I) k * f) y from
      funext fun y ↦ (S n).evalOn_centerShift_pow_mul_eq_sum f (r + 1) y]
    have hneg_id : HasDerivWithinAt (fun y : ℝ ↦ -y) (-1) I x := (hasDerivWithinAt_id x I).neg
    have hterm : ∀ k ∈ Finset.range (r + 2),
        HasDerivWithinAt
          (fun y ↦ (((r + 1).choose k : ℝ) * (-y) ^ (r + 1 - k)) *
            (S n).evalOn (ContinuousMap.polyGrowthMonomial (closure I) k * f) y)
          ((((r + 1).choose k : ℝ) * (-(r + 1 - k : ℕ) * (-x) ^ (r + 1 - k - 1))) *
              (S n).evalOn (ContinuousMap.polyGrowthMonomial (closure I) k * f) x +
            (((r + 1).choose k : ℝ) * (-x) ^ (r + 1 - k)) *
              (((n : ℝ) / φ x) * (S n).evalOn (ContinuousMap.polyGrowthCenterShift (closure I) x *
                (ContinuousMap.polyGrowthMonomial (closure I) k * f)) x)) I x := fun k _ ↦ by
      have hg : HasDerivWithinAt (fun y : ℝ ↦ ((r + 1).choose k : ℝ) * (-y) ^ (r + 1 - k))
          (((r + 1).choose k : ℝ) * (-(r + 1 - k : ℕ) * (-x) ^ (r + 1 - k - 1))) I x := by
        simpa [mul_comm, mul_left_comm, mul_assoc] using
          (hneg_id.fun_pow (r + 1 - k)).const_mul (((r + 1).choose k : ℝ))
      exact hg.fun_mul (hS.hasDerivWithinAt_evalOn hn _ hx)
    refine (HasDerivWithinAt.fun_sum hterm).congr_deriv ?_
    rw [Finset.sum_add_distrib]
    have hsum1 :
        (∑ k ∈ Finset.range (r + 2),
          (((r + 1).choose k : ℝ) * (-(r + 1 - k : ℕ) * (-x) ^ (r + 1 - k - 1))) *
            (S n).evalOn (ContinuousMap.polyGrowthMonomial (closure I) k * f) x) =
        -((r + 1 : ℕ) : ℝ) *
          (S n).evalOn (ContinuousMap.polyGrowthCenterShift (closure I) x ^ r * f) x := by
      rw [Finset.sum_range_succ, Nat.sub_self, Nat.cast_zero, neg_zero, zero_mul, mul_zero,
        zero_mul, add_zero, (S n).evalOn_centerShift_pow_mul_eq_sum f r x, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkr : k ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hcomb : (((r + 1).choose k : ℝ) * ((r + 1 - k : ℕ) : ℝ)) =
          ((r + 1 : ℕ) : ℝ) * (r.choose k : ℝ) := by exact_mod_cast choose_mul_sub_eq r k
      rw [show r + 1 - k - 1 = r - k by omega]
      linear_combination -((-x) ^ (r - k) *
        (S n).evalOn (ContinuousMap.polyGrowthMonomial (closure I) k * f) x) * hcomb
    have hsum2 :
        (∑ k ∈ Finset.range (r + 2), (((r + 1).choose k : ℝ) * (-x) ^ (r + 1 - k)) *
          (((n : ℝ) / φ x) * (S n).evalOn (ContinuousMap.polyGrowthCenterShift (closure I) x *
            (ContinuousMap.polyGrowthMonomial (closure I) k * f)) x)) =
        ((n : ℝ) / φ x) *
          (S n).evalOn (ContinuousMap.polyGrowthCenterShift (closure I) x ^ (r + 2) * f) x := by
      rw [show ContinuousMap.polyGrowthCenterShift (closure I) x ^ (r + 2) * f =
            ContinuousMap.polyGrowthCenterShift (closure I) x ^ (r + 1) *
              (ContinuousMap.polyGrowthCenterShift (closure I) x * f) by
            rw [← mul_assoc, ← pow_succ],
        (S n).evalOn_centerShift_pow_mul_eq_sum _ (r + 1) x, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [show ContinuousMap.polyGrowthCenterShift (closure I) x *
            (ContinuousMap.polyGrowthMonomial (closure I) k * f) =
          ContinuousMap.polyGrowthMonomial (closure I) k *
            (ContinuousMap.polyGrowthCenterShift (closure I) x * f) by
        rw [← mul_assoc, mul_comm (ContinuousMap.polyGrowthCenterShift (closure I) x), mul_assoc]]
      ring
    rw [hsum1, hsum2, Nat.add_sub_cancel]; push_cast; ring

/-- Shifted-product derivative identity within `I` for operators of exponential type, valid for
every `m : ℕ` (including `m = 0`). -/
theorem IsExpTypeSeq.derivWithin_centerShift_pow_mul (hS : IsExpTypeSeq I φ S)
    (hu : UniqueDiffOn ℝ I) {n : ℕ} (hn : 1 ≤ n) (m : ℕ)
    (f : ContinuousMap.polyGrowthSubalgebra (closure I)) {x : ℝ} (hx : x ∈ I) :
    derivWithin
        (fun y ↦ (S n).evalOn (ContinuousMap.polyGrowthCenterShift (closure I) y ^ m * f) y) I x =
      ((n : ℝ) / φ x) *
          (S n).evalOn (ContinuousMap.polyGrowthCenterShift (closure I) x ^ (m + 1) * f) x -
        (m : ℝ) *
          (S n).evalOn (ContinuousMap.polyGrowthCenterShift (closure I) x ^ (m - 1) * f) x :=
  (hS.hasDerivWithinAt_centerShift_pow_mul hn m f hx).derivWithin (hu x hx)

/-- Central-moment recurrence on `I` for operators of exponential type (`n ≥ 1`), valid for every
`s : ℕ` (including `s = 0`, where `(0 : ℝ) * ... = 0`). -/
theorem IsExpTypeSeq.centralMoment_recurrence (hS : IsExpTypeSeq I φ S) (hu : UniqueDiffOn ℝ I)
    {n : ℕ} (hn : 1 ≤ n) (s : ℕ) {x : ℝ} (hx : x ∈ I) :
    (S n).polyCentralMomentFun (s + 1) x =
      (φ x / (n : ℝ)) *
        ((s : ℝ) * (S n).polyCentralMomentFun (s - 1) x +
          derivWithin ((S n).polyCentralMomentFun s) I x) := by
  have hd := hS.derivWithin_centerShift_pow_mul hu hn s 1 hx
  simp only [mul_one, ← (S n).polyCentralMomentFun_def] at hd
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hφ0 : φ x ≠ 0 := hS.profile_ne_zero hx
  rw [hd]; field_simp; ring

/-- Open-set specialization of `IsExpTypeSeq.centralMoment_recurrence` in terms of `deriv`. -/
theorem IsExpTypeSeq.centralMoment_recurrence_of_isOpen (hS : IsExpTypeSeq I φ S) (hI : IsOpen I)
    {n : ℕ} (hn : 1 ≤ n) (s : ℕ) {x : ℝ} (hx : x ∈ I) :
    (S n).polyCentralMomentFun (s + 1) x =
      (φ x / (n : ℝ)) *
        ((s : ℝ) * (S n).polyCentralMomentFun (s - 1) x +
          deriv ((S n).polyCentralMomentFun s) x) := by
  rw [← derivWithin_of_isOpen hI hx]
  exact hS.centralMoment_recurrence hI.uniqueDiffOn hn s hx

/-- Variance identity for operators of exponential type: `(S n).polyCentralMomentFun 2 x = φ x / n`
for `n ≥ 1` and `x ∈ I`. -/
theorem IsExpTypeSeq.polyCentralMomentFun_two (hS : IsExpTypeSeq I φ S) (hu : UniqueDiffOn ℝ I)
    {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : x ∈ I) :
    (S n).polyCentralMomentFun 2 x = φ x / (n : ℝ) := by
  rw [hS.centralMoment_recurrence hu hn 1 hx, Nat.sub_self, hS.polyCentralMomentFun_zero hn hx]
  have hzero : Set.EqOn ((S n).polyCentralMomentFun 1) (fun _ ↦ (0 : ℝ)) I :=
    fun _ hy ↦ hS.polyCentralMomentFun_one hu hn hy
  rw [((hasDerivWithinAt_const x I (0 : ℝ)).congr hzero (hzero hx)).derivWithin (hu x hx)]; ring

/-- Second raw moment identity `(S n e_2)(x) = x ^ 2 + φ x / n` on `I` for `n ≥ 1`. -/
theorem IsExpTypeSeq.evalOn_monomial_two (hS : IsExpTypeSeq I φ S) (hu : UniqueDiffOn ℝ I)
    {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : x ∈ I) :
    (S n).evalOn (ContinuousMap.polyGrowthMonomial (closure I) 2) x = x ^ 2 + φ x / (n : ℝ) := by
  have hm := (S n).polyCentralMomentFun_eq_sum 2 x
  rw [hS.polyCentralMomentFun_two hu hn hx] at hm
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add] at hm
  have h0 : (S n).evalOn (ContinuousMap.polyGrowthMonomial (closure I) 0) x = 1 := by
    rw [ContinuousMap.polyGrowthMonomial_zero]
    simpa using (S n).evalOn_algebraMap_of_map_one (c := 1) (hS.map_one hn) hx
  rw [h0, hS.evalOn_monomial_one hu hn hx] at hm; norm_num at hm; linarith

/-- Strict positivity of the variance profile `φ` on `I`: since `(S 1).polyCentralMomentFun 2 ≥ 0`
and `φ` is nonvanishing on `I`, `0 < φ x` holds at every `x ∈ I`. -/
theorem IsExpTypeSeq.profile_pos (hS : IsExpTypeSeq I φ S) (hu : UniqueDiffOn ℝ I)
    {x : ℝ} (hx : x ∈ I) : 0 < φ x := by
  have hnn : 0 ≤ (S 1).polyCentralMomentFun 2 x := (S 1).polyCentralMomentFun_even_nonneg even_two x
  rw [hS.polyCentralMomentFun_two hu le_rfl hx, Nat.cast_one, div_one] at hnn
  exact lt_of_le_of_ne hnn (hS.profile_ne_zero hx).symm

private lemma contDiffOn_iteratedDerivWithin_infty (hφ : ContDiffOn ℝ ∞ φ I)
    (hu : UniqueDiffOn ℝ I) (k : ℕ) : ContDiffOn ℝ ∞ (iteratedDerivWithin k φ I) I := by
  induction k with
  | zero => simpa using hφ
  | succ k ih => rw [iteratedDerivWithin_succ]; exact ih.derivWithin hu (by simp)

private lemma hasDerivWithinAt_iteratedDerivWithin_of_infty (hφ : ContDiffOn ℝ ∞ φ I)
    (hu : UniqueDiffOn ℝ I) (k : ℕ) {x : ℝ} (hx : x ∈ I) :
    HasDerivWithinAt (iteratedDerivWithin k φ I) (iteratedDerivWithin (k + 1) φ I x) I x := by
  rw [iteratedDerivWithin_succ]
  exact ((contDiffOn_iteratedDerivWithin_infty hφ hu k).differentiableOn
    (by simp) x hx).hasDerivWithinAt

private lemma hasDerivWithinAt_profile (hφ : ContDiffOn ℝ ∞ φ I) (hu : UniqueDiffOn ℝ I)
    {x : ℝ} (hx : x ∈ I) :
    HasDerivWithinAt φ (derivWithin φ I x) I x ∧
      HasDerivWithinAt (derivWithin φ I) (iteratedDerivWithin 2 φ I x) I x :=
  ⟨by simpa using hasDerivWithinAt_iteratedDerivWithin_of_infty hφ hu 0 hx,
   by simpa using hasDerivWithinAt_iteratedDerivWithin_of_infty hφ hu 1 hx⟩

/-- Third central moment on `I` (`n ≥ 1`): `μ_{n, 3}(x) = φ(x) φ'(x) n⁻²`. -/
theorem IsExpTypeSeq.polyCentralMomentFun_three (hS : IsExpTypeSeq I φ S) (hu : UniqueDiffOn ℝ I)
    {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : x ∈ I) :
    (S n).polyCentralMomentFun 3 x = φ x * derivWithin φ I x * ((n : ℝ) ^ 2)⁻¹ := by
  obtain ⟨hd0, _⟩ := hasDerivWithinAt_profile hS.contDiffOn_profile hu hx
  have heq : Set.EqOn ((S n).polyCentralMomentFun 2) (fun y ↦ φ y / (n : ℝ)) I :=
    fun _ hy ↦ hS.polyCentralMomentFun_two hu hn hy
  have hd2 := ((hd0.div_const (n : ℝ)).congr heq (heq hx)).derivWithin (hu x hx)
  rw [hS.centralMoment_recurrence hu hn 2 hx, show 2 - 1 = 1 from rfl,
    hS.polyCentralMomentFun_one hu hn hx, hd2]
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp; ring

/-- Fourth central moment on `I` (`n ≥ 1`):
`μ_{n, 4}(x) = 3 φ(x)² n⁻² + (φ(x) φ'(x)² + φ(x)² φ''(x)) n⁻³`. -/
theorem IsExpTypeSeq.polyCentralMomentFun_four (hS : IsExpTypeSeq I φ S) (hu : UniqueDiffOn ℝ I)
    {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : x ∈ I) :
    (S n).polyCentralMomentFun 4 x =
      3 * φ x ^ 2 * ((n : ℝ) ^ 2)⁻¹ +
        (φ x * derivWithin φ I x ^ 2 + φ x ^ 2 * iteratedDerivWithin 2 φ I x) *
          ((n : ℝ) ^ 3)⁻¹ := by
  obtain ⟨hd0, hd1⟩ := hasDerivWithinAt_profile hS.contDiffOn_profile hu hx
  have heq : Set.EqOn ((S n).polyCentralMomentFun 3)
      (fun y ↦ (φ y * derivWithin φ I y) * ((n : ℝ) ^ 2)⁻¹) I :=
    fun _ hy ↦ hS.polyCentralMomentFun_three hu hn hy
  have hd3 :=
    (((hd0.fun_mul hd1).mul_const (((n : ℝ) ^ 2)⁻¹)).congr heq (heq hx)).derivWithin (hu x hx)
  rw [hS.centralMoment_recurrence hu hn 3 hx, show 3 - 1 = 2 from rfl,
    hS.polyCentralMomentFun_two hu hn hx, hd3]
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp; ring

/-- Fifth central moment on `I` (`n ≥ 1`):
`μ_{n, 5}(x) = 10 φ(x)² φ'(x) n⁻³ + (φ(x) φ'(x)³ + 4 φ(x)² φ'(x) φ''(x) + φ(x)³ φ'''(x)) n⁻⁴`. -/
theorem IsExpTypeSeq.polyCentralMomentFun_five (hS : IsExpTypeSeq I φ S) (hu : UniqueDiffOn ℝ I)
    {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : x ∈ I) :
    (S n).polyCentralMomentFun 5 x =
      10 * φ x ^ 2 * derivWithin φ I x * ((n : ℝ) ^ 3)⁻¹ +
        (φ x * derivWithin φ I x ^ 3 +
          4 * φ x ^ 2 * derivWithin φ I x * iteratedDerivWithin 2 φ I x +
          φ x ^ 3 * iteratedDerivWithin 3 φ I x) * ((n : ℝ) ^ 4)⁻¹ := by
  obtain ⟨hd0, hd1⟩ := hasDerivWithinAt_profile hS.contDiffOn_profile hu hx
  have hd2 := hasDerivWithinAt_iteratedDerivWithin_of_infty hS.contDiffOn_profile hu 2 hx
  have heq : Set.EqOn ((S n).polyCentralMomentFun 4)
      (fun y ↦ (3 * φ y ^ 2) * ((n : ℝ) ^ 2)⁻¹ +
        (φ y * derivWithin φ I y ^ 2 + φ y ^ 2 * iteratedDerivWithin 2 φ I y) *
          ((n : ℝ) ^ 3)⁻¹) I := fun _ hy ↦ by
    simpa [mul_assoc] using hS.polyCentralMomentFun_four hu hn hy
  have hterm := (((hd0.fun_pow 2).const_mul 3).mul_const (((n : ℝ) ^ 2)⁻¹)).fun_add
    (((hd0.fun_mul (hd1.fun_pow 2)).fun_add ((hd0.fun_pow 2).fun_mul hd2)).mul_const
      (((n : ℝ) ^ 3)⁻¹))
  have hd4 := (hterm.congr heq (heq hx)).derivWithin (hu x hx)
  rw [hS.centralMoment_recurrence hu hn 4 hx, show 4 - 1 = 3 from rfl,
    hS.polyCentralMomentFun_three hu hn hx, hd4]
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp; ring

/-- Sixth central moment on `I` (`n ≥ 1`), including the `n⁻³`, `n⁻⁴`, and `n⁻⁵` terms in terms of
`φ` and its derivatives through order `4`. -/
theorem IsExpTypeSeq.polyCentralMomentFun_six (hS : IsExpTypeSeq I φ S) (hu : UniqueDiffOn ℝ I)
    {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : x ∈ I) :
    (S n).polyCentralMomentFun 6 x =
      15 * φ x ^ 3 * ((n : ℝ) ^ 3)⁻¹ +
        (25 * φ x ^ 2 * derivWithin φ I x ^ 2 +
          15 * φ x ^ 3 * iteratedDerivWithin 2 φ I x) * ((n : ℝ) ^ 4)⁻¹ +
        (φ x * derivWithin φ I x ^ 4 +
          11 * φ x ^ 2 * derivWithin φ I x ^ 2 * iteratedDerivWithin 2 φ I x +
          4 * φ x ^ 3 * iteratedDerivWithin 2 φ I x ^ 2 +
          7 * φ x ^ 3 * derivWithin φ I x * iteratedDerivWithin 3 φ I x +
          φ x ^ 4 * iteratedDerivWithin 4 φ I x) * ((n : ℝ) ^ 5)⁻¹ := by
  obtain ⟨hd0, hd1⟩ := hasDerivWithinAt_profile hS.contDiffOn_profile hu hx
  have hd2 := hasDerivWithinAt_iteratedDerivWithin_of_infty hS.contDiffOn_profile hu 2 hx
  have hd3 := hasDerivWithinAt_iteratedDerivWithin_of_infty hS.contDiffOn_profile hu 3 hx
  have heq : Set.EqOn ((S n).polyCentralMomentFun 5)
      (fun y ↦ ((10 * φ y ^ 2) * derivWithin φ I y) * ((n : ℝ) ^ 3)⁻¹ +
        ((φ y * derivWithin φ I y ^ 3 +
            ((4 * φ y ^ 2) * derivWithin φ I y) * iteratedDerivWithin 2 φ I y) +
          φ y ^ 3 * iteratedDerivWithin 3 φ I y) * ((n : ℝ) ^ 4)⁻¹) I := fun _ hy ↦ by
    simpa [mul_assoc, add_assoc] using hS.polyCentralMomentFun_five hu hn hy
  have htermA := (((hd0.fun_pow 2).const_mul 10).fun_mul hd1).mul_const (((n : ℝ) ^ 3)⁻¹)
  have htermB := (((hd0.fun_mul (hd1.fun_pow 3)).fun_add
    ((((hd0.fun_pow 2).const_mul 4).fun_mul hd1).fun_mul hd2)).fun_add
      ((hd0.fun_pow 3).fun_mul hd3)).mul_const (((n : ℝ) ^ 4)⁻¹)
  have hd5 := ((htermA.fun_add htermB).congr heq (heq hx)).derivWithin (hu x hx)
  rw [hS.centralMoment_recurrence hu hn 5 hx, show 5 - 1 = 4 from rfl,
    hS.polyCentralMomentFun_four hu hn hx, hd5]
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp; ring

end MomentsTheory

/-! ### 3. Reciprocal-Power Representation, Leading Coefficients, and Polynomial Profiles -/

/-- Canonical smooth coefficient functions `g_{s, j}` in the reciprocal-power expansion
`(S n).polyCentralMomentFun s x = ∑ j ∈ Finset.Icc ((s + 1) / 2) s, g_{s, j}(x) * (n ^ j)⁻¹`
for operators of exponential type on `I` with variance profile `φ`. -/
noncomputable def expTypeMomentCoeff (I : Set ℝ) (φ : ℝ → ℝ) : ℕ → ℕ → ℝ → ℝ
  | 0, 0 => fun _ ↦ 1
  | 0, _ + 1 => fun _ ↦ 0
  | 1, _ => fun _ ↦ 0
  | _ + 2, 0 => fun _ ↦ 0
  | s + 2, j + 1 => fun x ↦
      φ x * (((s + 1 : ℕ) : ℝ) * expTypeMomentCoeff I φ s j x +
        derivWithin (expTypeMomentCoeff I φ (s + 1) j) I x)

/-- Explicit case-by-case unfolding of `PositiveLinearMap.expTypeMomentCoeff`. -/
theorem expTypeMomentCoeff_def (I : Set ℝ) (φ : ℝ → ℝ) (s j : ℕ) (x : ℝ) :
    expTypeMomentCoeff I φ s j x =
      match s, j with
      | 0, 0 => 1
      | 0, _ + 1 => 0
      | 1, _ => 0
      | _ + 2, 0 => 0
      | s + 2, j + 1 =>
          φ x * (((s + 1 : ℕ) : ℝ) * expTypeMomentCoeff I φ s j x +
            derivWithin (expTypeMomentCoeff I φ (s + 1) j) I x) := by
  rcases s with _ | _ | s <;> rcases j with _ | j <;> rfl

@[simp, grind =] theorem expTypeMomentCoeff_zero_zero (I : Set ℝ) (φ : ℝ → ℝ) (x : ℝ) :
    expTypeMomentCoeff I φ 0 0 x = 1 := rfl

@[simp, grind =] theorem expTypeMomentCoeff_zero_succ (I : Set ℝ) (φ : ℝ → ℝ) (j : ℕ) (x : ℝ) :
    expTypeMomentCoeff I φ 0 (j + 1) x = 0 := rfl

@[simp, grind =] theorem expTypeMomentCoeff_one (I : Set ℝ) (φ : ℝ → ℝ) (j : ℕ) (x : ℝ) :
    expTypeMomentCoeff I φ 1 j x = 0 := rfl

@[simp, grind =] theorem expTypeMomentCoeff_succ_succ_zero (I : Set ℝ) (φ : ℝ → ℝ) (s : ℕ) (x : ℝ) :
    expTypeMomentCoeff I φ (s + 2) 0 x = 0 := rfl

/-- Recursive step for `PositiveLinearMap.expTypeMomentCoeff` at `(s + 2, j + 1)`. -/
theorem expTypeMomentCoeff_succ_succ_succ (I : Set ℝ) (φ : ℝ → ℝ) (s j : ℕ) (x : ℝ) :
    expTypeMomentCoeff I φ (s + 2) (j + 1) x =
      φ x * (((s + 1 : ℕ) : ℝ) * expTypeMomentCoeff I φ s j x +
        derivWithin (expTypeMomentCoeff I φ (s + 1) j) I x) := rfl

@[simp, grind =] theorem expTypeMomentCoeff_two_one (I : Set ℝ) (φ : ℝ → ℝ) (x : ℝ) :
    expTypeMomentCoeff I φ 2 1 x = φ x := by
  rw [expTypeMomentCoeff_succ_succ_succ, expTypeMomentCoeff_zero_zero,
    show expTypeMomentCoeff I φ 1 0 = fun _ ↦ (0 : ℝ) from rfl]; simp

private lemma expTypeMomentCoeff_eq_zero_aux (I : Set ℝ) (φ : ℝ → ℝ) {s j : ℕ}
    (hj : j < (s + 1) / 2 ∨ s < j ∨ (1 ≤ s ∧ j = s)) (x : ℝ) :
    expTypeMomentCoeff I φ s j x = 0 := by
  induction s using Nat.strong_induction_on generalizing j x with
  | ind s ih =>
    match s, j with
    | 0, 0 => omega
    | 0, _ + 1 | 1, _ | _ + 2, 0 => simp
    | s + 2, j + 1 =>
      have hfun : expTypeMomentCoeff I φ (s + 1) j = fun _ ↦ 0 :=
        funext fun y ↦ ih (s + 1) (by omega) (by omega) y
      rw [expTypeMomentCoeff_succ_succ_succ, ih s (by omega) (by omega) x, hfun]; simp

/-- `expTypeMomentCoeff I φ s j` vanishes identically whenever `j < (s + 1) / 2`. -/
theorem expTypeMomentCoeff_eq_zero_of_lt (I : Set ℝ) (φ : ℝ → ℝ) {s j : ℕ}
    (hj : j < (s + 1) / 2) (x : ℝ) : expTypeMomentCoeff I φ s j x = 0 :=
  expTypeMomentCoeff_eq_zero_aux I φ (Or.inl hj) x

/-- `expTypeMomentCoeff I φ s j` vanishes identically whenever `s < j`. -/
theorem expTypeMomentCoeff_eq_zero_of_gt (I : Set ℝ) (φ : ℝ → ℝ) {s j : ℕ}
    (hj : s < j) (x : ℝ) : expTypeMomentCoeff I φ s j x = 0 :=
  expTypeMomentCoeff_eq_zero_aux I φ (Or.inr (Or.inl hj)) x

/-- Diagonal vanishing `g_{s, s} = 0` for all `s ≥ 1`. -/
theorem expTypeMomentCoeff_self_eq_zero (I : Set ℝ) (φ : ℝ → ℝ) {s : ℕ}
    (hs : 1 ≤ s) (x : ℝ) : expTypeMomentCoeff I φ s s x = 0 :=
  expTypeMomentCoeff_eq_zero_aux I φ (Or.inr (Or.inr ⟨hs, rfl⟩)) x

/-- Every coefficient function `expTypeMomentCoeff I φ s j` is `C^∞` on `I` when `φ` is `C^∞` on
`I` and `UniqueDiffOn ℝ I` holds. -/
theorem contDiffOn_expTypeMomentCoeff {I : Set ℝ} {φ : ℝ → ℝ}
    (hφ : ContDiffOn ℝ ∞ φ I) (hu : UniqueDiffOn ℝ I) (s j : ℕ) :
    ContDiffOn ℝ ∞ (expTypeMomentCoeff I φ s j) I := by
  induction s using Nat.strong_induction_on generalizing j with
  | ind s ih =>
    match s, j with
    | 0, 0 | 0, _ + 1 | 1, _ | _ + 2, 0 => exact contDiffOn_const
    | s + 2, j + 1 =>
      change ContDiffOn ℝ ∞ (fun x ↦ φ x * (((s + 1 : ℕ) : ℝ) * expTypeMomentCoeff I φ s j x +
        derivWithin (expTypeMomentCoeff I φ (s + 1) j) I x)) I
      exact hφ.mul ((contDiffOn_const.mul (ih s (by omega) j)).add
        ((ih (s + 1) (by omega) j).derivWithin hu (by simp)))

section ReciprocalPowerExpansion

variable {I : Set ℝ} {φ : ℝ → ℝ}
  {S : ℕ → ContinuousMap.polyGrowthSubalgebra (closure I) →ₚ[ℝ] C(I, ℝ)}

/-- Finite reciprocal-power representation of central moments for operators of exponential type:
`(S n).polyCentralMomentFun s x = ∑ j ∈ Finset.Icc ((s + 1) / 2) s, g_{s, j}(x) * (n ^ j)⁻¹`. -/
theorem IsExpTypeSeq.polyCentralMomentFun_eq_sum_coeff (hS : IsExpTypeSeq I φ S)
    (hu : UniqueDiffOn ℝ I) {n : ℕ} (hn : 1 ≤ n) (s : ℕ) {x : ℝ} (hx : x ∈ I) :
    (S n).polyCentralMomentFun s x =
      ∑ j ∈ Finset.Icc ((s + 1) / 2) s, expTypeMomentCoeff I φ s j x * ((n : ℝ) ^ j)⁻¹ := by
  have hrange : ∀ m : ℕ, ∀ y ∈ I, (S n).polyCentralMomentFun m y =
      ∑ j ∈ Finset.range (m + 1), expTypeMomentCoeff I φ m j y * ((n : ℝ) ^ j)⁻¹ := fun m ↦ by
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro y hy
      match m with
      | 0 => simp [hS.polyCentralMomentFun_zero hn hy]
      | 1 => simp [hS.polyCentralMomentFun_one hu hn hy]
      | r + 2 =>
        rw [hS.centralMoment_recurrence hu hn (r + 1) hy, Nat.add_sub_cancel]
        have hs0 : (S n).polyCentralMomentFun r y =
            ∑ j ∈ Finset.range (r + 2), expTypeMomentCoeff I φ r j y * ((n : ℝ) ^ j)⁻¹ := by
          rw [ih r (by omega) y hy]; symm
          rw [Finset.sum_range_succ, expTypeMomentCoeff_eq_zero_of_gt I φ (Nat.lt_succ_self r) y,
            zero_mul, add_zero]
        have heq1 : Set.EqOn ((S n).polyCentralMomentFun (r + 1))
            (fun z ↦ ∑ j ∈ Finset.range (r + 2),
              expTypeMomentCoeff I φ (r + 1) j z * ((n : ℝ) ^ j)⁻¹) I :=
          fun z hz ↦ ih (r + 1) (by omega) z hz
        have hsum : HasDerivWithinAt
            (fun z ↦ ∑ j ∈ Finset.range (r + 2),
              expTypeMomentCoeff I φ (r + 1) j z * ((n : ℝ) ^ j)⁻¹)
            (∑ j ∈ Finset.range (r + 2),
              derivWithin (expTypeMomentCoeff I φ (r + 1) j) I y * ((n : ℝ) ^ j)⁻¹) I y :=
          HasDerivWithinAt.fun_sum fun j _ ↦
            (((contDiffOn_expTypeMomentCoeff hS.contDiffOn_profile hu (r + 1) j).differentiableOn
              (by simp) y hy).hasDerivWithinAt).mul_const _
        rw [hs0, (hsum.congr heq1 (heq1 hy)).derivWithin (hu y hy)]
        conv_rhs =>
          rw [Finset.sum_range_succ', expTypeMomentCoeff_succ_succ_zero, zero_mul, add_zero]
        rw [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [expTypeMomentCoeff_succ_succ_succ, pow_succ, mul_inv, div_eq_mul_inv]; ring
  rw [hrange s x hx]; symm
  refine Finset.sum_subset (fun j hj ↦ Finset.mem_range.mpr (by linarith [Finset.mem_Icc.mp hj]))
    fun j hj hnot ↦ ?_
  have hlt : j < (s + 1) / 2 := by
    have hjs : j ≤ s := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    by_contra hge; exact hnot (Finset.mem_Icc.mpr ⟨by omega, hjs⟩)
  rw [expTypeMomentCoeff_eq_zero_of_lt I φ hlt x, zero_mul]

/-- Uniqueness of the reciprocal-power coefficients: if `(S n).polyCentralMomentFun s x` equals
`∑ j ∈ Finset.Icc ((s + 1) / 2) s, c j * (n ^ j)⁻¹` for every `n ≥ 1`, then `c j` agrees with
`expTypeMomentCoeff I φ s j x` for every `j ∈ Finset.Icc ((s + 1) / 2) s`. -/
theorem eq_expTypeMomentCoeff_of_forall_sum_eq (hS : IsExpTypeSeq I φ S) (hu : UniqueDiffOn ℝ I)
    {s : ℕ} {x : ℝ} (hx : x ∈ I) {c : ℕ → ℝ}
    (hc : ∀ ⦃n : ℕ⦄, 1 ≤ n →
      (S n).polyCentralMomentFun s x =
        ∑ j ∈ Finset.Icc ((s + 1) / 2) s, c j * ((n : ℝ) ^ j)⁻¹) :
    ∀ j ∈ Finset.Icc ((s + 1) / 2) s, c j = expTypeMomentCoeff I φ s j x := by
  let A := Finset.Icc ((s + 1) / 2) s
  let P : ℝ[X] := ∑ j ∈ A, Polynomial.monomial j (c j - expTypeMomentCoeff I φ s j x)
  have hroot : ∀ k : ℕ, P.IsRoot (((k + 1 : ℕ) : ℝ)⁻¹) := fun k ↦ by
    change (Polynomial.evalRingHom (((k + 1 : ℕ) : ℝ)⁻¹)) P = 0
    rw [map_sum]
    have h1 := (hc (Nat.succ_pos k)).symm.trans
      (hS.polyCentralMomentFun_eq_sum_coeff hu (Nat.succ_pos k) s hx)
    have h2 : (∑ j ∈ A, (Polynomial.evalRingHom (((k + 1 : ℕ) : ℝ)⁻¹))
          (Polynomial.monomial j (c j - expTypeMomentCoeff I φ s j x))) =
        (∑ j ∈ A, c j * (((k + 1 : ℕ) : ℝ) ^ j)⁻¹) -
          ∑ j ∈ A, expTypeMomentCoeff I φ s j x * (((k + 1 : ℕ) : ℝ) ^ j)⁻¹ := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [Polynomial.coe_evalRingHom, Polynomial.eval_monomial, inv_pow, sub_mul]
    rw [h2, h1, sub_self]
  have hinj : Function.Injective (fun k : ℕ ↦ (((k + 1 : ℕ) : ℝ)⁻¹)) := fun a b hab ↦
    Nat.succ.inj (Nat.cast_inj.mp (inv_inj.mp hab))
  have hP0 : P = 0 := Polynomial.eq_zero_of_infinite_isRoot P
    ((Set.infinite_range_of_injective hinj).mono (by rintro _ ⟨k, rfl⟩; exact hroot k))
  intro j hj
  have hcoeff := congr_arg (Polynomial.lcoeff ℝ j) hP0
  simp only [P, A, map_sum, map_zero, Polynomial.lcoeff_apply, Polynomial.coeff_monomial,
    Finsupp.single_apply, Finset.sum_ite_eq, hj, ↓reduceIte] at hcoeff
  exact sub_eq_zero.mp hcoeff

private lemma iteratedDerivWithin_finset_sum_contDiffOn {ι : Type*} (k : ℕ) (A : Finset ι)
    (g : ι → ℝ → ℝ) (hu : UniqueDiffOn ℝ I) {x : ℝ} (hx : x ∈ I)
    (hg : ∀ i ∈ A, ContDiffOn ℝ ∞ (g i) I) :
    iteratedDerivWithin k (fun y ↦ ∑ i ∈ A, g i y) I x =
      ∑ i ∈ A, iteratedDerivWithin k (g i) I x := by
  classical
  induction A using Finset.induction_on with
  | empty => simp
  | insert a B ha ih =>
    rw [Finset.forall_mem_insert] at hg
    simp only [Finset.sum_insert ha]
    have hB : ContDiffOn ℝ ∞ (fun y ↦ ∑ i ∈ B, g i y) I := ContDiffOn.sum fun i hi ↦ hg.2 i hi
    rw [iteratedDerivWithin_fun_add hx hu ((hg.1 x hx).of_le (by simp))
      ((hB x hx).of_le (by simp)), ih hg.2]

/-- Exact reciprocal-power expansion for the `k`-th iterated derivative within `I` of the `s`-th
central moment (`n ≥ 1`). -/
theorem IsExpTypeSeq.iteratedDerivWithin_polyCentralMomentFun_eq_sum_coeff
    (hS : IsExpTypeSeq I φ S) (hu : UniqueDiffOn ℝ I) {n : ℕ} (hn : 1 ≤ n) (s k : ℕ)
    {x : ℝ} (hx : x ∈ I) :
    iteratedDerivWithin k ((S n).polyCentralMomentFun s) I x =
      ∑ j ∈ Finset.Icc ((s + 1) / 2) s,
        iteratedDerivWithin k (expTypeMomentCoeff I φ s j) I x * ((n : ℝ) ^ j)⁻¹ := by
  have heq : Set.EqOn ((S n).polyCentralMomentFun s)
      (fun y ↦ ∑ j ∈ Finset.Icc ((s + 1) / 2) s,
        expTypeMomentCoeff I φ s j y * ((n : ℝ) ^ j)⁻¹) I :=
    fun _ hy ↦ hS.polyCentralMomentFun_eq_sum_coeff hu hn s hy
  rw [iteratedDerivWithin_congr heq hx,
    iteratedDerivWithin_finset_sum_contDiffOn k _ _ hu hx fun j _ ↦
      (contDiffOn_expTypeMomentCoeff hS.contDiffOn_profile hu s j).mul contDiffOn_const]
  exact Finset.sum_congr rfl fun j _ ↦
    iteratedDerivWithin_mul_const_field (expTypeMomentCoeff I φ s j) _

/-- Asymptotic decay `O(n ^ (-⌊(s + 1) / 2⌋))` as `n → ∞` for every `k`-th iterated derivative
within `I` of the `s`-th central moment of an operator sequence of exponential type. -/
theorem IsExpTypeSeq.iteratedDerivWithin_polyCentralMomentFun_isBigO
    (hS : IsExpTypeSeq I φ S) (hu : UniqueDiffOn ℝ I) {x : ℝ} (hx : x ∈ I) (s k : ℕ) :
    (fun n : ℕ ↦ iteratedDerivWithin k ((S n).polyCentralMomentFun s) I x)
      =O[atTop] fun n : ℕ ↦ ((n : ℝ) ^ ((s + 1) / 2))⁻¹ := by
  refine Asymptotics.IsBigO.of_bound
    (∑ j ∈ Finset.Icc ((s + 1) / 2) s, |iteratedDerivWithin k (expTypeMomentCoeff I φ s j) I x|) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [hS.iteratedDerivWithin_polyCentralMomentFun_eq_sum_coeff hu hn s k hx]
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  have hpos_a : 0 < (n : ℝ) ^ ((s + 1) / 2) := by positivity
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos_a), Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j hj ↦ ?_)
  rw [abs_mul, abs_of_pos (inv_pos.mpr (by positivity : 0 < (n : ℝ) ^ j))]
  exact mul_le_mul_of_nonneg_left
    (inv_anti₀ hpos_a (pow_le_pow_right₀ hn1 (Finset.mem_Icc.mp hj).1)) (abs_nonneg _)

/-- Asymptotic decay `(S n).polyCentralMomentFun s x = O(n ^ (-⌊(s + 1) / 2⌋))` as `n → ∞`. -/
theorem IsExpTypeSeq.polyCentralMomentFun_isBigO (hS : IsExpTypeSeq I φ S)
    (hu : UniqueDiffOn ℝ I) {x : ℝ} (hx : x ∈ I) (s : ℕ) :
    (fun n : ℕ ↦ (S n).polyCentralMomentFun s x)
      =O[atTop] fun n : ℕ ↦ ((n : ℝ) ^ ((s + 1) / 2))⁻¹ := by
  simpa using hS.iteratedDerivWithin_polyCentralMomentFun_isBigO hu hx s 0

/-- Open-set specialization of `IsExpTypeSeq.iteratedDerivWithin_polyCentralMomentFun_isBigO` in
terms of whole-line `iteratedDeriv`. -/
theorem IsExpTypeSeq.iteratedDeriv_polyCentralMomentFun_isBigO
    (hS : IsExpTypeSeq I φ S) (hI : IsOpen I) {x : ℝ} (hx : x ∈ I) (s k : ℕ) :
    (fun n : ℕ ↦ iteratedDeriv k ((S n).polyCentralMomentFun s) x)
      =O[atTop] fun n : ℕ ↦ ((n : ℝ) ^ ((s + 1) / 2))⁻¹ := by
  simpa only [iteratedDerivWithin_of_isOpen hI hx] using
    hS.iteratedDerivWithin_polyCentralMomentFun_isBigO hI.uniqueDiffOn hx s k

end ReciprocalPowerExpansion

/-- Closed-form leading coefficient for even moment orders:
`g_{2m, m}(x) = ((2m)! / (2^m m!)) * φ(x)^m`. -/
theorem expTypeMomentCoeff_two_mul_self (I : Set ℝ) (φ : ℝ → ℝ) (m : ℕ) (x : ℝ) :
    expTypeMomentCoeff I φ (2 * m) m x =
      ((2 * m).factorial : ℝ) / (2 ^ m * (m.factorial : ℝ)) * φ x ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hfun : expTypeMomentCoeff I φ (2 * m + 1) m = fun _ ↦ 0 :=
      funext fun y ↦ expTypeMomentCoeff_eq_zero_of_lt I φ (by omega) y
    rw [show 2 * (m + 1) = (2 * m) + 2 by omega, expTypeMomentCoeff_succ_succ_succ, ih, hfun,
      show derivWithin (fun _ : ℝ ↦ (0 : ℝ)) I x = 0 by simp, add_zero,
      show 2 * m + 2 = (2 * m + 1) + 1 by omega,
      Nat.factorial_succ (2 * m + 1), Nat.factorial_succ (2 * m), Nat.factorial_succ m,
      pow_succ 2 m, pow_succ (φ x) m]
    have h2 : (2 : ℝ) ^ m ≠ 0 := by positivity
    have hmf : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    have hm1 : ((m : ℝ) + 1) ≠ 0 := by positivity
    push_cast; field_simp; ring

/-- Closed-form leading coefficient for odd moment orders:
`g_{2m + 1, m + 1}(x) = (m * (2m + 1)! / (3 * 2^m * m!)) * φ(x)^m * φ'(x)` for `x ∈ I`. -/
theorem expTypeMomentCoeff_two_mul_add_one {I : Set ℝ} {φ : ℝ → ℝ}
    (hφ : ContDiffOn ℝ ∞ φ I) (hu : UniqueDiffOn ℝ I) (m : ℕ) {x : ℝ} (hx : x ∈ I) :
    expTypeMomentCoeff I φ (2 * m + 1) (m + 1) x =
      ((m : ℝ) * ((2 * m + 1).factorial : ℝ)) / (3 * 2 ^ m * (m.factorial : ℝ)) *
        φ x ^ m * derivWithin φ I x := by
  induction m with
  | zero => simp
  | succ m ih =>
    let C : ℝ := ((2 * (m + 1)).factorial : ℝ) / (2 ^ (m + 1) * ((m + 1).factorial : ℝ))
    have heven : expTypeMomentCoeff I φ (2 * m + 2) (m + 1) = fun y ↦ C * φ y ^ (m + 1) :=
      funext fun y ↦ expTypeMomentCoeff_two_mul_self I φ (m + 1) y
    have hdφ : HasDerivWithinAt φ (derivWithin φ I x) I x :=
      (hφ.differentiableOn (by simp) x hx).hasDerivWithinAt
    have hp : HasDerivWithinAt (fun y ↦ C * φ y ^ (m + 1))
        (C * (((m + 1 : ℕ) : ℝ) * φ x ^ m * derivWithin φ I x)) I x := by
      simpa [Nat.add_sub_cancel, mul_assoc, mul_left_comm, mul_comm] using
        (hdφ.fun_pow (m + 1)).const_mul C
    rw [show 2 * (m + 1) + 1 = (2 * m + 1) + 2 by omega, expTypeMomentCoeff_succ_succ_succ,
      ih, show (2 * m + 1) + 1 = 2 * m + 2 by omega, heven, hp.derivWithin (hu x hx)]
    dsimp only [C]
    rw [show 2 * m + 1 + 2 = (2 * m + 2) + 1 by omega,
      show 2 * (m + 1) = (2 * m + 1) + 1 by omega, Nat.factorial_succ (2 * m + 2),
      show 2 * m + 2 = (2 * m + 1) + 1 by omega, Nat.factorial_succ (2 * m + 1),
      Nat.factorial_succ m, pow_succ 2 m, pow_succ (φ x) m]
    have h2 : (2 : ℝ) ^ m ≠ 0 := by positivity
    have hmf : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    have hm1 : ((m : ℝ) + 1) ≠ 0 := by positivity
    push_cast; field_simp; ring

/-- Polynomial degree bound for quadratic profiles: if `φ` agrees on `I` with a polynomial of
degree at most `2`, then every `expTypeMomentCoeff I φ s j` agrees on `I` with a polynomial of
degree at most `s`. -/
theorem exists_polynomial_natDegree_le_expTypeMomentCoeff {I : Set ℝ} {φ : ℝ → ℝ}
    (hu : UniqueDiffOn ℝ I)
    (hφ : ∃ p : ℝ[X], p.natDegree ≤ 2 ∧ Set.EqOn φ (fun x ↦ p.eval x) I) (s j : ℕ) :
    ∃ q : ℝ[X], q.natDegree ≤ s ∧ Set.EqOn (expTypeMomentCoeff I φ s j) (fun x ↦ q.eval x) I := by
  obtain ⟨p, hp_deg, hp_eq⟩ := hφ
  induction s using Nat.strong_induction_on generalizing j with
  | ind s ih =>
    match s, j with
    | 0, 0 => exact ⟨1, by simp, fun _ _ ↦ by simp⟩
    | 0, _ + 1 | 1, _ | _ + 2, 0 => exact ⟨0, by simp, fun _ _ ↦ by simp⟩
    | s + 2, j + 1 =>
      obtain ⟨q₀, hq₀_deg, hq₀_eq⟩ := ih s (by omega) j
      obtain ⟨q₁, hq₁_deg, hq₁_eq⟩ := ih (s + 1) (by omega) j
      let r : ℝ[X] := Polynomial.C ((s + 1 : ℕ) : ℝ) * q₀ + Polynomial.derivative q₁
      have hr_deg : r.natDegree ≤ s := by
        refine Polynomial.natDegree_add_le_of_degree_le
          ((Polynomial.natDegree_C_mul_le _ _).trans hq₀_deg) ?_
        have hderiv := Polynomial.natDegree_derivative_le q₁; omega
      refine ⟨p * r, (Polynomial.natDegree_mul_le_of_le hp_deg hr_deg).trans (by omega),
        fun x hx ↦ ?_⟩
      have hdq₁ :=
        (((q₁.hasDerivAt x).hasDerivWithinAt).congr hq₁_eq (hq₁_eq hx)).derivWithin (hu x hx)
      rw [expTypeMomentCoeff_succ_succ_succ, hp_eq hx, hq₀_eq hx, hdq₁]; simp [r]

/-- When `φ` agrees on `I` with a polynomial of degree at most `2`, every central moment
`(S n).polyCentralMomentFun s` (`n ≥ 1`) agrees on `I` with a polynomial of degree at most `s`. -/
theorem IsExpTypeSeq.exists_polynomial_natDegree_le_polyCentralMomentFun
    {I : Set ℝ} {φ : ℝ → ℝ}
    {S : ℕ → ContinuousMap.polyGrowthSubalgebra (closure I) →ₚ[ℝ] C(I, ℝ)}
    (hS : IsExpTypeSeq I φ S) (hu : UniqueDiffOn ℝ I)
    (hφ : ∃ p : ℝ[X], p.natDegree ≤ 2 ∧ Set.EqOn φ (fun x ↦ p.eval x) I)
    {n : ℕ} (hn : 1 ≤ n) (s : ℕ) :
    ∃ q : ℝ[X], q.natDegree ≤ s ∧
      Set.EqOn ((S n).polyCentralMomentFun s) (fun x ↦ q.eval x) I := by
  choose q hq_deg hq_eq using fun j ↦ exists_polynomial_natDegree_le_expTypeMomentCoeff hu hφ s j
  let A := Finset.Icc ((s + 1) / 2) s
  refine ⟨∑ j ∈ A, q j * Polynomial.C (((n : ℝ) ^ j)⁻¹), ?_, fun x hx ↦ ?_⟩
  · refine (Polynomial.natDegree_sum_le A _).trans ?_
    rw [Finset.fold_max_le]
    exact ⟨Nat.zero_le s, fun j _ ↦ (Polynomial.natDegree_mul_C_le _ _).trans (hq_deg j)⟩
  · dsimp only
    rw [hS.polyCentralMomentFun_eq_sum_coeff hu hn s hx,
      show (∑ j ∈ A, q j * Polynomial.C (((n : ℝ) ^ j)⁻¹)).eval x =
        (Polynomial.evalRingHom x) (∑ j ∈ A, q j * Polynomial.C (((n : ℝ) ^ j)⁻¹)) from rfl,
      map_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by simp [hq_eq j hx]

/-! ### 4. Classical Bernstein Operators as Operators of Exponential Type -/

/-- The classical Bernstein operator sequence `PositiveLinearMap.bernsteinExpTypeOp` forms a
sequence of positive linear operators of exponential type on `Set.Ioo (0 : ℝ) 1` with variance
profile `x ↦ x * (1 - x)`. -/
theorem isExpTypeSeq_bernsteinExpTypeOp :
    IsExpTypeSeq (Set.Ioo (0 : ℝ) 1) (fun x ↦ x * (1 - x)) bernsteinExpTypeOp :=
  IsExpTypeSeq.of_hasDerivAt (fun _ _ ↦ bernsteinExpTypeOp_one _)
    (contDiffOn_id.mul (contDiffOn_const.sub contDiffOn_id))
    (fun _ hx ↦ mul_ne_zero hx.1.ne' (sub_ne_zero.mpr hx.2.ne'))
    fun _ hn f _ hx ↦ hasDerivAt_bernsteinExpTypeOp_evalOn hn f hx

/-- Reproduction of the linear monomial `e_1(t) = t` on `Set.Ioo (0 : ℝ) 1` by
`PositiveLinearMap.bernsteinExpTypeOp` (`n ≥ 1`). -/
theorem bernsteinExpTypeOp_evalOn_monomial_one {n : ℕ} (hn : 1 ≤ n)
    {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    (bernsteinExpTypeOp n).evalOn
        (ContinuousMap.polyGrowthMonomial (closure (Set.Ioo (0 : ℝ) 1)) 1) x = x :=
  isExpTypeSeq_bernsteinExpTypeOp.evalOn_monomial_one isOpen_Ioo.uniqueDiffOn hn hx

/-- Variance identity for `PositiveLinearMap.bernsteinExpTypeOp` (`n ≥ 1`):
`(B_n ψ_x^2)(x) = x * (1 - x) / n` for `x ∈ Set.Ioo (0 : ℝ) 1`. -/
theorem bernsteinExpTypeOp_polyCentralMomentFun_two {n : ℕ} (hn : 1 ≤ n)
    {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    (bernsteinExpTypeOp n).polyCentralMomentFun 2 x = x * (1 - x) / (n : ℝ) :=
  isExpTypeSeq_bernsteinExpTypeOp.polyCentralMomentFun_two isOpen_Ioo.uniqueDiffOn hn hx

/-- Second raw moment of `PositiveLinearMap.bernsteinExpTypeOp` (`n ≥ 1`) on `Set.Ioo (0 : ℝ) 1`:
`(B_n e_2)(x) = x ^ 2 + x * (1 - x) / n`. -/
theorem bernsteinExpTypeOp_evalOn_monomial_two {n : ℕ} (hn : 1 ≤ n)
    {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    (bernsteinExpTypeOp n).evalOn
        (ContinuousMap.polyGrowthMonomial (closure (Set.Ioo (0 : ℝ) 1)) 2) x =
      x ^ 2 + x * (1 - x) / (n : ℝ) :=
  isExpTypeSeq_bernsteinExpTypeOp.evalOn_monomial_two isOpen_Ioo.uniqueDiffOn hn hx

/-- Asymptotic decay `O(n ^ (-⌊(s + 1) / 2⌋))` as `n → ∞` for every `k`-th derivative of the
`s`-th central moment of `PositiveLinearMap.bernsteinExpTypeOp` at `x ∈ Set.Ioo (0 : ℝ) 1`. -/
theorem bernsteinExpTypeOp_iteratedDeriv_polyCentralMomentFun_isBigO
    {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) (s k : ℕ) :
    (fun n : ℕ ↦ iteratedDeriv k ((bernsteinExpTypeOp n).polyCentralMomentFun s) x)
      =O[atTop] fun n : ℕ ↦ ((n : ℝ) ^ ((s + 1) / 2))⁻¹ :=
  isExpTypeSeq_bernsteinExpTypeOp.iteratedDeriv_polyCentralMomentFun_isBigO isOpen_Ioo hx s k

/-- Asymptotic decay `(B_n ψ_x^s)(x) = O(n ^ (-⌊(s + 1) / 2⌋))` as `n → ∞` for
`x ∈ Set.Ioo (0 : ℝ) 1`. -/
theorem bernsteinExpTypeOp_polyCentralMomentFun_isBigO
    {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) (s : ℕ) :
    (fun n : ℕ ↦ (bernsteinExpTypeOp n).polyCentralMomentFun s x)
      =O[atTop] fun n : ℕ ↦ ((n : ℝ) ^ ((s + 1) / 2))⁻¹ :=
  isExpTypeSeq_bernsteinExpTypeOp.polyCentralMomentFun_isBigO isOpen_Ioo.uniqueDiffOn hx s

/-- Every central moment `(bernsteinExpTypeOp n).polyCentralMomentFun s` (`n ≥ 1`) agrees on
`Set.Ioo (0 : ℝ) 1` with a polynomial of degree at most `s`. -/
theorem exists_polynomial_natDegree_le_bernsteinExpTypeOp_polyCentralMomentFun
    {n : ℕ} (hn : 1 ≤ n) (s : ℕ) :
    ∃ q : ℝ[X], q.natDegree ≤ s ∧
      Set.EqOn ((bernsteinExpTypeOp n).polyCentralMomentFun s) (fun x ↦ q.eval x)
        (Set.Ioo (0 : ℝ) 1) := by
  refine isExpTypeSeq_bernsteinExpTypeOp.exists_polynomial_natDegree_le_polyCentralMomentFun
    isOpen_Ioo.uniqueDiffOn ⟨Polynomial.X * (1 - Polynomial.X), ?_, fun x _ ↦ by simp⟩ hn s
  have h1 : (Polynomial.X : ℝ[X]).natDegree ≤ 1 := Polynomial.natDegree_X_le
  have h2 : (1 - Polynomial.X : ℝ[X]).natDegree ≤ 1 := by
    rw [sub_eq_add_neg]; exact Polynomial.natDegree_add_le_of_degree_le (by simp) (by simp)
  exact Polynomial.natDegree_mul_le_of_le h1 h2

end PositiveLinearMap

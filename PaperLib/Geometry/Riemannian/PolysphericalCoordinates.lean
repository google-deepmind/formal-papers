/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Polyspherical Coordinates on Euclidean Space and Unit Spheres

This module under standard Lean axioms develops polyspherical coordinates on Euclidean spaces of
even dimension `2 * N` (`EuclideanSpace ℝ (Fin (2 * N))`) and odd dimension `2 * N + 1`
(`EuclideanSpace ℝ (Fin (2 * N + 1))`), together with unit sphere embeddings `Metric.sphere 0 1`,
coordinate tangent vector inner products, and canonical diagonal metric and inverse metric
tensors on the regular locus.

## Main declarations

* `Geometry.Polyspherical.hypersphericalDirection`,
  `Geometry.Polyspherical.sum_sq_hypersphericalDirection`: recursive unit-norm direction weights.
* `Geometry.Polyspherical.hypersphericalDirectionDeriv`,
  `Geometry.Polyspherical.hasDerivAt_hypersphericalDirection`,
  `Geometry.Polyspherical.sum_hypersphericalDirection_mul_deriv`,
  `Geometry.Polyspherical.sum_deriv_hypersphericalDirection_mul_of_ne`,
  `Geometry.Polyspherical.sum_deriv_hypersphericalDirection_sq`: partial derivatives and
  orthogonality / norm-squared identities.
* `Geometry.Polyspherical.polysphericalCosineEven`,
  `Geometry.Polyspherical.polysphericalCosineOdd`, `Geometry.Polyspherical.polysphericalEven`,
  `Geometry.Polyspherical.polysphericalOdd`, `Geometry.Polyspherical.norm_sq_polysphericalEven`,
  `Geometry.Polyspherical.norm_sq_polysphericalOdd`: polyspherical coordinate maps and norms.
* `Geometry.Polyspherical.polysphericalMetricEven`,
  `Geometry.Polyspherical.polysphericalInvMetricEven`,
  `Geometry.Polyspherical.inner_polysphericalEvenTangent`,
  `Geometry.Polyspherical.polysphericalMetricEven_diag_mul_inv`,
  `Geometry.Polyspherical.polysphericalMetricOdd`,
  `Geometry.Polyspherical.polysphericalInvMetricOdd`,
  `Geometry.Polyspherical.inner_polysphericalOddTangent`,
  `Geometry.Polyspherical.polysphericalMetricOdd_diag_mul_inv`: induced diagonal Riemannian
  metrics and inverse metrics with `g_{kk} * g^{kk} = 1` on the regular locus.

## References

* Emir Syahreza Fadhilla, Bobby Eka Gunara, Ardian Nata Atmaja, *BPS Skyrmions of Generalized
  Skyrme Model In Higher Dimensions*, arXiv:2108.08694 (2021) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open scoped InnerProductSpace

namespace Geometry.Polyspherical

private lemma two_mul_div_two (n : ℕ) : (2 * n) / 2 = n := by omega

private lemma two_mul_mod_two (n : ℕ) : (2 * n) % 2 = 0 := by omega

@[simp] private lemma two_mul_add_one_div_two (n : ℕ) : (2 * n + 1) / 2 = n := by omega

@[simp] private lemma two_mul_add_one_mod_two (n : ℕ) : (2 * n + 1) % 2 = 1 := by omega

private lemma pair_cos_sin_sq (a b φ : ℝ) :
    (a * Real.cos φ) * (b * Real.cos φ) + (a * Real.sin φ) * (b * Real.sin φ) = a * b := by
  linear_combination (a * b) * Real.cos_sq_add_sin_sq φ

private lemma sum_mul_mul_eq {ι : Type*} [Fintype ι] (c₁ c₂ : ℝ) (f g : ι → ℝ) :
    ∑ j : ι, (c₁ * f j) * (c₂ * g j) = c₁ * c₂ * ∑ j : ι, f j * g j := by
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ ?_; ring

private lemma sum_mul_sq_eq {ι : Type*} [Fintype ι] (c : ℝ) (f : ι → ℝ) :
    ∑ j : ι, (c * f j) ^ 2 = c ^ 2 * ∑ j : ι, f j ^ 2 := by
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ ?_; ring

private lemma diagonal_apply_comm {ι : Type*} [DecidableEq ι] (d : ι → ℝ) (k l : ι) :
    Matrix.diagonal d l k = Matrix.diagonal d k l := by
  by_cases h : k = l <;> simp [h, Ne.symm]

private lemma fin_prod_lt_val_eq {n : ℕ} (a : Fin n) (f : Fin n → ℝ) :
    (∏ c : Fin n with c < a, f c) = ∏ c : Fin n with c.val < a.val, f c :=
  Finset.prod_congr (by ext c; rw [Finset.mem_filter, Finset.mem_filter, Fin.lt_def])
    fun _ _ ↦ rfl

/-! ### 1. Recursive Hyperspherical Direction Weights and Partial Derivatives -/

/-- Recursive unit-norm direction weights on `Fin (m + 1)` parametrized by `m` polar angles. -/
def hypersphericalDirection : (m : ℕ) → (Fin m → ℝ) → Fin (m + 1) → ℝ
  | 0, _ => fun _ ↦ 1
  | m + 1, θ =>
      Fin.cases (Real.cos (θ 0))
        (fun j ↦ Real.sin (θ 0) * hypersphericalDirection m (fun k ↦ θ k.succ) j)

/-- At `m = 0`, `hypersphericalDirection 0 θ` is identically `1`. -/
@[simp]
theorem hypersphericalDirection_zero (θ : Fin 0 → ℝ) (i : Fin 1) :
    hypersphericalDirection 0 θ i = 1 := by rw [hypersphericalDirection]

/-- The zeroth component of `hypersphericalDirection (m + 1) θ` is `Real.cos (θ 0)`. -/
@[simp]
theorem hypersphericalDirection_succ_zero (m : ℕ) (θ : Fin (m + 1) → ℝ) :
    hypersphericalDirection (m + 1) θ 0 = Real.cos (θ 0) := by
  rw [hypersphericalDirection]; simp

/-- The successor components of `hypersphericalDirection (m + 1) θ` scale by `Real.sin (θ 0)`. -/
@[simp]
theorem hypersphericalDirection_succ_succ (m : ℕ) (θ : Fin (m + 1) → ℝ) (j : Fin (m + 1)) :
    hypersphericalDirection (m + 1) θ j.succ =
      Real.sin (θ 0) * hypersphericalDirection m (fun k ↦ θ k.succ) j := by
  rw [hypersphericalDirection]; simp

private theorem prod_fin_filter_lt_zero {m : ℕ} (f : Fin (m + 1) → ℝ) :
    (∏ b : Fin (m + 1) with b < (0 : Fin (m + 1)), f b) = 1 := by
  simp

private theorem prod_fin_filter_lt_succ {m : ℕ} (f : Fin (m + 1) → ℝ) (a : Fin m) :
    (∏ b : Fin (m + 1) with b < a.succ, f b) = f 0 * ∏ b : Fin m with b < a, f b.succ := by
  rw [Finset.prod_filter, Fin.prod_univ_succ]
  simp [Fin.succ_lt_succ_iff, ← Finset.prod_filter]

/-- Closed-form product expression for `hypersphericalDirection m θ i` when `i.val < m`. -/
theorem hypersphericalDirection_eq_prod_of_lt {m : ℕ} (θ : Fin m → ℝ) {i : Fin (m + 1)}
    (hi : i.val < m) :
    hypersphericalDirection m θ i =
      (∏ b : Fin m with b.val < i.val, Real.sin (θ b)) * Real.cos (θ ⟨i.val, hi⟩) := by
  induction m with
  | zero => exact absurd hi (Nat.not_lt_zero _)
  | succ m ih =>
      revert hi
      refine Fin.cases ?_ ?_ i
      · intro _; simp
      · intro j hj
        have hlt : j.val < m := Nat.lt_of_succ_lt_succ hj
        have hprod : (∏ b : Fin (m + 1) with b.val < j.succ.val, Real.sin (θ b)) =
            Real.sin (θ 0) * ∏ b : Fin m with b.val < j.val, Real.sin (θ b.succ) := by
          rw [Finset.prod_filter, Fin.prod_univ_succ]
          simp [Fin.val_succ, Finset.prod_filter]
        rw [hypersphericalDirection_succ_succ, ih (fun k ↦ θ k.succ) hlt, hprod]
        rw [show (⟨j.val, hlt⟩ : Fin m).succ = ⟨j.succ.val, hj⟩ from Fin.ext rfl]
        ring

/-- Closed-form product expression for the final component `i = m` of
`hypersphericalDirection m θ`. -/
theorem hypersphericalDirection_last (m : ℕ) (θ : Fin m → ℝ) :
    hypersphericalDirection m θ ⟨m, Nat.lt_succ_self m⟩ = ∏ b : Fin m, Real.sin (θ b) := by
  induction m with
  | zero => simp
  | succ m ih =>
      have hcast :
          (⟨m + 1, Nat.lt_succ_self (m + 1)⟩ : Fin (m + 2)) =
            (⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1)).succ := Fin.ext rfl
      rw [hcast, hypersphericalDirection_succ_succ, ih (fun k ↦ θ k.succ), Fin.prod_univ_succ]

/-- The sum of squares of `hypersphericalDirection m θ` equals `1` for all `m` and `θ`. -/
theorem sum_sq_hypersphericalDirection (m : ℕ) (θ : Fin m → ℝ) :
    ∑ i : Fin (m + 1), hypersphericalDirection m θ i ^ 2 = 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
      rw [Fin.sum_univ_succ]
      simp only [hypersphericalDirection_succ_zero, hypersphericalDirection_succ_succ]
      rw [sum_mul_sq_eq, ih (fun k ↦ θ k.succ), mul_one, Real.cos_sq_add_sin_sq]

/-- Nonvanishing of `hypersphericalDirection m θ i` when `sin (θ a) ≠ 0` and `cos (θ a) ≠ 0`. -/
theorem hypersphericalDirection_ne_zero {m : ℕ} (θ : Fin m → ℝ) (hsin : ∀ a, Real.sin (θ a) ≠ 0)
    (hcos : ∀ a, Real.cos (θ a) ≠ 0) (i : Fin (m + 1)) :
    hypersphericalDirection m θ i ≠ 0 := by
  rcases Nat.lt_trichotomy i.val m with hi | hi | hi
  · rw [hypersphericalDirection_eq_prod_of_lt θ hi]
    exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun b _ ↦ hsin b) (hcos ⟨i.val, hi⟩)
  · rw [show i = ⟨m, Nat.lt_succ_self m⟩ from Fin.ext hi, hypersphericalDirection_last]
    exact Finset.prod_ne_zero_iff.mpr fun b _ ↦ hsin b
  · omega

/-- Nonvanishing of successor components `hypersphericalDirection (m + 1) θ j.succ`. -/
theorem hypersphericalDirection_succ_ne_zero {m : ℕ} (θ : Fin (m + 1) → ℝ)
    (hsin : ∀ a, Real.sin (θ a) ≠ 0) (hcos : ∀ b : Fin m, Real.cos (θ b.succ) ≠ 0)
    (j : Fin (m + 1)) :
    hypersphericalDirection (m + 1) θ j.succ ≠ 0 := by
  rw [hypersphericalDirection_succ_succ]
  exact mul_ne_zero (hsin 0)
    (hypersphericalDirection_ne_zero (fun k ↦ θ k.succ) (fun b ↦ hsin b.succ) hcos j)

/-- Recursive partial derivative `∂_{θ a} (hypersphericalDirection m θ)`. -/
def hypersphericalDirectionDeriv : (m : ℕ) → (θ : Fin m → ℝ) → Fin m → Fin (m + 1) → ℝ
  | 0, _, a => Fin.elim0 a
  | m + 1, θ, a =>
      Fin.cases
        (Fin.cases (-Real.sin (θ 0))
          (fun j ↦ Real.cos (θ 0) * hypersphericalDirection m (fun k ↦ θ k.succ) j))
        (fun b ↦ Fin.cases 0
          (fun j ↦ Real.sin (θ 0) * hypersphericalDirectionDeriv m (fun k ↦ θ k.succ) b j))
        a

@[simp] private lemma deriv_zero_zero (m : ℕ) (θ : Fin (m + 1) → ℝ) :
    hypersphericalDirectionDeriv (m + 1) θ 0 0 = -Real.sin (θ 0) := by
  rw [hypersphericalDirectionDeriv]; simp

@[simp] private lemma deriv_zero_succ (m : ℕ) (θ : Fin (m + 1) → ℝ) (j : Fin (m + 1)) :
    hypersphericalDirectionDeriv (m + 1) θ 0 j.succ =
      Real.cos (θ 0) * hypersphericalDirection m (fun k ↦ θ k.succ) j := by
  rw [hypersphericalDirectionDeriv]; simp

@[simp] private lemma deriv_succ_zero (m : ℕ) (θ : Fin (m + 1) → ℝ) (b : Fin m) :
    hypersphericalDirectionDeriv (m + 1) θ b.succ 0 = 0 := by
  rw [hypersphericalDirectionDeriv]; simp

@[simp] private lemma deriv_succ_succ (m : ℕ) (θ : Fin (m + 1) → ℝ) (b : Fin m) (j : Fin (m + 1)) :
    hypersphericalDirectionDeriv (m + 1) θ b.succ j.succ =
      Real.sin (θ 0) * hypersphericalDirectionDeriv m (fun k ↦ θ k.succ) b j := by
  rw [hypersphericalDirectionDeriv]; simp

/-- Differentiability of `t ↦ hypersphericalDirection m (Function.update θ a t) i` at `θ a`. -/
theorem hasDerivAt_hypersphericalDirection (m : ℕ) (θ : Fin m → ℝ) (a : Fin m)
    (i : Fin (m + 1)) :
    HasDerivAt (fun t ↦ hypersphericalDirection m (Function.update θ a t) i)
      (hypersphericalDirectionDeriv m θ a i) (θ a) := by
  induction m with
  | zero => exact Fin.elim0 a
  | succ m ih =>
      refine Fin.cases ?_ ?_ a
      · refine Fin.cases ?_ ?_ i
        · simpa using Real.hasDerivAt_cos (θ 0)
        · intro j
          have hfn :
              (fun t ↦ hypersphericalDirection (m + 1) (Function.update θ 0 t) j.succ) =
                fun t ↦ Real.sin t * hypersphericalDirection m (fun k ↦ θ k.succ) j := by
            ext t; simp
          rw [hfn, deriv_zero_succ]; exact (Real.hasDerivAt_sin (θ 0)).mul_const _
      · intro b
        refine Fin.cases ?_ ?_ i
        · have hfn :
              (fun t ↦ hypersphericalDirection (m + 1) (Function.update θ b.succ t) 0) =
                fun _ ↦ Real.cos (θ 0) := by
            ext t; simp [Function.update_of_ne (Fin.succ_ne_zero b).symm]
          rw [hfn, deriv_succ_zero]; exact hasDerivAt_const _ _
        · intro j
          have hupd : ∀ t, (fun k : Fin m ↦ Function.update θ b.succ t k.succ) =
              Function.update (fun k : Fin m ↦ θ k.succ) b t := by
            intro t; ext k
            by_cases hk : k = b
            · subst hk; simp
            · simp [Function.update_of_ne hk, Function.update_of_ne (Fin.succ_inj.ne.mpr hk)]
          have hfn :
              (fun t ↦ hypersphericalDirection (m + 1) (Function.update θ b.succ t) j.succ) =
                fun t ↦ Real.sin (θ 0) * hypersphericalDirection m
                  (Function.update (fun k : Fin m ↦ θ k.succ) b t) j := by
            ext t; simp [hupd t, Function.update_of_ne (Fin.succ_ne_zero b).symm]
          rw [hfn, deriv_succ_succ]
          exact (ih (fun k ↦ θ k.succ) b j).const_mul (Real.sin (θ 0))

/-- Exact `deriv` evaluation for `t ↦ hypersphericalDirection m (Function.update θ a t) i`. -/
@[simp]
theorem deriv_hypersphericalDirection (m : ℕ) (θ : Fin m → ℝ) (a : Fin m) (i : Fin (m + 1)) :
    deriv (fun t ↦ hypersphericalDirection m (Function.update θ a t) i) (θ a) =
      hypersphericalDirectionDeriv m θ a i :=
  (hasDerivAt_hypersphericalDirection m θ a i).deriv

private theorem sum_dir_mul_deriv_aux (m : ℕ) (θ : Fin m → ℝ) (a : Fin m) :
    ∑ i : Fin (m + 1), hypersphericalDirection m θ i * hypersphericalDirectionDeriv m θ a i =
      0 := by
  induction m with
  | zero => exact Fin.elim0 a
  | succ m ih =>
      refine Fin.cases ?_ ?_ a
      · rw [Fin.sum_univ_succ]
        simp only [hypersphericalDirection_succ_zero, deriv_zero_zero,
          hypersphericalDirection_succ_succ, deriv_zero_succ]
        have hsum :
            (∑ j : Fin (m + 1), (Real.sin (θ 0) * hypersphericalDirection m (fun k ↦ θ k.succ) j) *
              (Real.cos (θ 0) * hypersphericalDirection m (fun k ↦ θ k.succ) j)) =
              Real.sin (θ 0) * Real.cos (θ 0) *
                ∑ j : Fin (m + 1), hypersphericalDirection m (fun k ↦ θ k.succ) j ^ 2 := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ ?_; ring
        rw [hsum, sum_sq_hypersphericalDirection]; ring
      · intro b
        rw [Fin.sum_univ_succ]
        simp only [hypersphericalDirection_succ_zero, deriv_succ_zero, mul_zero, zero_add,
          hypersphericalDirection_succ_succ, deriv_succ_succ]
        rw [sum_mul_mul_eq, ih (fun k ↦ θ k.succ) b, mul_zero]

/-- Radial-polar orthogonality: `hypersphericalDirection m θ` is orthogonal to `∂_{θ a} μ`. -/
theorem sum_hypersphericalDirection_mul_deriv (m : ℕ) (θ : Fin m → ℝ) (a : Fin m) :
    ∑ i : Fin (m + 1),
      hypersphericalDirection m θ i *
        deriv (fun t ↦ hypersphericalDirection m (Function.update θ a t) i) (θ a) = 0 := by
  simp_rw [deriv_hypersphericalDirection]; exact sum_dir_mul_deriv_aux m θ a

private theorem sum_deriv_mul_of_ne_aux (m : ℕ) (θ : Fin m → ℝ) {a b : Fin m} (hab : a ≠ b) :
    ∑ i : Fin (m + 1),
      hypersphericalDirectionDeriv m θ a i * hypersphericalDirectionDeriv m θ b i = 0 := by
  induction m with
  | zero => exact Fin.elim0 a
  | succ m ih =>
      have hlt_or : a < b ∨ b < a := lt_or_gt_of_ne hab
      rcases hlt_or with hab' | hba'
      · revert hab hab'
        refine Fin.cases ?_ ?_ a
        · refine Fin.cases ?_ ?_ b
          · intro hab _; exact absurd rfl hab
          · intro b' _ _
            rw [Fin.sum_univ_succ]
            simp only [deriv_zero_zero, deriv_succ_zero, mul_zero, zero_add, deriv_zero_succ,
              deriv_succ_succ]
            rw [sum_mul_mul_eq, sum_dir_mul_deriv_aux, mul_zero]
        · refine Fin.cases ?_ ?_ b
          · intro a' _ ha'; exact absurd ha' (Fin.not_lt_zero _)
          · intro b' a' hab _
            rw [Fin.sum_univ_succ]
            simp only [deriv_succ_zero, mul_zero, zero_add, deriv_succ_succ]
            rw [sum_mul_mul_eq, ih (fun k ↦ θ k.succ) (fun h ↦ hab (congrArg Fin.succ h)), mul_zero]
      · rw [Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _]
        revert hab hba'
        refine Fin.cases ?_ ?_ b
        · refine Fin.cases ?_ ?_ a
          · intro hab _; exact absurd rfl hab
          · intro a' _ _
            rw [Fin.sum_univ_succ]
            simp only [deriv_zero_zero, deriv_succ_zero, mul_zero, zero_add, deriv_zero_succ,
              deriv_succ_succ]
            rw [sum_mul_mul_eq, sum_dir_mul_deriv_aux, mul_zero]
        · refine Fin.cases ?_ ?_ a
          · intro b' _ hb'; exact absurd hb' (Fin.not_lt_zero _)
          · intro a' b' hab _
            rw [Fin.sum_univ_succ]
            simp only [deriv_succ_zero, mul_zero, zero_add, deriv_succ_succ]
            rw [sum_mul_mul_eq, ih (fun k ↦ θ k.succ) (fun h ↦ hab.symm (congrArg Fin.succ h)),
              mul_zero]

/-- Polar-polar orthogonality: distinct partial derivatives `∂_{θ a}` and `∂_{θ b}` (`a ≠ b`)
of `hypersphericalDirection m θ` are orthogonal. -/
theorem sum_deriv_hypersphericalDirection_mul_of_ne (m : ℕ) (θ : Fin m → ℝ) {a b : Fin m}
    (hab : a ≠ b) :
    ∑ i : Fin (m + 1),
      deriv (fun t ↦ hypersphericalDirection m (Function.update θ a t) i) (θ a) *
        deriv (fun t ↦ hypersphericalDirection m (Function.update θ b t) i) (θ b) = 0 := by
  simp_rw [deriv_hypersphericalDirection]; exact sum_deriv_mul_of_ne_aux m θ hab

private theorem sum_deriv_sq_aux (m : ℕ) (θ : Fin m → ℝ) (a : Fin m) :
    ∑ i : Fin (m + 1), hypersphericalDirectionDeriv m θ a i ^ 2 =
      ∏ b : Fin m with b < a, Real.sin (θ b) ^ 2 := by
  induction m with
  | zero => exact Fin.elim0 a
  | succ m ih =>
      refine Fin.cases ?_ ?_ a
      · rw [Fin.sum_univ_succ, prod_fin_filter_lt_zero]
        simp only [deriv_zero_zero, deriv_zero_succ, neg_sq]
        rw [sum_mul_sq_eq, sum_sq_hypersphericalDirection, mul_one, add_comm]
        exact Real.cos_sq_add_sin_sq (θ 0)
      · intro a'
        rw [Fin.sum_univ_succ, prod_fin_filter_lt_succ]
        simp only [deriv_succ_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
          zero_add, deriv_succ_succ]
        rw [sum_mul_sq_eq, ih (fun k ↦ θ k.succ) a']

/-- Squared Euclidean norm of `∂_{θ a} (hypersphericalDirection m θ)`:
`‖∂_{θ a} μ‖² = ∏_{b < a} sin²(θ_b)`. -/
theorem sum_deriv_hypersphericalDirection_sq (m : ℕ) (θ : Fin m → ℝ) (a : Fin m) :
    ∑ i : Fin (m + 1),
      deriv (fun t ↦ hypersphericalDirection m (Function.update θ a t) i) (θ a) ^ 2 =
      ∏ b : Fin m with b < a, Real.sin (θ b) ^ 2 := by
  simp_rw [deriv_hypersphericalDirection]; exact sum_deriv_sq_aux m θ a

/-! ### 2. Even- and Odd-Dimensional Polyspherical Cosine Weights and Coordinate Maps -/

/-- Recursive cosine weights `μ₁, ..., μ_N` for `2 * N`-dimensional polyspherical coordinates. -/
def polysphericalCosineEven : (N : ℕ) → (Fin (N - 1) → ℝ) → Fin N → ℝ
  | 0, _ => Fin.elim0
  | n + 1, θ => hypersphericalDirection n θ

/-- For `N = n + 1`, `polysphericalCosineEven (n + 1)` coincides with
`hypersphericalDirection n`. -/
@[simp]
theorem polysphericalCosineEven_succ (n : ℕ) (θ : Fin n → ℝ) (i : Fin (n + 1)) :
    polysphericalCosineEven (n + 1) θ i = hypersphericalDirection n θ i := by
  rw [polysphericalCosineEven]

/-- The sum of squares of `polysphericalCosineEven N θ` equals `1` whenever `1 ≤ N`. -/
theorem sum_sq_polysphericalCosineEven {N : ℕ} (hN : 1 ≤ N) (θ : Fin (N - 1) → ℝ) :
    ∑ i : Fin N, polysphericalCosineEven N θ i ^ 2 = 1 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : N ≠ 0)
  simp only [polysphericalCosineEven_succ]; exact sum_sq_hypersphericalDirection n θ

/-- Nonvanishing of `polysphericalCosineEven N θ i` when `sin (θ a) ≠ 0` and `cos (θ a) ≠ 0`. -/
theorem polysphericalCosineEven_ne_zero {N : ℕ} (θ : Fin (N - 1) → ℝ)
    (hsin : ∀ a, Real.sin (θ a) ≠ 0) (hcos : ∀ a, Real.cos (θ a) ≠ 0) (i : Fin N) :
    polysphericalCosineEven N θ i ≠ 0 := by
  cases N with
  | zero => exact Fin.elim0 i
  | succ n => rw [polysphericalCosineEven_succ]; exact hypersphericalDirection_ne_zero θ hsin hcos i

/-- Recursive cosine weights `μ₀, μ₁, ..., μ_N` for `(2 * N + 1)`-dimensional polyspherical
coordinates. -/
def polysphericalCosineOdd (N : ℕ) (θ : Fin N → ℝ) (i : Fin (N + 1)) : ℝ :=
  hypersphericalDirection N θ i

/-- Definitional unfolding of `polysphericalCosineOdd`. -/
theorem polysphericalCosineOdd_def (N : ℕ) (θ : Fin N → ℝ) (i : Fin (N + 1)) :
    polysphericalCosineOdd N θ i = hypersphericalDirection N θ i := by
  rw [polysphericalCosineOdd]

/-- The sum of squares of `polysphericalCosineOdd N θ` equals `1` for every `N : ℕ`. -/
theorem sum_sq_polysphericalCosineOdd (N : ℕ) (θ : Fin N → ℝ) :
    ∑ i : Fin (N + 1), polysphericalCosineOdd N θ i ^ 2 = 1 := by
  simp only [polysphericalCosineOdd_def]; exact sum_sq_hypersphericalDirection N θ

/-- Nonvanishing of `polysphericalCosineOdd N θ i.succ` when `sin (θ a) ≠ 0` and
`cos (θ a) ≠ 0` for `a.val ≠ 0`. -/
theorem polysphericalCosineOdd_succ_ne_zero {N : ℕ} (θ : Fin N → ℝ)
    (hsin : ∀ a, Real.sin (θ a) ≠ 0) (hcos : ∀ a : Fin N, a.val ≠ 0 → Real.cos (θ a) ≠ 0)
    (i : Fin N) :
    polysphericalCosineOdd N θ i.succ ≠ 0 := by
  cases N with
  | zero => exact Fin.elim0 i
  | succ n =>
      rw [polysphericalCosineOdd_def]
      exact hypersphericalDirection_succ_ne_zero θ hsin
        (fun b ↦ hcos b.succ (Nat.succ_ne_zero b.val)) i

private def pairVec {N : ℕ} (u v : Fin N → ℝ) : Fin (2 * N) → ℝ :=
  fun k ↦
    if k.val % 2 = 0 then u ⟨k.val / 2, Nat.div_lt_of_lt_mul k.isLt⟩
    else v ⟨k.val / 2, Nat.div_lt_of_lt_mul k.isLt⟩

private def pairPolarVec {N : ℕ} (a φ : Fin N → ℝ) : Fin (2 * N) → ℝ :=
  pairVec (fun i ↦ a i * Real.cos (φ i)) (fun i ↦ a i * Real.sin (φ i))

private def pairAzimVec {N : ℕ} (b φ : Fin N → ℝ) (i₀ : Fin N) : Fin (2 * N) → ℝ :=
  pairVec (fun i ↦ if i = i₀ then -b i₀ * Real.sin (φ i₀) else 0)
    (fun i ↦ if i = i₀ then b i₀ * Real.cos (φ i₀) else 0)

private theorem sum_fin_two_mul {N : ℕ} (f : Fin (2 * N) → ℝ) :
    ∑ k : Fin (2 * N), f k =
      ∑ i : Fin N, (f ⟨2 * i.val, by omega⟩ + f ⟨2 * i.val + 1, by omega⟩) := by
  have hmul : 2 * N = N * 2 := Nat.mul_comm 2 N
  let e : Fin N × Fin 2 ≃ Fin (2 * N) := finProdFinEquiv.trans (finCongr hmul.symm)
  rw [← Fintype.sum_equiv e (fun x ↦ f (e x)) f fun _ ↦ rfl, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Fin.sum_univ_two]
  have h0 : e (i, 0) = ⟨2 * i.val, by omega⟩ := Fin.ext (by simp [e])
  have h1 : e (i, 1) = ⟨2 * i.val + 1, by omega⟩ := Fin.ext (by simp [e]; ring)
  rw [h0, h1]

private lemma inner_pairVec {N : ℕ} (u₁ v₁ u₂ v₂ : Fin N → ℝ) :
    ⟪WithLp.toLp 2 (pairVec u₁ v₁), WithLp.toLp 2 (pairVec u₂ v₂)⟫_ℝ =
      ∑ i : Fin N, (u₁ i * u₂ i + v₁ i * v₂ i) := by
  rw [PiLp.inner_apply]; simp only [RCLike.inner_apply, conj_trivial]
  rw [sum_fin_two_mul (fun k ↦ pairVec u₂ v₂ k * pairVec u₁ v₁ k)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  dsimp [pairVec]
  simp only [two_mul_div_two, two_mul_mod_two, ↓reduceIte, two_mul_add_one_div_two,
    two_mul_add_one_mod_two, one_ne_zero]
  ring

private lemma inner_finCons_pairVec {N : ℕ} (f₀ g₀ : ℝ) (u₁ v₁ u₂ v₂ : Fin N → ℝ) :
    ⟪WithLp.toLp 2 (Fin.cons (α := fun _ ↦ ℝ) f₀ (pairVec u₁ v₁)),
        WithLp.toLp 2 (Fin.cons (α := fun _ ↦ ℝ) g₀ (pairVec u₂ v₂))⟫_ℝ =
      f₀ * g₀ + ∑ i : Fin N, (u₁ i * u₂ i + v₁ i * v₂ i) := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_succ,
    Fin.cons_zero, Fin.cons_succ]
  have hsub : (∑ i : Fin (2 * N), pairVec u₂ v₂ i * pairVec u₁ v₁ i) =
      ⟪WithLp.toLp 2 (pairVec u₁ v₁), WithLp.toLp 2 (pairVec u₂ v₂)⟫_ℝ := by
    simp [PiLp.inner_apply]
  rw [hsub, inner_pairVec]; ring

private lemma inner_pairPolarVec {N : ℕ} (a b φ : Fin N → ℝ) :
    ⟪WithLp.toLp 2 (pairPolarVec a φ), WithLp.toLp 2 (pairPolarVec b φ)⟫_ℝ =
      ∑ i : Fin N, a i * b i := by
  rw [pairPolarVec, pairPolarVec, inner_pairVec]
  exact Finset.sum_congr rfl fun i _ ↦ pair_cos_sin_sq (a i) (b i) (φ i)

private lemma inner_pairPolarVec_pairAzimVec {N : ℕ} (a b φ : Fin N → ℝ) (i₀ : Fin N) :
    ⟪WithLp.toLp 2 (pairPolarVec a φ), WithLp.toLp 2 (pairAzimVec b φ i₀)⟫_ℝ = 0 := by
  rw [pairPolarVec, pairAzimVec, inner_pairVec]; refine Finset.sum_eq_zero fun i _ ↦ ?_
  by_cases hi : i = i₀
  · subst hi; simp only [↓reduceIte]; ring
  · simp [hi]

private lemma inner_pairAzimVec {N : ℕ} (b φ : Fin N → ℝ) (i₁ i₂ : Fin N) :
    ⟪WithLp.toLp 2 (pairAzimVec b φ i₁), WithLp.toLp 2 (pairAzimVec b φ i₂)⟫_ℝ =
      if i₁ = i₂ then b i₁ ^ 2 else 0 := by
  rw [pairAzimVec, pairAzimVec, inner_pairVec]
  by_cases h : i₁ = i₂
  · subst h; simp only [↓reduceIte]; rw [Finset.sum_eq_single i₁]
    · simp only [↓reduceIte]; linear_combination b i₁ ^ 2 * Real.cos_sq_add_sin_sq (φ i₁)
    · intro k _ hk; simp [hk]
    · intro hi; exact absurd (Finset.mem_univ i₁) hi
  · simp only [h, ↓reduceIte]; refine Finset.sum_eq_zero fun k _ ↦ ?_
    by_cases hk : k = i₁
    · subst hk; simp [h]
    · simp [hk]

/-- Even-dimensional polyspherical coordinate map into `EuclideanSpace ℝ (Fin (2 * N))`:
`(2i, 2i + 1) ↦ (r * μ_i * cos (φ_i), r * μ_i * sin (φ_i))`. -/
def polysphericalEven (N : ℕ) (r : ℝ) (θ : Fin (N - 1) → ℝ) (φ : Fin N → ℝ) :
    EuclideanSpace ℝ (Fin (2 * N)) :=
  WithLp.toLp 2 (pairPolarVec (fun i ↦ r * polysphericalCosineEven N θ i) φ)

private lemma polysphericalEven_eq (N : ℕ) (r : ℝ) (θ : Fin (N - 1) → ℝ) (φ : Fin N → ℝ) :
    polysphericalEven N r θ φ =
      WithLp.toLp 2 (pairPolarVec (fun i ↦ r * polysphericalCosineEven N θ i) φ) := by
  rw [polysphericalEven]

/-- Even-index coordinate `(2i)` of `polysphericalEven N r θ φ`. -/
@[simp]
theorem polysphericalEven_apply_even (N : ℕ) (r : ℝ) (θ : Fin (N - 1) → ℝ) (φ : Fin N → ℝ)
    (i : Fin N) :
    polysphericalEven N r θ φ ⟨2 * i.val, by omega⟩ =
      r * polysphericalCosineEven N θ i * Real.cos (φ i) := by
  rw [polysphericalEven_eq, WithLp.ofLp_toLp]; dsimp [pairPolarVec, pairVec]; simp

/-- Odd-index coordinate `(2i + 1)` of `polysphericalEven N r θ φ`. -/
@[simp]
theorem polysphericalEven_apply_odd (N : ℕ) (r : ℝ) (θ : Fin (N - 1) → ℝ) (φ : Fin N → ℝ)
    (i : Fin N) :
    polysphericalEven N r θ φ ⟨2 * i.val + 1, by omega⟩ =
      r * polysphericalCosineEven N θ i * Real.sin (φ i) := by
  rw [polysphericalEven_eq, WithLp.ofLp_toLp]; dsimp [pairPolarVec, pairVec]; simp

/-- Odd-dimensional polyspherical coordinate map into `EuclideanSpace ℝ (Fin (2 * N + 1))`:
`0 ↦ r * μ₀`, `(2i + 1, 2i + 2) ↦ (r * μ_{i+1} * cos (φ_i), r * μ_{i+1} * sin (φ_i))`. -/
def polysphericalOdd (N : ℕ) (r : ℝ) (θ : Fin N → ℝ) (φ : Fin N → ℝ) :
    EuclideanSpace ℝ (Fin (2 * N + 1)) :=
  WithLp.toLp 2 <| Fin.cons (α := fun _ ↦ ℝ) (r * polysphericalCosineOdd N θ 0)
    (pairPolarVec (fun i ↦ r * polysphericalCosineOdd N θ i.succ) φ)

private lemma polysphericalOdd_eq (N : ℕ) (r : ℝ) (θ : Fin N → ℝ) (φ : Fin N → ℝ) :
    polysphericalOdd N r θ φ =
      WithLp.toLp 2 (Fin.cons (α := fun _ ↦ ℝ) (r * polysphericalCosineOdd N θ 0)
        (pairPolarVec (fun i ↦ r * polysphericalCosineOdd N θ i.succ) φ)) := by
  rw [polysphericalOdd]

/-- Zeroth coordinate of `polysphericalOdd N r θ φ`. -/
@[simp]
theorem polysphericalOdd_apply_zero (N : ℕ) (r : ℝ) (θ : Fin N → ℝ) (φ : Fin N → ℝ) :
    polysphericalOdd N r θ φ 0 = r * polysphericalCosineOdd N θ 0 := by
  rw [polysphericalOdd_eq, WithLp.ofLp_toLp, Fin.cons_zero]

/-- Paired even-offset coordinate `(2i + 1)` of `polysphericalOdd N r θ φ`. -/
@[simp]
theorem polysphericalOdd_apply_even (N : ℕ) (r : ℝ) (θ : Fin N → ℝ) (φ : Fin N → ℝ)
    (i : Fin N) :
    polysphericalOdd N r θ φ ⟨2 * i.val + 1, by omega⟩ =
      r * polysphericalCosineOdd N θ i.succ * Real.cos (φ i) := by
  rw [show (⟨2 * i.val + 1, by omega⟩ : Fin (2 * N + 1)) =
    (⟨2 * i.val, by omega⟩ : Fin (2 * N)).succ from Fin.ext rfl,
    polysphericalOdd_eq, WithLp.ofLp_toLp, Fin.cons_succ]
  dsimp [pairPolarVec, pairVec]
  rw [ite_eq_left_iff.mpr (fun h ↦ absurd (two_mul_mod_two i.val) h)]
  have hi : (⟨(2 * i.val) / 2, Nat.div_lt_of_lt_mul (by omega)⟩ : Fin N) = i :=
    Fin.ext (two_mul_div_two i.val)
  have his : (⟨(2 * i.val) / 2 + 1, Nat.succ_lt_succ (Nat.div_lt_of_lt_mul (by omega))⟩ :
      Fin (N + 1)) = i.succ := Fin.ext (congrArg (· + 1) (two_mul_div_two i.val))
  rw [hi, his]

/-- Paired odd-offset coordinate `(2i + 2)` of `polysphericalOdd N r θ φ`. -/
@[simp]
theorem polysphericalOdd_apply_odd (N : ℕ) (r : ℝ) (θ : Fin N → ℝ) (φ : Fin N → ℝ)
    (i : Fin N) :
    polysphericalOdd N r θ φ ⟨2 * i.val + 2, by omega⟩ =
      r * polysphericalCosineOdd N θ i.succ * Real.sin (φ i) := by
  rw [show (⟨2 * i.val + 2, by omega⟩ : Fin (2 * N + 1)) =
    (⟨2 * i.val + 1, by omega⟩ : Fin (2 * N)).succ from Fin.ext rfl,
    polysphericalOdd_eq, WithLp.ofLp_toLp, Fin.cons_succ]
  dsimp [pairPolarVec, pairVec]
  rw [ite_eq_right_iff.mpr (fun h ↦ absurd (two_mul_add_one_mod_two i.val ▸ h) one_ne_zero)]
  have hi : (⟨(2 * i.val + 1) / 2, Nat.div_lt_of_lt_mul (by omega)⟩ : Fin N) = i :=
    Fin.ext (two_mul_add_one_div_two i.val)
  have his : (⟨(2 * i.val + 1) / 2 + 1, Nat.succ_lt_succ (Nat.div_lt_of_lt_mul (by omega))⟩ :
      Fin (N + 1)) = i.succ := Fin.ext (congrArg (· + 1) (two_mul_add_one_div_two i.val))
  rw [hi, his]

/-- Squared Euclidean norm of `polysphericalEven N r θ φ` equals `r ^ 2` for `1 ≤ N`. -/
theorem norm_sq_polysphericalEven {N : ℕ} (hN : 1 ≤ N) (r : ℝ) (θ : Fin (N - 1) → ℝ)
    (φ : Fin N → ℝ) :
    ‖polysphericalEven N r θ φ‖ ^ 2 = r ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, polysphericalEven_eq, inner_pairPolarVec]
  simp_rw [← sq, mul_pow, ← Finset.mul_sum, sum_sq_polysphericalCosineEven hN θ, mul_one]

/-- For `1 ≤ N` and `|r| = 1`, `polysphericalEven N r θ φ` lies on `Metric.sphere 0 1`. -/
theorem polysphericalEven_mem_sphere_of_abs_eq_one {N : ℕ} (hN : 1 ≤ N) {r : ℝ} (hr : |r| = 1)
    (θ : Fin (N - 1) → ℝ) (φ : Fin N → ℝ) :
    polysphericalEven N r θ φ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 * N))) 1 := by
  rw [mem_sphere_zero_iff_norm]
  have hsq : ‖polysphericalEven N r θ φ‖ ^ 2 = 1 := by
    rw [norm_sq_polysphericalEven hN, ← sq_abs, hr, one_pow]
  rcases sq_eq_one_iff.mp hsq with h | h
  · exact h
  · linarith [norm_nonneg (polysphericalEven N r θ φ)]

/-- Unit-radius `polysphericalEven N 1 θ φ` lies on `Metric.sphere 0 1` for `1 ≤ N`. -/
theorem polysphericalEven_mem_sphere {N : ℕ} (hN : 1 ≤ N) (θ : Fin (N - 1) → ℝ)
    (φ : Fin N → ℝ) :
    polysphericalEven N 1 θ φ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 * N))) 1 :=
  polysphericalEven_mem_sphere_of_abs_eq_one hN abs_one θ φ

/-- Squared Euclidean norm of `polysphericalOdd N r θ φ` equals `r ^ 2` for every `N : ℕ`. -/
theorem norm_sq_polysphericalOdd (N : ℕ) (r : ℝ) (θ : Fin N → ℝ) (φ : Fin N → ℝ) :
    ‖polysphericalOdd N r θ φ‖ ^ 2 = r ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, polysphericalOdd_eq, pairPolarVec, inner_finCons_pairVec]
  simp_rw [pair_cos_sin_sq, ← sq, mul_pow, ← Finset.mul_sum, ← mul_add]
  rw [← Fin.sum_univ_succ (f := fun j ↦ polysphericalCosineOdd N θ j ^ 2),
    sum_sq_polysphericalCosineOdd N θ, mul_one]

/-- For `|r| = 1`, `polysphericalOdd N r θ φ` lies on `Metric.sphere 0 1`. -/
theorem polysphericalOdd_mem_sphere_of_abs_eq_one (N : ℕ) {r : ℝ} (hr : |r| = 1)
    (θ : Fin N → ℝ) (φ : Fin N → ℝ) :
    polysphericalOdd N r θ φ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 * N + 1))) 1 := by
  rw [mem_sphere_zero_iff_norm]
  have hsq : ‖polysphericalOdd N r θ φ‖ ^ 2 = 1 := by
    rw [norm_sq_polysphericalOdd, ← sq_abs, hr, one_pow]
  rcases sq_eq_one_iff.mp hsq with h | h
  · exact h
  · linarith [norm_nonneg (polysphericalOdd N r θ φ)]

/-- Unit-radius `polysphericalOdd N 1 θ φ` lies on `Metric.sphere 0 1` for every `N : ℕ`. -/
theorem polysphericalOdd_mem_sphere (N : ℕ) (θ : Fin N → ℝ) (φ : Fin N → ℝ) :
    polysphericalOdd N 1 θ φ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 * N + 1))) 1 :=
  polysphericalOdd_mem_sphere_of_abs_eq_one N abs_one θ φ

/-! ### 3. Coordinate Tangent Vectors and Induced Riemannian Metric Inner Products -/

private def polysphericalCosineEvenDeriv :
    (N : ℕ) → (Fin (N - 1) → ℝ) → Fin (N - 1) → Fin N → ℝ
  | 0, _, a => Fin.elim0 a
  | n + 1, θ, a => hypersphericalDirectionDeriv n θ a

private theorem hasDerivAt_polysphericalCosineEven (N : ℕ) (θ : Fin (N - 1) → ℝ)
    (a : Fin (N - 1)) (i : Fin N) :
    HasDerivAt (fun t ↦ polysphericalCosineEven N (Function.update θ a t) i)
      (polysphericalCosineEvenDeriv N θ a i) (θ a) := by
  cases N with
  | zero => exact Fin.elim0 a
  | succ n => exact hasDerivAt_hypersphericalDirection n θ a i

private lemma toLp_hasDerivAt {d : ℕ} {g : ℝ → Fin d → ℝ} {g' : Fin d → ℝ} {x : ℝ}
    (hg : ∀ k : Fin d, HasDerivAt (fun t ↦ g t k) (g' k) x) :
    HasDerivAt (fun t ↦ WithLp.toLp 2 (g t)) (WithLp.toLp 2 g') x :=
  (EuclideanSpace.equiv (Fin d) ℝ).symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt x
    (hasDerivAt_pi.mpr hg)

private lemma hasDerivAt_pairVec {N : ℕ} {u v : ℝ → Fin N → ℝ} {u' v' : Fin N → ℝ} {x : ℝ}
    (hu : ∀ i, HasDerivAt (fun t ↦ u t i) (u' i) x)
    (hv : ∀ i, HasDerivAt (fun t ↦ v t i) (v' i) x) :
    HasDerivAt (fun t ↦ WithLp.toLp 2 (pairVec (u t) (v t)))
      (WithLp.toLp 2 (pairVec u' v')) x := by
  refine toLp_hasDerivAt fun k ↦ ?_
  dsimp [pairVec]; split_ifs
  · exact hu _
  · exact hv _

private lemma hasDerivAt_pairPolarVec {N : ℕ} {a : ℝ → Fin N → ℝ} {a' : Fin N → ℝ}
    (φ : Fin N → ℝ) {x : ℝ} (ha : ∀ i, HasDerivAt (fun t ↦ a t i) (a' i) x) :
    HasDerivAt (fun t ↦ WithLp.toLp 2 (pairPolarVec (a t) φ))
      (WithLp.toLp 2 (pairPolarVec a' φ)) x :=
  hasDerivAt_pairVec (fun i ↦ (ha i).mul_const _) (fun i ↦ (ha i).mul_const _)

private lemma hasDerivAt_pairAzimVec {N : ℕ} (b : Fin N → ℝ) (φ : Fin N → ℝ) (i₀ : Fin N) :
    HasDerivAt (fun ψ ↦ WithLp.toLp 2 (pairPolarVec b (Function.update φ i₀ ψ)))
      (WithLp.toLp 2 (pairAzimVec b φ i₀)) (φ i₀) := by
  refine hasDerivAt_pairVec (fun i ↦ ?_) (fun i ↦ ?_)
  · by_cases hi : i = i₀
    · subst hi; simpa [mul_comm, mul_left_comm, mul_assoc] using
        (Real.hasDerivAt_cos (φ i)).const_mul (b i)
    · simpa [hi] using hasDerivAt_const (φ i₀) (b i * Real.cos (φ i))
  · by_cases hi : i = i₀
    · subst hi; simpa [mul_comm, mul_left_comm, mul_assoc] using
        (Real.hasDerivAt_sin (φ i)).const_mul (b i)
    · simpa [hi] using hasDerivAt_const (φ i₀) (b i * Real.sin (φ i))

private lemma hasDerivAt_finCons_pairVec {N : ℕ} {f₀ : ℝ → ℝ} {f₀' : ℝ}
    {u v : ℝ → Fin N → ℝ} {u' v' : Fin N → ℝ} {x : ℝ} (h₀ : HasDerivAt f₀ f₀' x)
    (hu : ∀ i, HasDerivAt (fun t ↦ u t i) (u' i) x)
    (hv : ∀ i, HasDerivAt (fun t ↦ v t i) (v' i) x) :
    HasDerivAt (fun t ↦ WithLp.toLp 2 (Fin.cons (α := fun _ ↦ ℝ) (f₀ t) (pairVec (u t) (v t))))
      (WithLp.toLp 2 (Fin.cons (α := fun _ ↦ ℝ) f₀' (pairVec u' v'))) x := by
  refine toLp_hasDerivAt (Fin.cases (by simpa using h₀) fun j ↦ ?_)
  dsimp [Fin.cons, pairVec]; split_ifs
  · exact hu _
  · exact hv _

private lemma hasDerivAt_finCons_pairPolarVec {N : ℕ} {f₀ : ℝ → ℝ} {f₀' : ℝ}
    {a : ℝ → Fin N → ℝ} {a' : Fin N → ℝ} (φ : Fin N → ℝ) {x : ℝ}
    (h₀ : HasDerivAt f₀ f₀' x) (ha : ∀ i, HasDerivAt (fun t ↦ a t i) (a' i) x) :
    HasDerivAt (fun t ↦ WithLp.toLp 2 (Fin.cons (α := fun _ ↦ ℝ) (f₀ t) (pairPolarVec (a t) φ)))
      (WithLp.toLp 2 (Fin.cons (α := fun _ ↦ ℝ) f₀' (pairPolarVec a' φ))) x :=
  hasDerivAt_finCons_pairVec h₀ (fun i ↦ (ha i).mul_const _) (fun i ↦ (ha i).mul_const _)

private lemma hasDerivAt_finCons_pairAzimVec {N : ℕ} (c₀ : ℝ) (b : Fin N → ℝ) (φ : Fin N → ℝ)
    (i₀ : Fin N) :
    HasDerivAt (fun ψ ↦ WithLp.toLp 2 (Fin.cons (α := fun _ ↦ ℝ) c₀
      (pairPolarVec b (Function.update φ i₀ ψ))))
      (WithLp.toLp 2 (Fin.cons (α := fun _ ↦ ℝ) 0 (pairAzimVec b φ i₀))) (φ i₀) := by
  refine hasDerivAt_finCons_pairVec (hasDerivAt_const _ _) (fun i ↦ ?_) (fun i ↦ ?_)
  · by_cases hi : i = i₀
    · subst hi; simpa [mul_comm, mul_left_comm, mul_assoc] using
        (Real.hasDerivAt_cos (φ i)).const_mul (b i)
    · simpa [hi] using hasDerivAt_const (φ i₀) (b i * Real.cos (φ i))
  · by_cases hi : i = i₀
    · subst hi; simpa [mul_comm, mul_left_comm, mul_assoc] using
        (Real.hasDerivAt_sin (φ i)).const_mul (b i)
    · simpa [hi] using hasDerivAt_const (φ i₀) (b i * Real.sin (φ i))

private theorem deriv_polysphericalEven_radial (N : ℕ) (r : ℝ) (θ : Fin (N - 1) → ℝ)
    (φ : Fin N → ℝ) :
    deriv (fun s ↦ polysphericalEven N s θ φ) r =
      WithLp.toLp 2 (pairPolarVec (polysphericalCosineEven N θ) φ) := by
  simp_rw [polysphericalEven_eq]
  exact (hasDerivAt_pairPolarVec φ fun i ↦
    by simpa [one_mul] using (hasDerivAt_id r).mul_const (polysphericalCosineEven N θ i)).deriv

private theorem deriv_polysphericalEven_polar (N : ℕ) (r : ℝ) (θ : Fin (N - 1) → ℝ)
    (φ : Fin N → ℝ) (a : Fin (N - 1)) :
    deriv (fun t ↦ polysphericalEven N r (Function.update θ a t) φ) (θ a) =
      WithLp.toLp 2 (pairPolarVec (fun i ↦ r * polysphericalCosineEvenDeriv N θ a i) φ) := by
  simp_rw [polysphericalEven_eq]
  exact (hasDerivAt_pairPolarVec φ fun i ↦
    (hasDerivAt_polysphericalCosineEven N θ a i).const_mul r).deriv

private theorem deriv_polysphericalEven_azimuth (N : ℕ) (r : ℝ) (θ : Fin (N - 1) → ℝ)
    (φ : Fin N → ℝ) (i : Fin N) :
    deriv (fun ψ ↦ polysphericalEven N r θ (Function.update φ i ψ)) (φ i) =
      WithLp.toLp 2 (pairAzimVec (fun j ↦ r * polysphericalCosineEven N θ j) φ i) := by
  simp_rw [polysphericalEven_eq]
  exact (hasDerivAt_pairAzimVec (fun j ↦ r * polysphericalCosineEven N θ j) φ i).deriv

/-- Radial tangent vector `∂_r Φ` of `polysphericalEven` has unit norm for `1 ≤ N`. -/
theorem norm_sq_deriv_polysphericalEven_radial {N : ℕ} (hN : 1 ≤ N) (r : ℝ)
    (θ : Fin (N - 1) → ℝ) (φ : Fin N → ℝ) :
    ‖deriv (fun s ↦ polysphericalEven N s θ φ) r‖ ^ 2 = 1 := by
  rw [deriv_polysphericalEven_radial, ← real_inner_self_eq_norm_sq, inner_pairPolarVec]
  simp_rw [← sq]; exact sum_sq_polysphericalCosineEven hN θ

/-- Radial-polar orthogonality in even dimension: `⟪∂_r Φ, ∂_{θ a} Φ⟫ = 0`. -/
theorem inner_deriv_polysphericalEven_radial_polar (N : ℕ) (r : ℝ) (θ : Fin (N - 1) → ℝ)
    (φ : Fin N → ℝ) (a : Fin (N - 1)) :
    ⟪deriv (fun s ↦ polysphericalEven N s θ φ) r,
      deriv (fun t ↦ polysphericalEven N r (Function.update θ a t) φ) (θ a)⟫_ℝ = 0 := by
  rw [deriv_polysphericalEven_radial, deriv_polysphericalEven_polar, inner_pairPolarVec]
  cases N with
  | zero => exact Fin.elim0 a
  | succ n =>
      have hsum : (∑ i : Fin (n + 1), polysphericalCosineEven (n + 1) θ i *
          (r * polysphericalCosineEvenDeriv (n + 1) θ a i)) =
          r * ∑ i : Fin (n + 1), hypersphericalDirection n θ i *
            hypersphericalDirectionDeriv n θ a i := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
        dsimp [polysphericalCosineEvenDeriv]; rw [polysphericalCosineEven_succ]; ring
      rw [hsum, sum_dir_mul_deriv_aux, mul_zero]

/-- Radial-azimuthal orthogonality in even dimension: `⟪∂_r Φ, ∂_{φ i} Φ⟫ = 0`. -/
theorem inner_deriv_polysphericalEven_radial_azimuth (N : ℕ) (r : ℝ) (θ : Fin (N - 1) → ℝ)
    (φ : Fin N → ℝ) (i : Fin N) :
    ⟪deriv (fun s ↦ polysphericalEven N s θ φ) r,
      deriv (fun ψ ↦ polysphericalEven N r θ (Function.update φ i ψ)) (φ i)⟫_ℝ = 0 := by
  rw [deriv_polysphericalEven_radial, deriv_polysphericalEven_azimuth,
    inner_pairPolarVec_pairAzimVec]

/-- Polar-polar inner product in even dimension:
`⟪∂_{θ a} Φ, ∂_{θ b} Φ⟫ = if a = b then r² ∏_{c < a} sin²(θ_c) else 0`. -/
theorem inner_deriv_polysphericalEven_polar (N : ℕ) (r : ℝ) (θ : Fin (N - 1) → ℝ)
    (φ : Fin N → ℝ) (a b : Fin (N - 1)) :
    ⟪deriv (fun t ↦ polysphericalEven N r (Function.update θ a t) φ) (θ a),
      deriv (fun t ↦ polysphericalEven N r (Function.update θ b t) φ) (θ b)⟫_ℝ =
      if a = b then r ^ 2 * ∏ c : Fin (N - 1) with c < a, Real.sin (θ c) ^ 2 else 0 := by
  rw [deriv_polysphericalEven_polar, deriv_polysphericalEven_polar, inner_pairPolarVec]
  cases N with
  | zero => exact Fin.elim0 a
  | succ n =>
      dsimp [polysphericalCosineEvenDeriv]; rw [sum_mul_mul_eq]
      by_cases hab : a = b
      · subst hab; simp only [↓reduceIte, ← sq]
        exact congrArg (r ^ 2 * ·) (sum_deriv_sq_aux n θ a)
      · simp only [hab, ↓reduceIte]; rw [sum_deriv_mul_of_ne_aux n θ hab, mul_zero]

/-- Polar-azimuthal orthogonality in even dimension: `⟪∂_{θ a} Φ, ∂_{φ i} Φ⟫ = 0`. -/
theorem inner_deriv_polysphericalEven_polar_azimuth (N : ℕ) (r : ℝ) (θ : Fin (N - 1) → ℝ)
    (φ : Fin N → ℝ) (a : Fin (N - 1)) (i : Fin N) :
    ⟪deriv (fun t ↦ polysphericalEven N r (Function.update θ a t) φ) (θ a),
      deriv (fun ψ ↦ polysphericalEven N r θ (Function.update φ i ψ)) (φ i)⟫_ℝ = 0 := by
  rw [deriv_polysphericalEven_polar, deriv_polysphericalEven_azimuth,
    inner_pairPolarVec_pairAzimVec]

/-- Azimuthal-azimuthal inner product in even dimension:
`⟪∂_{φ i} Φ, ∂_{φ j} Φ⟫ = if i = j then r² μ_i² else 0`. -/
theorem inner_deriv_polysphericalEven_azimuth (N : ℕ) (r : ℝ) (θ : Fin (N - 1) → ℝ)
    (φ : Fin N → ℝ) (i j : Fin N) :
    ⟪deriv (fun ψ ↦ polysphericalEven N r θ (Function.update φ i ψ)) (φ i),
      deriv (fun ψ ↦ polysphericalEven N r θ (Function.update φ j ψ)) (φ j)⟫_ℝ =
      if i = j then r ^ 2 * polysphericalCosineEven N θ i ^ 2 else 0 := by
  rw [deriv_polysphericalEven_azimuth, deriv_polysphericalEven_azimuth, inner_pairAzimVec]
  simp only [mul_pow]

private theorem deriv_polysphericalOdd_radial (N : ℕ) (r : ℝ) (θ : Fin N → ℝ) (φ : Fin N → ℝ) :
    deriv (fun s ↦ polysphericalOdd N s θ φ) r =
      WithLp.toLp 2 (Fin.cons (α := fun _ ↦ ℝ) (polysphericalCosineOdd N θ 0)
        (pairPolarVec (fun i : Fin N ↦ polysphericalCosineOdd N θ i.succ) φ)) := by
  simp_rw [polysphericalOdd_eq]
  exact (hasDerivAt_finCons_pairPolarVec φ
    (by simpa [one_mul] using (hasDerivAt_id r).mul_const (polysphericalCosineOdd N θ 0))
    fun i ↦ by simpa [one_mul] using
      (hasDerivAt_id r).mul_const (polysphericalCosineOdd N θ i.succ)).deriv

private theorem deriv_polysphericalOdd_polar (N : ℕ) (r : ℝ) (θ : Fin N → ℝ) (φ : Fin N → ℝ)
    (a : Fin N) :
    deriv (fun t ↦ polysphericalOdd N r (Function.update θ a t) φ) (θ a) =
      WithLp.toLp 2 (Fin.cons (α := fun _ ↦ ℝ) (r * hypersphericalDirectionDeriv N θ a 0)
        (pairPolarVec (fun i : Fin N ↦ r * hypersphericalDirectionDeriv N θ a i.succ) φ)) := by
  simp_rw [polysphericalOdd_eq, polysphericalCosineOdd]
  exact (hasDerivAt_finCons_pairPolarVec φ
    ((hasDerivAt_hypersphericalDirection N θ a 0).const_mul r)
    fun i ↦ (hasDerivAt_hypersphericalDirection N θ a i.succ).const_mul r).deriv

private theorem deriv_polysphericalOdd_azimuth (N : ℕ) (r : ℝ) (θ : Fin N → ℝ) (φ : Fin N → ℝ)
    (i : Fin N) :
    deriv (fun ψ ↦ polysphericalOdd N r θ (Function.update φ i ψ)) (φ i) =
      WithLp.toLp 2 (Fin.cons (α := fun _ ↦ ℝ) 0
        (pairAzimVec (fun j : Fin N ↦ r * polysphericalCosineOdd N θ j.succ) φ i)) := by
  simp_rw [polysphericalOdd_eq]
  exact (hasDerivAt_finCons_pairAzimVec (r * polysphericalCosineOdd N θ 0)
    (fun j : Fin N ↦ r * polysphericalCosineOdd N θ j.succ) φ i).deriv

/-- Radial tangent vector `∂_r Φ` of `polysphericalOdd` has unit norm for every `N : ℕ`. -/
theorem norm_sq_deriv_polysphericalOdd_radial (N : ℕ) (r : ℝ) (θ : Fin N → ℝ) (φ : Fin N → ℝ) :
    ‖deriv (fun s ↦ polysphericalOdd N s θ φ) r‖ ^ 2 = 1 := by
  rw [deriv_polysphericalOdd_radial, ← real_inner_self_eq_norm_sq, pairPolarVec,
    inner_finCons_pairVec]
  simp_rw [pair_cos_sin_sq, ← sq]
  rw [← Fin.sum_univ_succ (f := fun j ↦ polysphericalCosineOdd N θ j ^ 2)]
  exact sum_sq_polysphericalCosineOdd N θ

/-- Radial-polar orthogonality in odd dimension: `⟪∂_r Φ, ∂_{θ a} Φ⟫ = 0`. -/
theorem inner_deriv_polysphericalOdd_radial_polar (N : ℕ) (r : ℝ) (θ : Fin N → ℝ)
    (φ : Fin N → ℝ) (a : Fin N) :
    ⟪deriv (fun s ↦ polysphericalOdd N s θ φ) r,
      deriv (fun t ↦ polysphericalOdd N r (Function.update θ a t) φ) (θ a)⟫_ℝ = 0 := by
  rw [deriv_polysphericalOdd_radial, deriv_polysphericalOdd_polar, pairPolarVec, pairPolarVec,
    inner_finCons_pairVec]
  simp_rw [pair_cos_sin_sq]
  have hsum : polysphericalCosineOdd N θ 0 * (r * hypersphericalDirectionDeriv N θ a 0) +
      ∑ i : Fin N, polysphericalCosineOdd N θ i.succ *
        (r * hypersphericalDirectionDeriv N θ a i.succ) =
      r * ∑ j : Fin (N + 1),
        hypersphericalDirection N θ j * hypersphericalDirectionDeriv N θ a j := by
    rw [Fin.sum_univ_succ (f := fun j ↦ hypersphericalDirection N θ j *
      hypersphericalDirectionDeriv N θ a j), mul_add, Finset.mul_sum]
    simp only [polysphericalCosineOdd_def]
    congr 1; · ring
    · refine Finset.sum_congr rfl fun _ _ ↦ ?_; ring
  rw [hsum, sum_dir_mul_deriv_aux, mul_zero]

/-- Radial-azimuthal orthogonality in odd dimension: `⟪∂_r Φ, ∂_{φ i} Φ⟫ = 0`. -/
theorem inner_deriv_polysphericalOdd_radial_azimuth (N : ℕ) (r : ℝ) (θ : Fin N → ℝ)
    (φ : Fin N → ℝ) (i : Fin N) :
    ⟪deriv (fun s ↦ polysphericalOdd N s θ φ) r,
      deriv (fun ψ ↦ polysphericalOdd N r θ (Function.update φ i ψ)) (φ i)⟫_ℝ = 0 := by
  rw [deriv_polysphericalOdd_radial, deriv_polysphericalOdd_azimuth, pairPolarVec, pairAzimVec,
    inner_finCons_pairVec]
  have hzero : (∑ j : Fin N, (polysphericalCosineOdd N θ j.succ * Real.cos (φ j) *
      (if j = i then -(r * polysphericalCosineOdd N θ i.succ) * Real.sin (φ i) else 0) +
      polysphericalCosineOdd N θ j.succ * Real.sin (φ j) *
        (if j = i then r * polysphericalCosineOdd N θ i.succ * Real.cos (φ i) else 0))) = 0 := by
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    by_cases hj : j = i
    · subst hj; simp only [↓reduceIte]; ring
    · simp [hj]
  rw [hzero, mul_zero, add_zero]

/-- Polar-polar inner product in odd dimension:
`⟪∂_{θ a} Φ, ∂_{θ b} Φ⟫ = if a = b then r² ∏_{c < a} sin²(θ_c) else 0`. -/
theorem inner_deriv_polysphericalOdd_polar (N : ℕ) (r : ℝ) (θ : Fin N → ℝ) (φ : Fin N → ℝ)
    (a b : Fin N) :
    ⟪deriv (fun t ↦ polysphericalOdd N r (Function.update θ a t) φ) (θ a),
      deriv (fun t ↦ polysphericalOdd N r (Function.update θ b t) φ) (θ b)⟫_ℝ =
      if a = b then r ^ 2 * ∏ c : Fin N with c < a, Real.sin (θ c) ^ 2 else 0 := by
  rw [deriv_polysphericalOdd_polar, deriv_polysphericalOdd_polar, pairPolarVec, pairPolarVec,
    inner_finCons_pairVec]
  simp_rw [pair_cos_sin_sq]
  have hsum :
      r * hypersphericalDirectionDeriv N θ a 0 * (r * hypersphericalDirectionDeriv N θ b 0) +
      ∑ i : Fin N,
        (r * hypersphericalDirectionDeriv N θ a i.succ) *
          (r * hypersphericalDirectionDeriv N θ b i.succ) =
      r ^ 2 * ∑ j : Fin (N + 1),
        hypersphericalDirectionDeriv N θ a j * hypersphericalDirectionDeriv N θ b j := by
    rw [Fin.sum_univ_succ (f := fun j ↦ hypersphericalDirectionDeriv N θ a j *
      hypersphericalDirectionDeriv N θ b j), mul_add, Finset.mul_sum]
    congr 1; · ring
    · refine Finset.sum_congr rfl fun _ _ ↦ ?_; ring
  rw [hsum]
  by_cases hab : a = b
  · subst hab; simp only [↓reduceIte, ← sq]; exact congrArg (r ^ 2 * ·) (sum_deriv_sq_aux N θ a)
  · simp only [hab, ↓reduceIte]; rw [sum_deriv_mul_of_ne_aux N θ hab, mul_zero]

/-- Polar-azimuthal orthogonality in odd dimension: `⟪∂_{θ a} Φ, ∂_{φ i} Φ⟫ = 0`. -/
theorem inner_deriv_polysphericalOdd_polar_azimuth (N : ℕ) (r : ℝ) (θ : Fin N → ℝ)
    (φ : Fin N → ℝ) (a i : Fin N) :
    ⟪deriv (fun t ↦ polysphericalOdd N r (Function.update θ a t) φ) (θ a),
      deriv (fun ψ ↦ polysphericalOdd N r θ (Function.update φ i ψ)) (φ i)⟫_ℝ = 0 := by
  rw [deriv_polysphericalOdd_polar, deriv_polysphericalOdd_azimuth, pairPolarVec, pairAzimVec,
    inner_finCons_pairVec]
  have hzero : (∑ j : Fin N,
      (r * hypersphericalDirectionDeriv N θ a j.succ * Real.cos (φ j) *
        (if j = i then -(r * polysphericalCosineOdd N θ i.succ) * Real.sin (φ i) else 0) +
      r * hypersphericalDirectionDeriv N θ a j.succ * Real.sin (φ j) *
        (if j = i then r * polysphericalCosineOdd N θ i.succ * Real.cos (φ i) else 0))) = 0 := by
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    by_cases hj : j = i
    · subst hj; simp only [↓reduceIte]; ring
    · simp [hj]
  rw [hzero, mul_zero, add_zero]

/-- Azimuthal-azimuthal inner product in odd dimension:
`⟪∂_{φ i} Φ, ∂_{φ j} Φ⟫ = if i = j then r² μ_{i+1}² else 0`. -/
theorem inner_deriv_polysphericalOdd_azimuth (N : ℕ) (r : ℝ) (θ : Fin N → ℝ) (φ : Fin N → ℝ)
    (i j : Fin N) :
    ⟪deriv (fun ψ ↦ polysphericalOdd N r θ (Function.update φ i ψ)) (φ i),
      deriv (fun ψ ↦ polysphericalOdd N r θ (Function.update φ j ψ)) (φ j)⟫_ℝ =
      if i = j then r ^ 2 * polysphericalCosineOdd N θ i.succ ^ 2 else 0 := by
  rw [deriv_polysphericalOdd_azimuth, deriv_polysphericalOdd_azimuth, pairAzimVec, pairAzimVec,
    inner_finCons_pairVec, zero_mul, zero_add]
  by_cases h : i = j
  · subst h; simp only [↓reduceIte]; rw [Finset.sum_eq_single i]
    · simp only [↓reduceIte]
      linear_combination (r * polysphericalCosineOdd N θ i.succ) ^ 2 * Real.cos_sq_add_sin_sq (φ i)
    · intro k _ hk; simp [hk]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  · simp only [h, ↓reduceIte]; refine Finset.sum_eq_zero fun k _ ↦ ?_
    by_cases hk : k = i
    · subst hk; simp [h]
    · simp [hk]

/-! ### 4. Canonical Diagonal Riemannian Metric Tensors and Inverse Metrics -/

/-- Diagonal entries `g_{kk}` of the induced Riemannian metric for `polysphericalEven`. -/
def polysphericalMetricEvenDiag (N : ℕ) (r : ℝ) (θ : Fin (N - 1) → ℝ)
    (k : Fin (2 * N)) : ℝ :=
  if h0 : k.val = 0 then 1
  else if h : k.val < N then
    r ^ 2 * ∏ c : Fin (N - 1) with c.val < k.val - 1, Real.sin (θ c) ^ 2
  else
    have hk := k.isLt
    r ^ 2 * polysphericalCosineEven N θ ⟨k.val - N, by omega⟩ ^ 2

/-- Unfolding formula for `polysphericalMetricEvenDiag`. -/
theorem polysphericalMetricEvenDiag_def (N : ℕ) (r : ℝ) (θ : Fin (N - 1) → ℝ)
    (k : Fin (2 * N)) :
    polysphericalMetricEvenDiag N r θ k =
      if h0 : k.val = 0 then 1
      else if h : k.val < N then
        r ^ 2 * ∏ c : Fin (N - 1) with c.val < k.val - 1, Real.sin (θ c) ^ 2
      else
        have hk := k.isLt
        r ^ 2 * polysphericalCosineEven N θ ⟨k.val - N, by omega⟩ ^ 2 := by
  rfl

/-- Radial entry `g_{00} = 1` of `polysphericalMetricEvenDiag`. -/
@[simp] theorem polysphericalMetricEvenDiag_apply_zero {N : ℕ} (hN : 1 ≤ N) (r : ℝ)
    (θ : Fin (N - 1) → ℝ) :
    polysphericalMetricEvenDiag N r θ ⟨0, by omega⟩ = 1 := by
  simp [polysphericalMetricEvenDiag]

/-- Polar diagonal entry of `polysphericalMetricEvenDiag`. -/
theorem polysphericalMetricEvenDiag_apply_polar {N : ℕ} (r : ℝ) (θ : Fin (N - 1) → ℝ)
    (a : Fin (N - 1)) :
    polysphericalMetricEvenDiag N r θ ⟨a.val + 1, by omega⟩ =
      r ^ 2 * ∏ c : Fin (N - 1) with c.val < a.val, Real.sin (θ c) ^ 2 := by
  dsimp only [polysphericalMetricEvenDiag]
  rw [dite_eq_right (by omega), dite_eq_left (by omega)]
  simp

/-- Azimuthal diagonal entry of `polysphericalMetricEvenDiag`. -/
theorem polysphericalMetricEvenDiag_apply_azim {N : ℕ} (r : ℝ) (θ : Fin (N - 1) → ℝ)
    (i : Fin N) :
    polysphericalMetricEvenDiag N r θ ⟨i.val + N, by omega⟩ =
      r ^ 2 * polysphericalCosineEven N θ i ^ 2 := by
  dsimp only [polysphericalMetricEvenDiag]
  rw [dite_eq_right (by omega), dite_eq_right (by omega)]
  have hidx : (⟨i.val + N - N, by omega⟩ : Fin N) = i := Fin.ext (by simp)
  rw [hidx]

/-- Diagonal entries `g^{kk} = (g_{kk})⁻¹` of the inverse Riemannian metric for
`polysphericalEven`. -/
def polysphericalInvMetricEvenDiag (N : ℕ) (r : ℝ) (θ : Fin (N - 1) → ℝ)
    (k : Fin (2 * N)) : ℝ :=
  (polysphericalMetricEvenDiag N r θ k)⁻¹

/-- Entry formula for `polysphericalInvMetricEvenDiag`. -/
@[simp] theorem polysphericalInvMetricEvenDiag_apply (N : ℕ) (r : ℝ) (θ : Fin (N - 1) → ℝ)
    (k : Fin (2 * N)) :
    polysphericalInvMetricEvenDiag N r θ k = (polysphericalMetricEvenDiag N r θ k)⁻¹ := by
  rfl

/-- Canonical diagonal Riemannian metric matrix `g_{kl}` for `polysphericalEven`. -/
def polysphericalMetricEven (N : ℕ) (r : ℝ) (θ : Fin (N - 1) → ℝ) :
    Matrix (Fin (2 * N)) (Fin (2 * N)) ℝ :=
  Matrix.diagonal (polysphericalMetricEvenDiag N r θ)

/-- Unfolding formula for `polysphericalMetricEven`. -/
theorem polysphericalMetricEven_def (N : ℕ) (r : ℝ) (θ : Fin (N - 1) → ℝ) :
    polysphericalMetricEven N r θ = Matrix.diagonal (polysphericalMetricEvenDiag N r θ) := by
  rfl

/-- Canonical diagonal inverse Riemannian metric matrix `g^{kl}` for `polysphericalEven`. -/
def polysphericalInvMetricEven (N : ℕ) (r : ℝ) (θ : Fin (N - 1) → ℝ) :
    Matrix (Fin (2 * N)) (Fin (2 * N)) ℝ :=
  Matrix.diagonal (polysphericalInvMetricEvenDiag N r θ)

/-- Unfolding formula for `polysphericalInvMetricEven`. -/
theorem polysphericalInvMetricEven_def (N : ℕ) (r : ℝ) (θ : Fin (N - 1) → ℝ) :
    polysphericalInvMetricEven N r θ = Matrix.diagonal (polysphericalInvMetricEvenDiag N r θ) := by
  rfl

/-- Unified `k`-th coordinate tangent vector `∂_k Φ` of `polysphericalEven`. -/
def polysphericalEvenTangent (N : ℕ) (r : ℝ) (θ : Fin (N - 1) → ℝ) (φ : Fin N → ℝ)
    (k : Fin (2 * N)) : EuclideanSpace ℝ (Fin (2 * N)) :=
  if h0 : k.val = 0 then deriv (fun s ↦ polysphericalEven N s θ φ) r
  else if h : k.val < N then
    let a : Fin (N - 1) := ⟨k.val - 1, by omega⟩
    deriv (fun t ↦ polysphericalEven N r (Function.update θ a t) φ) (θ a)
  else
    have hk := k.isLt
    let i : Fin N := ⟨k.val - N, by omega⟩
    deriv (fun ψ ↦ polysphericalEven N r θ (Function.update φ i ψ)) (φ i)

/-- Positivity of diagonal entries `polysphericalMetricEvenDiag` on the even regular locus. -/
theorem polysphericalMetricEvenDiag_pos {N : ℕ} {r : ℝ} {θ : Fin (N - 1) → ℝ}
    (hr : r ≠ 0) (hsin : ∀ a, Real.sin (θ a) ≠ 0) (hcos : ∀ a, Real.cos (θ a) ≠ 0)
    (k : Fin (2 * N)) :
    0 < polysphericalMetricEvenDiag N r θ k := by
  have hk := k.isLt; dsimp [polysphericalMetricEvenDiag]
  split_ifs
  · exact zero_lt_one
  · exact mul_pos (sq_pos_of_ne_zero hr)
      (Finset.prod_pos fun c _ ↦ sq_pos_of_ne_zero (hsin c))
  · exact mul_pos (sq_pos_of_ne_zero hr)
      (sq_pos_of_ne_zero (polysphericalCosineEven_ne_zero θ hsin hcos _))

/-- Diagonal entry inverse identity `g_{kk} * g^{kk} = 1` on the even regular locus. -/
theorem polysphericalMetricEvenDiag_mul_inv {N : ℕ} {r : ℝ} {θ : Fin (N - 1) → ℝ}
    (hr : r ≠ 0) (hsin : ∀ a, Real.sin (θ a) ≠ 0) (hcos : ∀ a, Real.cos (θ a) ≠ 0)
    (k : Fin (2 * N)) :
    polysphericalMetricEvenDiag N r θ k * polysphericalInvMetricEvenDiag N r θ k = 1 := by
  rw [polysphericalInvMetricEvenDiag_apply]
  exact mul_inv_cancel₀ (polysphericalMetricEvenDiag_pos hr hsin hcos k).ne'

private lemma inner_evenTangent_of_le (N : ℕ) (r : ℝ) (θ : Fin (N - 1) → ℝ) (φ : Fin N → ℝ)
    {k l : Fin (2 * N)} (hkl_le : k.val ≤ l.val) :
    ⟪polysphericalEvenTangent N r θ φ k, polysphericalEvenTangent N r θ φ l⟫_ℝ =
      polysphericalMetricEven N r θ k l := by
  have hk := k.isLt; have hl := l.isLt
  rw [polysphericalEvenTangent, polysphericalEvenTangent, polysphericalMetricEven]
  by_cases hkl : k = l
  · subst hkl; simp only [Matrix.diagonal_apply_eq, polysphericalMetricEvenDiag]
    split_ifs with h0 hlt
    · rw [real_inner_self_eq_norm_sq]; exact norm_sq_deriv_polysphericalEven_radial (by omega) r θ φ
    · simpa [fin_prod_lt_val_eq] using inner_deriv_polysphericalEven_polar N r θ φ
        ⟨k.val - 1, by omega⟩ ⟨k.val - 1, by omega⟩
    · simpa using inner_deriv_polysphericalEven_azimuth N r θ φ
        ⟨k.val - N, by omega⟩ ⟨k.val - N, by omega⟩
  · have hlt : k.val < l.val := Nat.lt_of_le_of_ne hkl_le (Fin.val_ne_of_ne hkl)
    simp only [Matrix.diagonal_apply_ne _ hkl]
    split_ifs with hk0 hkn hl0 hln
    · omega
    · exact inner_deriv_polysphericalEven_radial_polar N r θ φ _
    · exact inner_deriv_polysphericalEven_radial_azimuth N r θ φ _
    · omega
    · rw [inner_deriv_polysphericalEven_polar]
      have ha : (⟨k.val - 1, by omega⟩ : Fin (N - 1)) ≠ ⟨l.val - 1, by omega⟩ := by
        simp only [ne_eq, Fin.ext_iff]; omega
      simp [ha]
    · exact inner_deriv_polysphericalEven_polar_azimuth N r θ φ _ _
    · omega
    · omega
    · rw [inner_deriv_polysphericalEven_azimuth]
      have hi : (⟨k.val - N, by omega⟩ : Fin N) ≠ ⟨l.val - N, by omega⟩ := by
        simp only [ne_eq, Fin.ext_iff]; omega
      simp [hi]

/-- Pullback Riemannian metric identity in even dimension:
`⟪∂_k Φ, ∂_l Φ⟫ = (polysphericalMetricEven N r θ) k l`. -/
theorem inner_polysphericalEvenTangent (N : ℕ) (r : ℝ) (θ : Fin (N - 1) → ℝ) (φ : Fin N → ℝ)
    (k l : Fin (2 * N)) :
    ⟪polysphericalEvenTangent N r θ φ k, polysphericalEvenTangent N r θ φ l⟫_ℝ =
      polysphericalMetricEven N r θ k l := by
  rcases le_total k.val l.val with hkl | hlk
  · exact inner_evenTangent_of_le N r θ φ hkl
  · rw [real_inner_comm, polysphericalMetricEven, diagonal_apply_comm]
    exact inner_evenTangent_of_le N r θ φ hlk

/-- Diagonal inverse metric identity `g_{kk} * g^{kk} = 1` on the even regular locus. -/
theorem polysphericalMetricEven_diag_mul_inv (N : ℕ) (r : ℝ) (θ : Fin (N - 1) → ℝ)
    (hr : r ≠ 0) (hsin : ∀ a, Real.sin (θ a) ≠ 0) (hcos : ∀ a, Real.cos (θ a) ≠ 0)
    (k : Fin (2 * N)) :
    polysphericalMetricEven N r θ k k * polysphericalInvMetricEven N r θ k k = 1 := by
  simp only [polysphericalMetricEven, polysphericalInvMetricEven, polysphericalInvMetricEvenDiag,
    Matrix.diagonal_apply_eq]
  exact mul_inv_cancel₀ (polysphericalMetricEvenDiag_pos hr hsin hcos k).ne'

/-- Matrix inverse identity `g * g⁻¹ = 1` on the even regular locus. -/
theorem polysphericalMetricEven_mul_inv (N : ℕ) (r : ℝ) (θ : Fin (N - 1) → ℝ)
    (hr : r ≠ 0) (hsin : ∀ a, Real.sin (θ a) ≠ 0) (hcos : ∀ a, Real.cos (θ a) ≠ 0) :
    polysphericalMetricEven N r θ * polysphericalInvMetricEven N r θ = 1 := by
  rw [polysphericalMetricEven, polysphericalInvMetricEven, Matrix.diagonal_mul_diagonal]
  ext k l; by_cases hkl : k = l
  · subst hkl; simpa [polysphericalInvMetricEvenDiag] using
      mul_inv_cancel₀ (polysphericalMetricEvenDiag_pos hr hsin hcos k).ne'
  · simp [hkl]

/-- Positive definiteness of `polysphericalMetricEven` on the even regular locus. -/
theorem polysphericalMetricEven_posDef (N : ℕ) (r : ℝ) (θ : Fin (N - 1) → ℝ)
    (hr : r ≠ 0) (hsin : ∀ a, Real.sin (θ a) ≠ 0) (hcos : ∀ a, Real.cos (θ a) ≠ 0) :
    (polysphericalMetricEven N r θ).PosDef :=
  Matrix.posDef_diagonal_iff.mpr (polysphericalMetricEvenDiag_pos hr hsin hcos)

/-- Diagonal entries `g_{kk}` of the induced Riemannian metric for `polysphericalOdd`. -/
def polysphericalMetricOddDiag (N : ℕ) (r : ℝ) (θ : Fin N → ℝ) (k : Fin (2 * N + 1)) : ℝ :=
  if h0 : k.val = 0 then 1
  else if h : k.val < N + 1 then
    r ^ 2 * ∏ c : Fin N with c.val < k.val - 1, Real.sin (θ c) ^ 2
  else
    have hk := k.isLt
    r ^ 2 * polysphericalCosineOdd N θ ⟨k.val - (N + 1) + 1, by omega⟩ ^ 2

/-- Unfolding formula for `polysphericalMetricOddDiag`. -/
theorem polysphericalMetricOddDiag_def (N : ℕ) (r : ℝ) (θ : Fin N → ℝ) (k : Fin (2 * N + 1)) :
    polysphericalMetricOddDiag N r θ k =
      if h0 : k.val = 0 then 1
      else if h : k.val < N + 1 then
        r ^ 2 * ∏ c : Fin N with c.val < k.val - 1, Real.sin (θ c) ^ 2
      else
        have hk := k.isLt
        r ^ 2 * polysphericalCosineOdd N θ ⟨k.val - (N + 1) + 1, by omega⟩ ^ 2 := by
  rfl

/-- Radial entry `g_{00} = 1` of `polysphericalMetricOddDiag`. -/
@[simp] theorem polysphericalMetricOddDiag_apply_zero (N : ℕ) (r : ℝ) (θ : Fin N → ℝ) :
    polysphericalMetricOddDiag N r θ 0 = 1 := by
  simp [polysphericalMetricOddDiag]

/-- Polar diagonal entry of `polysphericalMetricOddDiag`. -/
theorem polysphericalMetricOddDiag_apply_polar {N : ℕ} (r : ℝ) (θ : Fin N → ℝ) (a : Fin N) :
    polysphericalMetricOddDiag N r θ ⟨a.val + 1, by omega⟩ =
      r ^ 2 * ∏ c : Fin N with c.val < a.val, Real.sin (θ c) ^ 2 := by
  dsimp only [polysphericalMetricOddDiag]
  rw [dite_eq_right (by omega), dite_eq_left (by omega)]
  simp

/-- Azimuthal diagonal entry of `polysphericalMetricOddDiag`. -/
theorem polysphericalMetricOddDiag_apply_azim {N : ℕ} (r : ℝ) (θ : Fin N → ℝ) (i : Fin N) :
    polysphericalMetricOddDiag N r θ ⟨i.val + (N + 1), by omega⟩ =
      r ^ 2 * polysphericalCosineOdd N θ i.succ ^ 2 := by
  dsimp only [polysphericalMetricOddDiag]
  rw [dite_eq_right (by omega), dite_eq_right (by omega)]
  have hidx : (⟨i.val + (N + 1) - (N + 1) + 1, by omega⟩ : Fin (N + 1)) = i.succ :=
    Fin.ext (by simp)
  rw [hidx]

/-- Diagonal entries `g^{kk} = (g_{kk})⁻¹` of the inverse Riemannian metric for
`polysphericalOdd`. -/
def polysphericalInvMetricOddDiag (N : ℕ) (r : ℝ) (θ : Fin N → ℝ) (k : Fin (2 * N + 1)) : ℝ :=
  (polysphericalMetricOddDiag N r θ k)⁻¹

/-- Entry formula for `polysphericalInvMetricOddDiag`. -/
@[simp] theorem polysphericalInvMetricOddDiag_apply (N : ℕ) (r : ℝ) (θ : Fin N → ℝ)
    (k : Fin (2 * N + 1)) :
    polysphericalInvMetricOddDiag N r θ k = (polysphericalMetricOddDiag N r θ k)⁻¹ := by
  rfl

/-- Canonical diagonal Riemannian metric matrix `g_{kl}` for `polysphericalOdd`. -/
def polysphericalMetricOdd (N : ℕ) (r : ℝ) (θ : Fin N → ℝ) :
    Matrix (Fin (2 * N + 1)) (Fin (2 * N + 1)) ℝ :=
  Matrix.diagonal (polysphericalMetricOddDiag N r θ)

/-- Unfolding formula for `polysphericalMetricOdd`. -/
theorem polysphericalMetricOdd_def (N : ℕ) (r : ℝ) (θ : Fin N → ℝ) :
    polysphericalMetricOdd N r θ = Matrix.diagonal (polysphericalMetricOddDiag N r θ) := by
  rfl

/-- Canonical diagonal inverse Riemannian metric matrix `g^{kl}` for `polysphericalOdd`. -/
def polysphericalInvMetricOdd (N : ℕ) (r : ℝ) (θ : Fin N → ℝ) :
    Matrix (Fin (2 * N + 1)) (Fin (2 * N + 1)) ℝ :=
  Matrix.diagonal (polysphericalInvMetricOddDiag N r θ)

/-- Unfolding formula for `polysphericalInvMetricOdd`. -/
theorem polysphericalInvMetricOdd_def (N : ℕ) (r : ℝ) (θ : Fin N → ℝ) :
    polysphericalInvMetricOdd N r θ = Matrix.diagonal (polysphericalInvMetricOddDiag N r θ) := by
  rfl

/-- Unified `k`-th coordinate tangent vector `∂_k Φ` of `polysphericalOdd`. -/
def polysphericalOddTangent (N : ℕ) (r : ℝ) (θ : Fin N → ℝ) (φ : Fin N → ℝ)
    (k : Fin (2 * N + 1)) : EuclideanSpace ℝ (Fin (2 * N + 1)) :=
  if h0 : k.val = 0 then deriv (fun s ↦ polysphericalOdd N s θ φ) r
  else if h : k.val < N + 1 then
    let a : Fin N := ⟨k.val - 1, by omega⟩
    deriv (fun t ↦ polysphericalOdd N r (Function.update θ a t) φ) (θ a)
  else
    have hk := k.isLt
    let i : Fin N := ⟨k.val - (N + 1), by omega⟩
    deriv (fun ψ ↦ polysphericalOdd N r θ (Function.update φ i ψ)) (φ i)

/-- Positivity of diagonal entries `polysphericalMetricOddDiag` on the odd regular locus. -/
theorem polysphericalMetricOddDiag_pos {N : ℕ} {r : ℝ} {θ : Fin N → ℝ}
    (hr : r ≠ 0) (hsin : ∀ a, Real.sin (θ a) ≠ 0)
    (hcos : ∀ a : Fin N, a.val ≠ 0 → Real.cos (θ a) ≠ 0) (k : Fin (2 * N + 1)) :
    0 < polysphericalMetricOddDiag N r θ k := by
  have hk := k.isLt; dsimp [polysphericalMetricOddDiag]
  split_ifs
  · exact zero_lt_one
  · exact mul_pos (sq_pos_of_ne_zero hr)
      (Finset.prod_pos fun c _ ↦ sq_pos_of_ne_zero (hsin c))
  · rw [show (⟨k.val - (N + 1) + 1, by omega⟩ : Fin (N + 1)) =
      (⟨k.val - (N + 1), by omega⟩ : Fin N).succ from Fin.ext rfl]
    exact mul_pos (sq_pos_of_ne_zero hr)
      (sq_pos_of_ne_zero (polysphericalCosineOdd_succ_ne_zero θ hsin hcos _))

/-- Diagonal entry inverse identity `g_{kk} * g^{kk} = 1` on the odd regular locus. -/
theorem polysphericalMetricOddDiag_mul_inv {N : ℕ} {r : ℝ} {θ : Fin N → ℝ}
    (hr : r ≠ 0) (hsin : ∀ a, Real.sin (θ a) ≠ 0)
    (hcos : ∀ a : Fin N, a.val ≠ 0 → Real.cos (θ a) ≠ 0) (k : Fin (2 * N + 1)) :
    polysphericalMetricOddDiag N r θ k * polysphericalInvMetricOddDiag N r θ k = 1 := by
  rw [polysphericalInvMetricOddDiag_apply]
  exact mul_inv_cancel₀ (polysphericalMetricOddDiag_pos hr hsin hcos k).ne'

private lemma inner_oddTangent_of_le (N : ℕ) (r : ℝ) (θ : Fin N → ℝ) (φ : Fin N → ℝ)
    {k l : Fin (2 * N + 1)} (hkl_le : k.val ≤ l.val) :
    ⟪polysphericalOddTangent N r θ φ k, polysphericalOddTangent N r θ φ l⟫_ℝ =
      polysphericalMetricOdd N r θ k l := by
  have hk := k.isLt; have hl := l.isLt
  rw [polysphericalOddTangent, polysphericalOddTangent, polysphericalMetricOdd]
  by_cases hkl : k = l
  · subst hkl; simp only [Matrix.diagonal_apply_eq, polysphericalMetricOddDiag]
    split_ifs with h0 hlt
    · rw [real_inner_self_eq_norm_sq]; exact norm_sq_deriv_polysphericalOdd_radial N r θ φ
    · simpa [fin_prod_lt_val_eq] using inner_deriv_polysphericalOdd_polar N r θ φ
        ⟨k.val - 1, by omega⟩ ⟨k.val - 1, by omega⟩
    · simpa [Fin.succ] using inner_deriv_polysphericalOdd_azimuth N r θ φ
        ⟨k.val - (N + 1), by omega⟩ ⟨k.val - (N + 1), by omega⟩
  · have hlt : k.val < l.val := Nat.lt_of_le_of_ne hkl_le (Fin.val_ne_of_ne hkl)
    simp only [Matrix.diagonal_apply_ne _ hkl]
    split_ifs with hk0 hkn hl0 hln
    · omega
    · exact inner_deriv_polysphericalOdd_radial_polar N r θ φ _
    · exact inner_deriv_polysphericalOdd_radial_azimuth N r θ φ _
    · omega
    · rw [inner_deriv_polysphericalOdd_polar]
      have ha : (⟨k.val - 1, by omega⟩ : Fin N) ≠ ⟨l.val - 1, by omega⟩ := by
        simp only [ne_eq, Fin.ext_iff]; omega
      simp [ha]
    · exact inner_deriv_polysphericalOdd_polar_azimuth N r θ φ _ _
    · omega
    · omega
    · rw [inner_deriv_polysphericalOdd_azimuth]
      have hi : (⟨k.val - (N + 1), by omega⟩ : Fin N) ≠ ⟨l.val - (N + 1), by omega⟩ := by
        simp only [ne_eq, Fin.ext_iff]; omega
      simp [hi]

/-- Pullback Riemannian metric identity in odd dimension:
`⟪∂_k Φ, ∂_l Φ⟫ = (polysphericalMetricOdd N r θ) k l`. -/
theorem inner_polysphericalOddTangent (N : ℕ) (r : ℝ) (θ : Fin N → ℝ) (φ : Fin N → ℝ)
    (k l : Fin (2 * N + 1)) :
    ⟪polysphericalOddTangent N r θ φ k, polysphericalOddTangent N r θ φ l⟫_ℝ =
      polysphericalMetricOdd N r θ k l := by
  rcases le_total k.val l.val with hkl | hlk
  · exact inner_oddTangent_of_le N r θ φ hkl
  · rw [real_inner_comm, polysphericalMetricOdd, diagonal_apply_comm]
    exact inner_oddTangent_of_le N r θ φ hlk

/-- Diagonal inverse metric identity `g_{kk} * g^{kk} = 1` on the odd regular locus. -/
theorem polysphericalMetricOdd_diag_mul_inv (N : ℕ) (r : ℝ) (θ : Fin N → ℝ)
    (hr : r ≠ 0) (hsin : ∀ a, Real.sin (θ a) ≠ 0)
    (hcos : ∀ a : Fin N, a.val ≠ 0 → Real.cos (θ a) ≠ 0) (k : Fin (2 * N + 1)) :
    polysphericalMetricOdd N r θ k k * polysphericalInvMetricOdd N r θ k k = 1 := by
  simp only [polysphericalMetricOdd, polysphericalInvMetricOdd, polysphericalInvMetricOddDiag,
    Matrix.diagonal_apply_eq]
  exact mul_inv_cancel₀ (polysphericalMetricOddDiag_pos hr hsin hcos k).ne'

/-- Matrix inverse identity `g * g⁻¹ = 1` on the odd regular locus. -/
theorem polysphericalMetricOdd_mul_inv (N : ℕ) (r : ℝ) (θ : Fin N → ℝ)
    (hr : r ≠ 0) (hsin : ∀ a, Real.sin (θ a) ≠ 0)
    (hcos : ∀ a : Fin N, a.val ≠ 0 → Real.cos (θ a) ≠ 0) :
    polysphericalMetricOdd N r θ * polysphericalInvMetricOdd N r θ = 1 := by
  rw [polysphericalMetricOdd, polysphericalInvMetricOdd, Matrix.diagonal_mul_diagonal]
  ext k l; by_cases hkl : k = l
  · subst hkl; simpa [polysphericalInvMetricOddDiag] using
      mul_inv_cancel₀ (polysphericalMetricOddDiag_pos hr hsin hcos k).ne'
  · simp [hkl]

/-- Positive definiteness of `polysphericalMetricOdd` on the odd regular locus. -/
theorem polysphericalMetricOdd_posDef (N : ℕ) (r : ℝ) (θ : Fin N → ℝ)
    (hr : r ≠ 0) (hsin : ∀ a, Real.sin (θ a) ≠ 0)
    (hcos : ∀ a : Fin N, a.val ≠ 0 → Real.cos (θ a) ≠ 0) :
    (polysphericalMetricOdd N r θ).PosDef :=
  Matrix.posDef_diagonal_iff.mpr (polysphericalMetricOddDiag_pos hr hsin hcos)

end Geometry.Polyspherical

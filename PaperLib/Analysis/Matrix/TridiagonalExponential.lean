/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Matrix.Mul

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import TauCeti.Analysis.Matrix.Normed
import TauCeti.Analysis.Normed.Algebra.MatrixExponential

/-!
# Tridiagonal Matrix Exponentials, Cole–Hopf HJB Linearization, and Planar Monotonicity

This module develops reusable real-analytic and matrix-exponential infrastructure for finite
tridiagonal birth–death generators, logarithmic Cole–Hopf linearization of nonlinear
Hamilton–Jacobi–Bellman (HJB) equations with exponential-tilt Legendre–Fenchel controls, and
closed-form hyperbolic formulas and parametric monotonicity for `2 × 2` birth–death systems:

1. **Entrywise-nonnegative matrix exponentials**: `Matrix.pow_nonneg_of_nonneg`,
   `Matrix.exp_smul_nonneg_of_nonneg`, `Matrix.one_le_exp_smul_diag_of_nonneg`,
   `Matrix.one_le_exp_smul_mulVec_ones_of_nonneg`, and `Matrix.pos_exp_smul_mulVec_ones_of_nonneg`.
2. **Backward time-to-maturity differentiation**: `Matrix.exp_sub_self_smul_mulVec` and
   `Matrix.hasDerivAt_exp_sub_smul_mulVec`.
3. **Tridiagonal birth–death generators**: `Matrix.tridiagGenerator` (with `_def`, `_apply`,
   `_castSucc_succ`, `_succ_castSucc`, and `_diag` API), `Matrix.tridiagGenerator_nonneg`,
   `Matrix.tridiagGenerator_mulVec`, and `Matrix.hasDerivAt_exp_sub_smul_tridiagGenerator_mulVec`.
4. **Exponential-tilt Legendre–Fenchel optimization**: `Real.expTiltObj`, `Real.expTiltOpt`,
   `Real.expTiltObj_opt`, `Real.expTiltObj_le`, `Real.expTiltObj_eq_iff`, and
   `Real.iSup_expTiltObj`.
5. **Cole–Hopf logarithmic HJB linearization**: `Real.coleHopfLogValue`,
   `Real.coleHopfLogValue_sub_eq`, `Real.exp_mul_coleHopfLogValue_sub`,
   `Matrix.hasDerivAt_coleHopfLogValue_exp_sub_smul`, and `Matrix.coleHopf_tridiag_hjb`.
6. **Closed-form `2 × 2` tridiagonal exponential and parametric monotonicity**:
   `Matrix.tridiagGenerator_finTwo_sq`, `Matrix.exp_smul_tridiagGenerator_finTwo`,
   `Matrix.exp_smul_tridiagGenerator_finTwo_apply`,
   `Matrix.exp_smul_tridiagGenerator_finTwo_apply_zero`,
   `Matrix.exp_smul_tridiagGenerator_finTwo_apply_one`,
   `Matrix.strictMono_ratio_exp_sub_smul_tridiagGenerator_finTwo`,
   `Matrix.hasDerivAt_log_exp_smul_tridiagGenerator_finTwo_zero`,
   `Matrix.hasDerivAt_deriv_log_exp_smul_tridiagGenerator_finTwo_zero`, and
   `Matrix.second_deriv_log_w0_pos`.

## Main declarations

* `Matrix.pow_nonneg_of_nonneg`, `Matrix.exp_smul_nonneg_of_nonneg`,
  `Matrix.one_le_exp_smul_diag_of_nonneg`, `Matrix.one_le_exp_smul_mulVec_ones_of_nonneg`,
  `Matrix.pos_exp_smul_mulVec_ones_of_nonneg`
* `Matrix.exp_sub_self_smul_mulVec`, `Matrix.hasDerivAt_exp_sub_smul_mulVec`
* `Matrix.tridiagGenerator`, `Matrix.tridiagGenerator_def`, `Matrix.tridiagGenerator_apply`,
  `Matrix.tridiagGenerator_nonneg`, `Matrix.tridiagGenerator_mulVec`,
  `Matrix.hasDerivAt_exp_sub_smul_tridiagGenerator_mulVec`
* `Real.expTiltObj`, `Real.expTiltObj_def`, `Real.expTiltObj_apply`, `Real.expTiltOpt`,
  `Real.expTiltOpt_def`, `Real.expTiltOpt_apply`, `Real.expTiltObj_opt`, `Real.expTiltObj_le`,
  `Real.expTiltObj_eq_iff`, `Real.iSup_expTiltObj`
* `Real.coleHopfLogValue`, `Real.coleHopfLogValue_def`, `Real.coleHopfLogValue_apply`,
  `Real.coleHopfLogValue_sub_eq`, `Real.exp_mul_coleHopfLogValue_sub`,
  `Matrix.hasDerivAt_coleHopfLogValue_exp_sub_smul`, `Matrix.coleHopf_tridiag_hjb`
* `Matrix.tridiagGenerator_finTwo_sq`, `Matrix.exp_smul_tridiagGenerator_finTwo`,
  `Matrix.exp_smul_tridiagGenerator_finTwo_apply`,
  `Matrix.exp_smul_tridiagGenerator_finTwo_apply_zero`,
  `Matrix.exp_smul_tridiagGenerator_finTwo_apply_one`,
  `Matrix.strictMono_ratio_exp_sub_smul_tridiagGenerator_finTwo`,
  `Matrix.hasDerivAt_log_exp_smul_tridiagGenerator_finTwo_zero`,
  `Matrix.hasDerivAt_deriv_log_exp_smul_tridiagGenerator_finTwo_zero`,
  `Matrix.second_deriv_log_w0_pos`

## References

* Leonardo Baggiani, Martin Herdegen, Leandro Sanchez-Betancourt, *Competition between DEXs
  through Dynamic Fees*, arXiv:2603.09669 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open scoped BigOperators Matrix

namespace Matrix

/-! ### 1. Entrywise-Nonnegative Matrix Exponentials -/

section NonnegExp

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Every nonnegative integer power of an entrywise-nonnegative real square matrix is entrywise
nonnegative. -/
theorem pow_nonneg_of_nonneg {A : Matrix n n ℝ} (hA : ∀ i j, 0 ≤ A i j)
    (k : ℕ) (i j : n) : 0 ≤ (A ^ k) i j := by
  induction k generalizing i j with
  | zero =>
    rw [pow_zero, Matrix.one_apply]
    split_ifs <;> norm_num
  | succ k ih =>
    rw [pow_succ, Matrix.mul_apply]
    exact Finset.sum_nonneg fun m _ ↦ mul_nonneg (ih i m) (hA m j)

/-- For an entrywise-nonnegative real square matrix `A` and a nonnegative scalar `τ`, the scaled
matrix exponential `NormedSpace.exp (τ • A)` is entrywise nonnegative. -/
theorem exp_smul_nonneg_of_nonneg {A : Matrix n n ℝ} (hA : ∀ i j, 0 ≤ A i j)
    {τ : ℝ} (hτ : 0 ≤ τ) (i j : n) : 0 ≤ (NormedSpace.exp (τ • A)) i j := by
  have hsum := Matrix.exp_series_hasSum_exp_apply (τ • A) i j
  refine hsum.nonneg fun k ↦ ?_
  rw [Rat.smul_def]
  exact mul_nonneg (by positivity)
    (pow_nonneg_of_nonneg (fun r s ↦ mul_nonneg hτ (hA r s)) k i j)

/-- For an entrywise-nonnegative real square matrix `A` and `0 ≤ τ`, every diagonal entry of
`NormedSpace.exp (τ • A)` is at least `1`. -/
theorem one_le_exp_smul_diag_of_nonneg {A : Matrix n n ℝ} (hA : ∀ i j, 0 ≤ A i j)
    {τ : ℝ} (hτ : 0 ≤ τ) (i : n) : 1 ≤ (NormedSpace.exp (τ • A)) i i := by
  have hsum := Matrix.exp_series_hasSum_exp_apply (τ • A) i i
  have hle := hsum.summable.le_tsum 0 (fun k _ ↦ by
    rw [Rat.smul_def]
    exact mul_nonneg (by positivity)
      (pow_nonneg_of_nonneg (fun r s ↦ mul_nonneg hτ (hA r s)) k i i))
  rw [hsum.tsum_eq] at hle
  simpa using hle

/-- For an entrywise-nonnegative real square matrix `A` and `0 ≤ τ`, every entry of
`NormedSpace.exp (τ • A) *ᵥ (fun _ ↦ 1)` is at least `1`. -/
theorem one_le_exp_smul_mulVec_ones_of_nonneg {A : Matrix n n ℝ} (hA : ∀ i j, 0 ≤ A i j)
    {τ : ℝ} (hτ : 0 ≤ τ) (i : n) :
    1 ≤ (NormedSpace.exp (τ • A) *ᵥ (fun _ : n ↦ (1 : ℝ))) i := by
  change 1 ≤ ∑ j : n, (NormedSpace.exp (τ • A)) i j * 1
  simp only [mul_one]
  calc
    (1 : ℝ) ≤ (NormedSpace.exp (τ • A)) i i := one_le_exp_smul_diag_of_nonneg hA hτ i
    _ ≤ ∑ j : n, (NormedSpace.exp (τ • A)) i j :=
      Finset.single_le_sum (fun j _ ↦ exp_smul_nonneg_of_nonneg hA hτ i j) (Finset.mem_univ i)

/-- For an entrywise-nonnegative real square matrix `A` and `0 ≤ τ`, every entry of
`NormedSpace.exp (τ • A) *ᵥ (fun _ ↦ 1)` is strictly positive. -/
theorem pos_exp_smul_mulVec_ones_of_nonneg {A : Matrix n n ℝ} (hA : ∀ i j, 0 ≤ A i j)
    {τ : ℝ} (hτ : 0 ≤ τ) (i : n) :
    0 < (NormedSpace.exp (τ • A) *ᵥ (fun _ : n ↦ (1 : ℝ))) i :=
  lt_of_lt_of_le zero_lt_one (one_le_exp_smul_mulVec_ones_of_nonneg hA hτ i)

end NonnegExp

/-! ### 2. Backward Time-to-Maturity Differentiation -/

section BackwardDeriv

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- At terminal time `t = T`, the backward matrix-exponential action
`NormedSpace.exp ((T - T) • A) *ᵥ v₀` reduces entrywise to `v₀`. -/
theorem exp_sub_self_smul_mulVec (A : Matrix n n ℝ) (v₀ : n → ℝ) (T : ℝ) (i : n) :
    (NormedSpace.exp ((T - T) • A) *ᵥ v₀) i = v₀ i := by
  simp

/-- For any real square matrix `A`, vector `v₀`, and terminal time `T`, the map
`u ↦ (NormedSpace.exp ((T - u) • A) *ᵥ v₀) i` is differentiable at every `t : ℝ` with
derivative `-(∑ j : n, A i j * (NormedSpace.exp ((T - t) • A) *ᵥ v₀) j)`. -/
theorem hasDerivAt_exp_sub_smul_mulVec (A : Matrix n n ℝ) (v₀ : n → ℝ) (T t : ℝ) (i : n) :
    HasDerivAt (fun u : ℝ ↦ (NormedSpace.exp ((T - u) • A) *ᵥ v₀) i)
      (-(∑ j : n, A i j * (NormedSpace.exp ((T - t) • A) *ᵥ v₀) j)) t := by
  open scoped Matrix.Norms.Operator in
  have hsub : HasDerivAt (fun u : ℝ ↦ T - u) (-1 : ℝ) t := by
    convert (hasDerivAt_const t T).sub (hasDerivAt_id t) using 1
    · ext u
      simp
    · norm_num
  have hexp : HasDerivAt (fun τ : ℝ ↦ NormedSpace.exp (τ • A))
      (A * NormedSpace.exp ((T - t) • A)) (T - t) :=
    hasDerivAt_exp_smul_const' A (T - t)
  have hcomp : HasDerivAt (fun u : ℝ ↦ NormedSpace.exp ((T - u) • A))
      ((-1 : ℝ) • (A * NormedSpace.exp ((T - t) • A))) t :=
    hexp.scomp t hsub
  let L : Matrix n n ℝ →ₗ[ℝ] ℝ :=
    { toFun := fun M ↦ (M *ᵥ v₀) i
      map_add' := fun M N ↦ by simp [Matrix.add_mulVec]
      map_smul' := fun c M ↦ by simp [Matrix.smul_mulVec] }
  have hL : HasDerivAt (fun u : ℝ ↦ L (NormedSpace.exp ((T - u) • A)))
      (L ((-1 : ℝ) • (A * NormedSpace.exp ((T - t) • A)))) t :=
    L.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t hcomp
  convert hL using 1
  simp only [L, LinearMap.coe_mk, AddHom.coe_mk, Matrix.smul_mulVec, Pi.smul_apply,
    smul_eq_mul, neg_one_mul, ← Matrix.mulVec_mulVec]
  rfl

end BackwardDeriv

/-! ### 3. Tridiagonal Birth–Death Generators -/

section TridiagGenerator

/-- Tridiagonal birth–death generator matrix on `Fin (m + 1)` with superdiagonal rates
`α : Fin m → ℝ` at `(k, k + 1)`, subdiagonal rates `β : Fin m → ℝ` at `(k + 1, k)`, and zero
elsewhere. -/
def tridiagGenerator {m : ℕ} (α β : Fin m → ℝ) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
  Matrix.of fun i j : Fin (m + 1) ↦
    if hij : j.val = i.val + 1 then α ⟨i.val, by omega⟩
    else if hji : i.val = j.val + 1 then β ⟨j.val, by omega⟩
    else 0

/-- Definitional unfolding of `Matrix.tridiagGenerator`. -/
theorem tridiagGenerator_def {m : ℕ} (α β : Fin m → ℝ) :
    tridiagGenerator α β =
      Matrix.of fun i j : Fin (m + 1) ↦
        if hij : j.val = i.val + 1 then α ⟨i.val, by omega⟩
        else if hji : i.val = j.val + 1 then β ⟨j.val, by omega⟩
        else 0 :=
  rfl

/-- Entrywise evaluation of `Matrix.tridiagGenerator`. -/
@[simp, grind =]
theorem tridiagGenerator_apply {m : ℕ} (α β : Fin m → ℝ) (i j : Fin (m + 1)) :
    tridiagGenerator α β i j =
      if hij : j.val = i.val + 1 then α ⟨i.val, by omega⟩
      else if hji : i.val = j.val + 1 then β ⟨j.val, by omega⟩
      else 0 :=
  rfl

/-- Superdiagonal entry `(k.castSucc, k.succ)` of `Matrix.tridiagGenerator`. -/
theorem tridiagGenerator_castSucc_succ {m : ℕ} (α β : Fin m → ℝ) (k : Fin m) :
    tridiagGenerator α β k.castSucc k.succ = α k := by
  simp [Fin.val_castSucc]

/-- Subdiagonal entry `(k.succ, k.castSucc)` of `Matrix.tridiagGenerator`. -/
theorem tridiagGenerator_succ_castSucc {m : ℕ} (α β : Fin m → ℝ) (k : Fin m) :
    tridiagGenerator α β k.succ k.castSucc = β k := by
  rw [tridiagGenerator_apply,
    dite_eq_right (by simp [Fin.val_castSucc]; omega),
    dite_eq_left (by simp [Fin.val_castSucc])]
  simp [Fin.val_castSucc]

/-- Diagonal entry `(i, i)` of `Matrix.tridiagGenerator`. -/
theorem tridiagGenerator_diag {m : ℕ} (α β : Fin m → ℝ) (i : Fin (m + 1)) :
    tridiagGenerator α β i i = 0 := by
  rw [tridiagGenerator_apply, dite_eq_right (by omega), dite_eq_right (by omega)]

/-- If the birth rates `α` and death rates `β` are entrywise nonnegative, then
`Matrix.tridiagGenerator α β` is entrywise nonnegative. -/
theorem tridiagGenerator_nonneg {m : ℕ} {α β : Fin m → ℝ}
    (hα : ∀ k, 0 ≤ α k) (hβ : ∀ k, 0 ≤ β k) (i j : Fin (m + 1)) :
    0 ≤ tridiagGenerator α β i j := by
  rw [tridiagGenerator_apply]
  split_ifs
  · exact hα _
  · exact hβ _
  · exact le_rfl

/-- Action of `Matrix.tridiagGenerator α β` on a vector `w : Fin (m + 1) → ℝ`. -/
theorem tridiagGenerator_mulVec {m : ℕ} (α β : Fin m → ℝ)
    (w : Fin (m + 1) → ℝ) (i : Fin (m + 1)) :
    (tridiagGenerator α β *ᵥ w) i =
      (if hup : i.val < m then α ⟨i.val, hup⟩ * w ⟨i.val + 1, by omega⟩ else 0) +
      (if hdn : 0 < i.val then β ⟨i.val - 1, by omega⟩ * w ⟨i.val - 1, by omega⟩ else 0) := by
  change ∑ j : Fin (m + 1), tridiagGenerator α β i j * w j = _
  have hterm : ∀ j : Fin (m + 1),
      tridiagGenerator α β i j * w j =
        (if hij : j.val = i.val + 1 then α ⟨i.val, by omega⟩ * w j else 0) +
        (if hji : i.val = j.val + 1 then β ⟨j.val, by omega⟩ * w j else 0) := by
    intro j
    rw [tridiagGenerator_apply]
    split_ifs <;> first | omega | ring
  simp_rw [hterm, Finset.sum_add_distrib]
  congr 1
  · by_cases hup : i.val < m
    · rw [dite_eq_left hup, Finset.sum_eq_single (⟨i.val + 1, by omega⟩ : Fin (m + 1))]
      · rw [dite_eq_left rfl]
      · intro j _ hne
        have hj : j.val ≠ i.val + 1 := fun h ↦ hne (Fin.ext h)
        exact dite_eq_right hj
      · intro hmem
        exact (hmem (Finset.mem_univ _)).elim
    · rw [dite_eq_right hup]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hj : j.val ≠ i.val + 1 := by omega
      exact dite_eq_right hj
  · by_cases hdn : 0 < i.val
    · rw [dite_eq_left hdn, Finset.sum_eq_single (⟨i.val - 1, by omega⟩ : Fin (m + 1))]
      · rw [dite_eq_left (by simp; omega)]
      · intro j _ hne
        have hj : i.val ≠ j.val + 1 := fun h ↦ hne (Fin.ext (by dsimp; omega))
        exact dite_eq_right hj
      · intro hmem
        exact (hmem (Finset.mem_univ _)).elim
    · rw [dite_eq_right hdn]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hj : i.val ≠ j.val + 1 := by omega
      exact dite_eq_right hj

/-- Backward Kolmogorov ordinary differential equation for the tridiagonal birth–death generator
acting on the all-ones vector. -/
theorem hasDerivAt_exp_sub_smul_tridiagGenerator_mulVec {m : ℕ} (α β : Fin m → ℝ)
    (T t : ℝ) (i : Fin (m + 1)) :
    HasDerivAt
      (fun u : ℝ ↦ (NormedSpace.exp ((T - u) • tridiagGenerator α β) *ᵥ (fun _ ↦ 1)) i)
      (-((if hup : i.val < m then
            α ⟨i.val, hup⟩ *
              (NormedSpace.exp ((T - t) • tridiagGenerator α β) *ᵥ (fun _ ↦ 1))
                ⟨i.val + 1, by omega⟩
          else 0) +
         (if hdn : 0 < i.val then
            β ⟨i.val - 1, by omega⟩ *
              (NormedSpace.exp ((T - t) • tridiagGenerator α β) *ᵥ (fun _ ↦ 1))
                ⟨i.val - 1, by omega⟩
          else 0))) t := by
  have h := hasDerivAt_exp_sub_smul_mulVec (tridiagGenerator α β) (fun _ ↦ 1) T t i
  convert h using 1
  rw [← tridiagGenerator_mulVec α β
    (NormedSpace.exp ((T - t) • tridiagGenerator α β) *ᵥ (fun _ ↦ 1)) i]
  rfl

end TridiagGenerator

end Matrix

/-! ### 4. Exponential-Tilt Legendre–Fenchel Optimization -/

namespace Real

section ExpTilt

/-- Exponentially tilted linear objective `C * Real.exp (-k * scale * f) * (scale * f + δu)`
arising in exponential-intensity stochastic control. -/
def expTiltObj (C k scale δu f : ℝ) : ℝ :=
  C * Real.exp (-k * scale * f) * (scale * f + δu)

/-- Definitional unfolding of `Real.expTiltObj`. -/
theorem expTiltObj_def (C k scale δu f : ℝ) :
    expTiltObj C k scale δu f =
      C * Real.exp (-k * scale * f) * (scale * f + δu) :=
  rfl

/-- Simp/grind evaluation lemma for `Real.expTiltObj`. -/
@[simp, grind =]
theorem expTiltObj_apply (C k scale δu f : ℝ) :
    expTiltObj C k scale δu f =
      C * Real.exp (-k * scale * f) * (scale * f + δu) :=
  rfl

/-- Optimal feedback control `(1 - k * δu) / (k * scale)` maximizing `Real.expTiltObj`. -/
def expTiltOpt (k scale δu : ℝ) : ℝ :=
  (1 - k * δu) / (k * scale)

/-- Definitional unfolding of `Real.expTiltOpt`. -/
theorem expTiltOpt_def (k scale δu : ℝ) :
    expTiltOpt k scale δu = (1 - k * δu) / (k * scale) :=
  rfl

/-- Simp/grind evaluation lemma for `Real.expTiltOpt`. -/
@[simp, grind =]
theorem expTiltOpt_apply (k scale δu : ℝ) :
    expTiltOpt k scale δu = (1 - k * δu) / (k * scale) :=
  rfl

/-- Evaluation of `Real.expTiltObj` at `Real.expTiltOpt k scale δu`. -/
theorem expTiltObj_opt (C : ℝ) {k scale : ℝ} (hk : k ≠ 0) (hscale : scale ≠ 0) (δu : ℝ) :
    expTiltObj C k scale δu (expTiltOpt k scale δu) = (C / k) * Real.exp (k * δu - 1) := by
  rw [expTiltObj_apply, expTiltOpt_apply]
  have h1 : -k * scale * ((1 - k * δu) / (k * scale)) = k * δu - 1 := by
    field_simp
    ring
  have h2 : scale * ((1 - k * δu) / (k * scale)) + δu = 1 / k := by
    field_simp
    ring
  rw [h1, h2]
  ring

/-- Global Legendre–Fenchel upper bound on `Real.expTiltObj`: for `0 ≤ C` and `0 < k`,
`expTiltObj C k scale δu f ≤ (C / k) * Real.exp (k * δu - 1)` for all `f : ℝ`. -/
theorem expTiltObj_le {C k : ℝ} (hC : 0 ≤ C) (hk : 0 < k) (scale δu f : ℝ) :
    expTiltObj C k scale δu f ≤ (C / k) * Real.exp (k * δu - 1) := by
  rw [expTiltObj_apply]
  have hk0 : k ≠ 0 := hk.ne'
  have hbound : k * (scale * f + δu) ≤ Real.exp (k * (scale * f + δu) - 1) := by
    have h := Real.add_one_le_exp (k * (scale * f + δu) - 1)
    linarith
  have hfac : 0 ≤ (C / k) * Real.exp (-k * scale * f) := by positivity
  calc
    C * Real.exp (-k * scale * f) * (scale * f + δu)
      = (C / k) * Real.exp (-k * scale * f) * (k * (scale * f + δu)) := by
          field_simp
    _ ≤ (C / k) * Real.exp (-k * scale * f) * Real.exp (k * (scale * f + δu) - 1) :=
          mul_le_mul_of_nonneg_left hbound hfac
    _ = (C / k) * (Real.exp (-k * scale * f) * Real.exp (k * (scale * f + δu) - 1)) := by
          ring
    _ = (C / k) * Real.exp (k * δu - 1) := by
          rw [← Real.exp_add]
          ring_nf

/-- Uniqueness of the maximizer for `Real.expTiltObj`: when `0 < C`, `0 < k`, and `scale ≠ 0`,
`expTiltObj C k scale δu f = (C / k) * Real.exp (k * δu - 1)` if and only if
`f = Real.expTiltOpt k scale δu`. -/
theorem expTiltObj_eq_iff {C k scale : ℝ} (hC : 0 < C) (hk : 0 < k) (hscale : scale ≠ 0)
    (δu f : ℝ) :
    expTiltObj C k scale δu f = (C / k) * Real.exp (k * δu - 1) ↔
      f = expTiltOpt k scale δu := by
  refine ⟨fun heq ↦ ?_, fun hopt ↦ hopt ▸ expTiltObj_opt C hk.ne' hscale δu⟩
  by_contra hne
  have hk0 : k ≠ 0 := hk.ne'
  have hy : k * (scale * f + δu) - 1 ≠ 0 := by
    intro hy0
    apply hne
    rw [expTiltOpt_apply]
    have hlin : k * scale * f = 1 - k * δu := by linarith
    field_simp
    linarith
  have hlt : k * (scale * f + δu) < Real.exp (k * (scale * f + δu) - 1) := by
    have h := Real.add_one_lt_exp hy
    linarith
  have hfac : 0 < (C / k) * Real.exp (-k * scale * f) := by positivity
  have hobj_lt : expTiltObj C k scale δu f < (C / k) * Real.exp (k * δu - 1) := by
    rw [expTiltObj_apply]
    calc
      C * Real.exp (-k * scale * f) * (scale * f + δu)
        = (C / k) * Real.exp (-k * scale * f) * (k * (scale * f + δu)) := by
            field_simp
      _ < (C / k) * Real.exp (-k * scale * f) * Real.exp (k * (scale * f + δu) - 1) :=
            mul_lt_mul_of_pos_left hlt hfac
      _ = (C / k) * (Real.exp (-k * scale * f) * Real.exp (k * (scale * f + δu) - 1)) := by
            ring
      _ = (C / k) * Real.exp (k * δu - 1) := by
            rw [← Real.exp_add]
            ring_nf
  exact hobj_lt.ne heq

/-- Exact Legendre–Fenchel supremum of `Real.expTiltObj` over `f : ℝ`: for `0 ≤ C`, `0 < k`, and
`scale ≠ 0`, `(⨆ f : ℝ, expTiltObj C k scale δu f) = (C / k) * Real.exp (k * δu - 1)`. -/
theorem iSup_expTiltObj {C k scale : ℝ} (hC : 0 ≤ C) (hk : 0 < k) (hscale : scale ≠ 0)
    (δu : ℝ) :
    (⨆ f : ℝ, expTiltObj C k scale δu f) = (C / k) * Real.exp (k * δu - 1) := by
  refine le_antisymm (ciSup_le (expTiltObj_le hC hk scale δu)) ?_
  have hbdd : BddAbove (Set.range (fun f : ℝ ↦ expTiltObj C k scale δu f)) :=
    ⟨(C / k) * Real.exp (k * δu - 1), Set.forall_mem_range.mpr (expTiltObj_le hC hk scale δu)⟩
  have hle := le_ciSup hbdd (expTiltOpt k scale δu)
  rwa [expTiltObj_opt C hk.ne' hscale δu] at hle

end ExpTilt

/-! ### 5. Cole–Hopf Logarithmic Transformation -/

section ColeHopfDef

/-- Cole–Hopf logarithmic transformation `c + (1 / k) * Real.log w` mapping positive linear
backward-Kolmogorov values `w` with risk-sensitivity parameter `k` and terminal shift `c` to
nonlinear HJB value functions. -/
def coleHopfLogValue (k w c : ℝ) : ℝ :=
  c + (1 / k) * Real.log w

/-- Definitional unfolding of `Real.coleHopfLogValue`. -/
theorem coleHopfLogValue_def (k w c : ℝ) :
    coleHopfLogValue k w c = c + (1 / k) * Real.log w :=
  rfl

/-- Simp/grind evaluation lemma for `Real.coleHopfLogValue`. -/
@[simp, grind =]
theorem coleHopfLogValue_apply (k w c : ℝ) :
    coleHopfLogValue k w c = c + (1 / k) * Real.log w :=
  rfl

/-- Difference of Cole–Hopf logarithmic values cancels the additive shift `c` and equals
`(1 / k) * Real.log (w₁ / w₀)`. -/
theorem coleHopfLogValue_sub_eq {k w₁ w₀ : ℝ} (hw₁ : 0 < w₁) (hw₀ : 0 < w₀) (c : ℝ) :
    coleHopfLogValue k w₁ c - coleHopfLogValue k w₀ c = (1 / k) * Real.log (w₁ / w₀) := by
  rw [coleHopfLogValue_apply, coleHopfLogValue_apply, Real.log_div hw₁.ne' hw₀.ne']
  ring

/-- Exponential of the scaled Cole–Hopf value difference recovers the ratio `w₁ / w₀`. -/
theorem exp_mul_coleHopfLogValue_sub {k w₁ w₀ : ℝ} (hk : k ≠ 0) (hw₁ : 0 < w₁) (hw₀ : 0 < w₀)
    (c : ℝ) :
    Real.exp (k * (coleHopfLogValue k w₁ c - coleHopfLogValue k w₀ c)) = w₁ / w₀ := by
  rw [coleHopfLogValue_sub_eq hw₁ hw₀ c]
  have hmul : k * ((1 / k) * Real.log (w₁ / w₀)) = Real.log (w₁ / w₀) := by
    field_simp
  rw [hmul, Real.exp_log (div_pos hw₁ hw₀)]

end ColeHopfDef

end Real

namespace Matrix

section ColeHopfHJB

private lemma iSup_expTiltObj_coleHopf {rate k scale wj wi : ℝ}
    (hrate : 0 ≤ rate) (hk : 0 < k) (hscale : scale ≠ 0)
    (hwj : 0 < wj) (hwi : 0 < wi) (c : ℝ) :
    (⨆ f : ℝ, Real.expTiltObj (rate * Real.exp 1) k scale
        (Real.coleHopfLogValue k wj c - Real.coleHopfLogValue k wi c) f) =
      (rate / k) * (wj / wi) := by
  have hC : 0 ≤ rate * Real.exp 1 := mul_nonneg hrate (Real.exp_pos 1).le
  rw [Real.iSup_expTiltObj hC hk hscale]
  have hexp : Real.exp (k * (Real.coleHopfLogValue k wj c - Real.coleHopfLogValue k wi c) - 1) =
      Real.exp (-1) * (wj / wi) := by
    rw [sub_eq_neg_add, Real.exp_add, Real.exp_mul_coleHopfLogValue_sub hk.ne' hwj hwi c]
  rw [hexp]
  have h1 : Real.exp 1 * Real.exp (-1) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  calc
    (rate * Real.exp 1 / k) * (Real.exp (-1) * (wj / wi))
      = (rate / k) * (Real.exp 1 * Real.exp (-1)) * (wj / wi) := by ring
    _ = (rate / k) * (wj / wi) := by rw [h1, mul_one]

/-- Exponential-nonlinearity Cole–Hopf ODE satisfied by
`v u i c = Real.coleHopfLogValue k (w u i) c` for `t ≤ T` when `α` and `β` are entrywise
nonnegative and `k ≠ 0`. -/
theorem hasDerivAt_coleHopfLogValue_exp_sub_smul {m : ℕ} (α β : Fin m → ℝ)
    (hα : ∀ r, 0 ≤ α r) (hβ : ∀ r, 0 ≤ β r) {k : ℝ} (hk : k ≠ 0)
    (T t : ℝ) (htT : t ≤ T) (c : ℝ) (i : Fin (m + 1)) :
    let w : ℝ → Fin (m + 1) → ℝ := fun u j ↦
      (NormedSpace.exp ((T - u) • tridiagGenerator α β) *ᵥ (fun _ ↦ 1)) j
    let v : ℝ → Fin (m + 1) → ℝ → ℝ := fun u j c' ↦
      Real.coleHopfLogValue k (w u j) c'
    HasDerivAt (fun u : ℝ ↦ v u i c)
      (-((if hup : i.val < m then
            (α ⟨i.val, hup⟩ / k) * Real.exp (k * (v t ⟨i.val + 1, by omega⟩ c - v t i c))
          else 0) +
         (if hdn : 0 < i.val then
            (β ⟨i.val - 1, by omega⟩ / k) *
              Real.exp (k * (v t ⟨i.val - 1, by omega⟩ c - v t i c))
          else 0))) t := by
  intro w v
  have hgen : ∀ r s, 0 ≤ tridiagGenerator α β r s := tridiagGenerator_nonneg hα hβ
  have htau : 0 ≤ T - t := sub_nonneg.mpr htT
  have hw_pos : ∀ j : Fin (m + 1), 0 < w t j :=
    fun j ↦ pos_exp_smul_mulVec_ones_of_nonneg hgen htau j
  have hw_deriv := hasDerivAt_exp_sub_smul_tridiagGenerator_mulVec α β T t i
  have hlog : HasDerivAt (fun u : ℝ ↦ Real.log (w u i))
      (-((if hup : i.val < m then α ⟨i.val, hup⟩ * w t ⟨i.val + 1, by omega⟩ else 0) +
         (if hdn : 0 < i.val then β ⟨i.val - 1, by omega⟩ * w t ⟨i.val - 1, by omega⟩ else 0)) /
        w t i) t :=
    hw_deriv.log (hw_pos i).ne'
  have hv_deriv : HasDerivAt (fun u : ℝ ↦ v u i c)
      ((1 / k) * (-((if hup : i.val < m then
          α ⟨i.val, hup⟩ * w t ⟨i.val + 1, by omega⟩ else 0) +
        (if hdn : 0 < i.val then
          β ⟨i.val - 1, by omega⟩ * w t ⟨i.val - 1, by omega⟩ else 0)) / w t i)) t := by
    simpa [v, Real.coleHopfLogValue_apply] using (hlog.const_mul (1 / k)).const_add c
  convert hv_deriv using 1
  have hup_eq : (if hup : i.val < m then
      (α ⟨i.val, hup⟩ / k) * Real.exp (k * (v t ⟨i.val + 1, by omega⟩ c - v t i c)) else 0) =
      (1 / k) * ((if hup : i.val < m then
        α ⟨i.val, hup⟩ * w t ⟨i.val + 1, by omega⟩ else 0) / w t i) := by
    by_cases hup : i.val < m
    · rw [dite_eq_left hup, dite_eq_left hup]
      dsimp only [v]
      rw [Real.exp_mul_coleHopfLogValue_sub hk (hw_pos ⟨i.val + 1, by omega⟩) (hw_pos i) c]
      ring
    · rw [dite_eq_right hup, dite_eq_right hup]
      ring
  have hdn_eq : (if hdn : 0 < i.val then
      (β ⟨i.val - 1, by omega⟩ / k) *
        Real.exp (k * (v t ⟨i.val - 1, by omega⟩ c - v t i c)) else 0) =
      (1 / k) * ((if hdn : 0 < i.val then
        β ⟨i.val - 1, by omega⟩ * w t ⟨i.val - 1, by omega⟩ else 0) / w t i) := by
    by_cases hdn : 0 < i.val
    · rw [dite_eq_left hdn, dite_eq_left hdn]
      dsimp only [v]
      rw [Real.exp_mul_coleHopfLogValue_sub hk (hw_pos ⟨i.val - 1, by omega⟩) (hw_pos i) c]
      ring
    · rw [dite_eq_right hdn, dite_eq_right hdn]
      ring
  rw [hup_eq, hdn_eq]
  ring

/-- **Cole–Hopf logarithmic HJB linearization for tridiagonal birth–death generators**:
given `α, β : Fin m → ℝ` entrywise nonnegative, `k > 0`, nonzero scaling vectors
`scaleUp, scaleDn : Fin m → ℝ`, terminal time `T`, and `t ≤ T`, let
`w u j := (NormedSpace.exp ((T - u) • tridiagGenerator α β) *ᵥ (fun _ ↦ 1)) j` and
`v u j c' := Real.coleHopfLogValue k (w u j) c'`. Then:
1. Terminal value: `v T i c = c`.
2. Nonlinear HJB differential-supremum equation: `u ↦ v u i c` is differentiable at `t` with
   derivative `-(supUp + supDn)`, where `supUp` and `supDn` are the exponential-tilt suprema
   over `f : ℝ` on the active upward and downward edges.
3. Feedback control attainment: on each active edge, `Real.expTiltOpt` evaluated at the local
   value difference attains the supremum.
4. Shift invariance: the optimal feedback controls are independent of the additive constant `c`. -/
theorem coleHopf_tridiag_hjb {m : ℕ} (α β : Fin m → ℝ)
    (hα : ∀ r, 0 ≤ α r) (hβ : ∀ r, 0 ≤ β r)
    {k : ℝ} (hk : 0 < k) (scaleUp scaleDn : Fin m → ℝ)
    (hscaleUp : ∀ r, scaleUp r ≠ 0) (hscaleDn : ∀ r, scaleDn r ≠ 0)
    (T t : ℝ) (htT : t ≤ T) (c : ℝ) (i : Fin (m + 1)) :
    let w : ℝ → Fin (m + 1) → ℝ := fun u j ↦
      (NormedSpace.exp ((T - u) • tridiagGenerator α β) *ᵥ (fun _ ↦ 1)) j
    let v : ℝ → Fin (m + 1) → ℝ → ℝ := fun u j c' ↦
      Real.coleHopfLogValue k (w u j) c'
    v T i c = c ∧
    HasDerivAt (fun u : ℝ ↦ v u i c)
      (-((if hup : i.val < m then
            ⨆ f : ℝ, Real.expTiltObj (α ⟨i.val, hup⟩ * Real.exp 1) k
              (scaleUp ⟨i.val, hup⟩) (v t ⟨i.val + 1, by omega⟩ c - v t i c) f
          else 0) +
         (if hdn : 0 < i.val then
            ⨆ f : ℝ, Real.expTiltObj (β ⟨i.val - 1, by omega⟩ * Real.exp 1) k
              (scaleDn ⟨i.val - 1, by omega⟩) (v t ⟨i.val - 1, by omega⟩ c - v t i c) f
          else 0))) t ∧
    (∀ hup : i.val < m,
      Real.expTiltObj (α ⟨i.val, hup⟩ * Real.exp 1) k (scaleUp ⟨i.val, hup⟩)
        (v t ⟨i.val + 1, by omega⟩ c - v t i c)
        (Real.expTiltOpt k (scaleUp ⟨i.val, hup⟩) (v t ⟨i.val + 1, by omega⟩ c - v t i c)) =
      ⨆ f : ℝ, Real.expTiltObj (α ⟨i.val, hup⟩ * Real.exp 1) k
        (scaleUp ⟨i.val, hup⟩) (v t ⟨i.val + 1, by omega⟩ c - v t i c) f) ∧
    (∀ hdn : 0 < i.val,
      Real.expTiltObj (β ⟨i.val - 1, by omega⟩ * Real.exp 1) k (scaleDn ⟨i.val - 1, by omega⟩)
        (v t ⟨i.val - 1, by omega⟩ c - v t i c)
        (Real.expTiltOpt k (scaleDn ⟨i.val - 1, by omega⟩)
          (v t ⟨i.val - 1, by omega⟩ c - v t i c)) =
      ⨆ f : ℝ, Real.expTiltObj (β ⟨i.val - 1, by omega⟩ * Real.exp 1) k
        (scaleDn ⟨i.val - 1, by omega⟩) (v t ⟨i.val - 1, by omega⟩ c - v t i c) f) ∧
    (∀ (hup : i.val < m) (c₁ c₂ : ℝ),
      Real.expTiltOpt k (scaleUp ⟨i.val, hup⟩) (v t ⟨i.val + 1, by omega⟩ c₁ - v t i c₁) =
      Real.expTiltOpt k (scaleUp ⟨i.val, hup⟩) (v t ⟨i.val + 1, by omega⟩ c₂ - v t i c₂)) ∧
    (∀ (hdn : 0 < i.val) (c₁ c₂ : ℝ),
      Real.expTiltOpt k (scaleDn ⟨i.val - 1, by omega⟩)
        (v t ⟨i.val - 1, by omega⟩ c₁ - v t i c₁) =
      Real.expTiltOpt k (scaleDn ⟨i.val - 1, by omega⟩)
        (v t ⟨i.val - 1, by omega⟩ c₂ - v t i c₂)) := by
  intro w v
  have hgen : ∀ r s, 0 ≤ tridiagGenerator α β r s := tridiagGenerator_nonneg hα hβ
  have htau : 0 ≤ T - t := sub_nonneg.mpr htT
  have hw_pos : ∀ j : Fin (m + 1), 0 < w t j :=
    fun j ↦ pos_exp_smul_mulVec_ones_of_nonneg hgen htau j
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [v, w]
    rw [exp_sub_self_smul_mulVec]
    simp
  · have hode := hasDerivAt_coleHopfLogValue_exp_sub_smul α β hα hβ hk.ne' T t htT c i
    convert hode using 2
    congr 1
    · by_cases hup : i.val < m
      · rw [dite_eq_left hup, dite_eq_left hup]
        dsimp only [v]
        rw [iSup_expTiltObj_coleHopf (hα ⟨i.val, hup⟩) hk (hscaleUp ⟨i.val, hup⟩)
          (hw_pos ⟨i.val + 1, by omega⟩) (hw_pos i) c,
          Real.exp_mul_coleHopfLogValue_sub hk.ne' (hw_pos ⟨i.val + 1, by omega⟩) (hw_pos i) c]
      · rw [dite_eq_right hup, dite_eq_right hup]
    · by_cases hdn : 0 < i.val
      · rw [dite_eq_left hdn, dite_eq_left hdn]
        dsimp only [v]
        rw [iSup_expTiltObj_coleHopf (hβ ⟨i.val - 1, by omega⟩) hk
          (hscaleDn ⟨i.val - 1, by omega⟩) (hw_pos ⟨i.val - 1, by omega⟩) (hw_pos i) c,
          Real.exp_mul_coleHopfLogValue_sub hk.ne' (hw_pos ⟨i.val - 1, by omega⟩) (hw_pos i) c]
      · rw [dite_eq_right hdn, dite_eq_right hdn]
  · intro hup
    have hC : 0 ≤ α ⟨i.val, hup⟩ * Real.exp 1 := mul_nonneg (hα ⟨i.val, hup⟩) (Real.exp_pos 1).le
    rw [Real.iSup_expTiltObj hC hk (hscaleUp ⟨i.val, hup⟩),
      Real.expTiltObj_opt _ hk.ne' (hscaleUp ⟨i.val, hup⟩)]
  · intro hdn
    have hC : 0 ≤ β ⟨i.val - 1, by omega⟩ * Real.exp 1 :=
      mul_nonneg (hβ ⟨i.val - 1, by omega⟩) (Real.exp_pos 1).le
    rw [Real.iSup_expTiltObj hC hk (hscaleDn ⟨i.val - 1, by omega⟩),
      Real.expTiltObj_opt _ hk.ne' (hscaleDn ⟨i.val - 1, by omega⟩)]
  · intro hup c₁ c₂
    dsimp only [v]
    rw [Real.coleHopfLogValue_sub_eq (hw_pos ⟨i.val + 1, by omega⟩) (hw_pos i) c₁,
      Real.coleHopfLogValue_sub_eq (hw_pos ⟨i.val + 1, by omega⟩) (hw_pos i) c₂]
  · intro hdn c₁ c₂
    dsimp only [v]
    rw [Real.coleHopfLogValue_sub_eq (hw_pos ⟨i.val - 1, by omega⟩) (hw_pos i) c₁,
      Real.coleHopfLogValue_sub_eq (hw_pos ⟨i.val - 1, by omega⟩) (hw_pos i) c₂]

end ColeHopfHJB

/-! ### 6. Closed-Form 2×2 Tridiagonal Exponential and Parametric Monotonicity -/

section FinTwo

/-- Square of the `2 × 2` (`m = 1`) tridiagonal birth–death generator matrix. -/
theorem tridiagGenerator_finTwo_sq (a b : ℝ) :
    (tridiagGenerator (fun _ : Fin 1 ↦ a) (fun _ : Fin 1 ↦ b)) ^ 2 =
      (a * b) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sq, Matrix.mul_apply, Fin.sum_univ_two]
  ring

open scoped Matrix.Norms.Operator in
private lemma exp_smul_tridiagGenerator_finTwo_aux {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (τ : ℝ) :
    NormedSpace.exp (τ • tridiagGenerator (fun _ : Fin 1 ↦ a) (fun _ : Fin 1 ↦ b)) =
      Real.cosh (τ * Real.sqrt (a * b)) • (1 : Matrix (Fin 2) (Fin 2) ℝ) +
        (Real.sinh (τ * Real.sqrt (a * b)) / Real.sqrt (a * b)) •
          tridiagGenerator (fun _ : Fin 1 ↦ a) (fun _ : Fin 1 ↦ b) := by
  let G : Matrix (Fin 2) (Fin 2) ℝ := tridiagGenerator (fun _ : Fin 1 ↦ a) (fun _ : Fin 1 ↦ b)
  let ω : ℝ := Real.sqrt (a * b)
  have hωpos : 0 < ω := Real.sqrt_pos.mpr (mul_pos ha hb)
  have hω0 : ω ≠ 0 := hωpos.ne'
  have hωsq : ω ^ 2 = a * b := Real.sq_sqrt (mul_pos ha hb).le
  let Y : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun u ↦
    Real.cosh (u * ω) • (1 : Matrix (Fin 2) (Fin 2) ℝ) + (Real.sinh (u * ω) / ω) • G
  let Z : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun u ↦ NormedSpace.exp (u • (-G)) * Y u
  have hZ : ∀ u : ℝ, HasDerivAt Z 0 u := by
    intro u
    have hlin : HasDerivAt (fun x : ℝ ↦ x * ω) ω u := by
      simpa using (hasDerivAt_id u).mul_const ω
    have hcosh : HasDerivAt (fun x : ℝ ↦ Real.cosh (x * ω)) (Real.sinh (u * ω) * ω) u :=
      hlin.cosh
    have hsinh : HasDerivAt (fun x : ℝ ↦ Real.sinh (x * ω) / ω) (Real.cosh (u * ω)) u := by
      convert hlin.sinh.div_const ω using 1
      field_simp
    have hY : HasDerivAt Y
        ((Real.sinh (u * ω) * ω) • (1 : Matrix (Fin 2) (Fin 2) ℝ) + Real.cosh (u * ω) • G) u :=
      (hcosh.smul_const (1 : Matrix (Fin 2) (Fin 2) ℝ)).add (hsinh.smul_const G)
    have hGY : G * Y u =
        (Real.sinh (u * ω) * ω) • (1 : Matrix (Fin 2) (Fin 2) ℝ) + Real.cosh (u * ω) • G := by
      simp only [Y, mul_add, mul_smul_comm, mul_one, ← sq, G, tridiagGenerator_finTwo_sq, ← hωsq,
        smul_smul]
      have hcoeff : (Real.sinh (u * ω) / ω) * ω ^ 2 = Real.sinh (u * ω) * ω := by
        field_simp
      rw [hcoeff, add_comm]
    have hexp : HasDerivAt (fun x : ℝ ↦ NormedSpace.exp (x • (-G)))
        (NormedSpace.exp (u • (-G)) * (-G)) u :=
      hasDerivAt_exp_smul_const (-G) u
    have hmul : HasDerivAt Z
        (NormedSpace.exp (u • (-G)) * (-G) * Y u + NormedSpace.exp (u • (-G)) * (G * Y u)) u := by
      convert hexp.mul (hGY ▸ hY) using 1
      rfl
    have hzero : NormedSpace.exp (u • (-G)) * (-G) * Y u +
        NormedSpace.exp (u • (-G)) * (G * Y u) = 0 := by
      noncomm_ring
    exact hzero ▸ hmul
  have hconst : Z τ = Z 0 :=
    is_const_of_deriv_eq_zero (fun u ↦ (hZ u).differentiableAt) (fun u ↦ (hZ u).deriv) τ 0
  have hZ0 : Z 0 = 1 := by
    simp [Z, Y]
  have hZτ : NormedSpace.exp (-(τ • G)) * Y τ = 1 := by
    simpa [Z, smul_neg] using hconst.trans hZ0
  calc
    NormedSpace.exp (τ • G) = NormedSpace.exp (τ • G) * (NormedSpace.exp (-(τ • G)) * Y τ) := by
      rw [hZτ, mul_one]
    _ = Y τ := Matrix.exp_mul_exp_neg_mul (τ • G) (Y τ)

/-- Closed-form hyperbolic expansion of the matrix exponential of a `2 × 2` tridiagonal
birth–death generator with positive rates `0 < a` and `0 < b`. -/
theorem exp_smul_tridiagGenerator_finTwo {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (τ : ℝ) :
    NormedSpace.exp (τ • tridiagGenerator (fun _ : Fin 1 ↦ a) (fun _ : Fin 1 ↦ b)) =
      Real.cosh (τ * Real.sqrt (a * b)) • (1 : Matrix (Fin 2) (Fin 2) ℝ) +
        (Real.sinh (τ * Real.sqrt (a * b)) / Real.sqrt (a * b)) •
          tridiagGenerator (fun _ : Fin 1 ↦ a) (fun _ : Fin 1 ↦ b) :=
  exp_smul_tridiagGenerator_finTwo_aux ha hb τ

/-- Entrywise closed-form formula for the `2 × 2` tridiagonal matrix exponential acting on the
all-ones vector when `0 < a` and `0 < b`. -/
theorem exp_smul_tridiagGenerator_finTwo_apply {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (τ : ℝ) (i : Fin 2) :
    (NormedSpace.exp (τ • tridiagGenerator (fun _ : Fin 1 ↦ a) (fun _ : Fin 1 ↦ b)) *ᵥ
        (fun _ ↦ 1)) i =
      Real.cosh (τ * Real.sqrt (a * b)) +
        (Real.sinh (τ * Real.sqrt (a * b)) / Real.sqrt (a * b)) * (if i = 0 then a else b) := by
  rw [exp_smul_tridiagGenerator_finTwo ha hb τ]
  fin_cases i <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  ring

/-- Closed-form `0`-th coordinate of `(NormedSpace.exp (τ • tridiagGenerator ...) *ᵥ 1)` for
`2 × 2` positive rates `0 < a` and `0 < b`. -/
theorem exp_smul_tridiagGenerator_finTwo_apply_zero {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (τ : ℝ) :
    (NormedSpace.exp (τ • tridiagGenerator (fun _ : Fin 1 ↦ a) (fun _ : Fin 1 ↦ b)) *ᵥ
        (fun _ ↦ 1)) 0 =
      Real.cosh (τ * Real.sqrt (a * b)) +
        (Real.sinh (τ * Real.sqrt (a * b)) / Real.sqrt (a * b)) * a := by
  simpa using exp_smul_tridiagGenerator_finTwo_apply ha hb τ 0

/-- Closed-form `1`-st coordinate of `(NormedSpace.exp (τ • tridiagGenerator ...) *ᵥ 1)` for
`2 × 2` positive rates `0 < a` and `0 < b`. -/
theorem exp_smul_tridiagGenerator_finTwo_apply_one {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (τ : ℝ) :
    (NormedSpace.exp (τ • tridiagGenerator (fun _ : Fin 1 ↦ a) (fun _ : Fin 1 ↦ b)) *ᵥ
        (fun _ ↦ 1)) 1 =
      Real.cosh (τ * Real.sqrt (a * b)) +
        (Real.sinh (τ * Real.sqrt (a * b)) / Real.sqrt (a * b)) * b := by
  simpa using exp_smul_tridiagGenerator_finTwo_apply ha hb τ 1

private lemma prod_expRates_eq {a₀ b₀ r s : ℝ} :
    (a₀ * Real.exp (-r * s)) * (b₀ * Real.exp (r * s)) = a₀ * b₀ := by
  calc
    (a₀ * Real.exp (-r * s)) * (b₀ * Real.exp (r * s))
      = (a₀ * b₀) * (Real.exp (-r * s) * Real.exp (r * s)) := by ring
    _ = (a₀ * b₀) * Real.exp (-r * s + r * s) := by rw [← Real.exp_add]
    _ = a₀ * b₀ := by simp

private lemma exp_smul_tridiagGenerator_finTwo_expRates_zero
    {a₀ b₀ : ℝ} (ha₀ : 0 < a₀) (hb₀ : 0 < b₀) (r τ s : ℝ) :
    (NormedSpace.exp (τ • tridiagGenerator
        (fun _ : Fin 1 ↦ a₀ * Real.exp (-r * s))
        (fun _ : Fin 1 ↦ b₀ * Real.exp (r * s))) *ᵥ (fun _ ↦ 1)) 0 =
      Real.cosh (τ * Real.sqrt (a₀ * b₀)) +
        (Real.sinh (τ * Real.sqrt (a₀ * b₀)) / Real.sqrt (a₀ * b₀)) * a₀ * Real.exp (-r * s) := by
  have ha : 0 < a₀ * Real.exp (-r * s) := mul_pos ha₀ (Real.exp_pos _)
  have hb : 0 < b₀ * Real.exp (r * s) := mul_pos hb₀ (Real.exp_pos _)
  rw [exp_smul_tridiagGenerator_finTwo_apply_zero ha hb τ, prod_expRates_eq]
  ring

private lemma exp_smul_tridiagGenerator_finTwo_expRates_one
    {a₀ b₀ : ℝ} (ha₀ : 0 < a₀) (hb₀ : 0 < b₀) (r τ s : ℝ) :
    (NormedSpace.exp (τ • tridiagGenerator
        (fun _ : Fin 1 ↦ a₀ * Real.exp (-r * s))
        (fun _ : Fin 1 ↦ b₀ * Real.exp (r * s))) *ᵥ (fun _ ↦ 1)) 1 =
      Real.cosh (τ * Real.sqrt (a₀ * b₀)) +
        (Real.sinh (τ * Real.sqrt (a₀ * b₀)) / Real.sqrt (a₀ * b₀)) * b₀ * Real.exp (r * s) := by
  have ha : 0 < a₀ * Real.exp (-r * s) := mul_pos ha₀ (Real.exp_pos _)
  have hb : 0 < b₀ * Real.exp (r * s) := mul_pos hb₀ (Real.exp_pos _)
  rw [exp_smul_tridiagGenerator_finTwo_apply_one ha hb τ, prod_expRates_eq]
  ring

private lemma finTwo_expRates_den_pos {a₀ : ℝ} (ha₀ : 0 < a₀) (b₀ : ℝ)
    (r : ℝ) {τ : ℝ} (hτ : 0 ≤ τ) (s : ℝ) :
    0 < Real.cosh (τ * Real.sqrt (a₀ * b₀)) +
      (Real.sinh (τ * Real.sqrt (a₀ * b₀)) / Real.sqrt (a₀ * b₀)) * a₀ * Real.exp (-r * s) := by
  have hω : 0 ≤ Real.sqrt (a₀ * b₀) := Real.sqrt_nonneg _
  have hsinh : 0 ≤ Real.sinh (τ * Real.sqrt (a₀ * b₀)) :=
    Real.sinh_nonneg_iff.mpr (mul_nonneg hτ hω)
  have hterm : 0 ≤ (Real.sinh (τ * Real.sqrt (a₀ * b₀)) / Real.sqrt (a₀ * b₀)) * a₀ *
      Real.exp (-r * s) :=
    mul_nonneg (mul_nonneg (div_nonneg hsinh hω) ha₀.le) (Real.exp_pos _).le
  linarith [Real.cosh_pos (τ * Real.sqrt (a₀ * b₀))]

/-- Parametric monotonicity of the state ratio `w₁(τ, s) / w₀(τ, s)` for the `2 × 2` tridiagonal
birth–death generator with exponentially tilted rates `a(s) = a₀ * Real.exp (-r * s)` and
`b(s) = b₀ * Real.exp (r * s)` when `0 < a₀`, `0 < b₀`, `0 < r`, and `0 < τ`. -/
theorem strictMono_ratio_exp_sub_smul_tridiagGenerator_finTwo
    {a₀ b₀ r τ : ℝ} (ha₀ : 0 < a₀) (hb₀ : 0 < b₀) (hr : 0 < r) (hτ : 0 < τ) :
    StrictMono fun s : ℝ ↦
      (NormedSpace.exp (τ • tridiagGenerator
          (fun _ : Fin 1 ↦ a₀ * Real.exp (-r * s))
          (fun _ : Fin 1 ↦ b₀ * Real.exp (r * s))) *ᵥ (fun _ ↦ 1)) 1 /
      (NormedSpace.exp (τ • tridiagGenerator
          (fun _ : Fin 1 ↦ a₀ * Real.exp (-r * s))
          (fun _ : Fin 1 ↦ b₀ * Real.exp (r * s))) *ᵥ (fun _ ↦ 1)) 0 := by
  intro s₁ s₂ hs
  simp only [exp_smul_tridiagGenerator_finTwo_expRates_zero ha₀ hb₀,
    exp_smul_tridiagGenerator_finTwo_expRates_one ha₀ hb₀]
  set ω : ℝ := Real.sqrt (a₀ * b₀)
  set C : ℝ := Real.cosh (τ * ω)
  set S : ℝ := Real.sinh (τ * ω) / ω
  have hω : 0 < ω := Real.sqrt_pos.mpr (mul_pos ha₀ hb₀)
  have hS : 0 < S := div_pos (Real.sinh_pos_iff.mpr (mul_pos hτ hω)) hω
  have hC : 0 < C := Real.cosh_pos (τ * ω)
  have hnum_pos : 0 < C + S * b₀ * Real.exp (r * s₁) := by positivity
  have hden_pos : 0 < C + S * a₀ * Real.exp (-r * s₂) := by positivity
  have hexp_up : Real.exp (r * s₁) < Real.exp (r * s₂) :=
    Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left hs hr)
  have hexp_dn : Real.exp (-r * s₂) < Real.exp (-r * s₁) := by
    rw [neg_mul, neg_mul]
    exact Real.exp_lt_exp.mpr (neg_lt_neg (mul_lt_mul_of_pos_left hs hr))
  have hnum_lt : C + S * b₀ * Real.exp (r * s₁) < C + S * b₀ * Real.exp (r * s₂) := by
    have hmul : S * b₀ * Real.exp (r * s₁) < S * b₀ * Real.exp (r * s₂) :=
      mul_lt_mul_of_pos_left hexp_up (mul_pos hS hb₀)
    linarith
  have hden_lt : C + S * a₀ * Real.exp (-r * s₂) < C + S * a₀ * Real.exp (-r * s₁) := by
    have hmul : S * a₀ * Real.exp (-r * s₂) < S * a₀ * Real.exp (-r * s₁) :=
      mul_lt_mul_of_pos_left hexp_dn (mul_pos hS ha₀)
    linarith
  exact div_lt_div₀ hnum_lt hden_lt.le (hnum_pos.trans hnum_lt).le hden_pos

/-- First derivative with respect to `s` of `Real.log (w₀(τ, s))` for the `2 × 2` tridiagonal
generator with exponentially tilted rates `a(s) = a₀ * Real.exp (-r * s)` and
`b(s) = b₀ * Real.exp (r * s)`. -/
theorem hasDerivAt_log_exp_smul_tridiagGenerator_finTwo_zero
    {a₀ b₀ : ℝ} (ha₀ : 0 < a₀) (hb₀ : 0 < b₀) (r : ℝ) {τ : ℝ} (hτ : 0 ≤ τ) (s : ℝ) :
    HasDerivAt
      (fun u : ℝ ↦ Real.log
        ((NormedSpace.exp (τ • tridiagGenerator
            (fun _ : Fin 1 ↦ a₀ * Real.exp (-r * u))
            (fun _ : Fin 1 ↦ b₀ * Real.exp (r * u))) *ᵥ (fun _ ↦ 1)) 0))
      (-(r * (Real.sinh (τ * Real.sqrt (a₀ * b₀)) / Real.sqrt (a₀ * b₀)) * a₀ *
          Real.exp (-r * s)) /
        (Real.cosh (τ * Real.sqrt (a₀ * b₀)) +
          (Real.sinh (τ * Real.sqrt (a₀ * b₀)) / Real.sqrt (a₀ * b₀)) * a₀ *
            Real.exp (-r * s)))
      s := by
  simp_rw [exp_smul_tridiagGenerator_finTwo_expRates_zero ha₀ hb₀]
  set ω : ℝ := Real.sqrt (a₀ * b₀)
  set C : ℝ := Real.cosh (τ * ω)
  set S : ℝ := Real.sinh (τ * ω) / ω
  have hlin : HasDerivAt (fun u : ℝ ↦ -r * u) (-r) s := by
    simpa using (hasDerivAt_id s).const_mul (-r)
  have hexp : HasDerivAt (fun u : ℝ ↦ Real.exp (-r * u)) (Real.exp (-r * s) * (-r)) s :=
    (Real.hasDerivAt_exp (-r * s)).comp s hlin
  have hden : HasDerivAt (fun u : ℝ ↦ C + S * a₀ * Real.exp (-r * u))
      (-(r * S * a₀ * Real.exp (-r * s))) s := by
    convert (hexp.const_mul (S * a₀)).const_add C using 1
    ring
  exact hden.log (finTwo_expRates_den_pos ha₀ b₀ r hτ s).ne'

/-- Second derivative `HasDerivAt` of `s ↦ Real.log (w₀(τ, s))` for the `2 × 2` tridiagonal
generator with exponentially tilted rates `a(s) = a₀ * Real.exp (-r * s)` and
`b(s) = b₀ * Real.exp (r * s)`. -/
theorem hasDerivAt_deriv_log_exp_smul_tridiagGenerator_finTwo_zero
    {a₀ b₀ : ℝ} (ha₀ : 0 < a₀) (hb₀ : 0 < b₀) (r : ℝ) {τ : ℝ} (hτ : 0 ≤ τ) (s : ℝ) :
    HasDerivAt
      (deriv fun u : ℝ ↦ Real.log
        ((NormedSpace.exp (τ • tridiagGenerator
            (fun _ : Fin 1 ↦ a₀ * Real.exp (-r * u))
            (fun _ : Fin 1 ↦ b₀ * Real.exp (r * u))) *ᵥ (fun _ ↦ 1)) 0))
      ((r ^ 2 * (Real.sinh (τ * Real.sqrt (a₀ * b₀)) / Real.sqrt (a₀ * b₀)) * a₀ *
          Real.cosh (τ * Real.sqrt (a₀ * b₀)) * Real.exp (-r * s)) /
        ((Real.cosh (τ * Real.sqrt (a₀ * b₀)) +
          (Real.sinh (τ * Real.sqrt (a₀ * b₀)) / Real.sqrt (a₀ * b₀)) * a₀ *
            Real.exp (-r * s)) ^ 2))
      s := by
  have hderiv_eq : (deriv fun u : ℝ ↦ Real.log
      ((NormedSpace.exp (τ • tridiagGenerator
          (fun _ : Fin 1 ↦ a₀ * Real.exp (-r * u))
          (fun _ : Fin 1 ↦ b₀ * Real.exp (r * u))) *ᵥ (fun _ ↦ 1)) 0)) =
      fun u : ℝ ↦ -(r * (Real.sinh (τ * Real.sqrt (a₀ * b₀)) / Real.sqrt (a₀ * b₀)) * a₀ *
        Real.exp (-r * u)) /
      (Real.cosh (τ * Real.sqrt (a₀ * b₀)) +
        (Real.sinh (τ * Real.sqrt (a₀ * b₀)) / Real.sqrt (a₀ * b₀)) * a₀ *
          Real.exp (-r * u)) := by
    ext u
    exact (hasDerivAt_log_exp_smul_tridiagGenerator_finTwo_zero ha₀ hb₀ r hτ u).deriv
  rw [hderiv_eq]
  set ω : ℝ := Real.sqrt (a₀ * b₀)
  set C : ℝ := Real.cosh (τ * ω)
  set S : ℝ := Real.sinh (τ * ω) / ω
  have hlin : HasDerivAt (fun u : ℝ ↦ -r * u) (-r) s := by
    simpa using (hasDerivAt_id s).const_mul (-r)
  have hexp : HasDerivAt (fun u : ℝ ↦ Real.exp (-r * u)) (Real.exp (-r * s) * (-r)) s :=
    (Real.hasDerivAt_exp (-r * s)).comp s hlin
  have hnum : HasDerivAt (fun u : ℝ ↦ -(r * S * a₀ * Real.exp (-r * u)))
      (r ^ 2 * S * a₀ * Real.exp (-r * s)) s := by
    have hmul : (fun u : ℝ ↦ -(r * S * a₀ * Real.exp (-r * u))) =
        fun u : ℝ ↦ (-(r * S * a₀)) * Real.exp (-r * u) := by
      ext u; ring
    rw [hmul]
    convert hexp.const_mul (-(r * S * a₀)) using 1
    ring
  have hden : HasDerivAt (fun u : ℝ ↦ C + S * a₀ * Real.exp (-r * u))
      (-(r * S * a₀ * Real.exp (-r * s))) s := by
    convert (hexp.const_mul (S * a₀)).const_add C using 1
    ring
  have hden_ne : C + S * a₀ * Real.exp (-r * s) ≠ 0 :=
    (finTwo_expRates_den_pos ha₀ b₀ r hτ s).ne'
  convert hnum.div hden hden_ne using 1
  ring

/-- Strict positivity of the second derivative of `s ↦ Real.log (w₀(τ, s))` at every `s : ℝ`
when `0 < a₀`, `0 < b₀`, `0 < r`, and `0 < τ`. -/
theorem second_deriv_log_w0_pos
    {a₀ b₀ r τ : ℝ} (ha₀ : 0 < a₀) (hb₀ : 0 < b₀) (hr : 0 < r) (hτ : 0 < τ) (s : ℝ) :
    0 < deriv (deriv fun u : ℝ ↦ Real.log
      ((NormedSpace.exp (τ • tridiagGenerator
          (fun _ : Fin 1 ↦ a₀ * Real.exp (-r * u))
          (fun _ : Fin 1 ↦ b₀ * Real.exp (r * u))) *ᵥ (fun _ ↦ 1)) 0)) s := by
  rw [(hasDerivAt_deriv_log_exp_smul_tridiagGenerator_finTwo_zero ha₀ hb₀ r hτ.le s).deriv]
  have hω : 0 < Real.sqrt (a₀ * b₀) := Real.sqrt_pos.mpr (mul_pos ha₀ hb₀)
  have hS : 0 < Real.sinh (τ * Real.sqrt (a₀ * b₀)) / Real.sqrt (a₀ * b₀) :=
    div_pos (Real.sinh_pos_iff.mpr (mul_pos hτ hω)) hω
  have hC : 0 < Real.cosh (τ * Real.sqrt (a₀ * b₀)) := Real.cosh_pos _
  have hden : 0 < Real.cosh (τ * Real.sqrt (a₀ * b₀)) +
      (Real.sinh (τ * Real.sqrt (a₀ * b₀)) / Real.sqrt (a₀ * b₀)) * a₀ * Real.exp (-r * s) :=
    finTwo_expRates_den_pos ha₀ b₀ r hτ.le s
  positivity

end FinTwo

end Matrix

end

/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.CliffordAlgebra.Star
public import TauCeti.Geometry.Euclidean.Volume.Sphere
public import TauCeti.LinearAlgebra.CliffordAlgebra.RealForm.Basic
public import TauCeti.Topology.Algebra.CliffordAlgebra.Normed

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.LinearAlgebra.CliffordAlgebra.Vectors

/-!
# Euclidean Dirac Operators and Poly-Cauchy Kernels in Real Clifford Algebras

This module develops foundational Euclidean Clifford analysis over `EuclideanSpace ℝ (Fin n)` with
values in the real Clifford algebra `ℝₙ = CliffordAlgebra (TauCeti.realCliffordForm 0 n)` whose
standard basis generators satisfy `eᵢ eⱼ + eⱼ eᵢ = -2 δᵢⱼ`: the 1-vector embedding
`PaperLib.CliffordAlgebra.euclidVec` (`euclidVecL`), vector inverse
`PaperLib.CliffordAlgebra.euclidVecInv`, paravectors `PaperLib.CliffordAlgebra.paravector`,
left/right Dirac (`PaperLib.CliffordAlgebra.leftDirac`, `PaperLib.CliffordAlgebra.rightDirac`),
Cauchy–Riemann (`PaperLib.CliffordAlgebra.leftCauchyRiemann`), and Euler
(`PaperLib.CliffordAlgebra.eulerOp`) operators, monogenicity predicates, Dirac calculus (including
dilation, scalar-multiplication product rules, radial power differentiation, and Laplacian
factorization `D² f = f D² = -Δ f`), and poly-Cauchy constants/kernels
(`PaperLib.CliffordAlgebra.polyCauchyConst`, `PaperLib.CliffordAlgebra.polyCauchyKernel`) with
left/right differential recurrences and `k`-monogenicity.

## Main declarations

- `PaperLib.CliffordAlgebra.euclidVec`, `PaperLib.CliffordAlgebra.euclidVecL`,
  `PaperLib.CliffordAlgebra.euclidVecInv`, `PaperLib.CliffordAlgebra.paravector`: Euclidean
  1-vector embedding, inverse, and paravector embedding.
- `PaperLib.CliffordAlgebra.leftDirac`, `PaperLib.CliffordAlgebra.rightDirac`,
  `PaperLib.CliffordAlgebra.leftCauchyRiemann`, `PaperLib.CliffordAlgebra.eulerOp`,
  `PaperLib.CliffordAlgebra.IsLeftMonogenicOn`, `PaperLib.CliffordAlgebra.IsLeftDiracMonogenicOn`:
  Dirac, Cauchy–Riemann, and Euler operators.
- `PaperLib.CliffordAlgebra.leftDirac_comp_smul`, `PaperLib.CliffordAlgebra.rightDirac_comp_smul`,
  `PaperLib.CliffordAlgebra.leftDirac_algebraMap_mul`,
  `PaperLib.CliffordAlgebra.rightDirac_algebraMap_mul`,
  `PaperLib.CliffordAlgebra.leftDirac_algebraMap_rpow_norm`,
  `PaperLib.CliffordAlgebra.rightDirac_algebraMap_rpow_norm`,
  `PaperLib.CliffordAlgebra.leftDirac_rpow_norm_smul_euclidVec`,
  `PaperLib.CliffordAlgebra.rightDirac_rpow_norm_smul_euclidVec`,
  `PaperLib.CliffordAlgebra.leftDirac_leftDirac_eq_neg_laplacian`,
  `PaperLib.CliffordAlgebra.rightDirac_rightDirac_eq_neg_laplacian`: Dirac calculus and Laplacian
  factorization.
- `PaperLib.CliffordAlgebra.polyCauchyConst`, `PaperLib.CliffordAlgebra.polyCauchyKernel`,
  `PaperLib.CliffordAlgebra.leftDirac_polyCauchyKernel_sub`,
  `PaperLib.CliffordAlgebra.rightDirac_polyCauchyKernel_sub`,
  `PaperLib.CliffordAlgebra.leftDirac_polyCauchyKernel_one_sub`,
  `PaperLib.CliffordAlgebra.rightDirac_polyCauchyKernel_one_sub`,
  `PaperLib.CliffordAlgebra.iterated_leftDirac_polyCauchyKernel_sub`,
  `PaperLib.CliffordAlgebra.iterated_leftDirac_polyCauchyKernel_sub_eq_zero`,
  `PaperLib.CliffordAlgebra.iterated_rightDirac_polyCauchyKernel_sub`,
  `PaperLib.CliffordAlgebra.iterated_rightDirac_polyCauchyKernel_sub_eq_zero`: poly-Cauchy
  kernels, recurrence, and poly-monogenicity.

## References

* Weixiong Mai, Guokuan Shao, *On the Bergman kernel in weighted monogenic Bargmann-Fock
  spaces*, arXiv:2109.15137 (2021) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open scoped RealInnerProductSpace Topology ContDiff

namespace PaperLib.CliffordAlgebra

open TauCeti _root_.CliffordAlgebra

/-! ### Euclidean 1-vector embedding and paravectors -/

section EuclidVec

private lemma euclideanSpace_eq_sum_single {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    x = ∑ i : Fin n, x i • EuclideanSpace.single i (1 : ℝ) := by ext j; simp [Pi.single_apply]

/-- The canonical real-linear embedding of `ℝⁿ` into the 1-vectors of the real Clifford algebra
`ℝₙ = CliffordAlgebra (TauCeti.realCliffordForm 0 n)` with `eᵢ² = -1`. -/
def euclidVec (n : ℕ) : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] CliffordAlgebra (realCliffordForm 0 n) :=
  ι (realCliffordForm 0 n) ∘ₗ
    (LinearEquiv.funCongrLeft ℝ ℝ (finCongr (zero_add n))).toLinearMap ∘ₗ
    (EuclideanSpace.equiv (Fin n) ℝ).toLinearMap

theorem euclidVec_def (n : ℕ) :
    euclidVec n = ι (realCliffordForm 0 n) ∘ₗ
      (LinearEquiv.funCongrLeft ℝ ℝ (finCongr (zero_add n))).toLinearMap ∘ₗ
      (EuclideanSpace.equiv (Fin n) ℝ).toLinearMap := by rfl

@[grind =] theorem euclidVec_apply (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    euclidVec n x =
      ι (realCliffordForm 0 n) (fun i : Fin (0 + n) ↦ x (Fin.cast (zero_add n) i)) := by rfl

/-- The Euclidean 1-vector embedding as a continuous real-linear map. -/
def euclidVecL (n : ℕ) : EuclideanSpace ℝ (Fin n) →L[ℝ] CliffordAlgebra (realCliffordForm 0 n) :=
  (euclidVec n).toContinuousLinearMap

theorem euclidVecL_def (n : ℕ) : euclidVecL n = (euclidVec n).toContinuousLinearMap := by rfl

@[simp, grind =] theorem euclidVecL_apply (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    euclidVecL n x = euclidVec n x := by rfl

theorem euclidVec_eq_sum (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    euclidVec n x = ∑ i : Fin n, x i • euclidVec n (EuclideanSpace.single i 1) := by
  conv_lhs => rw [euclideanSpace_eq_sum_single x]
  simp only [map_sum, map_smul]

@[grind =]
theorem euclidVec_single (n : ℕ) (i : Fin n) (a : ℝ) :
    euclidVec n (EuclideanSpace.single i a) =
      ι (realCliffordForm 0 n) (Pi.single (Fin.cast (zero_add n).symm i) a) := by
  rw [euclidVec_apply]; congr 1; ext j; simp only [PiLp.single_apply, Pi.single_apply]
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd (Fin.ext (by simpa using congrArg Fin.val h1)) h2
  · exact absurd (Fin.ext (by simpa using congrArg Fin.val h2)) h1
  · rfl

/-- The Euclidean 1-vector embedding `PaperLib.CliffordAlgebra.euclidVec` is injective. -/
theorem euclidVec_injective (n : ℕ) : Function.Injective (euclidVec n) := fun x y h ↦ by
  have hfun := ι_injective (realCliffordForm 0 n) (by simpa only [euclidVec_apply] using h)
  ext i; simpa using congrFun hfun (Fin.cast (zero_add n).symm i)

@[simp, grind =]
theorem euclidVec_eq_zero_iff (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    euclidVec n x = 0 ↔ x = 0 :=
  ⟨fun h ↦ euclidVec_injective n (h.trans (map_zero (euclidVec n)).symm),
   fun h ↦ h ▸ map_zero (euclidVec n)⟩

private theorem realCliffordForm_zero_apply_euclid (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    realCliffordForm 0 n (fun i : Fin (0 + n) ↦ x (Fin.cast (zero_add n) i)) = -(‖x‖ ^ 2) := by
  rw [realCliffordForm_apply, EuclideanSpace.real_norm_sq_eq, ← Finset.sum_neg_distrib]
  refine Fintype.sum_equiv (finCongr (zero_add n)) _ _ fun i ↦ ?_
  rw [realCliffordWeight_of_le (Nat.zero_le _)]; simp [sq]

/-- In `ℝₙ`, the square of a Euclidean 1-vector `x` is the scalar `-‖x‖²`. -/
@[simp, grind =]
theorem euclidVec_mul_self (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    euclidVec n x * euclidVec n x = algebraMap ℝ _ (-(‖x‖ ^ 2)) := by
  rw [euclidVec_apply, ι_sq_scalar, realCliffordForm_zero_apply_euclid]

/-- Anticommutation relation `x y + y x = -2 ⟪x, y⟫` for Euclidean 1-vectors in `ℝₙ`. -/
theorem euclidVec_mul_add_swap (n : ℕ) (x y : EuclideanSpace ℝ (Fin n)) :
    euclidVec n x * euclidVec n y + euclidVec n y * euclidVec n x =
      algebraMap ℝ _ (-2 * ⟪x, y⟫) := by
  have h1 := euclidVec_mul_self n (x + y)
  rw [map_add, add_mul, mul_add, mul_add,
    show -(‖x + y‖ ^ 2) = -(‖x‖ ^ 2) + -(‖y‖ ^ 2) + -2 * ⟪x, y⟫ by rw [norm_add_sq_real]; ring,
    map_add, map_add, ← euclidVec_mul_self n x, ← euclidVec_mul_self n y] at h1
  calc euclidVec n x * euclidVec n y + euclidVec n y * euclidVec n x
      = (euclidVec n x * euclidVec n x + euclidVec n x * euclidVec n y +
          (euclidVec n y * euclidVec n x + euclidVec n y * euclidVec n y)) -
          euclidVec n x * euclidVec n x - euclidVec n y * euclidVec n y := by abel
    _ = algebraMap ℝ _ (-2 * ⟪x, y⟫) := by rw [h1]; abel

@[grind =]
theorem euclidVec_single_mul_self (n : ℕ) (i : Fin n) :
    euclidVec n (EuclideanSpace.single i 1) * euclidVec n (EuclideanSpace.single i 1) = -1 := by
  rw [euclidVec_mul_self, EuclideanSpace.real_norm_sq_eq]
  have hsum : ∑ j : Fin n, (EuclideanSpace.single i (1 : ℝ) j) ^ 2 = 1 := by
    rw [Finset.sum_eq_single i] <;> simp +contextual
  rw [hsum, map_neg, map_one]

/-- Distinct standard generators `eᵢ, eⱼ` anticommute: `eᵢ eⱼ = -(eⱼ eᵢ)`. -/
theorem euclidVec_single_mul_swap {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    euclidVec n (EuclideanSpace.single i 1) * euclidVec n (EuclideanSpace.single j 1) =
      -(euclidVec n (EuclideanSpace.single j 1) * euclidVec n (EuclideanSpace.single i 1)) := by
  have h := euclidVec_mul_add_swap n (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)
  have hinner : ⟪EuclideanSpace.single i (1 : ℝ), EuclideanSpace.single j (1 : ℝ)⟫ = 0 := by
    rw [EuclideanSpace.inner_single_left]; simp [hij.symm]
  rw [hinner, mul_zero, map_zero] at h
  exact eq_neg_of_add_eq_zero_left h

theorem euclidVec_continuous (n : ℕ) : Continuous (euclidVec n) := (euclidVecL n).continuous

theorem euclidVec_contDiff (n : ℕ) (m : WithTop ℕ∞) : ContDiff ℝ m (euclidVec n) :=
  (euclidVecL n).contDiff

theorem hasFDerivAt_euclidVec (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (euclidVec n) (euclidVecL n) x := (euclidVecL n).hasFDerivAt

theorem norm_euclidVec_le (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    ‖euclidVec n x‖ ≤ ‖euclidVecL n‖ * ‖x‖ := (euclidVecL n).le_opNorm x

/-- The algebraic Clifford inverse of `x ∈ ℝⁿ`: `x⁻¹ = -‖x‖⁻² x` (totalized to `0` at `0`). -/
def euclidVecInv (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) : CliffordAlgebra (realCliffordForm 0 n) :=
  (-(‖x‖ ^ (-2 : ℝ))) • euclidVec n x

theorem euclidVecInv_def (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    euclidVecInv n x = (-(‖x‖ ^ (-2 : ℝ))) • euclidVec n x := by rfl

@[simp, grind =] theorem euclidVecInv_zero (n : ℕ) : euclidVecInv n 0 = 0 := by
  rw [euclidVecInv_def, map_zero, smul_zero]

/-- For every nonzero `x ∈ ℝⁿ`, `euclidVec n x * euclidVecInv n x = 1`. -/
theorem euclidVec_mul_euclidVecInv {n : ℕ} {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) :
    euclidVec n x * euclidVecInv n x = 1 := by
  rw [euclidVecInv_def, mul_smul_comm, euclidVec_mul_self, Algebra.smul_def, ← map_mul]
  have hscalar : -(‖x‖ ^ (-2 : ℝ)) * -(‖x‖ ^ 2) = 1 := by
    rw [neg_mul_neg, show (‖x‖ ^ (2 : ℕ)) = ‖x‖ ^ (2 : ℝ) by norm_cast,
      ← Real.rpow_add (norm_pos_iff.mpr hx)]; norm_num
  rw [hscalar, map_one]

/-- For every nonzero `x ∈ ℝⁿ`, `euclidVecInv n x * euclidVec n x = 1`. -/
theorem euclidVecInv_mul_euclidVec {n : ℕ} {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) :
    euclidVecInv n x * euclidVec n x = 1 := by
  rw [euclidVecInv_def, smul_mul_assoc, ← mul_smul_comm, ← euclidVecInv_def]
  exact euclidVec_mul_euclidVecInv hx

/-- The paravector embedding `ℝⁿ⁺¹ → ℝₙ` sending `(x₀, x₁, …, xₙ)` to `x₀ + ∑ i, x_{i+1} eᵢ`. -/
def paravector (n : ℕ) (x : EuclideanSpace ℝ (Fin (n + 1))) :
    CliffordAlgebra (realCliffordForm 0 n) :=
  algebraMap ℝ _ (x 0) + ∑ i : Fin n, x i.succ • euclidVec n (EuclideanSpace.single i 1)

theorem paravector_def (n : ℕ) (x : EuclideanSpace ℝ (Fin (n + 1))) :
    paravector n x =
      algebraMap ℝ _ (x 0) + ∑ i : Fin n, x i.succ • euclidVec n (EuclideanSpace.single i 1) := by
  rfl

@[simp, grind =] theorem paravector_zero (n : ℕ) : paravector n 0 = 0 := by simp [paravector_def]

/-- Clifford conjugation of a paravector negates its 1-vector part. -/
theorem star_paravector (n : ℕ) (x : EuclideanSpace ℝ (Fin (n + 1))) :
    star (paravector n x) =
      algebraMap ℝ _ (x 0) - ∑ i : Fin n, x i.succ • euclidVec n (EuclideanSpace.single i 1) := by
  rw [paravector_def, star_add, star_algebraMap, star_sum, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  exact congrArg _ (Finset.sum_congr rfl fun i _ ↦ by
    rw [_root_.CliffordAlgebra.star_smul, euclidVec_single, star_ι, smul_neg])

/-- The Clifford-conjugate product of a paravector with itself equals `‖x‖²`. -/
theorem paravector_star_mul_self (n : ℕ) (x : EuclideanSpace ℝ (Fin (n + 1))) :
    star (paravector n x) * paravector n x = algebraMap ℝ _ (‖x‖ ^ 2) := by
  let v : EuclideanSpace ℝ (Fin n) := (EuclideanSpace.equiv (Fin n) ℝ).symm (fun i ↦ x i.succ)
  have hv : ∑ i : Fin n, x i.succ • euclidVec n (EuclideanSpace.single i 1) = euclidVec n v := by
    rw [euclidVec_eq_sum n v]; rfl
  rw [star_paravector, paravector_def, hv]
  have hexp :
      (algebraMap ℝ (CliffordAlgebra (realCliffordForm 0 n)) (x 0) - euclidVec n v) *
        (algebraMap ℝ _ (x 0) + euclidVec n v) =
      algebraMap ℝ _ (x 0 * x 0) - euclidVec n v * euclidVec n v := by
    rw [sub_mul, mul_add, mul_add, map_mul, Algebra.commutes (x 0) (euclidVec n v)]; abel
  rw [hexp, euclidVec_mul_self, map_neg, sub_neg_eq_add, ← map_add]
  congr 1
  rw [EuclideanSpace.real_norm_sq_eq x, Fin.sum_univ_succ, EuclideanSpace.real_norm_sq_eq v, sq]
  rfl

end EuclidVec

/-! ### Dirac, Cauchy–Riemann, and Euler differential operators -/

section DiracOperators

/-- The left Euclidean Dirac operator `D f (x) = ∑ i : Fin n, eᵢ · ∂ᵢ f (x)`. -/
def leftDirac (n : ℕ) (f : EuclideanSpace ℝ (Fin n) → CliffordAlgebra (realCliffordForm 0 n))
    (x : EuclideanSpace ℝ (Fin n)) : CliffordAlgebra (realCliffordForm 0 n) :=
  ∑ i : Fin n, euclidVec n (EuclideanSpace.single i 1) * fderiv ℝ f x (EuclideanSpace.single i 1)

theorem leftDirac_def (n : ℕ)
    (f : EuclideanSpace ℝ (Fin n) → CliffordAlgebra (realCliffordForm 0 n))
    (x : EuclideanSpace ℝ (Fin n)) :
    leftDirac n f x = ∑ i : Fin n,
      euclidVec n (EuclideanSpace.single i 1) * fderiv ℝ f x (EuclideanSpace.single i 1) := by rfl

/-- The right Euclidean Dirac operator `(f D)(x) = ∑ i : Fin n, ∂ᵢ f (x) · eᵢ`. -/
def rightDirac (n : ℕ) (f : EuclideanSpace ℝ (Fin n) → CliffordAlgebra (realCliffordForm 0 n))
    (x : EuclideanSpace ℝ (Fin n)) : CliffordAlgebra (realCliffordForm 0 n) :=
  ∑ i : Fin n, fderiv ℝ f x (EuclideanSpace.single i 1) * euclidVec n (EuclideanSpace.single i 1)

theorem rightDirac_def (n : ℕ)
    (f : EuclideanSpace ℝ (Fin n) → CliffordAlgebra (realCliffordForm 0 n))
    (x : EuclideanSpace ℝ (Fin n)) :
    rightDirac n f x = ∑ i : Fin n,
      fderiv ℝ f x (EuclideanSpace.single i 1) * euclidVec n (EuclideanSpace.single i 1) := by rfl

/-- The left generalized Cauchy–Riemann operator
`∂̄ f (x) = ∂₀ f (x) + ∑ i : Fin n, eᵢ · ∂_{i+1} f (x)` on `ℝⁿ⁺¹ → ℝₙ`. -/
def leftCauchyRiemann (n : ℕ)
    (f : EuclideanSpace ℝ (Fin (n + 1)) → CliffordAlgebra (realCliffordForm 0 n))
    (x : EuclideanSpace ℝ (Fin (n + 1))) : CliffordAlgebra (realCliffordForm 0 n) :=
  fderiv ℝ f x (EuclideanSpace.single 0 1) +
    ∑ i : Fin n,
      euclidVec n (EuclideanSpace.single i 1) * fderiv ℝ f x (EuclideanSpace.single i.succ 1)

theorem leftCauchyRiemann_def (n : ℕ)
    (f : EuclideanSpace ℝ (Fin (n + 1)) → CliffordAlgebra (realCliffordForm 0 n))
    (x : EuclideanSpace ℝ (Fin (n + 1))) :
    leftCauchyRiemann n f x = fderiv ℝ f x (EuclideanSpace.single 0 1) + ∑ i : Fin n,
      euclidVec n (EuclideanSpace.single i 1) * fderiv ℝ f x (EuclideanSpace.single i.succ 1) := by
  rfl

/-- `f : ℝⁿ⁺¹ → ℝₙ` is left monogenic on `s` if it is `C¹` on `s` and `leftCauchyRiemann n f = 0`
on `s`. -/
def IsLeftMonogenicOn (n : ℕ)
    (f : EuclideanSpace ℝ (Fin (n + 1)) → CliffordAlgebra (realCliffordForm 0 n))
    (s : Set (EuclideanSpace ℝ (Fin (n + 1)))) : Prop :=
  ContDiffOn ℝ 1 f s ∧ ∀ x ∈ s, leftCauchyRiemann n f x = 0

theorem isLeftMonogenicOn_def (n : ℕ)
    (f : EuclideanSpace ℝ (Fin (n + 1)) → CliffordAlgebra (realCliffordForm 0 n))
    (s : Set (EuclideanSpace ℝ (Fin (n + 1)))) :
    IsLeftMonogenicOn n f s ↔ ContDiffOn ℝ 1 f s ∧ ∀ x ∈ s, leftCauchyRiemann n f x = 0 := Iff.rfl

@[grind =] theorem isLeftMonogenicOn_iff (n : ℕ)
    (f : EuclideanSpace ℝ (Fin (n + 1)) → CliffordAlgebra (realCliffordForm 0 n))
    (s : Set (EuclideanSpace ℝ (Fin (n + 1)))) :
    IsLeftMonogenicOn n f s ↔ ContDiffOn ℝ 1 f s ∧ ∀ x ∈ s, leftCauchyRiemann n f x = 0 := Iff.rfl

/-- `f : ℝⁿ → ℝₙ` is left Dirac-monogenic on `s` if it is `C¹` on `s` and `leftDirac n f = 0` on
`s`. -/
def IsLeftDiracMonogenicOn (n : ℕ)
    (f : EuclideanSpace ℝ (Fin n) → CliffordAlgebra (realCliffordForm 0 n))
    (s : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  ContDiffOn ℝ 1 f s ∧ ∀ x ∈ s, leftDirac n f x = 0

theorem isLeftDiracMonogenicOn_def (n : ℕ)
    (f : EuclideanSpace ℝ (Fin n) → CliffordAlgebra (realCliffordForm 0 n))
    (s : Set (EuclideanSpace ℝ (Fin n))) :
    IsLeftDiracMonogenicOn n f s ↔ ContDiffOn ℝ 1 f s ∧ ∀ x ∈ s, leftDirac n f x = 0 := Iff.rfl

@[grind =] theorem isLeftDiracMonogenicOn_iff (n : ℕ)
    (f : EuclideanSpace ℝ (Fin n) → CliffordAlgebra (realCliffordForm 0 n))
    (s : Set (EuclideanSpace ℝ (Fin n))) :
    IsLeftDiracMonogenicOn n f s ↔ ContDiffOn ℝ 1 f s ∧ ∀ x ∈ s, leftDirac n f x = 0 := Iff.rfl

/-- The radial Euler differential operator `𝔼 f (x) = (D f (x))(x)` on a real normed space. -/
def eulerOp {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (f : E → F) (x : E) : F := fderiv ℝ f x x

theorem eulerOp_def {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (f : E → F) (x : E) :
    eulerOp f x = fderiv ℝ f x x := by rfl

@[simp, grind =] theorem eulerOp_apply {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (f : E → F) (x : E) :
    eulerOp f x = fderiv ℝ f x x := by rfl

/-- Coordinate expansion of the Euler operator on `EuclideanSpace ℝ (Fin n)`. -/
theorem eulerOp_euclidean_eq {n : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : EuclideanSpace ℝ (Fin n) → F} {x : EuclideanSpace ℝ (Fin n)} :
    eulerOp f x = ∑ i : Fin n, x i • fderiv ℝ f x (EuclideanSpace.single i 1) := by
  simpa only [eulerOp_apply, map_sum, map_smul] using
    congrArg (fderiv ℝ f x) (euclideanSpace_eq_sum_single x)

section DiracCalculus

local notation "Eucl" => fun (m : ℕ) ↦ EuclideanSpace ℝ (Fin m)
local notation "Cl" => fun (m : ℕ) ↦ CliffordAlgebra (realCliffordForm 0 m)

variable {n : ℕ} {f g : Eucl n → Cl n} {x : Eucl n}

@[simp] theorem leftDirac_const (c : Cl n) (x : Eucl n) : leftDirac n (fun _ ↦ c) x = 0 := by
  simp [leftDirac_def]

@[simp] theorem rightDirac_const (c : Cl n) (x : Eucl n) : rightDirac n (fun _ ↦ c) x = 0 := by
  simp [rightDirac_def]

@[simp] theorem leftCauchyRiemann_const (c : Cl n) (x : Eucl (n + 1)) :
    leftCauchyRiemann n (fun _ ↦ c) x = 0 := by simp [leftCauchyRiemann_def]

theorem leftDirac_add (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    leftDirac n (fun y ↦ f y + g y) x = leftDirac n f x + leftDirac n g x := by
  simp only [leftDirac_def, fderiv_fun_add hf hg, FunLike.coe_add, Pi.add_apply, mul_add,
    Finset.sum_add_distrib]

theorem rightDirac_add (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    rightDirac n (fun y ↦ f y + g y) x = rightDirac n f x + rightDirac n g x := by
  simp only [rightDirac_def, fderiv_fun_add hf hg, FunLike.coe_add, Pi.add_apply, add_mul,
    Finset.sum_add_distrib]

theorem leftDirac_sub (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    leftDirac n (fun y ↦ f y - g y) x = leftDirac n f x - leftDirac n g x := by
  simp only [leftDirac_def, fderiv_fun_sub hf hg, FunLike.coe_sub, Pi.sub_apply, mul_sub,
    Finset.sum_sub_distrib]

theorem rightDirac_sub (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    rightDirac n (fun y ↦ f y - g y) x = rightDirac n f x - rightDirac n g x := by
  simp only [rightDirac_def, fderiv_fun_sub hf hg, FunLike.coe_sub, Pi.sub_apply, sub_mul,
    Finset.sum_sub_distrib]

@[simp] theorem leftDirac_neg (f : Eucl n → Cl n) (x : Eucl n) :
    leftDirac n (fun y ↦ -f y) x = -leftDirac n f x := by
  simp only [leftDirac_def, fderiv_fun_neg, FunLike.coe_neg, Pi.neg_apply, mul_neg,
    Finset.sum_neg_distrib]

@[simp] theorem rightDirac_neg (f : Eucl n → Cl n) (x : Eucl n) :
    rightDirac n (fun y ↦ -f y) x = -rightDirac n f x := by
  simp only [rightDirac_def, fderiv_fun_neg, FunLike.coe_neg, Pi.neg_apply, neg_mul,
    Finset.sum_neg_distrib]

theorem leftDirac_smul (c : ℝ) (hf : DifferentiableAt ℝ f x) :
    leftDirac n (fun y ↦ c • f y) x = c • leftDirac n f x := by
  simp only [leftDirac_def, fderiv_fun_const_smul hf c, FunLike.coe_smul, Pi.smul_apply,
    mul_smul_comm, Finset.smul_sum]

theorem rightDirac_smul (c : ℝ) (hf : DifferentiableAt ℝ f x) :
    rightDirac n (fun y ↦ c • f y) x = c • rightDirac n f x := by
  simp only [rightDirac_def, fderiv_fun_const_smul hf c, FunLike.coe_smul, Pi.smul_apply,
    smul_mul_assoc, Finset.smul_sum]

theorem leftDirac_mul_const (c : Cl n) (hf : DifferentiableAt ℝ f x) :
    leftDirac n (fun y ↦ f y * c) x = leftDirac n f x * c := by
  let Rmul := (ContinuousLinearMap.mul ℝ (Cl n)).flip c
  have hfd : fderiv ℝ (fun y ↦ Rmul (f y)) x = Rmul ∘L fderiv ℝ f x :=
    (Rmul.hasFDerivAt.comp x hf.hasFDerivAt).fderiv
  change leftDirac n (fun y ↦ Rmul (f y)) x = leftDirac n f x * c
  rw [leftDirac_def, leftDirac_def, hfd, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ ↦ by
    simp only [Rmul, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
      ContinuousLinearMap.mul_apply', mul_assoc]

theorem rightDirac_const_mul (c : Cl n) (hf : DifferentiableAt ℝ f x) :
    rightDirac n (fun y ↦ c * f y) x = c * rightDirac n f x := by
  let Lmul := ContinuousLinearMap.mul ℝ (Cl n) c
  have hfd : fderiv ℝ (fun y ↦ Lmul (f y)) x = Lmul ∘L fderiv ℝ f x :=
    (Lmul.hasFDerivAt.comp x hf.hasFDerivAt).fderiv
  change rightDirac n (fun y ↦ Lmul (f y)) x = c * rightDirac n f x
  rw [rightDirac_def, rightDirac_def, hfd, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by
    simp only [Lmul, ContinuousLinearMap.comp_apply, ContinuousLinearMap.mul_apply', mul_assoc]

theorem leftDirac_const_mul (r : ℝ) (hf : DifferentiableAt ℝ f x) :
    leftDirac n (fun y ↦ algebraMap ℝ _ r * f y) x = algebraMap ℝ _ r * leftDirac n f x := by
  simpa only [Algebra.smul_def] using leftDirac_smul r hf

theorem rightDirac_mul_const (r : ℝ) (hf : DifferentiableAt ℝ f x) :
    rightDirac n (fun y ↦ f y * algebraMap ℝ _ r) x = rightDirac n f x * algebraMap ℝ _ r := by
  have h : (fun y ↦ f y * algebraMap ℝ (Cl n) r) = fun y ↦ r • f y :=
    funext fun y ↦ by rw [← Algebra.commutes, ← Algebra.smul_def]
  rw [h, rightDirac_smul r hf, Algebra.smul_def, Algebra.commutes]

theorem leftDirac_comp_add_right (f : Eucl n → Cl n) (a x : Eucl n) :
    leftDirac n (fun y ↦ f (y + a)) x = leftDirac n f (x + a) := by
  simp only [leftDirac_def, fderiv_comp_add_right]

theorem rightDirac_comp_add_right (f : Eucl n → Cl n) (a x : Eucl n) :
    rightDirac n (fun y ↦ f (y + a)) x = rightDirac n f (x + a) := by
  simp only [rightDirac_def, fderiv_comp_add_right]

theorem leftDirac_comp_add_left (f : Eucl n → Cl n) (a x : Eucl n) :
    leftDirac n (fun y ↦ f (a + y)) x = leftDirac n f (a + x) := by
  simp only [leftDirac_def, fderiv_comp_add_left]

theorem rightDirac_comp_add_left (f : Eucl n → Cl n) (a x : Eucl n) :
    rightDirac n (fun y ↦ f (a + y)) x = rightDirac n f (a + x) := by
  simp only [rightDirac_def, fderiv_comp_add_left]

theorem leftDirac_comp_sub_right (f : Eucl n → Cl n) (a x : Eucl n) :
    leftDirac n (fun y ↦ f (y - a)) x = leftDirac n f (x - a) := by
  simp only [leftDirac_def, fderiv_comp_sub]

theorem rightDirac_comp_sub_right (f : Eucl n → Cl n) (a x : Eucl n) :
    rightDirac n (fun y ↦ f (y - a)) x = rightDirac n f (x - a) := by
  simp only [rightDirac_def, fderiv_comp_sub]

private theorem fderiv_comp_sub_left {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] (h : V → W) (a x : V) :
    fderiv ℝ (fun y ↦ h (a - y)) x = -fderiv ℝ h (a - x) := by
  let g : V → W := fun z ↦ h (a + z)
  rw [show (fun y ↦ h (a - y)) = fun y ↦ g ((-1 : ℝ) • y) from
    funext fun y ↦ by simp [g, sub_eq_add_neg], fderiv_comp_smul (-1 : ℝ) (f := g), neg_one_smul]
  simp [g, fderiv_comp_add_left, sub_eq_add_neg]

theorem leftDirac_comp_sub_left (f : Eucl n → Cl n) (a x : Eucl n) :
    leftDirac n (fun y ↦ f (a - y)) x = -leftDirac n f (a - x) := by
  simp only [leftDirac_def, fderiv_comp_sub_left, FunLike.coe_neg, Pi.neg_apply, mul_neg,
    Finset.sum_neg_distrib]

theorem rightDirac_comp_sub_left (f : Eucl n → Cl n) (a x : Eucl n) :
    rightDirac n (fun y ↦ f (a - y)) x = -rightDirac n f (a - x) := by
  simp only [rightDirac_def, fderiv_comp_sub_left, FunLike.coe_neg, Pi.neg_apply, neg_mul,
    Finset.sum_neg_distrib]

theorem leftDirac_congr_of_eventuallyEq (hfg : f =ᶠ[𝓝 x] g) :
    leftDirac n f x = leftDirac n g x := by simp only [leftDirac_def, hfg.fderiv_eq]

theorem rightDirac_congr_of_eventuallyEq (hfg : f =ᶠ[𝓝 x] g) :
    rightDirac n f x = rightDirac n g x := by simp only [rightDirac_def, hfg.fderiv_eq]

/-- Dilation rule for the left Euclidean Dirac operator: `D_x (f(c • x)) = c • (D f)(c • x)`. -/
theorem leftDirac_comp_smul (c : ℝ) (f : Eucl n → Cl n) (x : Eucl n) :
    leftDirac n (fun y ↦ f (c • y)) x = c • leftDirac n f (c • x) := by
  simp only [leftDirac_def, fderiv_comp_smul, FunLike.coe_smul, Pi.smul_apply, mul_smul_comm,
    Finset.smul_sum]

/-- Dilation rule for the right Euclidean Dirac operator: `(f(c • ·) D_x)(x) = c • (f D)(c • x)`. -/
theorem rightDirac_comp_smul (c : ℝ) (f : Eucl n → Cl n) (x : Eucl n) :
    rightDirac n (fun y ↦ f (c • y)) x = c • rightDirac n f (c • x) := by
  simp only [rightDirac_def, fderiv_comp_smul, FunLike.coe_smul, Pi.smul_apply, smul_mul_assoc,
    Finset.smul_sum]

/-- Left and right Euclidean Dirac operators coincide on centrally embedded scalar functions
`y ↦ algebraMap ℝ _ (φ y)`. -/
theorem leftDirac_algebraMap_eq_rightDirac {φ : Eucl n → ℝ} (hφ : DifferentiableAt ℝ φ x) :
    leftDirac n (fun y ↦ algebraMap ℝ (Cl n) (φ y)) x =
      rightDirac n (fun y ↦ algebraMap ℝ (Cl n) (φ y)) x := by
  let algL := (Algebra.linearMap ℝ (Cl n)).toContinuousLinearMap
  change leftDirac n (algL ∘ φ) x = rightDirac n (algL ∘ φ) x
  have hfd := (algL.hasFDerivAt.comp x hφ.hasFDerivAt).fderiv
  rw [leftDirac_def, rightDirac_def, hfd]
  exact Finset.sum_congr rfl fun i _ ↦ by
    change euclidVec n (EuclideanSpace.single i 1) *
        algebraMap ℝ (Cl n) (fderiv ℝ φ x (EuclideanSpace.single i 1)) =
      algebraMap ℝ (Cl n) (fderiv ℝ φ x (EuclideanSpace.single i 1)) *
        euclidVec n (EuclideanSpace.single i 1)
    exact (Algebra.commutes _ _).symm

/-- Scalar-multiplication product rule for the left Euclidean Dirac operator:
`D(φ • f)(x) = D(algebraMap ℝ _ ∘ φ)(x) * f(x) + φ(x) • (D f)(x)`. -/
theorem leftDirac_algebraMap_mul {φ : Eucl n → ℝ} (hφ : DifferentiableAt ℝ φ x)
    (hf : DifferentiableAt ℝ f x) :
    leftDirac n (fun y ↦ algebraMap ℝ (Cl n) (φ y) * f y) x =
      leftDirac n (fun y ↦ algebraMap ℝ (Cl n) (φ y)) x * f x +
        algebraMap ℝ (Cl n) (φ x) * leftDirac n f x := by
  let algL := (Algebra.linearMap ℝ (Cl n)).toContinuousLinearMap
  have hfun : (fun y ↦ algebraMap ℝ (Cl n) (φ y) * f y) = φ • f :=
    funext fun y ↦ (Algebra.smul_def (φ y) (f y)).symm
  have hfd := (hφ.hasFDerivAt.smul hf.hasFDerivAt).fderiv
  have hfd_alg := (algL.hasFDerivAt.comp x hφ.hasFDerivAt).fderiv
  change leftDirac n (fun y ↦ algebraMap ℝ (Cl n) (φ y) * f y) x =
    leftDirac n (algL ∘ φ) x * f x + algebraMap ℝ (Cl n) (φ x) * leftDirac n f x
  rw [hfun, leftDirac_def, leftDirac_def, leftDirac_def, hfd, hfd_alg, Finset.sum_mul,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.comp_apply, algL,
    LinearMap.coe_toContinuousLinearMap', Algebra.linearMap_apply]
  have h1 : euclidVec n (EuclideanSpace.single i 1) * (φ x • fderiv ℝ f x
        (EuclideanSpace.single i 1)) =
      algebraMap ℝ (Cl n) (φ x) *
        (euclidVec n (EuclideanSpace.single i 1) * fderiv ℝ f x (EuclideanSpace.single i 1)) := by
    rw [mul_smul_comm, Algebra.smul_def]
  have h2 : euclidVec n (EuclideanSpace.single i 1) *
        (fderiv ℝ φ x (EuclideanSpace.single i 1) • f x) =
      (euclidVec n (EuclideanSpace.single i 1) *
        algebraMap ℝ (Cl n) (fderiv ℝ φ x (EuclideanSpace.single i 1))) * f x := by
    rw [mul_smul_comm, Algebra.smul_def, ← mul_assoc,
      Algebra.commutes (fderiv ℝ φ x (EuclideanSpace.single i 1))]
  rw [mul_add, h1, h2]
  exact add_comm _ _

/-- Scalar-multiplication product rule for the right Euclidean Dirac operator:
`((φ • f) D)(x) = f(x) * ((algebraMap ℝ _ ∘ φ) D)(x) + φ(x) • (f D)(x)`. -/
theorem rightDirac_algebraMap_mul {φ : Eucl n → ℝ} (hφ : DifferentiableAt ℝ φ x)
    (hf : DifferentiableAt ℝ f x) :
    rightDirac n (fun y ↦ algebraMap ℝ (Cl n) (φ y) * f y) x =
      f x * rightDirac n (fun y ↦ algebraMap ℝ (Cl n) (φ y)) x +
        algebraMap ℝ (Cl n) (φ x) * rightDirac n f x := by
  let algL := (Algebra.linearMap ℝ (Cl n)).toContinuousLinearMap
  have hfun : (fun y ↦ algebraMap ℝ (Cl n) (φ y) * f y) = φ • f :=
    funext fun y ↦ (Algebra.smul_def (φ y) (f y)).symm
  have hfd := (hφ.hasFDerivAt.smul hf.hasFDerivAt).fderiv
  have hfd_alg := (algL.hasFDerivAt.comp x hφ.hasFDerivAt).fderiv
  change rightDirac n (fun y ↦ algebraMap ℝ (Cl n) (φ y) * f y) x =
    f x * rightDirac n (algL ∘ φ) x + algebraMap ℝ (Cl n) (φ x) * rightDirac n f x
  rw [hfun, rightDirac_def, rightDirac_def, rightDirac_def, hfd, hfd_alg, Finset.mul_sum,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.comp_apply, algL,
    LinearMap.coe_toContinuousLinearMap', Algebra.linearMap_apply]
  have h1 : (φ x • fderiv ℝ f x (EuclideanSpace.single i 1)) *
        euclidVec n (EuclideanSpace.single i 1) =
      algebraMap ℝ (Cl n) (φ x) *
        (fderiv ℝ f x (EuclideanSpace.single i 1) * euclidVec n (EuclideanSpace.single i 1)) := by
    rw [smul_mul_assoc, Algebra.smul_def]
  have h2 : (fderiv ℝ φ x (EuclideanSpace.single i 1) • f x) *
        euclidVec n (EuclideanSpace.single i 1) =
      f x * (algebraMap ℝ (Cl n) (fderiv ℝ φ x (EuclideanSpace.single i 1)) *
        euclidVec n (EuclideanSpace.single i 1)) := by
    rw [smul_mul_assoc, Algebra.smul_def, ← mul_assoc,
      Algebra.commutes (fderiv ℝ φ x (EuclideanSpace.single i 1)) (f x), mul_assoc]
  rw [add_mul, h1, h2]
  exact add_comm _ _

/-! #### Radial power differentiation formulas -/

private theorem hasFDerivAt_rpow_norm (α : ℝ) {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖ ^ α)
      ((α * ‖x‖ ^ (α - 2)) • innerSL ℝ x) x := by
  have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hrpow : HasDerivAt (fun t : ℝ ↦ t ^ α) (α * ‖x‖ ^ (α - 1)) ‖x‖ :=
    Real.hasDerivAt_rpow_const (Or.inl hpos.ne')
  have hnorm : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖)
      (‖x‖⁻¹ • innerSL ℝ x) x := by
    have hcomp := (Real.hasDerivAt_sqrt (pow_ne_zero 2 hpos.ne')).comp_hasFDerivAt x
      (hasFDerivAt_id x).norm_sq
    rw [show (Real.sqrt ∘ fun y : EuclideanSpace ℝ (Fin n) ↦ ‖id y‖ ^ 2) = fun y ↦ ‖y‖ from
      funext fun y ↦ Real.sqrt_sq (norm_nonneg y)] at hcomp
    refine hcomp.congr_fderiv (ContinuousLinearMap.ext fun y ↦ ?_)
    simp only [Real.sqrt_sq hpos.le, FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.comp_id,
      innerSL_apply_apply, id_eq, nsmul_eq_mul, Nat.cast_ofNat, Pi.mul_apply, Pi.ofNat_apply,
      smul_eq_mul]
    field_simp [hpos.ne']
  refine (hrpow.comp_hasFDerivAt x hnorm).congr_fderiv (ContinuousLinearMap.ext fun y ↦ ?_)
  simp only [FunLike.coe_smul, Pi.smul_apply, innerSL_apply_apply, smul_eq_mul]
  have hpow : ‖x‖ ^ (α - 1) * ‖x‖⁻¹ = ‖x‖ ^ (α - 2) := by
    rw [← Real.rpow_neg_one, ← Real.rpow_add hpos]; congr 1; ring
  calc (α * ‖x‖ ^ (α - 1)) * (‖x‖⁻¹ * ⟪x, y⟫)
      = α * (‖x‖ ^ (α - 1) * ‖x‖⁻¹) * ⟪x, y⟫ := by ring
    _ = (α * ‖x‖ ^ (α - 2)) * ⟪x, y⟫ := by rw [hpow]

private theorem sum_euclidVec_single_mul_self (n : ℕ) :
    ∑ i : Fin n, euclidVec n (EuclideanSpace.single i 1) * euclidVec n (EuclideanSpace.single i 1) =
      algebraMap ℝ (CliffordAlgebra (realCliffordForm 0 n)) (-(n : ℝ)) := by
  simp only [euclidVec_single_mul_self, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_neg, nsmul_eq_mul, mul_one, map_neg, map_natCast]

private theorem dirac_algebraMap_rpow_norm (α : ℝ) {x : Eucl n} (hx : x ≠ 0) :
    leftDirac n (fun y ↦ algebraMap ℝ (Cl n) (‖y‖ ^ α)) x = (α * ‖x‖ ^ (α - 2)) • euclidVec n x ∧
      rightDirac n (fun y ↦ algebraMap ℝ (Cl n) (‖y‖ ^ α)) x =
        (α * ‖x‖ ^ (α - 2)) • euclidVec n x := by
  let algL := (Algebra.linearMap ℝ (Cl n)).toContinuousLinearMap
  have hfd := (algL.hasFDerivAt.comp x (hasFDerivAt_rpow_norm α hx)).fderiv
  have happ : ∀ i : Fin n, (algL ∘L ((α * ‖x‖ ^ (α - 2)) • innerSL ℝ x))
      (EuclideanSpace.single i 1) = algebraMap ℝ (Cl n) (α * ‖x‖ ^ (α - 2) * x i) := fun i ↦ by
    simp only [algL, ContinuousLinearMap.comp_apply, FunLike.coe_smul, Pi.smul_apply,
      innerSL_apply_apply, LinearMap.coe_toContinuousLinearMap', Algebra.linearMap_apply,
      EuclideanSpace.inner_single_right, one_mul, starRingEnd_apply, star_trivial, smul_eq_mul,
      mul_comm]
  constructor
  · change leftDirac n (algL ∘ fun y ↦ ‖y‖ ^ α) x = _
    rw [leftDirac_def, hfd, euclidVec_eq_sum n x, Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [happ i, ← Algebra.commutes, ← Algebra.smul_def, smul_smul]
  · change rightDirac n (algL ∘ fun y ↦ ‖y‖ ^ α) x = _
    rw [rightDirac_def, hfd, euclidVec_eq_sum n x, Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [happ i, ← Algebra.smul_def, smul_smul]

/-- Left Dirac derivative of `y ↦ ‖y‖ ^ α` away from `0`: `D (‖·‖^α)(x) = α ‖x‖^(α - 2) x`. -/
theorem leftDirac_algebraMap_rpow_norm (α : ℝ) {x : Eucl n} (hx : x ≠ 0) :
    leftDirac n (fun y ↦ algebraMap ℝ (Cl n) (‖y‖ ^ α)) x = (α * ‖x‖ ^ (α - 2)) • euclidVec n x :=
  (dirac_algebraMap_rpow_norm α hx).1

/-- Right Dirac derivative of `y ↦ ‖y‖ ^ α` away from `0`: `(‖·‖^α D)(x) = α ‖x‖^(α - 2) x`. -/
theorem rightDirac_algebraMap_rpow_norm (α : ℝ) {x : Eucl n} (hx : x ≠ 0) :
    rightDirac n (fun y ↦ algebraMap ℝ (Cl n) (‖y‖ ^ α)) x = (α * ‖x‖ ^ (α - 2)) • euclidVec n x :=
  (dirac_algebraMap_rpow_norm α hx).2

private theorem rpow_dirac_scalar_simplify (n : ℕ) (α r : ℝ) (hr : 0 < r) :
    r ^ α * -(n : ℝ) + α * r ^ (α - 2) * -(r ^ 2) = -((n : ℝ) + α) * r ^ α := by
  have hpow : r ^ (α - 2) * r ^ (2 : ℕ) = r ^ α := by
    rw [show (r ^ (2 : ℕ)) = r ^ (2 : ℝ) by norm_cast, ← Real.rpow_add hr]; congr 1; ring
  calc r ^ α * -(n : ℝ) + α * r ^ (α - 2) * -(r ^ 2)
      = -(n : ℝ) * r ^ α - α * (r ^ (α - 2) * r ^ 2) := by ring
    _ = -((n : ℝ) + α) * r ^ α := by rw [hpow]; ring

/-- Left Dirac derivative of `y ↦ ‖y‖ ^ α • y` away from `0`: `-(n + α) ‖x‖^α`. -/
theorem leftDirac_rpow_norm_smul_euclidVec (α : ℝ) {x : Eucl n} (hx : x ≠ 0) :
    leftDirac n (fun y ↦ (‖y‖ ^ α) • euclidVec n y) x =
      algebraMap ℝ (Cl n) (-((n : ℝ) + α) * ‖x‖ ^ α) := by
  have hfd : fderiv ℝ (fun y : Eucl n ↦ (‖y‖ ^ α) • euclidVec n y) x =
      (‖x‖ ^ α) • euclidVecL n + ((α * ‖x‖ ^ (α - 2)) • innerSL ℝ x).smulRight (euclidVec n x) :=
    ((hasFDerivAt_rpow_norm α hx).smul (hasFDerivAt_euclidVec n x)).fderiv
  have hsum : ∑ i : Fin n, euclidVec n (EuclideanSpace.single i 1) *
        (((‖x‖ ^ α) • euclidVecL n + ((α * ‖x‖ ^ (α - 2)) • innerSL ℝ x).smulRight (euclidVec n x))
          (EuclideanSpace.single i 1)) =
      (‖x‖ ^ α) • (∑ i : Fin n, euclidVec n (EuclideanSpace.single i 1) *
          euclidVec n (EuclideanSpace.single i 1)) +
        (α * ‖x‖ ^ (α - 2)) • (euclidVec n x * euclidVec n x) := by
    simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
      ContinuousLinearMap.smulRight_apply, euclidVecL_apply, innerSL_apply_apply,
      EuclideanSpace.inner_single_right, one_mul, starRingEnd_apply, star_trivial, smul_eq_mul,
      mul_add, Finset.sum_add_distrib, mul_smul_comm, Finset.smul_sum]
    congr 1; rw [euclidVec_eq_sum n x, Finset.sum_mul, Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [smul_mul_assoc, smul_smul, mul_comm]
  rw [leftDirac_def, hfd, hsum, sum_euclidVec_single_mul_self, euclidVec_mul_self,
    Algebra.smul_def, Algebra.smul_def, ← map_mul, ← map_mul, ← map_add,
    rpow_dirac_scalar_simplify n α ‖x‖ (norm_pos_iff.mpr hx)]

/-- Right Dirac derivative of `y ↦ ‖y‖ ^ α • y` away from `0`: `-(n + α) ‖x‖^α`. -/
theorem rightDirac_rpow_norm_smul_euclidVec (α : ℝ) {x : Eucl n} (hx : x ≠ 0) :
    rightDirac n (fun y ↦ (‖y‖ ^ α) • euclidVec n y) x =
      algebraMap ℝ (Cl n) (-((n : ℝ) + α) * ‖x‖ ^ α) := by
  have hfd : fderiv ℝ (fun y : Eucl n ↦ (‖y‖ ^ α) • euclidVec n y) x =
      (‖x‖ ^ α) • euclidVecL n + ((α * ‖x‖ ^ (α - 2)) • innerSL ℝ x).smulRight (euclidVec n x) :=
    ((hasFDerivAt_rpow_norm α hx).smul (hasFDerivAt_euclidVec n x)).fderiv
  have hsum : ∑ i : Fin n, (((‖x‖ ^ α) • euclidVecL n +
          ((α * ‖x‖ ^ (α - 2)) • innerSL ℝ x).smulRight (euclidVec n x))
          (EuclideanSpace.single i 1)) * euclidVec n (EuclideanSpace.single i 1) =
      (‖x‖ ^ α) • (∑ i : Fin n, euclidVec n (EuclideanSpace.single i 1) *
          euclidVec n (EuclideanSpace.single i 1)) +
        (α * ‖x‖ ^ (α - 2)) • (euclidVec n x * euclidVec n x) := by
    simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
      ContinuousLinearMap.smulRight_apply, euclidVecL_apply, innerSL_apply_apply,
      EuclideanSpace.inner_single_right, one_mul, starRingEnd_apply, star_trivial, smul_eq_mul,
      add_mul, Finset.sum_add_distrib, smul_mul_assoc, Finset.smul_sum]
    congr 1; rw [euclidVec_eq_sum n x, Finset.mul_sum, Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [mul_smul_comm, smul_smul, mul_comm]
  rw [rightDirac_def, hfd, hsum, sum_euclidVec_single_mul_self, euclidVec_mul_self,
    Algebra.smul_def, Algebra.smul_def, ← map_mul, ← map_mul, ← map_add,
    rpow_dirac_scalar_simplify n α ‖x‖ (norm_pos_iff.mpr hx)]

/-! #### Factorization of the Euclidean Laplacian -/

private theorem clifford_anticomm_double_sum {n : ℕ} (a : Fin n → Fin n → Cl n)
    (hsymm : ∀ i j : Fin n, a i j = a j i) :
    (∑ i : Fin n, ∑ j : Fin n, euclidVec n (EuclideanSpace.single i 1) *
        (euclidVec n (EuclideanSpace.single j 1) * a i j)) = -(∑ i : Fin n, a i i) ∧
    (∑ i : Fin n, ∑ j : Fin n, (a i j * euclidVec n (EuclideanSpace.single j 1)) *
        euclidVec n (EuclideanSpace.single i 1)) = -(∑ i : Fin n, a i i) := by
  have h1 : ∀ S : Fin n → Fin n → Cl n,
      (∀ i j, S i j + S j i = if i = j then (-2 : ℝ) • a i i else 0) →
      (∑ i : Fin n, ∑ j : Fin n, S i j) = -(∑ i : Fin n, a i i) := fun S hS ↦ by
    have htwo : (2 : ℝ) • (∑ i : Fin n, ∑ j : Fin n, S i j) =
        (-2 : ℝ) • (∑ i : Fin n, a i i) := by
      rw [two_smul]
      conv_lhs => rhs; rw [Finset.sum_comm]
      rw [← Finset.sum_add_distrib]
      calc (∑ i : Fin n, (∑ j : Fin n, S i j + ∑ j : Fin n, S j i))
          = ∑ i : Fin n, ∑ j : Fin n, (S i j + S j i) :=
            Finset.sum_congr rfl fun i _ ↦ (Finset.sum_add_distrib).symm
        _ = ∑ i : Fin n, (-2 : ℝ) • a i i := Finset.sum_congr rfl fun i _ ↦ by
            simp_rw [hS i]; simp
        _ = (-2 : ℝ) • ∑ i : Fin n, a i i := (Finset.smul_sum).symm
    have hsm := congrArg ((2 : ℝ)⁻¹ • ·) htwo
    simpa [smul_smul, neg_one_smul] using hsm
  refine ⟨h1 _ fun i j ↦ ?_, h1 _ fun i j ↦ ?_⟩
  · by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte, ← mul_assoc, euclidVec_single_mul_self, neg_one_mul, ← neg_add,
        ← two_smul ℝ (a i i), neg_smul]
    · simp only [hij, ↓reduceIte, ← mul_assoc, hsymm j i, ← add_mul,
        euclidVec_single_mul_swap (Ne.symm hij), add_neg_cancel, zero_mul]
  · by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte, mul_assoc, euclidVec_single_mul_self, mul_neg, mul_one, ← neg_add,
        ← two_smul ℝ (a i i), neg_smul]
    · simp only [hij, ↓reduceIte, mul_assoc, hsymm j i, ← mul_add,
        euclidVec_single_mul_swap hij, add_neg_cancel, mul_zero]

/-- Factorization of the Euclidean Laplacian via the left Dirac operator: for `f` twice
continuously differentiable at `x`,
`(D (D f))(x) = -∑ i, ∂ᵢ(∂ᵢ f)(x)`. -/
theorem leftDirac_leftDirac_eq_neg_laplacian (hf : ContDiffAt ℝ 2 f x) :
    leftDirac n (leftDirac n f) x =
      -(∑ i : Fin n, fderiv ℝ (fun y ↦ fderiv ℝ f y (EuclideanSpace.single i 1)) x
          (EuclideanSpace.single i 1)) := by
  have hfd_diff : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hpart_diff : ∀ j : Fin n,
      HasFDerivAt (fun y ↦ fderiv ℝ f y (EuclideanSpace.single j 1))
        ((ContinuousLinearMap.apply ℝ (Cl n) (EuclideanSpace.single j 1)).comp
          (fderiv ℝ (fderiv ℝ f) x)) x := fun j ↦
    (hfd_diff.hasFDerivAt.clm_apply (hasFDerivAt_const (EuclideanSpace.single j 1) x)).congr_fderiv
      (ContinuousLinearMap.ext fun v ↦ by simp)
  have hsum_fd : fderiv ℝ (leftDirac n f) x =
      ∑ j : Fin n, (ContinuousLinearMap.mul ℝ (Cl n)
        (euclidVec n (EuclideanSpace.single j 1))).comp
        (fderiv ℝ (fun y ↦ fderiv ℝ f y (EuclideanSpace.single j 1)) x) := by
    rw [show leftDirac n f = fun y ↦ ∑ j : Fin n, euclidVec n (EuclideanSpace.single j 1) *
      fderiv ℝ f y (EuclideanSpace.single j 1) from funext (leftDirac_def n f)]
    refine (HasFDerivAt.fun_sum fun j _ ↦ ?_).fderiv
    exact (ContinuousLinearMap.mul ℝ (Cl n)
      (euclidVec n (EuclideanSpace.single j 1))).hasFDerivAt.comp x
      (hpart_diff j |>.differentiableAt.hasFDerivAt)
  have hsymm_f : IsSymmSndFDerivAt ℝ f x := hf.isSymmSndFDerivAt (by simp)
  have hsymm : ∀ i j : Fin n,
      fderiv ℝ (fun y ↦ fderiv ℝ f y (EuclideanSpace.single j 1)) x (EuclideanSpace.single i 1) =
        fderiv ℝ (fun y ↦ fderiv ℝ f y (EuclideanSpace.single i 1)) x
          (EuclideanSpace.single j 1) := fun i j ↦ by
    rw [(hpart_diff j).fderiv, (hpart_diff i).fderiv]
    simpa [ContinuousLinearMap.comp_apply] using
      hsymm_f (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)
  rw [leftDirac_def, hsum_fd]
  simp only [FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.mul_apply', Finset.mul_sum]
  exact (clifford_anticomm_double_sum
    (fun i j ↦ fderiv ℝ (fun y ↦ fderiv ℝ f y (EuclideanSpace.single j 1)) x
      (EuclideanSpace.single i 1)) hsymm).1

/-- Factorization of the Euclidean Laplacian via the right Dirac operator: for `f` twice
continuously differentiable at `x`,
`((f D) D)(x) = -∑ i, ∂ᵢ(∂ᵢ f)(x)`. -/
theorem rightDirac_rightDirac_eq_neg_laplacian (hf : ContDiffAt ℝ 2 f x) :
    rightDirac n (rightDirac n f) x =
      -(∑ i : Fin n, fderiv ℝ (fun y ↦ fderiv ℝ f y (EuclideanSpace.single i 1)) x
          (EuclideanSpace.single i 1)) := by
  have hfd_diff : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hpart_diff : ∀ j : Fin n,
      HasFDerivAt (fun y ↦ fderiv ℝ f y (EuclideanSpace.single j 1))
        ((ContinuousLinearMap.apply ℝ (Cl n) (EuclideanSpace.single j 1)).comp
          (fderiv ℝ (fderiv ℝ f) x)) x := fun j ↦
    (hfd_diff.hasFDerivAt.clm_apply (hasFDerivAt_const (EuclideanSpace.single j 1) x)).congr_fderiv
      (ContinuousLinearMap.ext fun v ↦ by simp)
  have hsum_fd : fderiv ℝ (rightDirac n f) x =
      ∑ j : Fin n, ((ContinuousLinearMap.mul ℝ (Cl n)).flip
        (euclidVec n (EuclideanSpace.single j 1))).comp
        (fderiv ℝ (fun y ↦ fderiv ℝ f y (EuclideanSpace.single j 1)) x) := by
    rw [show rightDirac n f = fun y ↦ ∑ j : Fin n,
      fderiv ℝ f y (EuclideanSpace.single j 1) * euclidVec n (EuclideanSpace.single j 1) from
      funext (rightDirac_def n f)]
    refine (HasFDerivAt.fun_sum fun j _ ↦ ?_).fderiv
    exact ((ContinuousLinearMap.mul ℝ (Cl n)).flip
      (euclidVec n (EuclideanSpace.single j 1))).hasFDerivAt.comp x
      (hpart_diff j |>.differentiableAt.hasFDerivAt)
  have hsymm_f : IsSymmSndFDerivAt ℝ f x := hf.isSymmSndFDerivAt (by simp)
  have hsymm : ∀ i j : Fin n,
      fderiv ℝ (fun y ↦ fderiv ℝ f y (EuclideanSpace.single j 1)) x (EuclideanSpace.single i 1) =
        fderiv ℝ (fun y ↦ fderiv ℝ f y (EuclideanSpace.single i 1)) x
          (EuclideanSpace.single j 1) := fun i j ↦ by
    rw [(hpart_diff j).fderiv, (hpart_diff i).fderiv]
    simpa [ContinuousLinearMap.comp_apply] using
      hsymm_f (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)
  rw [rightDirac_def, hsum_fd]
  simp only [FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply, ContinuousLinearMap.mul_apply', Finset.sum_mul]
  exact (clifford_anticomm_double_sum
    (fun i j ↦ fderiv ℝ (fun y ↦ fderiv ℝ f y (EuclideanSpace.single j 1)) x
      (EuclideanSpace.single i 1)) hsymm).2

end DiracCalculus

end DiracOperators

/-! ### Poly-Cauchy constants and kernels -/

section PolyCauchy

/-- Normalization constants `C_{k, n}` for the Euclidean poly-Cauchy kernels of order `k` in `ℝⁿ`:
`C_{0, n} = 0`, `C_{1, n} = 1`, `C_{k+2, n} = C_{k+1, n} / (n - (k + 2))` when `k + 2` is even,
and `C_{k+2, n} = C_{k+1, n} / (k + 1)` when `k + 2` is odd. -/
def polyCauchyConst (n : ℕ) : ℕ → ℝ
  | 0 => 0
  | 1 => 1
  | k + 2 => if Even (k + 2) then polyCauchyConst n (k + 1) / ((n : ℝ) - (k + 2 : ℝ))
             else polyCauchyConst n (k + 1) / (k + 1 : ℝ)

@[simp, grind =] theorem polyCauchyConst_zero (n : ℕ) : polyCauchyConst n 0 = 0 := by rfl

@[simp, grind =] theorem polyCauchyConst_one (n : ℕ) : polyCauchyConst n 1 = 1 := by rfl

theorem polyCauchyConst_even (n k : ℕ) (hk : Even (k + 2)) :
    polyCauchyConst n (k + 2) = polyCauchyConst n (k + 1) / ((n : ℝ) - (k + 2 : ℝ)) := by
  simp [polyCauchyConst, hk]

theorem polyCauchyConst_odd (n k : ℕ) (hk : Odd (k + 2)) :
    polyCauchyConst n (k + 2) = polyCauchyConst n (k + 1) / (k + 1 : ℝ) := by
  simp [polyCauchyConst, Nat.not_even_iff_odd.mpr hk]

private theorem sub_nat_ne_zero_of_even {n j : ℕ} (he : Even (j + 2)) (hnk : Odd n ∨ j + 2 < n) :
    (n : ℝ) - (j + 2 : ℝ) ≠ 0 := fun hsub ↦ by
  have hreal : (n : ℝ) = ((j + 2 : ℕ) : ℝ) := by push_cast; linarith
  have hnat : n = j + 2 := Nat.cast_injective hreal
  rcases hnk with hodd | hlt
  · rw [hnat] at hodd; exact (Nat.not_even_iff_odd.mpr hodd) he
  · omega

/-- `polyCauchyConst n k ≠ 0` whenever `1 ≤ k` and `Odd n ∨ k < n`. -/
theorem polyCauchyConst_ne_zero {n k : ℕ} (hk : 1 ≤ k) (hnk : Odd n ∨ k < n) :
    polyCauchyConst n k ≠ 0 := by
  induction k with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero => simp
    | succ j =>
      have ih' := ih (by omega) (hnk.imp id fun hlt ↦ by omega)
      by_cases he : Even (j + 2)
      · rw [polyCauchyConst_even n j he]; exact div_ne_zero ih' (sub_nat_ne_zero_of_even he hnk)
      · rw [polyCauchyConst_odd n j (Nat.not_even_iff_odd.mp he)]
        exact div_ne_zero ih' (by positivity)

/-- The Euclidean poly-Cauchy kernel `E_{k, n}(z)` of order `k` in `ℝⁿ`: `0` for `k = 0`;
`(C_{k, n} / |S^{n-1}| · ‖z‖^{k - n - 1}) • z` for odd `k`;
`algebraMap ℝ _ (C_{k, n} / |S^{n-1}| · ‖z‖^{k - n})` for even `k ≠ 0`. -/
def polyCauchyKernel (n k : ℕ) (z : EuclideanSpace ℝ (Fin n)) :
    CliffordAlgebra (realCliffordForm 0 n) :=
  if k = 0 then 0
  else if Odd k then
    (polyCauchyConst n k / roundSphereVolume (n - 1) * ‖z‖ ^ ((k : ℝ) - (n : ℝ) - 1)) •
      euclidVec n z
  else
    algebraMap ℝ _ (polyCauchyConst n k / roundSphereVolume (n - 1) * ‖z‖ ^ ((k : ℝ) - (n : ℝ)))

theorem polyCauchyKernel_def (n k : ℕ) (z : EuclideanSpace ℝ (Fin n)) :
    polyCauchyKernel n k z = if k = 0 then 0
      else if Odd k then
        (polyCauchyConst n k / roundSphereVolume (n - 1) * ‖z‖ ^ ((k : ℝ) - (n : ℝ) - 1)) •
          euclidVec n z
      else algebraMap ℝ _
        (polyCauchyConst n k / roundSphereVolume (n - 1) * ‖z‖ ^ ((k : ℝ) - (n : ℝ))) := by rfl

@[simp, grind =] theorem polyCauchyKernel_zero (n : ℕ) (z : EuclideanSpace ℝ (Fin n)) :
    polyCauchyKernel n 0 z = 0 := by simp [polyCauchyKernel_def]

theorem polyCauchyKernel_one (n : ℕ) (z : EuclideanSpace ℝ (Fin n)) :
    polyCauchyKernel n 1 z =
      (1 / roundSphereVolume (n - 1) * ‖z‖ ^ (-(n : ℝ))) • euclidVec n z := by
  rw [polyCauchyKernel_def]; simp only [one_ne_zero, ↓reduceIte, odd_one, polyCauchyConst_one]
  congr 2; norm_num

theorem polyCauchyKernel_of_odd {n k : ℕ} (hk : Odd k) (z : EuclideanSpace ℝ (Fin n)) :
    polyCauchyKernel n k z =
      (polyCauchyConst n k / roundSphereVolume (n - 1) * ‖z‖ ^ ((k : ℝ) - (n : ℝ) - 1)) •
        euclidVec n z := by
  have hk0 : k ≠ 0 := by rintro rfl; exact Nat.not_odd_zero hk
  rw [polyCauchyKernel_def, ite_eq_right hk0, ite_eq_left hk]

theorem polyCauchyKernel_of_even {n k : ℕ} (hk0 : k ≠ 0) (hk : Even k)
    (z : EuclideanSpace ℝ (Fin n)) :
    polyCauchyKernel n k z = algebraMap ℝ _
      (polyCauchyConst n k / roundSphereVolume (n - 1) * ‖z‖ ^ ((k : ℝ) - (n : ℝ))) := by
  rw [polyCauchyKernel_def, ite_eq_right hk0, ite_eq_right (Nat.not_odd_iff_even.mpr hk)]

/-- Parity of `polyCauchyKernel n k` under negation: odd for odd `k`, even for even `k`. -/
theorem polyCauchyKernel_neg (n k : ℕ) (z : EuclideanSpace ℝ (Fin n)) :
    polyCauchyKernel n k (-z) = (-1 : ℝ) ^ k • polyCauchyKernel n k z := by
  by_cases hk0 : k = 0
  · subst hk0; simp
  · by_cases hodd : Odd k
    · rw [polyCauchyKernel_of_odd hodd, polyCauchyKernel_of_odd hodd, norm_neg, map_neg, smul_neg,
        hodd.neg_one_pow, neg_one_smul]
    · have heven := Nat.not_odd_iff_even.mp hodd
      rw [polyCauchyKernel_of_even hk0 heven, polyCauchyKernel_of_even hk0 heven, norm_neg,
        heven.neg_one_pow, one_smul]

/-- The poly-Cauchy kernel is `C^∞` at every nonzero point `z ≠ 0`. -/
theorem contDiffAt_polyCauchyKernel (n k : ℕ) {z : EuclideanSpace ℝ (Fin n)} (hz : z ≠ 0) :
    ContDiffAt ℝ ∞ (polyCauchyKernel n k) z := by
  have hpos : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hrpow : ∀ α : ℝ, ContDiffAt ℝ ∞ (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖ ^ α) z := fun α ↦
    (Real.contDiffAt_rpow_const_of_ne (p := α) hpos.ne').comp z (contDiffAt_norm ℝ hz)
  by_cases hk0 : k = 0
  · subst hk0; rw [funext (polyCauchyKernel_zero n)]; exact contDiffAt_const
  · by_cases hodd : Odd k
    · rw [funext (polyCauchyKernel_of_odd hodd)]
      exact (contDiffAt_const.mul (hrpow _)).smul ((euclidVec_contDiff n ∞).contDiffAt)
    · have heven := Nat.not_odd_iff_even.mp hodd
      let algL :=
        (Algebra.linearMap ℝ (CliffordAlgebra (realCliffordForm 0 n))).toContinuousLinearMap
      have hfun : polyCauchyKernel n k = fun y ↦
          algL (polyCauchyConst n k / roundSphereVolume (n - 1) * ‖y‖ ^ ((k : ℝ) - (n : ℝ))) :=
        funext fun y ↦ by rw [polyCauchyKernel_of_even hk0 heven]; rfl
      rw [hfun]; exact algL.contDiff.contDiffAt.comp z (contDiffAt_const.mul (hrpow _))

/-- Explicit pointwise norm estimate for `polyCauchyKernel n k z` at every nonzero `z`. -/
theorem norm_polyCauchyKernel_le (n k : ℕ) {z : EuclideanSpace ℝ (Fin n)} (hz : z ≠ 0) :
    ‖polyCauchyKernel n k z‖ ≤
      (|polyCauchyConst n k| / roundSphereVolume (n - 1) * max ‖euclidVecL n‖ 1) *
        ‖z‖ ^ ((k : ℝ) - (n : ℝ)) := by
  have hpos : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hvol : 0 < roundSphereVolume (n - 1) := roundSphereVolume_pos (n - 1)
  by_cases hk0 : k = 0
  · subst hk0; simp
  · by_cases hodd : Odd k
    · rw [polyCauchyKernel_of_odd hodd, norm_smul, Real.norm_eq_abs, abs_mul, abs_div,
        abs_of_pos hvol, abs_of_pos (Real.rpow_pos_of_pos hpos _)]
      calc |polyCauchyConst n k| / roundSphereVolume (n - 1) * ‖z‖ ^ ((k : ℝ) - (n : ℝ) - 1) *
              ‖euclidVec n z‖
          ≤ |polyCauchyConst n k| / roundSphereVolume (n - 1) * ‖z‖ ^ ((k : ℝ) - (n : ℝ) - 1) *
              (max ‖euclidVecL n‖ 1 * ‖z‖) := by
            gcongr; exact (norm_euclidVec_le n z).trans (by gcongr; exact le_max_left _ _)
        _ = (|polyCauchyConst n k| / roundSphereVolume (n - 1) * max ‖euclidVecL n‖ 1) *
              (‖z‖ ^ ((k : ℝ) - (n : ℝ) - 1) * ‖z‖) := by ring
        _ = (|polyCauchyConst n k| / roundSphereVolume (n - 1) * max ‖euclidVecL n‖ 1) *
              ‖z‖ ^ ((k : ℝ) - (n : ℝ)) := by
            congr 1; rw [← Real.rpow_add_one hpos.ne']; congr 1; ring
    · have heven := Nat.not_odd_iff_even.mp hodd
      rw [polyCauchyKernel_of_even hk0 heven, Algebra.algebraMap_eq_smul_one, norm_smul, norm_one,
        mul_one, Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos hvol,
        abs_of_pos (Real.rpow_pos_of_pos hpos _)]
      calc |polyCauchyConst n k| / roundSphereVolume (n - 1) * ‖z‖ ^ ((k : ℝ) - (n : ℝ))
          = (|polyCauchyConst n k| / roundSphereVolume (n - 1) * 1) *
              ‖z‖ ^ ((k : ℝ) - (n : ℝ)) := by ring
        _ ≤ (|polyCauchyConst n k| / roundSphereVolume (n - 1) * max ‖euclidVecL n‖ 1) *
              ‖z‖ ^ ((k : ℝ) - (n : ℝ)) := by gcongr; exact le_max_right _ _

/-- Existence of `C > 0` bounding `‖polyCauchyKernel n k z‖ ≤ C * ‖z‖ ^ (k - n)` for `z ≠ 0`. -/
theorem exists_norm_polyCauchyKernel_le (n k : ℕ) :
    ∃ C > 0, ∀ z : EuclideanSpace ℝ (Fin n), z ≠ 0 →
      ‖polyCauchyKernel n k z‖ ≤ C * ‖z‖ ^ ((k : ℝ) - (n : ℝ)) := by
  let C : ℝ := |polyCauchyConst n k| / roundSphereVolume (n - 1) * max ‖euclidVecL n‖ 1 + 1
  have hvol := roundSphereVolume_pos (n - 1)
  have hnonneg : 0 ≤ |polyCauchyConst n k| / roundSphereVolume (n - 1) * max ‖euclidVecL n‖ 1 := by
    positivity
  refine ⟨C, by linarith, fun z hz ↦ ?_⟩
  have hpow : 0 ≤ ‖z‖ ^ ((k : ℝ) - (n : ℝ)) := Real.rpow_nonneg (norm_nonneg z) _
  exact (norm_polyCauchyKernel_le n k hz).trans
    (mul_le_mul_of_nonneg_right (by linarith) hpow)

/-- Positive homogeneity of `polyCauchyKernel n k` of degree `k - n`. -/
theorem polyCauchyKernel_smul_pos (n k : ℕ) {t : ℝ} (ht : 0 < t)
    (z : EuclideanSpace ℝ (Fin n)) :
    polyCauchyKernel n k (t • z) = (t ^ ((k : ℝ) - (n : ℝ))) • polyCauchyKernel n k z := by
  by_cases hk0 : k = 0
  · subst hk0; simp
  · by_cases hodd : Odd k
    · rw [polyCauchyKernel_of_odd hodd, polyCauchyKernel_of_odd hodd, norm_smul,
        Real.norm_of_nonneg ht.le, Real.mul_rpow ht.le (norm_nonneg z), map_smul, smul_smul,
        smul_smul]
      congr 1
      have hpow : t ^ ((k : ℝ) - (n : ℝ) - 1) * t = t ^ ((k : ℝ) - (n : ℝ)) := by
        rw [← Real.rpow_add_one ht.ne']; congr 1; ring
      calc polyCauchyConst n k / roundSphereVolume (n - 1) *
              (t ^ ((k : ℝ) - (n : ℝ) - 1) * ‖z‖ ^ ((k : ℝ) - (n : ℝ) - 1)) * t
          = (t ^ ((k : ℝ) - (n : ℝ) - 1) * t) *
              (polyCauchyConst n k / roundSphereVolume (n - 1) *
                ‖z‖ ^ ((k : ℝ) - (n : ℝ) - 1)) := by ring
        _ = t ^ ((k : ℝ) - (n : ℝ)) * (polyCauchyConst n k / roundSphereVolume (n - 1) *
              ‖z‖ ^ ((k : ℝ) - (n : ℝ) - 1)) := by rw [hpow]
    · have heven := Nat.not_odd_iff_even.mp hodd
      rw [polyCauchyKernel_of_even hk0 heven, polyCauchyKernel_of_even hk0 heven, norm_smul,
        Real.norm_of_nonneg ht.le, Real.mul_rpow ht.le (norm_nonneg z), Algebra.smul_def, ← map_mul]
      congr 1; ring

/-! #### Differential recurrence and poly-monogenicity -/

private theorem dirac_polyCauchyKernel_self_odd {n j : ℕ} (hodd : Odd (j + 2))
    {z : EuclideanSpace ℝ (Fin n)} (hz : z ≠ 0) :
    leftDirac n (polyCauchyKernel n (j + 2)) z = -polyCauchyKernel n (j + 1) z ∧
      rightDirac n (polyCauchyKernel n (j + 2)) z = -polyCauchyKernel n (j + 1) z := by
  have heven_prev : Even (j + 1) := by rcases hodd with ⟨m, hm⟩; exact ⟨m, by omega⟩
  have hfun : polyCauchyKernel n (j + 2) = fun y ↦
      (polyCauchyConst n (j + 2) / roundSphereVolume (n - 1)) •
        ((‖y‖ ^ ((j + 2 : ℝ) - (n : ℝ) - 1)) • euclidVec n y) :=
    funext fun y ↦ by rw [polyCauchyKernel_of_odd hodd, smul_smul]; push_cast; rfl
  have hdiff : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin n) ↦
      (‖y‖ ^ ((j + 2 : ℝ) - (n : ℝ) - 1)) • euclidVec n y) z :=
    ((hasFDerivAt_rpow_norm _ hz).smul (hasFDerivAt_euclidVec n z)).differentiableAt
  have hscalar : polyCauchyConst n (j + 2) / roundSphereVolume (n - 1) *
        (-((n : ℝ) + ((j + 2 : ℝ) - (n : ℝ) - 1)) * ‖z‖ ^ ((j + 2 : ℝ) - (n : ℝ) - 1)) =
      -(polyCauchyConst n (j + 1) / roundSphereVolume (n - 1) *
        ‖z‖ ^ (((j + 1 : ℕ) : ℝ) - (n : ℝ))) := by
    rw [polyCauchyConst_odd n j hodd,
      show -((n : ℝ) + ((j + 2 : ℝ) - (n : ℝ) - 1)) = -((j + 1 : ℝ)) by ring,
      show (j + 2 : ℝ) - (n : ℝ) - 1 = ((j + 1 : ℕ) : ℝ) - (n : ℝ) by push_cast; ring]
    have hj1 : (j + 1 : ℝ) ≠ 0 := by positivity
    field_simp [hj1]
  have hker := polyCauchyKernel_of_even (n := n) (k := j + 1) (Nat.succ_ne_zero j) heven_prev z
  exact ⟨by rw [hfun, leftDirac_smul _ hdiff, leftDirac_rpow_norm_smul_euclidVec _ hz, hker,
              Algebra.smul_def, ← map_mul, ← map_neg, hscalar],
         by rw [hfun, rightDirac_smul _ hdiff, rightDirac_rpow_norm_smul_euclidVec _ hz, hker,
              Algebra.smul_def, ← map_mul, ← map_neg, hscalar]⟩

private theorem dirac_polyCauchyKernel_self_even {n j : ℕ} (heven : Even (j + 2))
    (hnk : Odd n ∨ j + 2 < n) {z : EuclideanSpace ℝ (Fin n)} (hz : z ≠ 0) :
    leftDirac n (polyCauchyKernel n (j + 2)) z = -polyCauchyKernel n (j + 1) z ∧
      rightDirac n (polyCauchyKernel n (j + 2)) z = -polyCauchyKernel n (j + 1) z := by
  have hodd_prev : Odd (j + 1) := by rcases heven with ⟨m, hm⟩; exact ⟨m - 1, by omega⟩
  have hfun : polyCauchyKernel n (j + 2) = fun y ↦
      (polyCauchyConst n (j + 2) / roundSphereVolume (n - 1)) •
        algebraMap ℝ _ (‖y‖ ^ ((j + 2 : ℝ) - (n : ℝ))) :=
    funext fun y ↦ by rw [polyCauchyKernel_of_even (by omega) heven, Algebra.smul_def, ← map_mul]
                      push_cast; rfl
  let algL := (Algebra.linearMap ℝ (CliffordAlgebra (realCliffordForm 0 n))).toContinuousLinearMap
  have hdiff : DifferentiableAt ℝ (fun y ↦ algebraMap ℝ (CliffordAlgebra (realCliffordForm 0 n))
      (‖y‖ ^ ((j + 2 : ℝ) - (n : ℝ)))) z :=
    (algL.hasFDerivAt.comp z (hasFDerivAt_rpow_norm _ hz)).differentiableAt
  have hscalar : polyCauchyConst n (j + 2) / roundSphereVolume (n - 1) *
        (((j + 2 : ℝ) - (n : ℝ)) * ‖z‖ ^ ((j + 2 : ℝ) - (n : ℝ) - 2)) =
      -(polyCauchyConst n (j + 1) / roundSphereVolume (n - 1) *
        ‖z‖ ^ (((j + 1 : ℕ) : ℝ) - (n : ℝ) - 1)) := by
    rw [polyCauchyConst_even n j heven,
      show (j + 2 : ℝ) - (n : ℝ) - 2 = ((j + 1 : ℕ) : ℝ) - (n : ℝ) - 1 by push_cast; ring,
      show (j + 2 : ℝ) - (n : ℝ) = -((n : ℝ) - (j + 2 : ℝ)) by ring]
    have hden := sub_nat_ne_zero_of_even heven hnk
    field_simp [hden]
  exact ⟨by rw [hfun, leftDirac_smul _ hdiff, leftDirac_algebraMap_rpow_norm _ hz,
              polyCauchyKernel_of_odd hodd_prev, smul_smul, ← neg_smul, hscalar],
         by rw [hfun, rightDirac_smul _ hdiff, rightDirac_algebraMap_rpow_norm _ hz,
              polyCauchyKernel_of_odd hodd_prev, smul_smul, ← neg_smul, hscalar]⟩

private theorem dirac_polyCauchyKernel_self {n k : ℕ} (hk : 2 ≤ k) (hnk : Odd n ∨ k < n)
    {z : EuclideanSpace ℝ (Fin n)} (hz : z ≠ 0) :
    leftDirac n (polyCauchyKernel n k) z = -polyCauchyKernel n (k - 1) z ∧
      rightDirac n (polyCauchyKernel n k) z = -polyCauchyKernel n (k - 1) z := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
  rw [show j + 2 - 1 = j + 1 by omega]
  by_cases hodd : Odd (j + 2)
  · exact dirac_polyCauchyKernel_self_odd hodd hz
  · exact dirac_polyCauchyKernel_self_even (Nat.not_odd_iff_even.mp hodd) hnk hz

/-- Left Dirac recurrence: for `k ≥ 2` (`Odd n ∨ k < n`) and `y ≠ x`,
`D_x E_{k, n}(y - x) = E_{k - 1, n}(y - x)`. -/
theorem leftDirac_polyCauchyKernel_sub {n k : ℕ} (hk : 2 ≤ k) (hnk : Odd n ∨ k < n)
    {x y : EuclideanSpace ℝ (Fin n)} (hxy : y ≠ x) :
    leftDirac n (fun x' ↦ polyCauchyKernel n k (y - x')) x =
      polyCauchyKernel n (k - 1) (y - x) := by
  rw [leftDirac_comp_sub_left, (dirac_polyCauchyKernel_self hk hnk (sub_ne_zero.mpr hxy)).1,
    neg_neg]

/-- Right Dirac recurrence: for `k ≥ 2` (`Odd n ∨ k < n`) and `y ≠ x`,
`(E_{k, n}(· - x) D_y)(y) = -E_{k - 1, n}(y - x)`. -/
theorem rightDirac_polyCauchyKernel_sub {n k : ℕ} (hk : 2 ≤ k) (hnk : Odd n ∨ k < n)
    {x y : EuclideanSpace ℝ (Fin n)} (hxy : y ≠ x) :
    rightDirac n (fun y' ↦ polyCauchyKernel n k (y' - x)) y =
      -polyCauchyKernel n (k - 1) (y - x) := by
  rw [rightDirac_comp_sub_right, (dirac_polyCauchyKernel_self hk hnk (sub_ne_zero.mpr hxy)).2]

private theorem dirac_polyCauchyKernel_one_self {n : ℕ} {z : EuclideanSpace ℝ (Fin n)}
    (hz : z ≠ 0) :
    leftDirac n (polyCauchyKernel n 1) z = 0 ∧ rightDirac n (polyCauchyKernel n 1) z = 0 := by
  have hfun : polyCauchyKernel n 1 =
      fun y ↦ (1 / roundSphereVolume (n - 1)) • ((‖y‖ ^ (-(n : ℝ))) • euclidVec n y) :=
    funext fun y ↦ by rw [polyCauchyKernel_one, smul_smul]
  have hdiff : DifferentiableAt ℝ
      (fun y : EuclideanSpace ℝ (Fin n) ↦ (‖y‖ ^ (-(n : ℝ))) • euclidVec n y) z :=
    ((hasFDerivAt_rpow_norm _ hz).smul (hasFDerivAt_euclidVec n z)).differentiableAt
  exact ⟨by rw [hfun, leftDirac_smul _ hdiff, leftDirac_rpow_norm_smul_euclidVec _ hz]; simp,
         by rw [hfun, rightDirac_smul _ hdiff, rightDirac_rpow_norm_smul_euclidVec _ hz]; simp⟩

/-- The classical Euclidean Cauchy kernel `E_{1, n}(y - x)` is left Dirac-monogenic for `y ≠ x`. -/
theorem leftDirac_polyCauchyKernel_one_sub {n : ℕ} {x y : EuclideanSpace ℝ (Fin n)}
    (hxy : y ≠ x) : leftDirac n (fun x' ↦ polyCauchyKernel n 1 (y - x')) x = 0 := by
  rw [leftDirac_comp_sub_left, (dirac_polyCauchyKernel_one_self (sub_ne_zero.mpr hxy)).1, neg_zero]

/-- The classical Euclidean Cauchy kernel `E_{1, n}(y - x)` is right Dirac-monogenic in `y ≠ x`. -/
theorem rightDirac_polyCauchyKernel_one_sub {n : ℕ} {x y : EuclideanSpace ℝ (Fin n)}
    (hxy : y ≠ x) : rightDirac n (fun y' ↦ polyCauchyKernel n 1 (y' - x)) y = 0 := by
  rw [rightDirac_comp_sub_right, (dirac_polyCauchyKernel_one_self (sub_ne_zero.mpr hxy)).2]

/-- Iterated left Dirac recurrence: for `m < k` (`Odd n ∨ k < n`) and `y ≠ x`,
`D_x^m E_{k, n}(y - x) = E_{k - m, n}(y - x)`. -/
theorem iterated_leftDirac_polyCauchyKernel_sub {n k m : ℕ} (hmk : m < k) (hnk : Odd n ∨ k < n)
    {x y : EuclideanSpace ℝ (Fin n)} (hxy : y ≠ x) :
    (leftDirac n)^[m] (fun x' ↦ polyCauchyKernel n k (y - x')) x =
      polyCauchyKernel n (k - m) (y - x) := by
  induction m generalizing x with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    have hnhds : {x' : EuclideanSpace ℝ (Fin n) | y ≠ x'} ∈ 𝓝 x :=
      Filter.mem_of_superset ((isOpen_ne (x := y)).mem_nhds (Ne.symm hxy)) fun _ hx' ↦ Ne.symm hx'
    have hev := Filter.eventually_of_mem hnhds fun _ hx' ↦ ih (by omega) hx'
    rw [leftDirac_congr_of_eventuallyEq hev,
      leftDirac_polyCauchyKernel_sub (by omega) (hnk.imp id fun hlt ↦ by omega) hxy, Nat.sub_sub]

/-- Poly-monogenicity of the poly-Cauchy kernel: for `1 ≤ k` (`Odd n ∨ k < n`) and `y ≠ x`,
`D_x^k E_{k, n}(y - x) = 0`. -/
theorem iterated_leftDirac_polyCauchyKernel_sub_eq_zero {n k : ℕ} (hk : 1 ≤ k)
    (hnk : Odd n ∨ k < n) {x y : EuclideanSpace ℝ (Fin n)} (hxy : y ≠ x) :
    (leftDirac n)^[k] (fun x' ↦ polyCauchyKernel n k (y - x')) x = 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  rw [Function.iterate_succ_apply']
  have hnhds : {x' : EuclideanSpace ℝ (Fin n) | y ≠ x'} ∈ 𝓝 x :=
    Filter.mem_of_superset ((isOpen_ne (x := y)).mem_nhds (Ne.symm hxy)) fun _ hx' ↦ Ne.symm hx'
  have hev : (leftDirac n)^[m] (fun x' ↦ polyCauchyKernel n (m + 1) (y - x')) =ᶠ[𝓝 x]
      fun x' ↦ polyCauchyKernel n 1 (y - x') :=
    Filter.eventually_of_mem hnhds fun x' hx' ↦ by
      simpa only [Nat.add_sub_cancel_left] using
        iterated_leftDirac_polyCauchyKernel_sub (m := m) (k := m + 1) (by omega) hnk hx'
  rw [leftDirac_congr_of_eventuallyEq hev, leftDirac_polyCauchyKernel_one_sub hxy]

/-- Iterated right Dirac recurrence: for `m < k` (`Odd n ∨ k < n`) and `y ≠ x`,
`(E_{k, n}(· - x) D_y^m)(y) = (-1)^m • E_{k - m, n}(y - x)`. -/
theorem iterated_rightDirac_polyCauchyKernel_sub {n k m : ℕ} (hmk : m < k) (hnk : Odd n ∨ k < n)
    {x y : EuclideanSpace ℝ (Fin n)} (hxy : y ≠ x) :
    (rightDirac n)^[m] (fun y' ↦ polyCauchyKernel n k (y' - x)) y =
      ((-1 : ℝ) ^ m) • polyCauchyKernel n (k - m) (y - x) := by
  induction m generalizing y with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    have hev : (rightDirac n)^[m] (fun y' ↦ polyCauchyKernel n k (y' - x)) =ᶠ[𝓝 y]
        fun y' ↦ ((-1 : ℝ) ^ m) • polyCauchyKernel n (k - m) (y' - x) :=
      Filter.eventually_of_mem ((isOpen_ne (x := x)).mem_nhds hxy) fun _ hy' ↦ ih (by omega) hy'
    have hdiff : DifferentiableAt ℝ (fun y' ↦ polyCauchyKernel n (k - m) (y' - x)) y :=
      ((contDiffAt_polyCauchyKernel n (k - m) (sub_ne_zero.mpr hxy)).comp y
        (contDiffAt_id.sub contDiffAt_const)).differentiableAt (by simp)
    rw [rightDirac_congr_of_eventuallyEq hev, rightDirac_smul _ hdiff,
      rightDirac_polyCauchyKernel_sub (by omega) (hnk.imp id fun hlt ↦ by omega) hxy,
      Nat.sub_sub, smul_neg, ← neg_smul, pow_succ, mul_neg_one]

/-- Right poly-monogenicity of the poly-Cauchy kernel: for `1 ≤ k` (`Odd n ∨ k < n`) and `y ≠ x`,
`(E_{k, n}(· - x) D_y^k)(y) = 0`. -/
theorem iterated_rightDirac_polyCauchyKernel_sub_eq_zero {n k : ℕ} (hk : 1 ≤ k)
    (hnk : Odd n ∨ k < n) {x y : EuclideanSpace ℝ (Fin n)} (hxy : y ≠ x) :
    (rightDirac n)^[k] (fun y' ↦ polyCauchyKernel n k (y' - x)) y = 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  rw [Function.iterate_succ_apply']
  have hev : (rightDirac n)^[m] (fun y' ↦ polyCauchyKernel n (m + 1) (y' - x)) =ᶠ[𝓝 y]
      fun y' ↦ ((-1 : ℝ) ^ m) • polyCauchyKernel n 1 (y' - x) :=
    Filter.eventually_of_mem ((isOpen_ne (x := x)).mem_nhds hxy) fun y' hy' ↦ by
      simpa only [Nat.add_sub_cancel_left] using
        iterated_rightDirac_polyCauchyKernel_sub (m := m) (k := m + 1) (by omega) hnk hy'
  have hdiff : DifferentiableAt ℝ (fun y' ↦ polyCauchyKernel n 1 (y' - x)) y :=
    ((contDiffAt_polyCauchyKernel n 1 (sub_ne_zero.mpr hxy)).comp y
      (contDiffAt_id.sub contDiffAt_const)).differentiableAt (by simp)
  rw [rightDirac_congr_of_eventuallyEq hev, rightDirac_smul _ hdiff,
    rightDirac_polyCauchyKernel_one_sub hxy, smul_zero]

end PolyCauchy

/-! ### Non-vacuity and non-tautology witnesses -/

section Witnesses

/-- Non-vacuity witness for `IsLeftMonogenicOn`: constants are left monogenic on `ℝ³`. -/
theorem exists_isLeftMonogenicOn_nontrivial :
    ∃ f : EuclideanSpace ℝ (Fin 3) → CliffordAlgebra (realCliffordForm 0 2),
      IsLeftMonogenicOn 2 f Set.univ :=
  ⟨fun _ ↦ 1, contDiffOn_const, fun x _ ↦ leftCauchyRiemann_const 1 x⟩

/-- Non-tautology witness for `IsLeftMonogenicOn`: `x ↦ algebraMap ℝ _ (x 0)` on `ℝ³` is smooth
but not left monogenic. -/
theorem exists_not_isLeftMonogenicOn_nontrivial :
    ∃ f : EuclideanSpace ℝ (Fin 3) → CliffordAlgebra (realCliffordForm 0 2),
      ContDiffOn ℝ 1 f Set.univ ∧ ¬ IsLeftMonogenicOn 2 f Set.univ := by
  let L : EuclideanSpace ℝ (Fin 3) →L[ℝ] CliffordAlgebra (realCliffordForm 0 2) :=
    (Algebra.linearMap ℝ (CliffordAlgebra (realCliffordForm 0 2))).toContinuousLinearMap.comp
      ((ContinuousLinearMap.proj (0 : Fin 3)).comp
        (EuclideanSpace.equiv (Fin 3) ℝ).toContinuousLinearMap)
  refine ⟨L, L.contDiff.contDiffOn, fun h ↦ ?_⟩
  have h0 := h.2 0 (Set.mem_univ 0)
  rw [leftCauchyRiemann_def, L.fderiv] at h0
  have hL0 : L (EuclideanSpace.single 0 1) = 1 := by simp [L]
  have hLs : ∀ i : Fin 2, L (EuclideanSpace.single i.succ 1) = 0 := fun i ↦ by
    simp [L, Fin.succ_ne_zero]
  simp only [hL0, hLs, mul_zero, Finset.sum_const_zero, add_zero] at h0
  exact one_ne_zero h0

/-- Non-vacuity witness for `IsLeftDiracMonogenicOn`: constants are left Dirac-monogenic on
`ℝ²`. -/
theorem exists_isLeftDiracMonogenicOn_nontrivial :
    ∃ f : EuclideanSpace ℝ (Fin 2) → CliffordAlgebra (realCliffordForm 0 2),
      IsLeftDiracMonogenicOn 2 f Set.univ :=
  ⟨fun _ ↦ 1, contDiffOn_const, fun x _ ↦ leftDirac_const 1 x⟩

/-- Non-tautology witness for `IsLeftDiracMonogenicOn`: `euclidVec 2` is smooth on `ℝ²` with
`leftDirac 2 (euclidVec 2) 0 = -2 ≠ 0`. -/
theorem exists_not_isLeftDiracMonogenicOn_nontrivial :
    ∃ f : EuclideanSpace ℝ (Fin 2) → CliffordAlgebra (realCliffordForm 0 2),
      ContDiffOn ℝ 1 f Set.univ ∧ ¬ IsLeftDiracMonogenicOn 2 f Set.univ := by
  refine ⟨euclidVec 2, (euclidVec_contDiff 2 1).contDiffOn, fun h ↦ ?_⟩
  have h0 := h.2 0 (Set.mem_univ 0)
  rw [leftDirac_def, (hasFDerivAt_euclidVec 2 0).fderiv] at h0
  simp only [euclidVecL_apply, sum_euclidVec_single_mul_self] at h0
  have hzero : (-((2 : ℕ) : ℝ)) = 0 :=
    algebraMap_injective (realCliffordForm 0 2) (by rw [h0, map_zero])
  norm_num at hzero

/-- Non-triviality witness for `polyCauchyKernel`: in `ℝ²`, `polyCauchyKernel 2 1 e₀ ≠ 0`. -/
theorem polyCauchyKernel_two_one_ne_zero :
    polyCauchyKernel 2 1 (EuclideanSpace.single 0 1) ≠ 0 := by
  have hsq : ‖EuclideanSpace.single (0 : Fin 2) (1 : ℝ)‖ ^ 2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; simp
  have hnorm : ‖EuclideanSpace.single (0 : Fin 2) (1 : ℝ)‖ = 1 := by
    nlinarith [norm_nonneg (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))]
  rw [polyCauchyKernel_one, hnorm, Real.one_rpow, mul_one]
  intro h
  have he : euclidVec 2 (EuclideanSpace.single 0 1) = 0 := by
    have hsmul := congrArg (fun z ↦ (roundSphereVolume (2 - 1)) • z) h
    simp only [smul_smul, smul_zero] at hsmul
    rwa [mul_one_div_cancel (roundSphereVolume_pos 1).ne', one_smul] at hsmul
  have h0 := congrFun (congrArg (EuclideanSpace.equiv (Fin 2) ℝ)
    ((euclidVec_eq_zero_iff 2 (EuclideanSpace.single 0 1)).mp he)) 0
  simp at h0

end Witnesses

end PaperLib.CliffordAlgebra

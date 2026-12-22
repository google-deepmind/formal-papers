/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Order

import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.IntegralRepresentation
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Principal m-th Roots of Hermitian Positive Semidefinite Matrices

This module develops the principal $m$-th root `Matrix.PosSemidef.nthRoot` of a Hermitian
positive semidefinite matrix $A \in M_n(\mathbb{K})$ over `[RCLike 𝕜]` ($\mathbb{K} \in
\{\mathbb{R}, \mathbb{C}\}$) via the Hermitian continuous functional calculus applied to
$x \mapsto x^{1/m}$ for $m \ge 1$ (with the $m = 0$ boundary convention $A^{1/0} := I_n$),
together with the existence and uniqueness theorem for Hermitian positive semidefinite and
positive definite $m$-th roots (Horn & Johnson, *Matrix Analysis*, Theorem 7.2.6, p. 439).

## Main declarations

* `Matrix.PosSemidef.nthRoot`, `Matrix.PosSemidef.nthRoot_def`, `Matrix.PosSemidef.nthRoot_zero`,
  `Matrix.PosSemidef.nthRoot_of_one_le`, `Matrix.PosSemidef.nthRoot_eq_cfc`,
  `Matrix.PosSemidef.nthRoot_congr`: principal $m$-th root definition and unfolding API.
* `Matrix.PosSemidef.nthRoot_eq_spectral`, `Matrix.PosSemidef.posSemidef_nthRoot`,
  `Matrix.PosSemidef.isHermitian_nthRoot`, `Matrix.PosDef.posDef_nthRoot`: spectral
  diagonalization and preservation of Hermitian positive semidefiniteness and positive
  definiteness.
* `Matrix.PosSemidef.nthRoot_one`, `Matrix.PosSemidef.nthRoot_pow`,
  `Matrix.PosSemidef.nthRoot_mul_nthRoot`, `Matrix.PosSemidef.nthRoot_two_eq_sqrt`,
  `Matrix.PosSemidef.det_nthRoot`: inversion of $B \mapsto B^m$ on $[0, \infty)$-spectrum,
  identification with `CFC.sqrt` at $m = 2$, and determinant identity.
* `Matrix.PosSemidef.pow_nthRoot`, `Matrix.PosSemidef.eq_nthRoot_of_pow_eq`,
  `Matrix.existsUnique_posSemidef_pow_eq`, `Matrix.PosDef.posDef_of_pow_eq`,
  `Matrix.PosDef.existsUnique_posSemidef_pow_eq`, `Matrix.PosDef.existsUnique_posDef_pow_eq`:
  uniqueness via Lagrange polynomial interpolation on the finite real spectrum of $B^m$ and
  injectivity of $t \mapsto t^m$ on $[0, \infty)$.
* `Matrix.PosSemidef.nthRoot_one_matrix`, `Matrix.PosSemidef.nthRoot_zero_matrix`,
  `Matrix.PosSemidef.nthRoot_mul_pow`, `Matrix.PosSemidef.nthRoot_nthRoot`,
  `Matrix.PosSemidef.commute_nthRoot`, `Matrix.PosSemidef.commute_nthRoot_self`,
  `Matrix.PosSemidef.nthRoot_smul`, `Matrix.PosSemidef.nthRoot_unitary_conj`,
  `Matrix.PosSemidef.nthRoot_eq_rpow`, `Matrix.PosSemidef.nthRoot_le_nthRoot`: algebraic,
  unitary equivariance, and Löwner–Heinz order laws.
* `Matrix.exists_posDef_nthRoot_witness`,
  `Matrix.exists_isHermitian_sq_eq_one_not_posSemidef_of_nonempty`,
  `Matrix.not_exists_pow_zero_eq_zero`,
  `Matrix.exists_posDef_pow_zero_eq_one_ne_of_nonempty`,
  `Matrix.exists_posDef_finTwo_nthRoot_witness`,
  `Matrix.exists_isHermitian_sq_eq_one_not_posSemidef`,
  `Matrix.not_exists_pow_zero_eq_zero_finTwo`, `Matrix.exists_posDef_pow_zero_eq_one_ne`:
  explicit non-diagonal positive definite square and cube root witnesses over arbitrary
  $M_n(\mathbb{K})$ (`[RCLike 𝕜]`, `[Nontrivial n]`) and sharpness counterexamples for dropping
  positive semidefiniteness and for $m = 0$ over `[Nonempty n]`, together with their concrete
  $2 \times 2$ real specializations.

## References

* Timir Karmakar, Amrita Mandal, *Intelligent backpropagated neural networks application on
  Couette-Poiseuille flow of variable viscosity in a composite porous channel filled with an
  anisotropic porous layer*, arXiv:2510.08745 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Polynomial
open scoped ComplexOrder

namespace Matrix

section General

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

/-! ### Definition and Spectral Properties -/

/-- The principal `m`-th root of a Hermitian positive semidefinite matrix `A`, defined via the
Hermitian continuous functional calculus applied to `x ↦ x ^ (1 / (m : ℝ))` when `1 ≤ m`, and
returning the identity matrix `1` at `m = 0`. -/
def PosSemidef.nthRoot {A : Matrix n n 𝕜} (hA : A.PosSemidef) (m : ℕ) :
    Matrix n n 𝕜 :=
  if 1 ≤ m then hA.isHermitian.cfc (fun x : ℝ ↦ x ^ (1 / (m : ℝ))) else 1

/-- Definitional expansion of `Matrix.PosSemidef.nthRoot`. -/
theorem PosSemidef.nthRoot_def {A : Matrix n n 𝕜} (hA : A.PosSemidef) (m : ℕ) :
    hA.nthRoot m =
      if 1 ≤ m then hA.isHermitian.cfc (fun x : ℝ ↦ x ^ (1 / (m : ℝ))) else 1 :=
  rfl

/-- At `m = 0`, the principal `0`-th root convention returns the identity matrix `1`. -/
@[simp]
theorem PosSemidef.nthRoot_zero {A : Matrix n n 𝕜} (hA : A.PosSemidef) :
    hA.nthRoot 0 = 1 := by
  simp [nthRoot_def]

/-- For `1 ≤ m`, `hA.nthRoot m` is given by the Hermitian functional calculus of
`x ↦ x ^ (1 / (m : ℝ))`. -/
theorem PosSemidef.nthRoot_of_one_le {A : Matrix n n 𝕜} (hA : A.PosSemidef) {m : ℕ}
    (hm : 1 ≤ m) :
    hA.nthRoot m = hA.isHermitian.cfc (fun x : ℝ ↦ x ^ (1 / (m : ℝ))) :=
  ite_eq_left_iff.mpr fun h ↦ absurd hm h

/-- Functional-calculus representation of `hA.nthRoot m` for every `m : ℕ`. -/
theorem PosSemidef.nthRoot_eq_cfc {A : Matrix n n 𝕜} (hA : A.PosSemidef) (m : ℕ) :
    hA.nthRoot m = hA.isHermitian.cfc (fun x : ℝ ↦ x ^ (1 / (m : ℝ))) := by
  by_cases hm : 1 ≤ m
  · exact hA.nthRoot_of_one_le hm
  · have hm0 : m = 0 := by omega
    subst hm0
    rw [hA.nthRoot_zero, ← hA.isHermitian.cfc_eq]
    simpa using (cfc_const_one ℝ A hA.isHermitian.isSelfAdjoint).symm

/-- Proof-irrelevance congruence for `Matrix.PosSemidef.nthRoot` under matrix equality. -/
theorem PosSemidef.nthRoot_congr {A B : Matrix n n 𝕜} (hA : A.PosSemidef)
    (hB : B.PosSemidef) (hAB : A = B) (m : ℕ) :
    hA.nthRoot m = hB.nthRoot m := by
  subst hAB
  rfl

/-- Unitary spectral diagonalization of `hA.nthRoot m`. -/
theorem PosSemidef.nthRoot_eq_spectral {A : Matrix n n 𝕜} (hA : A.PosSemidef) (m : ℕ) :
    hA.nthRoot m =
      Unitary.conjStarAlgAut 𝕜 _ hA.isHermitian.eigenvectorUnitary
        (diagonal
          (RCLike.ofReal ∘ fun i ↦ hA.isHermitian.eigenvalues i ^ (1 / (m : ℝ)))) := by
  rw [hA.nthRoot_eq_cfc, IsHermitian.cfc]
  rfl

/-- The principal `m`-th root of a Hermitian positive semidefinite matrix is positive
semidefinite. -/
theorem PosSemidef.posSemidef_nthRoot {A : Matrix n n 𝕜} (hA : A.PosSemidef) (m : ℕ) :
    (hA.nthRoot m).PosSemidef := by
  rw [hA.nthRoot_eq_spectral, Unitary.conjStarAlgAut_apply,
    Matrix.IsUnit.posSemidef_star_right_conjugate_iff Unitary.isUnit_coe,
    posSemidef_diagonal_iff]
  intro i
  exact RCLike.ofReal_nonneg.mpr (Real.rpow_nonneg (hA.eigenvalues_nonneg i) _)

/-- The principal `m`-th root of a Hermitian positive semidefinite matrix is Hermitian. -/
theorem PosSemidef.isHermitian_nthRoot {A : Matrix n n 𝕜} (hA : A.PosSemidef) (m : ℕ) :
    (hA.nthRoot m).IsHermitian :=
  (hA.posSemidef_nthRoot m).isHermitian

/-- The principal `m`-th root of a Hermitian positive definite matrix is positive definite. -/
theorem PosDef.posDef_nthRoot {A : Matrix n n 𝕜} (hA : A.PosDef) (m : ℕ) :
    (hA.posSemidef.nthRoot m).PosDef := by
  rw [hA.posSemidef.nthRoot_eq_spectral, Unitary.conjStarAlgAut_apply,
    Matrix.IsUnit.posDef_star_right_conjugate_iff Unitary.isUnit_coe,
    posDef_diagonal_iff]
  intro i
  exact RCLike.ofReal_pos.mpr (Real.rpow_pos_of_pos (hA.eigenvalues_pos i) _)

/-- For `m = 1`, the principal `1`-st root of `A` is `A` itself. -/
@[simp]
theorem PosSemidef.nthRoot_one {A : Matrix n n 𝕜} (hA : A.PosSemidef) :
    hA.nthRoot 1 = A := by
  rw [hA.nthRoot_of_one_le le_rfl, ← hA.isHermitian.cfc_eq]
  simpa using cfc_id' ℝ A hA.isHermitian.isSelfAdjoint

/-- For `1 ≤ m`, raising `hA.nthRoot m` to the `m`-th power recovers `A`. -/
theorem PosSemidef.nthRoot_pow {A : Matrix n n 𝕜} (hA : A.PosSemidef) {m : ℕ}
    (hm : 1 ≤ m) :
    hA.nthRoot m ^ m = A := by
  have hm0 : (m : ℝ) ≠ 0 := by positivity
  rw [hA.nthRoot_of_one_le hm, ← hA.isHermitian.cfc_eq,
    ← cfc_pow _ m A (A.finite_real_spectrum.continuousOn _) hA.isHermitian.isSelfAdjoint]
  have hcongr :
      cfc (fun x : ℝ ↦ (x ^ (1 / (m : ℝ))) ^ m) A = cfc (fun x : ℝ ↦ x) A := by
    refine cfc_congr fun x hx ↦ ?_
    obtain ⟨i, rfl⟩ := hA.isHermitian.spectrum_real_eq_range_eigenvalues.subset hx
    have hi : 0 ≤ hA.isHermitian.eigenvalues i := hA.eigenvalues_nonneg i
    rw [← Real.rpow_natCast, ← Real.rpow_mul hi, one_div_mul_cancel hm0, Real.rpow_one]
  rw [hcongr]
  exact cfc_id' ℝ A hA.isHermitian.isSelfAdjoint

/-- For `m = 2`, the product `hA.nthRoot 2 * hA.nthRoot 2` equals `A`. -/
@[simp]
theorem PosSemidef.nthRoot_mul_nthRoot {A : Matrix n n 𝕜} (hA : A.PosSemidef) :
    hA.nthRoot 2 * hA.nthRoot 2 = A := by
  simpa only [sq] using hA.nthRoot_pow (m := 2) (by decide)

/-- Determinant formula for the principal `m`-th root of a positive semidefinite matrix. -/
theorem PosSemidef.det_nthRoot {A : Matrix n n 𝕜} (hA : A.PosSemidef) (m : ℕ) :
    (hA.nthRoot m).det = ((RCLike.re A.det ^ (1 / (m : ℝ)) : ℝ) : 𝕜) := by
  rw [hA.nthRoot_eq_spectral, Unitary.conjStarAlgAut_apply,
    hA.isHermitian.det_eq_prod_eigenvalues]
  let U : Matrix n n 𝕜 := hA.isHermitian.eigenvectorUnitary
  change (U * diagonal
      (RCLike.ofReal ∘ fun i ↦ hA.isHermitian.eigenvalues i ^ (1 / (m : ℝ))) *
      star U).det = _
  simp only [det_mul, det_diagonal, Function.comp_apply, ← RCLike.ofReal_prod,
    RCLike.ofReal_re]
  have hunit : U.det * (star U).det = 1 := by
    have hmul : (hA.isHermitian.eigenvectorUnitary : Matrix n n 𝕜) *
        ((star hA.isHermitian.eigenvectorUnitary : Matrix.unitaryGroup n 𝕜) : Matrix n n 𝕜) =
        1 := Unitary.coe_mul_star_self _
    have hdet := congrArg Matrix.det hmul
    rw [det_mul, det_one, Unitary.coe_star] at hdet
    exact hdet
  calc
    U.det * ((∏ x : n, hA.isHermitian.eigenvalues x ^ (1 / (m : ℝ)) : ℝ) : 𝕜) *
        (star U).det
      = ((∏ x : n, hA.isHermitian.eigenvalues x ^ (1 / (m : ℝ)) : ℝ) : 𝕜) *
          (U.det * (star U).det) := by ring
    _ = ((∏ x : n, hA.isHermitian.eigenvalues x ^ (1 / (m : ℝ)) : ℝ) : 𝕜) := by
        rw [hunit, mul_one]
    _ = (((∏ x : n, hA.isHermitian.eigenvalues x) ^ (1 / (m : ℝ)) : ℝ) : 𝕜) := by
        rw [Real.finsetProd_rpow _ _ (fun i _ ↦ hA.eigenvalues_nonneg i)]

/-! ### Uniqueness via Lagrange Interpolation -/

/-- If `B` is Hermitian positive semidefinite and `1 ≤ m`, then `(hB.pow m).nthRoot m = B`.
Proved by interpolating `x ↦ x ^ (1 / (m : ℝ))` on the finite real spectrum of `B ^ m` via
`Lagrange.interpolate` and using injectivity of `t ↦ t ^ m` on `[0, ∞)`. -/
theorem PosSemidef.pow_nthRoot {B : Matrix n n 𝕜} (hB : B.PosSemidef) {m : ℕ}
    (hm : 1 ≤ m) :
    (hB.pow m).nthRoot m = B := by
  classical
  have hm0 : (m : ℝ) ≠ 0 := by positivity
  set s : Finset ℝ := (B ^ m).finite_real_spectrum.toFinset
  set f : ℝ → ℝ := fun x ↦ x ^ (1 / (m : ℝ))
  set q : ℝ[X] := Lagrange.interpolate s id f
  have hq : ∀ y ∈ s, q.eval y = f y := fun y hy ↦
    Lagrange.eval_interpolate_at_node f (Set.injOn_id _) hy
  have hBm : (hB.pow m).nthRoot m = cfc q.eval (B ^ m) := by
    rw [(hB.pow m).nthRoot_of_one_le hm, ← (hB.pow m).isHermitian.cfc_eq]
    exact cfc_congr fun y hy ↦ (hq y ((B ^ m).finite_real_spectrum.mem_toFinset.2 hy)).symm
  have hpoly : cfc q.eval (B ^ m) = cfc (fun t : ℝ ↦ q.eval (t ^ m)) B := by
    rw [cfc_polynomial q (B ^ m) (hB.pow m).isHermitian.isSelfAdjoint,
      ← (by simp : aeval B (X ^ m : ℝ[X]) = B ^ m), ← Polynomial.aeval_comp,
      ← cfc_polynomial (q.comp (X ^ m)) B hB.isHermitian.isSelfAdjoint]
    refine cfc_congr fun t _ ↦ ?_
    simp [Polynomial.eval_comp]
  have hspec : spectrum ℝ (B ^ m) = (· ^ m) '' spectrum ℝ B := by
    rw [← cfc_pow_id (R := ℝ) B m hB.isHermitian.isSelfAdjoint]
    exact cfc_map_spectrum (R := ℝ) (· ^ m) B hB.isHermitian.isSelfAdjoint (by fun_prop)
  have hid : cfc (fun t : ℝ ↦ q.eval (t ^ m)) B = cfc (fun t : ℝ ↦ t) B := by
    refine cfc_congr fun t ht ↦ ?_
    obtain ⟨i, rfl⟩ := hB.isHermitian.spectrum_real_eq_range_eigenvalues.subset ht
    have hi : 0 ≤ hB.isHermitian.eigenvalues i := hB.eigenvalues_nonneg i
    have htm : hB.isHermitian.eigenvalues i ^ m ∈ s := by
      rw [(B ^ m).finite_real_spectrum.mem_toFinset, hspec]
      exact ⟨hB.isHermitian.eigenvalues i, ht, rfl⟩
    rw [hq _ htm]
    dsimp [f]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hi, mul_one_div_cancel hm0, Real.rpow_one]
  rw [hBm, hpoly, hid]
  exact cfc_id' ℝ B hB.isHermitian.isSelfAdjoint

/-- Any Hermitian positive semidefinite matrix `B` satisfying `B ^ m = A` (`1 ≤ m`) coincides
with `hA.nthRoot m`. -/
theorem PosSemidef.eq_nthRoot_of_pow_eq {A B : Matrix n n 𝕜} (hA : A.PosSemidef)
    (hB : B.PosSemidef) {m : ℕ} (hm : 1 ≤ m) (hBm : B ^ m = A) :
    B = hA.nthRoot m := by
  subst hBm
  exact (hB.pow_nthRoot hm).symm

/-- Existence and uniqueness of the Hermitian positive semidefinite `m`-th root of a Hermitian
positive semidefinite matrix for every `1 ≤ m`. -/
theorem existsUnique_posSemidef_pow_eq {A : Matrix n n 𝕜} (hA : A.PosSemidef)
    {m : ℕ} (hm : 1 ≤ m) :
    ∃! B : Matrix n n 𝕜, B.PosSemidef ∧ B ^ m = A :=
  ⟨hA.nthRoot m, ⟨hA.posSemidef_nthRoot m, hA.nthRoot_pow hm⟩,
    fun _ ⟨hB, hBm⟩ ↦ hA.eq_nthRoot_of_pow_eq hB hm hBm⟩

/-- Any Hermitian positive semidefinite `m`-th root (`1 ≤ m`) of a positive definite matrix is
automatically positive definite. -/
theorem PosDef.posDef_of_pow_eq {A B : Matrix n n 𝕜} (hA : A.PosDef)
    (hB : B.PosSemidef) {m : ℕ} (hm : 1 ≤ m) (hBm : B ^ m = A) :
    B.PosDef := by
  rw [hA.posSemidef.eq_nthRoot_of_pow_eq hB hm hBm]
  exact hA.posDef_nthRoot m

/-- Existence and uniqueness of the Hermitian positive semidefinite `m`-th root of a Hermitian
positive definite matrix for every `2 ≤ m`. -/
theorem PosDef.existsUnique_posSemidef_pow_eq {A : Matrix n n 𝕜} (hA : A.PosDef)
    {m : ℕ} (hm : 2 ≤ m) :
    ∃! B : Matrix n n 𝕜, B.PosSemidef ∧ B ^ m = A :=
  _root_.Matrix.existsUnique_posSemidef_pow_eq hA.posSemidef (by omega)

/-- Existence and uniqueness of the Hermitian positive definite `m`-th root of a Hermitian
positive definite matrix for every `1 ≤ m`. -/
theorem PosDef.existsUnique_posDef_pow_eq {A : Matrix n n 𝕜} (hA : A.PosDef)
    {m : ℕ} (hm : 1 ≤ m) :
    ∃! B : Matrix n n 𝕜, B.PosDef ∧ B ^ m = A :=
  ⟨hA.posSemidef.nthRoot m, ⟨hA.posDef_nthRoot m, hA.posSemidef.nthRoot_pow hm⟩,
    fun _ ⟨hB, hBm⟩ ↦ hA.posSemidef.eq_nthRoot_of_pow_eq hB.posSemidef hm hBm⟩

/-! ### Algebraic, Unitary, and Löwner Order Laws -/

/-- Every principal `m`-th root of the identity matrix is the identity matrix. -/
@[simp]
theorem PosSemidef.nthRoot_one_matrix (m : ℕ) :
    (PosSemidef.one : (1 : Matrix n n 𝕜).PosSemidef).nthRoot m = 1 := by
  by_cases hm : 1 ≤ m
  · exact ((PosSemidef.one : (1 : Matrix n n 𝕜).PosSemidef).eq_nthRoot_of_pow_eq
      PosSemidef.one hm (one_pow m)).symm
  · have hm0 : m = 0 := by omega
    subst hm0
    exact (PosSemidef.one : (1 : Matrix n n 𝕜).PosSemidef).nthRoot_zero

/-- For `1 ≤ m`, every principal `m`-th root of the zero matrix is the zero matrix. -/
theorem PosSemidef.nthRoot_zero_matrix {m : ℕ} (hm : 1 ≤ m) :
    (PosSemidef.zero : (0 : Matrix n n 𝕜).PosSemidef).nthRoot m = 0 :=
  ((PosSemidef.zero : (0 : Matrix n n 𝕜).PosSemidef).eq_nthRoot_of_pow_eq
    PosSemidef.zero hm (zero_pow (by omega))).symm

/-- For `1 ≤ p` and `1 ≤ q`, `(hA.nthRoot (p * q)) ^ p = hA.nthRoot q`. -/
theorem PosSemidef.nthRoot_mul_pow {A : Matrix n n 𝕜} (hA : A.PosSemidef)
    {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) :
    hA.nthRoot (p * q) ^ p = hA.nthRoot q := by
  have hpq : 1 ≤ p * q := Nat.succ_le_of_lt (Nat.mul_pos hp hq)
  refine hA.eq_nthRoot_of_pow_eq ((hA.posSemidef_nthRoot (p * q)).pow p) hq ?_
  rw [← pow_mul, hA.nthRoot_pow hpq]

/-- Multiplicative composition law `(hA.posSemidef_nthRoot p).nthRoot q = hA.nthRoot (p * q)`
for `1 ≤ p` and `1 ≤ q`. -/
theorem PosSemidef.nthRoot_nthRoot {A : Matrix n n 𝕜} (hA : A.PosSemidef)
    {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) :
    (hA.posSemidef_nthRoot p).nthRoot q = hA.nthRoot (p * q) := by
  have hpq : 1 ≤ p * q := Nat.succ_le_of_lt (Nat.mul_pos hp hq)
  refine hA.eq_nthRoot_of_pow_eq
    ((hA.posSemidef_nthRoot p).posSemidef_nthRoot q) hpq ?_
  rw [mul_comm p q, pow_mul, (hA.posSemidef_nthRoot p).nthRoot_pow hq, hA.nthRoot_pow hp]

/-- Any two principal roots `hA.nthRoot p` and `hA.nthRoot q` commute. -/
theorem PosSemidef.commute_nthRoot {A : Matrix n n 𝕜} (hA : A.PosSemidef) (p q : ℕ) :
    Commute (hA.nthRoot p) (hA.nthRoot q) := by
  rw [Commute, SemiconjBy, hA.nthRoot_eq_cfc p, hA.nthRoot_eq_cfc q,
    ← hA.isHermitian.cfc_eq, ← hA.isHermitian.cfc_eq,
    ← cfc_mul (fun x : ℝ ↦ x ^ (1 / (p : ℝ))) (fun x : ℝ ↦ x ^ (1 / (q : ℝ))) A,
    ← cfc_mul (fun x : ℝ ↦ x ^ (1 / (q : ℝ))) (fun x : ℝ ↦ x ^ (1 / (p : ℝ))) A]
  exact cfc_congr fun x _ ↦ mul_comm _ _

/-- Every principal root `hA.nthRoot m` commutes with `A`. -/
theorem PosSemidef.commute_nthRoot_self {A : Matrix n n 𝕜} (hA : A.PosSemidef) (m : ℕ) :
    Commute (hA.nthRoot m) A := by
  simpa only [hA.nthRoot_one] using hA.commute_nthRoot m 1

/-- Positive real homogeneity of the principal `m`-th root for `1 ≤ m`. -/
theorem PosSemidef.nthRoot_smul {A : Matrix n n 𝕜} (hA : A.PosSemidef) {c : ℝ}
    (hc : 0 ≤ c) {m : ℕ} (hm : 1 ≤ m) :
    (hA.smul hc).nthRoot m = (c ^ (1 / (m : ℝ))) • hA.nthRoot m := by
  have hm0 : (m : ℝ) ≠ 0 := by positivity
  refine ((hA.smul hc).eq_nthRoot_of_pow_eq
    ((hA.posSemidef_nthRoot m).smul (Real.rpow_nonneg hc _)) hm ?_).symm
  rw [smul_pow, hA.nthRoot_pow hm, ← Real.rpow_natCast, ← Real.rpow_mul hc,
    one_div_mul_cancel hm0, Real.rpow_one]

/-- Unitary conjugation equivariance of the principal `m`-th root. -/
theorem PosSemidef.nthRoot_unitary_conj {A : Matrix n n 𝕜} (hA : A.PosSemidef)
    (U : Matrix.unitaryGroup n 𝕜) (m : ℕ) :
    (Matrix.IsUnit.posSemidef_star_right_conjugate_iff
        (Unitary.isUnit_coe (U := U)) |>.mpr hA).nthRoot m =
      (U : Matrix n n 𝕜) * hA.nthRoot m * star (U : Matrix n n 𝕜) := by
  by_cases hm : 1 ≤ m
  · refine ((Matrix.IsUnit.posSemidef_star_right_conjugate_iff
      (Unitary.isUnit_coe (U := U)) |>.mpr hA).eq_nthRoot_of_pow_eq
      (Matrix.IsUnit.posSemidef_star_right_conjugate_iff
        (Unitary.isUnit_coe (U := U)) |>.mpr (hA.posSemidef_nthRoot m)) hm ?_).symm
    have hpow :
        ∀ k : ℕ, ((U : Matrix n n 𝕜) * hA.nthRoot m * star (U : Matrix n n 𝕜)) ^ k =
          (U : Matrix n n 𝕜) * (hA.nthRoot m ^ k) * star (U : Matrix n n 𝕜) := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ, ih, pow_succ]
        calc
          ((U : Matrix n n 𝕜) * (hA.nthRoot m ^ k) * star (U : Matrix n n 𝕜)) *
              ((U : Matrix n n 𝕜) * hA.nthRoot m * star (U : Matrix n n 𝕜))
            = (U : Matrix n n 𝕜) * (hA.nthRoot m ^ k *
                ((star (U : Matrix n n 𝕜) * (U : Matrix n n 𝕜)) * hA.nthRoot m)) *
                star (U : Matrix n n 𝕜) := by simp only [Matrix.mul_assoc]
          _ = (U : Matrix n n 𝕜) * (hA.nthRoot m ^ k * hA.nthRoot m) *
                star (U : Matrix n n 𝕜) := by
              rw [Unitary.coe_star_mul_self, one_mul]
    rw [hpow m, hA.nthRoot_pow hm]
  · have hm0 : m = 0 := by omega
    subst hm0
    simp

section Order

open scoped MatrixOrder

/-- The principal square root `hA.nthRoot 2` coincides with `CFC.sqrt A`. -/
theorem PosSemidef.nthRoot_two_eq_sqrt {A : Matrix n n 𝕜} (hA : A.PosSemidef) :
    hA.nthRoot 2 = CFC.sqrt A :=
  (CFC.sqrt_unique (a := A) hA.nthRoot_mul_nthRoot
    (hA.posSemidef_nthRoot 2).nonneg).symm

/-- Identification of `hA.nthRoot m` with the unital CFC real power `A ^ (1 / (m : ℝ))` for
`1 ≤ m`. -/
theorem PosSemidef.nthRoot_eq_rpow {A : Matrix n n 𝕜} (hA : A.PosSemidef) {m : ℕ}
    (hm : 1 ≤ m) :
    hA.nthRoot m = A ^ (1 / (m : ℝ)) := by
  rw [hA.nthRoot_of_one_le hm, ← hA.isHermitian.cfc_eq,
    ← CFC.rpow_eq_cfc_real hA.nonneg]

private lemma posDef_inv_le_inv {A B : Matrix n n 𝕜} (hA : A.PosDef) (hab : A ≤ B) :
    B⁻¹ ≤ A⁻¹ := by
  have hB : B.PosDef := by
    simpa only [add_sub_cancel] using hA.add_posSemidef (Matrix.le_iff.mp hab)
  let S : Matrix n n 𝕜 := hB.posSemidef.nthRoot 2
  have hS : S.PosDef := hB.posDef_nthRoot 2
  have hSS : S * S = B := hB.posSemidef.nthRoot_mul_nthRoot
  have hSdet : IsUnit S.det := hS.det_pos.ne'.isUnit
  let R : Matrix n n 𝕜 := S⁻¹
  have hSR : S * R = 1 := Matrix.mul_nonsing_inv _ hSdet
  have hRS : R * S = 1 := Matrix.nonsing_inv_mul _ hSdet
  have hRh : Rᴴ = R := by rw [conjTranspose_nonsing_inv, hS.isHermitian.eq]
  have hRinj : Function.Injective R.mulVec :=
    Function.LeftInverse.injective (g := S.mulVec) fun v ↦ by
      rw [mulVec_mulVec, hSR, one_mulVec]
  have hRR : R * R = B⁻¹ := by rw [← Matrix.mul_inv_rev, hSS]
  have hRBR : R * B * R = 1 := calc
    R * B * R = (R * S) * (S * R) := by simp only [← hSS, Matrix.mul_assoc]
    _ = 1 := by rw [hRS, hSR, mul_one]
  let C : Matrix n n 𝕜 := R * A * R
  have hC : C.PosDef := by
    simpa only [hRh] using hA.conjTranspose_mul_mul_same hRinj
  have hC1 : C ≤ 1 := by
    rw [Matrix.le_iff]
    dsimp [C]
    rw [← hRBR, ← Matrix.sub_mul, ← Matrix.mul_sub]
    simpa only [hRh] using (Matrix.le_iff.mp hab).conjTranspose_mul_mul_same R
  have h1Cinv : 1 ≤ C⁻¹ := by
    have hμpos : ∀ r ∈ spectrum ℝ C, 0 < r := fun r hr ↦ by
      obtain ⟨i, rfl⟩ := hC.isHermitian.spectrum_real_eq_range_eigenvalues.subset hr
      exact hC.eigenvalues_pos i
    have hμle : ∀ r ∈ spectrum ℝ C, r ≤ 1 := fun r hr ↦ by
      obtain ⟨i, rfl⟩ := hC.isHermitian.spectrum_real_eq_range_eigenvalues.subset hr
      let v : n → 𝕜 := hC.isHermitian.eigenvectorBasis i
      have hv0 : 0 ≤ star v ⬝ᵥ ((1 - C) *ᵥ v) :=
        (Matrix.le_iff.mp hC1).dotProduct_mulVec_nonneg v
      have hvv : star v ⬝ᵥ v = 1 := by
        dsimp [v]
        rw [dotProduct_comm, ← EuclideanSpace.inner_eq_star_dotProduct,
          inner_self_eq_norm_sq_to_K, hC.isHermitian.eigenvectorBasis.orthonormal.1 i]
        norm_num
      have hCv : (1 - C) *ᵥ v =
          ((1 - hC.isHermitian.eigenvalues i : ℝ) : 𝕜) • v := by
        rw [sub_mulVec, one_mulVec, hC.isHermitian.mulVec_eigenvectorBasis i,
          RCLike.real_smul_eq_coe_smul (K := 𝕜)]
        push_cast
        module
      rw [hCv, dotProduct_smul, hvv, smul_eq_mul, mul_one, RCLike.ofReal_nonneg] at hv0
      linarith
    have hCinv : C⁻¹ = cfc (fun x : ℝ ↦ x⁻¹) C := by
      nth_rw 1 [← cfc_id' ℝ C hC.isHermitian.isSelfAdjoint]
      rw [nonsing_inv_eq_ringInverse, ← cfc_inv _ C (fun r hr ↦ (hμpos r hr).ne')
        (C.finite_real_spectrum.continuousOn _) hC.isHermitian.isSelfAdjoint]
    have h1eq : (1 : Matrix n n 𝕜) = cfc (fun _ : ℝ ↦ (1 : ℝ)) C := by
      rw [cfc_const (1 : ℝ) C, Algebra.algebraMap_eq_smul_one, one_smul]
    rw [hCinv, h1eq]
    exact cfc_mono (fun r hr ↦ (one_le_inv₀ (hμpos r hr)).mpr (hμle r hr))
      (C.finite_real_spectrum.continuousOn _) (C.finite_real_spectrum.continuousOn _)
  have hCdet : IsUnit C.det := hC.det_pos.ne'.isUnit
  have hAinv : R * C⁻¹ * R = A⁻¹ := by
    refine (Matrix.inv_eq_left_inv ?_).symm
    have hSCS : S * C * S = A := calc
      S * (R * A * R) * S = (S * R) * A * (R * S) := by simp only [Matrix.mul_assoc]
      _ = A := by rw [hSR, hRS, one_mul, mul_one]
    calc
      (R * C⁻¹ * R) * A
        = (R * C⁻¹ * R) * (S * C * S) := by rw [hSCS]
      _ = R * (C⁻¹ * ((R * S) * C)) * S := by simp only [Matrix.mul_assoc]
      _ = R * (C⁻¹ * C) * S := by rw [hRS, one_mul]
      _ = R * S := by rw [Matrix.nonsing_inv_mul _ hCdet, mul_one]
      _ = 1 := hRS
  rw [Matrix.le_iff, ← hAinv, ← hRR]
  have hdiff : R * C⁻¹ * R - R * R = Rᴴ * (C⁻¹ - 1) * R := by
    rw [hRh, Matrix.mul_sub, Matrix.sub_mul, mul_one]
  rw [hdiff]
  exact (Matrix.le_iff.mp h1Cinv).conjTranspose_mul_mul_same R

private lemma cfcₙ_rpowIntegrand₀₁_eq {M : Matrix n n 𝕜} (hM : M.PosSemidef)
    {q t : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) (ht : 0 < t) :
    cfcₙ (Real.rpowIntegrand₀₁ q t) M =
      t ^ (q - 1) • (1 : Matrix n n 𝕜) - t ^ q • (t • (1 : Matrix n n 𝕜) + M)⁻¹ := by
  open scoped Matrix.Norms.L2Operator in
  let _ : NormedAlgebra ℝ (Matrix n n 𝕜) := Matrix.l2OpNormedAlgebraReal (n := n) (𝕜 := 𝕜)
  have hfin : (spectrum ℝ M).Finite := M.finite_real_spectrum
  have hqfin : (quasispectrum ℝ M).Finite :=
    quasispectrum_eq_spectrum_union_zero ℝ M ▸ hfin.union (Set.finite_singleton 0)
  have h1 : t • (1 : Matrix n n 𝕜) + M = cfc (fun r : ℝ ↦ t + r) M := by
    rw [cfc_const_add (R := ℝ) t (fun r : ℝ ↦ r) M, cfc_id' ℝ M hM.isHermitian.isSelfAdjoint,
      Algebra.algebraMap_eq_smul_one]
  have hden : ∀ r ∈ spectrum ℝ M, t + r ≠ 0 := fun r hr ↦ by
    linarith [spectrum_nonneg_of_nonneg hM.nonneg hr]
  have hinv : (t • (1 : Matrix n n 𝕜) + M)⁻¹ = cfc (fun r : ℝ ↦ (t + r)⁻¹) M := by
    rw [h1, nonsing_inv_eq_ringInverse,
      ← cfc_inv _ M hden (hfin.continuousOn _) hM.isHermitian.isSelfAdjoint]
  rw [cfcₙ_eq_cfc (hf := hqfin.continuousOn _) (hf0 := Real.rpowIntegrand₀₁_zero_right),
    Real.rpowIntegrand₀₁_eq_sub hq.2.ne ht,
    cfc_sub _ _ M (hfin.continuousOn _) (hfin.continuousOn _),
    cfc_const (t ^ (q - 1)) M, cfc_const_mul (t ^ q) _ M (hfin.continuousOn _),
    Algebra.algebraMap_eq_smul_one, hinv]

/-- Löwner–Heinz operator monotonicity of the principal `m`-th root for `1 ≤ m`: if `A` and
`B` are positive semidefinite and `A ≤ B` in the Loewner order, then
`hA.nthRoot m ≤ hB.nthRoot m`. -/
theorem PosSemidef.nthRoot_le_nthRoot {A B : Matrix n n 𝕜} (hA : A.PosSemidef)
    (hB : B.PosSemidef) (hAB : A ≤ B) {m : ℕ} (hm : 1 ≤ m) :
    hA.nthRoot m ≤ hB.nthRoot m := by
  open scoped Matrix.Norms.L2Operator NNReal in
  rw [hA.nthRoot_eq_rpow hm, hB.nthRoot_eq_rpow hm]
  rcases eq_or_lt_of_le hm with rfl | hm1
  · simp only [Nat.cast_one, div_one]
    rwa [CFC.rpow_one A hA.nonneg, CFC.rpow_one B hB.nonneg]
  · let _ : NormedAlgebra ℝ (Matrix n n 𝕜) := Matrix.l2OpNormedAlgebraReal (n := n) (𝕜 := 𝕜)
    let q : ℝ := 1 / (m : ℝ)
    have hq0 : 0 < q := by positivity
    have hq1 : q < 1 := by
      rw [div_lt_one (by exact_mod_cast (by omega : 0 < m))]
      exact_mod_cast hm1
    let qnn : ℝ≥0 := ⟨q, hq0.le⟩
    obtain ⟨μ, hμ⟩ := CFC.exists_measure_nnrpow_eq_integral_cfcₙ_rpowIntegrand₀₁
      (Matrix n n 𝕜) (⟨hq0, hq1⟩ : qnn ∈ Set.Ioo (0 : ℝ≥0) 1)
    have hrep : ∀ {M : Matrix n n 𝕜}, 0 ≤ M →
        M ^ q = ∫ t in Set.Ioi 0, cfcₙ (Real.rpowIntegrand₀₁ (qnn : ℝ) t) M ∂μ :=
      fun {M} hM ↦ by
        change M ^ (qnn : ℝ) = _
        rw [← CFC.nnrpow_eq_rpow (hq0 : 0 < qnn)]
        exact (hμ M hM).2
    rw [hrep hA.nonneg, hrep hB.nonneg]
    refine MeasureTheory.integral_mono_ae (hμ A hA.nonneg).1 (hμ B hB.nonneg).1 ?_
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with t ht
    have ht_pos : 0 < t := ht
    have hq_mem : (qnn : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨hq0, hq1⟩
    rw [cfcₙ_rpowIntegrand₀₁_eq hA hq_mem ht_pos,
      cfcₙ_rpowIntegrand₀₁_eq hB hq_mem ht_pos]
    have hAt : (t • (1 : Matrix n n 𝕜) + A).PosDef :=
      (PosDef.one.smul ht_pos).add_posSemidef hA
    exact sub_le_sub_left (smul_le_smul_of_nonneg_left
      (posDef_inv_le_inv hAt (add_le_add_right hAB (t • (1 : Matrix n n 𝕜))))
      (Real.rpow_nonneg ht_pos.le q)) _

end Order

end General

/-! ### Non-Vacuity Witnesses and Hypothesis-Sharpness Counterexamples -/

section Witnesses

private def embedTwo {𝕜 n : Type*} [RCLike 𝕜] [DecidableEq n]
    (i₀ i₁ : n) (a b c : ℝ) : Matrix n n 𝕜 :=
  Matrix.of fun i j ↦
    if i = i₀ ∧ j = i₀ then (a : 𝕜)
    else if (i = i₀ ∧ j = i₁) ∨ (i = i₁ ∧ j = i₀) then (b : 𝕜)
    else if i = i₁ ∧ j = i₁ then (c : 𝕜)
    else if i = j then 1
    else 0

private lemma embedTwo_apply_fst_fst {𝕜 n : Type*} [RCLike 𝕜] [DecidableEq n]
    (i₀ i₁ : n) (a b c : ℝ) :
    (embedTwo i₀ i₁ a b c : Matrix n n 𝕜) i₀ i₀ = (a : 𝕜) := by
  simp [embedTwo]

private lemma embedTwo_apply_fst_snd {𝕜 n : Type*} [RCLike 𝕜] [DecidableEq n]
    {i₀ i₁ : n} (hi : i₀ ≠ i₁) (a b c : ℝ) :
    (embedTwo i₀ i₁ a b c : Matrix n n 𝕜) i₀ i₁ = (b : 𝕜) := by
  simp [embedTwo, hi, hi.symm]

private lemma embedTwo_apply_snd_fst {𝕜 n : Type*} [RCLike 𝕜] [DecidableEq n]
    {i₀ i₁ : n} (hi : i₀ ≠ i₁) (a b c : ℝ) :
    (embedTwo i₀ i₁ a b c : Matrix n n 𝕜) i₁ i₀ = (b : 𝕜) := by
  simp [embedTwo, hi.symm]

private lemma embedTwo_apply_snd_snd {𝕜 n : Type*} [RCLike 𝕜] [DecidableEq n]
    {i₀ i₁ : n} (hi : i₀ ≠ i₁) (a b c : ℝ) :
    (embedTwo i₀ i₁ a b c : Matrix n n 𝕜) i₁ i₁ = (c : 𝕜) := by
  simp [embedTwo, hi.symm]

private lemma embedTwo_apply_diag_of_ne {𝕜 n : Type*} [RCLike 𝕜] [DecidableEq n]
    {i₀ i₁ k : n} (hk₀ : k ≠ i₀) (hk₁ : k ≠ i₁) (a b c : ℝ) :
    (embedTwo i₀ i₁ a b c : Matrix n n 𝕜) k k = 1 := by
  simp [embedTwo, hk₀, hk₁]

private lemma embedTwo_apply_of_ne {𝕜 n : Type*} [RCLike 𝕜] [DecidableEq n]
    (i₀ i₁ : n) {i j : n} (hij : i ≠ j)
    (h₀₁ : ¬ (i = i₀ ∧ j = i₁)) (h₁₀ : ¬ (i = i₁ ∧ j = i₀)) (a b c : ℝ) :
    (embedTwo i₀ i₁ a b c : Matrix n n 𝕜) i j = 0 := by
  by_cases h0 : i = i₀ ∧ j = i₀
  · exact absurd (h0.1.trans h0.2.symm) hij
  · by_cases h1 : i = i₁ ∧ j = i₁
    · exact absurd (h1.1.trans h1.2.symm) hij
    · simp [embedTwo, hij, h₀₁, h₁₀, h0, h1]

private lemma sum_univ_eq_add_two {n α : Type*} [Fintype n] [DecidableEq n]
    [AddCommMonoid α] {i₀ i₁ : n} (hi : i₀ ≠ i₁) (f : n → α) :
    ∑ k : n, f k =
      f i₀ + f i₁ + ∑ k ∈ (Finset.univ.erase i₀).erase i₁, f k := by
  have h₁ : i₁ ∈ Finset.univ.erase i₀ := Finset.mem_erase.mpr ⟨hi.symm, Finset.mem_univ _⟩
  rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ i₀),
    ← Finset.add_sum_erase (Finset.univ.erase i₀) f h₁, add_assoc]

private lemma embedTwo_mul {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    {i₀ i₁ : n} (hi : i₀ ≠ i₁) {a₁ b₁ c₁ a₂ b₂ c₂ : ℝ}
    (hcomm : a₁ * b₂ + b₁ * c₂ = b₁ * a₂ + c₁ * b₂) :
    (embedTwo i₀ i₁ a₁ b₁ c₁ : Matrix n n 𝕜) * embedTwo i₀ i₁ a₂ b₂ c₂ =
      embedTwo i₀ i₁ (a₁ * a₂ + b₁ * b₂) (a₁ * b₂ + b₁ * c₂) (b₁ * b₂ + c₁ * c₂) := by
  ext i j
  rw [Matrix.mul_apply, sum_univ_eq_add_two hi]
  by_cases hi₀ : i = i₀ <;> by_cases hi₁ : i = i₁ <;>
    by_cases hj₀ : j = i₀ <;> by_cases hj₁ : j = i₁
  all_goals try exact absurd (hi₀.symm.trans hi₁) hi
  all_goals try exact absurd (hj₀.symm.trans hj₁) hi
  · rw [hi₀, hj₀]
    have htail : ∑ k ∈ (Finset.univ.erase i₀).erase i₁,
        (embedTwo i₀ i₁ a₁ b₁ c₁ : Matrix n n 𝕜) i₀ k *
          embedTwo i₀ i₁ a₂ b₂ c₂ k i₀ = 0 :=
      Finset.sum_eq_zero fun k hk ↦ by
        have hk₀ : k ≠ i₀ := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hk)).1
        have hk₁ : k ≠ i₁ := (Finset.mem_erase.mp hk).1
        rw [embedTwo_apply_of_ne i₀ i₁ hk₀.symm (fun h ↦ hk₁ h.2) (fun h ↦ hi h.1) a₁ b₁ c₁,
          zero_mul]
    rw [htail, add_zero, embedTwo_apply_fst_fst, embedTwo_apply_fst_fst,
      embedTwo_apply_fst_snd hi, embedTwo_apply_snd_fst hi, embedTwo_apply_fst_fst]
    push_cast; ring
  · rw [hi₀, hj₁]
    have htail : ∑ k ∈ (Finset.univ.erase i₀).erase i₁,
        (embedTwo i₀ i₁ a₁ b₁ c₁ : Matrix n n 𝕜) i₀ k *
          embedTwo i₀ i₁ a₂ b₂ c₂ k i₁ = 0 :=
      Finset.sum_eq_zero fun k hk ↦ by
        have hk₀ : k ≠ i₀ := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hk)).1
        have hk₁ : k ≠ i₁ := (Finset.mem_erase.mp hk).1
        rw [embedTwo_apply_of_ne i₀ i₁ hk₀.symm (fun h ↦ hk₁ h.2) (fun h ↦ hi h.1) a₁ b₁ c₁,
          zero_mul]
    rw [htail, add_zero, embedTwo_apply_fst_fst, embedTwo_apply_fst_snd hi,
      embedTwo_apply_fst_snd hi, embedTwo_apply_snd_snd hi, embedTwo_apply_fst_snd hi]
    push_cast; ring
  · rw [hi₀]
    have h0 : (embedTwo i₀ i₁ a₂ b₂ c₂ : Matrix n n 𝕜) i₀ j = 0 :=
      embedTwo_apply_of_ne i₀ i₁ (Ne.symm hj₀) (fun h ↦ hj₁ h.2) (fun h ↦ hi h.1) a₂ b₂ c₂
    have h1 : (embedTwo i₀ i₁ a₂ b₂ c₂ : Matrix n n 𝕜) i₁ j = 0 :=
      embedTwo_apply_of_ne i₀ i₁ (Ne.symm hj₁) (fun h ↦ hi.symm h.1) (fun h ↦ hj₀ h.2) a₂ b₂ c₂
    have htail : ∑ k ∈ (Finset.univ.erase i₀).erase i₁,
        (embedTwo i₀ i₁ a₁ b₁ c₁ : Matrix n n 𝕜) i₀ k *
          embedTwo i₀ i₁ a₂ b₂ c₂ k j = 0 :=
      Finset.sum_eq_zero fun k hk ↦ by
        have hk₀ : k ≠ i₀ := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hk)).1
        have hk₁ : k ≠ i₁ := (Finset.mem_erase.mp hk).1
        rw [embedTwo_apply_of_ne i₀ i₁ hk₀.symm (fun h ↦ hk₁ h.2) (fun h ↦ hi h.1) a₁ b₁ c₁,
          zero_mul]
    rw [h0, h1, htail, mul_zero, mul_zero, add_zero, zero_add]
    exact (embedTwo_apply_of_ne i₀ i₁ (Ne.symm hj₀) (fun h ↦ hj₁ h.2) (fun h ↦ hi h.1) _ _ _).symm
  · rw [hi₁, hj₀]
    have htail : ∑ k ∈ (Finset.univ.erase i₀).erase i₁,
        (embedTwo i₀ i₁ a₁ b₁ c₁ : Matrix n n 𝕜) i₁ k *
          embedTwo i₀ i₁ a₂ b₂ c₂ k i₀ = 0 :=
      Finset.sum_eq_zero fun k hk ↦ by
        have hk₀ : k ≠ i₀ := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hk)).1
        have hk₁ : k ≠ i₁ := (Finset.mem_erase.mp hk).1
        rw [embedTwo_apply_of_ne i₀ i₁ hk₁.symm (fun h ↦ hi.symm h.1) (fun h ↦ hk₀ h.2) a₁ b₁ c₁,
          zero_mul]
    rw [htail, add_zero, embedTwo_apply_snd_fst hi, embedTwo_apply_fst_fst,
      embedTwo_apply_snd_snd hi, embedTwo_apply_snd_fst hi, embedTwo_apply_snd_fst hi]
    have hcomm' : ((b₁ * a₂ + c₁ * b₂ : ℝ) : 𝕜) = ((a₁ * b₂ + b₁ * c₂ : ℝ) : 𝕜) :=
      congrArg _ hcomm.symm
    push_cast at hcomm' ⊢
    exact hcomm'
  · rw [hi₁, hj₁]
    have htail : ∑ k ∈ (Finset.univ.erase i₀).erase i₁,
        (embedTwo i₀ i₁ a₁ b₁ c₁ : Matrix n n 𝕜) i₁ k *
          embedTwo i₀ i₁ a₂ b₂ c₂ k i₁ = 0 :=
      Finset.sum_eq_zero fun k hk ↦ by
        have hk₀ : k ≠ i₀ := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hk)).1
        have hk₁ : k ≠ i₁ := (Finset.mem_erase.mp hk).1
        rw [embedTwo_apply_of_ne i₀ i₁ hk₁.symm (fun h ↦ hi.symm h.1) (fun h ↦ hk₀ h.2) a₁ b₁ c₁,
          zero_mul]
    rw [htail, add_zero, embedTwo_apply_snd_fst hi, embedTwo_apply_fst_snd hi,
      embedTwo_apply_snd_snd hi, embedTwo_apply_snd_snd hi, embedTwo_apply_snd_snd hi]
    push_cast; ring
  · rw [hi₁]
    have h0 : (embedTwo i₀ i₁ a₂ b₂ c₂ : Matrix n n 𝕜) i₀ j = 0 :=
      embedTwo_apply_of_ne i₀ i₁ (Ne.symm hj₀) (fun h ↦ hj₁ h.2) (fun h ↦ hi h.1) a₂ b₂ c₂
    have h1 : (embedTwo i₀ i₁ a₂ b₂ c₂ : Matrix n n 𝕜) i₁ j = 0 :=
      embedTwo_apply_of_ne i₀ i₁ (Ne.symm hj₁) (fun h ↦ hi.symm h.1) (fun h ↦ hj₀ h.2) a₂ b₂ c₂
    have htail : ∑ k ∈ (Finset.univ.erase i₀).erase i₁,
        (embedTwo i₀ i₁ a₁ b₁ c₁ : Matrix n n 𝕜) i₁ k *
          embedTwo i₀ i₁ a₂ b₂ c₂ k j = 0 :=
      Finset.sum_eq_zero fun k hk ↦ by
        have hk₀ : k ≠ i₀ := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hk)).1
        have hk₁ : k ≠ i₁ := (Finset.mem_erase.mp hk).1
        rw [embedTwo_apply_of_ne i₀ i₁ hk₁.symm (fun h ↦ hi.symm h.1) (fun h ↦ hk₀ h.2) a₁ b₁ c₁,
          zero_mul]
    rw [h0, h1, htail, mul_zero, mul_zero, add_zero, zero_add]
    exact (embedTwo_apply_of_ne i₀ i₁ (Ne.symm hj₁) (fun h ↦ hi.symm h.1)
      (fun h ↦ hj₀ h.2) _ _ _).symm
  · rw [hj₀]
    have h0 : (embedTwo i₀ i₁ a₁ b₁ c₁ : Matrix n n 𝕜) i i₀ = 0 :=
      embedTwo_apply_of_ne i₀ i₁ hi₀ (fun h ↦ hi₀ h.1) (fun h ↦ hi₁ h.1) a₁ b₁ c₁
    have h1 : (embedTwo i₀ i₁ a₁ b₁ c₁ : Matrix n n 𝕜) i i₁ = 0 :=
      embedTwo_apply_of_ne i₀ i₁ hi₁ (fun h ↦ hi₀ h.1) (fun h ↦ hi₁ h.1) a₁ b₁ c₁
    have htail : ∑ k ∈ (Finset.univ.erase i₀).erase i₁,
        (embedTwo i₀ i₁ a₁ b₁ c₁ : Matrix n n 𝕜) i k *
          embedTwo i₀ i₁ a₂ b₂ c₂ k i₀ = 0 :=
      Finset.sum_eq_zero fun k hk ↦ by
        have hk₀ : k ≠ i₀ := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hk)).1
        have hk₁ : k ≠ i₁ := (Finset.mem_erase.mp hk).1
        rw [embedTwo_apply_of_ne i₀ i₁ hk₀ (fun h ↦ hk₀ h.1) (fun h ↦ hk₁ h.1) a₂ b₂ c₂, mul_zero]
    rw [h0, h1, htail, zero_mul, zero_mul, add_zero, zero_add]
    exact (embedTwo_apply_of_ne i₀ i₁ hi₀ (fun h ↦ hi₀ h.1) (fun h ↦ hi₁ h.1) _ _ _).symm
  · rw [hj₁]
    have h0 : (embedTwo i₀ i₁ a₁ b₁ c₁ : Matrix n n 𝕜) i i₀ = 0 :=
      embedTwo_apply_of_ne i₀ i₁ hi₀ (fun h ↦ hi₀ h.1) (fun h ↦ hi₁ h.1) a₁ b₁ c₁
    have h1 : (embedTwo i₀ i₁ a₁ b₁ c₁ : Matrix n n 𝕜) i i₁ = 0 :=
      embedTwo_apply_of_ne i₀ i₁ hi₁ (fun h ↦ hi₀ h.1) (fun h ↦ hi₁ h.1) a₁ b₁ c₁
    have htail : ∑ k ∈ (Finset.univ.erase i₀).erase i₁,
        (embedTwo i₀ i₁ a₁ b₁ c₁ : Matrix n n 𝕜) i k *
          embedTwo i₀ i₁ a₂ b₂ c₂ k i₁ = 0 :=
      Finset.sum_eq_zero fun k hk ↦ by
        have hk₀ : k ≠ i₀ := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hk)).1
        have hk₁ : k ≠ i₁ := (Finset.mem_erase.mp hk).1
        rw [embedTwo_apply_of_ne i₀ i₁ hk₁ (fun h ↦ hk₀ h.1) (fun h ↦ hk₁ h.1) a₂ b₂ c₂, mul_zero]
    rw [h0, h1, htail, zero_mul, zero_mul, add_zero, zero_add]
    exact (embedTwo_apply_of_ne i₀ i₁ hi₁ (fun h ↦ hi₀ h.1) (fun h ↦ hi₁ h.1) _ _ _).symm
  · have ht₀ : (embedTwo i₀ i₁ a₁ b₁ c₁ : Matrix n n 𝕜) i i₀ = 0 :=
      embedTwo_apply_of_ne i₀ i₁ hi₀ (fun h ↦ hi₀ h.1) (fun h ↦ hi₁ h.1) a₁ b₁ c₁
    have ht₁ : (embedTwo i₀ i₁ a₁ b₁ c₁ : Matrix n n 𝕜) i i₁ = 0 :=
      embedTwo_apply_of_ne i₀ i₁ hi₁ (fun h ↦ hi₀ h.1) (fun h ↦ hi₁ h.1) a₁ b₁ c₁
    rw [ht₀, ht₁, zero_mul, zero_mul, add_zero, zero_add]
    by_cases hij : i = j
    · rw [hij, embedTwo_apply_diag_of_ne hj₀ hj₁]
      have hj_mem : j ∈ (Finset.univ.erase i₀).erase i₁ :=
        Finset.mem_erase.mpr ⟨hj₁, Finset.mem_erase.mpr ⟨hj₀, Finset.mem_univ _⟩⟩
      rw [Finset.sum_eq_single j]
      · rw [embedTwo_apply_diag_of_ne hj₀ hj₁, embedTwo_apply_diag_of_ne hj₀ hj₁, mul_one]
      · intro k _ hkj
        rw [embedTwo_apply_of_ne i₀ i₁ hkj.symm (fun h ↦ hj₀ h.1) (fun h ↦ hj₁ h.1) a₁ b₁ c₁,
          zero_mul]
      · intro hnot
        exact absurd hj_mem hnot
    · rw [embedTwo_apply_of_ne i₀ i₁ hij (fun h ↦ hi₀ h.1) (fun h ↦ hi₁ h.1)]
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hk₀ : k ≠ i₀ := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hk)).1
      have hk₁ : k ≠ i₁ := (Finset.mem_erase.mp hk).1
      by_cases hik : i = k
      · rw [← hik, embedTwo_apply_of_ne i₀ i₁ hij (fun h ↦ hi₀ h.1) (fun h ↦ hi₁ h.1) a₂ b₂ c₂,
          mul_zero]
      · rw [embedTwo_apply_of_ne i₀ i₁ hik (fun h ↦ hi₀ h.1) (fun h ↦ hi₁ h.1) a₁ b₁ c₁,
          zero_mul]

private lemma quadratic_form_rclike_identity {𝕜 : Type*} [RCLike 𝕜]
    (a b c : ℝ) (z₀ z₁ : 𝕜) :
    a * RCLike.re (star z₀ * ((a : 𝕜) * z₀ + (b : 𝕜) * z₁) +
        star z₁ * ((b : 𝕜) * z₀ + (c : 𝕜) * z₁)) =
      ‖(a : 𝕜) * z₀ + (b : 𝕜) * z₁‖ ^ 2 + (a * c - b ^ 2) * ‖z₁‖ ^ 2 := by
  have hstar : ∀ r : ℝ, star (r : 𝕜) = (r : 𝕜) := fun r ↦ by
    rw [RCLike.star_def, RCLike.conj_ofReal]
  have hnorm : ∀ w : 𝕜, star w * w = ((‖w‖ ^ 2 : ℝ) : 𝕜) := fun w ↦ by
    rw [RCLike.star_def, RCLike.conj_mul, RCLike.ofReal_pow]
  have halg :
      (a : 𝕜) * (star z₀ * ((a : 𝕜) * z₀ + (b : 𝕜) * z₁) +
          star z₁ * ((b : 𝕜) * z₀ + (c : 𝕜) * z₁)) =
        star ((a : 𝕜) * z₀ + (b : 𝕜) * z₁) * ((a : 𝕜) * z₀ + (b : 𝕜) * z₁) +
          ((a * c - b ^ 2 : ℝ) : 𝕜) * (star z₁ * z₁) := by
    simp only [star_add, star_mul, hstar]
    push_cast
    ring
  have hre := congrArg RCLike.re halg
  rw [hnorm, hnorm, ← RCLike.real_smul_eq_coe_mul, RCLike.smul_re] at hre
  have hrhs :
      RCLike.re (((‖(a : 𝕜) * z₀ + (b : 𝕜) * z₁‖ ^ 2 : ℝ) : 𝕜) +
          ((a * c - b ^ 2 : ℝ) : 𝕜) * ((‖z₁‖ ^ 2 : ℝ) : 𝕜)) =
        ‖(a : 𝕜) * z₀ + (b : 𝕜) * z₁‖ ^ 2 + (a * c - b ^ 2) * ‖z₁‖ ^ 2 := by
    have hcast :
        ((‖(a : 𝕜) * z₀ + (b : 𝕜) * z₁‖ ^ 2 : ℝ) : 𝕜) +
            ((a * c - b ^ 2 : ℝ) : 𝕜) * ((‖z₁‖ ^ 2 : ℝ) : 𝕜) =
          ((‖(a : 𝕜) * z₀ + (b : 𝕜) * z₁‖ ^ 2 + (a * c - b ^ 2) * ‖z₁‖ ^ 2 : ℝ) : 𝕜) := by
      push_cast; ring
    rw [hcast, RCLike.ofReal_re]
  exact hre.trans hrhs

private lemma posDef_embedTwo {𝕜 n : Type*} [RCLike 𝕜] [Finite n] [DecidableEq n]
    {i₀ i₁ : n} (hi : i₀ ≠ i₁) {a b c : ℝ} (ha : 0 < a) (hdet : b ^ 2 < a * c) :
    (embedTwo i₀ i₁ a b c : Matrix n n 𝕜).PosDef := by
  cases nonempty_fintype n
  let M : Matrix n n 𝕜 := embedTwo i₀ i₁ a b c
  change M.PosDef
  have hstar : ∀ r : ℝ, star (r : 𝕜) = (r : 𝕜) := fun r ↦ by
    rw [RCLike.star_def, RCLike.conj_ofReal]
  refine PosDef.of_dotProduct_mulVec_pos ?_ fun x hx ↦ ?_
  · change Mᴴ = M
    ext i j
    simp only [Matrix.conjTranspose_apply, M, embedTwo, Matrix.of_apply, and_comm, or_comm,
      eq_comm]
    split_ifs <;> simp [hstar]
  · have hmul₀ : (M *ᵥ x) i₀ = (a : 𝕜) * x i₀ + (b : 𝕜) * x i₁ := by
      rw [mulVec, dotProduct, sum_univ_eq_add_two hi]
      have htail : ∑ k ∈ (Finset.univ.erase i₀).erase i₁, M i₀ k * x k = 0 :=
        Finset.sum_eq_zero fun k hk ↦ by
          have hk₀ : k ≠ i₀ := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hk)).1
          have hk₁ : k ≠ i₁ := (Finset.mem_erase.mp hk).1
          rw [show M i₀ k = 0 from
            embedTwo_apply_of_ne i₀ i₁ hk₀.symm (fun h ↦ hk₁ h.2) (fun h ↦ hi h.1) a b c,
            zero_mul]
      rw [htail, add_zero, show M i₀ i₀ = (a : 𝕜) from embedTwo_apply_fst_fst i₀ i₁ a b c,
        show M i₀ i₁ = (b : 𝕜) from embedTwo_apply_fst_snd hi a b c]
    have hmul₁ : (M *ᵥ x) i₁ = (b : 𝕜) * x i₀ + (c : 𝕜) * x i₁ := by
      rw [mulVec, dotProduct, sum_univ_eq_add_two hi]
      have htail : ∑ k ∈ (Finset.univ.erase i₀).erase i₁, M i₁ k * x k = 0 :=
        Finset.sum_eq_zero fun k hk ↦ by
          have hk₀ : k ≠ i₀ := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hk)).1
          have hk₁ : k ≠ i₁ := (Finset.mem_erase.mp hk).1
          rw [show M i₁ k = 0 from
            embedTwo_apply_of_ne i₀ i₁ hk₁.symm (fun h ↦ hi.symm h.1) (fun h ↦ hk₀ h.2) a b c,
            zero_mul]
      rw [htail, add_zero, show M i₁ i₀ = (b : 𝕜) from embedTwo_apply_snd_fst hi a b c,
        show M i₁ i₁ = (c : 𝕜) from embedTwo_apply_snd_snd hi a b c]
    have hmulk : ∀ k ∈ (Finset.univ.erase i₀).erase i₁, (M *ᵥ x) k = x k := fun k hk ↦ by
      have hk₀ : k ≠ i₀ := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hk)).1
      have hk₁ : k ≠ i₁ := (Finset.mem_erase.mp hk).1
      rw [mulVec, dotProduct, sum_univ_eq_add_two hi]
      have h0 : M k i₀ = 0 :=
        embedTwo_apply_of_ne i₀ i₁ hk₀ (fun h ↦ hk₀ h.1) (fun h ↦ hk₁ h.1) a b c
      have h1 : M k i₁ = 0 :=
        embedTwo_apply_of_ne i₀ i₁ hk₁ (fun h ↦ hk₀ h.1) (fun h ↦ hk₁ h.1) a b c
      rw [h0, h1, zero_mul, zero_mul, add_zero, zero_add, Finset.sum_eq_single k]
      · rw [show M k k = 1 from embedTwo_apply_diag_of_ne hk₀ hk₁ a b c, one_mul]
      · intro j _ hjk
        rw [show M k j = 0 from
          embedTwo_apply_of_ne i₀ i₁ hjk.symm (fun h ↦ hk₀ h.1) (fun h ↦ hk₁ h.1) a b c,
          zero_mul]
      · intro hnot
        exact absurd hk hnot
    have hquad : star x ⬝ᵥ (M *ᵥ x) =
        star (x i₀) * ((a : 𝕜) * x i₀ + (b : 𝕜) * x i₁) +
          star (x i₁) * ((b : 𝕜) * x i₀ + (c : 𝕜) * x i₁) +
          ∑ k ∈ (Finset.univ.erase i₀).erase i₁, star (x k) * x k := by
      rw [dotProduct, sum_univ_eq_add_two hi, hmul₀, hmul₁]
      congr 1
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      simp only [Pi.star_apply, hmulk k hk]
    have him : RCLike.im (star x ⬝ᵥ (M *ᵥ x)) = 0 := by
      refine RCLike.conj_eq_iff_im.mp ?_
      rw [← RCLike.star_def, hquad]
      simp only [star_add, star_mul, hstar, star_star, star_sum]
      ring
    have hnorm : ∀ w : 𝕜, RCLike.re (star w * w) = ‖w‖ ^ 2 := fun w ↦ by
      rw [RCLike.star_def, RCLike.conj_mul, ← RCLike.ofReal_pow, RCLike.ofReal_re]
    have hre : RCLike.re (star x ⬝ᵥ (M *ᵥ x)) =
        RCLike.re (star (x i₀) * ((a : 𝕜) * x i₀ + (b : 𝕜) * x i₁) +
          star (x i₁) * ((b : 𝕜) * x i₀ + (c : 𝕜) * x i₁)) +
          ∑ k ∈ (Finset.univ.erase i₀).erase i₁, ‖x k‖ ^ 2 := by
      rw [hquad, map_add, map_sum]
      congr 1
      exact Finset.sum_congr rfl fun k _ ↦ hnorm (x k)
    have h2x2_nonneg : 0 ≤ RCLike.re (star (x i₀) * ((a : 𝕜) * x i₀ + (b : 𝕜) * x i₁) +
        star (x i₁) * ((b : 𝕜) * x i₀ + (c : 𝕜) * x i₁)) := by
      have hid := quadratic_form_rclike_identity a b c (x i₀) (x i₁)
      have hrhs : 0 ≤ ‖(a : 𝕜) * x i₀ + (b : 𝕜) * x i₁‖ ^ 2 + (a * c - b ^ 2) * ‖x i₁‖ ^ 2 := by
        nlinarith [sq_nonneg ‖(a : 𝕜) * x i₀ + (b : 𝕜) * x i₁‖, sq_nonneg ‖x i₁‖]
      nlinarith
    have htail_nonneg : 0 ≤ ∑ k ∈ (Finset.univ.erase i₀).erase i₁, ‖x k‖ ^ 2 :=
      Finset.sum_nonneg fun k _ ↦ sq_nonneg _
    refine RCLike.pos_iff.mpr ⟨?_, him⟩
    rw [hre]
    refine lt_of_le_of_ne (add_nonneg h2x2_nonneg htail_nonneg) (Ne.symm fun hzero ↦ hx ?_)
    have h2x2_zero : RCLike.re (star (x i₀) * ((a : 𝕜) * x i₀ + (b : 𝕜) * x i₁) +
        star (x i₁) * ((b : 𝕜) * x i₀ + (c : 𝕜) * x i₁)) = 0 := by linarith
    have htail_zero : ∑ k ∈ (Finset.univ.erase i₀).erase i₁, ‖x k‖ ^ 2 = 0 := by linarith
    have hid := quadratic_form_rclike_identity a b c (x i₀) (x i₁)
    rw [h2x2_zero, mul_zero] at hid
    have hx₁ : x i₁ = 0 := by
      have h1 : ‖x i₁‖ ^ 2 = 0 := by
        nlinarith [sq_nonneg ‖(a : 𝕜) * x i₀ + (b : 𝕜) * x i₁‖, sq_nonneg ‖x i₁‖]
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp h1)
    have hx₀ : x i₀ = 0 := by
      have h0 : ‖(a : 𝕜) * x i₀‖ ^ 2 = 0 := by
        rw [hx₁, mul_zero, add_zero] at hid
        nlinarith [sq_nonneg ‖x i₁‖]
      have ha_ne : (a : 𝕜) ≠ 0 := RCLike.ofReal_ne_zero.mpr ha.ne'
      exact (mul_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp h0))).resolve_left ha_ne
    ext k
    by_cases hk₀ : k = i₀
    · exact hk₀ ▸ hx₀
    · by_cases hk₁ : k = i₁
      · exact hk₁ ▸ hx₁
      · have hk_mem : k ∈ (Finset.univ.erase i₀).erase i₁ :=
          Finset.mem_erase.mpr ⟨hk₁, Finset.mem_erase.mpr ⟨hk₀, Finset.mem_univ _⟩⟩
        have hnk : ‖x k‖ ^ 2 = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ sq_nonneg _).mp htail_zero k hk_mem
        exact norm_eq_zero.mp (sq_eq_zero_iff.mp hnk)

section GeneralWitnesses

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

/-- Explicit non-diagonal Hermitian positive definite matrix witness in `Matrix n n 𝕜`
(`[RCLike 𝕜]`, `[Nontrivial n]`) with explicit positive definite square root and cube root. -/
theorem exists_posDef_nthRoot_witness [Nontrivial n] :
    ∃ (A B₂ B₃ : Matrix n n 𝕜) (hA : A.PosDef),
      (∃ i j, i ≠ j ∧ A i j ≠ 0) ∧ B₂.PosDef ∧ B₃.PosDef ∧
      B₂ ^ 2 = A ∧ B₃ ^ 3 = A ∧
      hA.posSemidef.nthRoot 2 = B₂ ∧ hA.posSemidef.nthRoot 3 = B₃ := by
  obtain ⟨i₀, i₁, hi⟩ := exists_pair_ne n
  let A : Matrix n n 𝕜 := embedTwo i₀ i₁ (1033 / 25) (-756 / 25) (592 / 25)
  let B₂ : Matrix n n 𝕜 := embedTwo i₀ i₁ (137 / 25) (-84 / 25) (88 / 25)
  let B₃ : Matrix n n 𝕜 := embedTwo i₀ i₁ (73 / 25) (-36 / 25) (52 / 25)
  have hA : A.PosDef := posDef_embedTwo hi (by norm_num) (by norm_num)
  have hB₂ : B₂.PosDef := posDef_embedTwo hi (by norm_num) (by norm_num)
  have hB₃ : B₃.PosDef := posDef_embedTwo hi (by norm_num) (by norm_num)
  have hsq : B₂ ^ 2 = A := by
    rw [pow_two, embedTwo_mul hi (by ring)]
    congr 1 <;> norm_num
  have hcube : B₃ ^ 3 = A := by
    rw [pow_three, ← mul_assoc, embedTwo_mul hi (by ring), embedTwo_mul hi (by norm_num)]
    congr 1 <;> norm_num
  have hoff : A i₀ i₁ ≠ 0 := by
    rw [show A i₀ i₁ = ((-756 / 25 : ℝ) : 𝕜) from embedTwo_apply_fst_snd hi _ _ _]
    exact RCLike.ofReal_ne_zero.mpr (by norm_num)
  refine ⟨A, B₂, B₃, hA, ⟨i₀, i₁, hi, hoff⟩, hB₂, hB₃, hsq, hcube, ?_, ?_⟩
  · exact (hA.posSemidef.eq_nthRoot_of_pow_eq hB₂.posSemidef (by decide) hsq).symm
  · exact (hA.posSemidef.eq_nthRoot_of_pow_eq hB₃.posSemidef (by decide) hcube).symm

/-- Sharpness counterexample for dropping positive semidefiniteness in `Matrix n n 𝕜`
(`[Nonempty n]`): flipping one diagonal entry of `1` to `-1` produces a Hermitian matrix
`B ≠ 1` with `¬ B.PosSemidef` and `B ^ 2 = 1 = 1 ^ 2`. -/
theorem exists_isHermitian_sq_eq_one_not_posSemidef_of_nonempty [Nonempty n] :
    ∃ B : Matrix n n 𝕜,
      B.IsHermitian ∧ ¬ B.PosSemidef ∧ B ≠ 1 ∧
      B ^ 2 = 1 ∧ (1 : Matrix n n 𝕜) ^ 2 = 1 := by
  let i₀ : n := Classical.arbitrary n
  let B : Matrix n n 𝕜 := diagonal (fun i ↦ if i = i₀ then (-1 : 𝕜) else 1)
  have hBh : B.IsHermitian := by
    dsimp [B]
    refine isHermitian_diagonal_iff.mpr fun i ↦ ?_
    split_ifs
    · simp [IsSelfAdjoint]
    · simp [IsSelfAdjoint]
  have hBnot : ¬ B.PosSemidef := by
    intro hpos
    have hdiag : (0 : 𝕜) ≤ B i₀ i₀ := hpos.diag_nonneg (i := i₀)
    dsimp [B] at hdiag
    rw [Matrix.diagonal_apply_eq] at hdiag
    simp only [↓reduceIte] at hdiag
    have hneg : (0 : 𝕜) ≤ ((-1 : ℝ) : 𝕜) := by simpa using hdiag
    rw [RCLike.ofReal_nonneg] at hneg
    linarith
  have hBne : B ≠ 1 := by
    intro h
    have hii : B i₀ i₀ = (1 : Matrix n n 𝕜) i₀ i₀ := congrArg (fun M ↦ M i₀ i₀) h
    dsimp [B] at hii
    simp only [diagonal_apply_eq, ↓reduceIte, one_apply_eq] at hii
    have hreal : ((-1 : ℝ) : 𝕜) = ((1 : ℝ) : 𝕜) := by simpa using hii
    have hinj := RCLike.ofReal_inj.mp hreal
    linarith
  have hBsq : B ^ 2 = 1 := by
    rw [pow_two, diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    ext i
    split_ifs <;> norm_num
  exact ⟨B, hBh, hBnot, hBne, hBsq, one_pow 2⟩

/-- Sharpness counterexample at `m = 0` in `Matrix n n 𝕜` (`[Nonempty n]`): no matrix has `0`-th
power equal to `0`, so `(hA.nthRoot m) ^ m = A` fails at `m = 0`. -/
theorem not_exists_pow_zero_eq_zero [Nonempty n] :
    (¬ ∃ B : Matrix n n 𝕜, B ^ 0 = 0) ∧
      (PosSemidef.zero : (0 : Matrix n n 𝕜).PosSemidef).nthRoot 0 ^ 0 ≠
        (0 : Matrix n n 𝕜) := by
  let i₀ : n := Classical.arbitrary n
  have h01 : (1 : Matrix n n 𝕜) ≠ 0 := by
    intro h
    have hii : (1 : Matrix n n 𝕜) i₀ i₀ = 0 := congrArg (fun M ↦ M i₀ i₀) h
    simp at hii
  refine ⟨?_, ?_⟩
  · rintro ⟨B, hB⟩
    rw [pow_zero] at hB
    exact h01 hB
  · rw [PosSemidef.nthRoot_zero, pow_zero]
    exact h01

/-- Sharpness counterexample at `m = 0` in `Matrix n n 𝕜` (`[Nonempty n]`): uniqueness of positive
definite `0`-th roots fails because both `1` and `(2 : ℝ) • 1` are positive definite with
`B ^ 0 = 1`. -/
theorem exists_posDef_pow_zero_eq_one_ne_of_nonempty [Nonempty n] :
    ∃ B₁ B₂ : Matrix n n 𝕜,
      B₁.PosDef ∧ B₂.PosDef ∧ B₁ ≠ B₂ ∧ B₁ ^ 0 = 1 ∧ B₂ ^ 0 = 1 := by
  let i₀ : n := Classical.arbitrary n
  refine ⟨1, (2 : ℝ) • 1, PosDef.one, PosDef.one.smul (by norm_num), ?_, pow_zero 1,
    pow_zero _⟩
  intro h
  have hii : (1 : Matrix n n 𝕜) i₀ i₀ = ((2 : ℝ) • (1 : Matrix n n 𝕜)) i₀ i₀ :=
    congrArg (fun M ↦ M i₀ i₀) h
  simp only [Matrix.smul_apply, one_apply_eq, RCLike.real_smul_eq_coe_mul, mul_one] at hii
  have hreal : ((1 : ℝ) : 𝕜) = ((2 : ℝ) : 𝕜) := by simpa using hii
  have hinj := RCLike.ofReal_inj.mp hreal
  linarith

end GeneralWitnesses

/-- Explicit non-diagonal $2 \times 2$ real symmetric positive definite matrix witness with its
explicit positive definite square root and cube root. -/
theorem exists_posDef_finTwo_nthRoot_witness :
    ∃ (A B₂ B₃ : Matrix (Fin 2) (Fin 2) ℝ) (hA : A.PosDef),
      A 0 1 ≠ 0 ∧ B₂.PosDef ∧ B₃.PosDef ∧
      B₂ ^ 2 = A ∧ B₃ ^ 3 = A ∧
      hA.posSemidef.nthRoot 2 = B₂ ∧ hA.posSemidef.nthRoot 3 = B₃ := by
  have hi : (0 : Fin 2) ≠ 1 := by decide
  let A : Matrix (Fin 2) (Fin 2) ℝ :=
    embedTwo (0 : Fin 2) 1 (1033 / 25) (-756 / 25) (592 / 25)
  let B₂ : Matrix (Fin 2) (Fin 2) ℝ :=
    embedTwo (0 : Fin 2) 1 (137 / 25) (-84 / 25) (88 / 25)
  let B₃ : Matrix (Fin 2) (Fin 2) ℝ :=
    embedTwo (0 : Fin 2) 1 (73 / 25) (-36 / 25) (52 / 25)
  have hA : A.PosDef := posDef_embedTwo hi (by norm_num) (by norm_num)
  have hB₂ : B₂.PosDef := posDef_embedTwo hi (by norm_num) (by norm_num)
  have hB₃ : B₃.PosDef := posDef_embedTwo hi (by norm_num) (by norm_num)
  have hsq : B₂ ^ 2 = A := by
    rw [pow_two, embedTwo_mul hi (by ring)]
    congr 1 <;> norm_num
  have hcube : B₃ ^ 3 = A := by
    rw [pow_three, ← mul_assoc, embedTwo_mul hi (by ring), embedTwo_mul hi (by norm_num)]
    congr 1 <;> norm_num
  have hoff : A 0 1 ≠ 0 := by
    rw [show A 0 1 = (-756 / 25 : ℝ) from embedTwo_apply_fst_snd hi _ _ _]
    norm_num
  refine ⟨A, B₂, B₃, hA, hoff, hB₂, hB₃, hsq, hcube, ?_, ?_⟩
  · exact (hA.posSemidef.eq_nthRoot_of_pow_eq hB₂.posSemidef (by decide) hsq).symm
  · exact (hA.posSemidef.eq_nthRoot_of_pow_eq hB₃.posSemidef (by decide) hcube).symm

/-- Sharpness counterexample for dropping positive semidefiniteness in `Matrix (Fin 2) (Fin 2) ℝ`:
there exists a real Hermitian (symmetric) matrix `B ≠ 1` with `¬ B.PosSemidef` and
`B ^ 2 = 1 = 1 ^ 2`. -/
theorem exists_isHermitian_sq_eq_one_not_posSemidef :
    ∃ B : Matrix (Fin 2) (Fin 2) ℝ,
      B.IsHermitian ∧ ¬ B.PosSemidef ∧ B ≠ 1 ∧
      B ^ 2 = 1 ∧ (1 : Matrix (Fin 2) (Fin 2) ℝ) ^ 2 = 1 :=
  exists_isHermitian_sq_eq_one_not_posSemidef_of_nonempty

/-- Sharpness counterexample at `m = 0` in `Matrix (Fin 2) (Fin 2) ℝ`: no $2 \times 2$ matrix has
$0$-th power equal to `0`, so `(hA.nthRoot m) ^ m = A` fails at `m = 0`. -/
theorem not_exists_pow_zero_eq_zero_finTwo :
    (¬ ∃ B : Matrix (Fin 2) (Fin 2) ℝ, B ^ 0 = 0) ∧
      (PosSemidef.zero : (0 : Matrix (Fin 2) (Fin 2) ℝ).PosSemidef).nthRoot 0 ^ 0 ≠
        (0 : Matrix (Fin 2) (Fin 2) ℝ) :=
  not_exists_pow_zero_eq_zero

/-- Sharpness counterexample at `m = 0` in `Matrix (Fin 2) (Fin 2) ℝ`: uniqueness of positive
definite `0`-th roots fails because both `1` and `(2 : ℝ) • 1` are positive definite with
`B ^ 0 = 1`. -/
theorem exists_posDef_pow_zero_eq_one_ne :
    ∃ B₁ B₂ : Matrix (Fin 2) (Fin 2) ℝ,
      B₁.PosDef ∧ B₂.PosDef ∧ B₁ ≠ B₂ ∧ B₁ ^ 0 = 1 ∧ B₂ ^ 0 = 1 :=
  exists_posDef_pow_zero_eq_one_ne_of_nonempty

end Witnesses

end Matrix

module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.LinearAlgebra.Lagrange

import Mathlib.Analysis.Calculus.ContDiff.Polynomial
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import TauCeti.Analysis.Calculus.Deriv.Polynomial

/-!
# Univariate Osculatory Hermite Interpolation and Cauchy--Rolle Error

This module develops univariate osculatory Hermite polynomial interpolation of degree at most
`2 * n + 1` at `n + 1` pairwise distinct nodes, nodal square identities, the Cauchy--Rolle
pointwise interpolation remainder theorem on open convex sets and globally smooth functions, the
sharp `M₄ / 384 * (b - a) ^ 4` two-node cubic error estimate, and the `4 × 4` cubic Hermite
Vandermonde system.

## Main declarations

* `Lagrange.hermiteBasisVal`, `Lagrange.hermiteBasisDeriv`, `Lagrange.hermiteInterpolant`:
  value and derivative Hermite basis polynomials and the `2 * n + 1` Hermite interpolant over
  any field `K`, with `eval_hermiteInterpolant_at_node`,
  `eval_derivative_hermiteInterpolant_at_node`, and `natDegree_hermiteInterpolant_le`.
* `Lagrange.nodal_sq_dvd_of_eval_eq_zero`, `Lagrange.eq_hermiteInterpolant_of_natDegree_le`,
  `Lagrange.existsUnique_hermiteInterpolant`: characteristic-free double-root divisibility and
  existence-uniqueness of osculatory Hermite interpolation over arbitrary fields.
* `Lagrange.derivative_nodal_sq`, `Lagrange.eval_nodal_sq_at_node`,
  `Lagrange.eval_derivative_nodal_sq_at_node`, `Lagrange.eval_add_mul_nodal_sq_at_node`,
  `Lagrange.hasDerivAt_add_mul_nodal_sq_at_node`, `Lagrange.deriv_add_mul_nodal_sq_at_node`:
  nodal square identities preserving value and first derivative at all nodes.
* `Lagrange.exists_iteratedDeriv_eq_zero_of_strictMono_eq_zero_on`: iterated Rolle theorem on
  open convex subsets of `ℝ`.
* `Lagrange.exists_hermite_interp_error_eq`, `Lagrange.exists_hermite_interp_error_eq_Icc`,
  `Lagrange.exists_hermite_interp_error_eq_of_contDiff`,
  `Lagrange.abs_sub_hermiteInterpolant_two_le`,
  `Lagrange.abs_sub_hermiteInterpolant_two_le_of_contDiff`: Cauchy--Rolle pointwise Hermite
  remainder formula and the sharp `1 / 384` two-node cubic error bound.
* `Lagrange.hermiteCubicMatrix`, `Lagrange.det_hermiteCubicMatrix`,
  `Lagrange.hermiteCubicMatrix_mulVec_coeff`, `Lagrange.hermiteCubicMatrix_mulVec_eq_iff`:
  the `4 × 4` cubic Hermite linear system, determinant `-(x₁ - x₀) ^ 4`, and coefficient
  bijection, together with exact cubic reproduction and quartic `1 / 16 = 24 / 384` sharpness
  witnesses.

## References

* J. S. C. Prentice, *Determining the Rolle function in Hermite interpolatory approximation by
  solving an appropriate differential equation*, arXiv:2303.04882 (2023) (source licensed under
  CC BY 4.0).
-/

@[expose] public section

open Polynomial
open scoped Matrix Polynomial

namespace Lagrange

/-! ### 1. Univariate Osculatory Hermite Basis and Interpolant -/

section Basis

variable {K : Type*} [Field K]

/-- The Hermite value basis polynomial `h_{i,0}` at node `x i`, satisfying `h_{i,0}(x k) = δ_{i,k}`
and `h'_{i,0}(x k) = 0` when `x` is injective. -/
noncomputable def hermiteBasisVal {n : ℕ} (x : Fin (n + 1) → K) (i : Fin (n + 1)) : K[X] :=
  (1 - C (2 * (Lagrange.basis Finset.univ x i).derivative.eval (x i)) * (X - C (x i))) *
    Lagrange.basis Finset.univ x i ^ 2

/-- Definitional unfolding of `Lagrange.hermiteBasisVal`. -/
theorem hermiteBasisVal_def {n : ℕ} (x : Fin (n + 1) → K) (i : Fin (n + 1)) :
    hermiteBasisVal x i =
      (1 - C (2 * (Lagrange.basis Finset.univ x i).derivative.eval (x i)) * (X - C (x i))) *
        Lagrange.basis Finset.univ x i ^ 2 := rfl

/-- The Hermite derivative basis polynomial `h_{i,1}` at node `x i`, satisfying `h_{i,1}(x k) = 0`
and `h'_{i,1}(x k) = δ_{i,k}` when `x` is injective. -/
noncomputable def hermiteBasisDeriv {n : ℕ} (x : Fin (n + 1) → K) (i : Fin (n + 1)) : K[X] :=
  (X - C (x i)) * Lagrange.basis Finset.univ x i ^ 2

/-- Definitional unfolding of `Lagrange.hermiteBasisDeriv`. -/
theorem hermiteBasisDeriv_def {n : ℕ} (x : Fin (n + 1) → K) (i : Fin (n + 1)) :
    hermiteBasisDeriv x i = (X - C (x i)) * Lagrange.basis Finset.univ x i ^ 2 := rfl

/-- The univariate osculatory Hermite interpolant of degree at most `2 * n + 1` matching values `f`
and first derivatives `f'` at the nodes `x : Fin (n + 1) → K`. -/
noncomputable def hermiteInterpolant {n : ℕ} (x : Fin (n + 1) → K) (f f' : Fin (n + 1) → K) :
    K[X] :=
  ∑ i : Fin (n + 1), (C (f i) * hermiteBasisVal x i + C (f' i) * hermiteBasisDeriv x i)

/-- Definitional unfolding of `Lagrange.hermiteInterpolant`. -/
theorem hermiteInterpolant_def {n : ℕ} (x : Fin (n + 1) → K) (f f' : Fin (n + 1) → K) :
    hermiteInterpolant x f f' =
      ∑ i : Fin (n + 1), (C (f i) * hermiteBasisVal x i + C (f' i) * hermiteBasisDeriv x i) :=
  rfl

private lemma natDegree_basis_le {n : ℕ} (x : Fin (n + 1) → K) (i : Fin (n + 1)) :
    (Lagrange.basis Finset.univ x i).natDegree ≤ n := by
  rw [Lagrange.basis]
  refine (Polynomial.natDegree_prod_le _ _).trans ?_
  have hterm : ∀ j ∈ Finset.univ.erase i,
      (Lagrange.basisDivisor (x i) (x j)).natDegree ≤ 1 := fun j _ ↦ by
    by_cases hij : x i = x j
    · rw [hij, Lagrange.basisDivisor_self, Polynomial.natDegree_zero]
      exact zero_le_one
    · exact (Lagrange.natDegree_basisDivisor_of_ne hij).le
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_erase_of_mem (Finset.mem_univ i),
    Finset.card_univ, Fintype.card_fin, Nat.add_sub_cancel]

/-- Degree upper bound `(hermiteBasisVal x i).natDegree ≤ 2 * n + 1`. -/
theorem natDegree_hermiteBasisVal_le {n : ℕ} (x : Fin (n + 1) → K) (i : Fin (n + 1)) :
    (hermiteBasisVal x i).natDegree ≤ 2 * n + 1 := by
  rw [hermiteBasisVal_def]
  have h1 : (1 - C (2 * (Lagrange.basis Finset.univ x i).derivative.eval (x i)) *
      (X - C (x i))).natDegree ≤ 1 := by
    refine (Polynomial.natDegree_sub_le _ _).trans (max_le (by simp) ?_)
    exact (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
  have h2 : (Lagrange.basis Finset.univ x i ^ 2).natDegree ≤ 2 * n := by
    exact (Polynomial.natDegree_pow_le).trans (by linarith [natDegree_basis_le x i])
  exact (Polynomial.natDegree_mul_le).trans (by omega)

/-- Degree upper bound `(hermiteBasisDeriv x i).natDegree ≤ 2 * n + 1`. -/
theorem natDegree_hermiteBasisDeriv_le {n : ℕ} (x : Fin (n + 1) → K) (i : Fin (n + 1)) :
    (hermiteBasisDeriv x i).natDegree ≤ 2 * n + 1 := by
  rw [hermiteBasisDeriv_def]
  have h1 : (X - C (x i)).natDegree ≤ 1 := by simp
  have h2 : (Lagrange.basis Finset.univ x i ^ 2).natDegree ≤ 2 * n :=
    (Polynomial.natDegree_pow_le).trans (by linarith [natDegree_basis_le x i])
  exact (Polynomial.natDegree_mul_le).trans (by omega)

/-- Degree upper bound `(hermiteInterpolant x f f').natDegree ≤ 2 * n + 1`. -/
theorem natDegree_hermiteInterpolant_le {n : ℕ} (x : Fin (n + 1) → K)
    (f f' : Fin (n + 1) → K) :
    (hermiteInterpolant x f f').natDegree ≤ 2 * n + 1 := by
  rw [hermiteInterpolant_def]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun i _ ↦ ?_
  refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
  · exact (Polynomial.natDegree_C_mul_le _ _).trans (natDegree_hermiteBasisVal_le x i)
  · exact (Polynomial.natDegree_C_mul_le _ _).trans (natDegree_hermiteBasisDeriv_le x i)

@[simp]
theorem eval_hermiteBasisVal_self {n : ℕ} {x : Fin (n + 1) → K} (hinj : Function.Injective x)
    (i : Fin (n + 1)) : (hermiteBasisVal x i).eval (x i) = 1 := by
  simp [hermiteBasisVal_def, Lagrange.eval_basis_self hinj.injOn (Finset.mem_univ i)]

@[simp]
theorem eval_hermiteBasisVal_of_ne {n : ℕ} (x : Fin (n + 1) → K) {i k : Fin (n + 1)}
    (hik : i ≠ k) : (hermiteBasisVal x i).eval (x k) = 0 := by
  simp [hermiteBasisVal_def, Lagrange.eval_basis_of_ne hik (Finset.mem_univ k)]

@[simp]
theorem eval_hermiteBasisDeriv_at_node {n : ℕ} (x : Fin (n + 1) → K) (i k : Fin (n + 1)) :
    (hermiteBasisDeriv x i).eval (x k) = 0 := by
  by_cases hik : i = k
  · subst hik; simp [hermiteBasisDeriv_def]
  · simp [hermiteBasisDeriv_def, Lagrange.eval_basis_of_ne hik (Finset.mem_univ k)]

private lemma derivative_hermiteBasisVal {n : ℕ} (x : Fin (n + 1) → K) (i : Fin (n + 1)) :
    (hermiteBasisVal x i).derivative =
      -C (2 * (Lagrange.basis Finset.univ x i).derivative.eval (x i)) *
          Lagrange.basis Finset.univ x i ^ 2 +
        (1 - C (2 * (Lagrange.basis Finset.univ x i).derivative.eval (x i)) * (X - C (x i))) *
          (2 * Lagrange.basis Finset.univ x i * (Lagrange.basis Finset.univ x i).derivative) := by
  rw [hermiteBasisVal_def, Polynomial.derivative_mul, Polynomial.derivative_sub,
    Polynomial.derivative_one, zero_sub, Polynomial.derivative_C_mul, Polynomial.derivative_sub,
    Polynomial.derivative_X, Polynomial.derivative_C, sub_zero, mul_one,
    Polynomial.derivative_pow]
  simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, map_ofNat, mul_assoc]

private lemma derivative_hermiteBasisDeriv {n : ℕ} (x : Fin (n + 1) → K) (i : Fin (n + 1)) :
    (hermiteBasisDeriv x i).derivative =
      Lagrange.basis Finset.univ x i ^ 2 +
        (X - C (x i)) *
          (2 * Lagrange.basis Finset.univ x i * (Lagrange.basis Finset.univ x i).derivative) := by
  rw [hermiteBasisDeriv_def, Polynomial.derivative_mul, Polynomial.derivative_sub,
    Polynomial.derivative_X, Polynomial.derivative_C, sub_zero, one_mul,
    Polynomial.derivative_pow]
  simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, map_ofNat, mul_assoc]

@[simp]
theorem eval_derivative_hermiteBasisVal_at_node {n : ℕ} {x : Fin (n + 1) → K}
    (hinj : Function.Injective x) (i k : Fin (n + 1)) :
    (hermiteBasisVal x i).derivative.eval (x k) = 0 := by
  rw [derivative_hermiteBasisVal]
  by_cases hik : i = k
  · subst hik
    simp [Lagrange.eval_basis_self hinj.injOn (Finset.mem_univ i)]
  · simp [Lagrange.eval_basis_of_ne hik (Finset.mem_univ k)]

@[simp]
theorem eval_derivative_hermiteBasisDeriv_self {n : ℕ} {x : Fin (n + 1) → K}
    (hinj : Function.Injective x) (i : Fin (n + 1)) :
    (hermiteBasisDeriv x i).derivative.eval (x i) = 1 := by
  rw [derivative_hermiteBasisDeriv]
  simp [Lagrange.eval_basis_self hinj.injOn (Finset.mem_univ i)]

@[simp]
theorem eval_derivative_hermiteBasisDeriv_of_ne {n : ℕ} (x : Fin (n + 1) → K) {i k : Fin (n + 1)}
    (hik : i ≠ k) : (hermiteBasisDeriv x i).derivative.eval (x k) = 0 := by
  rw [derivative_hermiteBasisDeriv]
  simp [Lagrange.eval_basis_of_ne hik (Finset.mem_univ k)]

@[simp, grind =]
theorem hermiteInterpolant_zero {n : ℕ} (x : Fin (n + 1) → K) :
    hermiteInterpolant x 0 0 = 0 := by
  simp [hermiteInterpolant_def]

/-- Additivity of `Lagrange.hermiteInterpolant` in `(f, f')`. -/
theorem hermiteInterpolant_add {n : ℕ} (x : Fin (n + 1) → K) (f₁ f₂ f'₁ f'₂ : Fin (n + 1) → K) :
    hermiteInterpolant x (f₁ + f₂) (f'₁ + f'₂) =
      hermiteInterpolant x f₁ f'₁ + hermiteInterpolant x f₂ f'₂ := by
  simp only [hermiteInterpolant_def, Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]
  abel

/-- Scalar homogeneity of `Lagrange.hermiteInterpolant` in `(f, f')`. -/
theorem hermiteInterpolant_smul {n : ℕ} (x : Fin (n + 1) → K) (c : K) (f f' : Fin (n + 1) → K) :
    hermiteInterpolant x (c • f) (c • f') = C c * hermiteInterpolant x f f' := by
  simp only [hermiteInterpolant_def, Pi.smul_apply, smul_eq_mul, map_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- For injective nodes `x`, `Lagrange.hermiteInterpolant x f f'` evaluates to `f k` at `x k`. -/
@[simp]
theorem eval_hermiteInterpolant_at_node {n : ℕ} {x : Fin (n + 1) → K}
    (hinj : Function.Injective x) (f f' : Fin (n + 1) → K) (k : Fin (n + 1)) :
    (hermiteInterpolant x f f').eval (x k) = f k := by
  rw [hermiteInterpolant_def, Polynomial.eval_finsetSum,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
  have hself : (C (f k) * hermiteBasisVal x k + C (f' k) * hermiteBasisDeriv x k).eval (x k) =
      f k := by
    simp [hinj]
  have hother : ∑ i ∈ Finset.univ.erase k,
      (C (f i) * hermiteBasisVal x i + C (f' i) * hermiteBasisDeriv x i).eval (x k) = 0 :=
    Finset.sum_eq_zero fun i hi ↦ by
      simp [eval_hermiteBasisVal_of_ne x (Finset.mem_erase.mp hi).1]
  rw [hself, hother, add_zero]

/-- For injective nodes `x`, `(Lagrange.hermiteInterpolant x f f').derivative` evaluates to `f' k`
at `x k`. -/
@[simp]
theorem eval_derivative_hermiteInterpolant_at_node {n : ℕ} {x : Fin (n + 1) → K}
    (hinj : Function.Injective x) (f f' : Fin (n + 1) → K) (k : Fin (n + 1)) :
    (hermiteInterpolant x f f').derivative.eval (x k) = f' k := by
  rw [hermiteInterpolant_def, Polynomial.derivative_sum, Polynomial.eval_finsetSum,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
  have hself : ((C (f k) * hermiteBasisVal x k + C (f' k) * hermiteBasisDeriv x k).derivative).eval
      (x k) = f' k := by
    simp [Polynomial.derivative_add, hinj]
  have hother : ∑ i ∈ Finset.univ.erase k,
      ((C (f i) * hermiteBasisVal x i + C (f' i) * hermiteBasisDeriv x i).derivative).eval
        (x k) = 0 :=
    Finset.sum_eq_zero fun i hi ↦ by
      simp [Polynomial.derivative_add, hinj,
        eval_derivative_hermiteBasisDeriv_of_ne x (Finset.mem_erase.mp hi).1]
  rw [hself, hother, add_zero]

end Basis

section Uniqueness

/-- Over any commutative ring, if `q(a) = 0` and `q'(a) = 0`, then `(X - C a) ^ 2 ∣ q`. -/
theorem pow_two_dvd_of_eval_eq_zero {R : Type*} [CommRing R] {q : R[X]} {a : R}
    (hq0 : q.eval a = 0) (hq1 : q.derivative.eval a = 0) :
    (X - C a) ^ 2 ∣ q := by
  obtain ⟨r, rfl⟩ := Polynomial.dvd_iff_isRoot.mpr hq0
  have hr0 : r.eval a = 0 := by
    have hd := congrArg (Polynomial.eval a) (Polynomial.derivative_mul (f := X - C a) (g := r))
    simp only [Polynomial.derivative_sub, Polynomial.derivative_X, Polynomial.derivative_C,
      sub_zero, one_mul, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_C, sub_self, zero_mul, add_zero] at hd
    rw [hq1] at hd
    exact hd.symm
  obtain ⟨s, rfl⟩ := Polynomial.dvd_iff_isRoot.mpr hr0
  exact ⟨s, by ring⟩

/-- Over any integral domain, if `x` is injective and `q` and `q.derivative` vanish at every
node `x k`, then `(Lagrange.nodal Finset.univ x) ^ 2 ∣ q`. -/
theorem nodal_sq_dvd_of_eval_eq_zero {R : Type*} [CommRing R] [IsDomain R] {n : ℕ}
    {x : Fin (n + 1) → R} (hinj : Function.Injective x) {q : R[X]}
    (hq0 : ∀ k, q.eval (x k) = 0) (hq1 : ∀ k, q.derivative.eval (x k) = 0) :
    Lagrange.nodal Finset.univ x ^ 2 ∣ q := by
  rw [Lagrange.nodal_eq, ← Finset.prod_pow]
  have hind : ∀ s : Finset (Fin (n + 1)),
      (∀ k ∈ s, q.eval (x k) = 0) → (∀ k ∈ s, q.derivative.eval (x k) = 0) →
        (∏ k ∈ s, (X - C (x k)) ^ 2) ∣ q := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => intro _ _; simp
    | @insert i s hi ih =>
      intro hs0 hs1
      obtain ⟨r, hr⟩ := ih (fun k hk ↦ hs0 k (Finset.mem_insert_of_mem hk))
        (fun k hk ↦ hs1 k (Finset.mem_insert_of_mem hk))
      set P : R[X] := ∏ k ∈ s, (X - C (x k)) ^ 2
      have hPi_ne : P.eval (x i) ≠ 0 := by
        rw [Polynomial.eval_prod, Finset.prod_ne_zero_iff]
        intro k hk
        simp only [Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
        exact pow_ne_zero 2 (sub_ne_zero.mpr fun hEq ↦ hi (hinj hEq ▸ hk))
      have hr0 : r.eval (x i) = 0 := by
        have hq := hs0 i (Finset.mem_insert_self i s)
        rw [hr, Polynomial.eval_mul] at hq
        exact (mul_eq_zero.mp hq).resolve_left hPi_ne
      have hr1 : r.derivative.eval (x i) = 0 := by
        have hq := hs1 i (Finset.mem_insert_self i s)
        rw [hr, Polynomial.derivative_mul, Polynomial.eval_add, Polynomial.eval_mul,
          Polynomial.eval_mul, hr0, mul_zero, zero_add] at hq
        exact (mul_eq_zero.mp hq).resolve_left hPi_ne
      obtain ⟨u, hu⟩ := pow_two_dvd_of_eval_eq_zero hr0 hr1
      refine ⟨u, ?_⟩
      rw [Finset.prod_insert hi, hr, hu]
      ring
  exact hind Finset.univ (fun k _ ↦ hq0 k) (fun k _ ↦ hq1 k)

/-- Over any integral domain, a polynomial of degree at most `2 * n + 1` whose value and first
derivative vanish at `n + 1` distinct nodes `x` must be zero. -/
theorem eq_zero_of_natDegree_le_of_eval_eq_zero {R : Type*} [CommRing R] [IsDomain R] {n : ℕ}
    {x : Fin (n + 1) → R} (hinj : Function.Injective x) {q : R[X]}
    (hdeg : q.natDegree ≤ 2 * n + 1)
    (hq0 : ∀ k, q.eval (x k) = 0) (hq1 : ∀ k, q.derivative.eval (x k) = 0) :
    q = 0 := by
  by_contra hq_ne
  obtain ⟨r, hr⟩ := nodal_sq_dvd_of_eval_eq_zero hinj hq0 hq1
  have hr_ne : r ≠ 0 := fun hr0 ↦ hq_ne (by rw [hr, hr0, mul_zero])
  have hmon : (Lagrange.nodal Finset.univ x ^ 2).Monic := (Lagrange.nodal_monic).pow 2
  have hdeg_nodal : (Lagrange.nodal Finset.univ x ^ 2).natDegree = 2 * n + 2 := by
    rw [Polynomial.natDegree_pow' (by
        rw [Lagrange.nodal_monic.leadingCoeff, one_pow]
        exact one_ne_zero),
      Lagrange.natDegree_nodal, Finset.card_univ, Fintype.card_fin]
    ring
  have hle : 2 * n + 2 ≤ q.natDegree := by
    rw [hr, hmon.natDegree_mul' hr_ne, hdeg_nodal]
    omega
  omega

/-- Uniqueness of osculatory Hermite interpolation over any field `K`: any polynomial `p` of
degree at most `2 * n + 1` matching `f` and `f'` at injective nodes `x` equals
`Lagrange.hermiteInterpolant x f f'`. -/
theorem eq_hermiteInterpolant_of_natDegree_le {K : Type*} [Field K] {n : ℕ}
    {x : Fin (n + 1) → K} (hinj : Function.Injective x) {f f' : Fin (n + 1) → K}
    {p : K[X]} (hp : p.natDegree ≤ 2 * n + 1)
    (hp0 : ∀ k, p.eval (x k) = f k) (hp1 : ∀ k, p.derivative.eval (x k) = f' k) :
    p = hermiteInterpolant x f f' := by
  rw [← sub_eq_zero]
  refine eq_zero_of_natDegree_le_of_eval_eq_zero hinj ?_ ?_ ?_
  · exact (Polynomial.natDegree_sub_le _ _).trans
      (max_le hp (natDegree_hermiteInterpolant_le x f f'))
  · intro k
    simp [hp0 k, hinj]
  · intro k
    simp [Polynomial.derivative_sub, hp1 k, hinj]

/-- Equivalence characterizing `Lagrange.hermiteInterpolant x f f'` by degree bound `≤ 2 * n + 1`
and nodal value/derivative conditions. -/
theorem eq_hermiteInterpolant_iff {K : Type*} [Field K] {n : ℕ} {x : Fin (n + 1) → K}
    (hinj : Function.Injective x) {f f' : Fin (n + 1) → K} {p : K[X]} :
    p = hermiteInterpolant x f f' ↔
      p.natDegree ≤ 2 * n + 1 ∧
        (∀ k, p.eval (x k) = f k) ∧ (∀ k, p.derivative.eval (x k) = f' k) := by
  refine ⟨?_, fun ⟨hdeg, h0, h1⟩ ↦ eq_hermiteInterpolant_of_natDegree_le hinj hdeg h0 h1⟩
  rintro rfl
  exact ⟨natDegree_hermiteInterpolant_le x f f',
    eval_hermiteInterpolant_at_node hinj f f',
    eval_derivative_hermiteInterpolant_at_node hinj f f'⟩

/-- **Existence and uniqueness of univariate osculatory Hermite interpolation**: over any field
`K`, given `n + 1` distinct nodes `x` and nodal values `f`, `f'`, there exists a unique polynomial
of degree at most `2 * n + 1` matching `f` and `f'` at every node. -/
theorem existsUnique_hermiteInterpolant {K : Type*} [Field K] {n : ℕ} {x : Fin (n + 1) → K}
    (hinj : Function.Injective x) (f f' : Fin (n + 1) → K) :
    ∃! p : K[X], p.natDegree ≤ 2 * n + 1 ∧
      (∀ k, p.eval (x k) = f k) ∧ (∀ k, p.derivative.eval (x k) = f' k) :=
  ⟨hermiteInterpolant x f f',
    ⟨natDegree_hermiteInterpolant_le x f f',
      eval_hermiteInterpolant_at_node hinj f f',
      eval_derivative_hermiteInterpolant_at_node hinj f f'⟩,
    fun p ⟨hdeg, h0, h1⟩ ↦ eq_hermiteInterpolant_of_natDegree_le hinj (p := p) hdeg h0 h1⟩

/-- Polynomial reproduction: for injective nodes `x`, `Lagrange.hermiteInterpolant` reproduces
every polynomial `p` of degree at most `2 * n + 1`. -/
theorem hermiteInterpolant_eq_self_of_natDegree_le {K : Type*} [Field K] {n : ℕ}
    {x : Fin (n + 1) → K} (hinj : Function.Injective x) {p : K[X]}
    (hp : p.natDegree ≤ 2 * n + 1) :
    hermiteInterpolant x (fun k ↦ p.eval (x k)) (fun k ↦ p.derivative.eval (x k)) = p :=
  (eq_hermiteInterpolant_of_natDegree_le hinj hp (fun _ ↦ rfl) (fun _ ↦ rfl)).symm

/-- Partition of unity for the Hermite value basis polynomials `∑ i, hermiteBasisVal x i = 1`
whenever `x` is injective. -/
theorem sum_hermiteBasisVal {K : Type*} [Field K] {n : ℕ} {x : Fin (n + 1) → K}
    (hinj : Function.Injective x) :
    ∑ i : Fin (n + 1), hermiteBasisVal x i = 1 := by
  have h1 := hermiteInterpolant_eq_self_of_natDegree_le hinj (p := (1 : K[X])) (by simp)
  simpa [hermiteInterpolant_def] using h1

end Uniqueness

/-! ### 2. Nodal Square Identities -/

section NodalSquare

/-- Derivative of the squared nodal polynomial:
`((Lagrange.nodal Finset.univ x) ^ 2).derivative =
  2 • Lagrange.nodal Finset.univ x * (Lagrange.nodal Finset.univ x).derivative`. -/
theorem derivative_nodal_sq {R : Type*} [CommRing R] {n : ℕ} (x : Fin (n + 1) → R) :
    (Lagrange.nodal Finset.univ x ^ 2).derivative =
      2 • Lagrange.nodal Finset.univ x * (Lagrange.nodal Finset.univ x).derivative := by
  rw [Polynomial.derivative_pow]
  simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, map_ofNat, nsmul_eq_mul]

/-- Vanishing of the squared nodal polynomial `(Lagrange.nodal Finset.univ x) ^ 2` at every node
`x k`. -/
theorem eval_nodal_sq_at_node {R : Type*} [CommRing R] {n : ℕ} (x : Fin (n + 1) → R)
    (k : Fin (n + 1)) :
    (Lagrange.nodal Finset.univ x ^ 2).eval (x k) = 0 := by
  simp [Polynomial.eval_pow, Lagrange.eval_nodal_at_node (Finset.mem_univ k)]

/-- Vanishing of `((Lagrange.nodal Finset.univ x) ^ 2).derivative` at every node `x k`. -/
@[simp]
theorem eval_derivative_nodal_sq_at_node {R : Type*} [CommRing R] {n : ℕ} (x : Fin (n + 1) → R)
    (k : Fin (n + 1)) :
    (Lagrange.nodal Finset.univ x ^ 2).derivative.eval (x k) = 0 := by
  rw [derivative_nodal_sq, Polynomial.eval_mul, two_smul, Polynomial.eval_add,
    Lagrange.eval_nodal_at_node (Finset.mem_univ k), add_zero, zero_mul]

/-- Adding `g t * ((Lagrange.nodal Finset.univ x).eval t) ^ 2` to a polynomial `p` preserves the
value `p.eval (x k)` at every node `x k`. -/
@[simp]
theorem eval_add_mul_nodal_sq_at_node {R : Type*} [CommRing R] {n : ℕ} (p : R[X])
    (g : R → R) (x : Fin (n + 1) → R) (k : Fin (n + 1)) :
    p.eval (x k) + g (x k) * (Lagrange.nodal Finset.univ x).eval (x k) ^ 2 = p.eval (x k) := by
  simp [Lagrange.eval_nodal_at_node (Finset.mem_univ k)]

/-- Adding `g t * ((Lagrange.nodal Finset.univ x).eval t) ^ 2` to a polynomial `p` preserves the
derivative `p.derivative.eval (x k)` at every node `x k` whenever `g` is differentiable at
`x k`. -/
theorem hasDerivAt_add_mul_nodal_sq_at_node {n : ℕ} (p : ℝ[X]) {g : ℝ → ℝ}
    {x : Fin (n + 1) → ℝ} {k : Fin (n + 1)} (hg : DifferentiableAt ℝ g (x k)) :
    HasDerivAt (fun t ↦ p.eval t + g t * (Lagrange.nodal Finset.univ x).eval t ^ 2)
      (p.derivative.eval (x k)) (x k) := by
  have hQ0 : (Lagrange.nodal Finset.univ x).eval (x k) = 0 :=
    Lagrange.eval_nodal_at_node (Finset.mem_univ k)
  have hQsq : HasDerivAt (fun t ↦ (Lagrange.nodal Finset.univ x).eval t ^ 2) 0 (x k) := by
    have h := ((Lagrange.nodal Finset.univ x).hasDerivAt (x k)).fun_pow 2
    simpa [hQ0] using h
  have hmul : HasDerivAt (fun t ↦ g t * (Lagrange.nodal Finset.univ x).eval t ^ 2) 0 (x k) := by
    have h := hg.hasDerivAt.fun_mul hQsq
    simpa [hQ0] using h
  simpa using (p.hasDerivAt (x k)).fun_add hmul

/-- Derivative preservation at nodes under perturbation by `g t * Q(t) ^ 2`. -/
theorem deriv_add_mul_nodal_sq_at_node {n : ℕ} (p : ℝ[X]) {g : ℝ → ℝ}
    {x : Fin (n + 1) → ℝ} {k : Fin (n + 1)} (hg : DifferentiableAt ℝ g (x k)) :
    deriv (fun t ↦ p.eval t + g t * (Lagrange.nodal Finset.univ x).eval t ^ 2) (x k) =
      p.derivative.eval (x k) :=
  (hasDerivAt_add_mul_nodal_sq_at_node p hg).deriv

end NodalSquare

/-! ### 3. Iterated Rolle and Cauchy--Rolle Hermite Interpolation Remainder -/

section CauchyRolle

private theorem poly_eval_contDiff (p : ℝ[X]) (m : WithTop ℕ∞) :
    ContDiff ℝ m (fun x : ℝ ↦ p.eval x) := by
  simpa [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map] using p.contDiff_aeval (𝕜 := ℝ) m

private theorem iteratedDeriv_poly_eval (k : ℕ) (p : ℝ[X]) (x : ℝ) :
    iteratedDeriv k (fun s ↦ p.eval s) x = (Polynomial.derivative^[k] p).eval x := by
  rw [Polynomial.iteratedDeriv]

private theorem iterate_derivative_nodal_sq_eval {n : ℕ} (x : Fin (n + 1) → ℝ) (c : ℝ) :
    (Polynomial.derivative^[2 * n + 2] (Lagrange.nodal Finset.univ x ^ 2)).eval c =
      ((2 * n + 2).factorial : ℝ) := by
  set Q2 : ℝ[X] := Lagrange.nodal Finset.univ x ^ 2
  have hmon : Q2.Monic := Lagrange.nodal_monic.pow 2
  have hdeg : Q2.natDegree = 2 * n + 2 := by
    rw [Polynomial.natDegree_pow' (by simp [Lagrange.nodal_monic.leadingCoeff]),
      Lagrange.natDegree_nodal, Finset.card_univ, Fintype.card_fin]
    ring
  have hconst : (Polynomial.derivative^[2 * n + 2] Q2).natDegree = 0 :=
    Nat.eq_zero_of_le_zero ((Polynomial.natDegree_iterate_derivative Q2 (2 * n + 2)).trans
      (by omega))
  rw [Polynomial.eq_C_of_natDegree_eq_zero hconst, Polynomial.eval_C,
    Polynomial.coeff_iterate_derivative, zero_add, Nat.descFactorial_self, ← hdeg,
    Polynomial.coeff_natDegree, hmon.leadingCoeff, nsmul_eq_mul, mul_one]

/-- **Iterated Rolle's theorem on an open convex subset of `ℝ`**: if `h` is `C^{m + 1}` on an open
convex set `U ⊆ ℝ` and vanishes at `m + 2` strictly increasing points `y 0 < ⋯ < y (m + 1)` in `U`,
then `iteratedDeriv (m + 1) h ξ = 0` at some point `ξ ∈ Set.Ioo (y 0) (y (Fin.last (m + 1)))`. -/
theorem exists_iteratedDeriv_eq_zero_of_strictMono_eq_zero_on {U : Set ℝ}
    (hU_open : IsOpen U) (hU_conv : Convex ℝ U) :
    ∀ {m : ℕ} {h : ℝ → ℝ}, ContDiffOn ℝ (m + 1) h U →
      ∀ {y : Fin (m + 2) → ℝ}, StrictMono y → (∀ i, y i ∈ U) → (∀ i, h (y i) = 0) →
        ∃ ξ ∈ Set.Ioo (y 0) (y (Fin.last (m + 1))), iteratedDeriv (m + 1) h ξ = 0
  | 0, h, hh, y, hy_mono, hy_mem, hy_zero => by
      have hIcc : Set.Icc (y 0) (y 1) ⊆ U := hU_conv.ordConnected.out (hy_mem 0) (hy_mem 1)
      obtain ⟨ξ, hξ_mem, hξ_deriv⟩ := exists_deriv_eq_zero (hy_mono (by decide : (0 : Fin 2) < 1))
        (hh.continuousOn.mono hIcc) ((hy_zero 0).trans (hy_zero 1).symm)
      exact ⟨ξ, hξ_mem, by simpa [iteratedDeriv_one] using hξ_deriv⟩
  | m + 1, h, hh, y, hy_mono, hy_mem, hy_zero => by
      have hrolle : ∀ i : Fin (m + 2),
          ∃ z ∈ Set.Ioo (y i.castSucc) (y i.succ), deriv h z = 0 := fun i ↦
        exists_deriv_eq_zero (hy_mono Fin.castSucc_lt_succ)
          (hh.continuousOn.mono (hU_conv.ordConnected.out (hy_mem i.castSucc) (hy_mem i.succ)))
          ((hy_zero i.castSucc).trans (hy_zero i.succ).symm)
      choose z hz_mem hz_deriv using hrolle
      have hz_mono : StrictMono z := fun i j hij ↦
        (hz_mem i).2.trans
          ((hy_mono.monotone (Fin.succ_le_castSucc_iff.mpr hij)).trans_lt (hz_mem j).1)
      have hz_Ioo : ∀ i, z i ∈ Set.Ioo (y 0) (y (Fin.last (m + 2))) := fun i ↦
        ⟨lt_of_le_of_lt (hy_mono.monotone (Fin.zero_le _)) (hz_mem i).1,
         lt_of_lt_of_le (hz_mem i).2 (hy_mono.monotone (Fin.le_last _))⟩
      have hz_U : ∀ i, z i ∈ U := fun i ↦
        hU_conv.ordConnected.out (hy_mem 0) (hy_mem (Fin.last (m + 2)))
          (Set.Ioo_subset_Icc_self (hz_Ioo i))
      have hh' : ContDiffOn ℝ (m + 1 : ℕ) (deriv h) U :=
        hh.deriv_of_isOpen hU_open (by norm_cast)
      obtain ⟨ξ, hξ_mem, hξ_zero⟩ :=
        exists_iteratedDeriv_eq_zero_of_strictMono_eq_zero_on hU_open hU_conv hh' hz_mono hz_U
          hz_deriv
      refine ⟨ξ, ⟨lt_trans (hz_Ioo 0).1 hξ_mem.1, lt_trans hξ_mem.2 (hz_Ioo (Fin.last _)).2⟩, ?_⟩
      rwa [iteratedDeriv_succ']

/-- **Cauchy--Rolle Hermite interpolation remainder (off-node form)**: for any `n : ℕ`, strictly
increasing nodes `x : Fin (n + 1) → ℝ` in an open convex set `U ⊆ ℝ`, `t ∈ U \ Set.range x`, and
`f` of class `C^{2n + 2}` on `U`, there exists `ξ ∈ Set.Ioo (min (x 0) t) (max (x (Fin.last n)) t)`
such that
`f t - H(t) = (iteratedDeriv (2 * n + 2) f ξ / (2 * n + 2)!) * ∏ k, (t - x k) ^ 2`. -/
theorem exists_hermite_interp_error_eq_of_notMem_range {n : ℕ} {x : Fin (n + 1) → ℝ}
    (hx : StrictMono x) {U : Set ℝ} (hU_open : IsOpen U) (hU_conv : Convex ℝ U)
    (hxU : ∀ k, x k ∈ U) {f : ℝ → ℝ} (hf : ContDiffOn ℝ (2 * n + 2) f U)
    {t : ℝ} (htU : t ∈ U) (ht_not : t ∉ Set.range x) :
    ∃ ξ ∈ Set.Ioo (min (x 0) t) (max (x (Fin.last n)) t),
      f t - (hermiteInterpolant x (f ∘ x) (deriv f ∘ x)).eval t =
        (iteratedDeriv (2 * n + 2) f ξ / ((2 * n + 2).factorial : ℝ)) *
          ∏ k : Fin (n + 1), (t - x k) ^ 2 := by
  set H : ℝ[X] := hermiteInterpolant x (f ∘ x) (deriv f ∘ x)
  set Q : ℝ[X] := Lagrange.nodal Finset.univ x
  have hQ_t_ne : Q.eval t ≠ 0 := by
    rw [Lagrange.eval_nodal, Finset.prod_ne_zero_iff]
    intro k _
    exact sub_ne_zero.mpr fun hEq ↦ ht_not ⟨k, hEq.symm⟩
  have hQ2_t_ne : Q.eval t ^ 2 ≠ 0 := pow_ne_zero 2 hQ_t_ne
  set K : ℝ := (f t - H.eval t) / Q.eval t ^ 2
  let Φ : ℝ → ℝ := fun s ↦ f s - H.eval s - K * Q.eval s ^ 2
  have hΦ_cd : ContDiffOn ℝ (2 * n + 2 : ℕ) Φ U :=
    (hf.sub (poly_eval_contDiff H _).contDiffOn).sub
      (contDiffOn_const.mul ((poly_eval_contDiff Q _).contDiffOn.pow 2))
  have hΦ_t : Φ t = 0 := by
    simp only [Φ, K, div_mul_cancel₀ _ hQ2_t_ne, sub_self]
  have hΦ_node : ∀ k : Fin (n + 1), Φ (x k) = 0 := fun k ↦ by
    have hHk : H.eval (x k) = f (x k) :=
      eval_hermiteInterpolant_at_node hx.injective (f ∘ x) (deriv f ∘ x) k
    have hQk : Q.eval (x k) = 0 := Lagrange.eval_nodal_at_node (Finset.mem_univ k)
    simp [Φ, hHk, hQk]
  have hdΦ_node : ∀ k : Fin (n + 1), deriv Φ (x k) = 0 := fun k ↦ by
    have hf_diff : DifferentiableAt ℝ f (x k) :=
      (hf.differentiableOn (by norm_cast) (x k) (hxU k)).differentiableAt
        (hU_open.mem_nhds (hxU k))
    have hH_diff : HasDerivAt (fun s ↦ H.eval s) (H.derivative.eval (x k)) (x k) :=
      H.hasDerivAt (x k)
    have hQ_neg : HasDerivAt (fun s ↦ H.eval s + K * Q.eval s ^ 2)
        (H.derivative.eval (x k)) (x k) :=
      hasDerivAt_add_mul_nodal_sq_at_node H (differentiableAt_const K)
    have hΦ_eq : Φ = fun s ↦ f s - (H.eval s + K * Q.eval s ^ 2) := by
      ext s; simp only [Φ]; ring
    rw [hΦ_eq]
    have hderiv_at : HasDerivAt (fun s ↦ f s - (H.eval s + K * Q.eval s ^ 2))
        (deriv f (x k) - H.derivative.eval (x k)) (x k) :=
      hf_diff.hasDerivAt.sub hQ_neg
    rw [hderiv_at.deriv, eval_derivative_hermiteInterpolant_at_node hx.injective]
    simp
  let S₀ : Finset ℝ := insert t (Finset.univ.image x)
  have hcard₀ : S₀.card = n + 2 := by
    have ht_nm : t ∉ Finset.univ.image x := by
      simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
      exact fun k hk ↦ ht_not ⟨k, hk⟩
    rw [Finset.card_insert_of_notMem ht_nm, Finset.card_image_of_injective _ hx.injective,
      Finset.card_univ, Fintype.card_fin]
  let u : Fin (n + 2) → ℝ := S₀.orderEmbOfFin hcard₀
  have hu_mono : StrictMono u := (S₀.orderEmbOfFin hcard₀).strictMono
  have hu_mem : ∀ i, u i ∈ S₀ := fun i ↦ S₀.orderEmbOfFin_mem hcard₀ i
  have hu_U : ∀ i, u i ∈ U := fun i ↦ by
    rcases Finset.mem_insert.mp (hu_mem i) with hEq | him
    · exact hEq ▸ htU
    · obtain ⟨k, -, hk⟩ := Finset.mem_image.mp him; exact hk ▸ hxU k
  have hu_zero : ∀ i, Φ (u i) = 0 := fun i ↦ by
    rcases Finset.mem_insert.mp (hu_mem i) with hEq | him
    · exact hEq.symm ▸ hΦ_t
    · obtain ⟨k, -, hk⟩ := Finset.mem_image.mp him; exact hk ▸ hΦ_node k
  have hrolle : ∀ i : Fin (n + 1),
      ∃ y ∈ Set.Ioo (u i.castSucc) (u i.succ), deriv Φ y = 0 := fun i ↦
    exists_deriv_eq_zero (hu_mono Fin.castSucc_lt_succ)
      (hΦ_cd.continuousOn.mono (hU_conv.ordConnected.out (hu_U i.castSucc) (hu_U i.succ)))
      ((hu_zero i.castSucc).trans (hu_zero i.succ).symm)
  choose y hy_mem hy_deriv using hrolle
  have hy_inj : Function.Injective y := by
    have hy_mono : StrictMono y := fun i j hij ↦
      (hy_mem i).2.trans
        ((hu_mono.monotone (Fin.succ_le_castSucc_iff.mpr hij)).trans_lt (hy_mem j).1)
    exact hy_mono.injective
  have hdisj : Disjoint (Finset.univ.image x) (Finset.univ.image y) := by
    rw [Finset.disjoint_left]
    intro r hr_x hr_y
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp hr_x
    obtain ⟨i, -, h_eq⟩ := Finset.mem_image.mp hr_y
    have hmem_range : x k ∈ Set.range u := by
      rw [Finset.range_orderEmbOfFin]
      exact Finset.mem_coe.mpr
        (Finset.mem_insert_of_mem (Finset.mem_image_of_mem x (Finset.mem_univ k)))
    obtain ⟨j, hj⟩ := hmem_range
    have hj_lt : u i.castSucc < u j ∧ u j < u i.succ := by
      rw [hj, ← h_eq]; exact hy_mem i
    have h1 := hu_mono.lt_iff_lt.mp hj_lt.1
    have h2 := hu_mono.lt_iff_lt.mp hj_lt.2
    rw [Fin.lt_def, Fin.val_castSucc] at h1
    rw [Fin.lt_def, Fin.val_succ] at h2
    omega
  let S₁ : Finset ℝ := Finset.univ.image x ∪ Finset.univ.image y
  have hcard₁ : S₁.card = 2 * n + 2 := by
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ hx.injective,
      Finset.card_image_of_injective _ hy_inj, Finset.card_univ, Fintype.card_fin]
    omega
  let z : Fin (2 * n + 2) → ℝ := S₁.orderEmbOfFin hcard₁
  have hz_mono : StrictMono z := (S₁.orderEmbOfFin hcard₁).strictMono
  have hz_mem : ∀ j, z j ∈ S₁ := fun j ↦ S₁.orderEmbOfFin_mem hcard₁ j
  have hz_U : ∀ j, z j ∈ U := fun j ↦ by
    rcases Finset.mem_union.mp (hz_mem j) with hx_im | hy_im
    · obtain ⟨k, -, hk⟩ := Finset.mem_image.mp hx_im; exact hk ▸ hxU k
    · obtain ⟨i, -, hi⟩ := Finset.mem_image.mp hy_im
      exact hi ▸ hU_conv.ordConnected.out (hu_U i.castSucc) (hu_U i.succ)
        (Set.Ioo_subset_Icc_self (hy_mem i))
  have hz_zero : ∀ j, deriv Φ (z j) = 0 := fun j ↦ by
    rcases Finset.mem_union.mp (hz_mem j) with hx_im | hy_im
    · obtain ⟨k, -, hk⟩ := Finset.mem_image.mp hx_im; exact hk ▸ hdΦ_node k
    · obtain ⟨i, -, hi⟩ := Finset.mem_image.mp hy_im; exact hi ▸ hy_deriv i
  have hu_bounds : ∀ i, u i ∈ Set.Icc (min (x 0) t) (max (x (Fin.last n)) t) := fun i ↦ by
    rcases Finset.mem_insert.mp (hu_mem i) with hEq | him
    · exact hEq ▸ ⟨min_le_right _ _, le_max_right _ _⟩
    · obtain ⟨k, -, hk⟩ := Finset.mem_image.mp him
      exact hk ▸ ⟨(min_le_left _ _).trans (hx.monotone (Fin.zero_le k)),
        (hx.monotone (Fin.le_last k)).trans (le_max_left _ _)⟩
  have hz_bounds : ∀ j, z j ∈ Set.Icc (min (x 0) t) (max (x (Fin.last n)) t) := fun j ↦ by
    rcases Finset.mem_union.mp (hz_mem j) with hx_im | hy_im
    · obtain ⟨k, -, hk⟩ := Finset.mem_image.mp hx_im
      exact hk ▸ ⟨(min_le_left _ _).trans (hx.monotone (Fin.zero_le k)),
        (hx.monotone (Fin.le_last k)).trans (le_max_left _ _)⟩
    · obtain ⟨i, -, hi⟩ := Finset.mem_image.mp hy_im
      exact hi ▸ ⟨(hu_bounds i.castSucc).1.trans (hy_mem i).1.le,
        (hy_mem i).2.le.trans (hu_bounds i.succ).2⟩
  have hdΦ_cd : ContDiffOn ℝ (2 * n + 1 : ℕ) (deriv Φ) U :=
    hΦ_cd.deriv_of_isOpen hU_open (by norm_cast)
  obtain ⟨ξ, hξ_z, hξ_deriv⟩ :=
    exists_iteratedDeriv_eq_zero_of_strictMono_eq_zero_on hU_open hU_conv hdΦ_cd hz_mono hz_U
      hz_zero
  have hξ_Ioo : ξ ∈ Set.Ioo (min (x 0) t) (max (x (Fin.last n)) t) :=
    ⟨(hz_bounds 0).1.trans_lt hξ_z.1, hξ_z.2.trans_le (hz_bounds (Fin.last (2 * n + 1))).2⟩
  have hξ_U : ξ ∈ U := by
    have hmin_U : min (x 0) t ∈ U := by
      rcases min_choice (x 0) t with h | h <;> rw [h]
      · exact hxU 0
      · exact htU
    have hmax_U : max (x (Fin.last n)) t ∈ U := by
      rcases max_choice (x (Fin.last n)) t with h | h <;> rw [h]
      · exact hxU (Fin.last n)
      · exact htU
    exact hU_conv.ordConnected.out hmin_U hmax_U (Set.Ioo_subset_Icc_self hξ_Ioo)
  have hf_at : ContDiffAt ℝ (2 * n + 2) f ξ := (hf ξ hξ_U).contDiffAt (hU_open.mem_nhds hξ_U)
  have hH_at : ContDiffAt ℝ (2 * n + 2) (fun s ↦ H.eval s) ξ :=
    (poly_eval_contDiff H _).contDiffAt
  have hQ2_at : ContDiffAt ℝ (2 * n + 2) (fun s ↦ (Q ^ 2).eval s) ξ :=
    (poly_eval_contDiff (Q ^ 2) _).contDiffAt
  have hΦ_fun : Φ = (fun s ↦ f s - H.eval s) - fun s ↦ K * (Q ^ 2).eval s := by
    ext s
    simp only [Φ, Pi.sub_apply, Polynomial.eval_pow]
  have hΦ_iter : iteratedDeriv (2 * n + 2) Φ ξ =
      iteratedDeriv (2 * n + 2) f ξ - iteratedDeriv (2 * n + 2) (fun s ↦ H.eval s) ξ -
        K * iteratedDeriv (2 * n + 2) (fun s ↦ (Q ^ 2).eval s) ξ := by
    rw [hΦ_fun, iteratedDeriv_sub (hf_at.sub hH_at) (contDiffAt_const.mul hQ2_at),
      iteratedDeriv_fun_sub hf_at hH_at, iteratedDeriv_const_mul_field]
  have hdeg_lt : H.natDegree < 2 * n + 2 :=
    Nat.lt_succ_of_le (natDegree_hermiteInterpolant_le _ _ _)
  rw [← iteratedDeriv_succ', hΦ_iter,
    iteratedDeriv_poly_eval (2 * n + 2) H ξ,
    iteratedDeriv_poly_eval (2 * n + 2) (Q ^ 2) ξ,
    Polynomial.iterate_derivative_eq_zero hdeg_lt,
    Polynomial.eval_zero, sub_zero, iterate_derivative_nodal_sq_eval x ξ, sub_eq_zero] at hξ_deriv
  have hfac_pos : (0 : ℝ) < ((2 * n + 2).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hprod : ∏ k : Fin (n + 1), (t - x k) ^ 2 = Q.eval t ^ 2 := by
    rw [Lagrange.eval_nodal, Finset.prod_pow]
  refine ⟨ξ, hξ_Ioo, ?_⟩
  rw [hprod]
  have hK : f t - H.eval t = K * Q.eval t ^ 2 := by simp [K, hQ2_t_ne]
  rw [hK, hξ_deriv]
  field_simp [hfac_pos.ne']

/-- **Cauchy--Rolle pointwise Hermite interpolation remainder on `[x 0, x (Fin.last n)]`**:
for `1 ≤ n`, strictly increasing nodes `x : Fin (n + 1) → ℝ`, an open convex set
`U ⊇ [x 0, x (Fin.last n)]`, `f` of class `C^{2n + 2}` on `U`, and
`t ∈ Set.Icc (x 0) (x (Fin.last n))`, there exists `ξ ∈ Set.Ioo (x 0) (x (Fin.last n))` such that
`f t - H(t) = (iteratedDeriv (2 * n + 2) f ξ / (2 * n + 2)!) * ∏ k, (t - x k) ^ 2`. -/
theorem exists_hermite_interp_error_eq {n : ℕ} (hn : 1 ≤ n) {x : Fin (n + 1) → ℝ}
    (hx : StrictMono x) {U : Set ℝ} (hU_open : IsOpen U) (hU_conv : Convex ℝ U)
    (hIcc : Set.Icc (x 0) (x (Fin.last n)) ⊆ U) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ (2 * n + 2) f U) {t : ℝ} (ht : t ∈ Set.Icc (x 0) (x (Fin.last n))) :
    ∃ ξ ∈ Set.Ioo (x 0) (x (Fin.last n)),
      f t - (hermiteInterpolant x (f ∘ x) (deriv f ∘ x)).eval t =
        (iteratedDeriv (2 * n + 2) f ξ / ((2 * n + 2).factorial : ℝ)) *
          ∏ k : Fin (n + 1), (t - x k) ^ 2 := by
  by_cases hmem : t ∈ Set.range x
  · obtain ⟨k, rfl⟩ := hmem
    have hlt : x 0 < x (Fin.last n) := hx (Fin.mk_lt_mk.mpr hn)
    refine ⟨(x 0 + x (Fin.last n)) / 2, ⟨by linarith, by linarith⟩, ?_⟩
    rw [eval_hermiteInterpolant_at_node hx.injective (f ∘ x) (deriv f ∘ x) k,
      Function.comp_apply, sub_self,
      Finset.prod_eq_zero (Finset.mem_univ k) (by simp), mul_zero]
  · have hxU : ∀ k, x k ∈ U := fun k ↦
      hIcc ⟨hx.monotone (Fin.zero_le k), hx.monotone (Fin.le_last k)⟩
    obtain ⟨ξ, hξ, hEq⟩ := exists_hermite_interp_error_eq_of_notMem_range hx hU_open hU_conv hxU hf
      (hIcc ht) hmem
    rw [min_eq_left ht.1, max_eq_left ht.2] at hξ
    exact ⟨ξ, hξ, hEq⟩

/-- **Cauchy--Rolle pointwise Hermite interpolation remainder for arbitrary `n : ℕ` and `t ∈ U`**:
returns `ξ ∈ Set.Icc (min (x 0) t) (max (x (Fin.last n)) t)` satisfying the Hermite remainder
identity. -/
theorem exists_hermite_interp_error_eq_Icc {n : ℕ} {x : Fin (n + 1) → ℝ} (hx : StrictMono x)
    {U : Set ℝ} (hU_open : IsOpen U) (hU_conv : Convex ℝ U) (hxU : ∀ k, x k ∈ U)
    {f : ℝ → ℝ} (hf : ContDiffOn ℝ (2 * n + 2) f U) {t : ℝ} (htU : t ∈ U) :
    ∃ ξ ∈ Set.Icc (min (x 0) t) (max (x (Fin.last n)) t),
      f t - (hermiteInterpolant x (f ∘ x) (deriv f ∘ x)).eval t =
        (iteratedDeriv (2 * n + 2) f ξ / ((2 * n + 2).factorial : ℝ)) *
          ∏ k : Fin (n + 1), (t - x k) ^ 2 := by
  by_cases hmem : t ∈ Set.range x
  · obtain ⟨k, rfl⟩ := hmem
    refine ⟨x k, ⟨(min_le_left _ _).trans (hx.monotone (Fin.zero_le k)),
      (hx.monotone (Fin.le_last k)).trans (le_max_left _ _)⟩, ?_⟩
    rw [eval_hermiteInterpolant_at_node hx.injective (f ∘ x) (deriv f ∘ x) k,
      Function.comp_apply, sub_self,
      Finset.prod_eq_zero (Finset.mem_univ k) (by simp), mul_zero]
  · obtain ⟨ξ, hξ, hEq⟩ :=
      exists_hermite_interp_error_eq_of_notMem_range hx hU_open hU_conv hxU hf htU hmem
    exact ⟨ξ, Set.Ioo_subset_Icc_self hξ, hEq⟩

/-- Global `ContDiff ℝ (2 * n + 2) f` specialization of
`Lagrange.exists_hermite_interp_error_eq`. -/
theorem exists_hermite_interp_error_eq_of_contDiff {n : ℕ} (hn : 1 ≤ n)
    {x : Fin (n + 1) → ℝ} (hx : StrictMono x) {f : ℝ → ℝ}
    (hf : ContDiff ℝ (2 * n + 2) f) {t : ℝ} (ht : t ∈ Set.Icc (x 0) (x (Fin.last n))) :
    ∃ ξ ∈ Set.Ioo (x 0) (x (Fin.last n)),
      f t - (hermiteInterpolant x (f ∘ x) (deriv f ∘ x)).eval t =
        (iteratedDeriv (2 * n + 2) f ξ / ((2 * n + 2).factorial : ℝ)) *
          ∏ k : Fin (n + 1), (t - x k) ^ 2 :=
  exists_hermite_interp_error_eq hn hx isOpen_univ convex_univ (Set.subset_univ _) hf.contDiffOn ht

/-- Global `ContDiff ℝ (2 * n + 2) f` off-node remainder formula for arbitrary `n : ℕ` and
`t ∉ Set.range x`. -/
theorem exists_hermite_interp_error_eq_of_contDiff_of_notMem_range {n : ℕ}
    {x : Fin (n + 1) → ℝ} (hx : StrictMono x) {f : ℝ → ℝ} (hf : ContDiff ℝ (2 * n + 2) f)
    {t : ℝ} (ht_not : t ∉ Set.range x) :
    ∃ ξ ∈ Set.Ioo (min (x 0) t) (max (x (Fin.last n)) t),
      f t - (hermiteInterpolant x (f ∘ x) (deriv f ∘ x)).eval t =
        (iteratedDeriv (2 * n + 2) f ξ / ((2 * n + 2).factorial : ℝ)) *
          ∏ k : Fin (n + 1), (t - x k) ^ 2 :=
  exists_hermite_interp_error_eq_of_notMem_range hx isOpen_univ convex_univ
    (fun _ ↦ Set.mem_univ _) hf.contDiffOn (Set.mem_univ t) ht_not

/-- Global `ContDiff ℝ (2 * n + 2) f` remainder formula for arbitrary `n : ℕ` and `t : ℝ`. -/
theorem exists_hermite_interp_error_eq_Icc_of_contDiff {n : ℕ} {x : Fin (n + 1) → ℝ}
    (hx : StrictMono x) {f : ℝ → ℝ} (hf : ContDiff ℝ (2 * n + 2) f) (t : ℝ) :
    ∃ ξ ∈ Set.Icc (min (x 0) t) (max (x (Fin.last n)) t),
      f t - (hermiteInterpolant x (f ∘ x) (deriv f ∘ x)).eval t =
        (iteratedDeriv (2 * n + 2) f ξ / ((2 * n + 2).factorial : ℝ)) *
          ∏ k : Fin (n + 1), (t - x k) ^ 2 :=
  exists_hermite_interp_error_eq_Icc hx isOpen_univ convex_univ
    (fun _ ↦ Set.mem_univ _) hf.contDiffOn (Set.mem_univ t)

/-- **Uniform `2`-node cubic Hermite error bound (`1 / 384`)**: for `a < b`, `f` of class `C^4`
on an open convex set `U ⊇ [a, b]` with `|iteratedDeriv 4 f ξ| ≤ M₄` on `(a, b)`, the cubic
Hermite interpolation error on `[a, b]` satisfies
`|f t - H(t)| ≤ (M₄ / 384) * (b - a) ^ 4`. -/
theorem abs_sub_hermiteInterpolant_two_le {a b M₄ : ℝ} (hab : a < b) {U : Set ℝ}
    (hU_open : IsOpen U) (hU_conv : Convex ℝ U) (hIcc : Set.Icc a b ⊆ U)
    {f : ℝ → ℝ} (hf : ContDiffOn ℝ 4 f U)
    (hM : ∀ ξ ∈ Set.Ioo a b, |iteratedDeriv 4 f ξ| ≤ M₄) {t : ℝ} (ht : t ∈ Set.Icc a b) :
    |f t - (hermiteInterpolant ![a, b] ![f a, f b] ![deriv f a, deriv f b]).eval t| ≤
      (M₄ / 384) * (b - a) ^ 4 := by
  let x : Fin 2 → ℝ := ![a, b]
  have hx : StrictMono x := fun i j hij ↦ by
    fin_cases i <;> fin_cases j
    · exact absurd hij (by decide)
    · exact hab
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
  have hIcc_x : Set.Icc (x 0) (x (Fin.last 1)) ⊆ U := by
    simpa [x] using hIcc
  have ht_x : t ∈ Set.Icc (x 0) (x (Fin.last 1)) := by simpa [x] using ht
  obtain ⟨ξ, hξ, hEq⟩ :=
    exists_hermite_interp_error_eq (n := 1) le_rfl hx hU_open hU_conv hIcc_x hf ht_x
  have hξ_ab : ξ ∈ Set.Ioo a b := by simpa [x] using hξ
  have hf_vec : f ∘ x = ![f a, f b] := by
    ext i; fin_cases i <;> rfl
  have hderiv_vec : deriv f ∘ x = ![deriv f a, deriv f b] := by
    ext i; fin_cases i <;> rfl
  have hprod : ∏ k : Fin 2, (t - x k) ^ 2 = (t - a) ^ 2 * (t - b) ^ 2 := by
    simp [x, Fin.prod_univ_two]
  rw [hf_vec, hderiv_vec, hprod] at hEq
  have hquad : (t - a) * (b - t) ≤ (b - a) ^ 2 / 4 := by
    nlinarith [sq_nonneg ((t - a) - (b - t))]
  have hquad_nonneg : 0 ≤ (t - a) * (b - t) :=
    mul_nonneg (sub_nonneg.mpr ht.1) (sub_nonneg.mpr ht.2)
  have hsq : (t - a) ^ 2 * (t - b) ^ 2 ≤ (b - a) ^ 4 / 16 := by
    have hpow := pow_le_pow_left₀ hquad_nonneg hquad 2
    calc (t - a) ^ 2 * (t - b) ^ 2
        = ((t - a) * (b - t)) ^ 2 := by ring
      _ ≤ ((b - a) ^ 2 / 4) ^ 2 := hpow
      _ = (b - a) ^ 4 / 16 := by ring
  have hbound : |iteratedDeriv 4 f ξ| ≤ M₄ := hM ξ hξ_ab
  have hM_nonneg : 0 ≤ M₄ := (abs_nonneg _).trans hbound
  have hfac : ((2 * 1 + 2).factorial : ℝ) = 24 := by norm_num [Nat.factorial]
  rw [hEq, abs_mul, abs_div, abs_of_nonneg (a := (t - a) ^ 2 * (t - b) ^ 2) (by positivity),
    hfac, abs_of_pos (by norm_num : (0 : ℝ) < 24)]
  calc |iteratedDeriv 4 f ξ| / 24 * ((t - a) ^ 2 * (t - b) ^ 2)
      ≤ M₄ / 24 * ((b - a) ^ 4 / 16) := by gcongr
    _ = (M₄ / 384) * (b - a) ^ 4 := by ring

/-- Global `ContDiff ℝ 4 f` specialization of `Lagrange.abs_sub_hermiteInterpolant_two_le`. -/
theorem abs_sub_hermiteInterpolant_two_le_of_contDiff {a b M₄ : ℝ} (hab : a < b)
    {f : ℝ → ℝ} (hf : ContDiff ℝ 4 f)
    (hM : ∀ ξ ∈ Set.Ioo a b, |iteratedDeriv 4 f ξ| ≤ M₄) {t : ℝ} (ht : t ∈ Set.Icc a b) :
    |f t - (hermiteInterpolant ![a, b] ![f a, f b] ![deriv f a, deriv f b]).eval t| ≤
      (M₄ / 384) * (b - a) ^ 4 :=
  abs_sub_hermiteInterpolant_two_le hab isOpen_univ convex_univ (Set.subset_univ _)
    hf.contDiffOn hM ht

end CauchyRolle

/-! ### 4. Two-Node Cubic Hermite Matrix System and Sharpness Witnesses -/

section CubicMatrix

/-- The `4 × 4` cubic Hermite interpolation matrix at nodes `x₀, x₁ : R`, acting on the monomial
coefficient vector `(a, b, c, d)` of `a X^3 + b X^2 + c X + d` via
`[x₀^3, x₀^2, x₀, 1]`, `[x₁^3, x₁^2, x₁, 1]`, `[3*x₀^2, 2*x₀, 1, 0]`, `[3*x₁^2, 2*x₁, 1, 0]`. -/
def hermiteCubicMatrix {R : Type*} [CommRing R] (x₀ x₁ : R) : Matrix (Fin 4) (Fin 4) R :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => x₀ ^ 3
    | 0, 1 => x₀ ^ 2
    | 0, 2 => x₀
    | 0, 3 => 1
    | 1, 0 => x₁ ^ 3
    | 1, 1 => x₁ ^ 2
    | 1, 2 => x₁
    | 1, 3 => 1
    | 2, 0 => 3 * x₀ ^ 2
    | 2, 1 => 2 * x₀
    | 2, 2 => 1
    | 2, 3 => 0
    | 3, 0 => 3 * x₁ ^ 2
    | 3, 1 => 2 * x₁
    | 3, 2 => 1
    | 3, 3 => 0

/-- Definitional matrix-entry form of `Lagrange.hermiteCubicMatrix`. -/
theorem hermiteCubicMatrix_def {R : Type*} [CommRing R] (x₀ x₁ : R) :
    hermiteCubicMatrix x₀ x₁ =
      Matrix.of fun i j ↦ match i, j with
        | 0, 0 => x₀ ^ 3
        | 0, 1 => x₀ ^ 2
        | 0, 2 => x₀
        | 0, 3 => 1
        | 1, 0 => x₁ ^ 3
        | 1, 1 => x₁ ^ 2
        | 1, 2 => x₁
        | 1, 3 => 1
        | 2, 0 => 3 * x₀ ^ 2
        | 2, 1 => 2 * x₀
        | 2, 2 => 1
        | 2, 3 => 0
        | 3, 0 => 3 * x₁ ^ 2
        | 3, 1 => 2 * x₁
        | 3, 2 => 1
        | 3, 3 => 0 := rfl

/-- Entrywise evaluation of `Lagrange.hermiteCubicMatrix`. -/
@[simp, grind =]
theorem hermiteCubicMatrix_apply {R : Type*} [CommRing R] (x₀ x₁ : R) (i j : Fin 4) :
    hermiteCubicMatrix x₀ x₁ i j =
      match i, j with
      | 0, 0 => x₀ ^ 3
      | 0, 1 => x₀ ^ 2
      | 0, 2 => x₀
      | 0, 3 => 1
      | 1, 0 => x₁ ^ 3
      | 1, 1 => x₁ ^ 2
      | 1, 2 => x₁
      | 1, 3 => 1
      | 2, 0 => 3 * x₀ ^ 2
      | 2, 1 => 2 * x₀
      | 2, 2 => 1
      | 2, 3 => 0
      | 3, 0 => 3 * x₁ ^ 2
      | 3, 1 => 2 * x₁
      | 3, 2 => 1
      | 3, 3 => 0 := rfl

/-- **Cubic Hermite Vandermonde determinant**: over any commutative ring `R`,
`(hermiteCubicMatrix x₀ x₁).det = -(x₁ - x₀) ^ 4`. -/
theorem det_hermiteCubicMatrix {R : Type*} [CommRing R] (x₀ x₁ : R) :
    (hermiteCubicMatrix x₀ x₁).det = -(x₁ - x₀) ^ 4 := by
  rw [Matrix.det_succ_column _ 3, Fin.sum_univ_four]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two,
    show ((3 : Fin 4) : ℕ) = 3 by rfl, hermiteCubicMatrix_apply,
    Matrix.det_fin_three, Matrix.submatrix_apply]
  simp only [Fin.succAbove, Fin.lt_def]
  norm_num
  ring

private lemma injective_vecTwo {α : Type*} {x₀ x₁ : α} (hx : x₀ ≠ x₁) :
    Function.Injective ![x₀, x₁] := fun i j hij ↦ by
  fin_cases i <;> fin_cases j
  · rfl
  · exact absurd hij hx
  · exact absurd hij.symm hx
  · rfl

private lemma hermiteCubicMatrix_mulVec_cubic {R : Type*} [CommRing R] (x₀ x₁ a b c d : R) :
    let p : R[X] := C a * X ^ 3 + C b * X ^ 2 + C c * X + C d
    hermiteCubicMatrix x₀ x₁ *ᵥ ![a, b, c, d] =
      ![p.eval x₀, p.eval x₁, p.derivative.eval x₀, p.derivative.eval x₁] := by
  intro p
  have hv0 : (![a, b, c, d] : Fin 4 → R) 0 = a := rfl
  have hv1 : (![a, b, c, d] : Fin 4 → R) 1 = b := rfl
  have hv2 : (![a, b, c, d] : Fin 4 → R) 2 = c := rfl
  have hv3 : (![a, b, c, d] : Fin 4 → R) 3 = d := rfl
  have hr0 : (![p.eval x₀, p.eval x₁, p.derivative.eval x₀, p.derivative.eval x₁] : Fin 4 → R) 0 =
      p.eval x₀ := rfl
  have hr1 : (![p.eval x₀, p.eval x₁, p.derivative.eval x₀, p.derivative.eval x₁] : Fin 4 → R) 1 =
      p.eval x₁ := rfl
  have hr2 : (![p.eval x₀, p.eval x₁, p.derivative.eval x₀, p.derivative.eval x₁] : Fin 4 → R) 2 =
      p.derivative.eval x₀ := rfl
  have hr3 : (![p.eval x₀, p.eval x₁, p.derivative.eval x₀, p.derivative.eval x₁] : Fin 4 → R) 3 =
      p.derivative.eval x₁ := rfl
  refine funext fun i ↦ ?_
  fin_cases i <;> dsimp only
  all_goals
    first
    | rw [show (⟨0, by decide⟩ : Fin 4) = 0 from rfl, hr0]
    | rw [show (⟨1, by decide⟩ : Fin 4) = 1 from rfl, hr1]
    | rw [show (⟨2, by decide⟩ : Fin 4) = 2 from rfl, hr2]
    | rw [show (⟨3, by decide⟩ : Fin 4) = 3 from rfl, hr3]
  all_goals
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four, Fin.isValue, hermiteCubicMatrix_apply,
      hv0, hv1, hv2, hv3, p,
      Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C,
      Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_zero,
      Polynomial.derivative_add, Polynomial.derivative_C_mul,
      Polynomial.derivative_pow, Polynomial.derivative_X, Polynomial.derivative_C,
      Nat.cast_ofNat]
    ring

private lemma eq_cubic_of_natDegree_le_three {R : Type*} [CommRing R] {p : R[X]}
    (hp : p.natDegree ≤ 3) :
    p = C (p.coeff 3) * X ^ 3 + C (p.coeff 2) * X ^ 2 + C (p.coeff 1) * X + C (p.coeff 0) := by
  conv_lhs => rw [Polynomial.as_sum_range_C_mul_X_pow p]
  have hsum : ∑ i ∈ Finset.range (p.natDegree + 1), C (p.coeff i) * X ^ i =
      ∑ i ∈ Finset.range 4, C (p.coeff i) * X ^ i := by
    refine Finset.sum_subset (Finset.range_mono (by omega)) fun i hi1 hi2 ↦ ?_
    have hlt : p.natDegree < i := by simp only [Finset.mem_range] at hi1 hi2; omega
    simp [Polynomial.coeff_eq_zero_of_natDegree_lt hlt]
  rw [hsum, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one]
  ring

/-- Over any field `K`, for distinct nodes `x₀ ≠ x₁`, the cubic coefficients
`(H.coeff 3, H.coeff 2, H.coeff 1, H.coeff 0)` of
`H = hermiteInterpolant ![x₀, x₁] ![y₀, y₁] ![dy₀, dy₁]` solve the `4 × 4` Hermite system
`hermiteCubicMatrix x₀ x₁ *ᵥ ![H.coeff 3, H.coeff 2, H.coeff 1, H.coeff 0] =
  ![y₀, y₁, dy₀, dy₁]`. -/
theorem hermiteCubicMatrix_mulVec_coeff {K : Type*} [Field K] {x₀ x₁ : K} (hx : x₀ ≠ x₁)
    (y₀ y₁ dy₀ dy₁ : K) :
    let H := hermiteInterpolant ![x₀, x₁] ![y₀, y₁] ![dy₀, dy₁]
    hermiteCubicMatrix x₀ x₁ *ᵥ ![H.coeff 3, H.coeff 2, H.coeff 1, H.coeff 0] =
      ![y₀, y₁, dy₀, dy₁] := by
  intro H
  have hinj : Function.Injective ![x₀, x₁] := injective_vecTwo hx
  have hdeg : H.natDegree ≤ 3 := by simpa using natDegree_hermiteInterpolant_le ![x₀, x₁] _ _
  have hH_eq := eq_cubic_of_natDegree_le_three hdeg
  have hmul := hermiteCubicMatrix_mulVec_cubic x₀ x₁ (H.coeff 3) (H.coeff 2) (H.coeff 1)
    (H.coeff 0)
  dsimp only at hmul
  rw [← hH_eq] at hmul
  rw [hmul]
  have hv0 : H.eval x₀ = y₀ := eval_hermiteInterpolant_at_node hinj ![y₀, y₁] ![dy₀, dy₁] 0
  have hv1 : H.eval x₁ = y₁ := eval_hermiteInterpolant_at_node hinj ![y₀, y₁] ![dy₀, dy₁] 1
  have hd0 : H.derivative.eval x₀ = dy₀ :=
    eval_derivative_hermiteInterpolant_at_node hinj ![y₀, y₁] ![dy₀, dy₁] 0
  have hd1 : H.derivative.eval x₁ = dy₁ :=
    eval_derivative_hermiteInterpolant_at_node hinj ![y₀, y₁] ![dy₀, dy₁] 1
  ext i
  fin_cases i <;> simp [hv0, hv1, hd0, hd1]

/-- Bijective correspondence between solutions `(a, b, c, d)` of the `4 × 4` cubic Hermite linear
system and the osculatory Hermite interpolant `hermiteInterpolant ![x₀, x₁] ![y₀, y₁] ![dy₀, dy₁]`
when `x₀ ≠ x₁`. -/
theorem hermiteCubicMatrix_mulVec_eq_iff {K : Type*} [Field K] {x₀ x₁ : K} (hx : x₀ ≠ x₁)
    (y₀ y₁ dy₀ dy₁ a b c d : K) :
    hermiteCubicMatrix x₀ x₁ *ᵥ ![a, b, c, d] = ![y₀, y₁, dy₀, dy₁] ↔
      C a * X ^ 3 + C b * X ^ 2 + C c * X + C d =
        hermiteInterpolant ![x₀, x₁] ![y₀, y₁] ![dy₀, dy₁] := by
  have hinj : Function.Injective ![x₀, x₁] := injective_vecTwo hx
  constructor
  · intro hsol
    set p : K[X] := C a * X ^ 3 + C b * X ^ 2 + C c * X + C d
    have hp_deg : p.natDegree ≤ 2 * 1 + 1 := by
      have h3 : (C a * X ^ 3).natDegree ≤ 3 :=
        (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
      have h2 : (C b * X ^ 2).natDegree ≤ 2 :=
        (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
      have h1 : (C c * X).natDegree ≤ 1 :=
        (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
      have h0 : (C d).natDegree ≤ 0 := by simp
      refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ (by omega))
      refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ (by omega))
      exact (Polynomial.natDegree_add_le _ _).trans (max_le h3 (by omega))
    have hmul := hermiteCubicMatrix_mulVec_cubic x₀ x₁ a b c d
    dsimp only at hmul
    rw [hsol] at hmul
    have hp0 : ∀ k : Fin 2, p.eval (![x₀, x₁] k) = ![y₀, y₁] k := fun k ↦ by
      fin_cases k
      · exact (congrFun hmul.symm 0)
      · exact (congrFun hmul.symm 1)
    have hp1 : ∀ k : Fin 2, p.derivative.eval (![x₀, x₁] k) = ![dy₀, dy₁] k := fun k ↦ by
      fin_cases k
      · exact (congrFun hmul.symm 2)
      · exact (congrFun hmul.symm 3)
    exact eq_hermiteInterpolant_of_natDegree_le hinj hp_deg hp0 hp1
  · intro hp_eq
    have hc : ![a, b, c, d] = ![
        (hermiteInterpolant ![x₀, x₁] ![y₀, y₁] ![dy₀, dy₁]).coeff 3,
        (hermiteInterpolant ![x₀, x₁] ![y₀, y₁] ![dy₀, dy₁]).coeff 2,
        (hermiteInterpolant ![x₀, x₁] ![y₀, y₁] ![dy₀, dy₁]).coeff 1,
        (hermiteInterpolant ![x₀, x₁] ![y₀, y₁] ![dy₀, dy₁]).coeff 0] := by
      rw [← hp_eq]
      ext i
      fin_cases i <;> simp
    rw [hc]
    exact hermiteCubicMatrix_mulVec_coeff hx y₀ y₁ dy₀ dy₁

/-! ### 5. Non-Vacuity and Sharpness Witnesses -/

/-- Exact cubic reproduction witness: on `[0, 1]`, the cubic Hermite interpolant of `t ↦ t ^ 3`
equals `X ^ 3` over any field `K`. -/
theorem hermiteInterpolant_cube_unit {K : Type*} [Field K] :
    hermiteInterpolant ![(0 : K), 1] ![0, 1] ![0, 3] = (X : K[X]) ^ 3 := by
  have hinj : Function.Injective ![(0 : K), 1] := injective_vecTwo zero_ne_one
  refine (eq_hermiteInterpolant_of_natDegree_le hinj (p := (X : K[X]) ^ 3) (by simp)
    (fun k ↦ by fin_cases k <;> simp) (fun k ↦ by fin_cases k <;> simp; norm_num)).symm

/-- Explicit cubic Hermite interpolant of `t ↦ t ^ 4` on `[0, 1]`: `2 * X ^ 3 - X ^ 2`. -/
theorem hermiteInterpolant_pow_four_unit {K : Type*} [Field K] :
    hermiteInterpolant ![(0 : K), 1] ![0, 1] ![0, 4] = 2 * (X : K[X]) ^ 3 - X ^ 2 := by
  have hinj : Function.Injective ![(0 : K), 1] := injective_vecTwo zero_ne_one
  have hdeg : (2 * (X : K[X]) ^ 3 - X ^ 2).natDegree ≤ 2 * 1 + 1 := by
    refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · exact (Polynomial.natDegree_C_mul_le (2 : K) (X ^ 3)).trans (by simp)
    · simp
  refine (eq_hermiteInterpolant_of_natDegree_le hinj hdeg
    (fun k ↦ by fin_cases k <;> simp; norm_num)
    (fun k ↦ by fin_cases k <;> simp; norm_num)).symm

/-- Exact pointwise remainder of cubic Hermite interpolation of `t ↦ t ^ 4` on `[0, 1]`:
`t ^ 4 - H(t) = t ^ 2 * (t - 1) ^ 2`. -/
theorem sub_hermiteInterpolant_pow_four_unit (t : ℝ) :
    t ^ 4 - (hermiteInterpolant ![(0 : ℝ), 1] ![0, 1] ![0, 4]).eval t =
      t ^ 2 * (t - 1) ^ 2 := by
  rw [hermiteInterpolant_pow_four_unit]
  simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_pow,
    Polynomial.eval_X]
  ring

/-- **Sharpness witness for the `1 / 384` cubic Hermite error bound**: at `t = 1 / 2`, the cubic
Hermite interpolant of `t ↦ t ^ 4` on `[0, 1]` has error `1 / 16 = (24 / 384) * (1 - 0) ^ 4`,
attaining `Lagrange.abs_sub_hermiteInterpolant_two_le` with equality since
`iteratedDeriv 4 (fun t ↦ t ^ 4) = 24`. -/
theorem abs_sub_hermiteInterpolant_pow_four_midpoint :
    |(1 / 2 : ℝ) ^ 4 - (hermiteInterpolant ![(0 : ℝ), 1] ![0, 1] ![0, 4]).eval (1 / 2)| =
      (24 / 384 : ℝ) * (1 - 0) ^ 4 := by
  rw [sub_hermiteInterpolant_pow_four_unit]
  norm_num

/-- Positive and degenerate determinant witnesses for `Lagrange.hermiteCubicMatrix`:
`(hermiteCubicMatrix (0 : ℝ) 1).det = -1` and `(hermiteCubicMatrix (0 : ℝ) 0).det = 0`. -/
theorem det_hermiteCubicMatrix_witness :
    (hermiteCubicMatrix (0 : ℝ) 1).det = -1 ∧ (hermiteCubicMatrix (0 : ℝ) 0).det = 0 := by
  simp [det_hermiteCubicMatrix]

end CubicMatrix

end Lagrange

end

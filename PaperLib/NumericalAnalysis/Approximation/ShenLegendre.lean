module

public import PaperLib.Analysis.SpecialFunctions.SphericalHarmonics.Legendre
public import Mathlib.LinearAlgebra.Matrix.IsDiag

import PaperLib.Analysis.Approximation.LegendreProjection
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Topology.Algebra.Polynomial

/-!
# Compact Legendre–Galerkin Bases for Homogeneous Neumann Problems

Develops Jie Shen's compact homogeneous-Neumann Legendre–Galerkin polynomial basis on `[-1, 1]` and
its affine-scaled counterpart on `[0, L]`, proves homogeneous Neumann boundary conditions, spatial
mean formulas, linear independence, and exact subspace completeness in
`{p ∈ Polynomial.degreeLE ℝ (m + 2) | p'(-1) = 0 ∧ p'(1) = 0}`, derives the exact closed-form
diagonal stiffness matrix and pentadiagonal symmetric positive-definite mass matrix, establishes the
sharp `m = 4` non-commutation and non-symmetry barrier for `M⁻¹ * S`, and constructs the explicit
block-decoupled $M$-orthonormal generalized eigenvector matrix and 2D Sylvester congruence
diagonalization.

## Main declarations

* `Approximation.shenNeumannCoeff`, `Approximation.shenNeumannPoly`,
  `Approximation.shenNeumannFun`: Shen's Neumann coupling ratio
  $c_k = \frac{k(k+1)}{(k+2)(k+3)}$, reference polynomial $\phi_k = P_k - c_k P_{k+2}$, and scaled
  basis function $\psi_{L,k}(x) = \phi_k(2x/L - 1)$ on $[0, L]$.
* `Approximation.eval_one_derivative_legendre`, `Approximation.eval_neg_one_derivative_legendre`,
  `Approximation.eval_one_derivative_shenNeumannPoly`,
  `Approximation.eval_neg_one_derivative_shenNeumannPoly`,
  `Approximation.deriv_shenNeumannFun_zero`, `Approximation.deriv_shenNeumannFun_self`,
  `Approximation.integral_shenNeumannPoly`, `Approximation.integral_shenNeumannFun`,
  `Approximation.linearIndependent_shenNeumannPoly`, `Approximation.span_shenNeumannPoly`.
* `Approximation.shenNeumannMass`, `Approximation.shenNeumannStiff`,
  `Approximation.shenNeumannStiff_apply`, `Approximation.isDiag_shenNeumannStiff`,
  `Approximation.posSemidef_shenNeumannStiff`, `Approximation.shenNeumannStiff_zero_zero`,
  `Approximation.shenNeumannStiff_succ_pos`, `Approximation.posDef_shenNeumannMass`,
  `Approximation.shenNeumannMass_zero_left`, `Approximation.shenNeumannMass_zero_right`.
* `Approximation.shenNeumannMass_mul_stiff_eq_three`,
  `Approximation.shenNeumannMass_mul_stiff_ne_stiff_mul_mass`,
  `Approximation.not_isSymm_inv_shenNeumannMass_mul_stiff`,
  `Approximation.not_exists_orthogonal_diag_inv_shenNeumannMass_mul_stiff`.
* `Approximation.shenNeumannEigenMatrix`, `Approximation.shenNeumannEigenvalues`,
  `Approximation.transpose_shenNeumannEigenMatrix_mul_mass_mul`,
  `Approximation.transpose_shenNeumannEigenMatrix_mul_stiff_mul`,
  `Approximation.inv_shenNeumannEigenMatrix_mul_inv_mass_mul_stiff_mul`,
  `Approximation.transpose_mul_mass_sandwich_eq`,
  `Approximation.transpose_mul_sylvester_sandwich_eq`.

## References

* Dianming Hou, Lili Ju, Zhonghua Qiao, *Energy-dissipative spectral renormalization exponential
  integrator method for gradient flow problems*, arXiv:2310.00824 (2023) (source licensed under
  CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory
open scoped Matrix Polynomial Real

namespace Approximation

/-! ### 1. Reference and Scaled Shen Homogeneous-Neumann Legendre Basis -/

/-- Coupling coefficient $c_k = \frac{k(k + 1)}{(k + 2)(k + 3)}$ in Jie Shen's compact
homogeneous-Neumann Legendre–Galerkin basis. -/
def shenNeumannCoeff (k : ℕ) : ℝ :=
  ((k : ℝ) * ((k : ℝ) + 1)) / (((k : ℝ) + 2) * ((k : ℝ) + 3))

/-- Definitional unfolding of `Approximation.shenNeumannCoeff`. -/
theorem shenNeumannCoeff_def (k : ℕ) :
    shenNeumannCoeff k = ((k : ℝ) * ((k : ℝ) + 1)) / (((k : ℝ) + 2) * ((k : ℝ) + 3)) := by rfl

@[simp, grind =]
theorem shenNeumannCoeff_zero : shenNeumannCoeff 0 = 0 := by simp [shenNeumannCoeff_def]

/-- Closed-form value $c_1 = 1 / 6$. -/
theorem shenNeumannCoeff_one : shenNeumannCoeff 1 = 1 / 6 := by norm_num [shenNeumannCoeff_def]

/-- Closed-form value $c_3 = 2 / 5$. -/
theorem shenNeumannCoeff_three : shenNeumannCoeff 3 = 2 / 5 := by norm_num [shenNeumannCoeff_def]

/-- Nonnegativity $0 \le c_k$ for all $k \in \mathbb{N}$. -/
theorem shenNeumannCoeff_nonneg (k : ℕ) : 0 ≤ shenNeumannCoeff k := by
  rw [shenNeumannCoeff_def]; positivity

/-- Strict upper bound $c_k < 1$ for all $k \in \mathbb{N}$. -/
theorem shenNeumannCoeff_lt_one (k : ℕ) : shenNeumannCoeff k < 1 := by
  rw [shenNeumannCoeff_def, div_lt_one (by positivity)]
  nlinarith [Nat.cast_nonneg (α := ℝ) k]

/-- Strict positivity $0 < c_k$ for every positive mode index $k > 0$. -/
theorem shenNeumannCoeff_pos {k : ℕ} (hk : 0 < k) : 0 < shenNeumannCoeff k := by
  have hk_real : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  rw [shenNeumannCoeff_def]; positivity

/-- Reference Shen homogeneous-Neumann Legendre basis polynomial
$\phi_k = P_k - c_k P_{k+2} \in \mathbb{R}[X]$ on $[-1, 1]$. -/
def shenNeumannPoly (k : ℕ) : ℝ[X] :=
  Polynomial.legendre k - Polynomial.C (shenNeumannCoeff k) * Polynomial.legendre (k + 2)

/-- Definitional unfolding of `Approximation.shenNeumannPoly`. -/
theorem shenNeumannPoly_def (k : ℕ) : shenNeumannPoly k =
    Polynomial.legendre k - Polynomial.C (shenNeumannCoeff k) * Polynomial.legendre (k + 2) := by
  rfl

/-- Pointwise evaluation of `Approximation.shenNeumannPoly`. -/
theorem eval_shenNeumannPoly (k : ℕ) (ξ : ℝ) : (shenNeumannPoly k).eval ξ =
    (Polynomial.legendre k).eval ξ - shenNeumannCoeff k * (Polynomial.legendre (k + 2)).eval ξ := by
  simp [shenNeumannPoly_def]

@[simp, grind =]
theorem shenNeumannPoly_zero : shenNeumannPoly 0 = 1 := by simp [shenNeumannPoly_def]

/-- Right-endpoint evaluation $\phi_k(1) = 1 - c_k$. -/
theorem eval_one_shenNeumannPoly (k : ℕ) :
    (shenNeumannPoly k).eval 1 = 1 - shenNeumannCoeff k := by
  rw [eval_shenNeumannPoly, Polynomial.legendre_eval_one, Polynomial.legendre_eval_one, mul_one]

/-- Left-endpoint evaluation $\phi_k(-1) = (-1)^k (1 - c_k)$. -/
theorem eval_neg_one_shenNeumannPoly (k : ℕ) :
    (shenNeumannPoly k).eval (-1) = (-1 : ℝ) ^ k * (1 - shenNeumannCoeff k) := by
  rw [eval_shenNeumannPoly, Polynomial.legendre_eval_neg_one, Polynomial.legendre_eval_neg_one,
    pow_add]; norm_num; ring

/-- Every Shen Neumann basis polynomial $\phi_k$ is nonzero. -/
@[simp]
theorem shenNeumannPoly_ne_zero (k : ℕ) : shenNeumannPoly k ≠ 0 := fun h ↦ by
  have h1 := eval_one_shenNeumannPoly k
  rw [h, Polynomial.eval_zero] at h1; linarith [shenNeumannCoeff_lt_one k]

/-- For $k > 0$, `shenNeumannPoly k` has exact degree $k + 2$. -/
theorem natDegree_shenNeumannPoly_of_pos {k : ℕ} (hk : 0 < k) :
    (shenNeumannPoly k).natDegree = k + 2 := by
  have hdeg : (Polynomial.C (shenNeumannCoeff k) * Polynomial.legendre (k + 2)).natDegree =
      k + 2 := by
    rw [Polynomial.natDegree_C_mul (shenNeumannCoeff_pos hk).ne', Polynomial.natDegree_legendre]
  rw [shenNeumannPoly_def, Polynomial.natDegree_sub_eq_right_of_natDegree_lt
    (by rw [Polynomial.natDegree_legendre, hdeg]; omega), hdeg]

/-- Unconditional natural-degree formula for `shenNeumannPoly k`: `0` at `k = 0` and `k + 2` for
`k ≥ 1`. -/
theorem natDegree_shenNeumannPoly (k : ℕ) :
    (shenNeumannPoly k).natDegree = if k = 0 then 0 else k + 2 := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · simp [hk.ne', natDegree_shenNeumannPoly_of_pos hk]

/-- Affine-scaled Shen homogeneous-Neumann Legendre basis function
$\psi_{L,k}(x) = \phi_k(2x / L - 1)$ on $[0, L]$. -/
def shenNeumannFun (L : ℝ) (k : ℕ) (x : ℝ) : ℝ :=
  (shenNeumannPoly k).eval (2 * x / L - 1)

/-- Definitional unfolding of `Approximation.shenNeumannFun`. -/
theorem shenNeumannFun_def (L : ℝ) (k : ℕ) :
    shenNeumannFun L k = fun x ↦ (shenNeumannPoly k).eval (2 * x / L - 1) := by rfl

@[simp, grind =]
theorem shenNeumannFun_apply (L : ℝ) (k : ℕ) (x : ℝ) :
    shenNeumannFun L k x = (shenNeumannPoly k).eval (2 * x / L - 1) := by rfl

/-- Mode `0` of the scaled Shen Neumann basis is identically `1`. -/
@[grind =]
theorem shenNeumannFun_zero (L x : ℝ) : shenNeumannFun L 0 x = 1 := by simp

/-! ### 2. Endpoint Derivatives, Homogeneous Neumann BCs, Mean, and Subspace Completeness -/

/-- Classical right-endpoint derivative evaluation $P_m'(1) = \frac{m(m + 1)}{2}$ deduced from the
Legendre Sturm–Liouville differential equation. -/
theorem eval_one_derivative_legendre (m : ℕ) :
    (Polynomial.derivative (Polynomial.legendre m)).eval 1 = (m : ℝ) * ((m : ℝ) + 1) / 2 := by
  have hode := congr_arg (Polynomial.eval (1 : ℝ)) (Polynomial.legendre_ode m)
  simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_one, Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_zero,
    Polynomial.legendre_eval_one] at hode
  linarith

/-- Classical left-endpoint derivative evaluation
$P_m'(-1) = (-1)^{m + 1} \frac{m(m + 1)}{2}$. -/
theorem eval_neg_one_derivative_legendre (m : ℕ) :
    (Polynomial.derivative (Polynomial.legendre m)).eval (-1) =
      (-1 : ℝ) ^ (m + 1) * ((m : ℝ) * ((m : ℝ) + 1) / 2) := by
  have hneg := congr_arg (Polynomial.eval (1 : ℝ))
    (Polynomial.iterate_derivative_legendre_comp_neg m 1)
  simp only [Function.iterate_one, Polynomial.eval_comp, Polynomial.eval_neg, Polynomial.eval_X,
    Polynomial.eval_mul, Polynomial.eval_C] at hneg
  rw [hneg, eval_one_derivative_legendre]

/-- Homogeneous Neumann boundary condition at the right reference endpoint: $\phi_k'(1) = 0$. -/
@[simp, grind =]
theorem eval_one_derivative_shenNeumannPoly (k : ℕ) :
    (Polynomial.derivative (shenNeumannPoly k)).eval 1 = 0 := by
  have hden : (((k : ℝ) + 2) * ((k : ℝ) + 3)) ≠ 0 := by positivity
  rw [shenNeumannPoly_def, Polynomial.derivative_sub, Polynomial.derivative_C_mul,
    Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, eval_one_derivative_legendre,
    eval_one_derivative_legendre, shenNeumannCoeff_def]
  push_cast; field_simp [hden]; ring

/-- Homogeneous Neumann boundary condition at the left reference endpoint: $\phi_k'(-1) = 0$. -/
@[simp, grind =]
theorem eval_neg_one_derivative_shenNeumannPoly (k : ℕ) :
    (Polynomial.derivative (shenNeumannPoly k)).eval (-1) = 0 := by
  have hden : (((k : ℝ) + 2) * ((k : ℝ) + 3)) ≠ 0 := by positivity
  rw [shenNeumannPoly_def, Polynomial.derivative_sub, Polynomial.derivative_C_mul,
    Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, eval_neg_one_derivative_legendre,
    eval_neg_one_derivative_legendre, shenNeumannCoeff_def,
    show (-1 : ℝ) ^ (k + 2 + 1) = (-1 : ℝ) ^ (k + 1) * (-1 : ℝ) ^ 2 by ring]
  norm_num; field_simp [hden]; ring

/-- Pointwise `HasDerivAt` formula for the scaled Shen Neumann basis function on `ℝ`. -/
theorem hasDerivAt_shenNeumannFun (L : ℝ) (k : ℕ) (x : ℝ) :
    HasDerivAt (shenNeumannFun L k)
      ((2 / L) * (Polynomial.derivative (shenNeumannPoly k)).eval (2 * x / L - 1)) x := by
  have hlin : HasDerivAt (fun t : ℝ ↦ 2 * t / L - 1) (2 / L) x :=
    ((((hasDerivAt_id x).const_mul 2).div_const L).sub_const 1).congr_deriv (by ring)
  rw [shenNeumannFun_def]
  exact (((shenNeumannPoly k).hasDerivAt (2 * x / L - 1)).comp x hlin).congr_deriv (mul_comm _ _)

/-- Pointwise derivative of `shenNeumannFun L k` on `ℝ`. -/
theorem deriv_shenNeumannFun (L : ℝ) (k : ℕ) (x : ℝ) :
    deriv (shenNeumannFun L k) x =
      (2 / L) * (Polynomial.derivative (shenNeumannPoly k)).eval (2 * x / L - 1) :=
  (hasDerivAt_shenNeumannFun L k x).deriv

/-- Homogeneous Neumann boundary condition at `x = 0`: `deriv (shenNeumannFun L k) 0 = 0`. -/
@[simp, grind =]
theorem deriv_shenNeumannFun_zero (L : ℝ) (k : ℕ) :
    deriv (shenNeumannFun L k) 0 = 0 := by
  rw [deriv_shenNeumannFun, mul_zero, zero_div, zero_sub, eval_neg_one_derivative_shenNeumannPoly,
    mul_zero]

/-- Homogeneous Neumann boundary condition at `x = L` (`L ≠ 0`):
`deriv (shenNeumannFun L k) L = 0`. -/
theorem deriv_shenNeumannFun_self {L : ℝ} (hL : L ≠ 0) (k : ℕ) :
    deriv (shenNeumannFun L k) L = 0 := by
  rw [deriv_shenNeumannFun, mul_div_cancel_right₀ (2 : ℝ) hL,
    show (2 : ℝ) - 1 = 1 by norm_num, eval_one_derivative_shenNeumannPoly, mul_zero]

private lemma integral_scale_zero_to_L {L : ℝ} (hL : 0 < L) (g : ℝ → ℝ) :
    ∫ x in (0 : ℝ)..L, g (2 * x / L - 1) = (L / 2) * ∫ ξ in (-1 : ℝ)..1, g ξ := by
  have h2L : (0 : ℝ) < 2 / L := div_pos zero_lt_two hL
  have hsub := intervalIntegral.integral_comp_mul_sub (a := (0 : ℝ)) (b := L) g h2L.ne' 1
  simp only [mul_zero, zero_sub, div_mul_cancel₀ (2 : ℝ) hL.ne',
    show (2 : ℝ) - 1 = 1 by norm_num, inv_div, smul_eq_mul] at hsub
  rw [← hsub]; exact intervalIntegral.integral_congr fun x _ ↦ by rw [div_mul_eq_mul_div]

/-- Exact reference integral of `shenNeumannPoly k` over `[-1, 1]`: `2` when `k = 0` and `0` for
all `k ≥ 1`. -/
theorem integral_shenNeumannPoly (k : ℕ) :
    ∫ ξ in (-1 : ℝ)..1, (shenNeumannPoly k).eval ξ = if k = 0 then 2 else 0 := by
  have hfun : (fun ξ : ℝ ↦ (shenNeumannPoly k).eval ξ) =
      fun ξ ↦ (Polynomial.legendre k).eval ξ * (Polynomial.legendre 0).eval ξ -
        shenNeumannCoeff k *
          ((Polynomial.legendre (k + 2)).eval ξ * (Polynomial.legendre 0).eval ξ) := by
    ext ξ
    rw [eval_shenNeumannPoly, Polynomial.legendre_zero, Polynomial.eval_one, mul_one, mul_one]
  rw [hfun, intervalIntegral.integral_sub
      ((by fun_prop : Continuous fun ξ : ℝ ↦ _).intervalIntegrable (-1) 1)
      ((by fun_prop : Continuous fun ξ : ℝ ↦ _).intervalIntegrable (-1) 1),
    intervalIntegral.integral_const_mul, Polynomial.integral_legendre_mul_legendre,
    Polynomial.integral_legendre_mul_legendre]
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · norm_num
  · have hk2 : k + 2 ≠ 0 := by omega
    simp only [hk.ne', hk2, ↓reduceIte, mul_zero, sub_zero]

/-- Exact spatial integral of `shenNeumannFun L k` over `[0, L]` (`0 < L`): `L` when `k = 0` and
`0` for all `k ≥ 1`. -/
theorem integral_shenNeumannFun {L : ℝ} (hL : 0 < L) (k : ℕ) :
    ∫ x in (0 : ℝ)..L, shenNeumannFun L k x = if k = 0 then L else 0 := by
  simp_rw [shenNeumannFun_apply]
  rw [integral_scale_zero_to_L hL (fun ξ ↦ (shenNeumannPoly k).eval ξ), integral_shenNeumannPoly]
  split_ifs <;> [ring; simp]

private lemma natDegree_shenNeumannPoly_le (k : ℕ) : (shenNeumannPoly k).natDegree ≤ k + 2 := by
  rw [natDegree_shenNeumannPoly]; split_ifs <;> omega

/-- Any finite prefix `i : Fin m ↦ shenNeumannPoly i` is linearly independent over `ℝ`. -/
theorem linearIndependent_shenNeumannPoly (m : ℕ) :
    LinearIndependent ℝ (fun i : Fin m ↦ shenNeumannPoly i) := by
  induction m with
  | zero => exact linearIndependent_empty_type
  | succ m ih =>
    rw [Fintype.linearIndependent_iff]; intro c hc
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · intro i; fin_cases i
      have hc0 := congr_arg (fun p : ℝ[X] ↦ p.eval 0) hc
      simpa [Fin.sum_univ_one] using hc0
    · rw [Fin.sum_univ_castSucc] at hc
      have htop : c (Fin.last m) = 0 := by
        have hcoeff := congr_arg (fun p : ℝ[X] ↦ p.coeff (m + 2)) hc
        simp only [Polynomial.coeff_add, Polynomial.finsetSum_coeff,
          AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul, Polynomial.coeff_zero,
          Fin.val_last] at hcoeff
        have hsum_zero : ∑ i : Fin m, c i.castSucc *
            (shenNeumannPoly (i.castSucc : ℕ)).coeff (m + 2) = 0 :=
          Finset.sum_eq_zero fun i _ ↦ by
            have hlt : (shenNeumannPoly (i.castSucc : ℕ)).natDegree < m + 2 :=
              (natDegree_shenNeumannPoly_le (i.castSucc : ℕ)).trans_lt
                (by simp only [Fin.val_castSucc]; omega)
            rw [Polynomial.coeff_eq_zero_of_natDegree_lt hlt, mul_zero]
        have hlead_ne : (shenNeumannPoly m).coeff (m + 2) ≠ 0 := by
          rw [← natDegree_shenNeumannPoly_of_pos hm, Polynomial.coeff_natDegree]
          exact Polynomial.leadingCoeff_ne_zero.mpr (shenNeumannPoly_ne_zero m)
        rw [hsum_zero, zero_add] at hcoeff
        exact (mul_eq_zero.mp hcoeff).resolve_right hlead_ne
      rw [htop, zero_smul, add_zero] at hc
      have hprev := Fintype.linearIndependent_iff.mp ih (fun j ↦ c j.castSucc) hc
      exact fun i ↦ Fin.lastCases htop (fun j ↦ hprev j) i

private lemma mem_span_shenNeumannPoly_of_natDegree_le :
    ∀ (m : ℕ) {p : ℝ[X]}, p.natDegree ≤ m + 2 →
      (Polynomial.derivative p).eval (-1) = 0 → (Polynomial.derivative p).eval 1 = 0 →
      p ∈ Submodule.span ℝ (Set.range fun i : Fin (m + 1) ↦ shenNeumannPoly i)
  | 0, p, hp_deg, hm1, hp1 => by
    have hp_eq : p = Polynomial.C (p.coeff 0) + Polynomial.C (p.coeff 1) * Polynomial.X +
        Polynomial.C (p.coeff 2) * Polynomial.X ^ 2 := by
      ext j; rcases j with _ | _ | _ | j
      · simp
      · simp
      · simp
      · simp [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : p.natDegree < j + 3)]
    have hdp (t : ℝ) : (Polynomial.derivative p).eval t = p.coeff 1 + 2 * p.coeff 2 * t := by
      rw [hp_eq]; simp; ring
    rw [hdp (-1)] at hm1; rw [hdp 1] at hp1
    have hc1 : p.coeff 1 = 0 := by linarith
    have hc2 : p.coeff 2 = 0 := by linarith
    rw [hp_eq, hc1, hc2]; simp only [map_zero, zero_mul, add_zero]
    rw [show Polynomial.C (p.coeff 0) = p.coeff 0 • shenNeumannPoly (0 : Fin 1) by
      simp [Algebra.smul_def, Polynomial.algebraMap_eq]]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩)
  | m + 1, p, hp_deg, hm1, hp1 => by
    have hlead_ne : (shenNeumannPoly (m + 1)).coeff (m + 3) ≠ 0 := by
      rw [← natDegree_shenNeumannPoly_of_pos (Nat.succ_pos m), Polynomial.coeff_natDegree]
      exact Polynomial.leadingCoeff_ne_zero.mpr (shenNeumannPoly_ne_zero (m + 1))
    let α : ℝ := p.coeff (m + 3) / (shenNeumannPoly (m + 1)).coeff (m + 3)
    let q : ℝ[X] := p - α • shenNeumannPoly (m + 1)
    have hq_deg : q.natDegree ≤ m + 2 := Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun j hj ↦ by
      rcases eq_or_lt_of_le (Nat.succ_le_of_lt hj) with rfl | hgt
      · simp only [q, Polynomial.coeff_sub, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul, α]
        field_simp [hlead_ne]; ring
      · simp only [q, Polynomial.coeff_sub, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul]
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hp_deg.trans_lt hgt),
          Polynomial.coeff_eq_zero_of_natDegree_lt
            ((natDegree_shenNeumannPoly_le (m + 1)).trans_lt hgt), mul_zero, sub_zero]
    have hq_mem := mem_span_shenNeumannPoly_of_natDegree_le m hq_deg
      (by simp [q, Polynomial.derivative_sub, hm1]) (by simp [q, Polynomial.derivative_sub, hp1])
    have hsub : Submodule.span ℝ (Set.range fun i : Fin (m + 1) ↦ shenNeumannPoly i) ≤
        Submodule.span ℝ (Set.range fun i : Fin (m + 2) ↦ shenNeumannPoly i) :=
      Submodule.span_mono fun _ ⟨i, hi⟩ ↦ ⟨i.castSucc, hi⟩
    rw [show p = q + α • shenNeumannPoly (m + 1) by dsimp [q]; abel]
    exact Submodule.add_mem _ (hsub hq_mem)
      (Submodule.smul_mem _ α (Submodule.subset_span ⟨Fin.last (m + 1), rfl⟩))

/-- **Exact polynomial subspace completeness**: the linear span of the first `m + 1` Shen
homogeneous-Neumann basis polynomials `shenNeumannPoly 0, ..., shenNeumannPoly m` equals the space
of all polynomials of degree at most `m + 2` with vanishing derivatives at `-1` and `1`. -/
theorem span_shenNeumannPoly (m : ℕ) :
    (Submodule.span ℝ (Set.range fun i : Fin (m + 1) ↦ shenNeumannPoly i) : Set ℝ[X]) =
      {p ∈ Polynomial.degreeLE ℝ (m + 2) |
        (Polynomial.derivative p).eval (-1) = 0 ∧ (Polynomial.derivative p).eval 1 = 0} := by
  ext p; simp only [SetLike.mem_coe, Set.mem_ofPred_eq]
  constructor
  · refine Submodule.span_induction ?_ (by simp) ?_ ?_
    · rintro _ ⟨i, rfl⟩
      have hnd : (shenNeumannPoly i.val).natDegree ≤ m + 2 :=
        (natDegree_shenNeumannPoly_le i.val).trans (by omega)
      exact ⟨Polynomial.mem_degreeLE.mpr
          ((Polynomial.degree_le_of_natDegree_le hnd).trans_eq (by push_cast; rfl)),
        eval_neg_one_derivative_shenNeumannPoly i.val, eval_one_derivative_shenNeumannPoly i.val⟩
    · rintro q₁ q₂ _ _ ⟨hd₁, hm₁, hp₁⟩ ⟨hd₂, hm₂, hp₂⟩
      exact ⟨Submodule.add_mem _ hd₁ hd₂,
        by rw [Polynomial.derivative_add, Polynomial.eval_add, hm₁, hm₂, add_zero],
        by rw [Polynomial.derivative_add, Polynomial.eval_add, hp₁, hp₂, add_zero]⟩
    · rintro c q _ ⟨hd, hm, hp₁⟩
      exact ⟨Submodule.smul_mem _ c hd,
        by rw [Polynomial.derivative_smul, Polynomial.eval_smul, hm, smul_zero],
        by rw [Polynomial.derivative_smul, Polynomial.eval_smul, hp₁, smul_zero]⟩
  · rintro ⟨hp_deg, hm1, hp1⟩
    have hdeg : p.degree ≤ ((m + 2 : ℕ) : WithBot ℕ) := by
      simpa using Polynomial.mem_degreeLE.mp hp_deg
    exact mem_span_shenNeumannPoly_of_natDegree_le m (Polynomial.natDegree_le_of_degree_le hdeg)
      hm1 hp1

/-! ### 3. Exact Stiffness and Mass Matrices, SPD Structure, and `m = 4` Non-Symmetry -/

/-- Galerkin mass matrix $M_{L,m}(k, l) = \int_0^L \psi_{L,l}(x)\,\psi_{L,k}(x)\,\mathrm{d}x$ of
the scaled Shen homogeneous-Neumann basis on `[0, L]`. -/
def shenNeumannMass (L : ℝ) (m : ℕ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun (k l : Fin m) ↦ ∫ x in (0 : ℝ)..L, shenNeumannFun L l x * shenNeumannFun L k x

/-- Definitional unfolding of `Approximation.shenNeumannMass`. -/
theorem shenNeumannMass_def (L : ℝ) (m : ℕ) : shenNeumannMass L m =
    Matrix.of fun (k l : Fin m) ↦
      ∫ x in (0 : ℝ)..L, shenNeumannFun L l x * shenNeumannFun L k x := by rfl

@[simp, grind =]
theorem shenNeumannMass_apply (L : ℝ) {m : ℕ} (k l : Fin m) :
    shenNeumannMass L m k l =
      ∫ x in (0 : ℝ)..L, shenNeumannFun L l x * shenNeumannFun L k x := by rfl

/-- Galerkin stiffness matrix
$S_{L,m}(k, l) = \int_0^L \psi_{L,l}'(x)\,\psi_{L,k}'(x)\,\mathrm{d}x$ of the scaled Shen
homogeneous-Neumann basis on `[0, L]`. -/
def shenNeumannStiff (L : ℝ) (m : ℕ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun (k l : Fin m) ↦
    ∫ x in (0 : ℝ)..L, deriv (shenNeumannFun L l) x * deriv (shenNeumannFun L k) x

/-- Definitional unfolding of `Approximation.shenNeumannStiff`. -/
theorem shenNeumannStiff_def (L : ℝ) (m : ℕ) : shenNeumannStiff L m =
    Matrix.of fun (k l : Fin m) ↦
      ∫ x in (0 : ℝ)..L, deriv (shenNeumannFun L l) x * deriv (shenNeumannFun L k) x := by rfl

/-- Integral entry representation of `Approximation.shenNeumannStiff`. -/
theorem shenNeumannStiff_integral (L : ℝ) {m : ℕ} (k l : Fin m) : shenNeumannStiff L m k l =
    ∫ x in (0 : ℝ)..L, deriv (shenNeumannFun L l) x * deriv (shenNeumannFun L k) x := by rfl

private lemma degree_lt_of_natDegree_lt {p : ℝ[X]} {n : ℕ} (hp : p.natDegree < n) :
    p.degree < (n : WithBot ℕ) := by
  by_cases hp0 : p = 0 <;> [simp [hp0]; rwa [Polynomial.degree_eq_natDegree hp0, Nat.cast_lt]]

private lemma eval_sum_C_mul {n : ℕ} (c : ℕ → ℝ) (q : ℕ → ℝ[X]) (ξ : ℝ) :
    (∑ j ∈ Finset.range n, Polynomial.C (c j) * q j).eval ξ =
      ∑ j ∈ Finset.range n, c j * (q j).eval ξ := by
  simpa only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C] using
    map_sum (Polynomial.evalRingHom ξ) (fun j ↦ Polynomial.C (c j) * q j) (Finset.range n)

private lemma integral_legendre_mul_of_degree_lt {m : ℕ} {p : ℝ[X]}
    (hp : p.degree < (m : WithBot ℕ)) :
    ∫ ξ in (-1 : ℝ)..1, (Polynomial.legendre m).eval ξ * p.eval ξ = 0 := by
  obtain ⟨c, rfl⟩ := Polynomial.exists_eq_sum_legendre hp
  have hfun : (fun ξ : ℝ ↦ (Polynomial.legendre m).eval ξ *
        (∑ j ∈ Finset.range m, Polynomial.C (c j) * Polynomial.legendre j).eval ξ) =
      fun ξ ↦ ∑ j ∈ Finset.range m,
        c j * ((Polynomial.legendre m).eval ξ * (Polynomial.legendre j).eval ξ) := by
    ext ξ; rw [eval_sum_C_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hfun, intervalIntegral.integral_finsetSum fun j _ ↦
    (by fun_prop : Continuous fun ξ : ℝ ↦ _).intervalIntegrable (-1) 1]
  exact Finset.sum_eq_zero fun j hj ↦ by
    have hmj : m ≠ j := (Finset.mem_range.mp hj).ne'
    rw [intervalIntegral.integral_const_mul, Polynomial.integral_legendre_mul_legendre]
    simp [hmj]

private lemma integral_derivative_shenNeumannPoly_ibp (k l : ℕ) :
    ∫ ξ in (-1 : ℝ)..1, (Polynomial.derivative (shenNeumannPoly l)).eval ξ *
        (Polynomial.derivative (shenNeumannPoly k)).eval ξ =
      -∫ ξ in (-1 : ℝ)..1, (shenNeumannPoly l).eval ξ *
        (Polynomial.derivative (Polynomial.derivative (shenNeumannPoly k))).eval ξ := by
  let u := shenNeumannPoly l; let v := Polynomial.derivative (shenNeumannPoly k)
  have h1 : IntervalIntegrable (fun ξ ↦ (Polynomial.derivative u).eval ξ * v.eval ξ)
      volume (-1) 1 := (by fun_prop : Continuous fun ξ : ℝ ↦ _).intervalIntegrable (-1) 1
  have h2 : IntervalIntegrable (fun ξ ↦ u.eval ξ * (Polynomial.derivative v).eval ξ)
      volume (-1) 1 := (by fun_prop : Continuous fun ξ : ℝ ↦ _).intervalIntegrable (-1) 1
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (-1 : ℝ)) (b := 1)
    (f := fun ξ ↦ u.eval ξ * v.eval ξ)
    (f' := fun ξ ↦ (Polynomial.derivative u).eval ξ * v.eval ξ +
      u.eval ξ * (Polynomial.derivative v).eval ξ)
    (fun ξ _ ↦ (u.hasDerivAt ξ).mul (v.hasDerivAt ξ)) (h1.add h2)
  rw [intervalIntegral.integral_add h1 h2,
    show v.eval 1 = 0 from eval_one_derivative_shenNeumannPoly k,
    show v.eval (-1) = 0 from eval_neg_one_derivative_shenNeumannPoly k,
    mul_zero, mul_zero, sub_self] at hftc
  linarith

private lemma natDegree_second_derivative_shenNeumannPoly_le (k : ℕ) :
    (Polynomial.derivative (Polynomial.derivative (shenNeumannPoly k))).natDegree ≤ k := by
  have h1 := (Polynomial.natDegree_derivative_le (shenNeumannPoly k)).trans
    (Nat.sub_le_sub_right (natDegree_shenNeumannPoly_le k) 1)
  have h2 := (Polynomial.natDegree_derivative_le
    (Polynomial.derivative (shenNeumannPoly k))).trans (Nat.sub_le_sub_right h1 1)
  omega

/-- Exact orthogonality and $H^1$-seminorm evaluation of `shenNeumannPoly` on `[-1, 1]`. -/
theorem integral_derivative_shenNeumannPoly_mul (k l : ℕ) :
    ∫ ξ in (-1 : ℝ)..1, (Polynomial.derivative (shenNeumannPoly l)).eval ξ *
        (Polynomial.derivative (shenNeumannPoly k)).eval ξ =
      if k = l then
        (2 * (k : ℝ) * ((k : ℝ) + 1) * (2 * (k : ℝ) + 3)) / (((k : ℝ) + 2) * ((k : ℝ) + 3))
      else 0 := by
  have horth : ∀ a b : ℕ, a < b → ∫ ξ in (-1 : ℝ)..1,
      (Polynomial.derivative (shenNeumannPoly b)).eval ξ *
        (Polynomial.derivative (shenNeumannPoly a)).eval ξ = 0 := fun a b hab ↦ by
    rw [integral_derivative_shenNeumannPoly_ibp]
    let w := Polynomial.derivative (Polynomial.derivative (shenNeumannPoly a))
    have hw_deg : w.natDegree ≤ a := natDegree_second_derivative_shenNeumannPoly_le a
    have hfun : (fun ξ : ℝ ↦ (shenNeumannPoly b).eval ξ * w.eval ξ) =
        fun ξ ↦ (Polynomial.legendre b).eval ξ * w.eval ξ -
          shenNeumannCoeff b * ((Polynomial.legendre (b + 2)).eval ξ * w.eval ξ) := by
      ext ξ; rw [eval_shenNeumannPoly]; ring
    rw [hfun, intervalIntegral.integral_sub
        ((by fun_prop : Continuous fun ξ : ℝ ↦ _).intervalIntegrable (-1) 1)
        ((by fun_prop : Continuous fun ξ : ℝ ↦ _).intervalIntegrable (-1) 1),
      intervalIntegral.integral_const_mul,
      integral_legendre_mul_of_degree_lt (degree_lt_of_natDegree_lt (hw_deg.trans_lt hab)),
      integral_legendre_mul_of_degree_lt
        (degree_lt_of_natDegree_lt (hw_deg.trans_lt (by omega))), mul_zero, sub_zero, neg_zero]
  rcases lt_trichotomy k l with hkl | rfl | hlk
  · simp only [hkl.ne, ↓reduceIte]; exact horth k l hkl
  · simp only [↓reduceIte]
    rcases k with _ | n
    · simp
    · set k := n + 1 with hk_def
      rw [integral_derivative_shenNeumannPoly_ibp]
      let w := Polynomial.derivative (Polynomial.derivative (shenNeumannPoly k))
      have hw_deg : w.natDegree ≤ k := natDegree_second_derivative_shenNeumannPoly_le k
      have hdrop : ∫ ξ in (-1 : ℝ)..1, (shenNeumannPoly k).eval ξ * w.eval ξ =
          ∫ ξ in (-1 : ℝ)..1, (Polynomial.legendre k).eval ξ * w.eval ξ := by
        have hfun : (fun ξ : ℝ ↦ (shenNeumannPoly k).eval ξ * w.eval ξ) =
            fun ξ ↦ (Polynomial.legendre k).eval ξ * w.eval ξ -
              shenNeumannCoeff k * ((Polynomial.legendre (k + 2)).eval ξ * w.eval ξ) := by
          ext ξ; rw [eval_shenNeumannPoly]; ring
        rw [hfun, intervalIntegral.integral_sub
            ((by fun_prop : Continuous fun ξ : ℝ ↦ _).intervalIntegrable (-1) 1)
            ((by fun_prop : Continuous fun ξ : ℝ ↦ _).intervalIntegrable (-1) 1),
          intervalIntegral.integral_const_mul,
          integral_legendre_mul_of_degree_lt
            (degree_lt_of_natDegree_lt (hw_deg.trans_lt (Nat.lt_add_of_pos_right two_pos))),
          mul_zero, sub_zero]
      let rem : ℝ[X] := Polynomial.C (1 - shenNeumannCoeff k) *
          Polynomial.derivative (Polynomial.derivative (Polynomial.legendre k)) -
        Polynomial.C (shenNeumannCoeff k * (2 * (k : ℝ) + 3)) *
          Polynomial.derivative (Polynomial.legendre n)
      have hrem_deg : rem.natDegree < k := by
        have hd_k : (Polynomial.derivative
            (Polynomial.derivative (Polynomial.legendre k))).natDegree < k := by
          have := Polynomial.natDegree_derivative_le (Polynomial.legendre k)
          have := Polynomial.natDegree_derivative_le
            (Polynomial.derivative (Polynomial.legendre k))
          rw [Polynomial.natDegree_legendre] at *; omega
        have hd_n : (Polynomial.derivative (Polynomial.legendre n)).natDegree < k := by
          have := Polynomial.natDegree_derivative_le (Polynomial.legendre n)
          rw [Polynomial.natDegree_legendre] at *; omega
        exact (Polynomial.natDegree_sub_le _ _).trans_lt (max_lt
          ((Polynomial.natDegree_C_mul_le _ _).trans_lt hd_k)
          ((Polynomial.natDegree_C_mul_le _ _).trans_lt hd_n))
      have hfun_w : (fun ξ : ℝ ↦ (Polynomial.legendre k).eval ξ * w.eval ξ) =
          fun ξ ↦ (Polynomial.legendre k).eval ξ * rem.eval ξ -
            (shenNeumannCoeff k * (2 * (k : ℝ) + 3) * (2 * (k : ℝ) + 1)) *
              ((Polynomial.legendre k).eval ξ * (Polynomial.legendre k).eval ξ) := by
        ext ξ
        have hs1 := congr_arg (Polynomial.eval ξ)
          (congr_arg Polynomial.derivative (Polynomial.derivative_legendre_succ_two_sub k))
        have hs0 := congr_arg (Polynomial.eval ξ) (Polynomial.derivative_legendre_succ_two_sub n)
        rw [show n + 2 = k + 1 by omega, show n + 1 = k by omega] at hs0
        simp only [w, rem, shenNeumannPoly_def, Polynomial.derivative_sub,
          Polynomial.derivative_C_mul, Polynomial.eval_sub, Polynomial.eval_mul,
          Polynomial.eval_C] at hs1 hs0 ⊢
        have hk_cast : (k : ℝ) = (n : ℝ) + 1 := by rw [hk_def]; push_cast; rfl
        rw [hk_cast] at hs1 ⊢
        linear_combination -(Polynomial.legendre k).eval ξ * shenNeumannCoeff k * hs1 -
          (Polynomial.legendre k).eval ξ * shenNeumannCoeff k * (2 * ((n : ℝ) + 1) + 3) * hs0
      rw [hdrop, hfun_w, intervalIntegral.integral_sub
          ((by fun_prop : Continuous fun ξ : ℝ ↦ _).intervalIntegrable (-1) 1)
          ((by fun_prop : Continuous fun ξ : ℝ ↦ _).intervalIntegrable (-1) 1),
        integral_legendre_mul_of_degree_lt (degree_lt_of_natDegree_lt hrem_deg),
        intervalIntegral.integral_const_mul, Polynomial.integral_legendre_mul_legendre]
      simp only [↓reduceIte, zero_sub, neg_neg, shenNeumannCoeff_def]
      have hden1 : (2 * (k : ℝ) + 1) ≠ 0 := by positivity
      have hden2 : (((k : ℝ) + 2) * ((k : ℝ) + 3)) ≠ 0 := by positivity
      field_simp [hden1, hden2]
  · simp only [hlk.ne', ↓reduceIte]
    rw [show (fun ξ : ℝ ↦
        (Polynomial.derivative (shenNeumannPoly l)).eval ξ *
          (Polynomial.derivative (shenNeumannPoly k)).eval ξ) = fun ξ ↦
        (Polynomial.derivative (shenNeumannPoly k)).eval ξ *
          (Polynomial.derivative (shenNeumannPoly l)).eval ξ by ext ξ; ring, horth l k hlk]

/-- **Exact closed-form diagonal stiffness matrix theorem**: for `0 < L`, the Galerkin stiffness
matrix of the scaled Shen homogeneous-Neumann basis on `[0, L]` is strictly diagonal with diagonal
entries $\frac{4k(k + 1)(2k + 3)}{L(k + 2)(k + 3)}$. -/
theorem shenNeumannStiff_apply {L : ℝ} (hL : 0 < L) {m : ℕ} (k l : Fin m) :
    shenNeumannStiff L m k l =
      if k = l then
        (4 * (k : ℝ) * ((k : ℝ) + 1) * (2 * (k : ℝ) + 3)) /
          (L * ((k : ℝ) + 2) * ((k : ℝ) + 3))
      else 0 := by
  rw [shenNeumannStiff_integral,
    show (fun x : ℝ ↦ deriv (shenNeumannFun L l) x * deriv (shenNeumannFun L k) x) =
      fun x ↦ (2 / L) ^ 2 *
        ((Polynomial.derivative (shenNeumannPoly l)).eval (2 * x / L - 1) *
          (Polynomial.derivative (shenNeumannPoly k)).eval (2 * x / L - 1)) by
      ext x; rw [deriv_shenNeumannFun, deriv_shenNeumannFun]; ring,
    intervalIntegral.integral_const_mul,
    integral_scale_zero_to_L hL (fun ξ ↦
      (Polynomial.derivative (shenNeumannPoly l)).eval ξ *
        (Polynomial.derivative (shenNeumannPoly k)).eval ξ),
    integral_derivative_shenNeumannPoly_mul]
  by_cases hkl : k = l
  · subst hkl; simp only [↓reduceIte]
    have hL_ne : L ≠ 0 := hL.ne'
    have hden : (((k : ℝ) + 2) * ((k : ℝ) + 3)) ≠ 0 := by positivity
    field_simp [hL_ne, hden]; ring
  · simp [hkl, Fin.val_ne_of_ne hkl]

/-- For `0 < L`, `shenNeumannStiff L m` is a diagonal matrix. -/
theorem isDiag_shenNeumannStiff {L : ℝ} (hL : 0 < L) (m : ℕ) : (shenNeumannStiff L m).IsDiag := by
  intro k l hkl; simp [shenNeumannStiff_apply hL, hkl]

/-- Symmetry of `shenNeumannStiff L m` for every `L : ℝ` and `m : ℕ`. -/
theorem isSymm_shenNeumannStiff (L : ℝ) (m : ℕ) : (shenNeumannStiff L m).IsSymm := by
  ext k l; simp only [Matrix.transpose_apply, shenNeumannStiff_integral]
  exact intervalIntegral.integral_congr fun _ _ ↦ mul_comm _ _

/-- Positive semidefiniteness of `shenNeumannStiff L m` for `0 < L`. -/
theorem posSemidef_shenNeumannStiff {L : ℝ} (hL : 0 < L) (m : ℕ) :
    (shenNeumannStiff L m).PosSemidef := by
  rw [← (isDiag_shenNeumannStiff hL m).diagonal_diag, Matrix.posSemidef_diagonal_iff]
  intro k; simp only [Matrix.diag_apply, shenNeumannStiff_apply hL, ↓reduceIte]; positivity

/-- The `(0, 0)` stiffness entry corresponding to the constant Neumann kernel mode vanishes. -/
@[simp, grind =]
theorem shenNeumannStiff_zero_zero (L : ℝ) (m : ℕ) : shenNeumannStiff L (m + 1) 0 0 = 0 := by
  have hderiv : deriv (shenNeumannFun L 0) = fun _ ↦ 0 := by
    ext x
    rw [show shenNeumannFun L 0 = fun _ ↦ (1 : ℝ) by ext t; exact shenNeumannFun_zero L t,
      deriv_const]
  simp [shenNeumannStiff_integral, hderiv]

/-- Because of the zero `(0, 0)` constant-mode eigenvalue, `shenNeumannStiff L (m + 1)` is never
positive definite. -/
theorem not_posDef_shenNeumannStiff (L : ℝ) (m : ℕ) : ¬ (shenNeumannStiff L (m + 1)).PosDef := by
  intro hpos
  have h0 : 0 < shenNeumannStiff L (m + 1) 0 0 := hpos.diag_pos
  rw [shenNeumannStiff_zero_zero] at h0
  exact lt_irrefl 0 h0

/-- Every positive-mode diagonal stiffness entry `shenNeumannStiff L (m + 1) k.succ k.succ` is
strictly positive for `0 < L`. -/
theorem shenNeumannStiff_succ_pos {L : ℝ} (hL : 0 < L) {m : ℕ} (k : Fin m) :
    0 < shenNeumannStiff L (m + 1) k.succ k.succ := by
  rw [shenNeumannStiff_apply hL k.succ k.succ]
  simp only [↓reduceIte]
  have hk : (0 : ℝ) < ((k.succ : ℕ) : ℝ) := Nat.cast_pos.mpr (Fin.succ_pos k)
  positivity

/-- Exact pentadiagonal $L^2([-1, 1])$ inner-product formula for Shen's homogeneous-Neumann basis
polynomials. -/
theorem integral_shenNeumannPoly_mul (k l : ℕ) :
    ∫ ξ in (-1 : ℝ)..1, (shenNeumannPoly l).eval ξ * (shenNeumannPoly k).eval ξ =
      if k = l then 2 / (2 * (k : ℝ) + 1) + (shenNeumannCoeff k) ^ 2 * (2 / (2 * (k : ℝ) + 5))
      else if l = k + 2 then -shenNeumannCoeff k * (2 / (2 * (k : ℝ) + 5))
      else if k = l + 2 then -shenNeumannCoeff l * (2 / (2 * (l : ℝ) + 5))
      else 0 := by
  have hfun : (fun ξ : ℝ ↦ (shenNeumannPoly l).eval ξ * (shenNeumannPoly k).eval ξ) =
      fun ξ ↦ ((Polynomial.legendre l).eval ξ * (Polynomial.legendre k).eval ξ -
        shenNeumannCoeff k *
          ((Polynomial.legendre l).eval ξ * (Polynomial.legendre (k + 2)).eval ξ)) +
        (-shenNeumannCoeff l *
          ((Polynomial.legendre (l + 2)).eval ξ * (Polynomial.legendre k).eval ξ) +
          (shenNeumannCoeff l * shenNeumannCoeff k) *
            ((Polynomial.legendre (l + 2)).eval ξ * (Polynomial.legendre (k + 2)).eval ξ)) := by
    ext ξ; rw [eval_shenNeumannPoly, eval_shenNeumannPoly]; ring
  have hi (a b : ℕ) : IntervalIntegrable
      (fun ξ : ℝ ↦ (Polynomial.legendre a).eval ξ * (Polynomial.legendre b).eval ξ) volume (-1) 1 :=
    (by fun_prop : Continuous fun ξ : ℝ ↦ _).intervalIntegrable (-1) 1
  rw [hfun,
    intervalIntegral.integral_add (hi l k |>.sub ((hi l (k + 2)).const_mul _))
      (((hi (l + 2) k).const_mul _).add ((hi (l + 2) (k + 2)).const_mul _)),
    intervalIntegral.integral_sub (hi l k) ((hi l (k + 2)).const_mul _),
    intervalIntegral.integral_add ((hi (l + 2) k).const_mul _) ((hi (l + 2) (k + 2)).const_mul _)]
  simp only [intervalIntegral.integral_const_mul, Polynomial.integral_legendre_mul_legendre]
  by_cases hkl : k = l
  · subst hkl
    have hne1 : k ≠ k + 2 := by omega
    have hne2 : k + 2 ≠ k := by omega
    simp only [↓reduceIte, hne1, hne2]; push_cast; ring
  · by_cases hlk2 : l = k + 2
    · subst hlk2
      have hne2 : k + 2 + 2 ≠ k := by omega
      simp only [Nat.add_eq_left, OfNat.ofNat_ne_zero, ↓reduceIte, Nat.cast_add, Nat.cast_ofNat,
        zero_sub, neg_mul, mul_zero, add_zero, Nat.left_eq_add, hne2]; ring
    · by_cases hkl2 : k = l + 2
      · subst hkl2
        have hne1 : l ≠ l + 2 + 2 := by omega
        simp only [Nat.left_eq_add, OfNat.ofNat_ne_zero, ↓reduceIte, mul_zero, zero_sub,
          Nat.cast_add, Nat.cast_ofNat, neg_mul, add_zero, Nat.add_eq_left, hne1]; ring
      · have hne1 : l ≠ k := Ne.symm hkl
        have hne2 : l + 2 ≠ k := Ne.symm hkl2
        simp [hkl, hlk2, hkl2, hne1, hne2]

/-- Closed-form pentadiagonal entry formula for `shenNeumannMass L m` when `0 < L`. -/
theorem shenNeumannMass_eq_of_pos {L : ℝ} (hL : 0 < L) {m : ℕ} (k l : Fin m) :
    shenNeumannMass L m k l = (L / 2) *
      (if (k : ℕ) = (l : ℕ) then
        2 / (2 * (k : ℝ) + 1) + (shenNeumannCoeff k) ^ 2 * (2 / (2 * (k : ℝ) + 5))
      else if (l : ℕ) = (k : ℕ) + 2 then -shenNeumannCoeff k * (2 / (2 * (k : ℝ) + 5))
      else if (k : ℕ) = (l : ℕ) + 2 then -shenNeumannCoeff l * (2 / (2 * (l : ℝ) + 5))
      else 0) := by
  simp_rw [shenNeumannMass_apply, shenNeumannFun_apply]
  rw [integral_scale_zero_to_L hL
      (fun ξ ↦ (shenNeumannPoly l).eval ξ * (shenNeumannPoly k).eval ξ),
    integral_shenNeumannPoly_mul]

/-- Symmetry of `shenNeumannMass L m` for every `L : ℝ` and `m : ℕ`. -/
theorem isSymm_shenNeumannMass (L : ℝ) (m : ℕ) : (shenNeumannMass L m).IsSymm := by
  ext k l; simp only [Matrix.transpose_apply, shenNeumannMass_apply]
  exact intervalIntegral.integral_congr fun _ _ ↦ mul_comm _ _

private lemma integral_eval_sq_pos_of_ne_zero {p : ℝ[X]} (hp : p ≠ 0) :
    0 < ∫ ξ in (-1 : ℝ)..1, (p.eval ξ) ^ 2 := by
  obtain ⟨c, hc⟩ := Polynomial.exists_eq_sum_legendre
    (degree_lt_of_natDegree_lt (Nat.lt_succ_self p.natDegree))
  have hex : ∃ j ∈ Finset.range (p.natDegree + 1), c j ≠ 0 := by
    by_contra! hall
    exact hp (hc.trans (Finset.sum_eq_zero fun j hj ↦ by rw [hall j hj, map_zero, zero_mul]))
  obtain ⟨j₀, hj₀, hcj₀⟩ := hex
  set d := p.natDegree + 1
  have hsq_eq : ∫ ξ in (-1 : ℝ)..1, (p.eval ξ) ^ 2 =
      ∑ j ∈ Finset.range d, (c j) ^ 2 * (2 / (2 * (j : ℝ) + 1)) := by
    have hfun : (fun ξ : ℝ ↦ (p.eval ξ) ^ 2) =
        fun ξ ↦ ∑ i ∈ Finset.range d, ∑ j ∈ Finset.range d,
          (c i * c j) * ((Polynomial.legendre i).eval ξ * (Polynomial.legendre j).eval ξ) := by
      ext ξ
      have hp_ξ : p.eval ξ = ∑ i ∈ Finset.range d, c i * (Polynomial.legendre i).eval ξ := by
        simpa only [d] using congr_arg (Polynomial.eval ξ) hc |>.trans (eval_sum_C_mul c _ ξ)
      rw [hp_ξ, sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hfun, intervalIntegral.integral_finsetSum fun i _ ↦
      (by fun_prop : Continuous fun ξ : ℝ ↦ _).intervalIntegrable (-1) 1]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [intervalIntegral.integral_finsetSum fun j _ ↦
      (by fun_prop : Continuous fun ξ : ℝ ↦ _).intervalIntegrable (-1) 1]
    simp_rw [intervalIntegral.integral_const_mul, Polynomial.integral_legendre_mul_legendre]
    rw [Finset.sum_eq_single i (fun j _ hji ↦ by simp [hji.symm]) (fun hnot ↦ absurd hi hnot)]
    simp [sq]
  rw [hsq_eq]
  exact lt_of_lt_of_le (mul_pos (sq_pos_of_ne_zero hcj₀) (by positivity))
    (Finset.single_le_sum (fun j _ ↦ mul_nonneg (sq_nonneg _) (by positivity)) hj₀)

/-- Strict positive definiteness of `shenNeumannMass L m` for `0 < L`. -/
theorem posDef_shenNeumannMass {L : ℝ} (hL : 0 < L) (m : ℕ) : (shenNeumannMass L m).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (Matrix.isHermitian_iff_isSymm.mpr (isSymm_shenNeumannMass L m)) fun v hv ↦ ?_
  let P : ℝ[X] := ∑ k : Fin m, v k • shenNeumannPoly k
  have hP_ne : P ≠ 0 := fun h0 ↦
    hv (funext (Fintype.linearIndependent_iff.mp (linearIndependent_shenNeumannPoly m) v h0))
  have hcont (a b : Fin m) :
      Continuous fun x : ℝ ↦ (v a * v b) * (shenNeumannFun L b x * shenNeumannFun L a x) := by
    simp only [shenNeumannFun_apply]; fun_prop
  have hquad : star v ⬝ᵥ (shenNeumannMass L m) *ᵥ v =
      ∫ x in (0 : ℝ)..L, (P.eval (2 * x / L - 1)) ^ 2 := by
    simp only [star_trivial, dotProduct, Matrix.mulVec, shenNeumannMass_apply]
    have h1 : ∀ k : Fin m, v k * (∑ l : Fin m,
        (∫ x in (0 : ℝ)..L, shenNeumannFun L l x * shenNeumannFun L k x) * v l) =
        ∫ x in (0 : ℝ)..L, ∑ l : Fin m,
          (v k * v l) * (shenNeumannFun L l x * shenNeumannFun L k x) := fun k ↦ by
      rw [Finset.mul_sum, show (∑ l : Fin m,
            v k * ((∫ x in (0 : ℝ)..L, shenNeumannFun L l x * shenNeumannFun L k x) * v l)) =
          ∑ l : Fin m, ∫ x in (0 : ℝ)..L,
            (v k * v l) * (shenNeumannFun L l x * shenNeumannFun L k x) from
        Finset.sum_congr rfl fun l _ ↦ by
          rw [show v k * ((∫ x in (0 : ℝ)..L, shenNeumannFun L l x * shenNeumannFun L k x) * v l) =
            (v k * v l) * ∫ x in (0 : ℝ)..L, shenNeumannFun L l x * shenNeumannFun L k x by ring,
            ← intervalIntegral.integral_const_mul],
        ← intervalIntegral.integral_finsetSum fun l _ ↦ (hcont k l).intervalIntegrable 0 L]
    simp_rw [h1]
    rw [← intervalIntegral.integral_finsetSum fun k _ ↦
      (continuous_finsetSum _ fun l _ ↦ hcont k l).intervalIntegrable 0 L]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    have hP_eval (ξ : ℝ) : P.eval ξ = ∑ k : Fin m, v k * (shenNeumannPoly k).eval ξ := by
      simpa only [P, Polynomial.coe_evalRingHom, Polynomial.eval_smul, smul_eq_mul] using
        map_sum (Polynomial.evalRingHom ξ) (fun k : Fin m ↦ v k • shenNeumannPoly k) Finset.univ
    rw [hP_eval, sq, Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ ↦ by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun l _ ↦ by simp only [shenNeumannFun_apply]; ring
  rw [hquad, integral_scale_zero_to_L hL (fun ξ ↦ (P.eval ξ) ^ 2)]
  exact mul_pos (half_pos hL) (integral_eval_sq_pos_of_ne_zero hP_ne)

/-- Invertibility (`IsUnit`) of `shenNeumannMass L m` for `0 < L`. -/
theorem isUnit_shenNeumannMass {L : ℝ} (hL : 0 < L) (m : ℕ) : IsUnit (shenNeumannMass L m) :=
  (posDef_shenNeumannMass hL m).isUnit

/-- Row-`0` constant-mode decoupling of `shenNeumannMass L (m + 1)` for `0 < L`. -/
theorem shenNeumannMass_zero_left {L : ℝ} (hL : 0 < L) {m : ℕ} (k : Fin (m + 1)) :
    shenNeumannMass L (m + 1) 0 k = if (k : ℕ) = 0 then L else 0 := by
  rw [shenNeumannMass_apply, Fin.val_zero,
    show (fun x : ℝ ↦ shenNeumannFun L k x * shenNeumannFun L 0 x) =
      fun x ↦ shenNeumannFun L k x by ext x; rw [shenNeumannFun_zero, mul_one],
    integral_shenNeumannFun hL]

/-- Column-`0` constant-mode decoupling of `shenNeumannMass L (m + 1)` for `0 < L`. -/
theorem shenNeumannMass_zero_right {L : ℝ} (hL : 0 < L) {m : ℕ} (k : Fin (m + 1)) :
    shenNeumannMass L (m + 1) k 0 = if (k : ℕ) = 0 then L else 0 := by
  have hsymm := congr_fun₂ (isSymm_shenNeumannMass L (m + 1)) 0 k
  simpa only [Matrix.transpose_apply, shenNeumannMass_zero_left hL] using hsymm

/-- For `m = 3` (modes `0, 1, 2`), `shenNeumannMass L 3` is diagonal (`0 < L`), showing `m = 4` is
the minimal dimension at which off-diagonal mass coupling occurs. -/
theorem isDiag_shenNeumannMass_three {L : ℝ} (hL : 0 < L) : (shenNeumannMass L 3).IsDiag := by
  intro k l hkl; rw [shenNeumannMass_eq_of_pos hL]
  fin_cases k <;> fin_cases l <;> simp at hkl ⊢

/-- Sharp low-dimension witness (`m = 3`): `shenNeumannMass L 3` and `shenNeumannStiff L 3` commute
for `0 < L`. -/
theorem shenNeumannMass_mul_stiff_eq_three {L : ℝ} (hL : 0 < L) :
    shenNeumannMass L 3 * shenNeumannStiff L 3 = shenNeumannStiff L 3 * shenNeumannMass L 3 := by
  rw [← (isDiag_shenNeumannMass_three hL).diagonal_diag,
    ← (isDiag_shenNeumannStiff hL 3).diagonal_diag, Matrix.diagonal_mul_diagonal,
    Matrix.diagonal_mul_diagonal]
  congr 1; ext i; exact mul_comm _ _

/-- Sharp low-dimension witness (`m = 3`): `(shenNeumannMass L 3)⁻¹ * shenNeumannStiff L 3` is
symmetric for `0 < L`. -/
theorem isSymm_inv_shenNeumannMass_mul_stiff_three {L : ℝ} (hL : 0 < L) :
    ((shenNeumannMass L 3)⁻¹ * shenNeumannStiff L 3).IsSymm := by
  have hM_det : IsUnit (shenNeumannMass L 3).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_shenNeumannMass hL 3)
  rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_nonsing_inv,
    (isSymm_shenNeumannMass L 3).eq, (isSymm_shenNeumannStiff L 3).eq]
  calc
    shenNeumannStiff L 3 * (shenNeumannMass L 3)⁻¹
      = (shenNeumannMass L 3)⁻¹ * (shenNeumannMass L 3 * shenNeumannStiff L 3) *
          (shenNeumannMass L 3)⁻¹ := by
        simp only [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hM_det, Matrix.one_mul]
    _ = (shenNeumannMass L 3)⁻¹ * (shenNeumannStiff L 3 * shenNeumannMass L 3) *
          (shenNeumannMass L 3)⁻¹ := by rw [shenNeumannMass_mul_stiff_eq_three hL]
    _ = (shenNeumannMass L 3)⁻¹ * shenNeumannStiff L 3 := by
        simp only [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hM_det, Matrix.mul_one]

/-- Exact off-diagonal entry `shenNeumannMass L 4 1 3 = -L / 42` for `0 < L`. -/
theorem shenNeumannMass_four_one_three {L : ℝ} (hL : 0 < L) :
    shenNeumannMass L 4 1 3 = -L / 42 := by
  rw [shenNeumannMass_eq_of_pos hL]
  simp only [Fin.val_one, show ((3 : Fin 4) : ℕ) = 3 from rfl]
  norm_num [shenNeumannCoeff_one]; ring

/-- **Non-commutation at `m = 4` (`N = 5`)**: for `0 < L`, `shenNeumannMass L 4` and
`shenNeumannStiff L 4` do not commute. -/
theorem shenNeumannMass_mul_stiff_ne_stiff_mul_mass {L : ℝ} (hL : 0 < L) :
    shenNeumannMass L 4 * shenNeumannStiff L 4 ≠
      shenNeumannStiff L 4 * shenNeumannMass L 4 := fun heq ↦ by
  have h13 := congr_fun₂ heq 1 3
  rw [← (isDiag_shenNeumannStiff hL 4).diagonal_diag, Matrix.mul_diagonal,
    Matrix.diagonal_mul] at h13
  simp only [Matrix.diag_apply, shenNeumannMass_four_one_three hL, shenNeumannStiff_apply hL,
    ↓reduceIte, Fin.val_one, show ((3 : Fin 4) : ℕ) = 3 from rfl] at h13
  have hL_ne : L ≠ 0 := hL.ne'
  field_simp [hL_ne] at h13; norm_num at h13

/-- **Non-symmetry of `M⁻¹ * S` at `m = 4`**: for `0 < L`, the operator matrix
`(shenNeumannMass L 4)⁻¹ * shenNeumannStiff L 4` is not symmetric in the Euclidean inner product. -/
theorem not_isSymm_inv_shenNeumannMass_mul_stiff {L : ℝ} (hL : 0 < L) :
    ¬ ((shenNeumannMass L 4)⁻¹ * shenNeumannStiff L 4).IsSymm := fun hsymm ↦ by
  have hM_det : IsUnit (shenNeumannMass L 4).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_shenNeumannMass hL 4)
  have htr : shenNeumannStiff L 4 * (shenNeumannMass L 4)⁻¹ =
      (shenNeumannMass L 4)⁻¹ * shenNeumannStiff L 4 := by
    simpa only [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_nonsing_inv,
      (isSymm_shenNeumannMass L 4).eq, (isSymm_shenNeumannStiff L 4).eq] using hsymm
  refine shenNeumannMass_mul_stiff_ne_stiff_mul_mass hL ?_
  calc
    shenNeumannMass L 4 * shenNeumannStiff L 4
      = shenNeumannMass L 4 * (shenNeumannStiff L 4 * (shenNeumannMass L 4)⁻¹) *
          shenNeumannMass L 4 := by
        simp only [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hM_det, Matrix.mul_one]
    _ = shenNeumannMass L 4 * ((shenNeumannMass L 4)⁻¹ * shenNeumannStiff L 4) *
          shenNeumannMass L 4 := by rw [htr]
    _ = shenNeumannStiff L 4 * shenNeumannMass L 4 := by
        simp only [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hM_det, Matrix.one_mul]

/-- **Orthogonal congruence diagonalization obstruction at `m = 4`**: for `0 < L`, there do not
exist an orthogonal matrix `P` (`Pᵀ * P = 1`) and real diagonal entries `eig` such that
`Pᵀ * ((shenNeumannMass L 4)⁻¹ * shenNeumannStiff L 4) * P = Matrix.diagonal eig`. -/
theorem not_exists_orthogonal_diag_inv_shenNeumannMass_mul_stiff {L : ℝ} (hL : 0 < L) :
    ¬ ∃ (P : Matrix (Fin 4) (Fin 4) ℝ) (eig : Fin 4 → ℝ),
      P.transpose * P = 1 ∧
        P.transpose * ((shenNeumannMass L 4)⁻¹ * shenNeumannStiff L 4) * P =
          Matrix.diagonal eig := by
  rintro ⟨P, eig, hPtP, hdiag⟩
  have hPPt : P * P.transpose = 1 := mul_eq_one_comm.mp hPtP
  set A := (shenNeumannMass L 4)⁻¹ * shenNeumannStiff L 4
  have hA_eq : A = P * Matrix.diagonal eig * P.transpose := calc
    A = (P * P.transpose) * A * (P * P.transpose) := by rw [hPPt, Matrix.one_mul, Matrix.mul_one]
    _ = P * (P.transpose * A * P) * P.transpose := by simp only [Matrix.mul_assoc]
    _ = P * Matrix.diagonal eig * P.transpose := by rw [hdiag]
  have hA_symm : A.IsSymm := by
    rw [Matrix.IsSymm, hA_eq]
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.diagonal_transpose,
      Matrix.mul_assoc]
  exact not_isSymm_inv_shenNeumannMass_mul_stiff hL hA_symm

/-! ### 4. $M$-Orthonormal Generalized Spectral Diagonalization and 2D Sylvester Decoupling -/

private def shenSubMass (L : ℝ) (m : ℕ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun k l ↦ shenNeumannMass L (m + 1) k.succ l.succ

private def shenSubStiffInvSqrt (L : ℝ) (m : ℕ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.diagonal fun k ↦ 1 / Real.sqrt (shenNeumannStiff L (m + 1) k.succ k.succ)

private def shenReducedSymm (L : ℝ) (m : ℕ) : Matrix (Fin m) (Fin m) ℝ :=
  shenSubStiffInvSqrt L m * shenSubMass L m * shenSubStiffInvSqrt L m

private lemma isHermitian_shenReducedSymm (L : ℝ) (m : ℕ) :
    (shenReducedSymm L m).IsHermitian := by
  refine Matrix.isHermitian_iff_isSymm.mpr ?_
  have hM_symm : (shenSubMass L m).IsSymm := by
    ext k l; simp only [Matrix.transpose_apply, shenSubMass, Matrix.of_apply]
    exact congr_fun₂ (isSymm_shenNeumannMass L (m + 1)) k.succ l.succ
  rw [Matrix.IsSymm, shenReducedSymm, Matrix.transpose_mul, Matrix.transpose_mul, hM_symm.eq]
  simp only [shenSubStiffInvSqrt, Matrix.diagonal_transpose, Matrix.mul_assoc]

private def shenSubEigenMatrix (L : ℝ) (m : ℕ) : Matrix (Fin m) (Fin m) ℝ :=
  shenSubStiffInvSqrt L m *
    ((isHermitian_shenReducedSymm L m).eigenvectorUnitary : Matrix (Fin m) (Fin m) ℝ) *
    Matrix.diagonal fun k ↦ 1 / Real.sqrt ((isHermitian_shenReducedSymm L m).eigenvalues k)

/-- Block-decoupled $M$-orthonormal generalized eigenvector matrix on `Fin (m + 1)` for Shen's
homogeneous-Neumann Legendre–Galerkin mass and stiffness matrices on `[0, L]`, isolating the
normalized constant mode `1 / Real.sqrt L` at `(0, 0)`. -/
def shenNeumannEigenMatrix (L : ℝ) (m : ℕ) : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
  Matrix.of <| Fin.cases
    (Fin.cases (1 / Real.sqrt L) (fun _ ↦ 0))
    (fun k ↦ Fin.cases 0 (fun l ↦ shenSubEigenMatrix L m k l))

/-- Structural block unfolding of `Approximation.shenNeumannEigenMatrix` on `0` and `succ`
indices. -/
theorem shenNeumannEigenMatrix_def (L : ℝ) (m : ℕ) (i j : Fin (m + 1)) :
    shenNeumannEigenMatrix L m i j =
      Fin.cases (Fin.cases (1 / Real.sqrt L) (fun _ ↦ 0))
        (fun k ↦ Fin.cases 0 (fun l ↦ shenNeumannEigenMatrix L m k.succ l.succ)) i j := by
  cases i using Fin.cases <;> cases j using Fin.cases <;> rfl

/-- Generalized Neumann–Laplace eigenvalues on `Fin (m + 1)` associated with
`shenNeumannEigenMatrix L m`, with `0` at mode `0`. -/
def shenNeumannEigenvalues (L : ℝ) (m : ℕ) : Fin (m + 1) → ℝ :=
  Fin.cases 0 (fun k ↦ 1 / (isHermitian_shenReducedSymm L m).eigenvalues k)

/-- Structural `Fin.cases` characterization of `Approximation.shenNeumannEigenvalues`. -/
theorem shenNeumannEigenvalues_def (L : ℝ) (m : ℕ) (i : Fin (m + 1)) :
    shenNeumannEigenvalues L m i =
      Fin.cases 0 (fun k ↦ shenNeumannEigenvalues L m k.succ) i := by
  cases i using Fin.cases <;> rfl

@[simp, grind =]
theorem shenNeumannEigenMatrix_zero_zero (L : ℝ) (m : ℕ) :
    shenNeumannEigenMatrix L m 0 0 = 1 / Real.sqrt L := by rfl

@[simp, grind =]
theorem shenNeumannEigenMatrix_zero_succ (L : ℝ) {m : ℕ} (k : Fin m) :
    shenNeumannEigenMatrix L m 0 k.succ = 0 := by rfl

@[simp, grind =]
theorem shenNeumannEigenMatrix_succ_zero (L : ℝ) {m : ℕ} (k : Fin m) :
    shenNeumannEigenMatrix L m k.succ 0 = 0 := by rfl

/-- Constant-mode row and column decoupling of `shenNeumannEigenMatrix L m`. -/
theorem shenNeumannEigenMatrix_zero_row_col (L : ℝ) {m : ℕ} (k : Fin m) :
    shenNeumannEigenMatrix L m 0 k.succ = 0 ∧ shenNeumannEigenMatrix L m k.succ 0 = 0 := by
  exact ⟨rfl, rfl⟩

@[simp, grind =]
theorem shenNeumannEigenvalues_zero (L : ℝ) (m : ℕ) : shenNeumannEigenvalues L m 0 = 0 := by rfl

private lemma posDef_shenSubMass {L : ℝ} (hL : 0 < L) (m : ℕ) : (shenSubMass L m).PosDef := by
  have hM := posDef_shenNeumannMass hL (m + 1)
  have hsymm : (shenSubMass L m).IsSymm := by
    ext k l; simp only [Matrix.transpose_apply, shenSubMass, Matrix.of_apply]
    exact congr_fun₂ (isSymm_shenNeumannMass L (m + 1)) k.succ l.succ
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (Matrix.isHermitian_iff_isSymm.mpr hsymm) fun v hv ↦ ?_
  let w : Fin (m + 1) → ℝ := Fin.cases 0 v
  have hw : w ≠ 0 := fun hw0 ↦ hv (funext fun k ↦ by simpa [w] using congr_fun hw0 k.succ)
  have heq : star w ⬝ᵥ shenNeumannMass L (m + 1) *ᵥ w = star v ⬝ᵥ shenSubMass L m *ᵥ v := by
    simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_succ, w, Fin.cases_zero,
      Fin.cases_succ, zero_mul, mul_zero, zero_add, shenSubMass, Matrix.of_apply]
  simpa only [RCLike.re_to_real, heq] using hM.re_dotProduct_pos hw

private lemma posDef_shenReducedSymm {L : ℝ} (hL : 0 < L) (m : ℕ) :
    (shenReducedSymm L m).PosDef := by
  have hsub := posDef_shenSubMass hL m
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (isHermitian_shenReducedSymm L m) fun v hv ↦ ?_
  let u : Fin m → ℝ := shenSubStiffInvSqrt L m *ᵥ v
  have hu : u ≠ 0 := fun hu0 ↦ hv (funext fun k ↦ by
    have hk := congr_fun hu0 k
    simp only [u, shenSubStiffInvSqrt, Matrix.mulVec_diagonal] at hk
    exact (mul_eq_zero.mp hk).resolve_left
      (one_div_pos.mpr (Real.sqrt_pos.mpr (shenNeumannStiff_succ_pos hL k))).ne')
  have heq : star u ⬝ᵥ shenSubMass L m *ᵥ u = star v ⬝ᵥ shenReducedSymm L m *ᵥ v := by
    simp only [star_trivial, u, shenReducedSymm]
    have htr : (shenSubStiffInvSqrt L m).transpose = shenSubStiffInvSqrt L m :=
      Matrix.diagonal_transpose _
    calc
      (shenSubStiffInvSqrt L m *ᵥ v) ⬝ᵥ (shenSubMass L m *ᵥ (shenSubStiffInvSqrt L m *ᵥ v))
        = (v ᵥ* shenSubStiffInvSqrt L m) ⬝ᵥ
            (shenSubMass L m *ᵥ (shenSubStiffInvSqrt L m *ᵥ v)) := by
          rw [← Matrix.mulVec_transpose, htr]
      _ = v ⬝ᵥ (shenSubStiffInvSqrt L m * shenSubMass L m * shenSubStiffInvSqrt L m) *ᵥ v := by
          simp only [Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, Matrix.vecMul_vecMul,
            Matrix.mul_assoc]
  simpa only [RCLike.re_to_real, heq] using hsub.re_dotProduct_pos hu

private lemma eigenvalues_shenReducedSymm_pos {L : ℝ} (hL : 0 < L) {m : ℕ} (k : Fin m) :
    0 < (isHermitian_shenReducedSymm L m).eigenvalues k :=
  (posDef_shenReducedSymm hL m).eigenvalues_pos k

/-- Strict positivity of every non-constant generalized eigenvalue
`shenNeumannEigenvalues L m k.succ` for `0 < L`. -/
theorem shenNeumannEigenvalues_succ_pos {L : ℝ} (hL : 0 < L) {m : ℕ} (k : Fin m) :
    0 < shenNeumannEigenvalues L m k.succ :=
  one_div_pos.mpr (eigenvalues_shenReducedSymm_pos hL k)

private lemma transpose_shenSubEigenMatrix_mul_mass_mul {L : ℝ} (hL : 0 < L) (m : ℕ) :
    (shenSubEigenMatrix L m).transpose * shenSubMass L m * shenSubEigenMatrix L m = 1 := by
  let hH := isHermitian_shenReducedSymm L m
  let Q : Matrix (Fin m) (Fin m) ℝ := (hH.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℝ)
  let Λ : Matrix (Fin m) (Fin m) ℝ := Matrix.diagonal fun k ↦ 1 / Real.sqrt (hH.eigenvalues k)
  have hQHQ : Q.transpose * shenReducedSymm L m * Q = Matrix.diagonal hH.eigenvalues := by
    simpa only [Q, Unitary.conjStarAlgAut_apply, Unitary.coe_star, star_star,
      Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.transpose_transpose, Function.comp_def, RCLike.ofReal_real_eq_id, id_eq,
      Matrix.mul_assoc] using hH.conjStarAlgAut_star_eigenvectorUnitary
  have htr : (shenSubEigenMatrix L m).transpose = Λ * Q.transpose * shenSubStiffInvSqrt L m := by
    simp only [shenSubEigenMatrix, Λ, Q, shenSubStiffInvSqrt, Matrix.transpose_mul,
      Matrix.diagonal_transpose, Matrix.mul_assoc]
  calc
    (shenSubEigenMatrix L m).transpose * shenSubMass L m * shenSubEigenMatrix L m
      = Λ * (Q.transpose * shenReducedSymm L m * Q) * Λ := by
        rw [htr]; dsimp only [shenSubEigenMatrix, shenReducedSymm, Q, Λ, hH]
        simp only [Matrix.mul_assoc]
    _ = Λ * Matrix.diagonal hH.eigenvalues * Λ := by rw [hQHQ]
    _ = 1 := by
        simp only [Λ, Matrix.diagonal_mul_diagonal]; ext i j
        by_cases hij : i = j
        · subst hij; simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq]
          have hpos := eigenvalues_shenReducedSymm_pos hL i
          have hsq := Real.mul_self_sqrt hpos.le
          have hs_ne : Real.sqrt (hH.eigenvalues i) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
          field_simp [hs_ne]; linarith
        · simp [hij]

private lemma transpose_shenSubEigenMatrix_mul_stiff_mul {L : ℝ} (hL : 0 < L) (m : ℕ) :
    (shenSubEigenMatrix L m).transpose *
        Matrix.diagonal (fun k : Fin m ↦ shenNeumannStiff L (m + 1) k.succ k.succ) *
        shenSubEigenMatrix L m =
      Matrix.diagonal (fun k : Fin m ↦ 1 / (isHermitian_shenReducedSymm L m).eigenvalues k) := by
  let hH := isHermitian_shenReducedSymm L m
  let Q : Matrix (Fin m) (Fin m) ℝ := (hH.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℝ)
  let Λ : Matrix (Fin m) (Fin m) ℝ := Matrix.diagonal fun k ↦ 1 / Real.sqrt (hH.eigenvalues k)
  let S₁ : Matrix (Fin m) (Fin m) ℝ :=
    Matrix.diagonal fun k : Fin m ↦ shenNeumannStiff L (m + 1) k.succ k.succ
  have hDSD : shenSubStiffInvSqrt L m * S₁ * shenSubStiffInvSqrt L m = 1 := by
    simp only [shenSubStiffInvSqrt, S₁, Matrix.diagonal_mul_diagonal]; ext i j
    by_cases hij : i = j
    · subst hij; simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq]
      have hpos := shenNeumannStiff_succ_pos hL i
      have hsq := Real.mul_self_sqrt hpos.le
      have hs_ne : Real.sqrt (shenNeumannStiff L (m + 1) i.succ i.succ) ≠ 0 :=
        (Real.sqrt_pos.mpr hpos).ne'
      field_simp [hs_ne]; linarith
    · simp [hij]
  have hQtQ : Q.transpose * Q = 1 := by
    simpa [Q, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_star_mul_self hH.eigenvectorUnitary
  have htr : (shenSubEigenMatrix L m).transpose = Λ * Q.transpose * shenSubStiffInvSqrt L m := by
    simp only [shenSubEigenMatrix, Λ, Q, shenSubStiffInvSqrt, Matrix.transpose_mul,
      Matrix.diagonal_transpose, Matrix.mul_assoc]
  calc
    (shenSubEigenMatrix L m).transpose * S₁ * shenSubEigenMatrix L m
      = Λ * (Q.transpose * (shenSubStiffInvSqrt L m * S₁ * shenSubStiffInvSqrt L m) * Q) * Λ := by
        rw [htr]; dsimp only [shenSubEigenMatrix, Q, Λ, hH]; simp only [Matrix.mul_assoc]
    _ = Λ * Λ := by rw [hDSD, Matrix.mul_one, hQtQ, Matrix.mul_one]
    _ = Matrix.diagonal (fun k : Fin m ↦ 1 / hH.eigenvalues k) := by
        simp only [Λ, Matrix.diagonal_mul_diagonal]; congr 1; ext k
        rw [one_div_mul_one_div, Real.mul_self_sqrt (eigenvalues_shenReducedSymm_pos hL k).le]

/-- **$M$-orthonormality of `shenNeumannEigenMatrix`**: for `0 < L`,
`Pᵀ * M * P = 1` on `Fin (m + 1)`. -/
theorem transpose_shenNeumannEigenMatrix_mul_mass_mul {L : ℝ} (hL : 0 < L) (m : ℕ) :
    (shenNeumannEigenMatrix L m).transpose * shenNeumannMass L (m + 1) *
      shenNeumannEigenMatrix L m = 1 := by
  have hsub := transpose_shenSubEigenMatrix_mul_mass_mul hL m
  ext i j; simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_succ]
  cases i using Fin.cases with
  | zero =>
    cases j using Fin.cases with
    | zero =>
      simp only [shenNeumannEigenMatrix_zero_zero, shenNeumannEigenMatrix_succ_zero, zero_mul,
        Finset.sum_const_zero, add_zero, mul_zero, shenNeumannMass_zero_left hL, Fin.val_zero,
        ↓reduceIte, Matrix.one_apply_eq]
      have hs_ne : Real.sqrt L ≠ 0 := (Real.sqrt_pos.mpr hL).ne'
      have hsq := Real.mul_self_sqrt hL.le
      field_simp [hs_ne]; linarith
    | succ l =>
      simp only [shenNeumannEigenMatrix_zero_succ, shenNeumannEigenMatrix_succ_zero,
        shenNeumannMass_zero_left hL, Fin.val_succ, Nat.succ_ne_zero, ↓reduceIte,
        zero_mul, mul_zero, add_zero, Finset.sum_const_zero,
        Matrix.one_apply_ne (Fin.succ_ne_zero l).symm]
  | succ k =>
    cases j using Fin.cases with
    | zero =>
      simp only [shenNeumannEigenMatrix_zero_succ, shenNeumannEigenMatrix_succ_zero,
        shenNeumannMass_zero_right hL, Fin.val_succ, Nat.succ_ne_zero, ↓reduceIte,
        zero_mul, mul_zero, add_zero, Finset.sum_const_zero,
        Matrix.one_apply_ne (Fin.succ_ne_zero k)]
    | succ l =>
      simp only [shenNeumannEigenMatrix_zero_succ, zero_mul, zero_add,
        shenNeumannMass_zero_right hL, Fin.val_succ, Nat.succ_ne_zero, ↓reduceIte, mul_zero]
      simpa only [Matrix.mul_apply, Matrix.transpose_apply, shenSubMass, Matrix.of_apply,
        shenNeumannEigenMatrix, Fin.cases_succ, Matrix.one_apply, Fin.succ_inj] using
        congr_fun₂ hsub k l

/-- Invertibility (`IsUnit`) of `shenNeumannEigenMatrix L m` for `0 < L`. -/
theorem isUnit_shenNeumannEigenMatrix {L : ℝ} (hL : 0 < L) (m : ℕ) :
    IsUnit (shenNeumannEigenMatrix L m) := by
  have hleft := transpose_shenNeumannEigenMatrix_mul_mass_mul hL m
  exact ⟨⟨shenNeumannEigenMatrix L m,
    (shenNeumannEigenMatrix L m).transpose * shenNeumannMass L (m + 1),
    mul_eq_one_comm.mp hleft, hleft⟩, rfl⟩

/-- Explicit mass-adjoint inverse formula `P⁻¹ = Pᵀ * M` for `0 < L`. -/
theorem inv_shenNeumannEigenMatrix {L : ℝ} (hL : 0 < L) (m : ℕ) :
    (shenNeumannEigenMatrix L m)⁻¹ =
      (shenNeumannEigenMatrix L m).transpose * shenNeumannMass L (m + 1) :=
  Matrix.inv_eq_left_inv (transpose_shenNeumannEigenMatrix_mul_mass_mul hL m)

/-- Explicit dual-basis inverse formula `(M * P)⁻¹ = Pᵀ` for `0 < L`. -/
theorem inv_shenNeumannMass_mul_eigenMatrix {L : ℝ} (hL : 0 < L) (m : ℕ) :
    (shenNeumannMass L (m + 1) * shenNeumannEigenMatrix L m)⁻¹ =
      (shenNeumannEigenMatrix L m).transpose :=
  Matrix.inv_eq_left_inv (by
    rw [← Matrix.mul_assoc]; exact transpose_shenNeumannEigenMatrix_mul_mass_mul hL m)

/-- **Simultaneous stiffness congruence diagonalization**: for `0 < L`,
`Pᵀ * S * P = Matrix.diagonal (shenNeumannEigenvalues L m)`. -/
theorem transpose_shenNeumannEigenMatrix_mul_stiff_mul {L : ℝ} (hL : 0 < L) (m : ℕ) :
    (shenNeumannEigenMatrix L m).transpose * shenNeumannStiff L (m + 1) *
        shenNeumannEigenMatrix L m = Matrix.diagonal (shenNeumannEigenvalues L m) := by
  have hsub := transpose_shenSubEigenMatrix_mul_stiff_mul hL m
  conv_lhs => rw [← (isDiag_shenNeumannStiff hL (m + 1)).diagonal_diag]
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply, Matrix.diag_apply,
    Fin.sum_univ_succ]
  cases i using Fin.cases with
  | zero =>
    cases j using Fin.cases <;>
      simp [shenNeumannEigenMatrix_zero_succ, shenNeumannEigenMatrix_succ_zero,
        shenNeumannStiff_zero_zero, shenNeumannEigenvalues_zero]
  | succ k =>
    cases j using Fin.cases with
    | zero =>
      simp [shenNeumannEigenMatrix_zero_succ, shenNeumannEigenMatrix_succ_zero,
        shenNeumannStiff_zero_zero]
    | succ l =>
      simp only [shenNeumannEigenMatrix_zero_succ, zero_mul, zero_add,
        Fin.succ_ne_zero, (Fin.succ_ne_zero _).symm, ↓reduceIte, mul_zero, Fin.succ_inj]
      simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply,
        shenNeumannEigenMatrix, Matrix.of_apply, shenNeumannEigenvalues, Fin.cases_succ] using
        congr_fun₂ hsub k l

/-- **Similarity diagonalization of `M⁻¹ * S`**: for `0 < L`,
`P⁻¹ * (M⁻¹ * S) * P = Matrix.diagonal (shenNeumannEigenvalues L m)`. -/
theorem inv_shenNeumannEigenMatrix_mul_inv_mass_mul_stiff_mul {L : ℝ} (hL : 0 < L) (m : ℕ) :
    (shenNeumannEigenMatrix L m)⁻¹ *
        ((shenNeumannMass L (m + 1))⁻¹ * shenNeumannStiff L (m + 1)) *
        shenNeumannEigenMatrix L m = Matrix.diagonal (shenNeumannEigenvalues L m) := by
  have hM_det : IsUnit (shenNeumannMass L (m + 1)).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_shenNeumannMass hL (m + 1))
  calc
    (shenNeumannEigenMatrix L m)⁻¹ *
        ((shenNeumannMass L (m + 1))⁻¹ * shenNeumannStiff L (m + 1)) * shenNeumannEigenMatrix L m
      = (shenNeumannEigenMatrix L m).transpose *
          (shenNeumannMass L (m + 1) * (shenNeumannMass L (m + 1))⁻¹) *
          shenNeumannStiff L (m + 1) * shenNeumannEigenMatrix L m := by
        rw [inv_shenNeumannEigenMatrix hL m]; simp only [Matrix.mul_assoc]
    _ = (shenNeumannEigenMatrix L m).transpose * shenNeumannStiff L (m + 1) *
          shenNeumannEigenMatrix L m := by rw [Matrix.mul_nonsing_inv _ hM_det, Matrix.mul_one]
    _ = Matrix.diagonal (shenNeumannEigenvalues L m) :=
        transpose_shenNeumannEigenMatrix_mul_stiff_mul hL m

section SylvesterCongruence

variable {ι₁ ι₂ ι : Type*} [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
  [Fintype ι] [DecidableEq ι]

/-- **Anisotropic 2D tensor-product mass congruence identity**: if `P₁ᵀ * M₁ * P₁ = 1` and
`P₂ᵀ * M₂ * P₂ = 1`, then `P₁ᵀ * (M₁ * (P₁ * U * P₂ᵀ) * M₂) * P₂ = U`. -/
theorem transpose_mul_mass_sandwich_rect_eq {M₁ P₁ : Matrix ι₁ ι₁ ℝ} {M₂ P₂ : Matrix ι₂ ι₂ ℝ}
    (hM₁ : P₁.transpose * M₁ * P₁ = 1) (hM₂ : P₂.transpose * M₂ * P₂ = 1) (U : Matrix ι₁ ι₂ ℝ) :
    P₁.transpose * (M₁ * (P₁ * U * P₂.transpose) * M₂) * P₂ = U := by
  calc
    P₁.transpose * (M₁ * (P₁ * U * P₂.transpose) * M₂) * P₂
      = (P₁.transpose * M₁ * P₁) * U * (P₂.transpose * M₂ * P₂) := by simp only [Matrix.mul_assoc]
    _ = U := by rw [hM₁, hM₂, Matrix.one_mul, Matrix.mul_one]

/-- **Anisotropic 2D tensor-product Sylvester congruence diagonalization**: if `P₁ᵀ * M₁ * P₁ = 1`,
`P₂ᵀ * M₂ * P₂ = 1`, `P₁ᵀ * S₁ * P₁ = Matrix.diagonal eig₁`, and
`P₂ᵀ * S₂ * P₂ = Matrix.diagonal eig₂`, then congruence transforms the generalized 2D Sylvester
operator `S₁ * (P₁ * U * P₂ᵀ) * M₂ + M₁ * (P₁ * U * P₂ᵀ) * S₂` into Hadamard multiplication by
`eig₁ k + eig₂ l`. -/
theorem transpose_mul_sylvester_sandwich_rect_eq
    {M₁ S₁ P₁ : Matrix ι₁ ι₁ ℝ} {M₂ S₂ P₂ : Matrix ι₂ ι₂ ℝ} {eig₁ : ι₁ → ℝ} {eig₂ : ι₂ → ℝ}
    (hM₁ : P₁.transpose * M₁ * P₁ = 1) (hM₂ : P₂.transpose * M₂ * P₂ = 1)
    (hS₁ : P₁.transpose * S₁ * P₁ = Matrix.diagonal eig₁)
    (hS₂ : P₂.transpose * S₂ * P₂ = Matrix.diagonal eig₂) (U : Matrix ι₁ ι₂ ℝ) :
    P₁.transpose * (S₁ * (P₁ * U * P₂.transpose) * M₂ + M₁ * (P₁ * U * P₂.transpose) * S₂) * P₂ =
      Matrix.of fun k l ↦ (eig₁ k + eig₂ l) * U k l := by
  have h1 : P₁.transpose * (S₁ * (P₁ * U * P₂.transpose) * M₂) * P₂ = Matrix.diagonal eig₁ * U := by
    calc
      P₁.transpose * (S₁ * (P₁ * U * P₂.transpose) * M₂) * P₂
        = (P₁.transpose * S₁ * P₁) * U * (P₂.transpose * M₂ * P₂) := by simp only [Matrix.mul_assoc]
      _ = Matrix.diagonal eig₁ * U := by rw [hS₁, hM₂, Matrix.mul_one]
  have h2 : P₁.transpose * (M₁ * (P₁ * U * P₂.transpose) * S₂) * P₂ = U * Matrix.diagonal eig₂ := by
    calc
      P₁.transpose * (M₁ * (P₁ * U * P₂.transpose) * S₂) * P₂
        = (P₁.transpose * M₁ * P₁) * U * (P₂.transpose * S₂ * P₂) := by simp only [Matrix.mul_assoc]
      _ = U * Matrix.diagonal eig₂ := by rw [hM₁, hS₂, Matrix.one_mul]
  rw [Matrix.mul_add, Matrix.add_mul, h1, h2]; ext k l
  simp only [Matrix.add_apply, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.of_apply]; ring

/-- **2D tensor-product mass congruence identity**: if `Pᵀ * M * P = 1`, then
`Pᵀ * (M * (P * U * Pᵀ) * M) * P = U`. -/
theorem transpose_mul_mass_sandwich_eq {M P : Matrix ι ι ℝ}
    (hM : P.transpose * M * P = 1) (U : Matrix ι ι ℝ) :
    P.transpose * (M * (P * U * P.transpose) * M) * P = U :=
  transpose_mul_mass_sandwich_rect_eq hM hM U

/-- **2D tensor-product Sylvester congruence diagonalization**: if `Pᵀ * M * P = 1` and
`Pᵀ * S * P = Matrix.diagonal eig`, then
`Pᵀ * (S * (P * U * Pᵀ) * M + M * (P * U * Pᵀ) * S) * P =
  Matrix.of fun k l ↦ (eig k + eig l) * U k l`. -/
theorem transpose_mul_sylvester_sandwich_eq {M S P : Matrix ι ι ℝ} {eig : ι → ℝ}
    (hM : P.transpose * M * P = 1) (hS : P.transpose * S * P = Matrix.diagonal eig)
    (U : Matrix ι ι ℝ) :
    P.transpose * (S * (P * U * P.transpose) * M + M * (P * U * P.transpose) * S) * P =
      Matrix.of fun k l ↦ (eig k + eig l) * U k l :=
  transpose_mul_sylvester_sandwich_rect_eq hM hM hS hS U

/-- Concrete 2D Shen–Legendre mass-sandwich decoupling on `[0, L₁] × [0, L₂]`. -/
theorem shenNeumann_mass_sandwich_eq {L₁ L₂ : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) {m₁ m₂ : ℕ}
    (U : Matrix (Fin (m₁ + 1)) (Fin (m₂ + 1)) ℝ) :
    (shenNeumannEigenMatrix L₁ m₁).transpose *
        (shenNeumannMass L₁ (m₁ + 1) *
          (shenNeumannEigenMatrix L₁ m₁ * U * (shenNeumannEigenMatrix L₂ m₂).transpose) *
          shenNeumannMass L₂ (m₂ + 1)) * shenNeumannEigenMatrix L₂ m₂ = U :=
  transpose_mul_mass_sandwich_rect_eq
    (transpose_shenNeumannEigenMatrix_mul_mass_mul hL₁ m₁)
    (transpose_shenNeumannEigenMatrix_mul_mass_mul hL₂ m₂) U

/-- Concrete 2D Shen–Legendre Sylvester congruence diagonalization on `[0, L₁] × [0, L₂]`. -/
theorem shenNeumann_sylvester_sandwich_eq {L₁ L₂ : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) {m₁ m₂ : ℕ}
    (U : Matrix (Fin (m₁ + 1)) (Fin (m₂ + 1)) ℝ) :
    (shenNeumannEigenMatrix L₁ m₁).transpose *
        (shenNeumannStiff L₁ (m₁ + 1) *
          (shenNeumannEigenMatrix L₁ m₁ * U * (shenNeumannEigenMatrix L₂ m₂).transpose) *
          shenNeumannMass L₂ (m₂ + 1) +
        shenNeumannMass L₁ (m₁ + 1) *
          (shenNeumannEigenMatrix L₁ m₁ * U * (shenNeumannEigenMatrix L₂ m₂).transpose) *
          shenNeumannStiff L₂ (m₂ + 1)) * shenNeumannEigenMatrix L₂ m₂ =
      Matrix.of fun k l ↦
        (shenNeumannEigenvalues L₁ m₁ k + shenNeumannEigenvalues L₂ m₂ l) * U k l :=
  transpose_mul_sylvester_sandwich_rect_eq
    (transpose_shenNeumannEigenMatrix_mul_mass_mul hL₁ m₁)
    (transpose_shenNeumannEigenMatrix_mul_mass_mul hL₂ m₂)
    (transpose_shenNeumannEigenMatrix_mul_stiff_mul hL₁ m₁)
    (transpose_shenNeumannEigenMatrix_mul_stiff_mul hL₂ m₂) U

end SylvesterCongruence

end Approximation

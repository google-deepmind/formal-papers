/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.ODE.RouthHurwitz
public import PaperLib.Dynamics.DiscreteStability.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic

import PaperLib.LinearAlgebra.Charpoly.FaddeevLeVerrier
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import TauCeti.LinearAlgebra.Matrix.Charpoly.Newton

/-!
# Cubic Bifurcation Polynomial, Second Trace, and Periodic-Orbit Jacobians

This module establishes algebraic identities, iterated-orbit Jacobian formulas, and codimension-one
and codimension-two bifurcation loci for `3 × 3` matrices and discrete-time maps on `Fin n → ℝ`,
extending `PaperLib.Analysis.ODE.RouthHurwitz` and
`PaperLib.Dynamics.DiscreteStability.Basic`:

1. **Second trace, Cayley–Hamilton, and Vieta relations (`Matrix`)**:
   `Matrix.two_mul_principalMinorSum_two`, `Matrix.principalMinorSum_two_eq_half_trace_sq_sub`,
   `Matrix.cayley_hamilton_fin_three`, `Matrix.cayley_hamilton_inv_fin_three`,
   `Matrix.trace_adjugate_fin_three`, `Matrix.principalMinorSum_two_eq_det_mul_trace_inv`,
   `Matrix.exists_charpoly_roots_fin_three`, and `Matrix.vieta_fin_three`.
2. **Iterated orbit Jacobian product and shift invariance (`Dynamics`)**:
   `Dynamics.orbitJacobianProd`, `Dynamics.orbitJacobianProd_zero`,
   `Dynamics.orbitJacobianProd_succ`, `Dynamics.hasFDerivAt_iterate`,
   `Dynamics.jacobianMatrix_iterate`, and `Dynamics.charpoly_orbitJacobianProd_shift`.
3. **Cubic bifurcation polynomial and codimension-one/two loci (`Polynomial`, `Matrix`)**:
   `Polynomial.cubicBifPoly`, `Polynomial.natDegree_cubicBifPoly`, `Polynomial.cubicBifPoly_monic`,
   `Matrix.charpoly_fin_three_eq_cubicBifPoly`, Saddle–Node (`SN`), Period-Doubling (`PD`),
   Neimark–Sacker (`NS`), resonances `R1`–`R4`, Saddle–Node Flip (`SNf`), and the
   double-multiplier curve with cusp `r ^ 3 = d` and tangencies at `R1`/`R2`.

## Main declarations

* `Matrix.two_mul_principalMinorSum_two`, `Matrix.principalMinorSum_two_eq_half_trace_sq_sub`,
  `Matrix.cayley_hamilton_fin_three`, `Matrix.cayley_hamilton_inv_fin_three`,
  `Matrix.trace_adjugate_fin_three`, `Matrix.principalMinorSum_two_eq_det_mul_trace_inv`,
  `Matrix.exists_charpoly_roots_fin_three`, `Matrix.vieta_fin_three`.
* `Dynamics.orbitJacobianProd`, `Dynamics.orbitJacobianProd_zero`,
  `Dynamics.orbitJacobianProd_succ`, `Dynamics.hasFDerivAt_iterate`,
  `Dynamics.jacobianMatrix_iterate`, `Dynamics.charpoly_orbitJacobianProd_shift`.
* `Polynomial.cubicBifPoly`, `Polynomial.cubicBifPoly_def`, `Polynomial.natDegree_cubicBifPoly`,
  `Polynomial.cubicBifPoly_monic`, `Polynomial.eval_cubicBifPoly`, `Polynomial.aeval_cubicBifPoly`,
  `Polynomial.cubicBifPoly_factor_of_isRoot`, `Matrix.charpoly_fin_three_eq_cubicBifPoly`,
  `Polynomial.cubicBifPoly_isRoot_one_iff`, `Polynomial.cubicBifPoly_isRoot_neg_one_iff`,
  `Polynomial.eval_cubicBifPoly_det`, `Polynomial.cubicBifPoly_neimarkSacker_factor`,
  `Polynomial.cubicBifPoly_neimarkSacker_of_angle`, `Polynomial.neimarkSacker_quadratic_iff_sq`,
  `Polynomial.cubicBifPoly_neimarkSacker_exists_angle`, `Polynomial.cubicBifPoly_r1_iff`,
  `Polynomial.cubicBifPoly_r2_iff`, `Polynomial.cubicBifPoly_r3`, `Polynomial.cubicBifPoly_r4`,
  `Polynomial.cubicBifPoly_snf_iff`, `Polynomial.cubicBifPoly_doubleRoot_factor`,
  `Polynomial.cubicBifPoly_doubleRoot_deriv`.

## References

* Amanda E Hampton, James D Meiss, *Visualizing Attractors of the Three-Dimensional Generalized
  H\'{e}non Map*, arXiv:2206.07855 (2022) (source licensed under CC0 1.0).
-/

public section

open Matrix Polynomial Filter
open scoped Topology Matrix

/-! ### Section 1: Second Trace, Cayley–Hamilton, and Vieta Relations -/

namespace Matrix

section SecondTraceAndCayleyHamilton

variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]

/-- **Universal second-trace identity**: over any commutative ring `R`, twice the order-`2`
principal minor sum of `A` equals `A.trace ^ 2 - (A ^ 2).trace`. -/
private theorem two_mul_principalMinorSum_two (A : Matrix ι ι R) :
    2 * A.principalMinorSum 2 = A.trace ^ 2 - (A ^ 2).trace := by
  have hnewt := A.mul_coeff_charpolyRev_eq_neg_sum 2
  have hc1 : A.charpolyRev.coeff 1 = -A.trace := by
    rw [coeff_charpolyRev_eq_neg_one_pow_mul_principalMinorSum, pow_one, neg_one_mul,
      principalMinorSum_one]
  have hc2 : A.charpolyRev.coeff 2 = A.principalMinorSum 2 := by
    rw [coeff_charpolyRev_eq_neg_one_pow_mul_principalMinorSum]
    norm_num
  rw [Finset.sum_range_succ, Finset.sum_range_one, coeff_charpolyRev_zero, hc1, hc2,
    zero_add, pow_one, show (1 + 1 : ℕ) = 2 from rfl] at hnewt
  push_cast at hnewt
  linear_combination hnewt

/-- Over any field of characteristic zero, `A.principalMinorSum 2 = (A.trace ^ 2 - (A ^ 2).trace)
/ 2`. -/
theorem principalMinorSum_two_eq_half_trace_sq_sub {K : Type*} [Field K] [CharZero K]
    (A : Matrix ι ι K) :
    A.principalMinorSum 2 = (A.trace ^ 2 - (A ^ 2).trace) / 2 := by
  rw [← A.two_mul_principalMinorSum_two, mul_comm, mul_div_cancel_right₀ _ two_ne_zero]

/-- **Explicit `3 × 3` Cayley–Hamilton identity** over any commutative ring `R`:
`A ^ 3 - A.trace • A ^ 2 + A.principalMinorSum 2 • A - A.det • 1 = 0`. -/
theorem cayley_hamilton_fin_three (A : Matrix (Fin 3) (Fin 3) R) :
    A ^ 3 - A.trace • A ^ 2 + A.principalMinorSum 2 • A - A.det • (1 : Matrix (Fin 3) (Fin 3) R) =
      0 := by
  have hch := A.aeval_self_charpoly
  rw [A.charpoly_fin_three] at hch
  simpa only [map_sub, map_add, map_mul, map_pow, aeval_X, aeval_C, Algebra.algebraMap_eq_smul_one,
    smul_mul_assoc, one_mul] using hch

/-- **Inverse `3 × 3` Cayley–Hamilton identity**: for any `3 × 3` matrix `A` over a commutative
ring `R` with invertible determinant (`IsUnit A.det`),
`A.det • A⁻¹ ^ 3 - A.principalMinorSum 2 • A⁻¹ ^ 2 + A.trace • A⁻¹ - 1 = 0`. -/
theorem cayley_hamilton_inv_fin_three (A : Matrix (Fin 3) (Fin 3) R) (hdet : IsUnit A.det) :
    A.det • A⁻¹ ^ 3 - A.principalMinorSum 2 • A⁻¹ ^ 2 + A.trace • A⁻¹ -
        (1 : Matrix (Fin 3) (Fin 3) R) = 0 := by
  have hch := congrArg (fun M ↦ M * A⁻¹ ^ 3) A.cayley_hamilton_fin_three
  have hmul : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A hdet
  have h1 : A * A⁻¹ ^ 3 = A⁻¹ ^ 2 := by
    rw [pow_succ', ← Matrix.mul_assoc, hmul, Matrix.one_mul]
  have h2 : A ^ 2 * A⁻¹ ^ 3 = A⁻¹ := by
    rw [pow_two, Matrix.mul_assoc, h1, pow_two, ← Matrix.mul_assoc, hmul, Matrix.one_mul]
  have h3 : A ^ 3 * A⁻¹ ^ 3 = 1 := by
    rw [pow_succ', Matrix.mul_assoc, h2, hmul]
  simp only [Matrix.sub_mul, Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul,
    Matrix.zero_mul, h3, h2, h1] at hch
  have hneg := congrArg Neg.neg hch
  rw [neg_zero] at hneg
  simpa [sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using hneg

/-- For every `3 × 3` matrix `A` over a commutative ring `R`, the trace of `A.adjugate` equals
`A.principalMinorSum 2`. -/
theorem trace_adjugate_fin_three (A : Matrix (Fin 3) (Fin 3) R) :
    A.adjugate.trace = A.principalMinorSum 2 := by
  rw [principalMinorSum_two_fin_three, Matrix.trace_fin_three]
  simp only [Matrix.adjugate_apply, Matrix.det_fin_three, Matrix.updateRow_apply,
    Pi.single_apply]
  simp [Fin.ext_iff]
  ring

/-- For an invertible `3 × 3` matrix `A` over a commutative ring `R`,
`A.principalMinorSum 2 = A.det * A⁻¹.trace`. -/
theorem principalMinorSum_two_eq_det_mul_trace_inv (A : Matrix (Fin 3) (Fin 3) R)
    (hdet : IsUnit A.det) :
    A.principalMinorSum 2 = A.det * A⁻¹.trace := by
  have hadj : A.adjugate = A.det • A⁻¹ := by
    rw [Matrix.inv_def, smul_smul, Ring.mul_inverse_cancel _ hdet, one_smul]
  rw [← trace_adjugate_fin_three, hadj, Matrix.trace_smul, smul_eq_mul]

/-- Splitting of the complexified characteristic polynomial of any `3 × 3` real matrix into three
linear factors `(X - C μ₁) * (X - C μ₂) * (X - C μ₃)`. -/
theorem exists_charpoly_roots_fin_three (M : Matrix (Fin 3) (Fin 3) ℝ) :
    ∃ μ₁ μ₂ μ₃ : ℂ,
      M.charpoly.map (algebraMap ℝ ℂ) = (X - C μ₁) * (X - C μ₂) * (X - C μ₃) := by
  let P : ℂ[X] := M.charpoly.map (algebraMap ℝ ℂ)
  have hsplits : P.Splits := IsAlgClosed.splits P
  have hdeg : P.natDegree = 3 := by
    rw [Polynomial.natDegree_map_eq_of_injective (algebraMap ℝ ℂ).injective,
      Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  have hcard : P.roots.card = 3 := by rw [← hdeg, hsplits.natDegree_eq_card_roots]
  obtain ⟨μ₁, μ₂, μ₃, hroots⟩ := Multiset.card_eq_three.mp hcard
  refine ⟨μ₁, μ₂, μ₃, ?_⟩
  have hprod := hsplits.eq_prod_roots_of_monic (M.charpoly_monic.map (algebraMap ℝ ℂ))
  rw [hroots] at hprod
  simpa [mul_assoc] using hprod

/-- **Vieta symmetric-polynomial identities** for a `3 × 3` matrix `M` over a commutative ring `R`
whose characteristic polynomial splits as `(X - C μ₁) * (X - C μ₂) * (X - C μ₃)` over an
algebra `S`: `t = μ₁ + μ₂ + μ₃`, `s = μ₁ μ₂ + μ₁ μ₃ + μ₂ μ₃`, and `d = μ₁ μ₂ μ₃`. -/
theorem vieta_fin_three {S : Type*} [CommRing S] [Algebra R S]
    (M : Matrix (Fin 3) (Fin 3) R) {μ₁ μ₂ μ₃ : S}
    (hfac : M.charpoly.map (algebraMap R S) = (X - C μ₁) * (X - C μ₂) * (X - C μ₃)) :
    algebraMap R S M.trace = μ₁ + μ₂ + μ₃ ∧
    algebraMap R S (M.principalMinorSum 2) = μ₁ * μ₂ + μ₁ * μ₃ + μ₂ * μ₃ ∧
    algebraMap R S M.det = μ₁ * μ₂ * μ₃ := by
  have hch : M.charpoly.map (algebraMap R S) =
      X ^ 3 - C (algebraMap R S M.trace) * X ^ 2 +
        C (algebraMap R S (M.principalMinorSum 2)) * X - C (algebraMap R S M.det) := by
    rw [M.charpoly_fin_three]
    simp only [Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
      Polynomial.map_X, Polynomial.map_C]
  have hprod : (X - C μ₁) * (X - C μ₂) * (X - C μ₃) =
      X ^ 3 - C (μ₁ + μ₂ + μ₃) * X ^ 2 + C (μ₁ * μ₂ + μ₁ * μ₃ + μ₂ * μ₃) * X -
        C (μ₁ * μ₂ * μ₃) := by
    simp only [map_add, map_mul]; ring
  rw [hch, hprod] at hfac
  have hc2 := congrArg (fun p : S[X] ↦ p.coeff 2) hfac
  have hc1 := congrArg (fun p : S[X] ↦ p.coeff 1) hfac
  have hc0 := congrArg (fun p : S[X] ↦ p.coeff 0) hfac
  simp only [coeff_sub, coeff_add, coeff_C_mul, coeff_X_pow, coeff_C, coeff_X] at hc2 hc1 hc0
  norm_num at hc2 hc1 hc0
  exact ⟨by linear_combination -hc2, hc1, hc0⟩

end SecondTraceAndCayleyHamilton

end Matrix

/-! ### Section 2: Iterated Orbit Jacobian and Cyclic Spectral Invariance -/

namespace Dynamics

section OrbitJacobian

/-- Ordered Jacobian product `Df(f^[p-1](x₀)) ⋯ Df(f(x₀)) Df(x₀)` along a `p`-step orbit. -/
noncomputable def orbitJacobianProd {n : ℕ} (f : (Fin n → ℝ) → (Fin n → ℝ)) (x₀ : Fin n → ℝ) :
    ℕ → Matrix (Fin n) (Fin n) ℝ
  | 0 => 1
  | p + 1 => jacobianMatrix f (f^[p] x₀) * orbitJacobianProd f x₀ p

/-- Definitional unfolding of `Dynamics.orbitJacobianProd` at `0`. -/
@[simp, grind =]
theorem orbitJacobianProd_zero {n : ℕ} (f : (Fin n → ℝ) → (Fin n → ℝ)) (x₀ : Fin n → ℝ) :
    orbitJacobianProd f x₀ 0 = 1 := by
  rw [orbitJacobianProd]

/-- Definitional unfolding of `Dynamics.orbitJacobianProd` at `p + 1`. -/
@[simp, grind =]
theorem orbitJacobianProd_succ {n : ℕ} (f : (Fin n → ℝ) → (Fin n → ℝ)) (x₀ : Fin n → ℝ)
    (p : ℕ) :
    orbitJacobianProd f x₀ (p + 1) = jacobianMatrix f (f^[p] x₀) * orbitJacobianProd f x₀ p := by
  rw [orbitJacobianProd]

/-- Chain rule for `f^[p]` along a forward orbit `k ↦ f^[k] x₀`. -/
theorem hasFDerivAt_iterate {n : ℕ} {f : (Fin n → ℝ) → (Fin n → ℝ)} {x₀ : Fin n → ℝ}
    (p : ℕ) (hf : ∀ k < p, DifferentiableAt ℝ f (f^[k] x₀)) :
    HasFDerivAt (f^[p]) (Matrix.toLin' (orbitJacobianProd f x₀ p)).toContinuousLinearMap x₀ := by
  induction p with
  | zero =>
    have hid : (Matrix.toLin' (orbitJacobianProd f x₀ 0)).toContinuousLinearMap =
        ContinuousLinearMap.id ℝ (Fin n → ℝ) := by
      ext v i; simp
    rw [hid]
    exact hasFDerivAt_id x₀
  | succ p ih =>
    have ih' := ih fun k hk ↦ hf k (Nat.lt_succ_of_lt hk)
    have hfp : HasFDerivAt f
        (Matrix.toLin' (jacobianMatrix f (f^[p] x₀))).toContinuousLinearMap (f^[p] x₀) := by
      have hd := (hf p (Nat.lt_succ_self p)).hasFDerivAt
      have hlin : fderiv ℝ f (f^[p] x₀) =
          (Matrix.toLin' (jacobianMatrix f (f^[p] x₀))).toContinuousLinearMap := by
        ext v i
        have := congrArg (fun L : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) ↦ L v i)
          (toLin'_jacobianMatrix f (f^[p] x₀))
        simpa using this.symm
      rwa [← hlin]
    have hlin : (Matrix.toLin' (orbitJacobianProd f x₀ (p + 1))).toContinuousLinearMap =
        (Matrix.toLin' (jacobianMatrix f (f^[p] x₀))).toContinuousLinearMap.comp
          (Matrix.toLin' (orbitJacobianProd f x₀ p)).toContinuousLinearMap := by
      ext v i; simp [orbitJacobianProd_succ]
    rw [show f^[p + 1] = fun x ↦ f (f^[p] x) from funext fun x ↦ Function.iterate_succ_apply' f p x,
      hlin]
    exact hfp.comp x₀ ih'

/-- Coordinate Jacobian of the `p`-th iterate equals `orbitJacobianProd f x₀ p`. -/
theorem jacobianMatrix_iterate {n : ℕ} {f : (Fin n → ℝ) → (Fin n → ℝ)} {x₀ : Fin n → ℝ}
    (p : ℕ) (hf : ∀ k < p, DifferentiableAt ℝ f (f^[k] x₀)) :
    jacobianMatrix (f^[p]) x₀ = orbitJacobianProd f x₀ p :=
  jacobianMatrix_eq_of_hasFDerivAt (hasFDerivAt_iterate p hf)

/-- Shifting along a periodic orbit preserves the characteristic polynomial of the period-`p`
Jacobian product (when `p ≥ 1` and `f^[p] x₀ = x₀`). -/
theorem charpoly_orbitJacobianProd_shift {n : ℕ} {f : (Fin n → ℝ) → (Fin n → ℝ)}
    {x₀ : Fin n → ℝ} {p : ℕ} (hp : 0 < p) (hper : f^[p] x₀ = x₀) :
    (orbitJacobianProd f (f x₀) p).charpoly = (orbitJacobianProd f x₀ p).charpoly := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
  have hrec : ∀ k : ℕ, orbitJacobianProd f (f x₀) k * jacobianMatrix f x₀ =
      jacobianMatrix f (f^[k] x₀) * orbitJacobianProd f x₀ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      calc orbitJacobianProd f (f x₀) (k + 1) * jacobianMatrix f x₀
          = jacobianMatrix f (f^[k] (f x₀)) *
              (orbitJacobianProd f (f x₀) k * jacobianMatrix f x₀) := by
            rw [orbitJacobianProd_succ, Matrix.mul_assoc]
        _ = jacobianMatrix f (f^[k + 1] x₀) *
              (jacobianMatrix f (f^[k] x₀) * orbitJacobianProd f x₀ k) := by
            rw [ih, ← Function.iterate_succ_apply f k x₀]
        _ = jacobianMatrix f (f^[k + 1] x₀) * orbitJacobianProd f x₀ (k + 1) := rfl
  have h2 : orbitJacobianProd f (f x₀) (m + 1) =
      jacobianMatrix f (f^[m + 1] x₀) * orbitJacobianProd f (f x₀) m := by
    rw [orbitJacobianProd_succ, ← Function.iterate_succ_apply f m x₀]
  rw [h2, hper, Matrix.charpoly_mul_comm, hrec m, ← orbitJacobianProd_succ]

end OrbitJacobian

end Dynamics

/-! ### Section 3: Cubic Bifurcation Polynomial and Loci -/

namespace Polynomial

section CubicBifPoly

variable {R : Type*} [CommRing R]

/-- The monic cubic bifurcation polynomial `X ^ 3 - C t * X ^ 2 + C s * X - C d`. -/
noncomputable def cubicBifPoly (t s d : R) : R[X] :=
  X ^ 3 - C t * X ^ 2 + C s * X - C d

/-- Definitional unfolding of `Polynomial.cubicBifPoly`. -/
theorem cubicBifPoly_def (t s d : R) :
    cubicBifPoly t s d = X ^ 3 - C t * X ^ 2 + C s * X - C d := by
  rw [cubicBifPoly]

private lemma cubicBifPoly_eq_X_pow_add (t s d : R) :
    cubicBifPoly t s d = X ^ 3 + (C (-t) * X ^ 2 + C s * X + C (-d)) := by
  rw [cubicBifPoly_def]; simp only [map_neg]; ring

/-- Over any nontrivial commutative ring `R`, `Polynomial.cubicBifPoly t s d` has degree `3`. -/
theorem natDegree_cubicBifPoly [Nontrivial R] (t s d : R) :
    (cubicBifPoly t s d).natDegree = 3 := by
  rw [cubicBifPoly_eq_X_pow_add]
  have hlow : (C (-t) * X ^ 2 + C s * X + C (-d) : R[X]).natDegree <
      (X ^ 3 : R[X]).natDegree := by
    rw [natDegree_X_pow]; compute_degree!
  rw [natDegree_add_eq_left_of_natDegree_lt hlow, natDegree_X_pow]

/-- Monicity of `Polynomial.cubicBifPoly`. -/
theorem cubicBifPoly_monic (t s d : R) : (cubicBifPoly t s d).Monic := by
  nontriviality R
  rw [cubicBifPoly_eq_X_pow_add]
  have hdeg : (C (-t) * X ^ 2 + C s * X + C (-d) : R[X]).degree < (X ^ 3 : R[X]).degree := by
    rw [degree_X_pow]; compute_degree!
  exact (monic_X_pow 3).add_of_left hdeg

/-- Evaluation of `Polynomial.cubicBifPoly` in `R`. -/
@[simp, grind =]
theorem eval_cubicBifPoly (t s d r : R) :
    (cubicBifPoly t s d).eval r = r ^ 3 - t * r ^ 2 + s * r - d := by
  rw [cubicBifPoly_def]
  simp only [eval_sub, eval_add, eval_mul, eval_pow, eval_X, eval_C]

/-- Algebra evaluation of `Polynomial.cubicBifPoly` in an `R`-algebra `S`. -/
@[simp, grind =]
theorem aeval_cubicBifPoly {S : Type*} [CommRing S] [Algebra R S] (t s d : R) (z : S) :
    aeval z (cubicBifPoly t s d) =
      z ^ 3 - algebraMap R S t * z ^ 2 + algebraMap R S s * z - algebraMap R S d := by
  rw [cubicBifPoly_def]
  simp only [map_sub, map_add, map_mul, map_pow, aeval_X, aeval_C]

/-- Factorization of `cubicBifPoly t s d` modulo any root `r : R`. -/
theorem cubicBifPoly_factor_of_isRoot {t s d r : R} (hr : (cubicBifPoly t s d).IsRoot r) :
    cubicBifPoly t s d = (X - C r) * (X ^ 2 + C (r - t) * X + C (r ^ 2 - t * r + s)) := by
  rw [IsRoot.def, eval_cubicBifPoly] at hr
  have hd : d = r ^ 3 - t * r ^ 2 + s * r := by linear_combination -hr
  rw [cubicBifPoly_def, hd]
  simp only [map_sub, map_add, map_mul, map_pow]
  ring

end CubicBifPoly

end Polynomial

namespace Matrix

/-- Characteristic polynomial of any `3 × 3` matrix expressed as `Polynomial.cubicBifPoly`. -/
theorem charpoly_fin_three_eq_cubicBifPoly {R : Type*} [CommRing R] (M : Matrix (Fin 3) (Fin 3) R) :
    M.charpoly = Polynomial.cubicBifPoly M.trace (M.principalMinorSum 2) M.det := by
  rw [M.charpoly_fin_three, Polynomial.cubicBifPoly_def]

end Matrix

namespace Polynomial

section BifurcationLoci

private lemma eq_cubicBifPoly_coeff_iff {R : Type*} [CommRing R] (t s d t₀ s₀ : R) :
    cubicBifPoly t s d = X ^ 3 - C t₀ * X ^ 2 + C s₀ * X - C d ↔ t = t₀ ∧ s = s₀ := by
  rw [cubicBifPoly_def]
  constructor
  · intro h
    have hc2 := congrArg (fun p : R[X] ↦ p.coeff 2) h
    have hc1 := congrArg (fun p : R[X] ↦ p.coeff 1) h
    simp only [coeff_sub, coeff_add, coeff_C_mul, coeff_X_pow, coeff_C, coeff_X] at hc2 hc1
    norm_num at hc2 hc1
    exact ⟨hc2, hc1⟩
  · rintro ⟨rfl, rfl⟩; rfl

/-- **Saddle–Node (SN) condition**: `1` is a root of `cubicBifPoly t s d` iff `s = t + d - 1`. -/
theorem cubicBifPoly_isRoot_one_iff {R : Type*} [CommRing R] (t s d : R) :
    (cubicBifPoly t s d).IsRoot 1 ↔ s = t + d - 1 := by
  rw [IsRoot.def, eval_cubicBifPoly]
  constructor <;> intro h <;> linear_combination h

/-- **Period-Doubling (PD) condition**: `-1` is a root of `cubicBifPoly t s d` iff
`s = -t - d - 1`. -/
theorem cubicBifPoly_isRoot_neg_one_iff {R : Type*} [CommRing R] (t s d : R) :
    (cubicBifPoly t s d).IsRoot (-1) ↔ s = -t - d - 1 := by
  rw [IsRoot.def, eval_cubicBifPoly]
  constructor <;> intro h <;> linear_combination -h

/-- Evaluation of `cubicBifPoly t s d` at `d`: `p(d) = d * (d ^ 2 - t * d + s - 1)`. -/
theorem eval_cubicBifPoly_det {R : Type*} [CommRing R] (t s d : R) :
    (cubicBifPoly t s d).eval d = d * (d ^ 2 - t * d + s - 1) := by
  rw [eval_cubicBifPoly]; ring

/-- **Neimark–Sacker (NS) factorization**: along `s = d * (t - d) + 1`,
`cubicBifPoly t s d = (X - C d) * (X ^ 2 - C (t - d) * X + 1)`. -/
theorem cubicBifPoly_neimarkSacker_factor {R : Type*} [CommRing R] {t s d : R}
    (hns : s = d * (t - d) + 1) :
    cubicBifPoly t s d = (X - C d) * (X ^ 2 - C (t - d) * X + 1) := by
  rw [cubicBifPoly_def, hns]
  simp only [map_add, map_mul, map_sub, map_one]
  ring

/-- **Neimark–Sacker multiplier formula**: for `ω : ℝ`, if
`t = d + 2 * Real.cos (2 * π * ω)` and `s = 2 * d * Real.cos (2 * π * ω) + 1`, then
`s = d * (t - d) + 1` and `cubicBifPoly t s d` factors over `ℂ` with roots
`exp (2 * π * ω * I)`, `exp (-2 * π * ω * I)`, and `d`. -/
theorem cubicBifPoly_neimarkSacker_of_angle (d ω : ℝ) :
    let t := d + 2 * Real.cos (2 * Real.pi * ω)
    let s := 2 * d * Real.cos (2 * Real.pi * ω) + 1
    s = d * (t - d) + 1 ∧
      (cubicBifPoly t s d).map (algebraMap ℝ ℂ) =
        (X - C (d : ℂ)) * (X - C (Complex.exp (2 * Real.pi * ω * Complex.I))) *
          (X - C (Complex.exp (-2 * Real.pi * ω * Complex.I))) := by
  intro t s
  refine ⟨by dsimp [t, s]; ring, ?_⟩
  have hns : s = d * (t - d) + 1 := by dsimp [t, s]; ring
  rw [cubicBifPoly_neimarkSacker_factor hns]
  simp only [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_add, Polynomial.map_pow,
    Polynomial.map_X, Polynomial.map_C, Polynomial.map_one, Complex.coe_algebraMap]
  have hsum : Complex.exp (2 * Real.pi * ω * Complex.I) +
      Complex.exp (-2 * Real.pi * ω * Complex.I) = ((2 * Real.cos (2 * Real.pi * ω) : ℝ) : ℂ) := by
    have he1 : Complex.exp (2 * Real.pi * ω * Complex.I) =
        (Real.cos (2 * Real.pi * ω) : ℂ) + (Real.sin (2 * Real.pi * ω) : ℂ) * Complex.I := by
      simpa [mul_assoc] using Complex.exp_mul_I (2 * Real.pi * ω : ℂ)
    have he2 : Complex.exp (-2 * Real.pi * ω * Complex.I) =
        (Real.cos (2 * Real.pi * ω) : ℂ) - (Real.sin (2 * Real.pi * ω) : ℂ) * Complex.I := by
      have harg : (-2 * Real.pi * ω * Complex.I : ℂ) = (-(2 * Real.pi * ω) : ℝ) * Complex.I := by
        push_cast; ring
      rw [harg]
      simpa [Real.cos_neg, Real.sin_neg, sub_eq_add_neg] using
        Complex.exp_mul_I (-(2 * Real.pi * ω) : ℝ)
    rw [he1, he2]; push_cast; ring
  have hprod : Complex.exp (2 * Real.pi * ω * Complex.I) *
      Complex.exp (-2 * Real.pi * ω * Complex.I) = 1 := by
    rw [← Complex.exp_add]; simp
  have ht : ((t - d : ℝ) : ℂ) = ((2 * Real.cos (2 * Real.pi * ω) : ℝ) : ℂ) := by
    dsimp [t]; push_cast; ring
  rw [ht, ← hsum, show (1 : ℂ[X]) = C (1 : ℂ) from (map_one C).symm, ← hprod]
  simp only [map_add, map_mul]; ring

/-- Discriminant root equation along the Neimark–Sacker line: when `s = d * (t - d) + 1`,
`z` is a root of the quadratic factor `z ^ 2 - (t - d) * z + 1 = 0` iff
`(2 * z - (t - d)) ^ 2 = (t - d) ^ 2 - 4`. -/
theorem neimarkSacker_quadratic_iff_sq (t d : ℝ) (z : ℂ) :
    z ^ 2 - ((t - d : ℝ) : ℂ) * z + 1 = 0 ↔
      (2 * z - ((t - d : ℝ) : ℂ)) ^ 2 = ((t - d : ℝ) : ℂ) ^ 2 - 4 :=
  ⟨fun h ↦ by linear_combination 4 * h, fun h ↦ by linear_combination h / 4⟩

/-- Converse Neimark–Sacker parameterization: whenever `s = d * (t - d) + 1` and
`|t - d| ≤ 2`, there exists `ω ∈ Set.Icc 0 (1 / 2)` with `t = d + 2 * cos(2π ω)` and
`s = 2 * d * cos(2π ω) + 1` (and `ω ∈ Set.Ioo 0 (1 / 2)` when `d - 2 < t ∧ t < d + 2`). -/
theorem cubicBifPoly_neimarkSacker_exists_angle {t s d : ℝ} (hns : s = d * (t - d) + 1)
    (hb : |t - d| ≤ 2) :
    ∃ ω ∈ Set.Icc (0 : ℝ) (1 / 2),
      t = d + 2 * Real.cos (2 * Real.pi * ω) ∧ s = 2 * d * Real.cos (2 * Real.pi * ω) + 1 ∧
      (d - 2 < t ∧ t < d + 2 → ω ∈ Set.Ioo (0 : ℝ) (1 / 2)) := by
  have hc_mem : (t - d) / 2 ∈ Set.Icc (-1 : ℝ) 1 := by
    obtain ⟨hl, hu⟩ := abs_le.mp hb; exact ⟨by linarith, by linarith⟩
  let θ := Real.arccos ((t - d) / 2)
  let ω := θ / (2 * Real.pi)
  have h2π : 0 < 2 * Real.pi := by positivity
  have hcos : Real.cos (2 * Real.pi * ω) = (t - d) / 2 := by
    rw [show 2 * Real.pi * ω = θ by dsimp [ω]; field_simp [h2π.ne'],
      Real.cos_arccos hc_mem.1 hc_mem.2]
  refine ⟨ω, ⟨div_nonneg (Real.arccos_nonneg _) h2π.le, ?_⟩,
    by rw [hcos]; ring, by rw [hns, hcos]; ring, ?_⟩
  · rw [div_le_div_iff₀ h2π zero_lt_two]; linarith [Real.arccos_le_pi ((t - d) / 2)]
  · rintro ⟨hlt, hgt⟩
    refine ⟨div_pos (Real.arccos_pos.mpr (by linarith)) h2π, ?_⟩
    rw [div_lt_div_iff₀ h2π zero_lt_two]
    linarith [Real.arccos_lt_pi.mpr (by linarith : -1 < (t - d) / 2)]

/-- **Codimension-2 `R1` (`ω = 0`)**: `(t, s) = (d + 2, 2 * d + 1)` iff
`cubicBifPoly t s d = (X - 1) ^ 2 * (X - C d)`. -/
theorem cubicBifPoly_r1_iff {R : Type*} [CommRing R] (t s d : R) :
    cubicBifPoly t s d = (X - 1) ^ 2 * (X - C d) ↔ t = d + 2 ∧ s = 2 * d + 1 := by
  rw [show (X - 1) ^ 2 * (X - C d : R[X]) =
      X ^ 3 - C (d + 2) * X ^ 2 + C (2 * d + 1) * X - C d by
    simp only [map_add, map_mul, map_ofNat, map_one]; ring]
  exact eq_cubicBifPoly_coeff_iff t s d (d + 2) (2 * d + 1)

/-- **Codimension-2 `R2` (`ω = 1/2`)**: `(t, s) = (d - 2, 1 - 2 * d)` iff
`cubicBifPoly t s d = (X + 1) ^ 2 * (X - C d)`. -/
theorem cubicBifPoly_r2_iff {R : Type*} [CommRing R] (t s d : R) :
    cubicBifPoly t s d = (X + 1) ^ 2 * (X - C d) ↔ t = d - 2 ∧ s = 1 - 2 * d := by
  rw [show (X + 1) ^ 2 * (X - C d : R[X]) =
      X ^ 3 - C (d - 2) * X ^ 2 + C (1 - 2 * d) * X - C d by
    simp only [map_sub, map_mul, map_ofNat, map_one]; ring]
  exact eq_cubicBifPoly_coeff_iff t s d (d - 2) (1 - 2 * d)

/-- **Codimension-2 `R3` (`ω = 1/3`)**: `(t, s) = (d - 1, 1 - d)` gives roots
`exp (± 2π i / 3)` and `d`. -/
theorem cubicBifPoly_r3 (d : ℝ) :
    (cubicBifPoly (d - 1) (1 - d) d).map (algebraMap ℝ ℂ) =
      (X - C (d : ℂ)) * (X - C (Complex.exp (2 * Real.pi * (1 / 3 : ℝ) * Complex.I))) *
        (X - C (Complex.exp (-2 * Real.pi * (1 / 3 : ℝ) * Complex.I))) := by
  have hcos : Real.cos (2 * Real.pi * (1 / 3 : ℝ)) = -1 / 2 := by
    rw [show 2 * Real.pi * (1 / 3 : ℝ) = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
      Real.cos_pi_div_three]; ring
  have h := (cubicBifPoly_neimarkSacker_of_angle d (1 / 3)).2
  rw [hcos] at h
  convert h using 2; ring_nf

/-- **Codimension-2 `R4` (`ω = 1/4`)**: `(t, s) = (d, 1)` gives roots `± i` and `d`. -/
theorem cubicBifPoly_r4 (d : ℝ) :
    (cubicBifPoly d 1 d).map (algebraMap ℝ ℂ) =
      (X - C (d : ℂ)) * (X - C Complex.I) * (X - C (-Complex.I)) := by
  rw [cubicBifPoly_def]
  simp only [Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
    Polynomial.map_X, Polynomial.map_C, Complex.coe_algebraMap]
  have h2 : (X - C Complex.I) * (X - C (-Complex.I)) = X ^ 2 + 1 := by
    rw [map_neg]
    have hsq : C Complex.I * C Complex.I = -1 := by rw [← C_mul, Complex.I_mul_I, map_neg, map_one]
    linear_combination -hsq
  rw [mul_assoc, h2]
  push_cast
  rw [C_1]
  ring

/-- **Codimension-2 Saddle–Node Flip (`SNf`)**: `(t, s) = (-d, -1)` iff
`cubicBifPoly t s d = (X - 1) * (X + 1) * (X - C (-d))`. -/
theorem cubicBifPoly_snf_iff {R : Type*} [CommRing R] (t s d : R) :
    cubicBifPoly t s d = (X - 1) * (X + 1) * (X - C (-d)) ↔ t = -d ∧ s = -1 := by
  rw [show (X - 1) * (X + 1) * (X - C (-d) : R[X]) =
      X ^ 3 - C (-d) * X ^ 2 + C (-1) * X - C d by
    simp only [map_neg, map_one]; ring]
  exact eq_cubicBifPoly_coeff_iff t s d (-d) (-1)

/-- **Double-multiplier curve** `(DoubleEval)`: for `r ≠ 0`, `t = d / r ^ 2 + 2 * r` and
`s = 2 * d / r + r ^ 2` gives `cubicBifPoly t s d = (X - C r) ^ 2 * (X - C (d / r ^ 2))`. -/
theorem cubicBifPoly_doubleRoot_factor {K : Type*} [Field K] {d r : K} (hr : r ≠ 0) :
    cubicBifPoly (d / r ^ 2 + 2 * r) (2 * d / r + r ^ 2) d =
      (X - C r) ^ 2 * (X - C (d / r ^ 2)) := by
  have h1 : C (2 * d / r + r ^ 2) = C (2 * r * (d / r ^ 2) + r ^ 2) :=
    congrArg C (by field_simp [hr])
  have h2 : C d = C (r ^ 2 * (d / r ^ 2)) := congrArg C (by field_simp [hr])
  rw [cubicBifPoly_def, h1, h2]
  simp only [map_add, map_mul, map_pow, map_ofNat]
  ring

/-- **Derivatives, cusp, and SN/PD tangencies of the double-multiplier curve**:
for `t(r) = d / r ^ 2 + 2 * r` and `s(r) = 2 * d / r + r ^ 2` (`r ≠ 0`):
1. `t'(r) = 2 - 2 * d / r ^ 3` and `s'(r) = 2 * r - 2 * d / r ^ 2`.
2. Both derivatives vanish simultaneously iff `r ^ 3 = d`, at `(t, s) = (3 * r, 3 * r ^ 2)`.
3. At `r = 1`, `(t, s) = (d + 2, 2 * d + 1)` with `s'(1) = t'(1)`.
4. At `r = -1`, `(t, s) = (d - 2, 1 - 2 * d)` with `s'(-1) = -t'(-1)`. -/
theorem cubicBifPoly_doubleRoot_deriv (d : ℝ) :
    let t : ℝ → ℝ := fun r ↦ d / r ^ 2 + 2 * r
    let s : ℝ → ℝ := fun r ↦ 2 * d / r + r ^ 2
    (∀ r : ℝ, r ≠ 0 →
      HasDerivAt t (2 - 2 * d / r ^ 3) r ∧ HasDerivAt s (2 * r - 2 * d / r ^ 2) r) ∧
    (∀ r : ℝ, r ≠ 0 →
      ((2 - 2 * d / r ^ 3 = 0 ∧ 2 * r - 2 * d / r ^ 2 = 0) ↔ r ^ 3 = d) ∧
      (r ^ 3 = d → t r = 3 * r ∧ s r = 3 * r ^ 2)) ∧
    (t 1 = d + 2 ∧ s 1 = 2 * d + 1 ∧ 2 - 2 * d / (1 : ℝ) ^ 3 = 2 * 1 - 2 * d / (1 : ℝ) ^ 2) ∧
    (t (-1) = d - 2 ∧ s (-1) = 1 - 2 * d ∧
      2 * (-1) - 2 * d / (-1 : ℝ) ^ 2 = -(2 - 2 * d / (-1 : ℝ) ^ 3)) := by
  intro t s
  refine ⟨fun r hr ↦ ⟨?_, ?_⟩, fun r hr ↦ ⟨?_, ?_⟩, ?_, ?_⟩
  · have hsq : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * r) r := by
      simpa using (hasDerivAt_id r).fun_pow 2
    have hinv : HasDerivAt (fun x : ℝ ↦ (x ^ 2)⁻¹) (-(2 * r) / (r ^ 2) ^ 2) r :=
      hsq.inv (pow_ne_zero 2 hr)
    have ht : HasDerivAt (fun x : ℝ ↦ d * (x ^ 2)⁻¹ + 2 * x)
        (d * (-(2 * r) / (r ^ 2) ^ 2) + 2 * 1) r :=
      (hinv.const_mul d).add ((hasDerivAt_id r).const_mul 2)
    simpa [t, div_eq_mul_inv] using ht.congr_deriv (by field_simp [hr]; ring)
  · have hsq : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * r) r := by
      simpa using (hasDerivAt_id r).fun_pow 2
    have hs : HasDerivAt (fun x : ℝ ↦ 2 * d * x⁻¹ + x ^ 2)
        ((2 * d) * (-(r ^ 2)⁻¹) + 2 * r) r :=
      ((hasDerivAt_inv hr).const_mul (2 * d)).add hsq
    simpa [s, div_eq_mul_inv] using hs.congr_deriv (by field_simp [hr]; ring)
  · constructor
    · rintro ⟨ht, _⟩
      have h1 : 2 - 2 * d / r ^ 3 = 2 * (r ^ 3 - d) / r ^ 3 := by field_simp [pow_ne_zero 3 hr]
      rw [h1, div_eq_zero_iff] at ht
      rcases ht with hnum | hden
      · linarith
      · exact absurd hden (pow_ne_zero 3 hr)
    · intro hd; rw [← hd]; constructor <;> field_simp [hr] <;> ring
  · intro hd; dsimp [t, s]; rw [← hd]; constructor <;> field_simp [hr] <;> ring
  · dsimp [t, s]; refine ⟨by ring, by ring, by ring⟩
  · dsimp [t, s]; refine ⟨by ring, by ring, by ring⟩

end BifurcationLoci

end Polynomial

end

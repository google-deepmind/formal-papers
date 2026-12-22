/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.SimpleGraph.ZhuOneFive.Apolar
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.Basic.Real.Basic

/-!
# Nonvanishing of a Pairing Against Monomial Multiples

Fix pairs `p ∈ P` with endpoints `u p ≠ v p` and multiplicities `t⁺ p`, `t⁻ p`. For every nonzero
real polynomial `R` there is a monomial `x ^ K` of `R` such that `zhuPhi * x ^ K` pairs nontrivially
with `zhuPsi * R` under the factorial-weighted pairing.

[Zhu2022] proves that the matrix `(φ x^{K_i}, ψ x^{K_j})` is nonsingular by writing its quadratic
form as `(-1)^T` times a nonnegative torus integral. We replace the integral by the identity
`(φ f, ψ g) = (-1)^T (Q f, Q g)` for all `f`, `g`, which follows from two edge identities in
`Apolar.lean`. Positive definiteness of the plain pairing and the absence of zero divisors then give
nonsingularity, and the rest of the proof is linear algebra.

## Main definitions

* `zhuPhi P u v tp tm`: the polynomial
  `∏ₚ (x_{u p} - x_{v p})^{2 t⁺ p} (x_{u p} + x_{v p})^{2 t⁻ p}`.
* `zhuPsi P u v tp tm`: the monomial `∏ₚ (x_{u p} x_{v p})^{t⁺ p + t⁻ p}`.
* `zhuQ P u v tp tm`: the polynomial `∏ₚ (x_{u p} - x_{v p})^{t⁺ p} (x_{u p} + x_{v p})^{t⁻ p}`.

## Main results

* `pairIntertwines_zhu`: the identity `(φ f, ψ g) = (-1)^T (Q f, Q g)`.
* `exists_mem_support_factorialPair_ne_zero_of_pairIntertwines`: the abstract form of the
  nonvanishing statement.
* `exists_mem_support_factorialPair_zhuPhi_ne_zero`: the nonvanishing statement for `zhuPhi`.

All results are proved under the standard Lean axioms.

## References

* [Zhu2022] Xuding Zhu, *Every nice graph is (1,5)-choosable*, J. Combin. Theory Ser. B **157**
  (2022), 524–551, DOI `10.1016/j.jctb.2022.08.006` (`arXiv:2104.05410`), Section 6
  (Lemma 11, with Claim 1 and Lemma 12 in its proof).
-/

public section

open Finset MvPolynomial

namespace PaperLib.ZhuOneFive

variable {σ ι : Type*}

/-! ### 1. The Polynomials `φ`, `ψ`, `Q` and the Sign `(-1)^T` -/

section Defs

variable (P : Finset ι) (u v : ι → σ) (tp tm : ι → ℕ)

/-- Zhu's `φ = ∏ₚ (x_{u p} - x_{v p})^{2 t⁺ p} (x_{u p} + x_{v p})^{2 t⁻ p}`. -/
@[expose] noncomputable def zhuPhi : MvPolynomial σ ℝ :=
  ∏ p ∈ P, (X (u p) - X (v p)) ^ (2 * tp p) * (X (u p) + X (v p)) ^ (2 * tm p)

/-- Zhu's `ψ = ∏ₚ (x_{u p} x_{v p})^{t⁺ p + t⁻ p}`. -/
@[expose] noncomputable def zhuPsi : MvPolynomial σ ℝ :=
  ∏ p ∈ P, (X (u p) * X (v p)) ^ (tp p + tm p)

/-- The "square root" `Q = ∏ₚ (x_{u p} - x_{v p})^{t⁺ p} (x_{u p} + x_{v p})^{t⁻ p}`. -/
noncomputable def zhuQ : MvPolynomial σ ℝ :=
  ∏ p ∈ P, (X (u p) - X (v p)) ^ tp p * (X (u p) + X (v p)) ^ tm p

/-- Zhu's `T = ∑ₚ t⁺ p`. -/
def zhuT : ℕ := ∑ p ∈ P, tp p

/-- The exponent `Ψ` with `ψ = x^Ψ`. -/
@[expose] noncomputable def zhuPsiExp : σ →₀ ℕ :=
  ∑ p ∈ P, (tp p + tm p) • (Finsupp.single (u p) 1 + Finsupp.single (v p) 1)

/-- The factorization `(φ f, ψ g) = (-1)^T (Q f, Q g)` for all real polynomials `f g`. -/
theorem pairIntertwines_zhu :
    PairIntertwines (zhuPhi P u v tp tm) (zhuPsi P u v tp tm) (zhuQ P u v tp tm)
      ((-1) ^ zhuT P tp) := by
  have h := PairIntertwines.prod P (P := fun p ↦
      ((X (u p) - X (v p) : MvPolynomial σ ℝ) ^ 2) ^ tp p * ((X (u p) + X (v p)) ^ 2) ^ tm p)
    (S := fun p ↦ (X (u p) * X (v p)) ^ tp p * (X (u p) * X (v p)) ^ tm p)
    (R := fun p ↦ (X (u p) - X (v p)) ^ tp p * (X (u p) + X (v p)) ^ tm p)
    (ε := fun p ↦ (-1 : ℝ) ^ tp p * 1 ^ tm p)
    fun p _ ↦ ((PairIntertwines.sub_sq _ _).pow _).mul ((PairIntertwines.add_sq _ _).pow _)
  simp only [← pow_mul, ← pow_add, one_pow, mul_one, prod_pow_eq_pow_sum] at h
  exact h

theorem zhuPsi_eq_monomial : zhuPsi P u v tp tm = monomial (zhuPsiExp P u v tp tm) 1 := by
  rw [zhuPsi, zhuPsiExp, monomial_sum_one]
  refine prod_congr rfl fun p _ ↦ ?_
  rw [X, X, monomial_mul_monomial, one_mul, monomial_pow, one_pow]

private theorem X_add_X_ne_zero (a b : σ) : (X a + X b : MvPolynomial σ ℝ) ≠ 0 := by
  intro h
  have := congrArg (eval fun _ ↦ (1 : ℝ)) h
  norm_num at this

theorem zhuQ_ne_zero {P : Finset ι} {u v : ι → σ} (huv : ∀ p ∈ P, u p ≠ v p)
    (tp tm : ι → ℕ) : zhuQ P u v tp tm ≠ 0 :=
  prod_ne_zero_iff.mpr fun p hp ↦ mul_ne_zero
    (pow_ne_zero _ (sub_ne_zero.mpr ((X_injective (R := ℝ)).ne (huv p hp))))
    (pow_ne_zero _ (X_add_X_ne_zero _ _))

end Defs

/-! ### 2. Nonvanishing from an Intertwining Identity -/

/-- The quadratic form of the Gram matrix `(φ x^{K_i}, x^Ψ x^{K_j})` does not vanish on a
nonzero polynomial. This is where the torus integral of [Zhu2022] is replaced by algebra. -/
private theorem coeffPair_mul_mul_self_ne_zero {φ S Q : MvPolynomial σ ℝ} {ε : ℝ}
    (hint : PairIntertwines φ S Q ε) (hε : ε ≠ 0) (hQ : Q ≠ 0) {F : MvPolynomial σ ℝ}
    (hF : F ≠ 0) : coeffPair (φ * F) (S * F) ≠ 0 := by
  rw [hint]
  exact mul_ne_zero hε (coeffPair_self_ne_zero (mul_ne_zero hQ hF))

/-- [Zhu2022, Lemma 11], abstract form. If `(φ f, x^Ψ g) = ε (Q f, Q g)` for all `f g`, with `ε ≠ 0`
and `Q ≠ 0`, then every nonzero `R` has a monomial `xᴷ` with `⟨φ xᴷ, x^Ψ R⟩ ≠ 0`. -/
theorem exists_mem_support_factorialPair_ne_zero_of_pairIntertwines
    {φ Q : MvPolynomial σ ℝ} {Ψ : σ →₀ ℕ} {ε : ℝ}
    (hint : PairIntertwines φ (monomial Ψ 1) Q ε) (hε : ε ≠ 0) (hQ : Q ≠ 0)
    {R : MvPolynomial σ ℝ} (hR : R ≠ 0) :
    ∃ K ∈ R.support, factorialPair (φ * monomial K 1) (monomial Ψ 1 * R) ≠ 0 := by
  classical
  by_contra! h
  -- The index type: the monomials of `R`.
  let κ := R.support
  let F : (κ → ℝ) → MvPolynomial σ ℝ := fun β ↦ ∑ i : κ, β i • monomial (i : σ →₀ ℕ) 1
  -- The transposed Gram matrix `M j i = coe(x^{Ψ + K_j}, φ x^{K_i})`.
  let M : Matrix κ κ ℝ := Matrix.of fun j i ↦ (φ * monomial (i : σ →₀ ℕ) 1).coeff (Ψ + j)
  have hF_coeff (β : κ → ℝ) (i : κ) : (F β).coeff i = β i := by
    simp only [F, coeff_sum, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      simp [Subtype.coe_injective.ne hj.symm]
    · simp
  have hφF (β : κ → ℝ) (m : σ →₀ ℕ) :
      (φ * F β).coeff m = ∑ i : κ, β i * (φ * monomial (i : σ →₀ ℕ) 1).coeff m := by
    simp only [F, mul_sum, mul_smul_comm, coeff_sum, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul]
  -- [Zhu2022, Claim 1]: the linear map `β ↦ M β` is injective, hence surjective.
  have hinj : Function.Injective M.mulVecLin := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro β hβ
    have hquad : coeffPair (φ * F β) (monomial Ψ 1 * F β) = 0 := by
      have hS : monomial Ψ 1 * F β = ∑ j : κ, β j • monomial (Ψ + (j : σ →₀ ℕ)) 1 := by
        simp only [F, mul_sum, mul_smul_comm, monomial_mul_monomial, one_mul]
      rw [hS, coeffPair_sum_right]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [coeffPair_smul_right, coeffPair_monomial_one_right, hφF]
      have := congrFun hβ j
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, M, Matrix.of_apply,
        Pi.zero_apply] at this
      have h2 : (∑ i : κ, β i * (φ * monomial (i : σ →₀ ℕ) 1).coeff (Ψ + j)) = 0 := by
        rw [← this]; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
      rw [h2, mul_zero]
    by_contra hβ0
    have hF0 : F β ≠ 0 := by
      obtain ⟨i, hi⟩ := Function.ne_iff.mp hβ0
      exact fun e ↦ hi (by rw [← hF_coeff β i, e]; simp)
    exact coeffPair_mul_mul_self_ne_zero hint hε hQ hF0 hquad
  have hsurj : Function.Surjective M.mulVecLin := LinearMap.injective_iff_surjective.mp hinj
  -- Choose `β` with `coe(x^{Ψ + K_j}, φ F_β) = coe(x^{Ψ + K_j}, φ R) / (Ψ + K_j)!`.
  obtain ⟨β, hβ⟩ := hsurj fun j ↦
    (φ * R).coeff (Ψ + j) / (multiFactorial (Ψ + (j : σ →₀ ℕ)) : ℝ)
  have hcoeff (j : κ) : (φ * F β).coeff (Ψ + j) =
      (φ * R).coeff (Ψ + j) / (multiFactorial (Ψ + (j : σ →₀ ℕ)) : ℝ) := by
    have := congrFun hβ j
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, M, Matrix.of_apply] at this
    rw [hφF, ← this]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  -- [Zhu2022, Lemma 12] turns `⟨φ F_β, x^Ψ R⟩` into `(φ R, x^Ψ R) = ε (Q R, Q R) ≠ 0`.
  have h12 : factorialPair (φ * F β) (monomial Ψ 1 * R) = coeffPair (φ * R) (monomial Ψ 1 * R) := by
    refine factorialPair_eq_coeffPair fun m hm ↦ ?_
    have hm' := mem_support_iff.mp hm
    rw [coeff_monomial_mul'] at hm'
    split_ifs at hm' with hle
    · have hj : m - Ψ ∈ R.support := mem_support_iff.mpr (by simpa using hm')
      have hm_eq : m = Ψ + ((⟨m - Ψ, hj⟩ : κ) : σ →₀ ℕ) := (add_tsub_cancel_of_le hle).symm
      rw [hm_eq, hcoeff]
      have : (multiFactorial (Ψ + (m - Ψ)) : ℝ) ≠ 0 := by
        exact_mod_cast (multiFactorial_pos _).ne'
      field_simp
    · exact absurd rfl hm'
  have hne : factorialPair (φ * F β) (monomial Ψ 1 * R) ≠ 0 := by
    rw [h12, hint]
    exact mul_ne_zero hε (coeffPair_self_ne_zero (mul_ne_zero hQ hR))
  apply hne
  simp only [F, mul_sum, mul_smul_comm, factorialPair_sum_left, factorialPair_smul_left]
  exact Finset.sum_eq_zero fun i _ ↦ by rw [h i i.property, mul_zero]

/-- [Zhu2022, Lemma 11]. If the pairs in `P` have distinct endpoints, then every nonzero real
polynomial `R` has a monomial `xᴷ` with `⟨φ xᴷ, ψ R⟩ ≠ 0`. -/
theorem exists_mem_support_factorialPair_zhuPhi_ne_zero {P : Finset ι} {u v : ι → σ}
    (huv : ∀ p ∈ P, u p ≠ v p) (tp tm : ι → ℕ) {R : MvPolynomial σ ℝ} (hR : R ≠ 0) :
    ∃ K ∈ R.support,
      factorialPair (zhuPhi P u v tp tm * monomial K 1) (zhuPsi P u v tp tm * R) ≠ 0 := by
  have hint := pairIntertwines_zhu P u v tp tm
  rw [zhuPsi_eq_monomial] at hint ⊢
  exact exists_mem_support_factorialPair_ne_zero_of_pairIntertwines hint
    (pow_ne_zero _ (by norm_num)) (zhuQ_ne_zero huv tp tm) hR

end PaperLib.ZhuOneFive

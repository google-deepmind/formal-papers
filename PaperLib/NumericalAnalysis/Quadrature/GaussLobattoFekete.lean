module

public import PaperLib.NumericalAnalysis.Quadrature.GaussLobattoLebesgue

import PaperLib.NumberTheory.Height.Resultant
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Hermite–Fejér Identity, Fekete Optimality, and Fejér Minimax Uniqueness for GLL Nodes

Hermite interpolation and the Hermite–Fejér sum-of-squares identity for Gauss–Lobatto–Legendre (GLL)
Lagrange basis polynomials on `[-1, 1]` and `[a, b]` (`a < b`), the Lagrange interpolation matrix
factorization and Hadamard–Vandermonde proof of Fekete optimality and uniqueness for GLL nodes,
Fejér's minimax sum-of-squares uniqueness theorem on `[-1, 1]` and `[a, b]`, and explicit
low-degree (`p = 1, 2`) and uniform `p = 3` strictness witnesses.

## Main declarations

* **GLL cardinal derivatives and Hermite–Fejér identity**:
  `Quadrature.eval_derivative_basis_gaussLobattoNodes_self`,
  `Quadrature.eval_derivative_basis_gaussLobattoNodes_interior`,
  `Quadrature.eval_derivative_basis_gaussLobattoNodes_zero`,
  `Quadrature.eval_derivative_basis_gaussLobattoNodes_last`,
  `Quadrature.hermite_interp_eq_of_natDegree_le`, `Quadrature.hermite_fejer_sum_eq_one_poly`,
  `Quadrature.hermite_fejer_sum_eq_one`, `Quadrature.fejer_sum_basis_sq_eq`,
  `Quadrature.sum_basis_sq_gaussLobattoNodes_le_one`,
  `Quadrature.sum_basis_sq_gaussLobattoNodes_eq_one_iff`.
* **Lagrange interpolation matrix and Fekete Vandermonde optimality/uniqueness**:
  `Quadrature.lagrangeInterpMatrix`, `Quadrature.lagrangeInterpMatrix_def`,
  `Quadrature.lagrangeInterpMatrix_apply`, `Quadrature.basisMatrix_eq_lagrangeInterpMatrix_mul`,
  `Quadrature.vandermonde_eq_lagrangeInterpMatrix_mul`,
  `Quadrature.abs_det_vandermonde_eq_prod_abs_sub`,
  `Quadrature.abs_det_vandermonde_le_gaussLobattoNodes`,
  `Quadrature.abs_det_vandermonde_eq_gaussLobattoNodes_iff`,
  `Quadrature.abs_det_vandermonde_eq_gaussLobattoNodes_iff_of_strictMono`,
  `Quadrature.scaledGaussLobattoNodes`, `Quadrature.scaledGaussLobattoNodes_def`,
  `Quadrature.scaledGaussLobattoNodes_apply`, `Quadrature.scaledGaussLobattoNodes_zero`,
  `Quadrature.scaledGaussLobattoNodes_last`, `Quadrature.strictMono_scaledGaussLobattoNodes`,
  `Quadrature.injective_scaledGaussLobattoNodes`, `Quadrature.scaledGaussLobattoNodes_mem_Icc`,
  `Quadrature.sum_basis_sq_scaledGaussLobattoNodes_le_one`,
  `Quadrature.sum_basis_sq_scaledGaussLobattoNodes_eq_one_iff`,
  `Quadrature.abs_det_vandermonde_le_scaledGaussLobattoNodes`,
  `Quadrature.abs_det_vandermonde_eq_scaledGaussLobattoNodes_iff`,
  `Quadrature.abs_det_vandermonde_eq_scaledGaussLobattoNodes_iff_of_strictMono`.
* **Fejér minimax uniqueness**:
  `Quadrature.eq_gaussLobattoNodes_of_sum_basis_sq_le_one`,
  `Quadrature.eq_scaledGaussLobattoNodes_of_sum_basis_sq_le_one`.
* **Low-degree (`p = 1, 2`) and uniform `p = 3` strictness witnesses**:
  `Quadrature.sum_basis_sq_gaussLobattoNodes_one`,
  `Quadrature.abs_det_vandermonde_gaussLobattoNodes_one`,
  `Quadrature.sum_basis_sq_gaussLobattoNodes_one_zero`,
  `Quadrature.sum_basis_sq_gaussLobattoNodes_two`,
  `Quadrature.sum_basis_sq_gaussLobattoNodes_two_half`,
  `Quadrature.abs_det_vandermonde_gaussLobattoNodes_two`,
  `Quadrature.gaussLobattoNodes_three_eq`,
  `Quadrature.abs_det_vandermonde_gaussLobattoNodes_three`,
  `Quadrature.abs_det_vandermonde_uniform_three`,
  `Quadrature.abs_det_vandermonde_uniform_three_lt`,
  `Quadrature.sum_basis_sq_uniform_three_two_thirds`,
  `Quadrature.one_lt_sum_basis_sq_uniform_three_two_thirds`.

## References

* Ludovico Bruni Bruno, Wolfgang Erb, *The Fekete problem in segmental polynomial
  interpolation*, arXiv:2403.09378 (2024) (source licensed under CC BY 4.0).
-/

public section

open scoped Polynomial Real

namespace Quadrature

/-! ### GLL cardinal derivatives and Hermite–Fejér identity -/

private lemma eval_iterate_derivative_two_X_sub_C_mul (a : ℝ) (f : ℝ[X]) :
    (Polynomial.derivative^[2] ((Polynomial.X - Polynomial.C a) * f)).eval a =
      2 * f.derivative.eval a := by
  rw [Function.iterate_succ_apply', Function.iterate_one, Polynomial.derivative_mul,
    Polynomial.derivative_sub, Polynomial.derivative_X, Polynomial.derivative_C, sub_zero,
    one_mul, Polynomial.derivative_add, Polynomial.derivative_mul, Polynomial.derivative_sub,
    Polynomial.derivative_X, Polynomial.derivative_C, sub_zero, one_mul]
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
    Polynomial.eval_C, sub_self, zero_mul, add_zero]
  ring

private lemma eval_derivative_legendre_one (p : ℕ) :
    (Polynomial.legendre p).derivative.eval 1 = (p : ℝ) * ((p : ℝ) + 1) / 2 := by
  have h := congrArg (Polynomial.eval (1 : ℝ)) (Polynomial.legendre_ode p)
  simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_one,
    Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_zero,
    Polynomial.legendre_eval_one, one_pow, sub_self, zero_mul, zero_sub, mul_one] at h
  linarith

private lemma eval_derivative_legendre_neg_one (p : ℕ) :
    (Polynomial.legendre p).derivative.eval (-1) =
      -((-1 : ℝ) ^ p * ((p : ℝ) * ((p : ℝ) + 1) / 2)) := by
  have h := congrArg (Polynomial.eval (-1 : ℝ)) (Polynomial.legendre_ode p)
  simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_one,
    Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_zero,
    Polynomial.legendre_eval_neg_one, neg_sq, one_pow, sub_self, zero_mul, zero_sub] at h
  linarith

/-- Self-derivative identity for Gauss–Lobatto–Legendre Lagrange basis polynomials (`1 ≤ p`):
`ℓ_j'(x_j) = P_p'(x_j) / (2 P_p(x_j))`. -/
theorem eval_derivative_basis_gaussLobattoNodes_self {p : ℕ} (hp : 1 ≤ p) (j : Fin (p + 1)) :
    (Lagrange.basis Finset.univ (gaussLobattoNodes p) j).derivative.eval
        (gaussLobattoNodes p j) =
      (Polynomial.legendre p).derivative.eval (gaussLobattoNodes p j) /
        (2 * (Polynomial.legendre p).eval (gaussLobattoNodes p j)) := by
  set xj : ℝ := gaussLobattoNodes p j
  set ℓj : ℝ[X] := Lagrange.basis Finset.univ (gaussLobattoNodes p) j
  set ω : ℝ[X] := (1 - Polynomial.X ^ 2) * (Polynomial.legendre p).derivative
  have hω_d1 : ω.derivative = -Polynomial.C ((p : ℝ) * ((p : ℝ) + 1)) * Polynomial.legendre p := by
    have hd : ω.derivative = (1 - Polynomial.X ^ 2) *
        Polynomial.derivative^[2] (Polynomial.legendre p) -
        Polynomial.C (2 : ℝ) * Polynomial.X * (Polynomial.legendre p).derivative := by
      simp only [ω, Polynomial.derivative_mul, Polynomial.derivative_sub, Polynomial.derivative_one,
        Polynomial.derivative_X_sq, zero_sub, Function.iterate_succ_apply', Function.iterate_zero,
        id_eq]
      ring
    linear_combination hd + Polynomial.legendre_ode p
  have hω_d2 : (Polynomial.derivative^[2] ω) =
      -Polynomial.C ((p : ℝ) * ((p : ℝ) + 1)) * (Polynomial.legendre p).derivative := by
    rw [Function.iterate_succ_apply', Function.iterate_one, hω_d1, neg_mul,
      Polynomial.derivative_neg, Polynomial.derivative_C_mul, neg_mul]
  have hd2 := congrArg (fun r : ℝ[X] ↦ (Polynomial.derivative^[2] r).eval xj)
    (nodal_poly_eq_neg_mul_basis hp j)
  rw [show (1 - Polynomial.X ^ 2) * (Polynomial.legendre p).derivative = ω from rfl, hω_d2,
    Polynomial.iterate_derivative_C_mul] at hd2
  simp only [Polynomial.eval_mul, Polynomial.eval_neg, Polynomial.eval_C] at hd2
  rw [show gaussLobattoNodes p j = xj from rfl,
    show Lagrange.basis Finset.univ (gaussLobattoNodes p) j = ℓj from rfl,
    eval_iterate_derivative_two_X_sub_C_mul xj ℓj] at hd2
  have hmul : 2 * (Polynomial.legendre p).eval xj * ℓj.derivative.eval xj =
      (Polynomial.legendre p).derivative.eval xj := by
    have hpp : -((p : ℝ) * ((p : ℝ) + 1)) ≠ 0 := neg_ne_zero.mpr (by positivity)
    exact mul_left_cancel₀ hpp (by linear_combination -hd2)
  rw [eq_div_iff (mul_ne_zero two_ne_zero (legendre_ne_zero_gaussLobattoNodes hp j))]
  linarith

/-- At every interior Gauss–Lobatto–Legendre node (`1 ≤ p`, `0 < j < p`), the Lagrange basis
polynomial has vanishing derivative: `ℓ_j'(x_j) = 0`. -/
theorem eval_derivative_basis_gaussLobattoNodes_interior {p : ℕ} (hp : 1 ≤ p) {j : Fin (p + 1)}
    (hj0 : j.val ≠ 0) (hjp : j.val ≠ p) :
    (Lagrange.basis Finset.univ (gaussLobattoNodes p) j).derivative.eval
        (gaussLobattoNodes p j) = 0 := by
  rw [eval_derivative_basis_gaussLobattoNodes_self hp j,
    eval_derivative_legendre_gaussLobattoNodes hp hj0 hjp, zero_div]

/-- At the left endpoint `-1` (`1 ≤ p`), `ℓ_0'(-1) = -p(p + 1) / 4`. -/
theorem eval_derivative_basis_gaussLobattoNodes_zero {p : ℕ} (hp : 1 ≤ p) :
    (Lagrange.basis Finset.univ (gaussLobattoNodes p) 0).derivative.eval (-1) =
      -((p : ℝ) * ((p : ℝ) + 1) / 4) := by
  have hself := eval_derivative_basis_gaussLobattoNodes_self hp 0
  rw [gaussLobattoNodes_zero, eval_derivative_legendre_neg_one,
    Polynomial.legendre_eval_neg_one] at hself
  have hpow : (-1 : ℝ) ^ p ≠ 0 := pow_ne_zero p (by norm_num)
  rw [hself]; field_simp [hpow]; norm_num

/-- At the right endpoint `1` (`1 ≤ p`), `ℓ_p'(1) = p(p + 1) / 4`. -/
theorem eval_derivative_basis_gaussLobattoNodes_last {p : ℕ} (hp : 1 ≤ p) :
    (Lagrange.basis Finset.univ (gaussLobattoNodes p) (Fin.last p)).derivative.eval 1 =
      (p : ℝ) * ((p : ℝ) + 1) / 4 := by
  have hself := eval_derivative_basis_gaussLobattoNodes_self hp (Fin.last p)
  rw [gaussLobattoNodes_last hp, eval_derivative_legendre_one,
    Polynomial.legendre_eval_one] at hself
  rw [hself]; ring

private lemma prod_X_sub_C_sq_dvd_of_eval_zero_deriv_zero {p : ℕ} {z : Fin (p + 1) → ℝ}
    (hz : Function.Injective z) {r : ℝ[X]} :
    ∀ s : Finset (Fin (p + 1)),
      (∀ i ∈ s, r.eval (z i) = 0 ∧ r.derivative.eval (z i) = 0) →
      (∏ i ∈ s, (Polynomial.X - Polynomial.C (z i)) ^ 2) ∣ r := by
  intro s
  induction s using Finset.induction_on with
  | empty => intro _; simp
  | @insert a s has ih =>
    intro hzero
    obtain ⟨u, hu⟩ := ih fun i hi ↦ hzero i (Finset.mem_insert_of_mem hi)
    set P : ℝ[X] := ∏ i ∈ s, (Polynomial.X - Polynomial.C (z i)) ^ 2
    have hP_ne : P.eval (z a) ≠ 0 := by
      simp only [P, Polynomial.eval_prod, Polynomial.eval_pow, Polynomial.eval_sub,
        Polynomial.eval_X, Polynomial.eval_C]
      exact Finset.prod_ne_zero_iff.mpr fun i hi ↦ pow_ne_zero 2
        (sub_ne_zero.mpr fun heq ↦ has (hz heq ▸ hi))
    have ha := hzero a (Finset.mem_insert_self a s)
    have hua : u.eval (z a) = 0 := by
      have h1 := ha.1; rw [hu, Polynomial.eval_mul] at h1
      exact (mul_eq_zero.mp h1).resolve_left hP_ne
    obtain ⟨v, hv⟩ := Polynomial.dvd_iff_isRoot.mpr hua
    have hva : v.eval (z a) = 0 := by
      have h1 := ha.2
      have hru : r = P * (Polynomial.X - Polynomial.C (z a)) * v := by rw [hu, hv]; ring
      rw [hru, Polynomial.derivative_mul, Polynomial.derivative_mul, Polynomial.derivative_sub,
        Polynomial.derivative_X, Polynomial.derivative_C, sub_zero] at h1
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
        Polynomial.eval_C, sub_self, mul_zero, zero_mul, mul_one, zero_add, add_zero] at h1
      exact (mul_eq_zero.mp h1).resolve_left hP_ne
    obtain ⟨w, hw⟩ := Polynomial.dvd_iff_isRoot.mpr hva
    refine ⟨w, ?_⟩
    rw [Finset.prod_insert has, hu, hv, hw]
    change P * ((Polynomial.X - Polynomial.C (z a)) * ((Polynomial.X - Polynomial.C (z a)) * w)) =
      (Polynomial.X - Polynomial.C (z a)) ^ 2 * P * w
    ring

private lemma eval_derivative_hermite_term {p : ℕ} {z : Fin (p + 1) → ℝ}
    (hz : Function.Injective z) (a b : ℝ) (j i : Fin (p + 1)) :
    (((Polynomial.C a *
          (1 - Polynomial.C (2 * (Lagrange.basis Finset.univ z j).derivative.eval (z j)) *
            (Polynomial.X - Polynomial.C (z j))) +
        Polynomial.C b * (Polynomial.X - Polynomial.C (z j))) *
        (Lagrange.basis Finset.univ z j) ^ 2).derivative).eval (z i) =
      if j = i then b else 0 := by
  set ℓj : ℝ[X] := Lagrange.basis Finset.univ z j
  set P : ℝ[X] := Polynomial.C a *
    (1 - Polynomial.C (2 * ℓj.derivative.eval (z j)) * (Polynomial.X - Polynomial.C (z j))) +
    Polynomial.C b * (Polynomial.X - Polynomial.C (z j))
  have hd : (P * ℓj ^ 2).derivative = P.derivative * ℓj ^ 2 +
      P * (Polynomial.C (2 : ℝ) * ℓj * ℓj.derivative) := by
    rw [Polynomial.derivative_mul, Polynomial.derivative_pow]
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
  rw [hd, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_pow]
  by_cases hji : j = i
  · subst hji
    have hℓ1 : ℓj.eval (z j) = 1 := Lagrange.eval_basis_self hz.injOn (Finset.mem_univ j)
    have hP1 : P.eval (z j) = a := by simp [P]
    have hPd : P.derivative.eval (z j) = -2 * ℓj.derivative.eval (z j) * a + b := by
      simp only [P, Polynomial.derivative_add, Polynomial.derivative_C_mul,
        Polynomial.derivative_sub, Polynomial.derivative_one, Polynomial.derivative_X,
        Polynomial.derivative_C, zero_sub, sub_zero, mul_one, Polynomial.eval_add,
        Polynomial.eval_mul, Polynomial.eval_neg, Polynomial.eval_C]
      ring
    rw [hℓ1, hP1, hPd]
    simp only [↓reduceIte, Polynomial.eval_mul, Polynomial.eval_C, hℓ1, one_pow, mul_one]; ring
  · have hℓ0 : ℓj.eval (z i) = 0 := Lagrange.eval_basis_of_ne hji (Finset.mem_univ i)
    simp only [hℓ0, hji, ↓reduceIte, zero_pow two_ne_zero, mul_zero, Polynomial.eval_mul,
      zero_mul, add_zero]

/-- **Hermite interpolation identity**: for any injective `(p + 1)`-tuple of real nodes `z` and
any polynomial `q : ℝ[X]` of degree at most `2 * p + 1`, `q` coincides with its Hermite
interpolant at `z`. -/
theorem hermite_interp_eq_of_natDegree_le {p : ℕ} {z : Fin (p + 1) → ℝ}
    (hz : Function.Injective z) {q : ℝ[X]} (hq : q.natDegree ≤ 2 * p + 1) :
    q = ∑ j : Fin (p + 1),
      (Polynomial.C (q.eval (z j)) *
          (1 - Polynomial.C (2 * (Lagrange.basis Finset.univ z j).derivative.eval (z j)) *
            (Polynomial.X - Polynomial.C (z j))) +
        Polynomial.C (q.derivative.eval (z j)) * (Polynomial.X - Polynomial.C (z j))) *
      (Lagrange.basis Finset.univ z j) ^ 2 := by
  let ℓ : Fin (p + 1) → ℝ[X] := fun j ↦ Lagrange.basis Finset.univ z j
  let H : ℝ[X] := ∑ j : Fin (p + 1),
    (Polynomial.C (q.eval (z j)) *
        (1 - Polynomial.C (2 * (ℓ j).derivative.eval (z j)) *
          (Polynomial.X - Polynomial.C (z j))) +
      Polynomial.C (q.derivative.eval (z j)) * (Polynomial.X - Polynomial.C (z j))) *
    (ℓ j) ^ 2
  have hℓ_deg : ∀ j : Fin (p + 1), (ℓ j).natDegree ≤ p := fun j ↦ by
    have hd := Lagrange.natDegree_basis hz.injOn (Finset.mem_univ j)
    simp only [Finset.card_univ, Fintype.card_fin, add_tsub_cancel_right] at hd; exact hd.le
  have hH_deg : H.natDegree ≤ 2 * p + 1 := by
    refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun j _ ↦ ?_)
    refine Polynomial.natDegree_mul_le.trans ?_
    have hlin : (Polynomial.X - Polynomial.C (z j) : ℝ[X]).natDegree ≤ 1 :=
      (Polynomial.natDegree_sub_le _ _).trans (by simp)
    have hfac : (1 - Polynomial.C (2 * (ℓ j).derivative.eval (z j)) *
        (Polynomial.X - Polynomial.C (z j)) : ℝ[X]).natDegree ≤ 1 :=
      (Polynomial.natDegree_sub_le _ _).trans
        (max_le (by simp) ((Polynomial.natDegree_C_mul_le _ _).trans hlin))
    have hcoef : (Polynomial.C (q.eval (z j)) *
        (1 - Polynomial.C (2 * (ℓ j).derivative.eval (z j)) *
          (Polynomial.X - Polynomial.C (z j))) +
        Polynomial.C (q.derivative.eval (z j)) * (Polynomial.X - Polynomial.C (z j))).natDegree ≤
          1 :=
      (Polynomial.natDegree_add_le _ _).trans
        (max_le ((Polynomial.natDegree_C_mul_le _ _).trans hfac)
          ((Polynomial.natDegree_C_mul_le _ _).trans hlin))
    have hsq : ((ℓ j) ^ 2).natDegree ≤ 2 * p :=
      Polynomial.natDegree_pow_le.trans (by have := hℓ_deg j; omega)
    omega
  set r : ℝ[X] := q - H
  have hr_deg : r.natDegree ≤ 2 * p + 1 :=
    (Polynomial.natDegree_sub_le q H).trans (max_le hq hH_deg)
  have hr_zero : ∀ i : Fin (p + 1), r.eval (z i) = 0 ∧ r.derivative.eval (z i) = 0 := fun i ↦ by
    have hHi : H.eval (z i) = q.eval (z i) := by
      simp only [H, Polynomial.eval_finsetSum]
      rw [Finset.sum_eq_single i]
      · dsimp only [ℓ]
        simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C,
          Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_X, Polynomial.eval_pow,
          sub_self, mul_zero, sub_zero, mul_one, add_zero,
          Lagrange.eval_basis_self hz.injOn (Finset.mem_univ i), one_pow]
      · intro j _ hji
        dsimp only [ℓ]
        simp only [Polynomial.eval_mul, Polynomial.eval_pow,
          Lagrange.eval_basis_of_ne hji (Finset.mem_univ i), zero_pow two_ne_zero, mul_zero]
      · intro hi; exact (hi (Finset.mem_univ i)).elim
    have hHdi : H.derivative.eval (z i) = q.derivative.eval (z i) := by
      simp only [H, ℓ, Polynomial.derivative_sum, Polynomial.eval_finsetSum]
      simp_rw [eval_derivative_hermite_term hz]
      rw [Finset.sum_ite_eq']
      simp only [Finset.mem_univ, ↓reduceIte]
    exact ⟨by simp [r, hHi], by simp [r, hHdi]⟩
  have hdvd := prod_X_sub_C_sq_dvd_of_eval_zero_deriv_zero hz Finset.univ fun i _ ↦ hr_zero i
  by_contra hne
  have hr_ne : r ≠ 0 := sub_ne_zero.mpr hne
  have hprod_deg : (∏ i : Fin (p + 1), (Polynomial.X - Polynomial.C (z i)) ^ 2).natDegree =
      2 * p + 2 := by
    rw [Polynomial.natDegree_prod_of_monic _ _ (fun i _ ↦ (Polynomial.monic_X_sub_C (z i)).pow 2)]
    simp only [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    omega
  have hle := Polynomial.natDegree_le_of_dvd hdvd hr_ne
  omega

/-- **Hermite–Fejér polynomial identity**: for any injective `(p + 1)`-tuple `z : Fin (p + 1) → ℝ`,
`∑ j, (1 - 2 ℓ_j'(z_j) (X - z_j)) ℓ_j(X)^2 = 1`. -/
theorem hermite_fejer_sum_eq_one_poly {p : ℕ} {z : Fin (p + 1) → ℝ}
    (hz : Function.Injective z) :
    ∑ j : Fin (p + 1),
      (1 - Polynomial.C (2 * (Lagrange.basis Finset.univ z j).derivative.eval (z j)) *
        (Polynomial.X - Polynomial.C (z j))) *
      (Lagrange.basis Finset.univ z j) ^ 2 = 1 := by
  have h := hermite_interp_eq_of_natDegree_le hz (q := (1 : ℝ[X])) (by simp)
  simpa only [Polynomial.eval_one, map_one, one_mul, Polynomial.derivative_one,
    Polynomial.eval_zero, map_zero, zero_mul, add_zero] using h.symm

/-- **Pointwise Hermite–Fejér identity**: for any injective `(p + 1)`-tuple `z : Fin (p + 1) → ℝ`
and `t : ℝ`, `∑ j, (1 - 2 ℓ_j'(z_j) (t - z_j)) ℓ_j(t)^2 = 1`. -/
theorem hermite_fejer_sum_eq_one {p : ℕ} {z : Fin (p + 1) → ℝ}
    (hz : Function.Injective z) (t : ℝ) :
    ∑ j : Fin (p + 1),
      (1 - 2 * (Lagrange.basis Finset.univ z j).derivative.eval (z j) * (t - z j)) *
        ((Lagrange.basis Finset.univ z j).eval t) ^ 2 = 1 := by
  have h := congrArg (Polynomial.eval t) (hermite_fejer_sum_eq_one_poly hz)
  simpa only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_sub,
    Polynomial.eval_one, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_pow] using h

/-- **Fejér sum-of-squares identity for Gauss–Lobatto–Legendre nodes (`1 ≤ p`)**:
`1 - ∑ j, ℓ_j(t)^2 = (p(p + 1)/2) ((1 + t) ℓ_0(t)^2 + (1 - t) ℓ_p(t)^2)`. -/
theorem fejer_sum_basis_sq_eq {p : ℕ} (hp : 1 ≤ p) (t : ℝ) :
    1 - ∑ j : Fin (p + 1), ((Lagrange.basis Finset.univ (gaussLobattoNodes p) j).eval t) ^ 2 =
      ((p : ℝ) * ((p : ℝ) + 1) / 2) *
        ((1 + t) * ((Lagrange.basis Finset.univ (gaussLobattoNodes p) 0).eval t) ^ 2 +
          (1 - t) *
            ((Lagrange.basis Finset.univ (gaussLobattoNodes p) (Fin.last p)).eval t) ^ 2) := by
  have hhf := hermite_fejer_sum_eq_one (injective_gaussLobattoNodes p) t
  have h0_ne_last : (0 : Fin (p + 1)) ≠ Fin.last p := fun h ↦ by
    have hv := congrArg Fin.val h; simp at hv; omega
  have hsplit : ∀ j : Fin (p + 1),
      (1 - 2 * (Lagrange.basis Finset.univ (gaussLobattoNodes p) j).derivative.eval
          (gaussLobattoNodes p j) * (t - gaussLobattoNodes p j)) *
        ((Lagrange.basis Finset.univ (gaussLobattoNodes p) j).eval t) ^ 2 =
      ((Lagrange.basis Finset.univ (gaussLobattoNodes p) j).eval t) ^ 2 +
        (-2 * (Lagrange.basis Finset.univ (gaussLobattoNodes p) j).derivative.eval
            (gaussLobattoNodes p j) * (t - gaussLobattoNodes p j)) *
          ((Lagrange.basis Finset.univ (gaussLobattoNodes p) j).eval t) ^ 2 := fun j ↦ by ring
  simp_rw [hsplit, Finset.sum_add_distrib] at hhf
  have hrem : ∑ j : Fin (p + 1),
      (-2 * (Lagrange.basis Finset.univ (gaussLobattoNodes p) j).derivative.eval
          (gaussLobattoNodes p j) * (t - gaussLobattoNodes p j)) *
        ((Lagrange.basis Finset.univ (gaussLobattoNodes p) j).eval t) ^ 2 =
      ((p : ℝ) * ((p : ℝ) + 1) / 2) *
        ((1 + t) * ((Lagrange.basis Finset.univ (gaussLobattoNodes p) 0).eval t) ^ 2 +
          (1 - t) *
            ((Lagrange.basis Finset.univ (gaussLobattoNodes p) (Fin.last p)).eval t) ^ 2) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin (p + 1))),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨h0_ne_last.symm, Finset.mem_univ _⟩)]
    have hmid : ∑ j ∈ (Finset.univ.erase (0 : Fin (p + 1))).erase (Fin.last p),
        (-2 * (Lagrange.basis Finset.univ (gaussLobattoNodes p) j).derivative.eval
            (gaussLobattoNodes p j) * (t - gaussLobattoNodes p j)) *
          ((Lagrange.basis Finset.univ (gaussLobattoNodes p) j).eval t) ^ 2 = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by
        have hm1 := Finset.mem_erase.mp hj; have hm2 := Finset.mem_erase.mp hm1.2
        rw [eval_derivative_basis_gaussLobattoNodes_interior hp
          (fun h ↦ hm2.1 (Fin.ext h)) (fun h ↦ hm1.1 (Fin.ext h)), mul_zero, zero_mul, zero_mul]
    rw [hmid, add_zero, gaussLobattoNodes_zero, eval_derivative_basis_gaussLobattoNodes_zero hp,
      gaussLobattoNodes_last hp, eval_derivative_basis_gaussLobattoNodes_last hp]
    ring
  linarith

/-- **Fejér sum-of-squares bound for GLL nodes**: for `1 ≤ p` and `t ∈ [-1, 1]`,
`∑ j, ℓ_j(t)^2 ≤ 1`. -/
theorem sum_basis_sq_gaussLobattoNodes_le_one {p : ℕ} (hp : 1 ≤ p) {t : ℝ}
    (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    ∑ j : Fin (p + 1), ((Lagrange.basis Finset.univ (gaussLobattoNodes p) j).eval t) ^ 2 ≤ 1 := by
  have hid := fejer_sum_basis_sq_eq hp t
  have h1t : 0 ≤ 1 + t := by linarith [ht.1]
  have ht1 : 0 ≤ 1 - t := by linarith [ht.2]
  have hrhs : 0 ≤ ((p : ℝ) * ((p : ℝ) + 1) / 2) *
      ((1 + t) * ((Lagrange.basis Finset.univ (gaussLobattoNodes p) 0).eval t) ^ 2 +
        (1 - t) *
          ((Lagrange.basis Finset.univ (gaussLobattoNodes p) (Fin.last p)).eval t) ^ 2) := by
    positivity
  linarith

private lemma mem_range_of_eval_basis_eq_zero {n : ℕ} {z : Fin n → ℝ}
    (hz : Function.Injective z) {i : Fin n} {t : ℝ}
    (hzero : (Lagrange.basis Finset.univ z i).eval t = 0) :
    t ∈ Set.range z := by
  rw [Lagrange.basis, Polynomial.eval_prod] at hzero
  obtain ⟨j, hj_mem, hj⟩ := Finset.prod_eq_zero_iff.mp hzero
  have hji : j ≠ i := (Finset.mem_erase.mp hj_mem).1
  simp only [Lagrange.basisDivisor, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub,
    Polynomial.eval_X, mul_eq_zero, inv_eq_zero, sub_eq_zero] at hj
  exact ⟨j, (hj.resolve_left (fun h ↦ hji (hz h).symm)).symm⟩

/-- **Fejér equality characterization for GLL nodes**: for `1 ≤ p` and `t ∈ [-1, 1]`,
`∑ j, ℓ_j(t)^2 = 1` if and only if `t` is one of the GLL nodes. -/
theorem sum_basis_sq_gaussLobattoNodes_eq_one_iff {p : ℕ} (hp : 1 ≤ p) {t : ℝ}
    (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    ∑ j : Fin (p + 1), ((Lagrange.basis Finset.univ (gaussLobattoNodes p) j).eval t) ^ 2 = 1 ↔
      t ∈ Set.range (gaussLobattoNodes p) := by
  constructor
  · intro heq
    have hid := fejer_sum_basis_sq_eq hp t
    rw [heq, sub_self] at hid
    have hcoeff : 0 < (p : ℝ) * ((p : ℝ) + 1) / 2 := by positivity
    have hsum0 : (1 + t) * ((Lagrange.basis Finset.univ (gaussLobattoNodes p) 0).eval t) ^ 2 +
        (1 - t) *
          ((Lagrange.basis Finset.univ (gaussLobattoNodes p) (Fin.last p)).eval t) ^ 2 = 0 :=
      (mul_eq_zero.mp hid.symm).resolve_left hcoeff.ne'
    have h1t : 0 ≤ 1 + t := by linarith [ht.1]
    have ht1 : 0 ≤ 1 - t := by linarith [ht.2]
    have ht0 : (1 + t) *
        ((Lagrange.basis Finset.univ (gaussLobattoNodes p) 0).eval t) ^ 2 = 0 := by
      nlinarith [sq_nonneg ((Lagrange.basis Finset.univ (gaussLobattoNodes p) 0).eval t),
        sq_nonneg ((Lagrange.basis Finset.univ (gaussLobattoNodes p) (Fin.last p)).eval t)]
    rcases mul_eq_zero.mp ht0 with h1 | h2
    · exact ⟨0, by rw [gaussLobattoNodes_zero]; linarith⟩
    · exact mem_range_of_eval_basis_eq_zero (injective_gaussLobattoNodes p) (sq_eq_zero_iff.mp h2)
  · rintro ⟨i, rfl⟩
    rw [Finset.sum_eq_single i]
    · rw [Lagrange.eval_basis_self (injective_gaussLobattoNodes p).injOn (Finset.mem_univ i),
        one_pow]
    · intro j _ hji
      rw [Lagrange.eval_basis_of_ne hji (Finset.mem_univ i), zero_pow two_ne_zero]
    · intro hi; exact (hi (Finset.mem_univ i)).elim

/-! ### Lagrange interpolation matrix and Fekete Vandermonde optimality -/

/-- The `(p + 1) × (p + 1)` Lagrange interpolation matrix `L_{i, j} = ℓ_j(y_i)` mapping nodal
values at `x` to values at `y`. -/
@[expose]
noncomputable def lagrangeInterpMatrix {p : ℕ} (x y : Fin (p + 1) → ℝ) :
    Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ :=
  Matrix.of fun i j ↦ (Lagrange.basis Finset.univ x j).eval (y i)

/-- Definitional equation for `lagrangeInterpMatrix`. -/
theorem lagrangeInterpMatrix_def {p : ℕ} (x y : Fin (p + 1) → ℝ) :
    lagrangeInterpMatrix x y =
      Matrix.of fun i j ↦ (Lagrange.basis Finset.univ x j).eval (y i) := rfl

/-- Entry formula for the Lagrange interpolation matrix:
`lagrangeInterpMatrix x y i j = ℓ_j(y_i)`. -/
@[simp, grind =]
theorem lagrangeInterpMatrix_apply {p : ℕ} (x y : Fin (p + 1) → ℝ) (i j : Fin (p + 1)) :
    lagrangeInterpMatrix x y i j = (Lagrange.basis Finset.univ x j).eval (y i) := rfl

/-- General basis-matrix factorization: for any injective `(p + 1)`-tuple `x` and any family of
polynomials `q : ι → ℝ[X]` of degree at most `p`, the evaluation matrix of `q` at `y` factors as
`lagrangeInterpMatrix x y` times the evaluation matrix of `q` at `x`. -/
theorem basisMatrix_eq_lagrangeInterpMatrix_mul {p : ℕ} {ι : Type*} {x y : Fin (p + 1) → ℝ}
    (hx : Function.Injective x) {q : ι → ℝ[X]} (hq : ∀ k, (q k).natDegree ≤ p) :
    Matrix.of (fun (i : Fin (p + 1)) (k : ι) ↦ (q k).eval (y i)) =
      lagrangeInterpMatrix x y * Matrix.of (fun (j : Fin (p + 1)) (k : ι) ↦ (q k).eval (x j)) := by
  ext i k
  simp only [Matrix.of_apply, Matrix.mul_apply, lagrangeInterpMatrix_apply]
  exact (Lagrange.nodalReconstruct_eval_poly hx (hq k) (y i)).symm

/-- Vandermonde matrix factorization: for injective `x : Fin (p + 1) → ℝ`,
`Matrix.vandermonde y = lagrangeInterpMatrix x y * Matrix.vandermonde x`. -/
theorem vandermonde_eq_lagrangeInterpMatrix_mul {p : ℕ} {x y : Fin (p + 1) → ℝ}
    (hx : Function.Injective x) :
    Matrix.vandermonde y = lagrangeInterpMatrix x y * Matrix.vandermonde x := by
  have h := basisMatrix_eq_lagrangeInterpMatrix_mul (y := y) hx
    (q := fun k : Fin (p + 1) ↦ Polynomial.X ^ (k : ℕ)) (fun k ↦ by simp; omega)
  simpa only [Matrix.vandermonde, Polynomial.eval_pow, Polynomial.eval_X] using h

/-- Absolute value of a real Vandermonde determinant as the product of pairwise node distances:
`|(Matrix.vandermonde y).det| = ∏ i, ∏ j ∈ Finset.Ioi i, |y j - y i|`. -/
theorem abs_det_vandermonde_eq_prod_abs_sub {n : ℕ} (y : Fin n → ℝ) :
    |(Matrix.vandermonde y).det| =
      ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, |y j - y i| := by
  rw [Matrix.det_vandermonde, Finset.abs_prod]
  exact Finset.prod_congr rfl fun i _ ↦ Finset.abs_prod _ _

private lemma abs_det_lagrangeInterpMatrix_eq_norm_complex {p : ℕ} (x y : Fin (p + 1) → ℝ) :
    |(lagrangeInterpMatrix x y).det| = ‖((lagrangeInterpMatrix x y).map Complex.ofReal).det‖ := by
  change |(lagrangeInterpMatrix x y).det| =
    ‖(Complex.ofRealHom.mapMatrix (lagrangeInterpMatrix x y)).det‖
  rw [← RingHom.map_det, Complex.ofRealHom_eq_coe, Complex.norm_real, Real.norm_eq_abs]

private lemma row_l2_sq_lagrangeInterpMatrix {p : ℕ} (x y : Fin (p + 1) → ℝ) (i : Fin (p + 1)) :
    ∑ j : Fin (p + 1), ‖((lagrangeInterpMatrix x y).map Complex.ofReal) i j‖ ^ 2 =
      ∑ j : Fin (p + 1), ((Lagrange.basis Finset.univ x j).eval (y i)) ^ 2 :=
  Finset.sum_congr rfl fun j _ ↦ by
    simp only [Matrix.map_apply, Complex.norm_real, Real.norm_eq_abs, sq_abs,
      lagrangeInterpMatrix_apply]

private lemma abs_det_lagrangeInterpMatrix_gaussLobattoNodes_le_one {p : ℕ} (hp : 1 ≤ p)
    {y : Fin (p + 1) → ℝ} (hy : ∀ i, y i ∈ Set.Icc (-1 : ℝ) 1) :
    |(lagrangeInterpMatrix (gaussLobattoNodes p) y).det| ≤ 1 := by
  let Lc := (lagrangeInterpMatrix (gaussLobattoNodes p) y).map Complex.ofReal
  have hrow : ∀ i : Fin (p + 1), Real.sqrt (∑ j : Fin (p + 1), ‖Lc i j‖ ^ 2) ≤ 1 := fun i ↦ by
    rw [← Real.sqrt_one]
    refine Real.sqrt_le_sqrt ?_
    rw [row_l2_sq_lagrangeInterpMatrix]
    exact sum_basis_sq_gaussLobattoNodes_le_one hp (hy i)
  calc |(lagrangeInterpMatrix (gaussLobattoNodes p) y).det|
      = ‖Lc.det‖ := abs_det_lagrangeInterpMatrix_eq_norm_complex _ _
    _ ≤ ∏ i : Fin (p + 1), Real.sqrt (∑ j : Fin (p + 1), ‖Lc i j‖ ^ 2) :=
        Matrix.norm_det_le_prod_row_l2 Lc
    _ ≤ ∏ _i : Fin (p + 1), (1 : ℝ) :=
        Finset.prod_le_prod₀ (fun _ _ ↦ Real.sqrt_nonneg _) fun i _ ↦ hrow i
    _ = 1 := by simp

/-- **Fekete optimality of GLL nodes on `[-1, 1]`**: for `1 ≤ p` and any `(p + 1)`-tuple `y` in
`[-1, 1]`, `|(Matrix.vandermonde y).det| ≤ |(Matrix.vandermonde (gaussLobattoNodes p)).det|`. -/
theorem abs_det_vandermonde_le_gaussLobattoNodes {p : ℕ} (hp : 1 ≤ p)
    {y : Fin (p + 1) → ℝ} (hy : ∀ i, y i ∈ Set.Icc (-1 : ℝ) 1) :
    |(Matrix.vandermonde y).det| ≤ |(Matrix.vandermonde (gaussLobattoNodes p)).det| := by
  rw [vandermonde_eq_lagrangeInterpMatrix_mul (injective_gaussLobattoNodes p),
    Matrix.det_mul, abs_mul]
  calc |(lagrangeInterpMatrix (gaussLobattoNodes p) y).det| *
          |(Matrix.vandermonde (gaussLobattoNodes p)).det|
      ≤ 1 * |(Matrix.vandermonde (gaussLobattoNodes p)).det| :=
        mul_le_mul_of_nonneg_right (abs_det_lagrangeInterpMatrix_gaussLobattoNodes_le_one hp hy)
          (abs_nonneg _)
    _ = |(Matrix.vandermonde (gaussLobattoNodes p)).det| := one_mul _

private lemma factor_eq_one_of_prod_eq_one {ι : Type*} [Fintype ι] {a : ι → ℝ}
    (ha0 : ∀ i, 0 ≤ a i) (ha1 : ∀ i, a i ≤ 1) (hprod : ∏ i : ι, a i = 1) (i : ι) :
    a i = 1 := by
  classical
  refine le_antisymm (ha1 i) ?_
  by_contra! hlt
  have hrest : ∏ j ∈ Finset.univ.erase i, a j ≤ 1 :=
    Finset.prod_le_one₀ (fun j _ ↦ ha0 j) fun j _ ↦ ha1 j
  have hmul : ∏ j : ι, a j = a i * ∏ j ∈ Finset.univ.erase i, a j :=
    (Finset.mul_prod_erase Finset.univ a (Finset.mem_univ i)).symm
  have hlt1 : a i * ∏ j ∈ Finset.univ.erase i, a j < 1 :=
    (mul_le_mul_of_nonneg_left hrest (ha0 i)).trans_lt (by rwa [mul_one])
  linarith

private lemma abs_det_vandermonde_eq_of_range_eq {n : ℕ} {x y : Fin n → ℝ}
    (hx : Function.Injective x) (hrange : Set.range y = Set.range x) :
    |(Matrix.vandermonde y).det| = |(Matrix.vandermonde x).det| := by
  classical
  have himg : Finset.univ.image y = Finset.univ.image x := by
    rw [← Finset.coe_inj, Finset.coe_image, Finset.coe_image, Finset.coe_univ, Set.image_univ,
      Set.image_univ, hrange]
  have hy_inj : Function.Injective y := fun i j hij ↦
    Finset.card_image_iff.mp (by rw [himg, Finset.card_image_of_injective _ hx])
      (Finset.mem_univ i) (Finset.mem_univ j) hij
  have hex : ∀ i : Fin n, ∃ k : Fin n, x k = y i := fun i ↦ by
    change y i ∈ Set.range x
    rw [← hrange]; exact Set.mem_range_self i
  choose σ hσ using hex
  let e : Equiv.Perm (Fin n) := Equiv.ofBijective σ
    ((Finite.injective_iff_bijective).mp fun i j hij ↦ hy_inj (by rw [← hσ i, ← hσ j, hij]))
  have hsub : Matrix.vandermonde y = (Matrix.vandermonde x).submatrix e id := by
    ext i j
    simp only [Matrix.vandermonde_apply, Matrix.submatrix_apply, id_eq, e,
      Equiv.coe_ofBijective, hσ i]
  rw [hsub, Matrix.det_permute e, abs_mul]
  have hsign : |((Equiv.Perm.sign e : ℤ) : ℝ)| = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign e) with hs | hs <;> simp [hs]
  rw [hsign, one_mul]

private lemma strictMono_eq_of_range_eq {n : ℕ} {x y : Fin n → ℝ}
    (hx : StrictMono x) (hy : StrictMono y) (hrange : Set.range y = Set.range x) :
    y = x := by
  classical
  set S : Finset ℝ := Finset.univ.image x
  have hcard : S.card = n := by
    rw [Finset.card_image_of_injective _ hx.injective, Finset.card_univ, Fintype.card_fin]
  have hx_mem : ∀ j : Fin n, x j ∈ S := fun j ↦ Finset.mem_image_of_mem x (Finset.mem_univ j)
  have hy_mem : ∀ j : Fin n, y j ∈ S := fun j ↦ by
    obtain ⟨k, hk⟩ := hrange ▸ Set.mem_range_self j
    exact hk ▸ hx_mem k
  rw [Finset.orderEmbOfFin_unique hcard hy_mem hy,
    Finset.orderEmbOfFin_unique hcard hx_mem hx]

/-- **Fekete uniqueness of GLL nodes on `[-1, 1]`**: for `1 ≤ p` and `y : Fin (p + 1) → ℝ` in
`[-1, 1]`, `|(Matrix.vandermonde y).det| = |(Matrix.vandermonde (gaussLobattoNodes p)).det|`
if and only if `Set.range y = Set.range (gaussLobattoNodes p)`. -/
theorem abs_det_vandermonde_eq_gaussLobattoNodes_iff {p : ℕ} (hp : 1 ≤ p)
    {y : Fin (p + 1) → ℝ} (hy : ∀ i, y i ∈ Set.Icc (-1 : ℝ) 1) :
    |(Matrix.vandermonde y).det| = |(Matrix.vandermonde (gaussLobattoNodes p)).det| ↔
      Set.range y = Set.range (gaussLobattoNodes p) := by
  constructor
  · intro heq
    have hx_det_ne : (Matrix.vandermonde (gaussLobattoNodes p)).det ≠ 0 :=
      Matrix.det_vandermonde_ne_zero_iff.mpr (injective_gaussLobattoNodes p)
    have hy_inj : Function.Injective y := Matrix.det_vandermonde_ne_zero_iff.mp fun h0 ↦ by
      rw [h0, abs_zero] at heq; exact hx_det_ne (abs_eq_zero.mp heq.symm)
    let L := lagrangeInterpMatrix (gaussLobattoNodes p) y
    let Lc := L.map Complex.ofReal
    have hmul : |L.det| * |(Matrix.vandermonde (gaussLobattoNodes p)).det| =
        |(Matrix.vandermonde (gaussLobattoNodes p)).det| := by
      rw [← abs_mul, ← Matrix.det_mul,
        ← vandermonde_eq_lagrangeInterpMatrix_mul (injective_gaussLobattoNodes p), heq]
    have hL_det : |L.det| = 1 :=
      mul_right_cancel₀ (abs_ne_zero.mpr hx_det_ne) (by linarith)
    let rowNorm : Fin (p + 1) → ℝ := fun i ↦ Real.sqrt (∑ j : Fin (p + 1), ‖Lc i j‖ ^ 2)
    have hrow_le : ∀ i, rowNorm i ≤ 1 := fun i ↦ by
      rw [show rowNorm i = Real.sqrt (∑ j : Fin (p + 1), ‖Lc i j‖ ^ 2) from rfl, ← Real.sqrt_one]
      refine Real.sqrt_le_sqrt ?_
      rw [row_l2_sq_lagrangeInterpMatrix]
      exact sum_basis_sq_gaussLobattoNodes_le_one hp (hy i)
    have hprod_ge : 1 ≤ ∏ i : Fin (p + 1), rowNorm i := by
      have hhad := Matrix.norm_det_le_prod_row_l2 Lc
      rw [← abs_det_lagrangeInterpMatrix_eq_norm_complex, hL_det] at hhad
      exact hhad
    have hprod_eq : ∏ i : Fin (p + 1), rowNorm i = 1 := le_antisymm
      ((Finset.prod_le_prod₀ (fun _ _ ↦ Real.sqrt_nonneg _) fun i _ ↦ hrow_le i).trans (by simp))
      hprod_ge
    have hy_sub : Finset.univ.image y ⊆ Finset.univ.image (gaussLobattoNodes p) := fun t ht ↦ by
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp ht
      have hrow_i : rowNorm i = 1 :=
        factor_eq_one_of_prod_eq_one (fun k ↦ Real.sqrt_nonneg _) hrow_le hprod_eq i
      have hsq_eq : ∑ j : Fin (p + 1),
          ((Lagrange.basis Finset.univ (gaussLobattoNodes p) j).eval (y i)) ^ 2 = 1 := by
        have hsq := congrArg (· ^ 2) hrow_i
        dsimp only [rowNorm] at hsq
        rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), one_pow,
          row_l2_sq_lagrangeInterpMatrix] at hsq
        exact hsq
      obtain ⟨k, hk⟩ := (sum_basis_sq_gaussLobattoNodes_eq_one_iff hp (hy i)).mp hsq_eq
      exact Finset.mem_image.mpr ⟨k, Finset.mem_univ k, hk⟩
    have himg : Finset.univ.image y = Finset.univ.image (gaussLobattoNodes p) :=
      Finset.eq_of_subset_of_card_le hy_sub <| by
        rw [Finset.card_image_of_injective _ hy_inj,
          Finset.card_image_of_injective _ (injective_gaussLobattoNodes p)]
    rw [← Set.image_univ, ← Set.image_univ, ← Finset.coe_univ, ← Finset.coe_image,
      ← Finset.coe_image, himg]
  · exact abs_det_vandermonde_eq_of_range_eq (injective_gaussLobattoNodes p)

/-- **Ordered Fekete uniqueness on `[-1, 1]`**: for `1 ≤ p` and strictly increasing
`y : Fin (p + 1) → ℝ` in `[-1, 1]`, `y` attains the maximal Vandermonde determinant if and only
if `y = gaussLobattoNodes p`. -/
theorem abs_det_vandermonde_eq_gaussLobattoNodes_iff_of_strictMono {p : ℕ} (hp : 1 ≤ p)
    {y : Fin (p + 1) → ℝ} (hy_mono : StrictMono y) (hy_mem : ∀ i, y i ∈ Set.Icc (-1 : ℝ) 1) :
    |(Matrix.vandermonde y).det| = |(Matrix.vandermonde (gaussLobattoNodes p)).det| ↔
      y = gaussLobattoNodes p := by
  rw [abs_det_vandermonde_eq_gaussLobattoNodes_iff hp hy_mem]
  exact ⟨strictMono_eq_of_range_eq (strictMono_gaussLobattoNodes hp) hy_mono, fun h ↦ by rw [h]⟩

/-! ### Scaled GLL nodes and Fekete optimality on `[a, b]` -/

/-- The `(p + 1)`-point Gauss–Lobatto–Legendre nodes transplanted affinely onto `[a, b]`:
`j ↦ ((b - a) / 2) * gaussLobattoNodes p j + (a + b) / 2`. -/
@[expose]
noncomputable def scaledGaussLobattoNodes (a b : ℝ) (p : ℕ) (j : Fin (p + 1)) : ℝ :=
  ((b - a) / 2) * gaussLobattoNodes p j + (a + b) / 2

/-- Definitional equation for `scaledGaussLobattoNodes`. -/
theorem scaledGaussLobattoNodes_def (a b : ℝ) (p : ℕ) :
    scaledGaussLobattoNodes a b p =
      fun j ↦ ((b - a) / 2) * gaussLobattoNodes p j + (a + b) / 2 := rfl

/-- Entry formula for `scaledGaussLobattoNodes a b p`. -/
@[grind =]
theorem scaledGaussLobattoNodes_apply (a b : ℝ) (p : ℕ) (j : Fin (p + 1)) :
    scaledGaussLobattoNodes a b p j =
      ((b - a) / 2) * gaussLobattoNodes p j + (a + b) / 2 := rfl

/-- The initial scaled Gauss–Lobatto–Legendre node on `[a, b]` is `a`. -/
@[simp, grind =]
theorem scaledGaussLobattoNodes_zero (a b : ℝ) (p : ℕ) :
    scaledGaussLobattoNodes a b p 0 = a := by
  rw [scaledGaussLobattoNodes_apply, gaussLobattoNodes_zero]; ring

/-- For `1 ≤ p`, the final scaled Gauss–Lobatto–Legendre node on `[a, b]` is `b`. -/
theorem scaledGaussLobattoNodes_last (a b : ℝ) {p : ℕ} (hp : 1 ≤ p) :
    scaledGaussLobattoNodes a b p (Fin.last p) = b := by
  rw [scaledGaussLobattoNodes_apply, gaussLobattoNodes_last hp]; ring

/-- For `a < b` and `1 ≤ p`, `scaledGaussLobattoNodes a b p` is strictly increasing. -/
theorem strictMono_scaledGaussLobattoNodes {a b : ℝ} (hab : a < b) {p : ℕ} (hp : 1 ≤ p) :
    StrictMono (scaledGaussLobattoNodes a b p) := fun _ _ hij ↦ by
  simp only [scaledGaussLobattoNodes_apply]
  have hdt : 0 < (b - a) / 2 := by linarith
  linarith [mul_lt_mul_of_pos_left (strictMono_gaussLobattoNodes hp hij) hdt]

/-- For `a < b`, `scaledGaussLobattoNodes a b p` is injective. -/
theorem injective_scaledGaussLobattoNodes {a b : ℝ} (hab : a < b) (p : ℕ) :
    Function.Injective (scaledGaussLobattoNodes a b p) := fun _ _ h ↦ by
  simp only [scaledGaussLobattoNodes_apply] at h
  have hdt : (b - a) / 2 ≠ 0 := by linarith
  exact injective_gaussLobattoNodes p (mul_left_cancel₀ hdt (by linarith))

/-- For `a ≤ b`, every scaled Gauss–Lobatto–Legendre node lies in `[a, b]`. -/
theorem scaledGaussLobattoNodes_mem_Icc {a b : ℝ} (hab : a ≤ b) (p : ℕ) (j : Fin (p + 1)) :
    scaledGaussLobattoNodes a b p j ∈ Set.Icc a b := by
  have h := gaussLobattoNodes_mem_Icc p j
  have hdt : 0 ≤ (b - a) / 2 := by linarith
  simp only [scaledGaussLobattoNodes_apply, Set.mem_Icc]
  constructor <;> nlinarith [h.1, h.2]

private lemma affine_pullback_mem_Icc {a b t : ℝ} (hab : a < b) (ht : t ∈ Set.Icc a b) :
    (2 * t - (a + b)) / (b - a) ∈ Set.Icc (-1 : ℝ) 1 := by
  have hba : 0 < b - a := sub_pos.mpr hab
  rw [Set.mem_Icc, le_div_iff₀ hba, div_le_iff₀ hba]
  exact ⟨by linarith [ht.1], by linarith [ht.2]⟩

private lemma eval_basis_scaledGaussLobattoNodes {a b : ℝ} (hab : a < b) (p : ℕ)
    (j : Fin (p + 1)) (t : ℝ) :
    (Lagrange.basis Finset.univ (scaledGaussLobattoNodes a b p) j).eval t =
      (Lagrange.basis Finset.univ (gaussLobattoNodes p) j).eval
        ((2 * t - (a + b)) / (b - a)) := by
  have hdt : (b - a) / 2 ≠ 0 := by linarith
  have hnodes : scaledGaussLobattoNodes a b p =
      fun k ↦ (a + b) / 2 + ((b - a) / 2) * gaussLobattoNodes p k := funext fun k ↦ by
    rw [scaledGaussLobattoNodes_apply]; ring
  have ht : t = (a + b) / 2 + ((b - a) / 2) * ((2 * t - (a + b)) / (b - a)) := by
    field_simp [(sub_pos.mpr hab).ne']; ring
  rw [hnodes]
  conv_lhs => rw [ht]
  exact Lagrange.eval_basis_affine hdt j _

/-- **Fejér sum-of-squares bound on `[a, b]`**: for `a < b`, `1 ≤ p`, and `t ∈ [a, b]`,
`∑ j, ℓ_j(t)^2 ≤ 1`. -/
theorem sum_basis_sq_scaledGaussLobattoNodes_le_one {a b : ℝ} (hab : a < b) {p : ℕ}
    (hp : 1 ≤ p) {t : ℝ} (ht : t ∈ Set.Icc a b) :
    ∑ j : Fin (p + 1),
      ((Lagrange.basis Finset.univ (scaledGaussLobattoNodes a b p) j).eval t) ^ 2 ≤ 1 := by
  simp_rw [eval_basis_scaledGaussLobattoNodes hab p _ t]
  exact sum_basis_sq_gaussLobattoNodes_le_one hp (affine_pullback_mem_Icc hab ht)

/-- **Fejér equality characterization on `[a, b]`**: for `a < b`, `1 ≤ p`, and `t ∈ [a, b]`,
`∑ j, ℓ_j(t)^2 = 1` if and only if `t` is one of the scaled GLL nodes. -/
theorem sum_basis_sq_scaledGaussLobattoNodes_eq_one_iff {a b : ℝ} (hab : a < b) {p : ℕ}
    (hp : 1 ≤ p) {t : ℝ} (ht : t ∈ Set.Icc a b) :
    ∑ j : Fin (p + 1),
        ((Lagrange.basis Finset.univ (scaledGaussLobattoNodes a b p) j).eval t) ^ 2 = 1 ↔
      t ∈ Set.range (scaledGaussLobattoNodes a b p) := by
  have hba : (b - a) ≠ 0 := (sub_pos.mpr hab).ne'
  simp_rw [eval_basis_scaledGaussLobattoNodes hab p _ t]
  rw [sum_basis_sq_gaussLobattoNodes_eq_one_iff hp (affine_pullback_mem_Icc hab ht)]
  constructor
  · rintro ⟨j, hj⟩
    refine ⟨j, ?_⟩
    rw [scaledGaussLobattoNodes_apply, hj]; field_simp [hba]; ring
  · rintro ⟨j, rfl⟩
    refine ⟨j, ?_⟩
    rw [scaledGaussLobattoNodes_apply]; field_simp [hba]; ring

private lemma abs_det_vandermonde_affine_eq {n : ℕ} {c : ℝ} (hc : 0 ≤ c) (d : ℝ)
    (u : Fin n → ℝ) :
    |(Matrix.vandermonde fun i ↦ c * u i + d).det| =
      (∏ i : Fin n, ∏ _j ∈ Finset.Ioi i, c) * |(Matrix.vandermonde u).det| := by
  rw [abs_det_vandermonde_eq_prod_abs_sub, abs_det_vandermonde_eq_prod_abs_sub]
  have hsub : ∀ i j : Fin n, |(c * u j + d) - (c * u i + d)| = c * |u j - u i| := fun i j ↦ by
    rw [show (c * u j + d) - (c * u i + d) = c * (u j - u i) by ring, abs_mul, abs_of_nonneg hc]
  simp_rw [hsub, Finset.prod_mul_distrib]

/-- **Fekete optimality of scaled GLL nodes on `[a, b]`**: for `a < b`, `1 ≤ p`, and any
`(p + 1)`-tuple `y` in `[a, b]`,
`|(Matrix.vandermonde y).det| ≤ |(Matrix.vandermonde (scaledGaussLobattoNodes a b p)).det|`. -/
theorem abs_det_vandermonde_le_scaledGaussLobattoNodes {a b : ℝ} (hab : a < b) {p : ℕ}
    (hp : 1 ≤ p) {y : Fin (p + 1) → ℝ} (hy : ∀ i, y i ∈ Set.Icc a b) :
    |(Matrix.vandermonde y).det| ≤
      |(Matrix.vandermonde (scaledGaussLobattoNodes a b p)).det| := by
  have hba : 0 < b - a := sub_pos.mpr hab
  have hdt : 0 ≤ (b - a) / 2 := by linarith
  let y₀ : Fin (p + 1) → ℝ := fun i ↦ (2 * y i - (a + b)) / (b - a)
  have hy_eq : y = fun i ↦ ((b - a) / 2) * y₀ i + (a + b) / 2 := funext fun i ↦ by
    dsimp only [y₀]; field_simp [hba.ne']; ring
  have hs_eq : scaledGaussLobattoNodes a b p =
      fun i ↦ ((b - a) / 2) * gaussLobattoNodes p i + (a + b) / 2 :=
    scaledGaussLobattoNodes_def a b p
  rw [hy_eq, hs_eq, abs_det_vandermonde_affine_eq hdt, abs_det_vandermonde_affine_eq hdt]
  exact mul_le_mul_of_nonneg_left
    (abs_det_vandermonde_le_gaussLobattoNodes hp fun i ↦ affine_pullback_mem_Icc hab (hy i))
    (Finset.prod_nonneg fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ hdt)

/-- **Fekete uniqueness of scaled GLL nodes on `[a, b]`**: for `a < b`, `1 ≤ p`, and `y` in
`[a, b]`,
`|(Matrix.vandermonde y).det| = |(Matrix.vandermonde (scaledGaussLobattoNodes a b p)).det|`
if and only if `Set.range y = Set.range (scaledGaussLobattoNodes a b p)`. -/
theorem abs_det_vandermonde_eq_scaledGaussLobattoNodes_iff {a b : ℝ} (hab : a < b) {p : ℕ}
    (hp : 1 ≤ p) {y : Fin (p + 1) → ℝ} (hy : ∀ i, y i ∈ Set.Icc a b) :
    |(Matrix.vandermonde y).det| =
        |(Matrix.vandermonde (scaledGaussLobattoNodes a b p)).det| ↔
      Set.range y = Set.range (scaledGaussLobattoNodes a b p) := by
  have hba : 0 < b - a := sub_pos.mpr hab
  have hdt : 0 < (b - a) / 2 := by linarith
  let y₀ : Fin (p + 1) → ℝ := fun i ↦ (2 * y i - (a + b)) / (b - a)
  let φ : ℝ → ℝ := fun τ ↦ ((b - a) / 2) * τ + (a + b) / 2
  have hφ_inj : Function.Injective φ := fun u v huv ↦ by
    dsimp only [φ] at huv
    exact mul_left_cancel₀ hdt.ne' (by linarith)
  have hy_eq : y = φ ∘ y₀ := funext fun i ↦ by
    dsimp only [φ, y₀, Function.comp_apply]; field_simp [hba.ne']; ring
  have hs_eq : scaledGaussLobattoNodes a b p = φ ∘ gaussLobattoNodes p := funext fun i ↦ by
    dsimp only [φ, Function.comp_apply]; rw [scaledGaussLobattoNodes_apply]
  have hc_pos : 0 < ∏ i : Fin (p + 1), ∏ _j ∈ Finset.Ioi i, (b - a) / 2 :=
    Finset.prod_pos fun _ _ ↦ Finset.prod_pos fun _ _ ↦ hdt
  have heq_det : (|(Matrix.vandermonde y).det| =
      |(Matrix.vandermonde (scaledGaussLobattoNodes a b p)).det|) ↔
      (|(Matrix.vandermonde y₀).det| = |(Matrix.vandermonde (gaussLobattoNodes p)).det|) := by
    conv_lhs => rw [hy_eq, hs_eq]
    change |(Matrix.vandermonde fun i ↦ ((b - a) / 2) * y₀ i + (a + b) / 2).det| =
        |(Matrix.vandermonde fun i ↦ ((b - a) / 2) * gaussLobattoNodes p i + (a + b) / 2).det| ↔ _
    rw [abs_det_vandermonde_affine_eq hdt.le, abs_det_vandermonde_affine_eq hdt.le]
    exact ⟨mul_left_cancel₀ hc_pos.ne', fun h ↦ by rw [h]⟩
  have heq_range : (Set.range y = Set.range (scaledGaussLobattoNodes a b p)) ↔
      (Set.range y₀ = Set.range (gaussLobattoNodes p)) := by
    rw [hy_eq, hs_eq, Set.range_comp, Set.range_comp, Set.image_eq_image hφ_inj]
  rw [heq_det, heq_range]
  exact abs_det_vandermonde_eq_gaussLobattoNodes_iff hp fun i ↦ affine_pullback_mem_Icc hab (hy i)

/-- **Ordered Fekete uniqueness on `[a, b]`**: for `a < b`, `1 ≤ p`, and strictly increasing
`y : Fin (p + 1) → ℝ` in `[a, b]`, `y` attains the maximal Vandermonde determinant if and only
if `y = scaledGaussLobattoNodes a b p`. -/
theorem abs_det_vandermonde_eq_scaledGaussLobattoNodes_iff_of_strictMono {a b : ℝ} (hab : a < b)
    {p : ℕ} (hp : 1 ≤ p) {y : Fin (p + 1) → ℝ} (hy_mono : StrictMono y)
    (hy_mem : ∀ i, y i ∈ Set.Icc a b) :
    |(Matrix.vandermonde y).det| =
        |(Matrix.vandermonde (scaledGaussLobattoNodes a b p)).det| ↔
      y = scaledGaussLobattoNodes a b p := by
  rw [abs_det_vandermonde_eq_scaledGaussLobattoNodes_iff hab hp hy_mem]
  exact ⟨strictMono_eq_of_range_eq (strictMono_scaledGaussLobattoNodes hab hp) hy_mono,
    fun h ↦ by rw [h]⟩

/-! ### Fejér minimax uniqueness -/

private lemma eval_derivative_basis_self_eq_sum {p : ℕ} {z : Fin (p + 1) → ℝ}
    (hz : Function.Injective z) (i : Fin (p + 1)) :
    (Lagrange.basis Finset.univ z i).derivative.eval (z i) =
      ∑ j ∈ Finset.univ.erase i, (z i - z j)⁻¹ := by
  have hprod : ∀ s : Finset (Fin (p + 1)), i ∉ s →
      (∏ j ∈ s, Lagrange.basisDivisor (z i) (z j)).derivative.eval (z i) =
        ∑ j ∈ s, (z i - z j)⁻¹ := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => intro _; simp
    | @insert a s has ih =>
      intro hi
      have hia : i ≠ a := fun h ↦ hi (h ▸ Finset.mem_insert_self a s)
      have his : i ∉ s := fun h ↦ hi (Finset.mem_insert_of_mem h)
      have hbd : (Lagrange.basisDivisor (z i) (z a)).eval (z i) = 1 :=
        Lagrange.eval_basisDivisor_left_of_ne (fun h ↦ hia (hz h))
      have hp_eval : (∏ j ∈ s, Lagrange.basisDivisor (z i) (z j)).eval (z i) = 1 := by
        rw [Polynomial.eval_prod]
        exact Finset.prod_eq_one fun j hj ↦
          Lagrange.eval_basisDivisor_left_of_ne fun h ↦ his (hz h ▸ hj)
      have hd_bd : (Lagrange.basisDivisor (z i) (z a)).derivative.eval (z i) = (z i - z a)⁻¹ := by
        simp [Lagrange.basisDivisor]
      rw [Finset.prod_insert has, Polynomial.derivative_mul, Polynomial.eval_add,
        Polynomial.eval_mul, Polynomial.eval_mul, hbd, hp_eval, hd_bd, ih his,
        Finset.sum_insert has]
      ring
  rw [Lagrange.basis]
  exact hprod (Finset.univ.erase i) (Finset.notMem_erase i Finset.univ)

private lemma coeff_X_pow_two_mul_iterate_deriv (y : ℝ[X]) (d : ℕ) :
    (Polynomial.X ^ 2 * Polynomial.derivative^[2] y).coeff d =
      (d : ℝ) * ((d : ℝ) - 1) * y.coeff d := by
  rcases d with _ | _ | k
  · simp
  · simp [Polynomial.coeff_X_pow_mul']
  · rw [Polynomial.coeff_X_pow_mul, Function.iterate_succ_apply', Function.iterate_one,
      Polynomial.coeff_derivative, Polynomial.coeff_derivative]
    push_cast; ring

private lemma coeff_X_mul_deriv (y : ℝ[X]) (d : ℕ) :
    (Polynomial.X * y.derivative).coeff d = (d : ℝ) * y.coeff d := by
  cases d with
  | zero => simp
  | succ k => rw [Polynomial.coeff_X_mul, Polynomial.coeff_derivative]; push_cast; ring

private lemma coeff_sturm_ode_vanish {p : ℕ} {y : ℝ[X]} (hy_deg : y.natDegree < p - 1)
    (hode : (1 - Polynomial.X ^ 2) * Polynomial.derivative^[2] y -
      Polynomial.C (4 : ℝ) * Polynomial.X * y.derivative +
      Polynomial.C (((p : ℝ) - 1) * ((p : ℝ) + 2)) * y = 0) :
    y = 0 := by
  by_contra hy0
  set d : ℕ := y.natDegree
  have hcoeff := congrArg (fun r : ℝ[X] ↦ r.coeff d) hode
  have hd2_coeff : (Polynomial.derivative^[2] y).coeff d = 0 := by
    rcases Nat.lt_or_ge d 2 with hd2 | hd2
    · have hzero : Polynomial.derivative^[2] y = 0 :=
        Polynomial.iterate_derivative_eq_zero hd2
      rw [hzero, Polynomial.coeff_zero]
    · exact Polynomial.coeff_eq_zero_of_natDegree_lt
        ((Polynomial.natDegree_iterate_derivative y 2).trans_lt (by dsimp [d]; omega))
  rw [Polynomial.coeff_add, Polynomial.coeff_sub, sub_mul, one_mul, Polynomial.coeff_sub,
    hd2_coeff, coeff_X_pow_two_mul_iterate_deriv, zero_sub,
    mul_assoc (Polynomial.C (4 : ℝ)), Polynomial.coeff_C_mul, coeff_X_mul_deriv,
    Polynomial.coeff_C_mul, Polynomial.coeff_zero] at hcoeff
  have hfac : ((p : ℝ) - 1 - (d : ℝ)) * ((p : ℝ) + (d : ℝ) + 2) * y.coeff d = 0 := by
    linear_combination hcoeff
  have hp1 : (0 : ℝ) < (p : ℝ) - 1 - (d : ℝ) := by
    have hdp : ((d + 1 : ℕ) : ℝ) < (p : ℝ) := by exact_mod_cast (show d + 1 < p by omega)
    push_cast at hdp; linarith
  have hp2 : (0 : ℝ) < (p : ℝ) + (d : ℝ) + 2 := by positivity
  have hlead : y.coeff d ≠ 0 := by
    change y.leadingCoeff ≠ 0; exact Polynomial.leadingCoeff_ne_zero.mpr hy0
  exact hlead ((mul_eq_zero.mp hfac).resolve_left (mul_pos hp1 hp2).ne')

private lemma unique_strictMono_roots_deriv_legendre {p : ℕ} (hp : 2 ≤ p)
    {ξ η : Fin (p - 1) → ℝ} (hξ_mono : StrictMono ξ)
    (hξ_root : ∀ j, (Polynomial.legendre p).derivative.eval (ξ j) = 0)
    (hη_mono : StrictMono η)
    (hη_root : ∀ j, (Polynomial.legendre p).derivative.eval (η j) = 0) :
    η = ξ := by
  classical
  set P' : ℝ[X] := (Polynomial.legendre p).derivative
  have hP'_ne : P' ≠ 0 :=
    Polynomial.derivative_ne_zero.mpr (by rw [Polynomial.natDegree_legendre]; omega)
  have hP'_deg : P'.natDegree = p - 1 := by
    rw [Polynomial.natDegree_derivative, Polynomial.natDegree_legendre]
  set S : Finset ℝ := P'.roots.toFinset
  have hmem : ∀ (f : Fin (p - 1) → ℝ), (∀ j, P'.eval (f j) = 0) → ∀ j, f j ∈ S := fun f hf j ↦
    Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hP'_ne).mpr (hf j))
  have hsub : Finset.univ.image ξ ⊆ S := fun x hx ↦ by
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hx; exact hmem ξ hξ_root j
  have hcard : S.card = p - 1 := le_antisymm
    ((Multiset.toFinset_card_le P'.roots).trans ((Polynomial.card_roots' P').trans hP'_deg.le))
    (by
      calc p - 1 = (Finset.univ.image ξ).card := by
            rw [Finset.card_image_of_injective _ hξ_mono.injective, Finset.card_univ,
              Fintype.card_fin]
        _ ≤ S.card := Finset.card_le_card hsub)
  rw [Finset.orderEmbOfFin_unique hcard (hmem η hη_root) hη_mono,
    Finset.orderEmbOfFin_unique hcard (hmem ξ hξ_root) hξ_mono]

private lemma fejer_deriv_zero_and_endpoints {p : ℕ} (hp : 1 ≤ p)
    {z : Fin (p + 1) → ℝ} (hz_mono : StrictMono z)
    (hz_mem : ∀ j, z j ∈ Set.Icc (-1 : ℝ) 1)
    (hfejer : ∀ t ∈ Set.Icc (-1 : ℝ) 1,
      ∑ j : Fin (p + 1), ((Lagrange.basis Finset.univ z j).eval t) ^ 2 ≤ 1) :
    (∀ i : Fin (p + 1), z i ∈ Set.Ioo (-1 : ℝ) 1 →
        (Lagrange.basis Finset.univ z i).derivative.eval (z i) = 0) ∧
      z 0 = -1 ∧ z (Fin.last p) = 1 := by
  let ℓ : Fin (p + 1) → ℝ[X] := fun j ↦ Lagrange.basis Finset.univ z j
  let S : ℝ[X] := ∑ j : Fin (p + 1), (ℓ j) ^ 2
  have hS_eval : ∀ t : ℝ, S.eval t = ∑ j : Fin (p + 1), ((ℓ j).eval t) ^ 2 := fun t ↦ by
    simp only [S, Polynomial.eval_finsetSum, Polynomial.eval_pow]
  have hS_node : ∀ i : Fin (p + 1), S.eval (z i) = 1 := fun i ↦ by
    rw [hS_eval, Finset.sum_eq_single i]
    · rw [Lagrange.eval_basis_self hz_mono.injective.injOn (Finset.mem_univ i), one_pow]
    · intro j _ hji; rw [Lagrange.eval_basis_of_ne hji (Finset.mem_univ i), zero_pow two_ne_zero]
    · intro hi; exact (hi (Finset.mem_univ i)).elim
  have hS_deriv : ∀ i : Fin (p + 1), S.derivative.eval (z i) = 2 * (ℓ i).derivative.eval (z i) :=
    fun i ↦ by
      have hd : S.derivative =
          ∑ j : Fin (p + 1), Polynomial.C (2 : ℝ) * ℓ j * (ℓ j).derivative := by
        simp only [S, Polynomial.derivative_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Polynomial.derivative_pow]
        simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
      rw [hd, Polynomial.eval_finsetSum, Finset.sum_eq_single i]
      · dsimp only [ℓ]
        simp only [Polynomial.eval_mul, Polynomial.eval_C,
          Lagrange.eval_basis_self hz_mono.injective.injOn (Finset.mem_univ i), mul_one]
      · intro j _ hji
        dsimp only [ℓ]
        simp only [Polynomial.eval_mul,
          Lagrange.eval_basis_of_ne hji (Finset.mem_univ i), mul_zero, zero_mul]
      · intro hi; exact (hi (Finset.mem_univ i)).elim
  have hderiv_ioo : ∀ i : Fin (p + 1), z i ∈ Set.Ioo (-1 : ℝ) 1 →
      (ℓ i).derivative.eval (z i) = 0 := fun i hi_ioo ↦ by
    have hmax : IsLocalMax (fun t ↦ S.eval t) (z i) :=
      Filter.Eventually.mono (Icc_mem_nhds hi_ioo.1 hi_ioo.2) fun t ht ↦ by
        dsimp only; rw [hS_eval, hS_node]; exact hfejer t ht
    have hd0 := hmax.hasDerivAt_eq_zero (S.hasDerivAt (z i))
    rw [hS_deriv i] at hd0; linarith
  have hlast_pos : (0 : Fin (p + 1)) < Fin.last p := by change (0 : ℕ) < p; omega
  have hz0 : z 0 = -1 := by
    refine le_antisymm ?_ (hz_mem 0).1
    by_contra! hlt
    have h0 := hderiv_ioo 0 ⟨hlt, (hz_mono hlast_pos).trans_le (hz_mem (Fin.last p)).2⟩
    rw [eval_derivative_basis_self_eq_sum hz_mono.injective 0] at h0
    have hneg : ∑ j ∈ Finset.univ.erase (0 : Fin (p + 1)), (z 0 - z j)⁻¹ < 0 :=
      Finset.sum_neg
        (fun j hj ↦ inv_neg_iff.mpr (sub_neg.mpr
          (hz_mono (Fin.pos_of_ne_zero (Finset.mem_erase.mp hj).1))))
        ⟨Fin.last p, Finset.mem_erase.mpr ⟨hlast_pos.ne', Finset.mem_univ _⟩⟩
    linarith
  have hz_last : z (Fin.last p) = 1 := by
    refine le_antisymm (hz_mem (Fin.last p)).2 ?_
    by_contra! hlt
    have hpd := hderiv_ioo (Fin.last p) ⟨(hz_mem 0).1.trans_lt (hz_mono hlast_pos), hlt⟩
    rw [eval_derivative_basis_self_eq_sum hz_mono.injective (Fin.last p)] at hpd
    have hpos : 0 < ∑ j ∈ Finset.univ.erase (Fin.last p), (z (Fin.last p) - z j)⁻¹ :=
      Finset.sum_pos
        (fun j hj ↦ inv_pos.mpr (sub_pos.mpr
          (hz_mono (lt_of_le_of_ne (Fin.le_last j) (Finset.mem_erase.mp hj).1))))
        ⟨0, Finset.mem_erase.mpr ⟨hlast_pos.ne, Finset.mem_univ _⟩⟩
    linarith
  exact ⟨hderiv_ioo, hz0, hz_last⟩

/-- **Fejér minimax uniqueness on `[-1, 1]`**: if `1 ≤ p` and `z : Fin (p + 1) → ℝ` is a strictly
increasing tuple of nodes in `[-1, 1]` satisfying `∑ j, ℓ_j(t)^2 ≤ 1` for all `t ∈ [-1, 1]`, then
`z = gaussLobattoNodes p`. -/
theorem eq_gaussLobattoNodes_of_sum_basis_sq_le_one {p : ℕ} (hp : 1 ≤ p)
    {z : Fin (p + 1) → ℝ} (hz_mono : StrictMono z)
    (hz_mem : ∀ j, z j ∈ Set.Icc (-1 : ℝ) 1)
    (hfejer : ∀ t ∈ Set.Icc (-1 : ℝ) 1,
      ∑ j : Fin (p + 1), ((Lagrange.basis Finset.univ z j).eval t) ^ 2 ≤ 1) :
    z = gaussLobattoNodes p := by
  obtain ⟨hderiv_ioo, hz0, hz_last⟩ := fejer_deriv_zero_and_endpoints hp hz_mono hz_mem hfejer
  by_cases hp1 : p = 1
  · subst hp1; ext j; fin_cases j
    · exact hz0.trans (gaussLobattoNodes_zero 1).symm
    · exact hz_last.trans (gaussLobattoNodes_last le_rfl).symm
  · have hp2 : 2 ≤ p := by omega
    have h0_ne_last : (0 : Fin (p + 1)) ≠ Fin.last p := fun h ↦ by
      have hv := congrArg Fin.val h; simp at hv; omega
    let interior : Finset (Fin (p + 1)) := (Finset.univ.erase 0).erase (Fin.last p)
    let q : ℝ[X] := ∏ j ∈ interior, (Polynomial.X - Polynomial.C (z j))
    let ω : ℝ[X] := ∏ j : Fin (p + 1), (Polynomial.X - Polynomial.C (z j))
    have hω_eq : ω = (Polynomial.X ^ 2 - 1) * q := by
      have h0mem : (0 : Fin (p + 1)) ∈ Finset.univ.erase (Fin.last p) :=
        Finset.mem_erase.mpr ⟨h0_ne_last, Finset.mem_univ _⟩
      have hint_eq : interior = (Finset.univ.erase (Fin.last p)).erase 0 := by
        ext k; simp [interior, and_comm]
      change ∏ j : Fin (p + 1), (Polynomial.X - Polynomial.C (z j)) =
        (Polynomial.X ^ 2 - 1) * ∏ j ∈ interior, (Polynomial.X - Polynomial.C (z j))
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (Fin.last p)),
        ← Finset.mul_prod_erase (Finset.univ.erase (Fin.last p)) _ h0mem,
        ← hint_eq, hz0, hz_last]
      simp only [map_neg, map_one, sub_neg_eq_add]; ring
    have hω_monic : ω.Monic := Polynomial.monic_prod_X_sub_C z Finset.univ
    have hω_deg : ω.natDegree = p + 1 := by
      rw [Polynomial.natDegree_prod_of_monic _ _ (fun _ _ ↦ Polynomial.monic_X_sub_C _)]; simp
    have hq_monic : q.Monic := Polynomial.monic_prod_X_sub_C z interior
    have hq_deg : q.natDegree = p - 1 := by
      rw [Polynomial.natDegree_prod_of_monic _ _ (fun _ _ ↦ Polynomial.monic_X_sub_C _)]
      simp only [Polynomial.natDegree_X_sub_C, Finset.sum_const, smul_eq_mul, mul_one, interior,
        Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨h0_ne_last.symm, Finset.mem_univ _⟩),
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]; omega
    have hω_d2_root : ∀ j ∈ interior, (Polynomial.derivative^[2] ω).eval (z j) = 0 := fun j hj ↦ by
      have hm1 := Finset.mem_erase.mp hj; have hm2 := Finset.mem_erase.mp hm1.2
      have hℓd := hderiv_ioo j
        ⟨hz0 ▸ hz_mono (Fin.pos_of_ne_zero hm2.1),
          hz_last ▸ hz_mono (lt_of_le_of_ne (Fin.le_last j) hm1.1)⟩
      let ωj : ℝ[X] := ∏ k ∈ Finset.univ.erase j, (Polynomial.X - Polynomial.C (z k))
      have hω_fac : ω = (Polynomial.X - Polynomial.C (z j)) * ωj :=
        (Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)).symm
      have hℓ_eq : Lagrange.basis Finset.univ z j =
          Polynomial.C (∏ k ∈ Finset.univ.erase j, (z j - z k)⁻¹) * ωj := by
        simp only [Lagrange.basis, Lagrange.basisDivisor, ωj, Finset.prod_mul_distrib, map_prod]
      have hωj_d : ωj.derivative.eval (z j) = 0 := by
        have hd := congrArg (fun r : ℝ[X] ↦ r.derivative.eval (z j)) hℓ_eq
        rw [Polynomial.derivative_C_mul, Polynomial.eval_mul, Polynomial.eval_C, hℓd] at hd
        have hne : (∏ k ∈ Finset.univ.erase j, (z j - z k)⁻¹) ≠ 0 :=
          Finset.prod_ne_zero_iff.mpr fun k hk ↦ inv_ne_zero
            (sub_ne_zero.mpr fun h ↦ (Finset.mem_erase.mp hk).1 (hz_mono.injective h).symm)
        exact (mul_eq_zero.mp hd.symm).resolve_left hne
      rw [hω_fac, eval_iterate_derivative_two_X_sub_C_mul, hωj_d, mul_zero]
    have hq_dvd : q ∣ Polynomial.derivative^[2] ω :=
      Finset.prod_dvd_of_coprime
        ((Polynomial.pairwise_coprime_X_sub_C hz_mono.injective).set_pairwise interior)
        fun j hj ↦ Polynomial.dvd_iff_isRoot.mpr (hω_d2_root j hj)
    obtain ⟨cpoly, hcpoly⟩ := hq_dvd
    have hω_d2_deg : (Polynomial.derivative^[2] ω).natDegree = p - 1 := by
      rw [Function.iterate_succ_apply', Function.iterate_one, Polynomial.natDegree_derivative,
        Polynomial.natDegree_derivative, hω_deg]; omega
    have hω_d2_lead : (Polynomial.derivative^[2] ω).leadingCoeff = (p : ℝ) * ((p : ℝ) + 1) := by
      rw [Function.iterate_succ_apply', Function.iterate_one, Polynomial.leadingCoeff_derivative,
        Polynomial.leadingCoeff_derivative, Polynomial.natDegree_derivative, hω_monic.leadingCoeff,
        hω_deg]
      simp only [Nat.cast_add, Nat.cast_one, Nat.add_one_sub_one, one_mul]; ring
    have hω_d2_ne : Polynomial.derivative^[2] ω ≠ 0 :=
      Polynomial.leadingCoeff_ne_zero.mp (by rw [hω_d2_lead]; positivity)
    have hcpoly_deg : cpoly.natDegree = 0 := by
      have hc0 : cpoly ≠ 0 := fun h0 ↦ hω_d2_ne (by rw [hcpoly, h0, mul_zero])
      have hd := congrArg Polynomial.natDegree hcpoly
      rw [Polynomial.natDegree_mul hq_monic.ne_zero hc0, hω_d2_deg, hq_deg] at hd; omega
    obtain ⟨c, rfl⟩ := Polynomial.natDegree_eq_zero.mp hcpoly_deg
    have hc_val : c = (p : ℝ) * ((p : ℝ) + 1) := by
      have htop := congrArg (fun r : ℝ[X] ↦ r.coeff (p - 1)) hcpoly
      rw [← hω_d2_deg, ← Polynomial.leadingCoeff, hω_d2_lead, hω_d2_deg, mul_comm q,
        Polynomial.coeff_C_mul, ← hq_deg, ← Polynomial.leadingCoeff, hq_monic.leadingCoeff,
        mul_one] at htop
      exact htop.symm
    have hω_d2_eq : Polynomial.derivative^[2] ω = Polynomial.C ((p : ℝ) * ((p : ℝ) + 1)) * q := by
      rw [hcpoly, hc_val, mul_comm]
    have hq_ode : (1 - Polynomial.X ^ 2) * Polynomial.derivative^[2] q -
        Polynomial.C (4 : ℝ) * Polynomial.X * q.derivative +
        Polynomial.C (((p : ℝ) - 1) * ((p : ℝ) + 2)) * q = 0 := by
      have hd2_ω : Polynomial.derivative^[2] ω =
          Polynomial.C (2 : ℝ) * q + Polynomial.C (4 : ℝ) * Polynomial.X * q.derivative +
            (Polynomial.X ^ 2 - 1) * Polynomial.derivative^[2] q := by
        rw [hω_eq, Function.iterate_succ_apply', Function.iterate_one, Polynomial.derivative_mul,
          Polynomial.derivative_sub, Polynomial.derivative_X_sq, Polynomial.derivative_one,
          sub_zero, Polynomial.derivative_add, Polynomial.derivative_mul, Polynomial.derivative_mul,
          Polynomial.derivative_C, zero_mul, zero_add, Polynomial.derivative_X, mul_one,
          Polynomial.derivative_mul, Polynomial.derivative_sub, Polynomial.derivative_X_sq,
          Polynomial.derivative_one, sub_zero, Function.iterate_succ_apply',
          Function.iterate_one]
        simp only [map_ofNat]; ring
      have heq_sub := hω_d2_eq.symm.trans hd2_ω
      have hcoef : (Polynomial.C (2 : ℝ) - Polynomial.C ((p : ℝ) * ((p : ℝ) + 1))) * q =
          -Polynomial.C (((p : ℝ) - 1) * ((p : ℝ) + 2)) * q := by
        rw [← Polynomial.C_sub, ← Polynomial.C_neg]; congr 2; ring
      linear_combination heq_sub + hcoef
    set Q₀ : ℝ[X] := (Polynomial.legendre p).derivative
    have hQ₀_ode : (1 - Polynomial.X ^ 2) * Polynomial.derivative^[2] Q₀ -
        Polynomial.C (4 : ℝ) * Polynomial.X * Q₀.derivative +
        Polynomial.C (((p : ℝ) - 1) * ((p : ℝ) + 2)) * Q₀ = 0 := by
      have h := Polynomial.iterate_derivative_legendre_ode p 1
      simp only [Nat.cast_one] at h
      rw [show (2 : ℝ) * (1 + 1) = 4 by norm_num,
        show ((p : ℝ) - 1) * ((p : ℝ) + 1 + 1) = ((p : ℝ) - 1) * ((p : ℝ) + 2) by ring] at h
      have hs1 : Polynomial.derivative^[1 + 2] (Polynomial.legendre p) =
          Polynomial.derivative^[2] Q₀ := by
        rw [add_comm 1 2, Function.iterate_add_apply, Function.iterate_one]
      have hs2 : Polynomial.derivative^[1 + 1] (Polynomial.legendre p) = Q₀.derivative := by
        rw [Function.iterate_succ_apply', Function.iterate_one]
      have hs3 : Polynomial.derivative^[1] (Polynomial.legendre p) = Q₀ :=
        congrFun (Function.iterate_one Polynomial.derivative) (Polynomial.legendre p)
      rwa [hs1, hs2, hs3] at h
    have hQ₀_deg : Q₀.natDegree = p - 1 := by
      rw [Polynomial.natDegree_derivative, Polynomial.natDegree_legendre]
    have hQ₀_ne : Q₀ ≠ 0 :=
      Polynomial.derivative_ne_zero.mpr (by rw [Polynomial.natDegree_legendre]; omega)
    let k0 : ℝ := Q₀.leadingCoeff⁻¹
    have hk0_ne : k0 ≠ 0 := inv_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hQ₀_ne)
    set y : ℝ[X] := q - Polynomial.C k0 * Q₀
    have hy_deg : y.natDegree < p - 1 := by
      have hle : y.natDegree ≤ p - 1 :=
        (Polynomial.natDegree_sub_le _ _).trans (max_le hq_deg.le
          ((Polynomial.natDegree_C_mul_le _ _).trans hQ₀_deg.le))
      have hq_top : q.coeff (p - 1) = 1 := by rw [← hq_deg]; exact hq_monic.leadingCoeff
      have hQ_top : Q₀.coeff (p - 1) = Q₀.leadingCoeff := by rw [← hQ₀_deg]; rfl
      have htop : y.coeff (p - 1) = 0 := by
        rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul, hq_top, hQ_top]
        simp [k0, inv_mul_cancel₀ (Polynomial.leadingCoeff_ne_zero.mpr hQ₀_ne)]
      rcases eq_or_ne y 0 with hy0 | hy0
      · rw [hy0]; simp; omega
      · have hne_deg : y.natDegree ≠ p - 1 := fun h ↦
          Polynomial.leadingCoeff_ne_zero.mpr hy0 (by rw [Polynomial.leadingCoeff, h]; exact htop)
        omega
    have hy_ode : (1 - Polynomial.X ^ 2) * Polynomial.derivative^[2] y -
        Polynomial.C (4 : ℝ) * Polynomial.X * y.derivative +
        Polynomial.C (((p : ℝ) - 1) * ((p : ℝ) + 2)) * y = 0 := by
      have hd1 : y.derivative = q.derivative - Polynomial.C k0 * Q₀.derivative := by simp [y]
      have hd2 : Polynomial.derivative^[2] y =
          Polynomial.derivative^[2] q - Polynomial.C k0 * Polynomial.derivative^[2] Q₀ := by
        simp [y, Function.iterate_succ_apply']
      rw [hd1, hd2]; linear_combination hq_ode - Polynomial.C k0 * hQ₀_ode
    have hq_eq : q = Polynomial.C k0 * Q₀ :=
      sub_eq_zero.mp (coeff_sturm_ode_vanish hy_deg hy_ode)
    let ξint : Fin (p - 1) → ℝ := fun j ↦ z ⟨j.val + 1, by omega⟩
    let ηint : Fin (p - 1) → ℝ := fun j ↦ gaussLobattoNodes p ⟨j.val + 1, by omega⟩
    have hξ_root : ∀ j : Fin (p - 1), (Polynomial.legendre p).derivative.eval (ξint j) = 0 :=
      fun j ↦ by
        have hmem : (⟨j.val + 1, by omega⟩ : Fin (p + 1)) ∈ interior :=
          Finset.mem_erase.mpr
            ⟨fun h ↦ by have := congrArg Fin.val h; change j.val + 1 = p at this; omega,
              Finset.mem_erase.mpr
                ⟨fun h ↦ by have := congrArg Fin.val h; change j.val + 1 = 0 at this; omega,
                  Finset.mem_univ _⟩⟩
        have hqz : q.eval (ξint j) = 0 := by
          dsimp only [q, ξint]; rw [Polynomial.eval_prod]
          exact Finset.prod_eq_zero hmem (by simp)
        rw [hq_eq, Polynomial.eval_mul, Polynomial.eval_C] at hqz
        exact (mul_eq_zero.mp hqz).resolve_left hk0_ne
    have hη_mono : StrictMono ηint := fun _ _ hij ↦
      strictMono_gaussLobattoNodes hp (Fin.mk_lt_mk.mpr (Nat.add_lt_add_right hij 1))
    have hξ_mono : StrictMono ξint := fun _ _ hij ↦
      hz_mono (Fin.mk_lt_mk.mpr (Nat.add_lt_add_right hij 1))
    have hη_root : ∀ j : Fin (p - 1), (Polynomial.legendre p).derivative.eval (ηint j) = 0 :=
      fun j ↦ eval_derivative_legendre_gaussLobattoNodes hp (by simp) (by simp; omega)
    have hint_eq := unique_strictMono_roots_deriv_legendre hp2 hη_mono hη_root hξ_mono hξ_root
    ext k
    by_cases hk0 : k.val = 0
    · rw [show k = 0 from Fin.ext hk0, hz0, gaussLobattoNodes_zero]
    · by_cases hkp : k.val = p
      · rw [show k = Fin.last p from Fin.ext hkp, hz_last, gaussLobattoNodes_last hp]
      · have h := congrFun hint_eq ⟨k.val - 1, by omega⟩
        have hidx : (⟨(⟨k.val - 1, by omega⟩ : Fin (p - 1)).val + 1, by omega⟩ : Fin (p + 1)) =
            k := Fin.ext (by simp; omega)
        simpa [ξint, ηint, hidx] using h

/-- **Fejér minimax uniqueness on `[a, b]`**: if `a < b`, `1 ≤ p`, and `z : Fin (p + 1) → ℝ` is a
strictly increasing tuple of nodes in `[a, b]` satisfying `∑ j, ℓ_j(t)^2 ≤ 1` for all `t ∈ [a, b]`,
then `z = scaledGaussLobattoNodes a b p`. -/
theorem eq_scaledGaussLobattoNodes_of_sum_basis_sq_le_one {a b : ℝ} (hab : a < b) {p : ℕ}
    (hp : 1 ≤ p) {z : Fin (p + 1) → ℝ} (hz_mono : StrictMono z)
    (hz_mem : ∀ j, z j ∈ Set.Icc a b)
    (hfejer : ∀ t ∈ Set.Icc a b,
      ∑ j : Fin (p + 1), ((Lagrange.basis Finset.univ z j).eval t) ^ 2 ≤ 1) :
    z = scaledGaussLobattoNodes a b p := by
  have hba : 0 < b - a := sub_pos.mpr hab
  have hdt : (b - a) / 2 ≠ 0 := by linarith
  let z₀ : Fin (p + 1) → ℝ := fun j ↦ (2 * z j - (a + b)) / (b - a)
  have hz_eq : z = fun j ↦ (a + b) / 2 + ((b - a) / 2) * z₀ j := funext fun j ↦ by
    dsimp only [z₀]; field_simp [hba.ne']; ring
  have hz₀_mono : StrictMono z₀ := fun i j hij ↦
    div_lt_div_of_pos_right (by linarith [hz_mono hij]) hba
  have hfejer₀ : ∀ τ ∈ Set.Icc (-1 : ℝ) 1,
      ∑ j : Fin (p + 1), ((Lagrange.basis Finset.univ z₀ j).eval τ) ^ 2 ≤ 1 := fun τ hτ ↦ by
    have ht_mem : (a + b) / 2 + ((b - a) / 2) * τ ∈ Set.Icc a b :=
      ⟨by nlinarith [hτ.1], by nlinarith [hτ.2]⟩
    have hsum_eq : ∑ j : Fin (p + 1), ((Lagrange.basis Finset.univ z₀ j).eval τ) ^ 2 =
        ∑ j : Fin (p + 1),
          ((Lagrange.basis Finset.univ z j).eval ((a + b) / 2 + ((b - a) / 2) * τ)) ^ 2 :=
      Finset.sum_congr rfl fun j _ ↦ by rw [hz_eq, Lagrange.eval_basis_affine hdt j τ]
    rw [hsum_eq]; exact hfejer _ ht_mem
  have hz₀_eq := eq_gaussLobattoNodes_of_sum_basis_sq_le_one hp hz₀_mono
    (fun j ↦ affine_pullback_mem_Icc hab (hz_mem j)) hfejer₀
  ext j; rw [hz_eq, hz₀_eq, scaledGaussLobattoNodes_apply]; ring

/-! ### Low-degree (`p = 1, 2`) and uniform `p = 3` strictness witnesses -/

/-- Explicit Fejér sum-of-squares formula at `p = 1`: `ℓ_0(t)^2 + ℓ_1(t)^2 = (1 + t^2) / 2`. -/
theorem sum_basis_sq_gaussLobattoNodes_one (t : ℝ) :
    ∑ j : Fin 2, ((Lagrange.basis Finset.univ (gaussLobattoNodes 1) j).eval t) ^ 2 =
      (1 + t ^ 2) / 2 := by
  have hb0 : (Lagrange.basis Finset.univ (gaussLobattoNodes 1) 0).eval t = (1 - t) / 2 := by
    rw [Lagrange.basis, show (Finset.univ : Finset (Fin 2)).erase 0 = {1} by decide,
      Finset.prod_singleton, Lagrange.basisDivisor]
    simp [show gaussLobattoNodes 1 1 = 1 from gaussLobattoNodes_last le_rfl]; ring
  have hb1 : (Lagrange.basis Finset.univ (gaussLobattoNodes 1) 1).eval t = (1 + t) / 2 := by
    rw [Lagrange.basis, show (Finset.univ : Finset (Fin 2)).erase 1 = {0} by decide,
      Finset.prod_singleton, Lagrange.basisDivisor]
    simp [show gaussLobattoNodes 1 1 = 1 from gaussLobattoNodes_last le_rfl]; ring
  rw [Fin.sum_univ_two, hb0, hb1]; ring

/-- Explicit Vandermonde determinant at `p = 1`:
`|(Matrix.vandermonde (gaussLobattoNodes 1)).det| = 2`. -/
theorem abs_det_vandermonde_gaussLobattoNodes_one :
    |(Matrix.vandermonde (gaussLobattoNodes 1)).det| = 2 := by
  rw [abs_det_vandermonde_eq_prod_abs_sub, Fin.prod_univ_two,
    show Finset.Ioi (0 : Fin 2) = {1} by decide,
    show Finset.Ioi (1 : Fin 2) = ∅ by decide,
    Finset.prod_singleton, Finset.prod_empty, mul_one,
    gaussLobattoNodes_zero, show gaussLobattoNodes 1 1 = 1 from gaussLobattoNodes_last le_rfl]
  norm_num

/-- Midpoint witness at `p = 1`: `∑ j, ℓ_j(0)^2 = 1 / 2`. -/
theorem sum_basis_sq_gaussLobattoNodes_one_zero :
    ∑ j : Fin 2, ((Lagrange.basis Finset.univ (gaussLobattoNodes 1) j).eval 0) ^ 2 = 1 / 2 := by
  rw [sum_basis_sq_gaussLobattoNodes_one]; norm_num

private lemma gaussLobattoNodes_two_one_eq : gaussLobattoNodes 2 1 = 0 := by
  have h := eval_derivative_legendre_gaussLobattoNodes (p := 2) (by omega) (j := 1)
    (by decide) (by decide)
  rw [Polynomial.legendre_two] at h
  simp only [Polynomial.derivative_sub, Polynomial.derivative_mul, Polynomial.derivative_C,
    zero_mul, zero_add, Polynomial.derivative_X_pow, Nat.cast_ofNat, sub_zero,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X] at h
  norm_num at h; exact h

/-- Explicit Fejér sum-of-squares formula at `p = 2`:
`∑ j, ℓ_j(t)^2 = 1 - 3 / 2 * t ^ 2 * (1 - t ^ 2)`. -/
theorem sum_basis_sq_gaussLobattoNodes_two (t : ℝ) :
    ∑ j : Fin 3, ((Lagrange.basis Finset.univ (gaussLobattoNodes 2) j).eval t) ^ 2 =
      1 - 3 / 2 * t ^ 2 * (1 - t ^ 2) := by
  have h22 : gaussLobattoNodes 2 2 = 1 := gaussLobattoNodes_last (show 1 ≤ 2 by omega)
  have hsim (i j k : Fin 3) (h1 : (Finset.univ : Finset (Fin 3)).erase i = {j, k}) (h2 : j ≠ k) :
      (Lagrange.basis Finset.univ (gaussLobattoNodes 2) i).eval t =
        (Lagrange.basisDivisor (gaussLobattoNodes 2 i) (gaussLobattoNodes 2 j)).eval t *
          (Lagrange.basisDivisor (gaussLobattoNodes 2 i) (gaussLobattoNodes 2 k)).eval t := by
    rw [Lagrange.basis, h1, Finset.prod_pair h2, Polynomial.eval_mul]
  have hb0 : (Lagrange.basis Finset.univ (gaussLobattoNodes 2) 0).eval t = t * (t - 1) / 2 := by
    rw [hsim 0 1 2 (by decide) (by decide)]
    simp [Lagrange.basisDivisor, gaussLobattoNodes_two_one_eq, h22]; ring
  have hb1 : (Lagrange.basis Finset.univ (gaussLobattoNodes 2) 1).eval t = 1 - t ^ 2 := by
    rw [hsim 1 0 2 (by decide) (by decide)]
    simp [Lagrange.basisDivisor, gaussLobattoNodes_two_one_eq, h22]; ring
  have hb2 : (Lagrange.basis Finset.univ (gaussLobattoNodes 2) 2).eval t = t * (t + 1) / 2 := by
    rw [hsim 2 0 1 (by decide) (by decide)]
    simp [Lagrange.basisDivisor, gaussLobattoNodes_two_one_eq, h22]; ring
  rw [Fin.sum_univ_three, hb0, hb1, hb2]; ring

/-- Concrete interior witness at `p = 2`: `∑ j, ℓ_j(1 / 2)^2 = 23 / 32`. -/
theorem sum_basis_sq_gaussLobattoNodes_two_half :
    ∑ j : Fin 3, ((Lagrange.basis Finset.univ (gaussLobattoNodes 2) j).eval (1 / 2)) ^ 2 =
      23 / 32 := by
  rw [sum_basis_sq_gaussLobattoNodes_two]; norm_num

/-- Explicit Vandermonde determinant at `p = 2`:
`|(Matrix.vandermonde (gaussLobattoNodes 2)).det| = 2`. -/
theorem abs_det_vandermonde_gaussLobattoNodes_two :
    |(Matrix.vandermonde (gaussLobattoNodes 2)).det| = 2 := by
  rw [abs_det_vandermonde_eq_prod_abs_sub, Fin.prod_univ_three,
    show Finset.Ioi (0 : Fin 3) = {1, 2} by decide,
    show Finset.Ioi (1 : Fin 3) = {2} by decide,
    show Finset.Ioi (2 : Fin 3) = ∅ by decide,
    Finset.prod_pair (by decide), Finset.prod_singleton, Finset.prod_empty, mul_one,
    gaussLobattoNodes_zero, gaussLobattoNodes_two_one_eq,
    show gaussLobattoNodes 2 2 = 1 from gaussLobattoNodes_last (show 1 ≤ 2 by omega)]
  norm_num

private lemma legendre_three_eq :
    Polynomial.legendre 3 =
      Polynomial.C (5 / 2 : ℝ) * Polynomial.X ^ 3 - Polynomial.C (3 / 2 : ℝ) * Polynomial.X := by
  apply Polynomial.funext; intro t
  have h53 : Nat.choose 5 3 = 10 := by decide
  have h63 : Nat.choose 6 3 = 20 := by decide
  simp only [Polynomial.legendre_eval, Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map,
    Polynomial.shiftedLegendre, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
    zero_add]
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow,
    Polynomial.map_X, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X]
  have h30 : Nat.choose 3 0 = 1 := rfl
  have h31 : Nat.choose 3 1 = 3 := rfl
  have h32 : Nat.choose 3 2 = 3 := rfl
  have h33 : Nat.choose 3 3 = 1 := rfl
  have h43 : Nat.choose 4 3 = 4 := rfl
  rw [h30, h31, h32, h33, h43, h53, h63]
  norm_num; ring

/-- Explicit GLL nodes at `p = 3`: `![-1, -(1 / √5), 1 / √5, 1]`. -/
theorem gaussLobattoNodes_three_eq :
    gaussLobattoNodes 3 = ![(-1 : ℝ), -(1 / Real.sqrt 5), 1 / Real.sqrt 5, 1] := by
  have hP3' : (Polynomial.legendre 3).derivative =
      Polynomial.C (15 / 2 : ℝ) * Polynomial.X ^ 2 - Polynomial.C (3 / 2 : ℝ) := by
    rw [legendre_three_eq, Polynomial.derivative_sub, Polynomial.derivative_C_mul,
      Polynomial.derivative_C_mul, Polynomial.derivative_X_pow, Polynomial.derivative_X]
    simp only [Nat.cast_ofNat, mul_one, ← mul_assoc, ← Polynomial.C_mul]
    norm_num
  have hroot_iff : ∀ x : ℝ, (Polynomial.legendre 3).derivative.eval x = 0 ↔
      x = -(1 / Real.sqrt 5) ∨ x = 1 / Real.sqrt 5 := fun x ↦ by
    rw [hP3']
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_X]
    have hsq5 : (Real.sqrt 5)⁻¹ ^ 2 = 1 / 5 := by
      rw [inv_pow, Real.sq_sqrt (by norm_num)]; norm_num
    have hfact : (15 / 2 : ℝ) * x ^ 2 - 3 / 2 =
        15 / 2 * (x + (Real.sqrt 5)⁻¹) * (x - (Real.sqrt 5)⁻¹) := by
      linear_combination (15 / 2) * hsq5
    rw [hfact]
    constructor
    · intro h0; rcases mul_eq_zero.mp h0 with h1 | h2
      · left; simp only [one_div]; linarith [(mul_eq_zero.mp h1).resolve_left (by norm_num)]
      · right; simp only [one_div]; linarith
    · rintro (rfl | rfl) <;> (simp only [one_div]; ring)
  have hr1 := (hroot_iff (gaussLobattoNodes 3 1)).mp
    (eval_derivative_legendre_gaussLobattoNodes (p := 3) (by omega) (by decide) (by decide))
  have hr2 := (hroot_iff (gaussLobattoNodes 3 2)).mp
    (eval_derivative_legendre_gaussLobattoNodes (p := 3) (by omega) (by decide) (by decide))
  have h12 : gaussLobattoNodes 3 1 < gaussLobattoNodes 3 2 :=
    strictMono_gaussLobattoNodes (by omega) (by decide)
  have hpos5 : (0 : ℝ) < 1 / Real.sqrt 5 := by positivity
  have hval1 : gaussLobattoNodes 3 1 = -(1 / Real.sqrt 5) := by
    rcases hr1 with h1 | h1 <;> rcases hr2 with h2 | h2 <;> linarith
  have hval2 : gaussLobattoNodes 3 2 = 1 / Real.sqrt 5 := by
    rcases hr1 with h1 | h1 <;> rcases hr2 with h2 | h2 <;> linarith
  ext j; fin_cases j
  · simp [gaussLobattoNodes_zero]
  · simpa using hval1
  · simpa using hval2
  · exact gaussLobattoNodes_last (show 1 ≤ 3 by omega)

private lemma abs_det_vandermonde_fin4 (u : Fin 4 → ℝ) :
    |(Matrix.vandermonde u).det| =
      |u 1 - u 0| * |u 2 - u 0| * |u 3 - u 0| * |u 2 - u 1| * |u 3 - u 1| * |u 3 - u 2| := by
  rw [abs_det_vandermonde_eq_prod_abs_sub, Fin.prod_univ_four,
    show Finset.Ioi (0 : Fin 4) = {1, 2, 3} by decide,
    show Finset.Ioi (1 : Fin 4) = {2, 3} by decide,
    show Finset.Ioi (2 : Fin 4) = {3} by decide,
    show Finset.Ioi (3 : Fin 4) = ∅ by decide,
    Finset.prod_insert (by decide), Finset.prod_pair (by decide), Finset.prod_pair (by decide),
    Finset.prod_singleton, Finset.prod_empty, mul_one]
  ring

/-- Explicit Vandermonde determinant of the GLL nodes at `p = 3`:
`|(Matrix.vandermonde (gaussLobattoNodes 3)).det| = 64 / (25 * √5)`. -/
theorem abs_det_vandermonde_gaussLobattoNodes_three :
    |(Matrix.vandermonde (gaussLobattoNodes 3)).det| = 64 / (25 * Real.sqrt 5) := by
  have hpos5 : (0 : ℝ) < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  have h05 : 0 < 1 / Real.sqrt 5 := by positivity
  have hgt1 : (1 : ℝ) < Real.sqrt 5 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)
  have hlt1 : 1 / Real.sqrt 5 < 1 := (div_lt_one hpos5).mpr hgt1
  let u : Fin 4 → ℝ := ![(-1 : ℝ), -(1 / Real.sqrt 5), 1 / Real.sqrt 5, 1]
  have hu0 : u 0 = -1 := rfl
  have hu1 : u 1 = -(1 / Real.sqrt 5) := rfl
  have hu2 : u 2 = 1 / Real.sqrt 5 := rfl
  have hu3 : u 3 = 1 := rfl
  rw [gaussLobattoNodes_three_eq]
  change |(Matrix.vandermonde u).det| = 64 / (25 * Real.sqrt 5)
  rw [abs_det_vandermonde_fin4, hu0, hu1, hu2, hu3]
  rw [abs_of_pos (by linarith), abs_of_pos (by linarith), abs_of_pos (by norm_num),
    abs_of_pos (by linarith), abs_of_pos (by linarith), abs_of_pos (by linarith)]
  have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  field_simp [hpos5.ne']
  rw [show (-1 - -Real.sqrt 5) * (1 - -Real.sqrt 5) * (1 - -1) ^ 2 *
      (Real.sqrt 5 - -1) * (Real.sqrt 5 - 1) * 25 = 100 * (Real.sqrt 5 ^ 2 - 1) ^ 2 by ring,
    show Real.sqrt 5 ^ 4 * 64 = 64 * (Real.sqrt 5 ^ 2) ^ 2 by ring, hsq5]
  norm_num

/-- Explicit Vandermonde determinant of the uniform 4-node grid `![-1, -1/3, 1/3, 1]`:
`256 / 243`. -/
theorem abs_det_vandermonde_uniform_three :
    |(Matrix.vandermonde ![(-1 : ℝ), -1 / 3, 1 / 3, 1]).det| = 256 / 243 := by
  rw [abs_det_vandermonde_fin4]; norm_num

/-- Strict Fekete suboptimality of the uniform 4-node grid `![-1, -1/3, 1/3, 1]` relative to
`gaussLobattoNodes 3`. -/
theorem abs_det_vandermonde_uniform_three_lt :
    |(Matrix.vandermonde ![(-1 : ℝ), -1 / 3, 1 / 3, 1]).det| <
      |(Matrix.vandermonde (gaussLobattoNodes 3)).det| := by
  rw [abs_det_vandermonde_uniform_three, abs_det_vandermonde_gaussLobattoNodes_three]
  have hpos5 : (0 : ℝ) < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  have hlt : 100 * Real.sqrt 5 < 243 := by
    have hsq : (100 * Real.sqrt 5) ^ 2 < (243 : ℝ) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
    nlinarith
  rw [div_lt_div_iff₀ (by norm_num) (by positivity)]; linarith

/-- Explicit Fejér sum-of-squares value `69 / 64` for the uniform 4-node grid at `t = 2 / 3`. -/
theorem sum_basis_sq_uniform_three_two_thirds :
    ∑ j : Fin 4, ((Lagrange.basis Finset.univ ![(-1 : ℝ), -1 / 3, 1 / 3, 1] j).eval (2 / 3)) ^ 2 =
      69 / 64 := by
  let u : Fin 4 → ℝ := ![(-1 : ℝ), -1 / 3, 1 / 3, 1]
  have he0 : (Finset.univ : Finset (Fin 4)).erase 0 = {1, 2, 3} := by decide
  have he1 : (Finset.univ : Finset (Fin 4)).erase 1 = {0, 2, 3} := by decide
  have he2 : (Finset.univ : Finset (Fin 4)).erase 2 = {0, 1, 3} := by decide
  have he3 : (Finset.univ : Finset (Fin 4)).erase 3 = {0, 1, 2} := by decide
  have hprod3 (i j k l : Fin 4) (he : (Finset.univ : Finset (Fin 4)).erase i = {j, k, l})
      (hij : j ∉ ({k, l} : Finset (Fin 4))) (hkl : k ≠ l) :
      (Lagrange.basis Finset.univ u i).eval (2 / 3) =
        (Lagrange.basisDivisor (u i) (u j)).eval (2 / 3) *
        (Lagrange.basisDivisor (u i) (u k)).eval (2 / 3) *
        (Lagrange.basisDivisor (u i) (u l)).eval (2 / 3) := by
    rw [Lagrange.basis, he, Finset.prod_insert hij, Finset.prod_pair hkl]
    simp only [Polynomial.eval_mul, mul_assoc]
  rw [Fin.sum_univ_four,
    hprod3 0 1 2 3 he0 (by decide) (by decide),
    hprod3 1 0 2 3 he1 (by decide) (by decide),
    hprod3 2 0 1 3 he2 (by decide) (by decide),
    hprod3 3 0 1 2 he3 (by decide) (by decide)]
  simp only [Lagrange.basisDivisor, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub,
    Polynomial.eval_X, u]
  norm_num

/-- Fejér violation witness: the uniform 4-node grid exceeds `1` in sum of squared Lagrange basis
functions at `2 / 3 ∈ [-1, 1]`. -/
theorem one_lt_sum_basis_sq_uniform_three_two_thirds :
    1 < ∑ j : Fin 4,
      ((Lagrange.basis Finset.univ ![(-1 : ℝ), -1 / 3, 1 / 3, 1] j).eval (2 / 3)) ^ 2 := by
  rw [sum_basis_sq_uniform_three_two_thirds]; norm_num

end Quadrature

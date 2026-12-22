module

public import PaperLib.Analysis.OrthogonalPolynomials.GenLaguerre
public import PaperLib.Analysis.OrthogonalPolynomials.JacobiZeros
public import PaperLib.Analysis.OrthogonalPolynomials.Hermite
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.ChebyshevGauss
public import Mathlib.LinearAlgebra.Lagrange

import PaperLib.Algebra.Polynomial.NodalDerivative
import PaperLib.Analysis.OrthogonalPolynomials.Laguerre.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import TauCeti.Analysis.SpecialFunctions.Hermite.Orthogonality

/-!
# Gaussian Quadrature, Christoffel Numbers, and Sturm–Liouville Discrete Orthogonality

Gaussian quadrature, Christoffel numbers, three-term recurrences and positive-starting-degree
obstruction, simple real zeros and Gaussian orthogonality for physicists' Hermite polynomials,
universal Sturm–Liouville discrete orthogonality with derivative-form Christoffel weights, and
classical instantiations (Hermite, Laguerre, Jacobi, Chebyshev I).

## Main declarations

* `Polynomial.christoffelBasisPoly`, `Polynomial.christoffelNumber`,
  `Polynomial.quadrature_exact_of_degree_lt_two_mul`, `Polynomial.christoffelNumber_pos`,
  `Polynomial.sum_christoffelNumber_mul_eval_eq_zero`,
  `Polynomial.exists_threeTermRecurrence_of_orthogonal`,
  `Polynomial.dvd_of_three_term_recurrence_base`,
  `Polynomial.not_threeTermRecurrence_of_coprime_of_pos_natDegree`,
  `Polynomial.physicistsHermiteR`, `Polynomial.splits_physicistsHermiteR`,
  `Polynomial.nodup_roots_physicistsHermiteR`, `Polynomial.hermiteZero`,
  `Polynomial.integral_physicistsHermiteR_mul_exp_neg_sq`,
  `Polynomial.sum_eval_mul_eval_div_c2_mul_deriv_sq_eq_zero`,
  `Polynomial.christoffelNumber_eq_const_div_c2_mul_deriv_sq`,
  `Polynomial.sum_hermite_discrete_orthogonality`,
  `Polynomial.sum_genLaguerre_discrete_orthogonality`,
  `Polynomial.sum_jacobi_discrete_orthogonality`, `Polynomial.sin_sq_mul_chebyshevT_deriv_sq`,
  `Polynomial.chebyshevT_christoffelNumber_eq_pi_div`, `Polynomial.chebyshevT_sumZeroes_eq`.
-/

@[expose] public section

open PaperLib.Polynomial

noncomputable section

open Finset Filter MeasureTheory
open scoped Nat Topology

namespace Polynomial

/-! ### Section 1: General Gaussian Quadrature, Christoffel Numbers, and Three-Term Recurrence -/

section GaussianQuadrature

variable {F : Type*} [Field F]

/-- The `j`-th Lagrange fundamental polynomial `Lagrange.basis Finset.univ η j`. -/
def christoffelBasisPoly {N : ℕ} (η : Fin N → F) (j : Fin N) : F[X] :=
  Lagrange.basis Finset.univ η j

theorem christoffelBasisPoly_def {N : ℕ} (η : Fin N → F) (j : Fin N) :
    christoffelBasisPoly η j = Lagrange.basis Finset.univ η j := rfl

@[simp] theorem eval_christoffelBasisPoly_self {N : ℕ} {η : Fin N → F}
    (hη : Function.Injective η) (j : Fin N) : (christoffelBasisPoly η j).eval (η j) = 1 :=
  Lagrange.eval_basis_self hη.injOn (mem_univ j)

@[simp] theorem eval_christoffelBasisPoly_of_ne {N : ℕ} (η : Fin N → F) {i j : Fin N}
    (hij : i ≠ j) : (christoffelBasisPoly η j).eval (η i) = 0 :=
  Lagrange.eval_basis_of_ne hij.symm (mem_univ i)

/-- Nodal quotient representation of `christoffelBasisPoly`. -/
theorem christoffelBasisPoly_eq_C_inv_mul_div {N : ℕ} {η : Fin N → F} {P : F[X]} {c : F}
    (hc : c ≠ 0) (hP : P = C c * Lagrange.nodal univ η) (j : Fin N) :
    christoffelBasisPoly η j = C ((P.derivative.eval (η j))⁻¹) * (P / (X - C (η j))) := by
  have hdiv : P / (X - C (η j)) = C c * (Lagrange.nodal univ η / (X - C (η j))) := by
    rw [hP, ← Lagrange.nodal_erase_eq_nodal_div (mem_univ j),
      Lagrange.nodal_eq_mul_nodal_erase (mem_univ j), mul_left_comm (C c),
      mul_div_cancel_left₀ _ (X_sub_C_ne_zero _)]
  rw [christoffelBasisPoly_def, Lagrange.basis_eq_prod_sub_inv_mul_nodal_div (mem_univ j),
    Lagrange.nodalWeight_eq_eval_derivative_nodal (mem_univ j), hdiv, hP, derivative_C_mul,
    eval_mul, eval_C, mul_inv, ← mul_assoc, ← C_mul, mul_comm c⁻¹, mul_assoc,
    inv_mul_cancel₀ hc, mul_one]

/-- Pointwise evaluation of `christoffelBasisPoly η j` away from `η j`. -/
theorem eval_christoffelBasisPoly_of_eval_ne {N : ℕ} {η : Fin N → F} {P : F[X]} {c : F}
    (hc : c ≠ 0) (hP : P = C c * Lagrange.nodal univ η) (j : Fin N) {x : F} (hx : x ≠ η j) :
    (christoffelBasisPoly η j).eval x = P.eval x / (P.derivative.eval (η j) * (x - η j)) := by
  rw [christoffelBasisPoly_def, Lagrange.eval_basis_not_at_node (mem_univ j) hx,
    Lagrange.nodalWeight_eq_eval_derivative_nodal (mem_univ j), hP, derivative_C_mul, eval_mul,
    eval_mul, eval_C, eval_C, mul_assoc c, mul_div_mul_left _ _ hc, div_eq_mul_inv, mul_inv]

/-- The `j`-th Christoffel number `I (Lagrange.basis Finset.univ η j)`. -/
def christoffelNumber {N : ℕ} (I : F[X] →ₗ[F] F) (η : Fin N → F) (j : Fin N) : F :=
  I (Lagrange.basis Finset.univ η j)

theorem christoffelNumber_def {N : ℕ} (I : F[X] →ₗ[F] F) (η : Fin N → F) (j : Fin N) :
    christoffelNumber I η j = I (Lagrange.basis Finset.univ η j) := rfl

private lemma degree_mul_lt_two_mul {p q : F[X]} {N : ℕ} (hp : p.degree < N) (hq : q.degree < N) :
    (p * q).degree < 2 * N := by
  by_cases h : p * q = 0
  · rw [h, degree_zero]; exact WithBot.bot_lt_coe (2 * N)
  · have ⟨hp0, hq0⟩ := mul_ne_zero_iff.mp h
    rw [degree_eq_natDegree hp0] at hp; rw [degree_eq_natDegree hq0] at hq
    rw [degree_mul, degree_eq_natDegree hp0, degree_eq_natDegree hq0, ← Nat.cast_add, two_mul,
      ← Nat.cast_add]
    exact_mod_cast Nat.add_lt_add (WithBot.coe_lt_coe.mp hp) (WithBot.coe_lt_coe.mp hq)

/-- **Gaussian quadrature exactness** for polynomials of degree `< 2 * N`. -/
theorem quadrature_exact_of_degree_lt_two_mul {N : ℕ} {I : F[X] →ₗ[F] F} {η : Fin N → F}
    {P : F[X]} {c : F} (hc : c ≠ 0) (hη : Function.Injective η)
    (hP : P = C c * Lagrange.nodal univ η) (horth : ∀ Q : F[X], Q.degree < N → I (P * Q) = 0)
    {f : F[X]} (hf : f.degree < 2 * N) :
    I f = ∑ j : Fin N, christoffelNumber I η j * f.eval (η j) := by
  have hPdeg : P.degree = N := by rw [hP, degree_C_mul hc, Lagrange.degree_nodal, card_fin]
  set q := f / P; set r := f % P
  have hdiv : f = P * q + r := (EuclideanDomain.div_add_mod f P).symm
  have hrdeg : r.degree < N :=
    hPdeg ▸ degree_mod_lt f (degree_ne_bot.mp (by rw [hPdeg]; exact WithBot.coe_ne_bot))
  have hqdeg : q.degree < N := by
    by_cases hq0 : q = 0
    · rw [hq0, degree_zero]; exact WithBot.bot_lt_coe N
    · have hPq : (P * q).degree < 2 * N := eq_sub_of_add_eq hdiv.symm ▸ (degree_sub_le f r).trans_lt
        (max_lt hf (hrdeg.trans_le (by exact_mod_cast (by omega : N ≤ 2 * N))))
      rw [degree_mul, hPdeg, degree_eq_natDegree hq0] at hPq
      have hlt : N + q.natDegree < 2 * N := by exact_mod_cast hPq
      rw [degree_eq_natDegree hq0]; exact_mod_cast (by omega : q.natDegree < N)
  have hr_interp : r = ∑ j : Fin N, r.eval (η j) • Lagrange.basis univ η j := by
    have hrdeg' : r.degree < (univ : Finset (Fin N)).card := by simpa using hrdeg
    conv_lhs => rw [Lagrange.eq_interpolate hη.injOn hrdeg']
    rw [Lagrange.interpolate_apply]; exact sum_congr rfl fun j _ ↦ by rw [smul_eq_C_mul]
  rw [show I f = I r by rw [hdiv, map_add, horth q hqdeg, zero_add], hr_interp, map_sum]
  exact sum_congr rfl fun j _ ↦ by
    rw [map_smul, smul_eq_mul, christoffelNumber_def, mul_comm, show f.eval (η j) = r.eval (η j) by
      rw [hdiv, eval_add, eval_mul, hP, eval_mul, eval_C,
        Lagrange.eval_nodal_at_node (mem_univ j), mul_zero, zero_mul, zero_add]]

/-- Every Christoffel number equals `I (christoffelBasisPoly η j ^ 2)`. -/
theorem christoffelNumber_eq_sq {N : ℕ} {I : F[X] →ₗ[F] F} {η : Fin N → F} {P : F[X]} {c : F}
    (hc : c ≠ 0) (hη : Function.Injective η) (hP : P = C c * Lagrange.nodal univ η)
    (horth : ∀ Q : F[X], Q.degree < N → I (P * Q) = 0) (j : Fin N) :
    christoffelNumber I η j = I (christoffelBasisPoly η j ^ 2) := by
  have hLdeg : (christoffelBasisPoly η j).degree < N := by
    rw [christoffelBasisPoly_def, Lagrange.degree_basis hη.injOn (mem_univ j), card_fin]
    exact_mod_cast Nat.sub_lt (Fin.pos j) one_pos
  rw [sq, quadrature_exact_of_degree_lt_two_mul hc hη hP horth
    (degree_mul_lt_two_mul hLdeg hLdeg), sum_eq_single j (fun i _ hij ↦ by
      simp [eval_christoffelBasisPoly_of_ne η hij]) (fun hnot ↦ absurd (mem_univ j) hnot)]
  simp [eval_christoffelBasisPoly_self hη j]

/-- **Positivity of Christoffel numbers** over `ℝ`. -/
theorem christoffelNumber_pos {N : ℕ} {I : ℝ[X] →ₗ[ℝ] ℝ} {η : Fin N → ℝ} {P : ℝ[X]} {c : ℝ}
    (hc : c ≠ 0) (hη : Function.Injective η) (hP : P = C c * Lagrange.nodal univ η)
    (horth : ∀ Q : ℝ[X], Q.degree < N → I (P * Q) = 0)
    (hpos : ∀ q : ℝ[X], q ≠ 0 → 0 < I (q ^ 2)) (j : Fin N) :
    0 < christoffelNumber I η j :=
  (christoffelNumber_eq_sq hc hη hP horth j).symm ▸
    hpos _ (Lagrange.basis_ne_zero hη.injOn (mem_univ j))

/-- Exact quadrature pairing for any two polynomials of degree `< N`. -/
theorem sum_christoffelNumber_mul_eval_eq {N : ℕ} {I : F[X] →ₗ[F] F} {η : Fin N → F}
    {P_N : F[X]} {c : F} {P : ℕ → F[X]} (hc : c ≠ 0) (hη : Function.Injective η)
    (hPN : P_N = C c * Lagrange.nodal univ η) (horthN : ∀ Q : F[X], Q.degree < N → I (P_N * Q) = 0)
    (hdeg : ∀ n < N, (P n).degree < N) {m n : ℕ} (hm : m < N) (hn : n < N) :
    ∑ j : Fin N, christoffelNumber I η j * (P m).eval (η j) * (P n).eval (η j) =
      I (P m * P n) := by
  rw [quadrature_exact_of_degree_lt_two_mul hc hη hPN horthN
    (degree_mul_lt_two_mul (hdeg m hm) (hdeg n hn))]
  exact sum_congr rfl fun j _ ↦ by rw [eval_mul, mul_assoc]

/-- **Discrete orthogonality at Gaussian nodes**. -/
theorem sum_christoffelNumber_mul_eval_eq_zero {N : ℕ} {I : F[X] →ₗ[F] F} {η : Fin N → F}
    {P_N : F[X]} {c : F} {P : ℕ → F[X]} (hc : c ≠ 0) (hη : Function.Injective η)
    (hPN : P_N = C c * Lagrange.nodal univ η) (horthN : ∀ Q : F[X], Q.degree < N → I (P_N * Q) = 0)
    (hdeg : ∀ n < N, (P n).degree < N) (horth : ∀ m < N, ∀ n < N, m ≠ n → I (P m * P n) = 0)
    {m n : ℕ} (hm : m < N) (hn : n < N) (hmn : m ≠ n) :
    ∑ j : Fin N, christoffelNumber I η j * (P m).eval (η j) * (P n).eval (η j) = 0 := by
  rw [sum_christoffelNumber_mul_eval_eq hc hη hPN horthN hdeg hm hn, horth m hm n hn hmn]

private lemma exists_sum_C_mul_of_degree_lt {P : ℕ → F[X]} {M : ℕ}
    (hdeg : ∀ k < M, (P k).degree = k) :
    ∀ {f : F[X]}, f.degree < M → ∃ α : ℕ → F, f = ∑ k ∈ range M, C (α k) * P k := by
  induction M with
  | zero =>
    intro f hf; refine ⟨fun _ ↦ 0, ?_⟩; by_contra hne
    rw [sum_range_zero] at hne; rw [degree_eq_natDegree hne] at hf
    exact Nat.not_lt_zero _ (WithBot.coe_lt_coe.mp hf)
  | succ m ih =>
    intro f hf
    have hPm : (P m).degree = m := hdeg m (Nat.lt_succ_self m)
    have hPm_ne : P m ≠ 0 := degree_ne_bot.mp (by rw [hPm]; exact WithBot.coe_ne_bot)
    let c : F := f.coeff m / (P m).leadingCoeff; let g : F[X] := f - C c * P m
    have hg_deg : g.degree < m := by
      by_contra hge; push Not at hge
      have hg0 : g ≠ 0 := degree_ne_bot.mp (ne_of_gt ((WithBot.bot_lt_coe m).trans_le hge))
      have hk : m ≤ g.natDegree := by rw [degree_eq_natDegree hg0] at hge; exact_mod_cast hge
      refine leadingCoeff_ne_zero.mpr hg0 ?_; rw [leadingCoeff]
      rcases eq_or_lt_of_le hk with heq | hgt
      · dsimp only [g, c]; rw [← heq, coeff_sub, coeff_C_mul, show (P m).coeff m =
            (P m).leadingCoeff by rw [leadingCoeff, natDegree_eq_of_degree_eq_some hPm],
          div_mul_cancel₀ _ (leadingCoeff_ne_zero.mpr hPm_ne), sub_self]
      · dsimp only [g]; rw [coeff_sub, coeff_C_mul,
          coeff_eq_zero_of_degree_lt (hf.trans_le (by exact_mod_cast hgt)),
          coeff_eq_zero_of_degree_lt (by rw [hPm]; exact_mod_cast hgt), mul_zero, sub_zero]
    obtain ⟨α, hα⟩ := ih (fun k hk ↦ hdeg k (Nat.lt_succ_of_lt hk)) hg_deg
    refine ⟨fun k ↦ if k < m then α k else c, ?_⟩
    rw [sum_range_succ]; dsimp only; rw [ite_eq_right (lt_irrefl m),
      show ∑ k ∈ range m, C (if k < m then α k else c) * P k = g by
        rw [hα]; exact sum_congr rfl fun k hk ↦ by rw [ite_eq_left (mem_range.mp hk)]]
    exact (sub_add_cancel f (C c * P m)).symm

/-- **Three-term recurrence from orthogonality**. -/
theorem exists_threeTermRecurrence_of_orthogonal {I : F[X] →ₗ[F] F} {P : ℕ → F[X]}
    (hdeg : ∀ n, (P n).degree = n) (horth : ∀ m n, m ≠ n → I (P m * P n) = 0)
    (hnorm : ∀ n, I (P n * P n) ≠ 0) :
    ∃ a b c : ℕ → F, (∀ n, a n ≠ 0) ∧
      X * P 0 = C (a 0) * P 1 + C (b 0) * P 0 ∧
      ∀ n, X * P (n + 1) =
        C (a (n + 1)) * P (n + 2) + C (b (n + 1)) * P (n + 1) + C (c (n + 1)) * P n := by
  have hXP_deg : ∀ n, (X * P n).degree = ↑(n + 1) := fun n ↦ by
    rw [mul_comm, degree_mul_X, hdeg n]; norm_cast
  choose α hα using fun n ↦ exists_sum_C_mul_of_degree_lt (fun k _ ↦ hdeg k)
    (by rw [hXP_deg n]; exact_mod_cast Nat.lt_succ_self (n + 1))
  have hα_zero : ∀ n k, k + 2 ≤ n → α n k = 0 := fun n k hkn ↦ by
    have hI : I (X * P n * P k) = α n k * I (P k * P k) := by
      rw [hα n, sum_mul, map_sum, sum_eq_single k (fun j _ hjk ↦ by
          rw [mul_assoc, ← smul_eq_C_mul, map_smul, horth j k hjk, smul_zero])
        (fun hnot ↦ absurd (mem_range.mpr (by omega)) hnot),
        mul_assoc, ← smul_eq_C_mul, map_smul, smul_eq_mul]
    obtain ⟨β, hβ⟩ := exists_sum_C_mul_of_degree_lt (fun j _ ↦ hdeg j)
      (by rw [hXP_deg k]; exact_mod_cast (by omega : k + 1 < n))
    have h0 : I (X * P n * P k) = 0 := by
      rw [show X * P n * P k = ∑ j ∈ range n, β j • (P n * P j) by
            rw [show X * P n * P k = P n * (X * P k) by ring, hβ, mul_sum]
            exact sum_congr rfl fun j _ ↦ by rw [smul_eq_C_mul]; ring, map_sum]
      exact sum_eq_zero fun j hj ↦ by
        rw [map_smul, smul_eq_mul, horth n j (by have := mem_range.mp hj; omega), mul_zero]
    exact (mul_eq_zero.mp (hI.symm.trans h0)).resolve_right (hnorm k)
  have hα_top : ∀ n, α n (n + 1) ≠ 0 := fun n hzero ↦ lt_irrefl (X * P n).degree <| by
    conv_rhs => rw [hXP_deg n]
    rw [hα n, sum_range_succ, hzero, map_zero, zero_mul, add_zero]
    refine (degree_sum_le _ _).trans_lt ((Finset.sup_lt_iff (WithBot.bot_lt_coe (n + 1))).mpr
      fun k hk ↦ (degree_mul_le _ _).trans_lt ((add_le_add degree_C_le le_rfl).trans_lt ?_))
    rw [zero_add, hdeg k]; exact WithBot.coe_lt_coe.mpr (mem_range.mp hk)
  refine ⟨fun n ↦ α n (n + 1), fun n ↦ α n n, fun n ↦ α n (n - 1), hα_top,
    by simpa [sum_range_succ, add_comm] using hα 0, fun n ↦ ?_⟩
  have h := hα (n + 1)
  rw [sum_range_succ, sum_range_succ, sum_range_succ, sum_eq_zero fun k hk ↦ by
    rw [hα_zero (n + 1) k (by have := mem_range.mp hk; omega), map_zero, zero_mul], zero_add] at h
  simpa [Nat.add_sub_cancel, add_assoc, add_comm, add_left_comm] using h

/-- **Divisibility from a three-term recurrence**: `P 0 ∣ P n` for all `n`. -/
theorem dvd_of_three_term_recurrence_base {P : ℕ → F[X]} {a b c : ℕ → F}
    (ha : ∀ n, a n ≠ 0) (h0 : X * P 0 = C (a 0) * P 1 + C (b 0) * P 0)
    (hrec : ∀ n, X * P (n + 1) =
      C (a (n + 1)) * P (n + 2) + C (b (n + 1)) * P (n + 1) + C (c (n + 1)) * P n)
    (n : ℕ) : P 0 ∣ P n := by
  have hinv : ∀ k, C (a k)⁻¹ * C (a k) = (1 : F[X]) := fun k ↦ by
    rw [← C_mul, inv_mul_cancel₀ (ha k), C_1]
  induction n using Nat.twoStepInduction with
  | zero => exact dvd_refl (P 0)
  | one => exact ⟨C (a 0)⁻¹ * (X - C (b 0)), by
      linear_combination (norm := ring) C (a 0)⁻¹ * h0.symm - P 1 * hinv 0⟩
  | more k ih1 ih2 =>
    rcases ih1 with ⟨q1, hq1⟩; rcases ih2 with ⟨q2, hq2⟩; have hr := hrec k; rw [hq1, hq2] at hr
    exact ⟨C (a (k + 1))⁻¹ * ((X - C (b (k + 1))) * q2 - C (c (k + 1)) * q1), by
      linear_combination (norm := ring) C (a (k + 1))⁻¹ * hr.symm - P (k + 2) * hinv (k + 1)⟩

/-- **Positive-starting-degree obstruction**: if `1 ≤ (P 0).natDegree` and `IsCoprime (P 0) (P 1)`,
then `P` satisfies no three-term recurrence with `∀ n, a n ≠ 0`. -/
theorem not_threeTermRecurrence_of_coprime_of_pos_natDegree {P : ℕ → F[X]}
    (hdeg : 1 ≤ (P 0).natDegree) (hcop : IsCoprime (P 0) (P 1)) :
    ¬ ∃ a b c : ℕ → F, (∀ n, a n ≠ 0) ∧
      X * P 0 = C (a 0) * P 1 + C (b 0) * P 0 ∧
      ∀ n, X * P (n + 1) =
        C (a (n + 1)) * P (n + 2) + C (b (n + 1)) * P (n + 1) + C (c (n + 1)) * P n := by
  rintro ⟨a, b, c, ha, h0, hrec⟩; rcases hcop with ⟨u, v, huv⟩
  rcases dvd_of_three_term_recurrence_base ha h0 hrec 1 with ⟨q, hq⟩
  have hnat0 : (P 0).natDegree = 0 := natDegree_eq_zero_of_isUnit
    (isUnit_of_dvd_one ⟨u + v * q, by rw [hq] at huv; linear_combination huv.symm⟩)
  omega

/-- Root-based obstruction to three-term recurrences. -/
theorem not_threeTermRecurrence_of_eval_eq_zero_of_ne_zero {P : ℕ → F[X]} {x : F}
    (h0x : (P 0).eval x = 0) (h1x : (P 1).eval x ≠ 0) :
    ¬ ∃ a b c : ℕ → F, (∀ n, a n ≠ 0) ∧
      X * P 0 = C (a 0) * P 1 + C (b 0) * P 0 ∧
      ∀ n, X * P (n + 1) =
        C (a (n + 1)) * P (n + 2) + C (b (n + 1)) * P (n + 1) + C (c (n + 1)) * P n := by
  rintro ⟨a, b, c, ha, h0, hrec⟩
  rcases dvd_of_three_term_recurrence_base ha h0 hrec 1 with ⟨q, hq⟩
  exact h1x (by rw [hq, eval_mul, h0x, zero_mul])

end GaussianQuadrature

/-! ### Section 2: Physicists' Hermite Simple Real Zeros and Gaussian Orthogonality -/

section PhysicistsHermiteReal

private lemma splits_nodup_of_injective_roots {F : Type*} [Field F] [DecidableEq F] {N : ℕ}
    {P : F[X]} {r : Fin N → F} (hPne : P ≠ 0) (hnat : P.natDegree = N)
    (hr : Function.Injective r) (hroot : ∀ j, P.eval (r j) = 0) :
    P.Splits ∧ P.roots.Nodup ∧ P.roots.toFinset.card = N ∧
      P = C P.leadingCoeff * Lagrange.nodal univ r := by
  have hsub : univ.image r ⊆ P.roots.toFinset := fun x hx ↦ by
    obtain ⟨j, -, rfl⟩ := mem_image.mp hx
    rw [Multiset.mem_toFinset, mem_roots hPne, IsRoot.def]; exact hroot j
  have hcard_img : (univ.image r).card = N := by rw [card_image_of_injective _ hr, card_fin]
  have hle1 : N ≤ P.roots.toFinset.card := hcard_img.symm.trans_le (card_le_card hsub)
  have hle3 : P.roots.card ≤ N := by simpa [hnat] using card_roots' P
  have hcard_fin : P.roots.toFinset.card = N :=
    le_antisymm ((Multiset.toFinset_card_le _).trans hle3) hle1
  have hcard_roots : P.roots.card = N := le_antisymm hle3 (hle1.trans (Multiset.toFinset_card_le _))
  have hsplits : P.Splits := splits_iff_card_roots.mpr (by rw [hcard_roots, hnat])
  have hnodup : P.roots.Nodup :=
    Multiset.toFinset_card_eq_card_iff_nodup.mp (hcard_fin.trans hcard_roots.symm)
  refine ⟨hsplits, hnodup, hcard_fin, ?_⟩
  have hval : P.roots.toFinset.val = P.roots := Multiset.dedup_eq_self.mpr hnodup
  conv_lhs => rw [hsplits.eq_prod_roots, ← hval]
  congr 1; rw [(eq_of_subset_of_card_le hsub (by rw [hcard_fin, hcard_img])).symm, Lagrange.nodal]
  exact prod_image fun i _ j _ hij ↦ hr hij

/-- The `n`-th physicists' Hermite polynomial viewed in `ℝ[X]`. -/
def physicistsHermiteR (n : ℕ) : ℝ[X] := (physicistsHermite n).map (Int.castRingHom ℝ)

theorem physicistsHermiteR_def (n : ℕ) :
    physicistsHermiteR n = (physicistsHermite n).map (Int.castRingHom ℝ) := rfl

@[simp, grind =] theorem physicistsHermiteR_zero : physicistsHermiteR 0 = 1 := by
  simp [physicistsHermiteR_def]

@[simp, grind =] theorem physicistsHermiteR_one : physicistsHermiteR 1 = 2 * X := by
  simp [physicistsHermiteR_def]

@[simp] theorem degree_physicistsHermiteR (n : ℕ) : (physicistsHermiteR n).degree = n := by
  simpa [physicistsHermiteR_def] using
    degree_map_physicistsHermite (R := ℝ) (n := n) (by positivity)

@[simp] theorem natDegree_physicistsHermiteR (n : ℕ) : (physicistsHermiteR n).natDegree = n :=
  natDegree_eq_of_degree_eq_some (degree_physicistsHermiteR n)

@[simp] theorem leadingCoeff_physicistsHermiteR (n : ℕ) :
    (physicistsHermiteR n).leadingCoeff = 2 ^ n := by
  simpa [physicistsHermiteR_def] using
    leadingCoeff_map_physicistsHermite (R := ℝ) (n := n) (by positivity)

theorem physicistsHermiteR_ne_zero (n : ℕ) : physicistsHermiteR n ≠ 0 :=
  (physicistsHermiteR n).degree_ne_bot.mp (by simp)

@[simp] theorem eval_physicistsHermiteR (n : ℕ) (x : ℝ) :
    (physicistsHermiteR n).eval x = aeval x (physicistsHermite n) := by
  rw [physicistsHermiteR_def, aeval_def, eval₂_eq_eval_map]; rfl

/-- Lowering derivative identity for real physicists' Hermite polynomials. -/
theorem derivative_physicistsHermiteR_succ (n : ℕ) :
    (physicistsHermiteR (n + 1)).derivative = C (2 * ((n : ℝ) + 1)) * physicistsHermiteR n := by
  rw [physicistsHermiteR_def, derivative_map, derivative_physicistsHermite_succ,
    zsmul_eq_mul, ← C_eq_intCast, Polynomial.map_mul, Polynomial.map_C]
  simp [physicistsHermiteR_def]

/-- **Real physicists' Hermite ODE**: `H''_n + (-2 * X) * H'_n + C (2 * n) * H_n = 0`. -/
theorem physicistsHermiteR_ode (n : ℕ) :
    (physicistsHermiteR n).derivative.derivative + (-2 * X) * (physicistsHermiteR n).derivative +
      C (2 * (n : ℝ)) * physicistsHermiteR n = 0 := by
  have h := congrArg (Polynomial.map (Int.castRingHom ℝ)) (physicistsHermite_ode n)
  rw [Polynomial.map_zero, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul,
    Polynomial.map_mul, Polynomial.map_ofNat, map_X, zsmul_eq_mul, ← C_eq_intCast,
    Polynomial.map_mul, Polynomial.map_C, Function.iterate_succ_apply', Function.iterate_one,
    ← derivative_map, ← derivative_map] at h
  change (physicistsHermiteR n).derivative.derivative - 2 * X * (physicistsHermiteR n).derivative +
      C (Int.castRingHom ℝ (2 * (n : ℤ))) * physicistsHermiteR n = 0 at h
  simp only [eq_intCast, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast] at h; linear_combination h

private lemma hasDerivAt_hermite_rodrigues (n : ℕ) (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.exp (-t ^ 2) * (physicistsHermiteR n).eval t)
      (-Real.exp (-x ^ 2) * (physicistsHermiteR (n + 1)).eval x) x := by
  refine ((by simpa using (hasDerivAt_pow 2 x).fun_neg : HasDerivAt (fun t : ℝ ↦ -t ^ 2)
    (-(2 * x)) x).exp.mul ((physicistsHermiteR n).hasDerivAt x)).congr_deriv ?_
  have hs := congrArg (eval x ∘ Polynomial.map (Int.castRingHom ℝ))
    (physicistsHermite_succ_eq_two_mul_X_sub_derivative n)
  simp only [Function.comp_apply, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_ofNat,
    map_X, ← derivative_map, eval_sub, eval_mul, eval_ofNat, eval_X] at hs
  change (physicistsHermiteR (n + 1)).eval x =
    2 * x * (physicistsHermiteR n).eval x - (physicistsHermiteR n).derivative.eval x at hs
  linear_combination Real.exp (-x ^ 2) * hs

private lemma tendsto_hermite_rodrigues_atTop (n : ℕ) :
    Tendsto (fun t : ℝ ↦ Real.exp (-t ^ 2) * (physicistsHermiteR n).eval t) atTop (𝓝 0) := by
  have hpow : ∀ k : ℕ, Tendsto (fun t : ℝ ↦ t ^ k * Real.exp (-t ^ 2)) atTop (𝓝 0) := fun k ↦
    squeeze_zero_norm' (a := fun t : ℝ ↦ t ^ (k : ℝ) * Real.exp (-(1 : ℝ) * t)) (by
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg (by linarith) k),
        abs_of_pos (Real.exp_pos _), Real.rpow_natCast, neg_one_mul]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith))
        (pow_nonneg (by linarith) k))
      (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (k : ℝ) 1 zero_lt_one)
  rw [show (fun t : ℝ ↦ Real.exp (-t ^ 2) * (physicistsHermiteR n).eval t) = fun t : ℝ ↦
        ∑ k ∈ range (n + 1), (physicistsHermiteR n).coeff k * (t ^ k * Real.exp (-t ^ 2)) by
      ext t; rw [eval_eq_sum_range' (n := n + 1) (by simp), mul_sum]
      exact sum_congr rfl fun k _ ↦ by ring,
    show (0 : ℝ) = ∑ _k ∈ range (n + 1), (0 : ℝ) by simp]
  exact tendsto_finsetSum _ fun k _ ↦ by simpa using (hpow k).const_mul _

private lemma tendsto_hermite_rodrigues_atBot (n : ℕ) :
    Tendsto (fun t : ℝ ↦ Real.exp (-t ^ 2) * (physicistsHermiteR n).eval t) atBot (𝓝 0) := by
  rw [show (fun t : ℝ ↦ Real.exp (-t ^ 2) * (physicistsHermiteR n).eval t) =
      fun t : ℝ ↦ (-1 : ℝ) ^ n * (Real.exp (-(-t) ^ 2) * (physicistsHermiteR n).eval (-t)) by
    ext t; rw [neg_sq, eval_physicistsHermiteR, eval_physicistsHermiteR,
      physicistsHermite_aeval_neg, ← mul_assoc, mul_comm ((-1 : ℝ) ^ n), mul_assoc,
      ← mul_assoc ((-1 : ℝ) ^ n), ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]]
  simpa using ((tendsto_hermite_rodrigues_atTop n).comp tendsto_neg_atBot_atTop).const_mul _

private lemma exists_hasDerivAt_eq_zero_Ioi_of_continuous {f f' : ℝ → ℝ} {a : ℝ}
    (hf : Continuous f) (ha0 : f a = 0) (htop : Tendsto f atTop (𝓝 0))
    (hdiff : ∀ x > a, HasDerivAt f (f' x) x) : ∃ c > a, f' c = 0 := by
  have hpos : ∀ (g g' : ℝ → ℝ) (x₀ : ℝ), Continuous g → g a = 0 → Tendsto g atTop (𝓝 0) →
      (∀ x > a, HasDerivAt g (g' x) x) → a < x₀ → 0 < g x₀ → ∃ c > a, g' c = 0 :=
    fun g g' x₀ hg hga hgtop hgdiff hx₀a hgt ↦ by
      obtain ⟨M, hM⟩ := eventually_atTop.mp (hgtop.eventually (gt_mem_nhds hgt))
      set b := max M (x₀ + 1); have hxb : x₀ < b := by linarith [le_max_right M (x₀ + 1)]
      obtain ⟨c, hcIcc, hcmax⟩ := isCompact_Icc.exists_isMaxOn
        (Set.nonempty_Icc.mpr (hx₀a.trans hxb).le) hg.continuousOn
      have hcge : g x₀ ≤ g c := hcmax ⟨hx₀a.le, hxb.le⟩
      have hcIoo : c ∈ Set.Ioo a b :=
        ⟨lt_of_le_of_ne hcIcc.1 (fun h ↦ by linarith [h ▸ hcge]),
         lt_of_le_of_ne hcIcc.2 (fun h ↦ by linarith [h ▸ hcge, hM b (le_max_left M (x₀ + 1))])⟩
      exact ⟨c, hcIoo.1,
        (hcmax.isLocalMax (Icc_mem_nhds hcIoo.1 hcIoo.2)).hasDerivAt_eq_zero (hgdiff c hcIoo.1)⟩
  by_cases hzero : ∀ x > a, f x = 0
  · exact ⟨a + 1, by linarith, (hdiff (a + 1) (by linarith)).unique
      ((hasDerivAt_const (a + 1) (0 : ℝ)).congr_of_eventuallyEq
        (Filter.eventually_of_mem (Ioi_mem_nhds (by linarith)) fun x hx ↦ hzero x hx))⟩
  · push Not at hzero; obtain ⟨x₀, hx₀a, hx₀ne⟩ := hzero
    rcases lt_or_gt_of_ne hx₀ne with hneg | hgt
    · obtain ⟨c, hc, hfc⟩ := hpos (fun x ↦ -f x) (fun x ↦ -f' x) x₀ hf.neg (by simp [ha0])
        (by simpa using htop.neg) (fun x hx ↦ (hdiff x hx).fun_neg) hx₀a (neg_pos.mpr hneg)
      exact ⟨c, hc, neg_eq_zero.mp hfc⟩
    · exact hpos f f' x₀ hf ha0 htop hdiff hx₀a hgt

private lemma exists_strictMono_roots_physicistsHermiteR (n : ℕ) :
    ∃ r : Fin n → ℝ, StrictMono r ∧ ∀ i, (physicistsHermiteR n).eval (r i) = 0 := by
  induction n with
  | zero => exact ⟨Fin.elim0, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩
  | succ n ih =>
    cases n with
    | zero => exact ⟨fun _ ↦ 0, fun i j hij ↦ by omega, fun _ ↦ by simp⟩
    | succ m =>
      obtain ⟨r, hr_mono, hr_root⟩ := ih
      let F : ℝ → ℝ := fun t ↦ Real.exp (-t ^ 2) * (physicistsHermiteR (m + 1)).eval t
      let F' : ℝ → ℝ := fun t ↦ -Real.exp (-t ^ 2) * (physicistsHermiteR (m + 2)).eval t
      have hF_cont : Continuous F := (Real.continuous_exp.comp (continuous_pow 2).neg).mul
        (physicistsHermiteR (m + 1)).continuous
      have hF_diff : ∀ t, HasDerivAt F (F' t) t := hasDerivAt_hermite_rodrigues (m + 1)
      have hF_root : ∀ i, F (r i) = 0 := fun i ↦ by simp only [F, hr_root i, mul_zero]
      have hroot' : ∀ {c}, F' c = 0 → (physicistsHermiteR (m + 2)).eval c = 0 :=
        fun hc ↦ (mul_eq_zero.mp hc).resolve_left (neg_ne_zero.mpr (Real.exp_pos _).ne')
      obtain ⟨dl, hdl_gt, hdl_F⟩ := exists_hasDerivAt_eq_zero_Ioi_of_continuous (a := -r 0)
        (hF_cont.comp continuous_neg) (by simpa using hF_root 0)
        ((tendsto_hermite_rodrigues_atBot (m + 1)).comp tendsto_neg_atTop_atBot) (fun t _ ↦ by
          simpa [Function.comp_def] using (hF_diff (-t)).comp t (hasDerivAt_id t).fun_neg)
      have hmid : ∀ i : Fin m, ∃ c ∈ Set.Ioo (r i.castSucc) (r i.succ),
          (physicistsHermiteR (m + 2)).eval c = 0 := fun i ↦ by
        obtain ⟨c, hcIoo, hFc⟩ := exists_hasDerivAt_eq_zero (hr_mono i.castSucc_lt_succ)
          hF_cont.continuousOn ((hF_root i.castSucc).trans (hF_root i.succ).symm)
          (fun t _ ↦ hF_diff t)
        exact ⟨c, hcIoo, hroot' hFc⟩
      choose cm hcm_Ioo hcm_root using hmid
      obtain ⟨cr, hcr_gt, hcr_F⟩ := exists_hasDerivAt_eq_zero_Ioi_of_continuous hF_cont
        (hF_root (Fin.last m)) (tendsto_hermite_rodrigues_atTop (m + 1)) (fun t _ ↦ hF_diff t)
      let s : Fin (m + 2) → ℝ := Fin.cons (-dl) (Fin.snoc cm cr)
      refine ⟨s, Fin.strictMono_iff_lt_succ.mpr fun k ↦ lt_trans (b := r k) ?_ ?_, ?_⟩
      · exact Fin.cases (by simpa [s] using neg_lt.mp hdl_gt)
          (fun i ↦ by rw [← Fin.succ_castSucc]; simpa [s] using (hcm_Ioo i).2) k
      · exact Fin.lastCases (by simpa [s] using hcr_gt) (fun i ↦ by simpa [s] using (hcm_Ioo i).1) k
      · exact Fin.cases (by simpa [s] using hroot' (neg_eq_zero.mp hdl_F))
          (Fin.lastCases (by simpa [s] using hroot' hcr_F) (fun i ↦ by simpa [s] using hcm_root i))

private lemma hermite_splits_data (n : ℕ) :
    (physicistsHermiteR n).Splits ∧ (physicistsHermiteR n).roots.Nodup ∧
      (physicistsHermiteR n).roots.toFinset.card = n := by
  obtain ⟨r, hr_mono, hr_root⟩ := exists_strictMono_roots_physicistsHermiteR n
  have h := splits_nodup_of_injective_roots (physicistsHermiteR_ne_zero n)
    (natDegree_physicistsHermiteR n) hr_mono.injective hr_root
  exact ⟨h.1, h.2.1, h.2.2.1⟩

/-- Every real physicists' Hermite polynomial splits over `ℝ` with simple roots. -/
theorem splits_physicistsHermiteR (n : ℕ) : (physicistsHermiteR n).Splits :=
  (hermite_splits_data n).1

theorem nodup_roots_physicistsHermiteR (n : ℕ) : (physicistsHermiteR n).roots.Nodup :=
  (hermite_splits_data n).2.1

theorem separable_physicistsHermiteR (n : ℕ) : (physicistsHermiteR n).Separable :=
  (nodup_roots_iff_of_splits (physicistsHermiteR_ne_zero n) (splits_physicistsHermiteR n)).mp
    (nodup_roots_physicistsHermiteR n)

theorem card_roots_toFinset_physicistsHermiteR (n : ℕ) :
    (physicistsHermiteR n).roots.toFinset.card = n := (hermite_splits_data n).2.2

/-- The `k`-th smallest real zero of `physicistsHermiteR n`, ordered strictly increasingly. -/
def hermiteZero (n : ℕ) (k : Fin n) : ℝ :=
  (physicistsHermiteR n).roots.toFinset.orderEmbOfFin (card_roots_toFinset_physicistsHermiteR n) k

theorem hermiteZero_def (n : ℕ) (k : Fin n) :
    hermiteZero n k = (physicistsHermiteR n).roots.toFinset.orderEmbOfFin
      (card_roots_toFinset_physicistsHermiteR n) k := rfl

theorem strictMono_hermiteZero (n : ℕ) : StrictMono (hermiteZero n) :=
  ((physicistsHermiteR n).roots.toFinset.orderEmbOfFin
    (card_roots_toFinset_physicistsHermiteR n)).strictMono

theorem eval_hermiteZero (n : ℕ) (k : Fin n) :
    (physicistsHermiteR n).eval (hermiteZero n k) = 0 :=
  (mem_roots (physicistsHermiteR_ne_zero n)).mp
    (Multiset.mem_toFinset.mp (orderEmbOfFin_mem _ (card_roots_toFinset_physicistsHermiteR n) k))

theorem mem_roots_physicistsHermiteR_iff_exists_hermiteZero (n : ℕ) {x : ℝ} :
    x ∈ (physicistsHermiteR n).roots ↔ ∃ k : Fin n, hermiteZero n k = x :=
  ⟨fun hx ↦ by
      have h : x ∈ (↑(physicistsHermiteR n).roots.toFinset : Set ℝ) :=
        mem_coe.mpr (Multiset.mem_toFinset.mpr hx)
      rwa [← range_orderEmbOfFin _ (card_roots_toFinset_physicistsHermiteR n)] at h,
    fun ⟨k, hk⟩ ↦ hk ▸ Multiset.mem_toFinset.mp
      (orderEmbOfFin_mem _ (card_roots_toFinset_physicistsHermiteR n) k)⟩

/-- Every real polynomial is Lebesgue-integrable against the Gaussian weight `exp (-x ^ 2)`. -/
theorem integrable_eval_mul_exp_neg_sq (p : ℝ[X]) :
    Integrable (fun x : ℝ ↦ p.eval x * Real.exp (-x ^ 2)) :=
  (TauCeti.integrable_eval_mul_gaussianEnvelope 0 p (w := (2 : NNReal)⁻¹)
    (inv_ne_zero two_ne_zero)).congr (Filter.Eventually.of_forall fun _ ↦ by simp)

/-- **Gaussian orthogonality and squared `L²` norm** of physicists' Hermite polynomials. -/
theorem integral_physicistsHermiteR_mul_exp_neg_sq (m n : ℕ) :
    ∫ x : ℝ, (physicistsHermiteR m).eval x * (physicistsHermiteR n).eval x * Real.exp (-x ^ 2) =
      if m = n then (2 : ℝ) ^ n * (n ! : ℝ) * Real.sqrt Real.pi else 0 := by
  have hs2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
  have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt zero_le_two
  rw [show (fun x : ℝ ↦ (physicistsHermiteR m).eval x * (physicistsHermiteR n).eval x *
        Real.exp (-x ^ 2)) = fun x : ℝ ↦ (Real.sqrt 2) ^ (m + n) *
          (aeval (Real.sqrt 2 * x) (hermite m) * aeval (Real.sqrt 2 * x) (hermite n) *
            Real.exp (-((Real.sqrt 2 * x) ^ 2 / 2))) by
      ext x; rw [eval_physicistsHermiteR, eval_physicistsHermiteR,
        aeval_physicistsHermite_eq_hermite_real, aeval_physicistsHermite_eq_hermite_real,
        mul_pow, hsq2, show 2 * x ^ 2 / 2 = x ^ 2 by ring, pow_add]; ring,
    integral_const_mul, Measure.integral_comp_mul_left
      (fun u : ℝ ↦ aeval u (hermite m) * aeval u (hermite n) * Real.exp (-(u ^ 2 / 2)))
      (Real.sqrt 2), smul_eq_mul, abs_of_pos (inv_pos.mpr hs2),
    TauCeti.integral_hermite_mul_hermite_mul_gaussian]
  split_ifs with hmn
  · subst hmn; rw [Real.sqrt_mul zero_le_two, ← two_mul, pow_mul, hsq2]; field_simp [hs2.ne']
  · simp

/-- The linear functional `p ↦ ∫ x, p.eval x * w x ∂μ` on `ℝ[X]` for an integrable weight `w`. -/
def weightedIntegralLinearMap (w : ℝ → ℝ) (μ : Measure ℝ)
    (hw : ∀ p : ℝ[X], Integrable (fun x ↦ p.eval x * w x) μ) : ℝ[X] →ₗ[ℝ] ℝ where
  toFun p := ∫ x, p.eval x * w x ∂μ
  map_add' p q := by simp only [eval_add, add_mul]; exact integral_add (hw p) (hw q)
  map_smul' r p := by simp [mul_assoc, integral_const_mul]

/-- The Gaussian integral linear functional `p ↦ ∫ x, p.eval x * exp (-x ^ 2)` on `ℝ[X]`. -/
def hermiteIntegralLinearMap : ℝ[X] →ₗ[ℝ] ℝ :=
  weightedIntegralLinearMap (fun x ↦ Real.exp (-x ^ 2)) volume integrable_eval_mul_exp_neg_sq

@[simp, grind =] theorem hermiteIntegralLinearMap_apply (p : ℝ[X]) :
    hermiteIntegralLinearMap p = ∫ x : ℝ, p.eval x * Real.exp (-x ^ 2) := rfl

end PhysicistsHermiteReal

/-! ### Section 3: Universal Sturm–Liouville Discrete Orthogonality & Christoffel Weights -/

section SturmLiouvilleDiscrete

variable {F : Type*} [Field F]

/-- **Universal Sturm–Liouville discrete orthogonality** over any field `F`. -/
theorem sum_eval_mul_eval_div_c2_mul_deriv_sq_eq_zero {c₂ c₁ : F[X]} {P : ℕ → F[X]} {E : ℕ → F}
    {N : ℕ} {η : Fin N → F} {c : F} (hc : c ≠ 0) (hη : Function.Injective η)
    (hPN : P N = C c * Lagrange.nodal univ η)
    (hode : ∀ n ≤ N, c₂ * (P n).derivative.derivative + c₁ * (P n).derivative + C (E n) * P n = 0)
    (hdeg : ∀ n < N, (P n).degree < N) (hc2 : ∀ j : Fin N, c₂.eval (η j) ≠ 0)
    (hE : ∀ m < N, ∀ n < N, m ≠ n → E m ≠ E n) {m n : ℕ} (hm : m < N) (hn : n < N)
    (hmn : m ≠ n) :
    ∑ j : Fin N, (P m).eval (η j) * (P n).eval (η j) /
        (c₂.eval (η j) * ((P N).derivative.eval (η j)) ^ 2) = 0 := by
  let Q : F[X] := Lagrange.nodal univ η; let Q' : Fin N → F := fun k ↦ Q.derivative.eval (η k)
  have hQ'_ne : ∀ k, Q' k ≠ 0 :=
    fun k ↦ PaperLib.Algebra.eval_derivative_nodal_ne_zero hη.injOn (mem_univ k)
  have hPN' : ∀ k, (P N).derivative.eval (η k) = c * Q' k :=
    fun k ↦ by rw [hPN, derivative_C_mul, eval_mul, eval_C]
  have hc1_eq : ∀ k, c₁.eval (η k) = -(c₂.eval (η k) * ((derivative^[2] Q).eval (η k) / Q' k)) :=
    fun k ↦ by
      have hN := congrArg (eval (η k)) (hode N le_rfl)
      simp only [eval_add, eval_mul, eval_C, eval_zero, hPN',
        show (P N).eval (η k) = 0 by
          rw [hPN, eval_mul, eval_C, Lagrange.eval_nodal_at_node (mem_univ k), mul_zero],
        show (P N).derivative.derivative.eval (η k) = c * (derivative^[2] Q).eval (η k) by
          rw [hPN, derivative_C_mul, derivative_C_mul, eval_mul, eval_C]; rfl,
        mul_zero, add_zero] at hN
      have hN' : c₂.eval (η k) * (derivative^[2] Q).eval (η k) + c₁.eval (η k) * Q' k = 0 :=
        (mul_eq_zero.mp (by linear_combination hN)).resolve_left hc
      field_simp [hQ'_ne k]; linear_combination hN'
  let S : Fin N → Fin N → F := fun k l ↦
    (derivative^[2] (Lagrange.nodal (univ.erase l) η)).eval (η k) / Q' k +
      (c₁.eval (η k) / c₂.eval (η k)) *
        ((Lagrange.nodal (univ.erase l) η).derivative.eval (η k) / Q' k)
  have hS_symm : ∀ k l : Fin N, S k l = S l k := by
    have hoff : ∀ k l, k ≠ l → S k l = -2 / (η k - η l) ^ 2 := fun k l hkl ↦ by
      dsimp only [S, Q']
      rw [Lagrange.eval_derivative_nodal_erase_div_eval_derivative_nodal_of_ne
            hη.injOn (mem_univ l) (mem_univ k) hkl.symm,
        Lagrange.eval_second_derivative_nodal_erase_div_eval_derivative_nodal_of_ne_eq_sub
            hη.injOn (mem_univ l) (mem_univ k) hkl.symm, hc1_eq k]
      field_simp [hc2 k]; ring
    intro k l; by_cases hkl : k = l
    · subst hkl; rfl
    · rw [hoff k l hkl, hoff l k (Ne.symm hkl), show (η k - η l) ^ 2 = (η l - η k) ^ 2 by ring]
  let v : ℕ → Fin N → F := fun r l ↦ (P r).eval (η l) / Q' l
  have heig : ∀ r < N, ∀ k, ∑ l, S k l * v r l = -E r * (v r k / c₂.eval (η k)) := fun r hr k ↦ by
    have hrec := Lagrange.eq_sum_div_eval_derivative_nodal_mul_nodal_erase hη.injOn
      (by simpa using hdeg r hr : (P r).degree < (univ : Finset (Fin N)).card)
    have hode_r := congrArg (eval (η k)) (hode r hr.le)
    simp only [eval_add, eval_mul, eval_C, eval_zero] at hode_r
    rw [show ∑ l, S k l * v r l = ((P r).derivative.derivative.eval (η k) +
          (c₁.eval (η k) / c₂.eval (η k)) * (P r).derivative.eval (η k)) / Q' k by
      rw [show (P r).derivative.eval (η k) =
            ∑ l, v r l * (Lagrange.nodal (univ.erase l) η).derivative.eval (η k) by
            conv_lhs => rw [hrec, derivative_sum, eval_finsetSum]
            exact sum_congr rfl fun l _ ↦ by rw [derivative_C_mul, eval_mul, eval_C],
          show (P r).derivative.derivative.eval (η k) =
            ∑ l, v r l * (derivative^[2] (Lagrange.nodal (univ.erase l) η)).eval (η k) by
            conv_lhs => rw [hrec, derivative_sum, derivative_sum, eval_finsetSum]
            exact sum_congr rfl fun l _ ↦ by
              rw [derivative_C_mul, derivative_C_mul, eval_mul, eval_C]; rfl,
          mul_sum, ← sum_add_distrib, sum_div]
      exact sum_congr rfl fun l _ ↦ by dsimp only [S]; field_simp [hc2 k, hQ'_ne k]]
    dsimp only [v]; field_simp [hc2 k, hQ'_ne k]; linear_combination hode_r
  have hbil : -E n * ∑ k, v m k * v n k / c₂.eval (η k) =
      -E m * ∑ l, v m l * v n l / c₂.eval (η l) :=
    calc -E n * ∑ k, v m k * v n k / c₂.eval (η k)
        = ∑ k, v m k * ∑ l, S k l * v n l := by
            rw [mul_sum]; exact sum_congr rfl fun k _ ↦ by rw [heig n hn k]; ring
      _ = ∑ l, v n l * ∑ k, S l k * v m k := by
            simp_rw [mul_sum]; rw [sum_comm]
            exact sum_congr rfl fun l _ ↦ sum_congr rfl fun k _ ↦ by rw [hS_symm k l]; ring
      _ = -E m * ∑ l, v m l * v n l / c₂.eval (η l) := by
            rw [mul_sum]; exact sum_congr rfl fun l _ ↦ by rw [heig m hm l]; ring
  rw [show ∑ j, (P m).eval (η j) * (P n).eval (η j) /
        (c₂.eval (η j) * ((P N).derivative.eval (η j)) ^ 2) =
      (c ^ 2)⁻¹ * ∑ k, v m k * v n k / c₂.eval (η k) by
        rw [mul_sum]; exact sum_congr rfl fun j _ ↦ by
          rw [hPN' j]; dsimp only [v]; field_simp [hc, hQ'_ne j, hc2 j],
    (mul_eq_zero.mp (show (E m - E n) * ∑ k, v m k * v n k / c₂.eval (η k) = 0 by
      linear_combination hbil)).resolve_left (sub_ne_zero.mpr (hE m hm n hn hmn)), mul_zero]

/-- **Proportionality of Christoffel numbers to `1 / (c₂(η_j) * (P'_N(η_j))^2)`**. -/
theorem christoffelNumber_eq_const_div_c2_mul_deriv_sq {I : F[X] →ₗ[F] F} {c₂ c₁ : F[X]}
    {P : ℕ → F[X]} {E : ℕ → F} {N : ℕ} {η : Fin N → F} {c : F}
    (hc : c ≠ 0) (hη : Function.Injective η) (hPN : P N = C c * Lagrange.nodal univ η)
    (hode : ∀ n ≤ N, c₂ * (P n).derivative.derivative + c₁ * (P n).derivative + C (E n) * P n = 0)
    (hdeg : ∀ n < N, (P n).degree = n) (hc2 : ∀ j : Fin N, c₂.eval (η j) ≠ 0)
    (hE : ∀ m < N, ∀ n < N, m ≠ n → E m ≠ E n) (horth0 : ∀ n < N, 0 < n → I (P n) = 0)
    (hsum : ∑ l : Fin N, (c₂.eval (η l) * ((P N).derivative.eval (η l)) ^ 2)⁻¹ ≠ 0) (j : Fin N) :
    christoffelNumber I η j =
      (I 1 / ∑ l : Fin N, (c₂.eval (η l) * ((P N).derivative.eval (η l)) ^ 2)⁻¹) /
        (c₂.eval (η j) * ((P N).derivative.eval (η j)) ^ 2) := by
  have hNpos : 0 < N := Fin.pos j
  let w : Fin N → F := fun l ↦ (c₂.eval (η l) * ((P N).derivative.eval (η l)) ^ 2)⁻¹
  let a0 : F := (P 0).coeff 0
  have hP0_eq : P 0 = C a0 := eq_C_of_degree_le_zero (by rw [hdeg 0 hNpos]; exact le_refl 0)
  have ha0_ne : a0 ≠ 0 := fun h0 ↦ by simpa [hP0_eq, h0] using hdeg 0 hNpos
  obtain ⟨α, hα⟩ := exists_sum_C_mul_of_degree_lt hdeg (by
    rw [Lagrange.degree_basis hη.injOn (mem_univ j), card_fin]
    exact_mod_cast Nat.sub_lt hNpos one_pos)
  have hw_val : w j = α 0 * a0 * ∑ l, w l :=
    calc w j = ∑ l, w l * (Lagrange.basis univ η j).eval (η l) := by
            rw [sum_eq_single j (fun l _ hlj ↦ by
                rw [Lagrange.eval_basis_of_ne hlj.symm (mem_univ l), mul_zero])
              (fun hnot ↦ absurd (mem_univ j) hnot),
              Lagrange.eval_basis_self hη.injOn (mem_univ j), mul_one]
      _ = ∑ k ∈ range N, α k * ∑ l, w l * (P k).eval (η l) := by
            rw [hα]; simp_rw [eval_finsetSum, eval_mul, eval_C, mul_sum]; rw [sum_comm]
            exact sum_congr rfl fun k _ ↦ sum_congr rfl fun l _ ↦ by ring
      _ = α 0 * ∑ l, w l * (P 0).eval (η l) := by
            refine sum_eq_single 0 (fun k hk hk0 ↦ ?_)
              (fun hnot ↦ absurd (mem_range.mpr hNpos) hnot)
            have hdisc := sum_eval_mul_eval_div_c2_mul_deriv_sq_eq_zero hc hη hPN hode
              (fun r hr ↦ by rw [hdeg r hr]; exact_mod_cast hr) hc2 hE hNpos (mem_range.mp hk)
              (Ne.symm hk0)
            rw [show ∑ l, (P 0).eval (η l) * (P k).eval (η l) /
                  (c₂.eval (η l) * ((P N).derivative.eval (η l)) ^ 2) =
                a0 * ∑ l, w l * (P k).eval (η l) by
                  rw [mul_sum]; exact sum_congr rfl fun l _ ↦ by
                    rw [hP0_eq, eval_C]; dsimp only [w]; rw [div_eq_mul_inv]; ring] at hdisc
            rw [(mul_eq_zero.mp hdisc).resolve_left ha0_ne, mul_zero]
      _ = α 0 * a0 * ∑ l, w l := by
            rw [mul_assoc]; congr 1; rw [mul_sum]
            exact sum_congr rfl fun l _ ↦ by rw [hP0_eq, eval_C]; ring
  have hsum_w : ∑ l, w l ≠ 0 := hsum
  rw [show christoffelNumber I η j = α 0 * a0 * I 1 by
      rw [christoffelNumber_def, hα, map_sum, sum_eq_single 0 (fun k hk hk0 ↦ by
          rw [← smul_eq_C_mul, map_smul, horth0 k (mem_range.mp hk) (Nat.pos_of_ne_zero hk0),
            smul_zero]) (fun hnot ↦ absurd (mem_range.mpr hNpos) hnot),
        hP0_eq, ← C_mul, show C (α 0 * a0) = (α 0 * a0) • (1 : F[X]) by simp [smul_eq_C_mul],
        map_smul, smul_eq_mul],
    show (I 1 / ∑ l, w l) / (c₂.eval (η j) * ((P N).derivative.eval (η j)) ^ 2) =
      I 1 / (∑ l, w l) * w j by dsimp only [w]; rw [div_eq_mul_inv], hw_val]
  field_simp [hsum_w]
end SturmLiouvilleDiscrete

/-! ### Section 4: Classical Instantiations (Hermite, Laguerre, Jacobi, Chebyshev I) -/

section ClassicalInstantiations

private abbrev SLConclusion (I : ℝ[X] →ₗ[ℝ] ℝ) (c₂ : ℝ[X]) (P : ℕ → ℝ[X]) {N : ℕ}
    (η : Fin N → ℝ) : Prop :=
  (∀ m < N, ∀ n < N, m ≠ n → ∑ j : Fin N, (P m).eval (η j) * (P n).eval (η j) /
      (c₂.eval (η j) * ((P N).derivative.eval (η j)) ^ 2) = 0) ∧
  (∀ j : Fin N, christoffelNumber I η j =
    (I 1 / ∑ l : Fin N, (c₂.eval (η l) * ((P N).derivative.eval (η l)) ^ 2)⁻¹) /
      (c₂.eval (η j) * ((P N).derivative.eval (η j)) ^ 2))

private lemma sturmLiouville_real_package {I : ℝ[X] →ₗ[ℝ] ℝ} {c₂ c₁ : ℝ[X]} {P : ℕ → ℝ[X]}
    {E : ℕ → ℝ} {N : ℕ} {η : Fin N → ℝ} (hη : Function.Injective η)
    (hroot : ∀ j, (P N).eval (η j) = 0)
    (hode : ∀ n ≤ N, c₂ * (P n).derivative.derivative + c₁ * (P n).derivative + C (E n) * P n = 0)
    (hdeg : ∀ n ≤ N, (P n).degree = n) (hc2 : ∀ l : Fin N, 0 < c₂.eval (η l))
    (hE : ∀ m < N, ∀ n < N, m ≠ n → E m ≠ E n) (horth0 : ∀ n < N, 0 < n → I (P n) = 0) :
    SLConclusion I c₂ P η := by
  have hne : P N ≠ 0 := degree_ne_bot.mp (by rw [hdeg N le_rfl]; exact WithBot.coe_ne_bot)
  have hc : (P N).leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hne
  have hPN := (splits_nodup_of_injective_roots hne (natDegree_eq_of_degree_eq_some (hdeg N le_rfl))
    hη hroot).2.2.2
  exact ⟨fun m hm n hn hmn ↦ sum_eval_mul_eval_div_c2_mul_deriv_sq_eq_zero hc hη hPN hode
      (fun r hr ↦ by rw [hdeg r hr.le]; exact_mod_cast hr) (fun l ↦ (hc2 l).ne') hE hm hn hmn,
    fun j ↦ christoffelNumber_eq_const_div_c2_mul_deriv_sq hc hη hPN hode
      (fun r hr ↦ hdeg r hr.le) (fun l ↦ (hc2 l).ne') hE horth0
      (sum_pos (fun l _ ↦ inv_pos.mpr (mul_pos (hc2 l) (sq_pos_of_ne_zero (by
        rw [hPN, derivative_C_mul, eval_mul, eval_C]
        exact mul_ne_zero hc (PaperLib.Algebra.eval_derivative_nodal_ne_zero hη.injOn
          (mem_univ l))))))
        ⟨j, mem_univ j⟩).ne' j⟩

/-! #### 4.1 Physicists' Hermite (`η(x) = x`, `c₂ = 1`) -/

private lemma hermite_sl (N : ℕ) :
    SLConclusion hermiteIntegralLinearMap 1 physicistsHermiteR (hermiteZero N) :=
  sturmLiouville_real_package (c₁ := -2 * X) (E := fun k ↦ 2 * (k : ℝ))
    (strictMono_hermiteZero N).injective (eval_hermiteZero N)
    (fun k _ ↦ by simpa [one_mul] using physicistsHermiteR_ode k)
    (fun k _ ↦ degree_physicistsHermiteR k) (fun _ ↦ by simp)
    (fun a _ b _ hab heq ↦ hab (Nat.cast_injective (mul_left_cancel₀ (two_ne_zero' ℝ) heq)))
    (fun n _ hn0 ↦ by
      simpa [Nat.ne_of_lt hn0] using integral_physicistsHermiteR_mul_exp_neg_sq 0 n)

/-- Discrete orthogonality of physicists' Hermite polynomials at the zeros of `H_N`. -/
theorem sum_hermite_discrete_orthogonality {N m n : ℕ} (hm : m < N) (hn : n < N) (hmn : m ≠ n) :
    ∑ j : Fin N, (physicistsHermiteR m).eval (hermiteZero N j) *
        (physicistsHermiteR n).eval (hermiteZero N j) /
        ((physicistsHermiteR N).derivative.eval (hermiteZero N j)) ^ 2 = 0 := by
  simpa using (hermite_sl N).1 m hm n hn hmn

/-- Derivative-form Christoffel weight formula for physicists' Hermite quadrature. -/
theorem hermite_christoffelNumber_eq_const_div_sq {N : ℕ} (j : Fin N) :
    christoffelNumber hermiteIntegralLinearMap (hermiteZero N) j =
      (Real.sqrt Real.pi /
          ∑ l : Fin N, (((physicistsHermiteR N).derivative.eval (hermiteZero N l)) ^ 2)⁻¹) /
        ((physicistsHermiteR N).derivative.eval (hermiteZero N j)) ^ 2 := by
  simpa [show hermiteIntegralLinearMap 1 = Real.sqrt Real.pi by
    simpa using integral_physicistsHermiteR_mul_exp_neg_sq 0 0] using (hermite_sl N).2 j

/-! #### 4.2 Generalized Laguerre (`η(x) = x²`, `c₂ = X`) -/

/-- The Gamma-weight integral linear functional on `ℝ[X]` for `-1 < α`. -/
def genLaguerreIntegralLinearMap {α : ℝ} (hα : -1 < α) : ℝ[X] →ₗ[ℝ] ℝ :=
  weightedIntegralLinearMap (fun x ↦ x ^ α * Real.exp (-x)) (volume.restrict (Set.Ioi 0))
    (by exact integrableOn_poly_mul_laguerreWeight hα)

@[simp, grind =] theorem genLaguerreIntegralLinearMap_apply {α : ℝ} (hα : -1 < α) (p : ℝ[X]) :
    genLaguerreIntegralLinearMap hα p =
      ∫ x in Set.Ioi (0 : ℝ), p.eval x * (x ^ α * Real.exp (-x)) := rfl

private lemma genLaguerre_sl {α : ℝ} (hα : -1 < α) (N : ℕ) :
    SLConclusion (genLaguerreIntegralLinearMap hα) X (genLaguerre ℝ α) (genLaguerreZero α N) :=
  sturmLiouville_real_package (c₁ := C (α + 1) - X) (E := fun k ↦ (k : ℝ))
    (strictMono_genLaguerreZero hα N).injective (eval_genLaguerreZero hα N)
    (fun k _ ↦ genLaguerre_ode ℝ α k) (fun k _ ↦ degree_genLaguerre ℝ α k)
    (fun l ↦ by simpa using genLaguerreZero_pos hα N l)
    (fun a _ b _ hab heq ↦ hab (Nat.cast_injective heq))
    (fun n _ hn0 ↦ by simpa using integral_genLaguerre_mul_eq_zero hα (Nat.ne_of_lt hn0))

/-- Discrete orthogonality of generalized Laguerre polynomials (`-1 < α`). -/
theorem sum_genLaguerre_discrete_orthogonality {α : ℝ} (hα : -1 < α) {N m n : ℕ}
    (hm : m < N) (hn : n < N) (hmn : m ≠ n) :
    ∑ j : Fin N, (genLaguerre ℝ α m).eval (genLaguerreZero α N j) *
        (genLaguerre ℝ α n).eval (genLaguerreZero α N j) /
        (genLaguerreZero α N j *
          ((genLaguerre ℝ α N).derivative.eval (genLaguerreZero α N j)) ^ 2) = 0 := by
  simpa using (genLaguerre_sl hα N).1 m hm n hn hmn

/-- Derivative-form Christoffel weight formula for generalized Laguerre quadrature (`-1 < α`). -/
theorem genLaguerre_christoffelNumber_eq_const_div_sq {α : ℝ} (hα : -1 < α) {N : ℕ} (j : Fin N) :
    christoffelNumber (genLaguerreIntegralLinearMap hα) (genLaguerreZero α N) j =
      (Real.Gamma (α + 1) / ∑ l : Fin N, (genLaguerreZero α N l *
            ((genLaguerre ℝ α N).derivative.eval (genLaguerreZero α N l)) ^ 2)⁻¹) /
        (genLaguerreZero α N j *
          ((genLaguerre ℝ α N).derivative.eval (genLaguerreZero α N j)) ^ 2) := by
  simpa [show genLaguerreIntegralLinearMap hα 1 = Real.Gamma (α + 1) by
    simpa using integral_genLaguerre_mul hα 0 0] using (genLaguerre_sl hα N).2 j

/-! #### 4.3 Classical Jacobi (`η(x) = cos(2x)`, `c₂ = 1 - X²`) -/

/-- The Beta-weight integral linear functional on `ℝ[X]` for `-1 < α`, `-1 < β`. -/
def jacobiIntegralLinearMap {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) : ℝ[X] →ₗ[ℝ] ℝ where
  toFun p := ∫ x in (-1 : ℝ)..1, (1 - x) ^ α * (1 + x) ^ β * p.eval x
  map_add' p q := by
    simp only [eval_add, mul_add]
    exact intervalIntegral.integral_add
      (intervalIntegrable_jacobiWeight_mul hα hβ p.continuous.continuousOn)
      (intervalIntegrable_jacobiWeight_mul hα hβ q.continuous.continuousOn)
  map_smul' r p := by simp [mul_left_comm]

@[simp, grind =] theorem jacobiIntegralLinearMap_apply {α β : ℝ} (hα : -1 < α) (hβ : -1 < β)
    (p : ℝ[X]) : jacobiIntegralLinearMap hα hβ p =
      ∫ x in (-1 : ℝ)..1, (1 - x) ^ α * (1 + x) ^ β * p.eval x := rfl

private lemma jacobi_sl {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) (N : ℕ) :
    SLConclusion (jacobiIntegralLinearMap hα hβ) (1 - X ^ 2) (jacobiPoly ℝ α β)
      (jacobiZero α β N) :=
  sturmLiouville_real_package (c₁ := C (β - α) - C (α + β + 2) * X)
    (E := fun k ↦ (k : ℝ) * ((k : ℝ) + α + β + 1))
    (strictMono_jacobiZero hα hβ N).injective (eval_jacobiZero hα hβ N)
    (fun k _ ↦ jacobiPoly_ode ℝ α β k)
    (fun k _ ↦ by rw [degree_eq_natDegree (jacobiPoly_ne_zero_of_gt_neg_one hα β k),
        natDegree_jacobiPoly_of_gt_neg_one hα hβ k])
    (fun l ↦ by
      have hmem := jacobiZero_mem_Ioo hα hβ N l
      simp only [eval_sub, eval_one, eval_pow, eval_X]; nlinarith [hmem.1, hmem.2])
    (fun a _ b _ hab heq ↦ by
      have : (1 : ℝ) ≤ (a : ℝ) + (b : ℝ) := by exact_mod_cast (by omega : 1 ≤ a + b)
      exact mul_ne_zero (sub_ne_zero.mpr (Nat.cast_injective.ne hab)) (by linarith)
        (by linear_combination heq : ((a : ℝ) - (b : ℝ)) * ((a : ℝ) + (b : ℝ) + α + β + 1) = 0))
    (fun n _ hn0 ↦ by simpa using integral_jacobiPoly_mul_eq_zero hα hβ (Nat.ne_of_lt hn0))

/-- Discrete orthogonality of classical Jacobi polynomials (`-1 < α`, `-1 < β`). -/
theorem sum_jacobi_discrete_orthogonality {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) {N m n : ℕ}
    (hm : m < N) (hn : n < N) (hmn : m ≠ n) :
    ∑ j : Fin N, (jacobiPoly ℝ α β m).eval (jacobiZero α β N j) *
        (jacobiPoly ℝ α β n).eval (jacobiZero α β N j) /
        ((1 - (jacobiZero α β N j) ^ 2) *
          ((jacobiPoly ℝ α β N).derivative.eval (jacobiZero α β N j)) ^ 2) = 0 := by
  simpa using (jacobi_sl hα hβ N).1 m hm n hn hmn

/-- Derivative-form Christoffel weight formula for Jacobi quadrature (`-1 < α`, `-1 < β`). -/
theorem jacobi_christoffelNumber_eq_const_div_sq {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) {N : ℕ}
    (j : Fin N) :
    christoffelNumber (jacobiIntegralLinearMap hα hβ) (jacobiZero α β N) j =
      (2 ^ (α + β + 1) * ProbabilityTheory.beta (α + 1) (β + 1) /
          ∑ l : Fin N, ((1 - (jacobiZero α β N l) ^ 2) *
            ((jacobiPoly ℝ α β N).derivative.eval (jacobiZero α β N l)) ^ 2)⁻¹) /
        ((1 - (jacobiZero α β N j) ^ 2) *
          ((jacobiPoly ℝ α β N).derivative.eval (jacobiZero α β N j)) ^ 2) := by
  simpa [show jacobiIntegralLinearMap hα hβ 1 =
      2 ^ (α + β + 1) * ProbabilityTheory.beta (α + 1) (β + 1) by
    simpa using integral_jacobiPoly_zero_sq hα hβ] using (jacobi_sl hα hβ N).2 j

/-! #### 4.4 Chebyshev Polynomials of the First Kind (`T_N`, constant Christoffel weights) -/

/-- The `j`-th Chebyshev–Gauss node `cos ((2 * j + 1) / (2 * N) * π)` for `j : Fin N`. -/
def chebyshevTZero (N : ℕ) (j : Fin N) : ℝ :=
  Real.cos ((2 * (j : ℝ) + 1) / (2 * (N : ℝ)) * Real.pi)

theorem chebyshevTZero_def (N : ℕ) (j : Fin N) :
    chebyshevTZero N j = Real.cos ((2 * (j : ℝ) + 1) / (2 * (N : ℝ)) * Real.pi) := rfl

theorem strictAnti_chebyshevTZero (N : ℕ) : StrictAnti (chebyshevTZero N) := fun i j hij ↦ by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (Fin.pos i)
  have hmem : ∀ k : Fin N, (2 * (k : ℝ) + 1) / (2 * (N : ℝ)) * Real.pi ∈ Set.Icc 0 Real.pi := by
    intro k; have : (k : ℝ) + 1 ≤ N := by exact_mod_cast k.isLt
    exact ⟨by positivity, mul_le_of_le_one_left Real.pi_pos.le
      ((div_le_one (by positivity)).mpr (by linarith))⟩
  exact Real.strictAntiOn_cos (hmem i) (hmem j) (mul_lt_mul_of_pos_right
    (div_lt_div_of_pos_right (by have : (i : ℝ) < (j : ℝ) := Nat.cast_lt.mpr hij; linarith)
      (by positivity)) Real.pi_pos)

@[simp] theorem eval_chebyshevTZero (N : ℕ) (j : Fin N) :
    (Chebyshev.T ℝ N).eval (chebyshevTZero N j) = 0 := by
  rw [chebyshevTZero_def, Chebyshev.T_real_cos, show ((N : ℤ) : ℝ) = (N : ℝ) by norm_cast,
    show (N : ℝ) * ((2 * (j : ℝ) + 1) / (2 * (N : ℝ)) * Real.pi) =
      (j : ℝ) * Real.pi + Real.pi / 2 by field_simp [Nat.cast_ne_zero.mpr (Fin.pos j).ne'],
    Real.cos_add_pi_div_two, Real.sin_nat_mul_pi, neg_zero]

/-- **Trigonometric derivative identity**: `sin^2 x * (T'_N(cos x))^2 = N^2 * sin^2 (N * x)`. -/
theorem sin_sq_mul_chebyshevT_deriv_sq (N : ℕ) (x : ℝ) :
    Real.sin x ^ 2 * ((Chebyshev.T ℝ N).derivative.eval (Real.cos x)) ^ 2 =
      (N : ℝ) ^ 2 * Real.sin ((N : ℝ) * x) ^ 2 := by
  have h1 : (Chebyshev.T ℝ N).derivative.eval (Real.cos x) * Real.sin x =
      (N : ℝ) * Real.sin ((N : ℝ) * x) := by
    rw [Chebyshev.T_derivative_eq_U, eval_mul, eval_intCast, mul_assoc, Chebyshev.U_real_cos]
    push_cast; ring_nf
  rw [show Real.sin x ^ 2 * ((Chebyshev.T ℝ N).derivative.eval (Real.cos x)) ^ 2 =
      ((Chebyshev.T ℝ N).derivative.eval (Real.cos x) * Real.sin x) ^ 2 by ring, h1]; ring

/-- At every Chebyshev–Gauss node, `(1 - η_j^2) * (T'_N(η_j))^2 = N^2` independently of `j`. -/
theorem one_sub_sq_mul_chebyshevT_deriv_sq_at_zero (N : ℕ) (j : Fin N) :
    (1 - chebyshevTZero N j ^ 2) *
      ((Chebyshev.T ℝ N).derivative.eval (chebyshevTZero N j)) ^ 2 = (N : ℝ) ^ 2 := by
  set θ : ℝ := (2 * (j : ℝ) + 1) / (2 * (N : ℝ)) * Real.pi
  rw [show 1 - chebyshevTZero N j ^ 2 = Real.sin θ ^ 2 by
        rw [chebyshevTZero_def]; linarith [Real.sin_sq_add_cos_sq θ],
    chebyshevTZero_def, sin_sq_mul_chebyshevT_deriv_sq,
    show (N : ℝ) * θ = (j : ℝ) * Real.pi + Real.pi / 2 by
      dsimp only [θ]; field_simp [Nat.cast_ne_zero.mpr (Fin.pos j).ne'],
    Real.sin_add_pi_div_two, Real.cos_nat_mul_pi,
    show ((-1 : ℝ) ^ (j : ℕ)) ^ 2 = 1 by rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow],
    mul_one]

/-- The Chebyshev first-kind integral linear functional `p ↦ ∫ x, p.eval x ∂Chebyshev.measureT`. -/
def chebyshevTIntegralLinearMap : ℝ[X] →ₗ[ℝ] ℝ :=
  weightedIntegralLinearMap (fun _ ↦ 1) Chebyshev.measureT
    (fun p ↦ by simpa using Chebyshev.integrable_measureT p.continuous.continuousOn)

@[simp, grind =] theorem chebyshevTIntegralLinearMap_apply (p : ℝ[X]) :
    chebyshevTIntegralLinearMap p = ∫ x, p.eval x ∂Chebyshev.measureT := by
  simp [chebyshevTIntegralLinearMap, weightedIntegralLinearMap]

private lemma chebyshevT_sl (N : ℕ) :
    SLConclusion chebyshevTIntegralLinearMap (1 - X ^ 2) (fun k ↦ Chebyshev.T ℝ k)
      (chebyshevTZero N) :=
  sturmLiouville_real_package (c₁ := -X) (E := fun k ↦ (k : ℝ) ^ 2)
    (strictAnti_chebyshevTZero N).injective (eval_chebyshevTZero N)
    (fun k _ ↦ by
      have h := Chebyshev.one_sub_X_sq_mul_derivative_derivative_T_eq_poly_in_T (R := ℝ) (k : ℤ)
      simp only [Function.iterate_succ_apply', Function.iterate_zero, id_eq, Int.cast_natCast,
        ← C_eq_natCast, ← C_pow] at h; linear_combination h)
    (fun k _ ↦ by simp [Chebyshev.degree_T])
    (fun l ↦ by
      have h := one_sub_sq_mul_chebyshevT_deriv_sq_at_zero N l
      have : (0 : ℝ) < (N : ℝ) ^ 2 := sq_pos_of_ne_zero (Nat.cast_ne_zero.mpr (Fin.pos l).ne')
      have := sq_nonneg ((Chebyshev.T ℝ N).derivative.eval (chebyshevTZero N l))
      simp only [eval_sub, eval_one, eval_pow, eval_X]; nlinarith)
    (fun a _ b _ hab heq ↦
      hab (Nat.cast_injective ((sq_eq_sq₀ (Nat.cast_nonneg a) (Nat.cast_nonneg b)).mp heq)))
    (fun n _ hn0 ↦ by
      simpa using Chebyshev.integral_eval_T_real_measureT_of_ne_zero (n := (n : ℤ))
        (Int.natCast_ne_zero.mpr hn0.ne'))

/-- Constant Christoffel weights for Chebyshev–Gauss quadrature: `π / N`. -/
theorem chebyshevT_christoffelNumber_eq_pi_div {N : ℕ} (j : Fin N) :
    christoffelNumber chebyshevTIntegralLinearMap (chebyshevTZero N) j = Real.pi / N := by
  have hprop := (chebyshevT_sl N).2 j
  simp only [eval_sub, eval_one, eval_pow, eval_X, one_sub_sq_mul_chebyshevT_deriv_sq_at_zero,
    sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    show chebyshevTIntegralLinearMap 1 = Real.pi by
      simpa [Chebyshev.T_zero] using Chebyshev.integral_eval_T_real_measureT_zero] at hprop
  rw [hprop]; field_simp [Nat.cast_ne_zero.mpr (Fin.pos j).ne']

/-- Derivative-form Christoffel weight formula for Chebyshev–Gauss quadrature. -/
theorem chebyshevT_christoffelNumber_eq_const_div_sq {N : ℕ} (j : Fin N) :
    christoffelNumber chebyshevTIntegralLinearMap (chebyshevTZero N) j =
      (Real.pi * N) / ((1 - chebyshevTZero N j ^ 2) *
          ((Chebyshev.T ℝ N).derivative.eval (chebyshevTZero N j)) ^ 2) := by
  rw [chebyshevT_christoffelNumber_eq_pi_div j, one_sub_sq_mul_chebyshevT_deriv_sq_at_zero N j]
  field_simp [Nat.cast_ne_zero.mpr (Fin.pos j).ne']

/-- Discrete orthogonality of Chebyshev polynomials of the first kind at `chebyshevTZero N`. -/
theorem sum_chebyshevT_discrete_orthogonality {N m n : ℕ} (hm : m < N) (hn : n < N) (hmn : m ≠ n) :
    ∑ j : Fin N, (Chebyshev.T ℝ m).eval (chebyshevTZero N j) *
        (Chebyshev.T ℝ n).eval (chebyshevTZero N j) = 0 := by
  have hdisc := (chebyshevT_sl N).1 m hm n hn hmn
  simp only [eval_sub, eval_one, eval_pow, eval_X,
    one_sub_sq_mul_chebyshevT_deriv_sq_at_zero, ← sum_div] at hdisc
  exact (div_eq_zero_iff.mp hdisc).resolve_right
    (pow_ne_zero 2 (Nat.cast_ne_zero.mpr (lt_of_le_of_lt (Nat.zero_le m) hm).ne'))

/-- Exact match with `Polynomial.Chebyshev.integral_eq_sumZeroes`. -/
theorem chebyshevT_sumZeroes_eq {N : ℕ} (hN : N ≠ 0) {f : ℝ[X]} (hf : f.degree < 2 * N) :
    Chebyshev.sumZeroes N f = (Real.pi / N) * ∑ j : Fin N, f.eval (chebyshevTZero N j) := by
  have hne : Chebyshev.T ℝ N ≠ 0 := degree_ne_bot.mp (by rw [Chebyshev.degree_T]; simp)
  have horth : ∀ Q : ℝ[X], Q.degree < N →
      chebyshevTIntegralLinearMap (Chebyshev.T ℝ N * Q) = 0 := fun Q hQ ↦ by
    obtain ⟨α, hα⟩ := exists_sum_C_mul_of_degree_lt (P := fun k ↦ Chebyshev.T ℝ k)
      (fun k _ ↦ by simp [Chebyshev.degree_T]) hQ
    rw [hα, mul_sum, map_sum]; refine sum_eq_zero fun k hk ↦ ?_
    rw [show Chebyshev.T ℝ N * (C (α k) * Chebyshev.T ℝ k) =
          α k • (Chebyshev.T ℝ N * Chebyshev.T ℝ k) by rw [smul_eq_C_mul]; ring,
      map_smul, smul_eq_mul, chebyshevTIntegralLinearMap_apply]
    simp_rw [eval_mul]
    rw [Chebyshev.integral_eval_T_real_mul_eval_T_real_measureT_of_ne
      (by have := mem_range.mp hk; omega), mul_zero]
  rw [← Chebyshev.integral_eq_sumZeroes hN hf, ← chebyshevTIntegralLinearMap_apply,
    quadrature_exact_of_degree_lt_two_mul (leadingCoeff_ne_zero.mpr hne)
      (strictAnti_chebyshevTZero N).injective
      (splits_nodup_of_injective_roots hne
        (natDegree_eq_of_degree_eq_some (by simp [Chebyshev.degree_T]))
        (strictAnti_chebyshevTZero N).injective (eval_chebyshevTZero N)).2.2.2 horth hf, mul_sum]
  exact sum_congr rfl fun j _ ↦ by rw [chebyshevT_christoffelNumber_eq_pi_div j]

/-! #### 4.5 Non-Vacuity Witnesses -/

/-- Non-vacuity witness at `N = 1`: `hermiteZero 1 0 = 0` and its Christoffel number is `√π`. -/
theorem christoffelNumber_hermite_one :
    hermiteZero 1 0 = 0 ∧
      christoffelNumber hermiteIntegralLinearMap (hermiteZero 1) 0 = Real.sqrt Real.pi :=
  ⟨by simpa [physicistsHermiteR_one] using eval_hermiteZero 1 0,
   by rw [hermite_christoffelNumber_eq_const_div_sq 0]; simp [physicistsHermiteR_one]⟩

/-- Non-vacuity witness for `not_threeTermRecurrence_of_coprime_of_pos_natDegree`. -/
theorem not_threeTermRecurrence_witness :
    let P : ℕ → ℝ[X] := fun n ↦ if n = 0 then X else X ^ (n + 1) + 1
    ¬ ∃ a b c : ℕ → ℝ, (∀ n, a n ≠ 0) ∧
      X * P 0 = C (a 0) * P 1 + C (b 0) * P 0 ∧
      ∀ n, X * P (n + 1) =
        C (a (n + 1)) * P (n + 2) + C (b (n + 1)) * P (n + 1) + C (c (n + 1)) * P n :=
  not_threeTermRecurrence_of_eval_eq_zero_of_ne_zero
    (P := fun n ↦ if n = 0 then X else X ^ (n + 1) + 1) (x := (0 : ℝ)) (by simp) (by simp)
end ClassicalInstantiations
end Polynomial

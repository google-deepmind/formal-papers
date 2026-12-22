module

public import PaperLib.Analysis.Polynomial.DualBernstein.GramMatrix
public import PaperLib.Analysis.OrthogonalPolynomials.ShiftedJacobi

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.Polynomial
import TauCeti.Analysis.SpecialFunctions.Beta.Basic

/-!
# Jüttler's Orthogonal Atoms for Univariate Dual Bernstein Polynomials

Constructs Jüttler's (1998) orthogonal polynomial atoms `Polynomial.dualBernsteinAtom L k` on
`[0, 1]`, identifies them with `(-1)^L X^k` times shifted Jacobi polynomials
`Polynomial.shiftedJacobiPoly ℝ (2 * k + 2) 1 (L - k)`, establishes mutual `L²([0, 1])`
orthogonality and squared norms `(2 * k + 1)⁻¹` via iterated Rodrigues integration by parts,
and derives the diagonalizing matrix identity `A * G * Aᵀ = diag((2 * k + 1)⁻¹)`.

## Main declarations

* `Polynomial.dualBernsteinAtom`, `Polynomial.dualBernsteinAtom_def`,
  `Polynomial.dualBernsteinAtom_eq_mul_shiftedJacobiPoly`,
  `Polynomial.natDegree_dualBernsteinAtom_le`.
* `Polynomial.integral_Icc_dualBernsteinAtom_mul_eq_zero`,
  `Polynomial.integral_Icc_dualBernsteinAtom_sq`.
* `Polynomial.dualBernsteinAtomMat`, `Polynomial.dualBernsteinAtomMat_apply`,
  `Polynomial.dualBernsteinAtom_eq_sum_bernstein`,
  `Polynomial.dualBernsteinAtomMat_mul_gram_mul_transpose`.

## References

* Bart Jacobs, Dario Stein, *Overdrawing Urns using Categories of Signed Probabilities*,
  arXiv:2312.12453 (2023) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Finset MeasureTheory Set
open scoped BigOperators Nat Matrix

namespace Polynomial

/-! ### Jüttler orthogonal atoms and explicit dual Bernstein basis -/

/-- Orthogonal basis atom `p_{L, k}(X)` in Jüttler's (1998) explicit dual Bernstein construction:
`∑ j ∈ Icc k L, (-1)^j choose(L + k + 1, L - j) choose(L - k, L - j) X^j (1 - X)^{L - j}`. -/
def dualBernsteinAtom (L k : ℕ) : ℝ[X] :=
  ∑ j ∈ Finset.Icc k L,
    C ((-1 : ℝ) ^ j * ((L + k + 1).choose (L - j) : ℝ) * ((L - k).choose (L - j) : ℝ)) *
      X ^ j * (1 - X) ^ (L - j)

theorem dualBernsteinAtom_def (L k : ℕ) :
    dualBernsteinAtom L k = ∑ j ∈ Finset.Icc k L,
      C ((-1 : ℝ) ^ j * ((L + k + 1).choose (L - j) : ℝ) * ((L - k).choose (L - j) : ℝ)) *
        X ^ j * (1 - X) ^ (L - j) := (rfl)

theorem dualBernsteinAtom_eq_mul_shiftedJacobiPoly {L k : ℕ} (hk : k ≤ L) :
    dualBernsteinAtom L k =
      C ((-1 : ℝ) ^ L) * X ^ k * shiftedJacobiPoly ℝ (2 * k + 2) 1 (L - k) := by
  rw [dualBernsteinAtom_def, shiftedJacobiPoly_def,
    jacobiPoly_comp_two_mul_X_sub_one ℝ ((1 : ℝ) - 1) ((2 * k + 2 : ℝ) - 1) (L - k)]
  rw [mul_sum]
  refine Finset.sum_nbij' (fun j ↦ j - k) (fun m ↦ k + m)
    (fun j hj ↦ ?_) (fun m hm ↦ ?_) (fun j hj ↦ ?_) (fun m _ ↦ by omega) (fun j hj ↦ ?_)
  · have hj' := Finset.mem_Icc.mp hj
    exact Finset.mem_range.mpr (by omega)
  · have hm' := Finset.mem_range.mp hm
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  · have hj' := Finset.mem_Icc.mp hj
    omega
  · have hj' := Finset.mem_Icc.mp hj
    have hmle : j - k ≤ L - k := by omega
    have hch_ne : ((L - k).choose (j - k) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.choose_pos hmle).ne'
    have hLmj : L - k - (j - k) = L - j := by omega
    have hpow : (-1 : ℝ) ^ L * (-1 : ℝ) ^ (L - j) = (-1 : ℝ) ^ j := by
      rw [← pow_add, show L + (L - j) = j + 2 * (L - j) by omega, pow_add, pow_mul,
        neg_one_sq, one_pow, mul_one]
    have hrc1 : Ring.choose ((1 : ℝ) - 1 + (L - k : ℕ)) (j - k) =
        ((L - k).choose (j - k) : ℝ) := by
      simp [Ring.choose_natCast]
    have hrc2 : Ring.choose ((2 * k + 2 : ℝ) - 1 + (L - k : ℕ)) (L - k - (j - k)) =
        ((L + k + 1).choose (L - j) : ℝ) := by
      have hc : (2 * (k : ℝ) + 2 - 1 + ((L - k : ℕ) : ℝ)) = ((L + k + 1 : ℕ) : ℝ) := by
        rw [Nat.cast_sub hk]
        push_cast
        ring
      rw [hLmj, hc, Ring.choose_natCast]
    have hsym : ((L - k).choose (j - k) : ℝ) = ((L - k).choose (L - j) : ℝ) := by
      rw [← Nat.choose_symm hmle, hLmj]
    rw [bernsteinPolynomial, hrc1, hrc2, hLmj]
    calc
      C ((-1 : ℝ) ^ j * ((L + k + 1).choose (L - j) : ℝ) * ((L - k).choose (L - j) : ℝ)) *
          X ^ j * (1 - X) ^ (L - j)
          =      C ((-1 : ℝ) ^ L * (-1 : ℝ) ^ (L - j) * ((L + k + 1).choose (L - j) : ℝ) *
              (((L - k).choose (j - k) : ℝ) / ((L - k).choose (j - k) : ℝ) *
                ((L - k).choose (j - k) : ℝ))) * (X ^ k * X ^ (j - k)) * (1 - X) ^ (L - j) := by
            rw [hpow, div_self hch_ne, one_mul, hsym, ← pow_add, Nat.add_sub_of_le hj'.1]
      _ = C ((-1 : ℝ) ^ L) * X ^ k *
            (C ((-1 : ℝ) ^ (L - j) * ((L - k).choose (j - k) : ℝ) *
              ((L + k + 1).choose (L - j) : ℝ) / ((L - k).choose (j - k) : ℝ)) *
              (((L - k).choose (j - k) : ℝ[X]) * X ^ (j - k) * (1 - X) ^ (L - j))) := by
            rw [show (-1 : ℝ) ^ (L - j) * ((L - k).choose (j - k) : ℝ) *
                ((L + k + 1).choose (L - j) : ℝ) / ((L - k).choose (j - k) : ℝ) =
                (-1 : ℝ) ^ (L - j) * ((L + k + 1).choose (L - j) : ℝ) by
              field_simp [hch_ne], ← C_eq_natCast, div_self hch_ne, one_mul]
            simp only [map_mul]
            ring

theorem natDegree_dualBernsteinAtom_le (L k : ℕ) : (dualBernsteinAtom L k).natDegree ≤ L := by
  have h1X : (1 - X : ℝ[X]).natDegree ≤ 1 := (natDegree_sub_le 1 X).trans (by simp)
  rw [dualBernsteinAtom_def]
  refine natDegree_sum_le_of_forall_le _ _ fun j hj ↦ ?_
  have hj' := Finset.mem_Icc.mp hj
  refine (natDegree_mul_le).trans ?_
  refine (add_le_add ((natDegree_C_mul_le _ _).trans (natDegree_X_pow_le j))
    ((natDegree_pow_le).trans (Nat.mul_le_mul_left _ h1X))).trans ?_
  omega

/-- Mutual `L²([0, 1])` orthogonality of distinct atoms `dualBernsteinAtom L k`. -/
theorem integral_Icc_dualBernsteinAtom_mul_eq_zero {L k m : ℕ} (hk : k ≤ L) (hm : m ≤ L)
    (hkm : k ≠ m) :
    ∫ x in Icc (0 : ℝ) 1,
      (dualBernsteinAtom L k).eval x * (dualBernsteinAtom L m).eval x = 0 := by
  wlog hlt : k < m generalizing k m
  · have hmltk : m < k := lt_of_le_of_ne (not_lt.mp hlt) hkm.symm
    simpa only [mul_comm] using this hm hk hkm.symm hmltk
  let P : ℝ[X] := X ^ (m - k - 1) * shiftedJacobiPoly ℝ (2 * m + 2) 1 (L - m)
  have hPdeg : P.natDegree < L - k := by
    have hJ : (shiftedJacobiPoly ℝ (2 * m + 2) 1 (L - m)).natDegree ≤ L - m :=
      natDegree_shiftedJacobiPoly_le ℝ _ _ _
    refine (natDegree_mul_le).trans_lt ?_
    refine (add_le_add (natDegree_X_pow_le _) hJ).trans_lt ?_
    omega
  have hderiv : derivative^[L - k] P = 0 := iterate_derivative_eq_zero hPdeg
  have hfun : ∀ x : ℝ,
      (dualBernsteinAtom L k).eval x * (dualBernsteinAtom L m).eval x =
        P.eval x * (shiftedJacobiPoly ℝ (2 * (k : ℝ) + 2) 1 (L - k)).eval x *
          (x ^ ((2 * (k : ℝ) + 2) - 1) * (1 - x) ^ ((1 : ℝ) - 1)) := by
    intro x
    rw [dualBernsteinAtom_eq_mul_shiftedJacobiPoly hk,
      dualBernsteinAtom_eq_mul_shiftedJacobiPoly hm]
    simp only [P, eval_mul, eval_C, eval_pow, eval_X, sub_self, Real.rpow_zero, mul_one]
    have hxpow : ((-1 : ℝ) ^ L * x ^ k) * ((-1 : ℝ) ^ L * x ^ m) =
        x ^ (m - k - 1) * x ^ ((2 * (k : ℝ) + 2) - 1) := by
      have h1 : (-1 : ℝ) ^ L * (-1 : ℝ) ^ L = 1 := by
        rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
      have h2 : (2 * (k : ℝ) + 2 - 1) = ((2 * k + 1 : ℕ) : ℝ) := by
        push_cast
        ring
      rw [h2, Real.rpow_natCast, mul_mul_mul_comm, h1, one_mul, ← pow_add, ← pow_add,
        show k + m = (m - k - 1) + (2 * k + 1) by omega]
    calc
      ((-1 : ℝ) ^ L * x ^ k * (shiftedJacobiPoly ℝ (2 * k + 2) 1 (L - k)).eval x) *
          ((-1 : ℝ) ^ L * x ^ m * (shiftedJacobiPoly ℝ (2 * m + 2) 1 (L - m)).eval x)
          = ((-1 : ℝ) ^ L * x ^ k) * ((-1 : ℝ) ^ L * x ^ m) *
              ((shiftedJacobiPoly ℝ (2 * (k : ℝ) + 2) 1 (L - k)).eval x *
                (shiftedJacobiPoly ℝ (2 * m + 2) 1 (L - m)).eval x) := by ring
      _ = x ^ (m - k - 1) * x ^ ((2 * (k : ℝ) + 2) - 1) *
            ((shiftedJacobiPoly ℝ (2 * (k : ℝ) + 2) 1 (L - k)).eval x *
              (shiftedJacobiPoly ℝ (2 * m + 2) 1 (L - m)).eval x) := by
            rw [hxpow]
      _ = _ := by ring
  simp_rw [hfun]
  have ha : (0 : ℝ) < 2 * (k : ℝ) + 2 := by positivity
  have hk_eq : shiftedJacobiPoly ℝ (2 * k + 2) 1 (L - k) =
      shiftedJacobiPoly ℝ (2 * (k : ℝ) + 2) 1 (L - k) := rfl
  rw [hk_eq, integral_Icc_poly_mul_shiftedJacobiPoly_eq_iteratedDeriv ha one_pos (L - k) P,
    hderiv]
  simp

private lemma iteratedDeriv_eval_poly (P : ℝ[X]) (m : ℕ) (x : ℝ) :
    iteratedDeriv m (fun t : ℝ ↦ P.eval t) x = (derivative^[m] P).eval x := by
  induction m generalizing P with
  | zero => simp
  | succ m ih =>
    have hderiv : deriv (fun u : ℝ ↦ P.eval u) = fun t ↦ P.derivative.eval t := by
      ext t
      exact (P.hasDerivAt t).deriv
    rw [congrFun (iteratedDeriv_succ' (f := fun t : ℝ ↦ P.eval t) (n := m)) x,
      hderiv, ih P.derivative, Function.iterate_succ_apply]

private lemma derivative_X_pow_succ_mul (d : ℕ) (H : ℝ[X]) :
    (X ^ (d + 1) * H).derivative = X ^ d * (C ((d + 1 : ℕ) : ℝ) * H + X * H.derivative) := by
  rw [derivative_mul, derivative_X_pow, Nat.add_sub_cancel, pow_succ]
  ring

private lemma derivative_one_sub_pow_succ_mul (d : ℕ) (H : ℝ[X]) :
    (H * (1 - X) ^ (d + 1)).derivative =
      (H.derivative * (1 - X) - C ((d + 1 : ℕ) : ℝ) * H) * (1 - X) ^ d := by
  rw [derivative_mul, derivative_pow, derivative_sub, derivative_one, derivative_X, zero_sub,
    Nat.add_sub_cancel, pow_succ]
  ring

private lemma dvd_iterate_derivative_X_pow (P : ℝ[X]) (p : ℕ) :
    ∀ m ≤ p, X ^ (p - m) ∣ derivative^[m] (X ^ p * P) := by
  intro m hm
  induction m with
  | zero => exact ⟨P, by simp⟩
  | succ m ih =>
    obtain ⟨H, hH⟩ := ih (Nat.le_of_succ_le hm)
    have hpm : p - m = (p - (m + 1)) + 1 := by omega
    rw [Function.iterate_succ_apply', hH, hpm, derivative_X_pow_succ_mul]
    exact dvd_mul_right _ _

private lemma dvd_iterate_derivative_one_sub_pow (P : ℝ[X]) (q : ℕ) :
    ∀ m ≤ q, (1 - X) ^ (q - m) ∣ derivative^[m] (P * (1 - X) ^ q) := by
  intro m hm
  induction m with
  | zero => exact ⟨P, mul_comm _ _⟩
  | succ m ih =>
    obtain ⟨H, hH⟩ := ih (Nat.le_of_succ_le hm)
    have hqm : q - m = (q - (m + 1)) + 1 := by omega
    rw [Function.iterate_succ_apply', hH, hqm, mul_comm ((1 - X) ^ _),
      derivative_one_sub_pow_succ_mul]
    exact dvd_mul_left _ _

/-- Exact Beta-function integral `∫ x in [0, 1], x^a * (1 - x)^b = a! * b! / (a + b + 1)!`. -/
theorem integral_Icc_pow_mul_one_sub_pow (a b : ℕ) :
    ∫ x in Icc (0 : ℝ) 1, x ^ a * (1 - x) ^ b =
      ((a ! : ℝ) * (b ! : ℝ)) / (((a + b + 1)! : ℕ) : ℝ) := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  have hcongr : ∫ x in (0 : ℝ)..1, x ^ a * (1 - x) ^ b =
      ∫ x in (0 : ℝ)..1, x ^ (((a + 1 : ℕ) : ℝ) - 1) * (1 - x) ^ (((b + 1 : ℕ) : ℝ) - 1) := by
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    simp only [Nat.cast_add, Nat.cast_one, add_sub_cancel_right, Real.rpow_natCast]
  rw [hcongr, TauCeti.integral_rpow_mul_one_sub_rpow (by positivity) (by positivity),
    ProbabilityTheory.beta]
  have hG1 : Real.Gamma ((a + 1 : ℕ) : ℝ) = (a ! : ℝ) := by
    rw [Nat.cast_add, Nat.cast_one, Real.Gamma_nat_eq_factorial]
  have hG2 : Real.Gamma ((b + 1 : ℕ) : ℝ) = (b ! : ℝ) := by
    rw [Nat.cast_add, Nat.cast_one, Real.Gamma_nat_eq_factorial]
  have hG3 : Real.Gamma (((a + 1 : ℕ) : ℝ) + ((b + 1 : ℕ) : ℝ)) = (((a + b + 1)! : ℕ) : ℝ) := by
    rw [show ((a + 1 : ℕ) : ℝ) + ((b + 1 : ℕ) : ℝ) = ((a + b + 1 : ℕ) : ℝ) + 1 by
      push_cast; ring, Real.Gamma_nat_eq_factorial]
  rw [hG1, hG2, hG3]

private lemma integral_Icc_pow_mul_shiftedJacobiPoly_aux (k n : ℕ) :
    ∫ x in Icc (0 : ℝ) 1, x ^ (2 * k) * (shiftedJacobiPoly ℝ (2 * k + 2) 1 n).eval x =
      (-1 : ℝ) ^ n * ((2 * k)! : ℝ) * (n ! : ℝ) / (((2 * k + n + 1)! : ℕ) : ℝ) := by
  let F₀ : ℝ[X] := X ^ (2 * k + 1 + n) * (1 - X) ^ n
  have hind : ∀ d ≤ n, ∃ u : ℝ[X],
      X ^ (n - d + 1) * u = derivative^[d] F₀ ∧
        ∫ x in Icc (0 : ℝ) 1, u.eval x =
          ((n ! : ℝ) / (((n - d)! : ℕ) : ℝ)) *
            ∫ x in Icc (0 : ℝ) 1, x ^ (2 * k) * (1 - x) ^ n := by
    intro d hd
    induction d with
    | zero =>
      refine ⟨X ^ (2 * k) * (1 - X) ^ n, ?_, ?_⟩
      · simp only [Nat.sub_zero, Function.iterate_zero, id_eq, F₀]
        rw [← mul_assoc, ← pow_add, show n + 1 + 2 * k = 2 * k + 1 + n by omega]
      · simp only [Nat.sub_zero, div_self (Nat.cast_ne_zero (R := ℝ).mpr (Nat.factorial_ne_zero n)),
          one_mul]
        refine setIntegral_congr_fun measurableSet_Icc fun x _ ↦ ?_
        simp
    | succ d ih =>
      obtain ⟨v, hv_eq, hv_int⟩ := ih (Nat.le_of_succ_le hd)
      let r : ℕ := n - (d + 1)
      have hr_succ : n - d = r + 1 := by omega
      have hX_dvd : X ^ (r + 1) ∣ derivative^[d + 1] F₀ := by
        have h1 := dvd_iterate_derivative_X_pow ((1 - X) ^ n) (2 * k + 1 + n) (d + 1)
          (by omega)
        have hpow : r + 1 ≤ 2 * k + 1 + n - (d + 1) := by omega
        exact (pow_dvd_pow X hpow).trans h1
      obtain ⟨u, hu_eq⟩ := hX_dvd
      have h1X_dvd : (1 - X) ^ (n - d) ∣ derivative^[d] F₀ :=
        dvd_iterate_derivative_one_sub_pow (X ^ (2 * k + 1 + n)) n d (Nat.le_of_succ_le hd)
      have hv_one : v.eval 1 = 0 := by
        obtain ⟨W, hW⟩ := h1X_dvd
        have hev := congrArg (eval 1) (hv_eq.trans hW)
        have hpow0 : ((1 - X : ℝ[X]) ^ (n - d)).eval 1 = 0 := by
          simp [hr_succ]
        simp only [eval_mul, eval_pow, eval_X, one_pow, one_mul, hpow0, zero_mul] at hev
        exact hev
      have hderiv_step : derivative^[d + 1] F₀ =
          X ^ (r + 1) * (C ((r + 1 : ℕ) : ℝ) * v + (X * v).derivative) := by
        rw [Function.iterate_succ_apply', ← hv_eq, hr_succ, show r + 1 + 1 = r + 2 by omega]
        rw [show X ^ (r + 2) * v = X ^ (r + 1) * (X * v) by rw [pow_succ]; ring,
          derivative_mul, derivative_X_pow, Nat.add_sub_cancel]
        have h1 : (X * v).derivative = v + X * v.derivative := by
          rw [derivative_mul, derivative_X, one_mul]
        rw [pow_succ]
        ring
      have hX_ne : (X ^ (r + 1) : ℝ[X]) ≠ 0 := pow_ne_zero _ X_ne_zero
      have hu_formula : u = C ((r + 1 : ℕ) : ℝ) * v + (X * v).derivative :=
        mul_left_cancel₀ hX_ne (hu_eq.symm.trans hderiv_step)
      have hint_deriv : ∫ x in Icc (0 : ℝ) 1, ((X * v).derivative).eval x = 0 := by
        rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
          (f := fun x : ℝ ↦ (X * v).eval x) (f' := fun x : ℝ ↦ ((X * v).derivative).eval x)
          (fun x _ ↦ (X * v).hasDerivAt x)
          ((X * v).derivative.continuous.intervalIntegrable 0 1)
        rw [hftc]
        simp [hv_one]
      have hint_v : IntegrableOn (fun x : ℝ ↦ v.eval x) (Icc 0 1) volume :=
        v.continuous.continuousOn.integrableOn_Icc
      have hint_dv : IntegrableOn (fun x : ℝ ↦ ((X * v).derivative).eval x) (Icc 0 1) volume :=
        (X * v).derivative.continuous.continuousOn.integrableOn_Icc
      refine ⟨u, ?_, ?_⟩
      · simpa [r] using hu_eq.symm
      · calc
          ∫ x in Icc (0 : ℝ) 1, u.eval x
              = ∫ x in Icc (0 : ℝ) 1,
                  ((r + 1 : ℕ) : ℝ) * v.eval x + ((X * v).derivative).eval x := by
                refine setIntegral_congr_fun measurableSet_Icc fun x _ ↦ ?_
                rw [hu_formula, eval_add, eval_mul, eval_C]
          _ = ((r + 1 : ℕ) : ℝ) * (∫ x in Icc (0 : ℝ) 1, v.eval x) +
                (∫ x in Icc (0 : ℝ) 1, ((X * v).derivative).eval x) := by
              rw [integral_add (hint_v.const_mul _) hint_dv, integral_const_mul]
          _ = ((r + 1 : ℕ) : ℝ) * (((n ! : ℝ) / (((n - d)! : ℕ) : ℝ)) *
                ∫ x in Icc (0 : ℝ) 1, x ^ (2 * k) * (1 - x) ^ n) := by
              rw [hint_deriv, add_zero, hv_int]
          _ = ((n ! : ℝ) / (((r ! : ℕ) : ℝ))) *
                ∫ x in Icc (0 : ℝ) 1, x ^ (2 * k) * (1 - x) ^ n := by
              rw [hr_succ, Nat.factorial_succ]
              push_cast
              have hr_ne : (r ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
              have hr1_ne : ((r : ℝ) + 1) ≠ 0 := by positivity
              field_simp [hr_ne, hr1_ne]
  obtain ⟨u, hu_eq, hu_int⟩ := hind n le_rfl
  rw [Nat.sub_self, zero_add, pow_one] at hu_eq
  rw [Nat.sub_self, Nat.factorial_zero, Nat.cast_one, div_one,
    integral_Icc_pow_mul_one_sub_pow] at hu_int
  have hrod : ∀ x ∈ Ioo (0 : ℝ) 1,
      u.eval x = (-1 : ℝ) ^ n * (n ! : ℝ) * (x ^ (2 * k) *
        (shiftedJacobiPoly ℝ (2 * k + 2) 1 n).eval x) := by
    intro x hx
    have hmul : x * u.eval x = (derivative^[n] F₀).eval x := by
      have := congrArg (eval x) hu_eq
      simpa using this
    have hF₀ : (fun t : ℝ ↦ F₀.eval t) =
        fun t : ℝ ↦ t ^ ((2 * (k : ℝ) + 2) + n - 1) * (1 - t) ^ ((1 : ℝ) + n - 1) := by
      ext t
      have h1 : (2 * (k : ℝ) + 2) + (n : ℝ) - 1 = ((2 * k + 1 + n : ℕ) : ℝ) := by
        push_cast; ring
      have h2 : (1 : ℝ) + (n : ℝ) - 1 = ((n : ℕ) : ℝ) := by ring
      simp only [F₀, eval_mul, eval_pow, eval_X, eval_sub, eval_one, h1, h2, Real.rpow_natCast]
    rw [← iteratedDeriv_eval_poly, hF₀,
      iteratedDeriv_beta_pow_eq_shiftedJacobiPoly (2 * (k : ℝ) + 2) 1 n hx.1 hx.2] at hmul
    have hpow : x ^ ((2 * (k : ℝ) + 2) - 1) * (1 - x) ^ ((1 : ℝ) - 1) = x * x ^ (2 * k) := by
      have h1 : (2 * (k : ℝ) + 2) - 1 = ((2 * k + 1 : ℕ) : ℝ) := by push_cast; ring
      rw [sub_self, Real.rpow_zero, mul_one, h1, Real.rpow_natCast, pow_succ']
    rw [hpow] at hmul
    have hmul' : x * u.eval x = x * ((-1 : ℝ) ^ n * (n ! : ℝ) * (x ^ (2 * k) *
        (shiftedJacobiPoly ℝ (2 * k + 2) 1 n).eval x)) := by
      rw [hmul]
      ring
    exact mul_left_cancel₀ hx.1.ne' hmul'
  have hu_ae : ∫ x in Icc (0 : ℝ) 1, u.eval x =
      (-1 : ℝ) ^ n * (n ! : ℝ) *
        ∫ x in Icc (0 : ℝ) 1, x ^ (2 * k) * (shiftedJacobiPoly ℝ (2 * k + 2) 1 n).eval x := by
    rw [setIntegral_congr_set Ioo_ae_eq_Icc.symm]
    calc
      ∫ x in Ioo (0 : ℝ) 1, u.eval x
          = ∫ x in Ioo (0 : ℝ) 1, (-1 : ℝ) ^ n * (n ! : ℝ) *
              (x ^ (2 * k) * (shiftedJacobiPoly ℝ (2 * k + 2) 1 n).eval x) :=
            setIntegral_congr_fun measurableSet_Ioo hrod
      _ = (-1 : ℝ) ^ n * (n ! : ℝ) *
            ∫ x in Ioo (0 : ℝ) 1, x ^ (2 * k) * (shiftedJacobiPoly ℝ (2 * k + 2) 1 n).eval x :=
          integral_const_mul _ _
      _ = (-1 : ℝ) ^ n * (n ! : ℝ) *
            ∫ x in Icc (0 : ℝ) 1, x ^ (2 * k) * (shiftedJacobiPoly ℝ (2 * k + 2) 1 n).eval x := by
          rw [setIntegral_congr_set Ioo_ae_eq_Icc]
  rw [hu_ae] at hu_int
  have hfac_ne : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hsign_ne : (-1 : ℝ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
  have hI : (-1 : ℝ) ^ n * (n ! : ℝ) *
      ∫ x in Icc (0 : ℝ) 1, x ^ (2 * k) * (shiftedJacobiPoly ℝ (2 * k + 2) 1 n).eval x =
      (-1 : ℝ) ^ n * (n ! : ℝ) *
        ((-1 : ℝ) ^ n * ((2 * k)! : ℝ) * (n ! : ℝ) / (((2 * k + n + 1)! : ℕ) : ℝ)) := by
    have hsq : (-1 : ℝ) ^ n * (-1 : ℝ) ^ n = 1 := by
      rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
    calc
      (-1 : ℝ) ^ n * (n ! : ℝ) *
          ∫ x in Icc (0 : ℝ) 1, x ^ (2 * k) * (shiftedJacobiPoly ℝ (2 * k + 2) 1 n).eval x
          = (n ! : ℝ) * (((2 * k)! : ℝ) * (n ! : ℝ) / (((2 * k + n + 1)! : ℕ) : ℝ)) := hu_int
      _ = ((-1 : ℝ) ^ n * (-1 : ℝ) ^ n) * (n ! : ℝ) *
            (((2 * k)! : ℝ) * (n ! : ℝ) / (((2 * k + n + 1)! : ℕ) : ℝ)) := by rw [hsq, one_mul]
      _ = (-1 : ℝ) ^ n * (n ! : ℝ) *
            ((-1 : ℝ) ^ n * ((2 * k)! : ℝ) * (n ! : ℝ) / (((2 * k + n + 1)! : ℕ) : ℝ)) := by ring
  exact mul_left_cancel₀ (mul_ne_zero hsign_ne hfac_ne) hI

/-- Exact `L²([0, 1])` squared norm of `dualBernsteinAtom L k`: `‖p_{L, k}‖² = (2 * k + 1)⁻¹`. -/
theorem integral_Icc_dualBernsteinAtom_sq {L k : ℕ} (hk : k ≤ L) :
    ∫ x in Icc (0 : ℝ) 1, ((dualBernsteinAtom L k).eval x) ^ 2 = (2 * (k : ℝ) + 1)⁻¹ := by
  have hsq : ∀ x : ℝ, ((dualBernsteinAtom L k).eval x) ^ 2 =
      x ^ (2 * k) * ((shiftedJacobiPoly ℝ (2 * k + 2) 1 (L - k)).eval x) ^ 2 := by
    intro x
    rw [dualBernsteinAtom_eq_mul_shiftedJacobiPoly hk]
    simp only [eval_mul, eval_C, eval_pow, eval_X]
    have h1 : (-1 : ℝ) ^ L * (-1 : ℝ) ^ L = 1 := by
      rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
    calc
      ((-1 : ℝ) ^ L * x ^ k * (shiftedJacobiPoly ℝ (2 * k + 2) 1 (L - k)).eval x) ^ 2
          = ((-1 : ℝ) ^ L * (-1 : ℝ) ^ L) * (x ^ k * x ^ k) *
              ((shiftedJacobiPoly ℝ (2 * k + 2) 1 (L - k)).eval x) ^ 2 := by ring
      _ = x ^ (2 * k) * ((shiftedJacobiPoly ℝ (2 * k + 2) 1 (L - k)).eval x) ^ 2 := by
          rw [h1, one_mul, ← pow_add, ← two_mul]
  rw [setIntegral_congr_fun measurableSet_Icc fun x _ ↦ hsq x]
  rcases Nat.eq_zero_or_pos (L - k) with hn0 | hn_pos
  · rw [hn0, shiftedJacobiPoly_zero]
    simp only [eval_one, one_pow, mul_one]
    rw [show (fun x : ℝ ↦ x ^ (2 * k)) = fun x ↦ x ^ k * x ^ k from by
      ext x; rw [← pow_add, ← two_mul], integral_Icc_pow_mul_pow]
    ring
  · set n : ℕ := L - k
    let R : ℝ[X] := shiftedJacobiPoly ℝ (2 * k + 2) 1 n
    let Q : ℝ[X] := ∑ j ∈ Finset.range n, C (R.coeff (j + 1)) * X ^ j
    have hQdeg : Q.natDegree < n := by
      have hle : Q.natDegree ≤ n - 1 := natDegree_sum_le_of_forall_le _ _ fun j hj ↦
        (natDegree_C_mul_le _ _).trans ((natDegree_X_pow_le j).trans
          (by have := Finset.mem_range.mp hj; omega))
      omega
    have hRsplit : R = C (R.eval 0) + X * Q := by
      have hdegR : R.natDegree < n + 1 :=
        Nat.lt_succ_of_le (natDegree_shiftedJacobiPoly_le ℝ _ _ _)
      conv_lhs => rw [as_sum_range_C_mul_X_pow' R hdegR, Finset.sum_range_succ']
      simp only [pow_zero, mul_one, coeff_zero_eq_eval_zero]
      rw [add_comm]
      dsimp only [Q]
      rw [Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [pow_succ']
      ring
    have hsplit_fun : ∀ x : ℝ,
        x ^ (2 * k) * (R.eval x) ^ 2 =
          R.eval 0 * (x ^ (2 * k) * R.eval x) +
            Q.eval x * R.eval x * (x ^ ((2 * (k : ℝ) + 2) - 1) * (1 - x) ^ ((1 : ℝ) - 1)) := by
      intro x
      have hx_pow : x ^ ((2 * (k : ℝ) + 2) - 1) * (1 - x) ^ ((1 : ℝ) - 1) = x * x ^ (2 * k) := by
        have h1 : (2 * (k : ℝ) + 2) - 1 = ((2 * k + 1 : ℕ) : ℝ) := by push_cast; ring
        rw [sub_self, Real.rpow_zero, mul_one, h1, Real.rpow_natCast, pow_succ']
      rw [hx_pow]
      have hRx := congrArg (eval x) hRsplit
      simp only [eval_add, eval_C, eval_mul, eval_X] at hRx
      calc
        x ^ (2 * k) * (R.eval x) ^ 2
            = x ^ (2 * k) * (R.eval 0 + x * Q.eval x) * R.eval x := by
              rw [sq, ← mul_assoc, hRx]
        _ = R.eval 0 * (x ^ (2 * k) * R.eval x) + Q.eval x * R.eval x * (x * x ^ (2 * k)) := by
            ring
    have hint1 : IntegrableOn (fun x : ℝ ↦ R.eval 0 * (x ^ (2 * k) * R.eval x))
        (Icc 0 1) volume :=
      (((continuous_pow (2 * k)).mul R.continuous).const_mul _).continuousOn.integrableOn_Icc
    have hint2 : IntegrableOn (fun x : ℝ ↦
        Q.eval x * R.eval x * (x ^ ((2 * (k : ℝ) + 2) - 1) * (1 - x) ^ ((1 : ℝ) - 1)))
        (Icc 0 1) volume := by
      have hce : (fun x : ℝ ↦
          Q.eval x * R.eval x * (x ^ ((2 * (k : ℝ) + 2) - 1) * (1 - x) ^ ((1 : ℝ) - 1))) =
          fun x : ℝ ↦ Q.eval x * R.eval x * x ^ (2 * k + 1) := by
        ext x
        have h1 : (2 * (k : ℝ) + 2) - 1 = ((2 * k + 1 : ℕ) : ℝ) := by push_cast; ring
        rw [sub_self, Real.rpow_zero, mul_one, h1, Real.rpow_natCast]
      rw [hce]
      exact ((Q.continuous.mul R.continuous).mul
        (continuous_pow (2 * k + 1))).continuousOn.integrableOn_Icc
    rw [setIntegral_congr_fun measurableSet_Icc fun x _ ↦ hsplit_fun x,
      integral_add hint1 hint2, integral_const_mul]
    have hzero : ∫ x in Icc (0 : ℝ) 1, Q.eval x * R.eval x *
        (x ^ ((2 * (k : ℝ) + 2) - 1) * (1 - x) ^ ((1 : ℝ) - 1)) = 0 := by
      have ha : (0 : ℝ) < 2 * (k : ℝ) + 2 := by positivity
      have hR' : R = shiftedJacobiPoly ℝ (2 * (k : ℝ) + 2) 1 n := rfl
      rw [hR', integral_Icc_poly_mul_shiftedJacobiPoly_eq_iteratedDeriv ha one_pos n Q,
        iterate_derivative_eq_zero hQdeg]
      simp
    have hR0 : R.eval 0 = (-1 : ℝ) ^ n * ((2 * k + 1 + n).choose n : ℝ) := by
      dsimp only [R]
      rw [shiftedJacobiPoly_eq_sum_pow_X, eval_finsetSum, Finset.sum_eq_single 0]
      · have hc1 : 2 * (k : ℝ) + 2 + (n : ℝ) - 1 = ((2 * k + 1 + n : ℕ) : ℝ) := by
          push_cast; ring
        have hc2 : 2 * (k : ℝ) + 2 + 1 + (n : ℝ) + (0 : ℕ) - 2 =
            ((2 * k + 1 + n : ℕ) : ℝ) := by
          push_cast; ring
        simp only [Nat.sub_zero, pow_zero, mul_one, eval_C]
        rw [hc1, Ring.choose_natCast, show (2 * (k : ℝ) + 2 + 1 + n + (0 : ℕ) - 2) =
          2 * (k : ℝ) + 2 + 1 + (n : ℝ) + (0 : ℕ) - 2 from rfl]
        simp
      · intro j _ hj0
        simp [zero_pow hj0]
      · intro hn_mem
        exact absurd (Finset.mem_range.mpr (Nat.succ_pos n)) hn_mem
    have hch : ((2 * k + 1 + n).choose n : ℝ) * ((n ! : ℝ) * ((2 * k + 1)! : ℝ)) =
        (((2 * k + n + 1)! : ℕ) : ℝ) := by
      have hnat : (2 * k + n + 1).choose n * n ! * (2 * k + 1)! = (2 * k + n + 1)! := by
        simpa [show 2 * k + n + 1 - n = 2 * k + 1 by omega] using
          Nat.choose_mul_factorial_mul_factorial (by omega : n ≤ 2 * k + n + 1)
      rw [show 2 * k + 1 + n = 2 * k + n + 1 by omega]
      exact_mod_cast (by simpa [Nat.mul_assoc] using hnat :
        (2 * k + n + 1).choose n * (n ! * (2 * k + 1)!) = (2 * k + n + 1)!)
    rw [hzero, add_zero, hR0, integral_Icc_pow_mul_shiftedJacobiPoly_aux]
    have hsign : (-1 : ℝ) ^ n * (-1 : ℝ) ^ n = 1 := by
      rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
    have h2k_fac : (2 * k + 1 : ℕ)! = (2 * k + 1) * (2 * k)! := Nat.factorial_succ (2 * k)
    calc
      (-1 : ℝ) ^ n * ((2 * k + 1 + n).choose n : ℝ) *
          ((-1 : ℝ) ^ n * ((2 * k)! : ℝ) * (n ! : ℝ) / (((2 * k + n + 1)! : ℕ) : ℝ))
          = ((-1 : ℝ) ^ n * (-1 : ℝ) ^ n) *
              (((2 * k + 1 + n).choose n : ℝ) * ((n ! : ℝ) * ((2 * k)! : ℝ))) /
              (((2 * k + n + 1)! : ℕ) : ℝ) := by ring
      _ = ((2 * k + 1 + n).choose n : ℝ) * ((n ! : ℝ) * ((2 * k)! : ℝ)) /
            (((2 * k + n + 1)! : ℕ) : ℝ) := by rw [hsign, one_mul]
      _ = (2 * (k : ℝ) + 1)⁻¹ := by
            rw [← hch, h2k_fac]
            push_cast
            have h2k_ne : ((2 * k)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
            have hn_ne : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
            have hch_ne : ((2 * k + 1 + n).choose n : ℝ) ≠ 0 :=
              Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
            have hk1_ne : (2 * (k : ℝ) + 1) ≠ 0 := by positivity
            field_simp [h2k_ne, hn_ne, hch_ne, hk1_ne]

/-- Matrix transforming the degree-`L` Bernstein basis into the orthogonal atoms
`dualBernsteinAtom`: `p_{L, k} = ∑ i, (dualBernsteinAtomMat L k i) * bernsteinPolynomial ℝ L i`. -/
def dualBernsteinAtomMat (L : ℕ) : Matrix (Fin (L + 1)) (Fin (L + 1)) ℝ :=
  Matrix.of fun k i ↦
    if (k : ℕ) ≤ i then
      (-1 : ℝ) ^ (i : ℕ) * ((L + k + 1).choose (L - i) : ℝ) * ((L - k).choose (L - i) : ℝ) /
        (L.choose i : ℝ)
    else 0

@[simp]
theorem dualBernsteinAtomMat_apply (L : ℕ) (k i : Fin (L + 1)) :
    dualBernsteinAtomMat L k i =
      if (k : ℕ) ≤ i then
        (-1 : ℝ) ^ (i : ℕ) * ((L + k + 1).choose (L - i) : ℝ) * ((L - k).choose (L - i) : ℝ) /
          (L.choose i : ℝ)
      else 0 := (rfl)

theorem dualBernsteinAtom_eq_sum_bernstein (L : ℕ) (k : Fin (L + 1)) :
    dualBernsteinAtom L k =
      ∑ i : Fin (L + 1), C (dualBernsteinAtomMat L k i) * bernsteinPolynomial ℝ L i := by
  rw [dualBernsteinAtom_def]
  have hsum :
      ∑ i : Fin (L + 1), C (dualBernsteinAtomMat L k i) * bernsteinPolynomial ℝ L i =
        ∑ i ∈ Finset.univ.filter (fun i : Fin (L + 1) ↦ (k : ℕ) ≤ i),
          C ((-1 : ℝ) ^ (i : ℕ) * ((L + k + 1).choose (L - i) : ℝ) *
            ((L - k).choose (L - i) : ℝ)) * X ^ (i : ℕ) * (1 - X) ^ (L - i) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin (L + 1) ↦ (k : ℕ) ≤ i)]
    have hzero :
        ∑ i ∈ Finset.univ.filter (fun i : Fin (L + 1) ↦ ¬ (k : ℕ) ≤ i),
          C (dualBernsteinAtomMat L k i) * bernsteinPolynomial ℝ L i = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      have hnot : ¬ (k : ℕ) ≤ i := (Finset.mem_filter.mp hi).2
      simp only [dualBernsteinAtomMat, Matrix.of_apply, ite_eq_right hnot, map_zero, zero_mul]
    rw [hzero, add_zero]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hle : (k : ℕ) ≤ i := (Finset.mem_filter.mp hi).2
    have hiL : (i : ℕ) ≤ L := Nat.lt_succ_iff.mp i.isLt
    have hch_ne : (L.choose (i : ℕ) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.choose_pos hiL).ne'
    simp only [dualBernsteinAtomMat, Matrix.of_apply, ite_eq_left hle, bernsteinPolynomial,
      ← map_natCast C (L.choose (i : ℕ))]
    calc
      C ((-1 : ℝ) ^ (i : ℕ) * ((L + k + 1).choose (L - i) : ℝ) *
          ((L - k).choose (L - i) : ℝ) / (L.choose (i : ℕ) : ℝ)) *
          (C (L.choose (i : ℕ) : ℝ) * X ^ (i : ℕ) * (1 - X) ^ (L - i))
          = (C ((-1 : ℝ) ^ (i : ℕ) * ((L + k + 1).choose (L - i) : ℝ) *
              ((L - k).choose (L - i) : ℝ) / (L.choose (i : ℕ) : ℝ)) *
              C (L.choose (i : ℕ) : ℝ)) * X ^ (i : ℕ) * (1 - X) ^ (L - i) := by ring
      _ = _ := by rw [← map_mul, div_mul_cancel₀ _ hch_ne]
  rw [hsum]
  symm
  refine Finset.sum_bij (fun (i : Fin (L + 1)) _ ↦ (i : ℕ)) ?_ ?_ ?_ ?_
  · intro i hi
    exact Finset.mem_Icc.mpr ⟨(Finset.mem_filter.mp hi).2, Nat.lt_succ_iff.mp i.isLt⟩
  · intro i₁ _ i₂ _ h
    exact Fin.ext h
  · intro j hj
    have hj' := Finset.mem_Icc.mp hj
    exact ⟨⟨j, Nat.lt_succ_of_le hj'.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj'.1⟩, rfl⟩
  · intro i _; rfl


private lemma integral_Icc_sum_mul_sum {n : ℕ} (P : Fin n → ℝ[X]) (c d : Fin n → ℝ) :
    ∫ x in Icc (0 : ℝ) 1,
        (∑ i : Fin n, C (c i) * P i).eval x * (∑ j : Fin n, C (d j) * P j).eval x =
      ∑ i : Fin n, ∑ j : Fin n,
        c i * d j * ∫ x in Icc (0 : ℝ) 1, (P i).eval x * (P j).eval x := by
  have hcongr : ∀ x : ℝ,
      (∑ i : Fin n, C (c i) * P i).eval x * (∑ j : Fin n, C (d j) * P j).eval x =
        ∑ i : Fin n, ∑ j : Fin n, (c i * d j) * ((P i).eval x * (P j).eval x) := by
    intro x
    simp only [eval_finsetSum, eval_mul, eval_C]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  have hint : ∀ i j : Fin n,
      IntegrableOn (fun x : ℝ ↦ (c i * d j) * ((P i).eval x * (P j).eval x))
        (Icc 0 1) volume :=
    fun i j ↦ (((P i).continuous.mul (P j).continuous).const_mul _).continuousOn.integrableOn_Icc
  rw [setIntegral_congr_fun measurableSet_Icc fun x _ ↦ hcongr x,
    integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hint i j]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_finsetSum _ fun j _ ↦ hint i j]
  refine Finset.sum_congr rfl fun j _ ↦ integral_const_mul _ _

/-- Matrix form of the mutual `L²([0, 1])` orthogonality and squared norms of Jüttler's atoms:
`A * G * Aᵀ = diag((2 * k + 1)⁻¹)`. -/
theorem dualBernsteinAtomMat_mul_gram_mul_transpose (L : ℕ) :
    dualBernsteinAtomMat L * bernsteinGramMatrix L * (dualBernsteinAtomMat L)ᵀ =
      Matrix.diagonal fun k : Fin (L + 1) ↦ ((2 * (k : ℝ) + 1)⁻¹) := by
  ext k m
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply,
    bernsteinGramMatrix_apply, Finset.sum_mul]
  have hsum :
      ∑ j : Fin (L + 1), ∑ i : Fin (L + 1),
        dualBernsteinAtomMat L k i *
          (∫ x in Icc (0 : ℝ) 1,
            (bernsteinPolynomial ℝ L i).eval x * (bernsteinPolynomial ℝ L j).eval x) *
          dualBernsteinAtomMat L m j =
        ∫ x in Icc (0 : ℝ) 1,
          (dualBernsteinAtom L k).eval x * (dualBernsteinAtom L m).eval x := by
    rw [dualBernsteinAtom_eq_sum_bernstein L k, dualBernsteinAtom_eq_sum_bernstein L m,
      integral_Icc_sum_mul_sum, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hsum]
  by_cases hkm : k = m
  · subst hkm
    rw [ite_eq_left rfl, setIntegral_congr_fun measurableSet_Icc fun x _ ↦ (sq _).symm,
      integral_Icc_dualBernsteinAtom_sq (Nat.lt_succ_iff.mp k.isLt)]
  · rw [ite_eq_right hkm]
    exact integral_Icc_dualBernsteinAtom_mul_eq_zero (Nat.lt_succ_iff.mp k.isLt)
      (Nat.lt_succ_iff.mp m.isLt) (Fin.val_ne_of_ne hkm)


end Polynomial

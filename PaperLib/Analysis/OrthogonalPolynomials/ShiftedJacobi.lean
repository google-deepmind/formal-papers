module

public import PaperLib.Analysis.OrthogonalPolynomials.Jacobi

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Topology.Algebra.Polynomial
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import PaperLib.Probability.RandomMatrixUniversality.DeterminantalCorrelation

/-!
# Shifted Jacobi Polynomials, Rodrigues Moments, and Unitary Selberg Ensembles

Shifted Jacobi polynomials on `[0, 1]` via `Polynomial.jacobiPoly`, `[0, 1]` Beta-weight
orthogonality and pole-free squared norms, Rodrigues differentiation and `n`-fold integration by
parts, the exact `k`-th moment sum for the diagonal Christoffel–Darboux kernel, and the unitary
(`β = 2`) Selberg/Jacobi ensemble partition function and one-point density reduction via
`ProbabilityTheory.integral_detDensity_eq_one` and
`ProbabilityTheory.integral_sum_emb_mul_detDensity`.
-/

public section
noncomputable section

open Finset MeasureTheory Set
open scoped Nat

namespace Polynomial

section Helpers

private abbrev betaW (a b x : ℝ) : ℝ := x ^ (a - 1) * (1 - x) ^ (b - 1)

private abbrev unitBox (N : ℕ) : Set (Fin N → ℝ) := Set.univ.pi fun _ ↦ Icc 0 1

private abbrev selbergW (a b : ℝ) {N : ℕ} (x : Fin N → ℝ) : ℝ :=
  (∏ i : Fin N, ∏ j ∈ Ioi i, (x i - x j) ^ 2) * ∏ i : Fin N, betaW a b (x i)

private abbrev poch (k : ℕ) (z : ℝ) : ℝ := (ascPochhammer ℝ k).eval z

private lemma gamma_ne {x : ℝ} (hx : 0 < x) : Real.Gamma x ≠ 0 := (Real.Gamma_pos_of_pos hx).ne'

private lemma gamma_add_two_mul {a b : ℝ} {n : ℕ} (h : a + b + 2 * (n : ℝ) - 1 ≠ 0) :
    Real.Gamma (a + b + 2 * n) = (a + b + 2 * n - 1) * Real.Gamma (a + b + 2 * n - 1) := by
  simpa [sub_add_cancel] using Real.Gamma_add_one h

private lemma neg_one_pow_sub {K : Type*} [Ring K] {j n : ℕ} (h : j ≤ n) :
    (-1 : K) ^ n * (-1 : K) ^ j = (-1 : K) ^ (n - j) := by
  rw [← pow_add, show n + j = (n - j) + 2 * j by omega, pow_add, pow_mul]; simp

private lemma factorial_mul_ringChoose {K : Type*} [Field K] [CharZero K] (r : K) (n : ℕ) :
    (n ! : K) * Ring.choose (r + n - 1) n = (ascPochhammer K n).eval r := by
  have h1 : (n ! : K) * Ring.multichoose r n = (ascPochhammer ℕ n).smeval r := by
    simpa [nsmul_eq_mul] using Ring.factorial_nsmul_multichoose_eq_ascPochhammer r n
  rwa [Ring.multichoose_eq, ascPochhammer_smeval_eq_eval] at h1

private lemma ascPochhammer_eval_eq_prod {K : Type*} [CommSemiring K] (r : K) (n : ℕ) :
    (ascPochhammer K n).eval r = ∏ k ∈ range n, (r + k) := by
  induction n with
  | zero => simp
  | succ n ih => simp [ascPochhammer_succ_right, ih, prod_range_succ]

private lemma poch_pos {r : ℝ} (hr : 0 < r) (n : ℕ) : 0 < poch n r := by
  rw [poch, ascPochhammer_eval_eq_prod]
  exact prod_pos fun k _ ↦ by linarith [Nat.cast_nonneg (α := ℝ) k]

private lemma poch_eq_gamma_div {r : ℝ} (hr : 0 < r) (n : ℕ) :
    poch n r = Real.Gamma (r + n) / Real.Gamma r :=
  (Real.Gamma_add_nat_div_Gamma_eq r (fun k _ ↦ by linarith [Nat.cast_nonneg (α := ℝ) k])).symm

private lemma ringChoose_eq_gamma_div {r x : ℝ} (hr : 0 < r) (n : ℕ) (hx : x = r + n - 1) :
    Ring.choose x n = Real.Gamma (r + n) / ((n ! : ℝ) * Real.Gamma r) := by
  subst hx; have h1 := factorial_mul_ringChoose r n
  rw [show (ascPochhammer ℝ n).eval r = poch n r from rfl, poch_eq_gamma_div hr n] at h1
  field_simp [gamma_ne hr] at h1 ⊢; linear_combination h1

private lemma ringChoose_pos_of_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (n : ℕ) :
    0 < Ring.choose (a + b + 2 * n - 2) n := by
  cases n with
  | zero => simp
  | succ n =>
    have hn := Nat.cast_nonneg (α := ℝ) n
    rw [ringChoose_eq_gamma_div (r := a + b + n) (by linarith) (n + 1) (by push_cast; ring)]
    exact div_pos (Real.Gamma_pos_of_pos (by linarith))
      (mul_pos (by positivity) (Real.Gamma_pos_of_pos (by linarith)))

private lemma rpow_half_sq {t p : ℝ} (ht : 0 ≤ t) : (t ^ (p / 2)) ^ 2 = t ^ p := by
  rcases eq_or_lt_of_le ht with rfl | ht0
  · by_cases hp : p = 0
    · simp [hp]
    · rw [Real.zero_rpow (div_ne_zero hp two_ne_zero), zero_pow two_ne_zero, Real.zero_rpow hp]
  · rw [← Real.rpow_natCast (t ^ (p / 2)) 2, ← Real.rpow_mul ht0.le, Nat.cast_ofNat,
      div_mul_cancel₀ _ two_ne_zero]

private lemma iteratedDeriv_rpow_of_pos (p : ℝ) :
    ∀ (k : ℕ) {x : ℝ}, 0 < x →
      iteratedDeriv k (fun t : ℝ ↦ t ^ p) x = (k ! : ℝ) * Ring.choose p k * x ^ (p - k) := by
  intro k; induction k with
  | zero => intro x _; simp
  | succ k ih =>
    intro x hx
    have hch : ((k + 1)! : ℝ) * Ring.choose p (k + 1) = (k ! : ℝ) * Ring.choose p k * (p - k) := by
      have h1 := factorial_mul_ringChoose (r := p - k) (k + 1)
      have h2 := factorial_mul_ringChoose (r := p - k + 1) k
      rw [show p - k + ((k + 1 : ℕ) : ℝ) - 1 = p by push_cast; ring] at h1
      rw [show p - k + 1 + k - 1 = p by ring] at h2
      rw [h1, ascPochhammer_succ_left, eval_mul, eval_X, eval_comp, eval_add, eval_X, eval_one,
        ← h2]; ring
    rw [iteratedDeriv_succ, Filter.EventuallyEq.deriv_eq
        (Filter.eventually_of_mem (eventually_gt_nhds hx) fun _ ht ↦ ih ht),
      ((Real.hasDerivAt_rpow_const (Or.inl hx.ne')).const_mul _).deriv,
      show p - ((k + 1 : ℕ) : ℝ) = p - k - 1 by push_cast; ring, hch]; ring

private lemma integral_Icc_pow_mul_betaWeight {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (m : ℕ) :
    ∫ x in Icc (0 : ℝ) 1, x ^ m * betaW a b x = ProbabilityTheory.beta (a + m) b := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
    show ∫ x in (0 : ℝ)..1, x ^ m * betaW a b x = ∫ x in (0 : ℝ)..1, betaW (a + m) b x from
      intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun x hx ↦ by
        rw [uIoc_of_le zero_le_one] at hx; dsimp only [betaW]
        rw [← mul_assoc, ← Real.rpow_natCast x m, ← Real.rpow_add hx.1]; congr 2; ring),
    TauCeti.integral_rpow_mul_one_sub_rpow (by linarith [Nat.cast_nonneg (α := ℝ) m]) hb]

end Helpers
/-! ### Shifted Jacobi polynomials on `[0, 1]` -/
section ShiftedJacobiPoly
variable (K : Type*) [Field K] [CharZero K]

/-- The `n`-th shifted Jacobi polynomial `P_n^{(b - 1, a - 1)}(2 X - 1) ∈ K[X]` on `[0, 1]`. -/
def shiftedJacobiPoly (a b : K) (n : ℕ) : K[X] :=
  (jacobiPoly K (b - 1) (a - 1) n).comp (C 2 * X - 1)

/-- Definitional formula for `shiftedJacobiPoly`. -/
theorem shiftedJacobiPoly_def (a b : K) (n : ℕ) :
    shiftedJacobiPoly K a b n = (jacobiPoly K (b - 1) (a - 1) n).comp (C 2 * X - 1) := by rfl

@[simp] theorem shiftedJacobiPoly_zero (a b : K) : shiftedJacobiPoly K a b 0 = 1 := by
  simp [shiftedJacobiPoly_def]

/-- Explicit expansion of `shiftedJacobiPoly K a b n` in powers of `X`. -/
theorem shiftedJacobiPoly_eq_sum_pow_X (a b : K) (n : ℕ) :
    shiftedJacobiPoly K a b n = ∑ j ∈ range (n + 1),
      C ((-1 : K) ^ (n - j) * Ring.choose (a + n - 1) (n - j) *
        Ring.choose (a + b + n + j - 2) j) * X ^ j := by
  have href : jacobiPoly K (b - 1) (a - 1) n =
      C ((-1 : K) ^ n) * (jacobiPoly K (a - 1) (b - 1) n).comp (-X) := by
    simpa [comp_assoc] using congrArg (·.comp (-X)) (jacobiPoly_comp_neg_X K (b - 1) (a - 1) n)
  have hlin : (C (2 : K)⁻¹ * (X - 1)).comp (-(C 2 * X - 1)) = -X := by
    simp only [mul_comp, C_comp, sub_comp, X_comp, one_comp]
    rw [show C (2 : K)⁻¹ * (-(C 2 * X - 1) - 1) = -(C (2 : K)⁻¹ * C 2 * X) by ring,
      ← map_mul, inv_mul_cancel₀ two_ne_zero, map_one, one_mul]
  rw [shiftedJacobiPoly_def, href, mul_comp, C_comp, comp_assoc, neg_comp, X_comp,
    jacobiPoly_eq_sum_sub_one K (a - 1) (b - 1) n, sum_comp, mul_sum]
  refine sum_congr rfl fun j hj ↦ ?_
  simp only [mul_comp, C_comp, pow_comp, hlin]
  rw [show (-X : K[X]) = C (-1) * X by simp, mul_pow, ← map_pow, ← mul_assoc, ← mul_assoc,
    mul_right_comm (C ((-1 : K) ^ n)), ← map_mul, ← map_mul,
    neg_one_pow_sub (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))]
  congr 2; rw [show (a - 1 : K) + n = a + n - 1 by ring,
    show (n : K) + (a - 1) + (b - 1) + j = a + b + n + j - 2 by ring]; ring

/-- Natural degree upper bound `(shiftedJacobiPoly K a b n).natDegree ≤ n`. -/
theorem natDegree_shiftedJacobiPoly_le (a b : K) (n : ℕ) :
    (shiftedJacobiPoly K a b n).natDegree ≤ n :=
  shiftedJacobiPoly_eq_sum_pow_X K a b n ▸ natDegree_sum_le_of_forall_le _ _ fun j hj ↦
    (natDegree_C_mul_le _ _).trans ((natDegree_X_pow_le j).trans
      (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)))

/-- Degree-`n` coefficient of `shiftedJacobiPoly K a b n`. -/
theorem coeff_shiftedJacobiPoly_self (a b : K) (n : ℕ) :
    (shiftedJacobiPoly K a b n).coeff n = Ring.choose (a + b + 2 * n - 2) n := by
  rw [shiftedJacobiPoly_eq_sum_pow_X, finsetSum_coeff, sum_eq_single n]
  · simp [show a + b + (n : K) + n - 2 = a + b + 2 * n - 2 by ring]
  · intro j _ hjn; rw [coeff_C_mul, coeff_X_pow]; simp [hjn.symm]
  · exact fun hn ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_self n)) hn

/-- Nonvanishing of `(shiftedJacobiPoly K a b n).coeff n` when `∀ k < n, k + n + a + b - 1 ≠ 0`. -/
theorem coeff_shiftedJacobiPoly_self_ne_zero (a b : K) (n : ℕ)
    (hreg : ∀ k < n, (k : K) + n + a + b - 1 ≠ 0) : (shiftedJacobiPoly K a b n).coeff n ≠ 0 := by
  rw [coeff_shiftedJacobiPoly_self]; intro h0
  have h1 := factorial_mul_ringChoose (r := (n : K) + a + b - 1) n
  rw [show (n : K) + a + b - 1 + n - 1 = a + b + 2 * n - 2 by ring, h0, mul_zero,
    ascPochhammer_eval_eq_prod] at h1
  exact prod_ne_zero_iff.mpr (fun k hk ↦ by
    rw [show (n : K) + a + b - 1 + k = (k : K) + n + a + b - 1 by ring]
    exact hreg k (Finset.mem_range.mp hk)) h1.symm

/-- Exact degree `(shiftedJacobiPoly K a b n).natDegree = n` under non-degeneracy. -/
theorem natDegree_shiftedJacobiPoly (a b : K) (n : ℕ)
    (hreg : ∀ k < n, (k : K) + n + a + b - 1 ≠ 0) : (shiftedJacobiPoly K a b n).natDegree = n :=
  le_antisymm (natDegree_shiftedJacobiPoly_le K a b n)
    (le_natDegree_of_ne_zero (coeff_shiftedJacobiPoly_self_ne_zero K a b n hreg))

/-- Over `ℝ`, for `0 < a` and `0 < b`, `shiftedJacobiPoly ℝ a b n` has exact degree `n`. -/
theorem natDegree_shiftedJacobiPoly_of_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (n : ℕ) :
    (shiftedJacobiPoly ℝ a b n).natDegree = n :=
  natDegree_shiftedJacobiPoly ℝ a b n fun k hk ↦ by
    have : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
    linarith [Nat.cast_nonneg (α := ℝ) k]

/-- Monic shifted Jacobi polynomial on `[0, 1]`. -/
def monicShiftedJacobiPoly (a b : K) (n : ℕ) : K[X] :=
  C ((shiftedJacobiPoly K a b n).coeff n)⁻¹ * shiftedJacobiPoly K a b n

/-- Definitional formula for `monicShiftedJacobiPoly`. -/
theorem monicShiftedJacobiPoly_def (a b : K) (n : ℕ) :
    monicShiftedJacobiPoly K a b n =
      C ((shiftedJacobiPoly K a b n).coeff n)⁻¹ * shiftedJacobiPoly K a b n := by rfl

/-- Exact degree of `monicShiftedJacobiPoly K a b n` when top coeff is nonzero. -/
theorem natDegree_monicShiftedJacobiPoly {a b : K} {n : ℕ}
    (hc : (shiftedJacobiPoly K a b n).coeff n ≠ 0) :
    (monicShiftedJacobiPoly K a b n).natDegree = n := by
  rw [monicShiftedJacobiPoly_def, natDegree_C_mul (inv_ne_zero hc),
    le_antisymm (natDegree_shiftedJacobiPoly_le K a b n) (le_natDegree_of_ne_zero hc)]

/-- `monicShiftedJacobiPoly K a b n` is monic when `(shiftedJacobiPoly K a b n).coeff n ≠ 0`. -/
theorem monic_monicShiftedJacobiPoly {a b : K} {n : ℕ}
    (hc : (shiftedJacobiPoly K a b n).coeff n ≠ 0) : (monicShiftedJacobiPoly K a b n).Monic := by
  rw [Monic, leadingCoeff, natDegree_monicShiftedJacobiPoly K hc, monicShiftedJacobiPoly_def,
    coeff_C_mul, inv_mul_cancel₀ hc]

end ShiftedJacobiPoly

/-! ### Real `[0, 1]` Beta-weight orthogonality and squared norms -/
section RealOrthogonality

/-- Pole-free `L²([0, 1], x^(a-1)(1-x)^(b-1) dx)` squared norm of `shiftedJacobiPoly ℝ a b n`. -/
def shiftedJacobiNormSq (a b : ℝ) (n : ℕ) : ℝ :=
  Ring.choose (a + b + 2 * n - 2) n *
    (Real.Gamma (n + a) * Real.Gamma (n + b) / Real.Gamma (a + b + 2 * n))

/-- Definitional formula for `shiftedJacobiNormSq`. -/
theorem shiftedJacobiNormSq_def (a b : ℝ) (n : ℕ) :
    shiftedJacobiNormSq a b n = Ring.choose (a + b + 2 * n - 2) n *
      (Real.Gamma (n + a) * Real.Gamma (n + b) / Real.Gamma (a + b + 2 * n)) := by rfl

/-- Pole-free `L²([0, 1], x^(a-1)(1-x)^(b-1) dx)` squared norm of `monicShiftedJacobiPoly`. -/
def monicShiftedJacobiNormSq (a b : ℝ) (n : ℕ) : ℝ :=
  (Real.Gamma (n + a) * Real.Gamma (n + b)) /
    (Ring.choose (a + b + 2 * n - 2) n * Real.Gamma (a + b + 2 * n))

/-- Definitional formula for `monicShiftedJacobiNormSq`. -/
theorem monicShiftedJacobiNormSq_def (a b : ℝ) (n : ℕ) :
    monicShiftedJacobiNormSq a b n = (Real.Gamma (n + a) * Real.Gamma (n + b)) /
      (Ring.choose (a + b + 2 * n - 2) n * Real.Gamma (a + b + 2 * n)) := by rfl

/-- Strict positivity of `shiftedJacobiNormSq a b n` for `0 < a` and `0 < b`. -/
theorem shiftedJacobiNormSq_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (n : ℕ) :
    0 < shiftedJacobiNormSq a b n := by
  have hn := Nat.cast_nonneg (α := ℝ) n
  exact mul_pos (ringChoose_pos_of_pos ha hb n) (div_pos (mul_pos
    (Real.Gamma_pos_of_pos (by linarith)) (Real.Gamma_pos_of_pos (by linarith)))
    (Real.Gamma_pos_of_pos (by linarith)))

/-- Strict positivity of `monicShiftedJacobiNormSq a b n` for `0 < a` and `0 < b`. -/
theorem monicShiftedJacobiNormSq_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (n : ℕ) :
    0 < monicShiftedJacobiNormSq a b n := by
  have hc := ringChoose_pos_of_pos ha hb n; have hs := shiftedJacobiNormSq_pos ha hb n
  rw [show monicShiftedJacobiNormSq a b n =
    shiftedJacobiNormSq a b n / Ring.choose (a + b + 2 * n - 2) n ^ 2 by
      rw [monicShiftedJacobiNormSq_def, shiftedJacobiNormSq_def]; field_simp [hc.ne']]; positivity

/-- Closed Gamma-product evaluation of `∏ j < N, monicShiftedJacobiNormSq a b j`. -/
theorem prod_monicShiftedJacobiNormSq_eq_prod_Gamma {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (N : ℕ) :
    ∏ j ∈ range N, monicShiftedJacobiNormSq a b j =
      ∏ j ∈ range N, ((j ! : ℝ) * Real.Gamma (a + j) * Real.Gamma (b + j) /
        Real.Gamma (a + b + N - 1 + j)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    cases N with
    | zero => simp [monicShiftedJacobiNormSq_def]
    | succ M =>
      have hM := Nat.cast_nonneg (α := ℝ) M; have hpos : 0 < a + b + (M : ℝ) := by linarith
      let G (r : ℝ) : ℝ := Real.Gamma (a + b + r)
      have hG1 : ∏ j ∈ range (M + 2), Real.Gamma (a + b + ((M + 2 : ℕ) : ℝ) - 1 + j) =
          (∏ j ∈ range M, G (M + 1 + j)) * G (2 * M + 1) * G (2 * M + 2) :=
        calc _ = ∏ j ∈ range (M + 2), G (M + 1 + j) :=
              prod_congr rfl fun _ _ ↦ by dsimp only [G]; congr 1; push_cast; ring
          _ = _ := by
              rw [prod_range_succ, prod_range_succ]; congr 1; · congr 2; ring
              · congr 1; push_cast; ring
      have hG2 : ∏ j ∈ range (M + 1), Real.Gamma (a + b + ((M + 1 : ℕ) : ℝ) - 1 + j) =
          G M * ∏ j ∈ range M, G (M + 1 + j) := by
        rw [prod_range_succ', mul_comm, show Real.Gamma (a + b + ((M + 1 : ℕ) : ℝ) - 1 + (0 : ℕ)) =
            G M by dsimp only [G]; congr 1; push_cast; ring]
        exact congrArg _ (prod_congr rfl fun _ _ ↦ by dsimp only [G]; congr 1; push_cast; ring)
      have hPne : ∏ j ∈ range M, G (M + 1 + j) ≠ 0 :=
        prod_ne_zero_iff.mpr fun j _ ↦ gamma_ne (by linarith [Nat.cast_nonneg (α := ℝ) j])
      rw [prod_range_succ, ih, prod_div_distrib, prod_div_distrib, prod_range_succ (n := M + 1)
          (f := fun j ↦ (j ! : ℝ) * Real.Gamma (a + j) * Real.Gamma (b + j)), hG1, hG2,
        monicShiftedJacobiNormSq_def, ringChoose_eq_gamma_div (r := a + b + M) hpos (M + 1)
          (by push_cast; ring), add_comm ((M + 1 : ℕ) : ℝ) a, add_comm ((M + 1 : ℕ) : ℝ) b]
      dsimp only [G] at hPne ⊢
      rw [show a + b + (M : ℝ) + ((M + 1 : ℕ) : ℝ) = a + b + (2 * M + 1) by push_cast; ring,
        show a + b + 2 * ((M + 1 : ℕ) : ℝ) = a + b + (2 * M + 2) by push_cast; ring]
      field_simp [gamma_ne hpos, gamma_ne (by linarith : 0 < a + b + (2 * M + 1)),
        gamma_ne (by linarith : 0 < a + b + (2 * M + 2)), hPne]

/-- Integrability on `[0, 1]` of `x^(a - 1) * (1 - x)^(b - 1) * f x` for continuous `f`. -/
theorem integrableOn_Icc_betaWeight_mul {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 1)) :
    IntegrableOn (fun x : ℝ ↦ x ^ (a - 1) * (1 - x) ^ (b - 1) * f x) (Icc 0 1) volume :=
  ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
    ((TauCeti.intervalIntegrable_rpow_mul_one_sub_rpow ha hb).mul_continuousOn
      (by simpa [Set.uIcc_of_le zero_le_one] using hf))).congr_set_ae Ioc_ae_eq_Icc.symm

private lemma two_rpow_mul_integral_Icc_shifted (a b : ℝ) (g : ℝ → ℝ) :
    2 ^ (a + b - 1) * ∫ x in Icc (0 : ℝ) 1, betaW a b x * g (2 * x - 1) =
      ∫ u in (-1 : ℝ)..1, (1 - u) ^ (b - 1) * (1 + u) ^ (a - 1) * g u := by
  have hsub := intervalIntegral.smul_integral_comp_mul_sub (a := (0 : ℝ)) (b := 1)
    (f := fun u ↦ (1 - u) ^ (b - 1) * (1 + u) ^ (a - 1) * g u) 2 1
  rw [mul_zero, zero_sub, mul_one, show (2 : ℝ) - 1 = 1 by norm_num, smul_eq_mul] at hsub
  rw [← hsub, intervalIntegral.integral_of_le zero_le_one, setIntegral_congr_set Ioo_ae_eq_Icc.symm,
    setIntegral_congr_set Ioo_ae_eq_Ioc.symm, ← integral_const_mul, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ ?_; dsimp only [betaW]
  rw [show 1 - (2 * x - 1) = 2 * (1 - x) by ring, show 1 + (2 * x - 1) = 2 * x by ring,
    Real.mul_rpow two_pos.le (sub_pos.mpr hx.2).le, Real.mul_rpow two_pos.le hx.1.le,
    show a + b - 1 = 1 + (b - 1) + (a - 1) by ring, Real.rpow_add two_pos,
    Real.rpow_add two_pos, Real.rpow_one]; ring

/-- Orthogonality of distinct shifted Jacobi polynomials on `[0, 1]` for `0 < a` and `0 < b`. -/
theorem integral_Icc_shiftedJacobiPoly_mul_eq_zero {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {m n : ℕ} (hmn : m ≠ n) :
    ∫ x in Icc (0 : ℝ) 1, x ^ (a - 1) * (1 - x) ^ (b - 1) *
      (shiftedJacobiPoly ℝ a b m).eval x * (shiftedJacobiPoly ℝ a b n).eval x = 0 := by
  have hkey := two_rpow_mul_integral_Icc_shifted a b
    (fun u ↦ (jacobiPoly ℝ (b - 1) (a - 1) m).eval u * (jacobiPoly ℝ (b - 1) (a - 1) n).eval u)
  rw [setIntegral_congr_fun measurableSet_Icc (g := fun x ↦ betaW a b x *
      ((jacobiPoly ℝ (b - 1) (a - 1) m).eval (2 * x - 1) *
        (jacobiPoly ℝ (b - 1) (a - 1) n).eval (2 * x - 1))) (fun _ _ ↦ by
      simp only [shiftedJacobiPoly_def, eval_comp, eval_sub, eval_mul, eval_C, eval_X, eval_one]
      ring)]
  refine (mul_eq_zero.mp ?_).resolve_left (Real.rpow_pos_of_pos two_pos (a + b - 1)).ne'
  rw [hkey]; simpa [mul_assoc] using integral_jacobiPoly_mul_eq_zero (α := b - 1) (β := a - 1)
    (by linarith) (by linarith) hmn

/-- Exact `L²([0, 1], x^(a-1)(1-x)^(b-1) dx)` squared norm of `shiftedJacobiPoly ℝ a b n`. -/
theorem integral_Icc_shiftedJacobiPoly_sq {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (n : ℕ) :
    ∫ x in Icc (0 : ℝ) 1, x ^ (a - 1) * (1 - x) ^ (b - 1) *
      ((shiftedJacobiPoly ℝ a b n).eval x) ^ 2 = shiftedJacobiNormSq a b n := by
  have hkey := two_rpow_mul_integral_Icc_shifted a b
    (fun u ↦ ((jacobiPoly ℝ (b - 1) (a - 1) n).eval u) ^ 2)
  rw [setIntegral_congr_fun measurableSet_Icc (g := fun x ↦ betaW a b x *
      ((jacobiPoly ℝ (b - 1) (a - 1) n).eval (2 * x - 1)) ^ 2) (fun _ _ ↦ by
      simp only [shiftedJacobiPoly_def, eval_comp, eval_sub, eval_mul, eval_C, eval_X, eval_one])]
  refine mul_left_cancel₀ (Real.rpow_pos_of_pos two_pos (a + b - 1)).ne' ?_; rw [hkey]
  cases n with
  | zero =>
    rw [integral_jacobiPoly_zero_sq (by linarith) (by linarith), ProbabilityTheory.beta,
      shiftedJacobiNormSq_def]
    simp [show (b - 1) + (a - 1) + 1 = a + b - 1 by ring, add_comm b a, mul_comm (Real.Gamma b)]
  | succ m =>
    set n := m + 1; have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.succ_pos m
    have hpos_r : 0 < (n : ℝ) + a + b - 1 := by linarith
    rw [integral_jacobiPoly_sq (by linarith) (by linarith) n (Or.inl (Nat.succ_ne_zero m)),
      shiftedJacobiNormSq_def, ringChoose_eq_gamma_div hpos_r n (by ring),
      gamma_add_two_mul (by linarith), show (n : ℝ) + a + b - 1 + n = a + b + 2 * n - 1 by ring,
      show (b - 1) + (a - 1) + 1 = a + b - 1 by ring, show (n : ℝ) + (b - 1) + 1 = n + b by ring,
      show (n : ℝ) + (a - 1) + 1 = n + a by ring,
      show (n : ℝ) + (b - 1) + (a - 1) + 1 = n + a + b - 1 by ring,
      show (2 : ℝ) * n + (b - 1) + (a - 1) + 1 = a + b + 2 * n - 1 by ring]
    field_simp [gamma_ne hpos_r, gamma_ne (by linarith : 0 < a + b + 2 * (n : ℝ) - 1),
      (by linarith : a + b + 2 * (n : ℝ) - 1 ≠ 0)]

end RealOrthogonality

/-! ### Rodrigues formula and `n`-fold integration by parts on `[0, 1]` -/

section Rodrigues

/-- **Rodrigues differentiation formula** on `(0, 1)`. -/
theorem iteratedDeriv_beta_pow_eq_shiftedJacobiPoly (a b : ℝ) (n : ℕ) {x : ℝ}
    (hx0 : 0 < x) (hx1 : x < 1) :
    iteratedDeriv n (fun t : ℝ ↦ t ^ (a + n - 1) * (1 - t) ^ (b + n - 1)) x =
      (-1 : ℝ) ^ n * (n ! : ℝ) * (x ^ (a - 1) * (1 - x) ^ (b - 1)) *
        (shiftedJacobiPoly ℝ a b n).eval x := by
  have h1x : 0 < 1 - x := sub_pos.mpr hx1
  have hf : ContDiffAt ℝ n (fun t : ℝ ↦ t ^ (a + n - 1)) x :=
    (contDiffAt_id.rpow_const_of_ne hx0.ne').of_le le_top
  have hg : ContDiffAt ℝ n (fun t : ℝ ↦ (1 - t) ^ (b + n - 1)) x :=
    ((contDiffAt_const.sub contDiffAt_id).rpow_const_of_ne h1x.ne').of_le le_top
  rw [show (fun t : ℝ ↦ t ^ (a + n - 1) * (1 - t) ^ (b + n - 1)) =
      (fun t : ℝ ↦ t ^ (a + n - 1)) * (fun t : ℝ ↦ (1 - t) ^ (b + n - 1)) by rfl,
    iteratedDeriv_mul hf hg, ← sum_range_reflect _ (n + 1), shiftedJacobiPoly_def,
    jacobiPoly_comp_two_mul_X_sub_one, eval_finsetSum, mul_sum]
  refine sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [show n + 1 - 1 - k = n - k by omega, show n - (n - k) = k by omega,
    iteratedDeriv_rpow_of_pos _ (n - k) hx0,
    congrFun (iteratedDeriv_comp_const_sub (n := k) (f := fun u : ℝ ↦ u ^ (b + n - 1)) 1) x,
    smul_eq_mul, iteratedDeriv_rpow_of_pos _ k h1x,
    show x ^ (a + n - 1 - ((n - k : ℕ) : ℝ)) = x ^ (a - 1) * x ^ k by
      rw [← Real.rpow_natCast x k, ← Real.rpow_add hx0]; congr 1; rw [Nat.cast_sub hkn]; ring,
    show (1 - x) ^ (b + n - 1 - (k : ℝ)) = (1 - x) ^ (b - 1) * (1 - x) ^ (n - k) by
      rw [← Real.rpow_natCast (1 - x) (n - k), ← Real.rpow_add h1x]; congr 1
      rw [Nat.cast_sub hkn]; ring]
  simp only [bernsteinPolynomial, eval_mul, eval_C, eval_natCast, eval_pow, eval_sub, eval_one,
    eval_X, show (b - 1 : ℝ) + n = b + n - 1 by ring, show (a - 1 : ℝ) + n = a + n - 1 by ring]
  have hchoose : (n.choose (n - k) : ℝ) * ((n - k)! : ℝ) * (k ! : ℝ) = (n ! : ℝ) := by
    rw [Nat.choose_symm hkn, mul_right_comm]
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkn
  have hsign : (-1 : ℝ) ^ n * (-1 : ℝ) ^ (n - k) = (-1 : ℝ) ^ k := by
    simpa [Nat.sub_sub_self hkn] using neg_one_pow_sub (K := ℝ) (Nat.sub_le n k)
  field_simp [Nat.cast_ne_zero.mpr (Nat.choose_pos hkn).ne']
  linear_combination (Ring.choose (a + n - 1) (n - k) * Ring.choose (b + n - 1) k) *
    ((-1 : ℝ) ^ k * hchoose - (n ! : ℝ) * hsign)

private lemma intervalIntegral_poly_mul_iteratedDeriv_beta :
    ∀ (k : ℕ) {p q : ℝ}, (k : ℝ) < p → (k : ℝ) < q → ∀ (P : ℝ[X]),
      ∫ x in (0 : ℝ)..1, P.eval x * iteratedDeriv k (betaW p q) x =
        (-1 : ℝ) ^ k * ∫ x in (0 : ℝ)..1, (derivative^[k] P).eval x * betaW p q x := by
  intro k; induction k with
  | zero => intro p q _ _ P; simp
  | succ k ih =>
    intro p q hp hq P
    have hp1 : 0 < p - k - 1 := by push_cast at hp; linarith
    have hq1 : 0 < q - k - 1 := by push_cast at hq; linarith
    let Q (m : ℕ) : ℝ[X] := C ((-1 : ℝ) ^ m * (m ! : ℝ)) * shiftedJacobiPoly ℝ (p - m) (q - m) m
    have hrod (m : ℕ) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
        iteratedDeriv m (betaW p q) x = betaW (p - m) (q - m) x * (Q m).eval x := by
      have h := iteratedDeriv_beta_pow_eq_shiftedJacobiPoly (p - m) (q - m) m hx.1 hx.2
      rw [show p - m + m - 1 = p - 1 by ring, show q - m + m - 1 = q - 1 by ring] at h
      dsimp only [Q, betaW]; rw [h, eval_mul, eval_C]; ring
    let F : ℝ → ℝ := fun x ↦ P.eval x * (betaW (p - k) (q - k) x * (Q k).eval x)
    have hint_m (m : ℕ) (hm1 : (m : ℝ) < p) (hm2 : (m : ℝ) < q) (R : ℝ[X]) :
        IntervalIntegrable (fun x ↦ R.eval x * iteratedDeriv m (betaW p q) x) volume 0 1 :=
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr
        ((integrableOn_Icc_betaWeight_mul (by linarith : 0 < p - m) (by linarith : 0 < q - m)
          (f := fun x ↦ R.eval x * (Q m).eval x)
          (R.continuous.mul (Q m).continuous).continuousOn).mono_set
            Ioc_subset_Icc_self)).congr_uIoo fun x hx ↦ by
        rw [uIoo_of_le zero_le_one] at hx; rw [hrod m hx]; ring
    have hint1 := hint_m k (by linarith) (by linarith) P.derivative
    have hint2 := hint_m (k + 1) hp hq P
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (f := F) zero_le_one
      (P.continuous.mul (((continuous_id.rpow_const fun _ ↦ Or.inr hp1.le).mul
        (((continuous_const (y := (1 : ℝ))).sub continuous_id).rpow_const
          fun _ ↦ Or.inr hq1.le)).mul (Q k).continuous)).continuousOn
      (fun x hx ↦ by
        have hdiff : DifferentiableAt ℝ (iteratedDeriv k (betaW p q)) x :=
          (((Real.hasDerivAt_rpow_const (p := p - k - 1) (Or.inl hx.1.ne')).differentiableAt.mul
            (((Real.hasDerivAt_rpow_const (p := q - k - 1) (Or.inl (sub_pos.mpr hx.2).ne')).comp x
              ((hasDerivAt_id x).const_sub 1)).differentiableAt)).mul
            ((Q k).hasDerivAt x).differentiableAt).congr_of_eventuallyEq
            (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hx) fun _ ht ↦ hrod k ht)
        exact ((P.hasDerivAt x).mul (by rw [iteratedDeriv_succ]; exact hdiff.hasDerivAt))
          |>.congr_of_eventuallyEq (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hx) fun _ ht ↦ by
            dsimp only [F, Pi.mul_apply]; rw [hrod k ht])) (hint1.add hint2)
    rw [show F 1 = 0 by simp [F, betaW, Real.zero_rpow hq1.ne'],
      show F 0 = 0 by simp [F, betaW, Real.zero_rpow hp1.ne'], sub_self,
      intervalIntegral.integral_add hint1 hint2] at hftc
    rw [show ∫ x in (0 : ℝ)..1, P.eval x * iteratedDeriv (k + 1) (betaW p q) x =
        -(∫ x in (0 : ℝ)..1, P.derivative.eval x * iteratedDeriv k (betaW p q) x) by linarith,
      ih (by linarith) (by linarith) P.derivative, Function.iterate_succ_apply, pow_succ]; ring

/-- **`n`-fold Rodrigues integration by parts** on `[0, 1]` for `0 < a, 0 < b` and `P : ℝ[X]`. -/
theorem integral_Icc_poly_mul_shiftedJacobiPoly_eq_iteratedDeriv {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) (n : ℕ) (P : ℝ[X]) :
    ∫ x in Icc (0 : ℝ) 1,
      P.eval x * (shiftedJacobiPoly ℝ a b n).eval x * (x ^ (a - 1) * (1 - x) ^ (b - 1)) =
      (n ! : ℝ)⁻¹ * ∫ x in Icc (0 : ℝ) 1,
        (derivative^[n] P).eval x * (x ^ (a + n - 1) * (1 - x) ^ (b + n - 1)) := by
  have hsign : (-1 : ℝ) ^ n * (-1 : ℝ) ^ n = 1 := by simpa using neg_one_pow_sub (K := ℝ) le_rfl
  rw [setIntegral_congr_set Ioo_ae_eq_Icc.symm, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one,
    show ∫ x in Ioo (0 : ℝ) 1, P.eval x * (shiftedJacobiPoly ℝ a b n).eval x * betaW a b x =
      (-1 : ℝ) ^ n * (n ! : ℝ)⁻¹ * ∫ x in Ioo (0 : ℝ) 1, P.eval x *
        iteratedDeriv n (betaW (a + n) (b + n)) x by
      rw [← integral_const_mul]; refine setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ ?_
      rw [iteratedDeriv_beta_pow_eq_shiftedJacobiPoly a b n hx.1 hx.2]; field_simp
      linear_combination -(P.eval x * betaW a b x * (shiftedJacobiPoly ℝ a b n).eval x) * hsign,
    setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral_poly_mul_iteratedDeriv_beta n (p := a + n) (q := b + n)
      (by linarith) (by linarith) P]
  linear_combination ((n ! : ℝ)⁻¹ * ∫ x in (0 : ℝ)..1,
    (derivative^[n] P).eval x * betaW (a + n) (b + n) x) * hsign

end Rodrigues

/-! ### Diagonal shifted Jacobi kernel and exact `k`-th moment sum -/
section DiagonalKernel

/-- Diagonal Christoffel–Darboux kernel of degree `< N` for shifted Jacobi polynomials. -/
def shiftedJacobiDiagKernel (N : ℕ) (a b x : ℝ) : ℝ :=
  ∑ n ∈ range N, (shiftedJacobiNormSq a b n)⁻¹ * ((shiftedJacobiPoly ℝ a b n).eval x) ^ 2

/-- Definitional formula for `shiftedJacobiDiagKernel`. -/
theorem shiftedJacobiDiagKernel_def (N : ℕ) (a b x : ℝ) :
    shiftedJacobiDiagKernel N a b x = ∑ n ∈ range N,
      (shiftedJacobiNormSq a b n)⁻¹ * ((shiftedJacobiPoly ℝ a b n).eval x) ^ 2 := by rfl

/-- Nonnegativity of `shiftedJacobiDiagKernel N a b x` for `0 < a` and `0 < b`. -/
theorem shiftedJacobiDiagKernel_nonneg (N : ℕ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (x : ℝ) :
    0 ≤ shiftedJacobiDiagKernel N a b x :=
  shiftedJacobiDiagKernel_def N a b x ▸ sum_nonneg fun n _ ↦
    mul_nonneg (inv_nonneg.mpr (shiftedJacobiNormSq_pos ha hb n).le) (sq_nonneg _)

private lemma iterate_derivative_X_pow (m n : ℕ) :
    (derivative^[n] (X ^ m : ℝ[X])) = C ((m.descFactorial n : ℕ) : ℝ) * X ^ (m - n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, derivative_C_mul, derivative_X_pow,
      Nat.descFactorial_succ, Nat.cast_mul, map_mul, Nat.sub_sub]; ring

private lemma poch_eq_zero_of_le {m k i : ℕ} (hmi : m ≤ i) (hik : i < m + k) :
    poch k ((m : ℝ) - i) = 0 := by
  rw [poch, ascPochhammer_eval_eq_prod]
  exact prod_eq_zero (Finset.mem_range.mpr (by omega : i - m < k)) (by rw [Nat.cast_sub hmi]; ring)

private lemma shiftedJacobi_moment_term {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {n k : ℕ}
    (hn : 1 ≤ n) :
    (shiftedJacobiNormSq a b n)⁻¹ * ∫ x in Icc (0 : ℝ) 1,
        x ^ k * ((shiftedJacobiPoly ℝ a b n).eval x) ^ 2 * betaW a b x =
      (k ! : ℝ)⁻¹ * ∑ i ∈ range (k + 1), (-1 : ℝ) ^ i * (k.choose i : ℝ) * (a + b + 2 * n - 1) *
        (poch k ((n + 1 : ℕ) - i : ℝ) * poch k (a + n - i) /
          poch (k + 1) (a + b + 2 * n - i - 1)) := by
  let P := shiftedJacobiPoly ℝ a b n
  let c (j : ℕ) : ℝ := (-1 : ℝ) ^ (n - j) * Ring.choose (a + n - 1) (n - j) *
    Ring.choose (a + b + n + j - 2) j * (((j + k).descFactorial n : ℕ) : ℝ)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hderiv : derivative^[n] (X ^ k * P) = ∑ j ∈ range (n + 1), C (c j) * X ^ (j + k - n) := by
    rw [show P = _ from shiftedJacobiPoly_eq_sum_pow_X ℝ a b n, mul_sum, iterate_derivative_sum]
    exact sum_congr rfl fun j _ ↦ by
      rw [mul_left_comm, ← pow_add, add_comm k j, iterate_derivative_C_mul,
        iterate_derivative_X_pow, ← mul_assoc, ← map_mul]
  rw [setIntegral_congr_fun measurableSet_Icc (fun x _ ↦ show _ = (X ^ k * P).eval x *
      P.eval x * betaW a b x by simp only [eval_mul, eval_pow, eval_X]; ring),
    integral_Icc_poly_mul_shiftedJacobiPoly_eq_iteratedDeriv ha hb n, hderiv,
    setIntegral_congr_fun measurableSet_Icc (fun x _ ↦ show _ = ∑ j ∈ range (n + 1),
        c j * (x ^ (j + k - n) * betaW (a + n) (b + n) x) by
        simp only [eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X, sum_mul]
        exact sum_congr rfl fun _ _ ↦ by ring),
    integral_finsetSum _ fun j _ ↦ ((integrableOn_Icc_betaWeight_mul (by linarith : 0 < a + n)
      (by linarith : 0 < b + n) (continuous_pow (j + k - n)).continuousOn).congr_fun
      (fun _ _ ↦ by ring) measurableSet_Icc).const_mul _,
    sum_congr rfl fun j _ ↦ (integral_const_mul _ _).trans
      (congrArg _ (integral_Icc_pow_mul_betaWeight (by linarith) (by linarith) _)),
    ← sum_range_reflect _ (n + 1), mul_sum, mul_sum, mul_sum,
    ← sum_subset (range_mono (Nat.succ_le_succ (min_le_left n k))),
    ← sum_subset (range_mono (Nat.succ_le_succ (min_le_right n k)))]
  · refine sum_congr rfl fun i hi ↦ ?_
    have hle := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hin : i ≤ n := hle.trans (min_le_left n k)
    have hik : i ≤ k := hle.trans (min_le_right n k)
    have : (i : ℝ) ≤ n := by exact_mod_cast hin
    have : (i : ℝ) ≤ k := by exact_mod_cast hik
    have hpoch_n : poch k (((n + 1 : ℕ) : ℝ) - i) =
        (((n - i + k)! : ℕ) : ℝ) / (((n - i)! : ℕ) : ℝ) := by
      have h := poch_eq_gamma_div (by positivity : (0 : ℝ) < ((n - i : ℕ) : ℝ) + 1) k
      rwa [show ((n - i : ℕ) : ℝ) + 1 + k = ((n - i + k : ℕ) : ℝ) + 1 by rw [Nat.cast_add]; ring,
        Real.Gamma_nat_eq_factorial, Real.Gamma_nat_eq_factorial,
        show ((n - i : ℕ) : ℝ) + 1 = ((n + 1 : ℕ) : ℝ) - i by
          rw [Nat.cast_sub hin]; push_cast; ring] at h
    have hdesc : (((n - i + k).descFactorial n : ℕ) : ℝ) =
        (((n - i + k)! : ℕ) : ℝ) / (((k - i)! : ℕ) : ℝ) := by
      rw [eq_div_iff (by positivity), mul_comm]
      have h1 := Nat.factorial_mul_descFactorial (show n ≤ n - i + k by omega)
      rw [show n - i + k - n = k - i by omega] at h1; exact_mod_cast h1
    have hchoose_k : (k.choose i : ℝ) = (k ! : ℝ) / ((i ! : ℝ) * (((k - i)! : ℕ) : ℝ)) := by
      rw [eq_div_iff (by positivity), ← mul_assoc]
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hik
    dsimp only [c]
    rw [show n + 1 - 1 - i = n - i by omega, show n - (n - i) = i by omega,
      show n - i + k - n = k - i by omega, shiftedJacobiNormSq_def,
      ringChoose_eq_gamma_div (by linarith : 0 < a + b + n - 1) n (by ring),
      ringChoose_eq_gamma_div (by linarith : 0 < a + n - i) i (by ring),
      ringChoose_eq_gamma_div (by linarith : 0 < a + b + n - 1) (n - i) (by ring), hpoch_n, hdesc,
      hchoose_k, poch_eq_gamma_div (by linarith) k, poch_eq_gamma_div (by linarith) (k + 1),
      ProbabilityTheory.beta, gamma_add_two_mul (by linarith), Nat.cast_sub hin, Nat.cast_sub hik,
      show a + b + n - 1 + n = a + b + 2 * n - 1 by ring, show a + n - i + i = a + n by ring,
      show a + b + n - 1 + ((n : ℝ) - i) = a + b + 2 * n - i - 1 by ring,
      show a + n - i + k = a + n + (k - i) by ring,
      show a + b + 2 * n - i - 1 + ((k + 1 : ℕ) : ℝ) = a + b + 2 * n + (k - i) by push_cast; ring,
      show a + n + ((k : ℝ) - i) + (b + n) = a + b + 2 * n + (k - i) by ring,
      add_comm (n : ℝ) a, add_comm (n : ℝ) b]
    field_simp [gamma_ne (by linarith : 0 < a + n), gamma_ne (by linarith : 0 < b + n),
      gamma_ne (by linarith : 0 < a + n - i), gamma_ne (by linarith : 0 < a + b + n - 1),
      gamma_ne (by linarith : 0 < a + b + 2 * n - i - 1),
      gamma_ne (by linarith : 0 < a + b + 2 * n - 1),
      gamma_ne (by linarith : 0 < a + b + 2 * n + (k - i))]
  · intro i hi hni; have := Finset.mem_range.mp hi; have := mt Finset.mem_range.mpr hni
    rw [poch_eq_zero_of_le (by omega : n + 1 ≤ i) (by omega)]; simp
  · intro i hi hni; have := Finset.mem_range.mp hi; have := mt Finset.mem_range.mpr hni
    dsimp only [c]; rw [show n + 1 - 1 - i = n - i by omega,
      Nat.descFactorial_eq_zero_iff_lt.mpr (by omega : n - i + k < n)]; simp

/-- **Exact `k`-th moment of the diagonal shifted Jacobi kernel** on `[0, 1]`, valid for all
`1 ≤ N`, `1 ≤ k`, `0 < a`, and `0 < b` (including `a + b = 1`). -/
theorem integral_Icc_pow_mul_shiftedJacobiDiagKernel {N k : ℕ} (hN : 1 ≤ N) (hk : 1 ≤ k)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∫ x in Icc (0 : ℝ) 1,
      x ^ k * shiftedJacobiDiagKernel N a b x * (x ^ (a - 1) * (1 - x) ^ (b - 1)) =
      (k ! : ℝ)⁻¹ * ∑ i ∈ range k, (-1 : ℝ) ^ i * ((k - 1).choose i : ℝ) *
        (((ascPochhammer ℝ k).eval ((N : ℝ) - i) *
            (ascPochhammer ℝ k).eval (a + N - i - 1)) /
          (ascPochhammer ℝ k).eval (a + b + 2 * N - i - 2)) := by
  let g (m i : ℕ) : ℝ :=
    poch k ((m : ℝ) - i) * poch k (a + m - i - 1) / poch k (a + b + 2 * m - i - 2)
  let F (m : ℕ) : ℝ := (k ! : ℝ)⁻¹ * ∑ i ∈ range k, (-1 : ℝ) ^ i * ((k - 1).choose i : ℝ) * g m i
  let T (n : ℕ) : ℝ := (shiftedJacobiNormSq a b n)⁻¹ *
    ∫ x in Icc (0 : ℝ) 1, x ^ k * ((shiftedJacobiPoly ℝ a b n).eval x) ^ 2 * betaW a b x
  have hbase : T 0 = F 1 := by
    dsimp only [T, F]; rw [sum_eq_single 0, shiftedJacobiPoly_zero, shiftedJacobiNormSq_def]
    · simp only [eval_one, one_pow, mul_one, Nat.cast_zero, mul_zero, add_zero, zero_add,
        Ring.choose_zero_right, one_mul, Nat.cast_one, sub_zero, pow_zero, Nat.choose_zero_right,
        g, poch, add_sub_cancel_right, show a + b + 2 - 2 = a + b by ring, ascPochhammer_eval_one]
      rw [integral_Icc_pow_mul_betaWeight ha hb k, ProbabilityTheory.beta,
        show (ascPochhammer ℝ k).eval a = poch k a from rfl,
        show (ascPochhammer ℝ k).eval (a + b) = poch k (a + b) from rfl, poch_eq_gamma_div ha k,
        poch_eq_gamma_div (by linarith) k, show a + k + b = a + b + k by ring]
      field_simp [gamma_ne ha, gamma_ne hb, gamma_ne (by linarith : 0 < a + b),
        gamma_ne (by linarith [Nat.cast_nonneg (α := ℝ) k] : 0 < a + b + k)]
    · intro i hi hi0; dsimp only [g]
      rw [poch_eq_zero_of_le (Nat.one_le_iff_ne_zero.mpr hi0)
        (by have := Finset.mem_range.mp hi; omega)]; simp
    · exact fun h0 ↦ absurd (Finset.mem_range.mpr hk) h0
  have htelescope (n : ℕ) (hn : 1 ≤ n) : T n = F (n + 1) - F n := by
    dsimp only [T, F]; rw [shiftedJacobi_moment_term ha hb hn, ← mul_sub]; congr 1
    have hFn : -(∑ i ∈ range (k + 1), if i = 0 then (0 : ℝ) else
          (-1 : ℝ) ^ i * ((k - 1).choose (i - 1) : ℝ) * g n (i - 1)) =
        ∑ j ∈ range k, (-1 : ℝ) ^ j * ((k - 1).choose j : ℝ) * g n j := by
      rw [range_eq_Ico, sum_eq_sum_Ico_succ_bot (Nat.succ_pos k)]
      simp only [↓reduceIte, zero_add]
      rw [sum_Ico_eq_sum_range, show k + 1 - 1 = k by omega, ← sum_neg_distrib]
      exact sum_congr rfl fun j _ ↦ by simp [show (1 + j : ℕ) = j + 1 by omega, pow_succ]
    rw [show ∑ i ∈ range k, (-1 : ℝ) ^ i * ((k - 1).choose i : ℝ) * g (n + 1) i =
        ∑ i ∈ range (k + 1), (-1 : ℝ) ^ i * ((k - 1).choose i : ℝ) * g (n + 1) i by
        rw [sum_range_succ, Nat.choose_eq_zero_of_lt (by omega : k - 1 < k)]; simp,
      ← hFn, sub_neg_eq_add, ← sum_add_distrib]
    refine sum_congr rfl fun i hi ↦ ?_
    have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    by_cases hin : i ≤ n
    · have : (1 : ℝ) ≤ n := by exact_mod_cast hn
      have : (i : ℝ) ≤ n := by exact_mod_cast hin
      set A : ℝ := a + b + 2 * n - i - 1; have hA : 0 < A := by dsimp only [A]; linarith
      have hne0 := (poch_pos hA k).ne'; have hne1 := (poch_pos (by linarith : 0 < A + 1) k).ne'
      have hP1 : poch (k + 1) A = A * poch k (A + 1) := by simp [poch, ascPochhammer_succ_left]
      have hg1 : g (n + 1) i =
          poch k (((n + 1 : ℕ) : ℝ) - i) * poch k (a + n - i) / poch k (A + 1) := by
        dsimp only [g, A]; congr 1; · congr 1; congr 1; push_cast; ring
        · congr 1; push_cast; ring
      rcases eq_or_ne i 0 with rfl | hi0
      · simp only [↓reduceIte, add_zero, Nat.choose_zero_right, Nat.cast_one, hg1]
        rw [hP1, show A = a + b + 2 * n - 1 by dsimp only [A]; simp]
        field_simp [hne1, (show a + b + 2 * (n : ℝ) - 1 ≠ 0 by linarith)]
      · have hg0 : g n (i - 1) =
            poch k (((n + 1 : ℕ) : ℝ) - i) * poch k (a + n - i) / poch k A := by
          dsimp only [g, A]; rw [Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr hi0)]
          congr 1; · congr 1 <;> (congr 1; push_cast; ring)
          · congr 1; push_cast; ring
        simp only [hi0, ↓reduceIte, hg1, hg0]
        have hcomb : ((k - 1).choose i : ℝ) * A + ((k - 1).choose (i - 1) : ℝ) * (A + k) =
            (k.choose i : ℝ) * (a + b + 2 * n - 1) := by
          rcases k with _ | k'; · omega
          rcases i with _ | i'; · omega
          have h1 : (k'.choose (i' + 1) : ℝ) + (k'.choose i' : ℝ) =
              ((k' + 1).choose (i' + 1) : ℝ) := by
            exact_mod_cast (add_comm _ _).trans (Nat.choose_succ_succ k' i').symm
          have h2 : ((k' + 1 : ℕ) : ℝ) * (k'.choose i' : ℝ) =
              ((i' + 1 : ℕ) : ℝ) * ((k' + 1).choose (i' + 1) : ℝ) := by
            exact_mod_cast (Nat.add_one_mul_choose_eq k' i').trans (mul_comm _ _)
          have hAi : A + ((i' + 1 : ℕ) : ℝ) = a + b + 2 * n - 1 := by dsimp only [A]; ring
          simp only [Nat.add_sub_cancel]
          linear_combination A * h1 + h2 + ((k' + 1).choose (i' + 1) : ℝ) * hAi
        have hdiv1 : (poch k (A + 1))⁻¹ = A / poch (k + 1) A := by
          rw [hP1]; field_simp [hne1, hA.ne']
        have hdiv2 : (poch k A)⁻¹ = (A + k) / poch (k + 1) A := by
          rw [show poch (k + 1) A = poch k A * (A + k) by simp [poch, ascPochhammer_succ_right]]
          field_simp [hne0, (by linarith [Nat.cast_nonneg (α := ℝ) k] : A + k ≠ 0)]
        rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, hdiv1, hdiv2]
        linear_combination -((-1 : ℝ) ^ i * (poch k (((n + 1 : ℕ) : ℝ) - i) *
          poch k (a + n - i) / poch (k + 1) A)) * hcomb
    · have hi0 : i ≠ 0 := by omega
      have hz := poch_eq_zero_of_le (m := n + 1) (k := k) (i := i) (by omega) (by omega)
      have hz0 : g n (i - 1) = 0 := by
        dsimp only [g]; rw [show (n : ℝ) - ((i - 1 : ℕ) : ℝ) = ((n + 1 : ℕ) : ℝ) - i by
          rw [Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr hi0)]; push_cast; ring, hz]; simp
      simp only [hi0, ↓reduceIte, hz0, mul_zero, add_zero]; dsimp only [g]; rw [hz]; simp
  rw [setIntegral_congr_fun measurableSet_Icc (fun x _ ↦ show _ = ∑ n ∈ range N,
      (shiftedJacobiNormSq a b n)⁻¹ * (x ^ k * ((shiftedJacobiPoly ℝ a b n).eval x) ^ 2 *
        betaW a b x) by
      simp only [shiftedJacobiDiagKernel_def, mul_sum, sum_mul]
      exact sum_congr rfl fun _ _ ↦ by ring),
    integral_finsetSum _ fun n _ ↦ ((integrableOn_Icc_betaWeight_mul ha hb
      ((continuous_pow k).mul ((shiftedJacobiPoly ℝ a b n).continuous.pow 2)).continuousOn)
        |>.congr_fun (fun _ _ ↦ by dsimp only [Pi.mul_apply, Pi.pow_apply]; ring)
          measurableSet_Icc).const_mul _,
    sum_congr rfl fun _ _ ↦ integral_const_mul _ _]
  obtain ⟨M, rfl⟩ := Nat.exists_eq_add_of_le' hN; clear hN
  change ∑ n ∈ range (M + 1), T n = F (M + 1)
  induction M with
  | zero => simpa using hbase
  | succ M ih => rw [sum_range_succ, ih, htelescope (M + 1) (Nat.succ_pos M)]; ring

end DiagonalKernel

/-! ### Unitary (`β = 2`) Selberg / Jacobi ensemble via `DeterminantalCorrelation` -/
section SelbergUnitary

/-- Evaluation determinant of any monic polynomial basis `p_0, …, p_{N - 1}` with
`natDegree (p j) = j` equals `∏ i, ∏ j > i, (x j - x i)` over any commutative ring `R`. -/
theorem det_eval_monic_eq_vandermonde {R : Type*} [CommRing R] {N : ℕ}
    (p : Fin N → R[X]) (hmonic : ∀ j, (p j).Monic) (hdeg : ∀ j, (p j).natDegree = j.val)
    (x : Fin N → R) :
    (Matrix.of fun i j : Fin N ↦ (p j).eval (x i)).det =
      ∏ i : Fin N, ∏ j ∈ Ioi i, (x j - x i) :=
  (Matrix.det_eval_matrixOfPolynomials_eq_det_vandermonde x p hdeg hmonic).symm.trans
    (Matrix.det_vandermonde x)

/-- The `n`-th `L²(ℝ)`-orthonormal shifted Jacobi function supported on `[0, 1]`. -/
def orthonormalShiftedJacobiFun (a b : ℝ) (n : ℕ) : ℝ → ℝ :=
  indicator (Icc 0 1) fun x ↦ x ^ ((a - 1) / 2) * (1 - x) ^ ((b - 1) / 2) *
    (shiftedJacobiPoly ℝ a b n).eval x / Real.sqrt (shiftedJacobiNormSq a b n)

/-- Definitional formula for `orthonormalShiftedJacobiFun`. -/
theorem orthonormalShiftedJacobiFun_def (a b : ℝ) (n : ℕ) :
    orthonormalShiftedJacobiFun a b n = indicator (Icc 0 1) fun x ↦
      x ^ ((a - 1) / 2) * (1 - x) ^ ((b - 1) / 2) *
        (shiftedJacobiPoly ℝ a b n).eval x / Real.sqrt (shiftedJacobiNormSq a b n) := by rfl

private lemma orthoFun_mul_eq (a b : ℝ) (m n : ℕ) (x : ℝ) :
    orthonormalShiftedJacobiFun a b m x * orthonormalShiftedJacobiFun a b n x =
      indicator (Icc 0 1) (fun x ↦
        (Real.sqrt (shiftedJacobiNormSq a b m) * Real.sqrt (shiftedJacobiNormSq a b n))⁻¹ *
          (betaW a b x * (shiftedJacobiPoly ℝ a b m).eval x * (shiftedJacobiPoly ℝ a b n).eval x))
        x := by
  rw [orthonormalShiftedJacobiFun_def, orthonormalShiftedJacobiFun_def]
  by_cases hx : x ∈ Icc (0 : ℝ) 1
  · rw [indicator_of_mem hx, indicator_of_mem hx, indicator_of_mem hx, div_mul_div_comm,
      ← div_eq_inv_mul]; congr 1; dsimp only [betaW]
    rw [← rpow_half_sq (p := a - 1) hx.1, ← rpow_half_sq (p := b - 1) (sub_nonneg.mpr hx.2)]; ring
  · rw [indicator_of_notMem hx, indicator_of_notMem hx, indicator_of_notMem hx, zero_mul]

/-- Square-integrability `MemLp (orthonormalShiftedJacobiFun a b n) 2 volume` for `0 < a, 0 < b`. -/
theorem memLp_orthonormalShiftedJacobiFun {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (n : ℕ) :
    MemLp (orthonormalShiftedJacobiFun a b n) 2 volume := by
  have hmeas : Measurable (orthonormalShiftedJacobiFun a b n) :=
    ((((measurable_id.pow_const _).mul ((measurable_const.sub measurable_id).pow_const _)).mul
      (shiftedJacobiPoly ℝ a b n).continuous.measurable).div_const _).indicator measurableSet_Icc
  rw [memLp_two_iff_integrable_sq hmeas.aestronglyMeasurable,
    show (fun x ↦ orthonormalShiftedJacobiFun a b n x ^ 2) = indicator (Icc 0 1) fun x ↦
      (shiftedJacobiNormSq a b n)⁻¹ * (betaW a b x * ((shiftedJacobiPoly ℝ a b n).eval x) ^ 2) from
      _root_.funext fun x ↦ by
        rw [sq, orthoFun_mul_eq, Real.mul_self_sqrt (shiftedJacobiNormSq_pos ha hb n).le]
        congr 1; ext t; ring,
    integrable_indicator_iff measurableSet_Icc]
  exact (integrableOn_Icc_betaWeight_mul ha hb
    ((shiftedJacobiPoly ℝ a b n).continuous.pow 2).continuousOn).const_mul _

/-- `L²(ℝ)`-orthonormality of `orthonormalShiftedJacobiFun a b` for `0 < a` and `0 < b`. -/
theorem integral_orthonormalShiftedJacobiFun_mul {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (m n : ℕ) :
    ∫ x : ℝ, orthonormalShiftedJacobiFun a b m x * orthonormalShiftedJacobiFun a b n x =
      if m = n then 1 else 0 := by
  rw [_root_.funext (orthoFun_mul_eq a b m n), integral_indicator measurableSet_Icc,
    integral_const_mul]
  split_ifs with hmn
  · subst hmn; have hpos := shiftedJacobiNormSq_pos ha hb m
    rw [Real.mul_self_sqrt hpos.le, show ∫ x in Icc (0 : ℝ) 1, betaW a b x *
        (shiftedJacobiPoly ℝ a b m).eval x * (shiftedJacobiPoly ℝ a b m).eval x =
        shiftedJacobiNormSq a b m by
      simpa [sq, mul_assoc] using integral_Icc_shiftedJacobiPoly_sq ha hb m,
      inv_mul_cancel₀ hpos.ne']
  · rw [integral_Icc_shiftedJacobiPoly_mul_eq_zero ha hb hmn, mul_zero]

private lemma orthoFun_fin_ortho {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {N : ℕ} (j k : Fin N) :
    ∫ x : ℝ, orthonormalShiftedJacobiFun a b j.val x * orthonormalShiftedJacobiFun a b k.val x =
      if j = k then 1 else 0 := by
  rw [integral_orthonormalShiftedJacobiFun_mul ha hb j.val k.val]
  by_cases h : j = k <;> simp [h, Fin.val_ne_of_ne]

private lemma detDensity_orthoFun_eq {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (N : ℕ) (x : Fin N → ℝ) :
    ProbabilityTheory.detDensity (fun j : Fin N ↦ orthonormalShiftedJacobiFun a b j.val) x =
      (unitBox N).indicator (fun x ↦
        (∏ j ∈ range N, monicShiftedJacobiNormSq a b j)⁻¹ * ((N ! : ℝ)⁻¹ * selbergW a b x)) x := by
  let ψ : Fin N → ℝ → ℝ := fun j ↦ orthonormalShiftedJacobiFun a b j.val
  let M : Matrix (Fin N) (Fin N) ℝ := Matrix.of fun i j ↦ ψ j (x i)
  rw [ProbabilityTheory.detDensity_def]
  change ((N ! : ℕ) : ℝ)⁻¹ * M.det ^ 2 = _
  by_cases hx : x ∈ unitBox N
  · rw [indicator_of_mem hx]
    let Drow := Matrix.diagonal fun i : Fin N ↦ x i ^ ((a - 1) / 2) * (1 - x i) ^ ((b - 1) / 2)
    let Dcol := Matrix.diagonal fun j : Fin N ↦
      (shiftedJacobiPoly ℝ a b j.val).coeff j.val / Real.sqrt (shiftedJacobiNormSq a b j.val)
    let P := Matrix.of fun i j : Fin N ↦ (monicShiftedJacobiPoly ℝ a b j.val).eval (x i)
    have hc (j : Fin N) : 0 < (shiftedJacobiPoly ℝ a b j.val).coeff j.val :=
      coeff_shiftedJacobiPoly_self ℝ a b j.val ▸ ringChoose_pos_of_pos ha hb j.val
    have hM : M = Drow * P * Dcol := by
      ext i j; simp only [M, ψ, Drow, Dcol, P, Matrix.of_apply, Matrix.diagonal_mul,
        Matrix.mul_diagonal, orthonormalShiftedJacobiFun_def, indicator_of_mem (hx i (mem_univ i)),
        monicShiftedJacobiPoly_def, eval_mul, eval_C]; field_simp [(hc j).ne']
    rw [hM, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_diagonal,
      det_eval_monic_eq_vandermonde (fun j : Fin N ↦ monicShiftedJacobiPoly ℝ a b j.val)
        (fun j ↦ monic_monicShiftedJacobiPoly ℝ (hc j).ne')
        (fun j ↦ natDegree_monicShiftedJacobiPoly ℝ (hc j).ne') x,
      mul_pow, mul_pow,
      show (∏ i : Fin N, x i ^ ((a - 1) / 2) * (1 - x i) ^ ((b - 1) / 2)) ^ 2 =
          ∏ i : Fin N, betaW a b (x i) by
        rw [← Finset.prod_pow]; exact prod_congr rfl fun i _ ↦ by
          rw [mul_pow, rpow_half_sq (hx i (mem_univ i)).1,
            rpow_half_sq (sub_nonneg.mpr (hx i (mem_univ i)).2)],
      show (∏ i : Fin N, ∏ j ∈ Ioi i, (x j - x i)) ^ 2 =
          ∏ i : Fin N, ∏ j ∈ Ioi i, (x i - x j) ^ 2 by
        rw [← Finset.prod_pow]; exact prod_congr rfl fun i _ ↦ by
          rw [← Finset.prod_pow]; exact prod_congr rfl fun _ _ ↦ by ring,
      show (∏ j : Fin N, (shiftedJacobiPoly ℝ a b j.val).coeff j.val /
            Real.sqrt (shiftedJacobiNormSq a b j.val)) ^ 2 =
          (∏ j ∈ range N, monicShiftedJacobiNormSq a b j)⁻¹ by
        rw [← Finset.prod_pow, ← prod_inv_distrib, Fin.prod_univ_eq_prod_range fun j ↦
          ((shiftedJacobiPoly ℝ a b j).coeff j / Real.sqrt (shiftedJacobiNormSq a b j)) ^ 2]
        refine prod_congr rfl fun j _ ↦ ?_
        rw [div_pow, Real.sq_sqrt (shiftedJacobiNormSq_pos ha hb j).le,
          coeff_shiftedJacobiPoly_self, shiftedJacobiNormSq_def, monicShiftedJacobiNormSq_def]
        have := ringChoose_pos_of_pos ha hb j; have hj := Nat.cast_nonneg (α := ℝ) j
        field_simp [gamma_ne (by linarith : 0 < (j : ℝ) + a),
          gamma_ne (by linarith : 0 < (j : ℝ) + b), gamma_ne (by linarith : 0 < a + b + 2 * j)]]
    dsimp only [selbergW]; ring
  · rw [indicator_of_notMem hx]
    have ⟨i₀, hi₀⟩ : ∃ i : Fin N, x i ∉ Icc (0 : ℝ) 1 := by
      by_contra hall; push Not at hall; exact hx fun i _ ↦ hall i
    rw [Matrix.det_eq_zero_of_row_eq_zero i₀ fun j ↦ by
        simp [M, ψ, orthonormalShiftedJacobiFun_def, indicator_of_notMem hi₀],
      zero_pow two_ne_zero, mul_zero]

private lemma integral_mul_detDensity_orthoFun {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (N : ℕ)
    (f : (Fin N → ℝ) → ℝ) :
    ∫ x : Fin N → ℝ, f x * ProbabilityTheory.detDensity
        (fun j : Fin N ↦ orthonormalShiftedJacobiFun a b j.val) x =
      (∏ j ∈ range N, monicShiftedJacobiNormSq a b j)⁻¹ * ((N ! : ℝ)⁻¹ *
        ∫ x in unitBox N, (f x * ∏ i : Fin N, ∏ j ∈ Ioi i, (x i - x j) ^ 2) *
          ∏ i : Fin N, betaW a b (x i)) := by
  rw [show (fun x ↦ f x * ProbabilityTheory.detDensity
        (fun j : Fin N ↦ orthonormalShiftedJacobiFun a b j.val) x) =
      (unitBox N).indicator (fun x ↦ (∏ j ∈ range N, monicShiftedJacobiNormSq a b j)⁻¹ *
        ((N ! : ℝ)⁻¹ * ((f x * ∏ i : Fin N, ∏ j ∈ Ioi i, (x i - x j) ^ 2) *
          ∏ i : Fin N, betaW a b (x i)))) from _root_.funext fun x ↦ by
      rw [detDensity_orthoFun_eq ha hb N x]; by_cases hx : x ∈ unitBox N
      · simp only [indicator_of_mem hx, selbergW]; ring
      · simp only [indicator_of_notMem hx, mul_zero],
    integral_indicator (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc),
    integral_const_mul, integral_const_mul]

/-- Integrability of the unitary (`β = 2`) Selberg/Jacobi ensemble density on `[0, 1]^N`. -/
theorem integrableOn_selbergUnitary {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (N : ℕ) :
    IntegrableOn (fun x : Fin N → ℝ ↦ (∏ i : Fin N, ∏ j ∈ Ioi i, (x i - x j) ^ 2) *
        ∏ i : Fin N, x i ^ (a - 1) * (1 - x i) ^ (b - 1))
      (Set.univ.pi fun _ : Fin N ↦ Icc (0 : ℝ) 1) volume := by
  have hZ : 0 < ∏ j ∈ range N, monicShiftedJacobiNormSq a b j :=
    prod_pos fun j _ ↦ monicShiftedJacobiNormSq_pos ha hb j
  change IntegrableOn (selbergW a b) (unitBox N) volume
  rw [← integrable_indicator_iff (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc),
    show (unitBox N).indicator (selbergW a b) = fun x ↦
      ((∏ j ∈ range N, monicShiftedJacobiNormSq a b j) * (N ! : ℝ)) *
        ProbabilityTheory.detDensity (fun j : Fin N ↦ orthonormalShiftedJacobiFun a b j.val) x from
      _root_.funext fun x ↦ by
        rw [detDensity_orthoFun_eq ha hb N x]; by_cases hx : x ∈ unitBox N
        · simp only [indicator_of_mem hx]; field_simp [hZ.ne']
        · simp only [indicator_of_notMem hx, mul_zero]]
  exact (ProbabilityTheory.integrable_detDensity
    (fun j : Fin N ↦ memLp_orthonormalShiftedJacobiFun ha hb j.val)).const_mul _

/-- Integrability on `[0, 1]^N` of a bounded measurable single-coordinate observable against the
unitary (`β = 2`) Selberg/Jacobi ensemble density. -/
theorem integrableOn_selbergUnitary_mul {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {N : ℕ}
    (i : Fin N) {g : ℝ → ℝ} (hgm : Measurable g) (hgb : ∃ C, ∀ t, |g t| ≤ C) :
    IntegrableOn (fun x : Fin N → ℝ ↦ (g (x i) * ∏ r : Fin N, ∏ s ∈ Ioi r, (x r - x s) ^ 2) *
        ∏ r : Fin N, x r ^ (a - 1) * (1 - x r) ^ (b - 1))
      (Set.univ.pi fun _ : Fin N ↦ Icc (0 : ℝ) 1) volume := by
  obtain ⟨C, hC⟩ := hgb
  exact IntegrableOn.congr_fun ((integrableOn_selbergUnitary ha hb N).bdd_mul
    (hgm.comp (measurable_pi_apply i)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x ↦ by simpa [Real.norm_eq_abs] using hC (x i)))
    (fun _ _ ↦ by dsimp only [Function.comp_apply]; ring)
    (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc)

/-- **Unitary (`β = 2`) Selberg integral evaluation** on `[0, 1]^N` for `N : ℕ`, `0 < a, 0 < b`. -/
theorem selbergUnitaryPartition_eq_prod_Gamma {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (N : ℕ) :
    (N ! : ℝ)⁻¹ * ∫ x in Set.univ.pi (fun _ : Fin N ↦ Icc (0 : ℝ) 1),
        (∏ i : Fin N, ∏ j ∈ Ioi i, (x i - x j) ^ 2) *
          ∏ i : Fin N, x i ^ (a - 1) * (1 - x i) ^ (b - 1) =
      ∏ j ∈ range N, ((j ! : ℝ) * Real.Gamma (a + j) * Real.Gamma (b + j) /
        Real.Gamma (a + b + N - 1 + j)) := by
  have hZ : 0 < ∏ j ∈ range N, monicShiftedJacobiNormSq a b j :=
    prod_pos fun j _ ↦ monicShiftedJacobiNormSq_pos ha hb j
  have hone := ProbabilityTheory.integral_detDensity_eq_one
    (fun j : Fin N ↦ memLp_orthonormalShiftedJacobiFun ha hb j.val) (orthoFun_fin_ortho ha hb)
  have hrel := integral_mul_detDensity_orthoFun ha hb N (fun _ ↦ 1)
  simp only [one_mul] at hrel; rw [hrel] at hone
  rw [← prod_monicShiftedJacobiNormSq_eq_prod_Gamma ha hb N]
  field_simp [hZ.ne'] at hone ⊢; linarith

/-- Strict positivity of the unitary (`β = 2`) Selberg partition function for `0 < a, 0 < b`. -/
theorem selbergUnitaryPartition_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (N : ℕ) :
    0 < (N ! : ℝ)⁻¹ * ∫ x in Set.univ.pi (fun _ : Fin N ↦ Icc (0 : ℝ) 1),
      (∏ i : Fin N, ∏ j ∈ Ioi i, (x i - x j) ^ 2) *
        ∏ i : Fin N, x i ^ (a - 1) * (1 - x i) ^ (b - 1) := by
  rw [selbergUnitaryPartition_eq_prod_Gamma ha hb N,
    ← prod_monicShiftedJacobiNormSq_eq_prod_Gamma ha hb N]
  exact prod_pos fun j _ ↦ monicShiftedJacobiNormSq_pos ha hb j

/-- **One-point density reduction for the unitary (`β = 2`) Selberg/Jacobi ensemble** via
`ProbabilityTheory.integral_sum_emb_mul_detDensity` at `r = 1`. -/
theorem selbergUnitary_singleCoord_integral_div_eq {N : ℕ} [NeZero N] {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) {g : ℝ → ℝ} (hgm : Measurable g) (hgb : ∃ C, ∀ t, |g t| ≤ C) :
    ((N ! : ℝ)⁻¹ * ∫ x in Set.univ.pi (fun _ : Fin N ↦ Icc (0 : ℝ) 1),
        (g (x 0) * ∏ i : Fin N, ∏ j ∈ Ioi i, (x i - x j) ^ 2) *
          ∏ i : Fin N, x i ^ (a - 1) * (1 - x i) ^ (b - 1)) /
      ((N ! : ℝ)⁻¹ * ∫ x in Set.univ.pi (fun _ : Fin N ↦ Icc (0 : ℝ) 1),
        (∏ i : Fin N, ∏ j ∈ Ioi i, (x i - x j) ^ 2) *
          ∏ i : Fin N, x i ^ (a - 1) * (1 - x i) ^ (b - 1)) =
      (N : ℝ)⁻¹ * ∫ t in Icc (0 : ℝ) 1,
        g t * shiftedJacobiDiagKernel N a b t * (t ^ (a - 1) * (1 - t) ^ (b - 1)) := by
  let ψ : Fin N → ℝ → ℝ := fun j ↦ orthonormalShiftedJacobiFun a b j.val
  have hL2 : ∀ j : Fin N, MemLp (ψ j) 2 volume :=
    fun j ↦ memLp_orthonormalShiftedJacobiFun ha hb j.val
  have hcorr := ProbabilityTheory.integral_sum_emb_mul_detDensity (r := 1) hL2
    (orthoFun_fin_ortho ha hb) (g := fun _ : Fin 1 ↦ g) (fun _ ↦ hgm) (fun _ ↦ hgb)
  have hL : ∫ x : Fin N → ℝ,
      (∑ ι : Fin 1 ↪ Fin N, ∏ a : Fin 1, g (x (ι a))) * ProbabilityTheory.detDensity ψ x =
      (N : ℝ) * ∫ x : Fin N → ℝ, g (x 0) * ProbabilityTheory.detDensity ψ x := by
    let e : (Fin 1 ↪ Fin N) ≃ Fin N :=
      ⟨fun ι ↦ ι 0, fun i ↦ ⟨fun _ ↦ i, fun a b _ ↦ Subsingleton.elim a b⟩,
        fun ι ↦ Function.Embedding.ext fun a ↦ by rw [Subsingleton.elim a 0]; rfl, fun _ ↦ rfl⟩
    obtain ⟨C, hC⟩ := hgb
    rw [show (fun x ↦ (∑ ι : Fin 1 ↪ Fin N, ∏ a : Fin 1, g (x (ι a))) *
          ProbabilityTheory.detDensity ψ x) =
        fun x ↦ ∑ i : Fin N, g (x i) * ProbabilityTheory.detDensity ψ x from
        _root_.funext fun x ↦ by rw [sum_mul]; exact Fintype.sum_equiv e _ _ fun ι ↦ by simp [e],
      integral_finsetSum]
    · have hsymm (i : Fin N) : ∫ x : Fin N → ℝ, g (x i) * ProbabilityTheory.detDensity ψ x =
          ∫ x : Fin N → ℝ, g (x 0) * ProbabilityTheory.detDensity ψ x := by
        let σ : Equiv.Perm (Fin N) := Equiv.swap 0 i
        rw [← (MeasureTheory.volume_measurePreserving_piCongrLeft (fun _ : Fin N ↦ ℝ)
          σ).integral_comp']
        refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
        have hcoe : MeasurableEquiv.piCongrLeft (fun _ : Fin N ↦ ℝ) σ x = x ∘ σ.symm := by
          funext k; simp [MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft_apply_eq_cast]
        dsimp only; rw [hcoe, ProbabilityTheory.detDensity_comp_perm]; simp [σ]
      simp_rw [hsymm, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    · exact fun i _ ↦ (ProbabilityTheory.integrable_detDensity hL2).bdd_mul
        (hgm.comp (measurable_pi_apply i)).aestronglyMeasurable
        (Filter.Eventually.of_forall fun x ↦ by simpa [Real.norm_eq_abs] using hC (x i))
  have hR : ∫ y : Fin 1 → ℝ, (∏ a : Fin 1, g (y a)) *
        (ProbabilityTheory.gramKernelMatrix (ProbabilityTheory.gramKernel ψ) y).det =
      ∫ t in Icc (0 : ℝ) 1, g t * shiftedJacobiDiagKernel N a b t * betaW a b t := by
    rw [show ∫ y : Fin 1 → ℝ, (∏ a : Fin 1, g (y a)) *
          (ProbabilityTheory.gramKernelMatrix (ProbabilityTheory.gramKernel ψ) y).det =
        ∫ t : ℝ, g t * ProbabilityTheory.gramKernel ψ t t by
      rw [← (MeasureTheory.volume_preserving_funUnique (Fin 1) ℝ).integral_comp']
      exact integral_congr_ae (Filter.Eventually.of_forall fun y ↦ by
        simp [ProbabilityTheory.gramKernelMatrix_apply, MeasurableEquiv.funUnique_apply]),
      show (fun t : ℝ ↦ g t * ProbabilityTheory.gramKernel ψ t t) = indicator (Icc 0 1) fun t ↦
        g t * shiftedJacobiDiagKernel N a b t * betaW a b t from _root_.funext fun t ↦ by
          rw [ProbabilityTheory.gramKernel_apply, Fin.sum_univ_eq_sum_range
            (fun n ↦ orthonormalShiftedJacobiFun a b n t * orthonormalShiftedJacobiFun a b n t)]
          simp_rw [orthoFun_mul_eq]
          by_cases ht : t ∈ Icc (0 : ℝ) 1
          · simp only [indicator_of_mem ht, shiftedJacobiDiagKernel_def, mul_sum, sum_mul]
            exact sum_congr rfl fun n _ ↦ by
              rw [Real.mul_self_sqrt (shiftedJacobiNormSq_pos ha hb n).le]; ring
          · simp [indicator_of_notMem ht],
      integral_indicator measurableSet_Icc]
  rw [selbergUnitaryPartition_eq_prod_Gamma ha hb N,
    ← prod_monicShiftedJacobiNormSq_eq_prod_Gamma ha hb N, div_eq_inv_mul,
    ← integral_mul_detDensity_orthoFun ha hb N (fun x ↦ g (x 0)),
    ← hR, ← hcorr, hL, inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr (NeZero.ne N))]

/-! ### Non-vacuity witness -/

/-- Legendre (`a = b = 1, N = 2`) witness: norm `1/3`, partition `1/12`, first moment `1`. -/
theorem shiftedJacobi_legendre_witness :
    shiftedJacobiNormSq 1 1 1 = 1 / 3 ∧
      ((2 ! : ℝ)⁻¹ * ∫ x in Set.univ.pi (fun _ : Fin 2 ↦ Icc (0 : ℝ) 1),
        (∏ i : Fin 2, ∏ j ∈ Ioi i, (x i - x j) ^ 2) *
          ∏ i : Fin 2, x i ^ ((1 : ℝ) - 1) * (1 - x i) ^ ((1 : ℝ) - 1) = 1 / 12) ∧
      (∫ x in Icc (0 : ℝ) 1,
        x ^ 1 * shiftedJacobiDiagKernel 2 1 1 x *
          (x ^ ((1 : ℝ) - 1) * (1 - x) ^ ((1 : ℝ) - 1)) = 1) := by
  have h11 : (1 : ℝ) + 1 = ((1 + 1 : ℕ) : ℝ) := by norm_num
  refine ⟨?_, ?_, ?_⟩
  · rw [shiftedJacobiNormSq_def]
    norm_num [Ring.choose_one_right, Real.Gamma_nat_eq_factorial, h11,
      show (1 : ℝ) + 1 + 2 * 1 = ((3 + 1 : ℕ) : ℝ) by norm_num]
  · rw [selbergUnitaryPartition_eq_prod_Gamma (by norm_num) (by norm_num) 2,
      prod_range_succ, prod_range_one]
    norm_num [Real.Gamma_nat_eq_factorial, h11,
      show (1 : ℝ) + 1 + 2 - 1 = ((2 + 1 : ℕ) : ℝ) by norm_num,
      show (1 : ℝ) + 1 + 2 - 1 + 1 = ((3 + 1 : ℕ) : ℝ) by norm_num]
  · rw [integral_Icc_pow_mul_shiftedJacobiDiagKernel (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)]; norm_num [ascPochhammer_one]

end SelbergUnitary

end Polynomial

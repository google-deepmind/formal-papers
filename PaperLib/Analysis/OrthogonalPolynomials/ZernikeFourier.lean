module

public import PaperLib.Analysis.OrthogonalPolynomials.Zernike
public import PaperLib.Analysis.SpecialFunctions.Bessel
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import PaperLib.Analysis.OrthogonalPolynomials.Zernike.Orthogonality
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Topology.Algebra.Polynomial
import TauCeti.Analysis.SpecialFunctions.Beta.Basic

/-!
# Zernike--Hankel Fourier Transform and Uniform Sup-Norm Bounds

Establishes uniform sup-norm bounds for radial and Cartesian Zernike polynomials on the closed
unit disk, defines the complex orthonormal Zernike modes `Polynomial.zernikeComplex` factored onto
`Complex.orthonormalZernike 0` from `PaperLib.Analysis.OrthogonalPolynomials.Zernike.Orthogonality`
with their global Cartesian polynomial representation and unit-disk `L²` orthonormality, evaluates
the exact radial Zernike--Hankel transform against `Real.besselJ`, and derives the exact
two-dimensional Fourier transforms on the unit disk and scaled apertures `Metric.ball 0 R` together
with Bessel and super-exponential factorial/polynomial frequency decay bounds.

## Main declarations

* **Uniform sup-norm bounds**: `Polynomial.abs_zernikeRadial_le_one`,
  `Polynomial.abs_zernikeDisk_le`, `Polynomial.abs_zernikeDisk_zero_le`.
* **Complex Zernike modes**: `Polynomial.zernikeComplex`, `Polynomial.zernikeComplex_def`,
  `Polynomial.zernikeComplex_of_not`, `Polynomial.zernikeComplex_eq`,
  `Polynomial.zernikeComplex_eq_poly`, `Polynomial.continuous_zernikeComplex`,
  `Polynomial.norm_zernikeComplex_le`, `Polynomial.integral_zernikeComplex_mul_eq_zero`,
  `Polynomial.integral_zernikeComplex_mul`.
* **Radial Zernike--Hankel transform**: `Polynomial.integral_zernikeRadial_mul_besselJ`.
* **2D Zernike--Hankel Fourier transform and decay**:
  `Polynomial.integral_zernikeComplex_mul_cexp`, `Polynomial.integral_zernikeDisk_zero_mul_cexp`,
  `Polynomial.integral_zernikeDisk_zero_scaled_mul_cexp`,
  `Polynomial.norm_integral_zernikeDisk_mul_cexp_le`,
  `Polynomial.norm_integral_zernikeDisk_mul_cexp_le_pow_div_factorial`,
  `Polynomial.exists_norm_integral_zernikeDisk_mul_cexp_le_rpow`.

## References

* Netzer Moriya, *A Hybrid Zernike-Lyapunov Framework for Aberration-Based Statistical Wavefront
  Reconstruction of Chaotic Optical Surfaces*, arXiv:2506.16847 (2025) (source licensed under CC
  BY 4.0). -/

public section

noncomputable section

open Finset MeasureTheory Set
open scoped Real

namespace Polynomial

/-! ### 1. Uniform Sup-Norm Bounds for Radial and Cartesian Zernike Modes -/

section SupNormBounds

private def zernikeTrigU (θ : ℝ) : ℝ[X] := C (Real.cos θ) * X - C (Real.sin θ)

private def zernikeTrigV (θ : ℝ) : ℝ[X] := C (Real.sin θ) * X + C (Real.cos θ)

private def zernikeTrigP (k m : ℕ) (θ : ℝ) : ℝ[X] :=
  zernikeTrigU θ ^ k * zernikeTrigV θ ^ (k + m)

private def zernikeDiffOp (N : ℕ) (A : ℝ[X]) : ℝ[X] :=
  C (N : ℝ) * X * A - (1 + X ^ 2) * derivative A

private lemma zernikeDiffOp_add_index (j₁ j₂ : ℕ) (A B : ℝ[X]) :
    zernikeDiffOp (j₁ + j₂) (A * B) = zernikeDiffOp j₁ A * B + A * zernikeDiffOp j₂ B := by
  simp only [zernikeDiffOp, Nat.cast_add, map_add, derivative_mul]; ring

private lemma zernikeDiffOp_one_u (θ : ℝ) :
    zernikeDiffOp 1 (zernikeTrigU θ) = -zernikeTrigV θ := by
  simp [zernikeDiffOp, zernikeTrigU, zernikeTrigV]; ring

private lemma zernikeDiffOp_one_v (θ : ℝ) :
    zernikeDiffOp 1 (zernikeTrigV θ) = zernikeTrigU θ := by
  simp [zernikeDiffOp, zernikeTrigU, zernikeTrigV]; ring

private def PolyHasDerivAt (A A' : ℝ → ℝ[X]) (θ : ℝ) : Prop :=
  ∀ p : ℕ, HasDerivAt (fun t ↦ (A t).coeff p) ((A' θ).coeff p) θ

private lemma polyHasDerivAt_mul {A A' B B' : ℝ → ℝ[X]} {θ : ℝ}
    (hA : PolyHasDerivAt A A' θ) (hB : PolyHasDerivAt B B' θ) :
    PolyHasDerivAt (fun t ↦ A t * B t) (fun t ↦ A' t * B t + A t * B' t) θ := fun p ↦ by
  convert HasDerivAt.sum (u := Finset.antidiagonal p) (fun q _ ↦ (hA q.1).mul (hB q.2)) using 1
  · ext t; simp [coeff_mul]
  · simp [coeff_mul, Finset.sum_add_distrib]

private lemma polyHasDerivAt_u (θ : ℝ) :
    PolyHasDerivAt zernikeTrigU (fun t ↦ -zernikeTrigV t) θ := fun p ↦ by
  rcases p with _ | _ | p <;> [convert (Real.hasDerivAt_sin θ).neg using 1;
    convert Real.hasDerivAt_cos θ using 1; convert hasDerivAt_const θ (0 : ℝ) using 1] <;>
    [ext t; skip; ext t; skip; ext t; skip] <;> simp [zernikeTrigU, zernikeTrigV]

private lemma polyHasDerivAt_v (θ : ℝ) :
    PolyHasDerivAt zernikeTrigV zernikeTrigU θ := fun p ↦ by
  rcases p with _ | _ | p <;> [convert Real.hasDerivAt_cos θ using 1;
    convert Real.hasDerivAt_sin θ using 1; convert hasDerivAt_const θ (0 : ℝ) using 1] <;>
    [ext t; skip; ext t; skip; ext t; skip] <;> simp [zernikeTrigU, zernikeTrigV]

private lemma polyHasDerivAt_pow_of_diffOp {A A' : ℝ → ℝ[X]}
    (hA : ∀ θ, PolyHasDerivAt A A' θ) (hdiff : ∀ θ, zernikeDiffOp 1 (A θ) = A' θ)
    (j : ℕ) (θ : ℝ) :
    PolyHasDerivAt (fun t ↦ A t ^ j) (fun t ↦ zernikeDiffOp j (A t ^ j)) θ := by
  induction j with
  | zero =>
    intro p; simp only [pow_zero, zernikeDiffOp, Nat.cast_zero, map_zero, zero_mul,
      derivative_one, mul_zero, sub_self, coeff_one, coeff_zero]; exact hasDerivAt_const θ _
  | succ j ih =>
    refine fun p ↦ ((polyHasDerivAt_mul ih (hA θ)) p).congr_deriv ?_
    dsimp only; rw [pow_succ, zernikeDiffOp_add_index j 1, hdiff θ]

private lemma polyHasDerivAt_p (k m : ℕ) (θ : ℝ) :
    PolyHasDerivAt (zernikeTrigP k m)
      (fun t ↦ zernikeDiffOp (2 * k + m) (zernikeTrigP k m t)) θ := fun p ↦ by
  refine ((polyHasDerivAt_mul
    (polyHasDerivAt_pow_of_diffOp polyHasDerivAt_u zernikeDiffOp_one_u k θ)
    (polyHasDerivAt_pow_of_diffOp polyHasDerivAt_v zernikeDiffOp_one_v (k + m) θ))
      p).congr_deriv ?_
  dsimp only [zernikeTrigP]
  rw [← zernikeDiffOp_add_index k (k + m), show k + (k + m) = 2 * k + m by omega]

private lemma degree_zernikeTrigP_le (k m : ℕ) (θ : ℝ) :
    (zernikeTrigP k m θ).degree ≤ ((2 * k + m : ℕ) : WithBot ℕ) := by
  have hdeg1 : ∀ a b : ℝ, (C a * X + C b).degree ≤ 1 := fun a b ↦ (degree_add_le _ _).trans
    (max_le ((degree_mul_le _ _).trans (add_le_add degree_C_le degree_X_le))
      (degree_C_le.trans zero_le_one))
  have hu : (zernikeTrigU θ).degree ≤ 1 := by
    simpa [zernikeTrigU, sub_eq_add_neg] using hdeg1 (Real.cos θ) (-Real.sin θ)
  have hv : (zernikeTrigV θ).degree ≤ 1 := hdeg1 (Real.sin θ) (Real.cos θ)
  have huk : (zernikeTrigU θ ^ k).degree ≤ (k : WithBot ℕ) := by
    simpa using (degree_pow_le _ k).trans (nsmul_le_nsmul_right hu k)
  have hvk : (zernikeTrigV θ ^ (k + m)).degree ≤ ((k + m : ℕ) : WithBot ℕ) := by
    simpa using (degree_pow_le _ (k + m)).trans (nsmul_le_nsmul_right hv (k + m))
  refine (degree_mul_le _ _).trans ((add_le_add huk hvk).trans ?_); norm_cast; omega

private lemma coeff_zernikeDiffOp (N : ℕ) (A : ℝ[X]) (p : ℕ) :
    (zernikeDiffOp N A).coeff p =
      (if p = 0 then 0 else ((N + 1 - p : ℤ) : ℝ) * A.coeff (p - 1)) -
        ((p + 1 : ℕ) : ℝ) * A.coeff (p + 1) := by
  rw [zernikeDiffOp, coeff_sub, add_mul, one_mul, coeff_add, coeff_derivative]
  have hCX : ∀ q, (C (N : ℝ) * X * A).coeff (q + 1) = (N : ℝ) * A.coeff q := fun q ↦ by
    rw [show C (N : ℝ) * X * A = C (N : ℝ) * A * X ^ 1 by ring, coeff_mul_X_pow, coeff_C_mul]
  rcases p with _ | _ | p
  · simp
  · have h2 : (X ^ 2 * derivative A).coeff 1 = 0 := by rw [mul_comm, coeff_mul_X_pow']; simp
    rw [hCX 0, h2]; simp; ring
  · have h2 : (X ^ 2 * derivative A).coeff (p + 2) = ((p + 1 : ℕ) : ℝ) * A.coeff (p + 1) := by
      rw [mul_comm, coeff_mul_X_pow, coeff_derivative]; push_cast; ring
    rw [hCX (p + 1), h2]; simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
      Nat.add_sub_cancel]; push_cast; ring

private def zernikeTrigEnergy (k m : ℕ) (θ : ℝ) : ℝ :=
  ∑ p ∈ range (2 * k + m + 1),
    ((p.factorial * (2 * k + m - p).factorial : ℕ) : ℝ) * ((zernikeTrigP k m θ).coeff p) ^ 2

private lemma hasDerivAt_zernikeTrigEnergy (k m : ℕ) (θ : ℝ) :
    HasDerivAt (zernikeTrigEnergy k m) 0 θ := by
  set N := 2 * k + m; set P := zernikeTrigP k m θ
  have hsum : HasDerivAt (zernikeTrigEnergy k m) (∑ p ∈ range (N + 1),
      ((p.factorial * (N - p).factorial : ℕ) : ℝ) *
        (2 * P.coeff p * (zernikeDiffOp N P).coeff p)) θ := by
    convert HasDerivAt.sum (u := range (N + 1)) fun p _ ↦ HasDerivAt.const_mul
      ((p.factorial * (N - p).factorial : ℕ) : ℝ) ((polyHasDerivAt_p k m θ p).pow 2) using 1
    · ext t; simp [zernikeTrigEnergy, N]
    · refine Finset.sum_congr rfl fun p _ ↦ ?_; dsimp only; ring
  let T : ℕ → ℝ := fun p ↦ if p = 0 then 0 else
    2 * ((p.factorial * (N + 1 - p).factorial : ℕ) : ℝ) * P.coeff (p - 1) * P.coeff p
  have hterm : ∀ p ∈ range (N + 1), ((p.factorial * (N - p).factorial : ℕ) : ℝ) *
      (2 * P.coeff p * (zernikeDiffOp N P).coeff p) = T p - T (p + 1) := fun p hp ↦ by
    have hpN : p ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)
    rw [coeff_zernikeDiffOp N P p]
    have hfac_p : ((p + 1).factorial : ℝ) = ((p + 1 : ℕ) : ℝ) * (p.factorial : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    rcases p with _ | p
    · simp [T]; ring
    · have hN_sub : N - p = (N - (p + 1)) + 1 := by omega
      have hfac_N : ((N - p).factorial : ℝ) =
          ((N - p : ℕ) : ℝ) * ((N - (p + 1)).factorial : ℝ) := by
        rw [hN_sub, Nat.factorial_succ, ← hN_sub]; push_cast; ring
      have hcast_N : ((N + 1 - (p + 1 : ℕ) : ℤ) : ℝ) = ((N - p : ℕ) : ℝ) := by
        rw [show (N : ℤ) + 1 - ((p + 1 : ℕ) : ℤ) = ((N - p : ℕ) : ℤ) by omega]
        rw [Int.cast_natCast]
      simp only [T, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel,
        show N + 1 - (p + 1) = N - p by omega, show N + 1 - (p + 2) = N - (p + 1) by omega]
      rw [hcast_N]; push_cast [hfac_p, hfac_N]; ring
  have hPN1 : P.coeff (N + 1) = 0 :=
    coeff_eq_zero_of_degree_lt ((degree_zernikeTrigP_le k m θ).trans_lt (by norm_cast; omega))
  rw [Finset.sum_congr rfl hterm, Finset.sum_range_sub' T (N + 1)] at hsum
  simpa [T, hPN1] using hsum

private lemma zernikeTrigEnergy_eq (k m : ℕ) (θ : ℝ) :
    zernikeTrigEnergy k m θ = ((k.factorial * (k + m).factorial : ℕ) : ℝ) := by
  rw [is_const_of_deriv_eq_zero (fun t ↦ (hasDerivAt_zernikeTrigEnergy k m t).differentiableAt)
    (fun t ↦ (hasDerivAt_zernikeTrigEnergy k m t).deriv) θ 0]
  simp only [zernikeTrigEnergy, show zernikeTrigP k m 0 = X ^ k by
    simp [zernikeTrigP, zernikeTrigU, zernikeTrigV], coeff_X_pow]
  rw [Finset.sum_eq_single k (fun p _ hpk ↦ by simp [hpk])
    (fun hk ↦ absurd (Finset.mem_range.mpr (by omega)) hk)]
  simp [show 2 * k + m - k = k + m by omega]

private lemma coeff_zernikeTrigP_eq_eval_cos (k m : ℕ) (θ : ℝ) :
    (zernikeTrigP k m θ).coeff k = (zernikeRadial (2 * k + m) m).eval (Real.cos θ) := by
  have hu : zernikeTrigU θ ^ k = ∑ a ∈ range (k + 1),
      C ((k.choose a : ℝ) * Real.cos θ ^ a * (-Real.sin θ) ^ (k - a)) * X ^ a := by
    rw [zernikeTrigU, sub_eq_add_neg, ← map_neg, add_pow]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [mul_pow, ← map_pow, ← map_pow, ← C_eq_natCast]; simp only [map_mul]; ring
  have hv : zernikeTrigV θ ^ (k + m) = ∑ b ∈ range (k + m + 1),
      C (((k + m).choose b : ℝ) * Real.sin θ ^ b * Real.cos θ ^ (k + m - b)) * X ^ b := by
    rw [zernikeTrigV, add_pow]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [mul_pow, ← map_pow, ← map_pow, ← C_eq_natCast]; simp only [map_mul]; ring
  rw [zernikeTrigP, hu, hv, Finset.sum_mul_sum, finsetSum_coeff]; simp_rw [finsetSum_coeff]
  have hinner : ∀ a ∈ range (k + 1), (∑ b ∈ range (k + m + 1),
      (C ((k.choose a : ℝ) * Real.cos θ ^ a * (-Real.sin θ) ^ (k - a)) * X ^ a *
        (C (((k + m).choose b : ℝ) * Real.sin θ ^ b * Real.cos θ ^ (k + m - b)) *
          X ^ b)).coeff k) = (k.choose a : ℝ) * ((k + m).choose (k - a) : ℝ) *
      Real.cos θ ^ m * (Real.cos θ ^ 2) ^ a * (Real.cos θ ^ 2 - 1) ^ (k - a) := fun a ha ↦ by
    have hak : a ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
    have hmul : ∀ b,
        (C ((k.choose a : ℝ) * Real.cos θ ^ a * (-Real.sin θ) ^ (k - a)) * X ^ a *
          (C (((k + m).choose b : ℝ) * Real.sin θ ^ b *
            Real.cos θ ^ (k + m - b)) * X ^ b)).coeff k =
          if k = a + b then (k.choose a : ℝ) * Real.cos θ ^ a * (-Real.sin θ) ^ (k - a) *
            (((k + m).choose b : ℝ) * Real.sin θ ^ b *
              Real.cos θ ^ (k + m - b)) else 0 := fun b ↦ by
      have hterm : C ((k.choose a : ℝ) * Real.cos θ ^ a * (-Real.sin θ) ^ (k - a)) * X ^ a *
            (C (((k + m).choose b : ℝ) * Real.sin θ ^ b * Real.cos θ ^ (k + m - b)) * X ^ b) =
          C ((k.choose a : ℝ) * Real.cos θ ^ a * (-Real.sin θ) ^ (k - a) *
            (((k + m).choose b : ℝ) * Real.sin θ ^ b * Real.cos θ ^ (k + m - b))) *
            X ^ (a + b) := by
        rw [mul_mul_mul_comm, ← C_mul, ← pow_add]
      rw [hterm, coeff_C_mul_X_pow]
    simp_rw [hmul]
    rw [Finset.sum_eq_single (k - a) (fun b _ hba ↦ ite_eq_right_iff.mpr fun h ↦
        False.elim (hba (by omega))) (fun hm ↦ absurd (Finset.mem_range.mpr (by omega)) hm),
      ite_eq_left_iff.mpr fun h ↦ absurd (by omega : k = a + (k - a)) h]
    have hsin : (-Real.sin θ) ^ (k - a) * Real.sin θ ^ (k - a) =
        (Real.cos θ ^ 2 - 1) ^ (k - a) := by
      rw [← mul_pow, show -Real.sin θ * Real.sin θ = Real.cos θ ^ 2 - 1 by
        linear_combination -Real.cos_sq_add_sin_sq θ]
    have hcos : Real.cos θ ^ a * Real.cos θ ^ (k + m - (k - a)) =
        Real.cos θ ^ m * (Real.cos θ ^ 2) ^ a := by
      rw [← pow_add, ← pow_mul, ← pow_add, show a + (k + m - (k - a)) = m + 2 * a by omega]
    rw [show (k.choose a : ℝ) * Real.cos θ ^ a * (-Real.sin θ) ^ (k - a) *
          (((k + m).choose (k - a) : ℝ) * Real.sin θ ^ (k - a) *
            Real.cos θ ^ (k + m - (k - a))) =
        (k.choose a : ℝ) * ((k + m).choose (k - a) : ℝ) *
          (Real.cos θ ^ a * Real.cos θ ^ (k + m - (k - a))) *
          ((-Real.sin θ) ^ (k - a) * Real.sin θ ^ (k - a)) by ring, hcos, hsin]; ring
  rw [Finset.sum_congr rfl hinner,
    zernikeRadial_eq_jacobiPoly (n := 2 * k + m) (m := m) (by omega) (by omega),
    show (2 * k + m - m) / 2 = k by omega, jacobiPoly_def]
  simp only [eval_mul, eval_pow, eval_X, eval_comp, eval_sub, eval_ofNat, eval_one,
    eval_finsetSum, eval_C, eval_add, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [show (0 : ℝ) + (k : ℝ) = ((k : ℕ) : ℝ) by ring, Ring.choose_natCast (R := ℝ),
    show (m : ℝ) + (k : ℝ) = ((k + m : ℕ) : ℝ) by push_cast; ring,
    Ring.choose_natCast (R := ℝ),
    show (2 : ℝ)⁻¹ * (2 * Real.cos θ ^ 2 - 1 - 1) = Real.cos θ ^ 2 - 1 by ring,
    show (2 : ℝ)⁻¹ * (2 * Real.cos θ ^ 2 - 1 + 1) = Real.cos θ ^ 2 by ring]; ring

/-- **Uniform radial sup-norm bound**: for all `n, m : ℕ` and `r ∈ [0, 1]`,
`|R_n^m(r)| ≤ 1`. -/
theorem abs_zernikeRadial_le_one (n m : ℕ) {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    |(zernikeRadial n m).eval r| ≤ 1 := by
  by_cases h : m ≤ n ∧ (n - m) % 2 = 0
  · obtain ⟨k, rfl⟩ : ∃ k, n = 2 * k + m := ⟨(n - m) / 2, by omega⟩
    set θ := Real.arccos r
    have hcos : Real.cos θ = r := Real.cos_arccos (by linarith [hr.1]) hr.2
    rw [← hcos, ← coeff_zernikeTrigP_eq_eval_cos k m θ]
    have hle : ((k.factorial * (2 * k + m - k).factorial : ℕ) : ℝ) *
        ((zernikeTrigP k m θ).coeff k) ^ 2 ≤ zernikeTrigEnergy k m θ :=
      Finset.single_le_sum (f := fun p ↦ ((p.factorial * (2 * k + m - p).factorial : ℕ) : ℝ) *
          ((zernikeTrigP k m θ).coeff p) ^ 2)
        (fun p _ ↦ by positivity) (Finset.mem_range.mpr (by omega))
    rw [zernikeTrigEnergy_eq, show 2 * k + m - k = k + m by omega] at hle
    rw [← sq_le_one_iff_abs_le_one]; exact (mul_le_iff_le_one_right (by positivity)).mp hle
  · simp [zernikeRadial_of_not h]

/-- **Uniform Cartesian unit-disk sup-norm bound**: for all `n : ℕ`, `m : ℤ`, and `x` in the
closed unit disk `Metric.closedBall 0 1`, `|Z_n^m(x)| ≤ zernikeNormConst n m`. -/
theorem abs_zernikeDisk_le (n : ℕ) (m : ℤ) {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    |zernikeDisk n m x| ≤ zernikeNormConst n m := by
  have hnc0 : 0 ≤ zernikeNormConst n m := (zernikeNormConst_pos n m).le
  by_cases h : m.natAbs ≤ n ∧ (n - m.natAbs) % 2 = 0
  · rw [zernikeDisk_def, zernikePolar_eq h.1 h.2, abs_mul, abs_mul,
      abs_of_pos (zernikeNormConst_pos n m)]
    have hrad : |(zernikeRadial n m.natAbs).eval ‖x‖| ≤ 1 :=
      abs_zernikeRadial_le_one n m.natAbs ⟨norm_nonneg x, mem_closedBall_zero_iff.mp hx⟩
    have hang : |zernikeAngular m (Complex.arg ⟨x 0, x 1⟩)| ≤ 1 := by
      rw [zernikeAngular_def]
      split_ifs <;> [exact Real.abs_cos_le_one _; exact Real.abs_sin_le_one _]
    calc zernikeNormConst n m * |(zernikeRadial n m.natAbs).eval ‖x‖| *
          |zernikeAngular m (Complex.arg ⟨x 0, x 1⟩)|
        ≤ zernikeNormConst n m * 1 * |zernikeAngular m (Complex.arg ⟨x 0, x 1⟩)| := by gcongr
      _ ≤ zernikeNormConst n m * 1 * 1 := by gcongr
      _ = zernikeNormConst n m := by ring
  · rw [zernikeDisk_of_not h, abs_zero]; exact hnc0

/-- **Uniform axisymmetric sup-norm bound**: for all `n : ℕ` and `x ∈ Metric.closedBall 0 1`,
`|Z_n^0(x)| ≤ √(n + 1)`. -/
theorem abs_zernikeDisk_zero_le (n : ℕ) {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    |zernikeDisk n 0 x| ≤ Real.sqrt (n + 1) := by
  simpa only [zernikeNormConst_zero] using abs_zernikeDisk_le n 0 hx

end SupNormBounds

/-! ### 2. Complex Zernike Modes and Unit-Disk `L²` Orthonormality -/

section ComplexModes

/-- Complex Zernike mode $V_n^m(x)$ on `EuclideanSpace ℝ (Fin 2)`, factored onto
`Complex.orthonormalZernike 0` so that it equals
$\sqrt{n + 1}\, R_n^m(\|x\|)\, \exp(\mathrm{i} m \arg(x_0 + \mathrm{i} x_1))$ when
$m \le n$ and $2 \mid (n - m)$, and $0$ otherwise. -/
noncomputable def zernikeComplex (n m : ℕ) (x : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  if m ≤ n ∧ (n - m) % 2 = 0 then
    (Real.sqrt Real.pi : ℂ) *
      Complex.orthonormalZernike 0 ((n - m) / 2, (n + m) / 2)
        (Complex.euclideanSpaceEquiv.symm x)
  else 0

/-- Definitional formula for `Polynomial.zernikeComplex`. -/
theorem zernikeComplex_def (n m : ℕ) (x : EuclideanSpace ℝ (Fin 2)) :
    zernikeComplex n m x =
      if m ≤ n ∧ (n - m) % 2 = 0 then
        Real.sqrt (n + 1) * (zernikeRadial n m).eval ‖x‖ *
          Complex.exp (m * Complex.arg ⟨x 0, x 1⟩ * Complex.I)
      else 0 := by
  dsimp only [zernikeComplex]
  split_ifs with h
  · set a := (n - m) / 2
    set b := (n + m) / 2
    have hab : a ≤ b := by omega
    have hadd : a + b = n := by omega
    have hsub : b - a = m := by omega
    have hz := Complex.orthonormalZernike_zero_eq_radialZernikePoly hab
      (Complex.euclideanSpaceEquiv.symm x)
    have hnorm : ‖Complex.euclideanSpaceEquiv.symm x‖ = ‖x‖ :=
      Complex.euclideanSpaceEquiv.symm.norm_map x
    have hrad : Real.radialZernikePoly (a + b) (b - a) ‖x‖ =
        (zernikeRadial n m).eval ‖x‖ := by
      rw [Real.radialZernikePoly_eq_jacobiPoly hab, hsub, zernikeRadial_eq_jacobiPoly h.1 h.2]
      simp only [eval_mul, eval_pow, eval_X, eval_comp, eval_sub, eval_ofNat, eval_one]
      rw [show (1 - 2 * ‖x‖ ^ 2 : ℝ) = -(2 * ‖x‖ ^ 2 - 1) by ring,
        jacobiPoly_eval_neg ℝ (m : ℝ) 0 a (2 * ‖x‖ ^ 2 - 1)]
      have hsign : (-1 : ℝ) ^ a * (-1 : ℝ) ^ a = 1 := by
        rw [← sq, ← pow_mul, mul_comm a 2, pow_mul, neg_one_sq, one_pow]
      linear_combination
        (‖x‖ ^ m * (jacobiPoly ℝ 0 (m : ℝ) a).eval (2 * ‖x‖ ^ 2 - 1)) * hsign
    have hsqrt : Real.sqrt Real.pi * Real.sqrt (((a : ℝ) + (b : ℝ) + 1) / Real.pi) =
        Real.sqrt ((n : ℝ) + 1) := by
      have hab_r : (a : ℝ) + (b : ℝ) = (n : ℝ) := by exact_mod_cast hadd
      rw [hab_r, ← Real.sqrt_mul Real.pi_pos.le, mul_div_cancel₀ _ Real.pi_ne_zero]
    have hexp : (((b : ℤ) - (a : ℤ) : ℤ) : ℂ) = (m : ℂ) := by
      exact_mod_cast (by omega : (b : ℤ) - a = m)
    rw [hz, hnorm, hrad, Complex.euclideanSpaceEquiv_symm_apply, hexp, ← mul_assoc, ← mul_assoc,
      ← Complex.ofReal_mul, hsqrt]
    ring
  · rfl

/-- Vanishing of `zernikeComplex n m` when `¬(m ≤ n ∧ (n - m) % 2 = 0)`. -/
@[simp, grind =] theorem zernikeComplex_of_not {n m : ℕ}
    (h : ¬(m ≤ n ∧ (n - m) % 2 = 0)) (x : EuclideanSpace ℝ (Fin 2)) :
    zernikeComplex n m x = 0 := by
  rw [zernikeComplex_def, ite_eq_right_iff.mpr fun hc ↦ absurd hc h]

/-- Expanded formula for `zernikeComplex n m` at valid Zernike indices `m ≤ n`,
`(n - m) % 2 = 0`. -/
theorem zernikeComplex_eq {n m : ℕ} (hm : m ≤ n) (heven : (n - m) % 2 = 0)
    (x : EuclideanSpace ℝ (Fin 2)) :
    zernikeComplex n m x =
      Real.sqrt (n + 1) * (zernikeRadial n m).eval ‖x‖ *
        Complex.exp (m * Complex.arg ⟨x 0, x 1⟩ * Complex.I) := by
  rw [zernikeComplex_def, ite_eq_left_iff.mpr fun h ↦ absurd ⟨hm, heven⟩ h]

private lemma norm_finTwo_eq_complex (x : EuclideanSpace ℝ (Fin 2)) :
    ‖x‖ = ‖(⟨x 0, x 1⟩ : ℂ)‖ := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, Complex.norm_def, Complex.normSq_apply]
  simp only [Real.norm_eq_abs, sq_abs, ← sq]

/-- Global Cartesian polynomial representation of `zernikeComplex n m` on
`EuclideanSpace ℝ (Fin 2)` for valid indices `m ≤ n` and `(n - m) % 2 = 0`. -/
theorem zernikeComplex_eq_poly {n m : ℕ} (hm : m ≤ n) (heven : (n - m) % 2 = 0)
    (x : EuclideanSpace ℝ (Fin 2)) :
    zernikeComplex n m x =
      Real.sqrt (n + 1) *
        (jacobiPoly ℝ 0 m ((n - m) / 2)).eval (2 * (x 0 ^ 2 + x 1 ^ 2) - 1) *
        (⟨x 0, x 1⟩ : ℂ) ^ m := by
  rw [zernikeComplex_eq hm heven, zernikeRadial_eq_jacobiPoly hm heven]
  simp only [eval_mul, eval_pow, eval_X, eval_comp, eval_sub, eval_ofNat, eval_one,
    show ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 by rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]]
  push_cast
  have hpow : ((‖x‖ : ℂ) ^ m) *
      Complex.exp ((m : ℂ) * (Complex.arg ⟨x 0, x 1⟩ : ℂ) * Complex.I) =
      (⟨x 0, x 1⟩ : ℂ) ^ m := by
    rw [norm_finTwo_eq_complex, show (m : ℂ) * (Complex.arg ⟨x 0, x 1⟩ : ℂ) * Complex.I =
        (m : ℕ) * (Complex.arg ⟨x 0, x 1⟩ * Complex.I) by ring,
      Complex.exp_natCast_mul, ← mul_pow, Complex.norm_mul_exp_arg_mul_I]
  linear_combination (Real.sqrt ((n : ℝ) + 1) : ℂ) *
    (((jacobiPoly ℝ 0 (m : ℝ) ((n - m) / 2)).eval (2 * (x 0 ^ 2 + x 1 ^ 2) - 1) : ℝ) : ℂ) *
    hpow

/-- Global continuity of `zernikeComplex n m` on `EuclideanSpace ℝ (Fin 2)`. -/
@[fun_prop] theorem continuous_zernikeComplex (n m : ℕ) :
    Continuous (zernikeComplex n m) := by
  by_cases h : m ≤ n ∧ (n - m) % 2 = 0
  · have heq : zernikeComplex n m = fun x ↦ (Real.sqrt ((n : ℝ) + 1) : ℂ) *
        (((jacobiPoly ℝ 0 (m : ℝ) ((n - m) / 2)).eval
          (2 * (x 0 ^ 2 + x 1 ^ 2) - 1) : ℝ) : ℂ) * (⟨x 0, x 1⟩ : ℂ) ^ m := by
      ext x; exact zernikeComplex_eq_poly h.1 h.2 x
    rw [heq]
    have hx0 := PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0
    have hx1 := PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1
    have hz : Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦ (⟨x 0, x 1⟩ : ℂ) := by
      rw [show (fun x : EuclideanSpace ℝ (Fin 2) ↦ (⟨x 0, x 1⟩ : ℂ)) =
          fun x ↦ (x 0 : ℂ) + (x 1 : ℂ) * Complex.I by ext x; apply Complex.ext <;> simp]
      exact (Complex.continuous_ofReal.comp hx0).add
        ((Complex.continuous_ofReal.comp hx1).mul continuous_const)
    exact (continuous_const.mul (Complex.continuous_ofReal.comp
      ((jacobiPoly ℝ 0 (m : ℝ) ((n - m) / 2)).continuous.comp
        ((continuous_const.mul ((hx0.pow 2).add (hx1.pow 2))).sub continuous_const)))).mul
      (hz.pow m)
  · rw [show zernikeComplex n m = fun _ ↦ 0 by ext x; exact zernikeComplex_of_not h x]
    exact continuous_const

/-- Uniform sup-norm bound for `zernikeComplex n m` on `Metric.closedBall 0 1`. -/
theorem norm_zernikeComplex_le (n m : ℕ) {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    ‖zernikeComplex n m x‖ ≤ Real.sqrt (n + 1) := by
  by_cases h : m ≤ n ∧ (n - m) % 2 = 0
  · rw [zernikeComplex_eq h.1 h.2, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_eq_abs,
      show (m : ℂ) * (Complex.arg ⟨x 0, x 1⟩ : ℂ) * Complex.I =
        (((m : ℝ) * Complex.arg ⟨x 0, x 1⟩ : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, mul_one]
    exact mul_le_of_le_one_right (Real.sqrt_nonneg _)
      (abs_zernikeRadial_le_one n m ⟨norm_nonneg x, mem_closedBall_zero_iff.mp hx⟩)
  · rw [zernikeComplex_of_not h, norm_zero]; exact Real.sqrt_nonneg _

private lemma zernikeComplex_zero_eq_disk (n : ℕ) (x : EuclideanSpace ℝ (Fin 2)) :
    zernikeComplex n 0 x = (zernikeDisk n 0 x : ℂ) := by
  by_cases h : n % 2 = 0
  · rw [zernikeComplex_eq (Nat.zero_le n) (by simpa using h), zernikeDisk_def,
      zernikePolar_eq (by simp) (by simpa using h), zernikeNormConst_zero, zernikeAngular_zero]
    simp
  · rw [zernikeComplex_of_not (by simpa using h),
      zernikeDisk_of_not (by simpa using h), Complex.ofReal_zero]

private lemma zernikeComplex_of_pos_eq_disk (n : ℕ) {m : ℕ} (hm : 0 < m)
    (x : EuclideanSpace ℝ (Fin 2)) :
    zernikeComplex n m x =
      ((1 / Real.sqrt 2 : ℝ) : ℂ) *
        ((zernikeDisk n (m : ℤ) x : ℂ) + (zernikeDisk n (-(m : ℤ)) x : ℂ) * Complex.I) := by
  by_cases h : m ≤ n ∧ (n - m) % 2 = 0
  · rw [zernikeComplex_eq h.1 h.2, zernikeDisk_def, zernikeDisk_def,
      zernikePolar_eq (by simpa using h.1) (by simpa using h.2),
      zernikePolar_eq (by simpa using h.1) (by simpa using h.2),
      zernikeNormConst_of_ne_zero n (Int.natCast_ne_zero.mpr hm.ne'),
      zernikeNormConst_of_ne_zero n (neg_ne_zero.mpr (Int.natCast_ne_zero.mpr hm.ne')),
      zernikeAngular_of_nonneg (Int.natCast_nonneg m),
      zernikeAngular_of_neg (neg_lt_zero.mpr (Int.natCast_pos.mpr hm))]
    simp only [Int.natAbs_natCast, Int.natAbs_neg]
    set θ := Complex.arg ⟨x 0, x 1⟩
    rw [show (m : ℂ) * (θ : ℂ) * Complex.I = (((m : ℝ) * θ : ℝ) : ℂ) * Complex.I by
        push_cast; ring, Complex.exp_ofReal_mul_I]
    have hsqrt : (1 / Real.sqrt 2 : ℝ) * Real.sqrt (2 * ((n : ℝ) + 1)) =
        Real.sqrt ((n : ℝ) + 1) := by rw [Real.sqrt_mul (by norm_num), one_div,
        inv_mul_cancel_left₀ (Real.sqrt_ne_zero'.mpr two_pos)]
    apply Complex.ext <;>
    · simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.add_re, Complex.add_im, Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero,
        zero_add, mul_one, add_zero]
      rw [← hsqrt]; ring
  · rw [zernikeComplex_of_not h, zernikeDisk_of_not (by simpa using h),
      zernikeDisk_of_not (by simpa using h)]; simp

private lemma integral_complex_ofReal {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (f : α → ℝ) :
    ∫ x, (f x : ℂ) ∂μ = ((∫ x, f x ∂μ : ℝ) : ℂ) := by
  simpa only [RCLike.ofReal_eq_complex_ofReal] using
    integral_ofReal (𝕜 := ℂ) (μ := μ) (f := f)

private lemma integral_zernikeComplex_mul_eq_zero_or_one (n n' m m' : ℕ) :
    (1 / (Real.pi : ℂ)) * ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
        zernikeComplex n m x * starRingEnd ℂ (zernikeComplex n' m' x) =
      if (m ≤ n ∧ (n - m) % 2 = 0) ∧ (n, m) = (n', m') then 1 else 0 := by
  by_cases h1 : m ≤ n ∧ (n - m) % 2 = 0
  · by_cases h2 : m' ≤ n' ∧ (n' - m') % 2 = 0
    · have hcongr : ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
          zernikeComplex n m x * starRingEnd ℂ (zernikeComplex n' m' x) =
          (Real.pi : ℂ) * ∫ z,
            Complex.orthonormalZernike 0 ((n - m) / 2, (n + m) / 2) z *
              starRingEnd ℂ
                (Complex.orthonormalZernike 0 ((n' - m') / 2, (n' + m') / 2) z)
            ∂Complex.zernikeDiskMeasure 0 := by
        rw [← Complex.measurePreserving_euclideanSpaceMeasurableEquiv_ball.integral_comp'
          (g := fun x ↦ zernikeComplex n m x * starRingEnd ℂ (zernikeComplex n' m' x)),
          ← Complex.zernikeDiskMeasure_zero, ← integral_const_mul]
        refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
        dsimp only [zernikeComplex]
        rw [ite_eq_left_iff.mpr fun hc ↦ absurd h1 hc,
          ite_eq_left_iff.mpr fun hc ↦ absurd h2 hc]
        have heq : Complex.euclideanSpaceEquiv.symm (Complex.euclideanSpaceMeasurableEquiv z) =
            z := by
          rw [Complex.euclideanSpaceMeasurableEquiv_apply, Complex.euclideanSpaceEquiv_symm_apply]
          rfl
        rw [heq]
        have hpi : (Real.sqrt Real.pi : ℂ) * starRingEnd ℂ (Real.sqrt Real.pi : ℂ) =
            (Real.pi : ℂ) := by
          rw [Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt Real.pi_pos.le]
        rw [map_mul, mul_mul_mul_comm, hpi]
      rw [hcongr, ← mul_assoc, one_div_mul_cancel (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero),
        one_mul, Complex.integral_orthonormalZernike_mul_conj (by norm_num : (-1 : ℝ) < 0)]
      have hidx : (((n - m) / 2, (n + m) / 2) = ((n' - m') / 2, (n' + m') / 2)) ↔
          (n, m) = (n', m') := by
        constructor <;> intro h <;> rcases Prod.mk.inj h with ⟨ha, hb⟩ <;> ext <;> omega
      simp [h1, hidx]
    · simp_rw [zernikeComplex_of_not h2]
      simp only [map_zero, mul_zero, integral_zero]
      rw [eq_comm, ite_eq_right_iff]
      rintro ⟨⟨h1a, h1b⟩, heq⟩
      rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
      exact absurd ⟨h1a, h1b⟩ h2
  · simp_rw [zernikeComplex_of_not h1]
    simp only [zero_mul, integral_zero, mul_zero]
    rw [eq_comm, ite_eq_right_iff]
    exact fun h ↦ absurd h.1 h1

/-- **Complex unit-disk `L²` orthogonality** for distinct `(n, m) ≠ (n', m')` (unconditional). -/
theorem integral_zernikeComplex_mul_eq_zero {n n' m m' : ℕ} (hne : (n, m) ≠ (n', m')) :
    (1 / (Real.pi : ℂ)) * ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
        zernikeComplex n m x * starRingEnd ℂ (zernikeComplex n' m' x) = 0 := by
  rw [integral_zernikeComplex_mul_eq_zero_or_one]
  exact ite_eq_right_iff.mpr fun h ↦ absurd h.2 hne

/-- **Complex unit-disk `L²` orthonormality** for valid Zernike indices `(n, m)` and `(n', m')`:
`(1 / π) ∫_{B(0, 1)} V_n^m(x) conj(V_{n'}^{m'}(x)) dx = δ_{(n, m), (n', m')}`. -/
theorem integral_zernikeComplex_mul {n n' m m' : ℕ}
    (hm : m ≤ n) (heven : (n - m) % 2 = 0)
    (hm' : m' ≤ n') (heven' : (n' - m') % 2 = 0) :
    (1 / (Real.pi : ℂ)) * ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
        zernikeComplex n m x * starRingEnd ℂ (zernikeComplex n' m' x) =
      if (n, m) = (n', m') then 1 else 0 := by
  have _ : m' ≤ n' ∧ (n' - m') % 2 = 0 := ⟨hm', heven'⟩
  rw [integral_zernikeComplex_mul_eq_zero_or_one]
  simp [hm, heven]

end ComplexModes

/-! ### 3. Exact Radial Zernike--Hankel Transform -/

section RadialHankel

private lemma real_hasSum_besselJ_natCast (ν : ℕ) (x : ℝ) :
    HasSum (fun j : ℕ ↦ (-1 : ℝ) ^ j * (x / 2) ^ (2 * j + ν) /
      ((j.factorial * (j + ν).factorial : ℕ) : ℝ)) (Real.besselJ ν x) := by
  have hc := Complex.hasSum_re (Complex.hasSum_besselJ_natCast ν (x : ℂ))
  rw [show (Complex.besselJ (ν : ℂ) (x : ℂ)).re = Real.besselJ (ν : ℝ) x by
    simp [Real.besselJ_eq_re]] at hc
  refine hc.congr_fun fun j ↦ ?_
  rw [show (-1 : ℂ) ^ j * ((x : ℂ) / 2) ^ (2 * j + ν) /
      ((j.factorial : ℂ) * ((j + ν).factorial : ℂ)) =
      ((((-1 : ℝ) ^ j * (x / 2) ^ (2 * j + ν) /
        ((j.factorial * (j + ν).factorial : ℕ) : ℝ) : ℝ) : ℂ)) by push_cast; rfl,
    Complex.ofReal_re]

private lemma integral_pow_mul_one_sub_pow (a l : ℕ) :
    ∫ u in (0 : ℝ)..1, u ^ a * (1 - u) ^ l =
      ((a.factorial * l.factorial : ℕ) : ℝ) / (((a + l + 1).factorial : ℕ) : ℝ) := by
  have h := TauCeti.integral_rpow_mul_one_sub_rpow (a := (a : ℝ) + 1) (b := (l : ℝ) + 1)
    (by positivity) (by positivity)
  rw [show (fun t : ℝ ↦ t ^ ((a : ℝ) + 1 - 1) * (1 - t) ^ ((l : ℝ) + 1 - 1)) =
      fun u : ℝ ↦ u ^ a * (1 - u) ^ l by
      ext u; rw [add_sub_cancel_right, add_sub_cancel_right, Real.rpow_natCast, Real.rpow_natCast]]
    at h
  rw [h, ProbabilityTheory.beta, Real.Gamma_nat_eq_factorial, Real.Gamma_nat_eq_factorial,
    show (a : ℝ) + 1 + ((l : ℝ) + 1) = (((a + l + 1 : ℕ) : ℝ) + 1) by push_cast; ring,
    Real.Gamma_nat_eq_factorial]; push_cast; rfl

private lemma sum_neg_one_pow_choose_mul_pow_eq_zero (k d : ℕ) (hdk : d < k) :
    ∑ l ∈ range (k + 1), (-1 : ℝ) ^ l * (k.choose l : ℝ) * (l : ℝ) ^ d = 0 := by
  induction k generalizing d with
  | zero => omega
  | succ k ih =>
    rw [Finset.sum_range_succ']
    have hsplit : ∑ l ∈ range (k + 1), (-1 : ℝ) ^ (l + 1) * ((k + 1).choose (l + 1) : ℝ) *
        ((l + 1 : ℕ) : ℝ) ^ d =
        -(∑ l ∈ range (k + 1), (-1 : ℝ) ^ l *
            (k.choose (l + 1) : ℝ) * ((l + 1 : ℕ) : ℝ) ^ d) -
          ∑ l ∈ range (k + 1), (-1 : ℝ) ^ l *
            (k.choose l : ℝ) * ((l + 1 : ℕ) : ℝ) ^ d := by
      rw [← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun l _ ↦ by
        rw [Nat.choose_succ_succ, Nat.cast_add, pow_succ]; ring
    have hshift : (-1 : ℝ) ^ 0 * ((k + 1).choose 0 : ℝ) * ((0 : ℕ) : ℝ) ^ d -
        ∑ l ∈ range (k + 1), (-1 : ℝ) ^ l *
          (k.choose (l + 1) : ℝ) * ((l + 1 : ℕ) : ℝ) ^ d =
        ∑ l ∈ range (k + 1), (-1 : ℝ) ^ l * (k.choose l : ℝ) * (l : ℝ) ^ d := by
      rw [show ∑ l ∈ range (k + 1), (-1 : ℝ) ^ l * (k.choose (l + 1) : ℝ) *
          ((l + 1 : ℕ) : ℝ) ^ d =
          ∑ l ∈ range k, (-1 : ℝ) ^ l *
            (k.choose (l + 1) : ℝ) * ((l + 1 : ℕ) : ℝ) ^ d from by
          rw [Finset.sum_range_succ, Nat.choose_eq_zero_of_lt (Nat.lt_succ_self k)]; simp,
        sub_eq_add_neg, ← Finset.sum_neg_distrib]
      symm; rw [Finset.sum_range_succ']
      simp only [Nat.choose_zero_right, pow_zero, Nat.cast_zero, pow_succ]
      rw [add_comm]; congr 1; exact Finset.sum_congr rfl fun l _ ↦ by ring
    have hbin : ∑ l ∈ range (k + 1), (-1 : ℝ) ^ l *
          (k.choose l : ℝ) * ((l + 1 : ℕ) : ℝ) ^ d =
        (∑ l ∈ range (k + 1), (-1 : ℝ) ^ l * (k.choose l : ℝ) * (l : ℝ) ^ d) +
          ∑ i ∈ range d, (d.choose i : ℝ) *
            ∑ l ∈ range (k + 1), (-1 : ℝ) ^ l * (k.choose l : ℝ) * (l : ℝ) ^ i := by
      simp_rw [show ∀ l : ℕ, ((l + 1 : ℕ) : ℝ) ^ d =
          (l : ℝ) ^ d + ∑ i ∈ range d, (d.choose i : ℝ) * (l : ℝ) ^ i from fun l ↦ by
          rw [Nat.cast_add, Nat.cast_one, add_pow, Finset.sum_range_succ]
          simp only [one_pow, mul_one, Nat.choose_self, Nat.cast_one]
          rw [add_comm]; congr 1; exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _,
        mul_add, Finset.sum_add_distrib]
      congr 1; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
    have hrem : ∑ i ∈ range d, (d.choose i : ℝ) *
        ∑ l ∈ range (k + 1), (-1 : ℝ) ^ l * (k.choose l : ℝ) * (l : ℝ) ^ i = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by
        rw [ih i (by have := Finset.mem_range.mp hi; omega), mul_zero]
    rw [hsplit]; linear_combination hshift - hbin - hrem

private lemma sum_neg_one_pow_choose_mul_eval_eq_zero (k : ℕ) (R : ℝ[X])
    (hR : R.degree < (k : WithBot ℕ)) :
    ∑ l ∈ range (k + 1), (-1 : ℝ) ^ l * (k.choose l : ℝ) * R.eval (l : ℝ) = 0 := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have hR0 : R = 0 := by
      by_contra hne
      exact absurd (degree_eq_natDegree hne ▸ hR) (not_lt_of_ge (Nat.cast_le.mpr (Nat.zero_le _)))
    subst hR0; exact Finset.sum_eq_zero fun _ _ ↦ by rw [eval_zero, mul_zero]
  · have hnd : R.natDegree < k := by
      by_cases hR0 : R = 0
      · subst hR0; exact hk
      · rw [degree_eq_natDegree hR0] at hR; exact Nat.cast_lt.mp hR
    simp_rw [eval_eq_sum_range' hnd]
    refine (Finset.sum_congr rfl fun l _ ↦ Finset.mul_sum _ _ _).trans
      (Finset.sum_comm.trans (Finset.sum_eq_zero fun d hd ↦ ?_))
    rw [show ∑ l ∈ range (k + 1), (-1 : ℝ) ^ l *
          (k.choose l : ℝ) * (R.coeff d * (l : ℝ) ^ d) =
        R.coeff d * ∑ l ∈ range (k + 1), (-1 : ℝ) ^ l *
          (k.choose l : ℝ) * (l : ℝ) ^ d from by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ ↦ by ring,
      sum_neg_one_pow_choose_mul_pow_eq_zero k d (Finset.mem_range.mp hd), mul_zero]

private lemma prod_range_add_eq_factorial_div (A l : ℕ) :
    ∏ r ∈ range l, ((A + r + 1 : ℕ) : ℝ) =
      ((A + l).factorial : ℝ) / (A.factorial : ℝ) := by
  induction l with
  | zero => simp [Nat.cast_ne_zero.mpr A.factorial_ne_zero]
  | succ l ih =>
    rw [Finset.prod_range_succ, ih, show A + (l + 1) = (A + l) + 1 by omega, Nat.factorial_succ]
    push_cast; field_simp [Nat.cast_ne_zero.mpr A.factorial_ne_zero]

private lemma prod_Ico_add_eq_factorial_div (A a b : ℕ) (hab : a ≤ b) :
    ∏ r ∈ Finset.Ico a b, ((A + r + 1 : ℕ) : ℝ) =
      ((A + b).factorial : ℝ) / ((A + a).factorial : ℝ) := by
  have hmul := Finset.prod_range_mul_prod_Ico (fun r ↦ ((A + r + 1 : ℕ) : ℝ)) hab
  rw [prod_range_add_eq_factorial_div A a, prod_range_add_eq_factorial_div A b] at hmul
  have hAa : ((A + a).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (A + a).factorial_ne_zero
  field_simp [Nat.cast_ne_zero.mpr A.factorial_ne_zero, hAa] at hmul
  rw [eq_div_iff hAa, mul_comm]; exact hmul

private lemma prod_range_sub_eq_factorial_div (j k : ℕ) (hkj : k ≤ j) :
    ∏ i ∈ range k, ((j : ℝ) - (i : ℝ)) =
      (j.factorial : ℝ) / ((j - k).factorial : ℝ) := by
  induction k with
  | zero => simp [Nat.cast_ne_zero.mpr j.factorial_ne_zero]
  | succ k ih =>
    rw [Finset.prod_range_succ, ih (by omega), show j - k = (j - (k + 1)) + 1 by omega,
      Nat.factorial_succ, show (j : ℝ) - (k : ℝ) = ((j - (k + 1) + 1 : ℕ) : ℝ) by
        rw [show j - (k + 1) + 1 = j - k by omega, Nat.cast_sub (by omega)]]
    push_cast; field_simp [Nat.cast_ne_zero.mpr j.factorial_ne_zero,
      Nat.cast_ne_zero.mpr (j - (k + 1)).factorial_ne_zero]

private lemma integral_jacobiPoly_sub_one_mul_pow (k m j : ℕ) :
    ∫ u in (0 : ℝ)..1, (jacobiPoly ℝ 0 (m : ℝ) k).eval (2 * u - 1) * u ^ (m + j) =
      ∑ l ∈ range (k + 1), (-1 : ℝ) ^ l * (k.choose l : ℝ) * ((k + m + l).choose l : ℝ) *
        (((m + j).factorial * l.factorial : ℕ) : ℝ) /
          (((m + j + l + 1).factorial : ℕ) : ℝ) := by
  simp_rw [show ∀ u : ℝ, (jacobiPoly ℝ 0 (m : ℝ) k).eval (2 * u - 1) * u ^ (m + j) =
      ∑ l ∈ range (k + 1),
        ((-1 : ℝ) ^ l * (k.choose l : ℝ) * ((k + m + l).choose l : ℝ)) *
        (u ^ (m + j) * (1 - u) ^ l) from fun u ↦ by
      rw [jacobiPoly_eq_sum_sub_one]
      simp only [eval_finsetSum, eval_mul, eval_C, eval_pow, eval_sub, eval_X, eval_one,
        Finset.sum_mul]
      refine Finset.sum_congr rfl fun l hl ↦ ?_
      rw [show (0 : ℝ) + (k : ℝ) = ((k : ℕ) : ℝ) by ring, Ring.choose_natCast (R := ℝ),
        Nat.choose_symm (Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)),
        show (k : ℝ) + 0 + (m : ℝ) + (l : ℝ) = ((k + m + l : ℕ) : ℝ) by push_cast; ring,
        Ring.choose_natCast (R := ℝ),
        show (2 : ℝ)⁻¹ * (2 * u - 1 - 1) = -(1 - u) by ring, neg_pow]; ring]
  rw [intervalIntegral.integral_finsetSum fun l _ ↦ ((by fun_prop : Continuous fun u : ℝ ↦
      ((-1 : ℝ) ^ l * (k.choose l : ℝ) * ((k + m + l).choose l : ℝ)) *
        (u ^ (m + j) * (1 - u) ^ l)).intervalIntegrable 0 1)]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [intervalIntegral.integral_const_mul, integral_pow_mul_one_sub_pow (m + j) l]; ring

private lemma integral_zernikeRadial_mul_pow (k m j : ℕ) :
    ∫ r in (0 : ℝ)..1, (zernikeRadial (2 * k + m) m).eval r * r ^ (2 * j + m + 1) =
      if j < k then 0
      else ((j.factorial * (m + j).factorial : ℕ) : ℝ) /
        (2 * (((j - k).factorial * (j + m + k + 1).factorial : ℕ) : ℝ)) := by
  have hd : ∀ r ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * r) r :=
    fun r _ ↦ by simpa using (hasDerivAt_pow 2 r)
  have hsub := intervalIntegral.integral_comp_mul_deriv
    (g := fun u : ℝ ↦ (jacobiPoly ℝ 0 (m : ℝ) k).eval (2 * u - 1) * u ^ (m + j)) hd
    (continuous_const.mul continuous_id).continuousOn (by fun_prop)
  have hcongr : ∫ r in (0 : ℝ)..1,
      (zernikeRadial (2 * k + m) m).eval r * r ^ (2 * j + m + 1) =
      (1 / 2 : ℝ) * ∫ r in (0 : ℝ)..1,
        ((jacobiPoly ℝ 0 (m : ℝ) k).eval (2 * r ^ 2 - 1) * (r ^ 2) ^ (m + j)) * (2 * r) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun r _ ↦ ?_
    rw [zernikeRadial_eq_jacobiPoly (n := 2 * k + m) (m := m) (by omega) (by omega),
      show (2 * k + m - m) / 2 = k by omega]
    simp only [eval_mul, eval_pow, eval_X, eval_comp, eval_sub, eval_ofNat, eval_one]
    have hpow : r ^ m * r ^ (2 * j + m + 1) = (r ^ 2) ^ (m + j) * r := by
      rw [← pow_add, show m + (2 * j + m + 1) = 2 * (m + j) + 1 by omega, pow_succ, pow_mul]
    linear_combination (jacobiPoly ℝ 0 (m : ℝ) k).eval (2 * r ^ 2 - 1) * hpow
  simp only [Function.comp_def, zero_pow (by decide : 2 ≠ 0), one_pow] at hsub
  rw [hcongr, hsub, integral_jacobiPoly_sub_one_mul_pow]
  let L : ℕ → ℝ[X] := fun a ↦
    ∏ r ∈ Finset.Ico a (k + 1), (X + C ((m + r + 1 : ℕ) : ℝ))
  have hL_monic : ∀ a, (L a).Monic := fun a ↦ monic_prod_of_monic (Finset.Ico a (k + 1))
    (fun r ↦ X + C ((m + r + 1 : ℕ) : ℝ)) fun r _ ↦ monic_X_add_C _
  have hL_deg : ∀ a, (L a).natDegree = k + 1 - a := fun a ↦ by
    rw [natDegree_prod_of_monic (Finset.Ico a (k + 1)) (fun r ↦ X + C ((m + r + 1 : ℕ) : ℝ))
      fun r _ ↦ monic_X_add_C _]
    simp only [natDegree_X_add_C, Finset.sum_const, Nat.card_Ico, smul_eq_mul, mul_one]
  let Q : ℝ[X] := ∑ l ∈ range (k + 1),
    C ((-1 : ℝ) ^ l * (k.choose l : ℝ) *
      (∏ r ∈ range l, ((k + m + r + 1 : ℕ) : ℝ))) * L (l + 1)
  have hQ_eval_nat : ∀ s : ℕ, Q.eval (s : ℝ) = ((s + m + k + 1).factorial : ℝ) *
      ∑ l ∈ range (k + 1), (-1 : ℝ) ^ l * (k.choose l : ℝ) * ((k + m + l).factorial : ℝ) /
        ((k + m).factorial : ℝ) / ((s + m + l + 1).factorial : ℝ) := fun s ↦ by
    simp only [Q, L, eval_finsetSum, eval_mul, eval_C, eval_prod, eval_add, eval_X, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    have hlk : l ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
    have hprod : ∏ r ∈ Finset.Ico (l + 1) (k + 1), ((s : ℝ) + ((m + r + 1 : ℕ) : ℝ)) =
        ∏ r ∈ Finset.Ico (l + 1) (k + 1), ((s + m + r + 1 : ℕ) : ℝ) :=
      Finset.prod_congr rfl fun r _ ↦ by push_cast; ring
    rw [prod_range_add_eq_factorial_div (k + m) l, hprod,
      prod_Ico_add_eq_factorial_div (s + m) (l + 1) (k + 1) (by omega),
      show s + m + (l + 1) = s + m + l + 1 by omega,
      show s + m + (k + 1) = s + m + k + 1 by omega]; ring
  have hQ_roots_lt : ∀ s ∈ range k, Q.eval (s : ℝ) = 0 := fun s hs ↦ by
    have hsk : s < k := Finset.mem_range.mp hs; rw [hQ_eval_nat s]
    let R : ℝ[X] := ∏ r ∈ Finset.Ico (s + 1) k, (X + C ((m + r + 1 : ℕ) : ℝ))
    have hR_deg : R.degree < (k : WithBot ℕ) := (degree_prod_le _ _).trans_lt
      ((Finset.sum_le_card_nsmul _ _ 1 fun r _ ↦ (degree_add_le _ _).trans
        (max_le degree_X_le (degree_C_le.trans zero_le_one))).trans_lt (by
        rw [nsmul_one, Nat.card_Ico]; exact Nat.cast_lt.mpr (by omega)))
    have hsum_eq : ∑ l ∈ range (k + 1), (-1 : ℝ) ^ l * (k.choose l : ℝ) *
        ((k + m + l).factorial : ℝ) / ((k + m).factorial : ℝ) /
          ((s + m + l + 1).factorial : ℝ) = (((k + m).factorial : ℝ))⁻¹ *
        ∑ l ∈ range (k + 1), (-1 : ℝ) ^ l * (k.choose l : ℝ) * R.eval (l : ℝ) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ ↦ ?_
      simp only [R, eval_prod, eval_add, eval_X, eval_C]
      have hprod : ∏ r ∈ Finset.Ico (s + 1) k, ((l : ℝ) + ((m + r + 1 : ℕ) : ℝ)) =
          ∏ r ∈ Finset.Ico (s + 1) k, ((m + l + r + 1 : ℕ) : ℝ) :=
        Finset.prod_congr rfl fun r _ ↦ by push_cast; ring
      rw [hprod, prod_Ico_add_eq_factorial_div (m + l) (s + 1) k (by omega),
        show m + l + (s + 1) = s + m + l + 1 by omega, show m + l + k = k + m + l by omega]; ring
    rw [hsum_eq, sum_neg_one_pow_choose_mul_eval_eq_zero k R hR_deg, mul_zero, mul_zero]
  have hQ_eq : Q = L 1 + ∑ l ∈ range k, C ((-1 : ℝ) ^ (l + 1) * (k.choose (l + 1) : ℝ) *
      (∏ r ∈ range (l + 1), ((k + m + r + 1 : ℕ) : ℝ))) * L (l + 1 + 1) := by
    dsimp only [Q]; rw [Finset.sum_range_succ' (fun l ↦ C ((-1 : ℝ) ^ l * (k.choose l : ℝ) *
      (∏ r ∈ range l, ((k + m + r + 1 : ℕ) : ℝ))) * L (l + 1)) k]; simp [add_comm]
  have htail_deg : (∑ l ∈ range k, C ((-1 : ℝ) ^ (l + 1) * (k.choose (l + 1) : ℝ) *
      (∏ r ∈ range (l + 1), ((k + m + r + 1 : ℕ) : ℝ))) * L (l + 1 + 1)).degree <
      (L 1).degree := by
    rw [degree_eq_natDegree (hL_monic 1).ne_zero, hL_deg 1, show k + 1 - 1 = k by omega]
    refine (degree_sum_le _ _).trans_lt ((Finset.sup_lt_iff (WithBot.bot_lt_coe k)).mpr
      fun l hl ↦ ?_)
    have hlk : l < k := Finset.mem_range.mp hl
    have hk_pos : 0 < k := Nat.zero_lt_of_lt hlk
    have hle : k + 1 - (l + 1 + 1) ≤ k - 1 := by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk_pos.ne'
      simp only [Nat.succ_sub_one, Nat.add_sub_add_right]
      rw [Nat.succ_sub_succ]; exact Nat.sub_le k l
    refine (degree_mul_le _ _).trans_lt ?_
    rw [degree_eq_natDegree (hL_monic (l + 1 + 1)).ne_zero, hL_deg (l + 1 + 1)]
    calc (C ((-1 : ℝ) ^ (l + 1) * (k.choose (l + 1) : ℝ) *
          (∏ r ∈ range (l + 1), ((k + m + r + 1 : ℕ) : ℝ)))).degree +
          ((k + 1 - (l + 1 + 1) : ℕ) : WithBot ℕ)
        ≤ (0 : WithBot ℕ) + ((k + 1 - (l + 1 + 1) : ℕ) : WithBot ℕ) :=
          add_le_add degree_C_le le_rfl
      _ = ((k + 1 - (l + 1 + 1) : ℕ) : WithBot ℕ) := zero_add _
      _ < (k : WithBot ℕ) := Nat.cast_lt.mpr (hle.trans_lt (Nat.sub_lt hk_pos Nat.one_pos))
  have hQ_mon : Q.Monic := by rw [hQ_eq]; exact (hL_monic 1).add_of_left htail_deg
  have hQ_deg : Q.natDegree = k := by
    rw [hQ_eq, natDegree_add_eq_left_of_degree_lt htail_deg, hL_deg 1]; omega
  have hQ_prod : Q = ∏ i ∈ range k, (X - C (i : ℝ)) := by
    let P₂ : ℝ[X] := ∏ i ∈ range k, (X - C (i : ℝ))
    have hP₂_mon : P₂.Monic := monic_prod_of_monic _ _ fun _ _ ↦ monic_X_sub_C _
    have hP₂_deg : P₂.natDegree = k := by
      rw [natDegree_prod_of_monic (range k) (fun i ↦ X - C (i : ℝ)) fun i _ ↦ monic_X_sub_C _]
      simp only [natDegree_X_sub_C, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
    by_contra hne; have hsub_ne : Q - P₂ ≠ 0 := sub_ne_zero.mpr hne
    have hdeg_lt : (Q - P₂).degree < (k : WithBot ℕ) := by
      rw [← hQ_deg, ← degree_eq_natDegree hQ_mon.ne_zero]
      exact degree_sub_lt_left (by rw [degree_eq_natDegree hQ_mon.ne_zero,
        degree_eq_natDegree hP₂_mon.ne_zero, hQ_deg, hP₂_deg])
        hQ_mon.ne_zero (hQ_mon.leadingCoeff.trans hP₂_mon.leadingCoeff.symm)
    have hS_sub : (range k).image Nat.cast ⊆ (Q - P₂).roots.toFinset := fun x hx ↦ by
      rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
      refine Multiset.mem_toFinset.mpr ((mem_roots hsub_ne).mpr ?_)
      simp only [IsRoot.def, eval_sub, hQ_roots_lt i hi, P₂, eval_prod, eval_X, eval_C]
      rw [Finset.prod_eq_zero hi (sub_self (i : ℝ)), sub_self]
    have hcard : k ≤ (Q - P₂).natDegree := (Finset.card_range k).symm.le.trans
      ((Finset.card_image_of_injective _ Nat.cast_injective).symm.le.trans
      ((Finset.card_le_card hS_sub).trans ((Multiset.toFinset_card_le _).trans (card_roots' _))))
    exact absurd (degree_eq_natDegree hsub_ne ▸ hdeg_lt) (not_lt_of_ge (Nat.cast_le.mpr hcard))
  have hQ_eval_j : Q.eval (j : ℝ) = if j < k then 0 else
      (j.factorial : ℝ) / ((j - k).factorial : ℝ) := by
    rw [hQ_prod, eval_prod]; simp only [eval_sub, eval_X, eval_C]
    split_ifs with hjk
    · exact Finset.prod_eq_zero (Finset.mem_range.mpr hjk) (sub_self _)
    · exact prod_range_sub_eq_factorial_div j k (by omega)
  have hexp_eq : (∑ l ∈ range (k + 1), (-1 : ℝ) ^ l * (k.choose l : ℝ) *
        ((k + m + l).choose l : ℝ) * (((m + j).factorial * l.factorial : ℕ) : ℝ) /
          (((m + j + l + 1).factorial : ℕ) : ℝ)) =
      (((m + j).factorial : ℝ) /
        (((j + m + k + 1).factorial : ℕ) : ℝ)) * Q.eval (j : ℝ) := by
    rw [hQ_eval_nat j, Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ ↦ ?_
    have hch : ((k + m + l).choose l : ℝ) * (l.factorial : ℝ) =
        ((k + m + l).factorial : ℝ) / ((k + m).factorial : ℝ) := by
      have h := Nat.choose_mul_factorial_mul_factorial (by omega : l ≤ k + m + l)
      rw [show k + m + l - l = k + m by omega] at h
      rw [eq_div_iff (Nat.cast_ne_zero.mpr (k + m).factorial_ne_zero)]; exact_mod_cast h
    rw [show j + m + l + 1 = m + j + l + 1 by omega, Nat.cast_mul]
    have hmul : (-1 : ℝ) ^ l * (k.choose l : ℝ) * ((k + m + l).choose l : ℝ) *
          (((m + j).factorial : ℝ) * (l.factorial : ℝ)) /
          (((m + j + l + 1).factorial : ℕ) : ℝ) =
        (-1 : ℝ) ^ l * (k.choose l : ℝ) *
          (((k + m + l).factorial : ℝ) / ((k + m).factorial : ℝ)) *
          ((m + j).factorial : ℝ) / ((m + j + l + 1).factorial : ℝ) := by
      rw [← hch]; ring
    rw [hmul]
    field_simp [Nat.cast_ne_zero.mpr (j + m + k + 1).factorial_ne_zero,
      Nat.cast_ne_zero.mpr (k + m).factorial_ne_zero,
      Nat.cast_ne_zero.mpr (m + j + l + 1).factorial_ne_zero]
  rw [hexp_eq, hQ_eval_j]; split_ifs with hjk
  · simp
  · field_simp [Nat.cast_ne_zero.mpr (j + m + k + 1).factorial_ne_zero,
      Nat.cast_ne_zero.mpr (j - k).factorial_ne_zero]
    push_cast
    ring

/-- **Exact radial Zernike--Hankel transform**: for `m ≤ n`, `(n - m) % 2 = 0`, and `0 < a`,
`∫_0^1 R_n^m(r) J_m(a r) r dr = (-1)^{(n - m) / 2} J_{n + 1}(a) / a`. -/
theorem integral_zernikeRadial_mul_besselJ {n m : ℕ} (hm : m ≤ n)
    (heven : (n - m) % 2 = 0) {a : ℝ} (ha : 0 < a) :
    ∫ r in (0 : ℝ)..1, (zernikeRadial n m).eval r * Real.besselJ m (a * r) * r =
      (-1 : ℝ) ^ ((n - m) / 2) * Real.besselJ (n + 1) a / a := by
  obtain ⟨k, rfl⟩ : ∃ k, n = 2 * k + m := ⟨(n - m) / 2, by omega⟩
  rw [show (2 * k + m - m) / 2 = k by omega]
  let F : ℕ → ℝ → ℝ := fun j r ↦ (zernikeRadial (2 * k + m) m).eval r *
    ((-1 : ℝ) ^ j * (a * r / 2) ^ (2 * j + m) /
      ((j.factorial * (j + m).factorial : ℕ) : ℝ)) * r
  let bound : ℕ → ℝ → ℝ := fun j _ ↦
    (a / 2) ^ (2 * j + m) / ((j.factorial * (j + m).factorial : ℕ) : ℝ)
  have hF_meas : ∀ j : ℕ, AEStronglyMeasurable (F j) (volume.restrict (Set.uIoc 0 1)) :=
    fun j ↦ (by fun_prop : Continuous (F j)).aestronglyMeasurable
  have hF_le : ∀ j : ℕ,
      ∀ᵐ r ∂volume, r ∈ Set.uIoc 0 1 → ‖F j r‖ ≤ bound j r := fun j ↦
    ae_of_all _ fun r hr ↦ by
      rw [Set.uIoc_of_le zero_le_one] at hr
      have hrad := abs_zernikeRadial_le_one (2 * k + m) m ⟨hr.1.le, hr.2⟩
      have har_nonneg : 0 ≤ a * r / 2 := div_nonneg (mul_nonneg ha.le hr.1.le) zero_le_two
      have har : |a * r / 2| ^ (2 * j + m) ≤ (a / 2) ^ (2 * j + m) := by
        rw [abs_of_nonneg har_nonneg]
        exact pow_le_pow_left₀ har_nonneg
          (div_le_div_of_nonneg_right (mul_le_of_le_one_right ha.le hr.2) zero_le_two) (2 * j + m)
      have hr_abs : |r| ≤ 1 := by rw [abs_of_pos hr.1]; exact hr.2
      have hden : (0 : ℝ) < ((j.factorial * (j + m).factorial : ℕ) : ℝ) := by positivity
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_div, abs_mul, abs_pow, abs_pow, abs_neg,
        abs_one, one_pow, one_mul, abs_of_pos hden]
      exact (mul_le_mul (mul_le_mul hrad (div_le_div_of_nonneg_right har hden.le)
        (by positivity) zero_le_one) hr_abs (abs_nonneg r) (by positivity)).trans_eq
        (by dsimp [bound]; ring)
  have hbound_sum :
      ∀ᵐ r ∂volume, r ∈ Set.uIoc (0 : ℝ) 1 → Summable fun j ↦ bound j r :=
    ae_of_all _ fun r _ ↦ Summable.of_nonneg_of_le (fun j ↦ by dsimp [bound]; positivity)
      (fun j ↦ by
        dsimp [bound]
        have hfac : (j.factorial : ℝ) * (m.factorial : ℝ) ≤
            ((j.factorial * (j + m).factorial : ℕ) : ℝ) := by
          exact_mod_cast Nat.mul_le_mul_left j.factorial (Nat.factorial_le (Nat.le_add_left m j))
        rw [pow_add, pow_mul (a / 2) 2 j]
        exact (div_le_div_of_nonneg_left (by positivity) (by positivity) hfac).trans_eq (by ring))
      ((Real.summable_pow_div_factorial ((a / 2) ^ 2)).mul_left
        ((a / 2) ^ m / (m.factorial : ℝ)))
  have hdom := intervalIntegral.hasSum_integral_of_dominated_convergence bound hF_meas hF_le
    hbound_sum (intervalIntegrable_const (c :=
      ∑' j, (a / 2) ^ (2 * j + m) / ((j.factorial * (j + m).factorial : ℕ) : ℝ)))
    (ae_of_all _ fun r _ ↦ ((real_hasSum_besselJ_natCast m (a * r)).mul_left
      ((zernikeRadial (2 * k + m) m).eval r)).mul_right r)
  let term : ℕ → ℝ := fun j ↦ if j < k then 0 else
    ((-1 : ℝ) ^ k / a) * ((-1 : ℝ) ^ (j - k) * (a / 2) ^ (2 * (j - k) + (2 * k + m + 1)) /
      (((j - k).factorial * ((j - k) + (2 * k + m + 1)).factorial : ℕ) : ℝ))
  have hterm_eq : ∀ j : ℕ, term j = ∫ r in (0 : ℝ)..1, F j r := fun j ↦ by
    have hFj : F j = fun r ↦ ((-1 : ℝ) ^ j * (a / 2) ^ (2 * j + m) /
        ((j.factorial * (j + m).factorial : ℕ) : ℝ)) *
        ((zernikeRadial (2 * k + m) m).eval r * r ^ (2 * j + m + 1)) := by
      ext r; dsimp [F]; rw [show a * r / 2 = (a / 2) * r by ring, mul_pow]; ring
    rw [hFj, intervalIntegral.integral_const_mul, integral_zernikeRadial_mul_pow k m j]
    dsimp [term]; split_ifs with hjk
    · simp
    · have hkj : k ≤ j := not_lt.mp hjk
      rw [show (-1 : ℝ) ^ j = (-1 : ℝ) ^ k * (-1 : ℝ) ^ (j - k) by
          rw [← pow_add, Nat.add_sub_of_le hkj],
        show (a / 2) ^ (2 * j + m) = 2 * a⁻¹ * (a / 2) ^ (2 * (j - k) + (2 * k + m + 1)) by
          rw [show 2 * (j - k) + (2 * k + m + 1) = (2 * j + m) + 1 by omega, pow_succ]
          field_simp [ha.ne'],
        show j + m = m + j by omega, show m + j + k + 1 = (j - k) + (2 * k + m + 1) by omega]
      push_cast; field_simp [ha.ne', (by positivity : (j.factorial : ℝ) ≠ 0),
        (by positivity : ((m + j).factorial : ℝ) ≠ 0),
        (by positivity : ((j - k).factorial : ℝ) ≠ 0),
        (by positivity : (((j - k) + (2 * k + m + 1)).factorial : ℝ) ≠ 0)]
  have hsum_term :
      HasSum term ((-1 : ℝ) ^ k * Real.besselJ ((2 * k + m + 1 : ℕ) : ℝ) a / a) := by
    have hzero : ∑ j ∈ range k, term j = 0 := Finset.sum_eq_zero fun j hj ↦ by
      dsimp [term]; exact ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_range.mp hj) h
    have hshift : (fun j ↦ term (j + k)) = fun s ↦ ((-1 : ℝ) ^ k / a) *
        ((-1 : ℝ) ^ s * (a / 2) ^ (2 * s + (2 * k + m + 1)) /
          ((s.factorial * (s + (2 * k + m + 1)).factorial : ℕ) : ℝ)) := by
      ext s; dsimp [term]; rw [ite_eq_right_iff.mpr fun h ↦ by omega, Nat.add_sub_cancel]
    rw [← add_zero ((-1 : ℝ) ^ k * Real.besselJ ((2 * k + m + 1 : ℕ) : ℝ) a / a), ← hzero,
      ← hasSum_nat_add_iff k, hshift,
      show (-1 : ℝ) ^ k * Real.besselJ ((2 * k + m + 1 : ℕ) : ℝ) a / a =
        ((-1 : ℝ) ^ k / a) * Real.besselJ ((2 * k + m + 1 : ℕ) : ℝ) a by ring]
    exact (real_hasSum_besselJ_natCast (2 * k + m + 1) a).mul_left ((-1 : ℝ) ^ k / a)
  simpa [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, add_assoc] using
    (hdom.congr_fun hterm_eq).unique hsum_term

end RadialHankel

/-! ### 4. Two-Dimensional Zernike--Hankel Fourier Transform and Frequency Decay -/

section FourierTransform2D

private lemma norm_polar_finTwo_of_nonneg {r : ℝ} (hr : 0 ≤ r) (θ : ℝ) :
    ‖(!₂[r * Real.cos θ, r * Real.sin θ] : EuclideanSpace ℝ (Fin 2))‖ = r := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  change √(|r * Real.cos θ| ^ 2 + |r * Real.sin θ| ^ 2) = r; simp only [sq_abs]
  rw [show (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 =
      r ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) by ring,
    Real.cos_sq_add_sin_sq, mul_one, Real.sqrt_sq hr]

private lemma arg_polar_finTwo {r θ : ℝ} (hr : 0 < r) (hθ : θ ∈ Set.Ioo (-Real.pi) Real.pi) :
    Complex.arg
      ⟨(!₂[r * Real.cos θ, r * Real.sin θ] : EuclideanSpace ℝ (Fin 2)) 0,
        (!₂[r * Real.cos θ, r * Real.sin θ] : EuclideanSpace ℝ (Fin 2)) 1⟩ = θ := by
  rw [show (⟨(!₂[r * Real.cos θ, r * Real.sin θ] : EuclideanSpace ℝ (Fin 2)) 0,
      (!₂[r * Real.cos θ, r * Real.sin θ] : EuclideanSpace ℝ (Fin 2)) 1⟩ : ℂ) =
      (r : ℂ) * (Complex.cos θ + Complex.sin θ * Complex.I) by
    apply Complex.ext <;> simp [← Complex.ofReal_cos, ← Complex.ofReal_sin]]
  exact Complex.arg_mul_cos_add_sin_mul_I hr ⟨hθ.1, hθ.2.le⟩

private lemma integral_ball_fin_two_eq_polar_complex (f : EuclideanSpace ℝ (Fin 2) → ℂ) :
    ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1, f x =
      ∫ p in Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (-Real.pi) Real.pi,
        f !₂[p.1 * Real.cos p.2, p.1 * Real.sin p.2] * p.1 := by
  let e : (ℝ × ℝ) ≃ᵐ EuclideanSpace ℝ (Fin 2) :=
    MeasurableEquiv.finTwoArrow.symm.trans (MeasurableEquiv.toLp 2 (Fin 2 → ℝ))
  have he_mp : MeasurePreserving e volume volume :=
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)).symm.comp
      (volume_preserving_finTwoArrow ℝ).symm
  have he_apply (p : ℝ × ℝ) : e p = !₂[p.1, p.2] := PiLp.ext fun i ↦ by fin_cases i <;> rfl
  rw [← integral_indicator measurableSet_ball, ← he_mp.integral_comp',
    ← integral_comp_polarCoord_symm]
  have hset : ∀ p ∈ polarCoord.target,
      p.1 • (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1).indicator f (e (polarCoord.symm p)) =
        (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (-Real.pi) Real.pi).indicator
          (fun q : ℝ × ℝ ↦ f !₂[q.1 * Real.cos q.2, q.1 * Real.sin q.2] * q.1) p :=
    fun p hp ↦ by
      have hep : e (polarCoord.symm p) = !₂[p.1 * Real.cos p.2, p.1 * Real.sin p.2] := by
        rw [he_apply]; rfl
      have hiff : e (polarCoord.symm p) ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1 ↔
          p ∈ Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (-Real.pi) Real.pi := by
        rw [Metric.mem_ball, dist_zero_right, hep, norm_polar_finTwo_of_nonneg hp.1.le p.2]
        exact ⟨fun hlt ↦ ⟨⟨hp.1, hlt⟩, hp.2⟩, fun hmem ↦ hmem.1.2⟩
      by_cases hmem : e (polarCoord.symm p) ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1
      · rw [indicator_of_mem hmem, indicator_of_mem (hiff.mp hmem), hep, Complex.real_smul,
          mul_comm]
      · rw [indicator_of_notMem hmem, indicator_of_notMem (mt hiff.mpr hmem), smul_zero]
  have hinter : polarCoord.target ∩ Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (-Real.pi) Real.pi =
      Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (-Real.pi) Real.pi :=
    Set.inter_eq_right.mpr (by rw [polarCoord_target]
                               exact Set.prod_mono Set.Ioo_subset_Ioi_self Set.Subset.rfl)
  rw [setIntegral_congr_fun polarCoord.open_target.measurableSet hset,
    setIntegral_indicator (measurableSet_Ioo.prod measurableSet_Ioo), hinter]

private lemma inner_finTwo_polar (ξ : EuclideanSpace ℝ (Fin 2)) (r θ : ℝ) :
    inner ℝ ξ !₂[r * Real.cos θ, r * Real.sin θ] =
      ‖ξ‖ * r * Real.cos (θ - Complex.arg ⟨ξ 0, ξ 1⟩) := by
  set φ := Complex.arg ⟨ξ 0, ξ 1⟩
  have hz : (‖ξ‖ : ℂ) * Complex.exp ((φ : ℂ) * Complex.I) = ⟨ξ 0, ξ 1⟩ := by
    rw [norm_finTwo_eq_complex ξ]; exact Complex.norm_mul_exp_arg_mul_I ⟨ξ 0, ξ 1⟩
  have hx0 : ξ 0 = ‖ξ‖ * Real.cos φ := by
    simpa [Complex.mul_re, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im] using
      (congrArg Complex.re hz).symm
  have hx1 : ξ 1 = ‖ξ‖ * Real.sin φ := by
    simpa [Complex.mul_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im] using
      (congrArg Complex.im hz).symm
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp only [RCLike.inner_apply, conj_trivial, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  rw [hx0, hx1, Real.cos_sub]; ring

private lemma cexp_add_nat_mul_two_pi_mul_I (z : ℂ) (m : ℕ) :
    Complex.exp (z + (m : ℕ) * (2 * Real.pi * Complex.I)) = Complex.exp z := by
  rw [Complex.exp_add, Complex.exp_natCast_mul, Complex.exp_two_pi_mul_I, one_pow, mul_one]

private lemma integral_cexp_nat_mul_sub_cos (m : ℕ) (a φ : ℝ) :
    ∫ θ in (-Real.pi)..Real.pi,
        Complex.exp (((m : ℂ) * θ - a * Real.cos (θ - φ)) * Complex.I) =
      (-Complex.I) ^ m * (2 * Real.pi * (Real.besselJ m a : ℂ)) *
        Complex.exp ((m : ℂ) * φ * Complex.I) := by
  let f₁ : ℝ → ℂ := fun u ↦ Complex.exp (((m : ℂ) * u - a * Real.cos u) * Complex.I)
  have hf₁_per : Function.Periodic f₁ (2 * Real.pi) := fun u ↦ by
    dsimp [f₁]
    rw [Real.cos_add_two_pi, show (((m : ℂ) * ((u + 2 * Real.pi : ℝ) : ℂ) -
        (a : ℂ) * Real.cos u) * Complex.I) =
          ((m : ℂ) * u - (a : ℂ) * Real.cos u) * Complex.I +
            ((m : ℕ) : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring,
      cexp_add_nat_mul_two_pi_mul_I]
  let f₂ : ℝ → ℂ := fun v ↦ Complex.exp (((m : ℂ) * v - a * Real.sin v) * Complex.I)
  have hstep1 : ∫ θ in (-Real.pi)..Real.pi,
      Complex.exp (((m : ℂ) * θ - a * Real.cos (θ - φ)) * Complex.I) =
      Complex.exp ((m : ℂ) * φ * Complex.I) * ∫ u in (-Real.pi)..Real.pi, f₁ u := by
    rw [show (fun θ : ℝ ↦
          Complex.exp (((m : ℂ) * θ - a * Real.cos (θ - φ)) * Complex.I)) =
        fun θ ↦ Complex.exp ((m : ℂ) * φ * Complex.I) * f₁ (θ - φ) from by
        ext θ; dsimp [f₁]; rw [← Complex.exp_add]; congr 1; push_cast; ring,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_sub_right f₁ φ]
    congr 1; have hper := hf₁_per.intervalIntegral_add_eq (-Real.pi - φ) (-Real.pi)
    rw [show -Real.pi - φ + 2 * Real.pi = Real.pi - φ by ring,
      show -Real.pi + 2 * Real.pi = Real.pi by ring] at hper; exact hper
  have hstep2 : ∫ u in (-Real.pi)..Real.pi, f₁ u =
      (-Complex.I) ^ m * ∫ v in (-Real.pi)..Real.pi, f₂ v := by
    have hper := hf₁_per.intervalIntegral_add_eq (-Real.pi - Real.pi / 2) (-Real.pi)
    rw [show -Real.pi - Real.pi / 2 + 2 * Real.pi = Real.pi - Real.pi / 2 by ring,
      show -Real.pi + 2 * Real.pi = Real.pi by ring,
      ← intervalIntegral.integral_comp_sub_right f₁ (Real.pi / 2)] at hper
    rw [← hper, show (fun v : ℝ ↦ f₁ (v - Real.pi / 2)) =
        fun v ↦ (-Complex.I) ^ m * f₂ v from by
      ext v; dsimp [f₁, f₂]
      rw [Real.cos_sub_pi_div_two, show (((m : ℂ) * ((v - Real.pi / 2 : ℝ) : ℂ) -
          (a : ℂ) * Real.sin v) * Complex.I) = (m : ℕ) * (-(Real.pi / 2 : ℂ) * Complex.I) +
            ((m : ℂ) * v - (a : ℂ) * Real.sin v) * Complex.I by push_cast; ring,
        Complex.exp_add, Complex.exp_natCast_mul, neg_mul, Complex.exp_neg,
        Complex.exp_pi_div_two_mul_I, Complex.inv_I],
      intervalIntegral.integral_const_mul]
  have hstep3 : ∫ v in (-Real.pi)..Real.pi, f₂ v =
      2 * (Real.pi : ℂ) * (Real.besselJ m a : ℂ) := by
    have hneg := (intervalIntegral.integral_comp_neg f₂ (a := -Real.pi) (b := Real.pi)).symm
    rw [neg_neg] at hneg
    rw [hneg, show (fun w : ℝ ↦ f₂ (-w)) =
        fun w ↦ Complex.exp (Complex.I * ((a : ℂ) * Real.sin w - (m : ℂ) * w)) from by
      ext w; dsimp [f₂]; rw [Real.sin_neg]; congr 1; push_cast; ring]
    have hb := Complex.besselJ_int_eq_integral m (a : ℂ); simp only [Int.cast_natCast] at hb
    have hbi : ∫ v in (-Real.pi)..Real.pi,
        Complex.exp (Complex.I * ((a : ℂ) * Real.sin v - (m : ℂ) * v)) =
        2 * (Real.pi : ℂ) * Complex.besselJ (m : ℂ) (a : ℂ) := by
      rw [hb, ← mul_assoc, mul_inv_cancel₀ (mul_ne_zero two_ne_zero
        (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)), one_mul]
    have hbr : Complex.besselJ (m : ℂ) (a : ℂ) = (Real.besselJ (m : ℝ) a : ℂ) := by
      simpa using (Real.ofReal_besselJ_intCast m a).symm
    rw [hbi, hbr]
  rw [hstep1, hstep2, hstep3]; ring

/-- **Exact 2D Zernike--Hankel Fourier transform on the unit disk**: for valid indices `m ≤ n`,
`(n - m) % 2 = 0`, and nonzero frequency `ξ ≠ 0`,
`∫_{B(0, 1)} V_n^m(x) exp(-2πi ⟨ξ, x⟩) dx` equals
`(-i)^m (-1)^{(n - m)/2} √(n + 1) (J_{n + 1}(2π‖ξ‖) / ‖ξ‖)` times
`exp(i m arg(ξ₀ + iξ₁))`. -/
theorem integral_zernikeComplex_mul_cexp {n m : ℕ} (hm : m ≤ n)
    (heven : (n - m) % 2 = 0) {ξ : EuclideanSpace ℝ (Fin 2)} (hξ : ξ ≠ 0) :
    ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
        zernikeComplex n m x * Complex.exp (-2 * Real.pi * inner ℝ ξ x * Complex.I) =
      (-Complex.I) ^ m * (-1 : ℂ) ^ ((n - m) / 2) * Real.sqrt (n + 1) *
        (Real.besselJ (n + 1) (2 * Real.pi * ‖ξ‖) / ‖ξ‖) *
        Complex.exp (m * Complex.arg ⟨ξ 0, ξ 1⟩ * Complex.I) := by
  rw [integral_ball_fin_two_eq_polar_complex]
  let g : ℝ × ℝ → ℂ := fun p ↦
    zernikeComplex n m !₂[p.1 * Real.cos p.2, p.1 * Real.sin p.2] *
      Complex.exp (-2 * Real.pi *
        inner ℝ ξ !₂[p.1 * Real.cos p.2, p.1 * Real.sin p.2] * Complex.I) * p.1
  have hg_int : IntegrableOn g (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (-Real.pi) Real.pi) volume := by
    have hpol : Continuous fun p : ℝ × ℝ ↦
        (!₂[p.1 * Real.cos p.2, p.1 * Real.sin p.2] : EuclideanSpace ℝ (Fin 2)) :=
      (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp
        (continuous_pi fun i ↦ by fin_cases i <;> fun_prop)
    exact (((continuous_zernikeComplex n m).comp hpol).mul
      (Complex.continuous_exp.comp (((continuous_const.mul (Complex.continuous_ofReal.comp
        (Continuous.inner (𝕜 := ℝ) continuous_const hpol))).mul continuous_const))) |>.mul
      (Complex.continuous_ofReal.comp continuous_fst)).continuousOn.integrableOn_compact
      (isCompact_Icc.prod isCompact_Icc) |>.mono_set
      (Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
  change ∫ p in Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (-Real.pi) Real.pi, g p = _
  dsimp only [IntegrableOn] at hg_int
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict] at hg_int ⊢
  rw [MeasureTheory.integral_prod _ hg_int]
  have hinner : ∀ r ∈ Set.Ioo (0 : ℝ) 1, (∫ θ in Set.Ioo (-Real.pi) Real.pi, g (r, θ)) =
      (Real.sqrt ((n : ℝ) + 1) * (-Complex.I) ^ m * (2 * Real.pi) *
        Complex.exp (m * Complex.arg ⟨ξ 0, ξ 1⟩ * Complex.I)) *
        (((zernikeRadial n m).eval r *
          Real.besselJ m (2 * Real.pi * ‖ξ‖ * r) * r : ℝ) : ℂ) :=
    fun r hr ↦ by
      have hcongr : ∫ θ in Set.Ioo (-Real.pi) Real.pi, g (r, θ) =
          ∫ θ in Set.Ioo (-Real.pi) Real.pi,
            (Real.sqrt ((n : ℝ) + 1) * (((zernikeRadial n m).eval r : ℝ) : ℂ) * (r : ℂ)) *
              Complex.exp (((m : ℂ) * θ - ((2 * Real.pi * ‖ξ‖ * r : ℝ) : ℂ) *
                Real.cos (θ - Complex.arg ⟨ξ 0, ξ 1⟩)) * Complex.I) := by
        refine setIntegral_congr_fun measurableSet_Ioo fun θ hθ ↦ ?_; dsimp [g]
        rw [zernikeComplex_eq hm heven, norm_polar_finTwo_of_nonneg hr.1.le θ,
          arg_polar_finTwo hr.1 hθ, inner_finTwo_polar]
        have hexp : Complex.exp ((m : ℂ) * (θ : ℂ) * Complex.I) *
              Complex.exp (-2 * (Real.pi : ℂ) * ((‖ξ‖ * r *
                Real.cos (θ - Complex.arg ⟨ξ 0, ξ 1⟩) : ℝ) : ℂ) * Complex.I) =
            Complex.exp (((m : ℂ) * θ - ((2 * Real.pi * ‖ξ‖ * r : ℝ) : ℂ) *
              Real.cos (θ - Complex.arg ⟨ξ 0, ξ 1⟩)) * Complex.I) := by
          rw [← Complex.exp_add]; congr 1; push_cast; ring
        linear_combination (Real.sqrt ((n : ℝ) + 1) *
          (((zernikeRadial n m).eval r : ℝ) : ℂ) * (r : ℂ)) * hexp
      rw [hcongr, ← integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
        intervalIntegral.integral_const_mul,
        integral_cexp_nat_mul_sub_cos m (2 * Real.pi * ‖ξ‖ * r) (Complex.arg ⟨ξ 0, ξ 1⟩)]
      push_cast; ring
  rw [setIntegral_congr_fun measurableSet_Ioo hinner, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_ofReal, integral_zernikeRadial_mul_besselJ hm heven
      (mul_pos (mul_pos two_pos Real.pi_pos) (norm_pos_iff.mpr hξ))]
  simp only [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_neg,
    Complex.ofReal_one]
  rw [show ((2 : ℝ) : ℂ) = 2 by norm_num]
  field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero,
    Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hξ)]

/-- **Exact 2D Fourier transform of axisymmetric (`m = 0`) Zernike modes** on the unit disk:
for even `n : ℕ` (`n % 2 = 0`) and `ξ ≠ 0`,
`∫_{B(0, 1)} Z_n^0(x) exp(-2πi ⟨ξ, x⟩) dx` equals
`(-1)^{n / 2} √(n + 1) (J_{n + 1}(2π‖ξ‖) / ‖ξ‖)`. -/
theorem integral_zernikeDisk_zero_mul_cexp {n : ℕ} (hn : n % 2 = 0)
    {ξ : EuclideanSpace ℝ (Fin 2)} (hξ : ξ ≠ 0) :
    ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
        (zernikeDisk n 0 x : ℂ) * Complex.exp (-2 * Real.pi * inner ℝ ξ x * Complex.I) =
      (-1 : ℂ) ^ (n / 2) * Real.sqrt (n + 1) *
        (Real.besselJ (n + 1) (2 * Real.pi * ‖ξ‖) / ‖ξ‖) := by
  rw [show (fun x : EuclideanSpace ℝ (Fin 2) ↦ (zernikeDisk n 0 x : ℂ) *
        Complex.exp (-2 * Real.pi * inner ℝ ξ x * Complex.I)) =
      fun x ↦ zernikeComplex n 0 x *
        Complex.exp (-2 * Real.pi * inner ℝ ξ x * Complex.I) from by
      ext x; rw [zernikeComplex_zero_eq_disk],
    integral_zernikeComplex_mul_cexp (Nat.zero_le n) (by simpa using hn) hξ]; simp

/-- **Exact 2D Fourier transform of axisymmetric (`m = 0`) Zernike modes on a scaled aperture**
`Metric.ball 0 R` (`0 < R`): for even `n : ℕ` and `ξ ≠ 0`,
`∫_{B(0, R)} Z_n^0(R⁻¹ x) exp(-2πi ⟨ξ, x⟩) dx` equals
`(-1)^{n / 2} √(n + 1) R (J_{n + 1}(2π R ‖ξ‖) / ‖ξ‖)`. -/
theorem integral_zernikeDisk_zero_scaled_mul_cexp {n : ℕ} (hn : n % 2 = 0)
    {R : ℝ} (hR : 0 < R) {ξ : EuclideanSpace ℝ (Fin 2)} (hξ : ξ ≠ 0) :
    ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R,
        (zernikeDisk n 0 (R⁻¹ • x) : ℂ) *
          Complex.exp (-2 * Real.pi * inner ℝ ξ x * Complex.I) =
      (-1 : ℂ) ^ (n / 2) * Real.sqrt (n + 1) * R *
        (Real.besselJ (n + 1) (2 * Real.pi * R * ‖ξ‖) / ‖ξ‖) := by
  let f : EuclideanSpace ℝ (Fin 2) → ℂ := fun x ↦
    (zernikeDisk n 0 (R⁻¹ • x) : ℂ) * Complex.exp (-2 * Real.pi * inner ℝ ξ x * Complex.I)
  have hsc := Measure.setIntegral_comp_smul_of_pos volume f
    (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) hR
  have hball : (fun x : EuclideanSpace ℝ (Fin 2) ↦ R • x) ''
      Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1 =
      Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R := by
    ext x; constructor
    · rintro ⟨y, hy, rfl⟩; rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hR.le]
      simpa using mul_lt_mul_of_pos_left (mem_ball_zero_iff.mp hy) hR
    · intro hx; refine ⟨R⁻¹ • x, ?_, smul_inv_smul₀ hR.ne' x⟩
      have hxR : ‖x‖ < R := mem_ball_zero_iff.mp hx
      rw [mem_ball_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg hR.le,
        inv_mul_lt_iff₀ hR]; linarith
  change ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1, f (R • x) =
    (R ^ Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)))⁻¹ •
      ∫ x in (fun x : EuclideanSpace ℝ (Fin 2) ↦ R • x) ''
        Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1, f x at hsc
  rw [hball, finrank_euclideanSpace_fin] at hsc
  have hf_eq : (fun y : EuclideanSpace ℝ (Fin 2) ↦ f (R • y)) =
      fun y ↦ (zernikeDisk n 0 y : ℂ) *
        Complex.exp (-2 * Real.pi * inner ℝ (R • ξ) y * Complex.I) := by
    ext y; dsimp [f]
    rw [smul_smul, inv_mul_cancel₀ hR.ne', one_smul, real_inner_smul_right, real_inner_smul_left]
  have hint := integral_zernikeDisk_zero_mul_cexp hn (smul_ne_zero hR.ne' hξ)
  rw [← hf_eq, norm_smul, Real.norm_of_nonneg hR.le] at hint
  have hsc' : (∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R, f x) =
      (R ^ 2 : ℝ) • ∫ y in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1, f (R • y) := by
    rw [hsc, ← smul_assoc, smul_eq_mul, mul_inv_cancel₀ (pow_ne_zero 2 hR.ne'), one_smul]
  change (∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R, f x) = _
  rw [hsc', hint, Complex.real_smul]; push_cast
  field_simp [Complex.ofReal_ne_zero.mpr hR.ne']

private lemma norm_integral_zernikeComplex_mul_cexp_le {n m : ℕ}
    (hm : m ≤ n) (heven : (n - m) % 2 = 0) {ξ : EuclideanSpace ℝ (Fin 2)} (hξ : ξ ≠ 0) :
    ‖∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
        zernikeComplex n m x * Complex.exp (-2 * Real.pi * inner ℝ ξ x * Complex.I)‖ ≤
      Real.sqrt (n + 1) * (|Real.besselJ (n + 1) (2 * Real.pi * ‖ξ‖)| / ‖ξ‖) := by
  rw [integral_zernikeComplex_mul_cexp hm heven hξ, norm_mul, norm_mul, norm_mul, norm_mul,
    norm_pow, norm_neg, Complex.norm_I, one_pow, one_mul, norm_pow, norm_neg, norm_one, one_pow,
    one_mul, show (m : ℂ) * (Complex.arg ⟨ξ 0, ξ 1⟩ : ℂ) * Complex.I =
      (((m : ℝ) * Complex.arg ⟨ξ 0, ξ 1⟩ : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), Complex.norm_div, Complex.norm_real,
    Complex.norm_real, Real.norm_eq_abs, Real.norm_of_nonneg (norm_nonneg ξ)]

private lemma norm_integral_zernikeDisk_of_decomp {n k : ℕ} {m : ℤ} {α ε : ℂ}
    (hkm : k ≤ n ∧ (n - k) % 2 = 0) (hα : ‖α‖ = Real.sqrt 2 / 2) (hε : ‖ε‖ = 1)
    (hnc : Real.sqrt 2 / 2 * (2 * Real.sqrt ((n : ℝ) + 1)) = zernikeNormConst n m)
    (hdecomp : ∀ x, (zernikeDisk n m x : ℂ) =
      α * (zernikeComplex n k x + ε * starRingEnd ℂ (zernikeComplex n k x)))
    {ξ : EuclideanSpace ℝ (Fin 2)} (hξ : ξ ≠ 0) :
    ‖∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
        (zernikeDisk n m x : ℂ) * Complex.exp (-2 * Real.pi * inner ℝ ξ x * Complex.I)‖ ≤
      zernikeNormConst n m * (|Real.besselJ (n + 1) (2 * Real.pi * ‖ξ‖)| / ‖ξ‖) := by
  have hconj_int : ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
      starRingEnd ℂ (zernikeComplex n k x) *
        Complex.exp (-2 * Real.pi * inner ℝ ξ x * Complex.I) =
      starRingEnd ℂ (∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
        zernikeComplex n k x * Complex.exp (-2 * Real.pi * inner ℝ (-ξ) x * Complex.I)) := by
    rw [← integral_conj]; refine setIntegral_congr_fun measurableSet_ball fun x _ ↦ ?_
    rw [show Complex.exp (-2 * (Real.pi : ℂ) * (inner ℝ ξ x : ℂ) * Complex.I) =
        starRingEnd ℂ
          (Complex.exp (-2 * (Real.pi : ℂ) * (inner ℝ (-ξ) x : ℂ) * Complex.I)) from by
        rw [← Complex.exp_conj]; congr 1; rw [inner_neg_left]
        simp only [map_mul, map_neg, Complex.conj_ofReal, Complex.conj_I, map_ofNat]
        push_cast; ring, ← map_mul]
  have hi1 : Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦
      zernikeComplex n k x * Complex.exp (-2 * Real.pi * inner ℝ ξ x * Complex.I))
      (volume.restrict (Metric.ball 0 1)) :=
    ((continuous_zernikeComplex n k).mul (by fun_prop)).continuousOn.integrableOn_compact
      (isCompact_closedBall 0 1) |>.mono_set Metric.ball_subset_closedBall
  have hi2 : Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦
      ε * (starRingEnd ℂ (zernikeComplex n k x) *
        Complex.exp (-2 * Real.pi * inner ℝ ξ x * Complex.I)))
      (volume.restrict (Metric.ball 0 1)) :=
    (((Complex.continuous_conj.comp (continuous_zernikeComplex n k)).mul
      (by fun_prop)).const_mul ε).continuousOn.integrableOn_compact
      (isCompact_closedBall 0 1) |>.mono_set Metric.ball_subset_closedBall
  have hsplit : (fun x : EuclideanSpace ℝ (Fin 2) ↦
      (zernikeDisk n m x : ℂ) * Complex.exp (-2 * Real.pi * inner ℝ ξ x * Complex.I)) =
      fun x ↦ α * (zernikeComplex n k x *
          Complex.exp (-2 * Real.pi * inner ℝ ξ x * Complex.I) +
        ε * (starRingEnd ℂ (zernikeComplex n k x) *
          Complex.exp (-2 * Real.pi * inner ℝ ξ x * Complex.I))) := by
    ext x; rw [hdecomp x]; ring
  rw [hsplit, integral_const_mul, integral_add hi1 hi2, integral_const_mul,
    hconj_int, norm_mul, hα]
  have hb1 := norm_integral_zernikeComplex_mul_cexp_le hkm.1 hkm.2 hξ
  have hb2 := (norm_integral_zernikeComplex_mul_cexp_le hkm.1 hkm.2
    (neg_ne_zero.mpr hξ)).trans_eq (by rw [norm_neg])
  calc Real.sqrt 2 / 2 *
        ‖(∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
            zernikeComplex n k x * Complex.exp (-2 * Real.pi * inner ℝ ξ x * Complex.I)) +
          ε * starRingEnd ℂ (∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
            zernikeComplex n k x * Complex.exp (-2 * Real.pi * inner ℝ (-ξ) x * Complex.I))‖
      ≤ Real.sqrt 2 / 2 * (‖∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
            zernikeComplex n k x * Complex.exp (-2 * Real.pi * inner ℝ ξ x * Complex.I)‖ +
          ‖∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
            zernikeComplex n k x *
              Complex.exp (-2 * Real.pi * inner ℝ (-ξ) x * Complex.I)‖) := by
        gcongr; refine (norm_add_le _ _).trans_eq ?_; rw [norm_mul, hε, one_mul, Complex.norm_conj]
    _ ≤ zernikeNormConst n m * (|Real.besselJ (n + 1) (2 * Real.pi * ‖ξ‖)| / ‖ξ‖) := by
        have hsum := add_le_add hb1 hb2
        calc Real.sqrt 2 / 2 * _ ≤ Real.sqrt 2 / 2 * _ := mul_le_mul_of_nonneg_left hsum
              (by positivity)
          _ = _ := by rw [← hnc]; ring

/-- **Bessel frequency bound** for the 2D Fourier transform of any real Zernike mode `Z_n^m` on
the unit disk: for all `n : ℕ`, `m : ℤ`, and `ξ ≠ 0`,
`‖∫_{B(0, 1)} Z_n^m(x) exp(-2πi ⟨ξ, x⟩) dx‖` is at most
`zernikeNormConst n m * (|J_{n + 1}(2π‖ξ‖)| / ‖ξ‖)`. -/
theorem norm_integral_zernikeDisk_mul_cexp_le (n : ℕ) (m : ℤ)
    {ξ : EuclideanSpace ℝ (Fin 2)} (hξ : ξ ≠ 0) :
    ‖∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
        (zernikeDisk n m x : ℂ) * Complex.exp (-2 * Real.pi * inner ℝ ξ x * Complex.I)‖ ≤
      zernikeNormConst n m * (|Real.besselJ (n + 1) (2 * Real.pi * ‖ξ‖)| / ‖ξ‖) := by
  by_cases h : m.natAbs ≤ n ∧ (n - m.natAbs) % 2 = 0
  · have hsq : ((Real.sqrt 2 / 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ) =
        (1 / 2 : ℂ) := by
      rw [← Complex.ofReal_mul, show (Real.sqrt 2 / 2) * (1 / Real.sqrt 2) = 1 / 2 by
        field_simp [Real.sqrt_ne_zero'.mpr two_pos]]; push_cast; rfl
    have hα : ‖((Real.sqrt 2 / 2 : ℝ) : ℂ)‖ = Real.sqrt 2 / 2 := by
      rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have hconj : ∀ (k : ℕ) (x : EuclideanSpace ℝ (Fin 2)),
        starRingEnd ℂ (((1 / Real.sqrt 2 : ℝ) : ℂ) *
          ((zernikeDisk n (k : ℤ) x : ℂ) + (zernikeDisk n (-(k : ℤ)) x : ℂ) * Complex.I)) =
        ((1 / Real.sqrt 2 : ℝ) : ℂ) *
          ((zernikeDisk n (k : ℤ) x : ℂ) - (zernikeDisk n (-(k : ℤ)) x : ℂ) * Complex.I) :=
      fun k x ↦ by simp [sub_eq_add_neg]
    rcases Int.eq_nat_or_neg m with ⟨k, rfl | rfl⟩
    · rcases Nat.eq_zero_or_pos k with rfl | hk
      · simp_rw [Nat.cast_zero, ← zernikeComplex_zero_eq_disk, zernikeNormConst_zero]
        exact norm_integral_zernikeComplex_mul_cexp_le (by simp) (by simpa using h.2) hξ
      · refine norm_integral_zernikeDisk_of_decomp (by simpa using h) hα norm_one
          (by rw [zernikeNormConst_of_ne_zero n (Int.natCast_ne_zero.mpr hk.ne'),
            Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]; ring)
          (fun x ↦ by
            rw [zernikeComplex_of_pos_eq_disk n hk, one_mul, hconj, ← mul_add, ← mul_assoc, hsq]
            ring) hξ
    · rcases Nat.eq_zero_or_pos k with rfl | hk
      · simp_rw [Nat.cast_zero, neg_zero, ← zernikeComplex_zero_eq_disk, zernikeNormConst_zero]
        exact norm_integral_zernikeComplex_mul_cexp_le (by simp) (by simpa using h.2) hξ
      · have hα' : ‖((Real.sqrt 2 / 2 : ℝ) : ℂ) * (-Complex.I)‖ = Real.sqrt 2 / 2 := by
          rw [norm_mul, hα, norm_neg, Complex.norm_I, mul_one]
        refine norm_integral_zernikeDisk_of_decomp (by simpa using h) hα'
          (by simp : ‖(-1 : ℂ)‖ = 1)
          (by rw [zernikeNormConst_of_ne_zero n (neg_ne_zero.mpr (Int.natCast_ne_zero.mpr hk.ne')),
            Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]; ring)
          (fun x ↦ by
            rw [zernikeComplex_of_pos_eq_disk n hk, hconj, show ((Real.sqrt 2 / 2 : ℝ) : ℂ) *
                  (-Complex.I) * (((1 / Real.sqrt 2 : ℝ) : ℂ) *
                      ((zernikeDisk n (k : ℤ) x : ℂ) +
                      (zernikeDisk n (-(k : ℤ)) x : ℂ) * Complex.I) + (-1 : ℂ) *
                    (((1 / Real.sqrt 2 : ℝ) : ℂ) * ((zernikeDisk n (k : ℤ) x : ℂ) -
                      (zernikeDisk n (-(k : ℤ)) x : ℂ) * Complex.I))) =
                (((Real.sqrt 2 / 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ)) *
                    (-2 * (zernikeDisk n (-(k : ℤ)) x : ℂ) * Complex.I ^ 2) by ring,
              hsq, Complex.I_sq]; ring) hξ
  · simp only [zernikeDisk_of_not h, Complex.ofReal_zero, zero_mul, integral_zero, norm_zero]
    exact mul_nonneg (zernikeNormConst_pos n m).le (div_nonneg (abs_nonneg _) (norm_nonneg ξ))

/-- **Factorial frequency bound** for the 2D Fourier transform of any real Zernike mode `Z_n^m` on
the unit disk: for all `n : ℕ`, `m : ℤ`, and `ξ ≠ 0`,
`‖∫_{B(0, 1)} Z_n^m(x) exp(-2πi ⟨ξ, x⟩) dx‖` is bounded above by
`zernikeNormConst n m * π^(n + 1) * ‖ξ‖^n / (n + 1)!`. -/
theorem norm_integral_zernikeDisk_mul_cexp_le_pow_div_factorial (n : ℕ) (m : ℤ)
    {ξ : EuclideanSpace ℝ (Fin 2)} (hξ : ξ ≠ 0) :
    ‖∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
        (zernikeDisk n m x : ℂ) * Complex.exp (-2 * Real.pi * inner ℝ ξ x * Complex.I)‖ ≤
      zernikeNormConst n m * Real.pi ^ (n + 1) * ‖ξ‖ ^ n / ((n + 1).factorial : ℝ) := by
  have hbes := Real.abs_besselJ_le_div_Gamma (ν := ((n + 1 : ℕ) : ℝ))
    (by linarith [Nat.cast_nonneg (α := ℝ) (n + 1)])
    (mul_pos (mul_pos two_pos Real.pi_pos) (norm_pos_iff.mpr hξ))
  rw [show (2 * Real.pi * ‖ξ‖) / 2 = Real.pi * ‖ξ‖ by ring, Real.rpow_natCast,
    Real.Gamma_nat_eq_factorial] at hbes; push_cast at hbes
  have hdiv : |Real.besselJ (n + 1) (2 * Real.pi * ‖ξ‖)| / ‖ξ‖ ≤
      Real.pi ^ (n + 1) * ‖ξ‖ ^ n / ((n + 1).factorial : ℝ) := by
    rw [div_le_div_iff₀ (norm_pos_iff.mpr hξ) (by positivity)]
    exact (mul_le_mul_of_nonneg_right hbes (by positivity)).trans_eq
      (by rw [div_mul_cancel₀ _ (by positivity), mul_pow, pow_succ ‖ξ‖ n]; ring)
  exact (norm_integral_zernikeDisk_mul_cexp_le n m hξ).trans
    ((mul_le_mul_of_nonneg_left hdiv (zernikeNormConst_pos n m).le).trans_eq (by ring))

/-- **Arbitrary-order polynomial decay** in radial degree `n` on bounded frequency balls
`‖ξ‖ ≤ F` (`F > 0`): for any exponent `p : ℝ`, there exists `C > 0` such that for all
`n : ℕ`, `m : ℤ`, and `0 < ‖ξ‖ ≤ F`,
`‖∫_{B(0, 1)} Z_n^m(x) exp(-2πi ⟨ξ, x⟩) dx‖ ≤ C * (n + 1) ^ (-p)`. -/
theorem exists_norm_integral_zernikeDisk_mul_cexp_le_rpow {F : ℝ} (hF : 0 < F) (p : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (m : ℤ) {ξ : EuclideanSpace ℝ (Fin 2)},
      ξ ≠ 0 → ‖ξ‖ ≤ F →
      ‖∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
          (zernikeDisk n m x : ℂ) * Complex.exp (-2 * Real.pi * inner ℝ ξ x * Complex.I)‖ ≤
        C * ((n : ℝ) + 1) ^ (-p) := by
  let k : ℕ := Nat.ceil (max p 0) + 1
  have hk_ge : p + 1 ≤ (k : ℝ) := by
    have := Nat.le_ceil (max p 0); have := le_max_left p 0
    simp only [k, Nat.cast_add, Nat.cast_one]; linarith
  let A : ℝ := (2 : ℝ) ^ k * (Real.pi * F) + 1
  have hpow2_nat : ∀ n : ℕ, n + 1 ≤ 2 ^ (n + 1) := fun n ↦ by
    induction n with
    | zero => decide
    | succ n ih =>
      linarith [Nat.one_le_two_pow (n := n + 1), show 2 ^ (n + 2) = 2 * 2 ^ (n + 1) by ring]
  refine ⟨Real.sqrt 2 * Real.pi * (2 : ℝ) ^ k * Real.exp A,
    by positivity, fun n m ξ hξ hξF ↦ ?_⟩
  have h1n : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hnc_le : zernikeNormConst n m ≤ Real.sqrt 2 * ((n : ℝ) + 1) := by
    rw [zernikeNormConst_def]
    calc Real.sqrt (if m = 0 then (n : ℝ) + 1 else 2 * ((n : ℝ) + 1))
        ≤ Real.sqrt (2 * ((n : ℝ) + 1)) := Real.sqrt_le_sqrt (by split_ifs <;> linarith)
      _ = Real.sqrt 2 * Real.sqrt ((n : ℝ) + 1) := Real.sqrt_mul (by norm_num) _
      _ ≤ Real.sqrt 2 * ((n : ℝ) + 1) := by
          gcongr; exact (Real.sqrt_le_sqrt (by nlinarith)).trans_eq (Real.sqrt_sq hn_pos.le)
  have hnk_le : ((n : ℝ) + 1) ^ k ≤ (2 : ℝ) ^ k * ((2 : ℝ) ^ k) ^ n := by
    rw [← pow_mul, ← pow_add, show k + k * n = (n + 1) * k by ring, pow_mul]
    exact_mod_cast Nat.pow_le_pow_left (hpow2_nat n) k
  have hpow_A : ((2 : ℝ) ^ k * (Real.pi * ‖ξ‖)) ^ n ≤ A ^ (n + 1) :=
    (pow_le_pow_left₀ (by positivity)
      ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hξF Real.pi_pos.le)
        (by positivity)).trans (le_add_of_nonneg_right zero_le_one)) n).trans
      (pow_le_pow_right₀ (le_add_of_nonneg_left (by positivity)) (Nat.le_succ n))
  have hexp_term : A ^ (n + 1) / ((n + 1).factorial : ℝ) ≤ Real.exp A := by
    have hexp : HasSum (fun j : ℕ ↦ A ^ j / (j.factorial : ℝ)) (Real.exp A) := by
      simpa [Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp A
    exact (hexp.summable.le_tsum (n + 1) (fun j _ ↦ by positivity)).trans_eq hexp.tsum_eq
  have hnc_rpow : zernikeNormConst n m * ((n : ℝ) + 1) ^ p ≤
      Real.sqrt 2 * ((2 : ℝ) ^ k * ((2 : ℝ) ^ k) ^ n) :=
    calc zernikeNormConst n m * ((n : ℝ) + 1) ^ p
        ≤ (Real.sqrt 2 * ((n : ℝ) + 1)) * ((n : ℝ) + 1) ^ p :=
          mul_le_mul_of_nonneg_right hnc_le (by positivity)
      _ = Real.sqrt 2 * (((n : ℝ) + 1) ^ (1 : ℝ) * ((n : ℝ) + 1) ^ p) := by
          rw [Real.rpow_one]; ring
      _ = Real.sqrt 2 * ((n : ℝ) + 1) ^ (p + 1) := by
          rw [← Real.rpow_add hn_pos, add_comm 1 p]
      _ ≤ Real.sqrt 2 * ((n : ℝ) + 1) ^ k := mul_le_mul_of_nonneg_left
          ((Real.rpow_le_rpow_of_exponent_le h1n hk_ge).trans_eq (Real.rpow_natCast _ k))
          (by positivity)
      _ ≤ Real.sqrt 2 * ((2 : ℝ) ^ k * ((2 : ℝ) ^ k) ^ n) :=
          mul_le_mul_of_nonneg_left hnk_le (by positivity)
  rw [Real.rpow_neg hn_pos.le, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos hn_pos p)]
  calc ‖∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
          (zernikeDisk n m x : ℂ) * Complex.exp (-2 * Real.pi * inner ℝ ξ x * Complex.I)‖ *
        ((n : ℝ) + 1) ^ p
      ≤ Real.pi * (zernikeNormConst n m * ((n : ℝ) + 1) ^ p) *
          ((Real.pi * ‖ξ‖) ^ n / ((n + 1).factorial : ℝ)) :=
        (mul_le_mul_of_nonneg_right
          (norm_integral_zernikeDisk_mul_cexp_le_pow_div_factorial n m hξ)
          (by positivity)).trans_eq (by rw [pow_succ Real.pi n, mul_pow Real.pi ‖ξ‖ n]; ring)
    _ ≤ Real.sqrt 2 * Real.pi * (2 : ℝ) ^ k *
          (((2 : ℝ) ^ k * (Real.pi * ‖ξ‖)) ^ n / ((n + 1).factorial : ℝ)) :=
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hnc_rpow Real.pi_pos.le)
          (by positivity)).trans_eq (by rw [mul_pow ((2 : ℝ) ^ k) (Real.pi * ‖ξ‖) n]; ring)
    _ ≤ Real.sqrt 2 * Real.pi * (2 : ℝ) ^ k * Real.exp A :=
        mul_le_mul_of_nonneg_left
          ((div_le_div_of_nonneg_right hpow_A (by positivity)).trans hexp_term) (by positivity)

end FourierTransform2D

/-! ### 5. Concrete Positive and Sharpness Witnesses -/
section Witnesses

/-- **Concrete radial sup-norm attainment and domain sharpness witness**: for defocus
`R_2^0(r) = 2 r^2 - 1`, `|R_2^0(0)| = 1` and `|R_2^0(1)| = 1` attain the uniform sup-norm bound,
while at `r = 2 ∉ [0, 1]` one has `|R_2^0(2)| = 7 > 1`. -/
example :
    |(zernikeRadial 2 0).eval 0| = 1 ∧ |(zernikeRadial 2 0).eval 1| = 1 ∧
      ¬(|(zernikeRadial 2 0).eval 2| ≤ 1) := by rw [zernikeRadial_two_zero]; norm_num

/-- **Concrete 2D Zernike--Hankel Fourier transform and `ξ ≠ 0` sharpness witness**: for piston
`Z_0^0 ≡ 1` on `Metric.ball 0 1`, at `ξ = ((2π)⁻¹, 0) ≠ 0` the Fourier integral equals
`2π J_1(1)`, whereas at `ξ = 0` it equals `π` (while the right-hand side of
`integral_zernikeDisk_zero_mul_cexp` totalizes to `0` at `ξ = 0`). -/
example :
    let ξ : EuclideanSpace ℝ (Fin 2) := !₂[(2 * Real.pi)⁻¹, 0]
    ξ ≠ 0 ∧
      ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
          (zernikeDisk 0 0 x : ℂ) * Complex.exp (-2 * Real.pi * inner ℝ ξ x * Complex.I) =
        2 * Real.pi * (Real.besselJ 1 1 : ℂ) ∧
      ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
          (zernikeDisk 0 0 x : ℂ) *
            Complex.exp (-2 * Real.pi * inner ℝ (0 : EuclideanSpace ℝ (Fin 2)) x * Complex.I) =
        (Real.pi : ℂ) := by
  dsimp only; set ξ : EuclideanSpace ℝ (Fin 2) := !₂[(2 * Real.pi)⁻¹, 0]
  have hξ_ne : ξ ≠ 0 := fun h0 ↦ by
    have h00 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h0; simp [ξ] at h00
  refine ⟨hξ_ne, ?_, ?_⟩
  · rw [integral_zernikeDisk_zero_mul_cexp (by decide) hξ_ne,
      show ‖ξ‖ = (2 * Real.pi)⁻¹ by
        rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp [ξ, Real.pi_pos.le],
      mul_inv_cancel₀ (mul_ne_zero two_ne_zero Real.pi_ne_zero)]
    simp only [Nat.zero_div, pow_zero, one_mul, Nat.cast_zero, zero_add, Real.sqrt_one,
      Complex.ofReal_one, Complex.ofReal_inv, Complex.ofReal_mul, Complex.ofReal_ofNat,
      div_inv_eq_mul]; ring
  · rw [show (fun x : EuclideanSpace ℝ (Fin 2) ↦ (zernikeDisk 0 0 x : ℂ) *
        Complex.exp (-2 * Real.pi * inner ℝ (0 : EuclideanSpace ℝ (Fin 2)) x * Complex.I)) =
        fun x ↦ ((zernikeDisk 0 0 x : ℝ) : ℂ) from by ext x; simp, integral_complex_ofReal]
    have h1 := congrArg (Real.pi * ·) zernikeDisk_zero_zero_pupil_mean_ne_zero.1
    rw [← mul_assoc, mul_one_div_cancel Real.pi_ne_zero, one_mul, mul_one] at h1; rw [h1]

end Witnesses
end Polynomial
end

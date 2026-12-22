module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.RingTheory.Polynomial.ShiftedLegendre

import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Algebra.Polynomial.Taylor
import TauCeti.Analysis.Calculus.Deriv.Polynomial

/-!
# Two-Point Hermite Interpolation, Piecewise Cubic Splines, and Shifted Legendre Basis

This module develops arbitrary-order two-point Hermite polynomial interpolation on $[0, 1]$ and on
scaled intervals $[0, h]$ ($h \ne 0$) with values in a real normed vector space $E$, proves scalar
polynomial unisolvency for degree at most $2n - 1$, specializes the theory to cubic Hermite panel
interpolation and globally $C^1$ piecewise cubic Hermite splines across uniform meshes, and
establishes $L^2([0, h])$ orthogonality of interval-scaled shifted Legendre polynomials.

## Main declarations

* `Polynomial.unitHermiteBasis`, `Polynomial.unitHermiteBasisRight`: left and signed reflected right
  Hermite cardinal polynomials on $[0, 1]$, with low-order formulas (`n = 1, 2`), degree bounds
  `≤ 2 * n - 1` for `1 ≤ n`, and endpoint jet Kronecker delta identities
  (`Polynomial.iteratedDeriv_eval_unitHermiteBasis_zero`,
  `Polynomial.iteratedDeriv_eval_unitHermiteBasis_one`,
  `Polynomial.iteratedDeriv_eval_unitHermiteBasisRight_zero`,
  `Polynomial.iteratedDeriv_eval_unitHermiteBasisRight_one`,
  `Polynomial.iteratedDeriv_eval_unitHermiteBasis_one_sub_one`).
* `NumericalAnalysis.hermiteBasisLeft`, `NumericalAnalysis.hermiteBasisRight`,
  `NumericalAnalysis.twoPointHermiteInterp`: scaled basis functions and vector-valued interpolants
  on $[0, h]$ ($h \ne 0$), with smoothness, reflection identity
  (`NumericalAnalysis.hermiteBasisRight_eq_sign_mul_left`), exact endpoint jet reproduction
  (`NumericalAnalysis.iteratedDeriv_twoPointHermiteInterp_zero`,
  `NumericalAnalysis.iteratedDeriv_twoPointHermiteInterp_right`), linear reduction at `n = 1`, and
  scalar polynomial unisolvency
  (`NumericalAnalysis.eq_zero_of_natDegree_le_of_iteratedDeriv_eq_zero`,
  `NumericalAnalysis.existsUnique_twoPointHermitePoly`).
* `NumericalAnalysis.cubicHermiteN1`, `NumericalAnalysis.cubicHermiteN2`,
  `NumericalAnalysis.cubicHermiteN3`, `NumericalAnalysis.cubicHermiteN4`,
  `NumericalAnalysis.panelCubicHermite`: cubic Hermite shape functions and panel interpolant on
  $[0, h]$, bridged to `n = 2` (`NumericalAnalysis.panelCubicHermite_eq_twoPointHermiteInterp`),
  with partition of unity, affine reproduction, endpoint `@[simp]` lemmas, and derivative formulas.
* `NumericalAnalysis.uniformHermiteSpline`: uniform-grid $N$-panel piecewise cubic Hermite spline
  on $[t_0, t_0 + N h]$ ($h > 0$), with closed-panel agreement, global $C^1$ regularity
  (`NumericalAnalysis.contDiffOn_uniformHermiteSpline`), and nodal value and velocity matching
  (`NumericalAnalysis.uniformHermiteSpline_node`,
  `NumericalAnalysis.derivWithin_uniformHermiteSpline_node`).
* `NumericalAnalysis.intervalShiftedLegendre`: interval-scaled shifted Legendre polynomials on
  $[0, h]$ built from `Polynomial.shiftedLegendre`, with low-order formulas, reflection symmetry,
  and exact $L^2(0..h)$ orthogonality (`NumericalAnalysis.integral_intervalShiftedLegendre_mul`).
* `NumericalAnalysis.panelCubicHermite_poly_reproduce`,
  `NumericalAnalysis.quartic_bubble_cubicHermite_error_pos`,
  `NumericalAnalysis.deriv_hermiteBasisRight_vs_reflected_left_two_one`,
  `NumericalAnalysis.integral_intervalShiftedLegendre_sq_pos`: exactness and sharpness witnesses.

## References

* Harsh Sharma, Mayuresh Patil, Craig Woolsey, *Hermite-based, One-step, Variational and
  Galerkin Time Integrators for Mechanical Systems*, arXiv:2201.07327 (2022) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

open scoped Polynomial ContDiff

/-! ### Part 1: Unit-Interval Two-Point Hermite Basis Polynomials -/

namespace Polynomial

/-- Canonical left unit-interval two-point Hermite cardinal polynomial of multiplicity `n` and
derivative order `j`:
`H_{n, j}^{unit}(X) = (j!)⁻¹ * X ^ j * (1 - X) ^ n * ∑_{s < n - j} choose(n + s - 1, s) * X ^ s`. -/
noncomputable def unitHermiteBasis (n j : ℕ) : ℝ[X] :=
  C ((Nat.factorial j : ℝ)⁻¹) * X ^ j * (1 - X) ^ n *
    ∑ s ∈ Finset.range (n - j), C (Nat.choose (n + s - 1) s : ℝ) * X ^ s

/-- Explicit formula for `Polynomial.unitHermiteBasis`. -/
theorem unitHermiteBasis_def (n j : ℕ) :
    unitHermiteBasis n j =
      C ((Nat.factorial j : ℝ)⁻¹) * X ^ j * (1 - X) ^ n *
        ∑ s ∈ Finset.range (n - j), C (Nat.choose (n + s - 1) s : ℝ) * X ^ s := rfl

/-- Canonical right unit-interval two-point Hermite cardinal polynomial of multiplicity `n` and
derivative order `j`, defined by `(-1) ^ j * (unitHermiteBasis n j).comp (1 - X)`. -/
noncomputable def unitHermiteBasisRight (n j : ℕ) : ℝ[X] :=
  (-1 : ℝ[X]) ^ j * (unitHermiteBasis n j).comp (1 - X)

/-- Explicit formula for `Polynomial.unitHermiteBasisRight`. -/
theorem unitHermiteBasisRight_def (n j : ℕ) :
    unitHermiteBasisRight n j = (-1 : ℝ[X]) ^ j * (unitHermiteBasis n j).comp (1 - X) := rfl

@[simp, grind =]
theorem eval_unitHermiteBasisRight (n j : ℕ) (u : ℝ) :
    (unitHermiteBasisRight n j).eval u = (-1 : ℝ) ^ j * (unitHermiteBasis n j).eval (1 - u) := by
  simp [unitHermiteBasisRight_def, eval_comp]

/-- Whenever `n ≤ j`, `unitHermiteBasis n j` vanishes identically. -/
@[simp, grind =]
theorem unitHermiteBasis_of_le {n j : ℕ} (h : n ≤ j) : unitHermiteBasis n j = 0 := by
  simp [unitHermiteBasis_def, Nat.sub_eq_zero_of_le h]

/-- Whenever `n ≤ j`, `unitHermiteBasisRight n j` vanishes identically. -/
@[simp, grind =]
theorem unitHermiteBasisRight_of_le {n j : ℕ} (h : n ≤ j) : unitHermiteBasisRight n j = 0 := by
  simp [unitHermiteBasisRight_def, unitHermiteBasis_of_le h]

/-- Linear left Hermite basis polynomial (`n = 1, j = 0`): `1 - X`. -/
@[simp, grind =]
theorem unitHermiteBasis_one_zero : unitHermiteBasis 1 0 = 1 - X := by
  simp [unitHermiteBasis_def]

/-- Linear right Hermite basis polynomial (`n = 1, j = 0`): `X`. -/
@[simp, grind =]
theorem unitHermiteBasisRight_one_zero : unitHermiteBasisRight 1 0 = X := by
  rw [unitHermiteBasisRight_def, unitHermiteBasis_one_zero]; simp [sub_comp, X_comp]

/-- Explicit cubic left value Hermite basis (`n = 2, j = 0`): `2 * X ^ 3 - 3 * X ^ 2 + 1`. -/
theorem unitHermiteBasis_two_zero : unitHermiteBasis 2 0 = 2 * X ^ 3 - 3 * X ^ 2 + 1 := by
  rw [unitHermiteBasis_def]
  simp only [Nat.sub_zero, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  norm_num [C_ofNat]; ring

/-- Explicit cubic left derivative Hermite basis (`n = 2, j = 1`): `X ^ 3 - 2 * X ^ 2 + X`. -/
theorem unitHermiteBasis_two_one : unitHermiteBasis 2 1 = X ^ 3 - 2 * X ^ 2 + X := by
  rw [unitHermiteBasis_def]
  simp only [show 2 - 1 = 1 from rfl, Finset.range_one, Finset.sum_singleton]
  norm_num; ring

/-- Explicit cubic right value Hermite basis (`n = 2, j = 0`): `-2 * X ^ 3 + 3 * X ^ 2`. -/
theorem unitHermiteBasisRight_two_zero : unitHermiteBasisRight 2 0 = -2 * X ^ 3 + 3 * X ^ 2 := by
  rw [unitHermiteBasisRight_def, unitHermiteBasis_two_zero]
  simp only [pow_zero, one_mul, add_comp, sub_comp, mul_comp, pow_comp, X_comp, one_comp,
    ofNat_comp]
  ring

/-- Explicit cubic right derivative Hermite basis (`n = 2, j = 1`): `X ^ 3 - X ^ 2`. -/
theorem unitHermiteBasisRight_two_one : unitHermiteBasisRight 2 1 = X ^ 3 - X ^ 2 := by
  rw [unitHermiteBasisRight_def, unitHermiteBasis_two_one]
  simp only [pow_one, add_comp, sub_comp, mul_comp, pow_comp, X_comp, ofNat_comp]; ring

/-- Reflection identity for `n = 2, j = 1`: `(unitHermiteBasis 2 1).comp (1 - X)` equals
`-(X ^ 3 - X ^ 2) = -unitHermiteBasisRight 2 1`. -/
theorem unitHermiteBasis_two_one_comp_one_sub :
    (unitHermiteBasis 2 1).comp (1 - X) = -unitHermiteBasisRight 2 1 := by
  rw [unitHermiteBasisRight_two_one, unitHermiteBasis_two_one]
  simp only [add_comp, sub_comp, mul_comp, pow_comp, X_comp, ofNat_comp]; ring

private noncomputable def binomTruncPoly (n m : ℕ) : ℝ[X] :=
  ∑ s ∈ Finset.range m, C (Nat.choose (n + s - 1) s : ℝ) * X ^ s

private theorem natDegree_one_sub_X_le : (1 - X : ℝ[X]).natDegree ≤ 1 := by
  rw [sub_eq_add_neg]; exact natDegree_add_le_of_degree_le (by simp) (by simp)

private theorem natDegree_binomTruncPoly_le (n m : ℕ) :
    (binomTruncPoly n m).natDegree ≤ m - 1 :=
  natDegree_sum_le_of_forall_le _ _ fun s hs ↦
    (natDegree_C_mul_X_pow_le _ s).trans (by have := Finset.mem_range.mp hs; omega)

/-- Degree bound for `unitHermiteBasis`: for `1 ≤ n`,
`(unitHermiteBasis n j).natDegree ≤ 2 * n - 1`. -/
theorem natDegree_unitHermiteBasis_le {n : ℕ} (hn : 1 ≤ n) (j : ℕ) :
    (unitHermiteBasis n j).natDegree ≤ 2 * n - 1 := by
  rcases le_or_gt n j with hle | hlt
  · rw [unitHermiteBasis_of_le hle, natDegree_zero]
    exact Nat.le_sub_one_of_lt (Nat.mul_pos Nat.zero_lt_two hn)
  · change (C ((Nat.factorial j : ℝ)⁻¹) * X ^ j * (1 - X) ^ n *
        binomTruncPoly n (n - j)).natDegree ≤ 2 * n - 1
    have h2 : ((1 - X : ℝ[X]) ^ n).natDegree ≤ n :=
      natDegree_pow_le.trans (Nat.mul_le_mul_left n natDegree_one_sub_X_le |>.trans_eq (mul_one n))
    have h12 : (C ((Nat.factorial j : ℝ)⁻¹) * X ^ j * (1 - X) ^ n).natDegree ≤ j + n :=
      natDegree_mul_le.trans (Nat.add_le_add (natDegree_C_mul_X_pow_le _ j) h2)
    exact natDegree_mul_le.trans
      (Nat.add_le_add h12 (natDegree_binomTruncPoly_le n (n - j)) |>.trans (by omega))

/-- Degree bound for `unitHermiteBasisRight`: for `1 ≤ n`,
`(unitHermiteBasisRight n j).natDegree ≤ 2 * n - 1`. -/
theorem natDegree_unitHermiteBasisRight_le {n : ℕ} (hn : 1 ≤ n) (j : ℕ) :
    (unitHermiteBasisRight n j).natDegree ≤ 2 * n - 1 := by
  rw [unitHermiteBasisRight_def]
  have hneg : ((-1 : ℝ[X]) ^ j).natDegree = 0 := by rw [← C_1, ← C_neg, ← C_pow, natDegree_C]
  refine natDegree_mul_le.trans ?_
  rw [hneg, zero_add]
  exact natDegree_comp_le.trans (Nat.mul_le_mul (natDegree_unitHermiteBasis_le hn j)
    natDegree_one_sub_X_le |>.trans_eq (mul_one _))

private theorem one_sub_X_mul_binomTruncPoly_succ (n : ℕ) {m : ℕ} (hm : 1 ≤ m) :
    (1 - X) * binomTruncPoly (n + 1) m =
      binomTruncPoly n m - C (Nat.choose (n + m - 1) (m - 1) : ℝ) * X ^ m := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  unfold binomTruncPoly
  rw [sub_mul, one_mul, Finset.mul_sum]
  have hX : ∑ s ∈ Finset.range (k + 1), X * (C (Nat.choose (n + 1 + s - 1) s : ℝ) * X ^ s) =
      ∑ s ∈ Finset.range (k + 1), C (Nat.choose (n + s) s : ℝ) * X ^ (s + 1) :=
    Finset.sum_congr rfl fun s _ ↦ by rw [show n + 1 + s - 1 = n + s by omega]; ring
  rw [hX, Finset.sum_range_succ' _ k, Finset.sum_range_succ _ k,
    Finset.sum_range_succ' (fun s ↦ C (Nat.choose (n + s - 1) s : ℝ) * X ^ s) k]
  simp only [Nat.add_zero, Nat.choose_zero_right, Nat.cast_one, C_1, pow_zero, mul_one,
    Nat.add_sub_cancel]
  have hmid : ∑ i ∈ Finset.range k,
      C (Nat.choose (n + 1 + (i + 1) - 1) (i + 1) : ℝ) * X ^ (i + 1) -
        ∑ s ∈ Finset.range k, C (Nat.choose (n + s) s : ℝ) * X ^ (s + 1) =
          ∑ i ∈ Finset.range k, C (Nat.choose (n + (i + 1) - 1) (i + 1) : ℝ) * X ^ (i + 1) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [show n + 1 + (i + 1) - 1 = (n + i) + 1 by omega, Nat.choose_succ_succ,
      show n + (i + 1) - 1 = n + i by omega, Nat.cast_add, C_add]; ring
  rw [show n + (k + 1) - 1 = n + k by omega]; linear_combination hmid

private theorem X_pow_dvd_one_sub_X_pow_mul_binomTruncPoly_sub_one (n : ℕ) {m : ℕ} (hm : 1 ≤ m) :
    X ^ m ∣ (1 - X) ^ n * binomTruncPoly n m - 1 := by
  induction n with
  | zero =>
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    rw [pow_zero, one_mul, binomTruncPoly, Finset.sum_range_succ',
      Finset.sum_eq_zero fun _ _ ↦ by simp]
    simp
  | succ n ih =>
    have hstep : (1 - X) ^ (n + 1) * binomTruncPoly (n + 1) m - 1 =
        ((1 - X) ^ n * binomTruncPoly n m - 1) -
          C (Nat.choose (n + m - 1) (m - 1) : ℝ) * (1 - X) ^ n * X ^ m := by
      calc (1 - X) ^ (n + 1) * binomTruncPoly (n + 1) m - 1
          = (1 - X) ^ n * ((1 - X) * binomTruncPoly (n + 1) m) - 1 := by ring
        _ = ((1 - X) ^ n * binomTruncPoly n m - 1) -
              C (Nat.choose (n + m - 1) (m - 1) : ℝ) * (1 - X) ^ n * X ^ m := by
            rw [one_sub_X_mul_binomTruncPoly_succ n hm]; ring
    rw [hstep]; exact dvd_sub ih (dvd_mul_left (X ^ m) _)

/-- Left-endpoint Taylor congruence for `unitHermiteBasis`: for `j < n`, `X ^ n` divides
`unitHermiteBasis n j - C ((j !)⁻¹) * X ^ j`. -/
theorem X_pow_dvd_unitHermiteBasis_sub {n j : ℕ} (hj : j < n) :
    X ^ n ∣ unitHermiteBasis n j - C ((Nat.factorial j : ℝ)⁻¹) * X ^ j := by
  obtain ⟨Q, hQ⟩ := X_pow_dvd_one_sub_X_pow_mul_binomTruncPoly_sub_one n (m := n - j) (by omega)
  refine ⟨C ((Nat.factorial j : ℝ)⁻¹) * Q, ?_⟩
  have hdef : unitHermiteBasis n j =
      C ((Nat.factorial j : ℝ)⁻¹) * X ^ j * ((1 - X) ^ n * binomTruncPoly n (n - j)) := by
    rw [unitHermiteBasis_def, binomTruncPoly]; ring
  calc unitHermiteBasis n j - C ((Nat.factorial j : ℝ)⁻¹) * X ^ j
      = C ((Nat.factorial j : ℝ)⁻¹) * X ^ j * (X ^ (n - j) * Q) := by rw [hdef, ← hQ]; ring
    _ = X ^ n * (C ((Nat.factorial j : ℝ)⁻¹) * Q) := by
        rw [show C ((Nat.factorial j : ℝ)⁻¹) * X ^ j * (X ^ (n - j) * Q) =
          (X ^ j * X ^ (n - j)) * (C ((Nat.factorial j : ℝ)⁻¹) * Q) by ring,
          ← pow_add, Nat.add_sub_of_le hj.le]

/-- Right-endpoint divisibility for `unitHermiteBasis`: `(1 - X) ^ n` divides
`unitHermiteBasis n j`. -/
theorem one_sub_X_pow_dvd_unitHermiteBasis (n j : ℕ) :
    (1 - X) ^ n ∣ unitHermiteBasis n j :=
  ⟨C ((Nat.factorial j : ℝ)⁻¹) * X ^ j *
    ∑ s ∈ Finset.range (n - j), C (Nat.choose (n + s - 1) s : ℝ) * X ^ s,
    by rw [unitHermiteBasis_def]; ring⟩

private theorem iteratedDeriv_eval_eq_zero_of_X_sub_C_pow_dvd {P : ℝ[X]} {c : ℝ} {n k : ℕ}
    (hdvd : (X - C c) ^ n ∣ P) (hk : k < n) :
    iteratedDeriv k (fun u : ℝ ↦ P.eval u) c = 0 := by
  rw [Polynomial.iteratedDeriv_eq_factorial_mul_eval_hasseDeriv,
    (Polynomial.X_sub_C_pow_dvd_iff_forall_eval_hasseDeriv_eq_zero.mp hdvd) k hk, mul_zero]

/-- Smoothness of real polynomial evaluation `u ↦ P.eval u` of arbitrary order `m`. -/
theorem contDiff_eval_real (P : ℝ[X]) (m : ℕ∞ω) : ContDiff ℝ m (fun u : ℝ ↦ P.eval u) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => simpa only [eval_add] using hp.add hq
  | monomial k a =>
    have hpow : ContDiff ℝ m (fun u : ℝ ↦ u ^ k) := contDiff_id.pow k
    simpa only [eval_monomial] using contDiff_const.mul hpow

/-- **Left-endpoint arbitrary-order jet cardinality on `[0, 1]`**: for `j < n` and `k < n`,
`iteratedDeriv k (fun u ↦ (unitHermiteBasis n j).eval u) 0 = if k = j then 1 else 0`. -/
theorem iteratedDeriv_eval_unitHermiteBasis_zero {n j k : ℕ} (hj : j < n) (hk : k < n) :
    iteratedDeriv k (fun u : ℝ ↦ (unitHermiteBasis n j).eval u) 0 =
      if k = j then 1 else 0 := by
  set R : ℝ[X] := unitHermiteBasis n j - C ((Nat.factorial j : ℝ)⁻¹) * X ^ j
  have hdvd : (X - C (0 : ℝ)) ^ n ∣ R := by simpa using X_pow_dvd_unitHermiteBasis_sub hj
  have hR0 := iteratedDeriv_eval_eq_zero_of_X_sub_C_pow_dvd hdvd hk
  have hdecomp : (fun u : ℝ ↦ (unitHermiteBasis n j).eval u) =
      (fun u : ℝ ↦ R.eval u) + fun u : ℝ ↦ (Nat.factorial j : ℝ)⁻¹ * u ^ j := by
    ext u; simp [R]
  have hM : ContDiffAt ℝ k (fun u : ℝ ↦ (Nat.factorial j : ℝ)⁻¹ * u ^ j) 0 :=
    (contDiff_const.mul (contDiff_id.pow j : ContDiff ℝ k fun u : ℝ ↦ u ^ j)).contDiffAt
  have hadd := iteratedDeriv_add (x := (0 : ℝ)) (n := k) (contDiff_eval_real R k).contDiffAt hM
  rw [hdecomp, hadd, hR0, zero_add]
  change iteratedDeriv k (fun u : ℝ ↦ (Nat.factorial j : ℝ)⁻¹ * u ^ j) 0 = _
  rw [iteratedDeriv_const_mul_field, iteratedDeriv_fun_pow_zero]
  by_cases hkj : k = j
  · subst hkj; simp [Nat.cast_ne_zero.mpr k.factorial_ne_zero]
  · simp [hkj]

/-- **Right-endpoint vanishing of `unitHermiteBasis` on `[0, 1]`**: for all `k < n`,
`iteratedDeriv k (fun u ↦ (unitHermiteBasis n j).eval u) 1 = 0`. -/
theorem iteratedDeriv_eval_unitHermiteBasis_one {n : ℕ} (j : ℕ) {k : ℕ} (hk : k < n) :
    iteratedDeriv k (fun u : ℝ ↦ (unitHermiteBasis n j).eval u) 1 = 0 := by
  obtain ⟨Q, hQ⟩ := one_sub_X_pow_dvd_unitHermiteBasis n j
  refine iteratedDeriv_eval_eq_zero_of_X_sub_C_pow_dvd ⟨(-1 : ℝ[X]) ^ n * Q, ?_⟩ hk
  rw [hQ, ← mul_assoc, ← mul_pow]; congr 2; simp only [C_1]; ring

/-- **Reflected unit-interval basis jet formula at `1`**: for `j < n` and `k < n`,
`iteratedDeriv k (fun u ↦ (unitHermiteBasis n j).eval (1 - u)) 1 =
if k = j then (-1 : ℝ) ^ j else 0`. -/
theorem iteratedDeriv_eval_unitHermiteBasis_one_sub_one {n j k : ℕ} (hj : j < n) (hk : k < n) :
    iteratedDeriv k (fun u : ℝ ↦ (unitHermiteBasis n j).eval (1 - u)) 1 =
      if k = j then (-1 : ℝ) ^ j else 0 := by
  rw [congrFun (iteratedDeriv_comp_const_sub k (fun u : ℝ ↦ (unitHermiteBasis n j).eval u) 1) 1,
    sub_self, smul_eq_mul, iteratedDeriv_eval_unitHermiteBasis_zero hj hk]
  by_cases hkj : k = j <;> simp [hkj]

/-- **Left-endpoint vanishing of `unitHermiteBasisRight` on `[0, 1]`**: for all `k < n`,
`iteratedDeriv k (fun u ↦ (unitHermiteBasisRight n j).eval u) 0 = 0`. -/
theorem iteratedDeriv_eval_unitHermiteBasisRight_zero {n : ℕ} (j : ℕ) {k : ℕ} (hk : k < n) :
    iteratedDeriv k (fun u : ℝ ↦ (unitHermiteBasisRight n j).eval u) 0 = 0 := by
  simp_rw [eval_unitHermiteBasisRight]
  rw [iteratedDeriv_const_mul_field,
    congrFun (iteratedDeriv_comp_const_sub k (fun u : ℝ ↦ (unitHermiteBasis n j).eval u) 1) 0,
    sub_zero, smul_eq_mul, iteratedDeriv_eval_unitHermiteBasis_one j hk, mul_zero, mul_zero]

/-- **Right-endpoint arbitrary-order jet cardinality of `unitHermiteBasisRight` on `[0, 1]`**:
for `j < n` and `k < n`,
`iteratedDeriv k (fun u ↦ (unitHermiteBasisRight n j).eval u) 1 = if k = j then 1 else 0`. -/
theorem iteratedDeriv_eval_unitHermiteBasisRight_one {n j k : ℕ} (hj : j < n) (hk : k < n) :
    iteratedDeriv k (fun u : ℝ ↦ (unitHermiteBasisRight n j).eval u) 1 =
      if k = j then 1 else 0 := by
  simp_rw [eval_unitHermiteBasisRight]
  rw [iteratedDeriv_const_mul_field, iteratedDeriv_eval_unitHermiteBasis_one_sub_one hj hk]
  by_cases hkj : k = j
  · subst hkj; simp [← pow_add, ← two_mul, pow_mul]
  · simp [hkj]

end Polynomial

/-! ### Part 2: Scaled Interval `[0, h]` Two-Point Hermite Interpolation, Unisolvency & Gluing -/

namespace NumericalAnalysis

open scoped Polynomial

/-- Scaled left Hermite basis function on `[0, h]`:
`hermiteBasisLeft n j h t = h ^ j * (Polynomial.unitHermiteBasis n j).eval (t / h)`. -/
noncomputable def hermiteBasisLeft (n j : ℕ) (h t : ℝ) : ℝ :=
  h ^ j * (Polynomial.unitHermiteBasis n j).eval (t / h)

theorem hermiteBasisLeft_def (n j : ℕ) (h t : ℝ) :
    hermiteBasisLeft n j h t = h ^ j * (Polynomial.unitHermiteBasis n j).eval (t / h) := rfl

/-- Scaled signed right Hermite basis function on `[0, h]`:
`(-1) ^ j * h ^ j * (Polynomial.unitHermiteBasis n j).eval ((h - t) / h)`. -/
noncomputable def hermiteBasisRight (n j : ℕ) (h t : ℝ) : ℝ :=
  (-1 : ℝ) ^ j * h ^ j * (Polynomial.unitHermiteBasis n j).eval ((h - t) / h)

theorem hermiteBasisRight_def (n j : ℕ) (h t : ℝ) :
    hermiteBasisRight n j h t =
      (-1 : ℝ) ^ j * h ^ j * (Polynomial.unitHermiteBasis n j).eval ((h - t) / h) := rfl

/-- Reflection relation between `hermiteBasisRight` and `hermiteBasisLeft`:
`hermiteBasisRight n j h t = (-1) ^ j * hermiteBasisLeft n j h (h - t)`. -/
theorem hermiteBasisRight_eq_sign_mul_left (n j : ℕ) (h t : ℝ) :
    hermiteBasisRight n j h t = (-1 : ℝ) ^ j * hermiteBasisLeft n j h (h - t) := by
  rw [hermiteBasisRight_def, hermiteBasisLeft_def, mul_assoc]

/-- For `h ≠ 0`, `hermiteBasisRight n j h t` equals `h ^ j` times
`(Polynomial.unitHermiteBasisRight n j).eval (t / h)`. -/
theorem hermiteBasisRight_eq_eval_unitHermiteBasisRight (n j : ℕ) {h : ℝ} (hh : h ≠ 0) (t : ℝ) :
    hermiteBasisRight n j h t =
      h ^ j * (Polynomial.unitHermiteBasisRight n j).eval (t / h) := by
  rw [hermiteBasisRight_def, Polynomial.eval_unitHermiteBasisRight,
    show (h - t) / h = 1 - t / h by field_simp [hh]]; ring

/-- Smoothness (`ContDiff ℝ ⊤`) of `hermiteBasisLeft n j h`. -/
theorem contDiff_hermiteBasisLeft (n j : ℕ) (h : ℝ) :
    ContDiff ℝ ⊤ (hermiteBasisLeft n j h) :=
  contDiff_const.mul (((Polynomial.unitHermiteBasis n j).contDiff_eval_real ⊤).comp
    (contDiff_id.div_const h))

/-- Smoothness (`ContDiff ℝ ⊤`) of `hermiteBasisRight n j h`. -/
theorem contDiff_hermiteBasisRight (n j : ℕ) (h : ℝ) :
    ContDiff ℝ ⊤ (hermiteBasisRight n j h) :=
  contDiff_const.mul (((Polynomial.unitHermiteBasis n j).contDiff_eval_real ⊤).comp
    ((contDiff_const.sub contDiff_id).div_const h))

private theorem iteratedDeriv_scale_poly (P : ℝ[X]) (j k : ℕ) (h t : ℝ) :
    iteratedDeriv k (fun s : ℝ ↦ h ^ j * P.eval (s / h)) t =
      h ^ j * h⁻¹ ^ k * iteratedDeriv k (fun u : ℝ ↦ P.eval u) (t / h) := by
  have heq : (fun s : ℝ ↦ h ^ j * P.eval (s / h)) = fun s : ℝ ↦ h ^ j * P.eval (h⁻¹ * s) := by
    ext s; rw [div_eq_inv_mul]
  rw [heq, iteratedDeriv_const_mul_field,
    congrFun (iteratedDeriv_comp_const_mul (P.contDiff_eval_real k) h⁻¹) t,
    ← div_eq_inv_mul, mul_assoc]

/-- Left-endpoint jet cardinality of `hermiteBasisLeft` for `h ≠ 0`, `j < n`, and `k < n`. -/
theorem iteratedDeriv_hermiteBasisLeft_zero {n j k : ℕ} {h : ℝ} (hh : h ≠ 0)
    (hj : j < n) (hk : k < n) :
    iteratedDeriv k (hermiteBasisLeft n j h) 0 = if k = j then 1 else 0 := by
  rw [show hermiteBasisLeft n j h = fun s ↦ h ^ j * (Polynomial.unitHermiteBasis n j).eval (s / h)
    from rfl, iteratedDeriv_scale_poly _ j k h 0, zero_div,
    Polynomial.iteratedDeriv_eval_unitHermiteBasis_zero hj hk]
  by_cases hkj : k = j
  · subst hkj; simp [hh]
  · simp [hkj]

/-- Right-endpoint jet vanishing of `hermiteBasisLeft` for `h ≠ 0` and `k < n`. -/
theorem iteratedDeriv_hermiteBasisLeft_right {n : ℕ} (j : ℕ) {k : ℕ} {h : ℝ} (hh : h ≠ 0)
    (hk : k < n) :
    iteratedDeriv k (hermiteBasisLeft n j h) h = 0 := by
  rw [show hermiteBasisLeft n j h = fun s ↦ h ^ j * (Polynomial.unitHermiteBasis n j).eval (s / h)
    from rfl, iteratedDeriv_scale_poly _ j k h h, div_self hh,
    Polynomial.iteratedDeriv_eval_unitHermiteBasis_one j hk, mul_zero]

/-- Left-endpoint jet vanishing of `hermiteBasisRight` for `h ≠ 0` and `k < n`. -/
theorem iteratedDeriv_hermiteBasisRight_zero {n : ℕ} (j : ℕ) {k : ℕ} {h : ℝ} (hh : h ≠ 0)
    (hk : k < n) :
    iteratedDeriv k (hermiteBasisRight n j h) 0 = 0 := by
  rw [funext (hermiteBasisRight_eq_eval_unitHermiteBasisRight n j hh),
    iteratedDeriv_scale_poly _ j k h 0, zero_div,
    Polynomial.iteratedDeriv_eval_unitHermiteBasisRight_zero j hk, mul_zero]

/-- Right-endpoint jet cardinality of `hermiteBasisRight` for `h ≠ 0`, `j < n`, and `k < n`. -/
theorem iteratedDeriv_hermiteBasisRight_right {n j k : ℕ} {h : ℝ} (hh : h ≠ 0)
    (hj : j < n) (hk : k < n) :
    iteratedDeriv k (hermiteBasisRight n j h) h = if k = j then 1 else 0 := by
  rw [funext (hermiteBasisRight_eq_eval_unitHermiteBasisRight n j hh),
    iteratedDeriv_scale_poly _ j k h h, div_self hh,
    Polynomial.iteratedDeriv_eval_unitHermiteBasisRight_one hj hk]
  by_cases hkj : k = j
  · subst hkj; simp [hh]
  · simp [hkj]

/-- Right-endpoint jet formula for the reflected left basis `t ↦ hermiteBasisLeft n j h (h - t)`:
for `h ≠ 0`, `j < n`, and `k < n`, its `k`-th derivative at `h` equals `(-1) ^ j` when `k = j` and
`0` otherwise. -/
theorem iteratedDeriv_hermiteBasisLeft_sub_right {n j k : ℕ} {h : ℝ} (hh : h ≠ 0)
    (hj : j < n) (hk : k < n) :
    iteratedDeriv k (fun t ↦ hermiteBasisLeft n j h (h - t)) h =
      if k = j then (-1 : ℝ) ^ j else 0 := by
  have heq : (fun t ↦ hermiteBasisLeft n j h (h - t)) =
      fun s ↦ (-1 : ℝ) ^ j * hermiteBasisRight n j h s := by
    ext s; rw [hermiteBasisRight_eq_sign_mul_left, ← mul_assoc, ← pow_add, ← two_mul, pow_mul,
      neg_one_sq, one_pow, one_mul]
  rw [heq, iteratedDeriv_const_mul_field, iteratedDeriv_hermiteBasisRight_right hh hj hk]
  by_cases hkj : k = j <;> simp [hkj]

section VectorValued

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Order-`n` vector-valued two-point Hermite interpolant on `[0, h]` matching endpoint derivative
jets `c₀, c₁ : ℕ → E` of orders `0 ≤ j < n` at `t = 0` and `t = h`. -/
noncomputable def twoPointHermiteInterp (n : ℕ) (h : ℝ) (c₀ c₁ : ℕ → E) (t : ℝ) : E :=
  ∑ j ∈ Finset.range n, (hermiteBasisLeft n j h t • c₀ j + hermiteBasisRight n j h t • c₁ j)

theorem twoPointHermiteInterp_def (n : ℕ) (h : ℝ) (c₀ c₁ : ℕ → E) (t : ℝ) :
    twoPointHermiteInterp n h c₀ c₁ t =
      ∑ j ∈ Finset.range n,
        (hermiteBasisLeft n j h t • c₀ j + hermiteBasisRight n j h t • c₁ j) := rfl

/-- Smoothness (`ContDiff ℝ ⊤`) of `twoPointHermiteInterp n h c₀ c₁` on `ℝ`. -/
theorem contDiff_twoPointHermiteInterp (n : ℕ) (h : ℝ) (c₀ c₁ : ℕ → E) :
    ContDiff ℝ ⊤ (twoPointHermiteInterp n h c₀ c₁) :=
  ContDiff.sum fun j _ ↦
    ((contDiff_hermiteBasisLeft n j h).smul contDiff_const).add
      ((contDiff_hermiteBasisRight n j h).smul contDiff_const)

private theorem iteratedDeriv_twoPointHermiteInterp_eq_sum (n k : ℕ) (h : ℝ)
    (c₀ c₁ : ℕ → E) (t : ℝ) :
    iteratedDeriv k (twoPointHermiteInterp n h c₀ c₁) t =
      ∑ j ∈ Finset.range n,
        (iteratedDeriv k (hermiteBasisLeft n j h) t • c₀ j +
          iteratedDeriv k (hermiteBasisRight n j h) t • c₁ j) := by
  let term : ℕ → ℝ → E := fun j s ↦
    hermiteBasisLeft n j h s • c₀ j + hermiteBasisRight n j h s • c₁ j
  have hL : ∀ j : ℕ, ContDiffAt ℝ k (hermiteBasisLeft n j h) t := fun j ↦
    ((contDiff_hermiteBasisLeft n j h).of_le le_top).contDiffAt
  have hR : ∀ j : ℕ, ContDiffAt ℝ k (hermiteBasisRight n j h) t := fun j ↦
    ((contDiff_hermiteBasisRight n j h).of_le le_top).contDiffAt
  have hterm : ∀ j ∈ Finset.range n, ContDiffAt ℝ k (term j) t := fun j _ ↦
    ((hL j).smul contDiffAt_const).add ((hR j).smul contDiffAt_const)
  refine (iteratedDeriv_fun_sum (f := term) (I := Finset.range n) (x := t) (n := k) hterm).trans
    (Finset.sum_congr rfl fun j _ ↦ ?_)
  exact (iteratedDeriv_add (x := t) (n := k)
    (f := fun s ↦ hermiteBasisLeft n j h s • c₀ j)
    (g := fun s ↦ hermiteBasisRight n j h s • c₁ j)
    ((hL j).smul contDiffAt_const) ((hR j).smul contDiffAt_const)).trans
    (congrArg₂ (· + ·) (iteratedDeriv_smul_const (hL j) (c₀ j))
      (iteratedDeriv_smul_const (hR j) (c₁ j)))

/-- **Left-endpoint jet reproduction**: for `h ≠ 0` and every `k < n`,
`iteratedDeriv k (twoPointHermiteInterp n h c₀ c₁) 0 = c₀ k`. -/
theorem iteratedDeriv_twoPointHermiteInterp_zero {n k : ℕ} {h : ℝ} (hh : h ≠ 0)
    (c₀ c₁ : ℕ → E) (hk : k < n) :
    iteratedDeriv k (twoPointHermiteInterp n h c₀ c₁) 0 = c₀ k := by
  rw [iteratedDeriv_twoPointHermiteInterp_eq_sum]
  have hcongr :
      ∑ j ∈ Finset.range n,
          (iteratedDeriv k (hermiteBasisLeft n j h) 0 • c₀ j +
            iteratedDeriv k (hermiteBasisRight n j h) 0 • c₁ j) =
        ∑ j ∈ Finset.range n, (if k = j then c₀ j else 0) :=
    Finset.sum_congr rfl fun j hj ↦ by
      rw [iteratedDeriv_hermiteBasisLeft_zero hh (Finset.mem_range.mp hj) hk,
        iteratedDeriv_hermiteBasisRight_zero j hh hk, zero_smul, add_zero]
      split_ifs <;> simp
  rw [hcongr]; simp [Finset.mem_range.mpr hk]

/-- **Right-endpoint jet reproduction**: for `h ≠ 0` and every `k < n`,
`iteratedDeriv k (twoPointHermiteInterp n h c₀ c₁) h = c₁ k`. -/
theorem iteratedDeriv_twoPointHermiteInterp_right {n k : ℕ} {h : ℝ} (hh : h ≠ 0)
    (c₀ c₁ : ℕ → E) (hk : k < n) :
    iteratedDeriv k (twoPointHermiteInterp n h c₀ c₁) h = c₁ k := by
  rw [iteratedDeriv_twoPointHermiteInterp_eq_sum]
  have hcongr :
      ∑ j ∈ Finset.range n,
          (iteratedDeriv k (hermiteBasisLeft n j h) h • c₀ j +
            iteratedDeriv k (hermiteBasisRight n j h) h • c₁ j) =
        ∑ j ∈ Finset.range n, (if k = j then c₁ j else 0) :=
    Finset.sum_congr rfl fun j hj ↦ by
      rw [iteratedDeriv_hermiteBasisLeft_right j hh hk, zero_smul, zero_add,
        iteratedDeriv_hermiteBasisRight_right hh (Finset.mem_range.mp hj) hk]
      split_ifs <;> simp
  rw [hcongr]; simp [Finset.mem_range.mpr hk]

/-- Linear specialization (`n = 1`): for `h ≠ 0`, `twoPointHermiteInterp 1 h c₀ c₁ t` reduces to
linear interpolation `((h - t) / h) • c₀ 0 + (t / h) • c₁ 0`. -/
theorem twoPointHermiteInterp_one {h : ℝ} (hh : h ≠ 0) (c₀ c₁ : ℕ → E) (t : ℝ) :
    twoPointHermiteInterp 1 h c₀ c₁ t = ((h - t) / h) • c₀ 0 + (t / h) • c₁ 0 := by
  rw [twoPointHermiteInterp_def, Finset.range_one, Finset.sum_singleton, hermiteBasisLeft_def,
    hermiteBasisRight_def, Polynomial.unitHermiteBasis_one_zero]
  simp only [pow_zero, one_mul, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_X]
  congr 2 <;> field_simp [hh]; ring

/-! ### Cubic Hermite Specialization (`n = 2`) -/

/-- First cubic Hermite shape function on `[0, h]`: `2 * (t / h) ^ 3 - 3 * (t / h) ^ 2 + 1`. -/
noncomputable def cubicHermiteN1 (h t : ℝ) : ℝ := 2 * (t / h) ^ 3 - 3 * (t / h) ^ 2 + 1

theorem cubicHermiteN1_def (h t : ℝ) :
    cubicHermiteN1 h t = 2 * (t / h) ^ 3 - 3 * (t / h) ^ 2 + 1 := rfl

/-- Second cubic Hermite shape function on `[0, h]`:
`h * ((t / h) ^ 3 - 2 * (t / h) ^ 2 + t / h)`. -/
noncomputable def cubicHermiteN2 (h t : ℝ) : ℝ := h * ((t / h) ^ 3 - 2 * (t / h) ^ 2 + t / h)

theorem cubicHermiteN2_def (h t : ℝ) :
    cubicHermiteN2 h t = h * ((t / h) ^ 3 - 2 * (t / h) ^ 2 + t / h) := rfl

/-- Third cubic Hermite shape function on `[0, h]`: `-2 * (t / h) ^ 3 + 3 * (t / h) ^ 2`. -/
noncomputable def cubicHermiteN3 (h t : ℝ) : ℝ := -2 * (t / h) ^ 3 + 3 * (t / h) ^ 2

theorem cubicHermiteN3_def (h t : ℝ) :
    cubicHermiteN3 h t = -2 * (t / h) ^ 3 + 3 * (t / h) ^ 2 := rfl

/-- Fourth cubic Hermite shape function on `[0, h]`: `h * ((t / h) ^ 3 - (t / h) ^ 2)`. -/
noncomputable def cubicHermiteN4 (h t : ℝ) : ℝ := h * ((t / h) ^ 3 - (t / h) ^ 2)

theorem cubicHermiteN4_def (h t : ℝ) :
    cubicHermiteN4 h t = h * ((t / h) ^ 3 - (t / h) ^ 2) := rfl

/-- Vector-valued cubic Hermite interpolant on `[0, h]` matching endpoint positions `q₀, q₁ : E`
and velocities `v₀, v₁ : E`. -/
noncomputable def panelCubicHermite (h : ℝ) (q₀ v₀ q₁ v₁ : E) (t : ℝ) : E :=
  cubicHermiteN1 h t • q₀ + cubicHermiteN2 h t • v₀ +
    cubicHermiteN3 h t • q₁ + cubicHermiteN4 h t • v₁

theorem panelCubicHermite_def (h : ℝ) (q₀ v₀ q₁ v₁ : E) (t : ℝ) :
    panelCubicHermite h q₀ v₀ q₁ v₁ t =
      cubicHermiteN1 h t • q₀ + cubicHermiteN2 h t • v₀ +
        cubicHermiteN3 h t • q₁ + cubicHermiteN4 h t • v₁ := rfl

/-- Bridge from `cubicHermiteN1` to `hermiteBasisLeft 2 0`. -/
theorem cubicHermiteN1_eq_hermiteBasisLeft (h t : ℝ) :
    cubicHermiteN1 h t = hermiteBasisLeft 2 0 h t := by
  rw [cubicHermiteN1_def, hermiteBasisLeft_def, Polynomial.unitHermiteBasis_two_zero]; simp

/-- Bridge from `cubicHermiteN2` to `hermiteBasisLeft 2 1`. -/
theorem cubicHermiteN2_eq_hermiteBasisLeft (h t : ℝ) :
    cubicHermiteN2 h t = hermiteBasisLeft 2 1 h t := by
  rw [cubicHermiteN2_def, hermiteBasisLeft_def, Polynomial.unitHermiteBasis_two_one]; simp

/-- Bridge from `cubicHermiteN3` to `hermiteBasisRight 2 0` for `h ≠ 0`. -/
theorem cubicHermiteN3_eq_hermiteBasisRight {h : ℝ} (hh : h ≠ 0) (t : ℝ) :
    cubicHermiteN3 h t = hermiteBasisRight 2 0 h t := by
  rw [cubicHermiteN3_def, hermiteBasisRight_eq_eval_unitHermiteBasisRight 2 0 hh,
    Polynomial.unitHermiteBasisRight_two_zero]; simp

/-- Bridge from `cubicHermiteN4` to `hermiteBasisRight 2 1` for `h ≠ 0`. -/
theorem cubicHermiteN4_eq_hermiteBasisRight {h : ℝ} (hh : h ≠ 0) (t : ℝ) :
    cubicHermiteN4 h t = hermiteBasisRight 2 1 h t := by
  rw [cubicHermiteN4_def, hermiteBasisRight_eq_eval_unitHermiteBasisRight 2 1 hh,
    Polynomial.unitHermiteBasisRight_two_one]; simp

@[simp, grind =]
theorem cubicHermiteN1_add_cubicHermiteN3 {h : ℝ} (hh : h ≠ 0) (t : ℝ) :
    cubicHermiteN1 h t + cubicHermiteN3 h t = 1 := by
  rw [cubicHermiteN1_eq_hermiteBasisLeft, cubicHermiteN3_eq_hermiteBasisRight hh,
    hermiteBasisLeft_def, hermiteBasisRight_eq_eval_unitHermiteBasisRight 2 0 hh,
    Polynomial.unitHermiteBasis_two_zero, Polynomial.unitHermiteBasisRight_two_zero]
  simp; ring

/-- Bridge between `panelCubicHermite` and `twoPointHermiteInterp 2` for `h ≠ 0`. -/
theorem panelCubicHermite_eq_twoPointHermiteInterp {h : ℝ} (hh : h ≠ 0)
    (q₀ v₀ q₁ v₁ : E) (t : ℝ) :
    panelCubicHermite h q₀ v₀ q₁ v₁ t =
      twoPointHermiteInterp 2 h (fun j ↦ if j = 0 then q₀ else v₀)
        (fun j ↦ if j = 0 then q₁ else v₁) t := by
  rw [panelCubicHermite_def, twoPointHermiteInterp_def, Finset.sum_range_succ,
    Finset.range_one, Finset.sum_singleton, cubicHermiteN1_eq_hermiteBasisLeft,
    cubicHermiteN2_eq_hermiteBasisLeft, cubicHermiteN3_eq_hermiteBasisRight hh,
    cubicHermiteN4_eq_hermiteBasisRight hh]
  simp only [↓reduceIte, one_ne_zero]; abel

/-- Smoothness (`ContDiff ℝ ⊤`) of `panelCubicHermite h q₀ v₀ q₁ v₁` on `ℝ`. -/
theorem contDiff_panelCubicHermite (h : ℝ) (q₀ v₀ q₁ v₁ : E) :
    ContDiff ℝ ⊤ (panelCubicHermite h q₀ v₀ q₁ v₁) := by
  unfold panelCubicHermite cubicHermiteN1 cubicHermiteN2 cubicHermiteN3 cubicHermiteN4; fun_prop

@[simp, grind =]
theorem panelCubicHermite_zero {h : ℝ} (hh : h ≠ 0) (q₀ v₀ q₁ v₁ : E) :
    panelCubicHermite h q₀ v₀ q₁ v₁ 0 = q₀ := by
  rw [panelCubicHermite_eq_twoPointHermiteInterp hh]
  simpa using iteratedDeriv_twoPointHermiteInterp_zero hh
    (fun j ↦ if j = 0 then q₀ else v₀) (fun j ↦ if j = 0 then q₁ else v₁) (by omega : 0 < 2)

@[simp, grind =]
theorem panelCubicHermite_right {h : ℝ} (hh : h ≠ 0) (q₀ v₀ q₁ v₁ : E) :
    panelCubicHermite h q₀ v₀ q₁ v₁ h = q₁ := by
  rw [panelCubicHermite_eq_twoPointHermiteInterp hh]
  simpa using iteratedDeriv_twoPointHermiteInterp_right hh
    (fun j ↦ if j = 0 then q₀ else v₀) (fun j ↦ if j = 0 then q₁ else v₁) (by omega : 0 < 2)

@[simp, grind =]
theorem deriv_panelCubicHermite_zero {h : ℝ} (hh : h ≠ 0) (q₀ v₀ q₁ v₁ : E) :
    deriv (panelCubicHermite h q₀ v₀ q₁ v₁) 0 = v₀ := by
  rw [funext (panelCubicHermite_eq_twoPointHermiteInterp hh q₀ v₀ q₁ v₁)]
  simpa using iteratedDeriv_twoPointHermiteInterp_zero hh
    (fun j ↦ if j = 0 then q₀ else v₀) (fun j ↦ if j = 0 then q₁ else v₁) (by omega : 1 < 2)

@[simp, grind =]
theorem deriv_panelCubicHermite_right {h : ℝ} (hh : h ≠ 0) (q₀ v₀ q₁ v₁ : E) :
    deriv (panelCubicHermite h q₀ v₀ q₁ v₁) h = v₁ := by
  rw [funext (panelCubicHermite_eq_twoPointHermiteInterp hh q₀ v₀ q₁ v₁)]
  simpa using iteratedDeriv_twoPointHermiteInterp_right hh
    (fun j ↦ if j = 0 then q₀ else v₀) (fun j ↦ if j = 0 then q₁ else v₁) (by omega : 1 < 2)

@[simp, grind =]
theorem panelCubicHermite_affine {h : ℝ} (hh : h ≠ 0) (q₀ v : E) (t : ℝ) :
    panelCubicHermite h q₀ v (q₀ + h • v) v t = q₀ + t • v := by
  rw [panelCubicHermite_def, smul_add, ← mul_smul]
  have hv : cubicHermiteN2 h t + cubicHermiteN3 h t * h + cubicHermiteN4 h t = t := by
    rw [cubicHermiteN2_def, cubicHermiteN3_def, cubicHermiteN4_def]; field_simp [hh]; ring
  calc cubicHermiteN1 h t • q₀ + cubicHermiteN2 h t • v +
        (cubicHermiteN3 h t • q₀ + (cubicHermiteN3 h t * h) • v) + cubicHermiteN4 h t • v
      = (cubicHermiteN1 h t + cubicHermiteN3 h t) • q₀ +
          (cubicHermiteN2 h t + cubicHermiteN3 h t * h + cubicHermiteN4 h t) • v := by
          simp only [add_smul]; abel
    _ = q₀ + t • v := by rw [cubicHermiteN1_add_cubicHermiteN3 hh, one_smul, hv]

private theorem hasDerivAt_poly_div_step (a b c d h t : ℝ) :
    HasDerivAt (fun x : ℝ ↦ a * (x / h) ^ 3 + b * (x / h) ^ 2 + c * (x / h) + d)
      ((3 * a * (t / h) ^ 2 + 2 * b * (t / h) + c) / h) t := by
  have hs : HasDerivAt (fun x : ℝ ↦ x / h) h⁻¹ t := by
    simpa [one_div] using (hasDerivAt_id t).div_const h
  refine (((((hs.pow 3).const_mul a).add ((hs.pow 2).const_mul b)).add
    (hs.const_mul c)).add (hasDerivAt_const t d)).congr_deriv ?_
  rw [div_eq_mul_inv]; ring

/-- Explicit first derivative formula for `panelCubicHermite` when `h ≠ 0`. -/
theorem deriv_panelCubicHermite {h : ℝ} (hh : h ≠ 0) (q₀ v₀ q₁ v₁ : E) (t : ℝ) :
    deriv (panelCubicHermite h q₀ v₀ q₁ v₁) t =
      (6 * ((t / h) ^ 2 - t / h) / h) • q₀ +
        (3 * (t / h) ^ 2 - 4 * (t / h) + 1) • v₀ +
        (6 * (t / h - (t / h) ^ 2) / h) • q₁ +
        (3 * (t / h) ^ 2 - 2 * (t / h)) • v₁ := by
  have hd1 : HasDerivAt (cubicHermiteN1 h) (6 * ((t / h) ^ 2 - t / h) / h) t :=
    ((hasDerivAt_poly_div_step 2 (-3) 0 1 h t).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun x ↦ by dsimp [cubicHermiteN1]; ring)).congr_deriv (by ring)
  have hd2 : HasDerivAt (cubicHermiteN2 h) (3 * (t / h) ^ 2 - 4 * (t / h) + 1) t :=
    (((hasDerivAt_poly_div_step 1 (-2) 1 0 h t).const_mul h).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun x ↦ by dsimp [cubicHermiteN2]; ring)).congr_deriv
        (by rw [mul_div_cancel₀ _ hh]; ring)
  have hd3 : HasDerivAt (cubicHermiteN3 h) (6 * (t / h - (t / h) ^ 2) / h) t :=
    ((hasDerivAt_poly_div_step (-2) 3 0 0 h t).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun x ↦ by dsimp [cubicHermiteN3]; ring)).congr_deriv (by ring)
  have hd4 : HasDerivAt (cubicHermiteN4 h) (3 * (t / h) ^ 2 - 2 * (t / h)) t :=
    (((hasDerivAt_poly_div_step 1 (-1) 0 0 h t).const_mul h).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun x ↦ by dsimp [cubicHermiteN4]; ring)).congr_deriv
        (by rw [mul_div_cancel₀ _ hh]; ring)
  unfold panelCubicHermite
  exact ((((hd1.smul_const q₀).add (hd2.smul_const v₀)).add (hd3.smul_const q₁)).add
    (hd4.smul_const v₁)).deriv

/-- Explicit second derivative formula for `panelCubicHermite` when `h ≠ 0`. -/
theorem iteratedDeriv_two_panelCubicHermite {h : ℝ} (hh : h ≠ 0) (q₀ v₀ q₁ v₁ : E) (t : ℝ) :
    iteratedDeriv 2 (panelCubicHermite h q₀ v₀ q₁ v₁) t =
      (6 * (2 * (t / h) - 1) / h ^ 2) • q₀ +
        (2 * (3 * (t / h) - 2) / h) • v₀ +
        (6 * (1 - 2 * (t / h)) / h ^ 2) • q₁ +
        (2 * (3 * (t / h) - 1) / h) • v₁ := by
  rw [iteratedDeriv_succ, iteratedDeriv_one, funext (deriv_panelCubicHermite hh q₀ v₀ q₁ v₁)]
  have hd1 : HasDerivAt (fun x : ℝ ↦ 6 * ((x / h) ^ 2 - x / h) / h)
      (6 * (2 * (t / h) - 1) / h ^ 2) t :=
    (((hasDerivAt_poly_div_step 0 6 (-6) 0 h t).div_const h).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun x ↦ by ring)).congr_deriv (by field_simp [hh]; ring)
  have hd2 : HasDerivAt (fun x : ℝ ↦ 3 * (x / h) ^ 2 - 4 * (x / h) + 1)
      (2 * (3 * (t / h) - 2) / h) t :=
    ((hasDerivAt_poly_div_step 0 3 (-4) 1 h t).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun x ↦ by ring)).congr_deriv (by ring)
  have hd3 : HasDerivAt (fun x : ℝ ↦ 6 * (x / h - (x / h) ^ 2) / h)
      (6 * (1 - 2 * (t / h)) / h ^ 2) t :=
    (((hasDerivAt_poly_div_step 0 (-6) 6 0 h t).div_const h).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun x ↦ by ring)).congr_deriv (by field_simp [hh]; ring)
  have hd4 : HasDerivAt (fun x : ℝ ↦ 3 * (x / h) ^ 2 - 2 * (x / h))
      (2 * (3 * (t / h) - 1) / h) t :=
    ((hasDerivAt_poly_div_step 0 3 (-2) 0 h t).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun x ↦ by ring)).congr_deriv (by ring)
  exact ((((hd1.smul_const q₀).add (hd2.smul_const v₀)).add (hd3.smul_const q₁)).add
    (hd4.smul_const v₁)).deriv

/-! ### Piecewise `C¹` Cubic Hermite Spline Gluing on a Uniform Grid -/

/-- Uniform-grid `N`-panel piecewise cubic Hermite spline on `[t₀, t₀ + N * h]` (`0 < h`) with
nodal positions `q : ℕ → E` and nodal velocities `v : ℕ → E` at grid nodes `t_k = t₀ + k * h`. -/
noncomputable def uniformHermiteSpline (N : ℕ) (t₀ h : ℝ) (q v : ℕ → E) (t : ℝ) : E :=
  if N = 0 then q 0
  else
    let k := min (N - 1) ⌊(t - t₀) / h⌋₊
    panelCubicHermite h (q k) (v k) (q (k + 1)) (v (k + 1)) (t - (t₀ + (k : ℝ) * h))

theorem uniformHermiteSpline_def (N : ℕ) (t₀ h : ℝ) (q v : ℕ → E) (t : ℝ) :
    uniformHermiteSpline N t₀ h q v t =
      if N = 0 then q 0
      else
        let k := min (N - 1) ⌊(t - t₀) / h⌋₊
        panelCubicHermite h (q k) (v k) (q (k + 1)) (v (k + 1)) (t - (t₀ + (k : ℝ) * h)) := rfl

/-- Agreement of `uniformHermiteSpline N t₀ h q v` with the `k`-th cubic Hermite panel on the
entire closed subinterval `[t₀ + k * h, t₀ + (k + 1) * h]` for every `k < N` and `0 < h`. -/
theorem uniformHermiteSpline_eq_panel {N k : ℕ} (hk : k < N) (t₀ : ℝ) {h : ℝ} (hh : 0 < h)
    (q v : ℕ → E) {t : ℝ}
    (ht : t ∈ Set.Icc (t₀ + (k : ℝ) * h) (t₀ + ((k + 1 : ℕ) : ℝ) * h)) :
    uniformHermiteSpline N t₀ h q v t =
      panelCubicHermite h (q k) (v k) (q (k + 1)) (v (k + 1)) (t - (t₀ + (k : ℝ) * h)) := by
  rw [uniformHermiteSpline_def, ite_eq_right (by omega : N ≠ 0)]; dsimp only
  rcases ht.2.lt_or_eq with hlt | rfl
  · have hdiv_ge : (k : ℝ) ≤ (t - t₀) / h := (le_div_iff₀ hh).mpr (by linarith [ht.1])
    have hfl : ⌊(t - t₀) / h⌋₊ = k := (Nat.floor_eq_iff (le_trans (Nat.cast_nonneg k) hdiv_ge)).mpr
      ⟨hdiv_ge, (div_lt_iff₀ hh).mpr (by push_cast at hlt; linarith)⟩
    rw [hfl, show min (N - 1) k = k by omega]
  · rw [add_sub_cancel_left, mul_div_cancel_right₀ _ hh.ne', Nat.floor_natCast]
    rcases lt_or_eq_of_le (show k ≤ N - 1 by omega) with hk_lt | hk_eq
    · rw [show min (N - 1) (k + 1) = k + 1 by omega, sub_self, panelCubicHermite_zero hh.ne',
        show t₀ + ((k + 1 : ℕ) : ℝ) * h - (t₀ + (k : ℝ) * h) = h by push_cast; ring,
        panelCubicHermite_right hh.ne']
    · rw [show min (N - 1) (k + 1) = k by omega]

private theorem c1_glue_closed_intervals {a b c : ℝ} (hab : a < b) (hbc : b < c) {f g₁ g₂ : ℝ → E}
    (h1 : ContDiffOn ℝ 1 f (Set.Icc a b))
    (hd1 : ∀ t ∈ Set.Icc a b, derivWithin f (Set.Icc a b) t = g₁ t)
    (h2 : ContDiffOn ℝ 1 f (Set.Icc b c))
    (hd2 : ∀ t ∈ Set.Icc b c, derivWithin f (Set.Icc b c) t = g₂ t) (hmatch : g₁ b = g₂ b) :
    ContDiffOn ℝ 1 f (Set.Icc a c) ∧
      ∀ t ∈ Set.Icc a c, derivWithin f (Set.Icc a c) t = if t ≤ b then g₁ t else g₂ t := by
  have hu_ac : UniqueDiffOn ℝ (Set.Icc a c) := uniqueDiffOn_Icc (hab.trans hbc)
  have hunion : Set.Icc a b ∪ Set.Icc b c = Set.Icc a c := Set.Icc_union_Icc_eq_Icc hab.le hbc.le
  have hhas : ∀ t ∈ Set.Icc a c,
      HasDerivWithinAt f (if t ≤ b then g₁ t else g₂ t) (Set.Icc a c) t := fun t ht ↦ by
    rcases lt_trichotomy t b with hlt | heq | hgt
    · rw [ite_eq_left hlt.le]
      have hd_ab : HasDerivWithinAt f (g₁ t) (Set.Icc a b) t :=
        hd1 t ⟨ht.1, hlt.le⟩ ▸ (h1.differentiableOn one_ne_zero t ⟨ht.1, hlt.le⟩).hasDerivWithinAt
      refine hd_ab.mono_of_mem_nhdsWithin ?_
      filter_upwards [nhdsWithin_le_nhds (isOpen_Iio.mem_nhds hlt), self_mem_nhdsWithin]
        with x hx1 hx2 using ⟨hx2.1, hx1.le⟩
    · subst heq; rw [ite_eq_left le_rfl, ← hunion]
      exact (hd1 t ⟨hab.le, le_rfl⟩ ▸
          (h1.differentiableOn one_ne_zero t ⟨hab.le, le_rfl⟩).hasDerivWithinAt).union
        ((hd2 t ⟨le_rfl, hbc.le⟩ |>.trans hmatch.symm) ▸
          (h2.differentiableOn one_ne_zero t ⟨le_rfl, hbc.le⟩).hasDerivWithinAt)
    · rw [ite_eq_right (not_le_of_gt hgt)]
      have hd_bc : HasDerivWithinAt f (g₂ t) (Set.Icc b c) t :=
        hd2 t ⟨hgt.le, ht.2⟩ ▸ (h2.differentiableOn one_ne_zero t ⟨hgt.le, ht.2⟩).hasDerivWithinAt
      refine hd_bc.mono_of_mem_nhdsWithin ?_
      filter_upwards [nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds hgt), self_mem_nhdsWithin]
        with x hx1 hx2 using ⟨hx1.le, hx2.2⟩
  have hdw : ∀ t ∈ Set.Icc a c,
      derivWithin f (Set.Icc a c) t = if t ≤ b then g₁ t else g₂ t := fun t ht ↦
    (hhas t ht).derivWithin (hu_ac t ht)
  refine ⟨(contDiffOn_one_iff_derivWithin hu_ac).mpr
    ⟨fun t ht ↦ (hhas t ht).differentiableWithinAt, ?_⟩, hdw⟩
  have hg1 := (h1.continuousOn_derivWithin (uniqueDiffOn_Icc hab) le_rfl).congr
    fun t ht ↦ (hd1 t ht).symm
  have hg2 := (h2.continuousOn_derivWithin (uniqueDiffOn_Icc hbc) le_rfl).congr
    fun t ht ↦ (hd2 t ht).symm
  refine ContinuousOn.congr ?_ fun t ht ↦ hdw t ht
  rw [← hunion]
  refine ContinuousOn.union_of_isClosed (hg1.congr fun t ht ↦ ite_eq_left ht.2) ?_
    isClosed_Icc isClosed_Icc
  refine hg2.congr fun t ht ↦ ?_
  rcases ht.1.eq_or_lt with rfl | hlt
  · simp [hmatch]
  · exact ite_eq_right (not_le_of_gt hlt)

private theorem panel_cubic_contDiffOn (t₀ : ℝ) {h : ℝ} (hh : 0 < h) (q v : ℕ → E)
    (k : ℕ) {f : ℝ → E}
    (hf : ∀ t ∈ Set.Icc (t₀ + (k : ℝ) * h) (t₀ + ((k + 1 : ℕ) : ℝ) * h),
      f t = panelCubicHermite h (q k) (v k) (q (k + 1)) (v (k + 1)) (t - (t₀ + (k : ℝ) * h))) :
    ContDiffOn ℝ 1 f (Set.Icc (t₀ + (k : ℝ) * h) (t₀ + ((k + 1 : ℕ) : ℝ) * h)) ∧
      ∀ t ∈ Set.Icc (t₀ + (k : ℝ) * h) (t₀ + ((k + 1 : ℕ) : ℝ) * h),
        derivWithin f (Set.Icc (t₀ + (k : ℝ) * h) (t₀ + ((k + 1 : ℕ) : ℝ) * h)) t =
          deriv (panelCubicHermite h (q k) (v k) (q (k + 1)) (v (k + 1)))
            (t - (t₀ + (k : ℝ) * h)) := by
  set a := t₀ + (k : ℝ) * h
  set b := t₀ + ((k + 1 : ℕ) : ℝ) * h
  have hab : a < b := by dsimp [a, b]; push_cast; linarith
  let Ck := panelCubicHermite h (q k) (v k) (q (k + 1)) (v (k + 1))
  have hP_smooth : ContDiff ℝ ⊤ (fun t ↦ Ck (t - a)) :=
    (contDiff_panelCubicHermite h (q k) (v k) (q (k + 1)) (v (k + 1))).comp
      (contDiff_id.sub contDiff_const)
  refine ⟨(hP_smooth.contDiffOn.of_le le_top).congr hf, fun t ht ↦ ?_⟩
  have hd : HasDerivAt Ck (deriv Ck (t - a)) (t - a) :=
    ((contDiff_panelCubicHermite h (q k) (v k) (q (k + 1)) (v (k + 1))).differentiable
      (by simp)).differentiableAt.hasDerivAt
  have hhasP : HasDerivAt (fun s ↦ Ck (s - a)) (deriv Ck (t - a)) t := by
    simpa only [Function.comp_def, one_smul] using hd.scomp t ((hasDerivAt_id' t).sub_const a)
  rw [derivWithin_congr hf (hf t ht)]
  exact hhasP.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hab t ht)

private theorem c1_piecewise_prefix (t₀ : ℝ) {h : ℝ} (hh : 0 < h) (q v : ℕ → E) {f : ℝ → E} :
    ∀ m : ℕ, 1 ≤ m →
      (∀ k < m, ∀ t ∈ Set.Icc (t₀ + (k : ℝ) * h) (t₀ + ((k + 1 : ℕ) : ℝ) * h),
        f t = panelCubicHermite h (q k) (v k) (q (k + 1)) (v (k + 1))
          (t - (t₀ + (k : ℝ) * h))) →
      ContDiffOn ℝ 1 f (Set.Icc t₀ (t₀ + (m : ℝ) * h)) ∧
        ∀ k < m, ∀ t ∈ Set.Icc (t₀ + (k : ℝ) * h) (t₀ + ((k + 1 : ℕ) : ℝ) * h),
          derivWithin f (Set.Icc t₀ (t₀ + (m : ℝ) * h)) t =
            deriv (panelCubicHermite h (q k) (v k) (q (k + 1)) (v (k + 1)))
              (t - (t₀ + (k : ℝ) * h))
  | 0, hm, _ => absurd hm (by omega)
  | 1, _, hpan => by
    have h0 := panel_cubic_contDiffOn t₀ hh q v 0 (hpan 0 Nat.zero_lt_one)
    have ha : t₀ + ((0 : ℕ) : ℝ) * h = t₀ := by simp
    refine ⟨by simpa [ha] using h0.1, fun k hk t ht ↦ ?_⟩
    obtain rfl : k = 0 := by omega
    simpa [ha] using h0.2 t ht
  | m + 2, _, hpan => by
    obtain ⟨hc_left, hd_left⟩ := c1_piecewise_prefix t₀ hh q v (m + 1) (by omega)
      (fun k hk ↦ hpan k (by omega))
    obtain ⟨hc_right, hd_right⟩ := panel_cubic_contDiffOn t₀ hh q v (m + 1)
      (hpan (m + 1) (by omega))
    set b := t₀ + ((m + 1 : ℕ) : ℝ) * h
    set c := t₀ + ((m + 2 : ℕ) : ℝ) * h
    have hab : t₀ < b := by
      dsimp [b]; have : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) * h := by positivity
      linarith
    have hbc : b < c := by dsimp [b, c]; push_cast; linarith
    have hmatch : derivWithin f (Set.Icc t₀ b) b =
        deriv (panelCubicHermite h (q (m + 1)) (v (m + 1)) (q (m + 2)) (v (m + 2))) (b - b) := by
      rw [hd_left m (by omega) b ⟨by dsimp [b]; push_cast; linarith, le_rfl⟩,
        show b - (t₀ + (m : ℝ) * h) = h by dsimp [b]; push_cast; ring,
        deriv_panelCubicHermite_right hh.ne', sub_self, deriv_panelCubicHermite_zero hh.ne']
    obtain ⟨hglue_c1, hglue_d⟩ := c1_glue_closed_intervals hab hbc hc_left
      (fun t _ ↦ rfl) hc_right hd_right hmatch
    refine ⟨hglue_c1, fun k hk t ht ↦ ?_⟩
    have hkh : 0 ≤ (k : ℝ) * h := by positivity
    have hkm2 : ((k + 1 : ℕ) : ℝ) ≤ ((m + 2 : ℕ) : ℝ) := by exact_mod_cast hk
    rw [hglue_d t ⟨by linarith [ht.1], le_trans ht.2 (by dsimp [c]; nlinarith [hh])⟩]
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hk) with hk_lt | rfl
    · have hkm1 : ((k + 1 : ℕ) : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast hk_lt
      rw [ite_eq_left (le_trans ht.2 (by dsimp [b]; nlinarith [hh])), hd_left k hk_lt t ht]
    · rcases ht.1.eq_or_lt with rfl | hgt
      · rw [ite_eq_left le_rfl, hmatch]
      · rw [ite_eq_right (not_le_of_gt hgt)]

/-- **Global `C¹` regularity of uniform-grid piecewise cubic Hermite splines**: for `0 < h` and
every `N : ℕ`, `uniformHermiteSpline N t₀ h q v` is `C¹` on `[t₀, t₀ + N * h]`. -/
theorem contDiffOn_uniformHermiteSpline (N : ℕ) (t₀ : ℝ) {h : ℝ} (hh : 0 < h)
    (q v : ℕ → E) :
    ContDiffOn ℝ 1 (uniformHermiteSpline N t₀ h q v) (Set.Icc t₀ (t₀ + (N : ℝ) * h)) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · rw [show uniformHermiteSpline 0 t₀ h q v = fun _ ↦ q 0 from
      funext fun _ ↦ by simp [uniformHermiteSpline_def]]
    exact contDiffOn_const
  · exact (c1_piecewise_prefix t₀ hh q v N hN fun k hk _ ht ↦
      uniformHermiteSpline_eq_panel hk t₀ hh q v ht).1

/-- **Exact nodal position interpolation**: for `1 ≤ N`, `0 < h`, and every grid node `k ≤ N`,
`uniformHermiteSpline N t₀ h q v (t₀ + k * h) = q k`. -/
@[simp, grind =]
theorem uniformHermiteSpline_node {N k : ℕ} (hN : 1 ≤ N) (hk : k ≤ N) (t₀ : ℝ) {h : ℝ}
    (hh : 0 < h) (q v : ℕ → E) :
    uniformHermiteSpline N t₀ h q v (t₀ + (k : ℝ) * h) = q k := by
  rcases lt_or_eq_of_le hk with hk_lt | rfl
  · rw [uniformHermiteSpline_eq_panel hk_lt t₀ hh q v ⟨le_rfl, by push_cast; linarith⟩,
      sub_self, panelCubicHermite_zero hh.ne']
  · have hmem : t₀ + (k : ℝ) * h ∈
        Set.Icc (t₀ + ((k - 1 : ℕ) : ℝ) * h) (t₀ + ((k - 1 + 1 : ℕ) : ℝ) * h) := by
      rw [show k - 1 + 1 = k by omega, Nat.cast_sub hN, Nat.cast_one]; exact ⟨by linarith, le_rfl⟩
    rw [uniformHermiteSpline_eq_panel (by omega : k - 1 < k) t₀ hh q v hmem,
      show t₀ + (k : ℝ) * h - (t₀ + ((k - 1 : ℕ) : ℝ) * h) = h by
        rw [Nat.cast_sub hN, Nat.cast_one]; ring,
      panelCubicHermite_right hh.ne', show k - 1 + 1 = k by omega]

/-- **Exact nodal velocity interpolation**: for `1 ≤ N`, `0 < h`, and every grid node `k ≤ N`,
the within-interval derivative of `uniformHermiteSpline N t₀ h q v` on `[t₀, t₀ + N * h]` at
`t₀ + k * h` equals `v k`. -/
theorem derivWithin_uniformHermiteSpline_node {N k : ℕ} (hN : 1 ≤ N) (hk : k ≤ N)
    (t₀ : ℝ) {h : ℝ} (hh : 0 < h) (q v : ℕ → E) :
    derivWithin (uniformHermiteSpline N t₀ h q v)
      (Set.Icc t₀ (t₀ + (N : ℝ) * h)) (t₀ + (k : ℝ) * h) = v k := by
  have hd := (c1_piecewise_prefix t₀ hh q v N hN fun j hj _ ht ↦
    uniformHermiteSpline_eq_panel hj t₀ hh q v ht).2
  rcases lt_or_eq_of_le hk with hk_lt | rfl
  · rw [hd k hk_lt _ ⟨le_rfl, by push_cast; linarith⟩, sub_self,
      deriv_panelCubicHermite_zero hh.ne']
  · have hmem : t₀ + (k : ℝ) * h ∈
        Set.Icc (t₀ + ((k - 1 : ℕ) : ℝ) * h) (t₀ + ((k - 1 + 1 : ℕ) : ℝ) * h) := by
      rw [show k - 1 + 1 = k by omega, Nat.cast_sub hN, Nat.cast_one]; exact ⟨by linarith, le_rfl⟩
    rw [hd (k - 1) (by omega) _ hmem,
      show t₀ + (k : ℝ) * h - (t₀ + ((k - 1 : ℕ) : ℝ) * h) = h by
        rw [Nat.cast_sub hN, Nat.cast_one]; ring,
      deriv_panelCubicHermite_right hh.ne', show k - 1 + 1 = k by omega]

end VectorValued

/-! ### Scalar Polynomial Unisolvency -/

/-- **Zero-jet vanishing theorem**: for `1 ≤ n` and `h ≠ 0`, any polynomial `P : ℝ[X]` of degree at
most `2 * n - 1` whose derivatives of order `k < n` vanish at both `0` and `h` equals `0`. -/
theorem eq_zero_of_natDegree_le_of_iteratedDeriv_eq_zero {n : ℕ} (hn : 1 ≤ n) {h : ℝ}
    (hh : h ≠ 0) {P : ℝ[X]} (hdeg : P.natDegree ≤ 2 * n - 1)
    (h0 : ∀ k < n, iteratedDeriv k (fun t : ℝ ↦ P.eval t) 0 = 0)
    (hh_jet : ∀ k < n, iteratedDeriv k (fun t : ℝ ↦ P.eval t) h = 0) :
    P = 0 := by
  have hdvd_at (c : ℝ) (hc : ∀ k < n, iteratedDeriv k (fun t : ℝ ↦ P.eval t) c = 0) :
      (Polynomial.X - Polynomial.C c) ^ n ∣ P := by
    rw [Polynomial.X_sub_C_pow_dvd_iff_forall_eval_hasseDeriv_eq_zero]
    intro k hk; have hkc := hc k hk
    rw [Polynomial.iteratedDeriv_eq_factorial_mul_eval_hasseDeriv] at hkc
    exact (mul_eq_zero.mp hkc).resolve_left (Nat.cast_ne_zero.mpr k.factorial_ne_zero)
  have hcop_lin : IsCoprime (Polynomial.X : ℝ[X]) (Polynomial.X - Polynomial.C h) := by
    simpa using Polynomial.isCoprime_X_sub_C_of_isUnit_sub (a := (0 : ℝ)) (b := h)
      (by simpa using neg_ne_zero.mpr hh : IsUnit ((0 : ℝ) - h))
  have hprod_dvd : Polynomial.X ^ n * (Polynomial.X - Polynomial.C h) ^ n ∣ P :=
    hcop_lin.pow.mul_dvd (by simpa using hdvd_at 0 h0) (hdvd_at h hh_jet)
  by_contra hP0
  have hle := Polynomial.natDegree_le_of_dvd hprod_dvd hP0
  rw [Polynomial.natDegree_mul (Polynomial.monic_X_pow n).ne_zero
    ((Polynomial.monic_X_sub_C h).pow n).ne_zero, Polynomial.natDegree_X_pow,
    (Polynomial.monic_X_sub_C h).natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one] at hle
  omega

private noncomputable def scaledHermitePoly (n : ℕ) (h : ℝ) (c₀ c₁ : ℕ → ℝ) : ℝ[X] :=
  ∑ j ∈ Finset.range n,
    (Polynomial.C (c₀ j * h ^ j) *
        (Polynomial.unitHermiteBasis n j).comp (Polynomial.C h⁻¹ * Polynomial.X) +
      Polynomial.C (c₁ j * h ^ j) *
        (Polynomial.unitHermiteBasisRight n j).comp (Polynomial.C h⁻¹ * Polynomial.X))

private theorem natDegree_scaledHermitePoly_le {n : ℕ} (hn : 1 ≤ n) (h : ℝ) (c₀ c₁ : ℕ → ℝ) :
    (scaledHermitePoly n h c₀ c₁).natDegree ≤ 2 * n - 1 := by
  have hS := (Polynomial.natDegree_C_mul_le h⁻¹ Polynomial.X).trans Polynomial.natDegree_X_le
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun j _ ↦
    Polynomial.natDegree_add_le_of_degree_le
      ((Polynomial.natDegree_C_mul_le _ _).trans (Polynomial.natDegree_comp_le.trans
        (Nat.mul_le_mul (Polynomial.natDegree_unitHermiteBasis_le hn j) hS |>.trans_eq
          (mul_one _))))
      ((Polynomial.natDegree_C_mul_le _ _).trans (Polynomial.natDegree_comp_le.trans
        (Nat.mul_le_mul (Polynomial.natDegree_unitHermiteBasisRight_le hn j) hS |>.trans_eq
          (mul_one _))))

private theorem eval_scaledHermitePoly (n : ℕ) {h : ℝ} (hh : h ≠ 0) (c₀ c₁ : ℕ → ℝ) :
    (fun t : ℝ ↦ (scaledHermitePoly n h c₀ c₁).eval t) = twoPointHermiteInterp n h c₀ c₁ := by
  ext t
  simp only [scaledHermitePoly, twoPointHermiteInterp_def, Polynomial.eval_finsetSum,
    Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_comp,
    Polynomial.eval_X, smul_eq_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hermiteBasisLeft_def, hermiteBasisRight_eq_eval_unitHermiteBasisRight n j hh, div_eq_inv_mul]
  ring

/-- **Existence and uniqueness of the scalar two-point Hermite interpolating polynomial**: for
`1 ≤ n` and `h ≠ 0`, given endpoint jet data `c₀, c₁ : ℕ → ℝ`, there exists a unique polynomial
`P : ℝ[X]` of degree at most `2 * n - 1` matching `c₀ k` at `0` and `c₁ k` at `h` for `k < n`. -/
theorem existsUnique_twoPointHermitePoly {n : ℕ} (hn : 1 ≤ n) {h : ℝ} (hh : h ≠ 0)
    (c₀ c₁ : ℕ → ℝ) :
    ∃! P : ℝ[X], P.natDegree ≤ 2 * n - 1 ∧
      (∀ k < n, iteratedDeriv k (fun t : ℝ ↦ P.eval t) 0 = c₀ k) ∧
      (∀ k < n, iteratedDeriv k (fun t : ℝ ↦ P.eval t) h = c₁ k) := by
  let P₀ := scaledHermitePoly n h c₀ c₁
  have hP₀_deg := natDegree_scaledHermitePoly_le hn h c₀ c₁
  have hP₀_eval := eval_scaledHermitePoly n hh c₀ c₁
  refine ⟨P₀, ⟨hP₀_deg, fun k hk ↦ ?_, fun k hk ↦ ?_⟩, fun Q ⟨hQ_deg, hQ0, hQh⟩ ↦ ?_⟩
  · rw [hP₀_eval]; exact iteratedDeriv_twoPointHermiteInterp_zero hh c₀ c₁ hk
  · rw [hP₀_eval]; exact iteratedDeriv_twoPointHermiteInterp_right hh c₀ c₁ hk
  · symm; rw [← sub_eq_zero]
    have hsub : (fun t : ℝ ↦ (P₀ - Q).eval t) = (fun t ↦ P₀.eval t) - fun t ↦ Q.eval t := by
      ext t; simp
    refine eq_zero_of_natDegree_le_of_iteratedDeriv_eq_zero hn hh
      ((Polynomial.natDegree_sub_le P₀ Q).trans (max_le hP₀_deg hQ_deg))
      (fun k hk ↦ ?_) (fun k hk ↦ ?_)
    · rw [hsub, iteratedDeriv_sub (P₀.contDiff_eval_real k).contDiffAt
        (Q.contDiff_eval_real k).contDiffAt, hP₀_eval,
        iteratedDeriv_twoPointHermiteInterp_zero hh c₀ c₁ hk, hQ0 k hk, sub_self]
    · rw [hsub, iteratedDeriv_sub (P₀.contDiff_eval_real k).contDiffAt
        (Q.contDiff_eval_real k).contDiffAt, hP₀_eval,
        iteratedDeriv_twoPointHermiteInterp_right hh c₀ c₁ hk, hQh k hk, sub_self]

/-! ### Part 3: Interval-Scaled Shifted Legendre Polynomials and `L²(0..h)` Orthogonality -/

/-- Interval-scaled shifted Legendre polynomial on `[0, h]`, normalized to equal `+1` at `t = h`
when `h ≠ 0`: `(-1) ^ j * Polynomial.aeval (t / h) (Polynomial.shiftedLegendre j)`. -/
noncomputable def intervalShiftedLegendre (j : ℕ) (h t : ℝ) : ℝ :=
  (-1 : ℝ) ^ j * Polynomial.aeval (t / h) (Polynomial.shiftedLegendre j)

theorem intervalShiftedLegendre_def (j : ℕ) (h t : ℝ) :
    intervalShiftedLegendre j h t =
      (-1 : ℝ) ^ j * Polynomial.aeval (t / h) (Polynomial.shiftedLegendre j) := rfl

@[simp, grind =]
theorem intervalShiftedLegendre_zero (h t : ℝ) : intervalShiftedLegendre 0 h t = 1 := by
  simp [intervalShiftedLegendre_def, Polynomial.shiftedLegendre]

@[simp, grind =]
theorem intervalShiftedLegendre_one {h : ℝ} (hh : h ≠ 0) (t : ℝ) :
    intervalShiftedLegendre 1 h t = (2 * t - h) / h := by
  rw [intervalShiftedLegendre_def, Polynomial.shiftedLegendre]
  simp only [Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton, map_add, map_mul,
    Polynomial.aeval_C, Polynomial.aeval_X, pow_zero, pow_one]
  norm_num; field_simp [hh]; ring

/-- Degree-`2` interval-scaled shifted Legendre polynomial: `6 * (t / h) ^ 2 - 6 * (t / h) + 1`. -/
theorem intervalShiftedLegendre_two (h t : ℝ) :
    intervalShiftedLegendre 2 h t = 6 * (t / h) ^ 2 - 6 * (t / h) + 1 := by
  rw [intervalShiftedLegendre_def, Polynomial.shiftedLegendre]
  simp only [Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton, map_add, map_mul,
    map_pow, Polynomial.aeval_C, Polynomial.aeval_X, pow_zero, pow_one]
  have hc : Nat.choose 4 2 = 6 := by decide
  norm_num [hc]; ring

/-- Reflection symmetry of `intervalShiftedLegendre` on `[0, h]` for `h ≠ 0`:
`intervalShiftedLegendre j h (h - t) = (-1) ^ j * intervalShiftedLegendre j h t`. -/
theorem intervalShiftedLegendre_sub (j : ℕ) {h : ℝ} (hh : h ≠ 0) (t : ℝ) :
    intervalShiftedLegendre j h (h - t) = (-1 : ℝ) ^ j * intervalShiftedLegendre j h t := by
  rw [intervalShiftedLegendre_def, intervalShiftedLegendre_def,
    show (h - t) / h = 1 - t / h by field_simp [hh]]
  have hsymm := Polynomial.shiftedLegendre_eval_symm j (1 - t / h)
  rw [sub_sub_cancel] at hsymm; rw [← hsymm]

@[simp, grind =]
theorem intervalShiftedLegendre_eval_right (j : ℕ) {h : ℝ} (hh : h ≠ 0) :
    intervalShiftedLegendre j h h = 1 := by
  rw [intervalShiftedLegendre_def, div_self hh]
  have hsymm := Polynomial.shiftedLegendre_eval_symm j (0 : ℝ)
  rw [sub_zero, Polynomial.aeval_def, Polynomial.eval₂_at_zero,
    Polynomial.coeff_shiftedLegendre] at hsymm
  simpa using hsymm.symm

@[simp, grind =]
theorem intervalShiftedLegendre_eval_zero (j : ℕ) {h : ℝ} (hh : h ≠ 0) :
    intervalShiftedLegendre j h 0 = (-1 : ℝ) ^ j := by
  simpa [sub_self, intervalShiftedLegendre_eval_right j hh] using intervalShiftedLegendre_sub j hh h

private noncomputable def shiftedLegendreRealPoly (n : ℕ) : ℝ[X] :=
  (Polynomial.shiftedLegendre n).map (Int.castRingHom ℝ)

private theorem eval_shiftedLegendreRealPoly (n : ℕ) (x : ℝ) :
    (shiftedLegendreRealPoly n).eval x = Polynomial.aeval x (Polynomial.shiftedLegendre n) := by
  rw [shiftedLegendreRealPoly, ← algebraMap_int_eq, Polynomial.eval_map_algebraMap]

private theorem natDegree_shiftedLegendreRealPoly (n : ℕ) :
    (shiftedLegendreRealPoly n).natDegree = n := by
  rw [shiftedLegendreRealPoly, Polynomial.natDegree_map_eq_of_injective Int.cast_injective,
    Polynomial.natDegree_shiftedLegendre]

private theorem map_iterate_derivative_int (k : ℕ) (p : ℤ[X]) :
    (Polynomial.derivative^[k] p).map (Int.castRingHom ℝ) =
      Polynomial.derivative^[k] (p.map (Int.castRingHom ℝ)) := by
  induction k generalizing p with
  | zero => rfl
  | succ k ih => simp only [Function.iterate_succ_apply]; rw [ih, Polynomial.derivative_map]

private theorem factorial_mul_shiftedLegendreRealPoly (n : ℕ) :
    Polynomial.C (Nat.factorial n : ℝ) * shiftedLegendreRealPoly n =
      Polynomial.derivative^[n] (Polynomial.X ^ n * (1 - Polynomial.X) ^ n) := by
  have h := congrArg (Polynomial.map (Int.castRingHom ℝ))
    (Polynomial.factorial_mul_shiftedLegendre_eq n)
  rw [Polynomial.map_mul, Polynomial.map_natCast, map_iterate_derivative_int] at h
  simpa [shiftedLegendreRealPoly, Polynomial.C_eq_natCast] using h

private theorem exists_mul_iterate_derivative_rodrigues :
    ∀ (k a b : ℕ), k ≤ a → k ≤ b →
      ∃ r : ℝ[X], Polynomial.derivative^[k] (Polynomial.X ^ a * (1 - Polynomial.X) ^ b) =
        Polynomial.X ^ (a - k) * (1 - Polynomial.X) ^ (b - k) * r
  | 0, _, _, _, _ => ⟨1, by simp⟩
  | k + 1, a, b, ha, hb => by
    obtain ⟨r, hr⟩ := exists_mul_iterate_derivative_rodrigues k a b
      (Nat.le_of_succ_le ha) (Nat.le_of_succ_le hb)
    refine ⟨((Polynomial.C ((a - (k + 1) + 1 : ℕ) : ℝ) * (1 - Polynomial.X) -
        Polynomial.C ((b - (k + 1) + 1 : ℕ) : ℝ) * Polynomial.X) * r +
        Polynomial.X * (1 - Polynomial.X) * r.derivative), ?_⟩
    rw [Function.iterate_succ_apply', hr, show a - k = a - (k + 1) + 1 by omega,
      show b - k = b - (k + 1) + 1 by omega]
    simp only [Polynomial.derivative_mul, Polynomial.derivative_pow, Polynomial.derivative_X,
      Polynomial.derivative_sub, Polynomial.derivative_one, zero_sub, mul_one, mul_neg,
      Nat.add_sub_cancel, Polynomial.C_eq_natCast]; ring

private theorem integral_poly_ibp_zero_one {u v : ℝ[X]}
    (hu0 : u.eval 0 = 0) (hu1 : u.eval 1 = 0) :
    ∫ x in (0 : ℝ)..1, u.derivative.eval x * v.eval x =
      -∫ x in (0 : ℝ)..1, u.eval x * v.derivative.eval x := by
  have hcont (p : ℝ[X]) : Continuous fun x : ℝ ↦ p.eval x :=
    continuous_iff_continuousAt.mpr fun x ↦ (p.hasDerivAt x).continuousAt
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := (0 : ℝ)) (b := 1)
    (u := fun x ↦ v.eval x) (u' := fun x ↦ v.derivative.eval x)
    (v := fun x ↦ u.eval x) (v' := fun x ↦ u.derivative.eval x)
    (fun x _ ↦ v.hasDerivAt x) (fun x _ ↦ u.hasDerivAt x)
    ((hcont v.derivative).intervalIntegrable _ _) ((hcont u.derivative).intervalIntegrable _ _)
  simp only [hu0, hu1, mul_zero, sub_self, zero_sub] at hibp
  simpa only [mul_comm] using hibp

private theorem integral_rodrigues_ibp (n : ℕ) :
    ∀ k ≤ n, ∀ q : ℝ[X],
      ∫ x in (0 : ℝ)..1,
          (Polynomial.derivative^[n] (Polynomial.X ^ n * (1 - Polynomial.X) ^ n)).eval x *
            q.eval x =
        (-1 : ℝ) ^ k * ∫ x in (0 : ℝ)..1,
          (Polynomial.derivative^[n - k] (Polynomial.X ^ n * (1 - Polynomial.X) ^ n)).eval x *
            (Polynomial.derivative^[k] q).eval x
  | 0, _, _ => by simp
  | k + 1, hk, q => by
    rw [integral_rodrigues_ibp n k (Nat.le_of_succ_le hk) q]
    have hlt : n - (k + 1) < n := by omega
    obtain ⟨r, hr⟩ := exists_mul_iterate_derivative_rodrigues (n - (k + 1)) n n hlt.le hlt.le
    have hpos : n - (n - (k + 1)) ≠ 0 := by omega
    rw [show n - k = n - (k + 1) + 1 by omega, Function.iterate_succ_apply',
      integral_poly_ibp_zero_one (by simp [hr, zero_pow hpos]) (by simp [hr, zero_pow hpos]),
      ← Function.iterate_succ_apply' Polynomial.derivative k q]
    ring

private theorem integral_pow_mul_one_sub_pow_div_factorial (a b : ℕ) :
    ∫ x in (0 : ℝ)..1, (x ^ a / (a.factorial : ℝ)) * ((1 - x) ^ b / (b.factorial : ℝ)) =
      ((Nat.factorial (a + b + 1) : ℝ))⁻¹ := by
  induction b generalizing a with
  | zero =>
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, mul_one, add_zero]
    rw [intervalIntegral.integral_div, integral_pow, zero_pow (Nat.succ_ne_zero a), sub_zero,
      one_pow, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    have ha1 : (a : ℝ) + 1 ≠ 0 := by positivity
    have haf : (a.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr a.factorial_ne_zero
    field_simp
  | succ b ih =>
    let F : ℝ → ℝ := fun x ↦
      (x ^ (a + 1) / ((a + 1).factorial : ℝ)) * ((1 - x) ^ (b + 1) / ((b + 1).factorial : ℝ))
    let f₁ : ℝ → ℝ := fun x ↦
      (x ^ a / (a.factorial : ℝ)) * ((1 - x) ^ (b + 1) / ((b + 1).factorial : ℝ))
    let f₂ : ℝ → ℝ := fun x ↦
      (x ^ (a + 1) / ((a + 1).factorial : ℝ)) * ((1 - x) ^ b / (b.factorial : ℝ))
    have hpow_div (m : ℕ) (u : ℝ) :
        HasDerivAt (fun s : ℝ ↦ s ^ (m + 1) / ((m + 1).factorial : ℝ))
          (u ^ m / (m.factorial : ℝ)) u := by
      refine ((hasDerivAt_pow (m + 1) u).div_const ((m + 1).factorial : ℝ)).congr_deriv ?_
      rw [Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul]
      have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      field_simp [hm1]
    have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt F (f₁ x - f₂ x) x := fun x _ ↦
      ((hpow_div a x).mul (by simpa using (hpow_div b (1 - x)).comp_const_sub 1 x)).congr_deriv
        (by dsimp [f₁, f₂]; ring)
    have hint1 : IntervalIntegrable f₁ MeasureTheory.volume 0 1 :=
      Continuous.intervalIntegrable (by dsimp [f₁]; fun_prop) 0 1
    have hint2 : IntervalIntegrable f₂ MeasureTheory.volume 0 1 :=
      Continuous.intervalIntegrable (by dsimp [f₂]; fun_prop) 0 1
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hint1.sub hint2)
    rw [intervalIntegral.integral_sub hint1 hint2, show F 0 = 0 by simp [F],
      show F 1 = 0 by simp [F], sub_self] at hftc
    have heq : ∫ x in (0 : ℝ)..1, f₁ x = ∫ x in (0 : ℝ)..1, f₂ x := sub_eq_zero.mp hftc
    rw [show f₁ = fun x ↦ (x ^ a / (a.factorial : ℝ)) *
      ((1 - x) ^ (b + 1) / ((b + 1).factorial : ℝ)) from rfl] at heq
    rw [heq, ih (a + 1), show a + 1 + b + 1 = a + (b + 1) + 1 by omega]

private theorem integral_shiftedLegendreRealPoly_mul_unit (i j : ℕ) :
    ∫ x in (0 : ℝ)..1, (shiftedLegendreRealPoly i).eval x * (shiftedLegendreRealPoly j).eval x =
      if i = j then 1 / (2 * (i : ℝ) + 1) else 0 := by
  have hrod_ibp (m : ℕ) (q : ℝ[X]) : (m.factorial : ℝ) *
      ∫ x in (0 : ℝ)..1, (shiftedLegendreRealPoly m).eval x * q.eval x =
        (-1 : ℝ) ^ m * ∫ x in (0 : ℝ)..1,
          x ^ m * (1 - x) ^ m * (Polynomial.derivative^[m] q).eval x := by
    rw [← intervalIntegral.integral_const_mul]
    have hfun : (fun x : ℝ ↦ (m.factorial : ℝ) * ((shiftedLegendreRealPoly m).eval x * q.eval x)) =
        fun x ↦ (Polynomial.derivative^[m] (Polynomial.X ^ m * (1 - Polynomial.X) ^ m)).eval x *
          q.eval x := by
      ext x; have hx := congrArg (Polynomial.eval x) (factorial_mul_shiftedLegendreRealPoly m)
      simp only [Polynomial.eval_mul, Polynomial.eval_C] at hx; rw [← mul_assoc, hx]
    rw [hfun, integral_rodrigues_ibp m m le_rfl q, Nat.sub_self, Function.iterate_zero_apply]
    simp
  have hortho {m n : ℕ} (hmn : n < m) :
      ∫ x in (0 : ℝ)..1,
        (shiftedLegendreRealPoly m).eval x * (shiftedLegendreRealPoly n).eval x = 0 := by
    apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr m.factorial_ne_zero : (m.factorial : ℝ) ≠ 0)
    rw [hrod_ibp, Polynomial.iterate_derivative_eq_zero
      (by rwa [natDegree_shiftedLegendreRealPoly])]; simp
  rcases lt_trichotomy i j with hij | rfl | hji
  · rw [ite_eq_right hij.ne]; simpa [mul_comm] using hortho hij
  · rw [ite_eq_left rfl]
    have hfac : (i.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr i.factorial_ne_zero
    apply mul_left_cancel₀ (pow_ne_zero 2 hfac)
    have hderiv_self : Polynomial.derivative^[i] (shiftedLegendreRealPoly i) =
        Polynomial.C ((i.factorial : ℝ) * (-1 : ℝ) ^ i * (Nat.choose (2 * i) i : ℝ)) := by
      rw [← Polynomial.factorial_smul_hasseDeriv, LinearMap.smul_apply, nsmul_eq_mul]
      have hdeg : (Polynomial.hasseDeriv i (shiftedLegendreRealPoly i)).natDegree = 0 :=
        Nat.eq_zero_of_le_zero ((Polynomial.natDegree_hasseDeriv_le _ i).trans
          (by rw [natDegree_shiftedLegendreRealPoly]; omega))
      have hcoeff : (shiftedLegendreRealPoly i).coeff i =
          (-1 : ℝ) ^ i * (Nat.choose (2 * i) i : ℝ) := by
        rw [shiftedLegendreRealPoly, Polynomial.coeff_map, Polynomial.coeff_shiftedLegendre]
        simp [two_mul]
      rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg, Polynomial.hasseDeriv_coeff, zero_add,
        Nat.choose_self, Nat.cast_one, one_mul, hcoeff, ← Polynomial.C_eq_natCast,
        ← Polynomial.C_mul]
      ring_nf
    have hbeta : ∫ x in (0 : ℝ)..1, x ^ i * (1 - x) ^ i =
        (i.factorial : ℝ) ^ 2 / (Nat.factorial (2 * i + 1) : ℝ) := by
      have hb := integral_pow_mul_one_sub_pow_div_factorial i i
      have hrew : (fun x : ℝ ↦ (x ^ i / (i.factorial : ℝ)) * ((1 - x) ^ i / (i.factorial : ℝ))) =
          fun x ↦ ((i.factorial : ℝ) ^ 2)⁻¹ * (x ^ i * (1 - x) ^ i) := by ext x; field_simp [hfac]
      rw [hrew, intervalIntegral.integral_const_mul, ← two_mul] at hb
      apply mul_left_cancel₀ (inv_ne_zero (pow_ne_zero 2 hfac)); rw [hb]; field_simp [hfac]
    have hchoose : (Nat.choose (2 * i) i : ℝ) * (i.factorial : ℝ) ^ 2 =
        (Nat.factorial (2 * i) : ℝ) := by
      have hnat := Nat.choose_mul_factorial_mul_factorial
        (Nat.le_mul_of_pos_left i Nat.zero_lt_two)
      rw [show 2 * i - i = i by omega] at hnat
      have hcast : ((Nat.choose (2 * i) i * i.factorial * i.factorial : ℕ) : ℝ) =
          ((Nat.factorial (2 * i) : ℕ) : ℝ) := by exact_mod_cast hnat
      push_cast at hcast; linear_combination hcast
    have hsign : (-1 : ℝ) ^ i * (-1 : ℝ) ^ i = 1 := by
      rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
    have h1 := hrod_ibp i (shiftedLegendreRealPoly i)
    rw [hderiv_self] at h1
    simp only [Polynomial.eval_C, intervalIntegral.integral_mul_const, hbeta] at h1
    have h2i_fac : (Nat.factorial (2 * i) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (2 * i).factorial_ne_zero
    have h2i1 : (2 * (i : ℝ) + 1) ≠ 0 := by positivity
    calc ((i.factorial : ℝ) ^ 2) *
          ∫ x in (0 : ℝ)..1,
            (shiftedLegendreRealPoly i).eval x * (shiftedLegendreRealPoly i).eval x
        = (i.factorial : ℝ) * ((i.factorial : ℝ) *
            ∫ x in (0 : ℝ)..1,
              (shiftedLegendreRealPoly i).eval x * (shiftedLegendreRealPoly i).eval x) := by ring
      _ = (i.factorial : ℝ) * ((-1 : ℝ) ^ i * (((i.factorial : ℝ) ^ 2 /
            (Nat.factorial (2 * i + 1) : ℝ)) *
              ((i.factorial : ℝ) * (-1 : ℝ) ^ i * (Nat.choose (2 * i) i : ℝ)))) := by rw [h1]
      _ = ((i.factorial : ℝ) ^ 2) * (((-1 : ℝ) ^ i * (-1 : ℝ) ^ i) *
            (((Nat.choose (2 * i) i : ℝ) * (i.factorial : ℝ) ^ 2) /
              (Nat.factorial (2 * i + 1) : ℝ))) := by ring
      _ = ((i.factorial : ℝ) ^ 2) * ((Nat.factorial (2 * i) : ℝ) /
            (((2 * i + 1 : ℕ) : ℝ) * (Nat.factorial (2 * i) : ℝ))) := by
            rw [hsign, one_mul, hchoose, Nat.factorial_succ (2 * i), Nat.cast_mul]
      _ = ((i.factorial : ℝ) ^ 2) * (1 / (2 * (i : ℝ) + 1)) := by
            push_cast; field_simp [h2i_fac, h2i1]
  · rw [ite_eq_right hji.ne']; exact hortho hji

/-- **`L²(0..h)` orthogonality and squared norm of `intervalShiftedLegendre`**: for `h ≠ 0` and all
`i, j : ℕ`,
`∫ t in 0..h, intervalShiftedLegendre i h t * intervalShiftedLegendre j h t =
if i = j then h / (2 * i + 1) else 0`. -/
theorem integral_intervalShiftedLegendre_mul (i j : ℕ) {h : ℝ} (hh : h ≠ 0) :
    ∫ t in (0 : ℝ)..h, intervalShiftedLegendre i h t * intervalShiftedLegendre j h t =
      if i = j then h / (2 * (i : ℝ) + 1) else 0 := by
  have hfun : (fun t : ℝ ↦ intervalShiftedLegendre i h t * intervalShiftedLegendre j h t) =
      fun t : ℝ ↦ ((-1 : ℝ) ^ i * (-1 : ℝ) ^ j) *
        ((shiftedLegendreRealPoly i).eval (t / h) * (shiftedLegendreRealPoly j).eval (t / h)) := by
    ext t
    rw [intervalShiftedLegendre_def, intervalShiftedLegendre_def, eval_shiftedLegendreRealPoly,
      eval_shiftedLegendreRealPoly]; ring
  rw [hfun, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_div (f := fun x : ℝ ↦
      (shiftedLegendreRealPoly i).eval x * (shiftedLegendreRealPoly j).eval x) hh,
    zero_div, div_self hh, smul_eq_mul, integral_shiftedLegendreRealPoly_mul_unit]
  by_cases hij : i = j
  · subst hij
    have hsign : (-1 : ℝ) ^ i * (-1 : ℝ) ^ i = 1 := by
      rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
    rw [ite_eq_left rfl, ite_eq_left rfl]; linear_combination (h / (2 * (i : ℝ) + 1)) * hsign
  · simp [hij]

/-! ### Non-Vacuity, Exactness, and Sharpness Witnesses -/

/-- **Positive exactness witness**: every scalar polynomial `P : ℝ[X]` of degree at most `3` is
reproduced identically by `panelCubicHermite` on `[0, h]` (`h ≠ 0`) from its endpoint values and
derivatives. -/
theorem panelCubicHermite_poly_reproduce {h : ℝ} (hh : h ≠ 0) {P : ℝ[X]}
    (hP : P.natDegree ≤ 3) (t : ℝ) :
    panelCubicHermite h (P.eval 0) (P.derivative.eval 0) (P.eval h) (P.derivative.eval h) t =
      P.eval t := by
  let c₀ : ℕ → ℝ := fun j ↦ if j = 0 then P.eval 0 else P.derivative.eval 0
  let c₁ : ℕ → ℝ := fun j ↦ if j = 0 then P.eval h else P.derivative.eval h
  obtain ⟨Q, _, hQ_uniq⟩ := existsUnique_twoPointHermitePoly (n := 2) (by omega) hh c₀ c₁
  have hP_jet (c : ℝ) : ∀ k < 2, iteratedDeriv k (fun s : ℝ ↦ P.eval s) c =
      if k = 0 then P.eval c else P.derivative.eval c := fun k hk ↦ by
    interval_cases k <;> simp
  have hPQ : P = Q := hQ_uniq P ⟨hP, hP_jet 0, hP_jet h⟩
  have hP₀_eval := eval_scaledHermitePoly 2 hh c₀ c₁
  have hP₀Q : scaledHermitePoly 2 h c₀ c₁ = Q :=
    hQ_uniq _ ⟨natDegree_scaledHermitePoly_le (by omega) h c₀ c₁,
      fun k hk ↦ by rw [hP₀_eval]; exact iteratedDeriv_twoPointHermiteInterp_zero hh c₀ c₁ hk,
      fun k hk ↦ by rw [hP₀_eval]; exact iteratedDeriv_twoPointHermiteInterp_right hh c₀ c₁ hk⟩
  rw [panelCubicHermite_eq_twoPointHermiteInterp hh, ← congrFun hP₀_eval t, hP₀Q, ← hPQ]

/-- **Sharp degree-`2n` barrier witness (`n = 2`)**: for `h ≠ 0`, the quartic bubble polynomial
`B(t) = t ^ 2 * (t - h) ^ 2` has vanishing endpoint values and first derivatives at `0` and `h`
(so its cubic Hermite interpolant vanishes identically), yet its midpoint error at `t = h / 2` is
`h ^ 4 / 16 > 0`. -/
theorem quartic_bubble_cubicHermite_error_pos {h : ℝ} (hh : h ≠ 0) :
    let B : ℝ → ℝ := fun t ↦ t ^ 2 * (t - h) ^ 2
    B 0 = 0 ∧ deriv B 0 = 0 ∧ B h = 0 ∧ deriv B h = 0 ∧
      B (h / 2) - panelCubicHermite h (B 0) (deriv B 0) (B h) (deriv B h) (h / 2) = h ^ 4 / 16 ∧
      0 < h ^ 4 / 16 := by
  intro B
  let Bp : ℝ[X] := Polynomial.X ^ 2 * (Polynomial.X - Polynomial.C h) ^ 2
  have hBp : B = fun t ↦ Bp.eval t := by ext t; simp [B, Bp]
  have hdB : ∀ t : ℝ, deriv B t = Bp.derivative.eval t := fun t ↦ by rw [hBp]; exact Bp.deriv
  have hB0 : B 0 = 0 := by simp [B]
  have hdB0 : deriv B 0 = 0 := by
    rw [hdB]; simp [Bp, Polynomial.derivative_mul, Polynomial.derivative_pow]
  have hBh : B h = 0 := by simp [B]
  have hdBh : deriv B h = 0 := by
    rw [hdB]; simp [Bp, Polynomial.derivative_mul, Polynomial.derivative_pow]
  refine ⟨hB0, hdB0, hBh, hdBh, ?_, by positivity⟩
  rw [hB0, hdB0, hBh, hdBh]
  simp only [panelCubicHermite_def, smul_zero, add_zero, sub_zero, B]; ring

/-- **Reflected-basis sign witness (`n = 2, j = 1`)**: for `h ≠ 0`, at `t = h` the signed cubic
right velocity basis `hermiteBasisRight 2 1 h` has derivative `+1`, whereas the un-signed reflection
`t ↦ hermiteBasisLeft 2 1 h (h - t)` has derivative `-1 ≠ 1`. -/
theorem deriv_hermiteBasisRight_vs_reflected_left_two_one {h : ℝ} (hh : h ≠ 0) :
    deriv (hermiteBasisRight 2 1 h) h = 1 ∧
      deriv (fun t ↦ hermiteBasisLeft 2 1 h (h - t)) h = -1 ∧
      deriv (fun t ↦ hermiteBasisLeft 2 1 h (h - t)) h ≠ deriv (hermiteBasisRight 2 1 h) h := by
  have h1 : deriv (hermiteBasisRight 2 1 h) h = 1 := by
    simpa using iteratedDeriv_hermiteBasisRight_right (n := 2) (j := 1) (k := 1) hh
      (by omega) (by omega)
  have h2 : deriv (fun t ↦ hermiteBasisLeft 2 1 h (h - t)) h = -1 := by
    simpa using iteratedDeriv_hermiteBasisLeft_sub_right (n := 2) (j := 1) (k := 1) hh
      (by omega) (by omega)
  exact ⟨h1, h2, by rw [h1, h2]; norm_num⟩

/-- **Positive `L²(0..h)` norm witness**: for `0 < h` and every degree `i : ℕ`, the interval-scaled
shifted Legendre polynomial `intervalShiftedLegendre i h` has strictly positive squared `L²(0..h)`
norm `h / (2 * i + 1) > 0`. -/
theorem integral_intervalShiftedLegendre_sq_pos (i : ℕ) {h : ℝ} (hh : 0 < h) :
    (∫ t in (0 : ℝ)..h, intervalShiftedLegendre i h t ^ 2) = h / (2 * (i : ℝ) + 1) ∧
      0 < ∫ t in (0 : ℝ)..h, intervalShiftedLegendre i h t ^ 2 := by
  have heq : (∫ t in (0 : ℝ)..h, intervalShiftedLegendre i h t ^ 2) = h / (2 * (i : ℝ) + 1) := by
    simpa [sq] using integral_intervalShiftedLegendre_mul i i hh.ne'
  exact ⟨heq, heq.symm ▸ by positivity⟩

end NumericalAnalysis

end

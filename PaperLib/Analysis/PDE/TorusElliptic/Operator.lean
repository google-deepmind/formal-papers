module

public import PaperLib.Analysis.Sobolev.PeriodicBox.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Homogeneous Elliptic Differential Operators on the Flat Torus

This module develops multi-index Fourier differential operators $D^\alpha = (-i \partial)^\alpha$
on $\mathbb{R}^N$, $2\pi\mathbb{Z}^N$-periodicity and integration by parts over the fundamental
torus box $(-\pi, \pi)^N$, and constant-coefficient homogeneous elliptic differential operators
$A(D) = \sum_{|\alpha| = m} a_\alpha D^\alpha$ with spectral symbol equivalence bounds.

## Main definitions

* `PaperLib.TorusElliptic.multiOrder`, `PaperLib.TorusElliptic.multiIndexFinset`,
  `PaperLib.TorusElliptic.multiPow`: multi-indices of order `m` and real monomials.
* `PaperLib.TorusElliptic.coordDeriv`, `PaperLib.TorusElliptic.fourierPartialOp`,
  `PaperLib.TorusElliptic.multiPartialOp`, `PaperLib.TorusElliptic.torusChar`: coordinate and
  multi-index Fourier partial operators and plane-wave characters.
* `PaperLib.TorusElliptic.torusBox`, `PaperLib.TorusElliptic.IsTwoPiPeriodic`: fundamental cube
  `(-π, π)^N` and `2πℤ^N`-periodicity.
* `PaperLib.TorusElliptic.HomogEllipticOp`, `PaperLib.TorusElliptic.HomogEllipticOp.symbol`,
  `PaperLib.TorusElliptic.HomogEllipticOp.apply`, `PaperLib.TorusElliptic.negLaplacianOp`,
  `PaperLib.TorusElliptic.diagEvenPowOp`: homogeneous elliptic differential operators, their
  principal symbols, and concrete diagonal examples.

## Main results

* `PaperLib.TorusElliptic.multiPartialOp_torusChar`,
  `PaperLib.TorusElliptic.integral_fourierPartialOp_mul_torusChar`,
  `PaperLib.TorusElliptic.integral_multiPartialOp_mul_torusChar`,
  `PaperLib.TorusElliptic.integral_fourierPartialOp_mul_conj`,
  `PaperLib.TorusElliptic.integral_multiPartialOp_mul_conj`: Fourier character eigenvalue
  formulas and periodic integration by parts / formal self-adjointness on `torusBox N`.
* `PaperLib.TorusElliptic.HomogEllipticOp.even_order`,
  `PaperLib.TorusElliptic.HomogEllipticOp.symbol_nonneg`,
  `PaperLib.TorusElliptic.HomogEllipticOp.exists_bounds_symbol`,
  `PaperLib.TorusElliptic.HomogEllipticOp.exists_sobolev_equiv_bounds`,
  `PaperLib.TorusElliptic.HomogEllipticOp.apply_torusChar`,
  `PaperLib.TorusElliptic.HomogEllipticOp.integral_apply_mul_torusChar`,
  `PaperLib.TorusElliptic.HomogEllipticOp.integral_apply_mul_conj`: evenness of order, two-sided
  symbol bounds, Sobolev weight equivalence, and spectral diagonalization / symmetry of `A(D)`.

## References

* L. Hörmander, *Linear Partial Differential Operators*, Springer, 1963.
* M. Ruzhansky and V. Turunen, *Pseudo-Differential Operators and Symmetries*, Birkhäuser, 2009.
* F. Trèves, *Introduction to Pseudodifferential and Fourier Integral Operators*, Springer, 1980.
* A. Bensoussan, J.-L. Lions, and G. Papanicolaou, *Asymptotic Analysis for Periodic
  Structures*, AMS, 2011.
* O. T. Muhiddinova, *Inverse problem for a subdiffusion equation with the Caputo derivative*,
  arXiv:2204.00355 (2022) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ContDiff Real

namespace PaperLib.TorusElliptic

/-! ### 1. Multi-Indices and Monomials -/

section MultiIndex

/-- The total order `|α| = ∑ j, α j` of a multi-index `α : Fin N → ℕ`. -/
def multiOrder {N : ℕ} (α : Fin N → ℕ) : ℕ := ∑ j : Fin N, α j

@[grind =] theorem multiOrder_def {N : ℕ} (α : Fin N → ℕ) :
    multiOrder α = ∑ j : Fin N, α j := by rfl

/-- Total order of a single-coordinate multi-index `Pi.single j k` is `k`. -/
@[simp] theorem multiOrder_single {N : ℕ} (j : Fin N) (k : ℕ) :
    multiOrder (Pi.single j k : Fin N → ℕ) = k := by simp [multiOrder_def]

/-- The finite set of all multi-indices `α : Fin N → ℕ` of total order `m`. -/
def multiIndexFinset (N m : ℕ) : Finset (Fin N → ℕ) :=
  (Fintype.piFinset fun _ : Fin N ↦ Finset.range (m + 1)).filter fun α ↦ ∑ j, α j = m

theorem multiIndexFinset_def (N m : ℕ) :
    multiIndexFinset N m =
      (Fintype.piFinset fun _ : Fin N ↦ Finset.range (m + 1)).filter fun α ↦ ∑ j, α j = m := by
  rfl

@[simp, grind =] theorem mem_multiIndexFinset {N m : ℕ} {α : Fin N → ℕ} :
    α ∈ multiIndexFinset N m ↔ ∑ j, α j = m := by
  rw [multiIndexFinset_def, Finset.mem_filter, Fintype.mem_piFinset]
  refine ⟨fun h ↦ h.2, fun h ↦ ⟨fun j ↦ Finset.mem_range.2 ?_, h⟩⟩
  calc α j ≤ ∑ i, α i := Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
    _ = m := h
    _ < m + 1 := Nat.lt_succ_self m

/-- Every single-coordinate multi-index `Pi.single j m` lies in `multiIndexFinset N m`. -/
theorem single_mem_multiIndexFinset {N : ℕ} (j : Fin N) (m : ℕ) :
    (Pi.single j m : Fin N → ℕ) ∈ multiIndexFinset N m := by
  rw [mem_multiIndexFinset]; simp

/-- The real monomial `ξ^α = ∏ j, ξ j ^ α j` for `ξ : Fin N → ℝ` and `α : Fin N → ℕ`. -/
def multiPow {N : ℕ} (ξ : Fin N → ℝ) (α : Fin N → ℕ) : ℝ := ∏ j : Fin N, ξ j ^ α j

theorem multiPow_def {N : ℕ} (ξ : Fin N → ℝ) (α : Fin N → ℕ) :
    multiPow ξ α = ∏ j : Fin N, ξ j ^ α j := by rfl

@[simp, grind =] theorem multiPow_zero {N : ℕ} (ξ : Fin N → ℝ) : multiPow ξ 0 = 1 := by
  simp [multiPow_def]

@[simp, grind =] theorem multiPow_single {N : ℕ} (ξ : Fin N → ℝ) (j : Fin N) (k : ℕ) :
    multiPow ξ (Pi.single j k) = ξ j ^ k := by
  rw [multiPow_def, Finset.prod_eq_single j (fun i _ hij ↦ by simp [hij]) (by simp)]
  simp

/-- Evaluating `multiPow 0 α` vanishes when `α ≠ 0`. -/
theorem multiPow_zero_of_ne_zero {N : ℕ} {α : Fin N → ℕ} (hα : α ≠ 0) :
    multiPow (0 : Fin N → ℝ) α = 0 := by
  have hex : ∃ j : Fin N, α j ≠ 0 := by by_contra! h; exact hα (funext h)
  rcases hex with ⟨j, hj⟩
  exact Finset.prod_eq_zero (Finset.mem_univ j) (zero_pow hj)

/-- Scalar homogeneity of `multiPow`: `multiPow (c • ξ) α = c ^ (multiOrder α) * multiPow ξ α`. -/
theorem multiPow_smul {N : ℕ} (c : ℝ) (ξ : Fin N → ℝ) (α : Fin N → ℕ) :
    multiPow (c • ξ) α = c ^ (multiOrder α) * multiPow ξ α := by
  simp only [multiPow_def, multiOrder_def, Pi.smul_apply, smul_eq_mul, mul_pow,
    Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]

/-- Sign symmetry of `multiPow`: `multiPow (-ξ) α = (-1) ^ (multiOrder α) * multiPow ξ α`. -/
theorem multiPow_neg {N : ℕ} (ξ : Fin N → ℝ) (α : Fin N → ℕ) :
    multiPow (-ξ) α = (-1) ^ (multiOrder α) * multiPow ξ α := by
  rw [show -ξ = (-1 : ℝ) • ξ from funext fun _ ↦ by simp, multiPow_smul]

/-- Euclidean norm bound on `multiPow`: `|multiPow ξ α| ≤ (√(∑ j, ξ j ^ 2)) ^ (multiOrder α)`. -/
theorem abs_multiPow_le {N : ℕ} (ξ : Fin N → ℝ) (α : Fin N → ℕ) :
    |multiPow ξ α| ≤ (Real.sqrt (∑ j, ξ j ^ 2)) ^ (multiOrder α) := by
  rw [multiPow_def, Finset.abs_prod, multiOrder_def, ← Finset.prod_pow_eq_pow_sum]
  gcongr with j
  rw [abs_pow]
  refine pow_le_pow_left₀ (abs_nonneg _) ?_ (α j)
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (Finset.single_le_sum (fun i _ ↦ sq_nonneg (ξ i)) (Finset.mem_univ j))

/-- The monomial map `ξ ↦ multiPow ξ α` is continuous on `Fin N → ℝ`. -/
theorem continuous_multiPow {N : ℕ} (α : Fin N → ℕ) :
    Continuous (fun ξ : Fin N → ℝ ↦ multiPow ξ α) := by
  simp only [multiPow_def]; fun_prop

end MultiIndex

/-! ### 2. Coordinate Derivatives, Fourier Partial Operators, and Characters -/

section DifferentialOperators

private theorem hasDerivAt_update {N : ℕ} (x : Fin N → ℝ) (j : Fin N) (s : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Function.update x j t) (Pi.single j (1 : ℝ)) s := by
  have h : (fun t : ℝ ↦ Function.update x j t) =
      fun t : ℝ ↦ Function.update x j 0 + t • Pi.single j (1 : ℝ) := by
    ext t i; by_cases hi : i = j <;> simp [hi]
  rw [h]
  simpa using ((hasDerivAt_id s).smul_const (Pi.single j (1 : ℝ))).const_add (Function.update x j 0)

/-- Coordinate partial derivative `∂_{x_j} u` of `u : (Fin N → ℝ) → ℂ` at `x`. -/
def coordDeriv {N : ℕ} (j : Fin N) (u : (Fin N → ℝ) → ℂ) (x : Fin N → ℝ) : ℂ :=
  deriv (fun s : ℝ ↦ u (Function.update x j s)) (x j)

theorem coordDeriv_def {N : ℕ} (j : Fin N) (u : (Fin N → ℝ) → ℂ) (x : Fin N → ℝ) :
    coordDeriv j u x = deriv (fun s : ℝ ↦ u (Function.update x j s)) (x j) := by rfl

private theorem hasDerivAt_update_fderiv {N : ℕ} (j : Fin N) {u : (Fin N → ℝ) → ℂ} {x : Fin N → ℝ}
    (hu : DifferentiableAt ℝ u x) :
    HasDerivAt (fun s : ℝ ↦ u (Function.update x j s)) (fderiv ℝ u x (Pi.single j 1)) (x j) := by
  have h0 : HasFDerivAt u (fderiv ℝ u x) (Function.update x j (x j)) := by
    simpa [Function.update_eq_self] using hu.hasFDerivAt
  exact h0.comp_hasDerivAt (x j) (hasDerivAt_update x j (x j))

/-- For `u` differentiable at `x`, `coordDeriv j u x` equals `fderiv ℝ u x (Pi.single j 1)`. -/
theorem coordDeriv_eq_fderiv {N : ℕ} (j : Fin N) {u : (Fin N → ℝ) → ℂ} {x : Fin N → ℝ}
    (hu : DifferentiableAt ℝ u x) : coordDeriv j u x = fderiv ℝ u x (Pi.single j 1) := by
  rw [coordDeriv_def]; exact (hasDerivAt_update_fderiv j hu).deriv

/-- The slice `s ↦ u (Function.update x j s)` has derivative `coordDeriv j u x` at `x j`. -/
theorem hasDerivAt_update_coordDeriv {N : ℕ} (j : Fin N) {u : (Fin N → ℝ) → ℂ} {x : Fin N → ℝ}
    (hu : DifferentiableAt ℝ u x) :
    HasDerivAt (fun s : ℝ ↦ u (Function.update x j s)) (coordDeriv j u x) (x j) := by
  rw [coordDeriv_eq_fderiv j hu]; exact hasDerivAt_update_fderiv j hu

/-- If `u` is `C^{m + 1}`, then `coordDeriv j u` is `C^m`. -/
theorem contDiff_coordDeriv {N m : ℕ} {u : (Fin N → ℝ) → ℂ} (hu : ContDiff ℝ (m + 1 : ℕ) u)
    (j : Fin N) : ContDiff ℝ m (coordDeriv j u) := by
  have hd := hu.differentiable (by simp)
  rw [show coordDeriv j u = fun x ↦ fderiv ℝ u x (Pi.single j 1) from
    funext fun x ↦ coordDeriv_eq_fderiv j (hd x)]
  exact (hu.fderiv_right (m := (m : ℕ)) (by norm_cast)).clm_apply contDiff_const

/-- Scalar homogeneity of `coordDeriv` for any `c : ℂ`. -/
theorem coordDeriv_const_smul {N : ℕ} (j : Fin N) (c : ℂ) (u : (Fin N → ℝ) → ℂ)
    (x : Fin N → ℝ) : coordDeriv j (c • u) x = c * coordDeriv j u x := by
  rw [coordDeriv_def, coordDeriv_def]
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  · change deriv (fun s ↦ c * u (Function.update x j s)) (x j) =
      c * deriv (fun s ↦ u (Function.update x j s)) (x j)
    by_cases hg : DifferentiableAt ℝ (fun s ↦ u (Function.update x j s)) (x j)
    · exact (hg.hasDerivAt.const_mul c).deriv
    · have hcg : ¬ DifferentiableAt ℝ (fun s ↦ c * u (Function.update x j s)) (x j) := fun h ↦
        hg <| by simpa [← mul_assoc, inv_mul_cancel₀ hc] using h.const_mul c⁻¹
      rw [deriv_zero_of_not_differentiableAt hcg, deriv_zero_of_not_differentiableAt hg, mul_zero]

/-- Symmetry of mixed second-order coordinate derivatives on `C²` functions. -/
theorem coordDeriv_comm {N : ℕ} (i j : Fin N) {u : (Fin N → ℝ) → ℂ} (hu : ContDiff ℝ 2 u) :
    coordDeriv i (coordDeriv j u) = coordDeriv j (coordDeriv i u) := by
  funext x
  have h2 : ContDiffAt ℝ 2 u x := hu.contDiffAt
  have hd_fd : DifferentiableAt ℝ (fderiv ℝ u) x :=
    (h2.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have h1 (k : Fin N) : coordDeriv k u = fun y ↦ fderiv ℝ u y (Pi.single k 1) :=
    funext fun y ↦ coordDeriv_eq_fderiv k (hu.differentiable (by norm_num) y)
  have hdk (k : Fin N) : DifferentiableAt ℝ (coordDeriv k u) x := by
    rw [h1 k]; exact hd_fd.clm_apply (differentiableAt_const _)
  rw [coordDeriv_eq_fderiv i (hdk j), coordDeriv_eq_fderiv j (hdk i), h1 j, h1 i]
  simp only [fderiv_clm_apply hd_fd (differentiableAt_const _), fderiv_fun_const,
    ContinuousLinearMap.comp_zero, zero_add, ContinuousLinearMap.flip_apply]
  exact (h2.isSymmSndFDerivAt (by norm_num)).eq (Pi.single i 1) (Pi.single j 1)

/-- The Fourier coordinate differential operator `D_j = -i ∂_{x_j}`. -/
def fourierPartialOp {N : ℕ} (j : Fin N) (u : (Fin N → ℝ) → ℂ) (x : Fin N → ℝ) : ℂ :=
  (-Complex.I) * coordDeriv j u x

theorem fourierPartialOp_def {N : ℕ} (j : Fin N) (u : (Fin N → ℝ) → ℂ) (x : Fin N → ℝ) :
    fourierPartialOp j u x = (-Complex.I) * coordDeriv j u x := by rfl

/-- If `u` is `C^{m + 1}`, then `fourierPartialOp j u` is `C^m`. -/
theorem contDiff_fourierPartialOp {N m : ℕ} {u : (Fin N → ℝ) → ℂ}
    (hu : ContDiff ℝ (m + 1 : ℕ) u) (j : Fin N) : ContDiff ℝ m (fourierPartialOp j u) := by
  rw [show fourierPartialOp j u = fun x ↦ (-Complex.I) * coordDeriv j u x from
    funext (fourierPartialOp_def j u)]
  exact contDiff_const.mul (contDiff_coordDeriv hu j)

/-- Additivity of `fourierPartialOp j` on `C¹` functions. -/
theorem fourierPartialOp_add {N : ℕ} (j : Fin N) {u v : (Fin N → ℝ) → ℂ}
    (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v) :
    fourierPartialOp j (u + v) = fourierPartialOp j u + fourierPartialOp j v := by
  funext x
  have hdu := (hu.differentiable one_ne_zero) x
  have hdv := (hv.differentiable one_ne_zero) x
  simp only [fourierPartialOp_def, Pi.add_apply, coordDeriv_eq_fderiv j (hdu.add hdv),
    coordDeriv_eq_fderiv j hdu, coordDeriv_eq_fderiv j hdv, fderiv_add hdu hdv, add_apply, mul_add]

/-- Scalar linearity of `fourierPartialOp j` for any `c : ℂ`. -/
theorem fourierPartialOp_const_smul {N : ℕ} (j : Fin N) (c : ℂ) (u : (Fin N → ℝ) → ℂ) :
    fourierPartialOp j (c • u) = c • fourierPartialOp j u := by
  funext x
  simp only [fourierPartialOp_def, Pi.smul_apply, smul_eq_mul, coordDeriv_const_smul]; ring

/-- Conjugating a `C¹` function negates and conjugates `fourierPartialOp j`. -/
theorem fourierPartialOp_conj {N : ℕ} (j : Fin N) {u : (Fin N → ℝ) → ℂ} (hu : ContDiff ℝ 1 u)
    (x : Fin N → ℝ) :
    fourierPartialOp j (fun y ↦ starRingEnd ℂ (u y)) x =
      -starRingEnd ℂ (fourierPartialOp j u x) := by
  have hux := (hu.differentiable one_ne_zero) x
  have hconj : DifferentiableAt ℝ (fun y ↦ starRingEnd ℂ (u y)) x :=
    Complex.conjCLE.differentiableAt.comp x hux
  have hf : fderiv ℝ (fun y ↦ starRingEnd ℂ (u y)) x =
      Complex.conjCLE.toContinuousLinearMap.comp (fderiv ℝ u x) :=
    (Complex.conjCLE.hasFDerivAt.comp x hux.hasFDerivAt).fderiv
  rw [fourierPartialOp_def, fourierPartialOp_def, coordDeriv_eq_fderiv j hconj,
    coordDeriv_eq_fderiv j hux, hf, ContinuousLinearMap.comp_apply]
  change (-Complex.I) * starRingEnd ℂ ((fderiv ℝ u x) (Pi.single j 1)) =
    -starRingEnd ℂ ((-Complex.I) * (fderiv ℝ u x) (Pi.single j 1))
  simp only [map_mul, map_neg, Complex.conj_I]; ring

/-- Mixed Fourier partial operators `D_i` and `D_j` commute on `C²` functions. -/
theorem fourierPartialOp_comm {N : ℕ} (i j : Fin N) {u : (Fin N → ℝ) → ℂ} (hu : ContDiff ℝ 2 u) :
    fourierPartialOp i (fourierPartialOp j u) = fourierPartialOp j (fourierPartialOp i u) := by
  funext x
  have hc (k : Fin N) : (-Complex.I) • coordDeriv k u = fourierPartialOp k u :=
    funext fun y ↦ (fourierPartialOp_def k u y).symm
  rw [fourierPartialOp_def, ← hc j, coordDeriv_const_smul, fourierPartialOp_def, ← hc i,
    coordDeriv_const_smul, coordDeriv_comm i j hu]

private theorem contDiff_iter {N : ℕ} (j : Fin N) :
    ∀ (r : ℕ) {m : ℕ} {u : (Fin N → ℝ) → ℂ},
      ContDiff ℝ (m + r : ℕ) u → ContDiff ℝ m ((fourierPartialOp j)^[r] u)
  | 0, _, _, hu => by simpa using hu
  | r + 1, m, u, hu => by
      rw [Function.iterate_succ_apply']
      exact contDiff_fourierPartialOp (contDiff_iter j r (m := m + 1)
        (by simpa [show (m + 1) + r = m + (r + 1) by omega] using hu)) j

private theorem iter_add {N : ℕ} (j : Fin N) :
    ∀ (r : ℕ) {m : ℕ} {u v : (Fin N → ℝ) → ℂ}, r ≤ m → ContDiff ℝ m u → ContDiff ℝ m v →
      (fourierPartialOp j)^[r] (u + v) = (fourierPartialOp j)^[r] u + (fourierPartialOp j)^[r] v
  | 0, _, _, _, _, _, _ => rfl
  | r + 1, m, u, v, hrm, hu, hv => by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hrm
      have h1 (w : (Fin N → ℝ) → ℂ) (hw : ContDiff ℝ (k + (r + 1) : ℕ) w) :
          ContDiff ℝ 1 ((fourierPartialOp j)^[r] w) :=
        (contDiff_iter j r (m := k + 1)
          (by simpa [show (k + 1) + r = k + (r + 1) by omega] using hw)).of_le
          (by norm_cast; omega)
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_succ_apply',
        iter_add j r (by omega) hu hv]
      exact fourierPartialOp_add j (h1 u hu) (h1 v hv)

private theorem iter_comm_single {N : ℕ} (i j : Fin N) :
    ∀ (r : ℕ) {m : ℕ} {u : (Fin N → ℝ) → ℂ}, r + 1 ≤ m → ContDiff ℝ m u →
      fourierPartialOp i ((fourierPartialOp j)^[r] u) =
        (fourierPartialOp j)^[r] (fourierPartialOp i u)
  | 0, _, _, _, _ => rfl
  | r + 1, m, u, hrm, hu => by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hrm
      have hu2 : ContDiff ℝ 2 ((fourierPartialOp j)^[r] u) :=
        (contDiff_iter j r (m := k + 2)
          (by simpa [show (k + 2) + r = k + (r + 1 + 1) by omega] using hu)).of_le
          (by norm_cast; omega)
      rw [Function.iterate_succ_apply', fourierPartialOp_comm i j hu2,
        iter_comm_single i j r (by omega) hu, ← Function.iterate_succ_apply' (fourierPartialOp j) r]

private theorem iter_comm {N : ℕ} (i j : Fin N) :
    ∀ (r s : ℕ) {m : ℕ} {u : (Fin N → ℝ) → ℂ}, r + s ≤ m → ContDiff ℝ m u →
      (fourierPartialOp i)^[r] ((fourierPartialOp j)^[s] u) =
        (fourierPartialOp j)^[s] ((fourierPartialOp i)^[r] u)
  | 0, _, _, _, _, _ => rfl
  | r + 1, s, m, u, hrs, hu => by
      have hu' : ContDiff ℝ (m - 1 : ℕ) (fourierPartialOp i u) :=
        contDiff_fourierPartialOp (hu.of_le (by norm_cast; omega)) i
      rw [Function.iterate_succ_apply, iter_comm_single i j s (by omega) hu,
        iter_comm i j r s (by omega) hu', ← Function.iterate_succ_apply]

/-- The multi-index Fourier differential operator `D^α = ∏_{j=0}^{N-1} D_j^{α_j}`, defined by
folding `(fourierPartialOp j)^[α j]` along `List.finRange N`. -/
def multiPartialOp {N : ℕ} (α : Fin N → ℕ) (u : (Fin N → ℝ) → ℂ) : (Fin N → ℝ) → ℂ :=
  (List.finRange N).foldl (fun v j ↦ (fourierPartialOp j)^[α j] v) u

theorem multiPartialOp_def {N : ℕ} (α : Fin N → ℕ) (u : (Fin N → ℝ) → ℂ) :
    multiPartialOp α u =
      (List.finRange N).foldl (fun v j ↦ (fourierPartialOp j)^[α j] v) u := by rfl

private theorem iter_preserves {N : ℕ} (P : ((Fin N → ℝ) → ℂ) → Prop)
    (hP : ∀ j w, P w → P (fourierPartialOp j w)) (j : Fin N) :
    ∀ (r : ℕ) {w : (Fin N → ℝ) → ℂ}, P w → P ((fourierPartialOp j)^[r] w)
  | 0, _, hw => hw
  | r + 1, _, hw => by rw [Function.iterate_succ_apply']; exact hP j _ (iter_preserves P hP j r hw)

private theorem foldl_preserves {N : ℕ} (P : ((Fin N → ℝ) → ℂ) → Prop)
    (hP : ∀ j w, P w → P (fourierPartialOp j w)) (α : Fin N → ℕ) :
    ∀ (l : List (Fin N)) {u : (Fin N → ℝ) → ℂ}, P u →
      P (l.foldl (fun v j ↦ (fourierPartialOp j)^[α j] v) u)
  | [], _, hu => hu
  | j :: tl, _, hu => foldl_preserves P hP α tl (iter_preserves P hP j (α j) hu)

private theorem iter_comm_map {N : ℕ} (T : ((Fin N → ℝ) → ℂ) → (Fin N → ℝ) → ℂ)
    (hT : ∀ j w, fourierPartialOp j (T w) = T (fourierPartialOp j w)) (j : Fin N) :
    ∀ (r : ℕ) (w : (Fin N → ℝ) → ℂ), (fourierPartialOp j)^[r] (T w) = T ((fourierPartialOp j)^[r] w)
  | 0, _ => rfl
  | r + 1, w => by
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', iter_comm_map T hT j r w, hT]

private theorem foldl_comm_map {N : ℕ} (T : ((Fin N → ℝ) → ℂ) → (Fin N → ℝ) → ℂ)
    (hT : ∀ j w, fourierPartialOp j (T w) = T (fourierPartialOp j w)) (α : Fin N → ℕ) :
    ∀ (l : List (Fin N)) (u : (Fin N → ℝ) → ℂ),
      l.foldl (fun v j ↦ (fourierPartialOp j)^[α j] v) (T u) =
        T (l.foldl (fun v j ↦ (fourierPartialOp j)^[α j] v) u)
  | [], _ => rfl
  | j :: tl, u => by
      rw [List.foldl_cons, List.foldl_cons, iter_comm_map T hT j (α j) u, foldl_comm_map T hT α tl]

private theorem foldl_zero {N : ℕ} (l : List (Fin N)) (u : (Fin N → ℝ) → ℂ) :
    l.foldl (fun v j ↦ (fourierPartialOp j)^[(0 : Fin N → ℕ) j] v) u = u := by
  induction l generalizing u with
  | nil => rfl
  | cons _ tl ih => rw [List.foldl_cons, Pi.zero_apply, Function.iterate_zero_apply]; exact ih u

@[simp, grind =] theorem multiPartialOp_zero {N : ℕ} (u : (Fin N → ℝ) → ℂ) :
    multiPartialOp 0 u = u := by
  rw [multiPartialOp_def]; exact foldl_zero (List.finRange N) u

private theorem foldl_single_not_mem {N : ℕ} (j : Fin N) (k : ℕ) :
    ∀ (l : List (Fin N)) (u : (Fin N → ℝ) → ℂ), j ∉ l →
      l.foldl (fun v i ↦ (fourierPartialOp i)^[(Pi.single j k : Fin N → ℕ) i] v) u = u
  | [], _, _ => rfl
  | i :: tl, u, hmem => by
      have hij : i ≠ j := fun h ↦ hmem (h ▸ List.mem_cons_self)
      rw [List.foldl_cons, Pi.single_eq_of_ne hij, Function.iterate_zero_apply]
      exact foldl_single_not_mem j k tl u (fun h ↦ hmem (List.mem_cons_of_mem i h))

private theorem foldl_single_mem {N : ℕ} (j : Fin N) (k : ℕ) :
    ∀ (l : List (Fin N)) (u : (Fin N → ℝ) → ℂ), l.Nodup → j ∈ l →
      l.foldl (fun v i ↦ (fourierPartialOp i)^[(Pi.single j k : Fin N → ℕ) i] v) u =
        (fourierPartialOp j)^[k] u
  | [], _, _, hj => absurd hj List.not_mem_nil
  | i :: tl, u, hnodup, hj => by
      rw [List.nodup_cons] at hnodup
      rcases List.mem_cons.1 hj with rfl | htl
      · rw [List.foldl_cons, Pi.single_eq_same]
        exact foldl_single_not_mem j k tl ((fourierPartialOp j)^[k] u) hnodup.1
      · have hij : i ≠ j := fun h ↦ hnodup.1 (h ▸ htl)
        rw [List.foldl_cons, Pi.single_eq_of_ne hij, Function.iterate_zero_apply]
        exact foldl_single_mem j k tl u hnodup.2 htl

@[simp, grind =] theorem multiPartialOp_single {N : ℕ} (j : Fin N) (k : ℕ)
    (u : (Fin N → ℝ) → ℂ) : multiPartialOp (Pi.single j k) u = (fourierPartialOp j)^[k] u := by
  rw [multiPartialOp_def]
  exact foldl_single_mem j k (List.finRange N) u (List.nodup_finRange N) (List.mem_finRange j)

private theorem contDiff_foldl {N : ℕ} (α : Fin N → ℕ) :
    ∀ (l : List (Fin N)) {m k : ℕ} {u : (Fin N → ℝ) → ℂ}, (l.map α).sum + k ≤ m →
      ContDiff ℝ m u → ContDiff ℝ k (l.foldl (fun v j ↦ (fourierPartialOp j)^[α j] v) u)
  | [], _, _, _, hkm, hu => by
      simp only [List.map_nil, List.sum_nil, zero_add] at hkm
      exact hu.of_le (by exact_mod_cast hkm)
  | j :: tl, m, k, u, hkm, hu => by
      simp only [List.map_cons, List.sum_cons] at hkm
      exact contDiff_foldl α tl (by omega)
        (contDiff_iter j (α j) (m := k + (tl.map α).sum) (hu.of_le (by norm_cast; omega)))

/-- If `u` is `C^m` and `multiOrder α + k ≤ m`, then `multiPartialOp α u` is `C^k`. -/
theorem contDiff_multiPartialOp {N m k : ℕ} (α : Fin N → ℕ) {u : (Fin N → ℝ) → ℂ}
    (hα : multiOrder α + k ≤ m) (hu : ContDiff ℝ m u) : ContDiff ℝ k (multiPartialOp α u) := by
  rw [multiPartialOp_def]
  exact contDiff_foldl α (List.finRange N) (by simpa [multiOrder_def, Fin.sum_univ_def] using hα) hu

private theorem foldl_add {N : ℕ} (α : Fin N → ℕ) :
    ∀ (l : List (Fin N)) {m : ℕ} {u v : (Fin N → ℝ) → ℂ}, (l.map α).sum ≤ m →
      ContDiff ℝ m u → ContDiff ℝ m v →
      l.foldl (fun w j ↦ (fourierPartialOp j)^[α j] w) (u + v) =
        l.foldl (fun w j ↦ (fourierPartialOp j)^[α j] w) u +
          l.foldl (fun w j ↦ (fourierPartialOp j)^[α j] w) v
  | [], _, _, _, _, _, _ => rfl
  | j :: tl, m, u, v, hlm, hu, hv => by
      simp only [List.map_cons, List.sum_cons] at hlm
      obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' hlm
      have hcd {w : (Fin N → ℝ) → ℂ} (hw : ContDiff ℝ m w) :=
        contDiff_iter j (α j) (m := k + (tl.map α).sum) (hw.of_le (by norm_cast; omega))
      simp only [List.foldl_cons]
      rw [iter_add j (α j) (by omega) hu hv]
      exact foldl_add α tl (by omega) (hcd hu) (hcd hv)

/-- Additivity of `multiPartialOp α` on `C^m` functions when `multiOrder α ≤ m`. -/
theorem multiPartialOp_add {N m : ℕ} (α : Fin N → ℕ) {u v : (Fin N → ℝ) → ℂ}
    (hα : multiOrder α ≤ m) (hu : ContDiff ℝ m u) (hv : ContDiff ℝ m v) :
    multiPartialOp α (u + v) = multiPartialOp α u + multiPartialOp α v := by
  rw [multiPartialOp_def, multiPartialOp_def, multiPartialOp_def]
  exact foldl_add α (List.finRange N) (by simpa [multiOrder_def, Fin.sum_univ_def] using hα) hu hv

/-- Scalar homogeneity of `multiPartialOp α` for any `c : ℂ`. -/
theorem multiPartialOp_const_smul {N : ℕ} (α : Fin N → ℕ) (c : ℂ) (u : (Fin N → ℝ) → ℂ) :
    multiPartialOp α (c • u) = c • multiPartialOp α u := by
  rw [multiPartialOp_def, multiPartialOp_def]
  exact foldl_comm_map (fun w ↦ c • w) (fun j w ↦ fourierPartialOp_const_smul j c w) α
    (List.finRange N) u

private theorem foldl_comm_iter {N : ℕ} (α : Fin N → ℕ) (j : Fin N) (r : ℕ) :
    ∀ (l : List (Fin N)) {m : ℕ} {u : (Fin N → ℝ) → ℂ}, (l.map α).sum + r ≤ m →
      ContDiff ℝ m u →
      l.foldl (fun v i ↦ (fourierPartialOp i)^[α i] v) ((fourierPartialOp j)^[r] u) =
        (fourierPartialOp j)^[r] (l.foldl (fun v i ↦ (fourierPartialOp i)^[α i] v) u)
  | [], _, _, _, _ => rfl
  | i :: tl, m, u, hlm, hu => by
      simp only [List.map_cons, List.sum_cons] at hlm
      simp only [List.foldl_cons]
      rw [iter_comm i j (α i) r (by omega) hu]
      exact foldl_comm_iter α j r tl le_rfl
        (contDiff_iter i (α i) (m := (tl.map α).sum + r) (hu.of_le (by norm_cast; omega)))

/-- The Fourier plane wave character `x ↦ exp(i ∑ j, n j * x j)` on `Fin N → ℝ`. -/
def torusChar {N : ℕ} (n : Fin N → ℤ) (x : Fin N → ℝ) : ℂ :=
  Complex.exp (Complex.I * ∑ j, (n j : ℝ) * x j)

theorem torusChar_def {N : ℕ} (n : Fin N → ℤ) (x : Fin N → ℝ) :
    torusChar n x = Complex.exp (Complex.I * ∑ j, (n j : ℝ) * x j) := by rfl

@[simp, grind =] theorem torusChar_zero {N : ℕ} (x : Fin N → ℝ) :
    torusChar (0 : Fin N → ℤ) x = 1 := by simp [torusChar_def]

@[simp] theorem norm_torusChar {N : ℕ} (n : Fin N → ℤ) (x : Fin N → ℝ) : ‖torusChar n x‖ = 1 := by
  rw [torusChar_def, mul_comm]; exact Complex.norm_exp_ofReal_mul_I _

@[simp] theorem starRingEnd_torusChar {N : ℕ} (n : Fin N → ℤ) (x : Fin N → ℝ) :
    starRingEnd ℂ (torusChar n x) = torusChar (-n) x := by
  rw [torusChar_def, torusChar_def, ← Complex.exp_conj]
  congr 1
  simp only [map_mul, Complex.conj_I, Complex.conj_ofReal, Pi.neg_apply, Int.cast_neg, neg_mul,
    Finset.sum_neg_distrib, Complex.ofReal_neg, mul_neg]

/-- Rewriting `Complex.exp (-i ∑ j, n j * x j)` as `torusChar (-n) x`. -/
theorem torusChar_neg_eq {N : ℕ} (n : Fin N → ℤ) (x : Fin N → ℝ) :
    torusChar (-n) x = Complex.exp (-Complex.I * ∑ i, (n i : ℝ) * x i) := by
  rw [torusChar_def]; congr 1
  simp only [Pi.neg_apply, Int.cast_neg, neg_mul, Finset.sum_neg_distrib, Complex.ofReal_neg,
    mul_neg]

/-- `torusChar n` is `C^k` smooth for every order `k`. -/
theorem contDiff_torusChar {N : ℕ} (k : WithTop ℕ∞) (n : Fin N → ℤ) :
    ContDiff ℝ k (torusChar n) := by
  have hsum : ContDiff ℝ k (fun x : Fin N → ℝ ↦ ∑ j : Fin N, (n j : ℝ) * x j) :=
    ContDiff.sum fun j _ ↦ contDiff_const.mul (contDiff_apply ℝ (fun _ : Fin N ↦ ℝ) j)
  rw [show torusChar n = fun x : Fin N → ℝ ↦ Complex.exp (Complex.I * ∑ j, (n j : ℝ) * x j)
    from funext (torusChar_def n)]
  exact Complex.contDiff_exp.comp (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp hsum))

/-- `torusChar n` is continuous on `Fin N → ℝ`. -/
theorem continuous_torusChar {N : ℕ} (n : Fin N → ℤ) : Continuous (torusChar n) :=
  (contDiff_torusChar 0 n).continuous

/-- `D_j (torusChar n) = n j * torusChar n`. -/
theorem fourierPartialOp_torusChar {N : ℕ} (j : Fin N) (n : Fin N → ℤ) (x : Fin N → ℝ) :
    fourierPartialOp j (torusChar n) x = (n j : ℂ) * torusChar n x := by
  have hsum : ∀ s : ℝ, ∑ i, (n i : ℝ) * Function.update x j s i =
      (n j : ℝ) * s + ∑ i ∈ Finset.univ.erase j, (n i : ℝ) * x i := fun s ↦ by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j), Function.update_self]
    exact congrArg _ (Finset.sum_congr rfl fun i hi ↦ by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)])
  have hlin : HasDerivAt (fun s : ℝ ↦ (n j : ℝ) * s +
      ∑ i ∈ Finset.univ.erase j, (n i : ℝ) * x i) (n j : ℝ) (x j) := by
    simpa using (((hasDerivAt_id (x j)).const_mul (n j : ℝ)).add_const
      (∑ i ∈ Finset.univ.erase j, (n i : ℝ) * x i))
  have hphase : HasDerivAt
      (fun s : ℝ ↦ Complex.I * ((∑ i, (n i : ℝ) * Function.update x j s i : ℝ) : ℂ))
      (Complex.I * (n j : ℂ)) (x j) := by
    simp_rw [hsum]
    simpa using (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt (x j) hlin).const_mul Complex.I
  have hderiv : coordDeriv j (torusChar n) x = Complex.I * (n j : ℂ) * torusChar n x := by
    have hexp : HasDerivAt (fun s ↦ torusChar n (Function.update x j s))
        (torusChar n x * (Complex.I * (n j : ℂ))) (x j) := by
      simpa [torusChar_def, Function.update_eq_self] using hphase.cexp
    rw [coordDeriv_def, hexp.deriv]; ring
  rw [fourierPartialOp_def, hderiv]
  calc (-Complex.I) * (Complex.I * (n j : ℂ) * torusChar n x)
      = (-(Complex.I * Complex.I)) * (n j : ℂ) * torusChar n x := by ring
    _ = (n j : ℂ) * torusChar n x := by simp

private theorem iter_torusChar {N : ℕ} (j : Fin N) (n : Fin N → ℤ) :
    ∀ (k : ℕ) (c : ℂ), (fourierPartialOp j)^[k] (fun x ↦ c * torusChar n x) =
      fun x ↦ (c * (n j : ℂ) ^ k) * torusChar n x
  | 0, c => by simp
  | k + 1, c => by
      rw [Function.iterate_succ_apply', iter_torusChar j n k c]
      change fourierPartialOp j ((c * (n j : ℂ) ^ k) • torusChar n) = _
      rw [fourierPartialOp_const_smul]
      funext x; simp only [Pi.smul_apply, smul_eq_mul, fourierPartialOp_torusChar, pow_succ]; ring

private theorem foldl_torusChar {N : ℕ} (α : Fin N → ℕ) (n : Fin N → ℤ) :
    ∀ (l : List (Fin N)) (c : ℂ),
      l.foldl (fun v j ↦ (fourierPartialOp j)^[α j] v) (fun x ↦ c * torusChar n x) =
        fun x ↦ (c * ((l.map fun j ↦ (n j : ℝ) ^ α j).prod : ℝ)) * torusChar n x
  | [], c => by simp
  | j :: tl, c => by
      simp only [List.foldl_cons, List.map_cons, List.prod_cons, iter_torusChar j n (α j) c]
      have hcast : c * (n j : ℂ) ^ α j = c * (((n j : ℝ) ^ α j : ℝ) : ℂ) := by push_cast; rfl
      rw [hcast, foldl_torusChar α n tl (c * (((n j : ℝ) ^ α j : ℝ) : ℂ))]
      funext x; push_cast; ring

/-- Eigenfunction identity for `multiPartialOp` on Fourier characters:
`D^α (torusChar n) x = n^α * torusChar n x`. -/
theorem multiPartialOp_torusChar {N : ℕ} (α : Fin N → ℕ) (n : Fin N → ℤ) (x : Fin N → ℝ) :
    multiPartialOp α (torusChar n) x = (multiPow (fun j ↦ (n j : ℝ)) α : ℂ) * torusChar n x := by
  have h1 : torusChar n = fun y ↦ (1 : ℂ) * torusChar n y := funext fun y ↦ (one_mul _).symm
  have h := congrFun (foldl_torusChar α n (List.finRange N) 1) x
  rw [← h1] at h
  rw [multiPartialOp_def]
  simpa [multiPow_def, Fin.prod_univ_def] using h

end DifferentialOperators

/-! ### 3. `2π`-Periodicity, `torusBox`, and Integration by Parts -/

section PeriodicityAndIBP

/-- The fundamental open torus box `(-π, π)^N` in `Fin N → ℝ`. -/
def torusBox (N : ℕ) : Set (Fin N → ℝ) :=
  PeriodicBox.boxDomain (fun _ : Fin N ↦ -Real.pi) (fun _ : Fin N ↦ Real.pi)

theorem torusBox_def (N : ℕ) :
    torusBox N = PeriodicBox.boxDomain (fun _ : Fin N ↦ -Real.pi) (fun _ : Fin N ↦ Real.pi) := by
  rfl

@[simp, grind =] theorem mem_torusBox {N : ℕ} {x : Fin N → ℝ} :
    x ∈ torusBox N ↔ ∀ j : Fin N, -Real.pi < x j ∧ x j < Real.pi := by
  rw [torusBox_def, PeriodicBox.mem_boxDomain]

/-- `torusBox N` is measurable. -/
theorem measurableSet_torusBox (N : ℕ) : MeasurableSet (torusBox N) := by
  rw [torusBox_def]; exact PeriodicBox.measurableSet_boxDomain _ _

/-- The Lebesgue measure of `torusBox N` is `(2π)^N`. -/
theorem volume_torusBox (N : ℕ) :
    volume (torusBox N) = ENNReal.ofReal ((2 * Real.pi) ^ N) := by
  rw [torusBox_def, PeriodicBox.volume_boxDomain (fun _ ↦ by linarith [Real.pi_pos])]
  congr 1; simp [sub_neg_eq_add, two_mul]

private theorem integrableOn_torusBox_of_continuous {N : ℕ} {f : (Fin N → ℝ) → ℂ}
    (hf : Continuous f) : IntegrableOn f (torusBox N) volume := by
  have hK : IsCompact (Set.univ.pi fun _ : Fin N ↦ Set.Icc (-Real.pi) Real.pi) :=
    isCompact_univ_pi fun _ ↦ isCompact_Icc
  exact (hf.continuousOn.integrableOn_compact hK).mono_set fun x hx j _ ↦
    ⟨(mem_torusBox.1 hx j).1.le, (mem_torusBox.1 hx j).2.le⟩

/-- Predicate asserting `2πℤ^N`-periodicity of `u : (Fin N → ℝ) → β`. -/
def IsTwoPiPeriodic {N : ℕ} {β : Type*} (u : (Fin N → ℝ) → β) : Prop :=
  ∀ (x : Fin N → ℝ) (k : Fin N → ℤ), u (fun j ↦ x j + 2 * Real.pi * (k j : ℝ)) = u x

theorem isTwoPiPeriodic_def {N : ℕ} {β : Type*} (u : (Fin N → ℝ) → β) :
    IsTwoPiPeriodic u =
      (∀ (x : Fin N → ℝ) (k : Fin N → ℤ),
        u (fun j ↦ x j + 2 * Real.pi * (k j : ℝ)) = u x) := by rfl

@[grind =] theorem isTwoPiPeriodic_iff {N : ℕ} {β : Type*} (u : (Fin N → ℝ) → β) :
    IsTwoPiPeriodic u ↔
      ∀ (x : Fin N → ℝ) (k : Fin N → ℤ), u (fun j ↦ x j + 2 * Real.pi * (k j : ℝ)) = u x := by
  rw [isTwoPiPeriodic_def]

theorem isTwoPiPeriodic_const {N : ℕ} {β : Type*} (c : β) :
    IsTwoPiPeriodic (fun _ : Fin N → ℝ ↦ c) := fun _ _ ↦ rfl

theorem IsTwoPiPeriodic.add {N : ℕ} {β : Type*} [Add β] {u v : (Fin N → ℝ) → β}
    (hu : IsTwoPiPeriodic u) (hv : IsTwoPiPeriodic v) : IsTwoPiPeriodic (u + v) :=
  fun x k ↦ by simp only [Pi.add_apply, hu x k, hv x k]

theorem IsTwoPiPeriodic.sub {N : ℕ} {β : Type*} [Sub β] {u v : (Fin N → ℝ) → β}
    (hu : IsTwoPiPeriodic u) (hv : IsTwoPiPeriodic v) : IsTwoPiPeriodic (u - v) :=
  fun x k ↦ by simp only [Pi.sub_apply, hu x k, hv x k]

theorem IsTwoPiPeriodic.smul {N : ℕ} {R β : Type*} [SMul R β] {u : (Fin N → ℝ) → β}
    (hu : IsTwoPiPeriodic u) (c : R) : IsTwoPiPeriodic (c • u) :=
  fun x k ↦ by simp only [Pi.smul_apply, hu x k]

theorem IsTwoPiPeriodic.mul {N : ℕ} {β : Type*} [Mul β] {u v : (Fin N → ℝ) → β}
    (hu : IsTwoPiPeriodic u) (hv : IsTwoPiPeriodic v) : IsTwoPiPeriodic (u * v) :=
  fun x k ↦ by simp only [Pi.mul_apply, hu x k, hv x k]

theorem IsTwoPiPeriodic.conj {N : ℕ} {u : (Fin N → ℝ) → ℂ} (hu : IsTwoPiPeriodic u) :
    IsTwoPiPeriodic (fun x ↦ starRingEnd ℂ (u x)) := fun x k ↦ by dsimp only; rw [hu x k]

/-- Every Fourier character `torusChar n` is `2π`-periodic. -/
theorem isTwoPiPeriodic_torusChar {N : ℕ} (n : Fin N → ℤ) : IsTwoPiPeriodic (torusChar n) := by
  intro x k
  rw [torusChar_def, torusChar_def]
  have hsum : (∑ j, (n j : ℝ) * (x j + 2 * Real.pi * (k j : ℝ))) =
      (∑ j, (n j : ℝ) * x j) + ((∑ j, n j * k j : ℤ) : ℝ) * (2 * Real.pi) := by
    rw [Int.cast_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by push_cast; ring
  rw [hsum, Complex.ofReal_add, mul_add, Complex.exp_add]
  have hexp1 : Complex.exp (Complex.I * (((∑ j, n j * k j : ℤ) : ℝ) * (2 * Real.pi) : ℝ)) = 1 := by
    convert Complex.exp_int_mul_two_pi_mul_I (∑ j, n j * k j) using 2; push_cast; ring
  rw [hexp1, mul_one]

/-- Coordinate partial derivatives preserve `2π`-periodicity. -/
theorem IsTwoPiPeriodic.coordDeriv {N : ℕ} {u : (Fin N → ℝ) → ℂ} (hu : IsTwoPiPeriodic u)
    (j : Fin N) : IsTwoPiPeriodic (PaperLib.TorusElliptic.coordDeriv j u) := by
  intro x k
  let x' : Fin N → ℝ := fun i ↦ x i + 2 * Real.pi * (k i : ℝ)
  have hfun : (fun s : ℝ ↦ u (Function.update x' j s)) =
      fun s : ℝ ↦ u (Function.update x j (s - 2 * Real.pi * (k j : ℝ))) := by
    ext s
    have hpt : Function.update x' j s =
        fun i ↦ Function.update x j (s - 2 * Real.pi * (k j : ℝ)) i +
          2 * Real.pi * (k i : ℝ) := by
      ext i; by_cases hi : i = j <;> simp [x', hi]
    rw [hpt, hu]
  rw [coordDeriv_def, hfun, coordDeriv_def]
  change deriv (fun s : ℝ ↦ u (Function.update x j (s - 2 * Real.pi * (k j : ℝ))))
    (x j + 2 * Real.pi * (k j : ℝ)) = _
  rw [deriv_comp_sub_const (fun s ↦ u (Function.update x j s)) (2 * Real.pi * (k j : ℝ))
    (x j + 2 * Real.pi * (k j : ℝ))]
  simp

/-- Fourier partial operators `fourierPartialOp j` preserve `2π`-periodicity. -/
theorem IsTwoPiPeriodic.fourierPartialOp {N : ℕ} {u : (Fin N → ℝ) → ℂ} (hu : IsTwoPiPeriodic u)
    (j : Fin N) : IsTwoPiPeriodic (PaperLib.TorusElliptic.fourierPartialOp j u) := by
  have h : PaperLib.TorusElliptic.fourierPartialOp j u =
      (-Complex.I) • PaperLib.TorusElliptic.coordDeriv j u :=
    funext fun x ↦ (fourierPartialOp_def j u x).symm
  rw [h]; exact (hu.coordDeriv j).smul (-Complex.I)

/-- Multi-index Fourier partial operators `multiPartialOp α` preserve `2π`-periodicity. -/
theorem IsTwoPiPeriodic.multiPartialOp {N : ℕ} {u : (Fin N → ℝ) → ℂ} (hu : IsTwoPiPeriodic u)
    (α : Fin N → ℕ) : IsTwoPiPeriodic (PaperLib.TorusElliptic.multiPartialOp α u) := by
  rw [multiPartialOp_def]
  exact foldl_preserves IsTwoPiPeriodic (fun j _ hw ↦ hw.fourierPartialOp j) α
    (List.finRange N) hu

private theorem setIntegral_torusBox_piFinSuccAbove {M : ℕ} (j : Fin (M + 1))
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : (Fin (M + 1) → ℝ) → E} (hF : IntegrableOn F (torusBox (M + 1)) volume) :
    ∫ x in torusBox (M + 1), F x =
      ∫ v in torusBox M, ∫ t in Set.Ioo (-Real.pi) Real.pi,
        F (Fin.insertNth (α := fun _ ↦ ℝ) j t v) := by
  let e : (Fin (M + 1) → ℝ) ≃ᵐ ℝ × (Fin M → ℝ) :=
    MeasurableEquiv.piFinSuccAbove (fun _ : Fin (M + 1) ↦ ℝ) j
  have hmp : MeasurePreserving e.symm (volume.prod volume) volume :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin (M + 1) ↦ ℝ) j).symm
  have hsym (t : ℝ) (v : Fin M → ℝ) : e.symm (t, v) = Fin.insertNth (α := fun _ ↦ ℝ) j t v := rfl
  have hpre : e.symm ⁻¹' torusBox (M + 1) = Set.Ioo (-Real.pi) Real.pi ×ˢ torusBox M := by
    ext ⟨t, v⟩
    simp only [Set.mem_preimage, hsym, mem_torusBox, Set.mem_prod, Set.mem_Ioo]
    rw [Fin.forall_iff_succAbove j]; simp
  have hmp_res : MeasurePreserving e.symm
      ((volume.restrict (Set.Ioo (-Real.pi) Real.pi)).prod (volume.restrict (torusBox M)))
      (volume.restrict (torusBox (M + 1))) := by
    rw [Measure.prod_restrict, ← hpre]
    exact hmp.restrict_preimage_emb e.symm.measurableEmbedding (torusBox (M + 1))
  rw [← hmp_res.integral_comp' F]
  exact integral_prod_symm (F ∘ e.symm) (hmp_res.integrable_comp_of_integrable hF)

private theorem insertNth_pi_eq_shift {M : ℕ} (j : Fin (M + 1)) (v : Fin M → ℝ) :
    Fin.insertNth (α := fun _ ↦ ℝ) j Real.pi v =
      fun i ↦ Fin.insertNth (α := fun _ ↦ ℝ) j (-Real.pi) v i +
        2 * Real.pi * ((Pi.single (M := fun _ : Fin (M + 1) ↦ ℤ) j 1 i : ℤ) : ℝ) := by
  ext i
  by_cases hi : i = j
  · subst hi; simp; ring
  · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hi; simp [Fin.succAbove_ne]

private theorem hasDerivAt_insertNth_coordDeriv {M : ℕ} (j : Fin (M + 1)) (v : Fin M → ℝ)
    {u : (Fin (M + 1) → ℝ) → ℂ} (hu : ContDiff ℝ 1 u) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ u (Fin.insertNth (α := fun _ ↦ ℝ) j s v))
      (coordDeriv j u (Fin.insertNth (α := fun _ ↦ ℝ) j t v)) t := by
  have hfun : (fun s : ℝ ↦ u (Fin.insertNth (α := fun _ ↦ ℝ) j s v)) =
      fun s : ℝ ↦ u (Function.update (Fin.insertNth (α := fun _ ↦ ℝ) j t v) j s) := by
    ext s; congr 1; ext i
    by_cases hi : i = j
    · subst hi; simp
    · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hi; simp [Fin.succAbove_ne]
  rw [hfun]
  simpa using hasDerivAt_update_coordDeriv j
    ((hu.differentiable one_ne_zero) (Fin.insertNth (α := fun _ ↦ ℝ) j t v))

private theorem continuous_insertNth_coord {M : ℕ} (j : Fin (M + 1)) (w : Fin M → ℝ) :
    Continuous (fun t : ℝ ↦ Fin.insertNth (α := fun _ ↦ ℝ) j t w) := by
  refine continuous_pi fun i ↦ ?_
  by_cases hi : i = j
  · subst hi; simp only [Fin.insertNth_apply_same]; exact continuous_id
  · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hi
    simp only [Fin.insertNth_apply_succAbove]; exact continuous_const

/-- Integration by parts on `torusBox N` for two `C¹` `2π`-periodic functions:
`∫ x in torusBox N, D_j u x * v x = - ∫ x in torusBox N, u x * D_j v x`. -/
theorem integral_fourierPartialOp_mul {N : ℕ} (j : Fin N) {u v : (Fin N → ℝ) → ℂ}
    (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v) (hpu : IsTwoPiPeriodic u)
    (hpv : IsTwoPiPeriodic v) :
    ∫ x in torusBox N, fourierPartialOp j u x * v x =
      -∫ x in torusBox N, u x * fourierPartialOp j v x := by
  cases N with
  | zero => exact j.elim0
  | succ M =>
    have hL : Continuous (fun x ↦ fourierPartialOp j u x * v x) :=
      (contDiff_fourierPartialOp hu j).continuous.mul hv.continuous
    have hR : Continuous (fun x ↦ u x * fourierPartialOp j v x) :=
      hu.continuous.mul (contDiff_fourierPartialOp hv j).continuous
    rw [setIntegral_torusBox_piFinSuccAbove j (integrableOn_torusBox_of_continuous hL),
      setIntegral_torusBox_piFinSuccAbove j (integrableOn_torusBox_of_continuous hR),
      ← integral_neg]
    refine setIntegral_congr_fun (measurableSet_torusBox M) fun w _ ↦ ?_
    have hle : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
    simp_rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le hle]
    let ins (t : ℝ) : Fin (M + 1) → ℝ := Fin.insertNth (α := fun _ ↦ ℝ) j t w
    have hf' : IntervalIntegrable (fun t ↦ coordDeriv j u (ins t)) volume (-Real.pi) Real.pi :=
      ((contDiff_coordDeriv hu j).continuous.comp
        (continuous_insertNth_coord j w)).intervalIntegrable _ _
    have hg' : IntervalIntegrable (fun t ↦ coordDeriv j v (ins t)) volume (-Real.pi) Real.pi :=
      ((contDiff_coordDeriv hv j).continuous.comp
        (continuous_insertNth_coord j w)).intervalIntegrable _ _
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (a := -Real.pi) (b := Real.pi)
      (fun t _ ↦ hasDerivAt_insertNth_coordDeriv j w hu t)
      (fun t _ ↦ hasDerivAt_insertNth_coordDeriv j w hv t) hf' hg'
    have hper_u : u (ins Real.pi) = u (ins (-Real.pi)) := by
      dsimp only [ins]; rw [insertNth_pi_eq_shift, hpu]
    have hper_v : v (ins Real.pi) = v (ins (-Real.pi)) := by
      dsimp only [ins]; rw [insertNth_pi_eq_shift, hpv]
    rw [hper_u, hper_v, sub_self, zero_sub] at hibp
    have hL' : (∫ t in (-Real.pi)..Real.pi, fourierPartialOp j u (ins t) * v (ins t)) =
        (-Complex.I) * ∫ t in (-Real.pi)..Real.pi, coordDeriv j u (ins t) * v (ins t) := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun t _ ↦ by rw [fourierPartialOp_def]; ring
    have hR' : (∫ t in (-Real.pi)..Real.pi, u (ins t) * fourierPartialOp j v (ins t)) =
        (-Complex.I) * ∫ t in (-Real.pi)..Real.pi, u (ins t) * coordDeriv j v (ins t) := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun t _ ↦ by rw [fourierPartialOp_def]; ring
    rw [hL', hR', hibp]; ring

/-- Formal self-adjointness of `fourierPartialOp j` in `L²(torusBox N)` for `C¹` `2π`-periodic
functions. -/
theorem integral_fourierPartialOp_mul_conj {N : ℕ} (j : Fin N) {u v : (Fin N → ℝ) → ℂ}
    (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v) (hpu : IsTwoPiPeriodic u)
    (hpv : IsTwoPiPeriodic v) :
    ∫ x in torusBox N, fourierPartialOp j u x * starRingEnd ℂ (v x) =
      ∫ x in torusBox N, u x * starRingEnd ℂ (fourierPartialOp j v x) := by
  have hv_conj : ContDiff ℝ 1 (fun x ↦ starRingEnd ℂ (v x)) := Complex.conjCLE.contDiff.comp hv
  rw [integral_fourierPartialOp_mul j hu hv_conj hpu hpv.conj, ← integral_neg]
  refine setIntegral_congr_fun (measurableSet_torusBox N) fun x _ ↦ ?_
  rw [fourierPartialOp_conj j hv x]; ring

/-- One-step Fourier integration by parts on `torusBox N`:
`∫ x in torusBox N, D_j u x * exp(-i n · x) = n_j * ∫ x in torusBox N, u x * exp(-i n · x)`. -/
theorem integral_fourierPartialOp_mul_torusChar {N : ℕ} (j : Fin N) {u : (Fin N → ℝ) → ℂ}
    (hu : ContDiff ℝ 1 u) (hper : IsTwoPiPeriodic u) (n : Fin N → ℤ) :
    ∫ x in torusBox N,
      fourierPartialOp j u x * Complex.exp (-Complex.I * ∑ i, (n i : ℝ) * x i) =
      (n j : ℂ) * ∫ x in torusBox N, u x * Complex.exp (-Complex.I * ∑ i, (n i : ℝ) * x i) := by
  simp_rw [← torusChar_neg_eq]
  rw [integral_fourierPartialOp_mul j hu (contDiff_torusChar 1 (-n)) hper
    (isTwoPiPeriodic_torusChar (-n)), ← integral_const_mul, ← integral_neg]
  refine setIntegral_congr_fun (measurableSet_torusBox N) fun x _ ↦ ?_
  rw [fourierPartialOp_torusChar]; simp only [Pi.neg_apply, Int.cast_neg]; ring

private theorem integral_iter_mul_torusChar {N : ℕ} (j : Fin N) :
    ∀ (r : ℕ) {u : (Fin N → ℝ) → ℂ}, ContDiff ℝ r u → IsTwoPiPeriodic u → ∀ (n : Fin N → ℤ),
      ∫ x in torusBox N,
          ((fourierPartialOp j)^[r] u x) * Complex.exp (-Complex.I * ∑ i, (n i : ℝ) * x i) =
        (n j : ℂ) ^ r *
          ∫ x in torusBox N, u x * Complex.exp (-Complex.I * ∑ i, (n i : ℝ) * x i)
  | 0, _, _, _, _ => by simp
  | r + 1, u, hu, hper, n => by
      have hu_r := contDiff_fourierPartialOp (by simpa [add_comm 1 r] using hu) j
      have hrec := integral_iter_mul_torusChar j r hu_r (hper.fourierPartialOp j) n
      rw [Function.iterate_succ_apply, hrec,
        integral_fourierPartialOp_mul_torusChar j (hu.of_le (by norm_cast; omega)) hper n,
        pow_succ']
      ring

private theorem integral_foldl_mul_torusChar {N : ℕ} (α : Fin N → ℕ) :
    ∀ (l : List (Fin N)) {u : (Fin N → ℝ) → ℂ}, ContDiff ℝ (l.map α).sum u →
      IsTwoPiPeriodic u → ∀ (n : Fin N → ℤ),
      ∫ x in torusBox N, l.foldl (fun v j ↦ (fourierPartialOp j)^[α j] v) u x *
          Complex.exp (-Complex.I * ∑ i, (n i : ℝ) * x i) =
        ((l.map fun j ↦ (n j : ℝ) ^ α j).prod : ℂ) *
          ∫ x in torusBox N, u x * Complex.exp (-Complex.I * ∑ i, (n i : ℝ) * x i)
  | [], _, _, _, _ => by simp
  | j :: tl, u, hu, hper, n => by
      simp only [List.map_cons, List.sum_cons] at hu
      have hper1 : IsTwoPiPeriodic ((fourierPartialOp j)^[α j] u) :=
        iter_preserves IsTwoPiPeriodic (fun i _ hw ↦ hw.fourierPartialOp i) j (α j) hper
      have h1 := integral_foldl_mul_torusChar α tl
        (contDiff_iter j (α j) (m := (tl.map α).sum)
          (by simpa [add_comm (tl.map α).sum (α j)] using hu)) hper1 n
      have h2 := integral_iter_mul_torusChar j (α j) (hu.of_le (by norm_cast; omega)) hper n
      simp only [List.foldl_cons, List.map_cons, List.prod_cons]
      rw [h1, h2]; push_cast; ring

/-- Multi-index Fourier integration by parts on `torusBox N` for `C^{|α|}` `2π`-periodic
functions:
`∫ x in torusBox N, D^α u x * exp(-i n · x) = n^α * ∫ x in torusBox N, u x * exp(-i n · x)`. -/
theorem integral_multiPartialOp_mul_torusChar {N : ℕ} (α : Fin N → ℕ) {u : (Fin N → ℝ) → ℂ}
    (hu : ContDiff ℝ (multiOrder α) u) (hper : IsTwoPiPeriodic u) (n : Fin N → ℤ) :
    ∫ x in torusBox N,
      multiPartialOp α u x * Complex.exp (-Complex.I * ∑ i, (n i : ℝ) * x i) =
      (multiPow (fun j ↦ (n j : ℝ)) α : ℂ) *
        ∫ x in torusBox N, u x * Complex.exp (-Complex.I * ∑ i, (n i : ℝ) * x i) := by
  have h := integral_foldl_mul_torusChar α (List.finRange N)
    (by simpa [multiOrder_def, Fin.sum_univ_def] using hu) hper n
  rw [multiPartialOp_def]
  simpa [multiPow_def, Fin.prod_univ_def] using h

private theorem integral_iter_mul_conj {N : ℕ} (j : Fin N) :
    ∀ (r : ℕ) {u v : (Fin N → ℝ) → ℂ},
      ContDiff ℝ r u → ContDiff ℝ r v → IsTwoPiPeriodic u → IsTwoPiPeriodic v →
      ∫ x in torusBox N, ((fourierPartialOp j)^[r] u x) * starRingEnd ℂ (v x) =
        ∫ x in torusBox N, u x * starRingEnd ℂ ((fourierPartialOp j)^[r] v x)
  | 0, _, _, _, _, _, _ => rfl
  | r + 1, u, v, hu, hv, hpu, hpv => by
      have hu1 := contDiff_iter j r (m := 1) (by simpa [add_comm 1 r] using hu)
      have hpu_r : IsTwoPiPeriodic ((fourierPartialOp j)^[r] u) :=
        iter_preserves IsTwoPiPeriodic (fun i _ hw ↦ hw.fourierPartialOp i) j r hpu
      have h1 := integral_fourierPartialOp_mul_conj j hu1 (hv.of_le (by norm_cast; omega))
        hpu_r hpv
      have h2 := integral_iter_mul_conj j r (hu.of_le (by norm_cast; omega))
        (contDiff_fourierPartialOp (by simpa [add_comm 1 r] using hv) j) hpu
        (hpv.fourierPartialOp j)
      rw [Function.iterate_succ_apply', h1, h2, ← Function.iterate_succ_apply]

private theorem integral_foldl_mul_conj {N : ℕ} (α : Fin N → ℕ) :
    ∀ (l : List (Fin N)) {m : ℕ} {u v : (Fin N → ℝ) → ℂ}, (l.map α).sum ≤ m →
      ContDiff ℝ m u → ContDiff ℝ m v → IsTwoPiPeriodic u → IsTwoPiPeriodic v →
      ∫ x in torusBox N,
          l.foldl (fun w j ↦ (fourierPartialOp j)^[α j] w) u x * starRingEnd ℂ (v x) =
        ∫ x in torusBox N,
          u x * starRingEnd ℂ (l.foldl (fun w j ↦ (fourierPartialOp j)^[α j] w) v x)
  | [], _, _, _, _, _, _, _, _ => rfl
  | j :: tl, m, u, v, hlm, hu, hv, hpu, hpv => by
      simp only [List.map_cons, List.sum_cons] at hlm
      have hpu1 : IsTwoPiPeriodic ((fourierPartialOp j)^[α j] u) :=
        iter_preserves IsTwoPiPeriodic (fun i _ hw ↦ hw.fourierPartialOp i) j (α j) hpu
      have hpv_tl := foldl_preserves IsTwoPiPeriodic (fun i _ hw ↦ hw.fourierPartialOp i) α tl hpv
      have h1 := integral_foldl_mul_conj α tl le_rfl
        (contDiff_iter j (α j) (m := (tl.map α).sum) (hu.of_le (by norm_cast; omega)))
        (hv.of_le (by norm_cast; omega)) hpu1 hpv
      have h2 := integral_iter_mul_conj j (α j) (hu.of_le (by norm_cast; omega))
        (contDiff_foldl α tl (by omega) hv) hpu hpv_tl
      have hcomm : (fourierPartialOp j)^[α j]
          (tl.foldl (fun w i ↦ (fourierPartialOp i)^[α i] w) v) =
          tl.foldl (fun w i ↦ (fourierPartialOp i)^[α i] w) ((fourierPartialOp j)^[α j] v) :=
        (foldl_comm_iter α j (α j) tl (by omega) hv).symm
      simp only [List.foldl_cons]
      rw [h1, h2, hcomm]

/-- Formal self-adjointness of `multiPartialOp α` in `L²(torusBox N)` for `C^{|α|}` `2π`-periodic
functions. -/
theorem integral_multiPartialOp_mul_conj {N : ℕ} (α : Fin N → ℕ) {u v : (Fin N → ℝ) → ℂ}
    (hu : ContDiff ℝ (multiOrder α) u) (hv : ContDiff ℝ (multiOrder α) v)
    (hpu : IsTwoPiPeriodic u) (hpv : IsTwoPiPeriodic v) :
    ∫ x in torusBox N, multiPartialOp α u x * starRingEnd ℂ (v x) =
      ∫ x in torusBox N, u x * starRingEnd ℂ (multiPartialOp α v x) := by
  have h := integral_foldl_mul_conj α (List.finRange N)
    (by simp [multiOrder_def, Fin.sum_univ_def]) hu hv hpu hpv
  rw [multiPartialOp_def]; exact h

end PeriodicityAndIBP

/-! ### 4. Homogeneous Elliptic Differential Operators and Symbol Bounds -/

section HomogEllipticOp

/-- A constant-coefficient homogeneous elliptic differential operator of positive order `m` on the
`N`-torus: `A(D) = ∑_{|α| = m} coeff α • D^α` with strictly positive principal symbol on
`ℝ^N \ {0}`. -/
@[ext]
structure HomogEllipticOp (N m : ℕ) where
  /-- Coefficients indexed by multi-indices `α : Fin N → ℕ`. -/
  coeff : (Fin N → ℕ) → ℝ
  /-- Coefficients vanish outside multi-indices of order `m`. -/
  coeff_eq_zero_of_ne : ∀ α, multiOrder α ≠ m → coeff α = 0
  /-- The differential order `m` is strictly positive. -/
  order_pos : 0 < m
  /-- Ellipticity: the homogeneous symbol is strictly positive away from `ξ = 0`. -/
  symbol_pos : ∀ ξ : Fin N → ℝ, ξ ≠ 0 →
    0 < ∑ α ∈ multiIndexFinset N m, coeff α * multiPow ξ α

namespace HomogEllipticOp

variable {N m : ℕ}

/-- The homogeneous polynomial symbol `A(ξ) = ∑_{|α| = m} a_α ξ^α` on `Fin N → ℝ`. -/
def symbol (A : HomogEllipticOp N m) (ξ : Fin N → ℝ) : ℝ :=
  ∑ α ∈ multiIndexFinset N m, A.coeff α * multiPow ξ α

theorem symbol_def (A : HomogEllipticOp N m) (ξ : Fin N → ℝ) :
    A.symbol ξ = ∑ α ∈ multiIndexFinset N m, A.coeff α * multiPow ξ α := by rfl

/-- Homogeneity of degree `m` for `HomogEllipticOp.symbol`. -/
theorem symbol_smul (A : HomogEllipticOp N m) (c : ℝ) (ξ : Fin N → ℝ) :
    A.symbol (c • ξ) = c ^ m * A.symbol ξ := by
  rw [symbol_def, symbol_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α hα ↦ ?_
  rw [mem_multiIndexFinset, ← multiOrder_def] at hα
  rw [multiPow_smul, hα]; ring

/-- Sign symmetry of `HomogEllipticOp.symbol`: `A.symbol (-ξ) = (-1)^m * A.symbol ξ`. -/
theorem symbol_neg (A : HomogEllipticOp N m) (ξ : Fin N → ℝ) :
    A.symbol (-ξ) = (-1) ^ m * A.symbol ξ := by
  rw [show -ξ = (-1 : ℝ) • ξ from funext fun _ ↦ by simp, symbol_smul]

@[simp] theorem symbol_zero (A : HomogEllipticOp N m) : A.symbol 0 = 0 := by
  rw [symbol_def]
  refine Finset.sum_eq_zero fun α hα ↦ ?_
  rw [mem_multiIndexFinset, ← multiOrder_def] at hα
  have hne : α ≠ 0 := fun h0 ↦ A.order_pos.ne (by subst h0; simpa [multiOrder_def] using hα)
  rw [multiPow_zero_of_ne_zero hne, mul_zero]

/-- The symbol is strictly positive at every nonzero frequency `ξ ≠ 0`. -/
theorem symbol_pos_of_ne_zero (A : HomogEllipticOp N m) {ξ : Fin N → ℝ} (hξ : ξ ≠ 0) :
    0 < A.symbol ξ := A.symbol_pos ξ hξ

/-- The symbol is globally nonnegative on `Fin N → ℝ`. -/
theorem symbol_nonneg (A : HomogEllipticOp N m) (ξ : Fin N → ℝ) : 0 ≤ A.symbol ξ := by
  rcases eq_or_ne ξ 0 with rfl | hξ
  · simp
  · exact (A.symbol_pos_of_ne_zero hξ).le

/-- The symbol map `ξ ↦ A.symbol ξ` is continuous on `Fin N → ℝ`. -/
theorem continuous_symbol (A : HomogEllipticOp N m) : Continuous A.symbol := by
  rw [show A.symbol = fun ξ ↦ ∑ α ∈ multiIndexFinset N m, A.coeff α * multiPow ξ α from
    funext (symbol_def A)]
  exact continuous_finsetSum _ fun α _ ↦ continuous_const.mul (continuous_multiPow α)

/-- In positive dimension `0 < N`, any homogeneous elliptic operator has even order `m`. -/
theorem even_order (hN : 0 < N) (A : HomogEllipticOp N m) : Even m := by
  let ξ : Fin N → ℝ := Pi.single ⟨0, hN⟩ 1
  have hξ : ξ ≠ 0 := fun h ↦ by have h0 := congrFun h ⟨0, hN⟩; simp [ξ] at h0
  have hnegξ : -ξ ≠ 0 := fun h ↦ hξ (neg_eq_zero.1 h)
  have hp1 := A.symbol_pos_of_ne_zero hξ
  have hp2 := A.symbol_pos_of_ne_zero hnegξ
  by_contra hnot
  rw [symbol_neg, (Nat.not_even_iff_odd.1 hnot).neg_one_pow, neg_one_mul] at hp2
  linarith

/-- Pointwise symbol ellipticity bounds: there exist `c, C > 0` such that
`c * (√(∑ j, ξ j ^ 2)) ^ m ≤ A.symbol ξ ≤ C * (√(∑ j, ξ j ^ 2)) ^ m` for all `ξ : Fin N → ℝ`. -/
theorem exists_bounds_symbol (A : HomogEllipticOp N m) :
    ∃ c > 0, ∃ C > 0, ∀ ξ : Fin N → ℝ,
      c * (Real.sqrt (∑ j, ξ j ^ 2)) ^ m ≤ A.symbol ξ ∧
        A.symbol ξ ≤ C * (Real.sqrt (∑ j, ξ j ^ 2)) ^ m := by
  cases N with
  | zero =>
    refine ⟨1, one_pos, 1, one_pos, fun ξ ↦ ?_⟩
    rw [Subsingleton.elim ξ 0, symbol_zero]; simp [A.order_pos.ne']
  | succ M =>
    let g : (Fin (M + 1) → ℝ) → ℝ := fun ξ ↦ ∑ j, ξ j ^ 2
    let S : Set (Fin (M + 1) → ℝ) := {ξ | g ξ = 1}
    have hS_sub : S ⊆ Metric.closedBall (0 : Fin (M + 1) → ℝ) 1 := fun ξ hξ ↦ by
      rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
      intro j
      have hsq : ξ j ^ 2 ≤ 1 :=
        (Finset.single_le_sum (fun i _ ↦ sq_nonneg (ξ i)) (Finset.mem_univ j)).trans_eq hξ
      rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
      exact (Real.sqrt_le_sqrt hsq).trans_eq Real.sqrt_one
    have hS_compact : IsCompact S :=
      (isCompact_closedBall (0 : Fin (M + 1) → ℝ) 1).of_isClosed_subset
        (isClosed_singleton.preimage (by dsimp [g]; fun_prop)) hS_sub
    have hS_ne : S.Nonempty := ⟨Pi.single 0 1, by simp [S, g, Pi.single_apply]⟩
    obtain ⟨ξmin, hξmin_mem, hξmin⟩ :=
      hS_compact.exists_isMinOn hS_ne A.continuous_symbol.continuousOn
    obtain ⟨ξmax, hξmax_mem, hξmax⟩ :=
      hS_compact.exists_isMaxOn hS_ne A.continuous_symbol.continuousOn
    have hne_of_mem : ∀ {η}, η ∈ S → η ≠ 0 := fun {η} hη h0 ↦ by
      have h1 : g η = 1 := hη; rw [h0] at h1; simp [g] at h1
    refine ⟨A.symbol ξmin, A.symbol_pos_of_ne_zero (hne_of_mem hξmin_mem),
      A.symbol ξmax, A.symbol_pos_of_ne_zero (hne_of_mem hξmax_mem), fun ξ ↦ ?_⟩
    rcases eq_or_ne ξ 0 with rfl | hξ
    · simp [A.order_pos.ne']
    · have hex : ∃ j, ξ j ≠ 0 := by by_contra! h; exact hξ (funext h)
      rcases hex with ⟨j₀, hj₀⟩
      have hg_pos : 0 < g ξ := lt_of_lt_of_le (sq_pos_of_ne_zero hj₀)
        (Finset.single_le_sum (fun i _ ↦ sq_nonneg (ξ i)) (Finset.mem_univ j₀))
      let r : ℝ := Real.sqrt (g ξ)
      have hr_pos : 0 < r := Real.sqrt_pos.2 hg_pos
      let η : Fin (M + 1) → ℝ := r⁻¹ • ξ
      have hη_mem : η ∈ S := by
        change g (r⁻¹ • ξ) = 1
        have hsum : g (r⁻¹ • ξ) = (r ^ 2)⁻¹ * g ξ := by
          simp only [g, Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum, inv_pow]
        rw [hsum, Real.sq_sqrt hg_pos.le, inv_mul_cancel₀ hg_pos.ne']
      have hsym_eq : A.symbol ξ = r ^ m * A.symbol η := by
        have hξ_eq : ξ = r • η := by
          ext j; simp [η, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hr_pos.ne']
        conv_lhs => rw [hξ_eq, A.symbol_smul]
      change A.symbol ξmin * r ^ m ≤ A.symbol ξ ∧ A.symbol ξ ≤ A.symbol ξmax * r ^ m
      rw [hsym_eq, mul_comm (A.symbol ξmin), mul_comm (A.symbol ξmax)]
      exact ⟨mul_le_mul_of_nonneg_left (hξmin hη_mem) (pow_nonneg hr_pos.le m),
        mul_le_mul_of_nonneg_left (hξmax hη_mem) (pow_nonneg hr_pos.le m)⟩

/-- Equivalence between the elliptic spectral weight `1 + A(n)^{2τ}` and the standard Sobolev
weight `(1 + |n|^2)^{τ m}` for every `τ ≥ 0`. -/
theorem exists_sobolev_equiv_bounds (A : HomogEllipticOp N m) {τ : ℝ} (hτ : 0 ≤ τ) :
    ∃ c₁ > 0, ∃ C₁ > 0, ∀ n : Fin N → ℤ,
      c₁ * (1 + ∑ j, (n j : ℝ) ^ 2) ^ (τ * m) ≤
        1 + (A.symbol (fun j ↦ (n j : ℝ))) ^ (2 * τ) ∧
      1 + (A.symbol (fun j ↦ (n j : ℝ))) ^ (2 * τ) ≤
        C₁ * (1 + ∑ j, (n j : ℝ) ^ 2) ^ (τ * m) := by
  rcases eq_or_lt_of_le hτ with rfl | hτ_pos
  · exact ⟨1, one_pos, 2, two_pos, fun _ ↦ by simp; norm_num⟩
  obtain ⟨c, hc, C, hC, hsym⟩ := A.exists_bounds_symbol
  let c₀ : ℝ := min 1 (c ^ (2 * τ)) / (2 : ℝ) ^ (τ * m)
  let C₀ : ℝ := 1 + C ^ (2 * τ)
  have hc₀ : 0 < c₀ := div_pos (lt_min one_pos (Real.rpow_pos_of_pos hc _)) (by positivity)
  refine ⟨c₀, hc₀, C₀, by positivity, fun n ↦ ?_⟩
  let ξ : Fin N → ℝ := fun j ↦ (n j : ℝ)
  let r : ℝ := ∑ j, ξ j ^ 2
  have hr : 0 ≤ r := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hpow_eq : (Real.sqrt r ^ m) ^ (2 * τ) = r ^ (τ * m) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hr, ← Real.rpow_mul (by positivity)]
    congr 1; ring
  obtain ⟨hlo, hhi⟩ := hsym ξ
  have hsym_lo : c ^ (2 * τ) * r ^ (τ * m) ≤ (A.symbol ξ) ^ (2 * τ) := by
    rw [← hpow_eq, ← Real.mul_rpow hc.le (pow_nonneg (Real.sqrt_nonneg r) m)]
    exact Real.rpow_le_rpow (by positivity) hlo (by linarith)
  have hsym_hi : (A.symbol ξ) ^ (2 * τ) ≤ C ^ (2 * τ) * r ^ (τ * m) := by
    rw [← hpow_eq, ← Real.mul_rpow hC.le (pow_nonneg (Real.sqrt_nonneg r) m)]
    exact Real.rpow_le_rpow (A.symbol_nonneg ξ) hhi (by linarith)
  have hp : 0 ≤ τ * m := by positivity
  have hone_add : (1 + r) ^ (τ * m) ≤ (2 : ℝ) ^ (τ * m) * (1 + r ^ (τ * m)) := by
    rcases le_total r 1 with hr1 | hr1
    · have h1 := Real.rpow_le_rpow (by linarith) (show 1 + r ≤ 2 by linarith) hp
      have h2 : (2 : ℝ) ^ (τ * m) * 1 ≤ (2 : ℝ) ^ (τ * m) * (1 + r ^ (τ * m)) :=
        mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (Real.rpow_nonneg hr (τ * m)))
          (by positivity)
      linarith [mul_one ((2 : ℝ) ^ (τ * m))]
    · have h1 := Real.rpow_le_rpow (by linarith) (show 1 + r ≤ 2 * r by linarith) hp
      rw [Real.mul_rpow (by norm_num) hr] at h1
      have h2 : (2 : ℝ) ^ (τ * m) * r ^ (τ * m) ≤ (2 : ℝ) ^ (τ * m) * (1 + r ^ (τ * m)) :=
        mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (by positivity)
      linarith
  have hlower : c₀ * (1 + r) ^ (τ * m) ≤ 1 + (A.symbol ξ) ^ (2 * τ) := by
    have h2pos : (2 : ℝ) ^ (τ * m) ≠ 0 := by positivity
    have hmul : c₀ * (1 + r) ^ (τ * m) ≤ min 1 (c ^ (2 * τ)) * (1 + r ^ (τ * m)) := by
      calc c₀ * (1 + r) ^ (τ * m)
          ≤ c₀ * ((2 : ℝ) ^ (τ * m) * (1 + r ^ (τ * m))) :=
            mul_le_mul_of_nonneg_left hone_add hc₀.le
        _ = min 1 (c ^ (2 * τ)) * (1 + r ^ (τ * m)) := by dsimp only [c₀]; field_simp [h2pos]
    have hmin1 : min 1 (c ^ (2 * τ)) ≤ 1 := min_le_left _ _
    have hmin2 : min 1 (c ^ (2 * τ)) ≤ c ^ (2 * τ) := min_le_right _ _
    have hrp : 0 ≤ r ^ (τ * m) := Real.rpow_nonneg hr _
    exact hmul.trans (by nlinarith)
  have hupper : 1 + (A.symbol ξ) ^ (2 * τ) ≤ C₀ * (1 + r) ^ (τ * m) := by
    have h1 : (1 : ℝ) ≤ (1 + r) ^ (τ * m) := Real.one_le_rpow (by linarith) hp
    have h2 : r ^ (τ * m) ≤ (1 + r) ^ (τ * m) := Real.rpow_le_rpow hr (by linarith) hp
    have hCnn : 0 ≤ C ^ (2 * τ) := Real.rpow_nonneg hC.le _
    calc 1 + (A.symbol ξ) ^ (2 * τ) ≤ 1 + C ^ (2 * τ) * r ^ (τ * m) := add_le_add_right hsym_hi 1
      _ ≤ (1 + C ^ (2 * τ)) * (1 + r) ^ (τ * m) := by nlinarith
  exact ⟨hlower, hupper⟩

/-- Action of the homogeneous elliptic operator `A` on `u : (Fin N → ℝ) → ℂ`:
`A.apply u x = ∑_{|α| = m} a_α D^α u x`. -/
def apply (A : HomogEllipticOp N m) (u : (Fin N → ℝ) → ℂ) (x : Fin N → ℝ) : ℂ :=
  ∑ α ∈ multiIndexFinset N m, (A.coeff α : ℂ) * multiPartialOp α u x

theorem apply_def (A : HomogEllipticOp N m) (u : (Fin N → ℝ) → ℂ) (x : Fin N → ℝ) :
    A.apply u x = ∑ α ∈ multiIndexFinset N m, (A.coeff α : ℂ) * multiPartialOp α u x := by rfl

/-- If `u` is `C^{k + m}`, then `A.apply u` is `C^k`. -/
theorem contDiff_apply (A : HomogEllipticOp N m) {k : ℕ} {u : (Fin N → ℝ) → ℂ}
    (hu : ContDiff ℝ (k + m : ℕ) u) : ContDiff ℝ k (A.apply u) := by
  rw [show A.apply u = fun x ↦ ∑ α ∈ multiIndexFinset N m, (A.coeff α : ℂ) * multiPartialOp α u x
    from funext (apply_def A u)]
  refine ContDiff.sum fun α hα ↦ contDiff_const.mul ?_
  rw [mem_multiIndexFinset, ← multiOrder_def] at hα
  exact contDiff_multiPartialOp α (by omega) hu

/-- Additivity of `A.apply` on `C^m` functions. -/
theorem apply_add (A : HomogEllipticOp N m) {u v : (Fin N → ℝ) → ℂ} (hu : ContDiff ℝ m u)
    (hv : ContDiff ℝ m v) : A.apply (u + v) = A.apply u + A.apply v := by
  funext x
  simp only [apply_def, Pi.add_apply]
  have hterm : ∀ α ∈ multiIndexFinset N m,
      (A.coeff α : ℂ) * multiPartialOp α (u + v) x =
        (A.coeff α : ℂ) * multiPartialOp α u x + (A.coeff α : ℂ) * multiPartialOp α v x := by
    intro α hα; rw [mem_multiIndexFinset, ← multiOrder_def] at hα
    rw [multiPartialOp_add α hα.le hu hv, Pi.add_apply, mul_add]
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]

/-- Scalar homogeneity of `A.apply` for any `c : ℂ`. -/
theorem apply_const_smul (A : HomogEllipticOp N m) (c : ℂ) (u : (Fin N → ℝ) → ℂ) :
    A.apply (c • u) = c • A.apply u := by
  funext x
  simp only [apply_def, Pi.smul_apply, smul_eq_mul, multiPartialOp_const_smul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun α _ ↦ by ring

/-- `A.apply` preserves `2π`-periodicity. -/
theorem apply_periodic (A : HomogEllipticOp N m) {u : (Fin N → ℝ) → ℂ}
    (hu : IsTwoPiPeriodic u) : IsTwoPiPeriodic (A.apply u) := fun x k ↦ by
  simp only [apply_def]
  exact Finset.sum_congr rfl fun α _ ↦ by rw [hu.multiPartialOp α x k]

/-- Fourier characters are eigenfunctions of `A.apply`:
`A.apply (torusChar n) x = A.symbol n * torusChar n x`. -/
theorem apply_torusChar (A : HomogEllipticOp N m) (n : Fin N → ℤ) (x : Fin N → ℝ) :
    A.apply (torusChar n) x = (A.symbol (fun j ↦ (n j : ℝ)) : ℂ) * torusChar n x := by
  rw [apply_def, symbol_def]
  simp_rw [multiPartialOp_torusChar, ← mul_assoc]
  rw [← Finset.sum_mul]; push_cast; rfl

/-- Integration by parts for `A.apply` against Fourier modes on `torusBox N`:
`∫ x in torusBox N, A.apply u x * exp(-i n · x) =
A.symbol n * ∫ x in torusBox N, u x * exp(-i n · x)`. -/
theorem integral_apply_mul_torusChar (A : HomogEllipticOp N m) {u : (Fin N → ℝ) → ℂ}
    (hu : ContDiff ℝ m u) (hper : IsTwoPiPeriodic u) (n : Fin N → ℤ) :
    ∫ x in torusBox N, A.apply u x * Complex.exp (-Complex.I * ∑ i, (n i : ℝ) * x i) =
      (A.symbol (fun j ↦ (n j : ℝ)) : ℂ) *
        ∫ x in torusBox N, u x * Complex.exp (-Complex.I * ∑ i, (n i : ℝ) * x i) := by
  have heq : (fun x ↦ A.apply u x * Complex.exp (-Complex.I * ∑ i, (n i : ℝ) * x i)) =
      fun x ↦ ∑ α ∈ multiIndexFinset N m, (A.coeff α : ℂ) *
        (multiPartialOp α u x * Complex.exp (-Complex.I * ∑ i, (n i : ℝ) * x i)) := by
    ext x; rw [apply_def, Finset.sum_mul]
    exact Finset.sum_congr rfl fun α _ ↦ by ring
  rw [heq, integral_finsetSum]
  · simp_rw [integral_const_mul]
    have hterm : ∀ α ∈ multiIndexFinset N m,
        (A.coeff α : ℂ) * ∫ x in torusBox N,
          multiPartialOp α u x * Complex.exp (-Complex.I * ∑ i, (n i : ℝ) * x i) =
          ((A.coeff α * multiPow (fun j ↦ (n j : ℝ)) α : ℝ) : ℂ) *
            ∫ x in torusBox N, u x * Complex.exp (-Complex.I * ∑ i, (n i : ℝ) * x i) := by
      intro α hα; rw [mem_multiIndexFinset, ← multiOrder_def] at hα
      rw [integral_multiPartialOp_mul_torusChar α (by rwa [hα]) hper n]
      push_cast; ring
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, symbol_def]; push_cast; rfl
  · intro α hα; rw [mem_multiIndexFinset, ← multiOrder_def] at hα
    have hcont_exp : Continuous (fun x : Fin N → ℝ ↦
        Complex.exp (-Complex.I * ∑ i, (n i : ℝ) * x i)) := by
      simpa only [← torusChar_neg_eq] using continuous_torusChar (-n)
    exact integrableOn_torusBox_of_continuous
      (continuous_const.mul ((contDiff_multiPartialOp α (k := 0) (by omega) hu).continuous.mul
        hcont_exp))

/-- Formal self-adjointness of `A.apply` in `L²(torusBox N)` for `C^m` `2π`-periodic functions:
`∫ x in torusBox N, A.apply u x * conj (v x) = ∫ x in torusBox N, u x * conj (A.apply v x)`. -/
theorem integral_apply_mul_conj (A : HomogEllipticOp N m) {u v : (Fin N → ℝ) → ℂ}
    (hu : ContDiff ℝ m u) (hv : ContDiff ℝ m v) (hpu : IsTwoPiPeriodic u)
    (hpv : IsTwoPiPeriodic v) :
    ∫ x in torusBox N, A.apply u x * starRingEnd ℂ (v x) =
      ∫ x in torusBox N, u x * starRingEnd ℂ (A.apply v x) := by
  have hL : (fun x ↦ A.apply u x * starRingEnd ℂ (v x)) =
      fun x ↦ ∑ α ∈ multiIndexFinset N m,
        (A.coeff α : ℂ) * (multiPartialOp α u x * starRingEnd ℂ (v x)) := by
    ext x; rw [apply_def, Finset.sum_mul]; exact Finset.sum_congr rfl fun α _ ↦ by ring
  have hR : (fun x ↦ u x * starRingEnd ℂ (A.apply v x)) =
      fun x ↦ ∑ α ∈ multiIndexFinset N m,
        (A.coeff α : ℂ) * (u x * starRingEnd ℂ (multiPartialOp α v x)) := by
    ext x; rw [apply_def, map_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun α _ ↦ by rw [map_mul, Complex.conj_ofReal]; ring
  rw [hL, hR, integral_finsetSum, integral_finsetSum]
  · refine Finset.sum_congr rfl fun α hα ↦ ?_
    rw [integral_const_mul, integral_const_mul]
    rw [mem_multiIndexFinset, ← multiOrder_def] at hα
    rw [integral_multiPartialOp_mul_conj α (by rwa [hα]) (by rwa [hα]) hpu hpv]
  · intro α hα; rw [mem_multiIndexFinset, ← multiOrder_def] at hα
    exact integrableOn_torusBox_of_continuous (continuous_const.mul (hu.continuous.mul
      (Complex.continuous_conj.comp
        (contDiff_multiPartialOp α (k := 0) (by omega) hv).continuous)))
  · intro α hα; rw [mem_multiIndexFinset, ← multiOrder_def] at hα
    exact integrableOn_torusBox_of_continuous (continuous_const.mul
      ((contDiff_multiPartialOp α (k := 0) (by omega) hu).continuous.mul
        (Complex.continuous_conj.comp hv.continuous)))

end HomogEllipticOp

end HomogEllipticOp

/-! ### 5. Concrete Homogeneous Elliptic Operators -/

section ConcreteOperators

private theorem diag_coeff_eq_zero {N m : ℕ} {α : Fin N → ℕ} (hα : multiOrder α ≠ m) :
    (∑ j : Fin N, if α = Pi.single j m then (1 : ℝ) else 0) = 0 :=
  Finset.sum_eq_zero fun j _ ↦ by
    have hne : α ≠ Pi.single j m := fun h ↦ hα (by rw [h, multiOrder_single])
    simp [hne]

private theorem sum_diag_coeff_mul {N m : ℕ} {R : Type*} [Semiring R] (f : (Fin N → ℕ) → R) :
    ∑ α ∈ multiIndexFinset N m,
        (∑ j : Fin N, if α = Pi.single j m then (1 : R) else 0) * f α =
      ∑ j : Fin N, f (Pi.single j m) := by
  simp_rw [Finset.sum_mul, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_ite_eq']; simp

private theorem sum_ofReal_diag_coeff_mul {N m : ℕ} (f : (Fin N → ℕ) → ℂ) :
    ∑ α ∈ multiIndexFinset N m,
        ((∑ j : Fin N, if α = Pi.single j m then (1 : ℝ) else 0 : ℝ) : ℂ) * f α =
      ∑ j : Fin N, f (Pi.single j m) := by
  have hcast : ∀ α : Fin N → ℕ,
      ((∑ j : Fin N, if α = Pi.single j m then (1 : ℝ) else 0 : ℝ) : ℂ) * f α =
        (∑ j : Fin N, if α = Pi.single j m then (1 : ℂ) else 0) * f α := fun α ↦ by
    congr 1; rw [Complex.ofReal_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> simp
  rw [Finset.sum_congr rfl fun α _ ↦ hcast α]
  exact sum_diag_coeff_mul f

/-- The negative periodic Laplacian `-Δ = ∑ j, D_j^2` as a `HomogEllipticOp N 2` with symbol
`∑ j, ξ j ^ 2`. -/
def negLaplacianOp (N : ℕ) : HomogEllipticOp N 2 where
  coeff α := ∑ j : Fin N, if α = Pi.single j 2 then (1 : ℝ) else 0
  coeff_eq_zero_of_ne _ hα := diag_coeff_eq_zero hα
  order_pos := by omega
  symbol_pos ξ hξ := by
    rw [sum_diag_coeff_mul (multiPow ξ)]
    simp only [multiPow_single]
    have hex : ∃ j : Fin N, ξ j ≠ 0 := by by_contra! h; exact hξ (funext h)
    rcases hex with ⟨j, hj⟩
    exact lt_of_lt_of_le (sq_pos_of_ne_zero hj)
      (Finset.single_le_sum (fun i _ ↦ sq_nonneg (ξ i)) (Finset.mem_univ j))

@[simp] theorem negLaplacianOp_symbol (N : ℕ) (ξ : Fin N → ℝ) :
    (negLaplacianOp N).symbol ξ = ∑ j : Fin N, ξ j ^ 2 := by
  rw [HomogEllipticOp.symbol_def]; exact (sum_diag_coeff_mul (multiPow ξ)).trans (by simp)

/-- Evaluating `(negLaplacianOp N).apply u x` yields `-∑ j, ∂_j (∂_j u) x`. -/
theorem negLaplacianOp_apply (N : ℕ) (u : (Fin N → ℝ) → ℂ) (x : Fin N → ℝ) :
    (negLaplacianOp N).apply u x = -∑ j : Fin N, coordDeriv j (coordDeriv j u) x := by
  rw [HomogEllipticOp.apply_def]
  change ∑ α ∈ multiIndexFinset N 2,
      ((∑ j : Fin N, if α = Pi.single j 2 then (1 : ℝ) else 0 : ℝ) : ℂ) *
        multiPartialOp α u x = _
  rw [sum_ofReal_diag_coeff_mul (fun α ↦ multiPartialOp α u x), ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [multiPartialOp_single]
  change fourierPartialOp j (fourierPartialOp j u) x = -coordDeriv j (coordDeriv j u) x
  have hc : (-Complex.I) • coordDeriv j u = fourierPartialOp j u :=
    funext fun y ↦ (fourierPartialOp_def j u y).symm
  rw [fourierPartialOp_def, ← hc, coordDeriv_const_smul]
  calc (-Complex.I) * ((-Complex.I) * coordDeriv j (coordDeriv j u) x)
      = (Complex.I * Complex.I) * coordDeriv j (coordDeriv j u) x := by ring
    _ = -coordDeriv j (coordDeriv j u) x := by simp

/-- The diagonal even-power elliptic operator `∑ j, D_j^{2k}` of order `2 * k` (`k ≥ 1`) with
symbol `∑ j, ξ j ^ (2 * k)`. -/
def diagEvenPowOp (N k : ℕ) (hk : 1 ≤ k) : HomogEllipticOp N (2 * k) where
  coeff α := ∑ j : Fin N, if α = Pi.single j (2 * k) then (1 : ℝ) else 0
  coeff_eq_zero_of_ne _ hα := diag_coeff_eq_zero hα
  order_pos := by omega
  symbol_pos ξ hξ := by
    rw [sum_diag_coeff_mul (multiPow ξ)]
    simp only [multiPow_single]
    have hex : ∃ j : Fin N, ξ j ≠ 0 := by by_contra! h; exact hξ (funext h)
    rcases hex with ⟨j, hj⟩
    have hpos_j : 0 < ξ j ^ (2 * k) := by rw [pow_mul]; exact pow_pos (sq_pos_of_ne_zero hj) k
    have hnn : ∀ i : Fin N, 0 ≤ ξ i ^ (2 * k) := fun i ↦ by
      rw [pow_mul]; exact pow_nonneg (sq_nonneg _) k
    exact lt_of_lt_of_le hpos_j (Finset.single_le_sum (fun i _ ↦ hnn i) (Finset.mem_univ j))

@[simp] theorem diagEvenPowOp_symbol (N k : ℕ) (hk : 1 ≤ k) (ξ : Fin N → ℝ) :
    (diagEvenPowOp N k hk).symbol ξ = ∑ j : Fin N, ξ j ^ (2 * k) := by
  rw [HomogEllipticOp.symbol_def]; exact (sum_diag_coeff_mul (multiPow ξ)).trans (by simp)

/-- Evaluating `(diagEvenPowOp N k hk).apply u x` yields `∑ j, (fourierPartialOp j)^[2 * k] u x`.
-/
theorem diagEvenPowOp_apply (N k : ℕ) (hk : 1 ≤ k) (u : (Fin N → ℝ) → ℂ) (x : Fin N → ℝ) :
    (diagEvenPowOp N k hk).apply u x = ∑ j : Fin N, (fourierPartialOp j)^[2 * k] u x := by
  rw [HomogEllipticOp.apply_def]
  change ∑ α ∈ multiIndexFinset N (2 * k),
      ((∑ j : Fin N, if α = Pi.single j (2 * k) then (1 : ℝ) else 0 : ℝ) : ℂ) *
        multiPartialOp α u x = _
  rw [sum_ofReal_diag_coeff_mul (fun α ↦ multiPartialOp α u x)]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [multiPartialOp_single]

/-- At `k = 1`, `diagEvenPowOp N 1 le_rfl` coincides with `negLaplacianOp N`. -/
theorem diagEvenPowOp_one (N : ℕ) : diagEvenPowOp N 1 (le_refl 1) = negLaplacianOp N := by
  ext α; simp [diagEvenPowOp, negLaplacianOp]

end ConcreteOperators

end PaperLib.TorusElliptic

end

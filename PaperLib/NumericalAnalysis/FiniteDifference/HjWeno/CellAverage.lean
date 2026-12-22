module

public import PaperLib.NumericalAnalysis.FiniteDifference.HjWeno.Weights
public import PaperLib.NumericalAnalysis.FiniteDifference.HjWeno.Weno5
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Fifth-Order Hamilton–Jacobi Cell-Average WENO Reconstruction and Lax–Friedrichs Hamiltonians

Reusable finite-difference infrastructure for fifth-order Hamilton–Jacobi weighted essentially
non-oscillatory (HJ-WENO5) cell-average derivative reconstruction and Lax–Friedrichs numerical
Hamiltonians on canonical real, integer-grid, and polynomial carriers, building on the shared
WENO weights (`wenoRawWeight`, `wenoWeights`, `wenoRecon`) and optimal linear weights
(`hjWeno5LinearWeights`) from
`PaperLib.NumericalAnalysis.FiniteDifference.HjWeno.{Weights,Weno5}`:
1. **1D uniform grid & divided differences**: `uniformGridPoint`, `fwdDiff`, `bwdDiff`, shift
   reciprocity, constant annihilation, affine exactness, and polynomial-derivative cell averages.
2. **Cell-average polynomial reconstruction (`Polynomial ℝ`)**: uniqueness from uniform cell
   averages (`eq_of_natDegree_le_of_cellAvg_eq`), quartic (`hjWeno5PolyLeft`, `hjWeno5PolyRight`)
   and quadratic substencil (`hjWeno5SubPolyLeft`, `hjWeno5SubPolyRight`) reconstructions, nodal
   evaluations, monomial coefficients (`coeff 1`, `coeff 2`), shifted derivatives, and symmetry.
3. **Ideal weights, polynomial exactness & nonlinear weight perturbation bounds**:
   `hjWeno5LinearWeightsRight`, cubic/quintic derivative exactness with sextic sharpness,
   positivity/partition-of-unity of `wenoWeights` under `0 < ε + β k` (covering `ε = 0` with
   strictly positive smoothness indicators), and quantitative perturbation bound
   `abs_wenoWeights_sub_linear_le`.
4. **Lax–Friedrichs numerical Hamiltonians (1D & 2D)**: `hjLaxFriedrichsHamiltonian` and
   `hjLaxFriedrichsHamiltonian2D`, consistency, directional monotonicity, and Lipschitz bounds.

## Main declarations

* `NumericalAnalysis.uniformGridPoint`, `fwdDiff`, `bwdDiff`, `bwdDiff_eq_fwdDiff_sub_one`,
  `fwdDiff_const`, `bwdDiff_const`, `fwdDiff_affine`, `bwdDiff_affine`,
  `cellAvg_derivative_eq_fwdDiff`.
* `NumericalAnalysis.eq_of_natDegree_le_of_cellAvg_eq`, `hjWeno5PolyLeft`, `hjWeno5PolyRight`,
  `hjWeno5SubPolyLeft`, `hjWeno5SubPolyRight`, `hjWeno5PolyLeft_natDegree_le`,
  `hjWeno5PolyLeft_cellAvg`, `hjWeno5PolyLeft_unique`, `hjWeno5PolyLeft_eval`,
  `hjWeno5PolyRight_natDegree_le`, `hjWeno5PolyRight_cellAvg`, `hjWeno5PolyRight_unique`,
  `hjWeno5PolyRight_eval`, `hjWeno5SubPolyLeft_natDegree_le`, `hjWeno5SubPolyLeft_cellAvg`,
  `hjWeno5SubPolyLeft_unique`, `hjWeno5SubPolyRight_natDegree_le`, `hjWeno5SubPolyRight_cellAvg`,
  `hjWeno5SubPolyRight_unique`, `hjWeno5SubPolyLeft_eq_quadratic`,
  `hjWeno5SubPolyLeft_coeff_one_zero`, `hjWeno5SubPolyLeft_coeff_one_one`,
  `hjWeno5SubPolyLeft_coeff_one_two`, `hjWeno5SubPolyLeft_coeff_two_zero`,
  `hjWeno5SubPolyLeft_coeff_two_one`, `hjWeno5SubPolyLeft_coeff_two_two`,
  `hjWeno5SubPolyLeft_deriv_shift`, `hjWeno5PolyRight_eval_mirror`,
  `hjWeno5SubPolyRight_eval_mirror`.
* `NumericalAnalysis.hjWeno5LinearWeightsRight`, `hjWeno5LinearWeightsRight_pos`,
  `sum_hjWeno5LinearWeightsRight_eq_one`,
  `sum_hjWeno5LinearWeights_mul_subPolyLeft_eval`,
  `sum_hjWeno5LinearWeightsRight_mul_subPolyRight_eval`,
  `hjWeno5SubPolyLeft_eval_poly_exact`, `hjWeno5PolyLeft_eval_poly_exact`,
  `hjWeno5SubPolyRight_eval_poly_exact`, `hjWeno5PolyRight_eval_poly_exact`,
  `sum_wenoRawWeight_pos_of_add_pos`, `wenoWeights_pos_of_add_pos`,
  `sum_wenoWeights_eq_one_of_add_pos`, `wenoWeights_lt_one_of_add_pos`,
  `abs_wenoWeights_sub_linear_le`, `wenoWeights_rough_stencil_lt`.
* `NumericalAnalysis.hjLaxFriedrichsHamiltonian`, `hjLaxFriedrichsHamiltonian_consistent`,
  `hjLaxFriedrichsHamiltonian_antitone_pos`, `hjLaxFriedrichsHamiltonian_monotone_neg`,
  `abs_hjLaxFriedrichsHamiltonian_sub_le`, `hjLaxFriedrichsHamiltonian2D`,
  `hjLaxFriedrichsHamiltonian2D_consistent`, `hjLaxFriedrichsHamiltonian2D_antitone_uxPos`,
  `hjLaxFriedrichsHamiltonian2D_monotone_uxNeg`, `hjLaxFriedrichsHamiltonian2D_antitone_uyPos`,
  `hjLaxFriedrichsHamiltonian2D_monotone_uyNeg`, `abs_hjLaxFriedrichsHamiltonian2D_sub_le`.

## References

* Samala Rathan, Biswarup Biswas, *Arc length based WENO scheme for Hamilton-Jacobi Equations*,
  arXiv:1909.13263 (2019) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Polynomial

namespace NumericalAnalysis

/-! ### 1. 1D Uniform Grid and Forward/Backward Divided Differences -/
section UniformGrid1D
/-- 1D uniform grid node $x_i = i\,\Delta x$ with mesh spacing `dx` and integer index `i`. -/
def uniformGridPoint (dx : ℝ) (i : ℤ) : ℝ := (i : ℝ) * dx

/-- Forward divided difference $\Delta_x^+ \varphi_j = (\varphi_{j+1} - \varphi_j) / \Delta x$. -/
noncomputable def fwdDiff (dx : ℝ) (φ : ℤ → ℝ) (j : ℤ) : ℝ := (φ (j + 1) - φ j) / dx

/-- Backward divided difference $\Delta_x^- \varphi_j = (\varphi_j - \varphi_{j-1}) / \Delta x$. -/
noncomputable def bwdDiff (dx : ℝ) (φ : ℤ → ℝ) (j : ℤ) : ℝ := (φ j - φ (j - 1)) / dx

lemma uniformGridPoint_def (dx : ℝ) (i : ℤ) : uniformGridPoint dx i = (i : ℝ) * dx := rfl

lemma fwdDiff_def (dx : ℝ) (φ : ℤ → ℝ) (j : ℤ) : fwdDiff dx φ j = (φ (j + 1) - φ j) / dx := rfl

lemma bwdDiff_def (dx : ℝ) (φ : ℤ → ℝ) (j : ℤ) : bwdDiff dx φ j = (φ j - φ (j - 1)) / dx := rfl

@[simp, grind =] lemma uniformGridPoint_zero (dx : ℝ) :
    uniformGridPoint dx 0 = 0 := by simp [uniformGridPoint]

@[grind =] lemma uniformGridPoint_one (dx : ℝ) :
    uniformGridPoint dx 1 = dx := by simp [uniformGridPoint]

/-- Additivity of `uniformGridPoint` in the lattice index. -/
theorem uniformGridPoint_add (dx : ℝ) (i j : ℤ) :
    uniformGridPoint dx (i + j) = uniformGridPoint dx i + uniformGridPoint dx j := by
  simp only [uniformGridPoint_def, Int.cast_add]; ring

/-- Injectivity of `uniformGridPoint dx` whenever `dx ≠ 0`. -/
theorem uniformGridPoint_injective {dx : ℝ} (hdx : dx ≠ 0) :
    Function.Injective (uniformGridPoint dx) := fun _ _ hij ↦
  Int.cast_injective (mul_right_cancel₀ hdx hij)

/-- Shift identity $\Delta_x^- \varphi_j = \Delta_x^+ \varphi_{j-1}$. -/
theorem bwdDiff_eq_fwdDiff_sub_one (dx : ℝ) (φ : ℤ → ℝ) (j : ℤ) :
    bwdDiff dx φ j = fwdDiff dx φ (j - 1) := by rw [bwdDiff_def, fwdDiff_def, sub_add_cancel]

@[simp] theorem fwdDiff_const (dx c : ℝ) (j : ℤ) : fwdDiff dx (fun _ ↦ c) j = 0 := by simp [fwdDiff]

@[simp] theorem bwdDiff_const (dx c : ℝ) (j : ℤ) : bwdDiff dx (fun _ ↦ c) j = 0 := by simp [bwdDiff]

/-- Exactness of `fwdDiff` on affine grid profiles $k \mapsto a x_k + b$ when `dx ≠ 0`. -/
theorem fwdDiff_affine {dx : ℝ} (hdx : dx ≠ 0) (a b : ℝ) (j : ℤ) :
    fwdDiff dx (fun k ↦ a * uniformGridPoint dx k + b) j = a := by
  rw [fwdDiff_def, uniformGridPoint_def, uniformGridPoint_def, Int.cast_add, Int.cast_one]
  field_simp [hdx]; ring

/-- Exactness of `bwdDiff` on affine grid profiles $k \mapsto a x_k + b$ when `dx ≠ 0`. -/
theorem bwdDiff_affine {dx : ℝ} (hdx : dx ≠ 0) (a b : ℝ) (j : ℤ) :
    bwdDiff dx (fun k ↦ a * uniformGridPoint dx k + b) j = a := by
  rw [bwdDiff_eq_fwdDiff_sub_one, fwdDiff_affine hdx]

private lemma continuous_poly_eval (P : ℝ[X]) : Continuous (fun x ↦ P.eval x) :=
  continuous_iff_continuousAt.mpr fun x ↦ (P.hasDerivAt x).continuousAt

private lemma integral_eval_derivative (F : ℝ[X]) (a b : ℝ) :
    ∫ ξ in a..b, F.derivative.eval ξ = F.eval b - F.eval a :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ F.hasDerivAt x)
    ((continuous_poly_eval F.derivative).intervalIntegrable a b)

/-- Cell average of `f.derivative` over $[x_j, x_{j+1}]$ equals `fwdDiff dx` of nodal samples. -/
theorem cellAvg_derivative_eq_fwdDiff (dx : ℝ) (f : ℝ[X]) (j : ℤ) :
    (1 / dx) * ∫ ξ in uniformGridPoint dx j..uniformGridPoint dx (j + 1), f.derivative.eval ξ =
      fwdDiff dx (fun k ↦ f.eval (uniformGridPoint dx k)) j := by
  rw [integral_eval_derivative, fwdDiff_def, one_div_mul_eq_div]
end UniformGrid1D

/-! ### 2. Exact Cell-Average Polynomial Reconstruction (`Polynomial ℝ`) -/
section CellAverageReconstruction
open Polynomial

private noncomputable def formalAntideriv (p : ℝ[X]) : ℝ[X] :=
  ∑ m ∈ Finset.range (p.natDegree + 1), C (p.coeff m / ((m : ℝ) + 1)) * X ^ (m + 1)

private lemma derivative_formalAntideriv (p : ℝ[X]) : (formalAntideriv p).derivative = p := by
  rw [formalAntideriv, derivative_sum]
  refine (Finset.sum_congr rfl fun m _ ↦ ?_).trans (as_sum_range_C_mul_X_pow p).symm
  rw [derivative_C_mul_X_pow, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one,
    div_mul_cancel₀ _ (by positivity)]

private lemma natDegree_formalAntideriv_le {p : ℝ[X]} {d : ℕ} (hp : p.natDegree ≤ d) :
    (formalAntideriv p).natDegree ≤ d + 1 :=
  natDegree_sum_le_of_forall_le _ _ fun m hm ↦
    (natDegree_C_mul_X_pow_le _ _).trans (by rw [Finset.mem_range] at hm; omega)

/-- Uniqueness of cell-average polynomial reconstruction on `d + 1` consecutive uniform cells:
if `dx ≠ 0` and `p, q : Polynomial ℝ` of `natDegree ≤ d` have identical cell averages on
$[x_{j_0 + r}, x_{j_0 + r + 1}]$ for all `r : Fin (d + 1)`, then `p = q`. -/
theorem eq_of_natDegree_le_of_cellAvg_eq {dx : ℝ} (hdx : dx ≠ 0) {d : ℕ} {p q : ℝ[X]}
    (hp : p.natDegree ≤ d) (hq : q.natDegree ≤ d) (j₀ : ℤ)
    (havg : ∀ r : Fin (d + 1),
      (1 / dx) * ∫ ξ in uniformGridPoint dx (j₀ + r)..uniformGridPoint dx (j₀ + r + 1), p.eval ξ =
        (1 / dx) * ∫ ξ in uniformGridPoint dx (j₀ + r)..uniformGridPoint dx (j₀ + r + 1),
          q.eval ξ) : p = q := by
  let P₀ := formalAntideriv (p - q)
  let F := P₀ - C (P₀.eval (uniformGridPoint dx j₀))
  have hF_deriv : F.derivative = p - q := by simp [F, P₀, derivative_formalAntideriv]
  have hF_deg : F.natDegree ≤ d + 1 := (natDegree_sub_le _ _).trans
    (max_le (natDegree_formalAntideriv_le ((natDegree_sub_le p q).trans (max_le hp hq))) (by simp))
  have hstep : ∀ r : Fin (d + 1), F.eval (uniformGridPoint dx (j₀ + (r : ℕ) + 1)) -
      F.eval (uniformGridPoint dx (j₀ + (r : ℕ))) = 0 := fun r ↦ by
    rw [← integral_eval_derivative, hF_deriv]; simp only [eval_sub]
    rw [intervalIntegral.integral_sub ((continuous_poly_eval p).intervalIntegrable _ _)
      ((continuous_poly_eval q).intervalIntegrable _ _)]
    exact sub_eq_zero.mpr (mul_left_cancel₀ (one_div_ne_zero hdx) (havg r))
  have heval : ∀ k : ℕ, k ≤ d + 1 → F.eval (uniformGridPoint dx (j₀ + k)) = 0 := fun k hk ↦ by
    induction k with
    | zero => simp [F]
    | succ k ih =>
      rw [Nat.cast_add, Nat.cast_one, ← add_assoc]; linarith [hstep ⟨k, by omega⟩, ih (by omega)]
  have hinj : Function.Injective (fun m : Fin (d + 2) ↦ uniformGridPoint dx (j₀ + (m : ℕ))) :=
    fun _ _ hm ↦ Fin.ext (by have := uniformGridPoint_injective hdx hm; omega)
  have hF0 : F = 0 := eq_zero_of_natDegree_lt_card_of_eval_eq_zero F hinj
    (fun m ↦ heval m.val (by omega)) (by simp only [Fintype.card_fin]; omega)
  exact sub_eq_zero.mp (by rw [← hF_deriv, hF0, derivative_zero])

private noncomputable def scaledX (dx : ℝ) (i : ℤ) : ℝ[X] :=
  C (1 / dx) * (X - C (uniformGridPoint dx i))

private lemma fold_scaledX (dx : ℝ) (i : ℤ) :
    C (1 / dx) * (X - C (uniformGridPoint dx i)) = scaledX dx i := rfl

private lemma natDegree_scaled_le (dx : ℝ) (i : ℤ) : (scaledX dx i).natDegree ≤ 1 :=
  (natDegree_C_mul_le _ _).trans (by rw [natDegree_X_sub_C])

private lemma deriv_scaledX (dx : ℝ) (i : ℤ) : (scaledX dx i).derivative = C (1 / dx) := by
  simp [scaledX]

private lemma eval_scaledX_shift {dx : ℝ} (hdx : dx ≠ 0) (i r : ℤ) :
    (scaledX dx i).eval (uniformGridPoint dx (i + r)) = (r : ℝ) := by
  simp only [scaledX, eval_mul, eval_C, eval_sub, eval_X, uniformGridPoint_def, Int.cast_add]
  field_simp [hdx]; ring

private lemma natDegree_quartic_le {s : ℝ[X]} (hs : s.natDegree ≤ 1) (a₀ a₁ a₂ a₃ a₄ : ℝ) :
    (C a₀ + C a₁ * s + C a₂ * s ^ 2 + C a₃ * s ^ 3 + C a₄ * s ^ 4).natDegree ≤ 4 := by
  have hm : ∀ m : ℕ, m ≤ 4 → ∀ c : ℝ, (C c * s ^ m).natDegree ≤ 4 := fun m hm c ↦
    (natDegree_C_mul_le _ _).trans (natDegree_pow_le.trans (by nlinarith))
  refine (natDegree_add_le _ _).trans (max_le ?_ (hm 4 (by omega) a₄))
  refine (natDegree_add_le _ _).trans (max_le ?_ (hm 3 (by omega) a₃))
  refine (natDegree_add_le _ _).trans (max_le ?_ (hm 2 (by omega) a₂))
  exact (natDegree_add_le _ _).trans
    (max_le (natDegree_C a₀ ▸ Nat.zero_le 4) (by simpa using hm 1 (by omega) a₁))

private lemma natDegree_quadratic_le {s : ℝ[X]} (hs : s.natDegree ≤ 1) (a₀ a₁ a₂ : ℝ) :
    (C a₀ + C a₁ * s + C a₂ * s ^ 2).natDegree ≤ 2 := by
  have h1 : (C a₁ * s).natDegree ≤ 2 := (natDegree_C_mul_le _ _).trans (hs.trans (by omega))
  have h2 : (C a₂ * s ^ 2).natDegree ≤ 2 :=
    (natDegree_C_mul_le _ _).trans (natDegree_pow_le.trans (by omega))
  exact (natDegree_add_le _ _).trans
    (max_le ((natDegree_add_le _ _).trans (max_le (natDegree_C a₀ ▸ Nat.zero_le 2) h1)) h2)

private lemma cellAvg_quarticScaled {dx : ℝ} (hdx : dx ≠ 0) (i r : ℤ) (a₀ a₁ a₂ a₃ a₄ : ℝ) :
    (1 / dx) * ∫ ξ in uniformGridPoint dx (i + r)..uniformGridPoint dx (i + r + 1),
        (C a₀ + C a₁ * scaledX dx i + C a₂ * scaledX dx i ^ 2 + C a₃ * scaledX dx i ^ 3 +
          C a₄ * scaledX dx i ^ 4).eval ξ =
      a₀ + a₁ / 2 * (((r : ℝ) + 1) ^ 2 - (r : ℝ) ^ 2) +
        a₂ / 3 * (((r : ℝ) + 1) ^ 3 - (r : ℝ) ^ 3) +
        a₃ / 4 * (((r : ℝ) + 1) ^ 4 - (r : ℝ) ^ 4) +
        a₄ / 5 * (((r : ℝ) + 1) ^ 5 - (r : ℝ) ^ 5) := by
  let P : ℝ[X] := C a₀ + C a₁ * scaledX dx i + C a₂ * scaledX dx i ^ 2 +
    C a₃ * scaledX dx i ^ 3 + C a₄ * scaledX dx i ^ 4
  let Q : ℝ[X] := C dx * (C a₀ * scaledX dx i + C (a₁ / 2) * scaledX dx i ^ 2 +
    C (a₂ / 3) * scaledX dx i ^ 3 + C (a₃ / 4) * scaledX dx i ^ 4 + C (a₄ / 5) * scaledX dx i ^ 5)
  have hanti : ∀ x ∈ Set.uIcc (uniformGridPoint dx (i + r)) (uniformGridPoint dx (i + r + 1)),
      HasDerivAt (fun ξ ↦ Q.eval ξ) (P.eval x) x := fun x _ ↦
    (Q.hasDerivAt x).congr_deriv (by
      simp only [Q, P, derivative_mul, derivative_add, derivative_pow, derivative_C, zero_mul,
        zero_add, deriv_scaledX, eval_add, eval_mul, eval_pow, eval_C]
      push_cast; field_simp [hdx])
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hanti
    ((continuous_poly_eval P).intervalIntegrable _ _), show i + r + 1 = i + (r + 1) by omega]
  simp only [Q, eval_mul, eval_add, eval_pow, eval_C, eval_scaledX_shift hdx, Int.cast_add,
    Int.cast_one]; field_simp [hdx]; ring

private lemma cellAvg_quadraticScaled {dx : ℝ} (hdx : dx ≠ 0) (i r : ℤ) (a₀ a₁ a₂ : ℝ) :
    (1 / dx) * ∫ ξ in uniformGridPoint dx (i + r)..uniformGridPoint dx (i + r + 1),
        (C a₀ + C a₁ * scaledX dx i + C a₂ * scaledX dx i ^ 2).eval ξ =
      a₀ + a₁ / 2 * (((r : ℝ) + 1) ^ 2 - (r : ℝ) ^ 2) +
        a₂ / 3 * (((r : ℝ) + 1) ^ 3 - (r : ℝ) ^ 3) := by
  simpa using cellAvg_quarticScaled hdx i r a₀ a₁ a₂ 0 0

private lemma int_add_neg_three (i : ℤ) : i + -3 = i - 3 := by omega

private lemma int_add_neg_two (i : ℤ) : i + -2 = i - 2 := by omega

private lemma int_add_neg_one (i : ℤ) : i + -1 = i - 1 := by omega

/-- Left-biased HJ-WENO5 quartic reconstruction polynomial on $\{i - 3, \dots, i + 1\}$. -/
noncomputable def hjWeno5PolyLeft (dx : ℝ) (φ : ℤ → ℝ) (i : ℤ) : ℝ[X] :=
  let s := C (1 / dx) * (X - C (uniformGridPoint dx i)); let d := fwdDiff dx φ
  C (1 / 30 * d (i - 3) - 13 / 60 * d (i - 2) + 47 / 60 * d (i - 1) + 9 / 20 * d i -
      1 / 20 * d (i + 1)) +
    C (1 / 12 * d (i - 2) - 5 / 4 * d (i - 1) + 5 / 4 * d i - 1 / 12 * d (i + 1)) * s +
    C (-(1 / 8) * d (i - 3) + 3 / 4 * d (i - 2) - d (i - 1) + 1 / 4 * d i +
      1 / 8 * d (i + 1)) * s ^ 2 +
    C (-(1 / 6) * d (i - 2) + 1 / 2 * d (i - 1) - 1 / 2 * d i + 1 / 6 * d (i + 1)) * s ^ 3 +
    C (1 / 24 * d (i - 3) - 1 / 6 * d (i - 2) + 1 / 4 * d (i - 1) - 1 / 6 * d i +
      1 / 24 * d (i + 1)) * s ^ 4

lemma hjWeno5PolyLeft_def (dx : ℝ) (φ : ℤ → ℝ) (i : ℤ) :
    hjWeno5PolyLeft dx φ i =
      let s := C (1 / dx) * (X - C (uniformGridPoint dx i)); let d := fwdDiff dx φ
      C (1 / 30 * d (i - 3) - 13 / 60 * d (i - 2) + 47 / 60 * d (i - 1) + 9 / 20 * d i -
          1 / 20 * d (i + 1)) +
        C (1 / 12 * d (i - 2) - 5 / 4 * d (i - 1) + 5 / 4 * d i - 1 / 12 * d (i + 1)) * s +
        C (-(1 / 8) * d (i - 3) + 3 / 4 * d (i - 2) - d (i - 1) + 1 / 4 * d i +
          1 / 8 * d (i + 1)) * s ^ 2 +
        C (-(1 / 6) * d (i - 2) + 1 / 2 * d (i - 1) - 1 / 2 * d i + 1 / 6 * d (i + 1)) * s ^ 3 +
        C (1 / 24 * d (i - 3) - 1 / 6 * d (i - 2) + 1 / 4 * d (i - 1) - 1 / 6 * d i +
          1 / 24 * d (i + 1)) * s ^ 4 := rfl

/-- `hjWeno5PolyLeft` has polynomial degree at most `4`. -/
theorem hjWeno5PolyLeft_natDegree_le (dx : ℝ) (φ : ℤ → ℝ) (i : ℤ) :
    (hjWeno5PolyLeft dx φ i).natDegree ≤ 4 := by
  dsimp only [hjWeno5PolyLeft]; rw [fold_scaledX]
  exact natDegree_quartic_le (natDegree_scaled_le dx i) _ _ _ _ _

/-- Exact cell-average reproduction of `hjWeno5PolyLeft` on $j \in \{i - 3, \dots, i + 1\}$. -/
theorem hjWeno5PolyLeft_cellAvg {dx : ℝ} (hdx : dx ≠ 0) (φ : ℤ → ℝ) (i j : ℤ)
    (hj : i - 3 ≤ j ∧ j ≤ i + 1) :
    (1 / dx) * ∫ ξ in uniformGridPoint dx j..uniformGridPoint dx (j + 1),
        (hjWeno5PolyLeft dx φ i).eval ξ = fwdDiff dx φ j := by
  have hc : j = i + -3 ∨ j = i + -2 ∨ j = i + -1 ∨ j = i + 0 ∨ j = i + 1 := by omega
  dsimp only [hjWeno5PolyLeft]
  rcases hc with rfl | rfl | rfl | rfl | rfl <;>
    · simp_rw [fold_scaledX]; rw [cellAvg_quarticScaled hdx]
      simp only [int_add_neg_three, int_add_neg_two, int_add_neg_one, add_zero, Int.cast_neg,
        Int.cast_ofNat, Int.cast_zero, Int.cast_one]; ring

/-- Uniqueness of `hjWeno5PolyLeft` from its five stencil cell averages when `dx ≠ 0`. -/
theorem hjWeno5PolyLeft_unique {dx : ℝ} (hdx : dx ≠ 0) (φ : ℤ → ℝ) (i : ℤ) {p : ℝ[X]}
    (hp : p.natDegree ≤ 4) (havg : ∀ j : ℤ, i - 3 ≤ j ∧ j ≤ i + 1 →
      (1 / dx) * ∫ ξ in uniformGridPoint dx j..uniformGridPoint dx (j + 1), p.eval ξ =
        fwdDiff dx φ j) : p = hjWeno5PolyLeft dx φ i :=
  eq_of_natDegree_le_of_cellAvg_eq hdx hp (hjWeno5PolyLeft_natDegree_le dx φ i) (i - 3) fun r ↦ by
    have hr : i - 3 ≤ i - 3 + (r : ℤ) ∧ i - 3 + (r : ℤ) ≤ i + 1 := ⟨by omega, by omega⟩
    rw [havg _ hr, hjWeno5PolyLeft_cellAvg hdx φ i _ hr]

/-- Closed-form evaluation of `hjWeno5PolyLeft` at `uniformGridPoint dx i`. -/
@[simp, grind =] theorem hjWeno5PolyLeft_eval (dx : ℝ) (φ : ℤ → ℝ) (i : ℤ) :
    (hjWeno5PolyLeft dx φ i).eval (uniformGridPoint dx i) =
      (1 / 30) * fwdDiff dx φ (i - 3) - (13 / 60) * fwdDiff dx φ (i - 2) +
        (47 / 60) * fwdDiff dx φ (i - 1) + (9 / 20) * fwdDiff dx φ i -
        (1 / 20) * fwdDiff dx φ (i + 1) := by simp [hjWeno5PolyLeft]

/-- Right-biased HJ-WENO5 quartic reconstruction polynomial on $\{i - 2, \dots, i + 2\}$. -/
noncomputable def hjWeno5PolyRight (dx : ℝ) (φ : ℤ → ℝ) (i : ℤ) : ℝ[X] :=
  let s := C (1 / dx) * (X - C (uniformGridPoint dx i)); let d := fwdDiff dx φ
  C (-(1 / 20) * d (i - 2) + 9 / 20 * d (i - 1) + 47 / 60 * d i - 13 / 60 * d (i + 1) +
      1 / 30 * d (i + 2)) +
    C (1 / 12 * d (i - 2) - 5 / 4 * d (i - 1) + 5 / 4 * d i - 1 / 12 * d (i + 1)) * s +
    C (1 / 8 * d (i - 2) + 1 / 4 * d (i - 1) - d i + 3 / 4 * d (i + 1) -
      1 / 8 * d (i + 2)) * s ^ 2 +
    C (-(1 / 6) * d (i - 2) + 1 / 2 * d (i - 1) - 1 / 2 * d i + 1 / 6 * d (i + 1)) * s ^ 3 +
    C (1 / 24 * d (i - 2) - 1 / 6 * d (i - 1) + 1 / 4 * d i - 1 / 6 * d (i + 1) +
      1 / 24 * d (i + 2)) * s ^ 4

lemma hjWeno5PolyRight_def (dx : ℝ) (φ : ℤ → ℝ) (i : ℤ) :
    hjWeno5PolyRight dx φ i =
      let s := C (1 / dx) * (X - C (uniformGridPoint dx i)); let d := fwdDiff dx φ
      C (-(1 / 20) * d (i - 2) + 9 / 20 * d (i - 1) + 47 / 60 * d i - 13 / 60 * d (i + 1) +
          1 / 30 * d (i + 2)) +
        C (1 / 12 * d (i - 2) - 5 / 4 * d (i - 1) + 5 / 4 * d i - 1 / 12 * d (i + 1)) * s +
        C (1 / 8 * d (i - 2) + 1 / 4 * d (i - 1) - d i + 3 / 4 * d (i + 1) -
          1 / 8 * d (i + 2)) * s ^ 2 +
        C (-(1 / 6) * d (i - 2) + 1 / 2 * d (i - 1) - 1 / 2 * d i + 1 / 6 * d (i + 1)) * s ^ 3 +
        C (1 / 24 * d (i - 2) - 1 / 6 * d (i - 1) + 1 / 4 * d i - 1 / 6 * d (i + 1) +
          1 / 24 * d (i + 2)) * s ^ 4 := rfl

/-- `hjWeno5PolyRight` has polynomial degree at most `4`. -/
theorem hjWeno5PolyRight_natDegree_le (dx : ℝ) (φ : ℤ → ℝ) (i : ℤ) :
    (hjWeno5PolyRight dx φ i).natDegree ≤ 4 := by
  dsimp only [hjWeno5PolyRight]; rw [fold_scaledX]
  exact natDegree_quartic_le (natDegree_scaled_le dx i) _ _ _ _ _

/-- Exact cell-average reproduction of `hjWeno5PolyRight` on $j \in \{i - 2, \dots, i + 2\}$. -/
theorem hjWeno5PolyRight_cellAvg {dx : ℝ} (hdx : dx ≠ 0) (φ : ℤ → ℝ) (i j : ℤ)
    (hj : i - 2 ≤ j ∧ j ≤ i + 2) :
    (1 / dx) * ∫ ξ in uniformGridPoint dx j..uniformGridPoint dx (j + 1),
        (hjWeno5PolyRight dx φ i).eval ξ = fwdDiff dx φ j := by
  have hc : j = i + -2 ∨ j = i + -1 ∨ j = i + 0 ∨ j = i + 1 ∨ j = i + 2 := by omega
  dsimp only [hjWeno5PolyRight]
  rcases hc with rfl | rfl | rfl | rfl | rfl <;>
    · simp_rw [fold_scaledX]; rw [cellAvg_quarticScaled hdx]
      simp only [int_add_neg_two, int_add_neg_one, add_zero, Int.cast_neg, Int.cast_ofNat,
        Int.cast_zero, Int.cast_one]; ring

/-- Uniqueness of `hjWeno5PolyRight` from its five stencil cell averages when `dx ≠ 0`. -/
theorem hjWeno5PolyRight_unique {dx : ℝ} (hdx : dx ≠ 0) (φ : ℤ → ℝ) (i : ℤ) {p : ℝ[X]}
    (hp : p.natDegree ≤ 4) (havg : ∀ j : ℤ, i - 2 ≤ j ∧ j ≤ i + 2 →
      (1 / dx) * ∫ ξ in uniformGridPoint dx j..uniformGridPoint dx (j + 1), p.eval ξ =
        fwdDiff dx φ j) : p = hjWeno5PolyRight dx φ i :=
  eq_of_natDegree_le_of_cellAvg_eq hdx hp (hjWeno5PolyRight_natDegree_le dx φ i) (i - 2) fun r ↦ by
    have hr : i - 2 ≤ i - 2 + (r : ℤ) ∧ i - 2 + (r : ℤ) ≤ i + 2 := ⟨by omega, by omega⟩
    rw [havg _ hr, hjWeno5PolyRight_cellAvg hdx φ i _ hr]

/-- Closed-form evaluation of `hjWeno5PolyRight` at `uniformGridPoint dx i`. -/
@[simp, grind =] theorem hjWeno5PolyRight_eval (dx : ℝ) (φ : ℤ → ℝ) (i : ℤ) :
    (hjWeno5PolyRight dx φ i).eval (uniformGridPoint dx i) =
      -(1 / 20) * fwdDiff dx φ (i - 2) + (9 / 20) * fwdDiff dx φ (i - 1) +
        (47 / 60) * fwdDiff dx φ i - (13 / 60) * fwdDiff dx φ (i + 1) +
        (1 / 30) * fwdDiff dx φ (i + 2) := by simp [hjWeno5PolyRight]

private lemma cellAvg_sub3 {dx : ℝ} (hdx : dx ≠ 0) {φ : ℤ → ℝ} {i j r₀ r₁ r₂ : ℤ} {a₀ a₁ a₂ : ℝ}
    (hj : j = i + r₀ ∨ j = i + r₁ ∨ j = i + r₂)
    (h0 : a₀ + a₁ / 2 * (((r₀ : ℝ) + 1) ^ 2 - (r₀ : ℝ) ^ 2) +
        a₂ / 3 * (((r₀ : ℝ) + 1) ^ 3 - (r₀ : ℝ) ^ 3) = fwdDiff dx φ (i + r₀))
    (h1 : a₀ + a₁ / 2 * (((r₁ : ℝ) + 1) ^ 2 - (r₁ : ℝ) ^ 2) +
        a₂ / 3 * (((r₁ : ℝ) + 1) ^ 3 - (r₁ : ℝ) ^ 3) = fwdDiff dx φ (i + r₁))
    (h2 : a₀ + a₁ / 2 * (((r₂ : ℝ) + 1) ^ 2 - (r₂ : ℝ) ^ 2) +
        a₂ / 3 * (((r₂ : ℝ) + 1) ^ 3 - (r₂ : ℝ) ^ 3) = fwdDiff dx φ (i + r₂)) :
    (1 / dx) * ∫ ξ in uniformGridPoint dx j..uniformGridPoint dx (j + 1),
      (C a₀ + C a₁ * scaledX dx i + C a₂ * scaledX dx i ^ 2).eval ξ = fwdDiff dx φ j := by
  rcases hj with rfl | rfl | rfl <;> rw [cellAvg_quadraticScaled hdx] <;> assumption

/-- Left-biased quadratic substencil polynomial `p_{k,1}^-` (`k : Fin 3`) on $\{i-3+k,\dots\}$. -/
noncomputable def hjWeno5SubPolyLeft (k : Fin 3) (dx : ℝ) (φ : ℤ → ℝ) (i : ℤ) : ℝ[X] :=
  let s := C (1 / dx) * (X - C (uniformGridPoint dx i)); let d := fwdDiff dx φ
  match k with
  | 0 => C (1 / 3 * d (i - 3) - 7 / 6 * d (i - 2) + 11 / 6 * d (i - 1)) +
      C (d (i - 3) - 3 * d (i - 2) + 2 * d (i - 1)) * s +
      C (1 / 2 * d (i - 3) - d (i - 2) + 1 / 2 * d (i - 1)) * s ^ 2
  | 1 => C (-(1 / 6) * d (i - 2) + 5 / 6 * d (i - 1) + 1 / 3 * d i) +
      C (-d (i - 1) + d i) * s + C (1 / 2 * d (i - 2) - d (i - 1) + 1 / 2 * d i) * s ^ 2
  | 2 => C (1 / 3 * d (i - 1) + 5 / 6 * d i - 1 / 6 * d (i + 1)) +
      C (-d (i - 1) + d i) * s + C (1 / 2 * d (i - 1) - d i + 1 / 2 * d (i + 1)) * s ^ 2

lemma hjWeno5SubPolyLeft_def (k : Fin 3) (dx : ℝ) (φ : ℤ → ℝ) (i : ℤ) :
    hjWeno5SubPolyLeft k dx φ i =
      let s := C (1 / dx) * (X - C (uniformGridPoint dx i)); let d := fwdDiff dx φ
      match k with
      | 0 => C (1 / 3 * d (i - 3) - 7 / 6 * d (i - 2) + 11 / 6 * d (i - 1)) +
          C (d (i - 3) - 3 * d (i - 2) + 2 * d (i - 1)) * s +
          C (1 / 2 * d (i - 3) - d (i - 2) + 1 / 2 * d (i - 1)) * s ^ 2
      | 1 => C (-(1 / 6) * d (i - 2) + 5 / 6 * d (i - 1) + 1 / 3 * d i) +
          C (-d (i - 1) + d i) * s + C (1 / 2 * d (i - 2) - d (i - 1) + 1 / 2 * d i) * s ^ 2
      | 2 => C (1 / 3 * d (i - 1) + 5 / 6 * d i - 1 / 6 * d (i + 1)) +
          C (-d (i - 1) + d i) * s + C (1 / 2 * d (i - 1) - d i + 1 / 2 * d (i + 1)) * s ^ 2 := rfl

/-- Each left-biased substencil polynomial `hjWeno5SubPolyLeft k dx φ i` has degree at most `2`. -/
theorem hjWeno5SubPolyLeft_natDegree_le (k : Fin 3) (dx : ℝ) (φ : ℤ → ℝ) (i : ℤ) :
    (hjWeno5SubPolyLeft k dx φ i).natDegree ≤ 2 := by
  fin_cases k <;>
    · dsimp only [hjWeno5SubPolyLeft]; rw [fold_scaledX]
      exact natDegree_quadratic_le (natDegree_scaled_le dx i) _ _ _

/-- Exact cell-average reproduction of `hjWeno5SubPolyLeft k` on its three substencil cells. -/
theorem hjWeno5SubPolyLeft_cellAvg {dx : ℝ} (hdx : dx ≠ 0) (k : Fin 3) (φ : ℤ → ℝ) (i j : ℤ)
    (hj : i - 3 + (k : ℤ) ≤ j ∧ j ≤ i - 1 + (k : ℤ)) :
    (1 / dx) * ∫ ξ in uniformGridPoint dx j..uniformGridPoint dx (j + 1),
        (hjWeno5SubPolyLeft k dx φ i).eval ξ = fwdDiff dx φ j := by
  fin_cases k <;> (dsimp only [hjWeno5SubPolyLeft]; simp_rw [fold_scaledX])
  · refine cellAvg_sub3 hdx (r₀ := -3) (r₁ := -2) (r₂ := -1)
      (by change i - 3 + (0 : ℤ) ≤ j ∧ j ≤ i - 1 + (0 : ℤ) at hj; omega)
      (by rw [int_add_neg_three]; push_cast; ring) (by rw [int_add_neg_two]; push_cast; ring)
      (by rw [int_add_neg_one]; push_cast; ring)
  · refine cellAvg_sub3 hdx (r₀ := -2) (r₁ := -1) (r₂ := 0)
      (by change i - 3 + (1 : ℤ) ≤ j ∧ j ≤ i - 1 + (1 : ℤ) at hj; omega)
      (by rw [int_add_neg_two]; push_cast; ring) (by rw [int_add_neg_one]; push_cast; ring)
      (by rw [add_zero]; push_cast; ring)
  · refine cellAvg_sub3 hdx (r₀ := -1) (r₁ := 0) (r₂ := 1)
      (by change i - 3 + (2 : ℤ) ≤ j ∧ j ≤ i - 1 + (2 : ℤ) at hj; omega)
      (by rw [int_add_neg_one]; push_cast; ring) (by rw [add_zero]; push_cast; ring)
      (by push_cast; ring)

/-- Uniqueness of `hjWeno5SubPolyLeft k` from its three substencil cell averages when `dx ≠ 0`. -/
theorem hjWeno5SubPolyLeft_unique {dx : ℝ} (hdx : dx ≠ 0) (k : Fin 3) (φ : ℤ → ℝ) (i : ℤ)
    {p : ℝ[X]} (hp : p.natDegree ≤ 2)
    (havg : ∀ j : ℤ, i - 3 + (k : ℤ) ≤ j ∧ j ≤ i - 1 + (k : ℤ) →
      (1 / dx) * ∫ ξ in uniformGridPoint dx j..uniformGridPoint dx (j + 1), p.eval ξ =
        fwdDiff dx φ j) : p = hjWeno5SubPolyLeft k dx φ i :=
  eq_of_natDegree_le_of_cellAvg_eq hdx hp (hjWeno5SubPolyLeft_natDegree_le k dx φ i)
    (i - 3 + (k : ℤ)) fun r ↦ by
      have hr : i - 3 + (k : ℤ) ≤ i - 3 + (k : ℤ) + (r : ℤ) ∧
          i - 3 + (k : ℤ) + (r : ℤ) ≤ i - 1 + (k : ℤ) := ⟨by omega, by omega⟩
      rw [havg _ hr, hjWeno5SubPolyLeft_cellAvg hdx k φ i _ hr]

/-- Closed-form evaluation of `hjWeno5SubPolyLeft 0` at `uniformGridPoint dx i`. -/
@[simp, grind =] theorem hjWeno5SubPolyLeft_eval_zero (dx : ℝ) (φ : ℤ → ℝ) (i : ℤ) :
    (hjWeno5SubPolyLeft 0 dx φ i).eval (uniformGridPoint dx i) =
      (1 / 3) * fwdDiff dx φ (i - 3) - (7 / 6) * fwdDiff dx φ (i - 2) +
        (11 / 6) * fwdDiff dx φ (i - 1) := by simp [hjWeno5SubPolyLeft]

/-- Closed-form evaluation of `hjWeno5SubPolyLeft 1` at `uniformGridPoint dx i`. -/
@[simp, grind =] theorem hjWeno5SubPolyLeft_eval_one (dx : ℝ) (φ : ℤ → ℝ) (i : ℤ) :
    (hjWeno5SubPolyLeft 1 dx φ i).eval (uniformGridPoint dx i) =
      -(1 / 6) * fwdDiff dx φ (i - 2) + (5 / 6) * fwdDiff dx φ (i - 1) +
        (1 / 3) * fwdDiff dx φ i := by simp [hjWeno5SubPolyLeft]

/-- Closed-form evaluation of `hjWeno5SubPolyLeft 2` at `uniformGridPoint dx i`. -/
@[simp, grind =] theorem hjWeno5SubPolyLeft_eval_two (dx : ℝ) (φ : ℤ → ℝ) (i : ℤ) :
    (hjWeno5SubPolyLeft 2 dx φ i).eval (uniformGridPoint dx i) =
      (1 / 3) * fwdDiff dx φ (i - 1) + (5 / 6) * fwdDiff dx φ i -
        (1 / 6) * fwdDiff dx φ (i + 1) := by simp [hjWeno5SubPolyLeft]

/-- Right-biased quadratic substencil polynomial `p_{k,1}^+` (`k : Fin 3`) on $\{i-2+k,\dots\}$. -/
noncomputable def hjWeno5SubPolyRight (k : Fin 3) (dx : ℝ) (φ : ℤ → ℝ) (i : ℤ) : ℝ[X] :=
  let s := C (1 / dx) * (X - C (uniformGridPoint dx i)); let d := fwdDiff dx φ
  match k with
  | 0 => hjWeno5SubPolyLeft 1 dx φ i
  | 1 => hjWeno5SubPolyLeft 2 dx φ i
  | 2 => C (11 / 6 * d i - 7 / 6 * d (i + 1) + 1 / 3 * d (i + 2)) +
      C (-2 * d i + 3 * d (i + 1) - d (i + 2)) * s +
      C (1 / 2 * d i - d (i + 1) + 1 / 2 * d (i + 2)) * s ^ 2

lemma hjWeno5SubPolyRight_def (k : Fin 3) (dx : ℝ) (φ : ℤ → ℝ) (i : ℤ) :
    hjWeno5SubPolyRight k dx φ i =
      let s := C (1 / dx) * (X - C (uniformGridPoint dx i)); let d := fwdDiff dx φ
      match k with
      | 0 => hjWeno5SubPolyLeft 1 dx φ i
      | 1 => hjWeno5SubPolyLeft 2 dx φ i
      | 2 => C (11 / 6 * d i - 7 / 6 * d (i + 1) + 1 / 3 * d (i + 2)) +
          C (-2 * d i + 3 * d (i + 1) - d (i + 2)) * s +
          C (1 / 2 * d i - d (i + 1) + 1 / 2 * d (i + 2)) * s ^ 2 := rfl

/-- Each right-biased substencil polynomial `hjWeno5SubPolyRight k` has degree at most `2`. -/
theorem hjWeno5SubPolyRight_natDegree_le (k : Fin 3) (dx : ℝ) (φ : ℤ → ℝ) (i : ℤ) :
    (hjWeno5SubPolyRight k dx φ i).natDegree ≤ 2 := by
  fin_cases k
  · exact hjWeno5SubPolyLeft_natDegree_le 1 dx φ i
  · exact hjWeno5SubPolyLeft_natDegree_le 2 dx φ i
  · dsimp only [hjWeno5SubPolyRight]; rw [fold_scaledX]
    exact natDegree_quadratic_le (natDegree_scaled_le dx i) _ _ _

/-- Exact cell-average reproduction of `hjWeno5SubPolyRight k` on its three substencil cells. -/
theorem hjWeno5SubPolyRight_cellAvg {dx : ℝ} (hdx : dx ≠ 0) (k : Fin 3) (φ : ℤ → ℝ) (i j : ℤ)
    (hj : i - 2 + (k : ℤ) ≤ j ∧ j ≤ i + (k : ℤ)) :
    (1 / dx) * ∫ ξ in uniformGridPoint dx j..uniformGridPoint dx (j + 1),
        (hjWeno5SubPolyRight k dx φ i).eval ξ = fwdDiff dx φ j := by
  fin_cases k
  · exact hjWeno5SubPolyLeft_cellAvg hdx 1 φ i j
      (by change i - 2 + (0 : ℤ) ≤ j ∧ j ≤ i + (0 : ℤ) at hj; change i - 3 + (1 : ℤ) ≤ j ∧ _; omega)
  · exact hjWeno5SubPolyLeft_cellAvg hdx 2 φ i j
      (by change i - 2 + (1 : ℤ) ≤ j ∧ j ≤ i + (1 : ℤ) at hj; change i - 3 + (2 : ℤ) ≤ j ∧ _; omega)
  · dsimp only [hjWeno5SubPolyRight]; simp_rw [fold_scaledX]
    refine cellAvg_sub3 hdx (r₀ := 0) (r₁ := 1) (r₂ := 2)
      (by change i - 2 + (2 : ℤ) ≤ j ∧ j ≤ i + (2 : ℤ) at hj; omega)
      (by rw [add_zero]; push_cast; ring) (by push_cast; ring) (by push_cast; ring)

/-- Uniqueness of `hjWeno5SubPolyRight k` from its three substencil cell averages when `dx ≠ 0`. -/
theorem hjWeno5SubPolyRight_unique {dx : ℝ} (hdx : dx ≠ 0) (k : Fin 3) (φ : ℤ → ℝ) (i : ℤ)
    {p : ℝ[X]} (hp : p.natDegree ≤ 2)
    (havg : ∀ j : ℤ, i - 2 + (k : ℤ) ≤ j ∧ j ≤ i + (k : ℤ) →
      (1 / dx) * ∫ ξ in uniformGridPoint dx j..uniformGridPoint dx (j + 1), p.eval ξ =
        fwdDiff dx φ j) : p = hjWeno5SubPolyRight k dx φ i :=
  eq_of_natDegree_le_of_cellAvg_eq hdx hp (hjWeno5SubPolyRight_natDegree_le k dx φ i)
    (i - 2 + (k : ℤ)) fun r ↦ by
      have hr : i - 2 + (k : ℤ) ≤ i - 2 + (k : ℤ) + (r : ℤ) ∧
          i - 2 + (k : ℤ) + (r : ℤ) ≤ i + (k : ℤ) := ⟨by omega, by omega⟩
      rw [havg _ hr, hjWeno5SubPolyRight_cellAvg hdx k φ i _ hr]

/-- Closed-form evaluation of `hjWeno5SubPolyRight 0` at `uniformGridPoint dx i`. -/
@[simp, grind =] theorem hjWeno5SubPolyRight_eval_zero (dx : ℝ) (φ : ℤ → ℝ) (i : ℤ) :
    (hjWeno5SubPolyRight 0 dx φ i).eval (uniformGridPoint dx i) =
      -(1 / 6) * fwdDiff dx φ (i - 2) + (5 / 6) * fwdDiff dx φ (i - 1) +
        (1 / 3) * fwdDiff dx φ i := hjWeno5SubPolyLeft_eval_one dx φ i

/-- Closed-form evaluation of `hjWeno5SubPolyRight 1` at `uniformGridPoint dx i`. -/
@[simp, grind =] theorem hjWeno5SubPolyRight_eval_one (dx : ℝ) (φ : ℤ → ℝ) (i : ℤ) :
    (hjWeno5SubPolyRight 1 dx φ i).eval (uniformGridPoint dx i) =
      (1 / 3) * fwdDiff dx φ (i - 1) + (5 / 6) * fwdDiff dx φ i -
        (1 / 6) * fwdDiff dx φ (i + 1) := hjWeno5SubPolyLeft_eval_two dx φ i

/-- Closed-form evaluation of `hjWeno5SubPolyRight 2` at `uniformGridPoint dx i`. -/
@[simp, grind =] theorem hjWeno5SubPolyRight_eval_two (dx : ℝ) (φ : ℤ → ℝ) (i : ℤ) :
    (hjWeno5SubPolyRight 2 dx φ i).eval (uniformGridPoint dx i) =
      (11 / 6) * fwdDiff dx φ i - (7 / 6) * fwdDiff dx φ (i + 1) +
        (1 / 3) * fwdDiff dx φ (i + 2) := by simp [hjWeno5SubPolyRight]

/-- Canonical quadratic monomial expansion $p_k(X) = a_i^k + b_i^k X + c_i^k X^2$. -/
theorem hjWeno5SubPolyLeft_eq_quadratic (k : Fin 3) (dx : ℝ) (φ : ℤ → ℝ) (i : ℤ) :
    hjWeno5SubPolyLeft k dx φ i = C ((hjWeno5SubPolyLeft k dx φ i).coeff 0) +
      C ((hjWeno5SubPolyLeft k dx φ i).coeff 1) * X +
      C ((hjWeno5SubPolyLeft k dx φ i).coeff 2) * X ^ 2 := by
  have hdeg := hjWeno5SubPolyLeft_natDegree_le k dx φ i
  ext m; rcases m with _ | _ | _ | m
  · simp
  · simp
  · simp
  · rw [coeff_eq_zero_of_natDegree_lt (by omega)]; simp [pow_two, coeff_X]

private lemma coeff_C_quadratic (α₀ α₁ α₂ : ℝ) :
    (C α₀ + C α₁ * X + C α₂ * X ^ 2).coeff 1 = α₁ ∧
      (C α₀ + C α₁ * X + C α₂ * X ^ 2).coeff 2 = α₂ := ⟨by simp [pow_two], by simp⟩

private lemma quadraticScaled_eq_monomials (dx : ℝ) (i : ℤ) (a₀ a₁ a₂ : ℝ) :
    C a₀ + C a₁ * scaledX dx i + C a₂ * scaledX dx i ^ 2 =
      C (a₀ - a₁ * (1 / dx) * uniformGridPoint dx i +
          a₂ * (1 / dx) ^ 2 * uniformGridPoint dx i ^ 2) +
        C (a₁ * (1 / dx) - 2 * a₂ * (1 / dx) ^ 2 * uniformGridPoint dx i) * X +
        C (a₂ * (1 / dx) ^ 2) * X ^ 2 := by
  simp only [scaledX, map_add, map_sub, map_mul, map_pow, map_ofNat]; ring

private lemma coeff_one_quadraticScaled (dx : ℝ) (i : ℤ) (a₀ a₁ a₂ : ℝ) :
    (C a₀ + C a₁ * scaledX dx i + C a₂ * scaledX dx i ^ 2).coeff 1 =
      a₁ * (1 / dx) - 2 * a₂ * (1 / dx) ^ 2 * uniformGridPoint dx i := by
  rw [quadraticScaled_eq_monomials, (coeff_C_quadratic _ _ _).1]

private lemma coeff_two_quadraticScaled (dx : ℝ) (i : ℤ) (a₀ a₁ a₂ : ℝ) :
    (C a₀ + C a₁ * scaledX dx i + C a₂ * scaledX dx i ^ 2).coeff 2 = a₂ * (1 / dx) ^ 2 := by
  rw [quadraticScaled_eq_monomials, (coeff_C_quadratic _ _ _).2]

private lemma int_sub_three_succ (i : ℤ) : i - 3 + 1 = i - 2 := by omega

private lemma int_sub_two_succ (i : ℤ) : i - 2 + 1 = i - 1 := by omega

private lemma int_sub_one_succ (i : ℤ) : i - 1 + 1 = i := by omega

private lemma int_add_one_succ (i : ℤ) : i + 1 + 1 = i + 2 := by omega

private lemma eq_div_six_cube {dx a b : ℝ} (h0 : dx = 0 → a = 0)
    (hne : dx ≠ 0 → a = b / (6 * dx ^ 3)) : a = b / (6 * dx ^ 3) := by
  rcases eq_or_ne dx 0 with rfl | hdx
  · simp [h0 rfl]
  · exact hne hdx

/-- Exact linear monomial coefficient $b_i^0 = [X]\,p_{0,1}^-(X)$ of `hjWeno5SubPolyLeft 0`. -/
theorem hjWeno5SubPolyLeft_coeff_one_zero (dx : ℝ) (φ : ℤ → ℝ) (i : ℤ) :
    (hjWeno5SubPolyLeft 0 dx φ i).coeff 1 =
      (-6 * dx * φ (i - 3) + 24 * dx * φ (i - 2) - 30 * dx * φ (i - 1) + 12 * dx * φ i +
        6 * uniformGridPoint dx i * φ (i - 3) - 18 * uniformGridPoint dx i * φ (i - 2) +
        18 * uniformGridPoint dx i * φ (i - 1) - 6 * uniformGridPoint dx i * φ i) /
        (6 * dx ^ 3) := by
  dsimp only [hjWeno5SubPolyLeft]; rw [fold_scaledX, coeff_one_quadraticScaled]
  refine eq_div_six_cube (fun h ↦ by simp [h]) fun hdx ↦ ?_
  simp only [fwdDiff_def, int_sub_three_succ, int_sub_two_succ, int_sub_one_succ]
  field_simp [hdx]; ring

/-- Exact linear monomial coefficient $b_i^1 = [X]\,p_{1,1}^-(X)$ of `hjWeno5SubPolyLeft 1`. -/
theorem hjWeno5SubPolyLeft_coeff_one_one (dx : ℝ) (φ : ℤ → ℝ) (i : ℤ) :
    (hjWeno5SubPolyLeft 1 dx φ i).coeff 1 =
      (6 * dx * φ (i - 1) - 12 * dx * φ i + 6 * dx * φ (i + 1) +
        6 * uniformGridPoint dx i * φ (i - 2) - 18 * uniformGridPoint dx i * φ (i - 1) +
        18 * uniformGridPoint dx i * φ i - 6 * uniformGridPoint dx i * φ (i + 1)) /
        (6 * dx ^ 3) := by
  dsimp only [hjWeno5SubPolyLeft]; rw [fold_scaledX, coeff_one_quadraticScaled]
  refine eq_div_six_cube (fun h ↦ by simp [h]) fun hdx ↦ ?_
  simp only [fwdDiff_def, int_sub_two_succ, int_sub_one_succ]; field_simp [hdx]; ring

/-- Exact linear monomial coefficient $b_i^2 = [X]\,p_{2,1}^-(X)$ of `hjWeno5SubPolyLeft 2`. -/
theorem hjWeno5SubPolyLeft_coeff_one_two (dx : ℝ) (φ : ℤ → ℝ) (i : ℤ) :
    (hjWeno5SubPolyLeft 2 dx φ i).coeff 1 =
      (6 * dx * φ (i - 1) - 12 * dx * φ i + 6 * dx * φ (i + 1) +
        6 * uniformGridPoint dx i * φ (i - 1) - 18 * uniformGridPoint dx i * φ i +
        18 * uniformGridPoint dx i * φ (i + 1) - 6 * uniformGridPoint dx i * φ (i + 2)) /
        (6 * dx ^ 3) := by
  dsimp only [hjWeno5SubPolyLeft]; rw [fold_scaledX, coeff_one_quadraticScaled]
  refine eq_div_six_cube (fun h ↦ by simp [h]) fun hdx ↦ ?_
  simp only [fwdDiff_def, int_sub_one_succ, int_add_one_succ]; field_simp [hdx]; ring

/-- Exact quadratic monomial coefficient $c_i^0 = [X^2]\,p_{0,1}^-(X)$ of `hjWeno5SubPolyLeft 0`. -/
theorem hjWeno5SubPolyLeft_coeff_two_zero (dx : ℝ) (φ : ℤ → ℝ) (i : ℤ) :
    (hjWeno5SubPolyLeft 0 dx φ i).coeff 2 =
      (-3 * φ (i - 3) + 9 * φ (i - 2) - 9 * φ (i - 1) + 3 * φ i) / (6 * dx ^ 3) := by
  dsimp only [hjWeno5SubPolyLeft]; rw [fold_scaledX, coeff_two_quadraticScaled]
  refine eq_div_six_cube (fun h ↦ by simp [h]) fun hdx ↦ ?_
  simp only [fwdDiff_def, int_sub_three_succ, int_sub_two_succ, int_sub_one_succ]
  field_simp [hdx]; ring

/-- Exact quadratic monomial coefficient $c_i^1 = [X^2]\,p_{1,1}^-(X)$ of `hjWeno5SubPolyLeft 1`. -/
theorem hjWeno5SubPolyLeft_coeff_two_one (dx : ℝ) (φ : ℤ → ℝ) (i : ℤ) :
    (hjWeno5SubPolyLeft 1 dx φ i).coeff 2 =
      (-3 * φ (i - 2) + 9 * φ (i - 1) - 9 * φ i + 3 * φ (i + 1)) / (6 * dx ^ 3) := by
  dsimp only [hjWeno5SubPolyLeft]; rw [fold_scaledX, coeff_two_quadraticScaled]
  refine eq_div_six_cube (fun h ↦ by simp [h]) fun hdx ↦ ?_
  simp only [fwdDiff_def, int_sub_two_succ, int_sub_one_succ]; field_simp [hdx]; ring

/-- Exact quadratic monomial coefficient $c_i^2 = [X^2]\,p_{2,1}^-(X)$ of `hjWeno5SubPolyLeft 2`. -/
theorem hjWeno5SubPolyLeft_coeff_two_two (dx : ℝ) (φ : ℤ → ℝ) (i : ℤ) :
    (hjWeno5SubPolyLeft 2 dx φ i).coeff 2 =
      (-3 * φ (i - 1) + 9 * φ i - 9 * φ (i + 1) + 3 * φ (i + 2)) / (6 * dx ^ 3) := by
  dsimp only [hjWeno5SubPolyLeft]; rw [fold_scaledX, coeff_two_quadraticScaled]
  refine eq_div_six_cube (fun h ↦ by simp [h]) fun hdx ↦ ?_
  simp only [fwdDiff_def, int_sub_one_succ, int_add_one_succ]; field_simp [hdx]; ring

private lemma deriv_eval_quadraticScaled {dx : ℝ} (hdx : dx ≠ 0) (i : ℤ) (t a₀ a₁ a₂ : ℝ) :
    (C a₀ + C a₁ * scaledX dx i + C a₂ * scaledX dx i ^ 2).derivative.eval
        (uniformGridPoint dx i + t * dx) = (a₁ + 2 * a₂ * t) / dx := by
  rw [quadraticScaled_eq_monomials]
  simp only [derivative_add, derivative_C_mul_X, derivative_C_mul_X_pow, derivative_C, zero_add]
  norm_num; field_simp [hdx]; ring

/-- Grid-origin invariance of the derivative of `hjWeno5SubPolyLeft`: for `dx ≠ 0`,
$p_{k,1}^{-\prime}(x_i + s\,\Delta x)$ depends solely on `(s, dx)` and `m ↦ φ (i + m)`. -/
theorem hjWeno5SubPolyLeft_deriv_shift {dx : ℝ} (hdx : dx ≠ 0) (k : Fin 3) (φ : ℤ → ℝ)
    (i : ℤ) (s : ℝ) :
    (hjWeno5SubPolyLeft k dx φ i).derivative.eval (uniformGridPoint dx i + s * dx) =
      (hjWeno5SubPolyLeft k dx (fun m ↦ φ (i + m)) 0).derivative.eval (s * dx) := by
  have hshift : ∀ m : ℤ, fwdDiff dx (fun r ↦ φ (i + r)) m = fwdDiff dx φ (i + m) := fun m ↦ by
    simp only [fwdDiff_def, add_assoc]
  conv_rhs => rw [← zero_add (s * dx), ← uniformGridPoint_zero dx]
  fin_cases k <;>
    · dsimp only [hjWeno5SubPolyLeft]
      rw [fold_scaledX, fold_scaledX, deriv_eval_quadraticScaled hdx,
        deriv_eval_quadraticScaled hdx]
      simp only [zero_sub, zero_add, hshift, add_zero, ← sub_eq_add_neg]

/-- Explicit shifted-derivative formula for `hjWeno5SubPolyLeft 0` at $x_i + s\,\Delta x$. -/
theorem hjWeno5SubPolyLeft_deriv_shift_zero {dx : ℝ} (hdx : dx ≠ 0) (φ : ℤ → ℝ) (i : ℤ) (s : ℝ) :
    (hjWeno5SubPolyLeft 0 dx φ i).derivative.eval (uniformGridPoint dx i + s * dx) =
      ((-φ (i - 3) + 4 * φ (i - 2) - 5 * φ (i - 1) + 2 * φ i) +
        s * (-φ (i - 3) + 3 * φ (i - 2) - 3 * φ (i - 1) + φ i)) / dx ^ 2 := by
  dsimp only [hjWeno5SubPolyLeft]; rw [fold_scaledX, deriv_eval_quadraticScaled hdx]
  simp only [fwdDiff_def, int_sub_three_succ, int_sub_two_succ, int_sub_one_succ]
  field_simp [hdx]; ring

/-- Explicit shifted-derivative formula for `hjWeno5SubPolyLeft 1` at $x_i + s\,\Delta x$. -/
theorem hjWeno5SubPolyLeft_deriv_shift_one {dx : ℝ} (hdx : dx ≠ 0) (φ : ℤ → ℝ) (i : ℤ) (s : ℝ) :
    (hjWeno5SubPolyLeft 1 dx φ i).derivative.eval (uniformGridPoint dx i + s * dx) =
      ((φ (i - 1) - 2 * φ i + φ (i + 1)) +
        s * (-φ (i - 2) + 3 * φ (i - 1) - 3 * φ i + φ (i + 1))) / dx ^ 2 := by
  dsimp only [hjWeno5SubPolyLeft]; rw [fold_scaledX, deriv_eval_quadraticScaled hdx]
  simp only [fwdDiff_def, int_sub_two_succ, int_sub_one_succ]; field_simp [hdx]; ring

/-- Explicit shifted-derivative formula for `hjWeno5SubPolyLeft 2` at $x_i + s\,\Delta x$. -/
theorem hjWeno5SubPolyLeft_deriv_shift_two {dx : ℝ} (hdx : dx ≠ 0) (φ : ℤ → ℝ) (i : ℤ) (s : ℝ) :
    (hjWeno5SubPolyLeft 2 dx φ i).derivative.eval (uniformGridPoint dx i + s * dx) =
      ((φ (i - 1) - 2 * φ i + φ (i + 1)) +
        s * (-φ (i - 1) + 3 * φ i - 3 * φ (i + 1) + φ (i + 2))) / dx ^ 2 := by
  dsimp only [hjWeno5SubPolyLeft]; rw [fold_scaledX, deriv_eval_quadraticScaled hdx]
  simp only [fwdDiff_def, int_sub_one_succ, int_add_one_succ]; field_simp [hdx]; ring

private lemma fwdDiff_mirror (dx : ℝ) (φ : ℤ → ℝ) (i j : ℤ) :
    fwdDiff dx (fun m ↦ -φ (2 * i - m)) j = fwdDiff dx φ (2 * i - j - 1) := by
  simp only [fwdDiff_def]
  rw [show 2 * i - (j + 1) = 2 * i - j - 1 by omega, show 2 * i - j - 1 + 1 = 2 * i - j by omega]
  ring

private lemma mirror_sub (i k : ℤ) : 2 * i - (i - k) - 1 = i + k - 1 := by omega

private lemma mirror_add (i k : ℤ) : 2 * i - (i + k) - 1 = i - k - 1 := by omega

/-- Mirror symmetry between `hjWeno5PolyRight` and `hjWeno5PolyLeft`. -/
theorem hjWeno5PolyRight_eval_mirror (dx : ℝ) (φ : ℤ → ℝ) (i : ℤ) :
    (hjWeno5PolyRight dx φ i).eval (uniformGridPoint dx i) =
      (hjWeno5PolyLeft dx (fun j ↦ -φ (2 * i - j)) i).eval (uniformGridPoint dx i) := by
  rw [hjWeno5PolyRight_eval, hjWeno5PolyLeft_eval]; simp only [fwdDiff_mirror, mirror_sub,
    mirror_add, show 2 * i - i - 1 = i - 1 by omega]; ring_nf

/-- Mirror symmetry between `hjWeno5SubPolyRight k` and `hjWeno5SubPolyLeft k.rev`. -/
theorem hjWeno5SubPolyRight_eval_mirror (k : Fin 3) (dx : ℝ) (φ : ℤ → ℝ) (i : ℤ) :
    (hjWeno5SubPolyRight k dx φ i).eval (uniformGridPoint dx i) =
      (hjWeno5SubPolyLeft k.rev dx (fun j ↦ -φ (2 * i - j)) i).eval (uniformGridPoint dx i) := by
  fin_cases k
  · change (hjWeno5SubPolyRight 0 dx φ i).eval _ = (hjWeno5SubPolyLeft 2 dx _ i).eval _
    rw [hjWeno5SubPolyRight_eval_zero, hjWeno5SubPolyLeft_eval_two]
    simp only [fwdDiff_mirror, mirror_sub, mirror_add, show 2 * i - i - 1 = i - 1 by omega]; ring_nf
  · change (hjWeno5SubPolyRight 1 dx φ i).eval _ = (hjWeno5SubPolyLeft 1 dx _ i).eval _
    rw [hjWeno5SubPolyRight_eval_one, hjWeno5SubPolyLeft_eval_one]
    simp only [fwdDiff_mirror, mirror_sub, show 2 * i - i - 1 = i - 1 by omega]; ring_nf
  · change (hjWeno5SubPolyRight 2 dx φ i).eval _ = (hjWeno5SubPolyLeft 0 dx _ i).eval _
    rw [hjWeno5SubPolyRight_eval_two, hjWeno5SubPolyLeft_eval_zero]
    simp only [fwdDiff_mirror, mirror_sub]; ring_nf
end CellAverageReconstruction

/-! ### 3. Ideal Linear Weights, Polynomial Exactness, and WENO Weight Perturbation Bounds -/
section Weno5WeightsAndExactness
/-- Ideal right-biased fifth-order WENO5 linear weights $(3/10, 3/5, 1/10)$ on `Fin 3`,
defined as the index reversal `k ↦ hjWeno5LinearWeights k.rev` of `hjWeno5LinearWeights`. -/
noncomputable def hjWeno5LinearWeightsRight (k : Fin 3) : ℝ := hjWeno5LinearWeights k.rev

theorem hjWeno5LinearWeightsRight_def (k : Fin 3) :
    hjWeno5LinearWeightsRight k = hjWeno5LinearWeights k.rev := rfl

lemma hjWeno5LinearWeightsRight_apply (k : Fin 3) :
    hjWeno5LinearWeightsRight k = hjWeno5LinearWeights k.rev := rfl

@[simp, grind =] lemma hjWeno5LinearWeightsRight_zero :
    hjWeno5LinearWeightsRight 0 = 3 / 10 := rfl

@[simp, grind =] lemma hjWeno5LinearWeightsRight_one :
    hjWeno5LinearWeightsRight 1 = 3 / 5 := rfl

@[simp, grind =] lemma hjWeno5LinearWeightsRight_two :
    hjWeno5LinearWeightsRight 2 = 1 / 10 := rfl

/-- Partition of unity for `hjWeno5LinearWeightsRight`. -/
@[simp, grind =] theorem sum_hjWeno5LinearWeightsRight_eq_one :
    ∑ k : Fin 3, hjWeno5LinearWeightsRight k = 1 := by
  rw [Fin.sum_univ_three]; norm_num

/-- Strict positivity of every component of `hjWeno5LinearWeightsRight`. -/
theorem hjWeno5LinearWeightsRight_pos (k : Fin 3) : 0 < hjWeno5LinearWeightsRight k :=
  hjWeno5LinearWeights_pos k.rev

/-- Linear-weight combination of left substencils reproduces `(hjWeno5PolyLeft dx φ i).eval`. -/
theorem sum_hjWeno5LinearWeights_mul_subPolyLeft_eval (dx : ℝ) (φ : ℤ → ℝ) (i : ℤ) :
    ∑ k : Fin 3, hjWeno5LinearWeights k *
        (hjWeno5SubPolyLeft k dx φ i).eval (uniformGridPoint dx i) =
      (hjWeno5PolyLeft dx φ i).eval (uniformGridPoint dx i) := by
  rw [Fin.sum_univ_three, hjWeno5LinearWeights_zero, hjWeno5LinearWeights_one,
    hjWeno5LinearWeights_two,
    hjWeno5SubPolyLeft_eval_zero, hjWeno5SubPolyLeft_eval_one, hjWeno5SubPolyLeft_eval_two,
    hjWeno5PolyLeft_eval]; ring

/-- Linear-weight combination of right substencils reproduces `(hjWeno5PolyRight dx φ i).eval`. -/
theorem sum_hjWeno5LinearWeightsRight_mul_subPolyRight_eval (dx : ℝ) (φ : ℤ → ℝ) (i : ℤ) :
    ∑ k : Fin 3, hjWeno5LinearWeightsRight k *
        (hjWeno5SubPolyRight k dx φ i).eval (uniformGridPoint dx i) =
      (hjWeno5PolyRight dx φ i).eval (uniformGridPoint dx i) := by
  rw [Fin.sum_univ_three, hjWeno5LinearWeightsRight_zero, hjWeno5LinearWeightsRight_one,
    hjWeno5LinearWeightsRight_two, hjWeno5SubPolyRight_eval_zero, hjWeno5SubPolyRight_eval_one,
    hjWeno5SubPolyRight_eval_two, hjWeno5PolyRight_eval]; ring

/-- Exact third-order derivative reproduction for `hjWeno5SubPolyLeft` on cubics (`dx ≠ 0`). -/
theorem hjWeno5SubPolyLeft_eval_poly_exact {dx : ℝ} (hdx : dx ≠ 0) (k : Fin 3) {f : ℝ[X]}
    (hf : f.natDegree ≤ 3) (i : ℤ) :
    (hjWeno5SubPolyLeft k dx (fun j ↦ f.eval (uniformGridPoint dx j)) i).eval
        (uniformGridPoint dx i) = f.derivative.eval (uniformGridPoint dx i) :=
  congrArg (Polynomial.eval (uniformGridPoint dx i))
    (hjWeno5SubPolyLeft_unique hdx k _ i ((Polynomial.natDegree_derivative_le f).trans (by omega))
      fun j _ ↦ cellAvg_derivative_eq_fwdDiff dx f j).symm

/-- Exact fifth-order derivative reproduction for `hjWeno5PolyLeft` on quintics (`dx ≠ 0`). -/
theorem hjWeno5PolyLeft_eval_poly_exact {dx : ℝ} (hdx : dx ≠ 0) {f : ℝ[X]}
    (hf : f.natDegree ≤ 5) (i : ℤ) :
    (hjWeno5PolyLeft dx (fun j ↦ f.eval (uniformGridPoint dx j)) i).eval
        (uniformGridPoint dx i) = f.derivative.eval (uniformGridPoint dx i) :=
  congrArg (Polynomial.eval (uniformGridPoint dx i))
    (hjWeno5PolyLeft_unique hdx _ i ((Polynomial.natDegree_derivative_le f).trans (by omega))
      fun j _ ↦ cellAvg_derivative_eq_fwdDiff dx f j).symm

/-- Exact third-order derivative reproduction for `hjWeno5SubPolyRight` on cubics (`dx ≠ 0`). -/
theorem hjWeno5SubPolyRight_eval_poly_exact {dx : ℝ} (hdx : dx ≠ 0) (k : Fin 3) {f : ℝ[X]}
    (hf : f.natDegree ≤ 3) (i : ℤ) :
    (hjWeno5SubPolyRight k dx (fun j ↦ f.eval (uniformGridPoint dx j)) i).eval
        (uniformGridPoint dx i) = f.derivative.eval (uniformGridPoint dx i) :=
  congrArg (Polynomial.eval (uniformGridPoint dx i))
    (hjWeno5SubPolyRight_unique hdx k _ i ((Polynomial.natDegree_derivative_le f).trans (by omega))
      fun j _ ↦ cellAvg_derivative_eq_fwdDiff dx f j).symm

/-- Exact fifth-order derivative reproduction for `hjWeno5PolyRight` on quintics (`dx ≠ 0`). -/
theorem hjWeno5PolyRight_eval_poly_exact {dx : ℝ} (hdx : dx ≠ 0) {f : ℝ[X]}
    (hf : f.natDegree ≤ 5) (i : ℤ) :
    (hjWeno5PolyRight dx (fun j ↦ f.eval (uniformGridPoint dx j)) i).eval
        (uniformGridPoint dx i) = f.derivative.eval (uniformGridPoint dx i) :=
  congrArg (Polynomial.eval (uniformGridPoint dx i))
    (hjWeno5PolyRight_unique hdx _ i ((Polynomial.natDegree_derivative_le f).trans (by omega))
      fun j _ ↦ cellAvg_derivative_eq_fwdDiff dx f j).symm

/-- Strict positivity of the normalizing sum `∑ k, wenoRawWeight ε (d k) (β k)` whenever `0 < r`,
`∀ k, 0 < d k`, and `∀ k, 0 < ε + β k` (allowing `ε = 0` when `0 < β k`). -/
theorem sum_wenoRawWeight_pos_of_add_pos {r : ℕ} (hr : 0 < r) {ε : ℝ} {d β : Fin r → ℝ}
    (hd : ∀ k, 0 < d k) (hβ : ∀ k, 0 < ε + β k) :
    0 < ∑ k : Fin r, wenoRawWeight ε (d k) (β k) :=
  Finset.sum_pos (fun k _ ↦ div_pos (hd k) (sq_pos_of_pos (hβ k))) ⟨⟨0, hr⟩, Finset.mem_univ _⟩

/-- Strict positivity of `wenoWeights ε d β k` whenever `∀ l, 0 < d l` and `∀ l, 0 < ε + β l`. -/
theorem wenoWeights_pos_of_add_pos {r : ℕ} {ε : ℝ} {d β : Fin r → ℝ}
    (hd : ∀ l, 0 < d l) (hβ : ∀ l, 0 < ε + β l) (k : Fin r) :
    0 < wenoWeights ε d β k :=
  div_pos (div_pos (hd k) (sq_pos_of_pos (hβ k)))
    (Finset.sum_pos (fun l _ ↦ div_pos (hd l) (sq_pos_of_pos (hβ l))) ⟨k, Finset.mem_univ k⟩)

/-- Partition of unity `∑ k, wenoWeights ε d β k = 1` whenever `0 < r`, `∀ l, 0 < d l`, and
`∀ l, 0 < ε + β l`. -/
theorem sum_wenoWeights_eq_one_of_add_pos {r : ℕ} (hr : 0 < r) {ε : ℝ} {d β : Fin r → ℝ}
    (hd : ∀ l, 0 < d l) (hβ : ∀ l, 0 < ε + β l) :
    ∑ k : Fin r, wenoWeights ε d β k = 1 := by
  simp only [wenoWeights_apply, ← Finset.sum_div]
  exact div_self (sum_wenoRawWeight_pos_of_add_pos hr hd hβ).ne'

/-- Strict upper bound `wenoWeights ε d β k < 1` whenever `1 < r`, `∀ l, 0 < d l`, and
`∀ l, 0 < ε + β l`. -/
theorem wenoWeights_lt_one_of_add_pos {r : ℕ} (hr : 1 < r) {ε : ℝ} {d β : Fin r → ℝ}
    (hd : ∀ l, 0 < d l) (hβ : ∀ l, 0 < ε + β l) (k : Fin r) :
    wenoWeights ε d β k < 1 := by
  have hsum := sum_wenoWeights_eq_one_of_add_pos (by omega : 0 < r) hd hβ
  let l : Fin r := if hk : k.val = 0 then ⟨1, hr⟩ else ⟨0, by omega⟩
  have hlk : l ≠ k := by
    dsimp [l]; split_ifs with hk
    · simp [Fin.ext_iff, hk]
    · exact fun h ↦ hk (congrArg Fin.val h).symm
  have hsplit := Finset.add_sum_erase Finset.univ (fun m : Fin r ↦ wenoWeights ε d β m)
    (Finset.mem_univ k)
  have hl_pos : 0 < ∑ m ∈ Finset.univ.erase k, wenoWeights ε d β m :=
    Finset.sum_pos (fun m _ ↦ wenoWeights_pos_of_add_pos hd hβ m)
      ⟨l, Finset.mem_erase.mpr ⟨hlk, Finset.mem_univ l⟩⟩
  linarith

/-- Quantitative linear-weight convergence bound for `r`-stencil WENO nonlinear weights: if
`∀ l, 0 < d l`, `∑ l, d l = 1`, `0 < B₀`, `0 ≤ δ ≤ 1 / 2`, and `∀ l, |ε + β l - B₀| ≤ δ * B₀`,
then `|wenoWeights ε d β k - d k| ≤ 16 * d k * δ` uniformly for all `ε` (both `ε = 0` and
`ε > 0`). -/
theorem abs_wenoWeights_sub_linear_le {r : ℕ} {ε B₀ δ : ℝ} {d β : Fin r → ℝ}
    (hd : ∀ l, 0 < d l) (hd_sum : ∑ l : Fin r, d l = 1) (hB₀ : 0 < B₀)
    (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 2) (hβ : ∀ l, |ε + β l - B₀| ≤ δ * B₀) (k : Fin r) :
    |wenoWeights ε d β k - d k| ≤ 16 * d k * δ := by
  have h1mδ : 0 < 1 - δ := by linarith
  have h1pδ : 0 < 1 + δ := by linarith
  let a := 1 / ((1 + δ) * B₀) ^ 2; let b := 1 / ((1 - δ) * B₀) ^ 2
  have ha_pos : 0 < a := by positivity
  have hq : ∀ l : Fin r, a ≤ 1 / (ε + β l) ^ 2 ∧ 1 / (ε + β l) ^ 2 ≤ b := fun l ↦ by
    obtain ⟨hl1, hl2⟩ := abs_sub_le_iff.mp (hβ l)
    have hp0 : 0 < (1 - δ) * B₀ := mul_pos h1mδ hB₀
    have hpl : 0 < ε + β l := hp0.trans_le (by linarith)
    exact ⟨one_div_le_one_div_of_le (sq_pos_of_pos hpl) (pow_le_pow_left₀ hpl.le (by linarith) 2),
      one_div_le_one_div_of_le (sq_pos_of_pos hp0) (pow_le_pow_left₀ hp0.le (by linarith) 2)⟩
  let S := ∑ l : Fin r, wenoRawWeight ε (d l) (β l)
  have hα : ∀ l, wenoRawWeight ε (d l) (β l) = d l * (1 / (ε + β l) ^ 2) := fun l ↦ by
    rw [wenoRawWeight_def, mul_one_div]
  have hS_lo : a ≤ S := by
    rw [show a = ∑ l : Fin r, d l * a by rw [← Finset.sum_mul, hd_sum, one_mul]]
    exact Finset.sum_le_sum fun l _ ↦ by rw [hα]; exact mul_le_mul_of_nonneg_left (hq l).1 (hd l).le
  have hS_hi : S ≤ b := by
    rw [show b = ∑ l : Fin r, d l * b by rw [← Finset.sum_mul, hd_sum, one_mul]]
    exact Finset.sum_le_sum fun l _ ↦ by rw [hα]; exact mul_le_mul_of_nonneg_left (hq l).2 (hd l).le
  have hS_pos : 0 < S := ha_pos.trans_le hS_lo
  have hdiff : wenoWeights ε d β k - d k = d k * (1 / (ε + β k) ^ 2 - S) / S := by
    change wenoRawWeight ε (d k) (β k) / S - d k = _; rw [hα k]; field_simp [hS_pos.ne']
  have habs : |1 / (ε + β k) ^ 2 - S| ≤ b - a :=
    abs_sub_le_iff.mpr ⟨by linarith [(hq k).2], by linarith [(hq k).1]⟩
  have hdiv : d k * (b - a) / a ≤ 16 * d k * δ := by
    have hsq : (1 / 4 : ℝ) ≤ (1 - δ) ^ 2 := by nlinarith
    have heq : d k * (b - a) / a = 4 * d k * δ / (1 - δ) ^ 2 := by
      dsimp only [a, b]; field_simp [hB₀.ne', h1mδ.ne', h1pδ.ne']; ring
    rw [heq, div_le_iff₀ (by positivity)]; nlinarith [mul_nonneg (hd k).le hδ0]
  rw [hdiff, abs_div, abs_mul, abs_of_pos (hd k), abs_of_pos hS_pos]
  exact ((div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left habs (hd k).le) hS_pos.le).trans
    (div_le_div_of_nonneg_left (mul_nonneg (hd k).le ((abs_nonneg _).trans habs)) ha_pos
      hS_lo)).trans hdiv
end Weno5WeightsAndExactness

/-! ### 4. Lax–Friedrichs Numerical Hamiltonians (1D and 2D) and Sharpness Witnesses -/
section HjLaxFriedrichs
/-- 1D Lax–Friedrichs numerical Hamiltonian
$\widehat{H}(u^+, u^-) = H\bigl((u^+ + u^-)/2\bigr) - \alpha\,(u^+ - u^-)/2$. -/
noncomputable def hjLaxFriedrichsHamiltonian (H : ℝ → ℝ) (α uPos uNeg : ℝ) : ℝ :=
  H ((uPos + uNeg) / 2) - α * ((uPos - uNeg) / 2)

lemma hjLaxFriedrichsHamiltonian_def (H : ℝ → ℝ) (α uPos uNeg : ℝ) :
    hjLaxFriedrichsHamiltonian H α uPos uNeg =
      H ((uPos + uNeg) / 2) - α * ((uPos - uNeg) / 2) := rfl

/-- Consistency of `hjLaxFriedrichsHamiltonian`: $\widehat{H}(u, u) = H(u)$. -/
@[simp, grind =] theorem hjLaxFriedrichsHamiltonian_consistent (H : ℝ → ℝ) (α u : ℝ) :
    hjLaxFriedrichsHamiltonian H α u u = H u := by
  rw [hjLaxFriedrichsHamiltonian_def, show (u + u) / 2 = u by ring]; ring

/-- Antitonicity of `hjLaxFriedrichsHamiltonian` in `uPos` whenever `H` is `α`-Lipschitz. -/
theorem hjLaxFriedrichsHamiltonian_antitone_pos {H : ℝ → ℝ} {α : ℝ}
    (hLip : ∀ u v, |H u - H v| ≤ α * |u - v|) (uNeg : ℝ) :
    Antitone (fun uPos ↦ hjLaxFriedrichsHamiltonian H α uPos uNeg) := fun u₁ u₂ hu ↦ by
  dsimp only [hjLaxFriedrichsHamiltonian]
  have h1 := le_abs_self (H ((u₂ + uNeg) / 2) - H ((u₁ + uNeg) / 2))
  have h2 := hLip ((u₂ + uNeg) / 2) ((u₁ + uNeg) / 2)
  have habs : |(u₂ + uNeg) / 2 - (u₁ + uNeg) / 2| = (u₂ - u₁) / 2 := by
    rw [show (u₂ + uNeg) / 2 - (u₁ + uNeg) / 2 = (u₂ - u₁) / 2 by ring]
    exact abs_of_nonneg (by linarith)
  rw [habs] at h2; linarith

/-- Monotonicity of `hjLaxFriedrichsHamiltonian` in `uNeg` whenever `H` is `α`-Lipschitz. -/
theorem hjLaxFriedrichsHamiltonian_monotone_neg {H : ℝ → ℝ} {α : ℝ}
    (hLip : ∀ u v, |H u - H v| ≤ α * |u - v|) (uPos : ℝ) :
    Monotone (fun uNeg ↦ hjLaxFriedrichsHamiltonian H α uPos uNeg) := fun v₁ v₂ hv ↦ by
  dsimp only [hjLaxFriedrichsHamiltonian]
  have h1 := le_abs_self (H ((uPos + v₁) / 2) - H ((uPos + v₂) / 2))
  have h2 := hLip ((uPos + v₁) / 2) ((uPos + v₂) / 2)
  have habs : |(uPos + v₁) / 2 - (uPos + v₂) / 2| = (v₂ - v₁) / 2 := by
    rw [show (uPos + v₁) / 2 - (uPos + v₂) / 2 = -((v₂ - v₁) / 2) by ring, abs_neg]
    exact abs_of_nonneg (by linarith)
  rw [habs] at h2; linarith

/-- Joint Lipschitz continuity of `hjLaxFriedrichsHamiltonian` in `(uPos, uNeg)`. -/
theorem abs_hjLaxFriedrichsHamiltonian_sub_le {H : ℝ → ℝ} {L α : ℝ}
    (hLip : ∀ u v, |H u - H v| ≤ L * |u - v|) (uPos₁ uNeg₁ uPos₂ uNeg₂ : ℝ) :
    |hjLaxFriedrichsHamiltonian H α uPos₁ uNeg₁ - hjLaxFriedrichsHamiltonian H α uPos₂ uNeg₂| ≤
      ((L + |α|) / 2) * (|uPos₁ - uPos₂| + |uNeg₁ - uNeg₂|) := by
  have hL0 : 0 ≤ L := by
    have h01 := hLip 1 0; rw [sub_zero, abs_one, mul_one] at h01; exact (abs_nonneg _).trans h01
  have hH : |H ((uPos₁ + uNeg₁) / 2) - H ((uPos₂ + uNeg₂) / 2)| ≤
      (L / 2) * (|uPos₁ - uPos₂| + |uNeg₁ - uNeg₂|) := by
    have h1 := hLip ((uPos₁ + uNeg₁) / 2) ((uPos₂ + uNeg₂) / 2)
    rw [show (uPos₁ + uNeg₁) / 2 - (uPos₂ + uNeg₂) / 2 =
      ((uPos₁ - uPos₂) + (uNeg₁ - uNeg₂)) / 2 by ring, abs_div,
      abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h1
    exact h1.trans (by nlinarith [abs_add_le (uPos₁ - uPos₂) (uNeg₁ - uNeg₂)])
  have hα : |(α / 2) * ((uPos₁ - uPos₂) - (uNeg₁ - uNeg₂))| ≤
      (|α| / 2) * (|uPos₁ - uPos₂| + |uNeg₁ - uNeg₂|) := by
    rw [abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact mul_le_mul_of_nonneg_left (abs_sub _ _) (by positivity)
  have hdec : hjLaxFriedrichsHamiltonian H α uPos₁ uNeg₁ -
      hjLaxFriedrichsHamiltonian H α uPos₂ uNeg₂ =
      (H ((uPos₁ + uNeg₁) / 2) - H ((uPos₂ + uNeg₂) / 2)) -
        (α / 2) * ((uPos₁ - uPos₂) - (uNeg₁ - uNeg₂)) := by
    simp only [hjLaxFriedrichsHamiltonian_def]; ring
  rw [hdec]; exact (abs_sub _ _).trans ((add_le_add hH hα).trans_eq (by ring))

/-- 2D Lax–Friedrichs numerical Hamiltonian
$\widehat{H}(u_x^+, u_x^-, u_y^+, u_y^-) = H((u_x^+ + u_x^-)/2, (u_y^+ + u_y^-)/2)
- \alpha_x (u_x^+ - u_x^-)/2 - \alpha_y (u_y^+ - u_y^-)/2$. -/
noncomputable def hjLaxFriedrichsHamiltonian2D (H : ℝ → ℝ → ℝ)
    (αx αy uxPos uxNeg uyPos uyNeg : ℝ) : ℝ :=
  H ((uxPos + uxNeg) / 2) ((uyPos + uyNeg) / 2) -
    αx * ((uxPos - uxNeg) / 2) - αy * ((uyPos - uyNeg) / 2)

lemma hjLaxFriedrichsHamiltonian2D_def (H : ℝ → ℝ → ℝ) (αx αy uxPos uxNeg uyPos uyNeg : ℝ) :
    hjLaxFriedrichsHamiltonian2D H αx αy uxPos uxNeg uyPos uyNeg =
      H ((uxPos + uxNeg) / 2) ((uyPos + uyNeg) / 2) -
        αx * ((uxPos - uxNeg) / 2) - αy * ((uyPos - uyNeg) / 2) := rfl

/-- Consistency of `hjLaxFriedrichsHamiltonian2D`. -/
@[simp, grind =] theorem hjLaxFriedrichsHamiltonian2D_consistent (H : ℝ → ℝ → ℝ)
    (αx αy ux uy : ℝ) : hjLaxFriedrichsHamiltonian2D H αx αy ux ux uy uy = H ux uy := by
  rw [hjLaxFriedrichsHamiltonian2D_def, show (ux + ux) / 2 = ux by ring,
    show (uy + uy) / 2 = uy by ring]; ring

/-- Antitonicity of `hjLaxFriedrichsHamiltonian2D` in `uxPos`. -/
theorem hjLaxFriedrichsHamiltonian2D_antitone_uxPos {H : ℝ → ℝ → ℝ} {αx : ℝ}
    (hLipx : ∀ u₁ u₂ v, |H u₁ v - H u₂ v| ≤ αx * |u₁ - u₂|) (αy uxNeg uyPos uyNeg : ℝ) :
    Antitone (fun uxPos ↦ hjLaxFriedrichsHamiltonian2D H αx αy uxPos uxNeg uyPos uyNeg) :=
  fun _ _ hu ↦ by
    have h := hjLaxFriedrichsHamiltonian_antitone_pos (H := fun ux ↦ H ux ((uyPos + uyNeg) / 2))
      (fun a b ↦ hLipx a b _) uxNeg hu
    dsimp only [hjLaxFriedrichsHamiltonian2D, hjLaxFriedrichsHamiltonian] at h ⊢; linarith

/-- Monotonicity of `hjLaxFriedrichsHamiltonian2D` in `uxNeg`. -/
theorem hjLaxFriedrichsHamiltonian2D_monotone_uxNeg {H : ℝ → ℝ → ℝ} {αx : ℝ}
    (hLipx : ∀ u₁ u₂ v, |H u₁ v - H u₂ v| ≤ αx * |u₁ - u₂|) (αy uxPos uyPos uyNeg : ℝ) :
    Monotone (fun uxNeg ↦ hjLaxFriedrichsHamiltonian2D H αx αy uxPos uxNeg uyPos uyNeg) :=
  fun _ _ hu ↦ by
    have h := hjLaxFriedrichsHamiltonian_monotone_neg (H := fun ux ↦ H ux ((uyPos + uyNeg) / 2))
      (fun a b ↦ hLipx a b _) uxPos hu
    dsimp only [hjLaxFriedrichsHamiltonian2D, hjLaxFriedrichsHamiltonian] at h ⊢; linarith

/-- Antitonicity of `hjLaxFriedrichsHamiltonian2D` in `uyPos`. -/
theorem hjLaxFriedrichsHamiltonian2D_antitone_uyPos {H : ℝ → ℝ → ℝ} {αy : ℝ}
    (hLipy : ∀ u v₁ v₂, |H u v₁ - H u v₂| ≤ αy * |v₁ - v₂|) (αx uxPos uxNeg uyNeg : ℝ) :
    Antitone (fun uyPos ↦ hjLaxFriedrichsHamiltonian2D H αx αy uxPos uxNeg uyPos uyNeg) :=
  fun _ _ hv ↦ by
    have h := hjLaxFriedrichsHamiltonian_antitone_pos (H := fun uy ↦ H ((uxPos + uxNeg) / 2) uy)
      (fun a b ↦ hLipy _ a b) uyNeg hv
    dsimp only [hjLaxFriedrichsHamiltonian2D, hjLaxFriedrichsHamiltonian] at h ⊢; linarith

/-- Monotonicity of `hjLaxFriedrichsHamiltonian2D` in `uyNeg`. -/
theorem hjLaxFriedrichsHamiltonian2D_monotone_uyNeg {H : ℝ → ℝ → ℝ} {αy : ℝ}
    (hLipy : ∀ u v₁ v₂, |H u v₁ - H u v₂| ≤ αy * |v₁ - v₂|) (αx uxPos uxNeg uyPos : ℝ) :
    Monotone (fun uyNeg ↦ hjLaxFriedrichsHamiltonian2D H αx αy uxPos uxNeg uyPos uyNeg) :=
  fun _ _ hv ↦ by
    have h := hjLaxFriedrichsHamiltonian_monotone_neg (H := fun uy ↦ H ((uxPos + uxNeg) / 2) uy)
      (fun a b ↦ hLipy _ a b) uyPos hv
    dsimp only [hjLaxFriedrichsHamiltonian2D, hjLaxFriedrichsHamiltonian] at h ⊢; linarith

/-- Joint Lipschitz continuity of `hjLaxFriedrichsHamiltonian2D` in all four arguments. -/
theorem abs_hjLaxFriedrichsHamiltonian2D_sub_le {H : ℝ → ℝ → ℝ} {Lx Ly αx αy : ℝ}
    (hLipx : ∀ u₁ u₂ v, |H u₁ v - H u₂ v| ≤ Lx * |u₁ - u₂|)
    (hLipy : ∀ u v₁ v₂, |H u v₁ - H u v₂| ≤ Ly * |v₁ - v₂|)
    (uxP₁ uxN₁ uyP₁ uyN₁ uxP₂ uxN₂ uyP₂ uyN₂ : ℝ) :
    |hjLaxFriedrichsHamiltonian2D H αx αy uxP₁ uxN₁ uyP₁ uyN₁ -
        hjLaxFriedrichsHamiltonian2D H αx αy uxP₂ uxN₂ uyP₂ uyN₂| ≤
      ((Lx + |αx|) / 2) * (|uxP₁ - uxP₂| + |uxN₁ - uxN₂|) +
        ((Ly + |αy|) / 2) * (|uyP₁ - uyP₂| + |uyN₁ - uyN₂|) := by
  rw [show hjLaxFriedrichsHamiltonian2D H αx αy uxP₁ uxN₁ uyP₁ uyN₁ -
      hjLaxFriedrichsHamiltonian2D H αx αy uxP₂ uxN₂ uyP₂ uyN₂ =
      (hjLaxFriedrichsHamiltonian (fun ux ↦ H ux ((uyP₁ + uyN₁) / 2)) αx uxP₁ uxN₁ -
        hjLaxFriedrichsHamiltonian (fun ux ↦ H ux ((uyP₁ + uyN₁) / 2)) αx uxP₂ uxN₂) +
      (hjLaxFriedrichsHamiltonian (fun uy ↦ H ((uxP₂ + uxN₂) / 2) uy) αy uyP₁ uyN₁ -
        hjLaxFriedrichsHamiltonian (fun uy ↦ H ((uxP₂ + uxN₂) / 2) uy) αy uyP₂ uyN₂) by
    simp only [hjLaxFriedrichsHamiltonian2D_def, hjLaxFriedrichsHamiltonian_def]; ring]
  exact (abs_add_le _ _).trans (add_le_add
    (abs_hjLaxFriedrichsHamiltonian_sub_le (fun a b ↦ hLipx a b _) uxP₁ uxN₁ uxP₂ uxN₂)
    (abs_hjLaxFriedrichsHamiltonian_sub_le (fun a b ↦ hLipy _ a b) uyP₁ uyN₁ uyP₂ uyN₂))

/-- Degree-5 sharpness witness for `hjWeno5PolyLeft` on $X^6$ at $\Delta x = 1, i = 0$. -/
theorem hjWeno5PolyLeft_eval_sextic_ne_deriv :
    (hjWeno5PolyLeft 1 (fun j ↦ (Polynomial.X ^ 6 : ℝ[X]).eval (uniformGridPoint 1 j))
        0).eval (uniformGridPoint 1 0) = -12 ∧
      (Polynomial.X ^ 6 : ℝ[X]).derivative.eval (uniformGridPoint 1 0) = 0 := by
  refine ⟨?_, by simp⟩
  rw [hjWeno5PolyLeft_eval]
  simp only [fwdDiff_def, uniformGridPoint_def, Polynomial.eval_pow, Polynomial.eval_X]; norm_num

/-- Discontinuity-suppression witness for `wenoWeights`: `β = ![0, 0, 1]` at `ε = 1 / 100`. -/
theorem wenoWeights_rough_stencil_lt :
    wenoWeights (1 / 100) hjWeno5LinearWeights ![0, 0, 1] 2 < 1 / 2000 := by
  rw [wenoWeights_apply, Fin.sum_univ_three]
  simp only [wenoRawWeight_def, hjWeno5LinearWeights_zero, hjWeno5LinearWeights_one,
    hjWeno5LinearWeights_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; norm_num

/-- Viscosity-sharpness witness: at `α = 0` on `H = id`, `hjLaxFriedrichsHamiltonian` is not
antitone in `uPos`. -/
theorem not_antitone_hjLaxFriedrichsHamiltonian_zero_viscosity :
    ¬ Antitone (fun uPos ↦ hjLaxFriedrichsHamiltonian id 0 uPos 0) := fun hant ↦ by
  have h := hant (show (0 : ℝ) ≤ 2 by norm_num)
  simp only [hjLaxFriedrichsHamiltonian_def, id_eq] at h; norm_num at h
end HjLaxFriedrichs

end NumericalAnalysis

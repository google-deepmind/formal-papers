module

public import PaperLib.Optimization.SteepestDescent.Quadratic
public import PaperLib.Optimization.SteepestDescent.RootConvergence

import Mathlib.Algebra.Order.Star.Real

/-!
# One-Dimensional Termination and Two-Dimensional Nonterminating CSD Benchmarks

Concrete positive-definite quadratic benchmarks on genuine Euclidean $\ell_2$ spaces
`EuclideanSpace ℝ (Fin 1)` and `EuclideanSpace ℝ (Fin 2)` illustrating both finite-step
termination and nonterminating strictly $R$-linear convergence for cyclic steepest descent (CSD)
at arbitrary positive integer cycle lengths `1 ≤ m`:

1. **One-dimensional nontrivial one-step termination (`csdBenchFin1*`,
   `fin1_csd_termination_witness`)**:
   On `EuclideanSpace ℝ (Fin 1)` with $A = \mathrm{diag}(2)$, $c = (6)$, and $x_0 = 0$, $A \succ 0$
   with unique minimizer $x_* = (3)$ and $q(x_*) = -9$; the initial point satisfies $x_0 \ne x_*$,
   $g_0 = (-6) \ne 0$, and $\alpha_0^{\mathrm{SD}} = 1 / 2$; and for every cycle length $m \ge 1$
   and step $k \ge 1$, $x_k = x_*$, $g_k = 0$, $e_k = 0$, and the Ortega–Rheinboldt
   root-convergence factor satisfies $R_1(\{x_k\}, x_*) = 0$ ($R$-superlinear convergence).
2. **Two-dimensional nonterminating balanced zigzag trajectory (`csdBenchFin2*`,
   `fin2_csd_nonterminating_witness`)**:
   On `EuclideanSpace ℝ (Fin 2)` with $A = \mathrm{diag}(1, 3)$, $c = 0$, and
   $x_0 = (1, 1 / 3)^\top$, for **every** integer cycle length $m \ge 1$, CSD maintains constant
   cycle and step sizes $\alpha_{m\ell}^{\mathrm{SD}} = \alpha_k = 1 / 2$, closed-form nonzero
   orbits $g_k = 2^{-k}(1, (-1)^k)^\top$ and $x_k = e_k = 2^{-k}(1, (-1)^k / 3)^\top$, exact
   Euclidean error norm $\|e_k\|_2 = (\sqrt{10} / 3) 2^{-k} > 0$ with ratio
   $\|e_{k+1}\|_2 / \|e_k\|_2 = 1 / 2$, and strict $R$-linear convergence with exact root factor
   $R_1(\{x_k\}, x_*) = 1 / 2 \in (0, 1)$ (hence failing $R$-superlinear convergence).

## Main declarations

- **One-dimensional termination benchmark**: `Optimization.csdBenchFin1Matrix`,
  `Optimization.csdBenchFin1Matrix_def`, `Optimization.csdBenchFin1Matrix_zero_zero`,
  `Optimization.csdBenchFin1Rhs`, `Optimization.csdBenchFin1Rhs_def`,
  `Optimization.csdBenchFin1Rhs_ofLp_zero`, `Optimization.csdBenchFin1Init`,
  `Optimization.csdBenchFin1Init_def`, `Optimization.csdBenchFin1Init_ofLp_zero`,
  `Optimization.csdBenchFin1Matrix_posDef`, `Optimization.csdBenchFin1_quadSteepestObj`,
  `Optimization.csdBenchFin1_minimizer`, `Optimization.csdBenchFin1_obj_minimizer`,
  `Optimization.csdBenchFin1_init_ne_minimizer`, `Optimization.csdBenchFin1_grad_zero`,
  `Optimization.csdBenchFin1_grad_zero_ne_zero`, `Optimization.csdBenchFin1_stepsize_zero`,
  `Optimization.csdBenchFin1_iterate_eq_minimizer`, `Optimization.csdBenchFin1_csdGrad_eq_zero`,
  `Optimization.csdBenchFin1_csdError_eq_zero`, `Optimization.csdBenchFin1_rootConvergenceFactor`,
  `Optimization.csdBenchFin1_convergesRSuperlinearlyTo`,
  `Optimization.fin1_csd_termination_witness`.
- **Two-dimensional nonterminating balanced zigzag benchmark**:
  `Optimization.csdBenchFin2Matrix`, `Optimization.csdBenchFin2Matrix_def`,
  `Optimization.csdBenchFin2Matrix_zero_zero`, `Optimization.csdBenchFin2Matrix_zero_one`,
  `Optimization.csdBenchFin2Matrix_one_zero`, `Optimization.csdBenchFin2Matrix_one_one`,
  `Optimization.csdBenchFin2Init`, `Optimization.csdBenchFin2Init_def`,
  `Optimization.csdBenchFin2Init_ofLp_zero`, `Optimization.csdBenchFin2Init_ofLp_one`,
  `Optimization.csdBenchFin2Matrix_posDef`, `Optimization.csdBenchFin2_minimizer`,
  `Optimization.csdBenchFin2_grad_zero`, `Optimization.csdBenchFin2_csdGrad`,
  `Optimization.csdBenchFin2_cycle_stepsize`, `Optimization.csdBenchFin2_csdStepsize`,
  `Optimization.csdBenchFin2_csdGrad_ne_zero`, `Optimization.csdBenchFin2_iterate_eq_csdError`,
  `Optimization.csdBenchFin2_csdError`, `Optimization.csdBenchFin2_csdError_ne_zero`,
  `Optimization.csdBenchFin2_norm_csdError`, `Optimization.csdBenchFin2_norm_csdError_pos`,
  `Optimization.csdBenchFin2_error_ratio`,
  `Optimization.csdBenchFin2_convergesRLinearlyWithFactor`,
  `Optimization.csdBenchFin2_rootConvergenceFactor`,
  `Optimization.csdBenchFin2_convergesStrictlyRLinearlyTo`,
  `Optimization.csdBenchFin2_not_convergesRSuperlinearlyTo`,
  `Optimization.fin2_csd_nonterminating_witness`.

## References

* Yu Li, Qihang Wang, *Counterexamples to $R$-superlinear convergence of cyclic steepest
  descent*, arXiv:2610.00939 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter
open scoped ENNReal

namespace Optimization

section Fin1Benchmark

/-! ### Part (i): One-dimensional nontrivial one-step termination benchmark -/

/-- One-dimensional positive-definite benchmark curvature matrix $A = \mathrm{diag}(2)$. -/
noncomputable def csdBenchFin1Matrix : Matrix (Fin 1) (Fin 1) ℝ :=
  Matrix.diagonal ![(2 : ℝ)]

theorem csdBenchFin1Matrix_def : csdBenchFin1Matrix = Matrix.diagonal ![(2 : ℝ)] := rfl

@[simp, grind =] theorem csdBenchFin1Matrix_zero_zero : csdBenchFin1Matrix 0 0 = 2 := by
  simp [csdBenchFin1Matrix_def]

/-- One-dimensional benchmark linear term $c = (6) \in \mathbb{R}^1$. -/
noncomputable def csdBenchFin1Rhs : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 ![(6 : ℝ)]

theorem csdBenchFin1Rhs_def : csdBenchFin1Rhs = WithLp.toLp 2 ![(6 : ℝ)] := rfl

@[simp, grind =] theorem csdBenchFin1Rhs_ofLp_zero : csdBenchFin1Rhs.ofLp 0 = 6 := rfl

/-- One-dimensional benchmark initial iterate $x_0 = (0) \in \mathbb{R}^1$. -/
noncomputable def csdBenchFin1Init : EuclideanSpace ℝ (Fin 1) := 0

theorem csdBenchFin1Init_def : csdBenchFin1Init = 0 := rfl

@[simp, grind =] theorem csdBenchFin1Init_ofLp_zero : csdBenchFin1Init.ofLp 0 = 0 := rfl

/-- Positive definiteness of `csdBenchFin1Matrix`. -/
theorem csdBenchFin1Matrix_posDef : csdBenchFin1Matrix.PosDef := by
  rw [csdBenchFin1Matrix_def]
  refine Matrix.PosDef.diagonal fun i ↦ ?_
  fin_cases i
  norm_num

/-- Explicit scalar formula $q(x) = x_1^2 - 6 x_1$ for the `Fin 1` benchmark objective. -/
theorem csdBenchFin1_quadSteepestObj (x : EuclideanSpace ℝ (Fin 1)) :
    quadSteepestObj csdBenchFin1Matrix csdBenchFin1Rhs x =
      (x.ofLp 0) ^ 2 - 6 * x.ofLp 0 := by
  rw [quadSteepestObj_def, csdBenchFin1Matrix_def, inner_euclideanLin_diagonal,
    inner_eq_dotProduct_ofLp]
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Matrix.cons_val_zero,
    dotProduct, csdBenchFin1Rhs_ofLp_zero]
  ring

/-- The unique global minimizer of the `Fin 1` benchmark is $x_* = (3)$. -/
theorem csdBenchFin1_minimizer :
    quadMinimizer csdBenchFin1Matrix csdBenchFin1Rhs = WithLp.toLp 2 ![(3 : ℝ)] := by
  symm
  rw [← quadGrad_eq_zero_iff_of_posDef csdBenchFin1Matrix_posDef]
  apply WithLp.ofLp_injective 2
  ext i
  fin_cases i
  simp only [quadGrad_def, csdBenchFin1Matrix_def, WithLp.ofLp_sub, Pi.sub_apply,
    euclideanLin_diagonal, Fin.zero_eta, Matrix.cons_val_zero, csdBenchFin1Rhs_ofLp_zero,
    WithLp.ofLp_zero, Pi.zero_apply]
  norm_num

/-- Optimal objective value $q(x_*) = -9$ at the `Fin 1` benchmark minimizer. -/
theorem csdBenchFin1_obj_minimizer :
    quadSteepestObj csdBenchFin1Matrix csdBenchFin1Rhs
      (quadMinimizer csdBenchFin1Matrix csdBenchFin1Rhs) = -9 := by
  rw [csdBenchFin1_minimizer, csdBenchFin1_quadSteepestObj]
  simp only [Matrix.cons_val_zero]
  norm_num

/-- Non-stationarity of the initial point: $x_0 \ne x_*$. -/
theorem csdBenchFin1_init_ne_minimizer :
    csdBenchFin1Init ≠ quadMinimizer csdBenchFin1Matrix csdBenchFin1Rhs := by
  intro h
  have h0 : csdBenchFin1Init.ofLp 0 =
      (quadMinimizer csdBenchFin1Matrix csdBenchFin1Rhs).ofLp 0 := congrArg (fun v ↦ v.ofLp 0) h
  rw [csdBenchFin1Init_ofLp_zero, csdBenchFin1_minimizer] at h0
  simp at h0

/-- Initial gradient $g_0 = (-6)$ at $x_0 = 0$. -/
theorem csdBenchFin1_grad_zero :
    quadGrad csdBenchFin1Matrix csdBenchFin1Rhs csdBenchFin1Init =
      WithLp.toLp 2 ![(-6 : ℝ)] := by
  apply WithLp.ofLp_injective 2
  ext i
  fin_cases i
  simp [csdBenchFin1Init_def, csdBenchFin1Rhs_def]

/-- Nonzero initial gradient $g_0 \ne 0$. -/
theorem csdBenchFin1_grad_zero_ne_zero :
    quadGrad csdBenchFin1Matrix csdBenchFin1Rhs csdBenchFin1Init ≠ 0 := by
  intro h
  have h0 : (quadGrad csdBenchFin1Matrix csdBenchFin1Rhs csdBenchFin1Init).ofLp 0 = 0 := by
    rw [h]; rfl
  rw [csdBenchFin1_grad_zero] at h0
  simp at h0

/-- Initial exact Cauchy stepsize $\alpha_0^{\mathrm{SD}} = 1 / 2$. -/
theorem csdBenchFin1_stepsize_zero :
    quadExactStepsize csdBenchFin1Matrix
      (quadGrad csdBenchFin1Matrix csdBenchFin1Rhs csdBenchFin1Init) = (1 / 2 : ℝ) := by
  rw [quadExactStepsize_of_ne_zero _ csdBenchFin1_grad_zero_ne_zero, csdBenchFin1_grad_zero,
    csdBenchFin1Matrix_def, inner_eq_dotProduct_ofLp, inner_euclideanLin_diagonal]
  simp only [dotProduct, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
    Matrix.cons_val_zero]
  norm_num

/-- One-step exact termination $x_k = x_* = (3)$ for all $k \ge 1$ on the `Fin 1` benchmark. -/
theorem csdBenchFin1_iterate_eq_minimizer (m : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    cyclicSteepestDescent csdBenchFin1Matrix csdBenchFin1Rhs m csdBenchFin1Init k =
      quadMinimizer csdBenchFin1Matrix csdBenchFin1Rhs :=
  cyclicSteepestDescent_eq_quadMinimizer_of_unique csdBenchFin1Matrix_posDef
    csdBenchFin1Rhs m csdBenchFin1Init hk

/-- Gradient vanishing $g_k = 0$ for all $k \ge 1$ on the `Fin 1` benchmark. -/
theorem csdBenchFin1_csdGrad_eq_zero (m : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    csdGrad csdBenchFin1Matrix csdBenchFin1Rhs m csdBenchFin1Init k = 0 :=
  csdGrad_eq_zero_of_unique csdBenchFin1Matrix_posDef csdBenchFin1Rhs m csdBenchFin1Init hk

/-- Error vanishing $e_k = 0$ for all $k \ge 1$ on the `Fin 1` benchmark. -/
theorem csdBenchFin1_csdError_eq_zero (m : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    csdError csdBenchFin1Matrix csdBenchFin1Rhs m csdBenchFin1Init k = 0 :=
  csdError_eq_zero_of_unique csdBenchFin1Matrix_posDef csdBenchFin1Rhs m csdBenchFin1Init hk

/-- Exact root-convergence factor $R_1(\{x_k\}, x_*) = 0$ on the `Fin 1` benchmark. -/
theorem csdBenchFin1_rootConvergenceFactor (m : ℕ) :
    rootConvergenceFactor
      (cyclicSteepestDescent csdBenchFin1Matrix csdBenchFin1Rhs m csdBenchFin1Init)
      (quadMinimizer csdBenchFin1Matrix csdBenchFin1Rhs) = 0 := by
  have hev : cyclicSteepestDescent csdBenchFin1Matrix csdBenchFin1Rhs m csdBenchFin1Init
      =ᶠ[atTop] fun _ ↦ quadMinimizer csdBenchFin1Matrix csdBenchFin1Rhs :=
    eventually_atTop.mpr ⟨1, fun k hk ↦ csdBenchFin1_iterate_eq_minimizer m hk⟩
  rw [rootConvergenceFactor_congr hev, rootConvergenceFactor_const]

/-- $R$-superlinear convergence to $x_*$ on the `Fin 1` benchmark. -/
theorem csdBenchFin1_convergesRSuperlinearlyTo (m : ℕ) :
    ConvergesRSuperlinearlyTo
      (cyclicSteepestDescent csdBenchFin1Matrix csdBenchFin1Rhs m csdBenchFin1Init)
      (quadMinimizer csdBenchFin1Matrix csdBenchFin1Rhs) :=
  convergesRSuperlinearlyTo_iff.mpr (csdBenchFin1_rootConvergenceFactor m)

/-- Packaged one-dimensional termination benchmark: for $A = \mathrm{diag}(2)$, $c = (6)$, and
$x_0 = 0$, $A \succ 0$, $x_* = (3)$ with $q(x_*) = -9$, $x_0 \ne x_*$, $g_0 = (-6) \ne 0$,
$\alpha_0^{\mathrm{SD}} = 1 / 2$, and for every cycle length $m \ge 1$ and $k \ge 1$,
$x_k = x_* = (3)$, $g_k = 0$, $e_k = 0$, with $R$-superlinear convergence and
$R_1(\{x_k\}, x_*) = 0$. -/
theorem fin1_csd_termination_witness :
    let A : Matrix (Fin 1) (Fin 1) ℝ := Matrix.diagonal ![(2 : ℝ)]
    let c : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![(6 : ℝ)]
    let x₀ : EuclideanSpace ℝ (Fin 1) := 0
    A.PosDef ∧
      quadMinimizer A c = WithLp.toLp 2 ![(3 : ℝ)] ∧
      quadSteepestObj A c (quadMinimizer A c) = -9 ∧
      x₀ ≠ quadMinimizer A c ∧
      quadGrad A c x₀ = WithLp.toLp 2 ![(-6 : ℝ)] ∧
      quadGrad A c x₀ ≠ 0 ∧
      quadExactStepsize A (quadGrad A c x₀) = (1 / 2 : ℝ) ∧
      ∀ m : ℕ, 1 ≤ m →
        (∀ k : ℕ, 1 ≤ k →
          cyclicSteepestDescent A c m x₀ k = WithLp.toLp 2 ![(3 : ℝ)] ∧
            cyclicSteepestDescent A c m x₀ k = quadMinimizer A c ∧
            csdGrad A c m x₀ k = 0 ∧
            csdError A c m x₀ k = 0) ∧
        ConvergesRSuperlinearlyTo (cyclicSteepestDescent A c m x₀) (quadMinimizer A c) ∧
        rootConvergenceFactor (cyclicSteepestDescent A c m x₀) (quadMinimizer A c) = 0 := by
  intro A c x₀
  have hAeq : A = csdBenchFin1Matrix := rfl
  have hceq : c = csdBenchFin1Rhs := rfl
  have hx0eq : x₀ = csdBenchFin1Init := rfl
  rw [hAeq, hceq, hx0eq]
  refine ⟨csdBenchFin1Matrix_posDef, csdBenchFin1_minimizer, csdBenchFin1_obj_minimizer,
    csdBenchFin1_init_ne_minimizer, csdBenchFin1_grad_zero, csdBenchFin1_grad_zero_ne_zero,
    csdBenchFin1_stepsize_zero, fun m hm ↦ ?_⟩
  have hx1 : cyclicSteepestDescent csdBenchFin1Matrix csdBenchFin1Rhs m csdBenchFin1Init 1 =
      WithLp.toLp 2 ![(3 : ℝ)] := by
    have hstep := cyclicSteepestDescent_cycle_step
      (A := csdBenchFin1Matrix) (c := csdBenchFin1Rhs) (x₀ := csdBenchFin1Init) hm 0 hm
    rw [Nat.mul_zero, Nat.add_zero, zero_add, cyclicSteepestDescent_zero, csdGrad_zero,
      csdBenchFin1_stepsize_zero, csdBenchFin1_grad_zero] at hstep
    rw [hstep, csdBenchFin1Init_def]
    apply WithLp.ofLp_injective 2
    ext i
    fin_cases i
    simp only [WithLp.ofLp_sub, WithLp.ofLp_zero, WithLp.ofLp_smul, Pi.sub_apply, Pi.zero_apply,
      Pi.smul_apply, smul_eq_mul, Fin.zero_eta, Matrix.cons_val_zero]
    norm_num
  have hg1 : csdGrad csdBenchFin1Matrix csdBenchFin1Rhs m csdBenchFin1Init 1 = 0 := by
    rw [csdGrad_def, hx1, ← csdBenchFin1_minimizer]
    exact quadGrad_quadMinimizer_of_posDef csdBenchFin1Matrix_posDef csdBenchFin1Rhs
  refine ⟨fun k hk ↦ ?_, csdBenchFin1_convergesRSuperlinearlyTo m,
    csdBenchFin1_rootConvergenceFactor m⟩
  have hx := cyclicSteepestDescent_eq_quadMinimizer_of_csdGrad_eq_zero
    csdBenchFin1Matrix_posDef hg1 hk
  exact ⟨hx.trans csdBenchFin1_minimizer, hx,
    csdGrad_eq_zero_of_le hg1 hk,
    csdError_eq_zero_of_csdGrad_eq_zero csdBenchFin1Matrix_posDef hg1 hk⟩

end Fin1Benchmark

section Fin2Benchmark

/-! ### Part (ii): Two-dimensional nonterminating balanced zigzag benchmark -/

/-- Two-dimensional positive-definite benchmark curvature matrix $A = \mathrm{diag}(1, 3)$. -/
noncomputable def csdBenchFin2Matrix : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.diagonal ![(1 : ℝ), 3]

theorem csdBenchFin2Matrix_def : csdBenchFin2Matrix = Matrix.diagonal ![(1 : ℝ), 3] := rfl

@[simp, grind =] theorem csdBenchFin2Matrix_zero_zero : csdBenchFin2Matrix 0 0 = 1 := by
  simp [csdBenchFin2Matrix_def]

@[simp, grind =] theorem csdBenchFin2Matrix_zero_one : csdBenchFin2Matrix 0 1 = 0 := by
  simp [csdBenchFin2Matrix_def]

@[simp, grind =] theorem csdBenchFin2Matrix_one_zero : csdBenchFin2Matrix 1 0 = 0 := by
  simp [csdBenchFin2Matrix_def]

@[simp, grind =] theorem csdBenchFin2Matrix_one_one : csdBenchFin2Matrix 1 1 = 3 := by
  simp [csdBenchFin2Matrix_def]

/-- Two-dimensional balanced initial iterate $x_0 = (1, 1 / 3)^\top$. -/
noncomputable def csdBenchFin2Init : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![(1 : ℝ), 1 / 3]

theorem csdBenchFin2Init_def : csdBenchFin2Init = WithLp.toLp 2 ![(1 : ℝ), 1 / 3] := rfl

@[simp, grind =] theorem csdBenchFin2Init_ofLp_zero : csdBenchFin2Init.ofLp 0 = 1 := rfl

@[simp, grind =] theorem csdBenchFin2Init_ofLp_one : csdBenchFin2Init.ofLp 1 = 1 / 3 := rfl

/-- Positive definiteness of `csdBenchFin2Matrix`. -/
theorem csdBenchFin2Matrix_posDef : csdBenchFin2Matrix.PosDef := by
  rw [csdBenchFin2Matrix_def]
  refine Matrix.PosDef.diagonal fun i ↦ ?_
  fin_cases i <;> norm_num

/-- Unique global minimizer $x_* = 0$ of `quadSteepestObj csdBenchFin2Matrix 0`. -/
theorem csdBenchFin2_minimizer : quadMinimizer csdBenchFin2Matrix 0 = 0 :=
  quadMinimizer_zero_rhs csdBenchFin2Matrix

/-- Initial gradient $g_0 = (1, 1)^\top$ of the `Fin 2` benchmark. -/
theorem csdBenchFin2_grad_zero :
    quadGrad csdBenchFin2Matrix 0 csdBenchFin2Init = WithLp.toLp 2 ![(1 : ℝ), 1] := by
  rw [quadGrad_zero_rhs, csdBenchFin2Matrix_def, csdBenchFin2Init_def]
  apply WithLp.ofLp_injective 2
  ext i
  fin_cases i <;> simp [euclideanLin_diagonal]

private lemma csdBenchFin2_balanced_stepsize {r s : ℝ} (hr : r ≠ 0) (hs : s ^ 2 = 1) :
    quadExactStepsize csdBenchFin2Matrix (r • WithLp.toLp 2 ![(1 : ℝ), s]) = (1 / 2 : ℝ) := by
  let v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(1 : ℝ), s]
  have hv : v ≠ 0 := by
    intro h
    have h0 : v.ofLp 0 = 0 := by rw [h]; rfl
    simp [v] at h0
  rw [quadExactStepsize_smul hr, quadExactStepsize_of_ne_zero _ hv, csdBenchFin2Matrix_def,
    inner_eq_dotProduct_ofLp, inner_euclideanLin_diagonal]
  simp only [v, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  rw [show 1 * 1 + s * s = (2 : ℝ) by nlinarith [hs],
    show 1 * 1 ^ 2 + 3 * s ^ 2 = (4 : ℝ) by nlinarith [hs]]
  norm_num

private lemma two_zpow_neg_natCast_eq_half_pow (k : ℕ) :
    (2 : ℝ) ^ (-(k : ℤ)) = (1 / 2 : ℝ) ^ k := by
  rw [zpow_neg, zpow_natCast, one_div, inv_pow]

private lemma csdBenchFin2_csdGrad_half_pow {m : ℕ} (hm : 1 ≤ m) (k : ℕ) :
    csdGrad csdBenchFin2Matrix 0 m csdBenchFin2Init k =
      (1 / 2 : ℝ) ^ k • WithLp.toLp 2 ![(1 : ℝ), (-1 : ℝ) ^ k] := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
      rcases k with _ | k
      · rw [csdGrad_zero, csdBenchFin2_grad_zero]
        simp
      · have hb := ih (m * (k / m)) (Nat.lt_succ_of_le (Nat.mul_div_le k m))
        have hk := ih k (Nat.lt_succ_self k)
        have hstep : csdStepsize csdBenchFin2Matrix 0 m csdBenchFin2Init k = (1 / 2 : ℝ) := by
          conv_lhs => rw [← Nat.div_add_mod k m]
          rw [csdStepsize_cycle_offset hm (k / m) (Nat.mod_lt k hm), hb]
          exact csdBenchFin2_balanced_stepsize (pow_ne_zero _ (by norm_num))
            (by rw [← pow_mul, mul_comm, pow_mul]; norm_num)
        apply WithLp.ofLp_injective 2
        ext i
        rw [csdBenchFin2Matrix_def] at hstep hk ⊢
        rw [csdGrad_diagonal_succ_ofLp, hstep, hk]
        fin_cases i <;>
          · simp only [Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one,
              Matrix.cons_val_fin_one, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
            ring

/-- Closed-form CSD gradient orbit $g_k = 2^{-k}(1, (-1)^k)^\top$ for every cycle length
$m \ge 1$ and iteration $k \ge 0$. -/
theorem csdBenchFin2_csdGrad {m : ℕ} (hm : 1 ≤ m) (k : ℕ) :
    csdGrad csdBenchFin2Matrix 0 m csdBenchFin2Init k =
      ((2 : ℝ) ^ (-(k : ℤ))) • WithLp.toLp 2 ![(1 : ℝ), (-1 : ℝ) ^ k] := by
  rw [two_zpow_neg_natCast_eq_half_pow]
  exact csdBenchFin2_csdGrad_half_pow hm k

/-- Every cycle-boundary exact Cauchy stepsize $\alpha_{m\ell}^{\mathrm{SD}}$ equals $1 / 2$ for
every cycle length $m \ge 1$. -/
theorem csdBenchFin2_cycle_stepsize {m : ℕ} (hm : 1 ≤ m) (ℓ : ℕ) :
    quadExactStepsize csdBenchFin2Matrix
      (csdGrad csdBenchFin2Matrix 0 m csdBenchFin2Init (m * ℓ)) = (1 / 2 : ℝ) := by
  rw [csdBenchFin2_csdGrad_half_pow hm (m * ℓ)]
  exact csdBenchFin2_balanced_stepsize (pow_ne_zero _ (by norm_num))
    (by rw [← pow_mul, mul_comm, pow_mul]; norm_num)

/-- Every effective CSD stepsize $\alpha_k$ equals $1 / 2$ for every cycle length $m \ge 1$. -/
theorem csdBenchFin2_csdStepsize {m : ℕ} (hm : 1 ≤ m) (k : ℕ) :
    csdStepsize csdBenchFin2Matrix 0 m csdBenchFin2Init k = (1 / 2 : ℝ) := by
  rw [csdStepsize_def]
  exact csdBenchFin2_cycle_stepsize hm (k / m)

/-- Nonvanishing gradient $g_k \ne 0$ for every cycle length $m \ge 1$ and iteration $k \ge 0$. -/
theorem csdBenchFin2_csdGrad_ne_zero {m : ℕ} (hm : 1 ≤ m) (k : ℕ) :
    csdGrad csdBenchFin2Matrix 0 m csdBenchFin2Init k ≠ 0 := by
  intro h0
  have hc0 : (csdGrad csdBenchFin2Matrix 0 m csdBenchFin2Init k).ofLp 0 = 0 := by rw [h0]; rfl
  rw [csdBenchFin2_csdGrad_half_pow hm k] at hc0
  simp at hc0

/-- Equality $x_k = e_k$ on the `Fin 2` benchmark since $c = 0$ and $x_* = 0$. -/
theorem csdBenchFin2_iterate_eq_csdError (m k : ℕ) :
    cyclicSteepestDescent csdBenchFin2Matrix 0 m csdBenchFin2Init k =
      csdError csdBenchFin2Matrix 0 m csdBenchFin2Init k := by
  rw [csdError_def, quadError_zero_rhs]

/-- Closed-form CSD error orbit $e_k = 2^{-k}(1, (-1)^k / 3)^\top$ for every cycle length
$m \ge 1$ and iteration $k \ge 0$. -/
theorem csdBenchFin2_csdError {m : ℕ} (hm : 1 ≤ m) (k : ℕ) :
    csdError csdBenchFin2Matrix 0 m csdBenchFin2Init k =
      ((2 : ℝ) ^ (-(k : ℤ))) • WithLp.toLp 2 ![(1 : ℝ), (-1 : ℝ) ^ k / 3] := by
  have hmul : euclideanLin csdBenchFin2Matrix
      (WithLp.toLp 2 ![(1 : ℝ), (-1 : ℝ) ^ k / 3]) =
      WithLp.toLp 2 ![(1 : ℝ), (-1 : ℝ) ^ k] := by
    apply WithLp.ofLp_injective 2
    ext i
    fin_cases i <;>
      · simp only [csdBenchFin2Matrix_def, euclideanLin_diagonal, Fin.zero_eta, Fin.mk_one,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        ring
  rw [csdError_eq_euclideanLin_inv_csdGrad csdBenchFin2Matrix_posDef,
    csdBenchFin2_csdGrad hm k, map_smul, ← hmul,
    euclideanLin_inv_euclideanLin_of_posDef csdBenchFin2Matrix_posDef]

/-- Nonvanishing error $e_k \ne 0$ for every cycle length $m \ge 1$ and iteration $k \ge 0$. -/
theorem csdBenchFin2_csdError_ne_zero {m : ℕ} (hm : 1 ≤ m) (k : ℕ) :
    csdError csdBenchFin2Matrix 0 m csdBenchFin2Init k ≠ 0 := by
  intro he
  apply csdBenchFin2_csdGrad_ne_zero hm k
  rw [csdGrad_eq_euclideanLin_csdError csdBenchFin2Matrix_posDef, he, map_zero]

/-- Exact Euclidean error norm $\|e_k\|_2 = (\sqrt{10} / 3) (1 / 2)^k$ for every cycle length
$m \ge 1$ and iteration $k \ge 0$. -/
theorem csdBenchFin2_norm_csdError {m : ℕ} (hm : 1 ≤ m) (k : ℕ) :
    ‖csdError csdBenchFin2Matrix 0 m csdBenchFin2Init k‖ =
      (Real.sqrt 10 / 3) * (1 / 2 : ℝ) ^ k := by
  rw [csdBenchFin2_csdError hm k, two_zpow_neg_natCast_eq_half_pow, norm_smul,
    Real.norm_of_nonneg (pow_nonneg (by norm_num) k)]
  have hvec : ‖(WithLp.toLp 2 ![(1 : ℝ), (-1 : ℝ) ^ k / 3] : EuclideanSpace ℝ (Fin 2))‖ =
      Real.sqrt 10 / 3 := by
    rw [EuclideanSpace.norm_eq]
    have hsq1 : ((-1 : ℝ) ^ k) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    have hsum : ∑ i : Fin 2,
        ‖(WithLp.toLp 2 ![(1 : ℝ), (-1 : ℝ) ^ k / 3] : EuclideanSpace ℝ (Fin 2)) i‖ ^ 2 =
        (10 : ℝ) / 9 := by
      rw [Fin.sum_univ_two]
      change ‖(1 : ℝ)‖ ^ 2 + ‖(-1 : ℝ) ^ k / 3‖ ^ 2 = 10 / 9
      rw [Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
      nlinarith [hsq1]
    rw [hsum, Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 10) 9,
      show Real.sqrt 9 = (3 : ℝ) by
        rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  rw [hvec]
  ring

/-- Strict positivity $0 < \|e_k\|_2$ of the Euclidean error norm at every iteration $k \ge 0$. -/
theorem csdBenchFin2_norm_csdError_pos {m : ℕ} (hm : 1 ≤ m) (k : ℕ) :
    0 < ‖csdError csdBenchFin2Matrix 0 m csdBenchFin2Init k‖ := by
  rw [csdBenchFin2_norm_csdError hm k]
  positivity

/-- Constant single-step Euclidean error contraction ratio $\|e_{k+1}\|_2 / \|e_k\|_2 = 1 / 2$ for
every cycle length $m \ge 1$ and iteration $k \ge 0$. -/
theorem csdBenchFin2_error_ratio {m : ℕ} (hm : 1 ≤ m) (k : ℕ) :
    ‖csdError csdBenchFin2Matrix 0 m csdBenchFin2Init (k + 1)‖ /
        ‖csdError csdBenchFin2Matrix 0 m csdBenchFin2Init k‖ = (1 / 2 : ℝ) := by
  have hden : ‖csdError csdBenchFin2Matrix 0 m csdBenchFin2Init k‖ ≠ 0 :=
    (csdBenchFin2_norm_csdError_pos hm k).ne'
  have hsucc : ‖csdError csdBenchFin2Matrix 0 m csdBenchFin2Init (k + 1)‖ =
      (1 / 2 : ℝ) * ‖csdError csdBenchFin2Matrix 0 m csdBenchFin2Init k‖ := by
    rw [csdBenchFin2_norm_csdError hm (k + 1), csdBenchFin2_norm_csdError hm k, pow_succ]
    ring
  rw [hsucc, mul_div_cancel_right₀ _ hden]

/-- Exact $R$-linear convergence with root factor $1 / 2$ for every cycle length $m \ge 1$ on the
`Fin 2` benchmark. -/
theorem csdBenchFin2_convergesRLinearlyWithFactor {m : ℕ} (hm : 1 ≤ m) :
    ConvergesRLinearlyWithFactor
      (cyclicSteepestDescent csdBenchFin2Matrix 0 m csdBenchFin2Init)
      (quadMinimizer csdBenchFin2Matrix 0) (1 / 2) := by
  rw [csdBenchFin2_minimizer]
  have h0 : ‖cyclicSteepestDescent csdBenchFin2Matrix 0 m csdBenchFin2Init 0‖ ≠ 0 := by
    rw [csdBenchFin2_iterate_eq_csdError]
    exact (csdBenchFin2_norm_csdError_pos hm 0).ne'
  refine convergesRLinearlyWithFactor_zero_of_norm_succ_eq_mul (by norm_num) (by norm_num) h0
    fun k ↦ ?_
  rw [csdBenchFin2_iterate_eq_csdError, csdBenchFin2_iterate_eq_csdError,
    csdBenchFin2_norm_csdError hm (k + 1), csdBenchFin2_norm_csdError hm k, pow_succ]
  ring

/-- Exact Ortega–Rheinboldt root-convergence factor $R_1(\{x_k\}, x_*) = 1 / 2$ in `ℝ≥0∞` for
every cycle length $m \ge 1$ on the `Fin 2` benchmark. -/
theorem csdBenchFin2_rootConvergenceFactor {m : ℕ} (hm : 1 ≤ m) :
    rootConvergenceFactor
      (cyclicSteepestDescent csdBenchFin2Matrix 0 m csdBenchFin2Init)
      (quadMinimizer csdBenchFin2Matrix 0) = ENNReal.ofReal (1 / 2) :=
  (csdBenchFin2_convergesRLinearlyWithFactor hm).2.2

/-- Strict $R$-linear convergence $0 < R_1(\{x_k\}, x_*) < 1$ for every cycle length $m \ge 1$ on
the `Fin 2` benchmark. -/
theorem csdBenchFin2_convergesStrictlyRLinearlyTo {m : ℕ} (hm : 1 ≤ m) :
    ConvergesStrictlyRLinearlyTo
      (cyclicSteepestDescent csdBenchFin2Matrix 0 m csdBenchFin2Init)
      (quadMinimizer csdBenchFin2Matrix 0) :=
  (csdBenchFin2_convergesRLinearlyWithFactor hm).convergesStrictlyRLinearlyTo

/-- Failure of $R$-superlinear convergence for every cycle length $m \ge 1$ on the `Fin 2`
benchmark. -/
theorem csdBenchFin2_not_convergesRSuperlinearlyTo {m : ℕ} (hm : 1 ≤ m) :
    ¬ ConvergesRSuperlinearlyTo
      (cyclicSteepestDescent csdBenchFin2Matrix 0 m csdBenchFin2Init)
      (quadMinimizer csdBenchFin2Matrix 0) :=
  (csdBenchFin2_convergesRLinearlyWithFactor hm).not_convergesRSuperlinearlyTo

/-- Packaged two-dimensional nonterminating balanced zigzag benchmark quantified over **every**
integer cycle length $m \ge 1$: for $A = \mathrm{diag}(1, 3)$, $c = 0$, and $x_0 = (1, 1 / 3)^\top$,
$A \succ 0$, $x_* = 0$, $g_0 = (1, 1)^\top$, every cycle and step size equals $1 / 2$, the gradient
and error follow the closed-form geometric zigzag orbits $g_k = 2^{-k}(1, (-1)^k)^\top \ne 0$ and
$x_k = e_k = 2^{-k}(1, (-1)^k / 3)^\top \ne 0$ with $\|e_k\|_2 = (\sqrt{10} / 3)(1 / 2)^k > 0$ and
$\|e_{k+1}\|_2 / \|e_k\|_2 = 1 / 2$, and $\{x_k\}$ converges strictly $R$-linearly to $x_*$ with
exact root factor $1 / 2$ (hence not $R$-superlinearly). -/
theorem fin2_csd_nonterminating_witness :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![(1 : ℝ), 3]
    let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(1 : ℝ), 1 / 3]
    A.PosDef ∧
      quadMinimizer A 0 = 0 ∧
      quadGrad A 0 x₀ = WithLp.toLp 2 ![(1 : ℝ), 1] ∧
      ∀ m : ℕ, 1 ≤ m →
        (∀ ℓ : ℕ, quadExactStepsize A (csdGrad A 0 m x₀ (m * ℓ)) = (1 / 2 : ℝ)) ∧
        (∀ k : ℕ,
          csdStepsize A 0 m x₀ k = (1 / 2 : ℝ) ∧
            csdGrad A 0 m x₀ k =
              ((2 : ℝ) ^ (-(k : ℤ))) • WithLp.toLp 2 ![(1 : ℝ), (-1 : ℝ) ^ k] ∧
            csdGrad A 0 m x₀ k ≠ 0 ∧
            cyclicSteepestDescent A 0 m x₀ k = csdError A 0 m x₀ k ∧
            csdError A 0 m x₀ k =
              ((2 : ℝ) ^ (-(k : ℤ))) • WithLp.toLp 2 ![(1 : ℝ), (-1 : ℝ) ^ k / 3] ∧
            csdError A 0 m x₀ k ≠ 0 ∧
            ‖csdError A 0 m x₀ k‖ = (Real.sqrt 10 / 3) * (1 / 2 : ℝ) ^ k ∧
            0 < ‖csdError A 0 m x₀ k‖ ∧
            ‖csdError A 0 m x₀ (k + 1)‖ / ‖csdError A 0 m x₀ k‖ = (1 / 2 : ℝ)) ∧
        rootConvergenceFactor (cyclicSteepestDescent A 0 m x₀) (quadMinimizer A 0) =
          ENNReal.ofReal (1 / 2) ∧
        ConvergesRLinearlyWithFactor (cyclicSteepestDescent A 0 m x₀) (quadMinimizer A 0)
          (1 / 2) ∧
        ConvergesStrictlyRLinearlyTo (cyclicSteepestDescent A 0 m x₀) (quadMinimizer A 0) ∧
        ¬ ConvergesRSuperlinearlyTo (cyclicSteepestDescent A 0 m x₀) (quadMinimizer A 0) := by
  intro A x₀
  have hAeq : A = csdBenchFin2Matrix := rfl
  have hx0eq : x₀ = csdBenchFin2Init := rfl
  rw [hAeq, hx0eq]
  exact ⟨csdBenchFin2Matrix_posDef, csdBenchFin2_minimizer, csdBenchFin2_grad_zero,
    fun m hm ↦ ⟨csdBenchFin2_cycle_stepsize hm,
      fun k ↦ ⟨csdBenchFin2_csdStepsize hm k, csdBenchFin2_csdGrad hm k,
        csdBenchFin2_csdGrad_ne_zero hm k, csdBenchFin2_iterate_eq_csdError m k,
        csdBenchFin2_csdError hm k, csdBenchFin2_csdError_ne_zero hm k,
        csdBenchFin2_norm_csdError hm k, csdBenchFin2_norm_csdError_pos hm k,
        csdBenchFin2_error_ratio hm k⟩,
      csdBenchFin2_rootConvergenceFactor hm,
      csdBenchFin2_convergesRLinearlyWithFactor hm,
      csdBenchFin2_convergesStrictlyRLinearlyTo hm,
      csdBenchFin2_not_convergesRSuperlinearlyTo hm⟩⟩

end Fin2Benchmark

end Optimization

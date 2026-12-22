module

public import PaperLib.Analysis.ODE.Floquet
public import PaperLib.Dynamics.Interval.Schwarzian
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import TauCeti.Analysis.ODE.DysonSeries

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Hill's Equation, Wronskian Frames, Monodromy Conjugacy, and Density Covariance

This module develops the global Wronskian-normalized frame and monodromy theory of Hill's
second-order linear differential equation $\psi''(x) + L(x) \psi(x) = 0$ on $\mathbb{R}$ under
standard Lean axioms, covering $\mathrm{SL}(2, \mathbb{R})$ Wronskian frames and Maurer–Cartan
evolution, periodic shifts and monodromy conjugacy with the Floquet–Dyson discriminant bridge, and
$(-1/2)$-density diffeomorphism pullback covariance with quasi-periodic monodromy invariance.

## Main declarations

- `ODE.HillBasis`, `ODE.HillBasis.not_both_zero`, `ODE.HillBasis.sum_sq_pos`,
  `ODE.HillBasis.potential_eq`, `ODE.HillBasis.contDiff_potential`.
- `ODE.canonicalHillBasis`, `ODE.wronskianMatrix`, `ODE.hasDerivAt_wronskianMatrix`,
  `ODE.inv_wronskianMatrix_mul_deriv`, `ODE.instMulActionSL2HillBasis`, `ODE.wronskianMatrix_smul`,
  `ODE.eq_smul_iff_eq_wronskianMatrix_mul_inv`, `ODE.existsUnique_smul_eq`.
- `ODE.reconstructedHillPotential`, `ODE.contDiff_reconstructedHillPotential`,
  `ODE.hillBasisOfWronskianOne`, `ODE.periodic_reconstructedHillPotential_of_mulVec`.
- `ODE.HillBasis.shift`, `ODE.wronskianMatrix_shift`, `ODE.HillBasis.monodromyMatrix`,
  `ODE.HillBasis.shift_eq_monodromyMatrix_smul`, `ODE.HillBasis.ψ₁_add_period`,
  `ODE.HillBasis.ψ₂_add_period`, `ODE.wronskianMatrix_add_period`,
  `ODE.HillBasis.shift_eq_smul_iff`, `ODE.forall_wronskianMatrix_add_eq_mul_iff`,
  `ODE.HillBasis.monodromyMatrix_smul`, `ODE.HillBasis.isConj_monodromyMatrix`,
  `ODE.HillBasis.trace_monodromyMatrix_eq`,
  `ODE.inv_wronskianMatrix_zero_mul_eq_conj_monodromyMatrix`,
  `ODE.wronskianMatrix_canonicalHillBasis`, `ODE.monodromyMatrix_canonicalHillBasis`,
  `ODE.HillBasis.trace_monodromyMatrix_eq_hillDiscriminant`.
- `ODE.HillBasis.pullback`, `ODE.HillBasis.pullback_smul`, `ODE.periodic_pullback_potential`,
  `ODE.HillBasis.monodromyMatrix_pullback`, `ODE.freeHillBasis`, `ODE.harmonicHillBasis`,
  `ODE.exists_nonlinear_pullback_monodromy_invariance_witness`.

## References

* Matthias Blau, Donald Ray Youmans, *$\mathrm{SL}(2,\mathbb{R})$ Gauge Theory, Hyperbolic
  Geometry and Virasoro Coadjoint Orbits*, arXiv:2410.01302 (2024) (source licensed under CC BY
  4.0).
-/

public section

open scoped ContDiff Matrix MatrixGroups Matrix.Norms.Operator

namespace ODE

/-! ### 1. Wronskian-Normalized Hill Solution Pairs and `SL(2, ℝ)` Frames -/

/-- A Wronskian-normalized fundamental solution pair $(\psi_1, \psi_2)$ of Hill's second-order
linear differential equation $\psi''(x) + L(x) \psi(x) = 0$ on $\mathbb{R}$ with unit Wronskian
$\psi_1 \psi_2' - \psi_1' \psi_2 = 1$. -/
@[ext] structure HillBasis (L : ℝ → ℝ) where
  /-- First smooth fundamental solution $\psi_1$. -/
  ψ₁ : ℝ → ℝ
  /-- Second smooth fundamental solution $\psi_2$. -/
  ψ₂ : ℝ → ℝ
  /-- Smoothness of $\psi_1$ on $\mathbb{R}$. -/
  contDiff_ψ₁ : ContDiff ℝ ∞ ψ₁
  /-- Smoothness of $\psi_2$ on $\mathbb{R}$. -/
  contDiff_ψ₂ : ContDiff ℝ ∞ ψ₂
  /-- Hill equation $\psi_1''(x) + L(x) \psi_1(x) = 0$ on $\mathbb{R}$. -/
  hill_ψ₁ : ∀ x : ℝ, iteratedDeriv 2 ψ₁ x + L x * ψ₁ x = 0
  /-- Hill equation $\psi_2''(x) + L(x) \psi_2(x) = 0$ on $\mathbb{R}$. -/
  hill_ψ₂ : ∀ x : ℝ, iteratedDeriv 2 ψ₂ x + L x * ψ₂ x = 0
  /-- Unit Wronskian normalization $\psi_1(x) \psi_2'(x) - \psi_1'(x) \psi_2(x) = 1$. -/
  wronskian_eq_one : ∀ x : ℝ, ψ₁ x * deriv ψ₂ x - deriv ψ₁ x * ψ₂ x = 1

private def mkMat2 (a b c d : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j : Fin 2 ↦ match i, j with | 0, 0 => a | 0, 1 => b | 1, 0 => c | 1, 1 => d

@[simp] private lemma mkMat2_zero_zero (a b c d : ℝ) : mkMat2 a b c d 0 0 = a := rfl

@[simp] private lemma mkMat2_zero_one (a b c d : ℝ) : mkMat2 a b c d 0 1 = b := rfl

@[simp] private lemma mkMat2_one_zero (a b c d : ℝ) : mkMat2 a b c d 1 0 = c := rfl

@[simp] private lemma mkMat2_one_one (a b c d : ℝ) : mkMat2 a b c d 1 1 = d := rfl

private lemma contDiff_deriv_of_infty {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (deriv f) := (contDiff_infty_iff_deriv.1 hf).2

private lemma contDiff_iteratedDeriv_of_infty {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (k : ℕ) :
    ContDiff ℝ ∞ (iteratedDeriv k f) := by
  induction k with
  | zero => simpa using hf
  | succ k ih => simpa only [iteratedDeriv_succ] using contDiff_deriv_of_infty ih

private lemma hasDerivAt_of_infty {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (x : ℝ) :
    HasDerivAt f (deriv f x) x := (hf.differentiable (by simp)).differentiableAt.hasDerivAt

private lemma hasDerivAt_deriv_of_infty {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (x : ℝ) :
    HasDerivAt (deriv f) (iteratedDeriv 2 f x) x := by
  simpa only [iteratedDeriv_succ, iteratedDeriv_zero] using
    hasDerivAt_of_infty (contDiff_deriv_of_infty hf) x

private lemma hasDerivAt_iteratedDeriv_of_infty {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (k : ℕ)
    (x : ℝ) : HasDerivAt (iteratedDeriv k f) (iteratedDeriv (k + 1) f x) x := by
  rw [iteratedDeriv_succ]; exact hasDerivAt_of_infty (contDiff_iteratedDeriv_of_infty hf k) x

/-- The components of a `HillBasis` never vanish simultaneously. -/
theorem HillBasis.not_both_zero {L : ℝ → ℝ} (Ψ : HillBasis L) (x : ℝ) :
    Ψ.ψ₁ x ≠ 0 ∨ Ψ.ψ₂ x ≠ 0 := by
  by_contra! h
  have hw := Ψ.wronskian_eq_one x
  rw [h.1, h.2] at hw
  norm_num at hw

/-- Strict positivity of the squared radial amplitude $\psi_1(x)^2 + \psi_2(x)^2$ of any
`HillBasis`. -/
theorem HillBasis.sum_sq_pos {L : ℝ → ℝ} (Ψ : HillBasis L) (x : ℝ) :
    0 < Ψ.ψ₁ x ^ 2 + Ψ.ψ₂ x ^ 2 := by
  rcases Ψ.not_both_zero x with h1 | h2
  · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h1) (sq_nonneg _)
  · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero h2)

private lemma HillBasis.hasDerivAt_deriv_ψ₁ {L : ℝ → ℝ} (Ψ : HillBasis L) (x : ℝ) :
    HasDerivAt (deriv Ψ.ψ₁) (-L x * Ψ.ψ₁ x) x :=
  (hasDerivAt_deriv_of_infty Ψ.contDiff_ψ₁ x).congr_deriv (by linarith [Ψ.hill_ψ₁ x])

private lemma HillBasis.hasDerivAt_deriv_ψ₂ {L : ℝ → ℝ} (Ψ : HillBasis L) (x : ℝ) :
    HasDerivAt (deriv Ψ.ψ₂) (-L x * Ψ.ψ₂ x) x :=
  (hasDerivAt_deriv_of_infty Ψ.contDiff_ψ₂ x).congr_deriv (by linarith [Ψ.hill_ψ₂ x])

/-- Division-free polynomial recovery of the Hill potential $L$ from any `HillBasis L`:
$L = \psi_1' \psi_2'' - \psi_1'' \psi_2'$. -/
theorem HillBasis.potential_eq {L : ℝ → ℝ} (Ψ : HillBasis L) (x : ℝ) :
    L x = deriv Ψ.ψ₁ x * iteratedDeriv 2 Ψ.ψ₂ x - iteratedDeriv 2 Ψ.ψ₁ x * deriv Ψ.ψ₂ x := by
  linear_combination
    -L x * Ψ.wronskian_eq_one x - deriv Ψ.ψ₁ x * Ψ.hill_ψ₂ x + deriv Ψ.ψ₂ x * Ψ.hill_ψ₁ x

/-- Existence of a `HillBasis L` forces the potential $L$ to be smooth ($C^\infty$). -/
theorem HillBasis.contDiff_potential {L : ℝ → ℝ} (Ψ : HillBasis L) : ContDiff ℝ ∞ L := by
  rw [funext Ψ.potential_eq]
  exact ((contDiff_deriv_of_infty Ψ.contDiff_ψ₁).mul
    (contDiff_iteratedDeriv_of_infty Ψ.contDiff_ψ₂ 2)).sub
    ((contDiff_iteratedDeriv_of_infty Ψ.contDiff_ψ₁ 2).mul
      (contDiff_deriv_of_infty Ψ.contDiff_ψ₂))

private noncomputable def matrixEntryCLM {m n : Type*} [Fintype m] [Fintype n] (i : m) (j : n) :
    Matrix m n ℝ →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    ((LinearMap.proj (R := ℝ) (φ := fun _ : n ↦ ℝ) j).comp
      (LinearMap.proj (R := ℝ) (φ := fun _ : m ↦ n → ℝ) i))

private lemma contDiff_hillCompanionMatrix {L : ℝ → ℝ} (hL : ContDiff ℝ ∞ L) :
    ContDiff ℝ ∞ (Matrix.hillCompanionMatrix L) := by
  have hfun : Matrix.hillCompanionMatrix L = fun x ↦
      L x • mkMat2 0 0 (-1) 0 + mkMat2 0 1 0 0 := by
    ext x i j; fin_cases i <;> fin_cases j <;> simp
  rw [hfun]
  exact (hL.smul contDiff_const).add contDiff_const

private lemma contDiff_dysonSeriesLeft_infty {L : ℝ → ℝ} (hL : ContDiff ℝ ∞ L) :
    ContDiff ℝ ∞ (TauCeti.dysonSeriesLeft (Matrix.hillCompanionMatrix L)) := by
  rw [contDiff_infty]
  intro n
  exact (TauCeti.contDiff_dysonSeriesLeft
    ((contDiff_hillCompanionMatrix hL).of_le (by simp))).of_le (by norm_cast; exact Nat.le_succ n)

private lemma hasDerivAt_dyson_hill_entry {L : ℝ → ℝ} (hL : ContDiff ℝ ∞ L) (i j : Fin 2)
    (x : ℝ) :
    HasDerivAt (fun s ↦ TauCeti.dysonSeriesLeft (Matrix.hillCompanionMatrix L) s i j)
      ((Matrix.hillCompanionMatrix L x *
        TauCeti.dysonSeriesLeft (Matrix.hillCompanionMatrix L) x) i j) x :=
  (matrixEntryCLM i j).hasFDerivAt.comp_hasDerivAt x
    (TauCeti.hasDerivAt_dysonSeriesLeft (Matrix.continuous_hillCompanionMatrix hL.continuous) x)

private lemma hasDerivAt_mkMat2 {a b c d : ℝ → ℝ} {a' b' c' d' : ℝ} {x : ℝ}
    (ha : HasDerivAt a a' x) (hb : HasDerivAt b b' x)
    (hc : HasDerivAt c c' x) (hd : HasDerivAt d d' x) :
    HasDerivAt (fun s ↦ mkMat2 (a s) (b s) (c s) (d s)) (mkMat2 a' b' c' d') x := by
  have hfun : (fun s ↦ mkMat2 (a s) (b s) (c s) (d s)) = fun s ↦
      (a s • mkMat2 1 0 0 0 + b s • mkMat2 0 1 0 0) +
      (c s • mkMat2 0 0 1 0 + d s • mkMat2 0 0 0 1) := by
    ext s i j; fin_cases i <;> fin_cases j <;> simp
  rw [hfun]
  refine (((ha.smul_const _).fun_add (hb.smul_const _)).fun_add
    ((hc.smul_const _).fun_add (hd.smul_const _))).congr_deriv ?_
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- The canonical fundamental `HillBasis L` of a smooth Hill potential $L$, anchored at $x = 0$
with $(\psi_1(0), \psi_1'(0)) = (1, 0)$ and $(\psi_2(0), \psi_2'(0)) = (0, 1)$, constructed from
`TauCeti.dysonSeriesLeft (Matrix.hillCompanionMatrix L)`. -/
noncomputable def canonicalHillBasis (L : ℝ → ℝ) (hL : ContDiff ℝ ∞ L) : HillBasis L := by
  have hU_smooth := contDiff_dysonSeriesLeft_infty hL
  have hA_cont := Matrix.continuous_hillCompanionMatrix hL.continuous
  have hsmooth : ∀ i j : Fin 2,
      ContDiff ℝ ∞ (fun x ↦ TauCeti.dysonSeriesLeft (Matrix.hillCompanionMatrix L) x i j) :=
    fun i j ↦ (matrixEntryCLM i j).contDiff.comp hU_smooth
  have hd0 : ∀ (j : Fin 2) (x : ℝ),
      deriv (fun s ↦ TauCeti.dysonSeriesLeft (Matrix.hillCompanionMatrix L) s 0 j) x =
        TauCeti.dysonSeriesLeft (Matrix.hillCompanionMatrix L) x 1 j := fun j x ↦ by
    rw [(hasDerivAt_dyson_hill_entry hL 0 j x).deriv]; simp [Matrix.mul_apply]
  have hd1 : ∀ (j : Fin 2) (x : ℝ),
      deriv (fun s ↦ TauCeti.dysonSeriesLeft (Matrix.hillCompanionMatrix L) s 1 j) x =
        -L x * TauCeti.dysonSeriesLeft (Matrix.hillCompanionMatrix L) x 0 j := fun j x ↦ by
    rw [(hasDerivAt_dyson_hill_entry hL 1 j x).deriv]; simp [Matrix.mul_apply]
  refine ⟨fun x ↦ TauCeti.dysonSeriesLeft (Matrix.hillCompanionMatrix L) x 0 0,
    fun x ↦ TauCeti.dysonSeriesLeft (Matrix.hillCompanionMatrix L) x 0 1,
    hsmooth 0 0, hsmooth 0 1, fun x ↦ ?_, fun x ↦ ?_, fun x ↦ ?_⟩
  · simp only [iteratedDeriv_succ, iteratedDeriv_zero, funext (hd0 0), hd1 0]; ring
  · simp only [iteratedDeriv_succ, iteratedDeriv_zero, funext (hd0 1), hd1 1]; ring
  · rw [hd0 1 x, hd0 0 x]
    have hdet : (TauCeti.dysonSeriesLeft (Matrix.hillCompanionMatrix L) x).det = 1 :=
      TauCeti.det_dysonSeriesLeft_eq_one_of_integral_trace_eq_zero hA_cont (by simp)
    rw [Matrix.det_fin_two] at hdet; linarith

@[simp, grind =] theorem canonicalHillBasis_ψ₁_apply (L : ℝ → ℝ) (hL : ContDiff ℝ ∞ L) (x : ℝ) :
    (canonicalHillBasis L hL).ψ₁ x =
      TauCeti.dysonSeriesLeft (Matrix.hillCompanionMatrix L) x 0 0 := by rfl

@[simp, grind =] theorem canonicalHillBasis_ψ₂_apply (L : ℝ → ℝ) (hL : ContDiff ℝ ∞ L) (x : ℝ) :
    (canonicalHillBasis L hL).ψ₂ x =
      TauCeti.dysonSeriesLeft (Matrix.hillCompanionMatrix L) x 0 1 := by rfl

@[simp] theorem deriv_canonicalHillBasis_ψ₁ (L : ℝ → ℝ) (hL : ContDiff ℝ ∞ L) (x : ℝ) :
    deriv (canonicalHillBasis L hL).ψ₁ x =
      TauCeti.dysonSeriesLeft (Matrix.hillCompanionMatrix L) x 1 0 := by
  have hfun : (canonicalHillBasis L hL).ψ₁ =
      fun s ↦ TauCeti.dysonSeriesLeft (Matrix.hillCompanionMatrix L) s 0 0 := rfl
  rw [hfun, (hasDerivAt_dyson_hill_entry hL 0 0 x).deriv]; simp [Matrix.mul_apply]

@[simp] theorem deriv_canonicalHillBasis_ψ₂ (L : ℝ → ℝ) (hL : ContDiff ℝ ∞ L) (x : ℝ) :
    deriv (canonicalHillBasis L hL).ψ₂ x =
      TauCeti.dysonSeriesLeft (Matrix.hillCompanionMatrix L) x 1 1 := by
  have hfun : (canonicalHillBasis L hL).ψ₂ =
      fun s ↦ TauCeti.dysonSeriesLeft (Matrix.hillCompanionMatrix L) s 0 1 := rfl
  rw [hfun, (hasDerivAt_dyson_hill_entry hL 0 1 x).deriv]; simp [Matrix.mul_apply]

theorem canonicalHillBasis_ψ₁_zero (L : ℝ → ℝ) (hL : ContDiff ℝ ∞ L) :
    (canonicalHillBasis L hL).ψ₁ 0 = 1 := by simp

theorem canonicalHillBasis_ψ₂_zero (L : ℝ → ℝ) (hL : ContDiff ℝ ∞ L) :
    (canonicalHillBasis L hL).ψ₂ 0 = 0 := by simp

theorem deriv_canonicalHillBasis_ψ₁_zero (L : ℝ → ℝ) (hL : ContDiff ℝ ∞ L) :
    deriv (canonicalHillBasis L hL).ψ₁ 0 = 0 := by simp

theorem deriv_canonicalHillBasis_ψ₂_zero (L : ℝ → ℝ) (hL : ContDiff ℝ ∞ L) :
    deriv (canonicalHillBasis L hL).ψ₂ 0 = 1 := by simp

/-- The $\mathrm{SL}(2, \mathbb{R})$ Wronskian frame matrix
$\begin{pmatrix} \psi_1(x) & \psi_1'(x) \\ \psi_2(x) & \psi_2'(x) \end{pmatrix}$ associated with a
`HillBasis` $\Psi$ at $x \in \mathbb{R}$. -/
noncomputable def wronskianMatrix {L : ℝ → ℝ} (Ψ : HillBasis L) (x : ℝ) : SL(2, ℝ) :=
  ⟨Matrix.of fun i j : Fin 2 ↦ match i, j with
    | 0, 0 => Ψ.ψ₁ x | 0, 1 => deriv Ψ.ψ₁ x | 1, 0 => Ψ.ψ₂ x | 1, 1 => deriv Ψ.ψ₂ x, by
    rw [Matrix.det_fin_two]; simpa [mul_comm] using Ψ.wronskian_eq_one x⟩

/-- Unfolded matrix representation of `ODE.wronskianMatrix`. -/
theorem wronskianMatrix_coe_def {L : ℝ → ℝ} (Ψ : HillBasis L) (x : ℝ) :
    (wronskianMatrix Ψ x : Matrix (Fin 2) (Fin 2) ℝ) =
      Matrix.of fun i j : Fin 2 ↦ match i, j with
        | 0, 0 => Ψ.ψ₁ x | 0, 1 => deriv Ψ.ψ₁ x | 1, 0 => Ψ.ψ₂ x | 1, 1 => deriv Ψ.ψ₂ x := by rfl

@[simp, grind =] theorem wronskianMatrix_zero_zero {L : ℝ → ℝ} (Ψ : HillBasis L) (x : ℝ) :
    wronskianMatrix Ψ x 0 0 = Ψ.ψ₁ x := by rfl

@[simp, grind =] theorem wronskianMatrix_zero_one {L : ℝ → ℝ} (Ψ : HillBasis L) (x : ℝ) :
    wronskianMatrix Ψ x 0 1 = deriv Ψ.ψ₁ x := by rfl

@[simp, grind =] theorem wronskianMatrix_one_zero {L : ℝ → ℝ} (Ψ : HillBasis L) (x : ℝ) :
    wronskianMatrix Ψ x 1 0 = Ψ.ψ₂ x := by rfl

@[simp, grind =] theorem wronskianMatrix_one_one {L : ℝ → ℝ} (Ψ : HillBasis L) (x : ℝ) :
    wronskianMatrix Ψ x 1 1 = deriv Ψ.ψ₂ x := by rfl

@[simp] theorem wronskianMatrix_canonicalHillBasis_zero (L : ℝ → ℝ) (hL : ContDiff ℝ ∞ L) :
    wronskianMatrix (canonicalHillBasis L hL) 0 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Pointwise right-linear matrix differential equation satisfied by `ODE.wronskianMatrix`. -/
theorem hasDerivAt_wronskianMatrix {L : ℝ → ℝ} (Ψ : HillBasis L) (x : ℝ) :
    HasDerivAt (fun s ↦ (wronskianMatrix Ψ s : Matrix (Fin 2) (Fin 2) ℝ))
      ((wronskianMatrix Ψ x : Matrix (Fin 2) (Fin 2) ℝ) *
        Matrix.of fun i j : Fin 2 ↦ match i, j with
          | 0, 0 => 0 | 0, 1 => -L x | 1, 0 => 1 | 1, 1 => 0) x := by
  refine (hasDerivAt_mkMat2
    (hasDerivAt_of_infty Ψ.contDiff_ψ₁ x) (Ψ.hasDerivAt_deriv_ψ₁ x)
    (hasDerivAt_of_infty Ψ.contDiff_ψ₂ x) (Ψ.hasDerivAt_deriv_ψ₂ x)).congr_deriv ?_
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, mul_comm]

/-- **Maurer–Cartan ODE identity for the Hill Wronskian matrix.** For every `Ψ : HillBasis L` and
`x : ℝ`, $W(x)^{-1} W'(x) = \begin{pmatrix} 0 & -L(x) \\ 1 & 0 \end{pmatrix}$. -/
theorem inv_wronskianMatrix_mul_deriv {L : ℝ → ℝ} (Ψ : HillBasis L) (x : ℝ) :
    (wronskianMatrix Ψ x : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ *
      deriv (fun s ↦ (wronskianMatrix Ψ s : Matrix (Fin 2) (Fin 2) ℝ)) x =
      Matrix.of fun i j : Fin 2 ↦ match i, j with
        | 0, 0 => 0 | 0, 1 => -L x | 1, 0 => 1 | 1, 1 => 0 := by
  have hd : deriv (fun s ↦ (wronskianMatrix Ψ s : Matrix (Fin 2) (Fin 2) ℝ)) x =
      (wronskianMatrix Ψ x : Matrix (Fin 2) (Fin 2) ℝ) *
        Matrix.of fun i j : Fin 2 ↦ match i, j with
          | 0, 0 => 0 | 0, 1 => -L x | 1, 0 => 1 | 1, 1 => 0 :=
    (hasDerivAt_wronskianMatrix Ψ x).deriv
  have hdet : IsUnit ((wronskianMatrix Ψ x : Matrix (Fin 2) (Fin 2) ℝ).det) := by
    rw [Matrix.SpecialLinearGroup.det_coe]; exact isUnit_one
  rw [hd, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mul]; rfl

private lemma sl2_det_fin_two (S : SL(2, ℝ)) : S 0 0 * S 1 1 - S 0 1 * S 1 0 = 1 := by
  have h := Matrix.SpecialLinearGroup.det_coe S
  rwa [Matrix.det_fin_two] at h

private def sl2InvExplicit (A : SL(2, ℝ)) : SL(2, ℝ) :=
  ⟨mkMat2 (A 1 1) (-A 0 1) (-A 1 0) (A 0 0), by
    rw [Matrix.det_fin_two]; simpa [mul_comm] using sl2_det_fin_two A⟩

private lemma sl2_inv_eq_sl2InvExplicit (A : SL(2, ℝ)) : A⁻¹ = sl2InvExplicit A := by
  refine inv_eq_of_mul_eq_one_right ?_
  ext i j
  change ((A : Matrix (Fin 2) (Fin 2) ℝ) * (sl2InvExplicit A : Matrix (Fin 2) (Fin 2) ℝ)) i j =
    (1 : Matrix (Fin 2) (Fin 2) ℝ) i j
  fin_cases i <;> fin_cases j <;>
    · rw [Matrix.mul_apply, Fin.sum_univ_two]
      dsimp [sl2InvExplicit, mkMat2, Matrix.one_apply]
      linarith [sl2_det_fin_two A]

private lemma deriv_linear_comb {f g : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (a b x : ℝ) : deriv (fun s ↦ a * f s + b * g s) x = a * deriv f x + b * deriv g x :=
  (((hasDerivAt_of_infty hf x).const_mul a).fun_add
    ((hasDerivAt_of_infty hg x).const_mul b)).deriv

private lemma iteratedDeriv_two_linear_comb {f g : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hg : ContDiff ℝ ∞ g) (a b x : ℝ) :
    iteratedDeriv 2 (fun s ↦ a * f s + b * g s) x =
      a * iteratedDeriv 2 f x + b * iteratedDeriv 2 g x := by
  rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_zero,
    funext (deriv_linear_comb hf hg a b)]
  exact (((hasDerivAt_deriv_of_infty hf x).const_mul a).fun_add
    ((hasDerivAt_deriv_of_infty hg x).const_mul b)).deriv

/-- Left action of $\mathrm{SL}(2, \mathbb{R})$ on Wronskian-normalized Hill solution pairs
`HillBasis L` by linear combination of $(\psi_1, \psi_2)$. -/
noncomputable instance instMulActionSL2HillBasis (L : ℝ → ℝ) :
    MulAction SL(2, ℝ) (HillBasis L) where
  smul S Ψ :=
    { ψ₁ := fun x ↦ S 0 0 * Ψ.ψ₁ x + S 0 1 * Ψ.ψ₂ x
      ψ₂ := fun x ↦ S 1 0 * Ψ.ψ₁ x + S 1 1 * Ψ.ψ₂ x
      contDiff_ψ₁ := (contDiff_const.mul Ψ.contDiff_ψ₁).add (contDiff_const.mul Ψ.contDiff_ψ₂)
      contDiff_ψ₂ := (contDiff_const.mul Ψ.contDiff_ψ₁).add (contDiff_const.mul Ψ.contDiff_ψ₂)
      hill_ψ₁ := fun x ↦ by
        rw [iteratedDeriv_two_linear_comb Ψ.contDiff_ψ₁ Ψ.contDiff_ψ₂]
        linear_combination S 0 0 * Ψ.hill_ψ₁ x + S 0 1 * Ψ.hill_ψ₂ x
      hill_ψ₂ := fun x ↦ by
        rw [iteratedDeriv_two_linear_comb Ψ.contDiff_ψ₁ Ψ.contDiff_ψ₂]
        linear_combination S 1 0 * Ψ.hill_ψ₁ x + S 1 1 * Ψ.hill_ψ₂ x
      wronskian_eq_one := fun x ↦ by
        rw [deriv_linear_comb Ψ.contDiff_ψ₁ Ψ.contDiff_ψ₂,
          deriv_linear_comb Ψ.contDiff_ψ₁ Ψ.contDiff_ψ₂]
        linear_combination
          (S 0 0 * S 1 1 - S 0 1 * S 1 0) * Ψ.wronskian_eq_one x + sl2_det_fin_two S }
  one_smul Ψ := HillBasis.ext
    (funext fun x ↦ by
      change (1 : SL(2, ℝ)) 0 0 * Ψ.ψ₁ x + (1 : SL(2, ℝ)) 0 1 * Ψ.ψ₂ x = Ψ.ψ₁ x
      have h00 : (1 : SL(2, ℝ)) 0 0 = 1 := rfl
      have h01 : (1 : SL(2, ℝ)) 0 1 = 0 := rfl
      rw [h00, h01]; ring)
    (funext fun x ↦ by
      change (1 : SL(2, ℝ)) 1 0 * Ψ.ψ₁ x + (1 : SL(2, ℝ)) 1 1 * Ψ.ψ₂ x = Ψ.ψ₂ x
      have h10 : (1 : SL(2, ℝ)) 1 0 = 0 := rfl
      have h11 : (1 : SL(2, ℝ)) 1 1 = 1 := rfl
      rw [h10, h11]; ring)
  mul_smul S T Ψ := by
    have hmul : ∀ i j : Fin 2, (S * T) i j = S i 0 * T 0 j + S i 1 * T 1 j := fun i j ↦ by
      change ((S : Matrix (Fin 2) (Fin 2) ℝ) * (T : Matrix (Fin 2) (Fin 2) ℝ)) i j = _
      simp [Matrix.mul_apply, Fin.sum_univ_two]
    exact HillBasis.ext
      (funext fun x ↦ by
        change (S * T) 0 0 * Ψ.ψ₁ x + (S * T) 0 1 * Ψ.ψ₂ x =
          S 0 0 * (T 0 0 * Ψ.ψ₁ x + T 0 1 * Ψ.ψ₂ x) + S 0 1 * (T 1 0 * Ψ.ψ₁ x + T 1 1 * Ψ.ψ₂ x)
        rw [hmul, hmul]; ring)
      (funext fun x ↦ by
        change (S * T) 1 0 * Ψ.ψ₁ x + (S * T) 1 1 * Ψ.ψ₂ x =
          S 1 0 * (T 0 0 * Ψ.ψ₁ x + T 0 1 * Ψ.ψ₂ x) + S 1 1 * (T 1 0 * Ψ.ψ₁ x + T 1 1 * Ψ.ψ₂ x)
        rw [hmul, hmul]; ring)

@[simp, grind =] theorem smul_ψ₁ {L : ℝ → ℝ} (S : SL(2, ℝ)) (Ψ : HillBasis L) (x : ℝ) :
    (S • Ψ).ψ₁ x = S 0 0 * Ψ.ψ₁ x + S 0 1 * Ψ.ψ₂ x := by rfl

@[simp, grind =] theorem smul_ψ₂ {L : ℝ → ℝ} (S : SL(2, ℝ)) (Ψ : HillBasis L) (x : ℝ) :
    (S • Ψ).ψ₂ x = S 1 0 * Ψ.ψ₁ x + S 1 1 * Ψ.ψ₂ x := by rfl

@[simp, grind =] theorem wronskianMatrix_smul {L : ℝ → ℝ} (S : SL(2, ℝ)) (Ψ : HillBasis L)
    (x : ℝ) : wronskianMatrix (S • Ψ) x = S * wronskianMatrix Ψ x := by
  have hd1 : deriv (S • Ψ).ψ₁ x = S 0 0 * deriv Ψ.ψ₁ x + S 0 1 * deriv Ψ.ψ₂ x :=
    deriv_linear_comb Ψ.contDiff_ψ₁ Ψ.contDiff_ψ₂ _ _ x
  have hd2 : deriv (S • Ψ).ψ₂ x = S 1 0 * deriv Ψ.ψ₁ x + S 1 1 * deriv Ψ.ψ₂ x :=
    deriv_linear_comb Ψ.contDiff_ψ₁ Ψ.contDiff_ψ₂ _ _ x
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, hd1,
    hd2]

private lemma wronskianMatrix_mul_inv_eq_zero_at {L : ℝ → ℝ} (Ψ Φ : HillBasis L) (x : ℝ) :
    wronskianMatrix Φ x * (wronskianMatrix Ψ x)⁻¹ =
      wronskianMatrix Φ 0 * (wronskianMatrix Ψ 0)⁻¹ := by
  have hconst {a b c d : ℝ → ℝ}
      (hd : ∀ s, HasDerivAt (fun u ↦ a u * b u + c u * d u) 0 s) :
      a x * b x + c x * d x = a 0 * b 0 + c 0 * d 0 :=
    is_const_of_deriv_eq_zero (fun s ↦ (hd s).differentiableAt) (fun s ↦ (hd s).deriv) x 0
  have h00 := hconst fun s ↦ (((hasDerivAt_of_infty Φ.contDiff_ψ₁ s).fun_mul
    (Ψ.hasDerivAt_deriv_ψ₂ s)).fun_add
    ((Φ.hasDerivAt_deriv_ψ₁ s).fun_mul (hasDerivAt_of_infty Ψ.contDiff_ψ₂ s).fun_neg)).congr_deriv
    (by ring)
  have h01 := hconst fun s ↦ (((hasDerivAt_of_infty Φ.contDiff_ψ₁ s).fun_mul
    (Ψ.hasDerivAt_deriv_ψ₁ s).fun_neg).fun_add
    ((Φ.hasDerivAt_deriv_ψ₁ s).fun_mul (hasDerivAt_of_infty Ψ.contDiff_ψ₁ s))).congr_deriv (by ring)
  have h10 := hconst fun s ↦ (((hasDerivAt_of_infty Φ.contDiff_ψ₂ s).fun_mul
    (Ψ.hasDerivAt_deriv_ψ₂ s)).fun_add
    ((Φ.hasDerivAt_deriv_ψ₂ s).fun_mul (hasDerivAt_of_infty Ψ.contDiff_ψ₂ s).fun_neg)).congr_deriv
    (by ring)
  have h11 := hconst fun s ↦ (((hasDerivAt_of_infty Φ.contDiff_ψ₂ s).fun_mul
    (Ψ.hasDerivAt_deriv_ψ₁ s).fun_neg).fun_add
    ((Φ.hasDerivAt_deriv_ψ₂ s).fun_mul (hasDerivAt_of_infty Ψ.contDiff_ψ₁ s))).congr_deriv (by ring)
  rw [sl2_inv_eq_sl2InvExplicit, sl2_inv_eq_sl2InvExplicit]
  ext i j
  change ((wronskianMatrix Φ x : Matrix (Fin 2) (Fin 2) ℝ) *
      (sl2InvExplicit (wronskianMatrix Ψ x) : Matrix (Fin 2) (Fin 2) ℝ)) i j =
    ((wronskianMatrix Φ 0 : Matrix (Fin 2) (Fin 2) ℝ) *
      (sl2InvExplicit (wronskianMatrix Ψ 0) : Matrix (Fin 2) (Fin 2) ℝ)) i j
  fin_cases i <;> fin_cases j <;>
    · rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two]
      dsimp [sl2InvExplicit, mkMat2, wronskianMatrix]
      linarith

/-- **Simple transitivity of the $\mathrm{SL}(2, \mathbb{R})$ action on `HillBasis L` (iff form).**
For any two frames $\Psi, \Phi : \mathrm{HillBasis}\, L$ and $S \in \mathrm{SL}(2, \mathbb{R})$,
$\Phi = S \bullet \Psi$ holds if and only if $S = W_\Phi(0) W_\Psi(0)^{-1}$. -/
theorem eq_smul_iff_eq_wronskianMatrix_mul_inv {L : ℝ → ℝ} (Ψ Φ : HillBasis L) (S : SL(2, ℝ)) :
    Φ = S • Ψ ↔ S = wronskianMatrix Φ 0 * (wronskianMatrix Ψ 0)⁻¹ := by
  constructor
  · rintro rfl; rw [wronskianMatrix_smul, mul_inv_cancel_right]
  · rintro rfl
    have hW : ∀ x, wronskianMatrix Φ x =
        wronskianMatrix ((wronskianMatrix Φ 0 * (wronskianMatrix Ψ 0)⁻¹) • Ψ) x := fun x ↦ by
      rw [wronskianMatrix_smul, ← wronskianMatrix_mul_inv_eq_zero_at Ψ Φ x, inv_mul_cancel_right]
    ext x
    · exact congrArg (fun M : SL(2, ℝ) ↦ M 0 0) (hW x)
    · exact congrArg (fun M : SL(2, ℝ) ↦ M 1 0) (hW x)

/-- **Free and transitive $\mathrm{SL}(2, \mathbb{R})$ torsor property of `HillBasis L`.** For any
two Wronskian-normalized Hill solution pairs $\Psi, \Phi : \mathrm{HillBasis}\, L$, there exists a
unique $S \in \mathrm{SL}(2, \mathbb{R})$ such that $\Phi = S \bullet \Psi$. -/
theorem existsUnique_smul_eq {L : ℝ → ℝ} (Ψ Φ : HillBasis L) :
    ∃! S : SL(2, ℝ), Φ = S • Ψ :=
  ⟨wronskianMatrix Φ 0 * (wronskianMatrix Ψ 0)⁻¹,
    (eq_smul_iff_eq_wronskianMatrix_mul_inv Ψ Φ _).2 rfl,
    fun _ hS ↦ (eq_smul_iff_eq_wronskianMatrix_mul_inv Ψ Φ _).1 hS⟩

/-- The reconstructed Hill potential $L(x) = \psi_1'(x) \psi_2''(x) - \psi_1''(x) \psi_2'(x)$
associated with a smooth planar curve $(\psi_1, \psi_2)$. -/
noncomputable def reconstructedHillPotential (ψ₁ ψ₂ : ℝ → ℝ) (x : ℝ) : ℝ :=
  deriv ψ₁ x * iteratedDeriv 2 ψ₂ x - iteratedDeriv 2 ψ₁ x * deriv ψ₂ x

/-- Unfolded formula for `ODE.reconstructedHillPotential`. -/
theorem reconstructedHillPotential_def (ψ₁ ψ₂ : ℝ → ℝ) :
    reconstructedHillPotential ψ₁ ψ₂ =
      fun x ↦ deriv ψ₁ x * iteratedDeriv 2 ψ₂ x - iteratedDeriv 2 ψ₁ x * deriv ψ₂ x := by rfl

@[simp, grind =] theorem reconstructedHillPotential_apply (ψ₁ ψ₂ : ℝ → ℝ) (x : ℝ) :
    reconstructedHillPotential ψ₁ ψ₂ x =
      deriv ψ₁ x * iteratedDeriv 2 ψ₂ x - iteratedDeriv 2 ψ₁ x * deriv ψ₂ x := by rfl

/-- Smoothness of `ODE.reconstructedHillPotential` for smooth $(\psi_1, \psi_2)$. -/
theorem contDiff_reconstructedHillPotential {ψ₁ ψ₂ : ℝ → ℝ}
    (hψ₁ : ContDiff ℝ ∞ ψ₁) (hψ₂ : ContDiff ℝ ∞ ψ₂) :
    ContDiff ℝ ∞ (reconstructedHillPotential ψ₁ ψ₂) :=
  ((contDiff_deriv_of_infty hψ₁).mul (contDiff_iteratedDeriv_of_infty hψ₂ 2)).sub
    ((contDiff_iteratedDeriv_of_infty hψ₁ 2).mul (contDiff_deriv_of_infty hψ₂))

/-- **Inverse Hill potential reconstruction from any unit-Wronskian smooth curve.** Any pair of
smooth functions $\psi_1, \psi_2 : \mathbb{R} \to \mathbb{R}$ satisfying
$\psi_1 \psi_2' - \psi_1' \psi_2 = 1$ forms a `HillBasis` for
`reconstructedHillPotential ψ₁ ψ₂`. -/
def hillBasisOfWronskianOne {ψ₁ ψ₂ : ℝ → ℝ} (hψ₁ : ContDiff ℝ ∞ ψ₁) (hψ₂ : ContDiff ℝ ∞ ψ₂)
    (hw : ∀ x : ℝ, ψ₁ x * deriv ψ₂ x - deriv ψ₁ x * ψ₂ x = 1) :
    HillBasis (reconstructedHillPotential ψ₁ ψ₂) := by
  have hw_deriv : ∀ x : ℝ, ψ₁ x * iteratedDeriv 2 ψ₂ x - iteratedDeriv 2 ψ₁ x * ψ₂ x = 0 :=
    fun x ↦ by
      have hd := (((hasDerivAt_of_infty hψ₁ x).fun_mul (hasDerivAt_deriv_of_infty hψ₂ x)).fun_sub
        ((hasDerivAt_deriv_of_infty hψ₁ x).fun_mul (hasDerivAt_of_infty hψ₂ x))).deriv
      rw [funext hw, deriv_const] at hd; linarith
  refine ⟨ψ₁, ψ₂, hψ₁, hψ₂, fun x ↦ ?_, fun x ↦ ?_, hw⟩
  · simp only [reconstructedHillPotential_apply]
    linear_combination -iteratedDeriv 2 ψ₁ x * hw x + deriv ψ₁ x * hw_deriv x
  · simp only [reconstructedHillPotential_apply]
    linear_combination -iteratedDeriv 2 ψ₂ x * hw x + deriv ψ₂ x * hw_deriv x

@[simp, grind =] theorem hillBasisOfWronskianOne_ψ₁ {ψ₁ ψ₂ : ℝ → ℝ} (hψ₁ : ContDiff ℝ ∞ ψ₁)
    (hψ₂ : ContDiff ℝ ∞ ψ₂) (hw : ∀ x : ℝ, ψ₁ x * deriv ψ₂ x - deriv ψ₁ x * ψ₂ x = 1) :
    (hillBasisOfWronskianOne hψ₁ hψ₂ hw).ψ₁ = ψ₁ := by rfl

@[simp, grind =] theorem hillBasisOfWronskianOne_ψ₂ {ψ₁ ψ₂ : ℝ → ℝ} (hψ₁ : ContDiff ℝ ∞ ψ₁)
    (hψ₂ : ContDiff ℝ ∞ ψ₂) (hw : ∀ x : ℝ, ψ₁ x * deriv ψ₂ x - deriv ψ₁ x * ψ₂ x = 1) :
    (hillBasisOfWronskianOne hψ₁ hψ₂ hw).ψ₂ = ψ₂ := by rfl

private lemma deriv_comp_add_const_of_infty {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (T x : ℝ) :
    deriv (fun s ↦ f (s + T)) x = deriv f (x + T) :=
  ((hasDerivAt_of_infty hf (x + T)).comp_add_const x T).deriv

private lemma iteratedDeriv_two_comp_add_const_of_infty {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (T x : ℝ) : iteratedDeriv 2 (fun s ↦ f (s + T)) x = iteratedDeriv 2 f (x + T) := by
  rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_zero,
    funext (deriv_comp_add_const_of_infty hf T)]
  exact ((hasDerivAt_deriv_of_infty hf (x + T)).comp_add_const x T).deriv

/-- **Periodicity of the reconstructed Hill potential under $\mathrm{SL}(2, \mathbb{R})$ monodromy
twisted shift.** If $(\psi_1, \psi_2)(x + T) = M (\psi_1, \psi_2)(x)$, then
`reconstructedHillPotential ψ₁ ψ₂` is $T$-periodic. -/
theorem periodic_reconstructedHillPotential_of_mulVec {ψ₁ ψ₂ : ℝ → ℝ}
    (hψ₁ : ContDiff ℝ ∞ ψ₁) (hψ₂ : ContDiff ℝ ∞ ψ₂) (M : SL(2, ℝ)) (T : ℝ)
    (hshift : ∀ x : ℝ, ![ψ₁ (x + T), ψ₂ (x + T)] =
      (M : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ ![ψ₁ x, ψ₂ x]) :
    Function.Periodic (reconstructedHillPotential ψ₁ ψ₂) T := by
  intro x
  have hs1 : ∀ s : ℝ, ψ₁ (s + T) = M 0 0 * ψ₁ s + M 0 1 * ψ₂ s := fun s ↦ by
    simpa [Matrix.mulVec, dotProduct] using congrFun (hshift s) 0
  have hs2 : ∀ s : ℝ, ψ₂ (s + T) = M 1 0 * ψ₁ s + M 1 1 * ψ₂ s := fun s ↦ by
    simpa [Matrix.mulVec, dotProduct] using congrFun (hshift s) 1
  have hd1 : deriv ψ₁ (x + T) = M 0 0 * deriv ψ₁ x + M 0 1 * deriv ψ₂ x := by
    rw [← deriv_comp_add_const_of_infty hψ₁ T x, funext hs1, deriv_linear_comb hψ₁ hψ₂]
  have hd2 : deriv ψ₂ (x + T) = M 1 0 * deriv ψ₁ x + M 1 1 * deriv ψ₂ x := by
    rw [← deriv_comp_add_const_of_infty hψ₂ T x, funext hs2, deriv_linear_comb hψ₁ hψ₂]
  have hdd1 : iteratedDeriv 2 ψ₁ (x + T) =
      M 0 0 * iteratedDeriv 2 ψ₁ x + M 0 1 * iteratedDeriv 2 ψ₂ x := by
    rw [← iteratedDeriv_two_comp_add_const_of_infty hψ₁ T x, funext hs1,
      iteratedDeriv_two_linear_comb hψ₁ hψ₂]
  have hdd2 : iteratedDeriv 2 ψ₂ (x + T) =
      M 1 0 * iteratedDeriv 2 ψ₁ x + M 1 1 * iteratedDeriv 2 ψ₂ x := by
    rw [← iteratedDeriv_two_comp_add_const_of_infty hψ₂ T x, funext hs2,
      iteratedDeriv_two_linear_comb hψ₁ hψ₂]
  simp only [reconstructedHillPotential_apply, hd1, hd2, hdd1, hdd2]
  linear_combination
    (deriv ψ₁ x * iteratedDeriv 2 ψ₂ x - iteratedDeriv 2 ψ₁ x * deriv ψ₂ x) * sl2_det_fin_two M

/-! ### 2. Periodic Shift, Monodromy Matrix, and Floquet–Dyson Bridge -/

/-- Periodic translation of a `HillBasis L` by a period $T$ of the potential $L$, sending
$(\psi_1(x), \psi_2(x))$ to $(\psi_1(x + T), \psi_2(x + T))$. -/
def HillBasis.shift {L : ℝ → ℝ} (Ψ : HillBasis L) {T : ℝ} (hper : Function.Periodic L T) :
    HillBasis L where
  ψ₁ x := Ψ.ψ₁ (x + T)
  ψ₂ x := Ψ.ψ₂ (x + T)
  contDiff_ψ₁ := Ψ.contDiff_ψ₁.comp (contDiff_id.add contDiff_const)
  contDiff_ψ₂ := Ψ.contDiff_ψ₂.comp (contDiff_id.add contDiff_const)
  hill_ψ₁ x := by
    rw [iteratedDeriv_two_comp_add_const_of_infty Ψ.contDiff_ψ₁ T x, ← hper x]
    exact Ψ.hill_ψ₁ (x + T)
  hill_ψ₂ x := by
    rw [iteratedDeriv_two_comp_add_const_of_infty Ψ.contDiff_ψ₂ T x, ← hper x]
    exact Ψ.hill_ψ₂ (x + T)
  wronskian_eq_one x := by
    rw [deriv_comp_add_const_of_infty Ψ.contDiff_ψ₁ T x,
      deriv_comp_add_const_of_infty Ψ.contDiff_ψ₂ T x]
    exact Ψ.wronskian_eq_one (x + T)

@[simp, grind =] theorem HillBasis.shift_ψ₁ {L : ℝ → ℝ} (Ψ : HillBasis L) {T : ℝ}
    (hper : Function.Periodic L T) (x : ℝ) : (Ψ.shift hper).ψ₁ x = Ψ.ψ₁ (x + T) := by rfl

@[simp, grind =] theorem HillBasis.shift_ψ₂ {L : ℝ → ℝ} (Ψ : HillBasis L) {T : ℝ}
    (hper : Function.Periodic L T) (x : ℝ) : (Ψ.shift hper).ψ₂ x = Ψ.ψ₂ (x + T) := by rfl

/-- The Wronskian frame matrix of a shifted Hill basis is the shifted Wronskian frame matrix. -/
@[simp, grind =] theorem wronskianMatrix_shift {L : ℝ → ℝ} (Ψ : HillBasis L) {T : ℝ}
    (hper : Function.Periodic L T) (x : ℝ) :
    wronskianMatrix (Ψ.shift hper) x = wronskianMatrix Ψ (x + T) := by
  have hd1 : deriv (Ψ.shift hper).ψ₁ x = deriv Ψ.ψ₁ (x + T) :=
    deriv_comp_add_const_of_infty Ψ.contDiff_ψ₁ T x
  have hd2 : deriv (Ψ.shift hper).ψ₂ x = deriv Ψ.ψ₂ (x + T) :=
    deriv_comp_add_const_of_infty Ψ.contDiff_ψ₂ T x
  ext i j; fin_cases i <;> fin_cases j <;> simp [hd1, hd2]

/-- The $\mathrm{SL}(2, \mathbb{R})$ monodromy matrix $M_\Psi(T) = W_\Psi(T) W_\Psi(0)^{-1}$. -/
noncomputable def HillBasis.monodromyMatrix {L : ℝ → ℝ} (Ψ : HillBasis L) (T : ℝ) : SL(2, ℝ) :=
  wronskianMatrix Ψ T * (wronskianMatrix Ψ 0)⁻¹

/-- Unfolded formula for `ODE.HillBasis.monodromyMatrix`. -/
theorem HillBasis.monodromyMatrix_def {L : ℝ → ℝ} (Ψ : HillBasis L) (T : ℝ) :
    Ψ.monodromyMatrix T = wronskianMatrix Ψ T * (wronskianMatrix Ψ 0)⁻¹ := by rfl

@[simp] theorem HillBasis.monodromyMatrix_zero {L : ℝ → ℝ} (Ψ : HillBasis L) :
    Ψ.monodromyMatrix 0 = 1 := mul_inv_cancel (wronskianMatrix Ψ 0)

/-- For $T$-periodic $L$, translating $\Psi$ by $T$ equals `Ψ.monodromyMatrix T • Ψ`. -/
theorem HillBasis.shift_eq_monodromyMatrix_smul {L : ℝ → ℝ} (Ψ : HillBasis L) {T : ℝ}
    (hper : Function.Periodic L T) : Ψ.shift hper = Ψ.monodromyMatrix T • Ψ := by
  rw [eq_smul_iff_eq_wronskianMatrix_mul_inv, wronskianMatrix_shift, zero_add,
    HillBasis.monodromyMatrix_def]

/-- Period-$T$ shift law for $\psi_1$ of a `HillBasis` of a $T$-periodic potential. -/
theorem HillBasis.ψ₁_add_period {L : ℝ → ℝ} (Ψ : HillBasis L) {T : ℝ}
    (hper : Function.Periodic L T) (x : ℝ) :
    Ψ.ψ₁ (x + T) = Ψ.monodromyMatrix T 0 0 * Ψ.ψ₁ x + Ψ.monodromyMatrix T 0 1 * Ψ.ψ₂ x := by
  rw [← Ψ.shift_ψ₁ hper, Ψ.shift_eq_monodromyMatrix_smul hper, smul_ψ₁]

/-- Period-$T$ shift law for $\psi_2$ of a `HillBasis` of a $T$-periodic potential. -/
theorem HillBasis.ψ₂_add_period {L : ℝ → ℝ} (Ψ : HillBasis L) {T : ℝ}
    (hper : Function.Periodic L T) (x : ℝ) :
    Ψ.ψ₂ (x + T) = Ψ.monodromyMatrix T 1 0 * Ψ.ψ₁ x + Ψ.monodromyMatrix T 1 1 * Ψ.ψ₂ x := by
  rw [← Ψ.shift_ψ₂ hper, Ψ.shift_eq_monodromyMatrix_smul hper, smul_ψ₂]

/-- Period-$T$ left-equivariance of `ODE.wronskianMatrix` for a $T$-periodic Hill potential. -/
theorem wronskianMatrix_add_period {L : ℝ → ℝ} (Ψ : HillBasis L) {T : ℝ}
    (hper : Function.Periodic L T) (x : ℝ) :
    wronskianMatrix Ψ (x + T) = Ψ.monodromyMatrix T * wronskianMatrix Ψ x := by
  rw [← wronskianMatrix_shift Ψ hper x, Ψ.shift_eq_monodromyMatrix_smul hper, wronskianMatrix_smul]

/-- Uniqueness of the monodromy matrix characterizing `Ψ.shift hper = M • Ψ`. -/
theorem HillBasis.shift_eq_smul_iff {L : ℝ → ℝ} (Ψ : HillBasis L) {T : ℝ}
    (hper : Function.Periodic L T) (M : SL(2, ℝ)) :
    Ψ.shift hper = M • Ψ ↔ M = Ψ.monodromyMatrix T := by
  rw [eq_smul_iff_eq_wronskianMatrix_mul_inv, wronskianMatrix_shift, zero_add,
    HillBasis.monodromyMatrix_def]

/-- Uniqueness of the monodromy matrix characterizing global period-$T$ Wronskian translation. -/
theorem forall_wronskianMatrix_add_eq_mul_iff {L : ℝ → ℝ} (Ψ : HillBasis L) {T : ℝ}
    (hper : Function.Periodic L T) (M : SL(2, ℝ)) :
    (∀ x : ℝ, wronskianMatrix Ψ (x + T) = M * wronskianMatrix Ψ x) ↔ M = Ψ.monodromyMatrix T := by
  refine ⟨fun h ↦ ?_, fun h x ↦ h ▸ wronskianMatrix_add_period Ψ hper x⟩
  have h0 := h 0; rw [zero_add] at h0; rw [HillBasis.monodromyMatrix_def, h0, mul_inv_cancel_right]

/-- Change-of-basis conjugation of `ODE.HillBasis.monodromyMatrix`. -/
@[simp] theorem HillBasis.monodromyMatrix_smul {L : ℝ → ℝ} (S : SL(2, ℝ)) (Ψ : HillBasis L)
    (T : ℝ) : (S • Ψ).monodromyMatrix T = S * Ψ.monodromyMatrix T * S⁻¹ := by
  simp only [HillBasis.monodromyMatrix_def, wronskianMatrix_smul, mul_inv_rev, mul_assoc]

/-- Conjugacy of `(S • Ψ).monodromyMatrix T` and `Ψ.monodromyMatrix T` in $\mathrm{SL}(2,
\mathbb{R})$. -/
theorem HillBasis.isConj_monodromyMatrix_smul {L : ℝ → ℝ} (Ψ : HillBasis L) (S : SL(2, ℝ))
    (T : ℝ) : IsConj ((S • Ψ).monodromyMatrix T) (Ψ.monodromyMatrix T) :=
  (isConj_iff.2 ⟨S, (HillBasis.monodromyMatrix_smul S Ψ T).symm⟩).symm

/-- Monodromy matrices of any two `HillBasis L` frames are conjugate in $\mathrm{SL}(2,
\mathbb{R})$. -/
theorem HillBasis.isConj_monodromyMatrix {L : ℝ → ℝ} (Φ Ψ : HillBasis L) (T : ℝ) :
    IsConj (Φ.monodromyMatrix T) (Ψ.monodromyMatrix T) := by
  obtain ⟨S, rfl, -⟩ := existsUnique_smul_eq Ψ Φ; exact Ψ.isConj_monodromyMatrix_smul S T

/-- Frame-independence of the monodromy trace across all `HillBasis L`. -/
theorem HillBasis.trace_monodromyMatrix_eq {L : ℝ → ℝ} (Φ Ψ : HillBasis L) (T : ℝ) :
    (Φ.monodromyMatrix T : Matrix (Fin 2) (Fin 2) ℝ).trace =
      (Ψ.monodromyMatrix T : Matrix (Fin 2) (Fin 2) ℝ).trace := by
  obtain ⟨S, rfl, -⟩ := existsUnique_smul_eq Ψ Φ
  have hinv : ((S⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) * (S : Matrix (Fin 2) (Fin 2) ℝ) =
      1 := by
    rw [← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel, Matrix.SpecialLinearGroup.coe_one]
  rw [HillBasis.monodromyMatrix_smul, Matrix.SpecialLinearGroup.coe_mul,
    Matrix.SpecialLinearGroup.coe_mul, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hinv,
    Matrix.one_mul]

/-- Gauge/holonomy conjugation bridge between the right-linear Maurer–Cartan transport
$W_\Psi(0)^{-1} W_\Psi(T)$ and the left frame-shift monodromy matrix $M_\Psi(T)$. -/
theorem inv_wronskianMatrix_zero_mul_eq_conj_monodromyMatrix {L : ℝ → ℝ} (Ψ : HillBasis L)
    (T : ℝ) : (wronskianMatrix Ψ 0)⁻¹ * wronskianMatrix Ψ T =
      (wronskianMatrix Ψ 0)⁻¹ * Ψ.monodromyMatrix T * wronskianMatrix Ψ 0 := by
  simp [HillBasis.monodromyMatrix_def, mul_assoc]

/-- The Wronskian frame matrix of `ODE.canonicalHillBasis L hL` is the transpose of the Dyson
propagator `TauCeti.dysonSeriesLeft (Matrix.hillCompanionMatrix L)`. -/
theorem wronskianMatrix_canonicalHillBasis (L : ℝ → ℝ) (hL : ContDiff ℝ ∞ L) (x : ℝ) :
    (wronskianMatrix (canonicalHillBasis L hL) x : Matrix (Fin 2) (Fin 2) ℝ) =
      (TauCeti.dysonSeriesLeft (Matrix.hillCompanionMatrix L) x)ᵀ := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- The monodromy matrix of `ODE.canonicalHillBasis L hL` at $T$ coincides with the transpose of
the companion-system Dyson monodromy `TauCeti.dysonSeriesLeft (Matrix.hillCompanionMatrix L) T`. -/
theorem monodromyMatrix_canonicalHillBasis (L : ℝ → ℝ) (hL : ContDiff ℝ ∞ L) (T : ℝ) :
    ((canonicalHillBasis L hL).monodromyMatrix T : Matrix (Fin 2) (Fin 2) ℝ) =
      (TauCeti.dysonSeriesLeft (Matrix.hillCompanionMatrix L) T)ᵀ := by
  rw [HillBasis.monodromyMatrix_def, wronskianMatrix_canonicalHillBasis_zero, inv_one, mul_one,
    wronskianMatrix_canonicalHillBasis]

/-- **Hill Discriminant Trace Identity.** For every `Ψ : HillBasis L` and $T \in \mathbb{R}$, the
trace of `Ψ.monodromyMatrix T` equals the Floquet–Hill discriminant
`TauCeti.hillDiscriminant (Matrix.hillCompanionMatrix L) T`. -/
theorem HillBasis.trace_monodromyMatrix_eq_hillDiscriminant {L : ℝ → ℝ} (Ψ : HillBasis L)
    (T : ℝ) : (Ψ.monodromyMatrix T : Matrix (Fin 2) (Fin 2) ℝ).trace =
      TauCeti.hillDiscriminant (Matrix.hillCompanionMatrix L) T := by
  rw [HillBasis.trace_monodromyMatrix_eq Ψ (canonicalHillBasis L Ψ.contDiff_potential) T,
    monodromyMatrix_canonicalHillBasis, Matrix.trace_transpose, TauCeti.hillDiscriminant_def]

/-! ### 3. `(-1/2)`-Density Pullback Covariance, Monodromy Invariance, and Witnesses -/

private lemma contDiff_sqrt_deriv {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hf' : ∀ x : ℝ, 0 < deriv f x) : ContDiff ℝ ∞ (fun x ↦ Real.sqrt (deriv f x)) :=
  contDiff_iff_contDiffAt.2 fun x ↦ (contDiff_deriv_of_infty hf).contDiffAt.sqrt (hf' x).ne'

private lemma hasDerivAt_sqrt_deriv {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hf' : ∀ x : ℝ, 0 < deriv f x) (x : ℝ) :
    HasDerivAt (fun s ↦ Real.sqrt (deriv f s))
      (iteratedDeriv 2 f x / (2 * Real.sqrt (deriv f x))) x :=
  (hasDerivAt_deriv_of_infty hf x).sqrt (hf' x).ne'

private lemma hasDerivAt_densityPullback {ψ f : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hf : ContDiff ℝ ∞ f) (hf' : ∀ x : ℝ, 0 < deriv f x) (x : ℝ) :
    HasDerivAt (fun s ↦ ψ (f s) / Real.sqrt (deriv f s))
      (deriv ψ (f x) * Real.sqrt (deriv f x) -
        ψ (f x) * iteratedDeriv 2 f x / (2 * Real.sqrt (deriv f x) ^ 3)) x := by
  have hnum : HasDerivAt (fun s ↦ ψ (f s)) (deriv ψ (f x) * deriv f x) x :=
    (hasDerivAt_of_infty hψ (f x)).comp x (hasDerivAt_of_infty hf x)
  have hs_pos : 0 < Real.sqrt (deriv f x) := Real.sqrt_pos.2 (hf' x)
  refine (hnum.fun_div (hasDerivAt_sqrt_deriv hf hf' x) hs_pos.ne').congr_deriv ?_
  have hs_sq : Real.sqrt (deriv f x) ^ 2 = deriv f x := Real.sq_sqrt (hf' x).le
  set s := Real.sqrt (deriv f x)
  have hs_ne : s ≠ 0 := hs_pos.ne'
  rw [← hs_sq]; field_simp

private lemma deriv_densityPullback {ψ f : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hf : ContDiff ℝ ∞ f) (hf' : ∀ x : ℝ, 0 < deriv f x) (x : ℝ) :
    deriv (fun s ↦ ψ (f s) / Real.sqrt (deriv f s)) x =
      deriv ψ (f x) * Real.sqrt (deriv f x) -
        ψ (f x) * iteratedDeriv 2 f x / (2 * Real.sqrt (deriv f x) ^ 3) :=
  (hasDerivAt_densityPullback hψ hf hf' x).deriv

private lemma iteratedDeriv_two_densityPullback_hill {L ψ f : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hhill : ∀ y : ℝ, iteratedDeriv 2 ψ y + L y * ψ y = 0)
    (hf : ContDiff ℝ ∞ f) (hf' : ∀ x : ℝ, 0 < deriv f x) (x : ℝ) :
    iteratedDeriv 2 (fun s ↦ ψ (f s) / Real.sqrt (deriv f s)) x +
      (deriv f x ^ 2 * L (f x) + (1 / 2 : ℝ) * Dynamics.schwarzian f x) *
        (ψ (f x) / Real.sqrt (deriv f x)) = 0 := by
  have hs_pos : 0 < Real.sqrt (deriv f x) := Real.sqrt_pos.2 (hf' x)
  have hψ'' : iteratedDeriv 2 ψ (f x) = -L (f x) * ψ (f x) := by linarith [hhill (f x)]
  have hd_ψ' : HasDerivAt (fun s ↦ deriv ψ (f s)) (iteratedDeriv 2 ψ (f x) * deriv f x) x :=
    (hasDerivAt_deriv_of_infty hψ (f x)).comp x (hasDerivAt_of_infty hf x)
  have hd_ψ : HasDerivAt (fun s ↦ ψ (f s)) (deriv ψ (f x) * deriv f x) x :=
    (hasDerivAt_of_infty hψ (f x)).comp x (hasDerivAt_of_infty hf x)
  have hd_term1 := hd_ψ'.fun_mul (hasDerivAt_sqrt_deriv hf hf' x)
  have hd_num2 := hd_ψ.fun_mul (hasDerivAt_iteratedDeriv_of_infty hf 2 x)
  have hd_den2 := ((hasDerivAt_sqrt_deriv hf hf' x).fun_pow 3).const_mul 2
  have hden2_ne : 2 * Real.sqrt (deriv f x) ^ 3 ≠ 0 := by positivity
  have hd_all := hd_term1.fun_sub (hd_num2.fun_div hd_den2 hden2_ne)
  rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_zero,
    funext (deriv_densityPullback hψ hf hf'), hd_all.deriv, Dynamics.schwarzian_def, hψ'']
  have hs_sq : Real.sqrt (deriv f x) ^ 2 = deriv f x := Real.sq_sqrt (hf' x).le
  set s := Real.sqrt (deriv f x)
  have hs_ne : s ≠ 0 := hs_pos.ne'
  rw [← hs_sq]; field_simp; ring

/-- **$(-1/2)$-density diffeomorphism pullback of a `HillBasis`.** Given `Ψ : HillBasis L` and a
smooth strictly increasing map $f : \mathbb{R} \to \mathbb{R}$ ($f' > 0$), pulling back $\Psi$ as
a $(-1/2)$-density $(\psi_1 \circ f, \psi_2 \circ f) / \sqrt{f'}$ produces a `HillBasis` for the
covariant Hill potential $f'(x)^2 L(f(x)) + \tfrac{1}{2} S(f)(x)$. -/
noncomputable def HillBasis.pullback {L : ℝ → ℝ} (Ψ : HillBasis L) {f : ℝ → ℝ}
    (hf : ContDiff ℝ ∞ f) (hf' : ∀ x : ℝ, 0 < deriv f x) :
    HillBasis (fun x ↦ deriv f x ^ 2 * L (f x) + (1 / 2 : ℝ) * Dynamics.schwarzian f x) where
  ψ₁ x := Ψ.ψ₁ (f x) / Real.sqrt (deriv f x)
  ψ₂ x := Ψ.ψ₂ (f x) / Real.sqrt (deriv f x)
  contDiff_ψ₁ := (Ψ.contDiff_ψ₁.comp hf).div (contDiff_sqrt_deriv hf hf') fun x ↦
    (Real.sqrt_pos.2 (hf' x)).ne'
  contDiff_ψ₂ := (Ψ.contDiff_ψ₂.comp hf).div (contDiff_sqrt_deriv hf hf') fun x ↦
    (Real.sqrt_pos.2 (hf' x)).ne'
  hill_ψ₁ x := iteratedDeriv_two_densityPullback_hill Ψ.contDiff_ψ₁ Ψ.hill_ψ₁ hf hf' x
  hill_ψ₂ x := iteratedDeriv_two_densityPullback_hill Ψ.contDiff_ψ₂ Ψ.hill_ψ₂ hf hf' x
  wronskian_eq_one x := by
    have hs_ne : Real.sqrt (deriv f x) ≠ 0 := (Real.sqrt_pos.2 (hf' x)).ne'
    rw [deriv_densityPullback Ψ.contDiff_ψ₁ hf hf' x,
      deriv_densityPullback Ψ.contDiff_ψ₂ hf hf' x]
    refine Eq.trans ?_ (Ψ.wronskian_eq_one (f x))
    field_simp; ring

@[simp, grind =] theorem HillBasis.pullback_ψ₁ {L : ℝ → ℝ} (Ψ : HillBasis L) {f : ℝ → ℝ}
    (hf : ContDiff ℝ ∞ f) (hf' : ∀ x : ℝ, 0 < deriv f x) (x : ℝ) :
    (Ψ.pullback hf hf').ψ₁ x = Ψ.ψ₁ (f x) / Real.sqrt (deriv f x) := by rfl

@[simp, grind =] theorem HillBasis.pullback_ψ₂ {L : ℝ → ℝ} (Ψ : HillBasis L) {f : ℝ → ℝ}
    (hf : ContDiff ℝ ∞ f) (hf' : ∀ x : ℝ, 0 < deriv f x) (x : ℝ) :
    (Ψ.pullback hf hf').ψ₂ x = Ψ.ψ₂ (f x) / Real.sqrt (deriv f x) := by rfl

/-- $\mathrm{SL}(2, \mathbb{R})$ equivariance of `ODE.HillBasis.pullback`. -/
@[simp] theorem HillBasis.pullback_smul {L : ℝ → ℝ} (S : SL(2, ℝ)) (Ψ : HillBasis L) {f : ℝ → ℝ}
    (hf : ContDiff ℝ ∞ f) (hf' : ∀ x : ℝ, 0 < deriv f x) :
    (S • Ψ).pullback hf hf' = S • Ψ.pullback hf hf' := by
  ext x <;> · simp only [HillBasis.pullback_ψ₁, HillBasis.pullback_ψ₂, smul_ψ₁, smul_ψ₂]; ring

private lemma deriv_periodic_of_quasiPeriodic {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) {T : ℝ}
    (hf_per : ∀ x : ℝ, f (x + T) = f x + T) : Function.Periodic (deriv f) T := fun x ↦ by
  rw [← deriv_comp_add_const_of_infty hf T x, funext hf_per,
    ((hasDerivAt_of_infty hf x).add_const T).deriv]

/-- Periodicity of the pulled-back Hill potential $f'(x)^2 L(f(x)) + \tfrac{1}{2} S(f)(x)$ when
$L$ is $T$-periodic and $f$ is a smooth quasi-periodic lift satisfying $f(x + T) = f(x) + T$. -/
theorem periodic_pullback_potential {L : ℝ → ℝ} {T : ℝ} (hperL : Function.Periodic L T)
    {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hf_per : ∀ x : ℝ, f (x + T) = f x + T) :
    Function.Periodic (fun x ↦ deriv f x ^ 2 * L (f x) + (1 / 2 : ℝ) * Dynamics.schwarzian f x)
      T := by
  have hd1 := deriv_periodic_of_quasiPeriodic hf hf_per
  have hd2 : Function.Periodic (iteratedDeriv 2 f) T := fun x ↦ by
    simp only [iteratedDeriv_succ, iteratedDeriv_zero]
    rw [← deriv_comp_add_const_of_infty (contDiff_deriv_of_infty hf) T x, funext hd1]
  have hd3 : Function.Periodic (iteratedDeriv 3 f) T := fun x ↦ by
    rw [iteratedDeriv_succ, ← deriv_comp_add_const_of_infty
      (contDiff_iteratedDeriv_of_infty hf 2) T x, funext hd2, ← iteratedDeriv_succ]
  intro x; dsimp only
  rw [hd1 x, hf_per x, hperL (f x), Dynamics.schwarzian_def, Dynamics.schwarzian_def,
    hd1 x, hd2 x, hd3 x]

/-- **Monodromy invariance under quasi-periodic diffeomorphism lifts.** If $L$ is $T$-periodic and
$f : \mathbb{R} \to \mathbb{R}$ is smooth with $f' > 0$ and $f(x + T) = f(x) + T$ for all $x$,
then `(Ψ.pullback hf hf').monodromyMatrix T = Ψ.monodromyMatrix T`. -/
theorem HillBasis.monodromyMatrix_pullback {L : ℝ → ℝ} (Ψ : HillBasis L) {T : ℝ}
    (hperL : Function.Periodic L T) {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hf' : ∀ x : ℝ, 0 < deriv f x) (hf_per : ∀ x : ℝ, f (x + T) = f x + T) :
    (Ψ.pullback hf hf').monodromyMatrix T = Ψ.monodromyMatrix T := by
  have hper_pull := periodic_pullback_potential hperL hf hf_per
  have hd1 := deriv_periodic_of_quasiPeriodic hf hf_per
  symm
  rw [← (Ψ.pullback hf hf').shift_eq_smul_iff hper_pull]
  ext x
  · simp only [HillBasis.shift_ψ₁, smul_ψ₁, HillBasis.pullback_ψ₁, HillBasis.pullback_ψ₂,
      hf_per x, hd1 x, Ψ.ψ₁_add_period hperL (f x)]; ring
  · simp only [HillBasis.shift_ψ₂, smul_ψ₂, HillBasis.pullback_ψ₁, HillBasis.pullback_ψ₂,
      hf_per x, hd1 x, Ψ.ψ₂_add_period hperL (f x)]; ring

/-! #### Explicit Parabolic, Elliptic, and Nonlinear Quasi-Periodic Witnesses -/

/-- The canonical free-particle `HillBasis` $(\psi_1(x), \psi_2(x)) = (1, x)$ for $L \equiv 0$. -/
def freeHillBasis : HillBasis (fun _ ↦ 0) where
  ψ₁ _ := 1
  ψ₂ x := x
  contDiff_ψ₁ := contDiff_const
  contDiff_ψ₂ := contDiff_id
  hill_ψ₁ _ := by simp [iteratedDeriv_succ]
  hill_ψ₂ _ := by simp [iteratedDeriv_succ]
  wronskian_eq_one _ := by simp

@[simp, grind =] theorem freeHillBasis_ψ₁ (x : ℝ) : freeHillBasis.ψ₁ x = 1 := by rfl

@[simp, grind =] theorem freeHillBasis_ψ₂ (x : ℝ) : freeHillBasis.ψ₂ x = x := by rfl

/-- Explicit parabolic Jordan-block entries of `freeHillBasis.monodromyMatrix T`. -/
theorem monodromyMatrix_freeHillBasis_apply (T : ℝ) :
    freeHillBasis.monodromyMatrix T 0 0 = 1 ∧ freeHillBasis.monodromyMatrix T 0 1 = 0 ∧
      freeHillBasis.monodromyMatrix T 1 0 = T ∧ freeHillBasis.monodromyMatrix T 1 1 = 1 := by
  have hf1 : freeHillBasis.ψ₁ = fun _ ↦ 1 := rfl
  have hf2 : freeHillBasis.ψ₂ = fun x ↦ x := rfl
  have hw0 : wronskianMatrix freeHillBasis 0 = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [hf1, hf2]
  rw [HillBasis.monodromyMatrix_def, hw0, inv_one, mul_one]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [hf1, hf2]

/-- For $T \neq 0$, `freeHillBasis.monodromyMatrix T` is a non-identity parabolic matrix. -/
theorem monodromyMatrix_freeHillBasis_ne_one {T : ℝ} (hT : T ≠ 0) :
    freeHillBasis.monodromyMatrix T ≠ 1 := by
  intro h
  have h10 := congrArg (fun M : SL(2, ℝ) ↦ M 1 0) h
  rw [(monodromyMatrix_freeHillBasis_apply T).2.2.1] at h10
  exact hT h10

/-- The canonical harmonic-oscillator `HillBasis` $(\cos x, \sin x)$ for $L \equiv 1$. -/
noncomputable def harmonicHillBasis : HillBasis (fun _ ↦ 1) where
  ψ₁ := Real.cos
  ψ₂ := Real.sin
  contDiff_ψ₁ := Real.contDiff_cos
  contDiff_ψ₂ := Real.contDiff_sin
  hill_ψ₁ _ := by simp [iteratedDeriv_succ]
  hill_ψ₂ _ := by simp [iteratedDeriv_succ]
  wronskian_eq_one x := by
    rw [Real.deriv_cos, Real.deriv_sin]; linear_combination Real.cos_sq_add_sin_sq x

@[simp, grind =] theorem harmonicHillBasis_ψ₁ (x : ℝ) :
    harmonicHillBasis.ψ₁ x = Real.cos x := by rfl

@[simp, grind =] theorem harmonicHillBasis_ψ₂ (x : ℝ) :
    harmonicHillBasis.ψ₂ x = Real.sin x := by rfl

/-- The monodromy trace of `harmonicHillBasis` at period $T$ equals $2 \cos T$. -/
theorem trace_monodromyMatrix_harmonicHillBasis (T : ℝ) :
    (harmonicHillBasis.monodromyMatrix T : Matrix (Fin 2) (Fin 2) ℝ).trace = 2 * Real.cos T := by
  have hh1 : harmonicHillBasis.ψ₁ = Real.cos := rfl
  have hh2 : harmonicHillBasis.ψ₂ = Real.sin := rfl
  have hw0 : wronskianMatrix harmonicHillBasis 0 = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [hh1, hh2]
  rw [HillBasis.monodromyMatrix_def, hw0, inv_one, mul_one, Matrix.trace_fin_two]
  change Real.cos T + deriv Real.sin T = 2 * Real.cos T
  rw [Real.deriv_sin]; ring

/-- At $T = \pi / 2$, `harmonicHillBasis.monodromyMatrix (π / 2)` is a non-identity elliptic
element of $\mathrm{SL}(2, \mathbb{R})$ with vanishing trace. -/
theorem monodromyMatrix_harmonicHillBasis_pi_div_two_ne_one :
    harmonicHillBasis.monodromyMatrix (Real.pi / 2) ≠ 1 ∧
      (harmonicHillBasis.monodromyMatrix (Real.pi / 2) : Matrix (Fin 2) (Fin 2) ℝ).trace = 0 := by
  have htr : (harmonicHillBasis.monodromyMatrix (Real.pi / 2) : Matrix (Fin 2) (Fin 2) ℝ).trace =
      0 := by rw [trace_monodromyMatrix_harmonicHillBasis, Real.cos_pi_div_two, mul_zero]
  refine ⟨fun h ↦ ?_, htr⟩
  rw [h, Matrix.SpecialLinearGroup.coe_one, Matrix.trace_one, Fintype.card_fin] at htr
  norm_num at htr

/-- **Joint non-vacuity witness for nonlinear quasi-periodic pullback monodromy invariance.**
The nonlinear diffeomorphism $f(x) = x + \tfrac{1}{2} \sin x$ satisfies $f \in C^\infty$,
$f' > 0$, $f'(0) \neq 1$, and $f(x + 2\pi) = f(x) + 2\pi$, and pulling back `freeHillBasis` along
$f$ preserves its non-identity monodromy matrix at $T = 2\pi$. -/
theorem exists_nonlinear_pullback_monodromy_invariance_witness :
    ∃ (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f) (hf' : ∀ x : ℝ, 0 < deriv f x),
      (∀ x : ℝ, f (x + 2 * Real.pi) = f x + 2 * Real.pi) ∧ deriv f 0 ≠ 1 ∧
        (freeHillBasis.pullback hf hf').monodromyMatrix (2 * Real.pi) =
          freeHillBasis.monodromyMatrix (2 * Real.pi) ∧
        (freeHillBasis.pullback hf hf').monodromyMatrix (2 * Real.pi) ≠ 1 := by
  let f : ℝ → ℝ := fun x ↦ x + (1 / 2 : ℝ) * Real.sin x
  have hf : ContDiff ℝ ∞ f := contDiff_id.add (contDiff_const.mul Real.contDiff_sin)
  have hf_deriv : ∀ x : ℝ, deriv f x = 1 + (1 / 2 : ℝ) * Real.cos x := fun x ↦
    ((hasDerivAt_id x).add ((Real.hasDerivAt_sin x).const_mul (1 / 2 : ℝ))).deriv
  have hf' : ∀ x : ℝ, 0 < deriv f x := fun x ↦ by
    rw [hf_deriv x]; linarith [Real.neg_one_le_cos x]
  have hf_per : ∀ x : ℝ, f (x + 2 * Real.pi) = f x + 2 * Real.pi := fun x ↦ by
    simp only [f, Real.sin_add_two_pi]; ring
  have hmon := freeHillBasis.monodromyMatrix_pullback (fun _ ↦ rfl) hf hf' hf_per
  refine ⟨f, hf, hf', hf_per, ?_, hmon, ?_⟩
  · rw [hf_deriv 0, Real.cos_zero]; norm_num
  · rw [hmon]; exact monodromyMatrix_freeHillBasis_ne_one (by positivity)

end ODE

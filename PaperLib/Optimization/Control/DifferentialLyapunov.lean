/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Matrix.Normed
public import TauCeti.Analysis.ODE.DysonSeries

import TauCeti.Analysis.Matrix.Normed

/-!
# Differential Lyapunov Equations on Finite Real Matrices

Existence, uniqueness, symmetry preservation, positive-definiteness preservation, and
dual inverse-Riccati dynamics for time-varying continuous-time differential Lyapunov equations
$$\dot{X}(t) = A(t) X(t) + X(t) A(t)^\top + D(t), \qquad X(0) = X_0,$$
on canonical real square matrices `Matrix ι ι ℝ` equipped with the operator norm
(`Matrix.Norms.Operator`), using the left and right Dyson series propagators from
`TauCeti.Analysis.ODE.DysonSeries`. All results in this module are proved unconditionally
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

- `PaperLib.Matrix.diffLyapunovSol`: variation-of-constants solution
  $\Phi(t)\bigl(X_0 + \int_0^t \Psi(s) D(s) \Psi(s)^\top\,ds\bigr)\Phi(t)^\top$, where
  `Φ(t) = TauCeti.dysonSeriesLeft A t` and `Ψ(s) = TauCeti.dysonSeries (-A) s`.

## Main results

- `PaperLib.Matrix.diffLyapunovSol_zero`: evaluation at `t = 0` yields `X₀`.
- `PaperLib.Matrix.continuous_diffLyapunovSol`, `PaperLib.Matrix.hasDerivAt_diffLyapunovSol`,
  `PaperLib.Matrix.eq_diffLyapunovSol`: continuity, global ODE satisfaction, and uniqueness of the
  solution for continuous coefficients `A` and `D`.
- `PaperLib.Matrix.isSymm_diffLyapunovSol`, `PaperLib.Matrix.posDef_diffLyapunovSol`: preservation
  of symmetry and positive definiteness for $t \ge 0$ when $X_0 \succ 0$ and $D(s) \succeq 0$ for
  $s \ge 0$.
- `PaperLib.Matrix.hasDerivAt_inv_diffLyapunovSol`: dual differential Lyapunov / Riccati ODE for
  `t ↦ (diffLyapunovSol A D X₀ t)⁻¹` when $X_0 \succ 0$ and $D(s) \succeq 0$ for $s \ge 0$.

## References

- H. Abou-Kandil, G. Freiling, V. Ionescu, and G. Jank, *Matrix Riccati Equations in Control
  and Systems Theory*, Systems & Control: Foundations & Applications, Birkhäuser, 2003,
  doi:10.1007/978-3-0348-8081-7.
- R. F. Curtain and H. Zwart, *An Introduction to Infinite-Dimensional Linear Systems Theory*,
  Texts in Applied Mathematics **21**, Springer, 1995, doi:10.1007/978-1-4612-4224-6.
- L. Dieci and T. Eirola, *Numerische Mathematik* **67** (1994), Theorem 2.1.
- R. A. Horn and C. R. Johnson, *Matrix Analysis*, 2nd ed., Cambridge University Press, 2012,
  doi:10.1017/cbo9781139020411.
- W. T. Reid, *Riccati Differential Equations*, Mathematics in Science and Engineering **86**,
  Academic Press, 1972, doi:10.1016/s0076-5392(08)x6067-9.
* Limin Xu, Zhen Huang, Zhennan Zhou, *Frozen Gaussian sampling algorithms for simulating
  Markovian open quantum systems in the semiclassical regime*, arXiv:2512.14015 (2025) (source
  licensed under CC BY 4.0).
-/

public section

open scoped Matrix Matrix.Norms.Operator

namespace PaperLib.Matrix

attribute [local instance] Matrix.linftyOpTopologicalSpace

section Helpers

variable {ι : Type*} [Fintype ι]

private def transposeCLM :
    Matrix ι ι ℝ →L[ℝ] Matrix ι ι ℝ :=
  { toLinearMap := (Matrix.transposeLinearEquiv ι ι ℝ ℝ).toLinearMap
    cont := by
      rw [Matrix.linftyOpTopologicalSpace_eq ι ι ℝ]
      exact continuous_id.matrix_transpose }

@[simp]
private lemma transposeCLM_apply (M : Matrix ι ι ℝ) : (transposeCLM (ι := ι)) M = Mᵀ := rfl

private lemma continuous_transpose_comp {f : ℝ → Matrix ι ι ℝ} (hf : Continuous f) :
    Continuous (fun s ↦ (f s)ᵀ) :=
  (transposeCLM (ι := ι)).continuous.comp hf

private lemma hasDerivAt_transpose_comp {f : ℝ → Matrix ι ι ℝ} {f' : Matrix ι ι ℝ} {t : ℝ}
    (hf : HasDerivAt f f' t) : HasDerivAt (fun s ↦ (f s)ᵀ) f'ᵀ t :=
  (transposeCLM (ι := ι)).hasFDerivAt.comp_hasDerivAt t hf

private def quadFormCLM (w : ι → ℝ) :
    Matrix ι ι ℝ →L[ℝ] ℝ :=
  { toFun := fun N ↦ w ⬝ᵥ (N *ᵥ w)
    map_add' := fun N₁ N₂ ↦ by rw [Matrix.add_mulVec, dotProduct_add]
    map_smul' := fun c N ↦ by simp [Matrix.smul_mulVec, dotProduct_smul]
    cont := by
      rw [Matrix.linftyOpTopologicalSpace_eq ι ι ℝ]
      exact Continuous.dotProduct continuous_const (continuous_id.matrix_mulVec continuous_const) }

@[simp]
private lemma quadFormCLM_apply (w : ι → ℝ) (N : Matrix ι ι ℝ) :
    quadFormCLM w N = w ⬝ᵥ (N *ᵥ w) := rfl

end Helpers

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma continuous_integrand {A D : ℝ → Matrix ι ι ℝ}
    (hA : Continuous A) (hD : Continuous D) :
    Continuous (fun s : ℝ ↦
      TauCeti.dysonSeries (-A) s * D s * (TauCeti.dysonSeries (-A) s)ᵀ) := by
  have hΨ : Continuous (TauCeti.dysonSeries (-A)) := TauCeti.continuous_dysonSeries hA.neg
  exact (hΨ.mul hD).mul (continuous_transpose_comp hΨ)

private lemma dysonSeries_neg_transpose_mul_left {A : ℝ → Matrix ι ι ℝ}
    (hA : Continuous A) (t : ℝ) :
    (TauCeti.dysonSeries (-A) t)ᵀ * (TauCeti.dysonSeriesLeft A t)ᵀ = 1 := by
  rw [← Matrix.transpose_mul, TauCeti.dysonSeriesLeft_mul_dysonSeries_neg hA t,
    Matrix.transpose_one]

/-- Variation-of-constants solution of the differential Lyapunov equation
$\dot{X}(t) = A(t) X(t) + X(t) A(t)^\top + D(t)$ with initial value $X(0) = X_0$, given by
$$X(t) = \Phi(t)\Bigl(X_0 + \int_0^t \Psi(s) D(s) \Psi(s)^\top\,ds\Bigr)\Phi(t)^\top,$$
where $\Phi(t) = \mathrm{dysonSeriesLeft}(A, t)$ and
$\Psi(s) = \mathrm{dysonSeries}(-A, s) = \Phi(s)^{-1}$. -/
noncomputable def diffLyapunovSol (A D : ℝ → Matrix ι ι ℝ) (X₀ : Matrix ι ι ℝ) (t : ℝ) :
    Matrix ι ι ℝ :=
  TauCeti.dysonSeriesLeft A t *
    (X₀ + ∫ s in (0 : ℝ)..t,
      TauCeti.dysonSeries (-A) s * D s * (TauCeti.dysonSeries (-A) s)ᵀ) *
    (TauCeti.dysonSeriesLeft A t)ᵀ

/-- Definitional formula for `PaperLib.Matrix.diffLyapunovSol`. -/
theorem diffLyapunovSol_def (A D : ℝ → Matrix ι ι ℝ) (X₀ : Matrix ι ι ℝ) (t : ℝ) :
    diffLyapunovSol A D X₀ t =
      TauCeti.dysonSeriesLeft A t *
        (X₀ + ∫ s in (0 : ℝ)..t,
          TauCeti.dysonSeries (-A) s * D s * (TauCeti.dysonSeries (-A) s)ᵀ) *
        (TauCeti.dysonSeriesLeft A t)ᵀ := by
  rw [diffLyapunovSol]

/-- At `t = 0`, `PaperLib.Matrix.diffLyapunovSol` reduces to the initial matrix `X₀`. -/
@[simp]
theorem diffLyapunovSol_zero (A D : ℝ → Matrix ι ι ℝ) (X₀ : Matrix ι ι ℝ) :
    diffLyapunovSol A D X₀ 0 = X₀ := by
  simp [diffLyapunovSol_def]

/-- Continuity of `PaperLib.Matrix.diffLyapunovSol A D X₀` when `A` and `D` are continuous. -/
@[fun_prop]
theorem continuous_diffLyapunovSol {A D : ℝ → Matrix ι ι ℝ}
    (hA : Continuous A) (hD : Continuous D) (X₀ : Matrix ι ι ℝ) :
    Continuous (diffLyapunovSol A D X₀) := by
  set Φ := TauCeti.dysonSeriesLeft A
  set G : ℝ → Matrix ι ι ℝ := fun s ↦
    TauCeti.dysonSeries (-A) s * D s * (TauCeti.dysonSeries (-A) s)ᵀ
  have hΦ : Continuous Φ := TauCeti.continuous_dysonSeriesLeft hA
  have hG : Continuous G := continuous_integrand hA hD
  have hI : Continuous (fun t : ℝ ↦ X₀ + ∫ s in (0 : ℝ)..t, G s) :=
    continuous_const.add
      (intervalIntegral.continuous_primitive (fun a b ↦ hG.intervalIntegrable a b) 0)
  have hfun : diffLyapunovSol A D X₀ = fun t ↦ Φ t * (X₀ + ∫ s in (0 : ℝ)..t, G s) * (Φ t)ᵀ :=
    funext (diffLyapunovSol_def A D X₀)
  rw [hfun]
  exact (hΦ.fun_mul hI).fun_mul (continuous_transpose_comp hΦ)

/-- `PaperLib.Matrix.diffLyapunovSol A D X₀` satisfies the differential Lyapunov equation
$\dot{X}(t) = A(t) X(t) + X(t) A(t)^\top + D(t)$ at every $t \in \mathbb{R}$. -/
theorem hasDerivAt_diffLyapunovSol {A D : ℝ → Matrix ι ι ℝ}
    (hA : Continuous A) (hD : Continuous D) (X₀ : Matrix ι ι ℝ) (t : ℝ) :
    HasDerivAt (diffLyapunovSol A D X₀)
      (A t * diffLyapunovSol A D X₀ t + diffLyapunovSol A D X₀ t * (A t)ᵀ + D t) t := by
  set Φ := TauCeti.dysonSeriesLeft A
  set Ψ := TauCeti.dysonSeries (-A)
  set G : ℝ → Matrix ι ι ℝ := fun s ↦ Ψ s * D s * (Ψ s)ᵀ
  set I : ℝ → Matrix ι ι ℝ := fun s ↦ X₀ + ∫ r in (0 : ℝ)..s, G r
  -- Step 1: Differentiate the propagator factors `Φ`, `Φᵀ`, and the integral term `I`.
  have hΦ : HasDerivAt Φ (A t * Φ t) t := TauCeti.hasDerivAt_dysonSeriesLeft hA t
  have hΦT : HasDerivAt (fun s ↦ (Φ s)ᵀ) ((Φ t)ᵀ * (A t)ᵀ) t := by
    simpa [Matrix.transpose_mul] using hasDerivAt_transpose_comp hΦ
  have hI : HasDerivAt I (G t) t :=
    (((continuous_integrand hA hD).integral_hasStrictDerivAt 0 t).hasDerivAt).const_add X₀
  have hprod : HasDerivAt (fun s ↦ Φ s * I s * (Φ s)ᵀ)
      (((A t * Φ t) * I t + Φ t * G t) * (Φ t)ᵀ + Φ t * I t * ((Φ t)ᵀ * (A t)ᵀ)) t :=
    (hΦ.fun_mul hI).fun_mul hΦT
  have hfun : (fun s ↦ Φ s * I s * (Φ s)ᵀ) = diffLyapunovSol A D X₀ :=
    funext fun s ↦ (diffLyapunovSol_def A D X₀ s).symm
  rw [hfun] at hprod
  -- Step 2: Simplify `Φ(t) G(t) Φ(t)ᵀ = D(t)` via Dyson inversion and rearrange the derivative.
  refine hprod.congr_deriv ?_
  have hinv : Φ t * Ψ t = 1 := TauCeti.dysonSeriesLeft_mul_dysonSeries_neg hA t
  have hinvT : (Ψ t)ᵀ * (Φ t)ᵀ = 1 := dysonSeries_neg_transpose_mul_left hA t
  have hmid : Φ t * G t * (Φ t)ᵀ = D t := by
    calc Φ t * G t * (Φ t)ᵀ
        = (Φ t * Ψ t) * D t * ((Ψ t)ᵀ * (Φ t)ᵀ) := by simp only [G, Matrix.mul_assoc]
      _ = 1 * D t * 1 := by rw [hinv, hinvT]
      _ = D t := by simp
  rw [diffLyapunovSol_def]
  calc ((A t * Φ t) * I t + Φ t * G t) * (Φ t)ᵀ + Φ t * I t * ((Φ t)ᵀ * (A t)ᵀ)
      = A t * (Φ t * I t * (Φ t)ᵀ) + Φ t * I t * (Φ t)ᵀ * (A t)ᵀ + Φ t * G t * (Φ t)ᵀ := by
          noncomm_ring
    _ = A t * (Φ t * I t * (Φ t)ᵀ) + Φ t * I t * (Φ t)ᵀ * (A t)ᵀ + D t := by
          rw [hmid]

/-- Uniqueness for the continuous-time differential Lyapunov equation: every global solution of
$\dot{X}(t) = A(t) X(t) + X(t) A(t)^\top + D(t)$ coincides with `diffLyapunovSol A D (X 0)`. -/
theorem eq_diffLyapunovSol {A D : ℝ → Matrix ι ι ℝ}
    (hA : Continuous A) (hD : Continuous D) {X : ℝ → Matrix ι ι ℝ}
    (hX : ∀ t, HasDerivAt X (A t * X t + X t * (A t)ᵀ + D t) t) (t : ℝ) :
    X t = diffLyapunovSol A D (X 0) t := by
  set Φ := TauCeti.dysonSeriesLeft A
  set Ψ := TauCeti.dysonSeries (-A)
  set Z : ℝ → Matrix ι ι ℝ := fun s ↦ X s - diffLyapunovSol A D (X 0) s
  set Y : ℝ → Matrix ι ι ℝ := fun s ↦ Ψ s * Z s * (Ψ s)ᵀ
  -- Step 1: The difference `Z` solves the homogeneous Lyapunov ODE and `Y = Ψ Z Ψᵀ` has zero
  -- derivative everywhere.
  have hZ : ∀ s, HasDerivAt Z (A s * Z s + Z s * (A s)ᵀ) s := fun s ↦ by
    refine ((hX s).sub (hasDerivAt_diffLyapunovSol hA hD (X 0) s)).congr_deriv ?_
    simp only [Z]
    noncomm_ring
  have hY : ∀ s, HasDerivAt Y 0 s := fun s ↦ by
    have hΨ : HasDerivAt Ψ (-(Ψ s * A s)) s := by
      simpa [Pi.neg_apply, mul_neg] using TauCeti.hasDerivAt_dysonSeries hA.neg s
    have hΨT : HasDerivAt (fun r ↦ (Ψ r)ᵀ) (-((A s)ᵀ * (Ψ s)ᵀ)) s := by
      simpa [Matrix.transpose_neg, Matrix.transpose_mul] using hasDerivAt_transpose_comp hΨ
    refine ((hΨ.fun_mul (hZ s)).fun_mul hΨT).congr_deriv ?_
    noncomm_ring
  -- Step 2: `Y` is constant and vanishes at `0`, hence `Z(t) = Φ(t) Y(t) Φ(t)ᵀ = 0`.
  have hconst := is_const_of_deriv_eq_zero (fun s ↦ (hY s).differentiableAt)
    fun s ↦ (hY s).deriv
  have hYt : Y t = 0 := by
    calc Y t = Y 0 := hconst t 0
      _ = 0 := by simp [Y, Z]
  have hinv : Φ t * Ψ t = 1 := TauCeti.dysonSeriesLeft_mul_dysonSeries_neg hA t
  have hinvT : (Ψ t)ᵀ * (Φ t)ᵀ = 1 := dysonSeries_neg_transpose_mul_left hA t
  have hZt : Z t = 0 := by
    calc Z t = (Φ t * Ψ t) * Z t * ((Ψ t)ᵀ * (Φ t)ᵀ) := by rw [hinv, hinvT, one_mul, mul_one]
      _ = Φ t * Y t * (Φ t)ᵀ := by simp only [Y, Matrix.mul_assoc]
      _ = 0 := by rw [hYt, Matrix.mul_zero, Matrix.zero_mul]
  exact sub_eq_zero.mp hZt

private lemma isSymm_diffLyapunovSol_of_mem_uIcc {A D : ℝ → Matrix ι ι ℝ}
    (hA : Continuous A) (hD : Continuous D) {X₀ : Matrix ι ι ℝ} (hX₀ : X₀.IsSymm)
    {t : ℝ} (hDs : ∀ s ∈ Set.uIcc (0 : ℝ) t, (D s).IsSymm) :
    (diffLyapunovSol A D X₀ t).IsSymm := by
  set Ψ := TauCeti.dysonSeries (-A)
  set G : ℝ → Matrix ι ι ℝ := fun s ↦ Ψ s * D s * (Ψ s)ᵀ
  have hG_int := (continuous_integrand hA hD).intervalIntegrable (μ := MeasureTheory.volume) 0 t
  have hI_symm : (∫ s in (0 : ℝ)..t, G s).IsSymm := by
    rw [Matrix.IsSymm]
    change (transposeCLM (ι := ι)) (∫ s in (0 : ℝ)..t, G s) = ∫ s in (0 : ℝ)..t, G s
    rw [← (transposeCLM (ι := ι)).intervalIntegral_comp_comm hG_int]
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    simp only [transposeCLM_apply, G, Ψ, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.mul_assoc, (hDs s hs).eq]
  have hM_symm : (X₀ + ∫ s in (0 : ℝ)..t, G s).IsSymm := hX₀.add hI_symm
  rw [diffLyapunovSol_def, Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, hM_symm.eq, Matrix.mul_assoc]

/-- Symmetry preservation: if `X₀` is symmetric and `D s` is symmetric for every `s`, then
`diffLyapunovSol A D X₀ t` is symmetric for every `t`. -/
theorem isSymm_diffLyapunovSol {A D : ℝ → Matrix ι ι ℝ}
    (hA : Continuous A) (hD : Continuous D) {X₀ : Matrix ι ι ℝ} (hX₀ : X₀.IsSymm)
    (hDs : ∀ s, (D s).IsSymm) (t : ℝ) : (diffLyapunovSol A D X₀ t).IsSymm :=
  isSymm_diffLyapunovSol_of_mem_uIcc hA hD hX₀ fun s _ ↦ hDs s

/-- Positive-definiteness preservation: if `X₀` is positive definite and `D s` is positive
semidefinite for all `s ≥ 0`, then `diffLyapunovSol A D X₀ t` is positive definite for all
`t ≥ 0`. -/
theorem posDef_diffLyapunovSol {A D : ℝ → Matrix ι ι ℝ}
    (hA : Continuous A) (hD : Continuous D) {X₀ : Matrix ι ι ℝ} (hX₀ : X₀.PosDef)
    (hD_psd : ∀ s, 0 ≤ s → (D s).PosSemidef) {t : ℝ} (ht : 0 ≤ t) :
    (diffLyapunovSol A D X₀ t).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  -- Step 1: Establish symmetry on `[0, t]` and pull back any nonzero vector `x` via `w = Φ(t)ᵀ x`.
  have hsymm : (diffLyapunovSol A D X₀ t).IsSymm :=
    isSymm_diffLyapunovSol_of_mem_uIcc hA hD (Matrix.isHermitian_iff_isSymm.mp hX₀.1) fun s hs ↦ by
      rw [Set.uIcc_of_le ht] at hs
      exact Matrix.isHermitian_iff_isSymm.mp (hD_psd s hs.1).isHermitian
  refine ⟨Matrix.isHermitian_iff_isSymm.mpr hsymm, fun x hx ↦ ?_⟩
  set Φ := TauCeti.dysonSeriesLeft A
  set Ψ := TauCeti.dysonSeries (-A)
  set G : ℝ → Matrix ι ι ℝ := fun s ↦ Ψ s * D s * (Ψ s)ᵀ
  set w : ι → ℝ := (Φ t)ᵀ *ᵥ x
  have hinvT : (Ψ t)ᵀ * (Φ t)ᵀ = 1 := dysonSeries_neg_transpose_mul_left hA t
  have hw : w ≠ 0 := by
    intro hw0
    apply hx
    calc x = (1 : Matrix ι ι ℝ) *ᵥ x := (Matrix.one_mulVec x).symm
      _ = ((Ψ t)ᵀ * (Φ t)ᵀ) *ᵥ x := by rw [hinvT]
      _ = (Ψ t)ᵀ *ᵥ w := by rw [Matrix.mulVec_mulVec]
      _ = 0 := by rw [hw0, Matrix.mulVec_zero]
  -- Step 2: Express the quadratic form as `wᵀ X₀ w > 0` plus a nonnegative interval integral.
  have hquad : star x ⬝ᵥ (diffLyapunovSol A D X₀ t *ᵥ x) =
      w ⬝ᵥ ((X₀ + ∫ s in (0 : ℝ)..t, G s) *ᵥ w) := by
    rw [star_trivial, diffLyapunovSol_def, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
  have hfirst : 0 < w ⬝ᵥ (X₀ *ᵥ w) := by
    simpa [star_trivial] using hX₀.dotProduct_mulVec_pos hw
  have hG_int := (continuous_integrand hA hD).intervalIntegrable (μ := MeasureTheory.volume) 0 t
  have hint_eq : w ⬝ᵥ ((∫ s in (0 : ℝ)..t, G s) *ᵥ w) =
      ∫ s in (0 : ℝ)..t, ((Ψ s)ᵀ *ᵥ w) ⬝ᵥ (D s *ᵥ ((Ψ s)ᵀ *ᵥ w)) := by
    change quadFormCLM w (∫ s in (0 : ℝ)..t, G s) = _
    rw [← (quadFormCLM w).intervalIntegral_comp_comm hG_int]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    calc quadFormCLM w (TauCeti.dysonSeries (-A) s * D s * (TauCeti.dysonSeries (-A) s)ᵀ)
        = w ⬝ᵥ ((Ψ s * (D s * (Ψ s)ᵀ)) *ᵥ w) := by
          simp only [quadFormCLM_apply, Ψ, Matrix.mul_assoc]
      _ = w ⬝ᵥ (Ψ s *ᵥ (D s *ᵥ ((Ψ s)ᵀ *ᵥ w))) := by
          simp only [← Matrix.mulVec_mulVec]
      _ = ((Ψ s)ᵀ *ᵥ w) ⬝ᵥ (D s *ᵥ ((Ψ s)ᵀ *ᵥ w)) := by
          rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
  have hint_nonneg : 0 ≤ w ⬝ᵥ ((∫ s in (0 : ℝ)..t, G s) *ᵥ w) := by
    rw [hint_eq]
    refine intervalIntegral.integral_nonneg ht fun s hs ↦ ?_
    simpa [star_trivial] using (hD_psd s hs.1).dotProduct_mulVec_nonneg ((Ψ s)ᵀ *ᵥ w)
  rw [hquad, Matrix.add_mulVec, dotProduct_add]
  exact add_pos_of_pos_of_nonneg hfirst hint_nonneg

private lemma hasDerivAt_inv_of_posDef {X : ℝ → Matrix ι ι ℝ} {X' : Matrix ι ι ℝ} {t : ℝ}
    (hX : HasDerivAt X X' t) (hpos : (X t).PosDef) :
    HasDerivAt (fun s ↦ (X s)⁻¹) (-(X t)⁻¹ * X' * (X t)⁻¹) t := by
  have hunit : IsUnit (X t) := hpos.isUnit
  let u : (Matrix ι ι ℝ)ˣ := hunit.unit
  have hu : (u : Matrix ι ι ℝ) = X t := IsUnit.unit_spec hunit
  have hi := (hasFDerivAt_ringInverse (𝕜 := ℝ) u).comp_hasDerivAt_of_eq t hX hu
  have hfun : Ring.inverse ∘ X = fun s ↦ (X s)⁻¹ :=
    funext fun s ↦ (Matrix.nonsing_inv_eq_ringInverse (X s)).symm
  rw [hfun] at hi
  refine hi.congr_deriv ?_
  simp [Matrix.nonsing_inv_eq_ringInverse, hu, neg_mul, Matrix.mul_assoc]

/-- Dual differential Lyapunov / Riccati equation satisfied by the inverse solution
$P(t) = X(t)^{-1}$ for $t \ge 0$ when $X_0 \succ 0$ and $D(s) \succeq 0$ for $s \ge 0$:
$$\dot{P}(t) = -A(t)^\top P(t) - P(t) A(t) - P(t) D(t) P(t).$$ -/
theorem hasDerivAt_inv_diffLyapunovSol {A D : ℝ → Matrix ι ι ℝ}
    (hA : Continuous A) (hD : Continuous D) {X₀ : Matrix ι ι ℝ}
    (hX₀ : X₀.PosDef) (hD_psd : ∀ s, 0 ≤ s → (D s).PosSemidef) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (fun s ↦ (diffLyapunovSol A D X₀ s)⁻¹)
      (-(A t)ᵀ * (diffLyapunovSol A D X₀ t)⁻¹ - (diffLyapunovSol A D X₀ t)⁻¹ * A t -
        (diffLyapunovSol A D X₀ t)⁻¹ * D t * (diffLyapunovSol A D X₀ t)⁻¹) t := by
  have hpos : (diffLyapunovSol A D X₀ t).PosDef :=
    posDef_diffLyapunovSol hA hD hX₀ hD_psd ht
  have hinv := hasDerivAt_inv_of_posDef (hasDerivAt_diffLyapunovSol hA hD X₀ t) hpos
  refine hinv.congr_deriv ?_
  set X := diffLyapunovSol A D X₀ t
  have hdet : IsUnit X.det := (Matrix.isUnit_iff_isUnit_det X).mp hpos.isUnit
  have hL : X⁻¹ * X = 1 := Matrix.nonsing_inv_mul X hdet
  have hR : X * X⁻¹ = 1 := Matrix.mul_nonsing_inv X hdet
  calc -X⁻¹ * (A t * X + X * (A t)ᵀ + D t) * X⁻¹
      = -X⁻¹ * A t * (X * X⁻¹) - (X⁻¹ * X) * (A t)ᵀ * X⁻¹ - X⁻¹ * D t * X⁻¹ := by
          noncomm_ring
    _ = -X⁻¹ * A t - (A t)ᵀ * X⁻¹ - X⁻¹ * D t * X⁻¹ := by
          rw [hL, hR, mul_one, one_mul]
    _ = -(A t)ᵀ * X⁻¹ - X⁻¹ * A t - X⁻¹ * D t * X⁻¹ := by
          noncomm_ring

end PaperLib.Matrix

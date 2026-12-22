module

public import PaperLib.Analysis.ODE.Wronskian
public import PaperLib.Optimization.Control.Controllability.ContinuousGramian
public import PaperLib.Optimization.Control.Controllability.Steering
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import TauCeti.Analysis.ODE.Linear
import TauCeti.Data.Matrix.DotProduct
import TauCeti.LinearAlgebra.Matrix.DotProduct
import TauCeti.LinearAlgebra.Matrix.Rank
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Time-Varying Continuous-Time Controllability, Gramians, and the Silverman–Meadows Criterion

This module develops continuous-time linear time-varying (LTV) control systems
$\dot{x}(t) = A(t)\,x(t) + B(t)\,u(t)$ over $\mathbb{R}$ for continuous $A : \mathbb{R} \to
M_n(\mathbb{R})$ and $B : \mathbb{R} \to M_{n \times m}(\mathbb{R})$:

1. **State transition matrix and two-time Duhamel calculus**:
   `Matrix.stateTransitionMatrix A t s` (the two-parameter Dyson propagator of $A$), cocycle and
   invertibility laws, forward and backward derivatives, Liouville–Jacobi positivity of the
   determinant, and variation of constants for both continuous and interval-integrable forcing
   terms (`Matrix.hasDerivAt_stateTransitionMatrix_mulVec_add_integral`,
   `Matrix.eq_stateTransitionMatrix_of_ae_hasDerivAt`).
2. **Time-varying controllability and Gramian characterization**:
   `Matrix.IsContinuousControllableOn A B t₀ t_f` (steering every initial state $x_0$ to $0$ via
   a continuous control on $[t_0, t_f]$), the time-varying controllability Gramian
   `Matrix.timeVaryingGramian A B t₀ t_f` $= \int_{t_0}^{t_f} \Phi_A(t_0, s) B(s) B(s)^\top
   \Phi_A(t_0, s)^\top\,ds$, quadratic form identity, positive semidefiniteness, and full
   equivalence `Matrix.isContinuousControllableOn_iff_posDef_timeVaryingGramian` for $t_0 \le t_f$.
3. **Silverman–Meadows controllability matrix and rank criterion**:
   the differential recursion $K_0 = B$, $K_{j+1} = -A K_j + \dot{K}_j$
   (`Matrix.silvermanMeadowsWithin`, `Matrix.silvermanMeadows`), the fundamental propagator
   differentiation identity $\frac{d^j}{dt^j}(\Phi_A(t_0, t) K_0(t)) = \Phi_A(t_0, t) K_j(t)$,
   Silverman–Meadows controllability sufficiency
   `Matrix.isContinuousControllableOn_of_silvermanMeadowsWithin_rank`, adjoint annihilation along
   singular arcs `Matrix.eq_zero_of_dotProduct_adjoint_eq_zero_on`, and specialization to
   time-invariant Kalman controllability `Matrix.isContinuousControllableOn_const_iff`.
4. **Concrete witnesses**: a genuinely time-varying controllable system on $\mathbb{R}^2$
   ($A = 0$, $B(t) = (1, t)^\top$, rank-$1$ instantaneously yet controllable via $K_1$), the
   time-invariant double integrator, and an uncontrollable counterexample.

## Main declarations

- `Matrix.stateTransitionMatrix`, `Matrix.stateTransitionMatrix_def`,
  `Matrix.stateTransitionMatrix_self`, `Matrix.stateTransitionMatrix_mul_stateTransitionMatrix`,
  `Matrix.stateTransitionMatrix_mul_swap`, `Matrix.isUnit_stateTransitionMatrix`,
  `Matrix.stateTransitionMatrix_const`, `Matrix.continuous_stateTransitionMatrix`,
  `Matrix.hasDerivAt_stateTransitionMatrix_left`, `Matrix.hasDerivAt_stateTransitionMatrix_right`,
  `Matrix.det_stateTransitionMatrix_pos`,
  `Matrix.hasDerivAt_stateTransitionMatrix_mulVec_add_integral`,
  `Matrix.eq_stateTransitionMatrix_of_ae_hasDerivAt`.
- `Matrix.IsContinuousControllableOn`, `Matrix.isContinuousControllableOn_def`,
  `Matrix.timeVaryingGramian`, `Matrix.timeVaryingGramian_def`,
  `Matrix.isSymm_timeVaryingGramian`, `Matrix.dotProduct_timeVaryingGramian_mulVec`,
  `Matrix.posSemidef_timeVaryingGramian`,
  `Matrix.isContinuousControllableOn_iff_posDef_timeVaryingGramian`,
  `Matrix.isContinuousControllableOn_iff_isUnit_timeVaryingGramian`.
- `Matrix.silvermanMeadowsWithin`, `Matrix.silvermanMeadowsWithin_def`,
  `Matrix.silvermanMeadows`, `Matrix.silvermanMeadows_def`,
  `Matrix.silvermanMeadowsBlock`, `Matrix.silvermanMeadowsBlock_def`,
  `Matrix.hasDerivWithinAt_stateTransitionMatrix_mul_silvermanMeadowsWithin`,
  `Matrix.isContinuousControllableOn_of_silvermanMeadowsWithin_rank`,
  `Matrix.isContinuousControllableOn_of_silvermanMeadows_rank`,
  `Matrix.eq_zero_of_dotProduct_adjoint_eq_zero_on`,
  `Matrix.silvermanMeadows_const`, `Matrix.isContinuousControllableOn_const_iff`.
- `Matrix.timeVaryingRampInput`, `Matrix.isContinuousControllableOn_timeVaryingRampInput`,
  `Matrix.not_isContinuousControllableOn_one_singleInputFinTwo`.

## References

* Regina S. Burachik, C. Yalçın Kaya, Walaa M. Moursi, *Infeasible and Critically Feasible
  Optimal Control*, arXiv:2401.08176 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

open MeasureTheory Set

namespace Matrix

/-! ### 1. State transition matrix and two-time Duhamel calculus -/

section StateTransitionMatrix

open scoped Matrix.Norms.Operator

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Two-parameter state transition matrix $\Phi_A(t, s) \in M_n(\mathbb{R})$ of the homogeneous
linear ODE $\dot{x}(t) = A(t) x(t)$, constructed via the Dyson propagator. -/
noncomputable def stateTransitionMatrix (A : ℝ → Matrix n n ℝ) (t s : ℝ) : Matrix n n ℝ :=
  TauCeti.linearPropagator A t s

/-- Defining formula for `Matrix.stateTransitionMatrix`. -/
theorem stateTransitionMatrix_def (A : ℝ → Matrix n n ℝ) (t s : ℝ) :
    stateTransitionMatrix A t s = TauCeti.linearPropagator A t s := rfl

/-- At coinciding times, $\Phi_A(t, t) = I$. -/
@[simp, grind =]
lemma stateTransitionMatrix_self {A : ℝ → Matrix n n ℝ} (hA : Continuous A) (t : ℝ) :
    stateTransitionMatrix A t t = 1 :=
  TauCeti.linearPropagator_self hA t

/-- Chapman–Kolmogorov cocycle law: $\Phi_A(t, u) \Phi_A(u, s) = \Phi_A(t, s)$. -/
theorem stateTransitionMatrix_mul_stateTransitionMatrix {A : ℝ → Matrix n n ℝ}
    (hA : Continuous A) (t u s : ℝ) :
    stateTransitionMatrix A t u * stateTransitionMatrix A u s = stateTransitionMatrix A t s :=
  TauCeti.linearPropagator_mul_linearPropagator hA t u s

/-- Inversion law: $\Phi_A(t, s) \Phi_A(s, t) = I$. -/
@[simp]
lemma stateTransitionMatrix_mul_swap {A : ℝ → Matrix n n ℝ} (hA : Continuous A) (t s : ℝ) :
    stateTransitionMatrix A t s * stateTransitionMatrix A s t = 1 :=
  TauCeti.linearPropagator_mul_swap hA t s

/-- Every value $\Phi_A(t, s)$ is invertible in $M_n(\mathbb{R})$. -/
theorem isUnit_stateTransitionMatrix {A : ℝ → Matrix n n ℝ} (hA : Continuous A) (t s : ℝ) :
    IsUnit (stateTransitionMatrix A t s) :=
  TauCeti.isUnit_linearPropagator hA t s

/-- For a constant matrix $A$, $\Phi_A(t, s) = \exp((t - s) A)$. -/
@[simp]
lemma stateTransitionMatrix_const (A : Matrix n n ℝ) (t s : ℝ) :
    stateTransitionMatrix (fun _ ↦ A) t s = NormedSpace.exp ((t - s) • A) :=
  TauCeti.linearPropagator_const A t s

/-- Joint continuity of $(t, s) \mapsto \Phi_A(t, s)$ on $\mathbb{R} \times \mathbb{R}$. -/
theorem continuous_stateTransitionMatrix {A : ℝ → Matrix n n ℝ} (hA : Continuous A) :
    Continuous (fun q : ℝ × ℝ ↦ stateTransitionMatrix A q.1 q.2) :=
  TauCeti.continuous_linearPropagator hA

/-- Forward differential equation: $\frac{\partial}{\partial t} \Phi_A(t, s) = A(t) \Phi_A(t, s)$.
-/
theorem hasDerivAt_stateTransitionMatrix_left {A : ℝ → Matrix n n ℝ} (hA : Continuous A)
    (t s : ℝ) :
    HasDerivAt (fun τ ↦ stateTransitionMatrix A τ s) (A t * stateTransitionMatrix A t s) t :=
  TauCeti.hasDerivAt_linearPropagator_left hA t s

/-- Backward differential equation: $\frac{\partial}{\partial s} \Phi_A(t, s) =
-\Phi_A(t, s) A(s)$. -/
theorem hasDerivAt_stateTransitionMatrix_right {A : ℝ → Matrix n n ℝ} (hA : Continuous A)
    (t s : ℝ) :
    HasDerivAt (fun σ ↦ stateTransitionMatrix A t σ) (-(stateTransitionMatrix A t s * A s)) s :=
  TauCeti.hasDerivAt_linearPropagator_right hA t s

/-- Liouville–Jacobi positivity: $\det \Phi_A(t, s) > 0$ for all $t, s \in \mathbb{R}$. -/
theorem det_stateTransitionMatrix_pos {A : ℝ → Matrix n n ℝ} (hA : Continuous A) (t s : ℝ) :
    0 < (stateTransitionMatrix A t s).det := by
  rw [stateTransitionMatrix_def]
  exact TauCeti.det_linearPropagator_matrix_pos hA t s

omit [DecidableEq n] in
private lemma intervalIntegrable_continuousOn_mulVec' {M : ℝ → Matrix n n ℝ} {f : ℝ → n → ℝ}
    {a b : ℝ} (hM : ContinuousOn M (Set.uIcc a b)) (hf : IntervalIntegrable f volume a b) :
    IntervalIntegrable (fun s ↦ M s *ᵥ f s) volume a b := by
  classical
  have heq : (fun s ↦ M s *ᵥ f s) =
      ∑ i : n, ∑ j : n, fun s ↦ M s i j • Pi.single i (f s j) := by
    ext s i
    simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  rw [heq]
  refine IntervalIntegrable.sum Finset.univ fun i _ ↦ ?_
  refine IntervalIntegrable.sum Finset.univ fun j _ ↦ ?_
  have hMij : ContinuousOn (fun s ↦ M s i j) (Set.uIcc a b) :=
    ((continuous_apply j).comp (continuous_apply i : Continuous fun N : Matrix n n ℝ ↦ N i))
      |>.comp_continuousOn hM
  let L : (n → ℝ) →L[ℝ] (n → ℝ) :=
    (LinearMap.single ℝ (fun _ : n ↦ ℝ) i).toContinuousLinearMap.comp
      (ContinuousLinearMap.proj (R := ℝ) j)
  have hfij : IntervalIntegrable (fun s ↦ Pi.single (M := fun _ : n ↦ ℝ) i (f s j)) volume a b :=
    ⟨L.integrable_comp hf.1, L.integrable_comp hf.2⟩
  exact hfij.continuousOn_smul hMij

private noncomputable def mulVecOp : Matrix n n ℝ →ₗ[ℝ] ((n → ℝ) →L[ℝ] (n → ℝ)) where
  toFun M := M.mulVecLin.toContinuousLinearMap
  map_add' M₁ M₂ := by ext v i; simp
  map_smul' c M := by ext v i; simp

omit [DecidableEq n] in
private lemma hasDerivAt_mulVec_of_hasDerivAt {M : ℝ → Matrix n n ℝ} {M' : Matrix n n ℝ}
    {x : ℝ → n → ℝ} {x' : n → ℝ} {t : ℝ} (hM : HasDerivAt M M' t) (hx : HasDerivAt x x' t) :
    HasDerivAt (fun s ↦ M s *ᵥ x s) (M' *ᵥ x t + M t *ᵥ x') t := by
  refine hasDerivAt_pi.mpr fun i ↦ ?_
  have hcoord : (fun s ↦ (M s *ᵥ x s) i) = fun s ↦ ∑ j : n, M s i j * x s j := by
    ext s; simp [Matrix.mulVec, dotProduct]
  rw [hcoord]
  have hterm : ∀ j : n, HasDerivAt (fun s ↦ M s i j * x s j)
      (M' i j * x t j + M t i j * x' j) t := fun j ↦ by
    have hMij : HasDerivAt (fun s ↦ M s i j) (M' i j) t :=
      hasDerivAt_pi.mp (hasDerivAt_pi.mp hM i) j
    have hxj : HasDerivAt (fun s ↦ x s j) (x' j) t := hasDerivAt_pi.mp hx j
    exact hMij.mul hxj
  refine (HasDerivAt.fun_sum fun j _ ↦ hterm j).congr_deriv ?_
  simp [Matrix.mulVec, dotProduct, Finset.sum_add_distrib]

/-- Forward Duhamel differentiation for continuous forcing $f : \mathbb{R} \to \mathbb{R}^n$:
$x(t) = \Phi_A(t, t_0) x_0 + \int_{t_0}^t \Phi_A(t, s) f(s)\,ds$ solves
$\dot{x}(t) = A(t) x(t) + f(t)$ everywhere on $\mathbb{R}$. -/
theorem hasDerivAt_stateTransitionMatrix_mulVec_add_integral {A : ℝ → Matrix n n ℝ}
    (hA : Continuous A) {f : ℝ → n → ℝ} (hf : Continuous f) (t₀ : ℝ) (x₀ : n → ℝ) (t : ℝ) :
    HasDerivAt
      (fun τ ↦ stateTransitionMatrix A τ t₀ *ᵥ x₀ +
        ∫ s in t₀..τ, stateTransitionMatrix A τ s *ᵥ f s)
      (A t *ᵥ (stateTransitionMatrix A t t₀ *ᵥ x₀ +
        ∫ s in t₀..t, stateTransitionMatrix A t s *ᵥ f s) + f t) t := by
  let M : ℝ → (n → ℝ) →L[ℝ] (n → ℝ) := fun s ↦ mulVecOp (A s)
  have hM : Continuous M := mulVecOp.continuous_of_finiteDimensional.comp hA
  have hΦ (τ σ : ℝ) : mulVecOp (stateTransitionMatrix A τ σ) =
      TauCeti.linearPropagator M τ σ := by
    have h1 : ∀ r, HasDerivAt (fun r ↦ mulVecOp (stateTransitionMatrix A r σ))
        (M r * mulVecOp (stateTransitionMatrix A r σ)) r := fun r ↦ by
      have hd := (mulVecOp (n := n)).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt r
        (hasDerivAt_stateTransitionMatrix_left hA r σ)
      refine hd.congr_deriv ?_
      ext v i
      change ((A r * stateTransitionMatrix A r σ) *ᵥ v) i =
        (A r *ᵥ (stateTransitionMatrix A r σ *ᵥ v)) i
      rw [Matrix.mulVec_mulVec]
    have h_eq := TauCeti.eq_linearPropagator_mul hM h1 τ σ
    rw [stateTransitionMatrix_self hA σ] at h_eq
    refine h_eq.trans ?_
    have h1eq : mulVecOp (1 : Matrix n n ℝ) = 1 := by
      ext v i
      simp [mulVecOp]
    rw [h1eq, mul_one]
  have heq : (fun τ ↦ stateTransitionMatrix A τ t₀ *ᵥ x₀ +
        ∫ s in t₀..τ, stateTransitionMatrix A τ s *ᵥ f s) =
      fun τ ↦ TauCeti.linearPropagator M τ t₀ x₀ +
        ∫ s in t₀..τ, TauCeti.linearPropagator M τ s (f s) := by
    ext τ i
    have h1 : (stateTransitionMatrix A τ t₀ *ᵥ x₀) i = (TauCeti.linearPropagator M τ t₀ x₀) i := by
      have := congrArg (fun (L : (n → ℝ) →L[ℝ] (n → ℝ)) ↦ (L x₀) i) (hΦ τ t₀)
      simpa [mulVecOp] using this
    have h2 : (∫ s in t₀..τ, stateTransitionMatrix A τ s *ᵥ f s) i =
        (∫ s in t₀..τ, TauCeti.linearPropagator M τ s (f s)) i := by
      have hint1 : IntervalIntegrable (fun s ↦ stateTransitionMatrix A τ s *ᵥ f s) volume t₀ τ :=
        intervalIntegrable_continuousOn_mulVec'
          ((continuous_stateTransitionMatrix hA).comp
            (continuous_const.prodMk continuous_id)).continuousOn
          (hf.intervalIntegrable t₀ τ)
      have hint2 : IntervalIntegrable (fun s ↦ TauCeti.linearPropagator M τ s (f s)) volume t₀ τ :=
        (((TauCeti.continuous_linearPropagator hM).comp
          (continuous_const.prodMk continuous_id)).clm_apply hf).intervalIntegrable t₀ τ
      let eᵢ : (n → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj i
      change eᵢ (∫ s in t₀..τ, stateTransitionMatrix A τ s *ᵥ f s) =
        eᵢ (∫ s in t₀..τ, TauCeti.linearPropagator M τ s (f s))
      rw [← eᵢ.intervalIntegral_comp_comm hint1, ← eᵢ.intervalIntegral_comp_comm hint2]
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      exact congrArg (fun (L : (n → ℝ) →L[ℝ] (n → ℝ)) ↦ (L (f s)) i) (hΦ τ s)
    simp [h1, h2]
  rw [heq]
  have hd := TauCeti.hasDerivAt_linearPropagator_apply_add_integral hM hf t₀ x₀ t
  refine hd.congr_deriv ?_
  have hRHS := congrArg (fun g ↦ g t) heq
  congr 1
  simp only [mulVecOp, M]
  exact congrArg (fun v ↦ A t *ᵥ v) hRHS.symm

/-- Uniqueness/representation for absolutely continuous solutions of
$\dot{x}(t) = A(t) x(t) + f(t)$ on $[a, b]$ ($a \le b$) with interval-integrable forcing $f$. -/
theorem eq_stateTransitionMatrix_of_ae_hasDerivAt {A : ℝ → Matrix n n ℝ} (hA : Continuous A)
    {f x : ℝ → n → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : IntervalIntegrable f volume a b)
    (hx_ac : AbsolutelyContinuousOnInterval x a b)
    (hx_deriv : ∀ᵐ t, t ∈ Set.Ioo a b → HasDerivAt x (A t *ᵥ x t + f t) t) :
    ∀ t ∈ Set.Icc a b,
      x t = stateTransitionMatrix A t a *ᵥ x a +
        ∫ s in a..t, stateTransitionMatrix A t s *ᵥ f s := by
  have hΦa_cont : Continuous fun s ↦ stateTransitionMatrix A a s :=
    (continuous_stateTransitionMatrix hA).comp (continuous_const.prodMk continuous_id)
  let y : ℝ → n → ℝ := fun s ↦ stateTransitionMatrix A a s *ᵥ x s
  have hΦ_entry_ac (i j : n) :
      AbsolutelyContinuousOnInterval (fun s ↦ stateTransitionMatrix A a s i j) a b := by
    have hcont : ContinuousOn (fun s ↦ stateTransitionMatrix A a s i j) (Set.uIcc a b) :=
      ((continuous_apply j).comp (continuous_apply i : Continuous fun N : Matrix n n ℝ ↦ N i)
        |>.comp hΦa_cont).continuousOn
    have hd : ∀ s ∈ Set.Ioo (min a b) (max a b) \ ∅,
        HasDerivAt (fun r ↦ stateTransitionMatrix A a r i j)
          ((-(stateTransitionMatrix A a s * A s)) i j) s := fun s _ ↦
      hasDerivAt_pi.mp (hasDerivAt_pi.mp (hasDerivAt_stateTransitionMatrix_right hA a s) i) j
    have hint : IntervalIntegrable (fun s ↦ (-(stateTransitionMatrix A a s * A s)) i j)
        volume a b :=
      (((continuous_apply j).comp (continuous_apply i : Continuous fun N : Matrix n n ℝ ↦ N i))
        |>.comp (hΦa_cont.mul hA).neg).intervalIntegrable a b
    exact hcont.absolutelyContinuousOnInterval_of_hasDerivAt_off_countable Set.countable_empty
      hd hint
  have hx_coord_ac (j : n) : AbsolutelyContinuousOnInterval (fun s ↦ x s j) a b := by
    let pj : (n → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : n ↦ ℝ) j
    simpa [Function.comp_def, pj] using pj.lipschitzWith.comp_absolutelyContinuousOnInterval hx_ac
  have hy_coord_ac (i : n) : AbsolutelyContinuousOnInterval (fun s ↦ y s i) a b := by
    have hsum_ac : ∀ S : Finset n,
        AbsolutelyContinuousOnInterval
          (fun s ↦ ∑ j ∈ S, stateTransitionMatrix A a s i j * x s j) a b := by
      intro S
      induction S using Finset.induction_on with
      | empty =>
        simpa using
          ((LipschitzWith.const (0 : ℝ)).lipschitzOnWith.absolutelyContinuousOnInterval
            (a := a) (b := b))
      | @insert j S hj ih =>
        have hstep :
            (fun s ↦ ∑ k ∈ insert j S, stateTransitionMatrix A a s i k * x s k) =
              (fun s ↦ stateTransitionMatrix A a s i j * x s j +
                ∑ k ∈ S, stateTransitionMatrix A a s i k * x s k) := by
          ext s
          exact Finset.sum_insert hj
        rw [hstep]
        exact ((hΦ_entry_ac i j).mul (hx_coord_ac j)).add ih
    simpa [y, Matrix.mulVec, dotProduct] using hsum_ac Finset.univ
  have hy_ac : AbsolutelyContinuousOnInterval y a b := by
    have heq : y = fun s ↦ ∑ i : n, Pi.single (M := fun _ : n ↦ ℝ) i (y s i) := by
      ext s i
      simp [Pi.single_apply]
    have hsum_ac : ∀ S : Finset n,
        AbsolutelyContinuousOnInterval
          (fun s ↦ ∑ i ∈ S, Pi.single (M := fun _ : n ↦ ℝ) i (y s i)) a b := by
      intro S
      induction S using Finset.induction_on with
      | empty =>
        simpa using
          ((LipschitzWith.const (0 : n → ℝ)).lipschitzOnWith.absolutelyContinuousOnInterval
            (a := a) (b := b))
      | @insert i S hi ih =>
        let si : ℝ →L[ℝ] (n → ℝ) := (LinearMap.single ℝ (fun _ : n ↦ ℝ) i).toContinuousLinearMap
        have hterm : AbsolutelyContinuousOnInterval
            (fun s ↦ Pi.single (M := fun _ : n ↦ ℝ) i (y s i)) a b := by
          simpa [Function.comp_def, si] using
            si.lipschitzWith.comp_absolutelyContinuousOnInterval (hy_coord_ac i)
        have hstep :
            (fun s ↦ ∑ j ∈ insert i S, Pi.single (M := fun _ : n ↦ ℝ) j (y s j)) =
              (fun s ↦ Pi.single (M := fun _ : n ↦ ℝ) i (y s i) +
                ∑ j ∈ S, Pi.single (M := fun _ : n ↦ ℝ) j (y s j)) := by
          ext s k
          simp [Finset.sum_insert hi]
        rw [hstep]
        exact hterm.add ih
    have hres := hsum_ac Finset.univ
    rwa [← heq] at hres
  intro t ht
  have hy_ac_at : AbsolutelyContinuousOnInterval y a t :=
    hy_ac.mono (Set.uIcc_subset_uIcc Set.left_mem_uIcc (by rwa [Set.uIcc_of_le hab]))
  have hy_deriv : ∀ᵐ s, s ∈ Set.uIoc a t →
      HasDerivAt y (stateTransitionMatrix A a s *ᵥ f s) s := by
    rw [Set.uIoc_of_le ht.1]
    have hne_t : ∀ᵐ s ∂volume, s ≠ t := by simp [ae_iff]
    filter_upwards [hx_deriv, hne_t] with s hs_deriv hs_ne hs_Ioc
    have hs_Ioo : s ∈ Set.Ioo a b := ⟨hs_Ioc.1, (hs_Ioc.2.lt_of_ne hs_ne).trans_le ht.2⟩
    have hd := hasDerivAt_mulVec_of_hasDerivAt (hasDerivAt_stateTransitionMatrix_right hA a s)
      (hs_deriv hs_Ioo)
    refine hd.congr_deriv ?_
    rw [Matrix.neg_mulVec, Matrix.mulVec_add, ← Matrix.mulVec_mulVec, neg_add_eq_sub,
      add_sub_cancel_left]
  have hftc := hy_ac_at.integral_eq_sub_of_ae_hasDerivAt hy_deriv
  have hya : y a = x a := by simp [y, stateTransitionMatrix_self hA a]
  have hy_eq : y t = x a + ∫ s in a..t, stateTransitionMatrix A a s *ᵥ f s := by
    rw [hftc, hya]
    abel
  have hint_as : IntervalIntegrable (fun s ↦ stateTransitionMatrix A a s *ᵥ f s) volume a t := by
    have hf_at : IntervalIntegrable f volume a t :=
      hf.mono_set (Set.uIcc_subset_uIcc Set.left_mem_uIcc (by rwa [Set.uIcc_of_le hab]))
    exact intervalIntegrable_continuousOn_mulVec' hΦa_cont.continuousOn hf_at
  have hcomm :
      (∫ s in a..t, stateTransitionMatrix A t a *ᵥ (stateTransitionMatrix A a s *ᵥ f s)) =
        stateTransitionMatrix A t a *ᵥ ∫ s in a..t, stateTransitionMatrix A a s *ᵥ f s := by
    let L : (n → ℝ) →L[ℝ] (n → ℝ) := (stateTransitionMatrix A t a).mulVecLin.toContinuousLinearMap
    change _ = L (∫ s in a..t, stateTransitionMatrix A a s *ᵥ f s)
    exact L.intervalIntegral_comp_comm hint_as
  calc
    x t = (stateTransitionMatrix A t a * stateTransitionMatrix A a t) *ᵥ x t := by
      rw [stateTransitionMatrix_mul_swap hA t a, one_mulVec]
    _ = stateTransitionMatrix A t a *ᵥ y t := by rw [← Matrix.mulVec_mulVec]
    _ = stateTransitionMatrix A t a *ᵥ (x a + ∫ s in a..t, stateTransitionMatrix A a s *ᵥ f s) := by
      rw [hy_eq]
    _ = stateTransitionMatrix A t a *ᵥ x a +
          ∫ s in a..t, stateTransitionMatrix A t a *ᵥ (stateTransitionMatrix A a s *ᵥ f s) := by
      rw [Matrix.mulVec_add, hcomm]
    _ = stateTransitionMatrix A t a *ᵥ x a +
          ∫ s in a..t, stateTransitionMatrix A t s *ᵥ f s := by
      congr 1
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      rw [Matrix.mulVec_mulVec, stateTransitionMatrix_mul_stateTransitionMatrix hA t a s]

end StateTransitionMatrix

/-! ### 2. Time-varying controllability and Gramian characterization -/

section TimeVaryingControllability

open scoped Matrix.Norms.L2Operator

private noncomputable def transposeLinearIsometryLTV {n : Type*} [Fintype n] [DecidableEq n] :
    Matrix n n ℝ →ₗᵢ[ℝ] Matrix n n ℝ where
  toLinearMap := (Matrix.transposeLinearEquiv n n ℝ ℝ).toLinearMap
  norm_map' M := by
    change ‖Mᵀ‖ = ‖M‖
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using Matrix.l2_opNorm_conjTranspose M

variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]

/-- Continuous-time controllability of $\dot{x}(t) = A(t) x(t) + B(t) u(t)$ on $[t_0, t_f]$:
for every initial state $x_0 \in \mathbb{R}^n$, there exists a continuous control
$u : \mathbb{R} \to \mathbb{R}^m$ whose trajectory $x$ (continuous on $\mathbb{R}$ with
$\dot{x}(t) = A(t) x(t) + B(t) u(t)$ everywhere) satisfies $x(t_0) = x_0$ and $x(t_f) = 0$. -/
def IsContinuousControllableOn (A : ℝ → Matrix n n ℝ) (B : ℝ → Matrix n m ℝ) (t₀ t_f : ℝ) :
    Prop :=
  ∀ x₀ : n → ℝ, ∃ (u : ℝ → m → ℝ) (x : ℝ → n → ℝ), Continuous u ∧ x t₀ = x₀ ∧ x t_f = 0 ∧
    ∀ t : ℝ, HasDerivAt x (A t *ᵥ x t + B t *ᵥ u t) t

omit [DecidableEq n] in
/-- Defining proposition for `Matrix.IsContinuousControllableOn`. -/
theorem isContinuousControllableOn_def (A : ℝ → Matrix n n ℝ) (B : ℝ → Matrix n m ℝ)
    (t₀ t_f : ℝ) :
    IsContinuousControllableOn A B t₀ t_f =
      (∀ x₀ : n → ℝ, ∃ (u : ℝ → m → ℝ) (x : ℝ → n → ℝ), Continuous u ∧ x t₀ = x₀ ∧ x t_f = 0 ∧
        ∀ t : ℝ, HasDerivAt x (A t *ᵥ x t + B t *ᵥ u t) t) := rfl

/-- The time-varying continuous-time controllability Gramian on $[t_0, t_f]$:
$W_c(A, B; t_0, t_f) = \int_{t_0}^{t_f} \Phi_A(t_0, s) B(s) B(s)^\top \Phi_A(t_0, s)^\top\,ds$. -/
noncomputable def timeVaryingGramian (A : ℝ → Matrix n n ℝ) (B : ℝ → Matrix n m ℝ)
    (t₀ t_f : ℝ) : Matrix n n ℝ :=
  ∫ s in t₀..t_f,
    stateTransitionMatrix A t₀ s * B s * (B s)ᵀ * (stateTransitionMatrix A t₀ s)ᵀ

/-- Defining integral formula for `Matrix.timeVaryingGramian`. -/
theorem timeVaryingGramian_def (A : ℝ → Matrix n n ℝ) (B : ℝ → Matrix n m ℝ) (t₀ t_f : ℝ) :
    timeVaryingGramian A B t₀ t_f =
      ∫ s in t₀..t_f,
        stateTransitionMatrix A t₀ s * B s * (B s)ᵀ * (stateTransitionMatrix A t₀ s)ᵀ := rfl

/-- On a degenerate interval $[t_0, t_0]$, `Matrix.timeVaryingGramian` vanishes. -/
@[simp, grind =]
lemma timeVaryingGramian_self (A : ℝ → Matrix n n ℝ) (B : ℝ → Matrix n m ℝ) (t₀ : ℝ) :
    timeVaryingGramian A B t₀ t₀ = 0 := by
  simp [timeVaryingGramian]

/-- With identically zero input matrix $B = 0$, `Matrix.timeVaryingGramian` vanishes. -/
@[simp]
lemma timeVaryingGramian_zero_right (A : ℝ → Matrix n n ℝ) (t₀ t_f : ℝ) :
    timeVaryingGramian A (0 : ℝ → Matrix n m ℝ) t₀ t_f = 0 := by
  simp [timeVaryingGramian]

/-- Transposing `Matrix.timeVaryingGramian` leaves it unchanged. -/
@[simp]
lemma transpose_timeVaryingGramian (A : ℝ → Matrix n n ℝ) (B : ℝ → Matrix n m ℝ) (t₀ t_f : ℝ) :
    (timeVaryingGramian A B t₀ t_f)ᵀ = timeVaryingGramian A B t₀ t_f := by
  change transposeLinearIsometryLTV (timeVaryingGramian A B t₀ t_f) = _
  rw [timeVaryingGramian_def, ← transposeLinearIsometryLTV.intervalIntegral_comp_comm]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  change (stateTransitionMatrix A t₀ s * B s * (B s)ᵀ * (stateTransitionMatrix A t₀ s)ᵀ)ᵀ = _
  rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, Matrix.transpose_transpose, Matrix.mul_assoc, Matrix.mul_assoc]

/-- The time-varying continuous-time controllability Gramian is symmetric. -/
theorem isSymm_timeVaryingGramian (A : ℝ → Matrix n n ℝ) (B : ℝ → Matrix n m ℝ) (t₀ t_f : ℝ) :
    (timeVaryingGramian A B t₀ t_f).IsSymm :=
  transpose_timeVaryingGramian A B t₀ t_f

private lemma continuous_timeVaryingGramianIntegrand {A : ℝ → Matrix n n ℝ} {B : ℝ → Matrix n m ℝ}
    (hA : Continuous A) (hB : Continuous B) (t₀ : ℝ) :
    Continuous fun s : ℝ ↦
      stateTransitionMatrix A t₀ s * B s * (B s)ᵀ * (stateTransitionMatrix A t₀ s)ᵀ := by
  have hΦ : Continuous fun s : ℝ ↦ stateTransitionMatrix A t₀ s :=
    (continuous_stateTransitionMatrix hA).comp (continuous_const.prodMk continuous_id)
  have hΦT : Continuous fun s : ℝ ↦ (stateTransitionMatrix A t₀ s)ᵀ :=
    continuous_pi fun j ↦ continuous_pi fun i ↦
      (continuous_apply j).comp ((continuous_apply i : Continuous fun M : Matrix n n ℝ ↦ M i)
        |>.comp hΦ)
  have hBBT : Continuous fun s : ℝ ↦ B s * (B s)ᵀ := by
    refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
    change Continuous fun s : ℝ ↦ ∑ k : m, B s i k * (B s)ᵀ k j
    refine continuous_finsetSum _ fun k _ ↦ ?_
    exact (((continuous_apply k).comp
      ((continuous_apply i : Continuous fun M : Matrix n m ℝ ↦ M i).comp hB))).mul
      ((continuous_apply k).comp
        ((continuous_apply j : Continuous fun M : Matrix n m ℝ ↦ M j).comp hB))
  have heq : (fun s : ℝ ↦
      stateTransitionMatrix A t₀ s * B s * (B s)ᵀ * (stateTransitionMatrix A t₀ s)ᵀ) =
      fun s : ℝ ↦ stateTransitionMatrix A t₀ s * (B s * (B s)ᵀ) *
        (stateTransitionMatrix A t₀ s)ᵀ := by
    funext s
    rw [Matrix.mul_assoc (stateTransitionMatrix A t₀ s) (B s) (B s)ᵀ]
  rw [heq]
  exact (hΦ.mul hBBT).mul hΦT

/-- Quadratic form identity for `Matrix.timeVaryingGramian`: for continuous $A, B$,
$x \cdot (W_c(A, B; t_0, t_f) x) = \int_{t_0}^{t_f} \|B(s)^\top \Phi_A(t_0, s)^\top x\|_2^2\,ds$.
-/
theorem dotProduct_timeVaryingGramian_mulVec {A : ℝ → Matrix n n ℝ} {B : ℝ → Matrix n m ℝ}
    (hA : Continuous A) (hB : Continuous B) (t₀ t_f : ℝ) (x : n → ℝ) :
    x ⬝ᵥ (timeVaryingGramian A B t₀ t_f *ᵥ x) =
      ∫ s in t₀..t_f,
        ((B s)ᵀ *ᵥ ((stateTransitionMatrix A t₀ s)ᵀ *ᵥ x)) ⬝ᵥ
          ((B s)ᵀ *ᵥ ((stateTransitionMatrix A t₀ s)ᵀ *ᵥ x)) := by
  let q : Matrix n n ℝ →ₗ[ℝ] ℝ :=
    { toFun := fun M ↦ x ⬝ᵥ (M *ᵥ x)
      map_add' := fun M₁ M₂ ↦ by rw [add_mulVec, dotProduct_add]
      map_smul' := fun c M ↦ by simp [smul_mulVec, dotProduct_smul] }
  have hint : IntervalIntegrable
      (fun s : ℝ ↦ stateTransitionMatrix A t₀ s * B s * (B s)ᵀ * (stateTransitionMatrix A t₀ s)ᵀ)
      volume t₀ t_f :=
    (continuous_timeVaryingGramianIntegrand hA hB t₀).intervalIntegrable t₀ t_f
  have hcomm := q.toContinuousLinearMap.intervalIntegral_comp_comm hint
  change q.toContinuousLinearMap (timeVaryingGramian A B t₀ t_f) = _
  rw [timeVaryingGramian_def, ← hcomm]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  change x ⬝ᵥ ((stateTransitionMatrix A t₀ s * B s * (B s)ᵀ *
    (stateTransitionMatrix A t₀ s)ᵀ) *ᵥ x) = _
  rw [Matrix.mul_assoc (stateTransitionMatrix A t₀ s * B s) (B s)ᵀ
      (stateTransitionMatrix A t₀ s)ᵀ,
    ← mulVec_mulVec, ← dotProduct_transpose_mulVec, dotProduct_comm, Matrix.transpose_mul,
    ← mulVec_mulVec]

/-- For $t_0 \le t_f$ and continuous $A, B$, `Matrix.timeVaryingGramian A B t₀ t_f` is positive
semidefinite. -/
theorem posSemidef_timeVaryingGramian {A : ℝ → Matrix n n ℝ} {B : ℝ → Matrix n m ℝ}
    (hA : Continuous A) (hB : Continuous B) {t₀ t_f : ℝ} (ht : t₀ ≤ t_f) :
    (timeVaryingGramian A B t₀ t_f).PosSemidef := by
  refine posSemidef_iff_dotProduct_mulVec.mpr
    ⟨isSymm_timeVaryingGramian A B t₀ t_f, fun x ↦ ?_⟩
  rw [star_trivial, dotProduct_timeVaryingGramian_mulVec hA hB t₀ t_f x]
  exact intervalIntegral.integral_nonneg ht fun _ _ ↦ Matrix.dotProduct_self_nonneg _

omit [Fintype m] in
private lemma continuous_adjoint_mulVec {A : ℝ → Matrix n n ℝ} {B : ℝ → Matrix n m ℝ}
    (hA : Continuous A) (hB : Continuous B) (t₀ : ℝ) (x : n → ℝ) :
    Continuous fun s : ℝ ↦ (B s)ᵀ *ᵥ ((stateTransitionMatrix A t₀ s)ᵀ *ᵥ x) := by
  have hΦ : Continuous fun s : ℝ ↦ stateTransitionMatrix A t₀ s :=
    (continuous_stateTransitionMatrix hA).comp (continuous_const.prodMk continuous_id)
  refine continuous_pi fun j ↦ ?_
  change Continuous fun s : ℝ ↦
    ∑ i : n, (B s)ᵀ j i * ∑ k : n, (stateTransitionMatrix A t₀ s)ᵀ i k * x k
  refine continuous_finsetSum _ fun i _ ↦ ?_
  have hBji : Continuous fun s : ℝ ↦ (B s)ᵀ j i :=
    (continuous_apply j).comp ((continuous_apply i : Continuous fun M : Matrix n m ℝ ↦ M i)
      |>.comp hB)
  have hΦik : Continuous fun s : ℝ ↦ ∑ k : n, (stateTransitionMatrix A t₀ s)ᵀ i k * x k := by
    refine continuous_finsetSum _ fun k _ ↦ ?_
    exact (((continuous_apply i).comp
      ((continuous_apply k : Continuous fun M : Matrix n n ℝ ↦ M k).comp hΦ))).mul continuous_const
  exact hBji.mul hΦik

private lemma eq_zero_on_Icc_of_continuous_of_integral_eq_zero {g : ℝ → ℝ} {a b : ℝ}
    (hab : a < b) (hg_cont : Continuous g) (hg_nonneg : ∀ s, 0 ≤ g s)
    (hint : ∫ s in a..b, g s = 0) : ∀ s ∈ Set.Icc a b, g s = 0 := by
  have hg_nonneg_ae : 0 ≤ᵐ[volume.restrict (Set.Ioc a b)] g :=
    Filter.Eventually.of_forall hg_nonneg
  have hae0 : g =ᵐ[volume.restrict (Set.Ioc a b)] 0 :=
    (intervalIntegral.integral_eq_zero_iff_of_le_of_nonneg_ae hab.le hg_nonneg_ae
      (hg_cont.intervalIntegrable a b)).mp hint
  have hclosed : IsClosed {s : ℝ | g s = 0} := isClosed_singleton.preimage hg_cont
  have hg_Ioo : ∀ s ∈ Set.Ioo a b, g s = 0 := by
    intro s hs
    by_contra hne
    have hpos : 0 < g s := lt_of_le_of_ne (hg_nonneg s) (Ne.symm hne)
    have hev : ∀ᶠ r in nhds s, 0 < g r ∧ r ∈ Set.Ioo a b :=
      (hg_cont.continuousAt.eventually (Ioi_mem_nhds hpos)).and (Ioo_mem_nhds hs.1 hs.2)
    obtain ⟨δ, hδpos, hδ⟩ := Metric.eventually_nhds_iff.mp hev
    have hsub : Set.Ioo (s - δ) (s + δ) ⊆ {r : ℝ | g r ≠ 0} ∩ Set.Ioc a b := by
      intro r hr
      have hdist : dist r s < δ := by
        rw [Real.dist_eq, abs_lt]
        exact ⟨by linarith [hr.1], by linarith [hr.2]⟩
      obtain ⟨hgr, hrIoo⟩ := hδ hdist
      exact ⟨hgr.ne', Set.Ioo_subset_Ioc_self hrIoo⟩
    have hzero_set : volume ({r : ℝ | g r ≠ 0} ∩ Set.Ioc a b) = 0 := by
      have h1 : ∀ᵐ r ∂volume, r ∈ Set.Ioc a b → g r = 0 :=
        (ae_restrict_iff' measurableSet_Ioc).mp hae0
      have h1' : volume {r : ℝ | ¬(r ∈ Set.Ioc a b → g r = 0)} = 0 := ae_iff.mp h1
      have heq_set : {r : ℝ | g r ≠ 0} ∩ Set.Ioc a b =
          {r : ℝ | ¬(r ∈ Set.Ioc a b → g r = 0)} := by
        ext r
        simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, ne_eq, not_imp]
        tauto
      rwa [heq_set]
    have hIoo_pos : 0 < volume (Set.Ioo (s - δ) (s + δ)) := by
      rw [Real.volume_Ioo]
      exact ENNReal.ofReal_pos.mpr (by linarith)
    exact (measure_mono hsub |>.trans_eq hzero_set).not_gt hIoo_pos
  have hsub : Set.Icc a b ⊆ {s : ℝ | g s = 0} := by
    rw [← closure_Ioo hab.ne]
    exact closure_minimal (fun s hs ↦ hg_Ioo s hs) hclosed
  exact fun s hs ↦ hsub hs

/-- **Kalman–Silverman LTV controllability Gramian criterion**: for continuous $A, B$ on
$\mathbb{R}$ and $t_0 \le t_f$, the system $\dot{x} = A(t)x + B(t)u$ is controllable on
$[t_0, t_f]$ if and only if `Matrix.timeVaryingGramian A B t₀ t_f` is positive definite. -/
theorem isContinuousControllableOn_iff_posDef_timeVaryingGramian {A : ℝ → Matrix n n ℝ}
    {B : ℝ → Matrix n m ℝ} (hA : Continuous A) (hB : Continuous B) {t₀ t_f : ℝ} (ht : t₀ ≤ t_f) :
    IsContinuousControllableOn A B t₀ t_f ↔ (timeVaryingGramian A B t₀ t_f).PosDef := by
  constructor
  · intro hctrl
    refine posDef_iff_dotProduct_mulVec.mpr
      ⟨isSymm_timeVaryingGramian A B t₀ t_f, fun x hx ↦ ?_⟩
    rw [star_trivial, dotProduct_timeVaryingGramian_mulVec hA hB t₀ t_f x]
    set g : ℝ → ℝ := fun s ↦
      ((B s)ᵀ *ᵥ ((stateTransitionMatrix A t₀ s)ᵀ *ᵥ x)) ⬝ᵥ
        ((B s)ᵀ *ᵥ ((stateTransitionMatrix A t₀ s)ᵀ *ᵥ x))
    have hg_cont : Continuous g := by
      have hv := continuous_adjoint_mulVec hA hB t₀ x
      change Continuous fun s : ℝ ↦ ∑ j : m, ((B s)ᵀ *ᵥ ((stateTransitionMatrix A t₀ s)ᵀ *ᵥ x)) j *
        ((B s)ᵀ *ᵥ ((stateTransitionMatrix A t₀ s)ᵀ *ᵥ x)) j
      refine continuous_finsetSum _ fun j _ ↦ ?_
      have hj := (continuous_apply j).comp hv
      exact hj.mul hj
    have hnonneg : 0 ≤ ∫ s in t₀..t_f, g s :=
      intervalIntegral.integral_nonneg ht fun _ _ ↦ Matrix.dotProduct_self_nonneg _
    refine lt_of_le_of_ne hnonneg ?_
    intro hzero
    have hint_zero : ∫ s in t₀..t_f, g s = 0 := hzero.symm
    obtain ⟨u, y, hu_cont, hy₀, hyf, hy_deriv⟩ := hctrl x
    have hy_ac : AbsolutelyContinuousOnInterval y t₀ t_f := by
      have hy_cont_all : Continuous y :=
        continuous_iff_continuousAt.mpr fun s ↦ (hy_deriv s).continuousAt
      have hBu_cont : Continuous fun s ↦ B s *ᵥ u s := by
        refine continuous_pi fun i ↦ ?_
        change Continuous fun s ↦ ∑ j : m, B s i j * u s j
        refine continuous_finsetSum _ fun j _ ↦ ?_
        exact (((continuous_apply j).comp
          ((continuous_apply i : Continuous fun M : Matrix n m ℝ ↦ M i).comp hB))).mul
          ((continuous_apply j).comp hu_cont)
      have hAy_cont : Continuous fun s ↦ A s *ᵥ y s := by
        refine continuous_pi fun i ↦ ?_
        change Continuous fun s ↦ ∑ j : n, A s i j * y s j
        refine continuous_finsetSum _ fun j _ ↦ ?_
        exact (((continuous_apply j).comp
          ((continuous_apply i : Continuous fun M : Matrix n n ℝ ↦ M i).comp hA))).mul
          ((continuous_apply j).comp hy_cont_all)
      have hf_int : IntervalIntegrable (fun s ↦ A s *ᵥ y s + B s *ᵥ u s) volume t₀ t_f :=
        (hAy_cont.add hBu_cont).intervalIntegrable t₀ t_f
      exact hy_cont_all.continuousOn.absolutelyContinuousOnInterval_of_hasDerivAt_off_countable
        Set.countable_empty (fun s _ ↦ hy_deriv s) hf_int
    have hBu_cont : Continuous fun s ↦ B s *ᵥ u s := by
      refine continuous_pi fun i ↦ ?_
      change Continuous fun s ↦ ∑ j : m, B s i j * u s j
      refine continuous_finsetSum _ fun j _ ↦ ?_
      exact (((continuous_apply j).comp
        ((continuous_apply i : Continuous fun M : Matrix n m ℝ ↦ M i).comp hB))).mul
        ((continuous_apply j).comp hu_cont)
    have hduhamel := eq_stateTransitionMatrix_of_ae_hasDerivAt hA ht
      (hBu_cont.intervalIntegrable t₀ t_f) hy_ac
      (Filter.Eventually.of_forall fun s _ ↦ hy_deriv s) t_f (Set.right_mem_Icc.mpr ht)
    have hx_eq : x = - ∫ s in t₀..t_f, stateTransitionMatrix A t₀ s *ᵥ (B s *ᵥ u s) := by
      have h1 : (stateTransitionMatrix A t₀ t_f) *ᵥ y t_f =
          (stateTransitionMatrix A t₀ t_f) *ᵥ
            (stateTransitionMatrix A t_f t₀ *ᵥ x +
              ∫ s in t₀..t_f, stateTransitionMatrix A t_f s *ᵥ (B s *ᵥ u s)) := by
        rw [← hy₀]
        exact congrArg (fun v ↦ stateTransitionMatrix A t₀ t_f *ᵥ v) hduhamel
      rw [hyf, mulVec_zero, mulVec_add, mulVec_mulVec, stateTransitionMatrix_mul_swap hA t₀ t_f,
        one_mulVec] at h1
      have hint_fs : IntervalIntegrable
          (fun s ↦ stateTransitionMatrix A t_f s *ᵥ (B s *ᵥ u s)) volume t₀ t_f :=
        intervalIntegrable_continuousOn_mulVec'
          ((continuous_stateTransitionMatrix hA).comp
            (continuous_const.prodMk continuous_id)).continuousOn
          (hBu_cont.intervalIntegrable t₀ t_f)
      have hcomm : stateTransitionMatrix A t₀ t_f *ᵥ
            (∫ s in t₀..t_f, stateTransitionMatrix A t_f s *ᵥ (B s *ᵥ u s)) =
          ∫ s in t₀..t_f, stateTransitionMatrix A t₀ t_f *ᵥ
            (stateTransitionMatrix A t_f s *ᵥ (B s *ᵥ u s)) :=
        ((stateTransitionMatrix A t₀ t_f).mulVecLin.toContinuousLinearMap
          |>.intervalIntegral_comp_comm hint_fs).symm
      rw [hcomm] at h1
      have hcomb : (∫ s in t₀..t_f, stateTransitionMatrix A t₀ t_f *ᵥ
            (stateTransitionMatrix A t_f s *ᵥ (B s *ᵥ u s))) =
          ∫ s in t₀..t_f, stateTransitionMatrix A t₀ s *ᵥ (B s *ᵥ u s) := by
        refine intervalIntegral.integral_congr fun s _ ↦ ?_
        rw [mulVec_mulVec, stateTransitionMatrix_mul_stateTransitionMatrix hA t₀ t_f s]
      rw [hcomb] at h1
      exact eq_neg_of_add_eq_zero_left h1.symm
    have hg_eq_zero : ∀ s ∈ Set.Icc t₀ t_f, g s = 0 := by
      rcases eq_or_lt_of_le ht with rfl | htlt
      · intro s hs
        rw [Set.Icc_self] at hs
        rw [hs]
        obtain ⟨u', y', _, hy₀', hyf', _⟩ := hctrl x
        have hx0 : x = 0 := by rw [← hy₀', hyf']
        simp [g, hx0]
      · exact eq_zero_on_Icc_of_continuous_of_integral_eq_zero htlt hg_cont
          (fun _ ↦ Matrix.dotProduct_self_nonneg _) hint_zero
    have hBu_zero : ∀ s ∈ Set.Icc t₀ t_f, x ⬝ᵥ (stateTransitionMatrix A t₀ s *ᵥ (B s *ᵥ u s)) = 0 :=
      fun s hs ↦ by
        have hgs : ((B s)ᵀ *ᵥ ((stateTransitionMatrix A t₀ s)ᵀ *ᵥ x)) ⬝ᵥ
            ((B s)ᵀ *ᵥ ((stateTransitionMatrix A t₀ s)ᵀ *ᵥ x)) = 0 := hg_eq_zero s hs
        have hv0 : (B s)ᵀ *ᵥ ((stateTransitionMatrix A t₀ s)ᵀ *ᵥ x) = 0 :=
          dotProduct_self_eq_zero.mp hgs
        rw [mulVec_mulVec, ← dotProduct_transpose_mulVec, dotProduct_comm, Matrix.transpose_mul,
          ← mulVec_mulVec, hv0, zero_dotProduct]
    have hint_ΦBu : IntervalIntegrable
        (fun s ↦ stateTransitionMatrix A t₀ s *ᵥ (B s *ᵥ u s)) volume t₀ t_f :=
      intervalIntegrable_continuousOn_mulVec'
        ((continuous_stateTransitionMatrix hA).comp
          (continuous_const.prodMk continuous_id)).continuousOn
        (hBu_cont.intervalIntegrable t₀ t_f)
    let Lx : (n → ℝ) →L[ℝ] ℝ :=
      { toFun := fun v ↦ x ⬝ᵥ v
        map_add' := fun v₁ v₂ ↦ dotProduct_add x v₁ v₂
        map_smul' := fun c v ↦ by simp [dotProduct_smul]
        cont := by
          change Continuous fun v : n → ℝ ↦ ∑ i : n, x i * v i
          refine continuous_finsetSum _ fun i _ ↦ ?_
          exact continuous_const.mul (continuous_apply i) }
    have hdotx : x ⬝ᵥ x = 0 := by
      have hstep : x ⬝ᵥ x = -Lx (∫ s in t₀..t_f, stateTransitionMatrix A t₀ s *ᵥ (B s *ᵥ u s)) := by
        conv_lhs => rhs; rw [hx_eq]
        rw [dotProduct_neg]
        rfl
      rw [hstep, ← Lx.intervalIntegral_comp_comm hint_ΦBu]
      have hzero_int : (∫ s in t₀..t_f, Lx (stateTransitionMatrix A t₀ s *ᵥ (B s *ᵥ u s))) = 0 := by
        have hcongr : (∫ s in t₀..t_f, Lx (stateTransitionMatrix A t₀ s *ᵥ (B s *ᵥ u s))) =
            ∫ _ in t₀..t_f, (0 : ℝ) := by
          refine intervalIntegral.integral_congr fun s hs ↦ ?_
          rw [Set.uIcc_of_le ht] at hs
          exact hBu_zero s hs
        rw [hcongr, intervalIntegral.integral_zero]
      rw [hzero_int, neg_zero]
    exact hx (dotProduct_self_eq_zero.mp hdotx)
  · intro hW x₀
    let W := timeVaryingGramian A B t₀ t_f
    let η : n → ℝ := -(W⁻¹ *ᵥ x₀)
    have hWη : W *ᵥ η = -x₀ := by
      dsimp [η]
      rw [mulVec_neg, mulVec_mulVec,
        Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hW.isUnit), one_mulVec]
    let u : ℝ → m → ℝ := fun s ↦ (B s)ᵀ *ᵥ ((stateTransitionMatrix A t₀ s)ᵀ *ᵥ η)
    have hu_cont : Continuous u := continuous_adjoint_mulVec hA hB t₀ η
    let f : ℝ → n → ℝ := fun s ↦ B s *ᵥ u s
    have hf_cont : Continuous f := by
      refine continuous_pi fun i ↦ ?_
      change Continuous fun s ↦ ∑ j : m, B s i j * u s j
      refine continuous_finsetSum _ fun j _ ↦ ?_
      exact (((continuous_apply j).comp
        ((continuous_apply i : Continuous fun M : Matrix n m ℝ ↦ M i).comp hB))).mul
        ((continuous_apply j).comp hu_cont)
    let x : ℝ → n → ℝ := fun τ ↦
      stateTransitionMatrix A τ t₀ *ᵥ x₀ + ∫ s in t₀..τ, stateTransitionMatrix A τ s *ᵥ f s
    refine ⟨u, x, hu_cont, ?_, ?_, fun τ ↦ ?_⟩
    · simp [x, stateTransitionMatrix_self hA t₀]
    · have hint_Bu : IntervalIntegrable
          (fun s ↦ stateTransitionMatrix A t₀ s *ᵥ (B s *ᵥ u s)) volume t₀ t_f :=
        intervalIntegrable_continuousOn_mulVec'
          ((continuous_stateTransitionMatrix hA).comp
            (continuous_const.prodMk continuous_id)).continuousOn
          (hf_cont.intervalIntegrable t₀ t_f)
      have hint_W : IntervalIntegrable
          (fun s ↦ stateTransitionMatrix A t₀ s * B s * (B s)ᵀ *
            (stateTransitionMatrix A t₀ s)ᵀ) volume t₀ t_f :=
        (continuous_timeVaryingGramianIntegrand hA hB t₀).intervalIntegrable t₀ t_f
      let evalη : Matrix n n ℝ →L[ℝ] (n → ℝ) :=
        { toFun := fun M ↦ M *ᵥ η
          map_add' := fun M₁ M₂ ↦ add_mulVec M₁ M₂ η
          map_smul' := fun c M ↦ smul_mulVec c M η
          cont := by
            refine continuous_pi fun i ↦ ?_
            change Continuous fun M : Matrix n n ℝ ↦ ∑ j : n, M i j * η j
            refine continuous_finsetSum _ fun j _ ↦ ?_
            exact (((continuous_apply j).comp
              (continuous_apply i : Continuous fun M : Matrix n n ℝ ↦ M i))).mul continuous_const }
      have hgram_eq : (∫ s in t₀..t_f, stateTransitionMatrix A t₀ s *ᵥ (B s *ᵥ u s)) = W *ᵥ η := by
        change _ = evalη (timeVaryingGramian A B t₀ t_f)
        rw [timeVaryingGramian_def, ← evalη.intervalIntegral_comp_comm hint_W]
        refine intervalIntegral.integral_congr fun s _ ↦ ?_
        change stateTransitionMatrix A t₀ s *ᵥ (B s *ᵥ ((B s)ᵀ *ᵥ
          ((stateTransitionMatrix A t₀ s)ᵀ *ᵥ η))) =
            (stateTransitionMatrix A t₀ s * B s * (B s)ᵀ * (stateTransitionMatrix A t₀ s)ᵀ) *ᵥ η
        rw [← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec]
      have hcomm_tf : (∫ s in t₀..t_f, stateTransitionMatrix A t_f s *ᵥ f s) =
          stateTransitionMatrix A t_f t₀ *ᵥ
            (∫ s in t₀..t_f, stateTransitionMatrix A t₀ s *ᵥ (B s *ᵥ u s)) := by
        let L : (n → ℝ) →L[ℝ] (n → ℝ) :=
          (stateTransitionMatrix A t_f t₀).mulVecLin.toContinuousLinearMap
        change _ = L (∫ s in t₀..t_f, stateTransitionMatrix A t₀ s *ᵥ (B s *ᵥ u s))
        rw [← L.intervalIntegral_comp_comm hint_Bu]
        refine intervalIntegral.integral_congr fun s _ ↦ ?_
        change stateTransitionMatrix A t_f s *ᵥ (B s *ᵥ u s) =
          stateTransitionMatrix A t_f t₀ *ᵥ (stateTransitionMatrix A t₀ s *ᵥ (B s *ᵥ u s))
        rw [mulVec_mulVec (B s *ᵥ u s) (stateTransitionMatrix A t_f t₀)
          (stateTransitionMatrix A t₀ s),
          stateTransitionMatrix_mul_stateTransitionMatrix hA t_f t₀ s]
      dsimp only [x]
      rw [hcomm_tf, hgram_eq, hWη, ← mulVec_add, add_neg_cancel, mulVec_zero]
    · exact hasDerivAt_stateTransitionMatrix_mulVec_add_integral hA hf_cont t₀ x₀ τ

/-- Invertibility formulation of the LTV Kalman–Silverman Gramian criterion for $t_0 \le t_f$. -/
theorem isContinuousControllableOn_iff_isUnit_timeVaryingGramian {A : ℝ → Matrix n n ℝ}
    {B : ℝ → Matrix n m ℝ} (hA : Continuous A) (hB : Continuous B) {t₀ t_f : ℝ} (ht : t₀ ≤ t_f) :
    IsContinuousControllableOn A B t₀ t_f ↔ IsUnit (timeVaryingGramian A B t₀ t_f) := by
  rw [isContinuousControllableOn_iff_posDef_timeVaryingGramian hA hB ht]
  refine ⟨fun h ↦ h.isUnit, fun hunit ↦ ?_⟩
  have hpsd := posSemidef_timeVaryingGramian hA hB ht
  refine posDef_iff_dotProduct_mulVec.mpr ⟨hpsd.isHermitian, fun x hx ↦ ?_⟩
  rw [star_trivial]
  have hge : 0 ≤ x ⬝ᵥ (timeVaryingGramian A B t₀ t_f *ᵥ x) := by
    simpa [star_trivial] using hpsd.dotProduct_mulVec_nonneg x
  refine lt_of_le_of_ne hge ?_
  intro hzero
  have hmul : timeVaryingGramian A B t₀ t_f *ᵥ x = 0 :=
    (hpsd.dotProduct_mulVec_zero_iff).mp (by simpa [star_trivial] using hzero.symm)
  have hinv := congrArg (fun v ↦ (timeVaryingGramian A B t₀ t_f)⁻¹ *ᵥ v) hmul
  rw [mulVec_mulVec,
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hunit), one_mulVec,
    mulVec_zero] at hinv
  exact hx hinv

end TimeVaryingControllability

/-! ### 3. Silverman–Meadows controllability matrix and rank criterion -/

section SilvermanMeadows

section Defs
variable {n m : Type*}

/-- Set-restricted Silverman–Meadows matrix sequence defined recursively on $S \subseteq \mathbb{R}$
by $K_0^S(t) = B(t)$ and $K_{j+1}^S(t) = -A(t) K_j^S(t) + \frac{d}{dt|_S} K_j^S(t)$. -/
noncomputable def silvermanMeadowsWithin [Fintype n] (A : ℝ → Matrix n n ℝ)
    (B : ℝ → Matrix n m ℝ) (S : Set ℝ) : ℕ → ℝ → Matrix n m ℝ
  | 0 => B
  | j + 1 => fun t ↦ -(A t * silvermanMeadowsWithin A B S j t) +
      derivWithin (silvermanMeadowsWithin A B S j) S t

/-- Defining recurrence for `Matrix.silvermanMeadowsWithin`. -/
theorem silvermanMeadowsWithin_def [Fintype n] (A : ℝ → Matrix n n ℝ)
    (B : ℝ → Matrix n m ℝ) (S : Set ℝ) :
    (silvermanMeadowsWithin A B S 0 = B) ∧
      (∀ j, silvermanMeadowsWithin A B S (j + 1) = fun t ↦
        -(A t * silvermanMeadowsWithin A B S j t) +
          derivWithin (silvermanMeadowsWithin A B S j) S t) :=
  ⟨rfl, fun _ ↦ rfl⟩

/-- At order $0$, `Matrix.silvermanMeadowsWithin A B S 0` equals `B`. -/
@[simp, grind =]
lemma silvermanMeadowsWithin_zero [Fintype n] (A : ℝ → Matrix n n ℝ) (B : ℝ → Matrix n m ℝ)
    (S : Set ℝ) :
    silvermanMeadowsWithin A B S 0 = B := rfl

/-- Step recurrence for `Matrix.silvermanMeadowsWithin`. -/
@[simp, grind =]
lemma silvermanMeadowsWithin_succ [Fintype n] (A : ℝ → Matrix n n ℝ) (B : ℝ → Matrix n m ℝ)
    (S : Set ℝ) (j : ℕ) (t : ℝ) :
    silvermanMeadowsWithin A B S (j + 1) t =
      -(A t * silvermanMeadowsWithin A B S j t) +
        derivWithin (silvermanMeadowsWithin A B S j) S t := rfl

/-- Global Silverman–Meadows matrix sequence $K_0 = B$, $K_{j+1} = -A K_j + \dot{K}_j$. -/
noncomputable def silvermanMeadows [Fintype n] (A : ℝ → Matrix n n ℝ) (B : ℝ → Matrix n m ℝ) :
    ℕ → ℝ → Matrix n m ℝ
  | 0 => B
  | j + 1 => fun t ↦ -(A t * silvermanMeadows A B j t) + deriv (silvermanMeadows A B j) t

/-- Defining recurrence for `Matrix.silvermanMeadows`. -/
theorem silvermanMeadows_def [Fintype n] (A : ℝ → Matrix n n ℝ) (B : ℝ → Matrix n m ℝ) :
    (silvermanMeadows A B 0 = B) ∧
      (∀ j, silvermanMeadows A B (j + 1) = fun t ↦
        -(A t * silvermanMeadows A B j t) + deriv (silvermanMeadows A B j) t) :=
  ⟨rfl, fun _ ↦ rfl⟩

/-- At order $0$, `Matrix.silvermanMeadows A B 0` equals `B`. -/
@[simp, grind =]
lemma silvermanMeadows_zero [Fintype n] (A : ℝ → Matrix n n ℝ) (B : ℝ → Matrix n m ℝ) :
    silvermanMeadows A B 0 = B := rfl

/-- Step recurrence for `Matrix.silvermanMeadows`. -/
@[simp, grind =]
lemma silvermanMeadows_succ [Fintype n] (A : ℝ → Matrix n n ℝ) (B : ℝ → Matrix n m ℝ)
    (j : ℕ) (t : ℝ) :
    silvermanMeadows A B (j + 1) t =
      -(A t * silvermanMeadows A B j t) + deriv (silvermanMeadows A B j) t := rfl

/-- On $\mathbb{R}$, `silvermanMeadowsWithin A B Set.univ` coincides with `silvermanMeadows A B`. -/
theorem silvermanMeadowsWithin_univ [Fintype n] (A : ℝ → Matrix n n ℝ)
    (B : ℝ → Matrix n m ℝ) (j : ℕ) :
    silvermanMeadowsWithin A B Set.univ j = silvermanMeadows A B j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    funext t
    rw [silvermanMeadowsWithin_succ, ih, silvermanMeadows_succ, derivWithin, deriv,
      fderivWithin_univ]

/-- Stacked Silverman–Meadows block matrix $[K_0 \mid K_1 \mid \cdots \mid K_q]$ with columns
indexed by `Fin (q + 1) × m`. -/
def silvermanMeadowsBlock (K : ℕ → Matrix n m ℝ) (q : ℕ) : Matrix n (Fin (q + 1) × m) ℝ :=
  Matrix.of fun i p ↦ K (p.1 : ℕ) i p.2

/-- Defining formula for `Matrix.silvermanMeadowsBlock`. -/
theorem silvermanMeadowsBlock_def (K : ℕ → Matrix n m ℝ) (q : ℕ) :
    silvermanMeadowsBlock K q = Matrix.of fun i p ↦ K (p.1 : ℕ) i p.2 := rfl

/-- Entrywise evaluation of `Matrix.silvermanMeadowsBlock`. -/
@[simp, grind =]
lemma silvermanMeadowsBlock_apply (K : ℕ → Matrix n m ℝ) (q : ℕ) (i : n) (p : Fin (q + 1) × m) :
    silvermanMeadowsBlock K q i p = K (p.1 : ℕ) i p.2 := rfl

end Defs

section RectangularElem
open scoped Matrix.Norms.Elementwise

variable {n m : Type*} [Fintype n]

private lemma contDiffOn_matrix_mul [Fintype m] {k : ℕ} {S : Set ℝ}
    {M : ℝ → Matrix n n ℝ} {N : ℝ → Matrix n m ℝ}
    (hM : ContDiffOn ℝ k M S) (hN : ContDiffOn ℝ k N S) :
    ContDiffOn ℝ k (fun t ↦ M t * N t) S := by
  change ContDiffOn ℝ (k : WithTop ℕ∞) (fun t i j ↦ (M t * N t) i j) S
  rw [contDiffOn_pi]
  intro i
  rw [contDiffOn_pi]
  intro j
  have heq : (fun t ↦ (M t * N t) i j) = fun t ↦ ∑ s : n, M t i s * N t s j := by
    funext t; simp [Matrix.mul_apply]
  rw [heq]
  refine ContDiffOn.sum fun s _ ↦ ?_
  have hMis : ContDiffOn ℝ (k : WithTop ℕ∞) (fun t ↦ M t i s) S :=
    (contDiffOn_pi.mp ((contDiffOn_pi.mp hM) i)) s
  have hNsj : ContDiffOn ℝ (k : WithTop ℕ∞) (fun t ↦ N t s j) S :=
    (contDiffOn_pi.mp ((contDiffOn_pi.mp hN) s)) j
  exact hMis.mul hNsj

private lemma contDiffOn_silvermanMeadowsWithin [Fintype m] {A : ℝ → Matrix n n ℝ}
    {B : ℝ → Matrix n m ℝ} {S : Set ℝ} (hS : UniqueDiffOn ℝ S) {q j : ℕ} (hj : j ≤ q)
    (hA : ContDiffOn ℝ (q - 1 : ℕ) A S) (hB : ContDiffOn ℝ q B S) :
    ContDiffOn ℝ (q - j : ℕ) (silvermanMeadowsWithin A B S j) S := by
  induction j with
  | zero => simpa using hB
  | succ j ih =>
    have ihj := ih (Nat.le_of_succ_le hj)
    have hq_pos : 1 ≤ q - j := Nat.le_sub_of_add_le (by omega)
    have hA' : ContDiffOn ℝ (q - (j + 1) : ℕ) A S :=
      hA.of_le (by exact_mod_cast (by omega : q - (j + 1) ≤ q - 1))
    have hK_le : ContDiffOn ℝ (q - (j + 1) : ℕ) (silvermanMeadowsWithin A B S j) S :=
      ihj.of_le (by exact_mod_cast (by omega : q - (j + 1) ≤ q - j))
    have hdK : ContDiffOn ℝ (q - (j + 1) : ℕ) (derivWithin (silvermanMeadowsWithin A B S j) S) S :=
      ihj.derivWithin hS (by exact_mod_cast (by omega : q - (j + 1) + 1 ≤ q - j))
    have hmul : ContDiffOn ℝ (q - (j + 1) : ℕ)
        (fun t ↦ -(A t * silvermanMeadowsWithin A B S j t)) S :=
      (contDiffOn_matrix_mul hA' hK_le).neg
    exact hmul.add hdK

private lemma hasDerivWithinAt_matrix_mul [Finite m] {M : ℝ → Matrix n n ℝ} {N : ℝ → Matrix n m ℝ}
    {M' : Matrix n n ℝ} {N' : Matrix n m ℝ} {S : Set ℝ} {t : ℝ}
    (hM : HasDerivWithinAt M M' S t) (hN : HasDerivWithinAt N N' S t) :
    HasDerivWithinAt (fun s ↦ M s * N s) (M' * N t + M t * N') S t := by
  cases nonempty_fintype m
  change HasDerivWithinAt (fun s i j ↦ (M s * N s) i j) (fun i j ↦ (M' * N t + M t * N') i j) S t
  rw [hasDerivWithinAt_pi]; intro i; rw [hasDerivWithinAt_pi]; intro j
  have heq : (fun s ↦ (M s * N s) i j) = fun s ↦ ∑ k : n, M s i k * N s k j := by
    funext s; simp [Matrix.mul_apply]
  rw [heq]
  have hterm : ∀ k : n, HasDerivWithinAt (fun s ↦ M s i k * N s k j)
      (M' i k * N t k j + M t i k * N' k j) S t := fun k ↦
    ((hasDerivWithinAt_pi.mp ((hasDerivWithinAt_pi.mp hM) i)) k).mul
      ((hasDerivWithinAt_pi.mp ((hasDerivWithinAt_pi.mp hN) k)) j)
  refine (HasDerivWithinAt.fun_sum fun k _ ↦ hterm k).congr_deriv ?_
  simp [Matrix.mul_apply, Finset.sum_add_distrib]

private lemma hasDerivAt_stateTransitionMatrix_right_elem [DecidableEq n]
    {A : ℝ → Matrix n n ℝ} (hA : Continuous A) (t₀ t : ℝ) :
    HasDerivWithinAt (fun s ↦ stateTransitionMatrix A t₀ s)
      (-(stateTransitionMatrix A t₀ t * A t)) univ t := by
  have hd_op := hasDerivAt_stateTransitionMatrix_right hA t₀ t
  change HasDerivWithinAt (fun s i j ↦ stateTransitionMatrix A t₀ s i j)
    (fun i j ↦ (-(stateTransitionMatrix A t₀ t * A t)) i j) univ t
  rw [hasDerivWithinAt_pi]; intro i; rw [hasDerivWithinAt_pi]; intro j
  exact (hasDerivAt_pi.mp (hasDerivAt_pi.mp hd_op i) j).hasDerivWithinAt

/-- Fundamental propagator–Silverman–Meadows differentiation identity on $S$
(`UniqueDiffOn ℝ S`): for $j < q$ and $B \in C^q(S)$, $A \in C^{q-1}(S)$,
$\frac{d}{dt|_S} \bigl(\Phi_A(t_0, t) K_j^S(t)\bigr) = \Phi_A(t_0, t) K_{j+1}^S(t)$ on $S$. -/
theorem hasDerivWithinAt_stateTransitionMatrix_mul_silvermanMeadowsWithin [Fintype m]
    [DecidableEq n] {A : ℝ → Matrix n n ℝ} {B : ℝ → Matrix n m ℝ} {S : Set ℝ}
    (hS : UniqueDiffOn ℝ S) (hA_cont : Continuous A) {q : ℕ}
    (hA : ContDiffOn ℝ (q - 1 : ℕ) A S) (hB : ContDiffOn ℝ q B S)
    (t₀ : ℝ) {j : ℕ} (hj : j < q) {t : ℝ} (ht : t ∈ S) :
    HasDerivWithinAt (fun s ↦ stateTransitionMatrix A t₀ s * silvermanMeadowsWithin A B S j s)
      (stateTransitionMatrix A t₀ t * silvermanMeadowsWithin A B S (j + 1) t) S t := by
  have hK_cd : ContDiffOn ℝ (q - j : ℕ) (silvermanMeadowsWithin A B S j) S :=
    contDiffOn_silvermanMeadowsWithin hS hj.le hA hB
  have hK_deriv : HasDerivWithinAt (silvermanMeadowsWithin A B S j)
      (derivWithin (silvermanMeadowsWithin A B S j) S t) S t :=
    ((hK_cd.of_le (by exact_mod_cast (by omega : 1 ≤ q - j))).differentiableOn
      one_ne_zero t ht).hasDerivWithinAt
  have hΦ_deriv : HasDerivWithinAt (fun s ↦ stateTransitionMatrix A t₀ s)
      (-(stateTransitionMatrix A t₀ t * A t)) S t :=
    (hasDerivAt_stateTransitionMatrix_right_elem hA_cont t₀ t).mono (subset_univ S)
  refine (hasDerivWithinAt_matrix_mul hΦ_deriv hK_deriv).congr_deriv ?_
  rw [silvermanMeadowsWithin_succ, Matrix.mul_add, Matrix.mul_neg, Matrix.neg_mul,
    Matrix.mul_assoc, neg_add_eq_sub, sub_eq_neg_add]

/-- **Silverman–Meadows controllability rank criterion (interval form)**: if $q \in \mathbb{N}$,
$A$ is continuous on $\mathbb{R}$ and $C^{q-1}$ on $[t_0, t_f]$ ($t_0 < t_f$), $B$ is $C^q$ on
$[t_0, t_f]$, and at some $t_c \in [t_0, t_f]$ the stacked matrix
$[K_0(t_c) \mid \cdots \mid K_q(t_c)]$ (computed within $[t_0, t_f]$) has rank $n$, then
$(A, B)$ is controllable on $[t_0, t_f]$. -/
theorem isContinuousControllableOn_of_silvermanMeadowsWithin_rank [Fintype m]
    {A : ℝ → Matrix n n ℝ} {B : ℝ → Matrix n m ℝ} (hA_cont : Continuous A) (hB_cont : Continuous B)
    {t₀ t_f t_c : ℝ} (ht : t₀ < t_f) (htc : t_c ∈ Set.Icc t₀ t_f) {q : ℕ}
    (hA : ContDiffOn ℝ (q - 1 : ℕ) A (Set.Icc t₀ t_f))
    (hB : ContDiffOn ℝ q B (Set.Icc t₀ t_f))
    (hrank : (silvermanMeadowsBlock (fun j ↦ silvermanMeadowsWithin A B (Set.Icc t₀ t_f) j t_c)
      q).rank = Fintype.card n) :
    IsContinuousControllableOn A B t₀ t_f := by
  classical
  rw [isContinuousControllableOn_iff_posDef_timeVaryingGramian hA_cont hB_cont ht.le]
  refine posDef_iff_dotProduct_mulVec.mpr
    ⟨isSymm_timeVaryingGramian A B t₀ t_f, fun x hx ↦ ?_⟩
  rw [star_trivial, dotProduct_timeVaryingGramian_mulVec hA_cont hB_cont t₀ t_f x]
  set g : ℝ → ℝ := fun s ↦
    ((B s)ᵀ *ᵥ ((stateTransitionMatrix A t₀ s)ᵀ *ᵥ x)) ⬝ᵥ
      ((B s)ᵀ *ᵥ ((stateTransitionMatrix A t₀ s)ᵀ *ᵥ x))
  have hg_cont : Continuous g := by
    have hv := continuous_adjoint_mulVec hA_cont hB_cont t₀ x
    change Continuous fun s : ℝ ↦ ∑ j : m, ((B s)ᵀ *ᵥ ((stateTransitionMatrix A t₀ s)ᵀ *ᵥ x)) j *
      ((B s)ᵀ *ᵥ ((stateTransitionMatrix A t₀ s)ᵀ *ᵥ x)) j
    refine continuous_finsetSum _ fun j _ ↦ ?_
    have hj := (continuous_apply j).comp hv
    exact hj.mul hj
  have hnonneg : 0 ≤ ∫ s in t₀..t_f, g s :=
    intervalIntegral.integral_nonneg ht.le fun _ _ ↦ dotProduct_self_nonneg _
  refine lt_of_le_of_ne hnonneg ?_
  intro hzero
  have hg_eq_zero : ∀ s ∈ Set.Icc t₀ t_f, g s = 0 :=
    eq_zero_on_Icc_of_continuous_of_integral_eq_zero ht hg_cont
      (fun _ ↦ dotProduct_self_nonneg _) hzero.symm
  have hbase : ∀ s ∈ Set.Icc t₀ t_f, (stateTransitionMatrix A t₀ s * B s)ᵀ *ᵥ x = 0 := by
    intro s hs
    have hdot := dotProduct_self_eq_zero.mp (hg_eq_zero s hs)
    rwa [Matrix.transpose_mul, ← mulVec_mulVec]
  have hS : UniqueDiffOn ℝ (Set.Icc t₀ t_f) := uniqueDiffOn_Icc ht
  have hiter : ∀ j ≤ q, ∀ s ∈ Set.Icc t₀ t_f,
      (stateTransitionMatrix A t₀ s * silvermanMeadowsWithin A B (Set.Icc t₀ t_f) j s)ᵀ *ᵥ x =
        0 := by
    intro j hj
    induction j with
    | zero => simpa using hbase
    | succ j ih =>
      intro s hs
      have ihj := ih (Nat.le_of_succ_le hj)
      let F : ℝ → Matrix m n ℝ := fun r ↦
        (stateTransitionMatrix A t₀ r * silvermanMeadowsWithin A B (Set.Icc t₀ t_f) j r)ᵀ
      have hFx_deriv0 : HasDerivWithinAt (fun r ↦ F r *ᵥ x) 0 (Set.Icc t₀ t_f) s :=
        (hasDerivWithinAt_const s (Set.Icc t₀ t_f) (0 : m → ℝ)).congr
          (fun r hr ↦ ihj r hr) (ihj s hs)
      have hM_deriv := hasDerivWithinAt_stateTransitionMatrix_mul_silvermanMeadowsWithin hS hA_cont
        hA hB t₀ (by omega : j < q) hs
      have hFT_deriv : HasDerivWithinAt F
          ((stateTransitionMatrix A t₀ s * silvermanMeadowsWithin A B (Set.Icc t₀ t_f) (j + 1) s)ᵀ)
          (Set.Icc t₀ t_f) s := by
        change HasDerivWithinAt (fun r a b ↦ (stateTransitionMatrix A t₀ r *
          silvermanMeadowsWithin A B (Set.Icc t₀ t_f) j r) b a)
          (fun a b ↦ (stateTransitionMatrix A t₀ s *
            silvermanMeadowsWithin A B (Set.Icc t₀ t_f) (j + 1) s) b a)
          (Set.Icc t₀ t_f) s
        rw [hasDerivWithinAt_pi]; intro a; rw [hasDerivWithinAt_pi]; intro b
        exact (hasDerivWithinAt_pi.mp ((hasDerivWithinAt_pi.mp hM_deriv) b)) a
      have hFx_deriv1 : HasDerivWithinAt (fun r ↦ F r *ᵥ x)
          ((stateTransitionMatrix A t₀ s * silvermanMeadowsWithin A B (Set.Icc t₀ t_f) (j + 1) s)ᵀ
            *ᵥ x)
          (Set.Icc t₀ t_f) s := by
        rw [hasDerivWithinAt_pi]; intro a
        have heq : (fun r ↦ (F r *ᵥ x) a) = fun r ↦ ∑ b : n, F r a b * x b := by
          funext r; simp [Matrix.mulVec, dotProduct]
        rw [heq]
        refine (HasDerivWithinAt.fun_sum fun b _ ↦
          ((hasDerivWithinAt_pi.mp ((hasDerivWithinAt_pi.mp hFT_deriv) a)) b).mul_const (x b))
          |>.congr_deriv ?_
        simp [Matrix.mulVec, dotProduct]
      exact (hFx_deriv1.derivWithin (hS s hs)).symm.trans (hFx_deriv0.derivWithin (hS s hs))
  let M : Matrix n (Fin (q + 1) × m) ℝ :=
    silvermanMeadowsBlock (fun j ↦ silvermanMeadowsWithin A B (Set.Icc t₀ t_f) j t_c) q
  have hM_inj : Function.Injective Mᵀ.mulVec := by
    have hrT : Mᵀ.rank = Fintype.card n := by rw [Matrix.rank_transpose, hrank]
    exact (Matrix.rank_eq_card_iff_mulVec_injective Mᵀ).mp hrT
  have hMx : Mᵀ *ᵥ ((stateTransitionMatrix A t₀ t_c)ᵀ *ᵥ x) = 0 := by
    ext p
    have hp := congrFun (hiter p.1 (Nat.le_of_lt_succ p.1.isLt) t_c htc) p.2
    have hlhs : (Mᵀ *ᵥ ((stateTransitionMatrix A t₀ t_c)ᵀ *ᵥ x)) p =
        ((stateTransitionMatrix A t₀ t_c *
          silvermanMeadowsWithin A B (Set.Icc t₀ t_f) p.1 t_c)ᵀ *ᵥ x) p.2 := by
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, silvermanMeadowsBlock_apply, M]
      have hmul : ∀ i : n, (stateTransitionMatrix A t₀ t_c *
          silvermanMeadowsWithin A B (Set.Icc t₀ t_f) p.1 t_c) i p.2 =
          ∑ k : n, stateTransitionMatrix A t₀ t_c i k *
            silvermanMeadowsWithin A B (Set.Icc t₀ t_f) p.1 t_c k p.2 :=
        fun i ↦ Matrix.mul_apply
      simp_rw [hmul, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    rw [hlhs, hp, Pi.zero_apply, Pi.zero_apply]
  have hy0 : (stateTransitionMatrix A t₀ t_c)ᵀ *ᵥ x = 0 := hM_inj (by simpa using hMx)
  have hx0 : x = 0 := by
    have hT : (stateTransitionMatrix A t_c t₀)ᵀ * (stateTransitionMatrix A t₀ t_c)ᵀ = 1 := by
      rw [← Matrix.transpose_mul, stateTransitionMatrix_mul_swap hA_cont t₀ t_c,
        Matrix.transpose_one]
    calc
      x = 1 *ᵥ x := (one_mulVec x).symm
      _ = ((stateTransitionMatrix A t_c t₀)ᵀ * (stateTransitionMatrix A t₀ t_c)ᵀ) *ᵥ x := by
        rw [hT]
      _ = (stateTransitionMatrix A t_c t₀)ᵀ *ᵥ ((stateTransitionMatrix A t₀ t_c)ᵀ *ᵥ x) := by
        rw [mulVec_mulVec]
      _ = 0 := by rw [hy0, mulVec_zero]
  exact hx hx0

/-- **Silverman–Meadows controllability rank criterion (open-interval form)** using global
ordinary derivatives `Matrix.silvermanMeadows`. -/
theorem isContinuousControllableOn_of_silvermanMeadows_rank [Fintype m]
    {A : ℝ → Matrix n n ℝ} {B : ℝ → Matrix n m ℝ} (hA_cont : Continuous A) (hB_cont : Continuous B)
    {t₀ t_f t_c : ℝ} (ht : t₀ < t_f) (htc : t_c ∈ Set.Ioo t₀ t_f) {q : ℕ}
    (hA : ContDiffOn ℝ (q - 1 : ℕ) A (Set.Icc t₀ t_f))
    (hB : ContDiffOn ℝ q B (Set.Icc t₀ t_f))
    (hrank : (silvermanMeadowsBlock (fun j ↦ silvermanMeadows A B j t_c) q).rank =
      Fintype.card n) :
    IsContinuousControllableOn A B t₀ t_f := by
  have heq : ∀ j ≤ q, ∀ t ∈ Set.Ioo t₀ t_f,
      silvermanMeadowsWithin A B (Set.Icc t₀ t_f) j t = silvermanMeadows A B j t := by
    intro j hj
    induction j with
    | zero => intro t _; rfl
    | succ j ih =>
      intro t htoo
      have ihj := ih (Nat.le_of_succ_le hj)
      rw [silvermanMeadowsWithin_succ, silvermanMeadows_succ]
      have hsub : silvermanMeadowsWithin A B (Set.Icc t₀ t_f) j =ᶠ[nhds t]
          silvermanMeadows A B j := by
        filter_upwards [Ioo_mem_nhds htoo.1 htoo.2] with r hr
        exact ihj r hr
      have hderiv : derivWithin (silvermanMeadowsWithin A B (Set.Icc t₀ t_f) j)
            (Set.Icc t₀ t_f) t = deriv (silvermanMeadows A B j) t := by
        have hdw : derivWithin (silvermanMeadowsWithin A B (Set.Icc t₀ t_f) j)
            (Set.Icc t₀ t_f) t = deriv (silvermanMeadowsWithin A B (Set.Icc t₀ t_f) j) t :=
          derivWithin_of_mem_nhds (Icc_mem_nhds htoo.1 htoo.2)
        rw [hdw]
        exact hsub.deriv_eq
      rw [ihj t htoo, hderiv]
  have hblock :
      silvermanMeadowsBlock (fun j ↦ silvermanMeadowsWithin A B (Set.Icc t₀ t_f) j t_c) q =
        silvermanMeadowsBlock (fun j ↦ silvermanMeadows A B j t_c) q := by
    ext i p
    simp only [silvermanMeadowsBlock_apply]
    rw [heq p.1 (Nat.le_of_lt_succ p.1.isLt) t_c htc]
  exact isContinuousControllableOn_of_silvermanMeadowsWithin_rank hA_cont hB_cont ht
    (Set.Ioo_subset_Icc_self htc) hA hB (hblock ▸ hrank)

/-- For constant $(A, B)$, `Matrix.silvermanMeadows` yields $(-1)^j A^j B$. -/
theorem silvermanMeadows_const [DecidableEq n] (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (j : ℕ) (t : ℝ) :
    silvermanMeadows (fun _ ↦ A) (fun _ ↦ B) j t = (-1 : ℝ) ^ j • (A ^ j * B) := by
  induction j generalizing t with
  | zero => simp [silvermanMeadows_zero]
  | succ j ih =>
    rw [silvermanMeadows_succ, ih t]
    have hconst : deriv (silvermanMeadows (fun _ ↦ A) (fun _ ↦ B) j) t = 0 := by
      have heq : silvermanMeadows (fun _ ↦ A) (fun _ ↦ B) j =
          fun _ ↦ (-1 : ℝ) ^ j • (A ^ j * B) := funext fun s ↦ ih s
      rw [heq]
      simp [deriv, fderiv_const_apply]
    rw [hconst, add_zero, Matrix.mul_smul, ← neg_smul, pow_succ']
    ext i k
    simp only [Matrix.smul_apply, smul_eq_mul, pow_succ']
    rw [Matrix.mul_assoc]
    ring

end RectangularElem

section SquareL2
open scoped Matrix.Norms.L2Operator

variable {n m : Type*} [Fintype n]

private noncomputable def transposeCLM_LTV : Matrix n n ℝ →L[ℝ] Matrix n n ℝ :=
  (Matrix.transposeLinearEquiv n n ℝ ℝ).toLinearMap.toContinuousLinearMap

private lemma hasDerivAt_stateTransitionMatrix_transpose_left [DecidableEq n]
    {A : ℝ → Matrix n n ℝ} (hA : Continuous A) (r t' : ℝ) :
    HasDerivAt (fun τ ↦ (stateTransitionMatrix A τ t')ᵀ)
      ((A r * stateTransitionMatrix A r t')ᵀ) r := by
  simpa [Function.comp_def, transposeCLM_LTV] using
    (transposeCLM_LTV (n := n)).hasFDerivAt.comp_hasDerivAt r
      (hasDerivAt_stateTransitionMatrix_left hA r t')

/-- **Adjoint annihilation along singular arcs**: if $\lambda(t)$ solves the homogeneous adjoint ODE
$\dot{\lambda}(t) = -A(t)^\top \lambda(t)$ on $\mathbb{R}$ and $b(t) \cdot \lambda(t) = 0$ on a
nontrivial open interval $(t', t'')$, and the single-input system $(A, b)$ is controllable on
$[t', t'']$, then $\lambda$ vanishes identically on all of $\mathbb{R}$. -/
theorem eq_zero_of_dotProduct_adjoint_eq_zero_on {A : ℝ → Matrix n n ℝ} (hA : Continuous A)
    {b lmd : ℝ → n → ℝ} (hb : Continuous b)
    (hlmd : ∀ t : ℝ, HasDerivAt lmd (-(A t)ᵀ *ᵥ lmd t) t)
    {t' t'' : ℝ} (ht : t' < t'')
    (hctrl : IsContinuousControllableOn A (fun t ↦ Matrix.replicateCol (Fin 1) (b t)) t' t'')
    (hzero : ∀ t ∈ Set.Ioo t' t'', b t ⬝ᵥ lmd t = 0) :
    ∀ t : ℝ, lmd t = 0 := by
  classical
  let B : ℝ → Matrix n (Fin 1) ℝ := fun t ↦ Matrix.replicateCol (Fin 1) (b t)
  have hB : Continuous B := by
    refine continuous_pi fun i ↦ continuous_pi fun _ ↦ ?_
    exact (continuous_apply i).comp hb
  have hx_eq (s : ℝ) : (stateTransitionMatrix A t' s)ᵀ *ᵥ lmd t' = lmd s := by
    have hconst : ∀ r : ℝ,
        HasDerivAt (fun τ ↦ (stateTransitionMatrix A τ t')ᵀ *ᵥ lmd τ) 0 r := by
      intro r
      have hΦT := hasDerivAt_stateTransitionMatrix_transpose_left hA r t'
      have hd := hasDerivAt_mulVec_of_hasDerivAt hΦT (hlmd r)
      refine hd.congr_deriv ?_
      rw [Matrix.transpose_mul, mulVec_mulVec, Matrix.mul_neg, neg_mulVec, add_neg_cancel]
    have h0 := is_const_of_deriv_eq_zero (fun r ↦ (hconst r).differentiableAt)
      (fun r ↦ (hconst r).deriv) s t'
    have hΦtt : (stateTransitionMatrix A t' t')ᵀ *ᵥ lmd t' = lmd t' := by
      simp [stateTransitionMatrix_self hA t']
    have hs_eq : (stateTransitionMatrix A s t')ᵀ *ᵥ lmd s = lmd t' := h0.trans hΦtt
    have hmul := congrArg (fun v ↦ (stateTransitionMatrix A t' s)ᵀ *ᵥ v) hs_eq
    have hinv : (stateTransitionMatrix A t' s)ᵀ * (stateTransitionMatrix A s t')ᵀ = 1 := by
      rw [← Matrix.transpose_mul, stateTransitionMatrix_mul_swap hA s t', Matrix.transpose_one]
    rw [mulVec_mulVec, hinv, one_mulVec] at hmul
    exact hmul.symm
  have hW_posDef : (timeVaryingGramian A B t' t'').PosDef :=
    (isContinuousControllableOn_iff_posDef_timeVaryingGramian hA hB ht.le).mp hctrl
  set g : ℝ → ℝ := fun s ↦
    ((B s)ᵀ *ᵥ ((stateTransitionMatrix A t' s)ᵀ *ᵥ lmd t')) ⬝ᵥ
      ((B s)ᵀ *ᵥ ((stateTransitionMatrix A t' s)ᵀ *ᵥ lmd t'))
  have hg_cont : Continuous g := by
    have hv := continuous_adjoint_mulVec hA hB t' (lmd t')
    change Continuous fun s : ℝ ↦
      ∑ j : Fin 1, ((B s)ᵀ *ᵥ ((stateTransitionMatrix A t' s)ᵀ *ᵥ lmd t')) j *
        ((B s)ᵀ *ᵥ ((stateTransitionMatrix A t' s)ᵀ *ᵥ lmd t')) j
    refine continuous_finsetSum _ fun j _ ↦ ?_
    have hj := (continuous_apply j).comp hv
    exact hj.mul hj
  have hg_Ioo : ∀ s ∈ Set.Ioo t' t'', g s = 0 := by
    intro s hs
    have hBs : (B s)ᵀ *ᵥ ((stateTransitionMatrix A t' s)ᵀ *ᵥ lmd t') = 0 := by
      ext j
      rw [hx_eq s]
      simpa [B, Matrix.mulVec, dotProduct] using hzero s hs
    change _ ⬝ᵥ _ = 0
    rw [hBs, zero_dotProduct]
  have hg_Icc : ∀ s ∈ Set.Icc t' t'', g s = 0 := by
    have hclosed : IsClosed {s : ℝ | g s = 0} := isClosed_singleton.preimage hg_cont
    have hsub : Set.Icc t' t'' ⊆ {s : ℝ | g s = 0} := by
      rw [← closure_Ioo ht.ne]
      exact closure_minimal (fun s hs ↦ hg_Ioo s hs) hclosed
    exact fun s hs ↦ hsub hs
  have hquad_zero : lmd t' ⬝ᵥ (timeVaryingGramian A B t' t'' *ᵥ lmd t') = 0 := by
    rw [dotProduct_timeVaryingGramian_mulVec hA hB t' t'' (lmd t')]
    have hcongr : (∫ s in t'..t'', g s) = ∫ _ in t'..t'', (0 : ℝ) := by
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [Set.uIcc_of_le ht.le] at hs
      exact hg_Icc s hs
    simpa [g] using hcongr.trans intervalIntegral.integral_zero
  have hlmd_t' : lmd t' = 0 := by
    by_contra hne
    have hpos : 0 < lmd t' ⬝ᵥ (timeVaryingGramian A B t' t'' *ᵥ lmd t') := by
      simpa [star_trivial] using hW_posDef.dotProduct_mulVec_pos hne
    linarith
  intro t
  rw [← hx_eq t, hlmd_t', mulVec_zero]

/-- For time-invariant matrices $(A, B)$ and $t_0 < t_f$, continuous-time controllability on
$[t_0, t_f]$ coincides with discrete Kalman controllability `Matrix.IsControllable A B`. -/
theorem isContinuousControllableOn_const_iff [DecidableEq n] [Fintype m]
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {t₀ t_f : ℝ} (ht : t₀ < t_f) :
    IsContinuousControllableOn (fun _ ↦ A) (fun _ ↦ B) t₀ t_f ↔ IsControllable A B := by
  rw [isContinuousControllableOn_iff_posDef_timeVaryingGramian
    continuous_const continuous_const ht.le]
  have hgram : timeVaryingGramian (fun _ ↦ A) (fun _ ↦ B) t₀ t_f =
      NormedSpace.exp (t₀ • A) *
        weightedControllabilityGramian A B (fun _ ↦ 1) t₀ t_f *
        (NormedSpace.exp (t₀ • A))ᵀ := by
    rw [timeVaryingGramian_def, weightedControllabilityGramian_def]
    have hmul : ∀ s : ℝ,
        stateTransitionMatrix (fun _ ↦ A) t₀ s * B * Bᵀ *
            (stateTransitionMatrix (fun _ ↦ A) t₀ s)ᵀ =
          NormedSpace.exp (t₀ • A) *
            ((1 : ℝ) • (NormedSpace.exp ((-s) • A) * B * Bᵀ * NormedSpace.exp ((-s) • Aᵀ))) *
            (NormedSpace.exp (t₀ • A))ᵀ := fun s ↦ by
      rw [one_smul, stateTransitionMatrix_const, sub_eq_add_neg, add_smul,
        Matrix.exp_add_of_commute _ _ (((Commute.refl A).smul_left t₀).smul_right (-s)),
        Matrix.transpose_mul, ← Matrix.exp_transpose, Matrix.transpose_smul]
      simp only [Matrix.mul_assoc]
    simp_rw [hmul]
    let L : Matrix n n ℝ →ₗ[ℝ] Matrix n n ℝ :=
      { toFun := fun M ↦ NormedSpace.exp (t₀ • A) * M * (NormedSpace.exp (t₀ • A))ᵀ
        map_add' := fun M₁ M₂ ↦ by rw [Matrix.mul_add, Matrix.add_mul]
        map_smul' := fun c M ↦ by simp }
    have hint : IntervalIntegrable
        (fun s : ℝ ↦
          (1 : ℝ) • (NormedSpace.exp ((-s) • A) * B * Bᵀ * NormedSpace.exp ((-s) • Aᵀ)))
        volume t₀ t_f := by
      have h1 : Continuous fun s : ℝ ↦ NormedSpace.exp ((-s) • A) :=
        continuous_iff_continuousAt.mpr fun t ↦
          (hasDerivAt_exp_smul_const A (-t)).continuousAt.comp continuous_neg.continuousAt
      have h2 : Continuous fun s : ℝ ↦ NormedSpace.exp ((-s) • Aᵀ) :=
        continuous_iff_continuousAt.mpr fun t ↦
          (hasDerivAt_exp_smul_const Aᵀ (-t)).continuousAt.comp continuous_neg.continuousAt
      have hc : Continuous fun s : ℝ ↦
          NormedSpace.exp ((-s) • A) * (B * Bᵀ) * NormedSpace.exp ((-s) • Aᵀ) :=
        (h1.mul continuous_const).mul h2
      have hce : (fun s : ℝ ↦
            (1 : ℝ) • (NormedSpace.exp ((-s) • A) * B * Bᵀ * NormedSpace.exp ((-s) • Aᵀ))) =
          fun s : ℝ ↦ NormedSpace.exp ((-s) • A) * (B * Bᵀ) * NormedSpace.exp ((-s) • Aᵀ) := by
        funext s; rw [one_smul, Matrix.mul_assoc (NormedSpace.exp ((-s) • A)) B Bᵀ]
      rw [hce]
      exact hc.intervalIntegrable t₀ t_f
    change ∫ s in t₀..t_f, L.toContinuousLinearMap
        ((1 : ℝ) • (NormedSpace.exp ((-s) • A) * B * Bᵀ * NormedSpace.exp ((-s) • Aᵀ))) =
      L.toContinuousLinearMap
        (∫ s in t₀..t_f,
          (1 : ℝ) • (NormedSpace.exp ((-s) • A) * B * Bᵀ * NormedSpace.exp ((-s) • Aᵀ)))
    exact L.toContinuousLinearMap.intervalIntegral_comp_comm hint
  rw [hgram, isControllable_iff_posDef_weightedControllabilityGramian ht continuousOn_const
    (fun _ _ ↦ zero_le_one) ⟨(t₀ + t_f) / 2, ⟨by linarith, by linarith⟩, zero_lt_one⟩]
  let E : Matrix n n ℝ := NormedSpace.exp (t₀ • A)
  have hE_unit : IsUnit E := by
    refine ⟨⟨E, NormedSpace.exp ((-t₀) • A), ?_, ?_⟩, rfl⟩
    · rw [← Matrix.exp_add_of_commute _ _ (((Commute.refl A).smul_left t₀).smul_right (-t₀)),
        ← add_smul, add_neg_cancel, zero_smul, NormedSpace.exp_zero]
    · rw [← Matrix.exp_add_of_commute _ _ (((Commute.refl A).smul_left (-t₀)).smul_right t₀),
        ← add_smul, neg_add_cancel, zero_smul, NormedSpace.exp_zero]
  constructor
  · intro hpos
    have hEinv : E⁻¹ * (E * weightedControllabilityGramian A B (fun _ ↦ 1) t₀ t_f * Eᵀ) * (E⁻¹)ᴴ =
        weightedControllabilityGramian A B (fun _ ↦ 1) t₀ t_f := by
      have h1 : E⁻¹ * E = 1 :=
        Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hE_unit)
      have h2 : Eᵀ * (E⁻¹)ᴴ = 1 := by
        rw [Matrix.conjTranspose_eq_transpose_of_trivial, ← Matrix.transpose_mul, h1,
          Matrix.transpose_one]
      calc
        E⁻¹ * (E * weightedControllabilityGramian A B (fun _ ↦ 1) t₀ t_f * Eᵀ) * (E⁻¹)ᴴ
            = (E⁻¹ * E) * weightedControllabilityGramian A B (fun _ ↦ 1) t₀ t_f *
                (Eᵀ * (E⁻¹)ᴴ) := by
          simp only [Matrix.mul_assoc]
        _ = weightedControllabilityGramian A B (fun _ ↦ 1) t₀ t_f := by
          rw [h1, h2, Matrix.one_mul, Matrix.mul_one]
    rw [← hEinv]
    have hEinv_unit : IsUnit E⁻¹ := (Matrix.isUnit_nonsing_inv_iff).mpr hE_unit
    have hEinv_inj : Function.Injective fun v ↦ Matrix.vecMul v E⁻¹ := fun v₁ v₂ hv ↦ by
      have h := congrArg (fun w ↦ Matrix.vecMul w E) hv
      have hinv1 : E⁻¹ * E = 1 :=
        Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hE_unit)
      simpa [Matrix.vecMul_vecMul, hinv1] using h
    exact hpos.mul_mul_conjTranspose_same hEinv_inj
  · intro hpos
    have hE' : E * weightedControllabilityGramian A B (fun _ ↦ 1) t₀ t_f * Eᵀ =
        E * weightedControllabilityGramian A B (fun _ ↦ 1) t₀ t_f * Eᴴ := by
      rw [Matrix.conjTranspose_eq_transpose_of_trivial]
    rw [hE']
    have hE_inj : Function.Injective fun v ↦ Matrix.vecMul v E := fun v₁ v₂ hv ↦ by
      have h := congrArg (fun w ↦ Matrix.vecMul w E⁻¹) hv
      have hinv2 : E * E⁻¹ = 1 :=
        Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hE_unit)
      simpa [Matrix.vecMul_vecMul, hinv2] using h
    exact hpos.mul_mul_conjTranspose_same hE_inj

end SquareL2

end SilvermanMeadows

/-! ### 4. Concrete LTV and LTI witnesses -/

section Witnesses

open scoped Matrix.Norms.Elementwise

/-- Genuinely time-varying single-input control matrix $B(t) = (1, t)^\top$ on $\mathbb{R}^2$, which
has rank $1 < 2$ at every instant yet is controllable on $[0, 1]$ via $K_1(t) = (0, 1)^\top$. -/
def timeVaryingRampInput (t : ℝ) : Matrix (Fin 2) (Fin 1) ℝ :=
  Matrix.of fun i _ ↦ if i = 0 then 1 else t

/-- Entrywise evaluation of `Matrix.timeVaryingRampInput`. -/
@[simp, grind =]
lemma timeVaryingRampInput_apply (t : ℝ) (i : Fin 2) (j : Fin 1) :
    timeVaryingRampInput t i j = if i = 0 then 1 else t := rfl

/-- The time-varying ramp system $(0, (1, t)^\top)$ is controllable on $[0, 1]$. -/
theorem isContinuousControllableOn_timeVaryingRampInput :
    IsContinuousControllableOn (0 : ℝ → Matrix (Fin 2) (Fin 2) ℝ) timeVaryingRampInput 0 1 := by
  have hB_cont : Continuous timeVaryingRampInput := by
    refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
    fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, timeVaryingRampInput_apply, ↓reduceIte]
      exact continuous_const
    · simp only [Fin.mk_one, Fin.isValue, timeVaryingRampInput_apply, one_ne_zero, ↓reduceIte]
      exact continuous_id
  have hB_cd : ContDiffOn ℝ 1 timeVaryingRampInput (Set.Icc 0 1) := by
    change ContDiffOn ℝ 1 (fun t i j ↦ timeVaryingRampInput t i j) (Set.Icc 0 1)
    rw [contDiffOn_pi]
    intro i
    rw [contDiffOn_pi]
    intro j
    fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, timeVaryingRampInput_apply, ↓reduceIte]
      exact contDiffOn_const
    · simp only [Fin.mk_one, Fin.isValue, timeVaryingRampInput_apply, one_ne_zero, ↓reduceIte]
      exact contDiffOn_id
  have hK0 : silvermanMeadows (0 : ℝ → Matrix (Fin 2) (Fin 2) ℝ) timeVaryingRampInput 0 (1 / 2) =
      timeVaryingRampInput (1 / 2) := rfl
  have hK1 : silvermanMeadows (0 : ℝ → Matrix (Fin 2) (Fin 2) ℝ) timeVaryingRampInput 1 (1 / 2) =
      Matrix.of fun i _ ↦ if i = 0 then 0 else (1 : ℝ) := by
    rw [silvermanMeadows_succ, Pi.zero_apply, Matrix.zero_mul, neg_zero, zero_add]
    have hd : HasDerivAt timeVaryingRampInput
        (Matrix.of fun i _ ↦ if i = 0 then (0 : ℝ) else 1) (1 / 2) := by
      change HasDerivAt (fun s i j ↦ timeVaryingRampInput s i j)
        (fun i _ ↦ if i = 0 then (0 : ℝ) else 1) (1 / 2)
      rw [hasDerivAt_pi]
      intro a
      rw [hasDerivAt_pi]
      intro b
      fin_cases a
      · simpa using hasDerivAt_const (1 / 2 : ℝ) (1 : ℝ)
      · exact hasDerivAt_id' (1 / 2 : ℝ)
    exact hd.deriv
  let M : Matrix (Fin 2) (Fin 2 × Fin 1) ℝ :=
    silvermanMeadowsBlock
      (fun j ↦ silvermanMeadows (0 : ℝ → Matrix (Fin 2) (Fin 2) ℝ) timeVaryingRampInput j (1 / 2)) 1
  have hrank : M.rank = 2 := by
    let c : Fin 2 ↪ Fin 2 × Fin 1 := ⟨fun k ↦ (k, 0), fun a b h ↦ by simpa using h⟩
    have hdet : (M.submatrix (Function.Embedding.refl (Fin 2)) c).det = 1 := by
      rw [Matrix.det_fin_two]
      dsimp only [M, c, Matrix.submatrix_apply, Function.Embedding.refl_apply,
        Function.Embedding.coeFn_mk, silvermanMeadowsBlock_apply]
      change silvermanMeadows 0 timeVaryingRampInput 0 (1 / 2) 0 0 *
          silvermanMeadows 0 timeVaryingRampInput 1 (1 / 2) 1 0 -
        silvermanMeadows 0 timeVaryingRampInput 1 (1 / 2) 0 0 *
          silvermanMeadows 0 timeVaryingRampInput 0 (1 / 2) 1 0 = 1
      rw [hK0, hK1]
      norm_num [timeVaryingRampInput_apply]
    have h2le : 2 ≤ M.rank := by
      rw [Matrix.le_rank_iff_exists_det_submatrix_ne_zero]
      exact ⟨Function.Embedding.refl (Fin 2), c, by rw [hdet]; norm_num⟩
    exact le_antisymm (M.rank_le_card_height.trans (by simp)) h2le
  exact isContinuousControllableOn_of_silvermanMeadows_rank continuous_const hB_cont
    zero_lt_one ⟨by norm_num, by norm_num⟩ contDiffOn_const hB_cd hrank

/-- Negative LTV witness: the constant uncontrollable pair $(I_2, (0, 1)^\top)$ is not
continuously controllable on $[0, 1]$. -/
theorem not_isContinuousControllableOn_one_singleInputFinTwo :
    ¬ IsContinuousControllableOn (fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ))
      (fun _ ↦ singleInputFinTwo) 0 1 := by
  exact (isContinuousControllableOn_const_iff (n := Fin 2) (m := Fin 1) zero_lt_one).not.mpr
    not_isControllable_one_singleInputFinTwo

end Witnesses

end Matrix

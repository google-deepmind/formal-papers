module

public import PaperLib.Optimization.Control.Controllability.ContinuousGramian
public import PaperLib.Optimization.Control.DirectTranscription

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# Zero-Order Hold Discretization of Linear Systems

This module develops continuous-time linear time-invariant (LTI) zero-order hold (ZOH)
discretization, exact trajectory matching on uniform grids, the stacked block-bidiagonal linear
system formulation with unique left-inverse initial-value solution, and unconditional ZOH stability
contrasted with large-step forward Euler instability:

1. **Continuous-time state-transition matrix and ZOH matrices**: `Dynamics.zohStateMat`
   $\Phi(h) = \exp(h A)$ and `Dynamics.zohInputMat`
   $B_d(h) = \Phi(h)\bigl(\int_0^h \exp(-\tau A)\,d\tau\bigr) B$, semigroup and inverse
   identities, matrix differential equation `Dynamics.hasDerivAt_zohStateMat`, and the equivalent
   integral representation `Dynamics.zohInputMat_eq_integral_exp_mul`.
2. **Exact ZOH trajectory matching**: single-step exactness
   `Dynamics.eq_zohStateMat_mulVec_add_zohInputMat_of_hasDerivAt`, multi-step grid matching under
   `Dynamics.piecewiseConstFun` (`Dynamics.eq_zoh_trajectory_of_piecewiseConstFun`), and
   piecewise-$C^1$ existence via `Matrix.linearVariationOfConstants`.
3. **Stacked block-bidiagonal linear system and left-inverse IVP**: `Dynamics.zohStackedStateMat`,
   `Dynamics.zohStackedInputMat`, `Dynamics.zohDynamicsMat`, `Dynamics.zohInputStackedMat`,
   exact step-by-step equivalence `Dynamics.zohDynamicsMat_mulVec_eq_iff`, column partitioning into
   `Dynamics.zohDynamicsInitMat` and `Dynamics.zohDynamicsTailMat`, injectivity and trivial kernel
   of the tail block, positive definiteness of $F_{2:}^\top F_{2:}$, and the unique initial-value
   left-inverse characterization `Dynamics.zoh_ivp_unique_leftInv`.
4. **Scalar stability comparison and $N = 2$ witness**:
   `Dynamics.zoh_vs_forwardEuler_scalar_stability` and
   `Dynamics.witness_zoh_exact_and_euler_instability`.

## Main declarations

- `Dynamics.zohStateMat`, `Dynamics.zohStateMat_def`, `Dynamics.zohStateMat_zero`,
  `Dynamics.zohStateMat_add`, `Dynamics.zohStateMat_neg_mul`, `Dynamics.zohStateMat_mul_neg`,
  `Dynamics.zohStateMat_inv`, `Dynamics.hasDerivAt_zohStateMat`,
  `Dynamics.hasDerivAt_zohStateMat_mulVec`.
- `Dynamics.zohInputMat`, `Dynamics.zohInputMat_def`, `Dynamics.zohInputMat_zero`,
  `Dynamics.zohInputMat_eq_integral_exp_mul`, `Dynamics.mul_zohInputMat_add`,
  `Dynamics.hasDerivAt_zohInputMat`.
- `Dynamics.eq_zohStateMat_mulVec_add_zohInputMat_of_hasDerivAt`,
  `Dynamics.eq_zoh_step_of_piecewiseConstFun`, `Dynamics.eq_zoh_trajectory_of_piecewiseConstFun`,
  `Dynamics.hasDerivAt_linearVariationOfConstants_piecewiseConstFun`.
- `Dynamics.zohStackedStateMat`, `Dynamics.zohStackedInputMat`, `Dynamics.zohDynamicsMat`,
  `Dynamics.zohInputStackedMat`, `Dynamics.zohInitState`, `Dynamics.zohTailState`,
  `Dynamics.zohStackState`, `Dynamics.zohDynamicsMat_mulVec_eq_iff`,
  `Dynamics.zohDynamicsInitMat`, `Dynamics.zohDynamicsTailMat`,
  `Dynamics.zohDynamicsTailMat_mulVec_injective`, `Dynamics.ker_zohDynamicsTailMat_eq_bot`,
  `Dynamics.posDef_zohDynamicsTailMat_transpose_mul`, `Dynamics.zoh_ivp_unique_leftInv`.
- `Dynamics.zoh_vs_forwardEuler_scalar_stability`,
  `Dynamics.witness_zoh_exact_and_euler_instability`.

## References

* Danylo Malyuta, Yue Yu, Purnanand Elango, Behçet Açıkmeşe, *Advances in Trajectory
  Optimization for Space Vehicle Control*, arXiv:2108.02335 (2021) (source licensed under CC BY
  4.0).
-/

@[expose] public section

open MeasureTheory
open scoped Matrix Kronecker

namespace Dynamics

/-! ### 1. Continuous-time state-transition matrix and ZOH discretization matrices -/

section ContinuousZOH

open scoped Matrix.Norms.L2Operator

variable {n m : Type*} [Fintype n] [DecidableEq n]

/-- Continuous-time LTI state-transition matrix $\Phi(h) = \exp(h A)$ in $M_n(\mathbb{R})$. -/
noncomputable def zohStateMat (A : Matrix n n ℝ) (h : ℝ) : Matrix n n ℝ :=
  NormedSpace.exp (h • A)

/-- Defining matrix-exponential expression for `Dynamics.zohStateMat`. -/
theorem zohStateMat_def (A : Matrix n n ℝ) (h : ℝ) :
    zohStateMat A h = NormedSpace.exp (h • A) := rfl

/-- At elapsed time $0$, `Dynamics.zohStateMat A 0` equals the identity matrix $I_n$. -/
@[simp, grind =]
lemma zohStateMat_zero (A : Matrix n n ℝ) : zohStateMat A 0 = 1 := by
  simp [zohStateMat]

/-- For the zero generator $A = 0$, `Dynamics.zohStateMat 0 h` equals the identity matrix $I_n$. -/
@[simp, grind =]
lemma zohStateMat_zero_mat (h : ℝ) : zohStateMat (0 : Matrix n n ℝ) h = 1 := by
  simp [zohStateMat]

/-- Semigroup property of `Dynamics.zohStateMat`: $\Phi(s + t) = \Phi(s) \Phi(t)$. -/
theorem zohStateMat_add (A : Matrix n n ℝ) (s t : ℝ) :
    zohStateMat A (s + t) = zohStateMat A s * zohStateMat A t := by
  rw [zohStateMat_def, add_smul]
  exact Matrix.exp_add_of_commute (s • A) (t • A) (((Commute.refl A).smul_left s).smul_right t)

/-- Difference identity $\Phi(s - t) = \Phi(s) \Phi(-t)$ for `Dynamics.zohStateMat`. -/
theorem zohStateMat_sub (A : Matrix n n ℝ) (s t : ℝ) :
    zohStateMat A (s - t) = zohStateMat A s * zohStateMat A (-t) := by
  rw [sub_eq_add_neg, zohStateMat_add]

/-- Left inverse relation $\Phi(-t) \Phi(t) = I_n$ for `Dynamics.zohStateMat`. -/
theorem zohStateMat_neg_mul (A : Matrix n n ℝ) (t : ℝ) :
    zohStateMat A (-t) * zohStateMat A t = 1 := by
  rw [← zohStateMat_add, neg_add_cancel, zohStateMat_zero]

/-- Right inverse relation $\Phi(t) \Phi(-t) = I_n$ for `Dynamics.zohStateMat`. -/
theorem zohStateMat_mul_neg (A : Matrix n n ℝ) (t : ℝ) :
    zohStateMat A t * zohStateMat A (-t) = 1 := by
  rw [← zohStateMat_add, add_neg_cancel, zohStateMat_zero]

/-- Every state-transition matrix `Dynamics.zohStateMat A t` is invertible (`IsUnit`). -/
theorem isUnit_zohStateMat (A : Matrix n n ℝ) (t : ℝ) : IsUnit (zohStateMat A t) :=
  Matrix.isUnit_exp (t • A)

/-- Explicit matrix inverse $\Phi(t)^{-1} = \Phi(-t)$ for `Dynamics.zohStateMat`. -/
@[simp]
lemma zohStateMat_inv (A : Matrix n n ℝ) (t : ℝ) :
    (zohStateMat A t)⁻¹ = zohStateMat A (-t) :=
  Matrix.inv_eq_left_inv (zohStateMat_neg_mul A t)

/-- Generator commutation: $A$ commutes with $\Phi(t) = \exp(t A)$. -/
theorem commute_zohStateMat (A : Matrix n n ℝ) (t : ℝ) :
    Commute A (zohStateMat A t) := by
  rw [zohStateMat_def, Commute, SemiconjBy]
  have hts : Continuous fun s : ℝ ↦ NormedSpace.exp (s • A) :=
    continuous_iff_continuousAt.mpr fun r ↦ (hasDerivAt_exp_smul_const A r).continuousAt
  have _ : NormedAlgebra ℚ (Matrix n n ℝ) := .restrictScalars ℚ ℝ _
  have h1 := hasDerivAt_exp_smul_const A t
  have h2 := hasDerivAt_exp_smul_const' A t
  exact h2.unique h1

/-- Fundamental matrix ODE (left-generator form): $\frac{d}{ds} \Phi(s) = A \Phi(s)$. -/
theorem hasDerivAt_zohStateMat (A : Matrix n n ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ zohStateMat A s) (A * zohStateMat A t) t := by
  let _ : NormedAlgebra ℚ (Matrix n n ℝ) := .restrictScalars ℚ ℝ _
  exact hasDerivAt_exp_smul_const' A t

/-- Fundamental matrix ODE (right-generator form): $\frac{d}{ds} \Phi(s) = \Phi(s) A$. -/
theorem hasDerivAt_zohStateMat_right (A : Matrix n n ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ zohStateMat A s) (zohStateMat A t * A) t := by
  let _ : NormedAlgebra ℚ (Matrix n n ℝ) := .restrictScalars ℚ ℝ _
  exact hasDerivAt_exp_smul_const A t

/-- Vector-valued fundamental ODE: $\frac{d}{ds} (\Phi(s) v) = (A \Phi(t)) v$. -/
theorem hasDerivAt_zohStateMat_mulVec (A : Matrix n n ℝ) (v : n → ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ zohStateMat A s *ᵥ v) ((A * zohStateMat A t) *ᵥ v) t :=
  Matrix.hasDerivAt_exp_smul_mulVec A v t

/-- Continuity of $t \mapsto \Phi(t)$ on $\mathbb{R}$. -/
theorem continuous_zohStateMat (A : Matrix n n ℝ) : Continuous (zohStateMat A) :=
  continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_zohStateMat A t).continuousAt

/-- Zero-order hold input matrix
$B_d(h) = \exp(h A)\bigl(\int_0^h \exp(-\tau A)\,d\tau\bigr) B \in M_{n \times m}(\mathbb{R})$. -/
noncomputable def zohInputMat (A : Matrix n n ℝ) (B : Matrix n m ℝ) (h : ℝ) : Matrix n m ℝ :=
  zohStateMat A h * (∫ τ in (0 : ℝ)..h, NormedSpace.exp ((-τ) • A)) * B

/-- Definitional expression for `Dynamics.zohInputMat`. -/
theorem zohInputMat_def (A : Matrix n n ℝ) (B : Matrix n m ℝ) (h : ℝ) :
    zohInputMat A B h =
      zohStateMat A h * (∫ τ in (0 : ℝ)..h, NormedSpace.exp ((-τ) • A)) * B := rfl

/-- At step size $h = 0$, `Dynamics.zohInputMat` vanishes. -/
@[simp, grind =]
lemma zohInputMat_zero (A : Matrix n n ℝ) (B : Matrix n m ℝ) :
    zohInputMat A B 0 = 0 := by
  simp [zohInputMat]

/-- Under zero input matrix $B = 0$, `Dynamics.zohInputMat` vanishes. -/
@[simp, grind =]
lemma zohInputMat_zero_right (A : Matrix n n ℝ) (h : ℝ) :
    zohInputMat A (0 : Matrix n m ℝ) h = 0 := by
  simp [zohInputMat]

/-- Equivalent single-integral representation of `Dynamics.zohInputMat`:
$B_d(h) = \bigl(\int_0^h \exp(\tau A)\,d\tau\bigr) B$. -/
theorem zohInputMat_eq_integral_exp_mul (A : Matrix n n ℝ) (B : Matrix n m ℝ) (h : ℝ) :
    zohInputMat A B h = (∫ τ in (0 : ℝ)..h, NormedSpace.exp (τ • A)) * B := by
  have hint_neg : IntervalIntegrable (fun τ : ℝ ↦ NormedSpace.exp ((-τ) • A)) volume 0 h :=
    ((continuous_zohStateMat A).comp continuous_neg).intervalIntegrable 0 h
  let L : Matrix n n ℝ →L[ℝ] Matrix n n ℝ :=
    (LinearMap.mul ℝ (Matrix n n ℝ) (zohStateMat A h)).toContinuousLinearMap
  have hcomm :
      zohStateMat A h * (∫ τ in (0 : ℝ)..h, NormedSpace.exp ((-τ) • A)) =
        ∫ τ in (0 : ℝ)..h, zohStateMat A (h - τ) := by
    change L (∫ τ in (0 : ℝ)..h, NormedSpace.exp ((-τ) • A)) = _
    rw [← L.intervalIntegral_comp_comm hint_neg]
    refine intervalIntegral.integral_congr fun τ _ ↦ ?_
    change zohStateMat A h * zohStateMat A (-τ) = zohStateMat A (h - τ)
    rw [← zohStateMat_sub]
  have hsub : (∫ τ in (0 : ℝ)..h, zohStateMat A (h - τ)) =
      ∫ τ in (0 : ℝ)..h, NormedSpace.exp (τ • A) := by
    simpa [sub_zero, sub_self, zohStateMat_def] using
      intervalIntegral.integral_comp_sub_left (fun s ↦ zohStateMat A s) h (a := 0) (b := h)
  rw [zohInputMat_def, hcomm, hsub]

/-- Action of `Dynamics.zohInputMat A B h` on a vector $u \in \mathbb{R}^m$ written as the
Duhamel interval integral $\int_0^h \Phi(h - \tau) (B u)\,d\tau$. -/
theorem zohInputMat_mulVec_eq_integral [Fintype m] (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (h : ℝ) (u : m → ℝ) :
    zohInputMat A B h *ᵥ u = ∫ τ in (0 : ℝ)..h, zohStateMat A (h - τ) *ᵥ (B *ᵥ u) := by
  have hint_neg : IntervalIntegrable (fun τ : ℝ ↦ NormedSpace.exp ((-τ) • A)) volume 0 h :=
    ((continuous_zohStateMat A).comp continuous_neg).intervalIntegrable 0 h
  let ev : Matrix n n ℝ →L[ℝ] (n → ℝ) :=
    ({ toFun := fun M ↦ M *ᵥ (B *ᵥ u)
       map_add' := fun M₁ M₂ ↦ Matrix.add_mulVec M₁ M₂ (B *ᵥ u)
       map_smul' := fun c M ↦ Matrix.smul_mulVec c M (B *ᵥ u) } :
      Matrix n n ℝ →ₗ[ℝ] (n → ℝ)).toContinuousLinearMap
  have hcomm := ev.intervalIntegral_comp_comm hint_neg
  change (zohStateMat A h * (∫ τ in (0 : ℝ)..h, NormedSpace.exp ((-τ) • A)) * B) *ᵥ u = _
  rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  change zohStateMat A h *ᵥ ev (∫ τ in (0 : ℝ)..h, NormedSpace.exp ((-τ) • A)) = _
  rw [← hcomm]
  have hint_ev : IntervalIntegrable (fun τ : ℝ ↦ ev (NormedSpace.exp ((-τ) • A))) volume 0 h :=
    (ev.continuous.comp ((continuous_zohStateMat A).comp continuous_neg)).intervalIntegrable 0 h
  have hcomm2 :=
    (zohStateMat A h).mulVecLin.toContinuousLinearMap.intervalIntegral_comp_comm hint_ev
  change (zohStateMat A h).mulVecLin.toContinuousLinearMap
      (∫ τ in (0 : ℝ)..h, ev (NormedSpace.exp ((-τ) • A))) = _
  rw [← hcomm2]
  refine intervalIntegral.integral_congr fun τ _ ↦ ?_
  change zohStateMat A h *ᵥ (zohStateMat A (-τ) *ᵥ (B *ᵥ u)) = _
  rw [Matrix.mulVec_mulVec, ← zohStateMat_sub]

/-- Algebraic differential identity for the ZOH input matrix:
$A B_d(h) + B = \Phi(h) B$ for every $h \in \mathbb{R}$. -/
theorem mul_zohInputMat_add (A : Matrix n n ℝ) (B : Matrix n m ℝ) (h : ℝ) :
    A * zohInputMat A B h + B = zohStateMat A h * B := by
  have hint : IntervalIntegrable (fun τ : ℝ ↦ A * zohStateMat A τ) volume 0 h :=
    (continuous_const.mul (continuous_zohStateMat A)).intervalIntegrable 0 h
  have hftc : (∫ τ in (0 : ℝ)..h, A * zohStateMat A τ) = zohStateMat A h - 1 := by
    simpa [zohStateMat_zero] using
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun τ _ ↦ hasDerivAt_zohStateMat A τ) hint
  have hint_exp : IntervalIntegrable (fun τ : ℝ ↦ NormedSpace.exp (τ • A)) volume 0 h :=
    (continuous_zohStateMat A).intervalIntegrable 0 h
  let L : Matrix n n ℝ →L[ℝ] Matrix n n ℝ :=
    (LinearMap.mul ℝ (Matrix n n ℝ) A).toContinuousLinearMap
  have hcomm : A * (∫ τ in (0 : ℝ)..h, NormedSpace.exp (τ • A)) = zohStateMat A h - 1 := by
    change L (∫ τ in (0 : ℝ)..h, NormedSpace.exp (τ • A)) = _
    rw [← L.intervalIntegral_comp_comm hint_exp]
    exact hftc
  rw [zohInputMat_eq_integral_exp_mul, ← Matrix.mul_assoc, hcomm, Matrix.sub_mul,
    Matrix.one_mul, sub_add_cancel]

/-- Derivative of the ZOH input matrix with respect to step size $h$:
$\frac{d}{dh} B_d(h) = \Phi(h) B$. -/
theorem hasDerivAt_zohInputMat (A : Matrix n n ℝ) (B : Matrix n m ℝ) (h : ℝ) :
    HasDerivAt (fun s : ℝ ↦ zohInputMat A B s) (zohStateMat A h * B) h := by
  have hint : IntervalIntegrable (fun τ : ℝ ↦ NormedSpace.exp (τ • A)) volume 0 h :=
    (continuous_zohStateMat A).intervalIntegrable 0 h
  have hprim :
      HasDerivAt (fun s : ℝ ↦ ∫ τ in (0 : ℝ)..s, NormedSpace.exp (τ • A))
        (NormedSpace.exp (h • A)) h :=
    intervalIntegral.integral_hasDerivAt_right hint
      ((continuous_zohStateMat A).stronglyMeasurableAtFilter volume (nhds h))
      (continuous_zohStateMat A).continuousAt
  let R : Matrix n n ℝ →L[ℝ] Matrix n m ℝ :=
    { toFun := fun M ↦ M * B
      map_add' := fun M₁ M₂ ↦ Matrix.add_mul M₁ M₂ B
      map_smul' := fun c M ↦ Matrix.smul_mul c M B
      cont := by
        refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
        change Continuous fun M : Matrix n n ℝ ↦ ∑ k : n, M i k * B k j
        fun_prop }
  have hcomp := (R.hasFDerivAt.comp h hprim.hasFDerivAt).hasDerivAt
  dsimp only [R, Function.comp_def] at hcomp
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
    one_smul] at hcomp
  change HasDerivAt (fun s ↦ (∫ τ in (0 : ℝ)..s, NormedSpace.exp (τ • A)) * B)
    (NormedSpace.exp (h • A) * B) h at hcomp
  simpa only [← zohInputMat_eq_integral_exp_mul, zohStateMat_def] using hcomp

/-- Vector-valued derivative of the ZOH input matrix action:
$\frac{d}{dh} (B_d(h) u) = (\Phi(h) B) u$. -/
theorem hasDerivAt_zohInputMat_mulVec [Fintype m] (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (u : m → ℝ) (h : ℝ) :
    HasDerivAt (fun s : ℝ ↦ zohInputMat A B s *ᵥ u) ((zohStateMat A h * B) *ᵥ u) h := by
  have hint : IntervalIntegrable (fun τ : ℝ ↦ NormedSpace.exp (τ • A)) volume 0 h :=
    (continuous_zohStateMat A).intervalIntegrable 0 h
  have hprim :
      HasDerivAt (fun s : ℝ ↦ ∫ τ in (0 : ℝ)..s, NormedSpace.exp (τ • A))
        (NormedSpace.exp (h • A)) h :=
    intervalIntegral.integral_hasDerivAt_right hint
      ((continuous_zohStateMat A).stronglyMeasurableAtFilter volume (nhds h))
      (continuous_zohStateMat A).continuousAt
  let R : Matrix n n ℝ →L[ℝ] (n → ℝ) :=
    ({ toFun := fun M ↦ (M * B) *ᵥ u
       map_add' := fun M₁ M₂ ↦ by rw [Matrix.add_mul, Matrix.add_mulVec]
       map_smul' := fun c M ↦ by
         simp only [RingHom.id_apply, Matrix.smul_mul, Matrix.smul_mulVec] } :
      Matrix n n ℝ →ₗ[ℝ] (n → ℝ)).toContinuousLinearMap
  have hcomp := R.hasFDerivAt.comp_hasDerivAt h hprim
  dsimp only [R, Function.comp_def] at hcomp
  simpa only [LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
    ← zohInputMat_eq_integral_exp_mul, zohStateMat_def] using hcomp

end ContinuousZOH

/-! ### 2. Exact ZOH trajectory matching on uniform time grids -/

section ExactMatching

open scoped Matrix.Norms.L2Operator

variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]

/-- **Single-step ZOH variation-of-constants identity on $[a, b]$**: if $a \le b$, $x$ is
continuous on $[a, b]$, and $x'(t) = A x(t) + B u$ for all $t \in (a, b)$, then
$x(t) = \Phi(t - a) x(a) + B_d(t - a) u$ for every $t \in [a, b]$. -/
theorem eq_zohStateMat_mulVec_add_zohInputMat_on_Icc_of_hasDerivAt
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {x : ℝ → n → ℝ} {u : m → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hx : ContinuousOn x (Set.Icc a b))
    (hderiv : ∀ t ∈ Set.Ioo a b, HasDerivAt x (A *ᵥ x t + B *ᵥ u) t) :
    ∀ t ∈ Set.Icc a b,
      x t = zohStateMat A (t - a) *ᵥ x a + zohInputMat A B (t - a) *ᵥ u := by
  intro t ht
  have hvoc := Matrix.eq_linearVariationOfConstants_of_hasDerivAt hab hx
    (intervalIntegrable_const (c := B *ᵥ u)) hderiv t ht
  rw [hvoc, Matrix.linearVariationOfConstants_def]
  congr 1
  have hshift :
      (∫ s in a..t, NormedSpace.exp ((t - s) • A) *ᵥ (B *ᵥ u)) =
        ∫ τ in (0 : ℝ)..(t - a), zohStateMat A ((t - a) - τ) *ᵥ (B *ᵥ u) := by
    have hcomp := intervalIntegral.integral_comp_add_right
      (fun s : ℝ ↦ NormedSpace.exp ((t - s) • A) *ᵥ (B *ᵥ u)) a (a := 0) (b := t - a)
    simpa [zero_add, sub_add_cancel, sub_sub, add_comm a, zohStateMat_def] using hcomp.symm
  rw [hshift, ← zohInputMat_mulVec_eq_integral]

/-- **Single-step exact ZOH matching**: if $a \le b$, $x$ is continuous on $[a, b]$, and
$x'(t) = A x(t) + B u$ for all $t \in (a, b)$, then
$x(b) = \Phi(b - a) x(a) + B_d(b - a) u$. -/
theorem eq_zohStateMat_mulVec_add_zohInputMat_of_hasDerivAt
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {x : ℝ → n → ℝ} {u : m → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hx : ContinuousOn x (Set.Icc a b))
    (hderiv : ∀ t ∈ Set.Ioo a b, HasDerivAt x (A *ᵥ x t + B *ᵥ u) t) :
    x b = zohStateMat A (b - a) *ᵥ x a + zohInputMat A B (b - a) *ᵥ u :=
  eq_zohStateMat_mulVec_add_zohInputMat_on_Icc_of_hasDerivAt hab hx hderiv b
    (Set.right_mem_Icc.mpr hab)

/-- **One-step uniform-grid ZOH matching**: under the staircase input `piecewiseConstFun a b N u`,
any continuous solution $x$ on $[a, b]$ differentiable off `gridNodesFinset a b N` satisfies
$x(t_{k+1}) = \Phi(h) x(t_k) + B_d(h) u(k)$ for every $k < N$. -/
theorem eq_zoh_step_of_piecewiseConstFun
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {x : ℝ → n → ℝ} {u : ℕ → m → ℝ}
    {a b : ℝ} {N : ℕ} (hab : a ≤ b) (hx : ContinuousOn x (Set.Icc a b))
    (hderiv : ∀ t ∈ Set.Ioo a b \ (gridNodesFinset a b N : Set ℝ),
      HasDerivAt x (A *ᵥ x t + B *ᵥ piecewiseConstFun a b N u t) t) :
    ∀ k < N,
      x (timeGridNode a b N (k + 1)) =
        zohStateMat A (timeGridStep a b N) *ᵥ x (timeGridNode a b N k) +
          zohInputMat A B (timeGridStep a b N) *ᵥ u k := by
  intro k hk
  rcases hab.eq_or_lt with rfl | hlt
  · simp [timeGridNode_apply, timeGridStep_apply]
  · have hN : 0 < N := lt_of_le_of_lt (Nat.zero_le k) hk
    have htk_mem : timeGridNode a b N k ∈ Set.Icc a b :=
      timeGridNode_mem_Icc hlt.le hk.le
    have htk1_mem : timeGridNode a b N (k + 1) ∈ Set.Icc a b :=
      timeGridNode_mem_Icc hlt.le hk
    have hcell : timeGridNode a b N k ≤ timeGridNode a b N (k + 1) :=
      monotone_timeGridNode hlt.le N (Nat.le_succ k)
    have hx_cell : ContinuousOn x (Set.Icc (timeGridNode a b N k) (timeGridNode a b N (k + 1))) :=
      hx.mono (Set.Icc_subset_Icc htk_mem.1 htk1_mem.2)
    have hd_cell :
        ∀ t ∈ Set.Ioo (timeGridNode a b N k) (timeGridNode a b N (k + 1)),
          HasDerivAt x (A *ᵥ x t + B *ᵥ u k) t := by
      intro t ht
      have htab : t ∈ Set.Ioo a b :=
        ⟨lt_of_le_of_lt htk_mem.1 ht.1, lt_of_lt_of_le ht.2 htk1_mem.2⟩
      have ht_not_node : t ∉ (gridNodesFinset a b N : Set ℝ) := by
        intro hmem
        rw [Finset.mem_coe, mem_gridNodesFinset_iff] at hmem
        rcases hmem with ⟨j, _, hj⟩
        have hstrict := strictMono_timeGridNode hlt hN
        rcases le_or_gt j k with hjk | hjk
        · exact (hstrict.monotone hjk).not_gt (hj ▸ ht.1)
        · exact (hstrict.monotone hjk).not_gt (hj ▸ ht.2)
      have hd := hderiv t ⟨htab, ht_not_node⟩
      have hpc : piecewiseConstFun a b N u t = u k :=
        piecewiseConstFun_apply_of_mem_Ico hlt hN u (Set.Ioo_subset_Ico_self ht)
      rwa [hpc] at hd
    have hstep :=
      eq_zohStateMat_mulVec_add_zohInputMat_of_hasDerivAt hcell hx_cell hd_cell
    rwa [timeGridNode_succ_sub] at hstep

/-- **Multi-step exact ZOH matching theorem**: under staircase input `piecewiseConstFun a b N u`,
any continuous solution $x$ on $[a, b]$ differentiable off `gridNodesFinset a b N` agrees at every
grid node $t_k$ ($k \le N$) with `Matrix.controlTrajectory` under $(\Phi(h), B_d(h))$. -/
theorem eq_zoh_trajectory_of_piecewiseConstFun
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {x : ℝ → n → ℝ} {u : ℕ → m → ℝ}
    {a b : ℝ} {N : ℕ} (hab : a ≤ b) (hx : ContinuousOn x (Set.Icc a b))
    (hderiv : ∀ t ∈ Set.Ioo a b \ (gridNodesFinset a b N : Set ℝ),
      HasDerivAt x (A *ᵥ x t + B *ᵥ piecewiseConstFun a b N u t) t) :
    ∀ k ≤ N,
      x (timeGridNode a b N k) =
        Matrix.controlTrajectory (zohStateMat A (timeGridStep a b N))
          (zohInputMat A B (timeGridStep a b N)) (x a) u k := by
  have hsteps := eq_zoh_step_of_piecewiseConstFun hab hx hderiv
  intro k hk
  induction k with
  | zero =>
    rw [timeGridNode_zero, Matrix.controlTrajectory_zero]
  | succ k ih =>
    rw [hsteps k hk, ih (Nat.le_of_succ_le hk), Matrix.controlTrajectory_succ]

/-- **Piecewise-$C^1$ existence for ZOH linear ODEs**: the continuous variation-of-constants curve
under staircase forcing `B *ᵥ piecewiseConstFun a b N u t` solves
$x'(t) = A x(t) + B u_{\mathrm{pc}}(t)$ on $(a, b) \setminus \mathcal{G}_N(a, b)$ and matches
`Matrix.controlTrajectory` at every grid node $t_k$ ($k \le N$). -/
theorem hasDerivAt_linearVariationOfConstants_piecewiseConstFun
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) {a b : ℝ} (hab : a ≤ b) (N : ℕ)
    (x₀ : n → ℝ) (u : ℕ → m → ℝ) :
    let f : ℝ → n → ℝ := fun t ↦ B *ᵥ piecewiseConstFun a b N u t
    let x : ℝ → n → ℝ := Matrix.linearVariationOfConstants A f a x₀
    ContinuousOn x (Set.Icc a b) ∧
      (∀ t ∈ Set.Ioo a b \ (gridNodesFinset a b N : Set ℝ),
        HasDerivAt x (A *ᵥ x t + f t) t) ∧
      (∀ k ≤ N,
        x (timeGridNode a b N k) =
          Matrix.controlTrajectory (zohStateMat A (timeGridStep a b N))
            (zohInputMat A B (timeGridStep a b N)) x₀ u k) := by
  intro f x
  have hf_int : IntervalIntegrable f volume a b :=
    intervalIntegrable_comp_piecewiseConstFun a b N u (fun v ↦ B *ᵥ v)
  have hx_cont : ContinuousOn x (Set.Icc a b) :=
    Matrix.continuousOn_linearVariationOfConstants A x₀ hab hf_int
  have hx_intEq : ∀ t ∈ Set.Icc a b, x t = x₀ + ∫ s in a..t, (A *ᵥ x s + f s) :=
    Matrix.integralEq_linearVariationOfConstants A x₀ hab hf_int
  have hderiv : ∀ t ∈ Set.Ioo a b \ (gridNodesFinset a b N : Set ℝ),
      HasDerivAt x (A *ᵥ x t + f t) t := by
    intro t ht
    have hlt : a < b := ht.1.1.trans ht.1.2
    have hAx_cont : ContinuousOn (fun s ↦ A *ᵥ x s) (Set.Icc a b) :=
      A.mulVecLin.toContinuousLinearMap.continuous.comp_continuousOn hx_cont
    have hAx_int : IntervalIntegrable (fun s ↦ A *ᵥ x s) volume a b :=
      hAx_cont.intervalIntegrable_of_Icc hab
    have hrhs_int : IntervalIntegrable (fun s ↦ A *ᵥ x s + f s) volume a b :=
      hAx_int.add hf_int
    have hf_ev : ∃ (U : Set ℝ) (c : n → ℝ),
        IsOpen U ∧ t ∈ U ∧ U ⊆ Set.Ioo a b ∧ ∀ s ∈ U, f s = c := by
      rcases Nat.eq_zero_or_pos N with rfl | hN
      · refine ⟨Set.Ioo a b, B *ᵥ u 0, isOpen_Ioo, ht.1, Set.Subset.rfl, fun s _ ↦ ?_⟩
        simp [f, piecewiseConstFun_apply, timeGridStep_apply]
      · have ht_Ico : t ∈ Set.Ico a b := Set.Ioo_subset_Ico_self ht.1
        have hstep_pos : 0 < timeGridStep a b N := timeGridStep_pos hlt hN
        let k : ℕ := ⌊(t - a) / timeGridStep a b N⌋₊
        have hnn : 0 ≤ (t - a) / timeGridStep a b N :=
          div_nonneg (sub_nonneg.mpr ht_Ico.1) hstep_pos.le
        have hk_ge : timeGridNode a b N k ≤ t := by
          rw [timeGridNode_apply, ← le_sub_iff_add_le', ← le_div_iff₀ hstep_pos]
          exact Nat.floor_le hnn
        have hk_lt_next : t < timeGridNode a b N (k + 1) := by
          rw [timeGridNode_apply, ← sub_lt_iff_lt_add', ← div_lt_iff₀ hstep_pos,
            Nat.cast_add, Nat.cast_one]
          exact Nat.lt_floor_add_one _
        have hk_lt_N : k < N := by
          rw [Nat.floor_lt hnn, div_lt_iff₀ hstep_pos, nat_mul_timeGridStep a b hN.ne']
          linarith [ht_Ico.2]
        have hne : timeGridNode a b N k ≠ t := by
          intro heq
          apply ht.2
          rw [Finset.mem_coe, mem_gridNodesFinset_iff]
          exact ⟨k, hk_lt_N.le, heq⟩
        have hmem_Ioo : t ∈ Set.Ioo (timeGridNode a b N k) (timeGridNode a b N (k + 1)) :=
          ⟨lt_of_le_of_ne hk_ge hne, hk_lt_next⟩
        have hsub : Set.Ioo (timeGridNode a b N k) (timeGridNode a b N (k + 1)) ⊆ Set.Ioo a b :=
          fun s hs ↦ ⟨lt_of_le_of_lt (timeGridNode_mem_Icc (N := N) hab hk_lt_N.le).1 hs.1,
            lt_of_lt_of_le hs.2 (timeGridNode_mem_Icc (N := N) hab hk_lt_N).2⟩
        refine ⟨Set.Ioo (timeGridNode a b N k) (timeGridNode a b N (k + 1)), B *ᵥ u k,
          isOpen_Ioo, hmem_Ioo, hsub, fun s hs ↦ ?_⟩
        dsimp only [f]
        rw [piecewiseConstFun_apply_of_mem_Ico hlt hN u (Set.Ioo_subset_Ico_self hs)]
    obtain ⟨U, c, hU_open, ht_U, hU_sub, hc⟩ := hf_ev
    have hf_contOn : ContinuousOn f U :=
      continuousOn_const.congr fun s hs ↦ hc s hs
    have hAx_contOn : ContinuousOn (fun s ↦ A *ᵥ x s) U :=
      A.mulVecLin.toContinuousLinearMap.continuous.comp_continuousOn
        (hx_cont.mono (hU_sub.trans Set.Ioo_subset_Icc_self))
    have hrhs_contOn : ContinuousOn (fun s ↦ A *ᵥ x s + f s) U := hAx_contOn.add hf_contOn
    have hrhs_meas : StronglyMeasurableAtFilter (fun s ↦ A *ᵥ x s + f s) (nhds t) volume :=
      hrhs_contOn.stronglyMeasurableAtFilter hU_open t ht_U
    have hrhs_contAt : ContinuousAt (fun s ↦ A *ᵥ x s + f s) t :=
      hrhs_contOn.continuousAt (hU_open.mem_nhds ht_U)
    have hrhs_int_t : IntervalIntegrable (fun s ↦ A *ᵥ x s + f s) volume a t :=
      hrhs_int.mono_set (Set.uIcc_subset_uIcc Set.left_mem_uIcc
        (by rw [Set.uIcc_of_le hab]; exact Set.Ioo_subset_Icc_self ht.1))
    have hprim : HasDerivAt (fun s ↦ x₀ + ∫ r in a..s, (A *ᵥ x r + f r)) (A *ᵥ x t + f t) t :=
      (intervalIntegral.integral_hasDerivAt_right hrhs_int_t hrhs_meas hrhs_contAt).const_add x₀
    refine hprim.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioo.mem_nhds ht.1] with s hs
    exact hx_intEq s (Set.Ioo_subset_Icc_self hs)
  refine ⟨hx_cont, hderiv, ?_⟩
  have htraj := eq_zoh_trajectory_of_piecewiseConstFun hab hx_cont hderiv
  simpa only [x, Matrix.linearVariationOfConstants_self] using htraj

end ExactMatching

/-! ### 3. Stacked block-bidiagonal linear system and left-inverse IVP solution -/

section StackedDefinitions

variable {n m : Type*}

/-- Stacked ZOH state propagation matrix $\mathsf{A} \in M_{(N+1)n}(\mathbb{R})$ with top
block row $[I_n, 0, \dots, 0]$ and lower subdiagonal block $I_N \otimes A$. -/
def zohStackedStateMat [DecidableEq n] (N : ℕ) (A : Matrix n n ℝ) :
    Matrix (Fin (N + 1) × n) (Fin (N + 1) × n) ℝ :=
  Matrix.of fun p q ↦
    if p.1 = 0 then (if q.1 = 0 ∧ p.2 = q.2 then 1 else 0)
    else if p.1.val = q.1.val + 1 then A p.2 q.2
    else 0

/-- Definitional entrywise formula for `Dynamics.zohStackedStateMat`. -/
theorem zohStackedStateMat_def [DecidableEq n] (N : ℕ) (A : Matrix n n ℝ) :
    zohStackedStateMat N A = Matrix.of fun p q ↦
      if p.1 = 0 then (if q.1 = 0 ∧ p.2 = q.2 then 1 else 0)
      else if p.1.val = q.1.val + 1 then A p.2 q.2
      else 0 := rfl

/-- Entrywise evaluation of `Dynamics.zohStackedStateMat`. -/
@[simp, grind =]
lemma zohStackedStateMat_apply [DecidableEq n] (N : ℕ) (A : Matrix n n ℝ)
    (p q : Fin (N + 1) × n) :
    zohStackedStateMat N A p q =
      if p.1 = 0 then (if q.1 = 0 ∧ p.2 = q.2 then 1 else 0)
      else if p.1.val = q.1.val + 1 then A p.2 q.2
      else 0 := rfl

/-- Top-left $n \times n$ block of `Dynamics.zohStackedStateMat` equals $I_n$. -/
theorem zohStackedStateMat_submatrix_zero_zero [DecidableEq n] (N : ℕ) (A : Matrix n n ℝ) :
    (zohStackedStateMat N A).submatrix (fun i : n ↦ (0, i)) (fun j : n ↦ (0, j)) = 1 := by
  ext i j
  simp [Matrix.one_apply]

/-- Lower-left $N n \times N n$ block of `Dynamics.zohStackedStateMat` equals $I_N \otimes A$. -/
theorem zohStackedStateMat_submatrix_succ_castSucc [DecidableEq n] (N : ℕ) (A : Matrix n n ℝ) :
    (zohStackedStateMat N A).submatrix (Prod.map Fin.succ id) (Prod.map Fin.castSucc id) =
      (1 : Matrix (Fin N) (Fin N) ℝ) ⊗ₖ A := by
  ext ⟨k, i⟩ ⟨l, j⟩
  simp [Matrix.one_apply, Fin.ext_iff]

/-- Stacked ZOH input matrix $\mathsf{B}$ with zero top block row and $I_N \otimes B$ below. -/
def zohStackedInputMat (N : ℕ) (B : Matrix n m ℝ) :
    Matrix (Fin (N + 1) × n) (Fin N × m) ℝ :=
  Matrix.of fun p q ↦ if p.1.val = q.1.val + 1 then B p.2 q.2 else 0

/-- Definitional entrywise formula for `Dynamics.zohStackedInputMat`. -/
theorem zohStackedInputMat_def (N : ℕ) (B : Matrix n m ℝ) :
    zohStackedInputMat N B = Matrix.of fun p q ↦ if p.1.val = q.1.val + 1 then B p.2 q.2 else 0 :=
  rfl

/-- Entrywise evaluation of `Dynamics.zohStackedInputMat`. -/
@[simp, grind =]
lemma zohStackedInputMat_apply (N : ℕ) (B : Matrix n m ℝ)
    (p : Fin (N + 1) × n) (q : Fin N × m) :
    zohStackedInputMat N B p q = if p.1.val = q.1.val + 1 then B p.2 q.2 else 0 := rfl

/-- Top block row of `Dynamics.zohStackedInputMat` vanishes identically. -/
theorem zohStackedInputMat_submatrix_zero (N : ℕ) (B : Matrix n m ℝ) :
    (zohStackedInputMat N B).submatrix (fun i : n ↦ (0, i)) id = 0 := by
  ext i q
  simp

/-- Lower $N n \times N m$ block of `Dynamics.zohStackedInputMat` equals $I_N \otimes B$. -/
theorem zohStackedInputMat_submatrix_succ (N : ℕ) (B : Matrix n m ℝ) :
    (zohStackedInputMat N B).submatrix (Prod.map Fin.succ id) id =
      (1 : Matrix (Fin N) (Fin N) ℝ) ⊗ₖ B := by
  ext ⟨k, i⟩ ⟨l, j⟩
  simp [Matrix.one_apply, Fin.ext_iff]

/-- Stacked dynamics residual matrix $F = I_{(N+1)n} - \mathsf{A}$. -/
def zohDynamicsMat [DecidableEq n] (N : ℕ) (A : Matrix n n ℝ) :
    Matrix (Fin (N + 1) × n) (Fin (N + 1) × n) ℝ :=
  1 - zohStackedStateMat N A

/-- Definitional identity $F = I - \mathsf{A}$ for `Dynamics.zohDynamicsMat`. -/
theorem zohDynamicsMat_def [DecidableEq n] (N : ℕ) (A : Matrix n n ℝ) :
    zohDynamicsMat N A = 1 - zohStackedStateMat N A := rfl

/-- Entrywise evaluation of `Dynamics.zohDynamicsMat`. -/
@[simp, grind =]
lemma zohDynamicsMat_apply [DecidableEq n] (N : ℕ) (A : Matrix n n ℝ)
    (p q : Fin (N + 1) × n) :
    zohDynamicsMat N A p q =
      (1 : Matrix (Fin (N + 1) × n) (Fin (N + 1) × n) ℝ) p q - zohStackedStateMat N A p q :=
  rfl

/-- Every entry in the top block row of `Dynamics.zohDynamicsMat` vanishes. -/
theorem zohDynamicsMat_zero_row [DecidableEq n] (N : ℕ) (A : Matrix n n ℝ) (i : n)
    (q : Fin (N + 1) × n) :
    zohDynamicsMat N A (0, i) q = 0 := by
  rcases q with ⟨c, j⟩
  by_cases hc : c = 0 <;> by_cases hij : i = j <;>
    simp [zohDynamicsMat_apply, Prod.ext_iff, hc, hij, eq_comm]

/-- Stacked input operator matrix $G = \mathsf{B}$ in $F \bm{X} = G \bm{U}$. -/
def zohInputStackedMat (N : ℕ) (B : Matrix n m ℝ) :
    Matrix (Fin (N + 1) × n) (Fin N × m) ℝ :=
  zohStackedInputMat N B

/-- Definitional identity $G = \mathsf{B}$ for `Dynamics.zohInputStackedMat`. -/
theorem zohInputStackedMat_def (N : ℕ) (B : Matrix n m ℝ) :
    zohInputStackedMat N B = zohStackedInputMat N B := rfl

/-- Entrywise evaluation of `Dynamics.zohInputStackedMat`. -/
@[simp, grind =]
lemma zohInputStackedMat_apply (N : ℕ) (B : Matrix n m ℝ)
    (p : Fin (N + 1) × n) (q : Fin N × m) :
    zohInputStackedMat N B p q = if p.1.val = q.1.val + 1 then B p.2 q.2 else 0 := rfl

/-- Every entry in the top block row of `Dynamics.zohInputStackedMat` vanishes. -/
theorem zohInputStackedMat_zero_row (N : ℕ) (B : Matrix n m ℝ) (i : n) (q : Fin N × m) :
    zohInputStackedMat N B (0, i) q = 0 := by
  simp [zohInputStackedMat_apply]

/-- Initial state block $x_0 \in \mathbb{R}^n$ extracted from a stacked vector
$\bm{X} \in \mathbb{R}^{(N+1) \times n}$. -/
def zohInitState {N : ℕ} (X : Fin (N + 1) × n → ℝ) : n → ℝ :=
  fun i ↦ X (0, i)

/-- Definitional expression for `Dynamics.zohInitState`. -/
theorem zohInitState_def {N : ℕ} (X : Fin (N + 1) × n → ℝ) :
    zohInitState X = fun i ↦ X (0, i) := rfl

/-- Pointwise evaluation of `Dynamics.zohInitState`. -/
@[simp, grind =]
lemma zohInitState_apply {N : ℕ} (X : Fin (N + 1) × n → ℝ) (i : n) :
    zohInitState X i = X (0, i) := rfl

/-- Tail state blocks $\bm{X}_{2:} \in \mathbb{R}^{N \times n}$ extracted from a stacked vector
$\bm{X} \in \mathbb{R}^{(N+1) \times n}$. -/
def zohTailState {N : ℕ} (X : Fin (N + 1) × n → ℝ) : Fin N × n → ℝ :=
  fun q ↦ X (q.1.succ, q.2)

/-- Definitional expression for `Dynamics.zohTailState`. -/
theorem zohTailState_def {N : ℕ} (X : Fin (N + 1) × n → ℝ) :
    zohTailState X = fun q ↦ X (q.1.succ, q.2) := rfl

/-- Pointwise evaluation of `Dynamics.zohTailState`. -/
@[simp, grind =]
lemma zohTailState_apply {N : ℕ} (X : Fin (N + 1) × n → ℝ) (q : Fin N × n) :
    zohTailState X q = X (q.1.succ, q.2) := rfl

/-- Assemble a stacked state vector $(x_0; \bm{X}_{2:}) \in \mathbb{R}^{(N+1) \times n}$ from
initial state $x_0 \in \mathbb{R}^n$ and tail vector $\bm{X}_{2:} \in \mathbb{R}^{N \times n}$. -/
def zohStackState {N : ℕ} (x₀ : n → ℝ) (Xtail : Fin N × n → ℝ) : Fin (N + 1) × n → ℝ :=
  fun p ↦ Fin.cases x₀ (fun k i ↦ Xtail (k, i)) p.1 p.2

/-- Definitional expression for `Dynamics.zohStackState`. -/
theorem zohStackState_def {N : ℕ} (x₀ : n → ℝ) (Xtail : Fin N × n → ℝ) :
    zohStackState x₀ Xtail = fun p ↦ Fin.cases x₀ (fun k i ↦ Xtail (k, i)) p.1 p.2 := rfl

/-- Entrywise evaluation of `Dynamics.zohStackState`. -/
@[simp, grind =]
lemma zohStackState_apply {N : ℕ} (x₀ : n → ℝ) (Xtail : Fin N × n → ℝ)
    (p : Fin (N + 1) × n) :
    zohStackState x₀ Xtail p = Fin.cases x₀ (fun k i ↦ Xtail (k, i)) p.1 p.2 := rfl

/-- Extracting the initial block of `Dynamics.zohStackState x₀ Xtail` recovers `x₀`. -/
@[simp]
lemma zohInitState_zohStackState {N : ℕ} (x₀ : n → ℝ) (Xtail : Fin N × n → ℝ) :
    zohInitState (zohStackState x₀ Xtail) = x₀ := by
  ext i
  simp [zohInitState_apply, zohStackState_apply]

/-- Extracting the tail block of `Dynamics.zohStackState x₀ Xtail` recovers `Xtail`. -/
@[simp]
lemma zohTailState_zohStackState {N : ℕ} (x₀ : n → ℝ) (Xtail : Fin N × n → ℝ) :
    zohTailState (zohStackState x₀ Xtail) = Xtail := by
  ext ⟨k, i⟩
  simp [zohTailState_apply, zohStackState_apply]

/-- Reassembling the initial and tail blocks of a stacked vector $X$ recovers $X$. -/
@[simp]
lemma zohStackState_zohInitState_zohTailState {N : ℕ} (X : Fin (N + 1) × n → ℝ) :
    zohStackState (zohInitState X) (zohTailState X) = X := by
  ext ⟨r, i⟩
  cases r using Fin.cases with
  | zero => simp [zohStackState_apply, zohInitState_apply]
  | succ k => simp [zohStackState_apply, zohTailState_apply]

/-- Initial column block $F_1 \in M_{((N+1) \times n) \times n}(\mathbb{R})$ of
`Dynamics.zohDynamicsMat N A`. -/
def zohDynamicsInitMat [DecidableEq n] (N : ℕ) (A : Matrix n n ℝ) :
    Matrix (Fin (N + 1) × n) n ℝ :=
  Matrix.of fun p j ↦ zohDynamicsMat N A p (0, j)

/-- Definitional expression for `Dynamics.zohDynamicsInitMat`. -/
theorem zohDynamicsInitMat_def [DecidableEq n] (N : ℕ) (A : Matrix n n ℝ) :
    zohDynamicsInitMat N A = Matrix.of fun p j ↦ zohDynamicsMat N A p (0, j) := rfl

/-- Entrywise evaluation of `Dynamics.zohDynamicsInitMat`. -/
@[simp, grind =]
lemma zohDynamicsInitMat_apply [DecidableEq n] (N : ℕ) (A : Matrix n n ℝ)
    (p : Fin (N + 1) × n) (j : n) :
    zohDynamicsInitMat N A p j = zohDynamicsMat N A p (0, j) := rfl

/-- Tail column submatrix $F_{2:} \in M_{((N+1) \times n) \times (N \times n)}(\mathbb{R})$ of
`Dynamics.zohDynamicsMat N A`. -/
def zohDynamicsTailMat [DecidableEq n] (N : ℕ) (A : Matrix n n ℝ) :
    Matrix (Fin (N + 1) × n) (Fin N × n) ℝ :=
  Matrix.of fun p q ↦ zohDynamicsMat N A p (q.1.succ, q.2)

/-- Definitional expression for `Dynamics.zohDynamicsTailMat`. -/
theorem zohDynamicsTailMat_def [DecidableEq n] (N : ℕ) (A : Matrix n n ℝ) :
    zohDynamicsTailMat N A = Matrix.of fun p q ↦ zohDynamicsMat N A p (q.1.succ, q.2) := rfl

/-- Entrywise evaluation of `Dynamics.zohDynamicsTailMat`. -/
@[simp, grind =]
lemma zohDynamicsTailMat_apply [DecidableEq n] (N : ℕ) (A : Matrix n n ℝ)
    (p : Fin (N + 1) × n) (q : Fin N × n) :
    zohDynamicsTailMat N A p q = zohDynamicsMat N A p (q.1.succ, q.2) := rfl

end StackedDefinitions

section StackedInputMulVec

variable {n m : Type*} [Fintype m]

/-- Top block row of `zohInputStackedMat N B *ᵥ U` vanishes identically. -/
@[simp]
lemma zohInputStackedMat_mulVec_zero {N : ℕ} (B : Matrix n m ℝ) (U : Fin N × m → ℝ) (i : n) :
    (zohInputStackedMat N B *ᵥ U) (0, i) = 0 := by
  simp [Matrix.mulVec, dotProduct]

/-- Block row $k + 1$ ($k \in \mathrm{Fin}\,N$) of `zohInputStackedMat N B *ᵥ U` equals
$B u_k$. -/
theorem zohInputStackedMat_mulVec_succ {N : ℕ} (B : Matrix n m ℝ) (U : Fin N × m → ℝ)
    (k : Fin N) :
    (fun i ↦ (zohInputStackedMat N B *ᵥ U) (k.succ, i)) =
      B *ᵥ (fun j ↦ U (k, j)) := by
  ext i
  rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Finset.sum_eq_single k]
  · simp [zohInputStackedMat_apply, Matrix.mulVec, dotProduct]
  · intro l _ hl
    have hne : k.val ≠ l.val := fun heq ↦ hl (Fin.ext heq.symm)
    simp [zohInputStackedMat_apply, hne]
  · intro hmem
    exact (hmem (Finset.mem_univ _)).elim

end StackedInputMulVec

section StackedAlgebra

variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]

/-- Top block row of `zohDynamicsMat N A *ᵥ X` vanishes identically. -/
@[simp]
lemma zohDynamicsMat_mulVec_zero {N : ℕ} (A : Matrix n n ℝ) (X : Fin (N + 1) × n → ℝ) (i : n) :
    (zohDynamicsMat N A *ᵥ X) (0, i) = 0 := by
  rw [Matrix.mulVec, dotProduct]
  refine Finset.sum_eq_zero fun q _ ↦ ?_
  rw [zohDynamicsMat_zero_row, zero_mul]

/-- Block row $k + 1$ ($k \in \mathrm{Fin}\,N$) of `zohDynamicsMat N A *ᵥ X` equals
$x_{k+1} - A x_k$. -/
theorem zohDynamicsMat_mulVec_succ {N : ℕ} (A : Matrix n n ℝ) (X : Fin (N + 1) × n → ℝ)
    (k : Fin N) :
    (fun i ↦ (zohDynamicsMat N A *ᵥ X) (k.succ, i)) =
      (fun i ↦ X (k.succ, i)) - A *ᵥ (fun j ↦ X (k.castSucc, j)) := by
  ext i
  rw [Pi.sub_apply, Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  have h1 : (∑ c : Fin (N + 1), ∑ j : n,
      (1 : Matrix (Fin (N + 1) × n) (Fin (N + 1) × n) ℝ) (k.succ, i) (c, j) * X (c, j)) =
      X (k.succ, i) := by
    have heq := congr_fun (Matrix.one_mulVec X) (k.succ, i)
    simpa [Matrix.mulVec, dotProduct, Fintype.sum_prod_type] using heq
  have hA : (∑ c : Fin (N + 1), ∑ j : n,
      zohStackedStateMat N A (k.succ, i) (c, j) * X (c, j)) =
      (A *ᵥ (fun j ↦ X (k.castSucc, j))) i := by
    rw [Finset.sum_eq_single k.castSucc]
    · simp [zohStackedStateMat_apply, Fin.succ_ne_zero, Matrix.mulVec, dotProduct]
    · intro c _ hc
      have hne : k.val ≠ c.val := fun heq ↦ hc (Fin.ext heq.symm)
      simp [zohStackedStateMat_apply, Fin.succ_ne_zero, hne]
    · intro hmem
      exact (hmem (Finset.mem_univ _)).elim
  simp only [zohDynamicsMat_apply, sub_mul, Finset.sum_sub_distrib]
  rw [h1, hA]

/-- **Stacked ZOH equivalence**: $F \bm{X} = G \bm{U}$ (equivalently
$\bm{X} = \mathsf{A}\bm{X} + \mathsf{B}\bm{U}$) holds if and only if $x_{k+1} = A x_k + B u_k$
for every $k \in \mathrm{Fin}\,N$. -/
theorem zohDynamicsMat_mulVec_eq_iff {N : ℕ} (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (X : Fin (N + 1) × n → ℝ) (U : Fin N × m → ℝ) :
    zohDynamicsMat N A *ᵥ X = zohInputStackedMat N B *ᵥ U ↔
      ∀ k : Fin N, (fun i ↦ X (k.succ, i)) =
        A *ᵥ (fun i ↦ X (k.castSucc, i)) + B *ᵥ (fun j ↦ U (k, j)) := by
  refine ⟨fun h k ↦ ?_, fun h ↦ ?_⟩
  · have hk : (fun i ↦ (zohDynamicsMat N A *ᵥ X) (k.succ, i)) =
        fun i ↦ (zohInputStackedMat N B *ᵥ U) (k.succ, i) := by
      ext i
      exact congr_fun h (k.succ, i)
    rw [zohDynamicsMat_mulVec_succ, zohInputStackedMat_mulVec_succ, sub_eq_iff_eq_add] at hk
    exact hk.trans (add_comm _ _)
  · ext ⟨r, i⟩
    cases r using Fin.cases with
    | zero =>
      rw [zohDynamicsMat_mulVec_zero, zohInputStackedMat_mulVec_zero]
    | succ k =>
      have hk := congr_fun (h k) i
      have hlhs := congr_fun (zohDynamicsMat_mulVec_succ A X k) i
      have hrhs := congr_fun (zohInputStackedMat_mulVec_succ B U k) i
      rw [hlhs, hrhs]
      simp only [Pi.sub_apply, Pi.add_apply] at hk ⊢
      linarith

/-- Equivalence between the stacked linear system $F \bm{X} = G \bm{U}$ and agreement of
$\bm{X}$ with `Matrix.controlTrajectory A B`. -/
theorem zohDynamicsMat_mulVec_eq_iff_controlTrajectory {N : ℕ} (A : Matrix n n ℝ)
    (B : Matrix n m ℝ) (X : Fin (N + 1) × n → ℝ) (U : Fin N × m → ℝ) :
    zohDynamicsMat N A *ᵥ X = zohInputStackedMat N B *ᵥ U ↔
      ∀ k : Fin (N + 1), (fun i ↦ X (k, i)) =
        Matrix.controlTrajectory A B (zohInitState X)
          (fun t ↦ if ht : t < N then fun j ↦ U (⟨t, ht⟩, j) else 0) k.val := by
  rw [zohDynamicsMat_mulVec_eq_iff]
  let u : ℕ → m → ℝ := fun t ↦ if ht : t < N then fun j ↦ U (⟨t, ht⟩, j) else 0
  refine ⟨fun h k ↦ ?_, fun h k ↦ ?_⟩
  · rcases k with ⟨idx, hidx⟩
    induction idx with
    | zero =>
      rfl
    | succ idx ih =>
      have hk_lt : idx < N := Nat.succ_lt_succ_iff.mp hidx
      let kf : Fin N := ⟨idx, hk_lt⟩
      have hkf := h kf
      have ih' := ih (Nat.lt_of_succ_lt hidx)
      change (fun i ↦ X (kf.succ, i)) =
        Matrix.controlTrajectory A B (zohInitState X) u (idx + 1)
      rw [Matrix.controlTrajectory_succ, hkf, ← ih']
      simp [u, kf, hk_lt]
  · have hsucc := h k.succ
    have hcast := h k.castSucc
    rw [Fin.val_castSucc] at hcast
    rw [Fin.val_succ, Matrix.controlTrajectory_succ] at hsucc
    rw [hsucc, ← hcast]
    simp [k.isLt]

/-- Column-block decomposition of the stacked dynamics operator:
$F \bm{X} = F_1 x_0 + F_{2:} \bm{X}_{2:}$. -/
theorem zohDynamicsMat_mulVec_eq_init_add_tail {N : ℕ} (A : Matrix n n ℝ)
    (X : Fin (N + 1) × n → ℝ) :
    zohDynamicsMat N A *ᵥ X =
      zohDynamicsInitMat N A *ᵥ zohInitState X +
        zohDynamicsTailMat N A *ᵥ zohTailState X := by
  ext p
  simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_succ,
    zohDynamicsInitMat_apply, zohInitState_apply, zohDynamicsTailMat_apply, zohTailState_apply]

/-- **Trivial nullspace (injectivity)** of the tail block $F_{2:}$:
$v \mapsto F_{2:} v$ is injective on $\mathbb{R}^{N \times n}$. -/
theorem zohDynamicsTailMat_mulVec_injective (N : ℕ) (A : Matrix n n ℝ) :
    Function.Injective (zohDynamicsTailMat N A).mulVec := by
  change Function.Injective (zohDynamicsTailMat N A).mulVecLin
  rw [injective_iff_map_eq_zero' (zohDynamicsTailMat N A).mulVecLin]
  intro v
  refine ⟨fun hv ↦ ?_, fun h ↦ by simp [h]⟩
  have hv' : zohDynamicsTailMat N A *ᵥ v = 0 := hv
  let X : Fin (N + 1) × n → ℝ := zohStackState 0 v
  have hFX : zohDynamicsMat N A *ᵥ X = 0 := by
    rw [zohDynamicsMat_mulVec_eq_init_add_tail]
    simp [X, hv']
  have hstep : ∀ k : Fin N, (fun i ↦ X (k.succ, i)) = A *ᵥ (fun j ↦ X (k.castSucc, j)) := by
    have h0 :
        zohDynamicsMat N A *ᵥ X = zohInputStackedMat N (0 : Matrix n (Fin 0) ℝ) *ᵥ 0 := by
      simpa using hFX
    have heq := (zohDynamicsMat_mulVec_eq_iff A (0 : Matrix n (Fin 0) ℝ) X 0).mp h0
    intro k
    simpa using heq k
  have hzero : ∀ t (ht : t ≤ N), ∀ i : n, X (⟨t, Nat.lt_succ_of_le ht⟩, i) = 0 := by
    intro t
    induction t with
    | zero =>
      intro _ i
      simp [X, zohStackState_apply]
    | succ t ih =>
      intro ht i
      have ht_lt : t < N := ht
      let k : Fin N := ⟨t, ht_lt⟩
      have hk_eq : (⟨t + 1, Nat.lt_succ_of_le ht⟩ : Fin (N + 1)) = k.succ := rfl
      have hcast_eq : (⟨t, Nat.lt_succ_of_le ht_lt.le⟩ : Fin (N + 1)) = k.castSucc := rfl
      have hprev : (fun j ↦ X (k.castSucc, j)) = 0 := funext fun j ↦ by
        rw [← hcast_eq]
        exact ih ht_lt.le j
      have hk_val := congr_fun (hstep k) i
      rw [hk_eq, hk_val, hprev, Matrix.mulVec_zero, Pi.zero_apply]
  ext ⟨k, i⟩
  have hk := hzero (k.val + 1) k.isLt i
  simpa [X, zohStackState_apply, Fin.succ] using hk

/-- Kernel characterization of $F_{2:}$: $\ker(F_{2:}) = \{0\}$. -/
theorem ker_zohDynamicsTailMat_eq_bot (N : ℕ) (A : Matrix n n ℝ) :
    LinearMap.ker (zohDynamicsTailMat N A).mulVecLin = ⊥ :=
  LinearMap.ker_eq_bot.mpr (zohDynamicsTailMat_mulVec_injective N A)

/-- **Normal-matrix positive definiteness**: $(F_{2:}^\top F_{2:}) \succ 0$ in
$M_{N \times n}(\mathbb{R})$. -/
theorem posDef_zohDynamicsTailMat_transpose_mul (N : ℕ) (A : Matrix n n ℝ) :
    ((zohDynamicsTailMat N A)ᵀ * zohDynamicsTailMat N A).PosDef := by
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.PosDef.conjTranspose_mul_self (zohDynamicsTailMat N A)
      (zohDynamicsTailMat_mulVec_injective N A)

/-- Invertibility of the normal matrix $F_{2:}^\top F_{2:}$. -/
theorem isUnit_zohDynamicsTailMat_transpose_mul (N : ℕ) (A : Matrix n n ℝ) :
    IsUnit ((zohDynamicsTailMat N A)ᵀ * zohDynamicsTailMat N A) :=
  (posDef_zohDynamicsTailMat_transpose_mul N A).isUnit

/-- Left-inverse matrix identity:
$\bigl((F_{2:}^\top F_{2:})^{-1} F_{2:}^\top\bigr) F_{2:} = I_{N \times n}$. -/
theorem zohDynamicsTailMat_leftInv_mul (N : ℕ) (A : Matrix n n ℝ) :
    (((zohDynamicsTailMat N A)ᵀ * zohDynamicsTailMat N A)⁻¹ * (zohDynamicsTailMat N A)ᵀ) *
      zohDynamicsTailMat N A = 1 := by
  have hunit : IsUnit ((zohDynamicsTailMat N A)ᵀ * zohDynamicsTailMat N A).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_zohDynamicsTailMat_transpose_mul N A)
  rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hunit]

/-- **Unique left-inverse initial-value solution**: given initial state $x_0$
(`zohInitState X = x₀`), the stacked system $F \bm{X} = G \bm{U}$ holds if and only if
$\bm{X}_{2:} = (F_{2:}^\top F_{2:})^{-1} F_{2:}^\top (G\bm{U} - F_1 x_0)$. -/
theorem zoh_ivp_unique_leftInv {N : ℕ} (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    {x₀ : n → ℝ} {X : Fin (N + 1) × n → ℝ} {U : Fin N × m → ℝ}
    (hx₀ : zohInitState X = x₀) :
    zohDynamicsMat N A *ᵥ X = zohInputStackedMat N B *ᵥ U ↔
      zohTailState X =
        (((zohDynamicsTailMat N A)ᵀ * zohDynamicsTailMat N A)⁻¹ *
          (zohDynamicsTailMat N A)ᵀ) *ᵥ
          (zohInputStackedMat N B *ᵥ U - zohDynamicsInitMat N A *ᵥ x₀) := by
  let F₁ := zohDynamicsInitMat N A
  let F₂ := zohDynamicsTailMat N A
  let L : Matrix (Fin N × n) (Fin (N + 1) × n) ℝ := (F₂ᵀ * F₂)⁻¹ * F₂ᵀ
  have hL : L * F₂ = 1 := zohDynamicsTailMat_leftInv_mul N A
  have hsplit : zohDynamicsMat N A *ᵥ X = F₁ *ᵥ x₀ + F₂ *ᵥ zohTailState X := by
    rw [zohDynamicsMat_mulVec_eq_init_add_tail, hx₀]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have htail : F₂ *ᵥ zohTailState X = zohInputStackedMat N B *ᵥ U - F₁ *ᵥ x₀ := by
      rw [hsplit] at h
      exact eq_sub_of_add_eq' h
    calc
      zohTailState X = (1 : Matrix (Fin N × n) (Fin N × n) ℝ) *ᵥ zohTailState X :=
        (Matrix.one_mulVec _).symm
      _ = (L * F₂) *ᵥ zohTailState X := by rw [hL]
      _ = L *ᵥ (F₂ *ᵥ zohTailState X) := (Matrix.mulVec_mulVec _ _ _).symm
      _ = L *ᵥ (zohInputStackedMat N B *ᵥ U - F₁ *ᵥ x₀) := by rw [htail]
  · let u : ℕ → m → ℝ := fun t ↦ if ht : t < N then fun j ↦ U (⟨t, ht⟩, j) else 0
    let Xstar : Fin (N + 1) × n → ℝ :=
      fun p ↦ Matrix.controlTrajectory A B x₀ u p.1 p.2
    have hXstar_init : zohInitState Xstar = x₀ := by
      ext i
      simp [zohInitState_apply, Xstar, Matrix.controlTrajectory_zero]
    have hXstar_eq : zohDynamicsMat N A *ᵥ Xstar = zohInputStackedMat N B *ᵥ U := by
      rw [zohDynamicsMat_mulVec_eq_iff_controlTrajectory]
      intro k
      ext i
      simp [Xstar, hXstar_init, u]
    have hXstar_tail_eq :
        F₂ *ᵥ zohTailState Xstar = zohInputStackedMat N B *ᵥ U - F₁ *ᵥ x₀ := by
      have hsplit_star : zohDynamicsMat N A *ᵥ Xstar = F₁ *ᵥ x₀ + F₂ *ᵥ zohTailState Xstar := by
        rw [zohDynamicsMat_mulVec_eq_init_add_tail, hXstar_init]
      rw [hsplit_star] at hXstar_eq
      exact eq_sub_of_add_eq' hXstar_eq
    have hXstar_tail :
        zohTailState Xstar = L *ᵥ (zohInputStackedMat N B *ᵥ U - F₁ *ᵥ x₀) := by
      calc
        zohTailState Xstar = (1 : Matrix (Fin N × n) (Fin N × n) ℝ) *ᵥ zohTailState Xstar :=
          (Matrix.one_mulVec _).symm
        _ = (L * F₂) *ᵥ zohTailState Xstar := by rw [hL]
        _ = L *ᵥ (F₂ *ᵥ zohTailState Xstar) := (Matrix.mulVec_mulVec _ _ _).symm
        _ = L *ᵥ (zohInputStackedMat N B *ᵥ U - F₁ *ᵥ x₀) := by rw [hXstar_tail_eq]
    have htail_eq : zohTailState X = zohTailState Xstar := h.trans hXstar_tail.symm
    rw [hsplit, htail_eq, hXstar_tail_eq, add_sub_cancel]

/-- Corollary of `Dynamics.zoh_ivp_unique_leftInv` for stacked vectors constructed via
`Dynamics.zohStackState x₀ Xtail`. -/
theorem zoh_ivp_stackState_unique_leftInv {N : ℕ} (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (x₀ : n → ℝ) (Xtail : Fin N × n → ℝ) (U : Fin N × m → ℝ) :
    zohDynamicsMat N A *ᵥ zohStackState x₀ Xtail = zohInputStackedMat N B *ᵥ U ↔
      Xtail =
        (((zohDynamicsTailMat N A)ᵀ * zohDynamicsTailMat N A)⁻¹ *
          (zohDynamicsTailMat N A)ᵀ) *ᵥ
          (zohInputStackedMat N B *ᵥ U - zohDynamicsInitMat N A *ᵥ x₀) := by
  simpa using zoh_ivp_unique_leftInv A B (x₀ := x₀) (X := zohStackState x₀ Xtail) (U := U)
    (zohInitState_zohStackState x₀ Xtail)

end StackedAlgebra

/-! ### 4. Scalar damped stability comparison and concrete `N = 2` witness -/

section StabilityAndWitnesses

/-- Evaluation of `Dynamics.zohStateMat` on the scalar damped $1 \times 1$ matrix
$-a I_1$: $\Phi(h) = \mathrm{diag}(e^{-a h})$. -/
theorem zohStateMat_fin_one_neg_smul (a h : ℝ) :
    zohStateMat ((-a) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) h =
      Matrix.diagonal (fun _ : Fin 1 ↦ Real.exp (-(a * h))) := by
  have hmat : h • ((-a) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) =
      Matrix.diagonal (fun _ : Fin 1 ↦ -(a * h)) := by
    ext i j
    fin_cases i; fin_cases j
    simp
    ring
  rw [zohStateMat_def, hmat, Matrix.exp_diagonal]
  ext i j
  fin_cases i; fin_cases j
  simp [Real.exp_eq_exp_ℝ]

/-- Evaluation of `Dynamics.zohInputMat` on the scalar damped $1 \times 1$ system
$(-a I_1, I_1)$ for nonzero $a \neq 0$:
$B_d(h) = \mathrm{diag}\bigl((1 - e^{-a h}) / a\bigr)$. -/
theorem zohInputMat_fin_one_neg_smul {a : ℝ} (ha : a ≠ 0) (h : ℝ) :
    zohInputMat ((-a) • (1 : Matrix (Fin 1) (Fin 1) ℝ))
        (1 : Matrix (Fin 1) (Fin 1) ℝ) h =
      Matrix.diagonal (fun _ : Fin 1 ↦ (1 - Real.exp (-(a * h))) / a) := by
  open scoped Matrix.Norms.L2Operator in
  rw [zohInputMat_eq_integral_exp_mul, Matrix.mul_one]
  let A : Matrix (Fin 1) (Fin 1) ℝ := (-a) • (1 : Matrix (Fin 1) (Fin 1) ℝ)
  let ev : Matrix (Fin 1) (Fin 1) ℝ →L[ℝ] ℝ :=
    (Matrix.entryLinearMap ℝ ℝ (0 : Fin 1) (0 : Fin 1)).toContinuousLinearMap
  have h00_int :
      (∫ τ in (0 : ℝ)..h, NormedSpace.exp (τ • A)) 0 0 =
        ∫ τ in (0 : ℝ)..h, Real.exp (-(a * τ)) := by
    open scoped Matrix.Norms.L2Operator in
    have hint : IntervalIntegrable (fun τ : ℝ ↦ NormedSpace.exp (τ • A)) volume 0 h :=
      (continuous_zohStateMat A).intervalIntegrable 0 h
    open scoped Matrix.Norms.L2Operator in
    have hc := ev.intervalIntegral_comp_comm hint
    change ev (∫ τ in (0 : ℝ)..h, NormedSpace.exp (τ • A)) = _
    rw [← hc]
    refine intervalIntegral.integral_congr fun τ _ ↦ ?_
    change (zohStateMat A τ) 0 0 = Real.exp (-(a * τ))
    rw [zohStateMat_fin_one_neg_smul]
    simp
  have hscalar : (∫ τ in (0 : ℝ)..h, Real.exp (-(a * τ))) = (1 - Real.exp (-(a * h))) / a := by
    have hderiv : ∀ τ ∈ Set.uIcc (0 : ℝ) h,
        HasDerivAt (fun s : ℝ ↦ -Real.exp (-(a * s)) / a) (Real.exp (-(a * τ))) τ := by
      intro τ _
      have harg : HasDerivAt (fun s : ℝ ↦ -(a * s)) (-a) τ := by
        simpa using ((hasDerivAt_id τ).const_mul a).fun_neg
      have hexp := (Real.hasDerivAt_exp (-(a * τ))).comp τ harg
      refine (hexp.neg.div_const a).congr_deriv ?_
      field_simp [ha]
    have hcont : Continuous fun τ : ℝ ↦ Real.exp (-(a * τ)) := by fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 h)]
    simp only [mul_zero, neg_zero, Real.exp_zero]
    ring
  ext i j
  fin_cases i; fin_cases j
  simpa [A, hscalar] using h00_int

/-- **Scalar stability preservation under ZOH vs forward Euler**: for $\dot x = -a x$ with
$a > 0$ and step size $h > 0$:
1. The ZOH contraction factor $e^{-a h}$ satisfies $|e^{-a h}| < 1$ for every $h > 0$, with
   $|e^{-a h}|^k < 1$ for $k \ge 1$ and $\lim_{k \to \infty} |e^{-a h}|^k = 0$.
2. The forward Euler factor $1 - a h$ satisfies $|1 - a h| < 1 \iff h < 2 / a$,
   $|1 - a h| = 1 \iff h = 2 / a$, and $|1 - a h| > 1 \iff h > 2 / a$, with $|(1 - a h)^k| > 1$
   for $k \ge 1$ and $\lim_{k \to \infty} |(1 - a h)^k| = \infty$ whenever $h > 2 / a$. -/
theorem zoh_vs_forwardEuler_scalar_stability {a h : ℝ} (ha : 0 < a) (hh : 0 < h) :
    (|Real.exp (-(a * h))| < 1 ∧
      (∀ k : ℕ, 0 < k → |Real.exp (-(a * h))| ^ k < 1) ∧
      Filter.Tendsto (fun k : ℕ ↦ |Real.exp (-(a * h))| ^ k) Filter.atTop (nhds 0)) ∧
    ((|1 - a * h| < 1 ↔ h < 2 / a) ∧
      (|1 - a * h| = 1 ↔ h = 2 / a) ∧
      (1 < |1 - a * h| ↔ 2 / a < h) ∧
      (2 / a < h →
        (∀ k : ℕ, 0 < k → 1 < |(1 - a * h) ^ k|) ∧
        Filter.Tendsto (fun k : ℕ ↦ |(1 - a * h) ^ k|) Filter.atTop Filter.atTop)) := by
  have hah : 0 < a * h := mul_pos ha hh
  have hexp_pos : 0 < Real.exp (-(a * h)) := Real.exp_pos _
  have hexp_lt : Real.exp (-(a * h)) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hah)
  have habs_exp : |Real.exp (-(a * h))| = Real.exp (-(a * h)) := abs_of_pos hexp_pos
  have hzoh : |Real.exp (-(a * h))| < 1 := by
    rw [habs_exp]
    exact hexp_lt
  have hzoh_pow : ∀ k : ℕ, 0 < k → |Real.exp (-(a * h))| ^ k < 1 := fun k hk ↦
    pow_lt_one₀ (abs_nonneg _) hzoh hk.ne'
  have hzoh_tend :
      Filter.Tendsto (fun k : ℕ ↦ |Real.exp (-(a * h))| ^ k) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (abs_nonneg _) hzoh
  have hlt_iff : |1 - a * h| < 1 ↔ h < 2 / a := by
    rw [abs_lt, lt_div_iff₀ ha]
    constructor
    · intro hbound
      nlinarith
    · intro hbound
      exact ⟨by linarith, by linarith⟩
  have heq_iff : |1 - a * h| = 1 ↔ h = 2 / a := by
    rw [eq_div_iff ha.ne', abs_eq zero_le_one]
    constructor
    · rintro (hpos | hneg)
      · linarith
      · linarith
    · intro heq
      right
      linarith
  have hgt_iff : 1 < |1 - a * h| ↔ 2 / a < h := by
    rw [lt_abs, div_lt_iff₀ ha]
    constructor
    · rintro (hpos | hneg)
      · linarith
      · linarith
    · intro hgt
      right
      linarith
  have heuler_div :
      2 / a < h →
        (∀ k : ℕ, 0 < k → 1 < |(1 - a * h) ^ k|) ∧
        Filter.Tendsto (fun k : ℕ ↦ |(1 - a * h) ^ k|) Filter.atTop Filter.atTop := by
    intro hgt
    have h1 : 1 < |1 - a * h| := hgt_iff.mpr hgt
    refine ⟨fun k hk ↦ ?_, ?_⟩
    · rw [abs_pow]
      exact one_lt_pow₀ h1 hk.ne'
    · simp_rw [abs_pow]
      exact tendsto_pow_atTop_atTop_of_one_lt h1
  exact ⟨⟨hzoh, hzoh_pow, hzoh_tend⟩, ⟨hlt_iff, heq_iff, hgt_iff, heuler_div⟩⟩

/-- **Concrete `N = 2` exact ZOH trajectory and forward Euler instability witness**:
on $[0, 6]$ with $N = 2$ ($h = 3$), scalar generator $\tilde A = [-1]$, input matrix
$\tilde B = [1]$, $x_0 = 0$, and staircase control $u(0) = 1$, $u(1) = 0$:
1. The piecewise-$C^1$ trajectory $x(t) = 1 - e^{-t}$ on $[0, 3]$ and
   $x(t) = (1 - e^{-3}) e^{-(t - 3)}$ on $[3, 6]$ solves
   $\dot x = \tilde A x + \tilde B u_{\mathrm{pc}}$ off $\{0, 3, 6\}$, agrees with
   `Matrix.controlTrajectory` at $t = 0, 3, 6$, and satisfies both the stacked linear system
   $F \bm{X} = G \bm{U}$ and the left-inverse solution formula.
2. On the same step size $h = 3 > 2 / 1$, the ZOH state factor satisfies $|e^{-3}| < 1$ and
   $|(e^{-3})^2| < 1$, whereas the forward Euler factor $1 - 3 = -2$ satisfies $|1 - 3| > 1$ and
   $|(1 - 3)^2| = 4 > 1$. -/
theorem witness_zoh_exact_and_euler_instability :
    let A : Matrix (Fin 1) (Fin 1) ℝ := -(1 : Matrix (Fin 1) (Fin 1) ℝ)
    let B : Matrix (Fin 1) (Fin 1) ℝ := 1
    let h : ℝ := timeGridStep 0 6 2
    let Ad : Matrix (Fin 1) (Fin 1) ℝ := zohStateMat A h
    let Bd : Matrix (Fin 1) (Fin 1) ℝ := zohInputMat A B h
    let u : ℕ → Fin 1 → ℝ := fun k _ ↦ if k = 0 then 1 else 0
    let x : ℝ → Fin 1 → ℝ := fun t _ ↦
      if t ≤ 3 then 1 - Real.exp (-t) else (1 - Real.exp (-3)) * Real.exp (-(t - 3))
    let X : Fin 3 × Fin 1 → ℝ := fun p ↦ x (timeGridNode 0 6 2 p.1.val) p.2
    let U : Fin 2 × Fin 1 → ℝ := fun q ↦ u q.1.val q.2
    h = 3 ∧
      ContinuousOn x (Set.Icc 0 6) ∧
      (∀ t ∈ Set.Ioo (0 : ℝ) 6 \ (gridNodesFinset 0 6 2 : Set ℝ),
        HasDerivAt x (A *ᵥ x t + B *ᵥ piecewiseConstFun 0 6 2 u t) t) ∧
      (∀ k ≤ 2, x (timeGridNode 0 6 2 k) = Matrix.controlTrajectory Ad Bd 0 u k) ∧
      x 3 = (fun _ ↦ 1 - Real.exp (-3)) ∧
      x 6 = (fun _ ↦ Real.exp (-3) * (1 - Real.exp (-3))) ∧
      zohDynamicsMat 2 Ad *ᵥ X = zohInputStackedMat 2 Bd *ᵥ U ∧
      zohTailState X =
        (((zohDynamicsTailMat 2 Ad)ᵀ * zohDynamicsTailMat 2 Ad)⁻¹ *
          (zohDynamicsTailMat 2 Ad)ᵀ) *ᵥ
          (zohInputStackedMat 2 Bd *ᵥ U - zohDynamicsInitMat 2 Ad *ᵥ 0) ∧
      (|Ad 0 0| < 1 ∧ |(Ad ^ 2 *ᵥ (fun _ ↦ 1)) 0| < 1) ∧
      (1 < |1 - (1 : ℝ) * h| ∧ 1 < |(1 - (1 : ℝ) * h) ^ 2|) := by
  intro A B h Ad Bd u x X U
  have hh : h = 3 := by
    rw [show h = timeGridStep 0 6 2 from rfl, timeGridStep_apply]
    norm_num
  have hA_eq : A = (-1 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    simp [A]
  have hAd_eq : Ad = Matrix.diagonal (fun _ : Fin 1 ↦ Real.exp (-3)) := by
    dsimp [Ad]
    rw [hh, hA_eq]
    simpa using zohStateMat_fin_one_neg_smul 1 3
  have hBd_eq : Bd = Matrix.diagonal (fun _ : Fin 1 ↦ 1 - Real.exp (-3)) := by
    dsimp [Bd]
    rw [hh, hA_eq]
    simpa using zohInputMat_fin_one_neg_smul (a := 1) one_ne_zero 3
  let x₁ : ℝ → ℝ := fun t ↦ 1 - Real.exp (-t)
  let x₂ : ℝ → ℝ := fun t ↦ (1 - Real.exp (-3)) * Real.exp (-(t - 3))
  have hx1_cont : Continuous x₁ := by fun_prop
  have hx2_cont : Continuous x₂ := by fun_prop
  have hmatch : x₁ 3 = x₂ 3 := by simp [x₁, x₂]
  have hx_scalar_cont : Continuous (fun t ↦ if t ≤ (3 : ℝ) then x₁ t else x₂ t) :=
    hx1_cont.if_le hx2_cont continuous_id continuous_const (fun t (h3 : t = 3) ↦ by rw [h3, hmatch])
  have hx_cont : ContinuousOn x (Set.Icc 0 6) :=
    (continuous_pi fun _ ↦ hx_scalar_cont).continuousOn
  have hnodes : ∀ k : ℕ, timeGridNode 0 6 2 k = (k : ℝ) * 3 := fun k ↦ by
    rw [timeGridNode_apply, timeGridStep_apply]
    norm_num
  have hx_deriv : ∀ t ∈ Set.Ioo (0 : ℝ) 6 \ (gridNodesFinset 0 6 2 : Set ℝ),
      HasDerivAt x (A *ᵥ x t + B *ᵥ piecewiseConstFun 0 6 2 u t) t := by
    intro t ht
    have ht_ne3 : t ≠ 3 := by
      intro h3
      apply ht.2
      rw [Finset.mem_coe, mem_gridNodesFinset_iff]
      exact ⟨1, by omega, by rw [hnodes 1]; norm_num [h3]⟩
    rw [hasDerivAt_pi]
    intro i
    rcases lt_or_gt_of_ne ht_ne3 with hlt3 | hgt3
    · have ht_Ico : t ∈ Set.Ico (timeGridNode 0 6 2 0) (timeGridNode 0 6 2 1) := by
        rw [hnodes 0, hnodes 1]
        norm_num
        exact ⟨ht.1.1.le, hlt3⟩
      have hpc : piecewiseConstFun 0 6 2 u t = u 0 :=
        piecewiseConstFun_apply_of_mem_Ico (by norm_num) (by omega) u ht_Ico
      have hderiv_x1 : HasDerivAt x₁ (-(1 - Real.exp (-t)) + 1) t := by
        have hd := ((hasDerivAt_const t (1 : ℝ)).sub
          ((Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)))
        refine hd.congr_deriv ?_
        ring
      have hev : (fun s ↦ x s i) =ᶠ[nhds t] x₁ := by
        filter_upwards [gt_mem_nhds hlt3] with s hs
        simp [x, x₁, hs.le]
      have hval : (A *ᵥ x t + B *ᵥ piecewiseConstFun 0 6 2 u t) i = -(1 - Real.exp (-t)) + 1 := by
        rw [hpc]
        fin_cases i
        simp [A, B, x, u, hlt3.le, Matrix.mulVec, dotProduct]
      rw [hval]
      exact hderiv_x1.congr_of_eventuallyEq hev
    · have ht_Ico : t ∈ Set.Ico (timeGridNode 0 6 2 1) (timeGridNode 0 6 2 2) := by
        rw [hnodes 1, hnodes 2]
        norm_num
        exact ⟨hgt3.le, ht.1.2⟩
      have hpc : piecewiseConstFun 0 6 2 u t = u 1 :=
        piecewiseConstFun_apply_of_mem_Ico (by norm_num) (by omega) u ht_Ico
      have hderiv_x2 : HasDerivAt x₂ (-((1 - Real.exp (-3)) * Real.exp (-(t - 3)))) t := by
        have harg : HasDerivAt (fun s : ℝ ↦ -(s - 3)) (-1 : ℝ) t :=
          ((hasDerivAt_id t).sub_const 3).fun_neg
        have hd := ((Real.hasDerivAt_exp (-(t - 3))).comp t harg).const_mul (1 - Real.exp (-3))
        refine hd.congr_deriv ?_
        ring
      have hev : (fun s ↦ x s i) =ᶠ[nhds t] x₂ := by
        filter_upwards [lt_mem_nhds hgt3] with s hs
        simp [x, x₂, hs.not_ge]
      have hval : (A *ᵥ x t + B *ᵥ piecewiseConstFun 0 6 2 u t) i =
          -((1 - Real.exp (-3)) * Real.exp (-(t - 3))) := by
        rw [hpc]
        fin_cases i
        simp [A, B, x, u, hgt3.not_ge, Matrix.mulVec, dotProduct]
      rw [hval]
      exact hderiv_x2.congr_of_eventuallyEq hev
  have htraj : ∀ k ≤ 2, x (timeGridNode 0 6 2 k) = Matrix.controlTrajectory Ad Bd 0 u k := by
    have hraw := eq_zoh_trajectory_of_piecewiseConstFun (A := A) (B := B) (a := 0) (b := 6)
      (N := 2) (u := u) (by norm_num) hx_cont hx_deriv
    have hx0 : x 0 = 0 := by
      ext i
      simp [x]
    simpa only [hx0] using hraw
  have hx3 : x 3 = (fun _ ↦ 1 - Real.exp (-3)) := by
    ext i
    simp [x]
  have hx6 : x 6 = (fun _ ↦ Real.exp (-3) * (1 - Real.exp (-3))) := by
    ext i
    have hnot : ¬ (6 : ℝ) ≤ 3 := by norm_num
    simp [x, hnot, mul_comm]
    ring_nf
  have hstack : zohDynamicsMat 2 Ad *ᵥ X = zohInputStackedMat 2 Bd *ᵥ U := by
    rw [zohDynamicsMat_mulVec_eq_iff]
    intro k
    have hstep := eq_zoh_step_of_piecewiseConstFun (A := A) (B := B) (a := 0) (b := 6)
      (N := 2) (u := u) (by norm_num) hx_cont hx_deriv k.val k.isLt
    change (fun i ↦ x (timeGridNode 0 6 2 (k.val + 1)) i) =
      Ad *ᵥ (fun i ↦ x (timeGridNode 0 6 2 k.val) i) + Bd *ᵥ (fun j ↦ u k.val j)
    simpa [Ad, Bd, h] using hstep
  have hx0_init : zohInitState X = 0 := by
    ext i
    simp [zohInitState_apply, X, x]
  have hivp :
      zohTailState X =
        (((zohDynamicsTailMat 2 Ad)ᵀ * zohDynamicsTailMat 2 Ad)⁻¹ *
          (zohDynamicsTailMat 2 Ad)ᵀ) *ᵥ
          (zohInputStackedMat 2 Bd *ᵥ U - zohDynamicsInitMat 2 Ad *ᵥ 0) :=
    (zoh_ivp_unique_leftInv Ad Bd (x₀ := 0) (X := X) (U := U) hx0_init).mp hstack
  have hstab := zoh_vs_forwardEuler_scalar_stability (a := 1) (h := 3) one_pos (by norm_num)
  have hAd00 : |Ad 0 0| < 1 := by
    rw [hAd_eq]
    simp
  have hAd2 : |(Ad ^ 2 *ᵥ (fun _ ↦ 1)) 0| < 1 := by
    rw [hAd_eq]
    have hsq : (Matrix.diagonal (fun _ : Fin 1 ↦ Real.exp (-3))) ^ 2 =
        Matrix.diagonal (fun _ : Fin 1 ↦ (Real.exp (-3)) ^ 2) := by
      ext i j
      fin_cases i; fin_cases j
      simp [pow_two, Matrix.mul_apply]
    rw [hsq]
    simp [Matrix.mulVec_diagonal]
  have heuler1 : 1 < |1 - (1 : ℝ) * h| := by
    rw [hh]
    norm_num
  have heuler2 : 1 < |(1 - (1 : ℝ) * h) ^ 2| := by
    rw [hh]
    norm_num
  exact ⟨hh, hx_cont, hx_deriv, htraj, hx3, hx6, hstack, hivp, ⟨hAd00, hAd2⟩, ⟨heuler1, heuler2⟩⟩

end StabilityAndWitnesses

end Dynamics

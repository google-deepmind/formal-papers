/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Data.Fin.MonomialCalculus
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Data.Matrix.Mul
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Iterated Autonomous ODE Jets and High-Order Taylor Flows

Iterated Cauchy–Kovalevskaya / autonomous Lie-derivative jet operators `J_n(v)` and `k`-th order
Taylor trajectory steps for autonomous ordinary differential equations `x'(t) = v(x(t))` on real
normed spaces and finite-dimensional coordinate spaces `Fin d → ℝ`:

1. **Coordinate partial derivative calculus** (on `MultiIndex.coordDeriv ℝ`): pointwise linearity,
   Leibniz product rule, basis decomposition of Fréchet differentials, `ContDiff` preservation,
   and Schwarz symmetry of mixed second partials (`ODE.coordDeriv_comm`).
2. **Iterated autonomous jets and Taylor trajectory steps** (`ODE.autonomousJet`,
   `ODE.autonomousTaylorStep`, `ODE.autonomousTaylorStep4`): recursive definition
   `J₀(v)(x) = x`, `J_{n+1}(v)(x) = D(J_n(v))(x)(v(x))`, exact evaluation on constant and linear /
   matrix vector fields, and explicit 4th-order Taylor step expansion.
3. **Chain rule, solution regularity, and iterated derivatives**
   (`ODE.hasDerivAt_autonomousJet_comp`, `ODE.contDiff_autonomousJet`,
   `ODE.contDiffOn_of_hasDerivAt_autonomous`, `ODE.iteratedDeriv_eq_autonomousJet_on`,
   `ODE.iteratedDeriv_eq_autonomousJet`).
4. **Explicit componentwise tensor-contraction expansions up to order 4**
   (`ODE.autonomousJet_one_apply`, `ODE.autonomousJet_two_apply`, `ODE.autonomousJet_three_apply`,
   `ODE.autonomousJet_four_apply`) on `Fin d → ℝ`, combining the chain rule, product rule, and
   Schwarz symmetry to produce the exact combinatorial factor `3` in the fourth-order expansion.
5. **Integral remainder and sharp `O(|dt|^{k+1})` Taylor error bounds**
   (`ODE.sub_autonomousTaylorStep_eq_integral`, `ODE.norm_sub_autonomousTaylorStep_le_on`,
   `ODE.norm_sub_autonomousTaylorStep_le`, `ODE.norm_sub_autonomousTaylorStep4_le_on`,
   `ODE.norm_sub_autonomousTaylorStep4_le`) yielding `M * |dt|^5 / 120` at order `4`.
6. **Non-vacuity and sharpness witnesses**: 3D rigid-body rotation and the nonlinear 1D field
   `v(x) = x^2` demonstrating nonvanishing jets up to order `4` and sharpness of the factor `3` in
   `ODE.autonomousJet_four_apply`.

## Main declarations

* `ODE.coordDeriv_const`, `ODE.coordDeriv_add`, `ODE.coordDeriv_sub`, `ODE.coordDeriv_neg`,
  `ODE.coordDeriv_mul`, `ODE.coordDeriv_sum_at`, `ODE.coordDeriv_proj`, `ODE.coordDeriv_clm`,
  `ODE.fderiv_apply_eq_sum_coordDeriv`, `ODE.fderiv_apply_eq_sum_coordDeriv_real`,
  `ODE.contDiff_coordDeriv`, `ODE.coordDeriv_comm`.
* `ODE.autonomousJet`, `ODE.autonomousJet_zero`, `ODE.autonomousJet_succ`, `ODE.autonomousJet_one`,
  `ODE.autonomousJet_two`, `ODE.autonomousJet_const`, `ODE.autonomousJet_zero_field`,
  `ODE.autonomousJet_clm`, `ODE.autonomousJet_mulVec`.
* `ODE.autonomousTaylorStep`, `ODE.autonomousTaylorStep_def`, `ODE.autonomousTaylorStep_zero`,
  `ODE.autonomousTaylorStep_zero_dt`, `ODE.autonomousTaylorStep_succ`,
  `ODE.autonomousTaylorStep_one`, `ODE.autonomousTaylorStep4`, `ODE.autonomousTaylorStep_const`,
  `ODE.autonomousTaylorStep_mulVec`.
* `ODE.hasDerivAt_autonomousJet_comp`, `ODE.contDiff_autonomousJet`,
  `ODE.contDiff_autonomousJet_top`, `ODE.contDiff_autonomousJet_infty`,
  `ODE.differentiable_autonomousJet`, `ODE.contDiffOn_of_hasDerivAt_autonomous`,
  `ODE.iteratedDeriv_eq_autonomousJet_on`, `ODE.iteratedDeriv_eq_autonomousJet`.
* `ODE.autonomousJet_one_apply`, `ODE.autonomousJet_two_apply`, `ODE.autonomousJet_three_apply`,
  `ODE.autonomousJet_four_apply`.
* `ODE.sub_autonomousTaylorStep_eq_integral`, `ODE.norm_sub_autonomousTaylorStep_le_on`,
  `ODE.norm_sub_autonomousTaylorStep_le`, `ODE.norm_sub_autonomousTaylorStep4_le_on`,
  `ODE.norm_sub_autonomousTaylorStep4_le`.
* `ODE.rigidRotation3D`, `ODE.rigidRotation3D_def`, `ODE.autonomousJet_rigidRotation3D`,
  `ODE.autonomousJet_rigidRotation3D_ne_zero`, `ODE.autonomousJet_sq1D`,
  `ODE.autonomousJet_sq1D_four_terms_witness`.

## References

* Yue Guo, Felix Dietrich, Tom Bertalan, Danimir T. Doncevic, Manuel Dahmen, et al.,
  *Personalized Algorithm Generation: A Case Study in Learning ODE Integrators*,
  arXiv:2105.01303 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter Finset MultiIndex Set
open scoped Interval Nat Topology

namespace ODE

/-! ### 1. Coordinate Partial Derivative Calculus on `Fin d → ℝ` -/

section CoordPartial

open scoped ContDiff

variable {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem coordDeriv_const (c : E) (j : Fin d) (x : Fin d → ℝ) :
    coordDeriv ℝ j (fun _ : Fin d → ℝ ↦ c) x = 0 := by simp [coordDeriv_apply]

/-- Additivity of coordinate partial derivatives at a point of differentiability. -/
theorem coordDeriv_add {f g : (Fin d → ℝ) → E} {x : Fin d → ℝ}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (j : Fin d) :
    coordDeriv ℝ j (fun y ↦ f y + g y) x = coordDeriv ℝ j f x + coordDeriv ℝ j g x := by
  simp [coordDeriv_apply, fderiv_fun_add hf hg]

/-- Negation rule for coordinate partial derivatives. -/
theorem coordDeriv_neg (f : (Fin d → ℝ) → E) (j : Fin d) (x : Fin d → ℝ) :
    coordDeriv ℝ j (fun y ↦ -f y) x = -coordDeriv ℝ j f x := by simp [coordDeriv_apply]

/-- Subtraction rule for coordinate partial derivatives at a point of differentiability. -/
theorem coordDeriv_sub {f g : (Fin d → ℝ) → E} {x : Fin d → ℝ}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (j : Fin d) :
    coordDeriv ℝ j (fun y ↦ f y - g y) x = coordDeriv ℝ j f x - coordDeriv ℝ j g x := by
  simp [coordDeriv_apply, fderiv_fun_sub hf hg]

/-- Leibniz product rule for scalar coordinate partial derivatives. -/
theorem coordDeriv_mul {f g : (Fin d → ℝ) → ℝ} {x : Fin d → ℝ}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (j : Fin d) :
    coordDeriv ℝ j (fun y ↦ f y * g y) x =
      coordDeriv ℝ j f x * g x + f x * coordDeriv ℝ j g x := by
  simp only [coordDeriv_apply, fderiv_fun_mul hf hg, add_apply, smul_apply, smul_eq_mul]; ring

/-- Pointwise finite-sum linearity of coordinate partial derivatives. -/
theorem coordDeriv_sum_at {ι : Type*} (s : Finset ι) {f : ι → (Fin d → ℝ) → E} {x : Fin d → ℝ}
    (hf : ∀ k ∈ s, DifferentiableAt ℝ (f k) x) (j : Fin d) :
    coordDeriv ℝ j (fun y ↦ ∑ k ∈ s, f k y) x = ∑ k ∈ s, coordDeriv ℝ j (f k) x := by
  simp [coordDeriv_apply, fderiv_fun_sum hf]

/-- Coordinate partial derivative of a continuous linear map is evaluation on `Pi.single j 1`. -/
theorem coordDeriv_clm (L : (Fin d → ℝ) →L[ℝ] E) (j : Fin d) (x : Fin d → ℝ) :
    coordDeriv ℝ j (fun y ↦ L y) x = L (Pi.single j 1) := by simp [coordDeriv_apply]

/-- Coordinate partial derivative of a coordinate projection `y ↦ y i`. -/
theorem coordDeriv_proj (i j : Fin d) (x : Fin d → ℝ) :
    coordDeriv ℝ j (fun y : Fin d → ℝ ↦ y i) x = if i = j then 1 else 0 := by
  have h := coordDeriv_clm (ContinuousLinearMap.proj (R := ℝ) i : (Fin d → ℝ) →L[ℝ] ℝ) j x
  simpa [Pi.single_apply, eq_comm] using h

/-- Expansion of the Fréchet differential `fderiv ℝ f x w` in terms of coordinate partials. -/
theorem fderiv_apply_eq_sum_coordDeriv {f : (Fin d → ℝ) → E} (x w : Fin d → ℝ) :
    fderiv ℝ f x w = ∑ j : Fin d, w j • coordDeriv ℝ j f x := by
  have hw : w = ∑ j : Fin d, w j • Pi.single j (1 : ℝ) := by
    ext i
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hw]
  simp [map_sum, map_smul, coordDeriv_apply]

/-- Scalar specialization of `ODE.fderiv_apply_eq_sum_coordDeriv`. -/
theorem fderiv_apply_eq_sum_coordDeriv_real {f : (Fin d → ℝ) → ℝ} (x w : Fin d → ℝ) :
    fderiv ℝ f x w = ∑ j : Fin d, coordDeriv ℝ j f x * w j := by
  rw [fderiv_apply_eq_sum_coordDeriv]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [smul_eq_mul, mul_comm]

/-- A coordinate partial derivative of a `C^m` function is `C^r` whenever `r + 1 ≤ m`. -/
theorem contDiff_coordDeriv {f : (Fin d → ℝ) → E} {m r : ℕ∞ω}
    (hf : ContDiff ℝ m f) (hrm : r + 1 ≤ m) (j : Fin d) :
    ContDiff ℝ r (coordDeriv ℝ j f) := by
  rw [coordDeriv_def]
  exact (hf.fderiv_right hrm).clm_apply contDiff_const

/-- **Schwarz symmetry** for coordinate partial derivatives: if `f` is `C^2` at `x`, then
`∂_j (∂_k f)(x) = ∂_k (∂_j f)(x)`. -/
theorem coordDeriv_comm {f : (Fin d → ℝ) → E} {x : Fin d → ℝ}
    (hf : ContDiffAt ℝ 2 f x) (j k : Fin d) :
    coordDeriv ℝ j (coordDeriv ℝ k f) x = coordDeriv ℝ k (coordDeriv ℝ j f) x := by
  have hdiff : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (by norm_num : (1 : ℕ∞ω) + 1 ≤ 2)).differentiableAt one_ne_zero
  have heval : ∀ a b : Fin d, coordDeriv ℝ a (coordDeriv ℝ b f) x =
      fderiv ℝ (fderiv ℝ f) x (Pi.single a 1) (Pi.single b 1) := fun a b ↦ by
    have hclm := (hdiff.hasFDerivAt.clm_apply (hasFDerivAt_const (Pi.single b (1 : ℝ)) x)).fderiv
    rw [coordDeriv_apply, coordDeriv_def, hclm]
    simp
  rw [heval j k, heval k j]
  exact hf.isSymmSndFDerivAt (by simp) (Pi.single j 1) (Pi.single k 1)

end CoordPartial

/-! ### 2. Iterated Autonomous Jets and Taylor Trajectory Steps -/

section AutonomousJet

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Iterated Cauchy–Kovalevskaya / Lie-derivative jet operator for an autonomous vector field
`v : E → E`: `autonomousJet v 0 x = x` and
`autonomousJet v (n + 1) x = fderiv ℝ (autonomousJet v n) x (v x)`. -/
def autonomousJet (v : E → E) : ℕ → E → E
  | 0 => fun x ↦ x
  | n + 1 => fun x ↦ fderiv ℝ (autonomousJet v n) x (v x)

@[simp, grind =]
theorem autonomousJet_zero (v : E → E) (x : E) : autonomousJet v 0 x = x := rfl

/-- Recursive step defining `autonomousJet v (n + 1)`. -/
theorem autonomousJet_succ (v : E → E) (n : ℕ) (x : E) :
    autonomousJet v (n + 1) x = fderiv ℝ (autonomousJet v n) x (v x) := rfl

@[simp, grind =]
theorem autonomousJet_one (v : E → E) (x : E) : autonomousJet v 1 x = v x := by
  change fderiv ℝ (fun y : E ↦ y) x (v x) = v x; rw [fderiv_fun_id]; rfl

/-- Explicit formula for the second-order autonomous jet `J₂(v)(x) = Dv(x)(v(x))`. -/
theorem autonomousJet_two (v : E → E) (x : E) : autonomousJet v 2 x = fderiv ℝ v x (v x) := by
  rw [autonomousJet_succ, show autonomousJet v 1 = v from funext (autonomousJet_one v)]

/-- For a constant vector field `v(x) = c`, all autonomous jets of order `n ≥ 2` vanish. -/
theorem autonomousJet_const (c : E) {n : ℕ} (hn : 2 ≤ n) (x : E) :
    autonomousJet (fun _ : E ↦ c) n x = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn; clear hn
  induction k generalizing x with
  | zero => rw [zero_add, autonomousJet_two]; simp
  | succ k ih =>
    have hfun : autonomousJet (fun _ : E ↦ c) (k + 2) = fun _ ↦ (0 : E) := funext ih
    rw [show k + 1 + 2 = (k + 2) + 1 by omega, autonomousJet_succ, hfun]; simp

/-- For the zero vector field, all autonomous jets of positive order vanish. -/
@[simp]
theorem autonomousJet_zero_field (n : ℕ) (x : E) : autonomousJet (0 : E → E) (n + 1) x = 0 := by
  rw [autonomousJet_succ]; simp

/-- For a continuous linear vector field `L : E →L[ℝ] E`, the `n`-th autonomous jet is `L ^ n`. -/
theorem autonomousJet_clm (L : E →L[ℝ] E) (n : ℕ) (x : E) :
    autonomousJet (fun y ↦ L y) n x = (L ^ n) x := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    have hfun : autonomousJet (fun y ↦ L y) n = fun y ↦ (L ^ n) y := funext ih
    rw [autonomousJet_succ, hfun, ContinuousLinearMap.fderiv, pow_succ]; rfl

/-- For a linear matrix vector field `v(x) = A *ᵥ x` on `Fin d → ℝ`, the `n`-th autonomous jet is
`(A ^ n) *ᵥ x`. -/
theorem autonomousJet_mulVec {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (n : ℕ) (x : Fin d → ℝ) :
    autonomousJet A.mulVec n x = (A ^ n).mulVec x := by
  let L : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ) := A.mulVecLin.toContinuousLinearMap
  have hpow : ∀ k : ℕ, ∀ y : Fin d → ℝ, (L ^ k) y = (A ^ k).mulVec y := fun k ↦ by
    induction k with
    | zero => intro y; simp
    | succ k ih =>
      intro y; change (L ^ k) (L y) = (A ^ (k + 1)).mulVec y
      rw [ih, show L y = A.mulVec y from rfl, pow_succ, Matrix.mulVec_mulVec]
  rw [show A.mulVec = fun y ↦ L y from rfl, autonomousJet_clm, hpow]

/-- The `k`-th order autonomous Taylor trajectory step
`∑ n ∈ Finset.range (k + 1), (dt ^ n / n!) • J_n(v)(x)`. -/
def autonomousTaylorStep (v : E → E) (k : ℕ) (x : E) (dt : ℝ) : E :=
  ∑ n ∈ Finset.range (k + 1), (dt ^ n / (n.factorial : ℝ)) • autonomousJet v n x

/-- Explicit defining formula for `ODE.autonomousTaylorStep`. -/
theorem autonomousTaylorStep_def (v : E → E) (k : ℕ) (x : E) (dt : ℝ) :
    autonomousTaylorStep v k x dt =
      ∑ n ∈ Finset.range (k + 1), (dt ^ n / (n.factorial : ℝ)) • autonomousJet v n x := rfl

@[simp, grind =]
theorem autonomousTaylorStep_zero (v : E → E) (x : E) (dt : ℝ) :
    autonomousTaylorStep v 0 x dt = x := by simp [autonomousTaylorStep_def]

@[simp, grind =]
theorem autonomousTaylorStep_zero_dt (v : E → E) (k : ℕ) (x : E) :
    autonomousTaylorStep v k x 0 = x := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [autonomousTaylorStep_def, Finset.sum_range_succ, ← autonomousTaylorStep_def, ih]; simp

/-- Recursive relation between orders `k` and `k + 1` of `ODE.autonomousTaylorStep`. -/
theorem autonomousTaylorStep_succ (v : E → E) (k : ℕ) (x : E) (dt : ℝ) :
    autonomousTaylorStep v (k + 1) x dt =
      autonomousTaylorStep v k x dt +
        (dt ^ (k + 1) / ((k + 1).factorial : ℝ)) • autonomousJet v (k + 1) x := by
  rw [autonomousTaylorStep_def, Finset.sum_range_succ, ← autonomousTaylorStep_def]

/-- First-order autonomous Taylor step (explicit Euler step). -/
theorem autonomousTaylorStep_one (v : E → E) (x : E) (dt : ℝ) :
    autonomousTaylorStep v 1 x dt = x + dt • v x := by
  rw [autonomousTaylorStep_succ, autonomousTaylorStep_zero]; simp

/-- Explicit 4th-order autonomous Taylor trajectory step expansion. -/
theorem autonomousTaylorStep4 (v : E → E) (x : E) (dt : ℝ) :
    autonomousTaylorStep v 4 x dt =
      x + dt • autonomousJet v 1 x + (dt ^ 2 / 2) • autonomousJet v 2 x +
        (dt ^ 3 / 6) • autonomousJet v 3 x + (dt ^ 4 / 24) • autonomousJet v 4 x := by
  rw [autonomousTaylorStep_def]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pow_zero,
    Nat.factorial_zero, Nat.cast_one, div_one, one_smul, autonomousJet_zero, pow_one,
    Nat.factorial_one]
  norm_num [Nat.factorial]

/-- For a constant vector field `v(x) = c`, every Taylor step of order `k ≥ 1` is exact:
`x + dt • c`. -/
theorem autonomousTaylorStep_const (c : E) {k : ℕ} (hk : 1 ≤ k) (x : E) (dt : ℝ) :
    autonomousTaylorStep (fun _ : E ↦ c) k x dt = x + dt • c := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk; clear hk
  induction m with
  | zero => rw [zero_add, autonomousTaylorStep_one]
  | succ m ih =>
    rw [show m + 1 + 1 = (m + 1) + 1 by omega, autonomousTaylorStep_succ, ih,
      autonomousJet_const c (by omega), smul_zero, add_zero]

/-- For a linear matrix vector field `v(x) = A *ᵥ x`, the `k`-th order Taylor step is the
truncated matrix exponential series applied to `x`. -/
theorem autonomousTaylorStep_mulVec {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (k : ℕ) (x : Fin d → ℝ) (dt : ℝ) :
    autonomousTaylorStep A.mulVec k x dt =
      ∑ n ∈ Finset.range (k + 1), (dt ^ n / (n.factorial : ℝ)) • (A ^ n).mulVec x := by
  rw [autonomousTaylorStep_def]
  exact Finset.sum_congr rfl fun n _ ↦ by rw [autonomousJet_mulVec]

end AutonomousJet

/-! ### 3. Chain Rule, Regularity, and Iterated Derivatives Along Solutions -/

section ChainRule

open scoped ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma le_of_add_one_le_add_one {r m : ℕ∞ω} (h : r + 1 ≤ m + 1) : r ≤ m := by
  cases r with
  | top => cases m with | top => exact le_rfl | coe _ => simp at h
  | coe r' =>
    cases m with
    | top => exact le_top
    | coe m' =>
      cases r' with
      | top =>
        cases m' with
        | top => exact le_rfl
        | coe m'' =>
          have h' : (⊤ : ℕ∞) + 1 ≤ (m'' : ℕ∞) + 1 := by exact_mod_cast h
          simp at h'
      | coe r'' =>
        cases m' with
        | top => exact WithTop.coe_le_coe.mpr le_top
        | coe m'' =>
          exact_mod_cast Nat.le_of_add_le_add_right (by exact_mod_cast h : r'' + 1 ≤ m'' + 1)

/-- **Chain rule for autonomous jets**: along a trajectory `x` satisfying `x'(t) = v(x(t))`,
differentiating `s ↦ J_n(v)(x(s))` at `t` yields `J_{n+1}(v)(x(t))`. -/
theorem hasDerivAt_autonomousJet_comp {v : E → E} {x : ℝ → E} {t : ℝ} {n : ℕ}
    (hx : HasDerivAt x (v (x t)) t)
    (hdiff : DifferentiableAt ℝ (autonomousJet v n) (x t)) :
    HasDerivAt (fun s ↦ autonomousJet v n (x s)) (autonomousJet v (n + 1) (x t)) t :=
  hdiff.hasFDerivAt.comp_hasDerivAt t hx

/-- Sharp smoothness preservation for iterated autonomous jets: if `v` is `C^m` and
`r + n ≤ m + 1`, then `autonomousJet v n` is `C^r`. -/
theorem contDiff_autonomousJet {v : E → E} {m r : ℕ∞ω} {n : ℕ}
    (hv : ContDiff ℝ m v) (hr : r + (n : ℕ∞ω) ≤ m + 1) :
    ContDiff ℝ r (autonomousJet v n) := by
  induction n generalizing r with
  | zero => exact contDiff_id
  | succ n ih =>
    cases n with
    | zero =>
      have h1 : autonomousJet v 1 = v := funext (autonomousJet_one v)
      rw [h1]
      exact hv.of_le (le_of_add_one_le_add_one (by simpa using hr))
    | succ k =>
      have hstep : (r + 1) + ((k + 1 : ℕ) : ℕ∞ω) ≤ m + 1 := by
        have hcast : ((k + 1 + 1 : ℕ) : ℕ∞ω) = ((k + 1 : ℕ) : ℕ∞ω) + 1 := by push_cast; rfl
        rw [hcast] at hr
        simpa [add_assoc, add_left_comm, add_comm] using hr
      have hjn : ContDiff ℝ (r + 1) (autonomousJet v (k + 1)) := ih hstep
      have hle : (1 : ℕ∞ω) ≤ ((k + 1 + 1 : ℕ) : ℕ∞ω) := by norm_cast; omega
      have h1 : r + 1 ≤ m + 1 := le_trans (add_le_add le_rfl hle) hr
      exact (hjn.fderiv_right le_rfl).clm_apply (hv.of_le (le_of_add_one_le_add_one h1))

/-- Analytic (`C^ω`, i.e., `⊤`) smoothness of all iterated jets of an analytic vector field. -/
theorem contDiff_autonomousJet_top {v : E → E} (hv : ContDiff ℝ ⊤ v) (n : ℕ) :
    ContDiff ℝ ⊤ (autonomousJet v n) :=
  contDiff_autonomousJet hv (by simp)

/-- `C^∞` smoothness of all iterated jets of a `C^∞` vector field. -/
theorem contDiff_autonomousJet_infty {v : E → E} (hv : ContDiff ℝ ∞ v) (n : ℕ) :
    ContDiff ℝ ∞ (autonomousJet v n) :=
  contDiff_autonomousJet hv (by simp)

/-- Differentiability of `autonomousJet v n` when `v` is `C^n`. -/
theorem differentiable_autonomousJet {v : E → E} {n : ℕ} (hv : ContDiff ℝ (n : ℕ∞ω) v) :
    Differentiable ℝ (autonomousJet v n) :=
  (contDiff_autonomousJet hv (by rw [add_comm])).differentiable one_ne_zero

/-- Regularity bootstrap for autonomous ODE solutions on an open set `s`: if `v` is `C^k` and
`x'(t) = v(x(t))` on an open set `s`, then `x` is `C^{k+1}` on `s`. -/
theorem contDiffOn_of_hasDerivAt_autonomous {v : E → E} {x : ℝ → E} {s : Set ℝ} {k : ℕ}
    (hs : IsOpen s) (hx : ∀ t ∈ s, HasDerivAt x (v (x t)) t) (hv : ContDiff ℝ (k : ℕ∞ω) v) :
    ContDiffOn ℝ ((k + 1 : ℕ) : ℕ∞ω) x s := by
  have hdiff : DifferentiableOn ℝ x s :=
    fun t ht ↦ (hx t ht).differentiableAt.differentiableWithinAt
  have hderiv : EqOn (deriv x) (v ∘ x) s := fun t ht ↦ (hx t ht).deriv
  induction k with
  | zero =>
    rw [show ((0 + 1 : ℕ) : ℕ∞ω) = (0 : ℕ∞ω) + 1 by norm_num,
      contDiffOn_succ_iff_deriv_of_isOpen hs]
    refine ⟨hdiff, fun h ↦ by simp at h, ?_⟩
    exact (contDiffOn_zero.mpr (hv.continuous.comp_continuousOn hdiff.continuousOn)).congr hderiv
  | succ k ih =>
    have hxk : ContDiffOn ℝ ((k + 1 : ℕ) : ℕ∞ω) x s :=
      ih (hv.of_le (by exact_mod_cast Nat.le_succ k))
    rw [show ((k + 1 + 1 : ℕ) : ℕ∞ω) = ((k + 1 : ℕ) : ℕ∞ω) + 1 by norm_cast,
      contDiffOn_succ_iff_deriv_of_isOpen hs]
    refine ⟨hdiff, fun h ↦ by simp at h, ?_⟩
    exact (hv.comp_contDiffOn hxk).congr hderiv

/-- **Iterated derivatives along an autonomous ODE solution on an open set**:
if `s` is open, `x'(t) = v(x(t))` for all `t ∈ s`, and `v` is `C^m` with `n - 1 ≤ m`, then
`iteratedDeriv n x t = autonomousJet v n (x t)` for every `t ∈ s`. -/
theorem iteratedDeriv_eq_autonomousJet_on {v : E → E} {x : ℝ → E} {s : Set ℝ} {m : ℕ∞ω} {n : ℕ}
    (hs : IsOpen s) (hx : ∀ t ∈ s, HasDerivAt x (v (x t)) t)
    (hv : ContDiff ℝ m v) (hm : ((n - 1 : ℕ) : ℕ∞ω) ≤ m) {t : ℝ} (ht : t ∈ s) :
    iteratedDeriv n x t = autonomousJet v n (x t) := by
  induction n generalizing t with
  | zero => simp
  | succ n ih =>
    have hmn : ((n - 1 : ℕ) : ℕ∞ω) ≤ m :=
      le_trans (Nat.cast_le.mpr (Nat.sub_le n 1)) (by simpa using hm)
    have heq : iteratedDeriv n x =ᶠ[𝓝 t] fun u ↦ autonomousJet v n (x u) := by
      filter_upwards [hs.mem_nhds ht] with u hu
      exact ih hmn hu
    rw [iteratedDeriv_succ, heq.deriv_eq]
    have hdiff : DifferentiableAt ℝ (autonomousJet v n) (x t) := by
      cases n with
      | zero => exact differentiableAt_id
      | succ k =>
        have hvn : ContDiff ℝ ((k + 1 : ℕ) : ℕ∞ω) v := hv.of_le (by simpa using hm)
        exact (differentiable_autonomousJet hvn) (x t)
    exact (hasDerivAt_autonomousJet_comp (hx t ht) hdiff).deriv

/-- **Global iterated derivatives along an autonomous ODE solution**:
if `x'(t) = v(x(t))` for all `t ∈ ℝ` and `v` is `C^m` with `n - 1 ≤ m` (in particular for
`m = ⊤`, `m = ∞`, or `m = n - 1`), then `iteratedDeriv n x t = autonomousJet v n (x t)`. -/
theorem iteratedDeriv_eq_autonomousJet {v : E → E} {x : ℝ → E} {m : ℕ∞ω} {n : ℕ}
    (hx : ∀ t, HasDerivAt x (v (x t)) t)
    (hv : ContDiff ℝ m v) (hm : ((n - 1 : ℕ) : ℕ∞ω) ≤ m) (t : ℝ) :
    iteratedDeriv n x t = autonomousJet v n (x t) :=
  iteratedDeriv_eq_autonomousJet_on isOpen_univ (fun u _ ↦ hx u) hv hm (mem_univ t)

end ChainRule

/-! ### 4. Componentwise Tensor-Contraction Expansions on `Fin d → ℝ` (`n = 1, 2, 3, 4`) -/

section TensorExpansions

open scoped ContDiff

variable {d : ℕ}

private theorem fderiv_pi_apply {g : (Fin d → ℝ) → (Fin d → ℝ)} {x : Fin d → ℝ}
    (hg : DifferentiableAt ℝ g x) (w : Fin d → ℝ) (i : Fin d) :
    fderiv ℝ g x w i = ∑ j : Fin d, coordDeriv ℝ j (fun y ↦ g y i) x * w j := by
  let p : (Fin d → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) i
  have hcomp : fderiv ℝ (fun y ↦ g y i) x = p.comp (fderiv ℝ g x) :=
    (p.hasFDerivAt.comp x hg.hasFDerivAt).fderiv
  have hval : fderiv ℝ g x w i = fderiv ℝ (fun y ↦ g y i) x w := by
    rw [hcomp, ContinuousLinearMap.comp_apply]
    rfl
  rw [hval, fderiv_apply_eq_sum_coordDeriv_real]

private theorem contDiff_pi_coord {v : (Fin d → ℝ) → (Fin d → ℝ)} {m : ℕ∞ω}
    (hv : ContDiff ℝ m v) (i : Fin d) :
    ContDiff ℝ m (fun y ↦ v y i) :=
  (ContinuousLinearMap.proj (R := ℝ) i : (Fin d → ℝ) →L[ℝ] ℝ).contDiff.comp hv

private theorem coordDeriv_mul3 {a b c : (Fin d → ℝ) → ℝ} {x : Fin d → ℝ}
    (ha : DifferentiableAt ℝ a x) (hb : DifferentiableAt ℝ b x) (hc : DifferentiableAt ℝ c x)
    (l : Fin d) :
    coordDeriv ℝ l (fun y ↦ a y * b y * c y) x =
      coordDeriv ℝ l a x * b x * c x + a x * coordDeriv ℝ l b x * c x +
        a x * b x * coordDeriv ℝ l c x := by
  rw [coordDeriv_mul (ha.fun_mul hb) hc, coordDeriv_mul ha hb]
  ring

private theorem coordDeriv_double_sum_mul3 {a b c : Fin d → Fin d → (Fin d → ℝ) → ℝ}
    {x : Fin d → ℝ}
    (ha : ∀ j k, DifferentiableAt ℝ (a j k) x)
    (hb : ∀ j k, DifferentiableAt ℝ (b j k) x)
    (hc : ∀ j k, DifferentiableAt ℝ (c j k) x) (l : Fin d) (w : ℝ) :
    coordDeriv ℝ l (fun y ↦ ∑ j : Fin d, ∑ k : Fin d, a j k y * b j k y * c j k y) x * w =
      (∑ j : Fin d, ∑ k : Fin d, coordDeriv ℝ l (a j k) x * b j k x * c j k x * w) +
      (∑ j : Fin d, ∑ k : Fin d, a j k x * coordDeriv ℝ l (b j k) x * c j k x * w) +
      (∑ j : Fin d, ∑ k : Fin d, a j k x * b j k x * coordDeriv ℝ l (c j k) x * w) := by
  have hterm : ∀ j k, DifferentiableAt ℝ (fun y ↦ a j k y * b j k y * c j k y) x :=
    fun j k ↦ ((ha j k).fun_mul (hb j k)).fun_mul (hc j k)
  rw [coordDeriv_sum_at Finset.univ (fun j _ ↦ DifferentiableAt.fun_sum fun k _ ↦ hterm j k),
    Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [coordDeriv_sum_at Finset.univ (fun k _ ↦ hterm j k), Finset.sum_mul,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [coordDeriv_mul3 (ha j k) (hb j k) (hc j k)]
  ring

/-- Componentwise first-order autonomous jet: `J₁(v)(x)_i = v(x)_i`. -/
theorem autonomousJet_one_apply (v : (Fin d → ℝ) → (Fin d → ℝ)) (x : Fin d → ℝ) (i : Fin d) :
    autonomousJet v 1 x i = v x i := by
  rw [autonomousJet_one]

/-- Componentwise second-order autonomous jet:
`J₂(v)(x)_i = ∑ j, (∂_j v^i)(x) * v^j(x)`. -/
theorem autonomousJet_two_apply {v : (Fin d → ℝ) → (Fin d → ℝ)} {x : Fin d → ℝ}
    (hv : DifferentiableAt ℝ v x) (i : Fin d) :
    autonomousJet v 2 x i = ∑ j : Fin d, coordDeriv ℝ j (fun y ↦ v y i) x * v x j := by
  rw [autonomousJet_two, fderiv_pi_apply hv]

/-- Componentwise third-order autonomous jet for a `C^2` vector field:
`J₃(v)(x)_i = ∑ j, ∑ k, (∂_j ∂_k v^i)(x) v^k(x) v^j(x) +
  ∑ j, ∑ k, (∂_j v^i)(x) (∂_k v^j)(x) v^k(x)`. -/
theorem autonomousJet_three_apply {v : (Fin d → ℝ) → (Fin d → ℝ)}
    (hv : ContDiff ℝ 2 v) (x : Fin d → ℝ) (i : Fin d) :
    autonomousJet v 3 x i =
      (∑ j : Fin d, ∑ k : Fin d,
        coordDeriv ℝ j (coordDeriv ℝ k (fun y ↦ v y i)) x * v x k * v x j) +
      (∑ j : Fin d, ∑ k : Fin d,
        coordDeriv ℝ j (fun y ↦ v y i) x * coordDeriv ℝ k (fun y ↦ v y j) x * v x k) := by
  have hv1 : Differentiable ℝ v := hv.differentiable (by decide)
  have hj2_diff : DifferentiableAt ℝ (autonomousJet v 2) x :=
    (differentiable_autonomousJet hv) x
  have hj2_fun : (fun y ↦ autonomousJet v 2 y i) =
      fun y ↦ ∑ k : Fin d, coordDeriv ℝ k (fun z ↦ v z i) y * v y k :=
    funext fun y ↦ autonomousJet_two_apply (hv1 y) i
  have hdv : ∀ a k, DifferentiableAt ℝ (coordDeriv ℝ k (fun z ↦ v z a)) x := fun a k ↦
    ((contDiff_coordDeriv (contDiff_pi_coord hv a)
      (by norm_num : (1 : ℕ∞ω) + 1 ≤ 2) k).differentiable one_ne_zero) x
  have hvi : ∀ a, DifferentiableAt ℝ (fun z ↦ v z a) x := fun a ↦
    ((contDiff_pi_coord hv a).differentiable (by decide)) x
  rw [autonomousJet_succ, fderiv_pi_apply hj2_diff, hj2_fun]
  have hterm : ∀ j : Fin d,
      coordDeriv ℝ j (fun y ↦ ∑ k : Fin d, coordDeriv ℝ k (fun z ↦ v z i) y * v y k) x * v x j =
        (∑ k : Fin d, coordDeriv ℝ j (coordDeriv ℝ k (fun y ↦ v y i)) x * v x k * v x j) +
        (∑ k : Fin d,
          coordDeriv ℝ k (fun y ↦ v y i) x * coordDeriv ℝ j (fun y ↦ v y k) x * v x j) := by
    intro j
    rw [coordDeriv_sum_at Finset.univ (fun k _ ↦ (hdv i k).fun_mul (hvi k)), Finset.sum_mul,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [coordDeriv_mul (hdv i k) (hvi k)]
    ring
  simp_rw [hterm, Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_comm

private lemma sum_triple_rot {d : ℕ} (F : Fin d → Fin d → Fin d → ℝ) :
    (∑ l : Fin d, ∑ j : Fin d, ∑ k : Fin d, F j k l) =
      ∑ j : Fin d, ∑ k : Fin d, ∑ l : Fin d, F j k l := by
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm

/-- Componentwise fourth-order autonomous jet for a `C^3` vector field, with the exact
combinatorial factor `3` obtained via Schwarz symmetry `∂_j ∂_k v^i = ∂_k ∂_j v^i`:
`J₄(v)(x)_i = ∑ j k l, (∂_l ∂_k ∂_j v^i) v^l v^k v^j + 3 ∑ j k l, (∂_k ∂_j v^i) (∂_l v^k) v^l v^j
  + ∑ j k l, (∂_j v^i) (∂_l ∂_k v^j) v^l v^k + ∑ j k l, (∂_j v^i) (∂_k v^j) (∂_l v^k) v^l`. -/
theorem autonomousJet_four_apply {v : (Fin d → ℝ) → (Fin d → ℝ)}
    (hv : ContDiff ℝ 3 v) (x : Fin d → ℝ) (i : Fin d) :
    autonomousJet v 4 x i =
      (∑ j : Fin d, ∑ k : Fin d, ∑ l : Fin d,
        coordDeriv ℝ l (coordDeriv ℝ k (coordDeriv ℝ j (fun y ↦ v y i))) x *
          v x l * v x k * v x j) +
      3 * (∑ j : Fin d, ∑ k : Fin d, ∑ l : Fin d,
        coordDeriv ℝ k (coordDeriv ℝ j (fun y ↦ v y i)) x *
          coordDeriv ℝ l (fun y ↦ v y k) x * v x l * v x j) +
      (∑ j : Fin d, ∑ k : Fin d, ∑ l : Fin d,
        coordDeriv ℝ j (fun y ↦ v y i) x *
          coordDeriv ℝ l (coordDeriv ℝ k (fun y ↦ v y j)) x * v x l * v x k) +
      (∑ j : Fin d, ∑ k : Fin d, ∑ l : Fin d,
        coordDeriv ℝ j (fun y ↦ v y i) x * coordDeriv ℝ k (fun y ↦ v y j) x *
          coordDeriv ℝ l (fun y ↦ v y k) x * v x l) := by
  have hv2 : ContDiff ℝ 2 v := hv.of_le (by norm_num)
  have hj3_diff : DifferentiableAt ℝ (autonomousJet v 3) x := (differentiable_autonomousJet hv) x
  have hc0 : ∀ a, ContDiff ℝ 3 (fun y ↦ v y a) := fun a ↦ contDiff_pi_coord hv a
  have hc1 : ∀ a j, ContDiff ℝ 2 (coordDeriv ℝ j (fun y ↦ v y a)) := fun a j ↦
    contDiff_coordDeriv (hc0 a) (by norm_num : (2 : ℕ∞ω) + 1 ≤ 3) j
  have hc2 : ∀ a j k, ContDiff ℝ 1 (coordDeriv ℝ k (coordDeriv ℝ j (fun y ↦ v y a))) :=
    fun a j k ↦ contDiff_coordDeriv (hc1 a j) (by norm_num : (1 : ℕ∞ω) + 1 ≤ 2) k
  have hd0 : ∀ a, DifferentiableAt ℝ (fun y ↦ v y a) x := fun a ↦
    ((hc0 a).differentiable (by decide)) x
  have hd1 : ∀ a j, DifferentiableAt ℝ (coordDeriv ℝ j (fun y ↦ v y a)) x := fun a j ↦
    ((hc1 a j).differentiable (by decide)) x
  have hd2 : ∀ a j k, DifferentiableAt ℝ (coordDeriv ℝ k (coordDeriv ℝ j (fun y ↦ v y a))) x :=
    fun a j k ↦ ((hc2 a j k).differentiable one_ne_zero) x
  have hsymm : ∀ a j k,
      coordDeriv ℝ j (coordDeriv ℝ k (fun y ↦ v y a)) x =
        coordDeriv ℝ k (coordDeriv ℝ j (fun y ↦ v y a)) x := fun a j k ↦
    coordDeriv_comm ((hc0 a).of_le (by norm_num)).contDiffAt j k
  have hj3_fun : (fun y ↦ autonomousJet v 3 y i) =
      fun y ↦
        (∑ j : Fin d, ∑ k : Fin d,
          coordDeriv ℝ k (coordDeriv ℝ j (fun z ↦ v z i)) y * v y k * v y j) +
        (∑ j : Fin d, ∑ k : Fin d,
          coordDeriv ℝ j (fun z ↦ v z i) y * coordDeriv ℝ k (fun z ↦ v z j) y * v y k) := by
    ext y
    rw [autonomousJet_three_apply hv2 y i]
    congr 1
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
  rw [autonomousJet_succ, fderiv_pi_apply hj3_diff, hj3_fun]
  have hS1_diff : DifferentiableAt ℝ (fun y ↦ ∑ j : Fin d, ∑ k : Fin d,
      coordDeriv ℝ k (coordDeriv ℝ j (fun z ↦ v z i)) y * v y k * v y j) x :=
    DifferentiableAt.fun_sum fun j _ ↦ DifferentiableAt.fun_sum fun k _ ↦
      ((hd2 i j k).fun_mul (hd0 k)).fun_mul (hd0 j)
  have hS2_diff : DifferentiableAt ℝ (fun y ↦ ∑ j : Fin d, ∑ k : Fin d,
      coordDeriv ℝ j (fun z ↦ v z i) y * coordDeriv ℝ k (fun z ↦ v z j) y * v y k) x :=
    DifferentiableAt.fun_sum fun j _ ↦ DifferentiableAt.fun_sum fun k _ ↦
      ((hd1 i j).fun_mul (hd1 j k)).fun_mul (hd0 k)
  simp_rw [coordDeriv_add hS1_diff hS2_diff, add_mul,
    coordDeriv_double_sum_mul3 (fun j k ↦ hd2 i j k) (fun _ k ↦ hd0 k) (fun j _ ↦ hd0 j),
    coordDeriv_double_sum_mul3 (fun j _ ↦ hd1 i j) (fun j k ↦ hd1 j k) (fun _ k ↦ hd0 k),
    Finset.sum_add_distrib]
  set T₁ := ∑ j : Fin d, ∑ k : Fin d, ∑ l : Fin d,
      coordDeriv ℝ l (coordDeriv ℝ k (coordDeriv ℝ j (fun y ↦ v y i))) x * v x l * v x k * v x j
  set T₂ := ∑ j : Fin d, ∑ k : Fin d, ∑ l : Fin d,
      coordDeriv ℝ k (coordDeriv ℝ j (fun y ↦ v y i)) x *
        coordDeriv ℝ l (fun y ↦ v y k) x * v x l * v x j
  set T₃ := ∑ j : Fin d, ∑ k : Fin d, ∑ l : Fin d,
      coordDeriv ℝ j (fun y ↦ v y i) x *
        coordDeriv ℝ l (coordDeriv ℝ k (fun y ↦ v y j)) x * v x l * v x k
  set T₄ := ∑ j : Fin d, ∑ k : Fin d, ∑ l : Fin d,
      coordDeriv ℝ j (fun y ↦ v y i) x * coordDeriv ℝ k (fun y ↦ v y j) x *
        coordDeriv ℝ l (fun y ↦ v y k) x * v x l
  have hrot : ∀ {F G : Fin d → Fin d → Fin d → ℝ}, (∀ j k l, F j k l = G j k l) →
      (∑ l : Fin d, ∑ j : Fin d, ∑ k : Fin d, F j k l) =
        ∑ j : Fin d, ∑ k : Fin d, ∑ l : Fin d, G j k l := fun h ↦ by
    rw [sum_triple_rot]
    exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦
      Finset.sum_congr rfl fun l _ ↦ h j k l
  have h1 : (∑ l : Fin d, ∑ j : Fin d, ∑ k : Fin d,
      coordDeriv ℝ l (coordDeriv ℝ k (coordDeriv ℝ j (fun y ↦ v y i))) x *
        v x k * v x j * v x l) = T₁ := hrot fun _ _ _ ↦ by ring
  have h2a : (∑ l : Fin d, ∑ j : Fin d, ∑ k : Fin d,
      coordDeriv ℝ k (coordDeriv ℝ j (fun y ↦ v y i)) x *
        coordDeriv ℝ l (fun y ↦ v y k) x * v x j * v x l) = T₂ := hrot fun _ _ _ ↦ by ring
  have h2b : (∑ l : Fin d, ∑ j : Fin d, ∑ k : Fin d,
      coordDeriv ℝ k (coordDeriv ℝ j (fun y ↦ v y i)) x *
        v x k * coordDeriv ℝ l (fun y ↦ v y j) x * v x l) = T₂ := by
    rw [sum_triple_rot, Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦
      Finset.sum_congr rfl fun l _ ↦ by rw [hsymm i j k]; ring
  have h2c : (∑ l : Fin d, ∑ j : Fin d, ∑ k : Fin d,
      coordDeriv ℝ l (coordDeriv ℝ j (fun y ↦ v y i)) x *
        coordDeriv ℝ k (fun y ↦ v y j) x * v x k * v x l) = T₂ :=
    Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦
      Finset.sum_congr rfl fun l _ ↦ by rw [hsymm i k j]
  have h3 : (∑ l : Fin d, ∑ j : Fin d, ∑ k : Fin d,
      coordDeriv ℝ j (fun y ↦ v y i) x *
        coordDeriv ℝ l (coordDeriv ℝ k (fun y ↦ v y j)) x * v x k * v x l) = T₃ :=
    hrot fun _ _ _ ↦ by ring
  have h4 : (∑ l : Fin d, ∑ j : Fin d, ∑ k : Fin d,
      coordDeriv ℝ j (fun y ↦ v y i) x * coordDeriv ℝ k (fun y ↦ v y j) x *
        coordDeriv ℝ l (fun y ↦ v y k) x * v x l) = T₄ := sum_triple_rot _
  rw [h1, h2a, h2b, h2c, h3, h4]
  ring

end TensorExpansions

/-! ### 5. Integral Remainder and Sharp Taylor Trajectory Error Bounds -/

section TaylorError

open scoped ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- **Integral Taylor remainder for an autonomous ODE solution**: if `x'(t) = v(x(t))` on an open
neighborhood `s` of `uIcc t₀ (t₀ + dt)` and `v` is `C^k`, then
`x(t₀ + dt) - autonomousTaylorStep v k (x t₀) dt` equals the integral of
`((t₀ + dt - t)^k / k!) • J_{k+1}(v)(x(t))` from `t₀` to `t₀ + dt`. -/
theorem sub_autonomousTaylorStep_eq_integral {v : E → E} {x : ℝ → E} {s : Set ℝ}
    {k : ℕ} {t₀ dt : ℝ} (hs : IsOpen s) (hsub : uIcc t₀ (t₀ + dt) ⊆ s)
    (hx : ∀ t ∈ s, HasDerivAt x (v (x t)) t) (hv : ContDiff ℝ (k : ℕ∞ω) v) :
    x (t₀ + dt) - autonomousTaylorStep v k (x t₀) dt =
      ∫ t in t₀..(t₀ + dt),
        (((t₀ + dt) - t) ^ k / (k.factorial : ℝ)) • autonomousJet v (k + 1) (x t) := by
  rcases eq_or_ne dt 0 with rfl | hdt
  · simp
  have hne : t₀ ≠ t₀ + dt := fun h ↦ hdt (by linarith)
  have hu : UniqueDiffOn ℝ (uIcc t₀ (t₀ + dt)) := uniqueDiffOn_uIcc hne
  have hxs : ContDiffOn ℝ ((k + 1 : ℕ) : ℕ∞ω) x s :=
    contDiffOn_of_hasDerivAt_autonomous hs hx hv
  have hxI : ContDiffOn ℝ ((k + 1 : ℕ) : ℕ∞ω) x (uIcc t₀ (t₀ + dt)) := hxs.mono hsub
  have hrem := taylor_integral_remainder (f := x) (x := t₀ + dt) (x₀ := t₀) (n := k) hxI
  have hiter : ∀ m ≤ k + 1, ∀ t ∈ uIcc t₀ (t₀ + dt),
      iteratedDerivWithin m x (uIcc t₀ (t₀ + dt)) t = autonomousJet v m (x t) := by
    intro m hm t ht
    have hcat : ContDiffAt ℝ (m : ℕ∞ω) x t :=
      (hxs.contDiffAt (hs.mem_nhds (hsub ht))).of_le (by exact_mod_cast hm)
    rw [iteratedDerivWithin_eq_iteratedDeriv hu hcat ht]
    exact iteratedDeriv_eq_autonomousJet_on hs hx hv (by exact_mod_cast Nat.sub_le_of_le_add hm)
      (hsub ht)
  have htaylor : taylorWithinEval x k (uIcc t₀ (t₀ + dt)) t₀ (t₀ + dt) =
      autonomousTaylorStep v k (x t₀) dt := by
    rw [taylor_within_apply, autonomousTaylorStep_def]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    have hnk : n ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
    rw [hiter n (by omega) t₀ left_mem_uIcc]
    congr 1
    ring
  rw [← htaylor, hrem]
  refine intervalIntegral.integral_congr fun t ht ↦ ?_
  rw [hiter (k + 1) le_rfl t ht]

private lemma integral_pow_zero (k : ℕ) (c : ℝ) :
    ∫ u in (0 : ℝ)..c, u ^ k = c ^ (k + 1) / (k + 1 : ℝ) := by
  have hderiv : ∀ u ∈ uIcc (0 : ℝ) c,
      HasDerivAt (fun s : ℝ ↦ s ^ (k + 1) / (k + 1 : ℝ)) (u ^ k) u := fun u _ ↦ by
    have hne : (k + 1 : ℝ) ≠ 0 := by positivity
    convert (hasDerivAt_pow (k + 1) u).div_const (k + 1 : ℝ) using 1
    simp only [Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel]
    field_simp [hne]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((continuous_pow k).intervalIntegrable 0 c)]
  simp

private lemma integral_const_sub_pow (k : ℕ) (a b : ℝ) :
    ∫ t in a..b, (b - t) ^ k = (b - a) ^ (k + 1) / (k + 1 : ℝ) := by
  rw [intervalIntegral.integral_comp_sub_left (fun u : ℝ ↦ u ^ k) b, sub_self, integral_pow_zero]

private lemma integral_sub_const_pow (k : ℕ) (a b : ℝ) :
    ∫ t in a..b, (t - a) ^ k = (b - a) ^ (k + 1) / (k + 1 : ℝ) := by
  rw [intervalIntegral.integral_comp_sub_right (fun u : ℝ ↦ u ^ k) a, sub_self, integral_pow_zero]

/-- **Sharp `O(|dt|^{k+1})` Taylor trajectory error bound on an open neighborhood**:
if `x'(t) = v(x(t))` on an open set `s ⊇ uIcc t₀ (t₀ + dt)`, `v` is `C^k`, and
`‖J_{k+1}(v)(x(t))‖ ≤ M` for all `t ∈ uIcc t₀ (t₀ + dt)`, then
`‖x(t₀ + dt) - autonomousTaylorStep v k (x t₀) dt‖ ≤ M * |dt|^(k+1) / (k+1)!`. -/
theorem norm_sub_autonomousTaylorStep_le_on {v : E → E} {x : ℝ → E} {s : Set ℝ}
    {k : ℕ} {t₀ dt M : ℝ} (hs : IsOpen s) (hsub : uIcc t₀ (t₀ + dt) ⊆ s)
    (hx : ∀ t ∈ s, HasDerivAt x (v (x t)) t) (hv : ContDiff ℝ (k : ℕ∞ω) v)
    (hM : ∀ t ∈ uIcc t₀ (t₀ + dt), ‖autonomousJet v (k + 1) (x t)‖ ≤ M) :
    ‖x (t₀ + dt) - autonomousTaylorStep v k (x t₀) dt‖ ≤
      M * |dt| ^ (k + 1) / ((k + 1).factorial : ℝ) := by
  rw [sub_autonomousTaylorStep_eq_integral hs hsub hx hv]
  have hfac_pos : (0 : ℝ) < (k.factorial : ℝ) := by positivity
  have hk1_ne : (k + 1 : ℝ) ≠ 0 := by positivity
  rcases le_or_gt 0 dt with hdt | hdt
  · have hab : t₀ ≤ t₀ + dt := by linarith
    have hbound : ∀ t ∈ Ioc t₀ (t₀ + dt),
        ‖(((t₀ + dt) - t) ^ k / (k.factorial : ℝ)) • autonomousJet v (k + 1) (x t)‖ ≤
          (M / (k.factorial : ℝ)) * ((t₀ + dt) - t) ^ k := fun t ht ↦ by
      have hnn : 0 ≤ (t₀ + dt) - t := sub_nonneg.mpr ht.2
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg (pow_nonneg hnn k) hfac_pos.le)]
      calc (((t₀ + dt) - t) ^ k / (k.factorial : ℝ)) * ‖autonomousJet v (k + 1) (x t)‖
          ≤ (((t₀ + dt) - t) ^ k / (k.factorial : ℝ)) * M := mul_le_mul_of_nonneg_left
            (hM t (by rw [uIcc_of_le hab]; exact ⟨ht.1.le, ht.2⟩))
            (div_nonneg (pow_nonneg hnn k) hfac_pos.le)
        _ = (M / (k.factorial : ℝ)) * ((t₀ + dt) - t) ^ k := by ring
    refine (intervalIntegral.norm_integral_le_of_norm_le hab (Eventually.of_forall hbound)
      ((continuous_const.mul ((continuous_const.sub continuous_id).pow k)).intervalIntegrable
        _ _)).trans_eq ?_
    rw [intervalIntegral.integral_const_mul, integral_const_sub_pow, add_sub_cancel_left,
      abs_of_nonneg hdt, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    field_simp [hfac_pos.ne', hk1_ne]
  · have hba : t₀ + dt ≤ t₀ := by linarith
    rw [intervalIntegral.integral_symm, norm_neg]
    have hbound : ∀ t ∈ Ioc (t₀ + dt) t₀,
        ‖(((t₀ + dt) - t) ^ k / (k.factorial : ℝ)) • autonomousJet v (k + 1) (x t)‖ ≤
          (M / (k.factorial : ℝ)) * (t - (t₀ + dt)) ^ k := fun t ht ↦ by
      have hnn : 0 ≤ t - (t₀ + dt) := sub_nonneg.mpr ht.1.le
      rw [norm_smul, Real.norm_eq_abs, abs_div, abs_pow, abs_of_pos hfac_pos,
        abs_sub_comm, abs_of_nonneg hnn]
      calc ((t - (t₀ + dt)) ^ k / (k.factorial : ℝ)) * ‖autonomousJet v (k + 1) (x t)‖
          ≤ ((t - (t₀ + dt)) ^ k / (k.factorial : ℝ)) * M := mul_le_mul_of_nonneg_left
            (hM t (by rw [uIcc_of_ge hba]; exact ⟨ht.1.le, ht.2⟩))
            (div_nonneg (pow_nonneg hnn k) hfac_pos.le)
        _ = (M / (k.factorial : ℝ)) * (t - (t₀ + dt)) ^ k := by ring
    refine (intervalIntegral.norm_integral_le_of_norm_le hba (Eventually.of_forall hbound)
      ((continuous_const.mul ((continuous_id.sub continuous_const).pow k)).intervalIntegrable
        _ _)).trans_eq ?_
    rw [intervalIntegral.integral_const_mul, integral_sub_const_pow, sub_add_cancel_left,
      abs_of_neg hdt, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    field_simp [hfac_pos.ne', hk1_ne]

/-- **Global sharp `O(|dt|^{k+1})` Taylor trajectory error bound** for an autonomous ODE solution
`x'(t) = v(x(t))` on `ℝ`. -/
theorem norm_sub_autonomousTaylorStep_le {v : E → E} {x : ℝ → E} {k : ℕ} {t₀ dt M : ℝ}
    (hx : ∀ t, HasDerivAt x (v (x t)) t) (hv : ContDiff ℝ (k : ℕ∞ω) v)
    (hM : ∀ t ∈ uIcc t₀ (t₀ + dt), ‖autonomousJet v (k + 1) (x t)‖ ≤ M) :
    ‖x (t₀ + dt) - autonomousTaylorStep v k (x t₀) dt‖ ≤
      M * |dt| ^ (k + 1) / ((k + 1).factorial : ℝ) :=
  norm_sub_autonomousTaylorStep_le_on isOpen_univ (subset_univ _) (fun t _ ↦ hx t) hv hM

/-- **Fourth-order Taylor trajectory error bound on an open neighborhood**:
`‖x(t₀ + dt) - autonomousTaylorStep v 4 (x t₀) dt‖ ≤ M * |dt|^5 / 120`. -/
theorem norm_sub_autonomousTaylorStep4_le_on {v : E → E} {x : ℝ → E} {s : Set ℝ}
    {t₀ dt M : ℝ} (hs : IsOpen s) (hsub : uIcc t₀ (t₀ + dt) ⊆ s)
    (hx : ∀ t ∈ s, HasDerivAt x (v (x t)) t) (hv : ContDiff ℝ 4 v)
    (hM : ∀ t ∈ uIcc t₀ (t₀ + dt), ‖autonomousJet v 5 (x t)‖ ≤ M) :
    ‖x (t₀ + dt) - autonomousTaylorStep v 4 (x t₀) dt‖ ≤ M * |dt| ^ 5 / 120 := by
  have h := norm_sub_autonomousTaylorStep_le_on (k := 4) hs hsub hx hv hM
  simpa [Nat.factorial] using h

/-- **Global fourth-order Taylor trajectory error bound**:
`‖x(t₀ + dt) - autonomousTaylorStep v 4 (x t₀) dt‖ ≤ M * |dt|^5 / 120`. -/
theorem norm_sub_autonomousTaylorStep4_le {v : E → E} {x : ℝ → E} {t₀ dt M : ℝ}
    (hx : ∀ t, HasDerivAt x (v (x t)) t) (hv : ContDiff ℝ 4 v)
    (hM : ∀ t ∈ uIcc t₀ (t₀ + dt), ‖autonomousJet v 5 (x t)‖ ≤ M) :
    ‖x (t₀ + dt) - autonomousTaylorStep v 4 (x t₀) dt‖ ≤ M * |dt| ^ 5 / 120 :=
  norm_sub_autonomousTaylorStep4_le_on isOpen_univ (subset_univ _) (fun t _ ↦ hx t) hv hM

end TaylorError

/-! ### 6. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- 3D rigid-body rotation vector field around the `z`-axis with angular velocity `ω`:
`v(x) = (-ω x₁, ω x₀, 0)`. -/
def rigidRotation3D (ω : ℝ) (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![-ω * x 1, ω * x 0, 0]

/-- Explicit defining formula for `ODE.rigidRotation3D`. -/
theorem rigidRotation3D_def (ω : ℝ) (x : Fin 3 → ℝ) :
    rigidRotation3D ω x = ![-ω * x 1, ω * x 0, 0] := rfl

private def rigidRotation3DMatrix (ω : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ match i, j with | 0, 1 => -ω | 1, 0 => ω | _, _ => 0

private lemma rigidRotation3D_eq_mulVec (ω : ℝ) :
    rigidRotation3D ω = (rigidRotation3DMatrix ω).mulVec := by
  ext x i; fin_cases i <;>
    simp [rigidRotation3D, rigidRotation3DMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

/-- Explicit computation of the autonomous jets of order `1, 2, 3, 4` for 3D rigid rotation
`v(x) = (-ω x₁, ω x₀, 0)`. -/
theorem autonomousJet_rigidRotation3D (ω : ℝ) (x : Fin 3 → ℝ) :
    autonomousJet (rigidRotation3D ω) 1 x = ![-ω * x 1, ω * x 0, 0] ∧
    autonomousJet (rigidRotation3D ω) 2 x = ![-(ω ^ 2) * x 0, -(ω ^ 2) * x 1, 0] ∧
    autonomousJet (rigidRotation3D ω) 3 x = ![ω ^ 3 * x 1, -(ω ^ 3) * x 0, 0] ∧
    autonomousJet (rigidRotation3D ω) 4 x = ![ω ^ 4 * x 0, ω ^ 4 * x 1, 0] := by
  rw [rigidRotation3D_eq_mulVec]
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext i; fin_cases i <;>
      simp [rigidRotation3DMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  · ext i; fin_cases i <;> simp [autonomousJet_mulVec, pow_two, Matrix.mul_apply,
      rigidRotation3DMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  · ext i; fin_cases i <;> simp [autonomousJet_mulVec, pow_succ, Matrix.mul_apply,
      rigidRotation3DMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  · ext i; fin_cases i <;> simp [autonomousJet_mulVec, pow_succ, Matrix.mul_apply,
      rigidRotation3DMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

/-- Non-vacuity witness for 3D rigid rotation: when `ω ≠ 0` and `x 0 ≠ 0`, all four jets
`J₁, J₂, J₃, J₄` are nonzero. -/
theorem autonomousJet_rigidRotation3D_ne_zero {ω : ℝ} {x : Fin 3 → ℝ}
    (hω : ω ≠ 0) (hx0 : x 0 ≠ 0) :
    autonomousJet (rigidRotation3D ω) 1 x ≠ 0 ∧
    autonomousJet (rigidRotation3D ω) 2 x ≠ 0 ∧
    autonomousJet (rigidRotation3D ω) 3 x ≠ 0 ∧
    autonomousJet (rigidRotation3D ω) 4 x ≠ 0 := by
  obtain ⟨h1, h2, h3, h4⟩ := autonomousJet_rigidRotation3D ω x
  exact ⟨fun h ↦ by have := congrFun h 1; rw [h1] at this; simp [hω, hx0] at this,
    fun h ↦ by have := congrFun h 0; rw [h2] at this; simp [hω, hx0] at this,
    fun h ↦ by have := congrFun h 1; rw [h3] at this; simp [hω, hx0] at this,
    fun h ↦ by have := congrFun h 0; rw [h4] at this; simp [hω, hx0] at this⟩

private lemma coordDeriv_pow_fin1 (c : ℝ) (m : ℕ) (x : Fin 1 → ℝ) :
    coordDeriv ℝ 0 (fun y : Fin 1 → ℝ ↦ c * y 0 ^ m) x = c * (m : ℝ) * x 0 ^ (m - 1) := by
  let p : (Fin 1 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) 0
  have hp : HasFDerivAt (fun y : Fin 1 → ℝ ↦ y 0) p x := p.hasFDerivAt
  have hf := (hp.pow m).const_mul c
  rw [coordDeriv_apply, hf.fderiv]; simp [p, nsmul_eq_mul, mul_assoc]

private lemma autonomousJet_sq1D_step (c : ℝ) (m : ℕ) :
    (fun x : Fin 1 → ℝ ↦ fderiv ℝ (fun y : Fin 1 → ℝ ↦ ![c * y 0 ^ m]) x ![x 0 ^ 2]) =
      fun x : Fin 1 → ℝ ↦ ![c * (m : ℝ) * x 0 ^ (m + 1)] := by
  ext x i; fin_cases i
  have hdiff : DifferentiableAt ℝ (fun y : Fin 1 → ℝ ↦ ![c * y 0 ^ m]) x := by
    rw [differentiableAt_pi]; intro a; fin_cases a
    have hp : DifferentiableAt ℝ (fun y : Fin 1 → ℝ ↦ y 0) x :=
      (ContinuousLinearMap.proj (R := ℝ) 0 : (Fin 1 → ℝ) →L[ℝ] ℝ).differentiableAt
    exact (differentiableAt_const c).fun_mul (hp.fun_pow m)
  rw [fderiv_pi_apply hdiff]
  change (∑ j : Fin 1, coordDeriv ℝ j (fun y : Fin 1 → ℝ ↦ c * y 0 ^ m) x * (![x 0 ^ 2] j)) =
    c * (m : ℝ) * x 0 ^ (m + 1)
  rw [Fin.sum_univ_one, coordDeriv_pow_fin1]; simp only [Matrix.cons_val_zero]
  cases m with | zero => simp | succ k => simp [pow_add, pow_two]; ring

/-- Explicit jets of order `1, 2, 3, 4` for the nonlinear 1D field `v(x) = ![x 0 ^ 2]`:
`J₁ = x²`, `J₂ = 2 x³`, `J₃ = 6 x⁴`, `J₄ = 24 x⁵`. -/
theorem autonomousJet_sq1D (x : Fin 1 → ℝ) :
    autonomousJet (fun y : Fin 1 → ℝ ↦ ![y 0 ^ 2]) 1 x = ![x 0 ^ 2] ∧
    autonomousJet (fun y : Fin 1 → ℝ ↦ ![y 0 ^ 2]) 2 x = ![2 * x 0 ^ 3] ∧
    autonomousJet (fun y : Fin 1 → ℝ ↦ ![y 0 ^ 2]) 3 x = ![6 * x 0 ^ 4] ∧
    autonomousJet (fun y : Fin 1 → ℝ ↦ ![y 0 ^ 2]) 4 x = ![24 * x 0 ^ 5] := by
  let v : (Fin 1 → ℝ) → (Fin 1 → ℝ) := fun y ↦ ![y 0 ^ 2]
  have h1 : autonomousJet v 1 = fun y ↦ ![1 * y 0 ^ 2] := by ext y i; fin_cases i; simp [v]
  have h2 : autonomousJet v 2 = fun y ↦ ![2 * y 0 ^ 3] := by
    ext y i; rw [autonomousJet_succ, h1]
    simpa [v] using congrFun (congrFun (autonomousJet_sq1D_step 1 2) y) i
  have h3 : autonomousJet v 3 = fun y ↦ ![6 * y 0 ^ 4] := by
    ext y i; rw [autonomousJet_succ, h2]
    convert congrFun (congrFun (autonomousJet_sq1D_step 2 3) y) i using 2; norm_num
  have h4 : autonomousJet v 4 = fun y ↦ ![24 * y 0 ^ 5] := by
    ext y i; rw [autonomousJet_succ, h3]
    convert congrFun (congrFun (autonomousJet_sq1D_step 6 4) y) i using 2; norm_num
  exact ⟨by simp, congrFun h2 x, congrFun h3 x, congrFun h4 x⟩

/-- **Sharpness witness for the fourth-order tensor-contraction expansion**: for
`v(x) = ![x 0 ^ 2]` on `Fin 1 → ℝ`, the four tensor sums in `ODE.autonomousJet_four_apply`
evaluate to `0`, `4 * x 0 ^ 5` (multiplied by `3` to give `12 * x 0 ^ 5`), `4 * x 0 ^ 5`, and
`8 * x 0 ^ 5`, summing to `24 * x 0 ^ 5` — confirming both non-vacuity (`≠ 0` when `x 0 ≠ 0`) and
that the factor `3` is strictly necessary (`0 + 4 + 4 + 8 ≠ 24` at `x = ![1]`). -/
theorem autonomousJet_sq1D_four_terms_witness (x : Fin 1 → ℝ) :
    let v : (Fin 1 → ℝ) → (Fin 1 → ℝ) := fun y ↦ ![y 0 ^ 2]
    (∑ j : Fin 1, ∑ k : Fin 1, ∑ l : Fin 1,
      coordDeriv ℝ l (coordDeriv ℝ k (coordDeriv ℝ j (fun y ↦ v y 0))) x *
        v x l * v x k * v x j) = 0 ∧
    (∑ j : Fin 1, ∑ k : Fin 1, ∑ l : Fin 1,
      coordDeriv ℝ k (coordDeriv ℝ j (fun y ↦ v y 0)) x *
        coordDeriv ℝ l (fun y ↦ v y k) x * v x l * v x j) = 4 * x 0 ^ 5 ∧
    (∑ j : Fin 1, ∑ k : Fin 1, ∑ l : Fin 1,
      coordDeriv ℝ j (fun y ↦ v y 0) x *
        coordDeriv ℝ l (coordDeriv ℝ k (fun y ↦ v y j)) x * v x l * v x k) = 4 * x 0 ^ 5 ∧
    (∑ j : Fin 1, ∑ k : Fin 1, ∑ l : Fin 1,
      coordDeriv ℝ j (fun y ↦ v y 0) x * coordDeriv ℝ k (fun y ↦ v y j) x *
        coordDeriv ℝ l (fun y ↦ v y k) x * v x l) = 8 * x 0 ^ 5 ∧
    autonomousJet v 4 x 0 = 24 * x 0 ^ 5 := by
  intro v
  have hv0 : (fun y : Fin 1 → ℝ ↦ v y 0) = fun y ↦ 1 * y 0 ^ 2 := by ext y; simp [v]
  have hd1 : coordDeriv ℝ 0 (fun y : Fin 1 → ℝ ↦ v y 0) = fun y ↦ 2 * y 0 ^ 1 := by
    ext y; rw [hv0, coordDeriv_pow_fin1]; ring
  have hd2 : coordDeriv ℝ 0 (coordDeriv ℝ 0 (fun y : Fin 1 → ℝ ↦ v y 0)) = fun y ↦ 2 * y 0 ^ 0 := by
    ext y; rw [hd1, coordDeriv_pow_fin1]; norm_num
  have hd3 : coordDeriv ℝ 0 (coordDeriv ℝ 0 (coordDeriv ℝ 0 (fun y : Fin 1 → ℝ ↦ v y 0))) =
      fun _ ↦ 0 := by ext y; rw [hd2, coordDeriv_pow_fin1]; norm_num
  refine ⟨?_, ?_, ?_, ?_, by simpa [v] using congrFun (autonomousJet_sq1D x).2.2.2 0⟩
  · simp only [Fin.sum_univ_one]; rw [hd3]; simp
  · simp only [Fin.sum_univ_one]; rw [hd2, hd1]
    simp only [v, Matrix.cons_val_zero, pow_zero, pow_one]; ring
  · simp only [Fin.sum_univ_one]; rw [hd2, hd1]
    simp only [v, Matrix.cons_val_zero, pow_zero, pow_one]; ring
  · simp only [Fin.sum_univ_one]; rw [hd1]
    simp only [v, Matrix.cons_val_zero, pow_one]; ring

end Witnesses

end ODE


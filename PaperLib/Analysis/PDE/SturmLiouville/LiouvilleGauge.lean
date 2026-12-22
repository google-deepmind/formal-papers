module

public import PaperLib.Analysis.ODE.Wronskian
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# One-Dimensional Advection--Diffusion Operator, Liouville Gauge, and Wronskian Simplicity

This module develops the one-dimensional advection--diffusion--reaction differential operator, the
Liouville gauge transformation eliminating first-order drift, second-order linear ODE uniqueness
via exponential energy monotonicity, global $C^2$ IVP solvability and open-interval extension to
compact intervals, Wronskian simplicity of solution spaces via `TauCeti.scalarWronskian`, and
concrete positive and sharpness witnesses under standard Lean axioms:

1. **Advection--diffusion--reaction operator**: `SturmLiouville.advDiffOp1D` together with its
   definitional and evaluation API (`advDiffOp1D_def`, `advDiffOp1D_apply`), parameter linearity
   (`advDiffOp1D_param_add`, `advDiffOp1D_param_sub`, `advDiffOp1D_param_smul`), and functional
   linearity (`advDiffOp1D_fun_add`, `advDiffOp1D_fun_sub`, `advDiffOp1D_fun_smul`).
2. **Liouville gauge transformation and spectral reduction**: `SturmLiouville.liouvilleGauge` and
   `SturmLiouville.liouvilleGaugeInv`, mutual inversion (`liouvilleGaugeInv_liouvilleGauge`,
   `liouvilleGauge_liouvilleGaugeInv`), $C^n$ regularity preservation (`contDiff_liouvilleGauge`,
   `contDiffOn_liouvilleGauge`, `contDiff_liouvilleGaugeInv`, `contDiffOn_liouvilleGaugeInv`),
   first- and second-order derivative formulas (`hasDerivAt_liouvilleGauge`,
   `deriv_liouvilleGauge`, `iteratedDeriv_two_liouvilleGauge`, `hasDerivAt_liouvilleGaugeInv`,
   `deriv_liouvilleGaugeInv`, `iteratedDeriv_two_liouvilleGaugeInv`), and the exact spectral
   equivalence `advDiffOp1D_eq_zero_iff_liouvilleGauge` reducing $-d\varphi'' - b\varphi' =
   \lambda\varphi$ to $-(\mathcal{G}_{d,b}\varphi)'' = (\lambda / d - b^2 / (4d^2))
   (\mathcal{G}_{d,b}\varphi)$.
3. **Second-order linear ODE uniqueness, extension, and explicit model solutions**: initial-value
   uniqueness under linear derivative bounds (`eq_zero_of_hasDerivAt_second_order_abs_le`,
   `eq_zero_of_iteratedDeriv_two_abs_le`, `eq_zero_of_iteratedDeriv_two_abs_le_on`), uniqueness for
   `advDiffOp1D` (`eq_zero_of_advDiffOp1D_eq_zero_at`, `eq_zero_of_advDiffOp1D_eq_zero_at_on`),
   sinusoidal solution identification `eq_sin_div_of_iteratedDeriv_two_add_sq_mul_eq_zero`,
   energy-integration uniqueness `eq_zero_of_iteratedDeriv_two_eq_mul_of_nonneg`, global $C^2$ IVP
   solvability `exists_contDiff_advDiffOp1D_eq_zero_ivp`, and open-interval extensions
   `exists_contDiff_eqOn_Icc_of_advDiffOp1D_eq_zero_Ioo` and
   `exists_contDiff_eqOn_Icc_of_zero_diff_ode_Ioo`.
4. **Wronskian simplicity (via `TauCeti.scalarWronskian`)**: Abel's integrating-factor identity
   (`hasDerivAt_exp_mul_scalarWronskian`), vanishing propagation
   (`scalarWronskian_eq_zero_of_advDiffOp1D_eq_zero`), and linear dependence of solutions sharing a
   Wronskian zero (`exists_smul_eq_of_advDiffOp1D_eq_zero`).
5. **Concrete witnesses**: damped-sine Liouville gauge reduction
   (`liouvilleGauge_damped_sine_witness`) and sine initial-derivative sharpness
   (`not_eq_zero_of_advDiffOp1D_nonzero_ic`).

## Main declarations

* `SturmLiouville.advDiffOp1D`, `SturmLiouville.advDiffOp1D_def`,
  `SturmLiouville.advDiffOp1D_apply`, `SturmLiouville.advDiffOp1D_param_add`,
  `SturmLiouville.advDiffOp1D_param_sub`, `SturmLiouville.advDiffOp1D_param_smul`,
  `SturmLiouville.advDiffOp1D_fun_add`, `SturmLiouville.advDiffOp1D_fun_sub`,
  `SturmLiouville.advDiffOp1D_fun_smul`.
* `SturmLiouville.liouvilleGauge`, `SturmLiouville.liouvilleGauge_def`,
  `SturmLiouville.liouvilleGauge_apply`, `SturmLiouville.liouvilleGaugeInv`,
  `SturmLiouville.liouvilleGaugeInv_def`, `SturmLiouville.liouvilleGaugeInv_apply`,
  `SturmLiouville.liouvilleGaugeInv_liouvilleGauge`,
  `SturmLiouville.liouvilleGauge_liouvilleGaugeInv`, `SturmLiouville.contDiff_liouvilleGauge`,
  `SturmLiouville.contDiffOn_liouvilleGauge`, `SturmLiouville.contDiff_liouvilleGaugeInv`,
  `SturmLiouville.contDiffOn_liouvilleGaugeInv`.
* `SturmLiouville.hasDerivAt_liouvilleGauge`, `SturmLiouville.deriv_liouvilleGauge`,
  `SturmLiouville.iteratedDeriv_two_liouvilleGauge`, `SturmLiouville.hasDerivAt_liouvilleGaugeInv`,
  `SturmLiouville.deriv_liouvilleGaugeInv`, `SturmLiouville.iteratedDeriv_two_liouvilleGaugeInv`,
  `SturmLiouville.advDiffOp1D_eq_zero_iff_liouvilleGauge`.
* `SturmLiouville.eq_zero_of_hasDerivAt_second_order_abs_le`,
  `SturmLiouville.eq_zero_of_iteratedDeriv_two_abs_le`,
  `SturmLiouville.eq_zero_of_iteratedDeriv_two_abs_le_on`,
  `SturmLiouville.eq_zero_of_advDiffOp1D_eq_zero_at`,
  `SturmLiouville.eq_zero_of_advDiffOp1D_eq_zero_at_on`,
  `SturmLiouville.eq_sin_div_of_iteratedDeriv_two_add_sq_mul_eq_zero`,
  `SturmLiouville.eq_zero_of_iteratedDeriv_two_eq_mul_of_nonneg`,
  `SturmLiouville.exists_contDiff_advDiffOp1D_eq_zero_ivp`,
  `SturmLiouville.exists_contDiff_eqOn_Icc_of_advDiffOp1D_eq_zero_Ioo`,
  `SturmLiouville.exists_contDiff_eqOn_Icc_of_zero_diff_ode_Ioo`.
* `SturmLiouville.hasDerivAt_exp_mul_scalarWronskian`,
  `SturmLiouville.scalarWronskian_eq_zero_of_advDiffOp1D_eq_zero`,
  `SturmLiouville.exists_smul_eq_of_advDiffOp1D_eq_zero`.
* `SturmLiouville.liouvilleGauge_damped_sine_witness`,
  `SturmLiouville.not_eq_zero_of_advDiffOp1D_nonzero_ic`.

## References

* Yurij Salmaniw, Alexander P Browning, *Structural identifiability of linear-in-parameter
  parabolic PDEs through auxiliary elliptic operators*, arXiv:2411.17553 (2025) (source licensed
  under CC BY 4.0).
-/

public section

noncomputable section

namespace SturmLiouville

/-! ### Private Calculus Helpers -/

private lemma hasDerivAt_rexp_mul (r x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.exp (r * t)) (r * Real.exp (r * x)) x := by
  have hlin : HasDerivAt (fun t : ℝ ↦ r * t) r x := by
    simpa only [mul_one] using (hasDerivAt_id' x).const_mul r
  simpa only [mul_comm (Real.exp _)] using hlin.exp

private lemma deriv_rexp_mul (r : ℝ) :
    deriv (fun t : ℝ ↦ Real.exp (r * t)) = fun t : ℝ ↦ r * Real.exp (r * t) := by
  ext x
  exact (hasDerivAt_rexp_mul r x).deriv

private lemma iteratedDeriv_two_rexp_mul (r x : ℝ) :
    iteratedDeriv 2 (fun t : ℝ ↦ Real.exp (r * t)) x = r ^ 2 * Real.exp (r * x) := by
  rw [iteratedDeriv_succ, iteratedDeriv_one, deriv_rexp_mul]
  have hd : HasDerivAt (fun t : ℝ ↦ r * Real.exp (r * t)) (r ^ 2 * Real.exp (r * x)) x := by
    convert (hasDerivAt_rexp_mul r x).const_mul r using 1
    ring
  exact hd.deriv

private lemma iteratedDeriv_two_rexp_mul_fun (r : ℝ) {f : ℝ → ℝ} {x : ℝ}
    (hf : ContDiffAt ℝ 2 f x) :
    iteratedDeriv 2 (fun t : ℝ ↦ Real.exp (r * t) * f t) x =
      Real.exp (r * x) * (iteratedDeriv 2 f x + 2 * r * deriv f x + r ^ 2 * f x) := by
  let g : ℝ → ℝ := fun t ↦ Real.exp (r * t)
  have hg : ContDiffAt ℝ 2 g x :=
    (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)).contDiffAt
  change iteratedDeriv 2 (g * f) x = _
  rw [iteratedDeriv_mul hg hf]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    Nat.choose_zero_right, Nat.cast_one, one_mul, iteratedDeriv_zero, Nat.sub_zero,
    Nat.choose_one_right, Nat.cast_ofNat, Nat.reduceSub, iteratedDeriv_one, Nat.choose_self,
    Nat.sub_self]
  rw [show deriv g x = r * Real.exp (r * x) from (hasDerivAt_rexp_mul r x).deriv,
    show iteratedDeriv 2 g x = r ^ 2 * Real.exp (r * x) from iteratedDeriv_two_rexp_mul r x]
  dsimp only [g]
  ring

private lemma hasDerivAt_of_contDiffAt_two {f : ℝ → ℝ} {x : ℝ} (hf : ContDiffAt ℝ 2 f x) :
    HasDerivAt f (deriv f x) x ∧ HasDerivAt (deriv f) (iteratedDeriv 2 f x) x := by
  refine ⟨(hf.differentiableAt (by norm_num)).hasDerivAt, ?_⟩
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  exact ((hf.derivWithin le_rfl).differentiableAt one_ne_zero).hasDerivAt

private lemma exp_energy_deriv_le {y y' y'' : ℝ → ℝ} {K₀ K₁ t : ℝ}
    (hbound : |y'' t| ≤ K₁ * |y' t| + K₀ * |y t|) :
    let M₀ := max K₀ 0
    let M₁ := max K₁ 0
    let K := 1 + M₀ + 2 * M₁
    |(2 * y t * y' t + 2 * y' t * y'' t)| ≤ K * (y t ^ 2 + y' t ^ 2) := by
  intro M₀ M₁ K
  have hM₀ : 0 ≤ M₀ := le_max_right K₀ 0
  have hM₁ : 0 ≤ M₁ := le_max_right K₁ 0
  have hb' : |y'' t| ≤ M₁ * |y' t| + M₀ * |y t| :=
    hbound.trans (add_le_add
      (mul_le_mul_of_nonneg_right (le_max_left K₁ 0) (abs_nonneg _))
      (mul_le_mul_of_nonneg_right (le_max_left K₀ 0) (abs_nonneg _)))
  have h2yy' : 2 * |y t| * |y' t| ≤ y t ^ 2 + y' t ^ 2 := by
    have hsq : 0 ≤ (|y t| - |y' t|) ^ 2 := sq_nonneg _
    nlinarith [sq_abs (y t), sq_abs (y' t)]
  have htri : |2 * y t * y' t + 2 * y' t * y'' t| ≤
      2 * |y t| * |y' t| + 2 * |y' t| * |y'' t| := by
    calc
      |2 * y t * y' t + 2 * y' t * y'' t|
          ≤ |2 * y t * y' t| + |2 * y' t * y'' t| := abs_add_le _ _
      _ = 2 * |y t| * |y' t| + 2 * |y' t| * |y'' t| := by
          simp only [abs_mul, Nat.abs_ofNat]
  have hterm2 : 2 * |y' t| * |y'' t| ≤ (M₀ + 2 * M₁) * (y t ^ 2 + y' t ^ 2) := by
    calc
      2 * |y' t| * |y'' t|
          ≤ 2 * |y' t| * (M₁ * |y' t| + M₀ * |y t|) :=
            mul_le_mul_of_nonneg_left hb' (by positivity)
      _ = M₁ * (2 * |y' t| ^ 2) + M₀ * (2 * |y t| * |y' t|) := by ring
      _ ≤ M₁ * (2 * (y t ^ 2 + y' t ^ 2)) + M₀ * (y t ^ 2 + y' t ^ 2) := by
          apply add_le_add
          · apply mul_le_mul_of_nonneg_left _ hM₁
            nlinarith [sq_nonneg (y t), sq_abs (y' t)]
          · exact mul_le_mul_of_nonneg_left h2yy' hM₀
      _ = (M₀ + 2 * M₁) * (y t ^ 2 + y' t ^ 2) := by ring
  calc
    |2 * y t * y' t + 2 * y' t * y'' t|
        ≤ 2 * |y t| * |y' t| + 2 * |y' t| * |y'' t| := htri
    _ ≤ (y t ^ 2 + y' t ^ 2) + (M₀ + 2 * M₁) * (y t ^ 2 + y' t ^ 2) :=
        add_le_add h2yy' hterm2
    _ = K * (y t ^ 2 + y' t ^ 2) := by dsimp [K]; ring

private lemma antitoneOn_Icc_of_hasDerivAt_nonpos {f f' : ℝ → ℝ} {a b : ℝ}
    (hf : ∀ x ∈ Set.Icc a b, HasDerivAt f (f' x) x)
    (hf' : ∀ x ∈ Set.Icc a b, f' x ≤ 0) :
    AntitoneOn f (Set.Icc a b) := by
  refine antitoneOn_of_deriv_nonpos (convex_Icc a b)
    (fun x hx ↦ (hf x hx).continuousAt.continuousWithinAt)
    (fun x hx ↦ (hf x (interior_subset hx)).differentiableAt.differentiableWithinAt) ?_
  intro x hx
  have hmem := interior_subset hx
  rw [(hf x hmem).deriv]
  exact hf' x hmem

private lemma monotoneOn_Icc_of_hasDerivAt_nonneg {f f' : ℝ → ℝ} {a b : ℝ}
    (hf : ∀ x ∈ Set.Icc a b, HasDerivAt f (f' x) x)
    (hf' : ∀ x ∈ Set.Icc a b, 0 ≤ f' x) :
    MonotoneOn f (Set.Icc a b) := by
  refine monotoneOn_of_deriv_nonneg (convex_Icc a b)
    (fun x hx ↦ (hf x hx).continuousAt.continuousWithinAt)
    (fun x hx ↦ (hf x (interior_subset hx)).differentiableAt.differentiableWithinAt) ?_
  intro x hx
  have hmem := interior_subset hx
  rw [(hf x hmem).deriv]
  exact hf' x hmem

private lemma eq_of_hasDerivAt_zero_on_Icc {f : ℝ → ℝ} {a b x y : ℝ}
    (hf : ∀ t ∈ Set.Icc a b, HasDerivAt f 0 t)
    (hx : x ∈ Set.Icc a b) (hy : y ∈ Set.Icc a b) : f x = f y := by
  have hmono := monotoneOn_Icc_of_hasDerivAt_nonneg hf (fun _ _ ↦ le_rfl)
  have hanti := antitoneOn_Icc_of_hasDerivAt_nonpos hf (fun _ _ ↦ le_rfl)
  rcases le_total x y with hxy | hyx
  · exact le_antisymm (hmono hx hy hxy) (hanti hx hy hxy)
  · exact le_antisymm (hanti hy hx hyx) (hmono hy hx hyx)

/-! ### 1D Advection--Diffusion--Reaction Operator -/

/-- The one-dimensional second-order linear advection--diffusion--reaction differential
operator $(L_{d,b,c} \varphi)(x) = d\,\varphi''(x) + b\,\varphi'(x) + c\,\varphi(x)$. -/
def advDiffOp1D (d b c : ℝ) (φ : ℝ → ℝ) (x : ℝ) : ℝ :=
  d * iteratedDeriv 2 φ x + b * deriv φ x + c * φ x

theorem advDiffOp1D_def (d b c : ℝ) (φ : ℝ → ℝ) :
    advDiffOp1D d b c φ = fun x ↦ d * iteratedDeriv 2 φ x + b * deriv φ x + c * φ x := by
  rfl

@[simp, grind =]
theorem advDiffOp1D_apply (d b c : ℝ) (φ : ℝ → ℝ) (x : ℝ) :
    advDiffOp1D d b c φ x = d * iteratedDeriv 2 φ x + b * deriv φ x + c * φ x := by
  rfl

/-- Additivity of `advDiffOp1D` in the coefficient triple `(d, b, c)`. -/
theorem advDiffOp1D_param_add (d₁ b₁ c₁ d₂ b₂ c₂ : ℝ) (φ : ℝ → ℝ) (x : ℝ) :
    advDiffOp1D (d₁ + d₂) (b₁ + b₂) (c₁ + c₂) φ x =
      advDiffOp1D d₁ b₁ c₁ φ x + advDiffOp1D d₂ b₂ c₂ φ x := by
  simp only [advDiffOp1D_apply]
  ring

/-- Subtractivity of `advDiffOp1D` in the coefficient triple `(d, b, c)`. -/
theorem advDiffOp1D_param_sub (d₁ b₁ c₁ d₂ b₂ c₂ : ℝ) (φ : ℝ → ℝ) (x : ℝ) :
    advDiffOp1D (d₁ - d₂) (b₁ - b₂) (c₁ - c₂) φ x =
      advDiffOp1D d₁ b₁ c₁ φ x - advDiffOp1D d₂ b₂ c₂ φ x := by
  simp only [advDiffOp1D_apply]
  ring

/-- Homogeneity of `advDiffOp1D` in the coefficient triple `(d, b, c)`. -/
theorem advDiffOp1D_param_smul (α d b c : ℝ) (φ : ℝ → ℝ) (x : ℝ) :
    advDiffOp1D (α * d) (α * b) (α * c) φ x = α * advDiffOp1D d b c φ x := by
  simp only [advDiffOp1D_apply]
  ring

/-- Additivity of `advDiffOp1D` on twice-differentiable functions at `x`. -/
theorem advDiffOp1D_fun_add (d b c : ℝ) {φ₁ φ₂ : ℝ → ℝ} {x : ℝ}
    (h₁ : ContDiffAt ℝ 2 φ₁ x) (h₂ : ContDiffAt ℝ 2 φ₂ x) :
    advDiffOp1D d b c (φ₁ + φ₂) x =
      advDiffOp1D d b c φ₁ x + advDiffOp1D d b c φ₂ x := by
  have hd₁ : DifferentiableAt ℝ φ₁ x := h₁.differentiableAt (by norm_num)
  have hd₂ : DifferentiableAt ℝ φ₂ x := h₂.differentiableAt (by norm_num)
  simp only [advDiffOp1D_apply, Pi.add_apply, iteratedDeriv_add h₁ h₂, deriv_add hd₁ hd₂]
  ring

/-- Subtractivity of `advDiffOp1D` on twice-differentiable functions at `x`. -/
theorem advDiffOp1D_fun_sub (d b c : ℝ) {φ₁ φ₂ : ℝ → ℝ} {x : ℝ}
    (h₁ : ContDiffAt ℝ 2 φ₁ x) (h₂ : ContDiffAt ℝ 2 φ₂ x) :
    advDiffOp1D d b c (φ₁ - φ₂) x =
      advDiffOp1D d b c φ₁ x - advDiffOp1D d b c φ₂ x := by
  have hd₁ : DifferentiableAt ℝ φ₁ x := h₁.differentiableAt (by norm_num)
  have hd₂ : DifferentiableAt ℝ φ₂ x := h₂.differentiableAt (by norm_num)
  simp only [advDiffOp1D_apply, Pi.sub_apply, iteratedDeriv_sub h₁ h₂, deriv_sub hd₁ hd₂]
  ring

/-- Scalar homogeneity of `advDiffOp1D` on twice-differentiable functions at `x`. -/
theorem advDiffOp1D_fun_smul (d b c α : ℝ) {φ : ℝ → ℝ} {x : ℝ}
    (h : ContDiffAt ℝ 2 φ x) :
    advDiffOp1D d b c (α • φ) x = α * advDiffOp1D d b c φ x := by
  have hd : DifferentiableAt ℝ φ x := h.differentiableAt (by norm_num)
  simp only [advDiffOp1D_apply, Pi.smul_apply, smul_eq_mul,
    iteratedDeriv_const_smul h α, deriv_const_smul α hd]
  ring

/-! ### Liouville Gauge Transformation -/

/-- The Liouville gauge transformation
$(\mathcal{G}_{d,b}\varphi)(x) = \mathrm{e}^{b x / (2d)} \varphi(x)$ eliminating the
first-order drift term when $d \neq 0$. -/
def liouvilleGauge (d b : ℝ) (φ : ℝ → ℝ) (x : ℝ) : ℝ :=
  Real.exp (b * x / (2 * d)) * φ x

theorem liouvilleGauge_def (d b : ℝ) (φ : ℝ → ℝ) :
    liouvilleGauge d b φ = fun x ↦ Real.exp (b * x / (2 * d)) * φ x := by
  rfl

@[simp, grind =]
theorem liouvilleGauge_apply (d b : ℝ) (φ : ℝ → ℝ) (x : ℝ) :
    liouvilleGauge d b φ x = Real.exp (b * x / (2 * d)) * φ x := by
  rfl

/-- The inverse Liouville gauge transformation
$(\mathcal{G}_{d,b}^{-1}\psi)(x) = \mathrm{e}^{-b x / (2d)} \psi(x)$. -/
def liouvilleGaugeInv (d b : ℝ) (ψ : ℝ → ℝ) (x : ℝ) : ℝ :=
  Real.exp (-(b * x / (2 * d))) * ψ x

theorem liouvilleGaugeInv_def (d b : ℝ) (ψ : ℝ → ℝ) :
    liouvilleGaugeInv d b ψ = fun x ↦ Real.exp (-(b * x / (2 * d))) * ψ x := by
  rfl

@[simp, grind =]
theorem liouvilleGaugeInv_apply (d b : ℝ) (ψ : ℝ → ℝ) (x : ℝ) :
    liouvilleGaugeInv d b ψ x = Real.exp (-(b * x / (2 * d))) * ψ x := by
  rfl

@[simp]
theorem liouvilleGaugeInv_liouvilleGauge (d b : ℝ) (φ : ℝ → ℝ) :
    liouvilleGaugeInv d b (liouvilleGauge d b φ) = φ := by
  ext x
  simp [← mul_assoc, ← Real.exp_add]

@[simp]
theorem liouvilleGauge_liouvilleGaugeInv (d b : ℝ) (ψ : ℝ → ℝ) :
    liouvilleGauge d b (liouvilleGaugeInv d b ψ) = ψ := by
  ext x
  simp [← mul_assoc, ← Real.exp_add]

/-- Global $C^n$ regularity is preserved by `liouvilleGauge`. -/
theorem contDiff_liouvilleGauge {n : WithTop ℕ∞} {φ : ℝ → ℝ} (hφ : ContDiff ℝ n φ) (d b : ℝ) :
    ContDiff ℝ n (liouvilleGauge d b φ) := by
  rw [liouvilleGauge_def]
  exact (Real.contDiff_exp.comp ((contDiff_const.mul contDiff_id).div_const (2 * d))).mul hφ

/-- Set-restricted $C^n$ regularity is preserved by `liouvilleGauge`. -/
theorem contDiffOn_liouvilleGauge {n : WithTop ℕ∞} {φ : ℝ → ℝ} {s : Set ℝ}
    (hφ : ContDiffOn ℝ n φ s) (d b : ℝ) : ContDiffOn ℝ n (liouvilleGauge d b φ) s := by
  rw [liouvilleGauge_def]
  exact (Real.contDiff_exp.comp
    ((contDiff_const.mul contDiff_id).div_const (2 * d))).contDiffOn.mul hφ

/-- Global $C^n$ regularity is preserved by `liouvilleGaugeInv`. -/
theorem contDiff_liouvilleGaugeInv {n : WithTop ℕ∞} {ψ : ℝ → ℝ} (hψ : ContDiff ℝ n ψ) (d b : ℝ) :
    ContDiff ℝ n (liouvilleGaugeInv d b ψ) := by
  rw [liouvilleGaugeInv_def]
  exact (Real.contDiff_exp.comp
    ((contDiff_const.mul contDiff_id).div_const (2 * d)).neg).mul hψ

/-- Set-restricted $C^n$ regularity is preserved by `liouvilleGaugeInv`. -/
theorem contDiffOn_liouvilleGaugeInv {n : WithTop ℕ∞} {ψ : ℝ → ℝ} {s : Set ℝ}
    (hψ : ContDiffOn ℝ n ψ s) (d b : ℝ) : ContDiffOn ℝ n (liouvilleGaugeInv d b ψ) s := by
  rw [liouvilleGaugeInv_def]
  exact (Real.contDiff_exp.comp
    ((contDiff_const.mul contDiff_id).div_const (2 * d)).neg).contDiffOn.mul hψ

/-- First-derivative identity (`HasDerivAt`) for `liouvilleGauge` when `d ≠ 0`. -/
theorem hasDerivAt_liouvilleGauge {d b : ℝ} (hd : d ≠ 0) {φ : ℝ → ℝ} {φ' x : ℝ}
    (hφ : HasDerivAt φ φ' x) :
    HasDerivAt (liouvilleGauge d b φ)
      (Real.exp (b * x / (2 * d)) * (φ' + (b / (2 * d)) * φ x)) x := by
  have hexp : HasDerivAt (fun t : ℝ ↦ Real.exp (b * t / (2 * d)))
      ((b / (2 * d)) * Real.exp (b * x / (2 * d))) x := by
    convert hasDerivAt_rexp_mul (b / (2 * d)) x using 3 <;> ring
  rw [liouvilleGauge_def]
  convert hexp.mul hφ using 1
  field_simp [hd]
  ring

/-- First-derivative identity (`deriv`) for `liouvilleGauge` when `d ≠ 0`. -/
theorem deriv_liouvilleGauge {d b : ℝ} (hd : d ≠ 0) {φ : ℝ → ℝ} {x : ℝ}
    (hφ : DifferentiableAt ℝ φ x) :
    deriv (liouvilleGauge d b φ) x =
      Real.exp (b * x / (2 * d)) * (deriv φ x + (b / (2 * d)) * φ x) :=
  (hasDerivAt_liouvilleGauge hd hφ.hasDerivAt).deriv

/-- Second-derivative identity (`iteratedDeriv 2`) for `liouvilleGauge` when `d ≠ 0`. -/
theorem iteratedDeriv_two_liouvilleGauge {d b : ℝ} (hd : d ≠ 0) {φ : ℝ → ℝ} {x : ℝ}
    (hφ : ContDiffAt ℝ 2 φ x) :
    iteratedDeriv 2 (liouvilleGauge d b φ) x =
      Real.exp (b * x / (2 * d)) *
        (iteratedDeriv 2 φ x + (b / d) * deriv φ x + (b ^ 2 / (4 * d ^ 2)) * φ x) := by
  rw [liouvilleGauge_def]
  have h := iteratedDeriv_two_rexp_mul_fun (b / (2 * d)) hφ
  simp only [div_mul_eq_mul_div] at h
  rw [h]
  field_simp [hd]
  ring

/-- First-derivative identity (`HasDerivAt`) for `liouvilleGaugeInv` when `d ≠ 0`. -/
theorem hasDerivAt_liouvilleGaugeInv {d b : ℝ} (hd : d ≠ 0) {ψ : ℝ → ℝ} {ψ' x : ℝ}
    (hψ : HasDerivAt ψ ψ' x) :
    HasDerivAt (liouvilleGaugeInv d b ψ)
      (Real.exp (-(b * x / (2 * d))) * (ψ' - (b / (2 * d)) * ψ x)) x := by
  have hexp : HasDerivAt (fun t : ℝ ↦ Real.exp (-(b * t / (2 * d))))
      (-(b / (2 * d)) * Real.exp (-(b * x / (2 * d)))) x := by
    convert hasDerivAt_rexp_mul (-(b / (2 * d))) x using 3 <;> ring
  rw [liouvilleGaugeInv_def]
  convert hexp.mul hψ using 1
  field_simp [hd]
  ring

/-- First-derivative identity (`deriv`) for `liouvilleGaugeInv` when `d ≠ 0`. -/
theorem deriv_liouvilleGaugeInv {d b : ℝ} (hd : d ≠ 0) {ψ : ℝ → ℝ} {x : ℝ}
    (hψ : DifferentiableAt ℝ ψ x) :
    deriv (liouvilleGaugeInv d b ψ) x =
      Real.exp (-(b * x / (2 * d))) * (deriv ψ x - (b / (2 * d)) * ψ x) :=
  (hasDerivAt_liouvilleGaugeInv hd hψ.hasDerivAt).deriv

/-- Second-derivative identity (`iteratedDeriv 2`) for `liouvilleGaugeInv` when `d ≠ 0`. -/
theorem iteratedDeriv_two_liouvilleGaugeInv {d b : ℝ} (hd : d ≠ 0) {ψ : ℝ → ℝ} {x : ℝ}
    (hψ : ContDiffAt ℝ 2 ψ x) :
    iteratedDeriv 2 (liouvilleGaugeInv d b ψ) x =
      Real.exp (-(b * x / (2 * d))) *
        (iteratedDeriv 2 ψ x - (b / d) * deriv ψ x + (b ^ 2 / (4 * d ^ 2)) * ψ x) := by
  rw [liouvilleGaugeInv_def]
  have h := iteratedDeriv_two_rexp_mul_fun (-(b / (2 * d))) hψ
  simp only [neg_mul, div_mul_eq_mul_div] at h
  rw [h]
  field_simp [hd]
  ring

/-- Spectral reduction under the Liouville gauge: for $d \neq 0$ and $\varphi$ twice
differentiable at $x$, $-d\varphi''(x) - b\varphi'(x) = \lambda\varphi(x)$ holds if and only if
$-(\mathcal{G}_{d,b}\varphi)''(x) = (\lambda / d - b^2 / (4d^2))(\mathcal{G}_{d,b}\varphi)(x)$. -/
theorem advDiffOp1D_eq_zero_iff_liouvilleGauge {d b lam : ℝ} (hd : d ≠ 0) {φ : ℝ → ℝ} {x : ℝ}
    (hφ : ContDiffAt ℝ 2 φ x) :
    -d * iteratedDeriv 2 φ x - b * deriv φ x = lam * φ x ↔
      -iteratedDeriv 2 (liouvilleGauge d b φ) x =
        (lam / d - b ^ 2 / (4 * d ^ 2)) * liouvilleGauge d b φ x := by
  rw [iteratedDeriv_two_liouvilleGauge hd hφ, liouvilleGauge_apply]
  have hexp : Real.exp (b * x / (2 * d)) ≠ 0 := Real.exp_ne_zero _
  constructor <;> intro h
  · have h1 : -iteratedDeriv 2 φ x - (b / d) * deriv φ x = (lam / d) * φ x := by
      calc
        -iteratedDeriv 2 φ x - (b / d) * deriv φ x
            = (-d * iteratedDeriv 2 φ x - b * deriv φ x) / d := by
              field_simp [hd]
        _ = (lam * φ x) / d := by rw [h]
        _ = (lam / d) * φ x := by ring
    calc
      -(Real.exp (b * x / (2 * d)) *
          (iteratedDeriv 2 φ x + (b / d) * deriv φ x + (b ^ 2 / (4 * d ^ 2)) * φ x))
          = Real.exp (b * x / (2 * d)) *
              ((-iteratedDeriv 2 φ x - (b / d) * deriv φ x) -
                (b ^ 2 / (4 * d ^ 2)) * φ x) := by
            ring
      _ = Real.exp (b * x / (2 * d)) *
            ((lam / d) * φ x - (b ^ 2 / (4 * d ^ 2)) * φ x) := by rw [h1]
      _ = (lam / d - b ^ 2 / (4 * d ^ 2)) * (Real.exp (b * x / (2 * d)) * φ x) := by ring
  · have hmul : Real.exp (b * x / (2 * d)) *
        (-iteratedDeriv 2 φ x - (b / d) * deriv φ x - (b ^ 2 / (4 * d ^ 2)) * φ x) =
        Real.exp (b * x / (2 * d)) * ((lam / d - b ^ 2 / (4 * d ^ 2)) * φ x) := by
      calc
        Real.exp (b * x / (2 * d)) *
            (-iteratedDeriv 2 φ x - (b / d) * deriv φ x - (b ^ 2 / (4 * d ^ 2)) * φ x)
            = -(Real.exp (b * x / (2 * d)) *
                (iteratedDeriv 2 φ x + (b / d) * deriv φ x +
                  (b ^ 2 / (4 * d ^ 2)) * φ x)) := by
              ring
        _ = (lam / d - b ^ 2 / (4 * d ^ 2)) * (Real.exp (b * x / (2 * d)) * φ x) := h
        _ = Real.exp (b * x / (2 * d)) * ((lam / d - b ^ 2 / (4 * d ^ 2)) * φ x) := by ring
    have h' := mul_left_cancel₀ hexp hmul
    have h1 : -iteratedDeriv 2 φ x - (b / d) * deriv φ x = (lam / d) * φ x := by linarith
    calc
      -d * iteratedDeriv 2 φ x - b * deriv φ x
          = d * (-iteratedDeriv 2 φ x - (b / d) * deriv φ x) := by
            field_simp [hd]
      _ = d * ((lam / d) * φ x) := by rw [h1]
      _ = lam * φ x := by field_simp [hd]

/-! ### Second-Order Linear ODE Uniqueness & Explicit Model Solutions -/

/-- Second-order linear initial-value uniqueness on `[a, b]` from pointwise derivative bounds:
if `HasDerivAt y (y' x) x`, `HasDerivAt y' (y'' x) x`, `|y'' x| ≤ K₁ |y' x| + K₀ |y x|` on
`[a, b]`, and `y x₀ = y' x₀ = 0` at some `x₀ ∈ [a, b]`, then `y x = 0` and `y' x = 0` on
`[a, b]`. -/
theorem eq_zero_of_hasDerivAt_second_order_abs_le
    {y y' y'' : ℝ → ℝ} {a b x₀ K₀ K₁ : ℝ}
    (hx₀ : x₀ ∈ Set.Icc a b)
    (hy : ∀ x ∈ Set.Icc a b, HasDerivAt y (y' x) x)
    (hy' : ∀ x ∈ Set.Icc a b, HasDerivAt y' (y'' x) x)
    (hbound : ∀ x ∈ Set.Icc a b, |y'' x| ≤ K₁ * |y' x| + K₀ * |y x|)
    (hy0 : y x₀ = 0) (hy'0 : y' x₀ = 0) :
    ∀ x ∈ Set.Icc a b, y x = 0 ∧ y' x = 0 := by
  let K : ℝ := 1 + max K₀ 0 + 2 * max K₁ 0
  let E : ℝ → ℝ := fun t ↦ y t ^ 2 + y' t ^ 2
  have hE_deriv : ∀ t ∈ Set.Icc a b,
      HasDerivAt E (2 * y t * y' t + 2 * y' t * y'' t) t := by
    intro t ht
    convert ((hy t ht).pow 2).add ((hy' t ht).pow 2) using 1
    ring
  have hE_le : ∀ t ∈ Set.Icc a b, |2 * y t * y' t + 2 * y' t * y'' t| ≤ K * E t :=
    fun t ht ↦ exp_energy_deriv_le (hbound t ht)
  have hE0 : E x₀ = 0 := by simp [E, hy0, hy'0]
  have hE_zero : ∀ x ∈ Set.Icc a b, E x = 0 := by
    intro x hx
    rcases le_total x₀ x with hle | hle
    · let F : ℝ → ℝ := fun t ↦ Real.exp (-K * (t - x₀)) * E t
      let F' : ℝ → ℝ := fun t ↦
        Real.exp (-K * (t - x₀)) * ((2 * y t * y' t + 2 * y' t * y'' t) - K * E t)
      have hsub : Set.Icc x₀ b ⊆ Set.Icc a b :=
        fun t ht ↦ ⟨hx₀.1.trans ht.1, ht.2⟩
      have hF_deriv : ∀ t ∈ Set.Icc x₀ b, HasDerivAt F (F' t) t := by
        intro t ht
        have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-K * (s - x₀)))
            (-K * Real.exp (-K * (t - x₀))) t := by
          have hlin : HasDerivAt (fun s : ℝ ↦ -K * (s - x₀)) (-K) t := by
            simpa only [mul_one] using ((hasDerivAt_id' t).sub_const x₀).const_mul (-K)
          simpa only [mul_comm (Real.exp _)] using hlin.exp
        convert hexp.mul (hE_deriv t (hsub ht)) using 1
        dsimp only [F']
        ring
      have hF_anti : AntitoneOn F (Set.Icc x₀ b) :=
        antitoneOn_Icc_of_hasDerivAt_nonpos hF_deriv fun t ht ↦
          mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
            (sub_nonpos.mpr (abs_le.mp (hE_le t (hsub ht))).2)
      have hFx : F x ≤ F x₀ :=
        hF_anti ⟨le_rfl, hx₀.2⟩ ⟨hle, hx.2⟩ hle
      have hFx0 : F x₀ = 0 := by simp [F, hE0]
      rw [hFx0] at hFx
      have hEnonneg : 0 ≤ E x := add_nonneg (sq_nonneg _) (sq_nonneg _)
      have hEnonpos : E x ≤ 0 := by
        by_contra! hpos
        have : 0 < F x := mul_pos (Real.exp_pos _) hpos
        linarith
      exact le_antisymm hEnonpos hEnonneg
    · let F : ℝ → ℝ := fun t ↦ Real.exp (K * (t - x₀)) * E t
      let F' : ℝ → ℝ := fun t ↦
        Real.exp (K * (t - x₀)) * ((2 * y t * y' t + 2 * y' t * y'' t) + K * E t)
      have hsub : Set.Icc a x₀ ⊆ Set.Icc a b :=
        fun t ht ↦ ⟨ht.1, ht.2.trans hx₀.2⟩
      have hF_deriv : ∀ t ∈ Set.Icc a x₀, HasDerivAt F (F' t) t := by
        intro t ht
        have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (K * (s - x₀)))
            (K * Real.exp (K * (t - x₀))) t := by
          have hlin : HasDerivAt (fun s : ℝ ↦ K * (s - x₀)) K t := by
            simpa only [mul_one] using ((hasDerivAt_id' t).sub_const x₀).const_mul K
          simpa only [mul_comm (Real.exp _)] using hlin.exp
        convert hexp.mul (hE_deriv t (hsub ht)) using 1
        dsimp only [F']
        ring
      have hF_mono : MonotoneOn F (Set.Icc a x₀) :=
        monotoneOn_Icc_of_hasDerivAt_nonneg hF_deriv fun t ht ↦ by
          have hle' := (abs_le.mp (hE_le t (hsub ht))).1
          exact mul_nonneg (Real.exp_pos _).le (by linarith)
      have hFx : F x ≤ F x₀ :=
        hF_mono ⟨hx.1, hle⟩ ⟨hx₀.1, le_rfl⟩ hle
      have hFx0 : F x₀ = 0 := by simp [F, hE0]
      rw [hFx0] at hFx
      have hEnonneg : 0 ≤ E x := add_nonneg (sq_nonneg _) (sq_nonneg _)
      have hEnonpos : E x ≤ 0 := by
        by_contra! hpos
        have : 0 < F x := mul_pos (Real.exp_pos _) hpos
        linarith
      exact le_antisymm hEnonpos hEnonneg
  intro x hx
  have hsq : y x ^ 2 + y' x ^ 2 = 0 := hE_zero x hx
  have hyx2 : y x ^ 2 ≤ 0 := by nlinarith [sq_nonneg (y' x)]
  have hy'x2 : y' x ^ 2 ≤ 0 := by nlinarith [sq_nonneg (y x)]
  exact ⟨sq_eq_zero_iff.mp (le_antisymm hyx2 (sq_nonneg _)),
    sq_eq_zero_iff.mp (le_antisymm hy'x2 (sq_nonneg _))⟩

/-- Second-order linear initial-value uniqueness on `[a, b]` for functions `ContDiffOn ℝ 2 y s`
on an open set `s` containing `[a, b]`. -/
theorem eq_zero_of_iteratedDeriv_two_abs_le_on
    {y : ℝ → ℝ} {s : Set ℝ} {a b x₀ K₀ K₁ : ℝ}
    (hs : IsOpen s) (hab : Set.Icc a b ⊆ s)
    (hy : ContDiffOn ℝ 2 y s) (hx₀ : x₀ ∈ Set.Icc a b)
    (hbound : ∀ x ∈ Set.Icc a b, |iteratedDeriv 2 y x| ≤ K₁ * |deriv y x| + K₀ * |y x|)
    (hy0 : y x₀ = 0) (hy'0 : deriv y x₀ = 0) :
    ∀ x ∈ Set.Icc a b, y x = 0 ∧ deriv y x = 0 := by
  refine eq_zero_of_hasDerivAt_second_order_abs_le hx₀ ?_ ?_ hbound hy0 hy'0
  · exact fun x hx ↦ (hasDerivAt_of_contDiffAt_two (hy.contDiffAt (hs.mem_nhds (hab hx)))).1
  · exact fun x hx ↦ (hasDerivAt_of_contDiffAt_two (hy.contDiffAt (hs.mem_nhds (hab hx)))).2

/-- Second-order linear initial-value uniqueness on `[a, b]` for `ContDiff ℝ 2 y`. -/
theorem eq_zero_of_iteratedDeriv_two_abs_le
    {y : ℝ → ℝ} {a b x₀ K₀ K₁ : ℝ}
    (hy : ContDiff ℝ 2 y) (hx₀ : x₀ ∈ Set.Icc a b)
    (hbound : ∀ x ∈ Set.Icc a b, |iteratedDeriv 2 y x| ≤ K₁ * |deriv y x| + K₀ * |y x|)
    (hy0 : y x₀ = 0) (hy'0 : deriv y x₀ = 0) :
    ∀ x ∈ Set.Icc a b, y x = 0 ∧ deriv y x = 0 :=
  eq_zero_of_iteratedDeriv_two_abs_le_on isOpen_univ (Set.subset_univ _) hy.contDiffOn
    hx₀ hbound hy0 hy'0

/-- Initial-value uniqueness on `[a, u]` for homogeneous solutions of `advDiffOp1D d b c y = 0`
with `d > 0` and `ContDiffOn ℝ 2 y s` on an open set `s` containing `[a, u]`. -/
theorem eq_zero_of_advDiffOp1D_eq_zero_at_on
    {d b c a u x₀ : ℝ} {s : Set ℝ} (hd : 0 < d) (hs : IsOpen s) (hau : Set.Icc a u ⊆ s)
    (hx₀ : x₀ ∈ Set.Icc a u) {y : ℝ → ℝ} (hy : ContDiffOn ℝ 2 y s)
    (hsol : ∀ x ∈ Set.Icc a u, advDiffOp1D d b c y x = 0)
    (hy0 : y x₀ = 0) (hy'0 : deriv y x₀ = 0) :
    ∀ x ∈ Set.Icc a u, y x = 0 := by
  have hbound : ∀ x ∈ Set.Icc a u,
      |iteratedDeriv 2 y x| ≤ |b / d| * |deriv y x| + |c / d| * |y x| := by
    intro x hx
    have hL := hsol x hx
    rw [advDiffOp1D_apply] at hL
    have hy'' : iteratedDeriv 2 y x = -(b / d) * deriv y x - (c / d) * y x := by
      field_simp [hd.ne']
      linarith
    rw [hy'']
    calc
      |-(b / d) * deriv y x - (c / d) * y x|
          ≤ |-(b / d) * deriv y x| + |(c / d) * y x| := abs_sub _ _
      _ = |b / d| * |deriv y x| + |c / d| * |y x| := by
          simp only [abs_mul, abs_neg]
  intro x hx
  exact (eq_zero_of_iteratedDeriv_two_abs_le_on hs hau hy hx₀ hbound hy0 hy'0 x hx).1

/-- Initial-value uniqueness on `[a, u]` for global `ContDiff ℝ 2` homogeneous solutions of
`advDiffOp1D d b c y = 0` with `d > 0`. -/
theorem eq_zero_of_advDiffOp1D_eq_zero_at
    {d b c a u x₀ : ℝ} (hd : 0 < d) (hx₀ : x₀ ∈ Set.Icc a u)
    {y : ℝ → ℝ} (hy : ContDiff ℝ 2 y)
    (hsol : ∀ x ∈ Set.Icc a u, advDiffOp1D d b c y x = 0)
    (hy0 : y x₀ = 0) (hy'0 : deriv y x₀ = 0) :
    ∀ x ∈ Set.Icc a u, y x = 0 :=
  eq_zero_of_advDiffOp1D_eq_zero_at_on hd isOpen_univ (Set.subset_univ _) hx₀
    hy.contDiffOn hsol hy0 hy'0

/-- Explicit sinusoidal solution formula on `[0, ℓ]` for $y'' + \omega^2 y = 0$ ($\omega > 0$)
with $y(0) = 0$: $y(x) = (y'(0)/\omega)\sin(\omega x)$. -/
theorem eq_sin_div_of_iteratedDeriv_two_add_sq_mul_eq_zero
    {y : ℝ → ℝ} {ω ℓ : ℝ} (hy : ContDiff ℝ 2 y) (hω : 0 < ω)
    (hsol : ∀ x ∈ Set.Icc 0 ℓ, iteratedDeriv 2 y x + ω ^ 2 * y x = 0)
    (hy0 : y 0 = 0) :
    ∀ x ∈ Set.Icc 0 ℓ, y x = (deriv y 0 / ω) * Real.sin (ω * x) := by
  by_cases hℓ : 0 ≤ ℓ
  · let α : ℝ := deriv y 0 / ω
    let sFun : ℝ → ℝ := fun x ↦ Real.sin (ω * x)
    let z : ℝ → ℝ := fun x ↦ y x - α * sFun x
    have hs_deriv : ∀ x : ℝ, HasDerivAt sFun (ω * Real.cos (ω * x)) x := by
      intro x
      have hlin : HasDerivAt (fun t : ℝ ↦ ω * t) ω x := by
        simpa only [mul_one] using (hasDerivAt_id' x).const_mul ω
      simpa only [mul_comm (Real.cos _)] using hlin.sin
    have hs_deriv2 : ∀ x : ℝ,
        HasDerivAt (fun t : ℝ ↦ ω * Real.cos (ω * t)) (-(ω ^ 2 * sFun x)) x := by
      intro x
      have hlin : HasDerivAt (fun t : ℝ ↦ ω * t) ω x := by
        simpa only [mul_one] using (hasDerivAt_id' x).const_mul ω
      convert hlin.cos.const_mul ω using 1
      dsimp only [sFun]
      ring
    have hs_id2 : ∀ x : ℝ, iteratedDeriv 2 sFun x = -(ω ^ 2 * sFun x) := by
      intro x
      rw [iteratedDeriv_succ, iteratedDeriv_one,
        show deriv sFun = fun t : ℝ ↦ ω * Real.cos (ω * t) from funext fun t ↦ (hs_deriv t).deriv]
      exact (hs_deriv2 x).deriv
    have hs_smooth : ContDiff ℝ 2 sFun :=
      Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)
    have hαs_smooth : ContDiff ℝ 2 (α • sFun) := hs_smooth.const_smul α
    have hz_smooth : ContDiff ℝ 2 z := hy.sub hαs_smooth
    have hz_sol : ∀ x ∈ Set.Icc 0 ℓ, advDiffOp1D 1 0 (ω ^ 2) z x = 0 := by
      intro x hx
      rw [advDiffOp1D_apply]
      change 1 * iteratedDeriv 2 (y - α • sFun) x + 0 * deriv (y - α • sFun) x +
        ω ^ 2 * (y - α • sFun) x = 0
      rw [iteratedDeriv_sub hy.contDiffAt hαs_smooth.contDiffAt,
        iteratedDeriv_const_smul hs_smooth.contDiffAt α]
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, one_mul, zero_mul, add_zero]
      rw [hs_id2 x]
      have hxy := hsol x hx
      dsimp only [sFun] at hxy ⊢
      linear_combination hxy
    have hz0 : z 0 = 0 := by simp [z, sFun, hy0]
    have hz'0 : deriv z 0 = 0 := by
      have hd_sub : HasDerivAt z (deriv y 0 - α * (ω * Real.cos (ω * 0))) 0 :=
        (hy.differentiable (by norm_num) 0).hasDerivAt.sub ((hs_deriv 0).const_mul α)
      rw [hd_sub.deriv]
      simp only [mul_zero, Real.cos_zero, mul_one, α]
      rw [div_mul_cancel₀ _ hω.ne', sub_self]
    have hz_zero := eq_zero_of_advDiffOp1D_eq_zero_at zero_lt_one ⟨le_rfl, hℓ⟩
      hz_smooth hz_sol hz0 hz'0
    intro x hx
    have hzx := hz_zero x hx
    dsimp only [z, α, sFun] at hzx
    exact sub_eq_zero.mp hzx
  · intro x hx
    exact False.elim (hℓ (hx.1.trans hx.2))

/-- Vanishing on `[0, ℓ]` for $y'' = \kappa y$ ($\kappa \ge 0$) with homogeneous Dirichlet
boundary conditions $y(0) = y(\ell) = 0$, proved via integration by parts. -/
theorem eq_zero_of_iteratedDeriv_two_eq_mul_of_nonneg
    {y : ℝ → ℝ} {ℓ κ : ℝ} (hy : ContDiff ℝ 2 y) (hℓ : 0 ≤ ℓ) (hκ : 0 ≤ κ)
    (hsol : ∀ x ∈ Set.Icc 0 ℓ, iteratedDeriv 2 y x = κ * y x)
    (hy0 : y 0 = 0) (hyℓ : y ℓ = 0) :
    ∀ x ∈ Set.Icc 0 ℓ, y x = 0 := by
  rcases eq_or_lt_of_le hℓ with rfl | hℓ_pos
  · intro x hx
    obtain rfl : x = 0 := le_antisymm hx.2 hx.1
    exact hy0
  · have hy_cont : Continuous y := hy.continuous
    have hy'_cont : Continuous (deriv y) := (hy.deriv' (n := 1)).continuous
    have hy''_cont : Continuous (iteratedDeriv 2 y) := by
      have hy''_smooth : ContDiff ℝ 0 (iteratedDeriv 2 y) := by
        rw [show iteratedDeriv 2 y = deriv (deriv y) from by
          ext t; rw [iteratedDeriv_succ, iteratedDeriv_one]]
        exact (hy.deriv' (n := 1)).deriv' (n := 0)
      exact hy''_smooth.continuous
    have hF_deriv : ∀ x : ℝ,
        HasDerivAt (fun t : ℝ ↦ y t * deriv y t)
          (deriv y x ^ 2 + y x * iteratedDeriv 2 y x) x := by
      intro x
      obtain ⟨hd1, hd2⟩ := hasDerivAt_of_contDiffAt_two hy.contDiffAt
      convert hd1.mul hd2 using 1
      ring
    have hF_int : IntervalIntegrable
        (fun x : ℝ ↦ deriv y x ^ 2 + y x * iteratedDeriv 2 y x) MeasureTheory.volume 0 ℓ :=
      ((hy'_cont.pow 2).add (hy_cont.mul hy''_cont)).intervalIntegrable 0 ℓ
    have hftc : (∫ x in (0 : ℝ)..ℓ, (deriv y x ^ 2 + y x * iteratedDeriv 2 y x)) = 0 := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hF_deriv x) hF_int,
        hyℓ, hy0, zero_mul, zero_mul, sub_zero]
    have hcongr : (∫ x in (0 : ℝ)..ℓ, (deriv y x ^ 2 + y x * iteratedDeriv 2 y x)) =
        ∫ x in (0 : ℝ)..ℓ, (deriv y x ^ 2 + κ * y x ^ 2) := by
      refine intervalIntegral.integral_congr fun x hx ↦ ?_
      rw [Set.uIcc_of_le hℓ_pos.le] at hx
      rw [hsol x hx]
      ring
    have hy'sq_int : IntervalIntegrable (fun x : ℝ ↦ deriv y x ^ 2) MeasureTheory.volume 0 ℓ :=
      (hy'_cont.pow 2).intervalIntegrable 0 ℓ
    have hysq_int : IntervalIntegrable (fun x : ℝ ↦ κ * y x ^ 2) MeasureTheory.volume 0 ℓ :=
      (continuous_const.mul (hy_cont.pow 2)).intervalIntegrable 0 ℓ
    have hsum_zero : (∫ x in (0 : ℝ)..ℓ, deriv y x ^ 2) +
        κ * (∫ x in (0 : ℝ)..ℓ, y x ^ 2) = 0 := by
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add hy'sq_int hysq_int,
        ← hcongr, hftc]
    have h1_nonneg : 0 ≤ ∫ x in (0 : ℝ)..ℓ, deriv y x ^ 2 :=
      intervalIntegral.integral_nonneg hℓ_pos.le fun x _ ↦ sq_nonneg _
    have h2_nonneg : 0 ≤ κ * ∫ x in (0 : ℝ)..ℓ, y x ^ 2 :=
      mul_nonneg hκ (intervalIntegral.integral_nonneg hℓ_pos.le fun x _ ↦ sq_nonneg _)
    have hy'sq_zero : (∫ x in (0 : ℝ)..ℓ, deriv y x ^ 2) = 0 := by linarith
    have hae_zero :
        (fun x : ℝ ↦ deriv y x ^ 2) =ᵐ[MeasureTheory.volume.restrict (Set.Ioc 0 ℓ)] 0 :=
      (intervalIntegral.integral_eq_zero_iff_of_le_of_nonneg_ae hℓ_pos.le
        (Filter.Eventually.of_forall fun x ↦ sq_nonneg _) hy'sq_int).mp hy'sq_zero
    have hae_Ioo :
        (fun x : ℝ ↦ deriv y x ^ 2) =ᵐ[MeasureTheory.volume.restrict (Set.Ioo 0 ℓ)] 0 :=
      MeasureTheory.ae_restrict_of_ae_restrict_of_subset Set.Ioo_subset_Ioc_self hae_zero
    have hIoo_sq : Set.EqOn (fun x : ℝ ↦ deriv y x ^ 2) 0 (Set.Ioo 0 ℓ) :=
      MeasureTheory.Measure.eqOn_open_of_ae_eq hae_Ioo isOpen_Ioo (hy'_cont.pow 2).continuousOn
        continuousOn_const
    have hIoo_zero : Set.EqOn (deriv y) 0 (Set.Ioo 0 ℓ) :=
      fun x hx ↦ sq_eq_zero_iff.mp (hIoo_sq hx)
    have hIcc_zero : Set.EqOn (deriv y) 0 (Set.Icc 0 ℓ) :=
      hIoo_zero.of_subset_closure hy'_cont.continuousOn continuousOn_const
        Set.Ioo_subset_Icc_self (closure_Ioo hℓ_pos.ne).ge
    have hy'0 : deriv y 0 = 0 := hIcc_zero ⟨le_rfl, hℓ_pos.le⟩
    have hadv : ∀ x ∈ Set.Icc 0 ℓ, advDiffOp1D 1 0 (-κ) y x = 0 := by
      intro x hx
      rw [advDiffOp1D_apply, hsol x hx]
      ring
    exact eq_zero_of_advDiffOp1D_eq_zero_at zero_lt_one ⟨le_rfl, hℓ_pos.le⟩ hy hadv hy0 hy'0

/-! ### Global $C^2$ ODE IVP Existence and Open-Interval Extensions -/

private lemma hasDerivAt_sub_const_comp {f : ℝ → ℝ} {v x₀ x : ℝ}
    (hf : HasDerivAt f v (x - x₀)) :
    HasDerivAt (fun t : ℝ ↦ f (t - x₀)) v x := by
  have h : HasDerivAt (fun t : ℝ ↦ f (t - x₀)) (v * 1) x :=
    hf.comp x ((hasDerivAt_id' x).sub_const x₀)
  exact h.congr_deriv (mul_one v)

private lemma exists_contDiff_neg_iteratedDeriv_two_eq_mul_ivp (μ ψ₀ ψ₁ : ℝ) :
    ∃ ψ : ℝ → ℝ, ContDiff ℝ 2 ψ ∧ ψ 0 = ψ₀ ∧ deriv ψ 0 = ψ₁ ∧
      ∀ t : ℝ, -iteratedDeriv 2 ψ t = μ * ψ t := by
  rcases lt_trichotomy μ 0 with hμ_neg | rfl | hμ_pos
  · let ω : ℝ := Real.sqrt (-μ)
    have hω : 0 < ω := Real.sqrt_pos.mpr (neg_pos.mpr hμ_neg)
    have hω_sq : ω ^ 2 = -μ := Real.sq_sqrt (neg_pos.mpr hμ_neg).le
    let a₁ : ℝ := (ψ₀ + ψ₁ / ω) / 2
    let a₂ : ℝ := (ψ₀ - ψ₁ / ω) / 2
    let ψ : ℝ → ℝ := fun t ↦ a₁ * Real.exp (ω * t) + a₂ * Real.exp (-(ω * t))
    have hsmooth : ContDiff ℝ 2 ψ :=
      (contDiff_const.mul (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id))).add
        (contDiff_const.mul (Real.contDiff_exp.comp
          ((contDiff_const.mul contDiff_id).neg)))
    have hexp_neg : ∀ t : ℝ,
        HasDerivAt (fun s : ℝ ↦ Real.exp (-(ω * s)))
          (-ω * Real.exp (-(ω * t))) t := fun t ↦ by
      have hlin : HasDerivAt (fun s : ℝ ↦ -(ω * s)) (-ω) t := by
        convert ((hasDerivAt_id' t).const_mul ω).neg using 1
        ring
      simpa only [mul_comm (Real.exp _)] using hlin.exp
    have hd1 : ∀ t : ℝ, HasDerivAt ψ
        (a₁ * ω * Real.exp (ω * t) - a₂ * ω * Real.exp (-(ω * t))) t := fun t ↦ by
      convert ((hasDerivAt_rexp_mul ω t).const_mul a₁).add
        ((hexp_neg t).const_mul a₂) using 1
      ring
    have hψ0 : ψ 0 = ψ₀ := by
      simp only [ψ, mul_zero, neg_zero, Real.exp_zero, mul_one, a₁, a₂]
      ring
    have hψ'0 : deriv ψ 0 = ψ₁ := by
      rw [(hd1 0).deriv]
      simp only [mul_zero, neg_zero, Real.exp_zero, mul_one, a₁, a₂]
      field_simp [hω.ne']
      ring
    have hode : ∀ t : ℝ, -iteratedDeriv 2 ψ t = μ * ψ t := fun t ↦ by
      rw [iteratedDeriv_succ, iteratedDeriv_one,
        show deriv ψ = fun s : ℝ ↦
          a₁ * ω * Real.exp (ω * s) - a₂ * ω * Real.exp (-(ω * s)) from
          funext fun s ↦ (hd1 s).deriv]
      have hd2 : HasDerivAt
          (fun s : ℝ ↦ a₁ * ω * Real.exp (ω * s) - a₂ * ω * Real.exp (-(ω * s)))
          (ω ^ 2 * ψ t) t := by
        convert ((hasDerivAt_rexp_mul ω t).const_mul (a₁ * ω)).sub
          ((hexp_neg t).const_mul (a₂ * ω)) using 1
        dsimp only [ψ]
        ring
      rw [hd2.deriv, hω_sq]
      ring
    exact ⟨ψ, hsmooth, hψ0, hψ'0, hode⟩
  · refine ⟨fun t ↦ ψ₀ + ψ₁ * t,
      contDiff_const.add (contDiff_const.mul contDiff_id),
      by simp, ?_, fun t ↦ ?_⟩
    · have hd : HasDerivAt (fun t : ℝ ↦ ψ₀ + ψ₁ * t) ψ₁ 0 := by
        convert (hasDerivAt_const (0 : ℝ) ψ₀).add ((hasDerivAt_id' (0 : ℝ)).const_mul ψ₁) using 1
        ring
      exact hd.deriv
    · rw [iteratedDeriv_succ, iteratedDeriv_one]
      have hd : deriv (fun s : ℝ ↦ ψ₀ + ψ₁ * s) = fun _ : ℝ ↦ ψ₁ := funext fun s ↦ by
        have h : HasDerivAt (fun u : ℝ ↦ ψ₀ + ψ₁ * u) ψ₁ s := by
          convert (hasDerivAt_const s ψ₀).add ((hasDerivAt_id' s).const_mul ψ₁) using 1
          ring
        exact h.deriv
      rw [hd]
      simp
  · let ω : ℝ := Real.sqrt μ
    have hω : 0 < ω := Real.sqrt_pos.mpr hμ_pos
    have hω_sq : ω ^ 2 = μ := Real.sq_sqrt hμ_pos.le
    let ψ : ℝ → ℝ := fun t ↦ ψ₀ * Real.cos (ω * t) + (ψ₁ / ω) * Real.sin (ω * t)
    have hsmooth : ContDiff ℝ 2 ψ :=
      (contDiff_const.mul (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id))).add
        (contDiff_const.mul (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)))
    have hsin : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ Real.sin (ω * s)) (ω * Real.cos (ω * t)) t :=
      fun t ↦ by
        simpa only [mul_one, mul_comm (Real.cos _)] using ((hasDerivAt_id' t).const_mul ω).sin
    have hcos : ∀ t : ℝ,
        HasDerivAt (fun s : ℝ ↦ Real.cos (ω * s)) (-(ω * Real.sin (ω * t))) t := fun t ↦ by
      convert ((hasDerivAt_id' t).const_mul ω).cos using 1
      simp only [mul_one]
      ring
    have hd1 : ∀ t : ℝ, HasDerivAt ψ
        (ψ₁ * Real.cos (ω * t) - ψ₀ * ω * Real.sin (ω * t)) t := fun t ↦ by
      convert ((hcos t).const_mul ψ₀).add ((hsin t).const_mul (ψ₁ / ω)) using 1
      field_simp [hω.ne']
      ring
    have hψ0 : ψ 0 = ψ₀ := by simp [ψ]
    have hψ'0 : deriv ψ 0 = ψ₁ := by
      rw [(hd1 0).deriv]
      simp
    have hode : ∀ t : ℝ, -iteratedDeriv 2 ψ t = μ * ψ t := fun t ↦ by
      rw [iteratedDeriv_succ, iteratedDeriv_one,
        show deriv ψ = fun s : ℝ ↦ ψ₁ * Real.cos (ω * s) - ψ₀ * ω * Real.sin (ω * s) from
          funext fun s ↦ (hd1 s).deriv]
      have hd2 : HasDerivAt
          (fun s : ℝ ↦ ψ₁ * Real.cos (ω * s) - ψ₀ * ω * Real.sin (ω * s))
          (-(ω ^ 2 * ψ t)) t := by
        convert ((hcos t).const_mul ψ₁).sub ((hsin t).const_mul (ψ₀ * ω)) using 1
        dsimp only [ψ]
        field_simp [hω.ne']
        ring
      rw [hd2.deriv, ← hω_sq]
      ring
    exact ⟨ψ, hsmooth, hψ0, hψ'0, hode⟩

/-- Global $C^2$ existence for initial value problems of `advDiffOp1D d b c g = 0` when
$d \neq 0$. -/
theorem exists_contDiff_advDiffOp1D_eq_zero_ivp
    {d b c : ℝ} (hd : d ≠ 0) (x₀ u₀ v₀ : ℝ) :
    ∃ g : ℝ → ℝ, ContDiff ℝ 2 g ∧ g x₀ = u₀ ∧ deriv g x₀ = v₀ ∧
      ∀ x : ℝ, advDiffOp1D d b c g x = 0 := by
  let μ : ℝ := c / d - b ^ 2 / (4 * d ^ 2)
  let ψ₀ : ℝ := u₀
  let ψ₁ : ℝ := v₀ + (b / (2 * d)) * u₀
  obtain ⟨ψ, hψ_smooth, hψ0, hψ'0, hψ_ode⟩ :=
    exists_contDiff_neg_iteratedDeriv_two_eq_mul_ivp μ ψ₀ ψ₁
  let g : ℝ → ℝ := fun x ↦ Real.exp (-(b * (x - x₀) / (2 * d))) * ψ (x - x₀)
  have hg_smooth : ContDiff ℝ 2 g :=
    (Real.contDiff_exp.comp
      ((contDiff_const.mul (contDiff_id.sub contDiff_const)).div_const (2 * d)).neg).mul
      (hψ_smooth.comp (contDiff_id.sub contDiff_const))
  have hg_x₀ : g x₀ = u₀ := by simp [g, sub_self, hψ0, ψ₀]
  have hg'_x₀ : deriv g x₀ = v₀ := by
    have hexp_d : HasDerivAt (fun t : ℝ ↦ Real.exp (-(b * (t - x₀) / (2 * d))))
        (-(b / (2 * d))) x₀ := by
      have hlin : HasDerivAt (fun t : ℝ ↦ -(b * (t - x₀) / (2 * d))) (-(b / (2 * d))) x₀ := by
        have hid : HasDerivAt (fun t : ℝ ↦ t - x₀) 1 x₀ := (hasDerivAt_id' x₀).sub_const x₀
        convert ((hid.const_mul b).div_const (2 * d)).neg using 1
        ring
      convert hlin.exp using 1
      simp [sub_self]
    have hψ_d0 : HasDerivAt (fun t : ℝ ↦ ψ (t - x₀)) ψ₁ x₀ := by
      have hd0 : HasDerivAt ψ ψ₁ (x₀ - x₀) := by
        rw [sub_self, ← hψ'0]
        exact (hψ_smooth.differentiable (by norm_num) 0).hasDerivAt
      exact hasDerivAt_sub_const_comp hd0
    have hgd := hexp_d.fun_mul hψ_d0
    simp only [sub_self, mul_zero, zero_div, neg_zero, Real.exp_zero, one_mul] at hgd
    rw [hgd.deriv, hψ0]
    dsimp only [ψ₀, ψ₁]
    ring
  have hgauge_eq : liouvilleGauge d b g = fun x ↦ Real.exp (b * x₀ / (2 * d)) * ψ (x - x₀) := by
    ext x
    rw [liouvilleGauge_apply]
    dsimp only [g]
    rw [← mul_assoc, ← Real.exp_add]
    congr 2
    field_simp [hd]
    ring
  have hg_ode : ∀ x : ℝ, advDiffOp1D d b c g x = 0 := by
    intro x
    have hred := (advDiffOp1D_eq_zero_iff_liouvilleGauge (d := d) (b := b) (lam := c) hd
      (hg_smooth.contDiffAt (x := x))).mpr
    have hid2 : iteratedDeriv 2 (liouvilleGauge d b g) x =
        Real.exp (b * x₀ / (2 * d)) * iteratedDeriv 2 ψ (x - x₀) := by
      rw [hgauge_eq]
      have hsub_d1 : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ Real.exp (b * x₀ / (2 * d)) * ψ (s - x₀))
          (Real.exp (b * x₀ / (2 * d)) * deriv ψ (t - x₀)) t := fun t ↦
        (hasDerivAt_sub_const_comp
          (hψ_smooth.differentiable (by norm_num) (t - x₀)).hasDerivAt).const_mul _
      rw [iteratedDeriv_succ, iteratedDeriv_one,
        show deriv (fun s : ℝ ↦ Real.exp (b * x₀ / (2 * d)) * ψ (s - x₀)) =
          fun t : ℝ ↦ Real.exp (b * x₀ / (2 * d)) * deriv ψ (t - x₀) from
          funext fun t ↦ (hsub_d1 t).deriv]
      have hψ'_d : HasDerivAt (fun t : ℝ ↦ Real.exp (b * x₀ / (2 * d)) * deriv ψ (t - x₀))
          (Real.exp (b * x₀ / (2 * d)) * iteratedDeriv 2 ψ (x - x₀)) x := by
        have hd2 := (hasDerivAt_of_contDiffAt_two (hψ_smooth.contDiffAt (x := x - x₀))).2
        exact (hasDerivAt_sub_const_comp hd2).const_mul _
      exact hψ'_d.deriv
    have hgauge_rhs : -iteratedDeriv 2 (liouvilleGauge d b g) x =
        (c / d - b ^ 2 / (4 * d ^ 2)) * liouvilleGauge d b g x := by
      rw [hid2, hgauge_eq]
      calc
        -(Real.exp (b * x₀ / (2 * d)) * iteratedDeriv 2 ψ (x - x₀))
            = Real.exp (b * x₀ / (2 * d)) * (-iteratedDeriv 2 ψ (x - x₀)) := by ring
        _ = Real.exp (b * x₀ / (2 * d)) * (μ * ψ (x - x₀)) := by rw [hψ_ode (x - x₀)]
        _ = (c / d - b ^ 2 / (4 * d ^ 2)) * (Real.exp (b * x₀ / (2 * d)) * ψ (x - x₀)) := by
            dsimp only [μ]; ring
    have hL := hred hgauge_rhs
    rw [advDiffOp1D_apply]
    linarith
  exact ⟨g, hg_smooth, hg_x₀, hg'_x₀, hg_ode⟩

/-- Extending a solution of `advDiffOp1D d b c φ = 0` on an open interval `(a, u)` (`d ≠ 0`) that
is continuous on `[a, u]` and `ContDiffOn ℝ 2` on `(a, u)` to a global `ContDiff ℝ 2` solution on
`ℝ` agreeing with `φ` on `[a, u]`. -/
theorem exists_contDiff_eqOn_Icc_of_advDiffOp1D_eq_zero_Ioo
    {d b c a u : ℝ} (hd : d ≠ 0) (hau : a < u) {φ : ℝ → ℝ}
    (hcont : ContinuousOn φ (Set.Icc a u))
    (hsmooth : ContDiffOn ℝ 2 φ (Set.Ioo a u))
    (hsol : ∀ x ∈ Set.Ioo a u, advDiffOp1D d b c φ x = 0) :
    ∃ g : ℝ → ℝ, ContDiff ℝ 2 g ∧ Set.EqOn φ g (Set.Icc a u) ∧
      ∀ x : ℝ, advDiffOp1D d b c g x = 0 := by
  let x₀ : ℝ := (a + u) / 2
  have hx₀ : x₀ ∈ Set.Ioo a u := by dsimp only [x₀]; exact ⟨by linarith, by linarith⟩
  obtain ⟨g, hg_smooth, hg_x₀, hg'_x₀, hg_ode⟩ :=
    exists_contDiff_advDiffOp1D_eq_zero_ivp hd x₀ (φ x₀) (deriv φ x₀)
  let y : ℝ → ℝ := fun x ↦ φ x - g x
  have hy_smooth : ContDiffOn ℝ 2 y (Set.Ioo a u) := hsmooth.sub hg_smooth.contDiffOn
  have hy_x₀ : y x₀ = 0 := sub_eq_zero.mpr hg_x₀.symm
  have hy'_x₀ : deriv y x₀ = 0 := by
    have hdφ : DifferentiableAt ℝ φ x₀ :=
      (hsmooth.contDiffAt (isOpen_Ioo.mem_nhds hx₀)).differentiableAt (by norm_num)
    have hdg : DifferentiableAt ℝ g x₀ := hg_smooth.differentiable (by norm_num) x₀
    have hdy : HasDerivAt y (deriv φ x₀ - deriv g x₀) x₀ := hdφ.hasDerivAt.sub hdg.hasDerivAt
    rw [hdy.deriv, hg'_x₀, sub_self]
  have hy_sol : ∀ r ∈ Set.Ioo a u, advDiffOp1D d b c y r = 0 := by
    intro r hr
    have hrφ : ContDiffAt ℝ 2 φ r := hsmooth.contDiffAt (isOpen_Ioo.mem_nhds hr)
    have hrg : ContDiffAt ℝ 2 g r := hg_smooth.contDiffAt
    change advDiffOp1D d b c (φ - g) r = 0
    rw [advDiffOp1D_fun_sub d b c hrφ hrg, hsol r hr, hg_ode r, sub_zero]
  have hIoo_eq : Set.EqOn φ g (Set.Ioo a u) := by
    intro r hr
    let p : ℝ := min r x₀
    let q : ℝ := max r x₀
    have hpq_sub : Set.Icc p q ⊆ Set.Ioo a u := fun t ht ↦
      ⟨lt_of_lt_of_le (lt_min hr.1 hx₀.1) ht.1, lt_of_le_of_lt ht.2 (max_lt hr.2 hx₀.2)⟩
    have hx₀_pq : x₀ ∈ Set.Icc p q := ⟨min_le_right _ _, le_max_right _ _⟩
    have hr_pq : r ∈ Set.Icc p q := ⟨min_le_left _ _, le_max_left _ _⟩
    have hy_r : y r = 0 := by
      rcases lt_or_gt_of_ne hd with hd_neg | hd_pos
      · have hy_sol' : ∀ t ∈ Set.Icc p q, advDiffOp1D (-d) (-b) (-c) y t = 0 := by
          intro t ht
          have hL := hy_sol t (hpq_sub ht)
          rw [advDiffOp1D_apply] at hL ⊢
          linarith
        exact eq_zero_of_advDiffOp1D_eq_zero_at_on (neg_pos.mpr hd_neg) isOpen_Ioo hpq_sub hx₀_pq
          hy_smooth hy_sol' hy_x₀ hy'_x₀ r hr_pq
      · exact eq_zero_of_advDiffOp1D_eq_zero_at_on hd_pos isOpen_Ioo hpq_sub hx₀_pq
          hy_smooth (fun t ht ↦ hy_sol t (hpq_sub ht)) hy_x₀ hy'_x₀ r hr_pq
    exact sub_eq_zero.mp hy_r
  have hIcc_eq : Set.EqOn φ g (Set.Icc a u) :=
    hIoo_eq.of_subset_closure hcont hg_smooth.continuous.continuousOn
      Set.Ioo_subset_Icc_self (closure_Ioo hau.ne).ge
  exact ⟨g, hg_smooth, hIcc_eq, hg_ode⟩

/-- Extending a first-order zero-diffusion solution `b * φ' + c * φ = 0` (`b ≠ 0`) on `(a, u)`
that is continuous on `[a, u]` and `ContDiffOn ℝ 1` on `(a, u)` to a global `ContDiff ℝ 2`
exponential solution on `ℝ` agreeing with `φ` on `[a, u]`. -/
theorem exists_contDiff_eqOn_Icc_of_zero_diff_ode_Ioo
    {b c a u : ℝ} (hb : b ≠ 0) (hau : a < u) {φ : ℝ → ℝ}
    (hcont : ContinuousOn φ (Set.Icc a u))
    (hsmooth : ContDiffOn ℝ 1 φ (Set.Ioo a u))
    (hsol : ∀ x ∈ Set.Ioo a u, b * deriv φ x + c * φ x = 0) :
    ∃ g : ℝ → ℝ, ContDiff ℝ 2 g ∧ Set.EqOn φ g (Set.Icc a u) ∧
      ∀ x : ℝ, b * deriv g x + c * g x = 0 := by
  let x₀ : ℝ := (a + u) / 2
  have hx₀ : x₀ ∈ Set.Ioo a u := by dsimp only [x₀]; exact ⟨by linarith, by linarith⟩
  let g : ℝ → ℝ := fun x ↦ φ x₀ * Real.exp (-(c / b) * (x - x₀))
  have hg_smooth : ContDiff ℝ 2 g :=
    contDiff_const.mul
      (Real.contDiff_exp.comp (contDiff_const.mul (contDiff_id.sub contDiff_const)))
  have hg_d : ∀ x : ℝ,
      HasDerivAt g (-(c / b) * (φ x₀ * Real.exp (-(c / b) * (x - x₀)))) x := by
    intro x
    have hlin : HasDerivAt (fun t : ℝ ↦ -(c / b) * (t - x₀)) (-(c / b)) x := by
      simpa only [mul_one] using ((hasDerivAt_id' x).sub_const x₀).const_mul (-(c / b))
    convert (hlin.exp.const_mul (φ x₀)) using 1
    ring
  have hg_ode : ∀ x : ℝ, b * deriv g x + c * g x = 0 := by
    intro x
    rw [(hg_d x).deriv]
    dsimp only [g]
    field_simp [hb]
    ring
  let F : ℝ → ℝ := fun t ↦ Real.exp ((c / b) * t) * φ t
  have hF_deriv : ∀ t ∈ Set.Ioo a u, HasDerivAt F 0 t := by
    intro t ht
    have hdφ : DifferentiableAt ℝ φ t :=
      (hsmooth.contDiffAt (isOpen_Ioo.mem_nhds ht)).differentiableAt one_ne_zero
    have hprod := (hasDerivAt_rexp_mul (c / b) t).fun_mul hdφ.hasDerivAt
    have hzero : (c / b) * Real.exp ((c / b) * t) * φ t +
        Real.exp ((c / b) * t) * deriv φ t = 0 := by
      have hode := hsol t ht
      calc
        (c / b) * Real.exp ((c / b) * t) * φ t + Real.exp ((c / b) * t) * deriv φ t
            = (Real.exp ((c / b) * t) / b) * (b * deriv φ t + c * φ t) := by
              field_simp [hb]; ring
        _ = 0 := by rw [hode, mul_zero]
    exact hzero ▸ hprod
  have hIoo_eq : Set.EqOn φ g (Set.Ioo a u) := by
    intro r hr
    let p : ℝ := min r x₀
    let q : ℝ := max r x₀
    have hpq_sub : Set.Icc p q ⊆ Set.Ioo a u := fun t ht ↦
      ⟨lt_of_lt_of_le (lt_min hr.1 hx₀.1) ht.1, lt_of_le_of_lt ht.2 (max_lt hr.2 hx₀.2)⟩
    have hFr : F r = F x₀ := eq_of_hasDerivAt_zero_on_Icc
      (fun t ht ↦ hF_deriv t (hpq_sub ht)) ⟨min_le_left _ _, le_max_left _ _⟩
      ⟨min_le_right _ _, le_max_right _ _⟩
    have hmul_r : Real.exp ((c / b) * r) * φ r = Real.exp ((c / b) * r) * g r := by
      dsimp only [F] at hFr
      dsimp only [g]
      rw [hFr]
      have hcomb : Real.exp ((c / b) * r) * Real.exp (-(c / b) * (r - x₀)) =
          Real.exp ((c / b) * x₀) := by
        rw [← Real.exp_add]
        congr 1
        ring
      calc
        Real.exp ((c / b) * x₀) * φ x₀
            = (Real.exp ((c / b) * r) * Real.exp (-(c / b) * (r - x₀))) * φ x₀ := by rw [hcomb]
        _ = Real.exp ((c / b) * r) * (φ x₀ * Real.exp (-(c / b) * (r - x₀))) := by ring
    exact mul_left_cancel₀ (Real.exp_ne_zero _) hmul_r
  have hIcc_eq : Set.EqOn φ g (Set.Icc a u) :=
    hIoo_eq.of_subset_closure hcont hg_smooth.continuous.continuousOn
      Set.Ioo_subset_Icc_self (closure_Ioo hau.ne).ge
  exact ⟨g, hg_smooth, hIcc_eq, hg_ode⟩

/-! ### Wronskian Simplicity Theorem (via `TauCeti.scalarWronskian`) -/

/-- Abel's differential identity for `advDiffOp1D` via `TauCeti.scalarWronskian`: for $d \neq 0$
and $\varphi_1, \varphi_2$ twice differentiable at $x$,
$\frac{\mathrm{d}}{\mathrm{d}x}\bigl(\mathrm{e}^{bx/d}\,
W(\varphi_1, \varphi_2)(x)\bigr) = \frac{\mathrm{e}^{bx/d}}{d}\bigl(
\varphi_1(x)(L_{d,b,c}\varphi_2)(x) - \varphi_2(x)(L_{d,b,c}\varphi_1)(x)\bigr)$. -/
theorem hasDerivAt_exp_mul_scalarWronskian {d b c : ℝ} (hd : d ≠ 0)
    {φ₁ φ₂ : ℝ → ℝ} {x : ℝ} (hφ₁ : ContDiffAt ℝ 2 φ₁ x) (hφ₂ : ContDiffAt ℝ 2 φ₂ x) :
    HasDerivAt
      (fun t : ℝ ↦ Real.exp (b * t / d) *
        TauCeti.scalarWronskian φ₁ (deriv φ₁) φ₂ (deriv φ₂) t)
      ((Real.exp (b * x / d) / d) *
        (φ₁ x * advDiffOp1D d b c φ₂ x - φ₂ x * advDiffOp1D d b c φ₁ x)) x := by
  obtain ⟨hd₁, hd₁'⟩ := hasDerivAt_of_contDiffAt_two hφ₁
  obtain ⟨hd₂, hd₂'⟩ := hasDerivAt_of_contDiffAt_two hφ₂
  have hw : HasDerivAt (TauCeti.scalarWronskian φ₁ (deriv φ₁) φ₂ (deriv φ₂))
      (φ₁ x * iteratedDeriv 2 φ₂ x - iteratedDeriv 2 φ₁ x * φ₂ x) x := by
    rw [TauCeti.scalarWronskian_def]
    convert (hd₁.mul hd₂').sub (hd₁'.mul hd₂) using 1
    ring
  have hexp : HasDerivAt (fun t : ℝ ↦ Real.exp (b * t / d))
      ((b / d) * Real.exp (b * x / d)) x := by
    convert hasDerivAt_rexp_mul (b / d) x using 3 <;> ring
  convert hexp.mul hw using 1
  simp only [TauCeti.scalarWronskian_apply, advDiffOp1D_apply]
  field_simp [hd]
  ring

/-- Vanishing of `TauCeti.scalarWronskian φ₁ (deriv φ₁) φ₂ (deriv φ₂)` propagates across `[0, ℓ]`
for any two `ContDiff ℝ 2` solutions of `advDiffOp1D d b c φ = 0` with `d > 0`. -/
theorem scalarWronskian_eq_zero_of_advDiffOp1D_eq_zero
    {d b c ℓ : ℝ} (hd : 0 < d) {φ₁ φ₂ : ℝ → ℝ}
    (hφ₁ : ContDiff ℝ 2 φ₁) (hφ₂ : ContDiff ℝ 2 φ₂)
    (hsol₁ : ∀ x ∈ Set.Icc 0 ℓ, advDiffOp1D d b c φ₁ x = 0)
    (hsol₂ : ∀ x ∈ Set.Icc 0 ℓ, advDiffOp1D d b c φ₂ x = 0)
    (hx₀ : ∃ x₀ ∈ Set.Icc 0 ℓ,
      TauCeti.scalarWronskian φ₁ (deriv φ₁) φ₂ (deriv φ₂) x₀ = 0) :
    ∀ x ∈ Set.Icc 0 ℓ, TauCeti.scalarWronskian φ₁ (deriv φ₁) φ₂ (deriv φ₂) x = 0 := by
  obtain ⟨x₀, hx₀_mem, hx₀_w⟩ := hx₀
  have hd_ode : ∀ φ : ℝ → ℝ, ContDiff ℝ 2 φ →
      (∀ t ∈ Set.Icc 0 ℓ, advDiffOp1D d b c φ t = 0) →
      ∀ t ∈ Set.Icc 0 ℓ,
        HasDerivWithinAt (deriv φ) (-(b / d / 1) * deriv φ t - (c / d) * φ t) (Set.Icc 0 ℓ) t :=
    fun φ hφ hsol t ht ↦ by
      have hid2 : iteratedDeriv 2 φ t = -(b / d / 1) * deriv φ t - (c / d) * φ t := by
        have hL := hsol t ht
        rw [advDiffOp1D_apply] at hL
        field_simp [hd.ne']
        linarith
      rw [← hid2]
      exact (hasDerivAt_of_contDiffAt_two hφ.contDiffAt).2.hasDerivWithinAt
  intro x hx
  exact (TauCeti.scalarWronskian_eq_zero_iff_of_quasiDeriv Set.ordConnected_Icc
    (p := fun _ ↦ 1) (r := fun _ ↦ b / d) (q := fun _ ↦ c / d)
    (fun _ _ ↦ one_ne_zero) continuousOn_const
    (fun t _ ↦ by
      simpa only [div_one] using
        (hasDerivAt_of_contDiffAt_two hφ₁.contDiffAt).1.hasDerivWithinAt)
    (hd_ode φ₁ hφ₁ hsol₁)
    (fun t _ ↦ by
      simpa only [div_one] using
        (hasDerivAt_of_contDiffAt_two hφ₂.contDiffAt).1.hasDerivWithinAt)
    (hd_ode φ₂ hφ₂ hsol₂) hx₀_mem hx).mpr hx₀_w

/-- Wronskian simplicity on `[0, ℓ]`: if $d > 0$ and $\varphi_1, \varphi_2 \in C^2(\mathbb{R})$
both solve $L_{d,b,c}\varphi_i = 0$ on $[0, \ell]$ with
`TauCeti.scalarWronskian φ₁ (deriv φ₁) φ₂ (deriv φ₂) x₀ = 0` at some $x_0 \in [0, \ell]$ and
$\varphi_1(x_1) \neq 0$ at some $x_1 \in [0, \ell]$, then $\varphi_2(x) = \alpha\,\varphi_1(x)$ on
$[0, \ell]$ for some $\alpha \in \mathbb{R}$. -/
theorem exists_smul_eq_of_advDiffOp1D_eq_zero
    {d b c ℓ : ℝ} (hd : 0 < d) {φ₁ φ₂ : ℝ → ℝ}
    (hφ₁ : ContDiff ℝ 2 φ₁) (hφ₂ : ContDiff ℝ 2 φ₂)
    (hsol₁ : ∀ x ∈ Set.Icc 0 ℓ, advDiffOp1D d b c φ₁ x = 0)
    (hsol₂ : ∀ x ∈ Set.Icc 0 ℓ, advDiffOp1D d b c φ₂ x = 0)
    (hx₀ : ∃ x₀ ∈ Set.Icc 0 ℓ,
      TauCeti.scalarWronskian φ₁ (deriv φ₁) φ₂ (deriv φ₂) x₀ = 0)
    (hx₁ : ∃ x₁ ∈ Set.Icc 0 ℓ, φ₁ x₁ ≠ 0) :
    ∃ α : ℝ, ∀ x ∈ Set.Icc 0 ℓ, φ₂ x = α * φ₁ x := by
  have hw := scalarWronskian_eq_zero_of_advDiffOp1D_eq_zero hd hφ₁ hφ₂ hsol₁ hsol₂ hx₀
  obtain ⟨x₁, hx₁_mem, hx₁_ne⟩ := hx₁
  let α : ℝ := φ₂ x₁ / φ₁ x₁
  let y : ℝ → ℝ := fun x ↦ φ₂ x - α * φ₁ x
  have hαφ₁ : ContDiff ℝ 2 (α • φ₁) := hφ₁.const_smul α
  have hy_smooth : ContDiff ℝ 2 y := hφ₂.sub hαφ₁
  have hy_sol : ∀ x ∈ Set.Icc 0 ℓ, advDiffOp1D d b c y x = 0 := by
    intro x hx
    change advDiffOp1D d b c (φ₂ - α • φ₁) x = 0
    rw [advDiffOp1D_fun_sub d b c hφ₂.contDiffAt hαφ₁.contDiffAt,
      advDiffOp1D_fun_smul d b c α hφ₁.contDiffAt, hsol₂ x hx, hsol₁ x hx, mul_zero, sub_zero]
  have hy_x₁ : y x₁ = 0 := by
    dsimp only [y, α]
    rw [div_mul_cancel₀ _ hx₁_ne, sub_self]
  have hy'_x₁ : deriv y x₁ = 0 := by
    have hd1 := (hφ₁.differentiable (by norm_num) x₁).hasDerivAt
    have hd2 := (hφ₂.differentiable (by norm_num) x₁).hasDerivAt
    have hdy : HasDerivAt y (deriv φ₂ x₁ - α * deriv φ₁ x₁) x₁ :=
      hd2.sub (hd1.const_mul α)
    rw [hdy.deriv]
    have hwx₁ := hw x₁ hx₁_mem
    rw [TauCeti.scalarWronskian_apply] at hwx₁
    dsimp only [α]
    field_simp [hx₁_ne]
    linarith
  have hy_zero := eq_zero_of_advDiffOp1D_eq_zero_at hd hx₁_mem hy_smooth hy_sol hy_x₁ hy'_x₁
  refine ⟨α, fun x hx ↦ sub_eq_zero.mp (hy_zero x hx)⟩

/-! ### Concrete Positive and Sharpness Witnesses -/

/-- Positive benchmark witness for the Liouville gauge reduction:
$\varphi(x) = \mathrm{e}^{-x}\sin(2x)$ satisfies $-\varphi''(x) - 2\varphi'(x) = 5\varphi(x)$ and
$(\mathcal{G}_{1,2}\varphi)(x) = \sin(2x)$ for all $x \in \mathbb{R}$. -/
theorem liouvilleGauge_damped_sine_witness (x : ℝ) :
    -iteratedDeriv 2 (fun t : ℝ ↦ Real.exp (-t) * Real.sin (2 * t)) x -
        2 * deriv (fun t : ℝ ↦ Real.exp (-t) * Real.sin (2 * t)) x =
      5 * (Real.exp (-x) * Real.sin (2 * x)) ∧
    liouvilleGauge 1 2 (fun t : ℝ ↦ Real.exp (-t) * Real.sin (2 * t)) x = Real.sin (2 * x) := by
  let φ : ℝ → ℝ := fun t ↦ Real.exp (-t) * Real.sin (2 * t)
  have hgauge : liouvilleGauge 1 2 φ = fun t : ℝ ↦ Real.sin (2 * t) := by
    ext t
    rw [liouvilleGauge_apply]
    have h1 : (2 : ℝ) * t / (2 * 1) = t := by ring
    rw [h1, ← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
  have hsin_d1 : ∀ t : ℝ,
      HasDerivAt (fun u : ℝ ↦ Real.sin (2 * u)) (2 * Real.cos (2 * t)) t := by
    intro t
    have hlin : HasDerivAt (fun u : ℝ ↦ (2 : ℝ) * u) 2 t := by
      simpa only [mul_one] using (hasDerivAt_id' t).const_mul 2
    simpa only [mul_comm (Real.cos _)] using hlin.sin
  have hsin_d2 : HasDerivAt (fun t : ℝ ↦ 2 * Real.cos (2 * t)) (-4 * Real.sin (2 * x)) x := by
    have hlin : HasDerivAt (fun u : ℝ ↦ (2 : ℝ) * u) 2 x := by
      simpa only [mul_one] using (hasDerivAt_id' x).const_mul 2
    convert hlin.cos.const_mul 2 using 1
    ring
  have hsin_id2 : iteratedDeriv 2 (fun t : ℝ ↦ Real.sin (2 * t)) x = -4 * Real.sin (2 * x) := by
    rw [iteratedDeriv_succ, iteratedDeriv_one,
      show deriv (fun t : ℝ ↦ Real.sin (2 * t)) = fun t : ℝ ↦ 2 * Real.cos (2 * t) from
        funext fun t ↦ (hsin_d1 t).deriv]
    exact hsin_d2.deriv
  have hφ_smooth : ContDiffAt ℝ 2 φ x :=
    ((Real.contDiff_exp.comp contDiff_neg).mul
      (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id))).contDiffAt
  have hred := (advDiffOp1D_eq_zero_iff_liouvilleGauge (d := 1) (b := 2) (lam := 5)
    one_ne_zero hφ_smooth).mpr
  rw [hgauge, hsin_id2] at hred
  have hred_eq : -(-4 * Real.sin (2 * x)) = (5 / 1 - 2 ^ 2 / (4 * 1 ^ 2)) * Real.sin (2 * x) := by
    ring
  refine ⟨?_, congrFun hgauge x⟩
  simpa only [neg_mul, one_mul] using hred hred_eq

/-- Sharpness witness for `eq_zero_of_advDiffOp1D_eq_zero_at`: $\varphi(x) = \sin x$ solves
$L_{1,0,1}\varphi = 0$ on $[0, \pi]$ with $\varphi(0) = 0$, $\varphi'(0) = 1 \neq 0$, and
$\varphi(\pi/2) = 1 \neq 0$, showing that the vanishing-derivative hypothesis $\varphi'(x_0) = 0$
cannot be omitted. -/
theorem not_eq_zero_of_advDiffOp1D_nonzero_ic :
    (∀ x ∈ Set.Icc 0 Real.pi, advDiffOp1D 1 0 1 Real.sin x = 0) ∧
      Real.sin 0 = 0 ∧ deriv Real.sin 0 = 1 ∧
      Real.sin (Real.pi / 2) = 1 ∧ ¬ ∀ x ∈ Set.Icc 0 Real.pi, Real.sin x = 0 := by
  have hsin_id2 : ∀ x : ℝ, iteratedDeriv 2 Real.sin x = -Real.sin x := by
    intro x
    rw [iteratedDeriv_succ, iteratedDeriv_one, Real.deriv_sin, Real.deriv_cos]
  have hsol : ∀ x ∈ Set.Icc 0 Real.pi, advDiffOp1D 1 0 1 Real.sin x = 0 := by
    intro x _
    rw [advDiffOp1D_apply, hsin_id2 x]
    ring
  have hd0 : deriv Real.sin 0 = 1 := by simp
  have hpi2 : Real.sin (Real.pi / 2) = 1 := Real.sin_pi_div_two
  have hnot : ¬ ∀ x ∈ Set.Icc 0 Real.pi, Real.sin x = 0 := by
    intro hall
    have hmem : Real.pi / 2 ∈ Set.Icc 0 Real.pi :=
      ⟨div_nonneg Real.pi_pos.le (by norm_num), half_le_self Real.pi_pos.le⟩
    have hval := hall (Real.pi / 2) hmem
    linarith
  exact ⟨hsol, Real.sin_zero, hd0, hpi2, hnot⟩

end SturmLiouville

end

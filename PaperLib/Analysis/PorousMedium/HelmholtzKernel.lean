module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import TauCeti.MeasureTheory.Integral.Exp.Decay

/-!
# One-Dimensional Exponential Green's Kernel for the Helmholtz Operator

Reusable Layer 3 theory for the 1D Helmholtz resolvent `(1 - α ∂_{xx})⁻¹` (`0 < α`) on `ℝ`,
represented as convolution against the two-sided exponential kernel
`expGreenKernel α x = (2 * √α)⁻¹ * exp (-|x| / √α)` (guarded as `0` for `α ≤ 0`).

## Main declarations

- `PorousMedium.expGreenKernel`: the 1D Helmholtz Green's kernel `(1 - α ∂_{xx})⁻¹`, with
  explicit API (`expGreenKernel_def`, `expGreenKernel_of_pos`, `expGreenKernel_of_nonpos`,
  `expGreenKernel_nonneg`, `expGreenKernel_pos`, `expGreenKernel_neg`, `expGreenKernel_le`,
  `continuous_expGreenKernel`, `integrable_expGreenKernel`, `integral_expGreenKernel`).
- `PorousMedium.expGreenConv`: convolution `∫ y, expGreenKernel α (x - y) * g y` against
  `expGreenKernel α`, with `L¹` integrability, comparison monotonicity (`expGreenConv_mono`),
  pointwise `L^∞` / interval preservation (`expGreenConv_le_const`, `const_le_expGreenConv`,
  `abs_expGreenConv_le`), Young's `L¹` contraction (`integral_abs_expGreenConv_le`), mass
  conservation (`integral_expGreenConv`), linearity, and translation equivariance.
- `PorousMedium.integral_expGreenKernel_mul_helmholtz` and
  `PorousMedium.integral_expGreenConv_mul_helmholtz`: distributional Helmholtz inversion
  `(1 - α ∂_{xx}) (expGreenConv α g) = g` against compactly supported `C^∞` test functions.
- Witnesses: `PorousMedium.expGreenKernel_one_zero`,
  `PorousMedium.not_integral_expGreenKernel_of_nonpos`,
  `PorousMedium.expGreenConv_nonneg_of_nonneg`, and `PorousMedium.expGreenConv_indicator_pos`.

## Source correspondence

- Layer 3 reusable 1D Helmholtz / exponential Green's kernel infrastructure for
  `PaperLib.Analysis.PorousMedium`.

## References

* Louigi Addario-Berry, Erin Beckman, Jessica Lin, *Symmetric cooperative motion in one
  dimension*, arXiv:2204.03689 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter MeasureTheory Metric Real Set intervalIntegral
open scoped ContDiff Topology

noncomputable section

namespace PorousMedium

/-! ### 1. The 1D Exponential Green's Kernel -/

section Kernel

/-- The 1D Helmholtz / exponential Green's kernel `(1 - α ∂_{xx})⁻¹` on `ℝ`, defined for `0 < α`
by `(2 * √α)⁻¹ * exp (-|x| / √α)` and guarded as `0` for `α ≤ 0`. -/
def expGreenKernel (α x : ℝ) : ℝ :=
  if 0 < α then (2 * Real.sqrt α)⁻¹ * Real.exp (-|x| / Real.sqrt α) else 0

theorem expGreenKernel_def (α x : ℝ) :
    expGreenKernel α x =
      if 0 < α then (2 * Real.sqrt α)⁻¹ * Real.exp (-|x| / Real.sqrt α) else 0 := rfl

@[simp, grind =]
theorem expGreenKernel_of_pos {α : ℝ} (hα : 0 < α) (x : ℝ) :
    expGreenKernel α x = (2 * Real.sqrt α)⁻¹ * Real.exp (-|x| / Real.sqrt α) :=
  ite_eq_left_iff.2 fun h ↦ (h hα).elim

@[simp, grind =]
theorem expGreenKernel_of_nonpos {α : ℝ} (hα : α ≤ 0) (x : ℝ) :
    expGreenKernel α x = 0 :=
  ite_eq_right_iff.2 fun h ↦ (not_lt.2 hα h).elim

/-- Nonnegativity of `expGreenKernel`. -/
theorem expGreenKernel_nonneg (α x : ℝ) : 0 ≤ expGreenKernel α x := by
  by_cases hα : 0 < α
  · rw [expGreenKernel_of_pos hα]
    positivity
  · rw [expGreenKernel_of_nonpos (not_lt.1 hα)]

/-- Strict positivity of `expGreenKernel` when `0 < α`. -/
theorem expGreenKernel_pos {α : ℝ} (hα : 0 < α) (x : ℝ) : 0 < expGreenKernel α x := by
  rw [expGreenKernel_of_pos hα]
  have hs : 0 < Real.sqrt α := Real.sqrt_pos.2 hα
  positivity

@[simp]
theorem expGreenKernel_neg (α x : ℝ) : expGreenKernel α (-x) = expGreenKernel α x := by
  by_cases hα : 0 < α
  · rw [expGreenKernel_of_pos hα, expGreenKernel_of_pos hα, abs_neg]
  · rw [expGreenKernel_of_nonpos (not_lt.1 hα), expGreenKernel_of_nonpos (not_lt.1 hα)]

/-- Uniform upper bound `expGreenKernel α x ≤ (2 * √α)⁻¹` for `0 < α`. -/
theorem expGreenKernel_le {α : ℝ} (hα : 0 < α) (x : ℝ) :
    expGreenKernel α x ≤ (2 * Real.sqrt α)⁻¹ := by
  rw [expGreenKernel_of_pos hα]
  have hs : 0 < Real.sqrt α := Real.sqrt_pos.2 hα
  have hexp : Real.exp (-|x| / Real.sqrt α) ≤ 1 :=
    Real.exp_le_one_iff.2 (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (abs_nonneg x)) hs.le)
  exact mul_le_of_le_one_right (by positivity) hexp

/-- Continuity of `expGreenKernel α` on `ℝ`. -/
theorem continuous_expGreenKernel (α : ℝ) : Continuous (expGreenKernel α) := by
  by_cases hα : 0 < α
  · have heq : expGreenKernel α = fun x ↦
        (2 * Real.sqrt α)⁻¹ * Real.exp (-|x| / Real.sqrt α) :=
      funext fun x ↦ expGreenKernel_of_pos hα x
    rw [heq]
    fun_prop
  · have heq : expGreenKernel α = 0 := funext fun x ↦ expGreenKernel_of_nonpos (not_lt.1 hα) x
    rw [heq]
    exact continuous_const

/-- Integrability of `expGreenKernel α` on `ℝ`. -/
theorem integrable_expGreenKernel (α : ℝ) : Integrable (expGreenKernel α) := by
  by_cases hα : 0 < α
  · have hs : 0 < (Real.sqrt α)⁻¹ := inv_pos.2 (Real.sqrt_pos.2 hα)
    have heq : expGreenKernel α = fun x ↦
        (2 * Real.sqrt α)⁻¹ * Real.exp (-((Real.sqrt α)⁻¹ * |x|)) := by
      ext x
      rw [expGreenKernel_of_pos hα, neg_div, div_eq_inv_mul]
    rw [heq]
    exact (TauCeti.integrable_exp_neg_mul_abs hs).const_mul _
  · have heq : expGreenKernel α = 0 := funext fun x ↦ expGreenKernel_of_nonpos (not_lt.1 hα) x
    rw [heq]
    exact integrable_zero ℝ ℝ volume

/-- Total mass normalization `∫ x, expGreenKernel α x = 1` for `0 < α`. -/
theorem integral_expGreenKernel {α : ℝ} (hα : 0 < α) :
    ∫ x, expGreenKernel α x = 1 := by
  have hs : 0 < Real.sqrt α := Real.sqrt_pos.2 hα
  have hsi : 0 < (Real.sqrt α)⁻¹ := inv_pos.2 hs
  have heq : expGreenKernel α = fun x ↦
      (2 * Real.sqrt α)⁻¹ * Real.exp (-((Real.sqrt α)⁻¹ * |x|)) := by
    ext x
    rw [expGreenKernel_of_pos hα, neg_div, div_eq_inv_mul]
  rw [heq, MeasureTheory.integral_const_mul, TauCeti.integral_exp_neg_mul_abs hsi]
  field_simp

/-- Shifted mass normalization `∫ y, expGreenKernel α (x - y) = 1` for `0 < α`. -/
theorem integral_expGreenKernel_sub {α : ℝ} (hα : 0 < α) (x : ℝ) :
    ∫ y, expGreenKernel α (x - y) = 1 := by
  rw [integral_sub_left_eq_self (expGreenKernel α) volume x, integral_expGreenKernel hα]

end Kernel

/-! ### 2. Exponential Green Convolution -/

section Convolution

/-- Convolution with the 1D Helmholtz / exponential Green's kernel `(1 - α ∂_{xx})⁻¹`:
`expGreenConv α g x = ∫ y, expGreenKernel α (x - y) * g y`. -/
def expGreenConv (α : ℝ) (g : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ y, expGreenKernel α (x - y) * g y

theorem expGreenConv_def (α : ℝ) (g : ℝ → ℝ) (x : ℝ) :
    expGreenConv α g x = ∫ y, expGreenKernel α (x - y) * g y := rfl

@[simp, grind =]
theorem expGreenConv_of_nonpos {α : ℝ} (hα : α ≤ 0) (g : ℝ → ℝ) (x : ℝ) :
    expGreenConv α g x = 0 := by
  simp [expGreenConv_def, expGreenKernel_of_nonpos hα]

@[simp, grind =]
theorem expGreenConv_zero (α x : ℝ) : expGreenConv α 0 x = 0 := by
  simp [expGreenConv_def]

/-- Pointwise integrability of `y ↦ expGreenKernel α (x - y) * g y` whenever `g ∈ L¹(ℝ)`. -/
theorem integrable_expGreenKernel_sub_mul (α : ℝ) {g : ℝ → ℝ} (hg : Integrable g) (x : ℝ) :
    Integrable (fun y ↦ expGreenKernel α (x - y) * g y) := by
  by_cases hα : 0 < α
  · have hc : Continuous (fun y ↦ expGreenKernel α (x - y)) :=
      (continuous_expGreenKernel α).comp (continuous_const.sub continuous_id)
    refine hg.bdd_mul (c := (2 * Real.sqrt α)⁻¹) hc.aestronglyMeasurable
      (.of_forall fun y ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (expGreenKernel_nonneg α (x - y))]
    exact expGreenKernel_le hα (x - y)
  · simp [expGreenKernel_of_nonpos (not_lt.1 hα)]

private lemma integrable_prod_expGreenKernel_mul (α : ℝ) {g : ℝ → ℝ} (hg : Integrable g) :
    Integrable (fun p : ℝ × ℝ ↦ expGreenKernel α (p.1 - p.2) * g p.2)
      (volume.prod volume) := by
  have hmeas : AEStronglyMeasurable
      (fun p : ℝ × ℝ ↦ expGreenKernel α (p.1 - p.2) * g p.2) (volume.prod volume) :=
    ((continuous_expGreenKernel α).comp
      (continuous_fst.sub continuous_snd)).aestronglyMeasurable.mul hg.aestronglyMeasurable.comp_snd
  refine (integrable_prod_iff' hmeas).2 ⟨Eventually.of_forall fun y ↦ ?_, ?_⟩
  · exact ((integrable_expGreenKernel α).comp_sub_right y).mul_const (g y)
  · have hnorm : (fun y ↦ ∫ x, ‖expGreenKernel α (x - y) * g y‖) =
        fun y ↦ (∫ x, expGreenKernel α x) * |g y| := by
      ext y
      simp_rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (expGreenKernel_nonneg α _),
        MeasureTheory.integral_mul_const, integral_sub_right_eq_self (expGreenKernel α) y]
    rw [hnorm]
    exact hg.abs.const_mul _

/-- Order-preservation (monotonicity) of `expGreenConv` with respect to a.e. inequalities. -/
theorem expGreenConv_mono (α : ℝ) {g h : ℝ → ℝ} (hg : Integrable g) (hh : Integrable h)
    (hle : g ≤ᵐ[volume] h) (x : ℝ) :
    expGreenConv α g x ≤ expGreenConv α h x := by
  refine integral_mono_ae (integrable_expGreenKernel_sub_mul α hg x)
    (integrable_expGreenKernel_sub_mul α hh x) ?_
  filter_upwards [hle] with y hy
  exact mul_le_mul_of_nonneg_left hy (expGreenKernel_nonneg α (x - y))

/-- Pointwise upper bound preservation: `g ≤ b` a.e. implies `expGreenConv α g x ≤ b`
when `0 < α`. -/
theorem expGreenConv_le_const {α b : ℝ} (hα : 0 < α) {g : ℝ → ℝ} (hg : Integrable g)
    (hle : ∀ᵐ y, g y ≤ b) (x : ℝ) :
    expGreenConv α g x ≤ b := by
  have hconst : Integrable (fun y ↦ expGreenKernel α (x - y) * b) :=
    ((integrable_expGreenKernel α).comp_sub_left x).mul_const b
  have hint : expGreenConv α g x ≤ ∫ y, expGreenKernel α (x - y) * b := by
    refine integral_mono_ae (integrable_expGreenKernel_sub_mul α hg x) hconst ?_
    filter_upwards [hle] with y hy
    exact mul_le_mul_of_nonneg_left hy (expGreenKernel_nonneg α (x - y))
  rwa [MeasureTheory.integral_mul_const, integral_expGreenKernel_sub hα x, one_mul] at hint

/-- Pointwise lower bound preservation: `a ≤ g` a.e. implies `a ≤ expGreenConv α g x`
when `0 < α`. -/
theorem const_le_expGreenConv {α a : ℝ} (hα : 0 < α) {g : ℝ → ℝ} (hg : Integrable g)
    (hle : ∀ᵐ y, a ≤ g y) (x : ℝ) :
    a ≤ expGreenConv α g x := by
  have hconst : Integrable (fun y ↦ expGreenKernel α (x - y) * a) :=
    ((integrable_expGreenKernel α).comp_sub_left x).mul_const a
  have hint : ∫ y, expGreenKernel α (x - y) * a ≤ expGreenConv α g x := by
    refine integral_mono_ae hconst (integrable_expGreenKernel_sub_mul α hg x) ?_
    filter_upwards [hle] with y hy
    exact mul_le_mul_of_nonneg_left hy (expGreenKernel_nonneg α (x - y))
  rwa [MeasureTheory.integral_mul_const, integral_expGreenKernel_sub hα x, one_mul] at hint

/-- Pointwise `L^∞` bound preservation: `|g| ≤ M` a.e. implies `|expGreenConv α g x| ≤ M`
when `0 < α`. -/
theorem abs_expGreenConv_le {α M : ℝ} (hα : 0 < α) {g : ℝ → ℝ} (hg : Integrable g)
    (hbdd : ∀ᵐ y, |g y| ≤ M) (x : ℝ) :
    |expGreenConv α g x| ≤ M :=
  abs_le.2
    ⟨const_le_expGreenConv hα hg (hbdd.mono fun _ hy ↦ (abs_le.1 hy).1) x,
     expGreenConv_le_const hα hg (hbdd.mono fun _ hy ↦ (abs_le.1 hy).2) x⟩

/-- Pointwise domination `|expGreenConv α g x| ≤ expGreenConv α (|g ·|) x`. -/
theorem abs_expGreenConv_le_expGreenConv_abs (α : ℝ) (g : ℝ → ℝ) (x : ℝ) :
    |expGreenConv α g x| ≤ expGreenConv α (fun y ↦ |g y|) x := by
  calc |expGreenConv α g x|
      ≤ ∫ y, ‖expGreenKernel α (x - y) * g y‖ := by
        simpa [expGreenConv_def, Real.norm_eq_abs] using
          MeasureTheory.norm_integral_le_integral_norm (fun y ↦ expGreenKernel α (x - y) * g y)
    _ = expGreenConv α (fun y ↦ |g y|) x := by
        refine MeasureTheory.integral_congr_ae (.of_forall fun y ↦ ?_)
        dsimp only
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (expGreenKernel_nonneg α (x - y))]

/-- `L¹` integrability of `expGreenConv α g` whenever `g ∈ L¹(ℝ)`. -/
theorem integrable_expGreenConv (α : ℝ) {g : ℝ → ℝ} (hg : Integrable g) :
    Integrable (expGreenConv α g) :=
  (integrable_prod_expGreenKernel_mul α hg).integral_prod_left

/-- Conservation of total integral `∫ x, expGreenConv α g x = ∫ x, g x` when `0 < α`. -/
theorem integral_expGreenConv {α : ℝ} (hα : 0 < α) {g : ℝ → ℝ} (hg : Integrable g) :
    ∫ x, expGreenConv α g x = ∫ x, g x := by
  have hprod := integrable_prod_expGreenKernel_mul α hg
  rw [show (∫ x, expGreenConv α g x) = ∫ x, ∫ y, expGreenKernel α (x - y) * g y from rfl,
    integral_integral_swap (f := fun x y ↦ expGreenKernel α (x - y) * g y) hprod]
  refine MeasureTheory.integral_congr_ae (.of_forall fun y ↦ ?_)
  dsimp only
  rw [MeasureTheory.integral_mul_const, integral_sub_right_eq_self (expGreenKernel α) y,
    integral_expGreenKernel hα, one_mul]

/-- Young's `L¹` contraction inequality `∫ x, |expGreenConv α g x| ≤ ∫ x, |g x|`. -/
theorem integral_abs_expGreenConv_le (α : ℝ) {g : ℝ → ℝ} (hg : Integrable g) :
    ∫ x, |expGreenConv α g x| ≤ ∫ x, |g x| := by
  by_cases hα : 0 < α
  · calc ∫ x, |expGreenConv α g x|
        ≤ ∫ x, expGreenConv α (fun y ↦ |g y|) x :=
          integral_mono (integrable_expGreenConv α hg).abs (integrable_expGreenConv α hg.abs)
            (abs_expGreenConv_le_expGreenConv_abs α g)
      _ = ∫ x, |g x| := integral_expGreenConv hα hg.abs
  · simp_rw [expGreenConv_of_nonpos (not_lt.1 hα), abs_zero, integral_zero]
    exact integral_nonneg fun _ ↦ abs_nonneg _

/-- Additivity of `expGreenConv` in the forcing term. -/
theorem expGreenConv_add (α : ℝ) {g h : ℝ → ℝ} (hg : Integrable g) (hh : Integrable h)
    (x : ℝ) :
    expGreenConv α (fun y ↦ g y + h y) x = expGreenConv α g x + expGreenConv α h x := by
  simp_rw [expGreenConv_def, mul_add]
  exact integral_add (integrable_expGreenKernel_sub_mul α hg x)
    (integrable_expGreenKernel_sub_mul α hh x)

/-- Subtractivity of `expGreenConv` in the forcing term. -/
theorem expGreenConv_sub (α : ℝ) {g h : ℝ → ℝ} (hg : Integrable g) (hh : Integrable h)
    (x : ℝ) :
    expGreenConv α (fun y ↦ g y - h y) x = expGreenConv α g x - expGreenConv α h x := by
  simp_rw [expGreenConv_def, mul_sub]
  exact integral_sub (integrable_expGreenKernel_sub_mul α hg x)
    (integrable_expGreenKernel_sub_mul α hh x)

/-- Scalar homogeneity of `expGreenConv`. -/
theorem expGreenConv_smul (α c : ℝ) (g : ℝ → ℝ) (x : ℝ) :
    expGreenConv α (fun y ↦ c * g y) x = c * expGreenConv α g x := by
  simp only [expGreenConv_def]
  rw [← MeasureTheory.integral_const_mul]
  refine MeasureTheory.integral_congr_ae (.of_forall fun y ↦ ?_)
  ring

/-- Translation equivariance of `expGreenConv`. -/
theorem expGreenConv_translate (α : ℝ) (g : ℝ → ℝ) (x h : ℝ) :
    expGreenConv α (fun y ↦ g (y + h)) x = expGreenConv α g (x + h) := by
  rw [expGreenConv_def, ← integral_sub_right_eq_self
    (fun y ↦ expGreenKernel α (x - y) * g (y + h)) h]
  refine MeasureTheory.integral_congr_ae (.of_forall fun y ↦ ?_)
  dsimp only
  rw [sub_add_cancel, show x - (y - h) = x + h - y by ring]

end Convolution

/-! ### 3. Distributional Helmholtz Identity `(1 - α ∂_{xx}) (K_α * g) = g` -/

section HelmholtzDuality

private lemma contDiff_deriv_of_contDiff_infty {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (deriv f) :=
  contDiff_infty.2 fun n ↦
    (contDiff_succ_iff_deriv.1 (contDiff_infty.1 hf (n + 1))).2.2

private lemma deriv_eq_zero_of_compact {f : ℝ → ℝ} {R : ℝ}
    (hsupp : ∀ x, R ≤ |x| → f x = 0) {x : ℝ} (hx : R < |x|) : deriv f x = 0 := by
  have hnhds : f =ᶠ[𝓝 x] 0 := by
    filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds hx] with y hy
    exact hsupp y hy.le
  simpa [deriv_const] using hnhds.deriv_eq

private lemma abs_ge_of_not_mem_Icc {x R : ℝ} (hx : x ∉ Icc (-R) R) : R ≤ |x| := by
  rw [mem_Icc, not_and_or, not_le, not_le] at hx
  rcases hx with h | h
  · exact le_trans (by linarith) (neg_le_abs x)
  · exact le_trans (by linarith) (le_abs_self x)

private lemma intervalIntegral_exp_mul_helmholtz {a b c α : ℝ} (hc : α * c ^ 2 = 1)
    {k ψ : ℝ → ℝ} (hk : Continuous k) (hk_deriv : ∀ x, HasDerivAt k (c * k x) x)
    (hψ : ContDiff ℝ ∞ ψ) :
    ∫ x in a..b, k x * (ψ x - α * deriv (deriv ψ) x) =
      α * (c * (k b * ψ b - k a * ψ a) - (k b * deriv ψ b - k a * deriv ψ a)) := by
  have hψ1 : ContDiff ℝ ∞ (deriv ψ) := contDiff_deriv_of_contDiff_infty hψ
  have hψ2 : ContDiff ℝ ∞ (deriv (deriv ψ)) := contDiff_deriv_of_contDiff_infty hψ1
  have hk' : Continuous (fun x ↦ c * k x) := continuous_const.mul hk
  have hi_kψ : IntervalIntegrable (fun x ↦ k x * ψ x) volume a b :=
    (hk.mul hψ.continuous).intervalIntegrable a b
  have hi_kψ'' : IntervalIntegrable (fun x ↦ k x * deriv (deriv ψ) x) volume a b :=
    (hk.mul hψ2.continuous).intervalIntegrable a b
  have hibp1 : ∫ x in a..b, k x * deriv (deriv ψ) x =
      k b * deriv ψ b - k a * deriv ψ a - ∫ x in a..b, (c * k x) * deriv ψ x :=
    intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (fun x _ ↦ hk_deriv x) (fun x _ ↦ (hψ1.differentiable (by simp) x).hasDerivAt)
      (hk'.intervalIntegrable a b) (hψ2.continuous.intervalIntegrable a b)
  have hibp2 : ∫ x in a..b, k x * deriv ψ x =
      k b * ψ b - k a * ψ a - ∫ x in a..b, (c * k x) * ψ x :=
    intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (fun x _ ↦ hk_deriv x) (fun x _ ↦ (hψ.differentiable (by simp) x).hasDerivAt)
      (hk'.intervalIntegrable a b) (hψ1.continuous.intervalIntegrable a b)
  have hmul1 : ∫ x in a..b, (c * k x) * deriv ψ x = c * ∫ x in a..b, k x * deriv ψ x := by
    simp_rw [mul_assoc, intervalIntegral.integral_const_mul]
  have hmul2 : ∫ x in a..b, (c * k x) * ψ x = c * ∫ x in a..b, k x * ψ x := by
    simp_rw [mul_assoc, intervalIntegral.integral_const_mul]
  rw [hmul1, hibp2, hmul2] at hibp1
  have hsplit : ∫ x in a..b, k x * (ψ x - α * deriv (deriv ψ) x) =
      (∫ x in a..b, k x * ψ x) - α * ∫ x in a..b, k x * deriv (deriv ψ) x := by
    simp_rw [mul_sub, ← mul_assoc, mul_comm _ α, mul_assoc]
    rw [intervalIntegral.integral_sub hi_kψ (hi_kψ''.const_mul α),
      intervalIntegral.integral_const_mul]
  rw [hsplit, hibp1]
  linear_combination -(∫ x in a..b, k x * ψ x) * hc

private lemma integral_expGreenKernel_mul_helmholtz_zero {α : ℝ} (hα : 0 < α)
    {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) {R : ℝ} (hR : 0 < R)
    (hsupp : ∀ x, R ≤ |x| → ψ x = 0) :
    ∫ x, expGreenKernel α x * (ψ x - α * deriv (deriv ψ) x) = ψ 0 := by
  set M : ℝ := R + 2
  have hM : 0 < M := by linarith
  have hψ1_supp : ∀ x, R + 1 ≤ |x| → deriv ψ x = 0 := fun x hx ↦
    deriv_eq_zero_of_compact hsupp (by linarith)
  have hψ2_supp : ∀ x, M ≤ |x| → deriv (deriv ψ) x = 0 := fun x hx ↦
    deriv_eq_zero_of_compact hψ1_supp (by linarith)
  have hsupp_all : ∀ x, M ≤ |x| →
      expGreenKernel α x * (ψ x - α * deriv (deriv ψ) x) = 0 := fun x hx ↦ by
    rw [hsupp x (by linarith), hψ2_supp x hx, mul_zero, sub_zero, mul_zero]
  have hint_eq : ∫ x, expGreenKernel α x * (ψ x - α * deriv (deriv ψ) x) =
      ∫ x in (-M)..M, expGreenKernel α x * (ψ x - α * deriv (deriv ψ) x) := by
    rw [intervalIntegral.integral_of_le (by linarith), ← integral_Icc_eq_integral_Ioc,
      ← MeasureTheory.integral_indicator measurableSet_Icc]
    refine MeasureTheory.integral_congr_ae (.of_forall fun x ↦ ?_)
    dsimp only
    by_cases hx : x ∈ Icc (-M) M
    · rw [Set.indicator_of_mem hx]
    · rw [Set.indicator_of_notMem hx, hsupp_all x (abs_ge_of_not_mem_Icc hx)]
  have hcont_ker := continuous_expGreenKernel α
  have hcont_helm : Continuous (fun x ↦ ψ x - α * deriv (deriv ψ) x) :=
    hψ.continuous.sub (continuous_const.mul
      (contDiff_deriv_of_contDiff_infty (contDiff_deriv_of_contDiff_infty hψ)).continuous)
  have hint_prod : Continuous (fun x ↦ expGreenKernel α x * (ψ x - α * deriv (deriv ψ) x)) :=
    hcont_ker.mul hcont_helm
  rw [hint_eq, ← intervalIntegral.integral_add_adjacent_intervals
    (hint_prod.intervalIntegrable (-M) 0) (hint_prod.intervalIntegrable 0 M)]
  set s : ℝ := Real.sqrt α
  have hs : 0 < s := Real.sqrt_pos.2 hα
  have hs2 : s ^ 2 = α := Real.sq_sqrt hα.le
  set kMinus : ℝ → ℝ := fun x ↦ (2 * s)⁻¹ * Real.exp (s⁻¹ * x)
  set kPlus : ℝ → ℝ := fun x ↦ (2 * s)⁻¹ * Real.exp (-s⁻¹ * x)
  have hkMinus_cont : Continuous kMinus := by fun_prop
  have hkPlus_cont : Continuous kPlus := by fun_prop
  have hkMinus_deriv : ∀ x, HasDerivAt kMinus (s⁻¹ * kMinus x) x := fun x ↦ by
    have hd : HasDerivAt (fun t ↦ Real.exp (s⁻¹ * t)) (s⁻¹ * Real.exp (s⁻¹ * x)) x := by
      simpa [mul_comm] using (((hasDerivAt_id x).const_mul s⁻¹).exp)
    simpa [kMinus, mul_assoc, mul_left_comm] using hd.const_mul (2 * s)⁻¹
  have hkPlus_deriv : ∀ x, HasDerivAt kPlus (-s⁻¹ * kPlus x) x := fun x ↦ by
    have hd : HasDerivAt (fun t ↦ Real.exp (-s⁻¹ * t)) (-s⁻¹ * Real.exp (-s⁻¹ * x)) x := by
      simpa [mul_comm] using (((hasDerivAt_id x).const_mul (-s⁻¹)).exp)
    simpa [kPlus, mul_assoc, mul_left_comm] using hd.const_mul (2 * s)⁻¹
  have hcMinus : α * (s⁻¹) ^ 2 = 1 := by rw [← hs2]; field_simp
  have hcPlus : α * (-s⁻¹) ^ 2 = 1 := by rw [← hs2]; field_simp
  have heqMinus : ∫ x in (-M)..0, expGreenKernel α x * (ψ x - α * deriv (deriv ψ) x) =
      ∫ x in (-M)..0, kMinus x * (ψ x - α * deriv (deriv ψ) x) := by
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [uIcc_of_le (by linarith)] at hx
    have hker : expGreenKernel α x = kMinus x := by
      rw [expGreenKernel_of_pos hα, abs_of_nonpos hx.2, neg_neg, div_eq_inv_mul]
    rw [hker]
  have heqPlus : ∫ x in 0..M, expGreenKernel α x * (ψ x - α * deriv (deriv ψ) x) =
      ∫ x in 0..M, kPlus x * (ψ x - α * deriv (deriv ψ) x) := by
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [uIcc_of_le hM.le] at hx
    have hker : expGreenKernel α x = kPlus x := by
      rw [expGreenKernel_of_pos hα, abs_of_nonneg hx.1, neg_div, div_eq_inv_mul]
      simp [kPlus, s, neg_mul]
    rw [hker]
  rw [heqMinus, heqPlus,
    intervalIntegral_exp_mul_helmholtz hcMinus hkMinus_cont hkMinus_deriv hψ,
    intervalIntegral_exp_mul_helmholtz hcPlus hkPlus_cont hkPlus_deriv hψ]
  have hM_abs : M ≤ |(-M)| := by rw [abs_neg, abs_of_pos hM]
  have hM_abs' : M ≤ |M| := by rw [abs_of_pos hM]
  have hψ_negM : ψ (-M) = 0 := hsupp (-M) (by linarith)
  have hψ_M : ψ M = 0 := hsupp M (by linarith)
  have hψ1_negM : deriv ψ (-M) = 0 := hψ1_supp (-M) (by linarith)
  have hψ1_M : deriv ψ M = 0 := hψ1_supp M (by linarith)
  have hk0_m : kMinus 0 = (2 * s)⁻¹ := by simp [kMinus]
  have hk0_p : kPlus 0 = (2 * s)⁻¹ := by simp [kPlus]
  rw [hψ_negM, hψ_M, hψ1_negM, hψ1_M, hk0_m, hk0_p]
  rw [← hs2]
  field_simp
  ring

/-- Distributional Helmholtz identity for the kernel: for `0 < α`, `φ ∈ C_c^∞(ℝ)`, and `y : ℝ`,
`∫ x, expGreenKernel α (x - y) * (φ x - α * deriv (deriv φ) x) = φ y`. -/
theorem integral_expGreenKernel_mul_helmholtz {α : ℝ} (hα : 0 < α) {φ : ℝ → ℝ}
    (hφ : ContDiff ℝ ∞ φ) {R : ℝ} (hR : 0 < R) (hsupp : ∀ x, R ≤ |x| → φ x = 0) (y : ℝ) :
    ∫ x, expGreenKernel α (x - y) * (φ x - α * deriv (deriv φ) x) = φ y := by
  set ψ : ℝ → ℝ := fun z ↦ φ (z + y)
  have hψ : ContDiff ℝ ∞ ψ := hφ.comp (contDiff_id.add contDiff_const)
  have hψ_supp : ∀ z, R + |y| ≤ |z| → ψ z = 0 := fun z hz ↦ by
    apply hsupp (z + y)
    have htri : |z| ≤ |z + y| + |y| := by
      calc |z| = |(z + y) - y| := by ring_nf
        _ ≤ |z + y| + |y| := abs_sub _ _
    linarith
  have hderiv1 : ∀ z, deriv ψ z = deriv φ (z + y) := fun z ↦ by
    have hd : HasDerivAt (fun t ↦ φ (t + y)) (deriv φ (z + y) * 1) z := by
      simpa [Function.comp_def] using
        (hφ.differentiable (by simp) (z + y)).hasDerivAt.comp z ((hasDerivAt_id z).add_const y)
    simpa only [mul_one] using hd.deriv
  have hderiv2 : ∀ z, deriv (deriv ψ) z = deriv (deriv φ) (z + y) := fun z ↦ by
    rw [show deriv ψ = fun t ↦ deriv φ (t + y) from funext hderiv1]
    have hd : HasDerivAt (fun t ↦ deriv φ (t + y)) (deriv (deriv φ) (z + y) * 1) z := by
      simpa [Function.comp_def] using
        ((contDiff_deriv_of_contDiff_infty hφ).differentiable (by simp) (z + y)).hasDerivAt.comp z
          ((hasDerivAt_id z).add_const y)
    simpa only [mul_one] using hd.deriv
  rw [← integral_add_right_eq_self
    (fun x ↦ expGreenKernel α (x - y) * (φ x - α * deriv (deriv φ) x)) y]
  have heq : (fun z ↦ expGreenKernel α ((z + y) - y) *
        (φ (z + y) - α * deriv (deriv φ) (z + y))) =
      fun z ↦ expGreenKernel α z * (ψ z - α * deriv (deriv ψ) z) := by
    ext z
    rw [add_sub_cancel_right, ← hderiv2 z]
  rw [heq]
  simpa [ψ] using integral_expGreenKernel_mul_helmholtz_zero hα hψ (by positivity : 0 < R + |y|)
    hψ_supp

/-- Distributional Helmholtz inversion `(1 - α ∂_{xx}) (expGreenConv α g) = g`: for `0 < α`,
`g ∈ L¹(ℝ)`, and `φ ∈ C_c^∞(ℝ)`,
`∫ x, expGreenConv α g x * (φ x - α * deriv (deriv φ) x) = ∫ x, g x * φ x`. -/
theorem integral_expGreenConv_mul_helmholtz {α : ℝ} (hα : 0 < α) {g φ : ℝ → ℝ}
    (hg : Integrable g) (hφ : ContDiff ℝ ∞ φ) {R : ℝ} (hR : 0 < R)
    (hsupp : ∀ x, R ≤ |x| → φ x = 0) :
    ∫ x, expGreenConv α g x * (φ x - α * deriv (deriv φ) x) = ∫ x, g x * φ x := by
  set H : ℝ → ℝ := fun x ↦ φ x - α * deriv (deriv φ) x
  have hH_cont : Continuous H :=
    hφ.continuous.sub (continuous_const.mul
      (contDiff_deriv_of_contDiff_infty (contDiff_deriv_of_contDiff_infty hφ)).continuous)
  have hH_supp : HasCompactSupport H := by
    refine HasCompactSupport.of_support_subset_isCompact
      (isCompact_Icc (a := -(R + 2)) (b := R + 2))
      fun x hx ↦ by_contra fun hnot ↦ Function.mem_support.1 hx ?_
    have hge : R + 2 ≤ |x| := abs_ge_of_not_mem_Icc hnot
    have h1 : ∀ z, R + 1 ≤ |z| → deriv φ z = 0 := fun z hz ↦
      deriv_eq_zero_of_compact hsupp (by linarith)
    have h2 : deriv (deriv φ) x = 0 := deriv_eq_zero_of_compact h1 (by linarith)
    simp [H, hsupp x (by linarith), h2]
  obtain ⟨C, hC⟩ := hH_cont.bounded_above_of_compact_support hH_supp
  have hprod : Integrable (fun p : ℝ × ℝ ↦ (expGreenKernel α (p.1 - p.2) * g p.2) * H p.1)
      (volume.prod volume) := by
    have hmul : Integrable
        (fun p : ℝ × ℝ ↦ H p.1 * (expGreenKernel α (p.1 - p.2) * g p.2))
        (volume.prod volume) := by
      refine (integrable_prod_expGreenKernel_mul α hg).bdd_mul (c := C)
        (hH_cont.comp continuous_fst).aestronglyMeasurable (.of_forall fun p ↦ ?_)
      simpa [Real.norm_eq_abs] using hC p.1
    exact hmul.congr (.of_forall fun p ↦ mul_comm _ _)
  have hswap := integral_integral_swap
    (f := fun x y ↦ (expGreenKernel α (x - y) * g y) * H x) hprod
  have hleft : ∫ x, (∫ y, (expGreenKernel α (x - y) * g y) * H x) =
      ∫ x, expGreenConv α g x * H x := by
    refine MeasureTheory.integral_congr_ae (.of_forall fun x ↦ ?_)
    dsimp only
    rw [MeasureTheory.integral_mul_const, expGreenConv_def]
  have hright : ∫ y, (∫ x, (expGreenKernel α (x - y) * g y) * H x) = ∫ y, g y * φ y := by
    refine MeasureTheory.integral_congr_ae (.of_forall fun y ↦ ?_)
    dsimp only
    calc ∫ x, (expGreenKernel α (x - y) * g y) * H x
        = ∫ x, g y * (expGreenKernel α (x - y) * H x) := by
          refine MeasureTheory.integral_congr_ae (.of_forall fun x ↦ ?_); ring
      _ = g y * ∫ x, expGreenKernel α (x - y) * H x := MeasureTheory.integral_const_mul _ _
      _ = g y * φ y := by rw [integral_expGreenKernel_mul_helmholtz hα hφ hR hsupp y]
  rw [← hleft, hswap, hright]

end HelmholtzDuality

/-! ### 4. Concrete and Sharpness Witnesses -/

section Witnesses

/-- Concrete kernel evaluation witness: `expGreenKernel 1 0 = 1 / 2`. -/
theorem expGreenKernel_one_zero : expGreenKernel 1 0 = 1 / 2 := by
  rw [expGreenKernel_of_pos zero_lt_one]
  norm_num

/-- Sharpness witness for `integral_expGreenKernel`: when `α ≤ 0`, the total-mass normalization
`∫ x, expGreenKernel α x = 1` fails. -/
theorem not_integral_expGreenKernel_of_nonpos {α : ℝ} (hα : α ≤ 0) :
    ∫ x, expGreenKernel α x ≠ 1 := by
  simp [expGreenKernel_of_nonpos hα]

/-- Nonnegativity preservation witness for `expGreenConv`: nonnegative `L¹` data produce
nonnegative resolvent outputs. -/
theorem expGreenConv_nonneg_of_nonneg (α : ℝ) {g : ℝ → ℝ} (hg : Integrable g)
    (hg_nn : (0 : ℝ → ℝ) ≤ᵐ[volume] g) (x : ℝ) :
    0 ≤ expGreenConv α g x := by
  simpa only [expGreenConv_zero] using expGreenConv_mono α (integrable_zero ℝ ℝ volume) hg hg_nn x

/-- Active positive witness: for `0 < α`, convolving `1_{[-1, 1]}` against `expGreenKernel α`
yields a strictly positive value at `0`. -/
theorem expGreenConv_indicator_pos {α : ℝ} (hα : 0 < α) :
    0 < expGreenConv α (Set.indicator (Icc (-1 : ℝ) 1) 1) 0 := by
  set g : ℝ → ℝ := Set.indicator (Icc (-1 : ℝ) 1) 1
  have hg_int : Integrable g :=
    (integrableOn_const (hs := measure_Icc_lt_top.ne) (C := (1 : ℝ))).integrable_indicator
      measurableSet_Icc
  have hker_int : Integrable (fun y ↦ expGreenKernel α (0 - y) * g y) :=
    integrable_expGreenKernel_sub_mul α hg_int 0
  have hker_cont : Continuous (fun y ↦ expGreenKernel α (0 - y)) :=
    (continuous_expGreenKernel α).comp (continuous_const.sub continuous_id)
  have hpos_set : 0 < ∫ y in Icc (-1 : ℝ) 1, expGreenKernel α (0 - y) := by
    rw [integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
    exact intervalIntegral.integral_pos (by norm_num : (-1 : ℝ) < 1) hker_cont.continuousOn
      (fun y _ ↦ expGreenKernel_nonneg α (0 - y))
      ⟨0, ⟨by norm_num, by norm_num⟩, expGreenKernel_pos hα _⟩
  have hle : ∫ y in Icc (-1 : ℝ) 1, expGreenKernel α (0 - y) ≤ expGreenConv α g 0 := by
    rw [← MeasureTheory.integral_indicator measurableSet_Icc, expGreenConv_def]
    refine integral_mono
      (((integrable_expGreenKernel α).comp_sub_left 0).integrableOn.integrable_indicator
        measurableSet_Icc)
      hker_int fun y ↦ ?_
    by_cases hy : y ∈ Icc (-1 : ℝ) 1
    · simp [g, hy]
    · simp [g, hy]
  exact hpos_set.trans_le hle

end Witnesses

end PorousMedium

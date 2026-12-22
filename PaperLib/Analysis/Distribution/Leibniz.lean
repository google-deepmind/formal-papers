module

public import Mathlib.Analysis.Distribution.Distribution

import TauCeti.Analysis.Distribution.SmulLeft
import TauCeti.Analysis.Distribution.TestFunction.LineDeriv

/-!
# Smooth Multipliers, Distributional Leibniz Calculus, and Dirac Annihilation

This module develops the algebra of smooth scalar multiplication on test functions and classical
distributions, proves the first-order and iterated binomial Leibniz formulas for directional
differentiation, and derives the evaluation, shift, and coordinate-power annihilation laws for
differentiated Dirac distributions:

1. **Directional derivatives of scalar multipliers**: `Distribution.lineDerivFun v g` evaluates the
   Fréchet derivative `Dg(x)(v)` pointwise, preserves smoothness (`ContDiff.lineDerivFun`,
   `ContDiff.iterate_lineDerivFun`), and satisfies linearity and affine-functional reduction laws.
2. **Smooth multiplier algebra and regular-distribution compatibility**: ring-action laws for
   `TestFunction.smulLeftCLM` and `Distribution.smulLeftCLM`, commutation of directional
   differentiation with continuous linear postcomposition (`Distribution.lineDerivCLM_mapCLM`,
   `Distribution.lineDerivOp_mapCLM`), and compatibility with regular distributions
   (`Distribution.locallyIntegrableOn_smul_of_contDiff`, `Distribution.smulLeftCLM_ofFun`).
3. **Commutativity of directional derivatives and Leibniz rules**: symmetry of mixed directional
   derivatives (`Distribution.lineDerivOp_comm`), first-order and iterated binomial Leibniz rules on
   test functions (`TestFunction.lineDerivOp_smulLeftCLM`,
   `TestFunction.iterate_lineDerivOp_smulLeftCLM`) and distributions
   (`Distribution.lineDerivOp_smulLeftCLM`, `Distribution.iterate_lineDerivOp_smulLeftCLM`), and
   linear-functional shift formulas (`Distribution.lineDerivOp_smulLeftCLM_sub_const`,
   `Distribution.iterate_lineDerivOp_smulLeftCLM_sub_const`,
   `Distribution.lineDerivOp_smulLeftCLM_clm`, `Distribution.iterate_lineDerivOp_smulLeftCLM_clm`).
4. **Dirac multiplier evaluation and coordinate annihilation**: evaluation
   `g • δ_a = g(a) • δ_a` (`Distribution.smulLeftCLM_delta`), first-order derivative law
   `g • ∂_v δ_a = g(a) • ∂_v δ_a - (∂_v g)(a) • δ_a`
   (`Distribution.smulLeftCLM_lineDerivOp_delta`), affine shift laws, the one-dimensional
   coordinate-power identity for `(x - a)^m • ∂_1^k δ_a`
   (`Distribution.smulLeftCLM_sub_pow_iterate_lineDerivOp_delta`), and concrete non-vacuity
   witnesses (`Distribution.exists_smulLeftCLM_lineDerivOp_delta_ne_zero`).

## Main declarations

* `Distribution.lineDerivFun`, `ContDiff.lineDerivFun`, `ContDiff.iterate_lineDerivFun`
* `TestFunction.smulLeftCLM_zero`, `TestFunction.smulLeftCLM_one`,
  `TestFunction.smulLeftCLM_comm`
* `Distribution.smulLeftCLM_zero`, `Distribution.smulLeftCLM_one`,
  `Distribution.smulLeftCLM_smul`, `Distribution.smulLeftCLM_comm`,
  `Distribution.lineDerivCLM_mapCLM`, `Distribution.lineDerivOp_mapCLM`,
  `Distribution.locallyIntegrableOn_smul_of_contDiff`, `Distribution.smulLeftCLM_ofFun`
* `TestFunction.lineDerivOp_smulLeftCLM`, `TestFunction.iterate_lineDerivOp_smulLeftCLM`,
  `Distribution.lineDerivOp_comm`, `Distribution.lineDerivOp_smulLeftCLM`,
  `Distribution.iterate_lineDerivOp_smulLeftCLM`,
  `Distribution.lineDerivOp_smulLeftCLM_sub_const`,
  `Distribution.iterate_lineDerivOp_smulLeftCLM_sub_const`,
  `Distribution.lineDerivOp_smulLeftCLM_clm`, `Distribution.iterate_lineDerivOp_smulLeftCLM_clm`
* `Distribution.smulLeftCLM_delta`, `Distribution.smulLeftCLM_delta_eq_zero`,
  `Distribution.smulLeftCLM_lineDerivOp_delta`,
  `Distribution.smulLeftCLM_lineDerivOp_delta_of_eq_zero`,
  `Distribution.smulLeftCLM_sub_const_delta`,
  `Distribution.smulLeftCLM_sub_const_lineDerivOp_delta`,
  `Distribution.smulLeftCLM_sub_iterate_lineDerivOp_succ_delta`,
  `Distribution.smulLeftCLM_sub_pow_iterate_lineDerivOp_delta`,
  `Distribution.smulLeftCLM_sub_pow_iterate_lineDerivOp_delta_self`,
  `Distribution.exists_smulLeftCLM_lineDerivOp_delta_ne_zero`
-/

@[expose] public section

noncomputable section

open MeasureTheory Set TopologicalSpace LineDeriv
open scoped ContDiff Distributions

/-! ### Directional Derivatives of Scalar Multipliers -/

namespace Distribution

section LineDerivFun

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Pointwise directional derivative `x ↦ Dg(x)(v)` of a scalar function `g : E → ℝ` along a
direction `v : E`, taking the value `0` at points where `g` is not differentiable over `ℝ`. -/
def lineDerivFun (v : E) (g : E → ℝ) : E → ℝ :=
  fun x ↦ fderiv ℝ g x v

/-- Definitional unfolding of `Distribution.lineDerivFun`. -/
theorem lineDerivFun_def (v : E) (g : E → ℝ) :
    lineDerivFun v g = fun x ↦ fderiv ℝ g x v :=
  rfl

/-- Pointwise evaluation of `Distribution.lineDerivFun`. -/
@[simp, grind =]
theorem lineDerivFun_apply (v : E) (g : E → ℝ) (x : E) :
    lineDerivFun v g x = fderiv ℝ g x v :=
  rfl

/-- Differentiating along the zero vector yields the zero function. -/
@[simp]
theorem lineDerivFun_zero_left (g : E → ℝ) :
    lineDerivFun (0 : E) g = 0 := by
  ext x
  simp

/-- The directional derivative of the zero function is zero. -/
@[simp]
theorem lineDerivFun_zero (v : E) :
    lineDerivFun v (0 : E → ℝ) = 0 := by
  ext x
  simp

/-- The directional derivative of any constant function is zero. -/
@[simp]
theorem lineDerivFun_const (v : E) (c : ℝ) :
    lineDerivFun v (fun _ : E ↦ c) = 0 := by
  ext x
  simp

/-- Directional differentiation commutes with pointwise negation. -/
@[simp]
theorem lineDerivFun_neg (v : E) (g : E → ℝ) :
    lineDerivFun v (-g) = -lineDerivFun v g := by
  ext x
  simp [fderiv_neg]

/-- Directional differentiation commutes with real scalar multiplication, without any
differentiability hypothesis on `g`. -/
@[simp]
theorem lineDerivFun_smul (v : E) (c : ℝ) (g : E → ℝ) :
    lineDerivFun v (c • g) = c • lineDerivFun v g := by
  ext x
  by_cases hc : c = 0
  · subst hc
    simp [zero_smul]
  · by_cases hgx : DifferentiableAt ℝ g x
    · simp [fderiv_const_smul hgx c]
    · have hcgx : ¬ DifferentiableAt ℝ (c • g) x := fun h ↦ hgx <| by
        simpa [inv_smul_smul₀ hc] using h.const_smul c⁻¹
      simp [fderiv_zero_of_not_differentiableAt hgx, fderiv_zero_of_not_differentiableAt hcgx]

/-- Directional differentiation distributes over addition of differentiable scalar functions. -/
theorem lineDerivFun_add {g h : E → ℝ} (hg : Differentiable ℝ g) (hh : Differentiable ℝ h)
    (v : E) :
    lineDerivFun v (g + h) = lineDerivFun v g + lineDerivFun v h := by
  ext x
  simp [fderiv_add (hg x) (hh x)]

/-- Directional differentiation distributes over subtraction of differentiable scalar functions. -/
theorem lineDerivFun_sub {g h : E → ℝ} (hg : Differentiable ℝ g) (hh : Differentiable ℝ h)
    (v : E) :
    lineDerivFun v (g - h) = lineDerivFun v g - lineDerivFun v h := by
  ext x
  simp [fderiv_sub (hg x) (hh x)]

/-- Pointwise Leibniz product rule for `Distribution.lineDerivFun` on differentiable scalar
functions. -/
theorem lineDerivFun_mul {g h : E → ℝ} (hg : Differentiable ℝ g) (hh : Differentiable ℝ h)
    (v : E) :
    lineDerivFun v (g * h) = lineDerivFun v g * h + g * lineDerivFun v h := by
  ext x
  simpa [Pi.mul_apply, mul_comm, add_comm] using
    congrArg (fun L : E →L[ℝ] ℝ ↦ L v) (fderiv_mul (hg x) (hh x))

/-- The directional derivative of a continuous linear functional `L` along `v` is the constant
function `L v`. -/
@[simp]
theorem lineDerivFun_clm (L : E →L[ℝ] ℝ) (v : E) :
    lineDerivFun v L = fun _ ↦ L v := by
  ext x
  simp

/-- The directional derivative of an affine functional `x ↦ L x - c` along `v` is the constant
function `L v`. -/
@[simp]
theorem lineDerivFun_clm_sub_const (L : E →L[ℝ] ℝ) (c : ℝ) (v : E) :
    lineDerivFun v (fun x ↦ L x - c) = fun _ ↦ L v := by
  ext x
  rw [lineDerivFun_apply, fderiv_sub_const]
  simp

/-- The directional derivative of the shifted linear functional `x ↦ L (x - a)` along `v` is the
constant function `L v`. -/
theorem lineDerivFun_sub_const (L : E →L[ℝ] ℝ) (a v : E) :
    lineDerivFun v (fun x ↦ L (x - a)) = fun _ ↦ L v := by
  simp

/-- On the real line, `Distribution.lineDerivFun` in direction `1` coincides with the ordinary
derivative `deriv`. -/
theorem lineDerivFun_one_eq_deriv (g : ℝ → ℝ) :
    lineDerivFun (1 : ℝ) g = deriv g := by
  ext x
  simp

end LineDerivFun

end Distribution

namespace ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- If `g : E → ℝ` is smooth (`C^∞`), then its directional derivative
`Distribution.lineDerivFun v g` along `v` is again smooth. -/
theorem lineDerivFun {g : E → ℝ} (hg : ContDiff ℝ (⊤ : ℕ∞) g) (v : E) :
    ContDiff ℝ (⊤ : ℕ∞) (Distribution.lineDerivFun v g) :=
  (contDiff_infty_iff_fderiv.mp hg).2.clm_apply contDiff_const

/-- If `g : E → ℝ` is smooth (`C^∞`), then every `k`-fold iterated directional derivative
`(Distribution.lineDerivFun v)^[k] g` along `v` is smooth. -/
theorem iterate_lineDerivFun {g : E → ℝ} (hg : ContDiff ℝ (⊤ : ℕ∞) g) (v : E)
    (k : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) ((Distribution.lineDerivFun v)^[k] g) := by
  induction k generalizing g with
  | zero => exact hg
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    exact ih (hg.lineDerivFun v)

end ContDiff

/-! ### Algebra of Smooth Multipliers on Test Functions -/

namespace TestFunction

section SmulAlgebra

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {Ω : Opens E} {n : ℕ∞} {g h : E → ℝ}

/-- Multiplying a test function by the zero scalar function yields `0`. -/
theorem smulLeftCLM_zero (φ : 𝓓^{n}(Ω, F)) :
    smulLeftCLM Ω F n (0 : E → ℝ) φ = 0 := by
  rw [show (0 : E → ℝ) = fun _ ↦ (0 : ℝ) from rfl, smulLeftCLM_const]
  simp

/-- Multiplying a test function by the unit scalar function `1` acts as the identity. -/
theorem smulLeftCLM_one (φ : 𝓓^{n}(Ω, F)) :
    smulLeftCLM Ω F n (1 : E → ℝ) φ = φ := by
  rw [show (1 : E → ℝ) = fun _ ↦ (1 : ℝ) from rfl, smulLeftCLM_const]
  simp

/-- Smooth scalar multipliers commute on test functions. -/
theorem smulLeftCLM_comm (g h : E → ℝ) (φ : 𝓓^{n}(Ω, F)) :
    smulLeftCLM Ω F n g (smulLeftCLM Ω F n h φ) =
      smulLeftCLM Ω F n h (smulLeftCLM Ω F n g φ) := by
  by_cases hg : ContDiff ℝ n g
  · by_cases hh : ContDiff ℝ n h
    · ext x
      rw [smulLeftCLM_apply_apply hg, smulLeftCLM_apply_apply hh,
        smulLeftCLM_apply_apply hh, smulLeftCLM_apply_apply hg, smul_comm]
    · simp [smulLeftCLM_of_not_contDiff hh]
  · simp [smulLeftCLM_of_not_contDiff hg]

end SmulAlgebra

end TestFunction

/-! ### Algebra of Smooth Multipliers and Regular Distributions -/

namespace Distribution

section SmulAlgebra

variable {E F F' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {Ω : Opens E} {n : ℕ∞}
  [AddCommGroup F] [Module ℝ F] [TopologicalSpace F] [IsTopologicalAddGroup F]
  [ContinuousSMul ℝ F]
  [AddCommGroup F'] [Module ℝ F'] [TopologicalSpace F'] [IsTopologicalAddGroup F']
  [ContinuousSMul ℝ F'] {g : E → ℝ}

/-- Multiplying a distribution by the zero scalar function yields `0`. -/
theorem smulLeftCLM_zero (T : 𝓓'^{n}(Ω, F)) :
    smulLeftCLM Ω F n (0 : E → ℝ) T = 0 := by
  rw [show (0 : E → ℝ) = fun _ ↦ (0 : ℝ) from rfl, smulLeftCLM_const, zero_smul]

/-- Multiplying a distribution by the unit scalar function `1` acts as the identity. -/
theorem smulLeftCLM_one (T : 𝓓'^{n}(Ω, F)) :
    smulLeftCLM Ω F n (1 : E → ℝ) T = T := by
  rw [show (1 : E → ℝ) = fun _ ↦ (1 : ℝ) from rfl, smulLeftCLM_const, one_smul]

/-- Smooth multiplication by `c • g` scales the multiplied distribution by `c`. -/
theorem smulLeftCLM_smul (c : ℝ) (hg : ContDiff ℝ n g) (T : 𝓓'^{n}(Ω, F)) :
    smulLeftCLM Ω F n (c • g) T = c • smulLeftCLM Ω F n g T := by
  ext φ
  rw [smulLeftCLM_apply_apply, TestFunction.smulLeftCLM_smul hg c]
  simp [smulLeftCLM_apply_apply]

/-- Smooth scalar multipliers commute on distributions. -/
theorem smulLeftCLM_comm (g h : E → ℝ) (T : 𝓓'^{n}(Ω, F)) :
    smulLeftCLM Ω F n g (smulLeftCLM Ω F n h T) =
      smulLeftCLM Ω F n h (smulLeftCLM Ω F n g T) := by
  ext φ
  rw [smulLeftCLM_apply_apply, smulLeftCLM_apply_apply, smulLeftCLM_apply_apply,
    smulLeftCLM_apply_apply, TestFunction.smulLeftCLM_comm]

/-- Directional differentiation of distributions at any regularity orders commutes with continuous
linear postcomposition. -/
theorem lineDerivCLM_mapCLM {k : ℕ∞} (A : F →L[ℝ] F') (T : 𝓓'^{k}(Ω, F)) (v : E) :
    (lineDerivCLM v (mapCLM A T) : 𝓓'^{n}(Ω, F')) = mapCLM A (lineDerivCLM v T) := by
  ext φ
  simp [lineDerivCLM_apply]

/-- Directional differentiation `∂_{v}` on `𝓓'(Ω, F)` commutes with continuous linear
postcomposition `mapCLM A`. -/
@[simp]
theorem lineDerivOp_mapCLM (A : F →L[ℝ] F') (T : 𝓓'(Ω, F)) (v : E) :
    ∂_{v} (mapCLM A T) = mapCLM A (∂_{v} T) := by
  ext φ
  simp

end SmulAlgebra

section OfFun

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [OpensMeasurableSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {Ω : Opens E} {n : ℕ∞} {g : E → ℝ}

/-- Multiplying a locally integrable function `f : E → F` on an open set `Ω` by a `C^n` scalar
function `g : E → ℝ` preserves local integrability on `Ω`, without requiring finite
dimensionality or local compactness of `E`. -/
theorem locallyIntegrableOn_smul_of_contDiff (hg : ContDiff ℝ n g) {f : E → F} {μ : Measure E}
    (hf : LocallyIntegrableOn f Ω μ) :
    LocallyIntegrableOn (fun x ↦ g x • f x) Ω μ := by
  intro x hx
  have hΩ : (Ω : Set E) ∈ nhds x := Ω.isOpen.mem_nhds hx
  obtain ⟨t, ht, hft⟩ := hf x hx
  rw [nhdsWithin_eq_nhds.mpr hΩ] at ht ⊢
  have hV : g ⁻¹' Metric.ball (g x) 1 ∈ nhds x :=
    hg.continuous.continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds (g x) zero_lt_one)
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem ht hV)
  refine ⟨Metric.ball x r, Metric.ball_mem_nhds x hr, ?_⟩
  have hfB : IntegrableOn f (Metric.ball x r) μ := hft.mono_set fun y hy ↦ (hsub hy).1
  refine Integrable.mono' (hfB.norm.const_mul (‖g x‖ + 1))
    ((hg.continuous.aestronglyMeasurable (μ := μ.restrict (Metric.ball x r))).smul
      hfB.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with y hy
  have hyV : dist (g y) (g x) < 1 := (hsub hy).2
  have hgy : ‖g y‖ ≤ ‖g x‖ + 1 := by
    have hsub_norm := norm_sub_norm_le (g y) (g x)
    rw [← dist_eq_norm] at hsub_norm
    linarith
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_right hgy (norm_nonneg _)

/-- Smooth multiplication of the regular distribution `ofFun Ω f μ n` associated to a locally
integrable function `f` on `Ω` equals the regular distribution of the pointwise product
`x ↦ g x • f x`. -/
theorem smulLeftCLM_ofFun (hg : ContDiff ℝ n g) {f : E → F} {μ : Measure E}
    (hf : LocallyIntegrableOn f Ω μ) :
    smulLeftCLM Ω F n g (ofFun Ω f μ n) = ofFun Ω (fun x ↦ g x • f x) μ n := by
  ext φ
  rw [smulLeftCLM_apply_apply, ofFun_apply hf,
    ofFun_apply (locallyIntegrableOn_smul_of_contDiff hg hf)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [TestFunction.smulLeftCLM_apply_apply hg, smul_eq_mul, mul_comm, mul_smul]

end OfFun

end Distribution

/-! ### Abstract Binomial Leibniz Helper -/

section AbstractLeibniz

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Operator-level binomial Leibniz induction shared by test functions and distributions. -/
private theorem iterate_lineDerivOp_smulOp {M : Type*}
    [AddCommGroup M] [Module ℝ M] [LineDeriv E M M]
    [LineDerivAdd E M M] [LineDerivSMul ℝ E M M]
    (S : (E → ℝ) → M → M) (v : E)
    (hS : ∀ {g : E → ℝ}, ContDiff ℝ (⊤ : ℕ∞) g → ∀ x : M,
      ∂_{v} (S g x) = S (Distribution.lineDerivFun v g) x + S g (∂_{v} x))
    {g : E → ℝ} (hg : ContDiff ℝ (⊤ : ℕ∞) g) (x : M) (k : ℕ) :
    ((LineDeriv.lineDerivOp v)^[k] (S g x)) =
      ∑ j ∈ Finset.range (k + 1),
        (k.choose j : ℝ) • S ((Distribution.lineDerivFun v)^[k - j] g)
          ((LineDeriv.lineDerivOp v)^[j] x) := by
  induction k with
  | zero => simp
  | succ k ih =>
    let F : ℕ → M := fun m ↦
      S ((Distribution.lineDerivFun v)^[k + 1 - m] g) ((LineDeriv.lineDerivOp v)^[m] x)
    rw [Function.iterate_succ_apply', ih, LineDeriv.lineDerivOp_sum]
    have hstep : ∀ j ∈ Finset.range (k + 1),
        ∂_{v} ((k.choose j : ℝ) •
            S ((Distribution.lineDerivFun v)^[k - j] g) ((LineDeriv.lineDerivOp v)^[j] x)) =
          (k.choose j : ℝ) • F j + (k.choose j : ℝ) • F (j + 1) := by
      intro j hj
      have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [LineDeriv.lineDerivOp_smul, hS (hg.iterate_lineDerivFun v (k - j)), smul_add]
      congr 1
      · congr 2
        rw [← Function.iterate_succ_apply' (Distribution.lineDerivFun v),
          Nat.sub_add_comm hjk]
      · congr 1
        dsimp only [F]
        rw [← Function.iterate_succ_apply' (LineDeriv.lineDerivOp v),
          Nat.succ_sub_succ_eq_sub]
    rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib,
      Finset.sum_range_succ' (fun j ↦ (k.choose j : ℝ) • F j),
      Finset.sum_range_succ (fun j ↦ (k.choose j : ℝ) • F (j + 1))]
    have hcomb :
        ∑ j ∈ Finset.range k, (k.choose (j + 1) : ℝ) • F (j + 1) +
            ∑ j ∈ Finset.range k, (k.choose j : ℝ) • F (j + 1) =
          ∑ j ∈ Finset.range k, ((k + 1).choose (j + 1) : ℝ) • F (j + 1) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← add_smul, add_comm (k.choose (j + 1) : ℝ), ← Nat.cast_add, Nat.choose_succ_succ]
    calc
      (∑ j ∈ Finset.range k, (k.choose (j + 1) : ℝ) • F (j + 1) +
          (k.choose 0 : ℝ) • F 0) +
          (∑ j ∈ Finset.range k, (k.choose j : ℝ) • F (j + 1) +
            (k.choose k : ℝ) • F (k + 1))
        = ((∑ j ∈ Finset.range k, (k.choose (j + 1) : ℝ) • F (j + 1) +
              ∑ j ∈ Finset.range k, (k.choose j : ℝ) • F (j + 1)) +
            ((k + 1).choose 0 : ℝ) • F 0) +
          ((k + 1).choose (k + 1) : ℝ) • F (k + 1) := by
            simp only [Nat.choose_zero_right, Nat.choose_self]
            abel
      _ = (∑ j ∈ Finset.range k, ((k + 1).choose (j + 1) : ℝ) • F (j + 1) +
            ((k + 1).choose 0 : ℝ) • F 0) +
          ((k + 1).choose (k + 1) : ℝ) • F (k + 1) := by rw [hcomb]
      _ = ∑ j ∈ Finset.range (k + 2), ((k + 1).choose j : ℝ) • F j := by
            rw [← Finset.sum_range_succ' (fun j ↦ ((k + 1).choose j : ℝ) • F j),
              ← Finset.sum_range_succ (fun j ↦ ((k + 1).choose j : ℝ) • F j)]

end AbstractLeibniz

/-! ### First-Order and Iterated Leibniz Rules on Test Functions -/

namespace TestFunction

section Leibniz

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {Ω : Opens E} {g : E → ℝ}

/-- **First-order Leibniz rule on test functions**: for a smooth function `g : E → ℝ`,
`∂_{v} (g • φ) = (∂_{v} g) • φ + g • ∂_{v} φ`. -/
theorem lineDerivOp_smulLeftCLM (hg : ContDiff ℝ (⊤ : ℕ∞) g) (φ : 𝓓(Ω, F)) (v : E) :
    ∂_{v} (smulLeftCLM Ω F ⊤ g φ) =
      smulLeftCLM Ω F ⊤ (Distribution.lineDerivFun v g) φ +
        smulLeftCLM Ω F ⊤ g (∂_{v} φ) := by
  ext x
  have hgx : DifferentiableAt ℝ g x := hg.differentiable (by simp) x
  have hφx : DifferentiableAt ℝ (φ : E → F) x := φ.contDiff.differentiable (by simp) x
  rw [lineDerivOp_apply_eq_fderiv, smulLeftCLM_apply hg]
  change (fderiv ℝ (fun y ↦ g y • φ y) x) v = _
  rw [fderiv_fun_smul hgx hφx]
  simp [smulLeftCLM_apply_apply hg, smulLeftCLM_apply_apply (hg.lineDerivFun v),
    hφx.lineDeriv_eq_fderiv, add_comm]

/-- **Iterated binomial Leibniz rule on test functions**: the `k`-th iterated directional
derivative along `v` of `g • φ` expands binomially over the iterated directional derivatives
of `g` and `φ`. -/
theorem iterate_lineDerivOp_smulLeftCLM (hg : ContDiff ℝ (⊤ : ℕ∞) g) (φ : 𝓓(Ω, F))
    (v : E) (k : ℕ) :
    ((LineDeriv.lineDerivOp v)^[k] (smulLeftCLM Ω F ⊤ g φ)) =
      ∑ j ∈ Finset.range (k + 1),
        (k.choose j : ℝ) •
          smulLeftCLM Ω F ⊤ ((Distribution.lineDerivFun v)^[k - j] g)
            ((LineDeriv.lineDerivOp v)^[j] φ) :=
  iterate_lineDerivOp_smulOp (fun f ψ ↦ smulLeftCLM Ω F ⊤ f ψ) v
    (fun h ψ ↦ lineDerivOp_smulLeftCLM h ψ v) hg φ k

end Leibniz

end TestFunction

/-! ### Commutativity of Derivatives and Leibniz Rules on Distributions -/

namespace Distribution

section Leibniz

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {Ω : Opens E}
  [AddCommGroup F] [Module ℝ F] [TopologicalSpace F] [IsTopologicalAddGroup F]
  [ContinuousSMul ℝ F] {g : E → ℝ}

/-- **Directional derivatives of classical distributions commute**:
`∂_{v} (∂_{w} T) = ∂_{w} (∂_{v} T)`. -/
theorem lineDerivOp_comm (T : 𝓓'(Ω, F)) (v w : E) :
    ∂_{v} (∂_{w} T) = ∂_{w} (∂_{v} T) := by
  ext φ
  simp [TestFunction.lineDerivOp_comm φ]

/-- **First-order Leibniz rule for distributions**: for a smooth function `g : E → ℝ`,
`∂_{v} (g T) = (∂_{v} g) T + g (∂_{v} T)`. -/
theorem lineDerivOp_smulLeftCLM (hg : ContDiff ℝ (⊤ : ℕ∞) g) (T : 𝓓'(Ω, F)) (v : E) :
    ∂_{v} (smulLeftCLM Ω F ⊤ g T) =
      smulLeftCLM Ω F ⊤ (lineDerivFun v g) T + smulLeftCLM Ω F ⊤ g (∂_{v} T) := by
  ext φ
  simp only [lineDerivOp_eq_lineDerivCLM, lineDerivCLM_apply, add_apply, smulLeftCLM_apply_apply]
  change -T (TestFunction.smulLeftCLM Ω ℝ ⊤ g (∂_{v} φ)) =
    T (TestFunction.smulLeftCLM Ω ℝ ⊤ (lineDerivFun v g) φ) +
      -T (∂_{v} (TestFunction.smulLeftCLM Ω ℝ ⊤ g φ))
  rw [TestFunction.lineDerivOp_smulLeftCLM hg φ v, map_add]
  abel

/-- **Iterated binomial Leibniz rule for distributions**: for every `k : ℕ` and smooth scalar
multiplier `g : E → ℝ`, `(∂_{v})^[k] (g T)` expands binomially over `(∂_{v})^[k - j] g` and
`(∂_{v})^[j] T`. -/
theorem iterate_lineDerivOp_smulLeftCLM (hg : ContDiff ℝ (⊤ : ℕ∞) g) (T : 𝓓'(Ω, F))
    (v : E) (k : ℕ) :
    ((LineDeriv.lineDerivOp v)^[k] (smulLeftCLM Ω F ⊤ g T)) =
      ∑ j ∈ Finset.range (k + 1),
        (k.choose j : ℝ) •
          smulLeftCLM Ω F ⊤ ((lineDerivFun v)^[k - j] g) ((LineDeriv.lineDerivOp v)^[j] T) :=
  iterate_lineDerivOp_smulOp (fun f S ↦ smulLeftCLM Ω F ⊤ f S) v
    (fun hf S ↦ lineDerivOp_smulLeftCLM hf S v) hg T k

/-- First-order Leibniz rule for multiplication of a distribution by the shifted continuous linear
functional `x ↦ L (x - a)`. -/
theorem lineDerivOp_smulLeftCLM_sub_const (L : E →L[ℝ] ℝ) (a : E) (T : 𝓓'(Ω, F)) (v : E) :
    ∂_{v} (smulLeftCLM Ω F ⊤ (fun x ↦ L (x - a)) T) =
      L v • T + smulLeftCLM Ω F ⊤ (fun x ↦ L (x - a)) (∂_{v} T) := by
  have hL : ContDiff ℝ (⊤ : ℕ∞) (fun x ↦ L (x - a)) :=
    L.contDiff.comp (contDiff_id.sub contDiff_const)
  rw [lineDerivOp_smulLeftCLM hL T v, lineDerivFun_sub_const, smulLeftCLM_const]

/-- Iterated Leibniz rule for multiplication of a distribution by the shifted continuous linear
functional `x ↦ L (x - a)`:
`(∂_{v})^[k + 1] (ℓ_a T) = ℓ_a ((∂_{v})^[k + 1] T) +
((k + 1) * L v) • (∂_{v})^[k] T`. -/
theorem iterate_lineDerivOp_smulLeftCLM_sub_const (L : E →L[ℝ] ℝ) (a : E) (T : 𝓓'(Ω, F))
    (v : E) (k : ℕ) :
    (LineDeriv.lineDerivOp v)^[k + 1] (smulLeftCLM Ω F ⊤ (fun x ↦ L (x - a)) T) =
      smulLeftCLM Ω F ⊤ (fun x ↦ L (x - a)) ((LineDeriv.lineDerivOp v)^[k + 1] T) +
        ((k + 1 : ℝ) * L v) • (LineDeriv.lineDerivOp v)^[k] T := by
  induction k with
  | zero =>
    simpa [one_mul, add_comm] using lineDerivOp_smulLeftCLM_sub_const L a T v
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, LineDeriv.lineDerivOp_add, LineDeriv.lineDerivOp_smul,
      lineDerivOp_smulLeftCLM_sub_const]
    simp only [Function.iterate_succ_apply']
    rw [add_comm (L v • _), add_assoc, ← add_smul]
    congr 2
    push_cast
    ring

/-- First-order Leibniz rule for multiplication of a distribution by a continuous linear functional
`L : E →L[ℝ] ℝ`. -/
theorem lineDerivOp_smulLeftCLM_clm (L : E →L[ℝ] ℝ) (T : 𝓓'(Ω, F)) (v : E) :
    ∂_{v} (smulLeftCLM Ω F ⊤ L T) = L v • T + smulLeftCLM Ω F ⊤ L (∂_{v} T) := by
  have h0 : (fun x ↦ L (x - 0)) = L := by
    ext x
    simp
  simpa [h0] using lineDerivOp_smulLeftCLM_sub_const L 0 T v

/-- Iterated Leibniz rule for multiplication of a distribution by a continuous linear functional
`L : E →L[ℝ] ℝ`. -/
theorem iterate_lineDerivOp_smulLeftCLM_clm (L : E →L[ℝ] ℝ) (T : 𝓓'(Ω, F)) (v : E)
    (k : ℕ) :
    (LineDeriv.lineDerivOp v)^[k + 1] (smulLeftCLM Ω F ⊤ L T) =
      smulLeftCLM Ω F ⊤ L ((LineDeriv.lineDerivOp v)^[k + 1] T) +
        ((k + 1 : ℝ) * L v) • (LineDeriv.lineDerivOp v)^[k] T := by
  have h0 : (fun x ↦ L (x - 0)) = L := by
    ext x
    simp
  simpa [h0] using iterate_lineDerivOp_smulLeftCLM_sub_const L 0 T v k

end Leibniz

/-! ### Dirac Multiplier Evaluation and Coordinate Annihilation -/

section DiracLeibniz

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {Ω : Opens E} {n : ℕ∞}
  {g : E → ℝ}

/-- **Dirac multiplier evaluation**: multiplying `delta a` by any `C^n` scalar function `g`
evaluates `g` at `a`, whether `a ∈ Ω` or `a ∉ Ω`. -/
@[simp]
theorem smulLeftCLM_delta (hg : ContDiff ℝ n g) (a : E) :
    smulLeftCLM Ω ℝ n g (delta a) = g a • delta a := by
  ext φ
  simp [smulLeftCLM_apply_apply, TestFunction.smulLeftCLM_apply_apply hg]

/-- A `C^n` scalar function vanishing at `a` annihilates the Dirac mass `delta a`. -/
theorem smulLeftCLM_delta_eq_zero (hg : ContDiff ℝ n g) {a : E} (ha : g a = 0) :
    smulLeftCLM Ω ℝ n g (delta a) = 0 := by
  rw [smulLeftCLM_delta hg, ha, zero_smul]

/-- **First-order Dirac derivative multiplier law**:
`g • ∂_{v} (delta a) = g a • ∂_{v} (delta a) - (∂_{v} g)(a) • delta a`. -/
@[simp]
theorem smulLeftCLM_lineDerivOp_delta (hg : ContDiff ℝ (⊤ : ℕ∞) g) (a v : E) :
    smulLeftCLM Ω ℝ ⊤ g (∂_{v} (delta a : 𝓓'(Ω, ℝ))) =
      g a • ∂_{v} (delta a : 𝓓'(Ω, ℝ)) - lineDerivFun v g a • delta a := by
  have h := lineDerivOp_smulLeftCLM hg (delta a : 𝓓'(Ω, ℝ)) v
  have hd : smulLeftCLM Ω ℝ ⊤ g (delta a) = g a • (delta a : 𝓓'(Ω, ℝ)) :=
    smulLeftCLM_delta hg a
  have hd' :
      ∂_{v} (g a • (delta a : 𝓓'(Ω, ℝ))) = g a • ∂_{v} (delta a : 𝓓'(Ω, ℝ)) :=
    map_smul (lineDerivCLM v) (g a) (delta a)
  rw [hd, hd', smulLeftCLM_delta (Ω := Ω) (hg.lineDerivFun v) a] at h
  exact eq_sub_of_add_eq' h.symm

/-- When a smooth function `g` vanishes at `a`, multiplying `∂_{v} (delta a)` by `g` reduces to
`-(∂_{v} g)(a) • delta a`. -/
theorem smulLeftCLM_lineDerivOp_delta_of_eq_zero (hg : ContDiff ℝ (⊤ : ℕ∞) g) {a : E}
    (ha : g a = 0) (v : E) :
    smulLeftCLM Ω ℝ ⊤ g (∂_{v} (delta a : 𝓓'(Ω, ℝ))) = -(lineDerivFun v g a • delta a) := by
  rw [smulLeftCLM_lineDerivOp_delta hg, ha, zero_smul, zero_sub]

/-- Any shifted continuous linear functional `x ↦ L (x - a)` annihilates `delta a`. -/
theorem smulLeftCLM_sub_const_delta (L : E →L[ℝ] ℝ) (a : E) :
    smulLeftCLM Ω ℝ n (fun x ↦ L (x - a)) (delta a) = 0 :=
  smulLeftCLM_delta_eq_zero (L.contDiff.comp (contDiff_id.sub contDiff_const)) (by simp)

/-- Multiplying `∂_{v} (delta a)` by `x ↦ L (x - a)` yields `-(L v • delta a)`. -/
theorem smulLeftCLM_sub_const_lineDerivOp_delta (L : E →L[ℝ] ℝ) (a v : E) :
    smulLeftCLM Ω ℝ ⊤ (fun x ↦ L (x - a)) (∂_{v} (delta a : 𝓓'(Ω, ℝ))) = -(L v • delta a) := by
  have hL : ContDiff ℝ (⊤ : ℕ∞) (fun x ↦ L (x - a)) :=
    L.contDiff.comp (contDiff_id.sub contDiff_const)
  rw [smulLeftCLM_lineDerivOp_delta_of_eq_zero hL (by simp), lineDerivFun_sub_const]

/-- Multiplying the `(k + 1)`-th iterated directional derivative `(∂_{v})^[k + 1] (delta a)` by
`x ↦ L (x - a)` lowers the order to `-(((k + 1) * L v) • (∂_{v})^[k] (delta a))`. -/
theorem smulLeftCLM_sub_const_iterate_lineDerivOp_delta (L : E →L[ℝ] ℝ) (a v : E) (k : ℕ) :
    smulLeftCLM Ω ℝ ⊤ (fun x ↦ L (x - a))
        ((LineDeriv.lineDerivOp v)^[k + 1] (delta a)) =
      -(((k + 1 : ℝ) * L v) • (LineDeriv.lineDerivOp v)^[k] (delta a)) := by
  have h := iterate_lineDerivOp_smulLeftCLM_sub_const L a (delta a : 𝓓'(Ω, ℝ)) v k
  have hzero :
      (LineDeriv.lineDerivOp v)^[k + 1]
          (smulLeftCLM Ω ℝ ⊤ (fun x ↦ L (x - a)) (delta a)) = 0 := by
    rw [smulLeftCLM_sub_const_delta]
    clear h
    induction k with
    | zero => exact map_zero (lineDerivCLM v)
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih]
      exact map_zero (lineDerivCLM v)
  rw [hzero] at h
  exact eq_neg_of_add_eq_zero_left h.symm

end DiracLeibniz

section RealLineDirac

variable {Ω : Opens ℝ}

/-- On the real line, multiplying `(∂_{1})^[k + 1] (delta a)` by `x ↦ x - a` yields
`-((k + 1) • (∂_{1})^[k] (delta a))`. -/
theorem smulLeftCLM_sub_iterate_lineDerivOp_succ_delta (a : ℝ) (k : ℕ) :
    smulLeftCLM Ω ℝ ⊤ (fun x : ℝ ↦ x - a)
        ((LineDeriv.lineDerivOp (1 : ℝ))^[k + 1] (delta a)) =
      -((k + 1 : ℝ) • (LineDeriv.lineDerivOp (1 : ℝ))^[k] (delta a)) := by
  have h := smulLeftCLM_sub_const_iterate_lineDerivOp_delta (Ω := Ω)
    (ContinuousLinearMap.id ℝ ℝ) a 1 k
  simpa [mul_one] using h

/-- **Coordinate-power Dirac derivative identity (`m ≤ k`, descending factorial form)**: on `ℝ`,
`(x - a)^m • ∂_1^k δ_a = ((-1)^m * k.descFactorial m) • ∂_1^(k - m) δ_a` for `m ≤ k`. -/
theorem smulLeftCLM_sub_pow_iterate_lineDerivOp_delta_of_le (a : ℝ) {m k : ℕ} (hmk : m ≤ k) :
    smulLeftCLM Ω ℝ ⊤ (fun x : ℝ ↦ (x - a) ^ m)
        ((LineDeriv.lineDerivOp (1 : ℝ))^[k] (delta a)) =
      ((-1 : ℝ) ^ m * (Nat.descFactorial k m : ℝ)) •
        (LineDeriv.lineDerivOp (1 : ℝ))^[k - m] (delta a) := by
  induction m generalizing k with
  | zero =>
    have hpow0 : (fun x : ℝ ↦ (x - a) ^ 0) = fun _ ↦ (1 : ℝ) := by
      ext x
      simp
    rw [hpow0, smulLeftCLM_const]
    simp
  | succ m ih =>
    obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    have hmk' : m ≤ k' := Nat.le_of_succ_le_succ hmk
    have hpow :
        (fun x : ℝ ↦ (x - a) ^ (m + 1)) =
          (fun x : ℝ ↦ (x - a) ^ m) * (fun x : ℝ ↦ x - a) := by
      ext x
      exact pow_succ (x - a) m
    have hm : ContDiff ℝ (⊤ : ℕ∞) (fun x : ℝ ↦ (x - a) ^ m) :=
      (contDiff_id.sub contDiff_const).pow m
    have h1 : ContDiff ℝ (⊤ : ℕ∞) (fun x : ℝ ↦ x - a) :=
      contDiff_id.sub contDiff_const
    rw [hpow, ← smulLeftCLM_smulLeftCLM hm h1,
      smulLeftCLM_sub_iterate_lineDerivOp_succ_delta a k',
      map_neg, map_smul, ih hmk', Nat.succ_sub_succ_eq_sub, Nat.succ_descFactorial_succ,
      smul_smul, ← neg_smul]
    congr 1
    push_cast
    ring

/-- **Coordinate-power Dirac derivative identity (`m ≤ k`, factorial quotient form)**: on `ℝ`,
`(x - a)^m • ∂_1^k δ_a = ((-1)^m * (k! / (k - m)!)) • ∂_1^(k - m) δ_a` for `m ≤ k`. -/
theorem smulLeftCLM_sub_pow_iterate_lineDerivOp_delta_eq_div_factorial (a : ℝ) {m k : ℕ}
    (hmk : m ≤ k) :
    smulLeftCLM Ω ℝ ⊤ (fun x : ℝ ↦ (x - a) ^ m)
        ((LineDeriv.lineDerivOp (1 : ℝ))^[k] (delta a)) =
      ((-1 : ℝ) ^ m * ((k.factorial : ℝ) / ((k - m).factorial : ℝ))) •
        (LineDeriv.lineDerivOp (1 : ℝ))^[k - m] (delta a) := by
  rw [smulLeftCLM_sub_pow_iterate_lineDerivOp_delta_of_le a hmk, Nat.descFactorial_eq_div hmk,
    Nat.cast_div (Nat.factorial_dvd_factorial (Nat.sub_le k m))
      (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))]

/-- **Diagonal Dirac derivative evaluation (`m = k`)**: on `ℝ`,
`(x - a)^k • ∂_1^k δ_a = ((-1)^k * k!) • δ_a`. -/
theorem smulLeftCLM_sub_pow_iterate_lineDerivOp_delta_self (a : ℝ) (k : ℕ) :
    smulLeftCLM Ω ℝ ⊤ (fun x : ℝ ↦ (x - a) ^ k)
        ((LineDeriv.lineDerivOp (1 : ℝ))^[k] (delta a)) =
      ((-1 : ℝ) ^ k * (k.factorial : ℝ)) • delta a := by
  simpa [Nat.descFactorial_self] using
    smulLeftCLM_sub_pow_iterate_lineDerivOp_delta_of_le (Ω := Ω) a (le_refl k)

/-- **Coordinate-power Dirac derivative annihilation (`k < m`)**: on `ℝ`, `(x - a)^m` annihilates
`∂_1^k δ_a` whenever `k < m`. -/
theorem smulLeftCLM_sub_pow_iterate_lineDerivOp_delta_of_lt (a : ℝ) {m k : ℕ} (hkm : k < m) :
    smulLeftCLM Ω ℝ ⊤ (fun x : ℝ ↦ (x - a) ^ m)
        ((LineDeriv.lineDerivOp (1 : ℝ))^[k] (delta a)) = 0 := by
  have hpow :
      (fun x : ℝ ↦ (x - a) ^ m) =
        (fun x : ℝ ↦ (x - a) ^ (m - (k + 1))) *
          ((fun x : ℝ ↦ x - a) * (fun x : ℝ ↦ (x - a) ^ k)) := by
    ext x
    simp only [Pi.mul_apply, ← pow_succ', ← pow_add]
    rw [Nat.sub_add_cancel (Nat.succ_le_of_lt hkm)]
  have hrest : ContDiff ℝ (⊤ : ℕ∞) (fun x : ℝ ↦ (x - a) ^ (m - (k + 1))) :=
    (contDiff_id.sub contDiff_const).pow (m - (k + 1))
  have h1 : ContDiff ℝ (⊤ : ℕ∞) (fun x : ℝ ↦ x - a) :=
    contDiff_id.sub contDiff_const
  have hk : ContDiff ℝ (⊤ : ℕ∞) (fun x : ℝ ↦ (x - a) ^ k) :=
    (contDiff_id.sub contDiff_const).pow k
  have h1k : ContDiff ℝ (⊤ : ℕ∞) ((fun x : ℝ ↦ x - a) * (fun x : ℝ ↦ (x - a) ^ k)) :=
    h1.mul hk
  rw [hpow, ← smulLeftCLM_smulLeftCLM hrest h1k,
    ← smulLeftCLM_smulLeftCLM h1 hk,
    smulLeftCLM_sub_pow_iterate_lineDerivOp_delta_self a k,
    map_smul, smulLeftCLM_delta_eq_zero h1 (sub_self a), smul_zero, map_zero]

/-- **Complete coordinate-power Dirac derivative formula**: on `ℝ`, for all `a : ℝ` and
`m k : ℕ`, `(x - a)^m • ∂_1^k δ_a` equals
`((-1)^m * k.descFactorial m) • ∂_1^(k - m) δ_a` when `m ≤ k` and `0` when `k < m`. -/
theorem smulLeftCLM_sub_pow_iterate_lineDerivOp_delta (a : ℝ) (m k : ℕ) :
    smulLeftCLM Ω ℝ ⊤ (fun x : ℝ ↦ (x - a) ^ m)
        ((LineDeriv.lineDerivOp (1 : ℝ))^[k] (delta a)) =
      if m ≤ k then
        ((-1 : ℝ) ^ m * (Nat.descFactorial k m : ℝ)) •
          (LineDeriv.lineDerivOp (1 : ℝ))^[k - m] (delta a)
      else 0 := by
  split_ifs with hmk
  · exact smulLeftCLM_sub_pow_iterate_lineDerivOp_delta_of_le a hmk
  · exact smulLeftCLM_sub_pow_iterate_lineDerivOp_delta_of_lt a (Nat.lt_of_not_ge hmk)

end RealLineDirac

/-! ### Non-Vacuity Witnesses -/

section NonVacuity

/-- On any finite-dimensional real normed space, the Dirac distribution `delta a` at an interior
point `a ∈ Ω` is nonzero at every regularity order `n`. -/
theorem delta_ne_zero_of_mem {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {Ω : Opens E} {n : ℕ∞} {a : E} (ha : a ∈ Ω) :
    (delta a : 𝓓'^{n}(Ω, ℝ)) ≠ 0 := by
  obtain ⟨r, hr, hrΩ⟩ := Metric.isOpen_iff.mp Ω.isOpen a ha
  let ρ : ContDiffBump a := ⟨r / 4, r / 2, by positivity, by linarith⟩
  have hsub : tsupport (ρ : E → ℝ) ⊆ Ω := by
    rw [ρ.tsupport_eq]
    refine (Metric.closedBall_subset_ball ?_).trans hrΩ
    change r / 2 < r
    linarith
  let φ : 𝓓^{n}(Ω, ℝ) := ⟨ρ, ρ.contDiff, ρ.hasCompactSupport, hsub⟩
  intro h
  have heval : (delta a : 𝓓'^{n}(Ω, ℝ)) φ = 0 := by simp [h]
  have h1 : φ a = 1 :=
    ρ.one_of_mem_closedBall (Metric.mem_closedBall_self (by positivity))
  rw [delta_apply, h1] at heval
  exact one_ne_zero heval

/-- Concrete specialization on `ℝ`: multiplying `∂_{1} (delta 0)` by `x ↦ x` yields
`-delta 0`. -/
theorem smulLeftCLM_id_lineDerivOp_delta_zero :
    smulLeftCLM (⊤ : Opens ℝ) ℝ ⊤ (fun x : ℝ ↦ x)
        (∂_{(1 : ℝ)} (delta 0 : 𝓓'((⊤ : Opens ℝ), ℝ))) =
      -delta 0 := by
  rw [smulLeftCLM_lineDerivOp_delta (g := fun x : ℝ ↦ x) contDiff_id]
  simp

/-- Non-vacuity witness on `𝓓'((⊤ : Opens ℝ), ℝ)` exhibiting a classical distribution `T`
whose coordinate multiple `x • T` equals `-delta 0 ≠ 0`. -/
theorem exists_smulLeftCLM_lineDerivOp_delta_ne_zero :
    ∃ T : 𝓓'((⊤ : Opens ℝ), ℝ),
      smulLeftCLM (⊤ : Opens ℝ) ℝ ⊤ (fun x : ℝ ↦ x) T = -delta 0 ∧
        -(delta 0 : 𝓓'((⊤ : Opens ℝ), ℝ)) ≠ 0 :=
  ⟨∂_{(1 : ℝ)} (delta 0), smulLeftCLM_id_lineDerivOp_delta_zero,
    neg_ne_zero.mpr (delta_ne_zero_of_mem trivial)⟩

end NonVacuity

end Distribution

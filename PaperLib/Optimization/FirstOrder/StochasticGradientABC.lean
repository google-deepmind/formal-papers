/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.SecondOrder.SecondOrderStationarity
public import PaperLib.Optimization.FirstOrder.Smoothness
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.ProductMeasure

import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Independence.DisjointBlocks

/-!
# Stochastic Gradient Descent under the Expected-Smoothness ABC Condition

Nonconvex stochastic gradient descent (SGD) convergence theory under the general `(A, B, C)`
expected-smoothness second-moment condition of Khaled and Richtárik (2020, Corollary 1) on an
arbitrary real Hilbert space, together with finite-sum variance decomposition for pairwise
independent Hilbert-space random vectors and non-vacuity / sharpness witnesses.

## Main declarations

* `Optimization.IsStochasticGradABC`, `Optimization.isStochasticGradABC_def`,
  `Optimization.isStochasticGradABC_iff`: unbiasedness and `(A, B, C)` second-moment condition
  $\mathbb{E}[\|G(x, \xi)\|^2] \le 2 A (f(x) - f_{\mathrm{low}}) + B \|\nabla f(x)\|^2 + C$.
* `Optimization.integral_norm_sq_eq_norm_integral_sq_add_variance`,
  `Optimization.integral_inner_eq_inner_integral_of_indepFun`,
  `Optimization.integral_norm_sum_sq_sub_integral_eq_of_indepFun`,
  `Optimization.integral_norm_sum_sq_of_indepFun`: variance identity and additivity of variance for
  pairwise independent square-integrable random vectors in a Hilbert space.
* `Optimization.sgdStepSize`, `Optimization.sgdStepSize_def`, `Optimization.sgdStepSize_A_zero`,
  `Optimization.sgdStepSize_pos`, `Optimization.sgdStepSize_mul_B_le_one`,
  `Optimization.sgdStepSize_mul_C_le_half_eps`, `Optimization.sgdStepSize_sq_mul_A_K_le_one`,
  `Optimization.sgdIterates`, `Optimization.sgdIterates_zero`, `Optimization.sgdIterates_succ`:
  guarded Khaled–Richtárik stepsize and SGD iteration sequence.
* `Optimization.bernoulli_one_add_inv_pow_ge`, `Optimization.sum_abcWeight_ge_half_mul`,
  `Optimization.abc_scalar_weighted_bound`, `Optimization.abc_scalar_avg_bound_of_A_zero`,
  `Optimization.integral_sub_fLow_succ_le_of_abc`,
  `Optimization.sgdIterates_memLp_and_descent`: deterministic geometric-weight telescoping and
  stochastic one-step ABC descent.
* `Optimization.sgd_abc_convergence_of_iIndepFun`, `Optimization.sgd_abc_convergence_infinitePi`,
  `Optimization.sgd_bc_avg_convergence_of_iIndepFun`,
  `Optimization.sgd_bc_avg_convergence_infinitePi`: Khaled–Richtárik `12`-constant minimum-iterate
  rate and `A = 0` exact average-iterate rate (`8`-constant form for `B = 2`).
* `Optimization.exists_sgd_abc_gaussian_witness`, `Optimization.not_sgd_abc_without_stepsize_cap`:
  nontrivial positive and sharpness witnesses.

## References

* Artavazd Maranjyan, Omar Shaikh Omar, Peter Richtárik, *MindFlayer SGD: Efficient Parallel SGD
  in the Presence of Heterogeneous and Random Worker Compute Times*, arXiv:2410.04285 (2025)
  (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace

namespace Optimization

/-! ### The `(A, B, C)` second-moment stochastic gradient condition -/

section ABCCondition

variable {E Ω : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {m : MeasurableSpace Ω}

/-- Unbiased stochastic gradient estimator `G : E → Ω → E` satisfying the `(A, B, C)`
expected-smoothness second-moment condition with respect to probability measure `μ`:
`0 ≤ A`, `0 ≤ B`, `0 ≤ C`, `MemLp (G x) 2 μ`, `∫ ω, G x ω ∂μ = gradf x`, and
`∫ ω, ‖G x ω‖ ^ 2 ∂μ ≤ 2 * A * (f x - fLow) + B * ‖gradf x‖ ^ 2 + C` for all `x`. -/
def IsStochasticGradABC (f : E → ℝ) (gradf : E → E) (fLow A B C : ℝ)
    (G : E → Ω → E) (μ : Measure Ω) : Prop :=
  0 ≤ A ∧ 0 ≤ B ∧ 0 ≤ C ∧
    (∀ x : E, MemLp (G x) 2 μ) ∧
    (∀ x : E, ∫ ω, G x ω ∂μ = gradf x) ∧
    (∀ x : E, ∫ ω, ‖G x ω‖ ^ 2 ∂μ ≤ 2 * A * (f x - fLow) + B * ‖gradf x‖ ^ 2 + C)

/-- Definitional expansion of `Optimization.IsStochasticGradABC`. -/
theorem isStochasticGradABC_def (f : E → ℝ) (gradf : E → E) (fLow A B C : ℝ)
    (G : E → Ω → E) (μ : Measure Ω) :
    IsStochasticGradABC f gradf fLow A B C G μ =
      (0 ≤ A ∧ 0 ≤ B ∧ 0 ≤ C ∧
        (∀ x : E, MemLp (G x) 2 μ) ∧
        (∀ x : E, ∫ ω, G x ω ∂μ = gradf x) ∧
        (∀ x : E, ∫ ω, ‖G x ω‖ ^ 2 ∂μ ≤ 2 * A * (f x - fLow) + B * ‖gradf x‖ ^ 2 + C)) := by
  rfl

/-- Equational characterization of `Optimization.IsStochasticGradABC`. -/
@[simp, grind =]
theorem isStochasticGradABC_iff {f : E → ℝ} {gradf : E → E} {fLow A B C : ℝ}
    {G : E → Ω → E} {μ : Measure Ω} :
    IsStochasticGradABC f gradf fLow A B C G μ ↔
      0 ≤ A ∧ 0 ≤ B ∧ 0 ≤ C ∧
        (∀ x : E, MemLp (G x) 2 μ) ∧
        (∀ x : E, ∫ ω, G x ω ∂μ = gradf x) ∧
        (∀ x : E, ∫ ω, ‖G x ω‖ ^ 2 ∂μ ≤ 2 * A * (f x - fLow) + B * ‖gradf x‖ ^ 2 + C) := by
  rfl

namespace IsStochasticGradABC

variable {f : E → ℝ} {gradf : E → E} {fLow A B C : ℝ} {G : E → Ω → E} {μ : Measure Ω}

theorem nonneg_A (h : IsStochasticGradABC f gradf fLow A B C G μ) : 0 ≤ A := h.1

theorem nonneg_B (h : IsStochasticGradABC f gradf fLow A B C G μ) : 0 ≤ B := h.2.1

theorem nonneg_C (h : IsStochasticGradABC f gradf fLow A B C G μ) : 0 ≤ C := h.2.2.1

theorem memLp (h : IsStochasticGradABC f gradf fLow A B C G μ) (x : E) : MemLp (G x) 2 μ :=
  h.2.2.2.1 x

theorem integral_eq (h : IsStochasticGradABC f gradf fLow A B C G μ) (x : E) :
    ∫ ω, G x ω ∂μ = gradf x := h.2.2.2.2.1 x

theorem integral_norm_sq_le (h : IsStochasticGradABC f gradf fLow A B C G μ) (x : E) :
    ∫ ω, ‖G x ω‖ ^ 2 ∂μ ≤ 2 * A * (f x - fLow) + B * ‖gradf x‖ ^ 2 + C := h.2.2.2.2.2 x

/-- Monotonicity of `IsStochasticGradABC` in larger constants `A ≤ A'`, `B ≤ B'`, `C ≤ C'` when
`fLow ≤ f x` everywhere. -/
theorem mono (h : IsStochasticGradABC f gradf fLow A B C G μ)
    (hlow : ∀ x : E, fLow ≤ f x) {A' B' C' : ℝ} (hA : A ≤ A') (hB : B ≤ B') (hC : C ≤ C') :
    IsStochasticGradABC f gradf fLow A' B' C' G μ := by
  refine ⟨h.nonneg_A.trans hA, h.nonneg_B.trans hB, h.nonneg_C.trans hC,
    h.memLp, h.integral_eq, fun x ↦ ?_⟩
  have hf_nn : 0 ≤ f x - fLow := sub_nonneg.2 (hlow x)
  have h1 : 2 * A * (f x - fLow) ≤ 2 * A' * (f x - fLow) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hA (by norm_num)) hf_nn
  have h2 : B * ‖gradf x‖ ^ 2 ≤ B' * ‖gradf x‖ ^ 2 :=
    mul_le_mul_of_nonneg_right hB (sq_nonneg _)
  linarith [h.integral_norm_sq_le x]

end IsStochasticGradABC

end ABCCondition

/-! ### Variance identity and variance additivity for independent Hilbert-space vectors -/

section RealInnerSL

private noncomputable def realInnerSL (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] : E →L[ℝ] E →L[ℝ] ℝ :=
  LinearMap.mkContinuous₂
    { toFun := fun x ↦
        { toFun := fun y ↦ ⟪x, y⟫
          map_add' := fun y z ↦ inner_add_right x y z
          map_smul' := fun c y ↦ real_inner_smul_right x y c }
      map_add' := fun x y ↦ by ext z; exact inner_add_left x y z
      map_smul' := fun c x ↦ by ext z; exact real_inner_smul_left x z c }
    1 (fun x y ↦ by simpa using abs_real_inner_le_norm x y)

@[simp]
private lemma realInnerSL_apply {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x y : E) : realInnerSL E x y = ⟪x, y⟫ := rfl

end RealInnerSL

section VarianceDecomposition

variable {E Ω : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {m : MeasurableSpace Ω} {P : Measure Ω}

/-- Variance identity for a square-integrable Hilbert-space random vector:
`E[‖X‖²] = ‖E[X]‖² + E[‖X - E[X]‖²]`. -/
theorem integral_norm_sq_eq_norm_integral_sq_add_variance [IsProbabilityMeasure P]
    {X : Ω → E} (hX : MemLp X 2 P) :
    ∫ ω, ‖X ω‖ ^ 2 ∂P = ‖∫ ω, X ω ∂P‖ ^ 2 + ∫ ω, ‖X ω - ∫ ω', X ω' ∂P‖ ^ 2 ∂P := by
  set mX : E := ∫ ω', X ω' ∂P
  have hX_int : Integrable X P := hX.integrable one_le_two
  have hX_sq : Integrable (fun ω ↦ ‖X ω‖ ^ 2) P := hX.integrable_norm_pow (by norm_num)
  have hmX_mem : MemLp (fun _ : Ω ↦ mX) 2 P := memLp_const mX
  have hlin : Integrable (fun ω ↦ ⟪X ω, mX⟫) P :=
    memLp_one_iff_integrable.mp ((realInnerSL E).memLp_of_bilin 1 hX hmX_mem)
  have hinner_int : ∫ ω, ⟪X ω, mX⟫ ∂P = ⟪mX, mX⟫ := by
    rw [show (fun ω ↦ ⟪X ω, mX⟫) = fun ω ↦ ⟪mX, X ω⟫ from
      funext fun ω ↦ real_inner_comm mX (X ω), integral_inner hX_int mX, real_inner_comm]
  have hconst_int : Integrable (fun _ : Ω ↦ ‖mX‖ ^ 2) P := integrable_const _
  have hdecomp :
      (fun ω ↦ ‖X ω - mX‖ ^ 2) =
        fun ω ↦ (‖X ω‖ ^ 2 - 2 * ⟪X ω, mX⟫) + ‖mX‖ ^ 2 := by
    ext ω
    simp [norm_sub_sq_real]
  have h1 := integral_add (hX_sq.sub (hlin.const_mul 2)) hconst_int
  have h2 := integral_sub hX_sq (hlin.const_mul 2)
  dsimp only [Pi.add_apply, Pi.sub_apply] at h1 h2
  rw [hdecomp, h1, h2, integral_const_mul, hinner_int,
    real_inner_self_eq_norm_sq, integral_const, probReal_univ, one_smul]
  ring

/-- Inner product expectation of two independent square-integrable Hilbert-space random vectors
factors as the inner product of their expectations. -/
theorem integral_inner_eq_inner_integral_of_indepFun [IsProbabilityMeasure P]
    [MeasurableSpace E] [BorelSpace E]
    {X Y : Ω → E} (hXY : IndepFun X Y P) (hX : MemLp X 2 P) (hY : MemLp Y 2 P) :
    ∫ ω, ⟪X ω, Y ω⟫ ∂P = ⟪∫ ω, X ω ∂P, ∫ ω, Y ω ∂P⟫ :=
  hXY.integral_bilin (hX.integrable one_le_two) (hY.integrable one_le_two) (realInnerSL E)

/-- Variance of a finite sum of pairwise independent square-integrable Hilbert-space random
vectors equals the sum of their variances. -/
theorem integral_norm_sum_sq_sub_integral_eq_of_indepFun [IsProbabilityMeasure P]
    [MeasurableSpace E] [BorelSpace E] {ι : Type*} [Fintype ι]
    {X : ι → Ω → E} (hIndep : Pairwise fun i j ↦ IndepFun (X i) (X j) P)
    (hX : ∀ i : ι, MemLp (X i) 2 P) :
    ∫ ω, ‖(∑ i : ι, X i ω) - ∑ i : ι, ∫ ω', X i ω' ∂P‖ ^ 2 ∂P =
      ∑ i : ι, ∫ ω, ‖X i ω - ∫ ω', X i ω' ∂P‖ ^ 2 ∂P := by
  classical
  let Y : ι → Ω → E := fun i ω ↦ X i ω - ∫ ω', X i ω' ∂P
  have hY_mem : ∀ i : ι, MemLp (Y i) 2 P := fun i ↦ (hX i).sub (memLp_const _)
  have hY_mean : ∀ i : ι, ∫ ω, Y i ω ∂P = 0 := fun i ↦ by
    simp [Y, integral_sub ((hX i).integrable one_le_two) (integrable_const _)]
  have hY_indep : Pairwise fun i j ↦ IndepFun (Y i) (Y j) P := by
    intro i j hij
    have hsub : ∀ c : E, Measurable (fun v : E ↦ v - c) := fun c ↦
      (continuous_id.sub continuous_const).measurable
    exact (hIndep hij).comp (hsub _) (hsub _)
  have hY_cross : ∀ i j : ι, i ≠ j → ∫ ω, ⟪Y i ω, Y j ω⟫ ∂P = 0 := fun i j hij ↦ by
    rw [integral_inner_eq_inner_integral_of_indepFun (hY_indep hij) (hY_mem i) (hY_mem j),
      hY_mean i, inner_zero_left]
  have hsum_eq :
      (fun ω ↦ ‖(∑ i : ι, X i ω) - ∑ i : ι, ∫ ω', X i ω' ∂P‖ ^ 2) =
        fun ω ↦ ∑ i : ι, ∑ j : ι, ⟪Y i ω, Y j ω⟫ := by
    ext ω
    have hdiff : (∑ i : ι, X i ω) - ∑ i : ι, ∫ ω', X i ω' ∂P = ∑ i : ι, Y i ω := by
      rw [← Finset.sum_sub_distrib]
    rw [hdiff, ← real_inner_self_eq_norm_sq, sum_inner]
    exact Finset.sum_congr rfl fun i _ ↦ inner_sum _ _ _
  have hij_int : ∀ i j : ι, Integrable (fun ω ↦ ⟪Y i ω, Y j ω⟫) P := fun i j ↦
    memLp_one_iff_integrable.mp ((realInnerSL E).memLp_of_bilin 1 (hY_mem i) (hY_mem j))
  rw [hsum_eq, integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hij_int i j]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_finsetSum _ fun j _ ↦ hij_int i j,
    Finset.sum_eq_single i (fun j _ hji ↦ hY_cross i j hji.symm) (by simp)]
  simp_rw [real_inner_self_eq_norm_sq, Y]

/-- Second moment of a finite sum of pairwise independent square-integrable Hilbert-space random
vectors decomposes as squared norm of the mean plus sum of individual variances. -/
theorem integral_norm_sum_sq_of_indepFun [IsProbabilityMeasure P]
    [MeasurableSpace E] [BorelSpace E] {ι : Type*} [Fintype ι]
    {X : ι → Ω → E} (hIndep : Pairwise fun i j ↦ IndepFun (X i) (X j) P)
    (hX : ∀ i : ι, MemLp (X i) 2 P) :
    ∫ ω, ‖∑ i : ι, X i ω‖ ^ 2 ∂P =
      ‖∑ i : ι, ∫ ω, X i ω ∂P‖ ^ 2 +
        ∑ i : ι, (∫ ω, ‖X i ω‖ ^ 2 ∂P - ‖∫ ω, X i ω ∂P‖ ^ 2) := by
  have hsum_mem : MemLp (fun ω ↦ ∑ i : ι, X i ω) 2 P := by
    have hsum_eq : (fun ω ↦ ∑ i : ι, X i ω) = ∑ i ∈ (Finset.univ : Finset ι), X i :=
      funext fun ω ↦ by simp
    rw [hsum_eq]
    exact memLp_finsetSum' Finset.univ fun i _ ↦ hX i
  have hsum_int : ∫ ω, ∑ i : ι, X i ω ∂P = ∑ i : ι, ∫ ω, X i ω ∂P :=
    integral_finsetSum _ fun i _ ↦ (hX i).integrable one_le_two
  rw [integral_norm_sq_eq_norm_integral_sq_add_variance hsum_mem, hsum_int,
    integral_norm_sum_sq_sub_integral_eq_of_indepFun hIndep hX]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  linarith [integral_norm_sq_eq_norm_integral_sq_add_variance (hX i)]

end VarianceDecomposition

/-! ### Guarded Khaled–Richtárik stepsize and SGD iterates -/

section StepsizeAndIterates

/-- Guarded Khaled–Richtárik stepsize for `(A, B, C)` SGD with `0 < L`, `0 < B`, `0 < ε`:
`min { 1 / √(L A K), 1 / (L B), ε / (2 L C) }`, automatically omitting any `+∞` branch when
`A = 0`, `K = 0`, or `C = 0` (`1 / (L B)` bounds those cases harmlessly). -/
noncomputable def sgdStepSize (L A B C ε : ℝ) (K : ℕ) : ℝ :=
  min (if 0 < L * A * K then (Real.sqrt (L * A * K))⁻¹ else (L * B)⁻¹)
    (min (L * B)⁻¹ (if 0 < L * C then ε / (2 * L * C) else (L * B)⁻¹))

/-- Definitional expansion of `Optimization.sgdStepSize`. -/
theorem sgdStepSize_def (L A B C ε : ℝ) (K : ℕ) :
    sgdStepSize L A B C ε K =
      min (if 0 < L * A * K then (Real.sqrt (L * A * K))⁻¹ else (L * B)⁻¹)
        (min (L * B)⁻¹ (if 0 < L * C then ε / (2 * L * C) else (L * B)⁻¹)) := by
  rfl

/-- When `A = 0`, `sgdStepSize L 0 B C ε K` simplifies to `min (1 / (L B)) (ε / (2 L C))` (or
`1 / (L B)` when `C ≤ 0`). -/
theorem sgdStepSize_A_zero (L B C ε : ℝ) (K : ℕ) :
    sgdStepSize L 0 B C ε K =
      min (L * B)⁻¹ (if 0 < L * C then ε / (2 * L * C) else (L * B)⁻¹) := by
  rw [sgdStepSize_def]
  simp only [mul_zero, zero_mul, lt_self_iff_false, ↓reduceIte, min_eq_right_iff]
  exact min_le_left _ _

theorem sgdStepSize_pos {L A B C ε : ℝ} {K : ℕ} (hL : 0 < L) (hB : 0 < B) (hε : 0 < ε) :
    0 < sgdStepSize L A B C ε K := by
  rw [sgdStepSize_def]
  refine lt_min ?_ (lt_min (inv_pos.2 (mul_pos hL hB)) ?_)
  · split_ifs with h
    · exact inv_pos.2 (Real.sqrt_pos.2 h)
    · exact inv_pos.2 (mul_pos hL hB)
  · split_ifs with h
    · have hden : 0 < 2 * L * C := by
        rw [mul_assoc]
        exact mul_pos two_pos h
      exact div_pos hε hden
    · exact inv_pos.2 (mul_pos hL hB)

theorem sgdStepSize_mul_B_le_one {L A B C ε : ℝ} {K : ℕ} (hL : 0 < L) (hB : 0 < B) :
    L * B * sgdStepSize L A B C ε K ≤ 1 := by
  have hle : sgdStepSize L A B C ε K ≤ (L * B)⁻¹ := by
    rw [sgdStepSize_def]
    exact (min_le_right _ _).trans (min_le_left _ _)
  calc L * B * sgdStepSize L A B C ε K
      ≤ L * B * (L * B)⁻¹ := mul_le_mul_of_nonneg_left hle (mul_pos hL hB).le
    _ = 1 := mul_inv_cancel₀ (mul_pos hL hB).ne'

private lemma sgdStepSize_cases {L A B C ε : ℝ} {K : ℕ} :
    sgdStepSize L A B C ε K = (L * B)⁻¹ ∨
      (0 < L * A * K ∧ sgdStepSize L A B C ε K = (Real.sqrt (L * A * K))⁻¹) ∨
      (0 < L * C ∧ sgdStepSize L A B C ε K = ε / (2 * L * C)) := by
  rw [sgdStepSize_def]
  rcases min_cases (if 0 < L * A * K then (Real.sqrt (L * A * K))⁻¹ else (L * B)⁻¹)
      (min (L * B)⁻¹ (if 0 < L * C then ε / (2 * L * C) else (L * B)⁻¹)) with
    ⟨hm, _⟩ | ⟨hm, _⟩
  · rw [hm]
    split_ifs with hLAK
    · exact Or.inr (Or.inl ⟨hLAK, rfl⟩)
    · exact Or.inl rfl
  · rw [hm]
    rcases min_cases (L * B)⁻¹ (if 0 < L * C then ε / (2 * L * C) else (L * B)⁻¹) with
      ⟨hm2, _⟩ | ⟨hm2, _⟩
    · exact Or.inl hm2
    · rw [hm2]
      split_ifs with hLC
      · exact Or.inr (Or.inr ⟨hLC, rfl⟩)
      · exact Or.inl rfl

theorem sgdStepSize_mul_C_le_half_eps {L A B C ε : ℝ} {K : ℕ} (hL : 0 < L) (hC : 0 ≤ C)
    (hε : 0 < ε) :
    L * C * sgdStepSize L A B C ε K ≤ ε / 2 := by
  rcases hC.eq_or_lt with rfl | hCpos
  · rw [mul_zero, zero_mul]
    exact div_nonneg hε.le zero_le_two
  · have hLC : 0 < L * C := mul_pos hL hCpos
    have hle : sgdStepSize L A B C ε K ≤ ε / (2 * L * C) := by
      rw [sgdStepSize_def]
      refine (min_le_right _ _).trans ((min_le_right _ _).trans ?_)
      simp [hLC]
    calc L * C * sgdStepSize L A B C ε K
        ≤ L * C * (ε / (2 * L * C)) := mul_le_mul_of_nonneg_left hle hLC.le
      _ = ε / 2 := by field_simp [hLC.ne']

theorem sgdStepSize_sq_mul_A_K_le_one {L A B C ε : ℝ} {K : ℕ} (hL : 0 < L) (hA : 0 ≤ A)
    (hB : 0 < B) (hε : 0 < ε) :
    L * A * (K : ℝ) * (sgdStepSize L A B C ε K) ^ 2 ≤ 1 := by
  rcases eq_or_lt_of_le (mul_nonneg (mul_nonneg hL.le hA) (Nat.cast_nonneg K)) with h0 | hpos
  · rw [← h0, zero_mul]; exact zero_le_one
  · have hle : sgdStepSize L A B C ε K ≤ (Real.sqrt (L * A * K))⁻¹ := by
      rw [sgdStepSize_def]
      exact (min_le_left _ _).trans_eq (by simp [hpos])
    have hnn : 0 ≤ sgdStepSize L A B C ε K := (sgdStepSize_pos hL hB hε).le
    have hsq : (sgdStepSize L A B C ε K) ^ 2 ≤ ((Real.sqrt (L * A * K))⁻¹) ^ 2 :=
      pow_le_pow_left₀ hnn hle 2
    rw [inv_pow, Real.sq_sqrt hpos.le] at hsq
    calc L * A * (K : ℝ) * (sgdStepSize L A B C ε K) ^ 2
        ≤ L * A * (K : ℝ) * (L * A * K)⁻¹ := mul_le_mul_of_nonneg_left hsq hpos.le
      _ = 1 := mul_inv_cancel₀ hpos.ne'

/-- SGD iterate sequence `x_{k+1} = x_k - γ • G(x_k, ξ_k)` driven by sample stream `ξ`. -/
noncomputable def sgdIterates {E Ω Ωs : Type*} [Sub E] [SMul ℝ E]
    (x₀ : Ω → E) (G : E → Ωs → E) (γ : ℝ) (ξ : ℕ → Ω → Ωs) : ℕ → Ω → E
  | 0, ω => x₀ ω
  | k + 1, ω => sgdIterates x₀ G γ ξ k ω - γ • G (sgdIterates x₀ G γ ξ k ω) (ξ k ω)

@[simp]
theorem sgdIterates_zero {E Ω Ωs : Type*} [Sub E] [SMul ℝ E]
    (x₀ : Ω → E) (G : E → Ωs → E) (γ : ℝ) (ξ : ℕ → Ω → Ωs) (ω : Ω) :
    sgdIterates x₀ G γ ξ 0 ω = x₀ ω := by rfl

@[simp]
theorem sgdIterates_succ {E Ω Ωs : Type*} [Sub E] [SMul ℝ E]
    (x₀ : Ω → E) (G : E → Ωs → E) (γ : ℝ) (ξ : ℕ → Ω → Ωs) (k : ℕ) (ω : Ω) :
    sgdIterates x₀ G γ ξ (k + 1) ω =
      sgdIterates x₀ G γ ξ k ω - γ • G (sgdIterates x₀ G γ ξ k ω) (ξ k ω) := by rfl

end StepsizeAndIterates

/-! ### Deterministic ABC telescoping and one-step stochastic descent -/

section DeterministicTelescoping

/-- Bernoulli lower bound: `(2 : ℝ) ≤ (1 + (K : ℝ)⁻¹) ^ K` for all integers `K ≥ 1`. -/
theorem bernoulli_one_add_inv_pow_ge {K : ℕ} (hK : 1 ≤ K) :
    (2 : ℝ) ≤ (1 + (K : ℝ)⁻¹) ^ K := by
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.2 (by omega)
  have hle : (-2 : ℝ) ≤ (K : ℝ)⁻¹ := by linarith [inv_pos.2 hKpos]
  have hbern := one_add_mul_le_pow hle K
  have hKmul : (K : ℝ) * (K : ℝ)⁻¹ = 1 := mul_inv_cancel₀ hKpos.ne'
  linarith

/-- Geometric weight sum lower bound: if `K ≥ 1` and `0 ≤ u ≤ (K : ℝ)⁻¹`, then the weights
`w_k = ((1 + u) ^ (k + 1))⁻¹` satisfy `K / 2 ≤ ∑ k < K, w_k`. -/
theorem sum_abcWeight_ge_half_mul {K : ℕ} (hK : 1 ≤ K) {u : ℝ} (hu0 : 0 ≤ u)
    (huK : u ≤ (K : ℝ)⁻¹) :
    (K : ℝ) / 2 ≤ ∑ k ∈ Finset.range K, ((1 + u) ^ (k + 1))⁻¹ := by
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.2 (by omega)
  let q : ℝ := (1 + (K : ℝ)⁻¹)⁻¹
  have hq_pos : 0 < q := inv_pos.2 (by positivity)
  have hq_lt_one : q < 1 := by
    rw [inv_lt_one₀ (by positivity)]
    linarith [inv_pos.2 hKpos]
  have hterm : ∀ k ∈ Finset.range K, q ^ (k + 1) ≤ ((1 + u) ^ (k + 1))⁻¹ := by
    intro k _
    rw [← inv_pow]
    exact pow_le_pow_left₀ hq_pos.le (inv_anti₀ (by linarith) (by linarith)) (k + 1)
  have hgeom : ∑ k ∈ Finset.range K, q ^ (k + 1) = q * (1 - q ^ K) / (1 - q) := by
    have hsum : ∑ k ∈ Finset.range K, q ^ (k + 1) = q * ∑ k ∈ Finset.range K, q ^ k := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [pow_succ']
    rw [hsum, geom_sum_eq hq_lt_one.ne]
    have hne1 : q - 1 ≠ 0 := sub_ne_zero.2 hq_lt_one.ne
    have hne2 : 1 - q ≠ 0 := sub_ne_zero.2 hq_lt_one.ne'
    field_simp [hne1, hne2]
    ring
  have hq_ratio : q / (1 - q) = (K : ℝ) := by
    dsimp [q]
    have h1 : 1 + (K : ℝ)⁻¹ ≠ 0 := by positivity
    field_simp [hKpos.ne', h1]
    ring
  have hqK_le : q ^ K ≤ 1 / 2 := by
    rw [show q ^ K = ((1 + (K : ℝ)⁻¹) ^ K)⁻¹ by simp [q, inv_pow], one_div]
    exact inv_anti₀ zero_lt_two (bernoulli_one_add_inv_pow_ge hK)
  have hlower : (K : ℝ) / 2 ≤ q * (1 - q ^ K) / (1 - q) := by
    rw [show q * (1 - q ^ K) / (1 - q) = (q / (1 - q)) * (1 - q ^ K) by ring, hq_ratio]
    nlinarith
  exact hlower.trans (hgeom ▸ Finset.sum_le_sum hterm)

/-- Scalar weighted telescoping bound for any `(A, B, C)` descent recurrence: if `K ≥ 1`,
`0 ≤ u ≤ (K : ℝ)⁻¹`, `0 < γ`, `∀ k, 0 ≤ δ k`, `∀ k, 0 ≤ r k`, and
`δ (k + 1) ≤ (1 + u) * δ k - (γ / 2) * r k + (L * γ ^ 2 * C) / 2`, then some index `k < K`
satisfies `r k ≤ 4 * δ 0 / (γ * K) + L * γ * C`. -/
theorem abc_scalar_weighted_bound {δ r : ℕ → ℝ} {L γ u C : ℝ} {K : ℕ}
    (hK : 1 ≤ K) (hγ : 0 < γ) (hu0 : 0 ≤ u) (huK : u ≤ (K : ℝ)⁻¹)
    (hδ : ∀ k, 0 ≤ δ k)
    (hstep : ∀ k < K, δ (k + 1) ≤ (1 + u) * δ k - (γ / 2) * r k + (L * γ ^ 2 * C) / 2) :
    ∃ k < K, r k ≤ 4 * δ 0 / (γ * K) + L * γ * C := by
  let w : ℕ → ℝ := fun k ↦ ((1 + u) ^ (k + 1))⁻¹
  have hw_pos : ∀ k, 0 < w k := fun k ↦ inv_pos.2 (pow_pos (by linarith) _)
  let W : ℝ := ∑ k ∈ Finset.range K, w k
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.2 (by omega)
  have hW_ge : (K : ℝ) / 2 ≤ W := sum_abcWeight_ge_half_mul hK hu0 huK
  have hW_pos : 0 < W := lt_of_lt_of_le (by positivity) hW_ge
  have htele : ∀ k < K, (γ / 2) * (w k * r k) ≤
      ((1 + u) ^ k)⁻¹ * δ k - w k * δ (k + 1) + (L * γ ^ 2 * C / 2) * w k := by
    intro k hk
    have hmul := mul_le_mul_of_nonneg_left (hstep k hk) (hw_pos k).le
    have hpow_ne : (1 + u) ^ k ≠ 0 := pow_ne_zero _ (by linarith)
    have hcancel : w k * ((1 + u) * δ k) = ((1 + u) ^ k)⁻¹ * δ k := by
      dsimp [w]
      rw [pow_succ']
      field_simp [hpow_ne]
    nlinarith
  have hsum_le : (γ / 2) * ∑ k ∈ Finset.range K, w k * r k ≤
      δ 0 - w (K - 1) * δ K + (L * γ ^ 2 * C / 2) * W := by
    rw [Finset.mul_sum]
    have h1 := Finset.sum_le_sum fun k hk ↦ htele k (Finset.mem_range.1 hk)
    have hsplit :
        ∑ k ∈ Finset.range K,
            (((1 + u) ^ k)⁻¹ * δ k - w k * δ (k + 1) + (L * γ ^ 2 * C / 2) * w k) =
          (∑ k ∈ Finset.range K, (((1 + u) ^ k)⁻¹ * δ k - ((1 + u) ^ (k + 1))⁻¹ * δ (k + 1))) +
            (L * γ ^ 2 * C / 2) * W := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    have htel :
        ∑ k ∈ Finset.range K, (((1 + u) ^ k)⁻¹ * δ k - ((1 + u) ^ (k + 1))⁻¹ * δ (k + 1)) =
          δ 0 - w (K - 1) * δ K := by
      rw [Finset.sum_range_sub' (fun k ↦ ((1 + u) ^ k)⁻¹ * δ k) K]
      simp only [pow_zero, inv_one, one_mul, w, Nat.sub_add_cancel hK]
    rw [hsplit, htel] at h1
    exact h1
  have hnonneg_tail : 0 ≤ w (K - 1) * δ K := mul_nonneg (hw_pos _).le (hδ K)
  have hsum_num : ∑ k ∈ Finset.range K, w k * r k ≤ 2 * δ 0 / γ + L * γ * C * W := by
    have h2 : (γ / 2) * ∑ k ∈ Finset.range K, w k * r k ≤ δ 0 + (L * γ ^ 2 * C / 2) * W := by
      linarith
    have hdiv := mul_le_mul_of_nonneg_left h2 (inv_nonneg.2 (by positivity : (0 : ℝ) ≤ γ / 2))
    rw [inv_mul_cancel_left₀ (by positivity)] at hdiv
    calc ∑ k ∈ Finset.range K, w k * r k
        ≤ (γ / 2)⁻¹ * (δ 0 + (L * γ ^ 2 * C / 2) * W) := hdiv
      _ = 2 * δ 0 / γ + L * γ * C * W := by field_simp [hγ.ne']
  have havg_le : (∑ k ∈ Finset.range K, w k * r k) / W ≤ 4 * δ 0 / (γ * K) + L * γ * C := by
    calc (∑ k ∈ Finset.range K, w k * r k) / W
        ≤ (2 * δ 0 / γ + L * γ * C * W) / W := div_le_div_of_nonneg_right hsum_num hW_pos.le
      _ = (2 * δ 0 / γ) / W + L * γ * C := by field_simp [hW_pos.ne']
      _ ≤ (2 * δ 0 / γ) / ((K : ℝ) / 2) + L * γ * C := by
          gcongr
          exact div_nonneg (mul_nonneg zero_le_two (hδ 0)) hγ.le
      _ = 4 * δ 0 / (γ * K) + L * γ * C := by
          field_simp [hγ.ne', hKpos.ne']
          ring
  by_contra hnone
  push Not at hnone
  have hgt : (4 * δ 0 / (γ * K) + L * γ * C) * W < ∑ k ∈ Finset.range K, w k * r k := by
    calc (4 * δ 0 / (γ * K) + L * γ * C) * W
        = ∑ k ∈ Finset.range K, w k * (4 * δ 0 / (γ * K) + L * γ * C) := by
          rw [← Finset.sum_mul, mul_comm]
      _ < ∑ k ∈ Finset.range K, w k * r k :=
          Finset.sum_lt_sum (fun k hk ↦ mul_le_mul_of_nonneg_left
            (hnone k (Finset.mem_range.1 hk)).le (hw_pos k).le)
            ⟨0, Finset.mem_range.2 (by omega),
              mul_lt_mul_of_pos_left (hnone 0 (by omega)) (hw_pos 0)⟩
  rw [← lt_div_iff₀ hW_pos] at hgt
  linarith

/-- Average-iterate telescoping bound for `A = 0` (`u = 0`): if `K ≥ 1`, `0 < γ`,
`∀ k < K, δ (k + 1) ≤ δ k - (γ / 2) * r k + (L * γ ^ 2 * C) / 2`, and `0 ≤ δ K`, then
`K⁻¹ * ∑ k < K, r k ≤ 2 * δ 0 / (γ * K) + L * γ * C`. -/
theorem abc_scalar_avg_bound_of_A_zero {δ r : ℕ → ℝ} {L γ C : ℝ} {K : ℕ}
    (hK : 1 ≤ K) (hγ : 0 < γ) (hδK : 0 ≤ δ K)
    (hstep : ∀ k < K, δ (k + 1) ≤ δ k - (γ / 2) * r k + (L * γ ^ 2 * C) / 2) :
    (K : ℝ)⁻¹ * ∑ k ∈ Finset.range K, r k ≤ 2 * δ 0 / (γ * K) + L * γ * C := by
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.2 (by omega)
  have hsum : (γ / 2) * ∑ k ∈ Finset.range K, r k ≤ δ 0 - δ K + K * ((L * γ ^ 2 * C) / 2) := by
    rw [Finset.mul_sum]
    have h1 := Finset.sum_le_sum fun k hk ↦ show (γ / 2) * r k ≤
        (δ k - δ (k + 1)) + (L * γ ^ 2 * C) / 2 by linarith [hstep k (Finset.mem_range.1 hk)]
    rw [Finset.sum_add_distrib, Finset.sum_range_sub' δ K, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul] at h1
    exact h1
  have h2 : (γ / 2) * ∑ k ∈ Finset.range K, r k ≤ δ 0 + K * ((L * γ ^ 2 * C) / 2) := by
    linarith
  have hdiv := mul_le_mul_of_nonneg_left h2 (inv_nonneg.2 (by positivity : (0 : ℝ) ≤ γ * K / 2))
  calc (K : ℝ)⁻¹ * ∑ k ∈ Finset.range K, r k
      = (γ * K / 2)⁻¹ * ((γ / 2) * ∑ k ∈ Finset.range K, r k) := by
        field_simp [hγ.ne', hKpos.ne']
    _ ≤ (γ * K / 2)⁻¹ * (δ 0 + K * ((L * γ ^ 2 * C) / 2)) := hdiv
    _ = 2 * δ 0 / (γ * K) + L * γ * C := by field_simp [hγ.ne', hKpos.ne']

end DeterministicTelescoping

/-! ### Stochastic one-step descent and convergence rates -/

section IterateFactorization

private lemma sgdIterates_factor_indep {E Ω Ωs : Type*} [Sub E] [SMul ℝ E]
    [TopologicalSpace E] [TopologicalSpace.PseudoMetrizableSpace E]
    [MeasurableSpace E] [BorelSpace E] [MeasurableSpace Ω]
    [MeasurableSpace Ωs] [ContinuousSub E] [ContinuousSMul ℝ E]
    {P : Measure Ω} {G : E → Ωs → E} (hG_sm : StronglyMeasurable (Function.uncurry G))
    (x₀ : E) (γ : ℝ) {ξ : ℕ → Ω → Ωs}
    (hξ_meas : ∀ k, Measurable (ξ k)) (hξ_indep : iIndepFun ξ P) (k : ℕ) :
    Measurable (sgdIterates (fun _ ↦ x₀) G γ ξ k) ∧
      IndepFun (sgdIterates (fun _ ↦ x₀) G γ ξ k) (ξ k) P := by
  have hfactor : ∀ m : ℕ, ∃ φ : (Fin m → Ωs) → E,
      StronglyMeasurable φ ∧
        sgdIterates (fun _ ↦ x₀) G γ ξ m = fun ω ↦ φ (fun i : Fin m ↦ ξ i ω) := by
    intro m
    induction m with
    | zero =>
      refine ⟨fun _ ↦ x₀, stronglyMeasurable_const, funext fun _ ↦ rfl⟩
    | succ m ih =>
      obtain ⟨φ, hφ_sm, hφ_eq⟩ := ih
      let φ' : (Fin (m + 1) → Ωs) → E := fun u ↦
        φ (fun i : Fin m ↦ u i.castSucc) -
          γ • G (φ (fun i : Fin m ↦ u i.castSucc)) (u (Fin.last m))
      have hprefix : Measurable (fun u : Fin (m + 1) → Ωs ↦ fun i : Fin m ↦ u i.castSucc) :=
        measurable_pi_iff.2 fun i ↦ measurable_pi_apply _
      have hφ'_sm : StronglyMeasurable φ' := by
        have hcomp1 : StronglyMeasurable (fun u : Fin (m + 1) → Ωs ↦
            φ (fun i : Fin m ↦ u i.castSucc)) :=
          hφ_sm.comp_measurable hprefix
        have hcomp2 : StronglyMeasurable (fun u : Fin (m + 1) → Ωs ↦
            G (φ (fun i : Fin m ↦ u i.castSucc)) (u (Fin.last m))) :=
          hG_sm.comp_measurable (hcomp1.measurable.prodMk (measurable_pi_apply _))
        exact hcomp1.sub (hcomp2.const_smul γ)
      refine ⟨φ', hφ'_sm, funext fun ω ↦ ?_⟩
      simp only [sgdIterates_succ, hφ_eq, φ', Fin.val_castSucc, Fin.val_last]
  obtain ⟨φ, hφ_sm, hφ_eq⟩ := hfactor k
  have hmeas_xk : Measurable (sgdIterates (fun _ ↦ x₀) G γ ξ k) := by
    rw [hφ_eq]
    exact hφ_sm.measurable.comp (measurable_pi_iff.2 fun i ↦ hξ_meas i)
  have hindep_xk : IndepFun (sgdIterates (fun _ ↦ x₀) G γ ξ k) (ξ k) P := by
    rw [hφ_eq]
    exact (hξ_indep.indepFun_prefix hξ_meas k).comp hφ_sm.measurable measurable_id
  exact ⟨hmeas_xk, hindep_xk⟩

end IterateFactorization

section StochasticConvergence

variable {E Ω Ωs : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E] [BorelSpace E] {mΩ : MeasurableSpace Ω} {mΩs : MeasurableSpace Ωs}

omit [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] in
private lemma integrable_of_hasLipschitzGrad {P : Measure Ω} [IsFiniteMeasure P]
    {L : ℝ} {f : E → ℝ} {gradf : E → E} (hf : TauCeti.HasLipschitzGrad L f gradf)
    {X : Ω → E} (hX : MemLp X 2 P) :
    Integrable (fun ω ↦ f (X ω)) P := by
  have hdom : Integrable (fun ω ↦ |f 0| + ‖gradf 0‖ * ‖X ω‖ + (L / 2) * ‖X ω‖ ^ 2) P :=
    ((integrable_const |f 0|).add ((hX.integrable one_le_two).norm.const_mul ‖gradf 0‖)).add
      ((hX.integrable_norm_pow (by norm_num)).const_mul (L / 2))
  refine hdom.mono' (hf.continuous.comp_aestronglyMeasurable hX.aestronglyMeasurable)
    (Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs]
  have hsand := hf.abs_sub_sub_inner_le 0 (X ω); rw [sub_zero] at hsand
  have hcs := abs_real_inner_le_norm (gradf 0) (X ω)
  have h1 : |f (X ω)| ≤ |f (X ω) - f 0 - ⟪gradf 0, X ω⟫| + |f 0 + ⟪gradf 0, X ω⟫| := by
    simpa only [sub_add_add_cancel, sub_add_cancel] using
      abs_add_le (f (X ω) - f 0 - ⟪gradf 0, X ω⟫) (f 0 + ⟪gradf 0, X ω⟫)
  linarith [abs_add_le (f 0) ⟪gradf 0, X ω⟫]

omit [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] in
private lemma memLp_grad_of_hasLipschitzGrad {P : Measure Ω} [IsFiniteMeasure P]
    {L : ℝ} {f : E → ℝ} {gradf : E → E} (hf : TauCeti.HasLipschitzGrad L f gradf)
    {X : Ω → E} (hX : MemLp X 2 P) :
    MemLp (fun ω ↦ gradf (X ω)) 2 P := by
  have hbd : MemLp (fun ω ↦ ‖gradf 0‖ + L * ‖X ω‖) 2 P :=
    (memLp_const ‖gradf 0‖).add (hX.norm.const_mul L)
  refine hbd.mono' (hf.continuous_grad.comp_aestronglyMeasurable hX.aestronglyMeasurable)
    (Eventually.of_forall fun ω ↦ ?_)
  have hlip := hf.lipschitz (X ω) 0; rw [sub_zero] at hlip
  linarith [norm_le_insert' (gradf (X ω)) (gradf 0)]

/-- Stochastic one-step descent under `(A, B, C)` when current iterate `X` and step sample `ξ`
are independent with `P.map ξ = μ`. Preserves `MemLp _ 2 P` and bounds `E[f(X - γ G(X, ξ)) - fLow]`
in terms of `E[f(X) - fLow]` and `E[‖gradf(X)‖²]`. -/
theorem integral_sub_fLow_succ_le_of_abc {P : Measure Ω} [IsProbabilityMeasure P]
    {μ : Measure Ωs} [IsProbabilityMeasure μ]
    {L fLow A B C γ : ℝ} {f : E → ℝ} {gradf : E → E} {G : E → Ωs → E}
    (hf : TauCeti.HasLipschitzGrad L f gradf)
    (hABC : IsStochasticGradABC f gradf fLow A B C G μ)
    (hG_sm : StronglyMeasurable (Function.uncurry G))
    {X : Ω → E} {ξ : Ω → Ωs}
    (hX_meas : Measurable X) (hX_L2 : MemLp X 2 P)
    (hξ_meas : Measurable ξ) (hξ_map : P.map ξ = μ)
    (hIndep : IndepFun X ξ P) (hγ : 0 ≤ γ) (hLBγ : L * B * γ ≤ 1) :
    MemLp (fun ω ↦ G (X ω) (ξ ω)) 2 P ∧
      MemLp (fun ω ↦ X ω - γ • G (X ω) (ξ ω)) 2 P ∧
      ∫ ω, (f (X ω - γ • G (X ω) (ξ ω)) - fLow) ∂P ≤
        (1 + L * γ ^ 2 * A) * ∫ ω, (f (X ω) - fLow) ∂P -
          (γ / 2) * ∫ ω, ‖gradf (X ω)‖ ^ 2 ∂P + (L * γ ^ 2 * C) / 2 := by
  have hprod_meas : Measurable (fun ω ↦ (X ω, ξ ω)) := hX_meas.prodMk hξ_meas
  have hmap_eq : P.map (fun ω ↦ (X ω, ξ ω)) = (P.map X).prod μ := by
    rw [← hξ_map]
    exact (indepFun_iff_map_prod_eq_prod_map_map hX_meas.aemeasurable
      hξ_meas.aemeasurable).1 hIndep
  have hG_comp_sm : StronglyMeasurable (fun ω ↦ G (X ω) (ξ ω)) :=
    hG_sm.comp_measurable hprod_meas
  have hfx_int : Integrable (fun ω ↦ f (X ω) - fLow) P :=
    (integrable_of_hasLipschitzGrad hf hX_L2).sub (integrable_const fLow)
  have hgrad_L2 : MemLp (fun ω ↦ gradf (X ω)) 2 P := memLp_grad_of_hasLipschitzGrad hf hX_L2
  have hgrad_sq_int : Integrable (fun ω ↦ ‖gradf (X ω)‖ ^ 2) P :=
    hgrad_L2.integrable_norm_pow (by norm_num)
  have hrhs_int_P :
      Integrable (fun ω ↦ 2 * A * (f (X ω) - fLow) + B * ‖gradf (X ω)‖ ^ 2 + C) P :=
    ((hfx_int.const_mul (2 * A)).add (hgrad_sq_int.const_mul B)).add (integrable_const C)
  have hrhs_sm :
      StronglyMeasurable (fun y : E ↦ 2 * A * (f y - fLow) + B * ‖gradf y‖ ^ 2 + C) :=
    (((hf.continuous.sub continuous_const).const_mul (2 * A)).add
      ((hf.continuous_grad.norm.pow 2).const_mul B)).add continuous_const |>.stronglyMeasurable
  have hrhs_int_map :
      Integrable (fun y : E ↦ 2 * A * (f y - fLow) + B * ‖gradf y‖ ^ 2 + C) (P.map X) :=
    (integrable_map_measure hrhs_sm.aestronglyMeasurable hX_meas.aemeasurable).2 hrhs_int_P
  have hG_sq_sm : StronglyMeasurable (fun p : E × Ωs ↦ ‖G p.1 p.2‖ ^ 2) :=
    hG_sm.norm.pow 2
  have hG_sq_prod_int :
      Integrable (fun p : E × Ωs ↦ ‖G p.1 p.2‖ ^ 2) ((P.map X).prod μ) := by
    refine (integrable_prod_iff hG_sq_sm.aestronglyMeasurable).2 ⟨?_, ?_⟩
    · exact Eventually.of_forall fun y ↦ (hABC.memLp y).integrable_norm_pow (by norm_num)
    · have hnorm_sm : StronglyMeasurable (fun y : E ↦ ∫ u, ‖‖G y u‖ ^ 2‖ ∂μ) :=
        hG_sq_sm.norm.integral_prod_right'
      refine hrhs_int_map.mono' hnorm_sm.aestronglyMeasurable (Eventually.of_forall fun y ↦ ?_)
      rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
      calc ∫ u, ‖‖G y u‖ ^ 2‖ ∂μ
          = ∫ u, ‖G y u‖ ^ 2 ∂μ := integral_congr_ae (Eventually.of_forall fun u ↦ by
            dsimp only
            rw [Real.norm_of_nonneg (sq_nonneg _)])
        _ ≤ 2 * A * (f y - fLow) + B * ‖gradf y‖ ^ 2 + C := hABC.integral_norm_sq_le y
  have hG_sq_int_P : Integrable (fun ω ↦ ‖G (X ω) (ξ ω)‖ ^ 2) P :=
    (integrable_map_measure hG_sq_sm.aestronglyMeasurable hprod_meas.aemeasurable).1
      (hmap_eq ▸ hG_sq_prod_int)
  have hG_L2 : MemLp (fun ω ↦ G (X ω) (ξ ω)) 2 P :=
    (memLp_two_iff_integrable_sq_norm hG_comp_sm.aestronglyMeasurable).2 hG_sq_int_P
  have hX1_L2 : MemLp (fun ω ↦ X ω - γ • G (X ω) (ξ ω)) 2 P := hX_L2.sub (hG_L2.const_smul γ)
  have hfx1_int : Integrable (fun ω ↦ f (X ω - γ • G (X ω) (ξ ω)) - fLow) P :=
    (integrable_of_hasLipschitzGrad hf hX1_L2).sub (integrable_const fLow)
  have hinner_int_P : Integrable (fun ω ↦ ⟪gradf (X ω), G (X ω) (ξ ω)⟫) P :=
    memLp_one_iff_integrable.mp ((realInnerSL E).memLp_of_bilin 1 hgrad_L2 hG_L2)
  have hinner_aem : AEStronglyMeasurable (fun p : E × Ωs ↦ ⟪gradf p.1, G p.1 p.2⟫)
      ((P.map X).prod μ) := by
    have hid_map : AEStronglyMeasurable (id : E → E) (P.map X) :=
      hX_L2.aestronglyMeasurable.aestronglyMeasurable_id_map
    have h1 : AEStronglyMeasurable (fun p : E × Ωs ↦ p.1) ((P.map X).prod μ) :=
      hid_map.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst
    exact (hf.continuous_grad.comp_aestronglyMeasurable h1).inner hG_sm.aestronglyMeasurable
  have hinner_aem_map : AEStronglyMeasurable (fun p : E × Ωs ↦ ⟪gradf p.1, G p.1 p.2⟫)
      (P.map (fun ω ↦ (X ω, ξ ω))) := hmap_eq ▸ hinner_aem
  have hinner_prod_int :
      Integrable (fun p : E × Ωs ↦ ⟪gradf p.1, G p.1 p.2⟫) ((P.map X).prod μ) := by
    rw [← hmap_eq]
    exact (integrable_map_measure hinner_aem_map hprod_meas.aemeasurable).2 hinner_int_P
  have hinner_eq : ∫ ω, ⟪gradf (X ω), G (X ω) (ξ ω)⟫ ∂P = ∫ ω, ‖gradf (X ω)‖ ^ 2 ∂P := by
    calc ∫ ω, ⟪gradf (X ω), G (X ω) (ξ ω)⟫ ∂P
        = ∫ p : E × Ωs, ⟪gradf p.1, G p.1 p.2⟫ ∂(P.map (fun ω ↦ (X ω, ξ ω))) := by
          rw [integral_map hprod_meas.aemeasurable hinner_aem_map]
      _ = ∫ p : E × Ωs, ⟪gradf p.1, G p.1 p.2⟫ ∂((P.map X).prod μ) := by rw [hmap_eq]
      _ = ∫ y : E, (∫ u : Ωs, ⟪gradf y, G y u⟫ ∂μ) ∂(P.map X) :=
          integral_prod _ hinner_prod_int
      _ = ∫ y : E, ‖gradf y‖ ^ 2 ∂(P.map X) := by
          refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
          have hGy : Integrable (G y) μ := (hABC.memLp y).integrable one_le_two
          dsimp only
          rw [integral_inner (𝕜 := ℝ) hGy (gradf y), hABC.integral_eq y,
            real_inner_self_eq_norm_sq]
      _ = ∫ ω, ‖gradf (X ω)‖ ^ 2 ∂P :=
          integral_map hX_meas.aemeasurable (hf.continuous_grad.norm.pow 2).aestronglyMeasurable
            (f := fun y : E ↦ ‖gradf y‖ ^ 2)
  have hG_sq_le :
      ∫ ω, ‖G (X ω) (ξ ω)‖ ^ 2 ∂P ≤
        2 * A * ∫ ω, (f (X ω) - fLow) ∂P + B * ∫ ω, ‖gradf (X ω)‖ ^ 2 ∂P + C := by
    calc ∫ ω, ‖G (X ω) (ξ ω)‖ ^ 2 ∂P
        = ∫ p : E × Ωs, ‖G p.1 p.2‖ ^ 2 ∂(P.map (fun ω ↦ (X ω, ξ ω))) := by
          rw [integral_map hprod_meas.aemeasurable hG_sq_sm.aestronglyMeasurable]
      _ = ∫ p : E × Ωs, ‖G p.1 p.2‖ ^ 2 ∂((P.map X).prod μ) := by rw [hmap_eq]
      _ = ∫ y : E, (∫ u : Ωs, ‖G y u‖ ^ 2 ∂μ) ∂(P.map X) := integral_prod _ hG_sq_prod_int
      _ ≤ ∫ y : E, (2 * A * (f y - fLow) + B * ‖gradf y‖ ^ 2 + C) ∂(P.map X) := by
          refine integral_mono ?_ hrhs_int_map (fun y ↦ hABC.integral_norm_sq_le y)
          have hnorm_sm : AEStronglyMeasurable (fun y : E ↦ ∫ u, ‖G y u‖ ^ 2 ∂μ) (P.map X) :=
            hG_sq_sm.integral_prod_right'.aestronglyMeasurable
          refine hrhs_int_map.mono' hnorm_sm (Eventually.of_forall fun y ↦ ?_)
          rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)]
          exact hABC.integral_norm_sq_le y
      _ = ∫ ω, (2 * A * (f (X ω) - fLow) + B * ‖gradf (X ω)‖ ^ 2 + C) ∂P := by
          rw [integral_map hX_meas.aemeasurable hrhs_sm.aestronglyMeasurable]
      _ = 2 * A * ∫ ω, (f (X ω) - fLow) ∂P + B * ∫ ω, ‖gradf (X ω)‖ ^ 2 ∂P + C := by
          have hi1 := integral_add ((hfx_int.const_mul (2 * A)).add (hgrad_sq_int.const_mul B))
            (integrable_const C)
          have hi2 := integral_add (hfx_int.const_mul (2 * A)) (hgrad_sq_int.const_mul B)
          dsimp only [Pi.add_apply] at hi1 hi2
          rw [hi1, hi2, integral_const_mul, integral_const_mul, integral_const, probReal_univ,
            one_smul]
  have hdesc_pt :
      ∀ ω, f (X ω - γ • G (X ω) (ξ ω)) - fLow ≤
        (f (X ω) - fLow) - γ * ⟪gradf (X ω), G (X ω) (ξ ω)⟫ +
          (L / 2) * γ ^ 2 * ‖G (X ω) (ξ ω)‖ ^ 2 := fun ω ↦ by
    linarith [PaperLib.Optimization.HasLipschitzGrad.apply_sub_smul_le
      hf (X ω) (G (X ω) (ξ ω)) γ]
  have hdesc_int :
      ∫ ω, (f (X ω - γ • G (X ω) (ξ ω)) - fLow) ∂P ≤
        ∫ ω, (f (X ω) - fLow) ∂P - γ * ∫ ω, ⟪gradf (X ω), G (X ω) (ξ ω)⟫ ∂P +
          (L / 2) * γ ^ 2 * ∫ ω, ‖G (X ω) (ξ ω)‖ ^ 2 ∂P := by
    have hrhs_desc_int :=
      (hfx_int.sub (hinner_int_P.const_mul γ)).add (hG_sq_int_P.const_mul ((L / 2) * γ ^ 2))
    have hmono := integral_mono hfx1_int hrhs_desc_int hdesc_pt
    have hi1 := integral_add (hfx_int.sub (hinner_int_P.const_mul γ))
      (hG_sq_int_P.const_mul ((L / 2) * γ ^ 2))
    have hi2 := integral_sub hfx_int (hinner_int_P.const_mul γ)
    dsimp only [Pi.add_apply, Pi.sub_apply] at hmono hi1 hi2
    rw [hi1, hi2, integral_const_mul, integral_const_mul] at hmono
    exact hmono
  have hc_nn : 0 ≤ (L / 2) * γ ^ 2 := mul_nonneg (div_nonneg hf.nonneg zero_le_two) (sq_nonneg γ)
  have hgrad_nn : 0 ≤ ∫ ω, ‖gradf (X ω)‖ ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
  have hcomb :
      ∫ ω, (f (X ω - γ • G (X ω) (ξ ω)) - fLow) ∂P ≤
        (1 + L * γ ^ 2 * A) * ∫ ω, (f (X ω) - fLow) ∂P -
          γ * (1 - L * B * γ / 2) * ∫ ω, ‖gradf (X ω)‖ ^ 2 ∂P + (L * γ ^ 2 * C) / 2 := by
    have hmul := mul_le_mul_of_nonneg_left hG_sq_le hc_nn
    rw [hinner_eq] at hdesc_int
    linarith
  have hdrop : γ / 2 ≤ γ * (1 - L * B * γ / 2) := by
    nlinarith
  exact ⟨hG_L2, hX1_L2, by nlinarith⟩

/-- Inductive `MemLp 2` propagation and one-step descent along `sgdIterates` driven by an
independent identically distributed stream `ξ`. -/
theorem sgdIterates_memLp_and_descent {P : Measure Ω} [IsProbabilityMeasure P]
    {μ : Measure Ωs} [IsProbabilityMeasure μ]
    {L fLow A B C γ : ℝ} {f : E → ℝ} {gradf : E → E} {G : E → Ωs → E}
    (hf : TauCeti.HasLipschitzGrad L f gradf)
    (hABC : IsStochasticGradABC f gradf fLow A B C G μ)
    (hG_sm : StronglyMeasurable (Function.uncurry G))
    (x₀ : E) {ξ : ℕ → Ω → Ωs}
    (hξ_meas : ∀ k, Measurable (ξ k)) (hξ_map : ∀ k, P.map (ξ k) = μ)
    (hξ_indep : iIndepFun ξ P) (hγ : 0 ≤ γ) (hLBγ : L * B * γ ≤ 1) (k : ℕ) :
    MemLp (sgdIterates (fun _ ↦ x₀) G γ ξ k) 2 P ∧
      ∫ ω, (f (sgdIterates (fun _ ↦ x₀) G γ ξ (k + 1) ω) - fLow) ∂P ≤
        (1 + L * γ ^ 2 * A) * ∫ ω, (f (sgdIterates (fun _ ↦ x₀) G γ ξ k ω) - fLow) ∂P -
          (γ / 2) * ∫ ω, ‖gradf (sgdIterates (fun _ ↦ x₀) G γ ξ k ω)‖ ^ 2 ∂P +
          (L * γ ^ 2 * C) / 2 := by
  have hMem : ∀ m : ℕ, MemLp (sgdIterates (fun _ ↦ x₀) G γ ξ m) 2 P := by
    intro m
    induction m with
    | zero => exact memLp_const x₀
    | succ m ih =>
      obtain ⟨hmeas_m, hindep_m⟩ := sgdIterates_factor_indep hG_sm x₀ γ hξ_meas hξ_indep m
      exact (integral_sub_fLow_succ_le_of_abc hf hABC hG_sm hmeas_m ih
        (hξ_meas m) (hξ_map m) hindep_m hγ hLBγ).2.1
  obtain ⟨hmeas_k, hindep_k⟩ := sgdIterates_factor_indep hG_sm x₀ γ hξ_meas hξ_indep k
  have hstep := integral_sub_fLow_succ_le_of_abc hf hABC hG_sm hmeas_k (hMem k)
    (hξ_meas k) (hξ_map k) hindep_k hγ hLBγ
  exact ⟨hMem k, hstep.2.2⟩

private lemma le_of_sq_le_sq_nonneg {a b : ℝ} (hb : 0 ≤ b) (h : a ^ 2 ≤ b ^ 2) : a ≤ b :=
  le_of_not_gt fun hba ↦ by nlinarith

/-- **Khaled–Richtárik (2020, Corollary 1) nonconvex SGD convergence under `(A, B, C)`** for an
arbitrary i.i.d. sample sequence `ξ`: with `γ = sgdStepSize L A B C ε K`, if
`(12 * (f x₀ - fLow) * L / ε) * max B (max (12 * (f x₀ - fLow) * A / ε) (2 * C / ε)) ≤ K`,
then there exists `k ≤ K` with `E[‖gradf (x_k)‖²] ≤ ε`. -/
theorem sgd_abc_convergence_of_iIndepFun {P : Measure Ω} [IsProbabilityMeasure P]
    {μ : Measure Ωs} [IsProbabilityMeasure μ]
    {L fLow A B C ε : ℝ} {f : E → ℝ} {gradf : E → E} {G : E → Ωs → E}
    (hf : TauCeti.HasLipschitzGrad L f gradf) (hlow : ∀ x : E, fLow ≤ f x)
    (hABC : IsStochasticGradABC f gradf fLow A B C G μ)
    (hG_sm : StronglyMeasurable (Function.uncurry G))
    (hL : 0 < L) (hB : 0 < B) (hε : 0 < ε)
    (x₀ : E) {ξ : ℕ → Ω → Ωs}
    (hξ_meas : ∀ k, Measurable (ξ k)) (hξ_map : ∀ k, P.map (ξ k) = μ)
    (hξ_indep : iIndepFun ξ P) {K : ℕ}
    (hK : (12 * (f x₀ - fLow) * L / ε) *
      max B (max (12 * (f x₀ - fLow) * A / ε) (2 * C / ε)) ≤ K) :
    ∃ k ≤ K,
      ∫ ω, ‖gradf (sgdIterates (fun _ ↦ x₀) G (sgdStepSize L A B C ε K) ξ k ω)‖ ^ 2 ∂P ≤ ε := by
  set Δ : ℝ := f x₀ - fLow
  have hΔ : 0 ≤ Δ := sub_nonneg.2 (hlow x₀)
  rcases eq_or_lt_of_le hΔ with hΔ0 | hΔpos
  · refine ⟨0, Nat.zero_le K, ?_⟩
    have hgrad0 : ‖gradf x₀‖ ^ 2 ≤ 2 * L * Δ :=
      PaperLib.Optimization.HasLipschitzGrad.norm_grad_sq_le_two_mul_sub hf hlow x₀
    have hsq0 : ‖gradf x₀‖ ^ 2 = 0 :=
      le_antisymm (by rw [← hΔ0, mul_zero] at hgrad0; exact hgrad0) (sq_nonneg _)
    simp only [sgdIterates_zero, hsq0, integral_zero]
    exact hε.le
  · have hKpos_real : (0 : ℝ) < K := by
      have hmax_pos : 0 < max B (max (12 * Δ * A / ε) (2 * C / ε)) :=
        lt_of_lt_of_le hB (le_max_left _ _)
      have hpos : 0 < (12 * Δ * L / ε) * max B (max (12 * Δ * A / ε) (2 * C / ε)) := by positivity
      exact lt_of_lt_of_le hpos hK
    have hK1 : 1 ≤ K := Nat.succ_le_of_lt (Nat.cast_pos.1 hKpos_real)
    set γ : ℝ := sgdStepSize L A B C ε K
    have hγ_pos : 0 < γ := sgdStepSize_pos hL hB hε
    have hLBγ : L * B * γ ≤ 1 := sgdStepSize_mul_B_le_one hL hB
    have hLCγ : L * C * γ ≤ ε / 2 := sgdStepSize_mul_C_le_half_eps hL hABC.nonneg_C hε
    have hLAKγ : L * A * (K : ℝ) * γ ^ 2 ≤ 1 :=
      sgdStepSize_sq_mul_A_K_le_one hL hABC.nonneg_A hB hε
    let δ : ℕ → ℝ := fun k ↦ ∫ ω, (f (sgdIterates (fun _ ↦ x₀) G γ ξ k ω) - fLow) ∂P
    let r : ℕ → ℝ := fun k ↦ ∫ ω, ‖gradf (sgdIterates (fun _ ↦ x₀) G γ ξ k ω)‖ ^ 2 ∂P
    have hδ0 : δ 0 = Δ := by
      simp [δ, Δ, integral_const, probReal_univ]
    have hδ_nn : ∀ k, 0 ≤ δ k := fun k ↦ integral_nonneg fun ω ↦ sub_nonneg.2 (hlow _)
    have hstep : ∀ k < K,
        δ (k + 1) ≤ (1 + L * γ ^ 2 * A) * δ k - (γ / 2) * r k + (L * γ ^ 2 * C) / 2 :=
      fun k _ ↦ (sgdIterates_memLp_and_descent hf hABC hG_sm x₀ hξ_meas hξ_map hξ_indep
        hγ_pos.le hLBγ k).2
    have hu0 : 0 ≤ L * γ ^ 2 * A := mul_nonneg (mul_nonneg hL.le (sq_nonneg γ)) hABC.nonneg_A
    have huK : L * γ ^ 2 * A ≤ (K : ℝ)⁻¹ := by
      rw [← one_div, le_div_iff₀ hKpos_real]
      linarith [show L * γ ^ 2 * A * (K : ℝ) = L * A * (K : ℝ) * γ ^ 2 by ring]
    obtain ⟨k, hkK, hk_le⟩ := abc_scalar_weighted_bound hK1 hγ_pos hu0 huK hδ_nn hstep
    refine ⟨k, hkK.le, hk_le.trans ?_⟩
    rw [hδ0]
    have hfirst : 4 * Δ / (γ * K) ≤ ε / 2 := by
      rw [div_le_div_iff₀ (mul_pos hγ_pos hKpos_real) two_pos]
      have hterm1 : 8 * Δ * L * B ≤ ε * K := by
        have h1 : (12 * Δ * L / ε) * B ≤ K :=
          (mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)).trans hK
        have h2 : 12 * Δ * L * B ≤ ε * K := by
          have h2' := mul_le_mul_of_nonneg_right h1 hε.le
          rw [div_mul_eq_mul_div, mul_assoc, div_mul_cancel₀ _ hε.ne'] at h2'
          linarith
        nlinarith [show 0 ≤ Δ * L * B by positivity]
      have hterm2 : 8 * Δ * Real.sqrt (L * A * K) ≤ ε * K := by
        rcases hABC.nonneg_A.eq_or_lt with hA0 | hApos
        · rw [← hA0, mul_zero, zero_mul, Real.sqrt_zero, mul_zero]
          exact mul_nonneg hε.le hKpos_real.le
        · have h1 : (12 * Δ * L / ε) * (12 * Δ * A / ε) ≤ K :=
            (mul_le_mul_of_nonneg_left ((le_max_left _ _).trans (le_max_right _ _))
              (by positivity)).trans hK
          have h2 : 144 * Δ ^ 2 * L * A ≤ ε ^ 2 * K := by
            have h1' : (12 * Δ * L / ε) * (12 * Δ * A / ε) * ε ^ 2 ≤ (K : ℝ) * ε ^ 2 :=
              mul_le_mul_of_nonneg_right h1 (sq_nonneg ε)
            have halg : (12 * Δ * L / ε) * (12 * Δ * A / ε) * ε ^ 2 = 144 * Δ ^ 2 * L * A := by
              field_simp [hε.ne']
              ring
            nlinarith
          have h3 : (8 * Δ * Real.sqrt (L * A * K)) ^ 2 ≤ (ε * K) ^ 2 := by
            rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
            have hK2 : (64 : ℝ) * Δ ^ 2 * L * A * K ≤ ε ^ 2 * K ^ 2 := by nlinarith
            nlinarith
          exact le_of_sq_le_sq_nonneg (mul_nonneg hε.le hKpos_real.le) h3
      have hterm3 : 16 * Δ * L * C ≤ ε ^ 2 * K := by
        have h1 : (12 * Δ * L / ε) * (2 * C / ε) ≤ K :=
          (mul_le_mul_of_nonneg_left ((le_max_right _ _).trans (le_max_right _ _))
            (by positivity)).trans hK
        have h2 : (12 * Δ * L / ε) * (2 * C / ε) * ε ^ 2 ≤ (K : ℝ) * ε ^ 2 :=
          mul_le_mul_of_nonneg_right h1 (sq_nonneg ε)
        have halg : (12 * Δ * L / ε) * (2 * C / ε) * ε ^ 2 = 24 * Δ * L * C := by
          field_simp [hε.ne']
          ring
        have hΔLC : 0 ≤ Δ * L * C := mul_nonneg (mul_nonneg hΔ hL.le) hABC.nonneg_C
        nlinarith
      have hmin_cases : 8 * Δ ≤ γ * K * ε := by
        rcases sgdStepSize_cases (L := L) (A := A) (B := B) (C := C) (ε := ε) (K := K) with
          hγeq | ⟨hLAK, hγeq⟩ | ⟨hLC, hγeq⟩
        · have hγeq' : γ = (L * B)⁻¹ := hγeq
          rw [hγeq', inv_mul_eq_div, div_mul_eq_mul_div, le_div_iff₀ (mul_pos hL hB)]
          nlinarith
        · have hγeq' : γ = (Real.sqrt (L * A * K))⁻¹ := hγeq
          rw [hγeq', inv_mul_eq_div, div_mul_eq_mul_div, le_div_iff₀ (Real.sqrt_pos.2 hLAK)]
          nlinarith
        · have hden : 0 < 2 * L * C := by
            rw [mul_assoc]
            exact mul_pos two_pos hLC
          have hγeq' : γ = ε / (2 * L * C) := hγeq
          rw [hγeq', div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hden]
          nlinarith
      linarith
    linarith

/-- **Khaled–Richtárik Corollary 1 on the canonical infinite-product sample space** `ℕ → Ωs`
with product measure `Measure.infinitePi (fun _ ↦ μ)`. -/
theorem sgd_abc_convergence_infinitePi {μ : Measure Ωs} [IsProbabilityMeasure μ]
    {L fLow A B C ε : ℝ} {f : E → ℝ} {gradf : E → E} {G : E → Ωs → E}
    (hf : TauCeti.HasLipschitzGrad L f gradf) (hlow : ∀ x : E, fLow ≤ f x)
    (hABC : IsStochasticGradABC f gradf fLow A B C G μ)
    (hG_sm : StronglyMeasurable (Function.uncurry G))
    (hL : 0 < L) (hB : 0 < B) (hε : 0 < ε)
    (x₀ : E) {K : ℕ}
    (hK : (12 * (f x₀ - fLow) * L / ε) *
      max B (max (12 * (f x₀ - fLow) * A / ε) (2 * C / ε)) ≤ K) :
    ∃ k ≤ K,
      ∫ ω : ℕ → Ωs,
        ‖gradf (sgdIterates (fun _ ↦ x₀) G (sgdStepSize L A B C ε K)
          (fun m ω ↦ ω m) k ω)‖ ^ 2 ∂(Measure.infinitePi (fun _ ↦ μ)) ≤ ε := by
  have hmeas : ∀ k, Measurable (fun ω : ℕ → Ωs ↦ ω k) := fun k ↦ measurable_pi_apply k
  have hmap : ∀ k, (Measure.infinitePi (fun _ ↦ μ)).map (fun ω : ℕ → Ωs ↦ ω k) = μ :=
    fun k ↦ Measure.infinitePi_map_eval (fun _ ↦ μ) k
  have hindep : iIndepFun (fun k (ω : ℕ → Ωs) ↦ ω k) (Measure.infinitePi (fun _ ↦ μ)) :=
    iIndepFun_infinitePi (X := fun _ x ↦ x) (fun _ ↦ measurable_id)
  exact sgd_abc_convergence_of_iIndepFun hf hlow hABC hG_sm hL hB hε x₀ hmeas hmap hindep hK

/-- **Average-iterate nonconvex SGD convergence when `A = 0` (`8`-constant rate for `B = 2`)**:
for any `K ≥ 1` with `(4 * (f x₀ - fLow) * L / ε) * max B (2 * C / ε) ≤ K`, using
`γ = sgdStepSize L 0 B C ε K` gives `(K : ℝ)⁻¹ * ∑ k < K, E[‖gradf (x_k)‖²] ≤ ε`. -/
theorem sgd_bc_avg_convergence_of_iIndepFun {P : Measure Ω} [IsProbabilityMeasure P]
    {μ : Measure Ωs} [IsProbabilityMeasure μ]
    {L fLow B C ε : ℝ} {f : E → ℝ} {gradf : E → E} {G : E → Ωs → E}
    (hf : TauCeti.HasLipschitzGrad L f gradf) (hlow : ∀ x : E, fLow ≤ f x)
    (hABC : IsStochasticGradABC f gradf fLow 0 B C G μ)
    (hG_sm : StronglyMeasurable (Function.uncurry G))
    (hL : 0 < L) (hB : 0 < B) (hε : 0 < ε)
    (x₀ : E) {ξ : ℕ → Ω → Ωs}
    (hξ_meas : ∀ k, Measurable (ξ k)) (hξ_map : ∀ k, P.map (ξ k) = μ)
    (hξ_indep : iIndepFun ξ P) {K : ℕ} (hK1 : 1 ≤ K)
    (hK : (4 * (f x₀ - fLow) * L / ε) * max B (2 * C / ε) ≤ K) :
    (K : ℝ)⁻¹ * ∑ k ∈ Finset.range K,
      ∫ ω, ‖gradf (sgdIterates (fun _ ↦ x₀) G (sgdStepSize L 0 B C ε K) ξ k ω)‖ ^ 2 ∂P ≤ ε := by
  set Δ : ℝ := f x₀ - fLow
  have hΔ : 0 ≤ Δ := sub_nonneg.2 (hlow x₀)
  set γ : ℝ := sgdStepSize L 0 B C ε K
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.2 (by omega)
  have hγ_pos : 0 < γ := sgdStepSize_pos hL hB hε
  have hLBγ : L * B * γ ≤ 1 := sgdStepSize_mul_B_le_one hL hB
  have hLCγ : L * C * γ ≤ ε / 2 := sgdStepSize_mul_C_le_half_eps hL hABC.nonneg_C hε
  let δ : ℕ → ℝ := fun k ↦ ∫ ω, (f (sgdIterates (fun _ ↦ x₀) G γ ξ k ω) - fLow) ∂P
  let r : ℕ → ℝ := fun k ↦ ∫ ω, ‖gradf (sgdIterates (fun _ ↦ x₀) G γ ξ k ω)‖ ^ 2 ∂P
  have hδ0 : δ 0 = Δ := by simp [δ, Δ, integral_const, probReal_univ]
  have hδK : 0 ≤ δ K := integral_nonneg fun ω ↦ sub_nonneg.2 (hlow _)
  have hstep : ∀ k < K, δ (k + 1) ≤ δ k - (γ / 2) * r k + (L * γ ^ 2 * C) / 2 := fun k _ ↦ by
    have hs := (sgdIterates_memLp_and_descent hf hABC hG_sm x₀ hξ_meas hξ_map hξ_indep
      hγ_pos.le hLBγ k).2
    simpa only [mul_zero, add_zero, zero_mul, one_mul] using hs
  have havg := abc_scalar_avg_bound_of_A_zero hK1 hγ_pos hδK hstep
  rw [hδ0] at havg
  have hfirst : 2 * Δ / (γ * K) ≤ ε / 2 := by
    rw [div_le_div_iff₀ (mul_pos hγ_pos hKpos) two_pos]
    have hterm1 : 4 * Δ * L * B ≤ ε * K := by
      have h1 : (4 * Δ * L / ε) * B ≤ K :=
        (mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)).trans hK
      have h2 := mul_le_mul_of_nonneg_right h1 hε.le
      rw [div_mul_eq_mul_div, mul_assoc, div_mul_cancel₀ _ hε.ne'] at h2
      linarith
    have hterm2 : 8 * Δ * L * C ≤ ε ^ 2 * K := by
      have h1 : (4 * Δ * L / ε) * (2 * C / ε) ≤ K :=
        (mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)).trans hK
      have h2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg ε)
      have halg : (4 * Δ * L / ε) * (2 * C / ε) * ε ^ 2 = 8 * Δ * L * C := by
        field_simp [hε.ne']
        ring
      linarith
    have h4Δ : 4 * Δ ≤ γ * K * ε := by
      rcases sgdStepSize_cases (L := L) (A := 0) (B := B) (C := C) (ε := ε) (K := K) with
        hγeq | ⟨hLAK, _⟩ | ⟨hLC, hγeq⟩
      · have hγeq' : γ = (L * B)⁻¹ := hγeq
        rw [hγeq', inv_mul_eq_div, div_mul_eq_mul_div, le_div_iff₀ (mul_pos hL hB)]
        nlinarith
      · simp at hLAK
      · have hden : 0 < 2 * L * C := by
          rw [mul_assoc]
          exact mul_pos two_pos hLC
        have hγeq' : γ = ε / (2 * L * C) := hγeq
        rw [hγeq', div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hden]
        linarith
    linarith
  exact havg.trans (by linarith)

/-- Canonical infinite-product specialization of
`Optimization.sgd_bc_avg_convergence_of_iIndepFun`. -/
theorem sgd_bc_avg_convergence_infinitePi {μ : Measure Ωs} [IsProbabilityMeasure μ]
    {L fLow B C ε : ℝ} {f : E → ℝ} {gradf : E → E} {G : E → Ωs → E}
    (hf : TauCeti.HasLipschitzGrad L f gradf) (hlow : ∀ x : E, fLow ≤ f x)
    (hABC : IsStochasticGradABC f gradf fLow 0 B C G μ)
    (hG_sm : StronglyMeasurable (Function.uncurry G))
    (hL : 0 < L) (hB : 0 < B) (hε : 0 < ε)
    (x₀ : E) {K : ℕ} (hK1 : 1 ≤ K)
    (hK : (4 * (f x₀ - fLow) * L / ε) * max B (2 * C / ε) ≤ K) :
    (K : ℝ)⁻¹ * ∑ k ∈ Finset.range K,
      ∫ ω : ℕ → Ωs,
        ‖gradf (sgdIterates (fun _ ↦ x₀) G (sgdStepSize L 0 B C ε K)
          (fun m ω ↦ ω m) k ω)‖ ^ 2 ∂(Measure.infinitePi (fun _ ↦ μ)) ≤ ε :=
  sgd_bc_avg_convergence_of_iIndepFun hf hlow hABC hG_sm hL hB hε x₀
    (fun k ↦ measurable_pi_apply k) (fun k ↦ Measure.infinitePi_map_eval (fun _ ↦ μ) k)
    (iIndepFun_infinitePi (X := fun _ x ↦ x) (fun _ ↦ measurable_id)) hK1 hK

end StochasticConvergence

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

/-- Nontrivial Gaussian quadratic witness: on `ℝ`, `f(x) = x² / 2` and `G(x, s) = x + s` with
standard Gaussian noise `gaussianReal 0 1` satisfy `IsStochasticGradABC f id 0 0 1 1 G`. -/
theorem exists_sgd_abc_gaussian_witness :
    ∃ (f : ℝ → ℝ) (gradf : ℝ → ℝ) (G : ℝ → ℝ → ℝ) (μ : Measure ℝ),
      IsProbabilityMeasure μ ∧
      TauCeti.HasLipschitzGrad 1 f gradf ∧
      (∀ x : ℝ, 0 ≤ f x) ∧
      IsStochasticGradABC f gradf 0 0 1 1 G μ ∧
      (∃ x : ℝ, gradf x ≠ 0) := by
  let f : ℝ → ℝ := fun x ↦ x ^ 2 / 2
  let gradf : ℝ → ℝ := id
  let G : ℝ → ℝ → ℝ := fun x s ↦ x + s
  let μ : Measure ℝ := gaussianReal 0 1
  refine ⟨f, gradf, G, μ, inferInstance, ?_, fun x ↦ div_nonneg (sq_nonneg x) zero_le_two, ?_,
    ⟨1, one_ne_zero⟩⟩
  · refine ⟨zero_le_one, fun x ↦ ?_, fun x y ↦ by simp [gradf]⟩
    have hd : HasDerivAt f x x := by
      have := (hasDerivAt_pow 2 x).div_const 2
      simpa [f] using this
    have hinner : ContinuousLinearMap.toSpanSingleton ℝ x = innerSL ℝ (gradf x) :=
      ContinuousLinearMap.ext fun y ↦ by simp [gradf, mul_comm]
    exact hinner ▸ hd.hasFDerivAt
  · refine ⟨le_rfl, zero_le_one, zero_le_one, ?_, ?_, ?_⟩
    · intro x
      have hid : MemLp (id : ℝ → ℝ) 2 μ := memLp_id_gaussianReal 2
      have hadd : MemLp (fun s ↦ x + s) 2 μ := (memLp_const x).add hid
      exact hadd
    · intro x
      have hid_int : Integrable (fun s : ℝ ↦ s) μ := (memLp_id_gaussianReal 2).integrable one_le_two
      have hmean : ∫ s : ℝ, s ∂μ = 0 := integral_id_gaussianReal
      have hadd_int := integral_add (integrable_const x) hid_int
      simpa [G, gradf, integral_const, probReal_univ, hmean] using hadd_int
    · intro x
      have hid : MemLp (id : ℝ → ℝ) 2 μ := memLp_id_gaussianReal 2
      have hsq : ∫ s : ℝ, s ^ 2 ∂μ = 1 := by
        have hv : Var[fun s : ℝ ↦ s; μ] = 1 := by
          simp [μ]
        rw [variance_eq_integral measurable_id'.aemeasurable] at hv
        have hmean : ∫ s : ℝ, s ∂μ = 0 := integral_id_gaussianReal
        simpa [hmean] using hv
      have hdecomp : ∫ s : ℝ, ‖G x s‖ ^ 2 ∂μ = x ^ 2 + ∫ s : ℝ, s ^ 2 ∂μ := by
        have h1 : Integrable (fun _ : ℝ ↦ x ^ 2) μ := integrable_const _
        have h2 : Integrable (fun s : ℝ ↦ 2 * x * s) μ :=
          ((memLp_id_gaussianReal 2).integrable one_le_two).const_mul (2 * x)
        have h3 : Integrable (fun s : ℝ ↦ s ^ 2) μ := by
          simpa [Real.norm_eq_abs, sq_abs] using hid.integrable_norm_pow (by norm_num)
        have hfun : (fun s : ℝ ↦ ‖G x s‖ ^ 2) = fun s ↦ (x ^ 2 + 2 * x * s) + s ^ 2 := by
          ext s; simp only [G, Real.norm_eq_abs, sq_abs]; ring
        have hmean : ∫ s : ℝ, s ∂μ = 0 := integral_id_gaussianReal
        have hi12 := integral_add h1 h2
        have hi123 := integral_add (h1.add h2) h3
        rw [hfun]
        dsimp only [Pi.add_apply] at hi12 hi123
        rw [hi123, hi12, integral_const, probReal_univ, one_smul, integral_const_mul, hmean,
          mul_zero, add_zero]
      rw [hdecomp, hsq]
      simp [gradf]

/-- Sharpness witness: violating the `γ ≤ 1 / (L B)` stepsize cap causes deterministic `(L = 1,
B = 1)` gradient descent on `f(x) = x² / 2` with `γ = 3` from `x₀ = 1` to diverge (`|∇f(x_k)| =
2^k → ∞`), so no iterate satisfies `‖∇f(x_k)‖² ≤ 1 / 2`. -/
theorem not_sgd_abc_without_stepsize_cap :
    ∃ (f : ℝ → ℝ) (gradf : ℝ → ℝ) (G : ℝ → Unit → ℝ) (μ : Measure Unit),
      IsProbabilityMeasure μ ∧
      TauCeti.HasLipschitzGrad 1 f gradf ∧
      (∀ x : ℝ, 0 ≤ f x) ∧
      IsStochasticGradABC f gradf 0 0 1 0 G μ ∧
      ∀ K : ℕ, ∀ k ≤ K,
        1 / 2 < ∫ ω : ℕ → Unit,
          ‖gradf (sgdIterates (fun _ ↦ (1 : ℝ)) G 3 (fun m ω ↦ ω m) k ω)‖ ^ 2
            ∂(Measure.infinitePi (fun _ ↦ μ)) := by
  let f : ℝ → ℝ := fun x ↦ x ^ 2 / 2
  let gradf : ℝ → ℝ := id
  let G : ℝ → Unit → ℝ := fun x _ ↦ x
  let μ : Measure Unit := Measure.dirac ()
  refine ⟨f, gradf, G, μ, inferInstance, ?_, fun x ↦ div_nonneg (sq_nonneg x) zero_le_two, ?_,
    fun K k _ ↦ ?_⟩
  · refine ⟨zero_le_one, fun x ↦ ?_, fun x y ↦ by simp [gradf]⟩
    have hd : HasDerivAt f x x := by
      have := (hasDerivAt_pow 2 x).div_const 2
      simpa [f] using this
    have hinner : ContinuousLinearMap.toSpanSingleton ℝ x = innerSL ℝ (gradf x) :=
      ContinuousLinearMap.ext fun y ↦ by simp [gradf, mul_comm]
    exact hinner ▸ hd.hasFDerivAt
  · refine ⟨le_rfl, zero_le_one, le_rfl, fun x ↦ memLp_const x, fun x ↦ ?_, fun x ↦ ?_⟩
    · simp [G, gradf, μ]
    · simp [G, gradf, μ]
  · have hx : ∀ m (ω : ℕ → Unit),
        sgdIterates (fun _ ↦ (1 : ℝ)) G 3 (fun j ω ↦ ω j) m ω = (-2 : ℝ) ^ m := by
      intro m ω
      induction m with
      | zero => simp
      | succ m ih =>
        rw [sgdIterates_succ, ih]
        simp only [G, smul_eq_mul, pow_succ']
        ring
    simp only [hx, gradf, id_eq, Real.norm_eq_abs, sq_abs, integral_const, probReal_univ,
      one_smul]
    have hpow : (1 : ℝ) ≤ ((-2 : ℝ) ^ k) ^ 2 := by
      rw [show ((-2 : ℝ) ^ k) ^ 2 = (4 : ℝ) ^ k by
        rw [← pow_mul, mul_comm k 2, pow_mul]; norm_num]
      exact one_le_pow₀ (by norm_num)
    linarith

end Witnesses

end Optimization

module

public import PaperLib.NumberTheory.ModularForms.JacobiTheta.CosineTheta
public import PaperLib.NumberTheory.ModularForms.JacobiTheta.LemniscaticMoment

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Normed.Operator.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.SpecialFunctions.Gaussian.PoissonSummation

/-!
# Smoothness and Higher Partial Derivatives of `Real.jacobiTheta₂Cos`

This module establishes polynomial-moment summability, joint $C^\infty$ smoothness on
$(0, \infty) \times \mathbb{R}$, the one-dimensional heat equation, higher and mixed partial
derivative series ($\partial_{YY}$, $\partial_X \partial_Y$, $\partial_Y \partial_X$, and
$\partial_{XX}$), and Poisson-summed derivative formulas for the real two-variable cosine Jacobi
theta function `Real.jacobiTheta₂Cos` $\vartheta(X; Y)$.

## Main declarations

- `Real.summable_abs_pow_mul_exp_neg_pi_mul_sq_int`,
  `Real.summable_pow_mul_exp_neg_pi_mul_sq_cos_int`,
  `Real.summable_pow_mul_exp_neg_pi_mul_sq_sin_int`,
  `Real.summable_pow_mul_exp_neg_pi_mul_sq_cos_nat`,
  `Real.summable_pow_mul_exp_neg_pi_mul_sq_sin_nat`,
  `Real.summable_sub_pow_mul_exp_neg_pi_mul_sq_div`: Fourier and Poisson moment summability.
- `Real.jacobiTheta₂Cos_add_one`, `Real.jacobiTheta₂Cos_intCast_sub`,
  `Real.jacobiTheta₂Cos_half_right`, `Real.jacobiTheta₂Cos_le_jacobiTheta₃`,
  `Real.jacobiTheta₂Cos_nonneg`, `Real.jacobiTheta₂Cos_eq_inv_sqrt_mul_tsum`: periodicity,
  $\vartheta_4$ specialization, domination by $\vartheta_3$, nonnegativity, and square-root Poisson
  form.
- `Real.contDiffOn_jacobiTheta₂Cos`, `Real.contDiffOn_jacobiTheta₂Cos_left`,
  `Real.contDiff_jacobiTheta₂Cos_right`: joint and marginal $C^\infty$ smoothness.
- `Real.deriv_jacobiTheta₂Cos_right_neg_right`, `Real.deriv_jacobiTheta₂Cos_right_add_one`,
  `Real.deriv_jacobiTheta₂Cos_right_zero`, `Real.deriv_jacobiTheta₂Cos_right_half`,
  `Real.deriv_jacobiTheta₂Cos_left_eq_tsum_int`: symmetries of $\partial_Y \vartheta$ and
  bilateral cosine series for $\partial_X \vartheta$.
- `Real.hasDerivAt_deriv_jacobiTheta₂Cos_right_right`,
  `Real.deriv_right_deriv_jacobiTheta₂Cos_right_eq`,
  `Real.hasDerivAt_deriv_jacobiTheta₂Cos_right_left`,
  `Real.deriv_left_deriv_jacobiTheta₂Cos_right_eq_tsum_nat`,
  `Real.hasDerivAt_deriv_jacobiTheta₂Cos_left_right`,
  `Real.deriv_right_deriv_jacobiTheta₂Cos_left_eq_deriv_left_deriv_right`,
  `Real.hasDerivAt_deriv_jacobiTheta₂Cos_left_left`,
  `Real.deriv_left_deriv_jacobiTheta₂Cos_left_eq_tsum_nat`,
  `Real.deriv_left_deriv_jacobiTheta₂Cos_left_eq_tsum_int`: heat equation and second partial
  derivatives $\partial_{YY}, \partial_X \partial_Y, \partial_Y \partial_X, \partial_{XX}$.
- `Real.deriv_jacobiTheta₂Cos_right_eq_poisson_sub`,
  `Real.deriv_jacobiTheta₂Cos_left_eq_poisson`,
  `Real.deriv_left_deriv_jacobiTheta₂Cos_right_eq_poisson`: Poisson-summed derivative formulas.

## References

* Senping Luo, Juncheng Wei, *On lattice hexagonal crystallization for non-monotone potentials*,
  arXiv:2302.05042 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Complex Filter Set Topology
open scoped Real ContDiff

namespace Real

/-! ### Polynomial-Moment Summability and Basic Identities -/

/-- Bilateral Gaussian lattice series weighted by $|n|^k$ converge for every $X > 0$. -/
theorem summable_abs_pow_mul_exp_neg_pi_mul_sq_int (k : ℕ) {X : ℝ} (hX : 0 < X) :
    Summable fun n : ℤ ↦ |(n : ℝ)| ^ k * Real.exp (-Real.pi * (n : ℝ) ^ 2 * X) := by
  have hb : 0 < (Real.pi * X)⁻¹ := inv_pos.mpr (mul_pos Real.pi_pos hX)
  refine (Real.summable_abs_pow_mul_exp_neg_sub_sq_div k 0 hb).congr fun n ↦ ?_
  rw [sub_zero, div_inv_eq_mul]
  congr 2
  ring

private lemma summable_int_of_abs_le_pow_mul_exp (k : ℕ) {X : ℝ} (hX : 0 < X)
    {φ : ℤ → ℝ} (hφ : ∀ n : ℤ, |φ n| ≤ 1) :
    Summable fun n : ℤ ↦ (n : ℝ) ^ k * Real.exp (-Real.pi * (n : ℝ) ^ 2 * X) * φ n := by
  refine (summable_abs_pow_mul_exp_neg_pi_mul_sq_int k hX).of_norm_bounded fun n ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_of_pos (Real.exp_pos _)]
  exact mul_le_of_le_one_right (by positivity) (hφ n)

private lemma summable_nat_of_abs_le_pow_mul_exp (k : ℕ) {X : ℝ} (hX : 0 < X)
    {φ : ℕ → ℝ} (hφ : ∀ n : ℕ, |φ n| ≤ 1) :
    Summable fun n : ℕ ↦
      ((n + 1 : ℕ) : ℝ) ^ k * Real.exp (-Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 * X) * φ n := by
  refine (summable_pow_mul_exp_neg_pi_mul_sq_nat k hX).of_norm_bounded fun n ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (by positivity),
    abs_of_pos (Real.exp_pos _)]
  exact mul_le_of_le_one_right (by positivity) (hφ n)

/-- Bilateral cosine series weighted by $n^k$ converges for $X > 0$. -/
theorem summable_pow_mul_exp_neg_pi_mul_sq_cos_int (k : ℕ) {X : ℝ} (hX : 0 < X) (Y : ℝ) :
    Summable fun n : ℤ ↦
      (n : ℝ) ^ k * Real.exp (-Real.pi * (n : ℝ) ^ 2 * X) *
        Real.cos (2 * Real.pi * (n : ℝ) * Y) :=
  summable_int_of_abs_le_pow_mul_exp k hX fun _ ↦ Real.abs_cos_le_one _

/-- Bilateral sine series weighted by $n^k$ converges for $X > 0$. -/
theorem summable_pow_mul_exp_neg_pi_mul_sq_sin_int (k : ℕ) {X : ℝ} (hX : 0 < X) (Y : ℝ) :
    Summable fun n : ℤ ↦
      (n : ℝ) ^ k * Real.exp (-Real.pi * (n : ℝ) ^ 2 * X) *
        Real.sin (2 * Real.pi * (n : ℝ) * Y) :=
  summable_int_of_abs_le_pow_mul_exp k hX fun _ ↦ Real.abs_sin_le_one _

/-- Unilateral cosine series weighted by $(n + 1)^k$ converges for $X > 0$. -/
theorem summable_pow_mul_exp_neg_pi_mul_sq_cos_nat (k : ℕ) {X : ℝ} (hX : 0 < X) (Y : ℝ) :
    Summable fun n : ℕ ↦
      ((n + 1 : ℕ) : ℝ) ^ k * Real.exp (-Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 * X) *
        Real.cos (2 * Real.pi * ((n + 1 : ℕ) : ℝ) * Y) :=
  summable_nat_of_abs_le_pow_mul_exp k hX fun _ ↦ Real.abs_cos_le_one _

/-- Unilateral sine series weighted by $(n + 1)^k$ converges for $X > 0$. -/
theorem summable_pow_mul_exp_neg_pi_mul_sq_sin_nat (k : ℕ) {X : ℝ} (hX : 0 < X) (Y : ℝ) :
    Summable fun n : ℕ ↦
      ((n + 1 : ℕ) : ℝ) ^ k * Real.exp (-Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 * X) *
        Real.sin (2 * Real.pi * ((n + 1 : ℕ) : ℝ) * Y) :=
  summable_nat_of_abs_le_pow_mul_exp k hX fun _ ↦ Real.abs_sin_le_one _

/-- Summability of Poisson-transformed polynomial Gaussian sums
$\sum_{n \in \mathbb{Z}} (n - Y)^k e^{-\pi (n - Y)^2 / X}$ for $X > 0$. -/
theorem summable_sub_pow_mul_exp_neg_pi_mul_sq_div (k : ℕ) {X : ℝ} (hX : 0 < X) (Y : ℝ) :
    Summable fun n : ℤ ↦ ((n : ℝ) - Y) ^ k * Real.exp (-Real.pi * ((n : ℝ) - Y) ^ 2 / X) := by
  have hb : 0 < X / Real.pi := div_pos hX Real.pi_pos
  have h_abs : Summable fun n : ℤ ↦
      (|(n : ℝ)| + |Y|) ^ k * Real.exp (-Real.pi * ((n : ℝ) - Y) ^ 2 / X) := by
    have heq : ∀ j : ℕ, Summable fun n : ℤ ↦
        |(n : ℝ)| ^ j * Real.exp (-Real.pi * ((n : ℝ) - Y) ^ 2 / X) := fun j ↦
      (Real.summable_abs_pow_mul_exp_neg_sub_sq_div j Y hb).congr fun n ↦ by
        congr 2; field_simp [Real.pi_ne_zero]
    have hsum_fin : Summable fun n : ℤ ↦
        ∑ j ∈ Finset.range (k + 1), (Nat.choose k j : ℝ) * |Y| ^ (k - j) *
          (|(n : ℝ)| ^ j * Real.exp (-Real.pi * ((n : ℝ) - Y) ^ 2 / X)) :=
      summable_sum fun j _ ↦ (heq j).mul_left _
    refine hsum_fin.congr fun n ↦ ?_
    rw [add_pow, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  refine h_abs.of_norm_bounded fun n ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos (Real.exp_pos _)]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (abs_nonneg _) (abs_sub _ _) _) (Real.exp_pos _).le

/-- Unit shift invariance $\vartheta(X; Y + 1) = \vartheta(X; Y)$. -/
theorem jacobiTheta₂Cos_add_one (X Y : ℝ) :
    jacobiTheta₂Cos X (Y + 1) = jacobiTheta₂Cos X Y :=
  jacobiTheta₂Cos_periodic X Y

/-- Reflection symmetry $\vartheta(X; k - Y) = \vartheta(X; Y)$ for every integer $k$. -/
@[simp]
theorem jacobiTheta₂Cos_intCast_sub (X : ℝ) (k : ℤ) (Y : ℝ) :
    jacobiTheta₂Cos X (k - Y) = jacobiTheta₂Cos X Y := by
  rw [sub_eq_neg_add, jacobiTheta₂Cos_add_intCast, jacobiTheta₂Cos_neg_right]

/-- Specialization at $Y = 1 / 2$: $\vartheta(X; 1/2) = \vartheta_4(X)$. -/
theorem jacobiTheta₂Cos_half_right (X : ℝ) : jacobiTheta₂Cos X (1 / 2) = jacobiTheta₄ X := by
  rw [jacobiTheta₂Cos_def, jacobiTheta₄_def]
  refine tsum_congr fun n ↦ ?_
  rw [show 2 * Real.pi * (n : ℝ) * (1 / 2) = (n : ℝ) * Real.pi by ring,
    Real.cos_int_mul_pi, mul_comm]

/-- Pointwise upper bound $\vartheta(X; Y) \le \vartheta_3(X)$ for $X > 0$. -/
theorem jacobiTheta₂Cos_le_jacobiTheta₃ {X : ℝ} (hX : 0 < X) (Y : ℝ) :
    jacobiTheta₂Cos X Y ≤ jacobiTheta₃ X :=
  (le_abs_self _).trans (abs_jacobiTheta₂Cos_le_jacobiTheta₃ hX Y)

/-- Nonnegativity $0 \le \vartheta(X; Y)$ for all $X > 0$ and $Y \in \mathbb{R}$. -/
theorem jacobiTheta₂Cos_nonneg {X : ℝ} (hX : 0 < X) (Y : ℝ) : 0 ≤ jacobiTheta₂Cos X Y :=
  (jacobiTheta₂Cos_pos hX Y).le

/-- Square-root Poisson summation form
$\vartheta(X; Y) = (\sqrt{X})^{-1} \sum_{n \in \mathbb{Z}} e^{-\pi (n - Y)^2 / X}$ for $X > 0$. -/
theorem jacobiTheta₂Cos_eq_inv_sqrt_mul_tsum {X : ℝ} (hX : 0 < X) (Y : ℝ) :
    jacobiTheta₂Cos X Y =
      (Real.sqrt X)⁻¹ * ∑' n : ℤ, Real.exp (-Real.pi * ((n : ℝ) - Y) ^ 2 / X) := by
  rw [jacobiTheta₂Cos_eq_poisson hX Y, Real.sqrt_eq_rpow, ← Real.rpow_neg hX.le]

/-! ### Joint Smoothness and Higher Termwise Derivatives -/

private lemma tsum_int_of_even {f : ℤ → ℝ} (hf : Summable f) (heven : ∀ n : ℤ, f (-n) = f n) :
    ∑' n : ℤ, f n = f 0 + 2 * ∑' n : ℕ, f ((n + 1 : ℕ) : ℤ) := by
  rw [tsum_int_eq_zero_add_two_mul_tsum_pnat heven hf,
    tsum_pnat_eq_tsum_succ (f := fun k : ℕ ↦ f (k : ℤ))]
  simp only [two_smul, two_mul]

/-- `Real.jacobiTheta₂Cos` is jointly smooth ($C^\infty$) on $(0, \infty) \times \mathbb{R}$. -/
theorem contDiffOn_jacobiTheta₂Cos :
    ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ jacobiTheta₂Cos p.1 p.2) (Ioi 0 ×ˢ univ) := by
  intro ⟨X₀, Y₀⟩ hmem
  have hX₀ : 0 < X₀ := hmem.1
  refine ContDiffAt.contDiffWithinAt ?_
  let b : ContDiffBump X₀ := ⟨X₀ / 4, X₀ / 2, by positivity, by linarith⟩
  let f₁ : ℤ → ℝ → ℝ := fun n x ↦ b x * Real.exp (-Real.pi * (n : ℝ) ^ 2 * x)
  let L₂ : ℤ → (ℝ × ℝ →L[ℝ] ℝ) :=
    fun n ↦ (2 * Real.pi * (n : ℝ)) • ContinuousLinearMap.snd ℝ ℝ ℝ
  let g : ℤ → ℝ × ℝ → ℝ := fun n p ↦ f₁ n p.1 * Real.cos (L₂ n p)
  have hB_ex : ∀ m : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, ‖iteratedFDeriv ℝ m b x‖ ≤ C := by
    intro m
    have hcont : Continuous fun x : ℝ ↦ ‖iteratedFDeriv ℝ m b x‖ :=
      (b.contDiff.continuous_iteratedFDeriv (m := m) (mod_cast le_top)).norm
    obtain ⟨C₀, hC₀⟩ := (isCompact_closedBall X₀ (X₀ / 2)).bddAbove_image hcont.continuousOn
    refine ⟨max C₀ 0, le_max_right _ _, fun x ↦ ?_⟩
    by_cases hx : x ∈ Metric.closedBall X₀ (X₀ / 2)
    · exact (hC₀ ⟨x, hx, rfl⟩).trans (le_max_left _ _)
    · have hzero : b =ᶠ[𝓝 x] 0 := by
        rw [Metric.mem_closedBall, not_le] at hx
        have hopen : IsOpen {y : ℝ | b.rOut < dist y X₀} :=
          isOpen_lt continuous_const (continuous_id.dist continuous_const)
        filter_upwards [hopen.mem_nhds hx] with y hy
        exact b.zero_of_le_dist (le_of_lt hy)
      have hder : ‖iteratedFDeriv ℝ m b x‖ = 0 := by
        rw [(hzero.iteratedFDeriv ℝ m).eq_of_nhds]
        rcases m with _ | m <;> simp
      rw [hder]
      exact le_max_right _ _
  choose B hB_nonneg hB using hB_ex
  have hf₁_cd : ∀ n : ℤ, ContDiff ℝ (⊤ : ℕ∞) (f₁ n) := fun n ↦
    b.contDiff.mul ((Real.contDiff_exp.of_le le_top).comp (contDiff_const.mul contDiff_id))
  have hg_cd : ∀ n : ℤ, ContDiff ℝ (⊤ : ℕ∞) (g n) := fun n ↦
    ((hf₁_cd n).comp contDiff_fst).mul ((Real.contDiff_cos.of_le le_top).comp (L₂ n).contDiff)
  let v : ℕ → ℤ → ℝ := fun k n ↦
    ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) *
      ((∑ m ∈ Finset.range (i + 1), (i.choose m : ℝ) * B m *
        (Real.pi ^ (i - m) * |(n : ℝ)| ^ (2 * (i - m)))) *
        (2 * Real.pi * |(n : ℝ)|) ^ (k - i)) *
      Real.exp (-Real.pi * (n : ℝ) ^ 2 * (X₀ / 2))
  have hv_sum : ∀ k : ℕ, (k : ℕ∞) ≤ (⊤ : ℕ∞) → Summable (v k) := by
    intro k _
    have hv_eq : v k = fun n : ℤ ↦
        ∑ i ∈ Finset.range (k + 1), ∑ m ∈ Finset.range (i + 1),
          ((k.choose i : ℝ) * (i.choose m : ℝ) * B m * Real.pi ^ (i - m) *
            (2 * Real.pi) ^ (k - i)) *
            (|(n : ℝ)| ^ (2 * (i - m) + (k - i)) *
              Real.exp (-Real.pi * (n : ℝ) ^ 2 * (X₀ / 2))) := by
      ext n
      simp only [v, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
      rw [mul_pow, pow_add]
      ring
    rw [hv_eq]
    exact summable_sum fun i _ ↦ summable_sum fun m _ ↦
      ((summable_abs_pow_mul_exp_neg_pi_mul_sq_int _ (half_pos hX₀)).mul_left _)
  have hg_bound : ∀ (k : ℕ) (n : ℤ) (p : ℝ × ℝ), (k : ℕ∞) ≤ (⊤ : ℕ∞) →
      ‖iteratedFDeriv ℝ k (g n) p‖ ≤ v k n := by
    intro k n p _
    have hmul := norm_iteratedFDeriv_mul_le (n := k) ((hf₁_cd n).comp contDiff_fst)
      ((Real.contDiff_cos.of_le le_top).comp (L₂ n).contDiff) p (mod_cast le_top)
    refine hmul.trans ?_
    have hv_rw : v k n = ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) *
        ((∑ m ∈ Finset.range (i + 1), (i.choose m : ℝ) * B m *
          (Real.pi ^ (i - m) * |(n : ℝ)| ^ (2 * (i - m)) *
            Real.exp (-Real.pi * (n : ℝ) ^ 2 * (X₀ / 2)))) *
          (2 * Real.pi * |(n : ℝ)|) ^ (k - i)) := by
      simp only [v, Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hv_rw]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left (mul_le_mul ?_ ?_ (norm_nonneg _) ?_) (by positivity)
    · have hcomp1 : ‖iteratedFDeriv ℝ i (f₁ n ∘ ContinuousLinearMap.fst ℝ ℝ ℝ) p‖ ≤
          ‖iteratedFDeriv ℝ i (f₁ n) p.1‖ := by
        rw [(ContinuousLinearMap.fst ℝ ℝ ℝ).iteratedFDeriv_comp_right (hf₁_cd n) p
          (mod_cast le_top)]
        refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
        have hfst : ‖ContinuousLinearMap.fst ℝ ℝ ℝ‖ ≤ 1 :=
          ContinuousLinearMap.norm_fst_le ℝ ℝ ℝ
        calc ‖iteratedFDeriv ℝ i (f₁ n) ((ContinuousLinearMap.fst ℝ ℝ ℝ) p)‖ *
              ∏ _j : Fin i, ‖ContinuousLinearMap.fst ℝ ℝ ℝ‖
          _ = ‖iteratedFDeriv ℝ i (f₁ n) p.1‖ * ‖ContinuousLinearMap.fst ℝ ℝ ℝ‖ ^ i := by simp
          _ ≤ ‖iteratedFDeriv ℝ i (f₁ n) p.1‖ * 1 :=
                mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg _) hfst) (norm_nonneg _)
          _ = ‖iteratedFDeriv ℝ i (f₁ n) p.1‖ := mul_one _
      refine hcomp1.trans ?_
      by_cases hx : p.1 ∈ Metric.closedBall X₀ (X₀ / 2)
      · have hexp_cd : ContDiff ℝ (⊤ : ℕ∞)
            (fun x : ℝ ↦ Real.exp (-Real.pi * (n : ℝ) ^ 2 * x)) :=
          (Real.contDiff_exp.of_le le_top).comp (contDiff_const.mul contDiff_id)
        refine (norm_iteratedFDeriv_mul_le (n := i) b.contDiff hexp_cd p.1
          (mod_cast le_top)).trans ?_
        refine Finset.sum_le_sum fun m _ ↦ ?_
        rw [mul_assoc, mul_assoc (i.choose m : ℝ) (B m)]
        refine mul_le_mul_of_nonneg_left
          (mul_le_mul (hB m p.1) ?_ (norm_nonneg _) (hB_nonneg m)) (by positivity)
        rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
        have hmul_c : (fun x : ℝ ↦ Real.exp (-Real.pi * (n : ℝ) ^ 2 * x)) =
            fun x : ℝ ↦ Real.exp ((-Real.pi * (n : ℝ) ^ 2) * x) := rfl
        rw [hmul_c, _root_.iteratedDeriv_exp_const_mul, Real.norm_eq_abs, abs_mul, abs_pow,
          abs_mul, abs_neg, abs_of_pos Real.pi_pos, abs_pow, abs_of_pos (Real.exp_pos _), mul_pow,
          ← pow_mul, mul_comm 2 (i - m)]
        have hp1 : X₀ / 2 ≤ p.1 := by
          rw [Metric.mem_closedBall, Real.dist_eq, abs_le] at hx; linarith
        have hexp_le : Real.exp (-Real.pi * (n : ℝ) ^ 2 * p.1) ≤
            Real.exp (-Real.pi * (n : ℝ) ^ 2 * (X₀ / 2)) :=
          Real.exp_le_exp.mpr (by
            have : 0 ≤ Real.pi * (n : ℝ) ^ 2 := by positivity
            nlinarith)
        exact mul_le_mul_of_nonneg_left hexp_le (by positivity)
      · have hzero : f₁ n =ᶠ[𝓝 p.1] 0 := by
          rw [Metric.mem_closedBall, not_le] at hx
          have hopen : IsOpen {y : ℝ | b.rOut < dist y X₀} :=
            isOpen_lt continuous_const (continuous_id.dist continuous_const)
          filter_upwards [hopen.mem_nhds hx] with y hy
          simp [f₁, b.zero_of_le_dist (le_of_lt hy)]
        have hder : ‖iteratedFDeriv ℝ i (f₁ n) p.1‖ = 0 := by
          rw [(hzero.iteratedFDeriv ℝ i).eq_of_nhds]
          rcases i with _ | i <;> simp
        rw [hder]
        exact Finset.sum_nonneg fun m _ ↦
          mul_nonneg (mul_nonneg (by positivity) (hB_nonneg m)) (by positivity)
    · rw [(L₂ n).iteratedFDeriv_comp_right (Real.contDiff_cos.of_le le_top) p (mod_cast le_top)]
      refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
      rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs]
      have hcos : |iteratedDeriv (k - i) Real.cos (L₂ n p)| ≤ 1 :=
        Real.abs_iteratedDeriv_cos_le_one _ _
      have hL₂ : ‖L₂ n‖ ≤ 2 * Real.pi * |(n : ℝ)| := by
        refine (norm_smul_le _ _).trans ?_
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_two, abs_of_pos Real.pi_pos]
        exact mul_le_of_le_one_right (by positivity) (ContinuousLinearMap.norm_snd_le ℝ ℝ ℝ)
      calc |iteratedDeriv (k - i) Real.cos (L₂ n p)| * ∏ _j : Fin (k - i), ‖L₂ n‖
        _ = |iteratedDeriv (k - i) Real.cos (L₂ n p)| * ‖L₂ n‖ ^ (k - i) := by
              simp only [Finset.prod_const, Finset.card_fin]
        _ ≤ 1 * (2 * Real.pi * |(n : ℝ)|) ^ (k - i) :=
              mul_le_mul hcos (pow_le_pow_left₀ (norm_nonneg _) hL₂ _) (by positivity) zero_le_one
        _ = (2 * Real.pi * |(n : ℝ)|) ^ (k - i) := one_mul _
    · exact Finset.sum_nonneg fun m _ ↦
        mul_nonneg (mul_nonneg (by positivity) (hB_nonneg m)) (by positivity)
  have hcd : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ ↦ ∑' n : ℤ, g n p) :=
    contDiff_tsum hg_cd hv_sum hg_bound
  have heq : (fun p : ℝ × ℝ ↦ ∑' n : ℤ, g n p) =ᶠ[𝓝 (X₀, Y₀)]
      fun p : ℝ × ℝ ↦ jacobiTheta₂Cos p.1 p.2 := by
    filter_upwards [continuousAt_fst.eventually b.eventuallyEq_one] with p hp
    have hp1 : b p.1 = 1 := by simpa only [Pi.one_apply] using hp
    simp only [g, f₁, L₂, FunLike.coe_smul, Pi.smul_apply,
      ContinuousLinearMap.coe_snd', smul_eq_mul, hp1, one_mul, jacobiTheta₂Cos_def]
  exact hcd.contDiffAt.congr_of_eventuallyEq heq.symm

/-- Smoothness in $X \in (0, \infty)$ for fixed $Y \in \mathbb{R}$. -/
theorem contDiffOn_jacobiTheta₂Cos_left (Y : ℝ) :
    ContDiffOn ℝ ∞ (fun X : ℝ ↦ jacobiTheta₂Cos X Y) (Ioi 0) :=
  contDiffOn_jacobiTheta₂Cos.comp (contDiff_id.prodMk contDiff_const).contDiffOn
    fun _ hX ↦ ⟨hX, mem_univ _⟩

/-- Smoothness in $Y \in \mathbb{R}$ for fixed $X > 0$. -/
theorem contDiff_jacobiTheta₂Cos_right {X : ℝ} (hX : 0 < X) :
    ContDiff ℝ ∞ (jacobiTheta₂Cos X) := by
  rw [← contDiffOn_univ]
  exact contDiffOn_jacobiTheta₂Cos.comp (contDiff_const.prodMk contDiff_id).contDiffOn
    fun _ _ ↦ ⟨hX, mem_univ _⟩

/-- Oddness in $Y$: $\partial_Y \vartheta(X; -Y) = -\partial_Y \vartheta(X; Y)$ ($X > 0$). -/
theorem deriv_jacobiTheta₂Cos_right_neg_right {X : ℝ} (hX : 0 < X) (Y : ℝ) :
    deriv (jacobiTheta₂Cos X) (-Y) = -deriv (jacobiTheta₂Cos X) Y := by
  rw [deriv_jacobiTheta₂Cos_right hX, deriv_jacobiTheta₂Cos_right hX]
  have hsin : (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) *
      Real.exp (-Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 * X) *
        Real.sin (2 * Real.pi * ((n + 1 : ℕ) : ℝ) * (-Y))) =
      fun n : ℕ ↦ -(((n + 1 : ℕ) : ℝ) *
        Real.exp (-Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 * X) *
          Real.sin (2 * Real.pi * ((n + 1 : ℕ) : ℝ) * Y)) := by
    ext n; rw [mul_neg, Real.sin_neg, mul_neg]
  rw [hsin, tsum_neg]; ring

/-- $1$-periodicity of $\partial_Y \vartheta(X; \cdot)$ ($X > 0$). -/
theorem deriv_jacobiTheta₂Cos_right_add_one {X : ℝ} (hX : 0 < X) (Y : ℝ) :
    deriv (jacobiTheta₂Cos X) (Y + 1) = deriv (jacobiTheta₂Cos X) Y := by
  have hd : HasDerivAt (fun y : ℝ ↦ jacobiTheta₂Cos X (y + 1))
      (deriv (jacobiTheta₂Cos X) (Y + 1)) Y := by
    rw [deriv_jacobiTheta₂Cos_right hX (Y + 1)]
    simpa only [Function.comp_def, id_eq, mul_one] using
      (hasDerivAt_jacobiTheta₂Cos_right hX (Y + 1)).comp Y ((hasDerivAt_id Y).add_const 1)
  rw [show (fun y : ℝ ↦ jacobiTheta₂Cos X (y + 1)) = jacobiTheta₂Cos X from
    funext (jacobiTheta₂Cos_add_one X)] at hd
  exact hd.deriv.symm

/-- Vanishing $\partial_Y \vartheta(X; 0) = 0$ ($X > 0$). -/
theorem deriv_jacobiTheta₂Cos_right_zero {X : ℝ} (hX : 0 < X) :
    deriv (jacobiTheta₂Cos X) 0 = 0 := by
  rw [deriv_jacobiTheta₂Cos_right hX 0]; simp

/-- Vanishing $\partial_Y \vartheta(X; 1 / 2) = 0$ ($X > 0$). -/
theorem deriv_jacobiTheta₂Cos_right_half {X : ℝ} (hX : 0 < X) :
    deriv (jacobiTheta₂Cos X) (1 / 2) = 0 := by
  rw [deriv_jacobiTheta₂Cos_right hX (1 / 2)]
  have hzero : ∀ n : ℕ, ((n + 1 : ℕ) : ℝ) *
      Real.exp (-Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 * X) *
        Real.sin (2 * Real.pi * ((n + 1 : ℕ) : ℝ) * (1 / 2)) = 0 := fun n ↦ by
    rw [show 2 * Real.pi * ((n + 1 : ℕ) : ℝ) * (1 / 2) = ((n + 1 : ℕ) : ℝ) * Real.pi by ring,
      Real.sin_nat_mul_pi]; simp
  simp_rw [hzero]; simp

/-- Bilateral series formula for $\partial_X \vartheta(X; Y)$ ($X > 0$, $Y \in \mathbb{R}$):
$\partial_X \vartheta(X; Y) = -\pi \sum_{n \in \mathbb{Z}} n^2 e^{-\pi n^2 X} \cos(2\pi n Y)$. -/
theorem deriv_jacobiTheta₂Cos_left_eq_tsum_int {X : ℝ} (hX : 0 < X) (Y : ℝ) :
    deriv (fun t : ℝ ↦ jacobiTheta₂Cos t Y) X =
      -Real.pi * ∑' n : ℤ, (n : ℝ) ^ 2 *
        Real.exp (-Real.pi * (n : ℝ) ^ 2 * X) * Real.cos (2 * Real.pi * (n : ℝ) * Y) := by
  rw [deriv_jacobiTheta₂Cos_left hX Y,
    tsum_int_of_even (summable_pow_mul_exp_neg_pi_mul_sq_cos_int 2 hX Y)]
  · simp only [Int.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul,
      zero_add, Int.cast_natCast]; ring
  · intro n; simp [Real.cos_neg]

private lemma hasDerivAt_tsum_nat_mul_exp_neg_pi_mul_sq (φ : ℕ → ℝ) (hφ : ∀ n : ℕ, |φ n| ≤ 1)
    (k : ℕ) {X : ℝ} (hX : 0 < X) :
    HasDerivAt
      (fun t : ℝ ↦ ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ k *
        Real.exp (-Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 * t) * φ n)
      (-Real.pi * ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ (k + 2) *
        Real.exp (-Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 * X) * φ n) X := by
  let g : ℕ → ℝ → ℝ := fun n t ↦
    ((n + 1 : ℕ) : ℝ) ^ k * Real.exp (-Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 * t) * φ n
  let g' : ℕ → ℝ → ℝ := fun n t ↦
    -Real.pi * (((n + 1 : ℕ) : ℝ) ^ (k + 2) *
      Real.exp (-Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 * t) * φ n)
  let u : ℕ → ℝ := fun n ↦
    Real.pi * (((n + 1 : ℕ) : ℝ) ^ (k + 2) *
      Real.exp (-Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 * (X / 2)))
  have hu : Summable u :=
    (summable_pow_mul_exp_neg_pi_mul_sq_nat (k + 2) (half_pos hX)).mul_left Real.pi
  have hg : ∀ n t, t ∈ Ioi (X / 2) → HasDerivAt (g n) (g' n t) t := fun n t _ ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ -Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 * s)
        (-Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2) t := by
      simpa only [id_eq, mul_one] using
        (hasDerivAt_id t).const_mul (-Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2)
    convert ((h1.exp.const_mul (((n + 1 : ℕ) : ℝ) ^ k)).mul_const (φ n)) using 1
    simp only [g', pow_add]; ring
  have hg' : ∀ n t, t ∈ Ioi (X / 2) → ‖g' n t‖ ≤ u n := fun n t ht ↦ by
    have hpow : (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) ^ (k + 2) := by positivity
    simp only [g', u, Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos Real.pi_pos,
      abs_of_nonneg hpow, abs_of_pos (Real.exp_pos _)]
    have hexp_le : Real.exp (-Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 * t) ≤
        Real.exp (-Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 * (X / 2)) :=
      Real.exp_le_exp.mpr (by
        have : 0 ≤ Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 := by positivity
        nlinarith [le_of_lt ht])
    refine mul_le_mul_of_nonneg_left ?_ Real.pi_pos.le
    calc ((n + 1 : ℕ) : ℝ) ^ (k + 2) * Real.exp (-Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 * t) * |φ n|
      _ ≤ ((n + 1 : ℕ) : ℝ) ^ (k + 2) * Real.exp (-Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 * t) * 1 :=
          mul_le_mul_of_nonneg_left (hφ n) (by positivity)
      _ = ((n + 1 : ℕ) : ℝ) ^ (k + 2) * Real.exp (-Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 * t) :=
          mul_one _
      _ ≤ ((n + 1 : ℕ) : ℝ) ^ (k + 2) * Real.exp (-Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 * (X / 2)) :=
          mul_le_mul_of_nonneg_left hexp_le hpow
  have hXmem : X ∈ Ioi (X / 2) := half_lt_self hX
  simpa only [g, g', tsum_mul_left] using
    hasDerivAt_tsum_of_isPreconnected hu isOpen_Ioi isPreconnected_Ioi hg hg' hXmem
      (summable_nat_of_abs_le_pow_mul_exp k hX hφ) hXmem

private lemma hasDerivAt_tsum_nat_trig_right (a : ℕ → ℝ)
    (ha : Summable fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) * |a n|) (Y : ℝ) :
    HasDerivAt
      (fun y : ℝ ↦ ∑' n : ℕ, a n * Real.cos (2 * Real.pi * ((n + 1 : ℕ) : ℝ) * y))
      (-2 * Real.pi * ∑' n : ℕ,
        ((n + 1 : ℕ) : ℝ) * a n * Real.sin (2 * Real.pi * ((n + 1 : ℕ) : ℝ) * Y)) Y := by
  let g : ℕ → ℝ → ℝ := fun n y ↦ a n * Real.cos (2 * Real.pi * ((n + 1 : ℕ) : ℝ) * y)
  let g' : ℕ → ℝ → ℝ := fun n y ↦
    -2 * Real.pi * (((n + 1 : ℕ) : ℝ) * a n * Real.sin (2 * Real.pi * ((n + 1 : ℕ) : ℝ) * y))
  let u : ℕ → ℝ := fun n ↦ 2 * Real.pi * (((n + 1 : ℕ) : ℝ) * |a n|)
  have hg : ∀ n y, y ∈ univ → HasDerivAt (g n) (g' n y) y := fun n y _ ↦ by
    have h1 : HasDerivAt (fun z : ℝ ↦ 2 * Real.pi * ((n + 1 : ℕ) : ℝ) * z)
        (2 * Real.pi * ((n + 1 : ℕ) : ℝ)) y := by
      simpa only [id_eq, mul_one] using
        (hasDerivAt_id y).const_mul (2 * Real.pi * ((n + 1 : ℕ) : ℝ))
    convert (h1.cos).const_mul (a n) using 1; simp only [g']; ring
  have hg' : ∀ n y, y ∈ univ → ‖g' n y‖ ≤ u n := fun n y _ ↦ by
    simp only [g', u, Real.norm_eq_abs, abs_mul, abs_neg, abs_two, abs_of_pos Real.pi_pos,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ))]
    exact mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one _)) (by positivity)
  have hsum_a : Summable fun n : ℕ ↦ a n * Real.cos (2 * Real.pi * ((n + 1 : ℕ) : ℝ) * Y) :=
    ha.of_norm_bounded fun n ↦ by
      rw [Real.norm_eq_abs, abs_mul]
      have hn1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
      exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)).trans
        (le_mul_of_one_le_left (abs_nonneg _) hn1)
  simpa only [g, g', tsum_mul_left] using
    hasDerivAt_tsum_of_isPreconnected (ha.mul_left (2 * Real.pi)) isOpen_univ isPreconnected_univ
      hg hg' (mem_univ Y) hsum_a (mem_univ Y)

/-- One-dimensional heat equation in `HasDerivAt` form:
$\partial_{YY} \vartheta(X; Y) = 4\pi \partial_X \vartheta(X; Y)$ ($X > 0$). -/
theorem hasDerivAt_deriv_jacobiTheta₂Cos_right_right {X : ℝ} (hX : 0 < X) (Y : ℝ) :
    HasDerivAt (deriv (jacobiTheta₂Cos X))
      (4 * Real.pi * deriv (fun t : ℝ ↦ jacobiTheta₂Cos t Y) X) Y := by
  let g : ℕ → ℝ → ℝ := fun n y ↦ ((n + 1 : ℕ) : ℝ) *
    Real.exp (-Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 * X) *
      Real.sin (2 * Real.pi * ((n + 1 : ℕ) : ℝ) * y)
  let g' : ℕ → ℝ → ℝ := fun n y ↦ 2 * Real.pi * (((n + 1 : ℕ) : ℝ) ^ 2 *
    Real.exp (-Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 * X) *
      Real.cos (2 * Real.pi * ((n + 1 : ℕ) : ℝ) * y))
  let u : ℕ → ℝ := fun n ↦ 2 * Real.pi * (((n + 1 : ℕ) : ℝ) ^ 2 *
    Real.exp (-Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 * X))
  have hg : ∀ n y, y ∈ univ → HasDerivAt (g n) (g' n y) y := fun n y _ ↦ by
    have h1 : HasDerivAt (fun z : ℝ ↦ 2 * Real.pi * ((n + 1 : ℕ) : ℝ) * z)
        (2 * Real.pi * ((n + 1 : ℕ) : ℝ)) y := by
      simpa only [id_eq, mul_one] using
        (hasDerivAt_id y).const_mul (2 * Real.pi * ((n + 1 : ℕ) : ℝ))
    exact (h1.sin.const_mul _).congr_deriv (by simp only [g']; ring)
  have hg' : ∀ n y, y ∈ univ → ‖g' n y‖ ≤ u n := fun n y _ ↦ by
    have hp : 0 < ((n + 1 : ℕ) : ℝ) ^ 2 * Real.exp (-Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 * X) := by
      positivity
    simp only [g', u, Real.norm_eq_abs]
    rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi), abs_mul, abs_of_pos hp]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hp.le (Real.abs_cos_le_one _))
      (by positivity)
  have hsum_g : Summable fun n : ℕ ↦ g n Y := by
    simpa only [pow_one] using summable_pow_mul_exp_neg_pi_mul_sq_sin_nat 1 hX Y
  have htsum := hasDerivAt_tsum_of_isPreconnected
    ((summable_pow_mul_exp_neg_pi_mul_sq_nat 2 hX).mul_left (2 * Real.pi))
    isOpen_univ isPreconnected_univ hg hg' (mem_univ Y) hsum_g (mem_univ Y)
  have heq : deriv (jacobiTheta₂Cos X) = fun y : ℝ ↦ -4 * Real.pi * ∑' n : ℕ, g n y :=
    funext fun y ↦ deriv_jacobiTheta₂Cos_right hX y
  rw [heq]
  refine (htsum.const_mul (-4 * Real.pi)).congr_deriv ?_
  rw [deriv_jacobiTheta₂Cos_left hX Y]
  simp only [g', tsum_mul_left]; ring

/-- One-dimensional heat equation $\partial_{YY} \vartheta(X; Y) = 4\pi \partial_X \vartheta(X; Y)$
($X > 0$, $Y \in \mathbb{R}$). -/
theorem deriv_right_deriv_jacobiTheta₂Cos_right_eq {X : ℝ} (hX : 0 < X) (Y : ℝ) :
    deriv (deriv (jacobiTheta₂Cos X)) Y =
      4 * Real.pi * deriv (fun t : ℝ ↦ jacobiTheta₂Cos t Y) X :=
  (hasDerivAt_deriv_jacobiTheta₂Cos_right_right hX Y).deriv

/-- Termwise mixed derivative $\partial_X \partial_Y \vartheta(X; Y)$ ($X > 0$):
$\partial_X \partial_Y \vartheta(X; Y) = 4\pi^2 \sum_{n = 0}^{\infty} (n + 1)^3
e^{-\pi (n + 1)^2 X} \sin(2\pi (n + 1) Y)$. -/
theorem hasDerivAt_deriv_jacobiTheta₂Cos_right_left {X : ℝ} (hX : 0 < X) (Y : ℝ) :
    HasDerivAt (fun t : ℝ ↦ deriv (jacobiTheta₂Cos t) Y)
      (4 * Real.pi ^ 2 * ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ 3 *
        Real.exp (-Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 * X) *
          Real.sin (2 * Real.pi * ((n + 1 : ℕ) : ℝ) * Y)) X := by
  let φ : ℕ → ℝ := fun n ↦ Real.sin (2 * Real.pi * ((n + 1 : ℕ) : ℝ) * Y)
  have hφ : ∀ n, |φ n| ≤ 1 := fun _ ↦ Real.abs_sin_le_one _
  have hbase := (hasDerivAt_tsum_nat_mul_exp_neg_pi_mul_sq φ hφ 1 hX).const_mul (-4 * Real.pi)
  have heq : (fun t : ℝ ↦ -4 * Real.pi * ∑' n : ℕ,
      ((n + 1 : ℕ) : ℝ) ^ 1 * Real.exp (-Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 * t) * φ n) =ᶠ[𝓝 X]
      fun t : ℝ ↦ deriv (jacobiTheta₂Cos t) Y := by
    filter_upwards [isOpen_Ioi.mem_nhds hX] with t ht
    simp only [φ, pow_one, (deriv_jacobiTheta₂Cos_right ht Y).symm]
  exact (hbase.congr_of_eventuallyEq heq.symm).congr_deriv (by ring)

/-- Explicit unilateral sine series for $\partial_X \partial_Y \vartheta(X; Y)$ ($X > 0$). -/
theorem deriv_left_deriv_jacobiTheta₂Cos_right_eq_tsum_nat {X : ℝ} (hX : 0 < X) (Y : ℝ) :
    deriv (fun t : ℝ ↦ deriv (jacobiTheta₂Cos t) Y) X =
      4 * Real.pi ^ 2 * ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ 3 *
        Real.exp (-Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 * X) *
          Real.sin (2 * Real.pi * ((n + 1 : ℕ) : ℝ) * Y) :=
  (hasDerivAt_deriv_jacobiTheta₂Cos_right_left hX Y).deriv

/-- Termwise mixed derivative $\partial_Y \partial_X \vartheta(X; Y)$ ($X > 0$, $Y \in \mathbb{R}$),
establishing Schwarz mixed-partial symmetry. -/
theorem hasDerivAt_deriv_jacobiTheta₂Cos_left_right {X : ℝ} (hX : 0 < X) (Y : ℝ) :
    HasDerivAt (fun y : ℝ ↦ deriv (fun t : ℝ ↦ jacobiTheta₂Cos t y) X)
      (4 * Real.pi ^ 2 * ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ 3 *
        Real.exp (-Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 * X) *
          Real.sin (2 * Real.pi * ((n + 1 : ℕ) : ℝ) * Y)) Y := by
  let a : ℕ → ℝ := fun n ↦
    ((n + 1 : ℕ) : ℝ) ^ 2 * Real.exp (-Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 * X)
  have ha : Summable fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) * |a n| :=
    (summable_pow_mul_exp_neg_pi_mul_sq_nat 3 hX).congr fun n ↦ by
      rw [abs_of_nonneg (by positivity : 0 ≤ a n)]; dsimp only [a]; ring
  have hbase := (hasDerivAt_tsum_nat_trig_right a ha Y).const_mul (-2 * Real.pi)
  have heq : (fun y : ℝ ↦ -2 * Real.pi * ∑' n : ℕ,
      a n * Real.cos (2 * Real.pi * ((n + 1 : ℕ) : ℝ) * y)) =
      fun y : ℝ ↦ deriv (fun t : ℝ ↦ jacobiTheta₂Cos t y) X :=
    funext fun y ↦ by simp only [a, (deriv_jacobiTheta₂Cos_left hX y).symm]
  rw [heq] at hbase
  refine hbase.congr_deriv ?_
  have hterm : (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) * a n *
      Real.sin (2 * Real.pi * ((n + 1 : ℕ) : ℝ) * Y)) =
      fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) ^ 3 * Real.exp (-Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 * X) *
        Real.sin (2 * Real.pi * ((n + 1 : ℕ) : ℝ) * Y) := funext fun n ↦ by simp only [a]; ring
  rw [hterm]; ring

/-- Schwarz mixed-partial equality $\partial_Y \partial_X \vartheta(X; Y) =
\partial_X \partial_Y \vartheta(X; Y)$ ($X > 0$). -/
theorem deriv_right_deriv_jacobiTheta₂Cos_left_eq_deriv_left_deriv_right
    {X : ℝ} (hX : 0 < X) (Y : ℝ) :
    deriv (fun y : ℝ ↦ deriv (fun t : ℝ ↦ jacobiTheta₂Cos t y) X) Y =
      deriv (fun t : ℝ ↦ deriv (jacobiTheta₂Cos t) Y) X := by
  rw [(hasDerivAt_deriv_jacobiTheta₂Cos_left_right hX Y).deriv,
    deriv_left_deriv_jacobiTheta₂Cos_right_eq_tsum_nat hX Y]

/-- Termwise second $X$-derivative $\partial_{XX} \vartheta(X; Y)$ ($X > 0$):
$\partial_{XX} \vartheta(X; Y) = 2\pi^2 \sum_{n = 0}^{\infty} (n + 1)^4 e^{-\pi (n + 1)^2 X}
\cos(2\pi (n + 1) Y)$. -/
theorem hasDerivAt_deriv_jacobiTheta₂Cos_left_left {X : ℝ} (hX : 0 < X) (Y : ℝ) :
    HasDerivAt (fun t : ℝ ↦ deriv (fun u : ℝ ↦ jacobiTheta₂Cos u Y) t)
      (2 * Real.pi ^ 2 * ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ 4 *
        Real.exp (-Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 * X) *
          Real.cos (2 * Real.pi * ((n + 1 : ℕ) : ℝ) * Y)) X := by
  let φ : ℕ → ℝ := fun n ↦ Real.cos (2 * Real.pi * ((n + 1 : ℕ) : ℝ) * Y)
  have hφ : ∀ n, |φ n| ≤ 1 := fun _ ↦ Real.abs_cos_le_one _
  have hbase := (hasDerivAt_tsum_nat_mul_exp_neg_pi_mul_sq φ hφ 2 hX).const_mul (-2 * Real.pi)
  have heq : (fun t : ℝ ↦ -2 * Real.pi * ∑' n : ℕ,
      ((n + 1 : ℕ) : ℝ) ^ 2 * Real.exp (-Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 * t) * φ n) =ᶠ[𝓝 X]
      fun t : ℝ ↦ deriv (fun u : ℝ ↦ jacobiTheta₂Cos u Y) t := by
    filter_upwards [isOpen_Ioi.mem_nhds hX] with t ht
    simp only [φ, (deriv_jacobiTheta₂Cos_left ht Y).symm]
  exact (hbase.congr_of_eventuallyEq heq.symm).congr_deriv (by ring)

/-- Explicit unilateral cosine series for $\partial_{XX} \vartheta(X; Y)$ ($X > 0$). -/
theorem deriv_left_deriv_jacobiTheta₂Cos_left_eq_tsum_nat {X : ℝ} (hX : 0 < X) (Y : ℝ) :
    deriv (fun t : ℝ ↦ deriv (fun u : ℝ ↦ jacobiTheta₂Cos u Y) t) X =
      2 * Real.pi ^ 2 * ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ 4 *
        Real.exp (-Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 * X) *
          Real.cos (2 * Real.pi * ((n + 1 : ℕ) : ℝ) * Y) :=
  (hasDerivAt_deriv_jacobiTheta₂Cos_left_left hX Y).deriv

/-- Bilateral cosine series for $\partial_{XX} \vartheta(X; Y)$ ($X > 0$):
$\partial_{XX} \vartheta(X; Y) = \pi^2 \sum_{n \in \mathbb{Z}} n^4 e^{-\pi n^2 X} \cos(2\pi n Y)$.
-/
theorem deriv_left_deriv_jacobiTheta₂Cos_left_eq_tsum_int {X : ℝ} (hX : 0 < X) (Y : ℝ) :
    deriv (fun t : ℝ ↦ deriv (fun u : ℝ ↦ jacobiTheta₂Cos u Y) t) X =
      Real.pi ^ 2 * ∑' n : ℤ, (n : ℝ) ^ 4 *
        Real.exp (-Real.pi * (n : ℝ) ^ 2 * X) * Real.cos (2 * Real.pi * (n : ℝ) * Y) := by
  rw [deriv_left_deriv_jacobiTheta₂Cos_left_eq_tsum_nat hX Y,
    tsum_int_of_even (summable_pow_mul_exp_neg_pi_mul_sq_cos_int 4 hX Y)]
  · simp only [Int.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul,
      zero_add, Int.cast_natCast]; ring
  · intro n
    rw [show ((-n : ℤ) : ℝ) ^ 4 = (n : ℝ) ^ 4 by push_cast; ring,
      show ((-n : ℤ) : ℝ) ^ 2 = (n : ℝ) ^ 2 by push_cast; ring,
      show 2 * Real.pi * ((-n : ℤ) : ℝ) * Y = -(2 * Real.pi * (n : ℝ) * Y) by push_cast; ring,
      Real.cos_neg]

/-! ### Higher Poisson-Summed Derivative Formulas -/

/-- Poisson-summed formula for $\partial_Y \vartheta(X; Y)$ written in terms of $(n - Y)$ ($X > 0$):
$\partial_Y \vartheta(X; Y) = 2\pi X^{-3/2} \sum_{n \in \mathbb{Z}} (n - Y) e^{-\pi (n - Y)^2 / X}$.
-/
theorem deriv_jacobiTheta₂Cos_right_eq_poisson_sub {X : ℝ} (hX : 0 < X) (Y : ℝ) :
    deriv (jacobiTheta₂Cos X) Y =
      2 * Real.pi * X ^ (-(3 / 2 : ℝ)) *
        ∑' n : ℤ, ((n : ℝ) - Y) * Real.exp (-Real.pi * ((n : ℝ) - Y) ^ 2 / X) := by
  rw [deriv_jacobiTheta₂Cos_right_eq_poisson hX Y]
  have hneg : (fun n : ℤ ↦ (Y - (n : ℝ)) * Real.exp (-Real.pi * (Y - (n : ℝ)) ^ 2 / X)) =
      fun n : ℤ ↦ -(((n : ℝ) - Y) * Real.exp (-Real.pi * ((n : ℝ) - Y) ^ 2 / X)) := by
    ext n
    rw [show (Y - (n : ℝ)) ^ 2 = ((n : ℝ) - Y) ^ 2 by ring]; ring
  rw [hneg, tsum_neg]; ring

private lemma hasDerivAt_tsum_sub_pow_mul_exp_neg_pi_div (k : ℕ) {X : ℝ} (hX : 0 < X) (Y : ℝ) :
    HasDerivAt
      (fun t : ℝ ↦ ∑' n : ℤ, ((n : ℝ) - Y) ^ k *
        Real.exp (-Real.pi * ((n : ℝ) - Y) ^ 2 / t))
      (Real.pi / X ^ 2 * ∑' n : ℤ, ((n : ℝ) - Y) ^ (k + 2) *
        Real.exp (-Real.pi * ((n : ℝ) - Y) ^ 2 / X)) X := by
  let g : ℤ → ℝ → ℝ := fun n t ↦
    ((n : ℝ) - Y) ^ k * Real.exp (-Real.pi * ((n : ℝ) - Y) ^ 2 / t)
  let g' : ℤ → ℝ → ℝ := fun n t ↦
    Real.pi / t ^ 2 * (((n : ℝ) - Y) ^ (k + 2) * Real.exp (-Real.pi * ((n : ℝ) - Y) ^ 2 / t))
  let u : ℤ → ℝ := fun n ↦
    4 * Real.pi / X ^ 2 *
      (|(n : ℝ) - Y| ^ (k + 2) * Real.exp (-Real.pi * ((n : ℝ) - Y) ^ 2 / (2 * X)))
  have hu : Summable u := by
    have hnorm := (summable_sub_pow_mul_exp_neg_pi_mul_sq_div (k + 2) (mul_pos two_pos hX) Y).norm
    refine (hnorm.mul_left (4 * Real.pi / X ^ 2)).congr fun n ↦ ?_
    simp only [u, Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos (Real.exp_pos _)]
  have hg : ∀ n t, t ∈ Ioo (X / 2) (2 * X) → HasDerivAt (g n) (g' n t) t := fun n t ht ↦ by
    have ht0 : t ≠ 0 := (lt_trans (half_pos hX) ht.1).ne'
    have h1 : HasDerivAt (fun s : ℝ ↦ -Real.pi * ((n : ℝ) - Y) ^ 2 / s)
        ((0 * t - (-Real.pi * ((n : ℝ) - Y) ^ 2) * 1) / t ^ 2) t :=
      (hasDerivAt_const t (-Real.pi * ((n : ℝ) - Y) ^ 2)).div (hasDerivAt_id t) ht0
    convert (h1.exp.const_mul (((n : ℝ) - Y) ^ k)) using 1
    simp only [g', pow_add]; field_simp [ht0]; ring
  have hg' : ∀ n t, t ∈ Ioo (X / 2) (2 * X) → ‖g' n t‖ ≤ u n := fun n t ht ↦ by
    have ht0 : 0 < t := lt_trans (half_pos hX) ht.1
    have ht_sq : (X / 2) ^ 2 ≤ t ^ 2 := sq_le_sq' (by linarith [ht.1]) ht.1.le
    have hcoeff : Real.pi / t ^ 2 ≤ 4 * Real.pi / X ^ 2 :=
      (div_le_div_of_nonneg_left Real.pi_pos.le (by positivity) ht_sq).trans_eq
        (by field_simp [hX.ne']; norm_num)
    have hexp_le : Real.exp (-Real.pi * ((n : ℝ) - Y) ^ 2 / t) ≤
        Real.exp (-Real.pi * ((n : ℝ) - Y) ^ 2 / (2 * X)) := by
      rw [Real.exp_le_exp, div_eq_mul_inv, div_eq_mul_inv]
      exact mul_le_mul_of_nonpos_left (inv_anti₀ ht0 ht.2.le) (by
        have : 0 ≤ Real.pi * ((n : ℝ) - Y) ^ 2 := by positivity
        linarith)
    simp only [g', u, Real.norm_eq_abs, abs_mul, abs_pow,
      abs_of_pos (div_pos Real.pi_pos (sq_pos_of_ne_zero ht0.ne')), abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul hcoeff (mul_le_mul_of_nonneg_left hexp_le (by positivity))
      (by positivity) (by positivity)
  have hXmem : X ∈ Ioo (X / 2) (2 * X) := ⟨half_lt_self hX, by linarith⟩
  simpa only [g, g', tsum_mul_left] using
    hasDerivAt_tsum_of_isPreconnected hu isOpen_Ioo isPreconnected_Ioo hg hg' hXmem
      (summable_sub_pow_mul_exp_neg_pi_mul_sq_div k hX Y) hXmem

/-- Poisson-summed formula for $\partial_X \vartheta(X; Y)$ ($X > 0$, $Y \in \mathbb{R}$):
$\partial_X \vartheta(X; Y) = X^{-5/2} \sum_{n \in \mathbb{Z}} \bigl(\pi (n - Y)^2 - X / 2\bigr)
e^{-\pi (n - Y)^2 / X}$. -/
theorem deriv_jacobiTheta₂Cos_left_eq_poisson {X : ℝ} (hX : 0 < X) (Y : ℝ) :
    deriv (fun t : ℝ ↦ jacobiTheta₂Cos t Y) X =
      X ^ (-(5 / 2 : ℝ)) * ∑' n : ℤ,
        (Real.pi * ((n : ℝ) - Y) ^ 2 - X / 2) * Real.exp (-Real.pi * ((n : ℝ) - Y) ^ 2 / X) := by
  have hpow : HasDerivAt (fun t : ℝ ↦ t ^ (-(1 / 2 : ℝ)))
      ((-(1 / 2 : ℝ)) * X ^ (-(3 / 2 : ℝ))) X := by
    convert Real.hasDerivAt_rpow_const (Or.inl hX.ne') (p := -(1 / 2 : ℝ)) using 2; norm_num
  have htsum := hasDerivAt_tsum_sub_pow_mul_exp_neg_pi_div 0 hX Y
  simp only [pow_zero, one_mul, zero_add] at htsum
  have heq : (fun t : ℝ ↦ jacobiTheta₂Cos t Y) =ᶠ[𝓝 X]
      fun t : ℝ ↦ t ^ (-(1 / 2 : ℝ)) *
        ∑' n : ℤ, Real.exp (-Real.pi * ((n : ℝ) - Y) ^ 2 / t) := by
    filter_upwards [isOpen_Ioi.mem_nhds hX] with t ht
    exact jacobiTheta₂Cos_eq_poisson ht Y
  rw [((hpow.mul htsum).congr_of_eventuallyEq heq).deriv]
  have hadd : (fun n : ℤ ↦
      (Real.pi * ((n : ℝ) - Y) ^ 2 - X / 2) * Real.exp (-Real.pi * ((n : ℝ) - Y) ^ 2 / X)) =
      fun n : ℤ ↦ Real.pi * (((n : ℝ) - Y) ^ 2 * Real.exp (-Real.pi * ((n : ℝ) - Y) ^ 2 / X)) -
        (X / 2) * Real.exp (-Real.pi * ((n : ℝ) - Y) ^ 2 / X) := funext fun _ ↦ by ring
  have hs0 : Summable fun n : ℤ ↦ Real.exp (-Real.pi * ((n : ℝ) - Y) ^ 2 / X) := by
    simpa only [pow_zero, one_mul] using summable_sub_pow_mul_exp_neg_pi_mul_sq_div 0 hX Y
  have hs2 := summable_sub_pow_mul_exp_neg_pi_mul_sq_div 2 hX Y
  rw [hadd, (hs2.mul_left Real.pi).tsum_sub (hs0.mul_left (X / 2)), tsum_mul_left, tsum_mul_left]
  have hx0 : X ^ (-(1 / 2 : ℝ)) = X ^ (-(5 / 2 : ℝ)) * X ^ (2 : ℝ) := by
    rw [← Real.rpow_add hX]; norm_num
  have hx1 : X ^ (-(3 / 2 : ℝ)) = X ^ (-(5 / 2 : ℝ)) * X := by
    calc X ^ (-(3 / 2 : ℝ)) = X ^ (-(5 / 2 : ℝ) + 1) := by norm_num
      _ = X ^ (-(5 / 2 : ℝ)) * X ^ (1 : ℝ) := Real.rpow_add hX _ _
      _ = X ^ (-(5 / 2 : ℝ)) * X := by rw [Real.rpow_one]
  rw [hx0, hx1, Real.rpow_two]; field_simp [hX.ne']; ring

/-- Poisson-summed formula for $\partial_X \partial_Y \vartheta(X; Y)$ ($X > 0$,
$Y \in \mathbb{R}$): $\partial_X \partial_Y \vartheta(X; Y) =
\pi X^{-7/2} \bigl(-3 X \sum_n (n - Y) e^{-\pi (n - Y)^2 / X}
+ 2\pi \sum_n (n - Y)^3 e^{-\pi (n - Y)^2 / X}\bigr)$. -/
theorem deriv_left_deriv_jacobiTheta₂Cos_right_eq_poisson {X : ℝ} (hX : 0 < X) (Y : ℝ) :
    deriv (fun t : ℝ ↦ deriv (jacobiTheta₂Cos t) Y) X =
      Real.pi * X ^ (-(7 / 2 : ℝ)) *
        (-3 * X * ∑' n : ℤ, ((n : ℝ) - Y) * Real.exp (-Real.pi * ((n : ℝ) - Y) ^ 2 / X) +
          2 * Real.pi *
            ∑' n : ℤ, ((n : ℝ) - Y) ^ 3 * Real.exp (-Real.pi * ((n : ℝ) - Y) ^ 2 / X)) := by
  have hpow : HasDerivAt (fun t : ℝ ↦ 2 * Real.pi * t ^ (-(3 / 2 : ℝ)))
      (2 * Real.pi * (-(3 / 2 : ℝ) * X ^ (-(5 / 2 : ℝ)))) X := by
    refine HasDerivAt.const_mul (2 * Real.pi) ?_
    convert Real.hasDerivAt_rpow_const (Or.inl hX.ne') (p := -(3 / 2 : ℝ)) using 2; norm_num
  have htsum := hasDerivAt_tsum_sub_pow_mul_exp_neg_pi_div 1 hX Y
  simp only [pow_one] at htsum
  have heq : (fun t : ℝ ↦ deriv (jacobiTheta₂Cos t) Y) =ᶠ[𝓝 X]
      fun t : ℝ ↦ 2 * Real.pi * t ^ (-(3 / 2 : ℝ)) *
        ∑' n : ℤ, ((n : ℝ) - Y) * Real.exp (-Real.pi * ((n : ℝ) - Y) ^ 2 / t) := by
    filter_upwards [isOpen_Ioi.mem_nhds hX] with t ht
    exact deriv_jacobiTheta₂Cos_right_eq_poisson_sub ht Y
  rw [((hpow.mul htsum).congr_of_eventuallyEq heq).deriv]
  have hx1 : X ^ (-(5 / 2 : ℝ)) = X ^ (-(7 / 2 : ℝ)) * X := by
    calc X ^ (-(5 / 2 : ℝ)) = X ^ (-(7 / 2 : ℝ) + 1) := by norm_num
      _ = X ^ (-(7 / 2 : ℝ)) * X ^ (1 : ℝ) := Real.rpow_add hX _ _
      _ = X ^ (-(7 / 2 : ℝ)) * X := by rw [Real.rpow_one]
  have hx2 : X ^ (-(3 / 2 : ℝ)) = X ^ (-(7 / 2 : ℝ)) * X ^ 2 := by
    calc X ^ (-(3 / 2 : ℝ)) = X ^ (-(7 / 2 : ℝ) + 2) := by norm_num
      _ = X ^ (-(7 / 2 : ℝ)) * X ^ (2 : ℝ) := Real.rpow_add hX _ _
      _ = X ^ (-(7 / 2 : ℝ)) * X ^ 2 := by rw [Real.rpow_two]
  rw [hx1, hx2]; field_simp [hX.ne']

end Real

end

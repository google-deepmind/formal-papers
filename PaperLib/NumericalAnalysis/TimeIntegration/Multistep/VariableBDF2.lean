module

public import Mathlib.Algebra.Module.LinearMap.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Order.Interval.Finset.Nat
public import PaperLib.NumericalAnalysis.TimeIntegration.VariableStepBDF.Basic

import PaperLib.NumericalAnalysis.TimeIntegration.DiscreteGronwall
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Order.DenselyOrdered

/-!
# Variable-Step BDF2 Method and Discrete Orthogonal Convolution Kernels

This module develops the variable-step second-order backward differentiation formula
($\mathrm{BDF}2$, initialized by backward Euler $\mathrm{BDF}1$ at $n = 1$) together with its
discrete orthogonal convolution (DOC) kernels following Liao–Zhang (Math. Comput. 90, 2021),
Liao–Ji–Wang–Zhang (J. Sci. Comput. 92, 2022), and Di–Wei–Zhang–Zhao (J. Sci. Comput. 92, 2022).
The underlying step-ratio weights and difference operator build on
`PaperLib.NumericalAnalysis.TimeIntegration.VariableStepBDF.Basic` (`vBDF2Coeff0`,
`vBDF2Coeff1`, `vBDF2Coeff2`, `vBDF2Diff`).

## Main declarations

- `NumericalAnalysis.VariableBDF2.stepRatio`, `NumericalAnalysis.VariableBDF2.bdf2Kernel`,
  `NumericalAnalysis.VariableBDF2.bdf2Diff`: adjacent step ratios $r_k = \tau_k / \tau_{k-1}$,
  variable-step $\mathrm{BDF}2$ convolution weights $b^{(n)}_j$ factored via `vBDF2Coeff0` and
  `vBDF2Coeff2`, and the vector-space difference operator $D_2 w^n$ factored via `vBDF2Diff`
  with its linearity and linear-map commutation API.
- `NumericalAnalysis.VariableBDF2.docRatio`, `NumericalAnalysis.VariableBDF2.docKernel`,
  `NumericalAnalysis.VariableBDF2.sum_docKernel_mul_bdf2Kernel`,
  `NumericalAnalysis.VariableBDF2.sum_bdf2Kernel_mul_docKernel`,
  `NumericalAnalysis.VariableBDF2.sum_docKernel_smul_bdf2Diff`: DOC kernels $\theta^{(n)}_j$,
  left and right orthogonality identities, and exact vector-space inversion
  $\sum_{m=1}^n \theta^{(n)}_{n-m} D_2 w^m = w^n - w^{n-1}$.
- `NumericalAnalysis.VariableBDF2.docKernel_pos`,
  `NumericalAnalysis.VariableBDF2.sum_docKernel_row`,
  `NumericalAnalysis.VariableBDF2.sum_sum_docKernel`,
  `NumericalAnalysis.VariableBDF2.sum_docKernel_col_le`: strict positivity, exact row and double
  summation identities, and the $2 \tau_{\max}$ column-sum estimate.
- `NumericalAnalysis.VariableBDF2.bdf2_ratio_cubic_nonneg`,
  `NumericalAnalysis.VariableBDF2.bdf2Kernel_posSemidef`,
  `NumericalAnalysis.VariableBDF2.docKernel_posSemidef`,
  `NumericalAnalysis.VariableBDF2.docKernel_sum_posSemidef`: elementary algebraic proof of positive
  semi-definiteness of the $\mathrm{BDF}2$ and DOC kernels under $r_k \le 4.8645$.
- `NumericalAnalysis.VariableBDF2.variableStep_discrete_gronwall`: variable-step discrete Grönwall
  inequality via `discrete_gronwall_exp_sum`.
- `NumericalAnalysis.VariableBDF2.bdf1_truncation_error_derivWithin_le`,
  `NumericalAnalysis.VariableBDF2.bdf1_truncation_error_le`,
  `NumericalAnalysis.VariableBDF2.bdf2_truncation_error_derivWithin_le`,
  `NumericalAnalysis.VariableBDF2.bdf2_truncation_error_le`,
  `NumericalAnalysis.VariableBDF2.bdf2_truncation_error_le_max`: temporal truncation error bounds
  for $\mathrm{BDF}1$ startup and variable-step $\mathrm{BDF}2$ derived from
  `VariableStepBDF.Basic`.
- `NumericalAnalysis.VariableBDF2.bdf2Kernel_posSemidef_sharp`,
  `NumericalAnalysis.VariableBDF2.docKernel_posSemidef_sharp`: step-ratio sharpness
  counterexamples.

## References

* Bingyin Zhang, Hongfei Fu, *An efficient two-grid fourth-order compact difference scheme with
  variable-step BDF2 method for the semilinear parabolic equation*, arXiv:2310.09599 (2023)
  (source licensed under CC BY 4.0).
-/

public section

namespace NumericalAnalysis.VariableBDF2

/-! ### Private Combinatorial Helpers -/

section Helpers

private lemma sum_Icc_triangle_swap {M : Type*} [AddCommMonoid M] (n : ℕ) (f : ℕ → ℕ → M) :
    ∑ m ∈ Finset.Icc 1 n, ∑ k ∈ Finset.Icc 1 m, f m k =
      ∑ k ∈ Finset.Icc 1 n, ∑ m ∈ Finset.Icc k n, f m k := by
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_bij (fun p _ ↦ ⟨p.2, p.1⟩)
    (fun ⟨m, k⟩ hp ↦ by simp only [Finset.mem_sigma, Finset.mem_Icc] at hp ⊢; omega)
    (fun ⟨_, _⟩ _ ⟨_, _⟩ _ h ↦ by cases h; rfl)
    (fun ⟨k, m⟩ hp ↦ by
      simp only [Finset.mem_sigma, Finset.mem_Icc] at hp
      exact ⟨⟨m, k⟩, by simp only [Finset.mem_sigma, Finset.mem_Icc]; omega, rfl⟩)
    (fun _ _ ↦ rfl)

private lemma prod_Icc_left (f : ℕ → ℝ) {a b : ℕ} (h : a ≤ b) :
    ∏ i ∈ Finset.Icc a b, f i = f a * ∏ i ∈ Finset.Icc (a + 1) b, f i := by
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_Icc.mpr ⟨le_rfl, h⟩)]
  exact congrArg (f a * ·) (Finset.prod_congr
    (by ext i; simp only [Finset.mem_erase, Finset.mem_Icc]; omega) fun _ _ ↦ rfl)

private lemma prod_Icc_right (f : ℕ → ℝ) {a b : ℕ} (h : a ≤ b) (hb : 1 ≤ b) :
    ∏ i ∈ Finset.Icc a b, f i = (∏ i ∈ Finset.Icc a (b - 1), f i) * f b := by
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_Icc.mpr ⟨h, le_rfl⟩)]
  exact congrArg (· * f b) (Finset.prod_congr
    (by ext i; simp only [Finset.mem_erase, Finset.mem_Icc]; omega) fun _ _ ↦ rfl)

end Helpers

/-! ### Step Ratios and Variable-Step BDF2 Kernels -/

section BDF2Kernels

/-- Adjacent time-step ratio $r_k = \tau_k / \tau_{k-1}$ for $k \ge 2$, and $r_k = 0$ for
$k \le 1$. -/
noncomputable def stepRatio (τ : ℕ → ℝ) (k : ℕ) : ℝ :=
  if k ≤ 1 then 0 else τ k / τ (k - 1)

/-- Definitional unfolding of `stepRatio`. -/
lemma stepRatio_def (τ : ℕ → ℝ) (k : ℕ) :
    stepRatio τ k = if k ≤ 1 then 0 else τ k / τ (k - 1) := by rfl

@[simp]
lemma stepRatio_zero (τ : ℕ → ℝ) : stepRatio τ 0 = 0 := by simp [stepRatio]

@[simp]
lemma stepRatio_one (τ : ℕ → ℝ) : stepRatio τ 1 = 0 := by simp [stepRatio]

/-- Explicit ratio formula $r_k = \tau_k / \tau_{k-1}$ for $k \ge 2$. -/
lemma stepRatio_of_two_le (τ : ℕ → ℝ) {k : ℕ} (hk : 2 ≤ k) :
    stepRatio τ k = τ k / τ (k - 1) := by
  simp [stepRatio, show ¬ k ≤ 1 by omega]

/-- Positivity of $r_k = \tau_k / \tau_{k-1}$ for $k \ge 2$ and positive adjacent steps. -/
lemma stepRatio_pos {τ : ℕ → ℝ} {k : ℕ} (hk : 2 ≤ k) (hτk : 0 < τ k) (hτp : 0 < τ (k - 1)) :
    0 < stepRatio τ k := by
  rw [stepRatio_of_two_le τ hk]; exact div_pos hτk hτp

/-- Nonnegativity of $r_k$ whenever all step sizes up to $k$ are positive. -/
lemma stepRatio_nonneg {τ : ℕ → ℝ} {k : ℕ} (hτ : ∀ j ∈ Finset.Icc 1 k, 0 < τ j) :
    0 ≤ stepRatio τ k := by
  by_cases hk : k ≤ 1
  · simp [stepRatio, hk]
  · exact (stepRatio_pos (by omega)
      (hτ k (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩))
      (hτ (k - 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩))).le

/-- Variable-step $\mathrm{BDF}2$ convolution kernel $b^{(n)}_j$ (initialized by $\mathrm{BDF}1$ at
$n = 1$): $b^{(n)}_0 = \alpha_0(r_n) / \tau_n$, $b^{(n)}_1 = -\alpha_2(r_n) / \tau_n$ for
$n \ge 2$ (and $0$ for $n \le 1$), and $b^{(n)}_j = 0$ for $j \ge 2$. -/
noncomputable def bdf2Kernel (τ : ℕ → ℝ) (n : ℕ) : ℕ → ℝ
  | 0 => vBDF2Coeff0 (stepRatio τ n) / τ n
  | 1 => if n ≤ 1 then 0 else -(vBDF2Coeff2 (stepRatio τ n)) / τ n
  | _ + 2 => 0

/-- Lag-0 convolution kernel in terms of `vBDF2Coeff0`. -/
lemma bdf2Kernel_zero_eq_vBDF2Coeff0 (τ : ℕ → ℝ) (n : ℕ) :
    bdf2Kernel τ n 0 = vBDF2Coeff0 (stepRatio τ n) / τ n := by rfl

/-- Lag-1 convolution kernel in terms of `vBDF2Coeff2`. -/
lemma bdf2Kernel_one_eq_vBDF2Coeff2 (τ : ℕ → ℝ) (n : ℕ) :
    bdf2Kernel τ n 1 = -(vBDF2Coeff2 (stepRatio τ n)) / τ n := by
  change (if n ≤ 1 then 0 else -(vBDF2Coeff2 (stepRatio τ n)) / τ n) = _
  split_ifs with h
  · have hr : stepRatio τ n = 0 := by simp [stepRatio, h]
    simp [hr]
  · rfl

@[simp]
lemma bdf2Kernel_zero (τ : ℕ → ℝ) (n : ℕ) :
    bdf2Kernel τ n 0 = (1 + 2 * stepRatio τ n) / (τ n * (1 + stepRatio τ n)) := by
  rw [bdf2Kernel_zero_eq_vBDF2Coeff0, vBDF2Coeff0_def, div_div, mul_comm (1 + stepRatio τ n)]

@[simp]
lemma bdf2Kernel_one (τ : ℕ → ℝ) (n : ℕ) :
    bdf2Kernel τ n 1 =
      if n ≤ 1 then 0 else -(stepRatio τ n ^ 2) / (τ n * (1 + stepRatio τ n)) := by
  change (if n ≤ 1 then 0 else -(vBDF2Coeff2 (stepRatio τ n)) / τ n) = _
  split_ifs with h
  · rfl
  · rw [vBDF2Coeff2_def, neg_div, div_div, mul_comm (1 + stepRatio τ n), ← neg_div]

@[simp]
lemma bdf2Kernel_add_two (τ : ℕ → ℝ) (n j : ℕ) :
    bdf2Kernel τ n (j + 2) = 0 := by rfl

/-- Vanishing of $b^{(n)}_j$ for all lag indices $j \ge 2$. -/
lemma bdf2Kernel_of_two_le (τ : ℕ → ℝ) (n : ℕ) {j : ℕ} (hj : 2 ≤ j) :
    bdf2Kernel τ n j = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hj; rfl

/-- At the startup step $n = 1$, $b^{(1)}_0 = 1 / \tau_1$. -/
lemma bdf2Kernel_one_zero (τ : ℕ → ℝ) : bdf2Kernel τ 1 0 = 1 / τ 1 := by
  simp [bdf2Kernel_zero]

/-- Explicit lag-$1$ kernel $b^{(n)}_1 = -r_n^2 / (\tau_n (1 + r_n))$ for $n \ge 2$. -/
lemma bdf2Kernel_one_of_two_le (τ : ℕ → ℝ) {n : ℕ} (hn : 2 ≤ n) :
    bdf2Kernel τ n 1 = -(stepRatio τ n ^ 2) / (τ n * (1 + stepRatio τ n)) := by
  simp [bdf2Kernel_one, show ¬ n ≤ 1 by omega]

/-- Variable-step $\mathrm{BDF}2$ backward difference operator factored onto
`NumericalAnalysis.vBDF2Diff`:
$D_2 w^n = \mathcal{D}_{\tau_n, r_n}(w^n, w^{n-1}, w^{n-2})$ on any real vector space $E$. -/
noncomputable def bdf2Diff {E : Type*} [AddCommGroup E] [Module ℝ E]
    (τ : ℕ → ℝ) (w : ℕ → E) (n : ℕ) : E :=
  vBDF2Diff (τ n) (stepRatio τ n) (w n) (w (n - 1)) (w (n - 2))

/-- Bridge equality relating `bdf2Diff` directly to `NumericalAnalysis.vBDF2Diff`. -/
lemma bdf2Diff_eq_vBDF2Diff {E : Type*} [AddCommGroup E] [Module ℝ E]
    (τ : ℕ → ℝ) (w : ℕ → E) (n : ℕ) :
    bdf2Diff τ w n = vBDF2Diff (τ n) (stepRatio τ n) (w n) (w (n - 1)) (w (n - 2)) := by rfl

private lemma bdf2Diff_two_term {E : Type*} [AddCommGroup E] [Module ℝ E]
    (τ : ℕ → ℝ) (w : ℕ → E) {n : ℕ} (_hn : 2 ≤ n) :
    bdf2Diff τ w n =
      bdf2Kernel τ n 0 • (w n - w (n - 1)) + bdf2Kernel τ n 1 • (w (n - 1) - w (n - 2)) := by
  rw [bdf2Diff_eq_vBDF2Diff, bdf2Kernel_zero_eq_vBDF2Coeff0, bdf2Kernel_one_eq_vBDF2Coeff2]
  by_cases h1r : 1 + stepRatio τ n = 0
  · have hr : stepRatio τ n = -1 := by linarith
    simp [vBDF2Diff_def, hr, vBDF2Coeff0_def, vBDF2Coeff1_def, vBDF2Coeff2_def]
  · rw [vBDF2Diff_def, vBDF2_linear_comb_eq_diff h1r, smul_sub, div_eq_inv_mul,
      neg_div, div_eq_inv_mul, neg_smul, mul_smul, mul_smul, ← sub_eq_add_neg]

/-- Definitional unfolding of `bdf2Diff` as a discrete convolution sum. -/
lemma bdf2Diff_def {E : Type*} [AddCommGroup E] [Module ℝ E]
    (τ : ℕ → ℝ) (w : ℕ → E) (n : ℕ) :
    bdf2Diff τ w n = ∑ k ∈ Finset.Icc 1 n, bdf2Kernel τ n (n - k) • (w k - w (k - 1)) := by
  rcases Nat.lt_trichotomy n 1 with hn0 | rfl | hn2
  · have hn : n = 0 := by omega
    subst hn
    simp [bdf2Diff_eq_vBDF2Diff]
  · simp [bdf2Diff_eq_vBDF2Diff, vBDF2Diff_zero_ratio, one_div]
  · rw [bdf2Diff_two_term τ w hn2,
      ← Finset.sum_subset (s₁ := {n - 1, n}) (fun k hk ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hk
        exact Finset.mem_Icc.mpr (by omega))]
    · rw [Finset.sum_pair (by omega : n - 1 ≠ n), add_comm, Nat.sub_self,
        show n - (n - 1) = 1 by omega, show n - 1 - 1 = n - 2 by omega]
    · intro k hk hnot
      have hkIcc := Finset.mem_Icc.mp hk
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
      rw [bdf2Kernel_of_two_le τ n (by omega), zero_smul]

@[simp]
lemma bdf2Diff_zero_step {E : Type*} [AddCommGroup E] [Module ℝ E]
    (τ : ℕ → ℝ) (w : ℕ → E) : bdf2Diff τ w 0 = 0 := by
  simp [bdf2Diff_eq_vBDF2Diff]

/-- At the startup step $n = 1$, $D_2 w^1 = \tau_1^{-1} (w^1 - w^0)$ reduces to $\mathrm{BDF}1$. -/
lemma bdf2Diff_one {E : Type*} [AddCommGroup E] [Module ℝ E] (τ : ℕ → ℝ) (w : ℕ → E) :
    bdf2Diff τ w 1 = (1 / τ 1) • (w 1 - w 0) := by
  simp [bdf2Diff_eq_vBDF2Diff, vBDF2Diff_zero_ratio, one_div]

/-- Two-term formula for $D_2 w^n$ when $n \ge 2$:
$D_2 w^n = b^{(n)}_0 (w^n - w^{n-1}) + b^{(n)}_1 (w^{n-1} - w^{n-2})$. -/
lemma bdf2Diff_of_two_le {E : Type*} [AddCommGroup E] [Module ℝ E]
    (τ : ℕ → ℝ) (w : ℕ → E) {n : ℕ} (hn : 2 ≤ n) :
    bdf2Diff τ w n =
      bdf2Kernel τ n 0 • (w n - w (n - 1)) + bdf2Kernel τ n 1 • (w (n - 1) - w (n - 2)) :=
  bdf2Diff_two_term τ w hn

/-- The $\mathrm{BDF}2$ operator vanishes on any constant sequence. -/
@[simp]
lemma bdf2Diff_const {E : Type*} [AddCommGroup E] [Module ℝ E]
    (τ : ℕ → ℝ) (c : E) (n : ℕ) : bdf2Diff τ (fun _ ↦ c) n = 0 :=
  vBDF2Diff_const (τ n) (stepRatio τ n) c

/-- The $\mathrm{BDF}2$ operator vanishes on the zero sequence. -/
lemma bdf2Diff_zero {E : Type*} [AddCommGroup E] [Module ℝ E]
    (τ : ℕ → ℝ) (n : ℕ) : bdf2Diff τ (fun _ ↦ (0 : E)) n = 0 := bdf2Diff_const τ 0 n

/-- Additivity of `bdf2Diff` in the grid sequence. -/
lemma bdf2Diff_add {E : Type*} [AddCommGroup E] [Module ℝ E]
    (τ : ℕ → ℝ) (u v : ℕ → E) (n : ℕ) :
    bdf2Diff τ (fun k ↦ u k + v k) n = bdf2Diff τ u n + bdf2Diff τ v n :=
  vBDF2Diff_add (τ n) (stepRatio τ n) (u n) (u (n - 1)) (u (n - 2))
    (v n) (v (n - 1)) (v (n - 2))

/-- Negation compatibility of `bdf2Diff` in the grid sequence. -/
lemma bdf2Diff_neg {E : Type*} [AddCommGroup E] [Module ℝ E]
    (τ : ℕ → ℝ) (w : ℕ → E) (n : ℕ) :
    bdf2Diff τ (fun k ↦ -w k) n = -bdf2Diff τ w n :=
  vBDF2Diff_neg (τ n) (stepRatio τ n) (w n) (w (n - 1)) (w (n - 2))

/-- Subtraction compatibility of `bdf2Diff` in the grid sequence. -/
lemma bdf2Diff_sub {E : Type*} [AddCommGroup E] [Module ℝ E]
    (τ : ℕ → ℝ) (u v : ℕ → E) (n : ℕ) :
    bdf2Diff τ (fun k ↦ u k - v k) n = bdf2Diff τ u n - bdf2Diff τ v n :=
  vBDF2Diff_sub (τ n) (stepRatio τ n) (u n) (u (n - 1)) (u (n - 2))
    (v n) (v (n - 1)) (v (n - 2))

/-- Scalar homogeneity of `bdf2Diff` in the grid sequence. -/
lemma bdf2Diff_smul {E : Type*} [AddCommGroup E] [Module ℝ E]
    (τ : ℕ → ℝ) (c : ℝ) (w : ℕ → E) (n : ℕ) :
    bdf2Diff τ (fun k ↦ c • w k) n = c • bdf2Diff τ w n :=
  vBDF2Diff_smul (τ n) (stepRatio τ n) c (w n) (w (n - 1)) (w (n - 2))

/-- Commutation of `bdf2Diff` with any $\mathbb{R}$-linear map $L : E \to_{\mathbb{R}} F$. -/
lemma bdf2Diff_map_linearMap {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] (L : E →ₗ[ℝ] F) (τ : ℕ → ℝ) (w : ℕ → E) (n : ℕ) :
    bdf2Diff τ (fun k ↦ L (w k)) n = L (bdf2Diff τ w n) :=
  vBDF2Diff_map_linearMap L (τ n) (stepRatio τ n) (w n) (w (n - 1)) (w (n - 2))

end BDF2Kernels

/-! ### Discrete Orthogonal Convolution (DOC) Kernels and Orthogonality -/

section DOCKernels

/-- Auxiliary DOC contraction ratio $\rho_k = r_k / (1 + 2 r_k)$. -/
noncomputable def docRatio (τ : ℕ → ℝ) (k : ℕ) : ℝ :=
  stepRatio τ k / (1 + 2 * stepRatio τ k)

/-- Definitional unfolding of `docRatio`. -/
lemma docRatio_def (τ : ℕ → ℝ) (k : ℕ) :
    docRatio τ k = stepRatio τ k / (1 + 2 * stepRatio τ k) := by rfl

@[simp]
lemma docRatio_zero (τ : ℕ → ℝ) : docRatio τ 0 = 0 := by simp [docRatio]

@[simp]
lemma docRatio_one (τ : ℕ → ℝ) : docRatio τ 1 = 0 := by simp [docRatio]

/-- Nonnegativity of $\rho_k$ whenever step sizes up to $k$ are positive. -/
lemma docRatio_nonneg {τ : ℕ → ℝ} {k : ℕ} (hτ : ∀ j ∈ Finset.Icc 1 k, 0 < τ j) :
    0 ≤ docRatio τ k := by
  have := stepRatio_nonneg hτ; rw [docRatio]; positivity

/-- Strict positivity $0 < \rho_k$ for $k \ge 2$ under positive step sizes. -/
lemma docRatio_pos {τ : ℕ → ℝ} {k : ℕ} (hk : 2 ≤ k) (hτk : 0 < τ k) (hτp : 0 < τ (k - 1)) :
    0 < docRatio τ k := by
  have := stepRatio_pos hk hτk hτp; rw [docRatio]; positivity

/-- Strict upper bound $\rho_k < 1/2$ for positive step sizes. -/
lemma docRatio_lt_half {τ : ℕ → ℝ} {k : ℕ} (hτ : ∀ j ∈ Finset.Icc 1 k, 0 < τ j) :
    docRatio τ k < 1 / 2 := by
  have hr := stepRatio_nonneg hτ
  rw [docRatio, div_lt_div_iff₀ (by linarith) (by norm_num)]; linarith

/-- Strict positivity $0 < 1 - \rho_k$ for positive step sizes. -/
lemma one_sub_docRatio_pos {τ : ℕ → ℝ} {k : ℕ} (hτ : ∀ j ∈ Finset.Icc 1 k, 0 < τ j) :
    0 < 1 - docRatio τ k := by linarith [docRatio_lt_half hτ]

private lemma one_sub_docRatio_eq {τ : ℕ → ℝ} {k : ℕ} (hτ : ∀ j ∈ Finset.Icc 1 k, 0 < τ j) :
    1 - docRatio τ k = (1 + stepRatio τ k) / (1 + 2 * stepRatio τ k) := by
  have hr := stepRatio_nonneg hτ
  rw [docRatio]; field_simp [show 1 + 2 * stepRatio τ k ≠ 0 by linarith]; ring

private lemma one_sub_docRatio_mul_bdf2Kernel_zero {τ : ℕ → ℝ} {k : ℕ} (hk : 1 ≤ k)
    (hτ : ∀ j ∈ Finset.Icc 1 k, 0 < τ j) :
    (1 - docRatio τ k) * bdf2Kernel τ k 0 = 1 / τ k := by
  have hr := stepRatio_nonneg hτ
  have hτk := hτ k (Finset.mem_Icc.mpr ⟨hk, le_rfl⟩)
  rw [one_sub_docRatio_eq hτ, bdf2Kernel_zero]
  field_simp [hτk.ne', show 1 + stepRatio τ k ≠ 0 by linarith,
    show 1 + 2 * stepRatio τ k ≠ 0 by linarith]

private lemma one_sub_docRatio_mul_bdf2Kernel_one {τ : ℕ → ℝ} {k : ℕ} (hk : 2 ≤ k)
    (hτ : ∀ j ∈ Finset.Icc 1 k, 0 < τ j) :
    (1 - docRatio τ k) * bdf2Kernel τ k 1 = -(1 / τ (k - 1)) * docRatio τ k := by
  have hτk := hτ k (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)
  have hτp := hτ (k - 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
  have hr := stepRatio_pos hk hτk hτp
  have h1 : 1 + τ k / τ (k - 1) ≠ 0 := by rw [← stepRatio_of_two_le τ hk]; linarith
  have h2 : 1 + 2 * (τ k / τ (k - 1)) ≠ 0 := by rw [← stepRatio_of_two_le τ hk]; linarith
  rw [one_sub_docRatio_eq hτ, bdf2Kernel_one_of_two_le τ hk, docRatio, stepRatio_of_two_le τ hk]
  field_simp [hτk.ne', hτp.ne', h1, h2]

/-- Discrete orthogonal convolution (DOC) kernel $\theta^{(n)}_j$ for variable-step $\mathrm{BDF}2$,
defined for $j < n$ by
$\theta^{(n)}_j = \tau_n (1 - \rho_{n-j}) \prod_{i=n-j+1}^n \rho_i$ and $0$ for $j \ge n$. -/
noncomputable def docKernel (τ : ℕ → ℝ) (n j : ℕ) : ℝ :=
  if j < n then
    τ n * (1 - docRatio τ (n - j)) * ∏ i ∈ Finset.Icc (n - j + 1) n, docRatio τ i
  else 0

/-- Definitional unfolding of `docKernel`. -/
lemma docKernel_def (τ : ℕ → ℝ) (n j : ℕ) :
    docKernel τ n j =
      if j < n then
        τ n * (1 - docRatio τ (n - j)) * ∏ i ∈ Finset.Icc (n - j + 1) n, docRatio τ i
      else 0 := by rfl

/-- Vanishing of `docKernel` for $j \ge n$. -/
lemma docKernel_of_ge (τ : ℕ → ℝ) {n j : ℕ} (h : n ≤ j) : docKernel τ n j = 0 := by
  simp [docKernel, show ¬ j < n by omega]

/-- Explicit formula for $\theta^{(n)}_{n-m}$ when $1 \le m \le n$:
$\theta^{(n)}_{n-m} = \tau_n (1 - \rho_m) \prod_{i=m+1}^n \rho_i$. -/
lemma docKernel_sub (τ : ℕ → ℝ) {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    docKernel τ n (n - m) =
      τ n * (1 - docRatio τ m) * ∏ i ∈ Finset.Icc (m + 1) n, docRatio τ i := by
  simp [docKernel, show n - m < n by omega, show n - (n - m) = m by omega]

/-- Diagonal DOC kernel $\theta^{(n)}_0 = \tau_n (1 - \rho_n)$ for $n \ge 1$. -/
lemma docKernel_zero (τ : ℕ → ℝ) {n : ℕ} (hn : 1 ≤ n) :
    docKernel τ n 0 = τ n * (1 - docRatio τ n) := by simpa using docKernel_sub τ hn le_rfl

/-- Left discrete orthogonality of the DOC and $\mathrm{BDF}2$ kernels: for $1 \le k \le n$ and
positive step sizes $\tau_1, \dots, \tau_n > 0$,
$\sum_{m=k}^n \theta^{(n)}_{n-m} b^{(m)}_{m-k} = \delta_{nk}$. -/
theorem sum_docKernel_mul_bdf2Kernel {τ : ℕ → ℝ} {k n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    (hτ : ∀ j ∈ Finset.Icc 1 n, 0 < τ j) :
    ∑ m ∈ Finset.Icc k n, docKernel τ n (n - m) * bdf2Kernel τ m (m - k) =
      if n = k then 1 else 0 := by
  have hτ_le : ∀ r ≤ n, ∀ j ∈ Finset.Icc 1 r, 0 < τ j :=
    fun r hr j hj ↦ hτ j (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hj).1,
      (Finset.mem_Icc.mp hj).2.trans hr⟩)
  rcases hkn.eq_or_lt with rfl | hlt
  · simp only [Finset.Icc_self, Finset.sum_singleton, Nat.sub_self, ↓reduceIte]
    rw [docKernel_zero τ hk, mul_assoc, one_sub_docRatio_mul_bdf2Kernel_zero hk (hτ_le k le_rfl)]
    have hτk := hτ k (Finset.mem_Icc.mpr ⟨hk, le_rfl⟩)
    field_simp [hτk.ne']
  · simp only [show n ≠ k by omega, ↓reduceIte]
    rw [← Finset.sum_subset (s₁ := {k, k + 1}) (fun m hm ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      exact Finset.mem_Icc.mpr (by omega))]
    · rw [Finset.sum_pair (by omega : k ≠ k + 1), Nat.sub_self, show k + 1 - k = 1 by omega,
        docKernel_sub τ hk hkn, docKernel_sub τ (by omega : 1 ≤ k + 1) (by omega),
        prod_Icc_left (docRatio τ) (by omega : k + 1 ≤ n)]
      have h1 := one_sub_docRatio_mul_bdf2Kernel_zero hk (hτ_le k hkn)
      have h2 := one_sub_docRatio_mul_bdf2Kernel_one (by omega : 2 ≤ k + 1)
        (hτ_le (k + 1) (by omega))
      rw [Nat.add_sub_cancel] at h2
      linear_combination
        (τ n * docRatio τ (k + 1) * ∏ i ∈ Finset.Icc (k + 1 + 1) n, docRatio τ i) * h1 +
        (τ n * ∏ i ∈ Finset.Icc (k + 1 + 1) n, docRatio τ i) * h2
    · intro m hm hnot
      have hmIcc := Finset.mem_Icc.mp hm
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
      rw [bdf2Kernel_of_two_le τ m (by omega), mul_zero]

/-- Right discrete orthogonality of the $\mathrm{BDF}2$ and DOC kernels: for $1 \le k \le n$ and
positive step sizes $\tau_1, \dots, \tau_n > 0$,
$\sum_{m=k}^n b^{(n)}_{n-m} \theta^{(m)}_{m-k} = \delta_{nk}$. -/
theorem sum_bdf2Kernel_mul_docKernel {τ : ℕ → ℝ} {k n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    (hτ : ∀ j ∈ Finset.Icc 1 n, 0 < τ j) :
    ∑ m ∈ Finset.Icc k n, bdf2Kernel τ n (n - m) * docKernel τ m (m - k) =
      if n = k then 1 else 0 := by
  have hτ_le : ∀ r ≤ n, ∀ j ∈ Finset.Icc 1 r, 0 < τ j :=
    fun r hr j hj ↦ hτ j (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hj).1,
      (Finset.mem_Icc.mp hj).2.trans hr⟩)
  rcases hkn.eq_or_lt with rfl | hlt
  · simp only [Finset.Icc_self, Finset.sum_singleton, Nat.sub_self, ↓reduceIte]
    rw [docKernel_zero τ hk]
    have h1 := one_sub_docRatio_mul_bdf2Kernel_zero hk (hτ_le k le_rfl)
    have hτk := hτ k (Finset.mem_Icc.mpr ⟨hk, le_rfl⟩)
    calc bdf2Kernel τ k 0 * (τ k * (1 - docRatio τ k))
        = τ k * ((1 - docRatio τ k) * bdf2Kernel τ k 0) := by ring
      _ = 1 := by rw [h1]; field_simp [hτk.ne']
  · have hn2 : 2 ≤ n := by omega
    simp only [show n ≠ k by omega, ↓reduceIte]
    rw [← Finset.sum_subset (s₁ := {n - 1, n}) (fun m hm ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      exact Finset.mem_Icc.mpr (by omega))]
    · rw [Finset.sum_pair (by omega : n - 1 ≠ n), Nat.sub_self, show n - (n - 1) = 1 by omega,
        docKernel_sub τ hk (by omega : k ≤ n - 1), docKernel_sub τ hk hkn,
        prod_Icc_right (docRatio τ) (by omega : k + 1 ≤ n) (by omega)]
      have hτn := hτ n (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)
      have hτp := hτ (n - 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      have hr := stepRatio_pos hn2 hτn hτp
      have h1 : 1 + τ n / τ (n - 1) ≠ 0 := by rw [← stepRatio_of_two_le τ hn2]; linarith
      have h2 : 1 + 2 * (τ n / τ (n - 1)) ≠ 0 := by rw [← stepRatio_of_two_le τ hn2]; linarith
      have hcancel : bdf2Kernel τ n 1 * τ (n - 1) + bdf2Kernel τ n 0 * τ n * docRatio τ n = 0 := by
        rw [bdf2Kernel_one_of_two_le τ hn2, bdf2Kernel_zero, docRatio, stepRatio_of_two_le τ hn2]
        field_simp [hτn.ne', hτp.ne', h1, h2]; ring
      linear_combination
        ((1 - docRatio τ k) * ∏ i ∈ Finset.Icc (k + 1) (n - 1), docRatio τ i) * hcancel
    · intro m hm hnot
      have hmIcc := Finset.mem_Icc.mp hm
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
      rw [bdf2Kernel_of_two_le τ n (by omega), zero_mul]

/-- Exact discrete inversion identity on any real vector space $E$: for $n \ge 1$ and positive step
sizes $\tau_1, \dots, \tau_n > 0$,
$\sum_{m=1}^n \theta^{(n)}_{n-m} D_2 w^m = w^n - w^{n-1}$. -/
theorem sum_docKernel_smul_bdf2Diff {E : Type*} [AddCommGroup E] [Module ℝ E]
    {τ : ℕ → ℝ} (w : ℕ → E) {n : ℕ} (hn : 1 ≤ n) (hτ : ∀ j ∈ Finset.Icc 1 n, 0 < τ j) :
    ∑ m ∈ Finset.Icc 1 n, docKernel τ n (n - m) • bdf2Diff τ w m = w n - w (n - 1) := by
  have hexp : ∑ m ∈ Finset.Icc 1 n, docKernel τ n (n - m) • bdf2Diff τ w m =
      ∑ m ∈ Finset.Icc 1 n, ∑ k ∈ Finset.Icc 1 m,
        (docKernel τ n (n - m) * bdf2Kernel τ m (m - k)) • (w k - w (k - 1)) :=
    Finset.sum_congr rfl fun m _ ↦ by
      rw [bdf2Diff_def, Finset.smul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [smul_smul]
  rw [hexp, sum_Icc_triangle_swap]
  have hcollapse :
      ∑ k ∈ Finset.Icc 1 n, ∑ m ∈ Finset.Icc k n,
          (docKernel τ n (n - m) * bdf2Kernel τ m (m - k)) • (w k - w (k - 1)) =
      ∑ k ∈ Finset.Icc 1 n, (if n = k then (1 : ℝ) else 0) • (w k - w (k - 1)) :=
    Finset.sum_congr rfl fun k hk ↦ by
      have hkIcc := Finset.mem_Icc.mp hk
      rw [← Finset.sum_smul, sum_docKernel_mul_bdf2Kernel hkIcc.1 hkIcc.2 hτ]
  rw [hcollapse, Finset.sum_eq_single n]
  · simp
  · intro k _ hne; simp [hne.symm]
  · intro hnot; exact absurd (Finset.mem_Icc.mpr ⟨hn, le_rfl⟩) hnot

end DOCKernels

/-! ### DOC Kernel Positivity and Summation Estimates -/

section DOCEstimates

/-- Strict positivity of the DOC kernels: for $1 \le m \le n \le N$ and positive step sizes
$\tau_1, \dots, \tau_N > 0$, $\theta^{(n)}_{n-m} > 0$. -/
theorem docKernel_pos {τ : ℕ → ℝ} {m n N : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) (hnN : n ≤ N)
    (hτ : ∀ k ∈ Finset.Icc 1 N, 0 < τ k) :
    0 < docKernel τ n (n - m) := by
  rw [docKernel_sub τ hm hmn]
  have hτn := hτ n (Finset.mem_Icc.mpr ⟨by omega, hnN⟩)
  have h1 := one_sub_docRatio_pos (k := m) fun j hj ↦ hτ j (Finset.mem_Icc.mpr
    ⟨(Finset.mem_Icc.mp hj).1, by have := (Finset.mem_Icc.mp hj).2; omega⟩)
  have hprod : 0 < ∏ i ∈ Finset.Icc (m + 1) n, docRatio τ i :=
    Finset.prod_pos fun i hi ↦ by
      have hiIcc := Finset.mem_Icc.mp hi
      exact docRatio_pos (by omega)
        (hτ i (Finset.mem_Icc.mpr ⟨by omega, by omega⟩))
        (hτ (i - 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩))
  exact mul_pos (mul_pos hτn h1) hprod

/-- Exact DOC row sum (Liao–Zhang 2021): for every $n \ge 1$ and arbitrary step sequence $\tau$,
$\sum_{m=1}^n \theta^{(n)}_{n-m} = \tau_n$. -/
theorem sum_docKernel_row (τ : ℕ → ℝ) {n : ℕ} (hn : 1 ≤ n) :
    ∑ m ∈ Finset.Icc 1 n, docKernel τ n (n - m) = τ n := by
  let P : ℕ → ℝ := fun m ↦ ∏ i ∈ Finset.Icc (m + 1) n, docRatio τ i
  have hterm : ∀ m ∈ Finset.Icc 1 n, docKernel τ n (n - m) = τ n * (P m - P (m - 1)) := by
    intro m hm
    have hmIcc := Finset.mem_Icc.mp hm
    rw [docKernel_sub τ hmIcc.1 hmIcc.2]
    have hprev : P (m - 1) = docRatio τ m * P m := by
      dsimp only [P]; rw [show m - 1 + 1 = m by omega]; exact prod_Icc_left (docRatio τ) hmIcc.2
    rw [hprev]; ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  have htele : ∀ r, 1 ≤ r → ∑ m ∈ Finset.Icc 1 r, (P m - P (m - 1)) = P r - P 0 := by
    intro r; induction r with
    | zero => intro h; omega
    | succ r ih =>
      intro _
      by_cases hr : r = 0
      · subst hr; simp
      · have hIcc : Finset.Icc 1 (r + 1) = insert (r + 1) (Finset.Icc 1 r) := by
          ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hIcc, Finset.sum_insert (by simp), ih (by omega), Nat.add_sub_cancel]; ring
  rw [htele n hn]
  have hPn : P n = 1 := by
    dsimp only [P]; rw [Finset.Icc_eq_empty (by omega), Finset.prod_empty]
  have hP0 : P 0 = 0 :=
    Finset.prod_eq_zero (Finset.mem_Icc.mpr ⟨le_rfl, hn⟩) (docRatio_one τ)
  rw [hPn, hP0, sub_zero, mul_one]

/-- Exact DOC double summation identity: for every $n \in \mathbb{N}$ and step sequence $\tau$,
$\sum_{m=1}^n \sum_{k=m}^n \theta^{(k)}_{k-m} = \sum_{k=1}^n \tau_k$. -/
theorem sum_sum_docKernel (τ : ℕ → ℝ) (n : ℕ) :
    ∑ m ∈ Finset.Icc 1 n, ∑ k ∈ Finset.Icc m n, docKernel τ k (k - m) =
      ∑ k ∈ Finset.Icc 1 n, τ k := by
  rw [← sum_Icc_triangle_swap n (fun k m ↦ docKernel τ k (k - m))]
  exact Finset.sum_congr rfl fun k hk ↦ sum_docKernel_row τ (Finset.mem_Icc.mp hk).1

/-- Column-sum estimate for DOC kernels (Liao–Zhang 2021): if $0 < \tau_k \le \tau_{\max}$ for all
$1 \le k \le N$, then for every $1 \le m \le n \le N$,
$\sum_{k=m}^n \theta^{(k)}_{k-m} \le 2 \tau_{\max}$. -/
theorem sum_docKernel_col_le {τ : ℕ → ℝ} {τMax : ℝ} {m n N : ℕ}
    (hm : 1 ≤ m) (hmn : m ≤ n) (hnN : n ≤ N)
    (hτ : ∀ k ∈ Finset.Icc 1 N, 0 < τ k) (hmax : ∀ k ∈ Finset.Icc 1 N, τ k ≤ τMax) :
    ∑ k ∈ Finset.Icc m n, docKernel τ k (k - m) ≤ 2 * τMax := by
  have hτMax_pos : 0 < τMax :=
    lt_of_lt_of_le (hτ m (Finset.mem_Icc.mpr ⟨hm, hmn.trans hnN⟩))
      (hmax m (Finset.mem_Icc.mpr ⟨hm, hmn.trans hnN⟩))
  have hprod_le_pow : ∀ (s : Finset ℕ) (f : ℕ → ℝ),
      (∀ i ∈ s, 0 ≤ f i) → (∀ i ∈ s, f i ≤ 1 / 2) → ∏ i ∈ s, f i ≤ (1 / 2 : ℝ) ^ s.card := by
    intro s f
    induction s using Finset.cons_induction with
    | empty => intros; simp
    | cons a s ha ih =>
      intro h0 h1
      rw [Finset.prod_cons, Finset.card_cons, pow_succ']
      exact mul_le_mul (h1 a (Finset.mem_cons_self a s))
        (ih (fun i hi ↦ h0 i (Finset.mem_cons_of_mem hi))
          (fun i hi ↦ h1 i (Finset.mem_cons_of_mem hi)))
        (Finset.prod_nonneg fun i hi ↦ h0 i (Finset.mem_cons_of_mem hi)) (by norm_num)
  have hterm : ∀ k ∈ Finset.Icc m n, docKernel τ k (k - m) ≤ τMax * (1 / 2 : ℝ) ^ (k - m) := by
    intro k hk
    have hkIcc := Finset.mem_Icc.mp hk
    rw [docKernel_sub τ hm hkIcc.1]
    have hτm : ∀ j ∈ Finset.Icc 1 m, 0 < τ j := fun j hj ↦
      hτ j (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hj).1, by
        have := (Finset.mem_Icc.mp hj).2; omega⟩)
    have h1_le : 1 - docRatio τ m ≤ 1 := by linarith [docRatio_nonneg hτm]
    have h1_nn : 0 ≤ 1 - docRatio τ m := (one_sub_docRatio_pos hτm).le
    have hτk_le := hmax k (Finset.mem_Icc.mpr ⟨by omega, hkIcc.2.trans hnN⟩)
    have hτk_nn := (hτ k (Finset.mem_Icc.mpr ⟨by omega, hkIcc.2.trans hnN⟩)).le
    have hprod_nn : 0 ≤ ∏ i ∈ Finset.Icc (m + 1) k, docRatio τ i :=
      Finset.prod_nonneg fun i hi ↦ by
        have hiIcc := Finset.mem_Icc.mp hi
        exact (docRatio_pos (by omega)
          (hτ i (Finset.mem_Icc.mpr ⟨by omega, by omega⟩))
          (hτ (i - 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩))).le
    have hprod_le : ∏ i ∈ Finset.Icc (m + 1) k, docRatio τ i ≤ (1 / 2 : ℝ) ^ (k - m) := by
      have hcard : (Finset.Icc (m + 1) k).card = k - m := by rw [Nat.card_Icc]; omega
      rw [← hcard]
      refine hprod_le_pow _ _ (fun i hi ↦ ?_) (fun i hi ↦ ?_)
      · have hiIcc := Finset.mem_Icc.mp hi
        exact (docRatio_pos (by omega)
          (hτ i (Finset.mem_Icc.mpr ⟨by omega, by omega⟩))
          (hτ (i - 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩))).le
      · have hiIcc := Finset.mem_Icc.mp hi
        exact (docRatio_lt_half fun j hj ↦ hτ j (Finset.mem_Icc.mpr
          ⟨(Finset.mem_Icc.mp hj).1, by have := (Finset.mem_Icc.mp hj).2; omega⟩)).le
    calc τ k * (1 - docRatio τ m) * ∏ i ∈ Finset.Icc (m + 1) k, docRatio τ i
        ≤ τ k * 1 * ∏ i ∈ Finset.Icc (m + 1) k, docRatio τ i := by gcongr
      _ = τ k * ∏ i ∈ Finset.Icc (m + 1) k, docRatio τ i := by rw [mul_one]
      _ ≤ τMax * (1 / 2 : ℝ) ^ (k - m) := by gcongr
  have hgeom : ∑ k ∈ Finset.Icc m n, (1 / 2 : ℝ) ^ (k - m) ≤ 2 := by
    have hshift : ∑ k ∈ Finset.Icc m n, (1 / 2 : ℝ) ^ (k - m) =
        ∑ j ∈ Finset.range (n - m + 1), (1 / 2 : ℝ) ^ j :=
      Finset.sum_bij (fun k _ ↦ k - m)
        (fun k hk ↦ Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hk; omega))
        (fun k₁ hk₁ k₂ hk₂ h ↦ by
          have := Finset.mem_Icc.mp hk₁; have := Finset.mem_Icc.mp hk₂; omega)
        (fun j hj ↦ ⟨j + m, Finset.mem_Icc.mpr
          (by have := Finset.mem_range.mp hj; omega), by omega⟩)
        (fun _ _ ↦ rfl)
    rw [hshift, geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
    have hpow : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (n - m + 1) := by positivity
    have hsim : ((1 / 2 : ℝ) ^ (n - m + 1) - 1) / (1 / 2 - 1) =
        2 - 2 * (1 / 2 : ℝ) ^ (n - m + 1) := by ring
    linarith
  calc ∑ k ∈ Finset.Icc m n, docKernel τ k (k - m)
      ≤ ∑ k ∈ Finset.Icc m n, τMax * (1 / 2 : ℝ) ^ (k - m) := Finset.sum_le_sum hterm
    _ = τMax * ∑ k ∈ Finset.Icc m n, (1 / 2 : ℝ) ^ (k - m) := by rw [← Finset.mul_sum]
    _ ≤ τMax * 2 := mul_le_mul_of_nonneg_left hgeom hτMax_pos.le
    _ = 2 * τMax := mul_comm _ _

end DOCEstimates

/-! ### Positive Semi-Definiteness for Step Ratios up to `4.8645` -/

section PositiveSemidefinite

/-- Elementary cubic Bernstein positivity underlying $\mathrm{BDF}2$/DOC positive semi-definiteness:
for $0 \le r \le 4.8645$, $11(1 + 13 r)(1 + r) - 36 r^3 \ge 0$. -/
theorem bdf2_ratio_cubic_nonneg {r : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ 4.8645) :
    0 ≤ 11 * (1 + 13 * r) * (1 + r) - 36 * r ^ 3 := by
  set r0 : ℝ := 4.8645
  set s : ℝ := r0 - r
  have hs : 0 ≤ s := sub_nonneg.mpr hr
  have hid :
      r0 ^ 3 * (11 * (1 + 13 * r) * (1 + r) - 36 * r ^ 3) =
        11 * s ^ 3 + (33 + 154 * r0) * r * s ^ 2 +
          (33 + 308 * r0 + 143 * r0 ^ 2) * r ^ 2 * s +
          (11 + 154 * r0 + 143 * r0 ^ 2 - 36 * r0 ^ 3) * r ^ 3 := by simp only [s]; ring
  have hc0 : (0 : ℝ) ≤ 33 + 154 * r0 := by norm_num [r0]
  have hc1 : (0 : ℝ) ≤ 33 + 308 * r0 + 143 * r0 ^ 2 := by norm_num [r0]
  have hc2 : (0 : ℝ) ≤ 11 + 154 * r0 + 143 * r0 ^ 2 - 36 * r0 ^ 3 := by norm_num [r0]
  have hrhs : 0 ≤ r0 ^ 3 * (11 * (1 + 13 * r) * (1 + r) - 36 * r ^ 3) := by rw [hid]; positivity
  exact nonneg_of_mul_nonneg_right hrhs (by norm_num [r0])

private lemma bdf2_step_quad_nonneg {r x y : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ 4.8645) :
    0 ≤ (11 / 12 : ℝ) * x ^ 2 - (r * Real.sqrt r / (1 + r)) * x * y +
      ((1 + 13 * r) / (12 * (1 + r))) * y ^ 2 := by
  have h1r : 0 < 1 + r := by linarith
  have hcubic := bdf2_ratio_cubic_nonneg hr0 hr
  have hsq : Real.sqrt r ^ 2 = r := Real.sq_sqrt hr0
  have hdecomp :
      (11 / 3 : ℝ) * ((11 / 12 : ℝ) * x ^ 2 - (r * Real.sqrt r / (1 + r)) * x * y +
          ((1 + 13 * r) / (12 * (1 + r))) * y ^ 2) =
        ((11 / 6 : ℝ) * x - (r * Real.sqrt r / (1 + r)) * y) ^ 2 +
          ((11 * (1 + 13 * r) * (1 + r) - 36 * r ^ 3) / (36 * (1 + r) ^ 2)) * y ^ 2 := by
    field_simp [h1r.ne']
    ring_nf
    rw [hsq]
    ring
  have hnn : 0 ≤ (11 / 3 : ℝ) * ((11 / 12 : ℝ) * x ^ 2 - (r * Real.sqrt r / (1 + r)) * x * y +
      ((1 + 13 * r) / (12 * (1 + r))) * y ^ 2) := by rw [hdecomp]; positivity
  linarith

private lemma bdf2Kernel_inner_row_eq {τ v : ℕ → ℝ} {k n : ℕ}
    (hk : k ∈ Finset.Icc 1 n) (hτ : ∀ j ∈ Finset.Icc 1 n, 0 < τ j) :
    let z : ℕ → ℝ := fun j ↦ v j / Real.sqrt (τ j)
    v k * ∑ m ∈ Finset.Icc 1 k, bdf2Kernel τ k (k - m) * v m =
      ((1 + 2 * stepRatio τ k) / (1 + stepRatio τ k)) * z k ^ 2 -
        (if 2 ≤ k then
          (stepRatio τ k * Real.sqrt (stepRatio τ k) / (1 + stepRatio τ k)) * z k * z (k - 1)
        else 0) := by
  intro z
  have hkIcc := Finset.mem_Icc.mp hk
  have hτk := hτ k hk
  have hsqk : Real.sqrt (τ k) ^ 2 = τ k := Real.sq_sqrt hτk.le
  have hsk_pos : 0 < Real.sqrt (τ k) := Real.sqrt_pos.mpr hτk
  have hvk : v k = z k * Real.sqrt (τ k) := by dsimp only [z]; field_simp [hsk_pos.ne']
  by_cases hk2 : 2 ≤ k
  · have hτp := hτ (k - 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    have hsp_pos : 0 < Real.sqrt (τ (k - 1)) := Real.sqrt_pos.mpr hτp
    have hvp : v (k - 1) = z (k - 1) * Real.sqrt (τ (k - 1)) := by
      dsimp only [z]; field_simp [hsp_pos.ne']
    rw [← Finset.sum_subset (s₁ := {k - 1, k}) (fun m hm ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      exact Finset.mem_Icc.mpr (by omega))]
    · rw [Finset.sum_pair (by omega : k - 1 ≠ k), Nat.sub_self, show k - (k - 1) = 1 by omega,
        bdf2Kernel_zero, bdf2Kernel_one_of_two_le τ hk2, ite_eq_left_iff.mpr fun h ↦ absurd hk2 h]
      have hrk := stepRatio_pos hk2 hτk hτp
      have h1r : 1 + stepRatio τ k ≠ 0 := by linarith
      have hsr : Real.sqrt (stepRatio τ k) = Real.sqrt (τ k) / Real.sqrt (τ (k - 1)) := by
        rw [stepRatio_of_two_le τ hk2, Real.sqrt_div hτk.le]
      have hprod_sqrt : stepRatio τ k ^ 2 * (Real.sqrt (τ k) * Real.sqrt (τ (k - 1))) / τ k =
          stepRatio τ k * Real.sqrt (stepRatio τ k) := by
        rw [hsr, stepRatio_of_two_le τ hk2]
        field_simp [hτk.ne', hτp.ne', hsk_pos.ne', hsp_pos.ne']
        have hsqp : Real.sqrt (τ (k - 1)) ^ 2 = τ (k - 1) := Real.sq_sqrt hτp.le
        nlinarith [hsqk, hsqp]
      rw [hvk, hvp, mul_add]
      have h1 : z k * Real.sqrt (τ k) * ((1 + 2 * stepRatio τ k) /
          (τ k * (1 + stepRatio τ k)) * (z k * Real.sqrt (τ k))) =
          (1 + 2 * stepRatio τ k) / (1 + stepRatio τ k) * z k ^ 2 := by
        field_simp [hτk.ne', h1r]; nlinarith [hsqk]
      have h2 : z k * Real.sqrt (τ k) * (-(stepRatio τ k ^ 2) /
          (τ k * (1 + stepRatio τ k)) * (z (k - 1) * Real.sqrt (τ (k - 1)))) =
          -(stepRatio τ k * Real.sqrt (stepRatio τ k) / (1 + stepRatio τ k) * z k * z (k - 1)) := by
        rw [← hprod_sqrt]; field_simp [hτk.ne', h1r]
      rw [h1, h2]; ring
    · intro m hm hnot
      have hmIcc := Finset.mem_Icc.mp hm
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
      rw [bdf2Kernel_of_two_le τ k (by omega), zero_mul]
  · have hk1 : k = 1 := by omega
    subst hk1
    simp only [Finset.Icc_self, Finset.sum_singleton, Nat.sub_self, bdf2Kernel_one_zero,
      stepRatio_one, mul_zero, add_zero, div_one, show ¬ (2 : ℕ) ≤ 1 by omega, ↓reduceIte, sub_zero]
    rw [hvk]; field_simp [hτk.ne']; nlinarith [hsqk]

/-- Positive semi-definiteness of the variable-step $\mathrm{BDF}2$ kernel matrix under
$r_k \le 4.8645$ (Liao–Ji–Wang–Zhang 2022; Di–Wei–Zhang–Zhao 2022):
$\sum_{k=1}^n v_k \sum_{m=1}^k b^{(k)}_{k-m} v_m \ge 0$ for every
$v : \mathbb{N} \to \mathbb{R}$. -/
theorem bdf2Kernel_posSemidef {τ : ℕ → ℝ} {n : ℕ}
    (hτ : ∀ k ∈ Finset.Icc 1 n, 0 < τ k)
    (hr : ∀ k ∈ Finset.Icc 2 n, stepRatio τ k ≤ 4.8645) (v : ℕ → ℝ) :
    0 ≤ ∑ k ∈ Finset.Icc 1 n, v k * ∑ m ∈ Finset.Icc 1 k, bdf2Kernel τ k (k - m) * v m := by
  by_cases hn0 : n = 0
  · subst hn0; simp
  have hn1 : 1 ≤ n := by omega
  let z : ℕ → ℝ := fun k ↦ v k / Real.sqrt (τ k)
  rw [Finset.sum_congr rfl fun k hk ↦ bdf2Kernel_inner_row_eq hk hτ, Finset.sum_sub_distrib]
  have hdiag : ∀ k ∈ Finset.Icc 1 n,
      ((1 + 2 * stepRatio τ k) / (1 + stepRatio τ k)) * z k ^ 2 =
        (11 / 12 : ℝ) * z k ^ 2 +
          ((1 + 13 * stepRatio τ k) / (12 * (1 + stepRatio τ k))) * z k ^ 2 := by
    intro k hk
    have hrk := stepRatio_nonneg fun j hj ↦ hτ j (Finset.mem_Icc.mpr
      ⟨(Finset.mem_Icc.mp hj).1, (Finset.mem_Icc.mp hj).2.trans (Finset.mem_Icc.mp hk).2⟩)
    field_simp [show 1 + stepRatio τ k ≠ 0 by linarith]; ring
  rw [Finset.sum_congr rfl hdiag, Finset.sum_add_distrib]
  have hIcc1 : Finset.Icc 1 n = insert 1 (Finset.Icc 2 n) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hshift1 : ∑ k ∈ Finset.Icc 1 n, (11 / 12 : ℝ) * z k ^ 2 =
      (11 / 12 : ℝ) * z n ^ 2 + ∑ k ∈ Finset.Icc 2 n, (11 / 12 : ℝ) * z (k - 1) ^ 2 := by
    have hIn : Finset.Icc 1 n = insert n (Finset.Icc 1 (n - 1)) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIn, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
    refine congrArg _ (Finset.sum_bij (fun k _ ↦ k + 1)
      (fun k hk ↦ Finset.mem_Icc.mpr (by have := Finset.mem_Icc.mp hk; omega))
      (fun _ _ _ _ h ↦ by omega)
      (fun k hk ↦ ⟨k - 1, Finset.mem_Icc.mpr (by have := Finset.mem_Icc.mp hk; omega),
        by have := Finset.mem_Icc.mp hk; omega⟩)
      (fun _ _ ↦ by simp))
  have hshift2 :
      ∑ k ∈ Finset.Icc 1 n, ((1 + 13 * stepRatio τ k) / (12 * (1 + stepRatio τ k))) * z k ^ 2 =
        (1 / 12 : ℝ) * z 1 ^ 2 + ∑ k ∈ Finset.Icc 2 n,
          ((1 + 13 * stepRatio τ k) / (12 * (1 + stepRatio τ k))) * z k ^ 2 := by
    rw [hIcc1, Finset.sum_insert (by simp)]; simp [stepRatio_one]
  have hoff :
      ∑ k ∈ Finset.Icc 1 n,
          (if 2 ≤ k then
            (stepRatio τ k * Real.sqrt (stepRatio τ k) / (1 + stepRatio τ k)) * z k * z (k - 1)
          else 0) =
        ∑ k ∈ Finset.Icc 2 n,
          (stepRatio τ k * Real.sqrt (stepRatio τ k) / (1 + stepRatio τ k)) * z (k - 1) * z k := by
    rw [hIcc1, Finset.sum_insert (by simp)]
    simp only [show ¬ (2 : ℕ) ≤ 1 by omega, ↓reduceIte, zero_add]
    exact Finset.sum_congr rfl fun k hk ↦ by
      rw [ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_Icc.mp hk).1 h]; ring
  rw [hshift1, hshift2, hoff]
  have hcombine :
      ((11 / 12 : ℝ) * z n ^ 2 + ∑ k ∈ Finset.Icc 2 n, (11 / 12 : ℝ) * z (k - 1) ^ 2) +
        ((1 / 12 : ℝ) * z 1 ^ 2 + ∑ k ∈ Finset.Icc 2 n,
          ((1 + 13 * stepRatio τ k) / (12 * (1 + stepRatio τ k))) * z k ^ 2) -
        ∑ k ∈ Finset.Icc 2 n,
          (stepRatio τ k * Real.sqrt (stepRatio τ k) / (1 + stepRatio τ k)) * z (k - 1) * z k =
      (1 / 12 : ℝ) * z 1 ^ 2 + (11 / 12 : ℝ) * z n ^ 2 +
        ∑ k ∈ Finset.Icc 2 n,
          ((11 / 12 : ℝ) * z (k - 1) ^ 2 -
            (stepRatio τ k * Real.sqrt (stepRatio τ k) / (1 + stepRatio τ k)) * z (k - 1) * z k +
            ((1 + 13 * stepRatio τ k) / (12 * (1 + stepRatio τ k))) * z k ^ 2) := by
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]; ring
  rw [hcombine]
  have hsum_nn : 0 ≤ ∑ k ∈ Finset.Icc 2 n,
      ((11 / 12 : ℝ) * z (k - 1) ^ 2 -
        (stepRatio τ k * Real.sqrt (stepRatio τ k) / (1 + stepRatio τ k)) * z (k - 1) * z k +
        ((1 + 13 * stepRatio τ k) / (12 * (1 + stepRatio τ k))) * z k ^ 2) :=
    Finset.sum_nonneg fun k hk ↦ bdf2_step_quad_nonneg
      (stepRatio_nonneg fun j hj ↦ hτ j (Finset.mem_Icc.mpr
        ⟨(Finset.mem_Icc.mp hj).1, (Finset.mem_Icc.mp hj).2.trans (Finset.mem_Icc.mp hk).2⟩))
      (hr k hk)
  positivity

/-- Positive semi-definiteness of the DOC kernel matrix under $r_k \le 4.8645$
(Liao–Ji–Wang–Zhang 2022; Di–Wei–Zhang–Zhao 2022):
$\sum_{k=1}^n w_k \sum_{m=1}^k \theta^{(k)}_{k-m} w_m \ge 0$ for every
$w : \mathbb{N} \to \mathbb{R}$. -/
theorem docKernel_posSemidef {τ : ℕ → ℝ} {n : ℕ}
    (hτ : ∀ k ∈ Finset.Icc 1 n, 0 < τ k)
    (hr : ∀ k ∈ Finset.Icc 2 n, stepRatio τ k ≤ 4.8645) (w : ℕ → ℝ) :
    0 ≤ ∑ k ∈ Finset.Icc 1 n, w k * ∑ m ∈ Finset.Icc 1 k, docKernel τ k (k - m) * w m := by
  let v : ℕ → ℝ := fun k ↦ ∑ m ∈ Finset.Icc 1 k, docKernel τ k (k - m) * w m
  have hinv : ∀ k ∈ Finset.Icc 1 n, ∑ j ∈ Finset.Icc 1 k, bdf2Kernel τ k (k - j) * v j = w k := by
    intro k hk
    have hkIcc := Finset.mem_Icc.mp hk
    have hexp : ∑ j ∈ Finset.Icc 1 k, bdf2Kernel τ k (k - j) * v j =
        ∑ j ∈ Finset.Icc 1 k, ∑ m ∈ Finset.Icc 1 j,
          (bdf2Kernel τ k (k - j) * docKernel τ j (j - m)) * w m :=
      Finset.sum_congr rfl fun j _ ↦ by
        dsimp only [v]; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hexp, sum_Icc_triangle_swap]
    have hcollapse :
        ∑ m ∈ Finset.Icc 1 k, ∑ j ∈ Finset.Icc m k,
            (bdf2Kernel τ k (k - j) * docKernel τ j (j - m)) * w m =
        ∑ m ∈ Finset.Icc 1 k, (if k = m then (1 : ℝ) else 0) * w m :=
      Finset.sum_congr rfl fun m hm ↦ by
        have hmIcc := Finset.mem_Icc.mp hm
        rw [← Finset.sum_mul, sum_bdf2Kernel_mul_docKernel hmIcc.1 hmIcc.2
          fun j hj ↦ hτ j (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hj).1,
            (Finset.mem_Icc.mp hj).2.trans hkIcc.2⟩)]
    rw [hcollapse, Finset.sum_eq_single k]
    · simp
    · intro m _ hne; simp [hne.symm]
    · intro hnot; exact absurd (Finset.mem_Icc.mpr ⟨hkIcc.1, le_rfl⟩) hnot
  have heq :
      ∑ k ∈ Finset.Icc 1 n, w k * ∑ m ∈ Finset.Icc 1 k, docKernel τ k (k - m) * w m =
        ∑ k ∈ Finset.Icc 1 n, v k * ∑ j ∈ Finset.Icc 1 k, bdf2Kernel τ k (k - j) * v j :=
    Finset.sum_congr rfl fun k hk ↦ by rw [hinv k hk, mul_comm]
  rw [heq]
  exact bdf2Kernel_posSemidef hτ hr v

/-- Weighted finite-sum / inner-product positive semi-definiteness of DOC kernels: for any index
type $\iota$, finite set $s$, nonnegative weights $a : \iota \to \mathbb{R}_{\ge 0}$, and
$W : \mathbb{N} \to \iota \to \mathbb{R}$,
$\sum_{k=1}^n \sum_{m=1}^k \theta^{(k)}_{k-m} \sum_{p \in s} a_p W_m(p) W_k(p) \ge 0$. -/
theorem docKernel_sum_posSemidef {ι : Type*} {τ : ℕ → ℝ} {n : ℕ}
    (hτ : ∀ k ∈ Finset.Icc 1 n, 0 < τ k)
    (hr : ∀ k ∈ Finset.Icc 2 n, stepRatio τ k ≤ 4.8645)
    (s : Finset ι) (a : ι → ℝ) (ha : ∀ p ∈ s, 0 ≤ a p) (W : ℕ → ι → ℝ) :
    0 ≤ ∑ k ∈ Finset.Icc 1 n, ∑ m ∈ Finset.Icc 1 k,
      docKernel τ k (k - m) * ∑ p ∈ s, a p * W m p * W k p := by
  have hrewrite :
      ∑ k ∈ Finset.Icc 1 n, ∑ m ∈ Finset.Icc 1 k,
          docKernel τ k (k - m) * ∑ p ∈ s, a p * W m p * W k p =
      ∑ p ∈ s, a p * (∑ k ∈ Finset.Icc 1 n, W k p *
          ∑ m ∈ Finset.Icc 1 k, docKernel τ k (k - m) * W m p) := by
    calc ∑ k ∈ Finset.Icc 1 n, ∑ m ∈ Finset.Icc 1 k,
            docKernel τ k (k - m) * ∑ p ∈ s, a p * W m p * W k p
        = ∑ k ∈ Finset.Icc 1 n, ∑ m ∈ Finset.Icc 1 k, ∑ p ∈ s,
            docKernel τ k (k - m) * (a p * W m p * W k p) :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.mul_sum _ _ _
      _ = ∑ k ∈ Finset.Icc 1 n, ∑ p ∈ s, ∑ m ∈ Finset.Icc 1 k,
            docKernel τ k (k - m) * (a p * W m p * W k p) :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ p ∈ s, ∑ k ∈ Finset.Icc 1 n, ∑ m ∈ Finset.Icc 1 k,
            docKernel τ k (k - m) * (a p * W m p * W k p) := Finset.sum_comm
      _ = ∑ p ∈ s, a p * (∑ k ∈ Finset.Icc 1 n, W k p *
            ∑ m ∈ Finset.Icc 1 k, docKernel τ k (k - m) * W m p) :=
          Finset.sum_congr rfl fun p _ ↦ by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun _ _ ↦ ?_
            rw [Finset.mul_sum, Finset.mul_sum]
            exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hrewrite]
  exact Finset.sum_nonneg fun p hp ↦
    mul_nonneg (ha p hp) (docKernel_posSemidef hτ hr (fun k ↦ W k p))

end PositiveSemidefinite

/-! ### Variable-Step Discrete Grönwall Lemma -/

section VariableStepGronwall

/-- Variable-step discrete Grönwall inequality (Liao–Zhang 2021): if $\lambda \ge 0$,
$\tau_k \ge 0$ for $1 \le k \le N$, $\xi_k \ge 0$ for $0 \le k \le N$, and
$w_n \le \lambda \sum_{k=1}^{n-1} \tau_k w_k + \sum_{k=0}^n \xi_k$ for all $1 \le n \le N$, then
$w_n \le \exp\bigl(\lambda \sum_{k=1}^{n-1} \tau_k\bigr) \sum_{k=0}^n \xi_k$ for all
$1 \le n \le N$. -/
theorem variableStep_discrete_gronwall {τ ξ w : ℕ → ℝ} {lam : ℝ} {N : ℕ}
    (hlam : 0 ≤ lam) (hτ : ∀ k ∈ Finset.Icc 1 N, 0 ≤ τ k)
    (hξ : ∀ k ∈ Finset.Icc 0 N, 0 ≤ ξ k)
    (hw : ∀ n ∈ Finset.Icc 1 N,
      w n ≤ lam * ∑ k ∈ Finset.Icc 1 (n - 1), τ k * w k + ∑ k ∈ Finset.Icc 0 n, ξ k) :
    ∀ n ∈ Finset.Icc 1 N,
      w n ≤ Real.exp (lam * ∑ k ∈ Finset.Icc 1 (n - 1), τ k) * ∑ k ∈ Finset.Icc 0 n, ξ k := by
  intro n hn
  have hnIcc := Finset.mem_Icc.mp hn
  have hshift : ∀ (f : ℕ → ℝ) (m : ℕ),
      ∑ k ∈ Finset.Icc 1 m, f k = ∑ i ∈ Finset.range m, f (i + 1) := fun f m ↦
    Finset.sum_bij (fun k _ ↦ k - 1)
      (fun k hk ↦ Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hk; omega))
      (fun k₁ hk₁ k₂ hk₂ h ↦ by
        have := Finset.mem_Icc.mp hk₁; have := Finset.mem_Icc.mp hk₂; omega)
      (fun i hi ↦ ⟨i + 1, Finset.mem_Icc.mpr
        (by have := Finset.mem_range.mp hi; omega), by omega⟩)
      (fun k hk ↦ by rw [Nat.sub_add_cancel (Finset.mem_Icc.mp hk).1])
  let A : ℝ := ∑ k ∈ Finset.Icc 0 n, ξ k
  have hA : 0 ≤ A := Finset.sum_nonneg fun k hk ↦
    hξ k (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hk).1,
      (Finset.mem_Icc.mp hk).2.trans hnIcc.2⟩)
  have hβ : ∀ i < n - 1, 0 ≤ lam * τ (i + 1) := fun i hi ↦
    mul_nonneg hlam (hτ (i + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩))
  have hu : ∀ m ≤ n - 1, w (m + 1) ≤ A + ∑ i ∈ Finset.range m, (lam * τ (i + 1)) * w (i + 1) := by
    intro m hm
    have hstep := hw (m + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    rw [Nat.add_sub_cancel] at hstep
    have hξ_le : ∑ k ∈ Finset.Icc 0 (m + 1), ξ k ≤ A :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right (by omega))
        fun k hk _ ↦ hξ k (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hk).1,
          (Finset.mem_Icc.mp hk).2.trans hnIcc.2⟩)
    have hsum_eq : lam * ∑ k ∈ Finset.Icc 1 m, τ k * w k =
        ∑ i ∈ Finset.range m, (lam * τ (i + 1)) * w (i + 1) := by
      rw [hshift (fun k ↦ τ k * w k) m, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    linarith
  have hgron := discrete_gronwall_exp_sum (u := fun i ↦ w (i + 1))
    (β := fun i ↦ lam * τ (i + 1)) hA hβ hu
  rw [Nat.sub_add_cancel hnIcc.1, ← Finset.mul_sum, ← hshift τ (n - 1)] at hgron
  linarith

end VariableStepGronwall

/-! ### Temporal Truncation Error Bounds (Factored via `VariableStepBDF.Basic`) -/

section TruncationErrors

private lemma abs_iteratedDerivWithin_le_of_contDiffOn {a b M : ℝ} {k : ℕ} {u : ℝ → ℝ}
    (hab : a < b) (hu : ContDiffOn ℝ k u (Set.Icc a b))
    (hM : ∀ s ∈ Set.Icc a b, |iteratedDeriv k u s| ≤ M) :
    ∀ s ∈ Set.Icc a b, |iteratedDerivWithin k u (Set.Icc a b) s| ≤ M := by
  have hg_cont : ContinuousOn (fun s ↦ |iteratedDerivWithin k u (Set.Icc a b) s|) (Set.Icc a b) :=
    (hu.continuousOn_iteratedDerivWithin le_rfl (uniqueDiffOn_Icc hab)).abs
  have hle_oo : ∀ y ∈ Set.Ioo a b, |iteratedDerivWithin k u (Set.Icc a b) y| ≤ M := by
    intro y hy
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hab)
      (hu.contDiffAt (Icc_mem_nhds hy.1 hy.2)) ⟨hy.1.le, hy.2.le⟩]
    exact hM y ⟨hy.1.le, hy.2.le⟩
  intro s hs
  have hs_cl : s ∈ closure (Set.Ioo a b) := by rwa [closure_Ioo hab.ne]
  have : (nhdsWithin s (Set.Ioo a b)).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hs_cl
  exact le_of_tendsto ((hg_cont s hs).mono_left (nhdsWithin_mono s Set.Ioo_subset_Icc_self))
    (Filter.eventually_of_mem self_mem_nhdsWithin hle_oo)

/-- Peano-kernel truncation error for the $\mathrm{BDF}1$ startup step ($n = 1$) in terms of the
one-sided interval derivative: for $t_1 - t_0 = \tau_1 > 0$ and $u \in C^2([t_0, t_1])$ with
$|u''| \le M_2$ on $[t_0, t_1]$,
$|u'_{[t_0, t_1]}(t_1) - D_2 u^1| \le \frac{1}{2} \tau_1 M_2$. -/
theorem bdf1_truncation_error_derivWithin_le {τ t : ℕ → ℝ} {u : ℝ → ℝ} {M2 : ℝ}
    (hτ1 : 0 < τ 1) (ht1 : t 1 - t 0 = τ 1)
    (hu : ContDiffOn ℝ 2 u (Set.Icc (t 0) (t 1)))
    (hM2 : ∀ s ∈ Set.Icc (t 0) (t 1), |iteratedDeriv 2 u s| ≤ M2) :
    |derivWithin u (Set.Icc (t 0) (t 1)) (t 1) - bdf2Diff τ (fun k ↦ u (t k)) 1| ≤
      (1 / 2 : ℝ) * τ 1 * M2 := by
  have hlt : t 0 < t 1 := by linarith
  have hU : UniqueDiffOn ℝ (Set.Icc (t 0) (t 1)) := uniqueDiffOn_Icc hlt
  let u' : ℝ → ℝ := derivWithin u (Set.Icc (t 0) (t 1))
  let u'' : ℝ → ℝ := iteratedDerivWithin 2 u (Set.Icc (t 0) (t 1))
  have hu' : ∀ s ∈ Set.Icc (t 0) (t 1),
      HasDerivWithinAt u (u' s) (Set.Icc (t 0) (t 1)) s := fun s hs ↦
    (hu.differentiableOn (by norm_num) s hs).hasDerivWithinAt
  have hu'' : ∀ s ∈ Set.Icc (t 0) (t 1),
      HasDerivWithinAt u' (u'' s) (Set.Icc (t 0) (t 1)) s := fun s hs ↦ by
    have hd := ((hu.differentiableOn_iteratedDerivWithin (m := 1) (by norm_num) hU) s
      hs).hasDerivWithinAt
    simpa only [u', u'', iteratedDerivWithin_succ, iteratedDerivWithin_zero] using hd
  have hM2' : ∀ s ∈ Set.Icc (t 0) (t 1), ‖u'' s‖ ≤ M2 := fun s hs ↦ by
    rw [Real.norm_eq_abs]
    exact abs_iteratedDerivWithin_le_of_contDiffOn hlt hu hM2 s hs
  have hbase := norm_vBDF2Diff_zero_sub_derivWithin_le hτ1 (by linarith : t 1 = t 0 + τ 1)
    hu' hu'' hM2'
  rw [bdf2Diff_eq_vBDF2Diff, stepRatio_one, abs_sub_comm, ← Real.norm_eq_abs]
  exact hbase

/-- Peano-kernel truncation error for the $\mathrm{BDF}1$ startup step ($n = 1$): if
$t_1 - t_0 = \tau_1 > 0$, $u \in C^2([t_0, t_1])$ is differentiable at $t_1$, and
$|u''| \le M_2$ on $[t_0, t_1]$, then $|u'(t_1) - D_2 u^1| \le \frac{1}{2} \tau_1 M_2$. -/
theorem bdf1_truncation_error_le {τ t : ℕ → ℝ} {u : ℝ → ℝ} {M2 : ℝ}
    (hτ1 : 0 < τ 1) (ht1 : t 1 - t 0 = τ 1)
    (hu : ContDiffOn ℝ 2 u (Set.Icc (t 0) (t 1))) (hd : DifferentiableAt ℝ u (t 1))
    (hM2 : ∀ s ∈ Set.Icc (t 0) (t 1), |iteratedDeriv 2 u s| ≤ M2) :
    |deriv u (t 1) - bdf2Diff τ (fun k ↦ u (t k)) 1| ≤ (1 / 2 : ℝ) * τ 1 * M2 := by
  have hlt : t 0 < t 1 := by linarith
  rw [← hd.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hlt (t 1) ⟨hlt.le, le_rfl⟩)]
  exact bdf1_truncation_error_derivWithin_le hτ1 ht1 hu hM2

/-- Peano-kernel truncation error for variable-step $\mathrm{BDF}2$ ($n \ge 2$) in terms of the
one-sided interval derivative: for $t_n - t_{n-1} = \tau_n > 0$ and
$t_{n-1} - t_{n-2} = \tau_{n-1} > 0$, if $u \in C^3([t_{n-2}, t_n])$ with $|u'''| \le M_3$ on
$[t_{n-2}, t_n]$, then
$|u'_{[t_{n-2}, t_n]}(t_n) - D_2 u^n| \le \frac{1}{6} \tau_n (\tau_n + \tau_{n-1}) M_3$. -/
theorem bdf2_truncation_error_derivWithin_le {τ t : ℕ → ℝ} {u : ℝ → ℝ} {M3 : ℝ} {n : ℕ}
    (hn : 2 ≤ n) (hτn : 0 < τ n) (hτp : 0 < τ (n - 1))
    (htn : t n - t (n - 1) = τ n) (htp : t (n - 1) - t (n - 2) = τ (n - 1))
    (hu : ContDiffOn ℝ 3 u (Set.Icc (t (n - 2)) (t n)))
    (hM3 : ∀ s ∈ Set.Icc (t (n - 2)) (t n), |iteratedDeriv 3 u s| ≤ M3) :
    |derivWithin u (Set.Icc (t (n - 2)) (t n)) (t n) - bdf2Diff τ (fun k ↦ u (t k)) n| ≤
      (1 / 6 : ℝ) * τ n * (τ n + τ (n - 1)) * M3 := by
  have hab : t (n - 2) < t n := by linarith
  have hU : UniqueDiffOn ℝ (Set.Icc (t (n - 2)) (t n)) := uniqueDiffOn_Icc hab
  let u' : ℝ → ℝ := derivWithin u (Set.Icc (t (n - 2)) (t n))
  let u'' : ℝ → ℝ := iteratedDerivWithin 2 u (Set.Icc (t (n - 2)) (t n))
  let u''' : ℝ → ℝ := iteratedDerivWithin 3 u (Set.Icc (t (n - 2)) (t n))
  have hu' : ∀ s ∈ Set.Icc (t (n - 2)) (t n),
      HasDerivWithinAt u (u' s) (Set.Icc (t (n - 2)) (t n)) s := fun s hs ↦
    (hu.differentiableOn (by norm_num) s hs).hasDerivWithinAt
  have hu'' : ∀ s ∈ Set.Icc (t (n - 2)) (t n),
      HasDerivWithinAt u' (u'' s) (Set.Icc (t (n - 2)) (t n)) s := fun s hs ↦ by
    have hd := ((hu.differentiableOn_iteratedDerivWithin (m := 1) (by norm_num) hU) s
      hs).hasDerivWithinAt
    simpa only [u', u'', iteratedDerivWithin_succ, iteratedDerivWithin_zero] using hd
  have hu''' : ∀ s ∈ Set.Icc (t (n - 2)) (t n),
      HasDerivWithinAt u'' (u''' s) (Set.Icc (t (n - 2)) (t n)) s := fun s hs ↦ by
    have hd := ((hu.differentiableOn_iteratedDerivWithin (m := 2) (by norm_num) hU) s
      hs).hasDerivWithinAt
    simpa only [u'', u''', iteratedDerivWithin_succ] using hd
  have hM3' : ∀ s ∈ Set.Icc (t (n - 2)) (t n), ‖u''' s‖ ≤ M3 := fun s hs ↦ by
    rw [Real.norm_eq_abs]
    exact abs_iteratedDerivWithin_le_of_contDiffOn hab hu hM3 s hs
  have hbase := norm_vBDF2Diff_sub_derivWithin_le hτp hτn
    (by linarith : t (n - 1) = t (n - 2) + τ (n - 1))
    (by linarith : t n = t (n - 1) + τ n)
    (stepRatio_of_two_le τ hn) hu' hu'' hu''' hM3'
  have hr_eq : stepRatio τ n = τ n / τ (n - 1) := stepRatio_of_two_le τ hn
  have hconst : ((1 + (stepRatio τ n)⁻¹) / 6) * M3 * τ n ^ 2 =
      (1 / 6 : ℝ) * τ n * (τ n + τ (n - 1)) * M3 := by
    rw [hr_eq]
    field_simp [hτn.ne', hτp.ne']
  rw [bdf2Diff_eq_vBDF2Diff, abs_sub_comm, ← Real.norm_eq_abs]
  exact hbase.trans_eq hconst

/-- Peano-kernel truncation error for variable-step $\mathrm{BDF}2$ ($n \ge 2$): if
$t_n - t_{n-1} = \tau_n > 0$, $t_{n-1} - t_{n-2} = \tau_{n-1} > 0$, $u \in C^3([t_{n-2}, t_n])$ is
differentiable at $t_n$, and $|u'''| \le M_3$ on $[t_{n-2}, t_n]$, then
$|u'(t_n) - D_2 u^n| \le \frac{1}{6} \tau_n (\tau_n + \tau_{n-1}) M_3$. -/
theorem bdf2_truncation_error_le {τ t : ℕ → ℝ} {u : ℝ → ℝ} {M3 : ℝ} {n : ℕ}
    (hn : 2 ≤ n) (hτn : 0 < τ n) (hτp : 0 < τ (n - 1))
    (htn : t n - t (n - 1) = τ n) (htp : t (n - 1) - t (n - 2) = τ (n - 1))
    (hu : ContDiffOn ℝ 3 u (Set.Icc (t (n - 2)) (t n))) (hd : DifferentiableAt ℝ u (t n))
    (hM3 : ∀ s ∈ Set.Icc (t (n - 2)) (t n), |iteratedDeriv 3 u s| ≤ M3) :
    |deriv u (t n) - bdf2Diff τ (fun k ↦ u (t k)) n| ≤
      (1 / 6 : ℝ) * τ n * (τ n + τ (n - 1)) * M3 := by
  have hab : t (n - 2) < t n := by linarith
  rw [← hd.hasDerivAt.hasDerivWithinAt.derivWithin
    (uniqueDiffOn_Icc hab (t n) ⟨hab.le, le_rfl⟩)]
  exact bdf2_truncation_error_derivWithin_le hn hτn hτp htn htp hu hM3

/-- Maximum-step corollary of `bdf2_truncation_error_le`: if in addition $\tau_n \le \tau_{\max}$
and $\tau_{n-1} \le \tau_{\max}$, then
$|u'(t_n) - D_2 u^n| \le \frac{1}{3} \tau_n \tau_{\max} M_3$. -/
theorem bdf2_truncation_error_le_max {τ t : ℕ → ℝ} {u : ℝ → ℝ} {M3 τMax : ℝ} {n : ℕ}
    (hn : 2 ≤ n) (hτn : 0 < τ n) (hτp : 0 < τ (n - 1))
    (hτn_max : τ n ≤ τMax) (hτp_max : τ (n - 1) ≤ τMax)
    (htn : t n - t (n - 1) = τ n) (htp : t (n - 1) - t (n - 2) = τ (n - 1))
    (hu : ContDiffOn ℝ 3 u (Set.Icc (t (n - 2)) (t n))) (hd : DifferentiableAt ℝ u (t n))
    (hM3 : ∀ s ∈ Set.Icc (t (n - 2)) (t n), |iteratedDeriv 3 u s| ≤ M3) :
    |deriv u (t n) - bdf2Diff τ (fun k ↦ u (t k)) n| ≤ (1 / 3 : ℝ) * τ n * τMax * M3 := by
  have hbase := bdf2_truncation_error_le hn hτn hτp htn htp hu hd hM3
  have hM3_nn : 0 ≤ M3 := le_trans (abs_nonneg _) (hM3 (t n) ⟨by linarith, le_rfl⟩)
  nlinarith [mul_nonneg hτn.le hM3_nn]

end TruncationErrors

/-! ### Non-Vacuity and Hypothesis-Sharpness Witnesses -/

section Witnesses

-- Non-vacuity witness on a genuinely nonuniform 3-step geometric mesh (τ₁ = 1, τ₂ = 4, τ₃ = 16).
example :
    let τ : ℕ → ℝ := fun k ↦ if k = 0 then 0 else (4 : ℝ) ^ (k - 1)
    (∀ m ∈ Finset.Icc 1 3, 0 < docKernel τ 3 (3 - m)) ∧
      (∑ m ∈ Finset.Icc 1 3, docKernel τ 3 (3 - m) = 16) ∧
      (∀ w : ℕ → ℝ,
        0 ≤ ∑ k ∈ Finset.Icc 1 3, w k * ∑ m ∈ Finset.Icc 1 k, docKernel τ k (k - m) * w m) := by
  intro τ
  have hτ : ∀ k ∈ Finset.Icc 1 3, 0 < τ k := fun k hk ↦ by
    have hk0 : k ≠ 0 := by have := (Finset.mem_Icc.mp hk).1; omega
    simp only [τ, hk0, ↓reduceIte]; positivity
  have hr : ∀ k ∈ Finset.Icc 2 3, stepRatio τ k ≤ 4.8645 := fun k hk ↦ by
    have hkIcc := Finset.mem_Icc.mp hk
    rw [stepRatio_of_two_le τ hkIcc.1]
    rcases (by omega : k = 2 ∨ k = 3) with rfl | rfl <;> norm_num [τ]
  refine ⟨fun m hm ↦ docKernel_pos (Finset.mem_Icc.mp hm).1 (Finset.mem_Icc.mp hm).2 le_rfl hτ,
    ?_, fun w ↦ docKernel_posSemidef hτ hr w⟩
  rw [sum_docKernel_row τ (by omega)]
  norm_num [τ]

/-- Sharpness witness for `bdf2Kernel_posSemidef`: without an upper bound on adjacent step ratios,
positive semi-definiteness fails already at $n = 2$ with $\tau_1 = 1$, $\tau_2 = 10$
($r_2 = 10$). -/
theorem bdf2Kernel_posSemidef_sharp :
    ∃ (τ v : ℕ → ℝ), (∀ k ∈ Finset.Icc 1 2, 0 < τ k) ∧
      ∑ k ∈ Finset.Icc 1 2, v k * ∑ m ∈ Finset.Icc 1 k, bdf2Kernel τ k (k - m) * v m < 0 := by
  refine ⟨fun k ↦ if k = 1 then 1 else if k = 2 then 10 else 0,
    fun k ↦ if k = 1 then 5 else if k = 2 then 11 else 0, ?_, ?_⟩
  · intro k hk
    rcases (by have := Finset.mem_Icc.mp hk; omega : k = 1 ∨ k = 2) with rfl | rfl <;> norm_num
  · have hIcc2 : Finset.Icc 1 2 = {1, 2} := by decide
    have hIcc1 : Finset.Icc 1 1 = {1} := by decide
    simp only [hIcc2, hIcc1, Finset.sum_pair (by omega : (1 : ℕ) ≠ 2), Finset.sum_singleton,
      Nat.sub_self, show (2 : ℕ) - 1 = 1 by rfl, bdf2Kernel_zero,
      bdf2Kernel_one_of_two_le _ (le_rfl : 2 ≤ 2), stepRatio_of_two_le _ (le_rfl : 2 ≤ 2)]
    norm_num

/-- Sharpness witness for `docKernel_posSemidef`: without an upper bound on adjacent step ratios,
DOC positive semi-definiteness fails already at $n = 2$ with $\tau_1 = 1$, $\tau_2 = 10$
($r_2 = 10$). -/
theorem docKernel_posSemidef_sharp :
    ∃ (τ w : ℕ → ℝ), (∀ k ∈ Finset.Icc 1 2, 0 < τ k) ∧
      ∑ k ∈ Finset.Icc 1 2, w k * ∑ m ∈ Finset.Icc 1 k, docKernel τ k (k - m) * w m < 0 := by
  refine ⟨fun k ↦ if k = 1 then 1 else if k = 2 then 10 else 0,
    fun k ↦ if k = 1 then -5 else if k = 2 then 2 else 0, ?_, ?_⟩
  · intro k hk
    rcases (by have := Finset.mem_Icc.mp hk; omega : k = 1 ∨ k = 2) with rfl | rfl <;> norm_num
  · have hIcc2 : Finset.Icc 1 2 = {1, 2} := by decide
    have hIcc1 : Finset.Icc 1 1 = {1} := by decide
    simp only [hIcc2, hIcc1, Finset.sum_pair (by omega : (1 : ℕ) ≠ 2), Finset.sum_singleton,
      Nat.sub_self, show (2 : ℕ) - 1 = 1 by rfl, docKernel_zero _ (le_rfl : 1 ≤ 1),
      docKernel_zero _ (by omega : 1 ≤ 2), docKernel_sub _ (le_rfl : 1 ≤ 1) (by omega : 1 ≤ 2),
      Finset.Icc_self, Finset.prod_singleton, docRatio_def,
      stepRatio_of_two_le _ (le_rfl : 2 ≤ 2)]
    norm_num

end Witnesses

end NumericalAnalysis.VariableBDF2

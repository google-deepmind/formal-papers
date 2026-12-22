module

public import PaperLib.Statistics.HighDimensional.SparseRegression
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Basic.Real.Sign

/-!
# Primal-Dual Witness Construction and Lasso Signed Support Recovery

This module develops the first-order Karush–Kuhn–Tucker (KKT) characterization of Lasso
minimizers, strict-dual-feasibility uniqueness, and the primal-dual witness theorem of Zhao and
Yu for exact signed support recovery in high-dimensional linear models $y = X\theta^* + w$:

1. **Strong irrepresentable condition**: `Matrix.HasIrrepresentableCondition`, requiring
   invertibility of the active empirical Gram submatrix $\widehat{\Sigma}_{S,S}$ and uniform
   $\ell_\infty$ control $\bigl|\sum_{s \in S} \widehat{\Sigma}_{j,s}
   (\widehat{\Sigma}_{S,S}^{-1} z)_s\bigr| \le 1 - \rho$ across inactive coordinates $j \notin S$.
2. **First-order KKT optimality and uniqueness**: `Matrix.isLassoMinimizer_iff_kkt` characterizes
   global minimizers of `Matrix.lassoObjective` via active sign matching and inactive dual
   subgradient bounds, `Matrix.designNormSq_sub_le_lassoObjective_sub_of_kkt` provides the
   quadratic strong-convexity gap along the design seminorm, and
   `Matrix.isLassoMinimizer_eq_of_strictDual_of_isUnit_submatrix` proves uniqueness whenever
   inactive dual correlations are strictly below $\lambda$ and $\widehat{\Sigma}_{S,S}$ is
   invertible.
3. **Primal-dual witness sign consistency**:
   `Matrix.lasso_signedSupport_recovery_irrepresentable`, its uniform-noise corollary
   `Matrix.lasso_signedSupport_recovery_irrepresentable_of_uniform_noise`, and its operator-norm
   corollary `Matrix.lasso_signedSupport_recovery_irrepresentable_of_opNorm` establish that under
   the strong irrepresentable condition, noise correlation control, and active beta-min
   separation, every Lasso minimizer $\hat{\theta}$ recovers the exact sign pattern
   $\mathrm{sign}(\hat{\theta}_j) = \mathrm{sign}(\theta^*_j)$ for all $j \in J$.

## Main declarations

- `Matrix.HasIrrepresentableCondition`, `Matrix.hasIrrepresentableCondition_def`,
  `Matrix.hasIrrepresentableCondition_iff`, `Matrix.HasIrrepresentableCondition.isUnit_submatrix`,
  `Matrix.HasIrrepresentableCondition.abs_inactive_le`, `Matrix.HasIrrepresentableCondition.mono`.
- `Matrix.lassoObjective_add_sub_self`, `Matrix.designNormSq_sub_le_lassoObjective_sub_of_kkt`,
  `Matrix.isLassoMinimizer_iff_kkt`,
  `Matrix.isLassoMinimizer_eq_of_strictDual_of_isUnit_submatrix`.
- `Matrix.lasso_signedSupport_recovery_irrepresentable`,
  `Matrix.lasso_signedSupport_recovery_irrepresentable_of_uniform_noise`,
  `Matrix.lasso_signedSupport_recovery_irrepresentable_of_opNorm`.

## References

* Ronald Katende, *Counterfactual Operator Relevance for PDE Discovery: Screening, Pruning, and
  Identifiability*, arXiv:2506.20181 (2025) (source licensed under CC BY 4.0).
-/

public section

namespace Matrix

open PaperLib.Matrix

section IrrepresentableDefinition

variable {M J : Type*} [Fintype M] [DecidableEq J]

/-- Strong irrepresentable condition of Zhao and Yu with margin $\rho \in \mathbb{R}$ on active
set $S \subseteq J$ and sign vector $z \in \mathbb{R}^S$: the active empirical Gram submatrix
$\widehat{\Sigma}_{S,S}$ is invertible and
$\bigl|\sum_{s \in S} \widehat{\Sigma}_{j,s} (\widehat{\Sigma}_{S,S}^{-1} z)_s\bigr| \le 1 - \rho$
for every inactive coordinate $j \in J \setminus S$. -/
def HasIrrepresentableCondition (X : Matrix M J ℝ) (S : Finset J) (z : S → ℝ) (ρ : ℝ) : Prop :=
  IsUnit ((empiricalGram X).submatrix (fun s : S ↦ (s : J)) (fun s : S ↦ (s : J))) ∧
    ∀ j ∉ S, |∑ s : S, empiricalGram X j s *
      (((empiricalGram X).submatrix (fun s : S ↦ (s : J)) (fun s : S ↦ (s : J)))⁻¹ *ᵥ z) s| ≤
      1 - ρ

/-- Definitional unfolding of `Matrix.HasIrrepresentableCondition`. -/
lemma hasIrrepresentableCondition_def (X : Matrix M J ℝ) (S : Finset J) (z : S → ℝ) (ρ : ℝ) :
    X.HasIrrepresentableCondition S z ρ =
      (IsUnit ((empiricalGram X).submatrix (fun s : S ↦ (s : J)) (fun s : S ↦ (s : J))) ∧
        ∀ j ∉ S, |∑ s : S, empiricalGram X j s *
          (((empiricalGram X).submatrix
            (fun s : S ↦ (s : J)) (fun s : S ↦ (s : J)))⁻¹ *ᵥ z) s| ≤
          1 - ρ) := by
  rfl

/-- Characterization of `Matrix.HasIrrepresentableCondition`. -/
lemma hasIrrepresentableCondition_iff {X : Matrix M J ℝ} {S : Finset J}
    {z : S → ℝ} {ρ : ℝ} :
    X.HasIrrepresentableCondition S z ρ ↔
      IsUnit ((empiricalGram X).submatrix (fun s : S ↦ (s : J)) (fun s : S ↦ (s : J))) ∧
        ∀ j ∉ S, |∑ s : S, empiricalGram X j s *
          (((empiricalGram X).submatrix
            (fun s : S ↦ (s : J)) (fun s : S ↦ (s : J)))⁻¹ *ᵥ z) s| ≤
          1 - ρ := by
  rfl

/-- Invertibility of the active empirical Gram submatrix under `HasIrrepresentableCondition`. -/
lemma HasIrrepresentableCondition.isUnit_submatrix {X : Matrix M J ℝ} {S : Finset J}
    {z : S → ℝ} {ρ : ℝ} (h : X.HasIrrepresentableCondition S z ρ) :
    IsUnit ((empiricalGram X).submatrix (fun s : S ↦ (s : J)) (fun s : S ↦ (s : J))) := h.1

/-- Inactive correlation bound under `HasIrrepresentableCondition`. -/
lemma HasIrrepresentableCondition.abs_inactive_le {X : Matrix M J ℝ} {S : Finset J}
    {z : S → ℝ} {ρ : ℝ} (h : X.HasIrrepresentableCondition S z ρ) {j : J} (hj : j ∉ S) :
    |∑ s : S, empiricalGram X j s *
      (((empiricalGram X).submatrix (fun s : S ↦ (s : J)) (fun s : S ↦ (s : J)))⁻¹ *ᵥ z) s| ≤
      1 - ρ := h.2 j hj

/-- Monotonicity of `HasIrrepresentableCondition` when decreasing the margin parameter $\rho$. -/
lemma HasIrrepresentableCondition.mono {X : Matrix M J ℝ} {S : Finset J} {z : S → ℝ}
    {ρ₁ ρ₂ : ℝ} (hρ : ρ₂ ≤ ρ₁) (h : X.HasIrrepresentableCondition S z ρ₁) :
    X.HasIrrepresentableCondition S z ρ₂ :=
  ⟨h.1, fun j hj ↦ (h.2 j hj).trans (by linarith)⟩

end IrrepresentableDefinition

section KKTOptimalityAndUniqueness

variable {M J : Type*} [Fintype M] [Fintype J]

/-- Exact quadratic-plus-$\ell_1$ increment identity for `Matrix.lassoObjective` under an
additive perturbation $\theta \mapsto \theta + \Delta$. -/
theorem lassoObjective_add_sub_self (X : Matrix M J ℝ) (y : M → ℝ) (lam : ℝ) (θ Δ : J → ℝ) :
    lassoObjective X y lam (θ + Δ) - lassoObjective X y lam θ =
      (1 / 2 : ℝ) * designNormSq X Δ -
        ∑ j : J, ((1 / (Fintype.card M : ℝ)) * ∑ i : M, X i j * (y i - X.mulVec θ i)) * Δ j +
        lam * (vecL1Norm (θ + Δ) - vecL1Norm θ) := by
  rw [lassoObjective_def, lassoObjective_def, designNormSq_def]
  have h_sq : ∀ i : M, (y i - X.mulVec (θ + Δ) i) ^ 2 - (y i - X.mulVec θ i) ^ 2 =
      (X.mulVec Δ i) ^ 2 - 2 * ((y i - X.mulVec θ i) * X.mulVec Δ i) := fun i ↦ by
    simp only [mulVec_add, Pi.add_apply]; ring
  have h_sum_sq : ∑ i : M, (y i - X.mulVec (θ + Δ) i) ^ 2 - ∑ i : M, (y i - X.mulVec θ i) ^ 2 =
      ∑ i : M, (X.mulVec Δ i) ^ 2 - 2 * ∑ i : M, (y i - X.mulVec θ i) * X.mulVec Δ i := by
    rw [← Finset.sum_sub_distrib]
    simp_rw [h_sq, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have h_swap : ∑ i : M, (y i - X.mulVec θ i) * X.mulVec Δ i =
      ∑ j : J, (∑ i : M, X i j * (y i - X.mulVec θ i)) * Δ j := by
    simp_rw [mulVec, dotProduct, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [show 1 / (2 * (Fintype.card M : ℝ)) * ∑ i : M, (y i - X.mulVec (θ + Δ) i) ^ 2 +
      lam * vecL1Norm (θ + Δ) -
      (1 / (2 * (Fintype.card M : ℝ)) * ∑ i : M, (y i - X.mulVec θ i) ^ 2 +
        lam * vecL1Norm θ) =
      1 / (2 * (Fintype.card M : ℝ)) *
        (∑ i : M, (y i - X.mulVec (θ + Δ) i) ^ 2 - ∑ i : M, (y i - X.mulVec θ i) ^ 2) +
      lam * (vecL1Norm (θ + Δ) - vecL1Norm θ) by ring, h_sum_sq, h_swap, mul_sub]
  have h_term2 : (1 / (2 * (Fintype.card M : ℝ))) *
      (2 * ∑ j : J, (∑ i : M, X i j * (y i - X.mulVec θ i)) * Δ j) =
      ∑ j : J, ((1 / (Fintype.card M : ℝ)) *
        ∑ i : M, X i j * (y i - X.mulVec θ i)) * Δ j := by
    rw [show (1 / (2 * (Fintype.card M : ℝ))) *
        (2 * ∑ j : J, (∑ i : M, X i j * (y i - X.mulVec θ i)) * Δ j) =
        (1 / (Fintype.card M : ℝ)) *
          ∑ j : J, (∑ i : M, X i j * (y i - X.mulVec θ i)) * Δ j by ring,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [h_term2]
  ring

private noncomputable def kktSubgrad (X : Matrix M J ℝ) (y : M → ℝ) (lam : ℝ) (θ : J → ℝ)
    (j : J) : ℝ :=
  if θ j ≠ 0 then Real.sign (θ j)
  else if 0 < lam then
    ((1 / (Fintype.card M : ℝ)) * ∑ i : M, X i j * (y i - X.mulVec θ i)) / lam
  else 0

private lemma kktSubgrad_spec [Nonempty M] {X : Matrix M J ℝ} {y : M → ℝ} {lam : ℝ}
    (hlam : 0 ≤ lam) {θ : J → ℝ}
    (hAct : ∀ j : J, θ j ≠ 0 →
      (1 / (Fintype.card M : ℝ)) * ∑ i : M, X i j * (y i - X.mulVec θ i) = lam * Real.sign (θ j))
    (hInact : ∀ j : J, θ j = 0 →
      |(1 / (Fintype.card M : ℝ)) * ∑ i : M, X i j * (y i - X.mulVec θ i)| ≤ lam)
    (j : J) :
    lam * kktSubgrad X y lam θ j =
      (1 / (Fintype.card M : ℝ)) * ∑ i : M, X i j * (y i - X.mulVec θ i) ∧
    |kktSubgrad X y lam θ j| ≤ 1 ∧
    kktSubgrad X y lam θ j * θ j = |θ j| := by
  unfold kktSubgrad
  split_ifs with hj hpos
  · refine ⟨(hAct j hj).symm, ?_, ?_⟩
    · rcases Real.sign_apply_eq_of_ne_zero (θ j) hj with hs | hs <;> simp [hs]
    · rcases lt_trichotomy (θ j) 0 with hneg | hzero | hgt
      · rw [Real.sign_of_neg hneg, abs_of_neg hneg]; ring
      · exact False.elim (hj hzero)
      · rw [Real.sign_of_pos hgt, abs_of_pos hgt]; ring
  · have hzero : θ j = 0 := not_ne_iff.mp hj
    refine ⟨mul_div_cancel₀ _ hpos.ne', ?_, by simp [hzero]⟩
    rw [abs_div, abs_of_pos hpos, div_le_one hpos]
    exact hInact j hzero
  · have hzero : θ j = 0 := not_ne_iff.mp hj
    have hlam0 : lam = 0 := le_antisymm (not_lt.mp hpos) hlam
    have hg0 : (1 / (Fintype.card M : ℝ)) * ∑ i : M, X i j * (y i - X.mulVec θ i) = 0 := by
      have hb := hInact j hzero
      rw [hlam0, abs_nonpos_iff] at hb
      exact hb
    have hM_ne : (1 / (Fintype.card M : ℝ)) ≠ 0 :=
      one_div_ne_zero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
    have hsum : ∑ i : M, X i j * (y i - X.mulVec θ i) = 0 :=
      (mul_eq_zero.mp hg0).resolve_left hM_ne
    simp [hlam0, hsum, hzero]

/-- Quantitative quadratic optimality gap: whenever $\theta \in \mathbb{R}^J$ satisfies the Lasso
KKT conditions for $\lambda \ge 0$, every $\theta' \in \mathbb{R}^J$ satisfies
$\frac{1}{2}\|X(\theta' - \theta)\|_n^2 \le \mathcal{L}_{X,y,\lambda}(\theta') -
\mathcal{L}_{X,y,\lambda}(\theta)$. -/
theorem designNormSq_sub_le_lassoObjective_sub_of_kkt [Nonempty M] {X : Matrix M J ℝ} {y : M → ℝ}
    {lam : ℝ} (hlam : 0 ≤ lam) {θ : J → ℝ}
    (hAct : ∀ j : J, θ j ≠ 0 →
      (1 / (Fintype.card M : ℝ)) * ∑ i : M, X i j * (y i - X.mulVec θ i) = lam * Real.sign (θ j))
    (hInact : ∀ j : J, θ j = 0 →
      |(1 / (Fintype.card M : ℝ)) * ∑ i : M, X i j * (y i - X.mulVec θ i)| ≤ lam)
    (θ' : J → ℝ) :
    (1 / 2 : ℝ) * designNormSq X (θ' - θ) ≤
      lassoObjective X y lam θ' - lassoObjective X y lam θ := by
  have h_id := lassoObjective_add_sub_self X y lam θ (θ' - θ)
  rw [add_sub_cancel] at h_id
  rw [h_id]
  have h_term : ∀ j : J,
      ((1 / (Fintype.card M : ℝ)) * ∑ i : M, X i j * (y i - X.mulVec θ i)) * (θ' - θ) j ≤
        lam * (|θ' j| - |θ j|) := by
    intro j
    obtain ⟨hg, hs_abs, hs_diag⟩ := kktSubgrad_spec hlam hAct hInact j
    rw [← hg, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hlam
    have h_ub : kktSubgrad X y lam θ j * θ' j ≤ |θ' j| := by
      calc kktSubgrad X y lam θ j * θ' j
          ≤ |kktSubgrad X y lam θ j * θ' j| := le_abs_self _
        _ = |kktSubgrad X y lam θ j| * |θ' j| := abs_mul _ _
        _ ≤ 1 * |θ' j| := mul_le_mul_of_nonneg_right hs_abs (abs_nonneg _)
        _ = |θ' j| := one_mul _
    rw [Pi.sub_apply, mul_sub, hs_diag]
    linarith
  have h_sum : ∑ j : J,
      ((1 / (Fintype.card M : ℝ)) * ∑ i : M, X i j * (y i - X.mulVec θ i)) * (θ' - θ) j ≤
      lam * (vecL1Norm θ' - vecL1Norm θ) := by
    calc ∑ j : J,
          ((1 / (Fintype.card M : ℝ)) * ∑ i : M, X i j * (y i - X.mulVec θ i)) * (θ' - θ) j
        ≤ ∑ j : J, lam * (|θ' j| - |θ j|) := Finset.sum_le_sum fun j _ ↦ h_term j
      _ = lam * (vecL1Norm θ' - vecL1Norm θ) := by
          rw [← Finset.mul_sum, Finset.sum_sub_distrib, vecL1Norm_def, vecL1Norm_def]
  linarith

private lemma single_perturbation_bound [DecidableEq J] {X : Matrix M J ℝ} {y : M → ℝ}
    {lam : ℝ} {θ : J → ℝ} (hMin : IsLassoMinimizer X y lam θ) (j : J) (t : ℝ) :
    0 ≤ (1 / 2 : ℝ) * designNormSq X (Pi.single j 1) * t ^ 2 -
      ((1 / (Fintype.card M : ℝ)) * ∑ i : M, X i j * (y i - X.mulVec θ i)) * t +
      lam * (|θ j + t| - |θ j|) := by
  have h_opt := hMin.le (θ + t • Pi.single j 1)
  have h_id := lassoObjective_add_sub_self X y lam θ (t • Pi.single j 1)
  have h_norm : designNormSq X (t • Pi.single j 1) = t ^ 2 * designNormSq X (Pi.single j 1) :=
    designNormSq_smul X t (Pi.single j 1)
  have h_lin : ∑ k : J,
      ((1 / (Fintype.card M : ℝ)) * ∑ i : M, X i k * (y i - X.mulVec θ i)) *
        (t • Pi.single j 1) k =
      ((1 / (Fintype.card M : ℝ)) * ∑ i : M, X i j * (y i - X.mulVec θ i)) * t := by
    rw [Finset.sum_eq_single j]
    · simp
    · intro k _ hkj; simp [hkj]
    · intro hj; exact False.elim (hj (Finset.mem_univ j))
  have h_l1 : vecL1Norm (θ + t • Pi.single j 1) - vecL1Norm θ = |θ j + t| - |θ j| := by
    rw [vecL1Norm_def, vecL1Norm_def, ← Finset.sum_sub_distrib, Finset.sum_eq_single j]
    · simp
    · intro k _ hkj; simp [hkj]
    · intro hj; exact False.elim (hj (Finset.mem_univ j))
  rw [h_norm, h_lin, h_l1] at h_id
  linarith

private lemma quad_linear_nonneg_imp_nonpos {a b B : ℝ} (ha : 0 ≤ a) (hB : 0 < B)
    (h : ∀ ε : ℝ, 0 < ε → ε ≤ B → b * ε ≤ (1 / 2 : ℝ) * a * ε ^ 2) :
    b ≤ 0 := by
  by_contra hpos
  push Not at hpos
  set ε : ℝ := min B (b / (a + 1))
  have hε_pos : 0 < ε := lt_min hB (div_pos hpos (by linarith))
  have hε_le_B : ε ≤ B := min_le_left _ _
  have hε_le_div : ε ≤ b / (a + 1) := min_le_right _ _
  have h_ineq := h ε hε_pos hε_le_B
  have h_sq : a * ε ^ 2 ≤ (a + 1) * ε * ε := by
    nlinarith [sq_nonneg ε]
  have h_prod : ε * (a + 1) ≤ b := (le_div_iff₀ (by linarith)).mp hε_le_div
  nlinarith

/-- First-order Karush–Kuhn–Tucker (KKT) optimality characterization for the Lasso objective:
for $\lambda \ge 0$, $\theta \in \mathbb{R}^J$ is a global Lasso minimizer if and only if
$\frac{1}{|M|}\sum_{i \in M} X_{i,j}(y_i - (X\theta)_i) = \lambda\,\mathrm{sign}(\theta_j)$
whenever $\theta_j \ne 0$, and
$\bigl|\frac{1}{|M|}\sum_{i \in M} X_{i,j}(y_i - (X\theta)_i)\bigr| \le \lambda$
whenever $\theta_j = 0$. -/
theorem isLassoMinimizer_iff_kkt [Nonempty M] {X : Matrix M J ℝ} {y : M → ℝ} {lam : ℝ}
    (hlam : 0 ≤ lam) (θ : J → ℝ) :
    IsLassoMinimizer X y lam θ ↔
      (∀ j : J, θ j ≠ 0 →
        (1 / (Fintype.card M : ℝ)) * ∑ i : M, X i j * (y i - X.mulVec θ i) =
          lam * Real.sign (θ j)) ∧
      (∀ j : J, θ j = 0 →
        |(1 / (Fintype.card M : ℝ)) * ∑ i : M, X i j * (y i - X.mulVec θ i)| ≤ lam) := by
  classical
  refine ⟨fun hMin ↦ ?_, fun ⟨hAct, hInact⟩ θ' ↦ ?_⟩
  · refine ⟨fun j hj ↦ ?_, fun j hj ↦ ?_⟩
    · set c : ℝ := designNormSq X (Pi.single j 1)
      set g : ℝ := (1 / (Fintype.card M : ℝ)) * ∑ i : M, X i j * (y i - X.mulVec θ i)
      have hc : 0 ≤ c := designNormSq_nonneg X (Pi.single j 1)
      rcases lt_trichotomy (θ j) 0 with hneg | hzero | hpos
      · rw [Real.sign_of_neg hneg, mul_neg_one]
        have h_pos_dir : g + lam ≤ 0 :=
          quad_linear_nonneg_imp_nonpos hc (neg_pos.mpr hneg) fun ε hε hεB ↦ by
            have hb := single_perturbation_bound hMin j ε
            have h_abs : |θ j + ε| - |θ j| = -ε := by
              rw [abs_of_nonpos (by linarith), abs_of_neg hneg]; ring
            rw [h_abs] at hb; linarith
        have h_neg_dir : -(g + lam) ≤ 0 :=
          quad_linear_nonneg_imp_nonpos hc (neg_pos.mpr hneg) fun ε hε hεB ↦ by
            have hb := single_perturbation_bound hMin j (-ε)
            have h_abs : |θ j + -ε| - |θ j| = ε := by
              rw [abs_of_neg (by linarith), abs_of_neg hneg]; ring
            rw [h_abs, neg_sq] at hb; linarith
        linarith
      · exact False.elim (hj hzero)
      · rw [Real.sign_of_pos hpos, mul_one]
        have h_pos_dir : g - lam ≤ 0 :=
          quad_linear_nonneg_imp_nonpos hc hpos fun ε hε hεB ↦ by
            have hb := single_perturbation_bound hMin j ε
            have h_abs : |θ j + ε| - |θ j| = ε := by
              rw [abs_of_pos (by linarith), abs_of_pos hpos]; ring
            rw [h_abs] at hb; linarith
        have h_neg_dir : lam - g ≤ 0 :=
          quad_linear_nonneg_imp_nonpos hc hpos fun ε hε hεB ↦ by
            have hb := single_perturbation_bound hMin j (-ε)
            have h_abs : |θ j + -ε| - |θ j| = -ε := by
              rw [abs_of_nonneg (by linarith), abs_of_pos hpos]; ring
            rw [h_abs, neg_sq] at hb; linarith
        linarith
    · set c : ℝ := designNormSq X (Pi.single j 1)
      set g : ℝ := (1 / (Fintype.card M : ℝ)) * ∑ i : M, X i j * (y i - X.mulVec θ i)
      have hc : 0 ≤ c := designNormSq_nonneg X (Pi.single j 1)
      have h_upper : g - lam ≤ 0 :=
        quad_linear_nonneg_imp_nonpos hc zero_lt_one fun ε hε _ ↦ by
          have hb := single_perturbation_bound hMin j ε
          rw [hj, zero_add, abs_zero, sub_zero, abs_of_pos hε] at hb
          linarith
      have h_lower : -g - lam ≤ 0 :=
        quad_linear_nonneg_imp_nonpos hc zero_lt_one fun ε hε _ ↦ by
          have hb := single_perturbation_bound hMin j (-ε)
          rw [hj, zero_add, abs_zero, sub_zero, abs_neg, abs_of_pos hε, neg_sq] at hb
          linarith
      exact abs_le.mpr ⟨by linarith, by linarith⟩
  · have h_gap := designNormSq_sub_le_lassoObjective_sub_of_kkt hlam hAct hInact θ'
    have h_nonneg : 0 ≤ (1 / 2 : ℝ) * designNormSq X (θ' - θ) :=
      mul_nonneg (by norm_num) (designNormSq_nonneg X _)
    linarith

private lemma empiricalGram_mulVec_eq_corr_sub (X : Matrix M J ℝ) (v : J → ℝ) (j : J) :
    (empiricalGram X).mulVec v j =
      (1 / (Fintype.card M : ℝ)) * ∑ i : M, X i j * X.mulVec v i := by
  simp only [empiricalGram_apply, mulVec, dotProduct, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun k _ ↦ by ring

/-- **Uniqueness of Lasso minimizers under strict dual feasibility**: if $\lambda > 0$, $\theta$
is a global Lasso minimizer vanishing outside $S$ with strict dual inequality
$\bigl|\frac{1}{|M|}\sum_{i \in M} X_{i,j}(y_i - (X\theta)_i)\bigr| < \lambda$ for all
$j \notin S$, and the active empirical Gram submatrix $\widehat{\Sigma}_{S,S}$ is invertible,
then $\theta$ is the unique global Lasso minimizer. -/
theorem isLassoMinimizer_eq_of_strictDual_of_isUnit_submatrix [Nonempty M] [DecidableEq J]
    {X : Matrix M J ℝ} {y : M → ℝ} {lam : ℝ} (hlam : 0 < lam)
    {S : Finset J} {θ θ' : J → ℝ}
    (hMin : IsLassoMinimizer X y lam θ)
    (hStrict : ∀ j ∉ S, θ j = 0 ∧
      |(1 / (Fintype.card M : ℝ)) * ∑ i : M, X i j * (y i - X.mulVec θ i)| < lam)
    (hSubUnit : IsUnit
      ((empiricalGram X).submatrix (fun s : S ↦ (s : J)) (fun s : S ↦ (s : J))))
    (hMin' : IsLassoMinimizer X y lam θ') :
    θ' = θ := by
  obtain ⟨hAct_all, hInact_all⟩ := (isLassoMinimizer_iff_kkt hlam.le θ).mp hMin
  have h_gap := designNormSq_sub_le_lassoObjective_sub_of_kkt hlam.le hAct_all hInact_all θ'
  have h_obj_le : lassoObjective X y lam θ' ≤ lassoObjective X y lam θ := hMin'.le θ
  have h_dn_zero : designNormSq X (θ' - θ) = 0 :=
    le_antisymm (by linarith) (designNormSq_nonneg X _)
  have h_X_diff : X.mulVec (θ' - θ) = 0 := designNormSq_eq_zero_iff.mp h_dn_zero
  have h_X_eq : X.mulVec θ' = X.mulVec θ := by
    ext i
    have hi := congrFun h_X_diff i
    simp only [mulVec_sub, Pi.sub_apply, Pi.zero_apply, sub_eq_zero] at hi
    exact hi
  have hKKT' := (isLassoMinimizer_iff_kkt hlam.le θ').mp hMin'
  have h_supp_diff : ∀ j ∉ S, (θ' - θ) j = 0 := by
    intro j hjS
    obtain ⟨hθ_zero, h_strict⟩ := hStrict j hjS
    have hθ'_zero : θ' j = 0 := by
      by_contra hne
      have h_eq := hKKT'.1 j hne
      rw [h_X_eq] at h_eq
      have h_abs_sign : |Real.sign (θ' j)| = 1 := by
        rcases Real.sign_apply_eq_of_ne_zero (θ' j) hne with hs | hs <;> simp [hs]
      have h_abs_eq :
          |(1 / (Fintype.card M : ℝ)) * ∑ i : M, X i j * (y i - X.mulVec θ i)| = lam := by
        rw [h_eq, abs_mul, abs_of_pos hlam, h_abs_sign, mul_one]
      linarith
    simp [hθ'_zero, hθ_zero]
  have h_gram_zero : (empiricalGram X).mulVec (θ' - θ) = 0 := by
    ext j
    rw [empiricalGram_mulVec_eq_corr_sub, h_X_diff]
    simp
  set gramSS : Matrix S S ℝ :=
    (empiricalGram X).submatrix (fun s : S ↦ (s : J)) (fun s : S ↦ (s : J))
  set deltaS : S → ℝ := fun s : S ↦ (θ' - θ) s
  have h_sub_mul : gramSS.mulVec deltaS = 0 := by
    ext s
    have hs := congrFun h_gram_zero (s : J)
    simp only [mulVec, dotProduct, Pi.zero_apply] at hs ⊢
    change ∑ t : S, empiricalGram X (s : J) (t : J) * (θ' - θ) (t : J) = 0
    rw [← Finset.sum_subtype S (fun _ ↦ Iff.rfl)
      (fun k ↦ empiricalGram X (s : J) k * (θ' - θ) k), ← hs]
    refine Finset.sum_subset (Finset.subset_univ _) fun k _ hkS ↦ ?_
    rw [h_supp_diff k hkS, mul_zero]
  have hΔ_S_zero : deltaS = 0 := by
    have h_inv := congrArg (fun v ↦ gramSS⁻¹.mulVec v) h_sub_mul
    rw [mulVec_mulVec, nonsing_inv_mul _ (gramSS.isUnit_iff_isUnit_det.mp hSubUnit),
      one_mulVec, mulVec_zero] at h_inv
    exact h_inv
  ext j
  by_cases hjS : j ∈ S
  · have hj0 : (θ' - θ) j = 0 := congrFun hΔ_S_zero ⟨j, hjS⟩
    exact sub_eq_zero.mp hj0
  · exact sub_eq_zero.mp (h_supp_diff j hjS)

end KKTOptimalityAndUniqueness

section PrimalDualWitnessRecovery

variable {M J : Type*} [Fintype M] [Nonempty M] [Fintype J]

private lemma sign_eq_of_abs_sub_lt_abs {a b : ℝ} (h : |a - b| < |b|) :
    Real.sign a = Real.sign b ∧ a ≠ 0 := by
  rcases lt_trichotomy b 0 with hneg | rfl | hpos
  · rw [abs_of_neg hneg] at h
    have ha_neg : a < 0 := by linarith [(le_abs_self (a - b)).trans_lt h]
    exact ⟨by rw [Real.sign_of_neg ha_neg, Real.sign_of_neg hneg], ha_neg.ne⟩
  · simp only [sub_zero, abs_zero] at h
    exact absurd h (not_lt_of_ge (abs_nonneg _))
  · rw [abs_of_pos hpos] at h
    have ha_pos : 0 < a := by linarith [(neg_le_abs (a - b)).trans_lt h]
    exact ⟨by rw [Real.sign_of_pos ha_pos, Real.sign_of_pos hpos], ha_pos.ne'⟩

private noncomputable def primalDualWitness [DecidableEq J] (X : Matrix M J ℝ) (θStar : J → ℝ)
    (w : M → ℝ) (S : Finset J) (lam : ℝ) (j : J) : ℝ :=
  if hj : j ∈ S then
    θStar j +
      (((empiricalGram X).submatrix (fun s : S ↦ (s : J)) (fun s : S ↦ (s : J)))⁻¹ *ᵥ
        ((fun s : S ↦ (1 / (Fintype.card M : ℝ)) * ∑ i : M, X i s * w i) -
          lam • (fun s : S ↦ Real.sign (θStar s)))) ⟨j, hj⟩
  else 0

/-- **Zhao–Yu Primal-Dual Witness Theorem for Lasso Signed Support Recovery**:
in the linear model $y = X\theta^* + w$ with active support $S = \{j \in J : \theta^*_j \ne 0\}$,
suppose $\lambda > 0$, $\rho \in \mathbb{R}$ (automatically $\rho > 0$ whenever $S \ne J$),
$\widehat{\Sigma}_{S,S}$ is invertible, the strong
irrepresentable condition holds with margin $\rho$, the projected inactive noise correlations
satisfy
$\bigl|\frac{1}{|M|}\sum_{i \in M} X_{i,j} w_i - \sum_{s \in S} \widehat{\Sigma}_{j,s}
(\widehat{\Sigma}_{S,S}^{-1} (\frac{1}{|M|} X_S^\top w))_s\bigr| < \rho\lambda$ for all
$j \notin S$, and the active entries satisfy the beta-min separation
$\sum_{t \in S} |(\widehat{\Sigma}_{S,S}^{-1})_{s,t}|
\bigl(\bigl|\frac{1}{|M|}\sum_{i \in M} X_{i,t} w_i\bigr| + \lambda\bigr) < |\theta^*_s|$
for all $s \in S$. Then every Lasso minimizer $\hat{\theta}$ recovers the exact sign pattern
$\mathrm{sign}(\hat{\theta}_j) = \mathrm{sign}(\theta^*_j)$ and active support
$\hat{\theta}_j \ne 0 \iff \theta^*_j \ne 0$ across all $j \in J$. -/
theorem lasso_signedSupport_recovery_irrepresentable [DecidableEq J]
    {X : Matrix M J ℝ} {θStar θHat : J → ℝ} {w : M → ℝ}
    {S : Finset J} {lam ρ : ℝ}
    (hS_zero : ∀ j ∉ S, θStar j = 0)
    (hS_nonzero : ∀ j ∈ S, θStar j ≠ 0)
    (hlam : 0 < lam)
    (hSubUnit : IsUnit
      ((empiricalGram X).submatrix (fun s : S ↦ (s : J)) (fun s : S ↦ (s : J))))
    (hIrrep : ∀ j ∉ S,
      |∑ s : S, empiricalGram X j s *
        (((empiricalGram X).submatrix (fun s : S ↦ (s : J)) (fun s : S ↦ (s : J)))⁻¹ *ᵥ
          (fun s : S ↦ Real.sign (θStar s))) s| ≤ 1 - ρ)
    (hNoise : ∀ j ∉ S,
      |(1 / (Fintype.card M : ℝ)) * ∑ i : M, X i j * w i -
        ∑ s : S, empiricalGram X j s *
          (((empiricalGram X).submatrix (fun s : S ↦ (s : J)) (fun s : S ↦ (s : J)))⁻¹ *ᵥ
            (fun s : S ↦ (1 / (Fintype.card M : ℝ)) * ∑ i : M, X i s * w i)) s| <
        ρ * lam)
    (hBetaMin : ∀ s : S,
      ∑ t : S,
        |((empiricalGram X).submatrix (fun s : S ↦ (s : J)) (fun s : S ↦ (s : J)))⁻¹ s t| *
          (|(1 / (Fintype.card M : ℝ)) * ∑ i : M, X i t * w i| + lam) <
        |θStar s|)
    (hMin : IsLassoMinimizer X (X.mulVec θStar + w) lam θHat) :
    (∀ j : J, Real.sign (θHat j) = Real.sign (θStar j)) ∧
      (∀ j : J, θHat j ≠ 0 ↔ θStar j ≠ 0) := by
  set gramSS : Matrix S S ℝ :=
    (empiricalGram X).submatrix (fun s : S ↦ (s : J)) (fun s : S ↦ (s : J))
  set wCorr : J → ℝ := fun j ↦ (1 / (Fintype.card M : ℝ)) * ∑ i : M, X i j * w i
  set wCorr_S : S → ℝ := fun s ↦ wCorr s
  set z_S : S → ℝ := fun s ↦ Real.sign (θStar s)
  set θCheck : J → ℝ := primalDualWitness X θStar w S lam
  have h_diff_inact : ∀ j ∉ S, (θCheck - θStar) j = 0 := fun j hj ↦ by
    simp [θCheck, primalDualWitness, hj, hS_zero j hj]
  have h_diff_act : ∀ s : S, (θCheck - θStar) s = (gramSS⁻¹ *ᵥ (wCorr_S - lam • z_S)) s :=
    fun s ↦ by simp [θCheck, primalDualWitness, s.property, gramSS, wCorr_S, wCorr, z_S]
  have h_sign_act : ∀ s : S, Real.sign (θCheck s) = Real.sign (θStar s) ∧ θCheck s ≠ 0 := by
    intro s
    refine sign_eq_of_abs_sub_lt_abs ?_
    have h_sub_eq : θCheck s - θStar s =
        ∑ t : S, gramSS⁻¹ s t * (wCorr t - lam * Real.sign (θStar t)) := by
      rw [← Pi.sub_apply, h_diff_act s, mulVec, dotProduct]
      exact Finset.sum_congr rfl fun t _ ↦ by simp [wCorr_S, z_S]
    rw [h_sub_eq]
    calc |∑ t : S, gramSS⁻¹ s t * (wCorr t - lam * Real.sign (θStar t))|
        ≤ ∑ t : S, |gramSS⁻¹ s t * (wCorr t - lam * Real.sign (θStar t))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ t : S, |gramSS⁻¹ s t| * (|wCorr t| + lam) := by
          refine Finset.sum_le_sum fun t _ ↦ ?_
          rw [abs_mul]
          refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          have h_sign_abs : |Real.sign (θStar t)| = 1 := by
            rcases Real.sign_apply_eq_of_ne_zero (θStar t)
                (hS_nonzero t t.property) with hs | hs <;>
              simp [hs]
          have h_abs_lam : |lam * Real.sign (θStar t)| = lam := by
            rw [abs_mul, abs_of_pos hlam, h_sign_abs, mul_one]
          calc |wCorr t - lam * Real.sign (θStar t)|
              ≤ |wCorr t| + |lam * Real.sign (θStar t)| := abs_sub _ _
            _ = |wCorr t| + lam := by rw [h_abs_lam]
      _ < |θStar s| := hBetaMin s
  have h_corr_id : ∀ j : J,
      (1 / (Fintype.card M : ℝ)) *
          ∑ i : M, X i j * ((X.mulVec θStar + w) i - X.mulVec θCheck i) =
        wCorr j - ∑ t : S, empiricalGram X j t * (gramSS⁻¹ *ᵥ (wCorr_S - lam • z_S)) t := by
    intro j
    have h_res : ∀ i : M,
        X i j * ((X.mulVec θStar + w) i - X.mulVec θCheck i) =
          X i j * w i - X i j * X.mulVec (θCheck - θStar) i := fun i ↦ by
      simp only [Pi.add_apply, mulVec_sub, Pi.sub_apply]; ring
    simp_rw [h_res, Finset.sum_sub_distrib, mul_sub, ← empiricalGram_mulVec_eq_corr_sub]
    congr 1
    simp only [mulVec, dotProduct]
    calc ∑ k : J, empiricalGram X j k * (θCheck - θStar) k
        = ∑ k ∈ S, empiricalGram X j k * (θCheck - θStar) k := by
            symm
            refine Finset.sum_subset (Finset.subset_univ _) fun k _ hkS ↦ ?_
            rw [h_diff_inact k hkS, mul_zero]
      _ = ∑ t : S, empiricalGram X j t * (gramSS⁻¹ *ᵥ (wCorr_S - lam • z_S)) t := by
            rw [Finset.sum_subtype S (fun _ ↦ Iff.rfl)
              (fun k ↦ empiricalGram X j k * (θCheck - θStar) k)]
            exact Finset.sum_congr rfl fun t _ ↦ by rw [h_diff_act t]
  have hKKT_act : ∀ j ∈ S, θCheck j ≠ 0 →
      (1 / (Fintype.card M : ℝ)) *
          ∑ i : M, X i j * ((X.mulVec θStar + w) i - X.mulVec θCheck i) =
        lam * Real.sign (θCheck j) := by
    intro j hjS _
    rw [h_corr_id j]
    have h_sub_prod :
        ∑ t : S, empiricalGram X j t * (gramSS⁻¹ *ᵥ (wCorr_S - lam • z_S)) t =
          (gramSS *ᵥ (gramSS⁻¹ *ᵥ (wCorr_S - lam • z_S))) ⟨j, hjS⟩ := rfl
    rw [h_sub_prod, mulVec_mulVec,
      mul_nonsing_inv _ (gramSS.isUnit_iff_isUnit_det.mp hSubUnit), one_mulVec]
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, wCorr_S, z_S]
    rw [(h_sign_act ⟨j, hjS⟩).1]
    ring
  have hKKT_inact : ∀ j ∉ S, θCheck j = 0 ∧
      |(1 / (Fintype.card M : ℝ)) *
          ∑ i : M, X i j * ((X.mulVec θStar + w) i - X.mulVec θCheck i)| < lam := by
    intro j hjS
    refine ⟨by simp [θCheck, primalDualWitness, hjS], ?_⟩
    rw [h_corr_id j]
    have h_split :
        wCorr j - ∑ t : S, empiricalGram X j t * (gramSS⁻¹ *ᵥ (wCorr_S - lam • z_S)) t =
          (wCorr j - ∑ t : S, empiricalGram X j t * (gramSS⁻¹ *ᵥ wCorr_S) t) +
            lam * ∑ t : S, empiricalGram X j t * (gramSS⁻¹ *ᵥ z_S) t := by
      have h_lin : ∀ t : S,
          empiricalGram X j t * (gramSS⁻¹ *ᵥ (wCorr_S - lam • z_S)) t =
            empiricalGram X j t * (gramSS⁻¹ *ᵥ wCorr_S) t -
              lam * (empiricalGram X j t * (gramSS⁻¹ *ᵥ z_S) t) := fun t ↦ by
        simp only [mulVec_sub, mulVec_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
      simp_rw [h_lin, Finset.sum_sub_distrib, ← Finset.mul_sum]
      ring
    rw [h_split]
    have h1 := hNoise j hjS
    have h2 : lam * |∑ t : S, empiricalGram X j t * (gramSS⁻¹ *ᵥ z_S) t| ≤ lam * (1 - ρ) :=
      mul_le_mul_of_nonneg_left (hIrrep j hjS) hlam.le
    calc |(wCorr j - ∑ t : S, empiricalGram X j t * (gramSS⁻¹ *ᵥ wCorr_S) t) +
            lam * ∑ t : S, empiricalGram X j t * (gramSS⁻¹ *ᵥ z_S) t|
        ≤ |wCorr j - ∑ t : S, empiricalGram X j t * (gramSS⁻¹ *ᵥ wCorr_S) t| +
            |lam * ∑ t : S, empiricalGram X j t * (gramSS⁻¹ *ᵥ z_S) t| := abs_add_le _ _
      _ = |wCorr j - ∑ t : S, empiricalGram X j t * (gramSS⁻¹ *ᵥ wCorr_S) t| +
            lam * |∑ t : S, empiricalGram X j t * (gramSS⁻¹ *ᵥ z_S) t| := by
          rw [abs_mul, abs_of_pos hlam]
      _ < ρ * lam + lam * (1 - ρ) := add_lt_add_of_lt_of_le h1 h2
      _ = lam := by ring
  have hMin_check : IsLassoMinimizer X (X.mulVec θStar + w) lam θCheck := by
    rw [isLassoMinimizer_iff_kkt hlam.le]
    refine ⟨fun j hj ↦ ?_, fun j hj ↦ ?_⟩
    · by_cases hjS : j ∈ S
      · exact hKKT_act j hjS hj
      · exact False.elim (hj (hKKT_inact j hjS).1)
    · by_cases hjS : j ∈ S
      · exact False.elim ((h_sign_act ⟨j, hjS⟩).2 hj)
      · exact (hKKT_inact j hjS).2.le
  have h_eq : θHat = θCheck :=
    isLassoMinimizer_eq_of_strictDual_of_isUnit_submatrix
      hlam hMin_check hKKT_inact hSubUnit hMin
  rw [h_eq]
  refine ⟨fun j ↦ ?_, fun j ↦ ?_⟩
  · by_cases hjS : j ∈ S
    · exact (h_sign_act ⟨j, hjS⟩).1
    · simp [θCheck, primalDualWitness, hjS, hS_zero j hjS]
  · by_cases hjS : j ∈ S
    · exact iff_of_true (h_sign_act ⟨j, hjS⟩).2 (hS_nonzero j hjS)
    · simp [θCheck, primalDualWitness, hjS, hS_zero j hjS]

/-- Corollary of `Matrix.lasso_signedSupport_recovery_irrepresentable` under a uniform empirical
noise correlation bound $\max_{j \in J} \bigl|\frac{1}{|M|} \sum_{i \in M} X_{i,j} w_i\bigr| \le
c\lambda$. -/
theorem lasso_signedSupport_recovery_irrepresentable_of_uniform_noise [DecidableEq J]
    {X : Matrix M J ℝ} {θStar θHat : J → ℝ} {w : M → ℝ}
    {S : Finset J} {lam ρ c : ℝ}
    (hS_zero : ∀ j ∉ S, θStar j = 0)
    (hS_nonzero : ∀ j ∈ S, θStar j ≠ 0)
    (hlam : 0 < lam)
    (hSubUnit : IsUnit
      ((empiricalGram X).submatrix (fun s : S ↦ (s : J)) (fun s : S ↦ (s : J))))
    (hIrrep : ∀ j ∉ S,
      |∑ s : S, empiricalGram X j s *
        (((empiricalGram X).submatrix (fun s : S ↦ (s : J)) (fun s : S ↦ (s : J)))⁻¹ *ᵥ
          (fun s : S ↦ Real.sign (θStar s))) s| ≤ 1 - ρ)
    (hNoiseUnif : ∀ j : J, |(1 / (Fintype.card M : ℝ)) * ∑ i : M, X i j * w i| ≤ c * lam)
    (hc : ∀ j ∉ S,
      c * (1 + ∑ s : S, |∑ t : S, empiricalGram X j t *
        ((empiricalGram X).submatrix (fun s : S ↦ (s : J)) (fun s : S ↦ (s : J)))⁻¹ t s|) < ρ)
    (hBetaMin : ∀ s : S,
      ∑ t : S,
        |((empiricalGram X).submatrix (fun s : S ↦ (s : J)) (fun s : S ↦ (s : J)))⁻¹ s t| *
          (|(1 / (Fintype.card M : ℝ)) * ∑ i : M, X i t * w i| + lam) <
        |θStar s|)
    (hMin : IsLassoMinimizer X (X.mulVec θStar + w) lam θHat) :
    (∀ j : J, Real.sign (θHat j) = Real.sign (θStar j)) ∧
      (∀ j : J, θHat j ≠ 0 ↔ θStar j ≠ 0) := by
  refine lasso_signedSupport_recovery_irrepresentable
    hS_zero hS_nonzero hlam hSubUnit hIrrep (fun j hjS ↦ ?_) hBetaMin hMin
  set gramSS : Matrix S S ℝ :=
    (empiricalGram X).submatrix (fun s : S ↦ (s : J)) (fun s : S ↦ (s : J))
  set wCorr : J → ℝ := fun k ↦ (1 / (Fintype.card M : ℝ)) * ∑ i : M, X i k * w i
  have h_swap :
      ∑ t : S, empiricalGram X j t * (gramSS⁻¹ *ᵥ (fun s : S ↦ wCorr s)) t =
        ∑ s : S, (∑ t : S, empiricalGram X j t * gramSS⁻¹ t s) * wCorr s := by
    simp_rw [mulVec, dotProduct, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun t _ ↦ by ring
  rw [h_swap]
  calc |wCorr j - ∑ s : S, (∑ t : S, empiricalGram X j t * gramSS⁻¹ t s) * wCorr s|
      ≤ |wCorr j| + |∑ s : S, (∑ t : S, empiricalGram X j t * gramSS⁻¹ t s) * wCorr s| :=
        abs_sub _ _
    _ ≤ c * lam + ∑ s : S, |(∑ t : S, empiricalGram X j t * gramSS⁻¹ t s) * wCorr s| :=
        add_le_add (hNoiseUnif j) (Finset.abs_sum_le_sum_abs _ _)
    _ ≤ c * lam + ∑ s : S, |∑ t : S, empiricalGram X j t * gramSS⁻¹ t s| * (c * lam) := by
        refine add_le_add le_rfl (Finset.sum_le_sum fun s _ ↦ ?_)
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (hNoiseUnif s) (abs_nonneg _)
    _ = (c * (1 + ∑ s : S, |∑ t : S, empiricalGram X j t * gramSS⁻¹ t s|)) * lam := by
        rw [← Finset.sum_mul]; ring
    _ < ρ * lam := mul_lt_mul_of_pos_right (hc j hjS) hlam

open scoped NNReal Matrix.Norms.Operator in
private lemma sum_abs_row_le_linfty_opNorm {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) (i : m) :
    ∑ j : n, |A i j| ≤ ‖A‖ := by
  rw [Matrix.linfty_opNorm_def]
  have hcoe : ∑ j : n, |A i j| = ((∑ j : n, ‖A i j‖₊ : ℝ≥0) : ℝ) := by
    simp [← Real.norm_eq_abs]
  rw [hcoe]
  exact NNReal.coe_le_coe.mpr
    (Finset.le_sup (f := fun r : m ↦ ∑ j : n, ‖A r j‖₊) (Finset.mem_univ i))

/-- Operator-norm ($\ell_\infty \to \ell_\infty$) form of
`Matrix.lasso_signedSupport_recovery_irrepresentable`: replaces coordinatewise row-sum bounds
with the $\ell_\infty \to \ell_\infty$ operator norms
$\|\widehat{\Sigma}_{S^c, S} \widehat{\Sigma}_{S,S}^{-1}\|_{\infty \to \infty}$ and
$\|\widehat{\Sigma}_{S,S}^{-1}\|_{\infty \to \infty}$ together with the active $\ell_\infty$
noise correlation norm $\bigl\|\frac{1}{|M|} X_S^\top w\bigr\|_\infty$. -/
theorem lasso_signedSupport_recovery_irrepresentable_of_opNorm [DecidableEq J]
    {X : Matrix M J ℝ} {θStar θHat : J → ℝ} {w : M → ℝ}
    {S : Finset J} {lam ρ c : ℝ}
    (hS_zero : ∀ j ∉ S, θStar j = 0)
    (hS_nonzero : ∀ j ∈ S, θStar j ≠ 0)
    (hlam : 0 < lam)
    (hSubUnit : IsUnit
      ((empiricalGram X).submatrix (fun s : S ↦ (s : J)) (fun s : S ↦ (s : J))))
    (hIrrep : ∀ j ∉ S,
      |∑ s : S, empiricalGram X j s *
        (((empiricalGram X).submatrix (fun s : S ↦ (s : J)) (fun s : S ↦ (s : J)))⁻¹ *ᵥ
          (fun s : S ↦ Real.sign (θStar s))) s| ≤ 1 - ρ)
    (hNoiseUnif : ∀ j : J, |(1 / (Fintype.card M : ℝ)) * ∑ i : M, X i j * w i| ≤ c * lam)
    (hc : c * (1 + (open scoped Matrix.Norms.Operator in
      ‖((empiricalGram X).submatrix (fun j : {j : J // j ∉ S} ↦ (j : J))
          (fun s : S ↦ (s : J))) *
        ((empiricalGram X).submatrix (fun s : S ↦ (s : J)) (fun s : S ↦ (s : J)))⁻¹‖)) < ρ)
    (hBetaMin : ∀ s : S,
      (open scoped Matrix.Norms.Operator in
        ‖((empiricalGram X).submatrix (fun s : S ↦ (s : J)) (fun s : S ↦ (s : J)))⁻¹‖) *
        (‖fun t : S ↦ (1 / (Fintype.card M : ℝ)) * ∑ i : M, X i t * w i‖ + lam) <
        |θStar s|)
    (hMin : IsLassoMinimizer X (X.mulVec θStar + w) lam θHat) :
    (∀ j : J, Real.sign (θHat j) = Real.sign (θStar j)) ∧
      (∀ j : J, θHat j ≠ 0 ↔ θStar j ≠ 0) := by
  set gramSS : Matrix S S ℝ :=
    (empiricalGram X).submatrix (fun s : S ↦ (s : J)) (fun s : S ↦ (s : J))
  set crossMat : Matrix {j : J // j ∉ S} S ℝ :=
    ((empiricalGram X).submatrix (fun j : {j : J // j ∉ S} ↦ (j : J)) (fun s : S ↦ (s : J))) *
      gramSS⁻¹
  set wCorr_S : S → ℝ := fun t ↦ (1 / (Fintype.card M : ℝ)) * ∑ i : M, X i t * w i
  refine lasso_signedSupport_recovery_irrepresentable_of_uniform_noise
    hS_zero hS_nonzero hlam hSubUnit hIrrep hNoiseUnif ?_ ?_ hMin
  · intro j hjS
    have hc_nonneg : 0 ≤ c :=
      nonneg_of_mul_nonneg_left ((abs_nonneg _).trans (hNoiseUnif j)) hlam
    have h_row_eq :
        ∑ s : S, |∑ t : S, empiricalGram X j t * gramSS⁻¹ t s| =
          ∑ s : S, |crossMat ⟨j, hjS⟩ s| :=
      Finset.sum_congr rfl fun s _ ↦ by
        simp only [crossMat, Matrix.mul_apply, submatrix_apply]
    have h_row_le :
        ∑ s : S, |∑ t : S, empiricalGram X j t * gramSS⁻¹ t s| ≤
          (open scoped Matrix.Norms.Operator in ‖crossMat‖) :=
      h_row_eq.trans_le (sum_abs_row_le_linfty_opNorm crossMat ⟨j, hjS⟩)
    calc c * (1 + ∑ s : S, |∑ t : S, empiricalGram X j t * gramSS⁻¹ t s|)
        ≤ c * (1 + (open scoped Matrix.Norms.Operator in ‖crossMat‖)) := by
          gcongr
      _ < ρ := hc
  · intro s
    have h_sum_le :
        ∑ t : S, |gramSS⁻¹ s t| * (|wCorr_S t| + lam) ≤
          (∑ t : S, |gramSS⁻¹ s t|) * (‖wCorr_S‖ + lam) := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun t _ ↦ ?_
      have ht_le : |wCorr_S t| ≤ ‖wCorr_S‖ := by
        simpa only [Real.norm_eq_abs] using norm_le_pi_norm wCorr_S t
      exact mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
    have h_inv_le : ∑ t : S, |gramSS⁻¹ s t| ≤
        (open scoped Matrix.Norms.Operator in ‖gramSS⁻¹‖) :=
      sum_abs_row_le_linfty_opNorm gramSS⁻¹ s
    have h_rhs_nonneg : 0 ≤ ‖wCorr_S‖ + lam := add_nonneg (norm_nonneg _) hlam.le
    calc ∑ t : S, |gramSS⁻¹ s t| * (|wCorr_S t| + lam)
        ≤ (∑ t : S, |gramSS⁻¹ s t|) * (‖wCorr_S‖ + lam) := h_sum_le
      _ ≤ (open scoped Matrix.Norms.Operator in ‖gramSS⁻¹‖) * (‖wCorr_S‖ + lam) :=
          mul_le_mul_of_nonneg_right h_inv_le h_rhs_nonneg
      _ < |θStar s| := hBetaMin s

end PrimalDualWitnessRecovery

end Matrix

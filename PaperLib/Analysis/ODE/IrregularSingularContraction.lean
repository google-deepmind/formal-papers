module

public import PaperLib.Analysis.ODE.IrregularSingularSector

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Weighted Banach Contraction for Rank-One Irregular-Singular ODEs

Weighted Banach contraction infrastructure for rank-one irregular-singular second-order complex
ordinary differential equations at $z = \infty$:
$$
  w''(z) - \lambda^2 w(z) = F\bigl(z^{-1}, w(z), w'(z)\bigr),
  \qquad \lambda = i.
$$
Building on the admissible superlinear perturbation algebra, formal partial sums, open truncated
Stokes cones, and sectorial Volterra operators of
`PaperLib.Analysis.ODE.IrregularSingularSector`, this module establishes uniform decay
estimates for formal partial sums and their differences, constructs the diagonalized first-order
Volterra right-hand side `ODE.diagRHS` at truncation order $N$, and proves existence and
uniqueness of a fixed point in the unit ball of $H^\infty_b(\Omega_M) \times H^\infty_b(\Omega_M)$
for every sufficiently large cone abscissa $M$.

## Main declarations

- `ODE.partialSum_bound_one`, `ODE.partialSum_diff_bound`: uniform $O(|z|^{-1})$ and
  $O(|z|^{-N})$ bounds on truncated formal partial sums and their derivatives.
- `ODE.diagRHS`, `ODE.diagRHS_def`, `ODE.diagRHS_apply`: diagonalized first-order Volterra
  right-hand side at truncation order $N$ for characteristic root $\lambda = i$.
- `ODE.exists_contraction_fixedPoint_at_order`: contraction fixed-point existence and bounded
  uniqueness on `ODE.openIrregularCone` at every truncation order $N \ge 1$.

## References

* Joshua Holroyd, Nalini Joshi, *On the Perturbed Second Painlevé Equation*, arXiv:2209.01523
  (2022) (source licensed under CC BY 4.0).
-/

public section

open Filter Finset Metric Set
open scoped Topology BigOperators Nat NNReal

namespace ODE

/-! ### 1. Uniform Bounds on Formal Partial Sums -/

/-- Uniform $O(|z|^{-1})$ bound on `irregularPartialSum a m` and `irregularPartialSumDeriv a m`
for $|z| \ge 1$. -/
theorem partialSum_bound_one (a : ℕ → ℂ) (m : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ z : ℂ, 1 ≤ ‖z‖ →
      ‖irregularPartialSum a m z‖ ≤ B * ‖z‖⁻¹ ∧
        ‖irregularPartialSumDeriv a m z‖ ≤ B * ‖z‖⁻¹ := by
  let B : ℝ := ∑ n ∈ Finset.Ico 1 m, (1 + (n : ℝ)) * ‖a n‖
  refine ⟨B, Finset.sum_nonneg fun n _ ↦ by positivity, fun z hz ↦ ?_⟩
  have hz_pos : 0 < ‖z‖ := zero_lt_one.trans_le hz
  have hinv_le : ∀ k : ℕ, 1 ≤ k → (‖z‖ ^ k)⁻¹ ≤ ‖z‖⁻¹ := fun k hk ↦
    inv_anti₀ hz_pos (by simpa only [pow_one] using pow_le_pow_right₀ hz hk)
  constructor
  · rw [irregularPartialSum_apply]
    calc ‖∑ n ∈ Finset.Ico 1 m, a n * (z ^ n)⁻¹‖
        ≤ ∑ n ∈ Finset.Ico 1 m, ‖a n * (z ^ n)⁻¹‖ := norm_sum_le _ _
      _ = ∑ n ∈ Finset.Ico 1 m, ‖a n‖ * (‖z‖ ^ n)⁻¹ :=
          sum_congr rfl fun n _ ↦ by rw [norm_mul, norm_inv, norm_pow]
      _ ≤ ∑ n ∈ Finset.Ico 1 m, (1 + (n : ℝ)) * ‖a n‖ * ‖z‖⁻¹ := by
          refine sum_le_sum fun n hn ↦ ?_
          have h1 : ‖a n‖ ≤ (1 + (n : ℝ)) * ‖a n‖ :=
            le_mul_of_one_le_left (norm_nonneg _) (by linarith [Nat.cast_nonneg (α := ℝ) n])
          exact mul_le_mul h1 (hinv_le n (mem_Ico.mp hn).1) (by positivity) (by positivity)
      _ = B * ‖z‖⁻¹ := by rw [← sum_mul]
  · rw [irregularPartialSumDeriv_apply, norm_neg]
    calc ‖∑ n ∈ Finset.Ico 1 m, (n : ℂ) * a n * (z ^ (n + 1))⁻¹‖
        ≤ ∑ n ∈ Finset.Ico 1 m, ‖(n : ℂ) * a n * (z ^ (n + 1))⁻¹‖ := norm_sum_le _ _
      _ = ∑ n ∈ Finset.Ico 1 m, (n : ℝ) * ‖a n‖ * (‖z‖ ^ (n + 1))⁻¹ :=
          sum_congr rfl fun n _ ↦ by
            rw [norm_mul, norm_mul, Complex.norm_natCast, norm_inv, norm_pow]
      _ ≤ ∑ n ∈ Finset.Ico 1 m, (1 + (n : ℝ)) * ‖a n‖ * ‖z‖⁻¹ := by
          refine sum_le_sum fun n _ ↦ ?_
          have h1 : (n : ℝ) * ‖a n‖ ≤ (1 + (n : ℝ)) * ‖a n‖ :=
            mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
          exact mul_le_mul h1 (hinv_le (n + 1) (by omega)) (by positivity) (by positivity)
      _ = B * ‖z‖⁻¹ := by rw [← sum_mul]

/-- Uniform difference bound between formal partial sums of orders $N \le m$ for $|z| \ge 1$. -/
theorem partialSum_diff_bound (a : ℕ → ℂ) {N m : ℕ} (hNm : N ≤ m) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℂ, 1 ≤ ‖z‖ →
      ‖irregularPartialSum a m z - irregularPartialSum a N z‖ ≤ C * (‖z‖ ^ N)⁻¹ ∧
        ‖irregularPartialSumDeriv a m z - irregularPartialSumDeriv a N z‖ ≤
          C * (‖z‖ ^ (N + 1))⁻¹ := by
  let C : ℝ := ∑ n ∈ Finset.Ico N m, (1 + (n : ℝ)) * ‖a n‖
  refine ⟨C, Finset.sum_nonneg fun n _ ↦ by positivity, fun z hz ↦ ?_⟩
  have hz_pos : 0 < ‖z‖ := zero_lt_one.trans_le hz
  rcases eq_or_lt_of_le (Nat.zero_le N) with rfl | hN_pos
  · rcases m with _ | m'
    · dsimp only [C]
      simp only [Finset.Ico_self, Finset.sum_empty, sub_self, norm_zero, zero_mul, le_refl,
        and_self]
    · simp only [irregularPartialSum_zero, irregularPartialSumDeriv_zero, sub_zero, pow_zero,
        inv_one, mul_one, zero_add, pow_one]
      have hsub : Finset.Ico 1 (m' + 1) ⊆ Finset.Ico 0 (m' + 1) :=
        Ico_subset_Ico_left (Nat.zero_le 1)
      have h1 : ∀ n ∈ Finset.Ico 1 (m' + 1), (‖z‖ ^ n)⁻¹ ≤ 1 := fun n _ ↦
        inv_le_one_of_one_le₀ (one_le_pow₀ hz)
      have h2 : ∀ n ∈ Finset.Ico 1 (m' + 1), (‖z‖ ^ (n + 1))⁻¹ ≤ ‖z‖⁻¹ := fun n _ ↦
        inv_anti₀ hz_pos
          (by simpa only [pow_one] using pow_le_pow_right₀ hz (by omega : 1 ≤ n + 1))
      constructor
      · rw [irregularPartialSum_apply]
        calc ‖∑ n ∈ Finset.Ico 1 (m' + 1), a n * (z ^ n)⁻¹‖
            ≤ ∑ n ∈ Finset.Ico 1 (m' + 1), ‖a n‖ * (‖z‖ ^ n)⁻¹ :=
              (norm_sum_le _ _).trans_eq (sum_congr rfl fun n _ ↦ by
                rw [norm_mul, norm_inv, norm_pow])
          _ ≤ ∑ n ∈ Finset.Ico 1 (m' + 1), (1 + (n : ℝ)) * ‖a n‖ :=
              sum_le_sum fun n hn ↦ by
                have hle : ‖a n‖ * (‖z‖ ^ n)⁻¹ ≤ ‖a n‖ * 1 :=
                  mul_le_mul_of_nonneg_left (h1 n hn) (norm_nonneg _)
                linarith [mul_le_mul_of_nonneg_right
                  (show (1 : ℝ) ≤ 1 + n by linarith [Nat.cast_nonneg (α := ℝ) n])
                  (norm_nonneg (a n))]
          _ ≤ C := sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
      · rw [irregularPartialSumDeriv_apply, norm_neg]
        calc ‖∑ n ∈ Finset.Ico 1 (m' + 1), (n : ℂ) * a n * (z ^ (n + 1))⁻¹‖
            ≤ ∑ n ∈ Finset.Ico 1 (m' + 1), (n : ℝ) * ‖a n‖ * (‖z‖ ^ (n + 1))⁻¹ :=
              (norm_sum_le _ _).trans_eq (sum_congr rfl fun n _ ↦ by
                rw [norm_mul, norm_mul, Complex.norm_natCast, norm_inv, norm_pow])
          _ ≤ ∑ n ∈ Finset.Ico 1 (m' + 1), (1 + (n : ℝ)) * ‖a n‖ * ‖z‖⁻¹ :=
              sum_le_sum fun n hn ↦
                mul_le_mul (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
                  (h2 n hn) (by positivity) (by positivity)
          _ ≤ ∑ n ∈ Finset.Ico 0 (m' + 1), (1 + (n : ℝ)) * ‖a n‖ * ‖z‖⁻¹ :=
              sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
          _ = C * ‖z‖⁻¹ := by rw [← sum_mul]
  · have hN1 : 1 ≤ N := hN_pos
    have hsplit : ∀ f : ℕ → ℂ,
        (∑ n ∈ Finset.Ico 1 m, f n) - (∑ n ∈ Finset.Ico 1 N, f n) =
          ∑ n ∈ Finset.Ico N m, f n := fun f ↦ by
      rw [← sum_Ico_consecutive f hN1 hNm, add_sub_cancel_left]
    constructor
    · rw [irregularPartialSum_apply, irregularPartialSum_apply, hsplit]
      calc ‖∑ n ∈ Finset.Ico N m, a n * (z ^ n)⁻¹‖
          ≤ ∑ n ∈ Finset.Ico N m, ‖a n‖ * (‖z‖ ^ n)⁻¹ :=
            (norm_sum_le _ _).trans_eq (sum_congr rfl fun n _ ↦ by
              rw [norm_mul, norm_inv, norm_pow])
        _ ≤ ∑ n ∈ Finset.Ico N m, (1 + (n : ℝ)) * ‖a n‖ * (‖z‖ ^ N)⁻¹ := by
            refine sum_le_sum fun n hn ↦ ?_
            have hle : (‖z‖ ^ n)⁻¹ ≤ (‖z‖ ^ N)⁻¹ :=
              inv_anti₀ (pow_pos hz_pos N) (pow_le_pow_right₀ hz (mem_Ico.mp hn).1)
            exact mul_le_mul (le_mul_of_one_le_left (norm_nonneg _)
              (by linarith [Nat.cast_nonneg (α := ℝ) n])) hle (by positivity) (by positivity)
        _ = C * (‖z‖ ^ N)⁻¹ := by rw [← sum_mul]
    · rw [irregularPartialSumDeriv_apply, irregularPartialSumDeriv_apply,
        neg_sub_neg, ← neg_sub, norm_neg, hsplit]
      calc ‖∑ n ∈ Finset.Ico N m, (n : ℂ) * a n * (z ^ (n + 1))⁻¹‖
          ≤ ∑ n ∈ Finset.Ico N m, (n : ℝ) * ‖a n‖ * (‖z‖ ^ (n + 1))⁻¹ :=
            (norm_sum_le _ _).trans_eq (sum_congr rfl fun n _ ↦ by
              rw [norm_mul, norm_mul, Complex.norm_natCast, norm_inv, norm_pow])
        _ ≤ ∑ n ∈ Finset.Ico N m, (1 + (n : ℝ)) * ‖a n‖ * (‖z‖ ^ (N + 1))⁻¹ := by
            refine sum_le_sum fun n hn ↦ ?_
            have hle : (‖z‖ ^ (n + 1))⁻¹ ≤ (‖z‖ ^ (N + 1))⁻¹ :=
              inv_anti₀ (pow_pos hz_pos (N + 1))
                (pow_le_pow_right₀ hz (Nat.add_le_add_right (mem_Ico.mp hn).1 1))
            exact mul_le_mul (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
              hle (by positivity) (by positivity)
        _ = C * (‖z‖ ^ (N + 1))⁻¹ := by rw [← sum_mul]

/-! ### 2. Diagonalized Right-Hand Side and Weighted Banach Contraction -/

/-- Diagonalized first-order right-hand side $H_+(z, q_1, q_2)$ at truncation order $N$ for the
characteristic root $\lambda = i$. -/
noncomputable def diagRHS (F : ℂ × ℂ × ℂ → ℂ) (a : ℕ → ℂ) (N : ℕ)
    (q₁ q₂ : ℂ → ℂ) (z : ℂ) : ℂ :=
  -Complex.I * (F (z⁻¹,
    irregularPartialSum a (N + 2) z + ((z ^ N)⁻¹ * q₁ z + (z ^ N)⁻¹ * q₂ z) / 2,
    irregularPartialSumDeriv a (N + 2) z +
      Complex.I * ((z ^ N)⁻¹ * q₁ z - (z ^ N)⁻¹ * q₂ z) / 2) -
    (irregularPartialSumDeriv2 a (N + 2) z + irregularPartialSum a (N + 2) z))

/-- Unapplied formula for `diagRHS`. -/
theorem diagRHS_def (F : ℂ × ℂ × ℂ → ℂ) (a : ℕ → ℂ) (N : ℕ) (q₁ q₂ : ℂ → ℂ) :
    diagRHS F a N q₁ q₂ = fun z ↦
      -Complex.I * (F (z⁻¹,
        irregularPartialSum a (N + 2) z + ((z ^ N)⁻¹ * q₁ z + (z ^ N)⁻¹ * q₂ z) / 2,
        irregularPartialSumDeriv a (N + 2) z +
          Complex.I * ((z ^ N)⁻¹ * q₁ z - (z ^ N)⁻¹ * q₂ z) / 2) -
        (irregularPartialSumDeriv2 a (N + 2) z + irregularPartialSum a (N + 2) z)) := by rfl

/-- Pointwise evaluation formula for `diagRHS`. -/
@[simp, grind =]
theorem diagRHS_apply (F : ℂ × ℂ × ℂ → ℂ) (a : ℕ → ℂ) (N : ℕ) (q₁ q₂ : ℂ → ℂ) (z : ℂ) :
    diagRHS F a N q₁ q₂ z =
      -Complex.I * (F (z⁻¹,
        irregularPartialSum a (N + 2) z + ((z ^ N)⁻¹ * q₁ z + (z ^ N)⁻¹ * q₂ z) / 2,
        irregularPartialSumDeriv a (N + 2) z +
          Complex.I * ((z ^ N)⁻¹ * q₁ z - (z ^ N)⁻¹ * q₂ z) / 2) -
        (irregularPartialSumDeriv2 a (N + 2) z + irregularPartialSum a (N + 2) z)) := by rfl

private lemma diagonal_H_eval_setup {F : ℂ × ℂ × ℂ → ℂ}
    {ρ₀ C_F : ℝ} (hρ₀ : 0 < ρ₀) (hCF : 0 ≤ C_F)
    (hF_hol : ∀ U : Set ℂ, IsOpen U → ∀ u w₀ w₁ : ℂ → ℂ,
      DifferentiableOn ℂ u U → DifferentiableOn ℂ w₀ U → DifferentiableOn ℂ w₁ U →
      (∀ z ∈ U, ‖u z‖ < ρ₀ ∧ ‖w₀ z‖ < ρ₀ ∧ ‖w₁ z‖ < ρ₀) →
      DifferentiableOn ℂ (fun z ↦ F (u z, w₀ z, w₁ z)) U)
    (hF_lip : ∀ u w₀ y₀ w₁ y₁ : ℂ,
      ‖u‖ ≤ ρ₀ / 2 → ‖w₀‖ ≤ ρ₀ / 2 → ‖y₀‖ ≤ ρ₀ / 2 →
      ‖w₁‖ ≤ ρ₀ / 2 → ‖y₁‖ ≤ ρ₀ / 2 →
      ‖F (u, w₀, w₁) - F (u, y₀, y₁)‖ ≤
        C_F * (‖u‖ + max ‖w₀‖ ‖y₀‖ + max ‖w₁‖ ‖y₁‖) * (‖w₀ - y₀‖ + ‖w₁ - y₁‖))
    {a : ℕ → ℂ} {φ_m η M : ℝ} (hM1 : 1 ≤ M)
    {N : ℕ} (hN : 1 ≤ N) {B_S : ℝ} (hBS0 : 0 ≤ B_S)
    (hBS : ∀ z : ℂ, 1 ≤ ‖z‖ →
      ‖irregularPartialSum a (N + 2) z‖ ≤ B_S * ‖z‖⁻¹ ∧
        ‖irregularPartialSumDeriv a (N + 2) z‖ ≤ B_S * ‖z‖⁻¹)
    {R_m K_m : ℝ} (hKm : 0 ≤ K_m)
    (hRm : ∀ z : ℂ, R_m ≤ ‖z‖ →
      ‖irregularPartialSumDeriv2 a (N + 2) z - Complex.I ^ 2 * irregularPartialSum a (N + 2) z -
        F (z⁻¹, irregularPartialSum a (N + 2) z, irregularPartialSumDeriv a (N + 2) z)‖ ≤
        K_m * (‖z‖ ^ (N + 2))⁻¹)
    (hMR : R_m ≤ M) (hMρ : (B_S + 2) / M < ρ₀ / 2) :
    let Ω := openIrregularCone φ_m η M
    let L₀ : ℝ := 2 * C_F * (2 * B_S + 3)
    (∀ q₁ q₂ : ℂ → ℂ, DifferentiableOn ℂ q₁ Ω → DifferentiableOn ℂ q₂ Ω →
      (∀ z ∈ Ω, ‖q₁ z‖ ≤ 1) → (∀ z ∈ Ω, ‖q₂ z‖ ≤ 1) →
      DifferentiableOn ℂ (diagRHS F a N q₁ q₂) Ω) ∧
    (∀ q₁ q₂ p₁ p₂ : ℂ → ℂ, ∀ D : ℝ, 0 ≤ D →
      (∀ z ∈ Ω, ‖q₁ z‖ ≤ 1) → (∀ z ∈ Ω, ‖q₂ z‖ ≤ 1) →
      (∀ z ∈ Ω, ‖p₁ z‖ ≤ 1) → (∀ z ∈ Ω, ‖p₂ z‖ ≤ 1) →
      (∀ z ∈ Ω, ‖q₁ z - p₁ z‖ ≤ D ∧ ‖q₂ z - p₂ z‖ ≤ D) →
      ∀ z ∈ Ω, ‖diagRHS F a N q₁ q₂ z - diagRHS F a N p₁ p₂ z‖ ≤
        (L₀ / M * D) * (‖z‖ ^ N)⁻¹) ∧
    (∀ q₁ q₂ : ℂ → ℂ, (∀ z ∈ Ω, ‖q₁ z‖ ≤ 1) → (∀ z ∈ Ω, ‖q₂ z‖ ≤ 1) →
      ∀ z ∈ Ω, ‖diagRHS F a N q₁ q₂ z‖ ≤
        (L₀ / M + K_m / M ^ 2) * (‖z‖ ^ N)⁻¹) := by
  intro Ω L₀
  have hM_pos : 0 < M := zero_lt_one.trans_le hM1
  have hΩ_open : IsOpen Ω := isOpen_openIrregularCone φ_m η M
  have hmem_norm : ∀ z ∈ Ω, M ≤ ‖z‖ := fun z hz ↦
    norm_ge_of_mem_irregularCone (openIrregularCone_subset_irregularCone _ _ _ hz)
  have hmem_ne : ∀ z ∈ Ω, z ≠ 0 := fun z hz ↦
    norm_pos_iff.mp (hM_pos.trans_le (hmem_norm z hz))
  have hmem_ge1 : ∀ z ∈ Ω, 1 ≤ ‖z‖ := fun z hz ↦ hM1.trans (hmem_norm z hz)
  have hinv_le_M : ∀ z ∈ Ω, ‖z‖⁻¹ ≤ M⁻¹ := fun z hz ↦ inv_anti₀ hM_pos (hmem_norm z hz)
  have hinvN_le_inv : ∀ z ∈ Ω, (‖z‖ ^ N)⁻¹ ≤ ‖z‖⁻¹ := fun z hz ↦
    inv_anti₀ (zero_lt_one.trans_le (hmem_ge1 z hz))
      (by simpa only [pow_one] using pow_le_pow_right₀ (hmem_ge1 z hz) hN)
  have hhalf_le_ρ : ρ₀ / 2 < ρ₀ := by linarith
  have harg_bounds : ∀ q₁ q₂ : ℂ → ℂ, (∀ z ∈ Ω, ‖q₁ z‖ ≤ 1) → (∀ z ∈ Ω, ‖q₂ z‖ ≤ 1) →
      ∀ z ∈ Ω, ‖z⁻¹‖ ≤ 1 / M ∧
        ‖irregularPartialSum a (N + 2) z +
            ((z ^ N)⁻¹ * q₁ z + (z ^ N)⁻¹ * q₂ z) / 2‖ ≤
          (B_S + 1) / M ∧
        ‖irregularPartialSumDeriv a (N + 2) z +
            Complex.I * ((z ^ N)⁻¹ * q₁ z - (z ^ N)⁻¹ * q₂ z) / 2‖ ≤
          (B_S + 1) / M := by
    intro q₁ q₂ hq₁ hq₂ z hz
    have hge1 := hmem_ge1 z hz
    have hinvM := hinv_le_M z hz
    have hinvN := hinvN_le_inv z hz
    have hS_bd := hBS z hge1
    have hr₁ : ‖(z ^ N)⁻¹ * q₁ z‖ ≤ ‖z‖⁻¹ := by
      rw [norm_mul, norm_inv, norm_pow]
      exact (mul_le_of_le_one_right (by positivity) (hq₁ z hz)).trans hinvN
    have hr₂ : ‖(z ^ N)⁻¹ * q₂ z‖ ≤ ‖z‖⁻¹ := by
      rw [norm_mul, norm_inv, norm_pow]
      exact (mul_le_of_le_one_right (by positivity) (hq₂ z hz)).trans hinvN
    refine ⟨by rw [norm_inv, one_div]; exact hinvM, ?_, ?_⟩
    · calc ‖irregularPartialSum a (N + 2) z + ((z ^ N)⁻¹ * q₁ z + (z ^ N)⁻¹ * q₂ z) / 2‖
          ≤ ‖irregularPartialSum a (N + 2) z‖ +
              ‖((z ^ N)⁻¹ * q₁ z + (z ^ N)⁻¹ * q₂ z) / 2‖ := norm_add_le _ _
        _ ≤ B_S * ‖z‖⁻¹ + (‖(z ^ N)⁻¹ * q₁ z‖ + ‖(z ^ N)⁻¹ * q₂ z‖) / 2 := by
            rw [norm_div, show ‖(2 : ℂ)‖ = 2 by norm_num]
            exact add_le_add hS_bd.1
              (div_le_div_of_nonneg_right (norm_add_le _ _) (by norm_num))
        _ ≤ B_S * ‖z‖⁻¹ + ‖z‖⁻¹ := by linarith
        _ = (B_S + 1) * ‖z‖⁻¹ := by ring
        _ ≤ (B_S + 1) * M⁻¹ := mul_le_mul_of_nonneg_left hinvM (by linarith)
        _ = (B_S + 1) / M := by rw [div_eq_mul_inv]
    · calc ‖irregularPartialSumDeriv a (N + 2) z +
              Complex.I * ((z ^ N)⁻¹ * q₁ z - (z ^ N)⁻¹ * q₂ z) / 2‖
          ≤ ‖irregularPartialSumDeriv a (N + 2) z‖ +
              ‖Complex.I * ((z ^ N)⁻¹ * q₁ z - (z ^ N)⁻¹ * q₂ z) / 2‖ := norm_add_le _ _
        _ ≤ B_S * ‖z‖⁻¹ + (‖(z ^ N)⁻¹ * q₁ z‖ + ‖(z ^ N)⁻¹ * q₂ z‖) / 2 := by
            rw [norm_div, norm_mul, Complex.norm_I, one_mul, show ‖(2 : ℂ)‖ = 2 by norm_num]
            exact add_le_add hS_bd.2
              (div_le_div_of_nonneg_right (norm_sub_le _ _) (by norm_num))
        _ ≤ B_S * ‖z‖⁻¹ + ‖z‖⁻¹ := by linarith
        _ = (B_S + 1) * ‖z‖⁻¹ := by ring
        _ ≤ (B_S + 1) * M⁻¹ := mul_le_mul_of_nonneg_left hinvM (by linarith)
        _ = (B_S + 1) / M := by rw [div_eq_mul_inv]
  have h1_M_le : 1 / M ≤ ρ₀ / 2 :=
    (div_le_div_of_nonneg_right (by linarith) hM_pos.le).trans hMρ.le
  have hBS1_le : (B_S + 1) / M ≤ ρ₀ / 2 :=
    (div_le_div_of_nonneg_right (by linarith) hM_pos.le).trans hMρ.le
  have hS_hol : DifferentiableOn ℂ (irregularPartialSum a (N + 2)) Ω := fun z hz ↦
    (hasDerivAt_irregularPartialSum (hmem_ne z hz) a
      (N + 2)).differentiableAt.differentiableWithinAt
  have hS₁_hol : DifferentiableOn ℂ (irregularPartialSumDeriv a (N + 2)) Ω := fun z hz ↦
    (hasDerivAt_irregularPartialSumDeriv (hmem_ne z hz) a
      (N + 2)).differentiableAt.differentiableWithinAt
  have hS₂_hol : DifferentiableOn ℂ (irregularPartialSumDeriv2 a (N + 2)) Ω := by
    rw [irregularPartialSumDeriv2_def a (N + 2)]
    refine DifferentiableOn.fun_sum fun n _ ↦ (differentiableOn_const _).mul
      ((differentiableOn_id.pow (n + 2)).inv fun z hz ↦ pow_ne_zero _ (hmem_ne z hz))
  have hlip_part : ∀ q₁ q₂ p₁ p₂ : ℂ → ℂ, ∀ D : ℝ, 0 ≤ D →
      (∀ z ∈ Ω, ‖q₁ z‖ ≤ 1) → (∀ z ∈ Ω, ‖q₂ z‖ ≤ 1) →
      (∀ z ∈ Ω, ‖p₁ z‖ ≤ 1) → (∀ z ∈ Ω, ‖p₂ z‖ ≤ 1) →
      (∀ z ∈ Ω, ‖q₁ z - p₁ z‖ ≤ D ∧ ‖q₂ z - p₂ z‖ ≤ D) →
      ∀ z ∈ Ω, ‖diagRHS F a N q₁ q₂ z - diagRHS F a N p₁ p₂ z‖ ≤
        (L₀ / M * D) * (‖z‖ ^ N)⁻¹ := by
    intro q₁ q₂ p₁ p₂ D _ hq₁ hq₂ hp₁ hp₂ hdiff z hz
    obtain ⟨hu_q, hw0_q, hw1_q⟩ := harg_bounds q₁ q₂ hq₁ hq₂ z hz
    obtain ⟨_, hw0_p, hw1_p⟩ := harg_bounds p₁ p₂ hp₁ hp₂ z hz
    have hsub_eq : diagRHS F a N q₁ q₂ z - diagRHS F a N p₁ p₂ z = -Complex.I *
        (F (z⁻¹, irregularPartialSum a (N + 2) z +
            ((z ^ N)⁻¹ * q₁ z + (z ^ N)⁻¹ * q₂ z) / 2,
          irregularPartialSumDeriv a (N + 2) z +
            Complex.I * ((z ^ N)⁻¹ * q₁ z - (z ^ N)⁻¹ * q₂ z) / 2) -
        F (z⁻¹, irregularPartialSum a (N + 2) z +
            ((z ^ N)⁻¹ * p₁ z + (z ^ N)⁻¹ * p₂ z) / 2,
          irregularPartialSumDeriv a (N + 2) z +
            Complex.I * ((z ^ N)⁻¹ * p₁ z - (z ^ N)⁻¹ * p₂ z) / 2)) := by
      dsimp only [diagRHS]; ring
    rw [hsub_eq, norm_mul, norm_neg, Complex.norm_I, one_mul]
    have hl := hF_lip z⁻¹
      (irregularPartialSum a (N + 2) z + ((z ^ N)⁻¹ * q₁ z + (z ^ N)⁻¹ * q₂ z) / 2)
      (irregularPartialSum a (N + 2) z + ((z ^ N)⁻¹ * p₁ z + (z ^ N)⁻¹ * p₂ z) / 2)
      (irregularPartialSumDeriv a (N + 2) z +
        Complex.I * ((z ^ N)⁻¹ * q₁ z - (z ^ N)⁻¹ * q₂ z) / 2)
      (irregularPartialSumDeriv a (N + 2) z +
        Complex.I * ((z ^ N)⁻¹ * p₁ z - (z ^ N)⁻¹ * p₂ z) / 2)
      (hu_q.trans h1_M_le) (hw0_q.trans hBS1_le) (hw0_p.trans hBS1_le)
      (hw1_q.trans hBS1_le) (hw1_p.trans hBS1_le)
    have hfac1 : ‖z⁻¹‖ +
        max ‖irregularPartialSum a (N + 2) z +
              ((z ^ N)⁻¹ * q₁ z + (z ^ N)⁻¹ * q₂ z) / 2‖
          ‖irregularPartialSum a (N + 2) z +
              ((z ^ N)⁻¹ * p₁ z + (z ^ N)⁻¹ * p₂ z) / 2‖ +
        max ‖irregularPartialSumDeriv a (N + 2) z +
              Complex.I * ((z ^ N)⁻¹ * q₁ z - (z ^ N)⁻¹ * q₂ z) / 2‖
          ‖irregularPartialSumDeriv a (N + 2) z +
              Complex.I * ((z ^ N)⁻¹ * p₁ z - (z ^ N)⁻¹ * p₂ z) / 2‖ ≤
        (2 * B_S + 3) / M := by
      have hm1 := max_le hw0_q hw0_p
      have hm2 := max_le hw1_q hw1_p
      linarith [show 1 / M + (B_S + 1) / M + (B_S + 1) / M = (2 * B_S + 3) / M by ring]
    have hdif0 : ‖(irregularPartialSum a (N + 2) z +
          ((z ^ N)⁻¹ * q₁ z + (z ^ N)⁻¹ * q₂ z) / 2) -
        (irregularPartialSum a (N + 2) z +
          ((z ^ N)⁻¹ * p₁ z + (z ^ N)⁻¹ * p₂ z) / 2)‖ ≤ D * (‖z‖ ^ N)⁻¹ := by
      rw [show (irregularPartialSum a (N + 2) z +
            ((z ^ N)⁻¹ * q₁ z + (z ^ N)⁻¹ * q₂ z) / 2) -
          (irregularPartialSum a (N + 2) z +
            ((z ^ N)⁻¹ * p₁ z + (z ^ N)⁻¹ * p₂ z) / 2) =
          (z ^ N)⁻¹ * ((q₁ z - p₁ z) + (q₂ z - p₂ z)) / 2 by ring,
        norm_div, norm_mul, norm_inv, norm_pow, show ‖(2 : ℂ)‖ = 2 by norm_num]
      have hsum : ‖(q₁ z - p₁ z) + (q₂ z - p₂ z)‖ ≤ 2 * D :=
        (norm_add_le _ _).trans (by linarith [(hdiff z hz).1, (hdiff z hz).2])
      calc (‖z‖ ^ N)⁻¹ * ‖(q₁ z - p₁ z) + (q₂ z - p₂ z)‖ / 2
          ≤ (‖z‖ ^ N)⁻¹ * (2 * D) / 2 :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsum (by positivity))
              (by norm_num)
        _ = D * (‖z‖ ^ N)⁻¹ := by ring
    have hdif1 : ‖(irregularPartialSumDeriv a (N + 2) z +
          Complex.I * ((z ^ N)⁻¹ * q₁ z - (z ^ N)⁻¹ * q₂ z) / 2) -
        (irregularPartialSumDeriv a (N + 2) z +
          Complex.I * ((z ^ N)⁻¹ * p₁ z - (z ^ N)⁻¹ * p₂ z) / 2)‖ ≤ D * (‖z‖ ^ N)⁻¹ := by
      rw [show (irregularPartialSumDeriv a (N + 2) z +
            Complex.I * ((z ^ N)⁻¹ * q₁ z - (z ^ N)⁻¹ * q₂ z) / 2) -
          (irregularPartialSumDeriv a (N + 2) z +
            Complex.I * ((z ^ N)⁻¹ * p₁ z - (z ^ N)⁻¹ * p₂ z) / 2) =
          Complex.I * (z ^ N)⁻¹ * ((q₁ z - p₁ z) - (q₂ z - p₂ z)) / 2 by ring,
        norm_div, norm_mul, norm_mul, Complex.norm_I, one_mul, norm_inv, norm_pow,
        show ‖(2 : ℂ)‖ = 2 by norm_num]
      have hsum : ‖(q₁ z - p₁ z) - (q₂ z - p₂ z)‖ ≤ 2 * D :=
        (norm_sub_le _ _).trans (by linarith [(hdiff z hz).1, (hdiff z hz).2])
      calc (‖z‖ ^ N)⁻¹ * ‖(q₁ z - p₁ z) - (q₂ z - p₂ z)‖ / 2
          ≤ (‖z‖ ^ N)⁻¹ * (2 * D) / 2 :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsum (by positivity))
              (by norm_num)
        _ = D * (‖z‖ ^ N)⁻¹ := by ring
    refine hl.trans ?_
    calc C_F * (‖z⁻¹‖ + _ + _) * (_ + _)
        ≤ C_F * ((2 * B_S + 3) / M) * (D * (‖z‖ ^ N)⁻¹ + D * (‖z‖ ^ N)⁻¹) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hfac1 hCF) (add_le_add hdif0 hdif1)
            (by positivity) (by positivity)
      _ = (L₀ / M * D) * (‖z‖ ^ N)⁻¹ := by dsimp only [L₀]; ring
  refine ⟨?_, hlip_part, ?_⟩
  · intro q₁ q₂ hq₁_d hq₂_d hq₁_b hq₂_b
    have hinvN_d : DifferentiableOn ℂ (fun z : ℂ ↦ (z ^ N)⁻¹) Ω :=
      (differentiableOn_id.pow N).inv fun z hz ↦ pow_ne_zero N (hmem_ne z hz)
    have hr₁_d := hinvN_d.mul hq₁_d
    have hr₂_d := hinvN_d.mul hq₂_d
    have hu_d : DifferentiableOn ℂ (fun z : ℂ ↦ z⁻¹) Ω :=
      differentiableOn_id.inv fun z hz ↦ hmem_ne z hz
    have hw0_d := hS_hol.add ((hr₁_d.add hr₂_d).div_const 2)
    have hw1_d :=
      hS₁_hol.add (((differentiableOn_const Complex.I).mul (hr₁_d.sub hr₂_d)).div_const 2)
    have hF_d := hF_hol Ω hΩ_open _ _ _ hu_d hw0_d hw1_d fun z hz ↦ by
      obtain ⟨hu, hw0, hw1⟩ := harg_bounds q₁ q₂ hq₁_b hq₂_b z hz
      exact ⟨(hu.trans h1_M_le).trans_lt hhalf_le_ρ,
        (hw0.trans hBS1_le).trans_lt hhalf_le_ρ, (hw1.trans hBS1_le).trans_lt hhalf_le_ρ⟩
    exact (differentiableOn_const (-Complex.I)).mul (hF_d.sub (hS₂_hol.add hS_hol))
  · intro q₁ q₂ hq₁ hq₂ z hz
    have hdiff0 := hlip_part q₁ q₂ (fun _ ↦ 0) (fun _ ↦ 0) 1 zero_le_one hq₁ hq₂
      (fun _ _ ↦ by rw [norm_zero]; exact zero_le_one)
      (fun _ _ ↦ by rw [norm_zero]; exact zero_le_one)
      (fun w hw ↦ ⟨by simpa using hq₁ w hw, by simpa using hq₂ w hw⟩) z hz
    have hH0 : ‖diagRHS F a N (fun _ ↦ 0) (fun _ ↦ 0) z‖ ≤ (K_m / M ^ 2) * (‖z‖ ^ N)⁻¹ := by
      have h0_eq : diagRHS F a N (fun _ ↦ 0) (fun _ ↦ 0) z =
          Complex.I * (irregularPartialSumDeriv2 a (N + 2) z -
            Complex.I ^ 2 * irregularPartialSum a (N + 2) z -
            F (z⁻¹, irregularPartialSum a (N + 2) z,
              irregularPartialSumDeriv a (N + 2) z)) := by
        dsimp only [diagRHS]
        simp only [mul_zero, add_zero, sub_zero, zero_div, Complex.I_sq]
        ring
      rw [h0_eq, norm_mul, Complex.norm_I, one_mul]
      have hres := hRm z (hMR.trans (hmem_norm z hz))
      have hpow_le : (‖z‖ ^ (N + 2))⁻¹ ≤ (M ^ 2)⁻¹ * (‖z‖ ^ N)⁻¹ := by
        rw [pow_add, mul_inv_rev]
        exact mul_le_mul_of_nonneg_right
          (inv_anti₀ (pow_pos hM_pos 2) (pow_le_pow_left₀ hM_pos.le (hmem_norm z hz) 2))
          (inv_nonneg.mpr (pow_nonneg (hM_pos.trans_le (hmem_norm z hz)).le N))
      calc ‖irregularPartialSumDeriv2 a (N + 2) z -
              Complex.I ^ 2 * irregularPartialSum a (N + 2) z -
              F (z⁻¹, irregularPartialSum a (N + 2) z,
                irregularPartialSumDeriv a (N + 2) z)‖
          ≤ K_m * (‖z‖ ^ (N + 2))⁻¹ := hres
        _ ≤ K_m * ((M ^ 2)⁻¹ * (‖z‖ ^ N)⁻¹) := mul_le_mul_of_nonneg_left hpow_le hKm
        _ = (K_m / M ^ 2) * (‖z‖ ^ N)⁻¹ := by rw [div_eq_mul_inv]; ring
    calc ‖diagRHS F a N q₁ q₂ z‖
        ≤ ‖diagRHS F a N (fun _ ↦ 0) (fun _ ↦ 0) z‖ +
            ‖diagRHS F a N q₁ q₂ z - diagRHS F a N (fun _ ↦ 0) (fun _ ↦ 0) z‖ :=
          norm_le_insert' _ _
      _ ≤ (K_m / M ^ 2) * (‖z‖ ^ N)⁻¹ + (L₀ / M * 1) * (‖z‖ ^ N)⁻¹ := add_le_add hH0 hdiff0
      _ = (L₀ / M + K_m / M ^ 2) * (‖z‖ ^ N)⁻¹ := by ring

private lemma contracting_prod_volterra
    {φ_m η ψ_pos ψ_neg M : ℝ} (hη0 : 0 < η) (hη : η < Real.pi / 2) (hM1 : 1 ≤ M)
    (hψp : ψ_pos ∈ ({φ_m - η, φ_m + η} : Set ℝ))
    (hψn : ψ_neg ∈ ({φ_m - η, φ_m + η} : Set ℝ))
    (hνp : 0 < (Complex.I * Complex.exp ((ψ_pos : ℂ) * Complex.I)).re)
    (hνn : 0 < ((-Complex.I) * Complex.exp ((ψ_neg : ℂ) * Complex.I)).re)
    (N : ℕ) (H : (ℂ → ℂ) → (ℂ → ℂ) → ℂ → ℂ) {L K : ℝ} (hL0 : 0 ≤ L) (hK0 : 0 ≤ K)
    (hH_hol : ∀ q₁ q₂ : ℂ → ℂ, DifferentiableOn ℂ q₁ (openIrregularCone φ_m η M) →
      DifferentiableOn ℂ q₂ (openIrregularCone φ_m η M) →
      (∀ z ∈ openIrregularCone φ_m η M, ‖q₁ z‖ ≤ 1) →
      (∀ z ∈ openIrregularCone φ_m η M, ‖q₂ z‖ ≤ 1) →
      DifferentiableOn ℂ (H q₁ q₂) (openIrregularCone φ_m η M))
    (hH_lip : ∀ q₁ q₂ p₁ p₂ : ℂ → ℂ, ∀ D : ℝ, 0 ≤ D →
      (∀ z ∈ openIrregularCone φ_m η M, ‖q₁ z‖ ≤ 1) →
      (∀ z ∈ openIrregularCone φ_m η M, ‖q₂ z‖ ≤ 1) →
      (∀ z ∈ openIrregularCone φ_m η M, ‖p₁ z‖ ≤ 1) →
      (∀ z ∈ openIrregularCone φ_m η M, ‖p₂ z‖ ≤ 1) →
      (∀ z ∈ openIrregularCone φ_m η M, ‖q₁ z - p₁ z‖ ≤ D ∧ ‖q₂ z - p₂ z‖ ≤ D) →
      ∀ z ∈ openIrregularCone φ_m η M,
        ‖H q₁ q₂ z - H p₁ p₂ z‖ ≤ (L * D) * (‖z‖ ^ N)⁻¹)
    (hH_bd : ∀ q₁ q₂ : ℂ → ℂ,
      (∀ z ∈ openIrregularCone φ_m η M, ‖q₁ z‖ ≤ 1) →
      (∀ z ∈ openIrregularCone φ_m η M, ‖q₂ z‖ ≤ 1) →
      ∀ z ∈ openIrregularCone φ_m η M, ‖H q₁ q₂ z‖ ≤ K * (‖z‖ ^ N)⁻¹)
    (hνp_L : (Complex.I * Complex.exp ((ψ_pos : ℂ) * Complex.I)).re⁻¹ *
      (Real.cos η ^ N)⁻¹ * L ≤ 1 / 2)
    (hνn_L : ((-Complex.I) * Complex.exp ((ψ_neg : ℂ) * Complex.I)).re⁻¹ *
      (Real.cos η ^ N)⁻¹ * L ≤ 1 / 2)
    (hνp_K : (Complex.I * Complex.exp ((ψ_pos : ℂ) * Complex.I)).re⁻¹ *
      (Real.cos η ^ N)⁻¹ * K ≤ 1)
    (hνn_K : ((-Complex.I) * Complex.exp ((ψ_neg : ℂ) * Complex.I)).re⁻¹ *
      (Real.cos η ^ N)⁻¹ * K ≤ 1) :
    let Ω := openIrregularCone φ_m η M
    (∃ q₁ q₂ : ℂ → ℂ,
      DifferentiableOn ℂ q₁ Ω ∧ DifferentiableOn ℂ q₂ Ω ∧
      (∀ z ∈ Ω, ‖q₁ z‖ ≤ 1) ∧ (∀ z ∈ Ω, ‖q₂ z‖ ≤ 1) ∧
      (∀ z ∈ Ω, (z ^ N)⁻¹ * q₁ z = sectorVolterraOp Complex.I ψ_pos (H q₁ q₂) z) ∧
      (∀ z ∈ Ω, (z ^ N)⁻¹ * q₂ z =
        sectorVolterraOp (-Complex.I) ψ_neg (fun w ↦ -H q₁ q₂ w) z) ∧
      (∀ z ∈ Ω, HasDerivAt (fun w ↦ (w ^ N)⁻¹ * q₁ w)
        (Complex.I * ((z ^ N)⁻¹ * q₁ z) + H q₁ q₂ z) z) ∧
      (∀ z ∈ Ω, HasDerivAt (fun w ↦ (w ^ N)⁻¹ * q₂ w)
        ((-Complex.I) * ((z ^ N)⁻¹ * q₂ z) - H q₁ q₂ z) z)) ∧
    (∀ a₁ a₂ b₁ b₂ : ℂ → ℂ,
      DifferentiableOn ℂ a₁ Ω → DifferentiableOn ℂ a₂ Ω →
      DifferentiableOn ℂ b₁ Ω → DifferentiableOn ℂ b₂ Ω →
      (∀ z ∈ Ω, ‖a₁ z‖ ≤ 1) → (∀ z ∈ Ω, ‖a₂ z‖ ≤ 1) →
      (∀ z ∈ Ω, ‖b₁ z‖ ≤ 1) → (∀ z ∈ Ω, ‖b₂ z‖ ≤ 1) →
      (∀ z ∈ Ω, (z ^ N)⁻¹ * a₁ z = sectorVolterraOp Complex.I ψ_pos (H a₁ a₂) z) →
      (∀ z ∈ Ω, (z ^ N)⁻¹ * a₂ z =
        sectorVolterraOp (-Complex.I) ψ_neg (fun w ↦ -H a₁ a₂ w) z) →
      (∀ z ∈ Ω, (z ^ N)⁻¹ * b₁ z = sectorVolterraOp Complex.I ψ_pos (H b₁ b₂) z) →
      (∀ z ∈ Ω, (z ^ N)⁻¹ * b₂ z =
        sectorVolterraOp (-Complex.I) ψ_neg (fun w ↦ -H b₁ b₂ w) z) →
      ∀ z ∈ Ω, a₁ z = b₁ z ∧ a₂ z = b₂ z) := by
  classical
  intro Ω
  have hM_pos : 0 < M := zero_lt_one.trans_le hM1
  have hΩ_open : IsOpen Ω := isOpen_openIrregularCone φ_m η M
  have hmem_norm : ∀ z ∈ Ω, M ≤ ‖z‖ := fun z hz ↦
    norm_ge_of_mem_irregularCone (openIrregularCone_subset_irregularCone _ _ _ hz)
  have hmem_ne : ∀ z ∈ Ω, z ≠ 0 := fun z hz ↦
    norm_pos_iff.mp (hM_pos.trans_le (hmem_norm z hz))
  let X := Complex.HInftyBanachAlg Ω × Complex.HInftyBanachAlg Ω
  have _instH : CompleteSpace (Complex.HInftyBanachAlg Ω) :=
    (Complex.isClosed_HInftyBanachAlg hΩ_open).completeSpace_coe
  let Bset : Set X := Metric.closedBall (0 : X) 1
  have hBset_complete : IsComplete Bset := Metric.isClosed_closedBall.isComplete
  have hmem_Bset_iff : ∀ x : X, x ∈ Bset ↔
      (∀ z ∈ Ω, ‖Complex.bcfZeroExtend x.1.val z‖ ≤ 1) ∧
        (∀ z ∈ Ω, ‖Complex.bcfZeroExtend x.2.val z‖ ≤ 1) := fun x ↦ by
    rw [Metric.mem_closedBall, Prod.dist_eq]
    simp only [max_le_iff, Prod.fst_zero, Prod.snd_zero, dist_zero_right]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨fun z _ ↦ (Complex.norm_bcfZeroExtend_le_norm x.1 z).trans h1,
        fun z _ ↦ (Complex.norm_bcfZeroExtend_le_norm x.2 z).trans h2⟩
    · rintro ⟨h1, h2⟩
      change ‖x.1.val‖ ≤ 1 ∧ ‖x.2.val‖ ≤ 1
      refine ⟨(BoundedContinuousFunction.norm_le zero_le_one).mpr fun z ↦ ?_,
        (BoundedContinuousFunction.norm_le zero_le_one).mpr fun z ↦ ?_⟩
      · rw [← Complex.bcfZeroExtend_of_mem _ z.property]
        exact h1 z.val z.property
      · rw [← Complex.bcfZeroExtend_of_mem _ z.property]
        exact h2 z.val z.property
  have hdist_X : ∀ x y : X, ∀ z ∈ Ω,
      ‖Complex.bcfZeroExtend x.1.val z - Complex.bcfZeroExtend y.1.val z‖ ≤ dist x y ∧
        ‖Complex.bcfZeroExtend x.2.val z - Complex.bcfZeroExtend y.2.val z‖ ≤ dist x y :=
    fun x y z hz ↦ by
      rw [Complex.bcfZeroExtend_of_mem _ hz, Complex.bcfZeroExtend_of_mem _ hz,
        Complex.bcfZeroExtend_of_mem _ hz, Complex.bcfZeroExtend_of_mem _ hz]
      have h1 : ‖x.1.val ⟨z, hz⟩ - y.1.val ⟨z, hz⟩‖ ≤ dist x.1 y.1 := by
        rw [← dist_eq_norm]
        exact BoundedContinuousFunction.dist_coe_le_dist (f := x.1.val) (g := y.1.val) ⟨z, hz⟩
      have h2 : ‖x.2.val ⟨z, hz⟩ - y.2.val ⟨z, hz⟩‖ ≤ dist x.2 y.2 := by
        rw [← dist_eq_norm]
        exact BoundedContinuousFunction.dist_coe_le_dist (f := x.2.val) (g := y.2.val) ⟨z, hz⟩
      exact ⟨h1.trans (le_max_left (dist x.1 y.1) (dist x.2 y.2)),
        h2.trans (le_max_right (dist x.1 y.1) (dist x.2 y.2))⟩
  have hT_props : ∀ q₁ q₂ : ℂ → ℂ,
      DifferentiableOn ℂ q₁ Ω → DifferentiableOn ℂ q₂ Ω →
      (∀ z ∈ Ω, ‖q₁ z‖ ≤ 1) → (∀ z ∈ Ω, ‖q₂ z‖ ≤ 1) →
      Complex.IsBoundedHolomorphicOn Ω
          (fun z ↦ z ^ N * sectorVolterraOp Complex.I ψ_pos (H q₁ q₂) z) ∧
        Complex.IsBoundedHolomorphicOn Ω
          (fun z ↦ z ^ N * sectorVolterraOp (-Complex.I) ψ_neg (fun w ↦ -H q₁ q₂ w) z) ∧
        (∀ z ∈ Ω, ‖z ^ N * sectorVolterraOp Complex.I ψ_pos (H q₁ q₂) z‖ ≤ 1) ∧
        (∀ z ∈ Ω,
          ‖z ^ N * sectorVolterraOp (-Complex.I) ψ_neg (fun w ↦ -H q₁ q₂ w) z‖ ≤ 1) := by
    intro q₁ q₂ hq₁_d hq₂_d hq₁_b hq₂_b
    have hHd := hH_hol q₁ q₂ hq₁_d hq₂_d hq₁_b hq₂_b
    have hHbN := hH_bd q₁ q₂ hq₁_b hq₂_b
    have hHb : ∀ z ∈ Ω, ‖H q₁ q₂ z‖ ≤ K := fun z hz ↦
      (hHbN z hz).trans (mul_le_of_le_one_right hK0
        (inv_le_one_of_one_le₀ (one_le_pow₀ (hM1.trans (hmem_norm z hz)))))
    have hneg_d : DifferentiableOn ℂ (fun w ↦ -H q₁ q₂ w) Ω := hHd.fun_neg
    have hneg_bN : ∀ z ∈ Ω, ‖-H q₁ q₂ z‖ ≤ K * (‖z‖ ^ N)⁻¹ := fun z hz ↦ by
      rw [norm_neg]; exact hHbN z hz
    have hneg_b : ∀ z ∈ Ω, ‖-H q₁ q₂ z‖ ≤ K := fun z hz ↦ by
      rw [norm_neg]; exact hHb z hz
    have hbd1 : ∀ z ∈ Ω, ‖z ^ N * sectorVolterraOp Complex.I ψ_pos (H q₁ q₂) z‖ ≤ 1 := by
      intro z hz
      rw [norm_mul, norm_pow]
      have hw := norm_sectorVolterraOp_weighted_le hη0 hη hM_pos hψp hνp hHd hHb N hK0 hHbN hz
      have hposz : 0 < ‖z‖ ^ N := pow_pos (hM_pos.trans_le (hmem_norm z hz)) N
      calc ‖z‖ ^ N * ‖sectorVolterraOp Complex.I ψ_pos (H q₁ q₂) z‖
          ≤ ‖z‖ ^ N * ((Complex.I * Complex.exp ((ψ_pos : ℂ) * Complex.I)).re⁻¹ *
              (Real.cos η ^ N)⁻¹ * K * (‖z‖ ^ N)⁻¹) := mul_le_mul_of_nonneg_left hw hposz.le
        _ = (Complex.I * Complex.exp ((ψ_pos : ℂ) * Complex.I)).re⁻¹ *
              (Real.cos η ^ N)⁻¹ * K := by field_simp [hposz.ne']
        _ ≤ 1 := hνp_K
    have hbd2 : ∀ z ∈ Ω,
        ‖z ^ N * sectorVolterraOp (-Complex.I) ψ_neg (fun w ↦ -H q₁ q₂ w) z‖ ≤ 1 := by
      intro z hz
      rw [norm_mul, norm_pow]
      have hw := norm_sectorVolterraOp_weighted_le hη0 hη hM_pos hψn hνn hneg_d hneg_b N
        hK0 hneg_bN hz
      have hposz : 0 < ‖z‖ ^ N := pow_pos (hM_pos.trans_le (hmem_norm z hz)) N
      calc ‖z‖ ^ N * ‖sectorVolterraOp (-Complex.I) ψ_neg (fun w ↦ -H q₁ q₂ w) z‖
          ≤ ‖z‖ ^ N * (((-Complex.I) * Complex.exp ((ψ_neg : ℂ) * Complex.I)).re⁻¹ *
              (Real.cos η ^ N)⁻¹ * K * (‖z‖ ^ N)⁻¹) := mul_le_mul_of_nonneg_left hw hposz.le
        _ = ((-Complex.I) * Complex.exp ((ψ_neg : ℂ) * Complex.I)).re⁻¹ *
              (Real.cos η ^ N)⁻¹ * K := by field_simp [hposz.ne']
        _ ≤ 1 := hνn_K
    have hd1 : DifferentiableOn ℂ
        (fun z ↦ z ^ N * sectorVolterraOp Complex.I ψ_pos (H q₁ q₂) z) Ω :=
      (differentiableOn_id.pow N).mul fun z hz ↦
        (hasDerivAt_sectorVolterraOp hη0 hη hψp hνp hHd hHb
          hz).differentiableAt.differentiableWithinAt
    have hd2 : DifferentiableOn ℂ
        (fun z ↦ z ^ N * sectorVolterraOp (-Complex.I) ψ_neg (fun w ↦ -H q₁ q₂ w) z) Ω :=
      (differentiableOn_id.pow N).mul fun z hz ↦
        (hasDerivAt_sectorVolterraOp hη0 hη hψn hνn hneg_d
          hneg_b hz).differentiableAt.differentiableWithinAt
    exact ⟨Complex.isBoundedHolomorphicOn_iff.mpr ⟨hd1, 1, zero_le_one, hbd1⟩,
      Complex.isBoundedHolomorphicOn_iff.mpr ⟨hd2, 1, zero_le_one, hbd2⟩, hbd1, hbd2⟩
  let T : X → X := fun x ↦ if hx : x ∈ Bset then
    let h := hT_props (Complex.bcfZeroExtend x.1.val) (Complex.bcfZeroExtend x.2.val)
      (Complex.mem_HInftyBanachAlg_iff.mp x.1.property)
      (Complex.mem_HInftyBanachAlg_iff.mp x.2.property)
      ((hmem_Bset_iff x).mp hx).1 ((hmem_Bset_iff x).mp hx).2
    (Complex.toHInftyBanachAlg h.1, Complex.toHInftyBanachAlg h.2.1)
  else 0
  have hT_eval : ∀ x : X, x ∈ Bset → ∀ z ∈ Ω,
      Complex.bcfZeroExtend (T x).1.val z =
        z ^ N * sectorVolterraOp Complex.I ψ_pos
          (H (Complex.bcfZeroExtend x.1.val) (Complex.bcfZeroExtend x.2.val)) z ∧
      Complex.bcfZeroExtend (T x).2.val z =
        z ^ N * sectorVolterraOp (-Complex.I) ψ_neg
          (fun w ↦ -H (Complex.bcfZeroExtend x.1.val) (Complex.bcfZeroExtend x.2.val) w) z := by
    intro x hx z hz
    dsimp only [T]
    simp only [hx, ↓reduceDIte, Complex.bcfZeroExtend_of_mem _ hz,
      Complex.coe_toHInftyBanachAlg_apply, and_self]
  have hT_maps : MapsTo T Bset Bset := fun x hx ↦ by
    rw [hmem_Bset_iff]
    have h := hT_props (Complex.bcfZeroExtend x.1.val) (Complex.bcfZeroExtend x.2.val)
      (Complex.mem_HInftyBanachAlg_iff.mp x.1.property)
      (Complex.mem_HInftyBanachAlg_iff.mp x.2.property)
      ((hmem_Bset_iff x).mp hx).1 ((hmem_Bset_iff x).mp hx).2
    exact ⟨fun z hz ↦ (hT_eval x hx z hz).1.symm ▸ h.2.2.1 z hz,
      fun z hz ↦ (hT_eval x hx z hz).2.symm ▸ h.2.2.2 z hz⟩
  have hT_contr : ContractingWith (1 / 2 : ℝ≥0) (hT_maps.restrict T Bset Bset) := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
    change dist (T x.val) (T y.val) ≤ ((1 / 2 : ℝ≥0) : ℝ) * dist x.val y.val
    have hD : 0 ≤ dist x.val y.val := dist_nonneg
    have hx_b := (hmem_Bset_iff x.val).mp x.property
    have hy_b := (hmem_Bset_iff y.val).mp y.property
    let q₁ := Complex.bcfZeroExtend x.val.1.val
    let q₂ := Complex.bcfZeroExtend x.val.2.val
    let p₁ := Complex.bcfZeroExtend y.val.1.val
    let p₂ := Complex.bcfZeroExtend y.val.2.val
    have hH1_d := hH_hol q₁ q₂ (Complex.mem_HInftyBanachAlg_iff.mp x.val.1.property)
      (Complex.mem_HInftyBanachAlg_iff.mp x.val.2.property) hx_b.1 hx_b.2
    have hH2_d := hH_hol p₁ p₂ (Complex.mem_HInftyBanachAlg_iff.mp y.val.1.property)
      (Complex.mem_HInftyBanachAlg_iff.mp y.val.2.property) hy_b.1 hy_b.2
    have hH1_b : ∀ z ∈ Ω, ‖H q₁ q₂ z‖ ≤ K := fun z hz ↦
      (hH_bd q₁ q₂ hx_b.1 hx_b.2 z hz).trans (mul_le_of_le_one_right hK0
        (inv_le_one_of_one_le₀ (one_le_pow₀ (hM1.trans (hmem_norm z hz)))))
    have hH2_b : ∀ z ∈ Ω, ‖H p₁ p₂ z‖ ≤ K := fun z hz ↦
      (hH_bd p₁ p₂ hy_b.1 hy_b.2 z hz).trans (mul_le_of_le_one_right hK0
        (inv_le_one_of_one_le₀ (one_le_pow₀ (hM1.trans (hmem_norm z hz)))))
    have hdiff_N : ∀ z ∈ Ω, ‖H q₁ q₂ z - H p₁ p₂ z‖ ≤ (L * dist x.val y.val) * (‖z‖ ^ N)⁻¹ :=
      hH_lip q₁ q₂ p₁ p₂ (dist x.val y.val) hD hx_b.1 hx_b.2 hy_b.1 hy_b.2 (hdist_X x.val y.val)
    have hdiff_b : ∀ z ∈ Ω, ‖H q₁ q₂ z - H p₁ p₂ z‖ ≤ L * dist x.val y.val := fun z hz ↦
      (hdiff_N z hz).trans (mul_le_of_le_one_right (mul_nonneg hL0 hD)
        (inv_le_one_of_one_le₀ (one_le_pow₀ (hM1.trans (hmem_norm z hz)))))
    have hcomp1 : dist (T x.val).1 (T y.val).1 ≤ (1 / 2 : ℝ) * dist x.val y.val := by
      refine (BoundedContinuousFunction.dist_le (by positivity)).mpr fun z ↦ ?_
      rw [dist_eq_norm, ← Complex.bcfZeroExtend_of_mem _ z.property,
        ← Complex.bcfZeroExtend_of_mem _ z.property,
        (hT_eval x.val x.property z.val z.property).1,
            (hT_eval y.val y.property z.val z.property).1, ← mul_sub,
        sectorVolterraOp_sub hη0 hη hψp hνp hH1_d hH2_d hH1_b hH2_b z.property, norm_mul, norm_pow]
      have hw := norm_sectorVolterraOp_weighted_le hη0 hη hM_pos hψp hνp
        (hH1_d.sub hH2_d) hdiff_b N (mul_nonneg hL0 hD) hdiff_N z.property
      have hposz : 0 < ‖z.val‖ ^ N := pow_pos (hM_pos.trans_le (hmem_norm z.val z.property)) N
      calc ‖z.val‖ ^ N *
              ‖sectorVolterraOp Complex.I ψ_pos (fun w ↦ H q₁ q₂ w - H p₁ p₂ w) z.val‖
          ≤ ‖z.val‖ ^ N * ((Complex.I * Complex.exp ((ψ_pos : ℂ) * Complex.I)).re⁻¹ *
              (Real.cos η ^ N)⁻¹ * (L * dist x.val y.val) * (‖z.val‖ ^ N)⁻¹) :=
            mul_le_mul_of_nonneg_left hw hposz.le
        _ = (Complex.I * Complex.exp ((ψ_pos : ℂ) * Complex.I)).re⁻¹ *
              (Real.cos η ^ N)⁻¹ * L * dist x.val y.val := by field_simp [hposz.ne']
        _ ≤ (1 / 2 : ℝ) * dist x.val y.val := mul_le_mul_of_nonneg_right hνp_L hD
    have hcomp2 : dist (T x.val).2 (T y.val).2 ≤ (1 / 2 : ℝ) * dist x.val y.val := by
      refine (BoundedContinuousFunction.dist_le (by positivity)).mpr fun z ↦ ?_
      rw [dist_eq_norm, ← Complex.bcfZeroExtend_of_mem _ z.property,
        ← Complex.bcfZeroExtend_of_mem _ z.property,
        (hT_eval x.val x.property z.val z.property).2,
            (hT_eval y.val y.property z.val z.property).2, ← mul_sub,
        sectorVolterraOp_sub hη0 hη hψn hνn hH1_d.fun_neg hH2_d.fun_neg
          (fun w hw ↦ by rw [norm_neg]; exact hH1_b w hw)
          (fun w hw ↦ by rw [norm_neg]; exact hH2_b w hw) z.property, norm_mul, norm_pow]
      have hneg_diff_N : ∀ w ∈ Ω, ‖-H q₁ q₂ w - -H p₁ p₂ w‖ ≤
          (L * dist x.val y.val) * (‖w‖ ^ N)⁻¹ := fun w hw ↦ by
        rw [show -H q₁ q₂ w - -H p₁ p₂ w = -(H q₁ q₂ w - H p₁ p₂ w) by ring, norm_neg]
        exact hdiff_N w hw
      have hneg_diff_b : ∀ w ∈ Ω, ‖-H q₁ q₂ w - -H p₁ p₂ w‖ ≤ L * dist x.val y.val := fun w hw ↦ by
        rw [show -H q₁ q₂ w - -H p₁ p₂ w = -(H q₁ q₂ w - H p₁ p₂ w) by ring, norm_neg]
        exact hdiff_b w hw
      have hw := norm_sectorVolterraOp_weighted_le hη0 hη hM_pos hψn hνn
        (hH1_d.fun_neg.sub hH2_d.fun_neg) hneg_diff_b N (mul_nonneg hL0 hD) hneg_diff_N z.property
      have hposz : 0 < ‖z.val‖ ^ N := pow_pos (hM_pos.trans_le (hmem_norm z.val z.property)) N
      calc ‖z.val‖ ^ N *
              ‖sectorVolterraOp (-Complex.I) ψ_neg (fun w ↦ -H q₁ q₂ w - -H p₁ p₂ w) z.val‖
          ≤ ‖z.val‖ ^ N * (((-Complex.I) * Complex.exp ((ψ_neg : ℂ) * Complex.I)).re⁻¹ *
              (Real.cos η ^ N)⁻¹ * (L * dist x.val y.val) * (‖z.val‖ ^ N)⁻¹) :=
            mul_le_mul_of_nonneg_left hw hposz.le
        _ = ((-Complex.I) * Complex.exp ((ψ_neg : ℂ) * Complex.I)).re⁻¹ *
              (Real.cos η ^ N)⁻¹ * L * dist x.val y.val := by field_simp [hposz.ne']
        _ ≤ (1 / 2 : ℝ) * dist x.val y.val := mul_le_mul_of_nonneg_right hνn_L hD
    rw [Prod.dist_eq]
    have hhalf : ((1 / 2 : ℝ≥0) : ℝ) = 1 / 2 := by norm_num
    rw [hhalf]
    exact max_le hcomp1 hcomp2
  have h0_mem : (0 : X) ∈ Bset := by simp [Bset]
  obtain ⟨xstar, hxstar_mem, hxstar_fp, _⟩ :=
    hT_contr.exists_fixedPoint' hBset_complete hT_maps h0_mem (edist_ne_top _ _)
  let q₁ := Complex.bcfZeroExtend xstar.1.val
  let q₂ := Complex.bcfZeroExtend xstar.2.val
  have hq_b := (hmem_Bset_iff xstar).mp hxstar_mem
  have hq₁_eq : ∀ z ∈ Ω, (z ^ N)⁻¹ * q₁ z = sectorVolterraOp Complex.I ψ_pos (H q₁ q₂) z := by
    intro z hz
    have h := (hT_eval xstar hxstar_mem z hz).1
    rw [hxstar_fp] at h
    dsimp only [q₁, q₂] at h ⊢
    rw [h, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero N (hmem_ne z hz)), one_mul]
  have hq₂_eq : ∀ z ∈ Ω, (z ^ N)⁻¹ * q₂ z =
      sectorVolterraOp (-Complex.I) ψ_neg (fun w ↦ -H q₁ q₂ w) z := by
    intro z hz
    have h := (hT_eval xstar hxstar_mem z hz).2
    rw [hxstar_fp] at h
    dsimp only [q₁, q₂] at h ⊢
    rw [h, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero N (hmem_ne z hz)), one_mul]
  have hHstar_d := hH_hol q₁ q₂ (Complex.mem_HInftyBanachAlg_iff.mp xstar.1.property)
    (Complex.mem_HInftyBanachAlg_iff.mp xstar.2.property) hq_b.1 hq_b.2
  have hHstar_b : ∀ z ∈ Ω, ‖H q₁ q₂ z‖ ≤ K := fun z hz ↦
    (hH_bd q₁ q₂ hq_b.1 hq_b.2 z hz).trans (mul_le_of_le_one_right hK0
      (inv_le_one_of_one_le₀ (one_le_pow₀ (hM1.trans (hmem_norm z hz)))))
  refine ⟨⟨q₁, q₂, xstar.1.property, xstar.2.property, hq_b.1, hq_b.2, hq₁_eq, hq₂_eq, ?_, ?_⟩, ?_⟩
  · intro z hz
    have hd := hasDerivAt_sectorVolterraOp hη0 hη hψp hνp hHstar_d hHstar_b hz
    rw [← hq₁_eq z hz] at hd
    exact hd.congr_of_eventuallyEq
      (Filter.eventually_of_mem (hΩ_open.mem_nhds hz) fun w hw ↦ hq₁_eq w hw)
  · intro z hz
    have hd := hasDerivAt_sectorVolterraOp hη0 hη hψn hνn hHstar_d.fun_neg
      (fun w hw ↦ by rw [norm_neg]; exact hHstar_b w hw) hz
    rw [← hq₂_eq z hz, ← sub_eq_add_neg] at hd
    exact hd.congr_of_eventuallyEq
      (Filter.eventually_of_mem (hΩ_open.mem_nhds hz) fun w hw ↦ hq₂_eq w hw)
  · intro a₁ a₂ b₁ b₂ ha₁_d ha₂_d hb₁_d hb₂_d ha₁_b ha₂_b hb₁_b hb₂_b
      ha₁_eq ha₂_eq hb₁_eq hb₂_eq z hz
    let xa : X := (Complex.toHInftyBanachAlg
        (Complex.isBoundedHolomorphicOn_iff.mpr ⟨ha₁_d, 1, zero_le_one, ha₁_b⟩),
      Complex.toHInftyBanachAlg
        (Complex.isBoundedHolomorphicOn_iff.mpr ⟨ha₂_d, 1, zero_le_one, ha₂_b⟩))
    let xb : X := (Complex.toHInftyBanachAlg
        (Complex.isBoundedHolomorphicOn_iff.mpr ⟨hb₁_d, 1, zero_le_one, hb₁_b⟩),
      Complex.toHInftyBanachAlg
        (Complex.isBoundedHolomorphicOn_iff.mpr ⟨hb₂_d, 1, zero_le_one, hb₂_b⟩))
    have hxa_ext : ∀ w ∈ Ω, Complex.bcfZeroExtend xa.1.val w = a₁ w ∧
        Complex.bcfZeroExtend xa.2.val w = a₂ w := fun w hw ↦ by
      rw [Complex.bcfZeroExtend_of_mem _ hw, Complex.bcfZeroExtend_of_mem _ hw]
      exact ⟨rfl, rfl⟩
    have hxb_ext : ∀ w ∈ Ω, Complex.bcfZeroExtend xb.1.val w = b₁ w ∧
        Complex.bcfZeroExtend xb.2.val w = b₂ w := fun w hw ↦ by
      rw [Complex.bcfZeroExtend_of_mem _ hw, Complex.bcfZeroExtend_of_mem _ hw]
      exact ⟨rfl, rfl⟩
    have hxa_mem : xa ∈ Bset := (hmem_Bset_iff xa).mpr
      ⟨fun w hw ↦ (hxa_ext w hw).1.symm ▸ ha₁_b w hw,
       fun w hw ↦ (hxa_ext w hw).2.symm ▸ ha₂_b w hw⟩
    have hxb_mem : xb ∈ Bset := (hmem_Bset_iff xb).mpr
      ⟨fun w hw ↦ (hxb_ext w hw).1.symm ▸ hb₁_b w hw,
       fun w hw ↦ (hxb_ext w hw).2.symm ▸ hb₂_b w hw⟩
    have hcongr_H : ∀ p₁ p₂ r₁ r₂ : ℂ → ℂ,
        (∀ u ∈ Ω, ‖p₁ u‖ ≤ 1) → (∀ u ∈ Ω, ‖p₂ u‖ ≤ 1) →
        (∀ u ∈ Ω, ‖r₁ u‖ ≤ 1) → (∀ u ∈ Ω, ‖r₂ u‖ ≤ 1) →
        (∀ u ∈ Ω, p₁ u = r₁ u ∧ p₂ u = r₂ u) →
        ∀ u ∈ Ω, H p₁ p₂ u = H r₁ r₂ u := fun p₁ p₂ r₁ r₂ hp₁ hp₂ hr₁ hr₂ heq u hu ↦ by
      have h0 := hH_lip p₁ p₂ r₁ r₂ 0 le_rfl hp₁ hp₂ hr₁ hr₂
        (fun w hw ↦ ⟨by rw [(heq w hw).1, sub_self, norm_zero],
          by rw [(heq w hw).2, sub_self, norm_zero]⟩) u hu
      rw [mul_zero, zero_mul] at h0
      exact sub_eq_zero.mp (norm_le_zero_iff.mp h0)
    have hxa_fp_val : T xa = xa := by
      refine Prod.ext (Subtype.ext (BoundedContinuousFunction.ext fun w ↦ ?_))
        (Subtype.ext (BoundedContinuousFunction.ext fun w ↦ ?_))
      · rw [← Complex.bcfZeroExtend_of_mem _ w.property, ← Complex.bcfZeroExtend_of_mem _
          w.property,
          (hT_eval xa hxa_mem w.val w.property).1, (hxa_ext w.val w.property).1]
        have hcongr := sectorVolterraOp_congr hη0 hη (μ := Complex.I) hψp
          (hcongr_H (Complex.bcfZeroExtend xa.1.val) (Complex.bcfZeroExtend xa.2.val) a₁ a₂
            (fun u hu ↦ (hxa_ext u hu).1.symm ▸ ha₁_b u hu)
            (fun u hu ↦ (hxa_ext u hu).2.symm ▸ ha₂_b u hu) ha₁_b ha₂_b hxa_ext) w.property
        rw [hcongr, ← ha₁_eq w.val w.property, ← mul_assoc,
          mul_inv_cancel₀ (pow_ne_zero N (hmem_ne w.val w.property)), one_mul]
      · rw [← Complex.bcfZeroExtend_of_mem _ w.property, ← Complex.bcfZeroExtend_of_mem _
          w.property,
          (hT_eval xa hxa_mem w.val w.property).2, (hxa_ext w.val w.property).2]
        have hcongr := sectorVolterraOp_congr hη0 hη (μ := -Complex.I) hψn
          (fun u hu ↦ neg_inj.mpr (hcongr_H (Complex.bcfZeroExtend xa.1.val)
            (Complex.bcfZeroExtend xa.2.val) a₁ a₂
            (fun v hv ↦ (hxa_ext v hv).1.symm ▸ ha₁_b v hv)
            (fun v hv ↦ (hxa_ext v hv).2.symm ▸ ha₂_b v hv) ha₁_b ha₂_b hxa_ext u hu)) w.property
        rw [hcongr, ← ha₂_eq w.val w.property, ← mul_assoc,
          mul_inv_cancel₀ (pow_ne_zero N (hmem_ne w.val w.property)), one_mul]
    have hxb_fp_val : T xb = xb := by
      refine Prod.ext (Subtype.ext (BoundedContinuousFunction.ext fun w ↦ ?_))
        (Subtype.ext (BoundedContinuousFunction.ext fun w ↦ ?_))
      · rw [← Complex.bcfZeroExtend_of_mem _ w.property, ← Complex.bcfZeroExtend_of_mem _
          w.property,
          (hT_eval xb hxb_mem w.val w.property).1, (hxb_ext w.val w.property).1]
        have hcongr := sectorVolterraOp_congr hη0 hη (μ := Complex.I) hψp
          (hcongr_H (Complex.bcfZeroExtend xb.1.val) (Complex.bcfZeroExtend xb.2.val) b₁ b₂
            (fun u hu ↦ (hxb_ext u hu).1.symm ▸ hb₁_b u hu)
            (fun u hu ↦ (hxb_ext u hu).2.symm ▸ hb₂_b u hu) hb₁_b hb₂_b hxb_ext) w.property
        rw [hcongr, ← hb₁_eq w.val w.property, ← mul_assoc,
          mul_inv_cancel₀ (pow_ne_zero N (hmem_ne w.val w.property)), one_mul]
      · rw [← Complex.bcfZeroExtend_of_mem _ w.property, ← Complex.bcfZeroExtend_of_mem _
          w.property,
          (hT_eval xb hxb_mem w.val w.property).2, (hxb_ext w.val w.property).2]
        have hcongr := sectorVolterraOp_congr hη0 hη (μ := -Complex.I) hψn
          (fun u hu ↦ neg_inj.mpr (hcongr_H (Complex.bcfZeroExtend xb.1.val)
            (Complex.bcfZeroExtend xb.2.val) b₁ b₂
            (fun v hv ↦ (hxb_ext v hv).1.symm ▸ hb₁_b v hv)
            (fun v hv ↦ (hxb_ext v hv).2.symm ▸ hb₂_b v hv) hb₁_b hb₂_b hxb_ext u hu)) w.property
        rw [hcongr, ← hb₂_eq w.val w.property, ← mul_assoc,
          mul_inv_cancel₀ (pow_ne_zero N (hmem_ne w.val w.property)), one_mul]
    have hxa_fp : hT_maps.restrict T Bset Bset ⟨xa, hxa_mem⟩ = ⟨xa, hxa_mem⟩ :=
      Subtype.ext hxa_fp_val
    have hxb_fp : hT_maps.restrict T Bset Bset ⟨xb, hxb_mem⟩ = ⟨xb, hxb_mem⟩ :=
      Subtype.ext hxb_fp_val
    have heq_sub : (⟨xa, hxa_mem⟩ : Bset) = ⟨xb, hxb_mem⟩ :=
      (hT_contr.eq_or_edist_eq_top_of_fixedPoints hxa_fp hxb_fp).resolve_right
        (edist_ne_top _ _)
    have heq : xa = xb := congrArg Subtype.val heq_sub
    have h1 := (hxa_ext z hz).1.symm.trans ((congrArg (fun u : X ↦
      Complex.bcfZeroExtend u.1.val z) heq).trans (hxb_ext z hz).1)
    have h2 := (hxa_ext z hz).2.symm.trans ((congrArg (fun u : X ↦
      Complex.bcfZeroExtend u.2.val z) heq).trans (hxb_ext z hz).2)
    exact ⟨h1, h2⟩

/-- Weighted Banach contraction fixed-point existence and uniqueness on `openIrregularCone φ_m η M`
for every truncation order $N \ge 1$ and sufficiently large $M \ge M_0$. -/
theorem exists_contraction_fixedPoint_at_order {F : ℂ × ℂ × ℂ → ℂ}
    (hF : IsSuperlinearIrregularRHS F) {a : ℕ → ℂ} (ha : IsFormalIrregularSol Complex.I F a)
    {φ_m η ψ_pos ψ_neg : ℝ} (hη0 : 0 < η) (hη : η < Real.pi / 2)
    (hψp : ψ_pos ∈ ({φ_m - η, φ_m + η} : Set ℝ))
    (hψn : ψ_neg ∈ ({φ_m - η, φ_m + η} : Set ℝ))
    (hsin_p : Real.sin ψ_pos < 0) (hsin_n : 0 < Real.sin ψ_neg)
    (N : ℕ) (hN : 1 ≤ N) :
    ∃ M₀ : ℝ, 1 ≤ M₀ ∧ ∀ M : ℝ, M₀ ≤ M →
      let Ω := openIrregularCone φ_m η M
      (∃ q₁ q₂ : ℂ → ℂ,
        DifferentiableOn ℂ q₁ Ω ∧ DifferentiableOn ℂ q₂ Ω ∧
        (∀ z ∈ Ω, ‖q₁ z‖ ≤ 1) ∧ (∀ z ∈ Ω, ‖q₂ z‖ ≤ 1) ∧
        (∀ z ∈ Ω,
          (z ^ N)⁻¹ * q₁ z = sectorVolterraOp Complex.I ψ_pos (diagRHS F a N q₁ q₂) z) ∧
        (∀ z ∈ Ω, (z ^ N)⁻¹ * q₂ z =
          sectorVolterraOp (-Complex.I) ψ_neg (fun w ↦ -diagRHS F a N q₁ q₂ w) z) ∧
        (∀ z ∈ Ω, HasDerivAt (fun w ↦ (w ^ N)⁻¹ * q₁ w)
          (Complex.I * ((z ^ N)⁻¹ * q₁ z) + diagRHS F a N q₁ q₂ z) z) ∧
        (∀ z ∈ Ω, HasDerivAt (fun w ↦ (w ^ N)⁻¹ * q₂ w)
          ((-Complex.I) * ((z ^ N)⁻¹ * q₂ z) - diagRHS F a N q₁ q₂ z) z)) ∧
      (∀ a₁ a₂ b₁ b₂ : ℂ → ℂ,
        DifferentiableOn ℂ a₁ Ω → DifferentiableOn ℂ a₂ Ω →
        DifferentiableOn ℂ b₁ Ω → DifferentiableOn ℂ b₂ Ω →
        (∀ z ∈ Ω, ‖a₁ z‖ ≤ 1) → (∀ z ∈ Ω, ‖a₂ z‖ ≤ 1) →
        (∀ z ∈ Ω, ‖b₁ z‖ ≤ 1) → (∀ z ∈ Ω, ‖b₂ z‖ ≤ 1) →
        (∀ z ∈ Ω,
          (z ^ N)⁻¹ * a₁ z = sectorVolterraOp Complex.I ψ_pos (diagRHS F a N a₁ a₂) z) →
        (∀ z ∈ Ω, (z ^ N)⁻¹ * a₂ z =
          sectorVolterraOp (-Complex.I) ψ_neg (fun w ↦ -diagRHS F a N a₁ a₂ w) z) →
        (∀ z ∈ Ω,
          (z ^ N)⁻¹ * b₁ z = sectorVolterraOp Complex.I ψ_pos (diagRHS F a N b₁ b₂) z) →
        (∀ z ∈ Ω, (z ^ N)⁻¹ * b₂ z =
          sectorVolterraOp (-Complex.I) ψ_neg (fun w ↦ -diagRHS F a N b₁ b₂ w) z) →
        ∀ z ∈ Ω, a₁ z = b₁ z ∧ a₂ z = b₂ z) := by
  rcases isSuperlinearIrregularRHS_iff.mp hF with ⟨ρ₀, hρ₀, C_F, hCF, hF_hol, _, hF_lip⟩
  rcases (isFormalIrregularSol_iff.mp ha).2 (N + 2) (by omega) with
    ⟨R_m, hRm_pos, K_m, hKm, hRm⟩
  obtain ⟨B_S, hBS0, hBS⟩ := partialSum_bound_one a (N + 2)
  have hνp : 0 < (Complex.I * Complex.exp ((ψ_pos : ℂ) * Complex.I)).re := by
    rw [Complex.mul_re, Complex.I_re, Complex.I_im, Complex.exp_ofReal_mul_I_im, zero_mul,
      one_mul, zero_sub]
    linarith
  have hνn : 0 < ((-Complex.I) * Complex.exp ((ψ_neg : ℂ) * Complex.I)).re := by
    rw [Complex.mul_re, Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im,
      Complex.exp_ofReal_mul_I_im, neg_zero, zero_mul, neg_mul, zero_sub, neg_neg, one_mul]
    exact hsin_n
  let ν_min : ℝ := min (Complex.I * Complex.exp ((ψ_pos : ℂ) * Complex.I)).re
    ((-Complex.I) * Complex.exp ((ψ_neg : ℂ) * Complex.I)).re
  have hν_min : 0 < ν_min := lt_min hνp hνn
  have hcos : 0 < Real.cos η := Real.cos_pos_of_mem_Ioo ⟨by linarith, hη⟩
  have hcN : 0 < ν_min * Real.cos η ^ N := mul_pos hν_min (pow_pos hcos N)
  let L₀ : ℝ := 2 * C_F * (2 * B_S + 3)
  have hL₀ : 0 ≤ L₀ := by positivity
  let M₀ : ℝ := max (max 1 R_m)
    (max (2 * (B_S + 2) / ρ₀ + 1) (2 * (L₀ + K_m) / (ν_min * Real.cos η ^ N) + 1))
  have hM₀_ge1 : 1 ≤ M₀ := (le_max_left 1 R_m).trans (le_max_left _ _)
  refine ⟨M₀, hM₀_ge1, fun M hM ↦ ?_⟩
  have hM1 : 1 ≤ M := hM₀_ge1.trans hM
  have hM_pos : 0 < M := zero_lt_one.trans_le hM1
  have hMR : R_m ≤ M := ((le_max_right 1 R_m).trans (le_max_left _ _)).trans hM
  have hMρ : (B_S + 2) / M < ρ₀ / 2 := by
    have hgt : 2 * (B_S + 2) / ρ₀ < M :=
      lt_of_lt_of_le (by linarith) (((le_max_left _ _).trans (le_max_right _ _)).trans hM)
    rw [div_lt_iff₀ hM_pos]
    linarith [(div_lt_iff₀ hρ₀).mp hgt]
  have hM_contr : (L₀ + K_m) / M ≤ ν_min * Real.cos η ^ N / 2 := by
    have hgt : 2 * (L₀ + K_m) / (ν_min * Real.cos η ^ N) ≤ M :=
      (le_of_lt (by linarith)).trans (((le_max_right _ _).trans (le_max_right _ _)).trans hM)
    rw [div_le_iff₀ hM_pos]
    linarith [(div_le_iff₀ hcN).mp hgt]
  have hL_contr : ν_min⁻¹ * (Real.cos η ^ N)⁻¹ * (L₀ / M) ≤ 1 / 2 := by
    have h1 : L₀ / M ≤ ν_min * Real.cos η ^ N / 2 :=
      (div_le_div_of_nonneg_right (by linarith) hM_pos.le).trans hM_contr
    calc ν_min⁻¹ * (Real.cos η ^ N)⁻¹ * (L₀ / M)
        = (L₀ / M) / (ν_min * Real.cos η ^ N) := by
            field_simp [hν_min.ne', hcos.ne']
      _ ≤ (ν_min * Real.cos η ^ N / 2) / (ν_min * Real.cos η ^ N) :=
          div_le_div_of_nonneg_right h1 hcN.le
      _ = 1 / 2 := by field_simp [hcN.ne']
  have hball_contr : ν_min⁻¹ * (Real.cos η ^ N)⁻¹ * (L₀ / M + K_m / M ^ 2) ≤ 1 := by
    have hK_le : K_m / M ^ 2 ≤ K_m / M :=
      div_le_div_of_nonneg_left hKm hM_pos (by nlinarith)
    have hsum : L₀ / M + K_m / M ^ 2 ≤ ν_min * Real.cos η ^ N / 2 := by
      calc L₀ / M + K_m / M ^ 2 ≤ L₀ / M + K_m / M := add_le_add_right hK_le _
        _ = (L₀ + K_m) / M := by ring
        _ ≤ ν_min * Real.cos η ^ N / 2 := hM_contr
    calc ν_min⁻¹ * (Real.cos η ^ N)⁻¹ * (L₀ / M + K_m / M ^ 2)
        = (L₀ / M + K_m / M ^ 2) / (ν_min * Real.cos η ^ N) := by
            field_simp [hν_min.ne', hcos.ne']
      _ ≤ (ν_min * Real.cos η ^ N / 2) / (ν_min * Real.cos η ^ N) :=
          div_le_div_of_nonneg_right hsum hcN.le
      _ = 1 / 2 := by field_simp [hcN.ne']
      _ ≤ 1 := by norm_num
  have hνp_inv : (Complex.I * Complex.exp ((ψ_pos : ℂ) * Complex.I)).re⁻¹ ≤ ν_min⁻¹ :=
    inv_anti₀ hν_min (min_le_left _ _)
  have hνn_inv : ((-Complex.I) * Complex.exp ((ψ_neg : ℂ) * Complex.I)).re⁻¹ ≤ ν_min⁻¹ :=
    inv_anti₀ hν_min (min_le_right _ _)
  obtain ⟨hH_hol, hH_lip, hH_bd⟩ := diagonal_H_eval_setup (φ_m := φ_m) (η := η) hρ₀ hCF
    hF_hol hF_lip hM1 hN hBS0 hBS hKm hRm hMR hMρ
  have hνp_L : (Complex.I * Complex.exp ((ψ_pos : ℂ) * Complex.I)).re⁻¹ *
      (Real.cos η ^ N)⁻¹ * (L₀ / M) ≤ 1 / 2 :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hνp_inv (by positivity))
      (by positivity)).trans hL_contr
  have hνn_L : ((-Complex.I) * Complex.exp ((ψ_neg : ℂ) * Complex.I)).re⁻¹ *
      (Real.cos η ^ N)⁻¹ * (L₀ / M) ≤ 1 / 2 :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hνn_inv (by positivity))
      (by positivity)).trans hL_contr
  have hνp_K : (Complex.I * Complex.exp ((ψ_pos : ℂ) * Complex.I)).re⁻¹ *
      (Real.cos η ^ N)⁻¹ * (L₀ / M + K_m / M ^ 2) ≤ 1 :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hνp_inv (by positivity))
      (by positivity)).trans hball_contr
  have hνn_K : ((-Complex.I) * Complex.exp ((ψ_neg : ℂ) * Complex.I)).re⁻¹ *
      (Real.cos η ^ N)⁻¹ * (L₀ / M + K_m / M ^ 2) ≤ 1 :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hνn_inv (by positivity))
      (by positivity)).trans hball_contr
  exact contracting_prod_volterra hη0 hη hM1 hψp hψn hνp hνn N (diagRHS F a N)
    (div_nonneg hL₀ hM_pos.le) (by positivity) hH_hol hH_lip hH_bd
    hνp_L hνn_L hνp_K hνn_K

end ODE

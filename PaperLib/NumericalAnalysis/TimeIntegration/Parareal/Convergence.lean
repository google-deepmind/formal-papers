module

public import PaperLib.NumericalAnalysis.TimeIntegration.Parareal
public import PaperLib.NumericalAnalysis.TimeIntegration.Parareal.Recurrence
public import Mathlib.Analysis.SpecialFunctions.Exp

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Two-Level and Multi-Level Parareal Error Convergence Theory

Two-level and multi-level Parareal convergence theorems in normed abelian groups built directly on
the canonical sequential-trajectory and predictor–corrector operators `seqTraj`, `pararealStep`,
and `pararealIter` from `PaperLib.NumericalAnalysis.TimeIntegration.Parareal`:

1. **Two-level Parareal convergence with exact or non-exact fine solvers**: general non-exact-fine
   binomial and exponential error bounds (`norm_pararealIter_sub_binomial_le`,
   `norm_pararealIter_sub_le`), Gander–Hairer superlinear convergence
   (`norm_pararealIter_sub_exactFine_le`), and initial-guess rollout bounds
   (`norm_pararealIter_sub_binomial_of_init_le`, `norm_pararealIter_sub_of_init_le`) supporting
   averaged coarse propagators and arbitrary initialized predictors.
2. **Multi-level recursive Parareal**: `exactMultilevelRollout` and `multilevelParareal` with
   level-consistent step-index offsets (`offset + m` at level `l + 1` and `(offset + m) * N` at
   level `l`), flattened single-level equivalence `exactMultilevelRollout_eq_seqTraj`, exact
   finite-step termination `multilevelParareal_eq_exact_of_le`, inductive error unrolling
   `multilevel_induction_le`, binomial and exponential multi-level error bounds
   (`multilevelParareal_norm_sub_binomial_le`, `multilevelParareal_norm_sub_le`), geometric-series
   product estimates (`multilevel_delta0_product_le`, `multilevel_term_product_le`,
   `multilevel_sum_product_le`), and uniform-coarsening asymptotic bounds
   (`multilevelParareal_norm_sub_uniform_le`, `multilevelParareal_norm_sub_uniform_geom_le`).

## Main declarations

- `NumericalAnalysis.Parareal.le_parareal_exp_of_step_le`,
  `NumericalAnalysis.Parareal.norm_pararealIter_sub_homog_on_le`,
  `NumericalAnalysis.Parareal.norm_pararealIter_sub_binomial_of_general_init_le`,
  `NumericalAnalysis.Parareal.norm_pararealIter_sub_shifted_binomial_of_init_le`,
  `NumericalAnalysis.Parareal.norm_pararealIter_sub_binomial_le`,
  `NumericalAnalysis.Parareal.norm_pararealIter_sub_le`,
  `NumericalAnalysis.Parareal.norm_pararealIter_sub_exactFine_le`,
  `NumericalAnalysis.Parareal.norm_pararealIter_sub_binomial_of_init_le`,
  `NumericalAnalysis.Parareal.norm_pararealIter_sub_of_init_le`.
- `NumericalAnalysis.Parareal.exactMultilevelRollout`,
  `NumericalAnalysis.Parareal.exactMultilevelRollout_eq_seqTraj`,
  `NumericalAnalysis.Parareal.multilevelParareal`,
  `NumericalAnalysis.Parareal.multilevelParareal_eq_exact_of_le`,
  `NumericalAnalysis.Parareal.multilevel_induction_le`,
  `NumericalAnalysis.Parareal.levelBinomErrorTerm`,
  `NumericalAnalysis.Parareal.levelBinomAmpFactor`,
  `NumericalAnalysis.Parareal.levelErrorTerm`, `NumericalAnalysis.Parareal.levelAmpFactor`,
  `NumericalAnalysis.Parareal.multilevelParareal_norm_sub_binomial_le`,
  `NumericalAnalysis.Parareal.multilevelParareal_norm_sub_le`,
  `NumericalAnalysis.Parareal.multilevel_delta0_product_le`,
  `NumericalAnalysis.Parareal.multilevel_term_product_le`,
  `NumericalAnalysis.Parareal.multilevel_sum_product_le`,
  `NumericalAnalysis.Parareal.multilevelParareal_norm_sub_uniform_le`,
  `NumericalAnalysis.Parareal.multilevelParareal_norm_sub_uniform_geom_le`.

## References

* Juliane Rosemeier, Terry Haut, Beth Wingate, *Multi-level Parareal algorithm with Averaging
  for Oscillatory Problems*, arXiv:2211.17239 (2022) (source licensed under CC BY 4.0).
-/

public section

namespace NumericalAnalysis.Parareal

/-! ### Two-Level Parareal Convergence Theorems -/

section TwoLevelNormed

private lemma choose_mul_pow_le {n k : ℕ} {h : ℝ} (hh : 0 ≤ h) :
    (n.choose (k + 1) : ℝ) * h ^ (k + 1) ≤ ((n : ℝ) * h) ^ (k + 1) / ((k + 1).factorial : ℝ) := by
  have hnat : (k + 1).factorial * n.choose (k + 1) ≤ n ^ (k + 1) := by
    rw [← Nat.descFactorial_eq_factorial_mul_choose]
    exact Nat.descFactorial_le_pow n (k + 1)
  have hchoose : (n.choose (k + 1) : ℝ) ≤ (n : ℝ) ^ (k + 1) / ((k + 1).factorial : ℝ) :=
    (le_div_iff₀' (by positivity)).mpr (by exact_mod_cast hnat)
  calc (n.choose (k + 1) : ℝ) * h ^ (k + 1)
      ≤ ((n : ℝ) ^ (k + 1) / ((k + 1).factorial : ℝ)) * h ^ (k + 1) := by gcongr
    _ = ((n : ℝ) * h) ^ (k + 1) / ((k + 1).factorial : ℝ) := by rw [mul_pow, div_mul_eq_mul_div]

private lemma one_add_pow_le_exp {x : ℝ} (hx : 0 ≤ 1 + x) (m : ℕ) :
    (1 + x) ^ m ≤ Real.exp ((m : ℝ) * x) := by
  have h1 : 1 + x ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
  exact (pow_le_pow_left₀ hx h1 m).trans_eq (by rw [← Real.exp_natCast_mul])

/-- Exponential horizon Parareal error recurrence bound for any `(k, n)`-indexed recurrence with
`e k 0 = 0`, step coefficients `1 + C₁ * ΔT` and `C₂ * ΔT ^ (p + 1)`, forcing `C₃ * ΔT * η`,
`0 < ΔT ≤ T`, `(N : ℝ) * ΔT = T`, `n ≤ N`, and `n ≤ k`. -/
theorem le_parareal_exp_of_step_le {e : ℕ → ℕ → ℝ} {C₁ C₂ C₃ ΔT T η : ℝ} {p N k n : ℕ}
    (he0 : ∀ m, e m 0 = 0)
    (hstep : ∀ m j,
      e (m + 1) (j + 1) ≤
        (1 + C₁ * ΔT) * e (m + 1) j + C₂ * ΔT ^ (p + 1) * e m j + C₃ * ΔT * η)
    (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hC₃ : 0 ≤ C₃) (hη : 0 ≤ η)
    (hΔT : 0 < ΔT) (hΔT_le : ΔT ≤ T) (hNT : (N : ℝ) * ΔT = T)
    (hnN : n ≤ N) (hnk : n ≤ k) :
    e k n ≤ T * Real.exp ((C₁ + C₂ * T ^ p) * T) * C₃ * η := by
  have hT_pos : 0 < T := lt_of_lt_of_le hΔT hΔT_le
  have hC₁ΔT : 0 ≤ C₁ * ΔT := mul_nonneg hC₁ hΔT.le
  have hα : 0 ≤ 1 + C₁ * ΔT := by positivity
  have hβ : 0 ≤ C₂ * ΔT ^ (p + 1) := by positivity
  have hγ : 0 ≤ C₃ * ΔT * η := by positivity
  have hαβ : 1 ≤ (1 + C₁ * ΔT) + C₂ * ΔT ^ (p + 1) := by linarith [hC₁ΔT, hβ]
  have hbase := le_pararealRecurrence_subdiag_add_pow he0 hstep hα hβ hγ hαβ hnk
  have hn_ΔT : (n : ℝ) * ΔT ≤ T :=
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hnN) hΔT.le).trans_eq hNT
  have hpow_T : ΔT ^ p ≤ T ^ p := pow_le_pow_left₀ hΔT.le hΔT_le p
  have hrate_le : C₁ * ΔT + C₂ * ΔT ^ (p + 1) ≤ (C₁ + C₂ * T ^ p) * ΔT := by
    rw [pow_succ]; nlinarith [mul_le_mul_of_nonneg_left hpow_T hC₂]
  have hpow_exp : ((1 + C₁ * ΔT) + C₂ * ΔT ^ (p + 1)) ^ (n - 1) ≤
      Real.exp ((C₁ + C₂ * T ^ p) * T) := by
    have h1_exp : (1 + C₁ * ΔT) + C₂ * ΔT ^ (p + 1) ≤ Real.exp ((C₁ + C₂ * T ^ p) * ΔT) := by
      linarith [Real.add_one_le_exp ((C₁ + C₂ * T ^ p) * ΔT)]
    refine (pow_le_pow_left₀ (by positivity) h1_exp (n - 1)).trans ?_
    rw [← Real.exp_natCast_mul]
    refine Real.exp_le_exp.mpr ?_
    have hn1_le : ((n - 1 : ℕ) : ℝ) * ΔT ≤ T :=
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le n 1)) hΔT.le).trans hn_ΔT
    have hC_nn : 0 ≤ C₁ + C₂ * T ^ p := by positivity
    calc ((n - 1 : ℕ) : ℝ) * ((C₁ + C₂ * T ^ p) * ΔT)
        = (C₁ + C₂ * T ^ p) * (((n - 1 : ℕ) : ℝ) * ΔT) := by ring
      _ ≤ (C₁ + C₂ * T ^ p) * T := mul_le_mul_of_nonneg_left hn1_le hC_nn
  calc e k n
      ≤ (n : ℝ) * ((1 + C₁ * ΔT) + C₂ * ΔT ^ (p + 1)) ^ (n - 1) * (C₃ * ΔT * η) := hbase
    _ = ((n : ℝ) * ΔT) * ((1 + C₁ * ΔT) + C₂ * ΔT ^ (p + 1)) ^ (n - 1) * C₃ * η := by ring
    _ ≤ T * Real.exp ((C₁ + C₂ * T ^ p) * T) * C₃ * η := by
        have hprod : ((n : ℝ) * ΔT) * ((1 + C₁ * ΔT) + C₂ * ΔT ^ (p + 1)) ^ (n - 1) ≤
            T * Real.exp ((C₁ + C₂ * T ^ p) * T) :=
          mul_le_mul hn_ΔT hpow_exp (by positivity) hT_pos.le
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hprod hC₃) hη

private lemma pararealIter_step_recurrence {E : Type*} [SeminormedAddCommGroup E]
    (G F exactStep : ℕ → E → E) (u₀ : E) (yInit : ℕ → E) {n : ℕ} {α β δ : ℝ}
    (hG_lip : ∀ m < n, ∀ x y : E, ‖G m x - G m y‖ ≤ β * ‖x - y‖)
    (hdiff_lip : ∀ m < n, ∀ x y : E,
      ‖(exactStep m x - G m x) - (exactStep m y - G m y)‖ ≤ α * ‖x - y‖)
    (hfine : ∀ m < n, ∀ x : E, ‖F m x - exactStep m x‖ ≤ δ) :
    ∀ m < n, ∀ j,
      ‖pararealIter G F u₀ yInit (j + 1) (m + 1) - seqTraj exactStep u₀ (m + 1)‖ ≤
        α * ‖pararealIter G F u₀ yInit j m - seqTraj exactStep u₀ m‖ +
          β * ‖pararealIter G F u₀ yInit (j + 1) m - seqTraj exactStep u₀ m‖ + δ := by
  intro m hm j
  set uEx := seqTraj exactStep u₀
  have hsplit : pararealIter G F u₀ yInit (j + 1) (m + 1) - uEx (m + 1) =
      (G m (pararealIter G F u₀ yInit (j + 1) m) - G m (uEx m)) +
        ((exactStep m (pararealIter G F u₀ yInit j m) -
            G m (pararealIter G F u₀ yInit j m)) -
          (exactStep m (uEx m) - G m (uEx m))) +
        (F m (pararealIter G F u₀ yInit j m) -
          exactStep m (pararealIter G F u₀ yInit j m)) := by
    simp only [pararealIter_succ, pararealStep_succ, seqTraj_succ, uEx]; abel
  have hnorm : ‖pararealIter G F u₀ yInit (j + 1) (m + 1) - uEx (m + 1)‖ ≤
      ‖G m (pararealIter G F u₀ yInit (j + 1) m) - G m (uEx m)‖ +
        ‖(exactStep m (pararealIter G F u₀ yInit j m) -
            G m (pararealIter G F u₀ yInit j m)) -
          (exactStep m (uEx m) - G m (uEx m))‖ +
        ‖F m (pararealIter G F u₀ yInit j m) -
          exactStep m (pararealIter G F u₀ yInit j m)‖ := by
    rw [hsplit]; exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
  linarith [hG_lip m hm (pararealIter G F u₀ yInit (j + 1) m) (uEx m),
    hdiff_lip m hm (pararealIter G F u₀ yInit j m) (uEx m),
    hfine m hm (pararealIter G F u₀ yInit j m)]

/-- Unified domain-restricted homogeneous two-level Parareal convergence theorem on an arbitrary
seminormed commutative additive group `E`, bounding the error by `pararealHomog A B γ k n`. -/
theorem norm_pararealIter_sub_homog_on_le {E : Type*} [SeminormedAddCommGroup E]
    (G F : ℕ → E → E) (u₀ : E) (K N : ℕ) (S : Set E) {A B γ : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hTraj : ∀ m < N, seqTraj F u₀ m ∈ S)
    (hIter : ∀ j ≤ K, ∀ m < N, pararealIter G F u₀ (seqTraj G u₀) j m ∈ S)
    (hG_lip : ∀ m < N, ∀ x ∈ S, ∀ y ∈ S, ‖G m x - G m y‖ ≤ B * ‖x - y‖)
    (hdiff_lip : ∀ m < N, ∀ x ∈ S, ∀ y ∈ S,
      ‖(F m x - G m x) - (F m y - G m y)‖ ≤ A * ‖x - y‖)
    (hloc : ∀ m < N, ‖F m (seqTraj F u₀ m) - G m (seqTraj F u₀ m)‖ ≤ γ)
    {k n : ℕ} (hk : k ≤ K) (hn : n ≤ N) :
    ‖pararealIter G F u₀ (seqTraj G u₀) k n - seqTraj F u₀ n‖ ≤
      pararealHomog A B γ k n := by
  let uEx : ℕ → E := seqTraj F u₀
  let err : ℕ → ℕ → ℝ := fun j m ↦ ‖pararealIter G F u₀ (seqTraj G u₀) j m - uEx m‖
  have h0 : ∀ j ≤ K, err j 0 ≤ 0 := fun j _ ↦ by
    dsimp only [err, uEx]
    rw [pararealIter_seqTraj_zero_right, seqTraj_zero, sub_self, norm_zero]
  have hinit : ∀ m < N, err 0 (m + 1) ≤ B * err 0 m + γ := fun m hm ↦ by
    have hsplit : pararealIter G F u₀ (seqTraj G u₀) 0 (m + 1) - uEx (m + 1) =
        (G m (pararealIter G F u₀ (seqTraj G u₀) 0 m) - G m (uEx m)) -
          (F m (uEx m) - G m (uEx m)) := by
      simp only [pararealIter_zero, seqTraj_succ, uEx]; abel
    have hnorm : err 0 (m + 1) ≤
        ‖G m (pararealIter G F u₀ (seqTraj G u₀) 0 m) - G m (uEx m)‖ +
          ‖F m (uEx m) - G m (uEx m)‖ := by
      dsimp only [err]; rw [hsplit]; exact norm_sub_le _ _
    linarith [hG_lip m hm _ (hIter 0 (Nat.zero_le K) m hm) _ (hTraj m hm), hloc m hm]
  have hstep : ∀ j < K, ∀ m < N,
      err (j + 1) (m + 1) ≤ B * err (j + 1) m + A * err j m + 0 := by
    intro j hj m hm
    have hsplit : pararealIter G F u₀ (seqTraj G u₀) (j + 1) (m + 1) - uEx (m + 1) =
        (G m (pararealIter G F u₀ (seqTraj G u₀) (j + 1) m) - G m (uEx m)) +
          ((F m (pararealIter G F u₀ (seqTraj G u₀) j m) -
              G m (pararealIter G F u₀ (seqTraj G u₀) j m)) -
            (F m (uEx m) - G m (uEx m))) := by
      simp only [pararealIter_succ, pararealStep_succ, seqTraj_succ, uEx]; abel
    have hnorm : err (j + 1) (m + 1) ≤
        ‖G m (pararealIter G F u₀ (seqTraj G u₀) (j + 1) m) - G m (uEx m)‖ +
          ‖(F m (pararealIter G F u₀ (seqTraj G u₀) j m) -
              G m (pararealIter G F u₀ (seqTraj G u₀) j m)) -
            (F m (uEx m) - G m (uEx m))‖ := by
      dsimp only [err]; rw [hsplit]; exact norm_add_le _ _
    linarith [hG_lip m hm _ (hIter (j + 1) hj m hm) _ (hTraj m hm),
      hdiff_lip m hm _ (hIter j hj.le m hm) _ (hTraj m hm)]
  exact (le_pararealRecurrence_of_le_of_lt hA hB h0 hinit hstep hk hn).trans_eq
    (pararealRecurrence_zero_delta A B γ n k)

/-- General-initialization two-level binomial Parareal error bound on an arbitrary seminormed
commutative additive group `E`, supporting arbitrary `yInit : ℕ → E`, `0 ≤ β`, and non-exact
fine solver error `c`. -/
theorem norm_pararealIter_sub_binomial_of_general_init_le {E : Type*} [SeminormedAddCommGroup E]
    (G F exactStep : ℕ → E → E) (u₀ : E) (yInit : ℕ → E) (n k : ℕ)
    {α β γ₀ c : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hγ₀ : 0 ≤ γ₀) (hc : 0 ≤ c)
    (hG_lip : ∀ m < n, ∀ x y : E, ‖G m x - G m y‖ ≤ β * ‖x - y‖)
    (hdiff_lip : ∀ m < n, ∀ x y : E,
      ‖(exactStep m x - G m x) - (exactStep m y - G m y)‖ ≤ α * ‖x - y‖)
    (hinit : ∀ m ≤ n, ‖yInit m - seqTraj exactStep u₀ m‖ ≤ γ₀ * (max 1 β) ^ m)
    (hfine : ∀ m < n, ∀ x : E, ‖F m x - exactStep m x‖ ≤ c) :
    ‖pararealIter G F u₀ yInit k n - seqTraj exactStep u₀ n‖ ≤
      (n.choose k : ℝ) * γ₀ * α ^ k * (max 1 β) ^ (n - k) +
        (n : ℝ) * c * (max 1 β) ^ (n - 1) * (1 + α) ^ (n - 1) := by
  let uEx : ℕ → E := seqTraj exactStep u₀
  let e : ℕ → ℕ → ℝ := fun m j ↦ ‖pararealIter G F u₀ yInit j m - uEx m‖
  have h0 : ∀ j, e 0 (j + 1) ≤ 0 := fun j ↦ by
    simp [e, uEx, pararealIter_succ, pararealStep_zero, seqTraj_zero]
  have hestep := pararealIter_step_recurrence G F exactStep u₀ yInit hG_lip hdiff_lip hfine
  exact le_parareal_binomial_of_general_init hα hβ hγ₀ hc h0 (fun m hm ↦ hinit m hm)
    hestep le_rfl k

/-- Shifted two-level binomial Parareal error bound from `1 ≤ m ≤ N` initial error bound `γ₀`:
when `yInit 0 = u₀` and `‖yInit (m + 1) - seqTraj F u₀ (m + 1)‖ ≤ γ₀` for `m < N`, every `n < N`
satisfies `‖pararealIter G F u₀ yInit k (n + 1) - seqTraj F u₀ (n + 1)‖ ≤
(n.choose k) * γ₀ * α ^ k * (max 1 β) ^ (n - k)`. -/
theorem norm_pararealIter_sub_shifted_binomial_of_init_le {E : Type*} [SeminormedAddCommGroup E]
    (G F : ℕ → E → E) (u₀ : E) (yInit : ℕ → E) {N : ℕ} {α β γ₀ : ℝ}
    (hy₀ : yInit 0 = u₀) (hα : 0 ≤ α) (hβ : 0 ≤ β) (hγ₀ : 0 ≤ γ₀)
    (hG_lip : ∀ m < N, ∀ x y : E, ‖G m x - G m y‖ ≤ β * ‖x - y‖)
    (hdiff_lip : ∀ m < N, ∀ x y : E,
      ‖(F m x - G m x) - (F m y - G m y)‖ ≤ α * ‖x - y‖)
    (hinit : ∀ m < N, ‖yInit (m + 1) - seqTraj F u₀ (m + 1)‖ ≤ γ₀)
    {n : ℕ} (hn : n < N) (k : ℕ) :
    ‖pararealIter G F u₀ yInit k (n + 1) - seqTraj F u₀ (n + 1)‖ ≤
      (n.choose k : ℝ) * γ₀ * α ^ k * (max 1 β) ^ (n - k) := by
  let uEx : ℕ → E := seqTraj F u₀
  let e : ℕ → ℕ → ℝ := fun m j ↦
    if m < N then ‖pararealIter G F u₀ yInit j (m + 1) - uEx (m + 1)‖ else 0
  have h0 : ∀ j, e 0 (j + 1) ≤ 0 := fun j ↦ by
    dsimp only [e]
    split_ifs with hN
    · rw [pararealIter_eq_seqTraj_of_le G F u₀ hy₀ (Nat.succ_le_succ (Nat.zero_le j)),
        sub_self, norm_zero]
    · exact le_rfl
  have hk0 : ∀ m ≤ N - 1, e m 0 ≤ γ₀ * (max 1 β) ^ m := fun m hm ↦ by
    dsimp only [e]
    split_ifs with hmN
    · exact (hinit m hmN).trans (le_mul_of_one_le_right hγ₀ (one_le_pow₀ (le_max_left 1 β)))
    · positivity
  have hstep : ∀ m < N - 1, ∀ j, e (m + 1) (j + 1) ≤ α * e m j + β * e m (j + 1) + 0 := by
    intro m hm j
    have hm1 : m + 1 < N := by omega
    have hm0 : m < N := Nat.lt_of_succ_lt hm1
    dsimp only [e]
    rw [ite_eq_left hm1, ite_eq_left hm0, ite_eq_left hm0]
    exact pararealIter_step_recurrence G F F u₀ yInit hG_lip hdiff_lip (δ := 0)
      (fun _ _ _ ↦ by simp) (m + 1) hm1 j
  have hres := le_parareal_binomial_of_general_init hα hβ hγ₀ le_rfl h0 hk0 hstep
    (n := n) (k := k) (Nat.le_pred_of_lt hn)
  dsimp only [e] at hres
  rw [ite_eq_left hn, mul_zero, zero_mul, zero_mul, add_zero] at hres
  exact hres

variable {E : Type*} [NormedAddCommGroup E]

private lemma pararealIter_step_recurrence_normed (G F exactStep : ℕ → E → E) (u₀ : E)
    (yInit : ℕ → E) {n : ℕ} {α β δ : ℝ}
    (hG_lip : ∀ m < n, ∀ x y : E, ‖G m x - G m y‖ ≤ β * ‖x - y‖)
    (hdiff_lip : ∀ m < n, ∀ x y : E,
      ‖(exactStep m x - G m x) - (exactStep m y - G m y)‖ ≤ α * ‖x - y‖)
    (hfine : ∀ m < n, ∀ x : E, ‖F m x - exactStep m x‖ ≤ δ) :
    ∀ m < n, ∀ j,
      ‖pararealIter G F u₀ yInit (j + 1) (m + 1) - seqTraj exactStep u₀ (m + 1)‖ ≤
        α * ‖pararealIter G F u₀ yInit j m - seqTraj exactStep u₀ m‖ +
          β * ‖pararealIter G F u₀ yInit (j + 1) m - seqTraj exactStep u₀ m‖ + δ :=
  pararealIter_step_recurrence G F exactStep u₀ yInit hG_lip hdiff_lip hfine

/-- General two-level Parareal binomial error bound with non-exact fine solver `F` (uniform
fine-to-exact error `c` and exact propagator `exactStep`), for arbitrary `n, k : ℕ`. -/
theorem norm_pararealIter_sub_binomial_le (G F exactStep : ℕ → E → E) (u₀ : E) (p n k : ℕ)
    {C₁ C₂ C₃ ΔT₁ c : ℝ} (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hC₃ : 0 ≤ C₃) (hΔT : 0 ≤ ΔT₁)
    (hc : 0 ≤ c)
    (hG_lip : ∀ m < n, ∀ x y : E, ‖G m x - G m y‖ ≤ (1 + C₂ * ΔT₁) * ‖x - y‖)
    (hdiff_lip : ∀ m < n, ∀ x y : E,
      ‖(exactStep m x - G m x) - (exactStep m y - G m y)‖ ≤ C₁ * ΔT₁ ^ (p + 1) * ‖x - y‖)
    (hloc : ∀ m < n,
      ‖exactStep m (seqTraj exactStep u₀ m) - G m (seqTraj exactStep u₀ m)‖ ≤
        C₃ * ΔT₁ ^ (p + 1))
    (hfine : ∀ m < n, ∀ x : E, ‖F m x - exactStep m x‖ ≤ c) :
    ∃ α₀ ∈ Set.Icc 0 (C₁ * ΔT₁ ^ (p + 1)),
      ‖pararealIter G F u₀ (seqTraj G u₀) k n - seqTraj exactStep u₀ n‖ ≤
        (n.choose (k + 1) : ℝ) * (C₃ * ΔT₁ ^ (p + 1)) * (C₁ * ΔT₁ ^ (p + 1)) ^ k *
            (1 + C₂ * ΔT₁) ^ (n - k - 1) +
          (n : ℝ) * c * (1 + C₂ * ΔT₁) ^ (n - 1) * (1 + α₀) ^ (n - 1) := by
  let uEx : ℕ → E := seqTraj exactStep u₀
  let e : ℕ → ℕ → ℝ := fun m j ↦ ‖pararealIter G F u₀ (seqTraj G u₀) j m - uEx m‖
  have hα : 0 ≤ C₁ * ΔT₁ ^ (p + 1) := by positivity
  have hβ : 1 ≤ 1 + C₂ * ΔT₁ := le_add_of_nonneg_right (by positivity)
  have hγ : 0 ≤ C₃ * ΔT₁ ^ (p + 1) := by positivity
  have he0 : ∀ j, e 0 j ≤ 0 := fun j ↦ by simp [e, uEx]
  have hek0 : ∀ m < n, e (m + 1) 0 ≤ C₃ * ΔT₁ ^ (p + 1) + (1 + C₂ * ΔT₁) * e m 0 := by
    intro m hm
    have hsplit : pararealIter G F u₀ (seqTraj G u₀) 0 (m + 1) - uEx (m + 1) =
        (G m (pararealIter G F u₀ (seqTraj G u₀) 0 m) - G m (uEx m)) -
          (exactStep m (uEx m) - G m (uEx m)) := by
      simp only [pararealIter_zero, seqTraj_succ, uEx]; abel
    have hnorm : e (m + 1) 0 ≤
        ‖G m (pararealIter G F u₀ (seqTraj G u₀) 0 m) - G m (uEx m)‖ +
          ‖exactStep m (uEx m) - G m (uEx m)‖ := by
      dsimp only [e]; rw [hsplit]; exact norm_sub_le _ _
    linarith [hG_lip m hm (pararealIter G F u₀ (seqTraj G u₀) 0 m) (uEx m), hloc m hm]
  have hestep :=
    pararealIter_step_recurrence G F exactStep u₀ (seqTraj G u₀) hG_lip hdiff_lip hfine
  have hcomp := le_pararealRecurrence_of_le hα (by positivity) he0 hek0 hestep le_rfl k
  obtain ⟨α₀, hα₀_mem, hrec⟩ := pararealRecurrence_le hα hβ hγ hc n k
  exact ⟨α₀, hα₀_mem, hcomp.trans hrec⟩

/-- General two-level Parareal exponential error bound with non-exact fine solver `F` (uniform
fine-to-exact error `c` and exact propagator `exactStep`), for arbitrary `n, k : ℕ`. -/
theorem norm_pararealIter_sub_le (G F exactStep : ℕ → E → E) (u₀ : E) (p n k : ℕ)
    {C₁ C₂ C₃ ΔT₁ c : ℝ} (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hC₃ : 0 ≤ C₃) (hΔT : 0 ≤ ΔT₁)
    (hc : 0 ≤ c)
    (hG_lip : ∀ m < n, ∀ x y : E, ‖G m x - G m y‖ ≤ (1 + C₂ * ΔT₁) * ‖x - y‖)
    (hdiff_lip : ∀ m < n, ∀ x y : E,
      ‖(exactStep m x - G m x) - (exactStep m y - G m y)‖ ≤ C₁ * ΔT₁ ^ (p + 1) * ‖x - y‖)
    (hloc : ∀ m < n,
      ‖exactStep m (seqTraj exactStep u₀ m) - G m (seqTraj exactStep u₀ m)‖ ≤
        C₃ * ΔT₁ ^ (p + 1))
    (hfine : ∀ m < n, ∀ x : E, ‖F m x - exactStep m x‖ ≤ c) :
    ‖pararealIter G F u₀ (seqTraj G u₀) k n - seqTraj exactStep u₀ n‖ ≤
      C₃ * C₁ ^ k * (ΔT₁ ^ p * ((n : ℝ) * ΔT₁)) ^ (k + 1) / ((k + 1).factorial : ℝ) *
          Real.exp (C₂ * ((n - k - 1 : ℕ) : ℝ) * ΔT₁) +
        (n : ℝ) * c * Real.exp (C₂ * ((n - 1 : ℕ) : ℝ) * ΔT₁) *
          Real.exp (((n - 1 : ℕ) : ℝ) * (C₁ * ΔT₁ ^ (p + 1))) := by
  obtain ⟨α₀, hα₀_mem, hbin⟩ :=
    norm_pararealIter_sub_binomial_le G F exactStep u₀ p n k hC₁ hC₂ hC₃ hΔT hc
      hG_lip hdiff_lip hloc hfine
  have h1pC₂ : 0 ≤ 1 + C₂ * ΔT₁ := by positivity
  have h1_term :
      (n.choose (k + 1) : ℝ) * (C₃ * ΔT₁ ^ (p + 1)) * (C₁ * ΔT₁ ^ (p + 1)) ^ k *
          (1 + C₂ * ΔT₁) ^ (n - k - 1) ≤
        C₃ * C₁ ^ k * (ΔT₁ ^ p * ((n : ℝ) * ΔT₁)) ^ (k + 1) / ((k + 1).factorial : ℝ) *
          Real.exp (C₂ * ((n - k - 1 : ℕ) : ℝ) * ΔT₁) := by
    have hpow_re : (C₃ * ΔT₁ ^ (p + 1)) * (C₁ * ΔT₁ ^ (p + 1)) ^ k =
        C₃ * C₁ ^ k * (ΔT₁ ^ p) ^ (k + 1) * ΔT₁ ^ (k + 1) := by
      rw [mul_pow, ← pow_mul]
      calc C₃ * ΔT₁ ^ (p + 1) * (C₁ ^ k * ΔT₁ ^ ((p + 1) * k))
          = C₃ * C₁ ^ k * (ΔT₁ ^ (p + 1) * ΔT₁ ^ ((p + 1) * k)) := by ring
        _ = C₃ * C₁ ^ k * ΔT₁ ^ (p * (k + 1) + (k + 1)) := by
            rw [← pow_add, show (p + 1) + (p + 1) * k = p * (k + 1) + (k + 1) by ring]
        _ = C₃ * C₁ ^ k * (ΔT₁ ^ p) ^ (k + 1) * ΔT₁ ^ (k + 1) := by rw [pow_add, pow_mul]; ring
    have hchoose_le :
        (n.choose (k + 1) : ℝ) * (C₃ * ΔT₁ ^ (p + 1)) * (C₁ * ΔT₁ ^ (p + 1)) ^ k ≤
          C₃ * C₁ ^ k * (ΔT₁ ^ p * ((n : ℝ) * ΔT₁)) ^ (k + 1) / ((k + 1).factorial : ℝ) := by
      calc (n.choose (k + 1) : ℝ) * (C₃ * ΔT₁ ^ (p + 1)) * (C₁ * ΔT₁ ^ (p + 1)) ^ k
          = (C₃ * C₁ ^ k * (ΔT₁ ^ p) ^ (k + 1)) * ((n.choose (k + 1) : ℝ) * ΔT₁ ^ (k + 1)) := by
            rw [mul_assoc, hpow_re]; ring
        _ ≤ (C₃ * C₁ ^ k * (ΔT₁ ^ p) ^ (k + 1)) *
              (((n : ℝ) * ΔT₁) ^ (k + 1) / ((k + 1).factorial : ℝ)) :=
            mul_le_mul_of_nonneg_left (choose_mul_pow_le hΔT) (by positivity)
        _ = _ := by rw [mul_pow, mul_div_assoc']; ring
    have hexp_le : (1 + C₂ * ΔT₁) ^ (n - k - 1) ≤ Real.exp (C₂ * ((n - k - 1 : ℕ) : ℝ) * ΔT₁) :=
      (one_add_pow_le_exp h1pC₂ (n - k - 1)).trans_eq (by ring_nf)
    exact mul_le_mul hchoose_le hexp_le (by positivity) (by positivity)
  have h2_term :
      (n : ℝ) * c * (1 + C₂ * ΔT₁) ^ (n - 1) * (1 + α₀) ^ (n - 1) ≤
        (n : ℝ) * c * Real.exp (C₂ * ((n - 1 : ℕ) : ℝ) * ΔT₁) *
          Real.exp (((n - 1 : ℕ) : ℝ) * (C₁ * ΔT₁ ^ (p + 1))) := by
    have hexp1 : (1 + C₂ * ΔT₁) ^ (n - 1) ≤ Real.exp (C₂ * ((n - 1 : ℕ) : ℝ) * ΔT₁) :=
      (one_add_pow_le_exp h1pC₂ (n - 1)).trans_eq (by ring_nf)
    have hpow_α : (1 + α₀) ^ (n - 1) ≤ (1 + C₁ * ΔT₁ ^ (p + 1)) ^ (n - 1) :=
      pow_le_pow_left₀ (by linarith [hα₀_mem.1]) (by linarith [hα₀_mem.2]) (n - 1)
    have hexp2 := hpow_α.trans (one_add_pow_le_exp (by positivity) (n - 1))
    have h1pα₀ : 0 ≤ 1 + α₀ := by linarith [hα₀_mem.1]
    gcongr
  exact hbin.trans (add_le_add h1_term h2_term)

/-- Gander–Hairer superlinear two-level Parareal convergence theorem for `F = exactStep`. -/
theorem norm_pararealIter_sub_exactFine_le (G exactStep : ℕ → E → E) (u₀ : E) (p n k : ℕ)
    {C₁ C₂ C₃ ΔT₁ : ℝ} (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hC₃ : 0 ≤ C₃) (hΔT : 0 ≤ ΔT₁)
    (hG_lip : ∀ m < n, ∀ x y : E, ‖G m x - G m y‖ ≤ (1 + C₂ * ΔT₁) * ‖x - y‖)
    (hdiff_lip : ∀ m < n, ∀ x y : E,
      ‖(exactStep m x - G m x) - (exactStep m y - G m y)‖ ≤ C₁ * ΔT₁ ^ (p + 1) * ‖x - y‖)
    (hloc : ∀ m < n,
      ‖exactStep m (seqTraj exactStep u₀ m) - G m (seqTraj exactStep u₀ m)‖ ≤
        C₃ * ΔT₁ ^ (p + 1)) :
    ‖pararealIter G exactStep u₀ (seqTraj G u₀) k n - seqTraj exactStep u₀ n‖ ≤
      C₃ * C₁ ^ k * (ΔT₁ ^ p * ((n : ℝ) * ΔT₁)) ^ (k + 1) / ((k + 1).factorial : ℝ) *
        Real.exp (C₂ * ((n - k - 1 : ℕ) : ℝ) * ΔT₁) := by
  simpa using norm_pararealIter_sub_le G exactStep exactStep u₀ p n k hC₁ hC₂ hC₃ hΔT
    le_rfl hG_lip hdiff_lip hloc (fun _ _ _ ↦ by simp)

/-- Binomial two-level Parareal bound when the `k = 0` initial guess `yInit` (typically
`seqTraj G u₀`) satisfies `yInit 0 = u₀` and
`‖yInit m - seqTraj exactStep u₀ m‖ ≤ γ₀ * (1 + C₂ * ΔT₁) ^ m` (with Lipschitz defect `α` and
fine error `c`). -/
theorem norm_pararealIter_sub_binomial_of_init_le (G F exactStep : ℕ → E → E) (u₀ : E)
    (yInit : ℕ → E) (n k : ℕ) {α C₂ ΔT₁ γ₀ c : ℝ} (hα : 0 ≤ α) (hC₂ : 0 ≤ C₂) (hΔT : 0 ≤ ΔT₁)
    (hγ₀ : 0 ≤ γ₀) (hc : 0 ≤ c) (hy₀ : yInit 0 = u₀)
    (hG_lip : ∀ m < n, ∀ x y : E, ‖G m x - G m y‖ ≤ (1 + C₂ * ΔT₁) * ‖x - y‖)
    (hdiff_lip : ∀ m < n, ∀ x y : E,
      ‖(exactStep m x - G m x) - (exactStep m y - G m y)‖ ≤ α * ‖x - y‖)
    (hinit : ∀ m ≤ n, ‖yInit m - seqTraj exactStep u₀ m‖ ≤ γ₀ * (1 + C₂ * ΔT₁) ^ m)
    (hfine : ∀ m < n, ∀ x : E, ‖F m x - exactStep m x‖ ≤ c) :
    ‖pararealIter G F u₀ yInit k n - seqTraj exactStep u₀ n‖ ≤
      (n.choose k : ℝ) * γ₀ * α ^ k * (1 + C₂ * ΔT₁) ^ (n - k) +
        (n : ℝ) * c * (1 + C₂ * ΔT₁) ^ (n - 1) * (1 + α) ^ (n - 1) := by
  have hmax : max 1 (1 + C₂ * ΔT₁) = 1 + C₂ * ΔT₁ := max_eq_right (le_add_of_nonneg_right
    (mul_nonneg hC₂ hΔT))
  have _ := hy₀
  have hres := norm_pararealIter_sub_binomial_of_general_init_le G F exactStep u₀ yInit n k
    hα (by positivity) hγ₀ hc hG_lip hdiff_lip (fun m hm ↦ (hinit m hm).trans_eq (by rw [hmax]))
    hfine
  simpa only [hmax] using hres

/-- Exponential two-level Parareal bound on fixed horizon `n * ΔT₁ ≤ T` (`0 < ΔT₁`) from an
initial rollout error bound `γ₀ * (1 + C₂ * ΔT₁) ^ m` and step defect `α`, yielding the
`(α / ΔT₁) ^ k` scaling of Peddle–Haut–Wingate. -/
theorem norm_pararealIter_sub_of_init_le (G F exactStep : ℕ → E → E) (u₀ : E) (yInit : ℕ → E)
    (n k : ℕ) {α C₂ ΔT₁ T γ₀ c : ℝ} (hα : 0 ≤ α) (hC₂ : 0 ≤ C₂) (hΔT : 0 < ΔT₁) (hγ₀ : 0 ≤ γ₀)
    (hc : 0 ≤ c) (hy₀ : yInit 0 = u₀) (hnT : (n : ℝ) * ΔT₁ ≤ T)
    (hG_lip : ∀ m < n, ∀ x y : E, ‖G m x - G m y‖ ≤ (1 + C₂ * ΔT₁) * ‖x - y‖)
    (hdiff_lip : ∀ m < n, ∀ x y : E,
      ‖(exactStep m x - G m x) - (exactStep m y - G m y)‖ ≤ α * ‖x - y‖)
    (hinit : ∀ m ≤ n, ‖yInit m - seqTraj exactStep u₀ m‖ ≤ γ₀ * (1 + C₂ * ΔT₁) ^ m)
    (hfine : ∀ m < n, ∀ x : E, ‖F m x - exactStep m x‖ ≤ c) :
    ‖pararealIter G F u₀ yInit k n - seqTraj exactStep u₀ n‖ ≤
      γ₀ * (T * (α / ΔT₁)) ^ k / (k.factorial : ℝ) * Real.exp (C₂ * T) +
        (n : ℝ) * c * Real.exp (C₂ * T) * Real.exp (((n - 1 : ℕ) : ℝ) * α) := by
  have hbin := norm_pararealIter_sub_binomial_of_init_le G F exactStep u₀ yInit n k hα hC₂
    hΔT.le hγ₀ hc hy₀ hG_lip hdiff_lip hinit hfine
  have hT_nn : 0 ≤ T := (mul_nonneg (Nat.cast_nonneg n) hΔT.le).trans hnT
  have h1pC₂ : 0 ≤ 1 + C₂ * ΔT₁ := by positivity
  have hn_le : (n : ℝ) ≤ T / ΔT₁ := (le_div_iff₀ hΔT).mpr hnT
  have hnat_choose : k.factorial * n.choose k ≤ n ^ k := by
    rw [← Nat.descFactorial_eq_factorial_mul_choose]; exact Nat.descFactorial_le_pow n k
  have hchoose_le : (n.choose k : ℝ) ≤ (T / ΔT₁) ^ k / (k.factorial : ℝ) := by
    have hfac_pos : (0 : ℝ) < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
    have hch_n : (n.choose k : ℝ) ≤ (n : ℝ) ^ k / (k.factorial : ℝ) :=
      (le_div_iff₀' hfac_pos).mpr (by exact_mod_cast hnat_choose)
    exact hch_n.trans (div_le_div_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg n) hn_le k)
      hfac_pos.le)
  have hexp_sub : (1 + C₂ * ΔT₁) ^ (n - k) ≤ Real.exp (C₂ * T) := by
    refine (one_add_pow_le_exp h1pC₂ (n - k)).trans (Real.exp_le_exp.mpr ?_)
    have hnk : ((n - k : ℕ) : ℝ) ≤ n := Nat.cast_le.mpr (Nat.sub_le n k)
    calc ((n - k : ℕ) : ℝ) * (C₂ * ΔT₁)
        ≤ (n : ℝ) * (C₂ * ΔT₁) := mul_le_mul_of_nonneg_right hnk (by positivity)
      _ = C₂ * ((n : ℝ) * ΔT₁) := by ring
      _ ≤ C₂ * T := mul_le_mul_of_nonneg_left hnT hC₂
  have h1_term : (n.choose k : ℝ) * γ₀ * α ^ k * (1 + C₂ * ΔT₁) ^ (n - k) ≤
      γ₀ * (T * (α / ΔT₁)) ^ k / (k.factorial : ℝ) * Real.exp (C₂ * T) := by
    have hprod_le : (n.choose k : ℝ) * γ₀ * α ^ k ≤
        γ₀ * (T * (α / ΔT₁)) ^ k / (k.factorial : ℝ) := by
      calc (n.choose k : ℝ) * γ₀ * α ^ k
          = γ₀ * α ^ k * (n.choose k : ℝ) := by ring
        _ ≤ γ₀ * α ^ k * ((T / ΔT₁) ^ k / (k.factorial : ℝ)) :=
            mul_le_mul_of_nonneg_left hchoose_le (by positivity)
        _ = γ₀ * ((T / ΔT₁) * α) ^ k / (k.factorial : ℝ) := by rw [mul_pow]; ring
        _ = γ₀ * (T * (α / ΔT₁)) ^ k / (k.factorial : ℝ) := by
            rw [show (T / ΔT₁) * α = T * (α / ΔT₁) by ring]
    exact mul_le_mul hprod_le hexp_sub (by positivity) (by positivity)
  have h2_term : (n : ℝ) * c * (1 + C₂ * ΔT₁) ^ (n - 1) * (1 + α) ^ (n - 1) ≤
      (n : ℝ) * c * Real.exp (C₂ * T) * Real.exp (((n - 1 : ℕ) : ℝ) * α) := by
    have hexp1 : (1 + C₂ * ΔT₁) ^ (n - 1) ≤ Real.exp (C₂ * T) := by
      refine (one_add_pow_le_exp h1pC₂ (n - 1)).trans (Real.exp_le_exp.mpr ?_)
      have hn1 : ((n - 1 : ℕ) : ℝ) ≤ n := Nat.cast_le.mpr (Nat.sub_le n 1)
      calc ((n - 1 : ℕ) : ℝ) * (C₂ * ΔT₁)
          ≤ (n : ℝ) * (C₂ * ΔT₁) := mul_le_mul_of_nonneg_right hn1 (by positivity)
        _ = C₂ * ((n : ℝ) * ΔT₁) := by ring
        _ ≤ C₂ * T := mul_le_mul_of_nonneg_left hnT hC₂
    have hexp2 : (1 + α) ^ (n - 1) ≤ Real.exp (((n - 1 : ℕ) : ℝ) * α) :=
      one_add_pow_le_exp (by positivity) (n - 1)
    gcongr
  exact hbin.trans (add_le_add h1_term h2_term)

end TwoLevelNormed

/-! ### Multi-Level Parareal Algorithm and Inductive Error Theory -/

section MultilevelAlg

/-- Exact multi-level rollout matching the hierarchical offset indexing of `multilevelParareal`:
level `0` rolls out `E₀` via `seqTraj` from `offset` for `n` steps, and level `l + 1` rolls out
`n` coarse blocks of `N` level-`l` steps starting at `(offset + m) * N`. -/
@[expose] def exactMultilevelRollout {E : Type*} (E₀ : ℕ → E → E) (N : ℕ) : (l : ℕ) → ℕ → E → ℕ → E
  | 0, offset, u₀, n => seqTraj (fun m ↦ E₀ (offset + m)) u₀ n
  | l + 1, offset, u₀, n =>
    seqTraj (fun m x ↦ exactMultilevelRollout E₀ N l ((offset + m) * N) x N) u₀ n

lemma exactMultilevelRollout_def {E : Type*} (E₀ : ℕ → E → E) (N l offset : ℕ) (u₀ : E)
    (n : ℕ) :
    exactMultilevelRollout E₀ N l offset u₀ n =
      match l with
      | 0 => seqTraj (fun m ↦ E₀ (offset + m)) u₀ n
      | j + 1 =>
        seqTraj (fun m x ↦ exactMultilevelRollout E₀ N j ((offset + m) * N) x N) u₀ n := by
  cases l <;> rfl

@[simp, grind =] lemma exactMultilevelRollout_zero {E : Type*} (E₀ : ℕ → E → E) (N offset : ℕ)
    (u₀ : E) (n : ℕ) :
    exactMultilevelRollout E₀ N 0 offset u₀ n = seqTraj (fun m ↦ E₀ (offset + m)) u₀ n := rfl

@[simp, grind =] lemma exactMultilevelRollout_succ {E : Type*} (E₀ : ℕ → E → E) (N l offset : ℕ)
    (u₀ : E) (n : ℕ) :
    exactMultilevelRollout E₀ N (l + 1) offset u₀ n =
      seqTraj (fun m x ↦ exactMultilevelRollout E₀ N l ((offset + m) * N) x N) u₀ n := rfl

/-- Exact hierarchical rollout across `l` coarsening levels of factor `N` coincides with the
flattened fine rollout `seqTraj` of length `n * N ^ l` starting at step index `offset * N ^ l`. -/
theorem exactMultilevelRollout_eq_seqTraj {E : Type*} (E₀ : ℕ → E → E) (N l offset : ℕ)
    (u₀ : E) (n : ℕ) :
    exactMultilevelRollout E₀ N l offset u₀ n =
      seqTraj (fun m ↦ E₀ (offset * N ^ l + m)) u₀ (n * N ^ l) := by
  induction l generalizing offset u₀ n with
  | zero => simp
  | succ l ih =>
    rw [exactMultilevelRollout_succ]
    induction n with
    | zero => simp
    | succ m ihm =>
      rw [seqTraj_succ, ihm, ih ((offset + m) * N)]
      have hadd : (m + 1) * N ^ (l + 1) = m * N ^ (l + 1) + N * N ^ l := by
        rw [pow_succ']; ring
      rw [hadd, seqTraj_add]
      refine seqTraj_congr_fun (fun r _ _ ↦ ?_) le_rfl
      rw [show (offset + m) * N * N ^ l + r = offset * N ^ (l + 1) + (m * N ^ (l + 1) + r) by
        rw [pow_succ']; ring]

variable {E : Type*} [AddCommGroup E]

/-- Recursive multi-level Parareal solver: level `0` rolls out `F₀` from `offset` for `n` steps,
and level `l + 1` runs `iters (l + 1)` iterations of `pararealIter` using coarse propagator
`fun m ↦ G (l + 1) (offset + m)` and fine propagator
`fun m x ↦ multilevelParareal G F₀ N iters l ((offset + m) * N) x N`. -/
@[expose] def multilevelParareal (G : ℕ → ℕ → E → E) (F₀ : ℕ → E → E) (N : ℕ) (iters : ℕ → ℕ) :
    (l : ℕ) → ℕ → E → ℕ → E
  | 0, offset, u₀, n => seqTraj (fun m ↦ F₀ (offset + m)) u₀ n
  | l + 1, offset, u₀, n =>
    pararealIter (fun m ↦ G (l + 1) (offset + m))
      (fun m x ↦ multilevelParareal G F₀ N iters l ((offset + m) * N) x N)
      u₀ (seqTraj (fun m ↦ G (l + 1) (offset + m)) u₀) (iters (l + 1)) n

lemma multilevelParareal_def (G : ℕ → ℕ → E → E) (F₀ : ℕ → E → E) (N : ℕ) (iters : ℕ → ℕ)
    (l offset : ℕ) (u₀ : E) (n : ℕ) :
    multilevelParareal G F₀ N iters l offset u₀ n =
      match l with
      | 0 => seqTraj (fun m ↦ F₀ (offset + m)) u₀ n
      | j + 1 =>
        pararealIter (fun m ↦ G (j + 1) (offset + m))
          (fun m x ↦ multilevelParareal G F₀ N iters j ((offset + m) * N) x N)
          u₀ (seqTraj (fun m ↦ G (j + 1) (offset + m)) u₀) (iters (j + 1)) n := by
  cases l <;> rfl

@[simp, grind =] lemma multilevelParareal_zero (G : ℕ → ℕ → E → E) (F₀ : ℕ → E → E) (N : ℕ)
    (iters : ℕ → ℕ) (offset : ℕ) (u₀ : E) (n : ℕ) :
    multilevelParareal G F₀ N iters 0 offset u₀ n =
      seqTraj (fun m ↦ F₀ (offset + m)) u₀ n := rfl

@[simp, grind =] lemma multilevelParareal_succ (G : ℕ → ℕ → E → E) (F₀ : ℕ → E → E) (N : ℕ)
    (iters : ℕ → ℕ) (l offset : ℕ) (u₀ : E) (n : ℕ) :
    multilevelParareal G F₀ N iters (l + 1) offset u₀ n =
      pararealIter (fun m ↦ G (l + 1) (offset + m))
        (fun m x ↦ multilevelParareal G F₀ N iters l ((offset + m) * N) x N)
        u₀ (seqTraj (fun m ↦ G (l + 1) (offset + m)) u₀) (iters (l + 1)) n := rfl

@[simp, grind =] lemma multilevelParareal_apply_zero (G : ℕ → ℕ → E → E) (F₀ : ℕ → E → E) (N : ℕ)
    (iters : ℕ → ℕ) (l offset : ℕ) (u₀ : E) :
    multilevelParareal G F₀ N iters l offset u₀ 0 = u₀ := by
  cases l with
  | zero => rfl
  | succ l => rw [multilevelParareal_succ, pararealIter_seqTraj_zero_right]

/-- Exact finite-step termination of `multilevelParareal` when `F₀ = E₀` and `N ≤ iters j` on
every active level `1 ≤ j ≤ l`. -/
theorem multilevelParareal_eq_exact_of_le (G : ℕ → ℕ → E → E) (F₀ E₀ : ℕ → E → E) (N : ℕ)
    (iters : ℕ → ℕ) (l : ℕ) (hF : F₀ = E₀)
    (hiters : ∀ j ∈ Finset.Icc 1 l, N ≤ iters j) (offset : ℕ) (u₀ : E) {n : ℕ} (hn : n ≤ N) :
    multilevelParareal G F₀ N iters l offset u₀ n =
      exactMultilevelRollout E₀ N l offset u₀ n := by
  subst hF
  induction l generalizing offset u₀ n with
  | zero => rfl
  | succ l ih =>
    have hiters_sub : ∀ j ∈ Finset.Icc 1 l, N ≤ iters j :=
      fun j hj ↦ hiters j (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hj).1,
        (Finset.mem_Icc.mp hj).2.trans (Nat.le_succ l)⟩)
    rw [multilevelParareal_succ, exactMultilevelRollout_succ]
    have hstep_eq :
        (fun m x ↦ multilevelParareal G F₀ N iters l ((offset + m) * N) x N) =
          fun m x ↦ exactMultilevelRollout F₀ N l ((offset + m) * N) x N := by
      ext m x; exact ih hiters_sub ((offset + m) * N) x le_rfl
    rw [hstep_eq]
    exact pararealIter_seqTraj_eq_seqTraj_of_le _ _ _
      (hn.trans (hiters (l + 1) (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)))

end MultilevelAlg

section MultilevelInduction

private lemma multilevel_unroll_step (E A : ℕ → ℝ) (δ₀ : ℝ) (l : ℕ) :
    E (l + 1) + A (l + 1) *
        (∑ j ∈ Finset.Icc 1 l, E j * ∏ m ∈ Finset.Icc (j + 1) l, A m +
          δ₀ * ∏ j ∈ Finset.Icc 1 l, A j) =
      ∑ j ∈ Finset.Icc 1 (l + 1), E j * ∏ m ∈ Finset.Icc (j + 1) (l + 1), A m +
        δ₀ * ∏ j ∈ Finset.Icc 1 (l + 1), A j := by
  rw [mul_add, Finset.mul_sum, Finset.sum_Icc_succ_top (by omega : 1 ≤ l + 1),
    Finset.prod_Icc_succ_top (by omega : 1 ≤ l + 1),
    Finset.Icc_eq_empty (by omega : ¬ l + 1 + 1 ≤ l + 1), Finset.prod_empty, mul_one, ← add_assoc]
  congr 1
  · rw [add_comm (E (l + 1)), add_left_inj]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.prod_Icc_succ_top (Nat.succ_le_of_lt (Nat.lt_succ_of_le (Finset.mem_Icc.mp hj).2))]
    ring
  · ring

/-- Unrolling of `e (l + 1) n ≤ E (l + 1) + A (l + 1) * e l N` (with `e 0 N ≤ δ₀` and
`0 ≤ A (l + 1)`) at `n = N` across arbitrary level `l`. -/
theorem multilevel_induction_le {e : ℕ → ℕ → ℝ} {E A : ℕ → ℝ} {δ₀ : ℝ} {N : ℕ}
    (he0 : e 0 N ≤ δ₀) (hA : ∀ l, 0 ≤ A (l + 1))
    (hstep : ∀ l n, n ≤ N → e (l + 1) n ≤ E (l + 1) + A (l + 1) * e l N) (l : ℕ) :
    e l N ≤
      ∑ j ∈ Finset.Icc 1 l, E j * ∏ m ∈ Finset.Icc (j + 1) l, A m +
        δ₀ * ∏ j ∈ Finset.Icc 1 l, A j := by
  induction l with
  | zero => simpa using he0
  | succ l ih =>
    have h1 : e (l + 1) N ≤ E (l + 1) + A (l + 1) * e l N := hstep l N le_rfl
    have h2 : E (l + 1) + A (l + 1) * e l N ≤
        E (l + 1) + A (l + 1) *
          (∑ j ∈ Finset.Icc 1 l, E j * ∏ m ∈ Finset.Icc (j + 1) l, A m +
            δ₀ * ∏ j ∈ Finset.Icc 1 l, A j) := by gcongr; exact hA l
    exact (h1.trans h2).trans_eq (multilevel_unroll_step E A δ₀ l)

end MultilevelInduction

section MultilevelError

/-- Single-level binomial Parareal homogeneous error term at step `ΔT`, order `p`, block size
`N`, and iteration count `k`. -/
@[expose] def levelBinomErrorTerm (C₁ C₂ C₃ ΔT : ℝ) (p N k : ℕ) : ℝ :=
  (N.choose (k + 1) : ℝ) * (C₃ * ΔT ^ (p + 1)) * (C₁ * ΔT ^ (p + 1)) ^ k *
    (1 + C₂ * ΔT) ^ (N - k - 1)

lemma levelBinomErrorTerm_def (C₁ C₂ C₃ ΔT : ℝ) (p N k : ℕ) :
    levelBinomErrorTerm C₁ C₂ C₃ ΔT p N k =
      (N.choose (k + 1) : ℝ) * (C₃ * ΔT ^ (p + 1)) * (C₁ * ΔT ^ (p + 1)) ^ k *
        (1 + C₂ * ΔT) ^ (N - k - 1) := rfl

lemma levelBinomErrorTerm_apply (C₁ C₂ C₃ ΔT : ℝ) (p N k : ℕ) :
    levelBinomErrorTerm C₁ C₂ C₃ ΔT p N k =
      (N.choose (k + 1) : ℝ) * (C₃ * ΔT ^ (p + 1)) * (C₁ * ΔT ^ (p + 1)) ^ k *
        (1 + C₂ * ΔT) ^ (N - k - 1) := rfl

/-- Single-level binomial fine-solver error amplification factor
`N * (1 + C₂ * ΔT) ^ (N - 1) * (1 + α₀) ^ (N - 1)`. -/
@[expose] def levelBinomAmpFactor (C₂ ΔT α₀ : ℝ) (N : ℕ) : ℝ :=
  (N : ℝ) * (1 + C₂ * ΔT) ^ (N - 1) * (1 + α₀) ^ (N - 1)

lemma levelBinomAmpFactor_def (C₂ ΔT α₀ : ℝ) (N : ℕ) :
    levelBinomAmpFactor C₂ ΔT α₀ N =
      (N : ℝ) * (1 + C₂ * ΔT) ^ (N - 1) * (1 + α₀) ^ (N - 1) := rfl

lemma levelBinomAmpFactor_apply (C₂ ΔT α₀ : ℝ) (N : ℕ) :
    levelBinomAmpFactor C₂ ΔT α₀ N =
      (N : ℝ) * (1 + C₂ * ΔT) ^ (N - 1) * (1 + α₀) ^ (N - 1) := rfl

/-- Single-level Parareal exponential homogeneous error term at coarse step `ΔT`, order `p`,
block size `N`, and iteration count `k`. -/
@[expose] noncomputable def levelErrorTerm (C₁ C₂ C₃ ΔT : ℝ) (p N k : ℕ) : ℝ :=
  C₃ * C₁ ^ k * (ΔT ^ p * ((N : ℝ) * ΔT)) ^ (k + 1) / ((k + 1).factorial : ℝ) *
    Real.exp (C₂ * ((N - k - 1 : ℕ) : ℝ) * ΔT)

lemma levelErrorTerm_def (C₁ C₂ C₃ ΔT : ℝ) (p N k : ℕ) :
    levelErrorTerm C₁ C₂ C₃ ΔT p N k =
      C₃ * C₁ ^ k * (ΔT ^ p * ((N : ℝ) * ΔT)) ^ (k + 1) / ((k + 1).factorial : ℝ) *
        Real.exp (C₂ * ((N - k - 1 : ℕ) : ℝ) * ΔT) := rfl

lemma levelErrorTerm_apply (C₁ C₂ C₃ ΔT : ℝ) (p N k : ℕ) :
    levelErrorTerm C₁ C₂ C₃ ΔT p N k =
      C₃ * C₁ ^ k * (ΔT ^ p * ((N : ℝ) * ΔT)) ^ (k + 1) / ((k + 1).factorial : ℝ) *
        Real.exp (C₂ * ((N - k - 1 : ℕ) : ℝ) * ΔT) := rfl

/-- Single-level Parareal exponential fine-solver error amplification factor at coarse step `ΔT`,
order `p`, and block size `N`. -/
@[expose] noncomputable def levelAmpFactor (C₁ C₂ ΔT : ℝ) (p N : ℕ) : ℝ :=
  (N : ℝ) * Real.exp (C₂ * ((N - 1 : ℕ) : ℝ) * ΔT) *
    Real.exp (((N - 1 : ℕ) : ℝ) * (C₁ * ΔT ^ (p + 1)))

lemma levelAmpFactor_def (C₁ C₂ ΔT : ℝ) (p N : ℕ) :
    levelAmpFactor C₁ C₂ ΔT p N =
      (N : ℝ) * Real.exp (C₂ * ((N - 1 : ℕ) : ℝ) * ΔT) *
        Real.exp (((N - 1 : ℕ) : ℝ) * (C₁ * ΔT ^ (p + 1))) := rfl

lemma levelAmpFactor_apply (C₁ C₂ ΔT : ℝ) (p N : ℕ) :
    levelAmpFactor C₁ C₂ ΔT p N =
      (N : ℝ) * Real.exp (C₂ * ((N - 1 : ℕ) : ℝ) * ΔT) *
        Real.exp (((N - 1 : ℕ) : ℝ) * (C₁ * ΔT ^ (p + 1))) := rfl

/-- Monotonicity of `levelBinomErrorTerm` in step count `n ≤ N` (`0 ≤ C₁, C₂, C₃, ΔT`). -/
theorem levelBinomErrorTerm_le_of_le {C₁ C₂ C₃ ΔT : ℝ} (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hC₃ : 0 ≤ C₃) (hΔT : 0 ≤ ΔT) {p n N k : ℕ} (hn : n ≤ N) :
    levelBinomErrorTerm C₁ C₂ C₃ ΔT p n k ≤ levelBinomErrorTerm C₁ C₂ C₃ ΔT p N k := by
  dsimp only [levelBinomErrorTerm]
  have h1p : 1 ≤ 1 + C₂ * ΔT := le_add_of_nonneg_right (by positivity)
  have hpow : (1 + C₂ * ΔT) ^ (n - k - 1) ≤ (1 + C₂ * ΔT) ^ (N - k - 1) :=
    pow_le_pow_right₀ h1p (by omega)
  have hch : (n.choose (k + 1) : ℝ) ≤ (N.choose (k + 1) : ℝ) :=
    Nat.cast_le.mpr (Nat.choose_le_choose (k + 1) hn)
  gcongr

private def errRecurSeq (E A : ℕ → ℝ) (δ₀ : ℝ) : ℕ → ℝ
  | 0 => δ₀
  | l + 1 => E (l + 1) + A (l + 1) * errRecurSeq E A δ₀ l

variable {E : Type*} [NormedAddCommGroup E]

/-- Direct multi-level Parareal binomial error theorem on `multilevelParareal` relative to exact
sub-step propagators `E₀ : ℕ → E → E` for any active level `1 ≤ l` and `n ≤ N`, with
`(n.choose ...)` at top level `l` and `(N.choose ...)` on finer levels `1 ≤ j < l`. -/
theorem multilevelParareal_norm_sub_binomial_le (G : ℕ → ℕ → E → E) (F₀ E₀ : ℕ → E → E) (N l : ℕ)
    (iters : ℕ → ℕ) (C₁ C₂ C₃ ΔT : ℕ → ℝ) (p : ℕ → ℕ) (δ₀ : ℝ) (hl : 1 ≤ l) (hδ₀ : 0 ≤ δ₀)
    (hC₁ : ∀ j ∈ Finset.Icc 1 l, 0 ≤ C₁ j) (hC₂ : ∀ j ∈ Finset.Icc 1 l, 0 ≤ C₂ j)
    (hC₃ : ∀ j ∈ Finset.Icc 1 l, 0 ≤ C₃ j) (hΔT : ∀ j ∈ Finset.Icc 1 l, 0 ≤ ΔT j)
    (hlevel0 : ∀ offset x,
      ‖seqTraj (fun m ↦ F₀ (offset + m)) x N - seqTraj (fun m ↦ E₀ (offset + m)) x N‖ ≤ δ₀)
    (hG_lip : ∀ j ∈ Finset.Icc 1 l, ∀ (m : ℕ) (x y : E),
      ‖G j m x - G j m y‖ ≤ (1 + C₂ j * ΔT j) * ‖x - y‖)
    (hdiff_lip : ∀ j ∈ Finset.Icc 1 l, ∀ (m : ℕ) (x y : E),
      ‖(exactMultilevelRollout E₀ N (j - 1) (m * N) x N - G j m x) -
          (exactMultilevelRollout E₀ N (j - 1) (m * N) y N - G j m y)‖ ≤
        C₁ j * ΔT j ^ (p j + 1) * ‖x - y‖)
    (hloc : ∀ j ∈ Finset.Icc 1 l, ∀ (m : ℕ) (x : E),
      ‖exactMultilevelRollout E₀ N (j - 1) (m * N) x N - G j m x‖ ≤ C₃ j * ΔT j ^ (p j + 1))
    (offset : ℕ) (u₀ : E) {n : ℕ} (hn : n ≤ N) :
    ∃ α₀ : ℕ → ℝ, (∀ j ∈ Finset.Icc 1 l, α₀ j ∈ Set.Icc 0 (C₁ j * ΔT j ^ (p j + 1))) ∧
      ‖multilevelParareal G F₀ N iters l offset u₀ n -
          exactMultilevelRollout E₀ N l offset u₀ n‖ ≤
        ∑ j ∈ Finset.Icc 1 l,
          levelBinomErrorTerm (C₁ j) (C₂ j) (C₃ j) (ΔT j) (p j) (if j = l then n else N)
              (iters j) *
            ∏ m ∈ Finset.Icc (j + 1) l, levelBinomAmpFactor (C₂ m) (ΔT m) (α₀ m) N +
          δ₀ * ∏ j ∈ Finset.Icc 1 l, levelBinomAmpFactor (C₂ j) (ΔT j) (α₀ j) N := by
  let Eterm : ℕ → ℝ := fun j ↦
    levelBinomErrorTerm (C₁ j) (C₂ j) (C₃ j) (ΔT j) (p j) (if j = l then n else N) (iters j)
  let α₀ : ℕ → ℝ := fun j ↦ C₁ j * ΔT j ^ (p j + 1)
  have hα₀_mem : ∀ j ∈ Finset.Icc 1 l, α₀ j ∈ Set.Icc 0 (C₁ j * ΔT j ^ (p j + 1)) :=
    fun j hj ↦ by have := hC₁ _ hj; have := hΔT _ hj; exact ⟨by positivity, le_rfl⟩
  let Aterm : ℕ → ℝ := fun j ↦
    if 1 ≤ j ∧ j ≤ l then levelBinomAmpFactor (C₂ j) (ΔT j) (α₀ j) N else 0
  let err := errRecurSeq Eterm Aterm δ₀
  have herr_nn : ∀ j, j ≤ l → 0 ≤ err j := by
    intro j hj; induction j with
    | zero => exact hδ₀
    | succ j ih =>
      have hj1 : j + 1 ∈ Finset.Icc 1 l := Finset.mem_Icc.mpr ⟨by omega, hj⟩
      have hEj : 0 ≤ Eterm (j + 1) := by
        dsimp only [Eterm, levelBinomErrorTerm]
        have := hC₁ _ hj1; have := hC₂ _ hj1; have := hC₃ _ hj1; have := hΔT _ hj1; positivity
      have hAj : 0 ≤ Aterm (j + 1) := by
        dsimp only [Aterm]; rw [ite_eq_left_iff.mpr (fun h ↦ (h ⟨by omega, hj⟩).elim)]
        dsimp only [levelBinomAmpFactor]
        have := hC₁ _ hj1; have := hC₂ _ hj1; have := hΔT _ hj1
        have := (hα₀_mem _ hj1).1; positivity
      exact add_nonneg hEj (mul_nonneg hAj (ih (by omega)))
  have hind : ∀ j, j ≤ l → ∀ off u m, m ≤ N → (j = 0 → m = N) →
      (j < l → m = N) → (j = l → m ≤ N) → (j = l → m ≤ n) →
      ‖multilevelParareal G F₀ N iters j off u m -
          exactMultilevelRollout E₀ N j off u m‖ ≤ err j := by
    intro j; induction j with
    | zero =>
      intro _ off u m _ hm0 _ _ _; obtain rfl := hm0 rfl
      exact hlevel0 off u
    | succ j ih =>
      intro hj off u m hm _ hj_top _ hj_n
      have hj1 : j + 1 ∈ Finset.Icc 1 l := Finset.mem_Icc.mpr ⟨by omega, hj⟩
      have hfine_le : ∀ r < m, ∀ x : E,
          ‖multilevelParareal G F₀ N iters j ((off + r) * N) x N -
              exactMultilevelRollout E₀ N j ((off + r) * N) x N‖ ≤ err j :=
        fun r _ x ↦ ih (by omega) ((off + r) * N) x N le_rfl (fun _ ↦ rfl) (fun _ ↦ rfl)
          (fun h ↦ absurd h (by omega)) (fun h ↦ absurd h (by omega))
      have h2 := norm_pararealIter_sub_binomial_le (fun r ↦ G (j + 1) (off + r))
        (fun r x ↦ multilevelParareal G F₀ N iters j ((off + r) * N) x N)
        (fun r x ↦ exactMultilevelRollout E₀ N j ((off + r) * N) x N)
        u (p (j + 1)) m (iters (j + 1))
        (hC₁ _ hj1) (hC₂ _ hj1) (hC₃ _ hj1) (hΔT _ hj1) (herr_nn j (by omega))
        (fun r _ x y ↦ hG_lip _ hj1 (off + r) x y)
        (fun r _ x y ↦ by simpa using hdiff_lip _ hj1 (off + r) x y)
        (fun r _ ↦ by simpa using hloc _ hj1 (off + r) _) hfine_le
      obtain ⟨α', hα'_mem, hbin⟩ := h2
      have hc1 := hC₁ _ hj1; have hc2 := hC₂ _ hj1; have hc3 := hC₃ _ hj1; have hd := hΔT _ hj1
      have hE_eq :
          (m.choose (iters (j + 1) + 1) : ℝ) * (C₃ (j + 1) * ΔT (j + 1) ^ (p (j + 1) + 1)) *
              (C₁ (j + 1) * ΔT (j + 1) ^ (p (j + 1) + 1)) ^ iters (j + 1) *
              (1 + C₂ (j + 1) * ΔT (j + 1)) ^ (m - iters (j + 1) - 1) ≤
            Eterm (j + 1) := by
        dsimp only [Eterm]
        split_ifs with htop
        · have hmn : m ≤ n := hj_n htop
          exact levelBinomErrorTerm_le_of_le hc1 hc2 hc3 hd hmn
        · obtain rfl : m = N := hj_top (by omega); exact le_rfl
      have hA_mono :
          (m : ℝ) * err j * (1 + C₂ (j + 1) * ΔT (j + 1)) ^ (m - 1) * (1 + α') ^ (m - 1) ≤
            Aterm (j + 1) * err j := by
        dsimp only [Aterm]
        rw [ite_eq_left_iff.mpr (fun h ↦ (h ⟨by omega, hj⟩).elim), levelBinomAmpFactor_apply]
        have hsub : m - 1 ≤ N - 1 := by omega
        have h1pC₂ : 1 ≤ 1 + C₂ (j + 1) * ΔT (j + 1) := le_add_of_nonneg_right (by positivity)
        have h1pα' : 0 ≤ 1 + α' := by linarith [hα'_mem.1]
        have h1pα₀ : 1 ≤ 1 + α₀ (j + 1) := le_add_of_nonneg_right (hα₀_mem _ hj1).1
        have herr_j := herr_nn j (by omega)
        have hpowC₂ : (1 + C₂ (j + 1) * ΔT (j + 1)) ^ (m - 1) ≤
            (1 + C₂ (j + 1) * ΔT (j + 1)) ^ (N - 1) := pow_le_pow_right₀ h1pC₂ hsub
        have hpowα : (1 + α') ^ (m - 1) ≤ (1 + α₀ (j + 1)) ^ (N - 1) :=
          (pow_le_pow_left₀ h1pα' (by linarith [hα'_mem.2]) (m - 1)).trans
            (pow_le_pow_right₀ h1pα₀ hsub)
        calc (m : ℝ) * err j * (1 + C₂ (j + 1) * ΔT (j + 1)) ^ (m - 1) * (1 + α') ^ (m - 1)
            ≤ (N : ℝ) * err j * (1 + C₂ (j + 1) * ΔT (j + 1)) ^ (N - 1) *
                (1 + α₀ (j + 1)) ^ (N - 1) := by gcongr
          _ = _ := by ring
      exact (hbin.trans (add_le_add hE_eq hA_mono)).trans_eq rfl
  have hbound := hind l le_rfl offset u₀ n hn (fun h0 ↦ absurd h0 (by omega))
    (fun hlt ↦ absurd hlt (lt_irrefl l)) (fun _ ↦ hn) (fun _ ↦ le_rfl)
  have hunroll := multilevel_induction_le (e := fun j _ ↦ err j) (E := Eterm) (A := Aterm)
    (δ₀ := δ₀) (N := N) le_rfl (fun j ↦ by
      dsimp only [Aterm]; split_ifs with h
      · have hj1 : j + 1 ∈ Finset.Icc 1 l := Finset.mem_Icc.mpr ⟨h.1, h.2⟩
        dsimp only [levelBinomAmpFactor]
        have := hC₂ _ hj1; have := hΔT _ hj1; have := (hα₀_mem _ hj1).1; positivity
      · exact le_rfl)
    (fun _ _ _ ↦ le_rfl) l
  refine ⟨α₀, hα₀_mem, hbound.trans (hunroll.trans_eq ?_)⟩
  congr 1
  · refine Finset.sum_congr rfl fun j _ ↦ ?_; congr 1
    refine Finset.prod_congr rfl fun m hm ↦ ?_
    have hm_mem := Finset.mem_Icc.mp hm
    dsimp only [Aterm]; rw [ite_eq_left_iff.mpr (fun h ↦ (h ⟨by omega, hm_mem.2⟩).elim)]
  · congr 1; refine Finset.prod_congr rfl fun j hj ↦ ?_
    dsimp only [Aterm]; rw [ite_eq_left_iff.mpr (fun h ↦ (h (Finset.mem_Icc.mp hj)).elim)]

/-- Direct multi-level Parareal exponential error theorem on `multilevelParareal` relative to
exact sub-step propagators `E₀ : ℕ → E → E` for any active level `1 ≤ l` and `n ≤ N`. -/
theorem multilevelParareal_norm_sub_le (G : ℕ → ℕ → E → E) (F₀ E₀ : ℕ → E → E) (N l : ℕ)
    (iters : ℕ → ℕ) (C₁ C₂ C₃ ΔT : ℕ → ℝ) (p : ℕ → ℕ) (δ₀ : ℝ) (hl : 1 ≤ l) (hδ₀ : 0 ≤ δ₀)
    (hC₁ : ∀ j ∈ Finset.Icc 1 l, 0 ≤ C₁ j) (hC₂ : ∀ j ∈ Finset.Icc 1 l, 0 ≤ C₂ j)
    (hC₃ : ∀ j ∈ Finset.Icc 1 l, 0 ≤ C₃ j) (hΔT : ∀ j ∈ Finset.Icc 1 l, 0 ≤ ΔT j)
    (hlevel0 : ∀ offset x,
      ‖seqTraj (fun m ↦ F₀ (offset + m)) x N - seqTraj (fun m ↦ E₀ (offset + m)) x N‖ ≤ δ₀)
    (hG_lip : ∀ j ∈ Finset.Icc 1 l, ∀ (m : ℕ) (x y : E),
      ‖G j m x - G j m y‖ ≤ (1 + C₂ j * ΔT j) * ‖x - y‖)
    (hdiff_lip : ∀ j ∈ Finset.Icc 1 l, ∀ (m : ℕ) (x y : E),
      ‖(exactMultilevelRollout E₀ N (j - 1) (m * N) x N - G j m x) -
          (exactMultilevelRollout E₀ N (j - 1) (m * N) y N - G j m y)‖ ≤
        C₁ j * ΔT j ^ (p j + 1) * ‖x - y‖)
    (hloc : ∀ j ∈ Finset.Icc 1 l, ∀ (m : ℕ) (x : E),
      ‖exactMultilevelRollout E₀ N (j - 1) (m * N) x N - G j m x‖ ≤ C₃ j * ΔT j ^ (p j + 1))
    (offset : ℕ) (u₀ : E) {n : ℕ} (hn : n ≤ N) :
    ‖multilevelParareal G F₀ N iters l offset u₀ n -
        exactMultilevelRollout E₀ N l offset u₀ n‖ ≤
      ∑ j ∈ Finset.Icc 1 l,
        levelErrorTerm (C₁ j) (C₂ j) (C₃ j) (ΔT j) (p j) N (iters j) *
          ∏ m ∈ Finset.Icc (j + 1) l, levelAmpFactor (C₁ m) (C₂ m) (ΔT m) (p m) N +
        δ₀ * ∏ j ∈ Finset.Icc 1 l, levelAmpFactor (C₁ j) (C₂ j) (ΔT j) (p j) N := by
  obtain ⟨α₀, hα₀_mem, hbin⟩ := multilevelParareal_norm_sub_binomial_le G F₀ E₀ N l iters
    C₁ C₂ C₃ ΔT p δ₀ hl hδ₀ hC₁ hC₂ hC₃ hΔT hlevel0 hG_lip hdiff_lip hloc offset u₀ hn
  have hE_le : ∀ j ∈ Finset.Icc 1 l,
      levelBinomErrorTerm (C₁ j) (C₂ j) (C₃ j) (ΔT j) (p j) (if j = l then n else N) (iters j) ≤
        levelErrorTerm (C₁ j) (C₂ j) (C₃ j) (ΔT j) (p j) N (iters j) := by
    intro j hj
    have hc1 := hC₁ _ hj; have hc2 := hC₂ _ hj; have hc3 := hC₃ _ hj; have hd := hΔT _ hj
    have h1 : levelBinomErrorTerm (C₁ j) (C₂ j) (C₃ j) (ΔT j) (p j) (if j = l then n else N)
        (iters j) ≤ levelBinomErrorTerm (C₁ j) (C₂ j) (C₃ j) (ΔT j) (p j) N (iters j) := by
      split_ifs
      · exact levelBinomErrorTerm_le_of_le hc1 hc2 hc3 hd hn
      · exact le_rfl
    refine h1.trans ?_
    dsimp only [levelBinomErrorTerm, levelErrorTerm]
    have hpow_re : (C₃ j * ΔT j ^ (p j + 1)) * (C₁ j * ΔT j ^ (p j + 1)) ^ iters j =
        C₃ j * C₁ j ^ iters j * (ΔT j ^ p j) ^ (iters j + 1) * ΔT j ^ (iters j + 1) := by
      rw [mul_pow, ← pow_mul]
      calc C₃ j * ΔT j ^ (p j + 1) * (C₁ j ^ iters j * ΔT j ^ ((p j + 1) * iters j))
          = C₃ j * C₁ j ^ iters j * (ΔT j ^ (p j + 1) * ΔT j ^ ((p j + 1) * iters j)) := by ring
        _ = C₃ j * C₁ j ^ iters j * ΔT j ^ (p j * (iters j + 1) + (iters j + 1)) := by
            rw [← pow_add, show (p j + 1) + (p j + 1) * iters j =
              p j * (iters j + 1) + (iters j + 1) by ring]
        _ = C₃ j * C₁ j ^ iters j * (ΔT j ^ p j) ^ (iters j + 1) * ΔT j ^ (iters j + 1) := by
            rw [pow_add, pow_mul]; ring
    have hch_le : (N.choose (iters j + 1) : ℝ) * (C₃ j * ΔT j ^ (p j + 1)) *
          (C₁ j * ΔT j ^ (p j + 1)) ^ iters j ≤
        C₃ j * C₁ j ^ iters j * (ΔT j ^ p j * ((N : ℝ) * ΔT j)) ^ (iters j + 1) /
          ((iters j + 1).factorial : ℝ) := by
      calc (N.choose (iters j + 1) : ℝ) * (C₃ j * ΔT j ^ (p j + 1)) *
              (C₁ j * ΔT j ^ (p j + 1)) ^ iters j
          = (C₃ j * C₁ j ^ iters j * (ΔT j ^ p j) ^ (iters j + 1)) *
              ((N.choose (iters j + 1) : ℝ) * ΔT j ^ (iters j + 1)) := by
            rw [mul_assoc, hpow_re]; ring
        _ ≤ (C₃ j * C₁ j ^ iters j * (ΔT j ^ p j) ^ (iters j + 1)) *
              (((N : ℝ) * ΔT j) ^ (iters j + 1) / ((iters j + 1).factorial : ℝ)) :=
            mul_le_mul_of_nonneg_left (choose_mul_pow_le hd) (by positivity)
        _ = _ := by rw [mul_pow, mul_div_assoc']; ring
    have hexp_le : (1 + C₂ j * ΔT j) ^ (N - iters j - 1) ≤
        Real.exp (C₂ j * ((N - iters j - 1 : ℕ) : ℝ) * ΔT j) :=
      (one_add_pow_le_exp (by positivity) _).trans_eq (by ring_nf)
    exact mul_le_mul hch_le hexp_le (by positivity) (by positivity)
  have hA_le : ∀ j ∈ Finset.Icc 1 l,
      0 ≤ levelBinomAmpFactor (C₂ j) (ΔT j) (α₀ j) N ∧
        levelBinomAmpFactor (C₂ j) (ΔT j) (α₀ j) N ≤
          levelAmpFactor (C₁ j) (C₂ j) (ΔT j) (p j) N := by
    intro j hj
    have hc1 := hC₁ _ hj; have hc2 := hC₂ _ hj; have hd := hΔT _ hj
    have hmem := hα₀_mem _ hj
    refine ⟨by dsimp only [levelBinomAmpFactor]; have := hmem.1; positivity, ?_⟩
    dsimp only [levelBinomAmpFactor, levelAmpFactor]
    have hexp1 : (1 + C₂ j * ΔT j) ^ (N - 1) ≤ Real.exp (C₂ j * ((N - 1 : ℕ) : ℝ) * ΔT j) :=
      (one_add_pow_le_exp (by positivity) (N - 1)).trans_eq (by ring_nf)
    have hexp2 : (1 + α₀ j) ^ (N - 1) ≤
        Real.exp (((N - 1 : ℕ) : ℝ) * (C₁ j * ΔT j ^ (p j + 1))) :=
      (pow_le_pow_left₀ (by linarith [hmem.1]) (by linarith [hmem.2]) (N - 1)).trans
        (one_add_pow_le_exp (by positivity) (N - 1))
    have hpow_nn : 0 ≤ (1 + α₀ j) ^ (N - 1) := pow_nonneg (by linarith [hmem.1]) (N - 1)
    gcongr
  refine hbin.trans (add_le_add ?_ ?_)
  · refine Finset.sum_le_sum fun j hj ↦ ?_
    have hE_nn : 0 ≤ levelBinomErrorTerm (C₁ j) (C₂ j) (C₃ j) (ΔT j) (p j)
        (if j = l then n else N) (iters j) := by
      dsimp only [levelBinomErrorTerm]
      have := hC₁ _ hj; have := hC₂ _ hj; have := hC₃ _ hj; have := hΔT _ hj; positivity
    have hprod_le : ∏ m ∈ Finset.Icc (j + 1) l, levelBinomAmpFactor (C₂ m) (ΔT m) (α₀ m) N ≤
        ∏ m ∈ Finset.Icc (j + 1) l, levelAmpFactor (C₁ m) (C₂ m) (ΔT m) (p m) N :=
      Finset.prod_le_prod₀ (fun m hm ↦ (hA_le m (Finset.mem_Icc.mpr
        ⟨by have := (Finset.mem_Icc.mp hm).1; omega, (Finset.mem_Icc.mp hm).2⟩)).1)
        fun m hm ↦ (hA_le m (Finset.mem_Icc.mpr
          ⟨by have := (Finset.mem_Icc.mp hm).1; omega, (Finset.mem_Icc.mp hm).2⟩)).2
    have hprod_nn : 0 ≤ ∏ m ∈ Finset.Icc (j + 1) l,
        levelBinomAmpFactor (C₂ m) (ΔT m) (α₀ m) N :=
      Finset.prod_nonneg fun m hm ↦ (hA_le m (Finset.mem_Icc.mpr
        ⟨by have := (Finset.mem_Icc.mp hm).1; omega, (Finset.mem_Icc.mp hm).2⟩)).1
    exact mul_le_mul (hE_le j hj) hprod_le hprod_nn (by
      dsimp only [levelErrorTerm]; have := hC₁ _ hj; have := hC₃ _ hj; have := hΔT _ hj; positivity)
  · refine mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ (fun j hj ↦ (hA_le j hj).1)
      (fun j hj ↦ (hA_le j hj).2)) hδ₀

end MultilevelError

section Asymptotics

private lemma sum_Icc_sub_geom_le {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (j l : ℕ) :
    ∑ m ∈ Finset.Icc j l, q ^ (l - m) ≤ (1 - q)⁻¹ := by
  have h1mq : 0 < 1 - q := sub_pos.mpr hq1
  have hsum_eq :
      ∑ m ∈ Finset.Icc j l, q ^ (l - m) = ∑ r ∈ Finset.range (l + 1 - j), q ^ r := by
    rcases le_or_gt j l with hjl | hlj
    · refine Finset.sum_nbij' (fun m ↦ l - m) (fun r ↦ l - r) ?_ ?_ ?_ ?_ fun _ _ ↦ rfl
      · intro m hm; exact Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hm; omega)
      · intro r hr; exact Finset.mem_Icc.mpr (by have := Finset.mem_range.mp hr; omega)
      · intro m hm; have := Finset.mem_Icc.mp hm; omega
      · intro r hr; have := Finset.mem_range.mp hr; omega
    · rw [Finset.Icc_eq_empty (by omega), show l + 1 - j = 0 by omega, Finset.range_zero,
        Finset.sum_empty, Finset.sum_empty]
  rw [hsum_eq, geom_sum_eq hq1.ne]
  have hq_pow : 0 ≤ q ^ (l + 1 - j) := pow_nonneg hq0 _
  rw [← neg_div_neg_eq, neg_sub, neg_sub, inv_eq_one_div]
  exact div_le_div_of_nonneg_right (by linarith) h1mq.le

private lemma prod_Icc_amp_le {A : ℕ → ℝ} {c a q : ℝ} {j l : ℕ}
    (hA : ∀ m ∈ Finset.Icc j l, 0 ≤ A m ∧ A m ≤ c * Real.exp (a * q ^ (l - m))) :
    ∏ m ∈ Finset.Icc j l, A m ≤
      c ^ (l + 1 - j) * Real.exp (a * ∑ m ∈ Finset.Icc j l, q ^ (l - m)) := by
  calc ∏ m ∈ Finset.Icc j l, A m
      ≤ ∏ m ∈ Finset.Icc j l, (c * Real.exp (a * q ^ (l - m))) :=
        Finset.prod_le_prod₀ (fun m hm ↦ (hA m hm).1) (fun m hm ↦ (hA m hm).2)
    _ = (∏ _ ∈ Finset.Icc j l, c) * ∏ m ∈ Finset.Icc j l, Real.exp (a * q ^ (l - m)) :=
        Finset.prod_mul_distrib
    _ = c ^ (l + 1 - j) * Real.exp (a * ∑ m ∈ Finset.Icc j l, q ^ (l - m)) := by
        rw [Finset.prod_const, Nat.card_Icc, ← Real.exp_sum, ← Finset.mul_sum]

/-- Geometric-series bound on the level-0 error amplification product `δ₀ * ∏ j ∈ Icc 1 l, A j`. -/
theorem multilevel_delta0_product_le {A : ℕ → ℝ} {δ₀ c a q : ℝ} (hδ₀ : 0 ≤ δ₀) (hc : 0 ≤ c)
    (ha : 0 ≤ a) (hq0 : 0 ≤ q) (hq1 : q < 1) (l : ℕ)
    (hA : ∀ j ∈ Finset.Icc 1 l, 0 ≤ A j ∧ A j ≤ c * Real.exp (a * q ^ (l - j))) :
    δ₀ * ∏ j ∈ Finset.Icc 1 l, A j ≤ δ₀ * c ^ l * Real.exp (a / (1 - q)) := by
  have hprod := prod_Icc_amp_le hA
  have hexp : Real.exp (a * ∑ j ∈ Finset.Icc 1 l, q ^ (l - j)) ≤ Real.exp (a / (1 - q)) := by
    rw [div_eq_mul_inv]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (sum_Icc_sub_geom_le hq0 hq1 1 l) ha)
  calc δ₀ * ∏ j ∈ Finset.Icc 1 l, A j
      ≤ δ₀ * (c ^ (l + 1 - 1) * Real.exp (a * ∑ j ∈ Finset.Icc 1 l, q ^ (l - j))) := by gcongr
    _ ≤ δ₀ * (c ^ l * Real.exp (a / (1 - q))) := by rw [Nat.add_sub_cancel]; gcongr
    _ = δ₀ * c ^ l * Real.exp (a / (1 - q)) := by ring

/-- Geometric-series bound on a single level-`j` summand `E j * ∏ m ∈ Icc (j + 1) l, A m`. -/
theorem multilevel_term_product_le {E A : ℕ → ℝ} {B c a q : ℝ} (hB : 0 ≤ B) (hc : 0 ≤ c)
    (ha : 0 ≤ a) (hq0 : 0 ≤ q) (hq1 : q < 1) {j l : ℕ} (hj : j ∈ Finset.Icc 1 l)
    (hE : E j ≤ B * Real.exp (a * q ^ (l - j)))
    (hA : ∀ m ∈ Finset.Icc (j + 1) l, 0 ≤ A m ∧ A m ≤ c * Real.exp (a * q ^ (l - m))) :
    E j * ∏ m ∈ Finset.Icc (j + 1) l, A m ≤ B * c ^ (l - j) * Real.exp (a / (1 - q)) := by
  have hj_mem := Finset.mem_Icc.mp hj
  have hprod := prod_Icc_amp_le hA
  have hprod_nn : 0 ≤ ∏ m ∈ Finset.Icc (j + 1) l, A m :=
    Finset.prod_nonneg fun m hm ↦ (hA m hm).1
  have hIcc : Finset.Icc j l = insert j (Finset.Icc (j + 1) l) := by
    ext x; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
  have hsum_eq : q ^ (l - j) + ∑ m ∈ Finset.Icc (j + 1) l, q ^ (l - m) =
      ∑ m ∈ Finset.Icc j l, q ^ (l - m) := by rw [hIcc, Finset.sum_insert (by simp)]
  have hexp : Real.exp (a * q ^ (l - j)) *
      Real.exp (a * ∑ m ∈ Finset.Icc (j + 1) l, q ^ (l - m)) ≤ Real.exp (a / (1 - q)) := by
    rw [← Real.exp_add, ← mul_add, hsum_eq, div_eq_mul_inv]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (sum_Icc_sub_geom_le hq0 hq1 j l) ha)
  calc E j * ∏ m ∈ Finset.Icc (j + 1) l, A m
      ≤ (B * Real.exp (a * q ^ (l - j))) *
          (c ^ (l + 1 - (j + 1)) * Real.exp (a * ∑ m ∈ Finset.Icc (j + 1) l, q ^ (l - m))) :=
        mul_le_mul hE hprod hprod_nn (by positivity)
    _ = B * c ^ (l - j) * (Real.exp (a * q ^ (l - j)) *
          Real.exp (a * ∑ m ∈ Finset.Icc (j + 1) l, q ^ (l - m))) := by
        rw [show l + 1 - (j + 1) = l - j by omega]; ring
    _ ≤ B * c ^ (l - j) * Real.exp (a / (1 - q)) := by gcongr

/-- Geometric-series bound on the full multi-level error sum
`∑ j ∈ Icc 1 l, E j * ∏ m ∈ Icc (j + 1) l, A m`. -/
theorem multilevel_sum_product_le {E A M : ℕ → ℝ} {B c a q r : ℝ} (hB : 0 ≤ B) (hc : 0 ≤ c)
    (ha : 0 ≤ a) (hq0 : 0 ≤ q) (hq1 : q < 1) (hr0 : 0 ≤ r) (hr1 : r < 1) (l : ℕ)
    (hM_nn : ∀ j ∈ Finset.Icc 1 l, 0 ≤ M j)
    (hE : ∀ j ∈ Finset.Icc 1 l, E j ≤ M j * Real.exp (a * q ^ (l - j)))
    (hM : ∀ j ∈ Finset.Icc 1 l, M j * c ^ (l - j) ≤ B * r ^ (l - j))
    (hA : ∀ m ∈ Finset.Icc 1 l, 0 ≤ A m ∧ A m ≤ c * Real.exp (a * q ^ (l - m))) :
    ∑ j ∈ Finset.Icc 1 l, E j * ∏ m ∈ Finset.Icc (j + 1) l, A m ≤
      B * Real.exp (a / (1 - q)) / (1 - r) := by
  calc ∑ j ∈ Finset.Icc 1 l, E j * ∏ m ∈ Finset.Icc (j + 1) l, A m
      ≤ ∑ j ∈ Finset.Icc 1 l, M j * c ^ (l - j) * Real.exp (a / (1 - q)) := by
        refine Finset.sum_le_sum fun j hj ↦
          multilevel_term_product_le (hM_nn j hj) hc ha hq0 hq1 hj (hE j hj) fun m hm ↦
            hA m (Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hm).1; omega,
              (Finset.mem_Icc.mp hm).2⟩)
    _ ≤ ∑ j ∈ Finset.Icc 1 l, B * r ^ (l - j) * Real.exp (a / (1 - q)) :=
        Finset.sum_le_sum fun j hj ↦ mul_le_mul_of_nonneg_right (hM j hj) (Real.exp_nonneg _)
    _ = B * Real.exp (a / (1 - q)) * ∑ j ∈ Finset.Icc 1 l, r ^ (l - j) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
    _ ≤ B * Real.exp (a / (1 - q)) * (1 - r)⁻¹ := by
        gcongr; exact sum_Icc_sub_geom_le hr0 hr1 1 l
    _ = B * Real.exp (a / (1 - q)) / (1 - r) := by rw [← div_eq_mul_inv]

/-- Uniform-coarsening exponential error bound for `multilevelParareal`: when `2 ≤ N`, `1 ≤ l`,
`1 ≤ p ∨ 1 ≤ k`, `iters := fun _ ↦ k`, and `ΔT j = (N : ℝ) ^ j * ΔT₀`, the error is bounded
uniformly in `l` with coarsest step `ΔTₗ = N ^ l * ΔT₀` and horizon `T = N ^ (l + 1) * ΔT₀`. -/
theorem multilevelParareal_norm_sub_uniform_geom_le {E : Type*} [NormedAddCommGroup E]
    (G : ℕ → ℕ → E → E) (F₀ E₀ : ℕ → E → E) (N l k p : ℕ)
    {C₁ C₂ C₃ ΔT₀ δ₀ : ℝ} (hN : 2 ≤ N) (hl : 1 ≤ l) (hpk : 1 ≤ p ∨ 1 ≤ k)
    (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hC₃ : 0 ≤ C₃) (hΔT₀ : 0 ≤ ΔT₀) (hδ₀ : 0 ≤ δ₀)
    (hlevel0 : ∀ offset x,
      ‖seqTraj (fun m ↦ F₀ (offset + m)) x N - seqTraj (fun m ↦ E₀ (offset + m)) x N‖ ≤ δ₀)
    (hG_lip : ∀ j ∈ Finset.Icc 1 l, ∀ (m : ℕ) (x y : E),
      ‖G j m x - G j m y‖ ≤ (1 + C₂ * ((N : ℝ) ^ j * ΔT₀)) * ‖x - y‖)
    (hdiff_lip : ∀ j ∈ Finset.Icc 1 l, ∀ (m : ℕ) (x y : E),
      ‖(exactMultilevelRollout E₀ N (j - 1) (m * N) x N - G j m x) -
          (exactMultilevelRollout E₀ N (j - 1) (m * N) y N - G j m y)‖ ≤
        C₁ * ((N : ℝ) ^ j * ΔT₀) ^ (p + 1) * ‖x - y‖)
    (hloc : ∀ j ∈ Finset.Icc 1 l, ∀ (m : ℕ) (x : E),
      ‖exactMultilevelRollout E₀ N (j - 1) (m * N) x N - G j m x‖ ≤
        C₃ * ((N : ℝ) ^ j * ΔT₀) ^ (p + 1))
    (offset : ℕ) (u₀ : E) {n : ℕ} (hn : n ≤ N) :
    let ΔTₗ : ℝ := (N : ℝ) ^ l * ΔT₀
    let T : ℝ := (N : ℝ) ^ (l + 1) * ΔT₀
    let a : ℝ := C₂ * T + C₁ * T * ΔTₗ ^ p
    ‖multilevelParareal G F₀ N (fun _ ↦ k) l offset u₀ n -
        exactMultilevelRollout E₀ N l offset u₀ n‖ ≤
      (C₃ * C₁ ^ k * (ΔTₗ ^ p * T) ^ (k + 1) / ((k + 1).factorial : ℝ)) *
          Real.exp (a / (1 - 1 / (N : ℝ))) / (1 - (1 / (N : ℝ)) ^ (p * (k + 1) + k)) +
        (N : ℝ) ^ l * δ₀ * Real.exp (a / (1 - 1 / (N : ℝ))) := by
  let ΔT : ℕ → ℝ := fun j ↦ (N : ℝ) ^ j * ΔT₀
  let T : ℝ := (N : ℝ) ^ (l + 1) * ΔT₀
  let ΔTₗ : ℝ := (N : ℝ) ^ l * ΔT₀
  let a : ℝ := C₂ * T + C₁ * T * ΔTₗ ^ p
  let q : ℝ := 1 / (N : ℝ)
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hq0 : 0 ≤ q := by positivity
  have hq_half : q ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hN)
  have hq1 : q < 1 := hq_half.trans_lt (by norm_num)
  have ha0 : 0 ≤ a := by positivity
  have hΔT_nn : ∀ j ∈ Finset.Icc 1 l, 0 ≤ ΔT j := fun j _ ↦ by positivity
  have hbase := multilevelParareal_norm_sub_le G F₀ E₀ N l (fun _ ↦ k) (fun _ ↦ C₁)
    (fun _ ↦ C₂) (fun _ ↦ C₃) ΔT (fun _ ↦ p) δ₀ hl hδ₀ (fun _ _ ↦ hC₁) (fun _ _ ↦ hC₂)
    (fun _ _ ↦ hC₃) hΔT_nn hlevel0 hG_lip hdiff_lip hloc offset u₀ hn
  have hΔT_eq : ∀ j ≤ l, ΔT j = ΔTₗ * q ^ (l - j) := by
    intro j hj; dsimp only [ΔT, ΔTₗ, q]
    have hpow_N : (N : ℝ) ^ j = (N : ℝ) ^ l * ((N : ℝ) ^ (l - j))⁻¹ := by
      rw [eq_mul_inv_iff_mul_eq₀ (pow_ne_zero _ hN_pos.ne'), ← pow_add, Nat.add_sub_of_le hj]
    rw [one_div, inv_pow, hpow_N]; ring
  have hNΔT_eq : ∀ j ≤ l, (N : ℝ) * ΔT j = T * q ^ (l - j) := by
    intro j hj; dsimp only [T]; rw [hΔT_eq j hj, pow_succ' (N : ℝ) l]; ring
  have hA_le : ∀ j ∈ Finset.Icc 1 l,
      0 ≤ levelAmpFactor C₁ C₂ (ΔT j) p N ∧
        levelAmpFactor C₁ C₂ (ΔT j) p N ≤ (N : ℝ) * Real.exp (a * q ^ (l - j)) := by
    intro j hj; have hj_le : j ≤ l := (Finset.mem_Icc.mp hj).2
    refine ⟨by dsimp only [levelAmpFactor]; positivity, ?_⟩
    rw [levelAmpFactor_apply, mul_assoc, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hN_pos.le
    have hNΔ : ((N - 1 : ℕ) : ℝ) * ΔT j ≤ T * q ^ (l - j) :=
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le N 1)) (hΔT_nn j hj)).trans_eq
        (hNΔT_eq j hj_le)
    have hΔp : ΔT j ^ p ≤ ΔTₗ ^ p := by
      rw [hΔT_eq j hj_le]
      exact pow_le_pow_left₀ (by positivity)
        (mul_le_of_le_one_right (by positivity) (pow_le_one₀ hq0 hq1.le)) p
    have h1 : C₂ * ((N - 1 : ℕ) : ℝ) * ΔT j ≤ C₂ * T * q ^ (l - j) := by
      rw [mul_assoc C₂]; exact (mul_le_mul_of_nonneg_left hNΔ hC₂).trans_eq (by ring)
    have h2 : ((N - 1 : ℕ) : ℝ) * (C₁ * ΔT j ^ (p + 1)) ≤ C₁ * T * ΔTₗ ^ p * q ^ (l - j) := by
      calc ((N - 1 : ℕ) : ℝ) * (C₁ * ΔT j ^ (p + 1))
          = C₁ * (((N - 1 : ℕ) : ℝ) * ΔT j) * ΔT j ^ p := by rw [pow_succ]; ring
        _ ≤ C₁ * (T * q ^ (l - j)) * ΔTₗ ^ p := by gcongr
        _ = _ := by ring
    exact (add_le_add h1 h2).trans_eq (by dsimp only [a]; ring)
  let B : ℝ := C₃ * C₁ ^ k * (ΔTₗ ^ p * T) ^ (k + 1) / ((k + 1).factorial : ℝ)
  have hB0 : 0 ≤ B := by positivity
  let s : ℕ := p * (k + 1) + k
  have hs_pos : 1 ≤ s := by
    rcases hpk with hp | hk <;> [dsimp only [s]; dsimp only [s]] <;> nlinarith
  let r : ℝ := q ^ s
  have hr0 : 0 ≤ r := pow_nonneg hq0 s
  have hr_half : r ≤ 1 / 2 :=
    (pow_le_pow_of_le_one hq0 hq1.le hs_pos).trans (by simpa using hq_half)
  have hr1 : r < 1 := hr_half.trans_lt (by norm_num)
  let M : ℕ → ℝ := fun j ↦ B * q ^ ((l - j) * (s + 1))
  have hM_nn : ∀ j ∈ Finset.Icc 1 l, 0 ≤ M j := fun _ _ ↦ by positivity
  have hE_le : ∀ j ∈ Finset.Icc 1 l,
      levelErrorTerm C₁ C₂ C₃ (ΔT j) p N k ≤ M j * Real.exp (a * q ^ (l - j)) := by
    intro j hj; have hj_le : j ≤ l := (Finset.mem_Icc.mp hj).2; rw [levelErrorTerm_apply]
    have hpow_eq : (ΔT j ^ p * ((N : ℝ) * ΔT j)) ^ (k + 1) =
        (ΔTₗ ^ p * T) ^ (k + 1) * q ^ ((l - j) * (s + 1)) := by
      have h1 : ΔT j ^ p * ((N : ℝ) * ΔT j) =
          (ΔTₗ ^ p * T) * q ^ ((l - j) * p + (l - j)) := by
        rw [hNΔT_eq j hj_le, hΔT_eq j hj_le, mul_pow, ← pow_mul, pow_add]; ring
      rw [h1, mul_pow, ← pow_mul, show ((l - j) * p + (l - j)) * (k + 1) = (l - j) * (s + 1) by
        dsimp only [s]; ring]
    have hcoeff_eq :
        C₃ * C₁ ^ k * (ΔT j ^ p * ((N : ℝ) * ΔT j)) ^ (k + 1) / ((k + 1).factorial : ℝ) = M j := by
      rw [hpow_eq]; dsimp only [M, B]; ring
    have hexp_le : Real.exp (C₂ * ((N - k - 1 : ℕ) : ℝ) * ΔT j) ≤ Real.exp (a * q ^ (l - j)) := by
      refine Real.exp_le_exp.mpr ?_
      have hNk : ((N - k - 1 : ℕ) : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr (by omega)
      have hΔ0 := hΔT_nn j hj
      calc C₂ * ((N - k - 1 : ℕ) : ℝ) * ΔT j
          ≤ C₂ * ((N : ℝ) * ΔT j) := by rw [mul_assoc C₂]; gcongr
        _ = C₂ * T * q ^ (l - j) := by rw [hNΔT_eq j hj_le]; ring
        _ ≤ a * q ^ (l - j) := by gcongr; exact le_add_of_nonneg_right (by positivity)
    rw [hcoeff_eq]; exact mul_le_mul_of_nonneg_left hexp_le (hM_nn j hj)
  have hM_le : ∀ j ∈ Finset.Icc 1 l, M j * (N : ℝ) ^ (l - j) ≤ B * r ^ (l - j) := by
    intro j _; dsimp only [M, r]
    rw [mul_add ((l - j : ℕ)), mul_one, pow_add, mul_assoc,
      mul_assoc (q ^ ((l - j) * s)) (q ^ (l - j)) ((N : ℝ) ^ (l - j)),
      ← mul_pow q (N : ℝ) (l - j), show q * (N : ℝ) = 1 by dsimp only [q]; field_simp,
      one_pow, mul_one, ← pow_mul, mul_comm (l - j) s, pow_mul]
  have hsum_bd :=
    multilevel_sum_product_le hB0 hN_pos.le ha0 hq0 hq1 hr0 hr1 l hM_nn hE_le hM_le hA_le
  have hdelta_bd := multilevel_delta0_product_le hδ₀ hN_pos.le ha0 hq0 hq1 l hA_le
  have hdelta_rw : δ₀ * (N : ℝ) ^ l * Real.exp (a / (1 - q)) =
      (N : ℝ) ^ l * δ₀ * Real.exp (a / (1 - q)) := by ring
  exact hbase.trans (add_le_add hsum_bd (hdelta_rw ▸ hdelta_bd))

/-- Simplified `2`-bounded uniform-coarsening exponential error bound for `multilevelParareal`
(`2 ≤ N`, `1 ≤ l`, `1 ≤ p ∨ 1 ≤ k`, `iters := fun _ ↦ k`, `ΔT j = (N : ℝ) ^ j * ΔT₀`). -/
theorem multilevelParareal_norm_sub_uniform_le {E : Type*} [NormedAddCommGroup E]
    (G : ℕ → ℕ → E → E) (F₀ E₀ : ℕ → E → E) (N l k p : ℕ)
    {C₁ C₂ C₃ ΔT₀ δ₀ : ℝ} (hN : 2 ≤ N) (hl : 1 ≤ l) (hpk : 1 ≤ p ∨ 1 ≤ k)
    (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hC₃ : 0 ≤ C₃) (hΔT₀ : 0 ≤ ΔT₀) (hδ₀ : 0 ≤ δ₀)
    (hlevel0 : ∀ offset x,
      ‖seqTraj (fun m ↦ F₀ (offset + m)) x N - seqTraj (fun m ↦ E₀ (offset + m)) x N‖ ≤ δ₀)
    (hG_lip : ∀ j ∈ Finset.Icc 1 l, ∀ (m : ℕ) (x y : E),
      ‖G j m x - G j m y‖ ≤ (1 + C₂ * ((N : ℝ) ^ j * ΔT₀)) * ‖x - y‖)
    (hdiff_lip : ∀ j ∈ Finset.Icc 1 l, ∀ (m : ℕ) (x y : E),
      ‖(exactMultilevelRollout E₀ N (j - 1) (m * N) x N - G j m x) -
          (exactMultilevelRollout E₀ N (j - 1) (m * N) y N - G j m y)‖ ≤
        C₁ * ((N : ℝ) ^ j * ΔT₀) ^ (p + 1) * ‖x - y‖)
    (hloc : ∀ j ∈ Finset.Icc 1 l, ∀ (m : ℕ) (x : E),
      ‖exactMultilevelRollout E₀ N (j - 1) (m * N) x N - G j m x‖ ≤
        C₃ * ((N : ℝ) ^ j * ΔT₀) ^ (p + 1))
    (offset : ℕ) (u₀ : E) {n : ℕ} (hn : n ≤ N) :
    ‖multilevelParareal G F₀ N (fun _ ↦ k) l offset u₀ n -
        exactMultilevelRollout E₀ N l offset u₀ n‖ ≤
      2 * (C₃ * C₁ ^ k * (((N : ℝ) ^ l * ΔT₀) ^ p * ((N : ℝ) ^ (l + 1) * ΔT₀)) ^ (k + 1) /
          ((k + 1).factorial : ℝ)) *
          Real.exp (2 * (C₂ * ((N : ℝ) ^ (l + 1) * ΔT₀) +
            C₁ * ((N : ℝ) ^ (l + 1) * ΔT₀) * ((N : ℝ) ^ l * ΔT₀) ^ p)) +
        (N : ℝ) ^ l * δ₀ *
          Real.exp (2 * (C₂ * ((N : ℝ) ^ (l + 1) * ΔT₀) +
            C₁ * ((N : ℝ) ^ (l + 1) * ΔT₀) * ((N : ℝ) ^ l * ΔT₀) ^ p)) := by
  have hgeom := multilevelParareal_norm_sub_uniform_geom_le G F₀ E₀ N l k p hN hl hpk hC₁ hC₂ hC₃
    hΔT₀ hδ₀ hlevel0 hG_lip hdiff_lip hloc offset u₀ hn
  dsimp only at hgeom
  set ΔTₗ : ℝ := (N : ℝ) ^ l * ΔT₀
  set T : ℝ := (N : ℝ) ^ (l + 1) * ΔT₀
  set a : ℝ := C₂ * T + C₁ * T * ΔTₗ ^ p
  set B : ℝ := C₃ * C₁ ^ k * (ΔTₗ ^ p * T) ^ (k + 1) / ((k + 1).factorial : ℝ)
  set q : ℝ := 1 / (N : ℝ)
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hq0 : 0 ≤ q := by positivity
  have hq_half : q ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hN)
  have hq1 : q < 1 := hq_half.trans_lt (by norm_num)
  have ha0 : 0 ≤ a := by positivity
  have hB0 : 0 ≤ B := by positivity
  have hinv_1mq : (1 - q)⁻¹ ≤ 2 := by rw [inv_le_comm₀ (sub_pos.mpr hq1) zero_lt_two]; linarith
  have hexp_2a : Real.exp (a / (1 - q)) ≤ Real.exp (2 * a) := by
    rw [div_eq_mul_inv]
    exact Real.exp_le_exp.mpr (by rw [mul_comm 2 a]; exact mul_le_mul_of_nonneg_left hinv_1mq ha0)
  let s : ℕ := p * (k + 1) + k
  have hs_pos : 1 ≤ s := by
    rcases hpk with hp | hk <;> [dsimp only [s]; dsimp only [s]] <;> nlinarith
  have hr_half : q ^ s ≤ 1 / 2 :=
    (pow_le_pow_of_le_one hq0 hq1.le hs_pos).trans (by simpa using hq_half)
  have h1mr : 0 < 1 - q ^ s := sub_pos.mpr (hr_half.trans_lt (by norm_num))
  have hinv_1mr : (1 - q ^ s)⁻¹ ≤ 2 := by rw [inv_le_comm₀ h1mr zero_lt_two]; linarith
  have hsum_final : B * Real.exp (a / (1 - q)) / (1 - q ^ s) ≤ 2 * B * Real.exp (2 * a) := by
    rw [div_eq_mul_inv, mul_comm 2 B, mul_assoc B, mul_assoc B]
    calc B * (Real.exp (a / (1 - q)) * (1 - q ^ s)⁻¹)
        ≤ B * (Real.exp (2 * a) * 2) := by gcongr
      _ = B * (2 * Real.exp (2 * a)) := by ring
  have hdelta_final : (N : ℝ) ^ l * δ₀ * Real.exp (a / (1 - q)) ≤
      (N : ℝ) ^ l * δ₀ * Real.exp (2 * a) := by gcongr
  exact hgeom.trans (add_le_add hsum_final hdelta_final)

end Asymptotics

end NumericalAnalysis.Parareal

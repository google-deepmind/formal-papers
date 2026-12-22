module

public import PaperLib.NumericalAnalysis.TimeIntegration.RungeKutta
public import PaperLib.NumericalAnalysis.TimeIntegration.NonautonomousOneStep

import PaperLib.NumericalAnalysis.TimeIntegration.DiscreteGronwall
import PaperLib.NumericalAnalysis.TimeIntegration.ForwardEuler
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Localized First-Order Convergence of the Forward Euler Method

Normed-space local truncation defect and localized global convergence bounds for the explicit
Forward Euler method on arbitrary subsets `U ⊆ E` of a real normed vector space `E`, requiring
only first-order differentiability along the trajectory together with localized Lipschitz
continuity of the vector field (requiring neither second derivatives nor Banach completeness).

Following A. Iserles, *A First Course in the Numerical Analysis of Differential Equations*,
2nd ed., Cambridge University Press, 2009, the single-step defect is bounded via the
one-dimensional normed fencing theorem without Bochner integration, propagated by discrete
Grönwall summation, specialized to autonomous flows via `forwardEulerStep`, equipped with
closed-tube iterate localization, and paired with matching `Θ(h)` linear sharpness bounds.
All results hold under standard Lean axioms.

## Main declarations

- `NumericalAnalysis.eulerRollout`, `NumericalAnalysis.eulerRollout_def`,
  `NumericalAnalysis.eulerRollout_zero`, `NumericalAnalysis.eulerRollout_succ`,
  `NumericalAnalysis.eulerRollout_one`, `NumericalAnalysis.eulerRollout_zero_step`,
  `NumericalAnalysis.eulerRollout_shift`, `NumericalAnalysis.eulerRollout_congr_on`,
  `NumericalAnalysis.eulerRollout_autonomous_eq_iterate`.
- `NumericalAnalysis.norm_local_euler_defect_le`,
  `NumericalAnalysis.norm_local_euler_defect_le_of_lipschitzOn`,
  `NumericalAnalysis.norm_autonomous_local_euler_defect_le`.
- `NumericalAnalysis.norm_eulerRollout_sub_le_geom`,
  `NumericalAnalysis.norm_eulerRollout_sub_le_exp`, `NumericalAnalysis.norm_iserles_euler_sub_le`,
  `NumericalAnalysis.norm_autonomous_euler_iterate_sub_le`,
  `NumericalAnalysis.norm_autonomous_euler_iterate_sub_le_iserles`.
- `NumericalAnalysis.norm_eulerRollout_sub_le_of_tube`,
  `NumericalAnalysis.norm_autonomous_euler_iterate_sub_le_of_tube`.
- `NumericalAnalysis.forwardEulerStep_smul_iterate`,
  `NumericalAnalysis.le_norm_local_euler_defect_id`,
  `NumericalAnalysis.le_norm_global_euler_error_id_unit`,
  `NumericalAnalysis.norm_global_euler_error_id_unit_bounds`,
  `NumericalAnalysis.exists_global_euler_order_one_sharp`.

## References

* Alireza Mohammadi, Mark W. Spong, *Quadratic Optimization-Based Nonlinear Control for Protein
  Conformation Prediction*, arXiv:2104.13147 (2021) (source licensed under CC BY 4.0).
-/

public section

namespace NumericalAnalysis

/-! ### 1. General Non-Autonomous Forward Euler Rollout -/

section Rollout
variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- Non-autonomous Forward Euler rollout advancing `y₀ : V` from `t₀ : ℝ` with step `h : ℝ`. -/
@[expose] def eulerRollout (f : ℝ → V → V) (t₀ h : ℝ) (y₀ : V) : ℕ → V :=
  nonautonomousRollout (nonautonomousEulerStep (fun k z ↦ f (t₀ + (k : ℝ) * h) z)) h y₀

/-- Definitional case split for `eulerRollout`. -/
lemma eulerRollout_def (f : ℝ → V → V) (t₀ h : ℝ) (y₀ : V) (k : ℕ) :
    eulerRollout f t₀ h y₀ k = match k with
      | 0 => y₀
      | m + 1 => eulerRollout f t₀ h y₀ m +
          h • f (t₀ + (m : ℝ) * h) (eulerRollout f t₀ h y₀ m) := by cases k <;> rfl

/-- At step `0`, `eulerRollout` returns the initial state `y₀`. -/
@[simp, grind =] lemma eulerRollout_zero (f : ℝ → V → V) (t₀ h : ℝ) (y₀ : V) :
    eulerRollout f t₀ h y₀ 0 = y₀ := rfl

/-- Recursive step `k + 1` of `eulerRollout`. -/
@[simp, grind =] lemma eulerRollout_succ (f : ℝ → V → V) (t₀ h : ℝ) (y₀ : V) (k : ℕ) :
    eulerRollout f t₀ h y₀ (k + 1) =
      eulerRollout f t₀ h y₀ k + h • f (t₀ + (k : ℝ) * h) (eulerRollout f t₀ h y₀ k) := rfl

/-- Single-step evaluation `k = 1` of `eulerRollout`. -/
lemma eulerRollout_one (f : ℝ → V → V) (t₀ h : ℝ) (y₀ : V) :
    eulerRollout f t₀ h y₀ 1 = y₀ + h • f t₀ y₀ := by simp

/-- With zero step size `h = 0`, `eulerRollout` remains fixed at `y₀` for all steps `k`. -/
@[simp, grind =] lemma eulerRollout_zero_step (f : ℝ → V → V) (t₀ : ℝ) (y₀ : V) (k : ℕ) :
    eulerRollout f t₀ 0 y₀ k = y₀ := by
  induction k with | zero => simp | succ m ih => simp [ih]

/-- Semigroup restart identity for `eulerRollout` from grid index `m`. -/
theorem eulerRollout_shift (f : ℝ → V → V) (t₀ h : ℝ) (y₀ : V) (m k : ℕ) :
    eulerRollout f (t₀ + (m : ℝ) * h) h (eulerRollout f t₀ h y₀ m) k =
      eulerRollout f t₀ h y₀ (m + k) := by
  induction k with
  | zero => simp
  | succ j ih =>
    rw [eulerRollout_succ, ih, Nat.add_succ, eulerRollout_succ]
    have htime : t₀ + (m : ℝ) * h + (j : ℝ) * h = t₀ + ((m + j : ℕ) : ℝ) * h := by push_cast; ring
    rw [htime]

/-- Localization congruence for `eulerRollout` when iterates prior to `k` stay in `U`. -/
theorem eulerRollout_congr_on {U : Set V} {f g : ℝ → V → V} {t₀ h : ℝ} {y₀ : V} {k : ℕ}
    (hmem : ∀ j < k, eulerRollout f t₀ h y₀ j ∈ U)
    (hfg : ∀ j < k, ∀ z ∈ U, f (t₀ + (j : ℝ) * h) z = g (t₀ + (j : ℝ) * h) z) :
    eulerRollout f t₀ h y₀ k = eulerRollout g t₀ h y₀ k := by
  induction k with
  | zero => simp
  | succ m ih =>
    have hm := ih (fun j hj ↦ hmem j (Nat.lt_succ_of_lt hj))
      (fun j hj ↦ hfg j (Nat.lt_succ_of_lt hj))
    rw [eulerRollout_succ, eulerRollout_succ, ← hm,
      hfg m (Nat.lt_succ_self m) _ (hmem m (Nat.lt_succ_self m))]

/-- Autonomous `eulerRollout` coincides with the `k`-fold iterate of `forwardEulerStep v h`. -/
theorem eulerRollout_autonomous_eq_iterate (v : V → V) (t₀ h : ℝ) (y₀ : V) (k : ℕ) :
    eulerRollout (fun _ y ↦ v y) t₀ h y₀ k = (forwardEulerStep v h)^[k] y₀ :=
  nonautonomousRollout_const_eq_iterate (forwardEulerStep v) h y₀ k

end Rollout

/-! ### 2. First-Order Local Truncation Defect on a Subset -/

section LocalDefect
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Localized Forward Euler Local Truncation Defect Bound**: if `y` solves `y'(t) = f(t, y(t))`
within `[a, a + h]` (`0 ≤ h`) in `U ⊆ E` with `‖f(t, y(t))‖ ≤ M` and anchored Lipschitz bound
`‖f t z - f a (y a)‖ ≤ L_t * (t - a) + L_y * ‖z - y a‖` (`0 ≤ L_y`), then the one-step defect is
at most `(L_t + L_y * M) / 2 * h ^ 2` without `C²` smoothness or completeness. -/
theorem norm_local_euler_defect_le {U : Set E} {f : ℝ → E → E} {y : ℝ → E} {a h M L_t L_y : ℝ}
    (hh : 0 ≤ h) (hLy : 0 ≤ L_y) (hy_mem : ∀ t ∈ Set.Icc a (a + h), y t ∈ U)
    (hy_deriv : ∀ t ∈ Set.Icc a (a + h), HasDerivWithinAt y (f t (y t)) (Set.Icc a (a + h)) t)
    (hf_bound : ∀ t ∈ Set.Icc a (a + h), ‖f t (y t)‖ ≤ M)
    (hf_lip : ∀ t ∈ Set.Icc a (a + h), ∀ z ∈ U,
      ‖f t z - f a (y a)‖ ≤ L_t * (t - a) + L_y * ‖z - y a‖) :
    ‖y (a + h) - (y a + h • f a (y a))‖ ≤ (L_t + L_y * M) / 2 * h ^ 2 := by
  have hinc : ∀ t ∈ Set.Icc a (a + h), ‖y t - y a‖ ≤ M * (t - a) :=
    norm_image_sub_le_of_norm_deriv_le_segment' hy_deriv
      (fun t ht ↦ hf_bound t (Set.Ico_subset_Icc_self ht))
  let g : ℝ → E := fun t ↦ y t - y a - (t - a) • f a (y a)
  let B : ℝ → ℝ := fun t ↦ (L_t + L_y * M) / 2 * (t - a) ^ 2
  let B' : ℝ → ℝ := fun t ↦ (L_t + L_y * M) * (t - a)
  have hg_deriv : ∀ t ∈ Set.Icc a (a + h),
      HasDerivWithinAt g (f t (y t) - f a (y a)) (Set.Icc a (a + h)) t := fun t ht ↦ by
    have hlin : HasDerivWithinAt (fun s ↦ (s - a) • f a (y a)) (f a (y a))
        (Set.Icc a (a + h)) t := by
      simpa [one_smul] using
        (((hasDerivAt_id t).sub_const a).smul_const (f a (y a))).hasDerivWithinAt
    exact ((hy_deriv t ht).sub_const (y a)).sub hlin
  have hg_right : ∀ t ∈ Set.Ico a (a + h),
      HasDerivWithinAt g (f t (y t) - f a (y a)) (Set.Ici t) t :=
    fun t ht ↦ (hg_deriv t (Set.Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem ht)
  have hB_deriv : ∀ t : ℝ, HasDerivAt B (B' t) t := fun t ↦ by
    have hsq : HasDerivAt (fun s ↦ (s - a) ^ 2) (2 * (t - a)) t := by
      simpa using ((hasDerivAt_id t).sub_const a).fun_pow 2
    convert hsq.const_mul ((L_t + L_y * M) / 2) using 1; ring
  have hbound : ∀ t ∈ Set.Ico a (a + h), ‖f t (y t) - f a (y a)‖ ≤ B' t := fun t ht ↦ by
    have ht_icc : t ∈ Set.Icc a (a + h) := Set.Ico_subset_Icc_self ht
    calc ‖f t (y t) - f a (y a)‖
        ≤ L_t * (t - a) + L_y * ‖y t - y a‖ := hf_lip t ht_icc (y t) (hy_mem t ht_icc)
      _ ≤ L_t * (t - a) + L_y * (M * (t - a)) := by gcongr; exact hinc t ht_icc
      _ = B' t := by dsimp [B']; ring
  simpa [g, B, sub_add_eq_sub_sub] using image_norm_le_of_norm_deriv_right_le_deriv_boundary
    (fun t ht ↦ (hg_deriv t ht).continuousWithinAt) hg_right (by simp [g, B]) hB_deriv hbound
    (Set.right_mem_Icc.mpr (by linarith))

/-- Two-point Lipschitz corollary of `norm_local_euler_defect_le` on `[a, a + h] × U`. -/
theorem norm_local_euler_defect_le_of_lipschitzOn {U : Set E} {f : ℝ → E → E} {y : ℝ → E}
    {a h M L_t L_y : ℝ} (hh : 0 ≤ h) (hLy : 0 ≤ L_y) (hy_mem : ∀ t ∈ Set.Icc a (a + h), y t ∈ U)
    (hy_deriv : ∀ t ∈ Set.Icc a (a + h), HasDerivWithinAt y (f t (y t)) (Set.Icc a (a + h)) t)
    (hf_bound : ∀ t ∈ Set.Icc a (a + h), ‖f t (y t)‖ ≤ M)
    (hf_lip : ∀ t ∈ Set.Icc a (a + h), ∀ s ∈ Set.Icc a (a + h), ∀ z₁ ∈ U, ∀ z₂ ∈ U,
      ‖f t z₁ - f s z₂‖ ≤ L_t * |t - s| + L_y * ‖z₁ - z₂‖) :
    ‖y (a + h) - (y a + h • f a (y a))‖ ≤ (L_t + L_y * M) / 2 * h ^ 2 := by
  have ha_mem : a ∈ Set.Icc a (a + h) := Set.left_mem_Icc.mpr (by linarith)
  refine norm_local_euler_defect_le hh hLy hy_mem hy_deriv hf_bound (fun t ht z hz ↦ ?_)
  simpa [abs_of_nonneg (sub_nonneg.mpr ht.1)] using
    hf_lip t ht a ha_mem z hz (y a) (hy_mem a ha_mem)

/-- **Autonomous Forward Euler Local Truncation Defect Bound** (`L_t = 0`). -/
theorem norm_autonomous_local_euler_defect_le {U : Set E} {v : E → E} {y : ℝ → E} {a h M L : ℝ}
    (hh : 0 ≤ h) (hL : 0 ≤ L) (hy_mem : ∀ t ∈ Set.Icc a (a + h), y t ∈ U)
    (hy_deriv : ∀ t ∈ Set.Icc a (a + h), HasDerivWithinAt y (v (y t)) (Set.Icc a (a + h)) t)
    (hv_bound : ∀ t ∈ Set.Icc a (a + h), ‖v (y t)‖ ≤ M)
    (hv_lip : ∀ z₁ ∈ U, ∀ z₂ ∈ U, ‖v z₁ - v z₂‖ ≤ L * ‖z₁ - z₂‖) :
    ‖y (a + h) - forwardEulerStep v h (y a)‖ ≤ L * M / 2 * h ^ 2 := by
  have ha_mem : a ∈ Set.Icc a (a + h) := Set.left_mem_Icc.mpr (by linarith)
  simpa [forwardEulerStep_apply] using norm_local_euler_defect_le (f := fun _ z ↦ v z)
    (L_t := 0) (L_y := L) hh hL hy_mem hy_deriv hv_bound
    (fun _ _ z hz ↦ by simpa using hv_lip z hz (y a) (hy_mem a ha_mem))

end LocalDefect

/-! ### 3. Localized Global Convergence on a Subset -/

section GlobalConvergence
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma icc_step_subset {t₀ h : ℝ} {j N : ℕ} (hh : 0 ≤ h) (hj : j < N) :
    Set.Icc (t₀ + (j : ℝ) * h) (t₀ + (j : ℝ) * h + h) ⊆ Set.Icc t₀ (t₀ + (N : ℝ) * h) := by
  intro t ht
  have hj0 : 0 ≤ (j : ℝ) * h := mul_nonneg (Nat.cast_nonneg j) hh
  have hj1 : ((j : ℝ) + 1) * h ≤ (N : ℝ) * h := by gcongr; exact_mod_cast Nat.succ_le_of_lt hj
  exact ⟨by linarith [ht.1], by linarith [ht.2]⟩

/-- **Localized Forward Euler Global Error Bound (Geometric-Sum Form)** (`0 ≤ L_y`). -/
theorem norm_eulerRollout_sub_le_geom {U : Set E} {f : ℝ → E → E} {y : ℝ → E} {y₀ : E}
    {t₀ h M L_t L_y : ℝ} {N : ℕ} (hh : 0 ≤ h) (hLy : 0 ≤ L_y)
    (hy_mem : ∀ t ∈ Set.Icc t₀ (t₀ + (N : ℝ) * h), y t ∈ U)
    (hy_deriv : ∀ t ∈ Set.Icc t₀ (t₀ + (N : ℝ) * h),
      HasDerivWithinAt y (f t (y t)) (Set.Icc t₀ (t₀ + (N : ℝ) * h)) t)
    (hf_bound : ∀ t ∈ Set.Icc t₀ (t₀ + (N : ℝ) * h), ‖f t (y t)‖ ≤ M)
    (hf_lip : ∀ t ∈ Set.Icc t₀ (t₀ + (N : ℝ) * h), ∀ s ∈ Set.Icc t₀ (t₀ + (N : ℝ) * h),
      ∀ z₁ ∈ U, ∀ z₂ ∈ U, ‖f t z₁ - f s z₂‖ ≤ L_t * |t - s| + L_y * ‖z₁ - z₂‖)
    (hiter_mem : ∀ k < N, eulerRollout f t₀ h y₀ k ∈ U) :
    ∀ k ≤ N, ‖y (t₀ + (k : ℝ) * h) - eulerRollout f t₀ h y₀ k‖ ≤
      (1 + h * L_y) ^ k * ‖y t₀ - y₀‖ +
        (L_t + L_y * M) / 2 * h ^ 2 * ∑ j ∈ Finset.range k, (1 + h * L_y) ^ j := by
  let err : ℕ → ℝ := fun j ↦ ‖y (t₀ + (j : ℝ) * h) - eulerRollout f t₀ h y₀ j‖
  have hstep : ∀ j < N,
      err (j + 1) ≤ (1 + h * L_y) * err j + (L_t + L_y * M) / 2 * h ^ 2 := fun j hj ↦ by
    set tj := t₀ + (j : ℝ) * h
    have hsub := icc_step_subset (t₀ := t₀) hh hj
    have htj_mem : tj ∈ Set.Icc t₀ (t₀ + (N : ℝ) * h) :=
      hsub (Set.left_mem_Icc.mpr (by linarith))
    have hloc := norm_local_euler_defect_le_of_lipschitzOn hh hLy (fun t ht ↦ hy_mem t (hsub ht))
      (fun t ht ↦ (hy_deriv t (hsub ht)).mono hsub) (fun t ht ↦ hf_bound t (hsub ht))
      (fun t ht s hs z₁ hz₁ z₂ hz₂ ↦ hf_lip t (hsub ht) s (hsub hs) z₁ hz₁ z₂ hz₂)
    have hstab : ‖f tj (y tj) - f tj (eulerRollout f t₀ h y₀ j)‖ ≤ L_y * err j := by
      simpa using hf_lip tj htj_mem tj htj_mem (y tj) (hy_mem tj htj_mem)
        (eulerRollout f t₀ h y₀ j) (hiter_mem j hj)
    have htime : t₀ + ((j + 1 : ℕ) : ℝ) * h = tj + h := by dsimp [tj]; push_cast; ring
    have hdecomp : y (tj + h) - eulerRollout f t₀ h y₀ (j + 1) =
        (y tj - eulerRollout f t₀ h y₀ j + h • (f tj (y tj) - f tj (eulerRollout f t₀ h y₀ j))) +
          (y (tj + h) - (y tj + h • f tj (y tj))) := by
      rw [eulerRollout_succ]; simp [smul_sub]; abel
    change ‖y (t₀ + ((j + 1 : ℕ) : ℝ) * h) - eulerRollout f t₀ h y₀ (j + 1)‖ ≤ _
    rw [htime, hdecomp]
    calc ‖(y tj - eulerRollout f t₀ h y₀ j +
            h • (f tj (y tj) - f tj (eulerRollout f t₀ h y₀ j))) +
            (y (tj + h) - (y tj + h • f tj (y tj)))‖
        ≤ (‖y tj - eulerRollout f t₀ h y₀ j‖ +
            ‖h • (f tj (y tj) - f tj (eulerRollout f t₀ h y₀ j))‖) +
            (L_t + L_y * M) / 2 * h ^ 2 :=
          (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) hloc)
      _ = err j + h * ‖f tj (y tj) - f tj (eulerRollout f t₀ h y₀ j)‖ +
            (L_t + L_y * M) / 2 * h ^ 2 := by rw [norm_smul, Real.norm_of_nonneg hh]
      _ ≤ err j + h * (L_y * err j) + (L_t + L_y * M) / 2 * h ^ 2 := by gcongr
      _ = (1 + h * L_y) * err j + (L_t + L_y * M) / 2 * h ^ 2 := by ring
  intro k hk
  simpa [err] using discrete_gronwall_step_affine_pow (by positivity) hstep k hk

/-- **Localized Forward Euler Global Error Bound (Exponential Form)** (`0 < L_y`). -/
theorem norm_eulerRollout_sub_le_exp {U : Set E} {f : ℝ → E → E} {y : ℝ → E} {y₀ : E}
    {t₀ h M L_t L_y : ℝ} {N : ℕ} (hh : 0 ≤ h) (hLy : 0 < L_y)
    (hy_mem : ∀ t ∈ Set.Icc t₀ (t₀ + (N : ℝ) * h), y t ∈ U)
    (hy_deriv : ∀ t ∈ Set.Icc t₀ (t₀ + (N : ℝ) * h),
      HasDerivWithinAt y (f t (y t)) (Set.Icc t₀ (t₀ + (N : ℝ) * h)) t)
    (hf_bound : ∀ t ∈ Set.Icc t₀ (t₀ + (N : ℝ) * h), ‖f t (y t)‖ ≤ M)
    (hf_lip : ∀ t ∈ Set.Icc t₀ (t₀ + (N : ℝ) * h), ∀ s ∈ Set.Icc t₀ (t₀ + (N : ℝ) * h),
      ∀ z₁ ∈ U, ∀ z₂ ∈ U, ‖f t z₁ - f s z₂‖ ≤ L_t * |t - s| + L_y * ‖z₁ - z₂‖)
    (hiter_mem : ∀ k < N, eulerRollout f t₀ h y₀ k ∈ U) :
    ∀ k ≤ N, ‖y (t₀ + (k : ℝ) * h) - eulerRollout f t₀ h y₀ k‖ ≤
      Real.exp ((k : ℝ) * h * L_y) * ‖y t₀ - y₀‖ +
        (L_t + L_y * M) / (2 * L_y) * (Real.exp ((k : ℝ) * h * L_y) - 1) * h := by
  intro k hk
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos; · simp
  rcases hh.eq_or_lt with rfl | hh_pos; · simp
  have hgeom := norm_eulerRollout_sub_le_geom hh hLy.le hy_mem hy_deriv hf_bound hf_lip hiter_mem
    k hk
  have h1N : 1 ≤ N := le_trans hk_pos hk
  have ht0_mem : t₀ ∈ Set.Icc t₀ (t₀ + (N : ℝ) * h) :=
    ⟨le_rfl, by linarith [mul_nonneg (Nat.cast_nonneg N) hh]⟩
  have ht1_mem : t₀ + h ∈ Set.Icc t₀ (t₀ + (N : ℝ) * h) :=
    ⟨by linarith, by
      have h1 : (1 : ℝ) * h ≤ (N : ℝ) * h := by gcongr; exact_mod_cast h1N
      linarith⟩
  have hM_nonneg : 0 ≤ M := (norm_nonneg _).trans (hf_bound t₀ ht0_mem)
  have hLt_nonneg : 0 ≤ L_t := by
    have h0 := hf_lip (t₀ + h) ht1_mem t₀ ht0_mem (y t₀) (hy_mem t₀ ht0_mem)
      (y t₀) (hy_mem t₀ ht0_mem)
    rw [sub_self, norm_zero, mul_zero, add_zero, add_sub_cancel_left, abs_of_pos hh_pos] at h0
    exact nonneg_of_mul_nonneg_left ((norm_nonneg _).trans h0) hh_pos
  have hcoeff_nonneg : 0 ≤ (L_t + L_y * M) / (2 * L_y) := by positivity
  have hexp_pow : (1 + h * L_y) ^ k ≤ Real.exp ((k : ℝ) * h * L_y) := by
    have hp := PaperLib.NumericalAnalysis.pow_one_add_mul_le_exp hh hLy.le k
    rwa [show L_y * ((k : ℝ) * h) = (k : ℝ) * h * L_y by ring] at hp
  have hsum_eq : (L_t + L_y * M) / 2 * h ^ 2 * (∑ j ∈ Finset.range k, (1 + h * L_y) ^ j) =
      (L_t + L_y * M) / (2 * L_y) * ((1 + h * L_y) ^ k - 1) * h := by
    have hLy_ne : L_y ≠ 0 := hLy.ne'; have hh_ne : h ≠ 0 := hh_pos.ne'
    have hgs : (h * L_y) * ∑ j ∈ Finset.range k, (1 + h * L_y) ^ j = (1 + h * L_y) ^ k - 1 := by
      simpa [mul_comm] using geom_sum_mul (1 + h * L_y) k
    calc (L_t + L_y * M) / 2 * h ^ 2 * (∑ j ∈ Finset.range k, (1 + h * L_y) ^ j)
        = (L_t + L_y * M) / (2 * L_y) * h *
            ((h * L_y) * ∑ j ∈ Finset.range k, (1 + h * L_y) ^ j) := by field_simp [hLy_ne, hh_ne]
      _ = (L_t + L_y * M) / (2 * L_y) * ((1 + h * L_y) ^ k - 1) * h := by
          rw [hgs]; ring
  rw [hsum_eq] at hgeom; refine hgeom.trans ?_; gcongr

/-- **Iserles Localized Forward Euler Convergence Bound**: for `y₀ = y t₀`, common Lipschitz
constant `0 < lam'`, `0 < h`, `0 ≤ tStar`, and `k ≤ ⌊tStar / h⌋₊`, if `y` on `[t₀, t₀ + tStar]`
and preceding iterates lie in `U`, the global error is at most
`(1 + M) / 2 * (exp (tStar * lam') - 1) * h`. -/
theorem norm_iserles_euler_sub_le {U : Set E} {f : ℝ → E → E} {y : ℝ → E}
    {t₀ tStar h M lam' : ℝ} {k : ℕ}
    (hlam : 0 < lam') (hh : 0 < h) (htStar : 0 ≤ tStar) (hk : k ≤ Nat.floor (tStar / h))
    (hy_mem : ∀ t ∈ Set.Icc t₀ (t₀ + tStar), y t ∈ U)
    (hy_deriv : ∀ t ∈ Set.Icc t₀ (t₀ + tStar),
      HasDerivWithinAt y (f t (y t)) (Set.Icc t₀ (t₀ + tStar)) t)
    (hf_bound : ∀ t ∈ Set.Icc t₀ (t₀ + tStar), ‖f t (y t)‖ ≤ M)
    (hf_lip : ∀ t ∈ Set.Icc t₀ (t₀ + tStar), ∀ s ∈ Set.Icc t₀ (t₀ + tStar),
      ∀ z₁ ∈ U, ∀ z₂ ∈ U, ‖f t z₁ - f s z₂‖ ≤ lam' * |t - s| + lam' * ‖z₁ - z₂‖)
    (hiter_mem : ∀ j < k, eulerRollout f t₀ h (y t₀) j ∈ U) :
    ‖y (t₀ + (k : ℝ) * h) - eulerRollout f t₀ h (y t₀) k‖ ≤
      (1 + M) / 2 * (Real.exp (tStar * lam') - 1) * h := by
  have hk_mul : (k : ℝ) * h ≤ tStar :=
    (le_div_iff₀ hh).mp ((Nat.le_floor_iff (div_nonneg htStar hh.le)).mp hk)
  have hsub : Set.Icc t₀ (t₀ + (k : ℝ) * h) ⊆ Set.Icc t₀ (t₀ + tStar) :=
    fun t ht ↦ ⟨ht.1, by linarith [ht.2]⟩
  have hexp := norm_eulerRollout_sub_le_exp hh.le hlam (fun t ht ↦ hy_mem t (hsub ht))
    (fun t ht ↦ (hy_deriv t (hsub ht)).mono hsub) (fun t ht ↦ hf_bound t (hsub ht))
    (fun t ht s hs z₁ hz₁ z₂ hz₂ ↦ hf_lip t (hsub ht) s (hsub hs) z₁ hz₁ z₂ hz₂)
    hiter_mem k le_rfl
  have hM_nonneg : 0 ≤ M := (norm_nonneg _).trans (hf_bound t₀ ⟨le_rfl, by linarith⟩)
  have hratio : (lam' + lam' * M) / (2 * lam') = (1 + M) / 2 := by
    have hne : lam' ≠ 0 := hlam.ne'; field_simp [hne]
  rw [sub_self, norm_zero, mul_zero, zero_add, hratio] at hexp; refine hexp.trans ?_; gcongr

/-- **Sharp Autonomous Localized Forward Euler Global Error Bound**: for `v : E → E` with
`‖v z₁ - v z₂‖ ≤ L * ‖z₁ - z₂‖` (`0 ≤ L`) and `‖v z‖ ≤ M` on `U`, `0 ≤ h`, `k * h ≤ tStar`, and
preceding iterates in `U`, the global error is at most `M / 2 * (exp (tStar * L) - 1) * h`. -/
theorem norm_autonomous_euler_iterate_sub_le {U : Set E} {v : E → E} {y : ℝ → E}
    {tStar h M L : ℝ} {k : ℕ} (hh : 0 ≤ h) (hL : 0 ≤ L) (hk : (k : ℝ) * h ≤ tStar)
    (hy_mem : ∀ t ∈ Set.Icc 0 tStar, y t ∈ U)
    (hy_deriv : ∀ t ∈ Set.Icc 0 tStar, HasDerivWithinAt y (v (y t)) (Set.Icc 0 tStar) t)
    (hv_bound : ∀ z ∈ U, ‖v z‖ ≤ M)
    (hv_lip : ∀ z₁ ∈ U, ∀ z₂ ∈ U, ‖v z₁ - v z₂‖ ≤ L * ‖z₁ - z₂‖)
    (hiter_mem : ∀ j < k, (forwardEulerStep v h)^[j] (y 0) ∈ U) :
    ‖y ((k : ℝ) * h) - (forwardEulerStep v h)^[k] (y 0)‖ ≤
      M / 2 * (Real.exp (tStar * L) - 1) * h := by
  have htStar : 0 ≤ tStar := le_trans (mul_nonneg (Nat.cast_nonneg k) hh) hk
  have hM_nonneg : 0 ≤ M := (norm_nonneg _).trans (hv_bound (y 0) (hy_mem 0 ⟨le_rfl, htStar⟩))
  have hsub : Set.Icc (0 : ℝ) ((k : ℝ) * h) ⊆ Set.Icc 0 tStar :=
    fun t ht ↦ ⟨ht.1, ht.2.trans hk⟩
  have hbound := norm_forwardEulerStep_iterate_exact_init_sub_le_exp hh hL
    (fun t ht ↦ hy_mem t (hsub ht)) (fun t ht ↦ (hy_deriv t (hsub ht)).mono hsub)
    hiter_mem hv_bound hv_lip
  rw [norm_sub_rev] at hbound
  have hexp : Real.exp (L * ((k : ℝ) * h)) - 1 ≤ Real.exp (tStar * L) - 1 := by
    rw [mul_comm L]
    gcongr
  calc
    ‖y ((k : ℝ) * h) - (forwardEulerStep v h)^[k] (y 0)‖
        ≤ h * M / 2 * (Real.exp (L * ((k : ℝ) * h)) - 1) := hbound
    _ ≤ h * M / 2 * (Real.exp (tStar * L) - 1) := by gcongr
    _ = M / 2 * (Real.exp (tStar * L) - 1) * h := by ring

/-- Autonomous corollary with the unsharpened prefactor `(1 + M) / 2`. -/
theorem norm_autonomous_euler_iterate_sub_le_iserles {U : Set E} {v : E → E} {y : ℝ → E}
    {tStar h M L : ℝ} {k : ℕ} (hh : 0 ≤ h) (hL : 0 ≤ L) (hk : (k : ℝ) * h ≤ tStar)
    (hy_mem : ∀ t ∈ Set.Icc 0 tStar, y t ∈ U)
    (hy_deriv : ∀ t ∈ Set.Icc 0 tStar, HasDerivWithinAt y (v (y t)) (Set.Icc 0 tStar) t)
    (hv_bound : ∀ z ∈ U, ‖v z‖ ≤ M)
    (hv_lip : ∀ z₁ ∈ U, ∀ z₂ ∈ U, ‖v z₁ - v z₂‖ ≤ L * ‖z₁ - z₂‖)
    (hiter_mem : ∀ j < k, (forwardEulerStep v h)^[j] (y 0) ∈ U) :
    ‖y ((k : ℝ) * h) - (forwardEulerStep v h)^[k] (y 0)‖ ≤
      (1 + M) / 2 * (Real.exp (tStar * L) - 1) * h := by
  have htStar : 0 ≤ tStar := le_trans (mul_nonneg (Nat.cast_nonneg k) hh) hk
  have hexp_sub_nonneg : 0 ≤ Real.exp (tStar * L) - 1 :=
    sub_nonneg.mpr (Real.one_le_exp (mul_nonneg htStar hL))
  refine (norm_autonomous_euler_iterate_sub_le hh hL hk hy_mem hy_deriv hv_bound hv_lip
    hiter_mem).trans ?_
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by linarith) hexp_sub_nonneg) hh

end GlobalConvergence

/-! ### 4. Automatic Localization via Tube Containment -/

section TubeLocalization
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Automatic Tube Localization for Non-Autonomous Forward Euler**: when the closed `r`-tube
(`0 ≤ r`) around `y([t₀, t₀ + tStar])` lies in `U` and the global error envelope is at most `r`,
strong induction yields both `eulerRollout f t₀ h y₀ k ∈ U` and the global error bound. -/
theorem norm_eulerRollout_sub_le_of_tube {U : Set E} {f : ℝ → E → E} {y : ℝ → E} {y₀ : E}
    {t₀ tStar h M L_t L_y r : ℝ} {k : ℕ} (hh : 0 ≤ h) (hLy : 0 < L_y) (hr_nonneg : 0 ≤ r)
    (hr : Real.exp (tStar * L_y) * ‖y t₀ - y₀‖ +
      (L_t + L_y * M) / (2 * L_y) * (Real.exp (tStar * L_y) - 1) * h ≤ r)
    (hr_tube : ∀ t ∈ Set.Icc t₀ (t₀ + tStar), Metric.closedBall (y t) r ⊆ U)
    (hy_deriv : ∀ t ∈ Set.Icc t₀ (t₀ + tStar),
      HasDerivWithinAt y (f t (y t)) (Set.Icc t₀ (t₀ + tStar)) t)
    (hf_bound : ∀ t ∈ Set.Icc t₀ (t₀ + tStar), ‖f t (y t)‖ ≤ M)
    (hf_lip : ∀ t ∈ Set.Icc t₀ (t₀ + tStar), ∀ s ∈ Set.Icc t₀ (t₀ + tStar),
      ∀ z₁ ∈ U, ∀ z₂ ∈ U, ‖f t z₁ - f s z₂‖ ≤ L_t * |t - s| + L_y * ‖z₁ - z₂‖)
    (hk : (k : ℝ) * h ≤ tStar) :
    eulerRollout f t₀ h y₀ k ∈ U ∧
      ‖y (t₀ + (k : ℝ) * h) - eulerRollout f t₀ h y₀ k‖ ≤
        Real.exp (tStar * L_y) * ‖y t₀ - y₀‖ +
          (L_t + L_y * M) / (2 * L_y) * (Real.exp (tStar * L_y) - 1) * h := by
  have hy_mem : ∀ t ∈ Set.Icc t₀ (t₀ + tStar), y t ∈ U :=
    fun t ht ↦ hr_tube t ht (Metric.mem_closedBall_self hr_nonneg)
  induction k using Nat.strong_induction_on with
  | ind m ih =>
    have hm_nonneg : 0 ≤ (m : ℝ) * h := mul_nonneg (Nat.cast_nonneg m) hh
    have htStar : 0 ≤ tStar := le_trans hm_nonneg hk
    have hsub : Set.Icc t₀ (t₀ + (m : ℝ) * h) ⊆ Set.Icc t₀ (t₀ + tStar) :=
      fun t ht ↦ ⟨ht.1, by linarith [ht.2]⟩
    have hiter_prev : ∀ j < m, eulerRollout f t₀ h y₀ j ∈ U := fun j hj ↦
      (ih j hj (le_trans (by gcongr) hk)).1
    have hexp_m := norm_eulerRollout_sub_le_exp hh hLy (fun t ht ↦ hy_mem t (hsub ht))
      (fun t ht ↦ (hy_deriv t (hsub ht)).mono hsub) (fun t ht ↦ hf_bound t (hsub ht))
      (fun t ht s hs z₁ hz₁ z₂ hz₂ ↦ hf_lip t (hsub ht) s (hsub hs) z₁ hz₁ z₂ hz₂)
      hiter_prev m le_rfl
    have herr_le : ‖y (t₀ + (m : ℝ) * h) - eulerRollout f t₀ h y₀ m‖ ≤
        Real.exp (tStar * L_y) * ‖y t₀ - y₀‖ +
          (L_t + L_y * M) / (2 * L_y) * (Real.exp (tStar * L_y) - 1) * h := by
      rcases htStar.eq_or_lt with ht0 | ht_pos
      · have hm0 : (m : ℝ) * h = 0 := le_antisymm (ht0 ▸ hk) hm_nonneg
        simpa [hm0, ← ht0] using hexp_m
      · have ht0_mem : t₀ ∈ Set.Icc t₀ (t₀ + tStar) := ⟨le_rfl, by linarith⟩
        have htS_mem : t₀ + tStar ∈ Set.Icc t₀ (t₀ + tStar) := ⟨by linarith, le_rfl⟩
        have hM_nonneg : 0 ≤ M := (norm_nonneg _).trans (hf_bound t₀ ht0_mem)
        have hLt_nonneg : 0 ≤ L_t := by
          have h0 := hf_lip (t₀ + tStar) htS_mem t₀ ht0_mem (y t₀) (hy_mem t₀ ht0_mem)
            (y t₀) (hy_mem t₀ ht0_mem)
          rw [sub_self, norm_zero, mul_zero, add_zero, add_sub_cancel_left,
            abs_of_pos ht_pos] at h0
          exact nonneg_of_mul_nonneg_left ((norm_nonneg _).trans h0) ht_pos
        have hcoeff_nonneg : 0 ≤ (L_t + L_y * M) / (2 * L_y) := by positivity
        refine hexp_m.trans ?_; gcongr
    have hm_ball : eulerRollout f t₀ h y₀ m ∈ Metric.closedBall (y (t₀ + (m : ℝ) * h)) r := by
      rw [Metric.mem_closedBall, dist_comm, dist_eq_norm]; exact herr_le.trans hr
    exact ⟨hr_tube (t₀ + (m : ℝ) * h) ⟨by linarith, by linarith⟩ hm_ball, herr_le⟩

/-- **Automatic Tube Localization for Autonomous Forward Euler**: if the closed `r`-tube (`0 ≤ r`)
around `y([0, tStar])` lies in `U` and `M / 2 * (exp (tStar * L) - 1) * h ≤ r`, then every step
`k` (`k * h ≤ tStar`) satisfies `(forwardEulerStep v h)^[k] (y 0) ∈ U` and the sharp bound. -/
theorem norm_autonomous_euler_iterate_sub_le_of_tube {U : Set E} {v : E → E} {y : ℝ → E}
    {tStar h M L r : ℝ} {k : ℕ} (hh : 0 ≤ h) (hL : 0 ≤ L) (hr_nonneg : 0 ≤ r)
    (hr : M / 2 * (Real.exp (tStar * L) - 1) * h ≤ r)
    (hr_tube : ∀ t ∈ Set.Icc 0 tStar, Metric.closedBall (y t) r ⊆ U)
    (hy_deriv : ∀ t ∈ Set.Icc 0 tStar, HasDerivWithinAt y (v (y t)) (Set.Icc 0 tStar) t)
    (hv_bound : ∀ z ∈ U, ‖v z‖ ≤ M)
    (hv_lip : ∀ z₁ ∈ U, ∀ z₂ ∈ U, ‖v z₁ - v z₂‖ ≤ L * ‖z₁ - z₂‖)
    (hk : (k : ℝ) * h ≤ tStar) :
    (forwardEulerStep v h)^[k] (y 0) ∈ U ∧
      ‖y ((k : ℝ) * h) - (forwardEulerStep v h)^[k] (y 0)‖ ≤
        M / 2 * (Real.exp (tStar * L) - 1) * h := by
  have hy_mem : ∀ t ∈ Set.Icc 0 tStar, y t ∈ U :=
    fun t ht ↦ hr_tube t ht (Metric.mem_closedBall_self hr_nonneg)
  induction k using Nat.strong_induction_on with
  | ind m ih =>
    have hm_nonneg : 0 ≤ (m : ℝ) * h := mul_nonneg (Nat.cast_nonneg m) hh
    have hiter_prev : ∀ j < m, (forwardEulerStep v h)^[j] (y 0) ∈ U := fun j hj ↦
      (ih j hj (le_trans (by gcongr) hk)).1
    have herr_le := norm_autonomous_euler_iterate_sub_le hh hL hk hy_mem hy_deriv hv_bound hv_lip
      hiter_prev
    have hm_ball : (forwardEulerStep v h)^[m] (y 0) ∈ Metric.closedBall (y ((m : ℝ) * h)) r := by
      rw [Metric.mem_closedBall, dist_comm, dist_eq_norm]; exact herr_le.trans hr
    exact ⟨hr_tube ((m : ℝ) * h) ⟨hm_nonneg, hk⟩ hm_ball, herr_le⟩

end TubeLocalization

/-! ### 5. Order-One Sharpness and Linear Test-Problem Witnesses -/

section Sharpness

/-- Exact `k`-step Forward Euler formula for `y ↦ a • y` on any real module `V`. -/
theorem forwardEulerStep_smul_iterate {V : Type*} [AddCommGroup V] [Module ℝ V]
    (a h : ℝ) (y₀ : V) (k : ℕ) :
    (forwardEulerStep (fun y : V ↦ a • y) h)^[k] y₀ = (1 + h * a) ^ k • y₀ := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih, forwardEulerStep_apply, smul_smul, smul_smul,
      ← add_smul, pow_succ]
    congr 1; ring

private lemma half_sq_le_exp_sub_one_add {h : ℝ} (hh : 0 ≤ h) :
    h ^ 2 / 2 ≤ Real.exp h - (1 + h) := by
  have hsum := Real.sum_le_exp_of_nonneg hh 3
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at hsum
  norm_num [Nat.factorial] at hsum; linarith

private lemma nat_mul_sub_le_pow_sub_pow {a b : ℝ} (hb : 1 ≤ b) (hba : b ≤ a) (n : ℕ) :
    (n : ℝ) * (a - b) ≤ a ^ n - b ^ n := by
  induction n with
  | zero => simp
  | succ m ih =>
    have ha1 : 1 ≤ a := le_trans hb hba
    have hsub : 0 ≤ a - b := sub_nonneg.mpr hba
    have hpow : 0 ≤ a ^ m - b ^ m := le_trans (mul_nonneg (Nat.cast_nonneg m) hsub) ih
    have h1 : (m : ℝ) * (a - b) ≤ a * (a ^ m - b ^ m) := by
      simpa using mul_le_mul ha1 ih (by positivity) (by positivity)
    have h2 : a - b ≤ b ^ m * (a - b) := by
      simpa using mul_le_mul_of_nonneg_right (one_le_pow₀ hb (n := m)) hsub
    have hident : a ^ (m + 1) - b ^ (m + 1) = a * (a ^ m - b ^ m) + b ^ m * (a - b) := by ring
    push_cast; linarith

/-- Single-step quadratic lower bound `h ^ 2 / 2 * ‖y₀‖` for `y'(t) = y(t)` (`0 ≤ h`). -/
theorem le_norm_local_euler_defect_id {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {h : ℝ} (hh : 0 ≤ h) (y₀ : E) :
    h ^ 2 / 2 * ‖y₀‖ ≤ ‖Real.exp h • y₀ - forwardEulerStep id h y₀‖ := by
  have hdiff : Real.exp h • y₀ - forwardEulerStep id h y₀ = (Real.exp h - (1 + h)) • y₀ := by
    rw [forwardEulerStep_apply, id_eq, sub_smul, add_smul, one_smul]
  have hpos : 0 ≤ Real.exp h - (1 + h) := le_trans (by positivity) (half_sq_le_exp_sub_one_add hh)
  rw [hdiff, norm_smul, Real.norm_of_nonneg hpos]
  exact mul_le_mul_of_nonneg_right (half_sq_le_exp_sub_one_add hh) (norm_nonneg y₀)

/-- Uniform global `Ω(1 / n)` lower bound at `T = 1` for `y'(t) = y(t)` (`n ≥ 1`), showing that
the global `O(h)` Forward Euler convergence rate cannot be improved to `o(h)`. -/
theorem le_norm_global_euler_error_id_unit {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ} (hn : 1 ≤ n) (y₀ : E) :
    (1 / 2 : ℝ) * (1 / (n : ℝ)) * ‖y₀‖ ≤
      ‖Real.exp 1 • y₀ - (forwardEulerStep id (1 / (n : ℝ)))^[n] y₀‖ := by
  set h : ℝ := 1 / (n : ℝ)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hh_pos : 0 < h := by positivity
  have hgap : h ^ 2 / 2 ≤ Real.exp h - (1 + h) := half_sq_le_exp_sub_one_add hh_pos.le
  have hba : 1 + h ≤ Real.exp h := by linarith [show 0 ≤ h ^ 2 / 2 by positivity]
  have hexp_pow : (Real.exp h) ^ n = Real.exp 1 := by
    rw [← Real.exp_natCast_mul]; congr 1; dsimp [h]; field_simp [hn_pos.ne']
  have htele : (1 / 2 : ℝ) * h ≤ Real.exp 1 - (1 + h) ^ n := by
    have hstep := nat_mul_sub_le_pow_sub_pow (by linarith : 1 ≤ 1 + h) hba n
    rw [hexp_pow] at hstep
    have hprod : (1 / 2 : ℝ) * h = (n : ℝ) * (h ^ 2 / 2) := by dsimp [h]; field_simp [hn_pos.ne']
    exact (hprod.trans_le (by gcongr)).trans hstep
  rw [forwardEulerStep_id_iterate, ← sub_smul, norm_smul,
    Real.norm_of_nonneg (le_trans (by positivity) htele)]
  exact mul_le_mul_of_nonneg_right htele (norm_nonneg y₀)

/-- Matching two-sided `Θ(1 / n)` global error bounds at `T = 1`, pairing the lower bound with
`norm_autonomous_euler_iterate_sub_le` on `Metric.closedBall 0 (exp 1 * ‖y₀‖)`. -/
theorem norm_global_euler_error_id_unit_bounds {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {n : ℕ} (hn : 1 ≤ n) (y₀ : E) :
    (1 / 2 : ℝ) * (1 / (n : ℝ)) * ‖y₀‖ ≤
        ‖Real.exp 1 • y₀ - (forwardEulerStep id (1 / (n : ℝ)))^[n] y₀‖ ∧
      ‖Real.exp 1 • y₀ - (forwardEulerStep id (1 / (n : ℝ)))^[n] y₀‖ ≤
        Real.exp 1 * (Real.exp 1 - 1) / 2 * (1 / (n : ℝ)) * ‖y₀‖ := by
  refine ⟨le_norm_global_euler_error_id_unit hn y₀, ?_⟩
  set h : ℝ := 1 / (n : ℝ)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hh_nonneg : 0 ≤ h := by positivity
  have hnh : (n : ℝ) * h = 1 := by dsimp [h]; field_simp [hn_pos.ne']
  let U : Set E := Metric.closedBall 0 (Real.exp 1 * ‖y₀‖)
  let y : ℝ → E := fun t ↦ Real.exp t • y₀
  have hy_mem : ∀ t ∈ Set.Icc (0 : ℝ) 1, y t ∈ U := fun t ht ↦ by
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul,
      Real.norm_of_nonneg (Real.exp_pos t).le]
    gcongr; exact ht.2
  have hy_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt y (id (y t)) (Set.Icc 0 1) t :=
    fun t _ ↦ by simpa [y] using ((Real.hasDerivAt_exp t).smul_const y₀).hasDerivWithinAt
  have hv_bound : ∀ z ∈ U, ‖id z‖ ≤ Real.exp 1 * ‖y₀‖ :=
    fun z hz ↦ by simpa [U, Metric.mem_closedBall, dist_zero_right] using hz
  have hv_lip : ∀ z₁ ∈ U, ∀ z₂ ∈ U, ‖id z₁ - id z₂‖ ≤ 1 * ‖z₁ - z₂‖ := fun _ _ _ _ ↦ by simp
  have hiter_mem : ∀ j < n, (forwardEulerStep id h)^[j] (y 0) ∈ U := fun j hj ↦ by
    have hj_div : (j : ℝ) * h ≤ 1 := by rw [← hnh]; gcongr
    have hpow_le : (1 + h) ^ j ≤ Real.exp 1 := by
      have hp := PaperLib.NumericalAnalysis.pow_one_add_mul_le_exp hh_nonneg zero_le_one j
      rw [mul_one, one_mul] at hp
      exact hp.trans (Real.exp_le_exp.mpr hj_div)
    have hy0 : y 0 = y₀ := by simp [y]
    rw [Metric.mem_closedBall, dist_zero_right, hy0, forwardEulerStep_id_iterate, norm_smul,
      Real.norm_of_nonneg (pow_nonneg (by positivity) j)]
    exact mul_le_mul_of_nonneg_right hpow_le (norm_nonneg y₀)
  have hup := norm_autonomous_euler_iterate_sub_le (U := U) (v := id) (y := y)
    (tStar := 1) (h := h) (M := Real.exp 1 * ‖y₀‖) (L := 1) (k := n)
    hh_nonneg zero_le_one hnh.le hy_mem hy_deriv hv_bound hv_lip hiter_mem
  have hy0 : y 0 = y₀ := by simp [y]
  have hy1 : y ((n : ℝ) * h) = Real.exp 1 • y₀ := by simp [y, hnh]
  rw [hy0, hy1, mul_one] at hup; exact hup.trans_eq (by ring)

/-- Non-vacuity and strict order-one witness on any nontrivial real normed space `E`. -/
theorem exists_global_euler_order_one_sharp (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Nontrivial E] :
    ∃ y₀ : E, y₀ ≠ 0 ∧ ∀ n : ℕ, 1 ≤ n →
      0 < (1 / 2 : ℝ) * (1 / (n : ℝ)) * ‖y₀‖ ∧
        (1 / 2 : ℝ) * (1 / (n : ℝ)) * ‖y₀‖ ≤
          ‖Real.exp 1 • y₀ - (forwardEulerStep id (1 / (n : ℝ)))^[n] y₀‖ ∧
        ‖Real.exp 1 • y₀ - (forwardEulerStep id (1 / (n : ℝ)))^[n] y₀‖ ≤
          Real.exp 1 * (Real.exp 1 - 1) / 2 * (1 / (n : ℝ)) * ‖y₀‖ := by
  obtain ⟨y₀, hy₀⟩ := exists_ne (0 : E)
  refine ⟨y₀, hy₀, fun n hn ↦ ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hy₀_pos : 0 < ‖y₀‖ := norm_pos_iff.mpr hy₀
  exact ⟨by positivity, norm_global_euler_error_id_unit_bounds hn y₀⟩

end Sharpness

end NumericalAnalysis

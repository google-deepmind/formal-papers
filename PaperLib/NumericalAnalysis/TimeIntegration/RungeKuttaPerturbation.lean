module

public import PaperLib.NumericalAnalysis.TimeIntegration.DeferredCorrection

/-!
# Runge–Kutta Stage Perturbation Stability and Variable-Step Discrete Grönwall Estimates

A priori perturbation bounds for implicit and explicit Runge–Kutta stage equations and step
readouts in the Lipschitz contraction regime $|h| \|A\|_\infty L \le \theta < 1$, together with
variable-step discrete Grönwall global error propagation and sharpness witnesses.

## Main declarations

- `ButcherTableau.norm_stage_sub_of_perturbed_le`,
  `ButcherTableau.norm_stage_apply_sub_of_perturbed_le`,
  `ButcherTableau.norm_step_sub_of_perturbed_le`,
  `ButcherTableau.norm_step_sub_of_perturbed_uniform_le`,
  `ButcherTableau.norm_stage_sub_of_perturbed_const_le`,
  `ButcherTableau.norm_step_sub_of_perturbed_const_le`,
  `ButcherTableau.norm_step_sub_of_perturbed_const_uniform_le`.
- `ButcherTableau.norm_grid_sub_le_exp_sum`,
  `ButcherTableau.norm_grid_sub_le_of_local_error`,
  `ButcherTableau.norm_grid_sub_le_of_local_error_zero_init`,
  `ButcherTableau.norm_grid_sub_le_of_zero_local_error`,
  `ButcherTableau.norm_euler_grid_sub_le_of_local_error`.
- `ButcherTableau.norm_stage_sub_of_perturbed_zero_rhs_le`,
  `ButcherTableau.exists_perturbed_stage_zero_rhs_eq`,
  `ButcherTableau.exists_perturbed_stage_sharp`,
  `ButcherTableau.exists_grid_zero_init_sharp`.

## References

* Radoslaw Pytlak, Damian Suski, *Numerical procedure for optimal control of hybrid systems with
  sliding modes, Part I*, arXiv:2101.05829 (2021) (source licensed under CC BY 4.0).
-/

public section

namespace ButcherTableau

/-! ### Perturbed Runge–Kutta Stage and Step Stability -/

section PerturbedStages

variable {s : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma norm_matrix_stage_diff_le (T : ButcherTableau s) {f : ℝ → E → E} {L θ t₀ h : ℝ}
    (hf : ∀ j : Fin s, ∀ u v : E,
      ‖f (t₀ + h * T.nodes j) u - f (t₀ + h * T.nodes j) v‖ ≤ L * ‖u - v‖)
    (hL : 0 ≤ L) (hh : |h| * T.rowSumNorm * L ≤ θ) (Y Z : Fin s → E) (i : Fin s) :
    ‖h • ∑ j : Fin s, T.matrix i j •
        (f (t₀ + h * T.nodes j) (Y j) - f (t₀ + h * T.nodes j) (Z j))‖ ≤ θ * ‖Y - Z‖ := by
  rw [norm_smul, Real.norm_eq_abs]
  calc
    |h| * ‖∑ j : Fin s, T.matrix i j •
        (f (t₀ + h * T.nodes j) (Y j) - f (t₀ + h * T.nodes j) (Z j))‖
        ≤ |h| * ∑ j : Fin s, ‖T.matrix i j •
            (f (t₀ + h * T.nodes j) (Y j) - f (t₀ + h * T.nodes j) (Z j))‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (abs_nonneg h)
    _ = |h| * ∑ j : Fin s,
          |T.matrix i j| * ‖f (t₀ + h * T.nodes j) (Y j) - f (t₀ + h * T.nodes j) (Z j)‖ := by
          simp [norm_smul]
    _ ≤ |h| * ∑ j : Fin s, |T.matrix i j| * (L * ‖Y - Z‖) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left
            ((hf j (Y j) (Z j)).trans (mul_le_mul_of_nonneg_left (norm_le_pi_norm (Y - Z) j) hL))
            (abs_nonneg _)) (abs_nonneg h)
    _ = |h| * (∑ j : Fin s, |T.matrix i j|) * L * ‖Y - Z‖ := by rw [← Finset.sum_mul]; ring
    _ ≤ |h| * T.rowSumNorm * L * ‖Y - Z‖ := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (T.sum_abs_matrix_le_rowSumNorm i) (abs_nonneg h)) hL)
          (norm_nonneg _)
    _ ≤ θ * ‖Y - Z‖ := mul_le_mul_of_nonneg_right hh (norm_nonneg _)

/-- Stage-vector perturbation bound for an `s`-stage Runge–Kutta method in the Lipschitz
contraction regime `|h| * T.rowSumNorm * L ≤ θ` (`0 ≤ L`, `0 ≤ θ < 1`): if `Y_nom` solves the
nominal non-autonomous stage system and `Y_pert` solves the stage system perturbed by `δ` with
`‖δ i‖ ≤ Δ` (`0 ≤ Δ`), then `‖Y_pert - Y_nom‖ ≤ (1 - θ)⁻¹ * Δ`. -/
theorem norm_stage_sub_of_perturbed_le (T : ButcherTableau s) {f : ℝ → E → E}
    {L θ t₀ h Δ : ℝ} {y₀ : E} {Y_nom Y_pert δ : Fin s → E}
    (hf : ∀ j : Fin s, ∀ u v : E,
      ‖f (t₀ + h * T.nodes j) u - f (t₀ + h * T.nodes j) v‖ ≤ L * ‖u - v‖)
    (hL : 0 ≤ L) (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) (hh : |h| * T.rowSumNorm * L ≤ θ)
    (hΔ : 0 ≤ Δ) (hnom : T.IsStageSolutionNonauto f t₀ h y₀ Y_nom)
    (hpert : ∀ i : Fin s,
      Y_pert i = y₀ + h • ∑ j : Fin s, T.matrix i j • f (t₀ + h * T.nodes j) (Y_pert j) + δ i)
    (hδ : ∀ i : Fin s, ‖δ i‖ ≤ Δ) :
    ‖Y_pert - Y_nom‖ ≤ (1 - θ)⁻¹ * Δ := by
  have hcomp : ∀ i : Fin s, ‖Y_pert i - Y_nom i‖ ≤ θ * ‖Y_pert - Y_nom‖ + Δ := by
    intro i
    have hnom_i := isStageSolutionNonauto_iff_forall.mp hnom i
    have hdiff : Y_pert i - Y_nom i =
        h • ∑ j : Fin s, T.matrix i j •
          (f (t₀ + h * T.nodes j) (Y_pert j) - f (t₀ + h * T.nodes j) (Y_nom j)) + δ i := by
      rw [hpert i, ← hnom_i, add_sub_right_comm, add_sub_add_left_eq_sub, ← smul_sub,
        ← Finset.sum_sub_distrib]
      simp_rw [← smul_sub]
    calc
      ‖Y_pert i - Y_nom i‖
          ≤ ‖h • ∑ j : Fin s, T.matrix i j •
              (f (t₀ + h * T.nodes j) (Y_pert j) - f (t₀ + h * T.nodes j) (Y_nom j))‖ +
              ‖δ i‖ := hdiff ▸ norm_add_le _ _
      _ ≤ θ * ‖Y_pert - Y_nom‖ + Δ :=
            add_le_add (T.norm_matrix_stage_diff_le hf hL hh Y_pert Y_nom i) (hδ i)
  have hsup : ‖Y_pert - Y_nom‖ ≤ θ * ‖Y_pert - Y_nom‖ + Δ :=
    (pi_norm_le_iff_of_nonneg (add_nonneg (mul_nonneg hθ0 (norm_nonneg _)) hΔ)).2 hcomp
  have h1θ : 0 < 1 - θ := sub_pos.mpr hθ1
  have hmul : (1 - θ) * ‖Y_pert - Y_nom‖ ≤ Δ := by linarith
  calc
    ‖Y_pert - Y_nom‖ = (1 - θ)⁻¹ * ((1 - θ) * ‖Y_pert - Y_nom‖) := by
      rw [← mul_assoc, inv_mul_cancel₀ h1θ.ne', one_mul]
    _ ≤ (1 - θ)⁻¹ * Δ := mul_le_mul_of_nonneg_left hmul (inv_nonneg.mpr h1θ.le)

/-- Componentwise stage perturbation bound `‖Y_pert i - Y_nom i‖ ≤ (1 - θ)⁻¹ * Δ` under the
hypotheses of `ButcherTableau.norm_stage_sub_of_perturbed_le`. -/
theorem norm_stage_apply_sub_of_perturbed_le (T : ButcherTableau s) {f : ℝ → E → E}
    {L θ t₀ h Δ : ℝ} {y₀ : E} {Y_nom Y_pert δ : Fin s → E}
    (hf : ∀ j : Fin s, ∀ u v : E,
      ‖f (t₀ + h * T.nodes j) u - f (t₀ + h * T.nodes j) v‖ ≤ L * ‖u - v‖)
    (hL : 0 ≤ L) (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) (hh : |h| * T.rowSumNorm * L ≤ θ)
    (hΔ : 0 ≤ Δ) (hnom : T.IsStageSolutionNonauto f t₀ h y₀ Y_nom)
    (hpert : ∀ i : Fin s,
      Y_pert i = y₀ + h • ∑ j : Fin s, T.matrix i j • f (t₀ + h * T.nodes j) (Y_pert j) + δ i)
    (hδ : ∀ i : Fin s, ‖δ i‖ ≤ Δ) (i : Fin s) :
    ‖Y_pert i - Y_nom i‖ ≤ (1 - θ)⁻¹ * Δ :=
  (norm_le_pi_norm (Y_pert - Y_nom) i).trans
    (T.norm_stage_sub_of_perturbed_le hf hL hθ0 hθ1 hh hΔ hnom hpert hδ)

/-- Step-readout perturbation bound for an `s`-stage Runge–Kutta method in the Lipschitz
contraction regime: when the stage residual is bounded by `Δ` and the readout perturbation `δ_out`
satisfies `‖δ_out‖ ≤ Δ_out`,
`‖y_pert - y_nom‖ ≤ |h| * T.weightNorm * L * (1 - θ)⁻¹ * Δ + Δ_out`. -/
theorem norm_step_sub_of_perturbed_le (T : ButcherTableau s) {f : ℝ → E → E}
    {L θ t₀ h Δ Δ_out : ℝ} {y₀ y_nom y_pert δ_out : E} {Y_nom Y_pert δ : Fin s → E}
    (hf : ∀ j : Fin s, ∀ u v : E,
      ‖f (t₀ + h * T.nodes j) u - f (t₀ + h * T.nodes j) v‖ ≤ L * ‖u - v‖)
    (hL : 0 ≤ L) (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) (hh : |h| * T.rowSumNorm * L ≤ θ)
    (hΔ : 0 ≤ Δ) (hnom : T.IsStageSolutionNonauto f t₀ h y₀ Y_nom)
    (hpert : ∀ i : Fin s,
      Y_pert i = y₀ + h • ∑ j : Fin s, T.matrix i j • f (t₀ + h * T.nodes j) (Y_pert j) + δ i)
    (hδ : ∀ i : Fin s, ‖δ i‖ ≤ Δ)
    (hy_nom : y_nom = T.stageOutNonauto f t₀ h y₀ Y_nom)
    (hy_pert : y_pert = T.stageOutNonauto f t₀ h y₀ Y_pert + δ_out)
    (hδ_out : ‖δ_out‖ ≤ Δ_out) :
    ‖y_pert - y_nom‖ ≤ |h| * T.weightNorm * L * (1 - θ)⁻¹ * Δ + Δ_out := by
  have hstage := T.norm_stage_sub_of_perturbed_le hf hL hθ0 hθ1 hh hΔ hnom hpert hδ
  have hdiff : y_pert - y_nom =
      h • ∑ i : Fin s, T.weights i •
        (f (t₀ + h * T.nodes i) (Y_pert i) - f (t₀ + h * T.nodes i) (Y_nom i)) + δ_out := by
    rw [hy_pert, hy_nom, stageOutNonauto_apply, stageOutNonauto_apply, add_sub_right_comm,
      add_sub_add_left_eq_sub, ← smul_sub, ← Finset.sum_sub_distrib]
    simp_rw [← smul_sub]
  have hsum_bound :
      ‖h • ∑ i : Fin s, T.weights i •
          (f (t₀ + h * T.nodes i) (Y_pert i) - f (t₀ + h * T.nodes i) (Y_nom i))‖ ≤
        |h| * T.weightNorm * L * (1 - θ)⁻¹ * Δ := by
    rw [norm_smul, Real.norm_eq_abs]
    calc
      |h| * ‖∑ i : Fin s, T.weights i •
          (f (t₀ + h * T.nodes i) (Y_pert i) - f (t₀ + h * T.nodes i) (Y_nom i))‖
          ≤ |h| * ∑ i : Fin s, ‖T.weights i •
              (f (t₀ + h * T.nodes i) (Y_pert i) - f (t₀ + h * T.nodes i) (Y_nom i))‖ :=
            mul_le_mul_of_nonneg_left (norm_sum_le _ _) (abs_nonneg h)
      _ = |h| * ∑ i : Fin s,
            |T.weights i| *
              ‖f (t₀ + h * T.nodes i) (Y_pert i) - f (t₀ + h * T.nodes i) (Y_nom i)‖ := by
          simp [norm_smul]
      _ ≤ |h| * ∑ i : Fin s, |T.weights i| * (L * ‖Y_pert - Y_nom‖) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
              ((hf i (Y_pert i) (Y_nom i)).trans
                (mul_le_mul_of_nonneg_left (norm_le_pi_norm (Y_pert - Y_nom) i) hL))
              (abs_nonneg _)) (abs_nonneg h)
      _ = |h| * T.weightNorm * L * ‖Y_pert - Y_nom‖ := by
            rw [weightNorm_def, ← Finset.sum_mul]; ring
      _ ≤ |h| * T.weightNorm * L * ((1 - θ)⁻¹ * Δ) :=
            mul_le_mul_of_nonneg_left hstage
              (mul_nonneg (mul_nonneg (abs_nonneg h) T.weightNorm_nonneg) hL)
      _ = |h| * T.weightNorm * L * (1 - θ)⁻¹ * Δ := by ring
  calc
    ‖y_pert - y_nom‖
        ≤ ‖h • ∑ i : Fin s, T.weights i •
            (f (t₀ + h * T.nodes i) (Y_pert i) - f (t₀ + h * T.nodes i) (Y_nom i))‖ +
            ‖δ_out‖ := hdiff ▸ norm_add_le _ _
    _ ≤ |h| * T.weightNorm * L * (1 - θ)⁻¹ * Δ + Δ_out := add_le_add hsum_bound hδ_out

/-- Uniform-defect step perturbation bound: when both `Δ ≤ δMax` and `Δ_out ≤ δMax`,
`‖y_pert - y_nom‖ ≤ (1 + |h| * T.weightNorm * L * (1 - θ)⁻¹) * δMax`. -/
theorem norm_step_sub_of_perturbed_uniform_le (T : ButcherTableau s) {f : ℝ → E → E}
    {L θ t₀ h Δ Δ_out δMax : ℝ} {y₀ y_nom y_pert δ_out : E} {Y_nom Y_pert δ : Fin s → E}
    (hf : ∀ j : Fin s, ∀ u v : E,
      ‖f (t₀ + h * T.nodes j) u - f (t₀ + h * T.nodes j) v‖ ≤ L * ‖u - v‖)
    (hL : 0 ≤ L) (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) (hh : |h| * T.rowSumNorm * L ≤ θ)
    (hΔ : 0 ≤ Δ) (hΔ_max : Δ ≤ δMax) (hΔ_out_max : Δ_out ≤ δMax)
    (hnom : T.IsStageSolutionNonauto f t₀ h y₀ Y_nom)
    (hpert : ∀ i : Fin s,
      Y_pert i = y₀ + h • ∑ j : Fin s, T.matrix i j • f (t₀ + h * T.nodes j) (Y_pert j) + δ i)
    (hδ : ∀ i : Fin s, ‖δ i‖ ≤ Δ)
    (hy_nom : y_nom = T.stageOutNonauto f t₀ h y₀ Y_nom)
    (hy_pert : y_pert = T.stageOutNonauto f t₀ h y₀ Y_pert + δ_out)
    (hδ_out : ‖δ_out‖ ≤ Δ_out) :
    ‖y_pert - y_nom‖ ≤ (1 + |h| * T.weightNorm * L * (1 - θ)⁻¹) * δMax := by
  have hstep := T.norm_step_sub_of_perturbed_le hf hL hθ0 hθ1 hh hΔ hnom hpert hδ hy_nom hy_pert
    hδ_out
  have hcoeff : 0 ≤ |h| * T.weightNorm * L * (1 - θ)⁻¹ :=
    mul_nonneg (mul_nonneg (mul_nonneg (abs_nonneg h) T.weightNorm_nonneg) hL)
      (inv_nonneg.mpr (sub_nonneg.mpr hθ1.le))
  calc
    ‖y_pert - y_nom‖
        ≤ |h| * T.weightNorm * L * (1 - θ)⁻¹ * Δ + Δ_out := hstep
    _ ≤ |h| * T.weightNorm * L * (1 - θ)⁻¹ * δMax + δMax :=
          add_le_add (mul_le_mul_of_nonneg_left hΔ_max hcoeff) hΔ_out_max
    _ = (1 + |h| * T.weightNorm * L * (1 - θ)⁻¹) * δMax := by ring

/-- Autonomous specialization of `ButcherTableau.norm_stage_sub_of_perturbed_le` for a
time-independent `L`-Lipschitz vector field `f : E → E`. -/
theorem norm_stage_sub_of_perturbed_const_le (T : ButcherTableau s) {f : E → E}
    {L θ h Δ : ℝ} {y₀ : E} {Y_nom Y_pert δ : Fin s → E}
    (hf : ∀ u v : E, ‖f u - f v‖ ≤ L * ‖u - v‖)
    (hL : 0 ≤ L) (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) (hh : |h| * T.rowSumNorm * L ≤ θ)
    (hΔ : 0 ≤ Δ) (hnom : T.IsStageSolution f h y₀ Y_nom)
    (hpert : ∀ i : Fin s, Y_pert i = y₀ + h • ∑ j : Fin s, T.matrix i j • f (Y_pert j) + δ i)
    (hδ : ∀ i : Fin s, ‖δ i‖ ≤ Δ) :
    ‖Y_pert - Y_nom‖ ≤ (1 - θ)⁻¹ * Δ :=
  T.norm_stage_sub_of_perturbed_le (f := fun _ ↦ f) (t₀ := 0) (fun _ u v ↦ hf u v) hL hθ0 hθ1
    hh hΔ (T.isStageSolutionNonauto_const.mpr hnom) hpert hδ

/-- Autonomous specialization of `ButcherTableau.norm_step_sub_of_perturbed_le` for a
time-independent `L`-Lipschitz vector field `f : E → E`. -/
theorem norm_step_sub_of_perturbed_const_le (T : ButcherTableau s) {f : E → E}
    {L θ h Δ Δ_out : ℝ} {y₀ y_nom y_pert δ_out : E} {Y_nom Y_pert δ : Fin s → E}
    (hf : ∀ u v : E, ‖f u - f v‖ ≤ L * ‖u - v‖)
    (hL : 0 ≤ L) (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) (hh : |h| * T.rowSumNorm * L ≤ θ)
    (hΔ : 0 ≤ Δ) (hnom : T.IsStageSolution f h y₀ Y_nom)
    (hpert : ∀ i : Fin s, Y_pert i = y₀ + h • ∑ j : Fin s, T.matrix i j • f (Y_pert j) + δ i)
    (hδ : ∀ i : Fin s, ‖δ i‖ ≤ Δ)
    (hy_nom : y_nom = T.stageOut f h y₀ Y_nom)
    (hy_pert : y_pert = T.stageOut f h y₀ Y_pert + δ_out)
    (hδ_out : ‖δ_out‖ ≤ Δ_out) :
    ‖y_pert - y_nom‖ ≤ |h| * T.weightNorm * L * (1 - θ)⁻¹ * Δ + Δ_out :=
  T.norm_step_sub_of_perturbed_le (f := fun _ ↦ f) (t₀ := 0) (fun _ u v ↦ hf u v) hL hθ0 hθ1
    hh hΔ (T.isStageSolutionNonauto_const.mpr hnom) hpert hδ
    (hy_nom.trans (T.stageOutNonauto_const f 0 h y₀ Y_nom).symm)
    (by rw [hy_pert, T.stageOutNonauto_const]) hδ_out

/-- Autonomous uniform-defect specialization of
`ButcherTableau.norm_step_sub_of_perturbed_uniform_le` for a time-independent `L`-Lipschitz vector
field `f : E → E`. -/
theorem norm_step_sub_of_perturbed_const_uniform_le (T : ButcherTableau s) {f : E → E}
    {L θ h Δ Δ_out δMax : ℝ} {y₀ y_nom y_pert δ_out : E} {Y_nom Y_pert δ : Fin s → E}
    (hf : ∀ u v : E, ‖f u - f v‖ ≤ L * ‖u - v‖)
    (hL : 0 ≤ L) (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) (hh : |h| * T.rowSumNorm * L ≤ θ)
    (hΔ : 0 ≤ Δ) (hΔ_max : Δ ≤ δMax) (hΔ_out_max : Δ_out ≤ δMax)
    (hnom : T.IsStageSolution f h y₀ Y_nom)
    (hpert : ∀ i : Fin s, Y_pert i = y₀ + h • ∑ j : Fin s, T.matrix i j • f (Y_pert j) + δ i)
    (hδ : ∀ i : Fin s, ‖δ i‖ ≤ Δ)
    (hy_nom : y_nom = T.stageOut f h y₀ Y_nom)
    (hy_pert : y_pert = T.stageOut f h y₀ Y_pert + δ_out)
    (hδ_out : ‖δ_out‖ ≤ Δ_out) :
    ‖y_pert - y_nom‖ ≤ (1 + |h| * T.weightNorm * L * (1 - θ)⁻¹) * δMax :=
  T.norm_step_sub_of_perturbed_uniform_le (f := fun _ ↦ f) (t₀ := 0) (fun _ u v ↦ hf u v) hL hθ0
    hθ1 hh hΔ hΔ_max hΔ_out_max (T.isStageSolutionNonauto_const.mpr hnom) hpert hδ
    (hy_nom.trans (T.stageOutNonauto_const f 0 h y₀ Y_nom).symm)
    (by rw [hy_pert, T.stageOutNonauto_const]) hδ_out

end PerturbedStages

/-! ### Variable-Step Discrete Grönwall Global Error Bounds -/

section VariableStepGronwall

variable {E : Type*} [NormedAddCommGroup E]

/-- Variable-step discrete Grönwall lemma in exponential defect-sum form: if
`‖y (k + 1) - x (k + 1)‖ ≤ (1 + h k * Λ) * ‖y k - x k‖ + d k` with `0 ≤ Λ`, `0 ≤ h k`, `0 ≤ d k`,
and `t (k + 1) = t k + h k` for all `k < K`, then
`‖y K - x K‖ ≤ exp (Λ * (t K - t 0)) * ‖y 0 - x 0‖ + exp (Λ * (t K - t 0)) * ∑ k < K, d k`. -/
theorem norm_grid_sub_le_exp_sum {t h d : ℕ → ℝ} {y x : ℕ → E} {Λ : ℝ} {K : ℕ}
    (hΛ : 0 ≤ Λ) (hh : ∀ k < K, 0 ≤ h k) (ht : ∀ k < K, t (k + 1) = t k + h k)
    (hd : ∀ k < K, 0 ≤ d k)
    (hstep : ∀ k < K, ‖y (k + 1) - x (k + 1)‖ ≤ (1 + h k * Λ) * ‖y k - x k‖ + d k) :
    ‖y K - x K‖ ≤ Real.exp (Λ * (t K - t 0)) * ‖y 0 - x 0‖ +
      Real.exp (Λ * (t K - t 0)) * ∑ k ∈ Finset.range K, d k := by
  induction K with
  | zero => simp
  | succ m ih =>
    have ht_mono : ∀ j ≤ m + 1, t 0 ≤ t j := by
      intro j
      induction j with
      | zero => intro _; exact le_rfl
      | succ r ihr =>
        intro hr
        rw [ht r (by omega)]
        linarith [ihr (by omega), hh r (by omega)]
    have hm_ih := ih (fun k hk ↦ hh k (Nat.lt_succ_of_lt hk))
      (fun k hk ↦ ht k (Nat.lt_succ_of_lt hk))
      (fun k hk ↦ hd k (Nat.lt_succ_of_lt hk))
      (fun k hk ↦ hstep k (Nat.lt_succ_of_lt hk))
    have hexp_mul : Real.exp (h m * Λ) * Real.exp (Λ * (t m - t 0)) =
        Real.exp (Λ * (t (m + 1) - t 0)) := by
      rw [← Real.exp_add, ht m (Nat.lt_succ_self m)]
      ring_nf
    have h1_le : 1 ≤ Real.exp (Λ * (t (m + 1) - t 0)) :=
      Real.one_le_exp (mul_nonneg hΛ (sub_nonneg.mpr (ht_mono (m + 1) le_rfl)))
    calc
      ‖y (m + 1) - x (m + 1)‖
          ≤ (1 + h m * Λ) * ‖y m - x m‖ + d m := hstep m (Nat.lt_succ_self m)
      _ ≤ Real.exp (h m * Λ) * ‖y m - x m‖ + d m :=
            add_le_add (mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (h m * Λ)])
              (norm_nonneg _)) le_rfl
      _ ≤ Real.exp (h m * Λ) * (Real.exp (Λ * (t m - t 0)) * ‖y 0 - x 0‖ +
            Real.exp (Λ * (t m - t 0)) * ∑ k ∈ Finset.range m, d k) + d m :=
            add_le_add (mul_le_mul_of_nonneg_left hm_ih (Real.exp_pos _).le) le_rfl
      _ = (Real.exp (h m * Λ) * Real.exp (Λ * (t m - t 0))) * ‖y 0 - x 0‖ +
            (Real.exp (h m * Λ) * Real.exp (Λ * (t m - t 0))) *
              ∑ k ∈ Finset.range m, d k + d m := by ring
      _ = Real.exp (Λ * (t (m + 1) - t 0)) * ‖y 0 - x 0‖ +
            Real.exp (Λ * (t (m + 1) - t 0)) * ∑ k ∈ Finset.range m, d k + d m := by
            rw [hexp_mul]
      _ ≤ Real.exp (Λ * (t (m + 1) - t 0)) * ‖y 0 - x 0‖ +
            Real.exp (Λ * (t (m + 1) - t 0)) * ∑ k ∈ Finset.range (m + 1), d k := by
            rw [Finset.sum_range_succ, mul_add, ← add_assoc]
            refine add_le_add le_rfl ?_
            nlinarith [hd m (Nat.lt_succ_self m)]

/-- Variable-step discrete Grönwall global error bound (Hairer–Nørsett–Wanner I, Theorem 3.6):
for a non-uniform grid `t (k + 1) = t k + h k` with `0 ≤ h k ≤ hm` (`0 ≤ hm`), one-step stability
`‖y (k + 1) - x (k + 1)‖ ≤ (1 + h k * Λ) * ‖y k - x k‖ + d k` (`0 ≤ Λ`, `0 ≤ d k`), and local
truncation error `d k ≤ C_loc * h k * hm ^ p` (`0 ≤ C_loc`),
`‖y K - x K‖ ≤ exp (Λ * (t K - t 0)) * ‖y 0 - x 0‖ + C_loc * exp (Λ * (t K - t 0)) * (t K - t 0) *
hm ^ p`. -/
theorem norm_grid_sub_le_of_local_error {t h d : ℕ → ℝ} {y x : ℕ → E}
    {Λ C_loc hm : ℝ} {p K : ℕ}
    (hΛ : 0 ≤ Λ) (hC : 0 ≤ C_loc) (hhm : 0 ≤ hm)
    (hh : ∀ k < K, 0 ≤ h k) (hh_le : ∀ k < K, h k ≤ hm)
    (ht : ∀ k < K, t (k + 1) = t k + h k) (hd : ∀ k < K, 0 ≤ d k)
    (hstep : ∀ k < K, ‖y (k + 1) - x (k + 1)‖ ≤ (1 + h k * Λ) * ‖y k - x k‖ + d k)
    (hloc : ∀ k < K, d k ≤ C_loc * h k * hm ^ p) :
    ‖y K - x K‖ ≤ Real.exp (Λ * (t K - t 0)) * ‖y 0 - x 0‖ +
      C_loc * Real.exp (Λ * (t K - t 0)) * (t K - t 0) * hm ^ p := by
  have _ := hh_le
  have hsum_h : ∑ k ∈ Finset.range K, h k = t K - t 0 := by
    have h1 : ∑ k ∈ Finset.range K, h k = ∑ k ∈ Finset.range K, (t (k + 1) - t k) :=
      Finset.sum_congr rfl fun k hk ↦ by rw [ht k (Finset.mem_range.mp hk)]; ring
    rw [h1, Finset.sum_range_sub]
  have hsum_d : ∑ k ∈ Finset.range K, d k ≤ C_loc * (t K - t 0) * hm ^ p := calc
    ∑ k ∈ Finset.range K, d k
        ≤ ∑ k ∈ Finset.range K, C_loc * h k * hm ^ p :=
          Finset.sum_le_sum fun k hk ↦ hloc k (Finset.mem_range.mp hk)
    _ = C_loc * (∑ k ∈ Finset.range K, h k) * hm ^ p := by rw [Finset.mul_sum, Finset.sum_mul]
    _ = C_loc * (t K - t 0) * hm ^ p := by rw [hsum_h]
  have _ := hC
  have _ := hhm
  calc
    ‖y K - x K‖
        ≤ Real.exp (Λ * (t K - t 0)) * ‖y 0 - x 0‖ +
            Real.exp (Λ * (t K - t 0)) * ∑ k ∈ Finset.range K, d k :=
          norm_grid_sub_le_exp_sum hΛ hh ht hd hstep
    _ ≤ Real.exp (Λ * (t K - t 0)) * ‖y 0 - x 0‖ +
          Real.exp (Λ * (t K - t 0)) * (C_loc * (t K - t 0) * hm ^ p) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left hsum_d (Real.exp_pos _).le)
    _ = Real.exp (Λ * (t K - t 0)) * ‖y 0 - x 0‖ +
          C_loc * Real.exp (Λ * (t K - t 0)) * (t K - t 0) * hm ^ p := by ring

/-- Exact initial-value specialization (`y 0 = x 0`) of
`ButcherTableau.norm_grid_sub_le_of_local_error`. -/
theorem norm_grid_sub_le_of_local_error_zero_init {t h d : ℕ → ℝ} {y x : ℕ → E}
    {Λ C_loc hm : ℝ} {p K : ℕ}
    (hΛ : 0 ≤ Λ) (hC : 0 ≤ C_loc) (hhm : 0 ≤ hm)
    (hh : ∀ k < K, 0 ≤ h k) (hh_le : ∀ k < K, h k ≤ hm)
    (ht : ∀ k < K, t (k + 1) = t k + h k) (hd : ∀ k < K, 0 ≤ d k)
    (hy0 : y 0 = x 0)
    (hstep : ∀ k < K, ‖y (k + 1) - x (k + 1)‖ ≤ (1 + h k * Λ) * ‖y k - x k‖ + d k)
    (hloc : ∀ k < K, d k ≤ C_loc * h k * hm ^ p) :
    ‖y K - x K‖ ≤ C_loc * Real.exp (Λ * (t K - t 0)) * (t K - t 0) * hm ^ p := by
  have hmain := norm_grid_sub_le_of_local_error hΛ hC hhm hh hh_le ht hd hstep hloc
  rw [hy0, sub_self, norm_zero, mul_zero, zero_add] at hmain
  exact hmain

/-- Zero-local-error specialization (`d k = 0`) of the variable-step discrete Grönwall bound:
`‖y K - x K‖ ≤ exp (Λ * (t K - t 0)) * ‖y 0 - x 0‖`. -/
theorem norm_grid_sub_le_of_zero_local_error {t h : ℕ → ℝ} {y x : ℕ → E} {Λ : ℝ} {K : ℕ}
    (hΛ : 0 ≤ Λ) (hh : ∀ k < K, 0 ≤ h k) (ht : ∀ k < K, t (k + 1) = t k + h k)
    (hstep : ∀ k < K, ‖y (k + 1) - x (k + 1)‖ ≤ (1 + h k * Λ) * ‖y k - x k‖) :
    ‖y K - x K‖ ≤ Real.exp (Λ * (t K - t 0)) * ‖y 0 - x 0‖ := by
  have hmain := norm_grid_sub_le_exp_sum (d := fun _ ↦ 0) hΛ hh ht (fun _ _ ↦ le_rfl)
    (fun k hk ↦ by simpa using hstep k hk)
  simpa using hmain

section NormedSpace

variable [NormedSpace ℝ E]

/-- Variable-step forward Euler global error bound for an `L`-Lipschitz vector field `f : E → E`
(`0 ≤ L`) over a non-uniform grid `t (k + 1) = t k + h k` with `0 ≤ h k ≤ hm`. -/
theorem norm_euler_grid_sub_le_of_local_error {f : E → E} {t h : ℕ → ℝ} {y x : ℕ → E}
    {L C_loc hm : ℝ} {p K : ℕ}
    (hf : ∀ u v : E, ‖f u - f v‖ ≤ L * ‖u - v‖)
    (hL : 0 ≤ L) (hC : 0 ≤ C_loc) (hhm : 0 ≤ hm)
    (hh : ∀ k < K, 0 ≤ h k) (hh_le : ∀ k < K, h k ≤ hm)
    (ht : ∀ k < K, t (k + 1) = t k + h k)
    (hy : ∀ k < K, y (k + 1) = forwardEulerStep f (h k) (y k))
    (hloc : ∀ k < K, ‖forwardEulerStep f (h k) (x k) - x (k + 1)‖ ≤ C_loc * h k * hm ^ p) :
    ‖y K - x K‖ ≤ Real.exp (L * (t K - t 0)) * ‖y 0 - x 0‖ +
      C_loc * Real.exp (L * (t K - t 0)) * (t K - t 0) * hm ^ p := by
  refine norm_grid_sub_le_of_local_error (d := fun k ↦ ‖forwardEulerStep f (h k) (x k) - x (k + 1)‖)
    hL hC hhm hh hh_le ht (fun _ _ ↦ norm_nonneg _) (fun k hk ↦ ?_) hloc
  rw [hy k hk]
  have hsplit : forwardEulerStep f (h k) (y k) - x (k + 1) =
      ((y k - x k) + h k • (f (y k) - f (x k))) +
        (forwardEulerStep f (h k) (x k) - x (k + 1)) := by
    simp only [forwardEulerStep_apply, smul_sub]
    abel
  have hfe : ‖(y k - x k) + h k • (f (y k) - f (x k))‖ ≤ (1 + h k * L) * ‖y k - x k‖ := by
    calc
      ‖(y k - x k) + h k • (f (y k) - f (x k))‖
          ≤ ‖y k - x k‖ + ‖h k • (f (y k) - f (x k))‖ := norm_add_le _ _
      _ = ‖y k - x k‖ + |h k| * ‖f (y k) - f (x k)‖ := by rw [norm_smul, Real.norm_eq_abs]
      _ = ‖y k - x k‖ + h k * ‖f (y k) - f (x k)‖ := by rw [abs_of_nonneg (hh k hk)]
      _ ≤ ‖y k - x k‖ + h k * (L * ‖y k - x k‖) :=
            add_le_add le_rfl (mul_le_mul_of_nonneg_left (hf (y k) (x k)) (hh k hk))
      _ = (1 + h k * L) * ‖y k - x k‖ := by ring
  calc
    ‖forwardEulerStep f (h k) (y k) - x (k + 1)‖
        ≤ ‖(y k - x k) + h k • (f (y k) - f (x k))‖ +
            ‖forwardEulerStep f (h k) (x k) - x (k + 1)‖ := hsplit ▸ norm_add_le _ _
    _ ≤ (1 + h k * L) * ‖y k - x k‖ + ‖forwardEulerStep f (h k) (x k) - x (k + 1)‖ :=
          add_le_add hfe le_rfl

end NormedSpace

end VariableStepGronwall

/-! ### Base-Case Specializations and Sharpness Witnesses -/

section Sharpness

/-- Base case `f = 0` (`L = 0`, `θ = 0`) of `ButcherTableau.norm_stage_sub_of_perturbed_le`:
any perturbed stage vector with residual bound `Δ ≥ 0` satisfies `‖Y_pert - Y_nom‖ ≤ Δ`. -/
theorem norm_stage_sub_of_perturbed_zero_rhs_le {s : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : ButcherTableau s) {t₀ h Δ : ℝ} {y₀ : E} {Y_nom Y_pert δ : Fin s → E}
    (hΔ : 0 ≤ Δ) (hnom : T.IsStageSolutionNonauto (fun _ _ ↦ (0 : E)) t₀ h y₀ Y_nom)
    (hpert : ∀ i : Fin s,
      Y_pert i = y₀ + h • ∑ j : Fin s, T.matrix i j • (0 : E) + δ i)
    (hδ : ∀ i : Fin s, ‖δ i‖ ≤ Δ) :
    ‖Y_pert - Y_nom‖ ≤ Δ := by
  have hmain := T.norm_stage_sub_of_perturbed_le (f := fun _ _ ↦ (0 : E)) (L := 0) (θ := 0)
    (fun _ _ _ ↦ by simp) le_rfl le_rfl zero_lt_one (by simp) hΔ hnom hpert hδ
  simpa using hmain

/-- Sharpness of the `θ = 0` stage perturbation bound on any nontrivial normed real space `E` and
nonempty-stage tableau (`NeZero s`): for every `Δ ≥ 0`, there exist nominal and perturbed stage
vectors with `‖δ i‖ ≤ Δ` achieving exact equality `‖Y_pert - Y_nom‖ = Δ`. -/
theorem exists_perturbed_stage_zero_rhs_eq {s : ℕ} [NeZero s] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Nontrivial E]
    (T : ButcherTableau s) (t₀ h : ℝ) (y₀ : E) {Δ : ℝ} (hΔ : 0 ≤ Δ) :
    ∃ (Y_nom Y_pert δ : Fin s → E),
      T.IsStageSolutionNonauto (fun _ _ ↦ (0 : E)) t₀ h y₀ Y_nom ∧
      (∀ i : Fin s, Y_pert i = y₀ + h • ∑ j : Fin s, T.matrix i j • (0 : E) + δ i) ∧
      (∀ i : Fin s, ‖δ i‖ ≤ Δ) ∧
      ‖Y_pert - Y_nom‖ = Δ := by
  obtain ⟨u, hu⟩ := exists_ne (0 : E)
  have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
  let v : E := (Δ / ‖u‖) • u
  have hv_norm : ‖v‖ = Δ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg hΔ hu_pos.le),
      div_mul_cancel₀ _ hu_pos.ne']
  refine ⟨fun _ ↦ y₀, fun _ ↦ y₀ + v, fun _ ↦ v, ?_, ?_, fun _ ↦ hv_norm.le, ?_⟩
  · rw [isStageSolutionNonauto_iff_forall]
    intro i
    simp
  · intro i
    simp
  · have hdiff : (fun _ : Fin s ↦ y₀ + v) - (fun _ : Fin s ↦ y₀) = fun _ : Fin s ↦ v := by
      ext i
      simp
    rw [hdiff, pi_norm_const, hv_norm]

/-- Sharpness of the `(1 - θ)⁻¹ * Δ` stage perturbation amplification factor in
`ButcherTableau.norm_stage_sub_of_perturbed_le`: for `backwardEulerTableau` on `ℝ` with
`f(t, y) = θ * y` (`0 ≤ θ < 1`), `h = 1`, and `Δ ≥ 0`, exact equality
`‖Y_pert - Y_nom‖ = (1 - θ)⁻¹ * Δ` is attained. -/
theorem exists_perturbed_stage_sharp (t₀ : ℝ) {θ Δ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) (hΔ : 0 ≤ Δ) :
    ∃ (Y_nom Y_pert δ : Fin 1 → ℝ),
      (∀ u v : ℝ, ‖θ * u - θ * v‖ ≤ θ * ‖u - v‖) ∧
      |(1 : ℝ)| * backwardEulerTableau.rowSumNorm * θ ≤ θ ∧
      backwardEulerTableau.IsStageSolutionNonauto (fun _ y ↦ θ * y) t₀ 1 0 Y_nom ∧
      (∀ i : Fin 1, Y_pert i =
        0 + (1 : ℝ) • ∑ j : Fin 1,
          backwardEulerTableau.matrix i j • (θ * Y_pert j) + δ i) ∧
      (∀ i : Fin 1, ‖δ i‖ ≤ Δ) ∧
      ‖Y_pert - Y_nom‖ = (1 - θ)⁻¹ * Δ := by
  let c : ℝ := (1 - θ)⁻¹ * Δ
  have hc_nonneg : 0 ≤ c := mul_nonneg (inv_nonneg.mpr (sub_nonneg.mpr hθ1.le)) hΔ
  have h1θ : 1 - θ ≠ 0 := (sub_pos.mpr hθ1).ne'
  refine ⟨fun _ ↦ 0, fun _ ↦ c, fun _ ↦ Δ, ?_, ?_, ?_, ?_,
    fun _ ↦ by rw [Real.norm_eq_abs, abs_of_nonneg hΔ], ?_⟩
  · intro u v
    rw [← mul_sub, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_nonneg hθ0]
  · simp
  · rw [isStageSolutionNonauto_iff_forall]
    intro i
    simp
  · intro i
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      backwardEulerTableau_matrix_apply, smul_eq_mul, one_mul, zero_add]
    dsimp only [c]
    calc
      (1 - θ)⁻¹ * Δ = (1 - θ)⁻¹ * ((1 - θ) * Δ + θ * Δ) := by ring
      _ = (1 - θ)⁻¹ * (1 - θ) * Δ + θ * ((1 - θ)⁻¹ * Δ) := by ring
      _ = Δ + θ * ((1 - θ)⁻¹ * Δ) := by rw [inv_mul_cancel₀ h1θ, one_mul]
      _ = θ * ((1 - θ)⁻¹ * Δ) + Δ := add_comm _ _
  · have hdiff : (fun _ : Fin 1 ↦ c) - (fun _ : Fin 1 ↦ (0 : ℝ)) = fun _ : Fin 1 ↦ c := by
      ext i
      simp
    rw [hdiff, pi_norm_const, Real.norm_eq_abs, abs_of_nonneg hc_nonneg]

/-- Sharpness of `ButcherTableau.norm_grid_sub_le_of_local_error_zero_init` at `Λ = 0` on any
nontrivial normed real space `E`: for any step schedule `0 ≤ h k ≤ hm` with `t (k + 1) = t k + h k`
and `0 ≤ C_loc`, `0 ≤ hm`, there exist sequences `y, x : ℕ → E` with `y 0 = x 0` achieving exact
equality `‖y K - x K‖ = C_loc * Real.exp (0 * (t K - t 0)) * (t K - t 0) * hm ^ p`. -/
theorem exists_grid_zero_init_sharp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Nontrivial E] {t h : ℕ → ℝ} {C_loc hm : ℝ} {p K : ℕ}
    (hC : 0 ≤ C_loc) (hhm : 0 ≤ hm) (hh : ∀ k < K, 0 ≤ h k)
    (ht : ∀ k < K, t (k + 1) = t k + h k) :
    ∃ (y x : ℕ → E) (d : ℕ → ℝ),
      y 0 = x 0 ∧
      (∀ k < K, 0 ≤ d k) ∧
      (∀ k < K, ‖y (k + 1) - x (k + 1)‖ ≤ (1 + h k * 0) * ‖y k - x k‖ + d k) ∧
      (∀ k < K, d k ≤ C_loc * h k * hm ^ p) ∧
      ‖y K - x K‖ = C_loc * Real.exp (0 * (t K - t 0)) * (t K - t 0) * hm ^ p := by
  obtain ⟨u, hu⟩ := exists_ne (0 : E)
  have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
  let e : E := (‖u‖)⁻¹ • u
  have he_norm : ‖e‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hu_pos.le),
      inv_mul_cancel₀ hu_pos.ne']
  let y : ℕ → E := fun k ↦ (C_loc * (t k - t 0) * hm ^ p) • e
  let x : ℕ → E := fun _ ↦ 0
  let d : ℕ → ℝ := fun k ↦ C_loc * h k * hm ^ p
  have ht_nonneg : 0 ≤ t K - t 0 := by
    have hmono : ∀ j ≤ K, t 0 ≤ t j := by
      intro j
      induction j with
      | zero => intro _; exact le_rfl
      | succ r ihr =>
        intro hr
        rw [ht r (by omega)]
        linarith [ihr (by omega), hh r (by omega)]
    exact sub_nonneg.mpr (hmono K le_rfl)
  refine ⟨y, x, d, by simp [y, x], fun k hk ↦ mul_nonneg (mul_nonneg hC (hh k hk))
    (pow_nonneg hhm p), fun k hk ↦ ?_, fun _ _ ↦ le_rfl, ?_⟩
  · simp only [x, sub_zero, mul_zero, add_zero, one_mul, y, d]
    have hstep_vec : (C_loc * (t (k + 1) - t 0) * hm ^ p) • e =
        (C_loc * (t k - t 0) * hm ^ p) • e + (C_loc * h k * hm ^ p) • e := by
      rw [← add_smul, ht k hk]
      congr 1
      ring
    rw [hstep_vec]
    calc
      ‖(C_loc * (t k - t 0) * hm ^ p) • e + (C_loc * h k * hm ^ p) • e‖
          ≤ ‖(C_loc * (t k - t 0) * hm ^ p) • e‖ + ‖(C_loc * h k * hm ^ p) • e‖ := norm_add_le _ _
      _ = ‖(C_loc * (t k - t 0) * hm ^ p) • e‖ + C_loc * h k * hm ^ p := by
            congr 1
            rw [norm_smul, he_norm, mul_one, Real.norm_eq_abs,
              abs_of_nonneg (mul_nonneg (mul_nonneg hC (hh k hk)) (pow_nonneg hhm p))]
  · simp only [x, sub_zero, zero_mul, Real.exp_zero, mul_one, y]
    rw [norm_smul, he_norm, mul_one, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (mul_nonneg hC ht_nonneg) (pow_nonneg hhm p))]

end Sharpness

end ButcherTableau

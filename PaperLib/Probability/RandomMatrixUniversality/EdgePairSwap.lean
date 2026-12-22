module

public import PaperLib.Probability.RandomMatrixUniversality.EdgeSwapStep

/-!
# Off-Diagonal Pair Swap Bounds for Edge Green-Function Comparison

This module proves the three off-diagonal coordinate-pair Lindeberg swap bounds (`a < b`) used
in the edge Green-function comparison:
1. Order-2 swap (`abs_integral_singleOffDiagSwap_order2_le`) for block-coordinate reinsertion
   (no variance matching required).
2. Order-3 Case-3 swap (`abs_integral_singleOffDiagSwap_case3_le`) for non-block pairs with
   `a, b ∈ blockVerts E.T` (using approximate 2nd-moment matching and the unconditional off-diagonal
   bound `β₀ + 32 * √2 * r₀ + (4 / 3) * ‖E.B‖ ≤ β`).
3. Order-4 decoupled swap (`abs_integral_singleOffDiagSwap_decoupled_le`) for non-block pairs
   satisfying `¬ twoStepAdj E.T a b` (Cases 1 and 2), canceling the leading 3rd-order terms via
   `abs_integral_swapLead_le`.
-/

open scoped Matrix BigOperators NNReal ENNReal Matrix.Norms.L2Operator
open MeasureTheory ProbabilityTheory Filter Complex
open PaperLib.Probability.RandomMatrix

namespace ProbabilityTheory

public section

/-! ### Section 1: Bivariate Moment Integrals and Shared Pair-Swap Skeleton -/

private lemma integrable_pow_of_ae_abs_le {ρ : Measure ℝ} [IsProbabilityMeasure ρ]
    {τ : ℝ} (_hτ : 0 ≤ τ) (hbdd : ∀ᵐ x ∂ρ, |x| ≤ τ) (k : ℕ) :
    Integrable (fun x : ℝ ↦ x ^ k) ρ :=
  Integrable.of_bound (continuous_pow k).aestronglyMeasurable (τ ^ k)
    (by filter_upwards [hbdd] with x hx
        rw [Real.norm_eq_abs, abs_pow]
        exact pow_le_pow_left₀ (abs_nonneg x) hx k)

private lemma ae_sqrt_sq_add_sq_le {ρ₁ ρ₂ : Measure ℝ}
    [IsProbabilityMeasure ρ₁] [IsProbabilityMeasure ρ₂] {τ : ℝ} (hτ : 0 ≤ τ)
    (h1 : ∀ᵐ s ∂ρ₁, |s| ≤ τ) (h2 : ∀ᵐ t ∂ρ₂, |t| ≤ τ) :
    ∀ᵐ w : ℝ × ℝ ∂(ρ₁.prod ρ₂), Real.sqrt (w.1 ^ 2 + w.2 ^ 2) ≤ Real.sqrt 2 * τ := by
  have hf := (MeasureTheory.measurePreserving_fst (μ := ρ₁) (ν := ρ₂)).quasiMeasurePreserving.ae h1
  have hs := (MeasureTheory.measurePreserving_snd (μ := ρ₁) (ν := ρ₂)).quasiMeasurePreserving.ae h2
  filter_upwards [hf, hs] with w hw1 hw2
  have h1sq : w.1 ^ 2 ≤ τ ^ 2 := by
    rw [← sq_abs w.1]; exact pow_le_pow_left₀ (abs_nonneg _) hw1 2
  have h2sq : w.2 ^ 2 ≤ τ ^ 2 := by
    rw [← sq_abs w.2]; exact pow_le_pow_left₀ (abs_nonneg _) hw2 2
  calc Real.sqrt (w.1 ^ 2 + w.2 ^ 2) ≤ Real.sqrt (2 * τ ^ 2) := Real.sqrt_le_sqrt (by linarith)
    _ = Real.sqrt 2 * τ := by rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq hτ]

private lemma integrable_and_integral_bivariate_cubic {ρ₁ ρ₂ : Measure ℝ}
    [IsProbabilityMeasure ρ₁] [IsProbabilityMeasure ρ₂] {τ : ℝ} (hτ : 0 ≤ τ)
    (h1 : ∀ᵐ s ∂ρ₁, |s| ≤ τ) (h2 : ∀ᵐ t ∂ρ₂, |t| ≤ τ)
    (hz1 : ∫ s, s ∂ρ₁ = 0) (hz2 : ∫ t, t ∂ρ₂ = 0)
    (c₀ c₁₀ c₀₁ c₂₀ c₀₂ c₁₁ c_re c_im : ℝ) :
    let P : ℝ × ℝ → ℝ := fun w ↦
      c₀ + c₁₀ * w.1 + c₀₁ * w.2 +
        c₂₀ * w.1 ^ 2 / 2 + c₀₂ * w.2 ^ 2 / 2 + c₁₁ * (w.1 * w.2) / 2 +
        (w.1 ^ 2 + w.2 ^ 2) * w.1 * c_re + (w.1 ^ 2 + w.2 ^ 2) * w.2 * c_im
    Integrable P (ρ₁.prod ρ₂) ∧
    ∫ w, P w ∂(ρ₁.prod ρ₂) =
      c₀ + c₂₀ * (∫ s, s ^ 2 ∂ρ₁) / 2 + c₀₂ * (∫ t, t ^ 2 ∂ρ₂) / 2 +
        (∫ s, s ^ 3 ∂ρ₁) * c_re + (∫ t, t ^ 3 ∂ρ₂) * c_im := by
  intro P
  have hi1 (k : ℕ) : Integrable (fun s : ℝ ↦ s ^ k) ρ₁ := integrable_pow_of_ae_abs_le hτ h1 k
  have hi2 (k : ℕ) : Integrable (fun t : ℝ ↦ t ^ k) ρ₂ := integrable_pow_of_ae_abs_le hτ h2 k
  have h1_1 : Integrable (fun s : ℝ ↦ s) ρ₁ := by simpa using hi1 1
  have h2_1 : Integrable (fun t : ℝ ↦ t) ρ₂ := by simpa using hi2 1
  have hf1 : Integrable (fun w : ℝ × ℝ ↦ w.1) (ρ₁.prod ρ₂) := h1_1.comp_fst ρ₂
  have hs1 : Integrable (fun w : ℝ × ℝ ↦ w.2) (ρ₁.prod ρ₂) := h2_1.comp_snd ρ₁
  have hf2 : Integrable (fun w : ℝ × ℝ ↦ w.1 ^ 2) (ρ₁.prod ρ₂) := (hi1 2).comp_fst ρ₂
  have hs2 : Integrable (fun w : ℝ × ℝ ↦ w.2 ^ 2) (ρ₁.prod ρ₂) := (hi2 2).comp_snd ρ₁
  have hf3 : Integrable (fun w : ℝ × ℝ ↦ w.1 ^ 3) (ρ₁.prod ρ₂) := (hi1 3).comp_fst ρ₂
  have hs3 : Integrable (fun w : ℝ × ℝ ↦ w.2 ^ 3) (ρ₁.prod ρ₂) := (hi2 3).comp_snd ρ₁
  have h11 : Integrable (fun w : ℝ × ℝ ↦ w.1 * w.2) (ρ₁.prod ρ₂) := h1_1.mul_prod h2_1
  have h12 : Integrable (fun w : ℝ × ℝ ↦ w.1 * w.2 ^ 2) (ρ₁.prod ρ₂) := h1_1.mul_prod (hi2 2)
  have h21 : Integrable (fun w : ℝ × ℝ ↦ w.1 ^ 2 * w.2) (ρ₁.prod ρ₂) := (hi1 2).mul_prod h2_1
  have hP_eq : P = fun w : ℝ × ℝ ↦
      (((((((c₀ + c₁₀ * w.1) + c₀₁ * w.2) + (c₂₀ / 2) * w.1 ^ 2) + (c₀₂ / 2) * w.2 ^ 2) +
        (c₁₁ / 2) * (w.1 * w.2)) + (c_re * w.1 ^ 3 + c_re * (w.1 * w.2 ^ 2))) +
        (c_im * (w.1 ^ 2 * w.2) + c_im * w.2 ^ 3)) := by
    funext w; dsimp only [P]; ring
  have ht1 : Integrable (fun w : ℝ × ℝ ↦ c₀ + c₁₀ * w.1) (ρ₁.prod ρ₂) :=
    (integrable_const c₀).add (hf1.const_mul c₁₀)
  have ht2 : Integrable (fun w : ℝ × ℝ ↦ (c₀ + c₁₀ * w.1) + c₀₁ * w.2) (ρ₁.prod ρ₂) :=
    ht1.add (hs1.const_mul c₀₁)
  have ht3 : Integrable (fun w : ℝ × ℝ ↦ ((c₀ + c₁₀ * w.1) + c₀₁ * w.2) +
      (c₂₀ / 2) * w.1 ^ 2) (ρ₁.prod ρ₂) := ht2.add (hf2.const_mul (c₂₀ / 2))
  have ht4 : Integrable (fun w : ℝ × ℝ ↦ (((c₀ + c₁₀ * w.1) + c₀₁ * w.2) +
      (c₂₀ / 2) * w.1 ^ 2) + (c₀₂ / 2) * w.2 ^ 2) (ρ₁.prod ρ₂) :=
    ht3.add (hs2.const_mul (c₀₂ / 2))
  have ht5 : Integrable (fun w : ℝ × ℝ ↦ ((((c₀ + c₁₀ * w.1) + c₀₁ * w.2) +
      (c₂₀ / 2) * w.1 ^ 2) + (c₀₂ / 2) * w.2 ^ 2) + (c₁₁ / 2) * (w.1 * w.2)) (ρ₁.prod ρ₂) :=
    ht4.add (h11.const_mul (c₁₁ / 2))
  have hr_int : Integrable (fun w : ℝ × ℝ ↦ c_re * w.1 ^ 3 + c_re * (w.1 * w.2 ^ 2))
      (ρ₁.prod ρ₂) := (hf3.const_mul c_re).add (h12.const_mul c_re)
  have hi_int : Integrable (fun w : ℝ × ℝ ↦ c_im * (w.1 ^ 2 * w.2) + c_im * w.2 ^ 3)
      (ρ₁.prod ρ₂) := (h21.const_mul c_im).add (hs3.const_mul c_im)
  have ht6 : Integrable (fun w : ℝ × ℝ ↦ (((((c₀ + c₁₀ * w.1) + c₀₁ * w.2) +
      (c₂₀ / 2) * w.1 ^ 2) + (c₀₂ / 2) * w.2 ^ 2) + (c₁₁ / 2) * (w.1 * w.2)) +
      (c_re * w.1 ^ 3 + c_re * (w.1 * w.2 ^ 2))) (ρ₁.prod ρ₂) := ht5.add hr_int
  have hP_int : Integrable P (ρ₁.prod ρ₂) := by rw [hP_eq]; exact ht6.add hi_int
  refine ⟨hP_int, ?_⟩
  have hif1 : ∫ w : ℝ × ℝ, w.1 ∂(ρ₁.prod ρ₂) = 0 := by
    rw [integral_prod _ hf1]; simp [hz1]
  have his1 : ∫ w : ℝ × ℝ, w.2 ∂(ρ₁.prod ρ₂) = 0 := by
    rw [integral_prod _ hs1]; simp [hz2]
  have hif2 : ∫ w : ℝ × ℝ, w.1 ^ 2 ∂(ρ₁.prod ρ₂) = ∫ s, s ^ 2 ∂ρ₁ := by
    rw [integral_prod _ hf2]; simp
  have his2 : ∫ w : ℝ × ℝ, w.2 ^ 2 ∂(ρ₁.prod ρ₂) = ∫ t, t ^ 2 ∂ρ₂ := by
    rw [integral_prod _ hs2]; simp
  have hif3 : ∫ w : ℝ × ℝ, w.1 ^ 3 ∂(ρ₁.prod ρ₂) = ∫ s, s ^ 3 ∂ρ₁ := by
    rw [integral_prod _ hf3]; simp
  have his3 : ∫ w : ℝ × ℝ, w.2 ^ 3 ∂(ρ₁.prod ρ₂) = ∫ t, t ^ 3 ∂ρ₂ := by
    rw [integral_prod _ hs3]; simp
  have hi11 : ∫ w : ℝ × ℝ, w.1 * w.2 ∂(ρ₁.prod ρ₂) = 0 := by
    rw [integral_prod _ h11]
    have hcon : (fun x : ℝ ↦ ∫ y : ℝ, x * y ∂ρ₂) = fun x ↦ x * ∫ y : ℝ, y ∂ρ₂ :=
      funext fun x ↦ integral_const_mul x (fun y : ℝ ↦ y)
    rw [hcon]; simp [hz2]
  have hi12 : ∫ w : ℝ × ℝ, w.1 * w.2 ^ 2 ∂(ρ₁.prod ρ₂) = 0 := by
    rw [integral_prod _ h12]; simp [integral_const_mul, integral_mul_const, hz1]
  have hi21 : ∫ w : ℝ × ℝ, w.1 ^ 2 * w.2 ∂(ρ₁.prod ρ₂) = 0 := by
    rw [integral_prod _ h21]
    have hcon : (fun x : ℝ ↦ ∫ y : ℝ, x ^ 2 * y ∂ρ₂) = fun x ↦ x ^ 2 * ∫ y : ℝ, y ∂ρ₂ :=
      funext fun x ↦ integral_const_mul (x ^ 2) (fun y : ℝ ↦ y)
    rw [hcon]; simp [hz2]
  rw [hP_eq, integral_add ht6 hi_int, integral_add ht5 hr_int, integral_add ht4 (h11.const_mul _),
    integral_add ht3 (hs2.const_mul _), integral_add ht2 (hf2.const_mul _),
    integral_add ht1 (hs1.const_mul _), integral_add (integrable_const c₀) (hf1.const_mul _),
    integral_add (hf3.const_mul _) (h12.const_mul _),
    integral_add (h21.const_mul _) (hs3.const_mul _)]
  simp only [integral_const, probReal_univ, one_smul, integral_const_mul,
    hif1, his1, hif2, his2, hif3, his3, hi11, hi12, hi21]
  ring

/-- Shared two-coordinate Fubini + `goodRest2` + leading-term cancellation skeleton for off-diagonal
pair swaps (`a < b`). -/
private lemma abs_integral_pairSwap_skeleton {N : ℕ}
    (ν : Fin N × Fin N → Measure ℝ) [∀ p, IsProbabilityMeasure (ν p)]
    (D : Matrix (Fin N) (Fin N) ℂ) (hD : D.IsHermitian)
    (E₁ E₂ : ℝ) {η : ℝ} (hη : η ≠ 0)
    {a b : Fin N} (hab : a < b)
    (μ₁ μ₂ : Measure ℝ) [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    {r₀ : ℝ}
    (hr₀_prob : 1 / 2 ≤ ((ν (a, b)).prod (ν (b, a))).real {w : ℝ × ℝ | |w.1| ≤ r₀ ∧ |w.2| ≤ r₀})
    {Ω : Set (Fin N × Fin N → ℝ)} (hΩ_meas : MeasurableSet Ω)
    (L : (Fin N × Fin N → ℝ) → ℝ) (hL_int : Integrable L (Measure.pi ν))
    {L_max R_good : ℝ} (hL_max_nn : 0 ≤ L_max) (hR_good_nn : 0 ≤ R_good)
    (hL_bd : ∀ᵐ g ∂(Measure.pi ν), |L g| ≤ L_max)
    (hgood : ∀ g ∈ goodRest2 (a, b) (b, a) (ν (a, b)) (ν (b, a)) r₀ Ω,
      |(∫ w : ℝ × ℝ, gueEdgeCut (smoothedCount (hermOfCoord
          (Function.update (Function.update g (a, b) w.1) (b, a) w.2) + D) E₁ E₂ η)
          ∂((ν (a, b)).prod (ν (b, a)))) -
        (∫ w : ℝ × ℝ, gueEdgeCut (smoothedCount (hermOfCoord
          (Function.update (Function.update g (a, b) w.1) (b, a) w.2) + D) E₁ E₂ η)
          ∂(μ₁.prod μ₂)) - L g| ≤ R_good) :
    let F := fun g : Fin N × Fin N → ℝ ↦
      gueEdgeCut (smoothedCount (hermOfCoord g + D) E₁ E₂ η)
    |∫ g, F g ∂(Measure.pi ν) -
        ∫ g, F g ∂(Measure.pi (Function.update (Function.update ν (a, b) μ₁) (b, a) μ₂))| ≤
      |∫ g, L g ∂(Measure.pi ν)| + R_good + 2 * (1 + L_max) * (Measure.pi ν).real Ωᶜ := by
  intro F
  have hpq : ((a, b) : Fin N × Fin N) ≠ (b, a) := fun h ↦ hab.ne (Prod.mk.inj h).1
  have hF_ci := continuous_and_integrable_edgeCutoff_smoothedCount D hD E₁ E₂ hη
  have hF_cont : Continuous F := hF_ci.1
  have hF_int1 : Integrable F (Measure.pi ν) := hF_ci.2 ν inferInstance
  have hF_int2 : Integrable F (Measure.pi (Function.update (Function.update ν (a, b) μ₁) (b, a) μ₂))
      := by
    refine hF_ci.2 _ fun p ↦ ?_
    by_cases hq : p = (b, a)
    · subst hq; rw [Function.update_self]; infer_instance
    · rw [Function.update_of_ne hq]
      by_cases hp : p = (a, b)
      · subst hp; rw [Function.update_self]; infer_instance
      · rw [Function.update_of_ne hp]; infer_instance
  have h1 : ∫ g, F g ∂(Measure.pi ν) =
      ∫ g, (∫ w : ℝ × ℝ, F (Function.update (Function.update g (a, b) w.1) (b, a) w.2)
        ∂((ν (a, b)).prod (ν (b, a)))) ∂(Measure.pi ν) := by
    have hself : Function.update (Function.update ν (a, b) (ν (a, b))) (b, a) (ν (b, a)) = ν := by
      rw [Function.update_eq_self, Function.update_eq_self]
    have hF_int1' : Integrable F
        (Measure.pi (Function.update (Function.update ν (a, b) (ν (a, b))) (b, a) (ν (b, a)))) := by
      rwa [hself]
    conv_lhs => rw [← hself]
    exact integral_pi_update_update_eq ν hpq (ν (a, b)) (ν (b, a)) hF_int1'
  have h2 : ∫ g, F g ∂(Measure.pi (Function.update (Function.update ν (a, b) μ₁) (b, a) μ₂)) =
      ∫ g, (∫ w : ℝ × ℝ, F (Function.update (Function.update g (a, b) w.1) (b, a) w.2)
        ∂(μ₁.prod μ₂)) ∂(Measure.pi ν) :=
    integral_pi_update_update_eq ν hpq μ₁ μ₂ hF_int2
  set I₁ : (Fin N × Fin N → ℝ) → ℝ := fun g ↦
    ∫ w : ℝ × ℝ, F (Function.update (Function.update g (a, b) w.1) (b, a) w.2)
      ∂((ν (a, b)).prod (ν (b, a)))
  set I₂ : (Fin N × Fin N → ℝ) → ℝ := fun g ↦
    ∫ w : ℝ × ℝ, F (Function.update (Function.update g (a, b) w.1) (b, a) w.2)
      ∂(μ₁.prod μ₂)
  have hupd_cont : Continuous (fun u : (Fin N × Fin N → ℝ) × ℝ × ℝ ↦
      F (Function.update (Function.update u.1 (a, b) u.2.1) (b, a) u.2.2)) := by
    refine hF_cont.comp (continuous_pi fun p ↦ ?_)
    by_cases hq : p = (b, a)
    · subst hq; simp only [Function.update_self]; exact continuous_snd.comp continuous_snd
    · simp only [Function.update_of_ne hq]
      by_cases hp : p = (a, b)
      · subst hp; simp only [Function.update_self]; exact continuous_fst.comp continuous_snd
      · simp only [Function.update_of_ne hp]; exact (continuous_apply p).comp continuous_fst
  have hI_int (ρ₁ ρ₂ : Measure ℝ) [IsProbabilityMeasure ρ₁] [IsProbabilityMeasure ρ₂] :
      Integrable (fun g ↦ ∫ w : ℝ × ℝ,
        F (Function.update (Function.update g (a, b) w.1) (b, a) w.2) ∂(ρ₁.prod ρ₂))
        (Measure.pi ν) := by
    have hprod_int : Integrable (fun u : (Fin N × Fin N → ℝ) × ℝ × ℝ ↦
        F (Function.update (Function.update u.1 (a, b) u.2.1) (b, a) u.2.2))
        ((Measure.pi ν).prod (ρ₁.prod ρ₂)) :=
      Integrable.of_bound hupd_cont.aestronglyMeasurable 1 (Eventually.of_forall fun u ↦ by
        have hIcc := edgeCutoff_mem_Icc (smoothedCount (hermOfCoord
          (Function.update (Function.update u.1 (a, b) u.2.1) (b, a) u.2.2) + D) E₁ E₂ η)
        rw [Real.norm_eq_abs, abs_of_nonneg hIcc.1]; exact hIcc.2)
    exact hprod_int.integral_prod_left
  have hI₁_int : Integrable I₁ (Measure.pi ν) := hI_int (ν (a, b)) (ν (b, a))
  have hI₂_int : Integrable I₂ (Measure.pi ν) := hI_int μ₁ μ₂
  set G := goodRest2 (a, b) (b, a) (ν (a, b)) (ν (b, a)) r₀ Ω
  have hG_meas : MeasurableSet G :=
    measurableSet_goodRest2 (a, b) (b, a) (ν (a, b)) (ν (b, a)) r₀ hΩ_meas
  have hGc_le : (Measure.pi ν).real Gᶜ ≤ 2 * (Measure.pi ν).real Ωᶜ :=
    measureReal_goodRest2_compl_le (μ := ν) hpq hr₀_prob hΩ_meas
  have hI_diff_le_one (g : Fin N × Fin N → ℝ) : |I₁ g - I₂ g| ≤ 1 := by
    have hmem (ρ₁ ρ₂ : Measure ℝ) [IsProbabilityMeasure ρ₁] [IsProbabilityMeasure ρ₂] :
        0 ≤ ∫ w : ℝ × ℝ, F (Function.update (Function.update g (a, b) w.1) (b, a) w.2)
              ∂(ρ₁.prod ρ₂) ∧
        ∫ w : ℝ × ℝ, F (Function.update (Function.update g (a, b) w.1) (b, a) w.2)
          ∂(ρ₁.prod ρ₂) ≤ 1 := by
      have hint_w : Integrable (fun w : ℝ × ℝ ↦
          F (Function.update (Function.update g (a, b) w.1) (b, a) w.2)) (ρ₁.prod ρ₂) :=
        Integrable.of_bound (hupd_cont.comp (continuous_const.prodMk continuous_id)
          ).aestronglyMeasurable 1 (Eventually.of_forall fun w ↦ by
            have hIcc := edgeCutoff_mem_Icc (smoothedCount (hermOfCoord
              (Function.update (Function.update g (a, b) w.1) (b, a) w.2) + D) E₁ E₂ η)
            rw [Real.norm_eq_abs, abs_of_nonneg hIcc.1]; exact hIcc.2)
      refine ⟨integral_nonneg fun w ↦ (edgeCutoff_mem_Icc _).1, ?_⟩
      calc ∫ w : ℝ × ℝ, F (Function.update (Function.update g (a, b) w.1) (b, a) w.2)
              ∂(ρ₁.prod ρ₂)
            ≤ ∫ _w : ℝ × ℝ, (1 : ℝ) ∂(ρ₁.prod ρ₂) :=
              integral_mono hint_w (integrable_const 1) fun w ↦ (edgeCutoff_mem_Icc _).2
        _ = 1 := by simp
    have h1m := hmem (ν (a, b)) (ν (b, a))
    have h2m := hmem μ₁ μ₂
    rw [abs_le]; constructor <;> linarith
  have hae_rem : ∀ᵐ g ∂(Measure.pi ν),
      |I₁ g - I₂ g - L g| ≤ Gᶜ.indicator (fun _ ↦ (1 + L_max : ℝ)) g + R_good := by
    filter_upwards [hL_bd] with g hgL
    by_cases hg : g ∈ G
    · rw [Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hg), zero_add]
      exact hgood g hg
    · rw [Set.indicator_of_mem (Set.mem_compl hg)]
      have htri : |I₁ g - I₂ g - L g| ≤ |I₁ g - I₂ g| + |L g| := abs_sub _ _
      linarith [hI_diff_le_one g]
  have hrem_int : Integrable (fun g ↦ I₁ g - I₂ g - L g) (Measure.pi ν) :=
    (hI₁_int.sub hI₂_int).sub hL_int
  have hsplit : ∫ g, (I₁ g - I₂ g) ∂(Measure.pi ν) =
      (∫ g, L g ∂(Measure.pi ν)) + ∫ g, (I₁ g - I₂ g - L g) ∂(Measure.pi ν) := by
    rw [← integral_add hL_int hrem_int]
    congr 1; funext g; ring
  have hrhs_int : Integrable (fun g ↦ Gᶜ.indicator (fun _ ↦ (1 + L_max : ℝ)) g + R_good)
      (Measure.pi ν) :=
    ((integrable_const (1 + L_max)).indicator hG_meas.compl).add (integrable_const R_good)
  have hrem_le : |∫ g, (I₁ g - I₂ g - L g) ∂(Measure.pi ν)| ≤
      R_good + 2 * (1 + L_max) * (Measure.pi ν).real Ωᶜ := by
    calc |∫ g, (I₁ g - I₂ g - L g) ∂(Measure.pi ν)|
        ≤ ∫ g, |I₁ g - I₂ g - L g| ∂(Measure.pi ν) := abs_integral_le_integral_abs
      _ ≤ ∫ g, (Gᶜ.indicator (fun _ ↦ (1 + L_max : ℝ)) g + R_good) ∂(Measure.pi ν) :=
          integral_mono_ae hrem_int.abs hrhs_int hae_rem
      _ = (1 + L_max) * (Measure.pi ν).real Gᶜ + R_good := by
          rw [integral_add ((integrable_const (1 + L_max)).indicator hG_meas.compl)
                (integrable_const R_good),
            integral_indicator_const _ hG_meas.compl, smul_eq_mul, mul_comm _ (1 + L_max),
            integral_const, probReal_univ, one_smul]
      _ ≤ (1 + L_max) * (2 * (Measure.pi ν).real Ωᶜ) + R_good := by
          have h1L : 0 ≤ 1 + L_max := by linarith
          linarith [mul_le_mul_of_nonneg_left hGc_le h1L]
      _ = R_good + 2 * (1 + L_max) * (Measure.pi ν).real Ωᶜ := by ring
  rw [h1, h2, ← integral_sub hI₁_int hI₂_int, hsplit]
  calc |(∫ g, L g ∂(Measure.pi ν)) + ∫ g, (I₁ g - I₂ g - L g) ∂(Measure.pi ν)|
      ≤ |∫ g, L g ∂(Measure.pi ν)| + |∫ g, (I₁ g - I₂ g - L g) ∂(Measure.pi ν)| := abs_add_le _ _
    _ ≤ |∫ g, L g ∂(Measure.pi ν)| + (R_good + 2 * (1 + L_max) * (Measure.pi ν).real Ωᶜ) := by
        linarith
    _ = _ := by ring

private lemma edgeCutoff_smoothedCount_update_pair_eq {N : ℕ}
    {c₁ c₂ c₃ ε C_B C_M C_v C_4 : ℝ} (E : EdgeEnsembleHyp N c₁ c₂ c₃ ε C_B C_M C_v C_4)
    (E₁ E₂ η : ℝ) (g : Fin N × Fin N → ℝ) {a b : Fin N} (hab : a < b) (w : ℝ × ℝ) :
    gueEdgeCut (smoothedCount (hermOfCoord
      (Function.update (Function.update g (a, b) w.1) (b, a) w.2) + (E.B + E.M₂)) E₁ E₂ η) =
    gueEdgeCut (smoothedCount (E.mat (zeroPair g a b) +
      complexElementary a b w.1 w.2) E₁ E₂ η) := by
  simp only [EdgeEnsembleHyp.mat_def, hermOfCoord_update_pair_eq g hab w.1 w.2]
  congr 2; abel

private lemma integrable_edgeCutoff_pair {N : ℕ}
    (D : Matrix (Fin N) (Fin N) ℂ) (hD : D.IsHermitian)
    (E₁ E₂ : ℝ) {η : ℝ} (hη : η ≠ 0) (g : Fin N × Fin N → ℝ) {a b : Fin N} (hab : a < b)
    (ρ₁ ρ₂ : Measure ℝ) [IsProbabilityMeasure ρ₁] [IsProbabilityMeasure ρ₂] :
    Integrable (fun w : ℝ × ℝ ↦
      gueEdgeCut (smoothedCount (hermOfCoord (zeroPair g a b) + D +
        complexElementary a b w.1 w.2) E₁ E₂ η)) (ρ₁.prod ρ₂) := by
  have hF_cont := (continuous_and_integrable_edgeCutoff_smoothedCount D hD E₁ E₂ hη).1
  have hupd : Continuous (fun w : ℝ × ℝ ↦
      Function.update (Function.update g (a, b) w.1) (b, a) w.2) := by
    refine continuous_pi fun p ↦ ?_
    by_cases hq : p = (b, a)
    · subst hq; simp only [Function.update_self]; exact continuous_snd
    · simp only [Function.update_of_ne hq]
      by_cases hp : p = (a, b)
      · subst hp; simp only [Function.update_self]; exact continuous_fst
      · simp only [Function.update_of_ne hp]; exact continuous_const
  have heq : (fun w : ℝ × ℝ ↦ gueEdgeCut (smoothedCount (hermOfCoord (zeroPair g a b) + D +
      complexElementary a b w.1 w.2) E₁ E₂ η)) =
      fun w ↦ gueEdgeCut (smoothedCount (hermOfCoord
        (Function.update (Function.update g (a, b) w.1) (b, a) w.2) + D) E₁ E₂ η) := by
    funext w; rw [hermOfCoord_update_pair_eq g hab w.1 w.2]; congr 2; abel
  rw [heq]
  exact Integrable.of_bound (hF_cont.comp hupd).aestronglyMeasurable 1 (Eventually.of_forall fun w ↦
    by
      have hIcc := edgeCutoff_mem_Icc (smoothedCount (hermOfCoord
        (Function.update (Function.update g (a, b) w.1) (b, a) w.2) + D) E₁ E₂ η)
      rw [Real.norm_eq_abs, abs_of_nonneg hIcc.1]; exact hIcc.2)

/-! ### Section 2: Order-2 Off-Diagonal Pair Swap (Block Reinsertion) -/

private lemma abs_integral_singleOffDiagSwap_order2_aux {N : ℕ} {c₁ c₂ c₃ ε C_B C_M C_v C_4 : ℝ}
    (E : EdgeEnsembleHyp N c₁ c₂ c₃ ε C_B C_M C_v C_4)
    (ν : Fin N × Fin N → Measure ℝ) [∀ p, IsProbabilityMeasure (ν p)] (hν_eq : ν = E.ν)
    (hB_norm : ‖E.B‖ ≤ 1 / 16)
    {E₁ E₂ η β₀ r₀ β τ : ℝ}
    (hE₁ : |E₁ - 2| ≤ 1 / 200) (hE₂ : |E₂ - 2| ≤ 1 / 200) (hη : 0 < η) (hη_le : η ≤ 1 / 200)
    (hβ_nn : 0 ≤ β) (hβ_le : β ≤ 1) (hβ₀_nn : 0 ≤ β₀) (hβ₀_le : β₀ ≤ 1 / 4) (hr₀_nn : 0 ≤ r₀)
    (hr₀_le : 32 * (Real.sqrt 2 * r₀) ≤ 1 / 4) (hτ_nn : 0 ≤ τ)
    (hτ_le : Real.sqrt 2 * τ ≤ 1 / 16)
    (hβ_im : ∀ Ev ∈ ({E₁, E₂} : Finset ℝ),
      2 * (η + Real.sqrt ‖((Ev : ℂ) + (η : ℂ) * I) - 2‖) + β₀ + 32 * (Real.sqrt 2 * r₀) ≤ β)
    (hβ_off : β₀ + 32 * (Real.sqrt 2 * r₀) + (4 / 3) * ‖E.B‖ ≤ β)
    {a b : Fin N} (hab : a < b)
    (μ₁ μ₂ : Measure ℝ) [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (hμ₁_zero : ∫ s, s ∂μ₁ = 0) (hμ₂_zero : ∫ t, t ∂μ₂ = 0)
    (hν₁_bdd : ∀ᵐ s ∂(ν (a, b)), |s| ≤ τ) (hν₂_bdd : ∀ᵐ t ∂(ν (b, a)), |t| ≤ τ)
    (hμ₁_bdd : ∀ᵐ s ∂μ₁, |s| ≤ τ) (hμ₂_bdd : ∀ᵐ t ∂μ₂, |t| ≤ τ)
    (hr₀_prob : 1 / 2 ≤ ((ν (a, b)).prod (ν (b, a))).real {w : ℝ × ℝ | |w.1| ≤ r₀ ∧ |w.2| ≤ r₀})
    {Ω : Set (Fin N × Fin N → ℝ)} (hΩ_meas : MeasurableSet Ω)
    (hΩ_loc : ∀ g ∈ Ω, ∀ Ev ∈ ({E₁, E₂} : Finset ℝ),
      ∀ i ∈ ({a, b} : Finset (Fin N)), ∀ j ∈ ({a, b} : Finset (Fin N)),
        ‖E.res g ((Ev : ℂ) + (η : ℂ) * I) i j -
          blockResolvent E.B ((Ev : ℂ) + (η : ℂ) * I) i j‖ ≤ β₀) :
    let F := fun g : Fin N × Fin N → ℝ ↦ gueEdgeCut (smoothedCount (E.mat g) E₁ E₂ η)
    |∫ g, F g ∂(Measure.pi ν) -
        ∫ g, F g ∂(Measure.pi (Function.update (Function.update ν (a, b) μ₁) (b, a) μ₂))| ≤
      2 * (Measure.pi ν).real Ωᶜ +
      2048 * edgeCutoffDerivMax * β *
        ((∫ s, s ^ 2 ∂(ν (a, b))) + (∫ t, t ^ 2 ∂(ν (b, a))) +
          (∫ s, s ^ 2 ∂μ₁) + (∫ t, t ^ 2 ∂μ₂)) := by
  intro F
  set R_good : ℝ := 2048 * edgeCutoffDerivMax * β *
    ((∫ s, s ^ 2 ∂(ν (a, b))) + (∫ t, t ^ 2 ∂(ν (b, a))) +
      (∫ s, s ^ 2 ∂μ₁) + (∫ t, t ^ 2 ∂μ₂))
  have hR_nn : 0 ≤ R_good := by
    have hM := edgeCutoffDerivMax_pos.le
    have h1 : 0 ≤ ∫ s, s ^ 2 ∂(ν (a, b)) := integral_nonneg fun s ↦ sq_nonneg s
    have h2 : 0 ≤ ∫ t, t ^ 2 ∂(ν (b, a)) := integral_nonneg fun t ↦ sq_nonneg t
    have h3 : 0 ≤ ∫ s, s ^ 2 ∂μ₁ := integral_nonneg fun s ↦ sq_nonneg s
    have h4 : 0 ≤ ∫ t, t ^ 2 ∂μ₂ := integral_nonneg fun t ↦ sq_nonneg t
    positivity
  have hD_herm : (E.B + E.M₂).IsHermitian := E.hB_herm.add E.hM₂_herm
  have hF_eq : F = fun g ↦ gueEdgeCut (smoothedCount (hermOfCoord g + (E.B + E.M₂)) E₁ E₂ η) := by
    funext g; simp only [F, EdgeEnsembleHyp.mat_def]
  have hskel := abs_integral_pairSwap_skeleton ν (E.B + E.M₂) hD_herm E₁ E₂ hη.ne' hab μ₁ μ₂
    hr₀_prob hΩ_meas (fun _ ↦ (0 : ℝ)) (integrable_const 0) le_rfl hR_nn
    (Eventually.of_forall fun _ ↦ by simp) ?_
  · rw [hF_eq]
    simpa [R_good, add_comm, add_left_comm] using hskel
  · intro g hg
    obtain ⟨s_w, t_w, hs_w, ht_w, hgw⟩ := exists_mem_of_mem_goodRest2 hg
    obtain ⟨_, hG0_norm, hG0_im_raw, hG0_off_raw, _⟩ := resolvent_bounds_of_witness2 E hB_norm
      hE₁ hE₂ hη hη_le hβ₀_nn hβ₀_le hr₀_nn hr₀_le hab hs_w ht_w (hΩ_loc _ hgw)
    set A₀ := E.mat (zeroPair g a b)
    have hA₀_herm : A₀.IsHermitian := E.isHermitian_mat _
    have hG0_im : ∀ Ev ∈ ({E₁, E₂} : Finset ℝ), ∀ i ∈ ({a, b} : Finset (Fin N)),
        |((A₀ - ((Ev : ℂ) + (η : ℂ) * I) • 1)⁻¹ i i).im| ≤ β :=
      fun Ev hEv i hi ↦ (hG0_im_raw Ev hEv i hi).trans (hβ_im Ev hEv)
    have hG0_off : ∀ Ev ∈ ({E₁, E₂} : Finset ℝ),
        ‖(A₀ - ((Ev : ℂ) + (η : ℂ) * I) • 1)⁻¹ a b‖ ≤ β ∧
        ‖(A₀ - ((Ev : ℂ) + (η : ℂ) * I) • 1)⁻¹ b a‖ ≤ β := fun Ev hEv ↦
      ⟨(hG0_off_raw Ev hEv).1.trans hβ_off, (hG0_off_raw Ev hEv).2.trans hβ_off⟩
    have hφ_eq := edgeCutoff_smoothedCount_update_pair_eq E E₁ E₂ η g hab
    set φ : ℝ × ℝ → ℝ := fun w ↦
      gueEdgeCut (smoothedCount (A₀ + complexElementary a b w.1 w.2) E₁ E₂ η)
    have hstep (ρ₁ ρ₂ : Measure ℝ) [IsProbabilityMeasure ρ₁] [IsProbabilityMeasure ρ₂]
        (hz1 : ∫ s, s ∂ρ₁ = 0) (hz2 : ∫ t, t ∂ρ₂ = 0)
        (hb1 : ∀ᵐ s ∂ρ₁, |s| ≤ τ) (hb2 : ∀ᵐ t ∂ρ₂, |t| ≤ τ) :
        |(∫ w : ℝ × ℝ, φ w ∂(ρ₁.prod ρ₂)) - gueEdgeCut (smoothedCount A₀ E₁ E₂ η)| ≤
          2048 * edgeCutoffDerivMax * β * ((∫ s, s ^ 2 ∂ρ₁) + (∫ t, t ^ 2 ∂ρ₂)) := by
      have hφ_int : Integrable φ (ρ₁.prod ρ₂) := by
        simpa only [φ, A₀, EdgeEnsembleHyp.mat_def] using
          integrable_edgeCutoff_pair (E.B + E.M₂) hD_herm E₁ E₂ hη.ne' g hab ρ₁ ρ₂
      obtain ⟨hP_int, hP_eq⟩ := integrable_and_integral_bivariate_cubic hτ_nn hb1 hb2 hz1 hz2
        (gueEdgeCut (smoothedCount A₀ E₁ E₂ η))
        (swapCoeff10 A₀ E₁ E₂ η a b) (swapCoeff01 A₀ E₁ E₂ η a b) 0 0 0 0 0
      set P : ℝ × ℝ → ℝ := fun w ↦
        gueEdgeCut (smoothedCount A₀ E₁ E₂ η) +
          swapCoeff10 A₀ E₁ E₂ η a b * w.1 + swapCoeff01 A₀ E₁ E₂ η a b * w.2
      have hP_int' : Integrable P (ρ₁.prod ρ₂) := by
        convert hP_int using 1; funext w; simp [P]
      have hP_eq' : ∫ w, P w ∂(ρ₁.prod ρ₂) = gueEdgeCut (smoothedCount A₀ E₁ E₂ η) := by
        have h1 : (fun w : ℝ × ℝ ↦ P w) = fun w ↦
            gueEdgeCut (smoothedCount A₀ E₁ E₂ η) +
              swapCoeff10 A₀ E₁ E₂ η a b * w.1 + swapCoeff01 A₀ E₁ E₂ η a b * w.2 +
              0 * w.1 ^ 2 / 2 + 0 * w.2 ^ 2 / 2 + 0 * (w.1 * w.2) / 2 +
              (w.1 ^ 2 + w.2 ^ 2) * w.1 * 0 + (w.1 ^ 2 + w.2 ^ 2) * w.2 * 0 := by
          funext w; simp [P]
        rw [h1, hP_eq]; ring
      have hsq1 : Integrable (fun w : ℝ × ℝ ↦ w.1 ^ 2) (ρ₁.prod ρ₂) :=
        (integrable_pow_of_ae_abs_le hτ_nn hb1 2).comp_fst ρ₂
      have hsq2 : Integrable (fun w : ℝ × ℝ ↦ w.2 ^ 2) (ρ₁.prod ρ₂) :=
        (integrable_pow_of_ae_abs_le hτ_nn hb2 2).comp_snd ρ₁
      have hsq_sum : Integrable (fun w : ℝ × ℝ ↦ w.1 ^ 2 + w.2 ^ 2) (ρ₁.prod ρ₂) :=
        hsq1.add hsq2
      have hae_bd : ∀ᵐ w : ℝ × ℝ ∂(ρ₁.prod ρ₂),
          |φ w - P w| ≤ 2048 * edgeCutoffDerivMax * β * (w.1 ^ 2 + w.2 ^ 2) := by
        filter_upwards [ae_sqrt_sq_add_sq_le hτ_nn hb1 hb2] with w hw
        exact abs_taylor2_complexElementary_le hA₀_herm hab.ne E₁ E₂ hη.ne' hβ_nn hβ_le
          hG0_norm hG0_im hG0_off (hw.trans hτ_le)
      rw [← hP_eq', ← integral_sub hφ_int hP_int']
      calc |∫ w, (φ w - P w) ∂(ρ₁.prod ρ₂)|
          ≤ ∫ w, |φ w - P w| ∂(ρ₁.prod ρ₂) := abs_integral_le_integral_abs
        _ ≤ ∫ w, 2048 * edgeCutoffDerivMax * β * (w.1 ^ 2 + w.2 ^ 2) ∂(ρ₁.prod ρ₂) :=
            integral_mono_ae (hφ_int.sub hP_int').abs (hsq_sum.const_mul _) hae_bd
        _ = 2048 * edgeCutoffDerivMax * β * ((∫ s, s ^ 2 ∂ρ₁) + (∫ t, t ^ 2 ∂ρ₂)) := by
            rw [integral_const_mul, integral_add hsq1 hsq2, integral_prod _ hsq1,
              integral_prod _ hsq2]
            simp
    simp_rw [hφ_eq, sub_zero]
    have hs1 := hstep (ν (a, b)) (ν (b, a)) (by rw [hν_eq]; exact E.hν_zero (a, b))
      (by rw [hν_eq]; exact E.hν_zero (b, a)) hν₁_bdd hν₂_bdd
    have hs2 := hstep μ₁ μ₂ hμ₁_zero hμ₂_zero hμ₁_bdd hμ₂_bdd
    set c₀ := gueEdgeCut (smoothedCount A₀ E₁ E₂ η)
    have hsp : (∫ w, φ w ∂((ν (a, b)).prod (ν (b, a)))) - (∫ w, φ w ∂(μ₁.prod μ₂)) =
        ((∫ w, φ w ∂((ν (a, b)).prod (ν (b, a)))) - c₀) -
          ((∫ w, φ w ∂(μ₁.prod μ₂)) - c₀) := by ring
    rw [hsp]
    calc |((∫ w, φ w ∂((ν (a, b)).prod (ν (b, a)))) - c₀) -
            ((∫ w, φ w ∂(μ₁.prod μ₂)) - c₀)|
        ≤ |(∫ w, φ w ∂((ν (a, b)).prod (ν (b, a)))) - c₀| +
            |(∫ w, φ w ∂(μ₁.prod μ₂)) - c₀| := abs_sub _ _
      _ ≤ _ := by linarith [hs1, hs2]

/-- Order-2 off-diagonal pair swap bound (`a < b`, no variance matching required), used for
block-coordinate reinsertion with `β = 1`. -/
theorem abs_integral_singleOffDiagSwap_order2_le {N : ℕ} {c₁ c₂ c₃ ε C_B C_M C_v C_4 : ℝ}
    (E : EdgeEnsembleHyp N c₁ c₂ c₃ ε C_B C_M C_v C_4)
    (hB_norm : ‖E.B‖ ≤ 1 / 16)
    {E₁ E₂ η β₀ r₀ β τ : ℝ}
    (hE₁ : |E₁ - 2| ≤ 1 / 200) (hE₂ : |E₂ - 2| ≤ 1 / 200) (hη : 0 < η) (hη_le : η ≤ 1 / 200)
    (hβ_nn : 0 ≤ β) (hβ_le : β ≤ 1) (hβ₀_nn : 0 ≤ β₀) (hβ₀_le : β₀ ≤ 1 / 4) (hr₀_nn : 0 ≤ r₀)
    (hr₀_le : 32 * (Real.sqrt 2 * r₀) ≤ 1 / 4) (hτ_nn : 0 ≤ τ)
    (hτ_le : Real.sqrt 2 * τ ≤ 1 / 16)
    (hβ_im : ∀ Ev ∈ ({E₁, E₂} : Finset ℝ),
      2 * (η + Real.sqrt ‖((Ev : ℂ) + (η : ℂ) * I) - 2‖) + β₀ + 32 * (Real.sqrt 2 * r₀) ≤ β)
    (hβ_off : β₀ + 32 * (Real.sqrt 2 * r₀) + (4 / 3) * ‖E.B‖ ≤ β)
    {a b : Fin N} (hab : a < b)
    (μ₁ μ₂ : Measure ℝ) [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (hμ₁_zero : ∫ s, s ∂μ₁ = 0) (hμ₂_zero : ∫ t, t ∂μ₂ = 0)
    (hν₁_bdd : ∀ᵐ s ∂(E.ν (a, b)), |s| ≤ τ) (hν₂_bdd : ∀ᵐ t ∂(E.ν (b, a)), |t| ≤ τ)
    (hμ₁_bdd : ∀ᵐ s ∂μ₁, |s| ≤ τ) (hμ₂_bdd : ∀ᵐ t ∂μ₂, |t| ≤ τ)
    (hr₀_prob : 1 / 2 ≤ ((E.ν (a, b)).prod (E.ν (b, a))).real
      {w : ℝ × ℝ | |w.1| ≤ r₀ ∧ |w.2| ≤ r₀})
    {Ω : Set (Fin N × Fin N → ℝ)} (hΩ_meas : MeasurableSet Ω)
    (hΩ_loc : ∀ g ∈ Ω, ∀ Ev ∈ ({E₁, E₂} : Finset ℝ),
      ∀ i ∈ ({a, b} : Finset (Fin N)), ∀ j ∈ ({a, b} : Finset (Fin N)),
        ‖E.res g ((Ev : ℂ) + (η : ℂ) * I) i j -
          blockResolvent E.B ((Ev : ℂ) + (η : ℂ) * I) i j‖ ≤ β₀) :
    let F := fun g : Fin N × Fin N → ℝ ↦ gueEdgeCut (smoothedCount (E.mat g) E₁ E₂ η)
    |∫ g, F g ∂(Measure.pi E.ν) -
        ∫ g, F g ∂(Measure.pi (Function.update (Function.update E.ν (a, b) μ₁) (b, a) μ₂))| ≤
      2 * (Measure.pi E.ν).real Ωᶜ +
      2048 * edgeCutoffDerivMax * β *
        ((∫ s, s ^ 2 ∂(E.ν (a, b))) + (∫ t, t ^ 2 ∂(E.ν (b, a))) +
          (∫ s, s ^ 2 ∂μ₁) + (∫ t, t ^ 2 ∂μ₂)) :=
  @abs_integral_singleOffDiagSwap_order2_aux N c₁ c₂ c₃ ε C_B C_M C_v C_4 E E.ν E.hν_prob rfl
    hB_norm E₁ E₂ η β₀ r₀ β τ hE₁ hE₂ hη hη_le hβ_nn hβ_le hβ₀_nn hβ₀_le hr₀_nn hr₀_le hτ_nn
    hτ_le hβ_im hβ_off a b hab μ₁ μ₂ _ _ hμ₁_zero hμ₂_zero hν₁_bdd hν₂_bdd hμ₁_bdd hμ₂_bdd
    hr₀_prob Ω hΩ_meas hΩ_loc

/-! ### Section 3: Order-3 Off-Diagonal Pair Swap (Case 3: `a, b ∈ blockVerts E.T`) -/

private lemma integrable_sqrt_sq_add_sq_cube {ρ₁ ρ₂ : Measure ℝ}
    [IsProbabilityMeasure ρ₁] [IsProbabilityMeasure ρ₂] {τ : ℝ} (hτ : 0 ≤ τ)
    (h1 : ∀ᵐ s ∂ρ₁, |s| ≤ τ) (h2 : ∀ᵐ t ∂ρ₂, |t| ≤ τ) :
    Integrable (fun w : ℝ × ℝ ↦ Real.sqrt (w.1 ^ 2 + w.2 ^ 2) ^ 3) (ρ₁.prod ρ₂) := by
  have hcont : Continuous (fun w : ℝ × ℝ ↦ Real.sqrt (w.1 ^ 2 + w.2 ^ 2) ^ 3) :=
    (Real.continuous_sqrt.comp
      ((continuous_pow 2 |>.comp continuous_fst).add (continuous_pow 2 |>.comp continuous_snd))
    ).pow 3
  refine Integrable.of_bound hcont.aestronglyMeasurable ((Real.sqrt 2 * τ) ^ 3) ?_
  filter_upwards [ae_sqrt_sq_add_sq_le hτ h1 h2] with w hw
  rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (Real.sqrt_nonneg _) 3)]
  exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hw 3

private lemma integrable_sq_add_sq_sq {ρ₁ ρ₂ : Measure ℝ}
    [IsProbabilityMeasure ρ₁] [IsProbabilityMeasure ρ₂] {τ : ℝ} (hτ : 0 ≤ τ)
    (h1 : ∀ᵐ s ∂ρ₁, |s| ≤ τ) (h2 : ∀ᵐ t ∂ρ₂, |t| ≤ τ) :
    Integrable (fun w : ℝ × ℝ ↦ (w.1 ^ 2 + w.2 ^ 2) ^ 2) (ρ₁.prod ρ₂) := by
  have hcont : Continuous (fun w : ℝ × ℝ ↦ (w.1 ^ 2 + w.2 ^ 2) ^ 2) :=
    ((continuous_pow 2 |>.comp continuous_fst).add (continuous_pow 2 |>.comp continuous_snd)).pow 2
  refine Integrable.of_bound hcont.aestronglyMeasurable ((2 * τ ^ 2) ^ 2) ?_
  filter_upwards [ae_sqrt_sq_add_sq_le hτ h1 h2] with w hw
  have hsq : w.1 ^ 2 + w.2 ^ 2 ≤ 2 * τ ^ 2 := by
    have h := pow_le_pow_left₀ (Real.sqrt_nonneg _) hw 2
    rw [Real.sq_sqrt (by positivity), mul_pow, Real.sq_sqrt (by norm_num)] at h
    exact h
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (by positivity) hsq 2

private lemma abs_integral_singleOffDiagSwap_case3_aux {N : ℕ} {c₁ c₂ c₃ ε C_B C_M C_v C_4 : ℝ}
    (E : EdgeEnsembleHyp N c₁ c₂ c₃ ε C_B C_M C_v C_4)
    (ν : Fin N × Fin N → Measure ℝ) [∀ p, IsProbabilityMeasure (ν p)] (hν_eq : ν = E.ν)
    (hB_norm : ‖E.B‖ ≤ 1 / 16)
    {E₁ E₂ η β₀ r₀ β τ : ℝ}
    (hE₁ : |E₁ - 2| ≤ 1 / 200) (hE₂ : |E₂ - 2| ≤ 1 / 200) (hη : 0 < η) (hη_le : η ≤ 1 / 200)
    (hβ_nn : 0 ≤ β) (hβ_le : β ≤ 1) (hβ₀_nn : 0 ≤ β₀) (hβ₀_le : β₀ ≤ 1 / 4) (hr₀_nn : 0 ≤ r₀)
    (hr₀_le : 32 * (Real.sqrt 2 * r₀) ≤ 1 / 4) (hτ_nn : 0 ≤ τ)
    (hτ_le : Real.sqrt 2 * τ ≤ 1 / 16)
    (hβ_im : ∀ Ev ∈ ({E₁, E₂} : Finset ℝ),
      2 * (η + Real.sqrt ‖((Ev : ℂ) + (η : ℂ) * I) - 2‖) + β₀ + 32 * (Real.sqrt 2 * r₀) ≤ β)
    (hβ_off : β₀ + 32 * (Real.sqrt 2 * r₀) + (4 / 3) * ‖E.B‖ ≤ β)
    {a b : Fin N} (hab : a < b)
    (μ₁ μ₂ : Measure ℝ) [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (hμ₁_zero : ∫ s, s ∂μ₁ = 0) (hμ₂_zero : ∫ t, t ∂μ₂ = 0)
    (hν₁_bdd : ∀ᵐ s ∂(ν (a, b)), |s| ≤ τ) (hν₂_bdd : ∀ᵐ t ∂(ν (b, a)), |t| ≤ τ)
    (hμ₁_bdd : ∀ᵐ s ∂μ₁, |s| ≤ τ) (hμ₂_bdd : ∀ᵐ t ∂μ₂, |t| ≤ τ)
    (hr₀_prob : 1 / 2 ≤ ((ν (a, b)).prod (ν (b, a))).real {w : ℝ × ℝ | |w.1| ≤ r₀ ∧ |w.2| ≤ r₀})
    {Ω : Set (Fin N × Fin N → ℝ)} (hΩ_meas : MeasurableSet Ω)
    (hΩ_loc : ∀ g ∈ Ω, |g (a, b)| ≤ r₀ → |g (b, a)| ≤ r₀ →
      ∀ Ev ∈ ({E₁, E₂} : Finset ℝ),
      ∀ i ∈ ({a, b} : Finset (Fin N)), ∀ j ∈ ({a, b} : Finset (Fin N)),
        ‖E.res g ((Ev : ℂ) + (η : ℂ) * I) i j -
          blockResolvent E.B ((Ev : ℂ) + (η : ℂ) * I) i j‖ ≤ β₀) :
    let F := fun g : Fin N × Fin N → ℝ ↦ gueEdgeCut (smoothedCount (E.mat g) E₁ E₂ η)
    |∫ g, F g ∂(Measure.pi ν) -
        ∫ g, F g ∂(Measure.pi (Function.update (Function.update ν (a, b) μ₁) (b, a) μ₂))| ≤
      2 * (Measure.pi ν).real Ωᶜ +
      1024 * edgeCutoffDerivMax * β *
        (|∫ s, s ^ 2 ∂(ν (a, b)) - ∫ s, s ^ 2 ∂μ₁| +
          |∫ t, t ^ 2 ∂(ν (b, a)) - ∫ t, t ^ 2 ∂μ₂|) +
      40000000 * edgeCutoffDerivMax * β *
        ((∫ w : ℝ × ℝ, Real.sqrt (w.1 ^ 2 + w.2 ^ 2) ^ 3 ∂((ν (a, b)).prod (ν (b, a)))) +
          (∫ w : ℝ × ℝ, Real.sqrt (w.1 ^ 2 + w.2 ^ 2) ^ 3 ∂(μ₁.prod μ₂))) := by
  intro F
  set V_diff : ℝ := |∫ s, s ^ 2 ∂(ν (a, b)) - ∫ s, s ^ 2 ∂μ₁| +
    |∫ t, t ^ 2 ∂(ν (b, a)) - ∫ t, t ^ 2 ∂μ₂|
  set I₃ : ℝ := (∫ w : ℝ × ℝ, Real.sqrt (w.1 ^ 2 + w.2 ^ 2) ^ 3 ∂((ν (a, b)).prod (ν (b, a)))) +
    (∫ w : ℝ × ℝ, Real.sqrt (w.1 ^ 2 + w.2 ^ 2) ^ 3 ∂(μ₁.prod μ₂))
  set R_good : ℝ := 1024 * edgeCutoffDerivMax * β * V_diff +
    40000000 * edgeCutoffDerivMax * β * I₃
  have hR_nn : 0 ≤ R_good := by
    have hM := edgeCutoffDerivMax_pos.le
    have hV : 0 ≤ V_diff := add_nonneg (abs_nonneg _) (abs_nonneg _)
    have hI₃ : 0 ≤ I₃ := add_nonneg
      (integral_nonneg fun w ↦ pow_nonneg (Real.sqrt_nonneg _) 3)
      (integral_nonneg fun w ↦ pow_nonneg (Real.sqrt_nonneg _) 3)
    positivity
  have hD_herm : (E.B + E.M₂).IsHermitian := E.hB_herm.add E.hM₂_herm
  have hF_eq : F = fun g ↦ gueEdgeCut (smoothedCount (hermOfCoord g + (E.B + E.M₂)) E₁ E₂ η) := by
    funext g; simp only [F, EdgeEnsembleHyp.mat_def]
  have hskel := abs_integral_pairSwap_skeleton ν (E.B + E.M₂) hD_herm E₁ E₂ hη.ne' hab μ₁ μ₂
    hr₀_prob hΩ_meas (fun _ ↦ (0 : ℝ)) (integrable_const 0) le_rfl hR_nn
    (Eventually.of_forall fun _ ↦ by simp) ?_
  · rw [hF_eq]
    have hskel' : |∫ g, gueEdgeCut (smoothedCount (hermOfCoord g + (E.B + E.M₂)) E₁ E₂ η)
          ∂(Measure.pi ν) -
        ∫ g, gueEdgeCut (smoothedCount (hermOfCoord g + (E.B + E.M₂)) E₁ E₂ η)
          ∂(Measure.pi (Function.update (Function.update ν (a, b) μ₁) (b, a) μ₂))| ≤
        R_good + 2 * (Measure.pi ν).real Ωᶜ := by simpa using hskel
    linarith
  · intro g hg
    obtain ⟨s_w, t_w, hs_w, ht_w, hgw⟩ := exists_mem_of_mem_goodRest2 hg
    have hgw_ab : |Function.update (Function.update g (a, b) s_w) (b, a) t_w (a, b)| ≤ r₀ := by
      rwa [Function.update_of_ne (fun h ↦ hab.ne (Prod.mk.inj h).1), Function.update_self]
    have hgw_ba : |Function.update (Function.update g (a, b) s_w) (b, a) t_w (b, a)| ≤ r₀ := by
      rwa [Function.update_self]
    obtain ⟨_, hG0_norm, hG0_im_raw, hG0_off_raw, _⟩ := resolvent_bounds_of_witness2 E hB_norm
      hE₁ hE₂ hη hη_le hβ₀_nn hβ₀_le hr₀_nn hr₀_le hab hs_w ht_w
      (hΩ_loc _ hgw hgw_ab hgw_ba)
    set A₀ := E.mat (zeroPair g a b)
    have hA₀_herm : A₀.IsHermitian := E.isHermitian_mat _
    have hG0_im : ∀ Ev ∈ ({E₁, E₂} : Finset ℝ), ∀ i ∈ ({a, b} : Finset (Fin N)),
        |((A₀ - ((Ev : ℂ) + (η : ℂ) * I) • 1)⁻¹ i i).im| ≤ β :=
      fun Ev hEv i hi ↦ (hG0_im_raw Ev hEv i hi).trans (hβ_im Ev hEv)
    have hG0_off : ∀ Ev ∈ ({E₁, E₂} : Finset ℝ),
        ∀ i ∈ ({a, b} : Finset (Fin N)), ∀ j ∈ ({a, b} : Finset (Fin N)), i ≠ j →
          ‖(A₀ - ((Ev : ℂ) + (η : ℂ) * I) • 1)⁻¹ i j‖ ≤ β := by
      intro Ev hEv i hi j hj hij
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi hj
      rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
      · exact absurd rfl hij
      · exact (hG0_off_raw Ev hEv).1.trans hβ_off
      · exact (hG0_off_raw Ev hEv).2.trans hβ_off
      · exact absurd rfl hij
    have hc2_bd := abs_swapCoeff20_and_02_le hA₀_herm hab.ne E₁ E₂ hη.ne' hβ_nn hβ_le
      hG0_norm hG0_im hG0_off
    have hφ_eq := edgeCutoff_smoothedCount_update_pair_eq E E₁ E₂ η g hab
    set φ : ℝ × ℝ → ℝ := fun w ↦
      gueEdgeCut (smoothedCount (A₀ + complexElementary a b w.1 w.2) E₁ E₂ η)
    set c₀ := gueEdgeCut (smoothedCount A₀ E₁ E₂ η)
    set c₂₀ := swapCoeff20 A₀ E₁ E₂ η a b
    set c₀₂ := swapCoeff02 A₀ E₁ E₂ η a b
    have hstep (ρ₁ ρ₂ : Measure ℝ) [IsProbabilityMeasure ρ₁] [IsProbabilityMeasure ρ₂]
        (hz1 : ∫ s, s ∂ρ₁ = 0) (hz2 : ∫ t, t ∂ρ₂ = 0)
        (hb1 : ∀ᵐ s ∂ρ₁, |s| ≤ τ) (hb2 : ∀ᵐ t ∂ρ₂, |t| ≤ τ) :
        |(∫ w : ℝ × ℝ, φ w ∂(ρ₁.prod ρ₂)) -
          (c₀ + c₂₀ * (∫ s, s ^ 2 ∂ρ₁) / 2 + c₀₂ * (∫ t, t ^ 2 ∂ρ₂) / 2)| ≤
          40000000 * edgeCutoffDerivMax * β *
            ∫ w : ℝ × ℝ, Real.sqrt (w.1 ^ 2 + w.2 ^ 2) ^ 3 ∂(ρ₁.prod ρ₂) := by
      have hφ_int : Integrable φ (ρ₁.prod ρ₂) := by
        simpa only [φ, A₀, EdgeEnsembleHyp.mat_def] using
          integrable_edgeCutoff_pair (E.B + E.M₂) hD_herm E₁ E₂ hη.ne' g hab ρ₁ ρ₂
      obtain ⟨hP_int, hP_eq⟩ := integrable_and_integral_bivariate_cubic hτ_nn hb1 hb2 hz1 hz2
        c₀ (swapCoeff10 A₀ E₁ E₂ η a b) (swapCoeff01 A₀ E₁ E₂ η a b)
        c₂₀ c₀₂ (swapCoeff11 A₀ E₁ E₂ η a b) 0 0
      set P : ℝ × ℝ → ℝ := fun w ↦
        c₀ + swapCoeff10 A₀ E₁ E₂ η a b * w.1 + swapCoeff01 A₀ E₁ E₂ η a b * w.2 +
          c₂₀ * w.1 ^ 2 / 2 + c₀₂ * w.2 ^ 2 / 2 +
          swapCoeff11 A₀ E₁ E₂ η a b * (w.1 * w.2) / 2
      have hP_int' : Integrable P (ρ₁.prod ρ₂) := by
        convert hP_int using 1; funext w; simp [P]
      have hP_eq' : ∫ w, P w ∂(ρ₁.prod ρ₂) =
          c₀ + c₂₀ * (∫ s, s ^ 2 ∂ρ₁) / 2 + c₀₂ * (∫ t, t ^ 2 ∂ρ₂) / 2 := by
        have h1 : (fun w : ℝ × ℝ ↦ P w) = fun w ↦
            c₀ + swapCoeff10 A₀ E₁ E₂ η a b * w.1 + swapCoeff01 A₀ E₁ E₂ η a b * w.2 +
              c₂₀ * w.1 ^ 2 / 2 + c₀₂ * w.2 ^ 2 / 2 +
              swapCoeff11 A₀ E₁ E₂ η a b * (w.1 * w.2) / 2 +
              (w.1 ^ 2 + w.2 ^ 2) * w.1 * 0 + (w.1 ^ 2 + w.2 ^ 2) * w.2 * 0 := by
          funext w; simp [P]
        rw [h1, hP_eq]; ring
      have h3_int := integrable_sqrt_sq_add_sq_cube hτ_nn hb1 hb2
      have hae_bd : ∀ᵐ w : ℝ × ℝ ∂(ρ₁.prod ρ₂),
          |φ w - P w| ≤ 40000000 * edgeCutoffDerivMax * β * Real.sqrt (w.1 ^ 2 + w.2 ^ 2) ^ 3 := by
        filter_upwards [ae_sqrt_sq_add_sq_le hτ_nn hb1 hb2] with w hw
        exact abs_taylor3_complexElementary_le hA₀_herm hab.ne E₁ E₂ hη.ne' hβ_nn hβ_le
          hG0_norm hG0_im hG0_off (hw.trans hτ_le)
      rw [← hP_eq', ← integral_sub hφ_int hP_int']
      calc |∫ w, (φ w - P w) ∂(ρ₁.prod ρ₂)|
          ≤ ∫ w, |φ w - P w| ∂(ρ₁.prod ρ₂) := abs_integral_le_integral_abs
        _ ≤ ∫ w, 40000000 * edgeCutoffDerivMax * β * Real.sqrt (w.1 ^ 2 + w.2 ^ 2) ^ 3
              ∂(ρ₁.prod ρ₂) :=
            integral_mono_ae (hφ_int.sub hP_int').abs (h3_int.const_mul _) hae_bd
        _ = 40000000 * edgeCutoffDerivMax * β *
              ∫ w, Real.sqrt (w.1 ^ 2 + w.2 ^ 2) ^ 3 ∂(ρ₁.prod ρ₂) := integral_const_mul _ _
    simp_rw [hφ_eq, sub_zero]
    have hs1 := hstep (ν (a, b)) (ν (b, a)) (by rw [hν_eq]; exact E.hν_zero (a, b))
      (by rw [hν_eq]; exact E.hν_zero (b, a)) hν₁_bdd hν₂_bdd
    have hs2 := hstep μ₁ μ₂ hμ₁_zero hμ₂_zero hμ₁_bdd hμ₂_bdd
    set P₁ := c₀ + c₂₀ * (∫ s, s ^ 2 ∂(ν (a, b))) / 2 + c₀₂ * (∫ t, t ^ 2 ∂(ν (b, a))) / 2
    set P₂ := c₀ + c₂₀ * (∫ s, s ^ 2 ∂μ₁) / 2 + c₀₂ * (∫ t, t ^ 2 ∂μ₂) / 2
    have hPdiff : |P₁ - P₂| ≤ 1024 * edgeCutoffDerivMax * β * V_diff := by
      have h1 : P₁ - P₂ = c₂₀ * ((∫ s, s ^ 2 ∂(ν (a, b))) - (∫ s, s ^ 2 ∂μ₁)) / 2 +
          c₀₂ * ((∫ t, t ^ 2 ∂(ν (b, a))) - (∫ t, t ^ 2 ∂μ₂)) / 2 := by
        simp only [P₁, P₂]; ring
      rw [h1]
      have htri := abs_add_le (c₂₀ * ((∫ s, s ^ 2 ∂(ν (a, b))) - (∫ s, s ^ 2 ∂μ₁)) / 2)
        (c₀₂ * ((∫ t, t ^ 2 ∂(ν (b, a))) - (∫ t, t ^ 2 ∂μ₂)) / 2)
      rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
        abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at htri
      have ha : |c₂₀| * |∫ s, s ^ 2 ∂(ν (a, b)) - ∫ s, s ^ 2 ∂μ₁| / 2 ≤
          1024 * edgeCutoffDerivMax * β * |∫ s, s ^ 2 ∂(ν (a, b)) - ∫ s, s ^ 2 ∂μ₁| := by
        have := mul_le_mul_of_nonneg_right hc2_bd.1 (abs_nonneg ((∫ s, s ^ 2 ∂(ν (a, b))) -
          (∫ s, s ^ 2 ∂μ₁)))
        linarith
      have hb : |c₀₂| * |∫ t, t ^ 2 ∂(ν (b, a)) - ∫ t, t ^ 2 ∂μ₂| / 2 ≤
          1024 * edgeCutoffDerivMax * β * |∫ t, t ^ 2 ∂(ν (b, a)) - ∫ t, t ^ 2 ∂μ₂| := by
        have := mul_le_mul_of_nonneg_right hc2_bd.2 (abs_nonneg ((∫ t, t ^ 2 ∂(ν (b, a))) -
          (∫ t, t ^ 2 ∂μ₂)))
        linarith
      linarith
    have hsp : (∫ w, φ w ∂((ν (a, b)).prod (ν (b, a)))) - (∫ w, φ w ∂(μ₁.prod μ₂)) =
        (((∫ w, φ w ∂((ν (a, b)).prod (ν (b, a)))) - P₁) -
          ((∫ w, φ w ∂(μ₁.prod μ₂)) - P₂)) + (P₁ - P₂) := by ring
    rw [hsp]
    have ht1 := abs_add_le (((∫ w, φ w ∂((ν (a, b)).prod (ν (b, a)))) - P₁) -
        ((∫ w, φ w ∂(μ₁.prod μ₂)) - P₂)) (P₁ - P₂)
    have ht2 := abs_sub ((∫ w, φ w ∂((ν (a, b)).prod (ν (b, a)))) - P₁)
      ((∫ w, φ w ∂(μ₁.prod μ₂)) - P₂)
    linarith [ht1, ht2, hs1, hs2, hPdiff]

/-- Order-3 off-diagonal pair swap bound (`a < b`) for Case 3 pairs (`a, b ∈ blockVerts E.T`). -/
theorem abs_integral_singleOffDiagSwap_case3_le {N : ℕ} {c₁ c₂ c₃ ε C_B C_M C_v C_4 : ℝ}
    (E : EdgeEnsembleHyp N c₁ c₂ c₃ ε C_B C_M C_v C_4)
    (hB_norm : ‖E.B‖ ≤ 1 / 16)
    {E₁ E₂ η β₀ r₀ β τ : ℝ}
    (hE₁ : |E₁ - 2| ≤ 1 / 200) (hE₂ : |E₂ - 2| ≤ 1 / 200) (hη : 0 < η) (hη_le : η ≤ 1 / 200)
    (hβ_nn : 0 ≤ β) (hβ_le : β ≤ 1) (hβ₀_nn : 0 ≤ β₀) (hβ₀_le : β₀ ≤ 1 / 4) (hr₀_nn : 0 ≤ r₀)
    (hr₀_le : 32 * (Real.sqrt 2 * r₀) ≤ 1 / 4) (hτ_nn : 0 ≤ τ)
    (hτ_le : Real.sqrt 2 * τ ≤ 1 / 16)
    (hβ_im : ∀ Ev ∈ ({E₁, E₂} : Finset ℝ),
      2 * (η + Real.sqrt ‖((Ev : ℂ) + (η : ℂ) * I) - 2‖) + β₀ + 32 * (Real.sqrt 2 * r₀) ≤ β)
    (hβ_off : β₀ + 32 * (Real.sqrt 2 * r₀) + (4 / 3) * ‖E.B‖ ≤ β)
    {a b : Fin N} (hab : a < b)
    (μ₁ μ₂ : Measure ℝ) [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (hμ₁_zero : ∫ s, s ∂μ₁ = 0) (hμ₂_zero : ∫ t, t ∂μ₂ = 0)
    (hν₁_bdd : ∀ᵐ s ∂(E.ν (a, b)), |s| ≤ τ) (hν₂_bdd : ∀ᵐ t ∂(E.ν (b, a)), |t| ≤ τ)
    (hμ₁_bdd : ∀ᵐ s ∂μ₁, |s| ≤ τ) (hμ₂_bdd : ∀ᵐ t ∂μ₂, |t| ≤ τ)
    (hr₀_prob : 1 / 2 ≤ ((E.ν (a, b)).prod (E.ν (b, a))).real
      {w : ℝ × ℝ | |w.1| ≤ r₀ ∧ |w.2| ≤ r₀})
    {Ω : Set (Fin N × Fin N → ℝ)} (hΩ_meas : MeasurableSet Ω)
    (hΩ_loc : ∀ g ∈ Ω, |g (a, b)| ≤ r₀ → |g (b, a)| ≤ r₀ →
      ∀ Ev ∈ ({E₁, E₂} : Finset ℝ),
      ∀ i ∈ ({a, b} : Finset (Fin N)), ∀ j ∈ ({a, b} : Finset (Fin N)),
        ‖E.res g ((Ev : ℂ) + (η : ℂ) * I) i j -
          blockResolvent E.B ((Ev : ℂ) + (η : ℂ) * I) i j‖ ≤ β₀) :
    let F := fun g : Fin N × Fin N → ℝ ↦ gueEdgeCut (smoothedCount (E.mat g) E₁ E₂ η)
    |∫ g, F g ∂(Measure.pi E.ν) -
        ∫ g, F g ∂(Measure.pi (Function.update (Function.update E.ν (a, b) μ₁) (b, a) μ₂))| ≤
      2 * (Measure.pi E.ν).real Ωᶜ +
      1024 * edgeCutoffDerivMax * β *
        (|∫ s, s ^ 2 ∂(E.ν (a, b)) - ∫ s, s ^ 2 ∂μ₁| +
          |∫ t, t ^ 2 ∂(E.ν (b, a)) - ∫ t, t ^ 2 ∂μ₂|) +
      40000000 * edgeCutoffDerivMax * β *
        ((∫ w : ℝ × ℝ, Real.sqrt (w.1 ^ 2 + w.2 ^ 2) ^ 3 ∂((E.ν (a, b)).prod (E.ν (b, a)))) +
          (∫ w : ℝ × ℝ, Real.sqrt (w.1 ^ 2 + w.2 ^ 2) ^ 3 ∂(μ₁.prod μ₂))) :=
  @abs_integral_singleOffDiagSwap_case3_aux N c₁ c₂ c₃ ε C_B C_M C_v C_4 E E.ν E.hν_prob rfl
    hB_norm E₁ E₂ η β₀ r₀ β τ hE₁ hE₂ hη hη_le hβ_nn hβ_le hβ₀_nn hβ₀_le hr₀_nn hr₀_le hτ_nn
    hτ_le hβ_im hβ_off a b hab μ₁ μ₂ _ _ hμ₁_zero hμ₂_zero hν₁_bdd hν₂_bdd hμ₁_bdd hμ₂_bdd
    hr₀_prob Ω hΩ_meas hΩ_loc

/-! ### Section 4: Order-4 Decoupled Off-Diagonal Pair Swap (Cases 1 & 2) -/

private lemma continuous_swapLead_zeroPair {N : ℕ}
    (D : Matrix (Fin N) (Fin N) ℂ) (hD : D.IsHermitian)
    (E₁ E₂ : ℝ) {η : ℝ} (hη : η ≠ 0) (a b : Fin N) (c₁' c₂' : ℂ) :
    Continuous (fun g : Fin N × Fin N → ℝ ↦
      swapLeadRe (hermOfCoord (zeroPair g a b) + D) E₁ E₂ η a b c₁' c₂') ∧
    Continuous (fun g : Fin N × Fin N → ℝ ↦
      swapLeadIm (hermOfCoord (zeroPair g a b) + D) E₁ E₂ η a b c₁' c₂') := by
  have hzp : Continuous (fun g : Fin N × Fin N → ℝ ↦ zeroPair g a b) := by
    rw [continuous_pi_iff]; intro p
    by_cases h1 : p = (a, b)
    · subst h1; simpa using continuous_const
    · by_cases h2 : p = (b, a)
      · subst h2; simpa using continuous_const
      · have heq : (fun g : Fin N × Fin N → ℝ ↦ zeroPair g a b p) = fun g ↦ g p :=
          funext fun g ↦ zeroPair_apply_of_ne g h1 h2
        rw [heq]; exact continuous_apply p
  have hA_cont : Continuous (fun g : Fin N × Fin N → ℝ ↦ hermOfCoord (zeroPair g a b) + D) :=
    ((continuous_hermOfCoord N).comp hzp).add continuous_const
  have hA_herm : ∀ g, (hermOfCoord (zeroPair g a b) + D).IsHermitian :=
    fun g ↦ (isHermitian_hermOfCoord _).add hD
  have hM_cont (p q : Fin N) : Continuous (fun g : Fin N × Fin N → ℝ ↦
      twoMinor (hermOfCoord (zeroPair g a b) + D) p q) :=
    continuous_pi fun i ↦ continuous_pi fun j ↦ by
      have : (fun g : Fin N × Fin N → ℝ ↦ twoMinor (hermOfCoord (zeroPair g a b) + D) p q i j) =
          fun g ↦ (hermOfCoord (zeroPair g a b) + D) i.val j.val :=
        funext fun g ↦ twoMinor_apply _ p q i j
      rw [this]
      exact ((continuous_apply j.val).comp ((continuous_apply i.val).comp hA_cont))
  have hinv_cont (p q : Fin N) (z : ℂ) (hz : z.im ≠ 0) :
      Continuous (fun g : Fin N × Fin N → ℝ ↦
        (twoMinor (hermOfCoord (zeroPair g a b) + D) p q - z • 1)⁻¹) := by
    have hsub : Continuous (fun g : Fin N × Fin N → ℝ ↦
        twoMinor (hermOfCoord (zeroPair g a b) + D) p q - z • 1) :=
      (hM_cont p q).sub continuous_const
    have hne : ∀ g, (twoMinor (hermOfCoord (zeroPair g a b) + D) p q - z • 1).det ≠ 0 :=
      fun g ↦ isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp
        ((isHermitian_twoMinor (hA_herm g) p q).isUnit_sub_smul_one_of_im_ne_zero
          (by simpa using hz)))
    have heq : (fun g : Fin N × Fin N → ℝ ↦
        (twoMinor (hermOfCoord (zeroPair g a b) + D) p q - z • 1)⁻¹) =
        fun g ↦ (twoMinor (hermOfCoord (zeroPair g a b) + D) p q - z • 1).det⁻¹ •
          (twoMinor (hermOfCoord (zeroPair g a b) + D) p q - z • 1).adjugate := by
      funext g; rw [Matrix.inv_def, Ring.inverse_eq_inv']
    rw [heq]; exact ((hsub.matrix_det).inv₀ hne).smul hsub.matrix_adjugate
  have hcsum {ι : Type} [DecidableEq ι] (s : Finset ι) {f : ι → (Fin N × Fin N → ℝ) → ℂ}
      (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun g ↦ ∑ i ∈ s, f i g) := by
    induction s using Finset.induction_on with
    | empty => simp [continuous_const]
    | insert x t hx ih =>
      have heq : (fun g ↦ ∑ i ∈ insert x t, f i g) = fun g ↦ f x g + ∑ i ∈ t, f i g :=
        funext fun g ↦ Finset.sum_insert hx
      rw [heq]
      exact (hf x (Finset.mem_insert_self x t)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
  have hQ_cont (p q : Fin N) (Ev : ℝ) : Continuous (fun g : Fin N × Fin N → ℝ ↦
      swapQuad (hermOfCoord (zeroPair g a b) + D) ((Ev : ℂ) + (η : ℂ) * I) p q) := by
    simp_rw [swapQuad_def]
    refine hcsum Finset.univ fun k _ ↦ hcsum Finset.univ fun l _ ↦ ?_
    have h1 := (continuous_apply k.val).comp ((continuous_apply p).comp hA_cont)
    have h2 := (continuous_apply l).comp ((continuous_apply k).comp
      (hinv_cont p q ((Ev : ℂ) + (η : ℂ) * I) (by simp [hη])))
    have h3 := (continuous_apply q).comp ((continuous_apply l.val).comp hA_cont)
    exact (h1.mul h2).mul h3
  have hsc_cont : Continuous (fun g : Fin N × Fin N → ℝ ↦
      smoothedCount (twoMinor (hermOfCoord (zeroPair g a b) + D) a b) E₁ E₂ η) := by
    have hjoint : Continuous (fun u : (Fin N × Fin N → ℝ) × ℝ ↦
        (((twoMinor (hermOfCoord (zeroPair u.1 a b) + D) a b -
          ((u.2 : ℂ) + (η : ℂ) * I) • 1)⁻¹).trace).im) := by
      have hsub : Continuous (fun u : (Fin N × Fin N → ℝ) × ℝ ↦
          twoMinor (hermOfCoord (zeroPair u.1 a b) + D) a b - ((u.2 : ℂ) + (η : ℂ) * I) • 1) :=
        ((hM_cont a b).comp continuous_fst).sub
          (((Complex.continuous_ofReal.comp continuous_snd).add continuous_const).smul
            continuous_const)
      have hne : ∀ u : (Fin N × Fin N → ℝ) × ℝ,
          (twoMinor (hermOfCoord (zeroPair u.1 a b) + D) a b -
            ((u.2 : ℂ) + (η : ℂ) * I) • 1).det ≠ 0 := fun u ↦
        isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp
          ((isHermitian_twoMinor (hA_herm u.1) a b).isUnit_sub_smul_one_of_im_ne_zero
            (by simp [hη])))
      have hinv : Continuous (fun u : (Fin N × Fin N → ℝ) × ℝ ↦
          (twoMinor (hermOfCoord (zeroPair u.1 a b) + D) a b -
            ((u.2 : ℂ) + (η : ℂ) * I) • 1)⁻¹) := by
        have heq : (fun u : (Fin N × Fin N → ℝ) × ℝ ↦
            (twoMinor (hermOfCoord (zeroPair u.1 a b) + D) a b -
              ((u.2 : ℂ) + (η : ℂ) * I) • 1)⁻¹) =
            fun u ↦ (twoMinor (hermOfCoord (zeroPair u.1 a b) + D) a b -
                ((u.2 : ℂ) + (η : ℂ) * I) • 1).det⁻¹ •
              (twoMinor (hermOfCoord (zeroPair u.1 a b) + D) a b -
                ((u.2 : ℂ) + (η : ℂ) * I) • 1).adjugate := by
          funext u; rw [Matrix.inv_def, Ring.inverse_eq_inv']
        rw [heq]; exact ((hsub.matrix_det).inv₀ hne).smul hsub.matrix_adjugate
      exact Complex.continuous_im.comp hinv.matrix_trace
    simp_rw [smoothedCount_def]
    exact continuous_const.mul
      (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hjoint E₁ E₂)
  have hderiv_cont : Continuous (fun g : Fin N × Fin N → ℝ ↦
      deriv gueEdgeCut (smoothedCount (twoMinor (hermOfCoord (zeroPair g a b) + D) a b)
        E₁ E₂ η)) :=
    (contDiff_gueEdgeCut.continuous_deriv (by simp)).comp hsc_cont
  refine ⟨?_, ?_⟩
  · simp_rw [swapLeadRe_def]
    refine (continuous_const.mul hderiv_cont).mul ?_
    exact (Complex.continuous_im.comp (continuous_const.mul ((hQ_cont b a E₂).add
      (hQ_cont a b E₂)))).sub
      (Complex.continuous_im.comp (continuous_const.mul ((hQ_cont b a E₁).add (hQ_cont a b E₁))))
  · simp_rw [swapLeadIm_def]
    refine (continuous_const.mul hderiv_cont).mul ?_
    exact (Complex.continuous_im.comp (continuous_const.mul ((hQ_cont b a E₂).sub
      (hQ_cont a b E₂)))).sub
      (Complex.continuous_im.comp (continuous_const.mul ((hQ_cont b a E₁).sub (hQ_cont a b E₁))))

private lemma abs_integral_singleOffDiagSwap_decoupled_aux {N : ℕ}
    {c₁ c₂ c₃ ε C_B C_M C_v C_4 : ℝ}
    (E : EdgeEnsembleHyp N c₁ c₂ c₃ ε C_B C_M C_v C_4)
    (ν : Fin N × Fin N → Measure ℝ) [∀ p, IsProbabilityMeasure (ν p)] (hν_eq : ν = E.ν)
    (hB_norm : ‖E.B‖ ≤ 1 / 16)
    {E₁ E₂ η β₀ r₀ β τ M_A : ℝ}
    (hE₁ : |E₁ - 2| ≤ 1 / 200) (hE₂ : |E₂ - 2| ≤ 1 / 200) (hη : 0 < η) (hη_le : η ≤ 1 / 200)
    (hβ_nn : 0 ≤ β) (hβ16 : β ≤ 1 / 16) (hβ₀_nn : 0 ≤ β₀) (hβ₀_le : β₀ ≤ 1 / 4) (hr₀_nn : 0 ≤ r₀)
    (hr₀_le : 32 * (Real.sqrt 2 * r₀) ≤ 1 / 4) (hτ_nn : 0 ≤ τ)
    (hτ_le : Real.sqrt 2 * τ ≤ 1 / 16)
    (hβ_im : ∀ Ev ∈ ({E₁, E₂} : Finset ℝ),
      2 * (η + Real.sqrt ‖((Ev : ℂ) + (η : ℂ) * I) - 2‖) + β₀ + 32 * (Real.sqrt 2 * r₀) ≤ β)
    {a b : Fin N} (hab : a < b) (hnot : ¬ twoStepAdj E.T a b)
    (μ₁ μ₂ : Measure ℝ) [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (hμ₁_zero : ∫ s, s ∂μ₁ = 0) (hμ₂_zero : ∫ t, t ∂μ₂ = 0)
    (hν₁_bdd : ∀ᵐ s ∂(ν (a, b)), |s| ≤ τ) (hν₂_bdd : ∀ᵐ t ∂(ν (b, a)), |t| ≤ τ)
    (hμ₁_bdd : ∀ᵐ s ∂μ₁, |s| ≤ τ) (hμ₂_bdd : ∀ᵐ t ∂μ₂, |t| ≤ τ)
    (hr₀_prob : 1 / 2 ≤ ((ν (a, b)).prod (ν (b, a))).real {w : ℝ × ℝ | |w.1| ≤ r₀ ∧ |w.2| ≤ r₀})
    (hMA_nn : 0 ≤ M_A)
    (hMA_ae : ∀ᵐ g ∂(Measure.pi ν), ∀ i j : Fin N, ‖E.mat (zeroPair g a b) i j‖ ≤ M_A)
    {Ω : Set (Fin N × Fin N → ℝ)} (hΩ_meas : MeasurableSet Ω)
    (hΩ_loc : ∀ g ∈ Ω, |g (a, b)| ≤ r₀ → |g (b, a)| ≤ r₀ →
      ∀ Ev ∈ ({E₁, E₂} : Finset ℝ),
      ∀ i ∈ ({a, b} : Finset (Fin N)), ∀ j ∈ ({a, b} : Finset (Fin N)),
        ‖E.res g ((Ev : ℂ) + (η : ℂ) * I) i j -
          blockResolvent E.B ((Ev : ℂ) + (η : ℂ) * I) i j‖ ≤ β₀) :
    let F := fun g : Fin N × Fin N → ℝ ↦ gueEdgeCut (smoothedCount (E.mat g) E₁ E₂ η)
    let m₃₁ : ℝ := (∫ s, s ^ 3 ∂(ν (a, b))) - (∫ s, s ^ 3 ∂μ₁)
    let m₃₂ : ℝ := (∫ t, t ^ 3 ∂(ν (b, a))) - (∫ t, t ^ 3 ∂μ₂)
    let R_a : ℝ := Real.sqrt (∑ k : {x : Fin N // x ≠ a ∧ x ≠ b}, ‖(E.B + E.M₂) k.val a‖ ^ 2)
    let R_b : ℝ := Real.sqrt (∑ l : {x : Fin N // x ≠ a ∧ x ≠ b}, ‖(E.B + E.M₂) l.val b‖ ^ 2)
    let L_max : ℝ := (|m₃₁| + |m₃₂|) * (12 * edgeCutoffDerivMax * ((N : ℝ) * M_A ^ 2 / η))
    |∫ g, F g ∂(Measure.pi ν) -
        ∫ g, F g ∂(Measure.pi (Function.update (Function.update ν (a, b) μ₁) (b, a) μ₂))| ≤
      (|m₃₁| + |m₃₂|) * (12 * edgeCutoffDerivMax * (R_a * R_b / η)) +
      1024 * edgeCutoffDerivMax * β *
        (|∫ s, s ^ 2 ∂(ν (a, b)) - ∫ s, s ^ 2 ∂μ₁| +
          |∫ t, t ^ 2 ∂(ν (b, a)) - ∫ t, t ^ 2 ∂μ₂|) +
      (40000 * edgeCutoffDerivMax * β ^ 2 + 12 * edgeCutoffDerivMax * ‖E.M₂ a b‖) *
        ((∫ w : ℝ × ℝ, Real.sqrt (w.1 ^ 2 + w.2 ^ 2) ^ 3 ∂((ν (a, b)).prod (ν (b, a)))) +
          (∫ w : ℝ × ℝ, Real.sqrt (w.1 ^ 2 + w.2 ^ 2) ^ 3 ∂(μ₁.prod μ₂))) +
      500000000 * edgeCutoffDerivMax * β *
        ((∫ w : ℝ × ℝ, (w.1 ^ 2 + w.2 ^ 2) ^ 2 ∂((ν (a, b)).prod (ν (b, a)))) +
          (∫ w : ℝ × ℝ, (w.1 ^ 2 + w.2 ^ 2) ^ 2 ∂(μ₁.prod μ₂))) +
      2 * (1 + L_max) * (Measure.pi ν).real Ωᶜ := by
  intro F m₃₁ m₃₂ R_a R_b L_max
  have hβ_le : β ≤ 1 := hβ16.trans (by norm_num)
  have hβ_b0 : β₀ + 32 * (Real.sqrt 2 * r₀) ≤ β := by
    have h1 := hβ_im E₁ (by simp)
    have hnn : 0 ≤ 2 * (η + Real.sqrt ‖((E₁ : ℂ) + (η : ℂ) * I) - 2‖) := by positivity
    linarith
  set d₁ : Fin N → ℂ := fun i ↦ blockResolvent E.B ((E₁ : ℂ) + (η : ℂ) * I) i i
  set d₂ : Fin N → ℂ := fun i ↦ blockResolvent E.B ((E₂ : ℂ) + (η : ℂ) * I) i i
  set c₁' : ℂ := (d₁ a * d₁ b) ^ 2
  set c₂' : ℂ := (d₂ a * d₂ b) ^ 2
  have hd_bd (i : Fin N) :
      ((d₁ i).re ≤ -(3 / 4 : ℝ) ∧ (d₂ i).re ≤ -(3 / 4 : ℝ)) ∧
      (‖d₁ i‖ ≤ 3 / 2 ∧ ‖d₂ i‖ ≤ 3 / 2) := by
    have hgap_of : ∀ Ev : ℝ, |Ev - 2| ≤ 1 / 200 →
        ‖E.B‖ + ‖((Ev : ℂ) + (η : ℂ) * I) - 2‖ +
          Real.sqrt ‖((Ev : ℂ) + (η : ℂ) * I) - 2‖ ≤ 1 - 4 / 5 := by
      intro Ev hEv
      have hz2 : ‖((Ev : ℂ) + (η : ℂ) * I) - 2‖ ≤ 1 / 100 := by
        have h1 := Complex.norm_le_abs_re_add_abs_im (((Ev : ℂ) + (η : ℂ) * I) - 2)
        have hre2 : (((Ev : ℂ) + (η : ℂ) * I) - 2).re = Ev - 2 := by simp
        have him2 : (((Ev : ℂ) + (η : ℂ) * I) - 2).im = η := by simp
        rw [hre2, him2, abs_of_pos hη] at h1
        linarith
      have hsqrt : Real.sqrt ‖((Ev : ℂ) + (η : ℂ) * I) - 2‖ ≤ 1 / 10 := by
        calc Real.sqrt ‖((Ev : ℂ) + (η : ℂ) * I) - 2‖ ≤ Real.sqrt (1 / 100 : ℝ) :=
              Real.sqrt_le_sqrt hz2
          _ = 1 / 10 := by
              rw [show (1 / 100 : ℝ) = (1 / 10) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      linarith
    have h1 := blockResolvent_diag_bounds E.hB_herm (z := (E₁ : ℂ) + (η : ℂ) * I)
      (by simpa using hη) (δ := 4 / 5) (by norm_num) (hgap_of E₁ hE₁) i
    have h2 := blockResolvent_diag_bounds E.hB_herm (z := (E₂ : ℂ) + (η : ℂ) * I)
      (by simpa using hη) (δ := 4 / 5) (by norm_num) (hgap_of E₂ hE₂) i
    exact ⟨⟨h1.1.trans (by norm_num), h2.1.trans (by norm_num)⟩,
      ⟨h1.2.2.2.trans (by norm_num), h2.2.2.2.trans (by norm_num)⟩⟩
  have hc_sum_le : ‖c₁'‖ + ‖c₂'‖ ≤ 12 := by
    have h1 : ‖c₁'‖ ≤ (3 / 2 : ℝ) ^ 4 := by
      simp only [c₁', norm_pow, norm_mul]
      have ha := (hd_bd a).2.1
      have hb := (hd_bd b).2.1
      have hmul : ‖d₁ a‖ * ‖d₁ b‖ ≤ (3 / 2 : ℝ) * (3 / 2 : ℝ) :=
        mul_le_mul ha hb (norm_nonneg _) (by norm_num)
      calc (‖d₁ a‖ * ‖d₁ b‖) ^ 2 ≤ ((3 / 2 : ℝ) * (3 / 2 : ℝ)) ^ 2 :=
            pow_le_pow_left₀ (by positivity) hmul 2
        _ = (3 / 2 : ℝ) ^ 4 := by ring
    have h2 : ‖c₂'‖ ≤ (3 / 2 : ℝ) ^ 4 := by
      simp only [c₂', norm_pow, norm_mul]
      have ha := (hd_bd a).2.2
      have hb := (hd_bd b).2.2
      have hmul : ‖d₂ a‖ * ‖d₂ b‖ ≤ (3 / 2 : ℝ) * (3 / 2 : ℝ) :=
        mul_le_mul ha hb (norm_nonneg _) (by norm_num)
      calc (‖d₂ a‖ * ‖d₂ b‖) ^ 2 ≤ ((3 / 2 : ℝ) * (3 / 2 : ℝ)) ^ 2 :=
            pow_le_pow_left₀ (by positivity) hmul 2
        _ = (3 / 2 : ℝ) ^ 4 := by ring
    linarith [show (3 / 2 : ℝ) ^ 4 ≤ 6 by norm_num]
  set V_diff : ℝ := |∫ s, s ^ 2 ∂(ν (a, b)) - ∫ s, s ^ 2 ∂μ₁| +
    |∫ t, t ^ 2 ∂(ν (b, a)) - ∫ t, t ^ 2 ∂μ₂|
  set I₃ : ℝ := (∫ w : ℝ × ℝ, Real.sqrt (w.1 ^ 2 + w.2 ^ 2) ^ 3 ∂((ν (a, b)).prod (ν (b, a)))) +
    (∫ w : ℝ × ℝ, Real.sqrt (w.1 ^ 2 + w.2 ^ 2) ^ 3 ∂(μ₁.prod μ₂))
  set I₄ : ℝ := (∫ w : ℝ × ℝ, (w.1 ^ 2 + w.2 ^ 2) ^ 2 ∂((ν (a, b)).prod (ν (b, a)))) +
    (∫ w : ℝ × ℝ, (w.1 ^ 2 + w.2 ^ 2) ^ 2 ∂(μ₁.prod μ₂))
  set R_good : ℝ := 1024 * edgeCutoffDerivMax * β * V_diff +
    (40000 * edgeCutoffDerivMax * β ^ 2 + 12 * edgeCutoffDerivMax * ‖E.M₂ a b‖) * I₃ +
    500000000 * edgeCutoffDerivMax * β * I₄
  have hR_nn : 0 ≤ R_good := by
    have hM := edgeCutoffDerivMax_pos.le
    have hV : 0 ≤ V_diff := add_nonneg (abs_nonneg _) (abs_nonneg _)
    have hI₃ : 0 ≤ I₃ := add_nonneg
      (integral_nonneg fun w ↦ pow_nonneg (Real.sqrt_nonneg _) 3)
      (integral_nonneg fun w ↦ pow_nonneg (Real.sqrt_nonneg _) 3)
    have hI₄ : 0 ≤ I₄ := add_nonneg (integral_nonneg fun w ↦ sq_nonneg _)
      (integral_nonneg fun w ↦ sq_nonneg _)
    positivity
  have hL_max_nn : 0 ≤ L_max := by
    have hM := edgeCutoffDerivMax_pos.le
    positivity
  have hD_herm : (E.B + E.M₂).IsHermitian := E.hB_herm.add E.hM₂_herm
  set L : (Fin N × Fin N → ℝ) → ℝ := fun g ↦
    m₃₁ * swapLeadRe (E.mat (zeroPair g a b)) E₁ E₂ η a b c₁' c₂' +
    m₃₂ * swapLeadIm (E.mat (zeroPair g a b)) E₁ E₂ η a b c₁' c₂'
  have hL_cont : Continuous L := by
    have hc := continuous_swapLead_zeroPair (E.B + E.M₂) hD_herm E₁ E₂ hη.ne' a b c₁' c₂'
    have heq : L = fun g ↦
        m₃₁ * swapLeadRe (hermOfCoord (zeroPair g a b) + (E.B + E.M₂)) E₁ E₂ η a b c₁' c₂' +
        m₃₂ * swapLeadIm (hermOfCoord (zeroPair g a b) + (E.B + E.M₂)) E₁ E₂ η a b c₁' c₂' := by
      funext g; simp only [L, EdgeEnsembleHyp.mat_def]
    rw [heq]; exact (continuous_const.mul hc.1).add (continuous_const.mul hc.2)
  have hL_bd : ∀ᵐ g ∂(Measure.pi ν), |L g| ≤ L_max := by
    filter_upwards [hMA_ae] with g hg
    have hbd := abs_swapLead_le_of_entry_bound (E.isHermitian_mat (zeroPair g a b)) E₁ E₂ hη
      a b c₁' c₂' hMA_nn hg
    have hB_le : edgeCutoffDerivMax * (‖c₁'‖ + ‖c₂'‖) * ((N : ℝ) * M_A ^ 2 / η) ≤
        12 * edgeCutoffDerivMax * ((N : ℝ) * M_A ^ 2 / η) := by
      have hM := edgeCutoffDerivMax_pos.le
      have hfac : 0 ≤ (N : ℝ) * M_A ^ 2 / η := by positivity
      calc edgeCutoffDerivMax * (‖c₁'‖ + ‖c₂'‖) * ((N : ℝ) * M_A ^ 2 / η)
          ≤ edgeCutoffDerivMax * 12 * ((N : ℝ) * M_A ^ 2 / η) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc_sum_le hM) hfac
        _ = 12 * edgeCutoffDerivMax * ((N : ℝ) * M_A ^ 2 / η) := by ring
    have hre : |swapLeadRe (E.mat (zeroPair g a b)) E₁ E₂ η a b c₁' c₂'| ≤
        12 * edgeCutoffDerivMax * ((N : ℝ) * M_A ^ 2 / η) := by
      have := hbd.1; simp only [Fintype.card_fin] at this; exact this.trans hB_le
    have him : |swapLeadIm (E.mat (zeroPair g a b)) E₁ E₂ η a b c₁' c₂'| ≤
        12 * edgeCutoffDerivMax * ((N : ℝ) * M_A ^ 2 / η) := by
      have := hbd.2; simp only [Fintype.card_fin] at this; exact this.trans hB_le
    calc |L g| ≤ |m₃₁ * swapLeadRe (E.mat (zeroPair g a b)) E₁ E₂ η a b c₁' c₂'| +
            |m₃₂ * swapLeadIm (E.mat (zeroPair g a b)) E₁ E₂ η a b c₁' c₂'| := abs_add_le _ _
      _ = |m₃₁| * |swapLeadRe (E.mat (zeroPair g a b)) E₁ E₂ η a b c₁' c₂'| +
            |m₃₂| * |swapLeadIm (E.mat (zeroPair g a b)) E₁ E₂ η a b c₁' c₂'| := by
          rw [abs_mul, abs_mul]
      _ ≤ |m₃₁| * (12 * edgeCutoffDerivMax * ((N : ℝ) * M_A ^ 2 / η)) +
            |m₃₂| * (12 * edgeCutoffDerivMax * ((N : ℝ) * M_A ^ 2 / η)) :=
          add_le_add (mul_le_mul_of_nonneg_left hre (abs_nonneg _))
            (mul_le_mul_of_nonneg_left him (abs_nonneg _))
      _ = L_max := by simp only [L_max]; ring
  have hL_int : Integrable L (Measure.pi ν) :=
    Integrable.of_bound hL_cont.aestronglyMeasurable L_max
      (by filter_upwards [hL_bd] with g hg; simpa [Real.norm_eq_abs] using hg)
  have hL_int_bound : |∫ g, L g ∂(Measure.pi ν)| ≤
      (|m₃₁| + |m₃₂|) * (12 * edgeCutoffDerivMax * (R_a * R_b / η)) := by
    have hLead := abs_integral_swapLead_le E hab.ne E₁ E₂ hη c₁' c₂'
    have hre_int : Integrable (fun g ↦ swapLeadRe (E.mat (zeroPair g a b)) E₁ E₂ η a b c₁' c₂')
        (Measure.pi ν) := by
      have hc := (continuous_swapLead_zeroPair (E.B + E.M₂) hD_herm E₁ E₂ hη.ne' a b c₁' c₂').1
      have hcont : Continuous
          (fun g ↦ swapLeadRe (E.mat (zeroPair g a b)) E₁ E₂ η a b c₁' c₂') := by
        simpa only [EdgeEnsembleHyp.mat_def] using hc
      refine Integrable.of_bound hcont.aestronglyMeasurable
        (12 * edgeCutoffDerivMax * ((N : ℝ) * M_A ^ 2 / η)) ?_
      filter_upwards [hMA_ae] with g hg
      have hbd := (abs_swapLead_le_of_entry_bound (E.isHermitian_mat (zeroPair g a b)) E₁ E₂ hη
        a b c₁' c₂' hMA_nn hg).1
      simp only [Fintype.card_fin] at hbd
      rw [Real.norm_eq_abs]
      have hM := edgeCutoffDerivMax_pos.le
      have hfac : 0 ≤ (N : ℝ) * M_A ^ 2 / η := by positivity
      exact hbd.trans (by
        calc edgeCutoffDerivMax * (‖c₁'‖ + ‖c₂'‖) * ((N : ℝ) * M_A ^ 2 / η)
            ≤ edgeCutoffDerivMax * 12 * ((N : ℝ) * M_A ^ 2 / η) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc_sum_le hM) hfac
          _ = 12 * edgeCutoffDerivMax * ((N : ℝ) * M_A ^ 2 / η) := by ring)
    have him_int : Integrable (fun g ↦ swapLeadIm (E.mat (zeroPair g a b)) E₁ E₂ η a b c₁' c₂')
        (Measure.pi ν) := by
      have hc := (continuous_swapLead_zeroPair (E.B + E.M₂) hD_herm E₁ E₂ hη.ne' a b c₁' c₂').2
      have hcont : Continuous
          (fun g ↦ swapLeadIm (E.mat (zeroPair g a b)) E₁ E₂ η a b c₁' c₂') := by
        simpa only [EdgeEnsembleHyp.mat_def] using hc
      refine Integrable.of_bound hcont.aestronglyMeasurable
        (12 * edgeCutoffDerivMax * ((N : ℝ) * M_A ^ 2 / η)) ?_
      filter_upwards [hMA_ae] with g hg
      have hbd := (abs_swapLead_le_of_entry_bound (E.isHermitian_mat (zeroPair g a b)) E₁ E₂ hη
        a b c₁' c₂' hMA_nn hg).2
      simp only [Fintype.card_fin] at hbd
      rw [Real.norm_eq_abs]
      have hM := edgeCutoffDerivMax_pos.le
      have hfac : 0 ≤ (N : ℝ) * M_A ^ 2 / η := by positivity
      exact hbd.trans (by
        calc edgeCutoffDerivMax * (‖c₁'‖ + ‖c₂'‖) * ((N : ℝ) * M_A ^ 2 / η)
            ≤ edgeCutoffDerivMax * 12 * ((N : ℝ) * M_A ^ 2 / η) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc_sum_le hM) hfac
          _ = 12 * edgeCutoffDerivMax * ((N : ℝ) * M_A ^ 2 / η) := by ring)
    have hsplit : ∫ g, L g ∂(Measure.pi ν) =
        m₃₁ * (∫ g, swapLeadRe (E.mat (zeroPair g a b)) E₁ E₂ η a b c₁' c₂' ∂(Measure.pi ν)) +
        m₃₂ * (∫ g, swapLeadIm (E.mat (zeroPair g a b)) E₁ E₂ η a b c₁' c₂' ∂(Measure.pi ν)) := by
      simp only [L]
      rw [integral_add (hre_int.const_mul m₃₁) (him_int.const_mul m₃₂), integral_const_mul,
        integral_const_mul]
    have hR_fac : edgeCutoffDerivMax * (‖c₁'‖ + ‖c₂'‖) * (R_a * R_b / η) ≤
        12 * edgeCutoffDerivMax * (R_a * R_b / η) := by
      have hM := edgeCutoffDerivMax_pos.le
      have hRa : 0 ≤ R_a := Real.sqrt_nonneg _
      have hRb : 0 ≤ R_b := Real.sqrt_nonneg _
      have hfac : 0 ≤ R_a * R_b / η := by positivity
      calc edgeCutoffDerivMax * (‖c₁'‖ + ‖c₂'‖) * (R_a * R_b / η)
          ≤ edgeCutoffDerivMax * 12 * (R_a * R_b / η) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc_sum_le hM) hfac
        _ = 12 * edgeCutoffDerivMax * (R_a * R_b / η) := by ring
    have h1 : |∫ g, swapLeadRe (E.mat (zeroPair g a b)) E₁ E₂ η a b c₁' c₂' ∂(Measure.pi ν)| ≤
        12 * edgeCutoffDerivMax * (R_a * R_b / η) := by
      rw [hν_eq, ← EdgeEnsembleHyp.piMeas_def]; exact hLead.1.trans hR_fac
    have h2 : |∫ g, swapLeadIm (E.mat (zeroPair g a b)) E₁ E₂ η a b c₁' c₂' ∂(Measure.pi ν)| ≤
        12 * edgeCutoffDerivMax * (R_a * R_b / η) := by
      rw [hν_eq, ← EdgeEnsembleHyp.piMeas_def]; exact hLead.2.trans hR_fac
    rw [hsplit]
    calc |m₃₁ * (∫ g, swapLeadRe (E.mat (zeroPair g a b)) E₁ E₂ η a b c₁' c₂' ∂(Measure.pi ν)) +
          m₃₂ * (∫ g, swapLeadIm (E.mat (zeroPair g a b)) E₁ E₂ η a b c₁' c₂' ∂(Measure.pi ν))|
        ≤ |m₃₁| * |∫ g, swapLeadRe (E.mat (zeroPair g a b)) E₁ E₂ η a b c₁' c₂' ∂(Measure.pi ν)| +
          |m₃₂| * |∫ g, swapLeadIm (E.mat (zeroPair g a b)) E₁ E₂ η a b c₁' c₂'
            ∂(Measure.pi ν)| := by
          simpa [abs_mul] using abs_add_le
            (m₃₁ * ∫ g, swapLeadRe (E.mat (zeroPair g a b)) E₁ E₂ η a b c₁' c₂' ∂(Measure.pi ν))
            (m₃₂ * ∫ g, swapLeadIm (E.mat (zeroPair g a b)) E₁ E₂ η a b c₁' c₂' ∂(Measure.pi ν))
      _ ≤ |m₃₁| * (12 * edgeCutoffDerivMax * (R_a * R_b / η)) +
          |m₃₂| * (12 * edgeCutoffDerivMax * (R_a * R_b / η)) :=
          add_le_add (mul_le_mul_of_nonneg_left h1 (abs_nonneg _))
            (mul_le_mul_of_nonneg_left h2 (abs_nonneg _))
      _ = _ := by ring
  have hF_eq : F = fun g ↦ gueEdgeCut (smoothedCount (hermOfCoord g + (E.B + E.M₂)) E₁ E₂ η) := by
    funext g; simp only [F, EdgeEnsembleHyp.mat_def]
  have hskel := abs_integral_pairSwap_skeleton ν (E.B + E.M₂) hD_herm E₁ E₂ hη.ne' hab μ₁ μ₂
    hr₀_prob hΩ_meas L hL_int hL_max_nn hR_nn hL_bd ?_
  · rw [hF_eq]; linarith [hskel, hL_int_bound]
  · intro g hg
    obtain ⟨s_w, t_w, hs_w, ht_w, hgw⟩ := exists_mem_of_mem_goodRest2 hg
    have hgw_ab : |Function.update (Function.update g (a, b) s_w) (b, a) t_w (a, b)| ≤ r₀ := by
      rwa [Function.update_of_ne (fun h ↦ hab.ne (Prod.mk.inj h).1), Function.update_self]
    have hgw_ba : |Function.update (Function.update g (a, b) s_w) (b, a) t_w (b, a)| ≤ r₀ := by
      rwa [Function.update_self]
    obtain ⟨hG0_cl, hG0_norm, hG0_im_raw, _, hG0_off_sharp⟩ := resolvent_bounds_of_witness2 E
      hB_norm hE₁ hE₂ hη hη_le hβ₀_nn hβ₀_le hr₀_nn hr₀_le hab hs_w ht_w
      (hΩ_loc _ hgw hgw_ab hgw_ba)
    set A₀ := E.mat (zeroPair g a b)
    have hA₀_herm : A₀.IsHermitian := E.isHermitian_mat _
    have hA₀_ab : A₀ a b = E.M₂ a b := by
      simp only [A₀, EdgeEnsembleHyp.mat_def, Matrix.add_apply, hermOfCoord_zeroPair_apply,
        E.b_eq_zero_of_not_twoStepAdj hnot]
      simp
    have hG0_im : ∀ Ev ∈ ({E₁, E₂} : Finset ℝ), ∀ i ∈ ({a, b} : Finset (Fin N)),
        |((A₀ - ((Ev : ℂ) + (η : ℂ) * I) • 1)⁻¹ i i).im| ≤ β :=
      fun Ev hEv i hi ↦ (hG0_im_raw Ev hEv i hi).trans (hβ_im Ev hEv)
    have hG0_off_pair : ∀ Ev ∈ ({E₁, E₂} : Finset ℝ),
        ‖(A₀ - ((Ev : ℂ) + (η : ℂ) * I) • 1)⁻¹ a b‖ ≤ β ∧
        ‖(A₀ - ((Ev : ℂ) + (η : ℂ) * I) • 1)⁻¹ b a‖ ≤ β := fun Ev hEv ↦
      ⟨(hG0_off_sharp hnot Ev hEv).1.trans hβ_b0, (hG0_off_sharp hnot Ev hEv).2.trans hβ_b0⟩
    have hG0_off : ∀ Ev ∈ ({E₁, E₂} : Finset ℝ),
        ∀ i ∈ ({a, b} : Finset (Fin N)), ∀ j ∈ ({a, b} : Finset (Fin N)), i ≠ j →
          ‖(A₀ - ((Ev : ℂ) + (η : ℂ) * I) • 1)⁻¹ i j‖ ≤ β := by
      intro Ev hEv i hi j hj hij
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi hj
      rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
      · exact absurd rfl hij
      · exact (hG0_off_pair Ev hEv).1
      · exact (hG0_off_pair Ev hEv).2
      · exact absurd rfl hij
    have hG0_diag : ∀ i ∈ ({a, b} : Finset (Fin N)),
        ‖(A₀ - ((E₁ : ℂ) + (η : ℂ) * I) • 1)⁻¹ i i - d₁ i‖ ≤ β ∧
        ‖(A₀ - ((E₂ : ℂ) + (η : ℂ) * I) • 1)⁻¹ i i - d₂ i‖ ≤ β := fun i hi ↦
      ⟨(hG0_cl E₁ (by simp) i hi i hi).trans hβ_b0, (hG0_cl E₂ (by simp) i hi i hi).trans hβ_b0⟩
    have hc2_bd := abs_swapCoeff20_and_02_le hA₀_herm hab.ne E₁ E₂ hη.ne' hβ_nn hβ_le
      hG0_norm hG0_im hG0_off
    have hφ_eq := edgeCutoff_smoothedCount_update_pair_eq E E₁ E₂ η g hab
    set φ : ℝ × ℝ → ℝ := fun w ↦
      gueEdgeCut (smoothedCount (A₀ + complexElementary a b w.1 w.2) E₁ E₂ η)
    set c₀ := gueEdgeCut (smoothedCount A₀ E₁ E₂ η)
    set c₂₀ := swapCoeff20 A₀ E₁ E₂ η a b
    set c₀₂ := swapCoeff02 A₀ E₁ E₂ η a b
    set lRe := swapLeadRe A₀ E₁ E₂ η a b c₁' c₂'
    set lIm := swapLeadIm A₀ E₁ E₂ η a b c₁' c₂'
    have hstep (ρ₁ ρ₂ : Measure ℝ) [IsProbabilityMeasure ρ₁] [IsProbabilityMeasure ρ₂]
        (hz1 : ∫ s, s ∂ρ₁ = 0) (hz2 : ∫ t, t ∂ρ₂ = 0)
        (hb1 : ∀ᵐ s ∂ρ₁, |s| ≤ τ) (hb2 : ∀ᵐ t ∂ρ₂, |t| ≤ τ) :
        |(∫ w : ℝ × ℝ, φ w ∂(ρ₁.prod ρ₂)) -
          (c₀ + c₂₀ * (∫ s, s ^ 2 ∂ρ₁) / 2 + c₀₂ * (∫ t, t ^ 2 ∂ρ₂) / 2 +
            (∫ s, s ^ 3 ∂ρ₁) * lRe + (∫ t, t ^ 3 ∂ρ₂) * lIm)| ≤
          (40000 * edgeCutoffDerivMax * β ^ 2 + 12 * edgeCutoffDerivMax * ‖E.M₂ a b‖) *
            (∫ w : ℝ × ℝ, Real.sqrt (w.1 ^ 2 + w.2 ^ 2) ^ 3 ∂(ρ₁.prod ρ₂)) +
          500000000 * edgeCutoffDerivMax * β *
            (∫ w : ℝ × ℝ, (w.1 ^ 2 + w.2 ^ 2) ^ 2 ∂(ρ₁.prod ρ₂)) := by
      have hφ_int : Integrable φ (ρ₁.prod ρ₂) := by
        simpa only [φ, A₀, EdgeEnsembleHyp.mat_def] using
          integrable_edgeCutoff_pair (E.B + E.M₂) hD_herm E₁ E₂ hη.ne' g hab ρ₁ ρ₂
      obtain ⟨hP_int, hP_eq⟩ := integrable_and_integral_bivariate_cubic hτ_nn hb1 hb2 hz1 hz2
        c₀ (swapCoeff10 A₀ E₁ E₂ η a b) (swapCoeff01 A₀ E₁ E₂ η a b)
        c₂₀ c₀₂ (swapCoeff11 A₀ E₁ E₂ η a b) lRe lIm
      set P : ℝ × ℝ → ℝ := fun w ↦
        c₀ + swapCoeff10 A₀ E₁ E₂ η a b * w.1 + swapCoeff01 A₀ E₁ E₂ η a b * w.2 +
          c₂₀ * w.1 ^ 2 / 2 + c₀₂ * w.2 ^ 2 / 2 +
          swapCoeff11 A₀ E₁ E₂ η a b * (w.1 * w.2) / 2 +
          (w.1 ^ 2 + w.2 ^ 2) * w.1 * lRe + (w.1 ^ 2 + w.2 ^ 2) * w.2 * lIm
      have h3_int := integrable_sqrt_sq_add_sq_cube hτ_nn hb1 hb2
      have h4_int := integrable_sq_add_sq_sq hτ_nn hb1 hb2
      set K₃ : ℝ := 40000 * edgeCutoffDerivMax * β ^ 2 + 12 * edgeCutoffDerivMax * ‖E.M₂ a b‖
      set K₄ : ℝ := 500000000 * edgeCutoffDerivMax * β
      have hrhs_int : Integrable (fun w : ℝ × ℝ ↦
          K₃ * Real.sqrt (w.1 ^ 2 + w.2 ^ 2) ^ 3 + K₄ * (w.1 ^ 2 + w.2 ^ 2) ^ 2)
          (ρ₁.prod ρ₂) := (h3_int.const_mul K₃).add (h4_int.const_mul K₄)
      have hae_bd : ∀ᵐ w : ℝ × ℝ ∂(ρ₁.prod ρ₂),
          |φ w - P w| ≤ K₃ * Real.sqrt (w.1 ^ 2 + w.2 ^ 2) ^ 3 + K₄ * (w.1 ^ 2 + w.2 ^ 2) ^ 2 := by
        filter_upwards [ae_sqrt_sq_add_sq_le hτ_nn hb1 hb2] with w hw
        have ht4 := abs_taylor4_complexElementary_sub_leading_le hA₀_herm hab.ne E₁ E₂ hη hβ_nn
          hβ16 d₁ d₂ (fun i _ ↦ (hd_bd i).1) (fun i _ ↦ (hd_bd i).2) hG0_diag hG0_im
          hG0_off_pair (hw.trans hτ_le)
        simpa only [hA₀_ab] using ht4
      rw [← hP_eq, ← integral_sub hφ_int hP_int]
      calc |∫ w, (φ w - P w) ∂(ρ₁.prod ρ₂)|
          ≤ ∫ w, |φ w - P w| ∂(ρ₁.prod ρ₂) := abs_integral_le_integral_abs
        _ ≤ ∫ w, (K₃ * Real.sqrt (w.1 ^ 2 + w.2 ^ 2) ^ 3 + K₄ * (w.1 ^ 2 + w.2 ^ 2) ^ 2)
              ∂(ρ₁.prod ρ₂) :=
            integral_mono_ae (hφ_int.sub hP_int).abs hrhs_int hae_bd
        _ = K₃ * (∫ w, Real.sqrt (w.1 ^ 2 + w.2 ^ 2) ^ 3 ∂(ρ₁.prod ρ₂)) +
              K₄ * (∫ w, (w.1 ^ 2 + w.2 ^ 2) ^ 2 ∂(ρ₁.prod ρ₂)) := by
            rw [integral_add (h3_int.const_mul K₃) (h4_int.const_mul K₄), integral_const_mul,
              integral_const_mul]
    simp_rw [hφ_eq]
    have hs1 := hstep (ν (a, b)) (ν (b, a)) (by rw [hν_eq]; exact E.hν_zero (a, b))
      (by rw [hν_eq]; exact E.hν_zero (b, a)) hν₁_bdd hν₂_bdd
    have hs2 := hstep μ₁ μ₂ hμ₁_zero hμ₂_zero hμ₁_bdd hμ₂_bdd
    set P₁ := c₀ + c₂₀ * (∫ s, s ^ 2 ∂(ν (a, b))) / 2 + c₀₂ * (∫ t, t ^ 2 ∂(ν (b, a))) / 2 +
      (∫ s, s ^ 3 ∂(ν (a, b))) * lRe + (∫ t, t ^ 3 ∂(ν (b, a))) * lIm
    set P₂ := c₀ + c₂₀ * (∫ s, s ^ 2 ∂μ₁) / 2 + c₀₂ * (∫ t, t ^ 2 ∂μ₂) / 2 +
      (∫ s, s ^ 3 ∂μ₁) * lRe + (∫ t, t ^ 3 ∂μ₂) * lIm
    have hPdiff : |P₁ - P₂ - L g| ≤ 1024 * edgeCutoffDerivMax * β * V_diff := by
      have h1 : P₁ - P₂ - L g = c₂₀ * ((∫ s, s ^ 2 ∂(ν (a, b))) - (∫ s, s ^ 2 ∂μ₁)) / 2 +
          c₀₂ * ((∫ t, t ^ 2 ∂(ν (b, a))) - (∫ t, t ^ 2 ∂μ₂)) / 2 := by
        simp only [P₁, P₂, L, m₃₁, m₃₂, lRe, lIm, A₀]; ring
      rw [h1]
      have htri := abs_add_le (c₂₀ * ((∫ s, s ^ 2 ∂(ν (a, b))) - (∫ s, s ^ 2 ∂μ₁)) / 2)
        (c₀₂ * ((∫ t, t ^ 2 ∂(ν (b, a))) - (∫ t, t ^ 2 ∂μ₂)) / 2)
      rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
        abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at htri
      have ha : |c₂₀| * |∫ s, s ^ 2 ∂(ν (a, b)) - ∫ s, s ^ 2 ∂μ₁| / 2 ≤
          1024 * edgeCutoffDerivMax * β * |∫ s, s ^ 2 ∂(ν (a, b)) - ∫ s, s ^ 2 ∂μ₁| := by
        have := mul_le_mul_of_nonneg_right hc2_bd.1 (abs_nonneg ((∫ s, s ^ 2 ∂(ν (a, b))) -
          (∫ s, s ^ 2 ∂μ₁)))
        linarith
      have hb : |c₀₂| * |∫ t, t ^ 2 ∂(ν (b, a)) - ∫ t, t ^ 2 ∂μ₂| / 2 ≤
          1024 * edgeCutoffDerivMax * β * |∫ t, t ^ 2 ∂(ν (b, a)) - ∫ t, t ^ 2 ∂μ₂| := by
        have := mul_le_mul_of_nonneg_right hc2_bd.2 (abs_nonneg ((∫ t, t ^ 2 ∂(ν (b, a))) -
          (∫ t, t ^ 2 ∂μ₂)))
        linarith
      linarith
    have hsp : (∫ w, φ w ∂((ν (a, b)).prod (ν (b, a)))) - (∫ w, φ w ∂(μ₁.prod μ₂)) - L g =
        (((∫ w, φ w ∂((ν (a, b)).prod (ν (b, a)))) - P₁) -
          ((∫ w, φ w ∂(μ₁.prod μ₂)) - P₂)) + (P₁ - P₂ - L g) := by ring
    rw [hsp]
    have ht1 := abs_add_le (((∫ w, φ w ∂((ν (a, b)).prod (ν (b, a)))) - P₁) -
        ((∫ w, φ w ∂(μ₁.prod μ₂)) - P₂)) (P₁ - P₂ - L g)
    have ht2 := abs_sub ((∫ w, φ w ∂((ν (a, b)).prod (ν (b, a)))) - P₁)
      ((∫ w, φ w ∂(μ₁.prod μ₂)) - P₂)
    linarith [ht1, ht2, hs1, hs2, hPdiff]

/-- Order-4 decoupled off-diagonal pair swap bound (`a < b`, `¬ twoStepAdj E.T a b`) for Cases 1
and 2 (`a ∉ blockVerts E.T ∨ b ∉ blockVerts E.T`). -/
theorem abs_integral_singleOffDiagSwap_decoupled_le {N : ℕ}
    {c₁ c₂ c₃ ε C_B C_M C_v C_4 : ℝ}
    (E : EdgeEnsembleHyp N c₁ c₂ c₃ ε C_B C_M C_v C_4)
    (hB_norm : ‖E.B‖ ≤ 1 / 16)
    {E₁ E₂ η β₀ r₀ β τ M_A : ℝ}
    (hE₁ : |E₁ - 2| ≤ 1 / 200) (hE₂ : |E₂ - 2| ≤ 1 / 200) (hη : 0 < η) (hη_le : η ≤ 1 / 200)
    (hβ_nn : 0 ≤ β) (hβ16 : β ≤ 1 / 16) (hβ₀_nn : 0 ≤ β₀) (hβ₀_le : β₀ ≤ 1 / 4) (hr₀_nn : 0 ≤ r₀)
    (hr₀_le : 32 * (Real.sqrt 2 * r₀) ≤ 1 / 4) (hτ_nn : 0 ≤ τ)
    (hτ_le : Real.sqrt 2 * τ ≤ 1 / 16)
    (hβ_im : ∀ Ev ∈ ({E₁, E₂} : Finset ℝ),
      2 * (η + Real.sqrt ‖((Ev : ℂ) + (η : ℂ) * I) - 2‖) + β₀ + 32 * (Real.sqrt 2 * r₀) ≤ β)
    {a b : Fin N} (hab : a < b) (hnot : ¬ twoStepAdj E.T a b)
    (μ₁ μ₂ : Measure ℝ) [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (hμ₁_zero : ∫ s, s ∂μ₁ = 0) (hμ₂_zero : ∫ t, t ∂μ₂ = 0)
    (hν₁_bdd : ∀ᵐ s ∂(E.ν (a, b)), |s| ≤ τ) (hν₂_bdd : ∀ᵐ t ∂(E.ν (b, a)), |t| ≤ τ)
    (hμ₁_bdd : ∀ᵐ s ∂μ₁, |s| ≤ τ) (hμ₂_bdd : ∀ᵐ t ∂μ₂, |t| ≤ τ)
    (hr₀_prob : 1 / 2 ≤ ((E.ν (a, b)).prod (E.ν (b, a))).real
      {w : ℝ × ℝ | |w.1| ≤ r₀ ∧ |w.2| ≤ r₀})
    (hMA_nn : 0 ≤ M_A)
    (hMA_ae : ∀ᵐ g ∂(Measure.pi E.ν), ∀ i j : Fin N, ‖E.mat (zeroPair g a b) i j‖ ≤ M_A)
    {Ω : Set (Fin N × Fin N → ℝ)} (hΩ_meas : MeasurableSet Ω)
    (hΩ_loc : ∀ g ∈ Ω, |g (a, b)| ≤ r₀ → |g (b, a)| ≤ r₀ →
      ∀ Ev ∈ ({E₁, E₂} : Finset ℝ),
      ∀ i ∈ ({a, b} : Finset (Fin N)), ∀ j ∈ ({a, b} : Finset (Fin N)),
        ‖E.res g ((Ev : ℂ) + (η : ℂ) * I) i j -
          blockResolvent E.B ((Ev : ℂ) + (η : ℂ) * I) i j‖ ≤ β₀) :
    let F := fun g : Fin N × Fin N → ℝ ↦ gueEdgeCut (smoothedCount (E.mat g) E₁ E₂ η)
    let m₃₁ : ℝ := (∫ s, s ^ 3 ∂(E.ν (a, b))) - (∫ s, s ^ 3 ∂μ₁)
    let m₃₂ : ℝ := (∫ t, t ^ 3 ∂(E.ν (b, a))) - (∫ t, t ^ 3 ∂μ₂)
    let R_a : ℝ := Real.sqrt (∑ k : {x : Fin N // x ≠ a ∧ x ≠ b}, ‖(E.B + E.M₂) k.val a‖ ^ 2)
    let R_b : ℝ := Real.sqrt (∑ l : {x : Fin N // x ≠ a ∧ x ≠ b}, ‖(E.B + E.M₂) l.val b‖ ^ 2)
    let L_max : ℝ := (|m₃₁| + |m₃₂|) * (12 * edgeCutoffDerivMax * ((N : ℝ) * M_A ^ 2 / η))
    |∫ g, F g ∂(Measure.pi E.ν) -
        ∫ g, F g ∂(Measure.pi (Function.update (Function.update E.ν (a, b) μ₁) (b, a) μ₂))| ≤
      (|m₃₁| + |m₃₂|) * (12 * edgeCutoffDerivMax * (R_a * R_b / η)) +
      1024 * edgeCutoffDerivMax * β *
        (|∫ s, s ^ 2 ∂(E.ν (a, b)) - ∫ s, s ^ 2 ∂μ₁| +
          |∫ t, t ^ 2 ∂(E.ν (b, a)) - ∫ t, t ^ 2 ∂μ₂|) +
      (40000 * edgeCutoffDerivMax * β ^ 2 + 12 * edgeCutoffDerivMax * ‖E.M₂ a b‖) *
        ((∫ w : ℝ × ℝ, Real.sqrt (w.1 ^ 2 + w.2 ^ 2) ^ 3 ∂((E.ν (a, b)).prod (E.ν (b, a)))) +
          (∫ w : ℝ × ℝ, Real.sqrt (w.1 ^ 2 + w.2 ^ 2) ^ 3 ∂(μ₁.prod μ₂))) +
      500000000 * edgeCutoffDerivMax * β *
        ((∫ w : ℝ × ℝ, (w.1 ^ 2 + w.2 ^ 2) ^ 2 ∂((E.ν (a, b)).prod (E.ν (b, a)))) +
          (∫ w : ℝ × ℝ, (w.1 ^ 2 + w.2 ^ 2) ^ 2 ∂(μ₁.prod μ₂))) +
      2 * (1 + L_max) * (Measure.pi E.ν).real Ωᶜ :=
  @abs_integral_singleOffDiagSwap_decoupled_aux N c₁ c₂ c₃ ε C_B C_M C_v C_4 E E.ν E.hν_prob rfl
    hB_norm E₁ E₂ η β₀ r₀ β τ M_A hE₁ hE₂ hη hη_le hβ_nn hβ16 hβ₀_nn hβ₀_le hr₀_nn hr₀_le hτ_nn
    hτ_le hβ_im a b hab hnot μ₁ μ₂ _ _ hμ₁_zero hμ₂_zero hν₁_bdd hν₂_bdd hμ₁_bdd hμ₂_bdd
    hr₀_prob hMA_nn hMA_ae Ω hΩ_meas hΩ_loc

end

end ProbabilityTheory

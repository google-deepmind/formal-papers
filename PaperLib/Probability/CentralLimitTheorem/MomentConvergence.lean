module

public import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
public import PaperLib.Statistics.Nonparametric.EmpiricalCdf

import TauCeti.MeasureTheory.Measure.FiniteMeasure.UniformIntegrable
import TauCeti.Probability.Cdf
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.Distributions.Gaussian.PolynomialMemLp

/-!
# Moment Convergence Under Weak Convergence and Quantitative Kolmogorov–Smirnov Stability

This module develops two reusable Layer 3 probability tools on `ℝ`:

1. **Quantitative Kolmogorov–Smirnov stability against `gaussianReal 0 1`**:
   a direct bridge between `ProbabilityTheory.kolmogorovSmirnovDist` and
   `MeasureTheory.TendstoInDistribution` to `gaussianReal 0 1`, together with quantitative KS
   perturbation bounds under almost-everywhere bounded additive perturbations, positive
   deterministic rescalings and affine transformations, $L^2$ perturbations (both
   threshold-parameterized and $B^{2/3}$-optimized), and event-agreement coupling
   (`P.real {ω | X ω ≠ Y ω}`).
2. **Billingsley-style moment convergence**:
   under `MeasureTheory.TendstoInDistribution` across varying probability spaces `(Ω i, P i)` along
   a nontrivial filter `l` and eventual uniform $L^q$-boundedness for `q > p` (resp. `q > k`),
   both absolute $p$-th moments (`|X i|^p`) and ordinary $k$-th integer moments (`X i ^ k`)
   converge to those of the limit `Z` (which is proved integrable in $L^p(P')$ / $L^k(P')$), built
   directly on `TauCeti.tendsto_lintegral_of_forall_exists_setLIntegral_le`. Active positive and
   $q = p$ sharpness witnesses are provided on `Nontrivial ℝ`.

## Main declarations

* `ProbabilityTheory.kolmogorovSmirnovDist_map_eq_sSup_abs_measureReal_le_sub`,
  `ProbabilityTheory.tendstoInDistribution_gaussianReal_of_tendsto_kolmogorovSmirnovDist`:
  bridge between `kolmogorovSmirnovDist`, sublevel probability suprema, and `TendstoInDistribution`
  to `gaussianReal 0 1`.
* `ProbabilityTheory.kolmogorovSmirnovDist_map_add_le_of_ae_abs_le`,
  `ProbabilityTheory.kolmogorovSmirnovDist_map_mul_const_le`,
  `ProbabilityTheory.kolmogorovSmirnovDist_map_affine_le`,
  `ProbabilityTheory.kolmogorovSmirnovDist_map_le_of_sq_integral_le`,
  `ProbabilityTheory.kolmogorovSmirnovDist_map_le_of_sq_integral_le_bound`,
  `ProbabilityTheory.kolmogorovSmirnovDist_map_le_add_measureReal_ne`: quantitative KS stability
  under additive, positive-rescaling, affine, $L^2$, and coupling perturbations.
* `ProbabilityTheory.tendsto_integral_abs_rpow_of_tendstoInDistribution`,
  `ProbabilityTheory.tendsto_integral_pow_of_tendstoInDistribution`,
  `ProbabilityTheory.tendsto_integral_abs_rpow_gaussianReal_of_tendstoInDistribution`,
  `ProbabilityTheory.tendsto_integral_pow_gaussianReal_of_tendstoInDistribution`: Billingsley
  moment convergence from convergence in distribution and uniform $L^q$-boundedness, with
  Gaussian specializations.
* `ProbabilityTheory.exists_tendsto_integral_pow_of_tendstoInDistribution_witness`,
  `ProbabilityTheory.exists_not_tendsto_integral_abs_rpow_of_le_bound`: active positive witness
  and $q = p$ uniform-integrability sharpness counterexample on `ℝ`.

## References

* Yue Ju, Tianshi Chen, Biqiang Mu, Lennart Ljung, *Tutorial on Asymptotic Properties of
  Regularized Least Squares Estimator for Finite Impulse Response Model*, arXiv:2112.10319
  (2021) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### Bridge Between Kolmogorov–Smirnov Distance and Convergence in Distribution -/

section KolmogorovSmirnovBridge

/-- Expresses `kolmogorovSmirnovDist (P.map X) ν` as the uniform supremum of
`|P.real {ω | X ω ≤ t} - cdf ν t|` over `t : ℝ`. -/
theorem kolmogorovSmirnovDist_map_eq_sSup_abs_measureReal_le_sub
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → ℝ} (hX : AEMeasurable X P) (ν : Measure ℝ) :
    kolmogorovSmirnovDist (P.map X) ν =
      sSup (Set.range fun t : ℝ ↦ |P.real {ω | X ω ≤ t} - cdf ν t|) := by
  simp_rw [kolmogorovSmirnovDist_def, Measure.cdf_map P X hX]
  rfl

/-- Convergence in distribution to `gaussianReal 0 1` along a countably generated filter `l` is
equivalent to convergence of `kolmogorovSmirnovDist ((P i).map (X i)) (gaussianReal 0 1)` to
`0`. -/
theorem tendstoInDistribution_gaussianReal_iff_tendsto_kolmogorovSmirnovDist
    {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
    {P : (i : ι) → Measure (Ω i)} [∀ i, IsProbabilityMeasure (P i)]
    {X : (i : ι) → Ω i → ℝ} {l : Filter ι} [l.IsCountablyGenerated]
    (hX : ∀ i, AEMeasurable (X i) (P i)) :
    TendstoInDistribution X l (id : ℝ → ℝ) P (gaussianReal 0 1) ↔
      Tendsto (fun i ↦ kolmogorovSmirnovDist ((P i).map (X i)) (gaussianReal 0 1)) l (𝓝 0) := by
  rw [tendstoInDistribution_iff_tendsto_sSup_abs_cdf_gaussianReal_sub
    (m := 0) (v := 1) one_ne_zero hX HasLaw.id]
  simp_rw [fun i ↦ kolmogorovSmirnovDist_map_eq_sSup_abs_measureReal_le_sub (hX i)
    (gaussianReal 0 1)]

/-- If `kolmogorovSmirnovDist ((P i).map (X i)) (gaussianReal 0 1) → 0` along a countably
generated filter `l`, then `X i` converges in distribution to `id` under `gaussianReal 0 1`. -/
theorem tendstoInDistribution_gaussianReal_of_tendsto_kolmogorovSmirnovDist
    {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
    {P : (i : ι) → Measure (Ω i)} [∀ i, IsProbabilityMeasure (P i)]
    {X : (i : ι) → Ω i → ℝ} {l : Filter ι} [l.IsCountablyGenerated]
    (hX : ∀ i, AEMeasurable (X i) (P i))
    (hKS : Tendsto (fun i ↦ kolmogorovSmirnovDist ((P i).map (X i)) (gaussianReal 0 1))
      l (𝓝 0)) :
    TendstoInDistribution X l (id : ℝ → ℝ) P (gaussianReal 0 1) :=
  (tendstoInDistribution_gaussianReal_iff_tendsto_kolmogorovSmirnovDist hX).mpr hKS

end KolmogorovSmirnovBridge

/-! ### Quantitative Kolmogorov–Smirnov Stability Against `gaussianReal 0 1` -/

section KolmogorovSmirnovStability

private lemma kolmogorovSmirnovDist_map_gaussianReal_le_of_tail
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X Y : Ω → ℝ} (hX : AEMeasurable X P) (hY : AEMeasurable Y P) {η : ℝ} (hη : 0 ≤ η)
    {E : Set Ω} (hE_sub : ∀ ω ∉ E, |X ω - Y ω| ≤ η) :
    kolmogorovSmirnovDist (P.map Y) (gaussianReal 0 1) ≤
      kolmogorovSmirnovDist (P.map X) (gaussianReal 0 1) + η / √(2 * π) + P.real E := by
  rw [kolmogorovSmirnovDist_le_iff]
  intro t
  rw [Measure.cdf_map P Y hY]
  have h_upper : P.real (Y ⁻¹' Set.Iic t) ≤ P.real (X ⁻¹' Set.Iic (t + η)) + P.real E := by
    have hsub : Y ⁻¹' Set.Iic t ⊆ X ⁻¹' Set.Iic (t + η) ∪ E := by
      intro ω hω
      by_cases hωE : ω ∈ E
      · exact Or.inr hωE
      · refine Or.inl ?_
        have hdiff := (abs_le.mp (hE_sub ω hωE)).2
        simp only [Set.mem_preimage, Set.mem_Iic] at hω ⊢
        linarith
    exact (measureReal_mono hsub).trans (measureReal_union_le _ _)
  have h_lower : P.real (X ⁻¹' Set.Iic (t - η)) ≤ P.real (Y ⁻¹' Set.Iic t) + P.real E := by
    have hsub : X ⁻¹' Set.Iic (t - η) ⊆ Y ⁻¹' Set.Iic t ∪ E := by
      intro ω hω
      by_cases hωE : ω ∈ E
      · exact Or.inr hωE
      · refine Or.inl ?_
        have hdiff := (abs_le.mp (hE_sub ω hωE)).1
        simp only [Set.mem_preimage, Set.mem_Iic] at hω ⊢
        linarith
    exact (measureReal_mono hsub).trans (measureReal_union_le _ _)
  have hX_plus : |P.real (X ⁻¹' Set.Iic (t + η)) - cdf (gaussianReal 0 1) (t + η)| ≤
      kolmogorovSmirnovDist (P.map X) (gaussianReal 0 1) := by
    rw [← Measure.cdf_map P X hX (t + η)]
    exact abs_cdf_sub_le_kolmogorovSmirnovDist (P.map X) (gaussianReal 0 1) (t + η)
  have hX_minus : |P.real (X ⁻¹' Set.Iic (t - η)) - cdf (gaussianReal 0 1) (t - η)| ≤
      kolmogorovSmirnovDist (P.map X) (gaussianReal 0 1) := by
    rw [← Measure.cdf_map P X hX (t - η)]
    exact abs_cdf_sub_le_kolmogorovSmirnovDist (P.map X) (gaussianReal 0 1) (t - η)
  have hΦ_plus : |cdf (gaussianReal 0 1) (t + η) - cdf (gaussianReal 0 1) t| ≤ η / √(2 * π) := by
    simpa [mul_one, abs_of_nonneg hη, div_eq_inv_mul] using
      abs_cdf_gaussianReal_sub_le 0 one_ne_zero (t + η) t
  have hΦ_minus : |cdf (gaussianReal 0 1) t - cdf (gaussianReal 0 1) (t - η)| ≤ η / √(2 * π) := by
    simpa [mul_one, abs_of_nonneg hη, div_eq_inv_mul] using
      abs_cdf_gaussianReal_sub_le 0 one_ne_zero t (t - η)
  rw [abs_sub_le_iff]
  refine ⟨?_, ?_⟩
  · linarith [(abs_le.mp hX_plus).2, (abs_le.mp hΦ_plus).2]
  · linarith [(abs_le.mp hX_minus).1, (abs_le.mp hΦ_minus).2]

/-- Quantitative Kolmogorov–Smirnov stability under an almost-everywhere bounded additive
perturbation `R` against `gaussianReal 0 1`. -/
theorem kolmogorovSmirnovDist_map_add_le_of_ae_abs_le
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X R : Ω → ℝ} (hX : AEMeasurable X P) (hR : AEMeasurable R P) {η : ℝ}
    (hR_le : ∀ᵐ ω ∂P, |R ω| ≤ η) :
    kolmogorovSmirnovDist (P.map (fun ω ↦ X ω + R ω)) (gaussianReal 0 1) ≤
      kolmogorovSmirnovDist (P.map X) (gaussianReal 0 1) + η / √(2 * π) := by
  have hη : 0 ≤ η := let ⟨_, h⟩ := hR_le.exists; (abs_nonneg _).trans h
  let E : Set Ω := {ω | η < |R ω|}
  have hE_zero : P.real E = 0 := by
    have hE_null : P E = 0 := by
      rw [ae_iff] at hR_le
      convert hR_le using 2
      ext ω; simp [E, not_le]
    simp [Measure.real, hE_null]
  have h_bound := kolmogorovSmirnovDist_map_gaussianReal_le_of_tail hX (hX.add hR) hη (E := E)
    fun ω hω ↦ by
      simp only [E, Set.mem_ofPred_eq, not_lt] at hω
      simpa [sub_add_cancel_left, abs_neg] using hω
  rwa [hE_zero, add_zero] at h_bound

private lemma abs_cdf_gaussianReal_div_sub_le {a : ℝ} (ha : 0 < a) (t : ℝ) :
    |cdf (gaussianReal 0 1) (t / a) - cdf (gaussianReal 0 1) t| ≤
      |a - 1| / (2 * √π * min a 1) := by
  by_cases ht : t = 0
  · subst ht
    rw [zero_div, sub_self, abs_zero]
    positivity
  · let s₀ : ℝ := |t| / max a 1
    have hs₀_nonneg : 0 ≤ s₀ := by positivity
    have hs₀_le_abs : ∀ ξ ∈ Set.uIcc (t / a) t, s₀ ≤ |ξ| := by
      intro ξ hξ
      rw [Set.mem_uIcc] at hξ
      have h_min_le : s₀ ≤ min (|t| / a) |t| := by
        dsimp only [s₀]
        rcases le_total a 1 with ha1 | h1a
        · rw [max_eq_right ha1, div_one]
          exact le_min (le_div_self (abs_nonneg t) ha ha1) le_rfl
        · rw [max_eq_left h1a]
          exact le_min le_rfl (div_le_self (abs_nonneg t) h1a)
      rcases lt_or_gt_of_ne ht with ht_neg | ht_pos
      · have h_abs_t : |t| = -t := abs_of_neg ht_neg
        have hξ_neg : ξ < 0 := by
          rcases hξ with ⟨_, h2⟩ | ⟨_, h2⟩
          · exact h2.trans_lt ht_neg
          · exact h2.trans_lt (div_neg_of_neg_of_pos ht_neg ha)
        rw [abs_of_neg hξ_neg]
        refine h_min_le.trans ?_
        rcases hξ with ⟨_, h2⟩ | ⟨_, h2⟩
        · exact (min_le_right _ _).trans (by rw [h_abs_t]; exact neg_le_neg h2)
        · exact (min_le_left _ _).trans (by rw [h_abs_t, neg_div]; exact neg_le_neg h2)
      · have h_abs_t : |t| = t := abs_of_pos ht_pos
        have hξ_pos : 0 < ξ := by
          rcases hξ with ⟨h1, _⟩ | ⟨h1, _⟩
          · exact (div_pos ht_pos ha).trans_le h1
          · exact ht_pos.trans_le h1
        rw [abs_of_pos hξ_pos]
        refine h_min_le.trans ?_
        rcases hξ with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact (min_le_left _ _).trans (by rw [h_abs_t]; exact h1)
        · exact (min_le_right _ _).trans (by rw [h_abs_t]; exact h1)
    let C : ℝ := (√(2 * π))⁻¹ * Real.exp (-s₀ ^ 2 / 2)
    have h_deriv : ∀ ξ,
        HasDerivAt (cdf (gaussianReal 0 1)) (gaussianPDFReal 0 1 ξ) ξ :=
      fun ξ ↦ TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero ξ
    have h_bound : ∀ ξ ∈ Set.uIcc (t / a) t, ‖deriv (cdf (gaussianReal 0 1)) ξ‖ ≤ C := by
      intro ξ hξ
      rw [(h_deriv ξ).deriv, Real.norm_of_nonneg (gaussianPDFReal_nonneg 0 1 ξ),
        gaussianPDFReal_def]
      simp only [NNReal.coe_one, mul_one, sub_zero]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
      have hsq : s₀ ^ 2 ≤ ξ ^ 2 := by
        simpa only [sq_abs] using pow_le_pow_left₀ hs₀_nonneg (hs₀_le_abs ξ hξ) 2
      linarith
    have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le
      (fun ξ _ ↦ (h_deriv ξ).differentiableAt) h_bound (convex_uIcc (t / a) t)
      Set.left_mem_uIcc Set.right_mem_uIcc
    rw [Real.norm_eq_abs, abs_sub_comm] at hmvt
    have hexp_s₀ : Real.exp (-s₀ ^ 2 / 2) * s₀ ≤ (√2)⁻¹ := by
      have h_quad : √2 * s₀ ≤ 1 + s₀ ^ 2 / 2 := by
        nlinarith [sq_nonneg (s₀ - √2), Real.sq_sqrt (zero_le_two : (0 : ℝ) ≤ 2)]
      have h_exp : √2 * s₀ ≤ Real.exp (s₀ ^ 2 / 2) :=
        h_quad.trans (by linarith [Real.add_one_le_exp (s₀ ^ 2 / 2)])
      rw [neg_div, Real.exp_neg, inv_mul_eq_div, div_le_iff₀ (Real.exp_pos _)]
      calc
        s₀ = (√2)⁻¹ * (√2 * s₀) := by field_simp
        _ ≤ (√2)⁻¹ * Real.exp (s₀ ^ 2 / 2) := by gcongr
    have h_dist : ‖t - t / a‖ = s₀ * (|a - 1| / min a 1) := by
      rw [Real.norm_eq_abs, show t - t / a = t * (a - 1) / a by field_simp, abs_div, abs_mul,
        abs_of_pos ha]
      dsimp only [s₀]
      rcases le_total a 1 with ha1 | h1a
      · rw [max_eq_right ha1, min_eq_left ha1, div_one]
        ring
      · rw [max_eq_left h1a, min_eq_right h1a, div_one]
        field_simp
    calc
      |cdf (gaussianReal 0 1) (t / a) - cdf (gaussianReal 0 1) t|
          ≤ C * ‖t - t / a‖ := hmvt
      _ = (√(2 * π))⁻¹ * (Real.exp (-s₀ ^ 2 / 2) * s₀) * (|a - 1| / min a 1) := by
          dsimp only [C]; rw [h_dist]; ring
      _ ≤ (√(2 * π))⁻¹ * (√2)⁻¹ * (|a - 1| / min a 1) := by gcongr
      _ = |a - 1| / (2 * √π * min a 1) := by
          rw [Real.sqrt_mul zero_le_two]
          have hpi : √π ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
          have h2ne : √2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
          have hmin : min a 1 ≠ 0 := (lt_min ha zero_lt_one).ne'
          have h2 : √2 * √2 = 2 := Real.mul_self_sqrt zero_le_two
          calc
            (√2 * √π)⁻¹ * (√2)⁻¹ * (|a - 1| / min a 1)
                = |a - 1| / ((√2 * √2) * √π * min a 1) := by field_simp
            _ = |a - 1| / (2 * √π * min a 1) := by rw [h2]

/-- Quantitative Kolmogorov–Smirnov stability under positive deterministic rescaling `a * X`
against `gaussianReal 0 1`. -/
theorem kolmogorovSmirnovDist_map_mul_const_le
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → ℝ} (hX : AEMeasurable X P) {a : ℝ} (ha : 0 < a) :
    kolmogorovSmirnovDist (P.map (fun ω ↦ a * X ω)) (gaussianReal 0 1) ≤
      kolmogorovSmirnovDist (P.map X) (gaussianReal 0 1) + |a - 1| / (2 * √π * min a 1) := by
  rw [kolmogorovSmirnovDist_le_iff]
  intro t
  have h_pre : (fun ω ↦ a * X ω) ⁻¹' Set.Iic t = X ⁻¹' Set.Iic (t / a) := by
    ext ω; simp [le_div_iff₀' ha]
  rw [Measure.cdf_map P (fun ω ↦ a * X ω) (hX.const_mul a), h_pre,
    ← Measure.cdf_map P X hX (t / a)]
  calc
    |cdf (P.map X) (t / a) - cdf (gaussianReal 0 1) t|
        ≤ |cdf (P.map X) (t / a) - cdf (gaussianReal 0 1) (t / a)| +
          |cdf (gaussianReal 0 1) (t / a) - cdf (gaussianReal 0 1) t| := abs_sub_le _ _ _
    _ ≤ kolmogorovSmirnovDist (P.map X) (gaussianReal 0 1) + |a - 1| / (2 * √π * min a 1) :=
        add_le_add (abs_cdf_sub_le_kolmogorovSmirnovDist (P.map X) (gaussianReal 0 1) (t / a))
          (abs_cdf_gaussianReal_div_sub_le ha t)

/-- Quantitative Kolmogorov–Smirnov stability under positive affine transformations `a * X + b`
against `gaussianReal 0 1`. -/
theorem kolmogorovSmirnovDist_map_affine_le
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → ℝ} (hX : AEMeasurable X P) {a : ℝ} (ha : 0 < a) (b : ℝ) :
    kolmogorovSmirnovDist (P.map (fun ω ↦ a * X ω + b)) (gaussianReal 0 1) ≤
      kolmogorovSmirnovDist (P.map X) (gaussianReal 0 1) +
        |a - 1| / (2 * √π * min a 1) + |b| / √(2 * π) := by
  have h1 := kolmogorovSmirnovDist_map_add_le_of_ae_abs_le (X := fun ω ↦ a * X ω)
    (R := fun _ ↦ b) (hX.const_mul a) aemeasurable_const (η := |b|) (ae_of_all _ fun _ ↦ le_rfl)
  exact h1.trans (add_le_add (kolmogorovSmirnovDist_map_mul_const_le hX ha) le_rfl)

/-- Quantitative Kolmogorov–Smirnov stability under an $L^2$ perturbation `X - Y` against
`gaussianReal 0 1` at arbitrary threshold `η > 0`. -/
theorem kolmogorovSmirnovDist_map_le_of_sq_integral_le
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X Y : Ω → ℝ} (hX : AEMeasurable X P) (hY : AEMeasurable Y P)
    (hXY : Integrable (fun ω ↦ (X ω - Y ω) ^ 2) P) {η : ℝ} (hη : 0 < η) :
    kolmogorovSmirnovDist (P.map Y) (gaussianReal 0 1) ≤
      kolmogorovSmirnovDist (P.map X) (gaussianReal 0 1) + η / √(2 * π) +
        (∫ ω, (X ω - Y ω) ^ 2 ∂P) / η ^ 2 := by
  let E : Set Ω := {ω | η ≤ |X ω - Y ω|}
  have h_markov : P.real E ≤ (∫ ω, (X ω - Y ω) ^ 2 ∂P) / η ^ 2 := by
    have hE_eq : E = {ω | η ^ 2 ≤ (X ω - Y ω) ^ 2} := by
      ext ω
      simp only [E, Set.mem_ofPred_eq, ← sq_abs (X ω - Y ω)]
      exact ⟨fun h ↦ pow_le_pow_left₀ hη.le h 2,
        fun h ↦ le_of_sq_le_sq h (abs_nonneg _)⟩
    have hmul := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun _ ↦ sq_nonneg _) hXY (η ^ 2)
    rw [← hE_eq] at hmul
    rw [le_div_iff₀ (sq_pos_of_pos hη)]
    linarith
  have h_tail := kolmogorovSmirnovDist_map_gaussianReal_le_of_tail hX hY hη.le (E := E)
    fun ω hω ↦ by
      simp only [E, Set.mem_ofPred_eq, not_le] at hω
      exact hω.le
  linarith

/-- Optimized $B^{2/3}$ quantitative Kolmogorov–Smirnov stability under an $L^2$ perturbation
`∫ ω, (X ω - Y ω) ^ 2 ∂P ≤ B ^ 2`. -/
theorem kolmogorovSmirnovDist_map_le_of_sq_integral_le_bound
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X Y : Ω → ℝ} (hX : AEMeasurable X P) (hY : AEMeasurable Y P)
    (hXY : Integrable (fun ω ↦ (X ω - Y ω) ^ 2) P) {B : ℝ} (hB : 0 ≤ B)
    (h_int : ∫ ω, (X ω - Y ω) ^ 2 ∂P ≤ B ^ 2) :
    kolmogorovSmirnovDist (P.map Y) (gaussianReal 0 1) ≤
      kolmogorovSmirnovDist (P.map X) (gaussianReal 0 1) +
        (1 / √(2 * π) + 1) * B ^ ((2 : ℝ) / 3) := by
  rcases eq_or_lt_of_le hB with rfl | hB_pos
  · have h_zero : ∫ ω, (X ω - Y ω) ^ 2 ∂P = 0 :=
      le_antisymm (by simpa using h_int) (integral_nonneg fun _ ↦ sq_nonneg _)
    have h_ae : (fun ω ↦ (X ω - Y ω) ^ 2) =ᵐ[P] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun _ ↦ sq_nonneg _) hXY).mp h_zero
    have h_eq : X =ᵐ[P] Y := h_ae.mono fun ω hω ↦ by
      simp only [Pi.zero_apply, sq_eq_zero_iff, sub_eq_zero] at hω
      exact hω
    rw [Measure.map_congr h_eq]
    simp only [Real.zero_rpow (by norm_num : (2 : ℝ) / 3 ≠ 0), mul_zero, add_zero, le_rfl]
  · let η : ℝ := B ^ ((2 : ℝ) / 3)
    have hη_pos : 0 < η := Real.rpow_pos_of_pos hB_pos _
    have h_ks := kolmogorovSmirnovDist_map_le_of_sq_integral_le hX hY hXY hη_pos
    have h_pow : B ^ (2 : ℝ) / η ^ 2 = B ^ ((2 : ℝ) / 3) := by
      dsimp only [η]
      rw [← Real.rpow_natCast (B ^ ((2 : ℝ) / 3)) 2, ← Real.rpow_mul hB_pos.le,
        ← Real.rpow_sub hB_pos]
      norm_num
    have h_int' : (∫ ω, (X ω - Y ω) ^ 2 ∂P) / η ^ 2 ≤ B ^ ((2 : ℝ) / 3) := by
      calc
        (∫ ω, (X ω - Y ω) ^ 2 ∂P) / η ^ 2 ≤ B ^ 2 / η ^ 2 := by gcongr
        _ = B ^ (2 : ℝ) / η ^ 2 := by rw [Real.rpow_two]
        _ = B ^ ((2 : ℝ) / 3) := h_pow
    calc
      kolmogorovSmirnovDist (P.map Y) (gaussianReal 0 1)
          ≤ kolmogorovSmirnovDist (P.map X) (gaussianReal 0 1) + η / √(2 * π) +
              (∫ ω, (X ω - Y ω) ^ 2 ∂P) / η ^ 2 := h_ks
      _ ≤ kolmogorovSmirnovDist (P.map X) (gaussianReal 0 1) +
            (1 / √(2 * π)) * B ^ ((2 : ℝ) / 3) + B ^ ((2 : ℝ) / 3) := by
          have h1 : η / √(2 * π) = (1 / √(2 * π)) * B ^ ((2 : ℝ) / 3) := by
            dsimp only [η]; ring
          linarith
      _ = kolmogorovSmirnovDist (P.map X) (gaussianReal 0 1) +
            (1 / √(2 * π) + 1) * B ^ ((2 : ℝ) / 3) := by ring

/-- Coupling / event-agreement Kolmogorov–Smirnov bound: `kolmogorovSmirnovDist (P.map X) (P.map Y)`
is bounded above by the disagreement probability `P.real {ω | X ω ≠ Y ω}`. -/
theorem kolmogorovSmirnovDist_map_le_add_measureReal_ne
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X Y : Ω → ℝ} (hX : AEMeasurable X P) (hY : AEMeasurable Y P) :
    kolmogorovSmirnovDist (P.map X) (P.map Y) ≤ P.real {ω | X ω ≠ Y ω} := by
  rw [kolmogorovSmirnovDist_le_iff]
  intro t
  rw [Measure.cdf_map P X hX t, Measure.cdf_map P Y hY t]
  have h1 : P.real (X ⁻¹' Set.Iic t) ≤ P.real (Y ⁻¹' Set.Iic t) + P.real {ω | X ω ≠ Y ω} := by
    have hsub : X ⁻¹' Set.Iic t ⊆ Y ⁻¹' Set.Iic t ∪ {ω | X ω ≠ Y ω} := by
      intro ω hω
      by_cases h_eq : X ω = Y ω
      · left; simpa [Set.mem_preimage, Set.mem_Iic, h_eq] using hω
      · right; exact h_eq
    exact (measureReal_mono hsub).trans (measureReal_union_le _ _)
  have h2 : P.real (Y ⁻¹' Set.Iic t) ≤ P.real (X ⁻¹' Set.Iic t) + P.real {ω | X ω ≠ Y ω} := by
    have hsub : Y ⁻¹' Set.Iic t ⊆ X ⁻¹' Set.Iic t ∪ {ω | X ω ≠ Y ω} := by
      intro ω hω
      by_cases h_eq : X ω = Y ω
      · left; simpa [Set.mem_preimage, Set.mem_Iic, h_eq] using hω
      · right; exact h_eq
    exact (measureReal_mono hsub).trans (measureReal_union_le _ _)
  exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

end KolmogorovSmirnovStability

/-! ### Moment Convergence from `TendstoInDistribution` and Uniform $L^q$-Boundedness -/

section MomentConvergence

private lemma rpow_le_one_add_rpow {p q : ℝ} (hp : 0 < p) (hpq : p < q) (x : ℝ) :
    |x| ^ p ≤ 1 + |x| ^ q := by
  rcases le_or_gt |x| 1 with hx | hx
  · have h1 : |x| ^ p ≤ 1 := Real.rpow_le_one (abs_nonneg x) hx hp.le
    linarith [Real.rpow_nonneg (abs_nonneg x) q]
  · have h2 : |x| ^ p ≤ |x| ^ q := Real.rpow_le_rpow_of_exponent_le hx.le hpq.le
    linarith

private lemma tendsto_integral_nonneg_of_le_rpow
    {ι Ω' : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
    {P : (i : ι) → Measure (Ω i)} [∀ i, IsProbabilityMeasure (P i)]
    [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {X : (i : ι) → Ω i → ℝ} {Z : Ω' → ℝ} {l : Filter ι} [l.NeBot]
    {p q : ℝ} (hp : 0 < p) (hpq : p < q)
    (hXZ : TendstoInDistribution X l Z P P')
    (hLq : ∃ C : ℝ, ∀ᶠ i in l,
      Integrable (fun ω ↦ |X i ω| ^ q) (P i) ∧ ∫ ω, |X i ω| ^ q ∂(P i) ≤ C)
    {g : ℝ → ℝ≥0} (hg_cont : Continuous g) (hg_le : ∀ x : ℝ, (g x : ℝ) ≤ |x| ^ p) :
    Integrable (fun ω ↦ (g (Z ω) : ℝ)) P' ∧
      (∀ᶠ i in l, Integrable (fun ω ↦ (g (X i ω) : ℝ)) (P i)) ∧
      Tendsto (fun i ↦ ∫ ω, (g (X i ω) : ℝ) ∂(P i)) l (𝓝 (∫ ω, (g (Z ω) : ℝ) ∂P')) := by
  obtain ⟨C, hC⟩ := hLq
  let C₀ : ℝ := max C 1
  have hC₀_pos : 0 < C₀ := lt_of_lt_of_le zero_lt_one (le_max_right C 1)
  have hC' : ∀ᶠ i in l, Integrable (fun ω ↦ |X i ω| ^ q) (P i) ∧
      ∫ ω, |X i ω| ^ q ∂(P i) ≤ C₀ :=
    hC.mono fun i ⟨hi_int, hi_le⟩ ↦ ⟨hi_int, hi_le.trans (le_max_left C 1)⟩
  let μs : ι → ProbabilityMeasure ℝ := fun i ↦ ⟨(P i).map (X i), inferInstance⟩
  let μ : ProbabilityMeasure ℝ := ⟨P'.map Z, inferInstance⟩
  have h_fin : Tendsto (fun i ↦ (μs i).toFiniteMeasure) l (𝓝 μ.toFiniteMeasure) :=
    (ProbabilityMeasure.tendsto_nhds_iff_toFiniteMeasure_tendsto_nhds l).1 hXZ.tendsto
  have h_tail : ∀ ε : ℝ≥0∞, 0 < ε → ∃ R : ℝ≥0,
      ∀ᶠ i in l, ∫⁻ x in {x | R ≤ g x}, (g x : ℝ≥0∞) ∂(μs i : Measure ℝ) ≤ ε := by
    intro ε hε
    obtain ⟨δ, hδ_pos, hδε⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hε
    have hδ_real : (0 : ℝ) < δ := NNReal.coe_pos.mpr (ENNReal.coe_pos.mp hδ_pos)
    let α : ℝ := q / p - 1
    have hα_pos : 0 < α := sub_pos.mpr ((one_lt_div hp).mpr hpq)
    let R₀ : ℝ := max 1 ((C₀ / (δ : ℝ)) ^ α⁻¹)
    have hR₀_ge : 1 ≤ R₀ := le_max_left _ _
    have hR₀_pos : 0 < R₀ := lt_of_lt_of_le zero_lt_one hR₀_ge
    let R : ℝ≥0 := ⟨R₀, hR₀_pos.le⟩
    have hR_bound : R₀ ^ (-α) * C₀ ≤ (δ : ℝ) := by
      have h_pow : C₀ / (δ : ℝ) ≤ R₀ ^ α := by
        calc
          C₀ / (δ : ℝ) = ((C₀ / (δ : ℝ)) ^ α⁻¹) ^ α := by
            rw [← Real.rpow_mul (by positivity), inv_mul_cancel₀ hα_pos.ne', Real.rpow_one]
          _ ≤ R₀ ^ α := Real.rpow_le_rpow (by positivity) (le_max_right _ _) hα_pos.le
      rw [Real.rpow_neg hR₀_pos.le, inv_mul_eq_div, div_le_iff₀ (Real.rpow_pos_of_pos hR₀_pos α)]
      exact (div_le_iff₀' hδ_real).mp h_pow
    refine ⟨R, hC'.mono fun i ⟨hi_int, hi_le⟩ ↦ ?_⟩
    have h_pt (x : ℝ) (hx : R ≤ g x) :
        (g x : ℝ≥0∞) ≤ ENNReal.ofReal (R₀ ^ (-α) * |x| ^ q) := by
      have hR_le_gx : R₀ ≤ (g x : ℝ) := hx
      have hgx_le : (g x : ℝ) ≤ |x| ^ p := hg_le x
      have hx_pos : 0 < |x| := by
        by_contra hx0
        have hx_eq : |x| = 0 := le_antisymm (not_lt.mp hx0) (abs_nonneg x)
        rw [hx_eq, Real.zero_rpow hp.ne'] at hgx_le
        linarith
      have h_rpow : R₀ ^ α ≤ (|x| ^ p) ^ α :=
        Real.rpow_le_rpow hR₀_pos.le (hR_le_gx.trans hgx_le) hα_pos.le
      have h_mul : R₀ ^ α * (g x : ℝ) ≤ |x| ^ q := by
        calc
          R₀ ^ α * (g x : ℝ) ≤ (|x| ^ p) ^ α * |x| ^ p :=
            mul_le_mul h_rpow hgx_le (NNReal.coe_nonneg _) (by positivity)
          _ = (|x| ^ p) ^ (α + 1) := by
            conv_rhs => rw [Real.rpow_add (Real.rpow_pos_of_pos hx_pos p), Real.rpow_one]
          _ = (|x| ^ p) ^ (q / p) := by dsimp only [α]; ring_nf
          _ = |x| ^ q := by
            rw [← Real.rpow_mul (abs_nonneg x), mul_div_cancel₀ q hp.ne']
      have h_le_real : (g x : ℝ) ≤ R₀ ^ (-α) * |x| ^ q := by
        rw [Real.rpow_neg hR₀_pos.le, inv_mul_eq_div, le_div_iff₀' (Real.rpow_pos_of_pos hR₀_pos α)]
        exact h_mul
      calc
        (g x : ℝ≥0∞) = ENNReal.ofReal (g x : ℝ) := (ENNReal.ofReal_coe_nnreal).symm
        _ ≤ ENNReal.ofReal (R₀ ^ (-α) * |x| ^ q) := ENNReal.ofReal_le_ofReal h_le_real
    calc
      ∫⁻ x in {x | R ≤ g x}, (g x : ℝ≥0∞) ∂(μs i : Measure ℝ)
          ≤ ∫⁻ x in {x | R ≤ g x}, ENNReal.ofReal (R₀ ^ (-α) * |x| ^ q)
              ∂((P i).map (X i)) :=
            setLIntegral_mono' (measurableSet_le measurable_const hg_cont.measurable) h_pt
      _ ≤ ∫⁻ x, ENNReal.ofReal (R₀ ^ (-α) * |x| ^ q) ∂((P i).map (X i)) :=
            setLIntegral_le_lintegral _ _
      _ = ∫⁻ ω, ENNReal.ofReal (R₀ ^ (-α) * |X i ω| ^ q) ∂(P i) :=
            lintegral_map' (by fun_prop) (hXZ.forall_aemeasurable i)
      _ = ENNReal.ofReal (∫ ω, R₀ ^ (-α) * |X i ω| ^ q ∂(P i)) :=
            (ofReal_integral_eq_lintegral_ofReal (hi_int.const_mul _)
              (ae_of_all _ fun ω ↦ by positivity)).symm
      _ = ENNReal.ofReal (R₀ ^ (-α) * ∫ ω, |X i ω| ^ q ∂(P i)) := by
            rw [integral_const_mul]
      _ ≤ ENNReal.ofReal (R₀ ^ (-α) * C₀) := by gcongr
      _ ≤ ENNReal.ofReal (δ : ℝ) := ENNReal.ofReal_le_ofReal hR_bound
      _ = (δ : ℝ≥0∞) := ENNReal.ofReal_coe_nnreal
      _ ≤ ε := hδε.le
  have h_lint := TauCeti.tendsto_lintegral_of_forall_exists_setLIntegral_le
    hg_cont h_fin h_tail
  have h_bdd_ev : ∀ᶠ i in l, ∫⁻ x, (g x : ℝ≥0∞) ∂(μs i : Measure ℝ) ≤ ENNReal.ofReal (1 + C₀) := by
    refine hC'.mono fun i ⟨hi_int, hi_le⟩ ↦ ?_
    have hi_one : Integrable (fun ω ↦ 1 + |X i ω| ^ q) (P i) := (integrable_const 1).add hi_int
    calc
      ∫⁻ x, (g x : ℝ≥0∞) ∂((P i).map (X i))
          = ∫⁻ ω, ENNReal.ofReal (g (X i ω) : ℝ) ∂(P i) := by
            rw [lintegral_map' (by fun_prop) (hXZ.forall_aemeasurable i)]
            simp only [ENNReal.ofReal_coe_nnreal]
      _ ≤ ∫⁻ ω, ENNReal.ofReal (1 + |X i ω| ^ q) ∂(P i) :=
            lintegral_mono fun ω ↦ ENNReal.ofReal_le_ofReal
              ((hg_le (X i ω)).trans (rpow_le_one_add_rpow hp hpq (X i ω)))
      _ = ENNReal.ofReal (∫ ω, 1 + |X i ω| ^ q ∂(P i)) :=
            (ofReal_integral_eq_lintegral_ofReal hi_one
              (ae_of_all _ fun ω ↦ by positivity)).symm
      _ = ENNReal.ofReal (1 + ∫ ω, |X i ω| ^ q ∂(P i)) := by
            rw [integral_add (integrable_const 1) hi_int, integral_const, probReal_univ, one_smul]
      _ ≤ ENNReal.ofReal (1 + C₀) := by gcongr
  have h_lim_le : ∫⁻ x, (g x : ℝ≥0∞) ∂(μ : Measure ℝ) ≤ ENNReal.ofReal (1 + C₀) :=
    le_of_tendsto h_lint h_bdd_ev
  have h_lim_ne_top : ∫⁻ x, (g x : ℝ≥0∞) ∂(μ : Measure ℝ) ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top h_lim_le
  have hZ_int : Integrable (fun ω ↦ (g (Z ω) : ℝ)) P' := by
    refine ⟨(hg_cont.measurable.coe_nnreal_real.comp_aemeasurable
      hXZ.aemeasurable_limit).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun ω ↦ NNReal.coe_nonneg _)]
    change ∫⁻ ω, ENNReal.ofReal (g (Z ω) : ℝ) ∂P' < ∞
    have h_eq : ∫⁻ ω, ENNReal.ofReal (g (Z ω) : ℝ) ∂P' =
        ∫⁻ x, (g x : ℝ≥0∞) ∂(μ : Measure ℝ) := by
      simp_rw [ENNReal.ofReal_coe_nnreal]
      exact (lintegral_map' hg_cont.measurable.coe_nnreal_ennreal.aemeasurable
        hXZ.aemeasurable_limit).symm
    rw [h_eq]
    exact lt_top_iff_ne_top.mpr h_lim_ne_top
  have hX_int : ∀ᶠ i in l, Integrable (fun ω ↦ (g (X i ω) : ℝ)) (P i) := by
    refine hC'.mono fun i ⟨hi_int, _⟩ ↦ ?_
    refine ((integrable_const 1).add hi_int).mono'
      (hg_cont.measurable.coe_nnreal_real.comp_aemeasurable
        (hXZ.forall_aemeasurable i)).aestronglyMeasurable
      (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (NNReal.coe_nonneg _)]
    exact (hg_le (X i ω)).trans (rpow_le_one_add_rpow hp hpq (X i ω))
  have h_real : Tendsto (fun i ↦ (∫⁻ x, (g x : ℝ≥0∞) ∂(μs i : Measure ℝ)).toReal) l
      (𝓝 (∫⁻ x, (g x : ℝ≥0∞) ∂(μ : Measure ℝ)).toReal) :=
    (ENNReal.continuousAt_toReal h_lim_ne_top).tendsto.comp h_lint
  have h_lim_eq : (∫⁻ x, (g x : ℝ≥0∞) ∂(μ : Measure ℝ)).toReal = ∫ ω, (g (Z ω) : ℝ) ∂P' := by
    have h_map : ∫⁻ x, (g x : ℝ≥0∞) ∂(μ : Measure ℝ) = ∫⁻ ω, (g (Z ω) : ℝ≥0∞) ∂P' :=
      lintegral_map' hg_cont.measurable.coe_nnreal_ennreal.aemeasurable hXZ.aemeasurable_limit
    rw [h_map]
    have h_ofReal : ∫⁻ ω, (g (Z ω) : ℝ≥0∞) ∂P' =
        ENNReal.ofReal (∫ ω, (g (Z ω) : ℝ) ∂P') := by
      simp_rw [← ENNReal.ofReal_coe_nnreal]
      exact (ofReal_integral_eq_lintegral_ofReal hZ_int
        (ae_of_all _ fun _ ↦ NNReal.coe_nonneg _)).symm
    rw [h_ofReal, ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ NNReal.coe_nonneg _)]
  have h_tendsto : Tendsto (fun i ↦ ∫ ω, (g (X i ω) : ℝ) ∂(P i)) l
      (𝓝 (∫ ω, (g (Z ω) : ℝ) ∂P')) := by
    rw [← h_lim_eq]
    refine h_real.congr' (hX_int.mono fun i hi_int ↦ ?_)
    have h_map : ∫⁻ x, (g x : ℝ≥0∞) ∂(μs i : Measure ℝ) =
        ∫⁻ ω, (g (X i ω) : ℝ≥0∞) ∂(P i) :=
      lintegral_map' hg_cont.measurable.coe_nnreal_ennreal.aemeasurable (hXZ.forall_aemeasurable i)
    rw [h_map]
    have h_ofReal : ∫⁻ ω, (g (X i ω) : ℝ≥0∞) ∂(P i) =
        ENNReal.ofReal (∫ ω, (g (X i ω) : ℝ) ∂(P i)) := by
      simp_rw [← ENNReal.ofReal_coe_nnreal]
      exact (ofReal_integral_eq_lintegral_ofReal hi_int
        (ae_of_all _ fun _ ↦ NNReal.coe_nonneg _)).symm
    rw [h_ofReal, ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ NNReal.coe_nonneg _)]
  exact ⟨hZ_int, hX_int, h_tendsto⟩

/-- **Billingsley's moment convergence theorem (absolute $p$-th moments)**:
if `X i → Z` in distribution along a nontrivial filter `l` and `(X i)` is eventually uniformly
$L^q$-bounded for some `q > p > 0`, then `|Z|^p ∈ L¹(P')` and
`∫ ω, |X i ω| ^ p ∂(P i) → ∫ ω, |Z ω| ^ p ∂P'` along `l`. -/
theorem tendsto_integral_abs_rpow_of_tendstoInDistribution
    {ι Ω' : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
    {P : (i : ι) → Measure (Ω i)} [∀ i, IsProbabilityMeasure (P i)]
    [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {X : (i : ι) → Ω i → ℝ} {Z : Ω' → ℝ} {l : Filter ι} [l.NeBot]
    {p q : ℝ} (hp : 0 < p) (hpq : p < q)
    (hXZ : TendstoInDistribution X l Z P P')
    (hLq : ∃ C : ℝ, ∀ᶠ i in l,
      Integrable (fun ω ↦ |X i ω| ^ q) (P i) ∧ ∫ ω, |X i ω| ^ q ∂(P i) ≤ C) :
    Integrable (fun ω ↦ |Z ω| ^ p) P' ∧
      Tendsto (fun i ↦ ∫ ω, |X i ω| ^ p ∂(P i)) l (𝓝 (∫ ω, |Z ω| ^ p ∂P')) := by
  let g : ℝ → ℝ≥0 := fun x ↦ ⟨|x| ^ p, Real.rpow_nonneg (abs_nonneg x) p⟩
  have hg_cont : Continuous g :=
    Continuous.nonnegMk (continuous_abs.rpow_const fun _ ↦ Or.inr hp.le) _
  have h_res := tendsto_integral_nonneg_of_le_rpow hp hpq hXZ hLq hg_cont fun x ↦ le_rfl
  exact ⟨h_res.1, h_res.2.2⟩

/-- **Billingsley's moment convergence theorem (ordinary $k$-th integer moments)**:
if `X i → Z` in distribution along a nontrivial filter `l` and `(X i)` is eventually uniformly
$L^q$-bounded for some `q > k`, then `Z^k ∈ L¹(P')` and
`∫ ω, X i ω ^ k ∂(P i) → ∫ ω, Z ω ^ k ∂P'` along `l`. -/
theorem tendsto_integral_pow_of_tendstoInDistribution
    {ι Ω' : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
    {P : (i : ι) → Measure (Ω i)} [∀ i, IsProbabilityMeasure (P i)]
    [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {X : (i : ι) → Ω i → ℝ} {Z : Ω' → ℝ} {l : Filter ι} [l.NeBot]
    {k : ℕ} {q : ℝ} (hkq : (k : ℝ) < q)
    (hXZ : TendstoInDistribution X l Z P P')
    (hLq : ∃ C : ℝ, ∀ᶠ i in l,
      Integrable (fun ω ↦ |X i ω| ^ q) (P i) ∧ ∫ ω, |X i ω| ^ q ∂(P i) ≤ C) :
    Integrable (fun ω ↦ Z ω ^ k) P' ∧
      Tendsto (fun i ↦ ∫ ω, X i ω ^ k ∂(P i)) l (𝓝 (∫ ω, Z ω ^ k ∂P')) := by
  by_cases hk : k = 0
  · subst hk
    simp only [pow_zero]
    exact ⟨integrable_const 1, by simp⟩
  · have hp : 0 < (k : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk)
    let gPos : ℝ → ℝ≥0 := fun x ↦ ⟨max (x ^ k) 0, le_max_right _ _⟩
    let gNeg : ℝ → ℝ≥0 := fun x ↦ ⟨max (-(x ^ k)) 0, le_max_right _ _⟩
    have hgPos_cont : Continuous gPos :=
      Continuous.nonnegMk ((continuous_pow k).max continuous_const) _
    have hgNeg_cont : Continuous gNeg :=
      Continuous.nonnegMk ((continuous_pow k).neg.max continuous_const) _
    have hgPos_le (x : ℝ) : (gPos x : ℝ) ≤ |x| ^ (k : ℝ) := by
      dsimp only [gPos]
      rw [Real.rpow_natCast, ← abs_pow]
      exact max_le (le_abs_self _) (abs_nonneg _)
    have hgNeg_le (x : ℝ) : (gNeg x : ℝ) ≤ |x| ^ (k : ℝ) := by
      dsimp only [gNeg]
      rw [Real.rpow_natCast, ← abs_pow]
      exact max_le (neg_le_abs _) (abs_nonneg _)
    obtain ⟨hZ_pos, hX_pos, hlim_pos⟩ :=
      tendsto_integral_nonneg_of_le_rpow hp hkq hXZ hLq hgPos_cont hgPos_le
    obtain ⟨hZ_neg, hX_neg, hlim_neg⟩ :=
      tendsto_integral_nonneg_of_le_rpow hp hkq hXZ hLq hgNeg_cont hgNeg_le
    have hsplit (y : ℝ) : (gPos y : ℝ) - (gNeg y : ℝ) = y ^ k := by
      change max (y ^ k) 0 - max (-y ^ k) 0 = y ^ k
      rcases le_total 0 (y ^ k) with hy | hy
      · rw [max_eq_left hy, max_eq_right (neg_nonpos.mpr hy), sub_zero]
      · rw [max_eq_right hy, max_eq_left (neg_nonneg.mpr hy), zero_sub, neg_neg]
    have hZ_int : Integrable (fun ω ↦ Z ω ^ k) P' :=
      (hZ_pos.sub hZ_neg).congr (ae_of_all _ fun ω ↦ hsplit (Z ω))
    have hZ_eq : ∫ ω, Z ω ^ k ∂P' =
        ∫ ω, (gPos (Z ω) : ℝ) ∂P' - ∫ ω, (gNeg (Z ω) : ℝ) ∂P' := by
      rw [← integral_sub hZ_pos hZ_neg]
      exact integral_congr_ae (ae_of_all _ fun ω ↦ (hsplit (Z ω)).symm)
    have h_tendsto : Tendsto (fun i ↦ ∫ ω, X i ω ^ k ∂(P i)) l (𝓝 (∫ ω, Z ω ^ k ∂P')) := by
      rw [hZ_eq]
      refine (hlim_pos.sub hlim_neg).congr' ?_
      filter_upwards [hX_pos, hX_neg] with i hi_pos hi_neg
      rw [← integral_sub hi_pos hi_neg]
      exact integral_congr_ae (ae_of_all _ fun ω ↦ hsplit (X i ω))
    exact ⟨hZ_int, h_tendsto⟩

/-- Gaussian specialization of `tendsto_integral_abs_rpow_of_tendstoInDistribution`: if `X i → Z`
in distribution where `HasLaw Z (gaussianReal m v) P'` and `(X i)` is uniformly $L^q$-bounded
with `0 < p < q`, then `∫ ω, |X i ω| ^ p ∂(P i) → ∫ x, |x| ^ p ∂gaussianReal m v`. -/
theorem tendsto_integral_abs_rpow_gaussianReal_of_tendstoInDistribution
    {ι Ω' : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
    {P : (i : ι) → Measure (Ω i)} [∀ i, IsProbabilityMeasure (P i)]
    [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {X : (i : ι) → Ω i → ℝ} {Z : Ω' → ℝ} {l : Filter ι} [l.NeBot]
    {m : ℝ} {v : ℝ≥0} {p q : ℝ} (hp : 0 < p) (hpq : p < q)
    (hXZ : TendstoInDistribution X l Z P P')
    (hZ : HasLaw Z (gaussianReal m v) P')
    (hLq : ∃ C : ℝ, ∀ᶠ i in l,
      Integrable (fun ω ↦ |X i ω| ^ q) (P i) ∧ ∫ ω, |X i ω| ^ q ∂(P i) ≤ C) :
    Tendsto (fun i ↦ ∫ ω, |X i ω| ^ p ∂(P i)) l
      (𝓝 (∫ x, |x| ^ p ∂gaussianReal m v)) := by
  have h := (tendsto_integral_abs_rpow_of_tendstoInDistribution hp hpq hXZ hLq).2
  have h_eq : ∫ ω, |Z ω| ^ p ∂P' = ∫ x, |x| ^ p ∂gaussianReal m v := by
    rw [← hZ.map_eq, integral_map hZ.aemeasurable (by fun_prop)]
  rwa [h_eq] at h

/-- Gaussian specialization of `tendsto_integral_pow_of_tendstoInDistribution`: if `X i → Z`
in distribution where `HasLaw Z (gaussianReal m v) P'` and `(X i)` is uniformly $L^q$-bounded
with `(k : ℝ) < q`, then `∫ ω, X i ω ^ k ∂(P i) → ∫ x, x ^ k ∂gaussianReal m v`. -/
theorem tendsto_integral_pow_gaussianReal_of_tendstoInDistribution
    {ι Ω' : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
    {P : (i : ι) → Measure (Ω i)} [∀ i, IsProbabilityMeasure (P i)]
    [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {X : (i : ι) → Ω i → ℝ} {Z : Ω' → ℝ} {l : Filter ι} [l.NeBot]
    {m : ℝ} {v : ℝ≥0} {k : ℕ} {q : ℝ} (hkq : (k : ℝ) < q)
    (hXZ : TendstoInDistribution X l Z P P')
    (hZ : HasLaw Z (gaussianReal m v) P')
    (hLq : ∃ C : ℝ, ∀ᶠ i in l,
      Integrable (fun ω ↦ |X i ω| ^ q) (P i) ∧ ∫ ω, |X i ω| ^ q ∂(P i) ≤ C) :
    Tendsto (fun i ↦ ∫ ω, X i ω ^ k ∂(P i)) l
      (𝓝 (∫ x, x ^ k ∂gaussianReal m v)) := by
  have h := (tendsto_integral_pow_of_tendstoInDistribution hkq hXZ hLq).2
  have h_eq : ∫ ω, Z ω ^ k ∂P' = ∫ x, x ^ k ∂gaussianReal m v := by
    rw [← hZ.map_eq, integral_map hZ.aemeasurable (by fun_prop)]
  rwa [h_eq] at h

/-- Active positive witness on `Nontrivial ℝ` with `gaussianReal 0 1`: the genuinely varying
rescaled sequence `X n ω = (1 + (n + 1)⁻¹) * ω` converges in distribution to `id`, satisfies a
uniform $L^4$ bound, and has second moments converging to `∫ x, x ^ 2 ∂gaussianReal 0 1 = 1`. -/
theorem exists_tendsto_integral_pow_of_tendstoInDistribution_witness :
    Nontrivial ℝ ∧
      ∃ X : ℕ → ℝ → ℝ,
        (∀ n, X n 1 ≠ 1) ∧
        TendstoInDistribution X atTop (id : ℝ → ℝ) (fun _ ↦ gaussianReal 0 1) (gaussianReal 0 1) ∧
        (∃ C : ℝ, ∀ n, Integrable (fun ω ↦ |X n ω| ^ (4 : ℝ)) (gaussianReal 0 1) ∧
          ∫ ω, |X n ω| ^ (4 : ℝ) ∂(gaussianReal 0 1) ≤ C) ∧
        Tendsto (fun n ↦ ∫ ω, X n ω ^ 2 ∂(gaussianReal 0 1)) atTop (𝓝 (1 : ℝ)) := by
  let P : Measure ℝ := gaussianReal 0 1
  let X : ℕ → ℝ → ℝ := fun n ω ↦ (1 + ((n : ℝ) + 1)⁻¹) * ω
  have h_ae_lim : ∀ᵐ ω ∂P, Tendsto (fun n ↦ X n ω) atTop (𝓝 (id ω)) := by
    refine ae_of_all _ fun ω ↦ ?_
    simpa [X] using ((tendsto_const_nhds (x := (1 : ℝ))).add
      (tendsto_one_div_add_atTop_nhds_zero_nat)).mul_const ω
  have hXZ : TendstoInDistribution X atTop (id : ℝ → ℝ) (fun _ ↦ P) P :=
    tendstoInDistribution_of_ae_tendsto (fun n ↦ by fun_prop) aemeasurable_id h_ae_lim
  have h4_int : Integrable (fun ω : ℝ ↦ ω ^ 4) P := TauCeti.integrable_pow_gaussianReal 0 1 4
  have hLq : ∃ C : ℝ, ∀ n, Integrable (fun ω ↦ |X n ω| ^ (4 : ℝ)) P ∧
      ∫ ω, |X n ω| ^ (4 : ℝ) ∂P ≤ C := by
    refine ⟨16 * ∫ ω : ℝ, ω ^ 4 ∂P, fun n ↦ ?_⟩
    have hc_nonneg : 0 ≤ (1 + ((n : ℝ) + 1)⁻¹) := by positivity
    have hc_le : 1 + ((n : ℝ) + 1)⁻¹ ≤ 2 := by
      have h_inv : ((n : ℝ) + 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
      linarith
    have h_eq (ω : ℝ) : |X n ω| ^ (4 : ℝ) = (1 + ((n : ℝ) + 1)⁻¹) ^ 4 * ω ^ 4 := by
      dsimp only [X]
      rw [Real.rpow_ofNat, abs_mul, abs_of_nonneg hc_nonneg, mul_pow, ← abs_pow,
        abs_of_nonneg (by positivity : 0 ≤ ω ^ 4)]
    simp_rw [h_eq]
    refine ⟨h4_int.const_mul _, ?_⟩
    rw [integral_const_mul]
    have h_pow_le : (1 + ((n : ℝ) + 1)⁻¹) ^ 4 ≤ (16 : ℝ) := by
      calc
        (1 + ((n : ℝ) + 1)⁻¹) ^ 4 ≤ (2 : ℝ) ^ 4 := by gcongr
        _ = 16 := by norm_num
    exact mul_le_mul_of_nonneg_right h_pow_le (integral_nonneg fun ω ↦ by positivity)
  have h_mom := tendsto_integral_pow_gaussianReal_of_tendstoInDistribution
    (k := 2) (q := 4) (by norm_num) hXZ HasLaw.id ⟨hLq.choose, Eventually.of_forall hLq.choose_spec⟩
  have h_var : ∫ x : ℝ, x ^ 2 ∂gaussianReal 0 1 = 1 := by
    have hv := variance_fun_id_gaussianReal (μ := 0) (v := 1)
    rw [variance_eq_integral measurable_id'.aemeasurable, integral_id_gaussianReal] at hv
    simpa using hv
  refine ⟨inferInstance, X, fun n ↦ ?_, hXZ, hLq, by simpa [h_var] using h_mom⟩
  dsimp only [X]
  have : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := by positivity
  linarith

/-- Sharpness counterexample on `Nontrivial ℝ` with the uniform probability measure on `(0, 1]`:
for every `0 < p`, uniform $L^p$-boundedness (at `q = p`, without strict margin `q > p`) plus
convergence in distribution to `0` is insufficient for convergence of $p$-th moments. -/
theorem exists_not_tendsto_integral_abs_rpow_of_le_bound {p : ℝ} (hp : 0 < p) :
    Nontrivial ℝ ∧
      ∃ (P : Measure ℝ) (_ : IsProbabilityMeasure P) (X : ℕ → ℝ → ℝ),
        TendstoInDistribution X atTop (fun _ : ℝ ↦ (0 : ℝ)) (fun _ ↦ P) P ∧
        (∀ n, Integrable (fun ω ↦ |X n ω| ^ p) P ∧ ∫ ω, |X n ω| ^ p ∂P ≤ 1) ∧
        ¬ Tendsto (fun n ↦ ∫ ω, |X n ω| ^ p ∂P) atTop (𝓝 (∫ _, |(0 : ℝ)| ^ p ∂P)) := by
  let P : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) 1)
  have hP_prob : IsProbabilityMeasure P := by
    refine ⟨?_⟩
    simp [P, Real.volume_Ioc]
  let X : ℕ → ℝ → ℝ := fun n ω ↦
    if ω ∈ Set.Ioo (0 : ℝ) ((n : ℝ) + 1)⁻¹ then ((n : ℝ) + 1) ^ p⁻¹ else 0
  have hX_meas (n : ℕ) : Measurable (X n) :=
    Measurable.ite measurableSet_Ioo measurable_const measurable_const
  have h_ae_lim : ∀ᵐ ω ∂P, Tendsto (fun n ↦ X n ω) atTop (𝓝 (0 : ℝ)) := by
    refine ae_of_all _ fun ω ↦ ?_
    by_cases hω : 0 < ω
    · obtain ⟨N, hN⟩ := exists_nat_one_div_lt hω
      refine tendsto_const_nhds.congr' ((eventually_ge_atTop N).mono fun n hn ↦ ?_)
      have h_lt : ((n : ℝ) + 1)⁻¹ < ω := by
        calc
          ((n : ℝ) + 1)⁻¹ ≤ ((N : ℝ) + 1)⁻¹ := by gcongr
          _ = 1 / ((N : ℝ) + 1) := (one_div _).symm
          _ < ω := hN
      simp [X, h_lt.not_gt]
    · refine tendsto_const_nhds.congr fun n ↦ ?_
      simp [X, hω]
  have hXZ : TendstoInDistribution X atTop (fun _ : ℝ ↦ (0 : ℝ)) (fun _ ↦ P) P :=
    tendstoInDistribution_of_ae_tendsto (fun n ↦ (hX_meas n).aemeasurable)
      aemeasurable_const h_ae_lim
  have h_eq_ind (n : ℕ) (ω : ℝ) :
      |X n ω| ^ p = (Set.Ioo (0 : ℝ) ((n : ℝ) + 1)⁻¹).indicator (fun _ ↦ (n : ℝ) + 1) ω := by
    dsimp only [X]
    split_ifs with hω
    · rw [Set.indicator_of_mem hω, abs_of_nonneg (by positivity), ← Real.rpow_mul (by positivity),
        inv_mul_cancel₀ hp.ne', Real.rpow_one]
    · rw [Set.indicator_of_notMem hω, abs_zero, Real.zero_rpow hp.ne']
  have h_int_one (n : ℕ) :
      Integrable (fun ω ↦ |X n ω| ^ p) P ∧ ∫ ω, |X n ω| ^ p ∂P = 1 := by
    simp_rw [h_eq_ind n]
    have h_meas_eq : P.real (Set.Ioo (0 : ℝ) ((n : ℝ) + 1)⁻¹) = ((n : ℝ) + 1)⁻¹ := by
      have h_sub : Set.Ioo (0 : ℝ) ((n : ℝ) + 1)⁻¹ ⊆ Set.Ioc (0 : ℝ) 1 := by
        intro ω hω
        refine ⟨hω.1, hω.2.le.trans (inv_le_one_of_one_le₀ (by linarith))⟩
      rw [Measure.real, Measure.restrict_apply measurableSet_Ioo, Set.inter_eq_left.mpr h_sub,
        Real.volume_Ioo, sub_zero, ENNReal.toReal_ofReal (by positivity)]
    have h_ind_int : Integrable
        ((Set.Ioo (0 : ℝ) ((n : ℝ) + 1)⁻¹).indicator (fun _ ↦ (n : ℝ) + 1)) P :=
      (integrable_const ((n : ℝ) + 1)).indicator measurableSet_Ioo
    refine ⟨h_ind_int, ?_⟩
    rw [integral_indicator measurableSet_Ioo, integral_const, smul_eq_mul,
      Measure.real_def, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
    change P.real (Set.Ioo (0 : ℝ) ((n : ℝ) + 1)⁻¹) * ((n : ℝ) + 1) = 1
    rw [h_meas_eq, inv_mul_cancel₀ (by positivity)]
  have h_not : ¬ Tendsto (fun n ↦ ∫ ω, |X n ω| ^ p ∂P) atTop (𝓝 (∫ ω, |(0 : ℝ)| ^ p ∂P)) := by
    simp only [abs_zero, Real.zero_rpow hp.ne', integral_zero]
    simp_rw [fun n ↦ (h_int_one n).2]
    intro h_lim
    exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds h_lim)
  exact ⟨inferInstance, P, hP_prob, X, hXZ, fun n ↦ ⟨(h_int_one n).1, (h_int_one n).2.le⟩, h_not⟩

end MomentConvergence

end ProbabilityTheory

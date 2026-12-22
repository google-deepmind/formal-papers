module

public import PaperLib.Probability.VariationalSPDE.CylindricalStepApprox
public import PaperLib.Probability.VariationalSPDE.Solution
public import TauCeti.Probability.Martingale.ContinuousLimit

/-!
# Cylindrical Hilbert–Schmidt Wiener Integral Existence and Calculus

Existence, pathwise uniqueness, continuous-time martingale property, Doob $L^2$ maximal inequality,
algebraic linearity, and adapted operator-indicator calculus for
`ProbabilityTheory.IsCylindricalHSWienerIntegral` on a separable complete Hilbert driver space `U`
and complete Hilbert target space `H`.

## Main declarations

* `ProbabilityTheory.IsNormalCylindricalBrownian.exists_isCylindricalHSWienerIntegral`
* `ProbabilityTheory.IsCylindricalHSWienerIntegral.of_ae_eq`
* `ProbabilityTheory.IsCylindricalHSWienerIntegral.congr_integrand_ae`
* `ProbabilityTheory.IsCylindricalHSWienerIntegral.ae_forall_eq_of_ae_eq`
* `ProbabilityTheory.IsCylindricalHSWienerIntegral.mart_min`
* `ProbabilityTheory.IsCylindricalHSWienerIntegral.integral_sq_sSup_norm_le`
* `ProbabilityTheory.IsCylindricalHSWienerIntegral.wAdd`,
  `ProbabilityTheory.IsCylindricalHSWienerIntegral.wSmul`,
  `ProbabilityTheory.IsCylindricalHSWienerIntegral.wSub`
* `ProbabilityTheory.IsCylindricalHSWienerIntegral.indicator_Ioc_comp_left`,
  `ProbabilityTheory.IsCylindricalHSWienerIntegral.comp_left`,
  `ProbabilityTheory.IsCylindricalHSWienerIntegral.inner_const`
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped NNReal ENNReal InnerProductSpace Topology

namespace ProbabilityTheory

section WienerExistenceAndCalculus

variable {Ω κ U H : Type*} {mΩ : MeasurableSpace Ω}
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [TopologicalSpace.SeparableSpace U]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private lemma eLpNorm_two_toReal_sq {E : Type*} [NormedAddCommGroup E]
    {P : Measure Ω} {f : Ω → E} (hf : MemLp f 2 P) :
    (eLpNorm f 2 P).toReal ^ 2 = ∫ ω, ‖f ω‖ ^ 2 ∂P := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) ENNReal.ofNat_ne_top
    hf.aestronglyMeasurable]
  simp only [ENNReal.toReal_ofNat, one_div]
  rw [← ENNReal.toReal_rpow, ← Real.rpow_two, ← Real.rpow_mul ENNReal.toReal_nonneg]
  norm_num
  have hlin : (∫⁻ ω, ‖f ω‖ₑ ^ (2 : ℝ) ∂P) = ENNReal.ofReal (∫ ω, ‖f ω‖ ^ 2 ∂P) := by
    rw [ofReal_integral_eq_lintegral_ofReal hf.norm.integrable_sq
      (Eventually.of_forall fun _ ↦ sq_nonneg _)]
    congr 1; ext ω
    rw [ENNReal.rpow_two, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
  rw [show (∫⁻ ω, ‖f ω‖ₑ ^ (2 : ℕ) ∂P) = ∫⁻ ω, ‖f ω‖ₑ ^ (2 : ℝ) ∂P by
      congr 1; ext ω; exact (ENNReal.rpow_two _).symm,
    hlin, ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ sq_nonneg _)]

private lemma norm_toLp_sq_eq_integral {E : Type*} [NormedAddCommGroup E]
    {P : Measure Ω} {f : Ω → E} (hf : MemLp f 2 P) :
    ‖hf.toLp f‖ ^ 2 = ∫ ω, ‖f ω‖ ^ 2 ∂P := by
  rw [Lp.norm_toLp]; exact eLpNorm_two_toReal_sq hf

private lemma sq_sub_sq_bounds_of_tri {u v w δ : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w)
    (hδ : 0 < δ) (h1 : v ≤ u + w) (h2 : u ≤ v + w) :
    v ^ 2 ≤ (1 + δ) * u ^ 2 + (3 + δ⁻¹) * w ^ 2 ∧
      u ^ 2 ≤ v ^ 2 + δ * u ^ 2 + (3 + δ⁻¹) * w ^ 2 := by
  have h2uw : 2 * u * w ≤ δ * u ^ 2 + δ⁻¹ * w ^ 2 := by
    have hsq := sq_nonneg (δ * u - w)
    have hmul := mul_le_mul_of_nonneg_left
      (by nlinarith : 2 * δ * u * w ≤ δ ^ 2 * u ^ 2 + w ^ 2) (inv_nonneg.mpr hδ.le)
    have hne : δ ≠ 0 := hδ.ne'
    have hL : δ⁻¹ * (2 * δ * u * w) = 2 * u * w := by field_simp [hne]
    have hR : δ⁻¹ * (δ ^ 2 * u ^ 2 + w ^ 2) = δ * u ^ 2 + δ⁻¹ * w ^ 2 := by field_simp [hne]
    linarith
  have hv2 : v ^ 2 ≤ (u + w) ^ 2 := pow_le_pow_left₀ hv h1 2
  have hu2 : u ^ 2 ≤ (v + w) ^ 2 := pow_le_pow_left₀ hu h2 2
  have hvw : v * w ≤ (u + w) * w := mul_le_mul_of_nonneg_right h1 hw
  constructor <;> nlinarith [sq_nonneg w]

private lemma tendsto_of_sq_bounds {a c : ℕ → ℝ} {b : ℝ} (hb : 0 ≤ b)
    (hc : Tendsto c atTop (𝓝 0))
    (hbd : ∀ m (δ : ℝ), 0 < δ →
      a m ≤ (1 + δ) * b + (3 + δ⁻¹) * c m ∧ b ≤ a m + δ * b + (3 + δ⁻¹) * c m) :
    Tendsto a atTop (𝓝 b) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  let δ : ℝ := ε / (2 * (b + 1))
  have hδ : 0 < δ := by positivity
  have hlim_c : Tendsto (fun m ↦ (3 + δ⁻¹) * c m) atTop (𝓝 0) := by
    simpa using hc.const_mul (3 + δ⁻¹)
  obtain ⟨N, hN⟩ := (hlim_c.eventually (Iio_mem_nhds (by positivity : 0 < ε / 2)))
    |>.exists_forall_of_atTop
  refine ⟨N, fun m hm ↦ ?_⟩
  obtain ⟨h1, h2⟩ := hbd m δ hδ
  have hδb : δ * b < ε / 2 := by
    dsimp only [δ]
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * (b + 1))]
    nlinarith
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith [hN m hm]

private lemma integrable_hs_Icc_of_le {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    (e : HilbertBasis κ ℝ U) {T t : ℝ≥0} (ht : t ≤ T) {Φ : ℝ≥0 → Ω → (U →L[ℝ] H)}
    (hΦ_prog : IsStronglyProgressiveOn ℱ T Φ) (hΦ_hs : ∀ s ≤ T, ∀ ω, (Φ s ω).IsHilbertSchmidt)
    (hΦ_ae : ∀ᵐ ω ∂P, IntegrableOn (fun s : ℝ ↦ (Φ s.toNNReal ω).hilbertSchmidtNorm ^ 2) (Icc 0 T))
    (hΦ_int : Integrable (fun ω ↦
      ∫ s in Icc (0 : ℝ) T, (Φ s.toNNReal ω).hilbertSchmidtNorm ^ 2) P) :
    Integrable (fun ω ↦ ∫ s in Icc (0 : ℝ) t, (Φ s.toNNReal ω).hilbertSchmidtNorm ^ 2) P := by
  have hprog := isStronglyProgressiveOn_hilbertSchmidtNorm_sq e hΦ_prog hΦ_hs
  have hsm : AEStronglyMeasurable (fun ω ↦
      ∫ s in Icc (0 : ℝ) t, (Φ s.toNNReal ω).hilbertSchmidtNorm ^ 2) P :=
    (hprog.stronglyMeasurable_indicator_Icc.integral_prod_left'
      (μ := volume.restrict (Icc (0 : ℝ) t))).aestronglyMeasurable.congr
      (Eventually.of_forall fun ω ↦ setIntegral_congr_fun measurableSet_Icc fun s hs ↦ by
        dsimp only
        rw [Set.indicator_of_mem
          (⟨hs.1, hs.2.trans (NNReal.coe_le_coe.mpr ht)⟩ : s ∈ Icc (0 : ℝ) T)])
  exact hΦ_int.mono' hsm (hΦ_ae.mono fun ω hω ↦ by
    rw [Real.norm_of_nonneg (setIntegral_nonneg measurableSet_Icc fun _ _ ↦ sq_nonneg _)]
    exact setIntegral_mono_set hω (Eventually.of_forall fun _ ↦ sq_nonneg _)
      (Eventually.of_forall (Icc_subset_Icc_right (NNReal.coe_le_coe.mpr ht))))

private lemma tendsto_hs_stepApprox_restrict {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    (e : HilbertBasis κ ℝ U) {T t : ℝ≥0} (ht : t ≤ T) {Φ : ℝ≥0 → Ω → (U →L[ℝ] H)}
    (hΦ_prog : IsStronglyProgressiveOn ℱ T Φ) (hΦ_hs : ∀ s ≤ T, ∀ ω, (Φ s ω).IsHilbertSchmidt)
    (hΦ_ae : ∀ᵐ ω ∂P, IntegrableOn (fun s : ℝ ↦ (Φ s.toNNReal ω).hilbertSchmidtNorm ^ 2) (Icc 0 T))
    (hΦ_int : Integrable (fun ω ↦
      ∫ s in Icc (0 : ℝ) T, (Φ s.toNNReal ω).hilbertSchmidtNorm ^ 2) P)
    {n : ℕ → ℕ} {F : ℕ → Finset κ} {τ : ℕ → ℕ → ℝ≥0} {Ψ : ℕ → ℕ → Ω → (U →L[ℝ] H)}
    (hτ : ∀ m, MonotoneOn (τ m) (Iic (n m)))
    (hΨm : ∀ m, ∀ i < n m, ∀ k ∈ F m, StronglyMeasurable[ℱ (τ m i)] (fun ω ↦ Ψ m i ω (e k)))
    (hΨ₂ : ∀ m, ∀ i < n m, ∀ k ∈ F m, MemLp (fun ω ↦ Ψ m i ω (e k)) 2 P)
    (hlim : Tendsto (fun m ↦ ∫ ω, (∫ s in Icc (0 : ℝ) T,
      (Φ s.toNNReal ω - hsStepApprox e (F m) (τ m) (Ψ m) (n m) s ω).hilbertSchmidtNorm ^ 2) ∂P)
      atTop (𝓝 0)) :
    Tendsto (fun m ↦ ∫ ω, (∫ s in Icc (0 : ℝ) t,
      (Φ s.toNNReal ω - hsStepApprox e (F m) (τ m) (Ψ m) (n m) s ω).hilbertSchmidtNorm ^ 2) ∂P)
      atTop (𝓝 0) := by
  refine squeeze_zero (fun _ ↦ integral_nonneg fun _ ↦
    setIntegral_nonneg measurableSet_Icc fun _ _ ↦ sq_nonneg _) (fun m ↦ ?_) hlim
  obtain ⟨hT_ae, hT_int⟩ := integrable_hs_sub_stepApprox e le_rfl hΦ_prog hΦ_hs hΦ_ae hΦ_int
    (hτ m) (hΨm m) (hΨ₂ m)
  obtain ⟨_, ht_int⟩ := integrable_hs_sub_stepApprox e ht hΦ_prog hΦ_hs hΦ_ae hΦ_int
    (hτ m) (hΨm m) (hΨ₂ m)
  exact integral_mono_ae ht_int hT_int (hT_ae.mono fun ω hω ↦
    setIntegral_mono_set hω (Eventually.of_forall fun _ ↦ sq_nonneg _)
      (Eventually.of_forall (Icc_subset_Icc_right (NNReal.coe_le_coe.mpr ht))))

private lemma integral_norm_sub_sq_elem_le {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {β : κ → ℝ≥0 → Ω → ℝ} (hβ : IsCylindricalPreBrownian ℱ β P)
    (e : HilbertBasis κ ℝ U) {T t : ℝ≥0} (ht : t ≤ T)
    {Φ : ℝ≥0 → Ω → (U →L[ℝ] H)} (hΦ_prog : IsStronglyProgressiveOn ℱ T Φ)
    (hΦ_hs : ∀ s ≤ T, ∀ ω, (Φ s ω).IsHilbertSchmidt)
    (hΦ_ae : ∀ᵐ ω ∂P, IntegrableOn (fun s : ℝ ↦ (Φ s.toNNReal ω).hilbertSchmidtNorm ^ 2) (Icc 0 T))
    (hΦ_int : Integrable (fun ω ↦
      ∫ s in Icc (0 : ℝ) T, (Φ s.toNNReal ω).hilbertSchmidtNorm ^ 2) P)
    {n₁ n₂ : ℕ} {F₁ F₂ : Finset κ} {τ₁ τ₂ : ℕ → ℝ≥0}
    (hτ₁ : MonotoneOn τ₁ (Iic n₁)) (hτ₂ : MonotoneOn τ₂ (Iic n₂))
    {Ψ₁ Ψ₂ : ℕ → Ω → (U →L[ℝ] H)}
    (hΨ₁m : ∀ i < n₁, ∀ k ∈ F₁, StronglyMeasurable[ℱ (τ₁ i)] (fun ω ↦ Ψ₁ i ω (e k)))
    (hΨ₁₂ : ∀ i < n₁, ∀ k ∈ F₁, MemLp (fun ω ↦ Ψ₁ i ω (e k)) 2 P)
    (hΨ₂m : ∀ i < n₂, ∀ k ∈ F₂, StronglyMeasurable[ℱ (τ₂ i)] (fun ω ↦ Ψ₂ i ω (e k)))
    (hΨ₂₂ : ∀ i < n₂, ∀ k ∈ F₂, MemLp (fun ω ↦ Ψ₂ i ω (e k)) 2 P) :
    ∫ ω, ‖cylindricalElemIntegral e β (fun i ↦ min (τ₁ i) t) Ψ₁ F₁ n₁ ω -
        cylindricalElemIntegral e β (fun i ↦ min (τ₂ i) t) Ψ₂ F₂ n₂ ω‖ ^ 2 ∂P ≤
      2 * (∫ ω, (∫ s in Icc (0 : ℝ) t,
          (Φ s.toNNReal ω - hsStepApprox e F₁ τ₁ Ψ₁ n₁ s ω).hilbertSchmidtNorm ^ 2) ∂P) +
      2 * (∫ ω, (∫ s in Icc (0 : ℝ) t,
          (Φ s.toNNReal ω - hsStepApprox e F₂ τ₂ Ψ₂ n₂ s ω).hilbertSchmidtNorm ^ 2) ∂P) := by
  rw [hβ.integral_norm_sub_sq_cylindricalElemIntegral e t hτ₁ hτ₂ hΨ₁m hΨ₁₂ hΨ₂m hΨ₂₂]
  obtain ⟨h1_ae, h1_int⟩ :=
    integrable_hs_sub_stepApprox e ht hΦ_prog hΦ_hs hΦ_ae hΦ_int hτ₁ hΨ₁m hΨ₁₂
  obtain ⟨h2_ae, h2_int⟩ :=
    integrable_hs_sub_stepApprox e ht hΦ_prog hΦ_hs hΦ_ae hΦ_int hτ₂ hΨ₂m hΨ₂₂
  have hdiff_int := integrable_hsStepApprox_sub_sq e t hτ₁ hτ₂ hΨ₁m hΨ₁₂ hΨ₂m hΨ₂₂
  rw [← integral_const_mul, ← integral_const_mul,
    ← integral_add (h1_int.const_mul 2) (h2_int.const_mul 2)]
  refine integral_mono_ae hdiff_int ((h1_int.const_mul 2).fun_add (h2_int.const_mul 2)) ?_
  filter_upwards [h1_ae, h2_ae] with ω h1ω h2ω
  rw [← integral_const_mul, ← integral_const_mul,
    ← integral_add (h1ω.const_mul 2) (h2ω.const_mul 2)]
  by_cases hdi : IntegrableOn (fun s : ℝ ↦
      (hsStepApprox e F₁ τ₁ Ψ₁ n₁ s ω -
        hsStepApprox e F₂ τ₂ Ψ₂ n₂ s ω).hilbertSchmidtNorm ^ 2) (Icc (0 : ℝ) t) volume
  · refine setIntegral_mono_on hdi ((h1ω.const_mul 2).fun_add (h2ω.const_mul 2))
      measurableSet_Icc fun s hs ↦ ?_
    have hhsΦ := hΦ_hs s.toNNReal ((Real.toNNReal_le_iff_le_coe.mpr hs.2).trans ht) ω
    have hhs1 := hsStepApprox_isHilbertSchmidt e F₁ τ₁ Ψ₁ n₁ s ω
    have hhs2 := hsStepApprox_isHilbertSchmidt e F₂ τ₂ Ψ₂ n₂ s ω
    have heq : hsStepApprox e F₁ τ₁ Ψ₁ n₁ s ω - hsStepApprox e F₂ τ₂ Ψ₂ n₂ s ω =
        (Φ s.toNNReal ω - hsStepApprox e F₂ τ₂ Ψ₂ n₂ s ω) -
        (Φ s.toNNReal ω - hsStepApprox e F₁ τ₁ Ψ₁ n₁ s ω) := by abel
    rw [heq]
    linarith [hilbertSchmidtNorm_sub_sq_le e (hhsΦ.sub hhs2) (hhsΦ.sub hhs1)]
  · rw [integral_undef hdi]
    exact setIntegral_nonneg measurableSet_Icc fun _ _ ↦ by positivity

omit [InnerProductSpace ℝ H] [CompleteSpace H] in
private lemma integral_norm_sub_sq_tri_le {P : Measure Ω} {f g h : Ω → H}
    (hf : MemLp f 2 P) (hg : MemLp g 2 P) (hh : MemLp h 2 P) :
    ∫ ω, ‖f ω - h ω‖ ^ 2 ∂P ≤
      2 * (∫ ω, ‖f ω - g ω‖ ^ 2 ∂P) + 2 * (∫ ω, ‖g ω - h ω‖ ^ 2 ∂P) := by
  have h1 : Integrable (fun ω ↦ ‖f ω - g ω‖ ^ 2) P := (hf.sub hg).norm.integrable_sq
  have h2 : Integrable (fun ω ↦ ‖g ω - h ω‖ ^ 2) P := (hg.sub hh).norm.integrable_sq
  have h0 : Integrable (fun ω ↦ ‖f ω - h ω‖ ^ 2) P := (hf.sub hh).norm.integrable_sq
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add (h1.const_mul 2) (h2.const_mul 2)]
  refine integral_mono h0 ((h1.const_mul 2).fun_add (h2.const_mul 2)) fun ω ↦ ?_
  have htri : ‖f ω - h ω‖ ≤ ‖f ω - g ω‖ + ‖g ω - h ω‖ := by
    simpa [sub_add_sub_cancel] using norm_add_le (f ω - g ω) (g ω - h ω)
  nlinarith [sq_nonneg (‖f ω - g ω‖ - ‖g ω - h ω‖), norm_nonneg (f ω - h ω)]

/-- **Existence of the cylindrical Hilbert–Schmidt Wiener integral** (with everywhere-continuous
martingale paths on `ℝ≥0` stopped at `T`): under a normal cylindrical Brownian motion `(ℱ, β, P)`,
every strongly progressive Hilbert–Schmidt integrand `Φ ∈ L^2([0, T] × Ω; L_2(U, H))` admits an
everywhere-continuous `ℱ`-martingale `I` on `ℝ≥0` satisfying `IsCylindricalHSWienerIntegral` and
`I t ω = I (min t T) ω`. -/
theorem IsNormalCylindricalBrownian.exists_isCylindricalHSWienerIntegral
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {β : κ → ℝ≥0 → Ω → ℝ}
    (hβ : IsNormalCylindricalBrownian ℱ β P) (e : HilbertBasis κ ℝ U) (T : ℝ≥0)
    {Φ : ℝ≥0 → Ω → (U →L[ℝ] H)} (hΦ_prog : IsStronglyProgressiveOn ℱ T Φ)
    (hΦ_hs : ∀ t ≤ T, ∀ ω, (Φ t ω).IsHilbertSchmidt)
    (hΦ_ae : ∀ᵐ ω ∂P, IntegrableOn (fun s : ℝ ↦ (Φ s.toNNReal ω).hilbertSchmidtNorm ^ 2) (Icc 0 T))
    (hΦ_int : Integrable (fun ω ↦
      ∫ s in Icc (0 : ℝ) T, (Φ s.toNNReal ω).hilbertSchmidtNorm ^ 2) P) :
    ∃ I : ℝ≥0 → Ω → H,
      IsCylindricalHSWienerIntegral ℱ P β e T Φ I ∧
      Martingale I ℱ P ∧ (∀ ω, Continuous (fun t ↦ I t ω)) ∧
      (∀ t ω, I t ω = I (min t T) ω) := by
  classical
  let _ : IsProbabilityMeasure P := hβ.isProbabilityMeasure
  obtain ⟨n, F, τ, Ψ, hτ, _, hΨm, hΨ₂, _, hlim⟩ :=
    hβ.exists_hsStepApprox_tendsto e T hΦ_prog hΦ_hs hΦ_ae hΦ_int
  let M : ℕ → ℝ≥0 → Ω → H := fun m t ω ↦
    cylindricalElemIntegral e β (fun i ↦ min (τ m i) (min t T)) (Ψ m) (F m) (n m) ω
  have hM_mart_cont (m : ℕ) :=
    hβ.martingale_cylindricalElemIntegral_min e T (hτ m) (hΨm m) (hΨ₂ m)
  have hM_mem_mean (m : ℕ) (t : ℝ≥0) :=
    hβ.isCylindricalPreBrownian.memLp_and_integral_cylindricalElemIntegral_min e (min t T)
      (hτ m) (hΨm m) (hΨ₂ m)
  have hM_mem (m : ℕ) (t : ℝ≥0) : MemLp (M m t) 2 P := (hM_mem_mean m t).1
  have hlim_le {t : ℝ≥0} (ht : t ≤ T) :=
    tendsto_hs_stepApprox_restrict e ht hΦ_prog hΦ_hs hΦ_ae hΦ_int hτ hΨm hΨ₂ hlim
  have hM_cauchy (t : ℝ≥0) : CauchySeq (fun m ↦ (hM_mem m t).toLp (M m t)) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := ((hlim_le (min_le_right t T)).eventually
      (Iio_mem_nhds (by positivity : 0 < ε ^ 2 / 4))).exists_forall_of_atTop
    refine ⟨N, fun m₁ hm₁ m₂ hm₂ ↦ ?_⟩
    have hdist_sq : dist ((hM_mem m₁ t).toLp (M m₁ t)) ((hM_mem m₂ t).toLp (M m₂ t)) ^ 2 =
        ∫ ω, ‖M m₁ t ω - M m₂ t ω‖ ^ 2 ∂P := by
      rw [dist_eq_norm, ← MemLp.toLp_sub]; exact norm_toLp_sq_eq_integral _
    have hle := integral_norm_sub_sq_elem_le hβ.isCylindricalPreBrownian e (min_le_right t T)
      hΦ_prog hΦ_hs hΦ_ae hΦ_int (hτ m₁) (hτ m₂) (hΨm m₁) (hΨ₂ m₁) (hΨm m₂) (hΨ₂ m₂)
    have hlt : dist ((hM_mem m₁ t).toLp (M m₁ t)) ((hM_mem m₂ t).toLp (M m₂ t)) ^ 2 < ε ^ 2 := by
      rw [hdist_sq]; linarith [hN m₁ hm₁, hN m₂ hm₂]
    nlinarith [dist_nonneg (x := (hM_mem m₁ t).toLp (M m₁ t)) (y := (hM_mem m₂ t).toLp (M m₂ t))]
  have _ : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨one_le_two⟩
  obtain ⟨I₀, hI₀_mart, _, hI₀_lim, _, _, _, hI₀_path⟩ :=
    exists_continuous_martingale_of_cauchySeq_Lp (p := 2) (fun m ↦ (hM_mart_cont m).1)
      (fun m ↦ Eventually.of_forall (hM_mart_cont m).2) hM_mem hM_cauchy
  have hM_L2 (t : ℝ≥0) : Tendsto (fun m ↦ ∫ ω, ‖M m t ω - I₀ t ω‖ ^ 2 ∂P) atTop (𝓝 0) := by
    have hsq : Tendsto (fun m ↦ (eLpNorm (M m t - I₀ t) 2 P).toReal ^ 2) atTop (𝓝 0) := by
      have h1 := ((ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp
        (hI₀_lim t).2).pow 2
      change Tendsto (fun m ↦ (eLpNorm (M m t - I₀ t) 2 P).toReal ^ 2) atTop
        (𝓝 ((0 : ℝ≥0∞).toReal ^ 2)) at h1
      simpa only [ENNReal.toReal_zero, zero_pow two_ne_zero] using h1
    exact hsq.congr fun m ↦ eLpNorm_two_toReal_sq ((hM_mem m t).sub (hI₀_lim t).1)
  have hI₀_zero : I₀ 0 =ᵐ[P] 0 := by
    have h0 : ∫ ω, ‖I₀ 0 ω‖ ^ 2 ∂P = 0 := by
      have ht := hM_L2 0
      have hconst : (fun m ↦ ∫ ω, ‖M m 0 ω - I₀ 0 ω‖ ^ 2 ∂P) =
          fun _ ↦ ∫ ω, ‖I₀ 0 ω‖ ^ 2 ∂P := by
        ext m; exact integral_congr_ae (Eventually.of_forall fun ω ↦ by
          simp [M, cylindricalElemIntegral_apply])
      rw [hconst] at ht; exact tendsto_nhds_unique tendsto_const_nhds ht
    filter_upwards [(integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun _ ↦ sq_nonneg _)
      (hI₀_lim 0).1.norm.integrable_sq).mp h0] with ω hω
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hω)
  -- Zero out the mΩ-measurable null set where I₀ fails continuity or I₀ 0 = 0, and stop at T.
  let bad : Set Ω := {ω | ¬ (Continuous (fun t ↦ I₀ t ω) ∧ I₀ 0 ω = 0)}
  have hbad_zero : P bad = 0 := by
    rw [← ae_iff]; filter_upwards [hI₀_path, hI₀_zero] with ω hω hω0; exact ⟨hω.1, hω0⟩
  let N : Set Ω := toMeasurable P bad
  have hN_zero : P N = 0 := by rw [measure_toMeasurable]; exact hbad_zero
  have hN_F0 : MeasurableSet[ℱ 0] N :=
    hβ.measurableSet_zero_of_null (measurableSet_toMeasurable P bad) hN_zero
  let I : ℝ≥0 → Ω → H := fun t ω ↦ if ω ∈ N then 0 else I₀ (min t T) ω
  have hI_cont (ω : Ω) : Continuous (fun t ↦ I t ω) := by
    by_cases hω : ω ∈ N
    · simp only [I, hω, ↓reduceIte]; exact continuous_const
    · simp only [I, hω, ↓reduceIte]
      have hgood : Continuous (fun t ↦ I₀ t ω) ∧ I₀ 0 ω = 0 := by
        by_contra hnot; exact hω (subset_toMeasurable P bad hnot)
      exact hgood.1.comp (continuous_id.min continuous_const)
  have hI_zero (ω : Ω) : I 0 ω = 0 := by
    by_cases hω : ω ∈ N
    · simp [I, hω]
    · simp only [I, hω, ↓reduceIte, zero_min]
      by_contra hnot; exact hω (subset_toMeasurable P bad fun h ↦ hnot h.2)
  have hI_stop (t : ℝ≥0) (ω : Ω) : I t ω = I (min t T) ω := by simp [I]
  have hI_adapt : StronglyAdapted ℱ I := fun t ↦ by
    have hsm0 : StronglyMeasurable[ℱ t] (I₀ (min t T)) :=
      (hI₀_mart.stronglyAdapted (min t T)).mono (ℱ.mono (min_le_left t T))
    have heq : I t = Nᶜ.indicator (I₀ (min t T)) := by
      ext ω; by_cases hω : ω ∈ N <;> simp [I, hω]
    rw [heq]; exact hsm0.indicator ((ℱ.mono zero_le N hN_F0).compl)
  have hI_ae_min (t : ℝ≥0) : I t =ᵐ[P] I₀ (min t T) := by
    have hnotN : ∀ᵐ ω ∂P, ω ∉ N := by rw [ae_iff]; simpa using hN_zero
    filter_upwards [hnotN] with ω hω; simp [I, hω]
  have hI_ae {t : ℝ≥0} (ht : t ≤ T) : I t =ᵐ[P] I₀ t := by
    simpa [min_eq_left ht] using hI_ae_min t
  have hI_mart : Martingale I ℱ P := by
    have hint (t : ℝ≥0) : Integrable (I t) P :=
      (hI₀_mart.integrable (min t T)).congr (hI_ae_min t).symm
    refine (hI_adapt.martingale_iff_setIntegral_eq hint).mpr fun s t hst A hA ↦ ?_
    rw [setIntegral_congr_ae (ℱ.le s A hA) ((hI_ae_min t).mono fun ω hω _ ↦ hω),
      setIntegral_congr_ae (ℱ.le s A hA) ((hI_ae_min s).mono fun ω hω _ ↦ hω)]
    rcases le_total s T with hsT | hTs
    · rw [min_eq_left hsT]; exact hI₀_mart.setIntegral_eq (le_min hst hsT) hA
    · rw [min_eq_right hTs, min_eq_right (hTs.trans hst)]
  have hI_mem (t : ℝ≥0) : MemLp (I t) 2 P := (hI₀_lim (min t T)).1.ae_eq (hI_ae_min t).symm
  have hI_sup : HasContinuousSupMoment ℱ P T 2 I :=
    ⟨fun t _ ↦ hI_adapt t, fun ω ↦ (hI_cont ω).continuousOn,
      (memLp_and_integral_sq_sSup_norm_Iic_le_of_martingale T hI_mart
        (fun ω ↦ (hI_cont ω).continuousOn) (hI_mem T)).1⟩
  have hM_L2_I {t : ℝ≥0} (ht : t ≤ T) :
      Tendsto (fun m ↦ ∫ ω, ‖M m t ω - I t ω‖ ^ 2 ∂P) atTop (𝓝 0) :=
    (hM_L2 t).congr fun m ↦ integral_congr_ae ((hI_ae ht).mono fun ω hω ↦ by simp [hω])
  have hI_mean (t : ℝ≥0) (ht : t ≤ T) : ∫ ω, I t ω ∂P = 0 := by
    have hL1 : Tendsto (fun m ↦ ∫ ω, M m t ω ∂P) atTop (𝓝 (∫ ω, I t ω ∂P)) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      let δ : ℝ := ε / 2
      have hδ : 0 < δ := by positivity
      have hlim_e : Tendsto (fun m ↦ (4 * δ)⁻¹ * ∫ ω, ‖M m t ω - I t ω‖ ^ 2 ∂P) atTop (𝓝 0) := by
        simpa using (hM_L2_I ht).const_mul (4 * δ)⁻¹
      obtain ⟨N', hN'⟩ := (hlim_e.eventually (Iio_mem_nhds hδ)).exists_forall_of_atTop
      refine ⟨N', fun m hm ↦ ?_⟩
      rw [dist_eq_norm,
        ← integral_sub ((hM_mem m t).integrable one_le_two) ((hI_mem t).integrable one_le_two)]
      have hsub_int : Integrable (fun ω ↦ ‖M m t ω - I t ω‖) P :=
        ((hM_mem m t).sub (hI_mem t)).norm.integrable one_le_two
      have hsq_int : Integrable (fun ω ↦ ‖M m t ω - I t ω‖ ^ 2) P :=
        ((hM_mem m t).sub (hI_mem t)).norm.integrable_sq
      have hle : ∫ ω, ‖M m t ω - I t ω‖ ∂P ≤
          δ + (4 * δ)⁻¹ * ∫ ω, ‖M m t ω - I t ω‖ ^ 2 ∂P := by
        have hrhs : ∫ ω, (δ + (4 * δ)⁻¹ * ‖M m t ω - I t ω‖ ^ 2) ∂P =
            δ + (4 * δ)⁻¹ * ∫ ω, ‖M m t ω - I t ω‖ ^ 2 ∂P := by
          rw [integral_add (integrable_const δ) (hsq_int.const_mul _), integral_const,
            probReal_univ, one_smul, integral_const_mul]
        rw [← hrhs]
        refine integral_mono hsub_int
          ((integrable_const δ).fun_add (hsq_int.const_mul _)) fun ω ↦ ?_
        have hsq := sq_nonneg (2 * δ - ‖M m t ω - I t ω‖)
        have hmul := mul_le_mul_of_nonneg_left
          (by nlinarith : 4 * δ * ‖M m t ω - I t ω‖ ≤ 4 * δ ^ 2 + ‖M m t ω - I t ω‖ ^ 2)
          (inv_nonneg.mpr (by positivity : (0 : ℝ) ≤ 4 * δ))
        have hne : (4 * δ : ℝ) ≠ 0 := by positivity
        have hL : (4 * δ)⁻¹ * (4 * δ * ‖M m t ω - I t ω‖) = ‖M m t ω - I t ω‖ := by
          field_simp [hne]
        have hR : (4 * δ)⁻¹ * (4 * δ ^ 2 + ‖M m t ω - I t ω‖ ^ 2) =
            δ + (4 * δ)⁻¹ * ‖M m t ω - I t ω‖ ^ 2 := by field_simp [hne]
        linarith
      have hlt' : (4 * δ)⁻¹ * ∫ ω, ‖M m t ω - I t ω‖ ^ 2 ∂P < δ := hN' m hm
      dsimp only [δ] at hle hlt'
      exact (norm_integral_le_integral_norm _).trans_lt (by linarith)
    have hM0 (m : ℕ) : ∫ ω, M m t ω ∂P = 0 := (hM_mem_mean m t).2
    simp_rw [hM0] at hL1
    exact tendsto_nhds_unique hL1 tendsto_const_nhds
  have hI_iso (t : ℝ≥0) (ht : t ≤ T) :
      ∫ ω, ‖I t ω‖ ^ 2 ∂P =
        ∫ ω, (∫ s in Icc (0 : ℝ) t, (Φ s.toNNReal ω).hilbertSchmidtNorm ^ 2) ∂P := by
    have hM_norm_t : Tendsto (fun m ↦ ∫ ω, ‖M m t ω‖ ^ 2 ∂P) atTop (𝓝 (∫ ω, ‖I t ω‖ ^ 2 ∂P)) := by
      have hlim_Lp : Tendsto (fun m ↦ (hM_mem m t).toLp (M m t)) atTop
          (𝓝 ((hI_mem t).toLp (I t))) := by
        rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm'' _ (fun m ↦ hM_mem m t) _ (hI_mem t)]
        exact (hI₀_lim t).2.congr fun m ↦
          eLpNorm_congr_ae ((hI_ae ht).mono fun ω hω ↦ by dsimp only [Pi.sub_apply, M]; rw [hω])
      simpa only [norm_toLp_sq_eq_integral (hM_mem _ t), norm_toLp_sq_eq_integral (hI_mem t)] using
        hlim_Lp.norm.pow 2
    have hM_iso (m : ℕ) : ∫ ω, ‖M m t ω‖ ^ 2 ∂P =
        ∫ ω, (∫ s in Icc (0 : ℝ) t,
          (hsStepApprox e (F m) (τ m) (Ψ m) (n m) s ω).hilbertSchmidtNorm ^ 2) ∂P := by
      have h0 := hβ.isCylindricalPreBrownian.integral_norm_sub_sq_cylindricalElemIntegral e t
        (F₂ := ∅) (Ψ₂ := fun _ _ ↦ 0)
        (hτ m) (fun _ _ _ _ _ ↦ le_rfl : MonotoneOn (fun _ ↦ (0 : ℝ≥0)) (Iic 0))
        (hΨm m) (hΨ₂ m) (fun _ h ↦ (Nat.not_lt_zero _ h).elim)
        (fun _ h ↦ (Nat.not_lt_zero _ h).elim)
      simpa [M, min_eq_left ht, cylindricalElemIntegral_zero, hsStepApprox_def] using h0
    have hΦt_int := integrable_hs_Icc_of_le e ht hΦ_prog hΦ_hs hΦ_ae hΦ_int
    have hstep_t : Tendsto (fun m ↦ ∫ ω, (∫ s in Icc (0 : ℝ) t,
        (hsStepApprox e (F m) (τ m) (Ψ m) (n m) s ω).hilbertSchmidtNorm ^ 2) ∂P) atTop
        (𝓝 (∫ ω, (∫ s in Icc (0 : ℝ) t, (Φ s.toNNReal ω).hilbertSchmidtNorm ^ 2) ∂P)) := by
      refine tendsto_of_sq_bounds
        (integral_nonneg fun _ ↦ setIntegral_nonneg measurableSet_Icc fun _ _ ↦ sq_nonneg _)
        (hlim_le ht) fun m δ hδ ↦ ?_
      obtain ⟨hsub_ae, hsub_int⟩ := integrable_hs_sub_stepApprox e ht hΦ_prog hΦ_hs hΦ_ae hΦ_int
        (hτ m) (hΨm m) (hΨ₂ m)
      have hstep_int : Integrable (fun ω ↦ ∫ s in Icc (0 : ℝ) t,
          (hsStepApprox e (F m) (τ m) (Ψ m) (n m) s ω).hilbertSchmidtNorm ^ 2) P := by
        simp_rw [integral_hilbertSchmidtNorm_sq_hsStepApprox e _ (hτ m) _ t]
        exact integrable_finsetSum _ fun i hi ↦ (integrable_finsetSum _ fun k hk ↦
          (hΨ₂ m i (Finset.mem_range.mp hi) k hk).norm.integrable_sq).const_mul _
      have hpt {ω : Ω} {s : ℝ} (hs : s ∈ Icc (0 : ℝ) t) :
          (hsStepApprox e (F m) (τ m) (Ψ m) (n m) s ω).hilbertSchmidtNorm ^ 2 ≤
            (1 + δ) * (Φ s.toNNReal ω).hilbertSchmidtNorm ^ 2 +
            (3 + δ⁻¹) * (Φ s.toNNReal ω -
              hsStepApprox e (F m) (τ m) (Ψ m) (n m) s ω).hilbertSchmidtNorm ^ 2 ∧
          (Φ s.toNNReal ω).hilbertSchmidtNorm ^ 2 ≤
            (hsStepApprox e (F m) (τ m) (Ψ m) (n m) s ω).hilbertSchmidtNorm ^ 2 +
            δ * (Φ s.toNNReal ω).hilbertSchmidtNorm ^ 2 +
            (3 + δ⁻¹) * (Φ s.toNNReal ω -
              hsStepApprox e (F m) (τ m) (Ψ m) (n m) s ω).hilbertSchmidtNorm ^ 2 := by
        have hhsΦ := hΦ_hs s.toNNReal ((Real.toNNReal_le_iff_le_coe.mpr hs.2).trans ht) ω
        have hhsS := hsStepApprox_isHilbertSchmidt e (F m) (τ m) (Ψ m) (n m) s ω
        have hneg : (-(Φ s.toNNReal ω -
            hsStepApprox e (F m) (τ m) (Ψ m) (n m) s ω)).hilbertSchmidtNorm =
            (Φ s.toNNReal ω - hsStepApprox e (F m) (τ m) (Ψ m) (n m) s ω).hilbertSchmidtNorm := by
          rw [← neg_one_smul ℝ, ContinuousLinearMap.hilbertSchmidtNorm_smul]; simp
        have htri1 : (hsStepApprox e (F m) (τ m) (Ψ m) (n m) s ω).hilbertSchmidtNorm ≤
            (Φ s.toNNReal ω).hilbertSchmidtNorm +
            (Φ s.toNNReal ω - hsStepApprox e (F m) (τ m) (Ψ m) (n m) s ω).hilbertSchmidtNorm := by
          have heq : Φ s.toNNReal ω + -(Φ s.toNNReal ω -
              hsStepApprox e (F m) (τ m) (Ψ m) (n m) s ω) =
              hsStepApprox e (F m) (τ m) (Ψ m) (n m) s ω := by abel
          have h := hilbertSchmidtNorm_add_le e hhsΦ (hhsΦ.sub hhsS).neg
          rwa [heq, hneg] at h
        have htri2 : (Φ s.toNNReal ω).hilbertSchmidtNorm ≤
            (hsStepApprox e (F m) (τ m) (Ψ m) (n m) s ω).hilbertSchmidtNorm +
            (Φ s.toNNReal ω - hsStepApprox e (F m) (τ m) (Ψ m) (n m) s ω).hilbertSchmidtNorm := by
          simpa [add_sub_cancel] using hilbertSchmidtNorm_add_le e hhsS (hhsΦ.sub hhsS)
        exact sq_sub_sq_bounds_of_tri (ContinuousLinearMap.hilbertSchmidtNorm_nonneg _)
          (ContinuousLinearMap.hilbertSchmidtNorm_nonneg _)
          (ContinuousLinearMap.hilbertSchmidtNorm_nonneg _) hδ htri1 htri2
      constructor
      · rw [← integral_const_mul, ← integral_const_mul,
          ← integral_add (hΦt_int.const_mul (1 + δ)) (hsub_int.const_mul (3 + δ⁻¹))]
        refine integral_mono_ae hstep_int
          ((hΦt_int.const_mul (1 + δ)).fun_add (hsub_int.const_mul (3 + δ⁻¹))) ?_
        filter_upwards [hΦ_ae, hsub_ae] with ω hω hsubω
        have hωt := hω.mono_set (Icc_subset_Icc_right (NNReal.coe_le_coe.mpr ht))
        rw [← integral_const_mul, ← integral_const_mul,
          ← integral_add (hωt.const_mul (1 + δ)) (hsubω.const_mul (3 + δ⁻¹))]
        exact setIntegral_mono_on
          (integrableOn_hilbertSchmidtNorm_sq_hsStepApprox e (F m) (τ m) (Ψ m) (n m) t ω)
          ((hωt.const_mul (1 + δ)).fun_add (hsubω.const_mul (3 + δ⁻¹))) measurableSet_Icc
          fun s hs ↦ (hpt hs).1
      · rw [← integral_const_mul, ← integral_const_mul,
          ← integral_add hstep_int (hΦt_int.const_mul δ),
          ← integral_add (hstep_int.fun_add (hΦt_int.const_mul δ)) (hsub_int.const_mul (3 + δ⁻¹))]
        refine integral_mono_ae hΦt_int
          ((hstep_int.fun_add (hΦt_int.const_mul δ)).fun_add (hsub_int.const_mul (3 + δ⁻¹))) ?_
        filter_upwards [hΦ_ae, hsub_ae] with ω hω hsubω
        have hωt := hω.mono_set (Icc_subset_Icc_right (NNReal.coe_le_coe.mpr ht))
        have hSω := integrableOn_hilbertSchmidtNorm_sq_hsStepApprox e (F m) (τ m) (Ψ m) (n m) t ω
        rw [← integral_const_mul, ← integral_const_mul, ← integral_add hSω (hωt.const_mul δ),
          ← integral_add (hSω.fun_add (hωt.const_mul δ)) (hsubω.const_mul (3 + δ⁻¹))]
        exact setIntegral_mono_on hωt
          ((hSω.fun_add (hωt.const_mul δ)).fun_add (hsubω.const_mul (3 + δ⁻¹))) measurableSet_Icc
          fun s hs ↦ (hpt hs).2
    simp_rw [hM_iso] at hM_norm_t
    exact tendsto_nhds_unique hM_norm_t hstep_t
  have hI_elem : ∀ t ≤ T, ∀ (n' : ℕ → ℕ) (F' : ℕ → Finset κ) (τ' : ℕ → ℕ → ℝ≥0)
      (Ψ' : ℕ → ℕ → Ω → (U →L[ℝ] H)),
      (∀ m, MonotoneOn (τ' m) (Iic (n' m))) →
      (∀ m, ∀ i < n' m, ∀ k ∈ F' m, StronglyMeasurable[ℱ (τ' m i)] (fun ω ↦ Ψ' m i ω (e k))) →
      (∀ m, ∀ i < n' m, ∀ k ∈ F' m, MemLp (fun ω ↦ Ψ' m i ω (e k)) 2 P) →
      Tendsto (fun m ↦ ∫ ω, (∫ s in Icc (0 : ℝ) t,
        (Φ s.toNNReal ω -
          hsStepApprox e (F' m) (τ' m) (Ψ' m) (n' m) s ω).hilbertSchmidtNorm ^ 2) ∂P)
        atTop (𝓝 0) →
      Tendsto (fun m ↦ ∫ ω,
        ‖cylindricalElemIntegral e β (fun i ↦ min (τ' m i) t) (Ψ' m) (F' m) (n' m) ω -
          I t ω‖ ^ 2 ∂P)
        atTop (𝓝 0) := by
    intro t ht n' F' τ' Ψ' hτ' hΨ'm hΨ'₂ hlim'
    have hdiff_t : Tendsto (fun m ↦ ∫ ω,
        ‖cylindricalElemIntegral e β (fun i ↦ min (τ' m i) t) (Ψ' m) (F' m) (n' m) ω -
          M m t ω‖ ^ 2 ∂P) atTop (𝓝 0) := by
      refine squeeze_zero (fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) (fun m ↦ ?_)
        (by simpa using (hlim'.const_mul 2).add ((hlim_le ht).const_mul 2))
      simpa only [M, min_eq_left ht] using integral_norm_sub_sq_elem_le hβ.isCylindricalPreBrownian
        e ht hΦ_prog hΦ_hs hΦ_ae hΦ_int (hτ' m) (hτ m) (hΨ'm m) (hΨ'₂ m) (hΨm m) (hΨ₂ m)
    refine squeeze_zero (fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) (fun m ↦ ?_)
      (by simpa using (hdiff_t.const_mul 2).add ((hM_L2_I ht).const_mul 2))
    exact integral_norm_sub_sq_tri_le
      (hβ.isCylindricalPreBrownian.memLp_and_integral_cylindricalElemIntegral_min e t
        (hτ' m) (hΨ'm m) (hΨ'₂ m)).1 (hM_mem m t) (hI_mem t)
  exact ⟨I, ⟨hΦ_prog, hΦ_hs, hΦ_ae, hΦ_int, hI_sup, hI_zero, hI_mean, hI_iso, hI_elem⟩,
    hI_mart, hI_cont, hI_stop⟩

omit [TopologicalSpace.SeparableSpace U] [CompleteSpace H] in
/-- Congruence of `IsCylindricalHSWienerIntegral` under `P`-a.e. agreement of the integral process
at every time `t ≤ T`, assuming the replacement process has continuous `L^2` sup-moment and
vanishes at `0`. -/
theorem IsCylindricalHSWienerIntegral.of_ae_eq
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {β : κ → ℝ≥0 → Ω → ℝ}
    {e : HilbertBasis κ ℝ U} {T : ℝ≥0} {Φ : ℝ≥0 → Ω → (U →L[ℝ] H)} {I J : ℝ≥0 → Ω → H}
    (hI : IsCylindricalHSWienerIntegral ℱ P β e T Φ I)
    (hJ_sup : HasContinuousSupMoment ℱ P T 2 J) (hJ0 : ∀ ω, J 0 ω = 0)
    (hae : ∀ t ≤ T, J t =ᵐ[P] I t) :
    IsCylindricalHSWienerIntegral ℱ P β e T Φ J :=
  ⟨hI.isStronglyProgressiveOn, fun _ ht ω ↦ hI.isHilbertSchmidt ht ω,
    hI.ae_integrableOn_hilbertSchmidtNorm_sq, hI.integrable_integral_hilbertSchmidtNorm_sq,
    hJ_sup, hJ0,
    fun t ht ↦ (integral_congr_ae (hae t ht)).trans (hI.integral_eq_zero ht),
    fun t ht ↦ (integral_congr_ae ((hae t ht).mono fun ω hω ↦ by simp [hω])).trans
      (hI.integral_norm_sq_eq ht),
    fun t ht n F τ Ψ hτ hΨm hΨ₂ hlim ↦
      (hI.tendsto_elemIntegral ht hτ hΨm hΨ₂ hlim).congr fun m ↦
        integral_congr_ae ((hae t ht).mono fun ω hω ↦ by simp [hω])⟩

omit [TopologicalSpace.SeparableSpace U] [CompleteSpace H] in
/-- Congruence of `IsCylindricalHSWienerIntegral` under `(dt|_{[0, T]} ⊗ P)`-a.e. agreement of
strongly progressive Hilbert–Schmidt integrands. -/
theorem IsCylindricalHSWienerIntegral.congr_integrand_ae
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {β : κ → ℝ≥0 → Ω → ℝ}
    {e : HilbertBasis κ ℝ U} {T : ℝ≥0} {Φ₁ Φ₂ : ℝ≥0 → Ω → (U →L[ℝ] H)} {I : ℝ≥0 → Ω → H}
    (hI : IsCylindricalHSWienerIntegral ℱ P β e T Φ₁ I)
    (hΦ₂_prog : IsStronglyProgressiveOn ℱ T Φ₂)
    (hΦ₂_hs : ∀ t ≤ T, ∀ ω, (Φ₂ t ω).IsHilbertSchmidt)
    (hae : ∀ᵐ ω ∂P, ∀ᵐ s ∂(volume.restrict (Icc (0 : ℝ) T)),
      Φ₁ s.toNNReal ω = Φ₂ s.toNNReal ω) :
    IsCylindricalHSWienerIntegral ℱ P β e T Φ₂ I := by
  have hset (t : ℝ≥0) (ht : t ≤ T) :
      ∀ᵐ ω ∂P, (∫ s in Icc (0 : ℝ) t, (Φ₁ s.toNNReal ω).hilbertSchmidtNorm ^ 2) =
        ∫ s in Icc (0 : ℝ) t, (Φ₂ s.toNNReal ω).hilbertSchmidtNorm ^ 2 :=
    hae.mono fun ω hω ↦ integral_congr_ae
      ((ae_restrict_of_ae_restrict_of_subset
        (Icc_subset_Icc_right (NNReal.coe_le_coe.mpr ht)) hω).mono fun s hs ↦ by
        dsimp only; rw [hs])
  refine ⟨hΦ₂_prog, hΦ₂_hs, ?_,
    hI.integrable_integral_hilbertSchmidtNorm_sq.congr (hset T le_rfl),
    hI.hasContinuousSupMoment, hI.eval_zero, fun _ ht ↦ hI.integral_eq_zero ht,
    fun t ht ↦ (hI.integral_norm_sq_eq ht).trans (integral_congr_ae (hset t ht)),
    fun t ht n F τ Ψ hτ hΨm hΨ₂ hlim ↦ hI.tendsto_elemIntegral ht hτ hΨm hΨ₂
      (hlim.congr fun m ↦ integral_congr_ae (hae.mono fun ω hω ↦
        integral_congr_ae
          ((ae_restrict_of_ae_restrict_of_subset
            (Icc_subset_Icc_right (NNReal.coe_le_coe.mpr ht)) hω).mono fun s hs ↦ by
            dsimp only; rw [hs])))⟩
  filter_upwards [hI.ae_integrableOn_hilbertSchmidtNorm_sq, hae] with ω hω heq
  exact hω.congr (heq.mono fun s hs ↦ by simp [hs])

/-- **Pathwise uniqueness (indistinguishability)** of cylindrical Hilbert–Schmidt Wiener integrals
for integrands agreeing `(dt|_{[0, T]} ⊗ P)`-almost everywhere. -/
theorem IsCylindricalHSWienerIntegral.ae_forall_eq_of_ae_eq
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {β : κ → ℝ≥0 → Ω → ℝ}
    (hβ : IsNormalCylindricalBrownian ℱ β P) {e : HilbertBasis κ ℝ U} {T : ℝ≥0}
    {Φ₁ Φ₂ : ℝ≥0 → Ω → (U →L[ℝ] H)} {I₁ I₂ : ℝ≥0 → Ω → H}
    (hI₁ : IsCylindricalHSWienerIntegral ℱ P β e T Φ₁ I₁)
    (hI₂ : IsCylindricalHSWienerIntegral ℱ P β e T Φ₂ I₂)
    (hae : ∀ᵐ ω ∂P, ∀ᵐ s ∂(volume.restrict (Icc (0 : ℝ) T)), Φ₁ s.toNNReal ω = Φ₂ s.toNNReal ω) :
    ∀ᵐ ω ∂P, ∀ t ≤ T, I₁ t ω = I₂ t ω := by
  let _ : IsProbabilityMeasure P := hβ.isProbabilityMeasure
  have hpt (t : ℝ≥0) (ht : t ≤ T) : I₁ t =ᵐ[P] I₂ t := by
    obtain ⟨n, F, τ, Ψ, hτ, _, hΨm, hΨ₂, _, hlim⟩ :=
      hβ.exists_hsStepApprox_tendsto e T hI₁.isStronglyProgressiveOn
        (fun s hs ω ↦ hI₁.isHilbertSchmidt hs ω)
        hI₁.ae_integrableOn_hilbertSchmidtNorm_sq hI₁.integrable_integral_hilbertSchmidtNorm_sq
    have hlim₁ := tendsto_hs_stepApprox_restrict e ht hI₁.isStronglyProgressiveOn
      (fun s hs ω ↦ hI₁.isHilbertSchmidt hs ω) hI₁.ae_integrableOn_hilbertSchmidtNorm_sq
      hI₁.integrable_integral_hilbertSchmidtNorm_sq hτ hΨm hΨ₂ hlim
    have hlim₂ : Tendsto (fun m ↦ ∫ ω, (∫ s in Icc (0 : ℝ) t,
        (Φ₂ s.toNNReal ω - hsStepApprox e (F m) (τ m) (Ψ m) (n m) s ω).hilbertSchmidtNorm ^ 2) ∂P)
        atTop (𝓝 0) :=
      hlim₁.congr fun m ↦ integral_congr_ae (hae.mono fun ω hω ↦
        integral_congr_ae
          ((ae_restrict_of_ae_restrict_of_subset
            (Icc_subset_Icc_right (NNReal.coe_le_coe.mpr ht)) hω).mono fun s hs ↦ by
            dsimp only; rw [hs]))
    have ht1 := hI₁.tendsto_elemIntegral ht hτ hΨm hΨ₂ hlim₁
    have ht2 := hI₂.tendsto_elemIntegral ht hτ hΨm hΨ₂ hlim₂
    have h0 : ∫ ω, ‖I₁ t ω - I₂ t ω‖ ^ 2 ∂P = 0 := by
      have hle (m : ℕ) : ∫ ω, ‖I₁ t ω - I₂ t ω‖ ^ 2 ∂P ≤
          2 * (∫ ω, ‖cylindricalElemIntegral e β (fun i ↦ min (τ m i) t) (Ψ m) (F m) (n m) ω -
            I₁ t ω‖ ^ 2 ∂P) +
          2 * (∫ ω, ‖cylindricalElemIntegral e β (fun i ↦ min (τ m i) t) (Ψ m) (F m) (n m) ω -
            I₂ t ω‖ ^ 2 ∂P) := by
        have htri := integral_norm_sub_sq_tri_le (hI₁.hasContinuousSupMoment.memLp_eval ht)
          (hβ.isCylindricalPreBrownian.memLp_and_integral_cylindricalElemIntegral_min e t
            (hτ m) (hΨm m) (hΨ₂ m)).1 (hI₂.hasContinuousSupMoment.memLp_eval ht)
        simpa only [norm_sub_rev (I₁ t _)] using htri
      exact le_antisymm
        (ge_of_tendsto' (by simpa using (ht1.const_mul 2).add (ht2.const_mul 2)) hle)
        (integral_nonneg fun _ ↦ sq_nonneg _)
    have hint := ((hI₁.hasContinuousSupMoment.memLp_eval ht).sub
      (hI₂.hasContinuousSupMoment.memLp_eval ht)).norm.integrable_sq
    filter_upwards [(integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun _ ↦ sq_nonneg _)
      hint).mp h0] with ω hω
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hω))
  have hdy : ∀ᵐ ω ∂P, ∀ n : ℕ, ∀ k : Fin (2 ^ n + 1),
      I₁ (((k.val : ℝ≥0) / (2 ^ n : ℝ≥0)) * T) ω = I₂ (((k.val : ℝ≥0) / (2 ^ n : ℝ≥0)) * T) ω := by
    rw [ae_all_iff]; intro n; rw [ae_all_iff]; intro k
    have hk : ((k.val : ℝ≥0) / (2 ^ n : ℝ≥0)) * T ≤ T := by
      have h1 : (k.val : ℝ≥0) / (2 ^ n : ℝ≥0) ≤ 1 :=
        div_le_one_of_le₀ (by exact_mod_cast Nat.le_of_lt_succ k.isLt) zero_le
      calc ((k.val : ℝ≥0) / (2 ^ n : ℝ≥0)) * T ≤ 1 * T := mul_le_mul_of_nonneg_right h1 zero_le
        _ = T := one_mul T
    exact hpt _ hk
  filter_upwards [hdy] with ω hω t ht
  rcases eq_or_ne T 0 with rfl | hT0
  · have ht0 : t = 0 := le_antisymm ht zero_le
    subst ht0; rw [hI₁.eval_zero, hI₂.eval_zero]
  · have hTpos : (0 : ℝ) < T := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hT0)
    let kSeq : ℕ → ℕ := fun n ↦ min (2 ^ n) (Nat.floor (((t : ℝ) / (T : ℝ)) * (2 ^ n : ℝ)))
    let s : ℕ → ℝ≥0 := fun n ↦ ((kSeq n : ℝ≥0) / (2 ^ n : ℝ≥0)) * T
    have hs_mem (n : ℕ) : s n ∈ Iic T := by
      have h1 : (kSeq n : ℝ≥0) / (2 ^ n : ℝ≥0) ≤ 1 :=
        div_le_one_of_le₀ (by exact_mod_cast min_le_left (2 ^ n) _) zero_le
      calc s n ≤ 1 * T := mul_le_mul_of_nonneg_right h1 zero_le
        _ = T := one_mul T
    have hs_tendsto : Tendsto s atTop (𝓝[Iic T] t) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
        (Eventually.of_forall hs_mem)
      rw [Metric.tendsto_atTop]; intro ε hε
      obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (div_pos hε hTpos) (by norm_num : (1 / 2 : ℝ) < 1)
      refine ⟨N, fun n hn ↦ ?_⟩
      have h2pos : (0 : ℝ) < (2 ^ n : ℝ) := by positivity
      have hq_le : (t : ℝ) / (T : ℝ) ≤ 1 := (div_le_one hTpos).mpr (NNReal.coe_le_coe.mpr ht)
      have hfl_le : Nat.floor (((t : ℝ) / (T : ℝ)) * (2 ^ n : ℝ)) ≤ 2 ^ n :=
        Nat.floor_le_of_le (by
          rw [Nat.cast_pow, Nat.cast_ofNat]
          exact mul_le_of_le_one_left h2pos.le hq_le)
      have hk_eq : kSeq n = Nat.floor (((t : ℝ) / (T : ℝ)) * (2 ^ n : ℝ)) := min_eq_right hfl_le
      have hlo : (kSeq n : ℝ) ≤ ((t : ℝ) / (T : ℝ)) * (2 ^ n : ℝ) := by
        rw [hk_eq]; exact Nat.floor_le (by positivity)
      have hhi : ((t : ℝ) / (T : ℝ)) * (2 ^ n : ℝ) < (kSeq n : ℝ) + 1 := by
        rw [hk_eq]; exact Nat.lt_floor_add_one _
      have hs_coe : (s n : ℝ) = ((kSeq n : ℝ) / (2 ^ n : ℝ)) * (T : ℝ) := by simp [s]
      rw [NNReal.dist_eq, hs_coe, abs_lt]
      have hdiv_lt : (T : ℝ) / (2 ^ n : ℝ) < ε := by
        have hlt := (pow_le_pow_of_le_one (by positivity) (by norm_num) hn).trans_lt hN
        rw [one_div, inv_pow] at hlt
        rw [div_eq_mul_inv]; linarith [(lt_div_iff₀ hTpos).mp hlt]
      have h1 : (s n : ℝ) ≤ (t : ℝ) := by
        rw [hs_coe, div_mul_eq_mul_div, div_le_iff₀ h2pos]
        have hm := mul_le_mul_of_nonneg_right hlo hTpos.le
        rw [div_mul_eq_mul_div, div_mul_cancel₀ _ hTpos.ne'] at hm
        exact hm
      have h2 : (t : ℝ) - (s n : ℝ) < (T : ℝ) / (2 ^ n : ℝ) := by
        rw [hs_coe, div_mul_eq_mul_div]
        have hm := mul_lt_mul_of_pos_right hhi hTpos
        rw [div_mul_eq_mul_div, div_mul_cancel₀ _ hTpos.ne'] at hm
        have hdiv := (div_lt_div_iff_of_pos_right h2pos).mpr hm
        rw [mul_div_cancel_right₀ _ h2pos.ne', add_mul, one_mul, add_div] at hdiv
        linarith
      constructor <;> linarith
    exact tendsto_nhds_unique
      ((hI₁.hasContinuousSupMoment.continuousOn_path ω t ht).tendsto.comp hs_tendsto)
      (((hI₂.hasContinuousSupMoment.continuousOn_path ω t ht).tendsto.comp hs_tendsto).congr
        fun n ↦ (hω n ⟨kSeq n, Nat.lt_succ_of_le (min_le_left _ _)⟩).symm)

/-- **Martingale property** of any cylindrical Hilbert–Schmidt Wiener integral (stopped at `T`). -/
theorem IsCylindricalHSWienerIntegral.mart_min
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {β : κ → ℝ≥0 → Ω → ℝ}
    (hβ : IsNormalCylindricalBrownian ℱ β P) {e : HilbertBasis κ ℝ U} {T : ℝ≥0}
    {Φ : ℝ≥0 → Ω → (U →L[ℝ] H)} {I : ℝ≥0 → Ω → H}
    (hI : IsCylindricalHSWienerIntegral ℱ P β e T Φ I) :
    Martingale (fun t ω ↦ I (min t T) ω) ℱ P := by
  obtain ⟨I', hI', hI'_mart, _, hI'_stop⟩ :=
    hβ.exists_isCylindricalHSWienerIntegral e T hI.isStronglyProgressiveOn
      (fun t ht ω ↦ hI.isHilbertSchmidt ht ω)
      hI.ae_integrableOn_hilbertSchmidtNorm_sq hI.integrable_integral_hilbertSchmidtNorm_sq
  have hae := hI.ae_forall_eq_of_ae_eq hβ hI'
    (Eventually.of_forall fun _ ↦ Eventually.of_forall fun _ ↦ rfl)
  refine hI'_mart.congr (fun t ↦ (hI.hasContinuousSupMoment.stronglyAdapted
      (min_le_right t T)).mono (ℱ.mono (min_le_left t T))) fun t ↦ ?_
  filter_upwards [hae] with ω hω
  rw [hI'_stop t ω, ← hω (min t T) (min_le_right t T)]

/-- **Continuous-time Doob $L^2$ maximal inequality** for any cylindrical Hilbert–Schmidt Wiener
integral `I`: `E[sup_{t ≤ T} ‖I t‖ ^ 2] ≤ 4 * E[∫_0^T ‖Φ s‖_HS ^ 2 ds]`. -/
theorem IsCylindricalHSWienerIntegral.integral_sq_sSup_norm_le
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {β : κ → ℝ≥0 → Ω → ℝ}
    (hβ : IsNormalCylindricalBrownian ℱ β P) {e : HilbertBasis κ ℝ U} {T : ℝ≥0}
    {Φ : ℝ≥0 → Ω → (U →L[ℝ] H)} {I : ℝ≥0 → Ω → H}
    (hI : IsCylindricalHSWienerIntegral ℱ P β e T Φ I) :
    ∫ ω, (sSup ((fun t : ℝ≥0 ↦ ‖I t ω‖) '' Iic T)) ^ 2 ∂P ≤
      4 * ∫ ω, (∫ s in Icc (0 : ℝ) T, (Φ s.toNNReal ω).hilbertSchmidtNorm ^ 2) ∂P := by
  let _ : IsProbabilityMeasure P := hβ.isProbabilityMeasure
  have hmart := hI.mart_min hβ
  have hcont (ω : Ω) : ContinuousOn (fun t : ℝ≥0 ↦ I (min t T) ω) (Iic T) :=
    (hI.hasContinuousSupMoment.continuousOn_path ω).congr fun t ht ↦ by
      rw [min_eq_left (mem_Iic.mp ht)]
  have hmemT : MemLp (fun ω ↦ I (min T T) ω) 2 P := by
    simpa using hI.hasContinuousSupMoment.memLp_eval le_rfl
  have hdoob := (memLp_and_integral_sq_sSup_norm_Iic_le_of_martingale T hmart hcont hmemT).2
  have hsup_eq (ω : Ω) :
      sSup ((fun t : ℝ≥0 ↦ ‖I (min t T) ω‖) '' Iic T) =
        sSup ((fun t : ℝ≥0 ↦ ‖I t ω‖) '' Iic T) := by
    congr 1; ext y; simp only [mem_image, mem_Iic]
    constructor <;> rintro ⟨t, ht, rfl⟩ <;> exact ⟨t, ht, by simp [min_eq_left ht]⟩
  simp_rw [hsup_eq, min_self] at hdoob
  rwa [hI.integral_norm_sq_eq le_rfl] at hdoob

/-- **Additivity** of cylindrical Hilbert–Schmidt Wiener integrals. -/
theorem IsCylindricalHSWienerIntegral.wAdd
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {β : κ → ℝ≥0 → Ω → ℝ}
    (hβ : IsNormalCylindricalBrownian ℱ β P) {e : HilbertBasis κ ℝ U} {T : ℝ≥0}
    {Φ₁ Φ₂ : ℝ≥0 → Ω → (U →L[ℝ] H)} {I₁ I₂ : ℝ≥0 → Ω → H}
    (hI₁ : IsCylindricalHSWienerIntegral ℱ P β e T Φ₁ I₁)
    (hI₂ : IsCylindricalHSWienerIntegral ℱ P β e T Φ₂ I₂) :
    IsCylindricalHSWienerIntegral ℱ P β e T
      (fun t ω ↦ Φ₁ t ω + Φ₂ t ω) (fun t ω ↦ I₁ t ω + I₂ t ω) := by
  classical
  let _ : IsProbabilityMeasure P := hβ.isProbabilityMeasure
  have hprog : IsStronglyProgressiveOn ℱ T (fun t ω ↦ Φ₁ t ω + Φ₂ t ω) :=
    hI₁.isStronglyProgressiveOn.add hI₂.isStronglyProgressiveOn
  have hhs (t : ℝ≥0) (ht : t ≤ T) (ω : Ω) : (Φ₁ t ω + Φ₂ t ω).IsHilbertSchmidt :=
    (hI₁.isHilbertSchmidt ht ω).add (hI₂.isHilbertSchmidt ht ω)
  have hhs_prog := isStronglyProgressiveOn_hilbertSchmidtNorm_sq e hprog hhs
  have hae : ∀ᵐ ω ∂P, IntegrableOn (fun s : ℝ ↦
      (Φ₁ s.toNNReal ω + Φ₂ s.toNNReal ω).hilbertSchmidtNorm ^ 2) (Icc (0 : ℝ) T) volume := by
    filter_upwards [hI₁.ae_integrableOn_hilbertSchmidtNorm_sq,
      hI₂.ae_integrableOn_hilbertSchmidtNorm_sq] with ω h1 h2
    have hsm : AEStronglyMeasurable (fun s : ℝ ↦
        (Φ₁ s.toNNReal ω + Φ₂ s.toNNReal ω).hilbertSchmidtNorm ^ 2)
        (volume.restrict (Icc (0 : ℝ) T)) :=
      (hhs_prog.stronglyMeasurable_indicator_Icc.comp_measurable
        (measurable_id.prodMk (measurable_const (a := ω)))).aestronglyMeasurable.restrict.congr
        (ae_restrict_of_forall_mem measurableSet_Icc fun s hs ↦ by
          dsimp only [Function.comp_apply, id_eq]; rw [Set.indicator_of_mem hs])
    refine ((h1.const_mul 2).fun_add (h2.const_mul 2)).mono' hsm
      (ae_restrict_of_forall_mem measurableSet_Icc fun s hs ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hilbertSchmidtNorm_add_sq_le e
      (hI₁.isHilbertSchmidt (Real.toNNReal_le_iff_le_coe.mpr hs.2) ω)
      (hI₂.isHilbertSchmidt (Real.toNNReal_le_iff_le_coe.mpr hs.2) ω)
  have hint : Integrable (fun ω ↦ ∫ s in Icc (0 : ℝ) T,
      (Φ₁ s.toNNReal ω + Φ₂ s.toNNReal ω).hilbertSchmidtNorm ^ 2) P := by
    have hsm : AEStronglyMeasurable (fun ω ↦ ∫ s in Icc (0 : ℝ) T,
        (Φ₁ s.toNNReal ω + Φ₂ s.toNNReal ω).hilbertSchmidtNorm ^ 2) P :=
      (hhs_prog.stronglyMeasurable_indicator_Icc.integral_prod_left'
        (μ := volume.restrict (Icc (0 : ℝ) T))).aestronglyMeasurable.congr
        (Eventually.of_forall fun ω ↦ setIntegral_congr_fun measurableSet_Icc fun s hs ↦ by
          dsimp only; rw [Set.indicator_of_mem hs])
    refine ((hI₁.integrable_integral_hilbertSchmidtNorm_sq.const_mul 2).fun_add
      (hI₂.integrable_integral_hilbertSchmidtNorm_sq.const_mul 2)).mono' hsm ?_
    filter_upwards [hae, hI₁.ae_integrableOn_hilbertSchmidtNorm_sq,
      hI₂.ae_integrableOn_hilbertSchmidtNorm_sq] with ω hω h1 h2
    rw [Real.norm_of_nonneg (setIntegral_nonneg measurableSet_Icc fun _ _ ↦ sq_nonneg _),
      ← integral_const_mul, ← integral_const_mul, ← integral_add (h1.const_mul 2) (h2.const_mul 2)]
    exact setIntegral_mono_on hω ((h1.const_mul 2).fun_add (h2.const_mul 2)) measurableSet_Icc
      fun s hs ↦ hilbertSchmidtNorm_add_sq_le e
        (hI₁.isHilbertSchmidt (Real.toNNReal_le_iff_le_coe.mpr hs.2) ω)
        (hI₂.isHilbertSchmidt (Real.toNNReal_le_iff_le_coe.mpr hs.2) ω)
  obtain ⟨J, hJ, _, _, _⟩ := hβ.exists_isCylindricalHSWienerIntegral e T hprog hhs hae hint
  refine hJ.of_ae_eq (hI₁.hasContinuousSupMoment.add hI₂.hasContinuousSupMoment)
    (fun ω ↦ by simp [hI₁.eval_zero ω, hI₂.eval_zero ω]) fun t ht ↦ ?_
  obtain ⟨n₁, F₁, τ₁, Ψ₁, hτ₁, _, hΨ₁m, hΨ₁₂, _, hlim₁⟩ :=
    hβ.exists_hsStepApprox_tendsto e T hI₁.isStronglyProgressiveOn
      (fun s hs ω ↦ hI₁.isHilbertSchmidt hs ω)
      hI₁.ae_integrableOn_hilbertSchmidtNorm_sq hI₁.integrable_integral_hilbertSchmidtNorm_sq
  obtain ⟨n₂, F₂, τ₂, Ψ₂, hτ₂, _, hΨ₂m, hΨ₂₂, _, hlim₂⟩ :=
    hβ.exists_hsStepApprox_tendsto e T hI₂.isStronglyProgressiveOn
      (fun s hs ω ↦ hI₂.isHilbertSchmidt hs ω)
      hI₂.ae_integrableOn_hilbertSchmidtNorm_sq hI₂.integrable_integral_hilbertSchmidtNorm_sq
  have hlim₁_t := tendsto_hs_stepApprox_restrict e ht hI₁.isStronglyProgressiveOn
    (fun s hs ω ↦ hI₁.isHilbertSchmidt hs ω) hI₁.ae_integrableOn_hilbertSchmidtNorm_sq
    hI₁.integrable_integral_hilbertSchmidtNorm_sq hτ₁ hΨ₁m hΨ₁₂ hlim₁
  have hlim₂_t := tendsto_hs_stepApprox_restrict e ht hI₂.isStronglyProgressiveOn
    (fun s hs ω ↦ hI₂.isHilbertSchmidt hs ω) hI₂.ae_integrableOn_hilbertSchmidtNorm_sq
    hI₂.integrable_integral_hilbertSchmidtNorm_sq hτ₂ hΨ₂m hΨ₂₂ hlim₂
  choose k σ hσ hsub₁ hsub₂ using fun m ↦ exists_merged_grid (n₁ := n₁ m) (n₂ := n₂ m) (τ₁ m) (τ₂ m)
  choose Ψ₁' hΨ₁'m hΨ₁'₂ helem₁ hstep₁ using fun m ↦
    refine_elem_grid (β := β) e Finset.subset_union_left (hτ₁ m) (hΨ₁m m) (hΨ₁₂ m) (hσ m) (hsub₁ m)
  choose Ψ₂' hΨ₂'m hΨ₂'₂ helem₂ hstep₂ using fun m ↦
    refine_elem_grid (β := β) e Finset.subset_union_right (hτ₂ m) (hΨ₂m m) (hΨ₂₂ m) (hσ m) (hsub₂ m)
  let Ψs (m j : ℕ) (ω : Ω) : U →L[ℝ] H := Ψ₁' m j ω + Ψ₂' m j ω
  have hΨsm (m : ℕ) (j : ℕ) (hj : j < k m) (l : κ) (hl : l ∈ F₁ m ∪ F₂ m) :
      StronglyMeasurable[ℱ (σ m j)] (fun ω ↦ Ψs m j ω (e l)) :=
    (hΨ₁'m m j hj l hl).add (hΨ₂'m m j hj l hl)
  have hΨs₂ (m : ℕ) (j : ℕ) (hj : j < k m) (l : κ) (hl : l ∈ F₁ m ∪ F₂ m) :
      MemLp (fun ω ↦ Ψs m j ω (e l)) 2 P :=
    (hΨ₁'₂ m j hj l hl).add (hΨ₂'₂ m j hj l hl)
  have hstep_sum (m : ℕ) (s : ℝ) (ω : Ω) :
      hsStepApprox e (F₁ m ∪ F₂ m) (σ m) (Ψs m) (k m) s ω =
        hsStepApprox e (F₁ m) (τ₁ m) (Ψ₁ m) (n₁ m) s ω +
        hsStepApprox e (F₂ m) (τ₂ m) (Ψ₂ m) (n₂ m) s ω := by
    rw [← hstep₁ m s ω, ← hstep₂ m s ω, hsStepApprox_def, hsStepApprox_def, hsStepApprox_def,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hs : s ∈ Ioc (σ m j : ℝ) (σ m (j + 1) : ℝ)
    · rw [Set.indicator_of_mem hs, Set.indicator_of_mem hs, Set.indicator_of_mem hs,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun l _ ↦ ?_; ext u; simp [Ψs, smul_add]
    · simp [hs]
  have helem_sum (m : ℕ) (ω : Ω) :
      cylindricalElemIntegral e β (fun j ↦ min (σ m j) t) (Ψs m) (F₁ m ∪ F₂ m) (k m) ω =
        cylindricalElemIntegral e β (fun i ↦ min (τ₁ m i) t) (Ψ₁ m) (F₁ m) (n₁ m) ω +
        cylindricalElemIntegral e β (fun i ↦ min (τ₂ m i) t) (Ψ₂ m) (F₂ m) (n₂ m) ω := by
    rw [← helem₁ m t ω, ← helem₂ m t ω]
    exact congr_fun (cylindricalElemIntegral_add (e := e) (β := β) (τ := fun j ↦ min (σ m j) t)
      (Ψ₁' m) (Ψ₂' m) (F₁ m ∪ F₂ m) (k m)) ω
  have hlim_sum : Tendsto (fun m ↦ ∫ ω, (∫ s in Icc (0 : ℝ) t,
      ((Φ₁ s.toNNReal ω + Φ₂ s.toNNReal ω) -
        hsStepApprox e (F₁ m ∪ F₂ m) (σ m) (Ψs m) (k m) s ω).hilbertSchmidtNorm ^ 2) ∂P)
      atTop (𝓝 0) := by
    refine squeeze_zero (fun _ ↦ integral_nonneg fun _ ↦
      setIntegral_nonneg measurableSet_Icc fun _ _ ↦ sq_nonneg _) (fun m ↦ ?_)
      (by simpa using (hlim₁_t.const_mul 2).add (hlim₂_t.const_mul 2))
    obtain ⟨h1_ae, h1_int⟩ := integrable_hs_sub_stepApprox e ht hI₁.isStronglyProgressiveOn
      (fun s hs ω ↦ hI₁.isHilbertSchmidt hs ω) hI₁.ae_integrableOn_hilbertSchmidtNorm_sq
      hI₁.integrable_integral_hilbertSchmidtNorm_sq (hτ₁ m) (hΨ₁m m) (hΨ₁₂ m)
    obtain ⟨h2_ae, h2_int⟩ := integrable_hs_sub_stepApprox e ht hI₂.isStronglyProgressiveOn
      (fun s hs ω ↦ hI₂.isHilbertSchmidt hs ω) hI₂.ae_integrableOn_hilbertSchmidtNorm_sq
      hI₂.integrable_integral_hilbertSchmidtNorm_sq (hτ₂ m) (hΨ₂m m) (hΨ₂₂ m)
    obtain ⟨hs_ae, hs_int⟩ := integrable_hs_sub_stepApprox e ht hprog hhs hae hint
      (hσ m).monotoneOn (hΨsm m) (hΨs₂ m)
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add (h1_int.const_mul 2) (h2_int.const_mul 2)]
    refine integral_mono_ae hs_int ((h1_int.const_mul 2).fun_add (h2_int.const_mul 2)) ?_
    filter_upwards [hs_ae, h1_ae, h2_ae] with ω hsω h1ω h2ω
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add (h1ω.const_mul 2) (h2ω.const_mul 2)]
    refine setIntegral_mono_on hsω ((h1ω.const_mul 2).fun_add (h2ω.const_mul 2))
      measurableSet_Icc fun s hs ↦ ?_
    rw [hstep_sum m s ω, show (Φ₁ s.toNNReal ω + Φ₂ s.toNNReal ω) -
        (hsStepApprox e (F₁ m) (τ₁ m) (Ψ₁ m) (n₁ m) s ω +
          hsStepApprox e (F₂ m) (τ₂ m) (Ψ₂ m) (n₂ m) s ω) =
        (Φ₁ s.toNNReal ω - hsStepApprox e (F₁ m) (τ₁ m) (Ψ₁ m) (n₁ m) s ω) +
        (Φ₂ s.toNNReal ω - hsStepApprox e (F₂ m) (τ₂ m) (Ψ₂ m) (n₂ m) s ω) by abel]
    exact hilbertSchmidtNorm_add_sq_le e
      ((hI₁.isHilbertSchmidt ((Real.toNNReal_le_iff_le_coe.mpr hs.2).trans ht) ω).sub
        (hsStepApprox_isHilbertSchmidt e _ _ _ _ s ω))
      ((hI₂.isHilbertSchmidt ((Real.toNNReal_le_iff_le_coe.mpr hs.2).trans ht) ω).sub
        (hsStepApprox_isHilbertSchmidt e _ _ _ _ s ω))
  have htJ := hJ.tendsto_elemIntegral ht (fun m ↦ (hσ m).monotoneOn) hΨsm hΨs₂ hlim_sum
  have ht1 := hI₁.tendsto_elemIntegral ht hτ₁ hΨ₁m hΨ₁₂ hlim₁_t
  have ht2 := hI₂.tendsto_elemIntegral ht hτ₂ hΨ₂m hΨ₂₂ hlim₂_t
  have hmem1 := hI₁.hasContinuousSupMoment.memLp_eval ht
  have hmem2 := hI₂.hasContinuousSupMoment.memLp_eval ht
  have hmemJ := hJ.hasContinuousSupMoment.memLp_eval ht
  have h0 : ∫ ω, ‖(I₁ t ω + I₂ t ω) - J t ω‖ ^ 2 ∂P = 0 := by
    have hle (m : ℕ) : ∫ ω, ‖(I₁ t ω + I₂ t ω) - J t ω‖ ^ 2 ∂P ≤
        4 * (∫ ω, ‖cylindricalElemIntegral e β (fun i ↦ min (τ₁ m i) t) (Ψ₁ m) (F₁ m) (n₁ m) ω -
          I₁ t ω‖ ^ 2 ∂P) +
        4 * (∫ ω, ‖cylindricalElemIntegral e β (fun i ↦ min (τ₂ m i) t) (Ψ₂ m) (F₂ m) (n₂ m) ω -
          I₂ t ω‖ ^ 2 ∂P) +
        2 * (∫ ω, ‖cylindricalElemIntegral e β (fun j ↦ min (σ m j) t) (Ψs m) (F₁ m ∪ F₂ m)
          (k m) ω - J t ω‖ ^ 2 ∂P) := by
      have hmE := (hβ.isCylindricalPreBrownian.memLp_and_integral_cylindricalElemIntegral_min e t
        (hσ m).monotoneOn (hΨsm m) (hΨs₂ m)).1
      have htri1 := integral_norm_sub_sq_tri_le (hmem1.add hmem2) hmE hmemJ
      have hmE1 := (hβ.isCylindricalPreBrownian.memLp_and_integral_cylindricalElemIntegral_min e t
        (hτ₁ m) (hΨ₁m m) (hΨ₁₂ m)).1
      have hmE2 := (hβ.isCylindricalPreBrownian.memLp_and_integral_cylindricalElemIntegral_min e t
        (hτ₂ m) (hΨ₂m m) (hΨ₂₂ m)).1
      have htri2 : ∫ ω, ‖(I₁ t ω + I₂ t ω) -
          cylindricalElemIntegral e β (fun j ↦ min (σ m j) t) (Ψs m) (F₁ m ∪ F₂ m) (k m) ω‖ ^ 2
            ∂P ≤
          2 * (∫ ω, ‖cylindricalElemIntegral e β (fun i ↦ min (τ₁ m i) t) (Ψ₁ m) (F₁ m) (n₁ m) ω -
            I₁ t ω‖ ^ 2 ∂P) +
          2 * (∫ ω, ‖cylindricalElemIntegral e β (fun i ↦ min (τ₂ m i) t) (Ψ₂ m) (F₂ m) (n₂ m) ω -
            I₂ t ω‖ ^ 2 ∂P) := by
        have h1 : Integrable (fun ω ↦
            ‖cylindricalElemIntegral e β (fun i ↦ min (τ₁ m i) t) (Ψ₁ m) (F₁ m) (n₁ m) ω -
              I₁ t ω‖ ^ 2) P := (hmE1.sub hmem1).norm.integrable_sq
        have h2 : Integrable (fun ω ↦
            ‖cylindricalElemIntegral e β (fun i ↦ min (τ₂ m i) t) (Ψ₂ m) (F₂ m) (n₂ m) ω -
              I₂ t ω‖ ^ 2) P := (hmE2.sub hmem2).norm.integrable_sq
        have h0' : Integrable (fun ω ↦
            ‖I₁ t ω + I₂ t ω -
              cylindricalElemIntegral e β (fun j ↦ min (σ m j) t) (Ψs m) (F₁ m ∪ F₂ m) (k m) ω‖ ^
              2) P := ((hmem1.add hmem2).sub hmE).norm.integrable_sq
        rw [← integral_const_mul, ← integral_const_mul,
          ← integral_add (h1.const_mul 2) (h2.const_mul 2)]
        refine integral_mono h0' ((h1.const_mul 2).fun_add (h2.const_mul 2)) fun ω ↦ ?_
        rw [helem_sum m ω, show (I₁ t ω + I₂ t ω) -
            (cylindricalElemIntegral e β (fun i ↦ min (τ₁ m i) t) (Ψ₁ m) (F₁ m) (n₁ m) ω +
              cylindricalElemIntegral e β (fun i ↦ min (τ₂ m i) t) (Ψ₂ m) (F₂ m) (n₂ m) ω) =
            -(cylindricalElemIntegral e β (fun i ↦ min (τ₁ m i) t) (Ψ₁ m) (F₁ m) (n₁ m) ω -
              I₁ t ω) -
            (cylindricalElemIntegral e β (fun i ↦ min (τ₂ m i) t) (Ψ₂ m) (F₂ m) (n₂ m) ω -
              I₂ t ω) by abel]
        set a := ‖cylindricalElemIntegral e β (fun i ↦ min (τ₁ m i) t) (Ψ₁ m) (F₁ m) (n₁ m) ω -
          I₁ t ω‖
        set b := ‖cylindricalElemIntegral e β (fun i ↦ min (τ₂ m i) t) (Ψ₂ m) (F₂ m) (n₂ m) ω -
          I₂ t ω‖
        have hle_n : ‖-(cylindricalElemIntegral e β (fun i ↦ min (τ₁ m i) t) (Ψ₁ m) (F₁ m) (n₁ m) ω
            - I₁ t ω) - (cylindricalElemIntegral e β (fun i ↦ min (τ₂ m i) t) (Ψ₂ m) (F₂ m) (n₂ m) ω
            - I₂ t ω)‖ ≤ a + b := by
          have := norm_sub_le
            (-(cylindricalElemIntegral e β (fun i ↦ min (τ₁ m i) t) (Ψ₁ m) (F₁ m) (n₁ m) ω -
              I₁ t ω))
            (cylindricalElemIntegral e β (fun i ↦ min (τ₂ m i) t) (Ψ₂ m) (F₂ m) (n₂ m) ω - I₂ t ω)
          rwa [norm_neg] at this
        nlinarith [sq_nonneg (a - b), norm_nonneg (-(cylindricalElemIntegral e β
          (fun i ↦ min (τ₁ m i) t) (Ψ₁ m) (F₁ m) (n₁ m) ω - I₁ t ω) -
          (cylindricalElemIntegral e β (fun i ↦ min (τ₂ m i) t) (Ψ₂ m) (F₂ m) (n₂ m) ω - I₂ t ω))]
      dsimp only [Pi.add_apply] at htri1
      linarith
    exact le_antisymm (ge_of_tendsto'
      (by simpa using ((ht1.const_mul 4).add (ht2.const_mul 4)).add (htJ.const_mul 2)) hle)
      (integral_nonneg fun _ ↦ sq_nonneg _)
  filter_upwards [(integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun _ ↦ sq_nonneg _)
    ((hmem1.add hmem2).sub hmemJ).norm.integrable_sq).mp h0] with ω hω
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hω))

/-- **Adapted operator-indicator composition** for cylindrical Hilbert–Schmidt Wiener integrals:
for `a ≤ b ≤ T` and a uniformly bounded `ℱ a`-measurable operator `L : Ω → (H →L[ℝ] H')`,
the stochastic integral of `1_{(a, b]} · (L ∘ Φ)` is `t ↦ L (I (min (max t a) b) - I a)`. -/
theorem IsCylindricalHSWienerIntegral.indicator_Ioc_comp_left
    {H' : Type*} [NormedAddCommGroup H'] [InnerProductSpace ℝ H'] [CompleteSpace H']
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {β : κ → ℝ≥0 → Ω → ℝ}
    (hβ : IsNormalCylindricalBrownian ℱ β P) {e : HilbertBasis κ ℝ U} {T a b : ℝ≥0}
    (hab : a ≤ b) (hbT : b ≤ T) {L : Ω → (H →L[ℝ] H')} (hL_meas : StronglyMeasurable[ℱ a] L)
    {C : ℝ} (hC : 0 ≤ C) (hL_bd : ∀ ω, ‖L ω‖ ≤ C)
    {Φ : ℝ≥0 → Ω → (U →L[ℝ] H)} {I : ℝ≥0 → Ω → H}
    (hI : IsCylindricalHSWienerIntegral ℱ P β e T Φ I) :
    IsCylindricalHSWienerIntegral ℱ P β e T
      (fun s ω ↦ if s ∈ Ioc a b then (L ω).comp (Φ s ω) else 0)
      (fun t ω ↦ L ω (I (min (max t a) b) ω - I a ω)) := by
  classical
  let _ : IsProbabilityMeasure P := hβ.isProbabilityMeasure
  let Φ' : ℝ≥0 → Ω → (U →L[ℝ] H') := fun s ω ↦ if s ∈ Ioc a b then (L ω).comp (Φ s ω) else 0
  let J : ℝ≥0 → Ω → H' := fun t ω ↦ L ω (I (min (max t a) b) ω - I a ω)
  have hΦ'_prog : IsStronglyProgressiveOn ℱ T Φ' := by
    intro t ht
    by_cases hta : t ≤ a
    · have hzero : (fun p : Iic t × Ω ↦ Φ' p.1 p.2) = 0 := by
        funext ⟨⟨s, hs⟩, ω⟩
        have hnot : s ∉ Ioc a b := fun h ↦ not_lt_of_ge (hs.trans hta) h.1
        simp only [Φ', Pi.zero_apply, hnot, ↓reduceIte]
      rw [hzero]; exact stronglyMeasurable_zero
    · have hat : a ≤ t := le_of_not_ge hta
      let mP : MeasurableSpace (Iic t × Ω) := Subtype.instMeasurableSpace.prod (ℱ t)
      have hL_p : StronglyMeasurable[mP] (fun p : Iic t × Ω ↦ L p.2) :=
        (hL_meas.mono (ℱ.mono hat)).comp_measurable (@measurable_snd (Iic t) Ω _ (ℱ t))
      have hcomp : StronglyMeasurable[mP] (fun p : Iic t × Ω ↦ (L p.2).comp (Φ p.1 p.2)) :=
        isBoundedBilinearMap_comp.continuous.comp_stronglyMeasurable
          (hL_p.prodMk (hI.isStronglyProgressiveOn t ht))
      have hset : @MeasurableSet (Iic t × Ω) mP {p : Iic t × Ω | p.1.val ∈ Ioc a b} :=
        measurableSet_Ioc.preimage (measurable_subtypeVal.comp (@measurable_fst (Iic t) Ω _ (ℱ t)))
      have heq : (fun p : Iic t × Ω ↦ Φ' p.1 p.2) =
          {p : Iic t × Ω | p.1.val ∈ Ioc a b}.indicator (fun p ↦ (L p.2).comp (Φ p.1 p.2)) := by
        funext ⟨⟨s, _⟩, ω⟩
        by_cases hs : s ∈ Ioc a b
        · simp only [Φ', hs, ↓reduceIte, Set.indicator_of_mem (show (⟨s, _⟩, ω) ∈
            {p : Iic t × Ω | p.1.val ∈ Ioc a b} from hs)]
        · simp only [Φ', hs, ↓reduceIte, Set.indicator_of_notMem (show (⟨s, _⟩, ω) ∉
            {p : Iic t × Ω | p.1.val ∈ Ioc a b} from hs)]
      rw [heq]; exact hcomp.indicator hset
  have hΦ'_hs (s : ℝ≥0) (hs : s ≤ T) (ω : Ω) : (Φ' s ω).IsHilbertSchmidt := by
    by_cases hmem : s ∈ Ioc a b
    · simp only [Φ', hmem, ↓reduceIte]; exact (hI.isHilbertSchmidt hs ω).comp_left (L ω)
    · simp only [Φ', hmem, ↓reduceIte]; exact ContinuousLinearMap.isHilbertSchmidt_zero
  have hΦ'_le (s : ℝ≥0) (hs : s ≤ T) (ω : Ω) :
      (Φ' s ω).hilbertSchmidtNorm ^ 2 ≤ C ^ 2 * (Φ s ω).hilbertSchmidtNorm ^ 2 := by
    by_cases hmem : s ∈ Ioc a b
    · simp only [Φ', hmem, ↓reduceIte]
      have h1 := (hilbertSchmidtNorm_comp_left_le (hI.isHilbertSchmidt hs ω) (L ω)).trans
        (mul_le_mul_of_nonneg_right (hL_bd ω) (ContinuousLinearMap.hilbertSchmidtNorm_nonneg _))
      simpa [mul_pow] using pow_le_pow_left₀ (ContinuousLinearMap.hilbertSchmidtNorm_nonneg _) h1 2
    · simp only [Φ', hmem, ↓reduceIte, ContinuousLinearMap.hilbertSchmidtNorm_zero,
        zero_pow two_ne_zero]; positivity
  have hΦ'_hs_prog := isStronglyProgressiveOn_hilbertSchmidtNorm_sq e hΦ'_prog hΦ'_hs
  have hΦ'_ae : ∀ᵐ ω ∂P,
      IntegrableOn (fun s : ℝ ↦ (Φ' s.toNNReal ω).hilbertSchmidtNorm ^ 2) (Icc (0 : ℝ) T) := by
    filter_upwards [hI.ae_integrableOn_hilbertSchmidtNorm_sq] with ω hω
    have hsm : AEStronglyMeasurable (fun s : ℝ ↦ (Φ' s.toNNReal ω).hilbertSchmidtNorm ^ 2)
        (volume.restrict (Icc (0 : ℝ) T)) :=
      (hΦ'_hs_prog.stronglyMeasurable_indicator_Icc.comp_measurable
        (measurable_id.prodMk (measurable_const (a := ω)))).aestronglyMeasurable.restrict.congr
        (ae_restrict_of_forall_mem measurableSet_Icc fun s hs ↦ by
          dsimp only [Function.comp_apply, id_eq]; rw [Set.indicator_of_mem hs])
    refine (hω.const_mul (C ^ 2)).mono' hsm
      (ae_restrict_of_forall_mem measurableSet_Icc fun s hs ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hΦ'_le s.toNNReal (Real.toNNReal_le_iff_le_coe.mpr hs.2) ω
  have hΦ'_int : Integrable (fun ω ↦
      ∫ s in Icc (0 : ℝ) T, (Φ' s.toNNReal ω).hilbertSchmidtNorm ^ 2) P := by
    have hsm : AEStronglyMeasurable (fun ω ↦
        ∫ s in Icc (0 : ℝ) T, (Φ' s.toNNReal ω).hilbertSchmidtNorm ^ 2) P :=
      (hΦ'_hs_prog.stronglyMeasurable_indicator_Icc.integral_prod_left'
        (μ := volume.restrict (Icc (0 : ℝ) T))).aestronglyMeasurable.congr
        (Eventually.of_forall fun ω ↦ setIntegral_congr_fun measurableSet_Icc fun s hs ↦ by
          dsimp only; rw [Set.indicator_of_mem hs])
    refine (hI.integrable_integral_hilbertSchmidtNorm_sq.const_mul (C ^ 2)).mono' hsm ?_
    filter_upwards [hΦ'_ae, hI.ae_integrableOn_hilbertSchmidtNorm_sq] with ω hω' hω
    rw [Real.norm_of_nonneg (setIntegral_nonneg measurableSet_Icc fun _ _ ↦ sq_nonneg _),
      ← integral_const_mul]
    exact setIntegral_mono_on hω' (hω.const_mul (C ^ 2)) measurableSet_Icc fun s hs ↦
      hΦ'_le s.toNNReal (Real.toNNReal_le_iff_le_coe.mpr hs.2) ω
  have hJ_adapt : ∀ t ≤ T, StronglyMeasurable[ℱ t] (J t) := by
    intro t _
    by_cases hta : t ≤ a
    · have h0 : J t = 0 := by
        ext ω; simp [J, max_eq_right hta, min_eq_left hab]
      rw [h0]; exact stronglyMeasurable_zero
    · have hat : a ≤ t := le_of_not_ge hta
      have hmt : min (max t a) b ≤ t := by
        rw [max_eq_left hat]; exact min_le_left t b
      exact isBoundedBilinearMap_apply.continuous.comp_stronglyMeasurable
        ((hL_meas.mono (ℱ.mono hat)).prodMk
          (((hI.hasContinuousSupMoment.stronglyAdapted
              ((min_le_right _ b).trans hbT)).mono (ℱ.mono hmt)).sub
            ((hI.hasContinuousSupMoment.stronglyAdapted (hab.trans hbT)).mono (ℱ.mono hat))))
  have hJ_cont (ω : Ω) : ContinuousOn (fun t : ℝ≥0 ↦ J t ω) (Iic T) := by
    have hm_maps : MapsTo (fun t : ℝ≥0 ↦ min (max t a) b) (Iic T) (Iic T) := fun t _ ↦
      (min_le_right _ b).trans hbT
    have hm_cont : Continuous (fun t : ℝ≥0 ↦ min (max t a) b) :=
      (continuous_id.max continuous_const).min continuous_const
    exact ((L ω).continuous.comp_continuousOn
      (((hI.hasContinuousSupMoment.continuousOn_path ω).comp hm_cont.continuousOn hm_maps).sub
        continuousOn_const))
  have hJ_sup : HasContinuousSupMoment ℱ P T 2 J := by
    refine ⟨hJ_adapt, hJ_cont, ?_⟩
    have hmeas := measurable_sSup_norm_image_Iic (T := T)
      (fun t ht ↦ (hJ_adapt t ht).mono (ℱ.le t)) hJ_cont
    refine (hI.hasContinuousSupMoment.memLp_sSup_norm.const_mul (2 * C)).mono'
      hmeas.aestronglyMeasurable (Eventually.of_forall fun ω ↦ ?_)
    have hcomp : IsCompact (Iic T) := by rw [← Icc_bot]; exact isCompact_Icc
    have hbdd_I : BddAbove ((fun t : ℝ≥0 ↦ ‖I t ω‖) '' Iic T) :=
      (hcomp.image_of_continuousOn (hI.hasContinuousSupMoment.continuousOn_path ω).norm).bddAbove
    have hbdd_J : BddAbove ((fun t : ℝ≥0 ↦ ‖J t ω‖) '' Iic T) :=
      (hcomp.image_of_continuousOn (hJ_cont ω).norm).bddAbove
    have h0mem : (0 : ℝ≥0) ∈ Iic T := (zero_le : (0 : ℝ≥0) ≤ T)
    rw [Real.norm_of_nonneg ((norm_nonneg _).trans (le_csSup hbdd_J ⟨0, h0mem, rfl⟩))]
    refine csSup_le ⟨_, 0, h0mem, rfl⟩ fun _ ⟨t, _, ht'⟩ ↦ ht' ▸ ?_
    have h1 := (L ω).le_opNorm (I (min (max t a) b) ω - I a ω)
    have h2 : ‖I (min (max t a) b) ω - I a ω‖ ≤
        2 * sSup ((fun s : ℝ≥0 ↦ ‖I s ω‖) '' Iic T) := by
      have hm1 : ‖I (min (max t a) b) ω‖ ≤ sSup ((fun s : ℝ≥0 ↦ ‖I s ω‖) '' Iic T) :=
        le_csSup hbdd_I ⟨min (max t a) b, (min_le_right _ b).trans hbT, rfl⟩
      have hm2 : ‖I a ω‖ ≤ sSup ((fun s : ℝ≥0 ↦ ‖I s ω‖) '' Iic T) :=
        le_csSup hbdd_I ⟨a, hab.trans hbT, rfl⟩
      linarith [norm_sub_le (I (min (max t a) b) ω) (I a ω)]
    have h3 : ‖L ω‖ * ‖I (min (max t a) b) ω - I a ω‖ ≤
        C * (2 * sSup ((fun s : ℝ≥0 ↦ ‖I s ω‖) '' Iic T)) :=
      mul_le_mul (hL_bd ω) h2 (norm_nonneg _) hC
    linarith
  have hJ0 (ω : Ω) : J 0 ω = 0 := by simp [J, min_eq_left hab]
  obtain ⟨J', hJ', _, _, _⟩ := hβ.exists_isCylindricalHSWienerIntegral e T hΦ'_prog hΦ'_hs
    hΦ'_ae hΦ'_int
  refine hJ'.of_ae_eq hJ_sup hJ0 fun t ht ↦ ?_
  obtain ⟨n, F, τ, Ψ, hτ, _, hΨm, hΨ₂, _, hlim⟩ :=
    hβ.exists_hsStepApprox_tendsto e T hI.isStronglyProgressiveOn
      (fun s hs ω ↦ hI.isHilbertSchmidt hs ω)
      hI.ae_integrableOn_hilbertSchmidtNorm_sq hI.integrable_integral_hilbertSchmidtNorm_sq
  let g : ℕ → ℝ≥0 := fun i ↦ if i = 0 then a else b
  choose k σ hσ hsub₁ hsub₂ using fun m ↦ exists_merged_grid (n₁ := n m) (n₂ := 1) (τ m) g
  choose Ψ' hΨ'm hΨ'₂ helem' hstep' using fun m ↦
    refine_elem_grid (β := β) e (F' := F m) (Finset.Subset.refl (F m))
      (hτ m) (hΨm m) (hΨ₂ m) (hσ m) (hsub₁ m)
  let ΨL (m j : ℕ) (ω : Ω) : U →L[ℝ] H' :=
    if a ≤ σ m j ∧ σ m (j + 1) ≤ b then (L ω).comp (Ψ' m j ω) else 0
  have hΨLm (m j : ℕ) (hj : j < k m) (l : κ) (hl : l ∈ F m) :
      StronglyMeasurable[ℱ (σ m j)] (fun ω ↦ ΨL m j ω (e l)) := by
    by_cases hcond : a ≤ σ m j ∧ σ m (j + 1) ≤ b
    · simp only [ΨL, hcond.1, hcond.2, and_self, ↓reduceIte, ContinuousLinearMap.comp_apply]
      exact isBoundedBilinearMap_apply.continuous.comp_stronglyMeasurable
        ((hL_meas.mono (ℱ.mono hcond.1)).prodMk (hΨ'm m j hj l hl))
    · simp only [ΨL, hcond, ↓reduceIte, zero_apply]
      exact stronglyMeasurable_zero
  have hΨL₂ (m j : ℕ) (hj : j < k m) (l : κ) (hl : l ∈ F m) :
      MemLp (fun ω ↦ ΨL m j ω (e l)) 2 P := by
    by_cases hcond : a ≤ σ m j ∧ σ m (j + 1) ≤ b
    · refine ((hΨ'₂ m j hj l hl).norm.const_mul C).mono'
        ((hΨLm m j hj l hl).mono (ℱ.le _)).aestronglyMeasurable (Eventually.of_forall fun ω ↦ ?_)
      simp only [ΨL, hcond.1, hcond.2, and_self, ↓reduceIte, ContinuousLinearMap.comp_apply]
      exact ((L ω).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hL_bd ω) (norm_nonneg _))
    · simp [ΨL, hcond]
  have hstepL (m : ℕ) (s : ℝ) (_ : 0 < s) (ω : Ω) :
      hsStepApprox e (F m) (σ m) (ΨL m) (k m) s ω =
        if s.toNNReal ∈ Ioc a b then (L ω).comp (hsStepApprox e (F m) (τ m) (Ψ m) (n m) s ω)
        else 0 := by
    obtain ⟨ja, hja_le, hja_eq⟩ := hsub₂ m 0 (by omega)
    obtain ⟨jb, hjb_le, hjb_eq⟩ := hsub₂ m 1 (by omega)
    simp only [g, ↓reduceIte, one_ne_zero] at hja_eq hjb_eq
    have hs_iff : s.toNNReal ∈ Ioc a b ↔ (a : ℝ) < s ∧ s ≤ (b : ℝ) := by
      simp only [mem_Ioc, Real.lt_toNNReal_iff_coe_lt, Real.toNNReal_le_iff_le_coe]
    rw [← hstep' m s ω, hsStepApprox_def, hsStepApprox_def]
    by_cases hsab : s.toNNReal ∈ Ioc a b
    · have hsab' := hs_iff.mp hsab
      simp only [hsab, ↓reduceIte]
      ext u
      simp only [ContinuousLinearMap.comp_apply, sum_apply, map_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjlt := Finset.mem_range.mp hj
      by_cases hsj : s ∈ Ioc (σ m j : ℝ) (σ m (j + 1) : ℝ)
      · have hcond : a ≤ σ m j ∧ σ m (j + 1) ≤ b := by
          constructor
          · by_contra hlt
            have h1 : σ m j < σ m ja := hja_eq.symm ▸ lt_of_not_ge hlt
            have hlt_idx : j < ja :=
              lt_of_not_ge fun hge ↦ h1.not_ge ((hσ m).monotoneOn (mem_Iic.mpr hja_le)
                (mem_Iic.mpr hjlt.le) hge)
            have hle_a : σ m (j + 1) ≤ a := hja_eq ▸ (hσ m).monotoneOn
              (mem_Iic.mpr (Nat.succ_le_of_lt hjlt)) (mem_Iic.mpr hja_le)
              (Nat.succ_le_of_lt hlt_idx)
            exact hsab'.1.not_ge (hsj.2.trans (NNReal.coe_le_coe.mpr hle_a))
          · by_contra hlt
            have h1 : σ m jb < σ m (j + 1) := hjb_eq.symm ▸ lt_of_not_ge hlt
            have hlt_idx : jb < j + 1 :=
              lt_of_not_ge fun hge ↦ h1.not_ge ((hσ m).monotoneOn
                (mem_Iic.mpr (Nat.succ_le_of_lt hjlt)) (mem_Iic.mpr hjb_le) hge)
            have hle_b : b ≤ σ m j := hjb_eq ▸ (hσ m).monotoneOn (mem_Iic.mpr hjb_le)
              (mem_Iic.mpr hjlt.le) (Nat.le_of_lt_succ hlt_idx)
            exact hsj.1.not_ge (hsab'.2.trans (NNReal.coe_le_coe.mpr hle_b))
        rw [Set.indicator_of_mem hsj, Set.indicator_of_mem hsj]
        simp only [sum_apply, map_sum]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        simp [ΨL, hcond]
      · simp [hsj]
    · simp only [hsab, ↓reduceIte]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      by_cases hcond : a ≤ σ m j ∧ σ m (j + 1) ≤ b
      · refine Set.indicator_of_notMem (fun hsj ↦ hsab (hs_iff.mpr ?_)) _
        exact ⟨(NNReal.coe_le_coe.mpr hcond.1).trans_lt hsj.1,
          hsj.2.trans (NNReal.coe_le_coe.mpr hcond.2)⟩
      · by_cases hsj : s ∈ Ioc (σ m j : ℝ) (σ m (j + 1) : ℝ)
        · rw [Set.indicator_of_mem hsj]; simp [ΨL, hcond]
        · rw [Set.indicator_of_notMem hsj]
  have helemL (m : ℕ) (ω : Ω) :
      cylindricalElemIntegral e β (fun j ↦ min (σ m j) t) (ΨL m) (F m) (k m) ω =
        L ω (cylindricalElemIntegral e β (fun i ↦ min (τ m i) (min (max t a) b))
            (Ψ m) (F m) (n m) ω -
          cylindricalElemIntegral e β (fun i ↦ min (τ m i) a) (Ψ m) (F m) (n m) ω) := by
    obtain ⟨ja, hja_le, hja_eq⟩ := hsub₂ m 0 (by omega)
    obtain ⟨jb, hjb_le, hjb_eq⟩ := hsub₂ m 1 (by omega)
    simp only [g, ↓reduceIte, one_ne_zero] at hja_eq hjb_eq
    rw [← helem' m (min (max t a) b) ω, ← helem' m a ω]
    simp only [cylindricalElemIntegral_apply, map_sub, map_sum, map_smul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjlt := Finset.mem_range.mp hj
    have hσ_le : σ m j ≤ σ m (j + 1) :=
      (hσ m).monotoneOn (mem_Iic.mpr hjlt.le) (mem_Iic.mpr (Nat.succ_le_of_lt hjlt)) (Nat.le_succ j)
    by_cases hcond : a ≤ σ m j ∧ σ m (j + 1) ≤ b
    · refine Finset.sum_congr rfl fun l _ ↦ ?_
      simp only [ΨL, hcond.1, hcond.2, and_self, ↓reduceIte, ContinuousLinearMap.comp_apply]
      have ha1 : min (σ m (j + 1)) a = a := min_eq_right (hcond.1.trans hσ_le)
      have ha0 : min (σ m j) a = a := min_eq_right hcond.1
      rw [ha1, ha0, sub_self, zero_smul, sub_zero]
      by_cases hta : t ≤ a
      · have h1 : min (σ m (j + 1)) t = t := min_eq_right (hta.trans (hcond.1.trans hσ_le))
        have h0 : min (σ m j) t = t := min_eq_right (hta.trans hcond.1)
        have h2 : min (max t a) b = a := by rw [max_eq_right hta, min_eq_left hab]
        rw [h1, h0, h2, ha1, ha0, sub_self, sub_self]
      · have hat : a ≤ t := le_of_not_ge hta
        rw [max_eq_left hat]
        have h1 : min (σ m (j + 1)) (min t b) = min (σ m (j + 1)) t := by
          rw [min_comm t b, ← min_assoc, min_eq_left hcond.2]
        have h0 : min (σ m j) (min t b) = min (σ m j) t := by
          rw [min_comm t b, ← min_assoc, min_eq_left (hσ_le.trans hcond.2)]
        rw [h1, h0]
    · have hzero_L : ∑ x ∈ F m, (β x (min (σ m (j + 1)) t) ω - β x (min (σ m j) t) ω) •
          ΨL m j ω (e x) = 0 :=
        Finset.sum_eq_zero fun l _ ↦ by simp [ΨL, hcond]
      rw [hzero_L]; symm
      refine Finset.sum_eq_zero fun l _ ↦ ?_
      have hor : σ m (j + 1) ≤ a ∨ b ≤ σ m j := by
        by_contra hneither
        push Not at hneither
        have hlt1 : ja < j + 1 := lt_of_not_ge fun hge ↦
          hneither.1.not_ge (hja_eq ▸ (hσ m).monotoneOn (mem_Iic.mpr (Nat.succ_le_of_lt hjlt))
            (mem_Iic.mpr hja_le) hge)
        have hlt2 : j < jb := lt_of_not_ge fun hge ↦
          hneither.2.not_ge (hjb_eq ▸ (hσ m).monotoneOn (mem_Iic.mpr hjb_le)
            (mem_Iic.mpr hjlt.le) hge)
        exact hcond ⟨hja_eq ▸ (hσ m).monotoneOn (mem_Iic.mpr hja_le) (mem_Iic.mpr hjlt.le)
            (Nat.le_of_lt_succ hlt1),
          hjb_eq ▸ (hσ m).monotoneOn (mem_Iic.mpr (Nat.succ_le_of_lt hjlt)) (mem_Iic.mpr hjb_le)
            (Nat.succ_le_of_lt hlt2)⟩
      rcases hor with hle_a | hge_b
      · have ha_le_m : a ≤ min (max t a) b := le_min (le_max_right t a) hab
        rw [min_eq_left (hle_a.trans ha_le_m), min_eq_left ((hσ_le.trans hle_a).trans ha_le_m),
          min_eq_left hle_a, min_eq_left (hσ_le.trans hle_a), sub_self]
      · have hm_le_b : min (max t a) b ≤ b := min_le_right _ b
        rw [min_eq_right (hm_le_b.trans (hge_b.trans hσ_le)), min_eq_right (hm_le_b.trans hge_b),
          min_eq_right (hab.trans (hge_b.trans hσ_le)), min_eq_right (hab.trans hge_b),
          sub_self, sub_self, zero_smul, sub_self]
  have hlimL : Tendsto (fun m ↦ ∫ ω, (∫ s in Icc (0 : ℝ) t,
      (Φ' s.toNNReal ω - hsStepApprox e (F m) (σ m) (ΨL m) (k m) s ω).hilbertSchmidtNorm ^ 2) ∂P)
      atTop (𝓝 0) := by
    have hlim_t := tendsto_hs_stepApprox_restrict e ht hI.isStronglyProgressiveOn
      (fun s hs ω ↦ hI.isHilbertSchmidt hs ω) hI.ae_integrableOn_hilbertSchmidtNorm_sq
      hI.integrable_integral_hilbertSchmidtNorm_sq hτ hΨm hΨ₂ hlim
    refine squeeze_zero (fun _ ↦ integral_nonneg fun _ ↦
      setIntegral_nonneg measurableSet_Icc fun _ _ ↦ sq_nonneg _) (fun m ↦ ?_)
      (by simpa using hlim_t.const_mul (C ^ 2))
    obtain ⟨h1_ae, h1_int⟩ := integrable_hs_sub_stepApprox e ht hΦ'_prog hΦ'_hs hΦ'_ae hΦ'_int
      (hσ m).monotoneOn (hΨLm m) (hΨL₂ m)
    obtain ⟨h2_ae, h2_int⟩ := integrable_hs_sub_stepApprox e ht hI.isStronglyProgressiveOn
      (fun s hs ω ↦ hI.isHilbertSchmidt hs ω) hI.ae_integrableOn_hilbertSchmidtNorm_sq
      hI.integrable_integral_hilbertSchmidtNorm_sq (hτ m) (hΨm m) (hΨ₂ m)
    rw [← integral_const_mul]
    refine integral_mono_ae h1_int (h2_int.const_mul (C ^ 2)) ?_
    filter_upwards [h1_ae, h2_ae] with ω h1ω h2ω
    rw [integral_Icc_eq_integral_Ioc, integral_Icc_eq_integral_Ioc, ← integral_const_mul]
    refine setIntegral_mono_on (h1ω.mono_set Ioc_subset_Icc_self)
      ((h2ω.mono_set Ioc_subset_Icc_self).const_mul (C ^ 2)) measurableSet_Ioc fun s hs ↦ ?_
    rw [hstepL m s hs.1 ω]
    by_cases hmem : s.toNNReal ∈ Ioc a b
    · simp only [Φ', hmem, ↓reduceIte, ← ContinuousLinearMap.comp_sub]
      have hhs_d := (hI.isHilbertSchmidt ((Real.toNNReal_le_iff_le_coe.mpr hs.2).trans ht) ω).sub
        (hsStepApprox_isHilbertSchmidt e (F m) (τ m) (Ψ m) (n m) s ω)
      have hle := (hilbertSchmidtNorm_comp_left_le hhs_d (L ω)).trans
        (mul_le_mul_of_nonneg_right (hL_bd ω) (ContinuousLinearMap.hilbertSchmidtNorm_nonneg _))
      simpa [mul_pow] using pow_le_pow_left₀ (ContinuousLinearMap.hilbertSchmidtNorm_nonneg _) hle 2
    · simp only [Φ', hmem, ↓reduceIte, sub_self, ContinuousLinearMap.hilbertSchmidtNorm_zero,
        zero_pow two_ne_zero]; positivity
  have htJ' := hJ'.tendsto_elemIntegral ht (fun m ↦ (hσ m).monotoneOn) hΨLm hΨL₂ hlimL
  have ht_m := hI.tendsto_elemIntegral ((min_le_right (max t a) b).trans hbT) hτ hΨm hΨ₂
    (tendsto_hs_stepApprox_restrict e ((min_le_right (max t a) b).trans hbT)
      hI.isStronglyProgressiveOn (fun s hs ω ↦ hI.isHilbertSchmidt hs ω)
      hI.ae_integrableOn_hilbertSchmidtNorm_sq hI.integrable_integral_hilbertSchmidtNorm_sq
      hτ hΨm hΨ₂ hlim)
  have ht_a := hI.tendsto_elemIntegral (hab.trans hbT) hτ hΨm hΨ₂
    (tendsto_hs_stepApprox_restrict e (hab.trans hbT) hI.isStronglyProgressiveOn
      (fun s hs ω ↦ hI.isHilbertSchmidt hs ω) hI.ae_integrableOn_hilbertSchmidtNorm_sq
      hI.integrable_integral_hilbertSchmidtNorm_sq hτ hΨm hΨ₂ hlim)
  have hmemJ := hJ_sup.memLp_eval ht
  have hmemJ' := hJ'.hasContinuousSupMoment.memLp_eval ht
  have h0 : ∫ ω, ‖J t ω - J' t ω‖ ^ 2 ∂P = 0 := by
    have hle (m : ℕ) : ∫ ω, ‖J t ω - J' t ω‖ ^ 2 ∂P ≤
        4 * C ^ 2 * (∫ ω, ‖cylindricalElemIntegral e β (fun i ↦ min (τ m i) (min (max t a) b))
          (Ψ m) (F m) (n m) ω - I (min (max t a) b) ω‖ ^ 2 ∂P) +
        4 * C ^ 2 * (∫ ω, ‖cylindricalElemIntegral e β (fun i ↦ min (τ m i) a)
          (Ψ m) (F m) (n m) ω - I a ω‖ ^ 2 ∂P) +
        2 * (∫ ω, ‖cylindricalElemIntegral e β (fun j ↦ min (σ m j) t)
          (ΨL m) (F m) (k m) ω - J' t ω‖ ^ 2 ∂P) := by
      have hmE := (hβ.isCylindricalPreBrownian.memLp_and_integral_cylindricalElemIntegral_min e t
        (hσ m).monotoneOn (hΨLm m) (hΨL₂ m)).1
      have htri1 := integral_norm_sub_sq_tri_le hmemJ hmE hmemJ'
      have hmEm := (hβ.isCylindricalPreBrownian.memLp_and_integral_cylindricalElemIntegral_min e
        (min (max t a) b) (hτ m) (hΨm m) (hΨ₂ m)).1
      have hmEa := (hβ.isCylindricalPreBrownian.memLp_and_integral_cylindricalElemIntegral_min e
        a (hτ m) (hΨm m) (hΨ₂ m)).1
      have h1 : Integrable (fun ω ↦ ‖cylindricalElemIntegral e β
          (fun i ↦ min (τ m i) (min (max t a) b)) (Ψ m) (F m) (n m) ω -
            I (min (max t a) b) ω‖ ^ 2) P :=
        (hmEm.sub (hI.hasContinuousSupMoment.memLp_eval
          ((min_le_right (max t a) b).trans hbT))).norm.integrable_sq
      have h2 : Integrable (fun ω ↦ ‖cylindricalElemIntegral e β
          (fun i ↦ min (τ m i) a) (Ψ m) (F m) (n m) ω - I a ω‖ ^ 2) P :=
        (hmEa.sub (hI.hasContinuousSupMoment.memLp_eval
          (hab.trans hbT))).norm.integrable_sq
      have htri2 : ∫ ω, ‖J t ω - cylindricalElemIntegral e β (fun j ↦ min (σ m j) t)
          (ΨL m) (F m) (k m) ω‖ ^ 2 ∂P ≤
          2 * C ^ 2 * (∫ ω, ‖cylindricalElemIntegral e β (fun i ↦ min (τ m i) (min (max t a) b))
            (Ψ m) (F m) (n m) ω - I (min (max t a) b) ω‖ ^ 2 ∂P) +
          2 * C ^ 2 * (∫ ω, ‖cylindricalElemIntegral e β (fun i ↦ min (τ m i) a)
            (Ψ m) (F m) (n m) ω - I a ω‖ ^ 2 ∂P) := by
        rw [← integral_const_mul, ← integral_const_mul,
          ← integral_add (h1.const_mul (2 * C ^ 2)) (h2.const_mul (2 * C ^ 2))]
        refine integral_mono ((hmemJ.sub hmE).norm.integrable_sq)
          ((h1.const_mul (2 * C ^ 2)).fun_add (h2.const_mul (2 * C ^ 2))) fun ω ↦ ?_
        rw [helemL m ω]; dsimp only [J]; rw [← map_sub]
        have hdiff : (I (min (max t a) b) ω - I a ω) -
            (cylindricalElemIntegral e β (fun i ↦ min (τ m i) (min (max t a) b))
              (Ψ m) (F m) (n m) ω -
              cylindricalElemIntegral e β (fun i ↦ min (τ m i) a) (Ψ m) (F m) (n m) ω) =
            -(cylindricalElemIntegral e β (fun i ↦ min (τ m i) (min (max t a) b))
              (Ψ m) (F m) (n m) ω - I (min (max t a) b) ω) +
            (cylindricalElemIntegral e β (fun i ↦ min (τ m i) a) (Ψ m) (F m) (n m) ω -
              I a ω) := by abel
        set u := ‖cylindricalElemIntegral e β (fun i ↦ min (τ m i) (min (max t a) b))
          (Ψ m) (F m) (n m) ω - I (min (max t a) b) ω‖
        set v := ‖cylindricalElemIntegral e β (fun i ↦ min (τ m i) a) (Ψ m) (F m) (n m) ω -
          I a ω‖
        have hle1 : ‖L ω ((I (min (max t a) b) ω - I a ω) -
            (cylindricalElemIntegral e β (fun i ↦ min (τ m i) (min (max t a) b))
              (Ψ m) (F m) (n m) ω -
              cylindricalElemIntegral e β (fun i ↦ min (τ m i) a) (Ψ m) (F m) (n m) ω))‖ ≤
            C * (u + v) := by
          refine ((L ω).le_opNorm _).trans (mul_le_mul (hL_bd ω) ?_ (norm_nonneg _) hC)
          rw [hdiff]
          have := norm_add_le
            (-(cylindricalElemIntegral e β (fun i ↦ min (τ m i) (min (max t a) b))
              (Ψ m) (F m) (n m) ω - I (min (max t a) b) ω))
            (cylindricalElemIntegral e β (fun i ↦ min (τ m i) a) (Ψ m) (F m) (n m) ω - I a ω)
          rwa [norm_neg] at this
        have hsq := pow_le_pow_left₀ (norm_nonneg _) hle1 2
        have h2uv : (u + v) ^ 2 ≤ 2 * u ^ 2 + 2 * v ^ 2 := by nlinarith [sq_nonneg (u - v)]
        have hmul := mul_le_mul_of_nonneg_left h2uv (sq_nonneg C)
        linarith [show (C * (u + v)) ^ 2 = C ^ 2 * (u + v) ^ 2 by ring]
      linarith
    exact le_antisymm (ge_of_tendsto'
      (by simpa using ((ht_m.const_mul (4 * C ^ 2)).add
        (ht_a.const_mul (4 * C ^ 2))).add (htJ'.const_mul 2)) hle)
      (integral_nonneg fun _ ↦ sq_nonneg _)
  filter_upwards [(integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun _ ↦ sq_nonneg _)
    ((hmemJ.sub hmemJ').norm.integrable_sq)).mp h0] with ω hω
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hω))

/-- **Bounded linear operator composition** on the left of a cylindrical Hilbert–Schmidt Wiener
integral. -/
theorem IsCylindricalHSWienerIntegral.comp_left
    {H' : Type*} [NormedAddCommGroup H'] [InnerProductSpace ℝ H'] [CompleteSpace H']
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {β : κ → ℝ≥0 → Ω → ℝ}
    (hβ : IsNormalCylindricalBrownian ℱ β P) {e : HilbertBasis κ ℝ U} {T : ℝ≥0}
    (L : H →L[ℝ] H') {Φ : ℝ≥0 → Ω → (U →L[ℝ] H)} {I : ℝ≥0 → Ω → H}
    (hI : IsCylindricalHSWienerIntegral ℱ P β e T Φ I) :
    IsCylindricalHSWienerIntegral ℱ P β e T
      (fun s ω ↦ L.comp (Φ s ω)) (fun t ω ↦ L (I t ω)) := by
  have h1 := hI.indicator_Ioc_comp_left hβ (zero_le : (0 : ℝ≥0) ≤ T) le_rfl
    (L := fun _ ↦ L) stronglyMeasurable_const (norm_nonneg L) (fun _ ↦ le_rfl)
  have h2 := h1.congr_integrand_ae
    (hI.isStronglyProgressiveOn.comp_continuous
      ((isBoundedBilinearMap_comp (𝕜 := ℝ) (E := U) (F := H) (G := H')).continuous_right))
    (fun s hs ω ↦ (hI.isHilbertSchmidt hs ω).comp_left L)
    (Eventually.of_forall fun ω ↦ by
      have hne0 : ∀ᵐ s : ℝ ∂(volume.restrict (Icc (0 : ℝ) T)), s ≠ 0 :=
        ae_restrict_of_ae (ae_iff.mpr (by simp [measure_singleton]))
      filter_upwards [ae_restrict_mem measurableSet_Icc, hne0] with s hs hs0
      have hpos : (0 : ℝ≥0) < s.toNNReal :=
        Real.toNNReal_pos.mpr (lt_of_le_of_ne hs.1 hs0.symm)
      have hmem : s.toNNReal ∈ Ioc (0 : ℝ≥0) T := ⟨hpos, Real.toNNReal_le_iff_le_coe.mpr hs.2⟩
      simp [hmem])
  have hJ_sup : HasContinuousSupMoment ℱ P T 2 (fun t ω ↦ L (I t ω)) := by
    refine ⟨fun t ht ↦ L.continuous.comp_stronglyMeasurable
        (hI.hasContinuousSupMoment.stronglyAdapted ht),
      fun ω ↦ L.continuous.comp_continuousOn (hI.hasContinuousSupMoment.continuousOn_path ω), ?_⟩
    have hmeas := measurable_sSup_norm_image_Iic (T := T)
      (fun t ht ↦ (L.continuous.comp_stronglyMeasurable
        (hI.hasContinuousSupMoment.stronglyAdapted ht)).mono (ℱ.le t))
      (fun ω ↦ L.continuous.comp_continuousOn (hI.hasContinuousSupMoment.continuousOn_path ω))
    refine (hI.hasContinuousSupMoment.memLp_sSup_norm.const_mul ‖L‖).mono'
      hmeas.aestronglyMeasurable (Eventually.of_forall fun ω ↦ ?_)
    have hcomp : IsCompact (Iic T) := by rw [← Icc_bot]; exact isCompact_Icc
    have hbdd_I : BddAbove ((fun t : ℝ≥0 ↦ ‖I t ω‖) '' Iic T) :=
      (hcomp.image_of_continuousOn (hI.hasContinuousSupMoment.continuousOn_path ω).norm).bddAbove
    have hbdd_L : BddAbove ((fun t : ℝ≥0 ↦ ‖L (I t ω)‖) '' Iic T) :=
      (hcomp.image_of_continuousOn (L.continuous.comp_continuousOn
        (hI.hasContinuousSupMoment.continuousOn_path ω)).norm).bddAbove
    have h0mem : (0 : ℝ≥0) ∈ Iic T := (zero_le : (0 : ℝ≥0) ≤ T)
    rw [Real.norm_of_nonneg ((norm_nonneg _).trans (le_csSup hbdd_L ⟨0, h0mem, rfl⟩))]
    refine csSup_le ⟨_, 0, h0mem, rfl⟩ fun _ ⟨t, ht, ht'⟩ ↦ ht' ▸ ?_
    exact (L.le_opNorm (I t ω)).trans
      (mul_le_mul_of_nonneg_left (le_csSup hbdd_I ⟨t, ht, rfl⟩) (norm_nonneg L))
  exact h2.of_ae_eq hJ_sup (fun ω ↦ by simp [hI.eval_zero ω]) fun t ht ↦
    Eventually.of_forall fun ω ↦ by simp [min_eq_left ht, hI.eval_zero ω]

/-- **Scalar multiplication** of a cylindrical Hilbert–Schmidt Wiener integral. -/
theorem IsCylindricalHSWienerIntegral.wSmul
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {β : κ → ℝ≥0 → Ω → ℝ}
    (hβ : IsNormalCylindricalBrownian ℱ β P) {e : HilbertBasis κ ℝ U} {T : ℝ≥0}
    (c : ℝ) {Φ : ℝ≥0 → Ω → (U →L[ℝ] H)} {I : ℝ≥0 → Ω → H}
    (hI : IsCylindricalHSWienerIntegral ℱ P β e T Φ I) :
    IsCylindricalHSWienerIntegral ℱ P β e T
      (fun t ω ↦ c • Φ t ω) (fun t ω ↦ c • I t ω) := by
  simpa using hI.comp_left hβ (c • ContinuousLinearMap.id ℝ H)

/-- **Subtraction** of cylindrical Hilbert–Schmidt Wiener integrals. -/
theorem IsCylindricalHSWienerIntegral.wSub
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {β : κ → ℝ≥0 → Ω → ℝ}
    (hβ : IsNormalCylindricalBrownian ℱ β P) {e : HilbertBasis κ ℝ U} {T : ℝ≥0}
    {Φ₁ Φ₂ : ℝ≥0 → Ω → (U →L[ℝ] H)} {I₁ I₂ : ℝ≥0 → Ω → H}
    (hI₁ : IsCylindricalHSWienerIntegral ℱ P β e T Φ₁ I₁)
    (hI₂ : IsCylindricalHSWienerIntegral ℱ P β e T Φ₂ I₂) :
    IsCylindricalHSWienerIntegral ℱ P β e T
      (fun t ω ↦ Φ₁ t ω - Φ₂ t ω) (fun t ω ↦ I₁ t ω - I₂ t ω) := by
  simpa [sub_eq_add_neg] using hI₁.wAdd hβ (hI₂.wSmul hβ (-1))

/-- **Inner product with a fixed vector `v : H`** commutes with the cylindrical Hilbert–Schmidt
Wiener integral. -/
theorem IsCylindricalHSWienerIntegral.inner_const
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {β : κ → ℝ≥0 → Ω → ℝ}
    (hβ : IsNormalCylindricalBrownian ℱ β P) {e : HilbertBasis κ ℝ U} {T : ℝ≥0}
    (v : H) {Φ : ℝ≥0 → Ω → (U →L[ℝ] H)} {I : ℝ≥0 → Ω → H}
    (hI : IsCylindricalHSWienerIntegral ℱ P β e T Φ I) :
    IsCylindricalHSWienerIntegral ℱ P β e T
      (fun s ω ↦ (innerSL ℝ v).comp (Φ s ω)) (fun t ω ↦ ⟪v, I t ω⟫_ℝ) :=
  hI.comp_left hβ (innerSL ℝ v)

end WienerExistenceAndCalculus

end ProbabilityTheory

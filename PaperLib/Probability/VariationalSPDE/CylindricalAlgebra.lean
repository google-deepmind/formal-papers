module

public import PaperLib.Probability.VariationalSPDE.CylindricalExistence

import TauCeti.Data.Finset.Sort

/-!
# Cylindrical Hilbert–Schmidt Wiener Integrals: Uniqueness, Martingale Property, and Linearity

This module establishes the algebraic and martingale calculus of cylindrical Hilbert–Schmidt
Wiener integrals on `[0, T]`:
- `IsCylindricalHSWienerIntegral.congr_process_ae`: transfer along `P`-a.e. pointwise equality.
- `IsCylindricalHSWienerIntegral.ae_eq_eval` and `.ae_forall_eq`: uniqueness up to
  indistinguishability on `[0, T]`.
- `IsCylindricalHSWienerIntegral.martingale_min`: stopping at `T` yields an `ℱ`-martingale.
- `IsCylindricalHSWienerIntegral.integral_norm_sub_sq_eq`: increment Itô isometry on `[s, t]`.
- `IsCylindricalHSWienerIntegral.add`, `.comp_clm`, `.smul`, `.neg`, `.sub`, `.finset_sum`:
  linearity and left composition with bounded linear operators.
- `IsCylindricalHSWienerIntegral.inner_sub_ae_eq`: pulling a bounded `ℱ a`-measurable inner
  product outside a cylindrical Wiener integral over `(a, b] ⊆ [0, T]`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set Finset TauCeti TauCeti.Probability
open scoped NNReal ENNReal InnerProductSpace Topology

namespace ProbabilityTheory

/-! ### Algebraic and integrability helpers -/

section AlgebraHelpers

/-- Increment identity for clamped step endpoints on `[s, t]`. -/
theorem sub_min_eq_sub_max_min {f : ℝ≥0 → ℝ} {a b s t : ℝ≥0} (hab : a ≤ b) (hst : s ≤ t) :
    f (min b t) - f (min a t) - (f (min b s) - f (min a s)) =
      f (max s (min b t)) - f (max s (min a t)) := by
  by_cases h1 : b ≤ s
  · have h2 : a ≤ s := hab.trans h1
    rw [min_eq_left (h1.trans hst), min_eq_left (h2.trans hst), min_eq_left h1, min_eq_left h2,
      max_eq_left h1, max_eq_left h2]; ring
  · push Not at h1
    by_cases h2 : a ≤ s
    · rw [min_eq_right h1.le, min_eq_left h2, min_eq_left (h2.trans hst),
        max_eq_right (le_min h1.le hst), max_eq_left h2]; ring
    · push Not at h2
      rw [min_eq_right h1.le, min_eq_right h2.le,
        max_eq_right (le_min h1.le hst), max_eq_right (le_min h2.le hst)]; ring

/-- Clamping a half-open interval `(x, y]` to `(a, b]` yields the intersection `(x, y] ∩ (a, b]`. -/
theorem Ioc_max_min_eq_inter {a b x y : ℝ≥0} (hxy : x ≤ y) (hab : a ≤ b) :
    Set.Ioc ((max a (min x b) : ℝ≥0) : ℝ) ((max a (min y b) : ℝ≥0) : ℝ) =
      Set.Ioc (x : ℝ) (y : ℝ) ∩ Set.Ioc (a : ℝ) (b : ℝ) := by
  ext s
  simp only [Set.mem_inter_iff, Set.mem_Ioc, NNReal.coe_max, NNReal.coe_min]
  have hab' : (a : ℝ) ≤ (b : ℝ) := NNReal.coe_le_coe.mpr hab
  have hxy' : (x : ℝ) ≤ (y : ℝ) := NNReal.coe_le_coe.mpr hxy
  constructor
  · rintro ⟨h1, h2⟩
    have has : (a : ℝ) < s := lt_of_le_of_lt (le_max_left _ _) h1
    have hmin_lt : min (x : ℝ) (b : ℝ) < s := lt_of_le_of_lt (le_max_right _ _) h1
    rcases le_max_iff.mp h2 with hsa | hle_min
    · linarith
    · have hsy : s ≤ (y : ℝ) := hle_min.trans (min_le_left _ _)
      have hsb : s ≤ (b : ℝ) := hle_min.trans (min_le_right _ _)
      have hxs : (x : ℝ) < s := by
        rcases min_lt_iff.mp hmin_lt with h | h
        · exact h
        · linarith
      exact ⟨⟨hxs, hsy⟩, ⟨has, hsb⟩⟩
  · rintro ⟨⟨hxs, hsy⟩, ⟨has, hsb⟩⟩
    exact ⟨max_lt has (min_lt_iff.mpr (Or.inl hxs)),
      le_max_of_le_right (le_min hsy hsb)⟩

private lemma isCompact_Iic_nnreal (T : ℝ≥0) : IsCompact (Set.Iic T) := by
  rw [← Set.Icc_bot]; exact isCompact_Icc

/-- Operator norm bound for the inner-product functional `innerSL ℝ x`. -/
theorem norm_innerSL_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (x : H) : ‖innerSL ℝ x‖ ≤ ‖x‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg x) fun y ↦ by
    rw [innerSL_apply_apply]
    exact abs_real_inner_le_norm x y

/-- Uniqueness of `L²` limits in expectation of squared norms. -/
theorem ae_eq_of_tendsto_integral_norm_sq_sub {Ω E : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [NormedAddCommGroup E] {f : ℕ → Ω → E} {g₁ g₂ : Ω → E}
    (hf : ∀ m, MemLp (f m) 2 P) (hg₁ : MemLp g₁ 2 P) (hg₂ : MemLp g₂ 2 P)
    (h1 : Tendsto (fun m ↦ ∫ ω, ‖f m ω - g₁ ω‖ ^ 2 ∂P) atTop (𝓝 0))
    (h2 : Tendsto (fun m ↦ ∫ ω, ‖f m ω - g₂ ω‖ ^ 2 ∂P) atTop (𝓝 0)) :
    g₁ =ᵐ[P] g₂ := by
  have hint : Integrable (fun ω ↦ ‖g₁ ω - g₂ ω‖ ^ 2) P := (hg₁.sub hg₂).norm.integrable_sq
  have hle (m : ℕ) : ∫ ω, ‖g₁ ω - g₂ ω‖ ^ 2 ∂P ≤
      2 * ∫ ω, ‖f m ω - g₁ ω‖ ^ 2 ∂P + 2 * ∫ ω, ‖f m ω - g₂ ω‖ ^ 2 ∂P := by
    have hi1 : Integrable (fun ω ↦ ‖f m ω - g₁ ω‖ ^ 2) P := ((hf m).sub hg₁).norm.integrable_sq
    have hi2 : Integrable (fun ω ↦ ‖f m ω - g₂ ω‖ ^ 2) P := ((hf m).sub hg₂).norm.integrable_sq
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add (hi1.const_mul 2) (hi2.const_mul 2)]
    refine integral_mono hint ((hi1.const_mul 2).add (hi2.const_mul 2)) fun ω ↦ ?_
    have htri : ‖g₁ ω - g₂ ω‖ ≤ ‖f m ω - g₁ ω‖ + ‖f m ω - g₂ ω‖ := by
      rw [norm_sub_rev (f m ω) (g₁ ω)]
      simpa only [sub_add_sub_cancel] using norm_add_le (g₁ ω - f m ω) (f m ω - g₂ ω)
    have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
    dsimp only [Pi.add_apply]
    nlinarith [sq_nonneg (‖f m ω - g₁ ω‖ - ‖f m ω - g₂ ω‖)]
  have h0 : ∫ ω, ‖g₁ ω - g₂ ω‖ ^ 2 ∂P ≤ 0 := by
    have hlim : Tendsto (fun m ↦ 2 * ∫ ω, ‖f m ω - g₁ ω‖ ^ 2 ∂P +
        2 * ∫ ω, ‖f m ω - g₂ ω‖ ^ 2 ∂P) atTop (𝓝 0) := by
      simpa only [mul_zero, add_zero] using (h1.const_mul 2).add (h2.const_mul 2)
    exact ge_of_tendsto hlim (Eventually.of_forall hle)
  have heq : ∫ ω, ‖g₁ ω - g₂ ω‖ ^ 2 ∂P = 0 :=
    le_antisymm h0 (integral_nonneg fun _ ↦ sq_nonneg _)
  filter_upwards [(integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun _ ↦ sq_nonneg _)
    hint).mp heq] with ω (hω : ‖g₁ ω - g₂ ω‖ ^ 2 = 0)
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hω))

/-- Convergence of restricted second moments under `L²` convergence. -/
theorem tendsto_setIntegral_norm_sq_of_tendsto_L2 {Ω E : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [NormedAddCommGroup E] {f : ℕ → Ω → E} {g : Ω → E}
    (hf : ∀ m, MemLp (f m) 2 P) (hg : MemLp g 2 P)
    (hlim : Tendsto (fun m ↦ ∫ ω, ‖f m ω - g ω‖ ^ 2 ∂P) atTop (𝓝 0))
    {A : Set Ω} :
    Tendsto (fun m ↦ ∫ ω in A, ‖f m ω‖ ^ 2 ∂P) atTop (𝓝 (∫ ω in A, ‖g ω‖ ^ 2 ∂P)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  set B : ℝ := ∫ ω, ‖g ω‖ ^ 2 ∂P
  have hB_nn : 0 ≤ B := integral_nonneg fun _ ↦ sq_nonneg _
  set δ : ℝ := ε / (2 * (B + 1))
  have hδ : 0 < δ := by positivity
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hlim (ε / (2 * (1 + 1 / δ))) (by positivity)
  refine ⟨N, fun m hm ↦ ?_⟩
  rw [Real.dist_eq]
  have hdiff_eq : (∫ ω in A, ‖f m ω‖ ^ 2 ∂P) - (∫ ω in A, ‖g ω‖ ^ 2 ∂P) =
      ∫ ω in A, (‖f m ω‖ ^ 2 - ‖g ω‖ ^ 2) ∂P :=
    (integral_sub (hf m).norm.integrable_sq.integrableOn hg.norm.integrable_sq.integrableOn).symm
  rw [hdiff_eq]
  have hdiff_int : Integrable (fun ω ↦ ‖f m ω - g ω‖ ^ 2) P :=
    ((hf m).sub hg).norm.integrable_sq
  have h1 : |∫ ω in A, (‖f m ω‖ ^ 2 - ‖g ω‖ ^ 2) ∂P| ≤
      ∫ ω, (δ * ‖g ω‖ ^ 2 + (1 + 1 / δ) * ‖f m ω - g ω‖ ^ 2) ∂P := by
    refine abs_integral_le_integral_abs.trans ?_
    refine (setIntegral_mono_set (f := fun ω ↦ |‖f m ω‖ ^ 2 - ‖g ω‖ ^ 2|)
      ((hf m).norm.integrable_sq.sub hg.norm.integrable_sq).abs.integrableOn
      (Eventually.of_forall fun _ ↦ abs_nonneg _)
      (Eventually.of_forall fun _ _ ↦ Set.mem_univ _)).trans ?_
    rw [Measure.restrict_univ]
    refine integral_mono ((hf m).norm.integrable_sq.sub hg.norm.integrable_sq).abs
      ((hg.norm.integrable_sq.const_mul δ).add (hdiff_int.const_mul (1 + 1 / δ))) fun ω ↦ ?_
    dsimp only [Pi.sub_apply, Pi.add_apply]
    rw [abs_sub_comm]
    have hrev : |‖g ω‖ - ‖f m ω‖| ≤ ‖f m ω - g ω‖ := by
      rw [norm_sub_rev]; exact abs_norm_sub_norm_le (g ω) (f m ω)
    exact abs_sq_sub_sq_le_young (norm_nonneg _) (norm_nonneg _) hrev hδ
  rw [integral_add (hg.norm.integrable_sq.const_mul δ) (hdiff_int.const_mul _),
    integral_const_mul, integral_const_mul] at h1
  have h2 : δ * B < ε / 2 := by
    have hpos : 0 < B + 1 := by linarith
    dsimp only [δ]
    rw [show ε / (2 * (B + 1)) * B = (ε / 2) * (B / (B + 1)) by field_simp]
    exact mul_lt_of_lt_one_right (half_pos hε) ((div_lt_one hpos).mpr (by linarith))
  have h3 : (1 + 1 / δ) * ∫ ω, ‖f m ω - g ω‖ ^ 2 ∂P < ε / 2 := by
    have hlt := hN m hm
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)] at hlt
    have hpos : 0 < 1 + 1 / δ := by positivity
    have hmul := mul_lt_mul_of_pos_left hlt hpos
    have hrhs : (1 + 1 / δ) * (ε / (2 * (1 + 1 / δ))) = ε / 2 := by field_simp
    linarith
  linarith

/-- Restriction of outer `P`-integrability from `[0, T]` to `[0, t]` (`t ≤ T`) for a nonnegative
strongly progressive process. -/
theorem integrable_setIntegral_Icc_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {T t : ℝ≥0} (ht : t ≤ T) {f : ℝ≥0 → Ω → ℝ}
    (hf_prog : IsStronglyProgressiveOn ℱ T f)
    (hf_nn : ∀ s ≤ T, ∀ ω, 0 ≤ f s ω)
    (hf_ae : ∀ᵐ ω ∂P, IntegrableOn (fun s : ℝ ↦ f s.toNNReal ω) (Set.Icc 0 T))
    (hf_int : Integrable (fun ω ↦ ∫ s in Set.Icc (0 : ℝ) T, f s.toNNReal ω) P) :
    Integrable (fun ω ↦ ∫ s in Set.Icc (0 : ℝ) t, f s.toNNReal ω) P := by
  have hsub : Set.Icc (0 : ℝ) t ⊆ Set.Icc (0 : ℝ) T :=
    Set.Icc_subset_Icc_right (NNReal.coe_le_coe.mpr ht)
  refine hf_int.mono' ?_ ?_
  · have hprod_T : StronglyMeasurable (Function.uncurry fun ω s ↦
        (Set.Icc (0 : ℝ) T).indicator (fun s ↦ f s.toNNReal ω) s) :=
      hf_prog.stronglyMeasurable_indicator_Icc.comp_measurable measurable_swap
    have hset : MeasurableSet {q : Ω × ℝ | q.2 ∈ Set.Icc (0 : ℝ) t} :=
      measurableSet_Icc.preimage measurable_snd
    have heq : (Function.uncurry fun ω s ↦ (Set.Icc (0 : ℝ) t).indicator (fun s ↦
        (Set.Icc (0 : ℝ) T).indicator (fun s ↦ f s.toNNReal ω) s) s) =
        Set.indicator {q : Ω × ℝ | q.2 ∈ Set.Icc (0 : ℝ) t}
          (Function.uncurry fun ω s ↦ (Set.Icc (0 : ℝ) T).indicator
            (fun s ↦ f s.toNNReal ω) s) := by
      ext ⟨ω, s⟩; by_cases hs : s ∈ Set.Icc (0 : ℝ) t <;> simp [Set.indicator]
    have hprod_t : StronglyMeasurable (Function.uncurry fun ω s ↦
        (Set.Icc (0 : ℝ) t).indicator (fun s ↦
          (Set.Icc (0 : ℝ) T).indicator (fun s ↦ f s.toNNReal ω) s) s) :=
      heq ▸ hprod_T.indicator hset
    refine (hprod_t.integral_prod_right (ν := volume)).aestronglyMeasurable.congr
      (Eventually.of_forall fun ω ↦ ?_)
    dsimp only
    rw [← integral_indicator measurableSet_Icc]
    refine integral_congr_ae (Eventually.of_forall fun s ↦ ?_)
    by_cases hs : s ∈ Set.Icc (0 : ℝ) t
    · simp [Set.indicator_of_mem hs, Set.indicator_of_mem (hsub hs)]
    · simp [Set.indicator_of_notMem hs]
  · filter_upwards [hf_ae] with ω hω
    rw [Real.norm_of_nonneg (setIntegral_nonneg measurableSet_Icc fun s hs ↦
      hf_nn s.toNNReal ((Real.toNNReal_le_iff_le_coe.mpr hs.2).trans ht) ω)]
    exact setIntegral_mono_set hω
      (ae_restrict_of_forall_mem measurableSet_Icc fun s hs ↦
        hf_nn s.toNNReal (Real.toNNReal_le_iff_le_coe.mpr hs.2) ω)
      (Eventually.of_forall hsub)

/-- Integrability of the squared Hilbert–Schmidt difference between a strongly progressive
process `Φ` and an elementary step approximant `hsStepApprox` on `[0, T]`. -/
theorem integrable_hs_sub_step_norm_sq {Ω κ U H : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
    [TopologicalSpace.SeparableSpace U]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} (e : HilbertBasis κ ℝ U) (T : ℝ≥0)
    {Φ : ℝ≥0 → Ω → (U →L[ℝ] H)}
    (hΦ_prog : IsStronglyProgressiveOn ℱ T Φ)
    (hΦ_hs : ∀ s ≤ T, ∀ ω, (Φ s ω).IsHilbertSchmidt)
    (hΦ_int_ae : ∀ᵐ ω ∂P, IntegrableOn (fun s : ℝ ↦ (Φ s.toNNReal ω).hilbertSchmidtNorm ^ 2)
      (Set.Icc 0 T))
    (hΦ_int : Integrable (fun ω ↦ ∫ s in Set.Icc (0 : ℝ) T,
      (Φ s.toNNReal ω).hilbertSchmidtNorm ^ 2) P)
    {n : ℕ} {F : Finset κ} {τ : ℕ → ℝ≥0} {Ψ : ℕ → Ω → (U →L[ℝ] H)}
    (hτ : MonotoneOn τ (Set.Iic n))
    (hΨm : ∀ i < n, ∀ k ∈ F, StronglyMeasurable[ℱ (τ i)] (fun ω ↦ Ψ i ω (e k)))
    (hΨ₂ : ∀ i < n, ∀ k ∈ F, MemLp (fun ω ↦ Ψ i ω (e k)) 2 P) :
    (∀ᵐ ω ∂P, IntegrableOn (fun s : ℝ ↦
      (Φ s.toNNReal ω - hsStepApprox e F τ Ψ n s ω).hilbertSchmidtNorm ^ 2) (Set.Icc 0 T)) ∧
      Integrable (fun ω ↦ ∫ s in Set.Icc (0 : ℝ) T,
        (Φ s.toNNReal ω - hsStepApprox e F τ Ψ n s ω).hilbertSchmidtNorm ^ 2) P := by
  have hS_int := integrable_hsStepApprox_norm_sq (ℱ := ℱ) (P := P) e (T := T) le_rfl hτ hΨm hΨ₂
  have hd := integrable_hs_diff_norm_sq e le_rfl hΦ_prog
    (hsStepApprox_isStronglyProgressiveOn e T hΨm) hΦ_hs
    (fun r _ ω ↦ isHilbertSchmidt_hsStepApprox e F τ Ψ n (r : ℝ) ω)
    hΦ_int_ae
    (Eventually.of_forall fun ω ↦ (hS_int.1 ω).congr_fun
      (fun s hs ↦ by simp only [Real.coe_toNNReal s hs.1]) measurableSet_Icc)
    hΦ_int
    (hS_int.2.congr (Eventually.of_forall fun ω ↦ setIntegral_congr_fun measurableSet_Icc
      fun s hs ↦ by simp only [Real.coe_toNNReal s hs.1]))
  exact ⟨hd.1.mono fun ω hω ↦ hω.congr_fun
      (fun s hs ↦ by simp only [Real.coe_toNNReal s hs.1]) measurableSet_Icc,
    hd.2.congr (Eventually.of_forall fun ω ↦ setIntegral_congr_fun measurableSet_Icc
      fun s hs ↦ by simp only [Real.coe_toNNReal s hs.1])⟩

/-- Monotonicity in the upper endpoint `t ≤ T` of the `L²`-HS approximation error. -/
theorem integral_hs_diff_Icc_le {Ω κ U H : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
    [TopologicalSpace.SeparableSpace U]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} (e : HilbertBasis κ ℝ U) (T : ℝ≥0)
    {Φ : ℝ≥0 → Ω → (U →L[ℝ] H)}
    (hΦ_prog : IsStronglyProgressiveOn ℱ T Φ)
    (hΦ_hs : ∀ s ≤ T, ∀ ω, (Φ s ω).IsHilbertSchmidt)
    (hΦ_int_ae : ∀ᵐ ω ∂P, IntegrableOn (fun s : ℝ ↦ (Φ s.toNNReal ω).hilbertSchmidtNorm ^ 2)
      (Set.Icc 0 T))
    (hΦ_int : Integrable (fun ω ↦ ∫ s in Set.Icc (0 : ℝ) T,
      (Φ s.toNNReal ω).hilbertSchmidtNorm ^ 2) P)
    {n : ℕ} {F : Finset κ} {τ : ℕ → ℝ≥0} {Ψ : ℕ → Ω → (U →L[ℝ] H)}
    (hτ : MonotoneOn τ (Set.Iic n))
    (hΨm : ∀ i < n, ∀ k ∈ F, StronglyMeasurable[ℱ (τ i)] (fun ω ↦ Ψ i ω (e k)))
    (hΨ₂ : ∀ i < n, ∀ k ∈ F, MemLp (fun ω ↦ Ψ i ω (e k)) 2 P)
    {t : ℝ≥0} (ht : t ≤ T) :
    ∫ ω, (∫ s in Set.Icc (0 : ℝ) t,
      (Φ s.toNNReal ω - hsStepApprox e F τ Ψ n s ω).hilbertSchmidtNorm ^ 2) ∂P ≤
      ∫ ω, (∫ s in Set.Icc (0 : ℝ) T,
        (Φ s.toNNReal ω - hsStepApprox e F τ Ψ n s ω).hilbertSchmidtNorm ^ 2) ∂P := by
  have hd := integrable_hs_sub_step_norm_sq e T hΦ_prog hΦ_hs hΦ_int_ae hΦ_int hτ hΨm hΨ₂
  have hsub : Set.Icc (0 : ℝ) t ⊆ Set.Icc (0 : ℝ) T :=
    Set.Icc_subset_Icc_right (NNReal.coe_le_coe.mpr ht)
  have hint_t : Integrable (fun ω ↦ ∫ s in Set.Icc (0 : ℝ) t,
      (Φ s.toNNReal ω - hsStepApprox e F τ Ψ n s ω).hilbertSchmidtNorm ^ 2) P := by
    have hprog := hs_norm_sq_isStronglyProgressiveOn e
      (hΦ_prog.sub (hsStepApprox_isStronglyProgressiveOn e T hΨm))
      (fun r hr ω ↦ (hΦ_hs r hr ω).sub (isHilbertSchmidt_hsStepApprox e F τ Ψ n (r : ℝ) ω))
    have hi := integrable_setIntegral_Icc_le ht hprog (fun _ _ _ ↦ sq_nonneg _)
      (hd.1.mono fun ω hω ↦ hω.congr_fun (fun s hs ↦ by
        simp only [Real.coe_toNNReal s hs.1]) measurableSet_Icc)
      (hd.2.congr (Eventually.of_forall fun ω ↦ setIntegral_congr_fun measurableSet_Icc
        fun s hs ↦ by simp only [Real.coe_toNNReal s hs.1]))
    exact hi.congr (Eventually.of_forall fun ω ↦ setIntegral_congr_fun measurableSet_Icc
      fun s hs ↦ by simp only [Real.coe_toNNReal s hs.1])
  refine integral_mono_ae hint_t hd.2 ?_
  filter_upwards [hd.1] with ω hω
  exact setIntegral_mono_set hω (Eventually.of_forall fun _ ↦ sq_nonneg _)
    (Eventually.of_forall hsub)

/-- Put two elementary cylindrical integrands onto a common monotone time grid and common finite
basis subset without altering `hsStepApprox` or `cylindricalElemIntegral`. -/
theorem exists_common_refined_cylindricalElem {Ω κ U H : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} (e : HilbertBasis κ ℝ U) (β : κ → ℝ≥0 → Ω → ℝ)
    {n₁ n₂ : ℕ} {F₁ F₂ : Finset κ} {τ₁ τ₂ : ℕ → ℝ≥0}
    {Ψ₁ Ψ₂ : ℕ → Ω → (U →L[ℝ] H)}
    (hτ₁ : MonotoneOn τ₁ (Set.Iic n₁)) (hτ₂ : MonotoneOn τ₂ (Set.Iic n₂))
    (hΨ₁m : ∀ i < n₁, ∀ k ∈ F₁, StronglyMeasurable[ℱ (τ₁ i)] (fun ω ↦ Ψ₁ i ω (e k)))
    (hΨ₁₂ : ∀ i < n₁, ∀ k ∈ F₁, MemLp (fun ω ↦ Ψ₁ i ω (e k)) 2 P)
    (hΨ₂m : ∀ i < n₂, ∀ k ∈ F₂, StronglyMeasurable[ℱ (τ₂ i)] (fun ω ↦ Ψ₂ i ω (e k)))
    (hΨ₂₂ : ∀ i < n₂, ∀ k ∈ F₂, MemLp (fun ω ↦ Ψ₂ i ω (e k)) 2 P) :
    ∃ (n : ℕ) (F : Finset κ) (τ : ℕ → ℝ≥0) (Ψ₁' Ψ₂' : ℕ → Ω → (U →L[ℝ] H)),
      MonotoneOn τ (Set.Iic n) ∧
      (∀ i < n, ∀ k ∈ F, StronglyMeasurable[ℱ (τ i)] (fun ω ↦ Ψ₁' i ω (e k))) ∧
      (∀ i < n, ∀ k ∈ F, MemLp (fun ω ↦ Ψ₁' i ω (e k)) 2 P) ∧
      (∀ i < n, ∀ k ∈ F, StronglyMeasurable[ℱ (τ i)] (fun ω ↦ Ψ₂' i ω (e k))) ∧
      (∀ i < n, ∀ k ∈ F, MemLp (fun ω ↦ Ψ₂' i ω (e k)) 2 P) ∧
      (∀ s ω, hsStepApprox e F τ Ψ₁' n s ω = hsStepApprox e F₁ τ₁ Ψ₁ n₁ s ω) ∧
      (∀ s ω, hsStepApprox e F τ Ψ₂' n s ω = hsStepApprox e F₂ τ₂ Ψ₂ n₂ s ω) ∧
      (∀ t ω, cylindricalElemIntegral e β (fun i ↦ min (τ i) t) Ψ₁' F n ω =
        cylindricalElemIntegral e β (fun i ↦ min (τ₁ i) t) Ψ₁ F₁ n₁ ω) ∧
      (∀ t ω, cylindricalElemIntegral e β (fun i ↦ min (τ i) t) Ψ₂' F n ω =
        cylindricalElemIntegral e β (fun i ↦ min (τ₂ i) t) Ψ₂ F₂ n₂ ω) := by
  classical
  let d : Finset ℝ≥0 :=
    insert 0 (((Finset.range (n₁ + 1)).image τ₁) ∪ ((Finset.range (n₂ + 1)).image τ₂))
  obtain ⟨τ, -, hτ, -, himg, -, -⟩ :=
    d.exists_strictMonoOn_Iic_surj ⟨0, Finset.mem_insert_self _ _⟩
  let n : ℕ := d.card - 1
  have hsub₁ (i : ℕ) (hi : i ≤ n₁) : ∃ j ≤ n, τ j = τ₁ i := by
    have hmem : τ₁ i ∈ τ '' Set.Iic n := by
      rw [himg]
      exact Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_union_left _
        (Finset.mem_image_of_mem τ₁ (Finset.mem_range.mpr (Nat.lt_succ_of_le hi)))))
    obtain ⟨j, hj, heq⟩ := hmem
    exact ⟨j, hj, heq⟩
  have hsub₂ (i : ℕ) (hi : i ≤ n₂) : ∃ j ≤ n, τ j = τ₂ i := by
    have hmem : τ₂ i ∈ τ '' Set.Iic n := by
      rw [himg]
      exact Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_union_right _
        (Finset.mem_image_of_mem τ₂ (Finset.mem_range.mpr (Nat.lt_succ_of_le hi)))))
    obtain ⟨j, hj, heq⟩ := hmem
    exact ⟨j, hj, heq⟩
  obtain ⟨Ψ₁', hΨ₁'m, hΨ₁'₂, hS₁, hE₁⟩ :=
    exists_refined_cylindricalElem (ℱ := ℱ) (P := P) (β := β) e Finset.subset_union_left
      hτ₁ hΨ₁m hΨ₁₂ hτ hsub₁
  obtain ⟨Ψ₂', hΨ₂'m, hΨ₂'₂, hS₂, hE₂⟩ :=
    exists_refined_cylindricalElem (ℱ := ℱ) (P := P) (β := β) e Finset.subset_union_right
      hτ₂ hΨ₂m hΨ₂₂ hτ hsub₂
  exact ⟨n, F₁ ∪ F₂, τ, Ψ₁', Ψ₂', hτ.monotoneOn, hΨ₁'m, hΨ₁'₂, hΨ₂'m, hΨ₂'₂, hS₁, hS₂, hE₁, hE₂⟩

end AlgebraHelpers

/-! ### Uniqueness, martingale property, increment isometry, and algebraic closure -/

section HSWienerAlgebra

variable {Ω κ U H H' : Type*} {mΩ : MeasurableSpace Ω}
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [TopologicalSpace.SeparableSpace U]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [TopologicalSpace.SeparableSpace H]
  [NormedAddCommGroup H'] [InnerProductSpace ℝ H'] [CompleteSpace H']
  [TopologicalSpace.SeparableSpace H']
  {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {β : κ → ℝ≥0 → Ω → ℝ}
  {e : HilbertBasis κ ℝ U} {T : ℝ≥0}

omit [TopologicalSpace.SeparableSpace U] [CompleteSpace H] [TopologicalSpace.SeparableSpace H] in
/-- Transfer `IsCylindricalHSWienerIntegral` to any continuous $L^2$ sup-moment process vanishing
at `0` that agrees `P`-a.e. at every time `t ≤ T`. -/
theorem IsCylindricalHSWienerIntegral.congr_process_ae
    {Φ : ℝ≥0 → Ω → (U →L[ℝ] H)} {I J : ℝ≥0 → Ω → H}
    (hJ : IsCylindricalHSWienerIntegral ℱ P β e T Φ J)
    (hI_sup : HasContinuousSupMoment ℱ P T 2 I)
    (hI_zero : ∀ ω, I 0 ω = 0)
    (hIJ : ∀ t ≤ T, I t =ᵐ[P] J t) :
    IsCylindricalHSWienerIntegral ℱ P β e T Φ I := by
  refine ⟨hJ.isStronglyProgressiveOn, fun t ht ω ↦ hJ.isHilbertSchmidt ht ω,
    hJ.ae_integrableOn_hilbertSchmidtNorm_sq, hJ.integrable_integral_hilbertSchmidtNorm_sq,
    hI_sup, hI_zero, fun t ht ↦ ?_, fun t ht ↦ ?_, fun t ht n F τ Ψ hτ hΨm hΨ₂ hlim ↦ ?_⟩
  · rw [integral_congr_ae (hIJ t ht)]; exact hJ.integral_eq_zero ht
  · rw [integral_congr_ae ((hIJ t ht).mono fun ω hω ↦ congrArg (‖·‖ ^ 2) hω)]
    exact hJ.integral_norm_sq_eq ht
  · refine (hJ.tendsto_elemIntegral ht hτ hΨm hΨ₂ hlim).congr fun m ↦ ?_
    exact integral_congr_ae ((hIJ t ht).mono fun ω hω ↦
      show ‖cylindricalElemIntegral e β (fun i ↦ min (τ m i) t) (Ψ m) (F m) (n m) ω - J t ω‖ ^ 2 =
        ‖cylindricalElemIntegral e β (fun i ↦ min (τ m i) t) (Ψ m) (F m) (n m) ω - I t ω‖ ^ 2 by
      rw [hω])

/-- Two cylindrical Hilbert–Schmidt Wiener integrals of the same integrand agree `P`-a.e. at every
time `t ≤ T`. -/
theorem IsCylindricalHSWienerIntegral.ae_eq_eval
    (hβ : IsNormalCylindricalBrownian ℱ β P)
    {Φ : ℝ≥0 → Ω → (U →L[ℝ] H)} {I₁ I₂ : ℝ≥0 → Ω → H}
    (hI₁ : IsCylindricalHSWienerIntegral ℱ P β e T Φ I₁)
    (hI₂ : IsCylindricalHSWienerIntegral ℱ P β e T Φ I₂)
    {t : ℝ≥0} (ht : t ≤ T) : I₁ t =ᵐ[P] I₂ t := by
  have : IsProbabilityMeasure P := hβ.isProbabilityMeasure
  obtain ⟨n, F, τ, Ψ, -, hτ, hΨm, -, hΨ₂, hlim⟩ := exists_hsStepApprox_tendsto e T
    hI₁.isStronglyProgressiveOn (fun s hs ω ↦ hI₁.isHilbertSchmidt hs ω)
    hI₁.ae_integrableOn_hilbertSchmidtNorm_sq hI₁.integrable_integral_hilbertSchmidtNorm_sq
  have hlim_t : Tendsto (fun m ↦ ∫ ω, (∫ s in Set.Icc (0 : ℝ) t,
      (Φ s.toNNReal ω - hsStepApprox e (F m) (τ m) (Ψ m) (n m) s ω).hilbertSchmidtNorm ^ 2) ∂P)
      atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ integral_nonneg fun _ ↦
        setIntegral_nonneg measurableSet_Icc fun _ _ ↦ sq_nonneg _)
      (fun m ↦ integral_hs_diff_Icc_le e T hI₁.isStronglyProgressiveOn
        (fun s hs ω ↦ hI₁.isHilbertSchmidt hs ω) hI₁.ae_integrableOn_hilbertSchmidtNorm_sq
        hI₁.integrable_integral_hilbertSchmidtNorm_sq (hτ m).monotoneOn (hΨm m) (hΨ₂ m) ht)
      hlim
  exact ae_eq_of_tendsto_integral_norm_sq_sub
    (fun m ↦ memLp_cylindricalElemIntegral_min hβ.isCylindricalPreBrownian e (hτ m).monotoneOn
      (hΨm m) (hΨ₂ m) t)
    (hI₁.hasContinuousSupMoment.memLp_eval ht) (hI₂.hasContinuousSupMoment.memLp_eval ht)
    (hI₁.tendsto_elemIntegral ht (fun m ↦ (hτ m).monotoneOn) hΨm hΨ₂ hlim_t)
    (hI₂.tendsto_elemIntegral ht (fun m ↦ (hτ m).monotoneOn) hΨm hΨ₂ hlim_t)

/-- Two cylindrical Hilbert–Schmidt Wiener integrals of the same integrand are indistinguishable
on `[0, T]`. -/
theorem IsCylindricalHSWienerIntegral.ae_forall_eq
    (hβ : IsNormalCylindricalBrownian ℱ β P)
    {Φ : ℝ≥0 → Ω → (U →L[ℝ] H)} {I₁ I₂ : ℝ≥0 → Ω → H}
    (hI₁ : IsCylindricalHSWienerIntegral ℱ P β e T Φ I₁)
    (hI₂ : IsCylindricalHSWienerIntegral ℱ P β e T Φ I₂) :
    ∀ᵐ ω ∂P, ∀ t ≤ T, I₁ t ω = I₂ t ω := by
  have : Nonempty (Set.Iic T) := ⟨⟨T, le_rfl⟩⟩
  obtain ⟨q, hq_dense⟩ := TopologicalSpace.exists_dense_seq (Set.Iic T)
  have hq_ae : ∀ᵐ ω ∂P, ∀ k : ℕ, I₁ (q k).val ω = I₂ (q k).val ω :=
    ae_all_iff.mpr fun k ↦ hI₁.ae_eq_eval hβ hI₂ (q k).property
  filter_upwards [hq_ae] with ω hω t ht
  have heq : (fun s : Set.Iic T ↦ I₁ s.val ω) = fun s : Set.Iic T ↦ I₂ s.val ω :=
    hq_dense.equalizer (hI₁.hasContinuousSupMoment.continuousOn_path ω).domRestrict
      (hI₂.hasContinuousSupMoment.continuousOn_path ω).domRestrict
      (funext fun k ↦ hω k)
  exact congrFun heq ⟨t, ht⟩

/-- Stopping a cylindrical Hilbert–Schmidt Wiener integral at `T` yields an `ℱ`-martingale. -/
theorem IsCylindricalHSWienerIntegral.martingale_min
    (hβ : IsNormalCylindricalBrownian ℱ β P)
    {Φ : ℝ≥0 → Ω → (U →L[ℝ] H)} {I : ℝ≥0 → Ω → H}
    (hI : IsCylindricalHSWienerIntegral ℱ P β e T Φ I) :
    Martingale (fun t ω ↦ I (min t T) ω) ℱ P := by
  obtain ⟨J, hJ, hJ_mart⟩ := exists_isCylindricalHSWienerIntegral_martingale hβ e T
    hI.isStronglyProgressiveOn (fun t ht ω ↦ hI.isHilbertSchmidt ht ω)
    hI.ae_integrableOn_hilbertSchmidtNorm_sq hI.integrable_integral_hilbertSchmidtNorm_sq
  refine hJ_mart.congr (fun t ↦
    (hI.hasContinuousSupMoment.stronglyAdapted (min_le_right t T)).mono (ℱ.mono (min_le_left t T)))
    (fun t ↦ hJ.ae_eq_eval hβ hI (min_le_right t T))

/-- Increment Itô isometry for a cylindrical Hilbert–Schmidt Wiener integral on
`[s, t] ⊆ [0, T]`. -/
theorem IsCylindricalHSWienerIntegral.integral_norm_sub_sq_eq
    (hβ : IsNormalCylindricalBrownian ℱ β P)
    {Φ : ℝ≥0 → Ω → (U →L[ℝ] H)} {I : ℝ≥0 → Ω → H}
    (hI : IsCylindricalHSWienerIntegral ℱ P β e T Φ I)
    {s t : ℝ≥0} (hst : s ≤ t) (ht : t ≤ T) :
    ∫ ω, ‖I t ω - I s ω‖ ^ 2 ∂P =
      ∫ ω, (∫ r in Set.Icc (s : ℝ) t, (Φ r.toNNReal ω).hilbertSchmidtNorm ^ 2) ∂P := by
  have : IsProbabilityMeasure P := hβ.isProbabilityMeasure
  have hs : s ≤ T := hst.trans ht
  obtain ⟨n, F, τ, Ψ, -, hτ, hΨm, -, hΨ₂, hlim⟩ := exists_hsStepApprox_tendsto e T
    hI.isStronglyProgressiveOn (fun r hr ω ↦ hI.isHilbertSchmidt hr ω)
    hI.ae_integrableOn_hilbertSchmidtNorm_sq hI.integrable_integral_hilbertSchmidtNorm_sq
  let E (m : ℕ) (u : ℝ≥0) (ω : Ω) : H :=
    cylindricalElemIntegral e β (fun i ↦ min (τ m i) u) (Ψ m) (F m) (n m) ω
  have hE_mem (m : ℕ) (u : ℝ≥0) : MemLp (E m u) 2 P :=
    memLp_cylindricalElemIntegral_min hβ.isCylindricalPreBrownian e (hτ m).monotoneOn
      (hΨm m) (hΨ₂ m) u
  have hE_tendsto (u : ℝ≥0) (hu : u ≤ T) :
      Tendsto (fun m ↦ ∫ ω, ‖E m u ω - I u ω‖ ^ 2 ∂P) atTop (𝓝 0) :=
    hI.tendsto_elemIntegral hu (fun m ↦ (hτ m).monotoneOn) hΨm hΨ₂
      (squeeze_zero (fun _ ↦ integral_nonneg fun _ ↦
          setIntegral_nonneg measurableSet_Icc fun _ _ ↦ sq_nonneg _)
        (fun m ↦ integral_hs_diff_Icc_le e T hI.isStronglyProgressiveOn
          (fun r hr ω ↦ hI.isHilbertSchmidt hr ω) hI.ae_integrableOn_hilbertSchmidtNorm_sq
          hI.integrable_integral_hilbertSchmidtNorm_sq (hτ m).monotoneOn (hΨm m) (hΨ₂ m) hu)
        hlim)
  have hE_sub_tendsto :
      Tendsto (fun m ↦ ∫ ω, ‖(E m t ω - E m s ω) - (I t ω - I s ω)‖ ^ 2 ∂P) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) (fun m ↦ ?_)
      (by simpa only [mul_zero, add_zero] using
        ((hE_tendsto t ht).const_mul 2).add ((hE_tendsto s hs).const_mul 2))
    have hi1 : Integrable (fun ω ↦ ‖E m t ω - I t ω‖ ^ 2) P :=
      ((hE_mem m t).sub (hI.hasContinuousSupMoment.memLp_eval ht)).norm.integrable_sq
    have hi2 : Integrable (fun ω ↦ ‖E m s ω - I s ω‖ ^ 2) P :=
      ((hE_mem m s).sub (hI.hasContinuousSupMoment.memLp_eval hs)).norm.integrable_sq
    have hi0 : Integrable (fun ω ↦ ‖(E m t ω - E m s ω) - (I t ω - I s ω)‖ ^ 2) P :=
      (((hE_mem m t).sub (hE_mem m s)).sub ((hI.hasContinuousSupMoment.memLp_eval ht).sub
        (hI.hasContinuousSupMoment.memLp_eval hs))).norm.integrable_sq
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add (hi1.const_mul 2) (hi2.const_mul 2)]
    refine integral_mono hi0 ((hi1.const_mul 2).add (hi2.const_mul 2)) fun ω ↦ ?_
    have htri : ‖(E m t ω - E m s ω) - (I t ω - I s ω)‖ ≤
        ‖E m t ω - I t ω‖ + ‖E m s ω - I s ω‖ := by
      have hrew : (E m t ω - E m s ω) - (I t ω - I s ω) =
          (E m t ω - I t ω) - (E m s ω - I s ω) := by abel
      rw [hrew]; exact norm_sub_le _ _
    have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
    dsimp only [Pi.add_apply]
    nlinarith [sq_nonneg (‖E m t ω - I t ω‖ - ‖E m s ω - I s ω‖)]
  have hE_iso (m : ℕ) :
      ∫ ω, ‖E m t ω - E m s ω‖ ^ 2 ∂P =
        ∫ ω, ‖E m t ω‖ ^ 2 ∂P - ∫ ω, ‖E m s ω‖ ^ 2 ∂P := by
    let τ' : ℕ → ℝ≥0 := fun i ↦ max s (min (τ m i) t)
    let Ψ' : ℕ → Ω → (U →L[ℝ] H) := fun i ω ↦ if τ m i ≤ t then Ψ m i ω else 0
    have hτ' : MonotoneOn τ' (Set.Iic (n m)) := fun i hi j hj hij ↦
      max_le_max_left s (min_le_min_right t ((hτ m).monotoneOn hi hj hij))
    have hΨ'm (i : ℕ) (hi : i < n m) (k : κ) (hk : k ∈ F m) :
        StronglyMeasurable[ℱ (τ' i)] (fun ω ↦ Ψ' i ω (e k)) := by
      by_cases hle : τ m i ≤ t
      · simp only [Ψ', hle, ↓reduceIte]
        exact (hΨm m i hi k hk).mono (ℱ.mono ((le_min le_rfl hle).trans (le_max_right _ _)))
      · simp only [Ψ', hle, ↓reduceIte, zero_apply]
        exact stronglyMeasurable_zero
    have hΨ'₂ (i : ℕ) (hi : i < n m) (k : κ) (hk : k ∈ F m) :
        MemLp (fun ω ↦ Ψ' i ω (e k)) 2 P := by
      by_cases hle : τ m i ≤ t
      · simpa only [Ψ', hle, ↓reduceIte] using hΨ₂ m i hi k hk
      · simp only [Ψ', hle, ↓reduceIte, zero_apply]; exact MemLp.zero
    have hstep (i : ℕ) (hi : i < n m) : τ m i ≤ τ m (i + 1) :=
      (hτ m).monotoneOn (Set.mem_Iic.mpr hi.le) (Set.mem_Iic.mpr (Nat.succ_le_of_lt hi))
        (Nat.le_succ i)
    have hE_eq (ω : Ω) : E m t ω - E m s ω = cylindricalElemIntegral e β τ' Ψ' (F m) (n m) ω := by
      simp only [E, cylindricalElemIntegral_apply, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i hi ↦ Finset.sum_congr rfl fun k _ ↦ ?_
      have hi' := Finset.mem_range.mp hi
      rw [← sub_smul, sub_min_eq_sub_max_min (f := fun r ↦ β k r ω) (hstep i hi') hst]
      by_cases hle : τ m i ≤ t
      · simp only [τ', Ψ', hle, ↓reduceIte]
      · have hgt : t ≤ τ m i := le_of_not_ge hle
        have h1 : τ' i = t := by dsimp only [τ']; rw [min_eq_right hgt, max_eq_right hst]
        have h2 : τ' (i + 1) = t := by
          dsimp only [τ']; rw [min_eq_right (hgt.trans (hstep i hi')), max_eq_right hst]
        simp only [τ', h1, h2, sub_self, zero_smul]
    have hiso_sub := hβ.isCylindricalPreBrownian.integral_norm_sq_cylindricalElemIntegral
      e hτ' hΨ'm hΨ'₂
    have hiso_u (u : ℝ≥0) : ∫ ω, ‖E m u ω‖ ^ 2 ∂P =
        ∑ i ∈ Finset.range (n m),
          (((min (τ m (i + 1)) u : ℝ≥0) : ℝ) - ((min (τ m i) u : ℝ≥0) : ℝ)) *
            ∫ ω, (∑ k ∈ F m, ‖Ψ m i ω (e k)‖ ^ 2) ∂P := by
      let τu : ℕ → ℝ≥0 := fun i ↦ min (τ m i) u
      let Ψu : ℕ → Ω → (U →L[ℝ] H) := fun i ω ↦ if τ m i ≤ u then Ψ m i ω else 0
      have hτu : MonotoneOn τu (Set.Iic (n m)) := fun i hi j hj hij ↦
        min_le_min_right u ((hτ m).monotoneOn hi hj hij)
      have hΨum (i : ℕ) (hi : i < n m) (k : κ) (hk : k ∈ F m) :
          StronglyMeasurable[ℱ (τu i)] (fun ω ↦ Ψu i ω (e k)) := by
        by_cases hle : τ m i ≤ u
        · have hτu_eq : τu i = τ m i := min_eq_left hle
          rw [hτu_eq]
          simpa only [Ψu, hle, ↓reduceIte] using hΨm m i hi k hk
        · simp only [Ψu, hle, ↓reduceIte, zero_apply]
          exact stronglyMeasurable_zero
      have hΨu₂ (i : ℕ) (hi : i < n m) (k : κ) (hk : k ∈ F m) :
          MemLp (fun ω ↦ Ψu i ω (e k)) 2 P := by
        by_cases hle : τ m i ≤ u
        · simpa only [Ψu, hle, ↓reduceIte] using hΨ₂ m i hi k hk
        · simp only [Ψu, hle, ↓reduceIte, zero_apply]; exact MemLp.zero
      have hEu (ω : Ω) : E m u ω = cylindricalElemIntegral e β τu Ψu (F m) (n m) ω := by
        simp only [E, cylindricalElemIntegral_apply]
        refine Finset.sum_congr rfl fun i hi ↦ Finset.sum_congr rfl fun k _ ↦ ?_
        have hi' := Finset.mem_range.mp hi
        by_cases hle : τ m i ≤ u
        · simp only [τu, Ψu, hle, ↓reduceIte]
        · have hgt : u ≤ τ m i := le_of_not_ge hle
          simp only [τu, min_eq_right hgt, min_eq_right (hgt.trans (hstep i hi')), sub_self,
            zero_smul]
      have hEu_int : ∫ ω, ‖E m u ω‖ ^ 2 ∂P =
          ∫ ω, ‖cylindricalElemIntegral e β τu Ψu (F m) (n m) ω‖ ^ 2 ∂P :=
        integral_congr_ae (Eventually.of_forall fun ω ↦ congrArg (‖·‖ ^ 2) (hEu ω))
      rw [hEu_int,
        hβ.isCylindricalPreBrownian.integral_norm_sq_cylindricalElemIntegral e hτu hΨum hΨu₂]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi' := Finset.mem_range.mp hi
      by_cases hle : τ m i ≤ u
      · simp only [τu, Ψu, hle, ↓reduceIte]
      · have hgt : u ≤ τ m i := le_of_not_ge hle
        simp only [τu, min_eq_right hgt, min_eq_right (hgt.trans (hstep i hi')), sub_self, zero_mul]
    have hE_sub_int : ∫ ω, ‖E m t ω - E m s ω‖ ^ 2 ∂P =
        ∫ ω, ‖cylindricalElemIntegral e β τ' Ψ' (F m) (n m) ω‖ ^ 2 ∂P :=
      integral_congr_ae (Eventually.of_forall fun ω ↦ congrArg (‖·‖ ^ 2) (hE_eq ω))
    rw [hE_sub_int, hiso_sub, hiso_u t, hiso_u s, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi' := Finset.mem_range.mp hi
    rw [← sub_mul, sub_min_eq_sub_max_min (f := NNReal.toReal) (hstep i hi') hst]
    by_cases hle : τ m i ≤ t
    · simp only [τ', Ψ', hle, ↓reduceIte]
    · have hgt : t ≤ τ m i := le_of_not_ge hle
      have h1 : τ' i = t := by dsimp only [τ']; rw [min_eq_right hgt, max_eq_right hst]
      have h2 : τ' (i + 1) = t := by
        dsimp only [τ']; rw [min_eq_right (hgt.trans (hstep i hi')), max_eq_right hst]
      simp only [τ', h1, h2, sub_self, zero_mul]
  have hlim_lhs : Tendsto (fun m ↦ ∫ ω, ‖E m t ω - E m s ω‖ ^ 2 ∂P) atTop
      (𝓝 (∫ ω, ‖I t ω - I s ω‖ ^ 2 ∂P)) := by
    simpa only [Measure.restrict_univ, Pi.sub_apply] using tendsto_setIntegral_norm_sq_of_tendsto_L2
      (fun m ↦ (hE_mem m t).sub (hE_mem m s))
      ((hI.hasContinuousSupMoment.memLp_eval ht).sub (hI.hasContinuousSupMoment.memLp_eval hs))
      hE_sub_tendsto (A := Set.univ)
  have hlim_rhs : Tendsto (fun m ↦ ∫ ω, ‖E m t ω‖ ^ 2 ∂P - ∫ ω, ‖E m s ω‖ ^ 2 ∂P) atTop
      (𝓝 (∫ ω, ‖I t ω‖ ^ 2 ∂P - ∫ ω, ‖I s ω‖ ^ 2 ∂P)) := by
    have h1 := tendsto_setIntegral_norm_sq_of_tendsto_L2 (fun m ↦ hE_mem m t)
      (hI.hasContinuousSupMoment.memLp_eval ht) (hE_tendsto t ht) (A := Set.univ)
    have h2 := tendsto_setIntegral_norm_sq_of_tendsto_L2 (fun m ↦ hE_mem m s)
      (hI.hasContinuousSupMoment.memLp_eval hs) (hE_tendsto s hs) (A := Set.univ)
    simp only [Measure.restrict_univ] at h1 h2
    exact h1.sub h2
  have hdiff_eq : ∫ ω, ‖I t ω - I s ω‖ ^ 2 ∂P =
      ∫ ω, ‖I t ω‖ ^ 2 ∂P - ∫ ω, ‖I s ω‖ ^ 2 ∂P :=
    tendsto_nhds_unique hlim_lhs (hlim_rhs.congr fun m ↦ (hE_iso m).symm)
  rw [hdiff_eq, hI.integral_norm_sq_eq ht, hI.integral_norm_sq_eq hs]
  have hint_u (u : ℝ≥0) (hu : u ≤ T) : Integrable (fun ω ↦ ∫ r in Set.Icc (0 : ℝ) u,
      (Φ r.toNNReal ω).hilbertSchmidtNorm ^ 2) P :=
    integrable_setIntegral_Icc_le hu
      (hs_norm_sq_isStronglyProgressiveOn e hI.isStronglyProgressiveOn
        (fun r hr ω ↦ hI.isHilbertSchmidt hr ω))
      (fun _ _ _ ↦ sq_nonneg _) hI.ae_integrableOn_hilbertSchmidtNorm_sq
      hI.integrable_integral_hilbertSchmidtNorm_sq
  rw [← integral_sub (hint_u t ht) (hint_u s hs)]
  refine integral_congr_ae ?_
  filter_upwards [hI.ae_integrableOn_hilbertSchmidtNorm_sq] with ω hω
  have hsub_t : Set.Icc (0 : ℝ) t ⊆ Set.Icc (0 : ℝ) T :=
    Set.Icc_subset_Icc_right (NNReal.coe_le_coe.mpr ht)
  have hωt := hω.mono_set hsub_t
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc, MeasureTheory.integral_Icc_eq_integral_Ioc,
    MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← Set.Ioc_union_Ioc_eq_Ioc (NNReal.coe_nonneg s) (NNReal.coe_le_coe.mpr hst),
    setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
      (hωt.mono_set (Set.Ioc_subset_Icc_self.trans
        (Set.Icc_subset_Icc_right (NNReal.coe_le_coe.mpr hst))))
      (hωt.mono_set (Set.Ioc_subset_Icc_self.trans
        (Set.Icc_subset_Icc_left (NNReal.coe_nonneg s)))),
    add_sub_cancel_left]

/-- Pointwise addition of cylindrical Hilbert–Schmidt Wiener integrals. -/
theorem IsCylindricalHSWienerIntegral.add
    (hβ : IsNormalCylindricalBrownian ℱ β P)
    {Φ₁ Φ₂ : ℝ≥0 → Ω → (U →L[ℝ] H)} {I₁ I₂ : ℝ≥0 → Ω → H}
    (hI₁ : IsCylindricalHSWienerIntegral ℱ P β e T Φ₁ I₁)
    (hI₂ : IsCylindricalHSWienerIntegral ℱ P β e T Φ₂ I₂) :
    IsCylindricalHSWienerIntegral ℱ P β e T (fun t ω ↦ Φ₁ t ω + Φ₂ t ω)
      (fun t ω ↦ I₁ t ω + I₂ t ω) := by
  have : IsProbabilityMeasure P := hβ.isProbabilityMeasure
  have hprog : IsStronglyProgressiveOn ℱ T (fun t ω ↦ Φ₁ t ω + Φ₂ t ω) :=
    hI₁.isStronglyProgressiveOn.add hI₂.isStronglyProgressiveOn
  have hhs (t : ℝ≥0) (ht : t ≤ T) (ω : Ω) : (Φ₁ t ω + Φ₂ t ω).IsHilbertSchmidt :=
    (hI₁.isHilbertSchmidt ht ω).add (hI₂.isHilbertSchmidt ht ω)
  have hpt_le (t : ℝ≥0) (ht : t ≤ T) (ω : Ω) :
      (Φ₁ t ω + Φ₂ t ω).hilbertSchmidtNorm ^ 2 ≤
        2 * (Φ₁ t ω).hilbertSchmidtNorm ^ 2 + 2 * (Φ₂ t ω).hilbertSchmidtNorm ^ 2 := by
    have h := hilbertSchmidtNorm_sq_sub_le_two_mul (hI₁.isHilbertSchmidt ht ω)
      (hI₂.isHilbertSchmidt ht ω).neg
    have hneg : (-Φ₂ t ω).hilbertSchmidtNorm = (Φ₂ t ω).hilbertSchmidtNorm := by
      rw [← neg_one_smul ℝ, ContinuousLinearMap.hilbertSchmidtNorm_smul]; simp
    simpa only [sub_neg_eq_add, hneg] using h
  have hsum_int := integrable_setIntegral_Icc_of_isStronglyProgressiveOn (P := P) (T := T) le_rfl
    (hs_norm_sq_isStronglyProgressiveOn e hprog hhs) (fun _ _ _ ↦ sq_nonneg _)
    (g := fun s ω ↦ 2 * (Φ₁ s.toNNReal ω).hilbertSchmidtNorm ^ 2 +
      2 * (Φ₂ s.toNNReal ω).hilbertSchmidtNorm ^ 2)
    (by filter_upwards [hI₁.ae_integrableOn_hilbertSchmidtNorm_sq,
          hI₂.ae_integrableOn_hilbertSchmidtNorm_sq] with ω hω1 hω2
        exact (hω1.const_mul 2).add (hω2.const_mul 2))
    (by
      refine ((hI₁.integrable_integral_hilbertSchmidtNorm_sq.const_mul 2).add
        (hI₂.integrable_integral_hilbertSchmidtNorm_sq.const_mul 2)).congr ?_
      filter_upwards [hI₁.ae_integrableOn_hilbertSchmidtNorm_sq,
        hI₂.ae_integrableOn_hilbertSchmidtNorm_sq] with ω hω1 hω2
      dsimp only [Pi.add_apply]
      rw [← integral_const_mul, ← integral_const_mul,
        ← integral_add (hω1.const_mul 2) (hω2.const_mul 2)])
    (Eventually.of_forall fun ω s hs ↦ hpt_le s.toNNReal (Real.toNNReal_le_iff_le_coe.mpr hs.2) ω)
  obtain ⟨J, hJ⟩ := exists_isCylindricalHSWienerIntegral hβ e T hprog hhs hsum_int.1 hsum_int.2
  refine hJ.congr_process_ae (hI₁.hasContinuousSupMoment.add hI₂.hasContinuousSupMoment)
    (fun ω ↦ by simp [hI₁.eval_zero ω, hI₂.eval_zero ω]) fun t ht ↦ ?_
  obtain ⟨n₁, F₁, τ₁, Ψ₁, -, hτ₁, hΨ₁m, -, hΨ₁₂, hlim₁⟩ := exists_hsStepApprox_tendsto e T
    hI₁.isStronglyProgressiveOn (fun s hs ω ↦ hI₁.isHilbertSchmidt hs ω)
    hI₁.ae_integrableOn_hilbertSchmidtNorm_sq hI₁.integrable_integral_hilbertSchmidtNorm_sq
  obtain ⟨n₂, F₂, τ₂, Ψ₂, -, hτ₂, hΨ₂m, -, hΨ₂₂, hlim₂⟩ := exists_hsStepApprox_tendsto e T
    hI₂.isStronglyProgressiveOn (fun s hs ω ↦ hI₂.isHilbertSchmidt hs ω)
    hI₂.ae_integrableOn_hilbertSchmidtNorm_sq hI₂.integrable_integral_hilbertSchmidtNorm_sq
  have href (m : ℕ) := exists_common_refined_cylindricalElem (P := P) e β
    (hτ₁ m).monotoneOn (hτ₂ m).monotoneOn (hΨ₁m m) (hΨ₁₂ m) (hΨ₂m m) (hΨ₂₂ m)
  choose N F τ Ψ₁' Ψ₂' hτ hΨ₁'m hΨ₁'₂ hΨ₂'m hΨ₂'₂ hS₁ hS₂ hE₁ hE₂ using href
  let Ψsum (m : ℕ) (i : ℕ) (ω : Ω) : U →L[ℝ] H := Ψ₁' m i ω + Ψ₂' m i ω
  have hΨsum_m (m : ℕ) (i : ℕ) (hi : i < N m) (k : κ) (hk : k ∈ F m) :
      StronglyMeasurable[ℱ (τ m i)] (fun ω ↦ Ψsum m i ω (e k)) :=
    (hΨ₁'m m i hi k hk).add (hΨ₂'m m i hi k hk)
  have hΨsum_2 (m : ℕ) (i : ℕ) (hi : i < N m) (k : κ) (hk : k ∈ F m) :
      MemLp (fun ω ↦ Ψsum m i ω (e k)) 2 P :=
    (hΨ₁'₂ m i hi k hk).add (hΨ₂'₂ m i hi k hk)
  have hS_sum (m : ℕ) (s : ℝ) (ω : Ω) :
      hsStepApprox e (F m) (τ m) (Ψsum m) (N m) s ω =
        hsStepApprox e (F₁ m) (τ₁ m) (Ψ₁ m) (n₁ m) s ω +
          hsStepApprox e (F₂ m) (τ₂ m) (Ψ₂ m) (n₂ m) s ω := by
    rw [← hS₁ m s ω, ← hS₂ m s ω]
    simp only [hsStepApprox_def, Ψsum, add_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hs : s ∈ Set.Ioc (τ m i : ℝ) (τ m (i + 1) : ℝ)
    · simp only [Set.indicator_of_mem hs, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      ext u; simp [ContinuousLinearMap.smulRight_apply, smul_add]
    · simp [Set.indicator_of_notMem hs]
  have hE_sum (m : ℕ) (ω : Ω) :
      cylindricalElemIntegral e β (fun i ↦ min (τ m i) t) (Ψsum m) (F m) (N m) ω =
        cylindricalElemIntegral e β (fun i ↦ min (τ₁ m i) t) (Ψ₁ m) (F₁ m) (n₁ m) ω +
          cylindricalElemIntegral e β (fun i ↦ min (τ₂ m i) t) (Ψ₂ m) (F₂ m) (n₂ m) ω := by
    rw [← hE₁ m t ω, ← hE₂ m t ω]
    simp only [cylindricalElemIntegral_apply, Ψsum, add_apply, smul_add,
      Finset.sum_add_distrib]
  have hlim_sum : Tendsto (fun m ↦ ∫ ω, (∫ s in Set.Icc (0 : ℝ) t,
      ((Φ₁ s.toNNReal ω + Φ₂ s.toNNReal ω) -
        hsStepApprox e (F m) (τ m) (Ψsum m) (N m) s ω).hilbertSchmidtNorm ^ 2) ∂P) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ ↦ integral_nonneg fun _ ↦
        setIntegral_nonneg measurableSet_Icc fun _ _ ↦ sq_nonneg _) (fun m ↦ ?_)
      (by simpa only [mul_zero, add_zero] using (hlim₁.const_mul 2).add (hlim₂.const_mul 2))
    have hd1 := integrable_hs_sub_step_norm_sq e T hI₁.isStronglyProgressiveOn
      (fun s hs ω ↦ hI₁.isHilbertSchmidt hs ω) hI₁.ae_integrableOn_hilbertSchmidtNorm_sq
      hI₁.integrable_integral_hilbertSchmidtNorm_sq (hτ₁ m).monotoneOn (hΨ₁m m) (hΨ₁₂ m)
    have hd2 := integrable_hs_sub_step_norm_sq e T hI₂.isStronglyProgressiveOn
      (fun s hs ω ↦ hI₂.isHilbertSchmidt hs ω) hI₂.ae_integrableOn_hilbertSchmidtNorm_sq
      hI₂.integrable_integral_hilbertSchmidtNorm_sq (hτ₂ m).monotoneOn (hΨ₂m m) (hΨ₂₂ m)
    have hdS := integrable_hs_sub_step_norm_sq e T hprog hhs hsum_int.1 hsum_int.2
      (hτ m) (hΨsum_m m) (hΨsum_2 m)
    refine (integral_hs_diff_Icc_le e T hprog hhs hsum_int.1 hsum_int.2
      (hτ m) (hΨsum_m m) (hΨsum_2 m) ht).trans ?_
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add (hd1.2.const_mul 2) (hd2.2.const_mul 2)]
    refine integral_mono_ae hdS.2 ((hd1.2.const_mul 2).add (hd2.2.const_mul 2)) ?_
    filter_upwards [hdS.1, hd1.1, hd2.1] with ω hωS hω1 hω2
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add (hω1.const_mul 2) (hω2.const_mul 2)]
    refine setIntegral_mono_on hωS ((hω1.const_mul 2).add (hω2.const_mul 2))
      measurableSet_Icc fun s hs ↦ ?_
    rw [hS_sum m s ω]
    have hrew : (Φ₁ s.toNNReal ω + Φ₂ s.toNNReal ω) -
        (hsStepApprox e (F₁ m) (τ₁ m) (Ψ₁ m) (n₁ m) s ω +
          hsStepApprox e (F₂ m) (τ₂ m) (Ψ₂ m) (n₂ m) s ω) =
        (Φ₁ s.toNNReal ω - hsStepApprox e (F₁ m) (τ₁ m) (Ψ₁ m) (n₁ m) s ω) -
          (-(Φ₂ s.toNNReal ω - hsStepApprox e (F₂ m) (τ₂ m) (Ψ₂ m) (n₂ m) s ω)) := by abel
    rw [hrew]
    have hhs1 := (hI₁.isHilbertSchmidt (Real.toNNReal_le_iff_le_coe.mpr hs.2) ω).sub
      (isHilbertSchmidt_hsStepApprox e (F₁ m) (τ₁ m) (Ψ₁ m) (n₁ m) s ω)
    have hhs2 := (hI₂.isHilbertSchmidt (Real.toNNReal_le_iff_le_coe.mpr hs.2) ω).sub
      (isHilbertSchmidt_hsStepApprox e (F₂ m) (τ₂ m) (Ψ₂ m) (n₂ m) s ω)
    have hneg : (-(Φ₂ s.toNNReal ω -
        hsStepApprox e (F₂ m) (τ₂ m) (Ψ₂ m) (n₂ m) s ω)).hilbertSchmidtNorm =
        (Φ₂ s.toNNReal ω - hsStepApprox e (F₂ m) (τ₂ m) (Ψ₂ m) (n₂ m) s ω).hilbertSchmidtNorm := by
      rw [← neg_one_smul ℝ, ContinuousLinearMap.hilbertSchmidtNorm_smul]; simp
    simpa only [hneg] using hilbertSchmidtNorm_sq_sub_le_two_mul hhs1 hhs2.neg
  have hJ_lim := hJ.tendsto_elemIntegral ht hτ hΨsum_m hΨsum_2 hlim_sum
  have h1_lim := hI₁.tendsto_elemIntegral ht (fun m ↦ (hτ₁ m).monotoneOn) hΨ₁m hΨ₁₂
    (squeeze_zero (fun _ ↦ integral_nonneg fun _ ↦
        setIntegral_nonneg measurableSet_Icc fun _ _ ↦ sq_nonneg _)
      (fun m ↦ integral_hs_diff_Icc_le e T hI₁.isStronglyProgressiveOn
        (fun s hs ω ↦ hI₁.isHilbertSchmidt hs ω) hI₁.ae_integrableOn_hilbertSchmidtNorm_sq
        hI₁.integrable_integral_hilbertSchmidtNorm_sq (hτ₁ m).monotoneOn (hΨ₁m m) (hΨ₁₂ m) ht)
      hlim₁)
  have h2_lim := hI₂.tendsto_elemIntegral ht (fun m ↦ (hτ₂ m).monotoneOn) hΨ₂m hΨ₂₂
    (squeeze_zero (fun _ ↦ integral_nonneg fun _ ↦
        setIntegral_nonneg measurableSet_Icc fun _ _ ↦ sq_nonneg _)
      (fun m ↦ integral_hs_diff_Icc_le e T hI₂.isStronglyProgressiveOn
        (fun s hs ω ↦ hI₂.isHilbertSchmidt hs ω) hI₂.ae_integrableOn_hilbertSchmidtNorm_sq
        hI₂.integrable_integral_hilbertSchmidtNorm_sq (hτ₂ m).monotoneOn (hΨ₂m m) (hΨ₂₂ m) ht)
      hlim₂)
  have hI_lim : Tendsto (fun m ↦ ∫ ω,
      ‖cylindricalElemIntegral e β (fun i ↦ min (τ m i) t) (Ψsum m) (F m) (N m) ω -
        (I₁ t ω + I₂ t ω)‖ ^ 2 ∂P) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) (fun m ↦ ?_)
      (by simpa only [mul_zero, add_zero] using (h1_lim.const_mul 2).add (h2_lim.const_mul 2))
    let E1 (ω : Ω) : H :=
      cylindricalElemIntegral e β (fun i ↦ min (τ₁ m i) t) (Ψ₁ m) (F₁ m) (n₁ m) ω
    let E2 (ω : Ω) : H :=
      cylindricalElemIntegral e β (fun i ↦ min (τ₂ m i) t) (Ψ₂ m) (F₂ m) (n₂ m) ω
    let ES (ω : Ω) : H :=
      cylindricalElemIntegral e β (fun i ↦ min (τ m i) t) (Ψsum m) (F m) (N m) ω
    have hm1 : Integrable (fun ω ↦ ‖E1 ω - I₁ t ω‖ ^ 2) P :=
      ((memLp_cylindricalElemIntegral_min hβ.isCylindricalPreBrownian e (hτ₁ m).monotoneOn
        (hΨ₁m m) (hΨ₁₂ m) t).sub (hI₁.hasContinuousSupMoment.memLp_eval ht)).norm.integrable_sq
    have hm2 : Integrable (fun ω ↦ ‖E2 ω - I₂ t ω‖ ^ 2) P :=
      ((memLp_cylindricalElemIntegral_min hβ.isCylindricalPreBrownian e (hτ₂ m).monotoneOn
        (hΨ₂m m) (hΨ₂₂ m) t).sub (hI₂.hasContinuousSupMoment.memLp_eval ht)).norm.integrable_sq
    have hmS : Integrable (fun ω ↦ ‖ES ω - (I₁ t ω + I₂ t ω)‖ ^ 2) P :=
      ((memLp_cylindricalElemIntegral_min hβ.isCylindricalPreBrownian e (hτ m) (hΨsum_m m)
        (hΨsum_2 m) t).sub ((hI₁.hasContinuousSupMoment.memLp_eval ht).add
          (hI₂.hasContinuousSupMoment.memLp_eval ht))).norm.integrable_sq
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add (hm1.const_mul 2) (hm2.const_mul 2)]
    refine integral_mono hmS ((hm1.const_mul 2).add (hm2.const_mul 2)) fun ω ↦ ?_
    rw [show cylindricalElemIntegral e β (fun i ↦ min (τ m i) t) (Ψsum m) (F m) (N m) ω =
      E1 ω + E2 ω from hE_sum m ω]
    have htri : ‖(E1 ω + E2 ω) - (I₁ t ω + I₂ t ω)‖ ≤ ‖E1 ω - I₁ t ω‖ + ‖E2 ω - I₂ t ω‖ := by
      have hrew : (E1 ω + E2 ω) - (I₁ t ω + I₂ t ω) = (E1 ω - I₁ t ω) + (E2 ω - I₂ t ω) := by abel
      rw [hrew]; exact norm_add_le _ _
    have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
    dsimp only [Pi.add_apply]
    nlinarith [sq_nonneg (‖E1 ω - I₁ t ω‖ - ‖E2 ω - I₂ t ω‖)]
  exact ae_eq_of_tendsto_integral_norm_sq_sub
    (fun m ↦ memLp_cylindricalElemIntegral_min hβ.isCylindricalPreBrownian e (hτ m)
      (hΨsum_m m) (hΨsum_2 m) t)
    ((hI₁.hasContinuousSupMoment.memLp_eval ht).add (hI₂.hasContinuousSupMoment.memLp_eval ht))
    (hJ.hasContinuousSupMoment.memLp_eval ht) hI_lim hJ_lim

/-- Left composition of a cylindrical Hilbert–Schmidt Wiener integral with a bounded linear map
`L : H →L[ℝ] H'`. -/
theorem IsCylindricalHSWienerIntegral.comp_clm
    (hβ : IsNormalCylindricalBrownian ℱ β P)
    {Φ : ℝ≥0 → Ω → (U →L[ℝ] H)} {I : ℝ≥0 → Ω → H}
    (hI : IsCylindricalHSWienerIntegral ℱ P β e T Φ I) (L : H →L[ℝ] H') :
    IsCylindricalHSWienerIntegral ℱ P β e T (fun t ω ↦ L.comp (Φ t ω)) (fun t ω ↦ L (I t ω)) := by
  have : IsProbabilityMeasure P := hβ.isProbabilityMeasure
  have hprog : IsStronglyProgressiveOn ℱ T (fun t ω ↦ L.comp (Φ t ω)) := fun t ht ↦
    ((ContinuousLinearMap.compL ℝ U H H' L).continuous.comp_stronglyMeasurable
      (hI.isStronglyProgressiveOn t ht))
  have hhs (t : ℝ≥0) (ht : t ≤ T) (ω : Ω) : (L.comp (Φ t ω)).IsHilbertSchmidt :=
    (hI.isHilbertSchmidt ht ω).comp_left L
  have hpt_le (t : ℝ≥0) (ht : t ≤ T) (ω : Ω) :
      (L.comp (Φ t ω)).hilbertSchmidtNorm ^ 2 ≤
        ‖L‖ ^ 2 * (Φ t ω).hilbertSchmidtNorm ^ 2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (ContinuousLinearMap.hilbertSchmidtNorm_nonneg _)
      (hilbertSchmidtNorm_comp_left_le (hI.isHilbertSchmidt ht ω) L) 2
  have hL_int := integrable_setIntegral_Icc_of_isStronglyProgressiveOn (P := P) (T := T) le_rfl
    (hs_norm_sq_isStronglyProgressiveOn e hprog hhs) (fun _ _ _ ↦ sq_nonneg _)
    (g := fun s ω ↦ ‖L‖ ^ 2 * (Φ s.toNNReal ω).hilbertSchmidtNorm ^ 2)
    (hI.ae_integrableOn_hilbertSchmidtNorm_sq.mono fun _ hω ↦ hω.const_mul (‖L‖ ^ 2))
    ((hI.integrable_integral_hilbertSchmidtNorm_sq.const_mul (‖L‖ ^ 2)).congr
      (Eventually.of_forall fun _ ↦ (integral_const_mul _ _).symm))
    (Eventually.of_forall fun ω s hs ↦ hpt_le s.toNNReal (Real.toNNReal_le_iff_le_coe.mpr hs.2) ω)
  obtain ⟨J, hJ⟩ := exists_isCylindricalHSWienerIntegral hβ e T hprog hhs hL_int.1 hL_int.2
  have hLI_sup : HasContinuousSupMoment ℱ P T 2 (fun t ω ↦ L (I t ω)) := by
    refine ⟨fun t ht ↦ L.continuous.comp_stronglyMeasurable
        (hI.hasContinuousSupMoment.stronglyAdapted ht),
      fun ω ↦ L.continuous.comp_continuousOn (hI.hasContinuousSupMoment.continuousOn_path ω), ?_⟩
    have hmeas := measurable_sSup_norm_image_Iic (T := T)
      (fun t ht ↦ (L.continuous.comp_stronglyMeasurable
        (hI.hasContinuousSupMoment.stronglyAdapted ht)).mono (ℱ.le t))
      (fun ω ↦ L.continuous.comp_continuousOn (hI.hasContinuousSupMoment.continuousOn_path ω))
    refine (hI.hasContinuousSupMoment.memLp_sSup_norm.const_mul ‖L‖).mono'
      hmeas.aestronglyMeasurable (Eventually.of_forall fun ω ↦ ?_)
    have hnn : 0 ≤ sSup ((fun t : ℝ≥0 ↦ ‖L (I t ω)‖) '' Set.Iic T) :=
      Real.sSup_nonneg fun _ ⟨_, _, hr⟩ ↦ hr ▸ norm_nonneg _
    rw [Real.norm_of_nonneg hnn]
    refine csSup_le ((Set.nonempty_Iic (a := T)).image _) fun _ ⟨t, ht, hr⟩ ↦ ?_
    subst hr
    have hbdd := ((isCompact_Iic_nnreal T).image_of_continuousOn
      (continuous_norm.comp_continuousOn (hI.hasContinuousSupMoment.continuousOn_path ω))).bddAbove
    exact (L.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (le_csSup hbdd (Set.mem_image_of_mem _ ht)) (norm_nonneg L))
  refine hJ.congr_process_ae hLI_sup (fun ω ↦ by simp [hI.eval_zero ω]) fun t ht ↦ ?_
  obtain ⟨n, F, τ, Ψ, -, hτ, hΨm, -, hΨ₂, hlim⟩ := exists_hsStepApprox_tendsto e T
    hI.isStronglyProgressiveOn (fun s hs ω ↦ hI.isHilbertSchmidt hs ω)
    hI.ae_integrableOn_hilbertSchmidtNorm_sq hI.integrable_integral_hilbertSchmidtNorm_sq
  let ΨL (m : ℕ) (i : ℕ) (ω : Ω) : U →L[ℝ] H' := L.comp (Ψ m i ω)
  have hΨLm (m : ℕ) (i : ℕ) (hi : i < n m) (k : κ) (hk : k ∈ F m) :
      StronglyMeasurable[ℱ (τ m i)] (fun ω ↦ ΨL m i ω (e k)) :=
    L.continuous.comp_stronglyMeasurable (hΨm m i hi k hk)
  have hΨL₂ (m : ℕ) (i : ℕ) (hi : i < n m) (k : κ) (hk : k ∈ F m) :
      MemLp (fun ω ↦ ΨL m i ω (e k)) 2 P :=
    L.comp_memLp' (hΨ₂ m i hi k hk)
  have hSL (m : ℕ) (s : ℝ) (ω : Ω) :
      hsStepApprox e (F m) (τ m) (ΨL m) (n m) s ω =
        L.comp (hsStepApprox e (F m) (τ m) (Ψ m) (n m) s ω) := by
    ext u
    simp only [hsStepApprox_def, ContinuousLinearMap.comp_apply, FunLike.coe_sum,
      Finset.sum_apply, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hs : s ∈ Set.Ioc (τ m i : ℝ) (τ m (i + 1) : ℝ)
    · simp only [Set.indicator_of_mem hs, FunLike.coe_sum, Finset.sum_apply,
        ContinuousLinearMap.smulRight_apply, map_sum, map_smul, ΨL, ContinuousLinearMap.comp_apply]
    · simp [Set.indicator_of_notMem hs]
  have hEL (m : ℕ) (ω : Ω) :
      cylindricalElemIntegral e β (fun i ↦ min (τ m i) t) (ΨL m) (F m) (n m) ω =
        L (cylindricalElemIntegral e β (fun i ↦ min (τ m i) t) (Ψ m) (F m) (n m) ω) := by
    simp only [cylindricalElemIntegral_apply, ΨL, ContinuousLinearMap.comp_apply, map_sum, map_smul]
  have hlimL : Tendsto (fun m ↦ ∫ ω, (∫ s in Set.Icc (0 : ℝ) t,
      (L.comp (Φ s.toNNReal ω) -
        hsStepApprox e (F m) (τ m) (ΨL m) (n m) s ω).hilbertSchmidtNorm ^ 2) ∂P) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ ↦ integral_nonneg fun _ ↦
        setIntegral_nonneg measurableSet_Icc fun _ _ ↦ sq_nonneg _) (fun m ↦ ?_)
      (by simpa only [mul_zero] using hlim.const_mul (‖L‖ ^ 2))
    have hd := integrable_hs_sub_step_norm_sq e T hI.isStronglyProgressiveOn
      (fun s hs ω ↦ hI.isHilbertSchmidt hs ω) hI.ae_integrableOn_hilbertSchmidtNorm_sq
      hI.integrable_integral_hilbertSchmidtNorm_sq (hτ m).monotoneOn (hΨm m) (hΨ₂ m)
    have hdL := integrable_hs_sub_step_norm_sq e T hprog hhs hL_int.1 hL_int.2 (hτ m).monotoneOn
      (hΨLm m) (hΨL₂ m)
    refine (integral_hs_diff_Icc_le e T hprog hhs hL_int.1 hL_int.2 (hτ m).monotoneOn
      (hΨLm m) (hΨL₂ m) ht).trans ?_
    rw [← integral_const_mul]
    refine integral_mono_ae hdL.2 (hd.2.const_mul (‖L‖ ^ 2)) ?_
    filter_upwards [hdL.1, hd.1] with ω hωL hω
    rw [← integral_const_mul]
    refine setIntegral_mono_on hωL (hω.const_mul (‖L‖ ^ 2)) measurableSet_Icc fun s hs ↦ ?_
    rw [hSL m s ω, ← ContinuousLinearMap.comp_sub, ← mul_pow]
    exact pow_le_pow_left₀ (ContinuousLinearMap.hilbertSchmidtNorm_nonneg _)
      (hilbertSchmidtNorm_comp_left_le
        ((hI.isHilbertSchmidt (Real.toNNReal_le_iff_le_coe.mpr hs.2) ω).sub
          (isHilbertSchmidt_hsStepApprox e (F m) (τ m) (Ψ m) (n m) s ω)) L) 2
  have hJ_lim := hJ.tendsto_elemIntegral ht (fun m ↦ (hτ m).monotoneOn) hΨLm hΨL₂ hlimL
  have hI_lim := hI.tendsto_elemIntegral ht (fun m ↦ (hτ m).monotoneOn) hΨm hΨ₂
    (squeeze_zero (fun _ ↦ integral_nonneg fun _ ↦
        setIntegral_nonneg measurableSet_Icc fun _ _ ↦ sq_nonneg _)
      (fun m ↦ integral_hs_diff_Icc_le e T hI.isStronglyProgressiveOn
        (fun s hs ω ↦ hI.isHilbertSchmidt hs ω) hI.ae_integrableOn_hilbertSchmidtNorm_sq
        hI.integrable_integral_hilbertSchmidtNorm_sq (hτ m).monotoneOn (hΨm m) (hΨ₂ m) ht)
      hlim)
  have hLI_lim : Tendsto (fun m ↦ ∫ ω,
      ‖cylindricalElemIntegral e β (fun i ↦ min (τ m i) t) (ΨL m) (F m) (n m) ω -
        L (I t ω)‖ ^ 2 ∂P) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) (fun m ↦ ?_)
      (by simpa only [mul_zero] using hI_lim.const_mul (‖L‖ ^ 2))
    have hiL : Integrable (fun ω ↦
        ‖cylindricalElemIntegral e β (fun i ↦ min (τ m i) t) (ΨL m) (F m) (n m) ω -
          L (I t ω)‖ ^ 2) P :=
      ((memLp_cylindricalElemIntegral_min hβ.isCylindricalPreBrownian e (hτ m).monotoneOn
        (hΨLm m) (hΨL₂ m) t).sub (hLI_sup.memLp_eval ht)).norm.integrable_sq
    have hi : Integrable (fun ω ↦
        ‖cylindricalElemIntegral e β (fun i ↦ min (τ m i) t) (Ψ m) (F m) (n m) ω -
          I t ω‖ ^ 2) P :=
      ((memLp_cylindricalElemIntegral_min hβ.isCylindricalPreBrownian e (hτ m).monotoneOn
        (hΨm m) (hΨ₂ m) t).sub (hI.hasContinuousSupMoment.memLp_eval ht)).norm.integrable_sq
    rw [← integral_const_mul]
    refine integral_mono hiL (hi.const_mul (‖L‖ ^ 2)) fun ω ↦ ?_
    rw [hEL m ω, ← map_sub, ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (L.le_opNorm _) 2
  exact ae_eq_of_tendsto_integral_norm_sq_sub
    (fun m ↦ memLp_cylindricalElemIntegral_min hβ.isCylindricalPreBrownian e (hτ m).monotoneOn
      (hΨLm m) (hΨL₂ m) t)
    (hLI_sup.memLp_eval ht) (hJ.hasContinuousSupMoment.memLp_eval ht) hLI_lim hJ_lim

/-- Scalar multiplication of a cylindrical Hilbert–Schmidt Wiener integral. -/
theorem IsCylindricalHSWienerIntegral.smul
    (hβ : IsNormalCylindricalBrownian ℱ β P)
    {Φ : ℝ≥0 → Ω → (U →L[ℝ] H)} {I : ℝ≥0 → Ω → H}
    (hI : IsCylindricalHSWienerIntegral ℱ P β e T Φ I) (c : ℝ) :
    IsCylindricalHSWienerIntegral ℱ P β e T (fun t ω ↦ c • Φ t ω) (fun t ω ↦ c • I t ω) := by
  have h := hI.comp_clm hβ (c • ContinuousLinearMap.id ℝ H)
  exact h.congr_integrand fun t _ ω ↦ by ext u; simp

/-- Negation of a cylindrical Hilbert–Schmidt Wiener integral. -/
theorem IsCylindricalHSWienerIntegral.neg
    (hβ : IsNormalCylindricalBrownian ℱ β P)
    {Φ : ℝ≥0 → Ω → (U →L[ℝ] H)} {I : ℝ≥0 → Ω → H}
    (hI : IsCylindricalHSWienerIntegral ℱ P β e T Φ I) :
    IsCylindricalHSWienerIntegral ℱ P β e T (fun t ω ↦ -Φ t ω) (fun t ω ↦ -I t ω) := by
  simpa only [neg_one_smul] using hI.smul hβ (-1)

/-- Pointwise subtraction of cylindrical Hilbert–Schmidt Wiener integrals. -/
theorem IsCylindricalHSWienerIntegral.sub
    (hβ : IsNormalCylindricalBrownian ℱ β P)
    {Φ₁ Φ₂ : ℝ≥0 → Ω → (U →L[ℝ] H)} {I₁ I₂ : ℝ≥0 → Ω → H}
    (hI₁ : IsCylindricalHSWienerIntegral ℱ P β e T Φ₁ I₁)
    (hI₂ : IsCylindricalHSWienerIntegral ℱ P β e T Φ₂ I₂) :
    IsCylindricalHSWienerIntegral ℱ P β e T (fun t ω ↦ Φ₁ t ω - Φ₂ t ω)
      (fun t ω ↦ I₁ t ω - I₂ t ω) := by
  simpa only [sub_eq_add_neg] using hI₁.add hβ (hI₂.neg hβ)

/-- Finite sums of cylindrical Hilbert–Schmidt Wiener integrals. -/
theorem IsCylindricalHSWienerIntegral.finset_sum
    (hβ : IsNormalCylindricalBrownian ℱ β P) {ι : Type*} (s : Finset ι)
    {Φ : ι → ℝ≥0 → Ω → (U →L[ℝ] H)} {I : ι → ℝ≥0 → Ω → H}
    (hI : ∀ i ∈ s, IsCylindricalHSWienerIntegral ℱ P β e T (Φ i) (I i)) :
    IsCylindricalHSWienerIntegral ℱ P β e T
      (fun t ω ↦ ∑ i ∈ s, Φ i t ω) (fun t ω ↦ ∑ i ∈ s, I i t ω) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact isCylindricalHSWienerIntegral_zero hβ.isCylindricalPreBrownian e T
  | insert a s ha ih =>
    have h1 := hI a (Finset.mem_insert_self a s)
    have h2 := ih fun i hi ↦ hI i (Finset.mem_insert_of_mem hi)
    simpa only [Finset.sum_insert ha] using h1.add hβ h2

/-- Pulling a bounded `ℱ a`-measurable inner product outside a cylindrical Wiener integral over
`(a, b] ⊆ [0, T]`. -/
theorem IsCylindricalHSWienerIntegral.inner_sub_ae_eq
    (hβ : IsNormalCylindricalBrownian ℱ β P)
    {Φ : ℝ≥0 → Ω → (U →L[ℝ] H)} {I : ℝ≥0 → Ω → H}
    (hI : IsCylindricalHSWienerIntegral ℱ P β e T Φ I)
    {a b : ℝ≥0} (hab : a ≤ b) (hb : b ≤ T)
    {z : Ω → H} (hz_meas : StronglyMeasurable[ℱ a] z)
    {C : ℝ} (hC : 0 ≤ C) (hz_bd : ∀ ω, ‖z ω‖ ≤ C)
    {J : ℝ≥0 → Ω → ℝ}
    (hJ : IsCylindricalHSWienerIntegral ℱ P β e T
      (fun s ω ↦ if a < s ∧ s ≤ b then (innerSL ℝ (z ω)).comp (Φ s ω) else 0) J) :
    J T =ᵐ[P] fun ω ↦ ⟪z ω, I b ω - I a ω⟫_ℝ := by
  have : IsProbabilityMeasure P := hβ.isProbabilityMeasure
  have ha : a ≤ T := hab.trans hb
  obtain ⟨n, F, τ, Ψ, -, hτ, hΨm, -, hΨ₂, hlim⟩ := exists_hsStepApprox_tendsto e T
    hI.isStronglyProgressiveOn (fun s hs ω ↦ hI.isHilbertSchmidt hs ω)
    hI.ae_integrableOn_hilbertSchmidtNorm_sq hI.integrable_integral_hilbertSchmidtNorm_sq
  let τ' (m : ℕ) (i : ℕ) : ℝ≥0 := max a (min (τ m i) b)
  let Ψ' (m : ℕ) (i : ℕ) (ω : Ω) : U →L[ℝ] ℝ :=
    if τ m i ≤ b then (innerSL ℝ (z ω)).comp (Ψ m i ω) else 0
  have hτ' (m : ℕ) : MonotoneOn (τ' m) (Set.Iic (n m)) := fun i hi j hj hij ↦
    max_le_max_left a (min_le_min_right b ((hτ m).monotoneOn hi hj hij))
  have hτ'_le (m : ℕ) (i : ℕ) : τ' m i ≤ T :=
    max_le ha ((min_le_right _ _).trans hb)
  have hΨ'm (m : ℕ) (i : ℕ) (hi : i < n m) (k : κ) (hk : k ∈ F m) :
      StronglyMeasurable[ℱ (τ' m i)] (fun ω ↦ Ψ' m i ω (e k)) := by
    by_cases hle : τ m i ≤ b
    · simp only [Ψ', hle, ↓reduceIte, ContinuousLinearMap.comp_apply, innerSL_apply_apply]
      have hz' : StronglyMeasurable[ℱ (τ' m i)] z :=
        hz_meas.mono (ℱ.mono (le_max_left _ _))
      have hψ' : StronglyMeasurable[ℱ (τ' m i)] (fun ω ↦ Ψ m i ω (e k)) :=
        (hΨm m i hi k hk).mono (ℱ.mono ((le_min le_rfl hle).trans (le_max_right _ _)))
      exact hz'.inner hψ'
    · simp only [Ψ', hle, ↓reduceIte, zero_apply]
      exact stronglyMeasurable_zero
  have hΨ'₂ (m : ℕ) (i : ℕ) (hi : i < n m) (k : κ) (hk : k ∈ F m) :
      MemLp (fun ω ↦ Ψ' m i ω (e k)) 2 P := by
    by_cases hle : τ m i ≤ b
    · refine ((hΨ₂ m i hi k hk).norm.const_mul C).mono'
        ((hΨ'm m i hi k hk).mono (ℱ.le _)).aestronglyMeasurable (Eventually.of_forall fun ω ↦ ?_)
      simp only [Ψ', hle, ↓reduceIte, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
        Real.norm_eq_abs]
      exact (abs_real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_right (hz_bd ω) (norm_nonneg _))
    · simp only [Ψ', hle, ↓reduceIte, zero_apply]; exact MemLp.zero
  have hstep (m : ℕ) (i : ℕ) (hi : i < n m) : τ m i ≤ τ m (i + 1) :=
    (hτ m).monotoneOn (Set.mem_Iic.mpr hi.le) (Set.mem_Iic.mpr (Nat.succ_le_of_lt hi))
      (Nat.le_succ i)
  have hS' (m : ℕ) (s : ℝ) (ω : Ω) :
      hsStepApprox e (F m) (τ' m) (Ψ' m) (n m) s ω =
        if (a : ℝ) < s ∧ s ≤ (b : ℝ) then
          (innerSL ℝ (z ω)).comp (hsStepApprox e (F m) (τ m) (Ψ m) (n m) s ω)
        else 0 := by
    ext u
    simp only [hsStepApprox_def, FunLike.coe_sum, Finset.sum_apply]
    by_cases hsab : (a : ℝ) < s ∧ s ≤ (b : ℝ)
    · simp only [hsab, and_self, ↓reduceIte, ContinuousLinearMap.comp_apply, FunLike.coe_sum,
        Finset.sum_apply, map_sum]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi' := Finset.mem_range.mp hi
      have hinter := Ioc_max_min_eq_inter (hstep m i hi') hab
      by_cases hsi : s ∈ Set.Ioc (τ m i : ℝ) (τ m (i + 1) : ℝ)
      · have hs' : s ∈ Set.Ioc (τ' m i : ℝ) (τ' m (i + 1) : ℝ) := by
          rw [hinter]; exact ⟨hsi, hsab⟩
        have hle : τ m i ≤ b := NNReal.coe_le_coe.mp (hsi.1.le.trans hsab.2)
        simp only [Set.indicator_of_mem hs', Set.indicator_of_mem hsi, FunLike.coe_sum,
          Finset.sum_apply, ContinuousLinearMap.smulRight_apply, map_sum, map_smul, Ψ', hle,
          ↓reduceIte, ContinuousLinearMap.comp_apply]
      · have hs' : s ∉ Set.Ioc (τ' m i : ℝ) (τ' m (i + 1) : ℝ) := by
          rw [hinter]; exact fun h ↦ hsi h.1
        simp [Set.indicator_of_notMem hs', Set.indicator_of_notMem hsi]
    · simp only [hsab, ↓reduceIte, zero_apply]
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      have hi' := Finset.mem_range.mp hi
      have hs' : s ∉ Set.Ioc (τ' m i : ℝ) (τ' m (i + 1) : ℝ) := by
        rw [Ioc_max_min_eq_inter (hstep m i hi') hab]; exact fun h ↦ hsab h.2
      simp [Set.indicator_of_notMem hs']
  have hE' (m : ℕ) (ω : Ω) :
      cylindricalElemIntegral e β (fun i ↦ min (τ' m i) T) (Ψ' m) (F m) (n m) ω =
        ⟪z ω, cylindricalElemIntegral e β (fun i ↦ min (τ m i) b) (Ψ m) (F m) (n m) ω -
          cylindricalElemIntegral e β (fun i ↦ min (τ m i) a) (Ψ m) (F m) (n m) ω⟫_ℝ := by
    simp only [cylindricalElemIntegral_apply, ← Finset.sum_sub_distrib, inner_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi' := Finset.mem_range.mp hi
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [min_eq_left (hτ'_le m (i + 1)), min_eq_left (hτ'_le m i), ← sub_smul, inner_smul_right,
      sub_min_eq_sub_max_min (f := fun r ↦ β k r ω) (hstep m i hi') hab]
    by_cases hle : τ m i ≤ b
    · simp only [τ', Ψ', hle, ↓reduceIte, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
        smul_eq_mul]
    · have hgt : b ≤ τ m i := le_of_not_ge hle
      have h1 : τ' m i = b := by dsimp only [τ']; rw [min_eq_right hgt, max_eq_right hab]
      have h2 : τ' m (i + 1) = b := by
        dsimp only [τ']; rw [min_eq_right (hgt.trans (hstep m i hi')), max_eq_right hab]
      simp only [τ', h1, h2, sub_self, zero_smul, zero_mul]
  have hlim' : Tendsto (fun m ↦ ∫ ω, (∫ s in Set.Icc (0 : ℝ) T,
      ((if a < s.toNNReal ∧ s.toNNReal ≤ b then (innerSL ℝ (z ω)).comp (Φ s.toNNReal ω) else 0) -
        hsStepApprox e (F m) (τ' m) (Ψ' m) (n m) s ω).hilbertSchmidtNorm ^ 2) ∂P) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ ↦ integral_nonneg fun _ ↦
        setIntegral_nonneg measurableSet_Icc fun _ _ ↦ sq_nonneg _) (fun m ↦ ?_)
      (by simpa only [mul_zero] using hlim.const_mul (C ^ 2))
    have hd := integrable_hs_sub_step_norm_sq e T hI.isStronglyProgressiveOn
      (fun s hs ω ↦ hI.isHilbertSchmidt hs ω) hI.ae_integrableOn_hilbertSchmidtNorm_sq
      hI.integrable_integral_hilbertSchmidtNorm_sq (hτ m).monotoneOn (hΨm m) (hΨ₂ m)
    have hd' := integrable_hs_sub_step_norm_sq e T hJ.isStronglyProgressiveOn
      (fun s hs ω ↦ hJ.isHilbertSchmidt hs ω) hJ.ae_integrableOn_hilbertSchmidtNorm_sq
      hJ.integrable_integral_hilbertSchmidtNorm_sq (hτ' m) (hΨ'm m) (hΨ'₂ m)
    rw [← integral_const_mul]
    refine integral_mono_ae hd'.2 (hd.2.const_mul (C ^ 2)) ?_
    filter_upwards [hd'.1, hd.1] with ω hω' hω
    rw [← integral_const_mul]
    refine setIntegral_mono_on hω' (hω.const_mul (C ^ 2)) measurableSet_Icc fun s hs ↦ ?_
    rw [hS' m s ω]
    have hiff : (a < s.toNNReal ∧ s.toNNReal ≤ b) ↔ ((a : ℝ) < s ∧ s ≤ (b : ℝ)) := by
      constructor
      · rintro ⟨h1, h2⟩
        have h1' : (a : ℝ) < (s.toNNReal : ℝ) := NNReal.coe_lt_coe.mpr h1
        rw [Real.coe_toNNReal s hs.1] at h1'
        exact ⟨h1', Real.toNNReal_le_iff_le_coe.mp h2⟩
      · rintro ⟨h1, h2⟩
        refine ⟨?_, Real.toNNReal_le_iff_le_coe.mpr h2⟩
        rw [← NNReal.coe_lt_coe, Real.coe_toNNReal s hs.1]; exact h1
    by_cases hsab : (a : ℝ) < s ∧ s ≤ (b : ℝ)
    · have hsab' := hiff.mpr hsab
      simp only [hsab, hsab', and_self, ↓reduceIte]
      rw [← ContinuousLinearMap.comp_sub, ← mul_pow]
      refine pow_le_pow_left₀ (ContinuousLinearMap.hilbertSchmidtNorm_nonneg _) ?_ 2
      exact (hilbertSchmidtNorm_comp_left_le
        ((hI.isHilbertSchmidt (Real.toNNReal_le_iff_le_coe.mpr hs.2) ω).sub
          (isHilbertSchmidt_hsStepApprox e (F m) (τ m) (Ψ m) (n m) s ω))
        (innerSL ℝ (z ω))).trans
        (mul_le_mul_of_nonneg_right ((norm_innerSL_le (z ω)).trans (hz_bd ω))
          (ContinuousLinearMap.hilbertSchmidtNorm_nonneg _))
    · have hsab' : ¬ (a < s.toNNReal ∧ s.toNNReal ≤ b) := mt hiff.mp hsab
      simp only [hsab, hsab', ↓reduceIte, sub_self,
        ContinuousLinearMap.hilbertSchmidtNorm_zero, zero_pow two_ne_zero]
      exact mul_nonneg (sq_nonneg C) (sq_nonneg _)
  have hJ_lim := hJ.tendsto_elemIntegral le_rfl hτ' hΨ'm hΨ'₂ hlim'
  have hE_lim (u : ℝ≥0) (hu : u ≤ T) := hI.tendsto_elemIntegral hu (fun m ↦ (hτ m).monotoneOn)
    hΨm hΨ₂ (squeeze_zero (fun _ ↦ integral_nonneg fun _ ↦
        setIntegral_nonneg measurableSet_Icc fun _ _ ↦ sq_nonneg _)
      (fun m ↦ integral_hs_diff_Icc_le e T hI.isStronglyProgressiveOn
        (fun s hs ω ↦ hI.isHilbertSchmidt hs ω) hI.ae_integrableOn_hilbertSchmidtNorm_sq
        hI.integrable_integral_hilbertSchmidtNorm_sq (hτ m).monotoneOn (hΨm m) (hΨ₂ m) hu)
      hlim)
  have htarget_mem : MemLp (fun ω ↦ ⟪z ω, I b ω - I a ω⟫_ℝ) 2 P := by
    have hsm : StronglyMeasurable (fun ω ↦ ⟪z ω, I b ω - I a ω⟫_ℝ) :=
      (hz_meas.mono (ℱ.le a)).inner
        (((hI.hasContinuousSupMoment.stronglyAdapted hb).mono (ℱ.le b)).sub
          ((hI.hasContinuousSupMoment.stronglyAdapted ha).mono (ℱ.le a)))
    refine (((hI.hasContinuousSupMoment.memLp_eval hb).sub
        (hI.hasContinuousSupMoment.memLp_eval ha)).norm.const_mul C).mono'
      hsm.aestronglyMeasurable (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs]
    exact (abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right (hz_bd ω) (norm_nonneg _))
  have hI_lim : Tendsto (fun m ↦ ∫ ω,
      ‖cylindricalElemIntegral e β (fun i ↦ min (τ' m i) T) (Ψ' m) (F m) (n m) ω -
        ⟪z ω, I b ω - I a ω⟫_ℝ‖ ^ 2 ∂P) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) (fun m ↦ ?_)
      (by simpa only [mul_zero, add_zero] using
        ((hE_lim b hb).const_mul (2 * C ^ 2)).add ((hE_lim a ha).const_mul (2 * C ^ 2)))
    let Eb (ω : Ω) : H :=
      cylindricalElemIntegral e β (fun i ↦ min (τ m i) b) (Ψ m) (F m) (n m) ω
    let Ea (ω : Ω) : H :=
      cylindricalElemIntegral e β (fun i ↦ min (τ m i) a) (Ψ m) (F m) (n m) ω
    let E' (ω : Ω) : ℝ :=
      cylindricalElemIntegral e β (fun i ↦ min (τ' m i) T) (Ψ' m) (F m) (n m) ω
    have h1 : Integrable (fun ω ↦ ‖Eb ω - I b ω‖ ^ 2) P :=
      ((memLp_cylindricalElemIntegral_min hβ.isCylindricalPreBrownian e (hτ m).monotoneOn
        (hΨm m) (hΨ₂ m) b).sub (hI.hasContinuousSupMoment.memLp_eval hb)).norm.integrable_sq
    have h2 : Integrable (fun ω ↦ ‖Ea ω - I a ω‖ ^ 2) P :=
      ((memLp_cylindricalElemIntegral_min hβ.isCylindricalPreBrownian e (hτ m).monotoneOn
        (hΨm m) (hΨ₂ m) a).sub (hI.hasContinuousSupMoment.memLp_eval ha)).norm.integrable_sq
    have h3 : Integrable (fun ω ↦ ‖E' ω - ⟪z ω, I b ω - I a ω⟫_ℝ‖ ^ 2) P :=
      ((memLp_cylindricalElemIntegral_min hβ.isCylindricalPreBrownian e (hτ' m) (hΨ'm m)
        (hΨ'₂ m) T).sub htarget_mem).norm.integrable_sq
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add (h1.const_mul (2 * C ^ 2)) (h2.const_mul (2 * C ^ 2))]
    refine integral_mono h3 ((h1.const_mul (2 * C ^ 2)).add (h2.const_mul (2 * C ^ 2))) fun ω ↦ ?_
    rw [show cylindricalElemIntegral e β (fun i ↦ min (τ' m i) T) (Ψ' m) (F m) (n m) ω =
      ⟪z ω, Eb ω - Ea ω⟫_ℝ from hE' m ω, ← inner_sub_right, Real.norm_eq_abs]
    set db := Eb ω - I b ω
    set da := Ea ω - I a ω
    have hrew : (Eb ω - Ea ω) - (I b ω - I a ω) = db - da := by dsimp only [db, da]; abel
    rw [hrew]
    have hcs : |⟪z ω, db - da⟫_ℝ| ≤ C * (‖db‖ + ‖da‖) :=
      (abs_real_inner_le_norm _ _).trans
        (mul_le_mul (hz_bd ω) (norm_sub_le db da) (norm_nonneg _) hC)
    have hsq := pow_le_pow_left₀ (abs_nonneg _) hcs 2
    dsimp only [Pi.add_apply]
    nlinarith [sq_nonneg (C * (‖db‖ - ‖da‖))]
  exact ae_eq_of_tendsto_integral_norm_sq_sub
    (fun m ↦ memLp_cylindricalElemIntegral_min hβ.isCylindricalPreBrownian e (hτ' m)
      (hΨ'm m) (hΨ'₂ m) T)
    (hJ.hasContinuousSupMoment.memLp_eval le_rfl) htarget_mem hJ_lim hI_lim

end HSWienerAlgebra

end ProbabilityTheory

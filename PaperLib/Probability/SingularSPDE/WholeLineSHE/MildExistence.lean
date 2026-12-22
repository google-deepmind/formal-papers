module

public import PaperLib.Probability.SingularSPDE.WholeLineSHE.Defs
public import PaperLib.Probability.SingularSPDE.WholeLineSHE.WalshIntegral

import PaperLib.Probability.SingularSPDE.WholeLineSHE.HeatEstimates
import PaperLib.Probability.SingularSPDE.WholeLineSHE.MildUniqueness
import PaperLib.Probability.SingularSPDE.WholeLineSHE.MomentVolterra
import PaperLib.Probability.SingularSPDE.WholeLineSHE.PicardBounds
import PaperLib.Probability.SingularSPDE.WholeLineSHE.VolterraGronwall
import PaperLib.Probability.SingularSPDE.WholeLineSHE.WalshCalculus
import PaperLib.Probability.SingularSPDE.WholeLineSHE.WalshFubini
import PaperLib.Probability.SingularSPDE.WholeLineSHE.WalshMartingale
import PaperLib.Probability.SingularSPDE.WholeLineSHE.WalshShift

/-!
# Picard Existence for the Whole-Line Mild Stochastic Heat Equation

Under standard Lean axioms, existence of `ProbabilityTheory.IsWholeLineMildSheSolution` on any
probability space
carrying an adapted Walsh stochastic integral `IsLineWalshIntegralFor μ ℱ T W J` (and hence in
every universe `Type u`) with uniform $L^{14}$ exponential-growth control.
-/

@[expose] public section

open MeasureTheory Set Filter Real
open scoped Topology ENNReal NNReal

namespace ProbabilityTheory

/-! ### 3. Picard Iteration and Whole-Line Mild SHE Existence -/

section WholeLinePicardExistence

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]

private lemma exists_zero_at_zero_modification {μ : Measure Ω} {T : ℝ} (hT : 0 < T)
    {I : Ω → C(Icc (0 : ℝ) T, C(ℝ, ℝ))} (hI_meas : Measurable I)
    (hI_zero : ∀ x : ℝ, (fun om ↦ I om ⟨0, ⟨le_rfl, hT.le⟩⟩ x) =ᵐ[μ] 0) :
    ∃ I' : Ω → C(Icc (0 : ℝ) T, C(ℝ, ℝ)),
      Measurable I' ∧ I' =ᵐ[μ] I ∧
      ∀ (h0 : (0 : ℝ) ∈ Icc 0 T) (om : Ω) (x : ℝ), I' om ⟨0, h0⟩ x = 0 := by
  classical
  let t0 : Icc (0 : ℝ) T := ⟨0, ⟨le_rfl, hT.le⟩⟩
  let G : Set Ω := ⋂ q : ℚ, {om | I om t0 (q : ℝ) = 0}
  have hG_meas : MeasurableSet G :=
    MeasurableSet.iInter fun q ↦
      measurableSet_eq_fun
        (((continuous_eval_const (q : ℝ)).comp (continuous_eval_const t0)).measurable.comp hI_meas)
        measurable_const
  have hG_ae : ∀ᵐ om ∂μ, om ∈ G := by
    simp only [G, mem_iInter, mem_ofPred_eq]
    exact ae_all_iff.mpr fun q ↦ hI_zero (q : ℝ)
  let I' : Ω → C(Icc (0 : ℝ) T, C(ℝ, ℝ)) := fun om ↦ if om ∈ G then I om else 0
  have hI'_meas : Measurable I' := hI_meas.ite hG_meas measurable_const
  refine ⟨I', hI'_meas, hG_ae.mono fun om hom ↦ ite_eq_left hom, fun h0 om x ↦ ?_⟩
  have ht0 : (⟨0, h0⟩ : Icc (0 : ℝ) T) = t0 := Subtype.ext rfl
  rw [ht0]
  by_cases hom : om ∈ G
  · dsimp only [I']; rw [ite_eq_left hom]
    have hcl : IsClosed {y : ℝ | I om t0 y = 0} := isClosed_eq (I om t0).continuous continuous_const
    have hsub : range ((↑) : ℚ → ℝ) ⊆ {y : ℝ | I om t0 y = 0} := by
      rintro _ ⟨q, rfl⟩
      simp only [G, mem_iInter, mem_ofPred_eq] at hom
      exact hom q
    have hx : x ∈ closure (range ((↑) : ℚ → ℝ)) := by rw [Rat.denseRange_cast.closure_eq]; trivial
    exact hcl.closure_subset_iff.mpr hsub hx
  · dsimp only [I']; rw [ite_eq_right hom]; rfl

omit mΩ in
private lemma lineSheMildIntegrand_zero_time {T : ℝ} (hT : 0 ≤ T) (α lam : ℝ)
    (Z : Ω → C(Icc (0 : ℝ) T, C(ℝ, ℝ))) (x : ℝ) :
    lineSheMildIntegrand α lam Z ⟨0, ⟨le_rfl, hT⟩⟩ x = 0 := by
  ext z om
  rw [lineSheMildIntegrand_def]
  exact dite_eq_right fun h ↦ by linarith [h.1, h.2]

private lemma adapted_walsh_lineSheMildIntegrand {μ : Measure Ω} {ℱ : Filtration ℝ mΩ} {T α lam : ℝ}
    {W : (ℝ × ℝ → ℝ) → Ω → ℝ} {J : (ℝ × ℝ → Ω → ℝ) → Ω → ℝ}
    (hJ : IsLineWalshIntegralFor μ ℱ T W J)
    {Z : Ω → C(Icc (0 : ℝ) T, C(ℝ, ℝ))} {t : Icc (0 : ℝ) T} {x : ℝ}
    (hpred : IsLinePredictableWalshIntegrand μ ℱ T (lineSheMildIntegrand α lam Z t x)) :
    ∃ Y : Ω → ℝ, Measurable[ℱ t.val] Y ∧ J (lineSheMildIntegrand α lam Z t x) =ᵐ[μ] Y := by
  have heq : (fun z om ↦ if z.1 ≤ t.val then lineSheMildIntegrand α lam Z t x z om else 0) =
      lineSheMildIntegrand α lam Z t x := by
    ext z om
    by_cases h : z.1 ≤ t.val
    · exact ite_eq_left h
    · rw [ite_eq_right h, lineSheMildIntegrand_def, dite_eq_right fun h' ↦ h h'.2]
  simpa only [heq] using hJ.adapted_restrict t.property.1 hpred

private theorem exists_wholeLineMildShe_on_param {μ : Measure Ω} {ℱ : Filtration ℝ mΩ}
    {T α lam : ℝ} (hα : 0 < α) (hT : 0 < T)
    {W : (ℝ × ℝ → ℝ) → Ω → ℝ} {J : (ℝ × ℝ → Ω → ℝ) → Ω → ℝ}
    (hJ : IsLineWalshIntegralFor μ ℱ T W J)
    {z₀ : C(ℝ, ℝ)} {C₀ κ : ℝ} (hC₀ : 0 ≤ C₀) (hκ : 0 ≤ κ)
    (hbound : ∀ x : ℝ, |z₀ x| ≤ C₀ * Real.exp (κ * |x|))
    {γ : ℝ} (hγ : 0 ≤ γ)
    (hγ_bd : ∀ t ∈ Icc (0 : ℝ) T,
      ∫ s in Ioo (0 : ℝ) t, Real.exp (-(γ * (t - s))) * (√(t - s))⁻¹ ≤
        min ((2 * ((2 : ℝ) ^ 14 * (walshBdgConst 7 * (lam ^ 2 * √T / √(Real.pi * α)) ^ 6 *
          (lam ^ 2 * Real.exp ((14 * κ) ^ 2 * α * T / 4) / √(Real.pi * α))) + 1))⁻¹)
          ((2 * (lam ^ 2 * Real.exp ((14 * κ) ^ 2 * α * T / 4) / √(Real.pi * α) + 1))⁻¹)) :
    ∃ Z : Ω → C(Icc (0 : ℝ) T, C(ℝ, ℝ)),
      IsWholeLineMildSheSolution μ ℱ T J α lam z₀ Z ∧
      ∀ (t : Icc (0 : ℝ) T) (x : ℝ),
        MemLp (fun om ↦ Z om t x) ((2 * 7 : ℕ) : ℝ≥0∞) μ ∧
          ∫ om, (Z om t x) ^ (2 * 7) ∂μ ≤
            (2 * ((2 : ℝ) ^ 14 * (2 * C₀ * Real.exp (κ ^ 2 * α * max T 0 / 2)) ^ 14 + 1) *
              Real.exp (γ * T)) * Real.exp ((14 * κ) * |x|) := by
  have : IsProbabilityMeasure μ := hJ.whiteNoise.isProbabilityMeasure
  have hz₀_sub : HasSubexpGrowth z₀ := ⟨C₀, hC₀, κ, hκ, hbound⟩
  let P₀ : C(Icc (0 : ℝ) T, C(ℝ, ℝ)) := lineHeatPropagatorPath α T z₀
  let C₁ : ℝ := 2 * C₀ * Real.exp (κ ^ 2 * α * max T 0 / 2)
  have hC₁ : 0 ≤ C₁ := by positivity
  have hP₀_le : ∀ (t : Icc (0 : ℝ) T) (x : ℝ), |P₀ t x| ≤ C₁ * Real.exp (κ * |x|) := fun t x ↦
    abs_lineHeatPropagatorPath_le hα hC₀ hκ hbound t x
  let a : ℝ := 14 * κ
  have ha : 0 ≤ a := by positivity
  have hP₀_14 : ∀ (t : Icc (0 : ℝ) T) (x : ℝ), (P₀ t x) ^ 14 ≤ C₁ ^ 14 * Real.exp (a * |x|) :=
    fun t x ↦ by
      have habs : (P₀ t x) ^ 14 = |P₀ t x| ^ 14 := by
        rw [show (14 : ℕ) = 2 * 7 by norm_num, pow_mul, pow_mul, sq_abs]
      rw [habs]
      calc |P₀ t x| ^ 14
          ≤ (C₁ * Real.exp (κ * |x|)) ^ 14 := pow_le_pow_left₀ (abs_nonneg _) (hP₀_le t x) 14
        _ = C₁ ^ 14 * Real.exp (a * |x|) := by
            rw [mul_pow, ← exp_natCast_mul]; congr 2; dsimp only [a]; ring
  let K₇ : ℝ := walshBdgConst 7 * (lam ^ 2 * √T / √(Real.pi * α)) ^ 6 *
    (lam ^ 2 * Real.exp (a ^ 2 * α * T / 4) / √(Real.pi * α))
  let K₂ : ℝ := lam ^ 2 * Real.exp (a ^ 2 * α * T / 4) / √(Real.pi * α)
  have hK₇_nn : 0 ≤ K₇ := by
    dsimp only [K₇]; have := (walshBdgConst_pos 7).le; positivity
  have hK₂_nn : 0 ≤ K₂ := by positivity
  have hγ_14 : ∀ t ∈ Icc (0 : ℝ) T,
      (2 : ℝ) ^ 14 * K₇ *
        ∫ s in Ioo (0 : ℝ) t, Real.exp (-(γ * (t - s))) * (√(t - s))⁻¹ ≤ 1 / 2 := fun t ht ↦ by
    have h1 := (hγ_bd t ht).trans (min_le_left _ _)
    calc (2 : ℝ) ^ 14 * K₇ *
          ∫ s in Ioo (0 : ℝ) t, Real.exp (-(γ * (t - s))) * (√(t - s))⁻¹
        ≤ (2 : ℝ) ^ 14 * K₇ * (2 * ((2 : ℝ) ^ 14 * K₇ + 1))⁻¹ :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ ≤ ((2 : ℝ) ^ 14 * K₇ + 1) * (2 * ((2 : ℝ) ^ 14 * K₇ + 1))⁻¹ := by
          gcongr; linarith
      _ = 1 / 2 := by
          have hne : (2 : ℝ) ^ 14 * K₇ + 1 ≠ 0 := by positivity
          field_simp [hne]
  have hγ_2 : ∀ t ∈ Icc (0 : ℝ) T,
      K₂ * ∫ s in Ioo (0 : ℝ) t, Real.exp (-(γ * (t - s))) * (√(t - s))⁻¹ ≤ 1 / 2 := fun t ht ↦ by
    have h1 := (hγ_bd t ht).trans (min_le_right _ _)
    calc K₂ * ∫ s in Ioo (0 : ℝ) t, Real.exp (-(γ * (t - s))) * (√(t - s))⁻¹
        ≤ K₂ * (2 * (K₂ + 1))⁻¹ := mul_le_mul_of_nonneg_left h1 hK₂_nn
      _ ≤ (K₂ + 1) * (2 * (K₂ + 1))⁻¹ := by gcongr; linarith
      _ = 1 / 2 := by
          have hne : K₂ + 1 ≠ 0 := by positivity
          field_simp [hne]
  let M₀ : ℝ := (2 : ℝ) ^ 14 * C₁ ^ 14 + 1
  let B : ℝ := 2 * M₀
  have hB : 0 ≤ B := by positivity
  let B₁ : ℝ := B * Real.exp (γ * T)
  have hB₁ : 0 ≤ B₁ := by positivity
  -- Define the Picard state bundle carrying measurable, adapted, L¹⁴-bounded continuous paths
  let Good (Z : Ω → C(Icc (0 : ℝ) T, C(ℝ, ℝ))) : Prop :=
    Measurable Z ∧
    (∀ (t : Icc (0 : ℝ) T) (x : ℝ), ∃ Y, Measurable[ℱ t.val] Y ∧ (fun om ↦ Z om t x) =ᵐ[μ] Y) ∧
    (∀ (h0 : (0 : ℝ) ∈ Icc 0 T) (om : Ω) (x : ℝ), Z om ⟨0, h0⟩ x = z₀ x) ∧
    (∀ (t : Icc (0 : ℝ) T) (x : ℝ),
      MemLp (fun om ↦ Z om t x) ((2 * 7 : ℕ) : ℝ≥0∞) μ ∧
        ∫ om, (Z om t x) ^ (2 * 7) ∂μ ≤ B * Real.exp (γ * t.val) * Real.exp (a * |x|))
  have hstep : ∀ Z : Ω → C(Icc (0 : ℝ) T, C(ℝ, ℝ)), Good Z →
      ∃ Z' : Ω → C(Icc (0 : ℝ) T, C(ℝ, ℝ)), Good Z' ∧
        ∀ (t : Icc (0 : ℝ) T) (x : ℝ),
          IsLinePredictableWalshIntegrand μ ℱ T (lineSheMildIntegrand α lam Z t x) ∧
          (fun om ↦ Z' om t x) =ᵐ[μ]
            fun om ↦ P₀ t x + J (lineSheMildIntegrand α lam Z t x) om := by
    intro Z ⟨hZm, hZad, _, hZ14⟩
    have hZ14_unif : ∀ (s : Icc (0 : ℝ) T) (y : ℝ),
        MemLp (fun om ↦ Z om s y) ((2 * 7 : ℕ) : ℝ≥0∞) μ ∧
          ∫ om, (Z om s y) ^ (2 * 7) ∂μ ≤ B₁ * Real.exp (a * |y|) := fun s y ↦ by
      refine ⟨(hZ14 s y).1, (hZ14 s y).2.trans ?_⟩
      have hex : Real.exp (γ * s.val) ≤ Real.exp (γ * T) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left s.property.2 hγ)
      dsimp only [B₁]; gcongr
    have hmom : ∀ (t : Icc (0 : ℝ) T) (x : ℝ),
        IsLinePredictableWalshIntegrand μ ℱ T (lineSheMildIntegrand α lam Z t x) ∧
        MemLp (J (lineSheMildIntegrand α lam Z t x)) ((2 * 7 : ℕ) : ℝ≥0∞) μ ∧
        ∫ om, (J (lineSheMildIntegrand α lam Z t x) om) ^ (2 * 7) ∂μ ≤
          K₇ * B * Real.exp (γ * t.val) * Real.exp (a * |x|) *
            ∫ s in Ioo (0 : ℝ) t.val, Real.exp (-(γ * (t.val - s))) * (√(t.val - s))⁻¹ := fun t x ↦
      walsh_lineSheMild_moment_le hα hT hJ (m := 7) (by norm_num) hZm hZad hB hγ ha hZ14 t x
    let X : Icc (0 : ℝ) T → ℝ → Ω → ℝ := fun t x ↦
      (hmom t x).2.1.aestronglyMeasurable.mk (J (lineSheMildIntegrand α lam Z t x))
    have hX_meas : ∀ t x, Measurable (X t x) := fun t x ↦
      ((hmom t x).2.1.aestronglyMeasurable.stronglyMeasurable_mk).measurable
    have hX_ae : ∀ t x, X t x =ᵐ[μ] J (lineSheMildIntegrand α lam Z t x) := fun t x ↦
      (hmom t x).2.1.aestronglyMeasurable.ae_eq_mk.symm
    have hX_lp : ∀ t x, MemLp (X t x) ((2 * 7 : ℕ) : ℝ≥0∞) μ := fun t x ↦
      (hmom t x).2.1.ae_eq (hX_ae t x).symm
    have hX_inc : ∀ (k : ℤ) (t₁ t₂ : Icc (0 : ℝ) T) (x₁ x₂ : ℝ),
        x₁ ∈ Icc (k : ℝ) ((k : ℝ) + 1) → x₂ ∈ Icc (k : ℝ) ((k : ℝ) + 1) →
        ∫ om, (X t₁ x₁ om - X t₂ x₂ om) ^ (2 * 7) ∂μ ≤
          wholeLineIncBoxConst α lam T B₁ a k * (|t₁.val - t₂.val| + |x₁ - x₂|) ^ (3 : ℝ) :=
      fun k t₁ t₂ x₁ x₂ hx₁ hx₂ ↦ by
        have hcongr : ∫ om, (X t₁ x₁ om - X t₂ x₂ om) ^ (2 * 7) ∂μ =
            ∫ om, (J (lineSheMildIntegrand α lam Z t₁ x₁) om -
              J (lineSheMildIntegrand α lam Z t₂ x₂) om) ^ (2 * 7) ∂μ := by
          refine integral_congr_ae ?_
          filter_upwards [hX_ae t₁ x₁, hX_ae t₂ x₂] with om h1 h2; rw [h1, h2]
        rw [hcongr]
        exact walsh_lineSheMild_increment_le hα hT hJ hZm hZad hB₁ ha hZ14_unif k t₁ t₂ x₁ x₂
          hx₁ hx₂
    obtain ⟨I_raw, hI_raw_m, hI_raw_mod⟩ := exists_continuous_modification_Icc_real (μ := μ) hT
      (m := 7) (by norm_num) (q := 3) (by norm_num) (wholeLineIncBoxConst α lam T B₁ a)
      (fun k ↦ wholeLineIncBoxConst_nonneg hα hT hB₁ k) hX_meas hX_lp hX_inc
    have hI_raw_zero : ∀ x : ℝ, (fun om ↦ I_raw om ⟨0, ⟨le_rfl, hT.le⟩⟩ x) =ᵐ[μ] 0 := fun x ↦ by
      have h0 := lineSheMildIntegrand_zero_time hT.le α lam Z x
      refine (hI_raw_mod ⟨0, ⟨le_rfl, hT.le⟩⟩ x).trans ((hX_ae ⟨0, ⟨le_rfl, hT.le⟩⟩ x).trans ?_)
      have hpred0 : IsLinePredictableWalshIntegrand μ ℱ T (0 : ℝ × ℝ → Ω → ℝ) :=
        h0 ▸ (hmom ⟨0, ⟨le_rfl, hT.le⟩⟩ x).1
      rw [h0]
      simpa only [zero_smul] using hJ.map_smul (0 : ℝ) (0 : ℝ × ℝ → Ω → ℝ) hpred0
    obtain ⟨I_cont, hI_m, hI_ae, hI_zero⟩ :=
      exists_zero_at_zero_modification hT hI_raw_m hI_raw_zero
    let Z' : Ω → C(Icc (0 : ℝ) T, C(ℝ, ℝ)) := fun om ↦ P₀ + I_cont om
    have hZ'_ae : ∀ (t : Icc (0 : ℝ) T) (x : ℝ),
        (fun om ↦ Z' om t x) =ᵐ[μ] fun om ↦ P₀ t x + J (lineSheMildIntegrand α lam Z t x) om :=
      fun t x ↦ by
        filter_upwards [hI_ae, hI_raw_mod t x, hX_ae t x] with om h1 h2 h3
        change P₀ t x + I_cont om t x = P₀ t x + J (lineSheMildIntegrand α lam Z t x) om
        rw [h1, h2, h3]
    refine ⟨Z', ⟨(continuous_const.add continuous_id).measurable.comp hI_m, ?_, ?_, ?_⟩,
      fun t x ↦ ⟨(hmom t x).1, hZ'_ae t x⟩⟩
    · intro t x
      obtain ⟨Y, hYm, hYae⟩ := adapted_walsh_lineSheMildIntegrand hJ (hmom t x).1
      refine ⟨fun om ↦ P₀ t x + Y om, measurable_const.add hYm, ?_⟩
      filter_upwards [hZ'_ae t x, hYae] with om h1 h2; rw [h1, h2]
    · intro h0 om x
      change P₀ ⟨0, h0⟩ x + I_cont om ⟨0, h0⟩ x = z₀ x
      rw [hI_zero h0 om x, add_zero]
      exact lineHeatPropagatorPath_zero hα hz₀_sub h0 x
    · intro t x
      have hmem : MemLp (fun om ↦ Z' om t x) ((2 * 7 : ℕ) : ℝ≥0∞) μ :=
        ((memLp_const (P₀ t x)).add (hmom t x).2.1).ae_eq (hZ'_ae t x).symm
      refine ⟨hmem, ?_⟩
      have hcongr : ∫ om, (Z' om t x) ^ (2 * 7) ∂μ =
          ∫ om, (P₀ t x + J (lineSheMildIntegrand α lam Z t x) om) ^ (2 * 7) ∂μ :=
        integral_congr_ae ((hZ'_ae t x).mono fun om hom ↦ by dsimp only at hom ⊢; rw [hom])
      rw [hcongr]
      have hi1 := integrable_pow_even_of_memLp (m := 7) (by norm_num)
        ((memLp_const (P₀ t x)).add (hmom t x).2.1)
      have hi2 := integrable_pow_even_of_memLp (m := 7) (by norm_num) (hmom t x).2.1
      have htri := integral_mono hi1
        (((integrable_const ((P₀ t x) ^ 14)).add hi2).const_mul ((2 : ℝ) ^ 14))
        (fun om ↦ pow_even_add_le 7 (P₀ t x) (J (lineSheMildIntegrand α lam Z t x) om))
      dsimp only [Pi.add_apply] at htri
      rw [MeasureTheory.integral_const_mul, integral_add (integrable_const _) hi2, integral_const,
        probReal_univ, smul_eq_mul, one_mul] at htri
      have hterm1 : (2 : ℝ) ^ 14 * (P₀ t x) ^ 14 ≤
          M₀ * Real.exp (γ * t.val) * Real.exp (a * |x|) := by
        have hex1 : 1 ≤ Real.exp (γ * t.val) := Real.one_le_exp (mul_nonneg hγ t.property.1)
        have h1 : (2 : ℝ) ^ 14 * (P₀ t x) ^ 14 ≤ M₀ * Real.exp (a * |x|) := by
          calc (2 : ℝ) ^ 14 * (P₀ t x) ^ 14
              ≤ (2 : ℝ) ^ 14 * (C₁ ^ 14 * Real.exp (a * |x|)) :=
                mul_le_mul_of_nonneg_left (hP₀_14 t x) (by positivity)
            _ = ((2 : ℝ) ^ 14 * C₁ ^ 14) * Real.exp (a * |x|) := by ring
            _ ≤ M₀ * Real.exp (a * |x|) := by dsimp only [M₀]; gcongr; linarith
        calc (2 : ℝ) ^ 14 * (P₀ t x) ^ 14
            ≤ M₀ * Real.exp (a * |x|) := h1
          _ ≤ M₀ * Real.exp (γ * t.val) * Real.exp (a * |x|) := by
              have hnn : 0 ≤ M₀ * Real.exp (a * |x|) := by positivity
              nlinarith
      have hterm2 : (2 : ℝ) ^ 14 * ∫ om, (J (lineSheMildIntegrand α lam Z t x) om) ^ 14 ∂μ ≤
          (1 / 2 : ℝ) * B * Real.exp (γ * t.val) * Real.exp (a * |x|) := by
        calc (2 : ℝ) ^ 14 * ∫ om, (J (lineSheMildIntegrand α lam Z t x) om) ^ 14 ∂μ
            ≤ (2 : ℝ) ^ 14 * (K₇ * B * Real.exp (γ * t.val) * Real.exp (a * |x|) *
                ∫ s in Ioo (0 : ℝ) t.val, Real.exp (-(γ * (t.val - s))) * (√(t.val - s))⁻¹) :=
              mul_le_mul_of_nonneg_left (hmom t x).2.2 (by positivity)
          _ = ((2 : ℝ) ^ 14 * K₇ *
                ∫ s in Ioo (0 : ℝ) t.val, Real.exp (-(γ * (t.val - s))) * (√(t.val - s))⁻¹) *
                (B * Real.exp (γ * t.val) * Real.exp (a * |x|)) := by ring
          _ ≤ (1 / 2 : ℝ) * (B * Real.exp (γ * t.val) * Real.exp (a * |x|)) :=
              mul_le_mul_of_nonneg_right (hγ_14 t.val t.property) (by positivity)
          _ = (1 / 2 : ℝ) * B * Real.exp (γ * t.val) * Real.exp (a * |x|) := by ring
      calc ∫ om, (P₀ t x + J (lineSheMildIntegrand α lam Z t x) om) ^ (2 * 7) ∂μ
          ≤ (2 : ℝ) ^ 14 * (P₀ t x) ^ 14 +
              (2 : ℝ) ^ 14 * ∫ om, (J (lineSheMildIntegrand α lam Z t x) om) ^ 14 ∂μ := by
            simpa only [mul_add] using htri
        _ ≤ M₀ * Real.exp (γ * t.val) * Real.exp (a * |x|) +
              (1 / 2 : ℝ) * B * Real.exp (γ * t.val) * Real.exp (a * |x|) :=
            add_le_add hterm1 hterm2
        _ = B * Real.exp (γ * t.val) * Real.exp (a * |x|) := by dsimp only [B]; ring
  -- Construct Picard iterate sequence by recursion using Classical.choose
  have hZ0_good : Good (fun _ : Ω ↦ P₀) := by
    refine ⟨measurable_const, fun t x ↦ ⟨fun _ ↦ P₀ t x, measurable_const, EventuallyEq.rfl⟩,
      fun h0 _ x ↦ lineHeatPropagatorPath_zero hα hz₀_sub h0 x, fun t x ↦ ⟨memLp_const _, ?_⟩⟩
    rw [integral_const, probReal_univ, smul_eq_mul, one_mul]
    have hex1 : 1 ≤ Real.exp (γ * t.val) := Real.one_le_exp (mul_nonneg hγ t.property.1)
    have hC_le : C₁ ^ 14 ≤ B := by
      dsimp only [B, M₀]
      have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ 14 := by norm_num
      nlinarith [pow_nonneg hC₁ 14]
    calc (P₀ t x) ^ 14 ≤ C₁ ^ 14 * Real.exp (a * |x|) := hP₀_14 t x
      _ ≤ B * Real.exp (a * |x|) := by gcongr
      _ ≤ B * Real.exp (γ * t.val) * Real.exp (a * |x|) := by
          have hnn : 0 ≤ B * Real.exp (a * |x|) := by positivity
          nlinarith
  let picardPair : ℕ → {Z : Ω → C(Icc (0 : ℝ) T, C(ℝ, ℝ)) // Good Z} :=
    Nat.rec ⟨fun _ ↦ P₀, hZ0_good⟩ fun _ prev ↦
      ⟨Classical.choose (hstep prev.val prev.property), (Classical.choose_spec
          (hstep prev.val prev.property)).1⟩
  let Zn : ℕ → Ω → C(Icc (0 : ℝ) T, C(ℝ, ℝ)) := fun n ↦ (picardPair n).val
  have hZn_good : ∀ n, Good (Zn n) := fun n ↦ (picardPair n).property
  have hZn_step : ∀ (n : ℕ) (t : Icc (0 : ℝ) T) (x : ℝ),
      IsLinePredictableWalshIntegrand μ ℱ T (lineSheMildIntegrand α lam (Zn n) t x) ∧
      (fun om ↦ Zn (n + 1) om t x) =ᵐ[μ]
        fun om ↦ P₀ t x + J (lineSheMildIntegrand α lam (Zn n) t x) om := fun n t x ↦
    (Classical.choose_spec (hstep (picardPair n).val (picardPair n).property)).2 t x
  -- Geometric L² contraction between consecutive Picard iterates
  let D₀ : ℝ := 8 * (B₁ ^ ((1 : ℝ) / 7) + 1)
  have hD₀ : 0 ≤ D₀ := by positivity
  have hZn_2 : ∀ (n : ℕ) (t : Icc (0 : ℝ) T) (x : ℝ),
      MemLp (fun om ↦ Zn n om t x) 2 μ := fun n t x ↦
    memLp_two_of_memLp_even (m := 7) (by norm_num) ((hZn_good n).2.2.2 t x).1
  have hdiff_ge : ∀ (n : ℕ) (t : Icc (0 : ℝ) T) (x : ℝ),
      ∫ om, (Zn (n + 1) om t x - Zn n om t x) ^ 2 ∂μ ≤
        (1 / 2 : ℝ) ^ n * D₀ * Real.exp (γ * t.val) * Real.exp (a * |x|) := by
    intro n
    induction n with
    | zero =>
      intro t x
      have hpt : ∀ om, (Zn 1 om t x - Zn 0 om t x) ^ 2 ≤
          2 * (Zn 1 om t x) ^ 2 + 2 * (Zn 0 om t x) ^ 2 := fun om ↦ by
        nlinarith [sq_nonneg (Zn 1 om t x + Zn 0 om t x)]
      have hmono := integral_mono ((hZn_2 1 t x).sub (hZn_2 0 t x)).integrable_sq
        (((hZn_2 1 t x).integrable_sq.const_mul 2).add ((hZn_2 0 t x).integrable_sq.const_mul 2))
        hpt
      dsimp only [Pi.add_apply, Pi.sub_apply] at hmono
      rw [integral_add ((hZn_2 1 t x).integrable_sq.const_mul 2)
        ((hZn_2 0 t x).integrable_sq.const_mul 2),
        MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul] at hmono
      have hsq_k : ∀ k : ℕ, ∫ om, (Zn k om t x) ^ 2 ∂μ ≤
          2 * (B₁ ^ ((1 : ℝ) / 7) + 1) * Real.exp (a * |x|) := fun k ↦ by
        have h14 := (hZn_good k).2.2.2 t x
        have h2 := integral_sq_le_two_mul_rpow_pow_even (m := 7) (by norm_num) h14.1
        have hex : Real.exp (γ * t.val) ≤ Real.exp (γ * T) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left t.property.2 hγ)
        have hprod : ∫ om, (Zn k om t x) ^ 14 ∂μ ≤ B₁ * Real.exp (a * |x|) :=
          h14.2.trans (by dsimp only [B₁]; gcongr)
        have hr : (Real.exp (a * |x|)) ^ ((1 : ℝ) / 7) ≤ Real.exp (a * |x|) := by
          rw [← Real.exp_mul]
          refine Real.exp_le_exp.mpr ?_
          nlinarith [mul_nonneg ha (abs_nonneg x)]
        have hpow : (∫ om, (Zn k om t x) ^ 14 ∂μ) ^ ((1 : ℝ) / 7) ≤
            B₁ ^ ((1 : ℝ) / 7) * Real.exp (a * |x|) := by
          calc (∫ om, (Zn k om t x) ^ 14 ∂μ) ^ ((1 : ℝ) / 7)
              ≤ (B₁ * Real.exp (a * |x|)) ^ ((1 : ℝ) / 7) :=
                Real.rpow_le_rpow (integral_nonneg fun _ ↦ (even_two_mul 7).pow_nonneg _)
                  hprod (by norm_num)
            _ = B₁ ^ ((1 : ℝ) / 7) * (Real.exp (a * |x|)) ^ ((1 : ℝ) / 7) :=
                Real.mul_rpow hB₁ (Real.exp_pos _).le
            _ ≤ B₁ ^ ((1 : ℝ) / 7) * Real.exp (a * |x|) :=
                mul_le_mul_of_nonneg_left hr (Real.rpow_nonneg hB₁ _)
        calc ∫ om, (Zn k om t x) ^ 2 ∂μ
            ≤ 2 * (B₁ ^ ((1 : ℝ) / 7) * Real.exp (a * |x|)) :=
              h2.trans (mul_le_mul_of_nonneg_left hpow zero_le_two)
          _ ≤ 2 * (B₁ ^ ((1 : ℝ) / 7) + 1) * Real.exp (a * |x|) := by
              nlinarith [Real.exp_pos (a * |x|)]
      have hex1 : 1 ≤ Real.exp (γ * t.val) := Real.one_le_exp (mul_nonneg hγ t.property.1)
      have h1 := hsq_k 1
      have h0 := hsq_k 0
      rw [pow_zero, one_mul]
      calc ∫ om, (Zn 1 om t x - Zn 0 om t x) ^ 2 ∂μ
          ≤ 2 * (2 * (B₁ ^ ((1 : ℝ) / 7) + 1) * Real.exp (a * |x|)) +
              2 * (2 * (B₁ ^ ((1 : ℝ) / 7) + 1) * Real.exp (a * |x|)) := by linarith
        _ = D₀ * Real.exp (a * |x|) := by dsimp only [D₀]; ring
        _ ≤ D₀ * Real.exp (γ * t.val) * Real.exp (a * |x|) := by
            have hnn : 0 ≤ D₀ * Real.exp (a * |x|) := by positivity
            nlinarith
    | succ n ih =>
      intro t x
      have hcongr : ∫ om, (Zn (n + 2) om t x - Zn (n + 1) om t x) ^ 2 ∂μ =
          ∫ om, (J (lineSheMildIntegrand α lam (Zn (n + 1)) t x) om -
            J (lineSheMildIntegrand α lam (Zn n) t x) om) ^ 2 ∂μ := by
        refine integral_congr_ae ?_
        filter_upwards [(hZn_step (n + 1) t x).2, (hZn_step n t x).2] with om h1 h2
        rw [h1, h2]; ring
      rw [hcongr]
      have hbd := walsh_lineSheMild_diff_L2_le hα hT hJ (hZn_good (n + 1)).1 (hZn_good n).1
        (fun s y ↦ (hZn_step (n + 1) s y).1) (fun s y ↦ (hZn_step n s y).1)
        (by positivity : 0 ≤ (1 / 2 : ℝ) ^ n * D₀) hγ ha
        (fun s y ↦ ⟨(hZn_2 (n + 1) s y).sub (hZn_2 n s y), ih s y⟩) t x
      calc ∫ om, (J (lineSheMildIntegrand α lam (Zn (n + 1)) t x) om -
            J (lineSheMildIntegrand α lam (Zn n) t x) om) ^ 2 ∂μ
          ≤ (K₂ * ∫ s in Ioo (0 : ℝ) t.val, Real.exp (-(γ * (t.val - s))) * (√(t.val - s))⁻¹) *
              ((1 / 2 : ℝ) ^ n * D₀ * Real.exp (γ * t.val) * Real.exp (a * |x|)) := by
            refine hbd.trans (le_of_eq ?_); dsimp only [K₂]; ring
        _ ≤ (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ n * D₀ * Real.exp (γ * t.val) * Real.exp (a * |x|)) :=
            mul_le_mul_of_nonneg_right (hγ_2 t.val t.property) (by positivity)
        _ = (1 / 2 : ℝ) ^ (n + 1) * D₀ * Real.exp (γ * t.val) * Real.exp (a * |x|) := by
            rw [pow_succ]; ring
  -- Pointwise L² Cauchy limit uLim t x : Lp ℝ 2 μ
  let uSeq : Icc (0 : ℝ) T → ℝ → ℕ → Lp ℝ 2 μ := fun t x n ↦
    (hZn_2 n t x).toLp (fun om ↦ Zn n om t x)
  have hu_step : ∀ (t : Icc (0 : ℝ) T) (x : ℝ) (n : ℕ),
      dist (uSeq t x n) (uSeq t x (n + 1)) ≤
        √(D₀ * Real.exp (γ * T) * Real.exp (a * |x|)) * (1 / √2) ^ n := fun t x n ↦ by
    rw [dist_comm, dist_eq_norm]
    have hnsq : ‖uSeq t x (n + 1) - uSeq t x n‖ ^ 2 =
        ∫ om, (Zn (n + 1) om t x - Zn n om t x) ^ 2 ∂μ := by
      rw [lp_norm_sq_eq_integral_sq]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub (uSeq t x (n + 1)) (uSeq t x n),
        (hZn_2 (n + 1) t x).coeFn_toLp, (hZn_2 n t x).coeFn_toLp] with om hs h1 h2
      rw [hs, Pi.sub_apply, h1, h2]
    have hrhs_sq : (√(D₀ * Real.exp (γ * T) * Real.exp (a * |x|)) * (1 / √2) ^ n) ^ 2 =
        (1 / 2 : ℝ) ^ n * D₀ * Real.exp (γ * T) * Real.exp (a * |x|) := by
      rw [mul_pow, Real.sq_sqrt (by positivity), ← pow_mul, mul_comm n 2, pow_mul, div_pow,
        one_pow, Real.sq_sqrt (by norm_num)]; ring
    have hex : Real.exp (γ * t.val) ≤ Real.exp (γ * T) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left t.property.2 hγ)
    have hle : ‖uSeq t x (n + 1) - uSeq t x n‖ ^ 2 ≤
        (√(D₀ * Real.exp (γ * T) * Real.exp (a * |x|)) * (1 / √2) ^ n) ^ 2 := by
      rw [hnsq, hrhs_sq]
      exact (hdiff_ge n t x).trans (by gcongr)
    exact le_of_sq_le_sq hle (by positivity)
  have h1sqrt2 : (1 : ℝ) / √2 < 1 := by
    rw [div_lt_one (Real.sqrt_pos.mpr (by norm_num))]
    exact (Real.sqrt_lt_sqrt (by norm_num) (by norm_num : (1 : ℝ) < 2)).trans_eq' Real.sqrt_one
  have hu_cauchy : ∀ (t : Icc (0 : ℝ) T) (x : ℝ), CauchySeq (uSeq t x) := fun t x ↦
    cauchySeq_of_le_geometric (1 / √2) (√(D₀ * Real.exp (γ * T) * Real.exp (a * |x|)))
      h1sqrt2 (hu_step t x)
  have hu_lim_ex : ∀ (t : Icc (0 : ℝ) T) (x : ℝ), ∃ u : Lp ℝ 2 μ,
      Tendsto (uSeq t x) atTop (𝓝 u) := fun t x ↦ cauchySeq_tendsto_of_complete (hu_cauchy t x)
  choose uLim huLim_tend using hu_lim_ex
  -- Tail L² error bound ‖uSeq t x n - uLim t x‖ ≤ C * (1 / √2)^n
  let C_tail : ℝ := √(D₀ * Real.exp (γ * T)) / (1 - 1 / √2)
  have hC_tail : 0 ≤ C_tail := div_nonneg (Real.sqrt_nonneg _) (sub_nonneg.mpr h1sqrt2.le)
  have hu_tail : ∀ (t : Icc (0 : ℝ) T) (x : ℝ) (n : ℕ),
      dist (uSeq t x n) (uLim t x) ≤ C_tail * Real.exp ((a / 2) * |x|) * (1 / √2) ^ n :=
    fun t x n ↦ by
      have hge := dist_le_of_le_geometric_of_tendsto (1 / √2)
        (√(D₀ * Real.exp (γ * T) * Real.exp (a * |x|))) h1sqrt2 (hu_step t x) (huLim_tend t x) n
      refine hge.trans (le_of_eq ?_)
      have hex_sq : √(Real.exp (a * |x|)) = Real.exp ((a / 2) * |x|) := by
        rw [show a * |x| = ((2 : ℕ) : ℝ) * ((a / 2) * |x|) by push_cast; ring, exp_natCast_mul,
          Real.sqrt_sq (Real.exp_pos _).le]
      rw [Real.sqrt_mul (by positivity), hex_sq]
      dsimp only [C_tail]; ring
  -- Measurable pointwise limit representative I_raw = uLim - P₀
  let X_raw : Icc (0 : ℝ) T → ℝ → Ω → ℝ := fun t x ↦
    (Lp.aestronglyMeasurable (uLim t x)).mk (uLim t x)
  let I_raw : Icc (0 : ℝ) T → ℝ → Ω → ℝ := fun t x om ↦ X_raw t x om - P₀ t x
  have hX_raw_ae : ∀ t x, X_raw t x =ᵐ[μ] (uLim t x : Ω → ℝ) := fun t x ↦
    (Lp.aestronglyMeasurable (uLim t x)).ae_eq_mk.symm
  have hX_raw_lp2 : ∀ t x, MemLp (X_raw t x) 2 μ := fun t x ↦
    (Lp.memLp (uLim t x)).ae_eq (hX_raw_ae t x).symm
  have hI_raw_meas : ∀ t x, Measurable (I_raw t x) := fun t x ↦
    ((Lp.aestronglyMeasurable (uLim t x)).stronglyMeasurable_mk).measurable.sub measurable_const
  have hI_raw_lp2 : ∀ t x, MemLp (I_raw t x) 2 μ := fun t x ↦
    (hX_raw_lp2 t x).sub (memLp_const _)
  -- Lift uniform L¹⁴ bound and 2D increment bound to X_raw and I_raw via Fatou
  have hX_raw_14 : ∀ (t : Icc (0 : ℝ) T) (x : ℝ),
      MemLp (X_raw t x) ((2 * 7 : ℕ) : ℝ≥0∞) μ ∧
        ∫ om, (X_raw t x om) ^ (2 * 7) ∂μ ≤ B₁ * Real.exp (a * |x|) := fun t x ↦ by
    have hto : (hX_raw_lp2 t x).toLp (X_raw t x) = uLim t x :=
      Lp.ext ((hX_raw_lp2 t x).coeFn_toLp.trans (hX_raw_ae t x))
    refine memLp_pow_even_of_tendsto_L2 (m := 7) (by norm_num) (by positivity)
      (fun n ↦ hZn_2 n t x) (hX_raw_lp2 t x) (hto ▸ huLim_tend t x) (fun n ↦ ?_)
    have h14 := (hZn_good n).2.2.2 t x
    refine ⟨h14.1, h14.2.trans ?_⟩
    have hex : Real.exp (γ * t.val) ≤ Real.exp (γ * T) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left t.property.2 hγ)
    dsimp only [B₁]; gcongr
  have hI_raw_14 : ∀ (t : Icc (0 : ℝ) T) (x : ℝ), MemLp (I_raw t x) ((2 * 7 : ℕ) : ℝ≥0∞) μ :=
    fun t x ↦ (hX_raw_14 t x).1.sub (memLp_const _)
  have hI_raw_inc : ∀ (k : ℤ) (t₁ t₂ : Icc (0 : ℝ) T) (x₁ x₂ : ℝ),
      x₁ ∈ Icc (k : ℝ) ((k : ℝ) + 1) → x₂ ∈ Icc (k : ℝ) ((k : ℝ) + 1) →
      ∫ om, (I_raw t₁ x₁ om - I_raw t₂ x₂ om) ^ (2 * 7) ∂μ ≤
        wholeLineIncBoxConst α lam T B₁ a k * (|t₁.val - t₂.val| + |x₁ - x₂|) ^ (3 : ℝ) :=
    fun k t₁ t₂ x₁ x₂ hx₁ hx₂ ↦ by
      let fSeq : ℕ → Ω → ℝ := fun n om ↦
        (Zn (n + 1) om t₁ x₁ - P₀ t₁ x₁) - (Zn (n + 1) om t₂ x₂ - P₀ t₂ x₂)
      let fLim : Ω → ℝ := fun om ↦ I_raw t₁ x₁ om - I_raw t₂ x₂ om
      have hfSeq_lp : ∀ n, MemLp (fSeq n) 2 μ := fun n ↦
        ((hZn_2 (n + 1) t₁ x₁).sub (memLp_const _)).sub
          ((hZn_2 (n + 1) t₂ x₂).sub (memLp_const _))
      have hfLim_lp : MemLp fLim 2 μ := (hI_raw_lp2 t₁ x₁).sub (hI_raw_lp2 t₂ x₂)
      have hto_seq : ∀ n, (hfSeq_lp n).toLp (fSeq n) =
          (uSeq t₁ x₁ (n + 1) - (memLp_const (P₀ t₁ x₁)).toLp _) -
            (uSeq t₂ x₂ (n + 1) - (memLp_const (P₀ t₂ x₂)).toLp _) := fun n ↦ by
        refine Lp.ext ?_
        filter_upwards [(hfSeq_lp n).coeFn_toLp,
          Lp.coeFn_sub (uSeq t₁ x₁ (n + 1) - (memLp_const (P₀ t₁ x₁)).toLp _)
            (uSeq t₂ x₂ (n + 1) - (memLp_const (P₀ t₂ x₂)).toLp _),
          Lp.coeFn_sub (uSeq t₁ x₁ (n + 1)) ((memLp_const (P₀ t₁ x₁)).toLp _),
          Lp.coeFn_sub (uSeq t₂ x₂ (n + 1)) ((memLp_const (P₀ t₂ x₂)).toLp _),
          (hZn_2 (n + 1) t₁ x₁).coeFn_toLp, (hZn_2 (n + 1) t₂ x₂).coeFn_toLp,
          (memLp_const (P₀ t₁ x₁) (μ := μ) (p := 2)).coeFn_toLp,
          (memLp_const (P₀ t₂ x₂) (μ := μ) (p := 2)).coeFn_toLp]
          with om h0 hsub hs1 hs2 h1 h2 hc1 hc2
        rw [h0, hsub, Pi.sub_apply, hs1, hs2, Pi.sub_apply, Pi.sub_apply, h1, h2, hc1, hc2]
      have hto_lim : hfLim_lp.toLp fLim =
          (uLim t₁ x₁ - (memLp_const (P₀ t₁ x₁)).toLp _) -
            (uLim t₂ x₂ - (memLp_const (P₀ t₂ x₂)).toLp _) := by
        refine Lp.ext ?_
        filter_upwards [hfLim_lp.coeFn_toLp,
          Lp.coeFn_sub (uLim t₁ x₁ - (memLp_const (P₀ t₁ x₁)).toLp _)
            (uLim t₂ x₂ - (memLp_const (P₀ t₂ x₂)).toLp _),
          Lp.coeFn_sub (uLim t₁ x₁) ((memLp_const (P₀ t₁ x₁)).toLp _),
          Lp.coeFn_sub (uLim t₂ x₂) ((memLp_const (P₀ t₂ x₂)).toLp _),
          hX_raw_ae t₁ x₁, hX_raw_ae t₂ x₂,
          (memLp_const (P₀ t₁ x₁) (μ := μ) (p := 2)).coeFn_toLp,
          (memLp_const (P₀ t₂ x₂) (μ := μ) (p := 2)).coeFn_toLp]
          with om h0 hsub hs1 hs2 h1 h2 hc1 hc2
        rw [h0, hsub, Pi.sub_apply, hs1, hs2, Pi.sub_apply, Pi.sub_apply, hc1, hc2]
        dsimp only [fLim, I_raw]; rw [h1, h2]
      have htend_f : Tendsto (fun n ↦ (hfSeq_lp n).toLp (fSeq n)) atTop
          (𝓝 (hfLim_lp.toLp fLim)) := by
        simp_rw [hto_seq, hto_lim]
        exact (((huLim_tend t₁ x₁).comp (tendsto_add_atTop_nat 1)).sub tendsto_const_nhds).sub
          (((huLim_tend t₂ x₂).comp (tendsto_add_atTop_nat 1)).sub tendsto_const_nhds)
      refine (memLp_pow_even_of_tendsto_L2 (m := 7) (by norm_num)
        (mul_nonneg (wholeLineIncBoxConst_nonneg hα hT hB₁ k)
          (Real.rpow_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _)) _))
        hfSeq_lp hfLim_lp htend_f fun n ↦ ?_).2
      have h14_n : MemLp (fSeq n) ((2 * 7 : ℕ) : ℝ≥0∞) μ :=
        (((hZn_good (n + 1)).2.2.2 t₁ x₁).1.sub (memLp_const _)).sub
          (((hZn_good (n + 1)).2.2.2 t₂ x₂).1.sub (memLp_const _))
      refine ⟨h14_n, ?_⟩
      have hcongr : ∫ om, (fSeq n om) ^ (2 * 7) ∂μ =
          ∫ om, (J (lineSheMildIntegrand α lam (Zn n) t₁ x₁) om -
            J (lineSheMildIntegrand α lam (Zn n) t₂ x₂) om) ^ (2 * 7) ∂μ := by
        refine integral_congr_ae ?_
        filter_upwards [(hZn_step n t₁ x₁).2, (hZn_step n t₂ x₂).2] with om h1 h2
        dsimp only [fSeq]; rw [h1, h2]; ring
      rw [hcongr]
      have hZn_unif : ∀ (s : Icc (0 : ℝ) T) (y : ℝ),
          MemLp (fun om ↦ Zn n om s y) ((2 * 7 : ℕ) : ℝ≥0∞) μ ∧
            ∫ om, (Zn n om s y) ^ (2 * 7) ∂μ ≤ B₁ * Real.exp (a * |y|) := fun s y ↦ by
        refine ⟨((hZn_good n).2.2.2 s y).1, ((hZn_good n).2.2.2 s y).2.trans ?_⟩
        have hex : Real.exp (γ * s.val) ≤ Real.exp (γ * T) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left s.property.2 hγ)
        dsimp only [B₁]; gcongr
      exact walsh_lineSheMild_increment_le hα hT hJ (hZn_good n).1 (hZn_good n).2.1 hB₁ ha
        hZn_unif k t₁ t₂ x₁ x₂ hx₁ hx₂
  -- Obtain continuous modification of I_raw, enforce I(0, ·) = 0 everywhere, set Z = P₀ + I
  obtain ⟨I_mod, hI_mod_m, hI_mod_ae⟩ := exists_continuous_modification_Icc_real (μ := μ) hT
    (m := 7) (by norm_num) (q := 3) (by norm_num) (wholeLineIncBoxConst α lam T B₁ a)
    (fun k ↦ wholeLineIncBoxConst_nonneg hα hT hB₁ k) hI_raw_meas hI_raw_14 hI_raw_inc
  have hI_mod_zero : ∀ x : ℝ, (fun om ↦ I_mod om ⟨0, ⟨le_rfl, hT.le⟩⟩ x) =ᵐ[μ] 0 := fun x ↦ by
    let t0 : Icc (0 : ℝ) T := ⟨0, ⟨le_rfl, hT.le⟩⟩
    have hconst : ∀ n, uSeq t0 x n = (memLp_const (z₀ x)).toLp _ := fun n ↦ by
      refine Lp.ext ?_
      filter_upwards [(hZn_2 n t0 x).coeFn_toLp,
        (memLp_const (z₀ x) (μ := μ) (p := 2)).coeFn_toLp] with om h1 h2
      rw [h1, h2]; exact (hZn_good n).2.2.1 ⟨le_rfl, hT.le⟩ om x
    have hu0 : uLim t0 x = (memLp_const (z₀ x)).toLp _ :=
      tendsto_nhds_unique (huLim_tend t0 x)
        ((tendsto_const_nhds (x := (memLp_const (z₀ x) (μ := μ) (p := 2)).toLp _)).congr
          fun n ↦ (hconst n).symm)
    filter_upwards [hI_mod_ae t0 x, hX_raw_ae t0 x,
      (memLp_const (z₀ x) (μ := μ) (p := 2)).coeFn_toLp] with om h1 h2 h3
    rw [h1]; dsimp only [I_raw]; rw [h2, hu0, h3]
    change z₀ x - P₀ t0 x = 0
    rw [lineHeatPropagatorPath_zero hα hz₀_sub ⟨le_rfl, hT.le⟩ x, sub_self]
  obtain ⟨I_cont, hI_m, hI_ae, hI_zero⟩ := exists_zero_at_zero_modification hT hI_mod_m hI_mod_zero
  let Z : Ω → C(Icc (0 : ℝ) T, C(ℝ, ℝ)) := fun om ↦ P₀ + I_cont om
  have hZ_meas : Measurable Z := (continuous_const.add continuous_id).measurable.comp hI_m
  have hZ_ae_X : ∀ (t : Icc (0 : ℝ) T) (x : ℝ), (fun om ↦ Z om t x) =ᵐ[μ] X_raw t x := fun t x ↦ by
    filter_upwards [hI_ae, hI_mod_ae t x] with om h1 h2
    change P₀ t x + I_cont om t x = X_raw t x om
    rw [h1, h2]; dsimp only [I_raw]; ring
  have hZ_ae_u : ∀ (t : Icc (0 : ℝ) T) (x : ℝ), (fun om ↦ Z om t x) =ᵐ[μ] (uLim t x : Ω → ℝ) :=
    fun t x ↦ (hZ_ae_X t x).trans (hX_raw_ae t x)
  have hZ_14 : ∀ (t : Icc (0 : ℝ) T) (x : ℝ),
      MemLp (fun om ↦ Z om t x) ((2 * 7 : ℕ) : ℝ≥0∞) μ ∧
        ∫ om, (Z om t x) ^ (2 * 7) ∂μ ≤ B₁ * Real.exp (a * |x|) := fun t x ↦ by
    refine ⟨(hX_raw_14 t x).1.ae_eq (hZ_ae_X t x).symm, ?_⟩
    have heq : ∫ om, (Z om t x) ^ (2 * 7) ∂μ = ∫ om, (X_raw t x om) ^ (2 * 7) ∂μ :=
      integral_congr_ae ((hZ_ae_X t x).mono fun om hom ↦ by dsimp only at hom ⊢; rw [hom])
    rw [heq]; exact (hX_raw_14 t x).2
  have hZ_2 : ∀ (t : Icc (0 : ℝ) T) (x : ℝ), MemLp (fun om ↦ Z om t x) 2 μ := fun t x ↦
    memLp_two_of_memLp_even (m := 7) (by norm_num) (hZ_14 t x).1
  have hZ_ad : ∀ (t : Icc (0 : ℝ) T) (x : ℝ),
      ∃ Y, Measurable[ℱ t.val] Y ∧ (fun om ↦ Z om t x) =ᵐ[μ] Y := fun t x ↦ by
    have hcl : IsClosed {v : Lp ℝ 2 μ | ∃ Y, Measurable[ℱ t.val] Y ∧ (v : Ω → ℝ) =ᵐ[μ] Y} :=
      isClosed_aeMeasurable_Lp (m := ℱ t.val) (p := 2)
    have hmem_n : ∀ n, uSeq t x n ∈
        {v : Lp ℝ 2 μ | ∃ Y, Measurable[ℱ t.val] Y ∧ (v : Ω → ℝ) =ᵐ[μ] Y} := fun n ↦ by
      obtain ⟨Y, hYm, hYae⟩ := (hZn_good n).2.1 t x
      exact ⟨Y, hYm, (hZn_2 n t x).coeFn_toLp.trans hYae⟩
    obtain ⟨Y, hYm, hYae⟩ := hcl.mem_of_tendsto (huLim_tend t x) (Eventually.of_forall hmem_n)
    exact ⟨Y, hYm, (hZ_ae_u t x).trans hYae⟩
  have hZ_growth : HasExpGrowthBound μ T Z := by
    refine ⟨2 * (B₁ ^ ((1 : ℝ) / 7) + 1), by positivity, a, ha, fun t x ↦ ⟨hZ_2 t x, ?_⟩⟩
    have h2 := integral_sq_le_two_mul_rpow_pow_even (m := 7) (by norm_num) (hZ_14 t x).1
    have hr : (Real.exp (a * |x|)) ^ ((1 : ℝ) / 7) ≤ Real.exp (a * |x|) := by
      rw [← Real.exp_mul]
      refine Real.exp_le_exp.mpr ?_
      nlinarith [mul_nonneg ha (abs_nonneg x)]
    have hpow : (∫ om, (Z om t x) ^ 14 ∂μ) ^ ((1 : ℝ) / 7) ≤
        B₁ ^ ((1 : ℝ) / 7) * Real.exp (a * |x|) := by
      calc (∫ om, (Z om t x) ^ 14 ∂μ) ^ ((1 : ℝ) / 7)
          ≤ (B₁ * Real.exp (a * |x|)) ^ ((1 : ℝ) / 7) :=
            Real.rpow_le_rpow (integral_nonneg fun _ ↦ (even_two_mul 7).pow_nonneg _) (hZ_14 t x).2
              (by norm_num)
        _ = B₁ ^ ((1 : ℝ) / 7) * (Real.exp (a * |x|)) ^ ((1 : ℝ) / 7) :=
            Real.mul_rpow hB₁ (Real.exp_pos _).le
        _ ≤ B₁ ^ ((1 : ℝ) / 7) * Real.exp (a * |x|) :=
            mul_le_mul_of_nonneg_left hr (Real.rpow_nonneg hB₁ _)
    calc ∫ om, (Z om t x) ^ 2 ∂μ
        ≤ 2 * (B₁ ^ ((1 : ℝ) / 7) * Real.exp (a * |x|)) :=
          h2.trans (mul_le_mul_of_nonneg_left hpow zero_le_two)
      _ ≤ 2 * (B₁ ^ ((1 : ℝ) / 7) + 1) * Real.exp (a * |x|) := by
          nlinarith [Real.exp_pos (a * |x|)]
  have hZ_init : ∀ (h0 : (0 : ℝ) ∈ Icc 0 T) (om : Ω) (x : ℝ), Z om ⟨0, h0⟩ x = z₀ x :=
    fun h0 om x ↦ by
      change P₀ ⟨0, h0⟩ x + I_cont om ⟨0, h0⟩ x = z₀ x
      rw [hI_zero h0 om x, add_zero]
      exact lineHeatPropagatorPath_zero hα hz₀_sub h0 x
  -- Mild equation via L² limit of Walsh integrals J(H_n) → J(H)
  have hZ_mild : ∀ (t : Icc (0 : ℝ) T), 0 < t.val → ∀ x : ℝ,
      IsLinePredictableWalshIntegrand μ ℱ T (lineSheMildIntegrand α lam Z t x) ∧
        (fun om ↦ Z om t x) =ᵐ[μ]
          fun om ↦ lineHeatPropagator α t.val z₀ x + J (lineSheMildIntegrand α lam Z t x) om := by
    intro t ht x
    rcases hZ_growth with ⟨Cg, hCg, ag, hag, hbg⟩
    have hH_lp := (memLp_lineSheMildIntegrand (lam := lam) hα hZ_meas hCg hag hbg t x).1
    have hH_pred := isLinePredictableWalshIntegrand_lineSheMildIntegrand hZ_ad hH_lp
    refine ⟨hH_pred, ?_⟩
    have hZn_tail_sq : ∀ (n : ℕ) (s : Icc (0 : ℝ) T) (y : ℝ),
        ∫ om, (Zn n om s y - Z om s y) ^ 2 ∂μ ≤
          (C_tail ^ 2 * (1 / 2 : ℝ) ^ n) * Real.exp (0 * s.val) * Real.exp (a * |y|) :=
      fun n s y ↦ by
        have hnsq : ∫ om, (Zn n om s y - Z om s y) ^ 2 ∂μ =
            ‖uSeq s y n - uLim s y‖ ^ 2 := by
          rw [lp_norm_sq_eq_integral_sq]
          refine integral_congr_ae ?_
          filter_upwards [Lp.coeFn_sub (uSeq s y n) (uLim s y), (hZn_2 n s y).coeFn_toLp,
            hZ_ae_u s y] with om hsub h1 h2
          rw [hsub, Pi.sub_apply, h1, ← h2]
        rw [hnsq, zero_mul, Real.exp_zero, mul_one]
        have hd := hu_tail s y n
        rw [dist_eq_norm] at hd
        have hsq := pow_le_pow_left₀ (norm_nonneg _) hd 2
        refine hsq.trans (le_of_eq ?_)
        have hpow_half : ((1 / √2 : ℝ) ^ n) ^ 2 = (1 / 2 : ℝ) ^ n := by
          rw [← pow_mul, mul_comm n 2, pow_mul, div_pow, one_pow, Real.sq_sqrt (by norm_num)]
        rw [mul_pow, mul_pow, ← exp_natCast_mul, hpow_half]
        have ha2 : (2 : ℕ) * (a / 2 * |y|) = a * |y| := by push_cast; ring
        rw [ha2]; ring
    have hJ_err : ∀ n : ℕ, ∫ om, (J (lineSheMildIntegrand α lam (Zn n) t x) om -
          J (lineSheMildIntegrand α lam Z t x) om) ^ 2 ∂μ ≤
        (K₂ * C_tail ^ 2 * Real.exp (a * |x|) * (2 * √t.val)) * (1 / 2 : ℝ) ^ n := fun n ↦ by
      have hpred_Z_all : ∀ (s : Icc (0 : ℝ) T) (y : ℝ),
          IsLinePredictableWalshIntegrand μ ℱ T (lineSheMildIntegrand α lam Z s y) := fun s y ↦
        isLinePredictableWalshIntegrand_lineSheMildIntegrand hZ_ad
          (memLp_lineSheMildIntegrand (lam := lam) hα hZ_meas hCg hag hbg s y).1
      have hbd := walsh_lineSheMild_diff_L2_le hα hT hJ (hZn_good n).1 hZ_meas
        (fun s y ↦ (hZn_step n s y).1) hpred_Z_all
        (by positivity : 0 ≤ C_tail ^ 2 * (1 / 2 : ℝ) ^ n) le_rfl ha
        (fun s y ↦ ⟨(hZn_2 n s y).sub (hZ_2 s y), hZn_tail_sq n s y⟩) t x
      refine hbd.trans (le_of_eq ?_)
      simp only [zero_mul, neg_zero, Real.exp_zero, one_mul, mul_one]
      rw [integral_Ioo_inv_sqrt_sub t.property.1]
      dsimp only [K₂]; ring
    have hJ_lp_n : ∀ n, MemLp (J (lineSheMildIntegrand α lam (Zn n) t x)) 2 μ := fun n ↦
      (hJ.isometry _ (hZn_step n t x).1).1
    have hJ_lp : MemLp (J (lineSheMildIntegrand α lam Z t x)) 2 μ :=
      (hJ.isometry _ hH_pred).1
    have hJ_tend : Tendsto (fun n ↦ (hJ_lp_n n).toLp (J (lineSheMildIntegrand α lam (Zn n) t x)))
        atTop (𝓝 (hJ_lp.toLp (J (lineSheMildIntegrand α lam Z t x)))) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      let M : ℝ := K₂ * C_tail ^ 2 * Real.exp (a * |x|) * (2 * √t.val)
      have hM : 0 ≤ M := by positivity
      have hpow0 : Tendsto (fun n : ℕ ↦ M * (1 / 2 : ℝ) ^ n) atTop (𝓝 0) := by
        simpa only [mul_zero] using tendsto_const_nhds.mul
          (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num))
      obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hpow0) (ε ^ 2) (sq_pos_of_pos hε)
      refine ⟨N, fun n hn ↦ ?_⟩
      rw [dist_eq_norm]
      have hnsq : ‖(hJ_lp_n n).toLp _ - hJ_lp.toLp _‖ ^ 2 =
          ∫ om, (J (lineSheMildIntegrand α lam (Zn n) t x) om -
            J (lineSheMildIntegrand α lam Z t x) om) ^ 2 ∂μ := by
        rw [lp_norm_sq_eq_integral_sq]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_sub ((hJ_lp_n n).toLp _) (hJ_lp.toLp _),
          (hJ_lp_n n).coeFn_toLp, hJ_lp.coeFn_toLp] with om hsub h1 h2
        rw [hsub, Pi.sub_apply, h1, h2]
      have hlt : ‖(hJ_lp_n n).toLp _ - hJ_lp.toLp _‖ ^ 2 < ε ^ 2 := by
        have h1 := hN n hn
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h1
        exact (hnsq.le.trans (hJ_err n)).trans_lt h1
      nlinarith [norm_nonneg ((hJ_lp_n n).toLp (J (lineSheMildIntegrand α lam (Zn n) t x)) -
        hJ_lp.toLp (J (lineSheMildIntegrand α lam Z t x)))]
    have hu_eq : ∀ n, uSeq t x (n + 1) =
        (memLp_const (P₀ t x)).toLp _ +
          (hJ_lp_n n).toLp (J (lineSheMildIntegrand α lam (Zn n) t x)) := fun n ↦ by
      refine Lp.ext ?_
      filter_upwards [(hZn_2 (n + 1) t x).coeFn_toLp,
        Lp.coeFn_add ((memLp_const (P₀ t x)).toLp _) ((hJ_lp_n n).toLp _),
        (memLp_const (P₀ t x) (μ := μ) (p := 2)).coeFn_toLp,
        (hJ_lp_n n).coeFn_toLp, (hZn_step n t x).2] with om h1 hadd hc h2 hst
      rw [h1, hadd, Pi.add_apply, hc, h2, hst]
    have hlim_eq : uLim t x =
        (memLp_const (P₀ t x)).toLp _ + hJ_lp.toLp (J (lineSheMildIntegrand α lam Z t x)) :=
      tendsto_nhds_unique ((huLim_tend t x).comp (tendsto_add_atTop_nat 1))
        (((tendsto_const_nhds (x := (memLp_const (P₀ t x) (μ := μ) (p := 2)).toLp _)).add
          hJ_tend).congr fun n ↦ (hu_eq n).symm)
    filter_upwards [hZ_ae_u t x,
      Lp.coeFn_add ((memLp_const (P₀ t x)).toLp _) (hJ_lp.toLp _),
      (memLp_const (P₀ t x) (μ := μ) (p := 2)).coeFn_toLp,
      hJ_lp.coeFn_toLp] with om h1 hadd hc h2
    rw [h1, hlim_eq, hadd, Pi.add_apply, hc, h2, lineHeatPropagatorPath_of_pos hα hz₀_sub ht x]
  exact ⟨Z, ⟨hZ_meas, hZ_ad, hZ_growth, hZ_init, hZ_mild⟩, hZ_14⟩

/-- **Whole-line mild SHE existence on any given Walsh probability space**: for any
`hJ : IsLineWalshIntegralFor μ ℱ T W J`, $\alpha > 0$, $T > 0$, $\lambda \in \mathbb{R}$, and
sub-exponential continuous initial datum $z_0 \in C(\mathbb{R})$, there exists a mild solution
`Z` satisfying `IsWholeLineMildSheSolution μ ℱ T J α lam z₀ Z` together with a uniform $L^{14}$
exponential-growth bound. -/
theorem exists_wholeLineMildShe_on {μ : Measure Ω} {ℱ : Filtration ℝ mΩ} {T α lam : ℝ}
    (hα : 0 < α) (hT : 0 < T)
    {W : (ℝ × ℝ → ℝ) → Ω → ℝ} {J : (ℝ × ℝ → Ω → ℝ) → Ω → ℝ}
    (hJ : IsLineWalshIntegralFor μ ℱ T W J)
    {z₀ : C(ℝ, ℝ)} (hz₀ : HasSubexpGrowth z₀) :
    ∃ Z : Ω → C(Icc (0 : ℝ) T, C(ℝ, ℝ)),
      IsWholeLineMildSheSolution μ ℱ T J α lam z₀ Z ∧
      ∃ B ≥ (0 : ℝ), ∃ a ≥ (0 : ℝ), ∀ (t : Icc (0 : ℝ) T) (x : ℝ),
        MemLp (fun om ↦ Z om t x) ((2 * 7 : ℕ) : ℝ≥0∞) μ ∧
          ∫ om, (Z om t x) ^ (2 * 7) ∂μ ≤ B * Real.exp (a * |x|) := by
  rcases hz₀ with ⟨C₀, hC₀, κ, hκ, hbound⟩
  let a : ℝ := 14 * κ
  let K₇ : ℝ := walshBdgConst 7 * (lam ^ 2 * √T / √(Real.pi * α)) ^ 6 *
    (lam ^ 2 * Real.exp (a ^ 2 * α * T / 4) / √(Real.pi * α))
  let K₂ : ℝ := lam ^ 2 * Real.exp (a ^ 2 * α * T / 4) / √(Real.pi * α)
  have hK₇_nn : 0 ≤ K₇ := by
    dsimp only [K₇]; have := (walshBdgConst_pos 7).le; positivity
  have hK₂_nn : 0 ≤ K₂ := by positivity
  let c_target : ℝ := min ((2 * ((2 : ℝ) ^ 14 * K₇ + 1))⁻¹) ((2 * (K₂ + 1))⁻¹)
  have hc_pos : 0 < c_target := lt_min (by positivity) (by positivity)
  obtain ⟨γ, hγ, hγ_bd⟩ := exists_exp_weight_inv_sqrt_le hT hc_pos
  obtain ⟨Z, hZ, h14⟩ :=
    exists_wholeLineMildShe_on_param hα hT hJ hC₀ hκ hbound hγ hγ_bd
  exact ⟨Z, hZ, _, by positivity, a, by positivity, h14⟩

/-- **Uniform $L^{14}$ bound over bounded initial data and short horizons**: for any $\alpha > 0$,
$\lambda \in \mathbb{R}$, and maximum horizon $T_{\max} > 0$, there exists
$B_{\mathrm{unif}} \ge 0$ depending only on $(\alpha, \lambda, T_{\max})$ such that for every
$\Delta \in (0, T_{\max}]$, every Walsh probability space on $[0, \Delta]$, and every continuous
$z_0$ with $|z_0| \le 1$, there is a mild SHE solution on $[0, \Delta]$ with
$\mathbb{E}[Z(t, x)^{14}] \le B_{\mathrm{unif}}$ uniformly in $(t, x) \in [0, \Delta] \times
\mathbb{R}$ (with spatial growth exponent $a = 0$). -/
theorem exists_wholeLineMildShe_bdd_const.{u} {α lam Tmax : ℝ} (hα : 0 < α) (hTmax : 0 < Tmax) :
    ∃ B_unif ≥ (0 : ℝ), ∀ {Ω' : Type u} [mΩ' : MeasurableSpace Ω']
      {μ : Measure Ω'} {ℱ : Filtration ℝ mΩ'} {Δ : ℝ}, 0 < Δ → Δ ≤ Tmax →
      ∀ {W : (ℝ × ℝ → ℝ) → Ω' → ℝ} {J : (ℝ × ℝ → Ω' → ℝ) → Ω' → ℝ},
      IsLineWalshIntegralFor μ ℱ Δ W J →
      ∀ {z₀ : C(ℝ, ℝ)}, (∀ x : ℝ, |z₀ x| ≤ 1) →
      ∃ Z : Ω' → C(Icc (0 : ℝ) Δ, C(ℝ, ℝ)),
        IsWholeLineMildSheSolution μ ℱ Δ J α lam z₀ Z ∧
        ∀ (t : Icc (0 : ℝ) Δ) (x : ℝ),
          MemLp (fun om ↦ Z om t x) ((2 * 7 : ℕ) : ℝ≥0∞) μ ∧
            ∫ om, (Z om t x) ^ (2 * 7) ∂μ ≤ B_unif := by
  let K₇max : ℝ := walshBdgConst 7 * (lam ^ 2 * √Tmax / √(Real.pi * α)) ^ 6 *
    (lam ^ 2 / √(Real.pi * α))
  let K₂max : ℝ := lam ^ 2 / √(Real.pi * α)
  have hK₇max_nn : 0 ≤ K₇max := by
    dsimp only [K₇max]; have := (walshBdgConst_pos 7).le; positivity
  have hK₂max_nn : 0 ≤ K₂max := by positivity
  let c_max : ℝ := min ((2 * ((2 : ℝ) ^ 14 * K₇max + 1))⁻¹) ((2 * (K₂max + 1))⁻¹)
  have hc_pos : 0 < c_max := lt_min (by positivity) (by positivity)
  obtain ⟨γ, hγ, hγ_bd⟩ := exists_exp_weight_inv_sqrt_le hTmax hc_pos
  let B_unif : ℝ := 2 * ((2 : ℝ) ^ 14 * (2 : ℝ) ^ 14 + 1) * Real.exp (γ * Tmax)
  refine ⟨B_unif, by positivity, ?_⟩
  intro Ω mΩ μ ℱ Δ hΔ hΔ_le W J hJ z₀ hz₀
  have hbound : ∀ x : ℝ, |z₀ x| ≤ (1 : ℝ) * Real.exp ((0 : ℝ) * |x|) := fun x ↦ by
    simpa only [zero_mul, Real.exp_zero, mul_one] using hz₀ x
  have hγ_Δ : ∀ t ∈ Icc (0 : ℝ) Δ,
      ∫ s in Ioo (0 : ℝ) t, Real.exp (-(γ * (t - s))) * (√(t - s))⁻¹ ≤
        min ((2 * ((2 : ℝ) ^ 14 * (walshBdgConst 7 * (lam ^ 2 * √Δ / √(Real.pi * α)) ^ 6 *
          (lam ^ 2 * Real.exp ((14 * (0 : ℝ)) ^ 2 * α * Δ / 4) / √(Real.pi * α))) + 1))⁻¹)
          ((2 * (lam ^ 2 * Real.exp ((14 * (0 : ℝ)) ^ 2 * α * Δ / 4) / √(Real.pi * α) + 1))⁻¹) := by
    intro t ht
    have h1 := hγ_bd t ⟨ht.1, ht.2.trans hΔ_le⟩
    refine h1.trans (min_le_min ?_ ?_)
    · have hsq : √Δ ≤ √Tmax := Real.sqrt_le_sqrt hΔ_le
      have hbdg_nn := (walshBdgConst_pos 7).le
      have hK_le : walshBdgConst 7 * (lam ^ 2 * √Δ / √(Real.pi * α)) ^ 6 *
          (lam ^ 2 * Real.exp ((14 * (0 : ℝ)) ^ 2 * α * Δ / 4) / √(Real.pi * α)) ≤ K₇max := by
        simp only [mul_zero, zero_pow two_ne_zero, zero_mul, zero_div, Real.exp_zero, mul_one]
        dsimp only [K₇max]
        gcongr
      have hpos : 0 < 2 * ((2 : ℝ) ^ 14 * (walshBdgConst 7 * (lam ^ 2 * √Δ / √(Real.pi * α)) ^ 6 *
          (lam ^ 2 * Real.exp ((14 * (0 : ℝ)) ^ 2 * α * Δ / 4) / √(Real.pi * α))) + 1) := by
        positivity
      exact inv_anti₀ hpos (by linarith)
    · simp only [mul_zero, zero_pow two_ne_zero, zero_mul, zero_div, Real.exp_zero, mul_one]
      exact le_rfl
  obtain ⟨Z, hZ, h14⟩ :=
    exists_wholeLineMildShe_on_param hα hΔ hJ zero_le_one le_rfl hbound hγ hγ_Δ
  refine ⟨Z, hZ, fun t x ↦ ⟨(h14 t x).1, ?_⟩⟩
  have h1 := (h14 t x).2
  simp only [mul_zero, zero_pow two_ne_zero, zero_mul, zero_div, Real.exp_zero, mul_one] at h1
  refine h1.trans ?_
  dsimp only [B_unif]
  have hex : Real.exp (γ * Δ) ≤ Real.exp (γ * Tmax) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hΔ_le hγ)
  gcongr

/-- **Existence of a whole-line mild SHE solution in universe `Type u`**: combines
`exists_isLineWalshIntegralFor.{u}` and `exists_wholeLineMildShe_on`. -/
theorem exists_wholeLineMildShe.{u} {α lam T : ℝ} (hα : 0 < α) (hT : 0 < T)
    {z₀ : C(ℝ, ℝ)} (hz₀ : HasSubexpGrowth z₀) :
    ∃ (Ω : Type u) (mΩ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (ℱ : Filtration ℝ mΩ) (W : (ℝ × ℝ → ℝ) → Ω → ℝ) (J : (ℝ × ℝ → Ω → ℝ) → Ω → ℝ)
      (Z : Ω → C(Icc (0 : ℝ) T, C(ℝ, ℝ))),
      IsLineWalshIntegralFor μ ℱ T W J ∧ IsWholeLineMildSheSolution μ ℱ T J α lam z₀ Z := by
  obtain ⟨Ω, mΩ, μ, hprob, ℱ, W, J, hJ⟩ := exists_isLineWalshIntegralFor.{u} T
  obtain ⟨Z, hZ, -⟩ := exists_wholeLineMildShe_on hα hT hJ hz₀
  exact ⟨Ω, mΩ, μ, hprob, ℱ, W, J, Z, hJ, hZ⟩

end WholeLinePicardExistence

end ProbabilityTheory
